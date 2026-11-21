import Mathlib.Algebra.Group.Irreducible.Indecomposable
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviCartan

/-! # The split Cartan and roots of the imaginary-parameter Levi -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L J : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
  [LieRing J] [LieAlgebra ℝ J] [FiniteDimensional ℝ J]
  (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
  (ν : a →ₗ[ℝ] ℂ)
  (d : J →ₗ⁅ℝ⁆ L) (hdi : Function.Injective d)
  (hd : d.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule)

omit [FiniteDimensional ℝ J] [IsTriangularizable ℝ a L] in
include hd hdi in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse image of the original Cartan under the Levi differential
is a Cartan of the Levi and maps isomorphically onto the original Cartan.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_cartanEquiv_imaginaryParameterLevi :
    let b := a.comap d
    b.IsCartanSubalgebra ∧ ∃ e : b ≃ₗ⁅ℝ⁆ a, ∀ x : b, d (x : J) = (e x : L) := by
  intro b
  let q : b →ₗ⁅ℝ⁆ a :=
    { toFun := fun x ↦ ⟨d (x : J), x.property⟩
      map_add' := fun x y ↦ Subtype.ext (d.map_add (x : J) (y : J))
      map_smul' := fun r x ↦ Subtype.ext (d.map_smul r (x : J))
      map_lie' := fun {x y} ↦ Subtype.ext (d.map_lie (x : J) (y : J)) }
  have hqi : Function.Injective q := fun _ _ h ↦ Subtype.ext (hdi (congrArg Subtype.val h))
  have hqs : Function.Surjective q := by
    intro x
    have hx : (x : L) ∈ (imaginaryParameterCentralizer a ν).toSubmodule :=
      (cartanInImaginaryCentralizer a ν x).property
    obtain ⟨y, hy⟩ := (show (x : L) ∈ d.toLinearMap.range from hd.symm ▸ hx)
    have hy' : d y = (x : L) := hy
    have hyb : y ∈ b := by
      change d y ∈ a
      rw [hy']
      exact x.property
    exact ⟨⟨y, hyb⟩, Subtype.ext hy'⟩
  let e : b ≃ₗ⁅ℝ⁆ a := LieEquiv.ofBijective q ⟨hqi, hqs⟩
  refine ⟨⟨hqi.lieAlgebra_isNilpotent, le_antisymm ?_ b.le_normalizer⟩, e, fun _ ↦ rfl⟩
  intro x hx
  have hdx : d x ∈ a.normalizer := by
    apply (a.mem_normalizer_iff _).mpr
    intro y hy
    obtain ⟨z, hz⟩ := hqs ⟨y, hy⟩
    have hz' : d (z : J) = y := congrArg Subtype.val hz
    have h := (b.mem_normalizer_iff x).mp hx z z.property
    change d ⁅x, (z : J)⁆ ∈ a at h
    rw [d.map_lie, hz'] at h
    exact h
  change d x ∈ a
  rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hdx

omit [FiniteDimensional ℝ J] in
include hd hdi in
set_option backward.isDefEq.respectTransparency false in
/-- The central Cartan coordinates lift along the Levi differential to
an injective linear map onto the entire centre of the Levi Lie algebra.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_originalLevi_centerCartan_linearMap :
    let Z := imaginaryLeviCenterCartan a ν
    ∃ c : Z →ₗ[ℝ] J, Function.Injective c ∧ c.range = (center ℝ J).toSubmodule ∧
      ∀ X : Z, d (c X) = ((X : a) : L) := by
  intro Z
  let u : Z →ₗ[ℝ] d.toLinearMap.range :=
    (a.toSubmodule.subtype.comp Z.subtype).codRestrict _ (fun X ↦ by
      change ((X : a) : L) ∈ d.toLinearMap.range
      rw [hd]
      exact (cartanInImaginaryCentralizer a ν (X : a)).property)
  let e := LinearEquiv.ofInjective d.toLinearMap hdi
  let c := e.symm.toLinearMap.comp u
  have hc (X : Z) : d (c X) = ((X : a) : L) :=
    congrArg Subtype.val (e.apply_symm_apply (u X))
  refine ⟨c, fun X Y h ↦ Subtype.ext (Subtype.ext ((hc X).symm.trans
    ((congrArg d h).trans (hc Y)))), ?_, hc⟩
  ext x
  constructor
  · rintro ⟨X, rfl⟩
    change c X ∈ center ℝ J
    rw [LieModule.mem_maxTrivSubmodule]
    intro y
    have hy : d y ∈ imaginaryParameterCentralizer a ν := by
      change d y ∈ (imaginaryParameterCentralizer a ν).toSubmodule
      rw [← hd]
      exact ⟨y, rfl⟩
    have hxy :=
      (mem_imaginaryLeviCenterCartan_iff a ν (X : a)).mp X.property _ hy
    apply hdi
    rw [d.map_lie, map_zero, hc, ← lie_skew (d y) ((X : a) : L), hxy, neg_zero]
  · intro hx
    have hz := (LieModule.mem_maxTrivSubmodule ℝ J J x).mp hx
    have hx' (y : L) (hy : y ∈ imaginaryParameterCentralizer a ν) : ⁅d x, y⁆ = 0 := by
      have hyr : y ∈ d.toLinearMap.range := hd.symm ▸ hy
      obtain ⟨z, rfl⟩ := hyr
      change ⁅d x, d z⁆ = 0
      rw [← d.map_lie, ← lie_skew x z, hz z, neg_zero, map_zero]
    obtain ⟨X, hX, heq⟩ := (imaginaryParameterCentralizer_center_iff a ν (d x)).mp hx'
    exact ⟨⟨X, hX⟩, hdi ((hc ⟨X, hX⟩).trans heq)⟩

omit [FiniteDimensional ℝ J] in
include hd hdi in
set_option backward.isDefEq.respectTransparency false in
/-- The centre of the original Levi is parametrized by the image of
the central Cartan in the original Borel logarithm coordinates.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_originalLevi_centerCartan_linearMap_in_log_coordinates
    {V : Type*} [AddCommGroup V] [Module ℝ V] (cG : a ≃ₗ[ℝ] V) :
    let Z := (imaginaryLeviCenterCartan a ν).map cG.toLinearMap
    ∃ c : Z →ₗ[ℝ] J, Function.Injective c ∧ c.range = (center ℝ J).toSubmodule ∧
      ∀ X : Z, d (c X) = (cG.symm (X : V) : L) := by
  intro Z
  obtain ⟨f, hfi, hfR, hf⟩ := exists_originalLevi_centerCartan_linearMap a ν d hdi hd
  let e := cG.submoduleMap (imaginaryLeviCenterCartan a ν)
  let c := f.comp e.symm.toLinearMap
  refine ⟨c, hfi.comp e.symm.injective, ?_, ?_⟩
  · change (f.comp e.symm.toLinearMap).range = _
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr e.symm.surjective, Submodule.map_top, hfR]
  · intro X
    change d (f (e.symm X)) = _
    rw [hf]
    exact congrArg (fun Y : a ↦ (Y : L)) (cG.submoduleMap_symm_apply _ X)

section Roots

variable (b : LieSubalgebra ℝ J) [b.IsCartanSubalgebra]
  (e : b ≃ₗ⁅ℝ⁆ a) (he : ∀ x : b, d (x : J) = (e x : L))

omit [FiniteDimensional ℝ L] [IsKilling ℝ L] [FiniteDimensional ℝ J]
  [IsTriangularizable ℝ a L] in
include hdi he in
set_option backward.isDefEq.respectTransparency false in
/-- Root-space membership under the Levi differential is equivalent to
membership for the transported Cartan weight.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem mem_rootSpace_iff_of_imaginaryLevi_differential
    (χ : a → ℝ) (x : J) :
    d x ∈ rootSpace a χ ↔ x ∈ rootSpace b (fun y ↦ χ (e y)) := by
  have hp (y : b) (n : ℕ) (z : J) :
      d (((toEnd ℝ b J y - χ (e y) • 1) ^ n) z) =
        ((toEnd ℝ a L (e y) - χ (e y) • 1) ^ n) (d z) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        map_sub, map_smul]
      let u := ((toEnd ℝ b J y - χ (e y) • 1) ^ n) z
      have hu : d (⁅(y : J), u⁆) = ⁅(e y : L), d u⁆ := by rw [d.map_lie, he]
      change d ⁅(y : J), u⁆ - χ (e y) • d u =
        ⁅(e y : L), ((toEnd ℝ a L (e y) - χ (e y) • 1) ^ n) (d z)⁆ -
          χ (e y) • ((toEnd ℝ a L (e y) - χ (e y) • 1) ^ n) (d z)
      rw [hu, show d u = _ from ih]
  change d x ∈ genWeightSpace L χ ↔ x ∈ genWeightSpace J (fun y ↦ χ (e y))
  rw [mem_genWeightSpace, mem_genWeightSpace]
  constructor
  · intro h y
    obtain ⟨n, hn⟩ := h (e y)
    refine ⟨n, hdi ?_⟩
    rw [hp, hn, map_zero]
  · intro h y
    obtain ⟨z, rfl⟩ := e.surjective y
    obtain ⟨n, hn⟩ := h z
    exact ⟨n, (hp z n x).symm.trans (by rw [hn, map_zero])⟩

omit [FiniteDimensional ℝ L] [IsKilling ℝ L] [FiniteDimensional ℝ J]
  [IsTriangularizable ℝ a L] [a.IsCartanSubalgebra] [b.IsCartanSubalgebra] in
include hdi he in
set_option backward.isDefEq.respectTransparency false in
/-- The ambient and Levi ordinary root spaces have the same eigenvector
equations under inclusion.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem mem_weightSpace_iff_of_imaginaryLevi_differential
    (χ : a → ℝ) (x : J) :
    d x ∈ weightSpace L χ ↔ x ∈ weightSpace J (fun y ↦ χ (e y)) := by
  rw [mem_weightSpace, mem_weightSpace]
  constructor
  · intro h y
    apply hdi
    change d ⁅(y : J), x⁆ = d (χ (e y) • x)
    rw [d.map_lie, he, map_smul]
    exact h (e y)
  · intro h y
    obtain ⟨z, rfl⟩ := e.surjective y
    have hh : ⁅(z : J), x⁆ = χ (e z) • x := h z
    change ⁅(e z : L), d x⁆ = χ (e z) • d x
    rw [← he, ← d.map_lie, hh, map_smul]

omit [IsKilling ℝ L] [FiniteDimensional ℝ J] [a.IsCartanSubalgebra]
  [b.IsCartanSubalgebra] in
include hdi he in
set_option backward.isDefEq.respectTransparency false in
/-- The pulled-back Cartan acts triangularizably on the Levi Lie algebra.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem isTriangularizable_of_imaginaryLevi_differential :
    IsTriangularizable ℝ b J := by
  refine ⟨fun y ↦ ?_⟩
  let Q : Submodule ℝ J := ⨆ t : ℝ, (toEnd ℝ b J y).maxGenEigenspace t
  let T : Submodule ℝ L := d.toLinearMap.range
  have hpres : ∀ z ∈ T, (toEnd ℝ a L (e y)) z ∈ T := by
    rintro _ ⟨z, rfl⟩
    refine ⟨⁅(y : J), z⁆, ?_⟩
    change d ⁅(y : J), z⁆ = ⁅(e y : L), d z⁆
    rw [d.map_lie, he]
  have hT := Module.End.genEigenspace_restrict_eq_top hpres
    (IsTriangularizable.maxGenEigenspace_eq_top (R := ℝ) (L := a) (M := L) (e y))
  let D : J ≃ₗ[ℝ] T := LinearEquiv.ofInjective d.toLinearMap hdi
  let p : Module.End ℝ T := (toEnd ℝ a L (e y)).restrict hpres
  have hD (z : J) : D (toEnd ℝ b J y z) = p (D z) := by
    apply Subtype.ext
    change d ⁅(y : J), z⁆ = ⁅(e y : L), d z⁆
    rw [d.map_lie, he]
  have heig : ∀ t : ℝ, (p.maxGenEigenspace t).map D.symm.toLinearMap ≤ Q := by
    intro t
    rw [Submodule.map_le_iff_le_comap]
    intro z hz
    change D.symm z ∈ Q
    apply (le_iSup (fun t : ℝ ↦ (toEnd ℝ b J y).maxGenEigenspace t) t)
    rw [Module.End.mem_maxGenEigenspace] at hz ⊢
    obtain ⟨n, hn⟩ := hz
    have hpow (n : ℕ) (u : J) : D (((toEnd ℝ b J y - t • 1) ^ n) u) =
        ((p - t • 1) ^ n) (D u) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          map_sub, map_smul, hD, ih]
    refine ⟨n, D.injective ?_⟩
    rw [hpow, D.apply_symm_apply, hn, map_zero]
  have htop : (⊤ : Submodule ℝ T) ≤ Q.comap D.symm.toLinearMap := by
    rw [← hT]
    exact iSup_le fun t ↦ (Submodule.map_le_iff_le_comap).mp (heig t)
  apply top_unique
  intro z _
  have hz := htop (show D z ∈ (⊤ : Submodule ℝ T) from trivial)
  change D.symm (D z) ∈ Q at hz
  simpa only [D.symm_apply_apply] using hz

include hdi hd he in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The roots of the Levi are precisely the original roots whose coroots
have real parameter values. The bijection preserves the Cartan evaluations
and identifies the corresponding root spaces.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_rootEquiv_imaginaryParameterLevi :
    ∃ r : {α : a.root // (ν (IsKilling.coroot α.1)).im = 0} ≃ b.root,
      (∀ α y, (r α).1 y = α.1.1 (e y)) ∧
      ∀ α x, d x ∈ rootSpace a (α.1.1 : a → ℝ) ↔ x ∈ rootSpace b ((r α).1 : b → ℝ) := by
  classical
  let R := {α : a.root // (ν (IsKilling.coroot α.1)).im = 0}
  have hroot (α : R) : ∃ β : b.root, ∀ y, β.1 y = α.1.1 (e y) := by
    obtain ⟨x, hx, hxn⟩ := α.1.1.exists_ne_zero
    have hxJ := (rootSpace_le_imaginaryParameterCentralizer_iff a ν α.1.1
      (a.isNonZero_coe_root α.1)).mpr α.2 hx
    obtain ⟨y, hy⟩ := (show x ∈ d.toLinearMap.range from hd.symm ▸ hxJ)
    have hy' : d y = x := hy
    have hyn : y ≠ 0 := fun h ↦ hxn (hy'.symm.trans (h ▸ d.map_zero))
    have hyW := (mem_rootSpace_iff_of_imaginaryLevi_differential a d hdi b e he
      (α.1.1 : a → ℝ) y).mp (hy'.symm ▸ hx)
    let β : Weight ℝ b J := ⟨fun z ↦ α.1.1 (e z), fun h ↦ hyn (by simpa only [h, LieSubmodule.mem_bot] using hyW)⟩
    have hβ : β.IsNonZero := by
      intro hz
      apply a.isNonZero_coe_root α.1
      funext z
      obtain ⟨u, rfl⟩ := e.surjective z
      exact congrFun hz u
    exact ⟨⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩⟩, fun _ ↦ rfl⟩
  choose r hr using hroot
  have hri : Function.Injective r := by
    intro i j h
    apply Subtype.ext
    apply Subtype.ext
    apply Weight.ext
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    change i.1.1 (e z) = j.1.1 (e z)
    exact (hr i z).symm.trans ((congrArg (fun k : b.root ↦ k.1 z) h).trans (hr j z))
  have hrs : Function.Surjective r := by
    intro β
    obtain ⟨y, hy, hyn⟩ := β.1.exists_ne_zero
    have hdn : d y ≠ 0 := fun h ↦ hyn (hdi (h.trans d.map_zero.symm))
    let χ : a → ℝ := fun z ↦ β.1 (e.symm z)
    have hχe : (fun z : b ↦ χ (e z)) = (β.1 : b → ℝ) := by
      funext z
      simp only [χ, e.symm_apply_apply]
    have hx : d y ∈ rootSpace a χ :=
      (mem_rootSpace_iff_of_imaginaryLevi_differential a d hdi b e he χ y).mpr (hχe.symm ▸ hy)
    let α : Weight ℝ a L := ⟨χ, fun hz ↦ hdn (by simpa only [hz, LieSubmodule.mem_bot] using hx)⟩
    have hα : α.IsNonZero := by
      intro hz
      apply b.isNonZero_coe_root β
      funext z
      have h := congrFun hz (e z)
      change χ (e z) = 0 at h
      exact (congrFun hχe z).symm.trans h
    let i : a.root := ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
    have hdy : d y ∈ imaginaryParameterCentralizer a ν := by
      change d y ∈ (imaginaryParameterCentralizer a ν).toSubmodule
      rw [← hd]
      exact ⟨y, rfl⟩
    have hi : (ν (IsKilling.coroot i.1)).im = 0 :=
      (mem_imaginaryParameterCentralizer_iff a ν i.1 hα hx hdn).mp hdy
    refine ⟨⟨i, hi⟩, Subtype.ext (Weight.ext fun z ↦ ?_)⟩
    exact (hr ⟨i, hi⟩ z).trans (congrFun hχe z)
  refine ⟨Equiv.ofBijective r ⟨hri, hrs⟩, hr, fun α x ↦ ?_⟩
  have hfun : (fun z : b ↦ α.1.1 (e z)) = ((r α).1 : b → ℝ) :=
    funext fun z ↦ (hr α z).symm
  change d x ∈ rootSpace a (α.1.1 : a → ℝ) ↔ x ∈ rootSpace b ((r α).1 : b → ℝ)
  simpa only [hfun] using mem_rootSpace_iff_of_imaginaryLevi_differential a d hdi b e he
    (α.1.1 : a → ℝ) x

omit [IsTriangularizable ℝ a L] in
set_option backward.isDefEq.respectTransparency false in
/-- An ambient simple root in the Levi remains simple for the restricted
positive system.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem isAddIndecomposable_imaginaryLevi_of_isAddIndecomposable
    (r : {α : a.root // (ν (IsKilling.coroot α.1)).im = 0} ≃ b.root)
    (hr : ∀ i y, (r i).1 y = i.1.1 (e y))
    (H : a) (i : {α : a.root // (ν (IsKilling.coroot α.1)).im = 0})
    (hi : IsAddIndecomposable (fun α : a.root ↦ (α.1 : a →ₗ[ℝ] ℝ))
      {α : a.root | 0 < α.1 H} i.1) :
    IsAddIndecomposable (fun β : b.root ↦ (β.1 : b →ₗ[ℝ] ℝ))
      {β : b.root | 0 < β.1 (e.symm H)} (r i) := by
  have hpos (j : {α : a.root // (ν (IsKilling.coroot α.1)).im = 0}) :
      (r j).1 (e.symm H) = j.1.1 H := (hr j _).trans (congrArg j.1.1 (e.apply_symm_apply H))
  refine ⟨?_, ?_⟩
  · change 0 < (r i).1 (e.symm H)
    rw [hpos]
    exact hi.1
  · intro j hj k hk hsum
    obtain ⟨j, rfl⟩ := r.surjective j
    obtain ⟨k, rfl⟩ := r.surjective k
    have hj' : 0 < j.1.1 H := (hpos j) ▸ hj
    have hk' : 0 < k.1.1 H := (hpos k) ▸ hk
    have hsum' : (i.1.1 : a →ₗ[ℝ] ℝ) = (j.1.1 : a →ₗ[ℝ] ℝ) + (k.1.1 : a →ₗ[ℝ] ℝ) := by
      ext y
      obtain ⟨z, rfl⟩ := e.surjective y
      have hz := DFunLike.congr_fun hsum z
      change (r i).1 z = (r j).1 z + (r k).1 z at hz
      rw [hr i, hr j, hr k] at hz
      exact hz
    rcases hi.2 j.1 hj' k.1 hk' hsum' with hz | hz
    · exact (lt_irrefl (0 : ℝ) (by simpa only [← Weight.toLinear_apply, hz, LinearMap.zero_apply] using hj')).elim
    · exact (lt_irrefl (0 : ℝ) (by simpa only [← Weight.toLinear_apply, hz, LinearMap.zero_apply] using hk')).elim

end Roots
end Langlands.RealCoveringGroups
