import Mathlib.Algebra.Group.Irreducible.Indecomposable
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ImaginaryLeviCartan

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

/-- An injective map intertwining two endomorphisms reflects the
annihilation of a vector by every power of a shifted endomorphism. -/
private theorem shiftedPower_eq_zero_iff
    {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (f : M →ₗ[ℝ] N) (hf : Function.Injective f)
    (p : Module.End ℝ M) (q : Module.End ℝ N) (h : q.comp f = f.comp p)
    (t : ℝ) (n : ℕ) (x : M) :
    ((q - t • 1) ^ n) (f x) = 0 ↔ ((p - t • 1) ^ n) x = 0 := by
  have hshift : (q - t • 1).comp f = f.comp (p - t • 1) := by
    ext y
    simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, map_sub, map_smul] using
      congrArg (fun z : N ↦ z - t • f y) (LinearMap.congr_fun h y)
  have hpow := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hshift n) x
  change ((q - t • 1) ^ n) (f x) = f (((p - t • 1) ^ n) x) at hpow
  rw [hpow, ← f.map_zero]
  exact hf.eq_iff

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
  have h (y : b) :
      (toEnd ℝ a L (e y)).comp d.toLinearMap = d.toLinearMap.comp (toEnd ℝ b J y) := by
    ext z
    change ⁅(e y : L), d z⁆ = d ⁅(y : J), z⁆
    rw [d.map_lie, he]
  change d x ∈ genWeightSpace L χ ↔ x ∈ genWeightSpace J (fun y ↦ χ (e y))
  rw [mem_genWeightSpace, mem_genWeightSpace]
  refine e.surjective.forall.trans (forall_congr' fun y ↦ ?_)
  exact exists_congr fun n ↦ shiftedPower_eq_zero_iff d.toLinearMap hdi
    (toEnd ℝ b J y) (toEnd ℝ a L (e y)) (h y) (χ (e y)) n x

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
  have hD : p.comp D.toLinearMap = D.toLinearMap.comp (toEnd ℝ b J y) := by
    ext z
    change ⁅(e y : L), d z⁆ = d ⁅(y : J), z⁆
    rw [d.map_lie, he]
  let E := (Submodule.orderIsoMapComap D).symm
  have hEig (t : ℝ) : E (p.maxGenEigenspace t) = (toEnd ℝ b J y).maxGenEigenspace t := by
    ext z
    change D z ∈ p.maxGenEigenspace t ↔ z ∈ (toEnd ℝ b J y).maxGenEigenspace t
    rw [Module.End.mem_maxGenEigenspace, Module.End.mem_maxGenEigenspace]
    exact exists_congr fun n ↦ shiftedPower_eq_zero_iff D.toLinearMap D.injective _ _ hD t n z
  calc
    _ = ⨆ t : ℝ, E (p.maxGenEigenspace t) := iSup_congr fun t ↦ (hEig t).symm
    _ = E (⨆ t : ℝ, p.maxGenEigenspace t) := (E.map_iSup _).symm
    _ = ⊤ := (congrArg E hT).trans E.map_top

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


end Roots
end Langlands.RealCoveringGroups
