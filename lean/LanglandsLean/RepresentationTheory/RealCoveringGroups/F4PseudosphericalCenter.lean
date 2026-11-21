import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalNormalizedTransport
import LanglandsLean.AlgebraicGroups.RootData.F4ShortRootTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProjectedCartanSignGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterExtensionCount

noncomputable section

open Langlands.RootData TauCeti.DynkinType

namespace Langlands.RealCoveringGroups

/-- In type F₄ the lifted short-root endpoint subgroup is a complement
to the covering kernel in the Cartan center, once the projected center
and the actual reflection relations have been identified.

Blueprint: unitary_shimura.f4_pseudospherical_center_complement
-/
theorem isCompl_ker_f4_shortEndpoints
    {D : Type*} [CommGroup D] (q : D →* Multiplicative (Fin 4 → ZMod 2))
    (m : Fin 48 → D)
    (hplane : ∀ x : D, (q x).toAdd 0 = 0 ∧ (q x).toAdd 1 = 0)
    (h2 : (q (m 2)).toAdd = Pi.single 2 1) (h3 : (q (m 3)).toAdd = Pi.single 3 1)
    (hsq : ∀ i, f4ShortRoot i → m i ^ 2 = 1)
    (hmul : m 4 = m 3 * m 2)
    (hinv : ∀ i j, ¬ f4ShortRoot i → f4ShortRoot j → m (f4ReflectionIndex i j) = m j) :
    IsCompl q.ker (Subgroup.closure (Set.range (fun i : {i // f4ShortRoot i} ↦ m i.val))) := by
  let L := Subgroup.closure (Set.range (fun i : {i // f4ShortRoot i} ↦ m i.val))
  let a : Fin 2 → Fin 4 := fun i ↦ Fin.castLE (by decide : 2 ≤ 4) i + 2
  let g : Fin 2 → D := fun i ↦ m (Fin.castLE (by decide : 4 ≤ 48) (a i))
  let L' := Subgroup.closure (Set.range g)
  have ha : Function.Injective a := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim ((by decide : a 0 ≠ a 1) h)
    · exact False.elim ((by decide : a 1 ≠ a 0) h)
    · rfl
  have ha0 : g 0 = m 2 := rfl
  have ha1 : g 1 = m 3 := rfl
  have hg0 : m 2 ∈ L' := Subgroup.subset_closure ⟨0, ha0⟩
  have hg1 : m 3 ∈ L' := Subgroup.subset_closure ⟨1, ha1⟩
  have hL : L = L' := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      change m i ∈ L'
      rcases f4_shortRoot_value_eq_representative m hinv i hi with he | he | he
      · exact he.symm ▸ hg0
      · exact he.symm ▸ hg1
      · rw [he, hmul]
        exact L'.mul_mem hg1 hg0
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Subgroup.subset_closure ⟨⟨2, by decide⟩, rfl⟩
      · exact Subgroup.subset_closure ⟨⟨3, by decide⟩, rfl⟩
  have hgi (i : Fin 2) : (q (g i)).toAdd = Pi.single (a i) 1 := by
    fin_cases i
    · exact h2
    · exact h3
  have hlin : LinearIndependent (ZMod 2) (fun i ↦ (q (g i)).toAdd) := by
    let b := Pi.basisFun (ZMod 2) (Fin 4)
    have he : (fun i ↦ (q (g i)).toAdd) = b ∘ a := by
      funext i
      change (q (g i)).toAdd = Pi.basisFun (ZMod 2) (Fin 4) (a i)
      rw [Pi.basisFun_apply, hgi]
    rw [he]
    exact b.linearIndependent.comp a ha
  have hdis : Disjoint L q.ker := by
    rw [hL]
    apply disjoint_closure_ker_of_independent_involutions g ?_ q hlin
    intro i
    fin_cases i
    · exact hsq 2 (by decide)
    · exact hsq 3 (by decide)
  have hmap : L.map q = q.range := by
    apply le_antisymm
    · rintro _ ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
    · rintro _ ⟨x, rfl⟩
      let z := (q x).toAdd
      let u := if z 2 = 0 then 1 else m 2
      let v := if z 3 = 0 then 1 else m 3
      have hu : u ∈ L' := by
        dsimp only [u]
        split
        · exact L'.one_mem
        · exact hg0
      have hv : v ∈ L' := by
        dsimp only [v]
        split
        · exact L'.one_mem
        · exact hg1
      refine ⟨u * v, hL.symm ▸ L'.mul_mem hu hv, ?_⟩
      rw [map_mul]
      change (q u).toAdd + (q v).toAdd = z
      have hbits : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
      have hqu : (q u).toAdd = Pi.single (2 : Fin 4) (z 2) := by
        rcases hbits (z 2) with hz | hz
        · simp [u, hz]
        · simp [u, hz, h2]
      have hqv : (q v).toAdd = Pi.single (3 : Fin 4) (z 3) := by
        rcases hbits (z 3) with hz | hz
        · simp [v, hz]
        · simp [v, hz, h3]
      rw [hqu, hqv]
      ext i
      obtain ⟨hz0, hz1⟩ := hplane x
      fin_cases i
      · simp [z, hz0]
      · simp [z, hz1]
      · simp
      · simp
  have hker : q.ker.map q = ⊥ := (Subgroup.map_eq_bot_iff q.ker).mpr le_rfl
  exact isCompl_of_projected_complement q q.ker L le_rfl hdis
    (by rw [hker, bot_sup_eq, hmap]) (by rw [hker]; exact disjoint_bot_left)

section NormalizedFamily

open LieAlgebra LieModule Matrix
open scoped ContDiff Manifold BigOperators Classical

variable {EG HG G E : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B M : Subgroup G}
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}

local notation "K̃[" c "," t "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)

variable {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]] [CompactSpace K̃[C, θ]]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
  {γ : a.root → ℝ → K̃[C, θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
  (f : a.root → RealCoveringGroup.RealSL 2 →* G)
  (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
  (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
  (hp : IsCoveringMap (C.proj : E → G))
  (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)

local instance : HasCentralRadical ℝ (GroupLieAlgebra IG G) :=
  hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)

/-- The sign of the adjoint action in type F₄ is the reduction modulo two
of the root pairing against the coordinates of the projected Cartan element.

Blueprint: unitary_shimura.f4_pseudospherical_center_complement
-/
theorem normalizedRootGenerator_fixed_iff_f4_pairing
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (e : a.root ≃ Fin 48) (s : Fin 4 → a.root)
    (hs : ∀ i : Fin 4, e (s i) = Fin.castAdd 44 i)
    (u : Multiplicative (Fin 4 → ZMod 2) ≃* M)
    (hu : ∀ i : Fin 4, u (Multiplicative.ofAdd (Pi.single i 1)) =
      (preimageCover C M).proj (prescribedRootElements hR (s i)))
    (hparity : ∀ α β : a.root,
      LieGroups.lieAdjoint (I := IG) (C.proj (prescribedRootElements hR β : E))
        (normalizedRootGenerator (φ α)) =
          if Even (f4Root (e α) ⬝ᵥ f4Coroot (e β))
          then normalizedRootGenerator (φ α) else -normalizedRootGenerator (φ α))
    (α : a.root) (x : M) :
    LieGroups.lieAdjoint (I := IG) (x : G) (normalizedRootGenerator (φ α)) =
      normalizedRootGenerator (φ α) ↔
      ∑ i, (f4Root (e α) i : ZMod 2) * (u.symm x).toAdd i = 0 := by
  let Z := normalizedRootGenerator (φ α)
  have hZ : Z ≠ 0 := normalizedRootGenerator_ne_zero (φ α) (hR.2.2.2.2.2 α).1.2.1
  have hne : -Z ≠ Z := by
    intro h
    have hz : (2 : ℝ) • Z = 0 := by
      simpa only [neg_add_cancel, two_smul] using (congrArg (fun Y ↦ Y + Z) h).symm
    exact hZ ((smul_eq_zero.mp hz).resolve_left (by norm_num))
  obtain ⟨σ, hσ⟩ := exists_normalizedRootGenerator_signHom hR ha hAcomm α
  have heq : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  have hsig (i : Fin 4) :
      (σ (u (Multiplicative.ofAdd (Pi.single i 1)))).toAdd = (f4Root (e α) i : ZMod 2) := by
    apply heq
    rw [hu i]
    change σ ((preimageCover C M).proj (prescribedRootElements hR (s i))) = 1 ↔ _
    rw [hσ]
    change LieGroups.lieAdjoint (I := IG) (C.proj (prescribedRootElements hR (s i) : E))
      Z = Z ↔ _
    rw [hparity, hs i, f4Coroot_castAdd, dotProduct_single_one, ZMod.intCast_eq_zero_iff_even]
    by_cases hi : Even (f4Root (e α) i)
    · simp [hi, Z]
    · exact iff_of_false (by simpa only [if_neg hi, Z] using hne) hi
  have hv := signHom_eq_sum_of_basis_values u.toMonoidHom σ _ hsig (u.symm x).toAdd
  change (σ (u (u.symm x))).toAdd = _ at hv
  rw [u.apply_symm_apply] at hv
  rw [← hσ x]
  change (σ x).toAdd = 0 ↔ _
  rw [hv]
  simp only [mul_comm]



include f hf hdf hp ha ρ hρ hρi

open scoped Classical in
set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a normalized type F₄ family, the subgroup generated by the
involutive endpoints complements the global center in the covering
Cartan center. The coordinates are those of the projected simple
root endpoints.

Blueprint: unitary_shimura.f4_pseudospherical_center_complement
-/
theorem isCompl_globalCenter_f4_shortEndpoints
    [T2Space E] [ConnectedSpace E]
    (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (hEM : Subgroup.center E ≤ C.preimage M)
    (e : a.root ≃ Fin 48) (s : Fin 4 → a.root)
    (hs : ∀ i : Fin 4, e (s i) = Fin.castAdd 44 i)
    (u : Multiplicative (Fin 4 → ZMod 2) ≃* M)
    (hu : ∀ i : Fin 4, u (Multiplicative.ofAdd (Pi.single i 1)) =
      (preimageCover C M).proj (prescribedRootElements hR (s i)))
    (href : ∀ α β, e ((IsKilling.rootSystem a).reflectionPerm α β) =
      f4ReflectionIndex (e α) (e β))
    (hparity : ∀ α β : a.root,
      LieGroups.lieAdjoint (I := IG) (C.proj (prescribedRootElements hR β : E))
        (normalizedRootGenerator (φ α)) =
          if Even (f4Root (e α) ⬝ᵥ f4Coroot (e β))
          then normalizedRootGenerator (φ α) else -normalizedRootGenerator (φ α))
    (hsq : ∀ α, (prescribedRootElements hR α : E) ^ 2 = 1 ↔ f4ShortRoot (e α)) :
    let D := C.preimage M
    let j := (Subgroup.inclusion hEM).codRestrict (Subgroup.center D) (fun x ↦ by
      rw [Subgroup.mem_center_iff]
      intro y
      exact Subtype.ext ((Subgroup.mem_center_iff.mp x.property) (y : E)))
    let m := fun α : {α : a.root // (prescribedRootElements hR α : E) ^ 2 = 1} ↦
      (⟨prescribedRootElements hR α.val, Subgroup.mem_center_iff.mpr fun y ↦
        (commute_prescribedRootElements_iff_lieAdjoint hR hp hi ha hAcomm y α.val).mpr
          (Or.inl α.property)⟩ : Subgroup.center D)
    IsCompl j.range (Subgroup.closure (Set.range m)) := by
  classical
  intro D j m
  let p := (preimageCover C M).proj
  let Z := Subgroup.center D
  let : CommGroup Z :=
    { (inferInstance : Group Z) with
      mul_comm x y := Subtype.ext ((Subgroup.mem_center_iff.mp y.property) (x : D)) }
  let q : Z →* Multiplicative (Fin 4 → ZMod 2) := u.symm.toMonoidHom.comp (p.comp Z.subtype)
  have hq (x : Z) : q x = u.symm (p (x : D)) := rfl
  have hfix := normalizedRootGenerator_fixed_iff_f4_pairing hR ha hAcomm e s hs u hu hparity
  have hker (x : Z) : ((x : D) : E) ∈ Subgroup.center E ↔ q x = 1 := by
    rw [mem_global_center_iff_fixes_normalized_generators hR hp hAcomm]
    change (∀ α, LieGroups.lieAdjoint (I := IG) ((p (x : D)) : G)
      (normalizedRootGenerator (φ α)) = normalizedRootGenerator (φ α)) ↔ (q x).toAdd = 0
    simp only [hfix]
    rw [← f4_root_pairings_mod_two_iff]
    exact ⟨fun h i ↦ by simpa only [hq, e.apply_symm_apply] using h (e.symm i),
      fun h α ↦ by simpa only [hq] using h (e α)⟩
  have hH : j.range = q.ker := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (hker (j z)).mp z.property
    · intro hx
      refine ⟨⟨((x : D) : E), (hker x).mpr hx⟩, ?_⟩
      exact Subtype.ext (Subtype.ext rfl)
  have hplane (x : Z) : (q x).toAdd 0 = 0 ∧ (q x).toAdd 1 = 0 := by
    apply (f4_longRoot_pairings_mod_two_iff _).mp
    intro i hi'
    let α := e.symm i
    have hnon : (prescribedRootElements hR α : E) ^ 2 ≠ 1 := by
      intro h
      exact hi' (by simpa only [α, e.apply_symm_apply] using (hsq α).mp h)
    have hc : Commute (x : D) (prescribedRootElements hR α) :=
      (Subgroup.mem_center_iff.mp x.property (prescribedRootElements hR α)).symm
    have h := ((commute_prescribedRootElements_iff_lieAdjoint hR hp hi ha hAcomm
      (x : D) α).mp hc).resolve_left hnon
    simpa only [α, e.apply_symm_apply, hq] using (hfix α (p (x : D))).mp h
  have hshort (i : Fin 48) (hi' : f4ShortRoot i) :
      (prescribedRootElements hR (e.symm i) : E) ^ 2 = 1 :=
    (hsq _).mpr (by simpa only [e.apply_symm_apply] using hi')
  let m' (i : Fin 48) : Z := if h : f4ShortRoot i then m ⟨e.symm i, hshort i h⟩ else 1
  have hm' (i : Fin 48) (h : f4ShortRoot i) :
      (((m' i : Z) : D) : E) = (prescribedRootElements hR (e.symm i) : E) := by
    simp only [m', dif_pos h]
    rfl
  have hcoord (i : Fin 4) (h : f4ShortRoot (Fin.castAdd 44 i)) :
      (q (m' (Fin.castAdd 44 i))).toAdd = Pi.single i 1 := by
    have hs' : e.symm (Fin.castAdd 44 i) = s i := e.symm_apply_eq.mpr (hs i).symm
    simp only [m', dif_pos h, q, MonoidHom.comp_apply, Subgroup.subtype_apply]
    change (u.symm (p (prescribedRootElements hR (e.symm (Fin.castAdd 44 i))))).toAdd = _
    rw [hs', ← hu i, u.symm_apply_apply]
    rfl
  have hs₂ : f4ShortRoot 2 := by decide
  have hs₃ : f4ShortRoot 3 := by decide
  have hs₄ : f4ShortRoot 4 := by decide
  have hpow (i : Fin 48) (h : f4ShortRoot i) : m' i ^ 2 = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    change (((m' i : Z) : D) : E) ^ 2 = 1
    rw [hm' i h]
    exact hshort i h
  have hrel : m' 4 = m' 3 * m' 2 := by
    let α := e.symm 2
    let β := e.symm 3
    let n : E := γ β (Real.pi / 2)
    have hr : (IsKilling.rootSystem a).reflectionPerm β α = e.symm 4 := by
      apply e.injective
      rw [href, e.apply_symm_apply]
      simp only [α, β, e.apply_symm_apply]
      exact f4_shortRoot_representative_reflection.1
    have hα : prescribedRootElements hR α ^ 2 = 1 := Subtype.ext (hshort 2 hs₂)
    have hπ := prescribedRootElements_reflectionPerm_of_involutive
      hR f hf hdf hp ha ρ hρ hρi α β hα
    change (prescribedRootElements hR ((IsKilling.rootSystem a).reflectionPerm β α) : E) =
      n * (prescribedRootElements hR α : E) * n⁻¹ at hπ
    rw [hr] at hπ
    have hsgn : LieGroups.lieAdjoint (I := IG)
        (C.proj (prescribedRootElements hR α : E)) (normalizedRootGenerator (φ β)) =
        -normalizedRootGenerator (φ β) := by
      rw [hparity]
      simp only [α, β, e.apply_symm_apply, f4_shortRoot_representative_reflection.2,
        if_neg (by decide : ¬ Even (-1 : ℤ))]
    have hc := quarterRotation_conj_eq_endpoint_mul_of_neg_lieAdjoint
      hR hp hi (prescribedRootElements hR α) β hsgn
    apply Subtype.ext
    apply Subtype.ext
    change (((m' 4 : Z) : D) : E) =
      (((m' 3 : Z) : D) : E) * (((m' 2 : Z) : D) : E)
    rw [hm' 4 hs₄, hm' 3 hs₃, hm' 2 hs₂]
    exact hπ.trans hc
  have htransport (i k : Fin 48) (hi' : ¬ f4ShortRoot i) (hk : f4ShortRoot k) :
      m' (f4ReflectionIndex i k) = m' k := by
    let α := e.symm k
    let β := e.symm i
    let r := (IsKilling.rootSystem a).reflectionPerm β α
    let n : E := γ β (Real.pi / 2)
    have hr : e r = f4ReflectionIndex i k := by
      simp only [r, href, α, β, e.apply_symm_apply]
    have hα : prescribedRootElements hR α ^ 2 = 1 := Subtype.ext (hshort k hk)
    have hsq' := (prescribedRootElements_sq_reflectionPerm
      hR f hf hdf hp ha ρ hρ hρi α β).trans hα
    have hkr : f4ShortRoot (f4ReflectionIndex i k) := by
      rw [← hr, ← hsq]
      exact congrArg (fun x : D ↦ (x : E)) hsq'
    have hc := commute_rootRotation_of_mem_coveringCartan_center
      hR hp hi ha hAcomm (m' k : D) (m' k).property β
      (fun h ↦ hi' (by simpa only [β, e.apply_symm_apply] using (hsq β).mp h))
      (Real.pi / 2)
    have hπ := prescribedRootElements_reflectionPerm_of_involutive
      hR f hf hdf hp ha ρ hρ hρi α β hα
    change (prescribedRootElements hR r : E) =
      n * (prescribedRootElements hR α : E) * n⁻¹ at hπ
    rw [hm' k hk] at hc
    apply Subtype.ext
    apply Subtype.ext
    rw [hm' _ hkr, hm' k hk, ← hr, e.symm_apply_apply, hπ]
    rw [← hc.eq, mul_assoc, mul_inv_cancel, mul_one]
  have hL : Set.range (fun i : {i // f4ShortRoot i} ↦ m' i.val) = Set.range m := by
    ext z
    constructor
    · rintro ⟨⟨i, hi'⟩, rfl⟩
      exact ⟨⟨e.symm i, hshort i hi'⟩, by simp only [m', dif_pos hi']⟩
    · rintro ⟨⟨α, hα⟩, rfl⟩
      refine ⟨⟨e α, (hsq α).mp hα⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      rw [hm' _ ((hsq α).mp hα), e.symm_apply_apply]
  rw [hH, ← hL]
  have he₂ : Fin.castAdd 44 (2 : Fin 4) = 2 := by decide
  have he₃ : Fin.castAdd 44 (3 : Fin 4) = 3 := by decide
  have h₂ : (q (m' 2)).toAdd = Pi.single 2 1 := by
    simpa only [he₂] using hcoord 2 (he₂.symm ▸ hs₂)
  have h₃ : (q (m' 3)).toAdd = Pi.single 3 1 := by
    simpa only [he₃] using hcoord 3 (he₃.symm ▸ hs₃)
  exact isCompl_ker_f4_shortEndpoints q m' hplane h₂ h₃ hpow hrel htransport



end NormalizedFamily

end Langlands.RealCoveringGroups
