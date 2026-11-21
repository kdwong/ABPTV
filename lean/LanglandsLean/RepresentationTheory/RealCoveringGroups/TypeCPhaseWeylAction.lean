import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCSphericalPhaseWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalMultiplicityDualInvariants
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.IrreduciblePermutedLines

/-! # The compact Weyl action on symplectic phase weights -/

noncomputable section

open Matrix
open scoped Matrix Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Sp" => Matrix.symplecticGroup ι ℝ
local notation "KC" => symplecticOrthogonalSubgroup ι
local notation "AC" => symplecticDiagonalMatrixSubgroup ι
local notation "N" => (KC ⊓ Subgroup.normalizer (AC : Set Sp) : Subgroup Sp)
local notation "D" => Subgroup.subgroupOf AC N
local notation "inc" => Subgroup.inclusion (inf_le_left : N ≤ KC)
local notation "β" => (typeCCompactCoordinatePhase (ι := ι))
local notation "C" => (symplecticOrthogonalComplexMatrix (ι := ι))

private theorem phase_matrix (i : ι) (t : ℝ) : C (β i t) =
    diagonal (fun j ↦ (Real.cos ((Pi.single i t : ι → ℝ) j) : ℂ) +
      Complex.I * (Real.sin ((Pi.single i t : ι → ℝ) j) : ℂ)) :=
  symplecticOrthogonalComplexMatrix_coordinateRotations (Pi.single i t)

/-- A compact normalizer element intertwines the phase curve on a coordinate
with the phase curve on its image under the underlying permutation.

Blueprint: unitary_shimura.type_c_phase_weyl_action
-/
theorem typeC_normalizer_intertwines_phase (g : N) (i : ι) (t : ℝ) :
    let p := (typeCCompactNormalizerSignedPermutation g).right
    β (p i) t * inc g = inc g * β i t := by
  let p := (typeCCompactNormalizerSignedPermutation g).right
  change β (p i) t * inc g = inc g * β i t
  apply symplecticOrthogonalComplexMatrix_injective
  rw [map_mul, map_mul, phase_matrix, phase_matrix]
  obtain ⟨d, _, hg⟩ := typeCCompactNormalizerSignedPermutation_entries g
  have he (j k : ι) : C (inc g) j k = if j = p k then d k else 0 := hg j k
  ext j k
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, he]
  by_cases hjk : j = p k
  · subst j
    rw [if_pos rfl]
    have ht : (Pi.single (p i) t : ι → ℝ) (p k) = (Pi.single i t : ι → ℝ) k := by
      by_cases h : k = i <;> simp [h, p.injective.eq_iff]
    rw [ht, mul_comm]
  · rw [if_neg hjk, mul_zero, zero_mul]

/-- The phase quarter turn has a compact normalizer representative whose Weyl
class changes the sign of just that coordinate.

Blueprint: unitary_shimura.type_c_phase_weyl_action
-/
theorem typeC_phaseQuarter_lifts_coordinateSign (i : ι) :
    ∃ g : N, inc g = β i (Real.pi / 2) ∧
      typeCCompactWeylEquiv (QuotientGroup.mk g) =
        SemidirectProduct.inl (Pi.mulSingle i (-1 : ℤˣ)) := by
  apply typeC_coordinateQuarter_represents_sign
  exact symplecticOrthogonalComplexMatrix_quarterRotation i

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- The denominator of the compact Weyl quotient and the compact Cartan
intersection have the same fixed vectors in a compact representation.

Blueprint: unitary_shimura.type_c_phase_weyl_action
-/
theorem typeC_normalizer_invariants_eq_cartan_invariants (ρ : Representation ℂ KC X) :
    Representation.invariants ((compactNormalizerTypeRestriction AC KC ρ).comp (D).subtype) =
      Representation.invariants (ρ.comp (Subgroup.inclusion (inf_le_right : AC ⊓ KC ≤ KC))) := by
  apply Submodule.ext
  intro v
  simp only [Representation.mem_invariants]
  constructor
  · intro h m
    let g : N := ⟨m.val, m.property.2, (AC).le_normalizer m.property.1⟩
    exact h (⟨g, m.property.1⟩ : D)
  · intro h g
    exact h ⟨g.val.val, g.property, g.val.property.1⟩

variable {E H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)] [AddCommGroup V] [Module ℂ V]
  [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- The normalizer permutes joint phase eigenspaces according to its underlying
coordinate permutation.

Blueprint: unitary_shimura.type_c_phase_weyl_action
-/
theorem typeC_normalizer_maps_jointPhaseWeight
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i)) (g : N) (m : ι → ℤ) (v : V) :
    let L (i : ι) := finiteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (β i) (typeCCompactCoordinatePhase_zero i))
    let p := (typeCCompactNormalizerSignedPermutation g).right
    (∀ i, L i v = (-Complex.I * (m i : ℂ)) • v) →
      ∀ i, L i (ρ (inc g) v) = (-Complex.I * (m (p.symm i) : ℂ)) • ρ (inc g) v := by
  dsimp only
  intro hv i
  let p := (typeCCompactNormalizerSignedPermutation g).right
  obtain ⟨j, rfl⟩ := p.surjective i
  have h := finiteRepresentationDifferential_mul_of_curve_intertwines hV ρ hρ
    (β j) (β (p j)) (hs j) (hs (p j)) (typeCCompactCoordinatePhase_zero j)
    (typeCCompactCoordinatePhase_zero (p j)) (ρ (inc g))
    (fun t ↦ (map_mul ρ _ _).symm.trans
      ((congrArg ρ (typeC_normalizer_intertwines_phase g j t)).trans (map_mul ρ _ _)))
  have he := DFunLike.congr_fun h v
  simp only [Module.End.mul_apply] at he
  rw [he, hv, map_smul, Equiv.symm_apply_apply]

omit [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)] in
private theorem boundedEvenPhaseWeights_support
    (m m' : ι → ℤ) (hm : ∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2)
    (hm' : ∀ i, m' i = -2 ∨ m' i = 0 ∨ m' i = 2)
    (hd : ∀ i j, |m i - m j| ≤ 2) (hd' : ∀ i j, |m' i - m' j| ≤ 2)
    (ht : ∑ i, m i = ∑ i, m' i) :
    let s (w : ι → ℤ) := Finset.univ.filter (fun i ↦ w i ≠ 0)
    (s m).card = (s m').card ∧ ∀ i j, (i ∈ s m ↔ j ∈ s m') → m i = m' j := by
  classical
  let s (w : ι → ℤ) := Finset.univ.filter (fun i ↦ w i ≠ 0)
  have hconst (w : ι → ℤ) (hw : ∀ i, w i = -2 ∨ w i = 0 ∨ w i = 2)
      (hwd : ∀ i j, |w i - w j| ≤ 2) :
      ∃ c : ℤ, (c = -2 ∨ c = 2) ∧ ∀ i, w i = if i ∈ s w then c else 0 := by
    by_cases h : ∃ i, w i = -2
    · obtain ⟨j, hj⟩ := h
      refine ⟨-2, Or.inl rfl, fun i ↦ ?_⟩
      have hi := (abs_le.mp (hwd i j)).2
      by_cases hz : w i = 0
      · simp [s, hz]
      · have he : w i = -2 := by have := hw i; omega
        simp [s, he]
    · refine ⟨2, Or.inr rfl, fun i ↦ ?_⟩
      have hi : w i ≠ -2 := fun he ↦ h ⟨i, he⟩
      by_cases hz : w i = 0
      · simp [s, hz]
      · have he : w i = 2 := by have := hw i; omega
        simp [s, he]
  obtain ⟨c, hc, he⟩ := hconst m hm hd
  obtain ⟨c', hc', he'⟩ := hconst m' hm' hd'
  have hsum (w : ι → ℤ) (b : ℤ) (h : ∀ i, w i = if i ∈ s w then b else 0) :
      ∑ i, w i = ((s w).card : ℤ) * b := by
    calc
      ∑ i, w i = ∑ i : ι, if w i ≠ 0 then b else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and] using h i
      _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum m c he, hsum m' c' he'] at ht
  have hcard : (s m).card = (s m').card := by
    rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> omega
  refine ⟨hcard, fun i j hi ↦ ?_⟩
  change (i ∈ s m ↔ j ∈ s m') at hi
  rw [he i, he' j]
  by_cases h : i ∈ s m
  · have hpos : 0 < (s m).card := Finset.card_pos.mpr ⟨i, h⟩
    have hcc : c = c' := by
      rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> omega
    simp [h, hi.mp h, hcc]
  · have hj : j ∉ s m' := fun hj ↦ h (hi.mpr hj)
    simp [h, hj]

omit [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)] in
/-- Two bounded even tuples with pairwise differences of absolute value at
most two and equal total weight are coordinate permutations of one another.

Blueprint: unitary_shimura.type_c_phase_weyl_action
-/
theorem typeC_exists_perm_of_boundedEvenPhaseWeight_sum_eq
    (m m' : ι → ℤ) (hm : ∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2)
    (hm' : ∀ i, m' i = -2 ∨ m' i = 0 ∨ m' i = 2)
    (hd : ∀ i j, |m i - m j| ≤ 2) (hd' : ∀ i j, |m' i - m' j| ≤ 2)
    (ht : ∑ i, m i = ∑ i, m' i) : ∃ p : Equiv.Perm ι, ∀ i, m' (p i) = m i := by
  obtain ⟨hcard, he⟩ := boundedEvenPhaseWeights_support m m' hm hm' hd hd' ht
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_map_finset_eq _ _ hcard
  exact ⟨p, fun i ↦ (he i (p i) (by rw [← hp]; simp)).symm⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The compact Weyl action on the nonzero Cartan-fixed space of an irreducible
type C compact representation is irreducible if its bounded joint phase weight
spaces all have dimension at most one and span the Cartan-fixed space.

Blueprint: unitary_shimura.type_c_phase_weyl_action
-/
theorem typeC_fixedWeyl_irreducible_of_phaseLines
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i)) :
    let F := Representation.invariants ((compactNormalizerTypeRestriction AC KC ρ).comp (D).subtype)
    let W (m : ι → ℤ) := ⨅ i, (finiteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (β i) (typeCCompactCoordinatePhase_zero i))).eigenspace
        (-Complex.I * (m i : ℂ))
    let B := {m : ι → ℤ // (∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2) ∧ ∀ i j, |m i - m j| ≤ 2}
    F ≠ ⊥ → F = (⨆ m : B, W m.val) → (∀ m : B, Module.finrank ℂ (W m.val) ≤ 1) →
      Representation.IsIrreducible
        ((compactNormalizerTypeRestriction AC KC ρ).quotientToInvariants D) := by
  classical
  let := hV
  let F := Representation.invariants ((compactNormalizerTypeRestriction AC KC ρ).comp (D).subtype)
  let L (i : ι) := finiteRepresentationDifferential hV ρ hρ
    (rootCompactGenerator (β i) (typeCCompactCoordinatePhase_zero i))
  let W (m : ι → ℤ) := ⨅ i, (L i).eigenspace (-Complex.I * (m i : ℂ))
  let B := {m : ι → ℤ // (∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2) ∧ ∀ i j, |m i - m j| ≤ 2}
  let τ := (compactNormalizerTypeRestriction AC KC ρ).quotientToInvariants D
  change F ≠ ⊥ → F = (⨆ m : B, W m.val) → (∀ m : B, Module.finrank ℂ (W m.val) ≤ 1) →
    Representation.IsIrreducible τ
  intro hF hspan hdim
  let J := {m : B // W m.val ≠ ⊥}
  let P (m : J) := (W m.val.val).comap F.subtype
  have hle (m : B) : W m.val ≤ F := hspan.symm ▸ le_iSup (fun k : B ↦ W k.val) m
  have hP : ⨆ m : J, P m = ⊤ := by
    apply top_unique
    intro v _
    let x : V := v.val
    have hx : x ∈ F := v.property
    rw [hspan] at hx
    obtain ⟨f, hf, hfv⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx
    have hsum : ∑ m ∈ f.support, (⟨f m, hle m (hf m)⟩ : F) = v := by
      apply Subtype.ext
      exact (map_sum F.subtype (fun m ↦ (⟨f m, hle m (hf m)⟩ : F)) f.support).trans hfv
    rw [← hsum]
    apply Submodule.sum_mem
    intro m hm
    have hm0 : W m.val ≠ ⊥ := by
      intro he
      have hmem := hf m
      rw [he, Submodule.mem_bot] at hmem
      exact (Finsupp.mem_support_iff.mp hm) hmem
    exact Submodule.mem_iSup_of_mem (⟨m, hm0⟩ : J) (hf m)
  have hJ : Nonempty J := by
    by_contra! h
    have hbot (m : B) : W m.val = ⊥ := by
      by_contra hm
      exact h.false ⟨m, hm⟩
    apply hF
    simp [hspan, hbot]
  let : Nonempty J := hJ
  have hline (m : J) : Module.finrank ℂ (P m) = 1 := by
    have he : P m ≃ₗ[ℂ] W m.val.val :=
      { toFun := fun v ↦ ⟨v.val.val, v.property⟩
        invFun := fun v ↦ ⟨⟨v.val, hle m.val v.property⟩, v.property⟩
        left_inv := fun v ↦ rfl
        right_inv := fun v ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [he.finrank_eq]
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot m.property
    have hn : 0 < Module.finrank ℂ (W m.val.val) := Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v, hv⟩, fun he ↦ hv0 (congrArg Subtype.val he)⟩
    exact le_antisymm (hdim m.val) hn
  have eig (m : ι → ℤ) (v : V) (hv : v ∈ W m) (i : ι) :
      L i v = (-Complex.I * (m i : ℂ)) • v :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv i)
  apply Representation.isIrreducible_of_permuted_lines τ P hline hP
  · intro m m'
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot m.property
    obtain ⟨v', hv', hv0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot m'.property
    have ht := typeC_sum_phaseWeights_eq_of_irreducible hV ρ hρ hs m.val.val m'.val.val
      v v' hv0 hv0' (eig _ _ hv) (eig _ _ hv')
    obtain ⟨p, hp⟩ := typeC_exists_perm_of_boundedEvenPhaseWeight_sum_eq m.val.val m'.val.val
      m.val.property.1 m'.val.property.1 m.val.property.2 m'.val.property.2 ht
    obtain ⟨g, hg⟩ := typeCCompactNormalizerSignedPermutation_surjective (SemidirectProduct.inr p)
    have hperm : (typeCCompactNormalizerSignedPermutation g).right = p := by rw [hg]; rfl
    refine ⟨QuotientGroup.mk g, ?_⟩
    have hmap : (P m).map (τ (QuotientGroup.mk g)) ≤ P m' := by
      rintro _ ⟨x, hx, rfl⟩
      change ρ (inc g) x.val ∈ W m'.val.val
      apply (Submodule.mem_iInf _).mpr
      intro i
      apply Module.End.mem_eigenspace_iff.mpr
      have h := typeC_normalizer_maps_jointPhaseWeight hV ρ hρ hs g m.val.val x.val (eig _ _ hx) i
      dsimp only at h
      rw [hperm, ← hp (p.symm i), Equiv.apply_symm_apply] at h
      exact h
    apply Submodule.eq_of_le_of_finrank_le hmap
    have hτ : Function.Injective (τ (QuotientGroup.mk g)) := by
      apply (show Function.LeftInverse (τ ((QuotientGroup.mk g)⁻¹)) (τ (QuotientGroup.mk g)) from ?_).injective
      intro x
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [← (Submodule.equivMapOfInjective _ hτ (P m)).finrank_eq, hline, hline]
  · intro m m' hmm
    have hne : m.val.val ≠ m'.val.val := fun h ↦ hmm (Subtype.ext (Subtype.ext h))
    have he : ∃ i, (m.val.val i = 0) ≠ (m'.val.val i = 0) := by
      by_contra! h
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot m.property
      obtain ⟨v', hv', hv0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot m'.property
      have ht := typeC_sum_phaseWeights_eq_of_irreducible hV ρ hρ hs m.val.val m'.val.val
        v v' hv0 hv0' (eig _ _ hv) (eig _ _ hv')
      have hsupport := (boundedEvenPhaseWeights_support _ _ m.val.property.1
        m'.val.property.1 m.val.property.2 m'.val.property.2 ht).2
      apply hne
      funext i
      apply hsupport i i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact not_congr (Iff.of_eq (h i))
    obtain ⟨i, hi⟩ := he
    obtain ⟨g, hg, _⟩ := typeC_phaseQuarter_lifts_coordinateSign i
    let c (k : J) : ℂ := if k.val.val i = 0 then 1 else -1
    refine ⟨QuotientGroup.mk g, c, ?_, ?_⟩
    · by_cases h : m.val.val i = 0 <;> by_cases h' : m'.val.val i = 0
      · exact False.elim (hi (propext (iff_of_true h h')))
      · norm_num [c, h, h']
      · norm_num [c, h, h']
      · exact False.elim (hi (propext (iff_of_false h h')))
    · intro k x hx
      apply Subtype.ext
      change ρ (inc g) x.val = c k • x.val
      rw [hg]
      exact typeC_coordinateQuarter_apply_of_boundedEvenWeight hV ρ hρ i (hs i) _
        (k.val.property.1 i) _ (eig _ _ hx i)

set_option backward.isDefEq.respectTransparency false in
/-- When the bounded phase spaces span the Cartan-fixed space and have
dimension at most one, the corresponding spherical multiplicity is irreducible.

Blueprint: unitary_shimura.type_c_phase_weyl_action
-/
theorem typeC_sphericalMultiplicity_irreducible_of_phaseLines
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i)) :
    let F := Representation.invariants (ρ.comp (Subgroup.inclusion (inf_le_right : AC ⊓ KC ≤ KC)))
    let W (m : ι → ℤ) := ⨅ i, (finiteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (β i) (typeCCompactCoordinatePhase_zero i))).eigenspace
        (-Complex.I * (m i : ℂ))
    let B := {m : ι → ℤ // (∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2) ∧ ∀ i j, |m i - m j| ≤ 2}
    F ≠ ⊥ → F = (⨆ m : B, W m.val) → (∀ m : B, Module.finrank ℂ (W m.val) ≤ 1) →
      Representation.IsIrreducible
        (compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion AC KC)) := by
  classical
  let := hV
  let : Finite ↥(AC ⊓ KC) := finite_typeCCompactCartanIntersection
  let e := (normalizerCartanIntersectionEquiv AC KC).trans (MulEquiv.subgroupCongr (inf_comm KC AC))
  let : Finite ↥D := Finite.of_equiv ↥(AC ⊓ KC) e.symm.toEquiv
  let : Fintype ↥D := Fintype.ofFinite _
  let : Invertible (Fintype.card ↥D : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  dsimp only
  intro hF hspan hdim
  have he := typeC_normalizer_invariants_eq_cartan_invariants ρ
  let σ := (compactNormalizerTypeRestriction AC KC ρ).quotientToInvariants D
  let : Representation.IsIrreducible σ :=
    typeC_fixedWeyl_irreducible_of_phaseLines hV ρ hρ hs (he ▸ hF) (he.trans hspan) hdim
  let : Representation.IsIrreducible σ.dual := (irreducible_dual_iff σ).mpr inferInstance
  let f := sphericalCompactMultiplicityEquivDualInvariants AC KC ρ
  apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
  exact IsSimpleModule.congr (LinearEquiv.ofBijective
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _ f.toIntertwiningMap) f.bijective)

end Langlands.RealCoveringGroups
