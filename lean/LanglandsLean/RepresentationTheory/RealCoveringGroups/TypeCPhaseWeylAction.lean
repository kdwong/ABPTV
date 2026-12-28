import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPhaseHighestWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCDoubleEdgeRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicSimultaneousWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.CentralCharacters.CentralCharacterExistence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCentralCharacter
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SphericalMultiplicityDualInvariants
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactMultiplicityIrreducibility

/-! # Phase weights and the compact symplectic Weyl action -/

noncomputable section

open Matrix
open scoped Matrix ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "KC" => symplecticOrthogonalSubgroup ι
local notation "AC" => symplecticDiagonalMatrixSubgroup ι

/-- The standard coordinate phases, with codomain the compact symplectic group.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
def typeCCompactPhases : Multiplicative (ι → ℝ) →* KC :=
  symplecticCoordinateRotations.codRestrict KC (fun t ↦
    symplecticCoordinateRotations_mem_orthogonal t.toAdd)

/-- The phase rotation in one coordinate plane.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
def typeCCompactCoordinatePhase (i : ι) (t : ℝ) : KC :=
  typeCCompactPhases (Multiplicative.ofAdd (Pi.single i t))

local notation "β" => (typeCCompactCoordinatePhase (ι := ι))

theorem typeCCompactCoordinatePhase_add (i : ι) (s t : ℝ) : β i (s + t) = β i s * β i t := by
  unfold typeCCompactCoordinatePhase
  rw [← typeCCompactPhases.map_mul]; apply congrArg typeCCompactPhases
  apply Multiplicative.toAdd.injective
  change (Pi.single i (s + t) : ι → ℝ) = (Pi.single i s : ι → ℝ) + (Pi.single i t : ι → ℝ)
  exact Pi.single_add (f := fun _ : ι ↦ ℝ) i s t

/-- The coordinate phase at angle zero is the identity.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
@[simp] theorem typeCCompactCoordinatePhase_zero (i : ι) : β i 0 = 1 := by
  change typeCCompactPhases (Multiplicative.ofAdd (Pi.single i (0 : ℝ))) = 1; rw [Pi.single_zero]
  exact map_one typeCCompactPhases

local notation "phase_zero" => typeCCompactCoordinatePhase_zero

theorem typeCCompactCoordinatePhase_period (i : ι) : β i (2 * Real.pi) = 1 :=
  Subtype.ext (symplecticCoordinateRotation_period i)

private theorem phase_commute (i j : ι) (s t : ℝ) : Commute (β i s) (β j t) := by
  change β i s * β j t = β j t * β i s
  unfold typeCCompactCoordinatePhase
  rw [← typeCCompactPhases.map_mul, ← typeCCompactPhases.map_mul, mul_comm]

private theorem phase_halfTurn_mem (i : ι) : (β i Real.pi).val ∈ AC := by
  change (symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single i Real.pi))).val.IsDiag
  intro j k hjk
  rcases j with j | j <;> rcases k with k | k <;>
    by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp_all [symplecticCoordinateRotations, Matrix.diagonal, Matrix.fromBlocks, Pi.single_apply]

private theorem phase_exists_halfTurn_product (g : KC) (hg : g.val ∈ AC) :
    ∃ k : ι → ℤ, g = typeCCompactPhases
      (∏ i, (Multiplicative.ofAdd (Pi.single i Real.pi)) ^ (k i)) := by
  have horth := (Matrix.mem_orthogonalGroup_iff (ι ⊕ ι) ℝ).mp g.property
  obtain ⟨k, hk⟩ := (mem_range_symplecticCorootSigns_iff g.val).mpr ⟨hg, horth⟩
  refine ⟨k.toAdd, ?_⟩
  have hp : (∏ i, (Multiplicative.ofAdd (Pi.single i Real.pi)) ^ (k.toAdd i)) =
      Multiplicative.ofAdd (fun i ↦ (k.toAdd i : ℝ) * Real.pi) := by
    apply Multiplicative.toAdd.injective; funext j
    simp [toAdd_prod, toAdd_zpow, Finset.sum_apply, Pi.single_apply, zsmul_eq_mul, mul_ite]
  rw [hp]; apply Subtype.ext
  change g.val = symplecticCoordinateRotations
    (Multiplicative.ofAdd (fun i ↦ (k.toAdd i : ℝ) * Real.pi))
  rw [← hk]
  exact (DFunLike.congr_fun (symplecticCoordinateRotations_comp_halfTurnAngles (ι := ι)) k).symm

set_option maxHeartbeats 750000 in
private theorem phaseFixed_eq_iInf
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ KC V) :
    let M := AC ⊓ KC
    let inc : M →* KC := Subgroup.inclusion inf_le_right
    Representation.invariants (ρ.comp inc) = ⨅ i, Module.End.eigenspace (ρ (β i Real.pi)) 1 := by
  let M := AC ⊓ KC
  let inc : M →* KC := Subgroup.inclusion inf_le_right
  apply Submodule.ext; intro v
  change v ∈ Representation.invariants (ρ.comp inc) ↔
    v ∈ ⨅ i, Module.End.eigenspace (ρ (β i Real.pi)) 1
  rw [Representation.mem_invariants, Submodule.mem_iInf]
  constructor
  · intro hv i; apply Module.End.mem_eigenspace_iff.mpr; rw [one_smul]
    exact hv ⟨(β i Real.pi).val, phase_halfTurn_mem i, (β i Real.pi).property⟩
  · intro hv g
    let k : KC := ⟨g.val, g.property.2⟩
    change ρ k v = v
    obtain ⟨m, hm⟩ := phase_exists_halfTurn_product k g.property.1
    let r := (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ V).toMonoidHom.comp
      (Representation.asGroupHom (ρ.comp typeCCompactPhases))
    let P := (MulAction.stabilizer (V ≃ₗ[ℂ] V) v).comap r
    have hp : (∏ i, (Multiplicative.ofAdd (Pi.single i Real.pi)) ^ (m i)) ∈ P :=
      P.prod_mem fun i _ ↦ P.zpow_mem (by
        change ρ (β i Real.pi) v = v
        simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp (hv i)) (m i)
    rw [hm]; exact hp

variable {E H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

variable (hV : Module.Finite ℂ V)
variable (ρ : Representation ℂ (symplecticOrthogonalSubgroup ι) V)
variable (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)

section PhaseNormalizer

local notation "Sp" => Matrix.symplecticGroup ι ℝ
local notation "N" => (KC ⊓ Subgroup.normalizer (AC : Set Sp) : Subgroup Sp)
local notation "inc" => Subgroup.inclusion (inf_le_left : N ≤ KC)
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

set_option backward.isDefEq.respectTransparency false in
/-- The normalizer permutes joint phase eigenspaces according to its underlying
coordinate permutation.

Blueprint: unitary_shimura.type_c_phase_weyl_action
-/
theorem typeC_normalizer_maps_jointPhaseWeight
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

end PhaseNormalizer

/-- A vector annihilated by every coordinate phase tangent is fixed by
the diagonal sign subgroup. -/
theorem typeC_cartanFixed_of_zeroPhaseWeight
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (v : V) (hv : ∀ i, finiteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (β i) (typeCCompactCoordinatePhase_zero i)) v = 0) :
    v ∈ Representation.invariants (ρ.comp (Subgroup.inclusion (inf_le_right : AC ⊓ KC ≤ KC))) := by
  rw [phaseFixed_eq_iInf, Submodule.mem_iInf]; intro i; apply Module.End.mem_eigenspace_iff.mpr
  simpa using oneParameter_apply_of_eigenvector hV ρ hρ (β i) (hs i)
    (typeCCompactCoordinatePhase_zero i) (typeCCompactCoordinatePhase_add i) v 0
    (by simpa [finiteRepresentationDifferential_apply] using hv i) Real.pi

set_option maxHeartbeats 1700000 in
/-- In a smooth representation with level at most two on each coordinate
phase, the diagonal compact Cartan fixed space is the sum of the
simultaneous phase spaces with weights in $\{-2,0,2\}$.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
theorem typeC_spherical_fixed_eq_iSup_boundedEvenPhaseWeights
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (β i) (phase_zero i))).HasEigenvalue z → ‖z‖ ≤ 2) :
    let M := AC ⊓ KC
    let ρM := ρ.comp (Subgroup.inclusion (inf_le_right : M ≤ KC))
    let D (i : ι) := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (β i) (phase_zero i))
    Representation.invariants ρM = ⨆ m : {m : ι → ℤ // ∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2},
        ⨅ i, (D i).eigenspace (-Complex.I * (m.val i : ℂ)) := by
  have h := periodic_halfTurnFixed_eq_iSup_boundedEvenWeights (I := I) (K := ↥KC) (ι := ι)
    hV ρ hρ β hs phase_zero typeCCompactCoordinatePhase_add typeCCompactCoordinatePhase_period phase_commute hl
  dsimp only at h ⊢; exact (phaseFixed_eq_iInf ρ).trans h

variable [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup ι)]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- The level bound on a short difference rotation bounds the difference
of the two corresponding coordinates of any simultaneous phase weight.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
theorem typeC_abs_phaseWeight_sub_le_two
    (i j : ι) (hij : i ≠ j)
    (hsi : ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i)) (hsj : ContMDiff 𝓘(ℝ, ℝ) I ∞ (β j))
    (α : ℝ → KC) (hsα : ContMDiff 𝓘(ℝ, ℝ) I ∞ α) (h0α : α 0 = 1)
    (hα : ∀ t, (α t).val = symplecticBlockInclusion (symplecticPairEquiv i j hij)
      (symplecticPlaneRotation t))
    (hlα : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator α h0α)).HasEigenvalue z → ‖z‖ ≤ 2)
    (v : V) (hv : v ≠ 0) (a b : ℤ)
    (ha : finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (β i) (phase_zero i)) v =
      (-Complex.I * (a : ℂ)) • v)
    (hb : finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (β j) (phase_zero j)) v =
      (-Complex.I * (b : ℂ)) • v) : |a - b| ≤ 2 := by
  obtain ⟨_, u, hu⟩ := typeC_compactDoubleEdge_curve_conjugacies (symplecticPairEquiv i j hij)
    α (β i) (β j) hα (by intro t; simp only [symplecticPairEquiv_zero]; rfl)
    (by intro t; simp only [symplecticPairEquiv_one]; rfl)
  let η (t : ℝ) := β i t * β j (-t)
  have hsη : ContMDiff 𝓘(ℝ, ℝ) I ∞ η := hsi.mul (hsj.comp contDiff_neg.contMDiff)
  have h0η : η 0 = 1 := by simp [η]
  have hgen : rootCompactGenerator (I := I) η h0η =
      rootCompactGenerator (β i) (phase_zero i) - rootCompactGenerator (β j) (phase_zero j) := by
    have hrev : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t ↦ β j (-t)) := hsj.comp contDiff_neg.contMDiff
    have hrev₀ : β j (-(0 : ℝ)) = 1 := by simp
    have hm := mfderiv_mul_at_zero_apply hsi hrev (phase_zero i) hrev₀ (1 : ℝ)
    change rootCompactGenerator (I := I) η h0η = rootCompactGenerator (β i) (phase_zero i) +
      rootCompactGenerator (I := I) (fun t ↦ β j (-t)) hrev₀ at hm
    rw [rootCompactGenerator_reverse (β j) hsj (phase_zero j), ← sub_eq_add_neg] at hm; exact hm
  have hη : imaginaryFiniteRepresentationDifferential hV ρ hρ (rootCompactGenerator η h0η) v =
      ((a - b : ℤ) : ℂ) • v := by
    rw [imaginaryFiniteRepresentationDifferential_apply]
    change Complex.I • (finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator η h0η)) v = _
    rw [hgen, map_sub, LinearMap.sub_apply, ha, hb,
      smul_sub, smul_smul, smul_smul, ← sub_smul, Int.cast_sub]
    congr 1
    simp only [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have he := Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hη, hv⟩
  have hbnd := rotationSpectralNormBound_of_conjugate_time_sign hV ρ hρ
    α η hsα hsη h0α h0η u 1 (Or.inl rfl)
    (fun t ↦ by simpa only [one_mul] using hu t) 2 hlα _ he
  rw [Complex.norm_intCast] at hbnd
  exact_mod_cast hbnd

variable (hs : ∀ i : ι, ContMDiff 𝓘(ℝ, ℝ) I ∞ (typeCCompactCoordinatePhase i))
variable (hl : ∀ (i : ι) z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
    (rootCompactGenerator (typeCCompactCoordinatePhase i)
      (typeCCompactCoordinatePhase_zero i))).HasEigenvalue z → ‖z‖ ≤ 2)
variable (α : ∀ i j : ι, i ≠ j → ℝ → symplecticOrthogonalSubgroup ι)
variable
  (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
  (h0α : ∀ i j hij, α i j hij 0 = 1)
  (hα : ∀ i j hij t, (α i j hij t).val =
    symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t))
  (hlα : ∀ i j hij z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
    (rootCompactGenerator (α i j hij) (h0α i j hij))).HasEigenvalue z → ‖z‖ ≤ 2)

include hs hl α hsα h0α hα hlα in

set_option backward.isDefEq.respectTransparency false in
/-- The long and short rotation level bounds constrain all simultaneous
integral phase weights, including those of vectors outside the Cartan-fixed
space.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
theorem typeC_integralPhaseWeight_level_bounds
    (m : ι → ℤ) (v : V) (hv : v ≠ 0)
    (he : ∀ i, finiteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (β i) (phase_zero i)) v = (-Complex.I * (m i : ℂ)) • v) :
    (∀ i, |m i| ≤ 2) ∧ ∀ i j, |m i - m j| ≤ 2 := by
  constructor
  · intro i
    have h := he i
    change finiteOrbitDerivative hV ρ v (rootCompactGenerator (β i) (phase_zero i)) = _ at h
    have hm : (imaginaryFiniteRepresentationDifferential hV ρ hρ
        (rootCompactGenerator (β i) (phase_zero i))).HasEigenvalue (m i : ℂ) := by
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv⟩
      rw [imaginaryFiniteRepresentationDifferential_apply, h, smul_smul, ← mul_assoc,
        mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    have hb := hl i _ hm
    rw [Complex.norm_intCast] at hb
    exact_mod_cast hb
  · intro i j
    by_cases hij : i = j
    · simp [hij]
    exact typeC_abs_phaseWeight_sub_le_two hV ρ hρ i j hij (hs i) (hs j) (α i j hij)
      (hsα i j hij) (h0α i j hij) (hα i j hij) (hlα i j hij) v hv _ _ (he i) (he j)

include hs hl α hsα h0α hα hlα in

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- Under the long and short level bounds, the compact Cartan fixed space
is spanned by the joint phase spaces with coordinates in $\{-2,0,2\}$
whose pairwise differences have absolute value at most two.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
theorem typeC_spherical_fixed_eq_iSup_phaseWeights_of_level_two :
    let M := AC ⊓ KC
    let ρM := ρ.comp (Subgroup.inclusion (inf_le_right : M ≤ KC))
    let D (i : ι) := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (β i) (phase_zero i))
    Representation.invariants ρM =
      ⨆ m : {m : ι → ℤ // (∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2) ∧ ∀ i j, |m i - m j| ≤ 2},
        ⨅ i, (D i).eigenspace (-Complex.I * (m.val i : ℂ)) := by
  let D (i : ι) := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (β i) (phase_zero i))
  let A := {m : ι → ℤ // ∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2}
  let B := {m : ι → ℤ // (∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2) ∧ ∀ i j, |m i - m j| ≤ 2}
  let W (m : ι → ℤ) := ⨅ i, (D i).eigenspace (-Complex.I * (m i : ℂ))
  have h := typeC_spherical_fixed_eq_iSup_boundedEvenPhaseWeights hV ρ hρ hs hl
  dsimp only at h ⊢; rw [h]; change (⨆ m : A, W m.val) = ⨆ m : B, W m.val; apply le_antisymm
  · apply iSup_le; intro m v hv
    by_cases hv0 : v = 0
    · simpa only [hv0] using (⨆ m : B, W m.val).zero_mem
    have hw (i : ι) : D i v = (-Complex.I * (m.val i : ℂ)) • v :=
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv i)
    have hb := (typeC_integralPhaseWeight_level_bounds hV ρ hρ hs hl α hsα h0α hα hlα
      m.val v hv0 hw).2
    exact le_iSup (fun m : B ↦ W m.val) ⟨m.val, m.property, hb⟩ hv
  · exact iSup_le (fun m : B ↦ le_iSup (fun m : A ↦ W m.val) ⟨m.val, m.property.1⟩)

end Langlands.RealCoveringGroups
