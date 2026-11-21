import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMatrixHighestWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPhaseWeylAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationIrreducibility
import Mathlib.Data.Fin.Tuple.Sort

/-! # Dimensions of type C phase spaces of nonzero total weight -/

noncomputable section

open Matrix
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {E H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup (Fin n))]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup (Fin n))]
  [T2Space ↥(symplecticOrthogonalSubgroup (Fin n))]
  [ConnectedSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local notation "J" => Fin n
local notation "KC" => symplecticOrthogonalSubgroup (Fin n)
local notation "AC" => symplecticDiagonalMatrixSubgroup (Fin n)
local notation "𝔨" => GroupLieAlgebra I KC
local notation "L" => Matrix (Fin n) (Fin n) ℂ
local notation "β" => (typeCCompactCoordinatePhase (ι := Fin n))
local notation "Z" => (fun i : Fin n ↦ rootCompactGenerator (I := I) (β i)
  (typeCCompactCoordinatePhase_zero i))

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance : LieGroup I (minSmoothness ℝ 3) ↥(symplecticOrthogonalSubgroup (Fin n)) :=
  LieGroup.of_le (n := ∞) ENat.LEInfty.out

set_option backward.isDefEq.respectTransparency false in
private theorem isIrreducible_transportedCompactDifferential
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L) :
    let A := complexifiedFiniteRepresentationLieHom hV ρ hρ
    let f := A.comp e.symm.toLieHom
    letI : LieRingModule L V := LieRingModule.compLieHom V f
    LieModule.IsIrreducible ℂ L V := by
  let A := complexifiedFiniteRepresentationLieHom hV ρ hρ
  let : LieRingModule (ℂ ⊗[ℝ] 𝔨) V := LieRingModule.compLieHom V A
  let : LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] 𝔨) V :=
    isIrreducible_complexifiedFiniteRepresentation hV ρ hρ
  let f := A.comp e.symm.toLieHom
  let : LieRingModule L V := LieRingModule.compLieHom V f
  change LieModule.IsIrreducible ℂ L V
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ KC) ρ.asModule
  apply LieModule.IsIrreducible.mk
  intro S hS
  let S' : LieSubmodule ℂ (ℂ ⊗[ℝ] 𝔨) V :=
    { S.toSubmodule with
      lie_mem := fun {X v} hv ↦ by
        have h := S.lie_mem (x := e X) hv
        change A (e.symm (e X)) v ∈ S.toSubmodule at h
        rw [e.symm_apply_apply] at h
        exact h }
  have hS' : S' ≠ ⊥ := fun h ↦ hS (LieSubmodule.toSubmodule_injective
    (show S.toSubmodule = ⊥ from congrArg (fun P : LieSubmodule ℂ (ℂ ⊗[ℝ] 𝔨) V ↦
      P.toSubmodule) h))
  exact LieSubmodule.toSubmodule_injective
    (show S.toSubmodule = ⊤ from congrArg (fun P : LieSubmodule ℂ (ℂ ⊗[ℝ] 𝔨) V ↦
      P.toSubmodule) ((eq_bot_or_eq_top S').resolve_left hS'))


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- An irreducible compact type C representation with the long and short
coordinate level bounds has one-dimensional nonzero bounded even phase
spaces of nonzero total weight, provided the identification of the
complexified compact Lie algebra with matrices carries the imaginary
phase tangents to the diagonal matrix units.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem typeC_finrank_phaseWeight_le_one_of_sum_ne_zero
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ (Z i)).HasEigenvalue z → ‖z‖ ≤ 2)
    (α : ∀ i j : J, i ≠ j → ℝ → KC)
    (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
    (h0α : ∀ i j hij, α i j hij 0 = 1)
    (hα : ∀ i j hij t, (α i j hij t).val =
      symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t))
    (hlα : ∀ i j hij z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (α i j hij) (h0α i j hij))).HasEigenvalue z → ‖z‖ ≤ 2)
    (m : J → ℤ) (hm : ∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2)
    (hd : ∀ i j, |m i - m j| ≤ 2) (ht : ∑ i, m i ≠ 0) :
    Module.finrank ℂ (⨅ i, (finiteRepresentationDifferential hV ρ hρ (Z i)).eigenspace
      (-Complex.I * (m i : ℂ)) : Submodule ℂ V) ≤ 1 := by
  classical
  let := hV
  let A := complexifiedFiniteRepresentationLieHom hV ρ hρ
  let : LieRingModule (ℂ ⊗[ℝ] 𝔨) V := LieRingModule.compLieHom V A
  let : LieModule ℂ (ℂ ⊗[ℝ] 𝔨) V := LieModule.compLieHom V A
  let : LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] 𝔨) V :=
    isIrreducible_complexifiedFiniteRepresentation hV ρ hρ
  let f := A.comp e.symm.toLieHom
  let : LieRingModule L V := LieRingModule.compLieHom V f
  let : LieModule ℂ L V := LieModule.compLieHom V f
  let : LieModule.IsIrreducible ℂ L V :=
    isIrreducible_transportedCompactDifferential hV ρ hρ e
  have haction (i : J) (v : V) : ⁅Matrix.single i i (1 : ℂ), v⁆ =
      Complex.I • finiteRepresentationDifferential hV ρ hρ (Z i) v := by
    change A (e.symm (Matrix.single i i 1)) v = _
    rw [← he i, e.symm_apply_apply]
    rfl
  have hweight (i : J) (z : ℤ) (v : V) :
      ⁅Matrix.single i i (1 : ℂ), v⁆ = (z : ℂ) • v ↔
      finiteRepresentationDifferential hV ρ hρ (Z i) v = (-Complex.I * (z : ℂ)) • v := by
    rw [haction]
    constructor
    · intro h
      have h' := congrArg (fun w : V ↦ -Complex.I • w) h
      simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using h'
    · intro h
      rw [h, smul_smul, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hlevel (w : J → ℤ) (v : V) (hv : v ≠ 0)
      (hw : ∀ k, ⁅Matrix.single k k (1 : ℂ), v⁆ = (w k : ℂ) • v) :
      (∀ k, |w k| ≤ 2) ∧ ∀ k l, |w k - w l| ≤ 2 :=
    typeC_integralPhaseWeight_level_bounds hV ρ hρ hs hl α hsα h0α hα hlα w v hv
      (fun i ↦ (hweight i (w i) v).mp (hw i))
  let W (w : J → ℤ) := ⨅ i, (finiteRepresentationDifferential hV ρ hρ (Z i)).eigenspace
    (-Complex.I * (w i : ℂ))
  let p : Equiv.Perm J := Tuple.sort (fun i ↦ (OrderDual.toDual (m i) : ℤᵒᵈ))
  let w := m ∘ p
  have hw : Antitone w := Tuple.monotone_sort (fun i ↦ (OrderDual.toDual (m i) : ℤᵒᵈ))
  have hline : Module.finrank ℂ (W w) ≤ 1 := by
    have hEq : W w = ⨅ i, (LieModule.toEnd ℂ L V (Matrix.single i i (1 : ℂ))).eigenspace
        (w i : ℂ) := by
      apply iInf_congr
      intro i
      apply Submodule.ext
      intro v
      simp only [Module.End.mem_eigenspace_iff]
      exact (hweight i (w i) v).symm
    rw [hEq]
    let a (i : J) : ℝ := -(i.val : ℝ)
    have ha : StrictAnti a := fun i j hij ↦ neg_lt_neg (by exact_mod_cast (show i.val < j.val from hij))
    by_cases h : ∃ j, m j = 2
    · obtain ⟨j, hj⟩ := h
      apply typeC_finrank_diagonalWeight_le_one_of_positive_support a ha hlevel w _ _ hw
      · intro i
        have hmi := hm (p i)
        have hdi := (abs_le.mp (hd j (p i))).2
        change m (p i) = 0 ∨ m (p i) = 2
        omega
      · exact ⟨p.symm j, by simpa [w] using hj⟩
    · have h' : ∃ j, m j = -2 := by
        by_contra! hn
        apply ht
        apply Finset.sum_eq_zero
        intro i _
        have he := hm i
        have hp : m i ≠ 2 := fun hi ↦ h ⟨i, hi⟩
        have hn' : m i ≠ -2 := hn i
        omega
      obtain ⟨j, hj⟩ := h'
      apply typeC_finrank_diagonalWeight_le_one_of_negative_support a ha hlevel w _ _ hw
      · intro i
        have hmi := hm (p i)
        have hpi : m (p i) ≠ 2 := fun hi ↦ h ⟨p i, hi⟩
        change m (p i) = 0 ∨ m (p i) = -2
        omega
      · exact ⟨p.symm j, by simpa [w] using hj⟩
  obtain ⟨g, hg⟩ := typeCCompactNormalizerSignedPermutation_surjective (SemidirectProduct.inr p.symm)
  let N := KC ⊓ Subgroup.normalizer (AC : Set (Matrix.symplecticGroup J ℝ))
  let inc : N →* KC := Subgroup.inclusion inf_le_left
  have hg' : (typeCCompactNormalizerSignedPermutation g).right = p.symm := by rw [hg]; rfl
  let T := ρ (inc g)
  have hT : (W m).map T ≤ W w := by
    rintro _ ⟨v, hv, rfl⟩
    apply (Submodule.mem_iInf _).mpr
    intro i
    apply Module.End.mem_eigenspace_iff.mpr
    have h := typeC_normalizer_maps_jointPhaseWeight hV ρ hρ hs g m v
      (fun j ↦ Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv j)) i
    dsimp only at h
    rw [hg', Equiv.symm_symm] at h
    exact h
  have hi : Function.Injective T := by
    apply (show Function.LeftInverse (ρ (inc g)⁻¹) T from ?_).injective
    intro v
    change ρ (inc g)⁻¹ (ρ (inc g) v) = v
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  exact ((Submodule.equivMapOfInjective T hi (W m)).finrank_eq.le.trans
    (Submodule.finrank_mono hT)).trans hline

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- Under the compact matrix Lie algebra comparison, a nonzero-total phase
weight in the Cartan-fixed space gives irreducibility of the entire spherical
multiplicity of the compact type.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem typeC_sphericalMultiplicity_irreducible_of_phaseSum_ne_zero
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ (Z i)).HasEigenvalue z → ‖z‖ ≤ 2)
    (α : ∀ i j : J, i ≠ j → ℝ → KC)
    (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
    (h0α : ∀ i j hij, α i j hij 0 = 1)
    (hα : ∀ i j hij t, (α i j hij t).val =
      symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t))
    (hlα : ∀ i j hij z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (α i j hij) (h0α i j hij))).HasEigenvalue z → ‖z‖ ≤ 2)
    (m : J → ℤ) (hm : ∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2)
    (hd : ∀ i j, |m i - m j| ≤ 2) (ht : ∑ i, m i ≠ 0)
    (v : V) (hv : v ≠ 0) (hvweight : ∀ i, finiteRepresentationDifferential hV ρ hρ (Z i) v =
      (-Complex.I * (m i : ℂ)) • v) :
    Representation.IsIrreducible
      (compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion AC KC)) := by
  let := hV
  let W (w : J → ℤ) := ⨅ i, (finiteRepresentationDifferential hV ρ hρ (Z i)).eigenspace
    (-Complex.I * (w i : ℂ))
  let B := {w : J → ℤ // (∀ i, w i = -2 ∨ w i = 0 ∨ w i = 2) ∧ ∀ i j, |w i - w j| ≤ 2}
  have hspan := typeC_spherical_fixed_eq_iSup_phaseWeights_of_level_two hV ρ hρ hs hl α hsα h0α hα hlα
  dsimp only at hspan
  refine typeC_sphericalMultiplicity_irreducible_of_phaseLines hV ρ hρ hs ?_ hspan ?_
  · intro hbot
    have hmem : v ∈ W m := (Submodule.mem_iInf _).mpr
      (fun i ↦ Module.End.mem_eigenspace_iff.mpr (hvweight i))
    have hs' : v ∈ ⨆ w : B, W w.val := Submodule.mem_iSup_of_mem (⟨m, hm, hd⟩ : B) hmem
    rw [← hspan, hbot, Submodule.mem_bot] at hs'
    exact hv hs'
  · intro w
    change Module.finrank ℂ (W w.val) ≤ 1
    by_cases hw : W w.val = ⊥
    · rw [hw, finrank_bot]
      exact Nat.zero_le 1
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
    have hxe (i : J) : finiteRepresentationDifferential hV ρ hρ (Z i) x =
        (-Complex.I * (w.val i : ℂ)) • x :=
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx i)
    have hsum := typeC_sum_phaseWeights_eq_of_irreducible hV ρ hρ hs w.val m x v hx0 hv hxe hvweight
    exact typeC_finrank_phaseWeight_le_one_of_sum_ne_zero hV ρ hρ e he hs hl α hsα h0α hα hlα
      w.val w.property.1 w.property.2 (fun h ↦ ht (hsum.symm.trans h))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
omit [ConnectedSpace ↥(symplecticOrthogonalSubgroup (Fin n))] in
/-- For a compact type C representation with a nonzero vector of zero phase
weight, the coordinate bounds give a dominant highest weight of the
complexified action with equally many entries $1$ and $-1$.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem typeC_exists_compactHighestWeightVector_of_zero_phaseWeight
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ (Z i)).HasEigenvalue z → ‖z‖ ≤ 2)
    (α : ∀ i j : J, i ≠ j → ℝ → KC)
    (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
    (h0α : ∀ i j hij, α i j hij 0 = 1)
    (hα : ∀ i j hij t, (α i j hij t).val =
      symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t))
    (hlα : ∀ i j hij z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (α i j hij) (h0α i j hij))).HasEigenvalue z → ‖z‖ ≤ 2)
    (u : V) (hu : u ≠ 0)
    (huweight : ∀ i, finiteRepresentationDifferential hV ρ hρ (Z i) u = 0) :
    let f := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom
    ∃ (m : J → ℤ) (v : V), v ≠ 0 ∧
      (∀ i, f (Matrix.single i i 1) v = (m i : ℂ) • v) ∧
      (∀ i j : J, i < j → f (Matrix.single i j 1) v = 0) ∧ Antitone m ∧
      (∀ i, m i = -1 ∨ m i = 0 ∨ m i = 1) ∧
      (Finset.univ.filter fun i ↦ m i = 1).card =
        (Finset.univ.filter fun i ↦ m i = -1).card := by
  let := hV
  let A := complexifiedFiniteRepresentationLieHom hV ρ hρ
  let f := A.comp e.symm.toLieHom
  let : LieRingModule L V := LieRingModule.compLieHom V f
  let : LieModule ℂ L V := LieModule.compLieHom V f
  have haction (i : J) (v : V) : ⁅Matrix.single i i (1 : ℂ), v⁆ =
      Complex.I • finiteRepresentationDifferential hV ρ hρ (Z i) v := by
    change A (e.symm (Matrix.single i i 1)) v = _
    rw [← he i, e.symm_apply_apply]
    rfl
  have hweight (i : J) (z : ℤ) (v : V) :
      ⁅Matrix.single i i (1 : ℂ), v⁆ = (z : ℂ) • v ↔
      finiteRepresentationDifferential hV ρ hρ (Z i) v = (-Complex.I * (z : ℂ)) • v := by
    rw [haction]
    constructor
    · intro h
      have h' := congrArg (fun w : V ↦ -Complex.I • w) h
      simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using h'
    · intro h
      rw [h, smul_smul, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hu' (i : J) : finiteRepresentationDifferential hV ρ hρ (Z i) u =
      (-Complex.I * (((0 : J → ℤ) i : ℤ) : ℂ)) • u := by simpa using huweight i
  let a (i : J) : ℝ := -(i.val : ℝ)
  have ha : StrictAnti a := fun i j hij ↦ neg_lt_neg
    (by exact_mod_cast (show i.val < j.val from hij))
  refine exists_typeC_highestWeightVector_of_zero_total a ha
    ⟨0, u, hu, fun i ↦ (hweight i 0 u).mpr (hu' i)⟩ ?_
  intro m v hv hw
  have hphase (i : J) := (hweight i (m i) v).mp (hw i)
  have ⟨hb, hd⟩ :=
    typeC_integralPhaseWeight_level_bounds hV ρ hρ hs hl α hsα h0α hα hlα m v hv hphase
  refine ⟨hb, hd, ?_⟩
  simpa using typeC_sum_phaseWeights_eq_of_irreducible hV ρ hρ hs m 0 v u hv hu hphase hu'

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Two irreducible smooth representations of the connected compact subgroup
with the same highest weight for the transported matrix Lie algebra action
are equivalent as compact representations.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem exists_typeC_compactRepresentationEquiv_of_same_highestWeight
    {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ KC V) (σ : Representation ℂ KC W)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hW σ)
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (m : J → ℤ) (v : V) (w : W) (hv : v ≠ 0) (hw : w ≠ 0) :
    let D := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom
    let F := (complexifiedFiniteRepresentationLieHom hW σ hσ).comp e.symm.toLieHom
    (∀ i, D (Matrix.single i i 1) v = (m i : ℂ) • v) →
    (∀ i, F (Matrix.single i i 1) w = (m i : ℂ) • w) →
    (∀ i j : J, i < j → D (Matrix.single i j 1) v = 0) →
    (∀ i j : J, i < j → F (Matrix.single i j 1) w = 0) →
    ∃ f : ρ.Equiv σ, f v = w := by
  intro D F hvD hwD hvU hwU
  let : LieRingModule L V := LieRingModule.compLieHom V D
  let : LieRingModule L W := LieRingModule.compLieHom W F
  let : LieModule ℂ L V := LieModule.compLieHom V D
  let : LieModule ℂ L W := LieModule.compLieHom W F
  let : LieModule.IsIrreducible ℂ L V := isIrreducible_transportedCompactDifferential hV ρ hρ e
  let : LieModule.IsIrreducible ℂ L W := isIrreducible_transportedCompactDifferential hW σ hσ e
  let a (i : J) : ℝ := -(i.val : ℝ)
  have ha : StrictAnti a := fun i j hij ↦ neg_lt_neg
    (by exact_mod_cast (show i.val < j.val from hij))
  obtain ⟨f, hf⟩ := exists_matrixLieModuleEquiv_of_same_highestWeight a ha m v w hv hw
    hvD hwD hvU hwU
  have hdiff (X : 𝔨) (x : V) :
      f (finiteRepresentationDifferential hV ρ hρ X x) =
        finiteRepresentationDifferential hW σ hσ X (f x) := by
    have h := f.map_lie (e ((1 : ℂ) ⊗ₜ[ℝ] X)) x
    change f (complexifiedFiniteRepresentationLieHom hV ρ hρ (e.symm (e ((1 : ℂ) ⊗ₜ[ℝ] X))) x) =
      complexifiedFiniteRepresentationLieHom hW σ hσ (e.symm (e ((1 : ℂ) ⊗ₜ[ℝ] X))) (f x) at h
    rw [e.symm_apply_apply, complexifiedFiniteRepresentationLieHom_apply,
      complexifiedFiniteRepresentationLieHom_apply] at h
    simpa only [complexifiedFiniteRepresentationDifferential_tmul, one_smul] using h
  refine ⟨Representation.Equiv.mk f.toLinearEquiv (fun g ↦ ?_), hf⟩
  apply LinearMap.ext
  intro x
  exact isIntertwining_of_finiteRepresentationDifferential hV hW ρ σ hρ hσ f.toLinearEquiv.toLinearMap
    hdiff g x

set_option backward.isDefEq.respectTransparency false in
/-- A compact highest-weight vector of zero weight is fixed by the
connected compact group.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem typeC_compact_fixed_of_highestWeight_zero
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (v : V) (hv : v ≠ 0) :
    let D := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom
    (∀ i, D (Matrix.single i i 1) v = 0) →
    (∀ i j : J, i < j → D (Matrix.single i j 1) v = 0) →
    ∀ k, ρ k v = v := by
  intro D hd hu
  let := hV
  let : LieRingModule L V := LieRingModule.compLieHom V D
  let : LieModule ℂ L V := LieModule.compLieHom V D
  apply fixed_of_finiteRepresentationDifferential_eq_zero hV ρ hρ v
  intro X
  have h := matrix_lie_eq_zero_of_highestWeight_zero v hv hd hu (e ((1 : ℂ) ⊗ₜ[ℝ] X))
  change complexifiedFiniteRepresentationLieHom hV ρ hρ (e.symm (e ((1 : ℂ) ⊗ₜ[ℝ] X))) v = 0 at h
  rw [e.symm_apply_apply, complexifiedFiniteRepresentationLieHom_apply] at h
  simpa only [complexifiedFiniteRepresentationDifferential_tmul, one_smul] using h

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space ↥(symplecticOrthogonalSubgroup (Fin n))]
  [ConnectedSpace ↥(symplecticOrthogonalSubgroup (Fin n))] in
/-- An irreducible compact representation with a nonzero fixed vector
has irreducible spherical multiplicity.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem typeC_sphericalMultiplicity_irreducible_of_compactFixed
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ (Z i)).HasEigenvalue z → ‖z‖ ≤ 2)
    (α : ∀ i j : J, i ≠ j → ℝ → KC)
    (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
    (h0α : ∀ i j hij, α i j hij 0 = 1)
    (hα : ∀ i j hij t, (α i j hij t).val =
      symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t))
    (hlα : ∀ i j hij z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (α i j hij) (h0α i j hij))).HasEigenvalue z → ‖z‖ ≤ 2)
    (v : V) (hv : v ≠ 0) (hfix : ∀ g : KC, ρ g v = v) :
    Representation.IsIrreducible
      (compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion AC KC)) := by
  let P : Subrepresentation ρ :=
    { toSubmodule := ℂ ∙ v
      apply_mem_toSubmodule := fun g {x} hx ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [map_smul, hfix]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v) }
  have hP : P ≠ ⊥ := fun h ↦ hv (show v ∈ (⊥ : Subrepresentation ρ) from
    h ▸ (show v ∈ P from Submodule.mem_span_singleton_self v))
  have htop : P = ⊤ := (eq_bot_or_eq_top P).resolve_left hP
  have hdim : Module.finrank ℂ V = 1 := by
    have he : ℂ ∙ v = ⊤ := congrArg Subrepresentation.toSubmodule htop
    rw [← finrank_top (R := ℂ) (M := V), ← he, finrank_span_singleton hv]
  have hspan :=
    typeC_spherical_fixed_eq_iSup_phaseWeights_of_level_two hV ρ hρ hs hl α hsα h0α hα hlα
  dsimp only at hspan
  refine typeC_sphericalMultiplicity_irreducible_of_phaseLines hV ρ hρ hs ?_ hspan ?_
  · intro hbot
    have hm : v ∈ Representation.invariants
        (ρ.comp (Subgroup.inclusion (inf_le_right : AC ⊓ KC ≤ KC))) := fun g ↦ hfix _
    rw [hbot, Submodule.mem_bot] at hm
    exact hv hm
  · intro m
    exact (Submodule.finrank_le _).trans hdim.le

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The eigenvalues of every coordinate phase in an irreducible compact
representation lie between the last and first highest-weight entries.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem typeC_phase_eigenvalue_between_highestWeight_entries
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (m : J → ℤ) (v : V) (hv : v ≠ 0)
    (lo hi : J) (hlo : ∀ i, lo ≤ i) (hhi : ∀ i, i ≤ hi) :
    let f := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom
    (∀ i, f (Matrix.single i i 1) v = (m i : ℂ) • v) →
    (∀ i j : J, i < j → f (Matrix.single i j 1) v = 0) →
    ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ (Z i)).HasEigenvalue z →
      (m hi : ℝ) ≤ z.re ∧ z.re ≤ (m lo : ℝ) := by
  classical
  intro f hd hu i z hz
  let : LieRingModule L V := LieRingModule.compLieHom V f
  let : LieModule ℂ L V := LieModule.compLieHom V f
  let : LieModule.IsIrreducible ℂ L V :=
    isIrreducible_transportedCompactDifferential hV ρ hρ e
  let D (j : J) := imaginaryFiniteRepresentationDifferential hV ρ hρ (Z j)
  have heig (j : J) : D j = LieModule.toEnd ℂ L V (Matrix.single j j (1 : ℂ)) := by
    ext w
    change D j w = f (Matrix.single j j 1) w
    rw [← he j, show f (e (Complex.I ⊗ₜ[ℝ] Z j)) =
      complexifiedFiniteRepresentationLieHom hV ρ hρ (Complex.I ⊗ₜ[ℝ] Z j) from by
        dsimp [f]
        rw [e.symm_apply_apply]]
    rfl
  have hconj (j : J) : (D j).HasEigenvalue z := by
    obtain ⟨g, hg⟩ := typeCCompactNormalizerSignedPermutation_surjective
      (SemidirectProduct.inr (Equiv.swap i j))
    let k : KC := ⟨g.val, g.property.1⟩
    have hj : (typeCCompactNormalizerSignedPermutation g).right i = j := by
      rw [hg]
      exact Equiv.swap_apply_left i j
    have hβg (t : ℝ) : β j t * k = k * β i t := by
      have h := typeC_normalizer_intertwines_phase g i t
      dsimp only at h
      rw [hj] at h
      exact h
    have hmap (t : ℝ) (w : V) : ρ k (ρ (β i t) w) = ρ (β j t) (ρ k w) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hβg]
    obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := ρ k w)
    constructor
    · apply Module.End.mem_eigenspace_iff.mpr
      have hh := imaginaryFiniteRepresentationDifferential_intertwines_of_curves
        hV hV ρ ρ hρ hρ (β i) (β j) (hs i) (hs j) (typeCCompactCoordinatePhase_zero i)
        (typeCCompactCoordinatePhase_zero j) (ρ k) hmap w
      change ρ k (D i w) = D j (ρ k w) at hh
      rw [show D i w = z • w from hw.apply_eq_smul, map_smul] at hh
      exact hh.symm
    · exact fun hw₀ ↦ hw.2
        (((Module.End.isUnit_iff (ρ k)).mp ((Group.isUnit k).map ρ)).injective
          (hw₀.trans (map_zero (ρ k)).symm))
  let a (j : J) : ℝ := if j = lo then 1 else 0
  let b (j : J) : ℝ := if j = hi then -1 else 0
  have ha : Antitone a := by
    intro j k hjk
    by_cases hk : k = lo
    · have hj : j = lo := le_antisymm (hk ▸ hjk) (hlo j)
      simp [a, hj, hk]
    · by_cases hj : j = lo <;> simp [a, hj, hk]
  have hb : Antitone b := by
    intro j k hjk
    by_cases hj : j = hi
    · have hk : k = hi := le_antisymm (hhi k) (hj ▸ hjk)
      simp [b, hj, hk]
    · by_cases hk : k = hi <;> simp [b, hj, hk]
  have haD : diagonal (fun j ↦ (a j : ℂ)) = single lo lo 1 := by
    rw [← diagonal_single lo]
    congr 1
    funext j
    by_cases hj : j = lo <;> simp [a, hj]
  have hbD : diagonal (fun j ↦ (b j : ℂ)) = -single hi hi 1 := by
    rw [← diagonal_single hi, Matrix.diagonal_neg]
    congr 1
    funext j
    by_cases hj : j = hi <;> simp [b, hj]
  have hua : (LieModule.toEnd ℂ L V (diagonal (fun j ↦ (a j : ℂ)))).HasEigenvalue z := by
    rw [haD, ← heig]
    exact hconj lo
  have hub : (LieModule.toEnd ℂ L V (diagonal (fun j ↦ (b j : ℂ)))).HasEigenvalue (-z) := by
    rw [hbD, map_neg, ← heig]
    obtain ⟨w, hw⟩ := (hconj hi).exists_hasEigenvector
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := w)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hw.2⟩
    rw [LinearMap.neg_apply, hw.apply_eq_smul, neg_smul]
  have hau := matrix_diagonal_eigenvalue_re_le_of_highestWeight a ha m v hv hd hu z hua
  have hbu := matrix_diagonal_eigenvalue_re_le_of_highestWeight b hb m v hv hd hu (-z) hub
  have hsumA : (∑ j, (a j : ℂ) * (m j : ℂ)) = (m lo : ℂ) := by
    rw [Finset.sum_eq_single lo]
    · simp [a]
    · intro j _ hj
      simp [a, hj]
    · simp
  have hsumB : (∑ j, (b j : ℂ) * (m j : ℂ)) = -(m hi : ℂ) := by
    rw [Finset.sum_eq_single hi]
    · simp [b]
    · intro j _ hj
      simp [b, hj]
    · simp
  rw [hsumA, Complex.intCast_re] at hau
  rw [hsumB, Complex.neg_re, Complex.neg_re, Complex.intCast_re, neg_le_neg_iff] at hbu
  exact ⟨hbu, hau⟩

end Langlands.RealCoveringGroups
