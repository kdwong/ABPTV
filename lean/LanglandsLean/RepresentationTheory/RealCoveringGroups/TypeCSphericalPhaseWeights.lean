import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCDoubleEdgeExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicSimultaneousWeights

/-! # Phase weights on the fixed space of the compact symplectic Cartan intersection -/

noncomputable section

open Matrix
open scoped Matrix ContDiff Manifold

namespace Langlands.RealCoveringGroups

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

private theorem phase_add (i : ι) (s t : ℝ) : β i (s + t) = β i s * β i t := by
  unfold typeCCompactCoordinatePhase
  rw [← typeCCompactPhases.map_mul]
  apply congrArg typeCCompactPhases
  apply Multiplicative.toAdd.injective
  change (Pi.single i (s + t) : ι → ℝ) = Pi.single i s + Pi.single i t
  funext j
  by_cases h : j = i <;> simp [h]

/-- The coordinate phase at angle zero is the identity.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
@[simp] theorem typeCCompactCoordinatePhase_zero (i : ι) : β i 0 = 1 := by
  change typeCCompactPhases (Multiplicative.ofAdd (Pi.single i (0 : ℝ))) = 1
  rw [Pi.single_zero]
  exact map_one typeCCompactPhases

local notation "phase_zero" => typeCCompactCoordinatePhase_zero

private theorem phase_period (i : ι) : β i (2 * Real.pi) = 1 :=
  Subtype.ext (symplecticCoordinateRotation_period i)

private theorem phase_commute (i j : ι) (s t : ℝ) : Commute (β i s) (β j t) := by
  let a : Multiplicative (ι → ℝ) := Multiplicative.ofAdd (Pi.single i s)
  let b : Multiplicative (ι → ℝ) := Multiplicative.ofAdd (Pi.single j t)
  exact (Commute.all a b).map typeCCompactPhases

private theorem phase_halfTurn_mem (i : ι) : (β i Real.pi).val ∈ AC := by
  have h := DFunLike.congr_fun (symplecticCoordinateRotations_comp_halfTurnAngles (ι := ι))
    (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))
  have hx : (fun j ↦ ((Pi.single i (1 : ℤ) : ι → ℤ) j : ℝ) * Real.pi) = Pi.single i Real.pi := by
    funext j
    by_cases he : j = i <;> simp [he]
  change symplecticCoordinateRotations (Multiplicative.ofAdd
    (fun j ↦ ((Pi.single i (1 : ℤ) : ι → ℤ) j : ℝ) * Real.pi)) = _ at h
  rw [hx] at h
  change symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single i Real.pi)) ∈ AC
  rw [h]
  exact ((mem_range_symplecticCorootSigns_iff _).mp ⟨_, rfl⟩).1

private theorem phase_exists_halfTurn_product (g : KC) (hg : g.val ∈ AC) :
    ∃ k : ι → ℤ, g = typeCCompactPhases
      (∏ i, (Multiplicative.ofAdd (Pi.single i Real.pi)) ^ (k i)) := by
  have horth := (Matrix.mem_orthogonalGroup_iff (ι ⊕ ι) ℝ).mp g.property
  obtain ⟨k, hk⟩ := (mem_range_symplecticCorootSigns_iff g.val).mpr ⟨hg, horth⟩
  refine ⟨k.toAdd, ?_⟩
  have hp : (∏ i, (Multiplicative.ofAdd (Pi.single i Real.pi)) ^ (k.toAdd i)) =
      Multiplicative.ofAdd (fun i ↦ (k.toAdd i : ℝ) * Real.pi) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    funext j
    rw [Finset.sum_apply]
    simp only [toAdd_zpow, toAdd_ofAdd, Pi.smul_apply, zsmul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  rw [hp]
  apply Subtype.ext
  change g.val = symplecticCoordinateRotations
    (Multiplicative.ofAdd (fun i ↦ (k.toAdd i : ℝ) * Real.pi))
  rw [← hk]
  exact (DFunLike.congr_fun (symplecticCoordinateRotations_comp_halfTurnAngles (ι := ι)) k).symm

set_option maxHeartbeats 750000 in
private theorem phaseFixed_eq_iInf
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ KC V) :
    let M := AC ⊓ KC
    let inc : M →* KC := Subgroup.inclusion inf_le_right
    Representation.invariants (ρ.comp inc) =
      ⨅ i, Module.End.eigenspace (ρ (β i Real.pi)) 1 := by
  let M := AC ⊓ KC
  let inc : M →* KC := Subgroup.inclusion inf_le_right
  apply Submodule.ext
  intro v
  change v ∈ Representation.invariants (ρ.comp inc) ↔
    v ∈ ⨅ i, Module.End.eigenspace (ρ (β i Real.pi)) 1
  rw [Representation.mem_invariants, Submodule.mem_iInf]
  constructor
  · intro hv i
    apply Module.End.mem_eigenspace_iff.mpr
    rw [one_smul]
    exact hv ⟨(β i Real.pi).val, phase_halfTurn_mem i, (β i Real.pi).property⟩
  · intro hv g
    let k : KC := ⟨g.val, g.property.2⟩
    change ρ k v = v
    obtain ⟨m, hm⟩ := phase_exists_halfTurn_product k g.property.1
    let r : Multiplicative (ι → ℝ) →* Module.End ℂ V := ρ.comp typeCCompactPhases
    let P : Subgroup (Multiplicative (ι → ℝ)) :=
      { carrier := {a | r a v = v}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          change r a v = v at ha
          change r b v = v at hb
          change r (a * b) v = v
          rw [map_mul, Module.End.mul_apply, hb, ha]
        inv_mem' := by
          intro a ha
          change r a v = v at ha
          change r a⁻¹ v = v
          have he := congrArg (r a⁻¹) ha
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at he
          exact he.symm }
    have hp : (∏ i, (Multiplicative.ofAdd (Pi.single i Real.pi)) ^ (m i)) ∈ P :=
      P.prod_mem fun i _ ↦ P.zpow_mem (by
        change ρ (β i Real.pi) v = v
        simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp (hv i)) (m i)
    rw [hm]
    exact hp

variable {E H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- A vector annihilated by every coordinate phase tangent is fixed by
the diagonal sign subgroup. -/
theorem typeC_cartanFixed_of_zeroPhaseWeight
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (v : V) (hv : ∀ i, finiteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (β i) (typeCCompactCoordinatePhase_zero i)) v = 0) :
    v ∈ Representation.invariants
      (ρ.comp (Subgroup.inclusion (inf_le_right : AC ⊓ KC ≤ KC))) := by
  rw [phaseFixed_eq_iInf, Submodule.mem_iInf]
  intro i
  apply Module.End.mem_eigenspace_iff.mpr
  simpa using oneParameter_apply_of_eigenvector hV ρ hρ (β i) (hs i)
    (typeCCompactCoordinatePhase_zero i) (phase_add i) v 0
    (by simpa [finiteRepresentationDifferential_apply] using hv i) Real.pi

set_option maxHeartbeats 1700000 in
/-- In a smooth representation with level at most two on each coordinate
phase, the diagonal compact Cartan fixed space is the sum of the
simultaneous phase spaces with weights in $\{-2,0,2\}$.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
theorem typeC_spherical_fixed_eq_iSup_boundedEvenPhaseWeights
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (β i) (phase_zero i))).HasEigenvalue z → ‖z‖ ≤ 2) :
    let M := AC ⊓ KC
    let ρM := ρ.comp (Subgroup.inclusion (inf_le_right : M ≤ KC))
    let D (i : ι) := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (β i) (phase_zero i))
    Representation.invariants ρM =
      ⨆ m : {m : ι → ℤ // ∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2},
        ⨅ i, (D i).eigenspace (-Complex.I * (m.val i : ℂ)) := by
  have h := periodic_halfTurnFixed_eq_iSup_boundedEvenWeights (I := I) (K := ↥KC) (ι := ι)
    hV ρ hρ β hs phase_zero phase_add phase_period phase_commute hl
  dsimp only at h ⊢
  exact (phaseFixed_eq_iInf ρ).trans h

variable [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup ι)]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- The level bound on a short difference rotation bounds the difference
of the two corresponding coordinates of any simultaneous phase weight.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
theorem typeC_abs_phaseWeight_sub_le_two
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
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
    rw [rootCompactGenerator_reverse (β j) hsj (phase_zero j), ← sub_eq_add_neg] at hm
    exact hm
  have hη : imaginaryFiniteRepresentationDifferential hV ρ hρ (rootCompactGenerator η h0η) v =
      ((a - b : ℤ) : ℂ) • v := by
    rw [imaginaryFiniteRepresentationDifferential_apply, hgen]
    let D := finiteRepresentationDifferential hV ρ hρ
    change Complex.I • D (rootCompactGenerator (β i) (phase_zero i) -
      rootCompactGenerator (β j) (phase_zero j)) v = _
    rw [map_sub, LinearMap.sub_apply, show D (rootCompactGenerator (β i) (phase_zero i)) v = _ from ha,
      show D (rootCompactGenerator (β j) (phase_zero j)) v = _ from hb,
      smul_sub, smul_smul, smul_smul, ← sub_smul, Int.cast_sub]
    congr 1
    calc
      Complex.I * (-Complex.I * (a : ℂ)) - Complex.I * (-Complex.I * (b : ℂ)) =
          -(Complex.I * Complex.I) * ((a : ℂ) - (b : ℂ)) := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul]
  have hinv (g : KC) (w : V) : ρ g⁻¹ (ρ g w) = w := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  let w := ρ u⁻¹ v
  have hw : ρ u w = v := by simpa only [w, inv_inv] using hinv u⁻¹ v
  have hi : Function.Injective (ρ u) :=
    (show Function.LeftInverse (ρ u⁻¹) (ρ u) from hinv u).injective
  have hinter (t : ℝ) (x : V) : ρ u (ρ (α t) x) = ρ (η t) (ρ u x) := by
    change ρ u (ρ (α t) x) = ρ (β i t * β j (-t)) (ρ u x)
    simp only [hu, map_mul, Module.End.mul_apply, hinv]
  have he : (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator α h0α)).HasEigenvalue ((a - b : ℤ) : ℂ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := w)
    refine ⟨Module.End.mem_eigenspace_iff.mpr (hi ?_), ?_⟩
    · rw [imaginaryFiniteRepresentationDifferential_intertwines_of_curves hV hV ρ ρ hρ hρ
        α η hsα hsη h0α h0η _ hinter, map_smul, hw]
      exact hη
    · intro hw0
      exact hv (by rw [← hw, hw0, map_zero])
  have hbnd := hlα _ he
  rw [Complex.norm_intCast] at hbnd
  exact_mod_cast hbnd

set_option backward.isDefEq.respectTransparency false in
/-- The long and short rotation level bounds constrain all simultaneous
integral phase weights, including those of vectors outside the Cartan-fixed
space.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
theorem typeC_integralPhaseWeight_level_bounds
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (β i) (phase_zero i))).HasEigenvalue z → ‖z‖ ≤ 2)
    (α : ∀ i j : ι, i ≠ j → ℝ → KC)
    (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
    (h0α : ∀ i j hij, α i j hij 0 = 1)
    (hα : ∀ i j hij t, (α i j hij t).val =
      symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t))
    (hlα : ∀ i j hij z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (α i j hij) (h0α i j hij))).HasEigenvalue z → ‖z‖ ≤ 2)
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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- Under the long and short level bounds, the compact Cartan fixed space
is spanned by the joint phase spaces with coordinates in $\{-2,0,2\}$
whose pairwise differences have absolute value at most two.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
theorem typeC_spherical_fixed_eq_iSup_phaseWeights_of_level_two
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (β i) (phase_zero i))).HasEigenvalue z → ‖z‖ ≤ 2)
    (α : ∀ i j : ι, i ≠ j → ℝ → KC)
    (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
    (h0α : ∀ i j hij, α i j hij 0 = 1)
    (hα : ∀ i j hij t, (α i j hij t).val =
      symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t))
    (hlα : ∀ i j hij z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (α i j hij) (h0α i j hij))).HasEigenvalue z → ‖z‖ ≤ 2) :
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
  dsimp only at h ⊢
  rw [h]
  change (⨆ m : A, W m.val) = ⨆ m : B, W m.val
  apply le_antisymm
  · apply iSup_le
    intro m v hv
    by_cases hv0 : v = 0
    · simpa only [hv0] using (⨆ m : B, W m.val).zero_mem
    have hw (i : ι) : D i v = (-Complex.I * (m.val i : ℂ)) • v :=
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv i)
    have hb (i j : ι) : |m.val i - m.val j| ≤ 2 := by
      by_cases hij : i = j
      · simp [hij]
      exact typeC_abs_phaseWeight_sub_le_two hV ρ hρ i j hij (hs i) (hs j)
        (α i j hij) (hsα i j hij) (h0α i j hij) (hα i j hij) (hlα i j hij)
        v hv0 _ _ (hw i) (hw j)
    exact le_iSup (fun m : B ↦ W m.val) ⟨m.val, m.property, hb⟩ hv
  · exact iSup_le (fun m : B ↦ le_iSup (fun m : A ↦ W m.val) ⟨m.val, m.property.1⟩)

omit [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)] in
private theorem commute_constant_phase (t : ℝ) (g : KC) :
    Commute (typeCCompactPhases (Multiplicative.ofAdd (fun _ : ι ↦ t))) g := by
  let C := symplecticOrthogonalComplexMatrix (ι := ι)
  let z : ℂ := Real.cos t + Complex.I * (Real.sin t : ℂ)
  have h : C (typeCCompactPhases (Multiplicative.ofAdd (fun _ : ι ↦ t))) =
      z • (1 : Matrix ι ι ℂ) := by
    rw [show C (typeCCompactPhases (Multiplicative.ofAdd (fun _ : ι ↦ t))) =
      Matrix.diagonal (fun _ ↦ z) from symplecticOrthogonalComplexMatrix_coordinateRotations _]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  apply symplecticOrthogonalComplexMatrix_injective (ι := ι)
  change C (_ * _) = C (_ * _)
  rw [map_mul, map_mul, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

omit [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup ι)] in
private theorem constant_phase_apply_of_weight
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (m : ι → ℤ) (v : V)
    (hv : ∀ i, finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (β i) (phase_zero i)) v =
      (-Complex.I * (m i : ℂ)) • v) (t : ℝ) :
    ρ (typeCCompactPhases (Multiplicative.ofAdd (fun _ : ι ↦ t))) v =
      Complex.exp ((-Complex.I * ((∑ i, m i : ℤ) : ℂ)) * (t : ℂ)) • v := by
  classical
  have hprod : (∏ i : ι, Multiplicative.ofAdd (Pi.single i t)) =
      Multiplicative.ofAdd (fun _ : ι ↦ t) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    funext j
    rw [Finset.sum_apply]
    simp only [toAdd_ofAdd]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  have hact (i : ι) : ρ (β i t) v =
      Complex.exp ((-Complex.I * (m i : ℂ)) * (t : ℂ)) • v :=
    oneParameter_apply_of_eigenvector hV ρ hρ (β i) (hs i) (phase_zero i) (phase_add i) v _ (hv i) t
  have hsum : (∑ i, (-Complex.I * (m i : ℂ)) * (t : ℂ)) =
      (-Complex.I * ((∑ i, m i : ℤ) : ℂ)) * (t : ℂ) := by
    rw [Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
  rw [← hprod, ← hsum, Complex.exp_sum]
  let r : Multiplicative (ι → ℝ) →* Module.End ℂ V := ρ.comp typeCCompactPhases
  change r (∏ i : ι, Multiplicative.ofAdd (Pi.single i t)) v =
    (∏ i, Complex.exp ((-Complex.I * (m i : ℂ)) * (t : ℂ))) • v
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul, Module.End.mul_apply, ih, map_smul,
      show r (Multiplicative.ofAdd (Pi.single i t)) v = _ from hact i, smul_smul, mul_comm]

omit [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup ι)] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- In an irreducible compact symplectic representation all nonzero joint phase
weight spaces have the same total weight.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
theorem typeC_sum_phaseWeights_eq_of_irreducible
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (m m' : ι → ℤ) (v v' : V) (hv0 : v ≠ 0) (hv0' : v' ≠ 0)
    (hv : ∀ i, finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (β i) (phase_zero i)) v =
      (-Complex.I * (m i : ℂ)) • v)
    (hv' : ∀ i, finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (β i) (phase_zero i)) v' =
      (-Complex.I * (m' i : ℂ)) • v') : ∑ i, m i = ∑ i, m' i := by
  let := hV
  let q (t : ℝ) := typeCCompactPhases (Multiplicative.ofAdd (fun _ : ι ↦ t))
  let f (t : ℝ) : Representation.IntertwiningMap ρ ρ :=
    ⟨ρ (q t), fun g ↦ (commute_constant_phase t g).map ρ⟩
  let a : ℂ := -Complex.I * ((∑ i, m i : ℤ) : ℂ)
  let b : ℂ := -Complex.I * ((∑ i, m' i : ℤ) : ℂ)
  have h (t : ℝ) : Complex.exp (a * (t : ℂ)) = Complex.exp (b * (t : ℂ)) := by
    obtain ⟨z, hz⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 (f t)
    have hscalar (x : V) : ρ (q t) x = z • x := by
      have e := congrArg (fun F : Representation.IntertwiningMap ρ ρ ↦ F x) hz
      simpa [f] using e.symm
    exact (smul_left_injective ℂ hv0 ((constant_phase_apply_of_weight hV ρ hρ hs m v hv t).symm.trans
      (hscalar v))).trans (smul_left_injective ℂ hv0'
      ((constant_phase_apply_of_weight hV ρ hρ hs m' v' hv' t).symm.trans (hscalar v'))).symm
  have hd (c : ℂ) : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) c 0 := by
    have he := ((hasDerivAt_id (0 : ℂ)).const_mul c).cexp
    simpa using he.comp_ofReal (z := (0 : ℝ))
  have hab : a = b := (hd a).unique ((funext h).symm ▸ hd b)
  exact_mod_cast (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) hab)

omit [DecidableEq ι] [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)] in
/-- A bounded even phase weight of total weight zero is the zero tuple.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
theorem typeC_boundedEvenPhaseWeight_eq_zero_of_sum_eq_zero
    (m : ι → ℤ) (hm : ∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2)
    (hd : ∀ i j, |m i - m j| ≤ 2) (hs : ∑ i, m i = 0) : m = 0 := by
  classical
  funext i
  change m i = 0
  rcases hm i with hi | hi | hi
  · have h (j : ι) : m j ≤ 0 := by
      have hji := (abs_le.mp (hd j i)).2
      omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j ↦ -m j)
      (Finset.singleton_subset_iff.mpr (Finset.mem_univ i)) (fun j _ _ ↦ neg_nonneg.mpr (h j))
    rw [Finset.sum_singleton, Finset.sum_neg_distrib, hs, hi] at hle
    omega
  · exact hi
  · have h (j : ι) : 0 ≤ m j := by
      have hij := (abs_le.mp (hd i j)).2
      omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := m)
      (Finset.singleton_subset_iff.mpr (Finset.mem_univ i)) (fun j _ _ ↦ h j)
    rw [Finset.sum_singleton, hs, hi] at hle
    omega

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- If an irreducible compact symplectic representation has a nonzero zero-weight
vector, its spherical phase decomposition has only the zero-weight summand.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
theorem typeC_spherical_fixed_eq_zeroPhaseWeight_of_nonzero_zeroPhaseWeight
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (β i) (phase_zero i))).HasEigenvalue z → ‖z‖ ≤ 2)
    (α : ∀ i j : ι, i ≠ j → ℝ → KC)
    (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
    (h0α : ∀ i j hij, α i j hij 0 = 1)
    (hα : ∀ i j hij t, (α i j hij t).val =
      symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t))
    (hlα : ∀ i j hij z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (α i j hij) (h0α i j hij))).HasEigenvalue z → ‖z‖ ≤ 2) :
    let M := AC ⊓ KC
    let ρM := ρ.comp (Subgroup.inclusion (inf_le_right : M ≤ KC))
    let D (i : ι) := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (β i) (phase_zero i))
    (∃ v : V, v ≠ 0 ∧ ∀ i, D i v = 0) →
      Representation.invariants ρM = ⨅ i, (D i).eigenspace 0 := by
  let D (i : ι) := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (β i) (phase_zero i))
  let B := {m : ι → ℤ // (∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2) ∧ ∀ i j, |m i - m j| ≤ 2}
  let W (m : ι → ℤ) := ⨅ i, (D i).eigenspace (-Complex.I * (m i : ℂ))
  have he := typeC_spherical_fixed_eq_iSup_phaseWeights_of_level_two hV ρ hρ hs hl α hsα h0α hα hlα
  dsimp only at he ⊢
  rw [he]
  change (∃ v : V, v ≠ 0 ∧ ∀ i, D i v = 0) → (⨆ m : B, W m.val) = ⨅ i, (D i).eigenspace 0
  rintro ⟨v, hv0, hv⟩
  have hz : W 0 = ⨅ i, (D i).eigenspace 0 := by simp [W]
  rw [← hz]
  apply le_antisymm
  · apply iSup_le
    intro m w hw
    by_cases hw0 : w = 0
    · simpa only [hw0] using (W 0).zero_mem
    have heig (i : ι) : D i w = (-Complex.I * (m.val i : ℂ)) • w :=
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hw i)
    have hsum := typeC_sum_phaseWeights_eq_of_irreducible hV ρ hρ hs m.val 0 w v hw0 hv0 heig
      (fun i ↦ by
        change D i v = (-Complex.I * (((0 : ι → ℤ) i : ℤ) : ℂ)) • v
        simpa only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_smul] using hv i)
    simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum
    rwa [typeC_boundedEvenPhaseWeight_eq_zero_of_sum_eq_zero m.val m.property.1 m.property.2 hsum] at hw
  · exact le_iSup (fun m : B ↦ W m.val) ⟨0, by simp⟩

omit [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup ι)] in
/-- A coordinate quarter turn acts by $1$ on the zero phase weight and by
$-1$ on either nonzero even phase weight of absolute value at most two.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
theorem typeC_coordinateQuarter_apply_of_boundedEvenWeight
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (i : ι) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i)) (m : ℤ)
    (hm : m = -2 ∨ m = 0 ∨ m = 2) (v : V)
    (hv : finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (β i) (phase_zero i)) v =
      (-Complex.I * (m : ℂ)) • v) :
    ρ (β i (Real.pi / 2)) v = (if m = 0 then (1 : ℂ) else -1) • v := by
  rw [oneParameter_apply_of_eigenvector hV ρ hρ (β i) hs (phase_zero i) (phase_add i) v _ hv]
  have h₁ : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rcases hm with rfl | rfl | rfl
  · rw [show -Complex.I * ((-2 : ℤ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
    norm_num
  · simp
  · rw [show -Complex.I * ((2 : ℤ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
        -((Real.pi : ℂ) * Complex.I) by push_cast; ring, h₁]
    norm_num

end Langlands.RealCoveringGroups
