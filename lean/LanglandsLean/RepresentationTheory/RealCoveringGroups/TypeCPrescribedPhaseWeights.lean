import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactLieComplexification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPhaseWeylAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCZeroPhaseMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixRootSystem

/-! # Phase weights for the prescribed type C root family -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup ι)] [T2Space ↥(symplecticOrthogonalSubgroup ι)]

local notation "KC" => symplecticOrthogonalSubgroup ι
local notation "R" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "B" => Matrix ι ι ℂ
local notation "Q" => (typeCConjugateComplexMatrix (ι := ι))
local notation "β" => (typeCCompactCoordinatePhase (ι := ι))


omit [I.Boundaryless] [T2Space ↥(symplecticOrthogonalSubgroup ι)] in
private theorem conjugateComplexLieDifferential_of_exp
    (D : GroupLieAlgebra I KC →ₗ⁅ℝ⁆ B)
    (hcurve : ∀ (η : ℝ → KC) (_hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1)
      (i j : ι), HasDerivAt (fun t ↦ Q (η t) i j) (D (rootCompactGenerator η h₀) i j) 0)
    (η : ℝ → KC) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1)
    (X : R) (hexp : ∀ t, (η t).val.val = NormedSpace.exp (t • X)) (i j : ι) :
    D (rootCompactGenerator η h₀) i j = (X (.inl i) (.inl j) : ℂ) -
      Complex.I * (X (.inr i) (.inl j) : ℂ) := by
  let M (t : ℝ) : R := NormedSpace.exp (t • X)
  let : CompleteSpace R := FiniteDimensional.complete ℝ _
  have hM := hasDerivAt_exp_smul_const X (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hM
  have hd (p q : ι ⊕ ι) : HasDerivAt (fun t ↦ ((M t p q : ℝ) : ℂ)) (X p q : ℂ) 0 := by
    let F : R →L[ℝ] ℂ := Complex.ofRealCLM.comp (Matrix.entryLinearMap ℝ ℝ p q).toContinuousLinearMap
    exact F.hasFDerivAt.comp_hasDerivAt 0 hM
  let F : ℂ →L[ℝ] ℂ := ((ContinuousLinearMap.lsmul ℂ ℂ) Complex.I).restrictScalars ℝ
  have h₂ : HasDerivAt (fun t ↦ Complex.I * (M t (.inr i) (.inl j) : ℂ))
      (Complex.I * (X (.inr i) (.inl j) : ℂ)) 0 :=
    F.hasFDerivAt.comp_hasDerivAt 0 (hd (.inr i) (.inl j))
  have h := (hd (.inl i) (.inl j)).sub h₂
  have hη := hcurve η hs h₀ i j
  simp_rw [typeCConjugateComplexMatrix_entry, hexp] at hη
  exact hη.unique h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- With smooth real entries and smooth coordinate long and short difference
curves, the actual complexified compact Lie algebra identifies with matrices
and each imaginary phase tangent corresponds to its diagonal matrix unit.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem exists_typeC_actualCompactLieComplexification
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (α : ∀ i j : ι, i ≠ j → ℝ → KC)
    (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
    (h0α : ∀ i j hij, α i j hij 0 = 1)
    (hα : ∀ i j hij t, (α i j hij t).val =
      symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t)) :
    ∃ e : (ℂ ⊗[ℝ] GroupLieAlgebra I KC) ≃ₗ⁅ℂ⁆ B, ∀ i,
      e (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (β i) (typeCCompactCoordinatePhase_zero i)) =
        Matrix.single i i 1 := by
  obtain ⟨D, hDi, hD⟩ := exists_typeC_conjugateComplexLieDifferential hEntry
  refine exists_complexificationEquiv_of_skewHermitian_matrix_generators D hDi
    (typeC_conjugateComplexLieDifferential_skewHermitian D hD)
    (fun i ↦ rootCompactGenerator (β i) (typeCCompactCoordinatePhase_zero i)) ?_ ?_ ?_
  · intro i
    let X : R := symplecticMatrixRootVector (.inl i) (.inr i) -
      symplecticMatrixRootVector (.inr i) (.inl i)
    have hexp (t : ℝ) : (β i t).val.val = NormedSpace.exp (t • (-X)) := by
      change (symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single i t)) : R) = _
      simpa only [X, neg_neg, smul_neg, neg_smul] using symplecticCoordinateRotation_single_eq_exp i (-t)
    ext p q
    rw [conjugateComplexLieDifferential_of_exp D hD (β i) (hs i)
      (typeCCompactCoordinatePhase_zero i) (-X) hexp, show X = _ from
        symplecticMatrixRootVector_long_difference i]
    simp [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, apply_ite]
  · intro i j hij
    let X : R := symplecticMatrixRootVector (.inl i) (.inl j) -
      symplecticMatrixRootVector (.inl j) (.inl i)
    have hexp (t : ℝ) : (α i j hij t).val.val = NormedSpace.exp (t • X) := by
      rw [hα]
      simpa only [X, symplecticPairEquiv_zero, symplecticPairEquiv_one] using
        symplecticPlaneRotation_eq_exp (symplecticPairEquiv i j hij) t
    refine ⟨rootCompactGenerator (α i j hij) (h0α i j hij), ?_⟩
    ext p q
    rw [conjugateComplexLieDifferential_of_exp D hD _ (hsα i j hij) _ X hexp]
    simp [X, symplecticMatrixRootVector, Matrix.single_apply]
    split_ifs <;> simp
  · intro i j hij
    let e := symplecticPairEquiv i j hij
    let a : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let u := β i (Real.pi / 2)
    have hu : u.val = symplecticBlockInclusion e (symplecticCoordinateRotations (Multiplicative.ofAdd a)) := by
      change symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single i (Real.pi / 2))) = _
      rw [symplecticBlockInclusion_coordinateRotations]
      congr 2
      funext x
      obtain ⟨x, rfl⟩ := e.surjective x
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rcases x with k | k
      · fin_cases k <;> simp [e, a, hij.symm]
      · have hne : e (.inr k) ≠ i := fun h ↦ Sum.inr_ne_inl
          (e.injective (h.trans (symplecticPairEquiv_zero i j hij).symm))
        simp [hne]
    let γ (t : ℝ) : KC := u * α i j hij (-t) * u⁻¹
    have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
      (contMDiff_const.mul ((hsα i j hij).comp contDiff_neg.contMDiff)).mul contMDiff_const
    have hγ0 : γ 0 = 1 := by simp [γ, h0α i j hij]
    let X : R := symplecticMatrixRootVector (.inr i) (.inl j) -
      symplecticMatrixRootVector (.inl j) (.inr i)
    have hexp (t : ℝ) : (γ t).val.val = NormedSpace.exp (t • (-X)) := by
      have hg : (γ t).val = symplecticBlockInclusion e (symplecticPlaneRotationPlus (-t)) := by
        change u.val * (α i j hij (-t)).val * u.val⁻¹ = _
        rw [hu, hα]
        simp only [symplecticPlaneRotationPlus, map_mul, map_inv]
        rfl
      rw [hg]
      simpa only [X, e, symplecticPairEquiv_zero, symplecticPairEquiv_one, smul_neg, neg_smul] using
        symplecticPlaneRotationPlus_eq_exp e (-t)
    refine ⟨rootCompactGenerator γ hγ0, ?_⟩
    ext p q
    rw [conjugateComplexLieDifferential_of_exp D hD γ hγ hγ0 (-X) hexp,
      show X = _ from symplecticMatrixRootVector_sum_difference i j hij]
    simp [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, mul_add]
    split_ifs <;> simp

end

open Matrix LieAlgebra LieModule Module
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff BigOperators

variable {n : ℕ}
local notation "J" => Fin n
local notation "R" => Matrix (J ⊕ J) (J ⊕ J) ℝ
local notation "Sp" => (Matrix.symplecticGroup J ℝ : Type _)
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp J ℝ
local notation "KC" => symplecticOrthogonalSubgroup J
local notation "A" => symplecticDiagonalMatrixSubgroup J

variable {EG HG G EK HK K EC HC : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K] [CompactSpace K]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC}
  [TopologicalSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [ChartedSpace HC ↥(symplecticOrthogonalSubgroup (Fin n))]
  [LieGroup IC ∞ ↥(symplecticOrthogonalSubgroup (Fin n))]

local notation "𝔤" => GroupLieAlgebra IG G

attribute [local instance] finiteDimensionalGroupLieAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2900000 in
omit [BoundarylessManifold IG G] [T2Space G]
  [LieGroup IC ∞ ↥(symplecticOrthogonalSubgroup (Fin n))] in
/-- The prescribed normalized rotations include each coordinate phase and
each difference-plane rotation up to a change of orientation. -/
theorem exists_typeC_metaplectic_coordinate_curves (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hd : ∀ H : 𝔤, H ∈ a ↔ (d H : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t,
      (η α t).val.val = NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : R)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (η α)) (h0 : ∀ α, η α 0 = 1) :
    (∀ i : J, ∃ α, η α = typeCCompactCoordinatePhase i ∨
      η α = fun t ↦ typeCCompactCoordinatePhase i (-t)) ∧
    (∀ i : J, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (typeCCompactCoordinatePhase i)) ∧
    ∃ c : ∀ i j : J, i ≠ j → ℝ → KC, (∀ i j hij, c i j hij 0 = 1) ∧
      (∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (c i j hij)) ∧
      (∀ i j hij t, (c i j hij t).val =
        symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t)) ∧
      ∀ i j hij, ∃ α, η α = c i j hij ∨ η α = fun t ↦ c i j hij (-t) := by
  let P := IsKilling.rootSystem a
  obtain ⟨u, hu, hroots⟩ := exists_rootSetC_of_symplecticLieEquiv a d hd
  have hlong (i : J) : (2 : ℝ) • u i ∈ Set.range P.root := by
    rw [hroots]
    exact Or.inl ⟨i, 1, Or.inl rfl, by rw [mul_one]⟩
  have hshort (i j : J) (hij : i ≠ j) : u i - u j ∈ Set.range P.root := by
    rw [hroots]
    exact Or.inr ⟨i, j, hij, 1, -1, Or.inl rfl, Or.inr rfl, by simp [sub_eq_add_neg]⟩
  have hexp (α : a.root) (p q : J ⊕ J) (hpq : p ≠ q) (hα : ∀ H : a, α.1 H =
        signedDiagonalCoordinate (fun i ↦ (d H : R) (.inl i) (.inl i)) p -
        signedDiagonalCoordinate (fun i ↦ (d H : R) (.inl i) (.inl i)) q) :=
    typeCPrescribedRootRotation_eq_exp_at_positions_of_matrix_exponential b d a (fun H hH ↦ (hd H).mp hH)
      θ hθ hθi hneg α (φ α) (hφ α) (η α) (hη α) p q hpq hα
  have hb (i : J) : ∃ α, η α = typeCCompactCoordinatePhase i ∨
      η α = fun t ↦ typeCCompactCoordinatePhase i (-t) := by
    obtain ⟨α, hα⟩ := hlong i
    have hα' (H : a) : α.1 H = (d H : R) (.inl i) (.inl i) - (-(d H : R) (.inl i) (.inl i)) := by
      change P.root α H = _; rw [hα, LinearMap.smul_apply, smul_eq_mul, hu]; ring
    refine ⟨α, ?_⟩
    rcases hexp α (.inl i) (.inr i) (by simp) hα' with he | he
    · right
      funext t; apply Subtype.ext; apply Subtype.ext
      exact (he t).trans (symplecticCoordinateRotation_single_eq_exp i t).symm
    · left
      funext t; apply Subtype.ext; apply Subtype.ext
      change (η α t).val.val =
        (symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single i t)) : R)
      exact (he t).trans (by
        simpa only [neg_neg] using (symplecticCoordinateRotation_single_eq_exp i (-t)).symm)
  refine ⟨hb, fun i ↦ ?_, ?_⟩
  · obtain ⟨α, hα | hα⟩ := hb i
    · exact hα ▸ hs α
    · have hrev : (fun t : ℝ ↦ η α (-t)) = typeCCompactCoordinatePhase i := by
        funext t; rw [hα]; simp
      exact hrev ▸ (hs α).comp contDiff_neg.contMDiff
  · have ha (i j : J) (hij : i ≠ j) : ∃ c : ℝ → KC, c 0 = 1 ∧ ContMDiff 𝓘(ℝ, ℝ) IC ∞ c ∧
        (∀ t, (c t).val = symplecticBlockInclusion (symplecticPairEquiv i j hij)
          (symplecticPlaneRotation t)) ∧
        ∃ α, η α = c ∨ η α = fun t ↦ c (-t) := by
      obtain ⟨α, hα⟩ := hshort i j hij
      have hα' (H : a) : α.1 H = (d H : R) (.inl i) (.inl i) - (d H : R) (.inl j) (.inl j) := by
        change P.root α H = _; rw [hα, LinearMap.sub_apply, hu, hu]
      have hstandard (t : ℝ) := symplecticPlaneRotation_eq_exp (symplecticPairEquiv i j hij) t
      simp only [symplecticPairEquiv_zero, symplecticPairEquiv_one] at hstandard
      rcases hexp α (.inl i) (.inl j) (fun h ↦ hij (Sum.inl.inj h)) hα' with he | he
      · exact ⟨η α, h0 α, hs α, fun t ↦ Subtype.ext ((he t).trans (hstandard t).symm), α, Or.inl rfl⟩
      · refine ⟨fun t ↦ η α (-t), by simpa using h0 α, (hs α).comp contDiff_neg.contMDiff,
          fun t ↦ Subtype.ext ?_, α, Or.inr ?_⟩
        · have h := he (-t)
          rw [neg_neg] at h; exact h.trans (hstandard t).symm
        · funext t; simp
    choose c hc0 hc hcM hcr using ha
    exact ⟨c, hc0, hc, hcM, hcr⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

omit [LieGroup IC ∞ ↥(symplecticOrthogonalSubgroup (Fin n))] in
private theorem phaseLevel_reverse
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := IC) hV ρ)
    (c : ℝ → KC) (hc : ContMDiff 𝓘(ℝ, ℝ) IC ∞ c) (h0 : c 0 = 1)
    (hl : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator c h0)).HasEigenvalue z → ‖z‖ ≤ 2) :
    ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (fun t ↦ c (-t)) (by simpa using h0))).HasEigenvalue z → ‖z‖ ≤ 2 := by
  intro z hz
  rw [rootCompactGenerator_reverse c hc h0, imaginaryFiniteRepresentationDifferential_neg] at hz
  simpa only [norm_neg] using hl (-z) (Module.End.hasEigenvalue_neg_iff.mp hz)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
omit [LieGroup IC ∞ ↥(symplecticOrthogonalSubgroup (Fin n))] [BoundarylessManifold IG G] [T2Space G] in
/-- The prescribed type C root family supplies smooth coordinate phases and
short difference rotations satisfying the level-two bounds.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
theorem exists_typeC_phaseCurves_of_prescribed_level_two_of_matrix_exponential
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hd : ∀ H : 𝔤, H ∈ a ↔ (d H : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t,
      (η α t).val.val = NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : R)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (η α)) (h0 : ∀ α, η α 0 = 1)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := IC) hV ρ)
    (hl : HasRepresentationLevelAtMost hV ρ hρ
      (fun α ↦ rootCompactGenerator (I := IC) (η α) (h0 α)) 2) :
    (∀ i : J, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (typeCCompactCoordinatePhase i)) ∧
    (∀ (i : J) z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (typeCCompactCoordinatePhase i)
        (typeCCompactCoordinatePhase_zero i))).HasEigenvalue z → ‖z‖ ≤ 2) ∧
    ∃ c : ∀ i j : J, i ≠ j → ℝ → KC,
      ∃ hc0 : ∀ i j hij, c i j hij 0 = 1,
        (∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (c i j hij)) ∧
        (∀ i j hij t, (c i j hij t).val =
          symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t)) ∧
        ∀ i j hij z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
          (rootCompactGenerator (c i j hij) (hc0 i j hij))).HasEigenvalue z → ‖z‖ ≤ 2 := by
  obtain ⟨hphase, hβ, c, hc0, hcs, hc, hshort⟩ :=
    exists_typeC_metaplectic_coordinate_curves b d a hd θ hθ hθi hneg φ hφ η hη hs h0
  have hbound (δ : ℝ → KC) (hδ0 : δ 0 = 1)
      (hδ : ∃ α, η α = δ ∨ η α = fun t ↦ δ (-t)) :
      ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
        (rootCompactGenerator δ hδ0)).HasEigenvalue z → ‖z‖ ≤ 2 := by
    obtain ⟨α, he | he⟩ := hδ
    · subst δ; exact hl.2 α
    · have hrev : δ = fun t ↦ η α (-t) := by funext t; rw [he]; simp
      subst δ
      exact phaseLevel_reverse hV ρ hρ (η α) (hs α) (h0 α) (hl.2 α)
  exact ⟨hβ, fun i ↦ hbound _ (typeCCompactCoordinatePhase_zero i) (hphase i),
    c, hc0, hcs, hc, fun i j hij ↦ hbound _ (hc0 i j hij) (hshort i j hij)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- For the prescribed type C root family, every irreducible smooth
level-two compact representation with a nonzero spherical fixed space
has irreducible spherical Weyl multiplicity.

Blueprint: unitary_shimura.type_c_spherical_multiplicity_from_table
-/
theorem typeC_prescribed_sphericalMultiplicity_irreducible_of_matrix_exponential
    [IC.Boundaryless] [FiniteDimensional ℝ EC] [T2Space ↥(symplecticOrthogonalSubgroup J)]
    [ConnectedSpace ↥(symplecticOrthogonalSubgroup J)] [CompactSpace ↥(symplecticOrthogonalSubgroup J)]
    [IsTopologicalGroup ↥(symplecticOrthogonalSubgroup J)]
    (hEntry : ∀ p q, ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hd : ∀ H : 𝔤, H ∈ a ↔ (d H : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t,
      (η α t).val.val = NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : R)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (η α)) (h0 : ∀ α, η α 0 = 1)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := IC) hV ρ)
    (hl : HasRepresentationLevelAtMost hV ρ hρ
      (fun α ↦ rootCompactGenerator (I := IC) (η α) (h0 α)) 2)
    (hfixed : Representation.invariants
      (ρ.comp (Subgroup.inclusion (inf_le_right : A ⊓ KC ≤ KC))) ≠ ⊥) :
    Representation.IsIrreducible
      (compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A KC)) := by
  obtain ⟨hbs, hbl, c, hc0, hcs, hc, hcl⟩ :=
    exists_typeC_phaseCurves_of_prescribed_level_two_of_matrix_exponential
      b d a hd θ hθ hθi hneg φ hφ η hη hs h0 hV ρ hρ hl
  let : CompleteSpace EC := FiniteDimensional.complete ℝ EC
  obtain ⟨f, hf⟩ := exists_typeC_actualCompactLieComplexification hEntry hbs c hcs hc0 hc
  exact typeC_sphericalMultiplicity_irreducible_of_spherical_phase_bounds
    hEntry hV ρ hρ f hf hbs hbl c hcs hc0 hc hcl hfixed

set_option backward.isDefEq.respectTransparency false in
/-- For the prescribed type C root family, every irreducible smooth
level-two compact representation with a nonzero spherical fixed space
has irreducible spherical Weyl multiplicity.

Blueprint: unitary_shimura.type_c_spherical_multiplicity_from_table
-/
theorem typeC_prescribed_sphericalMultiplicity_irreducible
    [IC.Boundaryless] [FiniteDimensional ℝ EC] [T2Space ↥(symplecticOrthogonalSubgroup J)]
    [ConnectedSpace ↥(symplecticOrthogonalSubgroup J)] [CompactSpace ↥(symplecticOrthogonalSubgroup J)]
    [IsTopologicalGroup ↥(symplecticOrthogonalSubgroup J)]
    (hEntry : ∀ p q, ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (b : K →* G) (e : G ≃* Sp) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hde : ∀ (X : 𝔤) (t : ℝ), (e (lieGroupExp (I := IG) (t • X)) : R) =
      NormedSpace.exp (t • (d X : R)))
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hd : ∀ H : 𝔤, H ∈ a ↔ (d H : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (γ : a.root → ℝ → K)
    (hr : ∀ α, IsNormalizedRootRotation (IG := IG) (IK := IK) b (φ α) (γ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t, (η α t).val = e (b (γ α t)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (η α)) (h0 : ∀ α, η α 0 = 1)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := IC) hV ρ)
    (hl : HasRepresentationLevelAtMost hV ρ hρ
      (fun α ↦ rootCompactGenerator (I := IC) (η α) (h0 α)) 2)
    (hfixed : Representation.invariants
      (ρ.comp (Subgroup.inclusion (inf_le_right : A ⊓ KC ≤ KC))) ≠ ⊥) :
    Representation.IsIrreducible
      (compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A KC)) := by
  apply typeC_prescribed_sphericalMultiplicity_irreducible_of_matrix_exponential
    hEntry b d a hd θ hθ hθi hneg φ hφ η ?_ hs h0 hV ρ hρ hl hfixed
  intro α t
  rw [hη]
  exact typeCPrescribedRootRotation_matrix_exponential b (hφ α).1 e d hde (φ α) (γ α) (hr α) t

end Langlands.RealCoveringGroups
