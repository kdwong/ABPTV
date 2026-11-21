import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedPhaseWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactRootDeterminant

/-!
Home node: unitary_shimura.metaplectic_determinant_twists.

# Coordinate curves in the prescribed symplectic root family
-/

noncomputable section

open Matrix LieAlgebra LieModule Module
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff BigOperators

namespace Langlands.RealCoveringGroups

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

local instance metaplecticPrescribedRotationRegularity : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local notation "𝔤" => GroupLieAlgebra IG G

local instance metaplecticPrescribedRotationTangentFinite : FiniteDimensional ℝ 𝔤 := by
  change FiniteDimensional ℝ EG
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2900000 in
/-- The prescribed normalized rotations include each coordinate phase and
each difference-plane rotation up to a change of orientation. -/
theorem exists_typeC_metaplectic_coordinate_curves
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
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (η α)) (h0 : ∀ α, η α 0 = 1) :
    (∀ i : J, ∃ α, η α = typeCCompactCoordinatePhase i ∨
      η α = fun t ↦ typeCCompactCoordinatePhase i (-t)) ∧
    (∀ i : J, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (typeCCompactCoordinatePhase i)) ∧
    ∃ c : ∀ i j : J, i ≠ j → ℝ → KC,
      (∀ i j hij, c i j hij 0 = 1) ∧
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
  have hexp (α : a.root) (p q : J ⊕ J) (hpq : p ≠ q)
      (hα : ∀ H : a, α.1 H =
        symplecticDiagonalCoordinate (fun i ↦ (d H : R) (.inl i) (.inl i)) p -
        symplecticDiagonalCoordinate (fun i ↦ (d H : R) (.inl i) (.inl i)) q) :=
    typeCPrescribedRootRotation_eq_exp_at_positions_of_matrix_exponential b d a (fun H hH ↦ (hd H).mp hH)
      θ hθ hθi hneg α (φ α) (hφ α) (η α) (hη α) p q hpq hα
  have hb (i : J) : ∃ α, η α = typeCCompactCoordinatePhase i ∨
      η α = fun t ↦ typeCCompactCoordinatePhase i (-t) := by
    obtain ⟨α, hα⟩ := hlong i
    have hα' (H : a) : α.1 H = (d H : R) (.inl i) (.inl i) - (-(d H : R) (.inl i) (.inl i)) := by
      change P.root α H = _
      rw [hα, LinearMap.smul_apply, smul_eq_mul, hu]
      ring
    refine ⟨α, ?_⟩
    rcases hexp α (.inl i) (.inr i) (by simp) hα' with he | he
    · right
      funext t
      apply Subtype.ext
      apply Subtype.ext
      exact (he t).trans (symplecticCoordinateRotation_single_eq_exp i t).symm
    · left
      funext t
      apply Subtype.ext
      apply Subtype.ext
      change (η α t).val.val =
        (symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single i t)) : R)
      exact (he t).trans (by
        simpa only [neg_neg] using (symplecticCoordinateRotation_single_eq_exp i (-t)).symm)
  refine ⟨hb, fun i ↦ ?_, ?_⟩
  · obtain ⟨α, hα | hα⟩ := hb i
    · exact hα ▸ hs α
    · have hrev : (fun t : ℝ ↦ η α (-t)) = typeCCompactCoordinatePhase i := by
        funext t
        rw [hα]
        simp
      exact hrev ▸ (hs α).comp contDiff_neg.contMDiff
  · have ha (i j : J) (hij : i ≠ j) : ∃ c : ℝ → KC, c 0 = 1 ∧
        ContMDiff 𝓘(ℝ, ℝ) IC ∞ c ∧
        (∀ t, (c t).val = symplecticBlockInclusion (symplecticPairEquiv i j hij)
          (symplecticPlaneRotation t)) ∧
        ∃ α, η α = c ∨ η α = fun t ↦ c (-t) := by
      obtain ⟨α, hα⟩ := hshort i j hij
      have hα' (H : a) : α.1 H = (d H : R) (.inl i) (.inl i) - (d H : R) (.inl j) (.inl j) := by
        change P.root α H = _
        rw [hα, LinearMap.sub_apply, hu, hu]
      have hstandard (t : ℝ) := symplecticPlaneRotation_eq_exp (symplecticPairEquiv i j hij) t
      simp only [symplecticPairEquiv_zero, symplecticPairEquiv_one] at hstandard
      rcases hexp α (.inl i) (.inl j) (fun h ↦ hij (Sum.inl.inj h)) hα' with he | he
      · exact ⟨η α, h0 α, hs α, fun t ↦ Subtype.ext ((he t).trans (hstandard t).symm), α, Or.inl rfl⟩
      · refine ⟨fun t ↦ η α (-t), by simpa using h0 α, (hs α).comp contDiff_neg.contMDiff,
          fun t ↦ Subtype.ext ?_, α, Or.inr ?_⟩
        · have h := he (-t)
          rw [neg_neg] at h
          exact h.trans (hstandard t).symm
        · funext t
          simp
    choose c hc0 hc hcM hcr using ha
    exact ⟨c, hc0, hc, hcM, hcr⟩

end Langlands.RealCoveringGroups
