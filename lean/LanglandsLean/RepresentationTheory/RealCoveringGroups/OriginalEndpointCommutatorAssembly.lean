import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRootEndpointComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootPairingComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootCommutatorNormalizedForm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootPairingMetaplecticParity

/-!
# Original prescribed endpoints and algebraic cocharacters

The projection of a prescribed half rotation is derived from its actual
rank-one homomorphism and the ambient differential of the original algebraic
cocharacter. It is not introduced as an additional endpoint hypothesis.
Home entry: `unitary_shimura.root_endpoint_and_weyl_comparisons`.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.RealCoveringGroups
local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local instance endpointAssemblyOver (G : Grp (Over (Spec R))) : G.X.left.Over (Spec R) :=
  ⟨G.X.hom⟩
local instance endpointAssemblyGrp (G : Grp (Over (Spec R))) : GrpObj (G.X.left.asOver (Spec R)) := G.grp
local instance endpointAssemblySmooth (G : Grp (Over (Spec R))) [h : Smooth G.X.hom] :
    Smooth (G.X.left ↘ Spec R) := h
local instance endpointAssemblyTopology (G : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ G.X) :=
  realPointsTopology G.X.left
local instance endpointAssemblyCharts (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (S ⟶ G.X) :=
  realPointsChartedSpace G.X.left
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (S ⟶ Grp.X G)
local instance endpointAssemblyLie (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : LieGroup (Chart G) ∞ (S ⟶ G.X) := realPoints_lieGroup G.X.left
local instance endpointAssemblyT2 (G : Grp (Over (Spec R))) [IsAffine G.X.left] :
    T2Space (S ⟶ G.X) := realPoints_t2Space G.X.left
local instance endpointAssemblyFinite (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : FiniteDimensional ℝ (Tangent G) := by
  change FiniteDimensional ℝ (Fin (realPointsDimension G.X.left) → ℝ)
  infer_instance
local instance endpointAssemblyMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable (G T : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [IsAffine T.X.left] [Smooth T.X.hom]
  {E : Type*} [Group E] [TopologicalSpace E]
  {C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E}
  {B K M : Subgroup (S ⟶ G.X)} {θ : MulAut (S ⟶ G.X)}
  {hθ : ContMDiff (Chart G) (Chart G) ∞ θ} {hθi : ContMDiff (Chart G) (Chart G) ∞ θ.symm}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK (C.preimage K)]
  [LieGroup IK ∞ (C.preimage K)] [CompactSpace (C.preimage K)]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]
  {a : LieSubalgebra ℝ (Tangent G)} [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (Tangent G)]
  {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G}
  {rot : a.root → ℝ → C.preimage K}


variable [IsTopologicalGroup E] [IsKilling ℝ (Tangent G)] [HasCentralRadical ℝ (Tangent G)]
  {EE HE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE]
  [TopologicalSpace HE] {IE : ModelWithCorners ℝ EE HE} [ChartedSpace HE E]

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
open scoped Classical commutatorElement in
/-- Original normalized endpoints satisfy the Cartan-integer commutator formula.
Both its exponent and its upper-root weight are derived from the original
algebraic tangent and rank-one data.

Blueprint: unitary_shimura.original_cartan_rank_one_calculations
-/
theorem commutatorElement_original_endpoints_of_tangent_comparisons
    (j : T ⟶ G) (hT : IsSplitTorus ℝ T)
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
      C B K M θ hθ hθi a φ rot)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hi : ContMDiff IK (Chart G) ∞ (C.proj.comp (C.preimage K).subtype))
    (ha : ∀ v : a, mulAutDifferential θ hθ hθi (v : Tangent G) = -(v : Tangent G))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : S ⟶ G.X) v)
    (eA : Tangent T ≃ₗ[ℝ] a)
    (χ : a.root → CharacterGroup R T) (c : a.root → CocharacterGroup R T)
    (hχ : let : j.hom.hom.left.IsOver (Spec R) := ⟨Over.w j.hom.hom⟩
      ∀ α, IsAlgebraicAdjointWeight G.X.left T.X.left j.hom.hom.left (χ α) (φ α sl2E))
    (hχd : ∀ α v, characterTangentFunctional T (χ α) v = α.1 (eA v))
    (hcd : ∀ β, eA (mfderiv 𝓘(ℝ, ℝ) (Chart T) (cocharacterRealMap (c β))
      (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot β.1)
    (hdc : ∀ β, mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c β ≫ j))
      (1 : ℝˣ) (1 : ℝ) = φ β sl2H)
    (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α))
    (hdf : ∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 v = φ α (sl2TangentLieEquiv v))
    (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
    (hd : ∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj)
    (hF : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IE ∞ (F α))
    (α β : a.root) :
    ⁅prescribedRootElements hR α, prescribedRootElements hR β⁆ =
      if IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F α) ∧
        IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F β)
      then (preimageCover C M).z ^ (IsKilling.rootSystem a).pairingIn ℤ α β else 1 := by
  let : Smooth (T.X.left ↘ Spec R) := ‹Smooth T.X.hom›
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  have hn := character_cocharacter_eq_zpow_pairingIn_of_tangent_comparisons
    T (IsKilling.rootSystem a) eA.toLinearMap α β (χ α) (c β) (hχd α) (hcd β)
  have hw := lieAdjoint_prescribedRootElement_eq_algebraicWeight G T j hT hR
    α β (χ α) (c β) (hχ α) (hdc β) (f β) (hf β) (hdf β)
  exact commutatorElement_prescribedRootElements hR hp hi f hf hdf F hd hF
    ha hAcomm α β (χ α) (c β) _ hn hw

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
open scoped Classical commutatorElement in
/-- The normalized coroot form gives the commutator of the original lifted
coroot elements. The proof uses their squares and signed conjugation.

Blueprint: unitary_shimura.original_cartan_rank_one_calculations
-/
theorem commutatorElement_original_coroots_eq_normalized
    (j : T ⟶ G) (hT : IsSplitTorus ℝ T)
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
      C B K M θ hθ hθi a φ rot)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hi : ContMDiff IK (Chart G) ∞ (C.proj.comp (C.preimage K).subtype))
    (eA : Tangent T ≃ₗ[ℝ] a)
    (χ : a.root → CharacterGroup R T) (c : a.root → CocharacterGroup R T)
    (hχ : let : j.hom.hom.left.IsOver (Spec R) := ⟨Over.w j.hom.hom⟩
      ∀ α, IsAlgebraicAdjointWeight G.X.left T.X.left j.hom.hom.left (χ α) (φ α sl2E))
    (hχd : ∀ α v, characterTangentFunctional T (χ α) v = α.1 (eA v))
    (hcd : ∀ β, eA (mfderiv 𝓘(ℝ, ℝ) (Chart T) (cocharacterRealMap (c β))
      (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot β.1)
    (hdc : ∀ β, mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c β ≫ j))
      (1 : ℝˣ) (1 : ℝ) = φ β sl2H)
    (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α))
    (hdf : ∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 v = φ α (sl2TangentLieEquiv v))
    (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
    (hd : ∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj)
    (hF : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IE ∞ (F α))
    {X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (Q : RootPairing a.root ℚ X Y) [Q.IsRootSystem] [Q.IsCrystallographic]
    (hpair : ∀ α β, Q.pairingIn ℤ α β = (IsKilling.rootSystem a).pairingIn ℤ α β)
    (long : a.root) (t : a.root → ℤ)
    (ht : ∀ α, (t α : ℚ) * relativeRootLength Q long α = 1)
    (hmeta : ∀ α, IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
      sl2DoubleCover (F α) ↔ ¬ (2 : ℤ) ∣ t α)
    (hsq : ∀ x : M, x ^ 2 = 1)
    (α β : a.root) :
    ⁅prescribedRootElements hR α, prescribedRootElements hR β⁆ =
      (preimageCover C M).z ^ integralNormalizedCorootForm Q long t ht
        (Q.corootSpanMem ℤ α) (Q.corootSpanMem ℤ β) := by
  let : Smooth (T.X.left ↘ Spec R) := ‹Smooth T.X.hom›
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let D := preimageCover C M
  let m := prescribedRootElements hR
  have hz : D.z ^ 2 = 1 := by simpa only [pow_two] using D.z_mul_z
  have hSquare (i : a.root) : m i ^ 2 = D.z ^ t i := by
    have hmetaSquare := prescribedRootElements_sq_eq_kernel_iff_isMetaplectic
      hR hp hi f hf hdf F hd hF i
    have hsqProj : D.proj (m i ^ 2) = 1 := by rw [map_pow, hsq]
    have hzInt : D.z ^ (2 : ℤ) = 1 := by rw [zpow_two, D.z_mul_z]
    rw [zpow_eq_zpow_emod (t i) hzInt]
    by_cases heven : (2 : ℤ) ∣ t i
    · rw [Int.emod_eq_zero_of_dvd heven, zpow_zero]
      rcases (D.kernel_iff _).mp hsqProj with h | h
      · exact h
      · exact (((hmeta i).mp (hmetaSquare.mp h)) heven).elim
    · have hodd : t i % 2 = 1 := by omega
      rw [hodd, zpow_one]
      exact hmetaSquare.mpr ((hmeta i).mpr heven)
  have hConj (i k : a.root) : m k * m i * (m k)⁻¹ =
      if Even (Q.pairingIn ℤ i k) then m i else (m i)⁻¹ := by
    have hn := character_cocharacter_eq_zpow_pairingIn_of_tangent_comparisons
      T (IsKilling.rootSystem a) eA.toLinearMap i k (χ i) (c k) (hχd i) (hcd k)
    have hw := lieAdjoint_prescribedRootElement_eq_algebraicWeight G T j hT hR
      i k (χ i) (c k) (hχ i) (hdc k) (f k) (hf k) (hdf k)
    rw [hpair]
    exact prescribedRootElements_conj_eq_ite_even hR hp hi i k (χ i) (c k) _ hn hw
  exact commutatorElement_coroots_eq_normalized_of_squares Q long t ht D.z hz m
    hSquare hConj α β

end Langlands.RealCoveringGroups


