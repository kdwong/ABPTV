import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviNormalizedRootData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviRankOneLieHom
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCoverIntersections
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalTypes

/-! # Restriction of the original normalized root family to the Levi -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)
local notation "S" => RealCoveringGroup.RealSL 2
local notation "ISL" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "s" => SpecialLinear.sl (Fin 2) ℝ

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra (Chart E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The original rank-one maps and rotation restrict to the actual Levi and
its compact inverse image, with the same projected rotation and endpoint.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_normalized_root_datum_imaginaryParameterLevi
    {EG EJ EK EC G E : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [Group E] [TopologicalSpace E]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EJ] [NormedSpace ℝ EJ] [CompleteSpace EJ] [FiniteDimensional ℝ EJ]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
    [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (K M J : Subgroup G)
    [ChartedSpace EK (C.preimage K)] [LieGroup (Chart EK) ∞ (C.preimage K)]
    [ChartedSpace EJ J] [LieGroup (Chart EJ) ∞ J]
    [ChartedSpace EC ((preimageCover C J).preimage (K.subgroupOf J))]
    [LieGroup (Chart EC) ∞ ((preimageCover C J).preimage (K.subgroupOf J))]
    [CompactSpace ((preimageCover C J).preimage (K.subgroupOf J))]
    [IsKilling ℝ (GroupLieAlgebra (Chart EG) G)]
    [HasCentralRadical ℝ (GroupLieAlgebra (Chart EJ) J)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart EG) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra (Chart EG) G)]
    (ν : a →ₗ[ℝ] ℂ)
    (hj : ContMDiff (Chart EJ) (Chart EG) ∞ J.subtype)
    (hd : (LieGroups.homLieDifferential (I := Chart EJ) (J := Chart EG) J.subtype).toLinearMap.range =
      (imaginaryParameterCentralizer a ν).toSubmodule)
    (b : LieSubalgebra ℝ (GroupLieAlgebra (Chart EJ) J))
    [b.IsCartanSubalgebra] [IsTriangularizable ℝ b (GroupLieAlgebra (Chart EJ) J)]
    (e : b ≃ₗ⁅ℝ⁆ a) (he : ∀ x : b, mfderiv (Chart EJ) (Chart EG) J.subtype 1 x =
      (e x : GroupLieAlgebra (Chart EG) G))
    (θ : GroupLieAlgebra (Chart EG) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra (Chart EG) G)
    (ha : ∀ x : a, θ (x : GroupLieAlgebra (Chart EG) G) = -x)
    (θJ : MulAut J) (hs : ContMDiff (Chart EJ) (Chart EJ) ∞ θJ)
    (hsi : ContMDiff (Chart EJ) (Chart EJ) ∞ θJ.symm)
    (hθJ : ∀ x : GroupLieAlgebra (Chart EJ) J,
      mfderiv (Chart EJ) (Chart EG) J.subtype 1 (mulAutDifferential θJ hs hsi x) =
        θ (mfderiv (Chart EJ) (Chart EG) J.subtype 1 x))
    (α : a.root) (hα : (ν (IsKilling.coroot α.1)).im = 0)
    (β : b.root) (hβ : ∀ x : b, β.1 x = α.1 (e x))
    (φ : s →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart EG) G) (hφ : φ ≠ 0)
    (hE : φ sl2E ∈ weightSpace (GroupLieAlgebra (Chart EG) G) (α.1 : a → ℝ))
    (hτ : ∀ X, φ (sl2NegativeTranspose X) = θ (φ X))
    (Φ : S →* G) (hΦ : ContMDiff ISL (Chart EG) ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra ISL S,
      mfderiv ISL (Chart EG) Φ 1 X = φ (sl2TangentLieEquiv X))
    (r : ℝ → C.preimage K)
    (hi : ContMDiff (Chart EK) (Chart EG) ∞ (C.proj.comp (C.preimage K).subtype))
    (hr : IsNormalizedRootRotation (IG := Chart EG) (IK := Chart EK)
      (C.proj.comp (C.preimage K).subtype) φ r)
    (hπ : (r Real.pi : E) ∈ C.preimage M) :
    let Q := preimageCover C J
    let KJ := K.subgroupOf J
    let iJ := Q.proj.comp (Q.preimage KJ).subtype
    let q : Q.preimage KJ →* C.preimage K :=
      (C.preimage J).subtype.subgroupComap (C.preimage K)
    ∃ (ψ : s →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart EJ) J)
      (ΦJ : S →* J) (rJ : ℝ → Q.preimage KJ),
      IsNormalizedRootHom (IG := Chart EJ) (IC := Chart EC) b iJ θJ hs hsi β ψ ∧
      IsNormalizedRootRotation (IG := Chart EJ) (IK := Chart EC) iJ ψ rJ ∧
      (rJ Real.pi : C.preimage J) ∈ Q.preimage (M.subgroupOf J) ∧
      (∀ t, q (rJ t) = r t) ∧
      (∀ X, mfderiv (Chart EJ) (Chart EG) J.subtype 1 (ψ X) = φ X) ∧
      J.subtype.comp ΦJ = Φ ∧ ContMDiff ISL (Chart EJ) ∞ ΦJ ∧
      ∀ X : GroupLieAlgebra ISL S, mfderiv ISL (Chart EJ) ΦJ 1 X = ψ (sl2TangentLieEquiv X) := by
  intro Q KJ iJ q
  let : Finite J.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  let d := LieGroups.homLieHom J.subtype hj
  have hdi : Function.Injective d := injective_mfderiv_of_finite_ker J.subtype hj
  obtain ⟨ψ, hψ, hψn, hψH, hψE, hψτ, _⟩ :=
    exists_normalizedRankOneLieHom_imaginaryParameterLevi
      a ν d hdi hd b e he θ ha (mulAutDifferential θJ hs hsi) hθJ α hα β hβ φ hφ hE hτ
  have hF := cartan_root_hom_F_mem_rootSpace a θ ha α φ hE hτ
  obtain ⟨ΦJ, hΦJ, hΦs, hΦd⟩ := exists_smooth_rankOneHom_into_imaginaryParameterLevi
    a ν J hj hd α hα φ (weightSpace_le_genWeightSpace _ _ hE) hF Φ hΦ hdΦ
  let i := C.proj.comp (C.preimage K).subtype
  have hqc : Continuous q :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hiJc : Continuous iJ := (hi.continuous.comp hqc).subtype_mk _
  have hiJ : ContMDiff (Chart EC) (Chart EJ) ∞ iJ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom iJ hiJc
  have hExp (t : ℝ) : i (r t) = lieGroupExp (I := Chart EG) (t • normalizedRootGenerator φ) := by
    have h := oneParameter_eq_lieGroupExp (γ := fun u ↦ i (r u)) (hi.comp hr.1)
      (by rw [hr.2.1, map_one]) (fun u v ↦ by rw [hr.2.2.1, map_mul]) t
    rw [hr.2.2.2] at h
    exact h
  have hmem (t : ℝ) : i (r t) ∈ J := by
    have hn := lieGroupExp_naturality (I := Chart EJ) (J := Chart EG)
      J.subtype hj (t • normalizedRootGenerator ψ)
    have hZ : mfderiv (Chart EJ) (Chart EG) J.subtype 1 (normalizedRootGenerator ψ) =
        normalizedRootGenerator φ := hψ sl2CompactGenerator
    rw [map_smul, hZ, ← hExp] at hn
    exact hn ▸ (lieGroupExp (I := Chart EJ) (t • normalizedRootGenerator ψ)).property
  let rJ (t : ℝ) : Q.preimage KJ := ⟨⟨r t, hmem t⟩, (r t).property⟩
  have hq : ∀ t, q (rJ t) = r t := fun _ ↦ rfl
  have hqi : Function.Injective q := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : C.preimage K ↦ (z : E)) h))
  let rHom : Multiplicative ℝ →* Q.preimage KJ :=
    { toFun := fun t ↦ rJ t.toAdd
      map_one' := hqi (by
        change q (rJ 0) = q 1
        rw [hq, hr.2.1, map_one])
      map_mul' := fun t u ↦ hqi (by
        change q (rJ (t.toAdd + u.toAdd)) = q (rJ t.toAdd * rJ u.toAdd)
        rw [q.map_mul, hq, hq, hq, hr.2.2.1]) }
  have hrJc : Continuous rJ :=
    ((continuous_subtype_val.comp hr.1.continuous).subtype_mk _).subtype_mk _
  let : ChartedSpace ℝ (Multiplicative ℝ) := inferInstanceAs (ChartedSpace ℝ ℝ)
  let : LieGroup (Chart ℝ) ∞ (Multiplicative ℝ) :=
    { toContMDiffMul :=
        { toIsManifold := inferInstanceAs (IsManifold (Chart ℝ) ∞ ℝ)
          contMDiff_mul := by
            change ContMDiff ((Chart ℝ).prod (Chart ℝ)) (Chart ℝ) ∞
              (fun x : ℝ × ℝ ↦ x.1 + x.2)
            rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
            exact (contDiff_fst.add contDiff_snd).contMDiff }
      contMDiff_inv := show ContMDiff (Chart ℝ) (Chart ℝ) ∞ (fun x : ℝ ↦ -x) from
        contDiff_neg.contMDiff }
  have hrJs : ContMDiff (Chart ℝ) (Chart EC) ∞ rJ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom rHom hrJc
  have hcomp : J.subtype.comp iJ = i.comp q := by ext x; rfl
  have hrA := isNormalizedRootRotation_of_smooth_lift i q hqi φ r rJ hrJs hq hr
  rw [← hcomp] at hrA
  have hrN := isNormalizedRootRotation_of_injective_inclusion_differential
    J.subtype hj hdi iJ hiJ φ ψ hψ rJ hrA
  refine ⟨ψ, ΦJ, rJ, isNormalizedRootHom_of_normalizedRotation b iJ hiJ θJ hs hsi
    β ψ hψn hψH hψE hψτ rJ hrN, hrN, hπ, hq, hψ, hΦJ, hΦs, fun X ↦ hdi ?_⟩
  exact (hΦd X).trans (hψ (sl2TangentLieEquiv X)).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- Restriction of the entire original root family to the imaginary-parameter
Levi preserves the normalized rotations and the integrated rank-one maps.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_normalized_root_family_imaginaryParameterLevi
    {EG EJ EK EC EA G E : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [Group E] [TopologicalSpace E]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EJ] [NormedSpace ℝ EJ] [CompleteSpace EJ] [FiniteDimensional ℝ EJ]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
    [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (K M J : Subgroup G)
    [ChartedSpace EK (C.preimage K)] [LieGroup (Chart EK) ∞ (C.preimage K)]
    [ChartedSpace EJ J] [LieGroup (Chart EJ) ∞ J]
    [ChartedSpace EC ((preimageCover C J).preimage (K.subgroupOf J))]
    [LieGroup (Chart EC) ∞ ((preimageCover C J).preimage (K.subgroupOf J))]
    [CompactSpace ((preimageCover C J).preimage (K.subgroupOf J))]
    [IsKilling ℝ (GroupLieAlgebra (Chart EG) G)]
    [HasCentralRadical ℝ (GroupLieAlgebra (Chart EJ) J)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart EG) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra (Chart EG) G)]
    (ν : a →ₗ[ℝ] ℂ)
    (hj : ContMDiff (Chart EJ) (Chart EG) ∞ J.subtype)
    (hd : (LieGroups.homLieDifferential (I := Chart EJ) (J := Chart EG) J.subtype).toLinearMap.range =
      (imaginaryParameterCentralizer a ν).toSubmodule)
    (b : LieSubalgebra ℝ (GroupLieAlgebra (Chart EJ) J))
    [b.IsCartanSubalgebra] [IsTriangularizable ℝ b (GroupLieAlgebra (Chart EJ) J)]
    (e : b ≃ₗ⁅ℝ⁆ a) (he : ∀ x : b, mfderiv (Chart EJ) (Chart EG) J.subtype 1 x =
      (e x : GroupLieAlgebra (Chart EG) G))
    (θ : GroupLieAlgebra (Chart EG) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra (Chart EG) G)
    (ha : ∀ x : a, θ (x : GroupLieAlgebra (Chart EG) G) = -x)
    (θJ : MulAut J) (hs : ContMDiff (Chart EJ) (Chart EJ) ∞ θJ)
    (hsi : ContMDiff (Chart EJ) (Chart EJ) ∞ θJ.symm)
    (hθJ : ∀ x : GroupLieAlgebra (Chart EJ) J,
      mfderiv (Chart EJ) (Chart EG) J.subtype 1 (mulAutDifferential θJ hs hsi x) =
        θ (mfderiv (Chart EJ) (Chart EG) J.subtype 1 x))
    (B : Subgroup J) (hK : K.subgroupOf J = cartanFixedSubgroup θJ)
    (hM : M.subgroupOf J = compactCartanIntersection θJ B)
    (hinv : Function.Involutive θJ)
    [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
    [ChartedSpace EA (borelThetaIntersection θJ B)]
    [LieGroup (Chart EA) ∞ (borelThetaIntersection θJ B)]
    (hA : IsSubgroupLieAlgebra (I := Chart EJ)
      (IS := Chart EA) (borelThetaIntersection θJ B) b)
    (φ : a.root → s →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart EG) G)
    (hφ : ∀ α, φ α ≠ 0)
    (hE : ∀ α, φ α sl2E ∈ weightSpace (GroupLieAlgebra (Chart EG) G) (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θ (φ α X))
    (Φ : a.root → S →* G) (hΦ : ∀ α, ContMDiff ISL (Chart EG) ∞ (Φ α))
    (hdΦ : ∀ α (X : GroupLieAlgebra ISL S),
      mfderiv ISL (Chart EG) (Φ α) 1 X = φ α (sl2TangentLieEquiv X))
    (r : a.root → ℝ → C.preimage K)
    (hi : ContMDiff (Chart EK) (Chart EG) ∞ (C.proj.comp (C.preimage K).subtype))
    (hr : ∀ α, IsNormalizedRootRotation (IG := Chart EG) (IK := Chart EK)
      (C.proj.comp (C.preimage K).subtype) (φ α) (r α))
    (hπ : ∀ α, (r α Real.pi : E) ∈ C.preimage M) :
    let Q := preimageCover C J
    let KJ := K.subgroupOf J
    let MJ := M.subgroupOf J
    let q : Q.preimage KJ →* C.preimage K :=
      (C.preimage J).subtype.subgroupComap (C.preimage K)
    ∃ (ι : {α : a.root // (ν (IsKilling.coroot α.1)).im = 0} ≃ b.root)
      (ψ : b.root → s →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart EJ) J)
      (ΦJ : b.root → S →* J) (rJ : b.root → ℝ → Q.preimage KJ),
      IsNormalizedRootFamily (IG := Chart EJ) (IK := Chart EC) (IA := Chart EA)
        Q B KJ MJ θJ hs hsi b ψ rJ ∧
      (∀ α y, (ι α).1 y = α.1.1 (e y)) ∧
      (∀ β t, q (rJ β t) = r (ι.symm β).1 t) ∧
      (∀ β X, mfderiv (Chart EJ) (Chart EG) J.subtype 1 (ψ β X) = φ (ι.symm β).1 X) ∧
      (∀ β, J.subtype.comp (ΦJ β) = Φ (ι.symm β).1) ∧
      (∀ β, ContMDiff ISL (Chart EJ) ∞ (ΦJ β)) ∧
      ∀ β (X : GroupLieAlgebra ISL S),
        mfderiv ISL (Chart EJ) (ΦJ β) 1 X = ψ β (sl2TangentLieEquiv X) := by
  intro Q KJ MJ q
  let : Finite J.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  let d := LieGroups.homLieHom J.subtype hj
  have hdi : Function.Injective d := injective_mfderiv_of_finite_ker J.subtype hj
  obtain ⟨ι, hι, _⟩ := exists_rootEquiv_imaginaryParameterLevi a ν d hdi hd b e he
  have hdata (β : b.root) := exists_normalized_root_datum_imaginaryParameterLevi
    (EC := EC) C K M J a ν hj hd b e he θ ha θJ hs hsi hθJ (ι.symm β).1 (ι.symm β).2 β
    (fun y ↦ by simpa only [ι.apply_symm_apply] using hι (ι.symm β) y)
    (φ (ι.symm β).1) (hφ _) (hE _) (hτ _) (Φ (ι.symm β).1) (hΦ _) (hdΦ _)
    (r (ι.symm β).1) hi (hr _) (hπ _)
  choose ψ ΦJ rJ h using hdata
  exact ⟨ι, ψ, ΦJ, rJ,
    ⟨hK, hM, hinv, hA, inferInstance, fun β ↦ ⟨(h β).1, (h β).2.1, (h β).2.2.1⟩⟩,
    hι, fun β ↦ (h β).2.2.2.1, fun β ↦ (h β).2.2.2.2.1,
    fun β ↦ (h β).2.2.2.2.2.1, fun β ↦ (h β).2.2.2.2.2.2.1,
    fun β ↦ (h β).2.2.2.2.2.2.2⟩

end Langlands.RealCoveringGroups

