import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRelations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.BorelLieComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterGroupCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDifferential
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-! # Restriction of the original rank-one maps to the imaginary-parameter Levi -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)
local notation "S" => RealCoveringGroup.RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance rankOneRestrictionTangentFinite {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra (Chart E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
/-- A rank-one Lie homomorphism for a root whose coroot parameter is real
has image in the Lie centralizer of the imaginary parameter.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem sl2_image_mem_imaginaryParameterCentralizer
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ν : a →ₗ[ℝ] ℂ) (α : a.root) (hα : (ν (IsKilling.coroot α.1)).im = 0)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (he : φ sl2E ∈ rootSpace a (α.1 : a → ℝ))
    (hf : φ sl2F ∈ rootSpace a (-(α.1 : a → ℝ))) :
    ∀ X, φ X ∈ imaginaryParameterCentralizer a ν := by
  let J := imaginaryParameterCentralizer a ν
  let H := imaginaryParameterElement a ν
  have hH : α.1 H = 0 :=
    (root_imaginaryParameterElement_eq_zero_iff a ν α.1 (a.isNonZero_coe_root α)).mpr hα
  have hE : φ sl2E ∈ J := by
    change ⁅(H : L), φ sl2E⁆ = 0
    have h := IsKilling.lie_eq_smul_of_mem_rootSpace he H
    change ⁅(H : L), φ sl2E⁆ = α.1 H • φ sl2E at h
    rw [hH, zero_smul] at h
    exact h
  have hF : φ sl2F ∈ J := by
    change ⁅(H : L), φ sl2F⁆ = 0
    have h := IsKilling.lie_eq_smul_of_mem_rootSpace hf H
    change ⁅(H : L), φ sl2F⁆ = (-α.1 H) • φ sl2F at h
    rw [hH, neg_zero, zero_smul] at h
    exact h
  have hD : φ sl2H ∈ J := by
    rw [← sl2_isSl2Triple.lie_e_f, φ.map_lie]
    exact J.lie_mem hE hF
  intro X
  have hX : φ X = X.val 0 0 • φ sl2H + X.val 0 1 • φ sl2E + X.val 1 0 • φ sl2F := by
    simpa only [map_add, map_smul] using congrArg φ (sl2_eq_generator_sum X)
  rw [hX]
  exact J.add_mem (J.add_mem (J.smul_mem _ hD) (J.smul_mem _ hE)) (J.smul_mem _ hF)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The original integrated rank-one map for a root of the Levi restricts
to a smooth homomorphism into the actual Levi subgroup, with the original
differential after inclusion.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_smooth_rankOneHom_into_imaginaryParameterLevi
    {EG EJ G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [CompleteSpace EG]
    [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    [NormedAddCommGroup EJ] [NormedSpace ℝ EJ] [FiniteDimensional ℝ EJ] [CompleteSpace EJ]
    [IsKilling ℝ (GroupLieAlgebra (Chart EG) G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart EG) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra (Chart EG) G)]
    (ν : a →ₗ[ℝ] ℂ) (J : Subgroup G)
    [ChartedSpace EJ J] [LieGroup (Chart EJ) ∞ J]
    (hJ : ContMDiff (Chart EJ) (Chart EG) ∞ J.subtype)
    (hJimage : (LieGroups.homLieDifferential (I := Chart EJ) (J := Chart EG) J.subtype).toLinearMap.range =
      (imaginaryParameterCentralizer a ν).toSubmodule)
    (α : a.root) (hα : (ν (IsKilling.coroot α.1)).im = 0)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart EG) G)
    (he : φ sl2E ∈ rootSpace a (α.1 : a → ℝ))
    (hf : φ sl2F ∈ rootSpace a (-(α.1 : a → ℝ)))
    (Φ : S →* G) (hΦ : ContMDiff IS (Chart EG) ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra IS S,
      LieGroups.homLieDifferential (I := IS) (J := Chart EG) Φ X = φ (sl2TangentLieEquiv X)) :
    ∃ ΦJ : S →* J, J.subtype.comp ΦJ = Φ ∧ ContMDiff IS (Chart EJ) ∞ ΦJ ∧
      ∀ X : GroupLieAlgebra IS S,
        LieGroups.homLieDifferential (I := Chart EJ) (J := Chart EG) J.subtype
          (LieGroups.homLieDifferential (I := IS) (J := Chart EJ) ΦJ X) =
          φ (sl2TangentLieEquiv X) := by
  let : ConnectedSpace S :=
    sl2IwasawaHomeomorph.symm.surjective.connectedSpace sl2IwasawaHomeomorph.symm.continuous
  have hrange : Φ.range ≤ J.subtype.range := by
    apply monoidHom_range_le_of_homLieDifferential_range_le Φ hΦ J.subtype hJ
    rw [hJimage]
    rintro _ ⟨X, rfl⟩
    change LieGroups.homLieDifferential (I := IS) (J := Chart EG) Φ X ∈ imaginaryParameterCentralizer a ν
    rw [hdΦ]
    exact sl2_image_mem_imaginaryParameterCentralizer a ν α hα φ he hf _
  let ΦJ := Φ.codRestrict J fun x ↦ by
    obtain ⟨y, hy⟩ := hrange (show Φ x ∈ Φ.range from ⟨x, rfl⟩)
    exact hy ▸ y.property
  have hΦJ : ContMDiff IS (Chart EJ) ∞ ΦJ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ΦJ (hΦ.continuous.subtype_mk _)
  refine ⟨ΦJ, rfl, hΦJ, fun X ↦ ?_⟩
  have hc := LieGroups.homLieDifferential_comp ΦJ J.subtype hΦJ hJ
  have hx := DFunLike.congr_fun hc X
  exact hx.symm.trans (hdΦ X)

set_option backward.isDefEq.respectTransparency false in
/-- The normalized ambient rotation for a retained root projects into
the actual imaginary-parameter Levi. Its projection lies in the image
of the original integrated rank-one homomorphism.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem originalLevi_projected_rotation_mem
    {EG EL G X : Type*} [Group G] [TopologicalSpace G] [T2Space G] [Group X]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [CompleteSpace EG]
    [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [CompleteSpace EL]
    [IsKilling ℝ (GroupLieAlgebra (Chart EG) G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart EG) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra (Chart EG) G)]
    (ν : a →ₗ[ℝ] ℂ) (L K : Subgroup G)
    [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L]
    (hL : ContMDiff (Chart EL) (Chart EG) ∞ L.subtype)
    (hLimage : (LieGroups.homLieDifferential (I := Chart EL) (J := Chart EG) L.subtype).toLinearMap.range =
      (imaginaryParameterCentralizer a ν).toSubmodule)
    (C : RealCoveringGroup.AlgebraicDoubleCover G X)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart EG) G)
    (he : ∀ α, φ α sl2E ∈ rootSpace a (α.1 : a → ℝ))
    (hf : ∀ α, φ α sl2F ∈ rootSpace a (-(α.1 : a → ℝ)))
    (p : a.root → S →* G) (hp : ∀ α, ContMDiff IS (Chart EG) ∞ (p α))
    (hdp : ∀ α (Y : GroupLieAlgebra IS S),
      LieGroups.homLieDifferential (I := IS) (J := Chart EG) (p α) Y = φ α (sl2TangentLieEquiv Y))
    (ξ : a.root → ℝ → C.preimage K)
    (hproj : ∀ α t, C.proj (ξ α t) = p α (sl2Rotation t)) :
    ∀ (α : {α : a.root // (ν (IsKilling.coroot α.1)).im = 0}) t, C.proj (ξ α.val t) ∈ L := by
  intro α t
  obtain ⟨pL, hcomp, _, _⟩ := exists_smooth_rankOneHom_into_imaginaryParameterLevi
    a ν L hL hLimage α.val α.property (φ α.val) (he α.val) (hf α.val) (p α.val) (hp α.val) (hdp α.val)
  rw [hproj, ← hcomp]
  exact (pL (sl2Rotation t)).property

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A prescribed normalized compact rotation for a root of the Levi lies
in the compact subgroup over the Levi. Its restriction has the same
projection and the same one-parameter subgroup law.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_smooth_normalizedRotation_into_imaginaryParameterLevi
    {EG EJ EK EC G K : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [CompleteSpace EG]
    [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    [NormedAddCommGroup EJ] [NormedSpace ℝ EJ] [CompleteSpace EJ]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK] [CompleteSpace EK]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [CompleteSpace EC]
    [Group K] [TopologicalSpace K] [ChartedSpace EK K] [LieGroup (Chart EK) ∞ K]
    [IsKilling ℝ (GroupLieAlgebra (Chart EG) G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart EG) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra (Chart EG) G)]
    (ν : a →ₗ[ℝ] ℂ) (J : Subgroup G)
    [ChartedSpace EJ J] [LieGroup (Chart EJ) ∞ J]
    (hJ : ContMDiff (Chart EJ) (Chart EG) ∞ J.subtype)
    (hJimage : (LieGroups.homLieDifferential (I := Chart EJ) (J := Chart EG) J.subtype).toLinearMap.range =
      (imaginaryParameterCentralizer a ν).toSubmodule)
    (i : K →* G) (hi : ContMDiff (Chart EK) (Chart EG) ∞ i)
    [ChartedSpace EC ↥(J.comap i)] [LieGroup (Chart EC) ∞ ↥(J.comap i)]
    (hC : ContMDiff (Chart EC) (Chart EK) ∞ (J.comap i).subtype)
    (hCi : ∀ x : ↥(J.comap i),
      Function.Injective (mfderiv (Chart EC) (Chart EK) (J.comap i).subtype x))
    (α : a.root) (hα : (ν (IsKilling.coroot α.1)).im = 0)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart EG) G)
    (he : φ sl2E ∈ rootSpace a (α.1 : a → ℝ))
    (hf : φ sl2F ∈ rootSpace a (-(α.1 : a → ℝ)))
    (γ : ℝ → K) (hγ : IsNormalizedRootRotation (IG := Chart EG) (IK := Chart EK) i φ γ) :
    ∃ γJ : ℝ → ↥(J.comap i), (∀ t, (γJ t : K) = γ t) ∧
      IsNormalizedRootRotation (IG := Chart EG) (IK := Chart EC)
        (i.comp (J.comap i).subtype) φ γJ := by
  have hg (t : ℝ) : i (γ t) = lieGroupExp (I := Chart EG) (t • normalizedRootGenerator φ) := by
    have h₀ : i (γ 0) = 1 := by rw [hγ.2.1, map_one]
    have hadd (s t : ℝ) : i (γ (s + t)) = i (γ s) * i (γ t) := by
      rw [hγ.2.2.1, map_mul]
    have h := oneParameter_eq_lieGroupExp (γ := fun s ↦ i (γ s))
      (hi.comp hγ.1) h₀ hadd t
    rw [hγ.2.2.2] at h
    exact h
  have hZ : normalizedRootGenerator φ ∈
      (LieGroups.homLieDifferential (I := Chart EJ) (J := Chart EG) J.subtype).toLinearMap.range := by
    rw [hJimage]
    exact sl2_image_mem_imaginaryParameterCentralizer a ν α hα φ he hf sl2CompactGenerator
  obtain ⟨Y, hY⟩ := hZ
  let γJ (t : ℝ) : J.comap i := ⟨γ t, by
    change i (γ t) ∈ J
    let dJ := LieGroups.homLieDifferential (I := Chart EJ) (J := Chart EG) J.subtype
    have hd : dJ (t • Y) = t • normalizedRootGenerator φ := (dJ.map_smul t Y).trans
      (congrArg (t • ·) (show dJ Y = normalizedRootGenerator φ from hY))
    have h : ((lieGroupExp (I := Chart EJ) (G := J) (t • Y) : J) : G) = i (γ t) :=
      (lieGroupExp_naturality (I := Chart EJ) (J := Chart EG) J.subtype hJ (t • Y)).trans
        ((congrArg (lieGroupExp (I := Chart EG) (G := G)) hd).trans (hg t).symm)
    exact h ▸ (lieGroupExp (I := Chart EJ) (G := J) (t • Y)).property⟩
  refine ⟨γJ, fun _ ↦ rfl, ?_, Subtype.ext hγ.2.1,
    fun s t ↦ Subtype.ext (hγ.2.2.1 s t), hγ.2.2.2⟩
  intro t
  exact contMDiffAt_of_comp_of_injective_mfderiv hC.contMDiffAt (hCi (γJ t))
    (hγ.1.continuous.subtype_mk _).continuousAt hγ.1.contMDiffAt

set_option backward.isDefEq.respectTransparency false in
/-- A rotation normalized after a smooth injective differential is
normalized for the restricted rank-one Lie homomorphism.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem isNormalizedRootRotation_of_injective_inclusion_differential
    {EK EJ EG K J G : Type*}
    [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    [Group K] [TopologicalSpace K] [ChartedSpace EK K]
    [NormedAddCommGroup EJ] [NormedSpace ℝ EJ] [CompleteSpace EJ]
    [Group J] [TopologicalSpace J] [ChartedSpace EJ J] [LieGroup (Chart EJ) ∞ J]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [Group G] [TopologicalSpace G] [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    (j : J →* G) (hj : ContMDiff (Chart EJ) (Chart EG) ∞ j)
    (hji : Function.Injective (mfderiv (Chart EJ) (Chart EG) j (1 : J)))
    (i : K →* J) (hi : ContMDiff (Chart EK) (Chart EJ) ∞ i)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart EG) G)
    (ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart EJ) J)
    (hψ : ∀ X, mfderiv (Chart EJ) (Chart EG) j (1 : J) (ψ X) = φ X)
    (r : ℝ → K) (hr : IsNormalizedRootRotation (IG := Chart EG) (IK := Chart EK)
      (j.comp i) φ r) :
    IsNormalizedRootRotation (IG := Chart EJ) (IK := Chart EK) i ψ r := by
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_⟩
  apply hji
  change mfderiv (Chart EJ) (Chart EG) j (1 : J)
      (mfderiv (Chart ℝ) (Chart EJ) (fun t ↦ i (r t)) 0 (1 : ℝ)) =
    mfderiv (Chart EJ) (Chart EG) j (1 : J) (ψ sl2CompactGenerator)
  rw [hψ]
  have h0 : i (r 0) = 1 := by rw [hr.2.1, map_one]
  have hc := mfderiv_comp_apply_of_eq (x := (0 : ℝ))
    (hj.mdifferentiableAt (x := (1 : J)) (by simp))
    ((hi.comp hr.1).mdifferentiableAt (x := (0 : ℝ)) (by simp)) h0 (1 : ℝ)
  exact hc.symm.trans hr.2.2.2

end Langlands.RealCoveringGroups
