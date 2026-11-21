import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedConstituentActions
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelLogarithmDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelLogarithmComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelRootSigns
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalInducingNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PrescribedSubgroupDifferential

/-! # Spherical normalizations on the original geometric factor -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite Topology
open LieAlgebra LieModule Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Classical ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness kernelFiniteDimensional
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 3800000 in
set_option synthInstance.maxHeartbeats 220000 in
/-- Two geometric Borel factorizations on the same original linear
factor give the same spherical complementary series in the original
torus model. The logarithm differentials and positive systems are
derived from the two specified factorizations and Borel images.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem geometricBorel_sphericalComplementarySeries_eq_of_factorizations
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    (B T : Subobject G) (hB : IsClosedSubgroupScheme G B)
    (hT : IsClosedSubgroupScheme G T) (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    [Smooth (B : Grp (Over S)).X.hom]
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (ρ : (pt ⟶ G.X) →* Rˣ) (hρ : ContMDiff (Chart G) 𝓘(ℝ, R) ∞ ρ)
    (hρi : Function.Injective ρ) :
    let A := (T : Grp (Over S))
    let C := (B : Grp (Over S))
    let Q := subgroupSchemePoints G B pt
    let : IsClosedImmersion T.arrow.hom.hom.left := hT
    let : IsClosedImmersion B.arrow.hom.hom.left := hB
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    let i : (pt ⟶ C.X) →* (pt ⟶ G.X) := realGroupHom B.arrow
    let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := realGroupHom T.arrow
    let cT := LieGroups.lieAlgebraModelEquiv (I := Chart A) (G := pt ⟶ A.X)
    ∀ (θ : MulAut (pt ⟶ G.X)) [CompactSpace (cartanFixedSubgroup θ)],
      borelThetaIntersection θ Q = subgroupSchemePoints G T pt →
    ∀ {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
      [FiniteDimensional ℝ EB] [ChartedSpace EB Q] [LieGroup 𝓘(ℝ, EB) ∞ Q]
      [IsTopologicalGroup Q] [Finite (Q ⧸ Subgroup.connectedComponentOfOne Q)],
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      (H : Fin 2 → a) (c : Fin 2 → a ≃ₗ[ℝ] Model A)
      (s : Fin 2 → (A ⟶ C)) (p : Fin 2 → (C ⟶ A))
      (m : Fin 2 → (Q →* compactCartanIntersection θ Q))
      (logA : Fin 2 → (Q →* Multiplicative (Model A))),
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j).toLinearMap.range =
        a.toSubmodule →
      (∀ k, (LieGroups.homLieDifferential (I := Chart C) (J := Chart G) i).toLinearMap.range =
        a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 (H k)},
          (rootSpace a (α.1.1 : a → ℝ)).toSubmodule)) →
      (∀ k (X : Tangent A), ((c k).symm (cT X) : Tangent G) =
        LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j X) →
      (∀ k, s k ≫ B.arrow = T.arrow) → (∀ k, s k ≫ p k = 𝟙 A) →
      (∀ k (x : pt ⟶ C.X), (m k (i.rangeRestrict x) : pt ⟶ G.X) *
        j (lieGroupExp (I := Chart A) (cT.symm (logA k (i.rangeRestrict x)).toAdd)) =
          j (x ≫ (p k).hom.hom)) →
      let K := cartanFixedSubgroup θ
      letI : Monoid K := (Subgroup.toGroup K).toMonoid
      let M := compactCartanIntersection θ Q
      let roots (k : Fin 2) := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 (H k))).image
        (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp (c k).symm.toLinearMap)
      let P := fun (k : Fin 2) (ν : Model A →ₗ[ℝ] ℂ) ↦ normalizedPrincipalSeries (Chart G)
        Q K (m k) (logA k) (Representation.trivial ℂ M ℂ) (roots k) ν
      let : ∀ k ν, AddCommGroup (P k ν).toSubmodule :=
        fun k ν ↦ Submodule.addCommGroup (P k ν).toSubmodule
      let U := fun k ↦ distinguishedComplementarySeries (A := Model A) (L := Tangent G)
        (W := fun ν : Model A →ₗ[ℝ] ℂ ↦ (P k ν).toSubmodule) (Representation.trivial ℂ K ℂ)
        (fun ν ↦ (P k ν).toRepresentation)
        (fun ν ↦ normalizedPrincipalSeriesLieAction (Chart G) Q K (m k) (logA k)
          (Representation.trivial ℂ M ℂ) (roots k) ν)
      U 0 = U 1 := by
  intro A C Q _ _ _ _ _ i j cT θ _ hA EB _ _ _ _ _ _ _ a _ H c s p m logA
    hTimage hCimage hc hs hp hfactor K M roots P hAdd U
  let := hAdd
  let : CompleteSpace (Model G) := FiniteDimensional.complete ℝ (Model G)
  let : CompleteSpace EB := FiniteDimensional.complete ℝ EB
  obtain ⟨hBi, hBiRange⟩ := smooth_subgroup_subtype_and_mfderiv_range 𝓘(ℝ, EB) i
    (isClosedEmbedding_realPoints_closedImmersion B.arrow.hom.hom) (realGroupHom_smooth B.arrow)
    Q rfl
  have hUnique (f g : a ≃ₗ[ℝ] Model A)
      (h : ∀ X : Tangent A, (f.symm (cT X) : Tangent G) = (g.symm (cT X) : Tangent G)) :
      f = g := by
    have hsymm : f.symm = g.symm := by
      apply LinearEquiv.ext
      intro Y
      obtain ⟨X, rfl⟩ := cT.surjective Y
      exact Subtype.ext (h X)
    exact congrArg LinearEquiv.symm hsymm
  have hlogs (k : Fin 2) := geometricBorel_logarithm_smooth_of_factorization
    B T hB hT hSplit θ hA (EB := EB) (p k) (m k) (logA k) (hfactor k)
  let d := LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := Chart G) Q.subtype
  have hlogCartan (k : Fin 2) (X : GroupLieAlgebra 𝓘(ℝ, EB) Q) (hX : d X ∈ a) :
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, Model A) (fun b ↦ (logA k b).toAdd) 1 X =
        c k ⟨d X, hX⟩ := by
    obtain ⟨c₀, hc₀, hd⟩ := exists_geometricBorel_full_cartan_logarithm_differential
      B T hB hT hSplit a hTimage θ hA (s k) (p k) (hs k) (hp k)
      (EB := EB) (m k) (logA k) hBi (hlogs k) (hfactor k)
    have he : c₀ = c k := hUnique c₀ (c k) (fun Y ↦ (hc₀ Y).trans (hc k Y).symm)
    exact (hd X hX).trans (congrArg (fun e : a ≃ₗ[ℝ] Model A ↦ e ⟨d X, hX⟩) he)
  have hQimage (k : Fin 2) : d.toLinearMap.range = a.toSubmodule ⊔
      (⨆ α : {α : a.root // 0 < α.1 (H k)}, (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) :=
    hBiRange.trans (hCimage k)
  let ρQ := ρ.comp Q.subtype
  have hρQs : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, R) ∞ ρQ := hρ.comp hBi
  let : Finite ρQ.ker := by
    rw [ρQ.ker_eq_bot_iff.mpr (hρi.comp Subtype.val_injective)]
    infer_instance
  let : Finite Q.subtype.ker := by
    rw [Q.subtype.ker_eq_bot_iff.mpr Subtype.val_injective]
    infer_instance
  have hrd := injective_mfderiv_of_finite_ker ρQ hρQs
  have hqd : Function.Injective d := injective_mfderiv_of_finite_ker Q.subtype hBi
  have he : c 1 = c 0 := hUnique _ _ (fun X ↦ (hc 1 X).trans (hc 0 X).symm)
  have hsign := positive_root_signs_of_positiveRootSpaceSum_eq a (H 0) (H 1)
    ((hQimage 0).symm.trans (hQimage 1))
  have hpositive : (Finset.univ.filter fun α : a.root ↦ 0 < α.1 (H 0)) =
      Finset.univ.filter fun α : a.root ↦ 0 < α.1 (H 1) := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsign α]
  have hroots : roots 0 = roots 1 := by
    simp only [roots, he, hpositive]
  have hlog : ∀ b : Q, (logA 0 b).toAdd = (logA 1 b).toAdd := by
    let jB := LieGroups.homLieHom Q.subtype hBi
    refine originalBorel_vectorCharacters_eq_of_cartan_differentials
      𝓘(ℝ, EB) ρQ hρQs hrd jB hqd a (H 0) (hQimage 0)
      (logA 0) (logA 1) (hlogs 0) (hlogs 1) (ContinuousLinearEquiv.refl ℝ (Model A)) ?_
    intro X hX
    rw [hlogCartan 0 X hX, hlogCartan 1 X hX, he] <;> rfl
  apply Set.ext
  intro ν
  let δ := Representation.trivial ℂ M ℂ
  have hσ : normalizedInducingRepresentation (m 0) (logA 0) δ (roots 0) ν =
      normalizedInducingRepresentation (m 1) (logA 1) δ (roots 1) ν := by
    rw [← hroots]
    simpa only [LinearEquiv.refl_toLinearMap, LinearMap.comp_id, Finset.image_id'] using
      normalizedInducingRepresentation_trivial_eq_of_logarithms (m 0) (m 1) (logA 0) (logA 1)
        (LinearEquiv.refl ℝ (Model A)) (fun b ↦ (hlog b).symm) (roots 0) ν
  let unitaryTest (σ : Representation ℂ Q ℂ) : Prop :=
    let Pσ := smoothFiniteCoinducedSubrepresentation (Chart G) K.subtype Q.subtype σ
    let : AddCommGroup Pσ.toSubmodule := Submodule.addCommGroup (R := ℂ) Pσ.toSubmodule
    IsUnitarizableDistinguishedConstituent Pσ.toRepresentation
      (differentiatedInducedAction (I := Chart G) K.subtype Q.subtype σ)
      (Representation.trivial ℂ K ℂ)
  have hTest := congrArg unitaryTest hσ
  dsimp only [unitaryTest] at hTest
  dsimp only [U, distinguishedComplementarySeries, Membership.mem, Set.instMembership, Set.Mem,
    Set.ofPred, P, normalizedPrincipalSeries, normalizedPrincipalSeriesLieAction]
  exact Iff.of_eq hTest

end Langlands.RealCoveringGroups
