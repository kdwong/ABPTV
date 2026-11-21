import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactCayleyPlaneRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactConnected
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalCompactComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalRootGenerators
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADiagonalOrderedRootBase
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAPrescribedWeylPetite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteSignedGenerators

/-! # The type A classification for projected original root rotations -/

noncomputable section

open Matrix LieAlgebra LieModule LieGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialLinearCofactor TypeACompactCayley SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {E H G V B K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace B] {Iₖ : ModelWithCorners ℝ V B}
  [Group K] [TopologicalSpace K] [ChartedSpace B K] [LieGroup Iₖ ∞ K] [CompactSpace K]

local notation "J" => Fin (n + 1)
local notation "M" => Matrix J J ℝ
local notation "𝔤" => GroupLieAlgebra I G
local notation "L" => SpecialLinear.sl J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "Aₘ" => specialLinearDiagonalCartan J
local notation "Kₘ" => specialLinearOrthogonalSubgroup J
local notation "Nₘ" => ((Kₘ ⊓ Subgroup.normalizer (Aₘ : Set SL)) : Subgroup SL)
local notation "𝔰" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
set_option quotPrecheck false in
local notation "Iₘ" => 𝓘(ℝ, ↥𝔰)
local notation "compactEquiv" => (specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J))

local instance typeAProjectedPetiteRegularity : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance typeAProjectedPetiteFiniteDimensional : FiniteDimensional ℝ 𝔤 := by
  change FiniteDimensional ℝ E
  infer_instance

local instance typeAProjectedCompactSpace : CompactSpace ↥Kₘ := compactSpace_typeACompactCayley

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4400000 in
/-- The spherical classification on the type A matrix group holds
for the projected normalized generators. Their quarter turns give
the prescribed reflections under the same Weyl identification.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem exists_typeA_sphericalPetite_of_matrix_exponential
    (j : J) (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ L)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤] [IsTriangularizable ℝ a 𝔤]
    (hdiag : ∀ X : 𝔤, X ∈ a ↔ (d X : M).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hθd : ∀ X, (d (mulAutDifferential θ hθ hθi X) : M) = -(d X : M)ᵀ)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := I) (IC := Iₖ) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → Kₘ) (hη₀ : ∀ α, η α 0 = 1)
    (hExp : ∀ α t, (η α t).val.val = NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : M))) :
    let P := IsKilling.rootSystem a
    let Z := fun α ↦ rootCompactGenerator (I := Iₘ) (η α) (hη₀ α)
    (∀ α, ContMDiff 𝓘(ℝ, ℝ) Iₘ ∞ (η α)) ∧
    ∃ (w : Nₘ ⧸ (Aₘ).subgroupOf Nₘ ≃* P.weylGroup) (base : P.Base) (q : a.root → Nₘ),
      (∀ α, (q α).val = (η α (Real.pi / 2)).val) ∧
      (∀ α, w (QuotientGroup.mk (q α)) = RootPairing.weylGroup.ofIdx P α) ∧
      SphericalPetiteClassification (I := Iₘ) P base Aₘ Kₘ Z w := by
  classical
  intro P Z
  obtain ⟨base, s, hbase, hCartan⟩ := exists_typeADiagonalCartanIn_based_typeA d a hdiag
  obtain ⟨u, hu⟩ := exists_weylEquiv_typeA P base s hCartan
  have hpair (α : a.root) : ∃ p q : J, p ≠ q ∧
      (∀ X : a, α.1 X = (d X.val : M) p p - (d X.val : M) q q) ∧
      ∀ i : base.support, (i : a.root) = α →
        p = (s i).castSucc ∧ q = (s i).succ := by
    by_cases h : α ∈ base.support
    · let i : base.support := ⟨α, h⟩
      refine ⟨(s i).castSucc, (s i).succ, ?_, hbase i, fun k hk ↦ ?_⟩
      · intro h
        have hh := congrArg Fin.val h
        simp at hh
      · have hk' : k = i := Subtype.ext hk
        subst k
        exact ⟨rfl, rfl⟩
    · obtain ⟨p, q, _, hpq, hα, _, _⟩ :=
        exists_typeANormalizedRootGenerator_eq_signed_pair b d a hdiag θ hθ hθi hθd α (φ α) (hφ α)
      exact ⟨p, q, hpq, hα, fun i hi ↦ (h (hi ▸ i.property)).elim⟩
  choose p q hpq hcoords hsimple using hpair
  choose e he₀ he₁ using fun α ↦ exists_typeA_planeIndexEquiv (p α) (q α) (hpq α)
  let std (α : a.root) : ℝ → Kₘ := compactEquiv ∘ typeACompactPlaneRotation (e α)
  choose ψ hdf hstd using fun α ↦ exists_typeACompactCayleyPlaneRotation_from_differential j (e α)
  have horient (α : a.root) : η α = std α ∨ η α = (fun t ↦ std α (-t)) := by
    obtain ⟨c, hc, hgen⟩ := typeANormalizedRootGenerator_eq_signed_pair b d a hdiag θ hθ hθi hθd
      α (φ α) (hφ α) (p α) (q α) (hpq α) (hcoords α)
    exact typeACompactCayleyRotation_eq_or_reverse_of_matrixExp j (e α) (η α) c hc (fun t ↦ by
      rw [hExp, hgen, he₀, he₁])
  have hsmooth (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) Iₘ ∞ (η α) := by
    rcases horient α with h | h
    · rw [h]
      exact (hstd α).1
    · rw [h]
      exact (hstd α).1.comp contMDiff_id.neg
  let Zstd (α : a.root) := rootCompactGenerator (I := Iₘ) (std α) (hstd α).2.1
  have hZ (α : a.root) : Z α = Zstd α ∨ Z α = -Zstd α := by
    let tangent (f : ℝ → Kₘ) := mfderiv 𝓘(ℝ, ℝ) Iₘ f 0 (1 : ℝ)
    rcases horient α with h | h
    · left
      simpa only [Z, Zstd, tangent, rootCompactGenerator_eq_mfderiv] using congrArg tangent h
    · right
      have hn := rootCompactGenerator_reverse (I := Iₘ) (std α) (hstd α).1 (hstd α).2.1
      rw [rootCompactGenerator_eq_mfderiv, rootCompactGenerator_eq_mfderiv] at hn
      exact (congrArg tangent h).trans hn
  let : ConnectedSpace ↥Kₘ := (pathConnectedSpace_specialLinearOrthogonalSubgroup («J» := J)).connectedSpace
  let : IsTopologicalGroup ↥Kₘ := topologicalGroup_of_lieGroup Iₘ ∞
  let w := (typeACompactWeylEquiv (ι := J)).trans u
  have hclass : SphericalPetiteClassification (I := Iₘ) P base Aₘ Kₘ Zstd w :=
    typeA_sphericalPetiteClassification_for_weylEquiv P base s hCartan
      contMDiff_typeACompactCayley_entry e
      (fun i ↦ (he₀ i).trans (hsimple i i rfl).1)
      (fun i ↦ (he₁ i).trans (hsimple i i rfl).2)
      ψ std hstd (contMDiff_typeACompactCayley_subtype j)
      (fun α ↦ contMDiff_typeASpecialLinearPlaneInclusion_cofactor j (e α)) hdf u hu
  choose v hv hvperm using fun α ↦ exists_typeACompactNormalizer_signedQuarter (e α) (η α) (horient α)
  refine ⟨hsmooth, w, base, v, hv, fun α ↦ ?_,
    (sphericalPetiteClassification_iff_of_signed_generators P base Aₘ Kₘ Zstd Z hZ w).mp hclass⟩
  change u (typeACompactNormalizerPermutation (v α)) = RootPairing.weylGroup.ofIdx P α
  rw [hvperm, he₀, he₁]
  exact typeADiagonalCartanIn_weylEquiv_swap d a hdiag base s hbase u hu α
    (p α) (q α) (hpq α) (hcoords α)

end Langlands.RealCoveringGroups
