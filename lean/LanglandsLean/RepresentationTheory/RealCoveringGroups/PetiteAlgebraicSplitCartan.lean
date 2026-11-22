import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteAlgebraicSplitCartanParametrization

/-! # The class parametrization on the original split Cartan -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups


local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

attribute [local instance] originalPetiteOver originalPetiteGrpObj originalPetiteTopology
  originalPetiteSmooth originalPetiteCharts originalPetiteLieGroup originalPetiteT2
  originalPetiteRegularity originalPetiteAlgClosure

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
variable (P : Subobject G)
local notation "T[" p "]" => (p : Grp (Over (Spec R)))
local notation "𝔤[" g "]" => GroupLieAlgebra (Chart g) (S ⟶ Grp.X g)
attribute [local instance] originalPetiteFinite

variable [GeometricallyConnected (G.X.left ↘ Spec R)]
  (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T[P])
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
  (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
  (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
  (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
  (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))

open RootPairing
open scoped Matrix Matrix.Norms.Operator TensorProduct MonoidAlgebra
set_option quotPrecheck false

local notation "K" => cartanFixedSubgroup θ
local notation "A" => borelThetaIntersection θ B
local notation "M" => compactCartanIntersection θ B
local notation "Kc" => C.preimage K
local notation "Ac" => C.preimage A
local notation "Mc" => C.preimage M
local notation "N" => (Kc ⊓ Subgroup.normalizer (Ac : Set E))
local notation "D" => Subgroup.subgroupOf Ac N

attribute [local instance] originalPetiteRealModule originalPetiteScalarTower

section SplitCartan

variable [IsKilling ℝ 𝔤[G]] [LieAlgebra.IsSimple ℝ 𝔤[G]]

include hP hT ϑ hϑ hθ hA hc hp in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- The class parametrization on the original split Cartan. -/
theorem exists_petite_parametrization_on_splitCartan
    (hSL : ∀ (a : LieSubalgebra ℝ 𝔤[G]) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a 𝔤[G]]
      (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
      (∀ x : a, mulAutDifferential θ hs hsi (x : 𝔤[G]) = -(x : 𝔤[G])) → ∀ i j : a.root,
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j) :
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kc),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kc) (hcomp : CompactSpace Kc),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ 𝔤[G]) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤[G]) (rot : a.root → ℝ → Kc)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA) C B K M θ hs hsi a φ rot),
            let : IsTriangularizable ℝ a 𝔤[G] := hR.2.2.2.2.1
            let Q := IsKilling.rootSystem a
            ∃ (w : (↥N ⧸ D) ≃* Q.weylGroup) (q : a.root → ↥N),
              (∀ α, (q α : E) = (rot α (Real.pi / 2) : E)) ∧
              (∀ α, w (QuotientGroup.mk (q α)) = weylGroup.ofIdx Q α) ∧
              ∀ b : Q.Base,
                GenuinePetiteCompactParametrization hR b w := by
  have H₀ :=
    exists_petite_parametrization_on_splitCartan_with_cartan_data
      G P hP hT ϑ hϑ θ hθ B hA hc C hp hSL
  obtain ⟨nA, H⟩ := H₀
  obtain ⟨nK, H⟩ := H
  obtain ⟨cA, H⟩ := H
  letI := cA
  obtain ⟨cK, H⟩ := H
  letI := cK
  obtain ⟨hLA, H⟩ := H
  letI := hLA
  obtain ⟨hLK, H⟩ := H
  letI := hLK
  obtain ⟨hcomp, H⟩ := H
  letI := hcomp
  obtain ⟨a, H⟩ := H
  obtain ⟨ha, H⟩ := H
  letI := ha
  obtain ⟨hs, H⟩ := H
  obtain ⟨hsi, H⟩ := H
  obtain ⟨φ, H⟩ := H
  obtain ⟨rot, H⟩ := H
  obtain ⟨hR, H⟩ := H
  letI : IsTriangularizable ℝ a 𝔤[G] := hR.2.2.2.2.1
  obtain ⟨w, H⟩ := H
  obtain ⟨q, hq, hw, _, _, hclass⟩ := H
  exact ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, φ, rot, hR, w, q,
    hq, hw, hclass⟩

end SplitCartan

end Langlands.RealCoveringGroups


