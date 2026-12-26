import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteAlgebraicSplitCartanParametrization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedFamilyOnSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitCartanType
import LanglandsLean.AlgebraicGroups.RootData.ClassifiedRootLengths

/-! # Petite extensions on the original compact covering group -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

open scoped RealGroupPoints
attribute [local instance] originalCompactComponentsAlgClosure

local notation "𝔤[" g "]" => GroupLieAlgebra (Chart g) (S ⟶ Grp.X g)
attribute [local instance] finiteDimensionalGroupLieAlgebra

open RootPairing
attribute [local instance] fdRepModuleReal fdRepScalarTower

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Proposition 11.1 of ABPTV for the prescribed Borel and nonlinear
double cover of the split simply connected almost simple real group.

Blueprint: unitary_shimura.genuine_petite_compact_parametrization
-/
theorem exists_original_petite_compact_type_bijection
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (t : TauCeti.DynkinType) (hsl : t.IsSimplyLaced)
    (hType : ∃ (hSimple : LieAlgebra.IsSimple ℝ 𝔤[G]),
      let := hSimple
      let : IsKilling ℝ 𝔤[G] := inferInstance
      ∃ (a : LieSubalgebra ℝ 𝔤[G]) (ha : a.IsCartanSubalgebra)
        (htri : IsTriangularizable ℝ a 𝔤[G])
        (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
        (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
        let := ha
        let := htri
        (∀ x : a, mulAutDifferential θ hs hsi (x : 𝔤[G]) = -(x : 𝔤[G])) ∧
          ∃ b : (IsKilling.rootSystem a).Base, TauCeti.HasCartanType (IsKilling.rootSystem a) b t) :
    let : LieAlgebra.IsSimple ℝ 𝔤[G] := hType.choose
    let : IsKilling ℝ 𝔤[G] := inferInstance
    let B := subgroupSchemePoints G B₀ S
    let K := cartanFixedSubgroup θ
    let A := borelThetaIntersection θ B
    let M := compactCartanIntersection θ B
    let Kc := C.preimage K
    let Ac := C.preimage A
    let N := Kc ⊓ Subgroup.normalizer (Ac : Set E)
    let D := Subgroup.subgroupOf Ac N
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
  intro _ _ B K A M Kc Ac N D
  let hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := rfl
  let hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hG.isGeometricallyAlmostSimple
  let hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hG.hasSplitMaximalTorus
  letI : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  obtain ⟨T, hT, hSplit, hTB, hstable⟩ :=
    exists_original_compatible_splitMaximalTorus G hsimple hsplit B₀ hB ϑ hϑ θ hθ hc
  have hA := borelThetaIntersection_geometricBorel_eq_stable_splitTorus
    G T B₀ hT hSplit hB hTB ϑ hϑ θ hθ hc hstable
  let hSL : ∀ (a : LieSubalgebra ℝ 𝔤[G]) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a 𝔤[G]]
      (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
      (∀ x : a, mulAutDifferential θ hs hsi (x : 𝔤[G]) = -(x : 𝔤[G])) → ∀ i j : a.root,
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j := by
    intro a _ _ hs hsi hneg i j
    obtain ⟨_, a₀, ha₀, htri₀, _, _, hneg₀, b₀, hb₀⟩ := hType
    let := ha₀
    let := htri₀
    obtain ⟨b, hb⟩ := exists_hasCartanType_of_original_antiFixedCartan G ϑ hϑ θ hθ hc hs hsi
      a₀ a (fun x ↦ hneg₀ x) hneg b₀ t hb₀
    let : Nonempty a.root := ⟨i⟩
    exact Langlands.RootData.rootLength_eq_of_hasCartanType_isSimplyLaced
      (IsKilling.rootSystem a) b hb hsl ((IsKilling.rootSystem a).posRootForm ℤ) i j
  have h := exists_petite_parametrization_on_splitCartan_with_cartan_data
    G T hT hSplit ϑ hϑ θ hθ B hA hc C hp hSL
  refine h.elim fun nA z ↦ z.elim fun nK z ↦ z.elim fun cA z ↦ z.elim fun cK z ↦ ?_
  refine z.elim fun hLA z ↦ z.elim fun hLK z ↦ z.elim fun hcomp z ↦ z.elim fun a z ↦ z.elim fun ha z ↦ ?_
  refine z.elim fun hs z ↦ z.elim fun hsi z ↦ z.elim fun φ z ↦ z.elim fun rot z ↦ z.elim fun hR z ↦ ?_
  refine z.elim fun w z ↦ z.elim fun q h ↦ ?_
  exact ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, φ, rot, hR, w, q,
    h.1, h.2.1, h.2.2.2.2⟩

end Langlands.RealCoveringGroups
