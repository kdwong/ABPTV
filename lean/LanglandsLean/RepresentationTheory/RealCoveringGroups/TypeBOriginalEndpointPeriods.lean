import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicEndpointParity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactLieAction
import LanglandsLean.AlgebraicGroups.RootData.RecognizeTypeBRootSet
import LanglandsLean.AlgebraicGroups.RootData.ClassifiedRootLengths

/-! Periods and the short simple endpoint for the original type B cover. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule Module
open Langlands.AlgebraicGeometry Langlands.Tori Langlands.RootData
open RealCoveringGroup
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "D[" Y "]" => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "I[" Y "]" => 𝓘(ℝ, D[Y])
local notation "Lie[" Y "]" => GroupLieAlgebra I[Y] (S ⟶ Grp.X Y)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom] [IsKilling ℝ Lie[G]] [LieAlgebra.IsSimple ℝ Lie[G]]

private local instance : FiniteDimensional ℝ Lie[G] := inferInstanceAs (FiniteDimensional ℝ D[G])

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [ConnectedSpace E] [T2Space E]
  (C : AlgebraicDoubleCover (S ⟶ G.X) E) (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
  (θ : MulAut (S ⟶ G.X)) (hθ : ∀ y, θ y = y ≫ ϑ.hom.hom)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  (hs : ContMDiff I[G] I[G] ∞ θ) (hi : ContMDiff I[G] I[G] ∞ θ.symm)
  (B : Subgroup (S ⟶ G.X))

variable {nA nK : ℕ}
  [ChartedSpace (Fin nA → ℝ) (borelThetaIntersection θ B)] [LieGroup 𝓘(ℝ, Fin nA → ℝ) ∞ (borelThetaIntersection θ B)]
  [ChartedSpace (Fin nK → ℝ) (C.preimage (cartanFixedSubgroup θ))] [LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ (C.preimage (cartanFixedSubgroup θ))] [CompactSpace (C.preimage (cartanFixedSubgroup θ))]

local notation "IK" => 𝓘(ℝ, Fin nK → ℝ)
local notation "IA" => 𝓘(ℝ, Fin nA → ℝ)

include hp hϑ hθ hc in
set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 10000000 in
/-- The short simple root belonging to the last coordinate has a nonidentity
projected half turn. The full turn of each root is the covering scalar for
the long roots and the identity for the short roots. -/
theorem exists_typeB_original_shortEndpoint_and_periods
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    (hA : (borelThetaIntersection θ B) = subgroupSchemePoints G P S)
    (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]]
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G])
    (rot : a.root → ℝ → (C.preimage (cartanFixedSubgroup θ)))
    (hR : IsNormalizedRootFamily (IG := I[G]) («IK» := IK) («IA» := IA)
      C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hi a φ rot)
    (hproj : ContMDiff IK I[G] ∞ (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype))
    (hCartan : IsCartanInvolution (mulAutDifferential θ hs hi))
    (ha : ∀ v : a, mulAutDifferential θ hs hi (v : Lie[G]) = -(v : Lie[G]))
    (f : a.root → RealSL 2 →* (S ⟶ G.X))
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I[G] ∞ (f i))
    (hdf : ∀ i (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I[G] (f i) 1 v = φ i (sl2TangentLieEquiv v))
    {m : ℕ} (hm : 1 ≤ m) (b₀ : Basis (Fin (m + 1)) ℝ (Dual ℝ a))
    (hroots : Set.range (IsKilling.rootSystem a).root = rootSetB b₀) :
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
    ∀ (e : Lie[T] ≃ₗ[ℝ] a)
      (he : let J : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
        ∀ v, (e v : Lie[G]) = LieGroups.homLieDifferential (I := I[T]) (J := I[G]) J v)
      (χ : a.root → CharacterGroup R T)
      (hχ : ∀ i, IsAlgebraicAdjointWeight G.X.left T.X.left P.arrow.hom.hom.left
        (χ i) (φ i sl2E))
      (hχd : ∀ i v, characterTangentFunctional T (χ i) v = i.1 (e v))
      (c : a.root → CocharacterGroup R T)
      (hcd : ∀ i, e (mfderiv 𝓘(ℝ, ℝ) I[T] (cocharacterRealMap (c i))
        (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot i.1),
      let Q := IsKilling.rootSystem a
      (∃ i : a.root, Q.root i = b₀ (Fin.last m) ∧ C.proj (rot i Real.pi : E) ≠ 1) ∧
      ∀ i : a.root,
        let b := Q.posRootForm ℤ
        let Maximal := ∀ j, b.rootLength j ≤ b.rootLength i
        (Maximal → (rot i (2 * Real.pi) : E) = C.z) ∧
          (¬ Maximal → (rot i (2 * Real.pi) : E) = 1) := by
  classical
  intro T _ _ _ _ e he χ hχ hχd c hcd Q
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : GeometricallyConnected (G.X.left ↘ Spec R) := ‹GeometricallyConnected G.X.hom›
  let : CompactSpace (cartanFixedSubgroup θ) :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  let : ConnectedSpace (C.preimage (cartanFixedSubgroup θ)) :=
    connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm G ϑ hϑ θ hθ hc C hp
  let : Nonempty a.root := by
    have h : b₀ (Fin.last m) ∈ Set.range Q.root := by
      rw [hroots]
      exact Or.inl ⟨Fin.last m, 1, Or.inl rfl, (one_smul ℝ _).symm⟩
    obtain ⟨i, _⟩ := h
    exact ⟨i⟩
  obtain ⟨b, s, hb, hsimp⟩ :=
    exists_based_hasCartanType_B_of_rootSetB Q (Nat.succ_pos m) b₀ hroots
  have htype : TauCeti.HasCartanType Q b (.B (m + 1)) :=
    (TauCeti.hasCartanType_iff b (.B (m + 1))).mpr ⟨s, hb⟩
  have hnot : Q.IsNotG2 :=
    isNotG2_of_hasCartanType_ne_G2 Q b (by simpa using Nat.succ_le_succ hm) htype (by simp)
  have hgen := prescribedRootElements_generate_of_algebraic_cartan G P hP hT hA e he hR hp
    hproj hCartan ha χ hχ hχd c hcd f hf hdf
  obtain ⟨u, hu⟩ := exists_projected_signBasis_of_splitCartan G P hP hT ϑ hϑ hθ hA
    e b hR hp hproj ha f hf hdf hgen
  let i₀ : b.support := s.symm (Fin.last m)
  have hi₀ : Q.root i₀.val = b₀ (Fin.last m) := by
    rw [hsimp i₀, show s i₀ = Fin.last m from s.apply_symm_apply _]
    simp
  have hnontriv : C.proj (rot i₀.val Real.pi : E) ≠ 1 := by
    intro h
    have hM : (preimageCover C (compactCartanIntersection θ B)).proj (prescribedRootElements hR i₀.val) = 1 := Subtype.ext h
    have hv := u.injective ((hu i₀).trans (hM.trans u.map_one.symm))
    have hbad := congrArg (fun v : Multiplicative (b.support → ZMod 2) ↦ v.toAdd i₀) hv
    simpa using hbad
  have hsq := (prescribedRootElements_sq_criterion_of_algebraic_cartan G P hP hT ϑ hϑ hθ
    hc hA e he hp hR hproj hCartan ha χ hχ hχd c hcd f hf hdf).2.1 hnot
  refine ⟨⟨i₀.val, hi₀, hnontriv⟩, fun i ↦ ?_⟩
  have hp' : (rot i (2 * Real.pi) : E) = (rot i Real.pi : E) ^ 2 := by
    rw [two_mul, (hR.2.2.2.2.2 i).2.1.2.2.1, pow_two]
    rfl
  constructor
  · intro h
    exact hp'.trans ((hsq i).mpr h)
  · intro h
    rw [hp']
    rcases prescribedRootElements_sq_eq_one_or_kernel hR i (f i) (hf i) (hdf i) with h₁ | hz
    · exact congrArg Subtype.val h₁
    · exact (h ((hsq i).mp (congrArg Subtype.val hz))).elim

end Langlands.RealCoveringGroups

