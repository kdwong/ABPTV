import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCoordinateCompactProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalEndpointPeriods
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalFullPairedCompactProjection
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixKilling

/-! The definite compact factors of the original connected type B cover. -/
noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieAlgebra.Orthogonal LieModule Matrix Module
open Langlands.AlgebraicGeometry Langlands.Tori Langlands.RootData Langlands.ClassicalAndExceptionalGroups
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
/-- The compact group of the original cover, in the paired matrix coordinates,
is the product of its definite covers. The comparison retains the actual
split Cartan and the projections of every normalized root rotation. -/
theorem exists_typeB_original_covered_product_geometry
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    (hA : (borelThetaIntersection θ B) = subgroupSchemePoints G P S)
    {n₀ : ℕ} [ChartedSpace (Fin n₀ → ℝ) (cartanFixedSubgroup θ)] [LieGroup 𝓘(ℝ, Fin n₀ → ℝ) ∞ (cartanFixedSubgroup θ)]
    (hK : ContMDiff 𝓘(ℝ, Fin n₀ → ℝ) I[G] ∞ (cartanFixedSubgroup θ).subtype)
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
    {m : ℕ} (hm : 1 ≤ m) (eB : typeB (Fin (m + 1)) ℝ ≃ₗ⁅ℝ⁆ Lie[G])
    {L R' : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [ConnectedSpace L] [T2Space L]
    [Group R'] [TopologicalSpace R'] [IsTopologicalGroup R']
    [ConnectedSpace R'] [T2Space R']
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (m + 1)) ℝ) L)
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ) R')
    (hL : IsCoveringMap (CL.proj : L → _)) (hRight : IsCoveringMap (CR.proj : R' → _)) :
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
    ∀ (eA : Lie[T] ≃ₗ[ℝ] a)
      (heA : let t : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
        ∀ v, (eA v : Lie[G]) = LieGroups.homLieDifferential (I := I[T]) (J := I[G]) t v)
      (χ : a.root → CharacterGroup R T)
      (hχ : ∀ i, IsAlgebraicAdjointWeight G.X.left T.X.left P.arrow.hom.hom.left
        (χ i) (φ i sl2E))
      (hχd : ∀ i v, characterTangentFunctional T (χ i) v = i.1 (eA v))
      (κ : a.root → CocharacterGroup R T)
      (hκd : ∀ i, eA (mfderiv 𝓘(ℝ, ℝ) I[T] (cocharacterRealMap (κ i))
        (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot i.1),
      let J := Fin (m + 1)
      let U := Unit ⊕ J
      let Mat := Matrix (U ⊕ J) (U ⊕ J) ℝ
      let D := preimageCover C (cartanFixedSubgroup θ)
      let V := Fin (Fintype.card J - 2)
      ∃ (F : (S ⟶ G.X) →* Matˣ) (c : (cartanFixedSubgroup θ) →*
        (Matrix.specialOrthogonalGroup U ℝ × Matrix.specialOrthogonalGroup J ℝ))
        (E₀ : (L × R') ≃ₜ* (C.preimage (cartanFixedSubgroup θ))) (α₀ : a.root),
        IsCoveringMap (c : (cartanFixedSubgroup θ) → _) ∧ Function.Surjective c ∧
        (∀ k : (cartanFixedSubgroup θ), (F k.val : Mat) = orthogonalProductBlockMatrix (c k)) ∧
        (∀ g, g ∈ (borelThetaIntersection θ B) ↔ (F g : Mat) ∈ orthogonalSplitCartanMatrices Function.Embedding.inr) ∧
        (∀ b : J → ℝ, ∃ g : (borelThetaIntersection θ B), (F g.val : Mat).toBlocks₁₂ =
          orthogonalProductSplitDiagonal Function.Embedding.inr b) ∧
        (∀ k, c (D.proj (E₀ k)) = (CL.proj k.1, CR.proj k.2)) ∧
        E₀ (CL.z, 1) = rot α₀ Real.pi ∧ E₀ (CL.z, CR.z) = D.z ∧
        ∀ α : a.root,
          (∃ (e : Fin 2 ⊕ (Unit ⊕ V) ≃ U) (q : Fin 2 ⊕ V ≃ J) (δ : ℝ), (δ = 1 ∨ δ = -1) ∧
            ((∀ t, c (D.proj (rot α t)) = orthogonalPairedPlaneRotation e q δ t) ∨
              (∀ t, c (D.proj (rot α t)) = orthogonalPairedPlaneRotation e q δ (-t)))) ∨
          (∃ e : Fin 2 ⊕ (Unit ⊕ V) ≃ U,
            (∀ t, c (D.proj (rot α t)) = orthogonalDoubledPlaneRotation (Q := J) e t) ∨
              (∀ t, c (D.proj (rot α t)) = orthogonalDoubledPlaneRotation (Q := J) e (-t))) := by
  classical
  intro T _ _ _ _ eA heA χ hχ hχd κ hκd J U Mat D V
  let : ConnectedSpace (S ⟶ G.X) := C.surjective.connectedSpace hp.continuous
  let : Smooth (G.X.left ↘ Spec R) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ Spec R) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  let : ConnectedSpace (C.preimage (cartanFixedSubgroup θ)) :=
    connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm G ϑ hϑ θ hθ hc C hp
  let : ConnectedSpace (cartanFixedSubgroup θ) := D.surjective.connectedSpace (preimage_proj_isCoveringMap C (cartanFixedSubgroup θ) hp).continuous
  let : LocallyPathConnectedSpace (C.preimage (cartanFixedSubgroup θ)) := ChartedSpace.locallyPathConnectedSpace (Fin nK → ℝ) (C.preimage (cartanFixedSubgroup θ))
  let : PathConnectedSpace (C.preimage (cartanFixedSubgroup θ)) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let : IsKilling ℝ (typeB J ℝ) := isKilling_typeB
  let t : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
  let dA := LieGroups.homLieDifferential (I := I[T]) (J := I[G]) t
  have ht : dA.toLinearMap.range = a.toSubmodule := by
    ext X
    constructor
    · rintro ⟨v, rfl⟩
      exact heA v ▸ (eA v).property
    · intro hX
      obtain ⟨v, hv⟩ := eA.surjective ⟨X, hX⟩
      exact ⟨v, (heA v).symm.trans (congrArg Subtype.val hv)⟩
  obtain ⟨F, hF, d, x, u, c, _, hd, hθd, hx, hu, hcs, hc', hblock, hmem, hdir⟩ :=
    exists_typeB_original_full_paired_compact_projection G ϑ hϑ θ hθ hc hs hi hK P hP hT
      (Nat.succ_pos m) eB a ha ht
  obtain ⟨b, hb, hroots⟩ := exists_rootSetB_of_typeB_pairedRootWeights a x u hu
  obtain ⟨⟨α₀, hα₀, hshort⟩, hper⟩ := exists_typeB_original_shortEndpoint_and_periods
    (G := G) (C := C) (hp := hp) (ϑ := ϑ) (hϑ := hϑ) (θ := θ) (hθ := hθ) (hc := hc)
    (hs := hs) (hi := hi) (B := B) P hP hT hA a φ rot hR hproj hCartan ha
    f hf hdf hm b hroots eA heA χ hχ hχd κ hκd
  have hφ (α : a.root) := (hR.2.2.2.2.2 α).1
  have hrot (α : a.root) := (hR.2.2.2.2.2 α).2.1
  have hweight (H : a) : α₀.1 H = x H (Fin.last m) := by
    change (IsKilling.rootSystem a).root α₀ H = _
    rw [hα₀, hb]
  obtain ⟨E₀, hE₀, hEshort, hEz⟩ := exists_typeB_coverCompact_product_of_original_coordinates hm
    C hp θ hs hi a ha φ rot hφ hrot F hF d hd hθd x hx u hu c hc' hcs hblock
    CL CR hL hRight α₀ (Fin.last m) hweight hshort hper
  refine ⟨F, c, E₀, α₀, hc', hcs, hblock, ?_, ?_, hE₀, hEshort, hEz, ?_⟩
  · intro g
    rw [hA]
    exact hmem g
  · intro b
    obtain ⟨g, hg⟩ := hdir b
    exact ⟨⟨g.val, by rw [hA]; exact g.property⟩, hg⟩
  · intro α
    let j₀ : J := ⟨0, by omega⟩
    let j₁ : J := ⟨1, by omega⟩
    have hj : j₀ ≠ j₁ := fun h ↦ (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
    let q₀ : Fin 2 ⊕ V ≃ J := Classical.choose (exists_typeA_planeIndexEquiv j₀ j₁ hj)
    let idG := MonoidHom.id (S ⟶ G.X)
    have hid (v : Lie[G]) : LieGroups.homLieDifferential (I := I[G]) (J := I[G]) idG v = v :=
      DFunLike.congr_fun (LieGroups.homLieDifferential_id (I := I[G])) v
    have hidS : Function.Surjective (LieGroups.homLieDifferential (I := I[G]) (J := I[G]) idG) :=
      fun v ↦ ⟨v, hid v⟩
    have hD (v : Lie[G]) : matrixGroupLieDifferential F hF v =
        (d (LieGroups.homLieDifferential (I := I[G]) (J := I[G]) idG v) : Mat) := by
      rw [hid, hd]
    exact (hrot α).typeB_compactCurve_eq_standard a θ hs hi ha α (hφ α)
      d hθd x hx u hu q₀ idG contMDiff_id Function.injective_id hidS F hF hD
      (fun t ↦ C.proj (rot α t : E)) (fun _ ↦ rfl)
      (fun t ↦ c (D.proj (rot α t))) (fun t ↦ hblock (D.proj (rot α t)))

end Langlands.RealCoveringGroups

