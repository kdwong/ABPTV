import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineCorootComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCartanEndpointGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProjectedCartanSignGeneration
import Mathlib.Analysis.Matrix.Normed

/-! # Generation of the normalized covering Cartan from integral cocharacter span -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

variable (𝔾 : Scheme) [𝔾.Over (Spec R)] [IsAlgebraicGroup 𝔾 (Spec R)]

local notation "GrpOf[" t "]" => Grp.mk (Scheme.asOver t (Spec R))
local notation "RealPt[" t "]" => points ℝ t ℝ

local instance normalizedEndpointTopology : TopologicalSpace RealPt[𝔾] := realPointsTopology 𝔾
local instance normalizedEndpointT2 : T2Space RealPt[𝔾] := by
  have : IsAffine 𝔾 := isAffine_of_isAffineHom (𝔾 ↘ Spec R)
  exact realPoints_t2Space 𝔾

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [ChartedSpace HG RealPt[𝔾]] [LieGroup IG ∞ RealPt[𝔾]]

local instance normalizedEndpointComplete : CompleteSpace EG := FiniteDimensional.complete ℝ EG

local instance normalizedEndpointRegularity : LieGroup IG (minSmoothness ℝ 3) RealPt[𝔾] :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance normalizedEndpointAmbientFinite :
    FiniteDimensional ℝ (GroupLieAlgebra IG RealPt[𝔾]) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable [IsKilling ℝ (GroupLieAlgebra IG RealPt[𝔾])]
  {a : LieSubalgebra ℝ (GroupLieAlgebra IG RealPt[𝔾])} [a.IsCartanSubalgebra]
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  (C : RealCoveringGroup.AlgebraicDoubleCover RealPt[𝔾] E) (θ : MulAut RealPt[𝔾])
  {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm} (B : Subgroup RealPt[𝔾])

local notation "K̃[" c "," t "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)

variable {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]] [BoundarylessManifold IK K̃[C, θ]]
  [CompactSpace K̃[C, θ]] [ConnectedSpace K̃[C, θ]]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]
  {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG RealPt[𝔾]}
  {rot : a.root → ℝ → K̃[C, θ]}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- For the original split Cartan and its covering preimage, spanning
integral pairing vectors for the algebraic cocharacters realizing the
normalized diagonals imply generation by the actual lifted root endpoints.

Blueprint: unitary_shimura.projected_cartan_sign_generation
-/
theorem prescribedRootElements_generate_of_spanning_coroot_family
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
      C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hθ hθi a φ rot)
    (hp : IsCoveringMap (C.proj : E → RealPt[𝔾]))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
    (hCartan : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG RealPt[𝔾]) = -(h : GroupLieAlgebra IG RealPt[𝔾]))
    (f : a.root → RealCoveringGroup.RealSL 2 →* RealPt[𝔾])
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      @Eq EG (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X) (φ α (sl2TangentLieEquiv X)))
    (P : Subobject GrpOf[𝔾]) (hP : IsClosedSubgroupScheme GrpOf[𝔾] P)
    {L J : Type} [AddCommGroup L] [Finite J] (b : Module.Basis J ℤ L)
    (e : (P : Grp (Over (Spec R))) ≅
      { X := diagGroupOver R L, grp := diagGroupOver.instGrpObj R L })
    (ϑ : GrpOf[𝔾] ⟶ GrpOf[𝔾]) (hϑ : ϑ ≫ ϑ = 𝟙 GrpOf[𝔾])
    (hreal : ∀ x : RealPt[𝔾], θ x = x ≫ ϑ.hom.hom)
    (hA : borelThetaIntersection θ B = subgroupSchemePoints GrpOf[𝔾] P S)
    {I : Type*} (c : I → CocharacterGroup R (P : Grp (Over (Spec R)))) (β : I → a.root)
    (hd : ∀ i, @Eq EG (mfderiv 𝓘(ℝ, ℝ) IG
      (cocharacterRealMap (c i ≫ P.arrow)) (1 : ℝˣ) (1 : ℝ)) (φ (β i) sl2H))
    (n : I → J → ℤ)
    (hpair : ∀ i j, (c i).hom.hom ≫ (e.hom ≫ diagonalMonomialCharacter R L (b j)).hom.hom =
      (𝟙 (multiplicativeGroup R)) ^ n i j)
    (hspan : Submodule.span ℤ (Set.range n) = ⊤) :
    Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤ := by
  let : IsAffine 𝔾 := isAffine_of_isAffineHom (𝔾 ↘ Spec R)
  let : IsAffine (GrpOf[𝔾]).X.left := ‹IsAffine 𝔾›
  let q : K̃[C, θ] → cartanFixedSubgroup θ := C.proj.subgroupComap (cartanFixedSubgroup θ)
  have hqc : Continuous q := (preimage_proj_isCoveringMap C (cartanFixedSubgroup θ) hp).continuous
  have hqs : Function.Surjective q := preimage_proj_surjective C (cartanFixedSubgroup θ)
  let : CompactSpace (cartanFixedSubgroup θ) := Function.Surjective.compactSpace hqc hqs
  let m (α : a.root) := (preimageCover C (compactCartanIntersection θ B)).proj
    (prescribedRootElements hR α)
  have hgen' : Subgroup.closure (Set.range (m ∘ β)) = ⊤ := by
    refine compactCartanIntersection_generated_of_cocharacter_span GrpOf[𝔾] P hP b e ϑ hϑ θ hreal B hA
      c n hpair hspan (m ∘ β) ?_
    intro i
    change C.proj (rot (β i) Real.pi : E) = cocharacterRealMap (c i ≫ P.arrow) (-1)
    have hγ := (hR.2.2.2.2.2 (β i)).2.1
    have h := congrFun (hγ.project_eq_map_sl2Rotation (hR.2.2.2.2.2 (β i)).1.1
      (f (β i)) (hf (β i)) (hdf (β i))) Real.pi
    change C.proj (rot (β i) Real.pi : E) = f (β i) (sl2Rotation Real.pi) at h
    rw [h, sl2Rotation_pi]
    exact map_neg_one_eq_cocharacter_of_differential 𝔾 (c i ≫ P.arrow) (φ (β i))
      (f (β i)) (hf (β i)) (hdf (β i)) (hd i)
  have hgen : Subgroup.closure (Set.range m) = ⊤ := by
    apply top_unique
    rw [← hgen']
    exact Subgroup.closure_mono (fun _ ⟨i, hi⟩ ↦ ⟨β i, hi⟩)
  obtain ⟨d, i, hclosed⟩ := exists_closedImmersion_generalLinear (k := ℝ) 𝔾
  let : IsClosedImmersion i.hom.hom.left := hclosed
  let A := Matrix (Fin d) (Fin d) ℝ
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  let ρ : RealPt[𝔾] →* Aˣ := generalLinearRealPointHom 𝔾 d i
  have hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ := TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ
    (continuous_generalLinearRealPointHom 𝔾 d i)
  exact prescribedRootElements_generate_of_projected_generate_of_cartan hR hp hi hCartan ha ρ hρ
    (injective_generalLinearRealPointHom 𝔾 d i) f hf hdf hgen

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The cocharacters indexed by all roots give the preceding generation
criterion when their pairing vectors span the cocharacter lattice.

Blueprint: unitary_shimura.projected_cartan_sign_generation
-/
theorem prescribedRootElements_generate_of_splitCartan_coroot_span
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
      C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hθ hθi a φ rot)
    (hp : IsCoveringMap (C.proj : E → RealPt[𝔾]))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
    (hCartan : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG RealPt[𝔾]) = -(h : GroupLieAlgebra IG RealPt[𝔾]))
    (f : a.root → RealCoveringGroup.RealSL 2 →* RealPt[𝔾])
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      @Eq EG (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X) (φ α (sl2TangentLieEquiv X)))
    (P : Subobject GrpOf[𝔾]) (hP : IsClosedSubgroupScheme GrpOf[𝔾] P)
    {L J : Type} [AddCommGroup L] [Finite J] (b : Module.Basis J ℤ L)
    (e : (P : Grp (Over (Spec R))) ≅
      { X := diagGroupOver R L, grp := diagGroupOver.instGrpObj R L })
    (ϑ : GrpOf[𝔾] ⟶ GrpOf[𝔾]) (hϑ : ϑ ≫ ϑ = 𝟙 GrpOf[𝔾])
    (hreal : ∀ x : RealPt[𝔾], θ x = x ≫ ϑ.hom.hom)
    (hA : borelThetaIntersection θ B = subgroupSchemePoints GrpOf[𝔾] P S)
    (c : a.root → CocharacterGroup R (P : Grp (Over (Spec R))))
    (hd : ∀ α, @Eq EG (mfderiv 𝓘(ℝ, ℝ) IG
      (cocharacterRealMap (c α ≫ P.arrow)) (1 : ℝˣ) (1 : ℝ)) (φ α sl2H))
    (n : a.root → J → ℤ)
    (hpair : ∀ α j, (c α).hom.hom ≫ (e.hom ≫ diagonalMonomialCharacter R L (b j)).hom.hom =
      (𝟙 (multiplicativeGroup R)) ^ n α j)
    (hspan : Submodule.span ℤ (Set.range n) = ⊤) :
    Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤ :=
  prescribedRootElements_generate_of_spanning_coroot_family (IG := IG) (IK := IK) (IA := IA)
    𝔾 C θ B hR hp hi hCartan ha f hf hdf P hP b e ϑ hϑ hreal hA c id hd n hpair hspan

end Langlands.RealCoveringGroups
