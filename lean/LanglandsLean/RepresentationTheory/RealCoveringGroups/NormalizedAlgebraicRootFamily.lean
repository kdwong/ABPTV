import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineCorootEndpoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineRankOneIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRankOneCocharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRotationExistence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleRootNormalization

/-! # Normalized root families on the original algebraic Cartan -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

variable (𝔾 : Scheme) [𝔾.Over (Spec R)] [IsAlgebraicGroup 𝔾 (Spec R)]
local notation "GrpOf[" t "]" => Grp.mk (Scheme.asOver t (Spec R))
local notation "RealPt[" t "]" => points ℝ t ℝ

local instance normalizedRootFamilyAffine : IsAffine 𝔾 := isAffine_of_isAffineHom (𝔾 ↘ Spec R)
local instance : TopologicalSpace RealPt[𝔾] := realPointsTopology 𝔾
local instance : T2Space RealPt[𝔾] := realPoints_t2Space 𝔾

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [ChartedSpace HG RealPt[𝔾]] [LieGroup IG ∞ RealPt[𝔾]]

local instance : CompleteSpace EG := FiniteDimensional.complete ℝ EG
local instance : LieGroup IG (minSmoothness ℝ 3) RealPt[𝔾] :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)
local instance : FiniteDimensional ℝ (GroupLieAlgebra IG RealPt[𝔾]) :=
  inferInstanceAs (FiniteDimensional ℝ EG)

variable (θ : MulAut RealPt[𝔾]) (B : Subgroup RealPt[𝔾])
local notation "A[" t "," b "]" => borelThetaIntersection t b

variable {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA A[θ, B]] [LieGroup IA ∞ A[θ, B]] [BoundarylessManifold IA A[θ, B]]
  {a : LieSubalgebra ℝ (GroupLieAlgebra IG RealPt[𝔾])}

set_option backward.isDefEq.respectTransparency false in
private theorem exists_cartan_cocharacter_factor
    (hLie : IsSubgroupLieAlgebra (I := IG) (IS := IA) A[θ, B] a)
    (P : Subobject GrpOf[𝔾]) (hP : IsClosedSubgroupScheme GrpOf[𝔾] P)
    (hA : A[θ, B] = subgroupSchemePoints GrpOf[𝔾] P S)
    (d : CocharacterGroup R GrpOf[𝔾])
    (hd : mfderiv 𝓘(ℝ, ℝ) IG (cocharacterRealMap d) (1 : ℝˣ) (1 : ℝ) ∈ a) :
    ∃ c : CocharacterGroup R (P : Grp (Over (Spec R))), c ≫ P.arrow = d := by
  let : IsAffine (GrpOf[𝔾]).X.left := normalizedRootFamilyAffine 𝔾
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let Z : a := ⟨mfderiv 𝓘(ℝ, ℝ) IG (cocharacterRealMap d) (1 : ℝˣ) (1 : ℝ), hd⟩
  let e := subgroupLieAlgebraEquiv (A[θ, B]) hLie
  let Y := e.symm Z
  have hY : @Eq EG (mfderiv IA IG (A[θ, B]).subtype (1 : A[θ, B]) Y) (Z : GroupLieAlgebra IG RealPt[𝔾]) :=
    (subgroupLieAlgebraEquiv_apply (A[θ, B]) hLie Y).symm.trans
      (congrArg (fun X : a ↦ (X : GroupLieAlgebra IG RealPt[𝔾])) (e.apply_symm_apply Z))
  let u (t : ℝ) : ℝˣ := Units.mk0 (Real.exp t) (Real.exp_ne_zero t)
  have hu : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ u :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val Real.contDiff_exp.contMDiff
  have hu₀ : u 0 = 1 := Units.ext Real.exp_zero
  have hu_add (s t : ℝ) : u (s + t) = u s * u t := Units.ext (Real.exp_add s t)
  have hs := contMDiff_cocharacterRealMap (I := IG) 𝔾 d
  have hcurve (t : ℝ) : cocharacterRealMap d (u t) =
      (A[θ, B]).subtype (lieGroupExp (I := IA) (t • Y)) := by
    have hs' : ContMDiff 𝓘(ℝ, ℝ) IG ∞ (fun s ↦ cocharacterRealMap d (u s)) := hs.comp hu
    have h0 : cocharacterRealMap d (u 0) = 1 := by rw [hu₀, map_one]
    have hadd (s t : ℝ) : cocharacterRealMap d (u (s + t)) =
        cocharacterRealMap d (u s) * cocharacterRealMap d (u t) := by rw [hu_add, map_mul]
    have hgen := mfderiv_comp_real_exp_unit_zero (cocharacterRealMap d) hs
    change @Eq EG (mfderiv 𝓘(ℝ, ℝ) IG (fun s ↦ cocharacterRealMap d (u s)) 0 (1 : ℝ))
      (Z : GroupLieAlgebra IG RealPt[𝔾]) at hgen
    calc
      cocharacterRealMap d (u t) = lieGroupExp (I := IG)
          (t • mfderiv 𝓘(ℝ, ℝ) IG (fun s ↦ cocharacterRealMap d (u s)) 0 (1 : ℝ)) :=
        oneParameter_eq_lieGroupExp hs' h0 hadd t
      _ = lieGroupExp (I := IG) (t • mfderiv IA IG (A[θ, B]).subtype (1 : A[θ, B]) Y) :=
        congrArg (fun X : EG ↦ lieGroupExp (I := IG) (G := RealPt[𝔾]) (t • X)) (hgen.trans hY.symm)
      _ = _ := by rw [lieGroupExp_naturality (A[θ, B]).subtype hLie.1, map_smul]
  have hGm : IsSplitTorus ℝ (𝔾ₘ R) :=
    ⟨FGModuleCat.of ℤ ℤ, inferInstance, ⟨Iso.refl _⟩⟩
  apply exists_groupHom_factor_of_comp_squareRealPoints (𝔾ₘ R) hGm P.arrow d
  intro p
  let x := characterRealUnit (A := 𝔾ₘ R) (𝟙 (𝔾ₘ R)) p
  have hx : gmRealPoint x = p := by
    simpa only [Grp.id_hom_hom, Category.comp_id] using
      gmRealPoint_characterRealUnit (𝟙 (𝔾ₘ R)) p
  let t := Real.log ((x ^ 2 : ℝˣ) : ℝ)
  have ht : u t = x ^ 2 := by
    apply Units.ext
    change Real.exp t = ((x ^ 2 : ℝˣ) : ℝ)
    exact Real.exp_log (by rw [Units.val_pow_eq_pow_val]; exact sq_pos_of_ne_zero x.ne_zero)
  have hp : gmRealPoint (u t) = p ^ 2 := by
    let : Group (S ⟶ multiplicativeGroup R) := ((yonedaGrp.obj (𝔾ₘ R)).obj (op S)).str
    rw [ht]
    exact (gmRealPointHom.map_pow x 2).trans (congrArg (fun q : S ⟶ (𝔾ₘ R).X ↦ q ^ 2) hx)
  have hm : cocharacterRealMap d (u t) ∈ A[θ, B] := by
    rw [hcurve]
    exact (lieGroupExp (I := IA) (t • Y)).property
  rw [hA] at hm
  obtain ⟨q, hq⟩ := (mem_subgroupSchemePoints_iff GrpOf[𝔾] P S _).mp hm
  refine ⟨q, ?_⟩
  change q ≫ P.arrow.hom.hom = (p ^ 2) ≫ d.hom.hom
  rw [← hp]
  exact hq

variable [IsKilling ℝ (GroupLieAlgebra IG RealPt[𝔾])]
  [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra IG RealPt[𝔾])]
  {E : Type*} [Group E] [TopologicalSpace E] [T2Space E]
  (C : RealCoveringGroup.AlgebraicDoubleCover RealPt[𝔾] E)
  {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}

local notation "K̃[" c "," t "]" => RealCoveringGroup.AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)

variable {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]] [BoundarylessManifold IK K̃[C, θ]] [CompactSpace K̃[C, θ]]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The given algebraic Cartan and its Lie algebra determine a normalized
family of root homomorphisms and lifted rotations. Each diagonal is the
differential of a cocharacter of that Cartan, and every prescribed endpoint
lies in the original covering preimage of the compact Cartan intersection.

Blueprint: unitary_shimura.normalized_algebraic_root_family
-/
theorem exists_normalized_rootFamily_of_algebraicCartan
    (hinv : Function.Involutive θ)
    (hCartan : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (hneg : ∀ X : a, mulAutDifferential θ hθ hθi (X : GroupLieAlgebra IG RealPt[𝔾]) =
      -(X : GroupLieAlgebra IG RealPt[𝔾]))
    (hp : IsCoveringMap (C.proj : E → RealPt[𝔾]))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
    (hLie : IsSubgroupLieAlgebra (I := IG) (IS := IA) A[θ, B] a)
    (P : Subobject GrpOf[𝔾]) (hP : IsClosedSubgroupScheme GrpOf[𝔾] P)
    (hA : A[θ, B] = subgroupSchemePoints GrpOf[𝔾] P S) :
    ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG RealPt[𝔾])
      (rot : a.root → ℝ → K̃[C, θ])
      (f : a.root → RealCoveringGroup.RealSL 2 →* RealPt[𝔾])
      (c : a.root → CocharacterGroup R (P : Grp (Over (Spec R)))),
      IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
        C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hθ hθi a φ rot ∧
      (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α)) ∧
      (∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
        @Eq EG (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X) (φ α (sl2TangentLieEquiv X))) ∧
      (∀ α, @Eq EG (mfderiv 𝓘(ℝ, ℝ) IG (cocharacterRealMap (c α ≫ P.arrow))
        (1 : ℝˣ) (1 : ℝ)) (IsKilling.coroot α.1 : GroupLieAlgebra IG RealPt[𝔾])) ∧
      ∀ α, φ α sl2H = (IsKilling.coroot α.1 : GroupLieAlgebra IG RealPt[𝔾]) := by
  classical
  let i := C.proj.comp (K̃[C, θ]).subtype
  let : Finite i.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  have hRange := range_mfderiv_preimage_cartanFixedSubgroup θ C hθ hθi hp hi
  have hex (α : a.root) :
      ∃ (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG RealPt[𝔾])
        (rot : ℝ → K̃[C, θ]) (f : RealCoveringGroup.RealSL 2 →* RealPt[𝔾])
        (c : CocharacterGroup R (P : Grp (Over (Spec R)))),
        IsNormalizedRootHom (IG := IG) (IC := IK) a i θ hθ hθi α φ ∧
        IsNormalizedRootRotation (IG := IG) (IK := IK) i φ rot ∧
        (rot Real.pi : E) ∈ C.preimage (compactCartanIntersection θ B) ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ f ∧
        (∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
          @Eq EG (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG f 1 X) (φ (sl2TangentLieEquiv X))) ∧
        @Eq EG (mfderiv 𝓘(ℝ, ℝ) IG (cocharacterRealMap (c ≫ P.arrow)) (1 : ℝˣ) (1 : ℝ))
          (IsKilling.coroot α.1 : GroupLieAlgebra IG RealPt[𝔾]) ∧
        φ sl2H = (IsKilling.coroot α.1 : GroupLieAlgebra IG RealPt[𝔾]) := by
    obtain ⟨φ, hφ, hH, hE, hτ⟩ :=
      exists_cartan_root_sl2Hom a (mulAutDifferential θ hθ hθi) hCartan hneg α
    have hHa : φ sl2H ∈ a := hH ▸ (IsKilling.coroot α.1).property
    have hZ : normalizedRootGenerator φ ∈ LinearMap.range (mfderiv IK IG i (1 : K̃[C, θ])).toLinearMap := by
      rw [show LinearMap.range (mfderiv IK IG i (1 : K̃[C, θ])).toLinearMap = _ from hRange]
      apply (mem_fixedLieSubalgebra (L := GroupLieAlgebra IG RealPt[𝔾]) _ _).mpr
      simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator] using
        (hτ sl2CompactGenerator).symm
    obtain ⟨rot, hrot, _⟩ := exists_unique_normalizedRootRotation_of_mem_range i hi φ hZ
    obtain ⟨f, ⟨hf, hdf⟩, _⟩ := existsUnique_rankOneHom_of_algebraicGroup 𝔾 φ
    obtain ⟨d, ⟨hd, _⟩, _⟩ := existsUnique_rankOne_cocharacter 𝔾 φ
    obtain ⟨c, hc⟩ := exists_cartan_cocharacter_factor 𝔾 θ B hLie P hP hA d (hd.symm ▸ hHa)
    have hd' : @Eq EG (mfderiv 𝓘(ℝ, ℝ) IG (cocharacterRealMap (c ≫ P.arrow))
        (1 : ℝˣ) (1 : ℝ)) (φ sl2H) := hc.symm ▸ hd
    have hm := IsNormalizedRootRotation.pi_mem_preimage_compactCartanIntersection 𝔾 P c θ B
      hA.symm hθ hθi φ hτ f hf hdf hd' C rot hrot hi
    exact ⟨φ, rot, f, c, ⟨hi, hφ, hHa, hE, hZ, hτ⟩, hrot, hm, hf, hdf, hd'.trans hH, hH⟩
  choose φ rot f c hφ hrot hm hf hdf hd hH using hex
  exact ⟨φ, rot, f, c, ⟨rfl, rfl, hinv, hLie, inferInstance, fun α ↦ ⟨hφ α, hrot α, hm α⟩⟩,
    hf, hdf, hd, hH⟩

end Langlands.RealCoveringGroups
