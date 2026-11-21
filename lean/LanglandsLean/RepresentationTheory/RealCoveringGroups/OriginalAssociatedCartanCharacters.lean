import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalMetaplecticRootCriterion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedCartanComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedPseudosphericalAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalWeylInvariance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualAssociatedLatticeImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualRationalCorootLift
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalEndpointCommutatorAssembly
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualCompactImageFromEndpoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanFromInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanSignKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TorusHomFromActualCocharacters

/-! # The associated compact Cartan characters of the original double cover

The lattice calculation of the kernel and the geometric comparison of
metaplectic roots are applied to the same coroot endpoints of the
original normalized root family. The character action is then the
tensor action on the genuine pseudospherical representations.
-/

open Lean Meta Elab Tactic in
local elab "as_zeta_aux_lemma" " => " tactics:tacticSeq : tactic => withMainContext do
  let goal ← getMainGoal
  let goals ← Tactic.run goal (evalTactic tactics)
  unless goals.isEmpty do
    throwError "The auxiliary proof has open goals."
  let proof ← instantiateMVars (mkMVar goal)
  let term ← mkAuxTheorem (← goal.getType) proof (zetaDelta := true)
  goal.assign term

open Lean in
private partial def removeUnusedProofLets (e : Expr) : Expr :=
  e.replace fun e =>
    match e with
    | .letE n t v b nondep =>
      let body := removeUnusedProofLets b
      if body.hasLooseBVar 0 then
        some (.letE n (removeUnusedProofLets t) (removeUnusedProofLets v) body nondep)
      else
        some (body.lowerLooseBVars 1 1)
    | _ => none

open Lean Meta Elab Tactic in
local elab "without_unused_proof_lets" " => " tactics:tacticSeq : tactic => withMainContext do
  let goal ← getMainGoal
  let copy ← mkFreshExprSyntheticOpaqueMVar (← goal.getType)
  let goals ← Tactic.run copy.mvarId! (evalTactic tactics)
  unless goals.isEmpty do
    throwError "The proof has open goals."
  let proof ← instantiateMVars copy
  let result := removeUnusedProofLets proof
  goal.assign result

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

local instance originalAssociatedCharacterOver (Y : Grp (Over (Spec R))) : Y.X.left.Over (Spec R) :=
  ⟨Y.X.hom⟩
local instance originalAssociatedCharacterGrp (Y : Grp (Over (Spec R))) :
    GrpObj (Y.X.left.asOver (Spec R)) := Y.grp
local instance originalAssociatedCharacterTopology (Y : Grp (Over (Spec R))) :
    TopologicalSpace (S ⟶ Y.X) :=
  realPointsTopology Y.X.left
local instance originalAssociatedCharacterSmooth (Y : Grp (Over (Spec R))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec R) := h
local instance originalAssociatedCharacterChartedSpace (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (Model Y) (S ⟶ Y.X) := realPointsChartedSpace Y.X.left
local instance originalAssociatedCharacterLieGroup (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (S ⟶ Y.X) := realPoints_lieGroup Y.X.left
local instance originalAssociatedCharacterT2Space (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] : T2Space (S ⟶ Y.X) :=
  realPoints_t2Space Y.X.left
local instance originalAssociatedCharacterSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance originalAssociatedCharacterAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
variable (P : Subobject G)
local notation "T[" Q "]" => (Q : Grp (Over (Spec R)))
local notation "𝔤" => GroupLieAlgebra (Chart G) (S ⟶ G.X)
local instance originalAssociatedCharacterFiniteDimensional : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ (Model G))

variable (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T[P])
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
  (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
  (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E W : Type*} [Group E] [TopologicalSpace E] [T2Space E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [ChartedSpace W E] [LieGroup 𝓘(ℝ, W) ∞ E]
  (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
  (hC : IsLieGroupDoubleCover (IG := Chart G) (IE := 𝓘(ℝ, W)) C)

local notation "A" => borelThetaIntersection θ B
local notation "K" => cartanFixedSubgroup θ
local notation "Kt" => C.preimage K
local notation "M" => compactCartanIntersection θ B

include hT hA in
omit [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected (G.X.left ↘ Spec R)] in
private theorem commute_of_mem_splitCartan (x y : A) : Commute (x : S ⟶ G.X) y := by
  let J : (S ⟶ (T[P]).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
  have hrange : A = J.range := hA
  obtain ⟨u, hu⟩ := (show (x : S ⟶ G.X) ∈ J.range from hrange ▸ x.property)
  obtain ⟨v, hv⟩ := (show (y : S ⟶ G.X) ∈ J.range from hrange ▸ y.property)
  rw [← hu, ← hv]
  exact (show Commute u v from realPoints_mul_comm T[P] hT u v).map J

include hT hA in
@[instance_reducible]
private def originalAssociatedCartanCommGroup : CommGroup M :=
  { (inferInstance : Group M) with
    mul_comm := fun u v ↦ Subtype.ext
      (commute_of_mem_splitCartan G P hT θ B hA ⟨u, u.property.1⟩ ⟨v, v.property.1⟩).eq }

local instance associatedCharacterLatticeFree {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : Submodule ℤ V) [Module.Finite ℤ L] : Module.Free ℤ L := by
  let : IsAddTorsionFree V := IsAddTorsionFree.of_module_rat V
  exact Module.free_of_finite_type_torsion_free'

include hA in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The associated compact Cartan character comparison for a realized split
root datum and the original double cover. The two choices of root datum
specify which associated coroot endpoints generate the kernel.

Blueprint: unitary_shimura.associated_cartan_characters
-/
def OriginalAssociatedCartanCharacterComparison
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] (coroot : a.root → (𝔾ₘ R ⟶ T[P]))
    {X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
    {D' : RootDatum a.root X' Y'} {G' : Grp (Over (Spec R))} {P' : Subobject G'}
    (d' : SplitRealRootDatum D' G' P') (f' : T[P'] ⟶ T[P]) (doubled : a.root → Prop) : Prop :=
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : CommGroup M := originalAssociatedCartanCommGroup G P hT θ B hA
    let D := C.preimage M
    let p₀ := preimageCover C M
    let Z₀ := (Subgroup.center D).map p₀.proj
    let pZ := p₀.proj.subgroupMap (Subgroup.center D)
    let J := ((yonedaGrp.map P.arrow).app (op S)).hom
    let M' := d'.cocharacterSignHom.range
    let m (i : a.root) : M' :=
      ⟨d'.cocharacterSignHom (Multiplicative.ofAdd (D'.coroot i)), ⟨_, rfl⟩⟩
    let Ψ := (J.comp ((yonedaGrp.map f').app (op S)).hom).comp M'.subtype
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kt)
            (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
            (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B K M θ hs hsi a φ rot),
            let R₀ := {α : a.root // ¬ IsMetaplecticRankOneMap
              (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W)) sl2DoubleCover (F α)}
            ∃ (hz : ∀ α : R₀, prescribedRootElements hR α.1 ∈ Subgroup.center D)
               (p : M' →* Z₀),
              let n (α : R₀) : Subgroup.center D := ⟨prescribedRootElements hR α.1, hz α⟩
              let H := Subgroup.closure (Set.range (fun α ↦ pZ (n α)))
              let q := QuotientGroup.mk' H
              let P₀ : ObjectProperty (FDRep ℂ D) :=
                fun π ↦ p₀.IsGenuine π.ρ ∧ IsPseudosphericalMType hR π.ρ
              (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α)) ∧
              (∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
                @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 v)
                  (φ α (sl2TangentLieEquiv v))) ∧
              (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, W) ∞ (F α)) ∧
              (∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj) ∧
               (∀ i, C.proj (prescribedRootElements hR i : E) =
                 J (cocharacterRealMap (coroot i) (-1))) ∧
               (∀ i, doubled i ↔ IsMetaplecticRankOneMap
                 (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W)) sl2DoubleCover (F i)) ∧
              ((M).subtype.comp Z₀.subtype).comp p = Ψ ∧ Function.Surjective p ∧
              p.ker = Subgroup.closure (Set.range (fun i : {i // doubled i} ↦ m i.1)) ∧
               ((∀ i, doubled i) → p.ker = Subgroup.closure (Set.range m)) ∧
               ((∀ i, doubled i) →
                 ∀ (ϑ' : G' ⟶ G') (_ : ϑ' ≫ ϑ' = 𝟙 G') (θ' : MulAut (S ⟶ G'.X))
                   (_ : ∀ x, θ' x = x ≫ ϑ'.hom.hom)
                   (_ : @IsCompact (points ℝ G'.X.left ℂ) (complexPointsTopology G'.X.left)
                     {z | z ≫ ϑ'.hom.hom = points.map ℝ G'.X.left Complex.conjAe.toAlgHom z})
                   (B' : Subgroup (S ⟶ G'.X))
                   (_ : borelThetaIntersection θ' B' = subgroupSchemePoints G' P' S),
                   let : IsAffineHom G'.X.hom := d'.algebraic.2.1
                   let : IsAffine G'.X.left := isAffine_of_isAffineHom G'.X.hom
                   let : Smooth G'.X.hom := d'.algebraic.1
                   let : IsTopologicalGroup (S ⟶ G'.X) := topologicalGroup_of_lieGroup (Chart G') ∞
                   p.ker = (Subgroup.connectedComponentOfOne (S ⟶ G'.X)).comap
                     ((((yonedaGrp.map P'.arrow).app (op S)).hom).comp M'.subtype)) ∧
              (∀ i, ¬ doubled i → Ψ (m i) =
                 C.proj (prescribedRootElements hR i : E)) ∧
              (∀ δ : M' →* ℂˣ, (∃! ξ : Z₀ →* ℂˣ, ξ.comp p = δ) ↔
                ∀ i, doubled i → δ (m i) = 1) ∧
              ((∀ i, doubled i) → ∀ δ : M' →* ℂˣ,
                (∃! ξ : Z₀ →* ℂˣ, ξ.comp p = δ) ↔ ∀ i, (δ (m i) : ℂ) ≠ -1) ∧
              (∀ δ : M' →* ℂˣ,
                (∃ ξ : Z₀ →* ℂˣ, ξ.comp p = δ ∧ ∀ α, ξ (pZ (n α)) = 1) ↔
                  ∀ i, (δ (m i) : ℂ) ≠ -1) ∧
              (∀ δ : M' →* ℂˣ, (∃! ξ : (Z₀ ⧸ H) →* ℂˣ, ξ.comp (q.comp p) = δ) ↔
                ∀ i, (δ (m i) : ℂ) ≠ -1) ∧
              AssociatedCharacterTensorActionOnClasses p₀ n p P₀

include hA in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 40000 in
open scoped Classical IsMulCommutative MonoidAlgebra commutatorElement in
set_option Elab.async false in
private theorem original_associated_compact_characters_of_lattice
    (nA nK : ℕ)
    [CompactSpace K]
    [cA : ChartedSpace (Fin nA → ℝ) A] [cK : ChartedSpace (Fin nK → ℝ) Kt]
    [hLA : LieGroup 𝓘(ℝ, Fin nA → ℝ) ∞ A]
    [hLK : LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ Kt] [hcomp : CompactSpace Kt]
    (a : LieSubalgebra ℝ 𝔤) [ha : a.IsCartanSubalgebra]
    (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
    (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kt)
    (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
    (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := 𝓘(ℝ, Fin nK → ℝ))
      (IA := 𝓘(ℝ, Fin nA → ℝ)) C B K M θ hs hsi a φ rot)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 X)
        (φ α (sl2TangentLieEquiv X)))
    (hF : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, W) ∞ (F α))
    (hd : ∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj)
    {X Y : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (Q : RootPairing a.root ℚ X Y) [Q.IsRootSystem] [Q.IsCrystallographic]
    (long : a.root) (t : a.root → ℤ)
    (ht : ∀ i, (t i : ℚ) * relativeRootLength Q long i = 1)
    [IsCommMonObj (T[P]).X]
    (κ : Q.corootSpan ℤ →ₗ[ℤ] Additive (𝔾ₘ R ⟶ T[P]))
    (hgen : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤)
    (hproj : ∀ i, C.proj (prescribedRootElements hR i : E) =
      ((yonedaGrp.map P.arrow).app (op S)).hom
        (cocharacterRealMap (κ (Q.corootSpanMem ℤ i)).toMul (-1)))
    (hmeta : ∀ i, IsMetaplecticRankOneMap
      (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W)) sl2DoubleCover (F i) ↔ ¬ (2 : ℤ) ∣ t i)
    (hcomm :
      let isMeta α := IsMetaplecticRankOneMap
        (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W)) sl2DoubleCover (F α)
      ∀ i j, ⁅prescribedRootElements hR i, prescribedRootElements hR j⁆ =
        if isMeta i ∧ isMeta j then (preimageCover C M).z ^ Q.pairingIn ℤ i j else 1)
    (hz : ∀ α : {α : a.root // ¬ IsMetaplecticRankOneMap
        (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W)) sl2DoubleCover (F α)},
      prescribedRootElements hR α.1 ∈ Subgroup.center (C.preimage M))
    (hP₀ :
      let D := C.preimage M
      let p₀ := preimageCover C M
      let R₀ := {α : a.root // ¬ IsMetaplecticRankOneMap
        (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W)) sl2DoubleCover (F α)}
      let n (α : R₀) : Subgroup.center D := ⟨prescribedRootElements hR α.1, hz α⟩
      let S₀ := Set.ofPred (fun χ : Subgroup.center D →* ℂˣ ↦
        (χ ⟨p₀.z, z_mem_center p₀⟩ : ℂ) = -1 ∧ ∀ α, χ (n α) = 1)
      ∀ π : FDRep ℂ D, (p₀.IsGenuine π.ρ ∧ IsPseudosphericalMType hR π.ρ) ↔
        Representation.IsIrreducible π.ρ ∧ ∃ χ : S₀, HasCentralCharacter π.ρ χ.val)
    (hcard : 2 ^ Module.finrank ℤ (Q.corootSpan ℤ) ≤ Nat.card M)
    {X' Y' : Type} [AddCommGroup X'] [AddCommGroup Y']
      [Module.Free ℤ Y'] [Module.Finite ℤ Y']
      {D' : RootDatum a.root X' Y'} {G' : Grp (Over (Spec R))} {P' : Subobject G'}
      (d' : SplitRealRootDatum D' G' P')
      (ψ : Y' →ₗ[ℤ] Q.corootSpan ℤ) (hinj : Function.Injective ψ)
      (hψ : ∀ x, x ∈ ψ.range ↔ ∀ y, (2 : ℤ) ∣ integralNormalizedCorootForm Q long t ht x y)
      (doubled : a.root → Prop)
      (hlong : ∀ i, doubled i → ψ (D'.coroot i) = (2 : ℤ) • Q.corootSpanMem ℤ i)
      (hshort : ∀ i, ¬ doubled i → ψ (D'.coroot i) = Q.corootSpanMem ℤ i)
      (hparity : ∀ i, doubled i ↔ ¬ (2 : ℤ) ∣ t i) :
      ∃ f' : T[P'] ⟶ T[P],
        (∀ y, d'.cocharacter y ≫ f' = (κ (ψ y)).toMul) ∧
        OriginalAssociatedCartanCharacterComparison (W := W)
          G P hP hT θ B hA C a (fun i ↦ (κ (Q.corootSpanMem ℤ i)).toMul) d' f' doubled := by
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T[P]).X.hom := hT.smooth
  let : CommGroup M := originalAssociatedCartanCommGroup G P hT θ B hA
  let : Finite M := (compactCartanIntersection_finite_and_sq_eq_one G P hP.1 hT θ B hA).1
  let : Finite (C.preimage M) := finite_preimage_of_finite C M
  let : Fintype (C.preimage M) := Fintype.ofFinite _
  let J := ((yonedaGrp.map P.arrow).app (op S)).hom
  let D := C.preimage M
  let p₀ := preimageCover C M
  let Z₀ := (Subgroup.center D).map p₀.proj
  let isMeta α := IsMetaplecticRankOneMap
    (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W)) sl2DoubleCover (F α)
  let R₀ := {α : a.root // ¬ isMeta α}
  let n (α : R₀) : Subgroup.center D := ⟨prescribedRootElements hR α.1, hz α⟩
  let P₀ : ObjectProperty (FDRep ℂ D) :=
    fun π ↦ p₀.IsGenuine π.ρ ∧ IsPseudosphericalMType hR π.ρ
  have hfExists := d'.exists_torusHom_of_actualCocharacters T[P] (κ.comp ψ)
  let f' := hfExists.choose
  have hf' := hfExists.choose_spec
  refine ⟨f', hf', ?_⟩
  let M' := d'.cocharacterSignHom.range
  let s := d'.cocharacterSignHom.rangeRestrict
  let m (i : a.root) : M' := s (Multiplicative.ofAdd (D'.coroot i))
  let hM' := d'.mem_range_cocharacterSignHom_iff
  let Ψ := (J.comp ((yonedaGrp.map f').app (op S)).hom).comp M'.subtype
  have hqExists := actual_compact_image_of_root_endpoints Q long t ht κ
    d' f' ψ hf' hψ C M (prescribedRootElements hR) hgen hproj isMeta hmeta hcomm M' hM'
  let q := hqExists.choose
  have hqval := hqExists.choose_spec.1
  have hq := hqExists.choose_spec.2.1
  have himage := hqExists.choose_spec.2.2
  have hnat (y : Y') : Ψ (s (Multiplicative.ofAdd y)) =
      (q (Multiplicative.ofAdd (ψ y)) : S ⟶ G.X) := by
    as_zeta_aux_lemma =>
      have he : ((yonedaGrp.map f').app (op S)).hom
          (cocharacterRealMap (d'.cocharacter y) (-1)) =
          cocharacterRealMap (κ (ψ y)).toMul (-1) := by
        change (gmRealPoint (-1) ≫ (d'.cocharacter y).hom.hom) ≫ f'.hom.hom =
          gmRealPoint (-1) ≫ (κ (ψ y)).toMul.hom.hom
        exact (Category.assoc (gmRealPoint (-1)) (d'.cocharacter y).hom.hom f'.hom.hom).trans
          (congrArg (fun c : 𝔾ₘ R ⟶ T[P] ↦ gmRealPoint (-1) ≫ c.hom.hom) (hf' y))
      exact (congrArg J he).trans (hqval (Multiplicative.ofAdd (ψ y))).symm
  have hsq (x : M') : x ^ 2 = 1 := Subtype.ext ((hM' _).mp x.property)
  have hsq₀ (x : M) : x ^ 2 = 1 :=
    (compactCartanIntersection_finite_and_sq_eq_one G P hP.1 hT θ B hA).2 x
  have hM_inj : Function.Injective (M).subtype := Subtype.val_injective
  have hqker (y : Q.corootSpan ℤ) :
      (M).subtype (q (Multiplicative.ofAdd y)) = 1 ↔ ∃ z, (2 : ℤ) • z = y :=
    (hM_inj.eq_iff' (M).subtype.map_one).trans
      (signHom_eq_one_iff_of_card_ge q hq hsq₀ hcard y)
  have hker := compactCartan_ker_of_doubled_lattice_generators ψ hinj D'.coroot
    (Q.corootSpanMem ℤ) (closure_range_corootSpanMem_eq_top Q) doubled hlong hshort
    s d'.cocharacterSignHom.rangeRestrict_surjective hsq ((M).subtype.comp q) hqker Ψ hnat
  have hshort' (i : a.root) (h : ¬ doubled i) :
      Ψ (m i) = C.proj (prescribedRootElements hR i : E) := by
    as_zeta_aux_lemma =>
      calc
        Ψ (m i) = (q (Multiplicative.ofAdd (ψ (D'.coroot i))) : S ⟶ G.X) := hnat _
        _ = (q (Multiplicative.ofAdd (Q.corootSpanMem ℤ i)) : S ⟶ G.X) :=
          congrArg (fun y : Q.corootSpan ℤ ↦ (q (Multiplicative.ofAdd y) : S ⟶ G.X)) (hshort i h)
        _ = J (cocharacterRealMap (κ (Q.corootSpanMem ℤ i)).toMul (-1)) := hqval _
        _ = _ := (hproj i).symm
  have himage' : Ψ.range = ((M).subtype.comp Z₀.subtype).range := by
    as_zeta_aux_lemma =>
      have hleft : Ψ.range = M'.map (J.comp ((yonedaGrp.map f').app (op S)).hom) := by
        simpa only [Subgroup.range_subtype] using
          MonoidHom.range_comp (J.comp ((yonedaGrp.map f').app (op S)).hom) M'.subtype
      have hright : ((M).subtype.comp Z₀.subtype).range =
          (Subgroup.center D).map (C.proj.comp D.subtype) := by
        calc
          _ = Z₀.map (M).subtype := by
            simpa only [Subgroup.range_subtype] using
              MonoidHom.range_comp (M).subtype Z₀.subtype
          _ = _ := (Subgroup.center D).map_map (M).subtype p₀.proj
      exact hleft.trans (himage.trans hright.symm)
  have hshortImage : Set.range (fun i : {i // ¬ doubled i} ↦ Ψ (m i.1)) =
      Set.range (fun α : R₀ ↦ (M).subtype (p₀.proj (n α).val)) := by
    as_zeta_aux_lemma =>
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        have hi' : ¬ isMeta i.1 := fun h ↦ i.2 ((hparity i.1).mpr ((hmeta i.1).mp h))
        exact ⟨⟨i.1, hi'⟩, (hshort' i.1 i.2).symm⟩
      · rintro ⟨α, rfl⟩
        have ha' : ¬ doubled α.1 := fun h ↦ α.2 ((hmeta α.1).mpr ((hparity α.1).mp h))
        exact ⟨⟨α.1, ha'⟩, hshort' α.1 ha'⟩
  have hpExists :=
    associated_compactCartan_character_comparison p₀ m n (M).subtype hM_inj
      Ψ himage' doubled hker hshortImage (fun i ↦ hsq (m i)) P₀ hP₀
  let p := hpExists.choose
  have hpf := hpExists.choose_spec.1
  have hps := hpExists.choose_spec.2.1
  have hpk := hpExists.choose_spec.2.2.1
  have htrans := hpExists.choose_spec.2.2.2.1
  have htriv := hpExists.choose_spec.2.2.2.2.1
  have hquot := hpExists.choose_spec.2.2.2.2.2.1
  have hact := hpExists.choose_spec.2.2.2.2.2.2
  have hall (h : ∀ i, doubled i) : p.ker = Subgroup.closure (Set.range m) := by
    as_zeta_aux_lemma =>
      have he : Set.range (fun i : {i // doubled i} ↦ m i.1) = Set.range m :=
        Set.ext fun _ ↦ ⟨fun ⟨i, hi'⟩ ↦ ⟨i.1, hi'⟩, fun ⟨i, hi'⟩ ↦ ⟨⟨i, h i⟩, hi'⟩⟩
      exact hpk.trans (congrArg Subgroup.closure he)
  have hcomponent (h : ∀ i, doubled i)
      (ϑ' : G' ⟶ G') (hϑ' : ϑ' ≫ ϑ' = 𝟙 G') (θ' : MulAut (S ⟶ G'.X))
      (hθ' : ∀ x, θ' x = x ≫ ϑ'.hom.hom)
      (hc' : @IsCompact (points ℝ G'.X.left ℂ) (complexPointsTopology G'.X.left)
        {z | z ≫ ϑ'.hom.hom = points.map ℝ G'.X.left Complex.conjAe.toAlgHom z})
      (B' : Subgroup (S ⟶ G'.X))
      (hA' : borelThetaIntersection θ' B' = subgroupSchemePoints G' P' S) :
      let : IsAffineHom G'.X.hom := d'.algebraic.2.1
      let : IsAffine G'.X.left := isAffine_of_isAffineHom G'.X.hom
      let : Smooth G'.X.hom := d'.algebraic.1
      let : IsTopologicalGroup (S ⟶ G'.X) := topologicalGroup_of_lieGroup (Chart G') ∞
      p.ker = (Subgroup.connectedComponentOfOne (S ⟶ G'.X)).comap
        ((((yonedaGrp.map P'.arrow).app (op S)).hom).comp M'.subtype) := by
    as_zeta_aux_lemma =>
      let : IsAffineHom G'.X.hom := d'.algebraic.2.1
      let : IsAffine G'.X.left := isAffine_of_isAffineHom G'.X.hom
      let : Smooth G'.X.hom := d'.algebraic.1
      let : GeometricallyConnected G'.X.hom := d'.algebraic.2.2.2
      exact (hall h).trans
        (d'.compactCartan_connectedComponent_eq_coroot_signs ϑ' hϑ' θ' hθ' hc' B' hA' M' hM').symm
  as_zeta_aux_lemma =>
    exact ⟨nA, nK, cA, cK, hLA, hLK, hcomp, hs, hsi, φ, rot, f, F, hR, hz, p,
      hf, hdf, hF, hd, hproj, fun i ↦ (hparity i).trans (hmeta i).symm,
      hpf, hps, hpk, hall, hcomponent, hshort', htrans,
      fun h ↦ associated_compactCartan_transpose_retained_iff p hps m (hall h) (fun i ↦ hsq (m i)),
      htriv, hquot, hact⟩


set_option backward.isDefEq.respectTransparency false in
private theorem retained_lattice_scaling_injective_and_coroot
    {I X Y : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (Q : RootPairing I ℚ X Y) [Fintype I] [Q.IsRootSystem] [Q.IsCrystallographic] :
    let ψ := associatedLatticeMap Q (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap (Q.corootSpan ℤ)
    Function.Injective ψ ∧
      ∀ i, ψ ((associatedRootDatum Q).coroot i) = (2 : ℤ) • Q.corootSpanMem ℤ i := by
  dsimp only
  constructor
  · exact fun _ _ h ↦ Subtype.ext ((associatedScaling : Y ≃ₗ[ℚ] Y).injective
      (congrArg Subtype.val h))
  · intro i
    apply Subtype.ext
    change (2 : ℚ) • Q.coroot i = (2 : ℤ) • Q.coroot i
    exact Int.cast_smul_eq_zsmul ℚ 2 (Q.coroot i)

set_option backward.isDefEq.respectTransparency false in
private theorem dual_lattice_scaling_injective_and_coroot
    {I X Y : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (Q : RootPairing I ℚ X Y) [Fintype I] [Q.IsRootSystem] [Q.IsNotG2]
    (long : I)
    (hmax : ∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long)) :
    let ψ := associatedLatticeMap Q.flip (associatedDualScaling Q long).toLinearMap (Q.corootSpan ℤ)
    Function.Injective ψ ∧
      (∀ i, relativeRootLength Q long i = 1 →
        ψ ((associatedDualRootDatum Q long hmax).coroot i) = (2 : ℤ) • Q.corootSpanMem ℤ i) ∧
      ∀ i, relativeRootLength Q long i ≠ 1 →
        ψ ((associatedDualRootDatum Q long hmax).coroot i) = Q.corootSpanMem ℤ i := by
  dsimp only
  refine ⟨fun _ _ h ↦ Subtype.ext ((associatedDualScaling Q long).injective
    (congrArg Subtype.val h)), ?_, ?_⟩
  · intro i hi
    apply Subtype.ext
    change associatedDualScaling Q long (Q.root i) = (2 : ℤ) • Q.coroot i
    rw [associatedDualScaling_root, hi, mul_one]
    exact Int.cast_smul_eq_zsmul ℚ 2 (Q.coroot i)
  · intro i hi
    apply Subtype.ext
    change associatedDualScaling Q long (Q.root i) = Q.coroot i
    have hl := (relativeRootLength_eq_one_or_half Q long hmax i).resolve_left hi
    rw [associatedDualScaling_root, hl, show (2 * (1 / 2) : ℚ) = 1 by norm_num, one_smul]

include hA in
set_option backward.isDefEq.respectTransparency false in
/-- The two associated root-datum comparisons for the chosen original Cartan.

Blueprint: unitary_shimura.associated_cartan_characters
-/
def OriginalAssociatedCartanCharacterCases
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra]
    {X Y : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (Q : RootPairing a.root ℚ X Y) [Q.IsRootSystem] [Q.IsCrystallographic]
    (long : a.root)
    (hmax : ∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long))
    [IsCommMonObj (T[P]).X]
    (κ : Q.corootSpan ℤ →ₗ[ℤ] Additive (𝔾ₘ R ⟶ T[P])) : Prop :=
    ((∀ i, relativeRootLength Q long i = 1) ∨ Q.IsG2 →
      ∀ {G' : Grp (Over (Spec R))} {P' : Subobject G'}
        (d' : SplitRealRootDatum (associatedRootDatum Q) G' P'),
        ∃ f' : T[P'] ⟶ T[P],
          (∀ y, d'.cocharacter y ≫ f' = (κ (associatedLatticeMap Q
            associatedScaling.toLinearMap (Q.corootSpan ℤ) y)).toMul) ∧
          OriginalAssociatedCartanCharacterComparison (W := W)
             G P hP hT θ B hA C a (fun i ↦ (κ (Q.corootSpanMem ℤ i)).toMul)
             d' f' (fun _ ↦ True)) ∧
    (∀ hn : Q.IsNotG2,
      let := hn
      ∀ {G' : Grp (Over (Spec R))} {P' : Subobject G'}
        (d' : SplitRealRootDatum (associatedDualRootDatum Q long hmax) G' P'),
        ∃ f' : T[P'] ⟶ T[P],
          (∀ y, d'.cocharacter y ≫ f' = (κ (associatedLatticeMap Q.flip
            (associatedDualScaling Q long).toLinearMap (Q.corootSpan ℤ) y)).toMul) ∧
          OriginalAssociatedCartanCharacterComparison (W := W)
             G P hP hT θ B hA C a (fun i ↦ (κ (Q.corootSpanMem ℤ i)).toMul)
             d' f' (fun i ↦ relativeRootLength Q long i = 1))

include hA in
set_option Elab.async false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
private theorem original_associated_character_branches_of_lattice
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra]
    {X Y : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (Q : RootPairing a.root ℚ X Y) [Q.IsRootSystem] [Q.IsCrystallographic]
    [Q.IsReduced] [Q.IsIrreducible]
    (long : a.root)
    (hmax : ∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long))
    (t : a.root → ℤ) (ht : ∀ i, (t i : ℚ) * relativeRootLength Q long i = 1)
    [IsCommMonObj (T[P]).X]
    (κ : Q.corootSpan ℤ →ₗ[ℤ] Additive (𝔾ₘ R ⟶ T[P]))
    (assemble :
      ∀ {X' Y' : Type} [AddCommGroup X'] [AddCommGroup Y']
      [Module.Free ℤ Y'] [Module.Finite ℤ Y']
      {D' : RootDatum a.root X' Y'} {G' : Grp (Over (Spec R))} {P' : Subobject G'}
      (d' : SplitRealRootDatum D' G' P')
      (ψ : Y' →ₗ[ℤ] Q.corootSpan ℤ) (hinj : Function.Injective ψ)
      (hψ : ∀ x, x ∈ ψ.range ↔ ∀ y, (2 : ℤ) ∣ integralNormalizedCorootForm Q long t ht x y)
      (doubled : a.root → Prop)
      (hlong : ∀ i, doubled i → ψ (D'.coroot i) = (2 : ℤ) • Q.corootSpanMem ℤ i)
      (hshort : ∀ i, ¬ doubled i → ψ (D'.coroot i) = Q.corootSpanMem ℤ i)
      (hparity : ∀ i, doubled i ↔ ¬ (2 : ℤ) ∣ t i),
      ∃ f' : T[P'] ⟶ T[P],
        (∀ y, d'.cocharacter y ≫ f' = (κ (ψ y)).toMul) ∧
        OriginalAssociatedCartanCharacterComparison (W := W)
          G P hP hT θ B hA C a (fun i ↦ (κ (Q.corootSpanMem ℤ i)).toMul) d' f' doubled) :
    OriginalAssociatedCartanCharacterCases (W := W) G P hP hT θ B hA C a Q long hmax κ := by
  unfold OriginalAssociatedCartanCharacterCases
  constructor
  · intro hret G' P' d'
    let ψ := associatedLatticeMap Q associatedScaling.toLinearMap (Q.corootSpan ℤ)
    have hs := retained_lattice_scaling_injective_and_coroot Q
    exact assemble d' ψ hs.1 (mem_range_associatedLatticeMap_of_retained_iff Q long hmax t ht hret)
      (fun _ ↦ True) (fun i _ ↦ hs.2 i) (fun _ h ↦ (h trivial).elim)
      (fun i ↦ ⟨fun _ ↦ odd_reciprocals_of_retained Q long hmax t ht hret i, fun _ ↦ trivial⟩)
  · intro hn
    dsimp only
    let := hn
    intro G' P' d'
    let ψ := associatedLatticeMap Q.flip (associatedDualScaling Q long).toLinearMap (Q.corootSpan ℤ)
    have hs := dual_lattice_scaling_injective_and_coroot Q long hmax
    have hn' := (Q.not_isG2_iff_isNotG2).mpr hn
    have hp (i : a.root) : relativeRootLength Q long i = 1 ↔ ¬ (2 : ℤ) ∣ t i := by
      have he := isG2_or_maximal_iff_odd_reciprocal Q long i hmax (t i) (ht i)
      have hm := relativeRootLength_eq_one_iff_maximal Q long i hmax
      exact ⟨fun hi' ↦ he.mp (Or.inr (hm.mp hi')),
        fun hi' ↦ hm.mpr ((he.mpr hi').resolve_left hn')⟩
    have hψ := mem_range_associatedDualLatticeMap_iff Q long _
      (cast_integralNormalizedCorootForm Q long t ht)
    exact assemble d' ψ hs.1 hψ (fun i ↦ relativeRootLength Q long i = 1)
      hs.2.1 hs.2.2 hp


include ϑ hϑ hθ hA hc hC in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 40000 in
open scoped Classical IsMulCommutative MonoidAlgebra commutatorElement in
set_option Elab.async false in
set_option linter.all false in
private theorem original_associated_cartan_cases_of_fixed_lift
    (hG : IsGeometricallyAlmostSimple ℝ ℂ G)
    (nA nK : ℕ)
    [cA : ChartedSpace (Fin nA → ℝ) A] [cK : ChartedSpace (Fin nK → ℝ) Kt]
    [hLA : LieGroup 𝓘(ℝ, Fin nA → ℝ) ∞ A]
    [hLK : LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ Kt] [hcomp : CompactSpace Kt]
    (a : LieSubalgebra ℝ 𝔤) [ha : a.IsCartanSubalgebra] [hrad : HasCentralRadical ℝ 𝔤]
    (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
    (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kt)
    (χ : a.root → CharacterGroup R T[P]) (c : a.root → CocharacterGroup R T[P])
    (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
    (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := 𝓘(ℝ, Fin nK → ℝ))
      (IA := 𝓘(ℝ, Fin nA → ℝ)) C B K M θ hs hsi a φ rot)
    (hχ : let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
      ∀ α, χ α ≠ (0 : T[P] ⟶ 𝔾ₘ R) ∧
        IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left (χ α) (φ α sl2E))
    (hdc : ∀ α, @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c α ≫ P.arrow))
      (1 : ℝˣ) (1 : ℝ)) (φ α sl2H))
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 X)
        (φ α (sl2TangentLieEquiv X)))
    (hF : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, W) ∞ (F α))
    (hd : ∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj)
    (hi : ContMDiff 𝓘(ℝ, Fin nK → ℝ) (Chart G) ∞ (C.proj.comp (Kt).subtype))
    (hneg : ∀ x : a, mulAutDifferential θ hs hsi (x : 𝔤) = -(x : 𝔤))
    (hrest :
      let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
      let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
      let : Smooth (T[P]).X.hom := hT.smooth
      let metaplectic α := IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W))
        sl2DoubleCover (F α)
      let := hR.2.2.2.2.1
      let := (letI := hrad; isSimple_realLie_of_geometricallyAlmostSimple G hG)
      let Q := IsKilling.rootSystem a
      let form := Q.posRootForm ℤ
      (Q.IsNotG2 → ∀ α, metaplectic α ↔ ∀ β, form.rootLength β ≤ form.rootLength α) ∧
      (Q.IsG2 → ∀ α, metaplectic α) ∧
      ∃ eA : GroupLieAlgebra (Chart T[P]) (S ⟶ (T[P]).X) ≃ₗ[ℝ] a,
        (∀ v, (eA v : 𝔤) = LieGroups.homLieDifferential
          (I := Chart T[P]) (J := Chart G)
          (show (S ⟶ (T[P]).X) →* (S ⟶ G.X) from ((yonedaGrp.map P.arrow).app (op S)).hom) v) ∧
        (∀ α v, characterTangentFunctional T[P] (χ α) v = α.1 (eA v)) ∧
        (∀ α, eA (mfderiv 𝓘(ℝ, ℝ) (Chart T[P]) (cocharacterRealMap (c α))
          (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.1) ∧
        Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤)
    [IsCommMonObj (T[P]).X]
    (long : a.root)
    (hmax :
      let : IsTriangularizable ℝ a 𝔤 := hR.2.2.2.2.1
      let := isSimple_realLie_of_geometricallyAlmostSimple G hG
      let Q := (IsKilling.rootSystem a).restrictScalarsRat
      ∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long))
    (κ :
      let : IsTriangularizable ℝ a 𝔤 := hR.2.2.2.2.1
      let := isSimple_realLie_of_geometricallyAlmostSimple G hG
      ((IsKilling.rootSystem a).restrictScalarsRat).corootSpan ℤ →ₗ[ℤ] Additive (𝔾ₘ R ⟶ T[P]))
    (hκc :
      let : IsTriangularizable ℝ a 𝔤 := hR.2.2.2.2.1
      let := isSimple_realLie_of_geometricallyAlmostSimple G hG
      let Q := (IsKilling.rootSystem a).restrictScalarsRat
      ∀ i, κ (Q.corootSpanMem ℤ i) = Additive.ofMul (c i)) :
    let : IsTriangularizable ℝ a 𝔤 := hR.2.2.2.2.1
    let := isSimple_realLie_of_geometricallyAlmostSimple G hG
    let Q := (IsKilling.rootSystem a).restrictScalarsRat
    OriginalAssociatedCartanCharacterCases (W := W) G P hP hT θ B hA C a Q long hmax κ := by
  without_unused_proof_lets =>
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
    let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
    let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
    let : IsTopologicalGroup (S ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
    let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, W) ∞
    let : CommGroup (CocharacterGroup R T[P]) := inferInstanceAs (CommGroup (𝔾ₘ R ⟶ T[P]))
    let htri := hR.2.2.2.2.1
    let := htri
    let := isSimple_realLie_of_geometricallyAlmostSimple G hG
    let Qr := IsKilling.rootSystem a
    let Q := Qr.restrictScalarsRat
    let : Nonempty a.root := by
      let : Nontrivial (Module.Dual ℝ a) := RootPairing.IsIrreducible.nontrivial Qr
      by_contra hn
      let : IsEmpty a.root := not_nonempty_iff.mp hn
      have h := RootPairing.IsRootSystem.span_root_eq_top (P := Qr)
      rw [Set.range_eq_empty Qr.root, Submodule.span_empty] at h
      exact bot_ne_top h
    let hred : Q.IsReduced := inferInstance
    let hirr : Q.IsIrreducible := rationalRootPairing_isIrreducible Qr
    let := hred
    let := hirr
    obtain ⟨t, ht⟩ := exists_integral_relativeRootLength_reciprocal Q long hmax
    obtain ⟨hnotG2, hG2, eA, heA, hχd, hcd, hgen⟩ := hrest
    have hAcomm := commute_of_mem_splitCartan G P hT θ B hA
    let : CommGroup M := originalAssociatedCartanCommGroup G P hT θ B hA
    let : CompactSpace K :=
      cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
    let : Finite M := (compactCartanIntersection_finite_and_sq_eq_one G P hP.1 hT θ B hA).1
    let : Finite (C.preimage M) := finite_preimage_of_finite C M
    let : Fintype (C.preimage M) := Fintype.ofFinite _
    let J := ((yonedaGrp.map P.arrow).app (op S)).hom
    let D := C.preimage M
    let p₀ := preimageCover C M
    let Z₀ := (Subgroup.center D).map p₀.proj
    let isMeta α := IsMetaplecticRankOneMap
      (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W)) sl2DoubleCover (F α)
    have hproj (i : a.root) : C.proj (prescribedRootElements hR i : E) =
        J (cocharacterRealMap (κ (Q.corootSpanMem ℤ i)).toMul (-1)) := by
      as_zeta_aux_lemma =>
        have he : (κ (Q.corootSpanMem ℤ i)).toMul = c i := congrArg Additive.toMul (hκc i)
        have h₀ := proj_prescribedRootElements_eq_cocharacter_neg_one G T[P] P.arrow hR
          i (c i) (hdc i) (f i) (hf i) (hdf i)
        exact h₀.trans (congrArg (fun u : CocharacterGroup R T[P] ↦
          J (cocharacterRealMap u (-1))) he.symm)
    have hmeta (i : a.root) : isMeta i ↔ ¬ (2 : ℤ) ∣ t i := by
      as_zeta_aux_lemma =>
        apply metaplectic_iff_odd_reciprocal_of_root_criterion Q Qr (Equiv.refl _)
          (fun i j ↦ (rationalRootPairing_pairingIn Qr i j).symm) long i hmax (t i) (ht i)
        by_cases h : Qr.IsG2
        · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ hG2 h i⟩
        · have hn := Qr.not_isG2_iff_isNotG2.mp h
          exact ⟨fun hm ↦ Or.inr ((hnotG2 hn i).mp hm),
            fun hm ↦ (hnotG2 hn i).mpr (hm.resolve_left h)⟩
    have hcomm (i j : a.root) : ⁅prescribedRootElements hR i, prescribedRootElements hR j⁆ =
        if isMeta i ∧ isMeta j then p₀.z ^ Q.pairingIn ℤ i j else 1 := by
      as_zeta_aux_lemma =>
        have hp : Q.pairingIn ℤ i j = Qr.pairingIn ℤ i j := rationalRootPairing_pairingIn Qr i j
        have hcij := commutatorElement_original_endpoints_of_tangent_comparisons G T[P] P.arrow hT
          hR hC.isTopologicalDoubleCover hi hneg hAcomm eA χ c (fun α ↦ (hχ α).2) hχd hcd
          hdc f hf hdf F hd hF i j
        exact hcij.trans (congrArg (fun k : ℤ ↦
          if isMeta i ∧ isMeta j then p₀.z ^ k else 1) hp.symm)
    let R₀ := {α : a.root // ¬ isMeta α}
    have hz (α : R₀) : prescribedRootElements hR α.1 ∈ Subgroup.center D :=
      (prescribedRootElements_sq_eq_one_and_mem_center_of_not_metaplectic
        hR hC.isTopologicalDoubleCover hi f hf hdf F hd hF hneg hAcomm α.1 α.2).2
    let n (α : R₀) : Subgroup.center D := ⟨prescribedRootElements hR α.1, hz α⟩
    let P₀ : ObjectProperty (FDRep ℂ D) :=
      fun π ↦ p₀.IsGenuine π.ρ ∧ IsPseudosphericalMType hR π.ρ
    let S₀ := Set.ofPred (fun χ : Subgroup.center D →* ℂˣ ↦
      (χ ⟨p₀.z, z_mem_center p₀⟩ : ℂ) = -1 ∧ ∀ α, χ (n α) = 1)
    have hP₀ (π : FDRep ℂ D) :
        P₀ π ↔ Representation.IsIrreducible π.ρ ∧ ∃ χ : S₀, HasCentralCharacter π.ρ χ.val := by
      as_zeta_aux_lemma =>
        constructor
        · rintro ⟨hgen', hps⟩
          let : Representation.IsIrreducible π.ρ := hps.1
          have he := (isPseudosphericalMType_iff_nonmetaplectic_eq_one
            hR hC.isTopologicalDoubleCover hi f hf hdf F hd hF π.ρ hgen').mp hps
          exact ⟨he.1, (exists_central_character_iff p₀ n π).mpr
            ⟨hgen', fun α ↦ he.2 α.1 α.2⟩⟩
        · rintro ⟨hirr', hχ'⟩
          let : Representation.IsIrreducible π.ρ := hirr'
          obtain ⟨hgen', htriv⟩ := (exists_central_character_iff p₀ n π).mp hχ'
          refine ⟨hgen', (isPseudosphericalMType_iff_nonmetaplectic_eq_one
            hR hC.isTopologicalDoubleCover hi f hf hdf F hd hF π.ρ hgen').mpr ?_⟩
          exact ⟨hirr', fun α hα ↦ htriv ⟨α, hα⟩⟩
    have hcard : 2 ^ Module.finrank ℤ (Q.corootSpan ℤ) ≤ Nat.card M := by
      as_zeta_aux_lemma =>
        let : CommGroup (S ⟶ (T[P]).X) := {
          (inferInstance : Group (S ⟶ (T[P]).X)) with
          mul_comm := realPoints_mul_comm T[P] hT }
        let N := (powMonoidHom (α := S ⟶ (T[P]).X) 2).ker
        have hN (x : S ⟶ (T[P]).X) : x ∈ N ↔ x ^ 2 = 1 := Iff.rfl
        have hMN := originalCompactCartan_eq_map_squareOne_of_involution G P hP.1 hT
          ϑ hϑ θ hθ B hA N hN
        have hcardN : Nat.card (N.map J) = Nat.card N := by
          have hJ : Function.Injective J := subgroupSchemePoints_injective G P S
          let e : N ≃ N.map J := Equiv.ofBijective (fun x : N ↦ J.subgroupMap N x)
            ⟨fun _ _ he ↦ Subtype.ext (hJ (congrArg (fun z : N.map J ↦ z.val) he)),
              J.subgroupMap_surjective N⟩
          exact Nat.card_congr e.symm
        have he := exists_rational_corootSpan_equiv Qr
        let e := he.choose
        have hr : Module.finrank ℤ (Q.corootSpan ℤ) = realPointsDimension (T[P]).X.left := by
          calc
            Module.finrank ℤ (Q.corootSpan ℤ) = Module.finrank ℤ (Qr.corootSpan ℤ) := e.finrank_eq
            _ = Module.finrank ℝ a := Qr.finrank_corootSpanIn_int
            _ = Module.finrank ℝ (Model T[P]) := eA.finrank_eq.symm
            _ = realPointsDimension (T[P]).X.left := Module.finrank_fin_fun ℝ
        calc
          2 ^ Module.finrank ℤ (Q.corootSpan ℤ) =
              2 ^ realPointsDimension (T[P]).X.left := congrArg (fun r : ℕ ↦ 2 ^ r) hr
          _ ≤ Nat.card N := pow_realPointsDimension_le_natCard_of_square_one T[P] hT N hN
          _ = Nat.card (N.map J) := hcardN.symm
          _ = Nat.card M := congrArg (fun H : Subgroup (S ⟶ G.X) ↦ Nat.card H) hMN.symm
    have assemble {X' Y' : Type} [AddCommGroup X'] [AddCommGroup Y']
        [Module.Free ℤ Y'] [Module.Finite ℤ Y']
        {D' : RootDatum a.root X' Y'} {G' : Grp (Over (Spec R))} {P' : Subobject G'}
        (d' : SplitRealRootDatum D' G' P')
        (ψ : Y' →ₗ[ℤ] Q.corootSpan ℤ) (hinj : Function.Injective ψ)
        (hψ : ∀ x, x ∈ ψ.range ↔ ∀ y, (2 : ℤ) ∣ integralNormalizedCorootForm Q long t ht x y)
        (doubled : a.root → Prop)
        (hlong : ∀ i, doubled i → ψ (D'.coroot i) = (2 : ℤ) • Q.corootSpanMem ℤ i)
        (hshort : ∀ i, ¬ doubled i → ψ (D'.coroot i) = Q.corootSpanMem ℤ i)
        (hparity : ∀ i, doubled i ↔ ¬ (2 : ℤ) ∣ t i) :
        ∃ f' : T[P'] ⟶ T[P],
          (∀ y, d'.cocharacter y ≫ f' = (κ (ψ y)).toMul) ∧
          OriginalAssociatedCartanCharacterComparison (W := W)
            G P hP hT θ B hA C a (fun i ↦ (κ (Q.corootSpanMem ℤ i)).toMul) d' f' doubled := by
      as_zeta_aux_lemma =>
        exact original_associated_compact_characters_of_lattice G P hP hT θ B hA C
          nA nK a hs hsi φ rot f F hR hf hdf hF hd Q long t ht κ hgen hproj hmeta hcomm
          hz hP₀ hcard d' ψ hinj hψ doubled hlong hshort hparity
    have hbranches : OriginalAssociatedCartanCharacterCases (W := W)
        G P hP hT θ B hA C a Q long hmax κ := by
      as_zeta_aux_lemma =>
        exact original_associated_character_branches_of_lattice G P hP hT θ B hA C
          a Q long hmax t ht κ assemble
    exact hbranches


include ϑ hϑ hθ hA hc hC in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 40000 in
open scoped Classical IsMulCommutative MonoidAlgebra commutatorElement in
set_option Elab.async false in
set_option linter.all false in
private theorem original_associated_cartan_characters_of_root_family
    (hG : IsGeometricallyAlmostSimple ℝ ℂ G)
    (nA nK : ℕ)
    [cA : ChartedSpace (Fin nA → ℝ) A] [cK : ChartedSpace (Fin nK → ℝ) Kt]
    [hLA : LieGroup 𝓘(ℝ, Fin nA → ℝ) ∞ A]
    [hLK : LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ Kt] [hcomp : CompactSpace Kt]
    (a : LieSubalgebra ℝ 𝔤) [ha : a.IsCartanSubalgebra] [hrad : HasCentralRadical ℝ 𝔤]
    (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
    (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kt)
    (χ : a.root → CharacterGroup R T[P]) (c : a.root → CocharacterGroup R T[P])
    (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
    (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := 𝓘(ℝ, Fin nK → ℝ))
      (IA := 𝓘(ℝ, Fin nA → ℝ)) C B K M θ hs hsi a φ rot)
    (hχ : let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
      ∀ α, χ α ≠ (0 : T[P] ⟶ 𝔾ₘ R) ∧
        IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left (χ α) (φ α sl2E))
    (hdc : ∀ α, @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c α ≫ P.arrow))
      (1 : ℝˣ) (1 : ℝ)) (φ α sl2H))
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 X)
        (φ α (sl2TangentLieEquiv X)))
    (hF : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, W) ∞ (F α))
    (hd : ∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj)
    (hi : ContMDiff 𝓘(ℝ, Fin nK → ℝ) (Chart G) ∞ (C.proj.comp (Kt).subtype))
    (hneg : ∀ x : a, mulAutDifferential θ hs hsi (x : 𝔤) = -(x : 𝔤))
    (hrest :
      let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
      let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
      let : Smooth (T[P]).X.hom := hT.smooth
      let metaplectic α := IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W))
        sl2DoubleCover (F α)
      let := hR.2.2.2.2.1
      let := (letI := hrad; isSimple_realLie_of_geometricallyAlmostSimple G hG)
      let Q := IsKilling.rootSystem a
      let form := Q.posRootForm ℤ
      (Q.IsNotG2 → ∀ α, metaplectic α ↔ ∀ β, form.rootLength β ≤ form.rootLength α) ∧
      (Q.IsG2 → ∀ α, metaplectic α) ∧
      ∃ eA : GroupLieAlgebra (Chart T[P]) (S ⟶ (T[P]).X) ≃ₗ[ℝ] a,
        (∀ v, (eA v : 𝔤) = LieGroups.homLieDifferential
          (I := Chart T[P]) (J := Chart G)
          (show (S ⟶ (T[P]).X) →* (S ⟶ G.X) from ((yonedaGrp.map P.arrow).app (op S)).hom) v) ∧
        (∀ α v, characterTangentFunctional T[P] (χ α) v = α.1 (eA v)) ∧
        (∀ α, eA (mfderiv 𝓘(ℝ, ℝ) (Chart T[P]) (cocharacterRealMap (c α))
          (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.1) ∧
        Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤) :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
    let : IsCommMonObj (T[P]).X := hT.isCommMonObj
    let : CommGroup (CocharacterGroup R T[P]) := inferInstanceAs (CommGroup (𝔾ₘ R ⟶ T[P]))
    let : IsTriangularizable ℝ a 𝔤 := hR.2.2.2.2.1
    let := isSimple_realLie_of_geometricallyAlmostSimple G hG
    let Q := (IsKilling.rootSystem a).restrictScalarsRat
    ∃ (long : a.root)
      (hmax : ∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long))
      (hred : Q.IsReduced) (hirr : Q.IsIrreducible),
      let := hred
      let := hirr
      ∃ κ : Q.corootSpan ℤ →ₗ[ℤ] Additive (CocharacterGroup R T[P]),
        (∀ x, LieGroups.homLieDifferential (I := Chart T[P]) (J := Chart G)
          (show (S ⟶ (T[P]).X) →* (S ⟶ G.X) from ((yonedaGrp.map P.arrow).app (op S)).hom)
          (cocharacterIntegralDifferential T[P] (κ x)) = (x.val.val : 𝔤)) ∧
        OriginalAssociatedCartanCharacterCases (W := W) G P hP hT θ B hA C a Q long hmax κ := by
  without_unused_proof_lets =>
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
    let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
    let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
    let : IsTopologicalGroup (S ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
    let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, W) ∞
    let : IsCommMonObj (T[P]).X := hT.isCommMonObj
    let : CommGroup (CocharacterGroup R T[P]) := inferInstanceAs (CommGroup (𝔾ₘ R ⟶ T[P]))
    let htri := hR.2.2.2.2.1
    let := htri
    let := isSimple_realLie_of_geometricallyAlmostSimple G hG
    let Qr := IsKilling.rootSystem a
    let Q := Qr.restrictScalarsRat
    let : Nonempty a.root := by
      let : Nontrivial (Module.Dual ℝ a) := RootPairing.IsIrreducible.nontrivial Qr
      by_contra hn
      let : IsEmpty a.root := not_nonempty_iff.mp hn
      have h := RootPairing.IsRootSystem.span_root_eq_top (P := Qr)
      rw [Set.range_eq_empty Qr.root, Submodule.span_empty] at h
      exact bot_ne_top h
    let hred : Q.IsReduced := inferInstance
    let hirr : Q.IsIrreducible := rationalRootPairing_isIrreducible Qr
    let := hred
    let := hirr
    have hlong : ∃ l : a.root, ∀ i : a.root,
        Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root l) (Q.root l) :=
      Finite.exists_max (α := a.root) (β := ℚ) (fun i ↦ Q.RootForm (Q.root i) (Q.root i))
    let long := hlong.choose
    have hmax : ∀ i : a.root, Q.RootForm (Q.root i) (Q.root i) ≤
        Q.RootForm (Q.root long) (Q.root long) := hlong.choose_spec
    have hnotG2 := hrest.1
    have hG2 := hrest.2.1
    let eA := hrest.2.2.choose
    have heA := hrest.2.2.choose_spec.1
    have hχd := hrest.2.2.choose_spec.2.1
    have hcd := hrest.2.2.choose_spec.2.2.1
    have hgen := hrest.2.2.choose_spec.2.2.2
    have hAcomm := commute_of_mem_splitCartan G P hT θ B hA
    let δ := (eA.toLinearMap.restrictScalars ℤ).comp (cocharacterIntegralDifferential T[P])
    have hδ : Function.Injective δ :=
      eA.injective.comp (cocharacterIntegralDifferential_injective T[P])
    have hδc (i : a.root) : δ (Additive.ofMul (c i)) = Qr.coroot i := hcd i
    have hLift := exists_actual_rational_coroot_lift Qr δ hδ
      (fun i ↦ Additive.ofMul (c i)) hδc
    let κ := hLift.choose
    have hκδ := hLift.choose_spec.2.1
    have hκc := hLift.choose_spec.2.2
    have hbranches := original_associated_cartan_cases_of_fixed_lift G P hP hT ϑ hϑ θ hθ B hA hc C hC
      hG nA nK a hs hsi φ rot χ c f F hR hχ hdc hf hdf hF hd hi hneg hrest long hmax κ hκc
    have hκorig (x : Q.corootSpan ℤ) :
        LieGroups.homLieDifferential (I := Chart T[P]) (J := Chart G)
          (show (S ⟶ (T[P]).X) →* (S ⟶ G.X) from ((yonedaGrp.map P.arrow).app (op S)).hom)
          (cocharacterIntegralDifferential T[P] (κ x)) = (x.val.val : 𝔤) := by
      as_zeta_aux_lemma =>
        exact (heA _).symm.trans (congrArg (fun y : a ↦ (y : 𝔤)) (hκδ x))
    as_zeta_aux_lemma =>
      exact ⟨long, hmax, hred, hirr, κ, hκorig, hbranches⟩


include ϑ hϑ hθ hA hc hC in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 40000 in
open scoped Classical IsMulCommutative MonoidAlgebra commutatorElement in
set_option Elab.async false in
set_option linter.all false in
/-- The original connected double cover determines the associated compact
Cartan character comparison in both root-datum realizations. The rational
root system is the rational restriction of the root system of the original
split Cartan. The cocharacters of its integral coroot lattice are obtained
from the original algebraic coroots by their differentials.

Blueprint: unitary_shimura.associated_cartan_characters
-/
theorem exists_original_geometric_associated_cartan_characters
    [ConnectedSpace E] (hG : IsGeometricallyAlmostSimple ℝ ℂ G) :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
    let : IsCommMonObj (T[P]).X := hT.isCommMonObj
    let : CommGroup (CocharacterGroup R T[P]) := inferInstanceAs (CommGroup (𝔾ₘ R ⟶ T[P]))
    ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
      (htri : IsTriangularizable ℝ a 𝔤) (hkill : IsKilling ℝ 𝔤),
      let := ha
      let := htri
      let := hkill
      let Q := (IsKilling.rootSystem a).restrictScalarsRat
      ∃ (long : a.root)
        (hmax : ∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long))
        (hred : Q.IsReduced) (hirr : Q.IsIrreducible),
        let := hred
        let := hirr
        ∃ κ : Q.corootSpan ℤ →ₗ[ℤ] Additive (CocharacterGroup R T[P]),
          (∀ x, LieGroups.homLieDifferential (I := Chart T[P]) (J := Chart G)
            (show (S ⟶ (T[P]).X) →* (S ⟶ G.X) from ((yonedaGrp.map P.arrow).app (op S)).hom)
            (cocharacterIntegralDifferential T[P] (κ x)) = (x.val.val : 𝔤)) ∧
          OriginalAssociatedCartanCharacterCases (W := W) G P hP hT θ B hA C a Q long hmax κ := by
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T[P]).X.hom := hT.smooth
  let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
  let : IsTopologicalGroup (S ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, W) ∞
  let : IsCommMonObj (T[P]).X := hT.isCommMonObj
  let : CommGroup (CocharacterGroup R T[P]) := inferInstanceAs (CommGroup (𝔾ₘ R ⟶ T[P]))
  have hgeometry := exists_original_metaplectic_root_criterion (E := E) (W := W)
    G P hP hT ϑ hϑ θ hθ B hA hc C hC hG
  dsimp only at hgeometry
  obtain ⟨nA, nK, cA, cK, hcharts⟩ := hgeometry
  let := cA
  let := cK
  obtain ⟨hLA, hLK, hcomp, hcartan⟩ := hcharts
  let := hLA
  let := hLK
  let := hcomp
  obtain ⟨a, ha, hs, hsi, hrad, hroots⟩ := hcartan
  let := ha
  let := hrad
  obtain ⟨φ, rot, χ, c, f, F, hR, hχ, _, _, hdc, hf, hdf, hF, hd, hi, hneg, hrest⟩ := hroots
  let htri := hR.2.2.2.2.1
  let := htri
  let := isSimple_realLie_of_geometricallyAlmostSimple G hG
  refine ⟨a, ha, htri, inferInstance, ?_⟩
  exact original_associated_cartan_characters_of_root_family G P hP hT ϑ hϑ θ hθ B hA hc
    C hC hG nA nK a hs hsi φ rot χ c f F hR hχ hdc hf hdf hF hd hi hneg hrest

end Langlands.RealCoveringGroups
