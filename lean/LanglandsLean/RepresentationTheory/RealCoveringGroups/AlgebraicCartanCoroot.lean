import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanLieComparison

/-!
# The coroot comparison for an original algebraic root

Comparison A1.1 identifies the algebraic root with its Lie root. The algebraic
reflection and coroot comparison then apply in the original real-point atlas.

The home entry is `unitary_shimura.algebraic_coroot_differential`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Topology Opposite Module
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori LieAlgebra
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj ContDiff Manifold MonoidalCategory

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "E" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, E Y)

local instance cartanCorootOver (Y : Grp (Over (Spec R))) : Y.X.left.Over (Spec R) := ⟨Y.X.hom⟩
local instance cartanCorootGroup (Y : Grp (Over (Spec R))) : GrpObj (Y.X.left.asOver (Spec R)) := Y.grp
local instance cartanCorootTopology (Y : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ Y.X) :=
  originalCorootPointTopology Y.X.left
local instance cartanCorootStructureSmooth (Y : Grp (Over (Spec R))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec R) := h
local instance cartanCorootCharts (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (E Y) (S ⟶ Y.X) := originalCorootPointCharts Y.X.left
local instance cartanCorootLieGroup (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (S ⟶ Y.X) := originalCorootPointLieGroup Y.X.left
local instance cartanCorootT2Space (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] :
    T2Space (S ⟶ Y.X) := realPoints_t2Space Y.X.left
local instance cartanCorootMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance cartanCorootComplexClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

section OriginalRoot

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
variable (P : Subobject G)

local notation "T" => Subobject.underlying.obj P
local notation "𝔤" => GroupLieAlgebra (Chart G) (S ⟶ Grp.X G)
local notation "𝔞₀" => GroupLieAlgebra (Chart T) (S ⟶ Grp.X T)
local notation "D" => derivedSeries ℝ 𝔤 1

local instance cartanCorootFiniteDimensional : FiniteDimensional ℝ 𝔤 := by
  change FiniteDimensional ℝ (E G)
  infer_instance

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a root of the original algebraic adjoint action, the original
algebraic coroot has the canonical derived Lie coroot as its differential.

Blueprint: unitary_shimura.algebraic_coroot_differential
-/
theorem existsUnique_algebraicCoroot_and_mfderiv_eq_of_geometricMaximality
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (α : CharacterGroup R T)
    (hα : let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
      let : IsAffine (T).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
      let : Smooth (T).X.hom := hT.smooth
      let : Scheme.Hom.IsOver P.arrow.hom.hom.left (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
      α ≠ (0 : T ⟶ 𝔾ₘ R) ∧
        ∃ X : 𝔤, X ≠ 0 ∧
          IsAlgebraicAdjointWeight G.X.left (T).X.left P.arrow.hom.hom.left α X) :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T).X.hom := hT.smooth
    let j : (S ⟶ (T).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
    ∃ (a : LieSubalgebra ℝ 𝔤) (hCartan : a.IsCartanSubalgebra)
      (htri : LieModule.IsTriangularizable ℝ a 𝔤) (hrad : HasCentralRadical ℝ 𝔤)
      (e : 𝔞₀ ≃ₗ[ℝ] a),
      let := hCartan
      let := htri
      let := hrad
      let : IsKilling ℝ D := isKilling_derivedSeries
      let b := a.comap (LieIdeal.incl D)
      let : b.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
      (∀ v, (e v : 𝔤) = mfderiv (Chart T) (Chart G) j (1 : S ⟶ (T).X) v) ∧
      ∃ β : LieModule.Weight ℝ b D, β.IsNonZero ∧ (∀ x : b, @Eq ℝ (β x)
          (mfderiv (Chart T) 𝓘(ℝ, ℝ) (characterRealUnit α) (1 : S ⟶ (T).X)
            (e.symm ⟨x.1.1, x.2⟩))) ∧
        (∃! c, IsAlgebraicCoroot P.arrow α c) ∧
        ∀ c, IsAlgebraicCoroot P.arrow α c →
          @Eq (E G) (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c ≫ P.arrow))
            (1 : ℝˣ) (1 : ℝ)) ((IsKilling.coroot β : D) : 𝔤) := by
  let smoothG : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let affineT : IsAffine (T).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T).X.hom := hT.smooth
  let smoothT : Smooth ((T).X.left ↘ Spec R) := hT.smooth
  let algebraicG : IsAlgebraicGroup G.X.left (Spec R) := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  obtain ⟨n, c, hLie, hj, _, _, eG, eA, dθ, _, heA, hdθ, hinv, hpos, hrad, hneg,
    hCartan, htri, hroots, _, _⟩ :=
    exists_splitCartan_lie_comparison (W := E G) G P hP hT ϑ hϑ θ hθ B hA hc
  let := c
  let := hLie
  let := hrad
  let := hCartan
  let := htri
  let a := (LieGroups.homLieHom (borelThetaIntersection θ B).subtype hj).range
  let e : 𝔞₀ ≃ₗ[ℝ] a := eA.toLinearEquiv
  let ψ (x : a) : ℝ := mvfderiv (Chart T) (fun t ↦ (characterRealUnit α t : ℝ))
    (1 : S ⟶ (T).X) (e.symm x)
  have hψ : ψ ≠ 0 ∧ LieAlgebra.rootSpace a ψ ≠ ⊥ := hroots.mapsTo hα
  let weight : LieModule.Weight ℝ a 𝔤 := ⟨ψ, hψ.2⟩
  have hweight : weight.IsNonZero := by
    change ψ ≠ 0
    exact hψ.1
  let αLie : a.root := ⟨weight, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hweight⟩⟩
  have hαLie (v : 𝔞₀) : @Eq ℝ (αLie.1 (e v))
      (mfderiv (Chart T) 𝓘(ℝ, ℝ) (characterRealUnit α) (1 : S ⟶ (T).X) v) := by
    change @Eq ℝ (mvfderiv (Chart T) (fun t ↦ (characterRealUnit α t : ℝ))
      (1 : S ⟶ (T).X) (e.symm (e v))) _
    rw [e.symm_apply_apply]
    exact characterRealValue_mvfderiv_eq_mfderiv T α v
  let f := ϑ.hom.hom.left
  let : f.IsOver (Spec R) := ⟨Over.w ϑ.hom.hom⟩
  let : IsMonHom (f.asOver (Spec R)) := inferInstanceAs (IsMonHom ϑ.hom.hom)
  have hθs : ContMDiff (Chart G) (Chart G) ∞ θ := by
    rw [show (θ : (S ⟶ G.X) → (S ⟶ G.X)) = realPointsMap f from funext hθ]
    exact contMDiff_realPointsMap G.X.left f
  have hθinv : Function.Involutive θ := by
    intro x
    rw [hθ, hθ, Category.assoc, ← Grp.comp_hom_hom, hϑ, Grp.id_hom_hom, Category.comp_id]
  have hθsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm := by
    rw [show (θ.symm : (S ⟶ G.X) → (S ⟶ G.X)) = θ from funext (fun x ↦
      θ.injective ((θ.apply_symm_apply x).trans (hθinv x).symm))]
    exact hθs
  have hθder : mulAutDifferential θ hθs hθsi = dθ :=
    LieEquiv.ext fun x ↦ (hdθ x).symm
  let : IsKilling ℝ D := isKilling_derivedSeries
  have hcart : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hθs hθsi)) := by
    rw [hθder]
    exact ⟨hinv, hpos⟩
  have hneg' (x : a) : mulAutDifferential θ hθs hθsi (x : 𝔤) = -(x : 𝔤) := by
    rw [hθder]
    exact hneg x
  let compareScheme := @existsUnique_algebraicCoroot_and_mfderiv_eq_with_nonzero_weight (T).X.left G.X.left
    (cartanCorootOver T) (cartanCorootOver G) (cartanCorootGroup T)
    algebraicG affineT smoothT smoothG
  let compareReductive := @compareScheme hrad
  let compare := @compareReductive a hCartan htri
  let compareTorus := @compare hT P.arrow hP.1 e heA
  let compareCartan := compareTorus θ hθs hθsi hcart hneg'
  obtain ⟨β, hβnonzero, hβ, _, hcoroot, hdiff⟩ := compareCartan α αLie hαLie
  refine ⟨a, hCartan, htri, hrad, e, ?_⟩
  constructor
  · exact heA
  let b := a.comap (LieIdeal.incl D)
  let : b.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
  set_option backward.isDefEq.respectTransparency true in
    let βWeight : LieModule.Weight ℝ b D := β
  refine Exists.intro βWeight ?_
  constructor
  · exact hβnonzero
  constructor
  · intro x
    exact (hβ x).trans (by
      rw [← hαLie, e.apply_symm_apply])
  constructor
  · exact hcoroot
  intro c hc
  set_option backward.isDefEq.respectTransparency true in
    have hvalue := hdiff c hc
  -- Leave the conversion between the two presentations of the real-point chart
  -- to the kernel, since elaborator unification unfolds the manifold derivative.
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.withContext do
      let some h := (← Lean.getLCtx).findFromUserName? `hvalue
        | throwError "Missing the specialized coroot differential"
      goal.assign h.toExpr
    Lean.Elab.Tactic.setGoals []

end OriginalRoot

end Langlands.RealCoveringGroups
