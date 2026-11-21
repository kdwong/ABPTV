import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinCliffordClosure
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinPathConnected
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixKilling
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointGraph
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicIsogenyCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinFamilyDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanCenterBound

/-! # The named split Spin exclusion in corrected Lemma 5.1(1) -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.ReductiveGroups
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "RP" G:arg => (specOver ℝ ℝ ⟶ (Grp.X G))
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

local instance spinComparisonOver (G : Grp (Over (Spec RR))) : G.X.left.Over (Spec RR) :=
  ⟨G.X.hom⟩

local instance spinComparisonGrp (G : Grp (Over (Spec RR))) :
    GrpObj (G.X.left.asOver (Spec RR)) := G.grp

local instance spinComparisonTopology (G : Grp (Over (Spec RR))) :
    TopologicalSpace (RP G) := realPointsTopology G.X.left

local instance spinComparisonSmooth (G : Grp (Over (Spec RR))) [h : Smooth G.X.hom] :
    Smooth (G.X.left ↘ Spec RR) := h

local instance spinComparisonConnected (G : Grp (Over (Spec RR)))
    [h : GeometricallyConnected G.X.hom] :
    GeometricallyConnected (G.X.left ↘ Spec RR) := h

local instance spinComparisonAlgebraic (G : Grp (Over (Spec RR)))
    [IsAffine G.X.left] [Smooth G.X.hom] : IsAlgebraicGroup G.X.left (Spec RR) := by
  let : IsAffineHom (G.X.left ↘ Spec RR) := isAffineHom_of_isAffine _
  infer_instance

local instance spinComparisonCharts (G : Grp (Over (Spec RR))) [IsAffine G.X.left]
    [Smooth G.X.hom] : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (RP G) :=
  realPointsChartedSpace G.X.left

local instance spinComparisonLieGroup (G : Grp (Over (Spec RR))) [IsAffine G.X.left]
    [Smooth G.X.hom] : LieGroup (Chart G) ∞ (RP G) :=
  realPoints_lieGroup G.X.left

local instance spinComparisonRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance spinComparisonFinite (G : Grp (Over (Spec RR))) [IsAffine G.X.left]
    [Smooth G.X.hom] : FiniteDimensional ℝ (Tangent G) :=
  inferInstanceAs (FiniteDimensional ℝ (Fin (realPointsDimension G.X.left) → ℝ))


local notation "Q" r:arg => QuadraticMap.weightedSumSquares ℝ
  (Sum.elim (fun _ : Fin (r + 1) ↦ (1 : ℝ)) (fun _ : Fin r ↦ (-1 : ℝ)))

local instance spinComparisonCliffordTopology {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : QuadraticForm ℝ V) : TopologicalSpace (CliffordAlgebra q) :=
  moduleTopology ℝ (CliffordAlgebra q)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The original real point group of type B is the signed diagonal Clifford
Spin group if its complex center has order at most two.

Blueprint: unitary_shimura.original_spin_exclusion
-/
theorem nonempty_spinMulHomeomorph_of_hasCartanType_of_card_complexCenter_le
    (G : Grp (Over (Spec RR))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] [LieAlgebra.IsSimple ℝ (Tangent G)]
    (hG : IsAlgebraicallySimplyConnected ℝ G.X.left)
    {a : LieSubalgebra ℝ (Tangent G)} [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)] {r : ℕ} (hr : 2 ≤ r)
    (base : (LieAlgebra.IsKilling.rootSystem a).Base)
    (hbase : TauCeti.HasCartanType (LieAlgebra.IsKilling.rootSystem a) base (.B r))
    [Finite (Subgroup.center (specOver ℝ ℂ ⟶ G.X))]
    (hc : Nat.card (Subgroup.center (specOver ℝ ℂ ⟶ G.X)) ≤ 2) :
    Nonempty (RP G ≃ₜ* spinGroup (Q r)) := by
  classical
  let q := Q r
  let A := CliffordAlgebra q
  let : FiniteDimensional ℝ A := finiteDimensional_cliffordAlgebra q
  let : IsModuleTopology ℝ A := ⟨rfl⟩
  let n := Module.finrank ℝ A
  let b : Module.Basis (Fin n) ℝ A := Module.finBasis ℝ A
  let H := spinCliffordClosure q b
  let : IsAffine H.X.left := inferInstanceAs (IsAffine (spinCliffordClosure q b).X.left)
  let : Smooth H.X.hom := smooth_spinCliffordClosure q b
  let : PathConnectedSpace (spinGroup q) :=
    pathConnectedSpace_split_spinGroup (I := Fin (r + 1)) (J := Fin r)
      (by simp; omega) (by simp; omega)
  let : GeometricallyConnected H.X.hom := geometricallyConnected_spinCliffordClosure q b
  let : T2Space (RP H) := realPoints_t2Space H.X.left
  have hq : q.Nondegenerate := by
    let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticForm.radical_weightedSumSquares]
    apply bot_unique
    intro v hv
    rw [Submodule.mem_bot]
    ext i
    exact Pi.mem_spanSubset_iff.mp hv i (by cases i <;> simp)
  obtain ⟨u⟩ := nonempty_spinCliffordClosure_realPointMulHomeomorph q b hq
  obtain ⟨dG, _⟩ := exists_lieEquiv_typeB_map_cartan_of_hasCartanType (by omega) base hbase
  obtain ⟨dH⟩ := nonempty_typeBLieEquiv_of_continuous_spin_iso (Chart H) r (by omega) u
  have hz : LieAlgebra.center ℝ (Tangent H) = ⊥ := by
    apply bot_unique
    intro x hx
    have hd : dH x ∈ LieAlgebra.center ℝ (LieAlgebra.Orthogonal.typeB (Fin r) ℝ) := by
      apply (mem_maxTrivSubmodule ℝ _ _ _).mpr
      intro y
      obtain ⟨z, rfl⟩ := dH.surjective y
      have hzx : ⁅z, x⁆ = 0 := (mem_maxTrivSubmodule ℝ _ _ x).mp hx z
      exact (dH.map_lie z x).symm.trans ((congrArg dH hzx).trans dH.map_zero)
    rw [center_typeB_eq_bot] at hd
    have hzero : dH x = 0 := by simpa using hd
    simpa using dH.injective (hzero.trans dH.map_zero.symm)
  obtain ⟨f, hf⟩ := exists_etale_centralIsogeny_of_tangentLieEquiv G H hG
    (dG.trans dH.symm) hz
  let : Etale f.hom.hom.left := hf.1
  let : Surjective f.hom.hom.left := hf.2.2.2.1
  have hIso : IsIso f.hom.hom.left := by
    apply isIso_of_etale_of_card_complexCenter_le_of_finite G H f
    intro hfinite
    let := hfinite
    let i : Fin n := ⟨0, Module.finrank_pos⟩
    let v : Fin (r + 1) ⊕ Fin r → ℝ := Pi.single (.inl 0) 1
    have hv : q v = 1 := by
      change (Q r) v = 1
      rw [signatureQuadric_apply]
      simp [v, Pi.single_apply]
    let := nontrivial_spinCliffordClosure_complexCenter q b i v hv
    let : Fintype (Subgroup.center (specOver ℝ ℂ ⟶ H.X)) := Fintype.ofFinite _
    have hn : 1 < Nat.card (Subgroup.center (specOver ℝ ℂ ⟶ H.X)) := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    exact hc.trans (by omega)
  let := hIso
  exact ⟨(realPointMulHomeomorphOfSchemeIso f).trans u⟩

attribute [local instance] originalRealLieSimplicityAlgClosure

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- A common original Cartan type B gives the named split Spin group
under the hypotheses of Section 5.

Blueprint: unitary_shimura.original_spin_exclusion
-/
theorem nonempty_original_spinMulHomeomorph_of_antiFixed_cartan_type
    (G : Grp (Over (Spec RR))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected (G.X.left ↘ Spec RR)]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (RP G)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] [ConnectedSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (RP G) E)
    (hp : IsCoveringMap (C.proj : E → (RP G)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    {r : ℕ} (hr : 2 ≤ r)
    (hType : ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)] [LieAlgebra.IsSimple ℝ (Tangent G)]
      (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
      (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
      (_ : ∀ x : a, mulAutDifferential θ hs hsi (x : Tangent G) = -(x : Tangent G)),
      ∃ b : (IsKilling.rootSystem a).Base,
        TauCeti.HasCartanType (IsKilling.rootSystem a) b (.B r)) :
    Nonempty ((RP G) ≃ₜ* spinGroup (Q r)) := by
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec RR)›
  have hdet : (TauCeti.DynkinType.B r).cartanMatrix.det = 2 := by
    rw [TauCeti.DynkinType.cartanMatrix_B, CartanMatrix.B_det (by omega : 0 < r)]
  obtain ⟨a, ha, htri, hsl, b, hb, hfin, hcard⟩ :=
    exists_original_antiFixed_cartan_and_card_complexCenter_le_two
      G ϑ hϑ θ hθ hc C hp hG B₀ hB (.B r) hdet hType
  let := ha
  let := htri
  let := hsl
  let := hfin
  exact nonempty_spinMulHomeomorph_of_hasCartanType_of_card_complexCenter_le
    G hG.isAlgebraicallySimplyConnected hr b hb hcard

end Langlands.RealCoveringGroups
