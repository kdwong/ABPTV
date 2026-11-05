import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLocalChart
import LanglandsLean.AlgebraicGeometry.RealPointsClosedImmersion
import LanglandsLean.AlgebraicGroups.LinearAlgebraicGroups.InvariantDerivations
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# The regular-function atlas on the original real points

The atlas consists of the left translates of a regular-function chart at the identity.
The algebraic group operations and algebraic homomorphisms are smooth in this atlas.

## Knowledge base

The home entries are `unitary_shimura.real_points_smooth_closed_embedding` and
`unitary_shimura.real_points_lie_structure`.
-/

noncomputable section

open Set Filter
open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry
open scoped Topology ContDiff CategoryTheory.MonObj TensorProduct Manifold

namespace Langlands.RealCoveringGroups

section RealPointOperations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

set_option backward.isDefEq.respectTransparency false in
private theorem analyticAt_spec_evaluation_mul (A : Type) [CommRing A] [HopfAlgebra ℝ A]
    {u v : E → points ℝ (Spec (.of A)) ℝ}
    (hu : ∀ a, AnalyticAt ℝ (fun y ↦ realPointsEvaluation _ (u y) a) x)
    (hv : ∀ a, AnalyticAt ℝ (fun y ↦ realPointsEvaluation _ (v y) a) x)
    (a : Γ(Spec (.of A), ⊤)) :
    AnalyticAt ℝ (fun y ↦ realPointsEvaluation _ (u y * v y) a) x := by
  let χ := (Spec.mapMulEquiv (R := ℝ) (S := A) (T := ℝ)).symm
  let ev (y : E) := Algebra.TensorProduct.lift (χ (u y)).ofConv (χ (v y)).ofConv
    (fun _ _ ↦ Commute.all ..)
  have han (t : A ⊗[ℝ] A) : AnalyticAt ℝ (fun y ↦ ev y t) x := by
    induction t using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using (analyticAt_const (v := (0 : ℝ)) (x := x))
    | tmul b c =>
        refine ((hu ((Scheme.ΓSpecIso (.of A)).inv b)).mul
          (hv ((Scheme.ΓSpecIso (.of A)).inv c))).congr (Eventually.of_forall fun y ↦ ?_)
        simp only [ev, Algebra.TensorProduct.lift_tmul, Pi.mul_apply]
        rw [← spec_coordinate_eq_evaluation, ← spec_coordinate_eq_evaluation]
    | add b c hb hc =>
        exact (hb.add hc).congr (Eventually.of_forall fun y ↦ by simp only [Pi.add_apply, map_add])
  refine (han (Coalgebra.comul ((Scheme.ΓSpecIso (.of A)).hom a))).congr
    (Eventually.of_forall fun y ↦ ?_)
  have h := spec_coordinate_eq_evaluation A (u y * v y) ((Scheme.ΓSpecIso (.of A)).hom a)
  simp only [Iso.hom_inv_id_apply] at h
  change ev y _ = realPointsEvaluation _ (u y * v y) a
  rw [← h]
  change _ = χ (u y * v y) _
  rw [map_mul]
  exact (AlgHom.convMul_apply _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem analyticAt_realPoint_evaluation_mul {G : Scheme} [G.Over (Spec (.of ℝ))]
    [GrpObj (Scheme.asOver G (Spec (.of ℝ)))] [IsAffine G]
    {u v : E → points ℝ G ℝ}
    (hu : ∀ a, AnalyticAt ℝ (fun y ↦ realPointsEvaluation G (u y) a) x)
    (hv : ∀ a, AnalyticAt ℝ (fun y ↦ realPointsEvaluation G (v y) a) x)
    (a : Γ(G, ⊤)) : AnalyticAt ℝ (fun y ↦ realPointsEvaluation G (u y * v y) a) x := by
  obtain ⟨A, ⟨e⟩⟩ :=
    (AlgebraicGeometry.essImage_hopfSpec
      (R := CommRingCat.of ℝ) (G := Grp.mk (Scheme.asOver G (Spec (.of ℝ))))).mpr
      (by change IsAffine G; infer_instance)
  have e' : Grp.mk ((Spec (.of A.unop)).asOver (Spec (.of ℝ))) ≅
      Grp.mk (Scheme.asOver G (Spec (.of ℝ))) := e
  let f := e'.hom.hom.hom
  let g := e'.inv.hom.hom
  have hgf : g ≫ f = 𝟙 (Scheme.asOver G (Spec (.of ℝ))) :=
    congrArg (fun h ↦ h.hom.hom) e'.inv_hom_id
  have hu' (b) : AnalyticAt ℝ (fun y ↦ realPointsEvaluation _ (u y ≫ g) b) x := by
    simpa only [realPointsEvaluation_postcomp] using hu (g.left.appTop b)
  have hv' (b) : AnalyticAt ℝ (fun y ↦ realPointsEvaluation _ (v y ≫ g) b) x := by
    simpa only [realPointsEvaluation_postcomp] using hv (g.left.appTop b)
  have h := analyticAt_spec_evaluation_mul A.unop hu' hv' (f.left.appTop a)
  simpa only [← realPointsEvaluation_postcomp f, MonObj.mul_comp, Category.assoc, hgf,
    Category.comp_id] using h

end RealPointOperations

private theorem realManifold_of_analytic_transitions {M V : Type*}
    [TopologicalSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [ChartedSpace V M]
    (charts : M → OpenPartialHomeomorph M V)
    (hcharts : atlas V M ⊆ Set.range charts)
    (h : ∀ i j x, x ∈ (charts i).target → (charts i).symm x ∈ (charts j).source →
      AnalyticAt ℝ (fun z ↦ charts j ((charts i).symm z)) x) :
    IsManifold 𝓘(ℝ, V) ∞ M := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, V) ∞ M fun c d hc hd ↦ ?_
  obtain ⟨i, rfl⟩ := hcharts hc
  obtain ⟨j, rfl⟩ := hcharts hd
  intro x hx
  change ContDiffWithinAt ℝ ∞ (fun z ↦ charts j ((charts i).symm z)) _ x
  exact (h i j x hx.1.1 hx.1.2).contDiffAt.contDiffWithinAt

section RealPointAtlas

variable (G : Scheme) [G.Over (Spec (.of ℝ))]
  [GrpObj (Scheme.asOver G (Spec (.of ℝ)))] [IsAffine G]

local instance atlasRealPointsTopology : TopologicalSpace (points ℝ G ℝ) := realPointsTopology G
local instance atlasCoordinateAlgebra : Algebra ℝ Γ(G, ⊤) :=
  AlgHomPointsPresheaf.gammaAlgebra (.of ℝ) (Scheme.asOver G (Spec (.of ℝ)))
local instance atlasRealPointsTopologicalGroup : IsTopologicalGroup (points ℝ G ℝ) :=
  realPoints_isTopologicalGroup (G := G)

omit [IsAffine G] in
private theorem continuousAt_of_analytic_evaluation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E → points ℝ G ℝ} {x : E}
    (hu : ∀ a, AnalyticAt ℝ (fun y ↦ realPointsEvaluation G (u y) a) x) : ContinuousAt u x := by
  change Filter.Tendsto u (𝓝 x)
    (@nhds _ (TopologicalSpace.induced (realPointsEvaluation G) _) (u x))
  rw [nhds_induced, Filter.tendsto_comap_iff]
  exact continuousAt_pi.mpr fun a ↦ (hu a).continuousAt

variable {n : ℕ}
variable (e : OpenPartialHomeomorph (points ℝ G ℝ) (Fin n → ℝ))

omit [IsAffine G] in
private theorem analyticAt_realPointChart_map {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E → points ℝ G ℝ} {x : E}
    (b : Γ(G, ⊤)) (hb : ∀ q ∈ e.source, realPointsEvaluation G q b ≠ 0)
    (hfrac : ∀ i, ∃ (a : Γ(G, ⊤)) (m : ℕ), EqOn (fun q ↦ e q i)
      (fun q ↦ realPointsEvaluation G q a / realPointsEvaluation G q b ^ m) e.source)
    (hx : u x ∈ e.source)
    (hu : ∀ a, AnalyticAt ℝ (fun y ↦ realPointsEvaluation G (u y) a) x) :
    AnalyticAt ℝ (fun y ↦ e (u y)) x := by
  apply AnalyticAt.pi
  intro i
  obtain ⟨a, m, hi⟩ := hfrac i
  refine ((hu a).div ((hu b).pow m) (pow_ne_zero _ (hb (u x) hx))).congr ?_
  filter_upwards [(continuousAt_of_analytic_evaluation G hu) (e.open_source.mem_nhds hx)] with y hy
  exact (hi hy).symm

/-- A left translate of the chosen real-point chart.

Deliberately unmarked: this auxiliary chart is used in the tangent comparison. -/
def translatedRealPointChart (g : points ℝ G ℝ) :
    OpenPartialHomeomorph (points ℝ G ℝ) (Fin n → ℝ) :=
  (Homeomorph.mulLeft g⁻¹).transOpenPartialHomeomorph e

theorem translatedRealPointChart_apply (g p : points ℝ G ℝ) :
    translatedRealPointChart G e g p = e (g⁻¹ * p) := rfl

theorem translatedRealPointChart_symm_apply (g : points ℝ G ℝ) (x : Fin n → ℝ) :
    (translatedRealPointChart G e g).symm x = g * e.symm x := by
  change (Homeomorph.mulLeft g⁻¹).symm (e.symm x) = _
  rw [Homeomorph.mulLeft_symm, inv_inv]
  rfl

private theorem translatedRealPointChart_target (g : points ℝ G ℝ) :
    (translatedRealPointChart G e g).target = e.target := by
  simp [translatedRealPointChart, Homeomorph.transOpenPartialHomeomorph_eq_trans]

private theorem mem_translatedRealPointChart_source (he : (1 : points ℝ G ℝ) ∈ e.source)
    (g : points ℝ G ℝ) : g ∈ (translatedRealPointChart G e g).source := by
  change g⁻¹ * g ∈ e.source
  simpa only [inv_mul_cancel] using he

private theorem analyticAt_translatedChart_symm_evaluation
    (han : ∀ a : Γ(G, ⊤),
      AnalyticOnNhd ℝ (fun x ↦ realPointsEvaluation G (e.symm x) a) e.target)
    (g : points ℝ G ℝ) {x : Fin n → ℝ} (hx : x ∈ (translatedRealPointChart G e g).target)
    (a : Γ(G, ⊤)) :
    AnalyticAt ℝ (fun y ↦ realPointsEvaluation G ((translatedRealPointChart G e g).symm y) a) x := by
  simp only [translatedRealPointChart_symm_apply]
  exact analyticAt_realPoint_evaluation_mul (u := fun _ ↦ g) (v := e.symm)
    (fun _ ↦ analyticAt_const) (fun b ↦ han b x (translatedRealPointChart_target G e g ▸ hx)) a

private theorem analyticAt_translatedChart_map {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E → points ℝ G ℝ} {x : E}
    (b : Γ(G, ⊤)) (hb : ∀ q ∈ e.source, realPointsEvaluation G q b ≠ 0)
    (hfrac : ∀ i, ∃ (a : Γ(G, ⊤)) (m : ℕ), EqOn (fun q ↦ e q i)
      (fun q ↦ realPointsEvaluation G q a / realPointsEvaluation G q b ^ m) e.source)
    (g : points ℝ G ℝ) (hx : u x ∈ (translatedRealPointChart G e g).source)
    (hu : ∀ a, AnalyticAt ℝ (fun y ↦ realPointsEvaluation G (u y) a) x) :
    AnalyticAt ℝ (fun y ↦ translatedRealPointChart G e g (u y)) x := by
  simp only [translatedRealPointChart_apply]
  apply analyticAt_realPointChart_map G e (u := fun y ↦ g⁻¹ * u y) b hb hfrac hx
  exact analyticAt_realPoint_evaluation_mul (u := fun _ ↦ g⁻¹) (v := u)
    (fun _ ↦ analyticAt_const) hu

@[instance_reducible]
private def translatedRealPointAtlas (he : (1 : points ℝ G ℝ) ∈ e.source) :
    ChartedSpace (Fin n → ℝ) (points ℝ G ℝ) where
  atlas := Set.range (translatedRealPointChart G e)
  chartAt := translatedRealPointChart G e
  mem_chart_source := mem_translatedRealPointChart_source G e he
  chart_mem_atlas g := ⟨g, rfl⟩

private theorem isManifold_translatedRealPointAtlas
    (he : (1 : points ℝ G ℝ) ∈ e.source)
    (b : Γ(G, ⊤)) (hb : ∀ q ∈ e.source, realPointsEvaluation G q b ≠ 0)
    (hfrac : ∀ i, ∃ (a : Γ(G, ⊤)) (m : ℕ), EqOn (fun q ↦ e q i)
      (fun q ↦ realPointsEvaluation G q a / realPointsEvaluation G q b ^ m) e.source)
    (han : ∀ a : Γ(G, ⊤),
      AnalyticOnNhd ℝ (fun x ↦ realPointsEvaluation G (e.symm x) a) e.target) :
    letI := translatedRealPointAtlas G e he
    IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ (points ℝ G ℝ) := by
  let := translatedRealPointAtlas G e he
  refine realManifold_of_analytic_transitions (translatedRealPointChart G e) (fun _ hc ↦ hc) ?_
  intro g g' x htarget hsource
  exact analyticAt_translatedChart_map G e
    (u := (translatedRealPointChart G e g).symm) (x := x) b hb hfrac g' hsource
    (analyticAt_translatedChart_symm_evaluation G e han g htarget)

set_option maxHeartbeats 500000 in
private theorem lieGroup_translatedRealPointAtlas
    (he : (1 : points ℝ G ℝ) ∈ e.source)
    (b : Γ(G, ⊤)) (hb : ∀ q ∈ e.source, realPointsEvaluation G q b ≠ 0)
    (hfrac : ∀ i, ∃ (a : Γ(G, ⊤)) (m : ℕ), EqOn (fun q ↦ e q i)
      (fun q ↦ realPointsEvaluation G q a / realPointsEvaluation G q b ^ m) e.source)
    (han : ∀ a : Γ(G, ⊤),
      AnalyticOnNhd ℝ (fun x ↦ realPointsEvaluation G (e.symm x) a) e.target) :
    letI := translatedRealPointAtlas G e he
    LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (points ℝ G ℝ) := by
  let _ := translatedRealPointAtlas G e he
  refine { compatible := (isManifold_translatedRealPointAtlas G e he b hb hfrac han).compatible
           contMDiff_mul := ?_
           contMDiff_inv := ?_ }
  · intro p
    rw [contMDiffAt_iff]
    refine ⟨(continuous_realPoints_mul (G := G)).continuousAt, ?_⟩
    let e₁ := translatedRealPointChart G e p.1
    let e₂ := translatedRealPointChart G e p.2
    let e₃ := translatedRealPointChart G e (p.1 * p.2)
    let u (z : (Fin n → ℝ) × (Fin n → ℝ)) := e₁.symm z.1 * e₂.symm z.2
    change ContDiffWithinAt ℝ ∞ (fun z ↦ e₃ (u z)) _ (e₁ p.1, e₂ p.2)
    have hp₁ : p.1 ∈ e₁.source := mem_translatedRealPointChart_source G e he p.1
    have hp₂ : p.2 ∈ e₂.source := mem_translatedRealPointChart_source G e he p.2
    let z₀ := (e₁ p.1, e₂ p.2)
    have hsource : u z₀ ∈ e₃.source := by
      change e₁.symm (e₁ p.1) * e₂.symm (e₂ p.2) ∈ e₃.source
      rw [e₁.left_inv hp₁, e₂.left_inv hp₂]
      exact mem_translatedRealPointChart_source G e he (p.1 * p.2)
    have hu (c : Γ(G, ⊤)) : AnalyticAt ℝ
        (fun z ↦ realPointsEvaluation G (e₁.symm z.1) c) z₀ := by
      have h₁ : AnalyticAt ℝ (fun w ↦ realPointsEvaluation G (e₁.symm w) c) z₀.1 :=
        analyticAt_translatedChart_symm_evaluation G e han p.1 (x := z₀.1)
          (e₁.map_source hp₁) c
      exact h₁.comp ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).analyticAt z₀)
    have hv (c : Γ(G, ⊤)) : AnalyticAt ℝ
        (fun z ↦ realPointsEvaluation G (e₂.symm z.2) c) z₀ := by
      have h₂ : AnalyticAt ℝ (fun w ↦ realPointsEvaluation G (e₂.symm w) c) z₀.2 :=
        analyticAt_translatedChart_symm_evaluation G e han p.2 (x := z₀.2)
          (e₂.map_source hp₂) c
      exact h₂.comp ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).analyticAt z₀)
    have hm (a : Γ(G, ⊤)) : AnalyticAt ℝ (fun z ↦ realPointsEvaluation G (u z) a) z₀ :=
      analyticAt_realPoint_evaluation_mul (G := G) (E := (Fin n → ℝ) × (Fin n → ℝ))
        (x := z₀) (u := fun z ↦ e₁.symm z.1)
        (v := fun z ↦ e₂.symm z.2) hu hv a
    have ha : AnalyticAt ℝ (fun z ↦ e₃ (u z)) z₀ :=
      analyticAt_translatedChart_map G e (E := (Fin n → ℝ) × (Fin n → ℝ))
        (u := u) (x := z₀) b hb hfrac (p.1 * p.2) hsource hm
    exact ha.contDiffAt.contDiffWithinAt
  · intro p
    rw [contMDiffAt_iff]
    refine ⟨(continuous_realPoints_inv (G := G)).continuousAt, ?_⟩
    let e₁ := translatedRealPointChart G e p
    let e₂ := translatedRealPointChart G e p⁻¹
    let u (z : Fin n → ℝ) := (e₁.symm z)⁻¹
    change ContDiffWithinAt ℝ ∞ (fun z ↦ e₂ (u z)) _ (e₁ p)
    have hp : p ∈ e₁.source := mem_translatedRealPointChart_source G e he p
    have hsource : u (e₁ p) ∈ e₂.source := by
      change (e₁.symm (e₁ p))⁻¹ ∈ e₂.source
      rw [e₁.left_inv hp]
      exact mem_translatedRealPointChart_source G e he p⁻¹
    refine (analyticAt_translatedChart_map G e (u := u) (x := e₁ p) b hb hfrac p⁻¹
      hsource ?_).contDiffAt.contDiffWithinAt
    intro a
    change AnalyticAt ℝ (fun z ↦ realPointsEvaluation G (e₁.symm z ≫ GrpObj.inv) a) (e₁ p)
    simp only [realPointsEvaluation_postcomp]
    exact analyticAt_translatedChart_symm_evaluation G e han p (e₁.map_source hp) _

variable [Smooth (G ↘ Spec (.of ℝ))]

/-- The number of real coordinates in a regular-function chart at the identity.

Deliberately unmarked: this is the dimension of the chosen auxiliary chart. -/
def realPointsDimension : ℕ := (exists_realPointChart_with_tangentCoordinates G 1).choose

/-- The chosen regular-function chart at the identity.

Deliberately unmarked: this auxiliary chart is used in the tangent comparison. -/
def realPointsIdentityChart :
    OpenPartialHomeomorph (points ℝ G ℝ) (Fin (realPointsDimension G) → ℝ) :=
  (exists_realPointChart_with_tangentCoordinates G 1).choose_spec.choose

theorem realPointsIdentityChart_tangentCoordinates :
    ∃ (b : Γ(G, ⊤)) (a : Fin (realPointsDimension G) → Γ(G, ⊤))
      (m : Fin (realPointsDimension G) → ℕ),
      (1 : points ℝ G ℝ) ∈ (realPointsIdentityChart G).source ∧
      (∀ q ∈ (realPointsIdentityChart G).source, realPointsEvaluation G q b ≠ 0) ∧
      (∀ i, EqOn (fun q ↦ realPointsIdentityChart G q i)
        (fun q ↦ realPointsEvaluation G q (a i) / realPointsEvaluation G q b ^ m i)
        (realPointsIdentityChart G).source) ∧
      (∀ c : Γ(G, ⊤), AnalyticOnNhd ℝ
        (fun x ↦ realPointsEvaluation G ((realPointsIdentityChart G).symm x) c)
        (realPointsIdentityChart G).target) ∧
      ∀ (φ ψ : Γ(G, ⊤) →ₐ[ℝ] DualNumber ℝ) (u : Fin (realPointsDimension G) → DualNumber ℝ),
        (∀ c, (φ c).fst = (ψ c).fst) → (φ b).fst ≠ 0 →
        (∀ i, φ (a i) = u i * φ b ^ m i) → (∀ i, ψ (a i) = u i * ψ b ^ m i) → φ = ψ :=
  (exists_realPointChart_with_tangentCoordinates G 1).choose_spec.choose_spec

theorem realPointsIdentityChart_properties :
    ∃ b : Γ(G, ⊤), (1 : points ℝ G ℝ) ∈ (realPointsIdentityChart G).source ∧
      (∀ q ∈ (realPointsIdentityChart G).source, realPointsEvaluation G q b ≠ 0) ∧
      (∀ i, ∃ (a : Γ(G, ⊤)) (m : ℕ), EqOn (fun q ↦ realPointsIdentityChart G q i)
        (fun q ↦ realPointsEvaluation G q a / realPointsEvaluation G q b ^ m)
        (realPointsIdentityChart G).source) ∧
      (∀ a : Γ(G, ⊤), AnalyticOnNhd ℝ
        (fun x ↦ realPointsEvaluation G ((realPointsIdentityChart G).symm x) a)
        (realPointsIdentityChart G).target) := by
  obtain ⟨b, a, m, he, hb, hfrac, han, _⟩ := realPointsIdentityChart_tangentCoordinates G
  exact ⟨b, he, hb, fun i ↦ ⟨a i, m i, hfrac i⟩, han⟩

/-- The charted space on the original real points, obtained by translating a chart at the
identity given by regular functions. Its topology is `realPointsTopology G`. -/
@[instance_reducible]
def realPointsChartedSpace : ChartedSpace (Fin (realPointsDimension G) → ℝ) (points ℝ G ℝ) :=
  translatedRealPointAtlas G (realPointsIdentityChart G)
    (realPointsIdentityChart_properties G).choose_spec.1

/-- The original real points of a smooth affine real group form a smooth manifold. -/
theorem realPoints_isManifold :
    letI := realPointsChartedSpace G
    IsManifold 𝓘(ℝ, Fin (realPointsDimension G) → ℝ) ∞ (points ℝ G ℝ) := by
  obtain ⟨b, he, hb, hfrac, han⟩ := realPointsIdentityChart_properties G
  exact isManifold_translatedRealPointAtlas G (realPointsIdentityChart G) he b hb hfrac han

/-- The original multiplication and inversion are smooth in the regular-function atlas.

Blueprint: unitary_shimura.real_points_smooth_closed_embedding
-/
theorem realPoints_lieGroup :
    letI := realPointsChartedSpace G
    LieGroup 𝓘(ℝ, Fin (realPointsDimension G) → ℝ) ∞ (points ℝ G ℝ) := by
  obtain ⟨b, he, hb, hfrac, han⟩ := realPointsIdentityChart_properties G
  exact lieGroup_translatedRealPointAtlas G (realPointsIdentityChart G) he b hb hfrac han

/-- Regular functions are smooth on the original real-point manifold. -/
theorem contMDiff_realPointsEvaluation (a : Γ(G, ⊤)) :
    letI := realPointsChartedSpace G
    ContMDiff 𝓘(ℝ, Fin (realPointsDimension G) → ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p ↦ realPointsEvaluation G p a) := by
  let _ := realPointsChartedSpace G
  obtain ⟨_, he, _, _, han⟩ := realPointsIdentityChart_properties G
  intro p
  rw [contMDiffAt_iff]
  refine ⟨(continuous_realPointsEvaluation G a).continuousAt, ?_⟩
  let e := translatedRealPointChart G (realPointsIdentityChart G) p
  change ContDiffWithinAt ℝ ∞ (fun z ↦ realPointsEvaluation G (e.symm z) a) _ (e p)
  exact (analyticAt_translatedChart_symm_evaluation G _ han p
    (e.map_source (mem_translatedRealPointChart_source G _ he p)) a).contDiffAt.contDiffWithinAt

variable {H : Scheme} [H.Over (Spec (.of ℝ))] [GrpObj (Scheme.asOver H (Spec (.of ℝ)))]
  [IsAffine H] [Smooth (H ↘ Spec (.of ℝ))]

local instance mapTargetRealPointsTopology : TopologicalSpace (points ℝ H ℝ) := realPointsTopology H

/-- An algebraic group homomorphism induces a smooth homomorphism on the original real points.

Blueprint: unitary_shimura.real_points_smooth_closed_embedding
-/
theorem contMDiff_realPointsMap (f : G ⟶ H) [f.IsOver (Spec (.of ℝ))]
    [IsMonHom (f.asOver (Spec (.of ℝ)))] :
    letI := realPointsChartedSpace G
    letI := realPointsChartedSpace H
    ContMDiff 𝓘(ℝ, Fin (realPointsDimension G) → ℝ) 𝓘(ℝ, Fin (realPointsDimension H) → ℝ) ∞
      (realPointsMap f) := by
  let _ := realPointsChartedSpace G
  let _ := realPointsChartedSpace H
  obtain ⟨_, he, _, _, han⟩ := realPointsIdentityChart_properties G
  obtain ⟨b, he', hb, hfrac, _⟩ := realPointsIdentityChart_properties H
  intro p
  rw [contMDiffAt_iff]
  refine ⟨(continuous_realPointsMap f).continuousAt, ?_⟩
  let e := translatedRealPointChart G (realPointsIdentityChart G) p
  let e' := translatedRealPointChart H (realPointsIdentityChart H) (realPointsMap f p)
  let u (z : Fin (realPointsDimension G) → ℝ) := realPointsMap f (e.symm z)
  change ContDiffWithinAt ℝ ∞ (fun z ↦ e' (u z)) _ (e p)
  have hp : p ∈ e.source := mem_translatedRealPointChart_source G _ he p
  have hsource : u (e p) ∈ e'.source := by
    simpa only [u, e.left_inv hp] using
      mem_translatedRealPointChart_source H _ he' (realPointsMap f p)
  refine (analyticAt_translatedChart_map H _ (u := u) b hb hfrac (realPointsMap f p)
    hsource ?_).contDiffAt.contDiffWithinAt
  intro a
  simpa only [u, realPointsEvaluation_map] using
    analyticAt_translatedChart_symm_evaluation G _ han p (e.map_source hp) (f.appTop a)

end RealPointAtlas

end Langlands.RealCoveringGroups
