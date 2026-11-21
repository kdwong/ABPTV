import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactLieInducedAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactAction

/-!
# Smooth local finiteness of the compact action on a Lie-induced module

The finite smooth vectors contain the inducing space and are closed
under the action of each Lie algebra generator. They therefore exhaust
the Lie-induced module.
-/

noncomputable section

open scoped TensorProduct ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance inducedModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance inducedModuleScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {E H K g V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- If the inducing and adjoint representations are smooth and finite
dimensional, then the compact action on the Lie-induced module is smooth
locally finite.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem isSmoothLocallyFinite_compactLieInduced_action
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (μ : Representation ℂ K V) (σ : K →* (U ≃ₐ[ℂ] U)) (r : Representation ℂ K g)
    (hσ : ∀ t X, σ t (ι X) = ι (r t X))
    (ρ : Representation ℂ K (compactLieInducedModule k d))
    (hρgen : ∀ t v, ρ t (compactLieInducedGenerator k d v) = compactLieInducedGenerator k d (μ t v))
    (hρ : ∀ t (u : U) w, ρ t (u • w) = σ t u • ρ t w)
    (hV : Module.Finite ℂ V) (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hg : Module.Finite ℂ g) (hr : IsSmoothFiniteRepresentation (I := I) hg r) :
    IsSmoothLocallyFinite (I := I) ρ := by
  let W := compactLieInducedModule k d
  let P := (smoothLocallyFinitePart I ρ).toSubmodule
  have hgen (v : V) : compactLieInducedGenerator k d v ∈ P := by
    let b : μ.IntertwiningMap ρ :=
      ⟨compactLieInducedGenerator k d, fun t ↦ LinearMap.ext fun v ↦ (hρgen t v).symm⟩
    exact ⟨b.range, ⟨v, rfl⟩, isSmoothFiniteRepresentation_intertwiningMap_range hV hμ b⟩
  have hι (X : g) (w : W) (hw : w ∈ P) : ι X • w ∈ P := by
    obtain ⟨S, hwS, hS, hs⟩ := hw
    let τ := S.toRepresentation
    obtain ⟨hT, ht⟩ := isSmoothFiniteRepresentation_tprod (W := S.toSubmodule) r τ hg hS hr hs
    let a : g →ₗ[ℂ] W →ₗ[ℂ] W := (Algebra.lsmul ℂ ℂ W).toLinearMap.comp
      (UniversalEnvelopingAlgebra.ι ℂ : g →ₗ⁅ℂ⁆ U).toLinearMap
    let B₀ : g ⊗[ℂ] S.toSubmodule →ₗ[ℂ] W :=
      TensorProduct.lift ((LinearMap.lcomp ℂ W S.toSubmodule.subtype).comp a)
    have hB (Y : g) (x : S.toSubmodule) : B₀ (Y ⊗ₜ[ℂ] x) = ι Y • (x : W) := rfl
    let B : (r.tprod τ).IntertwiningMap ρ :=
      ⟨B₀, fun t ↦ by
        apply TensorProduct.ext'
        intro Y x
        change B₀ (r t Y ⊗ₜ[ℂ] τ t x) = ρ t (B₀ (Y ⊗ₜ[ℂ] x))
        rw [hB, hB, hρ, hσ]
        rfl⟩
    exact ⟨B.range, ⟨X ⊗ₜ[ℂ] (⟨w, hwS⟩ : S.toSubmodule), hB X ⟨w, hwS⟩⟩,
      isSmoothFiniteRepresentation_intertwiningMap_range hT ht B⟩
  have hstable (u : U) : ∀ w : W, w ∈ P → u • w ∈ P := by
    induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | «ι» X => exact hι X
    | algebraMap c =>
      intro w hw
      rw [IsScalarTower.algebraMap_smul]
      exact P.smul_mem c hw
    | add x y hx hy =>
      intro w hw
      rw [add_smul]
      exact P.add_mem (hx w hw) (hy w hw)
    | mul x y hx hy =>
      intro w hw
      rw [mul_smul]
      exact hx _ (hy _ hw)
  let Q : Submodule U W :=
    { carrier := P
      zero_mem' := P.zero_mem
      add_mem' := P.add_mem
      smul_mem' := fun u w ↦ hstable u w }
  have hspan : Submodule.span U (Set.range (compactLieInducedGenerator k d)) ≤ Q :=
    Submodule.span_le.mpr (fun w ⟨v, hv⟩ ↦ hv ▸ hgen v)
  rw [compactLieInducedGenerator_span] at hspan
  exact fun w ↦ hspan (Submodule.mem_top (x := w))

/-- Smooth finite-dimensional actions on the Lie algebra and the inducing
space determine the smooth locally finite action on the induced module.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_smoothLocallyFinite_compactLieInduced_action
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (μ : Representation ℂ K V) (r : Representation ℂ K g)
    (hrLie : ∀ (t : K) (X Y : g), r t ⁅X, Y⁆ = ⁅r t X, r t Y⁆)
    (hrk : ∀ (t : K) (X : k), r t (X : g) ∈ k)
    (hCov : ∀ (t : K) (X : k) (v : V), μ t (d X v) = d ⟨r t (X : g), hrk t X⟩ (μ t v))
    (hV : Module.Finite ℂ V) (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hg : Module.Finite ℂ g) (hr : IsSmoothFiniteRepresentation (I := I) hg r) :
    ∃ (σ : K →* (U ≃ₐ[ℂ] U)) (ρ : Representation ℂ K (compactLieInducedModule k d)),
      (∀ t X, σ t (ι X) = ι (r t X)) ∧
      (∀ t v, ρ t (compactLieInducedGenerator k d v) = compactLieInducedGenerator k d (μ t v)) ∧
      (∀ t (u : U) w, ρ t (u • w) = σ t u • ρ t w) ∧ IsSmoothLocallyFinite (I := I) ρ := by
  obtain ⟨σ, hσ⟩ := exists_envelopingAction_of_lieAutomorphisms r hrLie
  let c (t : K) (X : k) : k := ⟨r t (X : g), hrk t X⟩
  obtain ⟨ρ, hρgen, hρ⟩ := exists_compactLieInduced_action k d μ σ c (fun t X ↦ hσ t X) hCov
  exact ⟨σ, ρ, hσ, hρgen, hρ,
    isSmoothLocallyFinite_compactLieInduced_action k d μ σ r hσ ρ hρgen hρ hV hμ hg hr⟩

end Langlands.RealCoveringGroups
