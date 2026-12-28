import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedModule
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointActionAlgebra

/-!
# The compact action on a Lie-induced module

The diagonal action on the enveloping algebra and the inducing space
preserves the balancing relations. The resulting representation has
the joint universal property for the compact group and Lie algebra.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V K : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [Group K]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-- A group acting by Lie algebra automorphisms acts by automorphisms
of the universal enveloping algebra.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_envelopingAction_of_lieAutomorphisms
    (r : Representation ℂ K g) (hr : ∀ (t : K) (X Y : g), r t ⁅X, Y⁆ = ⁅r t X, r t Y⁆) :
    ∃ σ : K →* (U ≃ₐ[ℂ] U), ∀ (t : K) (X : g), σ t (ι X) = ι (r t X) := by
  have hinv (t : K) : Function.LeftInverse (r t⁻¹) (r t) := by
    intro X
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hbij (t : K) : Function.Bijective (r t) :=
    ⟨(hinv t).injective, by simpa only [inv_inv] using (hinv t⁻¹).surjective⟩
  let e (t : K) : g ≃ₗ⁅ℂ⁆ g :=
    { LinearEquiv.ofBijective (r t) (hbij t) with
      map_lie' := fun {X Y} ↦ hr t X Y }
  let a (t : K) : U ≃ₐ[ℂ] U := TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ (e t)
  have hι (t : K) (X : g) : a t (ι X) = ι (r t X) :=
    TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι ℂ (e t) X
  let σ : K →* (U ≃ₐ[ℂ] U) :=
    { toFun := a
      map_one' := by
        apply AlgEquiv.coe_toAlgHom_injective
        apply UniversalEnvelopingAlgebra.hom_ext
        ext X
        change a 1 (ι X) = ι X
        rw [hι, map_one, Module.End.one_apply]
      map_mul' := fun t s ↦ by
        apply AlgEquiv.coe_toAlgHom_injective
        apply UniversalEnvelopingAlgebra.hom_ext
        ext X
        change a (t * s) (ι X) = a t (a s (ι X))
        simp only [hι, map_mul, Module.End.mul_apply] }
  exact ⟨σ, hι⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The diagonal compact action descends to the balanced quotient.
The descended action intertwines the canonical map from the inducing
space and is compatible with the action of the enveloping algebra.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_compactLieInduced_action
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (μ : Representation ℂ K V) (σ : K →* (U ≃ₐ[ℂ] U)) (c : K → k → k)
    (hσ : ∀ (t : K) (X : k), σ t (ι (X : g)) = ι (c t X : g))
    (hμ : ∀ t X v, μ t (d X v) = d (c t X) (μ t v)) :
    ∃ ρ : Representation ℂ K (compactLieInducedModule k d),
      (∀ t v, ρ t (compactLieInducedGenerator k d v) = compactLieInducedGenerator k d (μ t v)) ∧
      ∀ t (u : U) w, ρ t (u • w) = σ t u • ρ t w := by
  let N := compactLieInductionRelations k d
  let N₀ := N.restrictScalars ℂ
  let E := compactLieInducedModule k d
  let q : U ⊗[ℂ] V →ₗ[ℂ] E := N.mkQ.restrictScalars ℂ
  let T (t : K) : (U ⊗[ℂ] V) →ₗ[ℂ] (U ⊗[ℂ] V) :=
    TensorProduct.map (σ t).toLinearEquiv.toLinearMap (μ t)
  have hT (t : K) (u : U) (v : V) : T t (u ⊗ₜ[ℂ] v) = σ t u ⊗ₜ[ℂ] μ t v :=
    TensorProduct.map_tmul _ _ _ _
  have hTsmul (t : K) (u : U) (w : U ⊗[ℂ] V) :
      T t (u • w) = σ t u • T t w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x v => simp only [TensorProduct.smul_tmul', smul_eq_mul, hT, map_mul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  have hTone (w : U ⊗[ℂ] V) : T 1 w = w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [hT, Module.End.one_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hTmul (t s : K) (w : U ⊗[ℂ] V) : T (t * s) w = T t (T s w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [hT, Module.End.mul_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hTN (t : K) {w : U ⊗[ℂ] V} (hw : w ∈ N) : T t w ∈ N := by
    change w ∈ Submodule.span U _ at hw
    refine Submodule.span_induction (p := fun x _ ↦ T t x ∈ N) ?_ ?_ ?_ ?_ hw
    · rintro w ⟨X, v, rfl⟩
      rw [map_sub, hT, hT, hσ, map_one, hμ]
      exact Submodule.subset_span ⟨c t X, μ t v, rfl⟩
    · simpa only [map_zero] using N.zero_mem
    · intro x y _ _ hx hy
      rw [map_add]
      exact N.add_mem hx hy
    · intro u w _ hw
      rw [hTsmul]
      exact N.smul_mem _ hw
  have hker (t : K) : N₀ ≤ LinearMap.ker (q.comp (T t)) := by
    intro w hw
    change Submodule.Quotient.mk (p := N) (T t w) = 0
    exact (Submodule.Quotient.mk_eq_zero N).mpr (hTN t hw)
  let D (t : K) : E →ₗ[ℂ] E :=
    (N₀.liftQ (q.comp (T t)) (hker t)).comp
      (Submodule.Quotient.restrictScalarsEquiv ℂ N).symm.toLinearMap
  have hD (t : K) (w : U ⊗[ℂ] V) : D t (q w) = q (T t w) := rfl
  have hq : Function.Surjective q := Submodule.Quotient.mk_surjective N
  have hDone : D 1 = (1 : Module.End ℂ E) := by
    apply LinearMap.ext
    intro w
    obtain ⟨x, rfl⟩ := hq w
    rw [hD, hTone, Module.End.one_apply]
  have hDmul (t s : K) : D (t * s) = D t * D s := by
    apply LinearMap.ext
    intro w
    obtain ⟨x, rfl⟩ := hq w
    rw [Module.End.mul_apply]
    simp only [hD, hTmul]
  let ρ : Representation ℂ K E :=
    { toFun := D, map_one' := hDone, map_mul' := hDmul }
  refine ⟨ρ, ?_, ?_⟩
  · intro t v
    change D t (q ((1 : U) ⊗ₜ[ℂ] v)) = q ((1 : U) ⊗ₜ[ℂ] μ t v)
    rw [hD, hT, map_one]
  · intro t u w
    obtain ⟨w, rfl⟩ := hq w
    change D t (u • q w) = σ t u • D t (q w)
    have hs (u : U) (w : U ⊗[ℂ] V) : q (u • w) = u • q w := N.mkQ.map_smul u w
    rw [← hs, hD, hD, hTsmul, hs]

/-- The enveloping-linear extension of a compact intertwiner is a
compact intertwiner when the two actions have the same adjoint covariance.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem existsUnique_compactLieInduced_joint_lift
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (μ : Representation ℂ K V) (σ : K →* (U ≃ₐ[ℂ] U))
    (ρ : Representation ℂ K (compactLieInducedModule k d))
    (hρgen : ∀ t v, ρ t (compactLieInducedGenerator k d v) = compactLieInducedGenerator k d (μ t v))
    (hρ : ∀ t (u : U) w, ρ t (u • w) = σ t u • ρ t w)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [Module U W] [IsScalarTower ℂ U W]
    (π : Representation ℂ K W) (hπ : ∀ t (u : U) w, π t (u • w) = σ t u • π t w)
    (f : μ.IntertwiningMap π)
    (hf : ∀ (X : k) (v : V), f (d X v) = ι (X : g) • f v) :
    ∃! F : compactLieInducedModule k d →ₗ[U] W,
      (∀ v, F (compactLieInducedGenerator k d v) = f v) ∧
      ∀ t w, F (ρ t w) = π t (F w) := by
  obtain ⟨F, hF, hunique⟩ := existsUnique_compactLieInduced_lift k d f.toLinearMap hf
  refine ⟨F, ⟨hF, ?_⟩, fun G hG ↦ hunique G hG.1⟩
  intro t w
  have hw : w ∈ Submodule.span U (Set.range (compactLieInducedGenerator k d)) := by
    rw [compactLieInducedGenerator_span]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ ↦ F (ρ t x) = π t (F x)) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨v, rfl⟩
    rw [hρgen, hF, hF]
    exact f.isIntertwining μ π t v
  · simp only [map_zero]
  · intro x y _ _ hx hy
    simp only [map_add, hx, hy]
  · intro u x _ hx
    rw [hρ, map_smul, map_smul, hπ, hx]

/-- A nonzero joint map from the induced module to a simple joint module
is surjective because its image is invariant under both actions.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem compactLieInduced_joint_lift_surjective_of_simple
    (k : LieSubalgebra ℂ g) (d : k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ρ : Representation ℂ K (compactLieInducedModule k d))
    {W : Type*} [AddCommGroup W] [Module ℂ W] [Module U W] [IsScalarTower ℂ U W]
    (π : Representation ℂ K W)
    (l : g →ₗ⁅ℂ⁆ Module.End ℂ W) (hl : ∀ X w, l X w = ι X • w)
    [IsSimpleModule (jointActionAlgebra π l) W]
    (F : compactLieInducedModule k d →ₗ[U] W) (hF : F ≠ 0)
    (hπ : ∀ t x, F (ρ t x) = π t (F x)) :
    Function.Surjective F := by
  let F₀ : compactLieInducedModule k d →ₗ[ℂ] W := F.restrictScalars ℂ
  have hK (t : K) (w : W) (hw : w ∈ F₀.range) : π t w ∈ F₀.range := by
    obtain ⟨x, rfl⟩ := hw
    exact ⟨ρ t x, hπ t x⟩
  have hL (X : g) (w : W) (hw : w ∈ F₀.range) : l X w ∈ F₀.range := by
    obtain ⟨x, rfl⟩ := hw
    exact ⟨ι X • x, (F.map_smul (ι X) x).trans (hl X (F x)).symm⟩
  obtain ⟨P, hP⟩ := (exists_jointActionSubmodule_iff π l F₀.range).mpr ⟨hK, hL⟩
  rcases eq_bot_or_eq_top P with hbot | htop
  · have hF₀ : F₀ = 0 := LinearMap.range_eq_bot.mp (by rw [← hP, hbot, Submodule.restrictScalars_bot])
    exact False.elim (hF (LinearMap.ext fun x ↦ DFunLike.congr_fun hF₀ x))
  · have hrange : F₀.range = ⊤ := by rw [← hP, htop, Submodule.restrictScalars_top]
    have hs : Function.Surjective F₀ := LinearMap.range_eq_top.mp hrange
    exact hs

end Langlands.RealCoveringGroups
