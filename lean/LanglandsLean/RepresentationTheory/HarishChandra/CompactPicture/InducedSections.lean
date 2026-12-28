import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RealExtension
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactHaar

/-! # Real sections of an algebraic induction -/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups.Iwasawa

variable {G L R S V H K E : Type*} [Group G] [Group L] [Group R] [Group K] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup S] [Module ℂ S] [AddCommGroup E] [Module ℂ E]
  (i : L →* G) (j : R →* G) (p : G → L) (k : G → R)
  (h : ∀ g, g = i (p g) * j (k g)) (σ : Representation ℂ L S)
  (u : R →* K) {ι : H →* K} {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  (q : IntertwiningMap (ρ.comp ι) τ) (a : E →ₗ[ℂ] S)

include h in
/-- The evaluation of an algebraic induction extends to real parabolic
sections by the compatibility on the real compact Levi.

Blueprint: unitary_shimura.induced_sections
-/
theorem induced_sections
    (ha : ∀ y r, i y = j r → ∃ m, ι m = u r ∧ ∀ x, σ y (a x) = a (τ m x)) :
    ∃! Φ : V →ₗ[ℂ] coindV i σ,
      (∀ v r, (Φ v).val (j r) = a (q (ρ (u r) v))) ∧
      ∀ v g, (Φ v).val g = σ (p g) (a (q (ρ (u (k g)) v))) := by
  have hq (y r) (he : i y = j r) (v : V) :
      σ y (a (q v)) = a (q (ρ (u r) v)) := by
    obtain ⟨m, hm, hσ⟩ := ha y r he
    rw [hσ, ← hm]
    exact congrArg a (q.isIntertwining _ _ m v).symm
  let Φ := extend i j p k h σ (ρ.comp u) (a.comp q.toLinearMap) hq
  refine ⟨Φ, ⟨extend_compact i j p k h σ (ρ.comp u) (a.comp q.toLinearMap) hq,
    fun _ _ ↦ rfl⟩, fun Ψ hΨ ↦ ?_⟩
  exact extend_unique i j p k h σ (ρ.comp u) (a.comp q.toLinearMap) hq Ψ hΨ.1

/-- Injectivity follows from compact separation and Zariski density.

Blueprint: unitary_shimura.induced_sections
-/
theorem separates_sections {D : ComplexAffineGroup K} (hd : D.Dense u)
    (hr : D.IsRational ρ) (ha : Function.Injective a)
    (hq : ∀ v, (∀ r, q (ρ r v) = 0) → v = 0)
    (Φ : V →ₗ[ℂ] coindV i σ)
    (hΦ : ∀ v r, (Φ v).val (j r) = a (q (ρ (u r) v))) : Function.Injective Φ := by
  refine (injective_iff_map_eq_zero Φ).mpr fun v hv ↦ hq v fun r ↦ ?_
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f ↦ ?_
  refine hd.ext (hr.2 v (f.comp q.toLinearMap)) (D.regular_const 0) (fun k ↦ ?_) r
  have h₀ : q (ρ (u k) v) = 0 := by
    apply ha
    rw [← hΦ, hv, map_zero]
    rfl
  exact (congrArg f h₀).trans (map_zero f)

end Langlands.RealCoveringGroups.Iwasawa
