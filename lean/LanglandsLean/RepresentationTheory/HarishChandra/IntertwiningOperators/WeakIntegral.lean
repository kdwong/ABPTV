import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteMultiplicity
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Representability of equivariant pairings with finite tests

Here E is the inducing module, F supplies test functionals, and p is a
scalar pairing. All duals in this argument are algebraic duals.
-/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

variable {K V E F U : Type*} [Group K]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- The double annihilator identity gives representability for finite range.

Blueprint: harish_chandra.weak_integral
-/
theorem finite_test (q : E →ₗ[ℂ] Module.Dual ℂ F) [Module.Finite ℂ (LinearMap.range q)]
    (z : Module.Dual ℂ F) (h : ∀ f, (∀ x, q x f = 0) → z f = 0) : z ∈ LinearMap.range q := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range q)]
  apply (Submodule.mem_dualAnnihilator z).mpr
  exact fun f hf ↦ h f fun x ↦ (Submodule.mem_dualCoannihilator f).mp hf _ ⟨x, rfl⟩

variable {π : Representation ℂ K V} {τ : Representation ℂ K E}
  {η : Representation ℂ K F} {σ : Representation ℂ K U}

private theorem lift_range (hτ : IsSemisimpleRepresentation τ)
    (q : τ.IntertwiningMap η) (p : σ.IntertwiningMap η)
    (h : ∀ v, p v ∈ LinearMap.range q.toLinearMap) :
    ∃ a : σ.IntertwiningMap τ, ∀ v, q (a v) = p v := by
  let R := q.range _ _
  let q' : τ.IntertwiningMap R.toRepresentation :=
    ⟨q.toLinearMap.rangeRestrict, fun k ↦
      LinearMap.ext fun x ↦ Subtype.ext (q.isIntertwining _ _ k x)⟩
  let p' : σ.IntertwiningMap R.toRepresentation :=
    ⟨p.toLinearMap.codRestrict R.toSubmodule h, fun k ↦
      LinearMap.ext fun v ↦ Subtype.ext (p.isIntertwining _ _ k v)⟩
  have hq : Function.Surjective q' := by
    rintro ⟨v, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨a, ha⟩ := exists_intertwining_lift_of_semisimple hτ q' hq p'
  exact ⟨a, fun v ↦ congrArg Subtype.val (ha v)⟩

private theorem finite_source (hτ : IsSemisimpleRepresentation τ) (hη : IsLocallyFinite η)
    [Module.Finite ℂ (σ.IntertwiningMap τ)]
    (q : τ.IntertwiningMap η.dual) (p : σ.IntertwiningMap η.dual)
    (h : ∀ f, (∀ x, q x f = 0) → ∀ v, p v f = 0) (v : U) :
    ∃ x, q x = p v := by
  let A := q.toLinearMap.comp ((IntertwiningMap.toLinearMapl σ τ).flip v)
  have : Module.Finite ℂ (LinearMap.range A) := Module.Finite.range A
  suffices p v ∈ LinearMap.range A by
    obtain ⟨a, ha⟩ := this
    exact ⟨a v, ha⟩
  refine finite_test A (p v) fun f hf ↦ ?_
  obtain ⟨T, hT, ht⟩ := hη f
  let j : η.dual.IntertwiningMap T.toRepresentation.dual :=
    ⟨T.toSubmodule.subtype.dualMap, fun k ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
  have hr (w : U) : (j.comp p) w ∈ LinearMap.range (j.comp q).toLinearMap := by
    have : Module.Finite ℂ (LinearMap.range (j.comp q).toLinearMap) := inferInstance
    exact finite_test _ _ (fun u hu ↦ h u.val hu w)
  obtain ⟨a, ha⟩ := lift_range hτ (j.comp q) (j.comp p) hr
  exact (LinearMap.congr_fun (ha v) (⟨f, hT⟩ : T.toSubmodule)).symm.trans (hf a)

/-- Representability of an equivariant scalar form on a locally finite
module follows from admissibility and its vanishing on the kernel of
the test family.

Blueprint: harish_chandra.weak_integral
-/
theorem weakly_represented {G : ComplexAffineGroup K}
    (hG : G.IsReductive) (hτ : G.IsRational τ) (ha : G.FiniteMultiplicities τ)
    (hπ : G.IsRational π) (hη : IsLocallyFinite η)
    (q : τ.IntertwiningMap η.dual) (p : π.IntertwiningMap η.dual)
    (h : ∀ f, (∀ x, q x f = 0) → ∀ v, p v f = 0) (v : V) : ∃ x, q x = p v := by
  obtain ⟨U, hv, hU⟩ := hπ.1 v
  let i : U.toRepresentation.IntertwiningMap π := ⟨U.toSubmodule.subtype, fun _ ↦ rfl⟩
  have hr : G.IsRational U.toRepresentation :=
    hπ.in_coordinates U (LinearEquiv.refl ℂ U.toSubmodule)
  have := finite_intertwining hG ha hr
  exact finite_source (hτ.semisimple hG) hη q (p.comp i) (fun f hf x ↦ h f hf x.val) ⟨v, hv⟩

end Langlands.HarishChandra
