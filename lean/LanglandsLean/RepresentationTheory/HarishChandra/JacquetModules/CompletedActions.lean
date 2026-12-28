import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CompletedGrading

/-! # Operators on a common completion -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A B C : End ℂ V} {N : Set (End ℂ V)}
  (ha : ∀ n, power N n ≤ (power N n).comap A)
  (hb : ∀ n, power N n ≤ (power N n).comap B)
  (hc : ∀ n, power N n ≤ (power N n).comap C)

/-- Compute a component using an arbitrary representative.

Blueprint: harish_chandra.completed_actions
-/
theorem completed_component {n : ℕ} {v : V} {z : completion N}
    (hv : (power N n).mkQ v = component N n z) :
    (power N n).mkQ (A v) = component N n (completedGrading ha z) :=
  congrArg ((power N n).mapQ (power N n) A (ha n)) hv

/-- Commuting actions on the completion.

Blueprint: harish_chandra.completed_actions
-/
theorem completed_commute (h : ∀ v, A (B v) = B (A v)) (z : completion N) :
    completedGrading ha (completedGrading hb z) = completedGrading hb (completedGrading ha z) := by
  apply ext
  intro n
  obtain ⟨v,hv⟩ := (power N n).mkQ_surjective (component N n z)
  rw [← completed_component ha (completed_component hb hv),
    ← completed_component hb (completed_component ha hv),h]

/-- A linear family acts by the same linear combination on the completion.

Blueprint: harish_chandra.completed_actions
-/
theorem completed_affine {t : ℂ} (he : C = A + t • B) (z : completion N) :
    completedGrading hc z = completedGrading ha z + t • completedGrading hb z := by
  apply ext
  intro n
  obtain ⟨v,hv⟩ := (power N n).mkQ_surjective (component N n z)
  rw [map_add,map_smul,← completed_component hc hv,← completed_component ha hv,
    ← completed_component hb hv,he,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]

end Langlands.HarishChandra.Jacquet
