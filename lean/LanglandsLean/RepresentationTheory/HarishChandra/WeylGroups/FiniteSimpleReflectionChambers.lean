import Mathlib.LinearAlgebra.Reflection
import Mathlib.Tactic

/-!
# A chamber correction as a finite list of specified simple reflections

Induct on the number of prescribed positive roots negative at the
original regular vector. A specified simple reflection permutes the
other positive roots and removes its selected negative value. Thus the
correction is a finite product of these particular reflections.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- The positivity correction is an explicit finite list of the given
simple reflections. No transitivity of a larger normalizer is assumed.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_simple_reflection_word_positive
    {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (α : ι → V →ₗ[ℝ] ℝ) (positive simple : Finset ι)
    (hsimple : simple ⊆ positive)
    (s : {i : ι // i ∈ simple} → V ≃ₗ[ℝ] V)
    (p : {i : ι // i ∈ simple} → Equiv.Perm ι)
    (hp : ∀ i, Function.Involutive (p i))
    (hpair : ∀ i j X, α j (s i X) = α (p i j) X)
    (hself : ∀ i X, α i.1 (s i X) = -α i.1 X)
    (hother : ∀ i j, j ∈ positive → j ≠ i.1 →
      p i j ∈ positive ∧ p i j ≠ i.1)
    (hpositive : ∀ X : V, (∀ i ∈ simple, 0 < α i X) →
      ∀ j ∈ positive, 0 < α j X)
    (H : V) (hregular : ∀ j, α j H ≠ 0) :
    ∃ word : List {i : ι // i ∈ simple},
      ∀ j ∈ positive, 0 < α j (word.foldr (fun i X ↦ s i X) H) := by
  classical
  let negative := fun X : V ↦ positive.filter (fun j ↦ α j X < 0)
  have hregularStep (i : {i : ι // i ∈ simple}) (X : V)
      (hX : ∀ j, α j X ≠ 0) : ∀ j, α j (s i X) ≠ 0 := by
    intro j
    rw [hpair]
    exact hX _
  have hdecrease (i : {i : ι // i ∈ simple}) (X : V)
      (hiX : α i.1 X < 0) : (negative (s i X)).card < (negative X).card := by
    have himem : i.1 ∈ negative X :=
      Finset.mem_filter.mpr ⟨hsimple i.property, hiX⟩
    have hset : negative (s i X) = ((negative X).erase i.1).image (p i) := by
      ext j
      constructor
      · intro hj
        obtain ⟨hjpositive, hjnegative⟩ := Finset.mem_filter.mp hj
        have hji : j ≠ i.1 := by
          intro heq
          subst j
          rw [hself] at hjnegative
          linarith
        obtain ⟨hpjpositive, hpjne⟩ := hother i j hjpositive hji
        have hpjnegative : α (p i j) X < 0 := by
          rw [← hpair]
          exact hjnegative
        exact Finset.mem_image.mpr ⟨p i j,
          Finset.mem_erase.mpr ⟨hpjne, Finset.mem_filter.mpr
            ⟨hpjpositive, hpjnegative⟩⟩, hp i j⟩
      · intro hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨hki, hknegative⟩ := Finset.mem_erase.mp hk
        obtain ⟨hkpositive, hknegative⟩ := Finset.mem_filter.mp hknegative
        refine Finset.mem_filter.mpr ⟨(hother i k hkpositive hki).1, ?_⟩
        rw [hpair, hp i k]
        exact hknegative
    rw [hset, Finset.card_image_of_injective _ (p i).injective]
    exact Finset.card_erase_lt_of_mem himem
  suffices h : ∀ n : ℕ, ∀ X : V, (∀ j, α j X ≠ 0) →
      (negative X).card = n →
      ∃ word : List {i : ι // i ∈ simple},
        ∀ j ∈ positive, 0 < α j (word.foldr (fun i Y ↦ s i Y) X) from
    h (negative H).card H hregular rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hX hcard
    by_cases hgood : ∀ i ∈ simple, 0 < α i X
    · exact ⟨[], hpositive X hgood⟩
    · push Not at hgood
      obtain ⟨i, hi, hiX⟩ := hgood
      have hnegative : α i X < 0 := lt_of_le_of_ne hiX (hX i)
      let i₀ : {i : ι // i ∈ simple} := ⟨i, hi⟩
      have hlt : (negative (s i₀ X)).card < n := by
        rw [← hcard]
        exact hdecrease i₀ X hnegative
      obtain ⟨word, hword⟩ := ih (negative (s i₀ X)).card hlt
        (s i₀ X) (hregularStep i₀ X hX) rfl
      refine ⟨word ++ [i₀], ?_⟩
      intro j hj
      simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil] using hword j hj

end Langlands.RealCoveringGroups
