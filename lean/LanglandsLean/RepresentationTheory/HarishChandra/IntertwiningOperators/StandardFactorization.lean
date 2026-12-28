import LanglandsLean.RepresentationTheory.HarishChandra.Integrals.ParabolicIntegrals
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ReducedFactors

/-! # Standard operators along length-additive products

For a fixed initial datum (σ,ν) write V w for the module at (wσ,wν).
The arrow A u v goes from V u to V v, so the group element acting at
that step is v u⁻¹. The realizations F use transport to the common Levi.
-/

noncomputable section

open RootPairing TauCeti MeasureTheory Representation

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

private theorem inversion_subset_append (l r : List b.support)
    (h : (inversions P b (wordProd P b (l ++ r))).ncard = (l ++ r).length) :
    inversions P b (wordProd P b r) ⊆ inversions P b (wordProd P b (l ++ r)) := by
  induction l with
  | nil => exact Set.Subset.rfl
  | cons i l ih =>
    obtain ⟨ht, hp⟩ := reduced_cons_tail_and_positive P b i (l ++ r) h
    exact Set.Subset.trans (ih ht)
      (inversions_subset_left_simple_ascent P b (wordProd P b (l ++ r)) i hp)

/-- Left multiplication in a length-additive product preserves each inversion of the right factor.

Blueprint: unitary_shimura.standard_factorization
-/
theorem inversion_subset_of_length_additive (w u : P.weylGroup)
    (h : (inversions P b (w * u)).ncard =
      (inversions P b w).ncard + (inversions P b u).ncard) :
    inversions P b u ⊆ inversions P b (w * u) := by
  obtain ⟨l, hl, el⟩ := exists_word_length_eq_inversion_count P b w
  obtain ⟨r, hr, er⟩ := exists_word_length_eq_inversion_count P b u
  have e : wordProd P b (l ++ r) = w * u := by rw [wordProd_append, hl, hr]
  rw [← e, ← hr]
  apply inversion_subset_append
  rw [e, h, List.length_append, el, er]

variable {D G Λ : Type*} [Monoid D] [Group G] [MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableSingletonClass G]
  {V : P.weylGroup → Type*} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]
  {π : ∀ w, Representation ℂ D (V w)}
  (A : ∀ u v, (π u).IntertwiningMap (π v))

/-- The ordered composition. The rightmost simple reflection acts first,
and the source of each following arrow is the preceding transformed module.

Blueprint: unitary_shimura.standard_factorization
-/
def word : ∀ l : List b.support, (π 1).IntertwiningMap (π (wordProd P b l))
  | [] => IntertwiningMap.id _
  | i :: l => (A (wordProd P b l) (wordProd P b (i :: l))).comp (word l)

variable (F : ∀ w, V w → G → Λ → ℂ) (μ : P.weylGroup → P.weylGroup → Measure G)
  [∀ u v, SFinite (μ u v)] (hi : ∀ w, Function.Injective (F w))
  (ha : ∀ u v, inversions P b u ⊆ inversions P b v →
    StandardIntegral (F u) (F v) (μ u v) (A u v))
  (hm : ∀ u v, inversions P b u ⊆ inversions P b v →
    ((μ u v).prod (μ 1 u)).map (fun p : G × G ↦ p.2 * p.1) = μ 1 v)
  (h₁ : μ 1 1 = Measure.dirac 1)

include hi ha hm

omit [MeasurableSingletonClass G] in
/-- Two length-additive factors give the operator of their product.

Blueprint: unitary_shimura.standard_factorization
-/
theorem length_additive (w u : P.weylGroup)
    (h : (inversions P b (w * u)).ncard =
      (inversions P b w).ncard + (inversions P b u).ncard) :
    A 1 (w * u) = (A u (w * u)).comp (A 1 u) := by
  have hs := inversion_subset_of_length_additive P b w u h
  exact comp (ha 1 u (by simp)) (ha u _ hs) (ha 1 _ (by simp)) (hi _) (hm u _ hs)

include h₁

/-- Factorization of the actual simultaneous morphism for every reduced word.

Blueprint: unitary_shimura.standard_factorization
-/
theorem reduced (l : List b.support)
    (h : (inversions P b (wordProd P b l)).ncard = l.length) :
    A 1 (wordProd P b l) = word P b A l := by
  induction l with
  | nil =>
    have h0 := ha 1 1 Set.Subset.rfl
    rw [h₁] at h0
    exact identity h0 (hi 1)
  | cons i l ih =>
    obtain ⟨ht, hp⟩ := reduced_cons_tail_and_positive P b i l h
    have hs := inversions_subset_left_simple_ascent P b (wordProd P b l) i hp
    rw [word, ← ih ht]
    exact comp (ha 1 _ (by simp)) (ha _ _ hs) (ha 1 _ (by simp)) (hi _) (hm _ _ hs)

/-- Any two reduced expressions with the same Weyl product give the same
operator after identifying the equal target indices.

Blueprint: unitary_shimura.standard_factorization
-/
theorem independent (l r : List b.support)
    (hl : (inversions P b (wordProd P b l)).ncard = l.length)
    (hr : (inversions P b (wordProd P b r)).ncard = r.length)
    (e : wordProd P b l = wordProd P b r) :
    HEq (word P b A l) (word P b A r) := by
  rw [← reduced P b A F μ hi ha hm h₁ l hl, ← reduced P b A F μ hi ha hm h₁ r hr]
  rw [e]

end Langlands.RealCoveringGroups.StandardIntegral
