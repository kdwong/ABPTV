import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicStrings
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardFactorization

/-! # Cancellation for coherently normalized operators at regular parameters -/

noncomputable section

open RootPairing TauCeti MeasureTheory Representation

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {D : Type*} [Monoid D]

section Chambers

variable {I L : Type*} {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {π : ∀ i, Representation ℂ D (V i)}
  (R : ∀ i j, (π i).IntertwiningMap (π j))

private theorem step (p u v : I) (C : I → Set L)
    (hc : C u ⊆ C v ∨ C v ⊆ C u)
    (h : ∀ a b, C a ⊆ C b → R p b = (R a b).comp (R p a))
    (hi : (R u v).comp (R v u) = IntertwiningMap.id (π v)) :
    R p v = (R u v).comp (R p u) := by
  rcases hc with huv | hvu
  · exact h u v huv
  rw [h v u hvu]
  exact DFunLike.ext _ _ fun x ↦ (DFunLike.congr_fun hi (R p v x)).symm

/-- Adjacent cancellation and the increasing interval identity imply
the cocycle law along an arbitrary gallery.

Blueprint: unitary_shimura.normalized_factorization
-/
theorem cocycle (C : I → I → Set L) (adj : I → I → Prop)
    (hc : ∀ p u v, adj u v → C p u ⊆ C p v ∨ C p v ⊆ C p u)
    (h : ∀ p u v, C p u ⊆ C p v → R p v = (R u v).comp (R p u))
    (h₁ : ∀ p, R p p = IntertwiningMap.id (π p))
    (hi : ∀ u v, adj u v → (R u v).comp (R v u) = IntertwiningMap.id (π v))
    (p q v : I) (hpath : Relation.ReflTransGen adj q v) :
    R p v = (R q v).comp (R p q) := by
  induction hpath with
  | refl => rw [h₁]; exact DFunLike.ext _ _ fun x ↦ rfl
  | @tail u v _ huv ih =>
    have hs (a : I) := step R a u v (C a) (hc a u v huv) (h a) (hi u v huv)
    rw [hs p, hs q, ih]
    exact DFunLike.ext _ _ fun x ↦ rfl

end Chambers

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

private theorem comparable (w : P.weylGroup) (i : b.support) :
    inversions P b w ⊆ inversions P b (RootPairing.weylGroup.ofIdx P i * w) ∨
      inversions P b (RootPairing.weylGroup.ofIdx P i * w) ⊆ inversions P b w := by
  by_cases hp : b.IsPos (P.weylGroupToPerm w⁻¹ i)
  · exact Or.inl (inversions_subset_left_simple_ascent P b w i hp)
  have hi : (i : ι) ∈ inversions P b w⁻¹ := ⟨b.isPos_of_mem_support i.property, hp⟩
  have hd := ncard_inversions_mul_ofIdx_of_mem P w⁻¹ b i.property hi
  let v := RootPairing.weylGroup.ofIdx P i * w
  have hv : v⁻¹ = w⁻¹ * RootPairing.weylGroup.ofIdx P i := by simp [v]
  rw [← hv, inversion_count_inv_eq, inversion_count_inv_eq] at hd
  have he : RootPairing.weylGroup.ofIdx P i * v = w := by
    rw [show v = _ * w from rfl, ← mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, one_mul]
  obtain ⟨l, hl, hn⟩ := exists_word_length_eq_inversion_count P b v
  have hlen : (inversions P b (wordProd P b (i :: l))).ncard = (i :: l).length := by
    rw [wordProd_cons, hl, he, List.length_cons, hn, hd]
  have hpos := (reduced_cons_tail_and_positive P b i l hlen).2
  have hs := inversions_subset_left_simple_ascent P b (wordProd P b l) i hpos
  rw [hl, he] at hs
  exact Or.inr hs

variable {V : P.weylGroup → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {π : ∀ i, Representation ℂ D (V i)}
  (R : ∀ i j, (π i).IntertwiningMap (π j))

/-- Every word gives the normalized operator, provided the rank-one
inverses are defined and the factors satisfy the increasing interval formula.

Blueprint: unitary_shimura.normalized_factorization
-/
theorem normalized_word
    (h : ∀ u v, inversions P b u ⊆ inversions P b v → R 1 v = (R u v).comp (R 1 u))
    (h₁ : R 1 1 = IntertwiningMap.id (π 1))
    (hi : ∀ u (i : b.support), let v := RootPairing.weylGroup.ofIdx P i * u
      (R u v).comp (R v u) = IntertwiningMap.id (π v))
    (l : List b.support) : R 1 (wordProd P b l) = word P b R l := by
  induction l with
  | nil => exact h₁
  | cons i l ih =>
    rw [word, ← ih]
    exact step R 1 _ _ (inversions P b) (comparable P b (wordProd P b l) i) h (hi _ i)

/-- On increasing intervals it suffices to know integral formulas and
multiplicative scalar factors. The inverse in the opposite direction
is a separate rank-one hypothesis.

Blueprint: unitary_shimura.normalized_factorization
-/
theorem normalized_of_integrals {G Λ : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableSingletonClass G]
    (A : ∀ i j, (π i).IntertwiningMap (π j))
    (F : ∀ w, V w → G → Λ → ℂ) (μ : P.weylGroup → P.weylGroup → Measure G)
    [∀ u v, SFinite (μ u v)] (hf : ∀ w, Function.Injective (F w))
    (ha : ∀ u v, inversions P b u ⊆ inversions P b v →
      StandardIntegral (F u) (F v) (μ u v) (A u v))
    (hm : ∀ u v, inversions P b u ⊆ inversions P b v →
      ((μ u v).prod (μ 1 u)).map (fun p : G × G ↦ p.2 * p.1) = μ 1 v)
    (hμ : μ 1 1 = Measure.dirac 1)
    (c : P.weylGroup → P.weylGroup → ℂ) (h₁ : c 1 1 = 1)
    (hc : ∀ u v, inversions P b u ⊆ inversions P b v → c 1 v = c u v * c 1 u)
    (hr : ∀ u v, inversions P b u ⊆ inversions P b v → R u v = c u v • A u v)
    (hi : ∀ u (i : b.support), let v := RootPairing.weylGroup.ofIdx P i * u
      (R u v).comp (R v u) = IntertwiningMap.id (π v))
    (l : List b.support) : R 1 (wordProd P b l) = word P b R l := by
  have h0 (u : P.weylGroup) : inversions P b 1 ⊆ inversions P b u := by simp
  refine normalized_word P b R ?_ ?_ hi l
  · intro u v huv
    rw [hr _ _ (h0 v), hr _ _ huv, hr _ _ (h0 u)]
    exact rescale_comp (comp (ha _ _ (h0 u)) (ha _ _ huv) (ha _ _ (h0 v)) (hf v) (hm u v huv))
      (hc u v huv)
  · have hh := ha _ _ (h0 1)
    rw [hμ] at hh
    rw [hr _ _ (h0 1), h₁, one_smul]
    exact identity hh (hf _)

end Langlands.RealCoveringGroups.StandardIntegral
