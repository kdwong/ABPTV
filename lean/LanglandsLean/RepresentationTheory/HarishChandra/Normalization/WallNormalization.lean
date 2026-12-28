import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.NormalizedFactorization

/-! # Scalar factors on separating hyperplanes -/

noncomputable section

open RootPairing TauCeti MeasureTheory Representation

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι : Type*} [DecidableEq ι] (c : ι → ℂ)

/-- The product of the scalar factors belonging to newly crossed walls.

Blueprint: unitary_shimura.wall_normalization
-/
def wallFactor (U V : Finset ι) : ℂ := ∏ i ∈ V \ U, c i

/-- The disjoint differences in an increasing chain multiply the factors.

Blueprint: unitary_shimura.wall_normalization
-/
theorem wallFactor_mul {U V W : Finset ι} (h : U ⊆ V) (k : V ⊆ W) :
    wallFactor c U W = wallFactor c V W * wallFactor c U V := by
  have he : (W \ U) \ (V \ U) = W \ V := by
    ext i
    simp only [Finset.mem_sdiff]
    exact ⟨fun h' ↦ ⟨h'.1.1, fun hv ↦ h'.2 ⟨hv, h'.1.2⟩⟩,
      fun h' ↦ ⟨⟨h'.1, fun hu ↦ h'.2 (h hu)⟩, fun hv ↦ h'.2 hv.1⟩⟩
  have hs : V \ U ⊆ W \ U := fun _ h ↦ Finset.mem_sdiff.mpr
    ⟨k (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
  unfold wallFactor
  rw [← he, Finset.prod_sdiff hs]

variable {D : Type*} [Monoid D]

section Chambers

variable {I : Type*} {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {π : ∀ i, Representation ℂ D (V i)}

/-- Along a minimal gallery no inverse hypothesis is needed.

Blueprint: unitary_shimura.wall_normalization
-/
theorem normalized_string (S : I → Finset ι)
    (A R : ∀ i j, (π i).IntertwiningMap (π j)) (P : ℕ → I)
    (ha : ∀ i j, S i ⊆ S j → A (P 0) j = (A i j).comp (A (P 0) i))
    (h₁ : A (P 0) (P 0) = IntertwiningMap.id (π (P 0)))
    (hr : ∀ i j, S i ⊆ S j → R i j = wallFactor c (S i) (S j) • A i j)
    (n : ℕ) (h₀ : S (P 0) = ∅)
    (hs : ∀ i < n, (S (P (i+1)) \ S (P i)).card ≤ 1) (hl : (S (P n)).card = n) :
    R (P 0) (P n) = string R P n := by
  have he (i : I) : S (P 0) ⊆ S i := by simp [h₀]
  induction n with
  | zero => simp only [string, hr _ _ (he _), h₁, wallFactor, Finset.sdiff_self,
      Finset.prod_empty, one_smul]
  | succ n ih =>
    obtain ⟨hh, hn⟩ := nested_of_minimal (fun i ↦ S (P i)) (n+1) h₀ hs hl
    have hp := hn n (Nat.lt_succ_self n)
    rw [string, ← ih (fun i h ↦ hs i (Nat.lt_succ_of_lt h)) (hh n (Nat.le_succ n))]
    rw [hr _ _ (he _), hr _ _ hp, hr _ _ (he _)]
    exact rescale_comp (ha _ _ hp) (wallFactor_mul c (he _) hp)

end Chambers

variable {X Y : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  {V : P.weylGroup → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {π : ∀ i, Representation ℂ D (V i)}

set_option quotPrecheck false
local notation "S₀" => (fun w ↦ (inversions P b w).toFinite.toFinset)

/-- The increasing interval law is automatic for the product of the
factors at the inversion roots. Adjacent cancellation gives all words.

Blueprint: unitary_shimura.wall_normalization
-/
theorem normalized_reflections {G Λ : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableSingletonClass G]
    (A R : ∀ i j, (π i).IntertwiningMap (π j))
    (F : ∀ w, V w → G → Λ → ℂ) (μ : P.weylGroup → P.weylGroup → Measure G)
    [∀ u v, SFinite (μ u v)] (hf : ∀ w, Function.Injective (F w))
    (ha : ∀ u v, inversions P b u ⊆ inversions P b v →
      StandardIntegral (F u) (F v) (μ u v) (A u v))
    (hm : ∀ u v, inversions P b u ⊆ inversions P b v →
      ((μ u v).prod (μ 1 u)).map (fun p : G × G ↦ p.2 * p.1) = μ 1 v)
    (hμ : μ 1 1 = Measure.dirac 1)
    (hr : ∀ u v, inversions P b u ⊆ inversions P b v →
      R u v = wallFactor c (S₀ u) (S₀ v) • A u v)
    (hi : ∀ u (i : b.support), let v := RootPairing.weylGroup.ofIdx P i * u
      (R u v).comp (R v u) = IntertwiningMap.id (π v))
    (l : List b.support) : R 1 (wordProd P b l) = word P b R l := by
  refine normalized_of_integrals P b R A F μ hf ha hm hμ
    (fun u v ↦ wallFactor c (S₀ u) (S₀ v)) (by simp [wallFactor]) ?_ hr hi l
  intro u v huv
  apply wallFactor_mul
  · intro i h
    simp at h
  · intro i h
    simp only [Set.Finite.mem_toFinset] at h ⊢
    exact huv h

end Langlands.RealCoveringGroups.StandardIntegral
