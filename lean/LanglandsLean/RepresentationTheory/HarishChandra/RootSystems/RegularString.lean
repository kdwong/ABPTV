import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicBlocks
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardSystem

/-! # Regular factors with independently chosen scalars -/

noncomputable section

open Module Representation

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
  {K V g : Type*} [Group K] [AddCommGroup V] [Module ℂ V] [LieRing g] [LieAlgebra ℂ g]
  {ρ : Representation ℂ K V} {I J : Type*} {C : I → Finset J} {x w : Ω}
  {π : I → Ω → g →ₗ⁅ℂ⁆ End ℂ V}
  {D : ∀ i j, Hom ρ (π i x) ρ (π j x)}
  (h : IsStandardSystem ρ π C w x D)
  (B : ∀ i j, Hom ρ (π i x) ρ (π j x)) (Q : ℕ → I) (n : ℕ)
  (hs : ∀ i < n, C (Q i) ⊆ C (Q (i+1)))
  (hb : ∀ i < n, B (Q i) (Q (i+1)) ≠ 0 ∧
    IsRegularAlong w x (π (Q i)) (π (Q (i+1))) (B (Q i) (Q (i+1))))

include h hs hb

set_option maxHeartbeats 1600000 in
/-- Nonzero regular factors give a unique nonzero scalar multiple of the normalized value.

Blueprint: unitary_shimura.regular_string
-/
theorem regular_string :
    string B Q n ≠ 0 ∧ ∃! c : ℂ, c ≠ 0 ∧ string B Q n = c • D (Q 0) (Q n) := by
  have hq (m) (hm : m ≤ n) : C (Q 0) ⊆ C (Q m) := by
    induction m with
    | zero => exact Finset.Subset.refl _
    | succ i ih => exact (ih (Nat.le_of_succ_le hm)).trans (hs i hm)
  have he (m) (hm : m ≤ n) : ∃ c : ℂ, c ≠ 0 ∧ string B Q m = c • D (Q 0) (Q m) := by
    induction m with
    | zero => exact ⟨1,one_ne_zero,by rw [string,h.identity,one_smul]⟩
    | succ i ih =>
      obtain ⟨c,hc,hc'⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨hu,hr⟩ := hb i hm
      obtain ⟨d,hd,_⟩ := (h.regular _ _ (hs i hm)).2.2 _ hr
      have hn : d ≠ 0 := by
        rintro rfl
        exact hu (hd.trans (zero_smul _ _))
      refine ⟨d*c,mul_ne_zero hn hc,?_⟩
      rw [string,h.product _ _ _ (hq i (Nat.le_of_succ_le hm)) (hs i hm),
        hd,hc',IntertwiningMap.smul_comp,IntertwiningMap.comp_smul,mul_smul]
  obtain ⟨c,hc,hc'⟩ := he n le_rfl
  have hn := (h.regular _ _ (hq n le_rfl)).1
  exact ⟨hc'.symm ▸ smul_ne_zero hc hn,c,⟨hc,hc'⟩,fun d hd ↦
    smul_left_injective ℂ hn (hd.2.symm.trans hc')⟩

/-- The unnormalized product has the same kernel and image.

Blueprint: unitary_shimura.regular_string
-/
theorem regular_string_image :
    (string B Q n).ker _ _ = (D (Q 0) (Q n)).ker _ _ ∧
    (string B Q n).range _ _ = (D (Q 0) (Q n)).range _ _ := by
  obtain ⟨_,c,⟨hc,he⟩,_⟩ := regular_string h B Q n hs hb
  rw [he]
  constructor
  · ext v
    change c • D (Q 0) (Q n) v = 0 ↔ D (Q 0) (Q n) v = 0
    rw [smul_eq_zero,or_iff_right hc]
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨c • u,map_smul _ _ _⟩
  rintro ⟨u,rfl⟩
  refine ⟨c⁻¹ • u,?_⟩
  change c • D (Q 0) (Q n) (c⁻¹ • u) = D (Q 0) (Q n) u
  rw [map_smul,smul_inv_smul₀ hc]

end Langlands.RealCoveringGroups.StandardIntegral
