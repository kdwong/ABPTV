import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularValues

/-! # Cancellation modulo a principal ideal at a point -/

noncomputable section

namespace Langlands.HarishChandra

variable {Ω : Type*} (R : Subalgebra ℂ (Ω → ℂ)) (x : Ω) (p d : Ω → ℂ)

/-- Multiplication by the polynomial d can be cancelled modulo p
after clearing a denominator nonzero at x.

Blueprint: harish_chandra.preserves_divisibility
-/
def PreservesDivisibility : Prop :=
  d ∈ R ∧ ∀ f ∈ R, ∀ g ∈ R, (∀ z, d z * f z = p z * g z) →
    ∃ a ∈ R, ∃ b ∈ R, a x ≠ 0 ∧ ∀ z, a z * f z = p z * b z

namespace PreservesDivisibility

variable {R x p d} {e : Ω → ℂ}

/-- Units of the local ring can be cancelled.

Blueprint: harish_chandra.preserves_divisibility
-/
theorem of_ne (hd : d ∈ R) (hn : d x ≠ 0) : PreservesDivisibility R x p d :=
  ⟨hd,fun _ _ g hg he ↦ ⟨d,hd,g,hg,hn,he⟩⟩

/-- Cancellation of a product.

Blueprint: harish_chandra.preserves_divisibility
-/
theorem mul (h : PreservesDivisibility R x p d) (k : PreservesDivisibility R x p e) :
    PreservesDivisibility R x p (d * e) := by
  refine ⟨R.mul_mem h.1 k.1,fun f hf g hg he ↦ ?_⟩
  obtain ⟨a,ha,b,hb,hn,ht⟩ := h.2 (e * f) (R.mul_mem k.1 hf) g hg fun z ↦
    (mul_assoc _ _ _).symm.trans (he z)
  obtain ⟨r,hr,s,hs,hm,hu⟩ := k.2 (a * f) (R.mul_mem ha hf) b hb fun z ↦
    (mul_left_comm _ _ _).trans (ht z)
  exact ⟨r*a,R.mul_mem hr ha,s,hs,mul_ne_zero hm hn,fun z ↦
    (mul_assoc _ _ _).trans (hu z)⟩

/-- Cancellation of a power.

Blueprint: harish_chandra.preserves_divisibility
-/
theorem pow (h : PreservesDivisibility R x p d) (n : ℕ) :
    PreservesDivisibility R x p (d ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact of_ne R.one_mem one_ne_zero
  | succ n ih => rw [pow_succ]; exact ih.mul h

/-- Replacement by an equal function.

Blueprint: harish_chandra.preserves_divisibility
-/
theorem congr (h : PreservesDivisibility R x p d) (he : ∀ z, d z = e z) :
    PreservesDivisibility R x p e :=
  (funext he : d = e) ▸ h

end PreservesDivisibility

end Langlands.HarishChandra
