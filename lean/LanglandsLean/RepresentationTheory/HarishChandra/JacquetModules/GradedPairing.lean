import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CompletedGrading
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CompletionExponents

/-! # The ordinary spectral consequence of a Jacquet pairing -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {A : End ℂ V} {M : Set (End ℂ V)} {B : End ℂ W} {N : Set (End ℂ W)}
  (ha : ∀ n, power M n ≤ (power M n).comap A)
  (hb : ∀ n, power N n ≤ (power N n).comap B)

/-- A pairing on locally finite vectors, nondegenerate on the left.
The minus sign of infinitesimal invariance is included in the choice
of the two opposite grading elements.

Blueprint: harish_chandra.graded_pairing
-/
def GradedPairing : Prop :=
  ∃ L : finiteJacquet ha →ₗ[ℂ] Dual ℂ (finiteJacquet hb), Function.Injective L ∧
    ∀ x y, L (finiteGrading (completedGrading ha) x) y =
      L x (finiteGrading (completedGrading hb) y)

variable {ha hb} (h : GradedPairing ha hb) {χ : ℂ}

set_option maxHeartbeats 750000

private theorem transfer_eigenvector (S : End ℂ V) (T : End ℂ W)
    (L : finiteFor S →ₗ[ℂ] Dual ℂ (finiteFor T)) (hi : Function.Injective L)
    (hl : ∀ x y, L (finiteGrading S x) y = L x (finiteGrading T y))
    {x : V} (he : S x = χ • x) (hne : x ≠ 0) :
    ∃ y, T y = χ • y ∧ y ≠ 0 := by
  let v : finiteFor S := ⟨x,eigenvector_finiteFor S he⟩
  have hv : L v ≠ 0 := by
    intro hz
    have h₀ : v = 0 := hi (hz.trans (map_zero L).symm)
    exact hne (congrArg Subtype.val h₀)
  have h₁ : finiteGrading S v = χ • v := Subtype.ext he
  have h₂ (y : finiteFor T) : L v (finiteGrading T y) = χ • L v y := by
    rw [← hl,h₁,map_smul,LinearMap.smul_apply]
  obtain ⟨y,hy,h₃⟩ := eigenvector_of_eigenform (finiteGrading T)
    (polynomial_finiteGrading T) (L v) hv h₂
  exact ⟨y.val,congrArg Subtype.val h₃,fun hz ↦ hy (Subtype.ext hz)⟩

include h

/-- Every weight on the left is a weight on the right.

Blueprint: harish_chandra.graded_pairing
-/
theorem GradedPairing.weight {x : completion M} (hx : x ∈ weightSpace ha χ)
    (hne : x ≠ 0) : ∃ y ∈ weightSpace hb χ, y ≠ 0 := by
  obtain ⟨L,hi,hl⟩ := h
  obtain ⟨y,hy,hn⟩ := transfer_eigenvector (completedGrading ha) (completedGrading hb)
    L hi hl ((weightSpace_iff ha).mp hx) hne
  exact ⟨y,(weightSpace_iff hb).mpr hy,hn⟩

/-- The only use of the pairing is an implication for ordinary
coinvariant exponents. No functoriality or choice of scale is required.

Blueprint: harish_chandra.graded_pairing
-/
theorem GradedPairing.ordinary {S T : Finset ℝ}
    (hM : ∀ Y ∈ M, ∃ c ∈ S, ∀ v, A (Y v) - Y (A v) = (c : ℂ) • Y v)
    (hS : ∀ c ∈ S, 0 < c)
    (hp : ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ v, aeval A p v ∈ power M 1)
    (hN : ∀ Y ∈ N, ∃ c ∈ T, ∀ v, B (Y v) - Y (B v) = (c : ℂ) • Y v)
    (hT : ∀ c ∈ T, 0 < c)
    (hq : ∃ q : Polynomial ℂ, q ≠ 0 ∧ ∀ v, aeval B q v ∈ power N 1)
    (f : Dual ℂ V) (hf : f ≠ 0) (hu : ∀ v ∈ power M 1, f v = 0)
    (he : ∀ v, f (A v) = χ • f v) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ g : Dual ℂ W, g ≠ 0 ∧ (∀ w ∈ power N 1, g w = 0) ∧
      ∀ w, g (B w) = (χ - t) • g w := by
  apply (ray_iff_completion hb hN hT hq).mpr
  obtain ⟨t,ht,x,hx,hne⟩ := lower_weight_of_eigenform ha hM hS hp f hf hu he
  exact ⟨t,ht,h.weight hx hne⟩

end Langlands.HarishChandra.Jacquet
