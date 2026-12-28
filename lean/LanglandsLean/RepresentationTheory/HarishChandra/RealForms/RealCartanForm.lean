import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CartanKillingLengths

/-! # Reality of the Cartan trace form -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.HarishChandra.Jacquet

variable {s : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Reality of both families of root values implies reality of their trace pairing.

Blueprint: harish_chandra.real_cartan_form
-/
theorem real_cartan_form (X Y : t)
    (hx : ∀ β : t.root, ∃ r : ℝ, β.val X = (r : ℂ))
    (hy : ∀ β : t.root, ∃ r : ℝ, β.val Y = (r : ℂ)) :
    ∃ r : ℝ, traceForm ℂ t s X Y = (r : ℂ) := by
  choose a ha using hx
  choose b hb using hy
  refine ⟨∑ β : t.root, a β * b β,?_⟩
  rw [← restrict_killingForm,IsKilling.restrict_killingForm_eq_sum,
    LinearMap.sum_apply,LinearMap.sum_apply,← Finset.sum_attach,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  change β.val X * β.val Y = (↑(a β * b β) : ℂ)
  rw [ha β,hb β,Complex.ofReal_mul]

end Langlands.HarishChandra.Jacquet
