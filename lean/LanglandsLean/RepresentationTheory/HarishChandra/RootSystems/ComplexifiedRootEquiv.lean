import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ComplexCartanRootSpaces

/-!
# Roots and coroots of a complexified split Cartan

The complex roots correspond to the real roots by evaluation on
the real tensors. The canonical coroots correspond under the same
inclusion by complexifying the rank-one triples.
-/

noncomputable section

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
  [FiniteDimensional ℝ L] [IsKilling ℝ L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- Complexification of a real split Cartan preserves its roots and coroots.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_rootEquiv_complexifiedSplitCartan
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L] :
    let h := complexifiedLieSubalgebra a
    let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    ∃ e : a.root ≃ h.root,
      (∀ (α : a.root) (X : a) (Z : h),
        (Z : ℂ ⊗[ℝ] L) = 1 ⊗ₜ[ℝ] (X : L) → (e α).1 Z = (α.1 X : ℂ)) ∧
      ∀ α : a.root, ((IsKilling.coroot (e α).1 : h) : ℂ ⊗[ℝ] L) =
        (1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot α.1 : a) : L) := by
  classical
  intro h
  let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  have hreal (α : a.root) : ∃ β : h.root,
      (∀ (X : a) (Z : h), (Z : ℂ ⊗[ℝ] L) = 1 ⊗ₜ[ℝ] (X : L) → β.1 Z = (α.1 X : ℂ)) ∧
      ((IsKilling.coroot β.1 : h) : ℂ ⊗[ℝ] L) =
        (1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot α.1 : a) : L) := by
    have hα := a.isNonZero_coe_root α
    obtain ⟨T, E, F, ht, hE, hF⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
    have ht' : IsSl2Triple ((IsKilling.coroot α.1 : a) : L) E F :=
      ht.h_eq_coroot hα hE hF ▸ ht
    obtain ⟨β, hv, _, _, hc, _⟩ := exists_complexified_root_of_sl2Triple a α E F hE hF ht'
    refine ⟨β, ?_, hc⟩
    intro X Z hZ
    exact (congrArg (fun W : h ↦ β.1 W) (Subtype.ext hZ)).trans (hv X (hZ ▸ Z.property))
  choose f hf hc using hreal
  have hinj : Function.Injective f := by
    intro α β he
    apply Subtype.ext
    apply Weight.ext
    intro X
    let Z : h := ⟨1 ⊗ₜ[ℝ] (X : L), 1 ⊗ₜ[ℝ] X, rfl⟩
    apply Complex.ofReal_injective
    rw [← hf α X Z rfl, he, hf β X Z rfl]
  have hsurj : Function.Surjective f := by
    intro β
    obtain ⟨α, hα⟩ := exists_real_root_on_complexified_cartan a β
    refine ⟨α, Subtype.ext ?_⟩
    let l : Module.Dual ℂ h := (f α).1
    let m : Module.Dual ℂ h := β.1
    have he : l - m = 0 := by
      apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul a
      intro X hX
      change (f α).1 ⟨_, hX⟩ - β.1 ⟨_, hX⟩ = 0
      rw [hf α X ⟨_, hX⟩ rfl, hα X hX, sub_self]
    apply Weight.ext
    exact fun X ↦ DFunLike.congr_fun (sub_eq_zero.mp he) X
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf, hc⟩

end Langlands.RealCoveringGroups
