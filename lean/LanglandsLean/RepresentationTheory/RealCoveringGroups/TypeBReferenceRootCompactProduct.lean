import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBCompactProductCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRootLengthCoordinates

/-! The compact product determined by the three reference roots
and the monodromy of the original normalized rotations. -/

noncomputable section

open Matrix Module RootPairing RealCoveringGroup
open Langlands.RootData
open scoped Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {L R E K I V N : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [ConnectedSpace L] [T2Space L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [ConnectedSpace R] [T2Space R]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [PathConnectedSpace E] [T2Space E]
  [Group K] [Fintype I] [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]

local notation "SO[" J "]" => Matrix.specialOrthogonalGroup J ℝ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The two paired reference rotations have nontrivial monodromy,
and the short reference rotation identifies the left scalar. -/
theorem exists_typeB_coverCompact_product_from_reference_roots {m : ℕ} (hm : 1 ≤ m)
    {U : Type*} [Fintype U] [DecidableEq U]
    (CL : AlgebraicDoubleCover SO[Unit ⊕ Fin (m + 1)] L)
    (CR : AlgebraicDoubleCover SO[Fin (m + 1)] R)
    (hL : IsCoveringMap (CL.proj : L → _)) (hR : IsCoveringMap (CR.proj : R → _))
    (p : E →* (SO[Unit ⊕ Fin (m + 1)] × SO[Fin (m + 1)]))
    (hp : IsCoveringMap (p : E → _)) (hps : Function.Surjective p)
    (q : E →* K) (z : E) (hz : z ≠ 1) (hz₂ : z * z = 1) (hqz : q z = 1)
    (P : RootPairing I ℝ V N) [P.IsRootSystem] [P.IsCrystallographic]
    (e : Basis (Fin (m + 1)) ℝ V) (hroots : Set.range P.root = rootSetB e)
    (γ : I → ℝ → E) (hc : ∀ a, Continuous (γ a)) (h₀ : ∀ a, γ a 0 = 1)
    (ha : ∀ a x y, γ a (x + y) = γ a x * γ a y)
    (hper : ∀ a,
      let M := ∀ b : I, (P.posRootForm ℤ).rootLength b ≤ (P.posRootForm ℤ).rootLength a
      (M → γ a (2 * Real.pi) = z) ∧ (¬ M → γ a (2 * Real.pi) = 1))
    (a₀ : I) (i₀ : Fin (m + 1)) (ha₀ : P.root a₀ = e i₀)
    (hshort : q (γ a₀ Real.pi) ≠ 1)
    (e₁ e₀ : Fin 2 ⊕ (Unit ⊕ U) ≃ Unit ⊕ Fin (m + 1))
    (f : Fin 2 ⊕ U ≃ Fin (m + 1))
    (hproj₀ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ t, p (γ a₀ t) = (typeACompactPlaneRotation e₀ (2 * (s * t)), 1))
    (hproj : ∀ d : ℝ, d = 1 ∨ d = -1 → ∃ a : I,
      (∃ (i j : Fin (m + 1)), i ≠ j ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        P.root a = e i + s • e j) ∧
      ∃ u : ℝ, (u = 1 ∨ u = -1) ∧
        ∀ t, p (γ a t) = (typeACompactPlaneRotation e₁ (u * t),
          typeACompactPlaneRotation f (d * (u * t)))) :
    ∃ E₀ : (L × R) ≃ₜ* E,
      (∀ x, p (E₀ x) = (CL.proj x.1, CR.proj x.2)) ∧
      E₀ (CL.z, 1) = γ a₀ Real.pi ∧ E₀ (CL.z, CR.z) = z := by
  obtain ⟨u₀, hu₀, v₀⟩ := hproj₀
  obtain ⟨a₁, hb₁, u₁, hu₁, v₁⟩ := hproj 1 (Or.inl rfl)
  obtain ⟨a₂, hb₂, u₂, hu₂, v₂⟩ := hproj (-1) (Or.inr rfl)
  have hmax (a : I) (h : ∃ (i j : Fin (m + 1)), i ≠ j ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ P.root a = e i + s • e j) :
      ∀ b : I, (P.posRootForm ℤ).rootLength b ≤ (P.posRootForm ℤ).rootLength a := by
    obtain ⟨i, j, hij, s, hs, he⟩ := h
    apply (typeB_rootLength_maximal_iff_of_rootSetB (by omega) P e hroots a).mpr
    exact ⟨i, j, hij, 1, s, Or.inl rfl, hs, by simpa only [one_smul] using he⟩
  exact exists_typeB_coverCompact_product_of_paired_turns hm CL CR hL hR p hp hps q z hz hz₂ hqz
    e₁ e₀ f (γ a₀) (γ a₁) (γ a₂) (hc a₀) (hc a₁) (hc a₂)
    (h₀ a₀) (h₀ a₁) (h₀ a₂) (ha a₀) (ha a₁) (ha a₂)
    u₀ u₁ u₂ hu₀ hu₁ hu₂ v₀
    (fun t ↦ by simpa only [one_mul] using v₁ t)
    (fun t ↦ by simpa only [neg_one_mul] using v₂ t)
    hshort ((hper a₀).2 (typeB_coordinate_root_not_maximal (by omega) P e hroots a₀ i₀ ha₀))
    ((hper a₁).1 (hmax a₁ hb₁)) ((hper a₂).1 (hmax a₂ hb₂))

end Langlands.RealCoveringGroups
