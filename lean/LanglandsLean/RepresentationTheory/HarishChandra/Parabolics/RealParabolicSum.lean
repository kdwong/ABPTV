import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RealHalfTrace
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealConjugation
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealLinearSum

/-! # The real sum and the normalizing character from a real grading -/

noncomputable section

open scoped TensorProduct

namespace Langlands.HarishChandra

/-- A complex-linear map preserving real directions commutes with conjugation.

Blueprint: harish_chandra.real_parabolic_sum
-/
theorem real_inclusion {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (i : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] W))
    (h : ∀ X ∈ Set.range (fun v : V ↦ (1 : ℂ) ⊗ₜ[ℝ] v),
      i X ∈ Set.range fun w : W ↦ (1 : ℂ) ⊗ₜ[ℝ] w) (X) :
    realConjugation W (i X) = i (realConjugation V X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul c v =>
    have hv := (realConjugation_fixed _).mpr (h _ ⟨v,rfl⟩)
    rw [TensorProduct.tmul_eq_smul_one_tmul,map_smul,map_smulₛₗ,map_smulₛₗ,map_smul,hv,
      realConjugation_tmul,map_one]

end Langlands.HarishChandra

open Langlands.RealCoveringGroups LieAlgebra Module
open scoped ComplexConjugate TensorProduct

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℝ l] [LieRing g] [LieAlgebra ℝ g]
  {Q : HarishChandraPair H (ℂ ⊗[ℝ] l)} {P : HarishChandraPair K (ℂ ⊗[ℝ] g)}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q}
  {a : ℂ ⊗[ℝ] l} {J : Type*} [Fintype J] {Z : J → P.group.Lie}

set_option quotPrecheck false
local notation "U₀" => (Set.range fun X : g ↦ (1 : ℂ) ⊗ₜ[ℝ] X)
local notation "R₀" => (Set.range fun X : l ↦ (1 : ℂ) ⊗ₜ[ℝ] X)
local notation "Y₀" => {X | A.j X ∈ U₀}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1900000 in
/-- All real parabolic hypotheses for the Hermitian duality follow from a
real grading, a real Levi inclusion and real compact directions.

Blueprint: harish_chandra.real_parabolic_sum
-/
theorem Opposite.real_parabolic_sum (ho : Opposite A B a)
    (ha : a ∈ R₀) (he : ∀ X ∈ R₀, e.b X ∈ U₀)
    (hZ : Submodule.span ℂ (Set.range Z) = ⊤) (hz : ∀ j, P.embedding (Z j) ∈ U₀) :
    (∀ X ∈ U₀, ∃ Y ∈ Y₀, ∃ c : J → ℝ, X = A.j Y + ∑ j, (c j : ℂ) • P.embedding (Z j)) ∧
    (∀ X ∈ Y₀, A.r X ∈ R₀) ∧ (∀ X ∈ Y₀, conj (halfTrace A.r X) = halfTrace A.r X) := by
  have h₁ := (realConjugation_fixed _).mpr (he a ha)
  have h₂ := real_inclusion e.b.toLinearMap he
  have h₃ := ho.conjugates_parabolic realConjugation_lie h₁ h₂
  refine ⟨?_,?_,fun _ hx ↦ ho.real_half_trace realConjugation_involutive
    realConjugation_lie h₁ ((realConjugation_fixed _).mpr hx)⟩
  · intro X hx
    obtain ⟨Y,T,hT⟩ := A.sum X
    have ht : T ∈ Submodule.span ℂ (Set.range Z) := by rw [hZ]; exact Submodule.mem_top
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ht
    rw [map_sum] at hT
    simp only [map_smul] at hT
    obtain ⟨u,hu,h⟩ := real_linear_sum realConjugation_involutive A.j.toLinearMap
      (fun v ↦ (h₃ v).imp fun _ h ↦ h.1) (Z := fun j ↦ P.embedding (Z j))
      (fun j ↦ (realConjugation_fixed _).mpr (hz j)) ((realConjugation_fixed _).mpr hx) Y c hT
    exact ⟨u,(realConjugation_fixed _).mp hu,fun j ↦ (c j).re,h⟩
  intro X hx
  obtain ⟨Y,hY,hy⟩ := h₃ X
  have h := A.injective (hY.symm.trans ((realConjugation_fixed _).mpr hx))
  exact (realConjugation_fixed _).mp (hy.symm.trans (congrArg A.r h))

end Langlands.HarishChandra.Parabolic
