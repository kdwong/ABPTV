import LanglandsLean.RepresentationTheory.HarishChandra.Induction.TracesStages
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactStages
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactValues

/-! # Normalized parabolic induction in stages -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

open PairInduction

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {K H C g p q b l m E : Type*} [Group K] [Group H] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [AddCommGroup E] [Module ℂ E]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing b] [LieAlgebra ℂ b] [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]
  (P : HarishChandraPair K g) (i : H →* K) (n : C →* H)
  (j : q →ₗ⁅ℂ⁆ g) (y : b →ₗ⁅ℂ⁆ l)
  (c : p →ₗ⁅ℂ⁆ q) (s : p →ₗ⁅ℂ⁆ b) (r : q →ₗ⁅ℂ⁆ l) (z : b →ₗ⁅ℂ⁆ m)
  (η : LieCharacter ℂ l) (ν μ : LieCharacter ℂ m)
  (τ : Representation ℂ C E) (d : m →ₗ⁅ℂ⁆ Module.End ℂ E)

variable {V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {π : Representation ℂ K V} {ρ : Representation ℂ H U}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} (δ : l →ₗ⁅ℂ⁆ Module.End ℂ U)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

local notation "I" => (induction (z.comp s) μ τ d P (i.comp n) (j.comp c))
local notation "q₀" => (compact_evaluation P (i.comp n) (j.comp c) (z.comp s) μ τ d)
local notation "J₀" => (inclusion (i.comp n) (j.comp c))
local notation "M₀" => (joint τ (action (z.comp s) μ d))

/-- The canonical isomorphism is characterized by iterated evaluation.

Blueprint: harish_chandra.induction_stages
-/
theorem induction_stages [Module.Finite ℂ (z.comp s).ker] (hc : Function.Injective c)
    (e : (r.ker × z.ker) ≃ₗ[ℂ] (z.comp s).ker)
    (he : ∀ u, c (e (u,0)).val = u.val)
    (hs : ∀ u v, s (e (u,v)).val = v.val)
    (hr : ∀ A, r (c A) = y (s A))
    (hμ : ∀ A, μ (z (s A)) = η (r (c A)) + ν (z (s A)))
    (hg : ∀ A, ∃ X Z, A = j (c X) + P.embedding Z)
    (D : ComplexAffineGroup H) (hi : ∀ f, P.group.Regular f → D.Regular (f ∘ i))
    (h : IsGKModule P π σ) (a : IntertwiningMap (π.comp i) ρ)
    (u : IntertwiningMap (ρ.comp n) τ)
    (ha : ∀ A v, a (σ (j A) v) = action r η δ A (a v))
    (hu : ∀ B w, u (δ (y B) w) = action z ν d B (u w))
    (ha₀ : ∀ v, (∀ k, a (π k v) = 0) → v = 0)
    (hu₀ : ∀ w, (∀ h, u (ρ h w) = 0) → w = 0)
    (ha₁ : ∀ f, IsCompactSection P.group i ρ f → ∃ v, ∀ k, a (π k v) = f k)
    (hu₁ : ∀ f, IsCompactSection D n τ f → ∃ w, ∀ h, u (ρ h w) = f h) :
    ∃! T : Representation.Equiv (joint π σ) (I).obj.ρ, ∀ v, q₀ (T v) = u (a v) := by
  have htr := halfTrace_stages c s r z hc e he hs
  have hA (A : p) (v : V) : u (a (σ (j (c A)) v)) =
      action (z.comp s) μ d A (u (a v)) := by
    rw [ha]
    change u (δ (r (c A)) (a v) + (η (r (c A)) + halfTrace r (c A)) • a v) =
      d (z (s A)) (u (a v)) + (μ (z (s A)) + halfTrace (z.comp s) A) • u (a v)
    rw [map_add, map_smul, hμ, htr, hr, hu]
    change d (z (s A)) (u (a v)) + (ν (z (s A)) + halfTrace z (s A)) • u (a v) +
      (η (y (s A)) + halfTrace r (c A)) • u (a v) = _
    simp only [add_smul]
    abel
  let β : IntertwiningMap ((joint π σ).comp J₀) M₀ :=
    ⟨u.toLinearMap.comp a.toLinearMap, fun w ↦ LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply]
      induction w using FreeMonoid.inductionOn generalizing v with
      | one => simp
      | of x =>
        cases x with
        | inl k =>
          change u (a ((π.comp i) (n k) v)) = τ k (u (a v))
          rw [a.isIntertwining]
          exact u.isIntertwining _ _ k _
        | inr A => exact hA A v
      | mul x w hx hw =>
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hx, hw]⟩
  have hb : Function.Bijective (lift P J₀ M₀ (relations_joint h) β) :=
    bijective_of_compact h (i.comp n) τ (j.comp c) (z.comp s) μ d hg β
      (separation_stages i n a u hu₀ ha₀) (compact_stages i n a u hu₀ hi ha₁ hu₁)
  let T := (lift P J₀ M₀ (relations_joint h) β).ofBijective hb
  have hT (v : V) : q₀ (T v) = u (a v) := evaluation_lift P J₀ M₀ (relations_joint h) β v
  refine ⟨T, hT, fun S hS ↦ ?_⟩
  refine DFunLike.ext _ _ fun v ↦ sub_eq_zero.mp (eq_zero_of_evaluation P J₀ M₀ _ fun w ↦ ?_)
  have ht : (space P J₀ M₀).toRepresentation w (T v) = T (joint π σ w v) :=
    (T.toIntertwiningMap.isIntertwining _ _ w v).symm
  have ht' : (space P J₀ M₀).toRepresentation w (S v) = S (joint π σ w v) :=
    (S.toIntertwiningMap.isIntertwining _ _ w v).symm
  rw [map_sub, map_sub, sub_eq_zero]
  exact ((congrArg q₀ ht').trans (hS _)).trans ((congrArg q₀ ht).trans (hT _)).symm

end Langlands.HarishChandra.Parabolic
