import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetRoots
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.SimpleParameter
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.DualEvaluation
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ParabolicCovariance
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositeTraces
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositeDecomposition
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.Unimodular

/-! # The extremal character on dual evaluation -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}

attribute [local instance 100] LieRing.ofAssociativeRing


variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}

/-- A central Lie element fixed by all components acts by a scalar.

Blueprint: harish_chandra.jacquet_character
-/
theorem central_scalar [(joint τ d).IsIrreducible] (hτ : IsGKModule Q τ d)
    (had : Q.group.FiniteMultiplicities τ)
    (hf : ∀ k, Q.adjoint k a = a) (hc : ∀ Z : l, ⁅a,Z⁆ = 0) :
    ∃ ω : ℂ, ∀ x, d a x = ω • x := by
  have hg (k : H) (x : E) : d a (τ k x) = τ k (d a x) := by rw [hτ.2.1, hf]
  have hl (Z : l) (x : E) : d a (d Z x) = d Z (d a x) := by
    have he := congrArg d (hc Z)
    rw [d.map_lie, Ring.lie_def, map_zero, sub_eq_zero] at he
    exact LinearMap.congr_fun he x
  exact scalar_endomorphism Q.reductive hτ.1 had (mkHom (d a) hg hl)

/-- The two normalized twists have opposite half traces.

Blueprint: harish_chandra.jacquet_character
-/
theorem Opposite.trace_eq [HasCentralRadical ℂ g] [HasCentralRadical ℂ l]
    (ho : Opposite A B a) (Z : l) : halfTrace A.r (A.t Z) = -halfTrace B.r (B.t Z) := by
  have := P.finite
  have := Q.finite
  obtain ⟨u,hu⟩ := ho.decomposition
  exact halfTrace_opposite B.j A.j B.r A.r B.t A.t B.rt
    (fun Z ↦ (B.jt Z).trans (A.jt Z).symm) u hu trace_ad_zero trace_ad_zero Z

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} (h : IsGKModule P ρ σ)
  (A : Splitting e p) (ν : LieCharacter ℂ l) (hτ : IsGKModule Q τ d)
  (δ : IntertwiningMap
    ((joint (dual ρ) (dualLie h)).comp (inclusion e.i A.j))
    (joint (dual τ) (action A.r (dualCharacter ν) (dualLie hτ))))

set_option quotPrecheck false
local notation "D₀" => (dualEvaluation h e.i A.j A.r ν hτ δ)
local notation "D" => (finitePart ρ.dual).toSubmodule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

/-- The character on the evaluation quotient of the dual induction.

Blueprint: harish_chandra.jacquet_character
-/
theorem dualEvaluation_weight {ω : ℂ} (hω : ∀ x, d a x = ω • x) (f : D) :
    D₀ (dualLie h (e.b a) f) = (halfTrace A.r (A.t a) - ν a - ω) • D₀ f := by
  have hd : δ (dualLie h (A.j (A.t a)) f) =
      action A.r (dualCharacter ν) (dualLie hτ) (A.t a) (δ f) :=
    δ.isIntertwining _ _ (FreeMonoid.of (.inr (A.t a))) f
  rw [A.jt] at hd
  apply LinearMap.ext
  intro x
  change (δ (dualLie h (e.b a) f)).val x = (halfTrace A.r (A.t a) - ν a - ω) * (δ f).val x
  rw [hd]
  change -(δ f).val (d (A.r (A.t a)) x) +
    (-ν (A.r (A.t a)) + halfTrace A.r (A.t a)) * (δ f).val x = _
  rw [A.rt, hω, map_smul, smul_eq_mul]
  ring

/-- Evaluation kills the positive nilradical acting on the dual.

Blueprint: harish_chandra.jacquet_character
-/
theorem dualEvaluation_radical (a : l) :
    Jacquet.power (dualLie h '' A.positiveDirections a) 1 ≤ LinearMap.ker D₀ := by
  apply Jacquet.power_le
  rintro _ ⟨_, ⟨Y,⟨hy,c,hc,he⟩,rfl⟩,rfl⟩ f _
  have hd : δ (dualLie h (A.j Y) f) = action A.r (dualCharacter ν) (dualLie hτ) Y (δ f) :=
    δ.isIntertwining _ _ (FreeMonoid.of (.inr Y)) f
  have hz := contracting_action A.r (dualCharacter ν) (dualLie hτ) (-(A.t a)) Y hy
    (neg_neg_of_pos hc) (by rw [neg_lie, he, Complex.ofReal_neg, neg_smul])
  rw [hz, LinearMap.zero_apply] at hd
  change (δ (dualLie h (A.j Y) f)).val = 0
  rw [hd]
  rfl

end Langlands.HarishChandra.Parabolic
