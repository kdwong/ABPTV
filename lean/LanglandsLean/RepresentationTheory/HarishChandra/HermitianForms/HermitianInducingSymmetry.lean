import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RealParabolicSum
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.UnitaryHermitianDuality
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.OppositeHermitianDuality

/-! # Hermitian duality from a symmetry of the inducing module -/

noncomputable section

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

variable [HasCentralRadical ℂ (ℂ ⊗[ℝ] l)] [HasCentralRadical ℂ (ℂ ⊗[ℝ] g)]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  {L E : Type*} [Group L] [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  {s : L →* H} {τ : Representation ℂ H E} {d : (ℂ ⊗[ℝ] l) →ₗ⁅ℂ⁆ End ℂ E}
  [(joint τ d).IsIrreducible] {ν : LieCharacter ℂ (ℂ ⊗[ℝ] l)}

attribute [local instance] PairInduction.additive

local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "O" => (induction B.r ν τ d P e.i B.j)

set_option maxHeartbeats 2900000 in
/-- The opposite module realizes the Hermitian dual if the Levi data have
the prescribed symmetry under a representative reversing the grading.

Blueprint: harish_chandra.hermitian_inducing_symmetry
-/
theorem Opposite.hermitian_of_symmetry
    (ho : Opposite A B a)
    (hs : ∀ x, P.adjoint x (e.b a) = e.b a → ∃ h, x = e.i h)
    (hν : ∀ h X, ν (Q.adjoint h X) = ν X) (hν₀ : ∀ Z, ν (Q.embedding Z) = 0)
    (hE : IsUnitarizableHarishChandraModule Q s τ d)
    (M : Jacquet.CompactRealForm P.group Z) (hd : Q.group.Dense s)
    (hi : ∀ h, ∃ x, M.a x = e.i (s h))
    (hM : ∀ x, ∀ X ∈ U₀, P.adjoint (M.a x) X ∈ U₀)
    (ha : a ∈ R₀) (he : ∀ X ∈ R₀, e.b X ∈ U₀)
    (hZ : Submodule.span ℂ (Set.range Z) = ⊤) (hz : ∀ j, P.embedding (Z j) ∈ U₀)
    {k : K} (hk : P.adjoint k (e.b a) = -e.b a)
    (D : E ≃ₗ[ℂ] E)
    (hK : ∀ h h', k * e.i h * k⁻¹ = e.i h' → ∀ v, D (τ h' v) = τ h (D v))
    (hL : ∀ X Y, P.adjoint k (e.b X) = e.b Y → ∀ v, D (d Y v) = d X (D v))
    (hw : ∀ X ∈ R₀, ∀ Y, P.adjoint k (e.b X) = e.b Y → conj (ν Y) = -ν X) :
    ∃ T : (O).obj ≃ₗ⋆[ℂ] (finitePart (I).compact.dual).toSubmodule,
      IsHermitianDuality M.a U₀ (I).compact (I).differential (O).compact (O).differential T := by
  obtain ⟨D₀,hD,_⟩ := unitary_hermitian_duality hE hd
  obtain ⟨hu,hy,hr⟩ := ho.real_parabolic_sum ha he hZ hz
  exact ho.hermitian_duality hs hk hν hν₀ D hK hL hw M hd hi
    (fun x X hx ↦ hu _ (hM x X hx)) hy hr hE.1.1 hE.1.2.1 hE.1.1 hD

end Langlands.HarishChandra.Parabolic
