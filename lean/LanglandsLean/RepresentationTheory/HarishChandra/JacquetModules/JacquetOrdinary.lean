import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LeviCoinvariants
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetRoots
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPositive
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetBruhat

/-! # Ordinary exponents for a parabolic with a fixed Levi splitting -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra.Parabolic

open Jacquet

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}

attribute [local instance 100] LieRing.ofAssociativeRing


variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  (h : IsGKModule P ρ σ) (M : Set l) {χ : ℂ} {U : Submodule ℂ V}

set_option quotPrecheck false
local notation "D" => (A.coinvariants h)
local notation "N₊" => (σ '' A.positiveDirections a)
local notation "N₀" => (σ '' (e.b '' M))

set_option maxHeartbeats 900000 in
/-- For the actual algebraic Levi coinvariants, admissibility in the
Harish-Chandra category and separation provide the hypotheses for
passing from a Bruhat filtration to ordinary exponents.

Blueprint: harish_chandra.jacquet_ordinary
-/
theorem Opposite.excludesRay (ho : Opposite A B a)
    (had : IsHarishChandraModule Q (D).compact (D).differential)
    (hsep : ∀ v, (∀ k, v ∈ power N₊ 1 ⊔ power N₀ k) → v ∈ power N₊ 1)
    (hU : ∀ v ∈ U, σ (e.b a) v ∈ U)
    (F : ℕ → Submodule ℂ (Dual ℂ V)) (s : ℕ) (hF : torsion (N₊ ∪ N₀) ≤ F s)
    (h0 : ∀ f ∈ F 0, ∀ v ∈ U, f v = 0)
    (hstep : ∀ i < s, F (i+1) ≤ Submodule.span ℂ {f | ∃ μ : ℂ, μ.re < -χ.re ∧
      ∃ m : ℕ, ((-(σ (e.b a)).dualMap - μ • (1 : End ℂ (Dual ℂ V))) ^ m) f ∈ F i}) :
    ExcludesRay (σ (e.b a)) N₊ χ U := by
  have := P.finite
  obtain ⟨b,hb,hb'⟩ := A.coinvariants_polynomial h had ho.fixed ho.central
  rw [← ho.filtration_eq σ] at hb'
  refine excludesRay_of_bruhat hU
    (fun _ hv ↦ positive_stable σ (A.positive_eigen a) 1 hv)
    ⟨b,hb,fun v _ ↦ hb' v⟩ ?_ hsep F s hF h0 hstep
  rintro _ ⟨_,⟨Y,_,rfl⟩,rfl⟩ _ hv
  exact lie_stable σ _ (A.positive_levi ho.central Y) 1 hv

end Langlands.HarishChandra.Parabolic
