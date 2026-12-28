import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetLevi
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetGenerators
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicSplitting
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularAction
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactCompatibility
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Subquotient
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairActions

/-! # The restricted pair action and the ordinary parabolic coinvariants -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K l g V : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- Restrict the two actions along an embedding of algebraic pairs.

Blueprint: harish_chandra.levi_coinvariants
-/
theorem PairEmbedding.restrict (e : PairEmbedding Q P) (h : IsGKModule P ρ σ) :
    IsGKModule Q (ρ.comp e.i) (σ.comp e.b) := by
  have hr := Parabolic.regular_restriction (G := P.group) (D := Q.group) e.i e.pull e.point
  refine ⟨regularFunctions.rational_restriction e.i hr h.1, ?_, ?_⟩
  · intro k Y v
    change ρ (e.i k) (σ (e.b Y) v) = σ (e.b (Q.adjoint k Y)) (ρ (e.i k) v)
    rw [h.2.1, e.equivariant]
  · intro Y v f
    obtain ⟨a,ha,ht⟩ := h.2.2 (e.di Y) v f
    refine ⟨e.pull a, fun k ↦ (e.point k a).trans (ha _), ?_⟩
    rw [e.tangent, ht, e.compatible]
    rfl

namespace Parabolic.Splitting

open Jacquet

variable {e : PairEmbedding Q P} {p : Type*} [LieRing p] [LieAlgebra ℂ p]
  (A : Splitting e p) (h : IsGKModule P ρ σ)

set_option quotPrecheck false
local notation "R" => (A.j '' {Y | A.r Y = 0})
local notation "N₊" => (σ '' R)

/-- Each power of the whole nilradical is stable for the Levi pair.

Blueprint: harish_chandra.levi_coinvariants
-/
def nilradicalPower (n : ℕ) : Subrepresentation (joint (ρ.comp e.i) (σ.comp e.b)) := by
  refine HarishChandra.stable (power N₊ n) (fun k ↦ group_stable σ (ρ (e.i k)) ?_ n)
    (fun X ↦ lie_stable σ (e.b X) ?_ n)
  · rintro _ ⟨Y,hy,rfl⟩
    obtain ⟨W, hw, hr⟩ := A.stable k Y
    change A.r Y = 0 at hy
    exact ⟨_, ⟨W, by rw [Set.mem_ofPred_eq, hr, hy, map_zero], hw⟩, h.2.1 _ _⟩
  · rintro _ ⟨Y,hy,rfl⟩
    change A.r Y = 0 at hy
    exact ⟨⁅A.t X,Y⁆, by rw [Set.mem_ofPred_eq, A.r.map_lie, hy, lie_zero], by rw [A.j.map_lie, A.jt]⟩

/-- Ordinary coinvariants in the existing category of algebraic Levi modules.

Blueprint: harish_chandra.levi_coinvariants
-/
def coinvariants : GK Q :=
  GK.quotient (X := ofActions (e.restrict h)) (A.nilradicalPower h 1)

local notation "C" => (A.coinvariants h)

/-- The quotient projection commutes with the compact Levi.

Blueprint: harish_chandra.levi_coinvariants
-/
theorem coinvariants_group (k : H) (v : V) :
    (power N₊ 1).mkQ (ρ (e.i k) v) = (C).compact k ((power N₊ 1).mkQ v) := rfl

/-- The quotient projection commutes with the infinitesimal Levi.

Blueprint: harish_chandra.levi_coinvariants
-/
theorem coinvariants_lie (Z : l) (v : V) :
    (power N₊ 1).mkQ (σ (e.b Z) v) = (C).differential Z ((power N₊ 1).mkQ v) := rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A polynomial on the ordinary coinvariants, before normalization.

Blueprint: harish_chandra.levi_coinvariants
-/
theorem coinvariants_polynomial (had : IsHarishChandraModule Q (C).compact (C).differential)
    {a : l} (hf : ∀ k, Q.adjoint k a = a) (hc : ∀ Z : l, ⁅a,Z⁆ = 0) :
    ∃ b : Polynomial ℂ, b ≠ 0 ∧ ∀ v, Polynomial.aeval (σ (e.b a)) b v ∈ power N₊ 1 := by
  obtain ⟨b,hb,hb'⟩ := levi_polynomial (N := N₊) had hf hc (A.coinvariants_lie h a) ⊤
  exact ⟨b,hb,fun v ↦ hb' v Submodule.mem_top⟩

end Parabolic.Splitting

end Langlands.HarishChandra
