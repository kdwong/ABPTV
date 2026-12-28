import LanglandsLean.RepresentationTheory.HarishChandra.Families.CompactFamily

/-! # Compact realizations with fixed evaluation in a family -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

variable {Ω H K p l g E V : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E} {i : H →* K}
  (P : HarishChandraPair K g) (j : p →ₗ⁅ℂ⁆ g) (r : p →ₗ⁅ℂ⁆ l)
  (ν : Ω → LieCharacter ℂ l) (d : Ω → l →ₗ⁅ℂ⁆ Module.End ℂ E)
  (σ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V) (ev : IntertwiningMap (ρ.comp i) τ)

/-- The normalized evaluation law, separation and fullness on compact sections.

Blueprint: harish_chandra.is_compact_family
-/
structure IsCompactFamily : Prop where
  compatible : ∀ z, IsGKModule P ρ (σ z)
  parabolic : ∀ z Y v, ev (σ z (j Y) v) = action r (ν z) (d z) Y (ev v)
  separates : ∀ v, (∀ k, ev (ρ k v) = 0) → v = 0
  full : ∀ f, IsCompactSection P.group i τ f → ∃ v, ∀ k, ev (ρ k v) = f k

variable {P j r ν d σ ev}

set_option backward.isDefEq.respectTransparency false in
/-- Comparison with canonical induction at each point.

Blueprint: harish_chandra.is_compact_family
-/
theorem IsCompactFamily.equiv (h : IsCompactFamily P j r ν d σ ev)
    (hs : ∀ X, ∃ Y Z, X = j Y + P.embedding Z) (z : Ω) :
    ∃ α : Representation.Equiv (joint ρ (σ z)) (induction r (ν z) τ (d z) P i j).obj.ρ,
      ∀ v, compact_evaluation P i j r (ν z) τ (d z) (α v) = ev v :=
  equivalence_of_compact j r (ν z) (d z) hs (h.compatible z) ev (h.parabolic z)
    h.separates h.full

variable {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  (A : Splitting e p)
  (ν : Ω → LieCharacter ℂ l) (d : Ω → l →ₗ⁅ℂ⁆ Module.End ℂ E)

set_option quotPrecheck false
local notation "C" => (CompactInduction.space P.group e.i τ).toSubmodule
local notation "R₀" => (CompactInduction.space P.group e.i τ).toRepresentation
local notation "ev" => (CompactInduction.evaluation P.group e.i τ)

/-- Existence on the space of regular compact sections.

Blueprint: harish_chandra.is_compact_family
-/
theorem Splitting.exists_compact_family
    (hτ : ∀ z, IsGKModule Q τ (d z))
    (hν : ∀ z h Y, ν z (Q.adjoint h Y) = ν z Y) (hν₀ : ∀ z U, ν z (Q.embedding U) = 0) :
    ∃ σ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ C, IsCompactFamily (ρ := R₀) (i := e.i) P A.j A.r ν d σ ev := by
  obtain ⟨σ,hσ,he,_⟩ := A.compact_family ν d hτ hν hν₀
  exact ⟨σ,hσ,he,CompactInduction.separates P.group e.i τ,CompactInduction.exists_section P.group e.i τ⟩

end Langlands.HarishChandra.Parabolic
