import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallStage

/-! # Induced opposite operators on the common wall Levi -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

variable {Ω K C g p q m E : Type*} [Group K] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] [LieRing m] [LieAlgebra ℂ m]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup Ω] [Module ℂ Ω]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m} {e₀ : PairEmbedding M P}
  {U : Splitting e₀ p} {U' : Splitting e₀ q} {ν : Ω → LieCharacter ℂ m}
  {τ : Representation ℂ C E} {d : m →ₗ⁅ℂ⁆ Module.End ℂ E}

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {κ : Representation ℂ K V}

attribute [local instance] WallStage.grp WallStage.ring WallStage.alg
  WallStage.ar WallStage.aa WallStage.br WallStage.ba WallStage.br' WallStage.ba'

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1500000 in
/-- The two evaluations in stages exhibit the given map as induction of
a regular opposite operator in the single relative wall coordinate.

Blueprint: harish_chandra.induced_at_wall
-/
def WallStage.Induces {L : Module.Dual ℂ Ω} (F : WallStage U U' ν L)
    (d : m →ₗ⁅ℂ⁆ Module.End ℂ E) (σ δ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (v v' : IntertwiningMap (κ.comp e₀.i) τ) (x : Ω) (T : Hom κ (σ x) κ (δ x)) : Prop :=
  let W := CompactInduction.space F.Q.group F.n.i τ
  let ev := CompactInduction.evaluation F.Q.group F.n.i τ
  ∃ ρ γ : ℂ → F.l →ₗ⁅ℂ⁆ Module.End ℂ W.toSubmodule,
    IsCompactFamily F.Q F.B.j F.B.r F.μ (fun _ ↦ d) ρ ev ∧
    IsCompactFamily F.Q F.B'.j F.B'.r F.μ (fun _ ↦ d) γ ev ∧
    ∃ r q : IntertwiningMap (κ.comp F.e.i) W.toRepresentation,
      IsCompactFamily P F.A.j F.A.r F.η (ρ ∘ L) σ r ∧
      IsCompactFamily P F.A.j F.A.r F.η (γ ∘ L) δ q ∧
      (∀ u, ev (r u) = v u) ∧ (∀ u, ev (q u) = v' u) ∧
      ∃! S : Hom W.toRepresentation (ρ (L x)) W.toRepresentation (γ (L x)),
        S ≠ 0 ∧ IsLineSpecialization (L x) ρ γ S ∧ ∀ u, q (T u) = S (r u)

end Langlands.HarishChandra.Parabolic
