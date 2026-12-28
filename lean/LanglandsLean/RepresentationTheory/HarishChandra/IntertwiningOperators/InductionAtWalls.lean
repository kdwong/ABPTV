import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ChamberInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.WallGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WallFactor
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardSystem
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberIntervals
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylChambers

/-! # Normalized adjacent operators are induced at the wall -/

noncomputable section

open scoped Classical
open RootPairing TauCeti LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

universe κ γ v

variable {K : Type κ} {g : Type γ} {E : Type v} {H l u : Type*}
  [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  [(joint τ d).IsIrreducible]
  {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] [Module.Finite ℂ Ω]
  {ν : Ω → LieCharacter ℂ l} {a : l} {o w : Ω}

variable {ι₀ X Y : Type*} [Fintype ι₀]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι₀ ℝ X Y}
  {b : P₀.Base} {R : Set ι₀} {ξ : X}
variable
  {p : RelativeChamber P₀ R ξ → Type*} [∀ i, LieRing (p i)] [∀ i, LieAlgebra ℂ (p i)]
  (s : RelativeChamber P₀ R ξ) (A : ∀ i, Splitting e (p i))
  (hτ : IsGKModule Q τ d)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u₀ w₀

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {q : IntertwiningMap (ρ.comp e.i) τ}
  {σ : RelativeChamber P₀ R ξ → Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {D : ∀ i j, Hom ρ (σ i o) ρ (σ j o)}
  {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

include hτ

set_option maxHeartbeats 5200000 in
/-- Every intermediate induction is Harish-Chandra. Its normalized adjacent
operators are the inductions of the normalized values on the inner lines.

Blueprint: unitary_shimura.induction_at_walls
-/
theorem induction_at_walls
    (C : CartanChamber.{w₀} b R (A s) a i N)
    (had : Q.group.FiniteMultiplicities τ) (hs : s.val = ∅)
    (hξ : ξ ∈ leviSpace P₀ R)
    (hν : ∀ h Y, ν o (Q.adjoint h Y) = ν o Y) (hν₀ : ∀ Y, ν o (Q.embedding Y) = 0)
    (haff : ∀ Y, ∃ f : Module.Dual ℂ Ω, ∀ z, ν z Y - ν 0 Y = f z)
    (h : ∀ i, IsCompactFamily P (A i).j (A i).r ν (fun _ ↦ d) (σ i) q)
    (hD : IsStandardSystem ρ σ (fun i ↦ i.val) w o D)
    (α : ↥(relativeWalls P₀ R ξ) → Module.Dual ℂ Ω) (hw : ∀ r, α r w = 1)
    (hst : ∀ (i j : RelativeChamber P₀ R ξ) k, i.val ⊆ j.val → j.val \ i.val = {k} →
      Nonempty (WallStage.{u₀} (A i) (A j) ν (α k))) :
    (∀ i, IsHarishChandraModule P ρ (σ i o)) ∧
    ∀ (i j : RelativeChamber P₀ R ξ) k, i.val ⊆ j.val → j.val \ i.val = {k} →
      ∀ F : WallStage.{u₀} (A i) (A j) ν (α k), F.Induces d (σ i) (σ j) q q o (D i j) := by
  have hV := C.induced hτ had (ν o) hν hν₀
  have := dual_irreducible hτ had
  have hA := dual_admissible Q.reductive hτ.1 had
  have h₁ (k Y) : dualCharacter (ν o) (Q.adjoint k Y) = dualCharacter (ν o) Y :=
    congrArg Neg.neg (hν k Y)
  have h₂ (U) : dualCharacter (ν o) (Q.embedding U) = 0 := (congrArg Neg.neg (hν₀ U)).trans neg_zero
  have hU := C.induced (contragredient hτ) hA (dualCharacter (ν o)) h₁ h₂
  have hp := chamber_interval
    (fun i : ↥(relativeWalls P₀ R ξ) ↦ i.val) Subtype.val_injective
    ⟨ξ,hξ⟩ (relative_wall_one P₀ R ξ hξ) (fun i : RelativeChamber P₀ R ξ ↦ i.val)
    Subtype.val_injective SignChamber.exists_point SignChamber.of_regular
  have hg := (wall_generation (C := fun i : RelativeChamber P₀ R ξ ↦ i.val)
    s A hτ hν hν₀ had hV.2.2 hU.2.2 hw
    (fun i ↦ (hp s i).mpr (by rw [hs]; exact Finset.empty_subset _))
    haff h hst).1
  have ha := admissible_of_evaluation (L := P.group) e.i
    (regular_restriction e.i e.pull e.point) Q.reductive had q.toLinearMap
    (q.isIntertwining _ _) (h s).separates
  refine ⟨fun i ↦ ⟨(h i).compatible o,ha,hg i⟩,fun i j k hij _ F ↦ ?_⟩
  exact F.factor hw hτ had (h i) (h j) (hg i) (hD.regular i j hij).2.2

end Langlands.RealCoveringGroups.StandardIntegral
