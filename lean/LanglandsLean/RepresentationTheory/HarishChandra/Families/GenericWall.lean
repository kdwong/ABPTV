import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallStage
import LanglandsLean.RepresentationTheory.HarishChandra.Families.OuterEquivalence
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CountableInduction

/-! # Generic equivalence across a wall without any finiteness of the special fibre -/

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

variable [HasCentralRadical ℂ m] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ M.group.Lie]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {κ : Representation ℂ K V} {σ δ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {v v' : IntertwiningMap (κ.comp e₀.i) τ}
  {L : Module.Dual ℂ Ω} {w : Ω}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 3500000 in
/-- The stage identities alone suffice for generic chamber equivalence.

Blueprint: harish_chandra.generic_wall
-/
theorem WallStage.generic [(joint τ d).IsIrreducible]
    (F : WallStage U U' ν L) (hw : L w = 1)
    (hτ : IsGKModule M τ d) (had : M.group.FiniteMultiplicities τ)
    (h : IsCompactFamily P U.j U.r ν (fun _ ↦ d) σ v)
    (h' : IsCompactFamily P U'.j U'.r ν (fun _ ↦ d) δ v') :
    IsGenericAlong w {z | Nonempty (Representation.Equiv (joint κ (σ z)) (joint κ (δ z)))} := by
  rcases F with @⟨H,grp,l,ring,alg,red,Q,compactRed,e,n,a,ar,aa,A,b,br,ba,B,b',br',ba',
    B',c,ho,η,μ,hl,hη,hη₀,hμ,hμ₀,h₀,h₁⟩
  obtain ⟨ρ,hρ⟩ := B.exists_compact_family μ (fun _ ↦ d) (fun _ ↦ hτ) hμ hμ₀
  obtain ⟨γ,hγ⟩ := B'.exists_compact_family μ (fun _ ↦ d) (fun _ ↦ hτ) hμ hμ₀
  obtain ⟨r,hr,_⟩ := h₀.compact h (hρ.pullback L) hη hη₀ 0
  obtain ⟨s,hs,_⟩ := h₁.compact h' (hγ.pullback L) hη hη₀ 0
  have : Nontrivial E := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (FreeMonoid (C ⊕ m))) (joint τ d).asModule
  obtain ⟨S,hS,hf⟩ := hρ.generic_opposite_of_countable hγ hl.affine ho
    (ho.killing_direction hl.slope hl.compact) hτ had (hρ.countable hτ 0)
  have hi := IsCompactFamily.generic_chamber hl ho hρ ho hτ had
  have ha := admissible_of_evaluation (L := P.group) e₀.i
    (regular_restriction e₀.i e₀.pull e₀.point) M.reductive had v.toLinearMap
    (v.isIntertwining _ _) h.separates
  let R := {z | ¬(joint (CompactInduction.space Q.group n.i τ).toRepresentation (ρ z)).IsIrreducible}
  have hD : ((S ∪ R)ᶜ)ᶜ.Countable := by rw [compl_compl]; exact hS.union hi
  refine (generic_coordinate (D := (S ∪ R)ᶜ) hw hD).mono fun z hz ↦ ?_
  have hz' : L z ∉ S ∪ R := hz
  obtain ⟨T,hT⟩ := hf (L z) (fun hz ↦ hz' (.inl hz))
  have : (joint (CompactInduction.space Q.group n.i τ).toRepresentation (ρ (L z))).IsIrreducible :=
    Classical.byContradiction fun hn ↦ hz' (.inr hn)
  exact outer_equivalence hr hs ha z T ((Representation.IsIrreducible.injective_or_eq_zero T).resolve_right hT)

end Langlands.HarishChandra.Parabolic
