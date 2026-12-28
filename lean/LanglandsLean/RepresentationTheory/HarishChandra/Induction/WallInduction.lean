import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallStage

/-! # Algebraic induction through a wall Levi subgroup -/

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

universe u

/-- Factorization of the two parabolics and characters through the
same larger Levi. The inner normalized induction is required to be
finitely generated on the source side.

Blueprint: harish_chandra.wall_induction
-/
structure WallInduction (U : Splitting e₀ p) (U' : Splitting e₀ q)
    (ν : Ω → LieCharacter ℂ m) (τ : Representation ℂ C E)
    (d : m →ₗ⁅ℂ⁆ Module.End ℂ E) (L : Module.Dual ℂ Ω) (x : Ω)
    extends WallStage.{u} U U' ν L where
  finite : IsFinitelyGeneratedLieAction (induction B.r (μ (L x)) τ d Q n.i B.j).differential

variable [HasCentralRadical ℂ m] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ M.group.Lie]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {κ : Representation ℂ K V} {σ δ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {v v' : IntertwiningMap (κ.comp e₀.i) τ}
  {ι : Type*} {α : ι → Module.Dual ℂ Ω} {i : ι} {x w : Ω}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 3600000 in
/-- The parabolic and character factorizations supply the adjacent
operator. No inner or outer families in stages need be specified.

Blueprint: harish_chandra.wall_induction
-/
theorem WallInduction.gallery [(joint τ d).IsIrreducible]
    (F : WallInduction U U' ν τ d (α i) x) (hw : α i w = 1)
    (hτ : IsGKModule M τ d) (had : M.group.FiniteMultiplicities τ)
    (h : IsCompactFamily P U.j U.r ν (fun _ ↦ d) σ v)
    (h' : IsCompactFamily P U'.j U'.r ν (fun _ ↦ d) δ v') :
    ∃ T : Hom κ (σ x) κ (δ x), IsGalleryValue α w x {i} σ δ T := by
  rcases F with ⟨@⟨H,grp,l,ring,alg,red,Q,compactRed,e,n,a,ar,aa,A,b,br,ba,B,b',br',ba',
    B',c,ho,η,μ,hl,hη,hη₀,hμ,hμ₀,h₀,h₁⟩,hg⟩
  obtain ⟨ρ,hρ⟩ := B.exists_compact_family μ (fun _ ↦ d) (fun _ ↦ hτ) hμ hμ₀
  obtain ⟨γ,hγ⟩ := B'.exists_compact_family μ (fun _ ↦ d) (fun _ ↦ hτ) hμ hμ₀
  obtain ⟨r,hr,_⟩ := h₀.compact h (hρ.pullback (α i)) hη hη₀ x
  obtain ⟨s,hs,_⟩ := h₁.compact h' (hγ.pullback (α i)) hη hη₀ x
  have hu : Nonempty (Representation.Equiv
      (joint (CompactInduction.space Q.group n.i τ).toRepresentation (ρ (α i x)))
      (joint (induction B.r (μ (α i x)) τ d Q n.i B.j).compact
        (induction B.r (μ (α i x)) τ d Q n.i B.j).differential)) := by
    obtain ⟨u,_⟩ := hρ.equiv B.sum (α i x)
    rw [GK.joint_eq]
    exact ⟨u⟩
  obtain ⟨u⟩ := hu
  obtain ⟨T,hn,hT⟩ := IsCompactFamily.opposite_line hl ho hρ hγ hτ had
    (finite_generation_equiv u.symm hg)
  have hi := IsCompactFamily.generic_chamber hl ho hρ ho hτ had
  have ha := admissible_of_evaluation (L := P.group) e₀.i
    (regular_restriction e₀.i e₀.pull e₀.point) M.reductive had v.toLinearMap
    (v.isIntertwining _ _) h.separates
  exact induced_wall_family i hw hr hs ha (hρ.compatible (α i x)) hi hn
    ((hT T).mpr ⟨1,(one_smul _ _).symm⟩)

end Langlands.HarishChandra.Parabolic
