import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RankOneSpecialization
import LanglandsLean.RepresentationTheory.HarishChandra.Families.GradingLine
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Subquotient
import LanglandsLean.RepresentationTheory.HarishChandra.Families.LinePullback
import LanglandsLean.RepresentationTheory.HarishChandra.Families.ParallelLines

/-! # Construction of adjacent operators in stages -/

noncomputable section

open RootPairing TauCeti LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι ℝ X Y} [P₀.IsCrystallographic] [P₀.IsReduced] [P₀.flip.IsReduced]
  {b : P₀.Base} {J R : Set ι} [Fintype J] [Fintype R] {ξ : X} {x : X →ₗ[ℝ] ℝ}
  (hξ : IsParabolicallyPositive P₀ b J (P₀.toLinearMap ξ))
  (hx : ∀ i, b.IsPos i → 0 ≤ x (P₀.root i))
  (hx' : ∀ i ∈ b.support, i ∉ J → 0 < x (P₀.root i))
  {χ : ℂ} (Δ : P₀.weylGroup → ℝ)

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]

variable {H₀ H K p r r₀ m l g E V : Type*} [Group H₀] [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing r] [LieAlgebra ℂ r]
  [LieRing m] [LieAlgebra ℂ m] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {M : HarishChandraPair H₀ m}
  {e : PairEmbedding Q P} {e' : PairEmbedding M Q}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  [HasCentralRadical ℂ m] [LieRing r₀] [LieAlgebra ℂ r₀]
  (A : Splitting e p) (B : Splitting e' r) (B₀ : Splitting e' r₀)
  {U W : Type*} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]
  {ν : Ω → LieCharacter ℂ l} {μ : ℂ → LieCharacter ℂ m}
  {τ : Representation ℂ H₀ E} {d : m →ₗ⁅ℂ⁆ Module.End ℂ E} [(joint τ d).IsIrreducible]
  {σ : Representation ℂ H V} {ρ : ℂ → l →ₗ⁅ℂ⁆ Module.End ℂ V}
  {γ : ℂ → l →ₗ⁅ℂ⁆ Module.End ℂ V}
  {κ : Representation ℂ K U} {α : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ U}
  {ζ : Representation ℂ K W} {β : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ W}
  {ε : Representation.IntertwiningMap (σ.comp e'.i) τ}
  {v : Representation.IntertwiningMap (κ.comp e.i) σ}
  {w : Representation.IntertwiningMap (ζ.comp e.i) σ}
  {o y₀ : Ω} {π : Module.Dual ℂ Ω} {c : m}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include hξ hx hx'

set_option maxHeartbeats 3800000 in
/-- A step is constructed without a specified inner morphism, its
regularity, or the choice of a cokernel.

Blueprint: unitary_shimura.rank_one_step
-/
theorem rank_one_step (hπ : π y₀ = 1)
    (hl : IsGradingLine e' c μ) (hop : Opposite B₀ B c)
    (ht : IsGKModule M τ d) (hm : M.group.FiniteMultiplicities τ)
    (hg : IsFinitelyGeneratedLieAction (ρ (π o)))
    (hν : ∀ h Z, ν o (Q.adjoint h Z) = ν o Z) (hν₀ : ∀ Y, ν o (Q.embedding Y) = 0)
    (h : IsCompactFamily Q B₀.j B₀.r μ (fun _ ↦ d) ρ ε)
    (he : IsCompactFamily Q B.j B.r μ (fun _ ↦ d) γ ε)
    (hv : IsCompactFamily P A.j A.r ν (ρ ∘ π) α v) (hw : IsCompactFamily P A.j A.r ν (γ ∘ π) β w)
    (ha : P.group.FiniteMultiplicities ζ)
    (a : P₀.weylGroup → r) (L : Set l) {N : Set (FreeMonoid (K ⊕ g))} {u : FreeMonoid (K ⊕ g)}
    (hi : ∀ y, (∀ i ∈ R, b.IsPos (P₀.weylGroupToPerm y i)) →
      HasWeightFiltration (γ (π o) (B.j (a y))) (γ (π o) '' L)
        (LinearMap.ker ε.toLinearMap) (innerWeights P₀ b J R ξ x χ Δ y))
    (ho : ∀ C : Subrepresentation (joint σ (γ (π o))), C ≠ ⊥ →
          let Z := GK.quotient (X := ofActions (he.compatible (π o))) C
          let Y' := Parabolic.induction A.r (ν o) Z.compact Z.differential P e.i A.j
          HasWeightFiltration (Y'.obj.ρ u) (Y'.obj.ρ '' N) ⊤
            (outerWeights P₀ b R Δ fun y ↦
              exponents (Z.differential (B.j (a y))) (Z.differential '' L))) :
    ∃ T : Hom κ (α o) ζ (β o), Set.InjOn T.toLinearMap.dualMap (eigenforms (joint ζ (β o)) N u χ : Set _) ∧
      ∃ S : Set Ω, IsGenericAlong y₀ S ∧ IsRegularSpecialization
        (Algebra.adjoin ℂ (Set.range fun b : Module.Dual ℂ Ω ↦ (b : Ω → ℂ))) S o α β T := by
  obtain ⟨f,hf,hf'⟩ := IsCompactFamily.opposite_line hl hop h he ht hm hg
  have hline := (hf' f).mpr ⟨1,(one_smul _ _).symm⟩
  obtain ⟨D,hD,hreg⟩ := hline.pullback (x := o) hπ
  let C := f.range _ _
  let Z := GK.quotient (X := ofActions (he.compatible (π o))) C
  let q₀ : Representation.IntertwiningMap (joint σ (γ (π o))) Z.obj.ρ :=
    (GK.projection (X := ofActions (he.compatible (π o))) C).hom.hom
  let q : Hom σ (γ (π o)) Z.compact Z.differential :=
    ⟨q₀.toLinearMap,fun m ↦ by rw [GK.joint_eq]; exact q₀.isIntertwining' m⟩
  have hq : Function.Surjective q := C.toSubmodule.mkQ_surjective
  have hex : Function.Exact f q := fun y ↦ Submodule.Quotient.mk_eq_zero C.toSubmodule
  have hc : C ≠ ⊥ := by
    intro heq
    apply hf
    refine DFunLike.ext _ _ fun y ↦ ?_
    have hy : f y ∈ C.toSubmodule := ⟨y,rfl⟩
    rw [heq] at hy
    exact hy
  obtain ⟨T,hT,hi',_⟩ := rank_one_specialization hξ hx hx' Δ A B hν hν₀ (h.compatible (π o))
    (he.pullback π) hv hw ha f hf hreg q hex hq a L hi (ho C hc)
  exact ⟨T,hi',D,hD,hT⟩

end Langlands.RealCoveringGroups.StandardIntegral
