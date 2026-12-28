import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RankOneStep

/-! # The two stages attached to a wall -/

noncomputable section

open RootPairing TauCeti LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι ℝ X Y} [P₀.IsCrystallographic] [P₀.IsReduced] [P₀.flip.IsReduced]
  {b : P₀.Base} {J : Set ι} [Fintype J] {ξ : X} {x : X →ₗ[ℝ] ℝ}

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]

variable {H₀ K m g E U W : Type*} [Group H₀] [Group K]
  [LieRing m] [LieAlgebra ℂ m] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g} {M : HarishChandraPair H₀ m}
  {τ : Representation ℂ H₀ E} {d : m →ₗ⁅ℂ⁆ Module.End ℂ E}
  {κ : Representation ℂ K U} {α : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ U}
  {ζ : Representation ℂ K W} {β : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ W}
  {o y₀ : Ω} {χ : ℂ} {N : Set (FreeMonoid (K ⊕ g))} {u : FreeMonoid (K ⊕ g)}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe w

set_option maxHeartbeats 3800000 in
/-- A common outer parabolic and opposite inner parabolics for two
families. The weight filtrations are on the inner target and on
inductions of its quotients.

Blueprint: unitary_shimura.adjacent_stages
-/
structure AdjacentStages
    (P : HarishChandraPair K g) (M : HarishChandraPair H₀ m)
    (τ : Representation ℂ H₀ E) (d : m →ₗ⁅ℂ⁆ Module.End ℂ E)
    (b : P₀.Base) (J : Set ι) [Fintype J] (ξ : X) (x : X →ₗ[ℝ] ℝ)
    (κ : Representation ℂ K U) (α : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ U)
    (ζ : Representation ℂ K W) (β : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ W)
    (o y₀ : Ω) (N : Set (FreeMonoid (K ⊕ g))) (u : FreeMonoid (K ⊕ g)) (χ : ℂ) where
  H : Type w
  [grp : Group H]
  l : Type w
  [ring : LieRing l]
  [alg : LieAlgebra ℂ l]
  [red : HasCentralRadical ℂ l]
  Q : HarishChandraPair H l
  [compactRed : HasCentralRadical ℂ Q.group.Lie]
  e : PairEmbedding Q P
  e' : PairEmbedding M Q
  p : Type w
  [pr : LieRing p]
  [pa : LieAlgebra ℂ p]
  A : Splitting e p
  r : Type w
  [rr : LieRing r]
  [ra : LieAlgebra ℂ r]
  B : Splitting e' r
  r₀ : Type w
  [lr : LieRing r₀]
  [la : LieAlgebra ℂ r₀]
  B₀ : Splitting e' r₀
  V : Type w
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  π : Module.Dual ℂ Ω
  hπ : π y₀ = 1
  ν : Ω → LieCharacter ℂ l
  μ : ℂ → LieCharacter ℂ m
  c : m
  hl : IsGradingLine e' c μ
  hop : Opposite B₀ B c
  hν : ∀ h Z, ν o (Q.adjoint h Z) = ν o Z
  hν₀ : ∀ Y, ν o (Q.embedding Y) = 0
  σ : Representation ℂ H V
  ρ : ℂ → l →ₗ⁅ℂ⁆ Module.End ℂ V
  γ : ℂ → l →ₗ⁅ℂ⁆ Module.End ℂ V
  ε : Representation.IntertwiningMap (σ.comp e'.i) τ
  v : Representation.IntertwiningMap (κ.comp e.i) σ
  w : Representation.IntertwiningMap (ζ.comp e.i) σ
  h : IsCompactFamily Q B₀.j B₀.r μ (fun _ ↦ d) ρ ε
  he : IsCompactFamily Q B.j B.r μ (fun _ ↦ d) γ ε
  hg : IsFinitelyGeneratedLieAction (ρ (π o))
  hv : IsCompactFamily P A.j A.r ν (ρ ∘ π) α v
  hw : IsCompactFamily P A.j A.r ν (γ ∘ π) β w
  R : Set ι
  [fin : Fintype R]
  Δ : P₀.weylGroup → ℝ
  a : P₀.weylGroup → r
  L : Set l
  hi : ∀ y, (∀ i ∈ R, b.IsPos (P₀.weylGroupToPerm y i)) →
    HasWeightFiltration (γ (π o) (B.j (a y))) (γ (π o) '' L)
      (LinearMap.ker ε.toLinearMap) (innerWeights P₀ b J R ξ x χ Δ y)
  ho : ∀ C : Subrepresentation (joint σ (γ (π o))), C ≠ ⊥ →
    let Z := GK.quotient (X := ofActions (he.compatible (π o))) C
    let Y' := Parabolic.induction A.r (ν o) Z.compact Z.differential P e.i A.j
    HasWeightFiltration (Y'.obj.ρ u) (Y'.obj.ρ '' N) ⊤
      (outerWeights P₀ b R Δ fun y ↦
        exponents (Z.differential (B.j (a y))) (Z.differential '' L))

set_option maxHeartbeats 2600000 in
/-- Each such pair admits a regular specialization with injective pullback.

Blueprint: unitary_shimura.adjacent_stages
-/
theorem AdjacentStages.operator [HasCentralRadical ℂ g] [HasCentralRadical ℂ m]
    [HasCentralRadical ℂ P.group.Lie] [(joint τ d).IsIrreducible]
    (F : AdjacentStages P M τ d b J ξ x κ α ζ β o y₀ N u χ)
    (hξ : IsParabolicallyPositive P₀ b J (P₀.toLinearMap ξ))
    (hx : ∀ i, b.IsPos i → 0 ≤ x (P₀.root i))
    (hx' : ∀ i ∈ b.support, i ∉ J → 0 < x (P₀.root i))
    (ht : IsGKModule M τ d) (hm : M.group.FiniteMultiplicities τ)
    (ha : P.group.FiniteMultiplicities ζ) :
    ∃ T : Hom κ (α o) ζ (β o), Set.InjOn T.toLinearMap.dualMap (eigenforms (joint ζ (β o)) N u χ : Set _) ∧
      ∃ S : Set Ω, IsGenericAlong y₀ S ∧ IsRegularSpecialization
        (Algebra.adjoin ℂ (Set.range fun b : Module.Dual ℂ Ω ↦ (b : Ω → ℂ))) S o α β T := by
  rcases F with @⟨H,grp,l,ring,alg,red,Q,compactRed,e,e',p,pr,pa,A,r,rr,ra,B,
    r₀,lr,la,B₀,V,add,mod,π,hπ,ν,μ,c,hl,hop,hν,hν₀,σ,ρ,γ,ε,v,w,h,he,hg,hv,hw,R,
    fin,Δ,a,L,hi,ho⟩
  exact rank_one_step hξ hx hx' Δ A B B₀ hπ hl hop ht hm hg hν hν₀ h he hv hw ha a L hi ho

end Langlands.RealCoveringGroups.StandardIntegral
