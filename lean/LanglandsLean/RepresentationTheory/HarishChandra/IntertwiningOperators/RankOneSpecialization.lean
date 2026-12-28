import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.AdjacentPullback
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.CompactQuotient
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RegularAdjacent
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily

/-! # Induction of a nonzero inner regular specialization -/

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

variable {H₀ H K p r m l g E V Z : Type*} [Group H₀] [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing r] [LieAlgebra ℂ r]
  [LieRing m] [LieAlgebra ℂ m] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {M : HarishChandraPair H₀ m}
  {e : PairEmbedding Q P} {e' : PairEmbedding M Q}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  (A : Splitting e p) (B : Splitting e' r)
  {Ω U W F : Type*} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup F] [Module ℂ F]
  {ν : Ω → LieCharacter ℂ l} {μ : Ω → LieCharacter ℂ m}
  {τ : Representation ℂ H₀ E} {d : m →ₗ⁅ℂ⁆ Module.End ℂ E} [(joint τ d).IsIrreducible]
  {σ : Representation ℂ H V} {ρ : Ω → l →ₗ⁅ℂ⁆ Module.End ℂ V}
  {η : Representation ℂ H F} {γ : Ω → l →ₗ⁅ℂ⁆ Module.End ℂ F}
  {κ : Representation ℂ K U} {α : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ U}
  {ζ : Representation ℂ K W} {β : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ W}
  {π : Representation ℂ H Z} {δ : l →ₗ⁅ℂ⁆ Module.End ℂ Z}
  {ε : Representation.IntertwiningMap (η.comp e'.i) τ}
  {v : Representation.IntertwiningMap (κ.comp e.i) σ}
  {w : Representation.IntertwiningMap (ζ.comp e.i) η}
  {D : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {o : Ω}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include hξ hx hx'

set_option maxHeartbeats 2600000 in
/-- The induced regular specialization is detected on the outer ordinary eigenforms.

Blueprint: unitary_shimura.rank_one_specialization
-/
theorem rank_one_specialization
    (hν : ∀ h Z, ν o (Q.adjoint h Z) = ν o Z) (hν₀ : ∀ Y, ν o (Q.embedding Y) = 0)
    (h : IsGKModule Q σ (ρ o)) (he : IsCompactFamily Q B.j B.r μ (fun _ ↦ d) γ ε)
    (hv : IsCompactFamily P A.j A.r ν ρ α v) (hw : IsCompactFamily P A.j A.r ν γ β w)
    (ha : P.group.FiniteMultiplicities ζ)
    (f : Hom σ (ρ o) η (γ o)) (hf : f ≠ 0) (hreg : IsRegularSpecialization D S o ρ γ f)
    (q : Hom η (γ o) π δ) (hex : Function.Exact f q) (hq : Function.Surjective q)
    (a : P₀.weylGroup → r) (L : Set l) {N : Set (FreeMonoid (K ⊕ g))} {u : FreeMonoid (K ⊕ g)}
    (hi : ∀ y, (∀ i ∈ R, b.IsPos (P₀.weylGroupToPerm y i)) →
      HasWeightFiltration (γ o (B.j (a y))) (γ o '' L)
        (LinearMap.ker ε.toLinearMap) (innerWeights P₀ b J R ξ x χ Δ y))
    (ho : let Y' := Parabolic.induction A.r (ν o) π δ P e.i A.j
          HasWeightFiltration (Y'.obj.ρ u) (Y'.obj.ρ '' N) ⊤
            (outerWeights P₀ b R Δ fun y ↦ exponents (δ (B.j (a y))) (δ '' L))) :
    ∃ T : Hom κ (α o) ζ (β o), IsRegularSpecialization D S o α β T ∧
      Set.InjOn T.toLinearMap.dualMap (eigenforms (joint ζ (β o)) N u χ : Set _) ∧
      ∀ y, w (T y) = f (v y) := by
  apply regular_adjacent A.j A.r ν ρ γ α β A.sum hv.compatible hw.compatible ha v w
    hv.parabolic hw.parabolic hw.separates hw.full f hreg hv.separates hv.full
  apply A.induced_pullback (ν o) hν hν₀ h (he.compatible o) f q hex hq ho
  apply outer_strict
  intro y hy t ht
  exact B.compact_exponent (μ o) (he.compatible o) ε (he.parabolic o) he.separates he.full
    f hf q hq hex.apply_apply_eq_zero (hi y hy) (hξ.inner_strict hx hx' hy) ht

end Langlands.RealCoveringGroups.StandardIntegral
