import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RegularWeylProducts
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.TransportLong

/-! # The long quotient from arbitrary nonzero regular Weyl factors -/

noncomputable section

open scoped Classical

open RootPairing TauCeti Representation
open Langlands.HarishChandra

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P : RootPairing ι ℝ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {J : Set ι} {ξ : X}
  {Q : ℕ → RelativeChamber P J ξ}
  {w v : ℕ → P.weylGroup} {n : ℕ}
  (h₀ : w 0 = 1) (hm : ∀ i < n, w (i+1) = v i * w i)
  (hl : (inversions P b (w n)).ncard =
    ∑ i ∈ Finset.range n, (inversions P b (v i)).ncard)
  (hw : ∀ i ≤ n, IsWeylChamber P J ξ b (w i) (Q i))


attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
  {K V g : Type*} [Group K] [AddCommGroup V] [Module ℂ V] [LieRing g] [LieAlgebra ℂ g]
  {ρ : Representation ℂ K V} {x u : Ω}
  {π : RelativeChamber P J ξ → Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {D : ∀ i j, Hom ρ (π i x) ρ (π j x)}
  (h : IsStandardSystem ρ π (fun i ↦ i.val) u x D)
  (B : ∀ i j, Hom ρ (π i x) ρ (π j x))
  (hb : ∀ i < n, B (Q i) (Q (i+1)) ≠ 0 ∧
    IsRegularAlong u x (π (Q i)) (π (Q (i+1))) (B (Q i) (Q (i+1))))

include h₀ hm hl hw h hb

set_option maxHeartbeats 3100000 in
/-- The universal simple quotient given by a relative longest product in any
compatible realizations, with arbitrary regular nonzero factors.

Blueprint: unitary_shimura.regular_long_quotient
-/
theorem regular_long_quotient [P.IsRootSystem] [P.flip.IsReduced]
    (hξ : IsParabolicallyPositive P b J (P.toLinearMap ξ))
    (he : ∀ i, i ∈ inversions P b (w n) ↔ b.IsPos i ∧ 0 < P.toLinearMap ξ (P.coroot i))
    (s t : RelativeChamber P J ξ) (hs : s.val = ∅) (ht : t.val = Finset.univ)
    (hk : IsGreatest {W : Subrepresentation (joint ρ (π s x)) | W ≠ ⊤} ((D s t).ker _ _))
    (hi : IsLeast {W : Subrepresentation (joint ρ (π t x)) | W ≠ ⊥} ((D s t).range _ _))
    (hu : ∀ F : Hom ρ (π s x) ρ (π t x), ∃! c : ℂ, F = c • (D s t))
    {L : HarishChandraPair K g} (U : RelativeChamber P J ξ → GK L)
    (a : ∀ i, (joint ρ (π i x)).Equiv (U i).obj.ρ) :
    let T := string (fun i j ↦ transport (a i) (a j) 1 (B i j)) Q n
    T ≠ 0 ∧
    T.ker _ _ = (U (Q 0)).radical ∧ T.range _ _ = (U (Q n)).socle ∧
    (U (Q 0)).head.obj.ρ.IsIrreducible ∧ (U (Q n)).socle.toRepresentation.IsIrreducible ∧
    (∃! α : Representation.Equiv (U (Q 0)).head.obj.ρ (U (Q n)).socle.toRepresentation,
      ∀ v, (α ((GK.projection (X := U (Q 0)) (U (Q 0)).radical).hom.hom v)).val = T v) ∧
    (∀ F : IntertwiningMap (U (Q 0)).obj.ρ (U (Q n)).obj.ρ, ∃! c : ℂ, F = c • T) ∧
    ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
      (σ : Representation ℂ (FreeMonoid (K ⊕ g)) Z), σ.IsIrreducible →
      ∀ q : IntertwiningMap (U (Q 0)).obj.ρ σ, Function.Surjective q →
        ∃! α : Representation.Equiv σ (T.range _ _).toRepresentation,
          ∀ v, (α (q v)).val = T v := by
  obtain ⟨hs',ht',hn,_⟩ := regular_long_product h₀ hm hl hw h B hb hξ he
  have es : s = Q 0 := Subtype.ext (hs.trans hs'.symm)
  have et : t = Q n := Subtype.ext (ht.trans ht'.symm)
  subst s t
  intro T
  have hT : T ≠ 0 := by
    intro hz
    unfold T at hz
    rw [transport_string B a (fun _ _ ↦ 1) (fun _ ↦ 1) Q n rfl (fun _ _ ↦ (one_mul _).symm)] at hz
    apply hn
    refine DFunLike.ext _ _ fun v ↦ (a (Q n)).injective ?_
    have e := DFunLike.congr_fun hz (a (Q 0) v)
    rw [transport_apply,Representation.Equiv.symm_apply_apply,one_smul] at e
    exact e.trans (map_zero (a (Q n))).symm
  exact ⟨hT,GK.transport_long (U (Q 0)) (U (Q n)) (a (Q 0)) (a (Q n)) (D (Q 0) (Q n)) hk hi hu T hT⟩

end Langlands.RealCoveringGroups.StandardIntegral
