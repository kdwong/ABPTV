import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.TemperedStandardSystem
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeylInductions
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylGallery
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.RegularLongQuotient
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraEquiv

/-! # The factorization of the long operator by induction at the walls -/

noncomputable section

open scoped Classical
open TensorProduct Module
open RootPairing TauCeti LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

universe κ γ v

variable {K : Type κ} {g : Type γ} {E : Type v} {H l₀ u u' : Type*}
  [LieRing u'] [LieAlgebra ℂ u'] [Module.Finite ℂ u'] [LieModule.IsNilpotent u' u'] [Group H] [Group K]
  [LieRing l₀] [LieAlgebra ℝ l₀] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H (ℂ ⊗[ℝ] l₀)} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ (ℂ ⊗[ℝ] l₀)] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  {τ : Representation ℂ H E} {d : (ℂ ⊗[ℝ] l₀) →ₗ⁅ℂ⁆ Module.End ℂ E}
  [(joint τ d).IsIrreducible]
  {a : (ℂ ⊗[ℝ] l₀)}

variable {ι₀ : Type} {X Y : Type*} [Fintype ι₀]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι₀ ℝ X Y} [P₀.IsRootSystem] [P₀.IsCrystallographic] [P₀.IsReduced] [P₀.flip.IsReduced]
  {b : P₀.Base} {R : Set ι₀} [Fintype R] {ξ ρM : X}
variable
  {p : RelativeChamber P₀ R ξ → Type*} [∀ i, LieRing (p i)] [∀ i, LieAlgebra ℂ (p i)]
  (s t : RelativeChamber P₀ R ξ) (A : ∀ i, Splitting e (p i))
  (ν : LieCharacter ℂ (ℂ ⊗[ℝ] l₀))

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "V₀" => (CompactInduction.space P.group e.i τ).toSubmodule
local notation "ρ₀" => (CompactInduction.space P.group e.i τ).toRepresentation
local notation "ev₀" => (CompactInduction.evaluation P.group e.i τ)

universe u₀ w₀ w₁

variable {J₀ : Type} [Fintype J₀] {Z : J₀ → P.group.Lie}
variable {i : u →ₗ⁅ℂ⁆ g} {i' : u' →ₗ⁅ℂ⁆ g} {N M : Set (ℂ ⊗[ℝ] l₀)}

local notation "Ω₀" => (ℂ ⊗[ℝ] (leviSpace P₀ R))

set_option maxHeartbeats 16500000 in
/-- A length-additive relative longest expression, induction at each wall and
the simple quotient on the specified conjugated normalized inductions.

Blueprint: unitary_shimura.factorization_by_walls
-/
theorem factorization_by_walls
    (ho : Opposite (A s) (A t) a)
    (hstab : ∀ k, P.adjoint k (e.b a) = e.b a → ∃ h, k = e.i h)
    (hν : ∀ k X, ν (Q.adjoint k X) = ν X) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (C : CartanChamber.{w₀} b R (A s) a i N)
    (F : CartanChamber.{w₁} b R (A t) (-a) i' M)
    (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ))
    (hμ : ∀ y, killingForm ℂ g (e.b a) (e.b (C.H₀ (y,0))) = (y ξ : ℂ))
    (hRe : ∀ y, (ν (C.H₀ (y,0))).re = y ξ)
    (hneg : ∀ y, F.H₀ (y,0) = -C.H₀ (y,0))
    (hρ : IsNilradicalHalfSum N (fun y ↦ C.H₀ (y,0)) ρM)
    {L : Type*} [Group L] {r : L →* H}
    (hd : ∀ f : Q.group.Coord, (∀ k, Q.group.point (r k) f = 0) → f = 0)
    (hZ : ∀ y, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = C.H₀ (y,0))
    (hN : ∀ Y ∈ N, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = Y)
    (hE : IsUnitarizableHarishChandraModule Q r τ d)
    (htemp : HasTemperedExponents P₀ R ρM (fun y ↦ d (C.H₀ (y,0))) (d '' N))
    {negRoots posRoots : Set g} {S : SplitCartan P b Z}
    (W : RestrictedIwasawa S negRoots posRoots) (hA : ∀ y, S.A y = -e.b (C.H₀ (y,0)))
    (hk : ∀ k, ∃ l, S.compact.a l = e.i (r k))
    (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ posRoots)
    (hi' : Submodule.span ℂ (Set.range i') = Submodule.span ℂ negRoots)
    (hs : s.val = ∅) (ht : t.val = Finset.univ)
    (hop : ∀ i, ∃ j c, Opposite (A i) (A j) c)
    (hstage : ∀ (i k : RelativeChamber P₀ R ξ) r, i.val ⊆ k.val → k.val \ i.val = {r} →
      Nonempty (WallLevi.{u₀} (A i) (A k) (splitExtension C.inducingDirection) (complexWall r.val)))
    (k : RelativeChamber P₀ R ξ → K) :
    let X' := fun i ↦ induction (A i).r ν τ d P ((PairEmbedding.inner P (k i)).comp e).i
      ((A i).conjugate (k i)).j
    let o : Ω₀ := 1 ⊗ₜ[ℝ] (⟨ξ,(mem_leviSpace _ _ _).mpr hξ.2.1⟩ : leviSpace P₀ R)
    let n := t.val.card
    ∃ μ : Ω₀ → LieCharacter ℂ (ℂ ⊗[ℝ] l₀), μ o = ν ∧
      (∀ z Y, μ z Y = ν Y +
        killingForm ℂ g (e.b (splitExtension C.inducingDirection (z-o))) (e.b Y)) ∧
      ∃ (σ : RelativeChamber P₀ R ξ → Ω₀ → g →ₗ⁅ℂ⁆ Module.End ℂ V₀)
        (_f : ∀ i, IsCompactFamily (ρ := ρ₀) (i := e.i) P (A i).j (A i).r
          μ (fun _ ↦ d) (σ i) ev₀) (D : ∀ i k, Hom ρ₀ (σ i o) ρ₀ (σ k o)),
        IsStandardSystem ρ₀ σ (fun i ↦ i.val) o o D ∧
        (∀ i, IsGenericAlong o {z | (joint ρ₀ (σ i z)).IsIrreducible}) ∧
        ∃ a' : ∀ i, (joint ρ₀ (σ i o)).Equiv (X' i).obj.ρ,
          (∀ i v, compact_evaluation P ((PairEmbedding.inner P (k i)).comp e).i
            ((A i).conjugate (k i)).j (A i).r ν τ d (a' i v) = ev₀ ((ρ₀) (k i)⁻¹ v)) ∧
          (∀ i, harishChandra P (X' i)) ∧
          ∃ (L : ℕ → RelativeChamber P₀ R ξ) (u v : ℕ → P₀.weylGroup),
          L 0 = s ∧ L n = t ∧ (∀ j, IsWeylChamber P₀ R ξ b (u j) (L j)) ∧
          u 0 = 1 ∧ (∀ j < n, u (j+1) = v j * u j) ∧
          (inversions P₀ b (u n)).ncard = (∑ j ∈ Finset.range n, (inversions P₀ b (v j)).ncard) ∧
          (∀ i, i ∈ inversions P₀ b (u n) ↔ b.IsPos i ∧ 0 < P₀.toLinearMap ξ (P₀.coroot i)) ∧
          (∀ j < n, (L j).val ⊆ (L (j+1)).val ∧
            ∃ r : ↥(relativeWalls P₀ R ξ), (L (j+1)).val \ (L j).val = {r} ∧
              inversions P₀ b (v j) = P₀.weylGroupToPerm (u j) '' {i |
                0 < P₀.toLinearMap ξ (P₀.coroot i) ∧ relativeForm P₀ R ξ i = r.val} ∧
              ∃ B : WallStage.{u₀} (A (L j)) (A (L (j+1))) μ (complexWall r.val),
                B.Induces d (σ (L j)) (σ (L (j+1))) ev₀ ev₀ o (D (L j) (L (j+1)))) ∧
          let T := fun i j ↦ transport (a' i) (a' j) 1 (D i j)
          T (L 0) (L n) = string T L n ∧
          ∀ B : ∀ i j, Hom ρ₀ (σ i o) ρ₀ (σ j o),
            (∀ j < n, B (L j) (L (j+1)) ≠ 0 ∧
              IsRegularAlong o o (σ (L j)) (σ (L (j+1))) (B (L j) (L (j+1)))) →
          let V := string (fun i j ↦ transport (a' i) (a' j) 1 (B i j)) L n
          V ≠ 0 ∧
          V.ker _ _ = (X' (L 0)).radical ∧ V.range _ _ = (X' (L n)).socle ∧
          (X' (L 0)).head.obj.ρ.IsIrreducible ∧ (X' (L n)).socle.toRepresentation.IsIrreducible ∧
          (∃! α : Representation.Equiv (X' (L 0)).head.obj.ρ (X' (L n)).socle.toRepresentation,
            ∀ v, (α ((GK.projection (X := X' (L 0)) (X' (L 0)).radical).hom.hom v)).val = V v) ∧
          (∀ F : IntertwiningMap (X' (L 0)).obj.ρ (X' (L n)).obj.ρ, ∃! c : ℂ, F = c • V) ∧
          ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
            (σ : Representation ℂ (FreeMonoid (K ⊕ g)) Z), σ.IsIrreducible →
            ∀ q : IntertwiningMap (X' (L 0)).obj.ρ σ, Function.Surjective q →
              ∃! α : Representation.Equiv σ (V.range _ _).toRepresentation,
                ∀ v, (α (q v)).val = V v := by
  intro X' o n
  obtain ⟨μ,h₀,hμ',σ,f,D,hD,hgen,hC,hfac,hK,hR,hu⟩ :=
    tempered_standard_system s t A ν ho hstab hν hν₀ C F hξ hμ hRe hneg hρ
      hd hZ hN hE htemp W hA hk hi hi' hs ht hop hstage
  have h' := weyl_inductions A f hD k hξ
  rw [h₀] at h'
  obtain ⟨a',ha,h₁,_,hp,_⟩ := h'
  obtain ⟨L,hg,hv,hl,hl',hw,hu₀,hm,hℓ,hstep⟩ := weyl_gallery hξ s t hs
  have hend : (L n).val = Finset.univ := by rw [show L n = t from hl',ht]
  have he (i) : i ∈ inversions P₀ b (hg n) ↔ b.IsPos i ∧ 0 < P₀.toLinearMap ξ (P₀.coroot i) := by
    refine ⟨fun hi ↦ ⟨((mem_inversions P₀ b _ i).mp hi).1,
      inverted_at_wall hξ (hw n) hi⟩,?_⟩
    rintro ⟨_,hpos⟩
    have hmem : relativeForm P₀ R ξ i ∈ relativeWalls P₀ R ξ :=
      (mem_relativeWalls _ _ _ _).mpr ⟨i,hpos,rfl⟩
    apply ((hw n).2 i hpos ⟨_,hmem⟩ rfl).mp
    rw [hend]
    exact Finset.mem_univ _
  refine ⟨μ,h₀,hμ',σ,f,D,hD,hgen,a',ha,fun i ↦ GK.harish_chandra_equiv (X' i) (hC i) (a' i),
    L,hg,hv,hl,hl',hw,hu₀,hm,hℓ,he,?_,?_,?_⟩
  · intro j hj
    obtain ⟨hij,r,hr,hi⟩ := hstep j hj
    exact ⟨hij,r,hr,hi,hfac _ _ _ hij hr⟩
  · exact increasing_string _ Subtype.val h₁ hp L n (fun i h ↦ (hstep i h).1)
  · intro B hB
    exact regular_long_quotient (Q := L) (w := hg) (v := hv) (n := n) hu₀ hm hℓ
      (fun j _ ↦ hw j) hD B hB hξ he s t hs ht hK hR hu X' a'

end Langlands.RealCoveringGroups.StandardIntegral
