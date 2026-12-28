import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.SplitStandardModules
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducingFamily
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberHalfSums
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberOpposition
import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.UnitaryTempered
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.InductionAtWalls
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberGradingLine

/-! # The rational system at an arbitrary Langlands parameter -/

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

set_option maxHeartbeats 14000000 in
/-- One temperedness test and the geometry of the walls suffice for the rational
family at a general inducing parameter.

Blueprint: unitary_shimura.tempered_standard_system
-/
theorem tempered_standard_system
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
      Nonempty (WallLevi.{u₀} (A i) (A k) (splitExtension C.inducingDirection) (complexWall r.val))) :
    let o : Ω₀ := 1 ⊗ₜ[ℝ] (⟨ξ,(mem_leviSpace _ _ _).mpr hξ.2.1⟩ : leviSpace P₀ R)
    ∃ μ : Ω₀ → LieCharacter ℂ (ℂ ⊗[ℝ] l₀), μ o = ν ∧
      (∀ z Y, μ z Y = ν Y +
        killingForm ℂ g (e.b (splitExtension C.inducingDirection (z-o))) (e.b Y)) ∧
      ∃ (σ : RelativeChamber P₀ R ξ → Ω₀ → g →ₗ⁅ℂ⁆ Module.End ℂ V₀)
        (_f : ∀ i, IsCompactFamily (ρ := ρ₀) (i := e.i) P (A i).j (A i).r
          μ (fun _ ↦ d) (σ i) ev₀) (U : ∀ i k, Hom ρ₀ (σ i o) ρ₀ (σ k o)),
        IsStandardSystem ρ₀ σ (fun i ↦ i.val) o o U ∧
        (∀ i, IsGenericAlong o {z | (joint ρ₀ (σ i z)).IsIrreducible}) ∧
        (∀ i, IsHarishChandraModule P ρ₀ (σ i o)) ∧
        (∀ (i j : RelativeChamber P₀ R ξ) k, i.val ⊆ j.val → j.val \ i.val = {k} →
          ∃ B : WallStage.{u₀} (A i) (A j) μ (complexWall k.val),
            B.Induces d (σ i) (σ j) ev₀ ev₀ o (U i j)) ∧
        IsGreatest {V : Subrepresentation (joint ρ₀ (σ s o)) | V ≠ ⊤} ((U s t).ker _ _) ∧
        IsLeast {V : Subrepresentation (joint ρ₀ (σ t o)) | V ≠ ⊥} ((U s t).range _ _) ∧
        ∀ T : Hom ρ₀ (σ s o) ρ₀ (σ t o), ∃! c : ℂ, T = c • (U s t) := by
  intro o
  have := P.finite
  have : Module.Finite ℝ X := Module.Finite.of_basis b.toWeightBasis
  obtain ⟨hc,hf,hp⟩ := C.inducing_properties ho W hA hd hk
  have hJ := C.inducing_family ho W hA hd hk
  have ha := (C.inducing_grade hμ).choose_spec
  have ho' : splitExtension C.inducingDirection o = a := by
    unfold o
    rw [splitExtension_tmul,one_smul]
    exact ha
  let ν₀ := gradingTwist hJ ν (-o)
  let μ := gradingTwist hJ ν₀
  have hv (Y) : ν₀ Y = ν Y - killingForm ℂ g (e.b a) (e.b Y) := by
    unfold ν₀
    rw [gradingTwist_apply,map_neg,ho',map_neg,map_neg,LinearMap.neg_apply,sub_eq_add_neg]
  have hz (z Y) : μ z Y = ν Y +
      killingForm ℂ g (e.b (splitExtension C.inducingDirection (z-o))) (e.b Y) := by
    unfold μ
    rw [gradingTwist_apply,hv,map_sub,ho',map_sub,map_sub,LinearMap.sub_apply]
    abel
  have h₀ : μ o = ν := by
    ext Y
    rw [hz,sub_self,map_zero,map_zero,map_zero,LinearMap.zero_apply,add_zero]
  have him (y) : (ν₀ (C.H₀ (y,0))).re = 0 := by
    rw [hv,hμ,Complex.sub_re,hRe,Complex.ofReal_re,sub_self]
  obtain ⟨k,D,π,hD₀,hr,hπ,hH,he⟩ :=
    C.opposition F ho W hA hi hi' hstab hξ hneg hρ
  have hD := hD₀.surjective
  obtain ⟨hd₀,hd₁⟩ := C.normalization F ho hρ k D hD hr hH he hneg hμ ν₀ him
  obtain ⟨ht₁,ht₂⟩ := htemp.unitary_pair (Z := fun y ↦ C.H₀ (y,0))
    (Z' := fun y ↦ F.H₀ (y,0)) (M := M) hE hd hZ hN k D hD π hr hπ hH
    (fun Y hY ↦ by rw [← he]; exact Submodule.subset_span ⟨Y,hY,rfl⟩)
  have hS : S.A F.x = -e.b a := by
    have hx : C.H₀ (F.x,0) = a := neg_injective ((hneg F.x).symm.trans F.h₀)
    rw [hA,hx]
  obtain ⟨σ,f,U,hU,_,_,_,hK,hR,_,_,_,_,_,_,hu,_⟩ :=
    split_standard_modules.{κ,γ,v,u₀,w₀,w₁,_,_,_,_,_,_,_,v} s t A hE.1.1
    ho ν₀ (gradingTwist_fixed hJ ν hν (-o)) (gradingTwist_compact hJ ν hν₀ (-o))
    hE.1.2.1 C.normalizedTrace F.normalizedTrace hξ C.inducingDirection hc hf hp ha hd₀ hd₁ ht₁ ht₂ W hS hstab hi hi'
    hs ht hop hstage
  have hy := (mem_leviSpace P₀ R ξ).mpr hξ.2.1
  have hst (i j : RelativeChamber P₀ R ξ) k (hij : i.val ⊆ j.val)
      (heq : j.val \ i.val = {k}) :
      Nonempty (WallStage.{u₀} (A i) (A j) μ (complexWall k.val)) := by
    obtain ⟨B⟩ := hstage i j k hij heq
    exact B.stage hJ ν₀ (gradingTwist_fixed hJ ν hν (-o)) (gradingTwist_compact hJ ν hν₀ (-o))
  obtain ⟨hC,hfac⟩ := induction_at_walls (ν := μ) (o := o) (w := o) s A hE.1.1 C
    hE.1.2.1 hs hy (by rw [h₀]; exact hν) (by rw [h₀]; exact hν₀) (gradingTwist_affine hJ ν₀)
    f hU (fun k ↦ complexWall k.val) (complexWall_one hy) hst
  have hslope (Y) : killingForm ℂ g (e.b a) (e.b Y) = μ o Y - μ 0 Y := by
    unfold μ
    rw [gradingTwist_zero,gradingTwist_apply,ho',add_sub_cancel_left]
  have L := C.grading_line S hS hstab (ν := μ) o hslope (gradingTwist_affine hJ ν₀)
  refine ⟨μ,h₀,hz,σ,f,U,hU,?_,hC,?_,hK,hR,hu⟩
  · intro i
    obtain ⟨j,c,hc'⟩ := hop i
    exact IsCompactFamily.simple_region L ho (gradingTwist_affine hJ ν₀) (f i) hc'
      hE.1.1 hE.1.2.1
  intro i j k hij heq
  obtain ⟨B⟩ := hst i j k hij heq
  exact ⟨B,hfac i j k hij heq B⟩

end Langlands.RealCoveringGroups.StandardIntegral
