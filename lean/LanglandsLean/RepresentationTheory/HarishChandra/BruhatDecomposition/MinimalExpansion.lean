import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.MinimalComplement
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.FundamentalProjection
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalKilling
import LanglandsLean.RepresentationTheory.HarishChandra.Jets.ComplementCoordinates

/-! # The linear Iwasawa expansion from the minimal parabolic -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

variable (C : CartanChamber.{w₀} b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

variable {I : Type*} [Fintype I] {Z : I → P.group.Lie} {S : SplitCartan P b Z}

set_option maxHeartbeats 2200000 in
/-- The signed compact projection and the split projection given by the Killing form.

Blueprint: unitary_shimura.minimal_expansion
-/
theorem CartanChamber.minimal_expansion (hA : ∀ y, S.A y = e.b (C.H₀ (y,0)))
    (N' : Set g) (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ N')
    (hω : ∀ i j : b.support, R.coroot' j (S.ω i) = if i = j then 1 else 0)
    (hind : LinearIndependent ℂ (fun j ↦ P.embedding (Z j)))
    (roots : ∀ Y ∈ N', ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = ((c * x (R.root h) : ℝ) : ℂ) • Y) :
    ∃ r : I → Dual ℂ g, (∀ Y (c : I → ℂ), Y + ∑ j, c j • P.embedding (Z j) ∈
        Submodule.span ℂ N' ⊔ Submodule.span ℂ (Set.range S.A) ↔ ∀ j, r j Y = c j) ∧
      ∀ Y, ∃ V ∈ Submodule.span ℂ N', Y =
      V + (∑ j : b.support, (-killingForm ℂ g (S.A (S.d j)) Y) • (-S.A (R.coroot' j))) -
      ∑ j, r j Y • P.embedding (Z j) := by
  obtain ⟨r,hr⟩ := complement_coordinates _ _ (C.minimal_complement hA N' hi roots) hind
  refine ⟨r,hr,fun Y ↦ ?_⟩
  obtain ⟨V,hv,W,hw,he⟩ := Submodule.mem_sup.mp ((hr Y (fun j ↦ r j Y)).mpr (fun _ ↦ rfl))
  have hk (j : b.support) : killingForm ℂ g (S.A (S.d j)) W =
      killingForm ℂ g (S.A (S.d j)) Y := by
    have hz := S.radical_killing roots (fun x ↦ S.abelian _ (S.split (S.d j)) _ (S.split x)) hv
    have hf := congrArg (killingForm ℂ g (S.A (S.d j))) he
    simpa only [map_add,map_sum,map_smul,hz,zero_add,S.orthogonal _ (S.sub (S.split (S.d j))),
      smul_zero,Finset.sum_const_zero,add_zero] using hf
  refine ⟨V,hv,eq_sub_iff_add_eq.mpr ?_⟩
  rw [← he]
  simp only [neg_smul,smul_neg,neg_neg,← hk]
  exact congrArg (V + ·) (S.fundamental_projection hω hw)

end Langlands.RealCoveringGroups.StandardIntegral
