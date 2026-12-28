import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.DeterminantBasis
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AmbientMultiplicities

/-! # Completion of restricted Iwasawa coordinates -/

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
/-- The linear Iwasawa expansion and the homogeneous generators suffice.
The determinant coordinates and all their multiplicities are constructed.

Blueprint: unitary_shimura.restricted_iwasawa_construction
-/
theorem CartanChamber.restricted_iwasawa (hA : ∀ y, S.A y = -e.b (C.H₀ (y,0)))
    (N' M' : Set g)
    (roots : ∀ Y ∈ N', ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = ((c * x (R.root h) : ℝ) : ℂ) • Y)
    (T : I → g) (γ₁ : I → X)
    (positive : ∀ j, γ₁ j = 0 ∨ ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧ γ₁ j = c • R.root h)
    (weights : ∀ x j, ⁅S.A x,T j⁆ = -(x (γ₁ j) : ℂ) • T j)
    (opposite : M' = Set.range fun j : {j // γ₁ j ≠ 0} ↦ T j.val)
    (r : I → Dual ℂ g) (dual : ∀ i j, r j (T i) = if i = j then 1 else 0)
    (real : ∀ x k j, (r j (P.adjoint (S.compact.a k)⁻¹ (S.A x))).im = 0)
    (expansion : ∀ Y, ∃ V ∈ Submodule.span ℂ N', Y =
      V + (∑ j : b.support, (-killingForm ℂ g (S.A (S.d j)) Y) • (-S.A (R.coroot' j))) -
      ∑ j, r j Y • P.embedding (Z j)) :
    ∃ B : RestrictedIwasawa S N' M', B.X = T ∧ B.γ = γ₁ ∧ B.r = r := by
  let δ := b.toWeightBasis.constr ℝ (fun _ ↦ (1 : ℝ))
  have hδ (j) (hj : j ∈ b.support) : 0 < δ (R.root j) := by
    have he : δ (b.toWeightBasis ⟨j,hj⟩) = 1 := Basis.constr_basis _ _ _ _
    rw [b.toWeightBasis_apply] at he
    rw [he]
    exact zero_lt_one
  have ht := split_radicals_of_expansion S N' M' T γ₁ weights opposite r dual expansion
  obtain ⟨n,f,p,α,c,hp,hs,hn,hX,hf,hα,hc,hw⟩ :=
    determinant_basis S N' M' hδ roots T γ₁ positive weights opposite r dual ht
  let D := insert (1 : ℝ) (Finset.univ.image c)
  have hd (i) : c i ∈ D := Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i))
  have h₁ : (1 : ℝ) ∈ D := Finset.mem_insert_self _ _
  have hD (d) (h : d ∈ D) : 0 < d := by
    rcases Finset.mem_insert.mp h with rfl | h
    · exact zero_lt_one
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact hc i
  obtain ⟨hinv,hpos⟩ := C.radial_multiplicities hA D h₁ hD
  have hcount := S.radial_count hδ f p hp hf α c hα hc hw D hd hD
  exact ⟨⟨roots,T,γ₁,positive,weights,opposite,r,dual,real,expansion,
    n,f,p,hp,hs,hn,hX,S.radialMultiplicity D,hinv,hpos,α,c,hcount,hw⟩,rfl,rfl,rfl⟩

end Langlands.RealCoveringGroups.StandardIntegral
