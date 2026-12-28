import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.MinimalExpansion
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RealMinimalProjection
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RestrictedIwasawaConstruction

/-! # Restricted Iwasawa coordinates from a compact basis -/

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

universe w₁

variable {p' u' : Type*} [LieRing p'] [LieAlgebra ℂ p'] [LieRing u'] [LieAlgebra ℂ u']
  {B : Splitting e p'} {i' : u' →ₗ⁅ℂ⁆ g} {M : Set l}

set_option maxHeartbeats 2350000 in
/-- Construct the complete restricted coordinates from a compact basis
and homogeneous lifts in the quotient by the radical and split Cartan.

Blueprint: unitary_shimura.restricted_iwasawa_basis
-/
theorem CartanChamber.restricted_iwasawa_of_basis
    (F : CartanChamber.{w₁} b J B (-a) i' M)
    (hA : ∀ y, S.A y = -e.b (C.H₀ (y,0)))
    (hneg : ∀ y, F.H₀ (y,0) = -C.H₀ (y,0))
    (N' M' : Set g) (hi : Submodule.span ℂ (Set.range i') = Submodule.span ℂ N')
    (hω : ∀ i j : b.support, R.coroot' j (S.ω i) = if i = j then 1 else 0)
    (hind : LinearIndependent ℂ (fun j ↦ P.embedding (Z j)))
    (roots : ∀ Y ∈ N', ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = ((c * x (R.root h) : ℝ) : ℂ) • Y)
    (T : I → g) (γ₁ : I → X)
    (positive : ∀ j, γ₁ j = 0 ∨ ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧ γ₁ j = c • R.root h)
    (weights : ∀ x j, ⁅S.A x,T j⁆ = -(x (γ₁ j) : ℂ) • T j)
    (opposite : M' = Set.range fun j : {j // γ₁ j ≠ 0} ↦ T j.val)
    (lift : ∀ j, T j + P.embedding (Z j) ∈
      Submodule.span ℂ N' ⊔ Submodule.span ℂ (Set.range S.A))
    {σ : g →ₗ⋆[ℂ] g} (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (hk : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j))
    (had : ∀ x k, σ (P.adjoint (S.compact.a k)⁻¹ (S.A x)) =
      P.adjoint (S.compact.a k)⁻¹ (S.A x)) :
    ∃ W : RestrictedIwasawa S N' M', W.X = T ∧ W.γ = γ₁ ∧
      ∀ Y (c : I → ℂ), Y + ∑ j, c j • P.embedding (Z j) ∈
        Submodule.span ℂ N' ⊔ Submodule.span ℂ (Set.range S.A) ↔ ∀ j, W.r j Y = c j := by
  have hF (y) : S.A y = e.b (F.H₀ (y,0)) := by rw [hA,hneg,map_neg]
  obtain ⟨r,hr,he⟩ := F.minimal_expansion hF N' hi hω hind roots
  have hd := negative_coordinates_dual _ _ hr lift
  have ht := split_radicals_of_expansion S N' M' T γ₁ weights opposite r hd he
  have hn (Y) (hy : Y ∈ M') : ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = -((c * x (R.root h) : ℝ) : ℂ) • Y := by
    rw [opposite] at hy
    obtain ⟨j,rfl⟩ := hy
    obtain ⟨h,c,hh,hc,hγ⟩ := (positive j.val).resolve_left j.property
    exact ⟨h,c,hh,hc,fun x ↦ by rw [weights,hγ,map_smul,smul_eq_mul]⟩
  have ha (x) : σ (S.A x) = S.A x := by simpa using had x 1
  have hreal (x k j) := S.real_minimal_projection _ _ roots hn ht hr hb ha hk (had x k) j
  obtain ⟨W,hW,hγ,h₀⟩ := C.restricted_iwasawa hA N' M' roots T γ₁ positive weights opposite
    r hd hreal he
  exact ⟨W,hW,hγ,by rw [h₀]; exact hr⟩

end Langlands.RealCoveringGroups.StandardIntegral
