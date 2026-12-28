import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.InnerGroup
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanMonoform
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactRealGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalWallLevi

/-! # Minimal refinements of a standard parabolic -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ κ γ ε

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  {b : R.Base} {J : Set ι} [Fintype J]
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

local notation "D" => (Dual ℝ X × Dual ℝ X)

/-- The root decomposition, the split coordinates and their compact representatives.

Blueprint: unitary_shimura.cartan_root_data
-/
structure CartanRootData (b : R.Base) (J : Set ι) (A : Splitting e p)
    (a : l) (i : u →ₗ⁅ℂ⁆ g) (N : Set l) where
  hi : Submodule.span ℂ (Set.range i) =
    Submodule.span ℂ (A.positiveDirections a ∪ e.b '' N)
  H₀ : D → l
  x : Dual ℝ X
  h₀ : H₀ (x,0) = a
  hb : ∀ X : g, ∃ y W Z, X = e.b (H₀ y) + i W + P.embedding Z
  hx : IsParabolicallyPositive R.flip b.flip J x
  simple : ∀ j : b.support, ∃ k, ∀ y,
    P.adjoint k (e.b (H₀ y)) = e.b (H₀ (splitPull R (RootPairing.weylGroup.ofIdx R j) y))
  s : Type γ
  [sLie : LieRing s]
  [sAlg : LieAlgebra ℂ s]
  [sFin : FiniteDimensional ℂ s]
  [sKill : IsKilling ℂ s]
  j : s →ₗ⁅ℂ⁆ g
  t : LieSubalgebra ℂ s
  [cartan : t.IsCartanSubalgebra]
  Δ : t
  Z : D → t
  hZ : ∀ y, j (Z y) = e.b (H₀ y)
  hr : IsCartanRefinement j t Δ i Z
  ht₀ : ∀ X : t, ∃ Y, A.j Y = j X
  hn₀ : ∀ X : positiveRootSubalgebra t Δ, ∃ Y, A.j Y = j X
  hj : ∀ X : g, ∃ Y : s, ∀ Z, ⁅X - j Y,j Z⁆ = 0
  injective : Function.Injective j
  inner : ∀ k, ∃ a ∈ innerGroup s, ∀ X, P.adjoint k (j X) = j (a X)
  decomposition : ∀ H : t, ∃ W : t, (∃ U, j W = P.embedding U) ∧
    ∃ x y, H = W + Z (x,0) + Complex.I • Z (y,0)
  compatible : ∃ B : (IsKilling.rootSystem t).Base, ∀ k ∈ B.support, ∃ v : X,
    (v = 0 ∨ ∃ i, b.IsPos i ∧ ∃ c : ℝ, 0 ≤ c ∧ v = c • R.root i) ∧
    ∀ y, k.val (Z y) = splitValue y v
  restricted : ∀ i : b.support, ∃ k : t.root, ∀ y, k.val (Z (y,0)) = (y (R.root i) : ℂ)

attribute [instance] CartanRootData.sLie CartanRootData.sAlg CartanRootData.sFin
  CartanRootData.sKill CartanRootData.cartan

/-- The Cartan refinement equipped with the auxiliary Iwasawa gradings and directions.

Blueprint: unitary_shimura.cartan_presentation
-/
structure CartanPresentation (b : R.Base) (J : Set ι) (A : Splitting e p)
    (a : l) (i : u →ₗ⁅ℂ⁆ g) (N : Set l) extends CartanRootData b J A a i N where
  H' : g
  S' : Finset g
  S : Submodule ℂ g
  hI : Osborne.IsIwasawa P i S H' S'
  hH : ∃ Y, A.j Y = H'
  m : Type ε
  [mLie : LieRing m]
  [mAlg : LieAlgebra ℂ m]
  i₁ : m →ₗ⁅ℂ⁆ l
  hi₁ : Submodule.span ℂ (Set.range i₁) = Submodule.span ℂ N
  H₁ : l
  S₁ : Finset l
  S₂ : Submodule ℂ l
  hJ : Osborne.IsIwasawa Q i₁ S₂ H₁ S₁
  hn₁ : ∀ Y ∈ S₂, Y ∈ i₁.range.normalizer
  I : Type
  [fin : Fintype I]
  z : I → P.group.Lie
  X₀ : I → g
  d₀ : I → I → I → ℝ
  a₀ : I → I → I → ℝ
  k₀ : I
  compact : CompactRealForm P.group z
  orthogonal : ∀ k : K, ∃ U : I → I → ℂ,
    (∀ j l, (∑ i, U i j * U i l) = if j = l then 1 else 0) ∧
    ∀ i, P.adjoint k (P.embedding (z i)) = ∑ j, U i j • P.embedding (z j)
  hadapt : Casimir.IsAdapted P z X₀ d₀ a₀ k₀
  hX : ∀ k, ∃ Y, A.j Y = X₀ k - P.embedding (z k) ∧ A.r Y ∈ i₁.range.normalizer

attribute [instance] CartanPresentation.mLie CartanPresentation.mAlg CartanPresentation.fin

/-- A presentation with a common minimal half trace and all simple wall Levis.

Blueprint: unitary_shimura.cartan_chamber
-/
structure CartanChamber (b : R.Base) (J : Set ι) (A : Splitting e p)
    (a : l) (i : u →ₗ⁅ℂ⁆ g) (N : Set l) extends CartanPresentation b J A a i N where
  r : D → ℂ
  wallLevis : ∀ j : b.support, Nonempty (MinimalWallLevi.{w₀} P i (fun y ↦ e.b (H₀ y)) r
    (splitPull R (RootPairing.weylGroup.ofIdx R j)))

end Langlands.RealCoveringGroups.StandardIntegral
