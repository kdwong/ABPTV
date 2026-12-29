import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RootIwasawa
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RelativeAdapted
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.NonnegativeProjection

/-! # Constructing all auxiliary directions of a standard parabolic -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

variable (C : CartanRootData b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
variable {q : Type*} [LieRing q] [LieAlgebra ℂ q] {B : Splitting e q}
variable {J₀ : Type*} [Fintype J₀] {Z : J₀ → P.group.Lie}

set_option maxHeartbeats 3550000 in
/-- The root data are unchanged, the real compact image is unchanged,
and one integral grading serves for both Iwasawa decompositions.

Blueprint: unitary_shimura.root_presentation
-/
theorem CartanRootData.presentation [HasCentralRadical ℂ g]
    (ho : Opposite A B a)
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    (M : CompactRealForm P.group Z)
    (hz : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (ht : ∀ x, θ (e.b (C.H₀ (x,0))) = -e.b (C.H₀ (x,0)))
    {σ : g →ₗ⋆[ℂ] g} (hσ : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (had : ∀ v k, σ (P.adjoint (M.a k)⁻¹ (e.b (C.H₀ (v,0)))) =
      P.adjoint (M.a k)⁻¹ (e.b (C.H₀ (v,0))))
    (hr : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j)) :
    ∃ F : CartanPresentation b J A a i N, F.toCartanRootData = C ∧
      Set.range F.compact.a = Set.range M.a ∧ F.H' = e.b F.H₁ := by
  obtain ⟨D,E,hD,hE,ha,ha'⟩ := C.split_maps
  obtain ⟨T,G,U,L,hG,hU,hJ,hN⟩ := C.root_iwasawa ho hD hE ha ha' θ hi hK ht hc
  have h₁ (v) : E v = e.b (C.H₀ (v,0)) := by rw [hE,hD]
  have h₂ (v) : θ (E v) = -E v := by rw [h₁,ht]
  obtain ⟨δ,hδ,hδ'⟩ := hc
  have hp := C.minimal_positive_space θ hK ht ⟨δ,hδ,hδ'⟩ hδ
  rw [← h₁] at hp
  have hw := C.minimal_relative_weights E h₁ θ h₂ hδ
  obtain ⟨I,hI,z,V,d,c,k,M',he,horth,hA,_,hV⟩ := hw.relative_adapted δ ha' θ hK h₂
    (C.positive_sum hD hE hp) hi (C.negative_derived θ hK) M hz hσ hb hr
    (fun x t ↦ by rw [h₁,had])
  have hm : positivePart (E δ) = Submodule.span ℂ (A.positiveDirections a ∪ e.b '' N) := by
    rw [← C.hi]
    change positivePart (E δ) = Submodule.span ℂ (LinearMap.range i.toLinearMap : Set g)
    rw [Submodule.span_eq,hp]
  have hl (Y : g) (hy : ⁅E δ,Y⁆ = 0) : ⁅e.b a,Y⁆ = 0 := by
    rw [h₁] at hy
    rw [← C.h₀]
    exact C.interior_centralizer hδ hy C.x
  have hX (j : I) : ∃ Y, A.j Y = V j - P.embedding (z j) ∧
      A.r Y ∈ U.incl.range.normalizer := by
    obtain ⟨r,hp',h⟩ := hV j
    exact ho.nonnegative_projection (E δ) U.incl hU hm hl hp' h
  refine ⟨{
    toCartanRootData := C
    H' := e.b T
    S' := G
    S := Submodule.span ℂ (Set.range E)
    hI := hG
    hH := ⟨A.t T,A.jt T⟩
    m := U
    i₁ := U.incl
    hi₁ := hU
    H₁ := T
    S₁ := L
    S₂ := Submodule.span ℂ (Set.range D)
    hJ := hJ
    hn₁ := hN
    I := I
    z := z
    X₀ := V
    d₀ := d
    a₀ := c
    k₀ := k
    compact := M'
    orthogonal := horth
    hadapt := hA
    hX := hX },rfl,he,rfl⟩

end Langlands.RealCoveringGroups.StandardIntegral
