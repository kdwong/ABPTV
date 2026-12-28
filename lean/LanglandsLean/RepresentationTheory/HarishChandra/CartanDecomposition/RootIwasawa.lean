import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootHeight
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RootLeviCentre
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalRelativeWeights
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LeviPositiveIwasawa

/-! # Integral Iwasawa decompositions of the group and the given Levi -/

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

set_option maxHeartbeats 3550000 in
/-- A single element of the split subspace gives the two integral gradings.

Blueprint: unitary_shimura.root_iwasawa
-/
theorem CartanRootData.root_iwasawa [HasCentralRadical ℂ g]
    (ho : Opposite A B a)
    {D : Dual ℝ X →ₗ[ℝ] l} {E : Dual ℝ X →ₗ[ℝ] g}
    (hD : ∀ x, D x = C.H₀ (x,0)) (hE : ∀ x, E x = e.b (D x))
    (ha : ∀ x y, ⁅D x,D y⁆ = 0) (ha' : ∀ x y, ⁅E x,E y⁆ = 0)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (ht : ∀ x, θ (e.b (C.H₀ (x,0))) = -e.b (C.H₀ (x,0)))
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re) :
    ∃ (T : l) (G : Finset g) (M : LieSubalgebra ℂ l) (F : Finset l),
      Osborne.IsIwasawa P i (Submodule.span ℂ (Set.range E)) (e.b T) G ∧
      Submodule.span ℂ (Set.range M.incl) = Submodule.span ℂ N ∧
      Osborne.IsIwasawa Q M.incl (Submodule.span ℂ (Set.range D)) T F ∧
      ∀ X ∈ Submodule.span ℂ (Set.range D), X ∈ M.incl.range.normalizer := by
  have := P.finite
  have h₁ (v) : E v = e.b (C.H₀ (v,0)) := by rw [hE,hD]
  have h₂ (v) : θ (E v) = -E v := by rw [h₁,ht]
  obtain ⟨T,hT,hg,hn⟩ := C.root_height hD θ hi hK ht hc
  have hp : positivePart (e.b T) = Submodule.span ℂ (A.positiveDirections a ∪ e.b '' N) := by
    rw [← C.hi]
    change positivePart (e.b T) = Submodule.span ℂ (LinearMap.range i.toLinearMap : Set g)
    rw [Submodule.span_eq,hg]
  obtain ⟨δ,hδ,hδ'⟩ := hc
  have hh := C.minimal_positive_space θ hK ht ⟨δ,hδ,hδ'⟩ hδ
  have hq := hh
  rw [← h₁] at hq
  have hs := C.positive_sum hD hE hq
  have hf := split_fixed_algebra δ ha' θ hK h₂ hs
  have hw := C.minimal_relative_weights E h₁ θ h₂ hδ
  have hz (x) (hx : x ∈ center ℂ g) (hx' : θ x = -x) (k) : P.adjoint k x = x := by
    have hm : x ∈ center ℂ g ⊓ derivedSeries ℂ g 1 := ⟨hx,C.negative_derived θ hK x hx'⟩
    rw [TauCeti.center_inf_derivedSeries_eq_bot ℂ g,LieSubmodule.mem_bot] at hm
    rw [hm,map_zero]
  have hv : e.b T ∈ Submodule.span ℂ (Set.range E) := by
    obtain ⟨v,w,rfl⟩ := complex_span_parts hT
    rw [map_add,map_smul,← hE,← hE]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨v,rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w,rfl⟩))
  rw [← hq,hg] at hs
  obtain ⟨⟨G,hG⟩,_⟩ := hw.positive_iwasawa ha' θ hi hf h₂ hv hz hg hn (by
    intro X
    obtain ⟨x,y,Y,hY,U,he⟩ := hs X
    exact ⟨_,Submodule.add_mem _ (Submodule.subset_span ⟨x,rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨y,rfl⟩)),Y,hY,U,he⟩)
  have hM := hw.restrict_centralizer (z := C.x) e.faithful (fun v ↦ (hE v).symm)
    (fun X ↦ by rw [h₁,C.h₀,ho.centralizer];simp only [eq_comm])
  have hb : θ (e.b a) = -e.b a := by rw [← C.h₀,ht]
  obtain ⟨M,F,hF,hJ,hN⟩ := ho.levi_positive_iwasawa hM ha θ hi hf hb (fun x ↦ by rw [hD,ht])
    (C.levi_negative_fixed ho θ hK ht hh) hT hp hn (by
      intro X
      obtain ⟨x,y,Y,hY,U,he⟩ := hs X
      refine ⟨D x + Complex.I • D y,Submodule.add_mem _ (Submodule.subset_span ⟨x,rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨y,rfl⟩)),Y,hY,U,?_⟩
      rw [map_add,map_smul,← hE,← hE,he])
  exact ⟨T,G,M,F,hG,hF,hJ,hN⟩

end Langlands.RealCoveringGroups.StandardIntegral
