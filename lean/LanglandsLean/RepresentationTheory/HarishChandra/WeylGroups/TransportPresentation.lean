import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanChamber
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.IwasawaTransport
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositeCartanTransport
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanRefinementTransport

/-! # Transport the Cartan refinement and both Iwasawa decompositions by an involution -/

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

variable (C : CartanPresentation b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {q : Type*} [LieRing q] [LieAlgebra ℂ q] {B : Splitting e q}

set_option maxHeartbeats 4400000 in
/-- Compose the two embeddings with the involutions, preserving the abstract positive system.

Blueprint: unitary_shimura.transport_presentation
-/
theorem CartanPresentation.transport (ho : Opposite A B a)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hk : ∀ U, θ (P.embedding U) = P.embedding U)
    (had : ∀ k X, θ (P.adjoint k X) = P.adjoint k (θ X))
    (ht : θ (e.b a) = -e.b a)
    (φ : l ≃ₗ⁅ℂ⁆ l) (he : ∀ X, e.b (φ X) = θ (e.b X)) :
    ∃ F : CartanPresentation b J B (-a) (θ.toLieHom.comp i) (φ '' N),
      ∀ y, F.H₀ y = φ (C.H₀ y) := by
  have hk' (U) : φ (Q.embedding U) = Q.embedding U := by
    apply e.faithful
    rw [he,← e.compatible,hk]
  have had' (k X) : φ (Q.adjoint k X) = Q.adjoint k (φ X) := by
    apply e.faithful
    rw [he,← e.equivariant,had,← e.equivariant,he]
  have hl (X : g) (h : ∃ Y, A.j Y = X) : ∃ Y, B.j Y = θ X := by
    obtain ⟨Y,rfl⟩ := h
    obtain ⟨Z,hZ,_⟩ := ho.transport_parabolic θ φ he ht Y
    exact ⟨Z,hZ⟩
  have hs : θ.toLinearMap '' (e.b '' N) = e.b '' (φ '' N) := by
    rw [Set.image_image,Set.image_image]
    have h : (fun X ↦ θ.toLinearMap (e.b X)) = (fun X ↦ e.b (φ X)) :=
      funext fun X ↦ (he X).symm
    rw [h]
  refine ⟨{
    hi := ?_
    H' := θ C.H'
    S' := C.S'.image θ
    S := C.S.map θ.toLinearMap
    hI := C.hI.transport θ hk had
    hH := hl _ C.hH
    m := C.m
    i₁ := φ.toLieHom.comp C.i₁
    hi₁ := ?_
    H₁ := φ C.H₁
    S₁ := C.S₁.image φ
    S₂ := C.S₂.map φ.toLinearMap
    hJ := C.hJ.transport φ hk' had'
    hn₁ := ?_
    I := C.I
    z := C.z
    X₀ := fun i ↦ θ (C.X₀ i)
    d₀ := C.d₀
    a₀ := C.a₀
    k₀ := C.k₀
    compact := C.compact
    orthogonal := C.orthogonal
    hadapt := C.hadapt.transport θ hk
    hX := ?_
    H₀ := fun y ↦ φ (C.H₀ y)
    x := C.x
    h₀ := ?_
    hb := ?_
    hx := C.hx
    simple := ?_
    s := C.s
    j := θ.toLieHom.comp C.j
    t := C.t
    Δ := C.Δ
    Z := C.Z
    hZ := ?_
    hr := C.hr.transport θ
    ht₀ := fun X ↦ hl _ (C.ht₀ X)
    hn₀ := fun X ↦ hl _ (C.hn₀ X)
    hj := ?_
    injective := θ.injective.comp C.injective
    inner := ?_
    decomposition := ?_
    compatible := C.compatible
    restricted := C.restricted
  },fun _ ↦ rfl⟩
  · have h := congrArg (Submodule.map θ.toLinearMap) C.hi
    rw [Submodule.map_span,← Set.range_comp,Submodule.span_union,Submodule.map_sup,
      ho.transport_radical θ hi φ he ht,Submodule.map_span,hs] at h
    rw [Submodule.span_union]
    exact h
  · apply e.faithful
    rw [C.h₀,he,ht,map_neg]
  · intro X
    obtain ⟨y,W,U,h⟩ := C.hb (θ.symm X)
    refine ⟨y,W,U,?_⟩
    change X = e.b (φ (C.H₀ y)) + θ (i W) + P.embedding U
    rw [he,← hk U,← map_add,← map_add,← h,θ.apply_symm_apply]
  · intro j
    obtain ⟨k,hk'⟩ := C.simple j
    exact ⟨k,fun y ↦ by rw [he,he,← had,hk']⟩
  · intro y
    change θ (C.j (C.Z y)) = e.b (φ (C.H₀ y))
    rw [C.hZ,he]
  · intro X
    obtain ⟨Y,hY⟩ := C.hj (θ.symm X)
    refine ⟨Y,fun Z ↦ ?_⟩
    have h := congrArg θ (hY Z)
    rw [θ.map_lie,map_sub,θ.apply_symm_apply,map_zero] at h
    exact h
  · intro k
    obtain ⟨u,hu,hu'⟩ := C.inner k
    refine ⟨u,hu,fun X ↦ ?_⟩
    change P.adjoint k (θ (C.j X)) = θ (C.j (u X))
    rw [← had,hu']
  · intro X
    obtain ⟨W,⟨U,hU⟩,x,y,hxy⟩ := C.decomposition X
    refine ⟨W,⟨U,?_⟩,x,y,hxy⟩
    change θ (C.j W) = P.embedding U
    rw [hU,hk]
  · have h := congrArg (Submodule.map φ.toLinearMap) C.hi₁
    rw [Submodule.map_span,← Set.range_comp,Submodule.map_span] at h
    exact h
  · rintro _ ⟨X,hX,rfl⟩
    exact transport_normalizer φ (C.hn₁ _ hX)
  · intro k
    obtain ⟨X,hX,hX'⟩ := C.hX k
    obtain ⟨Y,hY,hY'⟩ := ho.transport_parabolic θ φ he ht X
    exact ⟨Y,by rw [hY,hX,map_sub,hk],by rw [hY'];exact transport_normalizer φ hX'⟩

end Langlands.RealCoveringGroups.StandardIntegral
