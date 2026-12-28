import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.GroupEmbedding
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.CompactDifferentiation
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactCompatibility
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularAction

/-! # Closed subpairs with the full compact Lie intersection -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra

variable {H K g : Type*} [Group H] [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {A : ComplexAffineGroup H}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2700000 in
/-- Restriction to the given stable Lie subalgebra.

Blueprint: harish_chandra.subpair
-/
theorem GroupEmbedding.subpair (a : GroupEmbedding A P.group) (hr : A.IsReductive)
    (l : LieSubalgebra ℂ g) (hs : ∀ h X, X ∈ l → P.adjoint (a.i h) X ∈ l)
    (he : ∀ U, P.embedding U ∈ l ↔ ∃ Y, a.di Y = U) :
    ∃ (Q : HarishChandraPair H l) (j : PairEmbedding Q P),
      j.i = a.i ∧ j.b = l.incl ∧ ∀ X U, j.b X = P.embedding U → ∃ Z, j.di Z = U := by
  have := P.finite
  let W : Subrepresentation (P.adjoint.comp a.i) := ⟨l.toSubmodule,fun h x hx ↦ hs h x hx⟩
  have hR := regularFunctions.rational_restriction a.i
    (Parabolic.regular_restriction a.i a.pull a.point) P.rational
  have : Module.Finite ℂ W.toSubmodule := Module.Finite.of_injective
    W.toSubmodule.subtype W.toSubmodule.subtype_injective
  let d : A.Lie →ₗ⁅ℂ⁆ l :=
    { toFun := fun Y ↦ ⟨P.embedding (a.di Y),(he _).mpr ⟨Y,rfl⟩⟩
      map_add' := fun X Y ↦ Subtype.ext (by
        change P.embedding (a.di (X+Y)) = _
        rw [map_add,map_add];rfl)
      map_smul' := fun c Y ↦ Subtype.ext (by
        change P.embedding (a.di (c • Y)) = _
        rw [map_smul,map_smul];rfl)
      map_lie' := fun {X Y} ↦ Subtype.ext (by
        change P.embedding (a.di ⁅X,Y⁆) = _
        rw [a.di.map_lie,P.embedding.map_lie];rfl) }
  have hconj (h : H) (Y : A.Lie) :
      ∃ Z, A.IsConjugateTangent h Y Z ∧ d Z = W.toRepresentation h (d Y) := by
    obtain ⟨U,hU,hu⟩ := P.equivariant (a.i h) (a.di Y)
    obtain ⟨Z,hz⟩ := (he U).mp (by rw [hu];exact hs h _ (d Y).property)
    refine ⟨Z,fun f ↦ ?_,Subtype.ext ?_⟩
    · obtain ⟨b,rfl⟩ := a.closed f
      obtain ⟨c,hc,hc'⟩ := hU b
      refine ⟨a.pull c,fun x ↦ ?_,?_⟩
      · rw [a.point,hc,a.point,map_mul a.i,map_mul a.i,map_inv a.i]
      rw [a.tangent,a.tangent,hz,hc']
    change P.embedding (a.di Z) = P.adjoint (a.i h) (P.embedding (a.di Y))
    rw [hz,hu]
  have hd (Y) : A.HasDifferential W.toRepresentation Y (ad ℂ l (d Y)) := by
    intro X f
    obtain ⟨F,hF⟩ := f.exists_extend
    obtain ⟨b,hb,hb'⟩ := P.differential (a.di Y) X.val F
    refine ⟨a.pull b,fun h ↦ ?_,?_⟩
    · rw [a.point,hb]
      exact LinearMap.congr_fun hF (W.toRepresentation h X)
    rw [a.tangent,hb']
    exact LinearMap.congr_fun hF (ad ℂ l (d Y) X)
  let Q : HarishChandraPair H l :=
    { group := A
      reductive := hr
      finite := inferInstance
      embedding := d
      injective := fun X Y h ↦ a.differential_injective (P.injective (congrArg Subtype.val h))
      adjoint := W.toRepresentation
      rational := Casimir.finite_rational hR W
      map_lie := fun h X Y ↦ Subtype.ext (P.map_lie (a.i h) X.val Y.val)
      equivariant := hconj
      differential := hd }
  let j : PairEmbedding Q P :=
    { i := a.i
      pull := a.pull
      point := a.point
      closed := a.closed
      b := l.incl
      faithful := fun _ _ ↦ Subtype.ext
      equivariant := fun _ _ ↦ rfl
      di := a.di
      tangent := a.tangent
      compatible := fun _ ↦ rfl }
  exact ⟨Q,j,rfl,rfl,fun X U h ↦ (he U).mp (h ▸ X.property)⟩

end Langlands.HarishChandra
