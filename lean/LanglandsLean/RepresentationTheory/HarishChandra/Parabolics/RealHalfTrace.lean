import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicRealStructure
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.TraceRealStructure
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RegularDirection

/-! # Reality of the normalizing character on a real parabolic -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped ComplexConjugate

set_option maxHeartbeats 1500000 in
/-- Restrict the real structure to the embedded radical and take the
trace of the action of a real parabolic element.

Blueprint: harish_chandra.real_half_trace
-/
theorem Opposite.real_half_trace (ho : Opposite A B a)
    {S : g →ₗ⋆[ℂ] g} (hi : Function.Involutive S)
    (hb : ∀ X Y, S ⁅X,Y⁆ = ⁅S X,S Y⁆) (ha : S (e.b a) = e.b a)
    {X : p} (hx : S (A.j X) = A.j X) : conj (halfTrace A.r X) = halfTrace A.r X := by
  have := A.radical_finite
  let i := A.radicalMap
  have hin : Function.Injective i := fun _ _ h ↦ Subtype.ext (A.injective h)
  have h (v : A.r.ker) : ∃ w : A.r.ker, i w = S (i v) := by
    obtain ⟨Y,hY,hy⟩ := ho.conjugates_radical hb ha v.val v.property
    exact ⟨⟨Y,hy⟩,hY.symm⟩
  choose u hu using h
  let D : A.r.ker →ₗ⋆[ℂ] A.r.ker :=
    { toFun := u
      map_add' := fun x y ↦ hin (by rw [hu,map_add,map_add,map_add,hu,hu])
      map_smul' := fun c x ↦ hin (by rw [hu,map_smul,map_smulₛₗ,map_smul,hu]) }
  have hd (v) : i (D v) = S (i v) := hu v
  have hD : Function.Involutive D := fun v ↦ hin (by rw [hd,hd,hi])
  let T := LieModule.toEnd ℂ p A.r.ker X
  have ht (v) : i (T v) = ⁅A.j X,i v⁆ := A.j.map_lie X v.val
  have hT (v) : D (T v) = T (D v) := by
    apply hin
    rw [hd,ht,ht,hb,hx,hd]
  change conj ((1 / 2 : ℂ) * LinearMap.trace ℂ A.r.ker T) =
    (1 / 2 : ℂ) * LinearMap.trace ℂ A.r.ker T
  rw [map_mul,map_div₀,map_one,map_ofNat,trace_real_structure D hD T hT]

end Langlands.HarishChandra.Parabolic
