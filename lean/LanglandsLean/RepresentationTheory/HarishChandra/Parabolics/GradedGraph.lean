import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositivePart
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedNilradical

/-! # The graph of a Levi projection -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {a : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {p q : Type*} [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  {A : Splitting e p} {B : Splitting e q}

/-- The graph is the sum of the diagonal Levi and the positive real weights.

Blueprint: harish_chandra.graded_graph
-/
def Splitting.IsGradedBy (A : Splitting e p) (a : l) : Prop :=
  ∀ X Y, (∃ Z, A.j Z = X ∧ A.r Z = Y) ↔ X - e.b Y ∈ positivePart (e.b a)

/-- On the given parabolic the graph identifies the Levi component.

Blueprint: harish_chandra.opposite_graph
-/
theorem Splitting.IsGradedBy.projection (h : A.IsGradedBy a) (Z : p) (Y : l) :
    A.r Z = Y ↔ A.j Z - e.b Y ∈ positivePart (e.b a) := by
  rw [← h]
  exact ⟨fun he ↦ ⟨Z,rfl,he⟩,fun ⟨W,hw,he⟩ ↦ A.injective hw ▸ he⟩

set_option maxHeartbeats 1000000 in
/-- The spectral theorem for an opposite pair determines its projection.

Blueprint: harish_chandra.opposite_graph
-/
theorem Opposite.isGradedBy (ho : Opposite A B a) : A.IsGradedBy a := by
  have he : positivePart (e.b a) = Submodule.span ℂ (A.positiveDirections a) := by
    refine le_antisymm ?_ (Submodule.span_mono (A.positive_eigen a))
    rw [ho.graded_nilradical]
    apply Submodule.span_le.mpr
    rintro X ⟨c,hc,hX⟩
    exact Submodule.mem_iSup_of_mem (c : ℂ) (Submodule.mem_iSup_of_mem
      (show (c : ℂ) ∈ {z : ℂ | 0 < z.re} from hc) (End.mem_eigenspace_iff.mpr hX))
  intro X Y
  rw [he,← ho.radical_range]
  constructor
  · rintro ⟨Z,rfl,rfl⟩
    let W : A.r.ker := ⟨Z - A.t (A.r Z),by
      change A.r (Z - A.t (A.r Z)) = 0
      rw [map_sub,A.rt,sub_self]⟩
    refine ⟨W,?_⟩
    change A.j (Z - A.t (A.r Z)) = _
    rw [map_sub,A.jt]
  rintro ⟨W,hW⟩
  change A.j W.val = X - e.b Y at hW
  refine ⟨W.val + A.t Y,by rw [map_add,hW,A.jt,sub_add_cancel],?_⟩
  rw [map_add,A.rt,show A.r W.val = 0 from W.property,zero_add]

end Langlands.HarishChandra.Parabolic
