import LanglandsLean.AlgebraicGroups.Tori.SplitTorus
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.AlgebraicGeometry.Group.Affine

/-! # Split tori as group schemes

A split torus is a group scheme isomorphic to the diagonalizable group of
a finite free lattice. For splitting over an extension the isomorphism is
required after base change.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.AlgebraicGeometry

universe u

namespace Langlands.Tori

variable (k : Type u) [Field k]

/-- A split torus is a group scheme isomorphic to the existing `D(M)` for
a finite free integer lattice `M`, with its existing group law.

Blueprint: tori.split_torus_scheme
-/
def IsSplitTorus (A : Grp (Over (Spec (CommRingCat.of.{u} k)))) : Prop :=
  ∃ M : FGModuleCat.{u} ℤ, ∃ hfree : Module.Free ℤ M,
    letI := hfree
    Nonempty (A ≅ {
      X := diagGroupOver (.of k) M
      grp := diagGroupOver.instGrpObj (.of k) M })

/-- The existing split torus of a lattice is a split torus in the
group-scheme sense.

Blueprint: tori.split_torus_scheme
-/
theorem isSplitTorus_splitTorus (M : FGModuleCat.{u} ℤ) [Module.Free ℤ M] :
    IsSplitTorus k {
      X := diagGroupOver (.of k) M
      grp := diagGroupOver.instGrpObj (.of k) M } := by
  exact ⟨M, inferInstance, ⟨Iso.refl _⟩⟩

/-- Splitness is preserved by an actual isomorphism of group schemes.

Blueprint: tori.split_torus_scheme
-/
theorem IsSplitTorus.of_iso {A B : Grp (Over (Spec (CommRingCat.of.{u} k)))}
    (e : A ≅ B) (hB : IsSplitTorus k B) : IsSplitTorus k A := by
  obtain ⟨M, hf, ⟨f⟩⟩ := hB
  exact ⟨M, hf, ⟨e.trans f⟩⟩

/-- Isomorphic group schemes have equivalent split-torus conditions.

Blueprint: tori.split_torus_scheme
-/
theorem isSplitTorus_iff_of_iso {A B : Grp (Over (Spec (CommRingCat.of.{u} k)))}
    (e : A ≅ B) : IsSplitTorus k A ↔ IsSplitTorus k B :=
  ⟨IsSplitTorus.of_iso k e.symm, IsSplitTorus.of_iso k e⟩

variable (E : Type u) [Field E] [Algebra k E]

/-- A torus split by `E` is a group scheme whose actual base change to `E`
is a split torus.

Blueprint: tori.split_torus_scheme
-/
def IsTorusSplitBy (A : Grp (Over (Spec (CommRingCat.of.{u} k)))) : Prop :=
  IsSplitTorus E
    (((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E)))).mapGrp).obj A)

/-- The splitting condition after field extension is invariant under
isomorphisms of the original group schemes.

Blueprint: tori.split_torus_scheme
-/
theorem IsTorusSplitBy.of_iso {A B : Grp (Over (Spec (CommRingCat.of.{u} k)))}
    (e : A ≅ B) (hB : IsTorusSplitBy k E B) : IsTorusSplitBy k E A :=
  IsSplitTorus.of_iso E
    (((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E)))).mapGrp).mapIso e) hB

/-- The field-extension splitting condition agrees on isomorphic group schemes.

Blueprint: tori.split_torus_scheme
-/
theorem isTorusSplitBy_iff_of_iso {A B : Grp (Over (Spec (CommRingCat.of.{u} k)))}
    (e : A ≅ B) : IsTorusSplitBy k E A ↔ IsTorusSplitBy k E B :=
  ⟨IsTorusSplitBy.of_iso k E e.symm, IsTorusSplitBy.of_iso k E e⟩

end Langlands.Tori
