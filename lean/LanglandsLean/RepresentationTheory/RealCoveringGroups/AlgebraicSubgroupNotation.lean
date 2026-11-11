import LanglandsLean.AlgebraicGeometry.RealPoints
import LanglandsLean.AlgebraicGeometry.AlgebraicSubgroup
import LanglandsLean.AlgebraicGroups.ReductiveGroups.UnipotentRadical

/-!
# The real points of the Borel unipotent radical

The home node is `unitary_shimura.notation`, in
`RepresentationTheory.RealCoveringGroups`. The ambient real-point carrier,
the Borel subgroup scheme, and the subgroup scheme inside it are the
existing objects. The point subgroup is the image of the composite of
the two original inclusions. No alternate real-point or radical object
is introduced. Existence of the radical is a separate theorem.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

open Langlands.AlgebraicGeometry Langlands.ReductiveGroups

variable (G : Scheme) [G.Over (Spec (CommRingCat.of ℝ))]
  [GrpObj (G.asOver (Spec (CommRingCat.of ℝ)))]
  (B : Subobject (Grp.mk (G.asOver (Spec (CommRingCat.of ℝ)))))
  (U : Subobject (B : Grp (Over (Spec (CommRingCat.of ℝ)))))

/-- For an actual subgroup of the given Borel satisfying the unipotent-radical
condition, its real-point subgroup in the original ambient group is the image
of the composite of the two original subgroup-scheme inclusions.

Blueprint: unitary_shimura.notation
-/
def unipotentRadicalRealPoints
    (_hU : IsUnipotentRadical ℝ (B : Grp (Over (Spec (CommRingCat.of ℝ)))) U) :
    Subgroup (points ℝ G ℝ) :=
  (((yonedaGrp.map (U.arrow ≫ B.arrow)).app (op (specOver ℝ ℝ))).hom).range

/-- Membership in the radical point subgroup is actual factorization through
both of the given subgroup-scheme inclusions.

Blueprint: unitary_shimura.notation
-/
theorem mem_unipotentRadicalRealPoints
    (hU : IsUnipotentRadical ℝ (B : Grp (Over (Spec (CommRingCat.of ℝ)))) U)
    (x : points ℝ G ℝ) :
    x ∈ unipotentRadicalRealPoints G B U hU ↔
      ∃ n : specOver ℝ ℝ ⟶ (U : Grp (Over (Spec (CommRingCat.of ℝ)))).X,
        n ≫ U.arrow.hom.hom ≫ B.arrow.hom.hom = x := by
  rfl

/-- The radical point subgroup is contained in the actual point-image
subgroup of the given Borel.

Blueprint: unitary_shimura.notation
-/
theorem unipotentRadicalRealPoints_le
    (hU : IsUnipotentRadical ℝ (B : Grp (Over (Spec (CommRingCat.of ℝ)))) U) :
    unipotentRadicalRealPoints G B U hU ≤
      subgroupSchemePoints (Grp.mk (G.asOver (Spec (CommRingCat.of ℝ)))) B
        (specOver ℝ ℝ) := by
  intro x hx
  obtain ⟨n, hn⟩ := (mem_unipotentRadicalRealPoints G B U hU x).mp hx
  apply (mem_subgroupSchemePoints_iff _ B (specOver ℝ ℝ) x).mpr
  exact ⟨n ≫ U.arrow.hom.hom, by simpa only [Category.assoc] using hn⟩

end Langlands.RealCoveringGroups
