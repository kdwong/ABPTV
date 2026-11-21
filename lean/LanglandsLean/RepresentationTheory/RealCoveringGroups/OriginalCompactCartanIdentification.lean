import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactSignMap

/-!
# Identification of the original compact Cartan

Home entry: `unitary_shimura.associated_root_datum_and_cartan_image`.
The actual original compact subgroup is the image of the square-one torus
subgroup. This is deduced from the surjective sign map constructed by
endpoint generation, rather than assumed in the original-cover comparison.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj
namespace Langlands.RealCoveringGroups
local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "Torus" T:arg => Subobject.underlying.obj T

/-- A surjective original sign map identifies the original ambient compact
Cartan with the image of the actual square-one subgroup of the torus. -/
theorem originalCompactCartan_eq_map_squareOne_of_signMap
    {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ Y] [Module.Finite ℤ Y]
    {D : RootDatum I X Y} {G : Grp (Over S)} {T : Subobject G}
    (d : SplitRealRootDatum D G T)
    (N : Subgroup (pt ⟶ (Torus T).X)) (hN : ∀ p, p ∈ N ↔ p ^ 2 = 1)
    (M : Subgroup (pt ⟶ G.X))
    (q : Multiplicative Y →* M) (hq : Function.Surjective q)
    (hqval : ∀ x, (q x : pt ⟶ G.X) =
      ((yonedaGrp.map T.arrow).app (op pt)).hom (d.cocharacterSignHom x)) :
    M = N.map ((yonedaGrp.map T.arrow).app (op pt)).hom := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hq ⟨x, hx⟩
    refine ⟨d.cocharacterSignHom y, ?_, ?_⟩
    · exact (hN _).mpr ((d.mem_range_cocharacterSignHom_iff _).mp ⟨y, rfl⟩)
    · rw [← hqval]
      exact congrArg Subtype.val hy
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy⟩ := d.exists_cocharacter_neg_one_of_sq_eq_one z ((hN z).mp hz)
    have he : ((yonedaGrp.map T.arrow).app (op pt)).hom z =
        (q (Multiplicative.ofAdd y) : pt ⟶ G.X) := by
      rw [hqval]
      exact congrArg _ hy.symm
    rw [he]
    exact (q (Multiplicative.ofAdd y)).property

end Langlands.RealCoveringGroups

