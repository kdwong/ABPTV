import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactSignMap
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedAmbientCompactImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLatticeCommutator

/-! # The original compact image from its normalized root endpoints

This combines original endpoint generation, cocharacter evaluation, and the root
commutator calculation. The original geometric family supplies the explicit endpoint
inputs; no surjective lattice coordinates or all-lattice commutator formula are assumed.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj commutatorElement Classical
namespace Langlands.RealCoveringGroups
local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "Torus" T:arg => Subobject.underlying.obj T

/-- The endpoint inputs imply the actual original compact centre-image equality. -/
theorem original_compact_image_of_root_endpoints
    {I J K X Y X' Y' E : Type*}
    [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    [AddCommGroup X'] [AddCommGroup Y'] [Module.Free ℤ Y'] [Module.Finite ℤ Y']
    [Group E] (P : RootPairing I ℚ X Y) [Fintype I] [P.IsRootSystem] [P.IsCrystallographic]
    (long : I) (t : I → ℤ) (ht : ∀ i, (t i : ℚ) * relativeRootLength P long i = 1)
    {D' : RootDatum K X' Y'} {G G' : Grp (Over S)} {T : Subobject G} {T' : Subobject G'}
    (d : SplitRealRootDatum (rootDatumOnCoweightLattice P (P.corootSpan ℤ)
      (corootSpan_le_integralCoweightLattice P) le_rfl) G T)
    (d' : SplitRealRootDatum D' G' T')
    (f : Torus T' ⟶ Torus T) (ψ : Y' →ₗ[ℤ] P.corootSpan ℤ)
    (hf : ∀ y, d'.cocharacter y ≫ f = d.cocharacter (ψ y))
    (hψ : ∀ x, x ∈ ψ.range ↔ ∀ y, (2 : ℤ) ∣ integralNormalizedCorootForm P long t ht x y)
    (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ G.X) E)
    (M : Subgroup (pt ⟶ G.X)) (m : J → C.preimage M)
    (hm : Subgroup.closure (Set.range m) = ⊤) (r : I ≃ J)
    (hproj : ∀ i, C.proj (m (r i) : E) =
      ((yonedaGrp.map T.arrow).app (op pt)).hom
        (cocharacterRealMap (d.cocharacter (P.corootSpanMem ℤ i)) (-1)))
    (metaplectic : I → Prop) (hmeta : ∀ i, metaplectic i ↔ ¬ (2 : ℤ) ∣ t i)
    (hcomm : ∀ i j, ⁅m (r i), m (r j)⁆ =
      if metaplectic i ∧ metaplectic j then
        (preimageCover C M).z ^ P.pairingIn ℤ i j else 1)
    (M' : Subgroup (pt ⟶ (Torus T').X)) (hM' : ∀ p, p ∈ M' ↔ p ^ 2 = 1) :
    M'.map (((yonedaGrp.map T.arrow).app (op pt)).hom.comp
      ((yonedaGrp.map f).app (op pt)).hom) =
      (Subgroup.center (C.preimage M)).map (C.proj.comp (C.preimage M).subtype) := by
  obtain ⟨q, hqval, hq⟩ :=
    exists_surjective_originalCompactSignMap_of_endpoints P d C M m hm r hproj
  let : CommGroup M := {
    (inferInstance : Group M) with
    mul_comm := fun a b ↦ by
      obtain ⟨x, rfl⟩ := hq a
      obtain ⟨y, rfl⟩ := hq b
      rw [← map_mul, ← map_mul, mul_comm] }
  have hqm (i : I) : (preimageCover C M).proj (m (r i)) =
      q (Multiplicative.ofAdd (P.corootSpanMem ℤ i)) := by
    apply Subtype.ext
    exact (hproj i).trans (hqval _).symm
  exact map_associatedCompactCartan_eq_original_map_center d d' f ψ hf
    (integralNormalizedCorootForm P long t ht) hψ M q hq hqval M' hM'
    (preimageCover C M)
    (commutatorElement_lattice_of_root_endpoints P long t ht (preimageCover C M)
      q (fun i ↦ m (r i)) hqm metaplectic hmeta hcomm)

end Langlands.RealCoveringGroups
