import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusCompactCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedCompactCartanCenter

/-!
# Compact centre image of an actual split-torus map

Home entry: `unitary_shimura.associated_root_datum_and_cartan_image`.
The compact subgroups are the actual square-one real points. Their lattice
coordinates and naturality are proved by cocharacter evaluation. The lattice
image and covering commutator hypotheses are explicit and remain to be
instantiated from the original associated root datum and covering group.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj commutatorElement
namespace Langlands.RealCoveringGroups
local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "Torus" T:arg => Subobject.underlying.obj T

/-- The actual compact Cartan image follows from the lattice-image and
commutator identities. The cocharacter coordinate identifications are
proved, not additional hypotheses. -/
theorem map_compactCartan_eq_map_center_of_lattice
    {I J X Y X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup X'] [AddCommGroup Y']
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ Y'] [Module.Finite ℤ Y']
    {D : RootDatum I X Y} {D' : RootDatum J X' Y'}
    {G G' : Grp (Over S)} {T : Subobject G} {T' : Subobject G'}
    (d : SplitRealRootDatum D G T) (d' : SplitRealRootDatum D' G' T')
    (f : Torus T' ⟶ Torus T) (ψ : Y' →ₗ[ℤ] Y)
    (hf : ∀ y, d'.cocharacter y ≫ f = d.cocharacter (ψ y))
    (B : LinearMap.BilinForm ℤ Y)
    (hψ : ∀ x, x ∈ ψ.range ↔ ∀ y, (2 : ℤ) ∣ B x y)
    (M : Subgroup (pt ⟶ (Torus T).X)) (hM : ∀ p, p ∈ M ↔ p ^ 2 = 1)
    (M' : Subgroup (pt ⟶ (Torus T').X)) (hM' : ∀ p, p ∈ M' ↔ p ^ 2 = 1)
    {E : Type*} [Group E] (C : RealCoveringGroup.AlgebraicDoubleCover M E)
    (hcomm : ∀ (x y : Y) (a b : E),
      (C.proj a : pt ⟶ (Torus T).X) = d.cocharacterSignHom (Multiplicative.ofAdd x) →
      (C.proj b : pt ⟶ (Torus T).X) = d.cocharacterSignHom (Multiplicative.ofAdd y) →
      ⁅a, b⁆ = C.z ^ B x y) :
    M'.map ((yonedaGrp.map f).app (op pt)).hom =
      (Subgroup.center E).map (M.subtype.comp C.proj) := by
  let : CommGroup (pt ⟶ (Torus T).X) :=
    { (inferInstance : Group (pt ⟶ (Torus T).X)) with
      mul_comm := realPoints_mul_comm (Torus T) d.split }
  let fR : (pt ⟶ (Torus T').X) →* (pt ⟶ (Torus T).X) :=
    ((yonedaGrp.map f).app (op pt)).hom
  let q : Multiplicative Y →* M := d.cocharacterSignHom.codRestrict M (by
    intro y
    exact (hM _).mpr ((d.mem_range_cocharacterSignHom_iff _).mp ⟨y, rfl⟩))
  let q' : Multiplicative Y' →* M' := d'.cocharacterSignHom.codRestrict M' (by
    intro y
    exact (hM' _).mpr ((d'.mem_range_cocharacterSignHom_iff _).mp ⟨y, rfl⟩))
  have hq : Function.Surjective q := by
    intro m
    obtain ⟨y, hy⟩ := d.exists_cocharacter_neg_one_of_sq_eq_one m ((hM m).mp m.property)
    exact ⟨Multiplicative.ofAdd y, Subtype.ext hy⟩
  have hq' : Function.Surjective q' := by
    intro m
    obtain ⟨y, hy⟩ := d'.exists_cocharacter_neg_one_of_sq_eq_one m ((hM' m).mp m.property)
    exact ⟨Multiplicative.ofAdd y, Subtype.ext hy⟩
  let fm : M' →* M := (fR.comp M'.subtype).codRestrict M (by
    intro m
    apply (hM _).mpr
    change fR (m : pt ⟶ (Torus T').X) ^ 2 = 1
    rw [← map_pow, (hM' m).mp m.property, map_one])
  have hfm (y : Y') : fm (q' (Multiplicative.ofAdd y)) = q (Multiplicative.ofAdd (ψ y)) := by
    apply Subtype.ext
    exact d'.cocharacter_neg_one_naturality d f ψ hf y
  have hc (x y : Y) (a b : E) (ha : C.proj a = q (Multiplicative.ofAdd x))
      (hb : C.proj b = q (Multiplicative.ofAdd y)) : ⁅a, b⁆ = C.z ^ B x y :=
    hcomm x y a b (congrArg Subtype.val ha) (congrArg Subtype.val hb)
  have hr := range_eq_map_center_of_lattice_evaluation ψ B hψ q hq q' hq' fm hfm C hc
  ext g
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hm : fm ⟨a, ha⟩ ∈ (Subgroup.center E).map C.proj := hr ▸ ⟨⟨a, ha⟩, rfl⟩
    obtain ⟨e, he, heq⟩ := hm
    exact ⟨e, he, congrArg Subtype.val heq⟩
  · rintro ⟨e, he, rfl⟩
    have hm : C.proj e ∈ fm.range := hr.symm ▸ (show C.proj e ∈
      (Subgroup.center E).map C.proj from ⟨e, he, rfl⟩)
    obtain ⟨a, ha⟩ := hm
    exact ⟨(a : pt ⟶ (Torus T').X), a.property, congrArg Subtype.val ha⟩

end Langlands.RealCoveringGroups

