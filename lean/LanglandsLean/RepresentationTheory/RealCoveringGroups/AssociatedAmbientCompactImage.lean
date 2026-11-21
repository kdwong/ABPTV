import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusCompactCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedCompactCartanCenter

/-!
# Associated compact image in the original ambient group

Home entry: `unitary_shimura.associated_root_datum_and_cartan_image`.
Only the source compact torus uses square-one coordinates. The target is the
original ambient compact subgroup, with its sign map obtained from endpoint
generation. Naturality derives the actual map into that subgroup.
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

/-- The associated compact map has the required centre image in the original
ambient group once endpoint generation and the lattice commutator calculation
have supplied the target sign map. No target square-one identification is used. -/
theorem map_associatedCompactCartan_eq_original_map_center
    {I J X Y X' Y' E : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup X'] [AddCommGroup Y'] [Group E]
    [Module.Free ℤ Y'] [Module.Finite ℤ Y']
    {D : RootDatum I X Y} {D' : RootDatum J X' Y'}
    {G G' : Grp (Over S)} {T : Subobject G} {T' : Subobject G'}
    (d : SplitRealRootDatum D G T) (d' : SplitRealRootDatum D' G' T')
    (f : Torus T' ⟶ Torus T) (ψ : Y' →ₗ[ℤ] Y)
    (hf : ∀ y, d'.cocharacter y ≫ f = d.cocharacter (ψ y))
    (B : LinearMap.BilinForm ℤ Y)
    (hψ : ∀ x, x ∈ ψ.range ↔ ∀ y, (2 : ℤ) ∣ B x y)
    (M : Subgroup (pt ⟶ G.X))
    (q : Multiplicative Y →* M) (hq : Function.Surjective q)
    (hqval : ∀ x, (q x : pt ⟶ G.X) =
      ((yonedaGrp.map T.arrow).app (op pt)).hom (d.cocharacterSignHom x))
    (M' : Subgroup (pt ⟶ (Torus T').X)) (hM' : ∀ p, p ∈ M' ↔ p ^ 2 = 1)
    (C : RealCoveringGroup.AlgebraicDoubleCover M E)
    (hcomm : ∀ (x y : Y) (a b : E),
      C.proj a = q (Multiplicative.ofAdd x) →
      C.proj b = q (Multiplicative.ofAdd y) → ⁅a, b⁆ = C.z ^ B x y) :
    M'.map (((yonedaGrp.map T.arrow).app (op pt)).hom.comp
      ((yonedaGrp.map f).app (op pt)).hom) =
      (Subgroup.center E).map (M.subtype.comp C.proj) := by
  let : CommGroup M := {
    (inferInstance : Group M) with
    mul_comm := fun a b ↦ by
      obtain ⟨x, rfl⟩ := hq a
      obtain ⟨y, rfl⟩ := hq b
      rw [← map_mul, ← map_mul, mul_comm] }
  let J : (pt ⟶ (Torus T).X) →* (pt ⟶ G.X) :=
    ((yonedaGrp.map T.arrow).app (op pt)).hom
  let fR : (pt ⟶ (Torus T').X) →* (pt ⟶ (Torus T).X) :=
    ((yonedaGrp.map f).app (op pt)).hom
  let q' : Multiplicative Y' →* M' := d'.cocharacterSignHom.codRestrict M' (by
    intro x
    exact (hM' _).mpr ((d'.mem_range_cocharacterSignHom_iff _).mp ⟨x, rfl⟩))
  have hq' : Function.Surjective q' := by
    intro m
    obtain ⟨x, hx⟩ := d'.exists_cocharacter_neg_one_of_sq_eq_one m ((hM' m).mp m.property)
    exact ⟨Multiplicative.ofAdd x, Subtype.ext hx⟩
  have hn (x : Y') : J (fR (d'.cocharacterSignHom (Multiplicative.ofAdd x))) =
      (q (Multiplicative.ofAdd (ψ x)) : pt ⟶ G.X) := by
    rw [hqval]
    apply congrArg J
    exact d'.cocharacter_neg_one_naturality d f ψ hf x
  let F := (J.comp fR).comp M'.subtype
  have hFM (m : M') : F m ∈ M := by
    obtain ⟨x, rfl⟩ := hq' m
    change J (fR (d'.cocharacterSignHom x)) ∈ M
    have hx : J (fR (d'.cocharacterSignHom x)) =
        (q (Multiplicative.ofAdd (ψ x.toAdd)) : pt ⟶ G.X) := hn x.toAdd
    exact hx.symm ▸ (q (Multiplicative.ofAdd (ψ x.toAdd))).property
  let F₀ : M' →* M := F.codRestrict M hFM
  have hF₀ (x : Y') : F₀ (q' (Multiplicative.ofAdd x)) =
      q (Multiplicative.ofAdd (ψ x)) := by
    apply Subtype.ext
    exact hn x
  have hcenter := range_eq_map_center_of_lattice_evaluation ψ B hψ q hq q' hq' F₀ hF₀ C hcomm
  have himage : M'.map (J.comp fR) = F₀.range.map M.subtype := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨F₀ ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, hxy⟩
    · rintro ⟨z, ⟨m, rfl⟩, hx⟩
      exact ⟨m, m.property, hx⟩
  change M'.map (J.comp fR) = _
  rw [himage, hcenter, Subgroup.map_map]

end Langlands.RealCoveringGroups


