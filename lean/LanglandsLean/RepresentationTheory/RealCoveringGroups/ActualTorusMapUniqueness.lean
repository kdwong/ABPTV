import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitRealRootDatumCharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TorusHomFromActualCocharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CorootReflectionRealPoints

/-! # Uniqueness of the prescribed actual torus map

The source realization and target splitness suffice; no target root datum is
assumed. This identifies any named Definition 6.1 map with its constructed map.
Home entry: `unitary_shimura.associated_linear_group`.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite Module
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj
namespace Langlands.RealCoveringGroups
local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "Torus" T:arg => Subobject.underlying.obj T
variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {D : RootDatum I X Y} {G : Grp (Over S)} {T : Subobject G}

set_option backward.isDefEq.respectTransparency false in
/-- Actual torus maps are determined by the source cocharacters. -/
theorem SplitRealRootDatum.torusHom_ext_of_actualCocharacters (d : SplitRealRootDatum D G T)
    {U : Grp (Over S)} (hU : IsSplitTorus ℝ U) (f g : Torus T ⟶ U)
    (h : ∀ y, d.cocharacter y ≫ f = d.cocharacter y ≫ g) : f = g := by
  apply Grp.hom_ext
  apply hU.hom_ext_of_characters
  intro χ
  obtain ⟨x, hx⟩ := d.character.surjective (g ≫ χ)
  have hχ : f ≫ χ = d.character x := by
    apply SplitRealRootDatum.character_eq_of_pairing d
    intro y
    change (d.cocharacter y ≫ (f ≫ χ)).hom.hom = _
    rw [← Category.assoc, h y, Category.assoc, ← hx]
    exact d.pairing x y
  change (f ≫ χ).hom.hom = (g ≫ χ).hom.hom
  rw [hχ, hx]

/-- Any two actual torus maps prescribed by the same cocharacter action agree. -/
theorem SplitRealRootDatum.torusHom_eq_of_prescribed_actualCocharacters
    (d : SplitRealRootDatum D G T) {U : Grp (Over S)} (hU : IsSplitTorus ℝ U)
    [IsCommMonObj U.X] (k : Y →ₗ[ℤ] Additive (𝔾ₘ R ⟶ U))
    (f g : Torus T ⟶ U)
    (hf : ∀ y, d.cocharacter y ≫ f = (k y).toMul)
    (hg : ∀ y, d.cocharacter y ≫ g = (k y).toMul) : f = g :=
  d.torusHom_ext_of_actualCocharacters hU f g (fun y ↦ (hf y).trans (hg y).symm)

/-- The constructed map is the unique map with its prescribed cocharacter action. -/
theorem SplitRealRootDatum.existsUnique_torusHom_of_actualCocharacters
    [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (d : SplitRealRootDatum D G T) {U : Grp (Over S)} (hU : IsSplitTorus ℝ U)
    [IsCommMonObj U.X] (k : Y →ₗ[ℤ] Additive (𝔾ₘ R ⟶ U)) :
    ∃! f : Torus T ⟶ U, ∀ y, d.cocharacter y ≫ f = (k y).toMul := by
  obtain ⟨f, hf⟩ := d.exists_torusHom_of_actualCocharacters U k
  exact ⟨f, hf, fun g hg ↦ d.torusHom_eq_of_prescribed_actualCocharacters hU k g f hg hf⟩

end Langlands.RealCoveringGroups
