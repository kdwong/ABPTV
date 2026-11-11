import LanglandsLean.AlgebraicGroups.Tori.CharacterGroup
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusScheme

/-!
# Separation by algebraic characters of a split torus

In the split presentation by a group algebra, each lattice monomial is
the pullback of the Laurent generator along a character. The characters
therefore separate morphisms from every scheme over the base.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.CartesianMonoidalCategory
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf
open scoped CategoryTheory.MonObj MonoidalCategory

namespace Langlands.Tori

universe u

local instance diagonalPointGroup (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M]
    (X : Over (Spec R)) : Group (X ⟶ diagGroupOver R M) :=
  ((yonedaGrp.obj (Grp.mk (diagGroupOver R M))).obj (op X)).str

set_option backward.isDefEq.respectTransparency false in
private theorem diagonal_points_mul_comm (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M]
    {X : Over (Spec R)} (p q : X ⟶ diagGroupOver R M) : p * q = q * p := by
  let := gammaAlgebra R X
  let e := yonedaGrpObjIsoOfRepresentableBy
    (specObjOver R (AddMonoidAlgebra R M)) (pointsPresheaf R (AddMonoidAlgebra R M))
    (specRepresentability R (AddMonoidAlgebra R M))
  let val := homOverToAlgHom R (AddMonoidAlgebra R M) X
  have hm (p q : X ⟶ diagGroupOver R M) : val (p * q) =
      HopfConvolution.convAlg (val p) (val q) :=
    (e.hom.app (op X)).hom.map_mul p q
  apply (specRepresentability R (AddMonoidAlgebra R M)).homEquiv.injective
  change val (p * q) = val (q * p)
  rw [hm, hm]
  apply AddMonoidAlgebra.algHom_ext
  · intro m
    change HopfConvolution.convAlg (val p) (val q) (AddMonoidAlgebra.single m 1) =
      HopfConvolution.convAlg (val q) (val p) (AddMonoidAlgebra.single m 1)
    have hc := (AddMonoidAlgebra.isGroupLikeElem_single_one (R := R) (A := R) m).comul_eq_tmul_self
    simp only [HopfConvolution.convAlg, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      hc, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
    exact mul_comm _ _
  · exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
/-- The original points of a split torus over every test scheme commute. -/
theorem IsSplitTorus.points_mul_comm {k : Type u} [Field k]
    {A : Grp (Over (Spec (.of k)))} (hA : IsSplitTorus k A)
    {X : Over (Spec (.of k))} (p q : X ⟶ A.X) : p * q = q * p := by
  obtain ⟨M, _, ⟨e⟩⟩ := hA
  let j : (X ⟶ A.X) ≃* (X ⟶ diagGroupOver (.of k) M) :=
    ((yonedaGrp.mapIso e).app (op X)).groupIsoToMulEquiv
  apply j.injective
  rw [map_mul, map_mul]
  exact diagonal_points_mul_comm (.of k) M (j p) (j q)

set_option backward.isDefEq.respectTransparency false in
/-- A split torus is commutative with its original group-scheme law. -/
theorem IsSplitTorus.isCommMonObj {k : Type u} [Field k]
    {A : Grp (Over (Spec (.of k)))} (hA : IsSplitTorus k A) : IsCommMonObj A.X := by
  constructor
  have hm : fst A.X A.X * snd A.X A.X = μ[A.X] := by
    rw [CategoryTheory.Hom.mul_def, lift_fst_snd, Category.id_comp]
  rw [← hm, MonObj.comp_mul, braiding_hom_fst, braiding_hom_snd]
  exact hA.points_mul_comm (snd A.X A.X) (fst A.X A.X)

set_option backward.isDefEq.respectTransparency false in
private theorem diagGroup_hom_ext_of_characters {R : CommRingCat.{u}}
    {M : Type u} [AddCommGroup M] {X : Over (Spec R)}
    {p q : X ⟶ diagGroupOver R M}
    (h : ∀ χ : CharacterGroup R (Grp.mk (diagGroupOver R M)), p ≫ χ.hom.hom = q ≫ χ.hom.hom) :
    p = q := by
  let := gammaAlgebra R X
  let C := AddMonoidAlgebra R M
  apply (specRepresentability R C).homEquiv.injective
  change homOverToAlgHom R C X p = homOverToAlgHom R C X q
  apply AddMonoidAlgebra.algHom_ext
  · intro m
    let χ := diagonalMonomialCharacter R M m
    let z := (Scheme.ΓSpecIso (.of (LaurentPolynomial R))).inv (LaurentPolynomial.T 1)
    have hm := congrArg (fun f : X ⟶ multiplicativeGroup R ↦ f.left.appTop z) (h χ)
    simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hm
    change p.left.appTop (characterCoordinate R χ) = q.left.appTop (characterCoordinate R χ) at hm
    rw [characterCoordinate_diagonalMonomialCharacter] at hm
    exact hm
  · exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
/-- Algebraic characters of a split torus separate its points over every test scheme. -/
theorem IsSplitTorus.hom_ext_of_characters {k : Type u} [Field k]
    {A : Grp (Over (Spec (.of k)))} (hA : IsSplitTorus k A)
    {X : Over (Spec (.of k))} {p q : X ⟶ A.X}
    (h : ∀ χ : CharacterGroup (.of k) A, p ≫ χ.hom.hom = q ≫ χ.hom.hom) :
    p = q := by
  obtain ⟨M, _, ⟨e⟩⟩ := hA
  let d := (Grp.forget (Over (Spec (.of k)))).mapIso e
  have heq : p ≫ d.hom = q ≫ d.hom := by
    apply diagGroup_hom_ext_of_characters
    intro χ
    rw [Category.assoc, Category.assoc]
    exact h (e.hom ≫ χ)
  exact (cancel_mono d.hom).mp heq

set_option backward.isDefEq.respectTransparency false in
/-- The character form of a reflection on a split torus determines the
corresponding equality of morphisms on the torus. The integer attached to
each character is its exponent after composition with the cocharacter. -/
theorem IsSplitTorus.reflection_hom_eq_of_characters {k : Type u} [Field k]
    {A : Grp (Over (Spec (.of k)))} (hA : IsSplitTorus k A)
    (s : A ⟶ A) (α : CharacterGroup (.of k) A) (c : CocharacterGroup (.of k) A)
    (m : CharacterGroup (.of k) A → ℤ)
    (hpair : ∀ χ, c.hom.hom ≫ χ.hom.hom = (𝟙 (multiplicativeGroup (.of k))) ^ m χ)
    (hs : ∀ χ, s.hom.hom ≫ χ.hom.hom = χ.hom.hom * α.hom.hom ^ (-m χ)) :
    s.hom.hom = (𝟙 A.X) * (α.hom.hom ≫ c.hom.hom)⁻¹ := by
  apply hA.hom_ext_of_characters
  intro χ
  rw [hs, MonObj.mul_comp, Category.id_comp, GrpObj.inv_comp, Category.assoc,
    hpair χ, GrpObj.comp_zpow]
  have hid : α.hom.hom ≫ 𝟙 (multiplicativeGroup (.of k)) = α.hom.hom := Category.comp_id _
  rw [hid, zpow_neg]

set_option backward.isDefEq.respectTransparency false in
/-- Pullback along the algebraic torus reflection has the root-datum formula
for each character, with its exponent given by the character–cocharacter pairing. -/
theorem reflection_character_eq_of_hom_eq {k : Type u} [Field k]
    {A : Grp (Over (Spec (.of k)))} (s : A ⟶ A)
    (α : CharacterGroup (.of k) A) (c : CocharacterGroup (.of k) A)
    (hs : s.hom.hom = (𝟙 A.X) * (α.hom.hom ≫ c.hom.hom)⁻¹)
    (χ : CharacterGroup (.of k) A) (m : ℤ)
    (hpair : c.hom.hom ≫ χ.hom.hom = (𝟙 (multiplicativeGroup (.of k))) ^ m) :
    s.hom.hom ≫ χ.hom.hom = χ.hom.hom * α.hom.hom ^ (-m) := by
  rw [hs, MonObj.mul_comp, Category.id_comp, GrpObj.inv_comp, Category.assoc, hpair,
    GrpObj.comp_zpow]
  have hid : α.hom.hom ≫ 𝟙 (multiplicativeGroup (.of k)) = α.hom.hom := Category.comp_id _
  rw [hid, zpow_neg]

set_option backward.isDefEq.respectTransparency false in
/-- The algebraic reflection fixes every point of the root kernel over every
test scheme. -/
theorem reflection_fixes_character_kernel {k : Type u} [Field k]
    {A : Grp (Over (Spec (.of k)))} (s : A ⟶ A)
    (α : CharacterGroup (.of k) A) (c : CocharacterGroup (.of k) A)
    (hs : s.hom.hom = (𝟙 A.X) * (α.hom.hom ≫ c.hom.hom)⁻¹)
    {X : Over (Spec (.of k))} (p : X ⟶ A.X)
    (hp : p ≫ α.hom.hom = (1 : X ⟶ (𝔾ₘ (.of k)).X)) : p ≫ s.hom.hom = p := by
  have hid : p ≫ 𝟙 A.X = p := Category.comp_id _
  rw [hs, MonObj.comp_mul, hid, GrpObj.comp_inv, ← Category.assoc, hp,
    MonObj.one_comp, inv_one, mul_one]

set_option backward.isDefEq.respectTransparency false in
/-- Multiplying the identity by the pointwise inverse of an endomorphism of a
split torus gives an algebraic group endomorphism. -/
theorem IsSplitTorus.exists_id_mul_inv_hom {k : Type u} [Field k]
    {A : Grp (Over (Spec (.of k)))} (hA : IsSplitTorus k A) (q : A ⟶ A) :
    ∃ w : A ⟶ A, w.hom.hom = (𝟙 A.X) * (q.hom.hom)⁻¹ := by
  let : IsCommMonObj A.X := hA.isCommMonObj
  let f : A.X ⟶ A.X := (𝟙 A.X) * (q.hom.hom)⁻¹
  let : IsMonHom f := by
    dsimp only [f]
    rw [CategoryTheory.Hom.mul_def]
    infer_instance
  exact ⟨Grp.homMk f, rfl⟩

end Langlands.Tori
