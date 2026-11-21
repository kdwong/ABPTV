import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitRealRootDatumCharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedSplitLinearGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CorootReflectionRealPoints

/-!
# Compact coordinates on a split real torus

The cocharacter lattice is the existing lattice of a `SplitRealRootDatum`.
Evaluation at minus one is performed on its actual algebraic cocharacters.
Home entry: `unitary_shimura.associated_root_datum_and_cartan_image`.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite Module
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Pointwise
namespace Langlands.RealCoveringGroups
local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "Torus" T:arg => Subobject.underlying.obj T

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {D : RootDatum I X Y} {G : Grp (Over S)} {T : Subobject G}

set_option backward.isDefEq.respectTransparency false in
/-- Cocharacter addition is the product of the actual algebraic morphisms. -/
theorem SplitRealRootDatum.cocharacter_add_hom (d : SplitRealRootDatum D G T) (y z : Y) :
    (d.cocharacter (y + z)).hom.hom =
      (d.cocharacter y).hom.hom * (d.cocharacter z).hom.hom := by
  let : IsCommMonObj (Torus T).X := d.split.isCommMonObj
  apply d.split.hom_ext_of_characters
  intro χ
  obtain ⟨x, rfl⟩ := d.character.surjective χ
  rw [MonObj.mul_comp, d.pairing, d.pairing, d.pairing, map_add, zpow_add]

/-- Characters of the split torus separate the actual real points. -/
theorem SplitRealRootDatum.realPoint_ext (d : SplitRealRootDatum D G T)
    {p q : pt ⟶ (Torus T).X}
    (h : ∀ x, characterRealUnit (d.character x) p = characterRealUnit (d.character x) q) :
    p = q := by
  apply d.split.hom_ext_of_characters
  intro χ
  obtain ⟨x, rfl⟩ := d.character.surjective χ
  rw [← gmRealPoint_characterRealUnit, ← gmRealPoint_characterRealUnit, h x]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at minus one sends a cocharacter to its actual real torus point.
`Multiplicative` only writes the lattice addition multiplicatively. -/
def SplitRealRootDatum.cocharacterSignHom (d : SplitRealRootDatum D G T) :
    Multiplicative Y →* (pt ⟶ (Torus T).X) where
  toFun y := cocharacterRealMap (d.cocharacter y.toAdd) (-1)
  map_one' := by
    apply d.realPoint_ext
    intro x
    rw [characterRealUnit_cocharacterRealMap_of_eq_zpow _ _ _ (d.pairing x _),
      characterRealUnit_one]
    simp
  map_mul' y z := by
    change gmRealPoint (-1) ≫ (d.cocharacter (y.toAdd + z.toAdd)).hom.hom = _
    rw [d.cocharacter_add_hom, MonObj.comp_mul]
    rfl

/-- The kernel of cocharacter evaluation at minus one is twice the lattice. -/
theorem SplitRealRootDatum.cocharacter_neg_one_eq_one_iff
    [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (d : SplitRealRootDatum D G T) (y : Y) :
    cocharacterRealMap (d.cocharacter y) (-1) = 1 ↔
      y ∈ (2 : ℤ) • (⊤ : Submodule ℤ Y) := by
  classical
  constructor
  · intro h
    let b := Module.Free.chooseBasis ℤ Y
    let := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ Y)
    have heven (i : Module.Free.ChooseBasisIndex ℤ Y) : (2 : ℤ) ∣ b.coord i y := by
      let x := D.toPerfPair.symm (b.coord i)
      have hc := characterRealUnit_cocharacterRealMap_of_eq_zpow
        (d.character x) (d.cocharacter y) _ (d.pairing x y) (-1)
      rw [h, characterRealUnit_one] at hc
      have hx : D.toLinearMap x y = b.coord i y :=
        DFunLike.congr_fun (D.toPerfPair.apply_symm_apply (b.coord i)) y
      rw [hx] at hc
      rcases Int.even_or_odd (b.coord i y) with he | ho
      · exact even_iff_two_dvd.mp he
      · rw [ho.neg_one_zpow] at hc
        have hv := congrArg (fun u : ℝˣ ↦ (u : ℝ)) hc
        norm_num at hv
    choose k hk using heven
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨∑ i, k i • b i, Submodule.mem_top, ?_⟩
    rw [Finset.smul_sum]
    calc
      _ = ∑ i, b.coord i y • b i := by simp only [smul_smul, ← hk]
      _ = y := b.sum_repr y
  · intro hy
    obtain ⟨z, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    apply d.realPoint_ext
    intro x
    rw [characterRealUnit_cocharacterRealMap_of_eq_zpow _ _ _ (d.pairing x _),
      characterRealUnit_one, map_smul]
    change (-1 : ℝˣ) ^ (2 * D.toLinearMap x z) = 1
    rw [zpow_mul]
    norm_num

set_option backward.isDefEq.respectTransparency false in
/-- The actual endpoint map is natural for a torus homomorphism that induces
its prescribed cocharacter-lattice map. -/
theorem SplitRealRootDatum.cocharacter_neg_one_naturality
    {J X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
    {D' : RootDatum J X' Y'} {G' : Grp (Over S)} {T' : Subobject G'}
    (d : SplitRealRootDatum D G T) (d' : SplitRealRootDatum D' G' T')
    (f : Torus T ⟶ Torus T') (ψ : Y →ₗ[ℤ] Y')
    (hf : ∀ y, d.cocharacter y ≫ f = d'.cocharacter (ψ y)) (y : Y) :
    ((yonedaGrp.map f).app (op pt)).hom (cocharacterRealMap (d.cocharacter y) (-1)) =
      cocharacterRealMap (d'.cocharacter (ψ y)) (-1) := by
  change (gmRealPoint (-1) ≫ (d.cocharacter y).hom.hom) ≫ f.hom.hom = _
  rw [Category.assoc]
  change gmRealPoint (-1) ≫ (d.cocharacter y ≫ f).hom.hom = _
  rw [hf]
  rfl


set_option backward.isDefEq.respectTransparency false in
private theorem torus_basis_reconstruction {J : Type*} [Fintype J]
    (d : SplitRealRootDatum D G T) (b : Module.Basis J ℤ Y) :
    letI : IsCommMonObj (Torus T).X := d.split.isCommMonObj
    (∏ j, d.character (D.toPerfPair.symm (b.coord j)) ≫ d.cocharacter (b j)) =
      𝟙 (Torus T) := by
  classical
  let : IsCommMonObj (Torus T).X := d.split.isCommMonObj
  let : IsCommMonObj (multiplicativeGroup R) :=
    (isSplitTorus_splitTorus ℝ (FGModuleCat.of ℤ ℤ)).isCommMonObj
  let f := ∏ j, d.character (D.toPerfPair.symm (b.coord j)) ≫ d.cocharacter (b j)
  apply Grp.hom_ext
  apply d.split.hom_ext_of_characters
  intro χ
  obtain ⟨x, rfl⟩ := d.character.surjective χ
  have he : f ≫ d.character x = d.character x := by
    apply SplitRealRootDatum.character_eq_of_pairing d
    intro y
    let evaluate : (Torus T ⟶ Torus T) →* (multiplicativeGroup R ⟶ multiplicativeGroup R) := {
      toFun := fun g ↦ ((d.cocharacter y).hom.hom ≫ g.hom.hom) ≫ (d.character x).hom.hom
      map_one' := by
        change ((d.cocharacter y).hom.hom ≫ 1) ≫ (d.character x).hom.hom = 1
        rw [MonObj.comp_one, MonObj.one_comp]
      map_mul' := fun g h ↦ by
        change (((d.cocharacter y).hom.hom ≫ (g.hom.hom * h.hom.hom)) ≫
          (d.character x).hom.hom) = _
        rw [MonObj.comp_mul, MonObj.mul_comp] }
    change evaluate f = _
    change evaluate (∏ j, _) = _
    rw [map_prod]
    have ht (j : J) :
        evaluate (d.character (D.toPerfPair.symm (b.coord j)) ≫ d.cocharacter (b j)) =
          (𝟙 (multiplicativeGroup R)) ^ (b.coord j y * D.toLinearMap x (b j)) := by
      change ((d.cocharacter y).hom.hom ≫
        ((d.character (D.toPerfPair.symm (b.coord j))).hom.hom ≫
          (d.cocharacter (b j)).hom.hom)) ≫ (d.character x).hom.hom = _
      rw [← Category.assoc (d.cocharacter y).hom.hom, d.pairing]
      have hc : D.toLinearMap (D.toPerfPair.symm (b.coord j)) = b.coord j :=
        D.toPerfPair.apply_symm_apply _
      rw [hc, Category.assoc, d.pairing, GrpObj.comp_zpow]
      exact (congrArg (fun v : multiplicativeGroup R ⟶ multiplicativeGroup R ↦
        v ^ D.toLinearMap x (b j))
        (Category.comp_id ((𝟙 (multiplicativeGroup R)) ^ b.coord j y))).trans
          (zpow_mul _ _ _).symm
    simp_rw [ht]
    have hpow (s : Finset J) (n : J → ℤ) :
        (∏ j ∈ s, (𝟙 (multiplicativeGroup R)) ^ n j) =
          (𝟙 (multiplicativeGroup R)) ^ (∑ j ∈ s, n j) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj hs => rw [Finset.prod_insert hj, Finset.sum_insert hj, hs, zpow_add]
    rw [hpow]
    congr 1
    calc
      (∑ j, b.coord j y * D.toLinearMap x (b j)) =
          D.toLinearMap x (∑ j, b.coord j y • b j) := by simp only [map_sum, map_smul, smul_eq_mul]
      _ = D.toLinearMap x y := by
        rw [show (∑ j, b.coord j y • b j) = y from b.sum_repr y]
  change (f ≫ d.character x).hom.hom = (𝟙 (Torus T).X) ≫ (d.character x).hom.hom
  rw [he]
  exact (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Every square-one real torus point is the evaluation at minus one of an
actual algebraic cocharacter in the prescribed cocharacter lattice. -/
theorem SplitRealRootDatum.exists_cocharacter_neg_one_of_sq_eq_one
    [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (d : SplitRealRootDatum D G T) (p : pt ⟶ (Torus T).X) (hp : p ^ 2 = 1) :
    ∃ y : Y, cocharacterRealMap (d.cocharacter y) (-1) = p := by
  classical
  let : IsCommMonObj (Torus T).X := d.split.isCommMonObj
  let : CommGroup (pt ⟶ (Torus T).X) :=
    { (inferInstance : Group (pt ⟶ (Torus T).X)) with
      mul_comm := realPoints_mul_comm (Torus T) d.split }
  let b := Module.Free.chooseBasis ℤ Y
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ Y)
  let χ i := d.character (D.toPerfPair.symm (b.coord i))
  have hsign (i : Module.Free.ChooseBasisIndex ℤ Y) :
      ∃ n : ℤ, characterRealUnit (χ i) p = (-1 : ℝˣ) ^ n := by
    have hs : (characterRealUnit (χ i) p) ^ 2 = 1 := by
      change (characterRealUnitHom (Torus T) (χ i) p) ^ 2 = 1
      rw [← map_pow (characterRealUnitHom (Torus T) (χ i)), hp, map_one]
    have hv := congrArg (fun u : ℝˣ ↦ (u : ℝ)) hs
    change ((characterRealUnit (χ i) p : ℝ) ^ 2) = 1 at hv
    rcases sq_eq_one_iff.mp hv with h | h
    · refine ⟨0, ?_⟩
      apply Units.ext
      simpa using h
    · refine ⟨1, ?_⟩
      apply Units.ext
      simpa using h
  choose n hn using hsign
  let y : Y := (∏ i, (Multiplicative.ofAdd (b i)) ^ n i).toAdd
  refine ⟨y, ?_⟩
  let eval : (Torus T ⟶ Torus T) →* (pt ⟶ (Torus T).X) := {
    toFun := fun g ↦ p ≫ g.hom.hom
    map_one' := by change p ≫ 1 = 1; exact MonObj.comp_one _
    map_mul' := fun g h ↦ by change p ≫ (g.hom.hom * h.hom.hom) = _; rw [MonObj.comp_mul] }
  have hp' := congrArg eval (torus_basis_reconstruction d b)
  rw [map_prod] at hp'
  have he : eval (𝟙 (Torus T)) = p := by
    change p ≫ 𝟙 (Torus T).X = p
    exact Category.comp_id p
  rw [he] at hp'
  change d.cocharacterSignHom (∏ i, (Multiplicative.ofAdd (b i)) ^ n i) = p
  rw [map_prod]
  apply Eq.trans _ hp'
  apply Finset.prod_congr rfl
  intro i _
  rw [map_zpow]
  change (cocharacterRealMap (d.cocharacter (b i)) (-1)) ^ n i =
    p ≫ ((χ i).hom.hom ≫ (d.cocharacter (b i)).hom.hom)
  rw [← map_zpow, ← hn i, cocharacterRealMap_apply,
    gmRealPoint_characterRealUnit, Category.assoc]

/-- The range of the actual endpoint homomorphism is precisely the compact
(square-one) subgroup of the split real torus. -/
theorem SplitRealRootDatum.mem_range_cocharacterSignHom_iff
    [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (d : SplitRealRootDatum D G T) (p : pt ⟶ (Torus T).X) :
    p ∈ d.cocharacterSignHom.range ↔ p ^ 2 = 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    change (cocharacterRealMap (d.cocharacter y.toAdd) (-1)) ^ 2 = 1
    rw [← map_pow]
    norm_num
  · intro hp
    obtain ⟨y, hy⟩ := d.exists_cocharacter_neg_one_of_sq_eq_one p hp
    exact ⟨Multiplicative.ofAdd y, hy⟩

end Langlands.RealCoveringGroups


