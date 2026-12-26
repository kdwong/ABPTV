import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootCurves
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterConjugation
import LanglandsLean.AlgebraicGroups.Tori.CocharacterDifferential

/-!
# Cocharacter conjugation in the original real algebraic group

The home entry is `unitary_shimura.cocharacter_conjugation`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme TauCeti
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "Line" => specOver ℝ (Polynomial ℝ)

attribute [local instance] Langlands.AlgebraicGeometry.originalCompactComponentsOver
local instance filtrationGrpObj (G : Grp (Over S)) : GrpObj (G.X.left.asOver S) := G.grp

variable {G : Grp (Over S)} {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)

/-- The subgroup of original real points preserving the weight filtration
in the specified faithful matrix representation.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
def cocharacterFiltrationStabilizer (m : Fin n → ℤ) : Subgroup (pt ⟶ G.X) :=
  (cocharacterMatrixStabilizer (B := ℝ) m).comap (generalLinearRealPointHom G.X.left n f)

private def cocharacterFiltrationMatrixHom (m : Fin n → ℤ) :
    cocharacterFiltrationStabilizer f m →* cocharacterMatrixStabilizer (B := ℝ) m where
  toFun g := ⟨generalLinearRealPointHom G.X.left n f g.val, g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g.val h.val)

private def cocharacterFiltrationPolynomial (m : Fin n → ℤ) :
    cocharacterFiltrationStabilizer f m →* Matrix.GeneralLinearGroup (Fin n) (Polynomial ℝ) :=
  (cocharacterConjugationFamily m).comp (cocharacterFiltrationMatrixHom f m)

section

variable [IsClosedImmersion f.hom.hom.left] (m : Fin n → ℤ) (c : 𝔾ₘ R ⟶ G)
  (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))

set_option backward.isDefEq.respectTransparency false in
include hc in
private theorem exists_cocharacterFiltrationPolynomialCurve
    (g : cocharacterFiltrationStabilizer f m) :
    ∃ curve : Line ⟶ G.X, (∀ t : ℝ,
      generalLinearRealPointHom G.X.left n f (specOverHom ℝ (Polynomial.aeval t) ≫ curve) =
        Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom t)
          (cocharacterFiltrationPolynomial f m g)) ∧
      ∀ u : ℝˣ, specOverHom ℝ (Polynomial.aeval (u : ℝ)) ≫ curve =
        cocharacterRealMap c u * g.val * (cocharacterRealMap c u)⁻¹ := by
  let U := cocharacterFiltrationPolynomial f m g
  let v : Line ⟶ (GeneralLinear.groupScheme ℝ n).X :=
    (GeneralLinear.schemePointsMulEquiv n (Polynomial ℝ)).symm U
  let ρ := generalLinearRealPointHom G.X.left n f
  let cR := cocharacterRealMap c
  have hv (t : ℝ) :
      GeneralLinear.schemePointsMulEquiv n ℝ (specOverHom ℝ (Polynomial.aeval t) ≫ v) =
        Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom t) U := by
    have hmap : GeneralLinear.schemePointsMulEquiv n ℝ
        (specOverHom ℝ (Polynomial.aeval t) ≫ v) =
          Matrix.GeneralLinearGroup.map (Polynomial.aeval t).toRingHom
            (GeneralLinear.schemePointsMulEquiv n (Polynomial ℝ) v) :=
      GeneralLinear.schemePointsMulEquiv_mapValue n (Polynomial ℝ) (Polynomial.aeval t) v
    have he : (Polynomial.aeval t : Polynomial ℝ →ₐ[ℝ] ℝ).toRingHom =
        Polynomial.evalRingHom t := Polynomial.coe_aeval_eq_evalRingHom t
    have hU : GeneralLinear.schemePointsMulEquiv n (Polynomial ℝ) v = U :=
      MulEquiv.apply_symm_apply _ _
    exact hmap.trans (congrArg₂ (fun a b ↦ Matrix.GeneralLinearGroup.map a b) he hU)
  have hR (u : ℝˣ) :
      ρ (cR u * g.val * (cR u)⁻¹) =
        Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom (u : ℝ)) U := by
    have hi : (ρ ((cR u)⁻¹) : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal (fun i ↦ ((u ^ (-m i) : ℝˣ) : ℝ)) := by
      rw [← map_inv cR, hc]
      simp only [inv_zpow, zpow_neg]
    apply Units.ext
    simp only [map_mul, Units.val_mul]
    change (ρ (cR u) : Matrix (Fin n) (Fin n) ℝ) * (ρ g.val : Matrix (Fin n) (Fin n) ℝ) *
      (ρ ((cR u)⁻¹) : Matrix (Fin n) (Fin n) ℝ) = _
    rw [show (ρ (cR u) : Matrix (Fin n) (Fin n) ℝ) = _ from hc u, hi]
    exact (cocharacterConjugationFamily_eval_unit m (cocharacterFiltrationMatrixHom f m g) u).symm
  let : IsAffine (GeneralLinear.groupScheme ℝ n).X.left := inferInstanceAs
    (IsAffine (Spec (.of (GeneralLinear.coordinateHopfAlgebra ℝ n))))
  obtain ⟨curve, hcurve⟩ := exists_factor_of_comp_polynomial_infinite_realPoints f.hom.hom v
    (Set.Ioi 0) (Set.Ioi_infinite 0) (by
      intro t ht
      let u := Units.mk0 t (ne_of_gt ht)
      refine ⟨cR u * g.val * (cR u)⁻¹, (GeneralLinear.schemePointsMulEquiv n ℝ).injective ?_⟩
      exact (hR u).trans (hv t).symm)
  have hM (t : ℝ) :
      ρ (specOverHom ℝ (Polynomial.aeval t) ≫ curve) =
        Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom t) U := by
    change GeneralLinear.schemePointsMulEquiv n ℝ
      ((specOverHom ℝ (Polynomial.aeval t) ≫ curve) ≫ f.hom.hom) = _
    rw [Category.assoc, hcurve]
    exact hv t
  refine ⟨curve, hM, fun u ↦ ?_⟩
  apply injective_generalLinearRealPointHom G.X.left n f
  exact (hM (u : ℝ)).trans (hR u).symm

set_option backward.isDefEq.respectTransparency false in
include hc in
/-- For each point preserving the weight filtration, conjugation by the
cocharacter extends to a curve in the original group. Its value at zero
has precisely the equal-weight blocks of the original point.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_cocharacterFiltrationConjugationCurve
    (g : cocharacterFiltrationStabilizer f m) :
    ∃ curve : Line ⟶ G.X,
      (∀ u : ℝˣ, specOverHom ℝ (Polynomial.aeval (u : ℝ)) ≫ curve =
        cocharacterRealMap c u * g.val * (cocharacterRealMap c u)⁻¹) ∧
      ∀ i j, (generalLinearRealPointHom G.X.left n f
          (specOverHom ℝ (Polynomial.aeval (0 : ℝ)) ≫ curve)) i j =
        if m i = m j then (generalLinearRealPointHom G.X.left n f g.val) i j else 0 := by
  obtain ⟨curve, hM, hcurve⟩ := exists_cocharacterFiltrationPolynomialCurve f m c hc g
  refine ⟨curve, hcurve, fun i j ↦ ?_⟩
  rw [hM]
  exact cocharacterConjugationFamily_eval_zero m (cocharacterFiltrationMatrixHom f m g) i j

set_option backward.isDefEq.respectTransparency false in
include hc in
/-- Specialization of the original conjugation curve at zero is a group
homomorphism that projects onto the equal-weight blocks.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_cocharacterFiltrationRetraction :
    ∃ r : cocharacterFiltrationStabilizer f m →* (pt ⟶ G.X),
      (∀ (g : cocharacterFiltrationStabilizer f m) (i j : Fin n),
        (generalLinearRealPointHom G.X.left n f (r g)) i j =
          if m i = m j then (generalLinearRealPointHom G.X.left n f g.val) i j else 0) ∧
      ∀ x : pt ⟶ G.X, x ∈ r.range ↔
        ∀ i j : Fin n, m i ≠ m j → (generalLinearRealPointHom G.X.left n f x) i j = 0 := by
  choose curve hcurve using exists_cocharacterFiltrationPolynomialCurve f m c hc
  let r (g : cocharacterFiltrationStabilizer f m) :=
    specOverHom ℝ (Polynomial.aeval (0 : ℝ)) ≫ curve g
  let ρ := generalLinearRealPointHom G.X.left n f
  let F := (Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom (0 : ℝ))).comp
    (cocharacterFiltrationPolynomial f m)
  have hr (g : cocharacterFiltrationStabilizer f m) : ρ (r g) = F g := (hcurve g).1 0
  have hρ := injective_generalLinearRealPointHom G.X.left n f
  let rHom : cocharacterFiltrationStabilizer f m →* (pt ⟶ G.X) :=
    { toFun := r
      map_one' := hρ (by rw [hr, map_one, map_one])
      map_mul' := fun g h ↦ hρ (by
        change ρ (r (g * h)) = ρ (r g * r h)
        rw [map_mul, hr, hr, hr, map_mul]) }
  have hentries (g : cocharacterFiltrationStabilizer f m) (i j : Fin n) :
      (ρ (rHom g)) i j = if m i = m j then (ρ g.val) i j else 0 := by
    change (ρ (r g)) i j = _
    rw [hr]
    exact cocharacterConjugationFamily_eval_zero m (cocharacterFiltrationMatrixHom f m g) i j
  refine ⟨rHom, hentries, fun x ↦ ?_⟩
  constructor
  · rintro ⟨g, rfl⟩ i j hij
    rw [hentries, if_neg hij]
  · intro hx
    have hxP : x ∈ cocharacterFiltrationStabilizer f m := by
      change (ρ x : Matrix (Fin n) (Fin n) ℝ).BlockTriangular (fun i ↦ -m i)
      intro i j hij
      exact hx i j (fun he ↦ by simp [he] at hij)
    let g : cocharacterFiltrationStabilizer f m := ⟨x, hxP⟩
    refine ⟨g, hρ (Units.ext ?_)⟩
    apply Matrix.ext
    intro i j
    change (ρ (rHom g)) i j = (ρ x) i j
    rw [hentries]
    split
    · rfl
    · exact (hx i j ‹_›).symm

end

end Langlands.RealCoveringGroups
