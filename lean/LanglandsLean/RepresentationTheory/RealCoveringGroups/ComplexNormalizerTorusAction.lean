import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointStructures
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicNormalizerQuotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusMatrix
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # Descent of conjugation on the original split torus -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

local notation "R" => CommRingCat.of ℝ
local notation "SR" => specOver ℝ ℝ
local notation "SC" => specOver ℝ ℂ
local notation "b" => specOverHom ℝ (Algebra.ofId ℝ ℂ)

abbrev normalizerActionOver := fun X ↦ @RealGroupPoints.over X
abbrev normalizerActionGrpObj := fun X ↦ @RealGroupPoints.groupObject X
attribute [local instance] normalizerActionOver normalizerActionGrpObj

private theorem permMatrix_mul_diagonal_of_eq {A Idx : Type*} [CommRing A]
    [Fintype Idx] [DecidableEq Idx] (σ : Equiv.Perm Idx) {x y : Idx → A}
    (h : ∀ i, y (σ i) = x i) :
    (σ⁻¹).permMatrix A * Matrix.diagonal x = Matrix.diagonal y * (σ⁻¹).permMatrix A := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : j = σ.symm i
  · have hi : σ j = i := by rw [hij, Equiv.apply_symm_apply]
    rw [← hi, h j, mul_comm]
  · simp [Equiv.toPEquiv_apply, Equiv.Perm.inv_def, Ne.symm hij]

variable (G : Grp (Over (Spec R))) (P : Subobject G)

local notation "T" => (P : Grp (Over (Spec R)))
local notation "j" => P.arrow.hom.hom
local notation "TC" => subgroupSchemePoints G P SC
local notation "NC" => Subgroup.normalizer (TC : Set (SC ⟶ G.X))

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_torus_hom_of_mem_complexNormalizer
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T)
    {d : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ d) [IsClosedImmersion f.hom.hom.left]
    (hdiag : ∀ p : SC ⟶ (T).X, ∃ x : Fin d → ℂ,
      (GeneralLinear.schemePointsMulEquiv d ℂ (p ≫ j ≫ f.hom.hom) : Matrix (Fin d) (Fin d) ℂ) =
        Matrix.diagonal x)
    (n : SC ⟶ G.X) (hn : n ∈ NC) :
    ∃ s : T ⟶ T, ∀ p : SC ⟶ (T).X,
      p ≫ s.hom.hom ≫ j = MulAut.conj n (p ≫ j) := by
  let GLR := GeneralLinear.groupScheme ℝ d
  let M := Matrix (Fin d) (Fin d) ℂ
  let eC : (SC ⟶ GLR.X) ≃* Mˣ := GeneralLinear.schemePointsMulEquiv d ℂ
  let eR : (SR ⟶ GLR.X) ≃* (Matrix (Fin d) (Fin d) ℝ)ˣ := GeneralLinear.schemePointsMulEquiv d ℝ
  let i : T ⟶ GLR := P.arrow ≫ f
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsClosedImmersion i.hom.hom.left := by
    change IsClosedImmersion (P.arrow.hom.hom.left ≫ f.hom.hom.left)
    infer_instance
  let ρ : (SC ⟶ G.X) →* Mˣ := eC.toMonoidHom.comp ((yonedaGrp.map f).app (op SC)).hom
  obtain ⟨σ, hσ⟩ := exists_perm_of_conjugates_diagonal (ρ n)
  let Q := (@Matrix.permMatrixHom (Fin d) ℝ _ _ _).toHomUnits σ
  let q : SR ⟶ GLR.X := eR.symm Q
  let c : GLR ⟶ GLR := Grp.homMk (conjugationByRealPoint GLR.X.left q)
  have hQ : (eC (b ≫ q) : M) = (σ⁻¹).permMatrix ℂ := by
    have he : eC (b ≫ q) = Matrix.GeneralLinearGroup.map
        (Algebra.ofId ℝ ℂ).toRingHom (eR q) :=
      GeneralLinear.schemePointsMulEquiv_mapValue d ℝ (Algebra.ofId ℝ ℂ) q
    rw [he, show eR q = Q from eR.apply_symm_apply Q]
    ext k l
    change algebraMap ℝ ℂ ((σ⁻¹).permMatrix ℝ k l) = (σ⁻¹).permMatrix ℂ k l
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite, map_one, map_zero]
    split <;> simp_all
  have hnorm (p : SC ⟶ (T).X) :
      ∃ p' : SC ⟶ (T).X, p' ≫ j = MulAut.conj n (p ≫ j) := by
    have hp : p ≫ j ∈ TC := (mem_subgroupSchemePoints_iff G P SC _).mpr ⟨p, rfl⟩
    exact (mem_subgroupSchemePoints_iff G P SC _).mp
      ((Subgroup.mem_normalizer_iff.mp hn _).mp hp)
  have hc (p : SC ⟶ (T).X) :
      p ≫ (i ≫ c).hom.hom = MulAut.conj n (p ≫ j) ≫ f.hom.hom := by
    obtain ⟨p', hp'⟩ := hnorm p
    obtain ⟨x, hx⟩ := hdiag p
    obtain ⟨y, hy⟩ := hdiag p'
    change (eC (p ≫ j ≫ f.hom.hom) : M) = Matrix.diagonal x at hx
    change (eC (p' ≫ j ≫ f.hom.hom) : M) = Matrix.diagonal y at hy
    have hm : ρ n * ρ (p ≫ j) * (ρ n)⁻¹ = ρ (p' ≫ j) := by
      rw [hp', MulAut.conj_apply, map_mul, map_mul, map_inv]
    have hmat := congrArg (fun g : Mˣ ↦ (g : M)) hm
    change (ρ n : M) * (eC ((p ≫ j) ≫ f.hom.hom) : M) * (↑(ρ n)⁻¹ : M) =
      (eC ((p' ≫ j) ≫ f.hom.hom) : M) at hmat
    rw [Category.assoc, Category.assoc, hx, hy] at hmat
    have hPdiag := permMatrix_mul_diagonal_of_eq σ (hσ x y hmat)
    have hconj : p ≫ (i ≫ c).hom.hom =
        (b ≫ q) * (p ≫ i.hom.hom) * (b ≫ q)⁻¹ := by
      rw [Grp.comp_hom_hom, ← Category.assoc]
      change (p ≫ i.hom.hom) ≫ conjugationByRealPoint GLR.X.left q = _
      exact comp_conjugationByRealPoint GLR.X.left q (p ≫ i.hom.hom)
    apply eC.injective
    rw [hconj, ← hp', map_mul, map_mul, map_inv]
    apply Units.ext
    change (eC (b ≫ q) : M) * (eC (p ≫ i.hom.hom) : M) * (↑(eC (b ≫ q))⁻¹ : M) =
      (eC ((p' ≫ j) ≫ f.hom.hom) : M)
    rw [show i.hom.hom = j ≫ f.hom.hom from Grp.comp_hom_hom _ _, Category.assoc, hx, hy]
    calc
      _ = Matrix.diagonal y * (eC (b ≫ q) : M) * (↑(eC (b ≫ q))⁻¹ : M) := by
        rw [hQ, hPdiag]
      _ = _ := by rw [mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨s, hs⟩ := exists_groupHom_factor_of_comp_squareRealPoints T hT i (i ≫ c) (by
    intro p
    obtain ⟨p', hp'⟩ := hnorm (b ≫ p ^ 2)
    apply exists_realPoint_factor_of_complexPoint_factor i ((p ^ 2) ≫ (i ≫ c).hom.hom) p'
    rw [Grp.comp_hom_hom, ← Category.assoc, hp', ← hc, Category.assoc])
  refine ⟨s, fun p ↦ ?_⟩
  let : Mono f.hom.hom := Over.mono_of_mono_left f.hom.hom
  apply (cancel_mono f.hom.hom).mp
  calc
    _ = p ≫ (s ≫ i).hom.hom := by simp only [i, Grp.comp_hom_hom, Category.assoc]
    _ = p ≫ (i ≫ c).hom.hom := congrArg (fun a : T ⟶ GLR ↦ p ≫ a.hom.hom) hs
    _ = _ := hc p

set_option backward.isDefEq.respectTransparency false in
private theorem torus_hom_ext_of_complexPoints
    {A : Grp (Over (Spec R))} [IsAffine A.X.left] (hA : IsSplitTorus ℝ A)
    {u v : A ⟶ A} (h : ∀ p : SC ⟶ A.X, p ≫ u.hom.hom = p ≫ v.hom.hom) :
    u = v := by
  apply Grp.hom_ext
  apply eq_of_comp_squareRealPoints A hA
  intro p
  have hp := h (b ≫ p ^ 2)
  simp only [Category.assoc] at hp
  let : Algebra ℝ Γ(A.X.left, ⊤) := AlgHomPointsPresheaf.gammaAlgebra R A.X
  apply (pointAlgHomEquiv A.X.left).injective
  change pointAlgHom A.X.left ((p ^ 2) ≫ u.hom.hom) =
    pointAlgHom A.X.left ((p ^ 2) ≫ v.hom.hom)
  apply AlgHom.ext
  intro a
  have he := congrArg (fun q : SC ⟶ A.X ↦ pointAlgHom A.X.left q a) hp
  change pointAlgHom A.X.left (points.map ℝ A.X.left (Algebra.ofId ℝ ℂ)
      ((p ^ 2) ≫ u.hom.hom)) a =
    pointAlgHom A.X.left (points.map ℝ A.X.left (Algebra.ofId ℝ ℂ)
      ((p ^ 2) ≫ v.hom.hom)) a at he
  simp only [pointAlgHom_points_map, AlgHom.comp_apply] at he
  exact Complex.ofReal_injective he

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every complex normalizer element of the original split torus acts on
that torus by a unique algebraic group automorphism defined over the reals.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem existsUnique_torus_conjugationIso_of_mem_complexNormalizer
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T)
    (n : SC ⟶ G.X) (hn : n ∈ NC) :
    ∃! s : T ≅ T, ∀ p : SC ⟶ (T).X,
      p ≫ s.hom.hom.hom ≫ j = MulAut.conj n (p ≫ j) := by
  let : LocallyOfFiniteType (G.X.left ↘ Spec R) := inferInstanceAs (LocallyOfFiniteType G.X.hom)
  let : IsAlgebraicGroup G.X.left (Spec R) := inferInstance
  obtain ⟨d, f₀, hf₀⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
  let f₁ : G ⟶ GeneralLinear.groupScheme ℝ d := f₀
  let : IsClosedImmersion f₁.hom.hom.left := hf₀
  obtain ⟨f, hf, hdiag⟩ := exists_closedImmersion_diagonal_on_splitTorus hT P.arrow f₁
  let : IsClosedImmersion f.hom.hom.left := hf
  obtain ⟨u, hu⟩ := exists_torus_hom_of_mem_complexNormalizer G P hP hT f (hdiag ℂ) n hn
  obtain ⟨v, hv⟩ := exists_torus_hom_of_mem_complexNormalizer G P hP hT f (hdiag ℂ) n⁻¹
    ((NC).inv_mem hn)
  let : IsClosedImmersion (j).left := hP
  let : IsAffine (T).X.left := isAffine_of_isAffineHom (j).left
  let : Mono j := Over.mono_of_mono_left j
  have hcomp (m : SC ⟶ G.X) (s t : T ⟶ T)
      (hs : ∀ p : SC ⟶ (T).X, p ≫ s.hom.hom ≫ j = MulAut.conj m (p ≫ j))
      (ht : ∀ p : SC ⟶ (T).X, p ≫ t.hom.hom ≫ j = MulAut.conj m⁻¹ (p ≫ j)) :
      s ≫ t = 𝟙 T := by
    apply torus_hom_ext_of_complexPoints hT
    intro p
    apply (cancel_mono j).mp
    calc
      _ = (p ≫ s.hom.hom) ≫ t.hom.hom ≫ j := by
        simp only [Grp.comp_hom_hom, Category.assoc]
      _ = MulAut.conj m⁻¹ ((p ≫ s.hom.hom) ≫ j) := ht _
      _ = p ≫ j := by
        rw [Category.assoc, hs, MulAut.conj_apply, MulAut.conj_apply]
        group
      _ = _ := by simp
  let s : T ≅ T :=
    ⟨u, v, hcomp n u v hu hv, hcomp n⁻¹ v u hv (by simpa only [inv_inv] using hu)⟩
  refine ⟨s, hu, fun t ht ↦ ?_⟩
  apply Iso.ext
  apply torus_hom_ext_of_complexPoints hT
  intro p
  apply (cancel_mono j).mp
  simpa only [Category.assoc] using (ht p).trans (hu p).symm

local notation "NN" => ((⊤ : Subgroup (SC ⟶ G.X)) ⊓ NC)

section NormalizerAction

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

set_option backward.isDefEq.respectTransparency false in
/-- Conjugation by the complex normalizer acts on the original algebraic torus.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
def complexNormalizerTorusAction
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T) : ↥NN →* Aut T := by
  let he (n : ↥NN) :=
    existsUnique_torus_conjugationIso_of_mem_complexNormalizer G P hP hT n.val n.property.2
  refine
    { toFun := fun n ↦ (he n).choose
      map_one' := (he 1).unique (he 1).choose_spec.1 ?_
      map_mul' := fun n m ↦ (he (n * m)).unique (he (n * m)).choose_spec.1 ?_ }
  · intro p
    change p ≫ 𝟙 (T).X ≫ j = MulAut.conj (1 : SC ⟶ G.X) (p ≫ j)
    simp
  · intro p
    calc
      _ = (p ≫ (he m).choose.hom.hom.hom) ≫ (he n).choose.hom.hom.hom ≫ j := by
        simp only [Aut.Aut_mul_def, Iso.trans_hom, Grp.comp_hom_hom, Category.assoc]
      _ = MulAut.conj n.val ((p ≫ (he m).choose.hom.hom.hom) ≫ j) :=
        (he n).choose_spec.1 _
      _ = MulAut.conj n.val (MulAut.conj m.val (p ≫ j)) := by
        rw [Category.assoc, (he m).choose_spec.1 p]
      _ = _ := by
        change MulAut.conj n.val (MulAut.conj m.val (p ≫ j)) = MulAut.conj (n.val * m.val) (p ≫ j)
        simp only [MulAut.conj_apply]
        group

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on complex points recovers the original conjugation.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem complexNormalizerTorusAction_apply
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T)
    (n : ↥NN) (p : SC ⟶ (T).X) :
    p ≫ (complexNormalizerTorusAction G P hP hT n).hom.hom.hom ≫ j =
      MulAut.conj n.val (p ≫ j) :=
  (existsUnique_torus_conjugationIso_of_mem_complexNormalizer G P hP hT
    n.val n.property.2).choose_spec.1 p

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full complex normalizer quotient acts on the original algebraic torus.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
def complexNormalizerQuotientTorusAction
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T) : (↥NN ⧸ (TC).subgroupOf NN) →* Aut T := by
  refine QuotientGroup.lift ((TC).subgroupOf NN) (complexNormalizerTorusAction G P hP hT) ?_
  intro n hn
  rw [MonoidHom.mem_ker]
  apply (existsUnique_torus_conjugationIso_of_mem_complexNormalizer G P hP hT
    n.val n.property.2).unique (complexNormalizerTorusAction_apply G P hP hT n)
  intro p
  obtain ⟨q, hq⟩ := (mem_subgroupSchemePoints_iff G P SC _).mp hn
  change q ≫ j = n.val at hq
  have hc : n.val * (p ≫ j) = (p ≫ j) * n.val := by
    rw [← hq]
    let i : (SC ⟶ (T).X) →* (SC ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op SC)).hom
    change i q * i p = i p * i q
    rw [← map_mul, ← map_mul, hT.points_mul_comm q p]
  change p ≫ 𝟙 (T).X ≫ j = n.val * (p ≫ j) * n.val⁻¹
  rw [Category.id_comp]
  rw [hc, mul_assoc, mul_inv_cancel, mul_one]

set_option backward.isDefEq.respectTransparency false in
/-- An algebraic torus automorphism supplied by a real normalizer element
agrees with the action of the scalar extension of that element.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem complexNormalizerTorusAction_eq_of_real_conjugationIso
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T)
    (u : ↥NN) (n : SR ⟶ G.X) (hu : u.val = b ≫ n) (s : T ≅ T)
    (hs : s.hom.hom.hom ≫ j = j ≫ conjugationByRealPoint G.X.left n) :
    complexNormalizerTorusAction G P hP hT u = s := by
  apply (existsUnique_torus_conjugationIso_of_mem_complexNormalizer G P hP hT
    u.val u.property.2).unique (complexNormalizerTorusAction_apply G P hP hT u)
  intro p
  rw [hs, ← Category.assoc, hu]
  exact comp_conjugationByRealPoint G.X.left n (p ≫ j)

end NormalizerAction

section RootAction

open scoped Manifold

local instance normalizerRootSmooth (X : Grp (Over (Spec R))) [h : Smooth X.X.hom] :
    Smooth (X.X.left ↘ Spec R) := h

local instance normalizerRootTopology (X : Grp (Over (Spec R))) :
    TopologicalSpace (points ℝ X.X.left ℝ) := realPointsTopology X.X.left

local instance normalizerRootCharts (X : Grp (Over (Spec R)))
    [IsAffine X.X.left] [Smooth X.X.hom] :
    ChartedSpace (Fin (realPointsDimension X.X.left) → ℝ) (points ℝ X.X.left ℝ) :=
  realPointsChartedSpace X.X.left

local instance normalizerRootAlgebraicGroup (X : Grp (Over (Spec R)))
    [IsAffine X.X.left] [Smooth X.X.hom] : IsAlgebraicGroup X.X.left (Spec R) := inferInstance

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each element of the full complex normalizer permutes the algebraic
adjoint roots of the original split real group.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem complexNormalizerTorusAction_bijOn_algebraicAdjointRoots
    [IsAffine G.X.left] [Smooth G.X.hom]
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T) (n : ↥NN) :
    let : (j).left.IsOver (Spec R) := ⟨Over.w j⟩
    let V := GroupLieAlgebra 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) (points ℝ G.X.left ℝ)
    let Ξ := CharacterGroup R T
    let Φ := {χ : Ξ | χ ≠ (0 : T ⟶ 𝔾ₘ R) ∧
      ∃ X : V, X ≠ 0 ∧ IsAlgebraicAdjointWeight G.X.left (T).X.left (j).left χ X}
    Set.BijOn (fun χ : Ξ ↦ ((complexNormalizerTorusAction G P hP hT n).inv ≫ χ : Ξ)) Φ Φ := by
  let : IsClosedImmersion (j).left := hP
  let : IsAffine (T).X.left := isAffine_of_isAffineHom (j).left
  let f := (j).left
  let : f.IsOver (Spec R) := ⟨Over.w j⟩
  let : IsMonHom (f.asOver (Spec R)) := inferInstanceAs (IsMonHom j)
  exact bijOn_algebraicAdjointRoots_of_complex_conj G.X.left (T).X.left f hT
    n.val (complexNormalizerTorusAction G P hP hT n)
    (complexNormalizerTorusAction_apply G P hP hT n)

end RootAction

end Langlands.RealCoveringGroups
