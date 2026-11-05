import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationKernelGeometry

/-!
# Exponential centralizers and root curves in the cocharacter filtration

The home entry is `unitary_shimura.cocharacter_conjugation`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf Langlands.Tori
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR


attribute [local instance] filtrationSchemeGammaAlgebra filtrationSchemeOver filtrationSchemeGrpObj

variable {G : Grp (Over S)} {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
  (m : Fin n → ℤ)

section Exponential

open LieAlgebra LieModule
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] LieRing.ofAssociativeRing

local notation "pt" => specOver ℝ ℝ
local notation "Line" => specOver ℝ (Polynomial ℝ)
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

local instance filtrationSplitTopology (Q : Grp (Over S)) :
    TopologicalSpace (pt ⟶ Q.X) := realPointsTopology Q.X.left
local instance filtrationSplitSmooth (Q : Grp (Over S)) [Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ S) := inferInstanceAs (Smooth Q.X.hom)
local instance filtrationSplitCharts (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    ChartedSpace (Model Q) (pt ⟶ Q.X) := realPointsChartedSpace Q.X.left
local instance filtrationSplitLieGroup (Q : Grp (Over S))
    [IsAffine Q.X.left] [Smooth Q.X.hom] :
    LieGroup (Chart Q) ∞ (pt ⟶ Q.X) := realPoints_lieGroup Q.X.left
local instance filtrationSplitT2 (Q : Grp (Over S)) [IsAffine Q.X.left] :
    T2Space (pt ⟶ Q.X) := realPoints_t2Space Q.X.left
local instance filtrationSplitMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance filtrationSplitFiniteDimensional (Q : Grp (Over S))
    [IsAffine Q.X.left] [Smooth Q.X.hom] : FiniteDimensional ℝ (Tangent Q) :=
  inferInstanceAs (FiniteDimensional ℝ (Model Q))

private theorem diagonal_weight_of_nonzero_entry {w : Fin n → ℝ}
    {Y : Matrix (Fin n) (Fin n) ℝ} {eigenvalue : ℝ}
    (h : Matrix.diagonal w * Y - Y * Matrix.diagonal w = eigenvalue • Y)
    {i k : Fin n} (hne : Y i k ≠ 0) : w i - w k = eigenvalue := by
  have he := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i k) h
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul] at he
  have hz : (w i - w k - eigenvalue) * Y i k = 0 := by
    rw [sub_mul, sub_mul, mul_comm (w k), he, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hne)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem mem_filtration_affineLine_exp_iff [IsAffine G.X.left] [Smooth G.X.hom]
    [IsClosedImmersion f.hom.hom.left]
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hpoints : subgroupSchemePoints G P pt = cocharacterFiltrationAlgebraPoints f m ℝ)
    (U : Subobject (P : Grp (Over S))) (hU : IsClosedSubgroupScheme (P : Grp (Over S)) U)
    (hkernel : ∀ x : pt ⟶ (P : Grp (Over S)).X,
      x ∈ subgroupSchemePoints (P : Grp (Over S)) U pt ↔
        ∀ i k, m i ≤ m k →
          (generalLinearPointHom G.X.left n ℝ f (x ≫ P.arrow.hom.hom)) i k =
            (1 : Matrix (Fin n) (Fin n) ℝ) i k)
    (H X : Tangent G) (eigenvalue : ℝ) (he : ⁅H, X⁆ = eigenvalue • X) (hX : X ≠ 0)
    (w : Fin n → ℝ) (hm : ∀ i k, m i < m k ↔ w i < w k)
    (hmat : ∀ t : ℝ, (generalLinearRealPointHom G.X.left n f
      (show pt ⟶ G.X from lieGroupExp (I := Chart G) (t • H)) : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal (fun i ↦ Real.exp (t * w i)))
    (u : Line ⟶ G.X)
    (hu : ∀ t : ℝ, specOverHom ℝ (Polynomial.aeval t) ≫ u =
      lieGroupExp (I := Chart G) (t • X)) :
    (u ∈ subgroupSchemePoints G P Line ↔ 0 ≤ eigenvalue) ∧
      ((∃ v : Line ⟶ (U : Grp (Over S)).X, v ≫ (U.arrow ≫ P.arrow).hom.hom = u) ↔
        0 < eigenvalue) := by
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let ρ : (pt ⟶ G.X) →* Mˣ := generalLinearRealPointHom G.X.left n f
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ
      (continuous_generalLinearRealPointHom G.X.left n f)
  let D := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
  have hexp (Y : Tangent G) (t : ℝ) :
      (ρ (lieGroupExp (I := Chart G) (t • Y)) : M) = NormedSpace.exp (t • D Y) := by
    rw [lieGroupExp_naturality ρ hρ, units_val_lieGroupExp, map_smul, map_smul]
    rfl
  have hdiag : D H = Matrix.diagonal (fun i ↦ D H i i) := by
    apply matrix_eq_diagonal_of_exp_smul
    intro t
    exact ⟨_, (hexp H t).symm.trans (hmat t)⟩
  have hw (i : Fin n) : D H i i = w i := by
    apply Real.exp_injective
    have hd := (hexp H 1).symm.trans (hmat 1)
    rw [one_smul, hdiag, Matrix.exp_diagonal, Pi.exp_def] at hd
    have hi := congrArg (fun A : M ↦ A i i) hd
    simpa only [Matrix.diagonal_apply_eq, one_mul, Real.exp_eq_exp_ℝ] using hi
  have hDH : D H = Matrix.diagonal w := hdiag.trans (congrArg Matrix.diagonal (funext hw))
  have hbr : Matrix.diagonal w * D X - D X * Matrix.diagonal w = eigenvalue • D X := by
    have h : D (⁅H, X⁆ : Tangent G) = D H * D X - D X * D H := D.map_lie H X
    rw [he, map_smul, hDH] at h
    exact h.symm
  have hweight (i k : Fin n) (hne : D X i k ≠ 0) : w i - w k = eigenvalue :=
    diagonal_weight_of_nonzero_entry hbr hne
  have hline : u ∈ subgroupSchemePoints G P Line ↔
      ∀ t : ℝ, (NormedSpace.exp (t • D X)).BlockTriangular (fun i ↦ -m i) := by
    constructor
    · intro h t
      obtain ⟨v, hv⟩ := (mem_subgroupSchemePoints_iff G P Line u).mp h
      have ht : specOverHom ℝ (Polynomial.aeval t) ≫ u ∈ subgroupSchemePoints G P pt :=
        (mem_subgroupSchemePoints_iff G P pt _).mpr
          ⟨specOverHom ℝ (Polynomial.aeval t) ≫ v, by rw [Category.assoc, hv]⟩
      rw [hpoints] at ht
      change (ρ (specOverHom ℝ (Polynomial.aeval t) ≫ u) : M).BlockTriangular _ at ht
      rwa [hu, hexp] at ht
    · intro h
      let : IsClosedImmersion P.arrow.hom.hom.left := hP
      apply (mem_subgroupSchemePoints_iff G P Line u).mpr
      apply exists_factor_of_comp_polynomial_infinite_realPoints P.arrow.hom.hom u
        Set.univ Set.infinite_univ
      intro t _
      apply (mem_subgroupSchemePoints_iff G P pt _).mp
      rw [hpoints]
      change (ρ (specOverHom ℝ (Polynomial.aeval t) ≫ u) : M).BlockTriangular _
      rw [hu, hexp]
      exact h t
  have hderiv_zero (i k : Fin n) (a : ℝ)
      (h : ∀ t : ℝ, NormedSpace.exp (t • D X) i k = a) : D X i k = 0 := by
    let L : M →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i k).toContinuousLinearMap
    have hderiv := hasDerivAt_exp_smul_const (D X) (0 : ℝ)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at hderiv
    have hd := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hderiv
    have hz : (fun t : ℝ ↦ L (NormedSpace.exp (t • D X))) = fun _ ↦ a := funext h
    have hv : deriv (fun t : ℝ ↦ L (NormedSpace.exp (t • D X))) 0 = D X i k := hd.deriv
    rw [hz, deriv_const] at hv
    exact hv.symm
  have hρi : Function.Injective ρ := injective_generalLinearRealPointHom G.X.left n f
  let : Finite ρ.ker := by
    rw [ρ.ker_eq_bot_iff.mpr hρi]
    infer_instance
  have hDi : Function.Injective D := (LieGroups.unitsLieAlgebraEquiv (A := M)).injective.comp
    (injective_mfderiv_of_finite_ker ρ hρ)
  have hDX₀ : D X ≠ 0 := fun h ↦ hX (hDi (h.trans (map_zero D).symm))
  have hentry : ∃ i k, D X i k ≠ 0 := by
    by_contra! hn
    apply hDX₀
    apply Matrix.ext
    intro i k
    change D X i k = 0
    exact hn i k
  obtain ⟨i, k, hik⟩ := hentry
  have hvalue := hweight i k hik
  refine ⟨?_, ?_⟩
  · rw [hline]
    constructor
    · intro h
      by_contra hn
      have hwlt : w i < w k := by linarith
      have hmlt := (hm i k).mpr hwlt
      exact hik (hderiv_zero i k 0 (fun t ↦ h t (neg_lt_neg hmlt)))
    · intro h t
      apply Matrix.BlockTriangular.exp
      intro a b hab
      rw [Matrix.smul_apply]
      suffices D X a b = 0 by rw [this, smul_zero]
      by_contra hne
      have hi := hweight a b hne
      have hwlt := (hm a b).mp (neg_lt_neg_iff.mp hab)
      linarith
  · let j := (U.arrow ≫ P.arrow).hom.hom
    let : IsClosedImmersion U.arrow.hom.hom.left := hU
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    have hj : IsClosedImmersion j.left := by
      dsimp only [j]
      rw [Grp.comp_hom_hom, Over.comp_left]
      exact IsClosedImmersion.comp _ _
    let : IsClosedImmersion j.left := hj
    constructor
    · rintro ⟨v, hv⟩
      by_contra hn
      have hwle : w i ≤ w k := by linarith
      have hmle : m i ≤ m k := le_of_not_gt (fun hmgt ↦ (not_lt_of_ge hwle) ((hm k i).mp hmgt))
      apply hik (hderiv_zero i k ((1 : Matrix (Fin n) (Fin n) ℝ) i k) (fun t ↦ ?_))
      let z := specOverHom ℝ (Polynomial.aeval t)
      have hx := (hkernel (z ≫ v ≫ U.arrow.hom.hom)).mp
        ((mem_subgroupSchemePoints_iff _ U pt _).mpr ⟨z ≫ v, Category.assoc _ _ _⟩) i k hmle
      have hzu : (z ≫ v ≫ U.arrow.hom.hom) ≫ P.arrow.hom.hom = z ≫ u := by
        simp only [Category.assoc, Grp.comp_hom_hom] at hv ⊢
        rw [hv]
      change (ρ ((z ≫ v ≫ U.arrow.hom.hom) ≫ P.arrow.hom.hom)) i k = _ at hx
      rw [hzu, hu, hexp] at hx
      exact hx
    · intro h
      apply exists_factor_of_comp_polynomial_infinite_realPoints j u Set.univ Set.infinite_univ
      intro t _
      let z := specOverHom ℝ (Polynomial.aeval t)
      have hstrict (a b : Fin n) (hab : m a ≤ m b) : D X a b = 0 := by
        by_contra hne
        have heq := hweight a b hne
        have hwgt : w b < w a := by linarith
        exact (not_lt_of_ge hab) ((hm b a).mpr hwgt)
      have hnil : IsNilpotent (D X) := isNilpotent_of_commutator_eq_smul h.ne' hbr
      let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
      let : ChartedSpace (Model G) (points ℝ G.X.left ℝ) := realPointsChartedSpace G.X.left
      let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
      have hfin := algebraic_curve_eq_finite_exp_of_lie_eq_smul G.X.left (I := Chart G) n f H X
        eigenvalue h.ne' he u hu ℝ t
      change (ρ (z ≫ u) : M) = IsNilpotent.exp (t • (D X).map (algebraMap ℝ ℝ)) at hfin
      rw [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] at hfin
      have heq (a b : Fin n) (hab : m a ≤ m b) :
          (ρ (z ≫ u)) a b = (1 : Matrix (Fin n) (Fin n) ℝ) a b := by
        change (ρ (z ≫ u) : Matrix (Fin n) (Fin n) ℝ) a b = _
        rw [hfin]
        exact nilpotent_exp_apply_eq_one_apply_of_weight_le m (hnil.smul t)
          (fun a b h ↦ by rw [Matrix.smul_apply, hstrict a b h, smul_zero]) hab
      have hz : z ≫ u ∈ subgroupSchemePoints G P pt := by
        rw [hpoints]
        change (ρ (z ≫ u) : Matrix (Fin n) (Fin n) ℝ).BlockTriangular (fun i ↦ -m i)
        intro a b hab
        have hlt := neg_lt_neg_iff.mp hab
        exact (heq a b hlt.le).trans (Matrix.one_apply_ne (fun h ↦ hlt.ne (congrArg m h)))
      obtain ⟨p, hp⟩ := (mem_subgroupSchemePoints_iff G P pt _).mp hz
      have hpU : p ∈ subgroupSchemePoints (P : Grp (Over S)) U pt := by
        apply (hkernel p).mpr
        intro a b hab
        rw [hp]
        exact heq a b hab
      obtain ⟨q, hq⟩ := (mem_subgroupSchemePoints_iff _ U pt p).mp hpU
      refine ⟨q, ?_⟩
      change q ≫ (U.arrow ≫ P.arrow).hom.hom = _
      rw [Grp.comp_hom_hom, ← Category.assoc, hq, hp]

set_option backward.isDefEq.respectTransparency false in
/-- The centralizer of the exponential of a split-torus tangent vector is
the fixed subgroup of specialization on the corresponding closed
weight-filtration subgroup scheme.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_cocharacterFiltration_exponentialCentralizerSplitting
    {A : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine A.X.left] [Smooth A.X.hom]
    (j : A ⟶ G) [IsClosedImmersion j.hom.hom.left] (hA : IsSplitTorus ℝ A) (H : Tangent G)
    (hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range) :
    ∃ (d : ℕ) (ρ : G ⟶ GeneralLinear.groupScheme ℝ d) (weights : Fin d → ℤ)
      (c : 𝔾ₘ RR ⟶ A) (P : Subobject G),
      IsClosedImmersion ρ.hom.hom.left ∧
      (∀ u : ℝˣ, (generalLinearRealPointHom G.X.left d ρ (cocharacterRealMap (c ≫ j) u) :
        Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ weights i : ℝˣ) : ℝ))) ∧
      IsClosedSubgroupScheme G P ∧
      (∀ (B : Type) [CommRing B] [Algebra ℝ B],
        subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints ρ weights B) ∧
      ∃ r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)),
        (∀ (B : Type) [CommRing B] [Algebra ℝ B]
          (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin d),
          (generalLinearPointHom G.X.left d B ρ (x ≫ (r ≫ P.arrow).hom.hom)) i k =
            if weights i = weights k then
              (generalLinearPointHom G.X.left d B ρ (x ≫ P.arrow.hom.hom)) i k else 0) ∧
        let L := algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H)
        ∃ (s : (L : Grp (Over S)) ⟶ (P : Grp (Over S)))
          (p : (P : Grp (Over S)) ⟶ (L : Grp (Over S))),
          s ≫ P.arrow = L.arrow ∧ p ≫ s = r ∧ s ≫ p = 𝟙 (L : Grp (Over S)) ∧
          ∀ (K : Grp (Over S)) (x : K ⟶ (P : Grp (Over S))),
            x ≫ r = x ↔ ∃! y : K ⟶ (L : Grp (Over S)), y ≫ s = x := by
  obtain ⟨d, ρ, weights, c, hρ, hc, hcentral⟩ :=
    exists_diagonal_cocharacter_algebraicCentralizer_exp j hA H hH
  let : IsClosedImmersion ρ.hom.hom.left := hρ
  obtain ⟨P, hP, hpoints⟩ := exists_closedSubgroup_cocharacterFiltration ρ weights
  obtain ⟨r, _, hr⟩ := exists_cocharacterFiltrationSchemeRetraction ρ weights P hP hpoints (c ≫ j) hc
  let u : ℝˣ := Units.mk0 2 (by norm_num)
  have hu : 1 < (u : ℝ) := by norm_num [u]
  have h := exists_cocharacterFiltrationCentralizerSplitting ρ weights P hP hpoints
    (c ≫ j) u hu (hc u) r hr
  dsimp only at h
  rw [hcentral u hu] at h
  exact ⟨d, ρ, weights, c, P, hρ, hc, hP, hpoints, r, hr, h⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Multiplication from the specialization kernel and the centralizer
of the split-torus exponential is an isomorphism of underlying schemes.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_cocharacterFiltration_exponentialCentralizerProduct
    {A : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine A.X.left] [Smooth A.X.hom]
    (j : A ⟶ G) [IsClosedImmersion j.hom.hom.left] (hA : IsSplitTorus ℝ A) (H : Tangent G)
    (hH : H ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range) :
    ∃ (d : ℕ) (ρ : G ⟶ GeneralLinear.groupScheme ℝ d) (weights : Fin d → ℤ)
      (c : 𝔾ₘ RR ⟶ A) (P : Subobject G),
      IsClosedImmersion ρ.hom.hom.left ∧
      (∀ u : ℝˣ, (generalLinearRealPointHom G.X.left d ρ (cocharacterRealMap (c ≫ j) u) :
        Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ weights i : ℝˣ) : ℝ))) ∧
      IsClosedSubgroupScheme G P ∧
      (∀ (B : Type) [CommRing B] [Algebra ℝ B],
        subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints ρ weights B) ∧
      let K := (P : Grp (Over S))
      let L := algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H)
      ∃ r : K ⟶ K,
        (∀ (B : Type) [CommRing B] [Algebra ℝ B]
          (x : specOver ℝ B ⟶ K.X) (i k : Fin d),
          (generalLinearPointHom G.X.left d B ρ (x ≫ (r ≫ P.arrow).hom.hom)) i k =
            if weights i = weights k then
              (generalLinearPointHom G.X.left d B ρ (x ≫ P.arrow.hom.hom)) i k else 0) ∧
        let U := equalizerSubobject r (0 : K ⟶ K)
        IsClosedSubgroupScheme K U ∧ IsNormalSubgroupScheme K U ∧
        ∃ (s : (L : Grp (Over S)) ⟶ K) (p : K ⟶ (L : Grp (Over S))),
          s ≫ P.arrow = L.arrow ∧ p ≫ s = r ∧ s ≫ p = 𝟙 (L : Grp (Over S)) ∧
          ∃ e : ((U : Grp (Over S)).X ⨯ (L : Grp (Over S)).X) ≅ K.X,
            e.hom = (Limits.prod.fst (Y := (L : Grp (Over S)).X) ≫ U.arrow.hom.hom) *
              (Limits.prod.snd (X := (U : Grp (Over S)).X) ≫ s.hom.hom) ∧
            e.inv ≫ Limits.prod.snd (X := (U : Grp (Over S)).X) = p.hom.hom := by
  obtain ⟨d, ρ, weights, c, P, hρ, hc, hP, hpoints, r, hr, s, p, hs, hps, hsp, _⟩ :=
    exists_cocharacterFiltration_exponentialCentralizerSplitting j hA H hH
  let : IsClosedImmersion ρ.hom.hom.left := hρ
  obtain ⟨hU, hnormal, _⟩ :=
    cocharacterFiltrationScheme_specializationKernel ρ weights P hP hpoints r hr
  exact ⟨d, ρ, weights, c, P, hρ, hc, hP, hpoints, r, hr, hU, hnormal, s, p, hs, hps, hsp,
    exists_specializationKernel_productIso r s p hps hsp⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Root curves factor through the cocharacter filtration subgroup and the
specialization kernel precisely for nonnegative and strictly positive
imaginary coroot values, respectively.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_cocharacterFiltration_specializationKernel_rootCurve_iff
    {A : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine A.X.left] [Smooth A.X.hom]
    (j : A ⟶ G) [IsClosedImmersion j.hom.hom.left] (hA : IsSplitTorus ℝ A)
    [IsKilling ℝ (Tangent G)] (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (ha : (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range =
        a.toSubmodule)
    (ν : a →ₗ[ℝ] ℂ) :
    ∃ (d : ℕ) (ρ : G ⟶ GeneralLinear.groupScheme ℝ d) (weights : Fin d → ℤ)
      (c : 𝔾ₘ RR ⟶ A) (P : Subobject G),
      IsClosedImmersion ρ.hom.hom.left ∧
      (∀ u : ℝˣ, (generalLinearRealPointHom G.X.left d ρ (cocharacterRealMap (c ≫ j) u) :
        Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ weights i : ℝˣ) : ℝ))) ∧
      IsClosedSubgroupScheme G P ∧
      (∀ (B : Type) [CommRing B] [Algebra ℝ B],
        subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints ρ weights B) ∧
      algebraicRealPointCentralizer G
        (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G)) ≤ P ∧
      j.hom.hom ∈ subgroupSchemePoints G P A.X ∧
      ∃ r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)),
        r ≫ r = r ∧
        (∀ (B : Type) [CommRing B] [Algebra ℝ B]
          (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin d),
          (generalLinearPointHom G.X.left d B ρ (x ≫ (r ≫ P.arrow).hom.hom)) i k =
            if weights i = weights k then
              (generalLinearPointHom G.X.left d B ρ (x ≫ P.arrow.hom.hom)) i k else 0) ∧
        let U := equalizerSubobject r (0 : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
        IsClosedSubgroupScheme (P : Grp (Over S)) U ∧
        IsNormalSubgroupScheme (P : Grp (Over S)) U ∧
        ∀ (α : a.root) (X : Tangent G), X ∈ rootSpace a α.1 → X ≠ 0 →
          ∀ u : Line ⟶ G.X,
            (∀ t : ℝ, specOverHom ℝ (Polynomial.aeval t) ≫ u =
              lieGroupExp (I := Chart G) (t • X)) →
            (u ∈ subgroupSchemePoints G P Line ↔ 0 ≤ (ν (IsKilling.coroot α.1)).im) ∧
            ((∃ v : Line ⟶ (U : Grp (Over S)).X, v ≫ (U.arrow ≫ P.arrow).hom.hom = u) ↔
              0 < (ν (IsKilling.coroot α.1)).im) := by
  let H := imaginaryParameterElement a ν
  have hH : (H : Tangent G) ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range := by
    rw [ha]
    exact H.property
  obtain ⟨d, ρ, w, weights, c, hρ, hm, hmat, hc, hcentral⟩ :=
    exists_ordered_diagonal_cocharacter_algebraicCentralizer_exp j hA (H : Tangent G) hH
  let : IsClosedImmersion ρ.hom.hom.left := hρ
  obtain ⟨P, hP, hpoints⟩ := exists_closedSubgroup_cocharacterFiltration ρ weights
  obtain ⟨r, hir, hr⟩ := exists_cocharacterFiltrationSchemeRetraction ρ weights P hP hpoints (c ≫ j) hc
  let z : ℝˣ := Units.mk0 2 (by norm_num)
  have hz : 1 < (z : ℝ) := by norm_num [z]
  have h := exists_cocharacterFiltrationCentralizerSplitting ρ weights P hP hpoints
    (c ≫ j) z hz (hc z) r hr
  dsimp only at h
  rw [hcentral z hz] at h
  obtain ⟨s, _, hs, _⟩ := h
  have hL : algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) (H : Tangent G)) ≤ P :=
    Subobject.le_of_comm s hs
  obtain ⟨hU, hUnormal, hkernel⟩ :=
    cocharacterFiltrationScheme_specializationKernel ρ weights P hP hpoints r hr
  refine ⟨d, ρ, weights, c, P, hρ, hc, hP, hpoints, hL, ?_, r, hir, hr, hU, hUnormal, ?_⟩
  · exact subgroupSchemePoints_mono G hL A.X (mem_algebraicCentralizer_exp_splitTorus j hA _ hH)
  · intro α X hX hX₀ u hu
    have he : ⁅(H : Tangent G), X⁆ = α.1 H • X :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hX H
    have hn := root_imaginaryParameterElement_nonneg_iff a ν α.1 (a.isNonZero_coe_root α)
    have hzero := root_imaginaryParameterElement_eq_zero_iff a ν α.1 (a.isNonZero_coe_root α)
    have hpos : 0 < α.1 H ↔ 0 < (ν (IsKilling.coroot α.1)).im := by
      constructor
      · intro h
        exact lt_of_le_of_ne (hn.mp h.le) (fun hz ↦ h.ne' (hzero.mpr hz.symm))
      · intro h
        exact lt_of_le_of_ne (hn.mpr h.le) (fun hz ↦ h.ne' (hzero.mp hz.symm))
    have hcurve := mem_filtration_affineLine_exp_iff ρ weights P hP (hpoints ℝ) _
      hU (hkernel ℝ) _ X _ he hX₀ w hm hmat u hu
    exact ⟨hcurve.1.trans hn, hcurve.2.trans hpos⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- A single cocharacter filtration subgroup contains the original split
torus and admits precisely the root curves on whose coroots the imaginary
part of the parameter is nonnegative.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_cocharacterFiltration_rootCurve_iff
    {A : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine A.X.left] [Smooth A.X.hom]
    (j : A ⟶ G) [IsClosedImmersion j.hom.hom.left] (hA : IsSplitTorus ℝ A)
    [IsKilling ℝ (Tangent G)] (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (ha : (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range =
        a.toSubmodule)
    (ν : a →ₗ[ℝ] ℂ) :
    ∃ (d : ℕ) (ρ : G ⟶ GeneralLinear.groupScheme ℝ d) (weights : Fin d → ℤ)
      (c : 𝔾ₘ RR ⟶ A) (P : Subobject G),
      IsClosedImmersion ρ.hom.hom.left ∧
      (∀ u : ℝˣ, (generalLinearRealPointHom G.X.left d ρ (cocharacterRealMap (c ≫ j) u) :
        Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ weights i : ℝˣ) : ℝ))) ∧
      IsClosedSubgroupScheme G P ∧
      (∀ (B : Type) [CommRing B] [Algebra ℝ B],
        subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints ρ weights B) ∧
      algebraicRealPointCentralizer G
        (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G)) ≤ P ∧
      j.hom.hom ∈ subgroupSchemePoints G P A.X ∧
      ∀ (α : a.root) (X : Tangent G), X ∈ rootSpace a α.1 → X ≠ 0 →
        ∀ u : Line ⟶ G.X,
          (∀ t : ℝ, specOverHom ℝ (Polynomial.aeval t) ≫ u =
            lieGroupExp (I := Chart G) (t • X)) →
          (u ∈ subgroupSchemePoints G P Line ↔ 0 ≤ (ν (IsKilling.coroot α.1)).im) := by
  obtain ⟨d, ρ, weights, c, P, hρ, hc, hP, hpoints, hL, hA', r, _, _, _, _, h⟩ :=
    exists_cocharacterFiltration_specializationKernel_rootCurve_iff j hA a ha ν
  exact ⟨d, ρ, weights, c, P, hρ, hc, hP, hpoints, hL, hA',
    fun α X hX hX₀ u hu ↦ (h α X hX hX₀ u hu).1⟩

end Exponential

end Langlands.RealCoveringGroups
