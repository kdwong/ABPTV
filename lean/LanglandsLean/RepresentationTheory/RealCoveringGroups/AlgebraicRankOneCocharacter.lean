import LanglandsLean.AlgebraicGroups.Tori.GeneralLinearWeightCocharacter
import LanglandsLean.AlgebraicGroups.Tori.RealUnitExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicTorusRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineCorootComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneTorusReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2RepresentationPeriod
import Mathlib.Analysis.Matrix.Normed

/-!
# Algebraicity of the diagonal direction of a rank-one representation

The diagonal generator acts with integral eigenvalues in a finite-dimensional
real representation. Its positive exponential therefore agrees with the
positive real points of an algebraic cocharacter of the general linear group.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory LieAlgebra LieModule Matrix
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped Matrix.Norms.Operator Manifold ContDiff CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

private theorem exists_integral_diagonal_basis (n : ℕ)
    (ρ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ) :
    ∃ (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (m : Fin n → ℤ),
      ∀ i, ρ sl2H *ᵥ b i = (m i : ℝ) • b i := by
  classical
  let V := Fin n → ℝ
  let ρ' := (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℝ ≃ₐ[ℝ] Module.End ℝ V).toLieEquiv.toLieHom.comp ρ
  by_cases h0 : ρ' sl2H = 0
  · refine ⟨Pi.basisFun ℝ (Fin n), fun _ ↦ 0, fun i ↦ ?_⟩
    change ρ' sl2H (Pi.basisFun ℝ (Fin n) i) = _
    rw [h0]
    simp
  · have ht : IsSl2Triple (ρ' sl2H) (ρ' sl2E) (ρ' sl2F) := by
      refine ⟨h0, ?_, ?_, ?_⟩
      · rw [← ρ'.map_lie, sl2_isSl2Triple.lie_e_f]
      · rw [← ρ'.map_lie, sl2_isSl2Triple.lie_h_e_nsmul, map_nsmul]
      · rw [← ρ'.map_lie, sl2_isSl2Triple.lie_h_f_nsmul, map_neg, map_nsmul]
    have hD : DirectSum.IsInternal (fun z : ℤ ↦ Module.End.eigenspace (ρ' sl2H) (z : ℝ)) := by
      simpa only [LieModule.toEnd_module_end, LieHom.id_apply] using
        TauCeti.isInternal_eigenspace_toEnd_intCast (K := ℝ) (L := Module.End ℝ V) (M := V) ht
    let b₀ := hD.collectedBasis (fun z : ℤ ↦ Module.Free.chooseBasis ℝ (Module.End.eigenspace (ρ' sl2H) (z : ℝ)))
    let j := b₀.indexEquiv (Pi.basisFun ℝ (Fin n))
    refine ⟨b₀.reindex j, fun i ↦ (j.symm i).1, fun i ↦ ?_⟩
    change ρ' sl2H (b₀.reindex j i) = _
    rw [Module.Basis.reindex_apply]
    exact Module.End.mem_eigenspace_iff.mp (hD.collectedBasis_mem _ (j.symm i))

private theorem matrix_exp_mulVec_of_eigenvector {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (z : ℝ)
    (h : D *ᵥ v = z • v) : NormedSpace.exp D *ᵥ v = Real.exp z • v := by
  have hp (k : ℕ) : D ^ k *ᵥ v = z ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ]
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun B ↦ B *ᵥ v
      map_add' := fun A B ↦ add_mulVec A B v
      map_smul' := fun a B ↦ smul_mulVec a B v }
  have hD := L.toContinuousLinearMap.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) D)
  have hz := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) z).smul_const v
  change HasSum (fun k : ℕ ↦ (((k.factorial : ℝ)⁻¹) • D ^ k) *ᵥ v) (NormedSpace.exp D *ᵥ v) at hD
  simp only [smul_mulVec, hp, smul_smul] at hD
  simpa only [← Real.exp_eq_exp_ℝ] using hD.unique hz

/-- The positive exponential of the diagonal generator in a real matrix
representation is the positive restriction of an algebraic cocharacter. -/
theorem exists_generalLinear_cocharacter_of_rankOne (n : ℕ)
    (ρ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ) :
    ∃ c : CocharacterGroup (CommRingCat.of ℝ) (TauCeti.GeneralLinear.groupScheme ℝ n),
      ∀ t : ℝ,
        (TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ
          (cocharacterRealMap c (Units.mk0 (Real.exp t) (Real.exp_ne_zero t))) :
            Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp (t • ρ sl2H) := by
  obtain ⟨b, m, hm⟩ := exists_integral_diagonal_basis n ρ
  obtain ⟨c, hc, _⟩ := exists_generalLinear_weight_cocharacter n b m
  refine ⟨c, fun t ↦ ?_⟩
  apply Matrix.toLinAlgEquiv'.injective
  apply b.ext
  intro i
  simp only [Matrix.toLinAlgEquiv'_apply, hc, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  have he : (t • ρ sl2H) *ᵥ b i = (t * m i) • b i := by
    rw [smul_mulVec, hm, smul_smul]
  rw [matrix_exp_mulVec_of_eigenvector _ _ _ he]
  have hs : Real.exp (t * m i) = Real.exp t ^ m i := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_zpow]
    rw [mul_comm]
    exact Complex.exp_int_mul _ _
  rw [hs]

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

section MatrixSubgroup

variable (A : Scheme) [A.Over (Spec R)] [GrpObj (A.asOver (Spec R))] [IsAffine A]

local notation "T" => Grp.mk (A.asOver (Spec R))
local instance : TopologicalSpace (points ℝ A ℝ) := realPointsTopology A
local instance : T2Space (points ℝ A ℝ) := realPoints_t2Space A

variable {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [FiniteDimensional ℝ EA] [TopologicalSpace HA] {I : ModelWithCorners ℝ EA HA}
  [I.Boundaryless] [ChartedSpace HA (points ℝ A ℝ)] [LieGroup I ∞ (points ℝ A ℝ)]

local instance : LieGroup I (minSmoothness ℝ 3) (points ℝ A ℝ) :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
/-- If a tangent vector of a closed algebraic matrix subgroup is the diagonal
generator of a rank-one Lie homomorphism, it is the differential of an algebraic
cocharacter of that subgroup. -/
theorem exists_cocharacter_of_rankOne_diagonal
    (n : ℕ) (i : T ⟶ TauCeti.GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion i.hom.hom.left]
    (ρ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ)
    (H : GroupLieAlgebra I (points ℝ A ℝ))
    (hH : LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
        (generalLinearRealPointHom A n i) H) = ρ sl2H) :
    ∃ c : CocharacterGroup R T,
      @Eq EA
        (mfderiv 𝓘(ℝ, ℝ) I (cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ)) H := by
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let r : points ℝ A ℝ →* Mˣ := generalLinearRealPointHom A n i
  have hr : ContMDiff I 𝓘(ℝ, M) ∞ r := TauCeti.Lie.contMDiff_of_continuous_monoidHom r
    (continuous_generalLinearRealPointHom A n i)
  let expUnit (t : ℝ) := Units.mk0 (Real.exp t) (Real.exp_ne_zero t)
  obtain ⟨c, hc⟩ := exists_generalLinear_cocharacter_of_rankOne n ρ
  have hmat (t : ℝ) : (r (lieGroupExp (I := I) (t • H)) : M) =
      NormedSpace.exp (t • ρ sl2H) := by
    rw [lieGroupExp_naturality r hr, units_val_lieGroupExp, map_smul, map_smul]
    exact congrArg (fun z : M ↦ NormedSpace.exp (t • z)) hH
  have hsquares (p : S ⟶ (𝔾ₘ R).X) :
      ∃ q : S ⟶ A.asOver (Spec R), q ≫ i.hom.hom = (p ^ 2 : S ⟶ (𝔾ₘ R).X) ≫ c.hom.hom := by
    let u := characterRealUnit (A := 𝔾ₘ R) (𝟙 (𝔾ₘ R)) p
    have hu : gmRealPoint u = p := by
      simpa only [Grp.id_hom_hom, Category.comp_id] using
        (gmRealPoint_characterRealUnit (𝟙 (𝔾ₘ R)) p)
    let t := Real.log ((u ^ 2 : ℝˣ) : ℝ)
    have he : expUnit t = u ^ 2 := by
      apply Units.ext
      change Real.exp t = ((u ^ 2 : ℝˣ) : ℝ)
      apply Real.exp_log
      rw [Units.val_pow_eq_pow_val]
      exact sq_pos_of_ne_zero u.ne_zero
    have hp : gmRealPoint (expUnit t) = p ^ 2 := by
      let : Group (S ⟶ multiplicativeGroup R) := ((yonedaGrp.obj (𝔾ₘ R)).obj (Opposite.op S)).str
      rw [he]
      change gmRealPointHom (u ^ 2) = p ^ 2
      exact (gmRealPointHom.map_pow u 2).trans (congrArg (fun x : S ⟶ (𝔾ₘ R).X ↦ x ^ 2) hu)
    refine ⟨lieGroupExp (I := I) (t • H), ?_⟩
    apply (TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ).injective
    apply Units.ext
    change (r (lieGroupExp (I := I) (t • H)) : M) =
      (TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ ((p ^ 2) ≫ c.hom.hom) : M)
    rw [← hp]
    exact (hmat t).trans (hc t).symm
  have hGm : IsSplitTorus ℝ (𝔾ₘ R) :=
    ⟨FGModuleCat.of ℤ ℤ, inferInstance, ⟨Iso.refl _⟩⟩
  obtain ⟨d, hd⟩ := exists_groupHom_factor_of_comp_squareRealPoints (𝔾ₘ R) hGm i c hsquares
  have hd' : d.hom.hom ≫ i.hom.hom = c.hom.hom :=
    congrArg (fun f : 𝔾ₘ R ⟶ TauCeti.GeneralLinear.groupScheme ℝ n ↦ f.hom.hom) hd
  have hcurve (t : ℝ) : cocharacterRealMap d (expUnit t) = lieGroupExp (I := I) (t • H) := by
    apply injective_generalLinearRealPointHom A n i
    apply Units.ext
    change (TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ
      ((gmRealPoint (expUnit t) ≫ d.hom.hom) ≫ i.hom.hom) : M) = (r (lieGroupExp (I := I) (t • H)) : M)
    rw [Category.assoc, hd']
    exact (hc t).trans (hmat t).symm
  refine ⟨d, ?_⟩
  have hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ (cocharacterRealMap d) := contMDiff_cocharacterRealMap A d
  exact (mfderiv_comp_real_exp_unit_zero (cocharacterRealMap d) hs).symm.trans (by
    change @Eq EA
      (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ ↦ cocharacterRealMap d (expUnit t)) 0 (1 : ℝ)) H
    rw [funext hcurve]
    exact mfderiv_lieGroupExp_smul_zero H)

end MatrixSubgroup

section Ambient

open Opposite

variable (A : Scheme) [A.Over (Spec R)] [GrpObj (A.asOver (Spec R))] [IsAffine A]
  [Smooth (A ↘ Spec R)]

local notation "T" => Grp.mk (A.asOver (Spec R))
local notation "IA" => 𝓘(ℝ, Fin (realPointsDimension A) → ℝ)

local instance : TopologicalSpace (points ℝ A ℝ) := realPointsTopology A
local instance : ChartedSpace (Fin (realPointsDimension A) → ℝ) (points ℝ A ℝ) :=
  realPointsChartedSpace A
local instance : LieGroup IA ∞ (points ℝ A ℝ) := realPoints_lieGroup A
local instance : T2Space (points ℝ A ℝ) := realPoints_t2Space A

variable (G : Scheme) [G.Over (Spec R)] [GrpObj (G.asOver (Spec R))] [IsAffine G]
  [Smooth (G ↘ Spec R)]

local notation "IG" => 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal direction of a rank-one Lie homomorphism in an algebraic
group comes from a cocharacter of the given closed subgroup whenever the
diagonal direction lies in the tangent image of that subgroup. -/
theorem exists_cocharacter_of_ambient_rankOne
    (i : T ⟶ Grp.mk (G.asOver (Spec R))) [IsClosedImmersion i.hom.hom.left]
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG (points ℝ G ℝ))
    (H : GroupLieAlgebra IA (points ℝ A ℝ))
    (hH : let j : points ℝ A ℝ →* points ℝ G ℝ := ((yonedaGrp.map i).app (op S)).hom
          LieGroups.homLieDifferential (I := IA) (J := IG) j H = φ sl2H) :
    ∃ c : CocharacterGroup R T,
      @Eq (Fin (realPointsDimension A) → ℝ)
        (mfderiv 𝓘(ℝ, ℝ) IA (cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ)) H := by
  let : IsAlgebraicGroup G (Spec R) := inferInstance
  obtain ⟨n, f, hf⟩ := exists_closedImmersion_generalLinear (k := ℝ) G
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let k : Grp.mk (G.asOver (Spec R)) ⟶ TauCeti.GeneralLinear.groupScheme ℝ n := f
  let : IsClosedImmersion k.hom.hom.left := hf
  let : IsClosedImmersion (i ≫ k).hom.hom.left := by
    rw [Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  let j : points ℝ A ℝ →* points ℝ G ℝ := ((yonedaGrp.map i).app (op S)).hom
  let r : points ℝ G ℝ →* Mˣ := generalLinearRealPointHom G n k
  have hj : ContMDiff IA IG ∞ j := by
    let l : A ⟶ G := i.hom.hom.left
    let : l.IsOver (Spec R) := ⟨Over.w i.hom.hom⟩
    let : IsMonHom (l.asOver (Spec R)) := by
      change IsMonHom i.hom.hom
      infer_instance
    exact contMDiff_realPointsMap A l
  have hr : ContMDiff IG 𝓘(ℝ, M) ∞ r := TauCeti.Lie.contMDiff_of_continuous_monoidHom r
    (continuous_generalLinearRealPointHom G n k)
  have hcomp : generalLinearRealPointHom A n (i ≫ k) = r.comp j := by
    apply MonoidHom.ext
    intro p
    let e : (S ⟶ (TauCeti.GeneralLinear.groupScheme ℝ n).X) ≃*
        Matrix.GeneralLinearGroup (Fin n) ℝ := TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ
    change e (p ≫ (i ≫ k).hom.hom) = e ((p ≫ i.hom.hom) ≫ k.hom.hom)
    rw [Grp.comp_hom_hom, Category.assoc]
  let ρ := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp
    ((LieGroups.homLieHom r hr).comp φ)
  apply exists_cocharacter_of_rankOne_diagonal (I := IA) A n (i ≫ k) ρ H
  rw [hcomp, LieGroups.homLieDifferential_comp j r hj hr]
  exact congrArg (fun x : GroupLieAlgebra IG (points ℝ G ℝ) ↦
    LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieDifferential (I := IG) (J := 𝓘(ℝ, M)) r x)) hH

end Ambient

section Full

variable (Q : Scheme) [Q.Over (Spec R)] [IsAlgebraicGroup Q (Spec R)]

local instance : IsAffine Q := isAffine_of_isAffineHom (Q ↘ Spec R)
local instance : TopologicalSpace (points ℝ Q ℝ) := realPointsTopology Q
local instance : T2Space (points ℝ Q ℝ) := realPoints_t2Space Q
local notation "GQ" => Grp.mk (Q.asOver (Spec R))

variable {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [FiniteDimensional ℝ EQ] [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ}
  [IQ.Boundaryless] [ChartedSpace HQ (points ℝ Q ℝ)] [LieGroup IQ ∞ (points ℝ Q ℝ)]

local instance : LieGroup IQ (minSmoothness ℝ 3) (points ℝ Q ℝ) :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal generator of an arbitrary rank-one Lie homomorphism into
the real points of an affine algebraic group is the differential of a unique
algebraic cocharacter. That cocharacter agrees on every nonzero real diagonal
parameter with the smooth integration of the Lie homomorphism.

Blueprint: unitary_shimura.rank_one_cocharacter_existence
-/
theorem existsUnique_rankOne_cocharacter
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IQ (points ℝ Q ℝ)) :
    ∃! c : CocharacterGroup R GQ,
      @Eq EQ
        (mfderiv 𝓘(ℝ, ℝ) IQ (cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ)) (φ sl2H) ∧
      ∀ (Φ : RealCoveringGroup.RealSL 2 →* points ℝ Q ℝ),
        ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IQ ∞ Φ →
        (∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
          @Eq EQ
            (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IQ Φ 1 X) (φ (sl2TangentLieEquiv X))) →
        ∀ x : ℝˣ, Φ (Matrix.SpecialLinearGroup.diag2 (x : ℝ) x.ne_zero) = cocharacterRealMap c x := by
  obtain ⟨n, i, hi⟩ := exists_closedImmersion_generalLinear (k := ℝ) Q
  let : IsClosedImmersion i.hom.hom.left := hi
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let r : points ℝ Q ℝ →* Mˣ := generalLinearRealPointHom Q n i
  have hr : ContMDiff IQ 𝓘(ℝ, M) ∞ r :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom r (continuous_generalLinearRealPointHom Q n i)
  let ρ := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp
    ((LieGroups.homLieHom r hr).comp φ)
  obtain ⟨c, hc⟩ := exists_cocharacter_of_rankOne_diagonal (I := IQ) Q n i ρ (φ sl2H) rfl
  refine ⟨c, ⟨hc, ?_⟩, ?_⟩
  · intro Φ hΦ hdΦ x
    exact map_diag2_eq_cocharacter_of_differential Q c φ Φ hΦ hdΦ hc x
  · intro d hd
    let : IsAffine (GQ).X.left := inferInstanceAs (IsAffine Q)
    exact cocharacter_ext_of_mfderiv_apply_eq (G := GQ) (contMDiff_cocharacterRealMap Q d)
      (contMDiff_cocharacterRealMap Q c) (hd.1.trans hc.symm)

end Full

end Langlands.RealCoveringGroups
