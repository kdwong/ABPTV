import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationScheme
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentMatrixRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterPositiveRoots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviCartan
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# The Lie algebras of the specialization splitting

The home entry is `unitary_shimura.cocharacter_conjugation`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Dpt" => specOver ℝ (DualNumber ℝ)

local instance kernelOver (Q : Grp (Over S)) : Q.X.left.Over S := ⟨Q.X.hom⟩
local instance kernelGrpObj (Q : Grp (Over S)) : GrpObj (Q.X.left.asOver S) := Q.grp
local instance kernelTopology (Q : Grp (Over S)) :
    TopologicalSpace (pt ⟶ Q.X) := realPointsTopology Q.X.left
local instance kernelSmooth (Q : Grp (Over S)) [Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ S) := inferInstanceAs (Smooth Q.X.hom)

local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

local instance kernelCharts (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    ChartedSpace (Model Q) (pt ⟶ Q.X) := realPointsChartedSpace Q.X.left
local instance kernelLieGroup (Q : Grp (Over S))
    [IsAffine Q.X.left] [Smooth Q.X.hom] :
    LieGroup (Chart Q) ∞ (pt ⟶ Q.X) := realPoints_lieGroup Q.X.left

local instance kernelT2 (Q : Grp (Over S)) [IsAffine Q.X.left] :
    T2Space (pt ⟶ Q.X) := realPoints_t2Space Q.X.left
local instance kernelMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance kernelFiniteDimensional (Q : Grp (Over S))
    [IsAffine Q.X.left] [Smooth Q.X.hom] : FiniteDimensional ℝ (Tangent Q) :=
  inferInstanceAs (FiniteDimensional ℝ (Model Q))

private abbrev rmap {H G : Grp (Over S)} (f : H ⟶ G) :
    (pt ⟶ H.X) →* (pt ⟶ G.X) := ((yonedaGrp.map f).app (op pt)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem kernel_realTangent_natural {K G : Grp (Over S)}
    [IsAffine K.X.left] [Smooth K.X.hom] [IsAffine G.X.left] [Smooth G.X.hom]
    (i : K ⟶ G) (v : Tangent K) :
    (realPointTangent G.X.left (1 : pt ⟶ G.X)
      (LieGroups.homLieDifferential (I := Chart K) (J := Chart G) (rmap i) v)).val =
      (realPointTangent K.X.left (1 : pt ⟶ K.X) v).val ≫ i.hom.hom := by
  let f := i.hom.hom.left
  let : f.IsOver S := ⟨i.hom.hom.w⟩
  let : IsMonHom (f.asOver S) := by
    change IsMonHom i.hom.hom
    infer_instance
  have h := realPointTangent_natural K.X.left f (1 : pt ⟶ K.X) v
  have h₁ : realPointsMap f (1 : points ℝ K.X.left ℝ) = 1 := (realPointsMap f).map_one
  rw [h₁] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem mem_differential_range_iff_tangent_factor {K G : Grp (Over S)}
    [IsAffine K.X.left] [Smooth K.X.hom] [IsAffine G.X.left] [Smooth G.X.hom]
    (i : K ⟶ G) [Mono i.hom.hom] (X : Tangent G) :
    X ∈ (LieGroups.homLieDifferential (I := Chart K) (J := Chart G)
      (rmap i)).toLinearMap.range ↔
      ∃ y : Dpt ⟶ K.X, y ≫ i.hom.hom = (realPointTangent G.X.left (1 : pt ⟶ G.X) X).val := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, (kernel_realTangent_natural i v).symm⟩
  · rintro ⟨y, hy⟩
    have h₁ : points.map ℝ K.X.left (TrivSqZeroExt.fstHom ℝ ℝ ℝ) y = 1 := by
      apply (cancel_mono i.hom.hom).mp
      change (specOverHom ℝ (TrivSqZeroExt.fstHom ℝ ℝ ℝ) ≫ y) ≫ i.hom.hom =
        (1 : pt ⟶ K.X) ≫ i.hom.hom
      rw [Category.assoc, hy, MonObj.one_comp]
      exact (realPointTangent G.X.left (1 : pt ⟶ G.X) X).property
    obtain ⟨v, hv⟩ := surjective_realPointTangent_one K.X.left ⟨y, h₁⟩
    refine ⟨v, ?_⟩
    apply injective_realPointTangent_one G.X.left
    apply Subtype.ext
    exact (kernel_realTangent_natural i v).trans ((congrArg (fun z ↦ z.val ≫ i.hom.hom) hv).trans hy)

set_option backward.isDefEq.respectTransparency false in
private theorem tangentPoint_matrix_fst {G : Grp (Over S)}
    [IsAffine G.X.left] [Smooth G.X.hom] {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
    (X : Tangent G) (i j : Fin n) :
    ((generalLinearPointHom G.X.left n (DualNumber ℝ) f
      (realPointTangent G.X.left (1 : pt ⟶ G.X) X).val) i j).fst =
        (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  let q := (realPointTangent G.X.left (1 : pt ⟶ G.X) X).val
  let a := TrivSqZeroExt.fstHom ℝ ℝ ℝ
  have h := GeneralLinear.schemePointsMulEquiv_mapValue n (DualNumber ℝ) a (q ≫ f.hom.hom)
  change GeneralLinear.schemePointsMulEquiv n ℝ (specOverHom ℝ a ≫ (q ≫ f.hom.hom)) = _ at h
  rw [← Category.assoc, show specOverHom ℝ a ≫ q = 1 from
    (realPointTangent G.X.left (1 : pt ⟶ G.X) X).property] at h
  have he := congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) ℝ ↦ M.val i j) h
  change (generalLinearPointHom G.X.left n ℝ f 1) i j =
    ((generalLinearPointHom G.X.left n (DualNumber ℝ) f q) i j).fst at he
  rw [map_one, Units.val_one] at he
  exact he.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The Lie algebra of the specialization kernel maps onto the ambient
tangent vectors whose infinitesimal matrices strictly raise weights.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem mem_specializationKernel_realDifferential_range_iff
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (m : Fin n → ℤ) (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
        (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ P.arrow).hom.hom)) i k =
          if m i = m k then
            (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0)
    (U : Subobject (P : Grp (Over S)))
    [IsAffine (U : Grp (Over S)).X.left] [Smooth (U : Grp (Over S)).X.hom]
    (hU : U = equalizerSubobject r (0 : (P : Grp (Over S)) ⟶ (P : Grp (Over S))))
    (X : Tangent G) :
    let M := Matrix (Fin n) (Fin n) ℝ
    let ρ : (pt ⟶ G.X) →* Mˣ := generalLinearRealPointHom G.X.left n f
    let D := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLinearEquiv.toLinearMap.comp
      (LieGroups.homLieDifferential (I := Chart G) (J := 𝓘(ℝ, M)) ρ).toLinearMap
    X ∈ (LieGroups.homLieDifferential (I := Chart (U : Grp (Over S))) (J := Chart G)
      (rmap (U.arrow ≫ P.arrow))).toLinearMap.range ↔
      ∀ i k, m i ≤ m k → D X i k = 0 := by
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Model G) (points ℝ G.X.left ℝ) := realPointsChartedSpace G.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  let ρ : (pt ⟶ G.X) →* Mˣ := generalLinearRealPointHom G.X.left n f
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ
      (continuous_generalLinearRealPointHom G.X.left n f)
  let q := (realPointTangent G.X.left (1 : pt ⟶ G.X) X).val
  let σ := generalLinearPointHom G.X.left n (DualNumber ℝ) f
  have hdiff (i k : Fin n) :
      (LieGroups.unitsLieAlgebraEquiv (A := M)
        (LieGroups.homLieDifferential (I := Chart G) (J := 𝓘(ℝ, M)) ρ X)) i k =
          ((σ q) i k).snd :=
    congrArg (fun A : M ↦ A i k) (generalLinear_differential_eq_dualNumber_snd G.X.left f hρ X)
  let j := U.arrow ≫ P.arrow
  let : Mono j.hom.hom := inferInstanceAs (Mono ((Grp.forget (Over S)).map j))
  have hkernel := (cocharacterFiltrationScheme_specializationKernel f m P hP hpoints r hr).2.2
    (DualNumber ℝ)
  rw [← hU] at hkernel
  dsimp only
  rw [mem_differential_range_iff_tangent_factor]
  constructor
  · rintro ⟨y, hy⟩ i k hik
    change y ≫ j.hom.hom = q at hy
    have hyP : y ≫ U.arrow.hom.hom ∈ subgroupSchemePoints (P : Grp (Over S)) U Dpt :=
      (mem_subgroupSchemePoints_iff _ _ _ _).mpr ⟨y, rfl⟩
    have he := (hkernel _).mp hyP i k hik
    have hq : (y ≫ U.arrow.hom.hom) ≫ P.arrow.hom.hom = q := by
      rw [Category.assoc, ← Grp.comp_hom_hom]
      exact hy
    rw [hq] at he
    change (σ q) i k = _ at he
    change (LieGroups.unitsLieAlgebraEquiv (A := M)
      (LieGroups.homLieDifferential (I := Chart G) (J := 𝓘(ℝ, M)) ρ X)) i k = 0
    rw [hdiff, he]
    by_cases h : i = k <;> simp [Matrix.one_apply, h]
  · intro h
    have hunit (i k : Fin n) (hik : m i ≤ m k) :
        (σ q) i k = (1 : Matrix (Fin n) (Fin n) (DualNumber ℝ)) i k := by
      apply TrivSqZeroExt.ext
      · rw [tangentPoint_matrix_fst f X i k]
        by_cases h : i = k <;> simp [Matrix.one_apply, h]
      · rw [← hdiff i k]
        have hz := h i k hik
        change (LieGroups.unitsLieAlgebraEquiv (A := M)
          (LieGroups.homLieDifferential (I := Chart G) (J := 𝓘(ℝ, M)) ρ X)) i k = 0 at hz
        rw [hz]
        by_cases h : i = k <;> simp [Matrix.one_apply, h]
    have hqP : q ∈ subgroupSchemePoints G P Dpt := by
      rw [hpoints]
      change (σ q : Matrix (Fin n) (Fin n) (DualNumber ℝ)).BlockTriangular _
      intro i k hik
      have hlt : m i < m k := neg_lt_neg_iff.mp hik
      exact (hunit i k hlt.le).trans (Matrix.one_apply_ne (fun e ↦ hlt.ne (congrArg m e)))
    obtain ⟨z, hz⟩ := (mem_subgroupSchemePoints_iff _ _ _ _).mp hqP
    have hzU : z ∈ subgroupSchemePoints (P : Grp (Over S)) U Dpt := by
      apply (hkernel z).mpr
      intro i k hik
      rw [hz]
      exact hunit i k hik
    obtain ⟨y, hy⟩ := (mem_subgroupSchemePoints_iff _ _ _ _).mp hzU
    refine ⟨y, ?_⟩
    change y ≫ j.hom.hom = q
    rw [Grp.comp_hom_hom, ← Category.assoc, hy, hz]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- In the ordered diagonal realization of the imaginary-parameter
cocharacter filtration, the Lie algebra of the actual specialization
kernel maps onto the sum of the root spaces of positive imaginary
coroot value.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem specializationKernel_realDifferential_range_eq_iSup_positiveRootSpace
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [LieAlgebra.IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℝ a (Tangent G)] (ν : a →ₗ[ℝ] ℂ)
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (m : Fin n → ℤ) (w : Fin n → ℝ) (hm : ∀ i k, m i < m k ↔ w i < w k)
    (hmat : ∀ t : ℝ, (generalLinearRealPointHom G.X.left n f
      (show pt ⟶ G.X from lieGroupExp (I := Chart G) (t • (imaginaryParameterElement a ν : Tangent G))) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ Real.exp (t * w i)))
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
        (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ P.arrow).hom.hom)) i k =
          if m i = m k then
            (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0)
    (U : Subobject (P : Grp (Over S)))
    [IsAffine (U : Grp (Over S)).X.left] [Smooth (U : Grp (Over S)).X.hom]
    (hU : U = equalizerSubobject r (0 : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))) :
    (LieGroups.homLieDifferential (I := Chart (U : Grp (Over S))) (J := Chart G)
      (rmap (U.arrow ≫ P.arrow))).toLinearMap.range =
      ⨆ α : {α : a.root // 0 < (ν (LieAlgebra.IsKilling.coroot α.1)).im},
        (LieAlgebra.rootSpace a α.1.1).toSubmodule := by
  let H : Tangent G := imaginaryParameterElement a ν
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let : T2Space (pt ⟶ G.X) := realPoints_t2Space G.X.left
  let ρ : (pt ⟶ G.X) →* Mˣ := generalLinearRealPointHom G.X.left n f
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ
      (continuous_generalLinearRealPointHom G.X.left n f)
  let D := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
  have hexp (t : ℝ) : (ρ (lieGroupExp (I := Chart G) (t • H)) : M) =
      NormedSpace.exp (t • D H) := by
    rw [lieGroupExp_naturality ρ hρ, units_val_lieGroupExp, map_smul, map_smul]
    rfl
  have hdiag : D H = Matrix.diagonal (fun i ↦ D H i i) := by
    apply matrix_eq_diagonal_of_exp_smul
    intro t
    exact ⟨_, (hexp t).symm.trans (hmat t)⟩
  have hw (i : Fin n) : D H i i = w i := by
    apply Real.exp_injective
    have hd := (hexp 1).symm.trans (hmat 1)
    rw [one_smul, hdiag, Matrix.exp_diagonal, Pi.exp_def] at hd
    have hi := congrArg (fun A : M ↦ A i i) hd
    simpa only [Matrix.diagonal_apply_eq, one_mul, Real.exp_eq_exp_ℝ] using hi
  have hDH : D H = Matrix.diagonal w := hdiag.trans (congrArg Matrix.diagonal (funext hw))
  have hρi : Function.Injective ρ := injective_generalLinearRealPointHom G.X.left n f
  let : Finite ρ.ker := by
    rw [ρ.ker_eq_bot_iff.mpr hρi]
    infer_instance
  have hDi : Function.Injective D := (LieGroups.unitsLieAlgebraEquiv (A := M)).injective.comp
    (injective_mfderiv_of_finite_ker ρ hρ)
  apply strictWeightRaising_eq_iSup_positiveRootSpace a ν D hDi w hDH
  intro X
  have hX := mem_specializationKernel_realDifferential_range_iff f m P hP hpoints r hr U hU X
  refine hX.trans ⟨?_, ?_⟩
  · intro h i k hik
    exact h i k (le_of_not_gt (fun hlt ↦ (not_lt_of_ge hik) ((hm k i).mp hlt)))
  · intro h i k hik
    exact h i k (le_of_not_gt (fun hlt ↦ (not_lt_of_ge hik) ((hm k i).mpr hlt)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- The differential image of a smooth affine algebraic equalizer is
the equalizer of the two Lie differentials.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem mem_equalizer_realDifferential_range_iff
    {K G : Grp (Over S)} [IsAffine K.X.left] [Smooth K.X.hom]
    [IsAffine G.X.left] [Smooth G.X.hom] (f g : K ⟶ G)
    [IsAffine ((equalizerSubobject f g : Subobject K) : Grp (Over S)).X.left]
    [Smooth ((equalizerSubobject f g : Subobject K) : Grp (Over S)).X.hom]
    (X : Tangent K) :
    let E := equalizerSubobject f g
    X ∈ (LieGroups.homLieDifferential (I := Chart (E : Grp (Over S))) (J := Chart K)
      (rmap E.arrow)).toLinearMap.range ↔
      LieGroups.homLieDifferential (I := Chart K) (J := Chart G) (rmap f) X =
      LieGroups.homLieDifferential (I := Chart K) (J := Chart G) (rmap g) X := by
  let E := equalizerSubobject f g
  let : Mono E.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget (Over S)).map E.arrow))
  dsimp only
  rw [mem_differential_range_iff_tangent_factor E.arrow, ← mem_subgroupSchemePoints_iff,
    mem_subgroupSchemePoints_equalizer_iff, ← kernel_realTangent_natural f,
    ← kernel_realTangent_natural g]
  exact ⟨fun h ↦ injective_realPointTangent_one G.X.left (Subtype.ext h),
    fun h ↦ congrArg (fun v ↦ (realPointTangent G.X.left (1 : pt ⟶ G.X) v).val) h⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The Lie algebra of the algebraic time-one centralizer maps onto the
imaginary-parameter Lie centralizer.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem algebraicCentralizer_realDifferential_range_eq_imaginaryParameterCentralizer
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [LieAlgebra.IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℝ a (Tangent G)] (ν : a →ₗ[ℝ] ℂ)
    (L : Subobject G)
    [IsAffine (L : Grp (Over S)).X.left] [Smooth (L : Grp (Over S)).X.hom]
    (hL : L = algebraicRealPointCentralizer G
      (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G)))
    (hpts : subgroupSchemePoints G L pt = imaginaryParameterGroupCentralizer a ν) :
    (LieGroups.homLieDifferential (I := Chart (L : Grp (Over S))) (J := Chart G)
      (rmap L.arrow)).toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule := by
  let H := (L : Grp (Over S))
  let i := rmap L.arrow
  let d := LieGroups.homLieDifferential (I := Chart H) (J := Chart G) i
  let j := L.arrow.hom.hom.left
  let : j.IsOver S := ⟨L.arrow.hom.hom.w⟩
  let : IsMonHom (j.asOver S) := by
    change IsMonHom L.arrow.hom.hom
    infer_instance
  have hi : ContMDiff (Chart H) (Chart G) ∞ i := contMDiff_realPointsMap H.X.left j
  have hrange : i.range ≤ imaginaryParameterGroupCentralizer a ν := by
    rintro _ ⟨y, rfl⟩
    rw [← hpts]
    exact (mem_subgroupSchemePoints_iff G L pt _).mpr ⟨y, rfl⟩
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    have hv := LieGroups.subgroupTangentSet_mono (I := Chart G) hrange
      (LieGroups.homLieDifferential_mem_subgroupTangentSet_range i hi v)
    rw [subgroupTangentSet_imaginaryParameterGroupCentralizer_realPoints G.X.left a ν] at hv
    exact hv
  · intro X hX
    let Z := (imaginaryParameterElement a ν : Tangent G)
    let z := lieGroupExp (I := Chart G) Z
    have hbr : ⁅Z, X⁆ = 0 := hX
    obtain ⟨m, ρ₀, hρi, hρc⟩ := exists_faithful_continuous_matrixRepresentation G.X.left
    let M := Matrix (Fin m) (Fin m) ℝ
    let : CompleteSpace M := FiniteDimensional.complete ℝ M
    let ρ : (pt ⟶ G.X) →* Mˣ := ρ₀
    have hρ : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ ρ :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hρc
    have hz : z ∈ Subgroup.centralizer
        (Set.range fun t : ℝ ↦ lieGroupExp (I := Chart G) (t • X)) := by
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨t, rfl⟩
      have hc := commute_lieGroupExp_of_lie_eq_zero_of_faithful ρ hρ hρi Z (t • X)
        (by rw [lie_smul, hbr, smul_zero])
      exact hc.eq.symm
    have hfix := (mem_centralizer_exp_line_iff (I := Chart G) X z).mp hz
    let c : G ⟶ G := (conjugationIsoByRealPoint G.X.left z).hom
    change L = equalizerSubobject c (𝟙 G) at hL
    subst L
    apply (mem_equalizer_realDifferential_range_iff c (𝟙 G) X).mpr
    have hc : rmap c = (MulAut.conj z).toMonoidHom := by
      apply MonoidHom.ext
      exact realPoint_comp_conjugationByRealPoint G.X.left z
    have hid : rmap (𝟙 G) = MonoidHom.id _ := by
      apply MonoidHom.ext
      intro x
      change x ≫ 𝟙 G.X = x
      exact Category.comp_id _
    rw [hc, hid]
    change LieGroups.lieAdjoint (I := Chart G) z X =
      mfderiv (Chart G) (Chart G) (id : (pt ⟶ G.X) → (pt ⟶ G.X)) 1 X
    rw [mfderiv_id]
    exact hfix

set_option backward.isDefEq.respectTransparency false in
private theorem rmap_smooth {K G : Grp (Over S)}
    [IsAffine K.X.left] [Smooth K.X.hom] [IsAffine G.X.left] [Smooth G.X.hom]
    (i : K ⟶ G) : ContMDiff (Chart K) (Chart G) ∞ (rmap i) := by
  let f := i.hom.hom.left
  let : f.IsOver S := ⟨i.hom.hom.w⟩
  let : IsMonHom (f.asOver S) := by
    change IsMonHom i.hom.hom
    infer_instance
  exact contMDiff_realPointsMap K.X.left f

private theorem rmap_comp {K L G : Grp (Over S)} (f : K ⟶ L) (g : L ⟶ G) :
    rmap (f ≫ g) = (rmap g).comp (rmap f) := by
  apply MonoidHom.ext
  intro x
  change x ≫ (f ≫ g).hom.hom = (x ≫ f.hom.hom) ≫ g.hom.hom
  rw [Grp.comp_hom_hom, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem rmap_differential_comp {K L G : Grp (Over S)}
    [IsAffine K.X.left] [Smooth K.X.hom] [IsAffine L.X.left] [Smooth L.X.hom]
    [IsAffine G.X.left] [Smooth G.X.hom]
    (f : K ⟶ L) (g : L ⟶ G) (X : Tangent K) :
    LieGroups.homLieDifferential (I := Chart K) (J := Chart G) (rmap (f ≫ g)) X =
      LieGroups.homLieDifferential (I := Chart L) (J := Chart G) (rmap g)
        (LieGroups.homLieDifferential (I := Chart K) (J := Chart L) (rmap f) X) := by
  rw [rmap_comp]
  exact congrArg (fun D : Model K →L[ℝ] Model G ↦ D X)
    (LieGroups.homLieDifferential_comp (I := Chart K) (J := Chart L) (L := Chart G)
      (rmap f) (rmap g) (rmap_smooth f) (rmap_smooth g))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- For a split specialization, the differential image of the filtration
subgroup is the sum of the differential images of its kernel and section.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem specialization_realDifferential_range_eq_sup
    {K L G : Grp (Over S)} [IsAffine K.X.left] [Smooth K.X.hom]
    [IsAffine L.X.left] [Smooth L.X.hom] [IsAffine G.X.left] [Smooth G.X.hom]
    (i : K ⟶ G) (p : K ⟶ L) (s : L ⟶ K) (hsp : s ≫ p = 𝟙 L)
    (U : Subobject K) (hU : U = equalizerSubobject (p ≫ s) (0 : K ⟶ K))
    [IsAffine (U : Grp (Over S)).X.left] [Smooth (U : Grp (Over S)).X.hom] :
    (LieGroups.homLieDifferential (I := Chart K) (J := Chart G)
      (rmap i)).toLinearMap.range =
    (LieGroups.homLieDifferential (I := Chart (U : Grp (Over S))) (J := Chart G)
      (rmap (U.arrow ≫ i))).toLinearMap.range ⊔
    (LieGroups.homLieDifferential (I := Chart L) (J := Chart G)
      (rmap (s ≫ i))).toLinearMap.range := by
  subst U
  let U := equalizerSubobject (p ≫ s) (0 : K ⟶ K)
  let d := LieGroups.homLieDifferential (I := Chart K) (J := Chart G) (rmap i)
  let dp := LieGroups.homLieDifferential (I := Chart K) (J := Chart L) (rmap p)
  let ds := LieGroups.homLieDifferential (I := Chart L) (J := Chart K) (rmap s)
  let du := LieGroups.homLieDifferential (I := Chart (U : Grp (Over S))) (J := Chart K)
    (rmap U.arrow)
  have hret (y : Tangent L) : dp (ds y) = y := by
    have h := (rmap_differential_comp s p y).symm
    rw [hsp] at h
    have hid : (rmap (𝟙 L) : (pt ⟶ L.X) → (pt ⟶ L.X)) = id := by
      funext x
      change x ≫ 𝟙 L.X = x
      exact Category.comp_id _
    change dp (ds y) = mfderiv (Chart L) (Chart L) (rmap (𝟙 L)) 1 y at h
    rw [hid, mfderiv_id] at h
    exact h
  have hker (x : Tangent K) : x ∈ du.toLinearMap.range ↔ ds (dp x) = 0 := by
    have h := mem_equalizer_realDifferential_range_iff (p ≫ s) (0 : K ⟶ K) x
    dsimp only at h
    rw [rmap_differential_comp p s] at h
    have hzero : (rmap (0 : K ⟶ K) : (pt ⟶ K.X) → (pt ⟶ K.X)) = fun _ ↦ 1 := by
      funext y
      change y ≫ (1 : K.X ⟶ K.X) = 1
      exact MonObj.comp_one _
    change _ ↔ ds (dp x) = mfderiv (Chart K) (Chart K) (rmap (0 : K ⟶ K)) 1 x at h
    rw [hzero, mfderiv_const, zero_apply] at h
    exact h
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨x, rfl⟩
    have hx : x - ds (dp x) ∈ du.toLinearMap.range := by
      apply (hker _).mpr
      rw [map_sub, hret, sub_self, map_zero]
    obtain ⟨y, hy⟩ := hx
    have hy' : du y = x - ds (dp x) := hy
    apply Submodule.mem_sup.mpr
    refine ⟨d (du y), ⟨y, rmap_differential_comp U.arrow i y⟩,
      d (ds (dp x)), ⟨dp x, rmap_differential_comp s i (dp x)⟩, ?_⟩
    rw [hy', ← map_add, sub_add_cancel]
    rfl
  · rintro _ ⟨y, rfl⟩
    exact ⟨du y, (rmap_differential_comp U.arrow i y).symm⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨ds y, (rmap_differential_comp s i y).symm⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The ambient differential image of the filtration group is the original split
Cartan and the root spaces of nonnegative imaginary coroot value.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem imaginaryParameterFiltration_realDifferential_range_eq_nonnegRoots
    {K G : Grp (Over S)} [IsAffine K.X.left] [Smooth K.X.hom]
    [IsAffine G.X.left] [Smooth G.X.hom] [LieAlgebra.IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℝ a (Tangent G)] (ν : a →ₗ[ℝ] ℂ)
    (L : Subobject G)
    [IsAffine (L : Grp (Over S)).X.left] [Smooth (L : Grp (Over S)).X.hom]
    (hL : L = algebraicRealPointCentralizer G
      (lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G)))
    (hpts : subgroupSchemePoints G L pt = imaginaryParameterGroupCentralizer a ν)
    (i : K ⟶ G) (p : K ⟶ (L : Grp (Over S))) (s : (L : Grp (Over S)) ⟶ K)
    (hsp : s ≫ p = 𝟙 _) (hsi : s ≫ i = L.arrow)
    (U : Subobject K) (hU : U = equalizerSubobject (p ≫ s) (0 : K ⟶ K))
    [IsAffine (U : Grp (Over S)).X.left] [Smooth (U : Grp (Over S)).X.hom]
    (hV : (LieGroups.homLieDifferential (I := Chart (U : Grp (Over S))) (J := Chart G)
      (rmap (U.arrow ≫ i))).toLinearMap.range =
        ⨆ α : {α : a.root // 0 < (ν (LieAlgebra.IsKilling.coroot α.1)).im},
          (LieAlgebra.rootSpace a α.1.1).toSubmodule) :
    (LieGroups.homLieDifferential (I := Chart K) (J := Chart G) (rmap i)).toLinearMap.range =
      a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 ≤ (ν (LieAlgebra.IsKilling.coroot α.1)).im},
        (LieAlgebra.rootSpace a α.1.1).toSubmodule := by
  rw [specialization_realDifferential_range_eq_sup i p s hsp U hU, hsi, hV,
    algebraicCentralizer_realDifferential_range_eq_imaginaryParameterCentralizer a ν L hL hpts,
    imaginaryParameterCentralizer_toSubmodule, sup_left_comm]
  congr 1
  refine le_antisymm (sup_le (iSup_le fun α ↦ ?_) (iSup_le fun α ↦ ?_))
    (iSup_le fun α ↦ ?_)
  · exact le_iSup (fun β : {β : a.root // 0 ≤ (ν (LieAlgebra.IsKilling.coroot β.1)).im} ↦
      (LieAlgebra.rootSpace a β.1.1).toSubmodule) ⟨α.1, α.2.le⟩
  · exact le_iSup (fun β : {β : a.root // 0 ≤ (ν (LieAlgebra.IsKilling.coroot β.1)).im} ↦
      (LieAlgebra.rootSpace a β.1.1).toSubmodule) ⟨α.1, α.2.ge⟩
  · rcases α.2.eq_or_lt with h | h
    · exact le_sup_of_le_right (le_iSup
        (fun β : {β : a.root // (ν (LieAlgebra.IsKilling.coroot β.1)).im = 0} ↦
          (LieAlgebra.rootSpace a β.1.1).toSubmodule) ⟨α.1, h.symm⟩)
    · exact le_sup_of_le_left (le_iSup
        (fun β : {β : a.root // 0 < (ν (LieAlgebra.IsKilling.coroot β.1)).im} ↦
          (LieAlgebra.rootSpace a β.1.1).toSubmodule) ⟨α.1, h⟩)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Under dominance on the simple coroots, nonnegative imaginary coroot
value selects the positive roots together with the roots whose coroots
belong to the span of the vanishing simple coroots.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem imaginaryParameter_coroot_nonneg_iff_positive_or_vanishing_span
    {V : Type*} [LieRing V] [LieAlgebra ℝ V] [FiniteDimensional ℝ V]
    [LieAlgebra.IsKilling ℝ V] (a : LieSubalgebra ℝ V) [a.IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℝ a V] (ν : a →ₗ[ℝ] ℂ)
    (b : (LieAlgebra.IsKilling.rootSystem a).Base)
    (hdom : ∀ α ∈ b.support, 0 ≤ (ν (LieAlgebra.IsKilling.coroot α.1)).im)
    (α : a.root) :
    0 ≤ (ν (LieAlgebra.IsKilling.coroot α.1)).im ↔
      b.IsPos α ∨ LieAlgebra.IsKilling.coroot α.1 ∈ Submodule.span ℝ
        ((LieAlgebra.IsKilling.rootSystem a).coroot ''
          {β ∈ b.support | (ν (LieAlgebra.IsKilling.coroot β.1)).im = 0}) := by
  let P := LieAlgebra.IsKilling.rootSystem a
  let H := imaginaryParameterElement a ν
  have hpos (β : a.root) (hβ : b.IsPos β) : 0 ≤ P.root β H := by
    refine hβ.induction_on_add (p := fun j ↦ 0 ≤ P.root j H) ?_ ?_
    · intro j hj
      exact (root_imaginaryParameterElement_nonneg_iff a ν j.1
        (a.isNonZero_coe_root j)).mpr (hdom j hj)
    · intro i j k hk hi hj
      change P.root k = P.root i + P.root j at hk
      rw [hk, LinearMap.add_apply]
      exact add_nonneg hi ((root_imaginaryParameterElement_nonneg_iff a ν j.1
        (a.isNonZero_coe_root j)).mpr (hdom j hj))
  have hspan : LieAlgebra.IsKilling.coroot α.1 ∈ Submodule.span ℝ
      ((LieAlgebra.IsKilling.rootSystem a).coroot ''
        {β ∈ b.support | (ν (LieAlgebra.IsKilling.coroot β.1)).im = 0}) ↔
      (ν (LieAlgebra.IsKilling.coroot α.1)).im = 0 :=
    coroot_mem_span_vanishing_simple_iff b ν hdom α
  rw [hspan]
  constructor
  · intro ha
    by_cases hp : b.IsPos α
    · exact Or.inl hp
    · right
      let := P.indexNeg
      have hn : b.IsPos (-α) := (RootPairing.Base.IsPos.neg_iff_not b α).mpr hp
      have hne := hpos (-α) hn
      rw [RootPairing.indexNeg_neg, P.root_reflectionPerm, P.reflection_apply_self,
        LinearMap.neg_apply] at hne
      have hα := a.isNonZero_coe_root α
      exact (root_imaginaryParameterElement_eq_zero_iff a ν α.1 hα).mp
        (le_antisymm (neg_nonneg.mp hne)
          ((root_imaginaryParameterElement_nonneg_iff a ν α.1 hα).mpr ha))
  · rintro (hp | hz)
    · exact (root_imaginaryParameterElement_nonneg_iff a ν α.1
        (a.isNonZero_coe_root α)).mp (hpos α hp)
    · exact hz.ge

end Langlands.RealCoveringGroups
