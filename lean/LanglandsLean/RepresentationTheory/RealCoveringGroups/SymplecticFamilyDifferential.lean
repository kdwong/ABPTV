import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootParameters
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-!
# The differential of a symplectic family isomorphism

The symplectic matrix realization is differentiated through the units
of the normed matrix algebra. The exponential lines of all skew-adjoint
matrices establish surjectivity onto the symplectic Lie algebra.
-/

noncomputable section

open Matrix
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "SMat" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp ι ℝ

attribute [local instance] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- A topological symplectic family isomorphism induces a Lie algebra
isomorphism that intertwines the real exponential lines.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem exists_symplecticLieEquiv_of_continuous_group_iso
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G] (e : G ≃ₜ* symplecticGroup ι ℝ) :
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    ∃ d : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ 𝔰𝔭,
      ∀ (X : GroupLieAlgebra I G) (t : ℝ),
        (e (lieGroupExp (I := I) (t • X)) : SMat) = NormedSpace.exp (t • (d X : SMat)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace SMat := FiniteDimensional.complete ℝ SMat
  let q : G →* SMat := (symplecticGroup ι ℝ).subtype.comp e.toMulEquiv.toMonoidHom
  let ρ : G →* SMatˣ := q.toHomUnits
  have hq : Continuous q := continuous_subtype_val.comp e.continuous
  have hρc : Continuous ρ :=
    Units.continuous_iff.mpr ⟨hq, hq.comp (contMDiff_inv I ∞).continuous⟩
  have hρ : ContMDiff I 𝓘(ℝ, SMat) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hρc
  have hρi : Function.Injective ρ := by
    intro x y he
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun u : SMatˣ ↦ (u : SMat)) he
  let : Finite ρ.ker := by
    rw [ρ.ker_eq_bot_iff.mpr hρi]
    infer_instance
  let d : GroupLieAlgebra I G →ₗ⁅ℝ⁆ SMat :=
    LieGroups.unitsLieAlgebraEquiv.toLieHom.comp (LieGroups.homLieHom ρ hρ)
  have hdi : Function.Injective d := LieGroups.unitsLieAlgebraEquiv.injective.comp
    (injective_mfderiv_of_finite_ker ρ hρ)
  have hdexp (X : GroupLieAlgebra I G) (t : ℝ) :
      (e (lieGroupExp (I := I) (t • X)) : SMat) = NormedSpace.exp (t • d X) := by
    change (ρ (lieGroupExp (I := I) (t • X)) : SMat) = _
    rw [lieGroupExp_naturality ρ hρ, units_val_lieGroupExp]
    change NormedSpace.exp (d (t • X)) = _
    rw [map_smul]
  have hmem (X : GroupLieAlgebra I G) : d X ∈ 𝔰𝔭 := by
    apply (mem_symplecticLie_iff_exp_smul_mem _).mpr
    intro t
    rw [← hdexp]
    exact (e _).property
  let d' : GroupLieAlgebra I G →ₗ⁅ℝ⁆ 𝔰𝔭 :=
    { toFun := fun X ↦ ⟨d X, hmem X⟩
      map_add' := fun X Y ↦ Subtype.ext (map_add d X Y)
      map_smul' := fun c X ↦ Subtype.ext (map_smul d c X)
      map_lie' := fun {X Y} ↦ Subtype.ext (d.map_lie X Y) }
  have hs : Function.Surjective d' := by
    intro X
    obtain ⟨r, hrc, hr⟩ := exists_symplectic_exponentialHom (X : SMat) X.property
    let ψ : Multiplicative ℝ →ₜ* G :=
      { toMonoidHom := e.symm.toMulEquiv.toMonoidHom.comp r
        continuous_toFun := e.symm.continuous.comp hrc }
    let γ (t : ℝ) := ψ (Multiplicative.ofAdd t)
    have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
      obtain ⟨Y, hY⟩ := exists_eq_mulInvariantOneParameterSubgroup (I := I) ψ
      have heq : γ = mulInvariantIntegralCurve Y 1 := by
        funext t
        exact DFunLike.congr_fun hY (Multiplicative.ofAdd t)
      rw [heq]
      exact contMDiff_mulInvariantIntegralCurve Y 1
    let Y : GroupLieAlgebra I G := mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)
    have hY (t : ℝ) : γ t = lieGroupExp (I := I) (t • Y) :=
      oneParameter_eq_lieGroupExp hγ ψ.map_one
        (fun a b ↦ ψ.map_mul (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)) t
    refine ⟨Y, Subtype.ext ?_⟩
    have heq : (fun t : ℝ ↦ NormedSpace.exp (t • d Y)) =
        fun t : ℝ ↦ NormedSpace.exp (t • (X : SMat)) := by
      funext t
      rw [← hdexp, ← hY t]
      change (e (e.symm (r (Multiplicative.ofAdd t))) : SMat) = _
      rw [e.apply_symm_apply, hr]
    have hY' := hasDerivAt_exp_smul_const (d Y) (0 : ℝ)
    have hX' := hasDerivAt_exp_smul_const (X : SMat) (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hY' hX'
    rw [heq] at hY'
    exact hY'.unique hX'
  refine ⟨LieEquiv.ofBijective d' ⟨fun X Y h ↦ hdi (congrArg Subtype.val h), hs⟩, ?_⟩
  exact hdexp

set_option backward.isDefEq.respectTransparency false in
/-- The differential of a symplectic family isomorphism that takes a
split Cartan subgroup to diagonal matrices takes its Cartan subalgebra
onto the diagonal symplectic Lie algebra.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem exists_symplecticLieEquiv_with_diagonal_cartan
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G] (e : G ≃ₜ* symplecticGroup ι ℝ)
    (A : Subgroup G) {F HA : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [TopologicalSpace HA] (IA : ModelWithCorners ℝ F HA)
    [ChartedSpace HA A] [LieGroup IA ∞ A] [BoundarylessManifold IA A]
    (a : LieSubalgebra ℝ (GroupLieAlgebra I G)) [a.IsCartanSubalgebra]
    (ha : IsSubgroupLieAlgebra (I := I) (IS := IA) A a)
    (hA : ∀ x ∈ A, (e x : SMat).IsDiag) :
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    ∃ d : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ 𝔰𝔭,
      (∀ (X : GroupLieAlgebra I G) (t : ℝ),
        (e (lieGroupExp (I := I) (t • X)) : SMat) =
          NormedSpace.exp (t • (d X : SMat))) ∧
      ∀ X : GroupLieAlgebra I G, X ∈ a ↔ (d X : SMat).IsDiag := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨d, hdexp⟩ := exists_symplecticLieEquiv_of_continuous_group_iso I e
  refine ⟨d, hdexp, mem_cartan_iff_symplecticLieEquiv_isDiag a d ?_⟩
  intro X hX t
  have hrange : (LieGroups.homLieDifferential (I := IA) (J := I)
      A.subtype).toLinearMap.range = a.toSubmodule := ha.2.2
  have hx : X ∈ (LieGroups.homLieDifferential (I := IA) (J := I)
      A.subtype).toLinearMap.range := by
    rw [hrange]
    exact hX
  obtain ⟨Y, hY⟩ := hx
  change LieGroups.homLieDifferential (I := IA) (J := I) A.subtype Y = X at hY
  have he : A.subtype (lieGroupExp (I := IA) (t • Y)) = lieGroupExp (I := I) (t • X) := by
    have he' := lieGroupExp_naturality A.subtype ha.1 (t • Y)
    change A.subtype (lieGroupExp (I := IA) (t • Y)) =
      lieGroupExp (I := I) (LieGroups.homLieDifferential (I := IA) (J := I) A.subtype
        (t • Y)) at he'
    rw [map_smul, hY] at he'
    exact he'
  rw [← hdexp, ← he]
  exact hA _ (lieGroupExp (I := IA) (t • Y)).property

end Langlands.RealCoveringGroups
