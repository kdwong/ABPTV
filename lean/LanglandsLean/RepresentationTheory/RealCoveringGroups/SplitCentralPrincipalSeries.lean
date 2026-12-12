import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInducingManifoldDerivative
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCentralCharacterUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedCompactRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedConstituentActions
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantFormEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The principal series of the connected split centre -/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance instLEInftyMinSmoothnessRealOfNatWithTopENat_langlandsLean : ENat.LEInfty (minSmoothness ℝ 3) :=
  finiteLieDerivativeOrder

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The normalized principal series of the split centre, induced from
the centre itself, is the scalar line by evaluation at the identity.
Its real differential is the split logarithm differential followed
by the parameter.

Blueprint: unitary_shimura.split_central_character_unitarity
-/
theorem exists_splitCentralPrincipalSeries_eval_equiv_of_surjective
    {E H Z B K M A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group Z] [TopologicalSpace Z] [ChartedSpace H Z] [LieGroup I ∞ Z]
    [Group K] [Group M] [Monoid B]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (u : B →* Z) (hu : Function.Surjective u) (i : K →* Z) (hi : ∀ k, i k = 1)
    (m : Z →* M) (logA : Z →* Multiplicative A)
    (hlog : ContMDiff I 𝓘(ℝ, A) ∞ (fun g : Z ↦ (logA g).toAdd))
    (ν : A →ₗ[ℝ] ℂ) :
    let σ := normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ) ∅ ν
    let P := smoothFiniteCoinducedSubrepresentation I i u (σ.comp u)
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let d := differentiatedInducedAction (I := I) i u (σ.comp u)
    let D := mvfderiv I (fun g : Z ↦ (logA g).toAdd) (1 : Z)
    ∃ e : Representation.Equiv P.toRepresentation (Representation.trivial ℂ K ℂ),
      (∀ f, e f = f.val.val 1) ∧
      (∀ X f, e (d (1 ⊗ₜ[ℝ] X) f) = ν (D X) • e f) := by
  intro σ P instP d D
  have hσ (g : Z) (z : ℂ) : σ g z = Complex.exp (ν (logA g).toAdd) * z := by
    simp [σ, normalizedInducingRepresentation, smul_eq_mul]
  let U := coindV u (σ.comp u)
  let ev : U →ₗ[ℂ] ℂ :=
    ⟨⟨fun f ↦ f.val 1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hval (f : U) (g : Z) : f.val g = σ g (ev f) := by
    change f.val g = σ g (f.val 1)
    obtain ⟨b, rfl⟩ := hu g
    have h : f.val (u b * 1) = σ (u b) (f.val 1) := f.property b (1 : Z)
    rwa [mul_one] at h
  have hev : Function.Injective ev := by
    intro f g he
    apply Subtype.ext
    funext t
    rw [hval, hval, he]
  let : Module.Finite ℂ U := FiniteDimensional.of_injective ev hev
  let evP : P.toRepresentation.IntertwiningMap (Representation.trivial ℂ K ℂ) :=
    ⟨ev.comp P.toSubmodule.subtype, fun k ↦ by
      apply LinearMap.ext
      intro f
      change f.val.val (1 * i k) = f.val.val 1
      rw [hi k, one_mul]⟩
  have hsurj : Function.Surjective evP := by
    intro z
    let f : U := ⟨fun g ↦ σ g z, fun g t ↦ by
      change σ (u g * t) z = σ (u g) (σ t z)
      rw [map_mul, Module.End.mul_apply]⟩
    have hf : f ∈ P := by
      refine ⟨?_, ⟨⊤, trivial, inferInstance⟩⟩
      have hs : ContDiff ℝ ∞ (fun x : ℂ ↦ Complex.exp x * z) :=
        Complex.contDiff_exp.mul contDiff_const
      simpa only [f, hσ, Function.comp_def, LinearMap.coe_toContinuousLinearMap'] using hs.contMDiff.comp
        (ν.toContinuousLinearMap.contMDiff.comp hlog)
    refine ⟨⟨f, hf⟩, ?_⟩
    change σ 1 z = z
    rw [map_one, Module.End.one_apply]
  let e := evP.ofBijective ⟨hev.comp Subtype.val_injective, hsurj⟩
  refine ⟨e, fun _ ↦ rfl, ?_⟩
  intro X f
  change (d (1 ⊗ₜ[ℝ] X) f).val.val 1 = ν (D X) * f.val.val 1
  rw [differentiatedInducedAction_tmul_apply, one_smul, rightTranslationDerivative]
  have hfun : (fun t : Z ↦ f.val.val (1 * t)) =
      fun g : Z ↦ Complex.exp (ν (logA g).toAdd) * f.val.val 1 := by
    funext g
    rw [one_mul]
    exact (hval f.val g).trans (hσ g _)
  have hzero : (logA (1 : Z)).toAdd = 0 := by simp
  have h := normalized_exponential_mfderiv_affine I ν
    (0 : A →ₗ[ℝ] ℂ) (fun g : Z ↦ (logA g).toAdd) (fun _ : Z ↦ f.val.val 1)
    1 (hlog.mdifferentiableAt (by simp)) mdifferentiableAt_const hzero X 0
  rw [hfun]
  simpa only [zero_smul, add_zero, zero_mul, mvfderiv_const, zero_apply,
    zero_add, D] using h

/-- Evaluation at the identity realizes the normalized series induced
from the whole split centre as the scalar line, with differential given
by the parameter composed with the logarithm differential.

Blueprint: unitary_shimura.split_central_character_unitarity
-/
theorem exists_splitCentralPrincipalSeries_eval_equiv
    {E H Z K M A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group Z] [TopologicalSpace Z] [ChartedSpace H Z] [LieGroup I ∞ Z]
    [Group K] [Group M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (m : Z →* M) (logA : Z →* Multiplicative A)
    (hlog : ContMDiff I 𝓘(ℝ, A) ∞ (fun g : Z ↦ (logA g).toAdd))
    (ν : A →ₗ[ℝ] ℂ) :
    let σ := normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ) ∅ ν
    let P := smoothFiniteCoinducedSubrepresentation I (1 : K →* Z) (MonoidHom.id Z) σ
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let d := differentiatedInducedAction (I := I) (1 : K →* Z) (MonoidHom.id Z) σ
    let D := mvfderiv I (fun g : Z ↦ (logA g).toAdd) (1 : Z)
    ∃ e : Representation.Equiv P.toRepresentation (Representation.trivial ℂ K ℂ),
      (∀ f, e f = f.val.val 1) ∧
      (∀ X f, e (d (1 ⊗ₜ[ℝ] X) f) = ν (D X) • e f) := by
  exact exists_splitCentralPrincipalSeries_eval_equiv_of_surjective (K := K)
    I (MonoidHom.id Z) Function.surjective_id (1 : K →* Z) (fun _ ↦ rfl) m logA hlog ν

local instance splitCentralModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance splitCentralModuleScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false in
private theorem isUnitarizableDistinguishedConstituent_iff_of_one_dimensional
    {K L U V : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (μ : Representation ℂ K U) (hD : HasDistinguishedJointTypeSubquotient μ ρ d)
    (hfin : Module.finrank ℂ V = 1) (j : μ.IntertwiningMap ρ) (hj : j ≠ 0) :
    IsUnitarizableDistinguishedConstituent ρ d μ ↔ IsUnitarizableJointAction ρ d V := by
  let R := jointActionAlgebra ρ d
  let κ := jointActionCompactHom ρ d
  let : IsSimpleModule R V := (isSimpleModule_iff _ _).mpr
    (is_simple_module_of_finrank_eq_one (A := R) hfin)
  let S : Submodule R V := ⊤
  let : AddCommGroup S := Submodule.addCommGroup (R := R) S
  let N : Submodule R S := ⊥
  let q : S →ₗ[R] (S ⧸ N) := N.mkQ
  have hq : Function.Injective q := by
    apply LinearMap.ker_eq_bot.mp
    exact Submodule.ker_mkQ N
  let E : (S ⧸ N) ≃ₗ[R] V :=
    (LinearEquiv.ofBijective q ⟨hq, N.mkQ_surjective⟩).symm.trans Submodule.topEquiv
  have hs : IsSimpleModule R (S ⧸ N) := IsSimpleModule.congr E
  let f : μ.IntertwiningMap (algebraActionRepresentation κ (S ⧸ N)) :=
    (algebraActionIntertwiner κ E.symm.toLinearMap).comp j
  have hf : f ≠ 0 := by
    intro hz
    apply hj
    apply DFunLike.ext
    intro u
    change j u = 0
    apply E.symm.injective
    rw [map_zero]
    have h := DFunLike.congr_fun hz u
    change E.symm (j u) = 0 at h
    exact h
  exact (isUnitarizableDistinguishedConstituent_iff ρ d μ hD S N hs f hf).trans
    (isUnitarizableJointAction_iff_of_equiv ρ d E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 90000 in
/-- The distinguished constituent of the split central series is
unitarizable precisely when its parameter is purely imaginary.

Blueprint: unitary_shimura.split_central_character_unitarity
-/
theorem splitCentralPrincipalSeries_distinguished_and_unitarity_iff_of_surjective
    {E H EK HK Z B K M A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group Z] [TopologicalSpace Z] [ChartedSpace H Z] [LieGroup I ∞ Z]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (IK : ModelWithCorners ℝ EK HK) [ChartedSpace HK K]
    [Group M] [Monoid B] [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (u : B →* Z) (hu : Function.Surjective u) (i : K →* Z) (hi : ∀ k, i k = 1)
    (m : Z →* M) (logA : Z →* Multiplicative A)
    (hlog : ContMDiff I 𝓘(ℝ, A) ∞ (fun g : Z ↦ (logA g).toAdd))
    (hD : Function.Surjective (mvfderiv I (fun g : Z ↦ (logA g).toAdd) (1 : Z)))
    (ν : A →ₗ[ℝ] ℂ) :
    let σ := normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ) ∅ ν
    let P := smoothFiniteCoinducedSubrepresentation I i u (σ.comp u)
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let d := differentiatedInducedAction (I := I) i u (σ.comp u)
    let μ := Representation.trivial ℂ K ℂ
    HasDistinguishedJointTypeSubquotient μ P.toRepresentation d ∧
      (IsUnitarizableDistinguishedConstituent P.toRepresentation d μ ↔ ∀ X : A, (ν X).re = 0) := by
  intro σ P instP d μ
  obtain ⟨e, _, heL⟩ := exists_splitCentralPrincipalSeries_eval_equiv_of_surjective
    (K := K) I u hu i hi m logA hlog ν
  let D := mvfderiv I (fun g : Z ↦ (logA g).toAdd) (1 : Z)
  let ρ := P.toRepresentation
  let : IsIrreducible μ := trivialComplexRepresentation_irreducible
  have hμ := trivialComplexRepresentation_smooth (G := K) (I := IK)
  have hloc : IsSmoothLocallyFinite (I := IK) μ := by
    intro z
    let T : Subrepresentation μ := ⊤
    let j : T.toRepresentation.IntertwiningMap μ := ⟨T.toSubmodule.subtype, fun _ ↦ rfl⟩
    exact ⟨T, trivial, inferInstance,
      isSmoothFiniteRepresentation_of_injective_intertwiner j Subtype.val_injective
        inferInstance inferInstance hμ⟩
  have hd : HasDistinguishedJointTypeSubquotient μ ρ d :=
    hasDistinguishedJointTypeSubquotient_of_compact_equiv d e.symm hμ hloc
      (IsIrreducible.finrank_intertwiningMap_self μ)
  have hdim : Module.finrank ℂ P.toSubmodule = 1 := e.toLinearEquiv.finrank_eq.trans
    (Module.finrank_self ℂ)
  have hne : e.symm.toIntertwiningMap ≠ 0 := by
    intro hz
    have h := DFunLike.congr_fun hz (1 : ℂ)
    change e.symm 1 = 0 at h
    exact one_ne_zero (e.symm.injective (h.trans (map_zero e.symm).symm))
  let d₀ := ((e.toLinearEquiv.conjAlgEquiv ℂ).restrictScalars ℝ).toLieEquiv.toLieHom.comp
    (realLieAction d)
  have hLie (X : GroupLieAlgebra I Z) (v : P.toSubmodule) :
      e (realLieAction d X v) = d₀ X (e v) := by
    change e (d (1 ⊗ₜ[ℝ] X) v) = e (d (1 ⊗ₜ[ℝ] X) (e.symm (e v)))
    rw [e.symm_apply_apply]
  have hscalar (X : GroupLieAlgebra I Z) (z : ℂ) : d₀ X z = ν (D X) • z := by
    simpa only [e.apply_symm_apply] using (hLie X (e.symm z)).symm.trans (heL X (e.symm z))
  have hU := isUnitarizableDistinguishedConstituent_iff_of_one_dimensional
    ρ d μ hd hdim e.symm.toIntertwiningMap hne
  change IsUnitarizableDistinguishedConstituent ρ d μ ↔ IsUnitarizable ρ (realLieAction d) at hU
  exact ⟨hd, hU.trans ((isUnitarizable_iff_of_intertwining_equiv e hLie).trans
    ((isUnitarizable_splitCentralLine_iff (ν.comp D.toLinearMap) d₀ hscalar).trans
      (re_parameterPullback_eq_zero_iff D.toLinearMap hD ν)))⟩

/-- The distinguished constituent for induction from the split centre
itself is unitary precisely when the split central parameter is purely
imaginary.

Blueprint: unitary_shimura.split_central_character_unitarity
-/
theorem splitCentralPrincipalSeries_distinguished_and_unitarity_iff
    {E H EK HK Z K M A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group Z] [TopologicalSpace Z] [ChartedSpace H Z] [LieGroup I ∞ Z]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (IK : ModelWithCorners ℝ EK HK) [ChartedSpace HK K]
    [Group M] [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (m : Z →* M) (logA : Z →* Multiplicative A)
    (hlog : ContMDiff I 𝓘(ℝ, A) ∞ (fun g : Z ↦ (logA g).toAdd))
    (hD : Function.Surjective (mvfderiv I (fun g : Z ↦ (logA g).toAdd) (1 : Z)))
    (ν : A →ₗ[ℝ] ℂ) :
    let σ := normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ) ∅ ν
    let P := smoothFiniteCoinducedSubrepresentation I (1 : K →* Z) (MonoidHom.id Z) σ
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let d := differentiatedInducedAction (I := I) (1 : K →* Z) (MonoidHom.id Z) σ
    let μ := Representation.trivial ℂ K ℂ
    HasDistinguishedJointTypeSubquotient μ P.toRepresentation d ∧
      (IsUnitarizableDistinguishedConstituent P.toRepresentation d μ ↔ ∀ X : A, (ν X).re = 0) := by
  exact splitCentralPrincipalSeries_distinguished_and_unitarity_iff_of_surjective
    I IK (MonoidHom.id Z) Function.surjective_id (1 : K →* Z) (fun _ ↦ rfl) m logA hlog hD ν

end Langlands.RealCoveringGroups
