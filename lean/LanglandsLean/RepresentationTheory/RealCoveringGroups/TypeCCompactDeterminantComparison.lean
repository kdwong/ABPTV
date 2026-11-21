import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCompactDeterminantCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedCoverRotationKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationProjectionDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import Mathlib.Data.Matrix.Basis

/-!
Home node: unitary_shimura.metaplectic_determinant_twists.

# Comparison by compact phase rotations

The complexified compact phase generators correspond to the diagonal
matrix units, so their real span is its own Lie centralizer. The
difference of two covers with equal full-turn monodromy has a periodic
phase lift. If the difference cover were connected, the lifted phases
would contain its kernel. The period lattice then forces that kernel
to be trivial.
-/

noncomputable section

set_option quotPrecheck false

open RealCoveringGroup Matrix
open scoped ContDiff Manifold TensorProduct BigOperators

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

section Centralizer

variable {L J : Type*} [LieRing L] [LieAlgebra ℝ L] [Fintype J] [DecidableEq J]

/-- The real span of generators corresponding to the diagonal matrix units
after multiplication by $i$ is its own Lie centralizer. -/
theorem phaseGenerator_centralizer_eq_span_of_complexification
    (Z : J → L) (e : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ Matrix J J ℂ)
    (he : ∀ i, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1) (X : L) :
    (∀ i, ⁅Z i, X⁆ = 0) ↔ X ∈ Submodule.span ℝ (Set.range Z) := by
  classical
  let d := e ((1 : ℂ) ⊗ₜ[ℝ] X)
  constructor
  · intro h
    have hdiag (i j : J) (hij : i ≠ j) : d i j = 0 := by
      have hc : ⁅single i i (1 : ℂ), d⁆ = 0 := by
        rw [← he, ← e.map_lie, LieAlgebra.ExtendScalars.bracket_tmul, h i,
          TensorProduct.tmul_zero, map_zero]
      have hm : single i i (1 : ℂ) * d = d * single i i 1 := sub_eq_zero.mp hc
      have hv := congrArg (fun a : Matrix J J ℂ ↦ a i j) hm
      simpa [Matrix.single_mul_apply_same, Matrix.mul_single_apply_of_ne (1 : ℂ) i i i j hij.symm d] using hv
    have hsum : ∑ i, d i i • (Complex.I ⊗ₜ[ℝ] Z i) = (1 : ℂ) ⊗ₜ[ℝ] X := by
      apply e.injective
      change e _ = d
      simp only [map_sum, map_smul, he, Matrix.smul_single, smul_eq_mul, mul_one]
      rw [Matrix.sum_single_eq_diagonal]
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij, hdiag i j hij]
    have hx : ∑ i, ((d i i * Complex.I).re) • Z i = X := by
      have h := congrArg (complexificationPart (V := L) Complex.reLm) hsum
      simpa [TensorProduct.smul_tmul', complexificationPart_tmul, Complex.reLm] using h
    rw [← hx]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro h i
    let f := LieAlgebra.ad ℝ L (Z i)
    have hz (j : J) : ⁅Z i, Z j⁆ = 0 := by
      have hc : ⁅Complex.I ⊗ₜ[ℝ] Z i, Complex.I ⊗ₜ[ℝ] Z j⁆ = 0 := by
        apply e.injective
        change e ⁅Complex.I ⊗ₜ[ℝ] Z i, Complex.I ⊗ₜ[ℝ] Z j⁆ = e 0
        rw [e.map_lie, he, he, map_zero]
        change single i i (1 : ℂ) * single j j 1 - single j j 1 * single i i 1 = 0
        by_cases hij : i = j
        · subst j
          exact sub_self _
        · rw [Matrix.single_mul_single_of_ne (1 : ℂ) i i j hij 1,
            Matrix.single_mul_single_of_ne (1 : ℂ) j j i (Ne.symm hij) 1, sub_self]
      rw [LieAlgebra.ExtendScalars.bracket_tmul, Complex.I_mul_I] at hc
      have hr := congrArg (complexificationPart (V := L) Complex.reLm) hc
      have hr' : (-1 : ℝ) • ⁅Z i, Z j⁆ = 0 := by
        simpa only [complexificationPart_tmul, map_zero,
          show Complex.reLm (-1) = (-1 : ℝ) from by simp] using hr
      exact neg_eq_zero.mp (by simpa only [neg_one_smul] using hr')
    have hle : Submodule.span ℝ (Set.range Z) ≤ LinearMap.ker f :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hz j)
    exact hle h

end Centralizer

section PhaseLift

variable {J U : Type*} [Fintype J] [DecidableEq J] [Group U]
  [TopologicalSpace U] [IsTopologicalGroup U]

local notation "K" => ↥(symplecticOrthogonalSubgroup J)
local notation "β" => (typeCCompactCoordinatePhase (ι := J))

/-- The coordinate phase group lifts by an identity-based continuous
homomorphism through any covering projection of the compact group. -/
theorem exists_typeC_compactPhaseLift
    (C : AlgebraicDoubleCover K U) (hC : IsCoveringMap (C.proj : U → K)) :
    ∃ F : Multiplicative (J → ℝ) →* U,
      Continuous (fun t : J → ℝ ↦ F (Multiplicative.ofAdd t)) ∧
        C.proj.comp F = typeCCompactPhases := by
  let b : ContinuousMap (J → ℝ) K :=
    ⟨fun t ↦ typeCCompactPhases (Multiplicative.ofAdd t),
      continuous_symplecticCoordinateRotations.subtype_mk _⟩
  obtain ⟨l, hl, _⟩ := hC.existsUnique_continuousMap_lifts b (0 : J → ℝ) (1 : U) (by
    change C.proj 1 = typeCCompactPhases (1 : Multiplicative (J → ℝ))
    simp)
  have hlp (t : J → ℝ) : C.proj (l t) = typeCCompactPhases (Multiplicative.ofAdd t) :=
    congrFun hl.2 t
  have hmul (s t : J → ℝ) : l (s + t) = l s * l t := by
    have he : (fun u : J → ℝ ↦ l (s + u)) = fun u : J → ℝ ↦ l s * l u := by
      apply hC.eq_of_comp_eq (l.continuous.comp (continuous_const.add continuous_id))
        (continuous_const.mul l.continuous) (a := (0 : J → ℝ))
      · funext u
        change C.proj (l (s + u)) = C.proj (l s * l u)
        rw [map_mul, hlp, hlp, hlp]
        exact typeCCompactPhases.map_mul (Multiplicative.ofAdd s) (Multiplicative.ofAdd u)
      · simp [hl.1]
    exact congrFun he t
  let F : Multiplicative (J → ℝ) →* U :=
    { toFun := fun x ↦ l x.toAdd
      map_one' := hl.1
      map_mul' := fun x y ↦ hmul x.toAdd y.toAdd }
  exact ⟨F, l.continuous, MonoidHom.ext fun x ↦ hlp x.toAdd⟩

/-- Two phase lifts through the same cover agree, since both start at the
identity and the angle space is connected. -/
theorem typeC_compactPhaseLift_unique
    (C : AlgebraicDoubleCover K U) (hC : IsCoveringMap (C.proj : U → K))
    (L R : Multiplicative (J → ℝ) →* U)
    (hL : Continuous (fun t : J → ℝ ↦ L (Multiplicative.ofAdd t)))
    (hR : Continuous (fun t : J → ℝ ↦ R (Multiplicative.ofAdd t)))
    (hpL : C.proj.comp L = typeCCompactPhases) (hpR : C.proj.comp R = typeCCompactPhases) :
    L = R := by
  have h := hC.eq_of_comp_eq hL hR (a := (0 : J → ℝ))
    (funext fun t ↦ DFunLike.congr_fun (hpL.trans hpR.symm) (Multiplicative.ofAdd t))
    ((L.map_one).trans (R.map_one).symm)
  exact MonoidHom.ext fun t ↦ congrFun h t.toAdd

end PhaseLift

section Comparison

variable {J U V G EG HG A : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
  [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [T2Space U] [ConnectedSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  [Group G] [TopologicalSpace G] [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [ChartedSpace HG G] [LieGroup IG ∞ G] [BoundarylessManifold IG G]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

local notation "K" => ↥(symplecticOrthogonalSubgroup J)
local notation "β" => (typeCCompactCoordinatePhase (ι := J))
local notation "IK" => 𝓘(ℝ, V)
local notation "𝔨" => GroupLieAlgebra IK K
local notation "𝔤" => GroupLieAlgebra IG G

variable [ChartedSpace V ↥(symplecticOrthogonalSubgroup J)]
  [LieGroup 𝓘(ℝ, V) ∞ ↥(symplecticOrthogonalSubgroup J)]
  [CompactSpace ↥(symplecticOrthogonalSubgroup J)]

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
private theorem no_periodic_phaseLift_of_connected
    [FiniteDimensional ℝ 𝔤] [LieAlgebra.IsSemisimple ℝ 𝔤]
    (p : K →* G) (hp : ContMDiff IK IG ∞ p)
    (hpD : Function.Injective (LieGroups.homLieDifferential (I := IK) (J := IG) p))
    (θ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (hθ : IsCartanInvolution θ)
    (hfix : ∀ X : 𝔨, θ (LieGroups.homLieDifferential (I := IK) (J := IG) p X) =
      LieGroups.homLieDifferential (I := IK) (J := IG) p X)
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ)
    (hρD : Function.Injective (LieGroups.homLieDifferential (I := IG) (J := 𝓘(ℝ, A)) ρ))
    (hβ : ∀ i : J, ContMDiff 𝓘(ℝ, ℝ) IK ∞ (β i))
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ Matrix J J ℂ)
    (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ]
      rootCompactGenerator (β i) (typeCCompactCoordinatePhase_zero i)) = Matrix.single i i 1)
    (C : AlgebraicDoubleCover K U) (hC : IsCoveringMap (C.proj : U → K))
    (T : Multiplicative (J → ℝ) →* U)
    (hT : Continuous (fun t : J → ℝ ↦ T (Multiplicative.ofAdd t)))
    (hTp : C.proj.comp T = typeCCompactPhases)
    (hperiod : ∀ i, T (Multiplicative.ofAdd (Pi.single i (2 * Real.pi))) = 1) :
    False := by
  classical
  let := localHomeomorphPullbackChartedSpace (V := V) hC.isLocalHomeomorph
  let := localHomeomorphPullback_lieGroup (V := V) C.proj hC.isLocalHomeomorph
  let hloc := localHomeomorphPullback_isLocalDiffeomorph (V := V) hC.isLocalHomeomorph
  have hqD : Function.Injective (LieGroups.homLieDifferential (I := IK) (J := IK) C.proj) :=
    (hloc.mfderivToContinuousLinearEquiv (by simp) 1).injective
  let r (i : J) (t : ℝ) := T (Multiplicative.ofAdd (Pi.single i t))
  have hr0 (i : J) : r i 0 = 1 := by simp [r]
  have hpr (i : J) : C.proj ∘ r i = β i := by
    funext t
    change (C.proj.comp T) (Multiplicative.ofAdd (Pi.single i t)) =
      typeCCompactPhases (Multiplicative.ofAdd (Pi.single i t))
    rw [hTp]
  have hrc (i : J) : Continuous (r i) := by
    apply hT.comp
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j
      simp only [Pi.single_eq_same]
      exact continuous_id
    · simpa only [Pi.single_eq_of_ne h] using
        (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
  have hr (i : J) : ContMDiff 𝓘(ℝ, ℝ) IK ∞ (r i) := by
    intro t
    apply (contMDiffAt_into_pullback (V := V) hC.isLocalHomeomorph).mpr
    refine ⟨(hrc i).continuousAt, ?_⟩
    rw [hpr i]
    exact (hβ i).contMDiffAt
  have hradd (i : J) (s t : ℝ) : r i (s + t) = r i s * r i t := by
    change T (Multiplicative.ofAdd (Pi.single i (s + t))) = _
    rw [Pi.single_add]
    exact T.map_mul _ _
  have hcomm : Pairwise fun i j : J ↦ ∀ s t : ℝ, Commute (C.proj (r i s)) (C.proj (r j t)) := by
    intro i j _ s t
    exact (Commute.all (Multiplicative.ofAdd (Pi.single i s))
      (Multiplicative.ofAdd (Pi.single j t))).map (C.proj.comp T)
  have hZ (i : J) : LieGroups.homLieDifferential (I := IK) (J := IK) C.proj
      (rootCompactGenerator (r i) (hr0 i)) =
      rootCompactGenerator (β i) (typeCCompactCoordinatePhase_zero i) := by
    rw [← rootCompactGenerator_comp_monoidHom C.proj hloc.contMDiff (r i) (hr i) (hr0 i)]
    congr 1 <;> exact hpr i
  have hcent (X : 𝔨) := phaseGenerator_centralizer_eq_span_of_complexification
    (fun i ↦ rootCompactGenerator (β i) (typeCCompactCoordinatePhase_zero i)) e he X
  have hk := ker_le_lifted_rotationSubgroup_of_cartan_fixed C.proj hloc.contMDiff hC
    C.surjective hqD p hp hpD θ hθ hfix ρ hρ hρD r hr hr0 hradd (2 * Real.pi)
    (by positivity) hperiod hcomm (fun X ↦ by simpa only [hZ] using hcent X)
  have hle : Subgroup.closure (Set.range fun it : J × ℝ ↦ r it.1 it.2) ≤ T.range :=
    (Subgroup.closure_le _).mpr (by
      rintro _ ⟨⟨i, t⟩, rfl⟩
      exact ⟨Multiplicative.ofAdd (Pi.single i t), rfl⟩)
  obtain ⟨t, ht⟩ := hle (hk C.proj_z)
  exact C.z_ne_one (ht.symm.trans (typeC_phaseLift_eq_one_of_fullTurn_eq_one J C.proj T hTp
    hperiod t ((congrArg C.proj ht).trans C.proj_z)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- A connected double cover of the compact symplectic group with
nontrivial full-turn monodromy on each coordinate is the determinant
pullback. The ambient Lie data give the compact Cartan conjugacy and
the complexification identifies the phase generators.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem exists_typeC_compactDeterminantCover_equiv
    [FiniteDimensional ℝ 𝔤] [LieAlgebra.IsSemisimple ℝ 𝔤]
    (p : K →* G) (hp : ContMDiff IK IG ∞ p)
    (hpD : Function.Injective (LieGroups.homLieDifferential (I := IK) (J := IG) p))
    (θ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (hθ : IsCartanInvolution θ)
    (hfix : ∀ X : 𝔨, θ (LieGroups.homLieDifferential (I := IK) (J := IG) p X) =
      LieGroups.homLieDifferential (I := IK) (J := IG) p X)
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ)
    (hρD : Function.Injective (LieGroups.homLieDifferential (I := IG) (J := 𝓘(ℝ, A)) ρ))
    (hβ : ∀ i : J, ContMDiff 𝓘(ℝ, ℝ) IK ∞ (β i))
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ Matrix J J ℂ)
    (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ]
      rootCompactGenerator (β i) (typeCCompactCoordinatePhase_zero i)) = Matrix.single i i 1)
    (C : AlgebraicDoubleCover K U) (hC : IsCoveringMap (C.proj : U → K))
    (F : Multiplicative (J → ℝ) →* U)
    (hF : Continuous (fun t : J → ℝ ↦ F (Multiplicative.ofAdd t)))
    (hFp : C.proj.comp F = typeCCompactPhases)
    (hFfull : ∀ i, F (Multiplicative.ofAdd (Pi.single i (2 * Real.pi))) = C.z) :
    ∃ g : U ≃ₜ* SymplecticCompactDeterminantCover J,
      (∀ x, (symplecticCompactDeterminantCover J).proj (g x) = C.proj x) ∧
      g C.z = (symplecticCompactDeterminantCover J).z := by
  classical
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup IK ∞
  let : PathConnectedSpace K := pathConnectedSpace_symplecticOrthogonalSubgroup
  let : LocallyPathConnectedSpace K := ChartedSpace.locallyPathConnectedSpace V K
  let D := symplecticCompactDeterminantCover J
  let hD := isTopologicalDoubleCover_symplecticCompactDeterminantCover J
  let : PathConnectedSpace (SymplecticCompactDeterminantCover J) :=
    pathConnectedSpace_symplecticCompactDeterminantCover J
  let Q := DoubleCoverDifference.cover C D
  let hQ := DoubleCoverDifference.isCoveringMap_cover C D hC hD
  have hdis : ¬ PathConnectedSpace (DoubleCoverDifference.Carrier C D) := by
    intro hconn
    let := hconn
    let L := symplecticCompactDeterminantCoverPhases J
    let j : Multiplicative (J → ℝ) →* DoubleCoverDifference.fiberProduct C D :=
      (F.prod L).codRestrict _ (fun t ↦
        (DoubleCoverDifference.mem_fiberProduct C D _).mpr (DFunLike.congr_fun hFp t))
    let T' := (DoubleCoverDifference.quotientHom C D).comp j
    have hT' : Continuous (fun t : J → ℝ ↦ T' (Multiplicative.ofAdd t)) :=
      QuotientGroup.continuous_mk.comp
        ((hF.prodMk (continuous_symplecticCompactDeterminantCoverPhases J)).subtype_mk _)
    have hT'p : Q.proj.comp T' = typeCCompactPhases :=
      MonoidHom.ext fun t ↦ DFunLike.congr_fun hFp t
    have hperiod (i : J) : T' (Multiplicative.ofAdd (Pi.single i (2 * Real.pi))) = 1 := by
      apply (QuotientGroup.eq_one_iff _).mpr
      right
      apply Subtype.ext
      exact Prod.ext (hFfull i) (symplecticCompactDeterminantCoverPhases_fullTurn J i)
    exact no_periodic_phaseLift_of_connected p hp hpD θ hθ hfix ρ hρ hρD hβ e he
      Q hQ T' hT' hT'p hperiod
  obtain ⟨g, hg⟩ := DoubleCoverDifference.exists_equiv_of_not_pathConnected C D hC hD hdis
  refine ⟨g, hg, ?_⟩
  exact ((D.kernel_iff _).mp ((hg _).trans C.proj_z)).resolve_left
    (fun h ↦ C.z_ne_one (g.injective (h.trans g.map_one.symm)))

end Comparison

end Langlands.RealCoveringGroups
