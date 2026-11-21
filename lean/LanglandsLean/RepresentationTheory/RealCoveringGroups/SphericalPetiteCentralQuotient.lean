import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCentralQuotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteMultiplicityTransfer

/-! # Invariance of the spherical petite classification under central quotients -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance (priority := 25) petiteCentralQuotientRealModule
    (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance (priority := 25) petiteCentralQuotientScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

variable {G G' E H E' H' ι Rts X Y : Type*} [Group G] [Group G']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [Fintype Rts] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing Rts ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  (A K : Subgroup G) (A' K' : Subgroup G')
  [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K] [CompactSpace K]
  [TopologicalSpace K'] [ChartedSpace H' K'] [LieGroup J ∞ K'] [CompactSpace K']

local notation "M[" A "," K "]" => (A ⊓ K)
local notation "N[" A "," K "]" => (K ⊓ Subgroup.normalizer (A : Set _))
local notation "D[" A "," K "]" => Subgroup.subgroupOf A (N[A, K])
set_option quotPrecheck false in
local notation "W[" A "," K "]" => (↥(N[A, K]) ⧸ D[A, K])
local notation "iM[" A "," K "]" => Subgroup.inclusion (inf_le_right : M[A, K] ≤ K)
local notation "iN[" A "," K "]" => Subgroup.inclusion (inf_le_left : N[A, K] ≤ K)
local notation "tr[" A "," K "]" => Representation.trivial ℂ ↥(M[A, K]) ℂ
local notation "sph[" A "," K "," ρ "]" =>
  compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A K)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- A surjective central local diffeomorphism with kernel in the Cartan
intersection preserves and reflects both spherical petite assertions.
The two Weyl identifications are related by the induced quotient isomorphism.

Blueprint: unitary_shimura.spherical_central_quotient
-/
theorem sphericalPetiteClassification_iff_of_central_localDiffeomorph
    (p : K →* K') (hp : Function.Surjective p) (hd : IsLocalDiffeomorph I J ∞ p)
    (hc : p.ker ≤ Subgroup.center ↥K) (hk : p.ker ≤ (iM[A, K]).range)
    (m : ↥(M[A, K]) →* ↥(M[A', K'])) (hm : Function.Surjective m)
    (hM : ∀ x, p (iM[A, K] x) = iM[A', K'] (m x))
    (n : ↥(N[A, K]) →* ↥(N[A', K'])) (q : W[A, K] ≃* W[A', K'])
    (hN : ∀ x, p (iN[A, K] x) = iN[A', K'] (n x))
    (hW : ∀ x : ↥(N[A, K]), q (QuotientGroup.mk x) = QuotientGroup.mk (n x))
    (Z : ι → GroupLieAlgebra I K) (w : W[A, K] ≃* P.weylGroup) :
    let Z' := fun a ↦ LieGroups.homLieDifferential (I := I) (J := J) p (Z a)
    SphericalPetiteClassification P b A K Z w ↔
      SphericalPetiteClassification P b A' K' Z' (q.symm.trans w) := by
  intro Z'
  have pullback (τ : FDRep ℂ K') (ht : IsSmoothFiniteRepresentation (I := J) inferInstance τ.ρ)
      (hti : IsIrreducible τ.ρ) (hpet : compactTypeMk τ ht hti ∈ petiteCompactTypes A' K' Z' tr[A', K']) :
      ∃ (υ : FDRep ℂ K) (hu : IsSmoothFiniteRepresentation (I := I) inferInstance υ.ρ)
        (hui : IsIrreducible υ.ρ), compactTypeMk υ hu hui ∈ petiteCompactTypes A K Z tr[A, K] ∧
        Nonempty (Representation.Equiv ((sph[A', K', τ.ρ]).comp q.toMonoidHom) sph[A, K, υ.ρ]) := by
    let υ : FDRep ℂ K := FDRep.of (τ.ρ.comp p)
    have hu : IsSmoothFiniteRepresentation (I := I) inferInstance υ.ρ := ht.comp p hd.contMDiff
    have hui : IsIrreducible υ.ρ := (irreducible_comp_surjective_iff p hp τ.ρ).mpr hti
    have hmult := sphericalCompactMultiplicityEquiv_of_surjectiveCartan A K A' K'
      p m hm hM n q.toMonoidHom hN hW τ.ρ
    refine ⟨υ, hu, hui, ?_, ⟨hmult.symm⟩⟩
    obtain ⟨hlevel, j, hj⟩ := (compactTypeMk_mem_petiteCompactTypes_iff A' K' Z' tr[A', K']
      τ ht hti).mp hpet
    have hlevel' := (hasCompactTypeLevelAtMost_mk Z' 2 τ ht hti).mp hlevel
    obtain ⟨_, hlevelEq⟩ := exists_smooth_descend_level_iff_of_localDiffeomorph p hp hd
      (inferInstance : Module.Finite ℂ τ) τ.ρ hu Z 2
    let j' : IntertwiningMap tr[A, K] (υ.ρ.comp iM[A, K]) :=
      ⟨j.toLinearMap, fun x ↦ by
        change j.toLinearMap.comp 1 = (τ.ρ (p (iM[A, K] x))).comp j.toLinearMap
        rw [hM x]
        exact j.isIntertwining' (m x)⟩
    exact (compactTypeMk_mem_petiteCompactTypes_iff A K Z tr[A, K] υ hu hui).mpr
      ⟨(hasCompactTypeLevelAtMost_mk Z 2 υ hu hui).mpr (hlevelEq.mpr hlevel'), j', hj⟩
  have descend (υ : FDRep ℂ K) (hu : IsSmoothFiniteRepresentation (I := I) inferInstance υ.ρ)
      (hui : IsIrreducible υ.ρ) (hpet : compactTypeMk υ hu hui ∈ petiteCompactTypes A K Z tr[A, K]) :
      ∃ (τ : FDRep ℂ K') (ht : IsSmoothFiniteRepresentation (I := J) inferInstance τ.ρ)
        (hti : IsIrreducible τ.ρ), compactTypeMk τ ht hti ∈ petiteCompactTypes A' K' Z' tr[A', K'] ∧
        Nonempty (Representation.Equiv ((sph[A', K', τ.ρ]).comp q.toMonoidHom) sph[A, K, υ.ρ]) := by
    let : IsIrreducible υ.ρ := hui
    obtain ⟨hlevel, j, hj⟩ := (compactTypeMk_mem_petiteCompactTypes_iff A K Z tr[A, K] υ hu hui).mp hpet
    have hlevel' := (hasCompactTypeLevelAtMost_mk Z 2 υ hu hui).mp hlevel
    have hv : j 1 ≠ 0 := fun hz ↦ one_ne_zero (hj (hz.trans (map_zero j).symm))
    have hfix (x : ↥(M[A, K])) : υ.ρ (iM[A, K] x) (j 1) = j 1 :=
      (j.isIntertwining _ _ x (1 : ℂ)).symm
    obtain ⟨σ, ht, hti, he, _, hlevelσ, ⟨hmult⟩⟩ :=
      exists_sphericalCompact_descend_of_central_localDiffeomorph A K A' K' p hp hd hc hk
        m hm hM n q hN hW (inferInstance : Module.Finite ℂ υ) υ.ρ hu Z 2 hlevel' (j 1) hv hfix
    let τ : FDRep ℂ K' := FDRep.of σ
    let j' : IntertwiningMap tr[A', K'] (σ.comp iM[A', K']) :=
      ⟨j.toLinearMap, fun y ↦ by
        obtain ⟨x, rfl⟩ := hm y
        change j.toLinearMap.comp 1 = (σ (iM[A', K'] (m x))).comp j.toLinearMap
        rw [← hM x, show σ (p (iM[A, K] x)) = υ.ρ (iM[A, K] x) from
          DFunLike.congr_fun he (iM[A, K] x)]
        exact j.isIntertwining' x⟩
    exact ⟨τ, ht, hti, (compactTypeMk_mem_petiteCompactTypes_iff A' K' Z' tr[A', K'] τ ht hti).mpr
      ⟨(hasCompactTypeLevelAtMost_mk Z' 2 τ ht hti).mpr hlevelσ, j', hj⟩, ⟨hmult.symm⟩⟩
  have reverseEquiv (τ : FDRep ℂ K') (υ : FDRep ℂ K)
      (e : Representation.Equiv ((sph[A', K', τ.ρ]).comp q.toMonoidHom) sph[A, K, υ.ρ]) :
      Representation.Equiv ((sph[A, K, υ.ρ]).comp q.symm.toMonoidHom) sph[A', K', τ.ρ] := by
    refine Representation.Equiv.mk e.symm.toLinearEquiv (fun x ↦ ?_)
    have hx := e.symm.isIntertwining' (q.symm x)
    change _ = ((sph[A', K', τ.ρ]) (q (q.symm x))).comp e.symm.toLinearEquiv.toLinearMap at hx
    rwa [q.apply_symm_apply] at hx
  constructor
  · intro h
    exact sphericalPetite_iff_and_individual_of_multiplicityEquivalences P b A' K' A K Z' Z
      q w h pullback descend
  · intro h
    have hq : q.symm.symm.trans (q.symm.trans w) = w :=
      MulEquiv.ext fun x ↦ congrArg w (q.symm_apply_apply x)
    rw [← hq]
    refine sphericalPetite_iff_and_individual_of_multiplicityEquivalences P b A K A' K' Z Z'
      q.symm (q.symm.trans w) h ?_ ?_
    · intro υ hu hui hpet
      obtain ⟨τ, ht, hti, hp, ⟨e⟩⟩ := descend υ hu hui hpet
      exact ⟨τ, ht, hti, hp, ⟨reverseEquiv τ υ e⟩⟩
    · intro τ ht hti hpet
      obtain ⟨υ, hu, hui, hp, ⟨e⟩⟩ := pullback τ ht hti hpet
      exact ⟨υ, hu, hui, hp, ⟨reverseEquiv τ υ e⟩⟩

end Langlands.RealCoveringGroups
