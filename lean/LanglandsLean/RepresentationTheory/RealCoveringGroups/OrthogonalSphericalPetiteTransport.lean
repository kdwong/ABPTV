import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSphericalMultiplicityTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactWeylPetiteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTypeSets
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalMultiplicityDualInvariants

/-! # Transport of the spherical petite classification along the orthogonal compact projection -/

noncomputable section

open Matrix Representation RootPairing
open scoped ContDiff Manifold MonoidAlgebra

namespace Langlands.RealCoveringGroups

variable {G W T J E E₀ H H₀ η ι M C : Type*} [Group G] [Group W]
  [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  {I : ModelWithCorners ℝ E H} {I₀ : ModelWithCorners ℝ E₀ H₀}
  [Fintype ι] [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup C] [Module ℝ C]
  (P : RootPairing ι ℝ M C) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  (A K : Subgroup G) [TopologicalSpace ↥K] [ChartedSpace H ↥K]
  [LieGroup I ∞ ↥K] [CompactSpace ↥K] [Finite ↥(A ⊓ K)]

local notation "SO[" i "]" => (Matrix.specialOrthogonalGroup i ℝ : Type _)

variable [TopologicalSpace (SO[T] × SO[J])] [ChartedSpace H₀ (SO[T] × SO[J])]
  [LieGroup I₀ ∞ (SO[T] × SO[J])]

local instance (priority := 25) orthogonalTransportRealModule
    (X : Type*) [AddCommGroup X] [Module ℂ X] : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X

local instance (priority := 25) orthogonalTransportScalarTower
    (X : Type*) [AddCommGroup X] [Module ℂ X] : IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X

local notation "L" => (K ⊓ Subgroup.normalizer A)
set_option quotPrecheck false in
local notation "Q" => (↥L ⧸ A.subgroupOf L)
set_option quotPrecheck false in
local notation "δ" => Representation.trivial ℂ ↥(A ⊓ K) ℂ
local notation "hδ" => trivial_comp_cartan_inclusion A K
local notation "Sph[" ρ "]" => compactMultiplicityRepresentation (μ := ρ) hδ
local notation "N[" e "]" => orthogonalProductSplitNormalizer e

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The orthogonal matrix comparison transports the spherical classification
and the individual full multiplicity assertion to the original compact
subgroup. The quotient comparison is specified on every representative.

Blueprint: unitary_shimura.orthogonal_compact_spherical_classification
-/
theorem exists_orthogonalSphericalPetite_eq_and_individual_of_comparison
    (e : J ↪ T) (f : G →* (Matrix (T ⊕ J) (T ⊕ J) ℝ)ˣ)
    (hmem : ∀ x : G, x ∈ A ↔
      (f x : Matrix (T ⊕ J) (T ⊕ J) ℝ) ∈ orthogonalSplitCartanMatrices e)
    (hdir : ∀ t : J → ℝ, ∃ a : A,
      (f a.val : Matrix (T ⊕ J) (T ⊕ J) ℝ).toBlocks₁₂ = orthogonalProductSplitDiagonal e t)
    (c : K →* (SO[T] × SO[J])) (hc : Function.Surjective c)
    (hd : IsLocalDiffeomorph I I₀ ∞ c) (hcentral : c.ker ≤ Subgroup.center ↥K)
    (hblock : ∀ k : K, (f k.val : Matrix (T ⊕ J) (T ⊕ J) ℝ) = orthogonalProductBlockMatrix (c k))
    (w : N[e] →* W)
    (hwker : ∀ n, w n = 1 ↔ orthogonalProductBlockMatrix n.val ∈ orthogonalSplitCartanMatrices e)
    (v : ↥(orthogonalProductSplitNormalizer e) ⧸ w.ker ≃* P.weylGroup)
    (Z : η → GroupLieAlgebra I K)
    (hforward : ∀ (τ : FDRep ℂ (SO[T] × SO[J]))
      (hτ : IsSmoothFiniteRepresentation (I := I₀) inferInstance τ.ρ),
      Representation.IsIrreducible τ.ρ → HasRepresentationLevelAtMost inferInstance τ.ρ hτ
        (fun i ↦ LieGroups.homLieDifferential (I := I) (J := I₀) c (Z i)) 2 →
      Nontrivial (NormalizerMultiplicity w.ker (τ.ρ.comp (N[e]).subtype)
        (Representation.trivial ℂ (N[e]) ℂ)) →
      Representation.IsIrreducible (normalizerMultiplicityRepresentation w.ker
        (τ.ρ.comp (N[e]).subtype) (Representation.trivial ℂ (N[e]) ℂ)) ∧
        IsPetiteWeylRepresentation P b ((normalizerMultiplicityRepresentation w.ker
          (τ.ρ.comp (N[e]).subtype) (Representation.trivial ℂ (N[e]) ℂ)).comp v.symm.toMonoidHom))
    (hreverse : ∀ (X : Type) [AddCommGroup X] [Module ℂ X]
      (ρ : Representation ℂ P.weylGroup X),
        Representation.IsIrreducible ρ → IsPetiteWeylRepresentation P b ρ →
        ∃ (τ : FDRep ℂ (SO[T] × SO[J]))
          (hτ : IsSmoothFiniteRepresentation (I := I₀) inferInstance τ.ρ),
          Representation.IsIrreducible τ.ρ ∧ HasRepresentationLevelAtMost inferInstance τ.ρ hτ
        (fun i ↦ LieGroups.homLieDifferential (I := I) (J := I₀) c (Z i)) 2 ∧
          Nonempty (Representation.Equiv (ρ.comp v.toMonoidHom)
            (normalizerMultiplicityRepresentation w.ker (τ.ρ.comp (N[e]).subtype)
              (Representation.trivial ℂ (N[e]) ℂ)))) :
    ∃ q : Q ≃* ↥(orthogonalProductSplitNormalizer e) ⧸ w.ker,
      (∀ (g : ↥L) (n : N[e]), c (Subgroup.inclusion inf_le_left g) = n.val →
        q (QuotientGroup.mk g) = QuotientGroup.mk n) ∧
      (∀ (σ : FDRep ℂ Q) (hσ : Representation.IsIrreducible σ.ρ),
        weylTypeMk A K σ hσ ∈ petiteWeylConstituents A K Z δ hδ ↔
          IsPetiteWeylRepresentation P b (σ.ρ.comp (q.trans v).symm.toMonoidHom)) ∧
      ∀ (μ : FDRep ℂ K) (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ.ρ)
        (hi : Representation.IsIrreducible μ.ρ),
        compactTypeMk μ hμ hi ∈ petiteCompactTypes A K Z δ →
        Representation.IsIrreducible Sph[μ.ρ] ∧
          IsPetiteWeylRepresentation P b ((Sph[μ.ρ]).comp (q.trans v).symm.toMonoidHom) := by
  classical
  obtain ⟨q, hq, hmult⟩ :=
    exists_orthogonalProductSphericalMultiplicityEquiv_all_of_preimage A K e f hmem hdir c hc
      hblock w hwker
  have hindividual (μ : FDRep ℂ K) (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ.ρ)
      (hi : Representation.IsIrreducible μ.ρ)
      (hp : compactTypeMk μ hμ hi ∈ petiteCompactTypes A K Z δ) :
      Representation.IsIrreducible Sph[μ.ρ] ∧
        IsPetiteWeylRepresentation P b ((Sph[μ.ρ]).comp (q.trans v).symm.toMonoidHom) := by
    let : Representation.IsIrreducible μ.ρ := hi
    obtain ⟨hl, j, hj⟩ := (compactTypeMk_mem_petiteCompactTypes_iff A K Z δ μ hμ hi).mp hp
    have hlevel := (hasCompactTypeLevelAtMost_mk Z 2 μ hμ hi).mp hl
    let ψ := μ.ρ.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K))
    have hn : j 1 ≠ 0 := fun h ↦ one_ne_zero (hj (h.trans (map_zero j).symm))
    have hfix (g : ↥(A ⊓ K)) : ψ g (j 1) = j 1 := (j.isIntertwining δ ψ g 1).symm
    let : Fintype ↥(A ⊓ K) := Fintype.ofFinite _
    let : Nontrivial (CompactMultiplicity A K δ μ.ρ) :=
      nontrivial_trivial_intertwiningMap_of_fixed ψ (j 1) hn hfix
    obtain ⟨_, _, ρ, hρ, hir, he, hlρ, _⟩ :=
      exists_orthogonalProductSphericalDescend_of_preimage A K e f hmem hdir c hc hd hcentral
        hblock w hwker (inferInstance : Module.Finite ℂ μ) μ.ρ hμ Z 2 hlevel (j 1) hn hfix
    let χ := normalizerMultiplicityRepresentation w.ker (ρ.comp (N[e]).subtype)
      (Representation.trivial ℂ (N[e]) ℂ)
    have hcomp : Nonempty (Representation.Equiv (χ.comp q.toMonoidHom) Sph[μ.ρ]) :=
      he ▸ hmult μ ρ
    obtain ⟨s⟩ := hcomp
    let τ : FDRep ℂ (SO[T] × SO[J]) := FDRep.of ρ
    have hnτ : Nontrivial (NormalizerMultiplicity w.ker (τ.ρ.comp (N[e]).subtype)
        (Representation.trivial ℂ (N[e]) ℂ)) := s.symm.injective.nontrivial
    obtain ⟨hirτ, hpτ⟩ := hforward τ hρ hir hlρ hnτ
    let : Representation.IsIrreducible (χ.comp q.toMonoidHom) :=
      (irreducible_comp_surjective_iff q.toMonoidHom q.surjective χ).mpr hirτ
    have heq : (χ.comp q.toMonoidHom).comp (q.trans v).symm.toMonoidHom =
        χ.comp v.symm.toMonoidHom := by
      apply MonoidHom.ext
      intro g
      change χ (q (q.symm (v.symm g))) = χ (v.symm g)
      rw [q.apply_symm_apply]
    have hp' : IsPetiteWeylRepresentation P b
        ((χ.comp q.toMonoidHom).comp (q.trans v).symm.toMonoidHom) := by
      rw [heq]
      exact hpτ
    exact ⟨irreducible_of_representationEquiv s.symm,
      petiteWeyl_of_equiv_pullback P b s.symm (q.trans v).symm.toMonoidHom hp'⟩
  refine ⟨q, hq, fun σ hσ ↦ ?_, hindividual⟩
  let : Representation.IsIrreducible σ.ρ := hσ
  let : Nontrivial σ := IsSimpleModule.nontrivial (MonoidAlgebra ℂ Q) (Representation.asModule σ.ρ)
  constructor
  · intro h
    obtain ⟨μ, hμ, hμi, hp, j, hj⟩ :=
      (weylTypeMk_mem_petiteWeylConstituents_iff A K Z δ hδ σ hσ).mp h
    obtain ⟨hi, hpet⟩ := hindividual μ hμ hμi hp
    let : Representation.IsIrreducible Sph[μ.ρ] := hi
    have hn : j ≠ 0 := by
      intro hz
      obtain ⟨x, hx⟩ := exists_ne (0 : σ)
      apply hx (hj ?_)
      simp [hz]
    have hs := (Representation.IsIrreducible.surjective_or_eq_zero j).resolve_right hn
    exact petiteWeyl_of_equiv_pullback P b (j.ofBijective ⟨hj, hs⟩)
      (q.trans v).symm.toMonoidHom hpet
  · intro h
    let ρ := σ.ρ.comp (q.trans v).symm.toMonoidHom
    have hiρ : Representation.IsIrreducible ρ :=
      (irreducible_comp_surjective_iff (q.trans v).symm.toMonoidHom
        (q.trans v).symm.surjective σ.ρ).mpr hσ
    obtain ⟨τ, hτ, hi, hl, ⟨s⟩⟩ := hreverse σ ρ hiρ h
    let μ : FDRep ℂ K := FDRep.of (τ.ρ.comp c)
    have hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ.ρ := hτ.comp c hd.contMDiff
    have hiμ : Representation.IsIrreducible μ.ρ := (irreducible_comp_surjective_iff c hc τ.ρ).mpr hi
    obtain ⟨_, hlev⟩ :=
      exists_smooth_descend_level_iff_of_localDiffeomorph c hc hd inferInstance τ.ρ hμ Z 2
    obtain ⟨t⟩ := hmult τ τ.ρ
    let χ := normalizerMultiplicityRepresentation w.ker (τ.ρ.comp (N[e]).subtype)
      (Representation.trivial ℂ (N[e]) ℂ)
    let j₀ : IntertwiningMap σ.ρ (χ.comp q.toMonoidHom) :=
      { toLinearMap := s.toLinearMap
        isIntertwining' := fun g ↦ by
          have hs := s.isIntertwining' (q g)
          change s.toLinearMap.comp (σ.ρ (q.symm (v.symm (v (q g))))) =
            (χ (q g)).comp s.toLinearMap at hs
          rw [v.symm_apply_apply, q.symm_apply_apply] at hs
          exact hs }
    let j := t.toIntertwiningMap.comp j₀
    have hj : Function.Injective j := t.injective.comp s.injective
    obtain ⟨x, hx⟩ := exists_ne (0 : σ)
    have hfx : j x ≠ 0 := fun hz ↦ hx (hj (hz.trans (map_zero j).symm))
    let : Fintype ↥(A ⊓ K) := Fintype.ofFinite _
    obtain ⟨k, hk⟩ := exists_trivial_intertwiner_of_invariant_functional ↥(A ⊓ K) _ (j x) hfx
    have hp : compactTypeMk μ hμ hiμ ∈ petiteCompactTypes A K Z δ :=
      (compactTypeMk_mem_petiteCompactTypes_iff A K Z δ μ hμ hiμ).mpr
        ⟨(hasCompactTypeLevelAtMost_mk Z 2 μ hμ hiμ).mpr (hlev.mpr hl), k, hk⟩
    exact (weylTypeMk_mem_petiteWeylConstituents_iff A K Z δ hδ σ hσ).mpr
      ⟨μ, hμ, hiμ, hp, j, hj⟩

end Langlands.RealCoveringGroups
