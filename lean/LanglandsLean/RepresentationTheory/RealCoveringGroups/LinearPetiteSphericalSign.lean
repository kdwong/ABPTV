import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylSign
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalMultiplicityDualInvariants
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTypeSets
import Mathlib.RepresentationTheory.Maschke

/-! # The rank-two sign criterion for spherical compact multiplicities -/

noncomputable section

open RootPairing Module Representation
open scoped ContDiff Manifold MonoidAlgebra

namespace Langlands.RealCoveringGroups

section Dual

variable {ι M L V : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup L] [Module ℝ L] (P : RootPairing ι ℝ M L)
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- A sign constituent in the contragredient restriction to a finite
two-reflection subgroup gives a simultaneous negative vector in the
original restriction.

Blueprint: unitary_shimura.linear_petite_spherical_sign
-/
theorem containsRootPairSign_of_dual_of_finite
    (ρ : Representation ℂ P.weylGroup V) (i j : ι)
    [Finite (rootPairWeylSubgroup P i j)] (h : ContainsRootPairSign P ρ.dual i j) :
    ContainsRootPairSign P ρ i j := by
  let H := rootPairWeylSubgroup P i j
  let χ := (weylSignRepresentation P).comp H.subtype
  let τ := Representation.dual ρ |>.comp H.subtype
  obtain ⟨f, hf⟩ := h
  let F := IntertwiningMap.equivLinearMapAsModule χ τ f
  have hF : Function.Injective F := hf
  let : NeZero (Nat.card H : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨G, hG⟩ := MonoidAlgebra.exists_leftInverse_of_injective F
    (LinearMap.ker_eq_bot.mpr hF)
  let g := (IntertwiningMap.equivLinearMapAsModule τ χ).symm G
  have hgf (z : ℂ) : g (f z) = z := DFunLike.congr_fun hG z
  let v := (Module.evalEquiv ℂ V).symm g.toLinearMap
  have hv (ℓ : Module.Dual ℂ V) : ℓ v = g ℓ :=
    DFunLike.congr_fun ((Module.evalEquiv ℂ V).apply_symm_apply g.toLinearMap) ℓ
  have hv₀ : v ≠ 0 := by
    intro h
    have he := hv (f 1)
    rw [h, map_zero, hgf] at he
    exact zero_ne_one he
  have he (k : ι) (hk : weylGroup.ofIdx P k ∈ H) : ρ (weylGroup.ofIdx P k) v = -v := by
    apply (Module.evalEquiv ℂ V).injective
    apply LinearMap.ext
    intro ℓ
    change ℓ (ρ (weylGroup.ofIdx P k) v) = ℓ (-v)
    have hh := g.isIntertwining τ χ ⟨weylGroup.ofIdx P k, hk⟩ ℓ
    change g (ρ.dual (weylGroup.ofIdx P k) ℓ) =
      weylSignRepresentation P (weylGroup.ofIdx P k) (g ℓ) at hh
    rw [weylSignRepresentation_ofIdx_apply, ← hv (ρ.dual (weylGroup.ofIdx P k) ℓ),
      ← hv ℓ, Representation.dual_apply, weylGroup.ofIdx_inv_eq] at hh
    rw [map_neg]
    exact hh
  exact (containsRootPairSign_iff_exists_negative_eigenvector P ρ i j).mpr
    ⟨v, hv₀, he i (Subgroup.subset_closure (by simp)),
      he j (Subgroup.subset_closure (by simp))⟩

end Dual

section Spherical

variable {ι M L G V E H : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup L] [Module ℝ L] (P : RootPairing ι ℝ M L) [Finite P.weylGroup]
  [Group G] (A K : Subgroup G)
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

set_option quotPrecheck false in
local notation "N" => (show Subgroup G from K ⊓ Subgroup.normalizer (A : Set G))
local notation "D" => A.subgroupOf N
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ K)
local notation "sph[" ρ "]" =>
  compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A K)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Exclusion of common negative eigenvectors for two compact reflection
representatives implies exclusion of sign from the corresponding spherical
Weyl multiplicity.

Blueprint: unitary_shimura.linear_petite_spherical_sign
-/
theorem not_containsRootPairSign_spherical_of_quarter_exclusion
    (ρ : Representation ℂ K V) [Fintype ↥D] [Invertible (Fintype.card ↥D : ℂ)]
    (e : (↥N ⧸ D) ≃* P.weylGroup) (i j : ι) (q r : N)
    (hq : e (QuotientGroup.mk q) = weylGroup.ofIdx P i)
    (hr : e (QuotientGroup.mk r) = weylGroup.ofIdx P j)
    (hexcl : ∀ v, ρ (iN q) v = -v → ρ (iN r) v = -v → v = 0) :
    ¬ ContainsRootPairSign P ((sph[ρ]).comp e.symm.toMonoidHom) i j := by
  let σ := (compactNormalizerTypeRestriction A K ρ).quotientToInvariants D
  let τ : Representation ℂ P.weylGroup _ := σ.comp e.symm.toMonoidHom
  let F := sphericalCompactMultiplicityEquivDualInvariants A K ρ
  have hdual : Representation.dual τ = σ.dual.comp e.symm.toMonoidHom := by
    apply DFunLike.ext
    intro w
    rw [Representation.dual_apply]
    change Module.Dual.transpose (σ (e.symm w⁻¹)) = σ.dual (e.symm w)
    rw [Representation.dual_apply, map_inv]
  intro h
  obtain ⟨f, hf, hfi, hfj⟩ := (containsRootPairSign_iff_exists_negative_eigenvector P _ i j).mp h
  have hinter (w : P.weylGroup) :
      F ((sph[ρ]) (e.symm w) f) = τ.dual w (F f) := by
    rw [hdual]
    exact F.toIntertwiningMap.isIntertwining _ _ (e.symm w) f
  have hv (w : P.weylGroup) (hw : (sph[ρ]) (e.symm w) f = -f) :
      τ.dual w (F f) = -(F f) := by rw [← hinter, hw, map_neg]
  have h' : ContainsRootPairSign P τ.dual i j :=
    (containsRootPairSign_iff_exists_negative_eigenvector P τ.dual i j).mpr
      ⟨F f, fun h₀ ↦ hf (F.injective (h₀.trans F.map_zero.symm)), hv _ hfi, hv _ hfj⟩
  obtain ⟨v, hv₀, hvi, hvj⟩ := (containsRootPairSign_iff_exists_negative_eigenvector P τ i j).mp
    (containsRootPairSign_of_dual_of_finite P τ i j h')
  have hqi : e.symm (weylGroup.ofIdx P i) = QuotientGroup.mk q := by rw [← hq, e.symm_apply_apply]
  have hrj : e.symm (weylGroup.ofIdx P j) = QuotientGroup.mk r := by rw [← hr, e.symm_apply_apply]
  change σ (e.symm (weylGroup.ofIdx P i)) v = -v at hvi
  change σ (e.symm (weylGroup.ofIdx P j)) v = -v at hvj
  rw [hqi] at hvi
  rw [hrj] at hvj
  have hzero := hexcl v.val (congrArg Subtype.val hvi) (congrArg Subtype.val hvj)
  exact hv₀ (Subtype.ext hzero)

end Spherical


section Constituents

variable {ι M L G E H : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup L] [Module ℝ L] (P : RootPairing ι ℝ M L)
  [Fintype ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [Finite P.weylGroup]
  [Group G] (A K : Subgroup G)
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace ↥K] [ChartedSpace H ↥K] [LieGroup I ∞ ↥K]
  [CompactSpace ↥K]

set_option quotPrecheck false in
local notation "N" => (show Subgroup G from K ⊓ Subgroup.normalizer (A : Set G))
local notation "D" => A.subgroupOf N
local notation "W" => ↥N ⧸ D
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ K)
set_option quotPrecheck false in
local notation "δ" => Representation.trivial ℂ ↥(A ⊓ K) ℂ
local notation "sph[" ρ "]" =>
  compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A K)

local instance linearPetiteSphericalSignRealModule (μ : FDRep ℂ K) : Module ℝ μ :=
  Module.restrictScalars ℝ ℂ μ
local instance linearPetiteSphericalSignScalarTower (μ : FDRep ℂ K) : IsScalarTower ℝ ℂ μ :=
  IsScalarTower.restrictScalars ℝ ℂ μ

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a root system without embedded $G_2$, the periodic compact rotations
which exclude simultaneous negative quarter eigenvectors imply that every
irreducible spherical petite constituent is petite as a Weyl representation.

Blueprint: unitary_shimura.linear_petite_spherical_sign
-/
theorem isPetiteWeylRepresentation_of_mem_sphericalPetite_of_simple_quarter_exclusion
    [Fintype ↥D] [Invertible (Fintype.card ↥D : ℂ)] [IsEmpty P.EmbeddedG2]
    (b : P.Base) (e : W ≃* P.weylGroup)
    (γ : ι → ℝ → K) (h0 : ∀ i, γ i 0 = 1)
    (q : b.support → N) (hq : ∀ i : b.support, iN (q i) = γ i (Real.pi / 2))
    (he : ∀ i : b.support, e (QuotientGroup.mk (q i)) = weylGroup.ofIdx P i)
    (hexcl : ∀ i ∈ b.support, ∀ j ∈ b.support, AreAdjacentRoots P i j →
      ∀ (μ : FDRep ℂ K)
        (hμ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ μ) μ.ρ),
        HasRepresentationLevelAtMost _ μ.ρ hμ
          (fun k ↦ rootCompactGenerator (I := I) (γ k) (h0 k)) 2 →
        ∀ v, μ.ρ (γ i (Real.pi / 2)) v = -v → μ.ρ (γ j (Real.pi / 2)) v = -v → v = 0)
    (σ : FDRep ℂ W) (hσ : Representation.IsIrreducible σ.ρ)
    (hmem : weylTypeMk A K σ hσ ∈ petiteWeylConstituents A K
      (fun i ↦ rootCompactGenerator (I := I) (γ i) (h0 i)) δ
      (trivial_comp_cartan_inclusion A K)) :
    IsPetiteWeylRepresentation P b (σ.ρ.comp e.symm.toMonoidHom) := by
  let Z (i : ι) := rootCompactGenerator (I := I) (γ i) (h0 i)
  obtain ⟨μ, hμ, hμi, hpet, f, hf⟩ := (weylTypeMk_mem_petiteWeylConstituents_iff A K Z δ
    (trivial_comp_cartan_inclusion A K) σ hσ).mp hmem
  have hl : HasRepresentationLevelAtMost _ μ.ρ hμ Z 2 :=
    (hasCompactTypeLevelAtMost_mk Z 2 μ hμ hμi).mp
      ((compactTypeMk_mem_petiteCompactTypes_iff A K Z δ μ hμ hμi).mp hpet).1
  refine ⟨?_, fun S ↦ isEmptyElim S⟩
  intro i hi j hj hij hsign
  have hpair (v : μ) (hvi : μ.ρ (iN (q ⟨i, hi⟩)) v = -v)
      (hvj : μ.ρ (iN (q ⟨j, hj⟩)) v = -v) :
      v = 0 := by
    rw [hq ⟨i, hi⟩] at hvi
    rw [hq ⟨j, hj⟩] at hvj
    exact hexcl i hi j hj hij μ hμ hl v hvi hvj
  apply not_containsRootPairSign_spherical_of_quarter_exclusion P A K μ.ρ e i j
    (q ⟨i, hi⟩) (q ⟨j, hj⟩) (he ⟨i, hi⟩) (he ⟨j, hj⟩) hpair
  obtain ⟨v, hv, hvi, hvj⟩ := (containsRootPairSign_iff_exists_negative_eigenvector P _ i j).mp hsign
  apply (containsRootPairSign_iff_exists_negative_eigenvector P _ i j).mpr
  refine ⟨f v, fun h ↦ hv (hf (h.trans f.map_zero.symm)), ?_, ?_⟩
  · change σ.ρ (e.symm (weylGroup.ofIdx P i)) v = -v at hvi
    change sph[μ.ρ] (e.symm (weylGroup.ofIdx P i)) (f v) = -f v
    rw [← f.isIntertwining σ.ρ sph[μ.ρ], hvi, map_neg]
  · change σ.ρ (e.symm (weylGroup.ofIdx P j)) v = -v at hvj
    change sph[μ.ρ] (e.symm (weylGroup.ofIdx P j)) (f v) = -f v
    rw [← f.isIntertwining σ.ρ sph[μ.ρ], hvj, map_neg]

/-- If the reflection comparison is given on every root, its restriction
to the simple roots suffices for the same conclusion.

Blueprint: unitary_shimura.linear_petite_spherical_sign
-/
theorem isPetiteWeylRepresentation_of_mem_sphericalPetite_of_quarter_exclusion
    [Fintype ↥D] [Invertible (Fintype.card ↥D : ℂ)] [IsEmpty P.EmbeddedG2]
    (b : P.Base) (e : W ≃* P.weylGroup)
    (γ : ι → ℝ → K) (h0 : ∀ i, γ i 0 = 1)
    (q : ι → N) (hq : ∀ i, iN (q i) = γ i (Real.pi / 2))
    (he : ∀ i, e (QuotientGroup.mk (q i)) = weylGroup.ofIdx P i)
    (hexcl : ∀ i ∈ b.support, ∀ j ∈ b.support, AreAdjacentRoots P i j →
      ∀ (μ : FDRep ℂ K)
        (hμ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ μ) μ.ρ),
        HasRepresentationLevelAtMost _ μ.ρ hμ
          (fun k ↦ rootCompactGenerator (I := I) (γ k) (h0 k)) 2 →
        ∀ v, μ.ρ (γ i (Real.pi / 2)) v = -v → μ.ρ (γ j (Real.pi / 2)) v = -v → v = 0)
    (σ : FDRep ℂ W) (hσ : Representation.IsIrreducible σ.ρ)
    (hmem : weylTypeMk A K σ hσ ∈ petiteWeylConstituents A K
      (fun i ↦ rootCompactGenerator (I := I) (γ i) (h0 i)) δ
      (trivial_comp_cartan_inclusion A K)) :
    IsPetiteWeylRepresentation P b (σ.ρ.comp e.symm.toMonoidHom) :=
  isPetiteWeylRepresentation_of_mem_sphericalPetite_of_simple_quarter_exclusion P A K b e γ h0
    (fun i ↦ q i) (fun i ↦ hq i) (fun i ↦ he i) hexcl σ hσ hmem

end Constituents

end Langlands.RealCoveringGroups
