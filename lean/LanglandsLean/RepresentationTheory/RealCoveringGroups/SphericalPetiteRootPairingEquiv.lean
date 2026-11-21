import Compat.RootPairingBaseMap
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylSign
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteMultiplicityTransfer
import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport

/-! # Spherical petite classification under an isomorphism of root pairings -/

noncomputable section

open RootPairing
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {ι κ M N M' N' : Type*} [Fintype ι] [Fintype κ]
  [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N]
  [AddCommGroup M'] [Module ℝ M'] [FiniteDimensional ℝ M'] [AddCommGroup N'] [Module ℝ N']
  {P : RootPairing ι ℝ M N} {Q : RootPairing κ ℝ M' N'}
  [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic]
  [Q.IsRootSystem] [Q.IsReduced] [Q.IsCrystallographic]

private theorem pairing_indexEquiv (e : P.Equiv Q) (i j : ι) :
    Q.pairing (e.indexEquiv i) (e.indexEquiv j) = P.pairing i j := by
  have h := congrArg (fun f : Module.Dual ℝ M ↦ f (P.root i))
    (RootPairing.Hom.weight_coweight_transpose_apply P Q (Q.coroot (e.indexEquiv j)) e.toHom)
  change Q.toLinearMap (e.weightMap (P.root i)) (Q.coroot (e.indexEquiv j)) =
    P.toLinearMap (P.root i) (e.coweightMap (Q.coroot (e.indexEquiv j))) at h
  rw [RootPairing.Hom.root_weightMap_apply P Q i e.toHom,
    RootPairing.Hom.coroot_coweightMap_apply P Q (e.indexEquiv j) e.toHom,
    e.indexEquiv.symm_apply_apply] at h
  exact h

private theorem adjacent_indexEquiv_iff (e : P.Equiv Q) (i j : ι) :
    AreAdjacentRoots Q (e.indexEquiv i) (e.indexEquiv j) ↔ AreAdjacentRoots P i j := by
  let F := RootPairing.Equiv.weightEquiv P Q e
  have hr (k : ι) : F (P.root k) = Q.root (e.indexEquiv k) :=
    RootPairing.Hom.root_weightMap_apply P Q k e.toHom
  have hv : F.toLinearMap ∘ ![P.root i, P.root j] =
      ![Q.root (e.indexEquiv i), Q.root (e.indexEquiv j)] := by
    funext k
    fin_cases k
    · exact hr i
    · exact hr j
  rw [AreAdjacentRoots, AreAdjacentRoots, ← hv,
    F.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr F.injective),
    pairing_indexEquiv e]

private def mapEmbeddedG2 (e : P.Equiv Q) (S : P.EmbeddedG2) : Q.EmbeddedG2 where
  long := e.indexEquiv S.long
  short := e.indexEquiv S.short
  pairingIn_long_short := by
    have h : Q.pairingIn ℤ (e.indexEquiv S.long) (e.indexEquiv S.short) =
        P.pairingIn ℤ S.long S.short := by
      apply FaithfulSMul.algebraMap_injective ℤ ℝ
      simpa only [RootPairing.algebraMap_pairingIn] using pairing_indexEquiv e S.long S.short
    exact h.trans S.pairingIn_long_short

/-- An isomorphism of root pairings preserves the absence of an embedded $G_2$.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem isEmpty_embeddedG2_of_rootPairingEquiv (e : P.Equiv Q) [IsEmpty P.EmbeddedG2] :
    IsEmpty Q.EmbeddedG2 :=
  ⟨fun S ↦ isEmptyElim (mapEmbeddedG2 (RootPairing.Equiv.symm P Q e) S)⟩

private theorem longRoot_indexEquiv_iff (e : P.Equiv Q) (S : P.EmbeddedG2) (i : ι) :
    IsLongRootOfEmbeddedG2 Q (mapEmbeddedG2 e S) (e.indexEquiv i) ↔
      IsLongRootOfEmbeddedG2 P S i := by
  let F := RootPairing.Equiv.weightEquiv P Q e
  have hr (k : ι) : F (P.root k) = Q.root (e.indexEquiv k) :=
    RootPairing.Hom.root_weightMap_apply P Q k e.toHom
  letI : P.EmbeddedG2 := S
  letI : Q.EmbeddedG2 := mapEmbeddedG2 e S
  have hlong : Q.root (EmbeddedG2.long Q) = F (P.root (EmbeddedG2.long P)) :=
    (hr S.long).symm
  have hshort : Q.root (EmbeddedG2.short Q) = F (P.root (EmbeddedG2.short P)) :=
    (hr S.short).symm
  simp only [IsLongRootOfEmbeddedG2, EmbeddedG2.threeShortAddLongRoot_eq,
    EmbeddedG2.threeShortAddTwoLongRoot_eq, EmbeddedG2.shortRoot, EmbeddedG2.longRoot,
    hlong, hshort, ← hr i, ← map_smul F, ← map_add F, ← map_neg F,
    List.mem_cons, List.not_mem_nil, or_false, F.injective.eq_iff]

private theorem rootPairSign_indexEquiv_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : P.Equiv Q) (ρ : Representation ℂ Q.weylGroup V) (i j : ι) :
    ContainsRootPairSign Q ρ (e.indexEquiv i) (e.indexEquiv j) ↔
      ContainsRootPairSign P (ρ.comp e.weylGroupEquiv.toMonoidHom) i j := by
  simp only [containsRootPairSign_iff_exists_negative_eigenvector, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, e.weylGroupEquiv_ofIdx]

/-- Pullback under a root pairing isomorphism preserves both sign
exclusion conditions in the definition of a petite Weyl representation.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem isPetiteWeylRepresentation_iff_of_rootPairingEquiv
    {V : Type*} [AddCommGroup V] [Module ℂ V] (e : P.Equiv Q) (b : P.Base)
    (ρ : Representation ℂ Q.weylGroup V) :
    IsPetiteWeylRepresentation Q (b.map e) ρ ↔
      IsPetiteWeylRepresentation P b (ρ.comp e.weylGroupEquiv.toMonoidHom) := by
  classical
  have hmem (i : ι) : e.indexEquiv i ∈ (b.map e).support ↔ i ∈ b.support := by
    rw [RootPairing.Base.support_map_eq, Finset.mem_image]
    constructor
    · rintro ⟨k, hk, hki⟩
      exact e.indexEquiv.injective hki ▸ hk
    · exact fun hi ↦ ⟨i, hi, rfl⟩
  constructor
  · intro h
    constructor
    · intro i hi j hj ha hs
      exact h.1 _ ((hmem i).mpr hi) _ ((hmem j).mpr hj)
        ((adjacent_indexEquiv_iff e i j).mpr ha) ((rootPairSign_indexEquiv_iff e ρ i j).mpr hs)
    · intro S i j hi hj ha hs
      exact h.2 (mapEmbeddedG2 e S) _ _ ((longRoot_indexEquiv_iff e S i).mpr hi)
        ((longRoot_indexEquiv_iff e S j).mpr hj) ((adjacent_indexEquiv_iff e i j).mpr ha)
        ((rootPairSign_indexEquiv_iff e ρ i j).mpr hs)
  · intro h
    constructor
    · intro i hi j hj ha hs
      obtain ⟨i, rfl⟩ := e.indexEquiv.surjective i
      obtain ⟨j, rfl⟩ := e.indexEquiv.surjective j
      exact h.1 i ((hmem i).mp hi) j ((hmem j).mp hj)
        ((adjacent_indexEquiv_iff e i j).mp ha) ((rootPairSign_indexEquiv_iff e ρ i j).mp hs)
    · intro T i j hi hj ha hs
      obtain ⟨i, rfl⟩ := e.indexEquiv.surjective i
      obtain ⟨j, rfl⟩ := e.indexEquiv.surjective j
      let d := RootPairing.Equiv.symm P Q e
      let S := mapEmbeddedG2 d T
      have hpre (k : ι) : d.indexEquiv (e.indexEquiv k) = k := e.indexEquiv.symm_apply_apply k
      have hi' := (longRoot_indexEquiv_iff d T (e.indexEquiv i)).mpr hi
      have hj' := (longRoot_indexEquiv_iff d T (e.indexEquiv j)).mpr hj
      rw [hpre] at hi' hj'
      exact h.2 S i j hi' hj' ((adjacent_indexEquiv_iff e i j).mp ha)
        ((rootPairSign_indexEquiv_iff e ρ i j).mp hs)

set_option quotPrecheck false in
local notation "W[" A "," K "]" =>
  ↥(K ⊓ Subgroup.normalizer (A : Set _)) ⧸ Subgroup.subgroupOf A (K ⊓ Subgroup.normalizer (A : Set _))

set_option maxHeartbeats 1400000 in
/-- Composing the identification of the compact normalizer quotient
with the Weyl isomorphism of a root pairing preserves both spherical
assertions.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem sphericalPetiteClassification_iff_of_rootPairingEquiv
    {G H X Rts : Type*} [Group G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace X] {I : ModelWithCorners ℝ H X}
    (e : P.Equiv Q) (b : P.Base) (A K : Subgroup G)
    [TopologicalSpace K] [ChartedSpace X K] [LieGroup I ∞ K] [CompactSpace K]
    (Z : Rts → GroupLieAlgebra I K) (w : W[A, K] ≃* P.weylGroup) :
    SphericalPetiteClassification (I := I) P b A K Z w ↔
      SphericalPetiteClassification (I := I) Q (b.map e) A K Z (w.trans e.weylGroupEquiv) := by
  let eW : P.weylGroup ≃* Q.weylGroup := e.weylGroupEquiv
  let W := W[A, K]
  let : Group W := inferInstanceAs (Group W[A, K])
  let wQ : W ≃* Q.weylGroup := w.trans eW
  let u : Q.weylGroup →* W := wQ.symm.toMonoidHom
  let v : P.weylGroup →* W := w.symm.toMonoidHom
  have huv : u.comp eW.toMonoidHom = v := by
    ext g
    change w.symm (eW.symm (eW g)) = w.symm g
    rw [eW.symm_apply_apply]
  have hp {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ W V) :
      IsPetiteWeylRepresentation Q (b.map e)
          (MonoidHom.comp (M := ↥Q.weylGroup) (N := W) (P := Module.End ℂ V) ρ u) ↔
        IsPetiteWeylRepresentation P b
          (MonoidHom.comp (M := ↥P.weylGroup) (N := W) (P := Module.End ℂ V) ρ v) := by
    rw [isPetiteWeylRepresentation_iff_of_rootPairingEquiv e b]
    have hcomp : (ρ.comp u).comp eW.toMonoidHom = ρ.comp v :=
      congrArg (fun p : P.weylGroup →* W ↦ ρ.comp p) huv
    rw [hcomp]
  constructor
  · rintro ⟨hclasses, htypes⟩
    refine ⟨fun σ hσ ↦ (hclasses σ hσ).trans (hp σ.ρ).symm, ?_⟩
    intro τ hs hi hτ
    obtain ⟨hirr, hpet⟩ := htypes τ hs hi hτ
    exact ⟨hirr, (hp _).mpr hpet⟩
  · rintro ⟨hclasses, htypes⟩
    refine ⟨fun σ hσ ↦ (hclasses σ hσ).trans (hp σ.ρ), ?_⟩
    intro τ hs hi hτ
    obtain ⟨hirr, hpet⟩ := htypes τ hs hi hτ
    exact ⟨hirr, (hp _).mp hpet⟩

end Langlands.RealCoveringGroups
