import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealExceptionalCoroot
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealExceptionalGenerator
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealShortCoroot
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassifiedLongRootFamilies
import Mathlib.Tactic.FinCases

/-!
# Complete original simple-ideal level-coroot comparison

Home node: unitary_shimura.original_ideal_level_coroot_comparison.
The type, coordinates, long family and both comparisons are derived.
The original group, original ideal and original normalized family are retained.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

local instance originalIdealLevelComparisonRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

universe u

variable {EG : Type u} {HG G EK HK K A : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  [T2Space K] [CompactSpace K] [ConnectedSpace K]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

local notation "L" => GroupLieAlgebra IG G

local instance originalIdealLevelComparisonTargetFinite : FiniteDimensional ℝ L := by
  change FiniteDimensional ℝ EG
  infer_instance

variable (p : K →* G) (hp : ContMDiff IK IG ∞ p)
  (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
  (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
  (hpf : ∀ k, θ (p k) = p k)
  (hrange : LinearMap.range (LieGroups.homLieHom p hp).toLinearMap =
    (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule)
  (Q : LieIdeal ℝ (GroupLieAlgebra IG G)) [IsKilling ℝ Q] [LieAlgebra.IsSemisimple ℝ Q]
  (θQ : Q ≃ₗ⁅ℝ⁆ Q) (hCartan : IsCartanInvolution θQ)
  (hθincl : ∀ X : Q, (θQ X : GroupLieAlgebra IG G) =
    mulAutDifferential θ hs hi (X : GroupLieAlgebra IG G))
  (a : LieSubalgebra ℝ Q) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Q]
  (ha : ∀ H : a, θQ (H : Q) = -(H : Q))
  (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Q)
  (hφ : ∀ α, φ α ≠ 0)
  (he : ∀ α, φ α sl2E ∈ weightSpace Q (α.1 : a → ℝ))
  (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θQ (φ α X))
  (b : LieSubalgebra ℝ Q) [b.IsCartanSubalgebra]

private theorem original_ideal_adjoint_inverse
    (k : K) (d : Q ≃ₗ⁅ℝ⁆ Q)
    (hd : ∀ X : Q, (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L)) :
    ∀ X : Q, (d.symm X : L) = LieGroups.lieAdjoint (I := IG) (p k⁻¹) (X : L) := by
  intro X
  calc
    (d.symm X : L) = LieGroups.lieAdjoint (I := IG) (p k⁻¹)
        (LieGroups.lieAdjoint (I := IG) (p k) (d.symm X : L)) := by
      rw [← ContinuousLinearMap.comp_apply, ← LieGroups.lieAdjoint_mul,
        map_inv, inv_mul_cancel, LieGroups.lieAdjoint_one]
      rfl
    _ = LieGroups.lieAdjoint (I := IG) (p k⁻¹) (X : L) := by
      rw [← hd, d.apply_symm_apply]

private theorem complexified_ideal_adjoint_inverse (d : Q ≃ₗ⁅ℝ⁆ Q) (T : ℂ ⊗[ℝ] Q) :
    complexificationLieEquiv d.symm (complexificationLieEquiv d T) = T := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul c X => simp only [complexificationLieEquiv_tmul, d.symm_apply_apply]
  | add T U hT hU => simp only [map_add, hT, hU]

set_option maxHeartbeats 1500000 in
include hp hρ hρi hs hi hpf hrange hCartan hθincl ha hφ he hτ in
/-- The literal original component test set and the original normalized split
generators compare in both directions by actual original compact adjoint actions.

Blueprint: unitary_shimura.original_ideal_level_coroot_comparison
-/
theorem original_ideal_levelCorootSet_comparisons
    [HasCentralRadical ℝ L] [Nonempty a.root] [(IsKilling.rootSystem a).IsIrreducible]
    (hZ : ∀ Z ∈ center ℝ L, mulAutDifferential θ hs hi Z = -Z)
    (hθ : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hs hi)))
    (hbStable : ∀ X ∈ b, θQ X ∈ b)
    (hcent : ∀ X : fixedLieSubalgebra θQ,
      (∀ Y ∈ b ⊓ fixedLieSubalgebra θQ, ⁅(X : Q), Y⁆ = 0) ↔ (X : Q) ∈ b) :
    let bC := complexifiedLieSubalgebra b
    let : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    let : IsKilling ℂ (ℂ ⊗[ℝ] Q) := isKilling_complexification
    ∀ Δb : (IsKilling.rootSystem bC).Base,
      (∀ α : a.root, ∃ T ∈ levelCorootSet bC (complexificationLieEquiv θQ) Δb,
        ∃ (k : K) (d : Q ≃ₗ⁅ℝ⁆ Q),
          (∀ X : Q, (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L)) ∧
          (T = complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) ∨
            T = -complexificationLieEquiv d
              (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)))) ∧
      ∀ T ∈ levelCorootSet bC (complexificationLieEquiv θQ) Δb,
        ∃ (α : a.root) (k : K) (d : Q ≃ₗ⁅ℝ⁆ Q),
          (∀ X : Q, (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L)) ∧
          (T = complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) ∨
            T = -complexificationLieEquiv d
              (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α))) := by
  classical
  intro bC _ _ Δb
  let P := IsKilling.rootSystem a
  let R := IsKilling.rootSystem bC
  let Θ := complexificationLieEquiv θQ
  let Δa := Classical.choice (RootPairing.nonempty_base P)
  obtain ⟨F, hlength, htype⟩ := exists_rootEquiv_prescribed_ideal_fundamentalCartan
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hCartan hθincl a ha φ hφ he hτ b hcent
  have hreverse (T Z : ℂ ⊗[ℝ] Q) (k : K) (d : Q ≃ₗ⁅ℝ⁆ Q)
      (hd : ∀ X : Q, (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L))
      (hz : complexificationLieEquiv d T = Z ∨ complexificationLieEquiv d T = -Z) :
      ∃ (u : K) (e : Q ≃ₗ⁅ℝ⁆ Q),
        (∀ X : Q, (e X : L) = LieGroups.lieAdjoint (I := IG) (p u) (X : L)) ∧
        (T = complexificationLieEquiv e Z ∨ T = -complexificationLieEquiv e Z) := by
    refine ⟨k⁻¹, d.symm, original_ideal_adjoint_inverse p Q k d hd, ?_⟩
    rcases hz with hz | hz
    · exact Or.inl ((complexified_ideal_adjoint_inverse Q d T).symm.trans
        (congrArg (complexificationLieEquiv d.symm) hz))
    · exact Or.inr ((complexified_ideal_adjoint_inverse Q d T).symm.trans
        ((congrArg (complexificationLieEquiv d.symm) hz).trans (map_neg _ _)))
  by_cases hEx : (∃ n : ℕ, 2 ≤ n ∧ Odd n ∧ TauCeti.HasCartanType R Δb (.B n)) ∨
      TauCeti.HasCartanType R Δb .G2
  · have hset : levelRootSet bC Θ Δb = {β | IsNoncompactImaginaryRoot bC Θ β} := by
      unfold levelRootSet
      rw [if_pos hEx]
    rcases hEx with ⟨n, hn, hodd, ht⟩ | ht
    · obtain ⟨m, hmEq⟩ := hodd
      have hm : 0 < m := by omega
      have hta : TauCeti.HasCartanType P Δa (.B (2 * m + 1)) :=
        (htype Δa Δb _).mpr (by simpa only [hmEq] using ht)
      constructor
      · intro α
        obtain ⟨k, d, hd, β, hβ, hcor⟩ := exists_compact_ideal_conjugates_odd_b_generator
          p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hCartan hθincl a ha φ hφ he hτ
            b hcent Δa hm hta α
        refine ⟨((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] Q), ?_, k, d, hd, hcor⟩
        exact ⟨β, hset.symm ▸ hβ, rfl⟩
      · rintro T ⟨β, hβ, rfl⟩
        have hNC : IsNoncompactImaginaryRoot bC Θ β :=
          Eq.mp (congrArg (fun S : Set bC.root ↦ β ∈ S) hset) hβ
        exact exists_compact_ideal_conjugates_odd_b_noncompact_coroot
          p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hCartan hθincl a ha φ hφ he hτ
            b hZ hθ hbStable hcent Δa hm hta β hNC
    · have hG2a : P.IsG2 := (Langlands.RootData.hasCartanType_G2_iff P Δa).mp
        ((htype Δa Δb .G2).mpr ht)
      let : P.IsG2 := hG2a
      have hG2b : R.IsG2 := by
        have hgeneric {κ M N : Type u} [Fintype κ]
            [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
            (S : RootPairing κ ℂ M N)
            [S.IsRootSystem] [S.IsCrystallographic] [S.IsReduced]
            (Δ : S.Base) (hct : TauCeti.HasCartanType S Δ .G2) : S.IsG2 := by
          obtain ⟨e, he⟩ : ∃ e : Δ.support ≃ Fin 2, ∀ i j,
              Δ.cartanMatrix i j =
                (!![2, -1; -3, 2] : Matrix (Fin 2) (Fin 2) ℤ) (e i) (e j) := by
            obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff Δ .G2).mp hct
            exact ⟨e, fun i j ↦ by rw [he i j, TauCeti.DynkinType.cartanMatrix_G2_eq]; rfl⟩
          have hentry (i j : Δ.support) : Δ.cartanMatrix i j ≠ 0 := by
            rw [he i j]
            generalize e i = ii
            generalize e j = jj
            fin_cases ii <;> fin_cases jj <;> norm_num
          let : Nontrivial (M) :=
            ⟨⟨S.root (e.symm 0), 0, S.ne_zero (e.symm 0)⟩⟩
          have hrootspan :
              Submodule.span ℂ (S.root '' (↑Δ.support : Set κ)) = ⊤ := by
            rw [Δ.span_root_support]
            exact RootPairing.IsRootSystem.span_root_eq_top
          have hcorootspan :
              Submodule.span ℂ (S.coroot '' (↑Δ.support : Set κ)) = ⊤ := by
            rw [Δ.span_coroot_support]
            exact RootPairing.IsRootSystem.span_coroot_eq_top
          let : S.IsIrreducible := RootPairing.IsIrreducible.mk' S (by
            intro U hU hUne
            let U' : S.invtRootSubmodule := ⟨U, S.mem_invtRootSubmodule_iff.mpr hU⟩
            have hex : ∃ i : Δ.support, S.root (i : κ) ∈ U := by
              by_contra! hn
              apply hUne
              apply (Submodule.eq_bot_iff U).mpr
              intro X hX
              have hker : Submodule.span ℂ (S.coroot '' (↑Δ.support : Set κ)) ≤
                  (S.toPerfPair X).ker := by
                apply Submodule.span_le.mpr
                rintro _ ⟨i, hi, rfl⟩
                change S.coroot' i X = 0
                exact LinearMap.mem_ker.mp
                  ((RootPairing.invtRootSubmodule.le_ker_coroot' U' (hn ⟨i, hi⟩)) hX)
              have htop : (S.toPerfPair X).ker = ⊤ := by
                apply top_unique
                rwa [hcorootspan] at hker
              have hz : S.toPerfPair X = 0 := LinearMap.ker_eq_top.mp htop
              exact S.toPerfPair.injective (hz.trans (map_zero S.toPerfPair).symm)
            obtain ⟨i, hi⟩ := hex
            have hall (j : Δ.support) : S.root (j : κ) ∈ U := by
              by_contra hj
              have hz : S.coroot' (j : κ) (S.root (i : κ)) = 0 :=
                LinearMap.mem_ker.mp
                  ((RootPairing.invtRootSubmodule.le_ker_coroot' U' hj) hi)
              have hzero : S.pairingIn ℤ (i : κ) (j : κ) = 0 := by
                apply FaithfulSMul.algebraMap_injective ℤ ℂ
                rw [S.algebraMap_pairingIn, map_zero]
                simpa only [S.root_coroot'_eq_pairing] using hz
              exact hentry i j (by
                simpa only [RootPairing.Base.cartanMatrix,
                  RootPairing.Base.cartanMatrixIn_def] using hzero)
            apply top_unique
            rw [← hrootspan]
            apply Submodule.span_le.mpr
            rintro _ ⟨j, hj, rfl⟩
            exact hall ⟨j, hj⟩)
          exact TauCeti.isG2_of_hasCartanType_G2 hct
        exact hgeneric R Δb ht
      constructor
      · intro α
        obtain ⟨k, d, hd, β, hβ, hcor⟩ := exists_compact_ideal_conjugates_g2_generator
          p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hCartan hθincl a ha φ hφ he hτ b hcent α
        refine ⟨((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] Q), ?_, k, d, hd, hcor⟩
        exact ⟨β, hset.symm ▸ hβ, rfl⟩
      · rintro T ⟨β, hβ, rfl⟩
        have hNC : IsNoncompactImaginaryRoot bC Θ β :=
          Eq.mp (congrArg (fun S : Set bC.root ↦ β ∈ S) hset) hβ
        obtain ⟨k, d, hd, α, hcor⟩ := exists_compact_ideal_conjugates_g2_noncompact_coroot
          p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hCartan hθincl a ha φ hφ he hτ
            b hZ hθ hG2b β hNC
        obtain ⟨u, e, he, hcor'⟩ := hreverse _ _ k d hd hcor
        exact ⟨α, u, e, he, hcor'⟩
  · have hset : levelRootSet bC Θ Δb =
        {β | (IsNoncompactImaginaryRoot bC Θ β ∧
          ∀ γ, (R.posRootForm ℤ).rootLength γ ≤ (R.posRootForm ℤ).rootLength β) ∨
          (IsCompactImaginaryRoot bC Θ β ∧
            ∃ γ, (R.posRootForm ℤ).rootLength β < (R.posRootForm ℤ).rootLength γ)} := by
      unfold levelRootSet
      rw [if_neg hEx]
    have hnotG2 : P.IsNotG2 := by
      apply (RootPairing.not_isG2_iff_isNotG2 P).mp
      intro hG2
      exact hEx (Or.inr ((htype Δa Δb .G2).mp
        ((Langlands.RootData.hasCartanType_G2_iff P Δa).mpr hG2)))
    let : P.IsNotG2 := hnotG2
    have hcases :
        (∀ α δ, (P.posRootForm ℤ).rootLength δ ≤ (P.posRootForm ℤ).rootLength α) ∨
        ∃ S : Finset a.root,
          (↑S : Set a.root).Pairwise P.IsStronglyOrthogonal ∧
          (∀ α ∈ S, ∀ δ, (P.posRootForm ℤ).rootLength δ ≤
            (P.posRootForm ℤ).rootLength α) ∧
          ∀ X : fixedLieSubalgebra θQ,
            (∀ α ∈ S, ⁅normalizedRootGenerator (φ α), (X : Q)⁆ = 0) →
              (X : Q) ∈ Submodule.span ℝ
                ((fun α ↦ normalizedRootGenerator (φ α)) '' (↑S : Set a.root)) := by
      have hfamily (ht : (∃ m : ℕ, 0 < m ∧ TauCeti.HasCartanType P Δa (.B (2 * m))) ∨
          (∃ n : ℕ, 0 < n ∧ TauCeti.HasCartanType P Δa (.C n)) ∨
          TauCeti.HasCartanType P Δa .F4) :=
        exists_selfCentralizing_maximal_family_of_classified_type a θQ ha φ hφ he hτ Δa ht
      rcases Langlands.RootData.classified_component_root_geometry P Δa with
        ⟨t, hv, hs', ht, hlen⟩ | ⟨m, hm, ht, _⟩ | ⟨m, hm, ht, _⟩ |
          ⟨n, hn, ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
      · exact Or.inl hlen
      · obtain ⟨S, hS, hmax, _, hself⟩ := hfamily (Or.inl ⟨m, hm, ht⟩)
        exact Or.inr ⟨S, hS, hmax, hself⟩
      · exact (hEx (Or.inl ⟨2 * m + 1, by omega, ⟨m, rfl⟩,
          (htype Δa Δb _).mp ht⟩)).elim
      · obtain ⟨S, hS, hmax, _, hself⟩ := hfamily (Or.inr (Or.inl ⟨n, by omega, ht⟩))
        exact Or.inr ⟨S, hS, hmax, hself⟩
      · obtain ⟨S, hS, hmax, _, hself⟩ := hfamily (Or.inr (Or.inr ht))
        exact Or.inr ⟨S, hS, hmax, hself⟩
      · exact (hEx (Or.inr ((htype Δa Δb .G2).mp ht))).elim
    constructor
    · intro α
      by_cases hmax : ∀ δ, (P.posRootForm ℤ).rootLength δ ≤ (P.posRootForm ℤ).rootLength α
      · obtain ⟨k, d, hd, β, hβ, hlong, hcor⟩ :=
          exists_compact_ideal_conjugates_long_generator p hp ρ hρ hρi θ hs hi hpf hrange
            Q θQ hCartan hθincl a ha φ hφ he hτ b hcent α hmax
        refine ⟨((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] Q), ?_, k, d, hd, Or.inl hcor⟩
        exact ⟨β, hset.symm ▸ Or.inl ⟨hβ, hlong⟩, rfl⟩
      · obtain ⟨δ, hδ⟩ := not_forall.mp hmax
        have hshort : ∃ δ, (P.posRootForm ℤ).rootLength α < (P.posRootForm ℤ).rootLength δ :=
          ⟨δ, lt_of_not_ge hδ⟩
        rcases hcases with hsame | ⟨S, hS, hmaxS, hself⟩
        · exact (hδ (hsame α δ)).elim
        · obtain ⟨β, hβ, hshortβ, _, k, d, hd, hcor⟩ :=
            exists_compact_ideal_conjugates_short_generator p hp ρ hρ hρi θ hs hi hpf hrange
              Q θQ hCartan hθincl a ha φ hφ he hτ S hS hmaxS hself b hcent α hshort
          refine ⟨((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] Q), ?_, k, d, hd, hcor⟩
          exact ⟨β, hset.symm ▸ Or.inr ⟨hβ, hshortβ⟩, rfl⟩
    · rintro T ⟨β, hβ, rfl⟩
      have hβ' := hset ▸ hβ
      rcases hβ' with ⟨hNC, hmax⟩ | ⟨hComp, hshort⟩
      · obtain ⟨k, d, hd, α, hcor⟩ :=
          exists_compact_ideal_conjugates_long_noncompact_coroot p hp ρ hρ hρi θ hs hi hpf
            hrange Q θQ hCartan hθincl a ha φ hφ he hτ b hZ hθ β hmax hNC
        obtain ⟨u, e, he', hcor'⟩ := hreverse _ _ k d hd hcor
        exact ⟨α, u, e, he', hcor'⟩
      · rcases hcases with hsame | ⟨S, hS, hmaxS, hself⟩
        · obtain ⟨γ, hγ⟩ := hshort
          obtain ⟨α, rfl⟩ := F.surjective β
          obtain ⟨δ, rfl⟩ := F.surjective γ
          rw [← hlength α, ← hlength δ] at hγ
          exact (not_lt_of_ge (hsame α δ) hγ).elim
        · obtain ⟨α, _, k, d, hd, hcor⟩ :=
            exists_compact_ideal_conjugates_compact_short_coroot p hp ρ hρ hρi θ hs hi hpf
              hrange Q θQ hCartan hθincl a ha φ hφ he hτ S hS hmaxS hself b hcent
                β hComp hshort
          exact ⟨α, k, d, hd, hcor⟩

end Langlands.RealCoveringGroups

