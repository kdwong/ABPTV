import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootSubspaceCompactAdjoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveredImaginaryCorootConjugacy
import Mathlib.LinearAlgebra.RootSystem.Finite.G2

/-!
# Intrinsic exceptional ideal root geometry

Home node: unitary_shimura.exceptional_ideal_root_geometry.
The pure root calculations retain the original real Lie algebra.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
open LieAlgebra LieModule
open scoped TensorProduct
open RootPairing.EmbeddedG2

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
private theorem g2_orthogonal_root_basis
    {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    [Fintype ι] (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsG2] :
    ∃ u v : ι, P.pairing u v = 0 ∧ P.pairing v u = 0 ∧
      Submodule.span ℝ {P.root u, P.root v} = ⊤ ∧
      ∀ i : ι, (P.posRootForm ℤ).rootLength i = (P.posRootForm ℤ).rootLength u ∨
        (P.posRootForm ℤ).rootLength i = (P.posRootForm ℤ).rootLength v := by
  classical
  let : P.EmbeddedG2 := RootPairing.IsG2.toEmbeddedG2 P
  let u := threeShortAddTwoLong P
  let v := short P
  let B := P.posRootForm ℤ
  have huv : P.pairing u v = 0 := by
    rw [← P.algebraMap_pairingIn ℤ]
    norm_num [u, v]
  have hvu : P.pairing v u = 0 := by
    rw [← P.algebraMap_pairingIn ℤ]
    norm_num [u, v]
  have huRoot : P.root u = (3 : ℝ) • P.root v + (2 : ℝ) • longRoot P :=
    threeShortAddTwoLongRoot_eq P
  have hspan : Submodule.span ℝ {P.root u, P.root v} = ⊤ := by
    apply top_unique
    rw [← RootPairing.EmbeddedG2.span_eq_top P]
    apply Submodule.span_le.mpr
    have hu : P.root u ∈ Submodule.span ℝ {P.root u, P.root v} :=
      Submodule.subset_span (by simp)
    have hv : P.root v ∈ Submodule.span ℝ {P.root u, P.root v} :=
      Submodule.subset_span (by simp)
    have hlong : longRoot P = (2⁻¹ : ℝ) • (P.root u - (3 : ℝ) • P.root v) := by
      rw [huRoot]
      module
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [hlong]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hu (Submodule.smul_mem _ _ hv))
    · exact hv
  refine ⟨u, v, huv, hvu, hspan, ?_⟩
  intro i
  have hi := mem_allRoots P i
  have hlen : B.toInvariantForm.form (P.root i) (P.root i) =
        B.toInvariantForm.form (P.root u) (P.root u) ∨
      B.toInvariantForm.form (P.root i) (P.root i) =
        B.toInvariantForm.form (P.root v) (P.root v) := by
    dsimp only [u, v]
    simp only [allRoots, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi <;>
      rw [hi] <;> simp only [map_neg, LinearMap.neg_apply, neg_neg,
        shortAddLongRoot_shortRoot, twoShortAddLongRoot_shortRoot,
        threeShortAddLongRoot_longRoot, threeShortAddTwoLongRoot_longRoot] <;> tauto
  exact hlen.imp
    (fun h ↦ FaithfulSMul.algebraMap_injective ℤ ℝ
      (by rw [B.algebraMap_rootLength, B.algebraMap_rootLength]; exact h))
    (fun h ↦ FaithfulSMul.algebraMap_injective ℤ ℝ
      (by rw [B.algebraMap_rootLength, B.algebraMap_rootLength]; exact h))

private theorem stronglyOrthogonal_symm
    {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) (i j : ι) (h : P.IsStronglyOrthogonal i j) :
    P.IsStronglyOrthogonal j i := by
  obtain ⟨hne, hn, hadd, hsub⟩ := h
  refine ⟨hne.symm, ?_, ?_, ?_⟩
  · intro he
    exact hn (by rw [he, neg_neg])
  · simpa only [add_comm] using hadd
  · rintro ⟨k, hk⟩
    apply hsub
    refine ⟨P.reflectionPerm k k, ?_⟩
    rw [P.root_reflectionPerm, P.reflection_apply_self, hk]
    module

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The intrinsic G2 spanning family meets both root lengths.

Blueprint: unitary_shimura.exceptional_ideal_root_geometry
-/
theorem exists_g2_spanning_stronglyOrthogonal_family_intrinsic
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    [(IsKilling.rootSystem a).IsG2] :
    ∃ S : Finset a.root,
      (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal ∧
      (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)) = ⊥ ∧
      ∀ i : a.root, ∃ j ∈ S,
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j := by
  classical
  let P := IsKilling.rootSystem a
  let B := P.posRootForm ℤ
  obtain ⟨u, v, huv0, hvu0, hspan, hlen⟩ := g2_orthogonal_root_basis P
  let S : Finset a.root := {u, v}
  change ∀ i, B.rootLength i = B.rootLength u ∨ B.rootLength i = B.rootLength v at hlen
  have hmax : (∀ i, B.rootLength i ≤ B.rootLength u) ∨
      (∀ i, B.rootLength i ≤ B.rootLength v) := by
    by_cases hle : B.rootLength v ≤ B.rootLength u
    · exact Or.inl (fun i ↦ by rcases hlen i with h | h <;> omega)
    · exact Or.inr (fun i ↦ by rcases hlen i with h | h <;> omega)
  have hso : P.IsStronglyOrthogonal u v := by
    rcases hmax with hmax | hmax
    · exact isStronglyOrthogonal_of_rootLength_max_in_addSubgroup a B ⊤ u v
        (fun i _ ↦ hmax i) (by trivial) (by trivial) hvu0
    · exact stronglyOrthogonal_symm P v u
        (isStronglyOrthogonal_of_rootLength_max_in_addSubgroup a B ⊤ v u
          (fun i _ ↦ hmax i) (by trivial) (by trivial) huv0)
  have hS : (↑S : Set a.root).Pairwise P.IsStronglyOrthogonal := by
    intro i hi j hj hij
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact (hij (hi.trans hj.symm)).elim
    · rw [hi, hj]; exact hso
    · rw [hi, hj]; exact stronglyOrthogonal_symm P u v hso
    · exact (hij (hi.trans hj.symm)).elim
  refine ⟨S, hS, ?_, ?_⟩
  · apply bot_unique
    intro x hx
    change x = 0
    apply (Module.forall_dual_apply_eq_zero_iff ℝ x).mp
    have hu : P.root u x = 0 := (iInf_le (fun j : S ↦ LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ))
      ⟨u, by simp [S]⟩) hx
    have hv : P.root v x = 0 := (iInf_le (fun j : S ↦ LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ))
      ⟨v, by simp [S]⟩) hx
    intro f
    have hf : f ∈ Submodule.span ℝ {P.root u, P.root v} := hspan.symm ▸ Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem f hf =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · exact hu
      · exact hv
    | zero => simp
    | add f g hf hg ihf ihg => simpa only [LinearMap.add_apply, ihf, ihg, add_zero]
    | smul r f hf ih => simpa only [LinearMap.smul_apply, ih, smul_zero]
  · intro i
    rcases hlen i with h | h
    · exact ⟨u, by simp [S], h⟩
    · exact ⟨v, by simp [S], h⟩

section Complex
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem eigenspace_ad_coroot_two_eq_rootSpace_of_isG2
    [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra] (β : b.root)
    [(IsKilling.rootSystem b).IsG2] :
    (LieAlgebra.ad ℂ L ((IsKilling.coroot β.1 : b) : L)).eigenspace 2 =
      (rootSpace b (β.1 : b → ℂ)).toSubmodule := by
  classical
  let P := IsKilling.rootSystem b
  let H : b := IsKilling.coroot β.1
  let N : LieSubmodule ℂ b L :=
    { (LieAlgebra.ad ℂ L (H : L)).eigenspace 2 with
      lie_mem := by
        intro h x hx
        have hx' : ⁅(H : L), x⁆ = (2 : ℂ) • x := Module.End.mem_eigenspace_iff.mp hx
        apply Module.End.mem_eigenspace_iff.mpr
        change ⁅(H : L), ⁅(h : L), x⁆⁆ = (2 : ℂ) • ⁅(h : L), x⁆
        have hcomm : ⁅(H : L), (h : L)⁆ = 0 := by
          exact congrArg Subtype.val (trivial_lie_zero b b H h)
        rw [leibniz_lie, hcomm, zero_lie, zero_add, hx', lie_smul] }
  change N.toSubmodule = _
  apply le_antisymm
  · change N ≤ rootSpace b (β.1 : b → ℂ)
    rw [LieModule.eq_iSup_inf_genWeightSpace (N := N)]
    apply iSup_le
    intro χ x hx
    obtain ⟨hxN, hxχ⟩ := hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have hval : χ H = 2 := smul_left_injective ℂ hx0
      ((IsKilling.lie_eq_smul_of_mem_rootSpace hxχ H).symm.trans
        (Module.End.mem_eigenspace_iff.mp hxN))
    have hχ : χ.IsNonZero := by
      intro hz
      have hzH : χ H = 0 := congrFun hz H
      rw [hzH] at hval
      norm_num at hval
    let δ : b.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
    have hδα : P.pairingIn ℤ δ β = 2 := by
      have h := (P.algebraMap_pairingIn ℤ δ β).trans hval
      apply FaithfulSMul.algebraMap_injective ℤ ℂ
      simpa using h
    have hδ : P.root δ = P.root β := by
      by_contra hd
      have hn : P.root δ ≠ -P.root β := by
        intro he
        have hv : χ H = -(2 : ℂ) := by
          change P.root δ H = _
          rw [he, LinearMap.neg_apply]
          exact congrArg Neg.neg (P.pairing_same β)
        rw [hval] at hv
        norm_num at hv
      have hbad := RootPairing.IsG2.pairingIn_mem_zero_one_three P δ β hd hn
      norm_num [hδα] at hbad
    have hδβ := P.root.injective hδ
    have hχβ : χ = β.1 := congrArg Subtype.val hδβ
    exact hχβ ▸ hxχ
  · intro x hx
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(H : L), x⁆ = (2 : ℂ) • x
    exact (IsKilling.lie_eq_smul_of_mem_rootSpace hx H).trans (by
      dsimp only [H]
      rw [IsKilling.root_apply_coroot (b.isNonZero_coe_root β)])

end Complex

section Real
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The intrinsic G2 noncompact coroot has a real triple and a one-dimensional
upper eigenspace.

Blueprint: unitary_shimura.exceptional_ideal_root_geometry
-/
theorem exists_real_sl2Triple_of_g2_noncompact_imaginaryCoroot_intrinsic
    [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L] [IsKilling ℂ (ℂ ⊗[ℝ] L)]
    (b : LieSubalgebra ℝ L) [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
    (β : (complexifiedLieSubalgebra b).root)
    [(IsKilling.rootSystem (complexifiedLieSubalgebra b)).IsG2]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (hNC : ∀ z ∈ rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ),
      complexificationLieEquiv θ z = -z) :
    ∃ H X Y : L, IsSl2Triple H X Y ∧ θ H = -H ∧ θ X = -Y ∧
      ((IsKilling.coroot β.1 : complexifiedLieSubalgebra b) : ℂ ⊗[ℝ] L) =
        Complex.I ⊗ₜ[ℝ] (X - Y) ∧
      ∀ W : L, ⁅H, W⁆ = (2 : ℝ) • W → ∃ r : ℝ, r • X = W := by
  let C := ℂ ⊗[ℝ] L
  let a := complexifiedLieSubalgebra b
  let : LieAlgebra ℚ C := LieAlgebra.RestrictScalars.lieAlgebra ℚ ℂ C
  let T : C := ((IsKilling.coroot β.1 : a) : C)
  obtain ⟨u, v, Z, hu, hv, hT, ht, he, hf⟩ :=
    exists_normalized_conjugate_root_triple b β θ hθ hNC
  let E := (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v
  let F := (1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v
  let E' := (-Complex.I) • E
  let F' := Complex.I • F
  have hβ : (β.1 : a → ℂ) ≠ 0 := a.isNonZero_coe_root β
  have hE' : E' ∈ rootSpace a (β.1 : a → ℂ) := (rootSpace a _).smul_mem _ he
  have hF' : F' ∈ rootSpace a (-(β.1 : a → ℂ)) := (rootSpace a _).smul_mem _ hf
  have hTe : ⁅T, E'⁆ = (2 : ℂ) • E' := by
    exact (IsKilling.lie_eq_smul_of_mem_rootSpace hE' (IsKilling.coroot β.1)).trans
      (by rw [IsKilling.root_apply_coroot hβ])
  have hTf : ⁅T, F'⁆ = (-2 : ℂ) • F' := by
    exact (IsKilling.lie_eq_smul_of_mem_rootSpace hF' (IsKilling.coroot β.1)).trans
      (by change (-β.1 (IsKilling.coroot β.1)) • F' = _; rw [IsKilling.root_apply_coroot hβ])
  have hEF : ⁅E', F'⁆ = T := by
    calc
      ⁅E', F'⁆ = ⁅E, F⁆ := by
        dsimp only [E', F']
        rw [smul_lie (-Complex.I) E (Complex.I • F), lie_smul Complex.I E F,
          smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      _ = T := ht.lie_e_f.trans hT.symm
  obtain ⟨c, hc, _, _⟩ := exists_lieEquiv_cayley_of_sl2Triple E' F' T
    (LieAlgebra.isNilpotent_ad_of_mem_rootSpace a hβ hE')
    (LieAlgebra.isNilpotent_ad_of_mem_rootSpace a (neg_ne_zero.mpr hβ) hF')
    hTe hTf hEF
  have hc' : c T = (1 : ℂ) ⊗ₜ[ℝ] ((2 : ℝ) • u) := by
    rw [hc]
    dsimp only [E', F', E, F]
    simp only [smul_sub, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, neg_one_smul,
      sub_neg_eq_add, two_smul, TensorProduct.tmul_add]
    abel
  have hline : Module.finrank ℂ ((LieAlgebra.ad ℂ C T).eigenspace 2) = 1 := by
    rw [eigenspace_ad_coroot_two_eq_rootSpace_of_isG2 a β]
    exact IsKilling.finrank_rootSpace_eq_one β.1 hβ
  obtain ⟨X, Y, ht', hXY, hZ⟩ :=
    exists_real_sl2Triple_of_conjugate_complex_sl2Triple θ u v Z hu hv ht
  refine ⟨(2 : ℝ) • u, X, Y, ht', ?_, hXY, hT.trans ?_, ?_⟩
  · rw [map_smul, hu, smul_neg]
  · rw [hZ]
  · intro W hW
    exact exists_real_smul_of_complex_ad_eigenspace _ X W ht'.e_ne_zero
      (ht'.lie_h_e_smul ℝ) hW T c hc' hline


end Real


end Langlands.RealCoveringGroups
