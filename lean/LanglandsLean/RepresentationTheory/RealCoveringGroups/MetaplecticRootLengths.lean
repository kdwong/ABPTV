import LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticCartanParity
import Mathlib.LinearAlgebra.RootSystem.Finite.G2

/-! # Cartan parity and the length of a root -/

namespace Langlands.RealCoveringGroups

open RootPairing RootPairing.EmbeddedG2

variable {ι R M N : Type*} [Finite ι] [Field R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-- Outside type `G₂`, each short root has odd Cartan pairing with the
coroot of a longer root, and the reverse Cartan pairing is even.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_odd_even_pairingIn_of_short [P.IsNotG2] (B : P.RootPositiveForm ℤ)
    (i : ι) (hi : ∃ j, B.rootLength i < B.rootLength j) :
    ∃ k, Odd (P.pairingIn ℤ i k) ∧ Even (P.pairingIn ℤ k i) := by
  obtain ⟨j, hj⟩ := hi
  obtain ⟨k, hk, hnonorth⟩ := P.exists_form_eq_form_and_form_ne_zero B.toInvariantForm i j
  have he : B.rootLength k = B.rootLength j :=
    FaithfulSMul.algebraMap_injective ℤ R
      (by simpa only [B.algebraMap_rootLength, RootPositiveForm.toInvariantForm_form] using hk)
  have hl : B.rootLength i < B.rootLength k := by rw [he]; exact hj
  have hp : P.pairingIn ℤ i k ≠ 0 := by
    intro h
    apply hnonorth
    apply (B.toInvariantForm.apply_root_root_zero_iff i k).mpr
    rw [← P.algebraMap_pairingIn ℤ, h, map_zero]
  have hm := B.pairingIn_mul_eq_pairingIn_mul_swap i k
  have hi0 := B.rootLength_pos i
  have hk0 := B.rootLength_pos k
  have h₁ := IsNotG2.pairingIn_mem_zero_one_two (P := P) i k
  have h₂ := IsNotG2.pairingIn_mem_zero_one_two (P := P) k i
  have h := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed i k
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h h₁ h₂
  refine ⟨k, ?_⟩
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    obtain ⟨ha, hb⟩ := h <;> rw [ha, hb] at hm ⊢ <;>
    first | decide | omega

variable {E : Type*} [Group E]

/-- Outside type `G₂`, every short endpoint has square one under the
signed conjugation relations for the two Cartan integers.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem endpoint_sq_eq_one_of_short [P.IsNotG2] (B : P.RootPositiveForm ℤ)
    (m : ι → E)
    (hconj : ∀ i j, m j * m i * (m j)⁻¹ =
      if Even (P.pairingIn ℤ i j) then m i else (m i)⁻¹)
    (i : ι) (hi : ∃ j, B.rootLength i < B.rootLength j) : m i ^ 2 = 1 := by
  obtain ⟨j, hij, hji⟩ := exists_odd_even_pairingIn_of_short P B i hi
  exact sq_eq_one_of_signed_conjugations
    (by simpa only [if_pos hji] using hconj j i)
    (by simpa only [if_neg (Int.not_even_iff_odd.mpr hij)] using hconj i j)

omit [Finite ι] [CharZero R] in
/-- Two roots with odd Cartan pairing in both orders have equal endpoint
squares, provided the squares lie in the two-element covering kernel.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem endpoint_sq_eq_sq_of_odd_pairings [P.IsCrystallographic]
    (m : ι → E) (z : E) (hz : z ^ 2 = 1)
    (hsq : ∀ i, m i ^ 2 = 1 ∨ m i ^ 2 = z)
    (hconj : ∀ i j, m j * m i * (m j)⁻¹ =
      if Even (P.pairingIn ℤ i j) then m i else (m i)⁻¹)
    (i j : ι) (hij : Odd (P.pairingIn ℤ i j)) (hji : Odd (P.pairingIn ℤ j i)) :
    m i ^ 2 = m j ^ 2 :=
  sq_eq_sq_of_mutual_inversion (by simpa only [if_neg (Int.not_even_iff_odd.mpr hji)] using hconj j i)
    (by simpa only [if_neg (Int.not_even_iff_odd.mpr hij)] using hconj i j) (hsq i) (hsq j) hz

/-- For an irreducible root system the signed endpoint laws and invariance
under the root reflections imply equality of endpoint squares for any two
roots of the same length.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem endpoint_sq_eq_sq_of_rootLength_eq [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (B : P.RootPositiveForm ℤ)
    (m : ι → E) (z : E) (hz : z ^ 2 = 1)
    (hsq : ∀ i, m i ^ 2 = 1 ∨ m i ^ 2 = z)
    (hconj : ∀ i j, m j * m i * (m j)⁻¹ =
      if Even (P.pairingIn ℤ i j) then m i else (m i)⁻¹)
    (href : ∀ i j, m (P.reflectionPerm i j) ^ 2 = m j ^ 2)
    (i j : ι) (hij : B.rootLength i = B.rootLength j) : m i ^ 2 = m j ^ 2 := by
  have hW (g : P.weylGroup) : ∀ k, m (P.weylGroupToPerm g k) ^ 2 = m k ^ 2 := by
    obtain ⟨g, hg⟩ := g
    induction hg using RootPairing.weylGroup.induction with
    | mem l =>
      intro k
      simpa only [MonoidHom.domRestrict_apply, RootPairing.Equiv.indexHom_apply,
        RootPairing.Equiv.reflection_indexEquiv] using href l k
    | one =>
      change ∀ k, m (P.weylGroupToPerm 1 k) ^ 2 = m k ^ 2
      simp
    | mul g₁ g₂ hg₁ hg₂ h₁ h₂ =>
      let a : P.weylGroup := ⟨g₁, hg₁⟩
      let b : P.weylGroup := ⟨g₂, hg₂⟩
      intro k
      change m (P.weylGroupToPerm (a * b) k) ^ 2 = m k ^ 2
      rw [map_mul, Equiv.Perm.mul_apply, h₁, h₂]
  let F := B.toInvariantForm
  obtain ⟨g, hg⟩ : ∃ g : P.weylGroup, F.form (P.root i) (g • P.root j) ≠ 0 := by
    by_contra! h
    apply F.apply_root_ne_zero i
    rw [← LinearMap.ker_eq_top, ← top_le_iff, ← P.span_orbit_eq_top j]
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact LinearMap.mem_ker.mpr (h g)
  let k := P.weylGroupToPerm g j
  have hnonorth : F.form (P.root i) (P.root k) ≠ 0 := by
    simpa only [P.weylGroup_apply_root] using hg
  have hl : B.rootLength i = B.rootLength k := by
    rw [hij]
    apply FaithfulSMul.algebraMap_injective ℤ R
    simpa only [B.algebraMap_rootLength, RootPositiveForm.toInvariantForm_form,
      F, P.weylGroup_apply_root, k] using
      (InvariantForm.apply_weylGroup_smul (B := F) P g (P.root j) (P.root j)).symm
  suffices he : m i ^ 2 = m k ^ 2 from he.trans (hW g j)
  by_cases he : i = k
  · rw [he]
  by_cases hn : P.root i = -P.root k
  · have hn' : i = P.reflectionPerm k k := P.root.injective
      (by rw [root_reflectionPerm, reflection_apply_self, hn])
    rw [hn', href]
  have hne : P.pairingIn ℤ i k ≠ 0 := by
    intro h
    apply hnonorth
    apply (F.apply_root_root_zero_iff i k).mpr
    rw [← P.algebraMap_pairingIn ℤ, h, map_zero]
  have hpair := B.pairingIn_mul_eq_pairingIn_mul_swap i k
  rw [hl] at hpair
  have hswap := mul_right_cancel₀ (ne_of_gt (B.rootLength_pos k)) hpair
  have h := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' i k
    (fun h ↦ he (P.root.injective h)) hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  apply endpoint_sq_eq_sq_of_odd_pairings P m z hz hsq hconj i k
  all_goals
    rcases h with h | h | h | h | h | h | h | h | h | h | h <;>
      obtain ⟨ha, hb⟩ := h <;> rw [ha, hb] at hswap <;>
      first | exact (hne ha).elim | (rw [ha]; decide) | (rw [hb]; decide) | omega

/-- Outside type `G₂`, a single endpoint with nontrivial square forces
exactly the roots of maximal length to have nontrivial endpoint square.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem endpoint_sq_eq_kernel_iff_long_of_exists [P.IsNotG2] (B : P.RootPositiveForm ℤ)
    (m : ι → E) (z : E) (hz : z ^ 2 = 1) (hz1 : z ≠ 1)
    (hsq : ∀ i, m i ^ 2 = 1 ∨ m i ^ 2 = z)
    (hconj : ∀ i j, m j * m i * (m j)⁻¹ =
      if Even (P.pairingIn ℤ i j) then m i else (m i)⁻¹)
    (href : ∀ i j, m (P.reflectionPerm i j) ^ 2 = m j ^ 2)
    (hne : ∃ j, m j ^ 2 ≠ 1) (i : ι) :
    m i ^ 2 = z ↔ ∀ k, B.rootLength k ≤ B.rootLength i := by
  have hlong (j : ι) (hj : m j ^ 2 ≠ 1) (k : ι) : B.rootLength k ≤ B.rootLength j :=
    le_of_not_gt fun hk ↦ hj (endpoint_sq_eq_one_of_short P B m hconj j ⟨k, hk⟩)
  refine ⟨fun hi ↦ hlong i (fun hm ↦ hz1 (hi.symm.trans hm)), fun hi ↦ ?_⟩
  obtain ⟨j, hj⟩ := hne
  exact (endpoint_sq_eq_sq_of_rootLength_eq P B m z hz hsq hconj href i j
    (le_antisymm (hlong j hj i) (hi j))).trans ((hsq j).resolve_left hj)

private theorem odd_pairingIn_base_of_isG2 [P.IsG2] (i : ι) :
    letI := IsG2.toEmbeddedG2 (P := P)
    Odd (P.pairingIn ℤ i (EmbeddedG2.long P)) ∨ Odd (P.pairingIn ℤ i (EmbeddedG2.short P)) := by
  let := IsG2.toEmbeddedG2 (P := P)
  let := P.indexNeg
  let indices : List ι :=
    [long P, -long P, short P, -short P, shortAddLong P, -shortAddLong P,
      twoShortAddLong P, -twoShortAddLong P, threeShortAddLong P, -threeShortAddLong P,
      threeShortAddTwoLong P, -threeShortAddTwoLong P]
  have hind : indices.map P.root = EmbeddedG2.allRoots P := by
    simp [indices, EmbeddedG2.allRoots]
  have hi := EmbeddedG2.mem_allRoots P i
  rw [← hind] at hi
  obtain ⟨j, hj, he⟩ := List.mem_map.mp hi
  have hm : i ∈ indices := P.root.injective he ▸ hj
  simp only [indices, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [EmbeddedG2.pairingIn_long_short, EmbeddedG2.pairingIn_short_long] <;> decide

private theorem odd_pairingIn_swap_of_isG2 [P.IsG2] {i j : ι}
    (h : Odd (P.pairingIn ℤ i j)) : Odd (P.pairingIn ℤ j i) := by
  let := IsG2.toEmbeddedG2 (P := P)
  rcases P.forall_pairingIn_eq_swap_or with h₂ | h₃
  · have hbad := h₂ (EmbeddedG2.long P) (EmbeddedG2.short P)
    rw [EmbeddedG2.pairingIn_long_short, EmbeddedG2.pairingIn_short_long] at hbad
    omega
  · rcases h₃ i j with he | he | he
    · exact he ▸ h
    · rw [he] at h
      exact Int.Odd.of_mul_right h
    · rw [he]
      exact Int.odd_mul.mpr ⟨by decide, h⟩

/-- In type `G₂`, the endpoint square is constant on all roots. Thus
nontriviality on one root forces metaplecticity of every root.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem endpoint_sq_eq_sq_of_isG2 [P.IsG2]
    (m : ι → E) (z : E) (hz : z ^ 2 = 1)
    (hsq : ∀ i, m i ^ 2 = 1 ∨ m i ^ 2 = z)
    (hconj : ∀ i j, m j * m i * (m j)⁻¹ =
      if Even (P.pairingIn ℤ i j) then m i else (m i)⁻¹)
    (i j : ι) : m i ^ 2 = m j ^ 2 := by
  let := IsG2.toEmbeddedG2 (P := P)
  have hpair (a b : ι) (h : Odd (P.pairingIn ℤ a b)) : m a ^ 2 = m b ^ 2 :=
    endpoint_sq_eq_sq_of_odd_pairings P m z hz hsq hconj a b h (odd_pairingIn_swap_of_isG2 P h)
  have hbase : m (EmbeddedG2.short P) ^ 2 = m (EmbeddedG2.long P) ^ 2 := by
    apply hpair
    rw [EmbeddedG2.pairingIn_short_long]
    decide
  have hall (a : ι) : m a ^ 2 = m (EmbeddedG2.long P) ^ 2 := by
    rcases odd_pairingIn_base_of_isG2 P a with h | h
    · exact hpair a _ h
    · exact (hpair a _ h).trans hbase
  exact (hall i).trans (hall j).symm

end Langlands.RealCoveringGroups
