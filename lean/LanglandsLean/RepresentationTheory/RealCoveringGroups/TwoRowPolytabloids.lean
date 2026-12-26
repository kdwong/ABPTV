import LanglandsLean.RepresentationTheory.RealCoveringGroups.TwoRowDeletionSpan

/-! # The irreducible two-row deletion kernel and exterior tensors -/

noncomputable section

open Set
open scoped BigOperators InnerProductSpace

namespace Langlands.RealCoveringGroups
open TwoRowColumns

variable {ι : Type*} {k : ℕ} [Fintype ι] [DecidableEq ι] {a b : ι}

/-- The symmetric group acts on subset coefficients by substitution of the
inverse permutation.

Blueprint: unitary_shimura.two_row_polytabloids
-/
def unsignedSubsetRepresentation (j : ℕ) :
    Representation ℂ (Equiv.Perm ι) (powersetCard ι j → ℂ) where
  toFun σ :=
    { toFun := fun f S ↦ f (powersetCard.map j σ.symm.toEmbedding S)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext S
    change f _ = f S
    congr 1
    apply Subtype.ext
    exact Finset.map_refl
  map_mul' σ τ := by
    apply LinearMap.ext
    intro f
    funext S
    change f _ = f _
    congr 1
    apply Subtype.ext
    simp only [powersetCard.val_map, Finset.map_map]
    rfl

/-- The kernel of deletion, with its symmetric-group action.

Blueprint: unitary_shimura.two_row_polytabloids
-/
def twoRowDeletionKernel (j : ℕ) :
    Subrepresentation (unsignedSubsetRepresentation (ι := ι) (j + 1)) where
  toSubmodule := LinearMap.ker (subsetDeletion j)
  apply_mem_toSubmodule σ := by
    intro f hf
    change subsetDeletion j f = 0 at hf
    change subsetDeletion j (fun S ↦ f (powersetCard.map (j + 1) σ.symm.toEmbedding S)) = 0
    rw [subsetDeletion_precomp_perm, hf]
    rfl

omit [Fintype ι] in
private theorem unsignedSubsetRepresentation_single (σ : Equiv.Perm ι)
    (S : powersetCard ι k) :
    unsignedSubsetRepresentation k σ (Pi.single S 1) =
      Pi.single (powersetCard.map k σ.toEmbedding S) 1 := by
  funext T
  let e := subsetPermutation k σ
  change (Pi.single S (1 : ℂ) : powersetCard ι k → ℂ) (e.symm T) =
    (Pi.single (e S) (1 : ℂ) : powersetCard ι k → ℂ) T
  by_cases h : T = e S
  · subst T
    simp
  · have hn : e.symm T ≠ S := fun he ↦ h (e.symm_apply_eq.mp he)
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hn]

private def columnTransposition (p : Fin k × Bool ↪ ι) (j : Fin k) : Equiv.Perm ι :=
  Equiv.swap (p (j, false)) (p (j, true))

omit [Fintype ι] in
private theorem columnTransposition_apply (p : Fin k × Bool ↪ ι)
    (j : Fin k) (ε : Fin k → Bool) (i : Fin k) :
    columnTransposition p j (p (i, ε i)) = p (i, toggle j ε i) := by
  by_cases h : i = j
  · subst i
    cases he : ε j <;> simp [columnTransposition, toggle, he]
  · have hne (b : Bool) : p (i, ε i) ≠ p (j, b) := fun he ↦
      h (congrArg Prod.fst (p.injective he))
    simp [columnTransposition, Equiv.swap_apply_of_ne_of_ne (hne false) (hne true), toggle, h]

omit [Fintype ι] in
private theorem columnTransposition_map_transversal (p : Fin k × Bool ↪ ι)
    (j : Fin k) (ε : Fin k → Bool) :
    powersetCard.map k (columnTransposition p j).toEmbedding (transversal p ε) =
      transversal p (toggle j ε) := by
  apply Subtype.ext
  ext x
  simp only [powersetCard.val_map, Finset.mem_map_equiv, mem_transversal,
    Equiv.eq_symm_apply, columnTransposition_apply]

omit [Fintype ι] in
private theorem unsignedSubsetRepresentation_columnTransposition_polytabloid
    (p : Fin k × Bool ↪ ι) (j : Fin k) :
    unsignedSubsetRepresentation k (columnTransposition p j) (twoRowPolytabloid p) =
      -twoRowPolytabloid p := by
  rw [twoRowPolytabloid, map_sum, ← Finset.sum_neg_distrib]
  simp only [map_smul, unsignedSubsetRepresentation_single, columnTransposition_map_transversal]
  have h := Equiv.sum_comp (toggle j) (fun ε : Fin k → Bool ↦
    -(columnSign ε • (Pi.single (transversal p ε) 1 : powersetCard ι k → ℂ)))
  simpa only [Function.comp_def, columnSign_toggle, neg_smul, neg_neg] using h

omit [Fintype ι] in
/-- A transposition of two coordinates outside a two-row polytabloid's
columns fixes the polytabloid. -/
theorem unsignedSubsetRepresentation_swap_polytabloid_of_disjoint
    (p : Fin k × Bool ↪ ι) (a b : ι)
    (ha : ∀ j, p j ≠ a) (hb : ∀ j, p j ≠ b) :
    unsignedSubsetRepresentation k (Equiv.swap a b) (twoRowPolytabloid p) =
      twoRowPolytabloid p := by
  rw [twoRowPolytabloid, map_sum]
  apply Finset.sum_congr rfl
  intro ε _
  rw [map_smul, unsignedSubsetRepresentation_single]
  congr 2
  apply Subtype.ext
  change (transversal p ε).val.map (Equiv.swap a b).toEmbedding = (transversal p ε).val
  simp only [transversal, powersetCard.val_ofFinEmb, Finset.map_map]
  congr 1
  ext j
  exact Equiv.swap_apply_of_ne_of_ne (ha (j, ε j)) (hb (j, ε j))

/-- The polytabloid of the first $k+1$ disjoint pairs affords the negative
eigenvalue on their transpositions and the positive eigenvalue on all
remaining pair transpositions. -/
theorem exists_twoRowDeletionKernel_pair_eigenvector {r : ℕ}
    (p : Fin r × Bool ↪ ι) (hk : k + 1 ≤ r) :
    ∃ v : (twoRowDeletionKernel (ι := ι) k).toSubmodule, v ≠ 0 ∧ ∀ j : Fin r,
      (twoRowDeletionKernel (ι := ι) k).toRepresentation
        (Equiv.swap (p (j, false)) (p (j, true))) v =
          (if j.val < k + 1 then (-1 : ℂ) else 1) • v := by
  classical
  let q : Fin (k + 1) × Bool ↪ ι :=
    ⟨fun j ↦ p (Fin.castLE hk j.1, j.2), fun x y h ↦ by
      have he := p.injective h
      exact Prod.ext (Fin.ext (congrArg (fun u : Fin r × Bool ↦ u.1.val) he))
        (congrArg (fun u : Fin r × Bool ↦ u.2) he)⟩
  let v : (twoRowDeletionKernel (ι := ι) k).toSubmodule :=
    ⟨twoRowPolytabloid q, LinearMap.mem_ker.mpr (subsetDeletion_twoRowPolytabloid q)⟩
  refine ⟨v, fun h ↦ twoRowPolytabloid_ne_zero q (congrArg Subtype.val h), fun j ↦ ?_⟩
  apply Subtype.ext
  change unsignedSubsetRepresentation (k + 1) (Equiv.swap (p (j, false)) (p (j, true)))
    (twoRowPolytabloid q) = (if j.val < k + 1 then (-1 : ℂ) else 1) • twoRowPolytabloid q
  split_ifs with hj
  · let i : Fin (k + 1) := ⟨j.val, hj⟩
    have he : Fin.castLE hk i = j := Fin.ext rfl
    have hq : columnTransposition q i = Equiv.swap (p (j, false)) (p (j, true)) := by
      change Equiv.swap (p (Fin.castLE hk i, false)) (p (Fin.castLE hk i, true)) = _
      rw [he]
    rw [← hq, unsignedSubsetRepresentation_columnTransposition_polytabloid, neg_one_smul]
  · rw [one_smul]
    apply unsignedSubsetRepresentation_swap_polytabloid_of_disjoint
    all_goals
      intro i he
      have hval := congrArg (fun u : Fin r × Bool ↦ u.1.val) (p.injective he)
      exact hj (hval ▸ i.1.isLt)

omit [Fintype ι] in
/-- At most $k$ disjoint transpositions can move a $k$-element subset. -/
theorem card_filter_swap_moves_subset_le {r : ℕ} (p : Fin r × Bool ↪ ι)
    (S : powersetCard ι k) :
    (Finset.univ.filter fun j : Fin r ↦ powersetCard.map k
      (Equiv.swap (p (j, false)) (p (j, true))).toEmbedding S ≠ S).card ≤ k := by
  classical
  let J := Finset.univ.filter fun j : Fin r ↦ powersetCard.map k
    (Equiv.swap (p (j, false)) (p (j, true))).toEmbedding S ≠ S
  have hmem (j : J) : ∃ b : Bool, p (j.val, b) ∈ S.val := by
    have hj := (Finset.mem_filter.mp j.property).2
    by_contra! h
    apply hj
    apply Subtype.ext
    ext x
    rw [powersetCard.val_map, Finset.mem_map_equiv, Equiv.symm_swap]
    by_cases h₀ : x = p (j.val, false)
    · subst x
      rw [Equiv.swap_apply_left]
      exact iff_of_false (h true) (h false)
    by_cases h₁ : x = p (j.val, true)
    · subst x
      rw [Equiv.swap_apply_right]
      exact iff_of_false (h false) (h true)
    rw [Equiv.swap_apply_of_ne_of_ne h₀ h₁]
  choose b hb using hmem
  let f : J → S.val := fun j ↦ ⟨p (j.val, b j), hb j⟩
  have hf : Function.Injective f := fun i j h ↦
    Subtype.ext (congrArg Prod.fst (p.injective (congrArg Subtype.val h)))
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, powersetCard.card_eq, J] using hcard

omit [Fintype ι] in
private theorem eq_smul_polytabloid_of_columnTranspositions (p : Fin k × Bool ↪ ι)
    (f : powersetCard ι k → ℂ)
    (hf : ∀ j, unsignedSubsetRepresentation k (columnTransposition p j) f = -f) :
    f = f (transversal p (fun _ ↦ false)) • twoRowPolytabloid p := by
  classical
  let S₀ := transversal p (fun _ ↦ false)
  have htoggle (j : Fin k) (ε : Fin k → Bool) :
      f (transversal p (toggle j ε)) = -f (transversal p ε) := by
    have h := congrFun (hf j) (transversal p ε)
    change f (powersetCard.map k (columnTransposition p j).symm.toEmbedding
      (transversal p ε)) = _ at h
    rw [show (columnTransposition p j).symm = columnTransposition p j from Equiv.symm_swap _ _,
      columnTransposition_map_transversal] at h
    exact h
  have htrans (ε : Fin k → Bool) : f (transversal p ε) = columnSign ε * f S₀ := by
    let χ (A : Finset (Fin k)) (j : Fin k) := decide (j ∈ A)
    have hχ (A : Finset (Fin k)) : f (transversal p (χ A)) = columnSign (χ A) * f S₀ := by
      induction A using Finset.induction_on with
      | empty => simp [χ, columnSign, S₀]
      | insert j A hj ih =>
        have he : χ (insert j A) = toggle j (χ A) := by
          funext i
          by_cases hi : i = j
          · subst i
            simp [χ, toggle, hj]
          · simp [χ, toggle, hi]
        rw [he, htoggle, columnSign_toggle, ih, neg_mul]
    have he : χ (Finset.univ.filter fun i ↦ ε i) = ε := by
      funext i
      cases h : ε i <;> simp [χ, h]
    rw [← he]
    exact hχ _
  funext S
  change f S = f S₀ * twoRowPolytabloid p S
  by_cases hex : ∃ ε, transversal p ε = S
  · obtain ⟨ε, rfl⟩ := hex
    rw [htrans, twoRowPolytabloid, Finset.sum_apply, Finset.sum_eq_single ε]
    · simp [mul_comm]
    · intro η _ hη
      simp [Ne.symm ((transversal_injective p).ne hη)]
    · simp
  · have hmiss : ∃ j, p (j, false) ∉ S.val ∧ p (j, true) ∉ S.val := by
      by_contra h
      have hhit (j : Fin k) : ∃ e : Bool, p (j, e) ∈ S.val := by
        by_contra! hnone
        exact h ⟨j, hnone false, hnone true⟩
      choose ε hε using hhit
      have hsub : (transversal p ε).val ⊆ S.val := by
        intro i hi
        obtain ⟨j, rfl⟩ := (mem_transversal p ε i).mp hi
        exact hε j
      exact hex ⟨ε, Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by
        rw [powersetCard.card_eq, powersetCard.card_eq]))⟩
    obtain ⟨j, hj₀, hj₁⟩ := hmiss
    have hfix : powersetCard.map k (columnTransposition p j).symm.toEmbedding S = S := by
      apply Subtype.ext
      ext i
      simp only [powersetCard.val_map, Finset.mem_map_equiv, Equiv.symm_symm]
      by_cases h₀ : i = p (j, false)
      · subst i
        simp [columnTransposition, hj₀, hj₁]
      by_cases h₁ : i = p (j, true)
      · subst i
        simp [columnTransposition, hj₀, hj₁]
      simp [columnTransposition, Equiv.swap_apply_of_ne_of_ne h₀ h₁]
    have hv := congrFun (hf j) S
    change f (powersetCard.map k (columnTransposition p j).symm.toEmbedding S) = -f S at hv
    rw [hfix] at hv
    have hzero : f S = 0 := by linear_combination (1 / 2 : ℂ) * hv
    have hpoly : twoRowPolytabloid p S = 0 := by
      rw [twoRowPolytabloid, Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro ε _
      simp [Pi.single_eq_of_ne (fun he ↦ hex ⟨ε, he.symm⟩)]
    simp [hzero, hpoly]

omit [Fintype ι] in
private theorem unsignedSubsetRepresentation_polytabloid_of_extends
    (p q : Fin k × Bool ↪ ι) (σ : Equiv.Perm ι) (hσ : ∀ x, σ (p x) = q x) :
    unsignedSubsetRepresentation k σ (twoRowPolytabloid p) = twoRowPolytabloid q := by
  have hmap (ε : Fin k → Bool) :
      powersetCard.map k σ.toEmbedding (transversal p ε) = transversal q ε := by
    apply Subtype.ext
    ext x
    simp only [powersetCard.val_map, Finset.mem_map_equiv, mem_transversal, Equiv.eq_symm_apply, hσ]
  simp only [twoRowPolytabloid, map_sum, map_smul, unsignedSubsetRepresentation_single, hmap]

/-- The two-row Specht module, realized as the deletion kernel, is irreducible
when the second row is no longer than the first.

Blueprint: unitary_shimura.two_row_polytabloids
-/
theorem twoRowDeletionKernel_irreducible (hcard : 2 * (k + 1) ≤ Fintype.card ι) :
    Representation.IsIrreducible (twoRowDeletionKernel (ι := ι) k).toRepresentation := by
  classical
  obtain ⟨p⟩ : Nonempty (Fin (k + 1) × Bool ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm] using hcard)
  let S := (twoRowDeletionKernel (ι := ι) k).toSubmodule
  let ρ := (twoRowDeletionKernel (ι := ι) k).toRepresentation
  change IsSimpleOrder (Subrepresentation ρ)
  let w (q : Fin (k + 1) × Bool ↪ ι) : S :=
    ⟨twoRowPolytabloid q, subsetDeletion_twoRowPolytabloid q⟩
  have hw : w p ≠ 0 := fun h ↦ twoRowPolytabloid_ne_zero p (congrArg Subtype.val h)
  have : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⊥, ⊤, fun he ↦ hw ?_⟩
    have hm : w p ∈ (⊤ : Subrepresentation ρ) := by trivial
    rw [← he] at hm
    exact hm
  have hcyclic (L : Subrepresentation ρ) (hp : w p ∈ L.toSubmodule) : L = ⊤ := by
    have hpoly (q : Fin (k + 1) × Bool ↪ ι) : w q ∈ L.toSubmodule := by
      obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair p q p.injective q.injective
      have hperm : ρ σ (w p) = w q :=
        Subtype.ext (unsignedSubsetRepresentation_polytabloid_of_extends p q σ hσ)
      exact hperm ▸ L.apply_mem_toSubmodule σ hp
    have hmap : S ≤ L.toSubmodule.map S.subtype := by
      change LinearMap.ker (subsetDeletion k) ≤ _
      rw [← span_twoRowPolytabloids_eq_ker_subsetDeletion hcard]
      apply Submodule.span_le.mpr
      rintro _ ⟨q, rfl⟩
      exact ⟨w q, hpoly q, rfl⟩
    apply top_unique
    intro x _
    obtain ⟨y, hy, he⟩ := hmap x.property
    exact (Subtype.ext he : y = x) ▸ hy
  have hanti (j : Fin (k + 1)) : ρ (columnTransposition p j) (w p) = -w p :=
    Subtype.ext (unsignedSubsetRepresentation_columnTransposition_polytabloid p j)
  have hline (x : S) (hx : ∀ j, ρ (columnTransposition p j) x = -x) :
      ∃ c : ℂ, x = c • w p := by
    have hco (j : Fin (k + 1)) :
        unsignedSubsetRepresentation (k + 1) (columnTransposition p j) x.val = -x.val :=
      congrArg Subtype.val (hx j)
    exact ⟨_, Subtype.ext (eq_smul_polytabloid_of_columnTranspositions p x.val hco)⟩
  refine ⟨fun L ↦ ?_⟩
  obtain ⟨L', hcompl⟩ := exists_isCompl L
  have hsup : L.toSubmodule ⊔ L'.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hcompl.sup_eq_top
  have hinf : L.toSubmodule ⊓ L'.toSubmodule = ⊥ :=
    congrArg Subrepresentation.toSubmodule hcompl.inf_eq_bot
  have hm : w p ∈ L.toSubmodule ⊔ L'.toSubmodule := by rw [hsup]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hm
  have hsplit (j : Fin (k + 1)) :
      ρ (columnTransposition p j) y = -y ∧ ρ (columnTransposition p j) z = -z := by
    let g := ρ (columnTransposition p j)
    have hsum : (g y + y) + (g z + z) = 0 := by
      calc
        (g y + y) + (g z + z) = (g y + g z) + (y + z) := by abel
        _ = 0 := by rw [← map_add, hyz, hanti j, neg_add_cancel]
    have hy' : g y + y ∈ L.toSubmodule := L.toSubmodule.add_mem
      (L.apply_mem_toSubmodule (columnTransposition p j) hy) hy
    have hz' : g z + z ∈ L'.toSubmodule := L'.toSubmodule.add_mem
      (L'.apply_mem_toSubmodule (columnTransposition p j) hz) hz
    have he : g y + y = -(g z + z) := eq_neg_of_add_eq_zero_left hsum
    have hyz' : g y + y ∈ L.toSubmodule ⊓ L'.toSubmodule :=
      ⟨hy', he ▸ L'.toSubmodule.neg_mem hz'⟩
    rw [hinf, Submodule.mem_bot] at hyz'
    rw [hyz', zero_add] at hsum
    exact ⟨eq_neg_of_add_eq_zero_left hyz', eq_neg_of_add_eq_zero_left hsum⟩
  by_cases hy₀ : y = 0
  · have hzv : z = w p := by simpa [hy₀] using hyz
    have htop := hcyclic L' (hzv ▸ hz)
    exact Or.inl (by simpa [htop] using hcompl.inf_eq_bot)
  · obtain ⟨c, hc⟩ := hline y (fun j ↦ (hsplit j).1)
    have hc₀ : c ≠ 0 := fun he ↦ hy₀ (by simpa [he] using hc)
    have hmem := L.toSubmodule.smul_mem c⁻¹ hy
    rw [hc, smul_smul, inv_mul_cancel₀ hc₀, one_smul] at hmem
    exact Or.inr (hcyclic L hmem)

section Exterior

variable [LinearOrder ι]

open Module
open scoped TensorProduct

local notation "E" => (ι → ℂ)
local notation "W[" j "]" => (⋀[ℂ]^j E)
local notation "e[" j "]" => Basis.exteriorPower j (Pi.basisFun ℂ ι)

/-- The diagonal exterior-tensor coordinates in the standard exterior basis.

Blueprint: unitary_shimura.two_row_polytabloids
-/
def exteriorTensorDiagonal (j : ℕ) :
    (W[j] ⊗[ℂ] W[j]) →ₗ[ℂ] (powersetCard ι j → ℂ) :=
  LinearMap.pi fun S ↦ (Basis.tensorProduct e[j] e[j]).coord (S, S)

omit [DecidableEq ι] in
private theorem exists_exteriorPower_basis_sign (f : Fin k ↪ ι) :
    ∃ s : ℤˣ, exteriorPower.ιMulti ℂ k (fun j ↦ Pi.basisFun ℂ ι (f j)) =
      ((s : ℤ) : ℂ) • e[k] (powersetCard.ofFinEmb k ι f) := by
  let S := powersetCard.ofFinEmb k ι f
  let r := powersetCard.orderIsoOfFin S
  let e : Fin k ≃ S.val := Equiv.ofBijective
    (fun j ↦ ⟨f j, (powersetCard.mem_ofFinEmb_iff_mem_range k ι f (f j)).mpr ⟨j, rfl⟩⟩)
    (by
      constructor
      · intro i j h
        exact f.injective (congrArg Subtype.val h)
      · intro i
        obtain ⟨j, hj⟩ := (powersetCard.mem_ofFinEmb_iff_mem_range k ι f i.val).mp i.property
        exact ⟨j, Subtype.ext hj⟩)
  let σ : Equiv.Perm (Fin k) := e.trans r.toEquiv.symm
  have hσ (j : Fin k) : (r (σ j) : ι) = f j := by
    change ((r.toEquiv (r.toEquiv.symm (e j))) : ι) = _
    rw [Equiv.apply_symm_apply]
    rfl
  refine ⟨Equiv.Perm.sign σ, ?_⟩
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  let z := exteriorPower.ιMulti ℂ k (fun j ↦ Pi.basisFun ℂ ι (r j))
  change _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) • z
  calc
    _ = Equiv.Perm.sign σ • z := by
      simpa only [Function.comp_def, hσ] using
        (exteriorPower.ιMulti ℂ k).map_perm (fun j ↦ Pi.basisFun ℂ ι (r j)) σ
    _ = _ := (Int.cast_smul_eq_zsmul ℂ (Equiv.Perm.sign σ : ℤ) z).symm

/-- For disjoint coordinate pairs, the exterior tensor square of the wedge
of the vectors with coordinates \(1\) and \(\pm\mathrm{i}\) has the
associated two-row polytabloid as its diagonal.

Blueprint: unitary_shimura.two_row_polytabloids
-/
theorem exteriorTensorDiagonal_isotropicWedgeSquare (p : Fin k × Bool ↪ ι)
    (c : Fin k → ℂ) (hc : ∀ j, c j * c j = -1) :
    let w := exteriorPower.ιMulti ℂ k (fun j ↦
      Pi.basisFun ℂ ι (p (j, false)) + c j • Pi.basisFun ℂ ι (p (j, true)))
    exteriorTensorDiagonal k (w ⊗ₜ[ℂ] w) = twoRowPolytabloid p := by
  classical
  let w := exteriorPower.ιMulti ℂ k (fun j ↦
    Pi.basisFun ℂ ι (p (j, false)) + c j • Pi.basisFun ℂ ι (p (j, true)))
  let a (j : Fin k) (d : Bool) : ℂ := if d then c j else 1
  let v (j : Fin k) (d : Bool) : E := a j d • Pi.basisFun ℂ ι (p (j, d))
  have hsum (j : Fin k) : (∑ d, v j d) =
      Pi.basisFun ℂ ι (p (j, false)) + c j • Pi.basisFun ℂ ι (p (j, true)) := by
    rw [Fintype.sum_bool]
    simp [v, a, add_comm]
  have hsign (ε : Fin k → Bool) :
      ∃ s : ℤˣ, exteriorPower.ιMulti ℂ k (fun j ↦ Pi.basisFun ℂ ι (p (j, ε j))) =
        ((s : ℤ) : ℂ) • e[k] (transversal p ε) :=
    exists_exteriorPower_basis_sign
      ⟨fun j ↦ p (j, ε j), fun _ _ h ↦ congrArg Prod.fst (p.injective h)⟩
  choose s hs using hsign
  let ζ (ε : Fin k → Bool) : ℂ := (∏ j, a j (ε j)) * ((s ε : ℤ) : ℂ)
  have hw : w = ∑ ε : Fin k → Bool, ζ ε • e[k] (transversal p ε) := by
    have h := (exteriorPower.ιMulti ℂ k).toMultilinearMap.map_sum v
    change exteriorPower.ιMulti ℂ k (fun j ↦ ∑ d, v j d) =
      ∑ ε : Fin k → Bool, exteriorPower.ιMulti ℂ k (fun j ↦ v j (ε j)) at h
    simp_rw [hsum] at h
    change w = _ at h
    rw [h]
    apply Finset.sum_congr rfl
    intro ε _
    dsimp only [v, ζ]
    rw [AlternatingMap.map_smul_univ, hs, smul_smul]
  have hζ (ε : Fin k → Bool) : ζ ε * ζ ε = columnSign ε := by
    have hs₂ : ((s ε : ℤ) : ℂ) * ((s ε : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (s ε) with h | h <;> norm_num [h]
    dsimp only [ζ]
    rw [mul_mul_mul_comm, hs₂, mul_one, ← Finset.prod_mul_distrib, columnSign]
    apply Finset.prod_congr rfl
    intro j _
    cases ε j <;> simp [a, hc j]
  have hwcoord (S : powersetCard ι k) :
      e[k].repr w S = ∑ ε : Fin k → Bool, if S = transversal p ε then ζ ε else 0 := by
    change e[k].coord S w = _
    rw [hw, map_sum]
    apply Finset.sum_congr rfl
    intro ε _
    simp only [map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> simp_all
  have hpcoord (S : powersetCard ι k) :
      twoRowPolytabloid p S =
        ∑ ε : Fin k → Bool, if S = transversal p ε then columnSign ε else 0 := by
    rw [twoRowPolytabloid, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro ε _
    by_cases h : S = transversal p ε <;> simp [h]
  change exteriorTensorDiagonal k (w ⊗ₜ[ℂ] w) = _
  ext S
  simp only [exteriorTensorDiagonal, LinearMap.pi_apply, Basis.coord_apply,
    Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, hwcoord, hpcoord]
  by_cases hS : ∃ ε, S = transversal p ε
  · obtain ⟨ε, rfl⟩ := hS
    have hsingle (f : (Fin k → Bool) → ℂ) :
        (∑ η : Fin k → Bool, if transversal p ε = transversal p η then f η else 0) = f ε := by
      rw [Finset.sum_eq_single ε]
      · simp
      · intro η _ hη
        exact if_neg ((transversal_injective p).ne hη.symm)
      · simp
    rw [hsingle, hsingle, hζ]
  · push Not at hS
    simp [hS]

end Exterior

end Langlands.RealCoveringGroups
