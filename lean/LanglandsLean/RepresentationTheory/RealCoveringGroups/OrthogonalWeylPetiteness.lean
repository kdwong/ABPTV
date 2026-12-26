import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalWeylCartan

/-! # Petiteness of the signed subset representations in types B and D -/

noncomputable section

open Function Set Module RootPairing

namespace Langlands.RealCoveringGroups
open ClassicalWeylCoordinates

section OrthogonalWeylPetiteness

open Equiv Representation

local notation "X[" n "," k "]" => (Set.powersetCard (Fin n) k → ℂ)
local notation "Q[" n "," k "]" => signedSubsetRepresentation (ι := Fin n) k
local notation "U[" n "]" => SemidirectProduct.inr (φ := coordinateSignAction (Fin n))
local notation "D[" n "]" => SemidirectProduct.inl (φ := coordinateSignAction (Fin n))

private theorem swap_classical_eq {I : Type*} [DecidableEq I] (a b : I) :
    @swap I (fun x y ↦ Classical.propDecidable (x = y)) a b = swap a b :=
  congrArg (fun d : DecidableEq I ↦ @swap I d a b) (Subsingleton.elim _ _)

private theorem flip_classical_eq {I : Type*} [DecidableEq I] (a : I) :
    @Pi.mulSingle I (fun _ ↦ ℤˣ) _ (fun x y ↦ Classical.propDecidable (x = y)) a (-1) =
      Pi.mulSingle a (-1 : ℤˣ) :=
  congrArg (fun d : DecidableEq I ↦ @Pi.mulSingle I (fun _ ↦ ℤˣ) _ d a (-1)) (Subsingleton.elim _ _)

private theorem unsignedSubsetRepresentation_eq_signed_inr {n k : ℕ} (g : Perm (Fin n)) :
    unsignedSubsetRepresentation k g = Q[n,k] (U[n] g) := by
  apply LinearMap.ext
  intro v
  funext S
  simp only [signedSubsetRepresentation_apply, SemidirectProduct.left_inr,
    SemidirectProduct.right_inr, subsetSign_one, one_mul]
  rfl

private theorem signedSubset_ordered_consecutive_eq_zero {n k : ℕ} (i j : Fin n)
    (h : i.val + 1 = j.val) (v : X[n+1,k])
    (hi : Q[n+1,k] (U[n+1] (swap i.castSucc i.succ)) v = -v)
    (hj : Q[n+1,k] (U[n+1] (swap j.castSucc j.succ)) v = -v) : v = 0 := by
  have hmid : i.succ = j.castSucc := Fin.ext h
  have hbc : i.succ ≠ j.succ := fun he ↦ by
    have hv := congrArg Fin.val he
    simp only [Fin.val_succ] at hv
    omega
  have hac : i.castSucc ≠ j.succ := fun he ↦ by
    have hv := congrArg Fin.val he
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    omega
  apply signedSubsetRepresentation_eq_zero_of_adjacent_swaps
    k i.castSucc i.succ j.succ hbc hac v
  · rwa [swap_classical_eq]
  · rwa [swap_classical_eq, hmid]

private theorem signedSubset_consecutive_eq_zero {n k : ℕ} (i j : Fin n)
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) (v : X[n+1,k])
    (hi : Q[n+1,k] (U[n+1] (swap i.castSucc i.succ)) v = -v)
    (hj : Q[n+1,k] (U[n+1] (swap j.castSucc j.succ)) v = -v) : v = 0 := by
  rcases h with h | h
  · exact signedSubset_ordered_consecutive_eq_zero i j h v hi hj
  · exact signedSubset_ordered_consecutive_eq_zero j i h v hj hi

private theorem typeB_nonzero_off_diagonal {n : ℕ} {i j : Fin (n + 1)}
    (hne : i ≠ j) (h₀ : CartanMatrix.B (n + 1) i j ≠ 0) :
    i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  by_contra! h
  exact h₀ (by simp [CartanMatrix.B, Matrix.of_apply, hne, h.1, h.2])

private theorem typeB_subset_pair_eq_zero {n k : ℕ}
    (R : Fin (n + 1) → Module.End ℂ X[n+1,k])
    (hchain : ∀ i : Fin n, R i.castSucc = Q[n+1,k] (U[n+1] (swap i.castSucc i.succ)))
    (hend : ∀ i : Fin n, i.val + 1 = n → ∀ v, R i.castSucc v = -v →
      R (Fin.last n) v = -v → v = 0)
    (i j : Fin (n + 1)) (hne : i ≠ j) (h : CartanMatrix.B (n + 1) i j ≠ 0)
    (v : X[n+1,k]) (hi : R i v = -v) (hj : R j v = -v) : v = 0 := by
  have hc := typeB_nonzero_off_diagonal hne h
  revert hc hi hj
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · intro _ _ hc
    simp only [Fin.val_last] at hc
    omega
  · intro hi hj hc
    exact hend j (by simp only [Fin.val_castSucc, Fin.val_last] at hc; omega) v hj hi
  · intro hi hj hc
    exact hend i (by simp only [Fin.val_castSucc, Fin.val_last] at hc; omega) v hi hj
  · intro hi hj hc
    rw [hchain i] at hi
    rw [hchain j] at hj
    exact signedSubset_consecutive_eq_zero i j hc v hi hj

private theorem typeD_subset_pair_eq_zero {n k : ℕ} (hn : 4 ≤ n + 2)
    (R : Fin (n + 2) → Module.End ℂ X[n+2,k])
    (hchain : ∀ i : Fin (n + 1), R i.castSucc = Q[n+2,k] (U[n+2] (swap i.castSucc i.succ)))
    (hend : ∀ i : Fin (n + 1), i.val + 1 = n → ∀ v, R i.castSucc v = -v →
      R (Fin.last (n + 1)) v = -v → v = 0)
    (i j : Fin (n + 2)) (hne : i ≠ j) (h : CartanMatrix.D (n + 2) i j ≠ 0)
    (v : X[n+2,k]) (hi : R i v = -v) (hj : R j v = -v) : v = 0 := by
  revert hne h hi hj
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · intro hne
    exact (hne rfl).elim
  · intro _ h hi hj
    have hd := evenCartan n (by omega) (Fin.last (n + 1)) j.castSucc
    simp only [evenCoroot, evenRoot, Fin.lastCases_castSucc, Fin.lastCases_last, chainCoroot_fork] at hd
    have hc : j.val + 1 = n := by
      by_contra hv
      rw [if_neg hv] at hd
      exact h (by exact_mod_cast hd.symm)
    exact hend j hc v hj hi
  · intro _ h hi hj
    have hd := evenCartan n (by omega) i.castSucc (Fin.last (n + 1))
    simp only [evenCoroot, evenRoot, Fin.lastCases_castSucc, Fin.lastCases_last, forkCoroot_chain] at hd
    have hc : i.val + 1 = n := by
      by_contra hv
      rw [if_neg hv] at hd
      exact h (by exact_mod_cast hd.symm)
    exact hend i hc v hi hj
  · intro hne h hi hj
    have hd := evenCartan n (by omega) i.castSucc j.castSucc
    simp only [evenCoroot, evenRoot, Fin.lastCases_castSucc, chainCartan] at hd
    have he : CartanMatrix.D (n + 2) i.castSucc j.castSucc = CartanMatrix.A (n + 1) i j := by
      exact_mod_cast hd.symm
    have hij : i ≠ j := fun hv ↦ hne (congrArg Fin.castSucc hv)
    have hc : i.val + 1 = j.val ∨ j.val + 1 = i.val := by
      by_contra! hv
      exact h (by rw [he]; simp [CartanMatrix.A, Matrix.of_apply, hij, hv.1, hv.2])
    rw [hchain i] at hi
    rw [hchain j] at hj
    exact signedSubset_consecutive_eq_zero i j hc v hi hj

theorem typeB_signedSubset_pair_eq_zero {n k : ℕ} (i j : Fin (n + 1))
    (hne : i ≠ j) (h₀ : CartanMatrix.B (n + 1) i j ≠ 0) (v : X[n+1,k])
    (hi : Q[n+1,k] (signedChain n i) v = -v) (hj : Q[n+1,k] (signedChain n j) v = -v) :
    v = 0 := by
  refine typeB_subset_pair_eq_zero (fun u ↦ Q[n+1,k] (signedChain n u)) ?_ ?_ i j hne h₀ v hi hj
  · intro u
    simp only [signedChain, Fin.lastCases_castSucc, unsignedSwap]
  · intro u hu f hswap hflip
    have he : u.succ = Fin.last n := Fin.ext hu
    apply signedSubsetRepresentation_eq_zero_of_swap_flip k u.castSucc u.succ f
    · simpa only [signedChain, Fin.lastCases_castSucc, unsignedSwap, swap_classical_eq] using hswap
    · simpa only [signedChain, Fin.lastCases_last, lastFlip, flip_classical_eq, he] using hflip

theorem typeB_unsignedSubset_pair_eq_zero {n k : ℕ} (i j : Fin (n + 1))
    (hne : i ≠ j) (h₀ : CartanMatrix.B (n + 1) i j ≠ 0) (v : X[n+1,k])
    (hi : unsignedSubsetRepresentation k (signedChain n i).right v = -v)
    (hj : unsignedSubsetRepresentation k (signedChain n j).right v = -v) : v = 0 := by
  refine typeB_subset_pair_eq_zero (fun u ↦ unsignedSubsetRepresentation k (signedChain n u).right)
    ?_ ?_ i j hne h₀ v hi hj
  · intro u
    simpa only [signedChain, Fin.lastCases_castSucc, unsignedSwap, SemidirectProduct.right_inr] using
      (unsignedSubsetRepresentation_eq_signed_inr (k := k) (swap u.castSucc u.succ))
  · intro _ _ f _ hf
    change unsignedSubsetRepresentation k (signedChain n (Fin.last n)).right f = -f at hf
    rw [show (signedChain n (Fin.last n)).right = 1 by simp [signedChain, lastFlip],
      map_one, Module.End.one_apply] at hf
    funext S
    exact CharZero.eq_neg_self_iff.mp (congrFun hf S)

private theorem typeD_signedSubset_pair_eq_zero {n k : ℕ} (hn : 4 ≤ n + 2)
    (i j : Fin (n + 2)) (hne : i ≠ j) (h₀ : CartanMatrix.D (n + 2) i j ≠ 0)
    (v : X[n+2,k])
    (hi : Q[n+2,k] (evenChain n i).val v = -v) (hj : Q[n+2,k] (evenChain n j).val v = -v) :
    v = 0 := by
  refine typeD_subset_pair_eq_zero hn (fun u ↦ Q[n+2,k] (evenChain n u).val)
    ?_ ?_ i j hne h₀ v hi hj
  · intro u
    rw [evenChain, Fin.lastCases_castSucc]
    rfl
  · intro u hu f hswap hfork
    have he : u.succ = penultimate n := Fin.ext hu
    have hbc : u.succ ≠ Fin.last (n + 1) := by
      intro he'
      have hh := congrArg Fin.val he'
      change u.val + 1 = n + 1 at hh
      omega
    have hac : u.castSucc ≠ Fin.last (n + 1) := by
      intro he'
      have hh := congrArg Fin.val he'
      change u.val = n + 1 at hh
      omega
    apply signedSubsetRepresentation_eq_zero_of_swap_twisted_swap
      k u.castSucc u.succ (Fin.last (n + 1)) hbc hac f
    · rw [evenChain, Fin.lastCases_castSucc] at hswap
      exact hswap
    · rw [he]
      rw [evenChain, Fin.lastCases_last] at hfork
      exact hfork

private theorem typeD_unsignedSubset_pair_eq_zero {n k : ℕ} (hn : 4 ≤ n + 2)
    (i j : Fin (n + 2)) (hne : i ≠ j) (h₀ : CartanMatrix.D (n + 2) i j ≠ 0)
    (v : X[n+2,k])
    (hi : unsignedSubsetRepresentation k (evenChain n i).val.right v = -v)
    (hj : unsignedSubsetRepresentation k (evenChain n j).val.right v = -v) : v = 0 := by
  refine typeD_subset_pair_eq_zero hn (fun u ↦ unsignedSubsetRepresentation k (evenChain n u).val.right)
    ?_ ?_ i j hne h₀ v hi hj
  · intro u
    rw [evenChain, Fin.lastCases_castSucc]
    exact unsignedSubsetRepresentation_eq_signed_inr _
  · intro u hu f hswap hfork
    have he : u.succ = penultimate n := Fin.ext hu
    have hbc : u.succ ≠ Fin.last (n + 1) := by
      intro he'
      have hh := congrArg Fin.val he'
      change u.val + 1 = n + 1 at hh
      omega
    have hac : u.castSucc ≠ Fin.last (n + 1) := by
      intro he'
      have hh := congrArg Fin.val he'
      change u.val = n + 1 at hh
      omega
    have h₁ : unsignedSubsetRepresentation k (swap u.castSucc u.succ) f = -f := by
      rw [evenChain, Fin.lastCases_castSucc] at hswap
      exact hswap
    have h₂ : unsignedSubsetRepresentation k (swap u.succ (Fin.last (n + 1))) f = -f := by
      rw [he]
      rw [evenChain, Fin.lastCases_last] at hfork
      exact hfork
    rw [unsignedSubsetRepresentation_eq_signed_inr] at h₁ h₂
    apply signedSubsetRepresentation_eq_zero_of_adjacent_swaps
      k u.castSucc u.succ (Fin.last (n + 1)) hbc hac f
    · rwa [swap_classical_eq]
    · rwa [swap_classical_eq]

private theorem fin_chain_eq_first {m : ℕ} (d : Fin (m + 1) → ℤ)
    (h : ∀ i : Fin m, d i.castSucc = d i.succ) (i : Fin (m + 1)) : d i = d 0 := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i < m := by omega
    exact (h ⟨i, hi'⟩).symm.trans (ih (by omega))

section RootLengths

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base)

omit [P.IsRootSystem] in
private theorem isEmpty_embeddedG2_of_simple_rootLengths (F : P.RootPositiveForm ℤ)
    (c : ℤ) (hc : 0 < c)
    (h : ∀ i : b.support, F.rootLength (i : ι) = c ∨ F.rootLength (i : ι) = 2 * c) :
    IsEmpty P.EmbeddedG2 := by
  refine ⟨fun S ↦ ?_⟩
  obtain ⟨i, hi, hlong⟩ := F.exists_mem_support_rootLength_eq b S.long
  obtain ⟨j, hj, hshort⟩ := F.exists_mem_support_rootLength_eq b S.short
  have hp := (F.pairingIn_mul_eq_pairingIn_mul_swap S.long S.short).symm
  rw [S.pairingIn_long_short, S.pairingIn_short_long, hlong, hshort] at hp
  have h₁ : F.rootLength i = c ∨ F.rootLength i = 2 * c := h ⟨i, hi⟩
  have h₂ : F.rootLength j = c ∨ F.rootLength j = 2 * c := h ⟨j, hj⟩
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> omega

omit [Fintype ι] [P.IsRootSystem] [P.IsReduced] in
private theorem cartan_symmetrizes_rootLengths (F : P.RootPositiveForm ℤ)
    {m : ℕ} (e : b.support ≃ Fin m) (C : Matrix (Fin m) (Fin m) ℤ)
    (hC : ∀ i j, b.cartanMatrix i j = C (e i) (e j)) (i j : Fin m) :
    C i j * F.rootLength (e.symm j : ι) = C j i * F.rootLength (e.symm i : ι) := by
  have h := (F.pairingIn_mul_eq_pairingIn_mul_swap (e.symm i : ι) (e.symm j : ι)).symm
  change b.cartanMatrix (e.symm i) (e.symm j) * F.rootLength (e.symm j : ι) =
    b.cartanMatrix (e.symm j) (e.symm i) * F.rootLength (e.symm i : ι) at h
  simpa only [hC, e.apply_symm_apply] using h

omit [P.IsRootSystem] in
/-- A root system with the indicated type B Cartan matrix has no
embedded root subsystem of type G₂.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
theorem isEmpty_embeddedG2_of_typeB_cartan {n : ℕ} (e : b.support ≃ Fin (n + 1))
    (hC : ∀ i j, b.cartanMatrix i j = CartanMatrix.B (n + 1) (e i) (e j)) :
    IsEmpty P.EmbeddedG2 := by
  let F := P.posRootForm ℤ
  cases n with
  | zero =>
    apply isEmpty_embeddedG2_of_simple_rootLengths P b F (F.rootLength (e.symm 0 : ι))
      (F.rootLength_pos _)
    intro i
    have he : e i = 0 := Fin.ext (by have hi := (e i).isLt; change (e i).val = 0; omega)
    have h := congrArg (fun j : Fin 1 ↦ F.rootLength (e.symm j : ι)) he
    rw [e.symm_apply_apply] at h
    exact Or.inl h
  | succ m =>
    let d (i : Fin (m + 2)) := F.rootLength (e.symm i : ι)
    have hsym (i j : Fin (m + 2)) : CartanMatrix.B (m + 2) i j * d j =
        CartanMatrix.B (m + 2) j i * d i :=
      cartan_symmetrizes_rootLengths P b F e _ hC i j
    have hstep (i : Fin m) : d i.castSucc.castSucc = d i.succ.castSucc := by
      have hi := i.isLt
      have h₁ : CartanMatrix.B (m + 2) i.castSucc.castSucc i.succ.castSucc = -1 := by
        simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> omega
      have h₂ : CartanMatrix.B (m + 2) i.succ.castSucc i.castSucc.castSucc = -1 := by
        simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> omega
      have hh := hsym i.castSucc.castSucc i.succ.castSucc
      rw [h₁, h₂] at hh
      omega
    let j := (Fin.last m).castSucc
    let l := Fin.last (m + 1)
    have hlast : d j = 2 * d l := by
      have h₁ : CartanMatrix.B (m + 2) j l = -2 := by
        simp only [j, l, CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
        split_ifs <;> omega
      have h₂ : CartanMatrix.B (m + 2) l j = -1 := by
        simp only [j, l, CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
        split_ifs <;> omega
      have hh := hsym j l
      rw [h₁, h₂] at hh
      omega
    have hall (i : Fin (m + 2)) : d i = d l ∨ d i = 2 * d l := by
      refine Fin.lastCases (Or.inl rfl) (fun i ↦ Or.inr ?_) i
      have he := fin_chain_eq_first (fun i : Fin (m + 1) ↦ d i.castSucc) hstep i
      have hj := fin_chain_eq_first (fun i : Fin (m + 1) ↦ d i.castSucc) hstep (Fin.last m)
      exact he.trans (hj.symm.trans hlast)
    apply isEmpty_embeddedG2_of_simple_rootLengths P b F (d l) (F.rootLength_pos _)
    intro i
    simpa only [d, e.symm_apply_apply] using hall (e i)

omit [P.IsRootSystem] in
/-- A root system with the indicated type D Cartan matrix has no
embedded root subsystem of type G₂.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
theorem isEmpty_embeddedG2_of_typeD_cartan {n : ℕ} (hn : 4 ≤ n + 2)
    (e : b.support ≃ Fin (n + 2))
    (hC : ∀ i j, b.cartanMatrix i j = CartanMatrix.D (n + 2) (e i) (e j)) :
    IsEmpty P.EmbeddedG2 := by
  let F := P.posRootForm ℤ
  let d (i : Fin (n + 2)) := F.rootLength (e.symm i : ι)
  have hsym (i j : Fin (n + 2)) : CartanMatrix.D (n + 2) i j * d j =
      CartanMatrix.D (n + 2) j i * d i :=
    cartan_symmetrizes_rootLengths P b F e _ hC i j
  have hchain (i j : Fin (n + 1)) :
      CartanMatrix.D (n + 2) i.castSucc j.castSucc = CartanMatrix.A (n + 1) i j := by
    have h := evenCartan n (by omega) i.castSucc j.castSucc
    simp only [evenCoroot, evenRoot, Fin.lastCases_castSucc, chainCartan] at h
    exact_mod_cast h.symm
  have hstep (i : Fin n) : d i.castSucc.castSucc = d i.succ.castSucc := by
    have h₁ : CartanMatrix.A (n + 1) i.castSucc i.succ = -1 := by
      simp [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
    have h₂ : CartanMatrix.A (n + 1) i.succ i.castSucc = -1 := by
      simp [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
    have hh := hsym i.castSucc.castSucc i.succ.castSucc
    rw [hchain, hchain, h₁, h₂] at hh
    omega
  let j : Fin (n + 1) := ⟨n - 1, by omega⟩
  have hj : j.val + 1 = n := by dsimp [j]; omega
  have hfork : d (Fin.last (n + 1)) = d j.castSucc := by
    have h₁ := evenCartan n (by omega) j.castSucc (Fin.last (n + 1))
    have h₂ := evenCartan n (by omega) (Fin.last (n + 1)) j.castSucc
    simp only [evenCoroot, evenRoot, Fin.lastCases_castSucc, Fin.lastCases_last,
      forkCoroot_chain, chainCoroot_fork, if_pos hj] at h₁ h₂
    have h₁' : CartanMatrix.D (n + 2) j.castSucc (Fin.last (n + 1)) = -1 := by exact_mod_cast h₁.symm
    have h₂' : CartanMatrix.D (n + 2) (Fin.last (n + 1)) j.castSucc = -1 := by exact_mod_cast h₂.symm
    have hh := hsym j.castSucc (Fin.last (n + 1))
    rw [h₁', h₂'] at hh
    omega
  have hall (i : Fin (n + 2)) : d i = d 0 := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · exact hfork.trans (fin_chain_eq_first (fun i : Fin (n + 1) ↦ d i.castSucc) hstep j)
    · exact fin_chain_eq_first (fun i : Fin (n + 1) ↦ d i.castSucc) hstep i
  apply isEmpty_embeddedG2_of_simple_rootLengths P b F (d 0) (F.rootLength_pos _)
  intro i
  exact Or.inl (by simpa only [d, e.symm_apply_apply] using hall (e i))

end RootLengths

section BasedPetiteness

/-- The type B chain reflection is the ordinary adjacent transposition.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
theorem typeBStandardSimpleReflection_castSucc (n : ℕ) (i : Fin n) :
    typeBStandardSimpleReflection n i.castSucc = ⟨1, Equiv.swap i.castSucc i.succ⟩ := by
  simpa only [typeBStandardSimpleReflection, signedChain, Fin.lastCases_castSucc] using
    (show unsignedSwap n i = ⟨1, Equiv.swap i.castSucc i.succ⟩ by rfl)

/-- The last simple reflection of type B changes the last coordinate's sign.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
theorem typeBStandardSimpleReflection_last (n : ℕ) :
    typeBStandardSimpleReflection n (Fin.last n) =
      ⟨Pi.mulSingle (Fin.last n) (-1 : ℤˣ), 1⟩ := by
  simpa only [typeBStandardSimpleReflection, signedChain, Fin.lastCases_last] using
    (show lastFlip n = ⟨Pi.mulSingle (Fin.last n) (-1 : ℤˣ), 1⟩ by rfl)

/-- The type D chain reflection is the ordinary adjacent transposition.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
theorem typeDStandardSimpleReflection_castSucc (n : ℕ) (i : Fin (n + 1)) :
    (typeDStandardSimpleReflection n i.castSucc).val = ⟨1, Equiv.swap i.castSucc i.succ⟩ := by
  simpa only [typeDStandardSimpleReflection, evenChain, Fin.lastCases_castSucc] using
    (show (evenSignedUnsigned (Equiv.swap i.castSucc i.succ)).val =
      ⟨1, Equiv.swap i.castSucc i.succ⟩ by rfl)

/-- The type D fork reflection interchanges the last two coordinates
and changes both signs.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
theorem typeDStandardSimpleReflection_last (n : ℕ) :
    (typeDStandardSimpleReflection n (Fin.last (n + 1))).val =
      ⟨Pi.mulSingle (Fin.last n).castSucc (-1 : ℤˣ) * Pi.mulSingle (Fin.last (n + 1)) (-1 : ℤˣ),
        Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))⟩ := by
  simp only [typeDStandardSimpleReflection, evenChain, Fin.lastCases_last, forkSwap,
    Subgroup.coe_mul, doubleFlip, evenSignedUnsigned, MonoidHom.codRestrict_apply, penultimate]
  exact (SemidirectProduct.mk_eq_inl_mul_inr _ _).symm

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base)

theorem petite_of_labelled_pair_test {m : ℕ} {G V : Type*}
    [Group G] [AddCommGroup V] [Module ℂ V]
    (e : b.support ≃ Fin m) (C : Matrix (Fin m) (Fin m) ℤ)
    (hC : ∀ i j, b.cartanMatrix i j = C (e i) (e j)) (g : Fin m → G)
    (q : G ≃* P.weylGroup) (hq : ∀ i : b.support, q (g (e i)) = weylGroup.ofIdx P i)
    (hG₂ : IsEmpty P.EmbeddedG2) (ρ : Representation ℂ G V)
    (ht : ∀ i j : Fin m, i ≠ j → C i j ≠ 0 → ∀ v : V,
      ρ (g i) v = -v → ρ (g j) v = -v → v = 0) :
    IsPetiteWeylRepresentation P b (ρ.comp q.symm.toMonoidHom) := by
  refine ⟨?_, fun S ↦ (hG₂.false S).elim⟩
  intro i hi j hj ha hz
  let u : b.support := ⟨i, hi⟩
  let w : b.support := ⟨j, hj⟩
  have huw : u ≠ w := by
    intro he
    have hij : i = j := congrArg Subtype.val he
    subst j
    exact (ha.1.injective.ne (show (0 : Fin 2) ≠ 1 by decide)) (by simp)
  have hc : C (e u) (e w) ≠ 0 := fun he ↦ ha.2
    (b.cartanMatrix_apply_eq_zero_iff_pairing.mp ((hC u w).trans he))
  obtain ⟨v, hv, hvi, hvj⟩ := (containsRootPairSign_iff_exists_eigenvector P _ i j).mp hz
  change ρ (q.symm (weylGroup.ofIdx P i)) v = -v at hvi
  change ρ (q.symm (weylGroup.ofIdx P j)) v = -v at hvj
  rw [← (show q (g (e u)) = weylGroup.ofIdx P i from hq u), q.symm_apply_apply] at hvi
  rw [← (show q (g (e w)) = weylGroup.ofIdx P j from hq w), q.symm_apply_apply] at hvj
  exact hv (ht (e u) (e w) (e.injective.ne huw) hc v hvi hvj)

theorem petite_comp_subrepresentation {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (S : Subrepresentation ρ) (f : P.weylGroup →* G)
    (h : IsPetiteWeylRepresentation P b (ρ.comp f)) :
    IsPetiteWeylRepresentation P b (S.toRepresentation.comp f) := by
  have transfer (i j : ι) (hij : ContainsRootPairSign P (S.toRepresentation.comp f) i j) :
      ContainsRootPairSign P (ρ.comp f) i j := by
    obtain ⟨v, hv, hi, hj⟩ :=
      (containsRootPairSign_iff_exists_eigenvector P _ i j).mp hij
    exact (containsRootPairSign_iff_exists_eigenvector P _ i j).mpr
      ⟨v.val, fun hz ↦ hv (Subtype.ext hz), congrArg Subtype.val hi, congrArg Subtype.val hj⟩
  exact ⟨fun i hi j hj ha hz ↦ h.1 i hi j hj ha (transfer i j hz),
    fun T i j hi hj ha hz ↦ h.2 T i j hi hj ha (transfer i j hz)⟩

set_option maxHeartbeats 1200000 in
/-- Under the based type B Weyl identification, the signed subset
representations and the two-row deletion representations pulled
back from the permutation group are petite.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
theorem exists_typeB_weylEquiv_signedSubset_and_twoRow_petite {n : ℕ}
    (e : b.support ≃ Fin (n + 1))
    (hC : ∀ i j, b.cartanMatrix i j = CartanMatrix.B (n + 1) (e i) (e j)) :
    ∃ q : SignedPermutation (Fin (n + 1)) ≃* P.weylGroup,
      (∀ i : b.support, q (signedChain n (e i)) = weylGroup.ofIdx P i) ∧
      (∀ k, IsPetiteWeylRepresentation P b (Q[n+1,k].comp q.symm.toMonoidHom)) ∧
      (∀ k, IsPetiteWeylRepresentation P b ((twoRowDeletionKernel (ι := Fin (n + 1)) k).toRepresentation.comp
        (SemidirectProduct.rightHom.comp q.symm.toMonoidHom))) := by
  obtain ⟨q, hq⟩ := exists_weylEquiv_signedChain P b e 1 2 (by norm_num) (by norm_num)
    (fun i j ↦ (signedCartanB n (e i) (e j)).trans
      ((pairing_eq_of_hasCartanType P b (t := .B (n + 1)) e hC i j)).symm)
  let hG₂ := isEmpty_embeddedG2_of_typeB_cartan P b e hC
  refine ⟨q, hq, ?_, ?_⟩
  · intro k
    exact petite_of_labelled_pair_test P b e _ hC (signedChain n) q hq hG₂ Q[n+1,k]
      typeB_signedSubset_pair_eq_zero
  · intro k
    apply petite_comp_subrepresentation P b
    have hu := petite_of_labelled_pair_test P b e _ hC (signedChain n) q hq hG₂
      ((unsignedSubsetRepresentation (ι := Fin (n + 1)) (k + 1)).comp SemidirectProduct.rightHom)
      typeB_unsignedSubset_pair_eq_zero
    exact hu

set_option maxHeartbeats 1400000 in
/-- Under the based type D Weyl identification, the even signed
restrictions of signed subset representations, their middle
complement eigenspaces, and the two-row deletion representations
pulled back from the permutation group are petite.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
theorem exists_typeD_weylEquiv_signedSubset_and_twoRow_petite {n : ℕ} (hn : 4 ≤ n + 2)
    (e : b.support ≃ Fin (n + 2))
    (hC : ∀ i j, b.cartanMatrix i j = CartanMatrix.D (n + 2) (e i) (e j)) :
    ∃ q : evenSignedPermutation (ι := Fin (n + 2)) ≃* P.weylGroup,
      (∀ i : b.support, q (evenChain n (e i)) = weylGroup.ofIdx P i) ∧
      let f := (evenSignedPermutation (ι := Fin (n + 2))).subtype.comp q.symm.toMonoidHom
      (∀ k, IsPetiteWeylRepresentation P b (Q[n+2,k].comp f)) ∧
      (∀ k (hk : 2 * k = Fintype.card (Fin (n + 2))) (a : ℂ),
        IsPetiteWeylRepresentation P b
          ((evenSignedSubsetEigenspace (ι := Fin (n + 2)) k hk a).toRepresentation.comp q.symm.toMonoidHom)) ∧
      (∀ k, IsPetiteWeylRepresentation P b ((twoRowDeletionKernel (ι := Fin (n + 2)) k).toRepresentation.comp
        (SemidirectProduct.rightHom.comp f))) := by
  obtain ⟨q, hq⟩ := exists_weylEquiv_typeD P b hn e hC
  let hG₂ := isEmpty_embeddedG2_of_typeD_cartan P b hn e hC
  let H := evenSignedPermutation (ι := Fin (n + 2))
  have hs (k : ℕ) : IsPetiteWeylRepresentation P b
      ((Q[n+2,k].comp H.subtype).comp q.symm.toMonoidHom) :=
    petite_of_labelled_pair_test P b e _ hC (evenChain n) q hq hG₂
      (Q[n+2,k].comp H.subtype) (typeD_signedSubset_pair_eq_zero hn)
  refine ⟨q, hq, hs, ?_, ?_⟩
  · intro k hk a
    exact petite_comp_subrepresentation P b (evenSignedSubsetEigenspace k hk a) q.symm.toMonoidHom (hs k)
  · intro k
    apply petite_comp_subrepresentation P b
    have hu := petite_of_labelled_pair_test P b e _ hC (evenChain n) q hq hG₂
      ((unsignedSubsetRepresentation (ι := Fin (n + 2)) (k + 1)).comp
        (SemidirectProduct.rightHom.comp H.subtype)) (typeD_unsignedSubset_pair_eq_zero hn)
    exact hu

end BasedPetiteness

end OrthogonalWeylPetiteness

end Langlands.RealCoveringGroups
