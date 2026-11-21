import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RepresentationTheory.Irreducible

/-! # Irreducibility for transitively permuted lines with distinct characters -/

namespace Representation

variable {G J V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

private theorem isolate_permutedLine (ρ : Representation ℂ G V) (P : J → Submodule ℂ V)
    (hsep : ∀ i j, i ≠ j → ∃ g : G, ∃ c : J → ℂ, c i ≠ c j ∧
      ∀ k v, v ∈ P k → ρ g v = c k • v)
    (L : Subrepresentation ρ) (i : J) (s : Finset J) (hi : i ∉ s) (v : J → V)
    (hv : ∀ j, v j ∈ P j) (hL : v i + ∑ j ∈ s, v j ∈ L.toSubmodule) :
    v i ∈ L.toSubmodule := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => simpa using hL
  | insert j s hj ih =>
    have hij : i ≠ j := fun h ↦ hi (h ▸ Finset.mem_insert_self j s)
    obtain ⟨g, c, hc, hg⟩ := hsep i j hij
    let T : Module.End ℂ V := ρ g - c j • 1
    have hT (x : V) (hx : x ∈ L.toSubmodule) : T x ∈ L.toSubmodule :=
      L.toSubmodule.sub_mem (L.apply_mem_toSubmodule g hx) (L.toSubmodule.smul_mem _ hx)
    have ht (k : J) : T (v k) = (c k - c j) • v k := by
      change ρ g (v k) - c j • v k = _
      rw [hg k _ (hv k), sub_smul]
    have hw := hT _ hL
    rw [Finset.sum_insert hj, map_add, map_add, map_sum, ht j, sub_self, zero_smul, zero_add] at hw
    have h := ih (fun hs ↦ hi (Finset.mem_insert_of_mem hs)) (fun k ↦ T (v k))
      (fun k ↦ ht k ▸ (P k).smul_mem (c k - c j) (hv k)) hw
    have h' := L.toSubmodule.smul_mem ((c i - c j)⁻¹) h
    rwa [ht i, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hc), one_smul] at h'

/-- Suppose a complex representation is spanned by a transitive family of
one-dimensional subspaces. If any two of the lines are distinguished by an
element acting by scalars on every line, the representation is irreducible.

Blueprint: unitary_shimura.irreducible_permuted_lines
-/
theorem isIrreducible_of_permuted_lines (ρ : Representation ℂ G V) (P : J → Submodule ℂ V)
    [Nonempty J] (hdim : ∀ i, Module.finrank ℂ (P i) = 1) (hspan : ⨆ i, P i = ⊤)
    (htrans : ∀ i j, ∃ g : G, (P i).map (ρ g) = P j)
    (hsep : ∀ i j, i ≠ j → ∃ g : G, ∃ c : J → ℂ, c i ≠ c j ∧
      ∀ k v, v ∈ P k → ρ g v = c k • v) : IsIrreducible ρ := by
  classical
  have hn : Nontrivial V := by
    let i := Classical.choice (inferInstance : Nonempty J)
    have hi : P i ≠ ⊥ := by
      intro he
      have h := hdim i
      rw [he, finrank_bot] at h
      exact Nat.zero_ne_one h
    obtain ⟨v, _, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
    exact ⟨v, 0, hv⟩
  let : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥, ⊤, fun h ↦ bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
  refine ⟨fun L ↦ ?_⟩
  by_cases hL : L = ⊥
  · exact Or.inl hL
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h ↦ hL (Subrepresentation.toSubmodule_injective h))
  have hv' : v ∈ ⨆ i, P i := by rw [hspan]; trivial
  obtain ⟨f, hf, hfv⟩ := (Submodule.mem_iSup_iff_exists_finsupp P v).mp hv'
  have hf0 : ∃ i, f i ≠ 0 := by
    by_contra! h
    have hz : f = 0 := Finsupp.ext h
    exact hv0 (by simpa [hz] using hfv.symm)
  obtain ⟨i, hi⟩ := hf0
  have his : i ∈ f.support := Finsupp.mem_support_iff.mpr hi
  have hsum : f i + ∑ j ∈ f.support.erase i, f j ∈ L.toSubmodule := by
    rw [Finset.add_sum_erase _ _ his]
    change (f.sum fun _ x ↦ x) ∈ L.toSubmodule
    rwa [hfv]
  have hfi := isolate_permutedLine ρ P hsep L i (f.support.erase i) (Finset.notMem_erase i _) f hf hsum
  have hPi : P i ≤ L.toSubmodule := by
    intro x hx
    let y : P i := ⟨f i, hf i⟩
    have hy : y ≠ 0 := fun h ↦ hi (congrArg Subtype.val h)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' y hy).mp (hdim i) ⟨x, hx⟩
    have he : c • f i = x := congrArg Subtype.val hc
    exact he ▸ L.toSubmodule.smul_mem c hfi
  have hP (j : J) : P j ≤ L.toSubmodule := by
    obtain ⟨g, hg⟩ := htrans i j
    rw [← hg]
    rintro _ ⟨x, hx, rfl⟩
    exact L.apply_mem_toSubmodule g (hPi hx)
  apply Subrepresentation.toSubmodule_injective
  change L.toSubmodule = ⊤
  exact top_unique (hspan ▸ iSup_le hP)

end Representation
