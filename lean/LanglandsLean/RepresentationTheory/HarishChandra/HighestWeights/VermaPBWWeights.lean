import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedPBW

/-!
# Cartan weights of ordered PBW monomials

On the module induced from a one-dimensional Borel representation,
an ordered PBW monomial in negative root vectors is a weight vector.
Its weight is the inducing weight plus the weights of its factors.
-/

noncomputable section

open TauCeti.UniversalEnvelopingAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- Applying an enveloping-algebra word of adjoint eigenvectors adds their weights to the weight of the vector.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem enveloping_word_smul_eigenvalue
    {V I : Type*} [AddCommGroup V] [Module ℂ V] [Module U V] [IsScalarTower ℂ U V]
    [SMulCommClass U ℂ V]
    (H : g) (X : I → g) (v : V) (χ : ℂ) (weights : I → ℂ)
    (hv : ι H • v = χ • v) (hX : ∀ i, ⁅H, X i⁆ = weights i • X i) (xs : List I) :
    let w := pbwMonomial ℂ g X xs • v
    ι H • w = (χ + (xs.map weights).sum) • w := by
  dsimp only
  induction xs with
  | nil => simpa only [pbwMonomial_nil, List.map_nil, List.sum_nil, add_zero, one_smul] using hv
  | cons i xs ih =>
    let a : U := pbwMonomial ℂ g X xs
    let c := (xs.map weights).sum
    let u := a • v
    have hc : ι H * ι (X i) = ι (X i) * ι H + ι ⁅H, X i⁆ := by
      rw [(ι : g →ₗ⁅ℂ⁆ U).map_lie, LieRing.of_associative_ring_bracket]
      abel
    have hi : ι H • u = (χ + c) • u := ih
    simp only [pbwMonomial_cons, List.map_cons, List.sum_cons]
    change ι H • ((ι (X i) * a) • v) = (χ + (weights i + c)) • ((ι (X i) * a) • v)
    rw [mul_smul, ← mul_smul (ι H), hc, add_smul, mul_smul, hi, hX, map_smul,
      smul_assoc, smul_comm (ι (X i)), ← add_smul]
    rw [add_right_comm χ c, add_assoc]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1650000 in
/-- An eigenbasis of the inducing complement gives a PBW weight basis of the Lie-induced module.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_weight_basis_of_lie_induction_from_character
    (h b : LieSubalgebra ℂ g) (hhb : h ≤ b)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
    (χ : Module.Dual ℂ h) (hd : ∀ Y : h, d ⟨Y, hhb Y.property⟩ 1 = χ Y)
    (p : Submodule ℂ g) (hp : IsCompl p b.toSubmodule)
    {I J : Type*} [LinearOrder I] [LinearOrder J]
    (bp : Module.Basis I ℂ p) (bb : Module.Basis J ℂ b)
    (weights : I → Module.Dual ℂ h)
    (hweights : ∀ i (Y : h), ⁅(Y : g), (bp i : g)⁆ = weights i Y • (bp i : g)) :
    let v := compactLieInducedGenerator b d 1
    let M (α : I →₀ ℕ) := pbwMonomial ℂ g (fun i ↦ (bp i : g)) (α.toMultiset.sort (· ≤ ·))
    ∃ B : Module.Basis (I →₀ ℕ) ℂ (compactLieInducedModule b d),
      (∀ α, B α = M α • v) ∧ B 0 = v ∧
      ∀ α (Y : h), ι (Y : g) • B α =
        (χ Y + (((α.toMultiset.sort (· ≤ ·)).map fun i ↦ weights i Y).sum)) • B α := by
  intro v M
  obtain ⟨e, he, _⟩ := exists_compactLieInduced_PBW_equiv b d p hp bp bb
  let B : Module.Basis (I →₀ ℕ) ℂ (compactLieInducedModule b d) :=
    (Finsupp.basisSingleOne : Module.Basis (I →₀ ℕ) ℂ ((I →₀ ℕ) →₀ ℂ)).map e.symm
  have hB (α : I →₀ ℕ) : B α = M α • v := by
    apply e.injective
    rw [he]
    change e (e.symm (Finsupp.single α 1)) = Finsupp.single α 1
    exact e.apply_symm_apply _
  have hv (Y : h) : ι (Y : g) • v = χ Y • v := by
    have he := compactLieInducedGenerator_intertwines b d ⟨Y, hhb Y.property⟩ 1
    change ι (Y : g) • v = compactLieInducedGenerator b d (d ⟨Y, hhb Y.property⟩ 1) at he
    rw [hd Y] at he
    rw [he]
    simpa only [smul_eq_mul, mul_one] using (compactLieInducedGenerator b d).map_smul (χ Y) 1
  refine ⟨B, hB, ?_, fun α Y ↦ ?_⟩
  · rw [hB]
    simp [M, pbwMonomial]
  · rw [hB]
    exact enveloping_word_smul_eigenvalue (Y : g) (fun i ↦ (bp i : g)) v (χ Y)
      (fun i ↦ weights i Y) (hv Y) (fun i ↦ hweights i Y) (α.toMultiset.sort (· ≤ ·))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The images of the words in an eigenbasis of the inducing complement
span the quotient and retain their Cartan weight formula.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem span_lieInduced_quotient_root_words
    (h b : LieSubalgebra ℂ g) (hhb : h ≤ b)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
    (χ : Module.Dual ℂ h) (hd : ∀ Y : h, d ⟨Y, hhb Y.property⟩ 1 = χ Y)
    (p : Submodule ℂ g) (hp : IsCompl p b.toSubmodule)
    {I J : Type*} [LinearOrder I] [LinearOrder J]
    (bp : Module.Basis I ℂ p) (bb : Module.Basis J ℂ b)
    (weights : I → Module.Dual ℂ h)
    (hweights : ∀ i (Y : h), ⁅(Y : g), (bp i : g)⁆ = weights i Y • (bp i : g))
    (N : Submodule U (compactLieInducedModule b d)) :
    let v := N.mkQ (compactLieInducedGenerator b d 1)
    let word (xs : List I) := pbwMonomial ℂ g (fun i ↦ (bp i : g)) xs • v
    Submodule.span ℂ (Set.range word) = ⊤ ∧
      ∀ xs (Y : h), ι (Y : g) • word xs =
        (χ Y + ((xs.map fun i ↦ weights i Y).sum)) • word xs := by
  intro v word
  let V := compactLieInducedModule b d
  let j := compactLieInducedGenerator b d
  let P := Submodule.span ℂ (Set.range word)
  let Q : V →ₗ[ℂ] (V ⧸ N) := N.mkQ.restrictScalars ℂ
  obtain ⟨B, hB, _, _⟩ :=
    exists_weight_basis_of_lie_induction_from_character h b hhb d χ hd p hp bp bb weights hweights
  have hspan : P = ⊤ := by
    have hle : Submodule.span ℂ (Set.range B) ≤ P.comap Q := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      change N.mkQ (B a) ∈ P
      rw [hB a, map_smul]
      exact Submodule.subset_span ⟨a.toMultiset.sort (· ≤ ·), rfl⟩
    rw [B.span_eq] at hle
    apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ := N.mkQ_surjective x
    exact hle (Submodule.mem_top (x := y))
  have hv (Y : h) : ι (Y : g) • v = χ Y • v := by
    have he := compactLieInducedGenerator_intertwines b d ⟨Y, hhb Y.property⟩ 1
    rw [hd Y] at he
    have hgen : j (χ Y) = χ Y • j 1 := by
      simpa only [smul_eq_mul, mul_one] using j.map_smul (χ Y) 1
    change ι (Y : g) • N.mkQ (j 1) = χ Y • N.mkQ (j 1)
    rw [← map_smul, he, hgen]
    exact Q.map_smul (χ Y) (j 1)
  exact ⟨hspan, fun xs Y ↦ enveloping_word_smul_eigenvalue (Y : g) (fun i ↦ (bp i : g))
    v (χ Y) (fun i ↦ weights i Y) (hv Y) (fun i ↦ hweights i Y) xs⟩

end Langlands.RealCoveringGroups
