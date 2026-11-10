import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimultaneousCayleyCartan

/-!
# Fundamental Cartan normalizers and imaginary root signs

Home node: unitary_shimura.fundamental_cartan_normalizer.
The original Cartan is recovered as the centralizer of its fixed part.
The existing root equivalence under the same complex Lie automorphism
preserves the involution signs on root spaces, coroots, and root lengths.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

/-- Preserving the fixed part of a fundamental Cartan preserves the whole
original Cartan, by its established centralizer characterization.

Blueprint: unitary_shimura.fundamental_cartan_normalizer
-/
theorem map_fundamentalCartan_eq_of_map_fixedPart_eq
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSemisimple ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra]
    (hcent : ∀ x : fixedLieSubalgebra θ,
      (∀ y ∈ b ⊓ fixedLieSubalgebra θ, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b)
    (c : L ≃ₗ⁅ℝ⁆ L)
    (hmap : (b ⊓ fixedLieSubalgebra θ).map c.toLieHom =
      b ⊓ fixedLieSubalgebra θ) : b.map c.toLieHom = b := by
  let t := b ⊓ fixedLieSubalgebra θ
  have ht : t.map c.toLieHom = t := hmap
  have hc := centralizes_fixedPart_iff_mem_of_selfCentralizing_fixedPart θ hθ b hcent
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    apply (hc (c x)).mp
    intro y hy
    obtain ⟨z, hz, rfl⟩ : y ∈ t.map c.toLieHom := ht.symm ▸ hy
    change ⁅c x, c z⁆ = 0
    rw [← c.map_lie, (hc x).mpr hx z hz, map_zero]
  · intro x hx
    refine ⟨c.symm x, (hc (c.symm x)).mp ?_, c.apply_symm_apply x⟩
    intro y hy
    have hcy : c y ∈ t := ht ▸ (show c y ∈ t.map c.toLieHom from ⟨y, hy, rfl⟩)
    apply c.injective
    change c ⁅c.symm x, y⁆ = c 0
    rw [c.map_lie, c.apply_symm_apply, map_zero]
    exact (hc x).mpr hx (c y) hcy

/-- The same Cartan root equivalence preserves coroots, canonical lengths,
and every scalar by which a commuting automorphism acts on a root space.

Blueprint: unitary_shimura.fundamental_cartan_normalizer
-/
theorem exists_rootEquiv_preserving_involution_signs
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [IsKilling ℂ L] (a : LieSubalgebra ℂ L) [a.IsCartanSubalgebra]
    (c θ : L ≃ₗ⁅ℂ⁆ L) (hcomm : ∀ x, θ (c x) = c (θ x)) :
    let b := a.map c.toLieHom
    let : b.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv a c
    ∃ F : a.root ≃ b.root,
      (∀ i : a.root, ((IsKilling.coroot (F i).1 : b) : L) =
        c ((IsKilling.coroot i.1 : a) : L)) ∧
      (∀ i : a.root, ∀ x : L, c x ∈ rootSpace b ((F i).1 : b → ℂ) ↔
        x ∈ rootSpace a (i.1 : a → ℂ)) ∧
      (∀ i : a.root, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
        ((IsKilling.rootSystem b).posRootForm ℤ).rootLength (F i)) ∧
      ∀ (i : a.root) (ε : ℂ),
        (∀ x ∈ rootSpace a (i.1 : a → ℂ), θ x = ε • x) ↔
          ∀ x ∈ rootSpace b ((F i).1 : b → ℂ), θ x = ε • x := by
  intro b
  let : b.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv a c
  obtain ⟨F, hcor, hspace, hlength⟩ := exists_rootEquiv_of_complexCartan_map a c
  refine ⟨F, hcor, hspace, hlength, fun i ε ↦ ⟨?_, ?_⟩⟩
  · intro h x hx
    obtain ⟨y, rfl⟩ := c.surjective x
    change θ (c y) = ε • c y
    rw [hcomm, h y ((hspace i y).mp hx), map_smul]
  · intro h x hx
    apply c.injective
    change c (θ x) = c (ε • x)
    rw [← hcomm, h (c x) ((hspace i x).mpr hx), map_smul]

/-- A Cartan-normalizing automorphism acts on the original root set with
the same coroot, length, and involution-sign identities.

Blueprint: unitary_shimura.fundamental_cartan_normalizer
-/
theorem exists_rootEquiv_preserving_signs_of_normalizes
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [IsKilling ℂ L] (a : LieSubalgebra ℂ L) [a.IsCartanSubalgebra]
    (c θ : L ≃ₗ⁅ℂ⁆ L) (hcomm : ∀ x, θ (c x) = c (θ x))
    (hmap : a.map c.toLieHom = a) :
    ∃ F : a.root ≃ a.root,
      (∀ i : a.root, ((IsKilling.coroot (F i).1 : a) : L) =
        c ((IsKilling.coroot i.1 : a) : L)) ∧
      (∀ i : a.root, ∀ x : L, c x ∈ rootSpace a ((F i).1 : a → ℂ) ↔
        x ∈ rootSpace a (i.1 : a → ℂ)) ∧
      (∀ i : a.root, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength (F i)) ∧
      ∀ (i : a.root) (ε : ℂ),
        (∀ x ∈ rootSpace a (i.1 : a → ℂ), θ x = ε • x) ↔
          ∀ x ∈ rootSpace a ((F i).1 : a → ℂ), θ x = ε • x := by
  have hresult (b : LieSubalgebra ℂ L) (hb : b = a.map c.toLieHom)
      [b.IsCartanSubalgebra] :
      ∃ F : a.root ≃ b.root,
        (∀ i : a.root, ((IsKilling.coroot (F i).1 : b) : L) =
          c ((IsKilling.coroot i.1 : a) : L)) ∧
        (∀ i : a.root, ∀ x : L, c x ∈ rootSpace b ((F i).1 : b → ℂ) ↔
          x ∈ rootSpace a (i.1 : a → ℂ)) ∧
        (∀ i : a.root, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
          ((IsKilling.rootSystem b).posRootForm ℤ).rootLength (F i)) ∧
        ∀ (i : a.root) (ε : ℂ),
          (∀ x ∈ rootSpace a (i.1 : a → ℂ), θ x = ε • x) ↔
            ∀ x ∈ rootSpace b ((F i).1 : b → ℂ), θ x = ε • x := by
    subst b
    exact exists_rootEquiv_preserving_involution_signs a c θ hcomm
  exact hresult a hmap.symm

private theorem image_coroot_set_of_root_equiv
    {J L : Type*} (F : J ≃ J) (c : L → L) (cor : J → L)
    (hcor : ∀ i, c (cor i) = cor (F i))
    (S : Set J) (hS : ∀ i, i ∈ S ↔ F i ∈ S) :
    c '' (cor '' S) = cor '' S := by
  ext x
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨F i, (hS i).mp hi, (hcor i).symm⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨cor (F.symm i), ⟨F.symm i, ?_, rfl⟩, ?_⟩
    · exact (hS (F.symm i)).mpr (by simpa only [F.apply_symm_apply] using hi)
    · simpa only [F.apply_symm_apply] using hcor (F.symm i)

/-- A normalizing automorphism commuting with the involution preserves
both coroot sets used componentwise in the highest-weight level criterion.

Blueprint: unitary_shimura.fundamental_cartan_normalizer
-/
theorem image_tested_coroot_sets_eq_of_normalizes
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [IsKilling ℂ L] (a : LieSubalgebra ℂ L) [a.IsCartanSubalgebra]
    (c θ : L ≃ₗ⁅ℂ⁆ L) (hcomm : ∀ x, θ (c x) = c (θ x))
    (hmap : a.map c.toLieHom = a) :
    let P := IsKilling.rootSystem a
    let ℓ := (P.posRootForm ℤ).rootLength
    let nc (i : a.root) := ∀ x ∈ rootSpace a (i.1 : a → ℂ), θ x = -x
    let comp (i : a.root) := ∀ x ∈ rootSpace a (i.1 : a → ℂ), θ x = x
    let D₁ := (fun i : a.root ↦ ((IsKilling.coroot i.1 : a) : L)) '' {i | nc i}
    let D₂ := (fun i : a.root ↦ ((IsKilling.coroot i.1 : a) : L)) ''
      {i | (nc i ∧ ∀ j, ℓ j ≤ ℓ i) ∨ (comp i ∧ ∃ j, ℓ i < ℓ j)}
    c '' D₁ = D₁ ∧ c '' D₂ = D₂ := by
  intro P ℓ nc comp D₁ D₂
  obtain ⟨F, hcor, _, hlength, hsign⟩ :=
    exists_rootEquiv_preserving_signs_of_normalizes a c θ hcomm hmap
  have hnc (i : a.root) : nc i ↔ nc (F i) := by
    simpa only [nc, neg_one_smul] using hsign i (-1)
  have hcomp (i : a.root) : comp i ↔ comp (F i) := by
    simpa only [comp, one_smul] using hsign i 1
  have hℓ (i : a.root) : ℓ i = ℓ (F i) := hlength i
  constructor
  · exact image_coroot_set_of_root_equiv F c _ (fun i ↦ (hcor i).symm) _ hnc
  · apply image_coroot_set_of_root_equiv F c _ (fun i ↦ (hcor i).symm)
    intro i
    change (nc i ∧ ∀ j, ℓ j ≤ ℓ i) ∨ (comp i ∧ ∃ j, ℓ i < ℓ j) ↔
      (nc (F i) ∧ ∀ j, ℓ j ≤ ℓ (F i)) ∨ (comp (F i) ∧ ∃ j, ℓ (F i) < ℓ j)
    rw [← hnc i, ← hcomp i, ← hℓ i]

end Langlands.RealCoveringGroups
