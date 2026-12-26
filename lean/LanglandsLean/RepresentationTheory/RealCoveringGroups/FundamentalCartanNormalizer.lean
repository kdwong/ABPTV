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

end Langlands.RealCoveringGroups
