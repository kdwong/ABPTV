import LanglandsLean.AlgebraicGroups.RootData.LieEquivCartanRoots

/-!
# Scalar actions under the original Cartan root transport

Home node: root_data.lie_equiv_cartan_roots.
The original Lie isomorphism and its original root-index bijection are retained.
-/

noncomputable section

open LieAlgebra LieModule Module

namespace Langlands.RootData

/-- The original Cartan root-pairing equivalence also transports every scalar
action of two automorphisms intertwined by the original Lie isomorphism.

Blueprint: root_data.lie_equiv_cartan_roots
-/
theorem exists_rootPairingEquiv_intertwining_scalar_actions
    {F L₁ L₂ : Type*} [Field F] [CharZero F]
    [LieRing L₁] [LieAlgebra F L₁] [FiniteDimensional F L₁] [IsKilling F L₁]
    [LieRing L₂] [LieAlgebra F L₂] [FiniteDimensional F L₂] [IsKilling F L₂]
    (a : LieSubalgebra F L₁) [a.IsCartanSubalgebra] [IsTriangularizable F a L₁]
    (b : LieSubalgebra F L₂) [b.IsCartanSubalgebra] [IsTriangularizable F b L₂]
    (c : L₁ ≃ₗ⁅F⁆ L₂) (hmap : a.map c.toLieHom = b)
    (Θ₁ : L₁ ≃ₗ⁅F⁆ L₁) (Θ₂ : L₂ ≃ₗ⁅F⁆ L₂)
    (hcomm : ∀ X, c (Θ₁ X) = Θ₂ (c X)) :
    ∃ E : (IsKilling.rootSystem a).Equiv (IsKilling.rootSystem b),
      (∀ i : a.root, ((IsKilling.coroot (E.indexEquiv i).1 : b) : L₂) =
        c ((IsKilling.coroot i.1 : a) : L₁)) ∧
      (∀ i : a.root, ∀ X : L₁,
        c X ∈ rootSpace b ((E.indexEquiv i).1 : b → F) ↔
          X ∈ rootSpace a (i.1 : a → F)) ∧
      (∀ i : a.root, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
        ((IsKilling.rootSystem b).posRootForm ℤ).rootLength (E.indexEquiv i)) ∧
      ∀ (i : a.root) (ε : F),
        (∀ X ∈ rootSpace a (i.1 : a → F), Θ₁ X = ε • X) ↔
          ∀ Y ∈ rootSpace b ((E.indexEquiv i).1 : b → F), Θ₂ Y = ε • Y := by
  obtain ⟨E, hcor, hspace, hlength⟩ := exists_rootPairingEquiv_of_lieEquiv a b c hmap
  refine ⟨E, hcor, hspace, hlength, ?_⟩
  intro i ε
  constructor
  · intro h Y hY
    obtain ⟨X, rfl⟩ := c.surjective Y
    change c X ∈ rootSpace b ((E.indexEquiv i).1 : b → F) at hY
    change Θ₂ (c X) = ε • c X
    calc
      Θ₂ (c X) = c (Θ₁ X) := (hcomm X).symm
      _ = c (ε • X) := congrArg c (h X ((hspace i X).mp hY))
      _ = ε • c X := map_smul c ε X
  · intro h X hX
    apply c.injective
    change c (Θ₁ X) = c (ε • X)
    calc
      c (Θ₁ X) = Θ₂ (c X) := hcomm X
      _ = ε • c X := h (c X) ((hspace i X).mpr hX)
      _ = c (ε • X) := (map_smul c ε X).symm

end Langlands.RootData
