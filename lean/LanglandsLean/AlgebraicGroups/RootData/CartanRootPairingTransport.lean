import LanglandsLean.AlgebraicGroups.RootData.LieRootSystem
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FundamentalCartanNormalizer

/-!
# Root-pairing equivalence under the original Cartan transport

Home node: root_data.cartan_root_pairing_transport.
The weight and coweight maps are the actual inverse Cartan maps.
The original root spaces, canonical coroots, and canonical lengths are retained.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module LieAlgebra LieModule Langlands.RealCoveringGroups

namespace Langlands.RootData

/-- An actual Cartan transport gives an equivalence of the original
root pairings with all original involution-sign and canonical-length identities.

Blueprint: root_data.cartan_root_pairing_transport
-/
theorem exists_rootPairingEquiv_preserving_involution_signs
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (a b : LieSubalgebra ℂ L) [a.IsCartanSubalgebra] [b.IsCartanSubalgebra]
    (c Θ : L ≃ₗ⁅ℂ⁆ L) (hcomm : ∀ X, Θ (c X) = c (Θ X))
    (hmap : a.map c.toLieHom = b) :
    ∃ E : (IsKilling.rootSystem a).Equiv (IsKilling.rootSystem b),
      (∀ i : a.root, ((IsKilling.coroot (E.indexEquiv i).1 : b) : L) =
        c ((IsKilling.coroot i.1 : a) : L)) ∧
      (∀ i : a.root, ∀ X : L,
        c X ∈ rootSpace b ((E.indexEquiv i).1 : b → ℂ) ↔
          X ∈ rootSpace a (i.1 : a → ℂ)) ∧
      (∀ i : a.root, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
        ((IsKilling.rootSystem b).posRootForm ℤ).rootLength (E.indexEquiv i)) ∧
      ∀ (i : a.root) (ε : ℂ),
        (∀ X ∈ rootSpace a (i.1 : a → ℂ), Θ X = ε • X) ↔
          ∀ X ∈ rootSpace b ((E.indexEquiv i).1 : b → ℂ), Θ X = ε • X := by
  subst b
  let b := a.map c.toLieHom
  let : b.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv a c
  let e := c.ofSubalgebras a b rfl
  obtain ⟨F, hcor, hspace, hlength, hsign⟩ :=
    exists_rootEquiv_preserving_involution_signs a c Θ hcomm
  have hval (i : a.root) (H : a) : (F i).1 (e H) = i.1 H := by
    obtain ⟨X, hX, hXne⟩ := i.1.exists_ne_zero
    have hcX : c X ∈ rootSpace b ((F i).1 : b → ℂ) := (hspace i X).mpr hX
    have hleft := IsKilling.lie_eq_smul_of_mem_rootSpace hcX (e H)
    change ⁅c (H : L), c X⁆ = (F i).1 (e H) • c X at hleft
    have hright := congrArg c (IsKilling.lie_eq_smul_of_mem_rootSpace hX H)
    change c ⁅(H : L), X⁆ = c (i.1 H • X) at hright
    rw [c.map_lie, map_smul] at hright
    have hcXne : c X ≠ 0 := fun hz ↦ hXne (c.injective (hz.trans c.map_zero.symm))
    exact smul_left_injective ℂ hcXne (hleft.symm.trans hright)
  have hcor' (i : a.root) : e (IsKilling.coroot i.1) = IsKilling.coroot (F i).1 :=
    Subtype.ext (hcor i).symm
  let E : (IsKilling.rootSystem a).Equiv (IsKilling.rootSystem b) :=
    { weightMap := e.toLinearEquiv.symm.dualMap.toLinearMap
      coweightMap := e.toLinearEquiv.symm.toLinearMap
      indexEquiv := F
      weight_coweight_transpose := by
        ext H f
        rfl
      root_weightMap := by
        funext i
        ext H
        change i.1 (e.symm H) = (F i).1 H
        simpa only [e.apply_symm_apply] using (hval i (e.symm H)).symm
      coroot_coweightMap := by
        funext j
        change e.symm (IsKilling.coroot j.1) = IsKilling.coroot (F.symm j).1
        apply e.injective
        change e (e.symm (IsKilling.coroot j.1)) = e (IsKilling.coroot (F.symm j).1)
        rw [e.apply_symm_apply, hcor', F.apply_symm_apply]
      bijective_weightMap := e.toLinearEquiv.symm.dualMap.bijective
      bijective_coweightMap := e.toLinearEquiv.symm.bijective }
  exact ⟨E, hcor, hspace, hlength, hsign⟩

end Langlands.RootData
