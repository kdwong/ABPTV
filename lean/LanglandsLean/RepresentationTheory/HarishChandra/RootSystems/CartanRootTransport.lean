import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ComplexSplitCartan

/-!
# Transport of Cartan roots and coroots

Home entry: `unitary_shimura.highest_weight_spectral_comparison`.
-/

noncomputable section

open LieAlgebra LieModule
open scoped TensorProduct Classical

namespace Langlands.RealCoveringGroups


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A conjugacy of complexified Cartans transports the real roots, their coroots, pairings, and lengths. -/
theorem exists_rootEquiv_to_realCartan_of_complex_map
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [IsKilling ℂ (ℂ ⊗[ℝ] L)]
    (a b : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
    (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (hbc : complexifiedLieSubalgebra b = (complexifiedLieSubalgebra a).map c.toLieHom) :
    ∃ f : a.root ≃ (complexifiedLieSubalgebra b).root,
      (∀ i, ((IsKilling.coroot (f i).1 : complexifiedLieSubalgebra b) : ℂ ⊗[ℝ] L) =
        c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot i.1 : a) : L))) ∧
      (∀ i j, (IsKilling.rootSystem a).pairingIn ℤ i j =
        (IsKilling.rootSystem (complexifiedLieSubalgebra b)).pairingIn ℤ (f i) (f j)) ∧
      ∀ i, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
        ((IsKilling.rootSystem (complexifiedLieSubalgebra b)).posRootForm ℤ).rootLength (f i) := by
  let aC := complexifiedLieSubalgebra a
  let : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let t := aC.map c.toLieHom
  let : t.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  obtain ⟨f, _, hcor, hpair, hlen⟩ := exists_cayleyCartan_rootEquiv_preserves_length a c
  have hresult (d : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) (hd : d = t) [d.IsCartanSubalgebra] :
      ∃ g : a.root ≃ d.root,
        (∀ i, ((IsKilling.coroot (g i).1 : d) : ℂ ⊗[ℝ] L) =
          c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot i.1 : a) : L))) ∧
        (∀ i j, (IsKilling.rootSystem a).pairingIn ℤ i j =
          (IsKilling.rootSystem d).pairingIn ℤ (g i) (g j)) ∧
        ∀ i, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
          ((IsKilling.rootSystem d).posRootForm ℤ).rootLength (g i) := by
    subst d
    exact ⟨f, hcor, hpair, hlen⟩
  exact hresult (complexifiedLieSubalgebra b) hbc

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A bijection preserving root pairings preserves differences of roots. -/
theorem root_sub_eq_of_pairingIn_eq
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [IsKilling ℂ (ℂ ⊗[ℝ] L)]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (b : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) [b.IsCartanSubalgebra]
    (f : a.root ≃ b.root)
    (hpair : ∀ i j, (IsKilling.rootSystem a).pairingIn ℤ i j =
      (IsKilling.rootSystem b).pairingIn ℤ (f i) (f j))
    (i j k : a.root)
    (hsub : (IsKilling.rootSystem a).root k =
      (IsKilling.rootSystem a).root i - (IsKilling.rootSystem a).root j) :
    ((f k).1 : b →ₗ[ℂ] ℂ) = ((f i).1 : b →ₗ[ℂ] ℂ) - ((f j).1 : b →ₗ[ℂ] ℂ) := by
  let P := IsKilling.rootSystem a
  let Q := IsKilling.rootSystem b
  let D : b →ₗ[ℂ] ℂ := (f k).1 - ((f i).1 : b →ₗ[ℂ] ℂ) + ((f j).1 : b →ₗ[ℂ] ℂ)
  have hzero (r : a.root) : D (Q.coroot (f r)) = 0 := by
    have hz : P.pairingIn ℤ k r = P.pairingIn ℤ i r - P.pairingIn ℤ j r := by
      apply FaithfulSMul.algebraMap_injective ℤ ℝ
      rw [map_sub, P.algebraMap_pairingIn, P.algebraMap_pairingIn, P.algebraMap_pairingIn]
      exact LinearMap.congr_fun hsub (IsKilling.coroot r.1)
    change Q.pairing (f k) (f r) - Q.pairing (f i) (f r) + Q.pairing (f j) (f r) = 0
    rw [← Q.algebraMap_pairingIn ℤ (f k) (f r),
      ← Q.algebraMap_pairingIn ℤ (f i) (f r),
      ← Q.algebraMap_pairingIn ℤ (f j) (f r),
      ← hpair k r, ← hpair i r, ← hpair j r, hz, map_sub]
    ring
  have hle : Submodule.span ℂ (Set.range Q.coroot) ≤ D.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q, rfl⟩
    obtain ⟨r, rfl⟩ := f.surjective q
    exact hzero r
  have hD : D = 0 := by
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← RootPairing.IsRootSystem.span_coroot_eq_top (P := Q)]
    exact hle
  have hid : D = ((f k).1 : b →ₗ[ℂ] ℂ) -
      (((f i).1 : b →ₗ[ℂ] ℂ) - ((f j).1 : b →ₗ[ℂ] ℂ)) := by
    dsimp only [D]
    abel
  exact sub_eq_zero.mp (hid.symm.trans hD)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The noncompact root-space condition is unchanged under equality of Cartans and coroots. -/
theorem noncompact_of_coroot_eq_of_cartan_eq
    {V : Type*} [LieRing V] [LieAlgebra ℂ V] [FiniteDimensional ℂ V] [IsKilling ℂ V]
    (b d : LieSubalgebra ℂ V) [b.IsCartanSubalgebra] [d.IsCartanSubalgebra]
    (hbd : b = d) (α : b.root) (β : d.root)
    (hcor : ((IsKilling.coroot α.1 : b) : V) = ((IsKilling.coroot β.1 : d) : V))
    (θ : V ≃ₗ⁅ℂ⁆ V) (hNC : ∀ z ∈ rootSpace b (α.1 : b → ℂ), θ z = -z) :
    ∀ z ∈ rootSpace d (β.1 : d → ℂ), θ z = -z := by
  subst d
  have hEq : α = β := by
    apply (IsKilling.rootSystem b).coroot.injective
    exact Subtype.ext hcor
  subst β
  exact hNC

end Langlands.RealCoveringGroups
