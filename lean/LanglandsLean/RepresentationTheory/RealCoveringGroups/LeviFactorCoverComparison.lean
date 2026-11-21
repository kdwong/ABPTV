import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimpleRotationCoverDetection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviRootLengthRestriction

/-! # The double cover on a retained connected Levi subdiagram -/

noncomputable section

open RealCoveringGroup unitInterval Langlands.RootData

namespace Langlands.RealCoveringGroups

universe u v

set_option backward.isDefEq.respectTransparency false in
/-- Under the full-rotation formulas for the ambient and source split
groups, the pullback to a connected Levi component is connected if and
only if a retained simple root is ambient metaplectic. In that case the
pullback is equivalent over the source to its connected double cover,
preserving the kernel involution, and the simple metaplectic roots agree.
In the other case the pullback has a continuous homomorphic section.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem leviFactor_doubleCover_classification
    {H V W : Type u} {G : Type v} [Group H] [Group G] [Group V] [Group W]
    [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace V] [TopologicalSpace W]
    [IsTopologicalGroup H] [IsTopologicalGroup G] [IsTopologicalGroup V]
    [IsTopologicalGroup W] [T2Space H] [T2Space V] [T2Space W]
    [PathConnectedSpace H] [LocallyPathConnectedSpace H] [ConnectedSpace W]
    {A A' M N M' N' : Type*}
    [Finite A] [Finite A'] [Nonempty A']
    [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    [AddCommGroup M'] [Module ℝ M'] [AddCommGroup N'] [Module ℝ N']
    (P : RootPairing A ℝ M N) (Q : RootPairing A' ℝ M' N')
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    [Q.IsCrystallographic] [Q.IsReduced] [Q.IsIrreducible]
    (Δ : P.Base) (Δ' : Q.Base) (s : Δ'.support ↪ Δ.support)
    (hs : ∀ i j : Δ'.support, Q.pairingIn ℤ i j = P.pairingIn ℤ (s i) (s j))
    (B : P.RootPositiveForm ℤ) (B' : Q.RootPositiveForm ℤ)
    (C : AlgebraicDoubleCover G V) (D : AlgebraicDoubleCover H W)
    (f : H →* G) (hC : IsTopologicalDoubleCover C) (hf : Continuous f)
    (hD : IsTopologicalDoubleCover D)
    (p : A' → RealSL 2 →* H) (hp : ∀ i, Continuous (p i))
    (q : A → RealSL 2 →* G) (hq : ∀ i, Continuous (q i))
    (he : ∀ i : Δ'.support, f.comp (p i) = q (s i))
    (hambient : ∀ i, let γ := rankOneRotationLoop (q i) (hq i)
      hC.liftPath γ 1 (γ.source.trans C.proj.map_one.symm) 1 = 1 ↔
        ¬ (P.IsG2 ∨ ∀ j, B.rootLength j ≤ B.rootLength i))
    (hsource : ∀ {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
      [T2Space F] [ConnectedSpace F]
      (D' : AlgebraicDoubleCover H F) (hD' : IsCoveringMap (D'.proj : F → H)),
      (∃ i, Q.IsG2 ∨ ∀ j, B'.rootLength j ≤ B'.rootLength i) ∧ ∀ i,
        let γ := rankOneRotationLoop (p i) (hp i)
        hD'.liftPath γ 1 (γ.source.trans D'.proj.map_one.symm) 1 = 1 ↔
          ¬ (Q.IsG2 ∨ ∀ j, B'.rootLength j ≤ B'.rootLength i)) :
    let E := doubleCoverPullback C f
    let covered := ∃ i : Δ'.support, P.IsG2 ∨ ∀ j, B.rootLength j ≤ B.rootLength (s i)
    (covered ↔ PathConnectedSpace (doubleCoverPullbackSubgroup C f)) ∧
    (covered → (∃ e : doubleCoverPullbackSubgroup C f ≃ₜ* W,
      (∀ x, D.proj (e x) = E.proj x) ∧ e E.z = D.z) ∧
      ∀ i : Δ'.support, (Q.IsG2 ∨ ∀ j, B'.rootLength j ≤ B'.rootLength i) ↔
        (P.IsG2 ∨ ∀ j, B.rootLength j ≤ B.rootLength (s i))) ∧
    (¬ covered → ∃ t : H →* doubleCoverPullbackSubgroup C f, Continuous t ∧
      E.proj.comp t = MonoidHom.id H) := by
  classical
  intro E covered
  have hrot : covered ↔ ∃ i : Δ'.support,
      let γ := rankOneRotationLoop (q (s i)) (hq (s i))
      hC.liftPath γ 1 (γ.source.trans C.proj.map_one.symm) 1 ≠ 1 := by
    exact exists_congr fun i ↦ (hambient (s i)).not_left.symm
  have h := doubleCoverPullback_classification_of_simpleRotationMonodromy C D f hC hf hD
    (fun i : Δ'.support ↦ p i) (fun i ↦ hp i)
    (fun i ↦ q (s i)) (fun i ↦ hq (s i)) he
    (fun i ↦ ¬ (Q.IsG2 ∨ ∀ j, B'.rootLength j ≤ B'.rootLength i))
    (by
      intro F _ _ _ _ _ D' hD'
      obtain ⟨hex, hreturns⟩ := hsource D' hD'
      obtain ⟨hi, hr⟩ := simpleRotationMonodromy_of_allRootMonodromy Q B' Δ' D' hD' p hp hex hreturns
      exact ⟨hi.imp fun _ ↦ not_not_intro, hr⟩)
  exact ⟨hrot.trans h.1, fun hc ↦
    ⟨h.2.1 (hrot.mp hc), metaplectic_simpleRoot_iff_of_subdiagram P Q Δ Δ' s hs B B' hc⟩,
    fun hc ↦ h.2.2 (fun hr ↦ hc (hrot.mpr hr))⟩

end Langlands.RealCoveringGroups
