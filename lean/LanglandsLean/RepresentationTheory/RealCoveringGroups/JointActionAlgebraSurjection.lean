import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionAlgebra

/-!
# Quotients of the algebra of the joint action

A surjective joint intertwiner descends the action algebra to the
quotient and maps its generators onto the quotient generators.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

set_option backward.isDefEq.respectTransparency false in
/-- A surjective joint intertwiner induces a surjective homomorphism of
the joint action algebras and is linear for the resulting action.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_jointActionAlgebra_surjection
    (ρ : Representation ℂ K V) (d : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (π : Representation ℂ K W) (l : g →ₗ⁅ℂ⁆ Module.End ℂ W)
    (p : V →ₗ[ℂ] W) (hp : Function.Surjective p)
    (hK : ∀ t v, p (ρ t v) = π t (p v))
    (hLie : ∀ X v, p (d X v) = l X (p v)) :
    ∃ φ : jointActionAlgebra ρ d →ₐ[ℂ] jointActionAlgebra π l,
      Function.Surjective φ ∧ ∀ (a : jointActionAlgebra ρ d) v, p (a • v) = φ a • p v := by
  classical
  let A := jointActionAlgebra ρ d
  let B := jointActionAlgebra π l
  have hex (a : A) : ∃ b : B, ∀ v, p (a • v) = b • p v := by
    obtain ⟨a, ha⟩ := a
    refine Algebra.adjoin_induction (p := fun a ha ↦ ∃ b : B, ∀ v, p ((⟨a, ha⟩ : A) • v) = b • p v)
      ?_ ?_ ?_ ?_ ha
    · intro a h
      rcases h with ⟨t, rfl⟩ | ⟨X, rfl⟩
      · exact ⟨jointActionCompactHom π l t, hK t⟩
      · exact ⟨⟨l X, Algebra.subset_adjoin (Or.inr ⟨X, rfl⟩)⟩, hLie X⟩
    · intro c
      refine ⟨algebraMap ℂ B c, ?_⟩
      intro v
      change p ((algebraMap ℂ A c) • v) = _
      simp only [algebraMap_smul, map_smul]
    · intro a b ha hb hA hB
      obtain ⟨a', hA⟩ := hA
      obtain ⟨b', hB⟩ := hB
      refine ⟨a' + b', ?_⟩
      intro v
      change p (((⟨a, ha⟩ : A) + ⟨b, hb⟩) • v) = _
      simp only [add_smul, map_add, hA, hB]
    · intro a b ha hb hA hB
      obtain ⟨a', hA⟩ := hA
      obtain ⟨b', hB⟩ := hB
      refine ⟨a' * b', ?_⟩
      intro v
      change p (((⟨a, ha⟩ : A) * ⟨b, hb⟩) • v) = _
      simp only [mul_smul, hA, hB]
  choose q hq using hex
  have hunique (a : A) (b : B) (hb : ∀ v, p (a • v) = b • p v) : q a = b := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := hp w
    exact (hq a v).symm.trans (hb v)
  let φ : A →ₐ[ℂ] B :=
    { toFun := q
      map_one' := hunique 1 1 (fun v ↦ by rw [one_smul, one_smul])
      map_zero' := hunique 0 0 (fun v ↦ by rw [zero_smul, map_zero, zero_smul])
      map_add' := fun a b ↦ hunique _ _ (fun v ↦ by simp only [add_smul, map_add, hq])
      map_mul' := fun a b ↦ hunique _ _ (fun v ↦ by simp only [mul_smul, hq])
      commutes' := fun c ↦ hunique _ _ (fun v ↦ by simp only [algebraMap_smul, map_smul]) }
  have hrange : (φ.range.map B.val) = B := by
    apply le_antisymm
    · rintro _ ⟨b, _, rfl⟩
      exact b.property
    · apply Algebra.adjoin_le
      rintro _ (⟨t, rfl⟩ | ⟨X, rfl⟩)
      · let a : A := jointActionCompactHom ρ d t
        let b : B := jointActionCompactHom π l t
        exact ⟨b, ⟨a, hunique a b (hK t)⟩, rfl⟩
      · let a : A := ⟨d X, Algebra.subset_adjoin (Or.inr ⟨X, rfl⟩)⟩
        let b : B := ⟨l X, Algebra.subset_adjoin (Or.inr ⟨X, rfl⟩)⟩
        exact ⟨b, ⟨a, hunique a b (hLie X)⟩, rfl⟩
  refine ⟨φ, ?_, hq⟩
  intro b
  have hb : (b : Module.End ℂ W) ∈ φ.range.map B.val := hrange.symm ▸ b.property
  obtain ⟨_, ⟨a, rfl⟩, he⟩ := hb
  exact ⟨a, Subtype.ext he⟩

private theorem simpleModule_compHom
    {A B W : Type*} [Ring A] [Ring B] [AddCommGroup W] [Module B W]
    [IsSimpleModule B W] (φ : A →+* B) (hφ : Function.Surjective φ) :
    let : Module A W := Module.compHom W φ
    IsSimpleModule A W := by
  let : Module A W := Module.compHom W φ
  let : Nontrivial W := IsSimpleModule.nontrivial B W
  apply (isSimpleModule_iff A W).mpr
  refine ⟨fun P ↦ ?_⟩
  let Q : Submodule B W :=
    { P.toAddSubmonoid with
      smul_mem' := fun b w hw ↦ by
        obtain ⟨a, rfl⟩ := hφ b
        exact P.smul_mem a hw }
  rcases eq_bot_or_eq_top Q with hQ | hQ
  · exact Or.inl (Submodule.ext fun w ↦ show w ∈ Q ↔ w ∈ (⊥ : Submodule B W) by rw [hQ])
  · exact Or.inr (Submodule.ext fun w ↦ show w ∈ Q ↔ w ∈ (⊤ : Submodule B W) by rw [hQ])

set_option backward.isDefEq.respectTransparency false in
/-- A jointly irreducible target of a surjective joint map is a simple
quotient of the source action algebra, with its given group and Lie actions.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_jointAction_simpleQuotient
    (ρ : Representation ℂ K V) (d : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (π : Representation ℂ K W) (l : g →ₗ⁅ℂ⁆ Module.End ℂ W)
    [IsSimpleModule (jointActionAlgebra π l) W]
    (p : V →ₗ[ℂ] W) (hp : Function.Surjective p)
    (hK : ∀ t v, p (ρ t v) = π t (p v))
    (hLie : ∀ X v, p (d X v) = l X (p v)) :
    let A := jointActionAlgebra ρ d
    ∃ (m : Module A W),
      let := m
      ∃ (s : IsScalarTower ℂ A W),
        let := s
        IsSimpleModule A W ∧
        (∀ t w, algebraActionRepresentation (jointActionCompactHom ρ d) W t w = π t w) ∧
        (∀ X w, jointActionModuleLieHom ρ d W X w = l X w) ∧
        ∃ P : V →ₗ[A] W, ∀ v, P v = p v := by
  obtain ⟨φ, hφ, hφp⟩ := exists_jointActionAlgebra_surjection ρ d π l p hp hK hLie
  let A := jointActionAlgebra ρ d
  let B := jointActionAlgebra π l
  let m : Module A W := Module.compHom W φ.toRingHom
  let := m
  have hsmul (a : A) (w : W) : a • w = φ a • w := rfl
  let s : IsScalarTower ℂ A W := ⟨fun c a w ↦ by
    rw [hsmul, map_smul, smul_assoc, hsmul]⟩
  let := s
  have hpA (a : A) (v : V) : p (a • v) = a • p v := hφp a v
  refine ⟨m, s, simpleModule_compHom φ.toRingHom hφ, ?_, ?_, ?_⟩
  · intro t w
    obtain ⟨v, rfl⟩ := hp w
    change (jointActionCompactHom ρ d t : A) • p v = π t (p v)
    rw [← hpA]
    exact hK t v
  · intro X w
    obtain ⟨v, rfl⟩ := hp w
    let a : A := ⟨d X, Algebra.subset_adjoin (Or.inr ⟨X, rfl⟩)⟩
    change a • p v = l X (p v)
    rw [← hpA]
    exact hLie X v
  · exact ⟨{ toFun := p, map_add' := p.map_add, map_smul' := hpA }, fun _ ↦ rfl⟩

end Langlands.RealCoveringGroups
