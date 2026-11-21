import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantFormEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ChosenDistinguishedConstituent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedConstituentActions

/-!
# Isomorphism of distinguished constituents along parameter orbits

Two inducing representations are compared through the simple subquotients
containing the prescribed compact type. When such subquotients exist at
every parameter, comparison at the generators extends to their orbits.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

section Comparison

local instance distinguishedOrbitSubmoduleAddCommGroup {K W g : Type*} [Group K] [AddCommGroup W] [Module ℂ W]
    [LieRing g] [LieAlgebra ℂ g] {ρ : Representation ℂ K W}
    {d : g →ₗ⁅ℂ⁆ Module.End ℂ W} (P : Submodule (jointActionAlgebra ρ d) W) :
    AddCommGroup P :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ d) P

/-- Every pair of simple subquotients containing the specified compact type
is isomorphic by a map preserving the compact and Lie algebra actions.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
def JointCompactTypeSubquotientsEquivalent
    {K U W₁ W₂ g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂]
    (μ : Representation ℂ K U)
    (ρ₁ : Representation ℂ K W₁) (d₁ : g →ₗ⁅ℂ⁆ Module.End ℂ W₁)
    (ρ₂ : Representation ℂ K W₂) (d₂ : g →ₗ⁅ℂ⁆ Module.End ℂ W₂) : Prop :=
    let R₁ := jointActionAlgebra ρ₁ d₁
    let R₂ := jointActionAlgebra ρ₂ d₂
    let κ₁ := jointActionCompactHom ρ₁ d₁
    let κ₂ := jointActionCompactHom ρ₂ d₂
    ∀ (S : Submodule R₁ W₁) (N : Submodule R₁ S)
      (S' : Submodule R₂ W₂) (N' : Submodule R₂ S'),
      IsSimpleModule R₁ (S ⧸ N) → IsSimpleModule R₂ (S' ⧸ N') →
      ∀ (f : μ.IntertwiningMap (algebraActionRepresentation κ₁ (S ⧸ N)))
        (f' : μ.IntertwiningMap (algebraActionRepresentation κ₂ (S' ⧸ N'))),
        f ≠ 0 → f' ≠ 0 →
        ∃ F : Representation.Equiv
          (algebraActionRepresentation κ₁ (S ⧸ N))
          (algebraActionRepresentation κ₂ (S' ⧸ N')),
          ∀ (X : g) (v : S ⧸ N), F (jointActionLieRepresentation ρ₁ d₁ (S ⧸ N) X v) =
            jointActionLieRepresentation ρ₂ d₂ (S' ⧸ N') X (F v)

variable {K U W₁ W₂ W₃ g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W₁] [Module ℂ W₁]
  [AddCommGroup W₂] [Module ℂ W₂] [AddCommGroup W₃] [Module ℂ W₃]
  {μ : Representation ℂ K U}
  {ρ₁ : Representation ℂ K W₁} {d₁ : g →ₗ⁅ℂ⁆ Module.End ℂ W₁}
  {ρ₂ : Representation ℂ K W₂} {d₂ : g →ₗ⁅ℂ⁆ Module.End ℂ W₂}
  {ρ₃ : Representation ℂ K W₃} {d₃ : g →ₗ⁅ℂ⁆ Module.End ℂ W₃}

set_option backward.isDefEq.respectTransparency false in
/-- The comparison composes through any family with a distinguished constituent.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem JointCompactTypeSubquotientsEquivalent.trans
    (h₁₂ : JointCompactTypeSubquotientsEquivalent μ ρ₁ d₁ ρ₂ d₂)
    (h₂₃ : JointCompactTypeSubquotientsEquivalent μ ρ₂ d₂ ρ₃ d₃)
    (h₂ : HasDistinguishedJointTypeSubquotient μ ρ₂ d₂) :
    JointCompactTypeSubquotientsEquivalent μ ρ₁ d₁ ρ₃ d₃ := by
  classical
  unfold JointCompactTypeSubquotientsEquivalent at h₁₂ h₂₃ ⊢
  intro R₁ R₃ κ₁ κ₃ S₁ N₁ S₃ N₃ hs₁ hs₃ f₁ f₃ hf₁ hf₃
  have h₂' : HasDistinguishedTypeSubquotient (V := W₂) (jointActionCompactHom ρ₂ d₂) μ := h₂
  let S₂ := h₂'.numerator
  let N₂ := h₂'.denominator
  have hs₂ : IsSimpleModule (jointActionAlgebra ρ₂ d₂) (S₂ ⧸ N₂) :=
    h₂'.constituent_isSimple
  let M := μ.IntertwiningMap (algebraActionRepresentation (jointActionCompactHom ρ₂ d₂) (S₂ ⧸ N₂))
  have hM : Module.finrank ℂ M = 1 := h₂'.constituent_multiplicity
  let : Nontrivial M := Module.nontrivial_of_finrank_pos (hM.symm ▸ Nat.zero_lt_one)
  obtain ⟨f₂, hf₂⟩ := exists_ne (0 : M)
  obtain ⟨e₁₂, he₁₂⟩ := h₁₂ S₁ N₁ S₂ N₂ hs₁ hs₂ f₁ f₂ hf₁ hf₂
  obtain ⟨e₂₃, he₂₃⟩ := h₂₃ S₂ N₂ S₃ N₃ hs₂ hs₃ f₂ f₃ hf₂ hf₃
  refine ⟨e₁₂.trans e₂₃, fun X v ↦ ?_⟩
  change e₂₃ (e₁₂ (jointActionLieRepresentation ρ₁ d₁ (S₁ ⧸ N₁) X v)) =
    jointActionLieRepresentation ρ₃ d₃ (S₃ ⧸ N₃) X (e₂₃ (e₁₂ v))
  rw [he₁₂, he₂₃]

set_option backward.isDefEq.respectTransparency false in
/-- The distinguished constituent is unique for a fixed inducing representation
and parameter, with both the compact and Lie algebra actions.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem JointCompactTypeSubquotientsEquivalent.refl
    (h : HasDistinguishedJointTypeSubquotient μ ρ₁ d₁) :
    JointCompactTypeSubquotientsEquivalent μ ρ₁ d₁ ρ₁ d₁ := by
  classical
  unfold JointCompactTypeSubquotientsEquivalent
  intro R₁ R₁' κ₁ κ₁' S N S' N' hs hs' f f' hf hf'
  have h' : HasDistinguishedTypeSubquotient (V := W₁) (jointActionCompactHom ρ₁ d₁) μ := h
  obtain ⟨e₁⟩ := h'.constituent_unique S N hs f hf
  obtain ⟨e₂⟩ := h'.constituent_unique S' N' hs' f' hf'
  let e := e₁.symm.trans e₂
  refine ⟨.mk (e.restrictScalars ℂ) ?_, ?_⟩
  · intro k
    apply LinearMap.ext
    intro v
    exact e.map_smul (jointActionCompactHom ρ₁ d₁ k) v
  · intro X v
    exact e.map_smul (jointActionLieHom ρ₁ d₁ X) v

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of a joint isomorphism gives the reverse comparison.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem JointCompactTypeSubquotientsEquivalent.symm
    (h : JointCompactTypeSubquotientsEquivalent μ ρ₁ d₁ ρ₂ d₂) :
    JointCompactTypeSubquotientsEquivalent μ ρ₂ d₂ ρ₁ d₁ := by
  unfold JointCompactTypeSubquotientsEquivalent at h ⊢
  intro R₂ R₁ κ₂ κ₁ S₂ N₂ S₁ N₁ hs₂ hs₁ f₂ f₁ hf₂ hf₁
  obtain ⟨e, he⟩ := h S₁ N₁ S₂ N₂ hs₁ hs₂ f₁ f₂ hf₁ hf₂
  refine ⟨e.symm, fun X v ↦ e.injective ?_⟩
  change e (e.symm (jointActionLieRepresentation ρ₂ d₂ (S₂ ⧸ N₂) X v)) =
    e (jointActionLieRepresentation ρ₁ d₁ (S₁ ⧸ N₁) X (e.symm v))
  rw [e.apply_symm_apply, he, e.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- A joint equivalence of the distinguished subquotients transports
positive definite invariant Hermitian forms in both directions.

Blueprint: unitary_shimura.distinguished_constituent_actions
-/
theorem JointCompactTypeSubquotientsEquivalent.unitarizable_iff
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {d₁' : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ W₁}
    {d₂' : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ W₂}
    (h : JointCompactTypeSubquotientsEquivalent μ ρ₁ d₁' ρ₂ d₂')
    (h₁ : HasDistinguishedJointTypeSubquotient μ ρ₁ d₁')
    (h₂ : HasDistinguishedJointTypeSubquotient μ ρ₂ d₂') :
    IsUnitarizableDistinguishedConstituent ρ₁ d₁' μ ↔
      IsUnitarizableDistinguishedConstituent ρ₂ d₂' μ := by
  let S := h₁.numerator
  let N := h₁.denominator
  let S' := h₂.numerator
  let N' := h₂.denominator
  let M := μ.IntertwiningMap
    (algebraActionRepresentation (jointActionCompactHom ρ₁ d₁') (S ⧸ N))
  let M' := μ.IntertwiningMap
    (algebraActionRepresentation (jointActionCompactHom ρ₂ d₂') (S' ⧸ N'))
  let : Nontrivial M := Module.nontrivial_of_finrank_pos
    (h₁.constituent_multiplicity.symm ▸ Nat.zero_lt_one)
  let : Nontrivial M' := Module.nontrivial_of_finrank_pos
    (h₂.constituent_multiplicity.symm ▸ Nat.zero_lt_one)
  obtain ⟨w, hw⟩ := exists_ne (0 : M)
  obtain ⟨w', hw'⟩ := exists_ne (0 : M')
  obtain ⟨e, he⟩ := h S N S' N' h₁.constituent_isSimple h₂.constituent_isSimple w w' hw hw'
  let : Module ℝ (S ⧸ N) := Module.restrictScalars ℝ ℂ _
  let : Module ℝ (S' ⧸ N') := Module.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ (S ⧸ N) := IsScalarTower.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ (S' ⧸ N') := IsScalarTower.restrictScalars ℝ ℂ _
  have hU : IsUnitarizableJointAction ρ₁ d₁' (S ⧸ N) ↔
      IsUnitarizableJointAction ρ₂ d₂' (S' ⧸ N') :=
    isUnitarizable_iff_of_intertwining_equiv e (fun X v ↦ he (1 ⊗ₜ[ℝ] X) v)
  exact (isUnitarizableDistinguishedConstituent_iff ρ₁ d₁' μ h₁ S N h₁.constituent_isSimple w hw).trans
    (hU.trans
      (isUnitarizableDistinguishedConstituent_iff ρ₂ d₂' μ h₂ S' N' h₂.constituent_isSimple w' hw').symm)

end Comparison

section GeneratedAction

variable {K U g Ω Γ : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup U] [Module ℂ U] [Group Γ] [MulAction Γ Ω]
  {μ : Representation ℂ K U}
  (V : Ω → Type*) [∀ q, AddCommGroup (V q)] [∀ q, Module ℂ (V q)]
  (ρ : ∀ q, Representation ℂ K (V q)) (d : ∀ q, g →ₗ⁅ℂ⁆ Module.End ℂ (V q))

/-- Comparison at the generators implies comparison throughout each orbit
of the subgroup they generate, provided every parameter has a distinguished
constituent.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem jointCompactTypeSubquotientsEquivalent_of_mem_closure
    (hJ : ∀ q, HasDistinguishedJointTypeSubquotient μ (ρ q) (d q))
    (S : Set Γ)
    (hS : ∀ s ∈ S, ∀ q, JointCompactTypeSubquotientsEquivalent μ
      (ρ q) (d q) (ρ (s • q)) (d (s • q)))
    {w : Γ} (hw : w ∈ Subgroup.closure S) (q : Ω) :
    JointCompactTypeSubquotientsEquivalent μ (ρ q) (d q) (ρ (w • q)) (d (w • q)) := by
  let Cmp (p q : Ω) := JointCompactTypeSubquotientsEquivalent μ
    (ρ p) (d p) (ρ q) (d q)
  let P : Subgroup Γ :=
    { carrier := {s | ∀ p, Cmp p (s • p)}
      one_mem' := by
        intro p
        change Cmp p ((1 : Γ) • p)
        rw [one_smul]
        exact JointCompactTypeSubquotientsEquivalent.refl (hJ p)
      mul_mem' := by
        intro a b ha hb p
        rw [mul_smul]
        exact (hb p).trans (ha (b • p)) (hJ (b • p))
      inv_mem' := by
        intro a ha p
        have h := (ha (a⁻¹ • p)).symm
        change Cmp (a • (a⁻¹ • p)) (a⁻¹ • p) at h
        rw [smul_inv_smul] at h
        exact h }
  exact ((Subgroup.closure_le P).mpr (show S ⊆ P from hS) hw) q

end GeneratedAction


end Langlands.RealCoveringGroups
