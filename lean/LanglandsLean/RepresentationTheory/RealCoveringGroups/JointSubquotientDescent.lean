import LanglandsLean.RepresentationTheory.RealCoveringGroups.TensorProductDistinguishedSubquotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionReparametrization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedSubquotientEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedConstituentActions
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedFiniteIndexEmbedding
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantFormEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteIndexUnitarity

/-! # Descent of a simple joint subquotient under surjective pullback -/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K' H g' g V' V U W : Type*} [Group K'] [Group H]
  [LieRing g'] [LieAlgebra ℂ g'] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  (ρ' : Representation ℂ K' V') (d' : g' →ₗ⁅ℂ⁆ Module.End ℂ V')
  (ρ : Representation ℂ H V) (d : g →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "𝒜" => jointActionAlgebra ρ' d'
local notation "ℬ" => jointActionAlgebra ρ d
local notation "κ'" => jointActionCompactHom ρ' d'
local notation "κ" => jointActionCompactHom ρ d

local instance jointDescentSourceSubmoduleAddCommGroup (S : Submodule 𝒜 V') :
    AddCommGroup S := Submodule.addCommGroup (R := 𝒜) S
local instance jointDescentTargetSubmoduleAddCommGroup
    {K : Type*} [Group K] {ρ₀ : Representation ℂ K V}
    (S : Submodule (jointActionAlgebra ρ₀ d) V) : AddCommGroup S :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ₀ d) S

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- A product-side simple subquotient containing a compact type pulled
back from downstairs descends along a surjective ambient comparison.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_simpleJointTypeSubquotient_of_surjective_pullback
    (p : K' →* H) (hp : Function.Surjective p)
    (t : g' →ₗ⁅ℂ⁆ g) (ht : Function.Surjective t)
    (e : Representation.Equiv ρ' (ρ.comp p))
    (he : ∀ X v, e (d' X v) = d (t X) (e v))
    (μ : Representation ℂ H U) (π : Representation ℂ K' W) (s : g' →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hW : IsSimpleJointTypeSubquotient ρ' d' (μ.comp p) π s) :
    ∃ (P : Submodule ℬ V) (N : Submodule ℬ P)
      (F : Representation.Equiv ((algebraActionRepresentation κ (P ⧸ N)).comp p) π),
      IsSimpleModule ℬ (P ⧸ N) ∧
      (∀ X v, F (jointActionModuleLieHom ρ d (P ⧸ N) (t X) v) = s X (F v)) ∧
      ∃ f : μ.IntertwiningMap (algebraActionRepresentation κ (P ⧸ N)), f ≠ 0 := by
  obtain ⟨S, T, E, hs, hEL, f, hf⟩ := hW
  obtain ⟨c, hc⟩ := exists_jointActionAlgebra_equiv_of_surjective_intertwining_equiv
    ρ' d' ρ d p hp t ht e he
  let : RingHomInvPair c.toRingHom c.symm.toRingHom := RingHomInvPair.of_ringEquiv c.toRingEquiv
  let : RingHomInvPair c.symm.toRingHom c.toRingHom :=
    RingHomInvPair.of_ringEquiv_symm c.toRingEquiv
  let : RingHomInvPair c.symm.symm.toRingHom c.symm.toRingHom :=
    RingHomInvPair.of_ringEquiv_symm c.symm.toRingEquiv
  let : RingHomSurjective c.symm.toRingHom := ⟨c.symm.surjective⟩
  let ec : V' ≃ₛₗ[c.toRingHom] V :=
    { e.toLinearEquiv.toEquiv with
      map_add' := e.map_add
      map_smul' := hc }
  obtain ⟨P, N, ⟨q⟩⟩ := exists_original_quotient_image_semilinearEquiv c ec S T
  change (P ⧸ N) ≃ₛₗ[c.symm.toRingHom] (S ⧸ T) at q
  have hPN : IsSimpleModule ℬ (P ⧸ N) :=
    (LinearMap.isSimpleModule_iff_of_bijective q.toLinearMap q.bijective).mpr hs
  have hk (k : K') : c (κ' k) = κ (p k) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    obtain ⟨v', rfl⟩ := e.surjective v
    exact (hc (κ' k) v').symm.trans (e.toIntertwiningMap.isIntertwining _ _ k v')
  have hL (X : g') : c (jointActionLieHom ρ' d' X) = jointActionLieHom ρ d (t X) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    obtain ⟨v', rfl⟩ := e.surjective v
    exact (hc (jointActionLieHom ρ' d' X) v').symm.trans (he X v')
  let qC : (P ⧸ N) ≃ₗ[ℂ] (S ⧸ T) :=
    { q.toEquiv with
      map_add' := q.map_add
      map_smul' := fun z v ↦ by
        simpa using q.map_smulₛₗ (algebraMap ℂ ℬ z) v }
  have hqC (v : P ⧸ N) : qC v = q v := rfl
  let qK : Representation.Equiv ((algebraActionRepresentation κ (P ⧸ N)).comp p)
      (algebraActionRepresentation κ' (S ⧸ T)) :=
    .mk qC (fun k ↦ LinearMap.ext fun v ↦ by
      change qC (κ (p k) • v) = κ' k • qC v
      rw [hqC, hqC, q.map_smulₛₗ, ← hk k]
      exact congrArg (fun a : 𝒜 ↦ a • q v) (c.symm_apply_apply (κ' k)))
  have hqL (X : g') (v : P ⧸ N) :
      qK (jointActionModuleLieHom ρ d (P ⧸ N) (t X) v) =
        jointActionModuleLieHom ρ' d' (S ⧸ T) X (qK v) := by
    change q (jointActionLieHom ρ d (t X) • v) = jointActionLieHom ρ' d' X • q v
    rw [q.map_smulₛₗ, ← hL X]
    exact congrArg (fun a : 𝒜 ↦ a • q v) (c.symm_apply_apply (jointActionLieHom ρ' d' X))
  let f₀ := qK.symm.toIntertwiningMap.comp f
  let fH : μ.IntertwiningMap (algebraActionRepresentation κ (P ⧸ N)) :=
    ⟨f₀.toLinearMap, fun k ↦ by
      obtain ⟨k', rfl⟩ := hp k
      exact f₀.isIntertwining' k'⟩
  refine ⟨P, N, qK.trans E, hPN, ?_, fH, ?_⟩
  · intro X v
    change E (qK (jointActionModuleLieHom ρ d (P ⧸ N) (t X) v)) = s X (E (qK v))
    exact (congrArg E (hqL X v)).trans (hEL X (qK v))
  · intro h
    apply hf
    apply DFunLike.ext
    intro v
    have hz := DFunLike.congr_fun h v
    change qK.symm (f v) = 0 at hz
    exact qK.symm.injective (hz.trans (map_zero qK.symm).symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- Under the surjective comparison with the restricted principal series,
the simple product subquotient embeds into the pullback of the restriction
of the original constituent, through the prescribed compact type.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_jointEmbedding_of_surjective_pullback_finiteIndex
    {K : Type*} [Group K] {ρ₀ : Representation ℂ K V}
    (H₀ : Subgroup K) [H₀.FiniteIndex]
    (p : K' →* H₀) (hp : Function.Surjective p)
    (t : g' →ₗ⁅ℂ⁆ g) (ht : Function.Surjective t)
    (e : Representation.Equiv ρ' ((ρ₀.comp H₀.subtype).comp p))
    (he : ∀ X v, e (d' X v) = d (t X) (e v))
    (adj : K → g → g) (hcov : ∀ k X v, ρ₀ k (d X v) = d (adj k X) (ρ₀ k v))
    (S : Submodule (jointActionAlgebra ρ₀ d) V)
    (N : Submodule (jointActionAlgebra ρ₀ d) S)
    (hs : IsSimpleModule (jointActionAlgebra ρ₀ d) (S ⧸ N))
    (μ : Representation ℂ H₀ U)
    (f : μ.IntertwiningMap ((algebraActionRepresentation
      (jointActionCompactHom ρ₀ d) (S ⧸ N)).comp H₀.subtype))
    (hf : f ≠ 0) (hD : HasDistinguishedJointTypeSubquotient μ (ρ₀.comp H₀.subtype) d)
    (π : Representation ℂ K' W) (s : g' →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hW : IsSimpleJointTypeSubquotient ρ' d' (μ.comp p) π s) :
    ∃ j : π.IntertwiningMap (((algebraActionRepresentation
      (jointActionCompactHom ρ₀ d) (S ⧸ N)).comp H₀.subtype).comp p),
      Function.Injective j ∧
      ∀ X w, j (s X w) = jointActionModuleLieHom ρ₀ d (S ⧸ N) (t X) (j w) := by
  let ρH : Representation ℂ H₀ V := ρ₀.comp H₀.subtype
  let κH := jointActionCompactHom ρH d
  let Q := S ⧸ N
  let ρQ := algebraActionRepresentation (jointActionCompactHom ρ₀ d) Q
  let dQ := jointActionModuleLieHom ρ₀ d Q
  obtain ⟨P, M, F, hP, hFL, a, ha⟩ :=
    exists_simpleJointTypeSubquotient_of_surjective_pullback ρ' d' ρH d p hp t ht e he μ π s hW
  let τ : Representation ℂ H₀ (P ⧸ M) := algebraActionRepresentation κH (P ⧸ M)
  let b := jointActionModuleLieHom ρH d (P ⧸ M)
  have hsub : IsSimpleJointTypeSubquotient ρH d μ τ b :=
    ⟨P, M, Representation.Equiv.refl τ, hP, fun _ _ ↦ rfl, a, ha⟩
  obtain ⟨i, hi, hiL⟩ := exists_jointEmbedding_of_distinguishedSubquotient_finiteIndex
    ρ₀ d H₀ adj hcov S N hs μ f hf hD τ b hsub
  let ip : Representation.IntertwiningMap (τ.comp p) ((ρQ.comp H₀.subtype).comp p) :=
    ⟨i.toLinearMap, fun k ↦ i.isIntertwining' (p k)⟩
  refine ⟨ip.comp F.symm.toIntertwiningMap, hi.comp F.symm.injective, ?_⟩
  intro X w
  obtain ⟨v, rfl⟩ := F.surjective w
  change i (F.symm (s X (F v))) = dQ (t X) (i (F.symm (F v)))
  have hinv : F.symm (s X (F v)) = b (t X) v :=
    (congrArg F.symm (hFL X v).symm).trans (F.symm_apply_apply _)
  rw [hinv, F.symm_apply_apply]
  exact hiL (t X) v

section Unitarity

variable {K₁ K₂ L₁ L₂ V₁ V₂ U₀ : Type*} [Group K₁] [Group K₂]
  [LieRing L₁] [LieAlgebra ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂]
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup U₀] [Module ℂ U₀]
  (π₁ : Representation ℂ K₁ V₁) (s₁ : (ℂ ⊗[ℝ] L₁) →ₗ⁅ℂ⁆ Module.End ℂ V₁)
  (π₂ : Representation ℂ K₂ V₂) (s₂ : (ℂ ⊗[ℝ] L₂) →ₗ⁅ℂ⁆ Module.End ℂ V₂)

local instance jointDescentRealModule (Z : Type*) [AddCommGroup Z] [Module ℂ Z] : Module ℝ Z :=
  Module.restrictScalars ℝ ℂ Z

local instance jointDescentRealScalarTower (Z : Type*) [AddCommGroup Z] [Module ℂ Z] :
    IsScalarTower ℝ ℂ Z :=
  IsScalarTower.restrictScalars ℝ ℂ Z

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
private theorem isUnitarizableDistinguishedConstituent_of_surjective_pullback
    (p : K₁ →* K₂) (hp : Function.Surjective p)
    (r : L₁ →ₗ⁅ℝ⁆ L₂) (hr : Function.Surjective r)
    (c : (ℂ ⊗[ℝ] L₁) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L₂)) (hc : Function.Surjective c)
    (hcR : ∀ z X, c (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] r X)
    (e : Representation.Equiv π₁ (π₂.comp p))
    (he : ∀ X v, e (s₁ X v) = s₂ (c X) (e v))
    (μ : Representation ℂ K₂ U₀)
    (h : IsUnitarizableDistinguishedConstituent π₁ s₁ (μ.comp p)) :
    IsUnitarizableDistinguishedConstituent π₂ s₂ μ := by
  obtain ⟨S, T, hS, ⟨f, hf⟩, hU⟩ := h
  let τ₁ := algebraActionRepresentation (jointActionCompactHom π₁ s₁) (S ⧸ T)
  let d₁ := jointActionModuleLieHom π₁ s₁ (S ⧸ T)
  have hsub : IsSimpleJointTypeSubquotient π₁ s₁ (μ.comp p) τ₁ d₁ :=
    ⟨S, T, Representation.Equiv.refl τ₁, hS, fun _ _ ↦ rfl, f, hf⟩
  obtain ⟨P, N, F, hP, hF, htype⟩ :=
    exists_simpleJointTypeSubquotient_of_surjective_pullback
      π₁ s₁ π₂ s₂ p hp c hc e he μ τ₁ d₁ hsub
  let τ₂ := algebraActionRepresentation (jointActionCompactHom π₂ s₂) (P ⧸ N)
  let d₂ := jointActionModuleLieHom π₂ s₂ (P ⧸ N)
  have hFR (X : L₁) (v : P ⧸ N) :
      F (((realLieAction d₂).comp r) X v) = realLieAction d₁ X (F v) := by
    change F (d₂ (1 ⊗ₜ[ℝ] r X) v) = d₁ (1 ⊗ₜ[ℝ] X) (F v)
    rw [← hcR]
    exact hF (1 ⊗ₜ[ℝ] X) v
  have hpull : IsUnitarizable (τ₂.comp p) ((realLieAction d₂).comp r) :=
    (isUnitarizable_iff_of_intertwining_equiv F hFR).mpr hU
  have hcompact :=
    (isUnitarizable_comp_iff_of_surjective p hp τ₂ ((realLieAction d₂).comp r)).mp hpull
  exact ⟨P, N, hP, htype,
    (isUnitarizable_comp_lieHom_iff_of_surjective r hr τ₂ (realLieAction d₂)).mp hcompact⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- Isomorphisms of the compact group and real Lie algebra that intertwine
the original actions preserve unitarizability of the distinguished constituent
for any compact type transported by the same compact group isomorphism.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem isUnitarizableDistinguishedConstituent_iff_of_equiv
    (p : K₁ ≃* K₂) (r : L₁ ≃ₗ⁅ℝ⁆ L₂)
    (c : (ℂ ⊗[ℝ] L₁) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L₂))
    (hc : ∀ z X, c (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] r X)
    (e : Representation.Equiv π₁ (π₂.comp p.toMonoidHom))
    (he : ∀ X v, e (s₁ X v) = s₂ (c X) (e v))
    (μ : Representation ℂ K₂ U₀) :
    IsUnitarizableDistinguishedConstituent π₁ s₁ (μ.comp p.toMonoidHom) ↔
      IsUnitarizableDistinguishedConstituent π₂ s₂ μ := by
  refine ⟨isUnitarizableDistinguishedConstituent_of_surjective_pullback π₁ s₁ π₂ s₂
    p.toMonoidHom p.surjective r.toLieHom r.surjective c.toLieHom c.surjective hc e he μ, ?_⟩
  let e' : Representation.Equiv π₂ (π₁.comp p.symm.toMonoidHom) :=
    .mk e.symm.toLinearEquiv (fun k ↦ LinearMap.ext fun v ↦ by
      change e.symm (π₂ k v) = π₁ (p.symm k) (e.symm v)
      have h := e.symm.toIntertwiningMap.isIntertwining _ _ (p.symm k) v
      change e.symm (π₂ (p (p.symm k)) v) = π₁ (p.symm k) (e.symm v) at h
      simpa only [p.apply_symm_apply] using h)
  have he' (X : ℂ ⊗[ℝ] L₂) (v : V₂) :
      e' (s₂ X v) = s₁ (c.symm X) (e' v) := by
    change e.symm (s₂ X v) = s₁ (c.symm X) (e.symm v)
    apply e.injective
    change e (e.symm (s₂ X v)) = e (s₁ (c.symm X) (e.symm v))
    rw [e.apply_symm_apply, he, c.apply_symm_apply, e.apply_symm_apply]
  have hc' (z : ℂ) (X : L₂) : c.symm (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] r.symm X := by
    apply c.injective
    change c (c.symm (z ⊗ₜ[ℝ] X)) = c (z ⊗ₜ[ℝ] r.symm X)
    rw [c.apply_symm_apply, hc, r.apply_symm_apply]
  have hμ : (μ.comp p.toMonoidHom).comp p.symm.toMonoidHom = μ := by
    apply MonoidHom.ext
    intro k
    exact congrArg μ (p.apply_symm_apply k)
  intro h
  apply isUnitarizableDistinguishedConstituent_of_surjective_pullback π₂ s₂ π₁ s₁
    p.symm.toMonoidHom p.symm.surjective r.symm.toLieHom r.symm.surjective c.symm.toLieHom
    c.symm.surjective hc' e' he' (μ.comp p.toMonoidHom)
  exact hμ.symm ▸ h

end Unitarity

end Langlands.RealCoveringGroups
