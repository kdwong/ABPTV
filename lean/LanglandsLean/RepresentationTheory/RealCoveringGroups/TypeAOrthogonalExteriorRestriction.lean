import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADeterminantKernelAtlas
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorCompactOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorOrbitDeletion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorSmooth

/-! # Restriction of the orthogonal exterior tensor orbits -/

noncomputable section

open Matrix Representation
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "H" => (GeneralLinearGroup.det.comp (K).subtype).ker
local notation "SO" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "W[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "V[" k "]" => (W[k] ⊗[ℂ] W[k])
local notation "C[" k "," x "]" => (compactExteriorTensorOrbitSpan k x).toSubmodule
local notation "s" => ((H).subtype.comp (typeASpecialOrthogonalToDeterminantKernel (J := J)))

private def typeAOrthogonalComplexMatrix : K →* Matrix J J ℂ :=
  (algebraMap ℝ ℂ).mapMatrix.toMonoidHom.comp ((Units.coeHom M).comp (K).subtype)

/-- The exterior tensor square of the actual orthogonal action.

Blueprint: unitary_shimura.type_a_orthogonal_exterior_restriction
-/
def typeAOrthogonalExteriorTensorRepresentation (k : ℕ) : Representation ℂ K V[k] :=
  matrixExteriorTensorRepresentation typeAOrthogonalComplexMatrix k

local notation "E[" k "]" => typeAOrthogonalExteriorTensorRepresentation (J := J) k

/-- Restriction to the special orthogonal group recovers its original action.

Blueprint: unitary_shimura.type_a_orthogonal_exterior_restriction
-/
theorem typeAOrthogonalExteriorTensor_apply_specialOrthogonal (k : ℕ) (g : SO) :
    E[k] (s g) = compactExteriorTensorRepresentation k g :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The action of an orthogonal element maps each connected exterior
orbit span to the connected orbit span of the translated tensor.

Blueprint: unitary_shimura.type_a_orthogonal_exterior_restriction
-/
theorem typeAOrthogonalExteriorTensor_map_connectedOrbit (k : ℕ) (g : K) (x : V[k]) :
    Submodule.map (E[k] g) C[k,x] = C[k,E[k] g x] := by
  have hnormal (a : K) (t : SO) : ∃ u : SO, s u * a = a * s t := by
    have ht : a * s t * a⁻¹ ∈ H :=
      (inferInstance : (H).Normal).conj_mem _ (typeASpecialOrthogonalToDeterminantKernel t).property a
    obtain ⟨u, hu⟩ := typeASpecialOrthogonalToDeterminantKernel_surjective ⟨_, ht⟩
    have hu' : s u = a * s t * a⁻¹ := congrArg Subtype.val hu
    exact ⟨u, by rw [hu', mul_assoc (a * s t), inv_mul_cancel, mul_one]⟩
  have hmove (t u : SO) (he : s u * g = g * s t) :
      compactExteriorTensorRepresentation k u (E[k] g x) =
        E[k] g (compactExteriorTensorRepresentation k t x) := by
    rw [← typeAOrthogonalExteriorTensor_apply_specialOrthogonal k u,
      ← typeAOrthogonalExteriorTensor_apply_specialOrthogonal k t,
      ← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply]
  change Submodule.map (E[k] g) (Submodule.span ℂ (Set.range
    fun t : SO ↦ compactExteriorTensorRepresentation k t x)) =
    Submodule.span ℂ (Set.range fun t : SO ↦ compactExteriorTensorRepresentation k t (E[k] g x))
  rw [Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    obtain ⟨u, hu⟩ := hnormal g t
    exact Submodule.subset_span ⟨u, hmove t u hu⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    obtain ⟨t, ht⟩ := hnormal g⁻¹ u
    have he : s u * g = g * s t := by
      have h := congrArg (fun a : K ↦ g * a * g) ht
      simpa only [mul_assoc, inv_mul_cancel, mul_inv_cancel_left, mul_one] using h.symm
    exact Submodule.subset_span ⟨_, ⟨t, rfl⟩, (hmove t u he).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The orthogonal orbit span is the sum of the special orthogonal orbit
of the tensor and the orbit of its coordinate reflection.

Blueprint: unitary_shimura.type_a_orthogonal_exterior_restriction
-/
theorem typeAOrthogonalExteriorOrbitSpan_eq_sup (j : J) (k : ℕ) (x : V[k]) :
    Submodule.span ℂ (Set.range fun g : K ↦ E[k] g x) =
      C[k,x] ⊔ C[k,E[k] (typeAOrthogonalReflection j) x] := by
  let r := typeAOrthogonalReflection j
  let y := E[k] r x
  change Submodule.span ℂ (Set.range fun g : K ↦ E[k] g x) = C[k,x] ⊔ C[k,y]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change E[k] g x ∈ C[k,x] ⊔ C[k,y]
    rcases typeAOrthogonal_mem_kernel_or_translate j g with hg | hg
    · obtain ⟨h, hh⟩ := typeASpecialOrthogonalToDeterminantKernel_surjective ⟨g, hg⟩
      have he : s h = g := congrArg Subtype.val hh
      rw [← he, typeAOrthogonalExteriorTensor_apply_specialOrthogonal]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨h, rfl⟩)
    · have hg' : g * r⁻¹ ∈ H := by
        have hm := (inferInstance : (H).Normal).conj_mem (r⁻¹ * g) hg r
        simpa only [mul_inv_cancel_left] using hm
      obtain ⟨h, hh⟩ := typeASpecialOrthogonalToDeterminantKernel_surjective ⟨g * r⁻¹, hg'⟩
      have he : s h = g * r⁻¹ := congrArg Subtype.val hh
      have he' : s h * r = g := by rw [he, inv_mul_cancel_right]
      rw [← he', map_mul, Module.End.mul_apply, typeAOrthogonalExteriorTensor_apply_specialOrthogonal]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨h, rfl⟩)
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨h, rfl⟩
      refine Submodule.subset_span ⟨s h, ?_⟩
      change E[k] (s h) x = compactExteriorTensorRepresentation k h x
      rw [typeAOrthogonalExteriorTensor_apply_specialOrthogonal]
    · apply Submodule.span_le.mpr
      rintro _ ⟨h, rfl⟩
      exact Submodule.subset_span ⟨s h * r, by
        change E[k] (s h * r) x = compactExteriorTensorRepresentation k h y
        rw [map_mul, Module.End.mul_apply, typeAOrthogonalExteriorTensor_apply_specialOrthogonal]⟩

private theorem typeAOrthogonalReflection_basis (j i : J) :
    (typeAOrthogonalComplexMatrix (typeAOrthogonalReflection j)).toLin' (Pi.basisFun ℂ J i) =
      (if i = j then (-1 : ℂ) else 1) • Pi.basisFun ℂ J i := by
  ext a
  change ((Matrix.diagonal (fun t : J ↦ if t = j then (-1 : ℝ) else 1)).map
      (algebraMap ℝ ℂ)).toLin' (Pi.basisFun ℂ J i) a = _
  rw [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.map_apply]
  by_cases h : a = i
  · subst a
    by_cases hi : i = j <;> simp [hi]
  · simp [h]

set_option backward.isDefEq.respectTransparency false in
/-- Reflection in the second coordinate of a pair negates the corresponding
coefficient. Reflection outside the pairs fixes the exterior tensor.

Blueprint: unitary_shimura.type_a_orthogonal_exterior_restriction
-/
theorem typeAOrthogonalReflection_exteriorTensor_pair (j : J) (k : ℕ)
    (p : Fin k × Bool ↪ J) (c : Fin k → ℂ) (hp : ∀ i, p (i, false) ≠ j) :
    let c' (i : Fin k) := if p (i, true) = j then -(c i) else c i
    E[k] (typeAOrthogonalReflection j)
      (coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c) =
      coordinatePairWedge p c' ⊗ₜ[ℂ] coordinatePairWedge p c' := by
  intro c'
  let A := (typeAOrthogonalComplexMatrix (typeAOrthogonalReflection j)).toLin'
  have h (i : Fin k) :
      A (Pi.basisFun ℂ J (p (i, false)) + c i • Pi.basisFun ℂ J (p (i, true))) =
        Pi.basisFun ℂ J (p (i, false)) + c' i • Pi.basisFun ℂ J (p (i, true)) := by
    simp only [A, map_add, map_smul, typeAOrthogonalReflection_basis, if_neg (hp i), one_smul]
    by_cases hi : p (i, true) = j <;> simp [hi, c']
  have hw : exteriorPower.map k A (coordinatePairWedge p c) = coordinatePairWedge p c' := by
    rw [coordinatePairWedge, exteriorPower.map_apply_ιMulti]
    exact congrArg (exteriorPower.ιMulti ℂ k) (funext h)
  change TensorProduct.map (exteriorPower.map k A) (exteriorPower.map k A)
    (coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c) = _
  simp only [TensorProduct.map_tmul, hw]

/-- In degree below half the dimension, the orthogonal orbit of the
paired exterior tensor spans its special orthogonal orbit.

Blueprint: unitary_shimura.type_a_orthogonal_exterior_restriction
-/
theorem typeAOrthogonalExteriorOrbitSpan_eq_of_lt (k : ℕ)
    (p : Fin k × Bool ↪ J) (c : Fin k → ℂ) (hk : 2 * k < Fintype.card J) :
    let x := coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c
    Submodule.span ℂ (Set.range fun g : K ↦ E[k] g x) = C[k,x] := by
  classical
  intro x
  obtain ⟨j, hj⟩ : ∃ j : J, j ∉ Set.range p := by
    by_contra! h
    have hsurj : Function.Surjective p := h
    have hle := Fintype.card_le_of_surjective p hsurj
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hle
    omega
  have hp (i : Fin k) (b : Bool) : p (i, b) ≠ j :=
    fun h ↦ hj ⟨(i, b), h⟩
  have href : E[k] (typeAOrthogonalReflection j) x = x := by
    have he := typeAOrthogonalReflection_exteriorTensor_pair j k p c (fun i ↦ hp i false)
    simpa only [hp, if_false] using he
  rw [typeAOrthogonalExteriorOrbitSpan_eq_sup j, href, sup_idem]

/-- The orthogonal orbit span is the sum of the two special orthogonal
orbit spans obtained by choosing either sign in one coordinate pair.

Blueprint: unitary_shimura.type_a_orthogonal_exterior_restriction
-/
theorem typeAOrthogonalExteriorOrbitSpan_pair_eq_sup (k : ℕ)
    (p : Fin k × Bool ↪ J) (c : Fin k → ℂ) (a : Fin k) :
    let x := coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c
    let cₐ (i : Fin k) := if i = a then -(c i) else c i
    let xₐ := coordinatePairWedge p cₐ ⊗ₜ[ℂ] coordinatePairWedge p cₐ
    Submodule.span ℂ (Set.range fun g : K ↦ E[k] g x) = C[k,x] ⊔ C[k,xₐ] := by
  intro x cₐ xₐ
  have hp (i : Fin k) : p (i, false) ≠ p (a, true) := by
    intro he
    exact Bool.false_ne_true (congrArg Prod.snd (p.injective he))
  have hpair (i : Fin k) : p (i, true) = p (a, true) ↔ i = a := by
    constructor
    · exact fun he ↦ congrArg Prod.fst (p.injective he)
    · rintro rfl
      rfl
  have href : E[k] (typeAOrthogonalReflection (p (a, true))) x = xₐ := by
    have he := typeAOrthogonalReflection_exteriorTensor_pair (p (a, true)) k p c hp
    simpa only [hpair] using he
  rw [typeAOrthogonalExteriorOrbitSpan_eq_sup (p (a, true)), href]

/-- The diagonal image of the paired isotropic orthogonal orbit span
lies in the subset deletion kernel.

Blueprint: unitary_shimura.type_a_orthogonal_exterior_restriction
-/
theorem typeAOrthogonalExteriorOrbitSpan_le_comap_subsetDeletion [LinearOrder J]
    (k : ℕ) (p : Fin (k + 1) × Bool ↪ J) (c : Fin (k + 1) → ℂ)
    (hc : ∀ i, c i * c i = -1) :
    let x := coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c
    Submodule.span ℂ (Set.range fun g : K ↦ E[k + 1] g x) ≤
      Submodule.comap (exteriorTensorDiagonal (k + 1)) (LinearMap.ker (subsetDeletion k)) := by
  intro x
  let a : Fin (k + 1) := 0
  let cₐ (i : Fin (k + 1)) := if i = a then -(c i) else c i
  let xₐ := coordinatePairWedge p cₐ ⊗ₜ[ℂ] coordinatePairWedge p cₐ
  have hcₐ (i : Fin (k + 1)) : cₐ i * cₐ i = -1 := by
    by_cases h : i = a <;> simp [cₐ, h, hc]
  have hspan := typeAOrthogonalExteriorOrbitSpan_pair_eq_sup (k + 1) p c a
  change Submodule.span ℂ (Set.range fun g : K ↦ E[k + 1] g x) =
    C[k + 1,x] ⊔ C[k + 1,xₐ] at hspan
  rw [hspan]
  exact sup_le (compactExteriorTensorOrbitSpan_le_comap_subsetDeletion k p c hc)
    (compactExteriorTensorOrbitSpan_le_comap_subsetDeletion k p cₐ hcₐ)

end Langlands.RealCoveringGroups
