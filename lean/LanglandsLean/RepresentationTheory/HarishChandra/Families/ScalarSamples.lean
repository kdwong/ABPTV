import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteQuotientSpectrum
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteRegularSpan

/-! # Scalar values of a family of forms on the reciprocal line -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {D : Set ℂ} {f : D → Dual ℂ V}

/-- Multiplication by the reciprocal parameter on scalar families.

Blueprint: harish_chandra.scalar_samples
-/
def sampleParameter (D : Set ℂ) : End ℂ (D → ℂ) where
  toFun := fun y z ↦ z.val⁻¹ • y z
  map_add' := fun _ _ ↦ funext fun _ ↦ smul_add _ _ _
  map_smul' := fun c y ↦ funext fun z ↦ smul_comm (z.val⁻¹) c (y z)

/-- Scalar values on a vector.

Blueprint: harish_chandra.scalar_samples
-/
def sampleValues (f : D → Dual ℂ V) : V →ₗ[ℂ] (D → ℂ) where
  toFun := fun v z ↦ f z v
  map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
  map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _

/-- Scalar values of a section evaluated at the reciprocal parameter.

Blueprint: harish_chandra.scalar_samples
-/
def sampleSections (f : D → Dual ℂ V) : (ℂ → V) →ₗ[ℂ] (D → ℂ) where
  toFun := fun x z ↦ f z (x z.val⁻¹)
  map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
  map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _

/-- Evaluation of the parameter endomorphism.

Blueprint: harish_chandra.scalar_samples
-/
theorem sampleParameter.apply (y : D → ℂ) (z : D) :
    sampleParameter D y z = z.val⁻¹ • y z := rfl

/-- The parameter acts injectively on the punctured line.

Blueprint: harish_chandra.scalar_samples
-/
theorem sampleParameter.injective (hD : 0 ∉ D) : Function.Injective (sampleParameter D) := by
  intro x y h
  exact funext fun z ↦ smul_right_injective ℂ (inv_ne_zero
    (show z.val ≠ 0 from fun he ↦ hD (he ▸ z.property))) (congrFun h z)

/-- Values on constant sections.

Blueprint: harish_chandra.scalar_samples
-/
theorem sampleSections.constant (f : D → Dual ℂ V) (v) :
    sampleSections f (fun _ ↦ v) = sampleValues f v := rfl

/-- The parameter acts by the reciprocal coordinate.

Blueprint: harish_chandra.scalar_samples
-/
theorem sampleSections.parameter (f : D → Dual ℂ V) (x : ℂ → V) :
    sampleSections f (fun t ↦ t • x t) = sampleParameter D (sampleSections f x) :=
  funext fun z ↦ map_smul (f z) _ _

set_option maxHeartbeats 600000 in
/-- A finite invariant subspace contains only finitely supported functions.

Blueprint: harish_chandra.scalar_samples
-/
theorem sampleParameter.finite_support (W : Submodule ℂ (D → ℂ)) [Module.Finite ℂ W]
    (hw : W.map (sampleParameter D) ≤ W) {y : D → ℂ} (hy : y ∈ W) :
    {z : D | y z ≠ 0}.Finite := by
  classical
  let B : End ℂ W := (sampleParameter D).restrict (Submodule.map_le_iff_le_comap.mp hw)
  let p := B.charpoly
  have hi : Function.Injective (fun z : D ↦ z.val⁻¹) := fun z w h ↦
    Subtype.ext (inv_injective h)
  refine (p.roots.toFinset.finite_toSet.preimage hi.injOn).subset ?_
  intro z hz
  let e : Dual ℂ W := (LinearMap.proj z).comp W.subtype
  have he (w) : e (B w) = z.val⁻¹ • e w := rfl
  have ha := Jacquet.polynomial_weight he p (⟨y,hy⟩ : W)
  rw [show aeval B p = 0 from B.aeval_self_charpoly,LinearMap.zero_apply,map_zero] at ha
  change z.val⁻¹ ∈ p.roots.toFinset
  rw [Multiset.mem_toFinset,mem_roots (show p ≠ 0 from B.charpoly_monic.ne_zero)]
  exact (smul_eq_zero.mp ha.symm).resolve_right hz

/-- Countably many vectors detect all the nonzero forms.

Blueprint: harish_chandra.scalar_samples
-/
theorem sampleValues.countable {s : Set V} (hs : s.Countable) (he : Submodule.span ℂ s = ⊤)
    (hf : ∀ z, f z ≠ 0)
    (h : ∀ v, ∃ W : Submodule ℂ (D → ℂ), Module.Finite ℂ W ∧ sampleValues f v ∈ W ∧
      W.map (sampleParameter D) ≤ W) : D.Countable := by
  have h₁ (v) : {z : D | sampleValues f v z ≠ 0}.Countable := by
    obtain ⟨W,hW,hv,hw⟩ := h v
    exact (sampleParameter.finite_support W hw hv).countable
  apply Set.countable_coe_iff.mp
  apply Set.countable_univ_iff.mp
  refine (hs.biUnion (fun v _ ↦ h₁ v)).mono ?_
  intro z _
  by_contra hn
  apply hf z
  refine LinearMap.ext fun v ↦ LinearMap.eqOn_span (s := s) ?_
    (he.symm ▸ (show v ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top))
  intro w hw
  exact Classical.byContradiction fun hne ↦ hn (Set.mem_iUnion.mpr
    ⟨w,Set.mem_iUnion.mpr ⟨hw,hne⟩⟩)

end Langlands.HarishChandra
