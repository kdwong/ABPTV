import LanglandsLean.RepresentationTheory.HarishChandra.Duality.SimpleSocle

/-! # The compact transpose for maps with finite-dimensional target -/

noncomputable section

open Langlands.RealCoveringGroups
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K H U E : Type*} [Group K] [Group H] [AddCommGroup U] [Module ℂ U]
  [Module.Finite ℂ U] [AddCommGroup E] [Module ℂ E]
  {π : Representation ℂ K U} {η : Representation ℂ H E}

/-- For a finite rational representation the full dual is rational.

Blueprint: harish_chandra.finite_transpose
-/
theorem rational_finite_dual {G : ComplexAffineGroup K} (h : G.IsRational π) :
    G.IsRational π.dual := by
  refine ⟨fun v ↦ ⟨⊤, trivial, inferInstance⟩, fun f l ↦ ?_⟩
  let g : (finitePart π.dual).toSubmodule := ⟨f, ⊤, trivial, inferInstance⟩
  exact (rational_dual h).2 g (l.comp (finitePart π.dual).toSubmodule.subtype)

/-- The transpose of a map into a finite representation lands in the
finite contragredient.

Blueprint: harish_chandra.finite_transpose
-/
theorem finite_transpose (i : H →* K) (b : IntertwiningMap η (π.comp i)) :
    ∃ a : IntertwiningMap (π.dual.comp i) (dual η), ∀ f v, (a f).val v = f (b v) := by
  let c : IntertwiningMap (π.dual.comp i) η.dual :=
    ⟨Module.Dual.transpose b.toLinearMap, fun h ↦
      LinearMap.ext fun f ↦ LinearMap.ext fun v ↦ by
        change f (π (i h)⁻¹ (b v)) = f (b (η h⁻¹ v))
        rw [b.isIntertwining, MonoidHom.comp_apply, map_inv i]⟩
  have hc (f : Module.Dual ℂ U) : c f ∈ (finitePart η.dual).toSubmodule :=
    ⟨c.range _ _, ⟨f, rfl⟩, Module.Finite.range c.toLinearMap⟩
  exact ⟨⟨c.toLinearMap.codRestrict _ hc, fun h ↦ LinearMap.ext fun f ↦
    Subtype.ext (c.isIntertwining _ _ h f)⟩, fun _ _ ↦ rfl⟩

/-- For an admissible module transposition out of its contragredient
takes values in the module itself.

Blueprint: harish_chandra.finite_transpose
-/
theorem finite_transpose_back {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    {P : HarishChandraPair H g} {d : g →ₗ⁅ℂ⁆ Module.End ℂ E} (h : IsGKModule P η d)
    (ha : P.group.FiniteMultiplicities η) (i : H →* K)
    (b : IntertwiningMap (dual η) (π.comp i)) :
    ∃ a : IntertwiningMap (π.dual.comp i) η,
      ∀ (f : Module.Dual ℂ U) (v : (finitePart η.dual).toSubmodule), v.val (a f) = f (b v) := by
  obtain ⟨c, hc⟩ := finite_transpose i b
  have hex (f : Module.Dual ℂ U) := finite_double_dual h ha (c f)
  let a := fun f ↦ (hex f).choose
  have he (f : Module.Dual ℂ U) (v : (finitePart η.dual).toSubmodule) :
      v.val (a f) = f (b v) := ((hex f).choose_spec.1 v).symm.trans (hc f v)
  have hu (f : Module.Dual ℂ U) (x : E)
      (hx : ∀ v : (finitePart η.dual).toSubmodule, v.val x = f (b v)) : x = a f :=
    (hex f).choose_spec.2 x fun v ↦ (hc f v).trans (hx v).symm
  let l : Module.Dual ℂ U →ₗ[ℂ] E :=
    { toFun := a
      map_add' f g := (hu _ _ fun v ↦ by rw [map_add, he, he, LinearMap.add_apply]).symm
      map_smul' z f := (hu _ _ fun v ↦ by
        rw [RingHom.id_apply, map_smul, he, LinearMap.smul_apply]).symm }
  refine ⟨⟨l, fun k ↦ LinearMap.ext fun f ↦ ?_⟩, he⟩
  change a (π.dual (i k) f) = η k (a f)
  symm
  apply hu
  intro v
  have ht := he f (dual η k⁻¹ v)
  rw [b.isIntertwining, MonoidHom.comp_apply, map_inv i] at ht
  change v.val (η (k⁻¹)⁻¹ (a f)) = f (π (i k)⁻¹ (b v)) at ht
  rw [inv_inv] at ht
  exact ht

end Langlands.HarishChandra
