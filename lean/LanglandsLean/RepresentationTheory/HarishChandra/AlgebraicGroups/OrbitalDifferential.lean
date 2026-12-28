import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.CompactDifferential
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularFunctions

/-! # Derivations of a translation invariant algebra -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Orbit

variable {K : Type*} [Group K] {G : ComplexAffineGroup K}
  {A : Subalgebra ℂ (K → ℂ)} (ha : ∀ f ∈ A, G.Regular f)
  (hs : ∀ a : A, ∀ k, (fun x ↦ a.val (x*k)) ∈ A)

/-- A scalar regular function is regular in the vector-valued convention.

Blueprint: harish_chandra.orbital_differential
-/
theorem scalar_regular {f} (hf : G.Regular f) : f ∈ regularFunctions G ℂ := by
  refine ⟨⟨⊤,inferInstance,fun _ ↦ Submodule.mem_top⟩,fun l ↦ ?_⟩
  obtain ⟨a,ha⟩ := hf
  refine ⟨a * algebraMap ℂ G.Coord (l 1),fun k ↦ ?_⟩
  rw [map_mul,ha,AlgHom.commutes,Algebra.algebraMap_self_apply]
  simpa only [smul_eq_mul,mul_one] using (l.map_smul (f k) (1 : ℂ)).symm

include ha hs

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- Differentiation of right translation gives derivations preserving
every translation invariant ideal.

Blueprint: harish_chandra.orbital_differential
-/
theorem translation_differential :
    ∃ D : G.Lie →ₗ[ℂ] Module.End ℂ A,
      (∀ Z (a : A) k, ∃ b, (∀ h, G.point h b = a.val (k*h)) ∧ G.tangent Z b = (D Z a).val k) ∧
      (∀ Z a b, D Z (a*b) = D Z a * b + a * D Z b) ∧
      (∀ I : Ideal A, (∀ a : A, a ∈ I → ∀ k, (⟨_,hs a k⟩ : A) ∈ I) →
        ∀ Z a, a ∈ I → D Z a ∈ I) := by
  let ρ : Representation ℂ K A :=
    { toFun k :=
        { toFun a := ⟨_,hs a k⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_one' := LinearMap.ext fun a ↦ Subtype.ext (funext fun k ↦ congrArg a.val (mul_one k))
      map_mul' := fun x y ↦ LinearMap.ext fun a ↦
        Subtype.ext (funext fun k ↦ congrArg a.val (mul_assoc k x y).symm) }
  have hr : G.IsRational ρ :=
    regularFunctions.rational A.val.toLinearMap (fun _ _ h ↦ Subtype.ext h)
      (fun a ↦ regularFunctions.translate (scalar_regular (ha a.val a.property)))
  let D := compactDifferential hr
  have hD (Z : G.Lie) (a : A) (k : K) :
      ∃ b, (∀ h, G.point h b = a.val (k*h)) ∧ G.tangent Z b = (D Z a).val k :=
    compactDifferential_spec hr Z a ((LinearMap.proj k).comp A.val.toLinearMap)
  refine ⟨D,hD,?_,?_⟩
  · intro Z a b
    refine Subtype.ext (funext fun k ↦ ?_)
    obtain ⟨c,hc,hc'⟩ := hD Z a k
    obtain ⟨d,hd,hd'⟩ := hD Z b k
    obtain ⟨t,ht,ht'⟩ := hD Z (a*b) k
    have he : t = c*d := G.separates fun h ↦ by rw [ht,map_mul,hc,hd]; rfl
    rw [he,G.tangent_mul,hc,hd,mul_one,hc',hd'] at ht'
    exact ht'.symm
  · intro I hi Z a hx
    change D Z a ∈ I.restrictScalars ℂ
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := I.restrictScalars ℂ)]
    apply (Submodule.mem_dualCoannihilator _).mpr
    intro l hl
    obtain ⟨b,hb,hb'⟩ := compactDifferential_spec hr Z a l
    have he : b = 0 := G.separates fun k ↦ by
      rw [hb,map_zero]
      exact (Submodule.mem_dualAnnihilator l).mp hl _ (hi a hx k)
    rw [he,map_zero] at hb'
    exact hb'.symm

end Langlands.HarishChandra.Orbit
