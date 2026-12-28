import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.InvariantCoefficient

/-! # A coefficient with an arbitrary linear form evaluated at the inverse -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}

private theorem inverse_regular (h : G.IsRational ρ) (q : Dual ℂ V) (v : V) :
    ∃ f, ∀ k, G.point k f = q (ρ k⁻¹ v) := by
  obtain ⟨f,hf⟩ := h.2 v q
  exact ⟨HopfAlgebra.antipode ℂ f,fun k ↦ (point_inv k f).symm.trans (hf _)⟩

/-- Coefficients of the inverse are regular on the algebraic group.

Blueprint: harish_chandra.inverse_coefficient
-/
def inverseCoefficient (h : G.IsRational ρ) (q : Dual ℂ V) : V →ₗ[ℂ] G.Coord where
  toFun v := (inverse_regular h q v).choose
  map_add' x y := G.separates fun k ↦ by
    rw [(inverse_regular h q (x+y)).choose_spec k, map_add, map_add, map_add,
      (inverse_regular h q x).choose_spec k,(inverse_regular h q y).choose_spec k]
  map_smul' z x := G.separates fun k ↦ by
    rw [RingHom.id_apply,(inverse_regular h q (z • x)).choose_spec k,
      map_smul,map_smul,map_smul,(inverse_regular h q x).choose_spec k]

/-- Evaluation of an inverse coefficient.

Blueprint: harish_chandra.inverse_differential
-/
theorem inverseCoefficient_point (h : G.IsRational ρ) (q : Dual ℂ V) (v : V) (k : K) :
    G.point k (inverseCoefficient h q v) = q (ρ k⁻¹ v) :=
  (inverse_regular h q v).choose_spec k

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {P : HarishChandraPair K g}
  {σ : g →ₗ⁅ℂ⁆ End ℂ V}

set_option backward.isDefEq.respectTransparency false in
private theorem finite_agreement (h : IsGKModule P ρ σ) (q : Dual ℂ V) (v w : V) :
    ∃ f : (finitePart ρ.dual).toSubmodule,
      (∀ k, f.val (ρ k v) = q (ρ k v)) ∧ f.val w = q w := by
  obtain ⟨B,hv,hB⟩ := h.1.1 v
  obtain ⟨C,hw,hC⟩ := h.1.1 w
  let S := B ⊔ C
  have : Module.Finite ℂ S.toSubmodule := by
    unfold S
    rw [Subrepresentation.toSubmodule_sup]
    infer_instance
  obtain ⟨a,ha⟩ := equivariant_retraction (h.1.semisimple P.reductive) S
  let t : S.toRepresentation.dual.IntertwiningMap ρ.dual :=
    ⟨a.toLinearMap.dualMap, fun k ↦ LinearMap.ext fun b ↦ LinearMap.ext fun x ↦ by
      change b (S.toRepresentation k⁻¹ (a x)) = b (a (ρ k⁻¹ x))
      rw [a.isIntertwining]⟩
  let b := q.comp S.toSubmodule.subtype
  have he (x : V) (hx : x ∈ S) : t b x = q x := by
    change q (a x).val = q x
    rw [show a x = ⟨x,hx⟩ from ha ⟨x,hx⟩]
  exact ⟨⟨t b,t.range _ _,⟨b,rfl⟩,Module.Finite.range t.toLinearMap⟩,
    fun k ↦ he _ (S.apply_mem_toSubmodule k ((show B ≤ S from le_sup_left) hv)),he _ ((show C ≤ S from le_sup_right) hw)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Left-invariant differentiation acts by the negative compact differential
on the translated vector.

Blueprint: harish_chandra.inverse_differential
-/
theorem inverseCoefficient_derivative (h : IsGKModule P ρ σ) (q : Dual ℂ V) (v : V)
    (Y : P.group.Lie) (k : K) :
    P.group.point k (Y.val (inverseCoefficient h.1 q v)) =
      -q (σ (P.embedding Y) (ρ k⁻¹ v)) := by
  let w := ρ k⁻¹ v
  obtain ⟨f,hf,hf'⟩ := finite_agreement h q w (σ (P.embedding Y) w)
  let l := (Dual.eval ℂ V w).comp (finitePart ρ.dual).toSubmodule.subtype
  obtain ⟨b,hb,hb'⟩ := (contragredient h).2.2 Y f l
  obtain ⟨u,hu,hu'⟩ := Orbit.invariant_value P.group Y (inverseCoefficient h.1 q v) k
  have he : b = u := by
    apply P.group.separates
    intro z
    rw [hb,hu,inverseCoefficient_point,mul_inv_rev,map_mul,End.mul_apply]
    exact hf z⁻¹
  rw [← hu',← he,hb']
  exact congrArg Neg.neg hf'

end Langlands.HarishChandra.Jacquet
