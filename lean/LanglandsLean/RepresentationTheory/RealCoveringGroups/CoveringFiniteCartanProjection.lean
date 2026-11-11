import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimplyConnectedSubgroupLift
import Mathlib.GroupTheory.Complement

/-!
# The finite Cartan projection under a covering

The original retraction kernel lifts through its identity-preserving
covering section. Its image is normal and complementary to the actual
inverse-image Cartan subgroup. The quotient construction gives a continuous
retraction onto that original subgroup and proves the projection identity.
-/

noncomputable section

open Topology

namespace Langlands.RealCoveringGroups

variable {B E : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

private theorem covering_section_range_normal
    (p : E →* B) (hp : IsCoveringMap (p : E → B))
    (S : Subgroup B) [S.Normal] [ConnectedSpace S]
    (s : S →* E) (hs : Continuous s) (hps : ∀ u, p (s u) = (u : B)) :
    s.range.Normal := by
  constructor
  rintro x ⟨u, rfl⟩ b
  let a (v : S) : S := ⟨p b * (v : B) * (p b)⁻¹,
    (inferInstance : S.Normal).conj_mem (v : B) v.property (p b)⟩
  have ha : Continuous a :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have he := hp.eq_of_comp_eq
    (g₁ := fun v : S ↦ b * s v * b⁻¹) (g₂ := fun v : S ↦ s (a v))
    ((continuous_const.mul hs).mul continuous_const) (hs.comp ha)
    (by
      funext v
      simp only [Function.comp_apply, map_mul, map_inv, hps]
      rfl)
    (1 : S) (by
      have ha₁ : a 1 = 1 := Subtype.ext (by simp [a])
      simp only [ha₁, map_one, mul_one, mul_inv_cancel])
  exact ⟨a u, (congrFun he u).symm⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A continuous Cartan retraction with simply connected kernel lifts to
a continuous retraction onto the actual inverse-image Cartan subgroup.
The lifted kernel is the image of the original identity-preserving section,
and the original projections commute.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_covering_finiteCartan_projection
    (p : E →* B) (hp : IsCoveringMap (p : E → B))
    (M : Subgroup B) (r : B →* M) (hr : Continuous r)
    (hret : ∀ m : M, r (m : B) = m)
    [SimplyConnectedSpace r.ker] [LocallyPathConnectedSpace r.ker] :
    ∃ (s : r.ker →* E) (rhat : E →* M.comap p),
      Continuous s ∧ (∀ u, p (s u) = (u : B)) ∧
      Continuous rhat ∧
      (∀ x, p.subgroupComap M (rhat x) = r (p x)) ∧
      (∀ m : M.comap p, rhat (m : E) = m) ∧
      rhat.ker = s.range ∧ s.range.Normal := by
  let S := r.ker
  let S₁ := S.comap p
  obtain ⟨s₀, ⟨hs₀, hps₀, _⟩, _⟩ :=
    existsUnique_covering_section_of_simplyConnected (p.subgroupComap S)
      (hp.restrictPreimage (S : Set B))
  let s : S →* E := S₁.subtype.comp s₀
  have hs : Continuous s := continuous_subtype_val.comp hs₀
  have hps (u : S) : p (s u) = (u : B) :=
    congrArg Subtype.val (DFunLike.congr_fun hps₀ u)
  let T := s.range
  let : T.Normal := covering_section_range_normal p hp S s hs hps
  let M₁ := M.comap p
  have hdisj : Disjoint M₁ T := by
    apply Subgroup.disjoint_def.mpr
    intro x hxM hxT
    obtain ⟨u, rfl⟩ := hxT
    have huM : (u : B) ∈ M := by
      change p (s u) ∈ M at hxM
      rwa [hps] at hxM
    have hu₁ : (⟨(u : B), huM⟩ : M) = 1 := (hret _).symm.trans u.property
    have hu : u = 1 := Subtype.ext (congrArg (fun z : M ↦ (z : B)) hu₁)
    simp only [hu, map_one]
  let u (x : E) : S := ⟨(r (p x) : B)⁻¹ * p x, by
    change r ((r (p x) : B)⁻¹ * p x) = 1
    rw [map_mul, map_inv, hret, inv_mul_cancel]⟩
  have hpu (x : E) : p (x * (s (u x))⁻¹) = (r (p x) : B) := by
    rw [map_mul, map_inv, hps]
    simp only [u, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  let k (x : E) : M₁ := ⟨x * (s (u x))⁻¹, by
    change p (x * (s (u x))⁻¹) ∈ M
    rw [hpu]
    exact (r (p x)).property⟩
  have hfactor (x : E) : (k x : E) * s (u x) = x := by
    change x * (s (u x))⁻¹ * s (u x) = x
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  have hcompl : M₁.IsComplement' T := by
    apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj
    apply Set.eq_univ_of_forall
    intro x
    exact ⟨(k x : E), (k x).property, s (u x), ⟨u x, rfl⟩, hfactor x⟩
  let q := QuotientGroup.mk' T
  let f : M₁ →* E ⧸ T := q.comp M₁.subtype
  have hf : Function.Bijective f :=
    Subgroup.isComplement_subgroup_right_iff_bijective.mp hcompl
  let e := MulEquiv.ofBijective f hf
  let rhat : E →* M₁ := e.symm.toMonoidHom.comp q
  have hq (v : S) : q (s v) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨v, rfl⟩
  have hqk (x : E) : q (k x) = q x := by
    change q (x * (s (u x))⁻¹) = q x
    rw [map_mul, map_inv, hq, inv_one, mul_one]
  have hformula (x : E) : rhat x = k x := by
    apply e.injective
    change e (e.symm (q x)) = e (k x)
    rw [e.apply_symm_apply]
    exact (hqk x).symm
  have hu : Continuous u :=
    (((continuous_subtype_val.comp (hr.comp hp.continuous)).inv).mul
      hp.continuous).subtype_mk _
  have hk : Continuous k :=
    (continuous_id.mul (hs.comp hu).inv).subtype_mk _
  have hrhat : Continuous rhat := by
    rw [show (rhat : E → M₁) = k from funext hformula]
    exact hk
  refine ⟨s, rhat, hs, hps, hrhat, ?_, ?_, ?_, inferInstance⟩
  · intro x
    apply Subtype.ext
    change p (rhat x : E) = (r (p x) : B)
    rw [hformula]
    exact hpu x
  · intro m
    change e.symm (e m) = m
    exact e.symm_apply_apply m
  · apply Subgroup.ext
    intro x
    change rhat x = 1 ↔ x ∈ T
    constructor
    · intro hx
      have he : e (rhat x) = q x := e.apply_symm_apply (q x)
      rw [hx, map_one] at he
      exact (QuotientGroup.eq_one_iff x).mp he.symm
    · intro hx
      change e.symm (q x) = 1
      have hqx : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [hqx, map_one]

end Langlands.RealCoveringGroups
