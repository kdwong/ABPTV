import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComponentMultiplicity
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Spherical multiplicity under compact coinduction

Home node: `unitary_shimura.compact_component_coinduction`.

When the compact group is the product of its finite Cartan intersection
and a subgroup, coinduction identifies the spherical multiplicity spaces.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open Representation
open scoped BigOperators Classical InnerProductSpace

variable {G U : Type*} [Group G] [AddCommGroup U] [Module ℂ U]
  (A K H : Subgroup G) (hHK : H ≤ K) (σ : Representation ℂ H U)

local notation "M[" L "]" => (A ⊓ L)
local notation "iM[" L "]" => Subgroup.inclusion (inf_le_right : M[L] ≤ L)
local notation "iH" => Subgroup.inclusion hHK
local notation "V" => coindV iH σ
local notation "π" => coind iH σ
local notation "C[" L "," ρ "]" => CompactMultiplicity A L (Representation.trivial ℂ ↥(M[L]) ℂ) ρ
local notation "sph[" L "," r "]" =>
  compactMultiplicityRepresentation (μ := r) (trivial_comp_cartan_inclusion A L)

private def supportedOrbit (u : U) (k : K) : U :=
  if hk : (k : G) ∈ H then σ ⟨k, hk⟩ u else 0

private theorem mul_left_mem_iff (h : H) (k : K) :
    ((iH h * k : K) : G) ∈ H ↔ (k : G) ∈ H := by
  constructor
  · intro hk
    have he := H.mul_mem (H.inv_mem h.property) hk
    change (h : G)⁻¹ * ((h : G) * (k : G)) ∈ H at he
    simpa only [inv_mul_cancel_left] using he
  · exact H.mul_mem h.property

private theorem mul_right_mem_iff (h : H) (k : K) :
    ((k * iH h : K) : G) ∈ H ↔ (k : G) ∈ H := by
  constructor
  · intro hk
    have he := H.mul_mem hk (H.inv_mem h.property)
    change ((k : G) * (h : G)) * (h : G)⁻¹ ∈ H at he
    simpa only [mul_inv_cancel_right] using he
  · intro hk
    exact H.mul_mem hk h.property

private def supportedCoindIntertwiner : IntertwiningMap σ ((π).comp iH) where
  toLinearMap :=
    { toFun := fun u ↦ ⟨supportedOrbit K H σ u, fun h k ↦ by
        change supportedOrbit K H σ u (iH h * k) = σ h (supportedOrbit K H σ u k)
        by_cases hk : (k : G) ∈ H
        · have hhk := (mul_left_mem_iff K H hHK h k).mpr hk
          simp only [supportedOrbit, dif_pos hk, dif_pos hhk]
          change σ (h * (⟨k, hk⟩ : H)) u = σ h (σ ⟨k, hk⟩ u)
          rw [map_mul, Module.End.mul_apply]
        · have hhk : ((iH h * k : K) : G) ∉ H :=
            (mul_left_mem_iff K H hHK h k).not.mpr hk
          simp only [supportedOrbit, dif_neg hhk, dif_neg hk, map_zero]⟩
      map_add' := fun u v ↦ by
        apply Subtype.ext
        funext k
        change supportedOrbit K H σ (u + v) k =
          supportedOrbit K H σ u k + supportedOrbit K H σ v k
        by_cases hk : (k : G) ∈ H <;> simp [supportedOrbit, hk]
      map_smul' := fun c u ↦ by
        apply Subtype.ext
        funext k
        change supportedOrbit K H σ (c • u) k = c • supportedOrbit K H σ u k
        by_cases hk : (k : G) ∈ H <;> simp [supportedOrbit, hk] }
  isIntertwining' h := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    funext k
    change supportedOrbit K H σ (σ h u) k = supportedOrbit K H σ u (k * iH h)
    by_cases hk : (k : G) ∈ H
    · have hkh := (mul_right_mem_iff K H hHK h k).mpr hk
      simp only [supportedOrbit, dif_pos hk, dif_pos hkh]
      change σ ⟨k, hk⟩ (σ h u) = σ ((⟨k, hk⟩ : H) * h) u
      rw [map_mul, Module.End.mul_apply]
    · have hkh : ((k * iH h : K) : G) ∉ H :=
        (mul_right_mem_iff K H hHK h k).not.mpr hk
      simp only [supportedOrbit, dif_neg hkh, dif_neg hk]

local notation "J" => supportedCoindIntertwiner K H hHK σ

private def coindEvalOne : V →ₗ[ℂ] U :=
  (LinearMap.proj (1 : K)).comp (coindV iH σ).subtype

local notation "ev" => coindEvalOne K H hHK σ

variable [Fintype ↥(A ⊓ K)]

private def cartanSum : V →ₗ[ℂ] V := ∑ m : ↥(M[K]), π (iM[K] m)

local notation "P" => cartanSum A K H hHK σ

private theorem cartanSum_apply (F : V) : P F = ∑ m : ↥(M[K]), π (iM[K] m) F := by
  simp only [cartanSum, LinearMap.sum_apply]

private theorem cartanSum_left (F : V) (m : ↥(M[K])) : π (iM[K] m) (P F) = P F := by
  rw [cartanSum_apply, map_sum]
  have he := Equiv.sum_comp (Equiv.mulLeft m) (fun j : ↥(M[K]) ↦ π (iM[K] j) F)
  change (∑ j : ↥(M[K]), π (iM[K] (m * j)) F) = _ at he
  simpa only [map_mul, Module.End.mul_apply] using he

private theorem cartanSum_right (F : V) (m : ↥(M[K])) : P (π (iM[K] m) F) = P F := by
  simp only [cartanSum_apply]
  have he := Equiv.sum_comp (Equiv.mulRight m) (fun j : ↥(M[K]) ↦ π (iM[K] j) F)
  change (∑ j : ↥(M[K]), π (iM[K] (j * m)) F) = _ at he
  simpa only [map_mul, Module.End.mul_apply] using he

private def cartanSubgroupCount : ℂ :=
  ((Finset.univ.filter (fun m : ↥(M[K]) ↦ (m : G) ∈ H)).card : ℂ)

local notation "c" => cartanSubgroupCount A K H

private theorem cartanSubgroupCount_ne_zero : c ≠ 0 := by
  have hp : 0 < (Finset.univ.filter (fun m : ↥(M[K]) ↦ (m : G) ∈ H)).card :=
    Finset.card_pos.mpr ⟨1, by simp⟩
  change ((Finset.univ.filter (fun m : ↥(M[K]) ↦ (m : G) ∈ H)).card : ℂ) ≠ 0
  exact_mod_cast hp.ne'

private theorem map_eval_cartanSum_supported
    {X : Type*} [AddCommGroup X] [Module ℂ X] (L : U →ₗ[ℂ] X) (u : U)
    (hu : ∀ (m : ↥(M[K])) (hm : (m : G) ∈ H), L (σ ⟨m, hm⟩ u) = L u) :
    L (ev (P (J u))) = c • L u := by
  rw [cartanSum_apply, map_sum, map_sum]
  have hterm (m : ↥(M[K])) :
      L (ev (π (iM[K] m) (J u))) = if (m : G) ∈ H then L u else 0 := by
    change L (supportedOrbit K H σ u (1 * iM[K] m)) = _
    rw [one_mul]
    change L (if hm : (m : G) ∈ H then σ ⟨m, hm⟩ u else 0) = _
    split_ifs with hm
    · exact hu m hm
    · exact map_zero L
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const]
  exact (Nat.cast_smul_eq_nsmul ℂ _ _).symm

omit [Fintype ↥(A ⊓ K)] in
private theorem exists_subgroup_mul_cartan
    (hprod : ∀ k : K, ∃ m : ↥(M[K]), ∃ h : H, (m : G) * (h : G) = (k : G))
    (k : K) : ∃ h : H, ∃ m : ↥(M[K]), iH h * iM[K] m = k := by
  obtain ⟨m, h, hmh⟩ := hprod k⁻¹
  refine ⟨h⁻¹, m⁻¹, Subtype.ext ?_⟩
  change (h : G)⁻¹ * (m : G)⁻¹ = (k : G)
  rw [← mul_inv_rev, hmh, Subgroup.coe_inv, inv_inv]

/-- Restriction of a coinduced function to the compact Cartan intersection.

Blueprint: unitary_shimura.compact_component_coinduction
-/
def coindEvaluationOnCartan : V →ₗ[ℂ] (↥(M[K]) → U) :=
  LinearMap.pi (fun m ↦ (LinearMap.proj (iM[K] m)).comp (V).subtype)

omit [Fintype ↥(A ⊓ K)] in
/-- Evaluation on the Cartan intersection determines the entire coinduced function.

Blueprint: unitary_shimura.compact_component_coinduction
-/
theorem coindEvaluationOnCartan_injective
    (hprod : ∀ k : K, ∃ m : ↥(M[K]), ∃ h : H, (m : G) * (h : G) = (k : G)) :
    Function.Injective (coindEvaluationOnCartan A K H hHK σ) := by
  intro F B he
  apply Subtype.ext
  funext k
  obtain ⟨h, m, rfl⟩ := exists_subgroup_mul_cartan A K H hHK hprod k
  rw [F.property, B.property]
  exact congrArg (σ h) (congrFun he m)

/-- Coinduction from the subgroup is finite-dimensional under the compact
factorization, because a covariant function is determined on the finite
Cartan intersection.

Blueprint: unitary_shimura.compact_component_coinduction
-/
theorem finiteDimensional_coind_of_compact_factorization [FiniteDimensional ℂ U]
    (hprod : ∀ k : K, ∃ m : ↥(M[K]), ∃ h : H, (m : G) * (h : G) = (k : G)) :
    FiniteDimensional ℂ V := by
  exact FiniteDimensional.of_injective (coindEvaluationOnCartan A K H hHK σ)
    (coindEvaluationOnCartan_injective A K H hHK σ hprod)

omit [Fintype ↥(A ⊓ K)] in
private theorem coind_fixed_eq_of_eval_eq
    (hprod : ∀ k : K, ∃ m : ↥(M[K]), ∃ h : H, (m : G) * (h : G) = (k : G))
    (F B : V)
    (hF : ∀ m : ↥(M[K]), π (iM[K] m) F = F)
    (hB : ∀ m : ↥(M[K]), π (iM[K] m) B = B)
    (he : ev F = ev B) : F = B := by
  apply Subtype.ext
  funext k
  obtain ⟨h, m, hfac⟩ := exists_subgroup_mul_cartan A K H hHK hprod k
  have hval (Y : V) (hY : ∀ m : ↥(M[K]), π (iM[K] m) Y = Y) :
      Y.val (iM[K] m) = ev Y := by
    have he' := congrArg (fun Z : V ↦ Z.val (1 : K)) (hY m)
    change Y.val (1 * iM[K] m) = ev Y at he'
    rwa [one_mul] at he'
  change F.val k = B.val k
  rw [← hfac, F.property, B.property, hval F hF, hval B hB, he]

private theorem eval_cartanSum_invariant (F : V) (m : ↥(M[K])) (hm : (m : G) ∈ H) :
    σ ⟨m, hm⟩ (ev (P F)) = ev (P F) := by
  have he := congrArg (fun Z : V ↦ Z.val (1 : K)) (cartanSum_left A K H hHK σ F m)
  change (P F).val (1 * iM[K] m) = ev (P F) at he
  rw [one_mul] at he
  have hc := (P F).property (⟨m, hm⟩ : H) (1 : K)
  change (P F).val (iM[K] m * 1) = σ ⟨m, hm⟩ (ev (P F)) at hc
  rw [mul_one] at hc
  exact hc.symm.trans he

private theorem invariantFunctional_cartanSum (l : C[K, π]) (F : V) :
    l (P F) = (Fintype.card ↥(M[K]) : ℂ) • l F := by
  have h (m : ↥(M[K])) : l (π (iM[K] m) F) = l F := l.isIntertwining _ _ m F
  change l.toLinearMap (P F) = _
  rw [cartanSum_apply, map_sum]
  simp_rw [IntertwiningMap.toLinearMap_apply, h, Finset.sum_const, Finset.card_univ,
    Nat.cast_smul_eq_nsmul]

set_option backward.isDefEq.respectTransparency false in
/-- If the compact group is the product of the finite Cartan intersection
and a subgroup, restriction along the supported intertwiner identifies
the spherical multiplicity of the coinduced representation with that of
the subgroup representation. The Weyl action is pulled back by inclusion.

Blueprint: unitary_shimura.compact_component_coinduction
-/
def sphericalCompactMultiplicityCoindEquiv
    (hprod : ∀ k : K, ∃ m : ↥(M[K]), ∃ h : H, (m : G) * (h : G) = (k : G)) :
    Representation.Equiv
      ((sph[K, π]).comp (compactComponentNormalizerQuotientMap A K H hHK))
      sph[H, σ] := by
  let R := sphericalCompactMultiplicityRestriction A K H hHK J
  have hc := cartanSubgroupCount_ne_zero A K H
  have hM : (Fintype.card ↥(M[K]) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card ↥(M[K]) ≠ 0)
  apply IntertwiningMap.ofBijective R
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro l hl
    have hz (u : U) : l (J u) = 0 := congrArg (fun z : C[H, σ] ↦ z u) hl
    change l = 0
    ext F
    change l F = 0
    let u := ev (P F)
    have hu : ev (P (J u)) = c • u :=
      map_eval_cartanSum_supported A K H hHK σ LinearMap.id u
        (eval_cartanSum_invariant A K H hHK σ F)
    have he : P (J u) = c • P F := by
      apply coind_fixed_eq_of_eval_eq A K H hHK σ hprod
      · exact cartanSum_left A K H hHK σ (J u)
      · intro m
        rw [map_smul, cartanSum_left]
      · rw [map_smul, hu]
    have hzero : l (c • P F) = 0 := by
      rw [← he, invariantFunctional_cartanSum, hz, smul_zero]
    change l.toLinearMap (c • P F) = 0 at hzero
    rw [map_smul, IntertwiningMap.toLinearMap_apply, invariantFunctional_cartanSum] at hzero
    exact (smul_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left hc)).resolve_left hM
  · intro l
    let L : C[K, π] :=
      { toLinearMap := c⁻¹ • (l.toLinearMap.comp ((ev).comp P))
        isIntertwining' := fun m ↦ by
          apply LinearMap.ext
          intro F
          change c⁻¹ • l (ev (P (π (iM[K] m) F))) = c⁻¹ • l (ev (P F))
          rw [cartanSum_right] }
    refine ⟨L, ?_⟩
    ext u
    change c⁻¹ • l.toLinearMap (ev (P (J u))) = l u
    have hl (m : ↥(M[K])) (hm : (m : G) ∈ H) :
        l.toLinearMap (σ ⟨m, hm⟩ u) = l.toLinearMap u :=
      l.isIntertwining _ _ ⟨m, m.property.1, hm⟩ u
    rw [map_eval_cartanSum_supported A K H hHK σ _ u hl,
      smul_smul, inv_mul_cancel₀ hc, one_smul]
    rfl

/-- Coinduction preserves the existence of an invariant scalar product
when the compact subgroup is normal and the Cartan intersection is finite.

Blueprint: unitary_shimura.compact_component_coinduction
-/
theorem coind_compact_invariant_scalarProduct [(H.comap K.subtype).Normal]
    (hprod : ∀ k : K, ∃ m : ↥(M[K]), ∃ h : H, (m : G) * (h : G) = (k : G))
    (d : InnerProductSpace.Core ℂ U)
    (hσ : ∀ (h : H) (v w : U), d.inner (σ h v) (σ h w) = d.inner v w) :
    ∃ dV : InnerProductSpace.Core ℂ V,
      ∀ (g : K) (F B : V), dV.inner (π g F) (π g B) = dV.inner F B := by
  let : InnerProductSpace.Core ℂ U := d
  let : NormedAddCommGroup U := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ U := InnerProductSpace.ofCore inferInstance
  let E := coindEvaluationOnCartan A K H hHK σ
  let R : V →ₗ[ℂ] PiLp 2 (fun _ : ↥(M[K]) ↦ U) :=
    (WithLp.linearEquiv 2 ℂ (↥(M[K]) → U)).symm.toLinearMap.comp E
  have hR : Function.Injective R :=
    (WithLp.linearEquiv 2 ℂ (↥(M[K]) → U)).symm.injective.comp
      (coindEvaluationOnCartan_injective A K H hHK σ hprod)
  let dV : InnerProductSpace.Core ℂ V :=
    { inner := fun F B ↦ inner ℂ (R F) (R B)
      conj_inner_symm := fun F B ↦ inner_conj_symm (R F) (R B)
      re_inner_nonneg := fun F ↦ inner_self_nonneg
      add_left := fun F B C ↦ by rw [map_add, inner_add_left]
      smul_left := fun F B a ↦ by rw [map_smul, inner_smul_left]
      definite := fun F h ↦ hR ((inner_self_eq_zero.mp h).trans (map_zero R).symm) }
  refine ⟨dV, ?_⟩
  intro g F B
  change (∑ n : ↥(M[K]), inner ℂ ((π g F).val (iM[K] n)) ((π g B).val (iM[K] n))) =
    ∑ n : ↥(M[K]), inner ℂ (F.val (iM[K] n)) (B.val (iM[K] n))
  obtain ⟨h, m, hg⟩ := exists_subgroup_mul_cartan A K H hHK hprod g
  have hterm (n : ↥(M[K])) :
      inner ℂ ((π g F).val (iM[K] n)) ((π g B).val (iM[K] n)) =
        inner ℂ (F.val (iM[K] (n * m))) (B.val (iM[K] (n * m))) := by
    have hn : (iH h : K) ∈ H.comap K.subtype := h.property
    have hc : iM[K] n * iH h * (iM[K] n)⁻¹ ∈ H.comap K.subtype :=
      (inferInstance : (H.comap K.subtype).Normal).conj_mem _ hn (iM[K] n)
    let h' : H := ⟨(n : G) * (h : G) * (n : G)⁻¹, hc⟩
    have he : iM[K] n * g = iH h' * iM[K] (n * m) := by
      rw [← hg]
      apply Subtype.ext
      change (n : G) * ((h : G) * (m : G)) =
        ((n : G) * (h : G) * (n : G)⁻¹) * ((n : G) * (m : G))
      simp only [mul_assoc, inv_mul_cancel_left]
    change inner ℂ (F.val (iM[K] n * g)) (B.val (iM[K] n * g)) = _
    rw [he, F.property, B.property]
    exact hσ h' _ _
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulRight m) (fun n : ↥(M[K]) ↦
    inner ℂ (F.val (iM[K] n)) (B.val (iM[K] n)))

/-- A finite-dimensional coinduced compact module is semisimple if the
inducing representation is unitary and the inducing subgroup is normal.

Blueprint: unitary_shimura.compact_component_coinduction
-/
theorem coind_compact_isSemisimple_of_unitary [(H.comap K.subtype).Normal] [FiniteDimensional ℂ U]
    (hprod : ∀ k : K, ∃ m : ↥(M[K]), ∃ h : H, (m : G) * (h : G) = (k : G))
    (d : InnerProductSpace.Core ℂ U)
    (hσ : ∀ (h : H) (v w : U), d.inner (σ h v) (σ h w) = d.inner v w) :
    IsSemisimpleRepresentation π := by
  obtain ⟨dV, hπ⟩ := coind_compact_invariant_scalarProduct A K H hHK σ hprod d hσ
  let : InnerProductSpace.Core ℂ V := dV
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  let : FiniteDimensional ℂ V := finiteDimensional_coind_of_compact_factorization A K H hHK σ hprod
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  constructor
  intro S
  let T : Subrepresentation π :=
    { toSubmodule := S.toSubmoduleᗮ
      apply_mem_toSubmodule := fun g x hx ↦ by
        apply (S.toSubmodule.mem_orthogonal _).mpr
        intro y hy
        have he := hπ g (π g⁻¹ y) x
        change inner ℂ (π g (π g⁻¹ y)) (π g x) = inner ℂ (π g⁻¹ y) x at he
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at he
        exact he.trans ((S.toSubmodule.mem_orthogonal x).mp hx _
          (S.apply_mem_toSubmodule g⁻¹ hy)) }
  refine ⟨T, ?_⟩
  have h := S.toSubmodule.isCompl_orthogonal
  constructor
  · apply disjoint_iff.mpr
    exact Subrepresentation.toSubmodule_injective h.inf_eq_bot
  · apply codisjoint_iff.mpr
    exact Subrepresentation.toSubmodule_injective h.sup_eq_top

end Langlands.RealCoveringGroups
