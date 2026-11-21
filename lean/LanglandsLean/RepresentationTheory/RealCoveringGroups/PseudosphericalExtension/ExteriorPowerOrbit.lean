import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.ProjectiveOrbit
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Topology.Algebra.Module.Equiv

/-!
# Compact orbits in exterior powers

## Knowledge base

The geometric prerequisites of Proposition 5.2.
-/

section

noncomputable section

open Set Module
open scoped Pointwise

namespace Langlands

attribute [local instance] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

private local instance : CompleteSpace E := FiniteDimensional.complete ℂ E

/-- Suppose that each infinitesimal action on an orbit representative is
the sum of a scalar multiple of that representative and the derivative of
an operator curve in the orbit. Then the orbit contains an invariant line
for the solvable Lie algebra. -/
theorem exists_invariant_line_of_compact_operatorOrbit
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSolvable L]
    (D : L →ₗ⁅ℂ⁆ Module.End ℂ E) {C : Set (E →L[ℂ] E)}
    (hC : IsCompact C) (hne : C.Nonempty) (w : E) (hw : ∀ g ∈ C, g w ≠ 0)
    (htan : ∀ (g : E →L[ℂ] E), g ∈ C → ∀ X : L,
      ∃ (A : E →L[ℂ] E) (μ : ℂ), D X (g w) = g (A w) + μ • g w ∧
        ∀ t : ℝ, g * NormedSpace.exp (t • A) ∈ C) :
    ∃ g ∈ C, ∀ X : L, D X (g w) ∈ Submodule.span ℂ {g w} := by
  let ρ (g : E →L[ℂ] E) : ℂ := (‖g w‖ : ℂ)⁻¹
  let r (g : E →L[ℂ] E) : E := ρ g • g w
  let S := r '' C
  have hρ (g : E →L[ℂ] E) (hg : g ∈ C) : ρ g ≠ 0 := by
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw g hg)))
  have hr : ContinuousOn r C := by
    have h : Continuous (fun g : E →L[ℂ] E ↦ g w) :=
      (ContinuousLinearMap.apply ℂ E w).continuous
    apply ContinuousOn.smul _ h.continuousOn
    exact (Complex.continuous_ofReal.comp h.norm).continuousOn.inv₀
      (fun g hg ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw g hg)))
  have hS : IsCompact S := hC.image_of_continuousOn hr
  have hS' : S.Nonempty := hne.image r
  have hnorm : ∀ x ∈ S, ‖x‖ = 1 := by
    rintro _ ⟨g, hg, rfl⟩
    rw [show r g = ρ g • g w from rfl, norm_smul]
    change ‖(‖g w‖ : ℂ)⁻¹‖ * ‖g w‖ = 1
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw g hg))]
  have hzero : (0 : E) ∉ S := by
    intro h
    simpa using hnorm 0 h
  let D' (X : L) : E →L[ℂ] E := LinearMap.toContinuousLinearMap (D X)
  have hflow (X : L) (x : E) (hx : x ∈ S) :
      ∃ y ∈ S, ∃ a : ℂ, a ≠ 0 ∧ NormedSpace.exp (D' X) x = a • y := by
    apply RealCoveringGroups.exp_apply_eq_nonzero_smul_of_tangent_curves hS hS'
      (r := 1) zero_lt_one hnorm (D' X) _ x hx
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨A, μ, hsplit, hcurve⟩ := htan g hg X
    let p (t : ℝ) := g * NormedSpace.exp (t • A)
    let q (t : ℝ) : ℂ := NormedSpace.exp (t • μ)
    let c (t : ℝ) : E := ρ g • (q t • p t w)
    refine ⟨c, ?_, ?_, ?_⟩
    · simp [c, p, q, r, NormedSpace.exp_zero]
    · intro t
      have hp : p t ∈ C := hcurve t
      refine Set.mem_smul.mpr ⟨ρ g * q t * (ρ (p t))⁻¹, Set.mem_univ _, r (p t),
        ⟨p t, hp, rfl⟩, ?_⟩
      change _ = ρ g • (q t • p t w)
      rw [show r (p t) = ρ (p t) • p t w from rfl, smul_smul, mul_assoc,
        inv_mul_cancel₀ (hρ (p t) hp), mul_one, smul_smul]
    · have hA : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A)) A 0 := by
        simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
          hasDerivAt_exp_smul_const A (0 : ℝ)
      have hp : HasDerivAt (fun t ↦ p t w) (g (A w)) 0 := by
        let ev := ((ContinuousLinearMap.apply ℂ E w).comp
          (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) g)).restrictScalars ℝ
        exact ev.hasFDerivAt.comp_hasDerivAt 0 hA
      have hq : HasDerivAt q μ 0 := by
        simpa only [q, zero_smul, NormedSpace.exp_zero, one_mul] using
          hasDerivAt_exp_smul_const μ (0 : ℝ)
      have hd : HasDerivAt c (ρ g • (g (A w) + μ • g w)) 0 := by
        have hd := (hq.smul hp).const_smul (ρ g)
        change HasDerivAt c _ 0 at hd
        simpa [p, q, NormedSpace.exp_zero, add_comm] using hd
      change HasDerivAt c (D' X (ρ g • g w)) 0
      rw [map_smul]
      change HasDerivAt c (ρ g • D X (g w)) 0
      rw [hsplit]
      exact hd
  let : LieRingModule L E := LieRingModule.compLieHom E D
  let : LieModule ℂ L E := LieModule.compLieHom E D
  obtain ⟨v, ⟨g, hg, rfl⟩, hv⟩ := exists_invariant_line_of_solvable_compact_projectiveRange
    (L := L) hS hS' hzero (fun X z x hx ↦ by
      change ∃ y ∈ S, ∃ a : ℂ, a ≠ 0 ∧ NormedSpace.exp (z • D' X) x = a • y
      simpa only [D', map_smul] using hflow (z • X) x hx)
  refine ⟨g, hg, fun X ↦ ?_⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hv X)
  change a • (ρ g • g w) = D X (ρ g • g w) at ha
  rw [map_smul, smul_comm a (ρ g)] at ha
  exact Submodule.mem_span_singleton.mpr ⟨a, (smul_right_injective E (hρ g hg)) ha⟩


end Langlands

end
end


section

noncomputable section

open Set Module
open scoped ContDiff Matrix.Norms.Elementwise

namespace Langlands

variable {I V : Type*} [Fintype I] [LinearOrder I]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- Matrix of the induced map on the exterior power in the exterior basis. -/
def exteriorPowerMatrix (b : Basis I ℂ V) (d : ℕ) :
    (V →L[ℂ] V) →* Matrix (powersetCard I d) (powersetCard I d) ℂ where
  toFun A := LinearMap.toMatrixAlgEquiv (b.exteriorPower d)
    (exteriorPower.map d A.toLinearMap)
  map_one' := by
    change LinearMap.toMatrixAlgEquiv _ (exteriorPower.map d LinearMap.id) = 1
    rw [exteriorPower.map_id, LinearMap.toMatrixAlgEquiv_id]
  map_mul' A B := by
    change LinearMap.toMatrixAlgEquiv _
        (exteriorPower.map d (A.toLinearMap.comp B.toLinearMap)) = _
    rw [exteriorPower.map_comp, LinearMap.toMatrixAlgEquiv_comp]

theorem contDiff_exteriorPowerMatrix (b : Basis I ℂ V) (d : ℕ) :
    ContDiff ℂ ∞ (exteriorPowerMatrix b d) := by
  apply contDiff_pi.mpr
  intro s
  apply contDiff_pi.mpr
  intro t
  let e (a : powersetCard I d) := powersetCard.ofFinEmbEquiv.symm a
  have hformula (A : V →L[ℂ] V) :
      exteriorPowerMatrix b d A s t =
        (Matrix.of fun i j : Fin d ↦ b.coord (e s j) (A (b (e t i)))).det := by
    change LinearMap.toMatrixAlgEquiv (b.exteriorPower d)
      (exteriorPower.map d A.toLinearMap) s t = _
    rw [LinearMap.toMatrixAlgEquiv_apply]
    rw [exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
      exteriorPower.ιMultiDual_apply_ιMulti]
    rfl
  simp_rw [hformula, Matrix.det_apply', Matrix.of_apply]
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  let coordinate := (b.coord (e s i)).toContinuousLinearMap
  let evaluation := ContinuousLinearMap.apply ℂ V (b (e t (σ i)))
  exact (coordinate.comp evaluation).contDiff

private def matrixContinuousEnd (J : Type*) [Fintype J] [DecidableEq J] :
    Matrix J J ℂ ≃ₐ[ℂ] ((J → ℂ) →L[ℂ] (J → ℂ)) :=
  Matrix.toLinAlgEquiv'.trans (Module.End.toContinuousLinearMap (J → ℂ))

/-- The action on an exterior power in the coordinates of the exterior basis. -/
def exteriorPowerOperator (b : Basis I ℂ V) (d : ℕ) :
    (V →L[ℂ] V) →* ((powersetCard I d → ℂ) →L[ℂ] (powersetCard I d → ℂ)) :=
  (matrixContinuousEnd (powersetCard I d)).toMonoidHom.comp (exteriorPowerMatrix b d)

theorem contDiff_exteriorPowerOperator (b : Basis I ℂ V) (d : ℕ) :
    ContDiff ℂ ∞ (exteriorPowerOperator b d) :=
  ((matrixContinuousEnd (powersetCard I d)).toLinearEquiv.toContinuousLinearEquiv
    |>.toContinuousLinearMap.contDiff).comp (contDiff_exteriorPowerMatrix b d)

theorem exteriorPowerOperator_apply (b : Basis I ℂ V) (d : ℕ) (A : V →L[ℂ] V)
    (w : ⋀[ℂ]^d V) :
    exteriorPowerOperator b d A ((b.exteriorPower d).equivFun w) =
      (b.exteriorPower d).equivFun (exteriorPower.map d A.toLinearMap w) := by
  let B := b.exteriorPower d
  let f := exteriorPower.map d A.toLinearMap
  let M := LinearMap.toMatrixAlgEquiv B f
  change Matrix.toLinAlgEquiv' M (B.equivFun w) = B.equivFun (f w)
  rw [Matrix.toLinAlgEquiv'_apply]
  have h := Matrix.toLinAlgEquiv_apply B M w
  rw [← LinearMap.toMatrixAlgEquiv_symm, AlgEquiv.symm_apply_apply] at h
  change f w = ∑ j, (M.mulVec (B.equivFun w)) j • B j at h
  rw [← B.equivFun_symm_apply] at h
  rw [h, B.equivFun.apply_symm_apply]


end Langlands

end
end


section

noncomputable section

open Function Set Submodule

namespace Langlands

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The exterior product of a linearly independent family is nonzero. -/
theorem exteriorProduct_ne_zero {n : ℕ} {v : Fin n → V}
    (hv : LinearIndependent K v) : exteriorPower.ιMulti K n v ≠ 0 := by
  let b := Pi.basisFun K (Fin n)
  let p := b.constr K v
  have hp : Function.Injective p := b.injective_constr_of_linearIndependent hv
  obtain ⟨q, hq⟩ := p.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hp)
  have hqv (i : Fin n) : q (v i) = b i := by
    have h := DFunLike.congr_fun hq (b i)
    change q (p (b i)) = b i at h
    rw [show p (b i) = v i from b.constr_basis K _ i] at h
    exact h
  let f (i : Fin n) : Module.Dual K V := (b.coord i).comp q
  have hdet : Matrix.of (fun i j ↦ f j (v i)) = (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    change b.coord j (q (v i)) = (1 : Matrix (Fin n) (Fin n) K) i j
    rw [hqv]
    by_cases hij : i = j
    · subst j
      simp
    · simp [Module.Basis.coord_apply, hij, Ne.symm hij]
  have hpair : exteriorPower.alternatingMapToDual K V n f
      (exteriorPower.ιMulti K n v) = 1 := by
    rw [exteriorPower.alternatingMapToDual_apply_ιMulti, hdet, Matrix.det_one]
  intro hz
  rw [hz, map_zero] at hpair
  exact zero_ne_one hpair

/-- The vectors annihilating a nonzero decomposable exterior product by
left exterior multiplication are the span of its factors. -/
theorem mem_span_iff_exteriorProduct_eq_zero {n : ℕ} {v : Fin n → V}
    (hv : LinearIndependent K v) (x : V) :
    x ∈ Submodule.span K (Set.range v) ↔
      ExteriorAlgebra.ι K x * ExteriorAlgebra.ιMulti K n v = 0 := by
  have hcons (y : V) :
      ExteriorAlgebra.ιMulti K (n + 1) (Fin.cons y v) =
        ExteriorAlgebra.ι K y * ExteriorAlgebra.ιMulti K n v := by
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    rfl
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [← hcons]
      apply AlternatingMap.map_eq_zero_of_eq (i := 0) (j := i.succ)
      · simp
      · exact Fin.succ_ne_zero i |>.symm
    | zero => rw [map_zero, zero_mul]
    | add y z _ _ hy hz => rw [map_add, add_mul, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, smul_mul_assoc, hy, smul_zero]
  · intro hx
    by_contra hnot
    have hn := exteriorProduct_ne_zero (hv.finCons hnot)
    apply hn
    apply Subtype.ext
    rw [exteriorPower.ιMulti_apply_coe, hcons, hx]
    rfl

/-- An invertible linear map preserves the span of an independent family
if and only if it preserves the line generated by their exterior product. -/
theorem exteriorProduct_line_stabilizer {n : ℕ} {v : Fin n → V}
    (hv : LinearIndependent K v) (g : V ≃ₗ[K] V) :
    let w := exteriorPower.ιMulti K n v
    exteriorPower.map n g.toLinearMap w ∈ Submodule.span K {w} ↔
      ∀ x ∈ Submodule.span K (Set.range v), g x ∈ Submodule.span K (Set.range v) := by
  let w := exteriorPower.ιMulti K n v
  have hw : w ≠ 0 := exteriorProduct_ne_zero hv
  change exteriorPower.map n g.toLinearMap w ∈ Submodule.span K {w} ↔ _
  constructor
  · intro hg x hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hg
    have ha' : a ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at ha
      exact exteriorProduct_ne_zero (hv.map' g.toLinearMap (LinearMap.ker_eq_bot.mpr g.injective))
        (by simpa only [w, exteriorPower.map_apply_ιMulti] using ha.symm)
    have h := congrArg (ExteriorAlgebra.map g.toLinearMap)
      ((mem_span_iff_exteriorProduct_eq_zero hv x).mp hx)
    rw [map_mul, map_zero, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ιMulti] at h
    have hW : a • ExteriorAlgebra.ιMulti K n v =
        ExteriorAlgebra.ιMulti K n (g.toLinearMap ∘ v) := by
      simpa only [w, exteriorPower.map_apply_ιMulti, Submodule.coe_smul,
        exteriorPower.ιMulti_apply_coe] using congrArg Subtype.val ha
    rw [← hW, mul_smul_comm, smul_eq_zero] at h
    exact (mem_span_iff_exteriorProduct_eq_zero hv (g x)).mpr (h.resolve_left ha')
  · intro hg
    let S := Submodule.span K (Set.range v)
    let b := Module.Basis.span hv
    let b' (i : Fin n) : S := ⟨g (v i), hg _ (Submodule.subset_span (Set.mem_range_self i))⟩
    let u := exteriorPower.ιMulti K n (fun i ↦ b i)
    have hu : u ≠ 0 := exteriorProduct_ne_zero b.linearIndependent
    let : Module.Finite K S := Module.Finite.of_basis b
    let : Module.Finite K (⋀[K]^n S) := Module.Finite.of_basis (b.exteriorPower n)
    have hdim : Module.finrank K (⋀[K]^n S) = 1 := by
      rw [exteriorPower.finrank_eq, Module.finrank_eq_card_basis b, Fintype.card_fin,
        Nat.choose_self]
    have hspan : Submodule.span K {u} = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton hu, hdim]
    have hm : exteriorPower.ιMulti K n b' ∈ Submodule.span K {u} := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
    apply Submodule.mem_span_singleton.mpr
    refine ⟨a, ?_⟩
    have h := congrArg (exteriorPower.map n S.subtype) ha
    have h1 : S.subtype ∘ (fun i ↦ b i) = v := funext (Module.Basis.coe_span_apply hv)
    have h2 : S.subtype ∘ b' = g.toLinearMap ∘ v := rfl
    change exteriorPower.map n S.subtype (a • exteriorPower.ιMulti K n (fun i ↦ b i)) =
      exteriorPower.map n S.subtype (exteriorPower.ιMulti K n b') at h
    rw [map_smul, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti, h1, h2] at h
    simpa only [w, exteriorPower.map_apply_ιMulti] using h


end Langlands

end
end


section

noncomputable section

namespace Langlands.RealCoveringGroups

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- The differential of a complex differentiable monoid homomorphism at the
identity intertwines the Banach algebra exponentials. -/
theorem monoidHom_map_exp_of_hasFDerivAt (f : A →* B)
    {D : A →L[ℂ] B} (hf : HasFDerivAt (𝕜 := ℂ) f D 1) (a : A) :
    f (NormedSpace.exp a) = NormedSpace.exp (D a) := by
  let c (t : ℝ) : A := NormedSpace.exp (t • a)
  have h0 : c 0 = 1 := by simp [c, NormedSpace.exp_zero]
  have hmul (s t : ℝ) : c (s + t) = c s * c t := by
    unfold c
    rw [add_smul]
    exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
      (((Commute.refl a).smul_left s).smul_right t)
      ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
  have hd : HasDerivAt c a 0 := by
    simpa only [c, zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const a (0 : ℝ)
  have hfc : HasDerivAt (fun t ↦ f (c t)) (D a) 0 := by
    have hD := hf.restrictScalars ℝ
    rw [← h0] at hD
    exact hD.comp_hasDerivAt 0 hd
  have h := oneParameter_algebra_eq_exp (fun t ↦ f (c t)) (D a)
    (by rw [h0, map_one]) (fun s t ↦ by rw [hmul, map_mul]) hfc 1
  simpa only [c, one_smul] using h

/-- The differential intertwines conjugation by inverse elements. -/
theorem monoidHom_derivative_conjugation (f : A →* B)
    {D : A →L[ℂ] B} (hf : HasFDerivAt (𝕜 := ℂ) f D 1)
    (g h a : A) (hgh : g * h = 1) :
    D (g * a * h) = f g * D a * f h := by
  let c (t : ℂ) : A := 1 + t • a
  have hc : HasDerivAt c a 0 := by
    simpa only [c, one_smul] using
      (hasDerivAt_id' (0 : ℂ)).smul_const a |>.const_add (1 : A)
  have hc0 : c 0 = 1 := by simp [c]
  have h₁ : HasDerivAt (fun t ↦ f (g * c t * h)) (D (g * a * h)) 0 := by
    have h0 : g * c 0 * h = 1 := by rw [hc0, mul_one, hgh]
    rw [← h0] at hf
    exact hf.comp_hasDerivAt 0 ((hc.const_mul g).mul_const h)
  have h₂ : HasDerivAt (fun t ↦ f g * f (c t) * f h) (f g * D a * f h) 0 := by
    rw [← hc0] at hf
    exact ((hf.comp_hasDerivAt 0 hc).const_mul (f g)).mul_const (f h)
  rw [show (fun t ↦ f (g * c t * h)) = (fun t ↦ f g * f (c t) * f h) by
    funext t
    rw [map_mul, map_mul]] at h₁
  exact h₁.unique h₂

attribute [local instance] LieRing.ofAssociativeRing

/-- The differential at the identity preserves the commutator bracket. -/
theorem monoidHom_derivative_map_lie (f : A →* B)
    {D : A →L[ℂ] B} (hf : HasFDerivAt (𝕜 := ℂ) f D 1) (a b : A) :
    D ⁅a, b⁆ = ⁅D a, D b⁆ := by
  let c (t : ℂ) (x : A) := NormedSpace.exp (t • x)
  let e (t : ℂ) (x : B) := NormedSpace.exp (t • x)
  have hc (x : A) : HasDerivAt (fun t ↦ c t x) x 0 := by
    simpa only [c, zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const x (0 : ℂ)
  have he (x : B) : HasDerivAt (fun t ↦ e t x) x 0 := by
    simpa only [e, zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const x (0 : ℂ)
  have h₁ : HasDerivAt (fun t ↦ D (c t a * b * c t (-a))) (D ⁅a, b⁆) 0 := by
    apply D.hasFDerivAt.comp_hasDerivAt 0
    exact (((hc a).mul_const b).mul (hc (-a))).congr_deriv (by
      simp [c, NormedSpace.exp_zero, LieRing.of_associative_ring_bracket, sub_eq_add_neg, add_comm])
  have h₂ : HasDerivAt (fun t ↦ e t (D a) * D b * e t (-(D a))) ⁅D a, D b⁆ 0 := by
    exact (((he (D a)).mul_const (D b)).mul (he (-(D a)))).congr_deriv (by
      simp [e, NormedSpace.exp_zero, LieRing.of_associative_ring_bracket, sub_eq_add_neg, add_comm])
  have heq (t : ℂ) : D (c t a * b * c t (-a)) = e t (D a) * D b * e t (-(D a)) := by
    have hi : c t a * c t (-a) = 1 := by
      unfold c
      rw [smul_neg, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
        (Commute.refl (t • a)).neg_right
        ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)
        ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _),
        add_neg_cancel, NormedSpace.exp_zero]
    rw [monoidHom_derivative_conjugation f hf _ _ b hi]
    simp only [c, e, monoidHom_map_exp_of_hasFDerivAt f hf, map_smul, map_neg]
  exact h₁.unique (h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall heq))


end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open Set Module
open scoped ContDiff

namespace Langlands

variable {I V : Type*} [Fintype I] [LinearOrder I]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

private local instance : CompleteSpace V := FiniteDimensional.complete ℂ V

/-- The differential at the identity of the exterior-power action. -/
def exteriorPowerDerivative (b : Basis I ℂ V) (d : ℕ) :
    (V →L[ℂ] V) →L[ℂ] ((powersetCard I d → ℂ) →L[ℂ] (powersetCard I d → ℂ)) :=
  fderiv ℂ (exteriorPowerOperator b d) 1

theorem hasFDerivAt_exteriorPowerOperator (b : Basis I ℂ V) (d : ℕ) :
    HasFDerivAt (exteriorPowerOperator b d) (exteriorPowerDerivative b d) 1 :=
  ((contDiff_exteriorPowerOperator b d).differentiable (by simp) 1).hasFDerivAt

theorem exteriorPowerOperator_exp (b : Basis I ℂ V) (d : ℕ) (A : V →L[ℂ] V) :
    exteriorPowerOperator b d (NormedSpace.exp A) =
      NormedSpace.exp (exteriorPowerDerivative b d A) :=
  RealCoveringGroups.monoidHom_map_exp_of_hasFDerivAt _ (hasFDerivAt_exteriorPowerOperator b d) A

attribute [local instance] LieRing.ofAssociativeRing

theorem exteriorPowerDerivative_map_lie (b : Basis I ℂ V) (d : ℕ) (A B : V →L[ℂ] V) :
    exteriorPowerDerivative b d ⁅A, B⁆ =
      ⁅exteriorPowerDerivative b d A, exteriorPowerDerivative b d B⁆ :=
  RealCoveringGroups.monoidHom_derivative_map_lie _ (hasFDerivAt_exteriorPowerOperator b d) A B

theorem exteriorPowerDerivative_conjugation (b : Basis I ℂ V) (d : ℕ)
    (g h A : V →L[ℂ] V) (hgh : g * h = 1) :
    exteriorPowerDerivative b d (g * A * h) =
      exteriorPowerOperator b d g * exteriorPowerDerivative b d A * exteriorPowerOperator b d h :=
  RealCoveringGroups.monoidHom_derivative_conjugation _
    (hasFDerivAt_exteriorPowerOperator b d) g h A hgh

private theorem preserves_iff_exp_preserves {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (A : E →L[ℂ] E) (S : Submodule ℂ E) :
    (∀ x ∈ S, A x ∈ S) ↔ (∀ z : ℂ, ∀ x ∈ S, NormedSpace.exp (z • A) x ∈ S) := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  constructor
  · intro h z x hx
    have hp (n : ℕ) : ((z • A) ^ n) x ∈ S := by
      induction n with
      | zero => simpa only [pow_zero, one_apply_eq_self] using hx
      | succ n ih =>
        rw [pow_succ']
        exact S.smul_mem z (h _ ih)
    let ev := ContinuousLinearMap.apply ℂ E x
    rw [NormedSpace.exp_eq_tsum ℂ]
    change ev (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • (z • A) ^ n) ∈ S
    rw [ev.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • A))]
    exact tsum_mem S.closed_of_finiteDimensional fun n ↦ S.smul_mem _ (hp n)
  · intro h x hx
    have hd : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • A) x) (A x) 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, one_mul, map_zero,
        add_zero] using
        (hasDerivAt_exp_smul_const A (0 : ℂ)).clm_apply (hasDerivAt_const (0 : ℂ) x)
    exact S.closed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope
      (Filter.Eventually.of_forall fun z ↦
        S.smul_mem ((z - 0)⁻¹) (S.sub_mem (h z x hx) (h 0 x hx)))

/-- An endomorphism preserves a subspace if and only if its induced
infinitesimal action preserves the top exterior line of that subspace. -/
theorem exteriorPowerDerivative_line_stabilizer (b : Basis I ℂ V)
    {d : ℕ} {v : Fin d → V} (hv : LinearIndependent ℂ v) (A : V →L[ℂ] V) :
    let w := (b.exteriorPower d).equivFun (exteriorPower.ιMulti ℂ d v)
    exteriorPowerDerivative b d A w ∈ Submodule.span ℂ {w} ↔
      ∀ x ∈ Submodule.span ℂ (Set.range v), A x ∈ Submodule.span ℂ (Set.range v) := by
  let vtop := exteriorPower.ιMulti ℂ d v
  let B := b.exteriorPower d
  let w := B.equivFun vtop
  let D := exteriorPowerDerivative b d A
  let S := Submodule.span ℂ {w}
  let T := Submodule.span ℂ (Set.range v)
  change D w ∈ S ↔ ∀ x ∈ T, A x ∈ T
  have hspan (E : (powersetCard I d → ℂ) →L[ℂ] (powersetCard I d → ℂ)) :
      E w ∈ S ↔ ∀ x ∈ S, E x ∈ S := by
    refine ⟨fun he x hx ↦ ?_, fun he ↦ he _ (Submodule.mem_span_singleton_self _)⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul]
    exact S.smul_mem c he
  rw [hspan, preserves_iff_exp_preserves, preserves_iff_exp_preserves]
  constructor <;> intro h z
  all_goals
    have hu : IsUnit (NormedSpace.exp (z • A)) :=
      NormedSpace.isUnit_exp_of_mem_ball
        ((NormedSpace.expSeries_radius_eq_top ℂ (V →L[ℂ] V)).symm ▸ edist_lt_top _ _)
    obtain ⟨u, hu⟩ := hu
    let e := (ContinuousLinearEquiv.ofUnit u).toLinearEquiv
    have he : e.toLinearMap = (NormedSpace.exp (z • A)).toLinearMap := by
      rw [← hu]
      rfl
    have hD : NormedSpace.exp (z • D) w =
        B.equivFun (exteriorPower.map d e.toLinearMap vtop) := by
      rw [he]
      change NormedSpace.exp (z • exteriorPowerDerivative b d A) w = _
      rw [← map_smul, ← exteriorPowerOperator_exp]
      exact exteriorPowerOperator_apply b d _ vtop
    have hstab : NormedSpace.exp (z • D) w ∈ S ↔ ∀ x ∈ T, NormedSpace.exp (z • A) x ∈ T := by
      rw [hD]
      change B.equivFun (exteriorPower.map d e.toLinearMap vtop) ∈
        Submodule.span ℂ {B.equivFun vtop} ↔ _
      simp only [Submodule.mem_span_singleton, ← map_smul, B.equivFun.injective.eq_iff]
      have he' (x : V) : e x = NormedSpace.exp (z • A) x := DFunLike.congr_fun he x
      simpa only [Submodule.mem_span_singleton, he'] using exteriorProduct_line_stabilizer hv e
  · exact hstab.mp (h z w (Submodule.mem_span_singleton_self _))
  · exact (hspan _).mp (hstab.mpr (h z))


end Langlands

end
end


section

noncomputable section

open Set Module
open scoped ContDiff

namespace Langlands

attribute [local instance] LieRing.ofAssociativeRing

variable {I V : Type*} [Fintype I] [LinearOrder I]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

private local instance : CompleteSpace V := FiniteDimensional.complete ℂ V

/-- Suppose every generator of a solvable Lie algebra, conjugated by an
element of a compact group, is the sum of a tangent generator of that
group and an endomorphism preserving a prescribed subspace. A compact
translate of the subspace is then invariant under the solvable action. -/
theorem exists_invariant_subspace_of_compact_exteriorOrbit
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSolvable L]
    (f : L →ₗ⁅ℂ⁆ (V →L[ℂ] V)) (U : Subgroup (V →L[ℂ] V)ˣ)
    (hU : IsCompact (U : Set (V →L[ℂ] V)ˣ))
    (b : Basis I ℂ V) {d : ℕ} {v : Fin d → V} (hv : LinearIndependent ℂ v)
    (hdecomp : ∀ u ∈ U, ∀ X : L, ∃ (Y Z : V →L[ℂ] V),
      (↑u⁻¹ : V →L[ℂ] V) * f X * ↑u = Y + Z ∧
      (∀ t : ℝ, ∃ q ∈ U, (↑q : V →L[ℂ] V) = NormedSpace.exp (t • Y)) ∧
      ∀ x ∈ Submodule.span ℂ (Set.range v), Z x ∈ Submodule.span ℂ (Set.range v)) :
    ∃ u ∈ U, ∀ X : L, ∀ x ∈ Submodule.span ℂ (Set.range v),
      ((↑u⁻¹ : V →L[ℂ] V) * f X * ↑u) x ∈ Submodule.span ℂ (Set.range v) := by
  let W := powersetCard I d → ℂ
  let R := exteriorPowerOperator b d
  let D := exteriorPowerDerivative b d
  let T := Submodule.span ℂ (Set.range v)
  let w : W := (b.exteriorPower d).equivFun (exteriorPower.ιMulti ℂ d v)
  have hw : w ≠ 0 := fun h ↦ exteriorProduct_ne_zero hv
    ((b.exteriorPower d).equivFun.injective (h.trans (map_zero _).symm))
  let r (u : (V →L[ℂ] V)ˣ) : W →L[ℂ] W := R ↑u
  let C := r '' (U : Set (V →L[ℂ] V)ˣ)
  have hC : IsCompact C := hU.image ((contDiff_exteriorPowerOperator b d).continuous.comp
    Units.continuous_val)
  have hnC : C.Nonempty := (show (U : Set (V →L[ℂ] V)ˣ).Nonempty from ⟨1, U.one_mem⟩).image r
  have hinv (u : (V →L[ℂ] V)ˣ) : r u⁻¹ * r u = 1 := by
    change R ↑u⁻¹ * R ↑u = 1
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hinv' (u : (V →L[ℂ] V)ˣ) : r u * r u⁻¹ = 1 := by
    change R ↑u * R ↑u⁻¹ = 1
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hn (g : W →L[ℂ] W) (hg : g ∈ C) : g w ≠ 0 := by
    obtain ⟨u, _, rfl⟩ := hg
    intro h
    apply hw
    have he := congrArg (fun y : W ↦ r u⁻¹ y) h
    change (r u⁻¹ * r u) w = _ at he
    rw [hinv, one_apply_eq_self, map_zero] at he
    exact he
  let j : L →ₗ⁅ℂ⁆ Module.End ℂ W :=
    { toLinearMap := (Module.End.toContinuousLinearMap W (𝕜 := ℂ)).symm.toLinearEquiv.toLinearMap.comp
        (D.toLinearMap.comp f.toLinearMap)
      map_lie' := by
        intro X Y
        change (D (f ⁅X, Y⁆)).toLinearMap =
          ⁅(D (f X)).toLinearMap, (D (f Y)).toLinearMap⁆
        rw [f.map_lie, exteriorPowerDerivative_map_lie]
        rfl }
  have hconj (u : (V →L[ℂ] V)ˣ) (X : L) :
      D ((↑u⁻¹ : V →L[ℂ] V) * f X * ↑u) = r u⁻¹ * D (f X) * r u := by
    exact exteriorPowerDerivative_conjugation b d _ _ _ (by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
  obtain ⟨g, ⟨u, hu, rfl⟩, hg⟩ := exists_invariant_line_of_compact_operatorOrbit j hC hnC w hn (by
    rintro _ ⟨u, hu, rfl⟩ X
    obtain ⟨Y, Z, hYZ, hY, hZ⟩ := hdecomp u hu X
    have hz : D Z w ∈ Submodule.span ℂ {w} :=
      (exteriorPowerDerivative_line_stabilizer b hv Z).mpr hZ
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨D Y, μ, ?_, ?_⟩
    · have he : D (f X) * r u = r u * (D Y + D Z) := by
        rw [← map_add, ← hYZ, hconj, ← mul_assoc, ← mul_assoc, hinv', one_mul]
      have hh := DFunLike.congr_fun he w
      change D (f X) (r u w) = r u (D Y w + D Z w) at hh
      change D (f X) (r u w) = _
      rw [hh, map_add, ← hμ, map_smul]
    · intro t
      obtain ⟨q, hq, hqval⟩ := hY t
      refine ⟨u * q, U.mul_mem hu hq, ?_⟩
      change R (↑u * ↑q) = R ↑u * NormedSpace.exp (t • D Y)
      rw [map_mul, hqval, exteriorPowerOperator_exp]
      change R ↑u * NormedSpace.exp (D ((t : ℂ) • Y)) =
        R ↑u * NormedSpace.exp ((t : ℂ) • D Y)
      rw [map_smul])
  refine ⟨u, hu, fun X ↦ (exteriorPowerDerivative_line_stabilizer b hv _).mp ?_⟩
  change D ((↑u⁻¹ : V →L[ℂ] V) * f X * ↑u) w ∈ Submodule.span ℂ {w}
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp (hg X)
  change μ • r u w = D (f X) (r u w) at hμ
  rw [hconj]
  apply Submodule.mem_span_singleton.mpr
  refine ⟨μ, ?_⟩
  change μ • w = r u⁻¹ (D (f X) (r u w))
  rw [← hμ, map_smul]
  change μ • w = μ • (r u⁻¹ * r u) w
  rw [hinv, one_apply_eq_self]


end Langlands

end
end

