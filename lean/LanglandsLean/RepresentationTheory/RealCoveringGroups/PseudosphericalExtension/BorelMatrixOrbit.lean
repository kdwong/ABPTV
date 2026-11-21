import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexSplitCartan
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.CompactMatrixOrbit

/-!
# The compact comparison of complexified Borel Lie algebras

## Knowledge base

The geometric prerequisites of Proposition 5.2.
-/

section

namespace Langlands.RealCoveringGroups

open LieAlgebra LieModule
open scoped TensorProduct

/-- A real bilinear form positive after the involution and a change of sign
induces the corresponding positive pairing on the complexification. -/
theorem re_neg_bilinForm_complexified_cartan_conj_pos
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (τ : L ≃ₗ⁅ℝ⁆ L) (Q : LinearMap.BilinForm ℝ L)
    (hpos : ∀ x ≠ 0, 0 < -Q (τ x) x)
    (z : ℂ ⊗[ℝ] L) (hz : z ≠ 0) :
    0 < (-(Q.baseChange ℂ)
      (complexificationLieEquiv τ
        (TensorProduct.map Complex.conjAe.toLinearMap LinearMap.id z)) z).re := by
  let x := complexificationPart Complex.reLm z
  let y := complexificationPart Complex.imLm z
  have he : z = (1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y := complexification_eq_parts z
  have hp (X : L) : 0 ≤ -Q (τ X) X := by
    by_cases hX : X = 0
    · simp [hX]
    · exact (hpos X hX).le
  have hsum : 0 < -Q (τ x) x + -Q (τ y) y := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hy
        apply hz
        rw [he, hx, hy, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
      exact add_pos_of_nonneg_of_pos (hp x) (hpos y hy)
    · exact add_pos_of_pos_of_nonneg (hpos x hx) (hp y)
  have h1 : Complex.conjAe.toLinearMap 1 = 1 := Complex.conjAe.map_one
  have hI : Complex.conjAe.toLinearMap Complex.I = -Complex.I := Complex.conj_I
  rw [he]
  simp only [map_add, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
    h1, hI,
    complexificationLieEquiv_tmul, LinearMap.add_apply, LinearMap.BilinForm.baseChange_tmul,
    one_mul, mul_one, neg_mul, Complex.I_mul_I, neg_neg, Complex.neg_re, Complex.add_re,
    Complex.smul_re, Complex.one_re, Complex.I_re, smul_eq_mul, mul_zero, add_zero, zero_add,
    neg_zero]
  linarith

/-- The compact conjugation associated with a real Cartan involution
gives a positive definite Hermitian pairing from the complexified
Killing form. -/
theorem re_neg_killingForm_complexified_cartan_conj_pos
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSemisimple ℝ L] (τ : L ≃ₗ⁅ℝ⁆ L) (hτ : IsCartanInvolution τ)
    (z : ℂ ⊗[ℝ] L) (hz : z ≠ 0) :
    0 < (-killingForm ℂ (ℂ ⊗[ℝ] L)
      (complexificationLieEquiv τ
        (TensorProduct.map Complex.conjAe.toLinearMap LinearMap.id z)) z).re := by
  rw [show killingForm ℂ (ℂ ⊗[ℝ] L) = (killingForm ℝ L).baseChange ℂ from
    traceForm_baseChange ℝ L L ℂ]
  apply re_neg_bilinForm_complexified_cartan_conj_pos τ (killingForm ℝ L) _ z hz
  intro x hx
  rw [traceForm_comm ℝ L L (τ x) x]
  exact hτ.2 x hx

end Langlands.RealCoveringGroups

end


section

namespace Langlands.RealCoveringGroups

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The complexification of a real Lie subalgebra has complex dimension
equal to the real dimension of the original subalgebra. -/
theorem finrank_complexifiedLieSubalgebra (a : LieSubalgebra ℝ L) :
    Module.finrank ℂ (complexifiedLieSubalgebra a) = Module.finrank ℝ a := by
  let f := a.incl.toLinearMap.baseChange ℂ
  have hf : Function.Injective f := by
    intro x y h
    have hre := congrArg (complexificationPart Complex.reLm) h
    have him := congrArg (complexificationPart Complex.imLm) h
    change complexificationPart Complex.reLm (f x) = complexificationPart Complex.reLm (f y) at hre
    change complexificationPart Complex.imLm (f x) = complexificationPart Complex.imLm (f y) at him
    dsimp only [f] at hre him
    rw [complexificationPart_baseChange, complexificationPart_baseChange] at hre him
    have hr' : complexificationPart Complex.reLm x = complexificationPart Complex.reLm y :=
      Subtype.ext hre
    have hi' : complexificationPart Complex.imLm x = complexificationPart Complex.imLm y :=
      Subtype.ext him
    rw [complexification_eq_parts x, complexification_eq_parts y, hr', hi']
  change Module.finrank ℂ f.range = _
  rw [LinearMap.finrank_range_of_inj hf, Module.finrank_baseChange]

/-- If a complexified real Lie subalgebra and its transformed image span
the complexification, their original real subalgebras span the real Lie
algebra. -/
theorem sup_map_eq_top_of_complexified_sup_map_eq_top
    (b : LieSubalgebra ℝ L) (s : L ≃ₗ⁅ℝ⁆ L)
    (h : (complexifiedLieSubalgebra b).toSubmodule ⊔
      ((complexifiedLieSubalgebra b).toSubmodule.map (complexificationLieEquiv s).toLinearMap) =
        ⊤) :
    b.toSubmodule ⊔ b.toSubmodule.map s.toLinearMap = ⊤ := by
  apply eq_top_iff.mpr
  intro X _
  have hm : (1 : ℂ) ⊗ₜ[ℝ] X ∈ (complexifiedLieSubalgebra b).toSubmodule ⊔
      ((complexifiedLieSubalgebra b).toSubmodule.map (complexificationLieEquiv s).toLinearMap) := by
    rw [h]
    exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp hm
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
  have hre := congrArg (complexificationPart Complex.reLm) he
  change complexificationPart Complex.reLm (y + complexificationLieEquiv s w) =
    complexificationPart Complex.reLm ((1 : ℂ) ⊗ₜ[ℝ] X) at hre
  rw [map_add, complexificationPart_tmul, show Complex.reLm 1 = (1 : ℝ) from rfl, one_smul] at hre
  change complexificationPart Complex.reLm y +
    complexificationPart Complex.reLm (s.toLinearEquiv.toLinearMap.baseChange ℂ w) = X at hre
  rw [complexificationPart_baseChange] at hre
  refine Submodule.mem_sup.mpr
    ⟨_, ((mem_complexifiedLieSubalgebra_iff b y).mp hy).1, _, ?_, hre⟩
  exact Submodule.mem_map_of_mem ((mem_complexifiedLieSubalgebra_iff b w).mp hw).1

/-- Scalar extension commutes with the intersection of a real Lie
subalgebra and its inverse image under an automorphism. -/
theorem complexifiedLieSubalgebra_inf_comap
    (b : LieSubalgebra ℝ L) (s : L ≃ₗ⁅ℝ⁆ L) :
    complexifiedLieSubalgebra (b ⊓ b.comap s.toLieHom) =
      complexifiedLieSubalgebra b ⊓
        (complexifiedLieSubalgebra b).comap (complexificationLieEquiv s).toLieHom := by
  ext z
  simp only [LieSubalgebra.mem_inf, LieSubalgebra.mem_comap,
    mem_complexifiedLieSubalgebra_iff]
  have hpart (p : ℂ →ₗ[ℝ] ℝ) :
      complexificationPart p (complexificationLieEquiv s z) = s (complexificationPart p z) := by
    change complexificationPart p (s.toLinearEquiv.toLinearMap.baseChange ℂ z) = _
    exact complexificationPart_baseChange p s.toLinearEquiv.toLinearMap z
  change
    ((complexificationPart Complex.reLm z ∈ b ∧ s (complexificationPart Complex.reLm z) ∈ b) ∧
      (complexificationPart Complex.imLm z ∈ b ∧ s (complexificationPart Complex.imLm z) ∈ b)) ↔
    ((complexificationPart Complex.reLm z ∈ b ∧ complexificationPart Complex.imLm z ∈ b) ∧
      (complexificationPart Complex.reLm (complexificationLieEquiv s z) ∈ b ∧
        complexificationPart Complex.imLm (complexificationLieEquiv s z) ∈ b))
  rw [hpart, hpart]
  tauto

/-- A real vector centralizing a real Lie subalgebra belongs to that
subalgebra if an element of its complexification has centralizer
contained in the complexification. -/
theorem mem_of_centralizes_of_complexified_centralizer_le
    (a : LieSubalgebra ℝ L) (z : ℂ ⊗[ℝ] L) (hz : z ∈ complexifiedLieSubalgebra a)
    (hcent : ∀ w : ℂ ⊗[ℝ] L, ⁅z, w⁆ = 0 → w ∈ complexifiedLieSubalgebra a)
    (X : L) (hX : ∀ Y : a, ⁅(Y : L), X⁆ = 0) : X ∈ a := by
  obtain ⟨hr, hi⟩ := (mem_complexifiedLieSubalgebra_iff a z).mp hz
  have h : ⁅z, (1 : ℂ) ⊗ₜ[ℝ] X⁆ = 0 := by
    rw [complexification_eq_parts z, add_lie]
    simp only [LieAlgebra.ExtendScalars.bracket_tmul,
      show ⁅complexificationPart Complex.reLm z, X⁆ = 0 from hX ⟨_, hr⟩,
      show ⁅complexificationPart Complex.imLm z, X⁆ = 0 from hX ⟨_, hi⟩,
      TensorProduct.tmul_zero, add_zero]
  have hx := ((mem_complexifiedLieSubalgebra_iff a _).mp (hcent _ h)).1
  simpa only [complexificationPart_tmul, show Complex.reLm 1 = (1 : ℝ) from rfl,
    one_smul] using hx

end Langlands.RealCoveringGroups

end


section

/-!
# The intersection of a subspace and its involutive transform

The dimension of the fixed space determines whether a subspace whose
involutive transform supplements it can contain a fixed vector.
-/

namespace Langlands.RealCoveringGroups

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- If a subspace and its involutive transform span the ambient space,
and the fixed space has dimension at most the codimension of the subspace,
the intersection is contained in the anti-fixed space. -/
theorem involution_apply_eq_neg_of_mem_inf_map
    (τ : V ≃ₗ[K] V) (hτ : Function.Involutive τ) (b : Submodule K V)
    (hsup : b ⊔ b.map τ.toLinearMap = ⊤)
    (hdim : Module.finrank K (LinearMap.ker (τ.toLinearMap - LinearMap.id)) +
      Module.finrank K b ≤ Module.finrank K V)
    {x : V} (hx : x ∈ b ⊓ b.map τ.toLinearMap) : τ x = -x := by
  let k := LinearMap.ker (τ.toLinearMap - LinearMap.id)
  have hfix (y : V) : y ∈ k ↔ τ y = y := by
    simp [k, sub_eq_zero]
  have hadd (y : V) : y + τ y ∈ k :=
    (hfix _).mpr (by rw [map_add, hτ, add_comm])
  have hkb : k ⊔ b = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ b ⊔ b.map τ.toLinearMap := by rw [hsup]; exact Submodule.mem_top
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    apply Submodule.mem_sup.mpr
    refine ⟨w + τ w, hadd w, u - w, b.sub_mem hu hw, ?_⟩
    change (w + τ w) + (u - w) = u + τ w
    abel
  have hdim' := Submodule.finrank_sup_add_finrank_inf_eq k b
  rw [hkb, finrank_top] at hdim'
  have hbot : k ⊓ b = ⊥ :=
    Submodule.finrank_eq_zero.mp (by change Module.finrank K k + _ ≤ _ at hdim; omega)
  have hxb : τ x ∈ b := by
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hx.2
    change τ y = x at he
    rw [← he, hτ y]
    exact hy
  have hmem : x + τ x ∈ k ⊓ b := ⟨hadd x, b.add_mem hx.1 hxb⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact eq_neg_of_add_eq_zero_right hmem

end Langlands.RealCoveringGroups

end


section

noncomputable section

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

/-- Transport by a Lie algebra equivalence commutes with Killing
orthogonality. -/
theorem killing_orthogonal_map_eq
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (e : L ≃ₗ⁅K⁆ L) (W : Submodule K L) :
    (killingForm K L).orthogonal (W.map e.toLinearMap) =
      ((killingForm K L).orthogonal W).map e.toLinearMap := by
  ext x
  constructor
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    intro y hy
    have h := hx (e y) (Submodule.mem_map_of_mem hy)
    rw [← e.apply_symm_apply x, killingForm_of_equiv_apply] at h
    exact h
  · rintro ⟨x, hx, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    change killingForm K L (e y) (e x) = 0
    rw [killingForm_of_equiv_apply]
    exact hx y hy

set_option backward.isDefEq.respectTransparency false in
/-- If the complexified real subalgebra contains its orthogonal for a
symmetric form positive after the Cartan twist, its transform supplements
it, and their intersection complements its orthogonal within it. -/
theorem complexified_borel_sup_and_inf_sup_orthogonal_of_bilinForm
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (τ : L ≃ₗ⁅ℝ⁆ L) (hτ : Function.Involutive τ) (b : LieSubalgebra ℝ L)
    (Q₀ : LinearMap.BilinForm ℝ L) (hs : (Q₀.baseChange ℂ).IsSymm)
    (hpos : ∀ x ≠ 0, 0 < -Q₀ (τ x) x)
    (hb : (Q₀.baseChange ℂ).orthogonal
      (complexifiedLieSubalgebra b).toSubmodule ≤ (complexifiedLieSubalgebra b).toSubmodule) :
    let W := (complexifiedLieSubalgebra b).toSubmodule
    let W' := W.map (complexificationLieEquiv τ).toLinearMap
    W ⊔ W' = ⊤ ∧ (W ⊓ W') ⊔ (Q₀.baseChange ℂ).orthogonal W = W ∧
      Disjoint (W ⊓ W') ((Q₀.baseChange ℂ).orthogonal W) := by
  dsimp only
  let V := ℂ ⊗[ℝ] L
  let Q := Q₀.baseChange ℂ
  let W := (complexifiedLieSubalgebra b).toSubmodule
  let e := complexificationLieEquiv τ
  let W' := W.map e.toLinearMap
  let σ : V →ₗ[ℝ] V := TensorProduct.map Complex.conjAe.toLinearMap LinearMap.id
  have hσtmul (c : ℂ) (x : L) :
      σ (c ⊗ₜ[ℝ] x) = Complex.conjAe.toLinearMap c ⊗ₜ[ℝ] x :=
    TensorProduct.map_tmul _ _ _ _
  let κ (z : V) := e (σ z)
  have hσ (z : V) (hz : z ∈ W) : σ z ∈ W := by
    have hp := (mem_complexifiedLieSubalgebra_iff b z).mp hz
    have heq : σ z = (1 : ℂ) ⊗ₜ[ℝ] complexificationPart Complex.reLm z +
        (-Complex.I) ⊗ₜ[ℝ] complexificationPart Complex.imLm z := by
      conv_lhs => rw [complexification_eq_parts z]
      simp only [map_add, hσtmul,
        show Complex.conjAe.toLinearMap 1 = 1 from Complex.conjAe.map_one,
        show Complex.conjAe.toLinearMap Complex.I = -Complex.I from Complex.conj_I]
    change σ z ∈ complexifiedLieSubalgebra b
    rw [heq]
    apply (complexifiedLieSubalgebra b).add_mem
    · exact ⟨(1 : ℂ) ⊗ₜ[ℝ] (⟨_, hp.1⟩ : b), rfl⟩
    · exact ⟨(-Complex.I) ⊗ₜ[ℝ] (⟨_, hp.2⟩ : b), rfl⟩
  have he (z : V) : e (e z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c x => simp only [e, complexificationLieEquiv_tmul, hτ x]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hκW (z : V) (hz : z ∈ W) : κ z ∈ W' := Submodule.mem_map_of_mem (hσ z hz)
  have hc (y : V) : σ (e y) = e (σ y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul c x =>
      change σ (complexificationLieEquiv τ (c ⊗ₜ[ℝ] x)) =
        complexificationLieEquiv τ (σ (c ⊗ₜ[ℝ] x))
      simp only [complexificationLieEquiv_tmul, hσtmul]
    | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  have hκW' (z : V) (hz : z ∈ W') : κ z ∈ W := by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
    change e (σ (e y)) ∈ W
    rw [hc y, he]
    exact hσ y hy
  have hnz (z : V) (hz : z ≠ 0) : Q (κ z) z ≠ 0 := by
    intro h
    have hp := re_neg_bilinForm_complexified_cartan_conj_pos τ Q₀ hpos z hz
    change 0 < (-Q (κ z) z).re at hp
    rw [h] at hp
    simp at hp
  have hQ : Q.Nondegenerate := by
    have h (z : V) (hz : ∀ w, Q w z = 0) : z = 0 :=
      by_contra fun hne ↦ hnz z hne (hz (κ z))
    exact ⟨fun z hz ↦ h z fun w ↦ (hs.eq w z).trans (hz w), h⟩
  have hsup : W ⊔ W' = ⊤ := by
    have hbot : Q.orthogonal (W ⊔ W') = ⊥ := by
      apply (Submodule.eq_bot_iff _).mpr
      intro z hz
      have hzW : z ∈ W := hb (Q.orthogonal_le (show W ≤ W ⊔ W' from le_sup_left) hz)
      have hmem : κ z ∈ W ⊔ W' := (show W' ≤ W ⊔ W' from le_sup_right) (hκW z hzW)
      by_contra hne
      exact hnz z hne (hz _ hmem)
    rw [← Q.orthogonal_orthogonal hQ hs.isRefl (W ⊔ W'), hbot, Q.orthogonal_bot]
  have hdisj : Disjoint (W ⊓ W') (Q.orthogonal W) := by
    rw [Submodule.disjoint_def]
    intro z hz ho
    by_contra hne
    exact hnz z hne (ho _ (hκW' z hz.2))
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W W'
  have hdimW' : Module.finrank ℂ W' = Module.finrank ℂ W :=
    LinearEquiv.finrank_map_eq e.toLinearEquiv W
  rw [hsup, finrank_top, hdimW'] at hdim
  have hdim' := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ W') (Q.orthogonal W)
  rw [hdisj.eq_bot, finrank_bot, add_zero, LinearMap.BilinForm.finrank_orthogonal hQ] at hdim'
  refine ⟨hsup, Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left hb) ?_, hdisj⟩
  change Module.finrank ℂ W ≤ Module.finrank ℂ ↥((W ⊓ W') ⊔ Q.orthogonal W)
  let n := Module.finrank ℂ V
  let r := Module.finrank ℂ W
  let i := Module.finrank ℂ ↥(W ⊓ W')
  let j := Module.finrank ℂ ↥((W ⊓ W') ⊔ Q.orthogonal W)
  have h₁ : n + i = r + r := hdim
  have h₂ : j = i + (n - r) := hdim'
  have h₃ : r ≤ n := Submodule.finrank_le W
  change r ≤ j
  omega

/-- A coisotropic complexified real Borel is supplemented by its
Cartan transform. Its intersection with that transform complements
the Killing orthogonal complement inside the complexified Borel. -/
theorem complexified_borel_sup_and_inf_sup_orthogonal
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [IsSemisimple ℝ L] [IsKilling ℝ L]
    (τ : L ≃ₗ⁅ℝ⁆ L) (hτ : IsCartanInvolution τ) (b : LieSubalgebra ℝ L)
    (hb : (killingForm ℂ (ℂ ⊗[ℝ] L)).orthogonal
      (complexifiedLieSubalgebra b).toSubmodule ≤ (complexifiedLieSubalgebra b).toSubmodule) :
    let V := ℂ ⊗[ℝ] L
    let W := (complexifiedLieSubalgebra b).toSubmodule
    let W' := W.map (complexificationLieEquiv τ).toLinearMap
    W ⊔ W' = ⊤ ∧ (W ⊓ W') ⊔ (killingForm ℂ V).orthogonal W = W ∧
      Disjoint (W ⊓ W') ((killingForm ℂ V).orthogonal W) := by
  have hQ : killingForm ℂ (ℂ ⊗[ℝ] L) = (killingForm ℝ L).baseChange ℂ :=
    traceForm_baseChange ℝ L L ℂ
  rw [hQ] at hb
  simp only [hQ]
  apply complexified_borel_sup_and_inf_sup_orthogonal_of_bilinForm τ hτ.1 b
    (killingForm ℝ L) _ _ hb
  · rw [← hQ]
    exact ⟨fun x y ↦ traceForm_comm _ _ _ x y⟩
  · intro x hx
    rw [traceForm_comm ℝ L L (τ x) x]
    exact hτ.2 x hx

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open LieAlgebra
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

/-- If a real Lie subalgebra and its transform span the real Lie algebra, its
complexification and the fixed algebra of the conjugate-linear Cartan
involution span the complex Lie algebra over the reals. -/
theorem exists_compactForm_add_complexifiedBorel_of_sup_map_eq_top
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (τ : L ≃ₗ⁅ℝ⁆ L) (hτ : Function.Involutive τ) (b : LieSubalgebra ℝ L)
    (hsup : b.toSubmodule ⊔ b.toSubmodule.map τ.toLinearMap = ⊤)
    (z : ℂ ⊗[ℝ] L) :
    ∃ x y : L, τ x = x ∧ τ y = -y ∧
      ∃ w ∈ complexifiedLieSubalgebra b,
        z = ((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y) + w := by
  let r := complexificationPart Complex.reLm z
  let s := complexificationPart Complex.imLm z
  have hr : r ∈ b.toSubmodule ⊔ b.toSubmodule.map τ.toLinearMap := by rw [hsup]; trivial
  have hs : s ∈ b.toSubmodule ⊔ b.toSubmodule.map τ.toLinearMap := by rw [hsup]; trivial
  obtain ⟨r₁, hr₁, r₂, hr₂, hre⟩ := Submodule.mem_sup.mp hr
  obtain ⟨s₁, hs₁, s₂, hs₂, hse⟩ := Submodule.mem_sup.mp hs
  obtain ⟨r₀, hr₀, rfl⟩ := Submodule.mem_map.mp hr₂
  obtain ⟨s₀, hs₀, rfl⟩ := Submodule.mem_map.mp hs₂
  change r₁ + τ r₀ = r at hre
  change s₁ + τ s₀ = s at hse
  let x := τ r₀ + r₀
  let y := τ s₀ - s₀
  let w := (1 : ℂ) ⊗ₜ[ℝ] (r₁ - r₀) + Complex.I ⊗ₜ[ℝ] (s₁ + s₀)
  have hx : τ x = x := by simp [x, hτ r₀, add_comm]
  have hy : τ y = -y := by simp [y, hτ s₀, neg_sub]
  have hw : w ∈ complexifiedLieSubalgebra b := by
    apply (complexifiedLieSubalgebra b).add_mem
    · exact ⟨(1 : ℂ) ⊗ₜ[ℝ] (⟨_, b.sub_mem hr₁ hr₀⟩ : b), rfl⟩
    · exact ⟨Complex.I ⊗ₜ[ℝ] (⟨_, b.add_mem hs₁ hs₀⟩ : b), rfl⟩
  refine ⟨x, y, hx, hy, w, hw, ?_⟩
  have h := complexification_eq_parts z
  change z = (1 : ℂ) ⊗ₜ[ℝ] r + Complex.I ⊗ₜ[ℝ] s at h
  have hxr : x + (r₁ - r₀) = r := by rw [← hre]; dsimp [x]; abel
  have hys : y + (s₁ + s₀) = s := by rw [← hse]; dsimp [y]; abel
  rw [h, ← hxr, ← hys]
  dsimp only [w]
  simp only [TensorProduct.tmul_add]
  abel

/-- A real Lie subalgebra whose complexification contains its Killing
orthogonal is a complement, up to intersection, to the compact real form.
The compact summand is written in real and imaginary components. -/
theorem exists_compactForm_add_complexifiedBorel
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [IsSemisimple ℝ L] [IsKilling ℝ L]
    (τ : L ≃ₗ⁅ℝ⁆ L) (hτ : IsCartanInvolution τ) (b : LieSubalgebra ℝ L)
    (hb : (killingForm ℂ (ℂ ⊗[ℝ] L)).orthogonal
      (complexifiedLieSubalgebra b).toSubmodule ≤ (complexifiedLieSubalgebra b).toSubmodule)
    (z : ℂ ⊗[ℝ] L) :
    ∃ x y : L, τ x = x ∧ τ y = -y ∧
      ∃ w ∈ complexifiedLieSubalgebra b,
        z = ((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y) + w := by
  obtain ⟨hspan, _, _⟩ := complexified_borel_sup_and_inf_sup_orthogonal τ hτ b hb
  exact exists_compactForm_add_complexifiedBorel_of_sup_map_eq_top τ hτ.1 b
    (sup_map_eq_top_of_complexified_sup_map_eq_top b τ hspan) z


end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {L I : Type*} [LieRing L] [LieAlgebra ℝ L] [Fintype I] [DecidableEq I]

private def matrixScalarExtension : Matrix I I ℝ →ₐ[ℝ] Matrix I I ℂ :=
  (Algebra.ofId ℝ ℂ).mapMatrix

private def matrixDifferentialLinear (D : L →ₗ⁅ℝ⁆ Matrix I I ℝ) :
    (ℂ ⊗[ℝ] L) →ₗ[ℂ] Matrix I I ℂ :=
  TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.lsmul ℂ (L →ₗ[ℝ] Matrix I I ℂ)).flip
      ((matrixScalarExtension (I := I)).toLinearMap.comp D.toLinearMap))

private theorem matrixDifferentialLinear_tmul (D : L →ₗ⁅ℝ⁆ Matrix I I ℝ) (c : ℂ) (X : L) :
    matrixDifferentialLinear D (c ⊗ₜ[ℝ] X) = c • matrixScalarExtension (D X) := by
  simp [matrixDifferentialLinear]

/-- Scalar extension of a real matrix Lie homomorphism into the
corresponding complex matrix Lie algebra. -/
def complexifiedLieMatrix (D : L →ₗ⁅ℝ⁆ Matrix I I ℝ) :
    (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Matrix I I ℂ where
  toLinearMap := matrixDifferentialLinear D
  map_lie' := by
    intro X Y
    change matrixDifferentialLinear D ⁅X, Y⁆ =
      ⁅matrixDifferentialLinear D X, matrixDifferentialLinear D Y⁆
    have hzero (U : ℂ ⊗[ℝ] L) : ⁅U, (0 : ℂ ⊗[ℝ] L)⁆ = 0 := lie_zero U
    have hadd (U V W : ℂ ⊗[ℝ] L) : ⁅U, V + W⁆ = ⁅U, V⁆ + ⁅U, W⁆ := lie_add U V W
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X₁ X₂ h₁ h₂ => rw [add_lie, map_add, h₁, h₂, map_add, add_lie]
    | tmul c X =>
      induction Y using TensorProduct.induction_on with
      | zero => simp only [hzero, map_zero, lie_zero]
      | add Y₁ Y₂ h₁ h₂ => rw [hadd, map_add, h₁, h₂, map_add, lie_add]
      | tmul d Y =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul, matrixDifferentialLinear_tmul,
          matrixDifferentialLinear_tmul, matrixDifferentialLinear_tmul,
          smul_lie, lie_smul, smul_smul, D.map_lie]
        simp only [LieRing.of_associative_ring_bracket, map_sub, map_mul]

@[simp]
theorem complexifiedLieMatrix_tmul (D : L →ₗ⁅ℝ⁆ Matrix I I ℝ) (c : ℂ) (X : L) :
    complexifiedLieMatrix D (c ⊗ₜ[ℝ] X) = c • (algebraMap ℝ ℂ).mapMatrix (D X) :=
  matrixDifferentialLinear_tmul D c X

theorem injective_complexifiedLieMatrix (D : L →ₗ⁅ℝ⁆ Matrix I I ℝ)
    (hD : Function.Injective D) : Function.Injective (complexifiedLieMatrix D) := by
  apply (injective_iff_map_eq_zero (complexifiedLieMatrix D)).mpr
  intro z hz
  let x := complexificationPart Complex.reLm z
  let y := complexificationPart Complex.imLm z
  have h := complexification_eq_parts z
  change z = (1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y at h
  rw [h, map_add, complexifiedLieMatrix_tmul, complexifiedLieMatrix_tmul, one_smul] at hz
  have hparts (i j : I) : ((D x i j : ℝ) : ℂ) + Complex.I * ((D y i j : ℝ) : ℂ) = 0 :=
    congrArg (fun M : Matrix I I ℂ ↦ M i j) hz
  have hx : D x = 0 := by
    ext i j
    simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re (hparts i j)
  have hy : D y = 0 := by
    ext i j
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im (hparts i j)
  rw [h, show x = 0 from hD (hx.trans (map_zero D).symm),
    show y = 0 from hD (hy.trans (map_zero D).symm), TensorProduct.tmul_zero,
    TensorProduct.tmul_zero, add_zero]


end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open LieAlgebra
open scoped TensorProduct Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

/-- Conjugation by the inverse of a complex matrix unit. -/
def conjugateMatrixLieHom {n : ℕ} (u : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ where
  toFun X := (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * X * ↑u
  map_add' X Y := by simp only [mul_add, add_mul]
  map_smul' c X := by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]
  map_lie' := by
    intro X Y
    simp only [LieRing.of_associative_ring_bracket, mul_sub, sub_mul]
    congr 1 <;> simp [mul_assoc]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Compact conjugation carries a solvable subalgebra into the complexification
of a self-normalizing real subalgebra that spans the original real Lie algebra
together with its transform under the involution. -/
theorem exists_compact_conjugate_complexifiedBorel_le_of_sup_map_eq_top
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    {n : ℕ}
    (D : L →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ) (hD : Function.Injective D)
    (τ : L ≃ₗ⁅ℝ⁆ L) (hτ : Function.Involutive τ)
    (b b₀ : LieSubalgebra ℝ L) [IsSolvable b]
    (hspan : b₀.toSubmodule ⊔ b₀.toSubmodule.map τ.toLinearMap = ⊤)
    (hn : (complexifiedLieSubalgebra b₀).normalizer = complexifiedLieSubalgebra b₀)
    (U : Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hU : IsCompact (U : Set (Matrix (Fin n) (Fin n) ℂ)ˣ))
    (hstable : ∀ u ∈ U, ∀ X ∈ (complexifiedLieMatrix D).range,
      (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * X * u.val ∈ (complexifiedLieMatrix D).range)
    (hexp : ∀ x y : L, τ x = x → τ y = -y → ∀ t : ℝ,
      ∃ u ∈ U, (↑u : Matrix (Fin n) (Fin n) ℂ) =
        NormedSpace.exp (t • complexifiedLieMatrix D ((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y))) :
    ∃ u ∈ U, ∃ e : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L),
      (complexifiedLieSubalgebra b).map e.toLieHom ≤ complexifiedLieSubalgebra b₀ ∧
      ∀ X, complexifiedLieMatrix D (e X) =
        (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * complexifiedLieMatrix D X * u.val := by
  let A := Matrix (Fin n) (Fin n) ℂ
  let E := complexifiedLieMatrix D
  let l := E.range
  let B := complexifiedLieSubalgebra b
  let B₀ := complexifiedLieSubalgebra b₀
  have hE := injective_complexifiedLieMatrix D hD
  let : CompleteSpace A := FiniteDimensional.complete ℂ A
  let : IsSolvable B := by unfold B complexifiedLieSubalgebra; infer_instance
  let : IsSolvable (B.map E) := by
    have h : (E.comp B.incl).range = B.map E := by
      ext x
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, y.property, hy⟩, fun ⟨y, hy, he⟩ ↦ ⟨⟨y, hy⟩, he⟩⟩
    rw [← h]
    infer_instance
  have hn₀ (X : A) (hX : X ∈ l)
      (hXn : ∀ Z ∈ B₀.map E, ⁅X, Z⁆ ∈ B₀.map E) : X ∈ B₀.map E := by
    obtain ⟨x, rfl⟩ := hX
    refine ⟨x, ?_, rfl⟩
    change x ∈ complexifiedLieSubalgebra b₀
    rw [← hn]
    apply (B₀.mem_normalizer_iff x).mpr
    intro z hz
    obtain ⟨w, hw, he⟩ := hXn (E z) ⟨z, hz, rfl⟩
    exact (hE (he.trans (E.map_lie x z).symm)) ▸ hw
  have hsplit (u : Aˣ) (hu : u ∈ U) (X : A) (hX : X ∈ B.map E) :
      ∃ Y Z : A, (↑u⁻¹ : A) * X * u.val = Y + Z ∧
        (∀ t : ℝ, ∃ q ∈ U, (↑q : A) = NormedSpace.exp (t • Y)) ∧ Z ∈ B₀.map E := by
    obtain ⟨x, _, rfl⟩ := hX
    obtain ⟨q, hq⟩ := hstable u hu (E x) (E.mem_range_self x)
    change E q = (↑u⁻¹ : A) * E x * u.val at hq
    obtain ⟨y, z, hy, hz, w, hw, hr⟩ := exists_compactForm_add_complexifiedBorel_of_sup_map_eq_top τ hτ b₀ hspan q
    refine ⟨E ((1 : ℂ) ⊗ₜ[ℝ] y + Complex.I ⊗ₜ[ℝ] z), E w, ?_, hexp y z hy hz, ⟨w, hw, rfl⟩⟩
    change (↑u⁻¹ : A) * E x * u.val = _
    rw [← hq, hr, map_add]
  obtain ⟨u, hu, hincl⟩ := exists_compact_conjugation_lieSubalgebra_le U hU l
    (B.map E) (B₀.map E)
    (fun u hu X hX ↦ hstable u hu X (by obtain ⟨x, _, hx⟩ := hX; exact ⟨x, hx⟩)) hn₀ hsplit
  let R := E.equivRangeOfInjective hE
  let c (v : Aˣ) (hv : v ∈ U) : l →ₗ⁅ℂ⁆ l :=
    { toFun := fun x ↦ ⟨conjugateMatrixLieHom v x, hstable v hv x x.property⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (conjugateMatrixLieHom v) (x : A) (y : A))
      map_smul' := fun r x ↦ Subtype.ext (map_smul (conjugateMatrixLieHom v) r (x : A))
      map_lie' := fun {x y} ↦ Subtype.ext ((conjugateMatrixLieHom v).map_lie (x : A) (y : A)) }
  have hc (v : Aˣ) (hv : v ∈ U) (x : l) : c v⁻¹ (U.inv_mem hv) (c v hv x) = x := by
    apply Subtype.ext
    change (↑v : A) * ((↑v⁻¹ : A) * (x : A) * v.val) * v.inv = x
    simp [mul_assoc]
  let k : l ≃ₗ⁅ℂ⁆ l := LieEquiv.ofBijective (c u hu) ⟨
    Function.LeftInverse.injective (hc u hu),
    fun x ↦ ⟨c u⁻¹ (U.inv_mem hu) x, by simpa only [inv_inv] using hc u⁻¹ (U.inv_mem hu) x⟩⟩
  let e := R.trans (k.trans R.symm)
  have he (X : ℂ ⊗[ℝ] L) : E (e X) = (↑u⁻¹ : A) * E X * u.val := by
    change (R (R.symm (k (R X))) : A) = _
    rw [R.apply_symm_apply]
    rfl
  refine ⟨u, hu, e, ?_, he⟩
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, hwe⟩ := hincl (E y) ⟨y, hy, rfl⟩
  exact (hE (hwe.trans (he y).symm)) ▸ hw

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- For a faithful matrix realization, compact conjugation yields an
inclusion of the complexified solvable Lie algebra in the standard
complexified Borel. -/
theorem exists_compact_conjugate_complexifiedBorel_le
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [IsSemisimple ℝ L] [IsKilling ℝ L] {n : ℕ}
    (D : L →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ) (hD : Function.Injective D)
    (τ : L ≃ₗ⁅ℝ⁆ L) (hτ : IsCartanInvolution τ)
    (b b₀ : LieSubalgebra ℝ L) [IsSolvable b]
    (hb₀ : (killingForm ℂ (ℂ ⊗[ℝ] L)).orthogonal
        (complexifiedLieSubalgebra b₀).toSubmodule ≤
      (complexifiedLieSubalgebra b₀).toSubmodule)
    (hn : (complexifiedLieSubalgebra b₀).normalizer = complexifiedLieSubalgebra b₀)
    (U : Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hU : IsCompact (U : Set (Matrix (Fin n) (Fin n) ℂ)ˣ))
    (hstable : ∀ u ∈ U, ∀ X ∈ (complexifiedLieMatrix D).range,
      (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * X * u.val ∈ (complexifiedLieMatrix D).range)
    (hexp : ∀ x y : L, τ x = x → τ y = -y → ∀ t : ℝ,
      ∃ u ∈ U, (↑u : Matrix (Fin n) (Fin n) ℂ) =
        NormedSpace.exp (t • complexifiedLieMatrix D ((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y))) :
    ∃ u ∈ U, ∃ e : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L),
      (complexifiedLieSubalgebra b).map e.toLieHom ≤ complexifiedLieSubalgebra b₀ ∧
      ∀ X, complexifiedLieMatrix D (e X) =
        (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * complexifiedLieMatrix D X * u.val := by
  obtain ⟨hspan, _, _⟩ := complexified_borel_sup_and_inf_sup_orthogonal τ hτ b₀ hb₀
  exact exists_compact_conjugate_complexifiedBorel_le_of_sup_map_eq_top D hD τ hτ.1 b b₀
    (sup_map_eq_top_of_complexified_sup_map_eq_top b₀ τ hspan) hn U hU hstable hexp


end Langlands.RealCoveringGroups

end
end

