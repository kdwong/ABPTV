import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedCompactness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactInvariantHermitian
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLocalChart
import Mathlib.Analysis.Matrix.Order
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Flat.Basic

/-!
# A positive invariant form for the original compact real form

This is the averaging step of the faithful realization in
`unitary_shimura.algebraic_cartan_lie_comparison`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Scheme
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ComplexOrder Matrix TensorProduct

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ

open scoped Matrix.Norms.Operator in
set_option backward.isDefEq.respectTransparency false in
/-- On the original compact real form a faithful algebraic matrix
representation satisfies the Cartan identity for a positive Hermitian form
with real coefficients. -/
theorem exists_faithful_invariantHermitian_of_compact_realForm
    (G : Scheme) [G.Over (Spec R)] [IsAlgebraicGroup G (Spec R)]
    (ϑ : Grp.mk (G.asOver (Spec R)) ⟶ Grp.mk (G.asOver (Spec R)))
    (hc : @IsCompact (points ℝ G ℂ) (complexPointsTopology G)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G Complex.conjAe.toAlgHom z}) :
    ∃ (n : ℕ) (f : Grp.mk (G.asOver (Spec R)) ⟶ TauCeti.GeneralLinear.groupScheme ℝ n),
      IsClosedImmersion f.hom.hom.left ∧ ∃ H : Matrix (Fin n) (Fin n) ℂ,
        H.PosDef ∧ Hᵀ = H ∧ ∀ z : points ℝ G ℂ,
          z ≫ ϑ.hom.hom = points.map ℝ G Complex.conjAe.toAlgHom z →
          let A := (generalLinearPointHom G n ℂ f z : Matrix (Fin n) (Fin n) ℂ)
          let Aθ := (generalLinearPointHom G n ℂ f (z ≫ ϑ.hom.hom) : Matrix (Fin n) (Fin n) ℂ)
          Aθᵀ * H * A = H := by
  classical
  obtain ⟨n, f, hf⟩ := exists_closedImmersion_generalLinear (k := ℝ) G
  let M := Matrix (Fin n) (Fin n) ℂ
  let r : points ℝ G ℂ →* Mˣ := generalLinearPointHom G n ℂ f
  let : TopologicalSpace (points ℝ G ℂ) := complexPointsTopology G
  let θ : points ℝ G ℂ →* points ℝ G ℂ :=
    ((yonedaGrp.map ϑ).app (op (specOver ℝ ℂ))).hom
  let c : points ℝ G ℂ →* points ℝ G ℂ := {
    toFun := points.map ℝ G Complex.conjAe.toAlgHom
    map_one' := MonObj.comp_one _
    map_mul' := points.map_is_group_hom ℝ G Complex.conjAe.toAlgHom }
  let U := θ.eqLocus c
  let K := U.map r
  choose a ha using exists_evaluation_generalLinearPointHom_entry G n f
  have hentry (i j : Fin n) (z : points ℝ G ℂ) : pointAlgHom G z (a i j) = (r z : M) i j :=
    ha i j ℂ z
  have hEval (b : Γ(G, ⊤)) : Continuous fun z : points ℝ G ℂ ↦ pointAlgHom G z b :=
    (continuous_apply b).comp continuous_induced_dom
  have hval : Continuous fun z : points ℝ G ℂ ↦ (r z : M) := by
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ (hEval (a i j)).congr (hentry i j)
  have hrc : Continuous r := by
    apply Units.continuous_iff.mpr
    refine ⟨hval, continuous_pi fun i ↦ continuous_pi fun j ↦ ?_⟩
    let invG : G.asOver (Spec R) ⟶ G.asOver (Spec R) := GrpObj.inv
    apply (hEval (invG.left.appTop (a i j))).congr
    intro z
    rw [← pointAlgHom_postcomp G z invG, ← map_inv]
    exact hentry i j z⁻¹
  have hK : IsCompact (K : Set Mˣ) := hc.image hrc
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcU (z : points ℝ G ℂ) (hz : z ∈ U) : c z ∈ U := by
    change z ≫ ϑ.hom.hom = c z at hz
    change (specOverHom ℝ Complex.conjAe.toAlgHom ≫ z) ≫ ϑ.hom.hom =
      specOverHom ℝ Complex.conjAe.toAlgHom ≫ c z
    rw [Category.assoc, hz]
  have hrconj (z : points ℝ G ℂ) : (r (c z) : M) = (r z : M).map star := by
    ext i j
    rw [← hentry i j, Matrix.map_apply, ← hentry i j]
    change pointAlgHom G (points.map ℝ G Complex.conjAe.toAlgHom z) (a i j) = _
    rw [pointAlgHom_points_map]
    rfl
  obtain ⟨H, hH, hsym, hinv⟩ := exists_posDef_transpose_eq_invariant_of_compact
    K.subtype (Units.continuous_val.comp continuous_subtype_val) (by
      intro k
      obtain ⟨z, hz, hez⟩ := k.property
      refine ⟨⟨r (c z), ⟨c z, hcU z hz, rfl⟩⟩, ?_⟩
      change (r (c z) : M) = (k.val : M).map star
      rw [← hez, hrconj])
  refine ⟨n, f, hf, H, hH, hsym, fun z hz ↦ ?_⟩
  change (r (z ≫ ϑ.hom.hom) : M)ᵀ * H * (r z : M) = H
  rw [hz]
  change (r (c z) : M)ᵀ * H * (r z : M) = H
  rw [hrconj]
  change (r z : M)ᴴ * H * (r z : M) = H
  exact hinv ⟨r z, ⟨z, hz, rfl⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem real_gram_of_hermitian_of_transpose_eq {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef) (hsym : Hᵀ = H) :
    (H.map Complex.re).PosDef ∧ (algebraMap ℝ ℂ).mapMatrix (H.map Complex.re) = H := by
  let P := H.map Complex.re
  have hcast : (algebraMap ℝ ℂ).mapMatrix P = H := by
    ext i j
    have hij : H j i = H i j := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A i j) hsym
    change ((H i j).re : ℂ) = H i j
    apply Complex.conj_eq_iff_re.mp
    change star (H i j) = H i j
    exact (congrArg star hij).symm.trans (hH.isHermitian.apply i j)
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos (hH.isHermitian.map Complex.re ?_) ?_, hcast⟩
  · intro z
    change (star z).re = z.re
    exact Complex.conj_re z
  · intro v hv
    let c := algebraMap ℝ ℂ
    let w : Fin n → ℂ := c ∘ v
    have hw : w ≠ 0 := by
      intro h
      apply hv
      funext i
      have hi := congrFun h i
      change ((v i : ℝ) : ℂ) = 0 at hi
      exact Complex.ofReal_eq_zero.mp hi
    have hvec : c ∘ (P *ᵥ v) = H *ᵥ w := by
      funext i
      change c ((P *ᵥ v) i) = (H *ᵥ w) i
      rw [RingHom.map_mulVec]
      have hp : P.map c = H := hcast
      rw [hp]
    have hstar : c ∘ star v = star w := by
      funext i
      change (v i : ℂ) = star (v i : ℂ)
      exact (Complex.conj_ofReal (v i)).symm
    have hq : c (star v ⬝ᵥ (P *ᵥ v)) = star w ⬝ᵥ (H *ᵥ w) := by
      rw [RingHom.map_dotProduct, hstar, hvec]
    have hp := hH.dotProduct_mulVec_pos hw
    rw [← hq] at hp
    change ((0 : ℝ) : ℂ) < ((star v ⬝ᵥ (P *ᵥ v) : ℝ) : ℂ) at hp
    exact Complex.real_lt_real.mp hp

set_option backward.isDefEq.respectTransparency false in
/-- If the original compact real form separates regular functions, its Cartan
identity holds on the original faithful representation over every real algebra. -/
theorem exists_faithful_cartanGram_of_compact_realForm_of_separates
    (G : Scheme) [G.Over (Spec R)] [IsAlgebraicGroup G (Spec R)]
    (ϑ : Grp.mk (G.asOver (Spec R)) ⟶ Grp.mk (G.asOver (Spec R)))
    (hc : @IsCompact (points ℝ G ℂ) (complexPointsTopology G)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G Complex.conjAe.toAlgHom z})
    (hd : ∀ b : Γ(G, ⊤), (∀ z : points ℝ G ℂ,
      z ≫ ϑ.hom.hom = points.map ℝ G Complex.conjAe.toAlgHom z →
        pointAlgHom G z b = 0) → b = 0) :
    ∃ (n : ℕ) (f : Grp.mk (G.asOver (Spec R)) ⟶ TauCeti.GeneralLinear.groupScheme ℝ n),
      IsClosedImmersion f.hom.hom.left ∧ ∃ P : Matrix (Fin n) (Fin n) ℝ,
        P.PosDef ∧ ∀ (B : Type) [CommRing B] [Algebra ℝ B] (x : points ℝ G B),
          let A := (generalLinearPointHom G n B f x : Matrix (Fin n) (Fin n) B)
          let Aθ := (generalLinearPointHom G n B f (x ≫ ϑ.hom.hom) : Matrix (Fin n) (Fin n) B)
          let P_B := (algebraMap ℝ B).mapMatrix P
          Aθᵀ * P_B * A = P_B := by
  classical
  obtain ⟨n, f, hf, H, hH, hsym, hU⟩ := exists_faithful_invariantHermitian_of_compact_realForm G ϑ hc
  let P := H.map Complex.re
  obtain ⟨hP, hcast⟩ := real_gram_of_hermitian_of_transpose_eq hH hsym
  let C := (Γ(G, ⊤) : Type)
  let : Algebra ℝ C := AlgHomPointsPresheaf.gammaAlgebra R (G.asOver (Spec R))
  choose a ha using exists_evaluation_generalLinearPointHom_entry G n f
  let A : Matrix (Fin n) (Fin n) C := Matrix.of a
  let Aθ : Matrix (Fin n) (Fin n) C := fun i j ↦ ϑ.hom.hom.left.appTop (a i j)
  let P_C := (algebraMap ℝ C).mapMatrix P
  let F := Aθᵀ * P_C * A - P_C
  have hEval (B : Type) [CommRing B] [Algebra ℝ B] (x : points ℝ G B) :
      let A_B := (generalLinearPointHom G n B f x : Matrix (Fin n) (Fin n) B)
      let Aθ_B := (generalLinearPointHom G n B f (x ≫ ϑ.hom.hom) : Matrix (Fin n) (Fin n) B)
      let P_B := (algebraMap ℝ B).mapMatrix P
      (pointAlgHom G x).toRingHom.mapMatrix F = Aθ_Bᵀ * P_B * A_B - P_B := by
    let e : Matrix (Fin n) (Fin n) C →+* Matrix (Fin n) (Fin n) B :=
      (pointAlgHom G x).toRingHom.mapMatrix
    have hA : e A = (generalLinearPointHom G n B f x : Matrix (Fin n) (Fin n) B) :=
      Matrix.ext fun i j ↦ ha i j B x
    have hAθ : e Aθᵀ = (generalLinearPointHom G n B f (x ≫ ϑ.hom.hom) : Matrix (Fin n) (Fin n) B)ᵀ := by
      ext i j
      change pointAlgHom G x (ϑ.hom.hom.left.appTop (a j i)) =
        generalLinearPointHom G n B f (x ≫ ϑ.hom.hom) j i
      rw [← pointAlgHom_postcomp G x ϑ.hom.hom]
      exact ha j i B (x ≫ ϑ.hom.hom)
    have hPC : e P_C = (algebraMap ℝ B).mapMatrix P :=
      Matrix.ext fun i j ↦ (pointAlgHom G x).commutes (P i j)
    change e (Aθᵀ * P_C * A - P_C) = _
    rw [map_sub, map_mul, map_mul, hAθ, hPC, hA]
  have hF : F = 0 := by
    apply Matrix.ext
    intro i j
    change F i j = 0
    apply hd
    intro z hz
    have h := hEval ℂ z
    dsimp only at h
    rw [show (algebraMap ℝ ℂ).mapMatrix P = H from hcast, hU z hz, sub_self] at h
    exact congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A i j) h
  refine ⟨n, f, hf, P, hP, fun B _ _ x ↦ ?_⟩
  have h := hEval B x
  dsimp only at h
  rw [hF, map_zero] at h
  exact sub_eq_zero.mp h.symm

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- A positive definite real Gram matrix is a transpose times an invertible matrix. -/
theorem exists_unit_transpose_mul_self_of_posDef {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    ∃ S : (Matrix (Fin n) (Fin n) ℝ)ˣ,
      (S : Matrix (Fin n) (Fin n) ℝ)ᵀ * (S : Matrix (Fin n) (Fin n) ℝ) = P := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.posSemidef.nonneg
  have hU : IsUnit B := isUnit_of_mul_isUnit_right (hB ▸ hP.isUnit)
  obtain ⟨S, hS⟩ := hU
  refine ⟨S, ?_⟩
  rw [hS]
  exact hB.symm

open scoped Matrix.Norms.Operator in
set_option backward.isDefEq.respectTransparency false in
/-- In a real orthonormal basis for the Cartan Gram matrix, the original
faithful representation on real points realizes the involution by inverse
transpose. The compact real form is assumed to separate regular functions. -/
theorem exists_faithful_cartanMatrix_of_compact_realForm_of_separates
    (G : Scheme) [G.Over (Spec R)] [IsAlgebraicGroup G (Spec R)]
    (ϑ : Grp.mk (G.asOver (Spec R)) ⟶ Grp.mk (G.asOver (Spec R)))
    (hc : @IsCompact (points ℝ G ℂ) (complexPointsTopology G)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G Complex.conjAe.toAlgHom z})
    (hd : ∀ b : Γ(G, ⊤), (∀ z : points ℝ G ℂ,
      z ≫ ϑ.hom.hom = points.map ℝ G Complex.conjAe.toAlgHom z →
        pointAlgHom G z b = 0) → b = 0) :
    ∃ (n : ℕ) (f : Grp.mk (G.asOver (Spec R)) ⟶ TauCeti.GeneralLinear.groupScheme ℝ n)
      (S : (Matrix (Fin n) (Fin n) ℝ)ˣ), IsClosedImmersion f.hom.hom.left ∧
      let r := (MulAut.conj S).toMonoidHom.comp (generalLinearRealPointHom G n f)
      @Continuous _ _ (realPointsTopology G) inferInstance r ∧
      Function.Injective r ∧ ∀ x : points ℝ G ℝ,
        (r (x ≫ ϑ.hom.hom) : Matrix (Fin n) (Fin n) ℝ) = (↑((r x)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  classical
  obtain ⟨n, f, hf, P, hP, hform⟩ := exists_faithful_cartanGram_of_compact_realForm_of_separates G ϑ hc hd
  obtain ⟨S, hS⟩ := exists_unit_transpose_mul_self_of_posDef hP
  let M := Matrix (Fin n) (Fin n) ℝ
  let r := generalLinearRealPointHom G n f
  let r' := (MulAut.conj S).toMonoidHom.comp r
  let : IsClosedImmersion f.hom.hom.left := hf
  let : TopologicalSpace (points ℝ G ℝ) := realPointsTopology G
  have hr' : Continuous r' :=
    ((continuous_const.mul continuous_id).mul continuous_const).comp (continuous_generalLinearRealPointHom G n f)
  refine ⟨n, f, S, hf, hr', (MulAut.conj S).injective.comp (injective_generalLinearRealPointHom G n f), ?_⟩
  intro x
  let B := r (x ≫ ϑ.hom.hom)
  let A := r x
  have h := hform ℝ x
  have hconst : (algebraMap ℝ ℝ).mapMatrix P = P := Matrix.ext fun _ _ ↦ rfl
  dsimp only at h
  rw [hconst] at h
  have hA : (B : M)ᵀ * P * (A : M) = P := h
  have htranspose : (↑(S⁻¹) : M)ᵀ * (S : M)ᵀ = 1 := by
    have h := congrArg Matrix.transpose (S.mul_inv : (S : M) * (↑(S⁻¹) : M) = 1)
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using h
  have hprod : (r' (x ≫ ϑ.hom.hom) : M)ᵀ * (r' x : M) = 1 := by
    change ((S : M) * (B : M) * (↑(S⁻¹) : M))ᵀ * ((S : M) * (A : M) * (↑(S⁻¹) : M)) = 1
    calc
      _ = (↑(S⁻¹) : M)ᵀ * ((B : M)ᵀ * ((S : M)ᵀ * (S : M)) * (A : M)) * (↑(S⁻¹) : M) := by
        simp only [Matrix.transpose_mul, mul_assoc]
      _ = (↑(S⁻¹) : M)ᵀ * P * (↑(S⁻¹) : M) := by rw [hS, hA]
      _ = ((↑(S⁻¹) : M)ᵀ * (S : M)ᵀ) * ((S : M) * (↑(S⁻¹) : M)) := by
        rw [← hS]
        simp only [mul_assoc]
      _ = 1 := by rw [htranspose, Units.mul_inv, one_mul]
  have he := congrArg (fun T : M ↦ T * (↑((r' x)⁻¹) : M)) hprod
  rw [mul_assoc, Units.mul_inv, mul_one, one_mul] at he
  simpa only [Matrix.transpose_transpose] using congrArg Matrix.transpose he

private theorem exists_one_tmul_add_I_tmul {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (z : ℂ ⊗[ℝ] F) : ∃ u v : F, z = 1 ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul z u =>
      refine ⟨z.re • u, z.im • u, ?_⟩
      rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
      congr 1
      simp [Algebra.smul_def, Complex.re_add_im]
  | add z w hz hw =>
      obtain ⟨u, v, rfl⟩ := hz
      obtain ⟨u', v', rfl⟩ := hw
      exact ⟨u + u', v + v', by rw [TensorProduct.tmul_add, TensorProduct.tmul_add,
        add_add_add_comm]⟩

private theorem complexification_fixedSubalgebra_bijective
    {B : Type*} [CommRing B] [Algebra ℝ B] [Algebra ℂ B] [IsScalarTower ℝ ℂ B]
    (σ : B →ₐ[ℝ] B) (hσ : Function.Involutive σ)
    (hI : σ (algebraMap ℂ B Complex.I) = -(algebraMap ℂ B Complex.I)) :
    let F := AlgHom.equalizer σ (AlgHom.id ℝ B)
    Function.Bijective (AlgHom.liftEquiv ℝ ℂ F B F.val) := by
  let F := AlgHom.equalizer σ (AlgHom.id ℝ B)
  let f := AlgHom.liftEquiv ℝ ℂ F B F.val
  let i := algebraMap ℂ B Complex.I
  let h := algebraMap ℝ B (1 / 2)
  have hi : i * i = -1 := by
    dsimp [i]
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hh : h + h = 1 := by
    dsimp [h]
    rw [← map_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, map_one]
  have hσh : σ h = h := σ.commutes _
  have hσi : σ i = -i := hI
  have happ (u v : F) : f (1 ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v) = ↑u + i * ↑v := by
    rw [map_add, AlgHom.liftEquiv_tmul, AlgHom.liftEquiv_tmul, one_smul, Algebra.smul_def]
    rfl
  change Function.Bijective f
  refine ⟨(injective_iff_map_eq_zero f).mpr ?_, ?_⟩
  · intro z hz
    obtain ⟨u, v, rfl⟩ := exists_one_tmul_add_I_tmul z
    rw [happ] at hz
    have hu : σ (u : B) = u := u.property
    have hv : σ (v : B) = v := v.property
    have hz' := congrArg σ hz
    rw [map_add, map_mul, hu, hv, hσi, map_zero] at hz'
    have hu0 : (u : B) = 0 := by
      linear_combination h * hz + h * hz' - (u : B) * hh
    have hv0 : (v : B) = 0 := by
      linear_combination (-i * h) * hz + (i * h) * hz' +
        (v : B) * (i * i) * hh + (v : B) * hi
    have hu' : u = 0 := Subtype.ext hu0
    have hv' : v = 0 := Subtype.ext hv0
    simp [hu', hv']
  · intro b
    let u : F := ⟨h * (b + σ b), by
      change σ (h * (b + σ b)) = h * (b + σ b)
      rw [map_mul, hσh, map_add, hσ b, add_comm (σ b)]⟩
    let v : F := ⟨-i * h * (b - σ b), by
      change σ (-i * h * (b - σ b)) = -i * h * (b - σ b)
      rw [map_mul, map_mul, map_neg, hσi, neg_neg, hσh, map_sub, hσ b]
      ring⟩
    refine ⟨1 ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v, ?_⟩
    rw [happ]
    change h * (b + σ b) + i * (-i * h * (b - σ b)) = b
    linear_combination b * hh - h * (b - σ b) * hi


private theorem eq_zero_of_complex_evaluations_of_fixedSubalgebra
    {B : Type*} [CommRing B] [Algebra ℝ B] [Algebra ℂ B] [IsScalarTower ℝ ℂ B]
    (σ : B →ₐ[ℝ] B) (hσ : Function.Involutive σ)
    (hI : σ (algebraMap ℂ B Complex.I) = -(algebraMap ℂ B Complex.I))
    (hd : let F := AlgHom.equalizer σ (AlgHom.id ℝ B)
      ∀ u : F, (∀ r : F →ₐ[ℝ] ℝ, r u = 0) → u = 0)
    (x : B) (hx : ∀ e : B →ₐ[ℂ] ℂ, (∀ b, e (σ b) = star (e b)) → e x = 0) :
    x = 0 := by
  let F := AlgHom.equalizer σ (AlgHom.id ℝ B)
  let g := AlgEquiv.ofBijective (AlgHom.liftEquiv ℝ ℂ F B F.val)
    (complexification_fixedSubalgebra_bijective σ hσ hI)
  let i := algebraMap ℂ B Complex.I
  have hg (u v : F) : g (1 ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v) = ↑u + i * ↑v := by
    simp only [g, AlgEquiv.ofBijective_apply]
    rw [map_add, AlgHom.liftEquiv_tmul, AlgHom.liftEquiv_tmul, one_smul, Algebra.smul_def]
    rfl
  have hsplit (b : B) : ∃ u v : F, b = ↑u + i * ↑v := by
    obtain ⟨u, v, he⟩ := exists_one_tmul_add_I_tmul (g.symm b)
    exact ⟨u, v, by rw [← hg, ← he, AlgEquiv.apply_symm_apply]⟩
  let extend (r : F →ₐ[ℝ] ℝ) : B →ₐ[ℂ] ℂ :=
    (AlgHom.liftEquiv ℝ ℂ F ℂ (Complex.ofRealAm.comp r)).comp g.symm.toAlgHom
  have hExt (r : F →ₐ[ℝ] ℝ) (u : F) : extend r u = (r u : ℂ) := by
    have hu : g (1 ⊗ₜ[ℝ] u) = (u : B) := by
      simp only [g, AlgEquiv.ofBijective_apply]
      rw [AlgHom.liftEquiv_tmul, one_smul]
      rfl
    change (AlgHom.liftEquiv ℝ ℂ F ℂ (Complex.ofRealAm.comp r)) (g.symm ↑u) = _
    rw [← hu, AlgEquiv.symm_apply_apply, AlgHom.liftEquiv_tmul, one_smul]
    rfl
  have hExtI (r : F →ₐ[ℝ] ℝ) : extend r i = Complex.I := (extend r).commutes _
  have hExtσ (r : F →ₐ[ℝ] ℝ) (b : B) : extend r (σ b) = star (extend r b) := by
    obtain ⟨u, v, rfl⟩ := hsplit b
    have hu : σ (u : B) = u := u.property
    have hv : σ (v : B) = v := v.property
    rw [map_add, map_mul, hu, hv, hI, map_add, map_mul, map_neg, hExtI, hExt, hExt,
      map_add, map_mul, hExtI, hExt, hExt]
    change _ = Complex.conjAe (↑(r u) + Complex.I * ↑(r v))
    rw [map_add, map_mul]
    simp
  obtain ⟨u, v, he⟩ := hsplit x
  have hz (r : F →ₐ[ℝ] ℝ) : (r u : ℂ) + Complex.I * (r v : ℂ) = 0 := by
    have hh := hx (extend r) (hExtσ r)
    rw [he, map_add, map_mul, hExtI, hExt, hExt] at hh
    exact hh
  have hu : u = 0 := hd u fun r ↦ by
    simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re (hz r)
  have hv : v = 0 := hd v fun r ↦ by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im (hz r)
  simp [he, hu, hv]

set_option backward.isDefEq.respectTransparency false in
private theorem involutive_gammaAlgHom
    (G : Scheme) [G.Over (Spec R)] [GrpObj (G.asOver (Spec R))]
    (ϑ : Grp.mk (G.asOver (Spec R)) ⟶ Grp.mk (G.asOver (Spec R)))
    (hϑ : ϑ ≫ ϑ = 𝟙 _) :
    let : Algebra ℝ Γ(G, ⊤) := AlgHomPointsPresheaf.gammaAlgebra R (G.asOver (Spec R))
    let τ : Γ(G, ⊤) →ₐ[ℝ] Γ(G, ⊤) :=
      AlgHomPointsPresheaf.gammaAlgHom R (T := G.asOver (Spec R))
        (T' := G.asOver (Spec R)) ϑ.hom.hom
    τ.comp τ = AlgHom.id ℝ Γ(G, ⊤) := by
  let : Algebra ℝ Γ(G, ⊤) := AlgHomPointsPresheaf.gammaAlgebra R (G.asOver (Spec R))
  have h := congrArg (fun (f : Grp.mk (G.asOver (Spec R)) ⟶ Grp.mk (G.asOver (Spec R))) ↦
    f.hom.hom.left) hϑ
  change ϑ.hom.hom.left ≫ ϑ.hom.hom.left = 𝟙 G at h
  apply AlgHom.ext
  intro a
  change (ϑ.hom.hom.left.appTop ≫ ϑ.hom.hom.left.appTop) a = a
  rw [← Scheme.Hom.comp_appTop, h, Scheme.Hom.id_appTop]
  rfl

private theorem twistedConjugation_properties {A : Type*} [CommRing A] [Algebra ℝ A]
    (τ : A →ₐ[ℝ] A) (hτ : τ.comp τ = AlgHom.id ℝ A) :
    let σ : ℂ ⊗[ℝ] A →ₐ[ℝ] ℂ ⊗[ℝ] A :=
      Algebra.TensorProduct.map Complex.conjAe.toAlgHom τ
    Function.Involutive σ ∧
      σ (algebraMap ℂ (ℂ ⊗[ℝ] A) Complex.I) = -(algebraMap ℂ (ℂ ⊗[ℝ] A) Complex.I) := by
  let c := Complex.conjAe.toAlgHom
  let σ : ℂ ⊗[ℝ] A →ₐ[ℝ] ℂ ⊗[ℝ] A := Algebra.TensorProduct.map c τ
  have hc : c.comp c = AlgHom.id ℝ ℂ := AlgHom.ext Complex.conj_conj
  constructor
  · intro a
    change (σ.comp σ) a = a
    rw [show σ.comp σ = AlgHom.id ℝ (ℂ ⊗[ℝ] A) by
      dsimp only [σ]
      rw [← Algebra.TensorProduct.map_comp, hc, hτ, Algebra.TensorProduct.map_id]]
    rfl
  · change σ (Complex.I ⊗ₜ[ℝ] (1 : A)) = -(Complex.I ⊗ₜ[ℝ] (1 : A))
    simp [σ, c, Complex.conj_I, TensorProduct.neg_tmul]

set_option backward.isDefEq.respectTransparency false in
/-- Real-point separation for the fixed algebra of the twisted conjugation
implies separation on the original compact real form. -/
theorem compactRealForm_separates_of_fixedSubalgebra_realPoints
    (G : Scheme) [G.Over (Spec R)] [IsAffine G] [GrpObj (G.asOver (Spec R))]
    (ϑ : Grp.mk (G.asOver (Spec R)) ⟶ Grp.mk (G.asOver (Spec R)))
    (hϑ : ϑ ≫ ϑ = 𝟙 _)
    (hd :
      let A := (Γ(G, ⊤) : Type)
      let : Algebra ℝ A := AlgHomPointsPresheaf.gammaAlgebra R (G.asOver (Spec R))
      let σ : ℂ ⊗[ℝ] A →ₐ[ℝ] ℂ ⊗[ℝ] A :=
        Algebra.TensorProduct.map Complex.conjAe.toAlgHom
          (AlgHomPointsPresheaf.gammaAlgHom R ϑ.hom.hom)
      let F := AlgHom.equalizer σ (AlgHom.id ℝ (ℂ ⊗[ℝ] A))
      ∀ u : F, (∀ r : F →ₐ[ℝ] ℝ, r u = 0) → u = 0)
    (b : Γ(G, ⊤)) (hb : ∀ z : points ℝ G ℂ,
      z ≫ ϑ.hom.hom = points.map ℝ G Complex.conjAe.toAlgHom z →
        pointAlgHom G z b = 0) : b = 0 := by
  let A := (Γ(G, ⊤) : Type)
  let : Algebra ℝ A := AlgHomPointsPresheaf.gammaAlgebra R (G.asOver (Spec R))
  let τ : A →ₐ[ℝ] A := AlgHomPointsPresheaf.gammaAlgHom R ϑ.hom.hom
  let c := Complex.conjAe.toAlgHom
  let σ : ℂ ⊗[ℝ] A →ₐ[ℝ] ℂ ⊗[ℝ] A := Algebra.TensorProduct.map c τ
  obtain ⟨hσ, hI⟩ := twistedConjugation_properties τ (involutive_gammaAlgHom G ϑ hϑ)
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] ℂ ⊗[ℝ] A) :=
    Algebra.TensorProduct.includeRight_injective (RingHom.injective (algebraMap ℝ ℂ))
  apply hinj
  rw [map_zero]
  apply eq_zero_of_complex_evaluations_of_fixedSubalgebra σ hσ hI hd
  intro e he
  let χ := (e.restrictScalars ℝ).comp
    (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] ℂ ⊗[ℝ] A)
  let z := (pointAlgHomEquiv G).symm χ
  have hz : pointAlgHom G z = χ := (pointAlgHomEquiv G).apply_symm_apply χ
  have hzU : z ≫ ϑ.hom.hom = points.map ℝ G c z := by
    apply (pointAlgHomEquiv G).injective
    apply AlgHom.ext
    intro a
    change pointAlgHom G (z ≫ ϑ.hom.hom) a =
      pointAlgHom G (points.map ℝ G c z) a
    rw [pointAlgHom_postcomp, pointAlgHom_points_map, hz]
    change e (1 ⊗ₜ[ℝ] τ a) = star (e (1 ⊗ₜ[ℝ] a))
    simpa [σ, c] using he (1 ⊗ₜ[ℝ] a)
  have hz0 := hb z hzU
  rw [hz] at hz0
  exact hz0

set_option backward.isDefEq.respectTransparency false in
/-- If the original smooth affine real group has integral complexification,
the points of its compact real form separate its real regular functions. -/
theorem compactRealForm_separates_of_complexification_isDomain
    (G : Scheme) [G.Over (Spec R)] [IsAffine G] [GrpObj (G.asOver (Spec R))]
    [Smooth (G ↘ Spec R)]
    (ϑ : Grp.mk (G.asOver (Spec R)) ⟶ Grp.mk (G.asOver (Spec R)))
    (hϑ : ϑ ≫ ϑ = 𝟙 _)
    (hG :
      let : Algebra ℝ Γ(G, ⊤) := AlgHomPointsPresheaf.gammaAlgebra R (G.asOver (Spec R))
      IsDomain (ℂ ⊗[ℝ] Γ(G, ⊤)))
    (b : Γ(G, ⊤)) (hb : ∀ z : points ℝ G ℂ,
      z ≫ ϑ.hom.hom = points.map ℝ G Complex.conjAe.toAlgHom z →
        pointAlgHom G z b = 0) : b = 0 := by
  let A := (Γ(G, ⊤) : Type)
  let : Algebra ℝ A := AlgHomPointsPresheaf.gammaAlgebra R (G.asOver (Spec R))
  let B := ℂ ⊗[ℝ] A
  let : IsDomain B := hG
  let τ : A →ₐ[ℝ] A := AlgHomPointsPresheaf.gammaAlgHom R ϑ.hom.hom
  let c := Complex.conjAe.toAlgHom
  let σ : B →ₐ[ℝ] B := Algebra.TensorProduct.map c τ
  let F := AlgHom.equalizer σ (AlgHom.id ℝ B)
  obtain ⟨hσ, hI⟩ := twistedConjugation_properties τ (involutive_gammaAlgHom G ϑ hϑ)
  let e := AlgEquiv.ofBijective (AlgHom.liftEquiv ℝ ℂ F B F.val)
    (complexification_fixedSubalgebra_bijective σ hσ hI)
  let : Algebra.Smooth ℝ A := smooth_coordinateAlgebra G
  let : Algebra.Smooth ℂ (ℂ ⊗[ℝ] F) := Algebra.Smooth.of_equiv e.symm
  let : Algebra.Smooth ℝ F := Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat ℂ
  let χ := pointAlgHom G (1 : points ℝ G ℝ)
  have hχ (a : A) : χ (τ a) = χ a := by
    change pointAlgHom G (1 : points ℝ G ℝ) (ϑ.hom.hom.left.appTop a) = _
    rw [← pointAlgHom_postcomp G (1 : points ℝ G ℝ) ϑ.hom.hom, MonObj.one_comp]
  let ε := AlgHom.liftEquiv ℝ ℂ A ℂ (Complex.ofRealAm.comp χ)
  have hε : (ε.restrictScalars ℝ).comp σ = c.comp (ε.restrictScalars ℝ) := by
    apply Algebra.TensorProduct.ext'
    intro z a
    change ε (σ (z ⊗ₜ[ℝ] a)) = c (ε (z ⊗ₜ[ℝ] a))
    rw [show σ (z ⊗ₜ[ℝ] a) = c z ⊗ₜ[ℝ] τ a from rfl,
      AlgHom.liftEquiv_tmul, AlgHom.liftEquiv_tmul]
    change c z * (χ (τ a) : ℂ) = c (z * (χ a : ℂ))
    rw [hχ]
    simp [c]
  have hreal (x : F) : ((ε x).re : ℂ) = ε x := by
    have h := congrArg (fun k : B →ₐ[ℝ] ℂ ↦ k x) hε
    change ε (σ x) = star (ε x) at h
    rw [show σ (x : B) = x from x.property] at h
    exact Complex.conj_eq_iff_re.mp h.symm
  let realIdentity : F →ₐ[ℝ] ℝ :=
    { toFun := fun x ↦ (ε x).re
      map_one' := by simp
      map_zero' := by simp
      map_add' := by
        intro x y
        change (ε ((x : B) + (y : B))).re = _
        rw [map_add, Complex.add_re]
      map_mul' := by
        intro x y
        apply Complex.ofReal_injective
        rw [Complex.ofReal_mul, hreal x, hreal y]
        exact (hreal (x * y)).trans (map_mul ε (x : B) (y : B))
      commutes' := by
        intro r
        apply Complex.ofReal_injective
        rw [hreal (algebraMap ℝ F r)]
        exact (ε.restrictScalars ℝ).commutes r }
  refine compactRealForm_separates_of_fixedSubalgebra_realPoints G ϑ hϑ ?_ b hb
  change ∀ u : F, (∀ r : F →ₐ[ℝ] ℝ, r u = 0) → u = 0
  exact eq_zero_of_forall_realAlgHom_of_smooth (A := ↥F) realIdentity

end Langlands.RealCoveringGroups
