import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASpecialLinearRetraction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalInducingCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces

/-! # The scalar direction in spherical induction for type A -/

noncomputable section

open Matrix Representation
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialLinearCofactor

attribute [local instance 100] LieRing.ofAssociativeRing

set_option quotPrecheck false

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "M" => Matrix J J ℝ
local notation "GL" => Matrix.GeneralLinearGroup J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "u" => (SpecialLinearGroup.toGL : SL →* GL)
local notation "B" => typeAUpperTriangularSubgroup J
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "Iₗ" j => 𝓘(ℝ, ↥(specialLinearCofactorSpace j))
local notation "𝔤" => GroupLieAlgebra Iₘ GL
local notation "E" => (LieGroups.unitsLieAlgebraEquiv (A := M))
local notation "𝔰" j => GroupLieAlgebra (Iₗ j) SL
local notation "Dᵤ" j => LieGroups.homLieDifferential (I := Iₗ j) (J := Iₘ) u

local instance typeAScalarSpecialLinearRegularity (j : J) :
    LieGroup (Iₗ j) (minSmoothness ℝ 3) SL :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem exists_typeASpecialLinear_matrixDifferential (j : J) :
    ∃ D : (𝔰 j) ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl J ℝ,
      ∀ Y : 𝔰 j, E ((Dᵤ j) Y) = (D Y : M) := by
  obtain ⟨D, hD⟩ := exists_specialLinearCofactorLieEquiv_sl j
  have hu : ContMDiff (Iₗ j) Iₘ ∞ u := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact contMDiff_specialLinearCofactor_val j
  refine ⟨D, fun Y ↦ ?_⟩
  have hv : ContMDiff Iₘ Iₘ ∞ (Units.val : GL → M) := Units.contMDiff_val
  have h := mfderiv_comp_apply_of_eq (f := u) (g := Units.val) (x := (1 : SL))
    (hv.mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp)) ((u).map_one) Y
  change mfderiv (Iₗ j) Iₘ (fun s : SL ↦ s.val) (1 : SL) Y =
    mfderiv Iₘ Iₘ (Units.val : GL → M) (1 : GL) ((Dᵤ j) Y) at h
  have hv' := DFunLike.congr_fun (LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val (A := M))
    ((Dᵤ j) Y)
  exact hv'.trans
    (h.symm.trans ((mfderiv_specialLinearCofactor_val_one_apply j Y).trans (hD Y).symm))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The trace-zero projection gives a Lie algebra retraction of the
special linear inclusion differential, with scalar complement.

Blueprint: unitary_shimura.type_a_spherical_inducing_character
-/
theorem exists_typeASpecialLinear_tangent_projection (j : J) :
    ∃ t : 𝔤 →ₗ⁅ℝ⁆ (𝔰 j), (∀ Y : 𝔰 j, t ((Dᵤ j) Y) = Y) ∧
      ∀ X : 𝔤, X = (Dᵤ j) (t X) + ((E X).trace / (Fintype.card J : ℝ)) • (E).symm 1 := by
  let : Nonempty J := ⟨j⟩
  have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨D, hD⟩ := exists_typeASpecialLinear_matrixDifferential j
  let a (X : M) := X.trace / (Fintype.card J : ℝ)
  let A : M →ₗ[ℝ] M := LinearMap.id -
    (((Fintype.card J : ℝ)⁻¹ • Matrix.traceLinearMap J ℝ ℝ)).smulRight (1 : M)
  have hA (X : M) : A X = X - a X • 1 := by
    change X - ((Fintype.card J : ℝ)⁻¹ * X.trace) • 1 = _
    change _ = X - (X.trace / (Fintype.card J : ℝ)) • 1
    rw [div_eq_mul_inv, mul_comm ((Fintype.card J : ℝ)⁻¹) X.trace]
  have htrace (X : M) : (A X).trace = 0 := by
    rw [hA, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    change X.trace - (X.trace / (Fintype.card J : ℝ)) * (Fintype.card J : ℝ) = 0
    rw [div_mul_cancel₀ _ hn, sub_self]
  have hc₁ (c : ℝ) (X : M) : ⁅c • (1 : M), X⁆ = 0 := by
    change (c • (1 : M)) * X - X * (c • (1 : M)) = 0
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, sub_self]
  have hc₂ (c : ℝ) (X : M) : ⁅X, c • (1 : M)⁆ = 0 := by
    change X * (c • (1 : M)) - (c • (1 : M)) * X = 0
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, sub_self]
  let P : M →ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl J ℝ :=
    { A.codRestrict _ htrace with
      map_lie' := fun {X Y} ↦ by
        apply Subtype.ext
        change A ⁅X, Y⁆ = ⁅A X, A Y⁆
        have h : a ⁅X, Y⁆ = 0 := by
          change (X * Y - Y * X).trace / (Fintype.card J : ℝ) = 0
          rw [Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self, zero_div]
        rw [hA, hA, hA, h, zero_smul, sub_zero, sub_lie, lie_sub, lie_sub, hc₁, hc₁, hc₂]
        simp only [sub_zero] }
  let t := D.symm.toLieHom.comp (P.comp (E).toLieHom)
  refine ⟨t, ?_, ?_⟩
  · intro Y
    apply D.injective
    change D (D.symm (P (E ((Dᵤ j) Y)))) = D Y
    rw [D.apply_symm_apply, hD]
    apply Subtype.ext
    change A (D Y : M) = (D Y : M)
    rw [hA]
    have h : a (D Y : M) = 0 := by
      have htr : (D Y : M).trace = 0 := (D Y).property
      change (D Y : M).trace / (Fintype.card J : ℝ) = 0
      rw [htr, zero_div]
    rw [h, zero_smul, sub_zero]
  · intro X
    apply (E).injective
    rw [map_add, map_smul]
    change E X = E ((Dᵤ j) (t X)) + a (E X) • E ((E).symm 1)
    rw [hD, (E).apply_symm_apply]
    change E X = (D (D.symm (P (E X))) : M) + a (E X) • 1
    rw [D.apply_symm_apply]
    change E X = A (E X) + a (E X) • 1
    rw [hA, sub_add_cancel]

set_option backward.isDefEq.respectTransparency false in
/-- Every general linear tangent is a special linear tangent plus a scalar.

Blueprint: unitary_shimura.type_a_spherical_inducing_character
-/
theorem exists_typeASpecialLinear_tangent_decomposition (j : J) (X : 𝔤) :
    ∃ (Y : 𝔰 j) (c : ℝ), X = (Dᵤ j) Y + c • (E).symm 1 := by
  obtain ⟨t, _, ht⟩ := exists_typeASpecialLinear_tangent_projection j
  exact ⟨t X, _, ht X⟩

set_option backward.isDefEq.respectTransparency false in
/-- Right translation by every invertible scalar matrix acts trivially
on the spherical inducing functions at a scalar-trivial parameter.

Blueprint: unitary_shimura.type_a_spherical_inducing_character
-/
theorem typeASphericalInducingFunction_scalar
    (ν : (J → ℝ) →ₗ[ℝ] ℂ) (hν : ν 1 = 0)
    (roots : Finset ((J → ℝ) →ₗ[ℝ] ℝ)) (hroots : ∀ a ∈ roots, a 1 = 0) :
    let σ := normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
      (Representation.trivial ℂ Unit ℂ) roots ν
    ∀ (f : coindV (B).subtype σ) (g : GL) (t : ℝˣ),
      f.val (g * GeneralLinearGroup.scalar J t) = f.val g := by
  intro σ f g t
  let b : B := ⟨GeneralLinearGroup.scalar J t, Matrix.blockTriangular_diagonal _⟩
  have hb (i : J) : |((b.val : GL) : M) i i| = |(t : ℝ)| := by
    change |((GeneralLinearGroup.scalar J t : GL) : M) i i| = _
    rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  have h := normalizedInducingRepresentation_typeA_eq_one_of_diag_abs ν hν roots hroots b _ hb
  rw [← GeneralLinearGroup.scalar_commute t g]
  change f.val ((B).subtype b * g) = _
  rw [f.property b, show σ b = 1 from h, Module.End.one_apply]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- The infinitesimal right action of the scalar matrix direction is
zero on smooth spherical inducing functions at a scalar-trivial parameter.

Blueprint: unitary_shimura.type_a_spherical_inducing_character
-/
theorem rightTranslationDerivative_typeASpherical_scalar
    (ν : (J → ℝ) →ₗ[ℝ] ℂ) (hν : ν 1 = 0)
    (roots : Finset ((J → ℝ) →ₗ[ℝ] ℝ)) (hroots : ∀ a ∈ roots, a 1 = 0) :
    let σ := normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
      (Representation.trivial ℂ Unit ℂ) roots ν
    ∀ (f : coindV (B).subtype σ), ContMDiff Iₘ 𝓘(ℝ, ℂ) ∞ f.val →
      ∀ g : GL, rightTranslationDerivative Iₘ ((E).symm 1) f.val g = 0 := by
  intro σ f hf g
  let a (t : ℝ) : GL := GeneralLinearGroup.scalar J (Units.mk0 (Real.exp t) (Real.exp_ne_zero t))
  have ha (t : ℝ) : (a t : M) = Real.exp t • (1 : M) := by
    change Matrix.scalar J (Real.exp t) = _
    rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have h0 : a 0 = 1 := Units.ext (by simp [ha])
  have hs : ContMDiff 𝓘(ℝ, ℝ) Iₘ ∞ a := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    change ContMDiff 𝓘(ℝ, ℝ) Iₘ ∞ (fun t ↦ (a t : M))
    simp_rw [ha]
    exact (Real.contDiff_exp.smul contDiff_const).contMDiff
  have hderiv : mfderiv 𝓘(ℝ, ℝ) Iₘ a 0 (1 : ℝ) = (E).symm 1 := by
    have hv : ContMDiff Iₘ Iₘ ∞ (Units.val : GL → M) := Units.contMDiff_val
    have hm := mfderiv_comp_apply_of_eq (f := a) (g := Units.val) (x := (0 : ℝ))
      (hv.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)) h0 (1 : ℝ)
    have hh : HasDerivAt (fun t : ℝ ↦ Real.exp t • (1 : M)) 1 0 := by
      simpa only [Real.exp_zero, one_smul] using (Real.hasDerivAt_exp 0).smul_const (1 : M)
    have hA : (Units.val : GL → M) ∘ a = fun t : ℝ ↦ Real.exp t • (1 : M) := funext ha
    rw [hA, mfderiv_eq_fderiv, hh.hasFDerivAt.fderiv] at hm
    change (1 : ℝ) • (1 : M) =
      mfderiv Iₘ Iₘ (Units.val : GL → M) (1 : GL) (mfderiv 𝓘(ℝ, ℝ) Iₘ a 0 (1 : ℝ)) at hm
    rw [one_smul] at hm
    apply (E).injective
    change E (mfderiv 𝓘(ℝ, ℝ) Iₘ a 0 (1 : ℝ)) = E ((E).symm 1)
    rw [(E).apply_symm_apply]
    have hv' := DFunLike.congr_fun (LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val (A := M))
      (mfderiv 𝓘(ℝ, ℝ) Iₘ a 0 (1 : ℝ))
    exact hv'.trans hm.symm
  let F (x : GL) := f.val (g * x)
  have hF : ContMDiff Iₘ 𝓘(ℝ, ℂ) ∞ F := hf.comp contMDiff_mul_left
  have he := mfderiv_comp_apply_of_eq (f := a) (g := F) (x := (0 : ℝ))
    (hF.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)) h0 (1 : ℝ)
  have hconst : F ∘ a = fun _ : ℝ ↦ f.val g := by
    funext t
    exact typeASphericalInducingFunction_scalar ν hν roots hroots f g _
  rw [hconst, mfderiv_const, hderiv] at he
  exact he.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The scalar-trivial general linear action factors through the
complexification of the trace-zero projection.

Blueprint: unitary_shimura.type_a_spherical_inducing_character
-/
theorem typeASphericalDifferentiatedAction_ofProjection
    {K : Type*} [Monoid K] (i : K →* GL) (j : J)
    (ν : (J → ℝ) →ₗ[ℝ] ℂ) (hν : ν 1 = 0)
    (roots : Finset ((J → ℝ) →ₗ[ℝ] ℝ)) (hroots : ∀ a ∈ roots, a 1 = 0)
    (t : 𝔤 →ₗ⁅ℝ⁆ (𝔰 j))
    (ht : ∀ X : 𝔤, X = (Dᵤ j) (t X) + ((E X).trace / (Fintype.card J : ℝ)) • (E).symm 1) :
    let σ := normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
      (Representation.trivial ℂ Unit ℂ) roots ν
    let T : (ℂ ⊗[ℝ] GroupLieAlgebra (Iₗ j) SL) →ₗ[ℝ] (ℂ ⊗[ℝ] 𝔤) :=
      TensorProduct.map LinearMap.id
        (LieGroups.homLieDifferential (I := Iₗ j) (J := Iₘ) u).toLinearMap
    let d := differentiatedInducedAction (I := Iₘ) i (B).subtype σ
    ∀ X, d (T (complexificationLieHom t X)) = d X := by
  intro σ T d
  have hz (z : ℂ) (c : ℝ) : d (z ⊗ₜ[ℝ] (c • (E).symm 1)) = 0 := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change ((differentiatedInducedAction (I := Iₘ) i (B).subtype σ
      (z ⊗ₜ[ℝ] (c • (E).symm 1)) f).val.val g) = 0
    rw [differentiatedInducedAction_tmul_apply]
    have he := rightTranslationDerivative_typeASpherical_scalar
      ν hν roots hroots f.val f.property.1 g
    change mvfderiv Iₘ (fun y : GL ↦ f.val.val (g * y)) 1 ((E).symm 1) = 0 at he
    change z • mvfderiv Iₘ (fun y : GL ↦ f.val.val (g * y)) 1 (c • (E).symm 1) = 0
    rw [map_smul, he, smul_zero, smul_zero]
  have hPure (z : ℂ) (X : 𝔤) :
      d (T (complexificationLieHom t (z ⊗ₜ[ℝ] X))) = d (z ⊗ₜ[ℝ] X) := by
    let c := (E X).trace / (Fintype.card J : ℝ)
    have hT : T (complexificationLieHom t (z ⊗ₜ[ℝ] X)) = z ⊗ₜ[ℝ] (Dᵤ j) (t X) := by
      change T (t.toLinearMap.baseChange ℂ (z ⊗ₜ[ℝ] X)) = _
      rw [LinearMap.baseChange_tmul]
      dsimp only [T]
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      rfl
    have hX : X = (Dᵤ j) (t X) + c • (E).symm 1 := ht X
    calc
      _ = d (z ⊗ₜ[ℝ] ((Dᵤ j) (t X) + c • (E).symm 1)) := by
        rw [hT, TensorProduct.tmul_add, map_add, hz, add_zero]
      _ = _ := congrArg (fun Y ↦ d (z ⊗ₜ[ℝ] Y)) hX.symm
  intro X
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add X Y hX hY => simp only [map_add, hX, hY]
  | tmul z X => exact hPure z X

set_option backward.isDefEq.respectTransparency false in
/-- On the spherical principal series with scalar-trivial parameter, the
general and special linear complexified Lie actions have the same image.

Blueprint: unitary_shimura.type_a_spherical_inducing_character
-/
theorem range_typeASphericalDifferentiatedAction_comp
    {K : Type*} [Monoid K] (i : K →* GL) (j : J)
    (ν : (J → ℝ) →ₗ[ℝ] ℂ) (hν : ν 1 = 0)
    (roots : Finset ((J → ℝ) →ₗ[ℝ] ℝ)) (hroots : ∀ a ∈ roots, a 1 = 0) :
    let σ := normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
      (Representation.trivial ℂ Unit ℂ) roots ν
    let T : (ℂ ⊗[ℝ] GroupLieAlgebra (Iₗ j) SL) →ₗ[ℝ] (ℂ ⊗[ℝ] 𝔤) :=
      TensorProduct.map LinearMap.id
        (LieGroups.homLieDifferential (I := Iₗ j) (J := Iₘ) u).toLinearMap
    let d := differentiatedInducedAction (I := Iₘ) i (B).subtype σ
    Set.range (fun Y ↦ d (T Y)) = Set.range d := by
  intro σ T d
  obtain ⟨t, _, ht⟩ := exists_typeASpecialLinear_tangent_projection j
  apply Set.Subset.antisymm
  · rintro _ ⟨Y, rfl⟩
    exact ⟨T Y, rfl⟩
  · rintro _ ⟨X, rfl⟩
    exact ⟨complexificationLieHom t X,
      typeASphericalDifferentiatedAction_ofProjection i j ν hν roots hroots t ht X⟩

end Langlands.RealCoveringGroups
