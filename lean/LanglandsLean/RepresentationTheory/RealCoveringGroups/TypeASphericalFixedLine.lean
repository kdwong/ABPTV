import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATriangularOrthogonalFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATriangularOrthogonalIntersection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCompactMultiplicity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The spherical line in the general linear principal series -/

noncomputable section

open Matrix Representation
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup BigOperators

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "M" => Matrix J J ℝ
local notation "GL" => Matrix.GeneralLinearGroup J ℝ
local notation "B" => typeAUpperTriangularSubgroup J
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "H" => (GeneralLinearGroup.det.comp (K).subtype).ker
local notation "Iₘ" => 𝓘(ℝ, M)

set_option backward.isDefEq.respectTransparency false in
private theorem typeATriangularOrthogonal_diag_abs (b : B) (hb : (b : GL) ∈ K) (i : J) :
    |(b.val.val : M) i i| = 1 := by
  have hsq := ((mem_typeATriangularOrthogonalInf_iff b.val).mp ⟨b.property, hb⟩).2 i
  rcases mul_self_eq_one_iff.mp hsq with h₁ | h₂
  · rw [h₁, abs_one]
  · rw [h₂, abs_neg, abs_one]

set_option backward.isDefEq.respectTransparency false in
private theorem contMDiff_typeASphericalScalar (b : GL → GL) (hb : ∀ g, b g ∈ B)
    (hsm : ContMDiff Iₘ Iₘ ∞ b) (ξ : (J → ℝ) →ₗ[ℝ] ℂ) :
    ContMDiff Iₘ 𝓘(ℝ, ℂ) ∞
      (fun g : GL ↦ Complex.exp (ξ (typeAUpperTriangularLog (⟨b g, hb g⟩ : B)).toAdd)) := by
  let L := ξ.toContinuousLinearMap
  have hlog : ContMDiff Iₘ 𝓘(ℝ, J → ℝ) ∞
      (fun g : GL ↦ (typeAUpperTriangularLog (⟨b g, hb g⟩ : B)).toAdd) := by
    apply contMDiff_pi_space.mpr
    intro i
    let e : M →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i i).toContinuousLinearMap
    have he : ContMDiff Iₘ 𝓘(ℝ, ℝ) ∞ (fun g : GL ↦ e ((b g : GL) : M)) :=
      e.contDiff.contMDiff.comp (Units.contMDiff_val.comp hsm)
    intro g
    have hDet := GeneralLinearGroup.det_ne_zero (b g)
    have hUp : (b g : M).IsUpperTriangular := hb g
    rw [Matrix.det_of_isUpperTriangular hUp] at hDet
    have hn : (b g : M) i i ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hDet) i (Finset.mem_univ i)
    exact (Real.contDiffAt_log.mpr hn).contMDiffAt.comp g (he g)
  have hexp : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Complex.exp :=
    (Complex.contDiff_exp (𝕜 := ℝ)).contMDiff
  exact hexp.comp (L.contDiff.contMDiff.comp hlog)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Evaluation at the identity identifies the special orthogonal fixed space
with the complex line. Its normalized vector is orthogonal-group fixed.

Blueprint: unitary_shimura.type_a_triangular_orthogonal_factors
-/
theorem exists_typeASphericalFixedLine (j : J)
    (ν : (J → ℝ) →ₗ[ℝ] ℂ) (roots : Finset ((J → ℝ) →ₗ[ℝ] ℝ)) :
    let σ := normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
      (Representation.trivial ℂ Unit ℂ) roots ν
    let F := smoothFiniteCoinducedSubrepresentation Iₘ (K).subtype (B).subtype σ
    ∃ w : F.toSubmodule, (∀ k : K, F.toRepresentation k w = w) ∧
      w.val.val 1 = 1 ∧
      Module.finrank ℂ (Representation.invariants (k := ℂ) (G := H) (V := F.toSubmodule)
        (F.toRepresentation.comp (H).subtype)) = 1 := by
  dsimp only
  let σ := normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
    (Representation.trivial ℂ Unit ℂ) roots ν
  let ρ := (coind (B).subtype σ).comp (K).subtype
  let F := smoothFiniteCoinducedSubrepresentation Iₘ (K).subtype (B).subtype σ
  obtain ⟨b, k, hbsm, _, hfac⟩ := exists_typeATriangularOrthogonalFactors (J := J)
  let b' (g : GL) : B := ⟨b g, (hfac g).1⟩
  let k' (g : GL) : K := ⟨k g, (hfac g).2.1⟩
  have hBK (g : GL) : (b' g : GL) * (k' g : GL) = g := (hfac g).2.2
  let C := (B).comap (K).subtype
  let r := (K).subtype.subgroupComap B
  let f₀ : coindV C.subtype (σ.comp r) := ⟨fun _ ↦ 1, fun x _ ↦ by
    have hx := typeAUpperTriangularLog_eq_const_of_diag_abs (r x) 1
      (typeATriangularOrthogonal_diag_abs (r x) x.val.property)
    rw [Real.log_one, zero_smul] at hx
    change (1 : ℂ) = Complex.exp
      ((ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ a ∈ roots, a))
        (typeAUpperTriangularLog (r x)).toAdd) • (1 : ℂ)
    rw [hx, map_zero, Complex.exp_zero, one_smul]⟩
  let f := extendCoinduced B K σ b' k' hBK f₀
  have hfK (u : K) : f.val (u : GL) = 1 := by
    have he := restrictCoinduced_extendCoinduced B K σ b' k' hBK f₀
    exact congrArg (fun v : coindV C.subtype (σ.comp r) ↦ v.val u) he
  have hfix (u : K) : ρ u f = f := by
    apply Subtype.ext
    funext g
    change f.val (g * (u : GL)) = f.val g
    calc
      _ = f.val ((b' g : GL) * ((k' g * u : K) : GL)) := by
        rw [Subgroup.coe_mul, ← mul_assoc, hBK]
      _ = σ (b' g) 1 := (f.property (b' g) (k' g * u : K)).trans
        (congrArg (σ (b' g)) (hfK (k' g * u)))
      _ = _ := by
        have he := f.property (b' g) (k' g : GL)
        rw [show (B).subtype (b' g) * (k' g : GL) = g from hBK g, hfK] at he
        exact he.symm
  let ξ := ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ a ∈ roots, a)
  have hfval : f.val = fun g ↦ Complex.exp (ξ (typeAUpperTriangularLog (b' g)).toAdd) := by
    funext g
    change σ (b' g) 1 = _
    simp [σ, ξ, normalizedInducingRepresentation]
  have hfsm : ContMDiff Iₘ 𝓘(ℝ, ℂ) ∞ f.val := by
    rw [hfval]
    exact contMDiff_typeASphericalScalar b (fun g ↦ (hfac g).1) hbsm ξ
  let W : Subrepresentation ρ :=
    { toSubmodule := ℂ ∙ f
      apply_mem_toSubmodule := fun u v hv ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
        rw [map_smul, hfix]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f) }
  have hfFinite : f ∈ kFiniteVectors ρ :=
    ⟨W, Submodule.mem_span_singleton_self f,
      Module.Finite.span_of_finite ℂ (Set.finite_singleton f)⟩
  let w : F.toSubmodule := ⟨f, hfsm, hfFinite⟩
  have hw (u : K) : F.toRepresentation u w = w := Subtype.ext (hfix u)
  have hw₁ : w.val.val 1 = 1 := hfK 1
  have hBH (g : GL) : ∃ b : B, ∃ h : H, (b : GL) * (h.val : GL) = g := by
    obtain ⟨d, hd, _, he⟩ := exists_typeASpecialLinearRetraction_diagonal_factor j (k g)
    let s := typeASpecialLinearRetraction j (k g)
    let x : K := ⟨SpecialLinearGroup.toGL s,
      (mem_typeAGeneralLinearOrthogonalSubgroup _).mpr
        (Matrix.mem_specialOrthogonalGroup_iff.mp (typeASpecialLinearRetraction_mem_specialOrthogonal
          j (k g) ((mem_typeAGeneralLinearOrthogonalSubgroup _).mp ((hfac g).2.1)))).1⟩
    let h : H := ⟨x, SpecialLinearGroup.coeToGL_det s⟩
    let d' : B := ⟨d, fun _ _ h ↦ hd (ne_of_gt h)⟩
    refine ⟨b' g * d', h, ?_⟩
    change ((b' g : GL) * d) * SpecialLinearGroup.toGL s = g
    rw [mul_assoc, he]
    exact hBK g
  let A := Representation.invariants (k := ℂ) (G := H) (V := F.toSubmodule)
    (F.toRepresentation.comp (H).subtype)
  let ev : A →ₗ[ℂ] ℂ := (LinearMap.proj (1 : GL)).comp
    ((coindV (B).subtype σ).subtype.comp (F.toSubmodule.subtype.comp A.subtype))
  have hi : Function.Injective ev :=
    injective_eval_one_invariants_coind_subrepresentation (K).subtype B σ F H hBH
  let wH : A := ⟨w, fun h ↦ hw h.val⟩
  have hev : ev wH = 1 := hw₁
  have hs : Function.Surjective ev := fun c ↦ ⟨c • wH, by rw [map_smul, hev, smul_eq_mul, mul_one]⟩
  refine ⟨w, hw, hw₁, ?_⟩
  simpa only [Module.finrank_self] using (LinearEquiv.ofBijective ev ⟨hi, hs⟩).finrank_eq

set_option backward.isDefEq.respectTransparency false in
/-- The spherical fixed line for the orthogonal action is one-dimensional.

Blueprint: unitary_shimura.type_a_triangular_orthogonal_factors
-/
theorem finrank_typeASphericalOrthogonalInvariants (j : J)
    (ν : (J → ℝ) →ₗ[ℝ] ℂ) (roots : Finset ((J → ℝ) →ₗ[ℝ] ℝ)) :
    let σ := normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
      (Representation.trivial ℂ Unit ℂ) roots ν
    let F := smoothFiniteCoinducedSubrepresentation Iₘ (K).subtype (B).subtype σ
    Module.finrank ℂ (Representation.invariants (k := ℂ) (G := K) (V := F.toSubmodule)
      F.toRepresentation) = 1 := by
  intro σ F
  obtain ⟨w, hw, hval, hdim⟩ := exists_typeASphericalFixedLine j ν roots
  let : AddCommGroup F.toSubmodule := Submodule.addCommGroup (R := ℂ) F.toSubmodule
  let A := Representation.invariants (k := ℂ) (G := K) (V := F.toSubmodule) F.toRepresentation
  let A₀ := Representation.invariants (k := ℂ) (G := H) (V := F.toSubmodule)
    (F.toRepresentation.comp (H).subtype)
  let : AddCommGroup A := Submodule.addCommGroup (R := ℂ) («M» := F.toSubmodule) A
  let : AddCommGroup A₀ := Submodule.addCommGroup (R := ℂ) («M» := F.toSubmodule) A₀
  let wK : A := ⟨w, hw⟩
  let wH : A₀ := ⟨w, fun k ↦ hw k.val⟩
  have hne : (w : F.toSubmodule) ≠ 0 := by
    intro h
    have hh := congrArg (fun f : F.toSubmodule ↦ f.val.val (1 : GL)) h
    change w.val.val 1 = 0 at hh
    exact one_ne_zero (hval.symm.trans hh)
  have hK : wK ≠ 0 := fun h ↦ hne (congrArg Subtype.val h)
  have hH : wH ≠ 0 := fun h ↦ hne (congrArg Subtype.val h)
  apply (finrank_eq_one_iff_of_nonzero' wK hK).mpr
  intro a
  let a₀ : A₀ := ⟨a.val, fun h ↦ a.property h.val⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' wH hH).mp hdim a₀
  exact ⟨c, Subtype.ext (congrArg (fun a : A₀ ↦ a.val) hc)⟩

end Langlands.RealCoveringGroups
