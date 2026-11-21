import LanglandsLean.RepresentationTheory.RealCoveringGroups.AdjointHarishChandraTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexPositiveRootSpaces
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OneSidedHarishChandraProjection

/-! # The adjoint infinitesimal character in the opposite split chamber -/

noncomputable section

open LieAlgebra LieModule UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private theorem complexificationConjugation_mem_baseChange
    (S : Submodule ℝ L) {x : ℂ ⊗[ℝ] L} (hx : x ∈ S.baseChange ℂ) :
    complexificationConjugation L x ∈ S.baseChange ℂ := by
  rw [Submodule.baseChange_eq_span] at hx ⊢
  refine Submodule.span_induction (p := fun z _ ↦ complexificationConjugation L z ∈
    Submodule.span ℂ (S.map (TensorProduct.mk ℝ ℂ L 1) : Set (ℂ ⊗[ℝ] L)))
    ?_ ?_ ?_ ?_ hx
  · rintro z ⟨y, hy, rfl⟩
    change complexificationConjugation L (1 ⊗ₜ[ℝ] y) ∈ _
    rw [complexificationConjugation_tmul, map_one (starRingEnd ℂ)]
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [complexificationConjugation_smul]
    exact Submodule.smul_mem _ _ hx

private def complexCartanScalarExtensionEquiv (a : LieSubalgebra ℝ L) :
    (ℂ ⊗[ℝ] a) ≃ₗ⁅ℂ⁆ complexifiedLieSubalgebra a := by
  let f := complexificationLieHom a.incl
  have hleft := a.incl.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let s := hleft.choose
  have hs : s.comp a.incl.toLinearMap = LinearMap.id := hleft.choose_spec
  have hid (x : ℂ ⊗[ℝ] a) : s.baseChange ℂ (f x) = x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c x =>
        change s.baseChange ℂ (a.incl.toLinearMap.baseChange ℂ (c ⊗ₜ[ℝ] x)) = _
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
        exact congrArg (fun y : a ↦ c ⊗ₜ[ℝ] y) (DFunLike.congr_fun hs x)
    | add x y hx hy => simp only [map_add, hx, hy]
  exact LieEquiv.ofInjective f (fun x y h ↦ (hid x).symm.trans ((congrArg (s.baseChange ℂ) h).trans (hid y)))

variable [FiniteDimensional ℝ L] [IsKilling ℝ L]
  (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

local instance adjointComplexCartan : (complexifiedLieSubalgebra a).IsCartanSubalgebra :=
  isCartanSubalgebra_complexifiedLieSubalgebra a

local instance adjointComplexKilling : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification

local notation "𝔤" => ℂ ⊗[ℝ] L
local notation "U" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L))
local notation "hC" => complexifiedLieSubalgebra a
local notation "Uh" => UniversalEnvelopingAlgebra ℂ (complexifiedLieSubalgebra a)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The adjoint of the actual one-sided Harish-Chandra character
is evaluated in the opposite split chamber. On the real Cartan,
its evaluating weight is the negative conjugate of the original
evaluating weight.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
theorem adjointInfinitesimalCharacter_opposite_split_chamber
    (H : a) (hreg : ∀ α : a.root, α.1 H ≠ 0)
    (HC : hC) (hHC : (HC : 𝔤) = 1 ⊗ₜ[ℝ] (H : L))
    (p : Z →ₐ[ℂ] Uh)
    (hp : ∀ z : Z, (z : U) -
      TauCeti.UniversalEnvelopingAlgebra.map ℂ (hC).incl (p z) ∈
        Submodule.span ℂ {u : U | ∃ (X : positiveRootSubalgebra (hC) HC) (v : U),
          u = ι ℂ (X : 𝔤) * v})
    (χ : hC →ₗ⁅ℂ⁆ ℂ) :
    ∃ (q : Z →ₐ[ℂ] Uh) (ψ : hC →ₗ⁅ℂ⁆ ℂ),
      (∀ z : Z, (z : U) - TauCeti.UniversalEnvelopingAlgebra.map ℂ (hC).incl (q z) ∈
        Submodule.span ℂ {u : U | ∃ (X : positiveRootSubalgebra (hC) (-HC)) (v : U),
          u = ι ℂ (X : 𝔤) * v}) ∧
      (∀ (X : a) (Y : hC), (Y : 𝔤) = 1 ⊗ₜ[ℝ] (X : L) →
        ψ Y = -conj (χ Y)) ∧
      adjointInfinitesimalCharacter L ((UniversalEnvelopingAlgebra.lift ℂ χ).comp p) =
        (UniversalEnvelopingAlgebra.lift ℂ ψ).comp q := by
  let e := complexCartanScalarExtensionEquiv a
  let E := TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ e
  let j := TauCeti.UniversalEnvelopingAlgebra.map ℂ (hC).incl
  let F := TauCeti.UniversalEnvelopingAlgebra.map ℂ (complexificationLieHom a.incl)
  have hF : j.comp E.toAlgHom = F := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change j (E (ι ℂ X)) = F (ι ℂ X)
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι]
    change TauCeti.UniversalEnvelopingAlgebra.map ℂ (hC).incl (ι ℂ (e X)) =
      TauCeti.UniversalEnvelopingAlgebra.map ℂ (complexificationLieHom a.incl) (ι ℂ X)
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, TauCeti.UniversalEnvelopingAlgebra.map_ι]
    rfl
  have hFE (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] a)) : F u = j (E u) :=
    (DFunLike.congr_fun hF u).symm
  let p₀ := E.symm.toAlgHom.comp p
  have hp₀ (z : Z) : (z : U) - F (p₀ z) ∈
      Submodule.span ℂ {u : U | ∃ (X : positiveRootSubalgebra (hC) HC) (v : U),
        u = ι ℂ (X : 𝔤) * v} := by
    rw [hFE]
    change (z : U) - j (E (E.symm (p z))) ∈ _
    rw [E.apply_symm_apply]
    exact hp z
  have hn (x : 𝔤) (hx : x ∈ positiveRootSubalgebra (hC) HC) :
      complexificationConjugation L x ∈ positiveRootSubalgebra (hC) HC := by
    have he := positiveRootSubalgebra_complexified_eq_baseChange a H HC hHC
    change x ∈ (positiveRootSubalgebra (hC) HC).toSubmodule at hx
    change complexificationConjugation L x ∈ (positiveRootSubalgebra (hC) HC).toSubmodule
    rw [he] at hx ⊢
    exact complexificationConjugation_mem_baseChange _ hx
  let qAdj := E.toAlgHom.comp (adjointEnvelopingProjection a L p₀)
  have hqAdj (z : Z) : (z : U) - j (qAdj z) ∈
      Submodule.span ℂ {u : U | ∃ (X : positiveRootSubalgebra (hC) HC) (v : U),
        u = v * ι ℂ (X : 𝔤)} := by
    have h := adjointEnvelopingProjection_right_congruence a L a.incl
      (positiveRootSubalgebra (hC) HC) hn p₀ hp₀ z
    change (z : U) - F (adjointEnvelopingProjection a L p₀ z) ∈ _ at h
    rw [hFE] at h
    exact h
  have hregC : ∀ α : (hC).root, (α.1 HC).re ≠ 0 :=
    complexified_cartan_root_regular_of_real a H HC hHC hreg
  have hregNeg : ∀ α : (hC).root, (α.1 (-HC)).re ≠ 0 := by
    intro α
    rw [map_neg, Complex.neg_re]
    exact neg_ne_zero.mpr (hregC α)
  obtain ⟨q, hq, _⟩ := existsUnique_opposite_harishChandra_projection_positive (hC) (-HC) hregNeg
  obtain ⟨r, _, huniq⟩ := existsUnique_opposite_harishChandra_projection (hC) (-HC) hregNeg
  have hEq : qAdj = q := by
    refine (huniq qAdj (fun z ↦ ?_)).trans
      (huniq q (fun z ↦ Submodule.mem_sup_left (hq z))).symm
    apply Submodule.mem_sup_right
    change (z : U) - j (qAdj z) ∈
      Submodule.span ℂ {u : U | ∃ (X : positiveRootSubalgebra hC (-(-HC))) (v : U),
        u = v * ι ℂ (X : 𝔤)}
    rw [neg_neg]
    exact hqAdj z
  let ψ₀ := adjointCartanLieCharacter a (χ.comp e.toLieHom)
  let ψ := ψ₀.comp e.symm.toLieHom
  have hψ (X : a) (Y : hC) (hY : (Y : 𝔤) = 1 ⊗ₜ[ℝ] (X : L)) :
      ψ Y = -conj (χ Y) := by
    have he : e (1 ⊗ₜ[ℝ] X) = Y := by
      apply Subtype.ext
      exact hY.symm
    rw [← he]
    change ψ₀ (e.symm (e (1 ⊗ₜ[ℝ] X))) = _
    rw [e.symm_apply_apply]
    exact adjointCartanLieCharacter_one_tmul a (χ.comp e.toLieHom) X
  have hEval (ξ : hC →ₗ⁅ℂ⁆ ℂ) :
      (UniversalEnvelopingAlgebra.lift ℂ ξ).comp E.toAlgHom =
        UniversalEnvelopingAlgebra.lift ℂ (ξ.comp e.toLieHom) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change UniversalEnvelopingAlgebra.lift ℂ ξ (E (ι ℂ X)) =
      UniversalEnvelopingAlgebra.lift ℂ (ξ.comp e.toLieHom) (ι ℂ X)
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι,
      UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have hχ₀ : (UniversalEnvelopingAlgebra.lift ℂ (χ.comp e.toLieHom)).comp p₀ =
      (UniversalEnvelopingAlgebra.lift ℂ χ).comp p := by
    rw [← hEval χ, AlgHom.comp_assoc]
    ext z
    change UniversalEnvelopingAlgebra.lift ℂ χ (E (E.symm (p z))) = _
    rw [E.apply_symm_apply]
    rfl
  have hψ₀ : ψ.comp e.toLieHom = ψ₀ := by
    apply LieHom.ext
    intro X
    change ψ₀ (e.symm (e X)) = ψ₀ X
    rw [e.symm_apply_apply]
  refine ⟨q, ψ, hq, hψ, ?_⟩
  rw [← hχ₀, adjointInfinitesimalCharacter_eq_lift_adjointProjection, ← hEq]
  change (UniversalEnvelopingAlgebra.lift ℂ ψ₀).comp
      (adjointEnvelopingProjection a L p₀) =
    (UniversalEnvelopingAlgebra.lift ℂ ψ).comp
      (E.toAlgHom.comp (adjointEnvelopingProjection a L p₀))
  rw [← AlgHom.comp_assoc, hEval ψ, hψ₀]

end Langlands.RealCoveringGroups
