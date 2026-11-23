import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraProjectionInjectivity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HomogeneousChevalleyLifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanWeyl
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Evaluation of infinitesimal characters on a complex Cartan -/

noncomputable section

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
private theorem exists_character_extension
    {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (hf : Function.Injective f) (hint : f.toRingHom.IsIntegral)
    (χ : A →ₐ[ℂ] ℂ) : ∃ ψ : B →ₐ[ℂ] ℂ, ψ.comp f = χ := by
  let P := RingHom.ker χ.toRingHom
  have hχ : Function.Surjective χ := fun c ↦ ⟨algebraMap ℂ A c, χ.commutes c⟩
  let : P.IsMaximal := RingHom.ker_isMaximal_of_surjective χ.toRingHom hχ
  let : Algebra A B := f.toRingHom.toAlgebra
  let : Algebra.IsIntegral A B := ⟨hint⟩
  have hker : RingHom.ker (algebraMap A B) ≤ P := by
    change RingHom.ker f.toRingHom ≤ P
    rw [(RingHom.injective_iff_ker_eq_bot f.toRingHom).mp hf]
    exact bot_le
  obtain ⟨Q, hQ, hPQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral P hker
  let : Q.IsMaximal := hQ
  let C := B ⧸ Q
  let q : B →ₐ[ℂ] C := Ideal.Quotient.mkₐ ℂ Q
  have hc : q.toRingHom.comp f.toRingHom = (algebraMap ℂ C).comp χ.toRingHom := by
    ext a
    change q (f a) = algebraMap ℂ C (χ a)
    have ha : a - algebraMap ℂ A (χ a) ∈ P := by
      apply RingHom.mem_ker.mpr
      change χ (a - algebraMap ℂ A (χ a)) = 0
      simp only [map_sub, χ.commutes, Algebra.algebraMap_self_apply, sub_self]
    have hb : f (a - algebraMap ℂ A (χ a)) ∈ Q := by
      have h := hPQ.symm ▸ ha
      exact h
    have hz : q (f (a - algebraMap ℂ A (χ a))) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
    rw [map_sub, f.commutes, map_sub, q.commutes, sub_eq_zero] at hz
    exact hz
  let : Algebra.IsIntegral ℂ C := ⟨by
    intro c
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨p, hp, hpb⟩ := hint b
    change p.eval₂ f.toRingHom b = 0 at hpb
    refine ⟨p.map χ.toRingHom, hp.map _, ?_⟩
    change (p.map χ.toRingHom).eval₂ (algebraMap ℂ C) (q b) = 0
    rw [Polynomial.eval₂_map, ← hc]
    exact (Polynomial.hom_eval₂ p f.toRingHom q.toRingHom b).symm.trans (by rw [hpb, map_zero])⟩
  let e : ℂ ≃ₐ[ℂ] C := AlgEquiv.ofBijective (Algebra.ofId ℂ C)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ))
  refine ⟨e.symm.toAlgHom.comp q, ?_⟩
  ext a
  apply e.injective
  change e (e.symm (q (f a))) = e (χ a)
  rw [e.apply_symm_apply]
  exact DFunLike.congr_fun hc a

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Every complex central character is evaluation of the opposite
Harish-Chandra projection at a complex Cartan weight. -/
theorem exists_cartan_evaluation_of_infinitesimalCharacter
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (pHC : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ h)
    (hpHC : ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g),
      (z : UniversalEnvelopingAlgebra ℂ g) -
        TauCeti.UniversalEnvelopingAlgebra.map ℂ h.incl (pHC z) ∈
        Submodule.span ℂ {u | ∃ (X : positiveRootSubalgebra h H)
          (v : UniversalEnvelopingAlgebra ℂ g),
          u = UniversalEnvelopingAlgebra.ι ℂ (X : g) * v})
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ) :
    ∃ η : h →ₗ⁅ℂ⁆ ℂ, (UniversalEnvelopingAlgebra.lift ℂ η).comp pHC = χ := by
  let A := Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)
  let B := UniversalEnvelopingAlgebra ℂ h
  let : CommRing B :=
    { (inferInstance : Ring B) with
      mul_comm := fun x y ↦ abelian_enveloping_eq_of_evaluations (x * y) (y * x)
        (fun η ↦ by simp only [map_mul, mul_comm]) }
  obtain ⟨T, σ, _, _, hrange, _⟩ := opposite_harishChandra_surjective h H hreg pHC hpHC
  let f : A →ₐ[ℂ] B := T.toAlgHom.comp pHC
  let : Algebra A B := f.toRingHom.toAlgebra
  let W := (IsKilling.rootSystem h).weylGroup
  let : MulSemiringAction (B ≃ₐ[ℂ] B) B := AlgEquiv.applyMulSemiringAction
  let : MulSemiringAction W B := MulSemiringAction.compHom B σ
  let : Algebra.IsInvariant A B W := ⟨by
    intro b hb
    change b ∈ f.range
    rw [hrange, Algebra.mem_iInf]
    intro w
    exact hb w⟩
  let : Finite W := RootPairing.finite_weylGroup (IsKilling.rootSystem h)
  have hint : f.toRingHom.IsIntegral := (Algebra.IsInvariant.isIntegral A B W).1
  obtain ⟨ψ, hψ⟩ := exists_character_extension f (T.injective.comp
    (opposite_harishChandra_projection_injective h H hreg pHC hpHC)) hint χ
  let F := ψ.comp T.toAlgHom
  let η := F.toLieHom.comp (UniversalEnvelopingAlgebra.ι ℂ)
  have hF : UniversalEnvelopingAlgebra.lift ℂ η = F := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    exact UniversalEnvelopingAlgebra.lift_ι_apply ℂ η X
  exact ⟨η, hF.symm ▸ (show F.comp pHC = χ from hψ)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on the complexified Cartan gives a normalized inducing
parameter after subtraction of the normalization shift. -/
theorem exists_normalizedParameter_of_infinitesimalCharacter
    {L A : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [IsKilling ℂ (ℂ ⊗[ℝ] L)] [AddCommGroup A] [Module ℝ A]
    (b : LieSubalgebra ℝ L) [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
    (eA : b ≃ₗ[ℝ] A) (ρ : A →ₗ[ℝ] ℂ)
    (H : complexifiedLieSubalgebra b)
    (hreg : ∀ α : (complexifiedLieSubalgebra b).root, (α.1 H).re ≠ 0)
    (pHC : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (complexifiedLieSubalgebra b))
    (hpHC : ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)),
      (z : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)) -
        TauCeti.UniversalEnvelopingAlgebra.map ℂ (complexifiedLieSubalgebra b).incl (pHC z) ∈
        Submodule.span ℂ {u | ∃ (X : positiveRootSubalgebra (complexifiedLieSubalgebra b) H)
          (v : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)),
          u = UniversalEnvelopingAlgebra.ι ℂ (X : ℂ ⊗[ℝ] L) * v})
    (η : (A →ₗ[ℝ] ℂ) → (complexifiedLieSubalgebra b →ₗ⁅ℂ⁆ ℂ))
    (hη : ∀ (ν : A →ₗ[ℝ] ℂ) (X : b) (Z : complexifiedLieSubalgebra b),
      (Z : ℂ ⊗[ℝ] L) = 1 ⊗ₜ[ℝ] (X : L) → η ν Z = (ν + ρ) (eA X)) :
    Function.Surjective (fun ν ↦ (UniversalEnvelopingAlgebra.lift ℂ (η ν)).comp pHC) := by
  intro χ
  obtain ⟨ξ, hξ⟩ := exists_cartan_evaluation_of_infinitesimalCharacter
    (complexifiedLieSubalgebra b) H hreg pHC hpHC χ
  let F := complexifiedCartanParameterRestriction b eA
  let ν := F ξ.toLinearMap - ρ
  have hF : F (η ν).toLinearMap = ν + ρ := by
    ext x
    let X := eA.symm x
    let Z := realTensorCartanInclusion b X
    change η ν Z = (ν + ρ) x
    rw [hη ν X Z (realTensorCartanInclusion_coe b X)]
    exact congrArg (ν + ρ) (eA.apply_symm_apply x)
  have hEq : (η ν).toLinearMap = ξ.toLinearMap :=
    (complexifiedCartanParameterRestriction_injective b eA) (hF.trans (sub_add_cancel _ _))
  have hEq' : η ν = ξ := LieHom.ext fun Z ↦ DFunLike.congr_fun hEq Z
  refine ⟨ν, ?_⟩
  change (UniversalEnvelopingAlgebra.lift ℂ (η ν)).comp pHC = χ
  rwa [hEq']

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_cartan_evaluation_of_infinitesimalCharacter
#print axioms Langlands.RealCoveringGroups.exists_normalizedParameter_of_infinitesimalCharacter
