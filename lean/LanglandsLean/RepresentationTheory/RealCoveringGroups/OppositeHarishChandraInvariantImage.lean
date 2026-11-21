import LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeHarishChandraWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingTranslation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacterOrbitSeparation
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

/-!
# The Weyl-invariant image of the shifted opposite projection

Cartan evaluations separate elements of the Cartan enveloping algebra.
Consequently Weyl invariance of evaluations gives Weyl invariance of
the translated central image in the algebra itself.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open Function Module LieAlgebra LieModule
open scoped Classical

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

section Abelian

variable {l : Type*} [LieRing l] [LieAlgebra ℂ l] [IsLieAbelian l]

private def abelianLieCharacter (ν : Dual ℂ l) : l →ₗ⁅ℂ⁆ ℂ :=
  { ν with
    map_lie' := by
      intro X Y
      change ν ⁅X, Y⁆ = ⁅ν X, ν Y⁆
      rw [LieModule.IsTrivial.trivial, map_zero]
      exact (sub_eq_zero.mpr (mul_comm _ _)).symm }

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-- Ordinary enveloping evaluations separate the elements of the
enveloping algebra of a complex abelian Lie algebra. -/
theorem abelian_enveloping_eq_of_evaluations (u v : U l)
    (h : ∀ χ : l →ₗ⁅ℂ⁆ ℂ,
      UniversalEnvelopingAlgebra.lift ℂ χ u = UniversalEnvelopingAlgebra.lift ℂ χ v) :
    u = v := by
  classical
  let I := Module.Free.ChooseBasisIndex ℂ l
  let b : Basis I ℂ l := Module.Free.chooseBasis ℂ l
  let _ : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  apply b.pbwEquiv.injective
  apply MvPolynomial.funext
  intro x
  let χ := abelianLieCharacter (b.constr ℂ x)
  let E := UniversalEnvelopingAlgebra.lift ℂ χ
  have he : (MvPolynomial.aeval x : MvPolynomial I ℂ →ₐ[ℂ] ℂ).toLinearMap.comp
      b.pbwEquiv.toLinearMap = E.toLinearMap := by
    have hword (word : List I) (hw : word.Pairwise (· ≤ ·)) :
        MvPolynomial.eval x (b.pbwEval
          (TauCeti.UniversalEnvelopingAlgebra.pbwMonomial ℂ l b word)) =
          E (TauCeti.UniversalEnvelopingAlgebra.pbwMonomial ℂ l b word) := by
      induction word with
      | nil => simp [TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_nil]
      | cons i word ih =>
          obtain ⟨hle, htail⟩ := List.pairwise_cons.mp hw
          rw [TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_cons, b.pbwEval_ι_mul,
            b.pbwEval_pbwMonomial htail,
            b.pbwPolynomialRep_basis_monomial_of_le 1 (fun j hj ↦ hle j (by simpa using hj)),
            map_mul E]
          have hi : E (ι (b i)) = x i := by
            rw [UniversalEnvelopingAlgebra.lift_ι_apply]
            exact b.constr_basis ℂ x i
          rw [hi, ← ih htail, b.pbwEval_pbwMonomial htail, map_mul, MvPolynomial.eval_X]
    apply b.pbwBasis.ext
    intro m
    change MvPolynomial.eval x (b.pbwEval (b.pbwBasis m)) = E (b.pbwBasis m)
    rw [b.pbwBasis_apply]
    exact hword _ (Multiset.pairwise_sort _ _)
  exact (LinearMap.congr_fun he u).trans ((h χ).trans (LinearMap.congr_fun he v).symm)

end Abelian

section Cartan

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ev" => fun ν : Dual ℂ h ↦ UniversalEnvelopingAlgebra.lift ℂ (abelianLieCharacter ν)

private theorem exists_cartan_enveloping_weyl_action :
    let P := IsKilling.rootSystem h
    ∃ σ : P.weylGroup →* (U h ≃ₐ[ℂ] U h),
      (∀ (w : P.weylGroup) (X : h),
        σ w (ι X) = ι (RootPairing.Equiv.coweightEquiv P P (w⁻¹ : P.weylGroup).1 X)) ∧
      ∀ (w : P.weylGroup) (ν : Dual ℂ h),
        (ev ν).comp (σ w).toAlgHom = ev (RootPairing.Equiv.weightEquiv P P
          (w⁻¹ : P.weylGroup).1 ν) := by
  intro P
  let c (w : P.weylGroup) : h ≃ₗ⁅ℂ⁆ h :=
    { RootPairing.Equiv.coweightEquiv P P (w⁻¹ : P.weylGroup).1 with
      map_lie' := by
        intro X Y
        change RootPairing.Equiv.coweightEquiv P P (w⁻¹ : P.weylGroup).1 ⁅X, Y⁆ = _
        rw [LieModule.IsTrivial.trivial, map_zero, LieModule.IsTrivial.trivial] }
  let A (w : P.weylGroup) := TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ (c w)
  have hA (w : P.weylGroup) (X : h) : A w (ι X) = ι (c w X) :=
    TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι ℂ (c w) X
  have hc₁ (X : h) : c 1 X = X := by
    change (MulOpposite.unop (RootPairing.Equiv.coweightHom P (1⁻¹ : P.weylGroup).1)) X = X
    rw [inv_one, Subgroup.coe_one, map_one]
    rfl
  have hc₂ (w v : P.weylGroup) (X : h) : c (w * v) X = c w (c v X) := by
    change (MulOpposite.unop (RootPairing.Equiv.coweightHom P ((w * v)⁻¹ : P.weylGroup).1)) X = _
    rw [mul_inv_rev, Subgroup.coe_mul, map_mul]
    rfl
  let σ : P.weylGroup →* (U h ≃ₐ[ℂ] U h) :=
    { toFun := A
      map_one' := by
        apply AlgEquiv.coe_toAlgHom_injective
        apply UniversalEnvelopingAlgebra.hom_ext
        apply LieHom.ext
        intro X
        change A 1 (ι X) = ι X
        rw [hA, hc₁]
      map_mul' := by
        intro w v
        apply AlgEquiv.coe_toAlgHom_injective
        apply UniversalEnvelopingAlgebra.hom_ext
        apply LieHom.ext
        intro X
        change A (w * v) (ι X) = A w (A v (ι X))
        rw [hA, hA v, hA w, hc₂] }
  refine ⟨σ, hA, ?_⟩
  intro w ν
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  change ev ν (A w (ι X)) =
    ev (RootPairing.Equiv.weightEquiv P P (w⁻¹ : P.weylGroup).1 ν) (ι X)
  rw [hA, UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
  let d := (w⁻¹ : P.weylGroup).1
  exact (LinearMap.congr_fun (RootPairing.Hom.weight_coweight_transpose_apply P P X d.toHom) ν).symm

/-- The translated opposite projection takes values in the Weyl
invariants. Lifts modulo the preceding filtration step give surjectivity
and the converse Weyl-orbit implication for the normalized characters. -/
theorem opposite_harishChandra_shifted_image_weyl_invariant
    (H : h) (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (pHC : Subalgebra.center ℂ (U g) →ₐ[ℂ] U h)
    (hpHC : ∀ z : Subalgebra.center ℂ (U g),
      (z : U g) - TauCeti.UniversalEnvelopingAlgebra.map ℂ h.incl (pHC z) ∈
        Submodule.span ℂ {a : U g | ∃ (X : positiveRootSubalgebra h H) (v : U g),
          a = ι (X : g) * v}) :
    let P := IsKilling.rootSystem h
    let ρ : Dual ℂ h := (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
      (fun α : h.root ↦ 0 < (α.1 H).re), P.root α
    ∃ (T : U h ≃ₐ[ℂ] U h) (σ : P.weylGroup →* (U h ≃ₐ[ℂ] U h)),
      (∀ X : h, T (ι X) = ι X + algebraMap ℂ (U h) (ρ X)) ∧
      (∀ (k : ℕ) (u : U h), u ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ h k →
        T u - u ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious ℂ h k) ∧
      (∀ (w : P.weylGroup) (X : h),
        σ w (ι X) = ι (RootPairing.Equiv.coweightEquiv P P (w⁻¹ : P.weylGroup).1 X)) ∧
      (∀ (z : Subalgebra.center ℂ (U g)) (w : P.weylGroup), σ w (T (pHC z)) = T (pHC z)) ∧
      ((∀ (k : ℕ) (a : U h), (∀ w : P.weylGroup, σ w a = a) →
          a ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ h k →
          ∃ z : Subalgebra.center ℂ (U g),
            a - T (pHC z) ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious ℂ h k) →
        (T.toAlgHom.comp pHC).range =
          (⨅ w : P.weylGroup, AlgHom.equalizer (σ w).toAlgHom (AlgHom.id ℂ (U h))) ∧
        ∀ (χ ψ : h →ₗ⁅ℂ⁆ ℂ),
          ((UniversalEnvelopingAlgebra.lift ℂ χ).comp pHC =
            (UniversalEnvelopingAlgebra.lift ℂ ψ).comp pHC ↔
          ∃ w : P.weylGroup, χ.toLinearMap - ρ =
            RootPairing.Equiv.weightEquiv P P w.1 (ψ.toLinearMap - ρ))) := by
  intro P ρ
  obtain ⟨T, hT, hTF⟩ := exists_enveloping_translation (abelianLieCharacter ρ)
  obtain ⟨σ, hσ, heσ⟩ := exists_cartan_enveloping_weyl_action h
  let p := T.toAlgHom.comp pHC
  have hTe (ν : Dual ℂ h) : (ev ν).comp T.toAlgHom = ev (ν + ρ) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change ev ν (T (ι X)) = ev (ν + ρ) (ι X)
    rw [hT, map_add, AlgHom.commutes, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have hpoint (w : P.weylGroup) (ν : Dual ℂ h) :
      (ev ν).comp p = (ev (RootPairing.Equiv.weightEquiv P P w.1 ν)).comp p := by
    simp only [p, ← AlgHom.comp_assoc, hTe]
    apply opposite_harishChandra_evaluation_eq_of_weyl h H hreg pHC hpHC w
    change RootPairing.Equiv.weightEquiv P P w.1 ν + ρ =
      RootPairing.Equiv.weightEquiv P P w.1 (ν + ρ - ρ) + ρ
    rw [add_sub_cancel_right]
  have hinvariant (z : Subalgebra.center ℂ (U g)) (w : P.weylGroup) :
      σ w (T (pHC z)) = T (pHC z) := by
    apply abelian_enveloping_eq_of_evaluations
    intro χ
    let ν : Dual ℂ h := χ.toLinearMap
    change ev ν (σ w (p z)) = ev ν (p z)
    exact (AlgHom.congr_fun (heσ w ν) (p z)).trans
      (AlgHom.congr_fun (hpoint w⁻¹ ν) z).symm
  refine ⟨T, σ, hT, hTF, hσ, hinvariant, ?_⟩
  intro hlead
  let B := ⨅ w : P.weylGroup, AlgHom.equalizer (σ w).toAlgHom (AlgHom.id ℂ (U h))
  have hB (a : U h) : a ∈ B ↔ ∀ w : P.weylGroup, σ w a = a := by
    exact Algebra.mem_iInf
  have hpB : p.range ≤ B := by
    rintro _ ⟨z, rfl⟩
    exact (hB _).mpr (hinvariant z)
  have hsurj : p.range = B := range_eq_of_pbw_leading_lifts p B hpB
    (fun k a ha hk ↦ hlead k a ((hB a).mp ha) hk)
  have hlift (a : U h) (ha : ∀ w : P.weylGroup, σ w a = a) : ∃ z, p z = a := by
    have hm := (hB a).mpr ha
    rw [← hsurj] at hm
    exact hm
  refine ⟨hsurj, ?_⟩
  intro χ ψ
  let ν : Dual ℂ h := χ.toLinearMap - ρ
  let μ : Dual ℂ h := ψ.toLinearMap - ρ
  have hχ : abelianLieCharacter (ν + ρ) = χ := by
    apply LieHom.ext
    intro X
    change (ν + ρ) X = χ X
    rw [show ν + ρ = χ.toLinearMap from sub_add_cancel _ _]
    rfl
  have hψ : abelianLieCharacter (μ + ρ) = ψ := by
    apply LieHom.ext
    intro X
    change (μ + ρ) X = ψ X
    rw [show μ + ρ = ψ.toLinearMap from sub_add_cancel _ _]
    rfl
  have heχ : (ev ν).comp p = (UniversalEnvelopingAlgebra.lift ℂ χ).comp pHC := by
    simp only [p, ← AlgHom.comp_assoc, hTe, hχ]
  have heψ : (ev μ).comp p = (UniversalEnvelopingAlgebra.lift ℂ ψ).comp pHC := by
    simp only [p, ← AlgHom.comp_assoc, hTe, hψ]
  rw [← heχ, ← heψ]
  constructor
  · intro he
    let _ : CommRing (U h) :=
      { (inferInstance : Ring (U h)) with
        mul_comm := fun a b ↦ abelian_enveloping_eq_of_evaluations (a * b) (b * a)
          (fun θ ↦ by rw [map_mul, map_mul, mul_comm]) }
    have := RootPairing.finite_weylGroup P
    let _ : Fintype P.weylGroup := Fintype.ofFinite _
    obtain ⟨w, hw⟩ := exists_algHom_eq_comp_of_eq_comp_of_invariants_in_range σ p
      (ev ν) (ev μ) hlift he
    refine ⟨w⁻¹, LinearMap.ext fun X ↦ ?_⟩
    have he' := AlgHom.congr_fun (hw.trans (heσ w μ)) (ι X)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply] at he'
    exact he'
  · rintro ⟨w, hw⟩
    change ν = RootPairing.Equiv.weightEquiv P P w.1 μ at hw
    rw [hw]
    exact (hpoint w μ).symm

end Cartan
end Langlands.RealCoveringGroups
