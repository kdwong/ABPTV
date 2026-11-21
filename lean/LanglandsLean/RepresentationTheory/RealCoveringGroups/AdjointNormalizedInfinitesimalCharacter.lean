import LanglandsLean.RepresentationTheory.RealCoveringGroups.AdjointOppositeHarishChandra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraProjectionCovariance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeHarishChandraWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylOppositeCartan

/-! # Adjoint invariance in the original split chamber -/

noncomputable section

open LieAlgebra LieModule UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate Classical

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L K V : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
  [Group K] [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [Nontrivial V]
  (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

local instance normalizedAdjointCartan : (complexifiedLieSubalgebra a).IsCartanSubalgebra :=
  isCartanSubalgebra_complexifiedLieSubalgebra a

local instance normalizedAdjointKilling : IsKilling ℂ (ℂ ⊗[ℝ] L) :=
  isKilling_complexification

local notation "𝔤" => ℂ ⊗[ℝ] L
local notation "U" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L))
local notation "hC" => complexifiedLieSubalgebra a
local notation "P" => IsKilling.rootSystem (complexifiedLieSubalgebra a)
local notation "C(" w ")" => RootPairing.Equiv.coweightEquiv P P w.1
local notation "evU" => UniversalEnvelopingAlgebra.lift ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- In a unitarizable module with the compact Weyl symmetries, the
Harish–Chandra evaluations at the normalized parameter and at its
negative conjugate are equal in the prescribed split chamber.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
theorem normalizedInfinitesimalCharacter_eq_negConj_of_unitarizable
    (H : a) (hreg : ∀ α : a.root, α.1 H ≠ 0)
    (HC : hC) (hHC : (HC : 𝔤) = 1 ⊗ₜ[ℝ] (H : L))
    (p : Z →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ hC)
    (hp : ∀ z : Z, (z : U) - TauCeti.UniversalEnvelopingAlgebra.map ℂ (hC).incl (p z) ∈
      Submodule.span ℂ {u : U | ∃ (X : positiveRootSubalgebra hC HC) (v : U),
        u = ι ℂ (X : 𝔤) * v})
    (ρV : Representation ℂ K V) (d : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hU : IsUnitarizable ρV (realLieAction d))
    (ξ η : hC →ₗ⁅ℂ⁆ ℂ)
    (hχ : HasInfinitesimalCharacter d ((evU ξ).comp p))
    (hrep : ∀ w : (P).weylGroup, ∃ (f : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) (T : V ≃ₗ[ℂ] V),
      (∀ X : hC, f (X : 𝔤) = (C(w) X : 𝔤)) ∧
      (∀ X v, T (d X v) = d (f X) (T v))) :
    let ρ : Module.Dual ℂ hC := (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
      (fun α : (hC).root ↦ 0 < (α.1 HC).re), (P).root α
    (∀ (X : a) (Y : hC), (Y : 𝔤) = 1 ⊗ₜ[ℝ] (X : L) →
      η Y = -conj (ξ Y) + ρ Y + ρ Y) →
    (evU ξ).comp p = (evU η).comp p := by
  intro ρ hη
  let χ := (evU ξ).comp p
  have hself : χ = adjointInfinitesimalCharacter L χ :=
    infinitesimalCharacter_eq_adjoint_of_unitarizable L ρV d hU χ hχ
  obtain ⟨q, ψ, hq, hψ, hAdj⟩ :=
    adjointInfinitesimalCharacter_opposite_split_chamber a H hreg HC hHC p hp ξ
  have hregC : ∀ α : (hC).root, (α.1 HC).re ≠ 0 :=
    complexified_cartan_root_regular_of_real a H HC hHC hreg
  have hregNeg : ∀ α : (hC).root, (α.1 (-HC)).re ≠ 0 := by
    intro α
    rw [map_neg, Complex.neg_re]
    exact neg_ne_zero.mpr (hregC α)
  obtain ⟨w, _, hopp⟩ := exists_complexCartan_weyl_opposite hC HC hregC
  obtain ⟨f, T, hf, hT⟩ := hrep w
  let e : hC ≃ₗ⁅ℂ⁆ hC :=
    { C(w) with
      map_lie' := by
        intro X Y
        apply Subtype.ext
        change (C(w) ⁅X, Y⁆ : 𝔤) = ⁅(C(w) X : 𝔤), (C(w) Y : 𝔤)⁆
        rw [← hf ⁅X, Y⁆, ← hf X, ← hf Y, ← f.map_lie]
        rfl }
  have hcov := infinitesimalCharacter_comp_envelopingCenterMap d χ hχ f T hT
  have hProj := harishChandraProjection_comp_envelopingCenterMap hC HC (-HC) hregNeg f e hf
    (positiveRootSubalgebra_mapsTo_opposite_of_weyl hC HC hregC w hopp f hf) p q hp hq
  have heval : χ = (evU (ψ.comp e.toLieHom)).comp p := calc
    χ = χ.comp (envelopingCenterMapOfLieEquiv f) := hcov.symm
    _ = (adjointInfinitesimalCharacter L χ).comp (envelopingCenterMapOfLieEquiv f) :=
      congrArg (fun ξ ↦ ξ.comp (envelopingCenterMapOfLieEquiv f)) hself
    _ = (evU ψ).comp (q.comp (envelopingCenterMapOfLieEquiv f)) := by
      rw [hAdj, AlgHom.comp_assoc]
    _ = (evU (ψ.comp e.toLieHom)).comp p := by
      rw [hProj, ← AlgHom.comp_assoc, lift_comp_envelopingMapEquiv]
  have hψ' : ψ.toLinearMap = η.toLinearMap - ρ - ρ := by
    apply sub_eq_zero.mp
    apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul a
    intro X hX
    let Y : hC := ⟨1 ⊗ₜ[ℝ] (X : L), hX⟩
    change ψ Y - (η Y - ρ Y - ρ Y) = 0
    rw [hψ X Y rfl, hη X Y rfl]
    abel
  have hρ : ρ.comp (C(w)).toLinearMap = -ρ :=
    halfSum_comp_coweightEquiv_opposite hC HC hregC w hopp
  have hweight : (ψ.comp e.toLieHom).toLinearMap =
      w.1.weightEquiv P P (η.toLinearMap - ρ) + ρ := by
    ext X
    have hψX := LinearMap.congr_fun hψ' (C(w) X)
    have hρX := LinearMap.congr_fun hρ X
    change ψ (C(w) X) = (w.1.weightEquiv P P (η.toLinearMap - ρ)) X + ρ X
    have htr := DFunLike.congr_fun (RootPairing.Hom.weight_coweight_transpose_apply
      P P X w.1.toHom) (η.toLinearMap - ρ)
    change (w.1.weightEquiv P P (η.toLinearMap - ρ)) X = (η.toLinearMap - ρ) (C(w) X) at htr
    change ψ (C(w) X) = η (C(w) X) - ρ (C(w) X) - ρ (C(w) X) at hψX
    change ρ (C(w) X) = -ρ X at hρX
    rw [htr, LinearMap.sub_apply, hψX, hρX]
    change η (C(w) X) - (-ρ X) - (-ρ X) = η (C(w) X) - (-ρ X) + ρ X
    simp only [sub_neg_eq_add]
  exact heval.trans ((opposite_harishChandra_evaluation_eq_of_weyl hC HC hregC p hp
    w η (ψ.comp e.toLieHom) hweight).symm)

end Langlands.RealCoveringGroups
