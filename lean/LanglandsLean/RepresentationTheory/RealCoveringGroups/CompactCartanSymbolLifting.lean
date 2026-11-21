import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanCompactProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HomogeneousRestrictionHighestWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothSymmetricPower
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingSymmetrization

/-! # Homogeneous lifting from a split Cartan -/

noncomputable section

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {g K : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  [IsKilling ℂ g] [Group K]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Compact orbits, compact representatives of the Weyl group, and Chevalley
restriction give an infinitesimally invariant lift of each compact-invariant symbol.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_adjointInvariant_lift_of_compactCartan_restriction
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ a : h.root, (a.1 H).re ≠ 0)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hθ : ∀ Y : h, θ (Y : g) = -(Y : g))
    (p : Submodule ℂ g) (q : g →ₗ[ℂ] p)
    (hq : ∀ X : g, θ (X - (q X : g)) = X - (q X : g))
    (π : g →ₗ[ℂ] h)
    (hπP : ∀ X : positiveRootSubalgebra h H, π (X : g) = 0)
    (hπH : ∀ X : h, π (X : g) = X)
    (hπN : ∀ X : positiveRootSubalgebra h (-H), π (X : g) = 0)
    (r : K → g ≃ₗ⁅ℂ⁆ g) (rP : Representation ℂ K p)
    (hrP : ∀ t (Y : p), (rP t Y : g) = r t (Y : g))
    (hrq : ∀ t X, q (r t X) = rP t (q X))
    (hW : ∀ w : (IsKilling.rootSystem h).weylGroup, ∃ t : K, ∀ Y : h,
      (RootPairing.Equiv.coweightEquiv
        (IsKilling.rootSystem h) (IsKilling.rootSystem h) w.1 Y : g) = r t (Y : g))
    (n : ℕ) (R : Representation ℂ K (Sym[ℂ]^n p))
    (hR : ∀ t (v : Fin n → p), R t (SymmetricPower.tprod ℂ v) =
      SymmetricPower.tprod ℂ (rP t ∘ v))
    (U : Representation ℂ K (Sym[ℂ]^n g))
    (hU : ∀ t (v : Fin n → g), U t (SymmetricPower.tprod ℂ v) =
      SymmetricPower.tprod ℂ (r t ∘ v))
    (D : g → Module.End ℂ (Sym[ℂ]^n g))
    (hD : ∀ (X : g) (v : Fin n → g), D X (SymmetricPower.tprod ℂ v) =
      ∑ i : Fin n, SymmetricPower.tprod ℂ (Function.update v i ⁅X, v i⁆))
    (hfix : ∀ a, (∀ X, D X a = 0) → ∀ t, U t a = a)
    (A : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n p)
    (hA : ∀ v : Fin n → g, A (SymmetricPower.tprod ℂ v) =
      SymmetricPower.tprod ℂ (q ∘ v))
    (B : Sym[ℂ]^n p →ₗ[ℂ] Sym[ℂ]^n h)
    (hB : ∀ v : Fin n → p, B (SymmetricPower.tprod ℂ v) =
      SymmetricPower.tprod ℂ ((π.comp p.subtype) ∘ v))
    (hinj : Set.InjOn B {s | ∀ t, R t s = s})
    (s : Sym[ℂ]^n p) (hs : ∀ t, R t s = s) :
    ∃ a, A a = s ∧ ∀ X, D X a = 0 := by
  classical
  let P := IsKilling.rootSystem h
  let wact (w : P.weylGroup) : h ≃ₗ[ℂ] h :=
    RootPairing.Equiv.coweightEquiv P P (w⁻¹).1
  have hex (w : P.weylGroup) := existsUnique_symmetricPower_map (wact w).toLinearMap n
  choose W hWprod using fun w ↦ (hex w).exists
  have hπad := killingForm_cartan_projection_adjoint h H hreg π hπP hπH hπN
  have hfactor := cartanProjection_eq_on_compact_complement h θ hθ p q hq π hπad
  have hF (v : Fin n → g) :
      (B.comp A) (SymmetricPower.tprod ℂ v) = SymmetricPower.tprod ℂ (π ∘ v) := by
    rw [LinearMap.comp_apply, hA, hB]
    congr 1
    funext i
    exact LinearMap.congr_fun hfactor (v i)
  have hWfix (w : P.weylGroup) : W w (B s) = B s := by
    obtain ⟨t, ht⟩ := hW w⁻¹
    have ht' (Y : h) : (wact w Y : g) = r t (Y : g) := ht Y
    have he := cartanProjection_intertwines_preserving_automorphism h (r t) (wact w) ht' π hπad
    have hEq : (W w).comp B = B.comp (R t) := by
      apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) p)
      intro v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hB, hWprod, hR, hB]
      congr 1
      funext i
      change wact w (π (v i : g)) = π (rP t (v i) : g)
      rw [hrP, he]
    have heq := LinearMap.congr_fun hEq s
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hs] at heq
    exact heq
  obtain ⟨a, ha, hDa⟩ :=
    homogeneous_chevalley_restriction h H hreg π hπP hπH hπN n (B.comp A) W D hF hWprod hD (B s) hWfix
  have hAfix (t : K) : R t (A a) = A a := by
    have he : (R t).comp A = A.comp (U t) := by
      apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) g)
      intro v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hA, hR, hU, hA]
      congr 1
      funext i
      exact (hrq t (v i)).symm
    have heq := LinearMap.congr_fun he a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hfix a hDa] at heq
    exact heq
  exact ⟨a, hinj hAfix hs ha, hDa⟩

end Langlands.RealCoveringGroups
