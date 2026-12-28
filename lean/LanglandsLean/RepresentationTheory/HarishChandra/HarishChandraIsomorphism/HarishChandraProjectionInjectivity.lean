import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.CartanInvariantMultilinear
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.CartanKillingProjection
import LanglandsLean.RepresentationTheory.HarishChandra.EnvelopingAlgebras.EnvelopingLeadingSymbol
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.HarishChandraProjectionFiltration
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.SymmetricPowerBilinearForm

/-! # Injectivity of the opposite Harish-Chandra projection -/

noncomputable section

open LieAlgebra LieModule TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

set_option backward.isDefEq.respectTransparency false in
private theorem invariant_symmetricPower_eq_zero_of_projection
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (π : g →ₗ[ℂ] h)
    (hπ : ∀ (Y : h) (X : g), (killingForm ℂ g).restrict h.toSubmodule Y (π X) =
      killingForm ℂ g (Y : g) X)
    (n : ℕ) (A : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n h)
    (hA : ∀ v : Fin n → g, A (SymmetricPower.tprod ℂ v) = SymmetricPower.tprod ℂ (π ∘ v))
    (u : Sym[ℂ]^n g)
    (D : g → Module.End ℂ (Sym[ℂ]^n g))
    (hD : ∀ (X : g) (v : Fin n → g), D X (SymmetricPower.tprod ℂ v) =
      ∑ i : Fin n, SymmetricPower.tprod ℂ (Function.update v i ⁅X, v i⁆))
    (hInv : ∀ X, D X u = 0) (hu : A u = 0) : u = 0 := by
  let B := killingForm ℂ g
  let C := B.restrict h.toSubmodule
  obtain ⟨E, hE⟩ := exists_symmetricPower_perfect_pairing B
    (IsKilling.killingForm_nondegenerate ℂ g) n
  obtain ⟨F, hF⟩ := exists_symmetricPower_perfect_pairing C
    (killingForm_restrict_cartan_nondegenerate h) n
  let j : h →ₗ[ℂ] g := h.incl.toLinearMap
  obtain ⟨J, hJ, _⟩ := existsUnique_symmetricPower_map j n
  let L := (E u).compMultilinearMap (SymmetricPower.tprod ℂ)
  have hLsym (e : Equiv.Perm (Fin n)) (v : Fin n → g) : L (v ∘ e) = L v := by
    change E u (SymmetricPower.tprod ℂ (v ∘ e)) = E u (SymmetricPower.tprod ℂ v)
    exact congrArg (fun w ↦ E u w) (SymmetricPower.tprod_equiv e v)
  have hLinv (X : g) (v : Fin n → g) : ∑ i, L (Function.update v i ⁅X, v i⁆) = 0 := by
    let T := LieAlgebra.ad ℂ g X
    have hT (Y Z : g) : B (T Y) Z = -B Y (T Z) := by
      change B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆
      rw [← lie_skew X Y, map_neg, LinearMap.neg_apply]
      exact congrArg Neg.neg (traceForm_apply_lie_apply ℂ g g Y X Z)
    have he := symmetricPower_perfect_pairing_skew B n E.toLinearMap hE T hT (D X)
      (hD X) u (SymmetricPower.tprod ℂ v)
    rw [hInv X, map_zero, LinearMap.zero_apply, hD X, map_sum] at he
    exact neg_eq_zero.mp he.symm
  have hLcart (v : Fin n → g) (hv : ∀ i, v i ∈ h) : L v = 0 := by
    let v₀ (i : Fin n) : h := ⟨v i, hv i⟩
    have hv₀ : j ∘ v₀ = v := rfl
    have he := symmetricPower_pairing_projection B C π j hπ n
      E.toLinearMap F.toLinearMap hE hF A J hA hJ u (SymmetricPower.tprod ℂ v₀)
    have hF₀ : F.toLinearMap (A u) (SymmetricPower.tprod ℂ v₀) = 0 :=
      (congrArg (fun w : Sym[ℂ]^n h ↦ F w (SymmetricPower.tprod ℂ v₀)) hu).trans
        (by rw [map_zero, LinearMap.zero_apply])
    have hzero : E u (J (SymmetricPower.tprod ℂ v₀)) = 0 := he.symm.trans hF₀
    change E u (SymmetricPower.tprod ℂ v) = 0
    rw [← hv₀, ← hJ]
    exact hzero
  have hL := invariant_symmetricMultilinear_eq_zero_of_cartan h L hLsym hLinv hLcart
  apply E.injective
  rw [map_zero]
  apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) g)
  intro v
  exact DFunLike.congr_fun hL v

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The ordinary opposite Harish-Chandra projection is injective on the
centre. Its leading symbol is restriction of an adjoint-invariant tensor
to the Cartan subalgebra. -/
theorem opposite_harishChandra_projection_injective
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (pHC : Subalgebra.center ℂ (U g) →ₐ[ℂ] U h)
    (hpHC : ∀ z : Subalgebra.center ℂ (U g),
      (z : U g) - TauCeti.UniversalEnvelopingAlgebra.map ℂ h.incl (pHC z) ∈
        Submodule.span ℂ {u : U g | ∃ (X : positiveRootSubalgebra h H) (v : U g),
          u = ι (X : g) * v}) : Function.Injective pHC := by
  obtain ⟨π, q, hπP, hπh, hπN, hq, hfiltration⟩ :=
    opposite_harishChandra_projection_filtration h H hreg pHC hpHC
  have hπ := killingForm_cartan_projection_adjoint h H hreg π hπP hπh hπN
  have hlower (n : ℕ) : pbwFiltrationPrevious ℂ g n ≤ (pbwFiltrationPrevious ℂ h n).comap q := by
    cases n with
    | zero => simp
    | succ k => simpa only [pbwFiltrationPrevious_succ] using (hfiltration k).1
  have hdegree (n : ℕ) (z : Subalgebra.center ℂ (U g))
      (hz : (z : U g) ∈ pbwFiltration ℂ g n) (hz₀ : pHC z = 0) :
      (z : U g) ∈ pbwFiltrationPrevious ℂ g n := by
    obtain ⟨S, hS, _, hSlead⟩ := exists_enveloping_symmetrization (g := g) n
    obtain ⟨T, _, _, hTlead⟩ := exists_enveloping_symmetrization (g := h) n
    obtain ⟨A, hA, _⟩ := existsUnique_symmetricPower_map π n
    choose D hD using fun X : g ↦ exists_symmetricPower_factor_sum (LieAlgebra.ad ℂ g X) n
    obtain ⟨u, hu⟩ := exists_enveloping_symmetrization_eq_mod_previous n S hSlead (z : U g) hz
    have hInv (X : g) : D X u = 0 := by
      apply symmetricPower_eq_zero_of_symmetrization_mem_previous n S hSlead
      have hbr : ⁅(ι X : U g), (z : U g)⁆ = 0 := by
        have hzcenter := (mem_center_iff_forall_lie_ι ℂ g).mp z.property X
        rw [← lie_skew, hzcenter, neg_zero]
      have hc := lie_ι_mem_pbwFiltrationPrevious n X hu
      rw [lie_sub, hbr, zero_sub] at hc
      have hs := (pbwFiltrationPrevious ℂ g n).neg_mem hc
      rw [neg_neg] at hs
      have he := LinearMap.congr_fun (enveloping_symmetrization_comp_ad n X S (D X) hS
        (hD X)) u
      change ⁅(ι X : U g), S u⁆ = S (D X u) at he
      exact he ▸ hs
    have hAu : A u = 0 := by
      apply symmetricPower_eq_zero_of_symmetrization_mem_previous n T hTlead
      have hex := hlower n hu
      change q ((z : U g) - S u) ∈ pbwFiltrationPrevious ℂ h n at hex
      rw [map_sub, hq, hz₀, zero_sub] at hex
      have hdiff := enveloping_symmetrization_cartan_projection_sub_mem_previous n q π S T A hA
        (hlower n) (hfiltration n).2 hSlead hTlead u
      have hs := (pbwFiltrationPrevious ℂ h n).add_mem hex hdiff
      rw [neg_add_eq_sub, sub_sub_cancel_left] at hs
      exact neg_mem_iff.mp hs
    have hu₀ : u = 0 := invariant_symmetricPower_eq_zero_of_projection
      h π hπ n A hA u D hD hInv hAu
    simpa only [hu₀, map_zero, sub_zero] using hu
  have hzero (n : ℕ) (z : Subalgebra.center ℂ (U g)) (hz : (z : U g) ∈ pbwFiltration ℂ g n)
      (hz₀ : pHC z = 0) : z = 0 := by
    induction n with
    | zero =>
      apply Subtype.ext
      change (z : U g) = 0
      simpa only [pbwFiltrationPrevious_zero, Submodule.mem_bot] using hdegree 0 z hz hz₀
    | succ k ih => exact ih (hdegree (k + 1) z hz hz₀)
  intro x y hxy
  apply sub_eq_zero.mp
  obtain ⟨n, hn⟩ := exists_mem_pbwFiltration ℂ g ((x - y : Subalgebra.center ℂ (U g)) : U g)
  exact hzero n (x - y) hn (by rw [map_sub, hxy, sub_self])

end Langlands.RealCoveringGroups
