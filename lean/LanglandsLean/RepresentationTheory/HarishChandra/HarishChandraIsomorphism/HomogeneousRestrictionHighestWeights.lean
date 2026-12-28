import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.DominantVermaQuotient
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.CartanDominance
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.CartanKillingWeyl
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.FiniteVermaWeightBasis
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.HomogeneousRestrictionFromWeightSums
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.SymmetricPowerTraceTensor

/-!
# Homogeneous Chevalley restriction

The trace tensors of the finite dominant Verma quotients restrict
to the sums of powers of their weights. Induction on the height
of dominant weights expresses each Weyl-invariant tensor in their span.
-/

noncomputable section

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {g : Type u} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2700000 in
private theorem homogeneous_restriction_of_finite_highest_weight_quotients
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (base : (IsKilling.rootSystem h).Base)
    (hpos : ∀ a : h.root, base.IsPos a ↔ 0 < (a.1 H).re)
    (hfinite : ∀ χ : Module.Dual ℂ h,
      (∀ i : base.support, ∃ m : ℕ, χ (IsKilling.coroot i.1.1) = (m : ℂ)) →
      let b := nonnegativeRootSubalgebra h H
      ∃ (hb : h ≤ b) (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
        (N : Submodule (UniversalEnvelopingAlgebra ℂ g) (compactLieInducedModule b d)),
        (∀ Y : h, d (h.inclusion hb Y) 1 = χ Y) ∧
        Module.Finite ℂ (compactLieInducedModule b d ⧸ N) ∧
        N.mkQ (compactLieInducedGenerator b d 1) ≠ 0)
    (π : g →ₗ[ℂ] h)
    (hπ : ∀ (Y : h) (X : g), (killingForm ℂ g).restrict h.toSubmodule Y (π X) =
      killingForm ℂ g (Y : g) X)
    (n : ℕ) (F : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n h)
    (R : (IsKilling.rootSystem h).weylGroup → Module.End ℂ (Sym[ℂ]^n h))
    (D : g → Module.End ℂ (Sym[ℂ]^n g))
    (hF : ∀ v : Fin n → g, F (SymmetricPower.tprod ℂ v) = SymmetricPower.tprod ℂ (π ∘ v))
    (hR : ∀ w (v : Fin n → h), R w (SymmetricPower.tprod ℂ v) =
      SymmetricPower.tprod ℂ (RootPairing.Equiv.coweightEquiv
        (IsKilling.rootSystem h) (IsKilling.rootSystem h) (w⁻¹).1 ∘ v))
    (hD : ∀ (X : g) (v : Fin n → g), D X (SymmetricPower.tprod ℂ v) =
      ∑ i : Fin n, SymmetricPower.tprod ℂ (Function.update v i ⁅X, v i⁆))
    (s : Sym[ℂ]^n h) (hs : ∀ w, R w s = s) :
    ∃ a, F a = s ∧ ∀ X, D X a = 0 := by
  classical
  let P := IsKilling.rootSystem h
  let W := P.weylGroup
  have := RootPairing.finite_weylGroup P
  let : Fintype W := Fintype.ofFinite _
  let C := (killingForm ℂ g).restrict h.toSubmodule
  let C' := C.flip.toDual (killingForm_restrict_cartan_nondegenerate h).flip
  let K (w : W) := RootPairing.Equiv.coweightEquiv P P (w⁻¹ : W).1
  let : MulAction W h :=
    { smul := fun w x ↦ K w x
      one_smul := by
        intro x
        change RootPairing.Equiv.coweightEquiv P P ((1 : W)⁻¹ : W).1 x = x
        rw [inv_one]
        rfl
      mul_smul := by
        intro w v x
        change (MulOpposite.unop (RootPairing.Equiv.coweightHom P
          ((w * v)⁻¹ : W).1)) x = _
        rw [mul_inv_rev, Subgroup.coe_mul, map_mul]
        rfl }
  have hK (w : W) (ξ : Module.Dual ℂ h) :
      w • C'.symm ξ = C'.symm (RootPairing.Equiv.weightHom P w.1 ξ) := by
    apply C'.injective
    change C' (K w (C'.symm ξ)) = C' (C'.symm (RootPairing.Equiv.weightHom P w.1 ξ))
    have he : C' (K w (C'.symm ξ)) =
        RootPairing.Equiv.weightHom P w.1 (C' (C'.symm ξ)) :=
      cartanKilling_toDual_coweightEquiv_inv h w (C'.symm ξ)
    simpa only [C'.apply_symm_apply] using he
  let L := integralCartanWeights h base
  let Lh := L.map (C'.symm.toLinearMap.restrictScalars ℤ)
  let : DecidableEq base.support := Classical.decEq _
  let Bdual := base.toCoweightBasis.dualBasis
  let B := Bdual.map C'.symm
  have hB (j : base.support) : B j ∈ Lh := by
    have hmem : Bdual j ∈ L := simple_coroot_dualBasis_mem_integralCartanWeights h base j
    exact ⟨Bdual j, hmem, by
      rw [Module.Basis.map_apply, LinearMap.restrictScalars_apply]
      exact congrFun (LinearEquiv.coe_coe (e := C'.symm)) (Bdual j)⟩
  let Dom := {χ : Module.Dual ℂ h // ∀ i : base.support, ∃ m : ℕ,
    χ (IsKilling.coroot i.1.1) = (m : ℂ)}
  let rep (d : Dom) : h := C'.symm d.1
  obtain ⟨height, hdom, hheight⟩ := exists_height_for_dominantCartanWeights h H base hpos
  have hrep (x : h) (hx : x ∈ Lh) : ∃ (d : Dom) (w : W), x = w • rep d := by
    obtain ⟨ξ, hξ, rfl⟩ := hx
    obtain ⟨d, w, hw⟩ := hdom ξ hξ
    refine ⟨d, w, ?_⟩
    change C'.symm ξ = w • C'.symm d.1
    rw [hK, hw]
  have hdiag (w : W) (x : h) :
      R w (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ x)) =
        SymmetricPower.tprod ℂ (fun _ : Fin n ↦ w • x) := hR w _
  let b := nonnegativeRootSubalgebra h H
  have hc : IsCompl (positiveRootSubalgebra h (-H)).toSubmodule b.toSubmodule := by
    simpa only [neg_neg] using isCompl_positive_nonpositive_rootSubalgebra h (-H)
  apply exists_symmetricPower_invariant_lift_of_triangular_weight_sums
    n F D Lh B hB R hdiag rep height hrep _ s hs
  intro d
  obtain ⟨hb, action, N, hχ, hfin, hv⟩ := hfinite d.1 d.2
  let V := compactLieInducedModule b action ⧸ N
  let : Module.Finite ℂ V := hfin
  let : LieRingModule g V := TauCeti.UniversalEnvelopingAlgebra.asLieRingModule ℂ g V
  let : LieModule ℂ g V := TauCeti.UniversalEnvelopingAlgebra.asLieModule ℂ g V
  obtain ⟨I, inst, Bv, weights, hwt, hwords, itop, htop⟩ :=
    exists_finite_verma_quotient_weight_basis h b hb H hc action d.1 hχ N hfin hv
  let : Fintype I := inst
  have hw (i : I) (Y : h) : ⁅(Y : g), Bv i⁆ = weights i Y • Bv i := hwt i Y
  have hperm (w : W) : ∃ e : Equiv.Perm I, ∀ i,
      RootPairing.Equiv.weightHom P w.1 (weights i) = weights (e i) :=
    exists_perm_of_cartan_weight_basis_weyl h base w Bv weights hw
  have hdL : d.1 ∈ L := fun i ↦ by
    obtain ⟨m, hm⟩ := d.2 i
    exact ⟨(m : ℤ), by simpa using hm⟩
  have hsum (xs : List h.root) : (xs.map P.root).sum ∈ L := by
    induction xs with
    | nil => exact L.zero_mem
    | cons i xs ih =>
      exact L.add_mem (root_mem_integralCartanWeights h base i) ih
  have hwL (i : I) : weights i ∈ L := by
    obtain ⟨xs, _, he⟩ := hwords i
    rw [he]
    exact L.add_mem hdL (hsum xs)
  have hchoose (i : I) : ∃ (e : Dom) (w : W),
      RootPairing.Equiv.weightHom P w.1 e.1 = weights i ∧
      (e = d ∨ height e < height d) ∧ (weights i = d.1 → e = d) := by
    by_cases he : weights i = d.1
    · exact ⟨d, 1, by simpa using he.symm, Or.inl rfl, fun _ ↦ rfl⟩
    · obtain ⟨e, w, hw⟩ := hdom (weights i) (hwL i)
      obtain ⟨p, hp⟩ := hperm w
      have he' : e.1 = weights (p.symm i) := by
        apply (RootPairing.Equiv.weightHom P w.1).injective
        rw [hw, hp, p.apply_symm_apply]
      obtain ⟨xs, hneg, hxs⟩ := hwords (p.symm i)
      exact ⟨e, w, hw, hheight d e xs hneg (he'.trans hxs), fun hn ↦ (he hn).elim⟩
  choose dom w hwd hdesc htopdom using hchoose
  refine ⟨I, inst, C'.symm ∘ weights, dom, ?_, ?_, ?_, hdesc, ⟨itop, htopdom itop htop⟩⟩
  · obtain ⟨a, ha, hi⟩ := exists_invariant_symmetricPower_trace_tensor_of_weight_basis h C
      (killingForm_restrict_cartan_nondegenerate h) π hπ n F hF (toEnd ℂ g V)
      Bv weights (fun i Y ↦ hw i Y)
    exact ⟨a, ha, fun X ↦ hi X (D X) (hD X)⟩
  · intro w
    obtain ⟨e, he⟩ := hperm w
    exact ⟨e, fun i ↦ (hK w (weights i)).trans (congrArg C'.symm (he i))⟩
  · intro i
    exact ⟨w i, (hK (w i) (dom i).1).trans (congrArg C'.symm (hwd i))⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every Weyl-invariant homogeneous Cartan tensor lifts to an adjoint-invariant tensor on the Lie algebra.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem homogeneous_chevalley_restriction
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ a : h.root, (a.1 H).re ≠ 0)
    (π : g →ₗ[ℂ] h)
    (hπP : ∀ X : positiveRootSubalgebra h H, π (X : g) = 0)
    (hπH : ∀ X : h, π (X : g) = X)
    (hπN : ∀ X : positiveRootSubalgebra h (-H), π (X : g) = 0)
    (n : ℕ) (F : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n h)
    (R : (IsKilling.rootSystem h).weylGroup → Module.End ℂ (Sym[ℂ]^n h))
    (D : g → Module.End ℂ (Sym[ℂ]^n g))
    (hF : ∀ v : Fin n → g, F (SymmetricPower.tprod ℂ v) = SymmetricPower.tprod ℂ (π ∘ v))
    (hR : ∀ w (v : Fin n → h), R w (SymmetricPower.tprod ℂ v) =
      SymmetricPower.tprod ℂ (RootPairing.Equiv.coweightEquiv
        (IsKilling.rootSystem h) (IsKilling.rootSystem h) (w⁻¹).1 ∘ v))
    (hD : ∀ (X : g) (v : Fin n → g), D X (SymmetricPower.tprod ℂ v) =
      ∑ i : Fin n, SymmetricPower.tprod ℂ (Function.update v i ⁅X, v i⁆))
    (s : Sym[ℂ]^n h) (hs : ∀ w, R w s = s) :
    ∃ a, F a = s ∧ ∀ X, D X a = 0 := by
  classical
  let f : Module.Dual ℝ (Module.Dual ℂ h) :=
    Complex.reLm.comp ((Module.Dual.eval ℂ h H).restrictScalars ℝ)
  let P := IsKilling.rootSystem h
  obtain ⟨base, _, hpos⟩ := exists_complex_rootBase_of_real_functional P f (fun i ↦ hreg i)
  refine homogeneous_restriction_of_finite_highest_weight_quotients h H base hpos ?_ π
    (killingForm_cartan_projection_adjoint h H hreg π hπP hπH hπN) n F R D hF hR hD s hs
  intro χ hχ
  choose m hm using hχ
  obtain ⟨hb, hp, d, f, hweight, hpositive, hnegative, hnonzero, hfin⟩ :=
    exists_nonzero_finite_verma_quotient_of_dominant_weight h H hreg base hpos χ m hm
  exact ⟨hb, d, _, hweight, hfin, hnonzero⟩

end Langlands.RealCoveringGroups
