import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.VermaSimpleRootNilpotence
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.WeylWeightSet
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.NegativeRootPBWBasis
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.VermaPBWWeights
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.OppositeWeightWordBound
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.OppositeHarishChandraWeyl
import TauCeti.Algebra.Lie.UniversalEnveloping.Module

/-!
# Finite dimensionality of a Verma quotient

Relations containing a negative simple-root power on the inducing
vector give local nilpotence on the simple root spaces. The resulting
Weyl invariance of the weights and the opposite chamber bound the
length of the negative-root words in the quotient.
-/

noncomputable section

open LieAlgebra LieModule TauCeti.UniversalEnvelopingAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

private theorem exists_uniform_positive_real_lower_bound
    {I : Type*} [Fintype I] (c : I → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, a ≤ c i := by
  classical
  by_cases h : Nonempty I
  · obtain ⟨j⟩ := h
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ c ⟨j, Finset.mem_univ _⟩
    exact ⟨c i, hc i, fun k ↦ hi k (Finset.mem_univ _)⟩
  · exact ⟨1, zero_lt_one, fun i ↦ (h ⟨i⟩).elim⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- A quotient of a Verma module by relations that kill a lowering
power for each simple root is finite-dimensional.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem moduleFinite_lieInduced_quotient_of_simple_root_powers
    (h b : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (base : (IsKilling.rootSystem h).Base)
    (hbase : ∀ α : base.support, 0 < (α.1.1 H).re)
    (hh : h ≤ b) (hp : positiveRootSubalgebra h H ≤ b)
    (hc : IsCompl (positiveRootSubalgebra h (-H)).toSubmodule b.toSubmodule)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
    (χ : Module.Dual ℂ h) (hd : ∀ Y : h, d (h.inclusion hh Y) 1 = χ Y)
    (hdp : ∀ X : positiveRootSubalgebra h H,
      d ((positiveRootSubalgebra h H).inclusion hp X) 1 = 0)
    (N : Submodule U (compactLieInducedModule b d))
    (hN : ∀ α : base.support, ∃ (F : g) (m : ℕ),
      F ≠ 0 ∧ F ∈ rootSpace h (-(α.1.1 : h → ℂ)) ∧
        (ι F : U) ^ m • compactLieInducedGenerator b d 1 ∈ N) :
    Module.Finite ℂ (compactLieInducedModule b d ⧸ N) := by
  classical
  let P := IsKilling.rootSystem h
  let V := compactLieInducedModule b d ⧸ N
  let : LieRingModule g V := TauCeti.UniversalEnvelopingAlgebra.asLieRingModule ℂ g V
  let : LieModule ℂ g V := TauCeti.UniversalEnvelopingAlgebra.asLieModule ℂ g V
  have hpow (X : g) (j : ℕ) (v : V) : (toEnd ℂ g V X ^ j) v = (ι X : U) ^ j • v := by
    induction j with
    | zero => simp only [pow_zero, Module.End.one_apply, one_smul]
    | succ j ih =>
      simp only [pow_succ', Module.End.mul_apply, ih, mul_smul]
      rfl
  have hN' (α : base.support) (X : g)
      (hX : X ∈ rootSpace h (α.1.1 : h → ℂ) ∨ X ∈ rootSpace h (-(α.1.1 : h → ℂ)))
      (v : V) : ∃ j : ℕ, (toEnd ℂ g V X ^ j) v = 0 := by
    obtain ⟨F, m, hF, hFr, hm⟩ := hN α
    obtain ⟨j, hj⟩ := exists_pow_zero_for_root_spaces_on_lieInduced_quotient h b H hp d hdp N
      α.1 (hbase α) F hF hFr m hm X hX v
    exact ⟨j, (hpow X j v).trans hj⟩
  obtain ⟨r, bp, weights, hneg, hweights⟩ := exists_negativeRootSubalgebra_weight_basis h H
  let bb := Module.finBasis ℂ b
  let word (xs : List (Fin r)) : V :=
    pbwMonomial ℂ g (fun i ↦ (bp i : g)) xs • N.mkQ (compactLieInducedGenerator b d 1)
  obtain ⟨hspan, hword⟩ :=
    span_lieInduced_quotient_root_words h b hh d χ hd _ hc bp bb weights hweights N
  obtain ⟨w, htranspose, hopp⟩ := exists_complexCartan_weyl_opposite h H hreg
  let H' := RootPairing.Equiv.coweightEquiv P P w.1 H
  have hpos (i : Fin r) : 0 < (weights i H').re := by
    have ha : weights i ≠ 0 := by
      intro he
      have hn := hneg i
      rw [he, LinearMap.zero_apply, Complex.zero_re] at hn
      exact (lt_irrefl _ hn)
    have hX : (bp i : g) ≠ 0 := fun hz ↦ bp.ne_zero i (Subtype.ext hz)
    obtain ⟨α, hα⟩ := exists_root_of_nonzero_root_eigenvector h (weights i) ha (bp i : g) hX (hweights i)
    have hn : (α.1 H).re < 0 := by
      change ((α.1 : Module.Dual ℂ h) H).re < 0
      rw [hα]
      exact hneg i
    have he := hopp α hn
    change 0 < ((α.1 : Module.Dual ℂ h) H').re at he
    rwa [hα] at he
  obtain ⟨c, hc', hbound⟩ := exists_uniform_positive_real_lower_bound (fun i ↦ (weights i H').re) hpos
  let η (xs : List (Fin r)) : Module.Dual ℂ h := χ + (xs.map weights).sum
  have hη (xs : List (Fin r)) (Y : h) : η xs Y = χ Y + (xs.map fun i ↦ weights i Y).sum := by
    change χ Y + ((xs.map weights).sum) Y = _
    congr 1
    change (LinearMap.applyₗ Y : Module.Dual ℂ h →ₗ[ℂ] ℂ) ((xs.map weights).sum) = _
    rw [map_list_sum, List.map_map]
    rfl
  apply moduleFinite_of_spanning_weight_words_of_opposite_bound
    (toEnd ℂ g V (H : g)) word hspan (χ H) (χ H') (fun i ↦ weights i H) (fun i ↦ weights i H')
    (fun i ↦ (hneg i).le) c hc' hbound
  · intro xs
    exact hword xs H
  · intro xs hxs
    have hwt (Y : h) : ⁅(Y : g), word xs⁆ = η xs Y • word xs := by
      rw [hη]
      exact hword xs Y
    obtain ⟨v, hv, hV⟩ := exists_weyl_weight_of_locallyNilpotent_simple_root_spaces
      h base hN' w (η xs) (word xs) hxs hwt
    refine ⟨v, hv, ?_⟩
    change ⁅(H : g), v⁆ = (χ H' + (xs.map fun i ↦ weights i H').sum) • v
    rw [hV H, htranspose (η xs), hη]

end Langlands.RealCoveringGroups
