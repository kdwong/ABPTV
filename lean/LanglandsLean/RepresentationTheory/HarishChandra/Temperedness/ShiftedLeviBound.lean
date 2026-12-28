import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.BruhatExpansion
import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.BruhatShift
import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedExponents
import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.FilteredWeight

/-! # The strict estimate for a general Bruhat expansion -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups

open HarishChandra.Jacquet

variable {ι X Y D E : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P : RootPairing ι ℝ X Y} [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]
  {b : P.Base} {J : Set ι} {ξ ρM : X} {x : Dual ℝ X} {m : ι → ℝ}
  [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]
  [Fintype J] {A : End ℂ D} {H : Dual ℝ X → End ℂ E} {N : Set (End ℂ E)}
  [Module.Finite ℂ (Submodule.span ℂ N)] [Module.Finite ℂ (E ⧸ power N 1)]
  (hξ : IsParabolicallyPositive P b J (P.toLinearMap ξ))
  (hx : IsParabolicallyPositive P.flip b.flip J x)
  (hm : ∀ (v : P.weylGroup) i, m (P.weylGroupToPerm v i) = m i)

  (ht : HasTemperedExponents P J ρM H N)
  (hc : ∀ i j v, H i (H j v) = H j (H i v))
  (hN : ∀ Z ∈ N, ∃ (i : ι) (c : ℝ), 0 < c ∧ b.IsPos i ∧ P.coroot i ∈ Submodule.span ℝ (P.coroot '' J) ∧
    ∀ y : Dual ℝ X, ∀ v, H y (Z v) - Z (H y v) = ((c * y (P.root i) : ℝ) : ℂ) • Z v)

include hξ hx hm ht hc hN

set_option maxHeartbeats 850000 in
/-- The transported ordinary Levi criterion gives the strict bound
on generalized weights in a shifted image.

Blueprint: unitary_shimura.shifted_levi_bound
-/
theorem IsShiftedLeviMap.bound {U : Submodule ℂ (Dual ℂ D)} {j : Dual ℂ E →ₗ[ℂ] Dual ℂ D}
    (hU : ∀ v ∈ U, (-A.dualMap) v ∈ U)
    (h : IsShiftedLeviMap P b J m ξ ρM x H N A U j) :
    (torsion N).map j ≤ Submodule.span ℂ {v | ∃ μ : ℂ, μ.re < x ξ - x (restrictedHalfSum P b m) ∧
      ∃ k : ℕ, ((-A.dualMap - μ • 1) ^ k) v ∈ U} := by
  obtain ⟨w,β,δ,hw,hp,hn,hd,hj⟩ := h
  let y := x.comp (P.weylGroupRootRep w)
  have hs : ∀ Z ∈ N, H y * Z - Z * H y ∈ Submodule.span ℂ N := by
    intro Z hz
    obtain ⟨i,c,_,_,_,he⟩ := hN Z hz
    rw [show H y * Z - Z * H y = ((c * y (P.root i) : ℝ) : ℂ) • Z from LinearMap.ext (he y)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hz)
  refine torsion_image hs hU j hj ?_
  intro f hf hF μ k hk
  have hμ := ht.torsion_bound hc hN hξ.1
    (fun i hi ↦ hx.nonneg ((Base.isPos_flip_iff P b i).mpr hi)) hw hf hF k hk
  have he := bruhat_shift hξ hx hm hw hμ β hp hn
  rw [Complex.add_re,hd]
  linarith

/-- The weight estimate on every successive quotient is a consequence
of the generation and grading properties of the Bruhat expansion.

Blueprint: unitary_shimura.shifted_levi_bound
-/
theorem HasBruhatExpansion.weights {N₀ : Set (End ℂ D)} {U : Submodule ℂ D}
    (h : HasBruhatExpansion P b J m ξ ρM x H N A N₀ U)
    {χ : ℂ} (hχ : χ.re = x (restrictedHalfSum P b m) - x ξ) :
    ∃ (F : ℕ → Submodule ℂ (Dual ℂ D)) (s : ℕ),
      torsion N₀ ≤ F s ∧ (∀ f ∈ F 0, ∀ v ∈ U, f v = 0) ∧
      ∀ i < s, F (i+1) ≤ Submodule.span ℂ {v | ∃ μ : ℂ, μ.re < -χ.re ∧
        ∃ k : ℕ, ((-A.dualMap - μ • 1) ^ k) v ∈ F i} := by
  obtain ⟨F,s,hF,h₀,hA,he⟩ := h
  refine ⟨F,s,hF,h₀,fun i hi ↦ ?_⟩
  rw [hχ,neg_sub]
  refine (he i hi).2.trans (sup_le ?_ (iSup_le fun j ↦
    j.property.bound hξ hx hm ht hc hN (hA _ hi.le)))
  intro v hv
  refine Submodule.subset_span ⟨-χ-1,?_,0,by rw [pow_zero,End.one_apply]; exact hv⟩
  rw [Complex.sub_re,Complex.one_re,Complex.neg_re,hχ,neg_sub]
  exact sub_lt_self _ one_pos

end Langlands.RealCoveringGroups
