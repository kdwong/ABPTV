import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeALevelTwoCompactIntertwiner
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeARankOneFourierMoments
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothInducedCompactAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSubrepresentationDifferential

/-! # Compact rank-one bijectivity at nonsingular real parameters -/

noncomputable section

open MeasureTheory Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
  (C : Subgroup K) (r : ℝ → K)

local notation "P" => smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K)
  C.subtype (Representation.trivial ℂ C ℂ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Nonvanishing of all even Fourier coefficients makes the integral
operator bijective on the full smooth compact-finite space.

Blueprint: unitary_shimura.type_a_compact_rank_one_bijection
-/
theorem compact_kernel_bijective_of_nonzero_even_coefficients
    (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t)
    (hperiod : r (2 * Real.pi) = 1) (hpi : r Real.pi ∈ C) (kernel : ℝ → ℂ)
    (hcoeff : ∀ m : ℤ, Even m →
      (∫ t in (0 : ℝ)..Real.pi, kernel t *
        Complex.exp ((↑(-(m : ℝ) * t) : ℂ) * Complex.I)) ≠ 0)
    (T : (P).toRepresentation.IntertwiningMap (P).toRepresentation)
    (hT : ∀ (f : (P).toSubmodule) (u : K), (T f).val.val u =
      ∫ t in (0 : ℝ)..Real.pi, kernel t * f.val.val (r t * u)) :
    Function.Bijective T := by
  let S := P
  change Function.Bijective (T : S.toSubmodule → S.toSubmodule)
  let : AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ)
    (M := coindV C.subtype (Representation.trivial ℂ C ℂ)) S.toSubmodule
  let : Module ℝ S.toSubmodule := Module.restrictScalars ℝ ℂ S.toSubmodule
  let : IsScalarTower ℝ ℂ S.toSubmodule := IsScalarTower.restrictScalars ℝ ℂ S.toSubmodule
  have hS : IsSmoothLocallyFinite (I := I) S.toRepresentation :=
    isSmoothLocallyFinite_smoothFiniteCoinduced I I (MonoidHom.id K) C.subtype
      (Representation.trivial ℂ C ℂ) contMDiff_id
  have hmaps {V : Type _} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
      (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
      (hμ : IsSmoothFiniteRepresentation (I := I) hV μ) :
      Function.Bijective (fun f : μ.IntertwiningMap S.toRepresentation ↦ T.comp f) :=
    compact_kernel_bijective_of_evenRotationWeights I C r hr h0 hadd hperiod hpi
      hV μ hμ kernel (fun m hm _ ↦ hcoeff m hm) T hT
  have hker (f : S.toSubmodule) (hf : T f = 0) : f = 0 := by
    obtain ⟨U, hfU, hU, hμ⟩ := hS f
    let i : U.toRepresentation.IntertwiningMap S.toRepresentation :=
      ⟨U.toSubmodule.subtype, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
    let a : U.toSubmodule := ⟨f, hfU⟩
    let g : U.toRepresentation.IntertwiningMap S.toRepresentation := T.comp i
    have hga : g a = 0 := hf
    let W : Subrepresentation U.toRepresentation := g.ker
    let j : W.toRepresentation.IntertwiningMap U.toRepresentation :=
      ⟨W.toSubmodule.subtype, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
    let : AddCommGroup U.toSubmodule := Submodule.addCommGroup (R := ℂ)
      (M := S.toSubmodule) U.toSubmodule
    let : Module ℝ U.toSubmodule := Module.restrictScalars ℝ ℂ U.toSubmodule
    let : IsScalarTower ℝ ℂ U.toSubmodule := IsScalarTower.restrictScalars ℝ ℂ U.toSubmodule
    let : AddCommGroup W.toSubmodule := Submodule.addCommGroup (R := ℂ)
      (M := U.toSubmodule) W.toSubmodule
    let : Module ℝ W.toSubmodule := Module.restrictScalars ℝ ℂ W.toSubmodule
    let : IsScalarTower ℝ ℂ W.toSubmodule := IsScalarTower.restrictScalars ℝ ℂ W.toSubmodule
    let : Module.Finite ℂ U.toSubmodule := hU
    have hW : Module.Finite ℂ W.toSubmodule := inferInstance
    have hWμ : IsSmoothFiniteRepresentation (I := I) hW W.toRepresentation := by
      exact isSmoothFiniteRepresentation_of_injective_intertwining hU hW
        U.toRepresentation W.toRepresentation hμ j.toLinearMap Subtype.val_injective
        (fun _ _ ↦ rfl)
    have hzero : T.comp (i.comp j) = T.comp (0 : W.toRepresentation.IntertwiningMap S.toRepresentation) := by
      apply DFunLike.ext
      intro w
      change g w.val = T (0 : S.toSubmodule)
      rw [map_zero]
      exact w.property
    have hι := (hmaps hW W.toRepresentation hWμ).injective hzero
    exact DFunLike.congr_fun hι (⟨a, hga⟩ : W.toSubmodule)
  refine ⟨fun f g h ↦ sub_eq_zero.mp (hker (f - g) (by rw [map_sub, h, sub_self])), ?_⟩
  intro f
  obtain ⟨U, hf, hU, hμ⟩ := hS f
  let : AddCommGroup U.toSubmodule := Submodule.addCommGroup (R := ℂ)
    (M := S.toSubmodule) U.toSubmodule
  let : Module ℝ U.toSubmodule := Module.restrictScalars ℝ ℂ U.toSubmodule
  let : IsScalarTower ℝ ℂ U.toSubmodule := IsScalarTower.restrictScalars ℝ ℂ U.toSubmodule
  let i : U.toRepresentation.IntertwiningMap S.toRepresentation :=
    ⟨U.toSubmodule.subtype, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
  obtain ⟨j, hj⟩ := (hmaps hU U.toRepresentation hμ).surjective i
  exact ⟨j ⟨f, hf⟩, DFunLike.congr_fun hj (⟨f, hf⟩ : U.toSubmodule)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The compact sine operator is bijective off the positive odd
integers, with no bound on the compact rotation weights.

Blueprint: unitary_shimura.type_a_compact_rank_one_bijection
-/
theorem compact_realSineKernel_bijective_of_not_odd
    (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t)
    (hperiod : r (2 * Real.pi) = 1) (hpi : r Real.pi ∈ C)
    {s : ℝ} (hs : 0 < s) (hodd : ∀ j : ℕ, s ≠ 2 * (j : ℝ) + 1)
    (T : (P).toRepresentation.IntertwiningMap (P).toRepresentation)
    (hT : ∀ (f : (P).toSubmodule) (u : K), (T f).val.val u =
      ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) * f.val.val (r t * u)) :
    Function.Bijective T := by
  apply compact_kernel_bijective_of_nonzero_even_coefficients I C r hr h0 hadd hperiod hpi
    (fun t ↦ ((Real.sin t ^ (s - 1) : ℝ) : ℂ)) _ T hT
  intro m hm
  change realSineKernelFourierMoment s (-(m : ℝ)) ≠ 0
  obtain ⟨j, hj⟩ := hm
  rw [hj, Int.cast_add]
  cases j with
  | ofNat a =>
    change realSineKernelFourierMoment s (-((a : ℝ) + (a : ℝ))) ≠ 0
    simpa only [two_mul] using
      (realSineKernelFourierMoment_even_ne_zero_iff hs a).2.mpr (fun j _ ↦ hodd j)
  | negSucc a =>
    have he : -((Int.negSucc a : ℝ) + (Int.negSucc a : ℝ)) = 2 * ((a + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [he]
    exact (realSineKernelFourierMoment_even_ne_zero_iff hs (a + 1)).1.mpr (fun j _ ↦ hodd j)

end Langlands.RealCoveringGroups
