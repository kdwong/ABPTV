import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeALevelTwoCompactIntertwiner
import Mathlib.Topology.Instances.Matrix

/-! # Continuity of the normalized compact rank-one operators -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The positive real normalized sine operators on a fixed level-two
compact multiplicity space extend continuously to the identity at zero.

Blueprint: unitary_shimura.type_a_level_two_compact_intertwiner
-/
theorem exists_continuousOn_compact_realSineKernel_normalized
    {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [LieGroup I ∞ K] [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (C : Subgroup K) (r : ℝ → K)
    (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t) (hperiod : r (2 * Real.pi) = 1)
    (hpi : r Real.pi ∈ C)
    (hconj : ∀ m : C,
      (∀ t : ℝ, r t * (m : K) = (m : K) * r t) ∨
      (∀ t : ℝ, r t * (m : K) = (m : K) * r (-t)))
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator r h0)).HasEigenvalue z → ‖z‖ ≤ 2) :
    let P := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K)
      C.subtype (Representation.trivial ℂ C ℂ)
    let W := μ.IntertwiningMap P.toRepresentation
    Module.Finite ℂ W ∧ ∃ F : ℝ → Module.End ℂ W, F 0 = 1 ∧
      (∀ (s : ℝ), 0 < s → ∀ T : P.toRepresentation.IntertwiningMap P.toRepresentation,
        (∀ (f : P.toSubmodule) (k : K), (T f).val.val k =
          ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) * f.val.val (r t * k)) →
        F s = (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ))⁻¹ •
          IntertwiningMap.llcomp μ P.toRepresentation P.toRepresentation T) ∧
      ∀ {n : Type*} [Fintype n] [DecidableEq n] (b : Module.Basis n ℂ W),
        ContinuousOn (fun s ↦ LinearMap.toMatrix b b (F s)) (Set.Ici 0) := by
  intro P W
  obtain ⟨T₁, hT₁, _, _⟩ :=
    exists_compact_realSineKernel_intertwiner I C r hr.continuous hadd hpi hconj
      (ν := 1) (by norm_num)
  let mass (s : ℝ) : ℂ := ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ)
  let L₁ : Module.End ℂ W := (mass 1)⁻¹ • IntertwiningMap.llcomp μ _ _ T₁
  let F (s : ℝ) : Module.End ℂ W :=
    (1 + (s : ℂ))⁻¹ • ((1 - (s : ℂ)) • 1 + (2 * (s : ℂ)) • L₁)
  have hden (s : ℝ) (hs : 0 ≤ s) : 1 + (s : ℂ) ≠ 0 := by
    exact_mod_cast (show 1 + s ≠ 0 by linarith)
  have heval (f : W) (v : V) (k : K) : (f (μ k v)).val.val 1 = (f v).val.val k := by
    have he := congrArg (fun g : P.toSubmodule ↦ g.val.val 1)
      (f.isIntertwining μ P.toRepresentation k v)
    change (f (μ k v)).val.val 1 = (f v).val.val (1 * k) at he
    simpa only [one_mul] using he
  let ev : W →ₗ[ℂ] (V →ₗ[ℂ] ℂ) :=
    { toFun := fun f ↦
        { toFun := fun v ↦ (f v).val.val 1
          map_add' := fun v w ↦ congrArg (fun g : P.toSubmodule ↦ g.val.val 1) (map_add f v w)
          map_smul' := fun a v ↦ congrArg (fun g : P.toSubmodule ↦ g.val.val 1) (map_smul f a v) }
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective ev := by
    intro f g h
    apply DFunLike.ext
    intro v
    apply Subtype.ext
    apply Subtype.ext
    funext k
    change (f v).val.val k = (g v).val.val k
    rw [← heval f v k, ← heval g v k]
    exact DFunLike.congr_fun h (μ k v)
  let _ := hV
  refine ⟨Module.Finite.of_injective ev hinj, F, by simp [F], ?_, ?_⟩
  · intro s hs T hT
    let L : Module.End ℂ W := (mass s)⁻¹ • IntertwiningMap.llcomp μ _ _ T
    change F s = L
    apply LinearMap.ext
    intro f
    apply DFunLike.ext
    intro v
    apply Subtype.ext
    apply Subtype.ext
    funext k
    change ((F s f) v).val.val k = ((L f) v).val.val k
    rw [← heval (F s f) v k, ← heval (L f) v k]
    let w := μ k v
    have h₁ : (mass 1)⁻¹ * (T₁ (f w)).val.val 1 =
        ((f w).val.val 1 + (f w).val.val (r (Real.pi / 2))) / 2 := by
      simpa only [Complex.ofReal_one, one_mul, one_add_one_eq_two] using
        compact_realSineKernel_normalized_comp_eval_of_levelTwo I C r hr h0 hadd hperiod hpi
          hV μ hμ hlevel (ν := 1) (by norm_num) T₁ hT₁ f w
    have h₂ := compact_realSineKernel_normalized_comp_eval_of_levelTwo I C r hr h0 hadd hperiod hpi
      hV μ hμ hlevel hs T hT f w
    change (1 + (s : ℂ))⁻¹ * ((1 - (s : ℂ)) * (f w).val.val 1 +
      (2 * (s : ℂ)) * ((mass 1)⁻¹ * (T₁ (f w)).val.val 1)) =
      (mass s)⁻¹ * (T (f w)).val.val 1
    rw [h₁, h₂]
    field_simp [hden s hs.le]
    ring
  · intro n _ _ b
    have hcoeff : ContinuousOn (fun s : ℝ ↦ (1 + (s : ℂ))⁻¹) (Set.Ici 0) :=
      (show Continuous (fun s : ℝ ↦ 1 + (s : ℂ)) by fun_prop).continuousOn.inv₀
        (fun s hs ↦ hden s hs)
    have hsum : Continuous (fun s : ℝ ↦
        (1 - (s : ℂ)) • LinearMap.toMatrix b b (1 : Module.End ℂ W) +
        (2 * (s : ℂ)) • LinearMap.toMatrix b b L₁) := by fun_prop
    simpa only [F, map_smul, map_add, Pi.smul_def'] using hcoeff.smul hsum.continuousOn

end Langlands.RealCoveringGroups
