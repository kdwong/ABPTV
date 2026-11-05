import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootRotations
import LieGroups.Manifold.SubmersionDifferential
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Connected.Clopen
import TauCeti.Geometry.Lie.InvariantVectorField.Basic

/-!
# Generation by curves with spanning tangent vectors

Products of the given curves give a map into the algebraically generated
subgroup. Its differential is surjective, so the subgroup contains an
identity neighborhood and is the identity component.
-/

noncomputable section

open scoped ContDiff Manifold Topology
open Filter

namespace Langlands.RealCoveringGroups

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]

/-- The tangent of a product of two curves through the identity is the
sum of their tangents.

Blueprint: unitary_shimura.compact_rotation_generation
-/
theorem mfderiv_mul_at_zero_apply {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f g : P → K} (hf : ContMDiff 𝓘(ℝ, P) I ∞ f) (hg : ContMDiff 𝓘(ℝ, P) I ∞ g)
    (hf₀ : f 0 = 1) (hg₀ : g 0 = 1) (v : P) :
    @Eq E (mfderiv 𝓘(ℝ, P) I (fun p ↦ f p * g p) 0 v)
      ((fun a b : E ↦ a + b) (mfderiv 𝓘(ℝ, P) I f 0 v)
        (mfderiv 𝓘(ℝ, P) I g 0 v)) := by
  let : LieGroup I 1 K := LieGroup.of_le (n := ∞) (by simp)
  have hfd := hf.mdifferentiableAt (x := (0 : P)) (by simp)
  have hgd := hg.mdifferentiableAt (x := (0 : P)) (by simp)
  have hmul : MDifferentiableAt (I.prod I) I (fun p : K × K ↦ p.1 * p.2) (1, 1) :=
    (contMDiff_mul I ∞).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply_of_eq (0 : P) hmul (hfd.prodMk hgd)
    (Prod.ext hf₀ hg₀) v
  have hp : @Eq (E × E) (mfderiv 𝓘(ℝ, P) (I.prod I) (fun p ↦ (f p, g p)) 0 v)
      (mfderiv 𝓘(ℝ, P) I f 0 v, mfderiv 𝓘(ℝ, P) I g 0 v) := by
    rw [mfderiv_prodMk hfd hgd]
    rfl
  exact h.trans ((congrArg (fun z : E × E ↦
    (mfderiv (I.prod I) I (fun p : K × K ↦ p.1 * p.2) (1, 1) z : E)) hp).trans
    (mfderiv_mul_apply_one (I := I) _ _))

private def tangentInModel (γ : ℝ → K) : E := mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)

private theorem list_prod_curves_mfderiv_at_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h₀ : ∀ i, γ i 0 = 1) (l : List ι) (hl : l.Nodup) :
    let f (x : ι → ℝ) := (l.map fun i ↦ γ i (x i)).prod
    ContMDiff 𝓘(ℝ, ι → ℝ) I ∞ f ∧ f 0 = 1 ∧
      ∀ v : ι → ℝ, @Eq E (mfderiv 𝓘(ℝ, ι → ℝ) I f 0 v)
        (∑ i ∈ l.toFinset, v i • tangentInModel (I := I) (γ i)) := by
  induction l with
  | nil =>
    refine ⟨contMDiff_const, rfl, fun v ↦ ?_⟩
    calc
      _ = (0 : E) := by
        change @Eq E (mfderiv 𝓘(ℝ, ι → ℝ) I (fun _ ↦ (1 : K)) 0 v) 0
        exact congrArg (fun L : (ι → ℝ) →L[ℝ] E ↦ L v)
          (hasMFDerivAt_const (I := 𝓘(ℝ, ι → ℝ)) (I' := I) (1 : K) (0 : ι → ℝ)).mfderiv
      _ = _ := Finset.sum_empty.symm
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.mp hl
    let f (x : ι → ℝ) := (l.map fun j ↦ γ j (x j)).prod
    obtain ⟨hf, hf₀, hfd⟩ := ih hl'
    change ContMDiff 𝓘(ℝ, ι → ℝ) I ∞ f at hf
    change f 0 = 1 at hf₀
    change ∀ v : ι → ℝ, @Eq E (mfderiv 𝓘(ℝ, ι → ℝ) I f 0 v)
      (∑ j ∈ l.toFinset, v j • tangentInModel (I := I) (γ j)) at hfd
    let p : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    let g : (ι → ℝ) → K := γ i ∘ p
    have hg : ContMDiff 𝓘(ℝ, ι → ℝ) I ∞ g := (hs i).comp p.contMDiff
    have hg₀ : g 0 = 1 := h₀ i
    refine ⟨hg.mul hf, by
      change g 0 * f 0 = 1
      rw [hg₀, hf₀, one_mul],
      ?_⟩
    intro v
    have hp' : ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ℝ) ∞ p := p.contMDiff
    have hc := mfderiv_comp_apply_of_eq (0 : ι → ℝ)
      ((hs i).mdifferentiableAt (by simp)) (hp'.mdifferentiableAt (by simp)) (map_zero p) v
    have hp : mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ℝ) p 0 = p :=
      p.hasFDerivAt.hasMFDerivAt.mfderiv
    rw [hp] at hc
    have hd : @Eq E (mfderiv 𝓘(ℝ, ι → ℝ) I g 0 v)
        (v i • tangentInModel (I := I) (γ i)) := by
      change @Eq E _ _ at hc
      change @Eq E (mfderiv 𝓘(ℝ, ι → ℝ) I g 0 v)
        (mfderiv 𝓘(ℝ, ℝ) I (γ i) 0 (v i)) at hc
      refine hc.trans ?_
      let D : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I (γ i) 0
      change D (v i) = v i • D 1
      calc
        D (v i) = D (v i • (1 : ℝ)) := congrArg D (mul_one _).symm
        _ = _ := D.map_smul _ _
    change @Eq E (mfderiv 𝓘(ℝ, ι → ℝ) I (fun x ↦ g x * f x) 0 v) _
    rw [mfderiv_mul_at_zero_apply hg hf hg₀ hf₀, hd, hfd, List.toFinset_cons,
      Finset.sum_insert (by simpa using hi)]

variable [FiniteDimensional ℝ E]

/-- A smooth map from a complete normed real vector space to a finite-dimensional
Lie group has an identity neighbourhood in its image if it sends zero to the
identity and has surjective differential there.

Blueprint: unitary_shimura.compact_rotation_generation
-/
theorem range_mem_nhds_of_surjective_mfderiv
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {f : P → K} (hf : ContMDiff 𝓘(ℝ, P) I ∞ f) (hf₀ : f 0 = 1)
    (hsurj : Function.Surjective (mfderiv 𝓘(ℝ, P) I f 0)) :
    Set.range f ∈ 𝓝 (1 : K) := by
  let e := extChartAt I (1 : K)
  let g := e ∘ f
  have he : ContMDiffAt I 𝓘(ℝ, E) ∞ e 1 := contMDiffAt_extChartAt
  have he' : ContMDiffAt I 𝓘(ℝ, E) ∞ e (f 0) := hf₀ ▸ he
  have hg : ContDiffAt ℝ ∞ g 0 := (he'.comp (0 : P) hf.contMDiffAt).contDiffAt
  have hd : mfderiv 𝓘(ℝ, P) 𝓘(ℝ, E) g 0 = mfderiv 𝓘(ℝ, P) I f 0 := by
    rw [mfderiv_comp (I' := I) (0 : P) (he'.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)), hf₀, mfderiv_extChartAt_self]
    rfl
  have hsurj' : Function.Surjective (fderiv ℝ g 0) := by
    rw [← mfderiv_eq_fderiv, hd]
    exact hsurj
  obtain ⟨s, hs₀, hs, hgs⟩ := LieGroups.Manifold.exists_contDiffAt_localSection_of_surjective
    hg (hg.differentiableAt (by simp)).hasFDerivAt (by simp) hsurj'
  have he₁ : g 0 = e 1 := congrArg e hf₀
  have hsrc : e.source ∈ 𝓝 (1 : K) :=
    (isOpen_extChartAt_source (I := I) (1 : K)).mem_nhds (mem_extChartAt_source _)
  have hfs : ∀ᶠ y in 𝓝 (g 0), f (s y) ∈ e.source :=
    (hf.continuous.continuousAt.comp hs.continuousAt).preimage_mem_nhds
      (by simpa only [Function.comp_apply, hs₀, hf₀] using hsrc)
  have ht : Tendsto e (𝓝 (1 : K)) (𝓝 (g 0)) := he₁.symm ▸ he.continuousAt
  filter_upwards [hsrc, ht.eventually hfs, ht.eventually hgs] with x hx hfx hex
  exact ⟨s (e x), e.injOn hfx hx hex⟩

/-- The ordered product of a finite family of smooth curves through the identity
has an identity neighborhood in its image if their derivatives at zero span the
tangent space. Each curve is used once in the given order. -/
theorem range_list_prod_curves_mem_nhds_of_span_eq_top {ι : Type*} [Fintype ι]
    (γ : ι → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h₀ : ∀ i, γ i 0 = 1) (l : List ι) (hl : l.Nodup) (hmem : ∀ i, i ∈ l)
    (hspan : Submodule.span ℝ (Set.range fun i ↦ rootCompactGenerator (I := I) (γ i) (h₀ i)) =
      ⊤) :
    Set.range (fun x : ι → ℝ ↦ (l.map fun i ↦ γ i (x i)).prod) ∈ 𝓝 (1 : K) := by
  classical
  let f (x : ι → ℝ) := (l.map fun i ↦ γ i (x i)).prod
  obtain ⟨hf, hf₀, hd⟩ := list_prod_curves_mfderiv_at_zero γ hs h₀ l hl
  have hfin : l.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun i ↦ by simpa using hmem i)
  let d : (ι → ℝ) →ₗ[ℝ] GroupLieAlgebra I K := (mfderiv 𝓘(ℝ, ι → ℝ) I f 0).toLinearMap
  have hdtop : d.range = ⊤ := by
    apply eq_top_iff.mpr
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    change @Eq E (mfderiv 𝓘(ℝ, ι → ℝ) I f 0 (Pi.single i 1)) (tangentInModel (I := I) (γ i))
    rw [hd, hfin, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_smul]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_smul]
    · simp
  exact range_mem_nhds_of_surjective_mfderiv hf hf₀ (LinearMap.range_eq_top.mp hdtop)

/-- Smooth curves through the identity whose tangent vectors span generate
the identity component as an abstract group.

Blueprint: unitary_shimura.compact_rotation_generation
-/
theorem closure_curves_eq_connectedComponentOfOne [IsTopologicalGroup K] {ι : Type*} [Fintype ι]
    (γ : ι → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h₀ : ∀ i, γ i 0 = 1)
    (hspan : Submodule.span ℝ (Set.range fun i ↦ rootCompactGenerator (I := I) (γ i) (h₀ i)) =
      ⊤) :
    Subgroup.closure (Set.range fun p : ι × ℝ ↦ γ p.1 p.2) =
      Subgroup.connectedComponentOfOne K := by
  classical
  let S := Subgroup.closure (Set.range fun p : ι × ℝ ↦ γ p.1 p.2)
  let l := (Finset.univ : Finset ι).toList
  have hnhds := range_list_prod_curves_mem_nhds_of_span_eq_top γ hs h₀ l
    (Finset.nodup_toList _) (fun i ↦ Finset.mem_toList.mpr (Finset.mem_univ i)) hspan
  have hopen : IsOpen (S : Set K) := S.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset hnhds
    (by
      rintro _ ⟨x, rfl⟩
      apply S.list_prod_mem
      rintro _ hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact Subgroup.subset_closure ⟨(i, x i), rfl⟩))
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨i, t⟩, rfl⟩
    have hp : IsPreconnected (Set.range (γ i)) := isPreconnected_range (hs i).continuous
    exact hp.subset_connectedComponent ⟨0, h₀ i⟩ ⟨t, rfl⟩
  · exact IsClopen.connectedComponent_subset ⟨S.isClosed_of_isOpen hopen, hopen⟩ S.one_mem

end Langlands.RealCoveringGroups
