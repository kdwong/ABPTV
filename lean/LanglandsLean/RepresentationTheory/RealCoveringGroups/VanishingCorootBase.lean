import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterCentralizer
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import Mathlib.LinearAlgebra.Basis.Basic

/-! # The base of the root system selected by a dominant coroot functional -/

noncomputable section

open RootPairing

namespace Langlands.RootData

variable {ι κ M N M' N' : Type*}
  [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  [AddCommGroup M'] [Module ℝ M'] [AddCommGroup N'] [Module ℝ N']

set_option backward.isDefEq.respectTransparency false in
private theorem mem_closure_or_neg_of_mem_span_of_base
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [DecidableEq ι] (s : Finset ι) (u : ι → V) (T : Set ι) (hT : T ⊆ s)
    (e : κ ↪ ι) (v : κ → W) (j : W →ₗ[ℝ] V) (hj : Function.Injective j)
    (hv : ∀ k, j (v k) = u (e k)) (himage : T ⊆ Set.range e)
    (g : Module.Basis s ℝ V) (hg : ∀ i : s, g i = u i)
    (k : κ) (f : ι → ℕ)
    (hsum : u (e k) = ∑ i ∈ s, f i • u i ∨ u (e k) = - ∑ i ∈ s, f i • u i)
    (hspan : u (e k) ∈ Submodule.span ℝ (u '' T)) :
    v k ∈ AddSubmonoid.closure (v '' (e ⁻¹' T)) ∨
      -v k ∈ AddSubmonoid.closure (v '' (e ⁻¹' T)) := by
  classical
  let x : V := ∑ i ∈ s, f i • u i
  have hx : x ∈ Submodule.span ℝ (u '' T) := by
    rcases hsum with h | h
    · change u (e k) = x at h
      rwa [← h]
    · change u (e k) = -x at h
      rw [h] at hspan
      exact (Submodule.neg_mem_iff _).mp hspan
  let T' : Set s := Subtype.val ⁻¹' T
  have him : g '' T' = u '' T := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, (hg i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hT hi⟩, hi, hg ⟨i, hT hi⟩⟩
  have hzero (i : ι) (hi : i ∈ s) (hiT : i ∉ T) : f i = 0 := by
    let a : s := ⟨i, hi⟩
    have hrepr : g.repr x a = (f i : ℝ) := by
      change g.repr (∑ l ∈ s, f l • u l) a = (f i : ℝ)
      rw [← Finset.sum_attach]
      simp only [← hg, map_sum, map_nsmul, Module.Basis.repr_self,
        Finsupp.finsetSum_apply, Finsupp.nsmul_apply, Finsupp.single_apply]
      rw [Finset.sum_eq_single a]
      · simp [a, nsmul_eq_mul]
      · intro l hl hla
        simp [hla]
      · simp
    have hsupp : (↑(g.repr x).support : Set s) ⊆ T' :=
      g.mem_span_image.mp (by rwa [him])
    by_contra hne
    apply hiT
    exact hsupp (Finsupp.mem_support_iff.mpr (by rw [hrepr]; exact_mod_cast hne))
  let U := AddSubmonoid.closure (v '' (e ⁻¹' T))
  have hmem : x ∈ U.map j.toAddMonoidHom := by
    apply AddSubmonoid.sum_mem
    intro i hi
    by_cases hiT : i ∈ T
    · obtain ⟨l, rfl⟩ := himage hiT
      have hvl : v l ∈ U := AddSubmonoid.subset_closure (Set.mem_image_of_mem v hiT)
      have hul : u (e l) ∈ U.map j.toAddMonoidHom :=
        AddSubmonoid.mem_map.mpr ⟨v l, hvl, hv l⟩
      exact nsmul_mem hul _
    · simp [hzero i hi hiT]
  obtain ⟨y, hy, hyx⟩ := AddSubmonoid.mem_map.mp hmem
  change j y = x at hyx
  rcases hsum with h | h
  · left
    exact hj (hyx.trans (h.symm.trans (hv k).symm)) ▸ hy
  · right
    have he : y = -v k := hj (by rw [hyx, map_neg, hv, h, neg_neg])
    exact he ▸ hy

set_option backward.isDefEq.respectTransparency false in
private theorem linearIndepOn_preimage_of_map
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (u : ι → V) (v : κ → W) (e : κ ↪ ι) (s : Set ι)
    (l : W →ₗ[ℝ] V) (hl : Function.Injective l)
    (hlv : ∀ a, l (v a) = u (e a)) (hu : LinearIndepOn ℝ u s) :
    LinearIndepOn ℝ v (e ⁻¹' s) := by
  have heS : e '' (e ⁻¹' s) ⊆ s := by
    rintro _ ⟨a, ha, rfl⟩
    exact ha
  have h := (hu.mono heS).comp_of_image e.injective.injOn
  apply (l.linearIndepOn_iff_of_injOn hl.injOn).mp
  simpa only [Function.comp_def, hlv] using h

set_option backward.isDefEq.respectTransparency false in
/-- For a root and coroot embedding, assume the image coroots lie in the real
span of the ambient simple coroots in the image. The corresponding simple
roots form a base of the embedded root system.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_base_of_coroots_in_span
    [Fintype ι] {P : RootPairing ι ℝ M N} [P.IsRootSystem] [P.IsAnisotropic]
    {Q : RootPairing κ ℝ M' N'} (b : P.Base) (e : κ ↪ ι)
    (j : M' →ₗ[ℝ] M) (k : N' →ₗ[ℝ] N)
    (hj : Function.Injective j) (hk : Function.Injective k)
    (hroot : ∀ a, j (Q.root a) = P.root (e a))
    (hcoroot : ∀ a, k (Q.coroot a) = P.coroot (e a)) :
    let T : Set ι := {i ∈ b.support | i ∈ Set.range e}
    (∀ a, P.coroot (e a) ∈ Submodule.span ℝ (P.coroot '' T)) →
    ∃ c : Q.Base, ∀ a, a ∈ c.support ↔ e a ∈ b.support := by
  classical
  intro T hC
  have hT : T ⊆ b.support := fun _ hi ↦ hi.1
  have hTe : T ⊆ Set.range e := fun _ hi ↦ hi.2
  have hpre : e ⁻¹' T = e ⁻¹' (b.support : Set ι) := by
    ext a
    change (e a ∈ b.support ∧ e a ∈ Set.range e) ↔ _
    exact and_iff_left (Set.mem_range_self a)
  have hR (a : κ) : P.root (e a) ∈ Submodule.span ℝ (P.root '' T) := by
    let E := P.PolarizationEquiv.symm
    have hle : (Submodule.span ℝ (P.coroot '' T)).map E.toLinearMap ≤
        Submodule.span ℝ (P.root '' T) := by
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      change P.PolarizationEquiv.symm (P.coroot i) ∈ _
      rw [P.polarizationEquiv_symm_apply_coroot]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    have hm := hle (Submodule.mem_map_of_mem (f := E.toLinearMap) (hC a))
    change P.PolarizationEquiv.symm (P.coroot (e a)) ∈ Submodule.span ℝ (P.root '' T) at hm
    rw [P.polarizationEquiv_symm_apply_coroot] at hm
    exact (Submodule.smul_mem_iff _ (div_ne_zero two_ne_zero
      (IsAnisotropic.rootForm_root_ne_zero (P := P) (e a)))).mp hm
  let S : Finset κ := (b.support.preimage e e.injective.injOn)
  have hS (a : κ) : a ∈ S ↔ e a ∈ b.support := Finset.mem_preimage
  have hSR : (S : Set κ) = e ⁻¹' T := by
    rw [hpre]
    ext a
    exact hS a
  have hS' : (S : Set κ) = e ⁻¹' (b.support : Set ι) := hSR.trans hpre
  let c : Q.Base :=
    { support := S
      linearIndepOn_root := by
        rw [hS']
        exact linearIndepOn_preimage_of_map P.root Q.root e _ j hj hroot b.linearIndepOn_root
      linearIndepOn_coroot := by
        rw [hS']
        exact linearIndepOn_preimage_of_map P.coroot Q.coroot e _ k hk hcoroot b.linearIndepOn_coroot
      root_mem_or_neg_mem := fun a ↦ by
        rw [hSR]
        obtain ⟨f, _, hf⟩ := b.exists_root_eq_sum_nat_or_neg (e a)
        exact mem_closure_or_neg_of_mem_span_of_base b.support P.root T hT e Q.root j hj hroot
          hTe b.toWeightBasis b.toWeightBasis_apply a f hf (hR a)
      coroot_mem_or_neg_mem := fun a ↦ by
        rw [hSR]
        obtain ⟨f, _, hf⟩ := b.flip.exists_root_eq_sum_nat_or_neg (e a)
        exact mem_closure_or_neg_of_mem_span_of_base b.support P.coroot T hT e Q.coroot k hk hcoroot
          hTe b.toCoweightBasis b.toCoweightBasis_apply a f hf (hC a) }
  exact ⟨c, hS⟩

set_option backward.isDefEq.respectTransparency false in
/-- Suppose a root system is identified, by injective root and coroot
maps, with the roots whose coroots are killed by a dominant functional.
The retained ambient simple roots then form a base of that system.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_base_of_vanishing_coroots
    [Fintype ι] {P : RootPairing ι ℝ M N} [P.IsRootSystem] [P.IsAnisotropic]
    {Q : RootPairing κ ℝ M' N'} (b : P.Base) (ν : N →ₗ[ℝ] ℂ)
    (hdom : ∀ i ∈ b.support, 0 ≤ (ν (P.coroot i)).im)
    (e : κ ↪ ι) (himage : Set.range e = {i | (ν (P.coroot i)).im = 0})
    (j : M' →ₗ[ℝ] M) (k : N' →ₗ[ℝ] N)
    (hj : Function.Injective j) (hk : Function.Injective k)
    (hroot : ∀ a, j (Q.root a) = P.root (e a))
    (hcoroot : ∀ a, k (Q.coroot a) = P.coroot (e a)) :
    ∃ c : Q.Base, ∀ a, a ∈ c.support ↔ e a ∈ b.support := by
  apply exists_base_of_coroots_in_span b e j k hj hk hroot hcoroot
  intro a
  have ha : e a ∈ Set.range e := Set.mem_range_self a
  rw [himage] at ha
  simpa only [himage, Set.mem_setOf_eq] using
    (Langlands.RealCoveringGroups.coroot_mem_span_vanishing_simple_iff b ν hdom (e a)).mpr ha

end Langlands.RootData
