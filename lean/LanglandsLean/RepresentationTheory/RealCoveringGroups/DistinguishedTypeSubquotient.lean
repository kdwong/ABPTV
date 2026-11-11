import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraActionRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteIntertwinerLifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteSubrepresentations
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The irreducible subquotient containing a compact type of multiplicity one

The algebra span of the type is finitely generated. The quotient by any
maximal proper submodule retains the type. Compact exactness then shows
that every proper submodule is contained in that maximal submodule.
-/

noncomputable section

open scoped Manifold ContDiff
namespace Langlands.RealCoveringGroups

variable {K U A V : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
  [Ring A] [Algebra ℂ A] (κ : K →* A)
  [AddCommGroup V] [Module ℂ V]
  [Module A V] [IsScalarTower ℂ A V] {τ : Representation ℂ K U}

private theorem finite_span_range [Module.Finite ℂ U] (f : U →ₗ[ℂ] V) :
    Module.Finite A (Submodule.span A (Set.range f)) := by
  classical
  let b := Module.finBasis ℂ U
  let S := Submodule.span A (Set.range fun i ↦ f (b i))
  have hS : Submodule.span A (Set.range f) = S := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨u, rfl⟩
      rw [← b.sum_repr u, map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul]
      exact (S.restrictScalars ℂ).smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.span_le.mpr (fun _ ⟨i, hi⟩ ↦ hi ▸ Submodule.subset_span ⟨b i, rfl⟩)
  rw [hS]
  exact Module.Finite.span_of_finite A (Set.finite_range _)

private theorem submodule_type_scalar
    {f : τ.IntertwiningMap (algebraActionRepresentation κ V)} (hf : f ≠ 0)
    (hdim : Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ V)) = 1)
    (S : Submodule A V) (a : τ.IntertwiningMap (algebraActionRepresentation κ S)) :
    ∃ c : ℂ, ∀ u, (a u : V) = c • f u := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' f hf).mp hdim
    ((algebraActionIntertwiner κ S.subtype).comp a)
  exact ⟨c, fun u ↦ (DFunLike.congr_fun hc u).symm⟩

private theorem span_le_of_nonzero_type
    {f : τ.IntertwiningMap (algebraActionRepresentation κ V)} (hf : f ≠ 0)
    (hdim : Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ V)) = 1)
    (S : Submodule A V) {a : τ.IntertwiningMap (algebraActionRepresentation κ S)}
    (ha : a ≠ 0) : Submodule.span A (Set.range f) ≤ S := by
  obtain ⟨c, hc⟩ := submodule_type_scalar κ hf hdim S a
  have hc₀ : c ≠ 0 := by
    intro h
    apply ha
    apply DFunLike.ext
    intro u
    apply Subtype.ext
    simpa [h] using hc u
  apply Submodule.span_le.mpr
  rintro _ ⟨u, rfl⟩
  have hu := (S.restrictScalars ℂ).smul_mem c⁻¹ (a u).property
  change c⁻¹ • (a u : V) ∈ S at hu
  rwa [hc u, smul_smul, inv_mul_cancel₀ hc₀, one_smul] at hu

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K]
  [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
  [Module ℝ V] [IsScalarTower ℝ ℂ V]

private theorem exists_nonzero_type_lift
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hV : IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κ V))
    {W : Type*} [AddCommGroup W] [Module ℂ W] [Module A W] [IsScalarTower ℂ A W]
    (q : V →ₗ[A] W) (hq : Function.Surjective q)
    {g : τ.IntertwiningMap (algebraActionRepresentation κ W)} (hg : g ≠ 0) :
    ∃ a : τ.IntertwiningMap (algebraActionRepresentation κ V),
      a ≠ 0 ∧ ∀ u, q (a u) = g u := by
  obtain ⟨a, ha⟩ :=
    exists_intertwining_lift_of_smoothLocallyFinite hτ hV (algebraActionIntertwiner κ q) hq g
  refine ⟨a, ?_, ha⟩
  intro h
  apply hg
  apply DFunLike.ext
  intro u
  simpa [h] using (ha u).symm

/-- A nonzero intertwiner from a finite-dimensional smooth compact representation
of multiplicity one generates an algebra submodule with a unique maximal
proper submodule. Its simple quotient retains multiplicity one. Every simple
subquotient of the ambient module containing the type is isomorphic to it.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
theorem exists_distinguished_type_subquotient
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hV : IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κ V))
    (f : τ.IntertwiningMap (algebraActionRepresentation κ V)) (hf : f ≠ 0)
    (hdim : Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ V)) = 1) :
    let P := Submodule.span A (Set.range f)
    ∃ N : Submodule A P,
      IsSimpleModule A (P ⧸ N) ∧
      Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ (P ⧸ N))) = 1 ∧
      (∀ S : Submodule A P, S ≠ ⊤ → S ≤ N) ∧
      (∀ (S : Submodule A V) (T : Submodule A S),
        IsSimpleModule A (S ⧸ T) →
        ∀ g : τ.IntertwiningMap (algebraActionRepresentation κ (S ⧸ T)), g ≠ 0 →
          Nonempty ((P ⧸ N) ≃ₗ[A] (S ⧸ T))) := by
  classical
  dsimp only
  let P := Submodule.span A (Set.range f)
  change ∃ N : Submodule A P, _
  have hf_mem (u : U) : f u ∈ P := Submodule.subset_span ⟨u, rfl⟩
  let fP : τ.IntertwiningMap (algebraActionRepresentation κ P) :=
    ⟨f.toLinearMap.codRestrict (P.restrictScalars ℂ) hf_mem,
      fun k ↦ by ext u; exact f.isIntertwining _ _ k u⟩
  have hfP (u : U) : (fP u : V) = f u := rfl
  have hgen : Submodule.span A (Set.range fP) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff P hf_mem).mpr rfl
  have hPtop (S : Submodule A P) (hS : ∀ u, fP u ∈ S) : S = ⊤ := by
    rw [eq_top_iff, ← hgen]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hS)
  have hPnonzero : fP ≠ 0 := by
    intro h
    apply hf
    apply DFunLike.ext
    intro u
    simpa [h] using (hfP u).symm
  have hPscalar (a : τ.IntertwiningMap (algebraActionRepresentation κ P)) :
      ∃ c : ℂ, c • fP = a := by
    obtain ⟨c, hc⟩ := submodule_type_scalar κ hf hdim P a
    refine ⟨c, DFunLike.ext _ _ (fun u ↦ Subtype.ext ?_)⟩
    exact (hc u).symm
  have hPdim : Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ P)) = 1 :=
    (finrank_eq_one_iff_of_nonzero' fP hPnonzero).mpr hPscalar
  have smooth_submodule (S : Submodule A V) :
      IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κ S) :=
    hV.of_injective (algebraActionIntertwiner κ S.subtype) Subtype.val_injective
  let : Module.Finite A P := finite_span_range f.toLinearMap
  have hP : Nontrivial P := by
    by_contra! h
    exact hPnonzero (DFunLike.ext _ _ (fun _ ↦ Subsingleton.elim _ _))
  obtain ⟨N, hN⟩ := IsCoatomic.exists_coatom (α := Submodule A P)
  let Q := P ⧸ N
  let L := Representation.IntertwiningMap.llcomp τ
    (algebraActionRepresentation κ P) (algebraActionRepresentation κ Q)
    (algebraActionIntertwiner κ N.mkQ)
  let fQ := L fP
  have hfQ : fQ ≠ 0 := by
    intro h
    apply hN.ne_top
    apply hPtop
    intro u
    have hu : N.mkQ (fP u) = 0 := DFunLike.congr_fun h u
    rw [← Submodule.ker_mkQ N]
    exact LinearMap.mem_ker.mpr hu
  have hQdim : Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ Q)) = 1 := by
    apply (finrank_eq_one_iff_of_nonzero' fQ hfQ).mpr
    intro g
    obtain ⟨a, ha⟩ := exists_intertwining_lift_of_smoothLocallyFinite hτ (smooth_submodule P)
      (algebraActionIntertwiner κ N.mkQ) N.mkQ_surjective g
    obtain ⟨c, hc⟩ := hPscalar a
    refine ⟨c, ?_⟩
    change c • L fP = g
    rw [← map_smul, hc]
    exact DFunLike.ext _ _ ha
  have hmax (S : Submodule A P) (hS : S ≠ ⊤) : S ≤ N := by
    by_contra hn
    let q := N.mkQ.comp S.subtype
    have hq : Function.Surjective q := by
      apply LinearMap.range_eq_top.mp
      rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_mkQ_eq_top]
      exact codisjoint_iff.mp (hN.not_le_iff_codisjoint.mp hn)
    have hSm : IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κ S) :=
      (smooth_submodule P).of_injective (algebraActionIntertwiner κ S.subtype) Subtype.val_injective
    obtain ⟨a, ha, _⟩ := exists_nonzero_type_lift κ hτ hSm q hq hfQ
    have hs := span_le_of_nonzero_type κ hPnonzero hPdim S ha
    exact hS (eq_top_iff.mpr (hgen ▸ hs))
  refine ⟨N, isSimpleModule_iff_isCoatom.mpr hN, hQdim, hmax, ?_⟩
  intro S T hST g hg
  obtain ⟨a, ha, hqa⟩ :=
    exists_nonzero_type_lift κ hτ (smooth_submodule S) T.mkQ T.mkQ_surjective hg
  have hPS := span_le_of_nonzero_type κ hf hdim S ha
  let r := T.mkQ.comp (Submodule.inclusion hPS)
  have hr : r ≠ 0 := by
    intro hr₀
    apply hg
    obtain ⟨c, hc⟩ := submodule_type_scalar κ hf hdim S a
    apply DFunLike.ext
    intro u
    change g u = 0
    have hu : a u = c • Submodule.inclusion hPS (fP u) := Subtype.ext (hc u)
    have hz : r (fP u) = 0 := DFunLike.congr_fun hr₀ (fP u)
    calc
      g u = T.mkQ (a u) := (hqa u).symm
      _ = c • r (fP u) := by
        rw [hu]
        exact (T.mkQ.restrictScalars ℂ).map_smul c (Submodule.inclusion hPS (fP u))
      _ = 0 := by rw [hz, smul_zero]
  have hsurj := LinearMap.surjective_of_ne_zero hr
  have hker := LinearMap.isCoatom_ker_of_surjective hsurj
  have heq : LinearMap.ker r = N :=
    ((hker.le_iff_eq hN.ne_top).mp (hmax _ hker.ne_top)).symm
  rw [← heq]
  exact ⟨r.quotKerEquivOfSurjective hsurj⟩

omit [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U] [Module ℝ V] [IsScalarTower ℝ ℂ V] in
/-- Existence of a simple subquotient containing the specified compact type
with multiplicity one and unique among simple subquotients containing it.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
def HasDistinguishedTypeSubquotient (τ : Representation ℂ K U) : Prop :=
  ∃ (P : Submodule A V) (N : Submodule A P),
    IsSimpleModule A (P ⧸ N) ∧
    Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ (P ⧸ N))) = 1 ∧
    ∀ (S : Submodule A V) (T : Submodule A S), IsSimpleModule A (S ⧸ T) →
      ∀ a : τ.IntertwiningMap (algebraActionRepresentation κ (S ⧸ T)), a ≠ 0 →
        Nonempty ((P ⧸ N) ≃ₗ[A] (S ⧸ T))

/-- Multiplicity one in a smooth locally finite module gives the distinguished
simple subquotient.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
theorem hasDistinguishedTypeSubquotient_of_finrank_eq_one
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hV : IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κ V))
    (hdim : Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ V)) = 1) :
    HasDistinguishedTypeSubquotient (V := V) κ τ := by
  have hpos : 0 < Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ V)) :=
    hdim.symm ▸ Nat.zero_lt_one
  let := Module.finite_of_finrank_pos hpos
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  obtain ⟨N, hN, hmult, _, huniq⟩ := exists_distinguished_type_subquotient κ hτ hV f hf hdim
  exact ⟨Submodule.span A (Set.range f), N, hN, hmult, huniq⟩

end Langlands.RealCoveringGroups
