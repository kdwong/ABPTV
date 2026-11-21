import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteIntertwinerLifting
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Additivity of compact multiplicity in an exact sequence

The intertwining space into the kernel identifies with the kernel of
postcomposition, and equivariant lifting supplies surjectivity.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

/-- The multiplicity space of the image is the linear range of
postcomposition when compact equivariant lifting applies.

Blueprint: unitary_shimura.smooth_locally_finite_intertwiner_lifting
-/
theorem intertwiningMap_equiv_postcompRange_of_smoothLocallyFinite
    {E H K U V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ K U} {ρ : Representation ℂ K V} {σ : Representation ℂ K W}
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hρ : IsSmoothLocallyFinite (I := I) ρ) (q : ρ.IntertwiningMap σ) :
    Nonempty ((τ.IntertwiningMap q.range.toRepresentation) ≃ₗ[ℂ]
      (Representation.IntertwiningMap.llcomp τ ρ σ q).range) := by
  let q' : ρ.IntertwiningMap q.range.toRepresentation :=
    ⟨q.toLinearMap.rangeRestrict, fun k ↦ LinearMap.ext fun v ↦
      Subtype.ext (q.isIntertwining ρ σ k v)⟩
  have hq' : Function.Surjective q' := by
    intro w
    obtain ⟨v, hv⟩ := w.property
    exact ⟨v, Subtype.ext hv⟩
  let j : q.range.toRepresentation.IntertwiningMap σ :=
    ⟨q.range.toSubmodule.subtype, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
  let Q := Representation.IntertwiningMap.llcomp τ ρ σ q
  let Q' := Representation.IntertwiningMap.llcomp τ ρ q.range.toRepresentation q'
  let J := Representation.IntertwiningMap.llcomp τ q.range.toRepresentation σ j
  have hQ' : Function.Surjective Q' := by
    intro f
    obtain ⟨a, ha⟩ := exists_intertwining_lift_of_smoothLocallyFinite hτ hρ q' hq' f
    exact ⟨a, DFunLike.ext _ _ ha⟩
  have hfac (f : τ.IntertwiningMap ρ) : J (Q' f) = Q f := DFunLike.ext _ _ fun _ ↦ rfl
  let T : (τ.IntertwiningMap q.range.toRepresentation) →ₗ[ℂ] Q.range :=
    J.codRestrict Q.range fun f ↦ by
      obtain ⟨a, rfl⟩ := hQ' f
      exact ⟨a, (hfac a).symm⟩
  refine ⟨LinearEquiv.ofBijective T ⟨?_, ?_⟩⟩
  · intro f g h
    exact DFunLike.ext _ _ fun u ↦ Subtype.ext
      (DFunLike.congr_fun (congrArg Subtype.val h) u)
  · intro f
    obtain ⟨a, ha⟩ := f.property
    exact ⟨Q' a, Subtype.ext ((hfac a).trans ha)⟩

/-- Compact multiplicities add across a surjection with smooth locally
finite domain, provided the multiplicity in the domain is finite.

Blueprint: unitary_shimura.smooth_locally_finite_intertwiner_lifting
-/
theorem finrank_intertwiningMap_eq_add_of_smoothLocallyFinite
    {E H K U V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ K U} {ρ : Representation ℂ K V} {σ : Representation ℂ K W}
    [Module.Finite ℂ (τ.IntertwiningMap ρ)]
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (q : ρ.IntertwiningMap σ) (hq : Function.Surjective q) :
    Module.finrank ℂ (τ.IntertwiningMap ρ) =
      Module.finrank ℂ (τ.IntertwiningMap q.ker.toRepresentation) +
        Module.finrank ℂ (τ.IntertwiningMap σ) := by
  let Q := Representation.IntertwiningMap.llcomp τ ρ σ q
  let j : q.ker.toRepresentation.IntertwiningMap ρ :=
    ⟨q.ker.toSubmodule.subtype, fun k ↦ by ext; rfl⟩
  let J := Representation.IntertwiningMap.llcomp τ q.ker.toRepresentation ρ j
  have hQ : Function.Surjective Q := by
    intro f
    obtain ⟨a, ha⟩ := exists_intertwining_lift_of_smoothLocallyFinite hτ hρ q hq f
    exact ⟨a, DFunLike.ext _ _ ha⟩
  have hJ : Function.Injective J := by
    intro f g he
    exact DFunLike.ext _ _ fun u ↦ Subtype.ext
      (show (f u).val = (g u).val from DFunLike.congr_fun he u)
  have hker : LinearMap.range J = LinearMap.ker Q := by
    ext f
    constructor
    · rintro ⟨a, rfl⟩
      rw [LinearMap.mem_ker]
      exact DFunLike.ext _ _ fun u ↦ (a u).property
    · intro hf
      have hz (u : U) : q (f u) = 0 :=
        DFunLike.congr_fun (LinearMap.mem_ker.mp hf) u
      let a : τ.IntertwiningMap q.ker.toRepresentation :=
        ⟨f.toLinearMap.codRestrict q.ker.toSubmodule hz, fun k ↦ by
          ext u
          exact f.isIntertwining τ ρ k u⟩
      exact ⟨a, DFunLike.ext _ _ fun _ ↦ rfl⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker Q
  rw [LinearMap.range_eq_top.mpr hQ, finrank_top, ← hker,
    LinearMap.finrank_range_of_inj hJ] at hdim
  rw [add_comm] at hdim
  exact hdim.symm

end Langlands.RealCoveringGroups
