import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSmoothSubrepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteIntertwinerLifting
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible

/-!
# Smooth local finiteness of subrepresentations

An equivariant injection reflects smooth local finiteness. On a finite
invariant subspace, a linear left inverse of the injection compares orbit
maps in finite-dimensional norms.
-/

noncomputable section

open scoped Manifold ContDiff MonoidAlgebra

namespace Langlands.RealCoveringGroups

variable {E H K V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  {ρ : Representation ℂ K V} {σ : Representation ℂ K W}

/-- An equivariant injection into a finite-dimensional smooth representation
gives a smooth action on its finite-dimensional domain.

Blueprint: unitary_shimura.smooth_locally_finite_subrepresentations
-/
theorem isSmoothFiniteRepresentation_of_injective_intertwiner
    (f : ρ.IntertwiningMap σ) (hf : Function.Injective f)
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (hσ : IsSmoothFiniteRepresentation (I := I) hW σ) :
    IsSmoothFiniteRepresentation (I := I) hV ρ := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  obtain ⟨L, hL⟩ := f.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hf)
  have he (v : V) : L (f v) = v := DFunLike.congr_fun hL v
  apply (isSmoothFiniteRepresentation_iff_contMDiff hV ρ e).mpr
  intro v
  have hv := contMDiff_linearMap_finite_orbit hW σ hσ (e.toLinearMap.comp L) (f v)
  have h (k : K) : L (σ k (f v)) = ρ k v := by
    rw [← f.isIntertwining ρ σ k v, he]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, h] using hv

/-- A smooth locally finite irreducible representation is finite-dimensional
and smooth. -/
theorem IsSmoothLocallyFinite.finite_smooth_of_irreducible
    [Representation.IsIrreducible ρ] (hρ : IsSmoothLocallyFinite (I := I) ρ) :
    ∃ hV : Module.Finite ℂ V, IsSmoothFiniteRepresentation (I := I) hV ρ := by
  let : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[K] ρ.asModule
  let : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨S, hvS, hS, hs⟩ := hρ v
  have htop : S = ⊤ := (eq_bot_or_eq_top S).resolve_left (fun h ↦ by
    rw [h] at hvS
    exact hv ((Submodule.mem_bot ℂ).mp hvS))
  have hstop : S.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule htop
  let j : ρ.IntertwiningMap S.toRepresentation :=
    ⟨(LinearMap.id : V →ₗ[ℂ] V).codRestrict S.toSubmodule
      (fun u ↦ by rw [hstop]; exact Submodule.mem_top),
      fun k ↦ LinearMap.ext fun u ↦ Subtype.ext rfl⟩
  have hj : Function.Injective j := fun _ _ h ↦ congrArg Subtype.val h
  let := hS
  let hV := Module.Finite.of_injective j.toLinearMap hj
  exact ⟨hV, isSmoothFiniteRepresentation_of_injective_intertwiner j hj hV hS
    (smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hs)⟩

/-- Smooth local finiteness is inherited under an equivariant injection.

Blueprint: unitary_shimura.smooth_locally_finite_subrepresentations
-/
theorem IsSmoothLocallyFinite.of_injective
    (hσ : IsSmoothLocallyFinite (I := I) σ)
    (f : ρ.IntertwiningMap σ) (hf : Function.Injective f) :
    IsSmoothLocallyFinite (I := I) ρ := by
  intro v
  obtain ⟨T, hv, hT, hTs⟩ := hσ (f v)
  let S : Subrepresentation ρ :=
    ⟨T.toSubmodule.comap f.toLinearMap, fun k w hw ↦ by
      change f (ρ k w) ∈ T.toSubmodule
      rw [f.isIntertwining ρ σ k w]
      exact T.apply_mem_toSubmodule k hw⟩
  let j : S.toRepresentation.IntertwiningMap T.toRepresentation :=
    ⟨(f.toLinearMap.comp S.toSubmodule.subtype).codRestrict T.toSubmodule Subtype.property,
      fun k ↦ by ext w; exact f.isIntertwining ρ σ k w.val⟩
  have hj : Function.Injective j := by
    intro a b h
    exact Subtype.ext (hf (congrArg Subtype.val h))
  let := hT
  have hS : Module.Finite ℂ S.toSubmodule := Module.Finite.of_injective j.toLinearMap hj
  exact ⟨S, hv, hS,
    smoothFiniteRepresentation_change_realScalars hS S.toRepresentation
      (isSmoothFiniteRepresentation_of_injective_intertwiner j hj hS hT
        (smoothFiniteRepresentation_change_realScalars hT T.toRepresentation hTs))⟩

set_option backward.isDefEq.respectTransparency false in
/-- Smooth local finiteness passes to an equivariant quotient.

Blueprint: unitary_shimura.smooth_locally_finite_subrepresentations
-/
theorem IsSmoothLocallyFinite.of_surjective
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (q : ρ.IntertwiningMap σ) (hq : Function.Surjective q) :
    IsSmoothLocallyFinite (I := I) σ := by
  intro w
  obtain ⟨v, rfl⟩ := hq w
  obtain ⟨S, hv, hS, hSm⟩ := hρ v
  have hSm : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation :=
    smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hSm
  let i : S.toRepresentation.IntertwiningMap ρ :=
    ⟨S.toSubmodule.subtype, fun k ↦ by ext s; rfl⟩
  let qS := q.comp i
  let T := qS.range
  let := hS
  have hT : Module.Finite ℂ T.toSubmodule := Module.Finite.range qS.toLinearMap
  let := hT
  let p : S.toRepresentation.IntertwiningMap T.toRepresentation :=
    ⟨qS.toLinearMap.codRestrict T.toSubmodule (fun s ↦ ⟨s, rfl⟩),
      fun k ↦ by ext s; exact qS.isIntertwining _ _ k s⟩
  have hp : Function.Surjective p := by
    rintro ⟨t, s, rfl⟩
    exact ⟨s, rfl⟩
  obtain ⟨r, hr⟩ := p.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  refine ⟨T, ⟨⟨v, hv⟩, rfl⟩, hT, ?_⟩
  let e := (Module.finBasis ℂ T.toSubmodule).equivFun
  have hTs : IsSmoothFiniteRepresentation (I := I) hT T.toRepresentation := by
    apply (isSmoothFiniteRepresentation_iff_contMDiff hT T.toRepresentation e).mpr
    intro t
    have hs := contMDiff_linearMap_finite_orbit hS S.toRepresentation hSm
      (e.toLinearMap.comp p.toLinearMap) (r t)
    have hpt : p (r t) = t := DFunLike.congr_fun hr t
    have heq (k : K) : p (S.toRepresentation k (r t)) = T.toRepresentation k t := by
      rw [p.isIntertwining _ _ k (r t), hpt]
    change ContMDiff I 𝓘(ℝ, Fin (Module.finrank ℂ T.toSubmodule) → ℂ) ∞
      (fun k ↦ e (p (S.toRepresentation k (r t)))) at hs
    simpa only [heq] using hs
  exact smoothFiniteRepresentation_change_realScalars hT T.toRepresentation hTs

omit [Module ℝ V] [IsScalarTower ℝ ℂ V] [Module ℝ W] [IsScalarTower ℝ ℂ W] in
set_option backward.isDefEq.respectTransparency false in
/-- Admissibility passes to an equivariant subspace.

Blueprint: unitary_shimura.smooth_locally_finite_subrepresentations
-/
theorem IsAdmissible.of_injective
    (hσ : IsAdmissible (I := I) σ) (j : ρ.IntertwiningMap σ) (hj : Function.Injective j) :
    IsAdmissible (I := I) ρ := by
  intro τ hs hi
  let L := Representation.IntertwiningMap.llcomp τ.ρ ρ σ j
  have hL : Function.Injective L := by
    intro f g h
    exact DFunLike.ext _ _ fun u ↦ hj (DFunLike.congr_fun h u)
  let := hσ τ hs hi
  exact Module.Finite.of_injective L hL

omit [Module ℝ W] [IsScalarTower ℝ ℂ W] in
set_option backward.isDefEq.respectTransparency false in
/-- Admissibility passes to an equivariant quotient of a smooth locally finite
representation of a compact group.

Blueprint: unitary_shimura.smooth_locally_finite_subrepresentations
-/
theorem IsAdmissible.of_surjective [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    (hρ : IsAdmissible (I := I) ρ) (hsρ : IsSmoothLocallyFinite (I := I) ρ)
    (q : ρ.IntertwiningMap σ) (hq : Function.Surjective q) :
    IsAdmissible (I := I) σ := by
  intro τ hs hi
  let : Module ℝ τ := Module.restrictScalars ℝ ℂ τ
  let : IsScalarTower ℝ ℂ τ := IsScalarTower.restrictScalars ℝ ℂ τ
  let L := Representation.IntertwiningMap.llcomp τ.ρ ρ σ q
  have hL : Function.Surjective L := by
    intro f
    obtain ⟨a, ha⟩ := exists_intertwining_lift_of_smoothLocallyFinite hs hsρ q hq f
    exact ⟨a, DFunLike.ext _ _ ha⟩
  let := hρ τ hs hi
  exact Module.Finite.of_surjective L hL

set_option backward.isDefEq.respectTransparency false in
/-- A subquotient with a nonzero fixed vector has a one-dimensional fixed
space if the original smooth locally finite representation has one.

Blueprint: unitary_shimura.smooth_locally_finite_subrepresentations
-/
theorem finrank_invariants_eq_one_of_subquotient [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (j : σ.IntertwiningMap ρ) (hj : Function.Injective j)
    {τ : Representation ℂ K Q} (p : σ.IntertwiningMap τ) (hp : Function.Surjective p)
    (hdim : Module.finrank ℂ ρ.invariants = 1) (w₀ : τ.invariants) (hw₀ : w₀ ≠ 0) :
    Module.finrank ℂ τ.invariants = 1 := by
  let μ := Representation.trivial ℂ K ℂ
  have hμ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ ℂ) μ :=
    (isSmoothFiniteRepresentation_iff_contMDiff _ μ (LinearEquiv.refl ℂ ℂ)).mpr
      (fun v ↦ by simpa only [μ, Representation.trivial_apply, Module.End.one_apply,
        LinearEquiv.refl_apply] using (contMDiff_const (c := v)))
  have hσ := hρ.of_injective j hj
  have hsurj (w : τ.invariants) : ∃ v : σ.invariants, p (v : W) = (w : Q) := by
    let f : μ.IntertwiningMap τ :=
      ⟨(LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (w : Q), fun k ↦ by
        apply LinearMap.ext
        intro c
        change c • (w : Q) = τ k (c • (w : Q))
        rw [map_smul, w.property k]⟩
    obtain ⟨a, ha⟩ := exists_intertwining_lift_of_smoothLocallyFinite hμ hσ p hp f
    have ha₁ (k : K) : σ k (a 1) = a 1 := by
      simpa only [μ, Representation.trivial_apply, Module.End.one_apply] using
        (a.isIntertwining μ σ k (1 : ℂ)).symm
    refine ⟨⟨a 1, ha₁⟩, (ha 1).trans ?_⟩
    change (1 : ℂ) • (w : Q) = w
    exact one_smul _ _
  let lift (v : σ.invariants) : ρ.invariants := ⟨j (v : W), fun k ↦ by
    rw [← j.isIntertwining σ ρ, v.property k]⟩
  obtain ⟨v₀, hv₀⟩ := hsurj w₀
  have hv : lift v₀ ≠ 0 := by
    intro h
    have hzero := congrArg (fun x : ρ.invariants ↦ (x : V)) h
    change j (v₀ : W) = 0 at hzero
    have h' : j (v₀ : W) = j 0 := by
      rw [map_zero]
      exact hzero
    apply hw₀
    apply Subtype.ext
    change (w₀ : Q) = 0
    rw [← hv₀, hj h', map_zero]
  apply (finrank_eq_one_iff_of_nonzero' w₀ hw₀).mpr
  intro w
  obtain ⟨v, h⟩ := hsurj w
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (lift v₀) hv).mp hdim (lift v)
  refine ⟨c, Subtype.ext ?_⟩
  have he : c • (v₀ : W) = (v : W) := by
    apply hj
    rw [map_smul]
    exact congrArg (fun x : ρ.invariants ↦ (x : V)) hc
  change c • (w₀ : Q) = (w : Q)
  rw [← hv₀, ← map_smul, he, h]

end Langlands.RealCoveringGroups
