import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteSubrepresentations
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Finite multiplicities for admissible representations

The intertwining spaces into an admissible representation are finite
dimensional for all finite-dimensional smooth sources. The proof uses
left exactness in the source and induction on its dimension.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V]

section SmallSource

local instance (priority := 100) restrictedRealModule (W : Type*) [AddCommGroup W]
    [Module ℂ W] : Module ℝ W := Module.restrictScalars ℝ ℂ W

local instance (priority := 100) restrictedRealTower (W : Type*) [AddCommGroup W]
    [Module ℂ W] : IsScalarTower ℝ ℂ W := IsScalarTower.restrictScalars ℝ ℂ W

set_option backward.isDefEq.respectTransparency false in
private theorem finite_intertwiningMap_of_isAdmissible_small
    (ρ : Representation ℂ K V) (hρ : IsAdmissible (I := I) ρ) (n : ℕ) :
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (hW : Module.Finite ℂ W)
      (τ : Representation ℂ K W), Module.finrank ℂ W = n →
      IsSmoothFiniteRepresentation (I := I) hW τ → Module.Finite ℂ (τ.IntertwiningMap ρ) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W instAdd instModule hW τ hdim hτ
    let := hW
    by_cases hzero : Subsingleton W
    · let : Subsingleton (τ.IntertwiningMap ρ) := ⟨fun f g ↦ by
        ext w
        rw [hzero.elim w 0, map_zero, map_zero]⟩
      infer_instance
    let : Nontrivial W := not_subsingleton_iff_nontrivial.mp hzero
    by_cases hirr : Representation.IsIrreducible τ
    · exact hρ (FDRep.of τ) hτ hirr
    obtain ⟨T, hTbot, hTtop⟩ : ∃ T : Subrepresentation τ, T ≠ ⊥ ∧ T ≠ ⊤ := by
      by_contra! h
      have : Nontrivial (Subrepresentation τ) := ⟨⟨⊤, ⊥, fun e ↦
        top_ne_bot (congrArg Subrepresentation.toSubmodule e)⟩⟩
      exact hirr (IsSimpleOrder.of_forall_eq_top h)
    let S := T.toSubmodule
    have hSbot : S ≠ ⊥ := fun e ↦ hTbot (Subrepresentation.toSubmodule_injective e)
    have hStop : S ≠ ⊤ := fun e ↦ hTtop (Subrepresentation.toSubmodule_injective e)
    let τS := T.toRepresentation
    let τQ := τ.quotient S (fun k _ hw ↦ T.apply_mem_toSubmodule k hw)
    let j : τS.IntertwiningMap τ := ⟨S.subtype, fun _ ↦ by ext; rfl⟩
    let p : τ.IntertwiningMap τQ := ⟨S.mkQ, fun _ ↦ by ext; rfl⟩
    let hS : Module.Finite ℂ S := inferInstance
    let hQ : Module.Finite ℂ (W ⧸ S) := inferInstance
    have hτS := isSmoothFiniteRepresentation_of_injective_intertwiner j S.subtype_injective
      hS hW hτ
    have hτQ : IsSmoothFiniteRepresentation (I := I) hQ τQ := by
      let e := (Module.finBasis ℂ (W ⧸ S)).equivFun
      apply (isSmoothFiniteRepresentation_iff_contMDiff hQ τQ e).mpr
      intro q
      obtain ⟨w, rfl⟩ := S.mkQ_surjective q
      exact contMDiff_linearMap_finite_orbit hW τ hτ (e.toLinearMap.comp S.mkQ) w
    have hdimS : Module.finrank ℂ S < n := hdim ▸ Submodule.finrank_lt hStop
    have hdimQ : Module.finrank ℂ (W ⧸ S) < n := by
      have hnS : 0 < Module.finrank ℂ S :=
        (Module.finrank_pos_iff_of_free (R := ℂ) (M := S)).mpr
          (S.nontrivial_iff_ne_bot.mpr hSbot)
      have hadd := S.finrank_quotient_add_finrank
      omega
    let : Module.Finite ℂ (τS.IntertwiningMap ρ) := ih _ hdimS S hS τS rfl hτS
    let : Module.Finite ℂ (τQ.IntertwiningMap ρ) := ih _ hdimQ (W ⧸ S) hQ τQ rfl hτQ
    let res : τ.IntertwiningMap ρ →ₗ[ℂ] τS.IntertwiningMap ρ :=
      (Representation.IntertwiningMap.llcomp τS τ ρ).flip j
    let pull : τQ.IntertwiningMap ρ →ₗ[ℂ] τ.IntertwiningMap ρ :=
      (Representation.IntertwiningMap.llcomp τ τQ ρ).flip p
    refine Module.Finite.of_exact (f := pull) (g := res.rangeRestrict) ?_
      res.surjective_rangeRestrict
    apply LinearMap.exact_of_comp_eq_zero_of_ker_le_range
    · ext f s
      change f (S.mkQ (s : W)) = 0
      have hs : S.mkQ (s : W) = 0 := (Submodule.Quotient.mk_eq_zero (p := S)).mpr s.property
      rw [hs, map_zero]
    · intro f hf
      have hfs : S ≤ LinearMap.ker f.toLinearMap := by
        intro w hw
        exact DFunLike.congr_fun (congrArg Subtype.val (LinearMap.mem_ker.mp hf))
          (⟨w, hw⟩ : S)
      let g : τQ.IntertwiningMap ρ :=
        ⟨S.liftQ f.toLinearMap hfs, fun k ↦ by
          apply S.quot_hom_ext
          intro w
          exact f.isIntertwining τ ρ k w⟩
      exact ⟨g, by ext w; rfl⟩

end SmallSource

set_option backward.isDefEq.respectTransparency false in
/-- For an admissible representation, the multiplicity space of every
finite-dimensional smooth representation is finite dimensional.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem IsAdmissible.finite_intertwiningMap
    {ρ : Representation ℂ K V} (hρ : IsAdmissible (I := I) ρ)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hW : Module.Finite ℂ W) (τ : Representation ℂ K W)
    (hτ : IsSmoothFiniteRepresentation (I := I) hW τ) :
    Module.Finite ℂ (τ.IntertwiningMap ρ) := by
  let := hW
  let C := Fin (Module.finrank ℂ W) → ℂ
  let : Module ℝ C := Module.restrictScalars ℝ ℂ C
  let : IsScalarTower ℝ ℂ C := IsScalarTower.restrictScalars ℝ ℂ C
  let e : W ≃ₗ[ℂ] C := (Module.finBasis ℂ W).equivFun
  let γ : Representation ℂ K C := (e.conjAlgEquiv ℂ).toMonoidHom.comp τ
  let j : γ.IntertwiningMap τ := ⟨e.symm.toLinearMap, fun k ↦ by
    apply LinearMap.ext
    intro c
    change e.symm (e (τ k (e.symm c))) = τ k (e.symm c)
    exact e.symm_apply_apply _⟩
  let hC : Module.Finite ℂ C := inferInstance
  have hγ := isSmoothFiniteRepresentation_of_injective_intertwiner j e.symm.injective hC hW hτ
  let : Module.Finite ℂ (γ.IntertwiningMap ρ) :=
    finite_intertwiningMap_of_isAdmissible_small ρ hρ _ C hC γ rfl hγ
  apply Module.Finite.of_injective (Representation.IntertwiningMap.llcomp γ τ ρ |>.flip j)
  intro f g he
  ext w
  change f w = g w
  have h : f (e.symm (e w)) = g (e.symm (e w)) := DFunLike.congr_fun he (e w)
  simpa only [e.symm_apply_apply] using h

end Langlands.RealCoveringGroups
