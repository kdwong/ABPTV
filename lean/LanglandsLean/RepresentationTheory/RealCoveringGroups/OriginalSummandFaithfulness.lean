import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSpanningOriginalSummands

/-!
# Faithfulness on the original spanning summands

The supremum of the actual original group-algebra submodules remains
the whole module after restriction of scalars. This proves both group
and actual differential faithfulness on the original summands.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped MonoidAlgebra ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance (priority := 100) summandFaithfulRealModule (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Module ℝ W := Module.restrictScalars ℝ ℂ W
local instance (priority := 100) summandFaithfulRealTower (W : Type*) [AddCommGroup W] [Module ℂ W] :
    IsScalarTower ℝ ℂ W := IsScalarTower.restrictScalars ℝ ℂ W

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- An original complex-linear operator vanishing on every actual
spanning original summand is zero.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem linearMap_eq_zero_of_spanning_original_summands
    (ρ : Representation ℂ G V) (s : Finset (Submodule ℂ[G] ρ.asModule))
    (htop : sSup (s : Set (Submodule ℂ[G] ρ.asModule)) = ⊤)
    (A : Module.End ℂ V)
    (hA : ∀ P : s, ∀ w : P.val, A (ρ.asModuleEquiv (w : ρ.asModule)) = 0) : A = 0 := by
  let K := (A.comp ρ.asModuleEquiv.toLinearMap).ker
  have hle : (sSup (s : Set (Submodule ℂ[G] ρ.asModule))).restrictScalars ℂ ≤ K := by
    rw [Submodule.restrictScalars_sSup]
    apply sSup_le
    rintro _ ⟨P, hP, rfl⟩
    intro w hw
    exact hA ⟨P, hP⟩ ⟨w, hw⟩
  have hK : K = ⊤ := by
    apply top_unique
    simpa only [htop, Submodule.restrictScalars_top] using hle
  ext v
  change A v = 0
  have hv : ρ.asModuleEquiv.symm v ∈ K := hK.symm ▸ Submodule.mem_top
  change A (ρ.asModuleEquiv (ρ.asModuleEquiv.symm v)) = 0 at hv
  simpa only [LinearEquiv.apply_symm_apply] using hv

/-- Equality on all original spanning summands gives equality of the
two original ambient group operators.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_action_eq_of_spanning_summand_actions
    (ρ : Representation ℂ G V) (s : Finset (Submodule ℂ[G] ρ.asModule))
    (htop : sSup (s : Set (Submodule ℂ[G] ρ.asModule)) = ⊤)
    (x y : G)
    (hxy : ∀ P : s, Representation.ofModule' (k := ℂ) (G := G) P.val x =
      Representation.ofModule' (k := ℂ) (G := G) P.val y) : ρ x = ρ y := by
  apply sub_eq_zero.mp
  apply linearMap_eq_zero_of_spanning_original_summands ρ s htop
  intro P w
  have h := congrArg (fun A : Module.End ℂ P.val ↦
    ρ.asModuleEquiv ((A w : P.val) : ρ.asModule)) (hxy P)
  change ρ.asModuleEquiv ((MonoidAlgebra.of ℂ G x) • (w : ρ.asModule)) =
    ρ.asModuleEquiv ((MonoidAlgebra.of ℂ G y) • (w : ρ.asModule)) at h
  simp only [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of] at h
  exact sub_eq_zero.mpr h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Actual naturality with the original spanning summand inclusions
makes their actual orbit differentials jointly faithful whenever the
original ambient orbit differential is faithful.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem finiteRepresentationDifferential_jointly_faithful_of_spanning_summands
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace G] [ChartedSpace H G]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ G V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hfaith : Function.Injective (finiteRepresentationDifferential hV ρ hρ))
    (s : Finset (Submodule ℂ[G] ρ.asModule))
    (htop : sSup (s : Set (Submodule ℂ[G] ρ.asModule)) = ⊤)
    (hfinite : ∀ P : s, Module.Finite ℂ P.val)
    (hτ : ∀ P : s, IsSmoothFiniteRepresentation (I := I) (hfinite P)
      (Representation.ofModule' (k := ℂ) (G := G) P.val))
    (X : GroupLieAlgebra I G)
    (hX : ∀ P : s, finiteRepresentationDifferential (hfinite P)
      (Representation.ofModule' (k := ℂ) (G := G) P.val) (hτ P) X = 0) : X = 0 := by
  apply hfaith
  rw [map_zero]
  apply linearMap_eq_zero_of_spanning_original_summands ρ s htop
  intro P w
  let τ := Representation.ofModule' (k := ℂ) (G := G) P.val
  let j : P.val →ₗ[ℂ] V :=
    ρ.asModuleEquiv.toLinearMap.comp (P.val.subtype.restrictScalars ℂ)
  have hinter (g : G) (v : P.val) : j (τ g v) = ρ g (j v) := by
    change ρ.asModuleEquiv ((MonoidAlgebra.of ℂ G g) • (v : ρ.asModule)) = _
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
    rfl
  have h := finiteRepresentationDifferential_natural_of_intertwining
    hV (hfinite P) ρ τ hρ (hτ P) j hinter X w
  rw [hX P, LinearMap.zero_apply, map_zero] at h
  exact h.symm

end Langlands.RealCoveringGroups
