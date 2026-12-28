import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.OriginalCentralInfinitesimalScalars
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteRepresentationIrreducibility
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.FiniteSpanningOriginalSummands
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.QuotientRepresentationIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalFiniteMatrixRepresentation

/-!
# Actual irreducible matrix summands of the original Hermitian action

The matrices are coordinates of the original spanning simple submodules.
Original inclusion naturality proves faithfulness of their actual
differentials and reality of their full central scalar actions.

The existing finite-basis equivalence is a proof bridge from each original
summand to its matrix coordinates. The representation-to-group-algebra
module correspondence and its existing ambient equivalence retain the
original subspaces. Home node:
`unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-!
## Real scalars on the original central subrepresentation differentials

The actual injection into the original ambient Hermitian representation
proves reality of the scalar. No new norm or Hermitian structure is
chosen on the original irreducible algebraic summand.
-/

section

open scoped TensorProduct InnerProductSpace ContDiff Manifold

attribute [local instance 100] LieRing.ofAssociativeRing


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- An original irreducible smooth subrepresentation has real central
infinitesimal scalars whenever the corresponding actual ambient operator
is Hermitian symmetric.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_real_scalar_original_central_subrepresentation
    {E H G V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    [Nontrivial W]
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
    [Representation.IsIrreducible τ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hτ : IsSmoothFiniteRepresentation (I := I) hW τ)
    (j : W →ₗ[ℂ] V) (hj : Function.Injective j)
    (hinter : ∀ g w, j (τ g w) = ρ g (j w))
    (Z : GroupLieAlgebra I G) (hZ : Z ∈ LieAlgebra.center ℝ (GroupLieAlgebra I G))
    (hs : (finiteRepresentationDifferential hV ρ hρ Z).IsSymmetric) :
    ∃ r : ℝ, finiteRepresentationDifferential hW τ hτ Z =
      (r : ℂ) • (1 : Module.End ℂ W) := by
  let := hW
  let σ := finiteRepresentationLieHom hW τ hτ
  let d := complexifiedFiniteRepresentationLieHom hW τ hτ
  have hd (z : ℂ) (X : GroupLieAlgebra I G) (w : W) :
      d (z ⊗ₜ[ℝ] X) w = z • σ X w := by
    have h := congrArg (fun A : Module.End ℂ W ↦ A w)
      (complexifiedFiniteRepresentationDifferential_tmul hW τ hτ z X)
    change d (z ⊗ₜ[ℝ] X) w = z • σ X w at h
    exact h
  have hirr := isIrreducible_complexifiedFiniteRepresentation hW τ hτ
  obtain ⟨c, hc⟩ := exists_scalar_central_action_of_irreducible_complexification
    σ d hd hirr Z hZ
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hjw : j w ≠ 0 := fun hz ↦ hw (hj (hz.trans (map_zero j).symm))
  have hoperator : finiteRepresentationDifferential hV ρ hρ Z (j w) = c • j w := by
    rw [← finiteRepresentationDifferential_natural_of_intertwining
      hV hW ρ τ hρ hτ j hinter Z w]
    change j (σ Z w) = _
    rw [hc, LinearMap.smul_apply, Module.End.one_apply, map_smul]
  have he := hs (j w) (j w)
  rw [hoperator] at he
  simp only [inner_smul_left, inner_smul_right] at he
  have hinner : inner ℂ (j w) (j w) ≠ 0 := by
    intro hz
    exact hjw ((inner_self_eq_zero (𝕜 := ℂ)).mp hz)
  have hreal : star c = c := mul_right_cancel₀ hinner he
  have hre : (c.re : ℂ) = c := Complex.conj_eq_iff_re.mp hreal
  refine ⟨c.re, ?_⟩
  change σ Z = _
  rw [hre]
  exact hc

end

/-!
## Faithfulness on the original spanning summands

The supremum of the actual original group-algebra submodules remains
the whole module after restriction of scalars. This proves both group
and actual differential faithfulness on the original summands.
-/

section

open scoped MonoidAlgebra ContDiff Manifold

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

end

open scoped MonoidAlgebra ContDiff Manifold Matrix Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing


local instance (priority := 100) originalFamilyRealModule (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Module ℝ W := Module.restrictScalars ℝ ℂ W
local instance (priority := 100) originalFamilyRealTower (W : Type*) [AddCommGroup W] [Module ℂ W] :
    IsScalarTower ℝ ℂ W := IsScalarTower.restrictScalars ℝ ℂ W

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- Construct the actual irreducible smooth matrix family from the
original spanning summands; derive its group separation, actual
differential faithfulness and real actions of the entire Lie centre.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_irreducible_matrix_family
    {E H G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ G V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hadj : ∀ g : G, ∃ h : G, (ρ g).adjoint = ρ h)
    (hfaith : Function.Injective (finiteRepresentationDifferential hV ρ hρ))
    (hsym : ∀ Z ∈ LieAlgebra.center ℝ (GroupLieAlgebra I G),
      (finiteRepresentationDifferential hV ρ hρ Z).IsSymmetric) :
    ∃ (s : Finset (Submodule ℂ[G] ρ.asModule))
      (hfinite : ∀ P : s, Module.Finite ℂ P.val)
      (R : ∀ P : s, G →* (Matrix (Fin (Module.finrank ℂ P.val))
        (Fin (Module.finrank ℂ P.val)) ℂ)ˣ)
      (hR : ∀ P : s, ContMDiff I
        𝓘(ℝ, Matrix (Fin (Module.finrank ℂ P.val)) (Fin (Module.finrank ℂ P.val)) ℂ) ∞ (R P)),
      let e (P : s) := letI := hfinite P; (Module.finBasis ℂ P.val).equivFun
      let τ (P : s) := Representation.ofModule' (k := ℂ) (G := G) P.val
      let π (P : s) := ((e P).conjAlgEquiv ℂ).toMonoidHom.comp (τ P)
      sSup (s : Set (Submodule ℂ[G] ρ.asModule)) = ⊤ ∧
      (∀ P : s, 0 < Module.finrank ℂ P.val) ∧
      (∀ P : s, Representation.IsIrreducible (π P)) ∧
      (∀ P g v, π P g v =
        (R P g : Matrix (Fin (Module.finrank ℂ P.val))
          (Fin (Module.finrank ℂ P.val)) ℂ) *ᵥ v) ∧
      (∀ x y : G, (∀ P, R P x = R P y) → ρ x = ρ y) ∧
      (∀ X : GroupLieAlgebra I G,
        (∀ P, LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom (R P) (hR P) X) = 0) → X = 0) ∧
      ∀ Z ∈ LieAlgebra.center ℝ (GroupLieAlgebra I G), ∀ P : s,
        ∃ r : ℝ, LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom (R P) (hR P) Z) =
          (r : ℂ) • (1 : Matrix (Fin (Module.finrank ℂ P.val))
            (Fin (Module.finrank ℂ P.val)) ℂ) := by
  let := hV
  obtain ⟨s, htop, hfamily⟩ :=
    exists_finite_spanning_smooth_irreducible_summands I hV ρ hρ hadj
  let hfinite (P : s) : Module.Finite ℂ P.val := Classical.choose (hfamily P).2.2.2.2
  let τ (P : s) := Representation.ofModule' (k := ℂ) (G := G) P.val
  have hτ (P : s) : IsSmoothFiniteRepresentation (I := I) (hfinite P) (τ P) :=
    Classical.choose_spec (hfamily P).2.2.2.2
  let e (P : s) := letI := hfinite P; (Module.finBasis ℂ P.val).equivFun
  have hex (P : s) :
      ∃ (RP : G →* (Matrix (Fin (Module.finrank ℂ P.val))
          (Fin (Module.finrank ℂ P.val)) ℂ)ˣ)
        (hRP : ContMDiff I 𝓘(ℝ, Matrix (Fin (Module.finrank ℂ P.val))
          (Fin (Module.finrank ℂ P.val)) ℂ) ∞ RP),
        (∀ g w, e P (τ P g w) = (RP g : Matrix (Fin (Module.finrank ℂ P.val))
          (Fin (Module.finrank ℂ P.val)) ℂ) *ᵥ e P w) ∧
        (∀ X w, e P (finiteRepresentationDifferential (hfinite P) (τ P) (hτ P) X w) =
          LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom RP hRP X) *ᵥ e P w) ∧
        (∀ X, Matrix.trace (LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom RP hRP X)) =
          LinearMap.trace ℂ P.val
            (finiteRepresentationDifferential (hfinite P) (τ P) (hτ P) X)) ∧
        ∀ X r, finiteRepresentationDifferential (hfinite P) (τ P) (hτ P) X =
          (r : ℂ) • (1 : Module.End ℂ P.val) →
          LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom RP hRP X) =
            (r : ℂ) • (1 : Matrix (Fin (Module.finrank ℂ P.val))
              (Fin (Module.finrank ℂ P.val)) ℂ) := by
    letI := hfinite P
    exact exists_smooth_matrix_realizing_original_finite_representation I
      (hfinite P) (τ P) (hτ P)
  choose R hR hact hdiff htrace hscalar using hex
  let π (P : s) := ((e P).conjAlgEquiv ℂ).toMonoidHom.comp (τ P)
  have hpositive (P : s) : 0 < Module.finrank ℂ P.val := by
    letI := hfinite P
    letI : IsSimpleModule ℂ[G] P.val := (hfamily P).1
    letI : Nontrivial P.val := IsSimpleModule.nontrivial ℂ[G] P.val
    exact Module.finrank_pos
  have hirr (P : s) : Representation.IsIrreducible (π P) := by
    letI : Representation.IsIrreducible (τ P) := (hfamily P).2.1
    let eP : Representation.Equiv (τ P) (π P) := Representation.Equiv.mk (e P) (by
      intro g
      apply LinearMap.ext
      intro w
      change e P (τ P g w) = e P (τ P g ((e P).symm (e P w)))
      rw [LinearEquiv.symm_apply_apply])
    exact irreducible_of_representationEquiv eP.symm
  have hπ (P : s) (g : G) (v : Fin (Module.finrank ℂ P.val) → ℂ) :
      π P g v = (R P g : Matrix (Fin (Module.finrank ℂ P.val))
        (Fin (Module.finrank ℂ P.val)) ℂ) *ᵥ v := by
    change e P (τ P g ((e P).symm v)) = _
    have h := hact P g ((e P).symm v)
    simpa only [LinearEquiv.apply_symm_apply] using h
  have hgroup (x y : G) (hxy : ∀ P : s, R P x = R P y) : ρ x = ρ y := by
    apply original_action_eq_of_spanning_summand_actions ρ s htop x y
    intro P
    apply LinearMap.ext
    intro w
    apply (e P).injective
    rw [hact P x, hact P y, hxy P]
  have hfaithR (X : GroupLieAlgebra I G)
      (hX : ∀ P : s, LieGroups.unitsLieAlgebraEquiv
        (LieGroups.homLieHom (R P) (hR P) X) = 0) : X = 0 := by
    apply finiteRepresentationDifferential_jointly_faithful_of_spanning_summands
      I hV ρ hρ hfaith s htop hfinite hτ X
    intro P
    apply LinearMap.ext
    intro w
    change finiteRepresentationDifferential (hfinite P) (τ P) (hτ P) X w = 0
    apply (e P).injective
    rw [hdiff P X, hX P]
    simp
  refine ⟨s, hfinite, R, hR, htop, hpositive, hirr, hπ, hgroup, hfaithR, ?_⟩
  intro Z hZ P
  letI : Representation.IsIrreducible (τ P) := (hfamily P).2.1
  letI : IsSimpleModule ℂ[G] P.val := (hfamily P).1
  letI : Nontrivial P.val := IsSimpleModule.nontrivial ℂ[G] P.val
  let j : P.val →ₗ[ℂ] V :=
    ρ.asModuleEquiv.toLinearMap.comp (P.val.subtype.restrictScalars ℂ)
  obtain ⟨r, hr⟩ := exists_real_scalar_original_central_subrepresentation I
    hV (hfinite P) ρ (τ P) hρ (hτ P) j (hfamily P).2.2.1
    (hfamily P).2.2.2.1 Z hZ (hsym Z hZ)
  exact ⟨r, hscalar P Z r hr⟩

end Langlands.RealCoveringGroups
