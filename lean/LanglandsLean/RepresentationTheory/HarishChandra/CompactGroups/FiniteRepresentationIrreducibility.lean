import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.ProjectiveOrbit
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteSubrepresentationDifferential
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DifferentiatedFiniteRepresentation
import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.LieGroupExponentialLocal
import TauCeti.Algebra.Lie.Basic

/-!
# Irreducibility of the original differentiated representation

Home node: unitary_shimura.finite_representation_irreducibility.
The finite-basis realization is used only to prove exponential invariance.
The final Lie module is the original space with the original complexified
orbit differential, with no separately supplied infinitesimal action.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module
open scoped Manifold ContDiff TensorProduct Pointwise

namespace Langlands.RealCoveringGroups

attribute [local instance 25] complexModuleReal complexModuleScalarTower in
/-- A finite direct sum of two smooth finite-dimensional representations
is smooth for the diagonal group action.

Blueprint: unitary_shimura.finite_representation_irreducibility
-/
theorem isSmoothFiniteRepresentation_prod_of_smooth
    {K E H V W : Type*} [Group K] [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H K]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ K V) (τ : Representation ℂ K W)
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hτ : IsSmoothFiniteRepresentation (I := I) hW τ) :
    ∃ h : Module.Finite ℂ (V × W), IsSmoothFiniteRepresentation (I := I) h (ρ.prod τ) := by
  let : Module.Finite ℂ V := hV
  let : Module.Finite ℂ W := hW
  let h : Module.Finite ℂ (V × W) := inferInstance
  let e := (Module.finBasis ℂ V).equivFun
  let f := (Module.finBasis ℂ W).equivFun
  refine ⟨h, (isSmoothFiniteRepresentation_iff_contMDiff h (ρ.prod τ) (e.prodCongr f)).mpr ?_⟩
  intro v
  exact ((isSmoothFiniteRepresentation_iff_contMDiff hV ρ e).mp hρ v.1).prodMk_space
    ((isSmoothFiniteRepresentation_iff_contMDiff hW τ f).mp hτ v.2)

section Exponential

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F]

local instance finiteIrreducibilityCompleteSpace : CompleteSpace F :=
  FiniteDimensional.complete ℂ F

end Exponential

attribute [local instance] LieRing.ofAssociativeRing

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [T2Space K] [ConnectedSpace K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local instance finiteIrreducibilitySourceComplete : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

/-- In a connected Lie group representation, invariance under the actual
orbit differential implies invariance under the original group action.

Blueprint: unitary_shimura.finite_representation_irreducibility
-/
theorem submodule_invariant_of_finiteRepresentationDifferential
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) (N : Submodule ℂ V)
    (hN : ∀ X : GroupLieAlgebra I K, ∀ v ∈ N,
      finiteRepresentationDifferential hV ρ hρ X v ∈ N) :
    ∀ g : K, ∀ v ∈ N, ρ g v ∈ N := by
  let := hV
  let F := Fin (Module.finrank ℂ V) → ℂ
  let e := (Module.finBasis ℂ V).equivFun
  obtain ⟨R, hR, hact, hdiff⟩ :=
    exists_smooth_units_realizing_finiteRepresentationDifferential hV ρ hρ
  let P := N.map e.toLinearMap
  let D (X : GroupLieAlgebra I K) : F →L[ℂ] F :=
    LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieDifferential R X)
  have hD (X : GroupLieAlgebra I K) : ∀ w ∈ P, D X w ∈ P := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := hw
    refine ⟨finiteRepresentationDifferential hV ρ hρ X v, hN X v hv, ?_⟩
    exact hdiff X v
  have hExp (X : GroupLieAlgebra I K) :
      (R (LieGroups.lieExp X) : F →L[ℂ] F) = NormedSpace.exp (D X) := by
    rw [LieGroups.lieExp_map R hR, ← lieGroupExp, units_val_lieGroupExp]
  have hInvExp (X : GroupLieAlgebra I K) (v : V) (hv : v ∈ N) :
      ρ (LieGroups.lieExp X) v ∈ N := by
    have he : e (ρ (LieGroups.lieExp X) v) ∈ P := by
      rw [hact, hExp]
      exact Langlands.complex_operatorExp_mem_of_invariant P (D X) (hD X) (e v) ⟨v, hv, rfl⟩
    obtain ⟨w, hw, he⟩ := he
    exact e.injective he ▸ hw
  let A : K →* (V ≃ₗ[ℂ] V) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ V).toMonoidHom.comp ρ.asGroupHom
  let S : Subgroup K := (MulAction.stabilizer (V ≃ₗ[ℂ] V) N).comap A
  have hS : S = ⊤ := by
    apply LieGroups.subgroup_eq_top_of_lieExp_mem (I := I)
    intro X
    change A (LieGroups.lieExp X) ∈ MulAction.stabilizer (V ≃ₗ[ℂ] V) N
    rw [Submodule.mem_stabilizer_submodule_iff_map_eq]
    change N.map (ρ (LieGroups.lieExp X)) = N
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact hInvExp X v hv
    · intro v hv
      refine ⟨ρ (LieGroups.lieExp (-X)) v, hInvExp (-X) v hv, ?_⟩
      rw [LieGroups.lieExp_neg, ← Module.End.mul_apply, ← map_mul,
        mul_inv_cancel, map_one, Module.End.one_apply]
  intro g v hv
  have hg : g ∈ S := hS ▸ Subgroup.mem_top g
  change A g ∈ MulAction.stabilizer (V ≃ₗ[ℂ] V) N at hg
  have he := Submodule.mem_stabilizer_submodule_iff_map_eq.mp hg
  change N.map (ρ g) = N at he
  rw [← he]
  exact ⟨v, hv, rfl⟩

/-- A Lie algebra identification preserves irreducibility of the actual
complexified differential of an irreducible connected-group representation.

Blueprint: unitary_shimura.finite_representation_irreducibility
-/
theorem isIrreducible_finiteRepresentationDifferential_of_lieEquiv
    {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (e : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ L) :
    let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom
    letI : LieRingModule L V := LieRingModule.compLieHom V d
    letI : LieModule ℂ L V := LieModule.compLieHom V d
    LieModule.IsIrreducible ℂ L V := by
  let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ K) ρ.asModule
  apply LieModule.isIrreducible_compLieHom_of_eq_bot_or_eq_top d
  intro N hN
  have hND (X : GroupLieAlgebra I K) (v : V) (hv : v ∈ N) :
      finiteRepresentationDifferential hV ρ hρ X v ∈ N := by
    have h := hN (e ((1 : ℂ) ⊗ₜ[ℝ] X)) ⟨v, hv, rfl⟩
    simpa only [d, LieHom.comp_apply, LieEquiv.coe_toLieHom, e.symm_apply_apply,
      complexifiedFiniteRepresentationLieHom_apply,
      complexifiedFiniteRepresentationDifferential_tmul, one_smul] using h
  let P : Subrepresentation ρ :=
    ⟨N, submodule_invariant_of_finiteRepresentationDifferential hV ρ hρ N hND⟩
  rcases eq_bot_or_eq_top P with h | h
  · exact Or.inl (congrArg Subrepresentation.toSubmodule h)
  · exact Or.inr (congrArg Subrepresentation.toSubmodule h)

/-- An irreducible representation of a connected Lie group has irreducible
actual complexified differentiated action on its original vector space.

Blueprint: unitary_shimura.finite_representation_irreducibility
-/
theorem isIrreducible_complexifiedFiniteRepresentation
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    let d := complexifiedFiniteRepresentationLieHom hV ρ hρ
    letI : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieRingModule.compLieHom V d
    letI : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieModule.compLieHom V d
    LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := by
  exact isIrreducible_finiteRepresentationDifferential_of_lieEquiv hV ρ hρ LieEquiv.refl

set_option backward.isDefEq.respectTransparency false in
/-- A linear map intertwining the differentials of two smooth finite-dimensional
representations of a connected Lie group intertwines the group actions.

Blueprint: unitary_shimura.finite_representation_irreducibility
-/
theorem isIntertwining_of_finiteRepresentationDifferential
    {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hW σ)
    (f : V →ₗ[ℂ] W)
    (hf : ∀ X : GroupLieAlgebra I K, ∀ v,
      f (finiteRepresentationDifferential hV ρ hρ X v) =
        finiteRepresentationDifferential hW σ hσ X (f v)) :
    ∀ g v, f (ρ g v) = σ g (f v) := by
  let τ := ρ.prod σ
  obtain ⟨hP, hτ₀⟩ := isSmoothFiniteRepresentation_prod_of_smooth ρ σ hV hW
    (smoothFiniteRepresentation_change_realScalars hV ρ hρ)
    (smoothFiniteRepresentation_change_realScalars hW σ hσ)
  have hτ : IsSmoothFiniteRepresentation (I := I) hP τ :=
    smoothFiniteRepresentation_change_realScalars hP τ hτ₀
  have hN (X : GroupLieAlgebra I K) (u : V × W) (hu : u ∈ f.graph) :
      finiteRepresentationDifferential hP τ hτ X u ∈ f.graph := by
    have h₁ := finiteRepresentationDifferential_natural_of_intertwining hV hP ρ τ hρ hτ
      (LinearMap.fst ℂ V W) (fun _ _ ↦ rfl) X u
    have h₂ := finiteRepresentationDifferential_natural_of_intertwining hW hP σ τ hσ hτ
      (LinearMap.snd ℂ V W) (fun _ _ ↦ rfl) X u
    change (finiteRepresentationDifferential hP τ hτ X u).1 =
      finiteRepresentationDifferential hV ρ hρ X u.1 at h₁
    change (finiteRepresentationDifferential hP τ hτ X u).2 =
      finiteRepresentationDifferential hW σ hσ X u.2 at h₂
    change u.2 = f u.1 at hu
    change (finiteRepresentationDifferential hP τ hτ X u).2 =
      f (finiteRepresentationDifferential hP τ hτ X u).1
    rw [h₂, h₁, hu, hf]
  intro g v
  have h := submodule_invariant_of_finiteRepresentationDifferential hP τ hτ f.graph hN
    g (v, f v) rfl
  exact h.symm

/-- An equivalence of the complexified differentiated actions of a connected Lie group
is an equivalence of its smooth finite-dimensional representations. -/
-- Deliberately unmarked: this constructs the representation equivalence from
-- the stated equivalence of differentials under the connectedness hypotheses.
def representationEquivOfComplexifiedDifferential
    {W 𝔞 : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    [LieRing 𝔞] [LieAlgebra ℂ 𝔞]
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hW σ)
    (e : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ 𝔞) (f : V ≃ₗ[ℂ] W)
    (hf : ∀ X v, f (complexifiedFiniteRepresentationLieHom hV ρ hρ (e.symm X) v) =
      complexifiedFiniteRepresentationLieHom hW σ hσ (e.symm X) (f v)) : ρ.Equiv σ :=
  Representation.Equiv.mk f fun g ↦ LinearMap.ext
    (isIntertwining_of_finiteRepresentationDifferential hV hW ρ σ hρ hσ f.toLinearMap
      (fun X v ↦ by
        simpa only [LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap,
          e.symm_apply_apply, complexifiedFiniteRepresentationLieHom_apply,
          complexifiedFiniteRepresentationDifferential_tmul, one_smul]
          using hf (e ((1 : ℂ) ⊗ₜ[ℝ] X)) v) g)

set_option backward.isDefEq.respectTransparency false in
/-- A vector annihilated by the orbit differential of a connected
smooth finite-dimensional representation is fixed by the group.

Blueprint: unitary_shimura.finite_representation_irreducibility
-/
theorem fixed_of_finiteRepresentationDifferential_eq_zero
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) (v : V)
    (hv : ∀ X : GroupLieAlgebra I K, finiteRepresentationDifferential hV ρ hρ X v = 0) :
    ∀ k : K, ρ k v = v := by
  let := hV
  let F := Fin (Module.finrank ℂ V) → ℂ
  let e := (Module.finBasis ℂ V).equivFun
  obtain ⟨R, hR, hact, hdiff⟩ := exists_smooth_units_realizing_finiteRepresentationDifferential hV ρ hρ
  let A : K →* (V ≃ₗ[ℂ] V) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ V).toMonoidHom.comp ρ.asGroupHom
  let S : Subgroup K := (MulAction.stabilizer (V ≃ₗ[ℂ] V) v).comap A
  have hS : S = ⊤ := by
    apply LieGroups.subgroup_eq_top_of_lieExp_mem (I := I)
    intro X
    change ρ (LieGroups.lieExp X) v = v
    apply e.injective
    let D : F →L[ℂ] F := LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieDifferential R X)
    have hExp : (R (LieGroups.lieExp X) : F →L[ℂ] F) = NormedSpace.exp D := by
      rw [LieGroups.lieExp_map R hR, ← lieGroupExp, units_val_lieGroupExp]
    rw [hact, hExp]
    have hD : D (e v) = 0 := by
      have he : e (finiteRepresentationDifferential hV ρ hρ X v) = D (e v) := hdiff X v
      rw [← he, hv, map_zero]
    have hpow (n : ℕ) : (D ^ (n + 1)) (e v) = 0 := by
      rw [pow_succ]
      change (D ^ n) (D (e v)) = 0
      rw [hD, map_zero]
    let ev : (F →L[ℂ] F) →L[ℂ] F := ContinuousLinearMap.apply ℂ F (e v)
    rw [NormedSpace.exp_eq_tsum ℂ]
    change ev (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • D ^ n) = e v
    rw [ev.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) D)]
    rw [tsum_eq_single 0]
    · simp [ev]
    · intro n hn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [map_smul]
      change (Nat.factorial (j + 1) : ℂ)⁻¹ • (D ^ (j + 1)) (e v) = 0
      rw [hpow, smul_zero]
  intro k
  have hk : k ∈ S := hS ▸ Subgroup.mem_top k
  exact hk

end Langlands.RealCoveringGroups
