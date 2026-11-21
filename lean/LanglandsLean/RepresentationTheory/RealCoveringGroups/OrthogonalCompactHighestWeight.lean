import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicHighestWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCompactIntertwinerLifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AdjointStableRepresentationDecomposition

/-! # Comparison of compact orthogonal highest weights

The home node is `unitary_shimura.orthogonal_isotropic_root_spaces`.
-/

noncomputable section

open scoped ContDiff Manifold MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {E H K V U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [IsTopologicalGroup K] [T2Space K] [ConnectedSpace K] [CompactSpace K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]

local notation "𝔨" => GroupLieAlgebra I K
local notation "𝔨ℂ" => (ℂ ⊗[ℝ] 𝔨)

local instance orthogonalCompactHighestWeightLEInfty : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance orthogonalCompactHighestWeightRegularity : LieGroup I (minSmoothness ℝ 3) K :=
  LieGroup.of_le (n := ∞) ENat.LEInfty.out

set_option backward.isDefEq.respectTransparency false in
omit [IsTopologicalGroup K] [ConnectedSpace K] [CompactSpace K] in
private theorem complexified_differential_natural
    (hV : Module.Finite ℂ V) (hU : Module.Finite ℂ U)
    (ρ : Representation ℂ K V) (σ : Representation ℂ K U)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hU σ)
    (f : ρ.IntertwiningMap σ) (X : 𝔨ℂ) (v : V) :
    f (complexifiedFiniteRepresentationLieHom hV ρ hρ X v) =
      complexifiedFiniteRepresentationLieHom hU σ hσ X (f v) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul c X =>
    simp only [complexifiedFiniteRepresentationLieHom_apply,
      complexifiedFiniteRepresentationDifferential_tmul, LinearMap.smul_apply, map_smul]
    exact congrArg (c • ·) (finiteRepresentationDifferential_natural_of_intertwining (I := I)
      hU hV σ ρ hσ hρ f.toLinearMap (f.isIntertwining ρ σ) X v)
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

set_option backward.isDefEq.respectTransparency false in
omit [ConnectedSpace K] [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] in
/-- A common eigenline for the complexified differential generates a simple
submodule under the compact group action.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem isSimpleModule_span_of_complexified_weight_line {J : Type*}
    (hU : Module.Finite ℂ U) (σ : Representation ℂ K U)
    (hσ : IsSmoothFiniteRepresentation (I := I) hU σ) (X : J → 𝔨ℂ) (weight : J → ℂ)
    (u : U) (hu : u ≠ 0)
    (he : ∀ j, complexifiedFiniteRepresentationLieHom hU σ hσ (X j) u = weight j • u)
    (hline : ∀ w, (∀ j, complexifiedFiniteRepresentationLieHom hU σ hσ (X j) w =
      weight j • w) → w ∈ ℂ ∙ u) :
    IsSimpleModule ℂ[K] (ℂ[K] ∙ σ.asModuleEquiv.symm u) := by
  let x := σ.asModuleEquiv.symm u
  let P := ℂ[K] ∙ x
  let : IsSemisimpleModule ℂ[K] σ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp
      (isSemisimpleRepresentation_of_smoothFinite hU σ hσ)
  have hP : P ≠ ⊥ := by
    intro h
    have hx : x ∈ P := Submodule.mem_span_singleton_self x
    rw [h, Submodule.mem_bot] at hx
    exact hu (σ.asModuleEquiv.symm.injective (by simpa only [x, map_zero] using hx))
  obtain ⟨S, hSP, hS⟩ := (IsSemisimpleModule.eq_bot_or_exists_simple_le P).resolve_left hP
  let : IsSimpleModule ℂ[K] S := hS
  let : Nontrivial S := IsSimpleModule.nontrivial ℂ[K] S
  obtain ⟨T, hT⟩ := exists_isCompl S
  let p := S.subtype.comp (S.projectionOnto T hT)
  let π := (Representation.IntertwiningMap.equivLinearMapAsModule σ σ).symm p
  have hpx : p x ≠ 0 := by
    intro h
    have hk : P ≤ LinearMap.ker p :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)
    obtain ⟨y, hy⟩ := exists_ne (0 : S)
    have hz := LinearMap.mem_ker.mp (hk (hSP y.property))
    change p y.val = 0 at hz
    rw [show p y.val = y.val from congrArg Subtype.val (S.projectionOnto_apply_left hT y)] at hz
    exact hy (Subtype.ext hz)
  have hp : π u ≠ 0 := by
    intro h
    change σ.asModuleEquiv (p x) = 0 at h
    exact hpx (σ.asModuleEquiv.injective (h.trans (map_zero σ.asModuleEquiv).symm))
  have hπ : π u ∈ ℂ ∙ u := by
    apply hline
    intro j
    have hn := complexified_differential_natural hU hU σ σ hσ hσ π (X j) u
    rw [he, map_smul] at hn
    exact hn.symm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hπ
  have hc₀ : c ≠ 0 := fun h ↦ hp (by simpa only [h, zero_smul] using hc.symm)
  have hp_eq : p x = c • x := by
    apply σ.asModuleEquiv.injective
    change π u = σ.asModuleEquiv (c • x)
    rw [map_smul, show σ.asModuleEquiv x = u from σ.asModuleEquiv.apply_symm_apply u, hc]
  have hx : x ∈ S := by
    have hmem : p x ∈ S := (S.projectionOnto T hT x).property
    rw [hp_eq] at hmem
    have h := S.smul_mem (algebraMap ℂ ℂ[K] c⁻¹) hmem
    rwa [algebraMap_smul, smul_smul, inv_mul_cancel₀ hc₀, one_smul] at h
  have hPS : P ≤ S := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  rw [show (ℂ[K] ∙ σ.asModuleEquiv.symm u) = S from le_antisymm hPS hSP]
  exact hS

set_option backward.isDefEq.respectTransparency false in
omit [ConnectedSpace K] [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] in
/-- The compact subrepresentation generated by a nonzero vector spanning
its common eigenspace for the complexified differential is irreducible.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem isIrreducible_of_complexified_weight_line {J : Type*}
    (hU : Module.Finite ℂ U) (σ : Representation ℂ K U)
    (hσ : IsSmoothFiniteRepresentation (I := I) hU σ) (X : J → 𝔨ℂ) (weight : J → ℂ)
    (u : U) (hu : u ≠ 0)
    (he : ∀ j, complexifiedFiniteRepresentationLieHom hU σ hσ (X j) u = weight j • u)
    (hline : ∀ w, (∀ j, complexifiedFiniteRepresentationLieHom hU σ hσ (X j) w =
      weight j • w) → w ∈ ℂ ∙ u)
    (P : Subrepresentation σ)
    (hP : P.toSubmodule = Submodule.span ℂ (Set.range fun g : K ↦ σ g u)) :
    Representation.IsIrreducible P.toRepresentation := by
  let x := σ.asModuleEquiv.symm u
  have hx : x ∈ P.asSubmodule := by
    change u ∈ P.toSubmodule
    rw [hP]
    exact Submodule.subset_span ⟨1, by simp⟩
  have hspan : P.asSubmodule = ℂ[K] ∙ x := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
    intro v hv
    change σ.asModuleEquiv v ∈ P.toSubmodule at hv
    rw [hP] at hv
    change v ∈ (ℂ[K] ∙ x : Submodule ℂ[K] σ.asModule)
    have hle : Submodule.span ℂ (Set.range fun g : K ↦ σ g u) ≤
        ((ℂ[K] ∙ x : Submodule ℂ[K] σ.asModule).restrictScalars ℂ).comap
          σ.asModuleEquiv.symm.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, rfl⟩
      change σ.asModuleEquiv.symm (σ g u) ∈ (ℂ[K] ∙ x : Submodule ℂ[K] σ.asModule)
      rw [Representation.asModuleEquiv_symm_map_rho]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
    have hv' : v ∈ (ℂ[K] ∙ x : Submodule ℂ[K] σ.asModule).restrictScalars ℂ := by
      simpa only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using hle hv
    exact hv'
  let : IsSimpleModule ℂ[K] P.asSubmodule := hspan ▸
    isSimpleModule_span_of_complexified_weight_line hU σ hσ X weight u hu he hline
  let τ := Representation.ofModule' (k := ℂ) (G := K) P.asSubmodule
  let : Representation.IsIrreducible τ := isIrreducible_ofModule'_of_isSimpleModule P.asSubmodule
  let f : τ.IntertwiningMap P.toRepresentation :=
    ⟨LinearMap.id, fun g ↦ LinearMap.ext fun v ↦ by
      apply Subtype.ext
      exact (σ.asModuleEquiv_symm_map_rho g (σ.asModuleEquiv v.val)).symm⟩
  let e := f.ofBijective (Function.bijective_id)
  apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
  let : AddCommGroup τ.asModule := τ.instAddCommGroupAsModule
  let : AddCommGroup P.toRepresentation.asModule := P.toRepresentation.instAddCommGroupAsModule
  let iso := LinearEquiv.ofBijective
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _ e.symm.toIntertwiningMap)
    e.symm.bijective
  exact IsSimpleModule.congr iso

section Isotropic

variable {J : Type*} [Fintype J] [DecidableEq J] {opp : J → J}

local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)

set_option backward.isDefEq.respectTransparency false in
omit [IsTopologicalGroup K] [CompactSpace K] in
/-- Transport of the complexified differential of a smooth irreducible
representation of a connected compact group is irreducible.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem isIrreducible_orthogonal_differential
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) (e : 𝔨ℂ ≃ₗ⁅ℂ⁆ L) :
    let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom
    letI : LieRingModule L V := LieRingModule.compLieHom V d
    letI : LieModule ℂ L V := LieModule.compLieHom V d
    LieModule.IsIrreducible ℂ L V := by
  let A := complexifiedFiniteRepresentationLieHom hV ρ hρ
  let : LieRingModule 𝔨ℂ V := LieRingModule.compLieHom V A
  let : LieModule ℂ 𝔨ℂ V := LieModule.compLieHom V A
  let : LieModule.IsIrreducible ℂ 𝔨ℂ V := isIrreducible_complexifiedFiniteRepresentation hV ρ hρ
  intro d
  let : LieRingModule L V := LieRingModule.compLieHom V d
  let : LieModule ℂ L V := LieModule.compLieHom V d
  let : Nontrivial V := IsSimpleModule.nontrivial ℂ[K] ρ.asModule
  apply LieModule.IsIrreducible.mk
  intro S hS
  let T : LieSubmodule ℂ 𝔨ℂ V :=
    { S.toSubmodule with
      lie_mem := fun {X v} hv ↦ by
        have h := S.lie_mem (x := e X) hv
        change A (e.symm (e X)) v ∈ S.toSubmodule at h
        rwa [e.symm_apply_apply] at h }
  have hT : T ≠ ⊥ := fun he ↦ hS (LieSubmodule.toSubmodule_injective
    (congrArg (fun U : LieSubmodule ℂ 𝔨ℂ V ↦ U.toSubmodule) he))
  exact LieSubmodule.toSubmodule_injective
    (congrArg (fun U : LieSubmodule ℂ 𝔨ℂ V ↦ U.toSubmodule)
      ((eq_bot_or_eq_top T).resolve_left hT))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- An irreducible smooth compact representation embeds into any smooth
finite-dimensional representation with the same orthogonal highest weight
when the corresponding highest-weight space in the latter is a line.
The embedding maps the prescribed highest-weight vector to the prescribed
generator of that line.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem exists_orthogonalCompactIntertwiner_of_highestWeight_line
    (hopp : Function.Involutive opp) (h : J → ℝ)
    (hh : ∀ i, h (opp i) = -h i) (hi : Function.Injective h)
    (hV : Module.Finite ℂ V) (hU : Module.Finite ℂ U)
    (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (σ : Representation ℂ K U)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hU σ)
    (e : 𝔨ℂ ≃ₗ⁅ℂ⁆ L)
    (v : V) (u : U) (hv : v ≠ 0) (hu : u ≠ 0)
    (χ : ∀ (a : J → ℂ), (∀ i, a (opp i) = -a i) → ℂ) :
    let D := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom
    let F := (complexifiedFiniteRepresentationLieHom hU σ hσ).comp e.symm.toLieHom
    let Z := orthogonalPairingDiagonal opp hopp (fun i ↦ (h i : ℂ)) (by
      intro i
      rw [hh, Complex.ofReal_neg])
    (∀ a ha, D (orthogonalPairingDiagonal opp hopp a ha) v = (χ a ha) • v) →
    (∀ a ha, F (orthogonalPairingDiagonal opp hopp a ha) u = (χ a ha) • u) →
    (∀ w, (∀ a ha, F (orthogonalPairingDiagonal opp hopp a ha) w = (χ a ha) • w) →
      w ∈ ℂ ∙ u) →
    (∀ (α : ℂ), 0 < α.re → ∀ X ∈ (LieModule.toEnd ℂ L L Z).eigenspace α,
      D X v = 0 ∧ F X u = 0) →
    ∃ f : ρ.IntertwiningMap σ, Function.Injective f ∧ f v = u := by
  intro D F Z hvD huF hline hpos
  let := hU
  let x := σ.asModuleEquiv.symm u
  let S := ℂ[K] ∙ x
  let Jd := {a : J → ℂ // ∀ i, a (opp i) = -a i}
  let X (a : Jd) := e.symm (orthogonalPairingDiagonal opp hopp a.val a.property)
  let : IsSimpleModule ℂ[K] S :=
    isSimpleModule_span_of_complexified_weight_line hU σ hσ X
      (fun a ↦ χ a.val a.property) u hu
      (fun a ↦ huF a.val a.property) (fun w hw ↦ hline w
        (fun a ha ↦ hw (⟨a, ha⟩ : Jd)))
  have hxS : x ∈ S := Submodule.mem_span_singleton_self x
  let τ := Representation.ofModule' (k := ℂ) (G := K) S
  let : Representation.IsIrreducible τ := isIrreducible_ofModule'_of_isSimpleModule S
  let j : τ.IntertwiningMap σ :=
    ⟨σ.asModuleEquiv.toLinearMap.comp (S.subtype.restrictScalars ℂ), fun g ↦ by
      ext y
      change σ.asModuleEquiv (MonoidAlgebra.of ℂ K g • (y : σ.asModule)) =
        σ g (σ.asModuleEquiv (y : σ.asModule))
      rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]⟩
  have hj : Function.Injective j := σ.asModuleEquiv.injective.comp S.subtype_injective
  let : Module ℝ S := Module.restrictScalars ℝ ℂ S
  let : IsScalarTower ℝ ℂ S := IsScalarTower.restrictScalars ℝ ℂ S
  let hSfin : Module.Finite ℂ S := Module.Finite.of_injective j.toLinearMap hj
  let hτ := isSmoothFiniteRepresentation_of_injective_intertwining hU hSfin σ τ hσ j.toLinearMap
    hj (j.isIntertwining τ σ)
  let y : S := ⟨x, hxS⟩
  have hjy : j y = u := σ.asModuleEquiv.apply_symm_apply u
  have hy : y ≠ 0 := fun he ↦ hu (by rw [← hjy, he, map_zero])
  let A := (complexifiedFiniteRepresentationLieHom hSfin τ hτ).comp e.symm.toLieHom
  have hnat (X : L) (z : S) : j (A X z) = F X (j z) :=
    complexified_differential_natural hSfin hU τ σ hτ hσ j (e.symm X) z
  let : LieRingModule L V := LieRingModule.compLieHom V D
  let : LieModule ℂ L V := LieModule.compLieHom V D
  let : LieRingModule L S := LieRingModule.compLieHom S A
  let : LieModule ℂ L S := LieModule.compLieHom S A
  let : LieModule.IsIrreducible ℂ L V := isIrreducible_orthogonal_differential hV ρ hρ e
  let : LieModule.IsIrreducible ℂ L S := isIrreducible_orthogonal_differential hSfin τ hτ e
  have hyD (a : J → ℂ) (ha : ∀ i, a (opp i) = -a i) :
      A (orthogonalPairingDiagonal opp hopp a ha) y = (χ a ha) • y := by
    apply hj
    rw [hnat, map_smul, hjy, huF]
  obtain ⟨f, hf⟩ := exists_orthogonalLieModuleEquiv_of_same_highestWeight
    hopp h hh hi v y hv hy (fun a ha ↦ ⟨χ a ha, hvD a ha, hyD a ha⟩) (by
      dsimp only
      intro α hα X hX
      obtain ⟨h₁, h₂⟩ := hpos α hα X hX
      refine ⟨h₁, hj ?_⟩
      change j (A X y) = j 0
      rw [hnat, hjy, map_zero, h₂])
  have hdiff (X : 𝔨) (z : V) :
      f (finiteRepresentationDifferential hV ρ hρ X z) =
        finiteRepresentationDifferential hSfin τ hτ X (f z) := by
    have he := f.map_lie (e ((1 : ℂ) ⊗ₜ[ℝ] X)) z
    change f (complexifiedFiniteRepresentationLieHom hV ρ hρ
      (e.symm (e ((1 : ℂ) ⊗ₜ[ℝ] X))) z) =
      complexifiedFiniteRepresentationLieHom hSfin τ hτ (e.symm (e ((1 : ℂ) ⊗ₜ[ℝ] X))) (f z) at he
    rw [e.symm_apply_apply, complexifiedFiniteRepresentationLieHom_apply,
      complexifiedFiniteRepresentationLieHom_apply] at he
    simpa only [complexifiedFiniteRepresentationDifferential_tmul, one_smul] using he
  let fK : ρ.Equiv τ :=
    Representation.Equiv.mk f.toLinearEquiv (fun g ↦ LinearMap.ext fun z ↦
      isIntertwining_of_finiteRepresentationDifferential hV hSfin ρ τ hρ hτ
        f.toLinearEquiv.toLinearMap hdiff g z)
  exact ⟨j.comp fK.toIntertwiningMap, hj.comp f.injective, congrArg j hf |>.trans hjy⟩

end Isotropic

end Langlands.RealCoveringGroups
