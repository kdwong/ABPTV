import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedFiniteRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialLocal
import LieGroups.ConnectedGeneration
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RepresentationTheory.Irreducible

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

section Exponential

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F]

local instance finiteIrreducibilityCompleteSpace : CompleteSpace F :=
  FiniteDimensional.complete ℂ F

private theorem exp_preserves_submodule (P : Submodule ℂ F) (D : F →L[ℂ] F)
    (hD : ∀ w ∈ P, D w ∈ P) (w : F) (hw : w ∈ P) :
    NormedSpace.exp D w ∈ P := by
  have hp (n : ℕ) : ∀ z ∈ P, (D ^ n) z ∈ P := by
    induction n with
    | zero => intro z hz; simpa only [pow_zero, one_apply_eq_self] using hz
    | succ n ih =>
      intro z hz
      rw [pow_succ']
      exact hD _ (ih z hz)
  let eval : (F →L[ℂ] F) →L[ℂ] F := ContinuousLinearMap.apply ℂ F w
  rw [NormedSpace.exp_eq_tsum ℂ]
  change eval (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • D ^ n) ∈ P
  rw [eval.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) D)]
  exact tsum_mem P.closed_of_finiteDimensional fun n ↦
    P.smul_mem _ (hp n w hw)

end Exponential

attribute [local instance] LieRing.ofAssociativeRing

local instance finiteIrreducibilityRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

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
    rw [LieGroups.lieExp_map R hR, ← lieGroupExp_eq_lieExp, units_val_lieGroupExp]
  have hInvExp (X : GroupLieAlgebra I K) (v : V) (hv : v ∈ N) :
      ρ (LieGroups.lieExp X) v ∈ N := by
    have he : e (ρ (LieGroups.lieExp X) v) ∈ P := by
      rw [hact, hExp]
      exact exp_preserves_submodule P (D X) (hD X) (e v) ⟨v, hv, rfl⟩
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
  intro d
  let : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieRingModule.compLieHom V d
  let : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieModule.compLieHom V d
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ K) ρ.asModule
  apply LieModule.IsIrreducible.mk
  intro N hN
  have hND (X : GroupLieAlgebra I K) (v : V) (hv : v ∈ N) :
      finiteRepresentationDifferential hV ρ hρ X v ∈ N := by
    have hm := N.lie_mem (x := (1 : ℂ) ⊗ₜ[ℝ] X) hv
    change complexifiedFiniteRepresentationDifferential hV ρ hρ ((1 : ℂ) ⊗ₜ[ℝ] X) v ∈ N at hm
    simpa only [complexifiedFiniteRepresentationDifferential_tmul, one_smul] using hm
  let P : Subrepresentation ρ :=
    ⟨N.toSubmodule, fun g v hv ↦
      submodule_invariant_of_finiteRepresentationDifferential hV ρ hρ N.toSubmodule hND g v hv⟩
  rcases eq_bot_or_eq_top P with hP | hP
  · have he : N = ⊥ := by
      apply LieSubmodule.toSubmodule_injective
      exact congrArg Subrepresentation.toSubmodule hP
    exact (hN he).elim
  · apply LieSubmodule.toSubmodule_injective
    exact congrArg Subrepresentation.toSubmodule hP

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
  let := hV
  let := hW
  obtain ⟨R, hR, hRact, hRdiff⟩ := exists_smooth_units_realizing_finiteRepresentationDifferential hV ρ hρ
  obtain ⟨S, hS, hSact, hSdiff⟩ := exists_smooth_units_realizing_finiteRepresentationDifferential hW σ hσ
  let eV := (Module.finBasis ℂ V).equivFun
  let eW := (Module.finBasis ℂ W).equivFun
  let F := Fin (Module.finrank ℂ V) → ℂ
  let G := Fin (Module.finrank ℂ W) → ℂ
  let A : F →L[ℂ] G := (eW.toLinearMap.comp (f.comp eV.symm.toLinearMap)).toContinuousLinearMap
  let M : Subgroup K :=
    { carrier := {g | ∀ v, f (ρ g v) = σ g (f v)}
      one_mem' := by
        change ∀ v, f (ρ 1 v) = σ 1 (f v)
        simp
      mul_mem' := by
        intro g h hg hh
        change ∀ v, f (ρ (g * h) v) = σ (g * h) (f v)
        change ∀ v, f (ρ g v) = σ g (f v) at hg
        change ∀ v, f (ρ h v) = σ h (f v) at hh
        intro v
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hg, hh]
      inv_mem' := by
        intro g hg
        change ∀ v, f (ρ g⁻¹ v) = σ g⁻¹ (f v)
        change ∀ v, f (ρ g v) = σ g (f v) at hg
        intro v
        have he := congrArg (σ g⁻¹) (hg (ρ g⁻¹ v))
        simpa [← Module.End.mul_apply, ← map_mul] using he.symm }
  have hM : M = ⊤ := by
    apply LieGroups.subgroup_eq_top_of_lieExp_mem (I := I)
    intro X
    change ∀ v, f (ρ (LieGroups.lieExp X) v) = σ (LieGroups.lieExp X) (f v)
    intro v
    let D : F →L[ℂ] F := LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieDifferential R X)
    let E' : G →L[ℂ] G := LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieDifferential S X)
    have hD (u : F) : A (D u) = E' (A u) := by
      obtain ⟨w, rfl⟩ := eV.surjective u
      change eW (f (eV.symm (D (eV w)))) = E' (eW (f (eV.symm (eV w))))
      have hRV : eV (finiteRepresentationDifferential hV ρ hρ X w) = D (eV w) := hRdiff X w
      have hSW : eW (finiteRepresentationDifferential hW σ hσ X (f w)) =
          E' (eW (f w)) := hSdiff X (f w)
      rw [← hRV, eV.symm_apply_apply, eV.symm_apply_apply, hf, hSW]
    have hDR : (R (LieGroups.lieExp X) : F →L[ℂ] F) = NormedSpace.exp D := by
      rw [LieGroups.lieExp_map R hR, ← lieGroupExp_eq_lieExp, units_val_lieGroupExp]
    have hDS : (S (LieGroups.lieExp X) : G →L[ℂ] G) = NormedSpace.exp E' := by
      rw [LieGroups.lieExp_map S hS, ← lieGroupExp_eq_lieExp, units_val_lieGroupExp]
    have hpow (n : ℕ) (u : F) : A ((D ^ n) u) = (E' ^ n) (A u) := by
      induction n generalizing u with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ]
        change A ((D ^ n) (D u)) = (E' ^ n) (E' (A u))
        rw [ih, hD]
    apply eW.injective
    have hL : eV (ρ (LieGroups.lieExp X) v) =
        (R (LieGroups.lieExp X) : F →L[ℂ] F) (eV v) := hRact _ _
    have hR' : eW (σ (LieGroups.lieExp X) (f v)) =
        (S (LieGroups.lieExp X) : G →L[ℂ] G) (eW (f v)) := hSact _ _
    rw [hDR] at hL
    rw [hDS] at hR'
    have hA (w : V) : A (eV w) = eW (f w) := by
      change eW (f (eV.symm (eV w))) = eW (f w)
      rw [eV.symm_apply_apply]
    rw [← hA (ρ (LieGroups.lieExp X) v)]
    rw [hL, hR']
    rw [← hA v]
    let evF : (F →L[ℂ] F) →L[ℂ] F := ContinuousLinearMap.apply ℂ F (eV v)
    let evG : (G →L[ℂ] G) →L[ℂ] G := ContinuousLinearMap.apply ℂ G (A (eV v))
    rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
    change (A.comp evF) (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • D ^ n) =
      evG (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • E' ^ n)
    rw [(A.comp evF).map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) D),
      evG.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) E')]
    congr 1
    funext n
    simp only [map_smul, ContinuousLinearMap.comp_apply, evF, evG, ContinuousLinearMap.apply_apply, hpow]
  intro g v
  have hg : g ∈ M := hM ▸ Subgroup.mem_top g
  exact (show ∀ w, f (ρ g w) = σ g (f w) from hg) v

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
      rw [LieGroups.lieExp_map R hR, ← lieGroupExp_eq_lieExp, units_val_lieGroupExp]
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
