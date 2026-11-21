import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionExactness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCompactIntertwinerLifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteTensorProductDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AdjointStableRepresentationDecomposition
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactAction

/-! # Spherical joint eigenvalues of the complexified compact differential -/

noncomputable section

open Module Representation
open scoped ContDiff Manifold MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

local instance sphericalWeightsReal (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance sphericalWeightsTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

variable {E H C K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group C] [Group K] [TopologicalSpace K] [ChartedSpace H K]

local notation "𝔨ℂ" => (ℂ ⊗[ℝ] GroupLieAlgebra I K)
local notation "D" => complexifiedFiniteRepresentationDifferential

section Differential

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

set_option backward.isDefEq.respectTransparency false in
private theorem complexified_tprod_apply
    (ρ : Representation ℂ K V) (τ : Representation ℂ K W)
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W) (hT : Module.Finite ℂ (V ⊗[ℂ] W))
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hτ : IsSmoothFiniteRepresentation (I := I) hW τ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hT (ρ.tprod τ))
    (X : 𝔨ℂ) (v : V) (w : W) :
    D hT (ρ.tprod τ) hσ X (v ⊗ₜ[ℂ] w) =
      (D hV ρ hρ X v ⊗ₜ[ℂ] w) + (v ⊗ₜ[ℂ] D hW τ hτ X w) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul c X =>
    simp only [complexifiedFiniteRepresentationDifferential_tmul, LinearMap.smul_apply]
    rw [finiteRepresentationDifferential_tprod_tmul ρ τ hV hW hT hρ hτ hσ X v w]
    simp only [smul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  | add X Y hX hY =>
    simp only [map_add, LinearMap.add_apply, hX, hY, TensorProduct.add_tmul,
      TensorProduct.tmul_add]
    abel

set_option backward.isDefEq.respectTransparency false in
private theorem complexified_natural
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K V) (τ : Representation ℂ K W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hτ : IsSmoothFiniteRepresentation (I := I) hW τ)
    (p : V →ₗ[ℂ] W) (hp : ∀ g v, p (ρ g v) = τ g (p v))
    (X : 𝔨ℂ) (v : V) :
    p (D hV ρ hρ X v) = D hW τ hτ X (p v) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul c X =>
    simp only [complexifiedFiniteRepresentationDifferential_tmul, LinearMap.smul_apply, map_smul]
    exact congrArg (c • ·)
      (finiteRepresentationDifferential_natural_of_intertwining hW hV τ ρ hτ hρ p hp X v)
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

end Differential

private theorem complexified_trivial_apply (X : 𝔨ℂ)
    (h : Module.Finite ℂ ℂ)
    (hs : IsSmoothFiniteRepresentation (I := I) h (Representation.trivial ℂ K ℂ))
    (v : ℂ) : D h _ hs X v = 0 := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul c X =>
    rw [complexifiedFiniteRepresentationDifferential_tmul, LinearMap.smul_apply,
      finiteRepresentationDifferential_apply]
    have hder : finiteOrbitDerivative h (Representation.trivial ℂ K ℂ) v X = 0 := by
      let := h
      let e := (Module.finBasis ℂ ℂ).equivFun
      apply e.injective
      rw [finiteOrbitDerivative_map h _ e hs, map_zero]
      change (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℂ ℂ) → ℂ) (fun _ : K ↦ e v) 1) X = 0
      simp
    rw [hder, smul_zero]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY, add_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Joint eigenvalue families with nonzero evaluation under an invariant functional
form an additive submonoid for a fixed family in the complexified Lie algebra.

Blueprint: unitary_shimura.compact_spherical_joint_eigenweights
-/
def compactSphericalJointEigenweights {A : Type*} (i : C →* K) (X : A → 𝔨ℂ) :
    AddSubmonoid (A → ℂ) where
  carrier := {χ | ∃ (V : FDRep ℂ K)
    (hV : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ V) V.ρ)
    (v : V) (l : V →ₗ[ℂ] ℂ), l v ≠ 0 ∧
      (∀ c t, l (V.ρ (i c) t) = l t) ∧
      ∀ a, D inferInstance V.ρ hV (X a) v = χ a • v}
  zero_mem' := by
    let ρ := Representation.trivial ℂ K ℂ
    let V := FDRep.of ρ
    let e := (Module.finBasis ℂ ℂ).equivFun
    have hs : IsSmoothFiniteRepresentation (I := I) inferInstance ρ :=
      (isSmoothFiniteRepresentation_iff_contMDiff inferInstance ρ e).mpr
        (fun v ↦ by change ContMDiff I 𝓘(ℝ, _) ∞ (fun _ : K ↦ e v); exact contMDiff_const)
    refine ⟨V, hs, 1, LinearMap.id, one_ne_zero, fun _ _ ↦ rfl, fun a ↦ ?_⟩
    change D inferInstance ρ hs (X a) 1 = (0 : ℂ) • 1
    rw [complexified_trivial_apply, zero_smul]
  add_mem' := by
    rintro χ μ ⟨V, hV, v, l, hl, hlC, hv⟩ ⟨W, hW, w, m, hm, hmC, hw⟩
    obtain ⟨hT, hs⟩ := isSmoothFiniteRepresentation_tprod V.ρ W.ρ
      inferInstance inferInstance hV hW
    let := hT
    let ρ := Representation.tprod V.ρ W.ρ
    let T := FDRep.of ρ
    let f : V ⊗[ℂ] W →ₗ[ℂ] ℂ :=
      TensorProduct.lift (((LinearMap.mul ℂ ℂ).compl₂ m).comp l)
    have hf (z : V) (t : W) : f (z ⊗ₜ[ℂ] t) = l z * m t := rfl
    refine ⟨T, hs, v ⊗ₜ[ℂ] w, f, (hf v w).symm ▸ mul_ne_zero hl hm, ?_, fun a ↦ ?_⟩
    · intro c z
      change f (ρ (i c) z) = f z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z t hz ht => simp only [map_add, hz, ht]
      | tmul z t =>
        simp only [ρ, Representation.tprod_apply, TensorProduct.map_tmul, hf, hlC, hmC]
    · change D hT ρ hs (X a) (v ⊗ₜ[ℂ] w) = (χ a + μ a) • (v ⊗ₜ[ℂ] w)
      rw [complexified_tprod_apply V.ρ W.ρ inferInstance inferInstance hT hV hW hs,
        hv a, hw a, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_smul]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A spherical joint eigenvalue family occurs in an irreducible type in the
smooth compact-finite functions, with a vector of nonzero value at the identity.

Blueprint: unitary_shimura.compact_spherical_joint_eigenweights
-/
theorem exists_smoothIrreducibleCoinduced_of_mem_compactSphericalJointEigenweights
    [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    {A : Type*} (i : C →* K) (X : A → 𝔨ℂ) (χ : A → ℂ)
    (hχ : χ ∈ compactSphericalJointEigenweights i X) :
    let τ₀ := Representation.trivial ℂ C ℂ
    let F := smoothLocallyFinitePart I (coind i τ₀)
    ∃ (T : FDRep ℂ K) (hT : IsSmoothFiniteRepresentation (I := I) inferInstance T.ρ),
      IsIrreducible T.ρ ∧
      ∃ (p : IntertwiningMap T.ρ F.toRepresentation) (v : T), Function.Injective p ∧
        (p v).val.val 1 ≠ 0 ∧ ∀ a, D inferInstance T.ρ hT (X a) v = χ a • v := by
  classical
  intro τ₀ F
  obtain ⟨V, hV, v, l, hl, hlC, hv⟩ := hχ
  let ρ : Representation ℂ K V := V.ρ
  let R := MonoidAlgebra ℂ K
  let : IsSemisimpleRepresentation ρ := isSemisimpleRepresentation_of_smoothFinite _ ρ hV
  let : IsSemisimpleModule R ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp inferInstance
  let : Module.Finite R ρ.asModule :=
    Module.Finite.of_restrictScalars_finite ℂ R ρ.asModule
  obtain ⟨n, P, e, hP⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R ρ.asModule
  let J (j : Fin n) : P j →ₗ[R] ρ.asModule :=
    e.symm.toLinearMap.comp (DFinsupp.lsingle (R := R) (M := fun i : Fin n ↦ ↥(P i)) j)
  let Q (j : Fin n) : ρ.asModule →ₗ[R] P j := (DFinsupp.lapply j).comp e.toLinearMap
  let jV (j : Fin n) : P j →ₗ[ℂ] V := ρ.asModuleEquiv.toLinearMap.comp ((J j).restrictScalars ℂ)
  let pV (j : Fin n) : V →ₗ[ℂ] P j :=
    ((Q j).restrictScalars ℂ).comp ρ.asModuleEquiv.symm.toLinearMap
  have hsum : ∑ j : Fin n, jV j (pV j v) = v := by
    apply ρ.asModuleEquiv.symm.injective
    rw [map_sum]
    apply e.injective
    rw [map_sum]
    apply DFinsupp.ext
    intro j
    simp only [DFinsupp.finsetSum_apply]
    rw [Finset.sum_eq_single j]
    · change (e (ρ.asModuleEquiv.symm (ρ.asModuleEquiv
        (e.symm (DFinsupp.single j (e (ρ.asModuleEquiv.symm v) j)))))) j = _
      simp
    · intro t _ ht
      change (e (ρ.asModuleEquiv.symm (ρ.asModuleEquiv
        (e.symm (DFinsupp.single t (e (ρ.asModuleEquiv.symm v) t)))))) j = 0
      simp [DFinsupp.single_eq_of_ne (Ne.symm ht)]
    · simp
  obtain ⟨j, hj⟩ : ∃ j : Fin n, l (jV j (pV j v)) ≠ 0 := by
    by_contra! h
    apply hl
    rw [← hsum, map_sum, Finset.sum_eq_zero (fun j _ ↦ h j)]
  let : IsSimpleModule R (P j) := hP j
  let σ := Representation.ofModule' (k := ℂ) (G := K) (P j)
  have hjV : Function.Injective (jV j) := by
    intro x y he
    change ρ.asModuleEquiv (e.symm (DFinsupp.single j x)) =
      ρ.asModuleEquiv (e.symm (DFinsupp.single j y)) at he
    have he' := e.symm.injective (ρ.asModuleEquiv.injective he)
    have hj := congrArg (fun z : Π₀ t, ↥(P t) ↦ z j) he'
    simpa only [DFinsupp.single_eq_same] using hj
  have hi (k : K) (w : P j) : jV j (σ k w) = ρ k (jV j w) := by
    change ρ.asModuleEquiv (J j ((MonoidAlgebra.of ℂ K k) • w)) = _
    rw [map_smul, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
    rfl
  have hp (k : K) (w : V) : pV j (ρ k w) = σ k (pV j w) := by
    have he := ρ.asModuleEquiv_map_smul (MonoidAlgebra.of ℂ K k) (ρ.asModuleEquiv.symm w)
    rw [Representation.asAlgebraHom_of, LinearEquiv.apply_symm_apply] at he
    have he' : ρ.asModuleEquiv.symm (ρ k w) =
        (MonoidAlgebra.of ℂ K k) • ρ.asModuleEquiv.symm w := by
      rw [← he, LinearEquiv.symm_apply_apply]
    change Q j (ρ.asModuleEquiv.symm (ρ k w)) =
      (MonoidAlgebra.of ℂ K k) • Q j (ρ.asModuleEquiv.symm w)
    rw [he', map_smul]
  let hW : Module.Finite ℂ (P j) := Module.Finite.of_injective (jV j) hjV
  let := hW
  let T := FDRep.of σ
  have hT : IsSmoothFiniteRepresentation (I := I) hW σ :=
    isSmoothFiniteRepresentation_of_injective_intertwining _ hW ρ σ hV (jV j) hjV hi
  have hir : IsIrreducible σ := isIrreducible_ofModule'_of_isSimpleModule (P j)
  let L : P j →ₗ[ℂ] ℂ := l.comp (jV j)
  let a : IntertwiningMap (σ.comp i) τ₀ :=
    ⟨L, fun c ↦ LinearMap.ext fun w ↦ by
      change l (jV j (σ (i c) w)) = l (jV j w)
      rw [hi, hlC]⟩
  let : AddCommGroup (coindV i τ₀) := Submodule.addCommGroup (R := ℂ) (M := K → ℂ) _
  let : AddCommGroup ↥F.toSubmodule :=
    Submodule.addCommGroup (R := ℂ) (M := coindV i τ₀) _
  let eF := smoothCompactCoinducedIntertwiningEquiv i σ τ₀ hW hT
  let f : IntertwiningMap σ F.toRepresentation := eF.symm a
  let w := pV j v
  have he : (f w).val.val 1 = L w := by
    have heq := DFunLike.congr_fun (eF.apply_symm_apply a) w
    exact heq
  have hfw : (f w).val.val 1 ≠ 0 := by
    rw [he]
    exact hj
  have hf : f ≠ 0 := by
    intro hz
    apply hfw
    rw [hz]
    rfl
  let : IsIrreducible σ := hir
  have hor : Function.Injective f ∨ f = 0 :=
    IsIrreducible.injective_or_eq_zero (V := ↥(P j)) (W := ↥F.toSubmodule)
      (ρ := σ) (σ := F.toRepresentation) f
  have hfi : Function.Injective f := hor.resolve_right hf
  refine ⟨T, hT, hir, f, w, hfi, hfw, ?_⟩
  intro b
  change D hW σ hT (X b) (pV j v) = χ b • pV j v
  rw [← complexified_natural _ hW ρ σ hV hT (pV j) hp, hv b, map_smul]

end Langlands.RealCoveringGroups
