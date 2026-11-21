import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothRepresentationRestriction
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Rotation spectra of external tensor products -/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance compactTensorModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance compactTensorScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

/-- Coordinate projections to an intertwining factor detect every eigenvalue. -/
theorem hasEigenvalue_of_intertwining_coordinates
    {A B ι : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (a : Module.End ℂ A) (b : Module.End ℂ B) (e : A ≃ₗ[ℂ] ι →₀ B)
    (h : ∀ v j, e (a v) j = b (e v j)) {z : ℂ} (hz : a.HasEigenvalue z) :
    b.HasEigenvalue z := by
  obtain ⟨v, hv, hv₀⟩ := hz.exists_hasEigenvector
  have he := Module.End.mem_eigenspace_iff.mp hv
  obtain ⟨j, hj⟩ : ∃ j, e v j ≠ 0 := by
    by_contra! h₀
    apply hv₀
    apply e.injective
    apply Finsupp.ext
    intro i
    rw [map_zero, Finsupp.zero_apply]
    exact h₀ i
  refine Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, hj⟩
  rw [← h, he, map_smul, Finsupp.smul_apply]

private abbrev compactExternalTensor
    {K L V W : Type*} [Group K] [Group L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ K V) (σ : Representation ℂ L W) :
    Representation ℂ (K × L) (V ⊗[ℂ] W) :=
  Representation.tprod (ρ.comp (MonoidHom.fst K L)) (σ.comp (MonoidHom.snd K L))

section Product

variable {E F X Y K L V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y]
    {I : ModelWithCorners ℝ E X} {J : ModelWithCorners ℝ F Y}
    [Group K] [TopologicalSpace K] [ChartedSpace X K]
    [Group L] [TopologicalSpace L] [ChartedSpace Y L]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (ρ : Representation ℂ K V) (σ : Representation ℂ L W)

variable (hπ : IsSmoothFiniteRepresentation (I := I.prod J) inferInstance
  (compactExternalTensor ρ σ))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- Every imaginary rotation eigenvalue of the external tensor along
the first compact factor is an eigenvalue of that factor.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem hasEigenvalue_externalTensorProduct_left_rotation
    (hρ : IsSmoothFiniteRepresentation (I := I) inferInstance ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1) {z : ℂ}
    (hz : (imaginaryFiniteRepresentationDifferential inferInstance (compactExternalTensor ρ σ) hπ
      (rootCompactGenerator (I := I.prod J) (fun t ↦ (γ t, (1 : L)))
        (Prod.ext h0 rfl))).HasEigenvalue z) :
    (imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue z := by
  classical
  let e := TensorProduct.equivFinsuppOfBasisRight (M := V) (Module.finBasis ℂ W)
  let F j := (Finsupp.lapply j).comp e.toLinearMap
  have ht : ContMDiff 𝓘(ℝ, ℝ) (I.prod J) ∞ (fun t ↦ (γ t, (1 : L))) :=
    hs.prodMk contMDiff_const
  apply hasEigenvalue_of_intertwining_coordinates _ _ e _ hz
  intro v j
  have hi (t : ℝ) (x : V ⊗[ℂ] W) :
      F j ((compactExternalTensor ρ σ) (γ t, 1) x) = ρ (γ t) (F j x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      change e (TensorProduct.map (ρ (γ t)) (σ 1) (x ⊗ₜ[ℂ] y)) j =
        ρ (γ t) (e (x ⊗ₜ[ℂ] y) j)
      simp only [TensorProduct.map_tmul, map_one, Module.End.one_apply, e,
        TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul]
  exact imaginaryFiniteRepresentationDifferential_intertwines_of_curves
    inferInstance inferInstance (compactExternalTensor ρ σ) ρ hπ hρ
    (fun t ↦ (γ t, 1)) γ ht hs (Prod.ext h0 rfl) h0
    (F j) hi v

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- Every imaginary rotation eigenvalue of the external tensor along
the second compact factor is an eigenvalue of that factor.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem hasEigenvalue_externalTensorProduct_right_rotation
    (hσ : IsSmoothFiniteRepresentation (I := J) inferInstance σ)
    (γ : ℝ → L) (hs : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) (h0 : γ 0 = 1) {z : ℂ}
    (hz : (imaginaryFiniteRepresentationDifferential inferInstance (compactExternalTensor ρ σ) hπ
      (rootCompactGenerator (I := I.prod J) (fun t ↦ ((1 : K), γ t))
        (Prod.ext rfl h0))).HasEigenvalue z) :
    (imaginaryFiniteRepresentationDifferential inferInstance σ hσ
      (rootCompactGenerator (I := J) γ h0)).HasEigenvalue z := by
  classical
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := W) (Module.finBasis ℂ V)
  let F j := (Finsupp.lapply j).comp e.toLinearMap
  have ht : ContMDiff 𝓘(ℝ, ℝ) (I.prod J) ∞ (fun t ↦ ((1 : K), γ t)) :=
    contMDiff_const.prodMk hs
  apply hasEigenvalue_of_intertwining_coordinates _ _ e _ hz
  intro v j
  have hi (t : ℝ) (x : V ⊗[ℂ] W) :
      F j ((compactExternalTensor ρ σ) (1, γ t) x) = σ (γ t) (F j x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      change e (TensorProduct.map (ρ 1) (σ (γ t)) (x ⊗ₜ[ℂ] y)) j =
        σ (γ t) (e (x ⊗ₜ[ℂ] y) j)
      simp only [TensorProduct.map_tmul, map_one, Module.End.one_apply, e,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
  exact imaginaryFiniteRepresentationDifferential_intertwines_of_curves
    inferInstance inferInstance (compactExternalTensor ρ σ) σ hπ hσ
    (fun t ↦ (1, γ t)) γ ht hs (Prod.ext rfl h0) h0
    (F j) hi v

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The smooth external tensor has the common spectral bound along all
rotations obtained from the two factors separately.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_smooth_externalTensorProduct_rotation_bound
    {A B : Type*}
    (hρ : IsSmoothFiniteRepresentation (I := I) inferInstance ρ)
    (hσ : IsSmoothFiniteRepresentation (I := J) inferInstance σ)
    (γ : A → ℝ → K) (η : B → ℝ → L)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (hη : ∀ j, ContMDiff 𝓘(ℝ, ℝ) J ∞ (η j))
    (hγ₀ : ∀ i, γ i 0 = 1) (hη₀ : ∀ j, η j 0 = 1) (c : ℝ)
    (hρlevel : ∀ i z, (imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
      (rootCompactGenerator (I := I) (γ i) (hγ₀ i))).HasEigenvalue z → ‖z‖ ≤ c)
    (hσlevel : ∀ j z, (imaginaryFiniteRepresentationDifferential inferInstance σ hσ
      (rootCompactGenerator (I := J) (η j) (hη₀ j))).HasEigenvalue z → ‖z‖ ≤ c) :
    let rot : A ⊕ B → ℝ → K × L :=
      Sum.elim (fun i t ↦ (γ i t, 1)) (fun j t ↦ (1, η j t))
    let h₀ : ∀ j, rot j 0 = 1 := Sum.rec
      (fun i ↦ Prod.ext (hγ₀ i) rfl) (fun j ↦ Prod.ext rfl (hη₀ j))
    ∃ hπ : IsSmoothFiniteRepresentation (I := I.prod J) inferInstance
        (compactExternalTensor ρ σ),
      ∀ j z, (imaginaryFiniteRepresentationDifferential inferInstance (compactExternalTensor ρ σ)
        hπ (rootCompactGenerator (I := I.prod J) (rot j) (h₀ j))).HasEigenvalue z → ‖z‖ ≤ c := by
  intro rot h₀
  obtain ⟨_, h⟩ := isSmoothFiniteRepresentation_tprod
    (ρ.comp (MonoidHom.fst K L)) (σ.comp (MonoidHom.snd K L)) inferInstance inferInstance
    (hρ.comp _ contMDiff_fst) (hσ.comp _ contMDiff_snd)
  have hπ : IsSmoothFiniteRepresentation (I := I.prod J) inferInstance
      (compactExternalTensor ρ σ) := h
  refine ⟨hπ, ?_⟩
  intro j z hz
  cases j with
  | inl i =>
    exact hρlevel i z (hasEigenvalue_externalTensorProduct_left_rotation ρ σ hπ hρ
      (γ i) (hγ i) (hγ₀ i) hz)
  | inr j =>
    exact hσlevel j z (hasEigenvalue_externalTensorProduct_right_rotation ρ σ hπ hσ
      (η j) (hη j) (hη₀ j) hz)

end Product

/-- The separate factor rotations generate the product compact group
when the given rotations generate their respective factors.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem closure_productCompactRotations_eq_top
    {K L A B : Type*} [Group K] [Group L]
    (γ : A → ℝ → K) (η : B → ℝ → L)
    (hγ : Subgroup.closure (Set.range fun u : A × ℝ ↦ γ u.1 u.2) = ⊤)
    (hη : Subgroup.closure (Set.range fun u : B × ℝ ↦ η u.1 u.2) = ⊤) :
    let rot : A ⊕ B → ℝ → K × L :=
      Sum.elim (fun i t ↦ (γ i t, 1)) (fun j t ↦ (1, η j t))
    Subgroup.closure (Set.range fun u : (A ⊕ B) × ℝ ↦ rot u.1 u.2) = ⊤ := by
  intro rot
  let P := Subgroup.closure (Set.range fun u : (A ⊕ B) × ℝ ↦ rot u.1 u.2)
  have hK : (⊤ : Subgroup K) ≤ P.comap (MonoidHom.inl K L) := by
    rw [← hγ]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨i, t⟩, rfl⟩
    exact Subgroup.subset_closure ⟨(Sum.inl i, t), rfl⟩
  have hL : (⊤ : Subgroup L) ≤ P.comap (MonoidHom.inr K L) := by
    rw [← hη]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨j, t⟩, rfl⟩
    exact Subgroup.subset_closure ⟨(Sum.inr j, t), rfl⟩
  apply top_unique
  rintro ⟨k, l⟩ -
  have hk : (k, (1 : L)) ∈ P := hK (Subgroup.mem_top k)
  have hl : ((1 : K), l) ∈ P := hL (Subgroup.mem_top l)
  simpa only [Prod.mk_mul_mk, mul_one, one_mul] using P.mul_mem hk hl

/-- The rotations acting in the separate factors of a finite product
generate the product if the rotations in each factor generate it.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem closure_piCompactRotations_eq_top
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K J : ι → Type*} [∀ i, Group (K i)]
    (γ : ∀ i, J i → ℝ → K i)
    (hγ : ∀ i, Subgroup.closure (Set.range fun u : J i × ℝ ↦ γ i u.1 u.2) = ⊤) :
    Subgroup.closure
      (Set.range fun u : (Σ i, J i) × ℝ ↦ Pi.mulSingle u.1.1 (γ u.1.1 u.1.2 u.2)) = ⊤ := by
  let P := Subgroup.closure
    (Set.range fun u : (Σ i, J i) × ℝ ↦ Pi.mulSingle u.1.1 (γ u.1.1 u.1.2 u.2))
  have hK (i : ι) : (⊤ : Subgroup (K i)) ≤ P.comap (MonoidHom.mulSingle K i) := by
    rw [← hγ i]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨j, t⟩, rfl⟩
    exact Subgroup.subset_closure ⟨(⟨i, j⟩, t), rfl⟩
  apply top_unique
  intro x _
  rw [← Finset.noncommProd_mulSingle x]
  exact P.noncommProd_mem _ (fun i _ ↦ hK i (Subgroup.mem_top (x i)))

end Langlands.RealCoveringGroups

