import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactTypeLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorCommonEigenvector
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum

/-! # Level bounds for external tensor products -/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance productPetiteLevelReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
local instance productPetiteLevelTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

private theorem hasEigenvalue_iff_exists_eq_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : Module.End ℂ V) (z : ℂ) :
    D.HasEigenvalue z ↔ ∃ v : V, v ≠ 0 ∧ D v = z • v := by
  constructor
  · intro h
    obtain ⟨v, hv, hne⟩ := h.exists_hasEigenvector
    exact ⟨v, hne, Module.End.mem_eigenspace_iff.mp hv⟩
  · rintro ⟨v, hne, hv⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hv, hne⟩)

private theorem hasEigenvalue_tensor_id_iff
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    (D : Module.End ℂ V) (z : ℂ) :
    Module.End.HasEigenvalue (TensorProduct.map D (LinearMap.id : Module.End ℂ W)) z ↔
      D.HasEigenvalue z := by
  simp only [hasEigenvalue_iff_exists_eq_smul]
  simpa only [forall_const] using
    (exists_commonEigenvector_tensor_id_iff (V := W) (fun _ : Unit ↦ D) (fun _ ↦ z))

private theorem hasEigenvalue_id_tensor_iff
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V] [AddCommGroup W] [Module ℂ W]
    (D : Module.End ℂ W) (z : ℂ) :
    Module.End.HasEigenvalue (TensorProduct.map (LinearMap.id : Module.End ℂ V) D) z ↔
      D.HasEigenvalue z := by
  rw [← hasEigenvalue_tensor_id_iff (W := V) D z]
  simp only [hasEigenvalue_iff_exists_eq_smul]
  let e := TensorProduct.comm ℂ V W
  have h (x : V ⊗[ℂ] W) :
      TensorProduct.map D (LinearMap.id : Module.End ℂ V) (e x) =
        e (TensorProduct.map (LinearMap.id : Module.End ℂ V) D x) :=
    TensorProduct.map_comm D LinearMap.id x
  constructor
  · rintro ⟨x, hne, hx⟩
    exact ⟨e x, fun hz ↦ hne (e.injective (hz.trans e.map_zero.symm)), by rw [h, hx, map_smul]⟩
  · rintro ⟨x, hne, hx⟩
    obtain ⟨y, rfl⟩ := e.surjective x
    exact ⟨y, fun hz ↦ hne (by rw [hz, map_zero]), e.injective (by rw [← h, hx, map_smul])⟩

variable {E F H H' K L V W ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [Group L] [TopologicalSpace L] [ChartedSpace H' L]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [Nontrivial V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W] [Nontrivial W]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The compact level on the product of two root-curve families is the
level bound on each factor of the nonzero external tensor product.

Blueprint: unitary_shimura.product_compact_petite_level
-/
theorem hasRepresentationLevelAtMost_externalTensor_iff
    (ρ : Representation ℂ K V) (σ : Representation ℂ L W)
    (hρ : IsSmoothFiniteRepresentation (I := I) inferInstance ρ)
    (hσ : IsSmoothFiniteRepresentation (I := J) inferInstance σ)
    (hπ : IsSmoothFiniteRepresentation (I := I.prod J) inferInstance
      (Representation.tprod (ρ.comp (MonoidHom.fst K L)) (σ.comp (MonoidHom.snd K L))))
    (γ : ι → ℝ → K) (η : κ → ℝ → L)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (hη : ∀ j, ContMDiff 𝓘(ℝ, ℝ) J ∞ (η j))
    (hγ₀ : ∀ i, γ i 0 = 1) (hη₀ : ∀ j, η j 0 = 1) (c : ℝ) :
    let π := Representation.tprod (ρ.comp (MonoidHom.fst K L)) (σ.comp (MonoidHom.snd K L))
    let r : ι ⊕ κ → ℝ → K × L := Sum.elim (fun i t ↦ (γ i t, 1)) (fun j t ↦ (1, η j t))
    let hr₀ : ∀ i, r i 0 = 1 := by
      rintro (i | j)
      · exact Prod.ext (hγ₀ i) rfl
      · exact Prod.ext rfl (hη₀ j)
    HasRepresentationLevelAtMost inferInstance π hπ
      (fun i ↦ rootCompactGenerator (I := I.prod J) (r i) (hr₀ i)) c ↔
      HasRepresentationLevelAtMost inferInstance ρ hρ
        (fun i ↦ rootCompactGenerator (I := I) (γ i) (hγ₀ i)) c ∧
      HasRepresentationLevelAtMost inferInstance σ hσ
        (fun j ↦ rootCompactGenerator (I := J) (η j) (hη₀ j)) c := by
  intro π r hr₀
  let D i := imaginaryFiniteRepresentationDifferential inferInstance π hπ
    (rootCompactGenerator (I := I.prod J) (r i) (hr₀ i))
  let D₁ i := imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
    (rootCompactGenerator (I := I) (γ i) (hγ₀ i))
  let D₂ j := imaginaryFiniteRepresentationDifferential inferInstance σ hσ
    (rootCompactGenerator (I := J) (η j) (hη₀ j))
  have hLeft (i : ι) : D (.inl i) = TensorProduct.map (D₁ i) LinearMap.id := by
    ext v w
    let f : V →ₗ[ℂ] V ⊗[ℂ] W := (TensorProduct.mk ℂ V W).flip w
    have hs : ContMDiff 𝓘(ℝ, ℝ) (I.prod J) ∞ (r (.inl i)) :=
      (hγ i).prodMk contMDiff_const
    have h := imaginaryFiniteRepresentationDifferential_intertwines_of_curves
      inferInstance inferInstance ρ π hρ hπ (γ i) (r (.inl i)) (hγ i) hs (hγ₀ i) (hr₀ (.inl i))
      f (fun t v ↦ by
        change ρ (γ i t) v ⊗ₜ[ℂ] w =
          TensorProduct.map (ρ (γ i t)) (σ 1) (v ⊗ₜ[ℂ] w)
        simp) v
    change D (.inl i) (v ⊗ₜ[ℂ] w) = TensorProduct.map (D₁ i) LinearMap.id (v ⊗ₜ[ℂ] w)
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    exact h.symm
  have hRight (j : κ) : D (.inr j) = TensorProduct.map LinearMap.id (D₂ j) := by
    ext v w
    let f : W →ₗ[ℂ] V ⊗[ℂ] W := TensorProduct.mk ℂ V W v
    have hs : ContMDiff 𝓘(ℝ, ℝ) (I.prod J) ∞ (r (.inr j)) :=
      contMDiff_const.prodMk (hη j)
    have h := imaginaryFiniteRepresentationDifferential_intertwines_of_curves
      inferInstance inferInstance σ π hσ hπ (η j) (r (.inr j)) (hη j) hs (hη₀ j) (hr₀ (.inr j))
      f (fun t w ↦ by
        change v ⊗ₜ[ℂ] σ (η j t) w =
          TensorProduct.map (ρ 1) (σ (η j t)) (v ⊗ₜ[ℂ] w)
        simp) w
    change D (.inr j) (v ⊗ₜ[ℂ] w) = TensorProduct.map LinearMap.id (D₂ j) (v ⊗ₜ[ℂ] w)
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    exact h.symm
  have h₁ (i : ι) (z : ℂ) : (D (.inl i)).HasEigenvalue z ↔ (D₁ i).HasEigenvalue z := by
    rw [hLeft, hasEigenvalue_tensor_id_iff]
  have h₂ (j : κ) (z : ℂ) : (D (.inr j)).HasEigenvalue z ↔ (D₂ j).HasEigenvalue z := by
    rw [hRight, hasEigenvalue_id_tensor_iff]
  constructor
  · intro h
    exact ⟨⟨h.1, fun i z hz ↦ h.2 (.inl i) z ((h₁ i z).mpr hz)⟩,
      ⟨h.1, fun j z hz ↦ h.2 (.inr j) z ((h₂ j z).mpr hz)⟩⟩
  · rintro ⟨h, h'⟩
    refine ⟨h.1, fun i z hz ↦ ?_⟩
    rcases i with i | j
    · exact h.2 i z ((h₁ i z).mp hz)
    · exact h'.2 j z ((h₂ j z).mp hz)

end Langlands.RealCoveringGroups
