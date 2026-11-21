import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactSpectrum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviPiProductCompactSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalPiTensorDecomposition

/-! # Rotation spectra on finite compact Levi products -/

noncomputable section

open scoped ContDiff Manifold TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

local instance compactPiSpectrumModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance compactPiSpectrumScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A rotation supported in a single coordinate of the finite product
has only eigenvalues occurring in the chosen factor representation.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem hasEigenvalue_externalPiTensorProduct_factor_rotation
    {ι E H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {E' H' K V : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, TopologicalSpace (H' i)] (I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i))
    [∀ i, Group (K i)] [∀ i, TopologicalSpace (K i)] [∀ i, ChartedSpace (H' i) (K i)]
    [ChartedSpace H (∀ i, K i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (K i) (V i))
    (hπ : IsSmoothFiniteRepresentation (I := I) inferInstance (externalPiTensorProduct ρ))
    (i : ι) (hρ : IsSmoothFiniteRepresentation (I := I' i) inferInstance (ρ i))
    (hinc : ContMDiff (I' i) I ∞ (MonoidHom.mulSingle K i))
    (γ : ℝ → K i) (hγ : ContMDiff 𝓘(ℝ, ℝ) (I' i) ∞ γ) (h₀ : γ 0 = 1)
    {z : ℂ} :
    let rot := fun t ↦ MonoidHom.mulSingle K i (γ t)
    let hrot₀ : rot 0 = 1 := (congrArg (MonoidHom.mulSingle K i) h₀).trans (map_one _)
    (imaginaryFiniteRepresentationDifferential inferInstance (externalPiTensorProduct ρ) hπ
        (rootCompactGenerator (I := I) rot hrot₀)).HasEigenvalue z →
      (imaginaryFiniteRepresentationDifferential inferInstance (ρ i) hρ
        (rootCompactGenerator (I := I' i) γ h₀)).HasEigenvalue z := by
  intro rot hrot₀ hz
  let J := ({i}ᶜ : Set ι)
  let W := ⨂[ℂ] j : J, V j
  let B := Module.finBasis ℂ W
  let e₀ := PiTensorProduct.equivPiTensorComplSingletonTensor ℂ V i
  let e₁ := TensorProduct.equivFinsuppOfBasisLeft (N := V i) B
  let e := e₀.trans e₁
  let π := externalPiTensorProduct ρ
  let F j := (Finsupp.lapply j).comp e.toLinearMap
  have hrot : ContMDiff 𝓘(ℝ, ℝ) I ∞ rot := hinc.comp hγ
  apply hasEigenvalue_of_intertwining_coordinates _ _ e _ hz
  intro x j
  have h (t : ℝ) (y : ⨂[ℂ] k, V k) : F j (π (rot t) y) = ρ i (γ t) (F j y) := by
    induction y using PiTensorProduct.induction_on with
    | add y w hy hw => simp only [map_add, hy, hw]
    | smul_tprod c v =>
      simp only [map_smul]
      apply congrArg (c • ·)
      change e (PiTensorProduct.map (fun k ↦ ρ k (Pi.mulSingle i (γ t) k))
        (PiTensorProduct.tprod ℂ v)) j = ρ i (γ t) (e (PiTensorProduct.tprod ℂ v) j)
      have hJ : (fun k : J ↦ ρ k (Pi.mulSingle i (γ t) k) (v k)) = fun k : J ↦ v k := by
        funext k
        simp only [Pi.mulSingle_eq_of_ne k.property, map_one, Module.End.one_apply]
      simp only [e, e₀, PiTensorProduct.map_tprod, LinearEquiv.trans_apply,
        PiTensorProduct.equivPiTensorComplSingletonTensor_tprod, Pi.mulSingle_eq_same]
      change e₁ (PiTensorProduct.tprod ℂ
            (fun k : J ↦ ρ k (Pi.mulSingle i (γ t) k) (v k)) ⊗ₜ[ℂ] ρ i (γ t) (v i)) j =
        ρ i (γ t) (e₁ (PiTensorProduct.tprod ℂ (fun k : J ↦ v k) ⊗ₜ[ℂ] v i) j)
      rw [hJ]
      have he₁ (a : W) (b : V i) : e₁ (a ⊗ₜ[ℂ] b) j = B.repr a j • b :=
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply B a b j
      simp only [he₁, map_smul]
  exact imaginaryFiniteRepresentationDifferential_intertwines_of_curves
    inferInstance inferInstance π (ρ i) hπ hρ rot γ hrot hγ hrot₀ h₀ (F j) h x

end Langlands.RealCoveringGroups
