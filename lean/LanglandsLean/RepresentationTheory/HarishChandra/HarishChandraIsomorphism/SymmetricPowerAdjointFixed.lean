import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.SmoothSymmetricPower
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.ComplexifiedGroupAdjointDifferential
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteRepresentationIrreducibility

/-! # Fixed tensors of the complexified adjoint action -/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

/-!
## The orbit differential on a symmetric power

Differentiation of the diagonal action on a pure symmetric tensor
is the sum of the derivatives of its individual factors.
-/

section

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K] [T2Space K]
  [BoundarylessManifold I K] [AddCommGroup V] [Module ℂ V]


local instance symmetricDifferentialComplete : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] complexModuleReal complexModuleScalarTower
attribute [local instance] symPowerModuleReal symPowerScalarTower
set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_finiteOrbitCoordinates_exp_smul
    (hV : Module.Finite ℂ V) (r : Representation ℂ K V)
    (hr : IsSmoothFiniteRepresentation (I := I) hV r)
    (v : V) (X : GroupLieAlgebra I K) :
    let := hV
    let e := (Module.finBasis ℂ V).equivFun
    HasDerivAt (fun t : ℝ ↦ e (r (lieGroupExp (I := I) (t • X)) v))
      (e (finiteRepresentationDifferential hV r hr X v)) 0 := by
  intro hV' e
  let F := Fin (Module.finrank ℂ V) → ℂ
  let f : K → F := fun k ↦ e (r k v)
  let γ : ℝ → K := fun t ↦ lieGroupExp (I := I) (t • X)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := contMDiff_lieGroupExp_smul X
  have hγ₀ : γ 0 = 1 := by simp [γ, lieGroupExp_zero]
  have hf : ContMDiff I 𝓘(ℝ, F) ∞ f := (isSmoothFiniteRepresentation_iff_contMDiff hV r e).mp hr v
  have h := mfderiv_comp_apply_of_eq (0 : ℝ)
    (hf.mdifferentiableAt (x := (1 : K)) (by simp)) (hγ.mdifferentiableAt (by simp)) hγ₀ (1 : ℝ)
  rw [show mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = X from mfderiv_lieGroupExp_smul_zero X] at h
  have hd := (mdifferentiableAt_iff_differentiableAt.mp
    ((hf.comp hγ).mdifferentiableAt (x := 0) (by simp))).hasFDerivAt.hasDerivAt
  have he : (fderiv ℝ (f ∘ γ) 0) (1 : ℝ) = mfderiv I 𝓘(ℝ, F) f 1 X := by
    rw [← mfderiv_eq_fderiv]
    exact h
  rw [finiteRepresentationDifferential_apply, finiteOrbitDerivative_map hV r e hr]
  exact he ▸ hd

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The actual orbit differential on a symmetric power acts on one factor at a time.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem finiteRepresentationDifferential_symmetricPower
    (r : Representation ℂ K V) (hV : Module.Finite ℂ V)
    (hr : IsSmoothFiniteRepresentation (I := I) hV r)
    (n : ℕ) (R : Representation ℂ K (Sym[ℂ]^n V))
    (hR : ∀ t (x : Fin n → V), R t (SymmetricPower.tprod ℂ x) = SymmetricPower.tprod ℂ (r t ∘ x))
    (hS : Module.Finite ℂ (Sym[ℂ]^n V)) (hs : IsSmoothFiniteRepresentation (I := I) hS R)
    (X : GroupLieAlgebra I K) (x : Fin n → V) :
    finiteRepresentationDifferential hS R hs X (SymmetricPower.tprod ℂ x) =
      ∑ i : Fin n, SymmetricPower.tprod ℂ (Function.update x i
        (finiteRepresentationDifferential hV r hr X (x i))) := by
  classical
  let := hV
  let := hS
  let F := Fin (Module.finrank ℂ V) → ℂ
  let G := Fin (Module.finrank ℂ (Sym[ℂ]^n V)) → ℂ
  let b := Module.finBasis ℂ V
  let e := b.equivFun
  let es := (Module.finBasis ℂ (Sym[ℂ]^n V)).equivFun
  let m₀ : MultilinearMap ℂ (fun _ : Fin n ↦ V) G :=
    es.toLinearMap.compMultilinearMap (SymmetricPower.tprod ℂ)
  let m₁ : MultilinearMap ℂ (fun _ : Fin n ↦ F) G := m₀.compLinearMap (fun _ ↦ e.symm.toLinearMap)
  have hformula (u : Fin n → F) :
      m₁ u = ∑ a : Fin n → Fin (Module.finrank ℂ V),
        (∏ i, u i (a i)) • m₀ (b ∘ a) := by
    change m₀ (fun i ↦ e.symm (u i)) = _
    have he : (fun i ↦ e.symm (u i)) = fun i ↦ ∑ j, u i j • b j := by
      funext i
      have h := b.sum_repr (e.symm (u i))
      change (∑ j, e (e.symm (u i)) j • b j) = e.symm (u i) at h
      rw [e.apply_symm_apply] at h
      exact h.symm
    rw [he, m₀.map_sum]
    exact Finset.sum_congr rfl (fun a _ ↦ m₀.map_smul_univ _ _)
  let mC : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ F) G :=
    { toMultilinearMap := m₁
      cont := by
        change Continuous fun u : Fin n → F ↦ m₁ u
        simp_rw [hformula]
        apply continuous_finsetSum
        intro a _
        have hp : Continuous (fun u : Fin n → F ↦ ∏ i, u i (a i)) := by
          apply continuous_finsetProd
          intro i _
          exact (continuous_apply (a i)).comp (continuous_apply i)
        exact hp.smul (continuous_const : Continuous (fun _ : Fin n → F ↦ m₀ (b ∘ a))) }
  let m := mC.restrictScalars ℝ
  let γ : ℝ → K := fun t ↦ lieGroupExp (I := I) (t • X)
  let c (t : ℝ) (i : Fin n) : F := e (r (γ t) (x i))
  let dx (i : Fin n) := finiteRepresentationDifferential hV r hr X (x i)
  have hc : HasDerivAt c (fun i ↦ e (dx i)) 0 :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_finiteOrbitCoordinates_exp_smul hV r hr (x i) X
  have hc₀ : c 0 = fun i ↦ e (x i) := by
    funext i
    simp [c, γ, lieGroupExp_zero]
  have hd := (m.hasFDerivAt (c 0)).comp_hasDerivAt 0 hc
  have he : m ∘ c = fun t ↦ es (R (γ t) (SymmetricPower.tprod ℂ x)) := by
    funext t
    rw [Function.comp_apply, hR]
    change es (SymmetricPower.tprod ℂ (fun i ↦ e.symm (e (r (γ t) (x i))))) = _
    simp only [e.symm_apply_apply]
    rfl
  rw [he, hc₀, ContinuousMultilinearMap.linearDeriv_apply] at hd
  have hd' := hasDerivAt_finiteOrbitCoordinates_exp_smul hS R hs (SymmetricPower.tprod ℂ x) X
  have heq := hd'.unique hd
  apply es.injective
  rw [map_sum, heq]
  apply Finset.sum_congr rfl
  intro i _
  change es (SymmetricPower.tprod ℂ (fun j ↦ e.symm (Function.update
    (fun k ↦ e (x k)) i (e (dx i)) j))) = _
  congr 2
  funext j
  by_cases hji : j = i
  · subst j
    rw [Function.update_self, Function.update_self, e.symm_apply_apply]
  · rw [Function.update_of_ne hji, Function.update_of_ne hji, e.symm_apply_apply]

end

variable {E H G F J K B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  [TopologicalSpace J] {IK : ModelWithCorners ℝ F J} [IK.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace J K] [LieGroup IK ∞ K]
  [BoundarylessManifold IK K] [T2Space K] [ConnectedSpace K]
  [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- An infinitesimally invariant symmetric tensor is fixed by the connected Lie group.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_symmetricPower_complexifiedAdjoint_with_fixed_tensors
    (r : G →* Bˣ) (hr : ContMDiff I 𝓘(ℝ, B) ∞ r)
    (hri : Function.Injective (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, B)) r))
    (j : K →* G) (hj : ContMDiff IK I ∞ j) (n : ℕ) :
    let g := ℂ ⊗[ℝ] GroupLieAlgebra I G
    let adj := complexifiedGroupAdjoint (I := I) j
    ∃ R : Representation ℂ K (Sym[ℂ]^n g),
      (∀ k (x : Fin n → g), R k (SymmetricPower.tprod ℂ x) =
        SymmetricPower.tprod ℂ (adj k ∘ x)) ∧
      ∀ a : Sym[ℂ]^n g,
        (∀ X : g, ∃ D : Module.End ℂ (Sym[ℂ]^n g),
          (∀ x : Fin n → g, D (SymmetricPower.tprod ℂ x) =
            ∑ i, SymmetricPower.tprod ℂ (Function.update x i ⁅X, x i⁆)) ∧ D a = 0) →
        ∀ k : K, R k a = a := by
  classical
  intro g adj
  obtain ⟨hA, hα⟩ := isSmoothFiniteRepresentation_complexifiedGroupAdjoint (I := I) (IK := IK) j hj
  obtain ⟨R, hR⟩ := exists_symmetricPower_representation adj n
  obtain ⟨hS, hs⟩ := isSmoothFiniteRepresentation_symmetricPower adj n hA hα R hR
  let : Module ℝ (Sym[ℂ]^n g) := Module.restrictScalars ℝ ℂ (Sym[ℂ]^n g)
  let : IsScalarTower ℝ ℂ (Sym[ℂ]^n g) := IsScalarTower.restrictScalars ℝ ℂ (Sym[ℂ]^n g)
  refine ⟨R, hR, fun a ha ↦ fixed_of_finiteRepresentationDifferential_eq_zero hS R hs a ?_⟩
  intro X
  let Z : g := (1 : ℂ) ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IK) (J := I) j X
  obtain ⟨D, hD, hz⟩ := ha Z
  have he : finiteRepresentationDifferential hS R hs X = D := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) g)
    intro x
    rw [finiteRepresentationDifferential_symmetricPower adj hA hα n R hR hS hs, hD]
    apply Finset.sum_congr rfl
    intro i _
    have hh : finiteRepresentationDifferential hA adj hα X (x i) = ⁅Z, x i⁆ :=
      finiteRepresentationDifferential_complexifiedGroupAdjoint r hr hri j hj hA hα X (x i)
    rw [hh]
  rw [he, hz]

end Langlands.RealCoveringGroups
