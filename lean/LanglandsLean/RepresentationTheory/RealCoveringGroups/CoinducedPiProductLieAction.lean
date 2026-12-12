import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedPiProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PiTensorProductJointAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedInduction
import LieGroups.HomomorphismDifferential
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.RingTheory.TensorProduct.Finite

/-! # Differentiated tensor embedding for finite products -/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

/-- For finitely many finite-dimensional normed spaces, the multilinear
tensor map followed by a linear map to a normed space is continuous.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_continuousPiTensorProduct_tprod
    {ι W : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (a : (⨂[ℂ] i, V i) →ₗ[ℂ] W) :
    ∃ T : ContinuousMultilinearMap ℂ V W,
      ∀ x, T x = a (PiTensorProduct.tprod ℂ x) := by
  classical
  let b (i : ι) := Module.finBasis ℂ (V i)
  let J := ∀ i, Fin (Module.finrank ℂ (V i))
  let t := a.compMultilinearMap (PiTensorProduct.tprod ℂ (s := V))
  let m (j : J) : ContinuousMultilinearMap ℂ V ℂ :=
    (ContinuousMultilinearMap.mkPiAlgebra ℂ ι ℂ).compContinuousLinearMap
      (fun i ↦ ((b i).coord (j i)).toContinuousLinearMap)
  let T := ∑ j : J, (m j).smulRight (t (fun i ↦ b i (j i)))
  refine ⟨T, fun x ↦ ?_⟩
  have hrepr (i : ι) : ∑ j, (b i).coord j (x i) • b i j = x i := (b i).sum_repr (x i)
  change T x = t x
  calc
    T x = ∑ j : J, (∏ i, (b i).coord (j i) (x i)) • t (fun i ↦ b i (j i)) := by
      simp only [T, sum_apply, ContinuousMultilinearMap.smulRight_apply,
        m, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiAlgebra_apply, LinearMap.coe_toContinuousLinearMap']
    _ = t (fun i ↦ ∑ j, (b i).coord j (x i) • b i j) := by
      rw [t.map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (t.map_smul_univ _ _).symm
    _ = t x := congrArg t (funext hrepr)

section Differential

variable {ι E H W : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  {E' H' G V : ι → Type*}
  [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)] [∀ i, TopologicalSpace (H' i)]
  (I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i))
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H' i) (G i)]
  [∀ i, LieGroup (I' i) ∞ (G i)] [ChartedSpace H (∀ i, G i)] [LieGroup I ∞ (∀ i, G i)]
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (t : ContinuousMultilinearMap ℝ V W)
  (hproj : ∀ i, ContMDiff I (I' i) ∞ (fun g : (∀ j, G j) ↦ g i))
  (f : ∀ i, G i → V i) (hf : ∀ i, ContMDiff (I' i) 𝓘(ℝ, V i) ∞ (f i))

include hproj hf

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
private theorem rightTranslationDerivative_multilinear
    (X : GroupLieAlgebra I (∀ j, G j)) (x : ∀ j, G j) :
    rightTranslationDerivative I X (fun y ↦ t (fun j ↦ f j (y j))) x =
      ∑ i, t (Function.update (fun j ↦ f j (x j)) i
        (rightTranslationDerivative (I' i)
          (LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i) X)
          (f i) (x i))) := by
  let R (i : ι) : G i → V i := fun y ↦ f i (x i * y)
  let F : (∀ i, G i) → (∀ i, V i) := fun y i ↦ R i (y i)
  have hR (i : ι) : ContMDiff (I' i) 𝓘(ℝ, V i) ∞ (R i) := (hf i).comp contMDiff_mul_left
  have hF : ContMDiff I 𝓘(ℝ, ∀ i, V i) ∞ F :=
    contMDiff_pi_space.mpr fun i ↦ (hR i).comp (hproj i)
  have hcoord (i : ι) :
      (mfderiv I 𝓘(ℝ, ∀ i, V i) F (1 : ∀ i, G i) X) i =
        rightTranslationDerivative (I' i)
          (LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i) X)
          (f i) (x i) := by
    let p := Pi.evalMonoidHom G i
    let e : (∀ j, V j) →L[ℝ] V i := ContinuousLinearMap.proj i
    have hl := mfderiv_comp_apply (I := I) (I' := 𝓘(ℝ, ∀ j, V j)) (I'' := 𝓘(ℝ, V i))
      (x := (1 : ∀ j, G j)) (f := F) (g := fun y ↦ e y) e.mdifferentiableAt
      (hF.mdifferentiableAt (by simp)) X
    have hr := mfderiv_comp_apply_of_eq (I := I) (I' := I' i) (I'' := 𝓘(ℝ, V i))
      (x := (1 : ∀ j, G j)) (f := fun y ↦ p y) (g := R i)
      ((hR i).mdifferentiableAt (by simp)) ((hproj i).mdifferentiableAt (by simp)) p.map_one X
    rw [e.hasFDerivAt.hasMFDerivAt.mfderiv] at hl
    exact hl.symm.trans hr
  change mfderiv I 𝓘(ℝ, W) ((t : (∀ i, V i) → W) ∘ F) (1 : ∀ i, G i) X = _
  have ht := (t.hasFDerivAt (F 1)).hasMFDerivAt
  rw [mfderiv_comp_apply (x := (1 : ∀ i, G i)) (f := F) (g := t) ht.mdifferentiableAt
    (hF.mdifferentiableAt (by simp)) X, ht.mfderiv]
  refine (t.linearDeriv_apply _ _).trans ?_
  simp only [hcoord, show F 1 = (fun i ↦ f i (x i)) from funext fun i ↦ congrArg (f i) (mul_one (x i))]

end Differential

attribute [local instance 100] LieRing.ofAssociativeRing


local instance inducedAddCommGroup
    {E H G K B V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [LieGroup I ∞ G] [Monoid K] [Monoid B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (k : K →* G) (φ : B →* G) (σ : Representation ℂ B V) :
    AddCommGroup (smoothFiniteCoinducedSubrepresentation I k φ σ).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) (M := Representation.coindV φ σ) _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The injective pointwise tensor map for the finite product intertwines both
compact translation and the complexified infinitesimal action.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_differentiatedCoinduced_piProduct_embedding
    {ι E H W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {E' H' G K B V : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, CompleteSpace (E' i)] [∀ i, FiniteDimensional ℝ (E' i)]
    [∀ i, TopologicalSpace (H' i)] (I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i))
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H' i) (G i)]
    [∀ i, LieGroup (I' i) ∞ (G i)] [ChartedSpace H (∀ i, G i)] [LieGroup I ∞ (∀ i, G i)]
    [∀ i, Group (B i)] [∀ i, Group (K i)]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, IsScalarTower ℝ ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (hproj : ∀ i, ContMDiff I (I' i) ∞ (fun g : (∀ j, G j) ↦ g i))
    (φ : ∀ i, B i →* G i) (k : ∀ i, K i →* G i) (σ : ∀ i, Representation ℂ (B i) (V i))
    (τ : Representation ℂ (∀ i, B i) W) (a : Representation.Equiv (externalPiTensorProduct σ) τ) :
    let P (i : ι) := smoothFiniteCoinducedSubrepresentation (I' i) (k i) (φ i) (σ i)
    let Q := smoothFiniteCoinducedSubrepresentation I (MonoidHom.piMap k) (MonoidHom.piMap φ) τ
    let ρ := externalPiTensorProduct (fun i ↦ (P i).toRepresentation)
    let p (i : ι) : (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ j, G j)) →ₗ[ℂ]
        (ℂ ⊗[ℝ] GroupLieAlgebra (I' i) (G i)) :=
      TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
        (LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i))
    let d (i : ι) := (differentiatedInducedAction (I := I' i) (k i) (φ i) (σ i)).toLinearMap
    let D := (differentiatedInducedAction (I := I)
      (MonoidHom.piMap k) (MonoidHom.piMap φ) τ).toLinearMap
    ∃ T : ρ.IntertwiningMap Q.toRepresentation, Function.Injective T ∧
      ∀ Z u, T (piTensorProductDifferential (fun i ↦ (d i).comp (p i)) Z u) = D Z (T u) := by
  intro P Q ρ p d D
  let j (i : ι) : (P i).toRepresentation.IntertwiningMap ((coind (φ i) (σ i)).comp (k i)) :=
    ⟨(P i).toSubmodule.subtype, fun _ ↦ rfl⟩
  let C := pointwisePiCoinducedMap φ k σ τ a
  let J := C.comp (externalPiTensorProductMap j)
  have hval (f : ∀ i, (P i).toSubmodule) (x : ∀ i, G i) :
      (J (PiTensorProduct.tprod ℂ f)).val x =
        a (PiTensorProduct.tprod ℂ (fun i ↦ (f i).val.val (x i))) := by
    change (C (PiTensorProduct.map (fun i ↦ (P i).toSubmodule.subtype)
      (PiTensorProduct.tprod ℂ f))).val x = _
    rw [PiTensorProduct.map_tprod]
    exact pointwisePiCoinducedMap_tprod φ k σ τ a (fun i ↦ (f i).val) x
  obtain ⟨t₀, ht₀⟩ := exists_continuousPiTensorProduct_tprod a.toLinearEquiv.toLinearMap
  let t := t₀.restrictScalars ℝ
  have ht (v : ∀ i, V i) : t v = a (PiTensorProduct.tprod ℂ v) := ht₀ v
  have hpure (f : ∀ i, (P i).toSubmodule) :
      J (PiTensorProduct.tprod ℂ f) ∈ Q.toSubmodule := by
    refine ⟨?_, ?_⟩
    · have hcoords : ContMDiff I 𝓘(ℝ, ∀ i, V i) ∞ (fun g : (∀ i, G i) ↦
          fun i ↦ (f i).val.val (g i)) := contMDiff_pi_space.mpr fun i ↦
            (f i).property.1.comp (hproj i)
      rw [show (J (PiTensorProduct.tprod ℂ f)).val =
          fun g ↦ t (fun i ↦ (f i).val.val (g i)) from
        funext fun g ↦ (hval f g).trans (ht _).symm]
      exact t.contDiff.contMDiff.comp hcoords
    · choose S hfS hS using fun i ↦ (f i).property.2
      let (i : ι) : Module.Finite ℂ (S i).toSubmodule := hS i
      let s (i : ι) : (S i).toRepresentation.IntertwiningMap ((coind (φ i) (σ i)).comp (k i)) :=
        ⟨(S i).toSubmodule.subtype, fun _ ↦ rfl⟩
      let A := C.comp (externalPiTensorProductMap s)
      refine ⟨A.range, ⟨PiTensorProduct.tprod ℂ (fun i ↦ ⟨(f i).val, hfS i⟩), ?_⟩,
        Module.Finite.range A.toLinearMap⟩
      change C (PiTensorProduct.map (fun i ↦ (S i).toSubmodule.subtype)
          (PiTensorProduct.tprod ℂ (fun i ↦ ⟨(f i).val, hfS i⟩))) =
        C (PiTensorProduct.map (fun i ↦ (P i).toSubmodule.subtype) (PiTensorProduct.tprod ℂ f))
      simp only [PiTensorProduct.map_tprod]
      rfl
  have hQ (x : ⨂[ℂ] i, (P i).toSubmodule) : J x ∈ Q.toSubmodule := by
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c f => rw [map_smul]; exact Q.toSubmodule.smul_mem c (hpure f)
    | add u v hu hv => rw [map_add]; exact Q.toSubmodule.add_mem hu hv
  let T : ρ.IntertwiningMap Q.toRepresentation :=
    ⟨J.toLinearMap.codRestrict Q.toSubmodule hQ, fun u ↦ by
      apply LinearMap.ext
      intro x
      exact Subtype.ext (J.isIntertwining _ _ u x)⟩
  have hinj : Function.Injective J := by
    intro u v huv
    apply sub_eq_zero.mp
    let ev (i : ι) (x : G i) : (P i).toSubmodule →ₗ[ℂ] V i :=
      (LinearMap.proj x).comp ((coindV (φ i) (σ i)).subtype.comp (P i).toSubmodule.subtype)
    refine piTensor_map_eq_zero_of_evaluations ev
      (fun i w hw ↦ Subtype.ext (Subtype.ext (funext hw))) (u - v) ?_
    intro x
    let E : coindV (MonoidHom.piMap φ) τ →ₗ[ℂ] W :=
      (LinearMap.proj x).comp (coindV (MonoidHom.piMap φ) τ).subtype
    have he : a.toLinearEquiv.toLinearMap.comp (PiTensorProduct.map (fun i ↦ ev i (x i))) =
        E.comp J.toLinearMap := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro f
      rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
        LinearMap.comp_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod]
      exact (hval f x).symm
    apply a.injective
    change (a.toLinearEquiv.toLinearMap.comp (PiTensorProduct.map (fun i ↦ ev i (x i)))) (u - v) = a 0
    rw [he, LinearMap.comp_apply, map_sub, show J.toLinearMap u = J.toLinearMap v from huv,
      sub_self, map_zero, map_zero]
  refine ⟨T, fun u v h ↦ hinj (congrArg Subtype.val h), ?_⟩
  let S := piTensorProductDifferential (fun i ↦ (d i).comp (p i))
  change ∀ Z u, T (S Z u) = D Z (T u)
  intro Z
  induction Z using TensorProduct.induction_on with
  | zero =>
    intro u
    simp only [map_zero, LinearMap.zero_apply]
  | add Z Z' hZ hZ' =>
    intro u
    simp only [map_add, LinearMap.add_apply, hZ, hZ']
  | tmul z X =>
    let Z := z ⊗ₜ[ℝ] X
    have hLinear : T.toLinearMap.comp (S Z) = (D Z).comp T.toLinearMap := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro f
      change T (S Z (PiTensorProduct.tprod ℂ f)) = D Z (T (PiTensorProduct.tprod ℂ f))
      apply Subtype.ext
      apply Subtype.ext
      funext x
      let ev : Q.toSubmodule →ₗ[ℂ] W := ⟨⟨fun g ↦ g.val.val x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      let A (i : ι) := LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i) X
      let v (j : ι) := (f j).val.val (x j)
      let w (i : ι) := rightTranslationDerivative (I' i) (A i) (f i).val.val (x i)
      have hpi (i : ι) : p i Z = z ⊗ₜ[ℝ] A i :=
        TensorProduct.AlgebraTensorModule.map_tmul _ _ _ _
      have hdi (i : ι) : ((d i (p i Z) (f i)).val.val) (x i) = z • w i := by
        rw [hpi]
        exact differentiatedInducedAction_tmul_apply (I := I' i) (k i) (φ i) (σ i)
          z (A i) (f i) (x i)
      have hv (i : ι) :
          (fun j ↦ (Function.update f i (d i (p i Z) (f i)) j).val.val (x j)) =
            Function.update v i (z • w i) := by
        funext j
        exact (Function.apply_update (fun j (g : (P j).toSubmodule) ↦ g.val.val (x j))
          f i (d i (p i Z) (f i)) j).trans
          (congrArg (fun b ↦ Function.update v i b j) (hdi i))
      have heval : (T (PiTensorProduct.tprod ℂ f)).val.val =
          fun y ↦ a (PiTensorProduct.tprod ℂ (fun i ↦ (f i).val.val (y i))) :=
        funext (hval f)
      change ev (T (S Z (PiTensorProduct.tprod ℂ f))) = _
      simp only [S, piTensorProductDifferential_tprod, LinearMap.comp_apply, map_sum]
      calc
        _ = ∑ i, a (PiTensorProduct.tprod ℂ (Function.update v i (z • w i))) := by
          apply Finset.sum_congr rfl
          intro i _
          exact (hval _ x).trans
            (congrArg (fun y ↦ a (PiTensorProduct.tprod ℂ y)) (hv i))
        _ = z • ∑ i, a (PiTensorProduct.tprod ℂ (Function.update v i (w i))) := by
          simp only [(PiTensorProduct.tprod ℂ).map_update_smul, map_smul, Finset.smul_sum]
        _ = _ := by
          change _ = (D (z ⊗ₜ[ℝ] X) (T (PiTensorProduct.tprod ℂ f))).val.val x
          rw [show (D (z ⊗ₜ[ℝ] X) (T (PiTensorProduct.tprod ℂ f))).val.val x =
            z • rightTranslationDerivative I X (T (PiTensorProduct.tprod ℂ f)).val.val x from
              differentiatedInducedAction_tmul_apply (I := I) (MonoidHom.piMap k)
                (MonoidHom.piMap φ) τ z X (T (PiTensorProduct.tprod ℂ f)) x, heval]
          have heval' : (fun y : (∀ i, G i) ↦
              a (PiTensorProduct.tprod ℂ (fun i ↦ (f i).val.val (y i)))) =
                fun y ↦ t (fun i ↦ (f i).val.val (y i)) :=
            funext fun _ ↦ (ht _).symm
          rw [heval', rightTranslationDerivative_multilinear I I' t hproj
            (fun i ↦ (f i).val.val) (fun i ↦ (f i).property.1) X x]
          simp only [ht, v, w, A]
    exact fun u ↦ DFunLike.congr_fun hLinear u

end Langlands.RealCoveringGroups
