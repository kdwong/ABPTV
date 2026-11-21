import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedPiProduct
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smooth compact-finite tensors on a finite product of groups -/

noncomputable section

open Representation
open scoped TensorProduct PiTensorProduct ContDiff Manifold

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

section CompactFinite

variable {ι : Type*} [Fintype ι] {G B K V : ι → Type*}
  [∀ i, Group (G i)] [∀ i, Group (B i)] [∀ i, Group (K i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (φ : ∀ i, B i →* G i) (k : ∀ i, K i →* G i) (σ : ∀ i, Representation ℂ (B i) (V i))

local notation "Q" => coind (MonoidHom.piMap φ) (externalPiTensorProduct σ)
local notation "W" i => coindV (φ i) (σ i)
local notation "ρ" i => MonoidHom.comp (coind (φ i) (σ i)) (k i)

set_option backward.isDefEq.respectTransparency false in
/-- A pure tensor of compact-finite functions is compact-finite for the
product compact action.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem coinducedPiProductIntertwiner_mem_kFiniteVectors (f : ∀ i, W i)
    (hf : ∀ i, f i ∈ kFiniteVectors (ρ i)) :
    coinducedPiProductIntertwiner φ σ (PiTensorProduct.tprod ℂ f) ∈
      kFiniteVectors ((Q).comp (MonoidHom.piMap k)) := by
  choose S hfS hS using hf
  let (i : ι) : Module.Finite ℂ (S i).toSubmodule := hS i
  let s (i : ι) : (S i).toRepresentation.IntertwiningMap (ρ i) :=
    ⟨(S i).toSubmodule.subtype, fun _ ↦ rfl⟩
  let C : Representation.IntertwiningMap (externalPiTensorProduct (fun i ↦ ρ i))
      ((Q).comp (MonoidHom.piMap k)) :=
    ⟨(coinducedPiProductIntertwiner φ σ).toLinearMap, fun u ↦
      (coinducedPiProductIntertwiner φ σ).isIntertwining' (MonoidHom.piMap k u)⟩
  let J := C.comp (externalPiTensorProductMap s)
  refine ⟨J.range, ⟨PiTensorProduct.tprod ℂ (fun i ↦ ⟨f i, hfS i⟩), ?_⟩,
    Module.Finite.range J.toLinearMap⟩
  change C (PiTensorProduct.map (fun i ↦ (S i).toSubmodule.subtype)
    (PiTensorProduct.tprod ℂ (fun i ↦ ⟨f i, hfS i⟩))) = _
  rw [PiTensorProduct.map_tprod]
  rfl

end CompactFinite

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The external tensor of the smooth compact-finite induced spaces embeds
into the smooth compact-finite induced space of the finite product, with
the tensor of the inducing coefficients realized on a normed space.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_smoothFiniteCoinduced_piProduct_intertwiner
    {ι E H W : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {E' H' G K B V : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)] [∀ i, TopologicalSpace (H' i)]
    (I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i))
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
    let Q := smoothFiniteCoinducedSubrepresentation I (MonoidHom.piMap k)
      (MonoidHom.piMap φ) τ
    let ρ := externalPiTensorProduct (fun i ↦ (P i).toRepresentation)
    ∃ T : ρ.IntertwiningMap Q.toRepresentation, Function.Injective T ∧
      ∀ (f : ∀ i, (P i).toSubmodule) (g : ∀ i, G i),
        (T (PiTensorProduct.tprod ℂ f)).val.val g =
          a (PiTensorProduct.tprod ℂ (fun i ↦ (f i).val.val (g i))) := by
  intro P Q ρ
  let D := externalPiTensorProduct σ
  let U := externalPiTensorProduct (fun i ↦ (coind (φ i) (σ i)).comp (k i))
  let L : ρ.IntertwiningMap U :=
    ⟨PiTensorProduct.map (fun i ↦ (P i).toSubmodule.subtype), fun u ↦ by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro f
      change PiTensorProduct.map (fun i ↦ (P i).toSubmodule.subtype)
          (PiTensorProduct.map (fun i ↦ (P i).toRepresentation (u i))
            (PiTensorProduct.tprod ℂ f)) =
        PiTensorProduct.map (fun i ↦ (coind (φ i) (σ i)) (k i (u i)))
          (PiTensorProduct.map (fun i ↦ (P i).toSubmodule.subtype)
            (PiTensorProduct.tprod ℂ f))
      simp only [PiTensorProduct.map_tprod]
      rfl⟩
  let C₀ : Representation.IntertwiningMap
      U
      ((coind (MonoidHom.piMap φ) D).comp (MonoidHom.piMap k)) :=
    ⟨(coinducedPiProductIntertwiner φ σ).toLinearMap, fun u ↦
      (coinducedPiProductIntertwiner φ σ).isIntertwining' (MonoidHom.piMap k u)⟩
  let A : Representation.IntertwiningMap
      ((coind (MonoidHom.piMap φ) D).comp (MonoidHom.piMap k))
      ((coind (MonoidHom.piMap φ) τ).comp (MonoidHom.piMap k)) :=
    let L := coindMap (MonoidHom.piMap φ) a.toIntertwiningMap
    ⟨L.toLinearMap, fun u ↦ L.isIntertwining' (MonoidHom.piMap k u)⟩
  let J := A.comp (C₀.comp L)
  have hJ (f : ∀ i, (P i).toSubmodule) :
      J (PiTensorProduct.tprod ℂ f) =
        A (coinducedPiProductIntertwiner φ σ
          (PiTensorProduct.tprod ℂ (fun i ↦ (f i).val))) := by
    change A (C₀ (PiTensorProduct.map (fun i ↦ (P i).toSubmodule.subtype)
      (PiTensorProduct.tprod ℂ f))) = _
    rw [PiTensorProduct.map_tprod]
    rfl
  obtain ⟨t, ht⟩ := exists_continuousPiTensorProduct_tprod a.toLinearEquiv.toLinearMap
  have hval (f : ∀ i, (P i).toSubmodule) (g : ∀ i, G i) :
      (J (PiTensorProduct.tprod ℂ f)).val g =
        a (PiTensorProduct.tprod ℂ (fun i ↦ (f i).val.val (g i))) := by
    rw [hJ]
    change a ((coinducedPiProductIntertwiner φ σ
      (PiTensorProduct.tprod ℂ (fun i ↦ (f i).val))).val g) = _
    rw [coinducedPiProductIntertwiner_tprod]
  have hpure (f : ∀ i, (P i).toSubmodule) :
      J (PiTensorProduct.tprod ℂ f) ∈ Q.toSubmodule := by
    refine ⟨?_, ?_⟩
    · have hcoords : ContMDiff I 𝓘(ℝ, ∀ i, V i) ∞ (fun g : (∀ i, G i) ↦
          fun i ↦ (f i).val.val (g i)) := contMDiff_pi_space.mpr fun i ↦
            (f i).property.1.comp (hproj i)
      have heq : (J (PiTensorProduct.tprod ℂ f)).val =
          fun g ↦ t.restrictScalars ℝ (fun i ↦ (f i).val.val (g i)) :=
        funext fun g ↦ (hval f g).trans (ht _).symm
      rw [heq]
      exact (t.restrictScalars ℝ).contDiff.contMDiff.comp hcoords
    · rw [hJ]
      exact map_mem_kFiniteVectors A
        (coinducedPiProductIntertwiner_mem_kFiniteVectors φ k σ _ (fun i ↦ (f i).property.2))
  have hQ (x : ⨂[ℂ] i, (P i).toSubmodule) : J x ∈ Q.toSubmodule := by
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c f => rw [map_smul]; exact Q.toSubmodule.smul_mem c (hpure f)
    | add u v hu hv => rw [map_add]; exact Q.toSubmodule.add_mem hu hv
  let T : ρ.IntertwiningMap Q.toRepresentation :=
    ⟨J.toLinearMap.codRestrict Q.toSubmodule hQ, fun u ↦ by
      apply LinearMap.ext
      intro x
      exact Subtype.ext (J.isIntertwining _ _ u x)⟩
  let (i : ι) : AddCommGroup (P i).toSubmodule :=
    Submodule.addCommGroup (R := ℂ) (P i).toSubmodule
  have hinjMap : Function.Injective (PiTensorProduct.map (fun i ↦ (P i).toSubmodule.subtype)) := by
    intro x y h
    apply sub_eq_zero.mp
    refine piTensor_map_eq_zero_of_evaluations (A := fun _ ↦ Unit)
      (U := fun i ↦ (P i).toSubmodule) (V := fun i ↦ coindV (φ i) (σ i))
      (fun i _ ↦ (P i).toSubmodule.subtype) ?_ (x - y) ?_
    · intro i u hu
      exact Subtype.ext (hu ())
    · intro a
      rw [map_sub, h, sub_self]
  have hinjA : Function.Injective A := by
    intro f g he
    apply Subtype.ext
    funext x
    apply a.injective
    exact congrArg (fun F : coindV (MonoidHom.piMap φ) τ ↦ F.val x) he
  have hinjJ : Function.Injective J :=
    hinjA.comp ((coinducedPiProductIntertwiner_injective φ σ).comp hinjMap)
  exact ⟨T, fun x y h ↦ hinjJ (congrArg Subtype.val h), hval⟩

end Langlands.RealCoveringGroups
