import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedProductDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TensorProductUnitarity
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.RingTheory.Flat.Basic

/-! # Smooth compact-finite tensors of equivariant functions -/

noncomputable section

open Representation
open scoped TensorProduct ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The product of two smooth compact-finite equivariant functions is
smooth and compact-finite in the product equivariant-function space.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem coinducedProductIntertwiner_mem_smoothFinite
    {E F X Y G H K L B C V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [TopologicalSpace Y]
    (I : ModelWithCorners ℝ E X) (J : ModelWithCorners ℝ F Y)
    [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup I ∞ G]
    [Group H] [TopologicalSpace H] [ChartedSpace Y H] [LieGroup J ∞ H]
    [Monoid K] [Monoid L] [Group B] [Group C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [Module.Finite ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    [Module.Finite ℂ W]
    (i : B →* G) (j : C →* H) (k : K →* G) (l : L →* H)
    (σ : Representation ℂ B V) (τ : Representation ℂ C W)
    {f : coindV i σ} {h : coindV j τ}
    (hf : f ∈ smoothFiniteCoinducedSubrepresentation I k i σ)
    (hh : h ∈ smoothFiniteCoinducedSubrepresentation J l j τ) :
    coinducedProductIntertwiner i j σ τ (f ⊗ₜ[ℂ] h) ∈
      smoothFiniteCoinducedSubrepresentation (I.prod J) (k.prodMap l) (i.prodMap j)
        (Representation.tprod (σ.comp (MonoidHom.fst B C)) (τ.comp (MonoidHom.snd B C))) := by
  refine ⟨?_, coinducedProductIntertwiner_mem_kFiniteVectors i j σ τ k l hf.2 hh.2⟩
  let T := (TensorProduct.mkL ℂ V W).bilinearRestrictScalars ℝ
  have hT : ContDiff ℝ ∞ (fun p : V × W ↦ T p.1 p.2) :=
    T.isBoundedBilinearMap.contDiff
  have hfun : (coinducedProductIntertwiner i j σ τ (f ⊗ₜ[ℂ] h)).val =
      fun p : G × H ↦ T (f.val p.1) (h.val p.2) :=
    funext (coinducedProductIntertwiner_tmul i j σ τ f h)
  rw [hfun]
  exact hT.contMDiff.comp ((hf.1.comp contMDiff_fst).prodMk_space (hh.1.comp contMDiff_snd))

set_option backward.isDefEq.respectTransparency false in
/-- The tensor product of the two smooth compact-finite spaces embeds
in the smooth compact-finite space for the product group.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_smoothFiniteCoinduced_product_intertwiner
    {E F X Y G H K L B C V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [TopologicalSpace Y]
    (I : ModelWithCorners ℝ E X) (J : ModelWithCorners ℝ F Y)
    [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup I ∞ G]
    [Group H] [TopologicalSpace H] [ChartedSpace Y H] [LieGroup J ∞ H]
    [Monoid K] [Monoid L] [Group B] [Group C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [Module.Finite ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    [Module.Finite ℂ W]
    (i : B →* G) (j : C →* H) (k : K →* G) (l : L →* H)
    (σ : Representation ℂ B V) (τ : Representation ℂ C W) :
    let P := smoothFiniteCoinducedSubrepresentation I k i σ
    let Q := smoothFiniteCoinducedSubrepresentation J l j τ
    let D := Representation.tprod (σ.comp (MonoidHom.fst B C)) (τ.comp (MonoidHom.snd B C))
    let S := smoothFiniteCoinducedSubrepresentation (I.prod J) (k.prodMap l) (i.prodMap j) D
    let ρ := Representation.tprod (P.toRepresentation.comp (MonoidHom.fst K L))
      (Q.toRepresentation.comp (MonoidHom.snd K L))
    ∃ T : ρ.IntertwiningMap S.toRepresentation, Function.Injective T ∧
      ∀ f h (x : G × H), (T (f ⊗ₜ[ℂ] h)).val.val x = f.val.val x.1 ⊗ₜ[ℂ] h.val.val x.2 := by
  intro P Q D S ρ
  let p : Representation.IntertwiningMap (P.toRepresentation.comp (MonoidHom.fst K L))
      ((coind i σ).comp (k.comp (MonoidHom.fst K L))) :=
    ⟨P.toSubmodule.subtype, fun _ ↦ rfl⟩
  let q : Representation.IntertwiningMap (Q.toRepresentation.comp (MonoidHom.snd K L))
      ((coind j τ).comp (l.comp (MonoidHom.snd K L))) :=
    ⟨Q.toSubmodule.subtype, fun _ ↦ rfl⟩
  let F : Representation.IntertwiningMap
      (Representation.tprod ((coind i σ).comp (k.comp (MonoidHom.fst K L)))
        ((coind j τ).comp (l.comp (MonoidHom.snd K L))))
      ((coind (i.prodMap j) D).comp (k.prodMap l)) :=
    ⟨(coinducedProductIntertwiner i j σ τ).toLinearMap, fun u ↦
      (coinducedProductIntertwiner i j σ τ).isIntertwining' ((k.prodMap l) u)⟩
  let e : ρ.IntertwiningMap ((coind (i.prodMap j) D).comp (k.prodMap l)) := F.comp (p.tensor q)
  have he (f : P.toSubmodule) (h : Q.toSubmodule) : e (f ⊗ₜ[ℂ] h) =
      coinducedProductIntertwiner i j σ τ (f.val ⊗ₜ[ℂ] h.val) := by
    change F (TensorProduct.map P.toSubmodule.subtype Q.toSubmodule.subtype (f ⊗ₜ[ℂ] h)) = _
    rw [TensorProduct.map_tmul]
    rfl
  have hS (u : P.toSubmodule ⊗[ℂ] Q.toSubmodule) : e u ∈ S.toSubmodule := by
    induction u using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using S.toSubmodule.zero_mem
    | add u v hu hv => simpa only [map_add] using S.toSubmodule.add_mem hu hv
    | tmul f h =>
      rw [he]
      exact coinducedProductIntertwiner_mem_smoothFinite I J i j k l σ τ f.property h.property
  let T : ρ.IntertwiningMap S.toRepresentation :=
    ⟨e.toLinearMap.codRestrict S.toSubmodule hS, fun u ↦ by
      apply LinearMap.ext
      intro v
      exact Subtype.ext (e.isIntertwining _ _ u v)⟩
  have ht (u : P.toSubmodule ⊗[ℂ] Q.toSubmodule) : (T u).val = e u := rfl
  let : Module.Free ℂ Q.toSubmodule := Module.Free.of_divisionRing ℂ Q.toSubmodule
  let : Module.Free ℂ (coindV i σ) := Module.Free.of_divisionRing ℂ (coindV i σ)
  have hi : Function.Injective e := (coinducedProductIntertwiner_injective i j σ τ).comp
    (TensorProduct.map_injective_of_flat_flat P.toSubmodule.subtype Q.toSubmodule.subtype
      Subtype.val_injective Subtype.val_injective)
  refine ⟨T, fun u v h ↦ hi ((ht u).symm.trans ((congrArg Subtype.val h).trans (ht v))), ?_⟩
  intro f h x
  rw [ht, he, coinducedProductIntertwiner_tmul]

section Differentiated

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The pointwise tensor map intertwines both the compact action and the
complexified right differentiation on the two factors.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_differentiatedCoinduced_product_intertwiner
    {E F X Y G H K L B C V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] [TopologicalSpace Y]
    (I : ModelWithCorners ℝ E X) (J : ModelWithCorners ℝ F Y)
    [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup I ∞ G]
    [Group H] [TopologicalSpace H] [ChartedSpace Y H] [LieGroup J ∞ H]
    [Monoid K] [Monoid L] [Group B] [Group C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [Module.Finite ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    [Module.Finite ℂ W]
    (i : B →* G) (j : C →* H) (k : K →* G) (l : L →* H)
    (σ : Representation ℂ B V) (τ : Representation ℂ C W) :
    let P := smoothFiniteCoinducedSubrepresentation I k i σ
    let Q := smoothFiniteCoinducedSubrepresentation J l j τ
    let D := Representation.tprod (σ.comp (MonoidHom.fst B C)) (τ.comp (MonoidHom.snd B C))
    let S := smoothFiniteCoinducedSubrepresentation (I.prod J) (k.prodMap l) (i.prodMap j) D
    let ρ := Representation.tprod (P.toRepresentation.comp (MonoidHom.fst K L))
      (Q.toRepresentation.comp (MonoidHom.snd K L))
    let d₁ := differentiatedInducedAction (I := I) k i σ
    let d₂ := differentiatedInducedAction (I := J) l j τ
    let d := differentiatedInducedAction (I := I.prod J) (k.prodMap l) (i.prodMap j) D
    let p : (ℂ ⊗[ℝ] GroupLieAlgebra (I.prod J) (G × H)) →ₗ[ℝ]
        (ℂ ⊗[ℝ] GroupLieAlgebra I G) :=
      TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (LinearMap.fst ℝ E F)
    let q : (ℂ ⊗[ℝ] GroupLieAlgebra (I.prod J) (G × H)) →ₗ[ℝ]
        (ℂ ⊗[ℝ] GroupLieAlgebra J H) :=
      TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (LinearMap.snd ℝ E F)
    ∃ T : ρ.IntertwiningMap S.toRepresentation, Function.Injective T ∧
      ∀ (Z : ℂ ⊗[ℝ] GroupLieAlgebra (I.prod J) (G × H))
        (u : P.toSubmodule ⊗[ℂ] Q.toSubmodule),
        T (tensorProductLieAction (R := ℂ) (V := P.toSubmodule) (W := Q.toSubmodule)
          d₁ d₂ (p Z, q Z) u) = d Z (T u) := by
  intro P Q D S ρ d₁ d₂ d p q
  obtain ⟨T, hT, hval⟩ := exists_smoothFiniteCoinduced_product_intertwiner I J i j k l σ τ
  refine ⟨T, hT, ?_⟩
  intro Z u
  induction Z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Prod.mk_zero_zero, LinearMap.zero_apply]
  | add Z Z' hZ hZ' =>
    rw [map_add, map_add, ← Prod.mk_add_mk, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, map_add, hZ, hZ']
  | tmul z Z =>
    induction u using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul f h =>
      apply Subtype.ext
      apply Subtype.ext
      funext x
      rw [tensorProductLieAction_tmul, map_add]
      change (T (d₁ (p (z ⊗ₜ[ℝ] Z)) f ⊗ₜ[ℂ] h)).val.val x +
        (T (f ⊗ₜ[ℂ] d₂ (q (z ⊗ₜ[ℝ] Z)) h)).val.val x = _
      rw [hval, hval]
      simp only [p, q, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.fst_apply,
        LinearMap.snd_apply]
      change ((differentiatedInducedAction (I := I) k i σ (z ⊗ₜ[ℝ] Z.1) f).val.val x.1
          ⊗ₜ[ℂ] h.val.val x.2) + (f.val.val x.1 ⊗ₜ[ℂ]
          (differentiatedInducedAction (I := J) l j τ (z ⊗ₜ[ℝ] Z.2) h).val.val x.2) =
        (differentiatedInducedAction (I := I.prod J) (k.prodMap l) (i.prodMap j) D
          (z ⊗ₜ[ℝ] Z) (T (f ⊗ₜ[ℂ] h))).val.val x
      rw [differentiatedInducedAction_tmul_apply, differentiatedInducedAction_tmul_apply,
        differentiatedInducedAction_tmul_apply, funext (hval f h),
        rightTranslationDerivative_pointwiseTensor I J f.property.1 h.property.1 Z x,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]

end Differentiated

end Langlands.RealCoveringGroups
