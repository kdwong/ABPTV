import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedProductSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TensorProductDistinguishedSubquotient
import LieGroups.LieHomomorphismGraph
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # Distinguished constituents in coinduction on a product -/

noncomputable section

open scoped TensorProduct ContDiff Manifold LieGroup

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

section Product

variable {E F X Y G H K L B C V W U Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [TopologicalSpace Y]
  (I : ModelWithCorners ℝ E X) (J : ModelWithCorners ℝ F Y)
  [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup I ∞ G]
  [Group H] [TopologicalSpace H] [ChartedSpace Y H] [LieGroup J ∞ H]
  [Group K] [Group L] [Group B] [Group C]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [Module.Finite ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
  [Module.Finite ℂ W]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

local notation:70 ρ " ⊠ " π => Representation.tprod
  (MonoidHom.comp ρ (MonoidHom.fst K L)) (MonoidHom.comp π (MonoidHom.snd K L))

private def productComplexLieHom :
    (ℂ ⊗[ℝ] GroupLieAlgebra (I.prod J) (G × H)) →ₗ⁅ℂ⁆
      (ℂ ⊗[ℝ] GroupLieAlgebra I G) × (ℂ ⊗[ℝ] GroupLieAlgebra J H) :=
  (complexificationLieHom (LieGroups.productSourceLieHom (I := I) (J := J))).prod
    (complexificationLieHom (LieGroups.productTargetLieHom (I := I) (J := J)))

private theorem productComplexLieHom_tmul (z : ℂ)
    (x : GroupLieAlgebra (I.prod J) (G × H)) :
    productComplexLieHom I J (z ⊗ₜ[ℝ] x) = (z ⊗ₜ[ℝ] x.1, z ⊗ₜ[ℝ] x.2) := by
  simp only [productComplexLieHom, LieHom.prod_apply]
  change (_, _) = (_, _)
  congr 1
  · change (LieGroups.productSourceLieHom (I := I) (J := J)).toLinearMap.baseChange ℂ
      (z ⊗ₜ[ℝ] x) = _
    rw [LinearMap.baseChange_tmul]
    exact congrArg (fun u : E ↦ z ⊗ₜ[ℝ] u)
      (LieGroups.productSourceLieHom_apply (I := I) (J := J) x)
  · change (LieGroups.productTargetLieHom (I := I) (J := J)).toLinearMap.baseChange ℂ
      (z ⊗ₜ[ℝ] x) = _
    rw [LinearMap.baseChange_tmul]
    exact congrArg (fun u : F ↦ z ⊗ₜ[ℝ] u)
      (LieGroups.productTargetLieHom_apply (I := I) (J := J) x)

private theorem productComplexLieHom_surjective :
    Function.Surjective (productComplexLieHom (G := G) (H := H) I J) := by
  have he : ⇑(productComplexLieHom (G := G) (H := H) I J) =
      ⇑(TensorProduct.prodRight ℝ ℂ ℂ E F) := by
    funext x
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul z x => exact productComplexLieHom_tmul I J z x
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans
        (map_add (TensorProduct.prodRight ℝ ℂ ℂ E F) x y).symm)
  rw [he]
  exact (TensorProduct.prodRight ℝ ℂ ℂ E F).surjective

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The external tensor product of the two distinguished constituents occurs
in the smooth compact-finite coinduced module on the product, with its actual
differentiated right translation and the product compact type.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem isSimpleJointTypeSubquotient_coinducedProduct
    (i : B →* G) (j : C →* H) (k : K →* G) (l : L →* H)
    (σ : Representation ℂ B V) (τ : Representation ℂ C W)
    {A₁ A₂ Q₁ Q₂ : Type*} [AddCommGroup A₁] [Module ℂ A₁]
    [AddCommGroup A₂] [Module ℂ A₂] [AddCommGroup Q₁] [Module ℂ Q₁]
    [AddCommGroup Q₂] [Module ℂ Q₂]
    (η₁ : Representation ℂ K A₁) (η₂ : Representation ℂ L A₂)
    (ρ₁ : Representation ℂ K Q₁) (ρ₂ : Representation ℂ L Q₂)
    (b₁ : (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₗ⁅ℂ⁆ Module.End ℂ A₁)
    (b₂ : (ℂ ⊗[ℝ] GroupLieAlgebra J H) →ₗ⁅ℂ⁆ Module.End ℂ A₂)
    (a₁ : (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₗ⁅ℂ⁆ Module.End ℂ Q₁)
    (a₂ : (ℂ ⊗[ℝ] GroupLieAlgebra J H) →ₗ⁅ℂ⁆ Module.End ℂ Q₂)
    [IsSimpleModule (jointActionAlgebra ρ₁ a₁) Q₁]
    [IsSimpleModule (jointActionAlgebra ρ₂ a₂) Q₂]
    (μ : Representation ℂ K U) (χ : Representation ℂ L Z)
    (f₁ : μ.IntertwiningMap ρ₁) (f₂ : χ.IntertwiningMap ρ₂)
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hmult₁ : Module.finrank ℂ (μ.IntertwiningMap ρ₁) = 1) :
    let P := smoothFiniteCoinducedSubrepresentation I k i σ
    let Q := smoothFiniteCoinducedSubrepresentation J l j τ
    let D := Representation.tprod (σ.comp (MonoidHom.fst B C)) (τ.comp (MonoidHom.snd B C))
    let S := smoothFiniteCoinducedSubrepresentation (I.prod J) (k.prodMap l) (i.prodMap j) D
    let d₁ := differentiatedInducedAction (I := I) k i σ
    let d₂ := differentiatedInducedAction (I := J) l j τ
    let d := differentiatedInducedAction (I := I.prod J) (k.prodMap l) (i.prodMap j) D
    ∀ (j₁ : η₁.IntertwiningMap P.toRepresentation)
      (j₂ : η₂.IntertwiningMap Q.toRepresentation)
      (q₁ : η₁.IntertwiningMap ρ₁) (q₂ : η₂.IntertwiningMap ρ₂),
      Function.Injective j₁ → Function.Injective j₂ →
      Function.Surjective q₁ → Function.Surjective q₂ →
      (∀ X v, j₁ (b₁ X v) = d₁ X (j₁ v)) →
      (∀ X v, j₂ (b₂ X v) = d₂ X (j₂ v)) →
      (∀ X v, q₁ (b₁ X v) = a₁ X (q₁ v)) →
      (∀ X v, q₂ (b₂ X v) = a₂ X (q₂ v)) →
      IsSimpleJointTypeSubquotient (E := S.toSubmodule) (F := Q₁ ⊗[ℂ] Q₂)
        (J := U ⊗[ℂ] Z) S.toRepresentation d (μ ⊠ χ) (ρ₁ ⊠ ρ₂)
        ((tensorProductLieAction a₁ a₂).comp (productComplexLieHom I J)) := by
  intro P Q D S d₁ d₂ d j₁ j₂ q₁ q₂ hj₁ hj₂ hq₁ hq₂ hj₁L hj₂L hq₁L hq₂L
  obtain ⟨T, hT, hTL⟩ := exists_differentiatedCoinduced_product_intertwiner I J i j k l σ τ
  let p : (ℂ ⊗[ℝ] GroupLieAlgebra (I.prod J) (G × H)) →ₗ[ℝ]
      (ℂ ⊗[ℝ] GroupLieAlgebra I G) :=
    TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (LinearMap.fst ℝ E F)
  let q : (ℂ ⊗[ℝ] GroupLieAlgebra (I.prod J) (G × H)) →ₗ[ℝ]
      (ℂ ⊗[ℝ] GroupLieAlgebra J H) :=
    TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (LinearMap.snd ℝ E F)
  have hproj (x : ℂ ⊗[ℝ] GroupLieAlgebra (I.prod J) (G × H)) :
      productComplexLieHom I J x = (p x, q x) := by
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (Prod.ext (map_zero _).symm (map_zero _).symm)
    | tmul z x => rw [productComplexLieHom_tmul]; rfl
    | add x y hx hy => simp only [map_add, ← Prod.mk_add_mk, hx, hy]
  have hLie (x : ℂ ⊗[ℝ] GroupLieAlgebra (I.prod J) (G × H))
      (v : P.toSubmodule ⊗[ℂ] Q.toSubmodule) :
      T (tensorProductLieAction (R := ℂ) (V := P.toSubmodule) (W := Q.toSubmodule)
        d₁ d₂ (productComplexLieHom I J x) v) = d x (T v) := by
    rw [hproj]
    exact hTL x v
  with_reducible
    exact exists_jointAction_simpleSubquotient_of_externalTensorProduct_embedding
      (V := P.toSubmodule) (W := Q.toSubmodule) (E := S.toSubmodule)
      (A := ℂ ⊗[ℝ] GroupLieAlgebra (I.prod J) (G × H))
      P.toRepresentation Q.toRepresentation η₁ η₂ ρ₁ ρ₂ d₁ d₂ b₁ b₂ a₁ a₂
      j₁ j₂ hj₁ hj₂ q₁ q₂ hq₁ hq₂ hj₁L hj₂L hq₁L hq₂L μ χ f₁ f₂ hf₁ hf₂ hmult₁
      (productComplexLieHom I J) (productComplexLieHom_surjective I J)
      S.toRepresentation d T hT hLie

end Product

end Langlands.RealCoveringGroups
