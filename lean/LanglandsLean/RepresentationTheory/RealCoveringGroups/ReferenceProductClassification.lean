import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimplePetiteReference
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReferenceProductRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductSphericalPetiteClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductCartanTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductRootHomomorphisms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanPullback

/-! # The spherical classification for a product of reference groups -/

noncomputable section

open LieAlgebra LieModule LieGroups RootPairing
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance referenceProductFiniteModel
    {E X G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    {I : ModelWithCorners ℝ E X} [Group G] [TopologicalSpace G] [ChartedSpace X G]
    [FiniteDimensional ℝ E] : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

private theorem homLieDifferential_mulAut_apply
    {E X G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {I : ModelWithCorners ℝ E X} [Group G] [TopologicalSpace G] [ChartedSpace X G]
    [LieGroup I ∞ G] (θ : MulAut G) (hs : ContMDiff I I ∞ θ)
    (hi : ContMDiff I I ∞ θ.symm) (v : GroupLieAlgebra I G) :
    homLieDifferential (I := I) (J := I) θ.toMonoidHom v = mulAutDifferential θ hs hi v :=
  rfl

set_option quotPrecheck false in
local notation "N[" A "," K "]" => (K ⊓ Subgroup.normalizer (A : Set _) : Subgroup _)
set_option quotPrecheck false in
local notation "W[" A "," K "]" => ↥(N[A, K]) ⧸ (A).subgroupOf (N[A, K])
local notation "𝔰" => SpecialLinear.sl (Fin 2) ℝ

section Classification

variable {E F U V G H R X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [Group H] [TopologicalSpace H] [T2Space H] [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H]
  [Fintype R] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup Y] [Module ℝ Y]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "Iₖ" => 𝓘(ℝ, U)
local notation "Jₖ" => 𝓘(ℝ, V)
local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔥" => GroupLieAlgebra J H
local notation "𝔭" => GroupLieAlgebra (ModelWithCorners.prod I J) (G × H)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- The binary spherical classification retains the actual normalized
product rotation and its quarter turn at each product root.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_referenceProduct_sphericalPetite_with_quarter_turns
    [IsKilling ℝ 𝔤] [IsKilling ℝ 𝔥]
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (b : LieSubalgebra ℝ 𝔥) [b.IsCartanSubalgebra] [IsTriangularizable ℝ b 𝔥]
    [IsEmpty (IsKilling.rootSystem a).EmbeddedG2]
    [IsEmpty (IsKilling.rootSystem b).EmbeddedG2]
    (θ : MulAut G) (ϑ : MulAut H)
    (hs : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm)
    (ht : ContMDiff J J ∞ ϑ) (hj : ContMDiff J J ∞ ϑ.symm)
    (A : Subgroup G) (B : Subgroup H) :
    let K := cartanFixedSubgroup θ
    let L := cartanFixedSubgroup ϑ
    let Aₚ := A.prod B
    let Kₚ := K.prod L
    let P₁ := IsKilling.rootSystem a
    let P₂ := IsKilling.rootSystem b
    let p₁ := productSourceLieHom («I» := I) («J» := J)
    let p₂ := productTargetLieHom («I» := I) («J» := J)
    ∀ [ChartedSpace U K] [LieGroup Iₖ ∞ K] [CompactSpace K] [Finite ↥(A ⊓ K)]
      [ChartedSpace V L] [LieGroup Jₖ ∞ L] [CompactSpace L] [Finite ↥(B ⊓ L)]
      [ChartedSpace (ModelProd U V) Kₚ] [LieGroup ((Iₖ).prod Jₖ) ∞ Kₚ] [CompactSpace Kₚ],
      ContMDiff Iₖ I ∞ K.subtype → ContMDiff Jₖ J ∞ L.subtype →
      ContMDiff ((Iₖ).prod Jₖ) ((Iₖ).prod Jₖ) ∞ (K.prodEquiv L) →
      ContMDiff ((Iₖ).prod Jₖ) ((Iₖ).prod Jₖ) ∞ (K.prodEquiv L).symm →
      HasSphericalPetiteClassificationForNormalizedRoots («I» := I) («J» := Iₖ) a A K θ hs hi →
      HasSphericalPetiteClassificationForNormalizedRoots («I» := J) («J» := Jₖ) b B L ϑ ht hj →
      ∀ (P : RootPairing R ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
        (e : a.root ⊕ b.root ≃ R)
        (d : X ≃ₗ[ℝ] Module.Dual ℝ a × Module.Dual ℝ b) (c : Y ≃ₗ[ℝ] a × b),
        (∀ i, d (P.root (e (.inl i))) = (P₁.root i, 0)) →
        (∀ j, d (P.root (e (.inr j))) = (0, P₂.root j)) →
        (∀ i, c (P.coroot (e (.inl i))) = (P₁.coroot i, 0)) →
        (∀ j, c (P.coroot (e (.inr j))) = (0, P₂.coroot j)) →
        (∀ x y, P.toLinearMap x y =
          P₁.toLinearMap (d x).1 (c y).1 + P₂.toLinearMap (d x).2 (c y).2) →
        ∀ (φ : R → 𝔰 →ₗ⁅ℝ⁆ 𝔭),
          (∀ i, IsNormalizedRootHom (IC := Iₖ) a K.subtype θ hs hi i (p₁.comp (φ (e (.inl i))))) →
          (∀ j, IsNormalizedRootHom (IC := Jₖ) b L.subtype ϑ ht hj j (p₂.comp (φ (e (.inr j))))) →
          (∀ i, p₂.comp (φ (e (.inl i))) = 0) → (∀ j, p₁.comp (φ (e (.inr j))) = 0) →
          ∀ (γ : R → ℝ → Kₚ)
            (hγ : ∀ k, IsNormalizedRootRotation (IG := (I).prod J) (IK := (Iₖ).prod Jₖ)
              Kₚ.subtype (φ k) (γ k)),
            ∃ (w : W[Aₚ, Kₚ] ≃* P.weylGroup) (v : R → N[Aₚ, Kₚ]),
              (∀ k, (v k).val = (γ k (Real.pi / 2)).val) ∧
              (∀ k, w (QuotientGroup.mk (v k)) = weylGroup.ofIdx P k) ∧
              ∀ q : P.Base, SphericalPetiteClassification («I» := (Iₖ).prod Jₖ) P q Aₚ Kₚ
                (fun k ↦ rootCompactGenerator («I» := (Iₖ).prod Jₖ) (γ k) (hγ k).2.1) w := by
  classical
  intro K L Aₚ Kₚ P₁ P₂ p₁ p₂ _ _ _ _ _ _ _ _ _ _ _ hK hL he hei hA hB P _ _ _
    e d c hr₁ hr₂ hc₁ hc₂ hp φ hn₁ hn₂ hz₂ hz₁ γ hγ
  let k := K.prodEquiv L
  let γ₁ (i : a.root) (t : ℝ) := (k (γ (e (.inl i)) t)).1
  let γ₂ (j : b.root) (t : ℝ) := (k (γ (e (.inr j)) t)).2
  have hγ₁ (i : a.root) :=
    (normalizedRootRotation_prod_projections K L hK hL he _ _ (hγ (e (.inl i)))).1
  have hγ₂ (j : b.root) :=
    (normalizedRootRotation_prod_projections K L hK hL he _ _ (hγ (e (.inr j)))).2.1
  obtain ⟨b₁, w₁, v₁, hv₁, hw₁, hclass₁⟩ := hA _ hn₁ γ₁ hγ₁
  obtain ⟨b₂, w₂, v₂, hv₂, hw₂, hclass₂⟩ := hB _ hn₂ γ₂ hγ₂
  obtain ⟨w, v, hv, hw, hclass⟩ := exists_sphericalPetiteClassification_prod_of_root_decomposition
    («I» := Iₖ) («J» := Jₖ) (IP := (Iₖ).prod Jₖ) (U := X) (V := Y)
    A K B L P P₁ b₁ P₂ b₂ he hei γ₁ γ₂ (fun i ↦ (hγ₁ i).1) (fun j ↦ (hγ₂ j).1)
    (fun i ↦ (hγ₁ i).2.1) (fun j ↦ (hγ₂ j).2.1) w₁ w₂ hclass₁ hclass₂ v₁ v₂ hv₁ hv₂ hw₁ hw₂
    e d c hr₁ hr₂ hc₁ hc₂ hp
  let r₀ : a.root ⊕ b.root → ℝ → K × L :=
    Sum.elim (fun i t ↦ (γ₁ i t, 1)) (fun j t ↦ (1, γ₂ j t))
  let r : a.root ⊕ b.root → ℝ → Kₚ := fun i t ↦ k.symm (r₀ i t)
  have hcurve : ∀ i, r i = γ (e i) := by
    rintro (i | j)
    · funext t
      apply k.injective
      have hz : normalizedRootGenerator (p₂.comp (φ (e (.inl i)))) = 0 := by
        rw [hz₂ i]
        rfl
      have h := (normalizedRootRotation_prod_projections K L hK hL he _ _
        (hγ (e (.inl i)))).2.2.2 hz t
      change k (k.symm (γ₁ i t, 1)) = k (γ (e (.inl i)) t)
      rw [k.apply_symm_apply]
      exact Prod.ext rfl h.symm
    · funext t
      apply k.injective
      have hz : normalizedRootGenerator (p₁.comp (φ (e (.inr j)))) = 0 := by
        rw [hz₁ j]
        rfl
      have h := (normalizedRootRotation_prod_projections K L hK hL he _ _
        (hγ (e (.inr j)))).2.2.1 hz t
      change k (k.symm (1, γ₂ j t)) = k (γ (e (.inr j)) t)
      rw [k.apply_symm_apply]
      exact Prod.ext h.symm rfl
  have hcurve' (i : R) : r (e.symm i) = γ i :=
    (hcurve (e.symm i)).trans (congrArg γ (e.apply_symm_apply i))
  refine ⟨w, v, fun i ↦ (hv i).trans
    (congrArg (fun x : Kₚ ↦ x.val) (congrFun (hcurve' i) (Real.pi / 2))), hw, ?_⟩
  intro q
  have hgen : (fun i ↦ rootCompactGenerator («I» := (Iₖ).prod Jₖ) (r (e.symm i))
      (show r (e.symm i) 0 = 1 from (congrFun (hcurve' i) 0).trans (hγ i).2.1)) =
      (fun i ↦ rootCompactGenerator («I» := (Iₖ).prod Jₖ) (γ i) (hγ i).2.1) := by
    funext i
    simp only [rootCompactGenerator_eq_mfderiv, hcurve' i]
  have hc : SphericalPetiteClassification («I» := (Iₖ).prod Jₖ) P q Aₚ Kₚ
      (fun i ↦ rootCompactGenerator («I» := (Iₖ).prod Jₖ) (r (e.symm i))
        ((congrFun (hcurve' i) 0).trans (hγ i).2.1)) w := hclass q
  exact hgen ▸ hc

end Classification

section Product

variable {E F U V G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [Group H] [TopologicalSpace H] [T2Space H] [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "Iₖ" => 𝓘(ℝ, U)
local notation "Jₖ" => 𝓘(ℝ, V)
local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔥" => GroupLieAlgebra J H
local notation "𝔭" => GroupLieAlgebra (ModelWithCorners.prod I J) (G × H)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- The spherical classification of the two factors implies the spherical
classification for the actual Cartan and each prescribed family on the product.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem hasSphericalPetiteClassificationForNormalizedRoots_prod
    [IsKilling ℝ 𝔤] [IsKilling ℝ 𝔥]
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (b : LieSubalgebra ℝ 𝔥) [b.IsCartanSubalgebra] [IsTriangularizable ℝ b 𝔥]
    [IsEmpty (IsKilling.rootSystem a).EmbeddedG2] [IsEmpty (IsKilling.rootSystem b).EmbeddedG2]
    (ha : ∀ X Y : a, ⁅(X : 𝔤), (Y : 𝔤)⁆ = 0) (hb : ∀ X Y : b, ⁅(X : 𝔥), (Y : 𝔥)⁆ = 0)
    (θ : MulAut G) (ϑ : MulAut H)
    (hs : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm)
    (ht : ContMDiff J J ∞ ϑ) (hj : ContMDiff J J ∞ ϑ.symm)
    (A K : Subgroup G) (B L : Subgroup H)
    (hfixedK : cartanFixedSubgroup θ = K) (hfixedL : cartanFixedSubgroup ϑ = L) :
    let S := a.comap (LieHom.fst ℝ 𝔤 𝔥) ⊓ b.comap (LieHom.snd ℝ 𝔤 𝔥)
    let f : 𝔭 ≃ₗ⁅ℝ⁆ (𝔤 × 𝔥) := groupLieAlgebraProdEquiv
    let C := S.comap f.toLieHom
    let : S.IsCartanSubalgebra := (isCartanSubalgebra_and_isTriangularizable_prod a b ha hb).1
    let : IsTriangularizable ℝ S (𝔤 × 𝔥) :=
      (isCartanSubalgebra_and_isTriangularizable_prod a b ha hb).2.1
    let : IsKilling ℝ (𝔤 × 𝔥) := isKilling_prod
    let : IsKilling ℝ 𝔭 := f.symm.isKilling
    let : C.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv f S
    let : IsTriangularizable ℝ C 𝔭 := isTriangularizable_comap_lieEquiv f S
    let τ := θ.prodCongr ϑ
    let hτ : ContMDiff ((I).prod J) ((I).prod J) ∞ τ :=
      (hs.comp contMDiff_fst).prodMk (ht.comp contMDiff_snd)
    let hτi : ContMDiff ((I).prod J) ((I).prod J) ∞ τ.symm :=
      (hi.comp contMDiff_fst).prodMk (hj.comp contMDiff_snd)
    ∀ [ChartedSpace U K] [LieGroup Iₖ ∞ K] [CompactSpace K] [Finite ↥(A ⊓ K)]
      [ChartedSpace V L] [LieGroup Jₖ ∞ L] [CompactSpace L] [Finite ↥(B ⊓ L)]
      [ChartedSpace (ModelProd U V) ↥(K.prod L)] [LieGroup ((Iₖ).prod Jₖ) ∞ ↥(K.prod L)]
      [CompactSpace ↥(K.prod L)],
      ContMDiff Iₖ I ∞ K.subtype → ContMDiff Jₖ J ∞ L.subtype →
      ContMDiff ((Iₖ).prod Jₖ) ((Iₖ).prod Jₖ) ∞ (K.prodEquiv L) →
      ContMDiff ((Iₖ).prod Jₖ) ((Iₖ).prod Jₖ) ∞ (K.prodEquiv L).symm →
      HasSphericalPetiteClassificationForNormalizedRoots («J» := Iₖ) a A K θ hs hi →
      HasSphericalPetiteClassificationForNormalizedRoots («J» := Jₖ) b B L ϑ ht hj →
      HasSphericalPetiteClassificationForNormalizedRoots («J» := (Iₖ).prod Jₖ) C
        (A.prod B) (K.prod L) τ hτ hτi := by
  classical
  subst K
  subst L
  intro S f C _ _ _ _ _ _ τ hτ hτi _ _ _ _ _ _ _ _ _ _ _ hK hL he hei hA hB
  let K := cartanFixedSubgroup θ
  let L := cartanFixedSubgroup ϑ
  let P := IsKilling.rootSystem C
  have hmap : S.map f.symm.toLieHom = C := by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      change f (f.symm Y) ∈ S
      rwa [f.apply_symm_apply]
    · intro hX
      exact ⟨f X, hX, f.symm_apply_apply X⟩
  let g := f.symm.ofSubalgebras S C hmap
  obtain ⟨e, d, c, hr₁, hr₂, hc₁, hc₂, hp, he₁, he₂⟩ :=
    exists_productCartan_root_corootEquivalences_of_lieEquiv a b C f.symm hmap
  intro φ hφ γ hγ
  let F (k : C.root) := f.toLieHom.comp (φ k)
  let θ₀ := mulAutDifferential θ hs hi
  let ϑ₀ := mulAutDifferential ϑ ht hj
  have hF (k : C.root) : F k ≠ 0 := by
    intro h
    apply (hφ k).2.1
    apply LieHom.ext
    intro X
    apply f.injective
    exact (DFunLike.congr_fun h X).trans f.map_zero.symm
  have hH (k : C.root) : F k sl2H ∈ S := (hφ k).2.2.1
  have hE (k : C.root) : F k sl2E ∈ weightSpace (𝔤 × 𝔥) (fun Y : S ↦ k.1 (g Y)) := by
    apply (mem_weightSpace _ _).mpr
    intro Y
    have h := (mem_weightSpace _ _).mp (hφ k).2.2.2.1 (g Y)
    change ⁅f.symm (Y : 𝔤 × 𝔥), φ k sl2E⁆ = k.1 (g Y) • φ k sl2E at h
    calc
      _ = ⁅f (f.symm (Y : 𝔤 × 𝔥)), f (φ k sl2E)⁆ :=
        congrArg (fun Z : 𝔤 × 𝔥 ↦ ⁅Z, f (φ k sl2E)⁆)
          (f.apply_symm_apply (Y : 𝔤 × 𝔥)).symm
      _ = f ⁅f.symm (Y : 𝔤 × 𝔥), φ k sl2E⁆ :=
        (f.map_lie (f.symm (Y : 𝔤 × 𝔥)) (φ k sl2E)).symm
      _ = f (k.1 (g Y) • φ k sl2E) := congrArg f h
      _ = _ := map_smul f (k.1 (g Y)) (φ k sl2E)
  have hθ (k : C.root) (X : 𝔰) : F k (sl2NegativeTranspose X) =
      (θ₀ (F k X).1, ϑ₀ (F k X).2) := by
    change f (φ k (sl2NegativeTranspose X)) = (θ₀ (f (φ k X)).1, ϑ₀ (f (φ k X)).2)
    rw [(hφ k).2.2.2.2.2 X]
    rw [show f (φ k X) = ((φ k X).1, (φ k X).2) from groupLieAlgebraProdEquiv_apply (φ k X)]
    have h := homLieDifferential_prodCongr θ ϑ hs ht (φ k X)
    rw [homLieDifferential_mulAut_apply τ hτ hτi,
      homLieDifferential_mulAut_apply θ hs hi, homLieDifferential_mulAut_apply ϑ ht hj] at h
    exact h
  obtain ⟨r, hr, _⟩ := exists_rootEquiv_of_lieEquiv_restrict f.symm S C g (fun _ ↦ rfl)
  have hleft (i : a.root) :
      let ψ := (productSourceLieHom («I» := I) («J» := J)).comp (φ (e (.inl i)))
      let χ := (productTargetLieHom («I» := I) («J» := J)).comp (φ (e (.inl i)))
      IsNormalizedRootHom (IC := Iₖ) a K.subtype θ hs hi i ψ ∧ χ = 0 := by
    intro ψ χ
    let k := e (.inl i)
    have heval (Y : S) : (r k).1 Y = i.1 ⟨Y.val.1, Y.property.1⟩ :=
      (hr k Y).trans (he₁ i Y)
    have hEr : F k sl2E ∈ weightSpace (𝔤 × 𝔥) ((r k).1 : S → ℝ) := by
      rw [show ((r k).1 : S → ℝ) = (fun Y ↦ k.1 (g Y)) from funext (hr k)]
      exact hE k
    obtain ⟨hf, hn, hψH, hψE, hψθ⟩ :=
      productCartan_rootHom_left a b θ₀ ϑ₀ i (r k) heval (F k) (hF k) (hH k) hEr (hθ k)
    have hproj₁ (X : 𝔰) : (F k X).1 = ψ X := by
      change (f (φ k X)).1 = productSourceLieHom («I» := I) («J» := J) (φ k X)
      rw [show f (φ k X) = ((φ k X).1, (φ k X).2) from groupLieAlgebraProdEquiv_apply _,
        productSourceLieHom_apply]
    have hproj₂ (X : 𝔰) : (F k X).2 = χ X := by
      change (f (φ k X)).2 = productTargetLieHom («I» := I) («J» := J) (φ k X)
      rw [show f (φ k X) = ((φ k X).1, (φ k X).2) from groupLieAlgebraProdEquiv_apply _,
        productTargetLieHom_apply]
    have hψ : (LieHom.fst ℝ 𝔤 𝔥).comp (F k) = ψ := LieHom.ext hproj₁
    rw [hψ] at hn hψH hψE hψθ
    refine ⟨⟨hK, hn, hψH, hψE, ?_, hψθ⟩, LieHom.ext fun X ↦ ?_⟩
    · rw [range_mfderiv_cartanFixedSubgroup θ hs hi hK]
      change normalizedRootGenerator ψ ∈ fixedLieSubalgebra θ₀
      rw [mem_fixedLieSubalgebra]
      simpa only [normalizedRootGenerator, sl2NegativeTranspose_compactGenerator] using
        (hψθ sl2CompactGenerator).symm
    · exact (hproj₂ X).symm.trans (congrArg Prod.snd (hf X))
  have hright (j : b.root) :
      let ψ := (productTargetLieHom («I» := I) («J» := J)).comp (φ (e (.inr j)))
      let χ := (productSourceLieHom («I» := I) («J» := J)).comp (φ (e (.inr j)))
      IsNormalizedRootHom (IC := Jₖ) b L.subtype ϑ ht hj j ψ ∧ χ = 0 := by
    intro ψ χ
    let k := e (.inr j)
    have heval (Y : S) : (r k).1 Y = j.1 ⟨Y.val.2, Y.property.2⟩ :=
      (hr k Y).trans (he₂ j Y)
    have hEr : F k sl2E ∈ weightSpace (𝔤 × 𝔥) ((r k).1 : S → ℝ) := by
      rw [show ((r k).1 : S → ℝ) = (fun Y ↦ k.1 (g Y)) from funext (hr k)]
      exact hE k
    obtain ⟨hf, hn, hψH, hψE, hψθ⟩ :=
      productCartan_rootHom_right a b θ₀ ϑ₀ j (r k) heval (F k) (hF k) (hH k) hEr (hθ k)
    have hproj₂ (X : 𝔰) : (F k X).2 = ψ X := by
      change (f (φ k X)).2 = productTargetLieHom («I» := I) («J» := J) (φ k X)
      rw [show f (φ k X) = ((φ k X).1, (φ k X).2) from groupLieAlgebraProdEquiv_apply _,
        productTargetLieHom_apply]
    have hproj₁ (X : 𝔰) : (F k X).1 = χ X := by
      change (f (φ k X)).1 = productSourceLieHom («I» := I) («J» := J) (φ k X)
      rw [show f (φ k X) = ((φ k X).1, (φ k X).2) from groupLieAlgebraProdEquiv_apply _,
        productSourceLieHom_apply]
    have hψ : (LieHom.snd ℝ 𝔤 𝔥).comp (F k) = ψ := LieHom.ext hproj₂
    rw [hψ] at hn hψH hψE hψθ
    refine ⟨⟨hL, hn, hψH, hψE, ?_, hψθ⟩, LieHom.ext fun X ↦ ?_⟩
    · rw [range_mfderiv_cartanFixedSubgroup ϑ ht hj hL]
      change normalizedRootGenerator ψ ∈ fixedLieSubalgebra ϑ₀
      rw [mem_fixedLieSubalgebra]
      simpa only [normalizedRootGenerator, sl2NegativeTranspose_compactGenerator] using
        (hψθ sl2CompactGenerator).symm
    · exact (hproj₁ X).symm.trans (congrArg Prod.fst (hf X))
  obtain ⟨w, v, hv, hw, hclass⟩ := exists_referenceProduct_sphericalPetite_with_quarter_turns
    a b θ ϑ hs hi ht hj A B hK hL he hei hA hB P e d c hr₁ hr₂ hc₁ hc₂ hp φ
    (fun i ↦ (hleft i).1) (fun j ↦ (hright j).1) (fun i ↦ (hleft i).2) (fun j ↦ (hright j).2) γ hγ
  let q : P.Base := Classical.choice P.nonempty_base
  exact ⟨q, w, v, hv, hw, hclass q⟩

end Product

open scoped Matrix Matrix.Norms.Operator

namespace SemisimplePetiteReference

local instance (priority := 2000) semisimpleProductMatrixTopology
    {i : Type*} [Fintype i] [DecidableEq i] : TopologicalSpace (Matrix i i ℝ) :=
  let m : NormedAddCommGroup (Matrix i i ℝ) := inferInstance
  m.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance semisimpleProductMatrixComplete
    {i : Type*} [Fintype i] [DecidableEq i] : CompleteSpace (Matrix i i ℝ) :=
  FiniteDimensional.complete ℝ _

variable (R T : SemisimplePetiteReference)

local notation "I" => 𝓘(ℝ, R.E)
local notation "J" => 𝓘(ℝ, T.E)
local notation "Iₖ" => 𝓘(ℝ, R.V)
local notation "Jₖ" => 𝓘(ℝ, T.V)
local notation "𝔯" => GroupLieAlgebra I R.G
local notation "𝔱" => GroupLieAlgebra J T.G
local notation "𝔭" => GroupLieAlgebra (ModelWithCorners.prod I J) (R.G × T.G)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- The binary product is again a semisimple reference group, with
the exact product tangent Lie algebra.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_prod : ∃ U : SemisimplePetiteReference,
    Nonempty ((𝔯 × 𝔱) ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, U.E) U.G) := by
  classical
  let θ := R.θ.prodCongr T.θ
  let K := R.K.prod T.K
  let A := R.A.prod T.A
  let S := R.cartan.comap (LieHom.fst ℝ 𝔯 𝔱) ⊓ T.cartan.comap (LieHom.snd ℝ 𝔯 𝔱)
  let f : 𝔭 ≃ₗ⁅ℝ⁆ (𝔯 × 𝔱) := groupLieAlgebraProdEquiv
  let a := S.comap f.toLieHom
  let : ChartedSpace (R.E × T.E) (R.G × T.G) :=
    inferInstanceAs (ChartedSpace (ModelProd R.E T.E) (R.G × T.G))
  have hθ : ContMDiff ((I).prod J) ((I).prod J) ∞ θ :=
    (R.smooth.comp contMDiff_fst).prodMk (T.smooth.comp contMDiff_snd)
  have hθi : ContMDiff ((I).prod J) ((I).prod J) ∞ θ.symm :=
    (R.smoothInv.comp contMDiff_fst).prodMk (T.smoothInv.comp contMDiff_snd)
  have hinv (x : R.G × T.G) : θ (θ x) = x := Prod.ext (R.involutive x.1) (T.involutive x.2)
  have hK : cartanFixedSubgroup θ = K := by
    rw [cartanFixedSubgroup_prodCongr, R.fixed, T.fixed]
  obtain ⟨hKc, c, hLie, he, hei⟩ := exists_productCompactLieStructure Iₖ Jₖ R.K T.K
  letI : CompactSpace K := hKc
  letI : ChartedSpace (ModelProd R.V T.V) K := c
  letI : LieGroup ((Iₖ).prod Jₖ) ∞ K := hLie
  have hsK : ContMDiff ((Iₖ).prod Jₖ) ((I).prod J) ∞ K.subtype :=
    ((R.smoothK.comp contMDiff_fst).prodMk (T.smoothK.comp contMDiff_snd)).comp he
  letI : ConnectedSpace K := (R.K.prodEquiv T.K).symm.surjective.connectedSpace hei.continuous
  let toFactors (x : ↥(A ⊓ K)) : ↥(R.A ⊓ R.K) × ↥(T.A ⊓ T.K) :=
    (⟨x.val.1, x.property.1.1, x.property.2.1⟩, ⟨x.val.2, x.property.1.2, x.property.2.2⟩)
  letI : Finite ↥(A ⊓ K) := Finite.of_injective toFactors
    (fun _ _ h ↦ Subtype.ext (Prod.ext (congrArg (fun p ↦ p.1.val) h)
      (congrArg (fun p ↦ p.2.val) h)))
  have hS := isCartanSubalgebra_and_isTriangularizable_prod R.cartan T.cartan R.abelian T.abelian
  letI : IsKilling ℝ (𝔯 × 𝔱) := isKilling_prod
  letI : IsKilling ℝ 𝔭 := f.symm.isKilling
  letI : S.IsCartanSubalgebra := hS.1
  letI : IsTriangularizable ℝ S (𝔯 × 𝔱) := hS.2.1
  letI : a.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv f S
  letI : IsTriangularizable ℝ a 𝔭 := isTriangularizable_comap_lieEquiv f S
  have hab (X Y : a) : ⁅(X : 𝔭), (Y : 𝔭)⁆ = 0 := by
    apply f.injective
    change f ⁅(X : 𝔭), (Y : 𝔭)⁆ = f 0
    exact (f.map_lie X.val Y.val).trans
      ((hS.2.2 ⟨f X, X.property⟩ ⟨f Y, Y.property⟩).trans f.map_zero.symm)
  have hneg (X : a) : mulAutDifferential θ hθ hθi (X : 𝔭) = -(X : 𝔭) := by
    apply f.injective
    change f (mulAutDifferential θ hθ hθi X.val) = f (-X.val)
    have hfcoord (Y : 𝔭) : f Y = (Y.1, Y.2) := groupLieAlgebraProdEquiv_apply Y
    have h₁ : (X.val).1 ∈ R.cartan := by
      have h : (f X.val).1 ∈ R.cartan := X.property.1
      rw [hfcoord] at h
      exact h
    have h₂ : (X.val).2 ∈ T.cartan := by
      have h : (f X.val).2 ∈ T.cartan := X.property.2
      rw [hfcoord] at h
      exact h
    have hd : f (mulAutDifferential θ hθ hθi X.val) =
        (mulAutDifferential R.θ R.smooth R.smoothInv X.val.1,
          mulAutDifferential T.θ T.smooth T.smoothInv X.val.2) := by
      have h := homLieDifferential_prodCongr R.θ T.θ R.smooth T.smooth X.val
      rw [homLieDifferential_mulAut_apply θ hθ hθi,
        homLieDifferential_mulAut_apply R.θ R.smooth R.smoothInv,
        homLieDifferential_mulAut_apply T.θ T.smooth T.smoothInv] at h
      exact h
    exact hd.trans ((Prod.ext (R.negation ⟨X.val.1, h₁⟩) (T.negation ⟨X.val.2, h₂⟩)).trans
      (hfcoord (-X.val)).symm)
  have hA : A = Subgroup.centralizer (exponentialSubgroup (M := (I).prod J) a.toSubmodule : Set _) := by
    rw [show a.toSubmodule = (R.cartan.toSubmodule.prod T.cartan.toSubmodule).comap f.toLinearMap from rfl,
      centralizer_exponentialSubgroup_prod, ← R.centralizer, ← T.centralizer]
  have hmap : S.map f.symm.toLieHom = a := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change f (f.symm y) ∈ S
      rwa [f.apply_symm_apply]
    · intro hx
      exact ⟨f x, hx, f.symm_apply_apply x⟩
  obtain ⟨e, d, c₀, hr₁, hr₂, hc₁, hc₂, hp, _⟩ :=
    exists_productCartan_root_corootEquivalences_of_lieEquiv R.cartan T.cartan a f.symm hmap
  letI : IsEmpty (IsKilling.rootSystem a).EmbeddedG2 :=
    (product_rootSystem_adjacency_and_no_embeddedG2 (IsKilling.rootSystem a)
      (IsKilling.rootSystem R.cartan) (IsKilling.rootSystem T.cartan)
      e d c₀ hr₁ hr₂ hc₁ hc₂ hp).2.2.2.2
  have hclass : HasSphericalPetiteClassificationForNormalizedRoots
      («J» := (Iₖ).prod Jₖ) a A K θ hθ hθi := by
    exact hasSphericalPetiteClassificationForNormalizedRoots_prod (U := R.V) (V := T.V)
      R.cartan T.cartan R.abelian T.abelian R.θ T.θ R.smooth R.smoothInv T.smooth T.smoothInv
      R.A R.K T.A T.K R.fixed T.fixed R.smoothK T.smoothK he hei R.spherical T.spherical
  obtain ⟨M, hM, hMi, hMθ⟩ := exists_product_faithfulCartanMatrix R.θ T.θ R.matrix T.matrix
    (Units.contMDiff_val.comp R.smoothMatrix) (Units.contMDiff_val.comp T.smoothMatrix)
    R.injectiveMatrix T.injectiveMatrix R.inverseTranspose T.inverseTranspose
  have hMs : ContMDiff ((I).prod J) 𝓘(ℝ, Matrix (Fin (Fintype.card (R.index ⊕ T.index)))
      (Fin (Fintype.card (R.index ⊕ T.index))) ℝ) ∞ M :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val hM
  have assemble
      (F : ModelWithCorners ℝ (R.E × T.E) (ModelProd R.E T.E))
      (C : ModelWithCorners ℝ (R.V × T.V) (ModelProd R.V T.V))
      [LieGroup F ∞ (R.G × T.G)] [BoundarylessManifold F (R.G × T.G)] [LieGroup C ∞ K]
      [IsKilling ℝ (GroupLieAlgebra F (R.G × T.G))]
      (hF : F = 𝓘(ℝ, R.E × T.E)) (hC : C = 𝓘(ℝ, R.V × T.V))
      (f' : GroupLieAlgebra F (R.G × T.G) ≃ₗ⁅ℝ⁆ (𝔯 × 𝔱))
      (a' : LieSubalgebra ℝ (GroupLieAlgebra F (R.G × T.G)))
      [a'.IsCartanSubalgebra] [IsTriangularizable ℝ a' (GroupLieAlgebra F (R.G × T.G))]
      [IsEmpty (IsKilling.rootSystem a').EmbeddedG2]
      (hθ' : ContMDiff F F ∞ θ) (hθi' : ContMDiff F F ∞ θ.symm)
      (hsK' : ContMDiff C F ∞ K.subtype)
      (hab' : ∀ X Y : a', ⁅(X : GroupLieAlgebra F (R.G × T.G)),
        (Y : GroupLieAlgebra F (R.G × T.G))⁆ = 0)
      (hneg' : ∀ X : a', mulAutDifferential θ hθ' hθi' (X : GroupLieAlgebra F (R.G × T.G)) =
        -(X : GroupLieAlgebra F (R.G × T.G)))
      (hA' : A = Subgroup.centralizer (exponentialSubgroup (M := F) a'.toSubmodule : Set _))
      (hMs' : ContMDiff F 𝓘(ℝ, Matrix (Fin (Fintype.card (R.index ⊕ T.index)))
        (Fin (Fintype.card (R.index ⊕ T.index))) ℝ) ∞ M)
      (hclass' : HasSphericalPetiteClassificationForNormalizedRoots («J» := C)
        a' A K θ hθ' hθi') :
      ∃ U : SemisimplePetiteReference,
        Nonempty ((𝔯 × 𝔱) ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, U.E) U.G) := by
    subst F
    subst C
    letI : ChartedSpace (R.V × T.V) K := c
    let U : SemisimplePetiteReference :=
      { G := R.G × T.G
        E := R.E × T.E
        V := R.V × T.V
        θ := θ
        smooth := hθ'
        smoothInv := hθi'
        involutive := hinv
        K := K
        fixed := hK
        smoothK := hsK'
        cartan := a'
        abelian := hab'
        negation := hneg'
        A := A
        centralizer := hA'
        index := Fin (Fintype.card (R.index ⊕ T.index))
        matrix := M
        smoothMatrix := hMs'
        injectiveMatrix := hMi
        inverseTranspose := hMθ
        spherical := hclass' }
    refine ⟨U, ⟨?_⟩⟩
    exact f'.symm
  exact assemble ((I).prod J) ((Iₖ).prod Jₖ)
    modelWithCornersSelf_prod.symm modelWithCornersSelf_prod.symm f a hθ hθi hsK hab hneg hA hMs hclass

end SemisimplePetiteReference

end Langlands.RealCoveringGroups
