import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanIdealDecomposition
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AmbientRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimplePetiteReference
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCenterSphericalPetite
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.FullCentreLieEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReferenceProductCartan
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ProductSplitCartan
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartanPullback

/-! # The split centre and Cartan of the reductive reference group -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open LieAlgebra LieModule Langlands.RootData

set_option backward.isDefEq.respectTransparency false in
/-- The addition isomorphism for the actual centre and derived ideal
preserves the specified splitting Cartan and involution. The prescribed
rank-one maps have zero central component.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_reductiveLieEquiv_center_derived_of_splitCartan
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [HasCentralRadical ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    (θ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ X : a, θ (X : L) = -(X : L)) :
    let D := derivedSeries ℝ L 1
    let Z := center ℝ L
    ∃ e : (Z × D) ≃ₗ⁅ℝ⁆ L,
      (∀ (z : Z) (X : D), e (z, X) = (z : L) + (X : L)) ∧
      (∀ (z : Z) (X : D), e (z, X) ∈ a ↔ (X : L) ∈ a) ∧
      (∀ (z : Z) (X : D), θ (e (z, X)) = e (-z, derivedLieEquiv θ X)) ∧
      (∀ (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (X : SpecialLinear.sl (Fin 2) ℝ),
        e.symm (φ X) = (0, sl2HomDerived φ X)) := by
  intro D Z
  have hcomp : IsCompl Z.toSubmodule D.toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.mpr (isCompl_center_derivedSeries (K := ℝ) (L := L))
  obtain ⟨e, _, he⟩ := exists_lieEquiv_prod_of_isCompl_ideals Z D hcomp
  have hz (z : Z) : (z : L) ∈ a := center_le_of_isCartanSubalgebra a z.property
  refine ⟨e, he, ?_, ?_, ?_⟩
  · intro z X
    rw [he]
    exact ⟨fun h ↦ by simpa only [add_sub_cancel_left] using a.sub_mem h (hz z),
      fun h ↦ a.add_mem (hz z) h⟩
  · intro z X
    rw [he, map_add, he, ha ⟨z.val, hz z⟩]
    rfl
  · intro φ X
    apply e.injective
    change e (e.symm (φ X)) = e (0, sl2HomDerived φ X)
    rw [e.apply_symm_apply, he]
    change φ X = 0 + φ X
    rw [zero_add]

end

open LieAlgebra LieModule LieGroups Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] realVectorGroupChartedSpace realVectorGroupLieGroup

local instance (priority := 2000) reductiveReferenceMatrixTopology
    {i : Type*} [Fintype i] [DecidableEq i] : TopologicalSpace (Matrix i i ℝ) :=
  let m : NormedAddCommGroup (Matrix i i ℝ) := inferInstance
  m.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance reductiveReferenceMatrixComplete
    {i : Type*} [Fintype i] [DecidableEq i] : CompleteSpace (Matrix i i ℝ) :=
  FiniteDimensional.complete ℝ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6400000 in
private def ReductivePetiteReferenceCartanConclusion
    (n : ℕ) (T : SemisimplePetiteReference)
    (M : ModelWithCorners ℝ ((Fin n → ℝ) × T.E) (ModelProd (Fin n → ℝ) T.E))
    [BoundarylessManifold M (Multiplicative (Fin n → ℝ) × T.G)]
    [LieGroup M ∞ (Multiplicative (Fin n → ℝ) × T.G)] : Prop :=
    let V := Fin n → ℝ
    let Z := Multiplicative V
    let H := Z × T.G
    let I := 𝓘(ℝ, V)
    let J := 𝓘(ℝ, T.E)
    let 𝔷 := GroupLieAlgebra I Z
    let 𝔱 := GroupLieAlgebra J T.G
    let 𝔥 := GroupLieAlgebra M H
    let θ := (splitCenterInvolution V).prodCongr T.θ
    let A := T.A.comap (MonoidHom.snd Z T.G)
    let K := (⊥ : Subgroup Z).prod T.K
    ∃ (e : 𝔥 ≃ₗ⁅ℝ⁆ (𝔷 × 𝔱)) (a : LieSubalgebra ℝ 𝔥)
      (hs : ContMDiff M M ∞ θ) (hi : ContMDiff M M ∞ θ.symm),
      (∀ X, e X = (X.1, X.2)) ∧
      (∀ X, X ∈ a ↔ (e X).2 ∈ T.cartan) ∧
      a.IsCartanSubalgebra ∧ IsTriangularizable ℝ a 𝔥 ∧
      (∀ X Y : a, ⁅(X : 𝔥), (Y : 𝔥)⁆ = 0) ∧
      (∀ X : a, mulAutDifferential θ hs hi (X : 𝔥) = -(X : 𝔥)) ∧
      Function.Involutive θ ∧ cartanFixedSubgroup θ = K ∧
      A = Subgroup.centralizer (exponentialSubgroup (M := M) a.toSubmodule : Set H) ∧
      ∃ (m : ℕ) (R : H →* (Matrix (Fin m) (Fin m) ℝ)ˣ),
        ContMDiff M 𝓘(ℝ, Matrix (Fin m) (Fin m) ℝ) ∞ R ∧
        Function.Injective R ∧
        ∀ x, (R (θ x) : Matrix (Fin m) (Fin m) ℝ) = (↑((R x)⁻¹) : Matrix (Fin m) (Fin m) ℝ)ᵀ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6400000 in
private theorem exists_reductivePetiteReference_cartan_on_model
    (n : ℕ) (T : SemisimplePetiteReference)
    (M : ModelWithCorners ℝ ((Fin n → ℝ) × T.E) (ModelProd (Fin n → ℝ) T.E))
    [BoundarylessManifold M (Multiplicative (Fin n → ℝ) × T.G)]
    [LieGroup M ∞ (Multiplicative (Fin n → ℝ) × T.G)]
    (hM : M = (𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, T.E)) :
    ReductivePetiteReferenceCartanConclusion n T M := by
  classical
  subst M
  unfold ReductivePetiteReferenceCartanConclusion
  intro V Z H I J 𝔷 𝔱 𝔥 θ A K
  letI : FiniteDimensional ℝ 𝔷 := inferInstanceAs (FiniteDimensional ℝ V)
  letI : FiniteDimensional ℝ 𝔱 := inferInstanceAs (FiniteDimensional ℝ T.E)
  letI : FiniteDimensional ℝ 𝔥 := inferInstanceAs (FiniteDimensional ℝ (V × T.E))
  let e : 𝔥 ≃ₗ⁅ℝ⁆ (𝔷 × 𝔱) :=
    groupLieAlgebraProdEquiv (E := V) (F := T.E) (G := Z) (H := T.G)
  have he (X : 𝔥) : e X = (X.1, X.2) := by
    exact groupLieAlgebraProdEquiv_apply (E := V) (F := T.E) (G := Z) (H := T.G) X
  let L : LieSubalgebra ℝ 𝔷 := ⊤
  letI : IsLieAbelian 𝔷 := realVectorGroup_isLieAbelian V
  letI : LieRing.IsNilpotent 𝔷 := inferInstance
  letI : L.IsCartanSubalgebra := inferInstanceAs ((⊤ : LieSubalgebra ℝ 𝔷).IsCartanSubalgebra)
  letI : IsTriangularizable ℝ L 𝔷 := by
    constructor
    intro X
    have hzero : LieModule.toEnd ℝ L 𝔷 X = 0 := LinearMap.ext fun Y ↦
      trivial_lie_zero 𝔷 𝔷 X Y
    rw [hzero]
    apply top_unique
    intro Y _
    apply (le_iSup (fun x : ℝ ↦ (0 : Module.End ℝ 𝔷).maxGenEigenspace x) 0)
    exact (Module.End.mem_maxGenEigenspace 0 0 Y).mpr ⟨1, by simp⟩
  let S := L.comap (LieHom.fst ℝ 𝔷 𝔱) ⊓ T.cartan.comap (LieHom.snd ℝ 𝔷 𝔱)
  let a := S.comap e.toLieHom
  have hS := isCartanSubalgebra_and_isTriangularizable_prod L T.cartan
    (fun X Y ↦ trivial_lie_zero 𝔷 𝔷 X Y) T.abelian
  letI : S.IsCartanSubalgebra := hS.1
  letI : IsTriangularizable ℝ S (𝔷 × 𝔱) := hS.2.1
  letI : a.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv e S
  letI : IsTriangularizable ℝ a 𝔥 := by
    constructor
    intro X
    let Y : S := ⟨e X, X.property⟩
    let p := LieModule.toEnd ℝ S (𝔷 × 𝔱) Y
    let q := LieModule.toEnd ℝ a 𝔥 X
    have hXY : e.symm (Y : 𝔷 × 𝔱) = (X : 𝔥) := e.symm_apply_apply X
    have hstep (μ : ℝ) (v : 𝔷 × 𝔱) :
        e.symm ((p - μ • (1 : Module.End ℝ (𝔷 × 𝔱))) v) =
          (q - μ • (1 : Module.End ℝ 𝔥)) (e.symm v) := by
      change e.symm (⁅(Y : 𝔷 × 𝔱), v⁆ - μ • v) = ⁅(X : 𝔥), e.symm v⁆ - μ • e.symm v
      rw [map_sub, map_smul, e.symm.map_lie, hXY]
    have hpow (μ : ℝ) (k : ℕ) (v : 𝔷 × 𝔱) :
        e.symm (((p - μ • (1 : Module.End ℝ (𝔷 × 𝔱))) ^ k) v) =
          ((q - μ • (1 : Module.End ℝ 𝔥)) ^ k) (e.symm v) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hstep, ih]
    apply top_unique
    have htop : (⨆ μ, p.maxGenEigenspace μ) = ⊤ := IsTriangularizable.maxGenEigenspace_eq_top Y
    calc
      (⊤ : Submodule ℝ 𝔥) = (⊤ : Submodule ℝ (𝔷 × 𝔱)).map e.symm.toLinearMap := by
        rw [Submodule.map_top, LinearMap.range_eq_top.mpr e.symm.surjective]
      _ = ⨆ μ, (p.maxGenEigenspace μ).map e.symm.toLinearMap := by
        rw [← htop, Submodule.map_iSup]
      _ ≤ ⨆ μ, q.maxGenEigenspace μ := by
        refine iSup_le fun μ ↦ ?_
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace p μ v).mp hv
        apply le_iSup (fun ν ↦ q.maxGenEigenspace ν) μ
        exact (Module.End.mem_maxGenEigenspace q μ (e.symm v)).mpr
          ⟨k, (hpow μ k v).symm.trans ((congrArg e.symm hk).trans e.symm.map_zero)⟩
  have ha (X : 𝔥) : X ∈ a ↔ (e X).2 ∈ T.cartan := ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩
  have hAb (X Y : a) : ⁅(X : 𝔥), (Y : 𝔥)⁆ = 0 := by
    apply e.injective
    change e ⁅(X : 𝔥), (Y : 𝔥)⁆ = e 0
    exact (e.map_lie X.val Y.val).trans
      ((hS.2.2 ⟨e X, X.property⟩ ⟨e Y, Y.property⟩).trans e.map_zero.symm)
  have hz := contMDiff_splitCenterInvolution V
  have hz' : ContMDiff I I ∞ (splitCenterInvolution V).symm := hz
  have hs : ContMDiff (I.prod J) (I.prod J) ∞ θ :=
    (hz.comp contMDiff_fst).prodMk (T.smooth.comp contMDiff_snd)
  have hi : ContMDiff (I.prod J) (I.prod J) ∞ θ.symm :=
    (hz'.comp contMDiff_fst).prodMk (T.smoothInv.comp contMDiff_snd)
  have hneg (X : a) : mulAutDifferential θ hs hi (X : 𝔥) = -(X : 𝔥) := by
    apply e.injective
    change e (mulAutDifferential θ hs hi X.val) = e (-X.val)
    have hX : X.val.2 ∈ T.cartan := by simpa only [he] using (ha X.val).mp X.property
    have hprod := homLieDifferential_prodCongr (splitCenterInvolution V) T.θ hz T.smooth X.val
    have hzX : homLieDifferential (I := I) (J := I) (splitCenterInvolution V).toMonoidHom X.val.1 = -X.val.1 :=
      GroupLieAlgebra.mfderiv_inv_one_apply X.val.1
    have htX := T.negation ⟨X.val.2, hX⟩
    exact hprod.trans ((Prod.ext hzX htX).trans (he (-X.val)).symm)
  have hinv (x : H) : θ (θ x) = x := Prod.ext (inv_inv x.1) (T.involutive x.2)
  have hK : cartanFixedSubgroup θ = K := by
    rw [cartanFixedSubgroup_prodCongr, cartanFixedSubgroup_splitCenterInvolution, T.fixed]
  have hA : A = Subgroup.centralizer (exponentialSubgroup (M := I.prod J) a.toSubmodule : Set H) := by
    have hzA : Subgroup.centralizer (exponentialSubgroup (M := I) (⊤ : Submodule ℝ 𝔷) : Set Z) = ⊤ := by
      apply top_unique
      intro x _
      exact Subgroup.mem_centralizer_iff.mpr fun y _ ↦ mul_comm y x
    rw [show a.toSubmodule = ((⊤ : Submodule ℝ 𝔷).prod T.cartan.toSubmodule).comap e.toLinearMap from rfl,
      centralizer_exponentialSubgroup_prod, hzA, ← T.centralizer]
    ext x
    exact ⟨fun hx ↦ ⟨Subgroup.mem_top x.1, hx⟩, fun hx ↦ hx.2⟩
  obtain ⟨R₀, hR₀, hR₀i, hR₀θ⟩ := exists_splitCenter_faithfulCartanMatrix n
  obtain ⟨R, hR, hRi, hRθ⟩ := exists_product_faithfulCartanMatrix
    (splitCenterInvolution V) T.θ R₀ T.matrix hR₀ (Units.contMDiff_val.comp T.smoothMatrix)
    hR₀i T.injectiveMatrix hR₀θ T.inverseTranspose
  refine ⟨e, a, hs, hi, he, ha, inferInstance, inferInstance, hAb, hneg, hinv, hK, hA,
    Fintype.card (Fin n ⊕ T.index), R, ?_, hRi, hRθ⟩
  exact ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val hR

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6400000 in
/-- Adjoining a vector centre retains the actual product Cartan, compact
fixed subgroup and smooth faithful inverse-transpose representation.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_reductivePetiteReference_cartan (n : ℕ) (T : SemisimplePetiteReference) :
    let V := Fin n → ℝ
    let Z := Multiplicative V
    let H := Z × T.G
    let I := 𝓘(ℝ, V)
    let J := 𝓘(ℝ, T.E)
    let M := 𝓘(ℝ, V × T.E)
    let : ChartedSpace (V × T.E) H := inferInstanceAs (ChartedSpace (ModelProd V T.E) H)
    let : LieGroup M ∞ H :=
      (show M = I.prod J from modelWithCornersSelf_prod).symm ▸
        inferInstanceAs (LieGroup (I.prod J) ∞ H)
    ReductivePetiteReferenceCartanConclusion n T M := by
  intro V Z H I J M _ _
  exact exists_reductivePetiteReference_cartan_on_model n T M modelWithCornersSelf_prod

set_option backward.isDefEq.respectTransparency false in
/-- The second projection of a Lie equivalence to a split central
product restricts to the original derived algebra and its Cartan.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_derivedLieEquiv_snd_of_splitCenter
    {L Z T : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L] [LieRing Z] [LieAlgebra ℝ Z] [IsLieAbelian Z]
    [LieRing T] [LieAlgebra ℝ T] [FiniteDimensional ℝ T] [IsKilling ℝ T]
    (a : LieSubalgebra ℝ L) (b : LieSubalgebra ℝ T)
    (e : L ≃ₗ⁅ℝ⁆ (Z × T)) (ha : ∀ X, X ∈ a ↔ (e X).2 ∈ b) :
    let D := derivedSeries ℝ L 1
    ∃ u : D ≃ₗ⁅ℝ⁆ T,
      (∀ X : D, e (X : L) = (0, u X)) ∧
      (a.comap D.incl).map u.toLieHom = b := by
  intro D
  let f := (LieHom.fst ℝ Z T).comp e.toLieHom
  let g := (LieHom.snd ℝ Z T).comp e.toLieHom
  have hz : derivedSeries ℝ Z 1 = ⊥ := by
    apply LieSubmodule.toSubmodule_injective
    rw [LieSubmodule.bot_toSubmodule]
    change (derivedSeries ℝ Z 1 : Submodule ℝ Z) = ⊥
    rw [LieAlgebra.coe_derivedSeries_one_eq]
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    exact (Submodule.mem_bot (R := ℝ)).mpr (trivial_lie_zero Z Z x y)
  have hf (X : D) : (e (X : L)).1 = 0 := by
    have h := (LieIdeal.derivedSeries_map_le (f := f) 1) (LieIdeal.mem_map X.property)
    rw [hz] at h
    exact (LieSubmodule.mem_bot (R := ℝ) (L := Z) (f (X : L))).mp h
  have hg (x : L) (hx : x ∈ center ℝ L) : g x = 0 := by
    have hs : Function.Surjective g := by
      intro y
      exact ⟨e.symm (0, y), congrArg Prod.snd (e.apply_symm_apply (0, y))⟩
    have hc := mem_center_of_surjective_lieHom g hs x hx
    rw [LieAlgebra.center_eq_bot] at hc
    exact (LieSubmodule.mem_bot (R := ℝ) (L := T) (g x)).mp hc
  let p := g.comp D.incl
  have hpi : Function.Injective p := by
    intro X Y h
    apply Subtype.ext
    apply e.injective
    exact Prod.ext ((hf X).trans (hf Y).symm) h
  have hps : Function.Surjective p := by
    intro Y
    let x := e.symm (0, Y)
    have hx : x ∈ (center ℝ L).toSubmodule ⊔ D.toSubmodule :=
      (center_sup_derived_toSubmodule (K := ℝ) (L := L)).symm ▸ Submodule.mem_top
    obtain ⟨z, hz, d, hd, hzd⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨d, hd⟩, ?_⟩
    have h := congrArg g hzd
    rw [map_add, hg z hz, zero_add] at h
    exact h.trans (congrArg Prod.snd (e.apply_symm_apply (0, Y)))
  let u := LieEquiv.ofBijective p ⟨hpi, hps⟩
  refine ⟨u, fun X ↦ Prod.ext (hf X) rfl, ?_⟩
  ext Y
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact (ha X.val).mp hX
  · intro hY
    obtain ⟨X, rfl⟩ := u.surjective Y
    exact ⟨X, (ha X.val).mpr hY, rfl⟩

set_option quotPrecheck false in
local notation "N[" A "," K "]" => (K ⊓ Subgroup.normalizer (A : Set _) : Subgroup _)
set_option quotPrecheck false in
local notation "W[" A "," K "]" => ↥(N[A, K]) ⧸ (A).subgroupOf (N[A, K])

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
private def ReductiveReferencePetiteConclusion
    (n : ℕ) (T : SemisimplePetiteReference)
    {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    (γ : ι → ℝ → T.K) : Prop :=
    let V := Fin n → ℝ
    let Z := Multiplicative V
    let I := 𝓘(ℝ, V × T.E)
    let J := 𝓘(ℝ, T.V)
    let : ChartedSpace (V × T.E) (Z × T.G) :=
      inferInstanceAs (ChartedSpace (ModelProd V T.E) (Z × T.G))
    let A := T.A.comap (MonoidHom.snd Z T.G)
    let K := (⊥ : Subgroup Z).prod T.K
    ∃ (hKc : CompactSpace K) (hKn : ConnectedSpace K) (s : ChartedSpace T.V K),
      letI := hKc
      letI := hKn
      letI := s
      ∃ hLie : LieGroup J ∞ K,
        letI := hLie
        ContMDiff J I ∞ K.subtype ∧
        ∃ (η : ι → ℝ → K) (hη₀ : ∀ i, η i 0 = 1),
          (∀ i, ContMDiff 𝓘(ℝ, ℝ) J ∞ (η i)) ∧ (∀ i s t, η i (s + t) = η i s * η i t) ∧
          (∀ i t, (η i t).val = (1, (γ i t).val)) ∧
          (∀ i, mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ K.subtype (η i t)) 0 (1 : ℝ) =
            (0, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, T.E) (fun t ↦ T.K.subtype (γ i t)) 0 (1 : ℝ))) ∧
          ∃ (q : W[A, K] ≃* P.weylGroup) (u : ι → N[A, K]),
            (∀ i, (u i).val = (η i (Real.pi / 2)).val) ∧
            (∀ i, q (QuotientGroup.mk (u i)) = RootPairing.weylGroup.ofIdx P i) ∧
            SphericalPetiteClassification (I := J) P b A K
              (fun i ↦ rootCompactGenerator (I := J) (η i) (hη₀ i)) q

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
/-- The lifted reference curves in the full reductive group retain their
quarter-turn classes and have their prescribed zero central derivatives.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_reductiveReference_sphericalPetite_of_semisimple
    (n : ℕ) (T : SemisimplePetiteReference)
    {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    (γ : ι → ℝ → T.K)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, T.V) ∞ (γ i)) (h₀ : ∀ i, γ i 0 = 1)
    (hm : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (w : W[T.A, T.K] ≃* P.weylGroup) (v : ι → N[T.A, T.K])
    (hv : ∀ i, (v i).val = (γ i (Real.pi / 2)).val)
    (hw : ∀ i, w (QuotientGroup.mk (v i)) = RootPairing.weylGroup.ofIdx P i)
    (hc : SphericalPetiteClassification (I := 𝓘(ℝ, T.V)) P b T.A T.K
      (fun i ↦ rootCompactGenerator (I := 𝓘(ℝ, T.V)) (γ i) (h₀ i)) w) :
    ReductiveReferencePetiteConclusion n T P b γ := by
  unfold ReductiveReferencePetiteConclusion
  intro V Z I J _ A K
  obtain ⟨hKc, s, hLie, p, hp, hpS, hpI, hη, q, u, hu, hqu, hcomp⟩ :=
    exists_splitCenter_sphericalPetiteComparison (Z := Z) P b T.A T.K γ hs h₀ v hv
  letI : CompactSpace K := hKc
  letI : ChartedSpace T.V K := s
  letI : LieGroup J ∞ K := hLie
  letI : ConnectedSpace K := p.symm.surjective.connectedSpace hpI.continuous
  let η (i : ι) (t : ℝ) : K := ⟨(1, (γ i t).val), Subgroup.one_mem _, (γ i t).property⟩
  have hη₀ (i : ι) : η i 0 = 1 :=
    Subtype.ext (Prod.ext rfl (congrArg Subtype.val (h₀ i)))
  have hηm (i : ι) (s t : ℝ) : η i (s + t) = η i s * η i t :=
    Subtype.ext (Prod.ext (one_mul _).symm (congrArg Subtype.val (hm i s t)))
  have hinc : ContMDiff J I ∞ K.subtype := by
    have he : (K.subtype : K → Z × T.G) = (fun k ↦ (1, T.K.subtype (p k))) := by
      funext k
      exact Prod.ext (Subgroup.mem_bot.mp k.property.1) (hp k).symm
    change ContMDiff J 𝓘(ℝ, V × T.E) ∞ K.subtype
    rw [he, modelWithCornersSelf_prod]
    exact contMDiff_const.prodMk (T.smoothK.comp hpS)
  refine ⟨hKc, inferInstance, s, hLie, hinc, η, hη₀, hη, hηm, fun _ _ ↦ rfl, ?_,
    q.trans w, u, hu, ?_, (hcomp w).mpr hc⟩
  · intro i
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V × T.E) (fun t ↦ ((1 : Z), T.K.subtype (γ i t))) 0 (1 : ℝ) = _
    have h₁ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun _ : ℝ ↦ (1 : Z)) 0 :=
      mdifferentiableAt_const
    have h₂ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, T.E) (fun t ↦ T.K.subtype (γ i t)) 0 :=
      (T.smoothK.comp (hs i)).mdifferentiableAt (by simp)
    rw [modelWithCornersSelf_prod]
    have hpair := congrArg (fun D : ℝ →L[ℝ] V × T.E ↦ D (1 : ℝ)) (mfderiv_prodMk h₁ h₂)
    rw [mfderiv_const] at hpair
    exact hpair
  · intro i
    exact (congrArg w (hqu i)).trans (hw i)

end Langlands.RealCoveringGroups
