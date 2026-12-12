import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InducedActionReparametrization
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.Topology.Covering.Basic

/-! # The Levi principal series on the covering product -/

noncomputable section

open scoped ContDiff Manifold LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local instance leviPullbackRegularity : ENat.LEInfty (minSmoothness ℝ 3) :=
  finiteLieDerivativeOrder

/-- When the inverse image of a subgroup is the product of prescribed
factor subgroups, the product of their domains maps bijectively onto it.
The underlying map is the product of the inclusions.

Blueprint: unitary_shimura.normalized_principal_series
-/
def factorProductSubgroupEquiv
    {ι G : Type*} {G' : ι → Type*} [Group G] [∀ a, Group (G' a)]
    (p : (∀ a, G' a) →* G) (D : Subgroup G) (D' : ∀ a, Subgroup (G' a))
    (hD : D.comap p = Subgroup.pi Set.univ D') :
    (∀ a, D' a) ≃* D.comap p where
  toFun x := ⟨fun a ↦ x a, hD.symm ▸ (show (fun a ↦ ((x a : D' a) : G' a)) ∈
    Subgroup.pi Set.univ D' from fun a _ ↦ (x a).property)⟩
  invFun x a := ⟨x.val a, (show x.val ∈ Subgroup.pi Set.univ D' from
    hD ▸ x.property) a (Set.mem_univ a)⟩
  left_inv x := funext fun _ ↦ Subtype.ext rfl
  right_inv x := Subtype.ext (funext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ rfl)

/-- Restriction of the covering product homomorphism to the factor
subgroups, with values in the prescribed ambient subgroup.

Blueprint: unitary_shimura.normalized_principal_series
-/
def factorProductSubgroupMap
    {ι G : Type*} {G' : ι → Type*} [Group G] [∀ a, Group (G' a)]
    (S D : Subgroup G) (p : (∀ a, G' a) →* S) (D' : ∀ a, Subgroup (G' a))
    (hD : (D.comap S.subtype).comap p = Subgroup.pi Set.univ D') :
    (∀ a, D' a) →* D :=
  (S.subtype.subgroupComap D).comp
    ((p.subgroupComap (D.comap S.subtype)).comp
      (factorProductSubgroupEquiv p (D.comap S.subtype) D' hD).toMonoidHom)

theorem factorProductSubgroupMap_coe
    {ι G : Type*} {G' : ι → Type*} [Group G] [∀ a, Group (G' a)]
    (S D : Subgroup G) (p : (∀ a, G' a) →* S) (D' : ∀ a, Subgroup (G' a))
    (hD : (D.comap S.subtype).comap p = Subgroup.pi Set.univ D') (u : ∀ a, D' a) :
    (factorProductSubgroupMap S D p D' hD u : G) =
      (p (MonoidHom.piMap (fun a ↦ (D' a).subtype) u) : G) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A covering onto an open subgroup restricts to a local homeomorphism
from the product of prescribed factor subgroups into the corresponding
ambient subgroup.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem isLocalHomeomorph_factorProductSubgroupMap
    {ι G : Type*} {G' : ι → Type*} [Group G] [TopologicalSpace G]
    [∀ i, Group (G' i)] [∀ i, TopologicalSpace (G' i)]
    (S D : Subgroup G) (p : (∀ i, G' i) →* S) (D' : ∀ i, Subgroup (G' i))
    (hD : (D.comap S.subtype).comap p = Subgroup.pi Set.univ D')
    (hS : IsOpen (S : Set G)) (hp : IsCoveringMap (p : (∀ i, G' i) → S)) :
    IsLocalHomeomorph (factorProductSubgroupMap S D p D' hD : (∀ i, D' i) → D) := by
  let D₀ := D.comap S.subtype
  let D₁ := S.comap D.subtype
  let e := factorProductSubgroupEquiv p D₀ D' hD
  let E : (∀ i, D' i) ≃ₜ D₀.comap p :=
    { toEquiv := e.toEquiv
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)
      continuous_invFun := by
        apply continuous_pi
        intro i
        apply Continuous.subtype_mk
        exact (continuous_apply i).comp continuous_subtype_val }
  let F : D₀ ≃ₜ D₁ :=
    { toFun := fun x ↦ ⟨⟨(x.val : G), x.property⟩, x.val.property⟩
      invFun := fun x ↦ ⟨⟨(x.val : G), x.property⟩, x.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := Continuous.subtype_mk
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _) _
      continuous_invFun := Continuous.subtype_mk
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _) _ }
  have hD₀ : IsCoveringMap (p.subgroupComap D₀ : D₀.comap p → D₀) :=
    hp.restrictPreimage (D₀ : Set S)
  have hD₁ : IsOpen (D₁ : Set D) := hS.preimage continuous_subtype_val
  exact hD₁.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
    (F.isOpenEmbedding.isLocalHomeomorph.comp
      (hD₀.isLocalHomeomorph.comp E.isOpenEmbedding.isLocalHomeomorph))

/-- On the product of the factor Cartan intersections, the inducing
and compact maps are restrictions of the same Cartan homomorphism.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem exists_factorProductCartanMap
    {ι G : Type*} {G' : ι → Type*} [Group G] [∀ i, Group (G' i)]
    (S B K : Subgroup G) (p : (∀ i, G' i) →* S)
    (B' K' M' : ∀ i, Subgroup (G' i)) (hM : ∀ i, M' i = B' i ⊓ K' i)
    (hB : (B.comap S.subtype).comap p = Subgroup.pi Set.univ B')
    (hK : (K.comap S.subtype).comap p = Subgroup.pi Set.univ K') :
    let mB := MonoidHom.piMap (fun i ↦ Subgroup.inclusion
      (show M' i ≤ B' i by rw [hM i]; exact inf_le_left))
    let mK := MonoidHom.piMap (fun i ↦ Subgroup.inclusion
      (show M' i ≤ K' i by rw [hM i]; exact inf_le_right))
    ∃ hI : ((B ⊓ K).comap S.subtype).comap p = Subgroup.pi Set.univ M',
      let q := factorProductSubgroupMap S (B ⊓ K) p M' hI
      (Subgroup.inclusion inf_le_left).comp q = (factorProductSubgroupMap S B p B' hB).comp mB ∧
      (Subgroup.inclusion inf_le_right).comp q = (factorProductSubgroupMap S K p K' hK).comp mK := by
  intro mB mK
  have hI : ((B ⊓ K).comap S.subtype).comap p = Subgroup.pi Set.univ M' := by
    ext x
    change (x ∈ (B.comap S.subtype).comap p ∧ x ∈ (K.comap S.subtype).comap p) ↔ _
    simp only [hB, hK, Subgroup.mem_pi, hM, Subgroup.mem_inf, Set.mem_univ, true_implies, forall_and]
  exact ⟨hI, MonoidHom.ext fun _ ↦ Subtype.ext rfl, MonoidHom.ext fun _ ↦ Subtype.ext rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The Levi principal series on the covering product uses the
coordinatewise compact and inducing inclusions of the factors.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem exists_equiv_differentiatedInduction_factorProduct_pullback
    {ι E H E' H' G V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    {G' : ι → Type*} [∀ a, Group (G' a)]
    [TopologicalSpace (∀ a, G' a)] [ChartedSpace H' (∀ a, G' a)] [LieGroup I' ∞ (∀ a, G' a)]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (B K S : Subgroup G) [CompactSpace K] [Fact (IsOpen (S : Set G))]
    (hBS : ∀ g : G, ∃ b : B, ∃ s : S, (b : G) * (s : G) = g)
    (σ : Representation ℂ B V)
    (p : (∀ a, G' a) →* S) (hp : Function.Surjective p) (hd : IsLocalDiffeomorph I' I ∞ p)
    (B' K' : ∀ a, Subgroup (G' a))
    (hB : (B.comap S.subtype).comap p = Subgroup.pi Set.univ B')
    (hK : (K.comap S.subtype).comap p = Subgroup.pi Set.univ K') :
    let L := S.comap K.subtype
    let jB := factorProductSubgroupMap S B p B' hB
    let i' := MonoidHom.piMap (fun a ↦ (K' a).subtype)
    let j' := MonoidHom.piMap (fun a ↦ (B' a).subtype)
    let P := smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype σ
    let P' := smoothFiniteCoinducedSubrepresentation I' i' j' (σ.comp jB)
    L.FiniteIndex ∧
    ∃ (q : (∀ a, K' a) →* L)
      (r : GroupLieAlgebra I' (∀ a, G' a) ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
      (c : (ℂ ⊗[ℝ] GroupLieAlgebra I' (∀ a, G' a)) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] GroupLieAlgebra I G)),
      Function.Surjective q ∧
      (∀ k, ((q k : K) : G) = (p (i' k) : G)) ∧
      (∀ X, r X = LieGroups.homLieDifferential (I := I') (J := I) (S.subtype.comp p) X) ∧
      (∀ z X, c (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] r X) ∧
      ∃ e : Representation.Equiv (P.toRepresentation.comp (L.subtype.comp q)) P'.toRepresentation,
        (∀ f x, (e f).val.val x = f.val.val (p x : G)) ∧
        ∀ X f,
          e (differentiatedInducedAction (I := I) K.subtype B.subtype σ (c X) f) =
            differentiatedInducedAction (I := I') i' j' (σ.comp jB) X (e f) := by
  intro L jB i' j' P P'
  let D := B.comap S.subtype
  let K₀ := K.comap S.subtype
  let qB := (factorProductSubgroupEquiv p D B' hB).toMonoidHom
  let qK := (factorProductSubgroupEquiv p K₀ K' hK).toMonoidHom
  have hqB : Function.Surjective qB := (factorProductSubgroupEquiv p D B' hB).surjective
  have hqK : Function.Surjective qK := (factorProductSubgroupEquiv p K₀ K' hK).surjective
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let hL : L.FiniteIndex := finiteIndex_comap_openSubgroup K S
  let : L.FiniteIndex := hL
  let a : K₀ →* L :=
    { toFun := fun k ↦ ⟨⟨k.val.val, k.property⟩, k.val.property⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have ha : Function.Surjective a := fun k ↦ ⟨⟨⟨k.val.val, k.property⟩, k.val.property⟩, rfl⟩
  let q₀ := p.subgroupComap K₀
  let q := a.comp (q₀.comp qK)
  have hq : Function.Surjective q :=
    ha.comp ((p.subgroupComap_surjective_of_surjective K₀ hp).comp hqK)
  let w := S.subtype.comp p
  have hi : IsLocalDiffeomorph I I ∞ (S.subtype : S → G) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := ⟨(S : Set G), ‹Fact (IsOpen (S : Set G))›.out⟩)
  have hw : IsLocalDiffeomorph I' I ∞ w := fun x ↦ (hd x).comp (hg := hi (p x))
  obtain ⟨r, c, hr, _, hct⟩ := exists_real_complex_lieEquiv_of_localDiffeomorph I' I w hw
  refine ⟨hL, q, r, c, hq, fun _ ↦ rfl, hr, hct, ?_⟩
  let iS := K.subtype.subgroupComap S
  let σS := σ.comp (S.subtype.subgroupComap B)
  obtain ⟨eS, heS⟩ := exists_equiv_smoothFiniteCoinduced_openSubgroup I B K S σ hBS
  obtain ⟨eK, heK⟩ := exists_equiv_smoothFiniteCoinduced_comp_surjective
    I iS D.subtype σS a ha
  obtain ⟨eP, heP⟩ := exists_equiv_smoothFiniteCoinduced_of_surjective_localDiffeomorph
    I' I p hp hd D K₀ σS
  let jP := (D.comap p).subtype
  let iP := (K₀.comap p).subtype
  let σP := σS.comp (p.subgroupComap D)
  obtain ⟨eA, heA⟩ := exists_equiv_smoothFiniteCoinduced_comp_surjective
    I' iP jP σP qK hqK
  obtain ⟨eB, heB, _⟩ := exists_equiv_differentiatedInduction_inducing_comp_surjective
    I' i' jP σP qB hqB
  let ρS := (smoothFiniteCoinducedSubrepresentation I iS D.subtype σS).toRepresentation
  let ρ₀ := (smoothFiniteCoinducedSubrepresentation I K₀.subtype D.subtype σS).toRepresentation
  let ρP := (smoothFiniteCoinducedSubrepresentation I' iP jP σP).toRepresentation
  let eS' : Representation.Equiv (P.toRepresentation.comp (L.subtype.comp q)) (ρS.comp q) :=
    Representation.Equiv.mk eS.toLinearEquiv (fun k ↦ eS.toIntertwiningMap.isIntertwining' (q k))
  let eK' : Representation.Equiv (ρ₀.comp (q₀.comp qK)) (ρS.comp q) :=
    Representation.Equiv.mk eK.toLinearEquiv
      (fun k ↦ eK.toIntertwiningMap.isIntertwining' ((q₀.comp qK) k))
  let eP' : Representation.Equiv (ρ₀.comp (q₀.comp qK)) (ρP.comp qK) :=
    Representation.Equiv.mk eP.toLinearEquiv (fun k ↦ eP.toIntertwiningMap.isIntertwining' (qK k))
  let e := (((eS'.trans eK'.symm).trans eP').trans eA.symm).trans eB
  have he (f) (x) : (e f).val.val x = f.val.val (p x : G) := by
    change (eB (eA.symm (eP (eK.symm (eS f))))).val.val x = f.val.val (p x : G)
    rw [heB, ← heA _ x, eA.apply_symm_apply, heP,
      ← heK _ (p x), eK.apply_symm_apply, heS]
  refine ⟨e, he, ?_⟩
  intro X f
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
  | tmul z X =>
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change (e (differentiatedInducedAction (I := I) K.subtype B.subtype σ (c (z ⊗ₜ[ℝ] X)) f)).val.val x =
      (differentiatedInducedAction (I := I') i' (jP.comp qB) (σP.comp qB) (z ⊗ₜ[ℝ] X) (e f)).val.val x
    rw [hct, he _ x, differentiatedInducedAction_tmul_apply,
      differentiatedInducedAction_tmul_apply]
    have hf : (e f).val.val = f.val.val ∘ w := funext (he f)
    rw [hf, rightTranslationDerivative_comp_hom I' I w hw.contMDiff
      f.val.val f.property.1 X x, ← hr] <;> rfl

end Langlands.RealCoveringGroups
