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

local instance leviPullbackRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3300000 in
/-- Restriction to an open subgroup followed by a surjective local
diffeomorphism compares the original smooth principal series with the
literal function pullback on the specified inducing and compact domains.
Both differentiated actions use the actual differential of the composite.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem exists_equiv_differentiatedInduction_openSubgroup_pullback
    {E H E' H' G G' B' K' V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [Group G'] [TopologicalSpace G'] [ChartedSpace H' G'] [LieGroup I' ∞ G']
    [Group B'] [Group K']
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (B K S : Subgroup G) [CompactSpace K] [hS : Fact (IsOpen (S : Set G))]
    (hBS : ∀ g : G, ∃ b : B, ∃ s : S, (b : G) * (s : G) = g)
    (σ : Representation ℂ B V)
    (p : G' →* S) (hp : Function.Surjective p) (hd : IsLocalDiffeomorph I' I ∞ p)
    (qB : B' →* (B.comap S.subtype).comap p) (hqB : Function.Surjective qB)
    (qK : K' →* (K.comap S.subtype).comap p) (hqK : Function.Surjective qK) :
    let L := S.comap K.subtype
    let D := B.comap S.subtype
    let K₀ := K.comap S.subtype
    let jB := (S.subtype.subgroupComap B).comp ((p.subgroupComap D).comp qB)
    let i' := (K₀.comap p).subtype.comp qK
    let j' := (D.comap p).subtype.comp qB
    let P := smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype σ
    let P' := smoothFiniteCoinducedSubrepresentation I' i' j' (σ.comp jB)
    L.FiniteIndex ∧
    ∃ (q : K' →* L) (r : GroupLieAlgebra I' G' ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
      (c : (ℂ ⊗[ℝ] GroupLieAlgebra I' G') ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] GroupLieAlgebra I G)),
      Function.Surjective q ∧
      (∀ k, ((q k : K) : G) = (p (i' k) : G)) ∧
      (∀ X, r X = LieGroups.homLieDifferential (I := I') (J := I) (S.subtype.comp p) X) ∧
      (∀ z X, c (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] r X) ∧
      ∃ e : Representation.Equiv (P.toRepresentation.comp (L.subtype.comp q)) P'.toRepresentation,
        (∀ f x, (e f).val.val x = f.val.val (p x : G)) ∧
        ∀ X f,
          e (differentiatedInducedAction (I := I) K.subtype B.subtype σ (c X) f) =
            differentiatedInducedAction (I := I') i' j' (σ.comp jB) X (e f) := by
  intro L D K₀ jB i' j' P P'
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
  obtain ⟨rs, cs, hrs, hcs, hcs_tmul⟩ := exists_real_complex_lieEquiv_openSubgroup I S
  obtain ⟨rp, cp, hrp, hcp, hcp_tmul⟩ := exists_real_complex_lieEquiv_of_localDiffeomorph I' I p hd
  let r := rp.trans rs
  let c := cp.trans cs
  have hdiff (X : GroupLieAlgebra I' G') :
      r X = LieGroups.homLieDifferential (I := I') (J := I) (S.subtype.comp p) X := by
    have hi : ContMDiff I I ∞ (S.subtype : S → G) :=
      contMDiff_subtype_val (U := ⟨(S : Set G), hS.out⟩)
    change rs (rp X) = _
    rw [hrs, hrp, LieGroups.homLieDifferential_comp p S.subtype hd.contMDiff hi]
    rfl
  refine ⟨hL, q, r, c, hq, fun _ ↦ rfl, hdiff, ?_, ?_⟩
  · intro z X
    change cs (cp (z ⊗ₜ[ℝ] X)) = z ⊗ₜ[ℝ] rs (rp X)
    rw [hcp_tmul, hcs_tmul]
  let iS := K.subtype.subgroupComap S
  let σS := σ.comp (S.subtype.subgroupComap B)
  obtain ⟨eS, heS, hLS⟩ := exists_equiv_differentiatedInduction_openSubgroup I B K S σ hBS
  obtain ⟨eK, heK, hLK⟩ := exists_equiv_differentiatedInduction_comp_surjective
    I iS D.subtype σS a ha
  obtain ⟨eP, heP, hLP⟩ := exists_equiv_differentiatedInduction_of_surjective_localDiffeomorph
    I' I p hp hd D K₀ σS
  let jP := (D.comap p).subtype
  let iP := (K₀.comap p).subtype
  let σP := σS.comp (p.subgroupComap D)
  obtain ⟨eA, heA, hLA⟩ := exists_equiv_differentiatedInduction_comp_surjective
    I' iP jP σP qK hqK
  obtain ⟨eB, heB, hLB⟩ := exists_equiv_differentiatedInduction_inducing_comp_surjective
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
  refine ⟨e, ?_, ?_⟩
  · intro f x
    change (eB (eA.symm (eP (eK.symm (eS f))))).val.val x = f.val.val (p x : G)
    rw [heB, ← heA _ x, eA.apply_symm_apply, heP,
      ← heK _ (p x), eK.apply_symm_apply, heS]
  · intro X f
    let Y := cp X
    let dS := differentiatedInducedAction (I := I) iS D.subtype σS
    let d₀ := differentiatedInducedAction (I := I) K₀.subtype D.subtype σS
    let dP := differentiatedInducedAction (I := I') iP jP σP
    let dA := differentiatedInducedAction (I := I') i' jP σP
    have hKinv (w) : eK.symm (dS Y w) = d₀ Y (eK.symm w) := by
      apply eK.injective
      let d₀' := differentiatedInducedAction (I := I) (iS.comp a) D.subtype σS
      change eK (eK.symm (dS Y w)) = eK (d₀' Y (eK.symm w))
      calc
        _ = dS Y w := eK.apply_symm_apply _
        _ = dS Y (eK (eK.symm w)) := congrArg (dS Y) (eK.apply_symm_apply w).symm
        _ = _ := (hLK Y (eK.symm w)).symm
    have hAinv (w) : eA.symm (dP X w) = dA X (eA.symm w) := by
      apply eA.injective
      change eA (eA.symm (dP X w)) = eA (dA X (eA.symm w))
      calc
        _ = dP X w := eA.apply_symm_apply _
        _ = dP X (eA (eA.symm w)) := congrArg (dP X) (eA.apply_symm_apply w).symm
        _ = _ := (hLA X (eA.symm w)).symm
    change eB (eA.symm (eP (eK.symm (eS (differentiatedInducedAction
      (I := I) K.subtype B.subtype σ (cs Y) f))))) = _
    rw [hcs Y, hLS, hKinv]
    have hPE (w) : eP (d₀ Y w) = dP X (eP w) := by
      rw [show Y = _ from hcp X]
      exact hLP X w
    rw [hPE, hAinv]
    exact hLB X _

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

/-- The restriction of the product homomorphism is multiplication of
its restrictions to the coordinate subgroups.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem factorProductSubgroupMap_eq_noncommPiCoprod
    {ι G : Type*} {G' : ι → Type*} [Fintype ι] [DecidableEq ι]
    [Group G] [∀ a, Group (G' a)]
    (S D : Subgroup G) (p : (∀ a, G' a) →* S) (D' : ∀ a, Subgroup (G' a))
    (hD : (D.comap S.subtype).comap p = Subgroup.pi Set.univ D')
    (f : ∀ a, D' a →* D) (hf : Pairwise fun a b ↦ ∀ x y, Commute (f a x) (f b y))
    (h : ∀ a (x : D' a), (f a x : G) = (p (Pi.mulSingle a (x : G' a)) : G)) :
    factorProductSubgroupMap S D p D' hD = MonoidHom.noncommPiCoprod f hf := by
  apply MonoidHom.pi_ext
  intro a x
  rw [MonoidHom.noncommPiCoprod_mulSingle]
  apply Subtype.ext
  rw [factorProductSubgroupMap_coe, h]
  have hpi : MonoidHom.piMap (fun a ↦ (D' a).subtype) (Pi.mulSingle a x) =
      Pi.mulSingle a (x : G' a) := by
    let y : ∀ b, D' b := Pi.mulSingle a x
    funext b
    change (y b : G' b) = Pi.mulSingle a (x : G' a) b
    by_cases hab : b = a
    · subst b
      simp only [y, Pi.mulSingle_eq_same]
    · simp only [y, Pi.mulSingle_eq_of_ne hab, Subgroup.coe_one]
  rw [hpi]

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
    change (x ∈ (B.comap S.subtype).comap p ∧ x ∈ (K.comap S.subtype).comap p) ↔
      x ∈ Subgroup.pi Set.univ M'
    rw [hB, hK]
    constructor
    · intro h i hi
      change x i ∈ M' i
      rw [hM i]
      exact ⟨h.1 i hi, h.2 i hi⟩
    · intro h
      have hi (i : ι) (hi : i ∈ (Set.univ : Set ι)) : x i ∈ B' i ⊓ K' i :=
        hM i ▸ h i hi
      exact ⟨fun i h ↦ (hi i h).1, fun i h ↦ (hi i h).2⟩
  exact ⟨hI, MonoidHom.ext fun _ ↦ Subtype.ext rfl, MonoidHom.ext fun _ ↦ Subtype.ext rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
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
  let qB := factorProductSubgroupEquiv p (B.comap S.subtype) B' hB
  let qK := factorProductSubgroupEquiv p (K.comap S.subtype) K' hK
  exact exists_equiv_differentiatedInduction_openSubgroup_pullback I I' B K S hBS σ p hp hd
    qB.toMonoidHom qB.surjective qK.toMonoidHom qK.surjective

end Langlands.RealCoveringGroups
