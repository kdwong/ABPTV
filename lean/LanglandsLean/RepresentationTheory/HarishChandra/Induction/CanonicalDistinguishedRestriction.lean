import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducedActionReparametrization
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.OpenSubgroupLieEquivalence
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ScalarDistinguishedRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.DistinguishedRestrictionUnitarity

/-!
# Distinguished restriction to the canonical spherical series

The actual normalized principal-series restriction is combined with the
canonical target's distinguished constituent and comparison of every
original simple quotient representative. The compact map is the actual
intersection interchange and the complex Lie map is the inverse of the
complexified real inclusion differential.

`Multiplicative A` writes the additive split logarithm multiplicatively.
-/

noncomputable section

open scoped Manifold ContDiff LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

/-!
## The canonical spherical principal series on an open subgroup

The two compact intersections are identified by their original ambient
points. Restricting the original finite Cartan projection gives the actual
finite Cartan in the open subgroup. The resulting principal series is the
literal normalized principal series for these subgroups, with its own
differentiated right-translation action.

`Multiplicative A` expresses the additive split logarithm as a homomorphism
of multiplicatively written groups.
-/

section

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The actual compact intersection and restricted finite Cartan projection
identify the previous spherical induced space with the literal normalized
principal series of the open subgroup. The original functions, parameter,
half-sum, and differentiated action of that subgroup are preserved.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_equiv_canonicalComponentPrincipalSeries
    {E H G A V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (B K M S : Subgroup G) [Fact (IsOpen (S : Set G))]
    (m : B →* M) (logA : B →* Multiplicative A)
    (hmS : ∀ b : B, (b : G) ∈ S → (m b : G) ∈ S)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let D := B.comap S.subtype
    let L := S.comap K.subtype
    let K₀ := K.comap S.subtype
    let M₀ := M.comap S.subtype
    let i := K.subtype.subgroupComap S
    let j := S.subtype.subgroupComap B
    let σ₀ := normalizedInducingRepresentation (m.comp j) (logA.comp j)
      (Representation.trivial ℂ M V) positiveRoots ν
    let F₀ := smoothFiniteCoinducedSubrepresentation I i D.subtype σ₀
    let : AddCommGroup F₀.toSubmodule := Submodule.addCommGroup (R := ℂ) F₀.toSubmodule
    ∃ (eK : L ≃* K₀) (m₀ : D →* M₀),
      (∀ l : L, ((eK l : K₀) : S) = i l) ∧
      (∀ d : D, (((m₀ d : M₀) : S) : G) = (m (j d) : G)) ∧
      let P₀ := normalizedPrincipalSeries I D K₀ m₀ (logA.comp j)
        (Representation.trivial ℂ M₀ V) positiveRoots ν
      let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
      ∃ e : Representation.Equiv F₀.toRepresentation (P₀.toRepresentation.comp eK.toMonoidHom),
        (∀ f s, (e f).val.val s = f.val.val s) ∧
        ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I S) f,
          e (differentiatedInducedAction (I := I) i D.subtype σ₀ X f) =
            normalizedPrincipalSeriesLieAction I D K₀ m₀ (logA.comp j)
              (Representation.trivial ℂ M₀ V) positiveRoots ν X (e f) := by
  dsimp only
  let D := B.comap S.subtype
  let L := S.comap K.subtype
  let K₀ := K.comap S.subtype
  let M₀ := M.comap S.subtype
  let i := K.subtype.subgroupComap S
  let j := S.subtype.subgroupComap B
  let eK : L ≃* K₀ :=
    { toFun := fun l ↦ ⟨⟨l.val.val, l.property⟩, l.val.property⟩
      invFun := fun k ↦ ⟨⟨k.val.val, k.property⟩, k.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let m₀ : D →* M₀ :=
    { toFun := fun d ↦
        ⟨⟨(m (j d) : G), hmS (j d) d.val.property⟩, (m (j d)).property⟩
      map_one' := by
        apply Subtype.ext
        apply Subtype.ext
        simp
      map_mul' := fun x y ↦ by
        apply Subtype.ext
        apply Subtype.ext
        simp }
  refine ⟨eK, m₀, (fun _ ↦ rfl), (fun _ ↦ rfl), ?_⟩
  have h := exists_equiv_differentiatedInduction_comp_surjective I K₀.subtype D.subtype
    (normalizedInducingRepresentation m₀ (logA.comp j)
      (Representation.trivial ℂ M₀ V) positiveRoots ν) eK.toMonoidHom eK.surjective
  exact h

end

/-!
## The original restriction with its canonical spherical target

The established original-function restriction is composed with the actual
compact-intersection isomorphism. Its target is the literal normalized
spherical principal series on the ambient identity component. Both the real
inclusion differential and its complexification are retained explicitly.

`Multiplicative A` writes the additive split logarithm multiplicatively.
-/

section

open Topology

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The established distinguished restriction has the literal normalized
spherical principal series on the actual identity component as target.
The compact intersection and finite Cartan are subgroups of that component,
and the infinitesimal comparison uses its own real inclusion differential.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_canonicalPrincipalSeriesRestriction_of_distinguished
    {EG EK G A : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [AddCommGroup A] [Module ℝ A]
    (B K M : Subgroup G)
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [ChartedSpace EK K]
    (m : B →* M) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M ℂ) (μ : Representation ℂ K ℂ)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (hmS : ∀ b : B, (b : G) ∈ Subgroup.connectedComponentOfOne G →
      (m b : G) ∈ Subgroup.connectedComponentOfOne G)
    (h : HasSphericalDistinguishedPrincipalSeriesRestriction (EG := EG) (EK := EK)
      B K M m logA δ μ positiveRoots ν) :
    let I := 𝓘(ℝ, EG)
    let S := Subgroup.connectedComponentOfOne G
    let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace EG G
    let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
    let D := B.comap S.subtype
    let L := S.comap K.subtype
    let K₀ := K.comap S.subtype
    let M₀ := M.comap S.subtype
    let j := S.subtype.subgroupComap B
    let P := normalizedPrincipalSeries I B K m logA δ positiveRoots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    ∃ (eK : L ≃* K₀) (m₀ : D →* M₀)
      (r : GroupLieAlgebra I S ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
      (c : (ℂ ⊗[ℝ] GroupLieAlgebra I S) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] GroupLieAlgebra I G)),
      (∀ l : L, (((eK l : K₀) : S) : G) = ((l : K) : G)) ∧
      (∀ d : D, (((m₀ d : M₀) : S) : G) = (m (j d) : G)) ∧
      (∀ X, r X = LieGroups.homLieDifferential (I := I) (J := I) S.subtype X) ∧
      (∀ X, c X = TensorProduct.map LinearMap.id
        (LieGroups.homLieDifferential (I := I) (J := I) S.subtype).toLinearMap X) ∧
      (∀ z X, c (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] r X) ∧
      let P₀ := normalizedPrincipalSeries I D K₀ m₀ (logA.comp j)
        (Representation.trivial ℂ M₀ ℂ) positiveRoots ν
      let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
      ∃ e : Representation.Equiv (P.toRepresentation.comp L.subtype)
          (P₀.toRepresentation.comp eK.toMonoidHom),
        (∀ f s, (e f).val.val s = f.val.val (s : G)) ∧
        ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I S) f,
          e (normalizedPrincipalSeriesLieAction I B K m logA δ positiveRoots ν (c X) f) =
            normalizedPrincipalSeriesLieAction I D K₀ m₀ (logA.comp j)
              (Representation.trivial ℂ M₀ ℂ) positiveRoots ν X (e f) := by
  dsimp only
  let I := 𝓘(ℝ, EG)
  let S := Subgroup.connectedComponentOfOne G
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace EG G
  let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
  let L := S.comap K.subtype
  let : Fact (IsOpen (L : Set K)) :=
    ⟨isOpen_connectedComponent.preimage continuous_subtype_val⟩
  let D := B.comap S.subtype
  let i := K.subtype.subgroupComap S
  let j := S.subtype.subgroupComap B
  let σ₀ := normalizedInducingRepresentation (m.comp j) (logA.comp j)
    (Representation.trivial ℂ M ℂ) positiveRoots ν
  let d := normalizedPrincipalSeriesLieAction I B K m logA δ positiveRoots ν
  obtain ⟨eLie, heLie, e, he, hLie, _⟩ := h
  obtain ⟨eK, m₀, heK, hm₀, e₀, he₀, hLie₀⟩ :=
    exists_equiv_canonicalComponentPrincipalSeries I B K M S m logA hmS positiveRoots ν
      (V := ℂ)
  obtain ⟨r, c, hr, hc, htmul⟩ := exists_real_complex_lieEquiv_openSubgroup I S
  refine ⟨eK, m₀, r, c, ?_, hm₀, hr, hc, htmul, e.trans e₀, ?_, ?_⟩
  · intro l
    exact congrArg Subtype.val (heK l)
  · intro f s
    exact (he₀ (e f) s).trans (he f s)
  · intro X f
    have hX : eLie.symm (c X) = X := by
      apply eLie.injective
      change eLie (eLie.symm (c X)) = eLie X
      rw [eLie.apply_symm_apply]
      exact (hc X).trans (heLie X).symm
    have heX := hLie (c X) f
    change e (d (c X) f) =
      differentiatedInducedAction (I := I) i D.subtype σ₀ (eLie.symm (c X)) (e f) at heX
    rw [hX] at heX
    exact (congrArg e₀ heX).trans (hLie₀ X (e f))

end

open Topology

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The actual original restriction has the canonical spherical principal
series and its nonvacuous distinguished constituent as target. Every pair
of original prescribed-type and canonical spherical quotient representatives
is explicitly identified through the actual compact and Lie maps.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_canonicalDistinguishedRestriction_of_distinguished
    {EG EK G A : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [AddCommGroup A] [Module ℝ A]
    (B K M : Subgroup G) [CompactSpace K]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M ℂ) (μ : Representation ℂ K ℂ)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (hmS : ∀ b : B, (b : G) ∈ Subgroup.connectedComponentOfOne G →
      (m b : G) ∈ Subgroup.connectedComponentOfOne G)
    (hμ₀ : ∀ l : (Subgroup.connectedComponentOfOne G).comap K.subtype, μ (l : K) = 1)
    (h : HasSphericalDistinguishedPrincipalSeriesRestriction (EG := EG) (EK := EK)
      B K M m logA δ μ positiveRoots ν) :
    let I := 𝓘(ℝ, EG)
    let S := Subgroup.connectedComponentOfOne G
    let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace EG G
    let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
    let D := B.comap S.subtype
    let L := S.comap K.subtype
    let K₀ := K.comap S.subtype
    let M₀ := M.comap S.subtype
    let j := S.subtype.subgroupComap B
    let P := normalizedPrincipalSeries I B K m logA δ positiveRoots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let d := normalizedPrincipalSeriesLieAction I B K m logA δ positiveRoots ν
    ∃ (eK : L ≃* K₀) (m₀ : D →* M₀)
      (r : GroupLieAlgebra I S ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
      (c : (ℂ ⊗[ℝ] GroupLieAlgebra I S) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] GroupLieAlgebra I G)),
      (∀ l : L, (((eK l : K₀) : S) : G) = ((l : K) : G)) ∧
      (∀ y : D, (((m₀ y : M₀) : S) : G) = (m (j y) : G)) ∧
      (∀ X, r X = LieGroups.homLieDifferential (I := I) (J := I) S.subtype X) ∧
      (∀ X, c X = TensorProduct.map LinearMap.id
        (LieGroups.homLieDifferential (I := I) (J := I) S.subtype).toLinearMap X) ∧
      (∀ z X, c (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] r X) ∧
      let P₀ := normalizedPrincipalSeries I D K₀ m₀ (logA.comp j)
        (Representation.trivial ℂ M₀ ℂ) positiveRoots ν
      let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
      let d₀ := normalizedPrincipalSeriesLieAction I D K₀ m₀ (logA.comp j)
        (Representation.trivial ℂ M₀ ℂ) positiveRoots ν
      ∃ e : Representation.Equiv (P.toRepresentation.comp L.subtype)
          (P₀.toRepresentation.comp eK.toMonoidHom),
        (∀ f s, (e f).val.val s = f.val.val (s : G)) ∧
        (∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I S) f, e (d (c X) f) = d₀ X (e f)) ∧
        HasDistinguishedJointTypeSubquotient
          (Representation.trivial ℂ K₀ ℂ) P₀.toRepresentation d₀ ∧
        HasDistinguishedSubquotientRestrictionComparison P.toRepresentation d L
          P₀.toRepresentation d₀ eK.toMonoidHom c.symm.toLieHom μ ∧
        (IsUnitarizableDistinguishedConstituent P.toRepresentation d μ ↔
          IsUnitarizableDistinguishedConstituent P₀.toRepresentation d₀
            (Representation.trivial ℂ K₀ ℂ)) := by
  dsimp only
  let I := 𝓘(ℝ, EG)
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, EK) ∞
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace EG G
  let S := Subgroup.connectedComponentOfOne G
  let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
  let L := S.comap K.subtype
  have hLopen : IsOpen (L : Set K) :=
    isOpen_connectedComponent.preimage continuous_subtype_val
  let : Fact (IsOpen (L : Set K)) := ⟨hLopen⟩
  have hLclosed : IsClosed (L : Set K) :=
    isClosed_connectedComponent.preimage continuous_subtype_val
  let : CompactSpace L := isCompact_iff_compactSpace.mp hLclosed.isCompact
  let : S.Normal := connectedComponentOfOne_normal G
  let : L.Normal := inferInstance
  let : Finite (K ⧸ L) := Subgroup.quotient_finite_of_isOpen L hLopen
  let : L.FiniteIndex := ⟨Subgroup.index_ne_zero_of_finite⟩
  let D := B.comap S.subtype
  let K₀ := K.comap S.subtype
  let M₀ := M.comap S.subtype
  let j := S.subtype.subgroupComap B
  let P := normalizedPrincipalSeries I B K m logA δ positiveRoots ν
  let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
  let d := normalizedPrincipalSeriesLieAction I B K m logA δ positiveRoots ν
  obtain ⟨eK, m₀, r, c, heK, hm₀, hr, hc, htmul, e, he, hLie⟩ :=
    exists_canonicalPrincipalSeriesRestriction_of_distinguished B K M m logA δ μ
      positiveRoots ν hmS h
  obtain ⟨_, _, eOld, _, _, hprops, hπOld, hdimOld, _⟩ := h
  have hρ := hπOld.of_injective eOld.toIntertwiningMap eOld.injective
  have hdimρ := (finrank_invariants_of_equiv eOld).trans hdimOld
  let P₀ := normalizedPrincipalSeries I D K₀ m₀ (logA.comp j)
    (Representation.trivial ℂ M₀ ℂ) positiveRoots ν
  let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
  let d₀ := normalizedPrincipalSeriesLieAction I D K₀ m₀ (logA.comp j)
    (Representation.trivial ℂ M₀ ℂ) positiveRoots ν
  have hπ := hρ.of_surjective e.toIntertwiningMap e.surjective
  have hdimπ := (finrank_invariants_of_equiv e).symm.trans hdimρ
  have hD := hasDistinguishedJointTypeSubquotient_trivial_of_surjective_comp
    P₀.toRepresentation d₀ eK.toMonoidHom eK.surjective hπ hdimπ
  let adj (u : K) (Z : ℂ ⊗[ℝ] GroupLieAlgebra I G) :=
    TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
      (LieGroups.lieAdjoint (I := I) (u : G)).toLinearMap Z
  have hcov (u : K) (Z : ℂ ⊗[ℝ] GroupLieAlgebra I G) (v : P.toSubmodule) :
      P.toRepresentation u (d Z v) = d (adj u Z) (P.toRepresentation u v) :=
    differentiatedInducedAction_covariant K.subtype B.subtype
      (normalizedInducingRepresentation m logA δ positiveRoots ν) u Z v
  have hμL (u : L) (v : ℂ) : μ (u : K) v = v := by
    rw [hμ₀ u, Module.End.one_apply]
  have hLie' (Z : ℂ ⊗[ℝ] GroupLieAlgebra I G) (v : P.toSubmodule) :
      e (d Z v) = d₀ (c.symm Z) (e v) := by
    simpa only [c.apply_symm_apply] using hLie (c.symm Z) v
  have hcomp := hasDistinguishedSubquotientRestrictionComparison_of_surjective_restriction_equiv
    (I := 𝓘(ℝ, EK)) P.toRepresentation d L P₀.toRepresentation d₀
    eK.toMonoidHom c.symm.toLieHom μ eK.surjective c.symm.surjective
    adj hcov e hLie' hρ hdimρ hμL
  have hDsource : HasDistinguishedJointTypeSubquotient μ P.toRepresentation d := hprops.2.2
  have hU := isUnitarizableDistinguishedConstituent_iff_of_real_restriction_comparison
    P.toRepresentation d L P₀.toRepresentation d₀ μ eK.toMonoidHom eK.surjective
    r c htmul (fun u : K ↦ (LieGroups.lieAdjoint (I := I) (u : G)).toLinearMap)
    hcov hDsource hD hcomp
  exact ⟨eK, m₀, r, c, heK, hm₀, hr, hc, htmul, e, he, hLie, hD, hcomp, hU⟩

end Langlands.RealCoveringGroups
