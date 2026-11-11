import LanglandsLean.RepresentationTheory.RealCoveringGroups.InducedActionReparametrization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieEquivalence

/-!
# The canonical spherical principal series on an open subgroup

The two compact intersections are identified by their original ambient
points. Restricting the original finite Cartan projection gives the actual
finite Cartan in the open subgroup. The resulting principal series is the
literal normalized principal series for these subgroups, with its own
differentiated right-translation action.

`Multiplicative A` expresses the additive split logarithm as a homomorphism
of multiplicatively written groups.
-/

noncomputable section

open scoped Manifold ContDiff LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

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

end Langlands.RealCoveringGroups
