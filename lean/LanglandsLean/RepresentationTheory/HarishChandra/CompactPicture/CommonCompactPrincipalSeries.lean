import LanglandsLean.RepresentationTheory.HarishChandra.Induction.SphericalInducingNormalization
import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.VectorGroupHom
import TauCeti.Geometry.Lie.AutomaticSmoothness
import Mathlib.Tactic

/-! # A common compact realization of the normalized principal series -/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

/-- The additive structure inherited by a subrepresentation of a restricted
coinduced representation. -/
@[instance_reducible] def compactCoinducedAddCommGroup
    {B G K V : Type*} [Monoid B] [Monoid G] [Monoid K]
    [AddCommGroup V] [Module ℂ V] (i : K →* G) (χ : B →* G)
    (σ : Representation ℂ B V)
    (S : Subrepresentation ((Representation.coind χ σ).comp i)) :
    AddCommGroup S.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) (M := Representation.coindV χ σ) S.toSubmodule

/-- An inducing logarithm vanishes on the compact Borel intersection when
that intersection has exponent two.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem logarithm_compact_restriction_eq_one
    {G A : Type*} [Group G] [AddCommGroup A] [Module ℝ A]
    (B K M : Subgroup G) (hM : M = B ⊓ K) (hsq : ∀ x : M, x ^ 2 = 1)
    (logA : B →* Multiplicative A) : logA.comp (K.subtype.subgroupComap B) = 1 := by
  refine MonoidHom.ext fun x ↦ vectorGroupHom_eq_one_of_sq_eq_one
    (logA.comp (K.subtype.subgroupComap B)) (x := x) ?_
  exact Subtype.ext (Subtype.ext (congrArg (fun t : M ↦ (t : G))
    (hsq ⟨(x : K), hM.ge ⟨x.property, (x : K).property⟩⟩)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- Every normalized principal series with the given discrete Cartan factor restricts to the
same actual compact coinduced space. Both literal pointwise formulas are
retained, uniformly in every complex inducing parameter.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem exists_common_compact_principalSeries_of_discrete_cartan
    {EG EB EK G A M V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (B K : Subgroup G)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (δ : Representation ℂ M V) (μ : Representation ℂ K V)
    (hlogM : logA.comp (K.subtype.subgroupComap B) = 1)
    (hres : δ.comp (m.comp (K.subtype.subgroupComap B)) =
      μ.comp (B.comap K.subtype).subtype)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (roots : Finset (A →ₗ[ℝ] ℝ)) :
    let C := B.comap K.subtype
    let Q := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, EK)
      (MonoidHom.id K) C.subtype (μ.comp C.subtype)
    ∀ ν : A →ₗ[ℝ] ℂ,
      let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
        δ roots ν
      let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
      ∃ e : Representation.Equiv P.toRepresentation Q.toRepresentation,
        (∀ f u, (e f).val.val u = f.val.val (u : G)) ∧
        ∀ F g, (e.symm F).val.val g =
          Complex.exp ((ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp
            (∑ α ∈ roots, α)) (logA (b g)).toAdd) • δ (m (b g)) (F.val.val (k g)) := by
  classical
  dsimp only
  intro ν
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let C := B.comap K.subtype
  let j := K.subtype.subgroupComap B
  let σ := normalizedInducingRepresentation m logA δ roots ν
  let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ roots ν
  let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
  let U := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, EK)
    (MonoidHom.id K) C.subtype (σ.comp j)
  let Q := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, EK)
    (MonoidHom.id K) C.subtype (μ.comp C.subtype)
  have hσres : σ.comp j = μ.comp C.subtype :=
    (normalizedInducingRepresentation_comp m logA δ roots ν j hlogM).trans hres
  have hi : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (K.subtype : K → G) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom K.subtype continuous_subtype_val
  have hσ (v : V) : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, V) ∞ (fun y : B ↦ σ y v) :=
    contMDiff_normalizedInducingRepresentation 𝓘(ℝ, EB)
      m logA δ roots ν hm hlog v
  obtain ⟨eK, heK⟩ := exists_equiv_smoothFiniteCoinduced_restriction
    𝓘(ℝ, EG) B K 𝓘(ℝ, EB) 𝓘(ℝ, EK) σ hi b k hBK hb hk
      (contMDiff_finiteRepresentation_action σ hσ)
  obtain ⟨eC, heC, _⟩ := exists_equiv_differentiatedInduction_of_equal_inducing
    𝓘(ℝ, EK) (MonoidHom.id K) C.subtype (σ.comp j)
      (μ.comp C.subtype) hσres
  let e : Representation.Equiv P.toRepresentation Q.toRepresentation := eK.trans eC
  have he (f : P.toSubmodule) (u : K) : (e f).val.val u = f.val.val (u : G) := by
    change (eC (eK f)).val.val u = f.val.val (u : G)
    rw [heC, heK]
  refine ⟨e, he, ?_⟩
  intro F g
  let f := e.symm F
  have hf (u : K) : f.val.val (u : G) = F.val.val u := by
    have h := he f u
    rw [show e f = F from e.apply_symm_apply F] at h
    exact h.symm
  calc
    f.val.val g = σ (b g) (f.val.val (k g : G)) := by
      calc
        f.val.val g = f.val.val ((b g : G) * (k g : G)) :=
          congrArg (fun x : G ↦ f.val.val x) (hBK g).symm
        _ = σ (b g) (f.val.val (k g : G)) :=
          f.val.property (b g) (k g : G)
    _ = _ := by
      rw [hf]
      rfl

end Langlands.RealCoveringGroups
