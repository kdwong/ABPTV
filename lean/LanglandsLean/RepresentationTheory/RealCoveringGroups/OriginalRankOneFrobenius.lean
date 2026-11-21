import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactRestrictionAlong
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries

/-!
# Original Frobenius representatives for compact Cartan maps

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
Every Cartan map has a representative in the actual normalized principal series,
with the literal compact orbit formula and evaluation at the identity.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Every compact Cartan map has a literal original principal-series representative.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem exists_normalizedPrincipalSeries_frobenius_representative
    {EG EB EK G A M U W : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [ChartedSpace EG G]
    [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (B K : Subgroup G)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [ChartedSpace EB B]
    [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [ChartedSpace EK K]
    [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ K.subtype)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (δ : Representation ℂ M W) (μ₀ : Representation ℂ K W)
    (hlogM : logA.comp (K.subtype.subgroupComap B) = 1)
    (hres : δ.comp (m.comp (K.subtype.subgroupComap B)) =
      μ₀.comp (B.comap K.subtype).subtype)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (τ : Representation ℂ K U)
    (hτ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) inferInstance τ)
    (Φ : Representation.IntertwiningMap (τ.comp (B.comap K.subtype).subtype)
      (μ₀.comp (B.comap K.subtype).subtype)) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ roots ν
    ∃ F : Representation.IntertwiningMap τ P.toRepresentation,
      (∀ v (u : K), (F v).val.val (u : G) = Φ (τ u v)) ∧
      ∀ v, (F v).val.val 1 = Φ v := by
  intro P
  let C := B.comap K.subtype
  let j : C →* B := K.subtype.subgroupComap B
  let σ := normalizedInducingRepresentation m logA δ roots ν
  have hσres : σ.comp j = μ₀.comp C.subtype :=
    (normalizedInducingRepresentation_comp m logA δ roots ν j hlogM).trans hres
  have hσ (w : W) : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, W) ∞ (fun x : B ↦ σ x w) :=
    contMDiff_normalizedInducingRepresentation 𝓘(ℝ, EB) m logA δ roots ν hm hlog w
  have hC (x : B) (u : K) (hx : (x : G) = (u : G)) : ∃ c : C, j c = x ∧ c.val = u :=
    ⟨⟨u, show (u : G) ∈ B from hx ▸ x.property⟩, Subtype.ext hx.symm, rfl⟩
  obtain ⟨e, he⟩ := exists_equiv_smoothCompactRestrictionAlong
    B.subtype K.subtype C.subtype j σ (fun _ ↦ rfl) hC hK b k hBK hb hk
      (contMDiff_finiteRepresentation_action σ hσ)
  let c : Representation.IntertwiningMap (τ.comp C.subtype) (σ.comp j) :=
    ⟨Φ.toLinearMap, fun x ↦ by rw [hσres]; exact Φ.isIntertwining' x⟩
  obtain ⟨F, horbit, h₁⟩ := exists_inducedCompactOrbit_of_restriction_equiv
    B.subtype K.subtype C.subtype j σ τ hτ c e he
  exact ⟨F, horbit, h₁⟩

end Langlands.RealCoveringGroups
