import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalInducingNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPseudosphericalRankOneIntegral
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-!
# The normalized real rank-one integral on the original principal series

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The literal compact restriction equivalences transport the normalized
integral to the original normalized principal series, retaining its
inducing representation and original function spaces. This constructs
the compact intertwiner and proves its normalization. Intertwining the
full Lie algebra is a separate assertion.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- At every positive real parameter the normalized compact rank-one integral acts between
the original normalized principal series and is the identity on its compact extension.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem exists_original_normalized_real_rankOne_compact_integral
    {EG EB EK G A M W : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W] [CompleteSpace W]
    (B K : Subgroup G)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (δ : Representation ℂ M W) (μ₀ : Representation ℂ K W)
    (hlogM : logA.comp (K.subtype.subgroupComap B) = 1)
    (hres : δ.comp (m.comp (K.subtype.subgroupComap B)) =
      μ₀.comp (B.comap K.subtype).subtype)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (roots : Finset (A →ₗ[ℝ] ℝ))
    (r : ℝ → K) (hr : Continuous r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t) (hπ : r Real.pi ∈ B.comap K.subtype)
    (hconj : ∀ x : B.comap K.subtype,
      (∀ t : ℝ, r t * (x : K) = (x : K) * r t) ∨
      (∀ t : ℝ, r t * (x : K) = (x : K) * r (-t)))
    {κ s : ℝ} (hs : 0 < s) (hκ : |κ| < 1)
    (hweights : ∀ v : W, ∃ v₁ v₂ : W, v = v₁ + v₂ ∧
      (∀ t : ℝ, μ₀ (r t) v₁ =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • v₁) ∧
      ∀ t : ℝ, μ₀ (r t) v₂ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • v₂)
    (ν η : A →ₗ[ℝ] ℂ) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ roots η
    ∃ T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
        (centeredSineKernelMoment s κ)⁻¹ • μ₀ (r (-(Real.pi / 2)))
          (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
            f.val.val ((r t * u : K) : G))) ∧
      ∀ (f : P.toSubmodule) (g : Q.toSubmodule) (v : W),
        (∀ u : K, f.val.val (u : G) = μ₀ u v) →
        (∀ u : K, g.val.val (u : G) = μ₀ u v) → T f = g := by
  intro P Q
  classical
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let C := B.comap K.subtype
  let U := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, EK) (MonoidHom.id K)
    C.subtype (μ₀.comp C.subtype)
  have he (ξ : A →ₗ[ℝ] ℂ) :
      let R := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ roots ξ
      ∃ e : Representation.Equiv R.toRepresentation U.toRepresentation,
        ∀ (f : R.toSubmodule) (u : K), (e f).val.val u = f.val.val (u : G) := by
    intro R
    let j := K.subtype.subgroupComap B
    let σ := normalizedInducingRepresentation m logA δ roots ξ
    have hσres : σ.comp j = μ₀.comp C.subtype :=
      (normalizedInducingRepresentation_comp m logA δ roots ξ j hlogM).trans hres
    have hi : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (K.subtype : K → G) :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom K.subtype continuous_subtype_val
    have hσ (v : W) : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, W) ∞ (fun y : B ↦ σ y v) :=
      contMDiff_normalizedInducingRepresentation 𝓘(ℝ, EB) m logA δ roots ξ hm hlog v
    obtain ⟨eK, heK⟩ := exists_equiv_smoothFiniteCoinduced_restriction
      𝓘(ℝ, EG) B K 𝓘(ℝ, EB) 𝓘(ℝ, EK) σ hi b k hBK hb hk
        (contMDiff_finiteRepresentation_action σ hσ)
    obtain ⟨eC, heC, _⟩ := exists_equiv_differentiatedInduction_of_equal_inducing
      𝓘(ℝ, EK) (MonoidHom.id K) C.subtype (σ.comp j) (μ₀.comp C.subtype) hσres
    refine ⟨eK.trans eC, ?_⟩
    intro f u
    change (eC (eK f)).val.val u = f.val.val (u : G)
    rw [heC, heK]
  obtain ⟨eν, heν⟩ := he ν
  obtain ⟨eη, heη⟩ := he η
  obtain ⟨T₀, hT₀, hTμ⟩ := exists_normalized_real_pseudospherical_rankOne_integral
    𝓘(ℝ, EK) C r hr h0 hadd hπ hconj μ₀ hs hκ hweights
  let T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation :=
    (eη.symm.toIntertwiningMap.comp T₀).comp eν.toIntertwiningMap
  have hinv (f : U.toSubmodule) (u : K) :
      (eη.symm f).val.val (u : G) = f.val.val u := by
    have h := heη (eη.symm f) u
    rw [eη.apply_symm_apply] at h
    exact h.symm
  refine ⟨T, ?_, ?_⟩
  · intro f u
    change (eη.symm (T₀ (eν f))).val.val (u : G) = _
    rw [hinv, hT₀]
    simp only [heν]
  · intro f g v hf hg
    have hν (u : K) : (eν f).val.val u = μ₀ u v := (heν f u).trans (hf u)
    have hg' : eν f = eη g := by
      apply Subtype.ext
      apply Subtype.ext
      funext u
      exact (hν u).trans (((heη g u).trans (hg u)).symm)
    change eη.symm (T₀ (eν f)) = g
    rw [hTμ (eν f) v hν, hg', eη.symm_apply_apply]

end Langlands.RealCoveringGroups
