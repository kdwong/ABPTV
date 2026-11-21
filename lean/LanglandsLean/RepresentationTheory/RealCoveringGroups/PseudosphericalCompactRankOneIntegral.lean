import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCompactPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactLieAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactRankOneIntegral
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalWeylInvariance

/-!
# The compact rank-one integral for genuine pseudospherical types

The normalized integral on the original compact coinduction acts by a
nonzero scalar on the pseudospherical compact type.

Home node: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

section NormalizedFamily

open LieAlgebra LieModule Matrix
open scoped ContDiff Manifold BigOperators Classical

variable {EG HG G E : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B M : Subgroup G}
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}

local notation "K̃[" c "," t "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)

variable {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]] [CompactSpace K̃[C, θ]]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
  {γ : a.root → ℝ → K̃[C, θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
  (f : a.root → RealCoveringGroup.RealSL 2 →* G)
  (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
  (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))

include hR f hf hdf

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5200000 in
/-- The lifted normalized rotation has a Cartan endpoint, is preserved
or reversed by the Cartan elements, and has period dividing four pi.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem original_pseudospherical_rankOne_rotation_data
    [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (α : a.root) :
    let M₀ := (C.preimage B).comap (K̃[C, θ]).subtype
    γ α Real.pi ∈ M₀ ∧
      (∀ x : M₀,
        (∀ t : ℝ, γ α t * (x : K̃[C, θ]) = (x : K̃[C, θ]) * γ α t) ∨
        (∀ t : ℝ, γ α t * (x : K̃[C, θ]) = (x : K̃[C, θ]) * γ α (-t))) ∧
      γ α (4 * Real.pi) = 1 ∧
      (γ α (2 * Real.pi) = 1 ∨
        γ α (2 * Real.pi) = (preimageCover C (cartanFixedSubgroup θ)).z) := by
  classical
  intro M₀
  let Q := preimageCover C (cartanFixedSubgroup θ)
  let r := γ α
  have hr := (hR.2.2.2.2.2 α).2.1
  have hrmul (s t : ℝ) : r (s + t) = r s * r t := hr.2.2.1 s t
  have hM (x : K̃[C, θ]) : x ∈ M₀ ↔ (x : E) ∈ C.preimage M := by
    change C.proj (x : E) ∈ B ↔ C.proj (x : E) ∈ M
    rw [hR.2.1, compactCartanIntersection_eq]
    exact ⟨fun hx ↦ ⟨hx, x.property⟩, fun hx ↦ hx.1⟩
  have hπ : r Real.pi ∈ M₀ := (hM _).mpr (hR.2.2.2.2.2 α).2.2
  have hconj (x : M₀) :
      (∀ t : ℝ, r t * (x : K̃[C, θ]) = (x : K̃[C, θ]) * r t) ∨
      (∀ t : ℝ, r t * (x : K̃[C, θ]) = (x : K̃[C, θ]) * r (-t)) := by
    let y : C.preimage M := ⟨((x : K̃[C, θ]) : E), (hM _).mp x.property⟩
    rcases normalizedRootRotation_conj_eq_or_reverse hR hp hi ha hAcomm y α with he | he
    · left
      intro t
      apply Subtype.ext
      exact ((mul_inv_eq_iff_eq_mul).mp (he t)).symm
    · right
      intro t
      apply Subtype.ext
      have ht := (mul_inv_eq_iff_eq_mul).mp (he (-t))
      change (γ α t : E) * (y : E) = (y : E) * (γ α (-t) : E)
      simpa only [neg_neg] using ht.symm
  have h2 : r (2 * Real.pi) = 1 ∨ r (2 * Real.pi) = Q.z := by
    have hr₂ : r (2 * Real.pi) = r Real.pi ^ 2 := by
      rw [show 2 * Real.pi = Real.pi + Real.pi by ring, hrmul, pow_two]
    have hs := prescribedRootElements_sq_eq_one_or_kernel hR α (f α) (hf α) (hdf α)
    rw [hr₂]
    rcases hs with h | h
    · exact Or.inl (Subtype.ext (congrArg (fun x : C.preimage M ↦ (x : E)) h))
    · exact Or.inr (Subtype.ext (congrArg (fun x : C.preimage M ↦ (x : E)) h))
  have h4 : r (4 * Real.pi) = 1 := by
    rw [show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, hrmul]
    rcases h2 with h | h
    · rw [h, one_mul]
    · rw [h, Q.z_mul_z]
  exact ⟨hπ, hconj, h4, h2⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5200000 in
/-- The compact simple-root integral for the original genuine inducing type
is nonzero on its pseudospherical compact extension.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem exists_original_pseudospherical_compact_rankOne_intertwiner
    [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V] [CompleteSpace V]
    (μ : Representation ℂ K̃[C, θ] V)
    (hμ : IsSmoothFiniteRepresentation (I := IK) (inferInstance : Module.Finite ℂ V) μ)
    (hlevel : HasRepresentationLevelAtMost inferInstance μ hμ (compactRootVectors hR) (1 / 2))
    (hgen : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ)
    (α : a.root) (n : ℕ) :
    let M₀ := (C.preimage B).comap (K̃[C, θ]).subtype
    let P := smoothFiniteCoinducedSubrepresentation IK (MonoidHom.id K̃[C, θ])
      M₀.subtype (μ.comp M₀.subtype)
    ∃ (T : Representation.IntertwiningMap P.toRepresentation P.toRepresentation) (c : ℂ),
      c ≠ 0 ∧
      (∀ (v : P.toSubmodule) (k : K̃[C, θ]),
        (T v).val.val k = μ (γ α (-(Real.pi / 2)))
          (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) • v.val.val (γ α t * k))) ∧
      ∀ (v : P.toSubmodule) (w : V),
        (∀ k : K̃[C, θ], v.val.val k = μ k w) → T v = c • v := by
  classical
  intro M₀ P
  let r := γ α
  have hr := (hR.2.2.2.2.2 α).2.1
  obtain ⟨hπ, hconj, h4, h2⟩ :=
    original_pseudospherical_rankOne_rotation_data hR f hf hdf hp hi ha hAcomm α
  have hg : r (2 * Real.pi) = 1 ∨ ∀ v : V, μ (r (2 * Real.pi)) v = -v := by
    rcases h2 with h | h
    · exact Or.inl h
    · right
      intro v
      change μ (γ α (2 * Real.pi)) v = -v
      rw [h]
      exact hgen v
  exact exists_reflected_compact_evenSineKernel_intertwiner_nonzero_on_pseudospherical_type
    IK M₀ r hr.1 hr.2.1 hr.2.2.1 hπ hconj (μ.comp M₀.subtype) μ rfl hμ h4
    (hlevel.2 α) hg n

end NormalizedFamily

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4100000 in
/-- The compact rank-one integral defines an operator between two normalized
principal series with the same discrete inducing type. Its nonzero scalar
on the pseudospherical compact type is preserved by literal restriction.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem exists_pseudospherical_principalSeries_compact_kernel
    {EG EB EK G A M V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V] [CompleteSpace V]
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
    (roots : Finset (A →ₗ[ℝ] ℝ))
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EK) ∞ r)
    (hr₀ : r 0 = 1) (hadd : ∀ s t, r (s + t) = r s * r t)
    (hpi : r Real.pi ∈ B.comap K.subtype)
    (hconj : ∀ x : B.comap K.subtype,
      (∀ t : ℝ, r t * (x : K) = (x : K) * r t) ∨
      (∀ t : ℝ, r t * (x : K) = (x : K) * r (-t)))
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) (inferInstance : Module.Finite ℂ V) μ)
    (h4 : r (4 * Real.pi) = 1)
    (hlevel : ∀ z : ℂ, Module.End.HasEigenvalue
      (imaginaryFiniteRepresentationDifferential inferInstance μ hμ
        (rootCompactGenerator (I := 𝓘(ℝ, EK)) r hr₀)) z → ‖z‖ ≤ (1 / 2 : ℝ))
    (h2 : r (2 * Real.pi) = 1 ∨ ∀ v : V, μ (r (2 * Real.pi)) v = -v)
    (ν η : A →ₗ[ℝ] ℂ) (n : ℕ) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ roots η
    ∃ c : ℂ, c ≠ 0 ∧
      ∃ T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation,
        (∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
          μ (r (-(Real.pi / 2))) (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) •
            f.val.val ((r t * u : K) : G))) ∧
        ∀ (f : P.toSubmodule) (g : Q.toSubmodule) (w : V),
          (∀ u : K, f.val.val (u : G) = μ u w) →
          (∀ u : K, g.val.val (u : G) = μ u w) → T f = c • g := by
  intro P Q
  classical
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let C := B.comap K.subtype
  let U := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, EK) (MonoidHom.id K)
    C.subtype (μ.comp C.subtype)
  have he := exists_common_compact_principalSeries_of_discrete_cartan
    B K m logA hm hlog δ μ hlogM hres b k hBK hb hk roots
  obtain ⟨eν, heν, _⟩ := he ν
  obtain ⟨eη, heη, _⟩ := he η
  obtain ⟨T₀, c, hc, hT₀, hTμ⟩ :=
    exists_reflected_compact_evenSineKernel_intertwiner_nonzero_on_pseudospherical_type
      𝓘(ℝ, EK) C r hr hr₀ hadd hpi hconj (μ.comp C.subtype) μ rfl hμ h4 hlevel h2 n
  let T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation :=
    (eη.symm.toIntertwiningMap.comp T₀).comp eν.toIntertwiningMap
  have hinv (f : U.toSubmodule) (u : K) :
      (eη.symm f).val.val (u : G) = f.val.val u := by
    have h := heη (eη.symm f) u
    rw [eη.apply_symm_apply] at h
    exact h.symm
  refine ⟨c, hc, T, ?_, ?_⟩
  · intro f u
    change (eη.symm (T₀ (eν f))).val.val (u : G) = _
    rw [hinv, hT₀]
    simp only [heν]
  · intro f g w hf hg
    have hν (u : K) : (eν f).val.val u = μ u w := (heν f u).trans (hf u)
    have hg' : eν f = eη g := by
      apply Subtype.ext
      apply Subtype.ext
      funext u
      exact (hν u).trans (((heη g u).trans (hg u)).symm)
    change eη.symm (T₀ (eν f)) = c • g
    rw [hTμ (eν f) w hν, hg', map_smul, eη.symm_apply_apply]

end Langlands.RealCoveringGroups

