import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCompactPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeALevelTwoCompactIntertwiner

/-! # Level-two multiplicities of the original scalar principal series -/

noncomputable section

open MeasureTheory Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

private def postcompEquiv
    {K V W U : Type*} [Group K]
    [AddCommMonoid V] [AddCommMonoid W] [AddCommMonoid U]
    [Module ℂ V] [Module ℂ W] [Module ℂ U]
    (μ : Representation ℂ K V) {σ : Representation ℂ K W} {τ : Representation ℂ K U}
    (e : σ.Equiv τ) : (μ.IntertwiningMap σ) ≃ (μ.IntertwiningMap τ) where
  toFun f := e.toIntertwiningMap.comp f
  invFun f := e.symm.toIntertwiningMap.comp f
  left_inv f := DFunLike.ext _ _ (fun v ↦ e.symm_apply_apply (f v))
  right_inv f := DFunLike.ext _ _ (fun v ↦ e.apply_symm_apply (f v))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- A compact kernel that induces a bijection on the common compact
realization also induces a bijection on the principal series. -/
theorem original_principalSeries_level_two_bijective_of_compact_kernel
    {EG EB EK G A V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B K M : Subgroup G) [Finite M] (hM : M = B ⊓ K)
    (hsq : ∀ x : M, x ^ 2 = 1)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (roots : Finset (A →ₗ[ℝ] ℝ))
    (r : ℝ → K) [AddCommGroup V] [Module ℂ V] (μ : Representation ℂ K V)
    (ν η : A →ₗ[ℝ] ℂ) (kernel : ℝ → ℂ)
    (hcompact :
      let C := B.comap K.subtype
      let R := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, EK) (MonoidHom.id K)
        C.subtype (Representation.trivial ℂ C ℂ)
      ∃ S : R.toRepresentation.IntertwiningMap R.toRepresentation,
        (∀ (f : R.toSubmodule) (u : K), (S f).val.val u =
          ∫ t in (0 : ℝ)..Real.pi, kernel t * f.val.val (r t * u)) ∧
        Function.Bijective (fun f : μ.IntertwiningMap R.toRepresentation ↦ S.comp f)) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots η
    ∀ T : P.toRepresentation.IntertwiningMap Q.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
        ∫ t in (0 : ℝ)..Real.pi, kernel t * f.val.val ((r t * u : K) : G)) →
      Function.Bijective (fun f : μ.IntertwiningMap P.toRepresentation ↦ T.comp f) := by
  classical
  intro P Q T hT
  have hE := exists_original_common_compact_principalSeries_realization
    B K M hM hsq m logA hm hlog b k hBK hb hk roots
  obtain ⟨eν, heν, _⟩ := hE ν
  obtain ⟨eη, heη, _⟩ := hE η
  obtain ⟨S, hS, hSb⟩ := hcompact
  have he (g : P.toSubmodule) : eη (T g) = S (eν g) := by
    apply Subtype.ext
    apply Subtype.ext
    funext u
    rw [heη, hT, hS]
    simp only [heν]
  let Eν := postcompEquiv μ eν
  let Eη := postcompEquiv μ eη
  have hcomp (f : μ.IntertwiningMap P.toRepresentation) :
      Eη (T.comp f) = S.comp (Eν f) := by
    apply DFunLike.ext
    intro v
    exact he (f v)
  constructor
  · intro f g hfg
    apply Eν.injective
    apply hSb.1
    exact (hcomp f).symm.trans ((congrArg Eη hfg).trans (hcomp g))
  · intro g
    obtain ⟨fU, hfU⟩ := hSb.2 (Eη g)
    obtain ⟨f, hf⟩ := Eν.surjective fU
    refine ⟨f, Eη.injective ?_⟩
    rwa [hcomp, hf]

set_option backward.isDefEq.respectTransparency false in
/-- The compact integral formula on the original normalized scalar principal
series determines a bijection on level-two compact multiplicity spaces.

Blueprint: unitary_shimura.type_a_original_level_two_intertwiner
-/
theorem original_principalSeries_level_two_bijective_of_compact_integral
    {EG EB EK G A V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B K M : Subgroup G) [Finite M] (hM : M = B ⊓ K)
    (hsq : ∀ x : M, x ^ 2 = 1)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (roots : Finset (A →ₗ[ℝ] ℝ))
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EK) ∞ r)
    (h0 : r 0 = 1) (hadd : ∀ s t, r (s + t) = r s * r t)
    (hperiod : r (2 * Real.pi) = 1) (hpi : r Real.pi ∈ B.comap K.subtype)
    (hconj : ∀ x : B.comap K.subtype,
      (∀ t : ℝ, r t * (x : K) = (x : K) * r t) ∨
      (∀ t : ℝ, r t * (x : K) = (x : K) * r (-t)))
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) hV μ)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (ν η : A →ₗ[ℝ] ℂ) (n : ℕ) (hn : n ≠ 0) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots η
    ∀ T : P.toRepresentation.IntertwiningMap Q.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
        ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
          f.val.val ((r t * u : K) : G)) →
      Function.Bijective (fun f : μ.IntertwiningMap P.toRepresentation ↦ T.comp f) :=
  original_principalSeries_level_two_bijective_of_compact_kernel
    B K M hM hsq m logA hm hlog b k hBK hb hk roots r μ ν η
    (fun t ↦ (Real.sin t : ℂ) ^ (2 * n))
    (exists_compact_evenSineKernel_intertwiner_bijective_on_level_two
      𝓘(ℝ, EK) (B.comap K.subtype) r hr h0 hadd hperiod hpi hconj hV μ hμ hlevel n hn)

set_option backward.isDefEq.respectTransparency false in
/-- The positive real compact sine integral induces a bijection on the
level-two multiplicities of the original scalar principal series away from one.

Blueprint: unitary_shimura.type_a_original_level_two_intertwiner
-/
theorem original_principalSeries_level_two_bijective_of_real_compact_integral
    {EG EB EK G A V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B K M : Subgroup G) [Finite M] (hM : M = B ⊓ K)
    (hsq : ∀ x : M, x ^ 2 = 1)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (roots : Finset (A →ₗ[ℝ] ℝ))
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EK) ∞ r)
    (h0 : r 0 = 1) (hadd : ∀ s t, r (s + t) = r s * r t)
    (hperiod : r (2 * Real.pi) = 1) (hpi : r Real.pi ∈ B.comap K.subtype)
    (hconj : ∀ x : B.comap K.subtype,
      (∀ t : ℝ, r t * (x : K) = (x : K) * r t) ∨
      (∀ t : ℝ, r t * (x : K) = (x : K) * r (-t)))
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) hV μ)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (ν η : A →ₗ[ℝ] ℂ) {s : ℝ} (hs : 0 < s) (hs₁ : s ≠ 1) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots η
    ∀ T : P.toRepresentation.IntertwiningMap Q.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
        ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) *
          f.val.val ((r t * u : K) : G)) →
      Function.Bijective (fun f : μ.IntertwiningMap P.toRepresentation ↦ T.comp f) :=
  original_principalSeries_level_two_bijective_of_compact_kernel
    B K M hM hsq m logA hm hlog b k hBK hb hk roots r μ ν η
    (fun t ↦ (Real.sin t ^ (s - 1) : ℝ))
    (exists_compact_realSineKernel_intertwiner_bijective_on_level_two
      𝓘(ℝ, EK) (B.comap K.subtype) r hr h0 hadd hperiod hpi hconj hV μ hμ hlevel hs hs₁)

end Langlands.RealCoveringGroups
