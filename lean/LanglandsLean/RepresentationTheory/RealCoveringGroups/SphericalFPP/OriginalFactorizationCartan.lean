import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.MatrixRestriction
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Order.Filter.Finite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.Factors
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import LanglandsLean.RepresentationTheory.RealCoveringGroups.StandardRankOneMultiplicityFamily
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactComponentMultiplicity

/-! # Ordinary values of the factored long operator on the Cartan -/

noncomputable section
open Representation Module Matrix Filter Set
open scoped Topology

namespace Langlands.RealCoveringGroups

local notation "CM[" B "," K "," ρ "]" =>
  CompactMultiplicity B K (Representation.trivial ℂ ↥(B ⊓ K) ℂ) ρ

local notation "R[" S "," z "]" =>
  LinearMap.toMatrix' (normalizedWeylFactor (Matrix.toLin' S) z)

/-- A finite basis turns equality of the individual meromorphic germs
into equality of the original linear-map germs. -/
theorem eventuallyEq_linearMaps_of_finite_basis
    {α ι V W : Type*} [Finite ι]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (l : Filter α) (e : Basis ι ℂ V) (f g : α → V →ₗ[ℂ] W)
    (h : ∀ i, (fun z ↦ f z (e i)) =ᶠ[l] (fun z ↦ g z (e i))) :
    f =ᶠ[l] g := by
  filter_upwards [Filter.eventually_all.mpr h] with z hz
  exact e.ext hz

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- The canonical ordinary value of the original long operator on its
embedded Cartan is the analytic reflection product whenever their
meromorphic factorizations agree. No isolated-value premise is used. -/
theorem ordinary_value_of_original_matrix_factorization
    {n M ι : Type*} [Fintype n] [DecidableEq n]
    [AddCommGroup M] [Module ℂ M]
    (J : (n → ℂ) →ₗ[ℂ] M) (word : List ι)
    (Q : ι → ℂ → Module.End ℂ M) (R : ι → ℂ → Matrix n n ℂ)
    (A : ℂ → Module.End ℂ M) (z₀ : ℂ)
    (hQ : ∀ i ∈ word,
      (fun z ↦ (Q i z).comp J) =ᶠ[𝓝[≠] z₀]
        (fun z ↦ J.comp (Matrix.toLin' (R i z))))
    (hfactor : (fun z ↦ (A z).comp J) =ᶠ[𝓝[≠] z₀]
      (fun z ↦ ((word.map (fun i ↦ Q i z)).prod).comp J))
    (ℓ : M →ₗ[ℂ] ℂ) (x : n → ℂ)
    (hregular : AnalyticAt ℂ
      (fun z ↦ ℓ (J ((word.map (fun i ↦ R i z)).prod *ᵥ x))) z₀) :
    toMeromorphicNFAt (fun z ↦ ℓ (A z (J x))) z₀ z₀ =
      ℓ (J ((word.map (fun i ↦ R i z₀)).prod *ᵥ x)) := by
  classical
  have hcommon : ∀ᶠ z in 𝓝[≠] z₀, ∀ i ∈ word.toFinset,
      (Q i z).comp J = J.comp (Matrix.toLin' (R i z)) :=
    (Filter.eventually_all_finset word.toFinset).mpr (fun i hi ↦ hQ i (by simpa using hi))
  have hrestrict : (fun z ↦ ℓ (A z (J x))) =ᶠ[𝓝[≠] z₀]
      (fun z ↦ ℓ (J ((word.map (fun i ↦ R i z)).prod *ᵥ x))) := by
    filter_upwards [hfactor, hcommon] with z hz hq
    have hAz := DFunLike.congr_fun hz x
    change A z (J x) = (word.map (fun i ↦ Q i z)).prod (J x) at hAz
    rw [hAz]
    apply congrArg ℓ
    apply matrix_list_operator_on_embedding
    intro i hi y
    exact DFunLike.congr_fun (hq i (by simpa using hi)) y
  have hnormal := toMeromorphicNFAt_eventuallyEq_nhds_congr hrestrict
  rw [toMeromorphicNFAt_eq_self.mpr hregular.meromorphicNFAt] at hnormal
  exact hnormal.eq_of_nhds

section MatrixCoefficients

variable {n ι M : Type*} [Fintype n] [DecidableEq n]
  [AddCommGroup M] [Module ℂ M]

/-- Every entry of the original normalized reflection factor is analytic
at an ordinary parameter. -/
theorem analyticAt_normalizedWeylFactor_matrix_entry
    (S : Matrix n n ℂ) (p : ℂ → ℂ) (z₀ : ℂ)
    (hp : AnalyticAt ℂ p z₀) (hden : 1 + p z₀ ≠ 0) (i j : n) :
    AnalyticAt ℂ (fun z ↦ R[S,p z] i j) z₀ := by
  simp only [toMatrix_normalizedWeylFactor, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]
  exact ((analyticAt_const.add hp).inv hden).mul
    (analyticAt_const.add (hp.mul analyticAt_const))

/-- Finite ordered matrix products retain entrywise analyticity. -/
theorem analyticAt_matrix_list_prod_entry
    (word : List ι) (S : ι → ℂ → Matrix n n ℂ) (z₀ : ℂ)
    (hS : ∀ i ∈ word, ∀ a b, AnalyticAt ℂ (fun z ↦ S i z a b) z₀) :
    ∀ a b, AnalyticAt ℂ (fun z ↦ (word.map (fun i ↦ S i z)).prod a b) z₀ := by
  classical
  induction word with
  | nil => intro a b; exact analyticAt_const
  | cons i word ih =>
    intro a b
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    apply Finset.analyticAt_fun_sum
    intro k _
    exact (hS i List.mem_cons_self a k).mul
      (ih (fun j hj ↦ hS j (List.mem_cons_of_mem i hj)) k b)

/-- The actual linear coefficient of an embedded finite reflection product
is analytic wherever all its factor entries are analytic. -/
theorem analyticAt_matrix_list_prod_coefficient
    (word : List ι) (S : ι → ℂ → Matrix n n ℂ) (z₀ : ℂ)
    (hS : ∀ i ∈ word, ∀ a b, AnalyticAt ℂ (fun z ↦ S i z a b) z₀)
    (J : (n → ℂ) →ₗ[ℂ] M) (ℓ : M →ₗ[ℂ] ℂ) (x : n → ℂ) :
    AnalyticAt ℂ (fun z ↦ ℓ (J ((word.map (fun i ↦ S i z)).prod *ᵥ x))) z₀ := by
  have hprod := analyticAt_matrix_list_prod_entry word S z₀ hS
  have hv : AnalyticAt ℂ (fun z ↦ (word.map (fun i ↦ S i z)).prod *ᵥ x) z₀ := by
    apply analyticAt_pi_iff.mpr
    intro a
    change AnalyticAt ℂ (fun z ↦ ∑ b, (word.map (fun i ↦ S i z)).prod a b * x b) z₀
    apply Finset.analyticAt_fun_sum
    intro b _
    exact (hprod a b).mul analyticAt_const
  exact ((ℓ.comp J).toContinuousLinearMap.analyticAt _).comp hv

end MatrixCoefficients

/-- A nonconstant affine parameter line preserves punctured germ equality
at its original parameter value. -/
theorem eventuallyEq_comp_affine_punctured
    {V : Type*} (f g : ℂ → V) (a b : ℂ) (hb : b ≠ 0)
    (h : f =ᶠ[𝓝[≠] a] g) :
    (fun z ↦ f (a + b * z)) =ᶠ[𝓝[≠] 0] (fun z ↦ g (a + b * z)) := by
  have hd : HasDerivAt (fun z : ℂ ↦ a + b * z) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul b).const_add a
  exact h.comp_tendsto (by simpa using hd.tendsto_nhdsNE hb)

set_option backward.isDefEq.respectTransparency false in
/-- The original positive-real reflection formula determines the complete
Cartan restriction germ on the original compact multiplicity space. -/
theorem original_cartan_restriction_meromorphic_germ
    {G U H : Type*} [Group G]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (B K : Subgroup G) (ρ : Representation ℂ K U)
    (J : H →ₗ[ℂ] CM[B,K,ρ])
    (R : Module.End ℂ H)
    (Q : ℂ → Module.End ℂ
      CM[B,K,ρ])
    (hmer : ∀ f v, MeromorphicOn (fun z : ℂ ↦ Q z f v) univ)
    (hreal : ∀ (s : ℝ), 0 < s → ∀ Z,
      Q (s : ℂ) (J Z) = J (normalizedWeylFactor R (s : ℂ) Z)) (z₀ : ℂ) :
    (fun z ↦ (Q z).comp J) =ᶠ[𝓝[≠] z₀]
      (fun z ↦ J.comp (normalizedWeylFactor R z)) := by
  classical
  have hscalar (Z : H) (v : U) :
      (fun z : ℂ ↦ Q z (J Z) v) =ᶠ[𝓝[≠] z₀]
        (fun z ↦ J (normalizedWeylFactor R z Z) v) := by
    let F (z : ℂ) := (J Z v + z * J (R Z) v) / (1 + z)
    have hF : MeromorphicOn F univ :=
      ((MeromorphicOn.const (J Z v)).add
        (MeromorphicOn.id.mul (MeromorphicOn.const (J (R Z) v)))).div
          ((MeromorphicOn.const (1 : ℂ)).add MeromorphicOn.id)
    have he (z : ℂ) : J (normalizedWeylFactor R z Z) v = F z := by
      simp [F, normalizedWeylFactor, div_eq_inv_mul, mul_add]
    have hg := meromorphic_eventuallyEq_of_positive_real (hmer (J Z) v) hF
      (fun s hs ↦ (congrArg (fun f ↦ f v) (hreal s hs Z)).trans (he (s : ℂ))) z₀
    exact hg.trans (Filter.Eventually.of_forall (fun z ↦ (he z).symm))
  let e := Module.finBasis ℂ H
  let u := Module.finBasis ℂ U
  apply eventuallyEq_linearMaps_of_finite_basis (𝓝[≠] z₀) e
  intro i
  have hc := Filter.eventually_all.mpr (fun j ↦ hscalar (e i) (u j))
  filter_upwards [hc] with z hz
  apply IntertwiningMap.ext
  exact u.ext hz

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The canonical ordinary original long operator has its computed
reflection-product restriction. The complete Cartan germ and the affine
substitution are proved from the original positive-real simple factors. -/
theorem original_factored_long_operator_on_cartan
    {G U n ι : Type*} [Group G] [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] [Fintype n] [DecidableEq n]
    (B K : Subgroup G) (ρ : Representation ℂ K U)
    (J : (n → ℂ) →ₗ[ℂ] CM[B,K,ρ])
    (word : List ι) (S : ι → Matrix n n ℂ)
    (Q : ι → ℂ → Module.End ℂ CM[B,K,ρ])
    (hmer : ∀ i ∈ word, ∀ f v, MeromorphicOn (fun z : ℂ ↦ Q i z f v) Set.univ)
    (hreal : ∀ i ∈ word, ∀ (s : ℝ), 0 < s → ∀ x,
      Q i (s : ℂ) (J x) = J (normalizedWeylFactor (Matrix.toLin' (S i)) (s : ℂ) x))
    (a b : ι → ℂ) (hb : ∀ i ∈ word, b i ≠ 0)
    (hden : ∀ i ∈ word, 1 + a i ≠ 0)
    (A : ℂ → Module.End ℂ CM[B,K,ρ])
    (T : Module.End ℂ CM[B,K,ρ])
    (hfactor : (fun z ↦ (A z).comp J) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z ↦ ((word.map (fun i ↦ Q i (a i + b i * z))).prod).comp J))
    (hordinary : ∀ f v,
      toMeromorphicNFAt (fun z : ℂ ↦ A z f v) 0 0 = T f v) :
    ∀ x, T (J x) = J ((word.map (fun i ↦ R[S i,a i])).prod *ᵥ x) := by
  classical
  let Qline (i : ι) (z : ℂ) := Q i (a i + b i * z)
  let Rline (i : ι) (z : ℂ) := R[S i,a i + b i * z]
  have hQline (i : ι) (hi : i ∈ word) :
      (fun z ↦ (Qline i z).comp J) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun z ↦ J.comp (Matrix.toLin' (Rline i z))) := by
    have hbase := original_cartan_restriction_meromorphic_germ B K ρ J
      (Matrix.toLin' (S i)) (Q i) (hmer i hi) (hreal i hi) (a i)
    have hline := eventuallyEq_comp_affine_punctured
      (fun z ↦ (Q i z).comp J)
      (fun z ↦ J.comp (normalizedWeylFactor (Matrix.toLin' (S i)) z))
      (a i) (b i) (hb i hi) hbase
    simpa only [Qline, Rline, Matrix.toLin'_toMatrix'] using hline
  have hRline (i : ι) (hi : i ∈ word) (k l : n) :
      AnalyticAt ℂ (fun z ↦ Rline i z k l) 0 := by
    apply analyticAt_normalizedWeylFactor_matrix_entry
    · exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    · simpa only [mul_zero, add_zero] using hden i hi
  intro x
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  let ℓ : CM[B,K,ρ] →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hvalue := ordinary_value_of_original_matrix_factorization J word Qline Rline A 0
    hQline hfactor ℓ x
    (analyticAt_matrix_list_prod_coefficient word Rline 0 hRline J ℓ x)
  change T (J x) v = J ((word.map (fun i ↦ R[S i,a i])).prod *ᵥ x) v
  rw [← hordinary (J x) v]
  change toMeromorphicNFAt (fun z : ℂ ↦ A z (J x) v) 0 0 =
    J ((word.map (fun i ↦ Rline i 0)).prod *ᵥ x) v at hvalue
  simpa only [Rline, mul_zero, add_zero] using hvalue

end Langlands.RealCoveringGroups
