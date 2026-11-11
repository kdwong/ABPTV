import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieStructure
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-! # Restriction of smooth induction to an open subgroup -/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

/-- Finiteness of a vector is unchanged by restriction to a subgroup of
finite index.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem mem_kFiniteVectors_comp_subtype_iff
    {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (L : Subgroup K) [L.FiniteIndex] (v : V) :
    v ∈ kFiniteVectors (ρ.comp L.subtype) ↔ v ∈ kFiniteVectors ρ := by
  classical
  constructor
  · rintro ⟨W, hv, hW⟩
    let r (q : K ⧸ L) : K := Quotient.out q
    let T (q : K ⧸ L) := W.toSubmodule.map (ρ (r q))
    let U : Submodule ℂ V := ⨆ q, T q
    let : Module.Finite ℂ W.toSubmodule := hW
    let (q : K ⧸ L) : Module.Finite ℂ (T q) := Module.Finite.map _ _
    have hmem (g : K) (w : V) (hw : w ∈ W) : ρ g w ∈ U := by
      let q : K ⧸ L := QuotientGroup.mk g
      have hq : (r q)⁻¹ * g ∈ L := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
      let l : L := ⟨(r q)⁻¹ * g, hq⟩
      have he : r q * (l : K) = g := mul_inv_cancel_left _ _
      have hl := W.apply_mem_toSubmodule l hw
      apply le_iSup T q
      refine Submodule.mem_map.mpr ⟨ρ (l : K) w, hl, ?_⟩
      rw [← Module.End.mul_apply, ← map_mul, he]
    let A : Subrepresentation ρ :=
      { toSubmodule := U
        apply_mem_toSubmodule := fun k ↦ by
          change U ≤ U.comap (ρ k)
          apply iSup_le
          intro q x hx
          obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
          change ρ k (ρ (r q) w) ∈ U
          rw [← Module.End.mul_apply, ← map_mul]
          exact hmem _ _ hw }
    refine ⟨A, ?_, inferInstanceAs (Module.Finite ℂ U)⟩
    change v ∈ U
    simpa only [map_one, Module.End.one_apply] using hmem 1 v hv
  · rintro ⟨W, hv, hW⟩
    exact ⟨{ toSubmodule := W.toSubmodule
             apply_mem_toSubmodule := fun k ↦ W.apply_mem_toSubmodule (k : K) }, hv, hW⟩

section OpenSubgroup

open TopologicalSpace

variable {E H G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  (B K S : Subgroup G) [hS : Fact (IsOpen (S : Set G))]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V] (σ : Representation ℂ B V)

local notation "O" => (⟨(S : Set G), hS.out⟩ : Opens G)

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local notation "L" => S.comap K.subtype
local notation "D" => B.comap S.subtype
local notation "i" => K.subtype.subgroupComap S
local notation "σD" => σ.comp (S.subtype.subgroupComap B)
local notation "ρ" => (Representation.coind B.subtype σ).comp K.subtype
local notation "τ" => (Representation.coind (D).subtype σD).comp (i)
local notation "F" => smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype σ
local notation "Fₛ" => smoothFiniteCoinducedSubrepresentation I (i) (D).subtype σD

/-- The intersection of the open subgroup with a compact subgroup has
finite index in the compact subgroup.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem finiteIndex_comap_openSubgroup [IsTopologicalGroup G] [CompactSpace K] :
    (L).FiniteIndex := by
  let : Finite (K ⧸ L) := Subgroup.quotient_finite_of_isOpen (L)
    (hS.out.preimage continuous_subtype_val)
  exact ⟨Subgroup.index_ne_zero_of_finite⟩

omit [LieGroup I ∞ G] in
/-- Inclusion of the open subgroup identifies its Lie algebra with the
ambient Lie algebra.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem bijective_homLieDifferential_openSubgroup :
    Function.Bijective (LieGroups.homLieDifferential (I := I) (J := I) S.subtype) := by
  have hp : IsLocalDiffeomorph I I ∞ (S.subtype : S → G) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := O)
  exact (hp.mfderivToContinuousLinearEquiv (by simp) (1 : S)).bijective

private def restrictCoinducedOnIntersection :
    Representation.IntertwiningMap ((ρ).comp (L).subtype) τ where
  toLinearMap := (restrictCoinduced B S σ).toLinearMap
  isIntertwining' k := (restrictCoinduced B S σ).isIntertwining' (i k)

private theorem contMDiff_of_coinduced_restriction (f : Representation.coindV B.subtype σ)
    (hBS : ∀ g : G, ∃ b : B, ∃ s : S, (b : G) * (s : G) = g)
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ (fun s : S ↦ f.val (s : G))) :
    ContMDiff I 𝓘(ℝ, V) ∞ f.val := by
  let : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  intro g
  obtain ⟨b, s, rfl⟩ := hBS g
  let A : V →L[ℝ] V := ((σ b).restrictScalars ℝ).toContinuousLinearMap
  have h₁ : ContMDiff I 𝓘(ℝ, V) ∞ (fun u : S ↦ f.val ((b : G) * (u : G))) := by
    change ContMDiff I 𝓘(ℝ, V) ∞ (fun u : S ↦ f.val (B.subtype b * (u : G)))
    simp_rw [f.property b]
    exact A.contMDiff.comp hf
  have h₂ : ContMDiffAt I 𝓘(ℝ, V) ∞ (fun x : G ↦ f.val ((b : G) * x)) (s : G) :=
    (contMDiffAt_subtype_iff (U := O) (x := s)).mp (h₁ s)
  have h₃ : ContMDiffAt I I ∞ (fun x : G ↦ (b : G)⁻¹ * x) ((b : G) * (s : G)) :=
    (contMDiff_const.mul contMDiff_id).contMDiffAt
  have h₄ := h₂.comp_of_eq h₃ (inv_mul_cancel_left _ _)
  simpa only [Function.comp_def, mul_inv_cancel_left] using h₄

/-- If every element is a product of an element of the inducing subgroup
and an element of the open subgroup, restriction identifies the smooth
induced spaces. The compact group acts on the restricted space through its
intersection with the open subgroup, which is assumed to have finite index.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_equiv_smoothFiniteCoinduced_openSubgroup
    [(L).FiniteIndex] (hBS : ∀ g : G, ∃ b : B, ∃ s : S, (b : G) * (s : G) = g) :
    ∃ e : Representation.Equiv ((F).toRepresentation.comp (L).subtype)
      (Fₛ).toRepresentation, ∀ f s, (e f).val.val s = f.val.val (s : G) := by
  classical
  have hBS' := hBS
  choose b s h using hBS'
  let R := restrictCoinducedOnIntersection B K S σ
  have hR : Function.Bijective R := by
    exact ⟨restrictCoinduced_injective B S σ hBS,
      fun f ↦ ⟨extendCoinduced B S σ b s h f, restrictCoinduced_extendCoinduced B S σ b s h f⟩⟩
  let e := R.ofBijective hR
  have hrestrict (f : F) : R f.val ∈ Fₛ :=
    ⟨f.property.1.comp (contMDiff_subtype_val (U := O)),
      map_mem_kFiniteVectors R ((mem_kFiniteVectors_comp_subtype_iff ρ L f.val).mpr f.property.2)⟩
  let Rₛ : Representation.IntertwiningMap ((F).toRepresentation.comp (L).subtype)
      (Fₛ).toRepresentation :=
    { toLinearMap := {
        toFun := fun f ↦ ⟨R f.val, hrestrict f⟩
        map_add' := fun f g ↦ Subtype.ext (map_add R f.val g.val)
        map_smul' := fun c f ↦ Subtype.ext (map_smul R c f.val) }
      isIntertwining' := fun k ↦ by
        apply LinearMap.ext
        intro f
        exact Subtype.ext (R.isIntertwining _ _ k f.val) }
  have hRₛ : Function.Bijective Rₛ := by
    constructor
    · intro f g hfg
      exact Subtype.ext (hR.1 (congrArg Subtype.val hfg))
    · intro f
      let g := e.symm f.val
      have hg : R g = f.val := e.apply_symm_apply f.val
      have hg₁ : ContMDiff I 𝓘(ℝ, V) ∞ (fun s : S ↦ g.val (s : G)) := by
        have he : (fun s : S ↦ g.val (s : G)) = f.val.val := congrArg Subtype.val hg
        rw [he]
        exact f.property.1
      have hg₂ : g ∈ kFiniteVectors ((ρ).comp (L).subtype) :=
        map_mem_kFiniteVectors e.symm.toIntertwiningMap f.property.2
      exact ⟨⟨g, contMDiff_of_coinduced_restriction I B S σ g hBS hg₁,
          (mem_kFiniteVectors_comp_subtype_iff ρ L g).mp hg₂⟩, Subtype.ext hg⟩
  exact ⟨Rₛ.ofBijective hRₛ, fun _ _ ↦ rfl⟩

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V] in
private theorem rightTranslationDerivative_restrict_openSubgroup
    (f : G → V) (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)
    (X : GroupLieAlgebra I S) (s : S) :
    rightTranslationDerivative I X (f ∘ (S.subtype : S → G)) s =
      rightTranslationDerivative I (LieGroups.homLieDifferential (I := I) (J := I) S.subtype X)
        f (s : G) := by
  have hg : ContMDiff I 𝓘(ℝ, V) ∞ (fun t : G ↦ f ((s : G) * t)) :=
    hf.comp (contMDiff_const.mul contMDiff_id)
  have hi : ContMDiff I I ∞ (S.subtype : S → G) := contMDiff_subtype_val (U := O)
  exact mfderiv_comp_apply_of_eq (1 : S) (hg.mdifferentiableAt (by simp))
    (hi.mdifferentiableAt (by simp)) (S.subtype.map_one) X

variable [CompleteSpace E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The restriction isomorphism also intertwines the differentiated
actions, with the Lie algebra of the open subgroup mapped into the Lie
algebra of the ambient group by the differential of inclusion.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_equiv_differentiatedInduction_openSubgroup
    [(L).FiniteIndex] (hBS : ∀ g : G, ∃ b : B, ∃ s : S, (b : G) * (s : G) = g) :
    ∃ e : Representation.Equiv ((F).toRepresentation.comp (L).subtype)
      (Fₛ).toRepresentation,
      (∀ f s, (e f).val.val s = f.val.val (s : G)) ∧
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I S) f,
        e (differentiatedInducedAction (I := I) K.subtype B.subtype σ
          (TensorProduct.map LinearMap.id
            (LieGroups.homLieDifferential (I := I) (J := I) S.subtype).toLinearMap X) f) =
          differentiatedInducedAction (I := I) (i) (D).subtype σD X (e f) := by
  obtain ⟨e, he⟩ := exists_equiv_smoothFiniteCoinduced_openSubgroup I B K S σ hBS
  refine ⟨e, he, ?_⟩
  intro X f
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
  | tmul z X =>
    apply Subtype.ext
    apply Subtype.ext
    funext s
    rw [he _ s, TensorProduct.map_tmul, LinearMap.id_apply]
    rw [differentiatedInducedAction_tmul_apply (I := I) K.subtype B.subtype σ z _ f (s : G),
      differentiatedInducedAction_tmul_apply (I := I) (i) (D).subtype σD z X (e f) s]
    have hfun : (e f).val.val = f.val.val ∘ (S.subtype : S → G) := funext (he f)
    rw [hfun, rightTranslationDerivative_restrict_openSubgroup I S f.val.val f.property.1]
    rfl

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the inducing subgroup meets every coset of the open subgroup and
the restricted finite Cartan action is trivial, restriction identifies
the two normalized induced spaces with the same parameter. It intertwines
the compact and complex Lie actions. For a character the resulting
representation is the spherical principal series.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_equiv_normalizedPrincipalSeries_openSubgroup
    {A M : Type*} [AddCommGroup A] [Module ℝ A] [Group M] [CompactSpace K]
    (hBS : ∀ g : G, ∃ b : B, ∃ s : S, (b : G) * (s : G) = g)
    (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M V)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (hδ : ∀ x : D, δ (m (S.subtype.subgroupComap B x)) = 1) :
    let b := S.subtype.subgroupComap B
    let σ₀ := normalizedInducingRepresentation (m.comp b) (logA.comp b)
      (Representation.trivial ℂ M V) positiveRoots ν
    let F₀ := smoothFiniteCoinducedSubrepresentation I (i) (D).subtype σ₀
    let P := normalizedPrincipalSeries I B K m logA δ positiveRoots ν
    ∃ e : Representation.Equiv (P.toRepresentation.comp (L).subtype) F₀.toRepresentation,
      (∀ f s, (e f).val.val s = f.val.val (s : G)) ∧
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I S) f,
        e (normalizedPrincipalSeriesLieAction I B K m logA δ positiveRoots ν
          (TensorProduct.map LinearMap.id
            (LieGroups.homLieDifferential (I := I) (J := I) S.subtype).toLinearMap X) f) =
          differentiatedInducedAction (I := I) (i) (D).subtype σ₀ X (e f) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : (L).FiniteIndex := finiteIndex_comap_openSubgroup K S
  let σ' := normalizedInducingRepresentation m logA δ positiveRoots ν
  have h := exists_equiv_differentiatedInduction_openSubgroup I B K S σ' hBS
  have hσ := normalizedInducingRepresentation_comp_of_trivial_cartan m logA δ positiveRoots ν
    (S.subtype.subgroupComap B) hδ
  dsimp only
  rw [hσ] at h
  exact h

end OpenSubgroup

end Langlands.RealCoveringGroups
