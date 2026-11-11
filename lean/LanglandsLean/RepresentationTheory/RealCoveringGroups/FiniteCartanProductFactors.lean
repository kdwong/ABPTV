import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplementarySubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieStructure
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Smooth global factors from a discrete compact Cartan retraction

The kernel of the original finite Cartan projection is open in the inducing
subgroup and closed in the ambient group. Its inclusion has the same tangent
image as the original inducing inclusion. The complementary-subgroup theorem
then gives smooth global factors in the original subgroups.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option maxHeartbeats 1800000

set_option backward.isDefEq.respectTransparency false in
/-- A continuous retraction onto the discrete compact intersection and a
bijective tangent sum give smooth global factors in the original inducing
and compact subgroups. The inducing factor lies in the original retraction
kernel and is the identity on the compact subgroup.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_smooth_factors_of_discrete_cartan_retraction
    {G EG EB EK : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    (B K : Subgroup G)
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    [DiscreteTopology ↥(B ⊓ K)]
    (hB : IsClosed (B : Set G)) (hK : IsCompact (K : Set G))
    (hBi : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EG) ∞ (B.subtype : B → G))
    (hKi : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (K.subtype : K → G))
    (hmeet : ∀ g : G, ∃ k : K, (k : G) ∈ connectedComponent g)
    (m : B →* ↥(B ⊓ K)) (hm : Continuous m)
    (hret : ∀ x : ↥(B ⊓ K), m (Subgroup.inclusion inf_le_left x) = x)
    (hsum : Function.Bijective
      ((mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1).coprod
        (mfderiv 𝓘(ℝ, EK) 𝓘(ℝ, EG) K.subtype 1))) :
    ∃ b : G → B, ∃ k : G → K,
      ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b ∧
      ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k ∧
      (∀ g, (b g : G) * (k g : G) = g ∧ m (b g) = 1) ∧
      ∀ x : K, b x = 1 ∧ k x = x := by
  let C := m.ker
  have hCo : IsOpen (C : Set B) := by
    change IsOpen (m ⁻¹' ({1} : Set ↥(B ⊓ K)))
    exact (isOpen_discrete _).preimage hm
  have hCc : IsClosed (C : Set B) := by
    change IsClosed (m ⁻¹' ({1} : Set ↥(B ⊓ K)))
    exact isClosed_singleton.preimage hm
  let : Fact (IsOpen (C : Set B)) := ⟨hCo⟩
  let : ChartedSpace EB C := openSubgroupChartedSpace C
  let : LieGroup 𝓘(ℝ, EB) ∞ C := openSubgroupLieGroup 𝓘(ℝ, EB) C
  let O : TopologicalSpace.Opens B := ⟨C, hCo⟩
  have hCl : IsLocalDiffeomorph 𝓘(ℝ, EB) 𝓘(ℝ, EB) ∞ (C.subtype : C → B) := by
    change IsLocalDiffeomorph 𝓘(ℝ, EB) 𝓘(ℝ, EB) ∞ (Subtype.val : O → B)
    exact TauCeti.isLocalDiffeomorph_subtype_val (U := O)
  let i : C →* G := B.subtype.comp C.subtype
  have hic : IsClosedEmbedding i :=
    (IsClosedEmbedding.subtypeVal hB).comp (IsClosedEmbedding.subtypeVal hCc)
  have his : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EG) ∞ i := hBi.comp hCl.contMDiff
  let S := i.range
  let : ChartedSpace EB S := embeddedImageChartedSpace (V := EB) i hic.toIsEmbedding
  let : LieGroup 𝓘(ℝ, EB) ∞ S := embeddedImage_lieGroup (V := EB) i hic.toIsEmbedding
  let q₀ : S →* C := (MonoidHom.ofInjective hic.injective).symm.toMonoidHom
  let e₀ : C ≃ₜ S :=
    (MonoidHom.ofInjective hic.injective).toEquiv.toHomeomorphOfIsInducing
      (hic.toIsEmbedding.codRestrict (i.range : Set G) (fun x ↦ ⟨x, rfl⟩)).isInducing
  have hq₀ : IsLocalDiffeomorph 𝓘(ℝ, EB) 𝓘(ℝ, EB) ∞ q₀ :=
    localHomeomorphPullback_isLocalDiffeomorph (V := EB) e₀.symm.isLocalHomeomorph
  let q : S →* B := C.subtype.comp q₀
  have hql : IsLocalDiffeomorph 𝓘(ℝ, EB) 𝓘(ℝ, EB) ∞ q :=
    fun x ↦ (hq₀ x).comp (K := 𝓘(ℝ, EB)) (P := B) (hCl (q₀ x))
  have heq : (B.subtype : B → G) ∘ q = (S.subtype : S → G) :=
    funext (MonoidHom.apply_ofInjective_symm hic.injective)
  have hSs : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EG) ∞ (S.subtype : S → G) := by
    rw [← heq]
    exact hBi.comp hql.contMDiff
  have hSd : Disjoint S K := by
    apply Subgroup.disjoint_def.mpr
    intro g hg hk
    obtain ⟨y, rfl⟩ := hg
    let x : ↥(B ⊓ K) := ⟨i y, y.val.property, hk⟩
    have hxB : Subgroup.inclusion inf_le_left x = y.val := Subtype.ext rfl
    have hx : x = 1 := (hret x).symm.trans (by rw [hxB]; exact y.property)
    exact congrArg Subtype.val hx
  let dq := mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) q (1 : S)
  have hdq : Function.Bijective dq :=
    ((hql 1).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hdS : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) S.subtype 1 =
      (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1).comp dq := by
    rw [← heq, mfderiv_comp _ (hBi.mdifferentiableAt (by simp))
      (hql.contMDiff.mdifferentiableAt (by simp)), q.map_one]
  have hsumS : Function.Bijective
      ((mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) S.subtype 1).coprod
        (mfderiv 𝓘(ℝ, EK) 𝓘(ℝ, EG) K.subtype 1)) := by
    have hp : Function.Bijective (fun z : EB × EK ↦ (dq z.1, z.2)) :=
      hdq.prodMap Function.bijective_id
    have he : (fun z : EB × EK ↦
        ((mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) S.subtype 1).coprod
          (mfderiv 𝓘(ℝ, EK) 𝓘(ℝ, EG) K.subtype 1)) z) =
        (fun z ↦ ((mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1).coprod
          (mfderiv 𝓘(ℝ, EK) 𝓘(ℝ, EG) K.subtype 1)) (dq z.1, z.2)) := by
      funext z
      rw [hdS]
      rfl
    have h := hsum.comp hp
    constructor
    · intro x y hxy
      apply h.1
      exact (congrFun he x).symm.trans (hxy.trans (congrFun he y))
    · intro z
      obtain ⟨x, hx⟩ := h.2 z
      exact ⟨x, (congrFun he x).trans hx⟩
  obtain ⟨e, he⟩ :=
    exists_diffeomorph_subgroup_mul_of_tangent_sum_of_meets_components
      S K hSs hKi hic.isClosed_range hK hSd hmeet hsumS
  let b (g : G) := q (e.symm g).1
  let k (g : G) := (e.symm g).2
  have hbk (g : G) : (b g : G) * (k g : G) = g := by
    have hq : (b g : G) = ((e.symm g).1 : G) := congrFun heq (e.symm g).1
    exact (congrArg (fun x : G ↦ x * (k g : G)) hq).trans
      ((he (e.symm g)).symm.trans (e.apply_symm_apply g))
  refine ⟨b, k, hql.contMDiff.comp (contMDiff_fst.comp e.symm.contMDiff),
    contMDiff_snd.comp e.symm.contMDiff, fun g ↦ ⟨hbk g, ?_⟩, ?_⟩
  · exact (q₀ (e.symm g).1).property
  · intro x
    have hx : e.symm (x : G) = (1, x) := by
      apply e.injective
      change e (e.symm (x : G)) = e (1, x)
      rw [e.apply_symm_apply, he]
      exact (one_mul (x : G)).symm
    simp only [b, k, hx, map_one, and_self]

end Langlands.RealCoveringGroups
