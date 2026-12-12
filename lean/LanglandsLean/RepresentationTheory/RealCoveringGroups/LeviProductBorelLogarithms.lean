import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCartanKernelTopology
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviPrincipalSeriesPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelLogarithmComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverPullback
import Mathlib.LinearAlgebra.Trace

/-! # Borel logarithms on the Levi covering product -/

noncomputable section

open LieAlgebra LieGroups LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)


local instance finiteDimensional_borelLogarithmLieAlgebra {E Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group Q] [TopologicalSpace Q] [ChartedSpace E Q] :
    FiniteDimensional ℝ (GroupLieAlgebra (Chart E) Q) :=
  inferInstanceAs (FiniteDimensional ℝ E)

/-- Restricting the product covering to one coordinate of an inverse-image
subgroup preserves the prescribed coordinate equality.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem factorProductSubgroupMap_mulSingle_coe_of_coordinate
    {ι G : Type*} [DecidableEq ι] [Group G]
    {R : ι → Type*} [∀ i, Group (R i)]
    (S C : Subgroup G) (q : (∀ i, R i) →* S) (C' : ∀ i, Subgroup (R i))
    (hC : (C.comap S.subtype).comap q = Subgroup.pi Set.univ C')
    (i : ι) (x : C' i) :
    (factorProductSubgroupMap S C q C' hC (Pi.mulSingle i x) : G) =
      (q (Pi.mulSingle i (x : R i)) : G) := by
  rw [factorProductSubgroupMap_coe]
  exact congrArg (fun u ↦ (q u : G))
    (Pi.mulSingle_op (fun j (y : C' j) ↦ (y : R j)) (fun _ ↦ rfl) i x).symm

set_option backward.isDefEq.respectTransparency false in
/-- A local diffeomorphism of Lie groups preserves the surjectivity and adjoint-trace
normalization of the differential of a vector character. -/
theorem vectorCharacter_logarithm_normalization_of_localDiffeomorph
    {D B E_D E_B A : Type*}
    [Group D] [TopologicalSpace D] [Group B] [TopologicalSpace B]
    [NormedAddCommGroup E_D] [NormedSpace ℝ E_D] [FiniteDimensional ℝ E_D]
    [NormedAddCommGroup E_B] [NormedSpace ℝ E_B] [FiniteDimensional ℝ E_B]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [ChartedSpace E_D D] [LieGroup 𝓘(ℝ, E_D) ∞ D]
    [ChartedSpace E_B B] [LieGroup 𝓘(ℝ, E_B) ∞ B]
    (q : D →* B) (hq : IsLocalDiffeomorph 𝓘(ℝ, E_D) 𝓘(ℝ, E_B) ∞ q)
    (ℓ : B →* Multiplicative A) (r : Finset (A →ₗ[ℝ] ℝ))
    (hℓ : ContMDiff 𝓘(ℝ, E_B) 𝓘(ℝ, A) ∞ (fun x ↦ (ℓ x).toAdd)) :
    let D_B := mfderiv 𝓘(ℝ, E_B) 𝓘(ℝ, A) (fun x ↦ (ℓ x).toAdd) 1
    let D_D := mfderiv 𝓘(ℝ, E_D) 𝓘(ℝ, A) (fun x ↦ ((ℓ.comp q) x).toAdd) 1
    let 𝔟 := GroupLieAlgebra 𝓘(ℝ, E_B) B
    let 𝔡 := GroupLieAlgebra 𝓘(ℝ, E_D) D
    Function.Surjective D_B →
    (∀ X : 𝔟, (∑ α ∈ r, α) (D_B X) = LinearMap.trace ℝ 𝔟 (LieAlgebra.ad ℝ 𝔟 X)) →
    Function.Surjective D_D ∧
    (∀ X : 𝔡, (∑ α ∈ r, α) (D_D X) = LinearMap.trace ℝ 𝔡 (LieAlgebra.ad ℝ 𝔡 X)) := by
  intro D_B D_D 𝔟 𝔡 hsurj htrace
  let : CompleteSpace E_D := FiniteDimensional.complete ℝ E_D
  let : CompleteSpace E_B := FiniteDimensional.complete ℝ E_B
  obtain ⟨e, _, he, _, _⟩ :=
    exists_real_complex_lieEquiv_of_localDiffeomorph 𝓘(ℝ, E_D) 𝓘(ℝ, E_B) q hq
  have hD (X : 𝔡) : D_D X = D_B (e X) := by
    rw [he]
    exact mfderiv_comp_apply_of_eq (x := (1 : D)) (hℓ.mdifferentiableAt (by simp))
      (hq.contMDiff.mdifferentiableAt (by simp)) q.map_one X
  refine ⟨?_, ?_⟩
  · intro a
    obtain ⟨X, hX⟩ := hsurj a
    obtain ⟨Y, hY⟩ := e.surjective X
    exact ⟨Y, (hD Y).trans (hY ▸ hX)⟩
  · intro X
    rw [hD, htrace, ← LieAlgebra.conj_ad_apply, LinearMap.trace_conj']

/-- A vector character of a finite group is trivial. -/
theorem vectorCharacter_eq_one_of_finite
    {M A : Type*} [Group M] [Finite M] [AddCommGroup A] [Module ℝ A]
    (ℓ : M →* Multiplicative A) : ℓ = 1 :=
  vectorCharacter_eq_of_finiteIndex_eqOn (⊥ : Subgroup M) ℓ 1
    (fun x hx ↦ by rw [Subgroup.mem_bot.mp hx]; simp)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- The factor inclusion gives one map of logarithm coordinates that
both carries the simple coroots to the prescribed ambient coroots and
intertwines the original Borel logarithms. The comparison is on the
entire factor Borel.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalLeviFactor_logarithm_coordinates_of_cartan_map
    {E F EB EH G H V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [CompleteSpace EB]
    [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH] [CompleteSpace EH]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [ChartedSpace F H] [LieGroup (Chart F) ∞ H]
    [IsKilling ℝ (GroupLieAlgebra (Chart E) G)] [IsKilling ℝ (GroupLieAlgebra (Chart F) H)]
    (f : H →* G) (hf : ContMDiff (Chart F) (Chart E) ∞ f)
    (hfi : Function.Injective (homLieHom f hf))
    (B : Subgroup G) [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    (hB : ContMDiff (Chart EB) (Chart E) ∞ B.subtype)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) G)) [a.IsCartanSubalgebra]
    (aH : LieSubalgebra ℝ (GroupLieAlgebra (Chart F) H)) [aH.IsCartanSubalgebra]
    [IsTriangularizable ℝ aH (GroupLieAlgebra (Chart F) H)]
    (ΔH : (IsKilling.rootSystem aH).Base) (j : ΔH.support → a.root)
    (ha : aH ≤ a.comap (homLieHom f hf))
    (hcoroot : ∀ α : ΔH.support, homLieHom f hf
      ((IsKilling.rootSystem aH).coroot α : GroupLieAlgebra (Chart F) H) =
        (IsKilling.coroot (j α).val : GroupLieAlgebra (Chart E) G))
    (X₀ : aH) (c : a ≃ₗ[ℝ] V) (cH : aH ≃ₗ[ℝ] W)
    (ℓ : B →* Multiplicative V)
    (hℓ : ContMDiff (Chart EB) (Chart V) ∞ (fun b ↦ (ℓ b).toAdd)) :
    ∀ (B_H : Subgroup H) (hB_H : B_H ≤ B.comap f),
    let fB := (f.subgroupComap B).comp (Subgroup.inclusion hB_H)
    ∀ [ChartedSpace EH B_H] [LieGroup (Chart EH) ∞ B_H]
      [Finite (B_H ⧸ Subgroup.connectedComponentOfOne B_H)]
      (hBH : ContMDiff (Chart EH) (Chart F) ∞ B_H.subtype)
      (hBHi : Function.Injective (homLieHom B_H.subtype hBH))
      (ℓH : B_H →* Multiplicative W),
    ContMDiff (Chart EH) (Chart W) ∞ (fun b ↦ (ℓH b).toAdd) →
    let i := homLieHom B.subtype hB
    let iH := homLieHom B_H.subtype hBH
    iH.toLinearMap.range = aH.toSubmodule ⊔
      (⨆ α : {α : aH.root // 0 < α.1 X₀}, (rootSpace aH (α.1.1 : aH → ℝ)).toSubmodule) →
    (∀ X : GroupLieAlgebra (Chart EB) B, ∀ hX : i X ∈ a,
      mfderiv (Chart EB) (Chart V) (fun b ↦ (ℓ b).toAdd) 1 X = c ⟨i X, hX⟩) →
    (∀ X : GroupLieAlgebra (Chart EH) B_H, ∀ hX : iH X ∈ aH,
      mfderiv (Chart EH) (Chart W) (fun b ↦ (ℓH b).toAdd) 1 X = cH ⟨iH X, hX⟩) →
    ∃ d : W →L[ℝ] V, Function.Injective d ∧
      (∀ x : aH, (c.symm (d (cH x)) : GroupLieAlgebra (Chart E) G) =
        homLieHom f hf (x : GroupLieAlgebra (Chart F) H)) ∧
      (∀ α : ΔH.support, d (cH ((IsKilling.rootSystem aH).coroot α)) = c (IsKilling.coroot (j α).1)) ∧
      ∀ b : B_H, d (ℓH b).toAdd = (ℓ (fB b)).toAdd := by
  intro B_H hB_H fB _ _ _ hBH hBHi ℓH hℓH i iH hR hCartan hCartanH
  let u := (homLieHom f hf).toLinearMap.comp aH.toSubmodule.subtype
  have hCartanImage (x : aH) : u x ∈ a := ha x.property
  let e := u.codRestrict a.toSubmodule hCartanImage
  have hei : Function.Injective e := fun x y hxy ↦
    Subtype.ext (hfi (congrArg Subtype.val hxy))
  let d := (c.toLinearMap.comp (e.comp cH.symm.toLinearMap)).toContinuousLinearMap
  refine ⟨d, c.injective.comp (hei.comp cH.symm.injective), ?_, ?_, ?_⟩
  · intro x
    change (c.symm (c (e (cH.symm (cH x)))) : GroupLieAlgebra (Chart E) G) = _
    rw [c.symm_apply_apply, cH.symm_apply_apply] <;> rfl
  · intro α
    change c (e (cH.symm (cH ((IsKilling.rootSystem aH).coroot α)))) = _
    rw [cH.symm_apply_apply]
    exact congrArg c (Subtype.ext (hcoroot α))
  · intro b
    have hβs : ContMDiff (Chart EH) (Chart EB) ∞ fB := by
      apply TauCeti.Lie.contMDiff_of_continuous_monoidHom fB
      apply continuous_induced_rng.mpr
      exact hf.continuous.comp hBH.continuous
    have hjβ (X : GroupLieAlgebra (Chart EH) B_H) :
        i (homLieHom fB hβs X) = homLieHom f hf (iH X) := by
      have hleft := homLieDifferential_comp fB B.subtype hβs hB
      have hright := homLieDifferential_comp B_H.subtype f hBH hf
      rw [show B.subtype.comp fB = f.comp B_H.subtype from rfl, hright] at hleft
      exact (DFunLike.congr_fun hleft X).symm
    symm
    refine originalBorel_vectorCharacter_pullback_eq_of_cartan (Chart EH) (Chart EB)
      iH hBHi aH X₀ hR fB hβs ℓ ℓH hℓ hℓH d ?_ b
    intro X hX
    have hY : i (homLieHom fB hβs X) ∈ a := (hjβ X).symm ▸ hCartanImage ⟨iH X, hX⟩
    have hc : c ⟨i (homLieHom fB hβs X), hY⟩ = d (cH ⟨iH X, hX⟩) := by
      change c ⟨i (homLieHom fB hβs X), hY⟩ = c (e (cH.symm (cH ⟨iH X, hX⟩)))
      rw [cH.symm_apply_apply]
      exact congrArg c (Subtype.ext (hjβ X))
    exact (hCartan _ hY).trans (hc.trans (congrArg d (hCartanH X hX)).symm)

end Langlands.RealCoveringGroups
