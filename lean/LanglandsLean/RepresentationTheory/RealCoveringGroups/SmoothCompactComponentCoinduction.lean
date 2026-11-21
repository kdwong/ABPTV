import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicitySummands
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSubrepresentationDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactTypeLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum

/-!
# Smoothness and level under compact coinduction

Home node: `unitary_shimura.smooth_compact_component_coinduction`.

Smoothness is tested in the restricted atlas on the open subgroup.
The finite Cartan evaluations identify the coinduced orbit map with
inducing orbit maps composed with conjugation.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open Representation
open scoped ContDiff Manifold

local instance (priority := 25) coindRealModule
    (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance (priority := 25) coindRealScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

variable {G U E B : Type*} [Group G] [AddCommGroup U] [Module ℂ U]
  (A K H : Subgroup G) (hHK : H ≤ K) (σ : Representation ℂ H U)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace B]
  {I : ModelWithCorners ℝ E B}
  [TopologicalSpace ↥K] [ChartedSpace B ↥K] [LieGroup I ∞ ↥K]
  [Fintype ↥(A ⊓ K)] [hopen : Fact (IsOpen (H.subgroupOf K : Set K))]
  [(H.subgroupOf K).Normal]

attribute [local instance] openSubgroupChartedSpace

local notation "S" => H.subgroupOf K
local notation "M" => (A ⊓ K)
set_option quotPrecheck false in
local notation "O" => (⟨(S : Set K), hopen.out⟩ : TopologicalSpace.Opens K)
local notation "iH" => Subgroup.inclusion hHK
local notation "iM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
local notation "eH" => Subgroup.subgroupOfEquivOfLe hHK
set_option quotPrecheck false in
local notation "σH" => σ.comp (eH).toMonoidHom
local notation "V" => coindV iH σ
local notation "π" => coind iH σ

set_option backward.isDefEq.respectTransparency false in
/-- Coinduction along the inclusion of an open normal subgroup is smooth
when the inducing representation is smooth in the restricted atlas and the
finite Cartan intersection supplies representatives of the cosets.

Blueprint: unitary_shimura.smooth_compact_component_coinduction
-/
theorem isSmoothFiniteRepresentation_coind_of_open_normal
    (hprod : ∀ k : K, ∃ m : ↥M, ∃ h : H, (m : G) * (h : G) = (k : G))
    (hU : Module.Finite ℂ U) (hV : Module.Finite ℂ V)
    (hσ : IsSmoothFiniteRepresentation (I := I) hU σH) :
    IsSmoothFiniteRepresentation (I := I) hV π := by
  let := hU
  let := hV
  let FU := Fin (Module.finrank ℂ U) → ℂ
  let FV := Fin (Module.finrank ℂ V) → ℂ
  let eU : U ≃ₗ[ℂ] FU := (Module.finBasis ℂ U).equivFun
  let eV : V ≃ₗ[ℂ] FV := (Module.finBasis ℂ V).equivFun
  let R := coindEvaluationOnCartan A K H hHK σ
  have hR : Function.Injective R := coindEvaluationOnCartan_injective A K H hHK σ hprod
  let L : FV →ₗ[ℂ] (↥M → FU) :=
    LinearMap.pi (fun m ↦ eU.toLinearMap.comp ((LinearMap.proj m).comp
      (R.comp eV.symm.toLinearMap)))
  have hL : Function.Injective L := by
    intro a b h
    apply eV.symm.injective
    apply hR
    funext m
    exact eU.injective (congrFun h m)
  obtain ⟨P, hP⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  let PC : (↥M → FU) →L[ℝ] FV := (P.restrictScalars ℝ).toContinuousLinearMap
  have hcoords := (isSmoothFiniteRepresentation_iff_contMDiff hU σH eU).mp hσ
  have hS (F : V) :
      ContMDiff I 𝓘(ℝ, FV) ∞ (fun s : S ↦ eV (π (s : K) F)) := by
    have hls : ContMDiff I 𝓘(ℝ, ↥M → FU) ∞
        (fun s : S ↦ L (eV (π (s : K) F))) := by
      apply contMDiff_pi_space.mpr
      intro m
      let η (s : S) : S := ⟨iM m * (s : K) * (iM m)⁻¹,
        (inferInstance : (H.subgroupOf K).Normal).conj_mem _ s.property (iM m)⟩
      have hη : ContMDiff I I ∞ η := by
        apply (ContMDiff.subtypeVal_comp_iff O _).mp
        change ContMDiff I I ∞ (fun s : S ↦ iM m * (s : K) * (iM m)⁻¹)
        exact (contMDiff_const.mul (contMDiff_subtype_val (U := O))).mul contMDiff_const
      have he :
          (fun s : S ↦ L (eV (π (s : K) F)) m) =
            fun s : S ↦ eU (σH (η s) (F.val (iM m))) := by
        funext s
        have heval : L (eV (π (s : K) F)) m = eU (F.val (iM m * (s : K))) := by
          change eU ((R (eV.symm (eV (π (s : K) F)))) m) = _
          rw [eV.symm_apply_apply]
          rfl
        rw [heval]
        have hm : iH (eH (η s)) * iM m = iM m * (s : K) := by
          change (iM m * (s : K) * (iM m)⁻¹) * iM m = _
          rw [inv_mul_cancel_right]
        rw [← hm, F.property]
        rfl
      rw [he]
      exact (hcoords (F.val (iM m))).comp hη
    have he : (fun s : S ↦ eV (π (s : K) F)) =
        fun s : S ↦ PC (L (eV (π (s : K) F))) := by
      funext s
      have h := congrArg (fun f : FV →ₗ[ℂ] FV ↦ f (eV (π (s : K) F))) hP
      exact h.symm
    rw [he]
    exact PC.contMDiff.comp hls
  apply (isSmoothFiniteRepresentation_iff_contMDiff hV π eV).mpr
  intro F k
  have hk : ContMDiff I 𝓘(ℝ, FV) ∞ (fun s : S ↦ eV (π ((s : K) * k) F)) := by
    simpa only [map_mul, Module.End.mul_apply] using hS (π k F)
  have hk' : ContMDiffAt I 𝓘(ℝ, FV) ∞ (fun x : K ↦ eV (π (x * k) F)) (1 : K) :=
    (contMDiffAt_subtype_iff (U := O) (x := (1 : S))).mp (hk 1)
  have ht : ContMDiffAt I I ∞ (fun x : K ↦ x * k⁻¹) k :=
    (contMDiff_id.mul contMDiff_const).contMDiffAt
  have hf := hk'.comp_of_eq ht (mul_inv_cancel k)
  simpa only [Function.comp_def, inv_mul_cancel_right] using hf


omit [LieGroup I ∞ ↥K] [Fintype ↥(A ⊓ K)] [(H.subgroupOf K).Normal] in
set_option backward.isDefEq.respectTransparency false in
/-- The level of coinduction is bounded by the inducing level if the Cartan
intersection conjugates each prescribed rotation up to parameter reversal.

Blueprint: unitary_shimura.smooth_compact_component_coinduction
-/
theorem hasRepresentationLevelAtMost_coind_of_signed_rotations
    {ι : Type*}
    (hprod : ∀ k : K, ∃ m : ↥M, ∃ h : H, (m : G) * (h : G) = (k : G))
    (hU : Module.Finite ℂ U) (hV : Module.Finite ℂ V)
    (hσ : IsSmoothFiniteRepresentation (I := I) hU σH)
    (hπ : IsSmoothFiniteRepresentation (I := I) hV π)
    (η : ι → ℝ → S) (hη : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (η i))
    (hη₀ : ∀ i, η i 0 = 1)
    (hconj : ∀ (m : ↥M) i,
      (∀ t, iM m * (η i t : K) * (iM m)⁻¹ = (η i t : K)) ∨
      (∀ t, iM m * (η i t : K) * (iM m)⁻¹ = (η i (-t) : K)))
    (c : ℝ)
    (hlevel : HasRepresentationLevelAtMost hU σH hσ
      (fun i ↦ rootCompactGenerator (η i) (hη₀ i)) c) :
    HasRepresentationLevelAtMost hV π hπ
      (fun i ↦ rootCompactGenerator (fun t ↦ (η i t : K))
        (congrArg Subtype.val (hη₀ i))) c := by
  let γ (i : ι) (t : ℝ) : K := η i t
  have hγ (i : ι) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i) :=
    (contMDiff_subtype_val (U := O)).comp (hη i)
  have hγ₀ (i : ι) : γ i 0 = 1 := congrArg Subtype.val (hη₀ i)
  let R := coindEvaluationOnCartan A K H hHK σ
  have hR : Function.Injective R := coindEvaluationOnCartan_injective A K H hHK σ hprod
  refine ⟨hlevel.1, fun i b hb ↦ ?_⟩
  let T := imaginaryFiniteRepresentationDifferential hV π hπ (rootCompactGenerator (γ i) (hγ₀ i))
  change T.HasEigenvalue b at hb
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp hb)
  have hev : T v = b • v := Module.End.mem_eigenspace_iff.mp hv
  have hvR : ∃ m : ↥M, R v m ≠ 0 := by
    by_contra! hz
    apply hv₀
    apply hR
    rw [map_zero]
    exact funext hz
  obtain ⟨m, hm⟩ := hvR
  let F : V →ₗ[ℂ] U := (LinearMap.proj m).comp R
  have hF : F v ≠ 0 := hm
  have hcov (η' : ℝ → S)
      (h : ∀ t, iM m * γ i t * (iM m)⁻¹ = (η' t : K)) (t : ℝ) (w : V) :
      F (π (γ i t) w) = σH (η' t) (F w) := by
    change w.val (iM m * γ i t) = σ (eH (η' t)) (w.val (iM m))
    have he : iM m * γ i t = iH (eH (η' t)) * iM m :=
      mul_inv_eq_iff_eq_mul.mp (h t)
    rw [he, w.property]
  rcases hconj m i with h | h
  · have he := imaginaryFiniteRepresentationDifferential_intertwines_of_curves
      hV hU π σH hπ hσ (γ i) (η i) (hγ i) (hη i) (hγ₀ i) (hη₀ i) F (hcov (η i) h) v
    change F (T v) = _ at he
    rw [hev, map_smul] at he
    exact hlevel.2 i b (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr he.symm, hF⟩)
  · have he := imaginaryFiniteRepresentationDifferential_intertwines_of_curves
      hV hU π σH hπ hσ (γ i) (fun t ↦ η i (-t)) (hγ i)
      ((hη i).comp contDiff_neg.contMDiff) (hγ₀ i)
      (by simpa only [neg_zero] using hη₀ i) F (hcov (fun t ↦ η i (-t)) h) v
    change F (T v) = _ at he
    rw [hev, map_smul, rootCompactGenerator_reverse (η i) (hη i) (hη₀ i),
      imaginaryFiniteRepresentationDifferential_neg, LinearMap.neg_apply] at he
    have he' : imaginaryFiniteRepresentationDifferential hU σH hσ
        (rootCompactGenerator (η i) (hη₀ i)) (F v) = (-b) • F v := by
      rw [neg_smul, he, neg_neg]
    have hh := hlevel.2 i (-b) (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr he', hF⟩)
    simpa only [norm_neg] using hh

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

omit [LieGroup I ∞ ↥K] in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth subrepresentation inherits the level bound of its ambient
representation along every specified family of compact generators.

Blueprint: unitary_shimura.smooth_compact_component_coinduction
-/
theorem hasRepresentationLevelAtMost_of_injective_intertwining
    {ι : Type*} {μ : Representation ℂ K Y} {τ : Representation ℂ K X}
    (hV : Module.Finite ℂ Y) (hX : Module.Finite ℂ X)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hτ : IsSmoothFiniteRepresentation (I := I) hX τ)
    (j : IntertwiningMap τ μ) (hj : Function.Injective j)
    (Z : ι → GroupLieAlgebra I K) (c : ℝ)
    (h : HasRepresentationLevelAtMost hV μ hμ Z c) :
    HasRepresentationLevelAtMost hX τ hτ Z c :=
  h.of_injective_intertwining j hj

set_option quotPrecheck false in
local notation "W[" L "]" =>
  ↥(L ⊓ Subgroup.normalizer (A : Set G)) ⧸ A.subgroupOf (L ⊓ Subgroup.normalizer (A : Set G))
local notation "sph[" L "," r "]" =>
  compactMultiplicityRepresentation (μ := r) (trivial_comp_cartan_inclusion A L)

omit [LieGroup I ∞ ↥K] [Fintype ↥(A ⊓ K)] in
set_option backward.isDefEq.respectTransparency false in
/-- An irreducible Weyl multiplicity of a smooth semisimple compact module
of bounded level is realized by an irreducible smooth summand of the same
level bound.

Blueprint: unitary_shimura.smooth_compact_component_coinduction
-/
theorem exists_smooth_bounded_sphericalMultiplicity_summand_of_pullback
    {Q F ι : Type*} [Group Q] [AddCommGroup F] [Module ℂ F]
    (μ : Representation ℂ K Y) [IsSemisimpleRepresentation μ]
    (hY : Module.Finite ℂ Y) (hμ : IsSmoothFiniteRepresentation (I := I) hY μ)
    (Z : ι → GroupLieAlgebra I K) (c : ℝ) (hlevel : HasRepresentationLevelAtMost hY μ hμ Z c)
    (q : Q →* W[K]) (hq : Function.Surjective q) (t : Representation ℂ Q F)
    (e : Representation.Equiv ((sph[K, μ]).comp q) t) [IsIrreducible t] :
    ∃ P : Submodule (MonoidAlgebra ℂ ↥K) μ.asModule,
      let τ := Representation.ofModule (k := ℂ) (G := K) P
      IsIrreducible τ ∧
      ∃ (hS : Module.Finite ℂ (RestrictScalars ℂ (MonoidAlgebra ℂ ↥K) (↥P)))
        (hτ : IsSmoothFiniteRepresentation (I := I) hS τ),
        HasRepresentationLevelAtMost hS τ hτ Z c ∧
        Nonempty (Representation.Equiv ((sph[K, τ]).comp q) t) := by
  obtain ⟨P, hS, j, p, hp, he⟩ :=
    exists_sphericalMultiplicity_equiv_irreducible_summand_of_pullback A K (μ := μ) q hq t e
  let τ := Representation.ofModule (k := ℂ) (G := K) P
  have hj : Function.Injective j := (show Function.LeftInverse p j from hp).injective
  let := hY
  let hU := Module.Finite.of_injective j.toLinearMap hj
  have hτ := isSmoothFiniteRepresentation_of_injective_intertwining hY hU μ τ hμ
    j.toLinearMap hj (j.isIntertwining τ μ)
  exact ⟨P, hS, hU, hτ,
    hasRepresentationLevelAtMost_of_injective_intertwining K hY hU hμ hτ j hj Z c hlevel, he⟩

end Langlands.RealCoveringGroups
