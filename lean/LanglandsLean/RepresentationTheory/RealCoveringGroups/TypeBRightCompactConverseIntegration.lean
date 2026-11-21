import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactConverseLieAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactNormalizerTensor
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GenuinePeriodicHalfIntegralWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteEndpointGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteRotationKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteMonodromy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerWeylReflectionComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteIntegratedRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalFinitePullbackDifferential
import Mathlib.GroupTheory.Perm.Sign

/-!
# Integration to the actual right compact double cover

The coordinate quarter rotations generate the actual finite monomial
normalizer: their permutation images generate the symmetric group, and
their squares generate the actual covering Cartan. This file then uses
the graph of the prescribed Lie algebra action to descend the action to
the given compact double cover.

This is the full formal draft of the fixed integration obligation. It
constructs the normalizer generators, integrates the actual Lie action,
proves direct orthogonal-cover descent using the consecutive two-pi
endpoints, and obtains the genuine spectral bound of three halves.
Verification has not started.
-/

noncomputable section

open Matrix Module RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false
attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {n : ℕ} {R : Type*} [Group R] [TopologicalSpace R]
  [IsTopologicalGroup R] [T2Space R] [ConnectedSpace R]

local notation "J" => Fin (n + 1)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "Dₛ" => (diagonalSignsToSpecialOrthogonal (ι := J)).range
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥S)

variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hp : IsCoveringMap (C.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

local notation "Nᵣ" => typeBRightCompactNormalizer C
local notation "Dᵣ" => (typeBRightCompactNormalizerPermutation C).ker
local notation "Γ" => C.preimage Dₛ
local notation "wᵣ" => typeBRightCompactNormalizerPermutation C

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- Any root-plane family containing every ordered coordinate pair has
quarter lifts generating the full actual right normalizer, provided its
actual two-pi rotations are the nonidentity covering scalar. -/
theorem typeBRightCompactQuarter_generates_of_all_pairs
    {ι : Type*} (hn : 1 ≤ n) (e : ι → U)
    (hsurj : ∀ i j : J, i ≠ j → ∃ α, e α (.inl 0) = i ∧ e α (.inl 1) = j)
    (q : ι → Nᵣ)
    (hq : ∀ α, (q α).val = typeACoveredCompactPlaneRotation C hp (e α) (Real.pi / 2))
    (hperm : ∀ α, wᵣ (q α) = Equiv.swap (e α (.inl 0)) (e α (.inl 1)))
    (hfull : ∀ α, typeACoveredCompactPlaneRotation C hp (e α) (2 * Real.pi) = C.z) :
    Subgroup.closure (Set.range q) = ⊤ := by
  classical
  let H := Subgroup.closure (Set.range q)
  let c := typeBRightCompactNormalizerCartanEquiv C
  let jΓ : Γ →* Nᵣ := Subgroup.inclusion (typeBRightCompactCartan_le_normalizer C)
  have hsq (α : ι) : q α ^ 2 ∈ Dᵣ := by
    change wᵣ (q α ^ 2) = 1
    rw [map_pow, hperm, pow_two, Equiv.swap_mul_self]
  let m (α : ι) : Γ := c ⟨q α ^ 2, hsq α⟩
  have hm (α : ι) : (m α : R) = typeACoveredCompactPlaneRotation C hp (e α) Real.pi := by
    change (typeBRightCompactNormalizerCartanEquiv C ⟨q α ^ 2, hsq α⟩ : R) = _
    rw [typeBRightCompactNormalizerCartanEquiv_val]
    change (q α : R) ^ 2 = _
    rw [hq, pow_two, ← typeACoveredCompactPlaneRotation_add]
    congr 1
    ring
  have hmgen : Subgroup.closure (Set.range m) = ⊤ :=
    typeA_covered_halfRotations_generate C hp e hsurj m hm hfull hn
  have hjm (α : ι) : jΓ (m α) = q α ^ 2 := by
    apply Subtype.ext
    change (typeBRightCompactNormalizerCartanEquiv C ⟨q α ^ 2, hsq α⟩ : R) = _
    exact typeBRightCompactNormalizerCartanEquiv_val C _
  have hΓH : Subgroup.closure (Set.range m) ≤ H.comap jΓ := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨α, rfl⟩
    change jΓ (m α) ∈ H
    rw [hjm]
    exact H.pow_mem (Subgroup.subset_closure ⟨α, rfl⟩) 2
  have hD : Dᵣ ≤ H := by
    intro g hg
    let d : Dᵣ := ⟨g, hg⟩
    have htop : c d ∈ Subgroup.closure (Set.range m) := by
      rw [hmgen]
      exact Subgroup.mem_top _
    have hj : jΓ (c d) ∈ H := hΓH htop
    have heq : jΓ (c d) = g := by
      apply Subtype.ext
      exact typeBRightCompactNormalizerCartanEquiv_val C d
    simpa only [heq] using hj
  have hwgen : Subgroup.closure (Set.range fun α ↦ wᵣ (q α)) = ⊤ := by
    have hswap : {σ : Equiv.Perm J | σ.IsSwap} ⊆
        Subgroup.closure (Set.range fun α ↦ wᵣ (q α)) := by
      rintro _ ⟨i, j, hij, rfl⟩
      obtain ⟨α, hi, hj⟩ := hsurj i j hij
      apply Subgroup.subset_closure
      refine ⟨α, ?_⟩
      change wᵣ (q α) = Equiv.swap i j
      rw [hperm α, hi, hj]
    have hle := (Subgroup.closure_le _).mpr hswap
    rw [Equiv.Perm.closure_isSwap] at hle
    exact top_unique hle
  apply closure_eq_top_of_generating_quotient Dᵣ q hD
  let w := typeBRightCompactWeylEquiv C
  apply Subgroup.map_injective (f := w.toMonoidHom) w.injective
  have hwtop : Subgroup.map w.toMonoidHom (⊤ : Subgroup (Nᵣ ⧸ Dᵣ)) = ⊤ :=
    Subgroup.map_top_of_surjective w.toMonoidHom w.surjective
  rw [MonoidHom.map_closure, ← Set.range_comp, hwtop]
  change Subgroup.closure (Set.range fun α ↦
    typeBRightCompactWeylEquiv C (QuotientGroup.mk (q α))) = ⊤
  simpa only [typeBRightCompactWeylEquiv_mk] using hwgen

section SpinQuarterGenerators

variable [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  (E : R ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
  (hz : (E C.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
  (hx : ∀ r, (C.proj r).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (E r) : Module.End ℝ (Fin (n + 1) → ℝ)))

include hz hx in
/-- All actual coordinate-plane quarter rotations may be chosen in the
right compact normalizer so that they generate that full normalizer. -/
theorem exists_typeBRightCompactQuarter_generators (hn : 1 ≤ n) :
    ∃ q : U → Nᵣ,
      (∀ e, (q e).val = typeACoveredCompactPlaneRotation C hp e (Real.pi / 2)) ∧
      (∀ e, wᵣ (q e) = Equiv.swap (e (.inl 0)) (e (.inl 1))) ∧
      Subgroup.closure (Set.range q) = ⊤ := by
  classical
  choose q hq hperm using fun e : U ↦ typeBRightCompactQuarter_rotation_data C hp e
  refine ⟨q, hq, hperm, ?_⟩
  exact typeBRightCompactQuarter_generates_of_all_pairs C hp hn id
    (fun i j hij ↦ exists_typeA_planeIndexEquiv i j hij) q hq hperm
    (fun e ↦ typeBCoveredCompactPlaneRotation_two_pi_eq_z C hp E hz hx e)

end SpinQuarterGenerators

section PeriodicCoverDescent

local notation "P" => Fin ((n + 1) / 2)

/-- Actual lifted rotations on disjoint consecutive planes commute for
all real parameters, by uniqueness of lifting conjugation through the
given orthogonal covering map. -/
theorem typeBRightCoveredConsecutiveRotations_commute
    (e : P → U)
    (he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
    (he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true))
    {i j : P} (hij : i ≠ j) (s t : ℝ) :
    Commute (typeACoveredCompactPlaneRotation C hp (e i) s)
      (typeACoveredCompactPlaneRotation C hp (e j) t) := by
  let g := typeACoveredCompactPlaneRotation C hp (e i) s
  let γ := typeACoveredCompactPlaneRotation C hp (e j)
  have hleft : Continuous (fun u : ℝ ↦ g * γ u * g⁻¹) :=
    (continuous_const.mul γ.continuous).mul continuous_const
  have he := hp.eq_of_comp_eq hleft γ.continuous
    (funext fun u ↦ by
      change C.proj (g * γ u * g⁻¹) = C.proj (γ u)
      rw [map_mul, map_mul, map_inv]
      change C.proj (typeACoveredCompactPlaneRotation C hp (e i) s) *
          C.proj (typeACoveredCompactPlaneRotation C hp (e j) u) *
          (C.proj (typeACoveredCompactPlaneRotation C hp (e i) s))⁻¹ =
        C.proj (typeACoveredCompactPlaneRotation C hp (e j) u)
      simp only [typeACoveredCompactPlaneRotation_proj]
      rw [(typeA_consecutivePlaneRotations_commute e he₀ he₁ hij s u).eq,
        mul_inv_cancel_right])
    (a := (0 : ℝ)) (by simp [γ])
  exact mul_inv_eq_iff_eq_mul.mp (congrFun he t)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- A connected cover of the actual compact double cover is injective
when an injective pair agrees with the finite-normalizer action at the
endpoints of periodic consecutive rotations. The endpoint test uses
ordinary rank-one matrix homomorphisms; no double cover of their ambient
matrix group is assumed. -/
theorem injective_typeBRightCompact_cover_of_periodic_endpoints
    {H A G EG HG M : Type*}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [ConnectedSpace H]
    [Group A] [Group G] [TopologicalSpace G] [Group M]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
    (q : H →* R) (hq : IsCoveringMap (q : H → R)) (hqs : Function.Surjective q)
    (f : H →* A) (hpair : Function.Injective (fun x ↦ (q x, f x)))
    (e : P → U)
    (he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
    (he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true))
    (η : P → ContinuousMap ℝ H) (hη₀ : ∀ i, η i 0 = 1)
    (hηadd : ∀ i s t, η i (s + t) = η i s * η i t)
    (hηproj : ∀ i t, q (η i t) = typeACoveredCompactPlaneRotation C hp (e i) t)
    (hηperiod : ∀ i, η i (4 * Real.pi) = 1)
    (p : R →* G) (Φ : P → RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (Φ i))
    (hΦinj : ∀ i, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (Φ i) 1))
    (hΦproj : ∀ i t, p (typeACoveredCompactPlaneRotation C hp (e i) t) = Φ i (sl2Rotation t))
    (hdiag : ∀ i j, j ≠ i → ∀ s t : ℝ, Commute (Φ j (sl2Rotation t)) (Φ i (sl2Diagonal s)))
    (j : M →* R) (hj : Function.Injective j) (δ : M →* A) (m : P → M)
    (hendpoint : ∀ i, q (η i Real.pi) = j (m i))
    (haction : ∀ i, f (η i Real.pi) = δ (m i)) : Function.Injective q := by
  let qSO := C.proj.comp q
  have hloc : IsLocalHomeomorph (qSO : H → Matrix.specialOrthogonalGroup J ℝ) :=
    hp.isLocalHomeomorph.comp hq.isLocalHomeomorph
  have hsurj : Function.Surjective qSO := C.surjective.comp hqs
  have hcoverSO : IsCoveringMap (qSO : H → Matrix.specialOrthogonalGroup J ℝ) :=
    LieGroups.isCoveringMap_hom_of_isLocalHomeomorph qSO hloc hsurj
  have hSOproj (i : P) (t : ℝ) : qSO (η i t) = typeACompactPlaneRotation (e i) t := by
    rw [show qSO (η i t) = C.proj (q (η i t)) from rfl, hηproj,
      typeACoveredCompactPlaneRotation_proj]
  have hkerSO : qSO.ker ≤ Subgroup.closure (Set.range fun z : P × ℝ ↦ η z.1 z.2) :=
    specialOrthogonal_cover_ker_le_consecutive_rotations qSO hcoverSO hsurj
      e he₀ he₁ η hη₀ hηadd hSOproj hηperiod
  have hker : q.ker ≤ Subgroup.closure (Set.range fun z : P × ℝ ↦ η z.1 z.2) := by
    refine (show q.ker ≤ qSO.ker from ?_).trans hkerSO
    intro x hx
    change C.proj (q x) = 1
    rw [MonoidHom.mem_ker.mp hx, map_one]
  let r (i : P) : Multiplicative ℝ →* H :=
    { toFun t := η i t.toAdd
      map_one' := hη₀ i
      map_mul' := hηadd i }
  have hrange : Subgroup.closure (Set.range fun z : P × ℝ ↦ η z.1 z.2) =
      ⨆ i, (r i).range := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨⟨i, t⟩, rfl⟩
      exact le_iSup (fun j ↦ (r j).range) i ⟨Multiplicative.ofAdd t, rfl⟩
    · refine iSup_le fun i ↦ ?_
      rintro _ ⟨t, rfl⟩
      exact Subgroup.subset_closure ⟨(i, t.toAdd), rfl⟩
  have hkerT : q.ker ≤ ⨆ i, (r i).range := by rwa [hrange] at hker
  have hproj (i : P) (t : ℝ) : p (q (r i (Multiplicative.ofAdd t))) = Φ i (sl2Rotation t) := by
    rw [show r i (Multiplicative.ofAdd t) = η i t from rfl, hηproj, hΦproj]
  have hcomm : Pairwise fun i j ↦ ∀ s t, Commute (q (r i s)) (q (r j t)) := by
    intro i j hij s t
    change Commute (q (η i s.toAdd)) (q (η j t.toAdd))
    rw [hηproj, hηproj]
    exact typeBRightCoveredConsecutiveRotations_commute C hp e he₀ he₁ hij s.toAdd t.toAdd
  obtain ⟨_, hEnd⟩ := compact_rotation_group_and_kernel_endpoints q hq p Φ hΦ hΦinj r
    hproj (fun i ↦ (η i).continuous) hηperiod hcomm hdiag
  have hkernelEndpoints : q.ker ≤
      Subgroup.closure (Set.range fun i ↦ r i (Multiplicative.ofAdd Real.pi)) :=
    (le_inf hkerT le_rfl).trans hEnd
  exact injective_of_kernel_in_endpointSubgroup q f hpair j hj δ
    (fun i ↦ η i Real.pi) m hendpoint haction hkernelEndpoints

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The kernel of a connected cover of the actual right compact group
is contained in the subgroup generated by its consecutive two-pi endpoints
when the lifted rotations have period four pi. No ambient special linear
group is used. -/
theorem typeBRightCompact_cover_kernel_le_twoPi_endpoints
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [ConnectedSpace H]
    (q : H →* R) (hq : IsCoveringMap (q : H → R)) (hqs : Function.Surjective q)
    (e : P → U)
    (he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
    (he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true))
    (η : P → ContinuousMap ℝ H) (hη₀ : ∀ i, η i 0 = 1)
    (hηadd : ∀ i s t, η i (s + t) = η i s * η i t)
    (hηproj : ∀ i t, q (η i t) = typeACoveredCompactPlaneRotation C hp (e i) t)
    (hηperiod : ∀ i, η i (4 * Real.pi) = 1) :
    q.ker ≤ Subgroup.closure (Set.range fun i ↦ η i (2 * Real.pi)) := by
  classical
  let qSO := C.proj.comp q
  have hloc : IsLocalHomeomorph (qSO : H → Matrix.specialOrthogonalGroup J ℝ) :=
    hp.isLocalHomeomorph.comp hq.isLocalHomeomorph
  have hsurj : Function.Surjective qSO := C.surjective.comp hqs
  have hcoverSO : IsCoveringMap (qSO : H → Matrix.specialOrthogonalGroup J ℝ) :=
    LieGroups.isCoveringMap_hom_of_isLocalHomeomorph qSO hloc hsurj
  have hSOproj (i : P) (t : ℝ) : qSO (η i t) = typeACompactPlaneRotation (e i) t := by
    rw [show qSO (η i t) = C.proj (q (η i t)) from rfl, hηproj,
      typeACoveredCompactPlaneRotation_proj]
  have hkerSO : qSO.ker ≤ Subgroup.closure (Set.range fun z : P × ℝ ↦ η z.1 z.2) :=
    specialOrthogonal_cover_ker_le_consecutive_rotations qSO hcoverSO hsurj
      e he₀ he₁ η hη₀ hηadd hSOproj hηperiod
  have hcomm : Pairwise fun i j ↦ ∀ s t : ℝ, Commute (η i s) (η j t) := by
    intro i j hij s t
    have hc := conjugate_lifted_plane_rotation_of_covering q hq (η j) (η j).continuous
      (hη₀ j) (η i s) true (fun u ↦ by
        simp only [if_true, hηproj]
        rw [(typeBRightCoveredConsecutiveRotations_commute C hp e he₀ he₁ hij s u).eq,
          mul_inv_cancel_right])
    exact mul_inv_eq_iff_eq_mul.mp (hc t)
  let r (i : P) : Multiplicative ℝ →* H :=
    { toFun t := η i t.toAdd
      map_one' := hη₀ i
      map_mul' := fun s t ↦ hηadd i s.toAdd t.toAdd }
  intro x hx
  have hqx : q x = 1 := MonoidHom.mem_ker.mp hx
  have hSOx : qSO x = 1 := by
    change C.proj (q x) = 1
    rw [hqx, map_one]
  obtain ⟨t, ht⟩ := exists_product_of_mem_rotationSubgroup
    (fun i s ↦ η i s) hη₀ hηadd hcomm (hkerSO (MonoidHom.mem_ker.mpr hSOx))
  have hprodSO : ((Finset.univ : Finset P).toList.map
      (fun i ↦ typeACompactPlaneRotation (e i) (t i))).prod = 1 := by
    have h := congrArg qSO ht
    simpa only [map_list_prod, List.map_map, Function.comp_def, hSOproj] using h.trans hSOx
  have hperiod := typeA_consecutivePlaneRotations_periods_of_product_eq_one
    e he₀ he₁ t hprodSO
  let HEnd := Subgroup.closure (Set.range fun i ↦ η i (2 * Real.pi))
  have hmem (i : P) : η i (t i) ∈ HEnd := by
    obtain ⟨m, hm⟩ := hperiod i
    have harg : ((Multiplicative.ofAdd (2 * Real.pi)) ^ m).toAdd = t i := by
      change m • (2 * Real.pi) = t i
      simpa only [zsmul_eq_mul] using hm
    have hpow := map_zpow (r i) (Multiplicative.ofAdd (2 * Real.pi)) m
    change η i (((Multiplicative.ofAdd (2 * Real.pi)) ^ m).toAdd) =
      (η i (2 * Real.pi)) ^ m at hpow
    rw [harg] at hpow
    rw [hpow]
    exact HEnd.zpow_mem (Subgroup.subset_closure ⟨i, rfl⟩) m
  change x ∈ HEnd
  rw [← ht]
  apply HEnd.list_prod_mem
  intro y hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  exact hmem i

/-- Agreement with a subgroup representation on the actual consecutive
two-pi endpoints proves injectivity of the integrated cover. The argument
uses the actual orthogonal cover and applies also to its circle case. -/
theorem injective_typeBRightCompact_cover_of_twoPi_agreement
    {H A M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [ConnectedSpace H] [Group A] [Group M]
    (q : H →* R) (hq : IsCoveringMap (q : H → R)) (hqs : Function.Surjective q)
    (f : H →* A) (hpair : Function.Injective (fun x ↦ (q x, f x)))
    (e : P → U)
    (he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
    (he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true))
    (η : P → ContinuousMap ℝ H) (hη₀ : ∀ i, η i 0 = 1)
    (hηadd : ∀ i s t, η i (s + t) = η i s * η i t)
    (hηproj : ∀ i t, q (η i t) = typeACoveredCompactPlaneRotation C hp (e i) t)
    (hηperiod : ∀ i, η i (4 * Real.pi) = 1)
    (j : M →* R) (hj : Function.Injective j) (δ : M →* A) (m : P → M)
    (hendpoint : ∀ i, q (η i (2 * Real.pi)) = j (m i))
    (haction : ∀ i, f (η i (2 * Real.pi)) = δ (m i)) : Function.Injective q :=
  injective_of_kernel_in_endpointSubgroup q f hpair j hj δ
    (fun i ↦ η i (2 * Real.pi)) m hendpoint haction
    (typeBRightCompact_cover_kernel_le_twoPi_endpoints C hp q hq hqs
      e he₀ he₁ η hη₀ hηadd hηproj hηperiod)

end PeriodicCoverDescent

section ActualLieIntegration

local notation "P" => Fin ((n + 1) / 2)

local instance rightIntegrationRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

private theorem rightIntegration_rotation_nat_mul
    {K : Type*} [Group K] (γ : ℝ → K) (h₀ : γ 0 = 1)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t) (m : ℕ) (t : ℝ) :
    γ ((m : ℝ) * t) = γ t ^ m := by
  induction m with
  | zero => simpa using h₀
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, hadd, ih, pow_succ]

private def rightIntegration_realScalarLieHom
    {A V : Type*} [LieRing A] [LieAlgebra ℝ A]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (D : A →ₗ⁅ℝ⁆ Module.End ℂ V) :
    letI : Algebra ℝ (Module.End ℂ V) := Algebra.compHom _ Complex.ofRealHom
    A →ₗ⁅ℝ⁆ Module.End ℂ V := by
  have hDa (X Y : A) : D (X + Y) = D X + D Y := D.map_add X Y
  have hDs (r : ℝ) (X : A) : D (r • X) = (r : ℂ) • D X := by
    calc
      _ = r • D X := D.map_smul r X
      _ = _ := by
        apply LinearMap.ext
        intro v
        change r • (D X v) = (r : ℂ) • (D X v)
        exact (IsScalarTower.algebraMap_smul ℂ r (D X v)).symm
  have hDb (X Y : A) : D ⁅X, Y⁆ = ⁅D X, D Y⁆ := D.map_lie X Y
  letI : Algebra ℝ (Module.End ℂ V) := Algebra.compHom _ Complex.ofRealHom
  exact
    { toFun := fun X ↦ D X
      map_add' := hDa
      map_smul' := by intro r X; exact hDs r X
      map_lie' := by intro X Y; exact hDb X Y }

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2700000 in
/-- A prescribed petite coordinate Lie action with its actual normalizer
quarter action integrates and descends to the given connected compact
orthogonal double cover. The resulting smooth representation has the
prescribed differential, full normalizer restriction, and plane bound two. -/
theorem exists_typeBRightCompact_extension_of_coordinate_lieHom
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∀ (D : GroupLieAlgebra Iᵣ R →ₗ⁅ℝ⁆ Module.End ℂ V)
      (τ : Representation ℂ Nᵣ V) (q : U → Nᵣ)
      (hq : ∀ e, (q e).val = typeACoveredCompactPlaneRotation C hp e (Real.pi / 2))
      (hqgen : Subgroup.closure (Set.range q) = ⊤)
      (A B : U → Module.End ℂ V)
      (hA : ∀ e, A e * A e = -1) (hB : ∀ e, B e * B e = 1)
      (hAB : ∀ e, Commute (A e) (B e))
      (hD : ∀ e, D (rootCompactGenerator (I := Iᵣ)
        (typeACoveredCompactPlaneRotation C hp e)
        (typeACoveredCompactPlaneRotation_zero C hp e)) = A e * (B e - (1 / 2 : ℂ) • 1))
      (hτ : ∀ e, τ (q e) = ((Real.sqrt 2 : ℂ) / 2) • (B e * (1 + A e))),
      ∃ (μ : Representation ℂ R V) (hμ : IsSmoothFiniteRepresentation (I := Iᵣ) hV μ),
        μ.comp (Nᵣ).subtype = τ ∧
        (∀ X, finiteRepresentationDifferential hV μ hμ X = D X) ∧
        HasRepresentationLevelAtMost (I := Iᵣ) hV μ hμ
          (fun e : U ↦ rootCompactGenerator (I := Iᵣ)
            (typeACoveredCompactPlaneRotation C hp e)
            (typeACoveredCompactPlaneRotation_zero C hp e)) 2 := by
  classical
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  intro D τ q hq hqgen A B hA hB hAB hD hτ
  letI : Module.Finite ℂ V := hV
  let F₀ := Fin (finrank ℂ V) → ℂ
  let ev : V ≃ₗ[ℂ] F₀ := (Module.finBasis ℂ V).equivFun
  let γ := typeACoveredCompactPlaneRotation C hp
  let h₀ := typeACoveredCompactPlaneRotation_zero C hp
  let hadd := typeACoveredCompactPlaneRotation_add C hp
  let D' := rightIntegration_realScalarLieHom D
  obtain ⟨G, ρ, hρ, η, hη₀, hcover, hact, hdiff, hrot⟩ :=
    exists_integrated_petite_quarter_rotations (I := Iᵣ) (K := R) (ι := U) hV ev D'
      (fun e t ↦ γ e t)
      (fun e ↦ contMDiff_typeACoveredCompactPlaneRotation C hp e) h₀ hadd
      (fun e ↦ typeACoveredCompactPlaneRotation_four_pi C hp e)
      (Nᵣ).subtype Subtype.val_injective τ q hq A B hA hB hAB hD hτ
  let d := (letI : Algebra ℝ (Module.End ℂ V) := Algebra.compHom _ Complex.ofRealHom
    LieGroups.unitsLieAlgebraEquiv.symm.toLieHom.comp
      (complexContinuousEndLieEquiv.symm.toLieHom.comp
        (((ev.conjAlgEquiv ℂ).restrictScalars ℝ).toLieEquiv.toLieHom.comp D')))
  let E₀ := LieGroups.lieSubalgebraModelSubmodule (LieGroups.lieHomomorphismGraph d)
  let I₀ := 𝓘(ℝ, E₀)
  let π := G.sourceHom
  have hπloc : IsLocalDiffeomorph I₀ Iᵣ ∞ π := G.isLocalDiffeomorph_sourceHom
  letI : IsTopologicalGroup G.Carrier := topologicalGroup_of_lieGroup (I := I₀) (n := ∞)
  have hpair : Function.Injective (fun x ↦ (π x, ρ.asGroupHom x)) := by
    intro x y h
    apply G.presentation.injective
    apply Prod.ext
    · exact congrArg (fun z : R × (Module.End ℂ V)ˣ ↦ z.1) h
    · apply Units.ext
      apply ContinuousLinearMap.ext
      intro f
      obtain ⟨v, rfl⟩ := ev.surjective f
      have he : ρ x = ρ y := congrArg Units.val (congrArg Prod.snd h)
      change (G.targetHom x : F₀ →L[ℂ] F₀) (ev v) =
        (G.targetHom y : F₀ →L[ℂ] F₀) (ev v)
      rw [← hact, ← hact, he]
  have hdifferent (i : P) :
      typeAConsecutivePlaneEmbedding n (i, false) ≠
        typeAConsecutivePlaneEmbedding n (i, true) := fun h ↦
    Bool.noConfusion (congrArg Prod.snd ((typeAConsecutivePlaneEmbedding n).injective h))
  choose e he₀ he₁ using fun i : P ↦ exists_typeA_planeIndexEquiv
    (typeAConsecutivePlaneEmbedding n (i, false))
    (typeAConsecutivePlaneEmbedding n (i, true)) (hdifferent i)
  let η₀ (i : P) : ContinuousMap ℝ G.Carrier := ⟨η (e i), (hrot (e i)).1.continuous⟩
  have hqfour (u : U) : (q u : R) ^ 4 = γ u (2 * Real.pi) := by
    rw [hq, ← rightIntegration_rotation_nat_mul (γ u) (h₀ u) (hadd u) 4 (Real.pi / 2)]
    congr 1
    ring
  have hsource (i : P) : π (η₀ i (2 * Real.pi)) =
      (Nᵣ).subtype (q (e i) ^ 4) := by
    rw [show π (η₀ i (2 * Real.pi)) = γ (e i) (2 * Real.pi) from
      (hrot (e i)).2.2.1 (2 * Real.pi)]
    exact (hqfour (e i)).symm
  have haction (i : P) : ρ.asGroupHom (η₀ i (2 * Real.pi)) =
      τ.asGroupHom ((q (e i)) ^ 4) := by
    apply Units.ext
    change ρ (η (e i) (2 * Real.pi)) = τ (q (e i) ^ 4)
    rw [show (2 : ℝ) * Real.pi = (4 : ℕ) * (Real.pi / 2) by push_cast; ring,
      rightIntegration_rotation_nat_mul (η (e i)) (hη₀ (e i)) (hrot (e i)).2.1,
      map_pow, (hrot (e i)).2.2.2.2.1, map_pow]
  have hπinj : Function.Injective π :=
    injective_typeBRightCompact_cover_of_twoPi_agreement C hp π hcover
      G.sourceHom_surjective ρ.asGroupHom hpair e he₀ he₁ η₀
      (fun i ↦ hη₀ (e i)) (fun i ↦ (hrot (e i)).2.1)
      (fun i ↦ (hrot (e i)).2.2.1) (fun i ↦ (hrot (e i)).2.2.2.2.2.2)
      (Nᵣ).subtype Subtype.val_injective τ.asGroupHom
      (fun i ↦ q (e i) ^ 4) hsource haction
  have hπbij : Function.Bijective π := ⟨hπinj, G.sourceHom_surjective⟩
  let qe := MulEquiv.ofBijective π hπbij
  let qd := hπloc.diffeomorphOfBijective hπbij
  have hπinv : ContMDiff Iᵣ I₀ ∞ qe.symm := by
    have he : (qe.symm : R → G.Carrier) = qd.symm := by
      funext y
      exact hπinj ((qe.apply_symm_apply y).trans (qd.apply_symm_apply y).symm)
    rw [he]
    exact qd.contMDiff_invFun
  let μ : Representation ℂ R V := ρ.comp qe.symm.toMonoidHom
  have hμπ (y : G.Carrier) : μ (π y) = ρ y := by
    change ρ (qe.symm (qe y)) = ρ y
    rw [qe.symm_apply_apply]
  have hμ : IsSmoothFiniteRepresentation (I := Iᵣ) hV μ :=
    (isSmoothFiniteRepresentation_iff_contMDiff hV μ ev).mpr fun v ↦
      ((isSmoothFiniteRepresentation_iff_contMDiff hV ρ ev).mp hρ v).comp hπinv
  have hres : μ.comp (Nᵣ).subtype = τ := by
    apply MonoidHom.eq_of_eqOn_dense hqgen
    rintro _ ⟨u, rfl⟩
    change μ (q u).val = τ (q u)
    rw [hq, ← (hrot u).2.2.1 (Real.pi / 2), hμπ]
    exact (hrot u).2.2.2.2.1
  have hder (X : GroupLieAlgebra I₀ G.Carrier) : finiteRepresentationDifferential hV μ hμ
      (LieGroups.homLieDifferential (I := I₀) («J» := Iᵣ) π X) =
      finiteRepresentationDifferential hV ρ hρ X := by
    have hpull : μ.comp π = ρ := by
      apply DFunLike.ext
      intro y
      exact hμπ y
    simpa only [hpull] using
      (finiteRepresentationDifferential_comp_hom Iᵣ I₀ hV μ hμ π hπloc.contMDiff X).symm
  have hDμ (Y : GroupLieAlgebra Iᵣ R) : finiteRepresentationDifferential hV μ hμ Y = D Y := by
    obtain ⟨X, rfl⟩ := G.sourceDifferential_bijective.surjective Y
    exact (hder X).trans (hdiff X)
  refine ⟨μ, hμ, hres, hDμ, by norm_num, fun u z hz ↦ ?_⟩
  let Z := rootCompactGenerator (I := I₀) (η u) (hη₀ u)
  have he := hder Z
  rw [show LieGroups.homLieDifferential (I := I₀) («J» := Iᵣ) π Z = _ from
    (hrot u).2.2.2.1] at he
  have hIm : imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := Iᵣ) (γ u) (h₀ u)) =
      imaginaryFiniteRepresentationDifferential hV ρ hρ Z := by
    ext v
    simp only [imaginaryFiniteRepresentationDifferential_apply]
    exact congrArg (fun x : V ↦ Complex.I • x) (LinearMap.congr_fun he v)
  exact (hrot u).2.2.2.2.2.1 z (hIm ▸ hz)

end ActualLieIntegration

section TwoRowIntegration

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [Module ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  (E : R ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
  (hz : (E C.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
  (hx : ∀ r, (C.proj r).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (E r) : Module.End ℝ (Fin (n + 1) → ℝ)))
  (Φ : CliffordAlgebra.even (QuadraticMap.weightedSumSquares ℝ
    (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) →ₐ[ℝ] Module.End ℂ F)

local instance rightTwoRowIntegrationRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

include hz hx in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- Every two-row factor tensored with the actual even Clifford inducing
action integrates to the given connected right compact cover. Its full
normalizer restriction and plane differential are the prescribed ones;
it is genuine and has plane level at most three halves, including right
orthogonal dimension two. -/
theorem exists_typeBRightCompactConverse_twoRow_representation
    (hn : 1 ≤ n) (k : ℕ) :
    let V := typeATwoRowFDRep n k
    let W := V ⊗[ℂ] F
    letI : Module ℝ W := Module.restrictScalars ℝ ℂ _
    letI : IsScalarTower ℝ ℂ W := IsScalarTower.restrictScalars ℝ ℂ _
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∃ (μ : Representation ℂ R W)
      (hμ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance μ),
      C.IsGenuine μ ∧
      μ.comp (Nᵣ).subtype = typeBRightConverseNormalizerRepresentation C E Φ V.ρ ∧
      HasRepresentationLevelAtMost (I := Iᵣ) inferInstance μ hμ
        (fun e : U ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) (3 / 2) ∧
      ∀ e : U, finiteRepresentationDifferential inferInstance μ hμ
        (rootCompactGenerator (I := Iᵣ) (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) =
        typeBRightConverseTensorCoordinate Φ V.ρ (e (.inl 0)) (e (.inl 1)) := by
  classical
  let V := typeATwoRowFDRep n k
  let W := V ⊗[ℂ] F
  letI : Module ℝ V := Module.restrictScalars ℝ ℂ _
  letI : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ _
  letI : Module ℝ W := Module.restrictScalars ℝ ℂ _
  letI : IsScalarTower ℝ ℂ W := IsScalarTower.restrictScalars ℝ ℂ _
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  let σ := V.ρ
  let μ₀ := evenCliffordCompactRepresentation (-1) E Φ
  let τ := typeBRightConverseNormalizerRepresentation C E Φ σ
  obtain ⟨D, hD⟩ := exists_typeBRightCompactConverse_twoRow_lieHom
    (C := C) (hp := hp) (Φ := Φ) k
  obtain ⟨q, hq, hperm, hqgen⟩ := exists_typeBRightCompactQuarter_generators C hp E hz hx hn
  let a (u : U) := Φ (typeBRightEvenCliffordBivector (u (.inl 0)) (u (.inl 1)))
  let s (u : U) := σ (Equiv.swap (u (.inl 0)) (u (.inl 1)))
  let A (u : U) := (a u).lTensor V
  let B (u : U) := (s u).rTensor F
  have hA (u : U) : A u * A u = -1 := by
    have hij : u (.inl 0) ≠ u (.inl 1) := fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
      (Sum.inl.inj (u.injective h))
    have ha : a u * a u = -1 := by
      dsimp only [a]
      rw [← map_mul, typeBRightEvenCliffordBivector_sq hij, map_neg, map_one]
    change (a u).lTensor V * (a u).lTensor V = -1
    rw [← LinearMap.lTensor_mul, ha, LinearMap.lTensor_neg]
    exact congrArg (fun x : Module.End ℂ W ↦ -x) (LinearMap.lTensor_id V F)
  have hB (u : U) : B u * B u = 1 := by
    have hs : s u * s u = 1 := by
      dsimp only [s]
      rw [← map_mul, Equiv.swap_mul_self, map_one]
    change (s u).rTensor F * (s u).rTensor F = 1
    rw [← LinearMap.rTensor_mul, hs]
    exact LinearMap.rTensor_id F V
  have hAB (u : U) : Commute (A u) (B u) := by
    show A u * B u = B u * A u
    apply TensorProduct.ext'
    intro v f
    simp only [A, B, Module.End.mul_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
  have hτ (u : U) : τ (q u) = ((Real.sqrt 2 : ℂ) / 2) • (B u * (1 + A u)) :=
    typeBRightConverseNormalizer_quarter C hp E hx Φ σ u (q u) (hq u) (hperm u)
  obtain ⟨μ, hμ, hres, hdiff, hlevel⟩ :=
    exists_typeBRightCompact_extension_of_coordinate_lieHom C hp
      (inferInstance : Module.Finite ℂ W) D τ q hq hqgen A B hA hB hAB hD hτ
  have hg₀ : C.IsGenuine μ₀ := by
    intro f
    have hEz : evenCliffordSpinInclusion (E C.z) =
        (-1 : CliffordAlgebra.even (QuadraticMap.weightedSumSquares ℝ
          (fun _ : J ↦ (-1 : ℝ)))) := Subtype.ext hz
    change Φ (evenCliffordSpinInclusion (E C.z)) f = -f
    rw [hEz, map_neg, map_one]
    rfl
  let i₀ : J := ⟨0, by omega⟩
  let j₀ : J := ⟨1, by omega⟩
  have hij : i₀ ≠ j₀ := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [i₀, j₀] at hv
  obtain ⟨u₀, _, _⟩ := exists_typeA_planeIndexEquiv i₀ j₀ hij
  let zN : Nᵣ := q u₀ ^ 4
  have hzN : (zN : R) = C.z := by
    change (q u₀ : R) ^ 4 = C.z
    rw [hq, ← rightIntegration_rotation_nat_mul
      (typeACoveredCompactPlaneRotation C hp u₀)
      (typeACoveredCompactPlaneRotation_zero C hp u₀)
      (typeACoveredCompactPlaneRotation_add C hp u₀) 4 (Real.pi / 2)]
    rw [show ((4 : ℕ) : ℝ) * (Real.pi / 2) = 2 * Real.pi by norm_num <;> ring]
    exact typeBCoveredCompactPlaneRotation_two_pi_eq_z C hp E hz hx u₀
  have hwz : wᵣ zN = 1 := by
    have hswap : (Equiv.swap (u₀ (.inl 0)) (u₀ (.inl 1)) : Equiv.Perm J) ^ 2 = 1 := by
      rw [pow_two, Equiv.swap_mul_self]
    change wᵣ (q u₀ ^ 4) = 1
    rw [map_pow, hperm, show (4 : ℕ) = 2 * 2 by decide, pow_mul,
      hswap, one_pow]
  have hτz : τ zN = -1 := by
    apply TensorProduct.ext'
    intro v f
    change σ (wᵣ zN) v ⊗ₜ[ℂ] μ₀ (zN : R) f = -(v ⊗ₜ[ℂ] f)
    rw [hwz, map_one, Module.End.one_apply, hzN, hg₀ f, TensorProduct.tmul_neg]
  have hgμ : C.IsGenuine μ := by
    intro w
    have h := LinearMap.congr_fun (DFunLike.congr_fun hres zN) w
    change μ (zN : R) w = τ zN w at h
    simpa only [hzN, hτz, LinearMap.neg_apply, Module.End.one_apply] using h
  have hthree : HasRepresentationLevelAtMost (I := Iᵣ) inferInstance μ hμ
      (fun e : U ↦ rootCompactGenerator (I := Iᵣ)
        (typeACoveredCompactPlaneRotation C hp e)
        (typeACoveredCompactPlaneRotation_zero C hp e)) (3 / 2) := by
    refine ⟨by norm_num, fun u ↦ ?_⟩
    exact genuine_rotation_spectral_bound_three_halves inferInstance μ hμ
      (typeACoveredCompactPlaneRotation C hp u)
      (contMDiff_typeACoveredCompactPlaneRotation C hp u)
      (typeACoveredCompactPlaneRotation_zero C hp u)
      (typeACoveredCompactPlaneRotation_add C hp u)
      (typeACoveredCompactPlaneRotation_four_pi C hp u)
      (genuine_typeBCoveredCompactPlaneRotation_two_pi C hp E hz hx μ hgμ u)
      (hlevel.2 u)
  refine ⟨μ, hμ, hgμ, hres, hthree, fun u ↦ ?_⟩
  exact (hdiff _).trans (hD u)

end TwoRowIntegration

end Langlands.RealCoveringGroups
