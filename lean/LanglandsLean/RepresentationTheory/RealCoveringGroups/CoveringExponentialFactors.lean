import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringExponentialProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExponentialSubgroupDifferentialImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
import LieGroups.CoveringGroup
import LieGroups.GraphIntegrationLocalDiffeomorph
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # The exponential subgroups of the simple factors of a reductive cover -/

noncomputable section

open LieAlgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E F G H A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
  [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H] [T2Space H]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "𝔤" => GroupLieAlgebra 𝓘(ℝ, E) G
local notation "expG" => lieGroupExp (I := 𝓘(ℝ, E)) (G := G)

omit [CompleteSpace E] [CompleteSpace F] in
set_option backward.isDefEq.respectTransparency false in
/-- Multiplication of two commuting smooth group homomorphisms is a local
diffeomorphism when their differentials have bijective sum.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem isLocalDiffeomorph_noncommCoprod_of_bijective_differential_sum
    {D P : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [Group P] [TopologicalSpace P] [ChartedSpace D P] [LieGroup 𝓘(ℝ, D) ∞ P]
    [T2Space P]
    (f : G →* P) (g : H →* P) (hcomm : ∀ x y, Commute (f x) (g y))
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ f) (hg : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, D) ∞ g)
    (hsum : Function.Bijective
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, D) f 1).coprod (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, D) g 1))) :
    IsLocalDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, D) ∞ (f.noncommCoprod g hcomm) := by
  let m := f.noncommCoprod g hcomm
  have hm : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, D) ∞ m :=
    (hf.comp contMDiff_fst).mul (hg.comp contMDiff_snd)
  apply LieGroups.isLocalDiffeomorph_hom_of_bijective_differential m hm
  have hd : (⇑(LieGroups.homLieDifferential (I := 𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (J := 𝓘(ℝ, D)) m) : E × F → D) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, D) f 1).coprod (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, D) g 1) := by
    funext x
    change mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, D) m (1, 1) x = _
    rw [mfderiv_prod_eq_add_apply (hm.mdifferentiableAt (by simp))]
    have h₁ : (fun x : G ↦ m (x, 1)) = f := by
      funext x
      simp [m, MonoidHom.noncommCoprod_apply]
    have h₂ : (fun y : H ↦ m (1, y)) = g := by
      funext y
      simp [m, MonoidHom.noncommCoprod_apply]
    rw [h₁, h₂]
    rfl
  change Function.Bijective (⇑(LieGroups.homLieDifferential (I := 𝓘(ℝ, E).prod 𝓘(ℝ, F))
    (J := 𝓘(ℝ, D)) m) : E × F → D)
  exact hd.symm ▸ hsum

set_option backward.isDefEq.respectTransparency false in
/-- Exponential subgroups of pairwise commuting subspaces commute and
generate the exponential subgroup of their sum.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exponentialSubgroup_iSup_of_pairwise_lie_eq_zero {ι : Type*}
    (p : G →* H) (hp : IsCoveringMap (p : G → H))
    (hps : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (r : H →* Aˣ) (hr : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ r) (hri : Function.Injective r)
    (V : ι → Submodule ℝ 𝔤)
    (hV : Pairwise fun i j ↦ ∀ X ∈ V i, ∀ Y ∈ V j, ⁅X, Y⁆ = 0) :
    let U (i : ι) := exponentialSubgroup (M := 𝓘(ℝ, E)) (G := G) (V i)
    (Pairwise fun i j ↦ ∀ x y : G, x ∈ U i → y ∈ U j → Commute x y) ∧
      (⨆ i, U i) = exponentialSubgroup (M := 𝓘(ℝ, E)) (G := G) (⨆ i, V i) := by
  classical
  intro U
  constructor
  · intro i j hij x y hx hy
    have hle : U i ≤ Subgroup.centralizer (U j : Set G) := by
      change Subgroup.closure (expG '' (V i : Set 𝔤)) ≤ _
      rw [Subgroup.closure_le]
      rintro _ ⟨X, hX, rfl⟩
      change expG X ∈ Subgroup.centralizer (Subgroup.closure (expG '' (V j : Set 𝔤)) : Set G)
      rw [Subgroup.centralizer_closure]
      refine Subgroup.mem_centralizer_iff.mpr ?_
      rintro _ ⟨Y, hY, rfl⟩
      have hxy := hV hij X hX Y hY
      have hyx : ⁅Y, X⁆ = 0 := by rw [← lie_skew Y X, hxy, neg_zero]
      rw [← lieGroupExp_add_of_lie_eq_zero_of_cover p hp hps r hr hri Y X hyx,
        ← lieGroupExp_add_of_lie_eq_zero_of_cover p hp hps r hr hri X Y hxy, add_comm]
    exact ((Subgroup.mem_centralizer_iff.mp (hle hx)) y hy).symm
  · refine le_antisymm (iSup_le fun i ↦ ?_) ?_
    · change Subgroup.closure (expG '' (V i : Set 𝔤)) ≤ Subgroup.closure (expG '' _)
      exact Subgroup.closure_mono (Set.image_mono (le_iSup V i))
    · change Subgroup.closure (expG '' ((⨆ i, V i : Submodule ℝ 𝔤) : Set 𝔤)) ≤ _
      rw [Subgroup.closure_le]
      rintro _ ⟨X, hX, rfl⟩
      obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hX
      obtain ⟨Y, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum V X).mp hs
      have hsum (t : Finset ι) : expG (∑ i ∈ t, (Y i : 𝔤)) ∈ ⨆ i, U i := by
        induction t using Finset.induction_on with
        | empty => simp [lieGroupExp_zero]
        | insert i t hit ht =>
          rw [Finset.sum_insert hit]
          have hz : ⁅(Y i : 𝔤), ∑ j ∈ t, (Y j : 𝔤)⁆ = 0 := by
            rw [lie_sum]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hij : i ≠ j := fun h ↦ hit (h.symm ▸ hj)
            exact hV hij (Y i) (Y i).property (Y j) (Y j).property
          rw [lieGroupExp_add_of_lie_eq_zero_of_cover p hp hps r hr hri _ _ hz]
          exact mul_mem (le_iSup U i (Subgroup.subset_closure ⟨Y i, (Y i).property, rfl⟩)) ht
      exact hsum s

set_option backward.isDefEq.respectTransparency false in
/-- The connected subgroups obtained from the simple ideals of the derived
Lie algebra commute and generate its exponential subgroup.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exponentialSubgroup_derived_eq_iSup_simpleIdeals
    [FiniteDimensional ℝ E] [HasCentralRadical ℝ 𝔤]
    (p : G →* H) (hp : IsCoveringMap (p : G → H))
    (hps : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (r : H →* Aˣ) (hr : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ r) (hri : Function.Injective r) :
    let D := derivedSeries ℝ 𝔤 1
    let J := {I : LieIdeal ℝ D // IsAtom I}
    let V (I : J) := I.1.toSubmodule.map D.incl.toLinearMap
    let U (I : J) := exponentialSubgroup (M := 𝓘(ℝ, E)) (G := G) (V I)
    (Pairwise fun i j ↦ ∀ x y : G, x ∈ U i → y ∈ U j → Commute x y) ∧
      (⨆ i, U i) = exponentialSubgroup (M := 𝓘(ℝ, E)) (G := G) D.toSubmodule := by
  intro D J V U
  let : FiniteDimensional ℝ 𝔤 := inferInstanceAs (FiniteDimensional ℝ E)
  let : IsKilling ℝ D := isKilling_derivedSeries
  let : IsSemisimple ℝ D := inferInstance
  have hLie : (⨆ i : J, (i.1 : LieIdeal ℝ D)) = ⊤ :=
    (sSup_eq_iSup' {I : LieIdeal ℝ D | IsAtom I}).symm.trans
      (IsSemisimple.sSup_atoms_eq_top (R := ℝ) (L := D))
  have hV : (⨆ i : J, V i) = D.toSubmodule := by
    change (⨆ i : J, i.1.toSubmodule.map D.incl.toLinearMap) = _
    rw [← Submodule.map_iSup, ← LieSubmodule.iSup_toSubmodule, hLie, LieSubmodule.top_toSubmodule,
      Submodule.map_top]
    exact D.toSubmodule.range_subtype
  have hc : Pairwise fun i j : J ↦ ∀ X ∈ V i, ∀ Y ∈ V j, ⁅X, Y⁆ = 0 := by
    intro i j hij X hX Y hY
    obtain ⟨x, hx, rfl⟩ := hX
    obtain ⟨y, hy, rfl⟩ := hY
    have hd : Disjoint i.1 j.1 := i.2.disjoint_of_ne j.2 (fun he ↦ hij (Subtype.ext he))
    have hz : ⁅x, y⁆ ∈ i.1 ⊓ j.1 :=
      ⟨lie_mem_left ℝ D i.1 x y hx, lie_mem_right ℝ D j.1 x y hy⟩
    rw [hd.eq_bot] at hz
    have hzero : ⁅x, y⁆ = 0 := (LieSubmodule.mem_bot _).mp hz
    change ⁅D.incl x, D.incl y⁆ = 0
    rw [← D.incl.map_lie, hzero, map_zero]
  obtain ⟨hcomm, hsum⟩ := exponentialSubgroup_iSup_of_pairwise_lie_eq_zero p hp hps r hr hri V hc
  exact ⟨hcomm, hsum.trans (congrArg (exponentialSubgroup (M := 𝓘(ℝ, E)) (G := G)) hV)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Smooth homomorphisms from connected factors with commuting differential
images that span the Lie algebra multiply onto the identity component.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_factor_product_range_eq_connectedComponentOfOne
    [FiniteDimensional ℝ E] [IsTopologicalGroup G]
    {ι : Type*} [Fintype ι] {E₀ G₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (E₀ i)] [∀ i, NormedSpace ℝ (E₀ i)]
    [∀ i, CompleteSpace (E₀ i)] [∀ i, FiniteDimensional ℝ (E₀ i)]
    [∀ i, Group (G₀ i)] [∀ i, TopologicalSpace (G₀ i)]
    [∀ i, ChartedSpace (E₀ i) (G₀ i)] [∀ i, LieGroup 𝓘(ℝ, E₀ i) ∞ (G₀ i)]
    [∀ i, T2Space (G₀ i)] [∀ i, ConnectedSpace (G₀ i)]
    (p : G →* H) (hp : IsCoveringMap (p : G → H))
    (hps : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (r : H →* Aˣ) (hr : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ r) (hri : Function.Injective r)
    (f : ∀ i, G₀ i →* G) (hf : ∀ i, ContMDiff 𝓘(ℝ, E₀ i) 𝓘(ℝ, E) ∞ (f i)) :
    let V (i : ι) := (LieGroups.homLieDifferential (I := 𝓘(ℝ, E₀ i))
      (J := 𝓘(ℝ, E)) (f i)).toLinearMap.range
    (Pairwise fun i j ↦ ∀ X ∈ V i, ∀ Y ∈ V j, ⁅X, Y⁆ = 0) →
    (⨆ i, V i) = ⊤ →
    ∃ hc : Pairwise (fun i j ↦ ∀ x y, Commute (f i x) (f j y)),
      (MonoidHom.noncommPiCoprod f hc).range = Subgroup.connectedComponentOfOne G := by
  intro V hV hsum
  let U (i : ι) := exponentialSubgroup (M := 𝓘(ℝ, E)) (G := G) (V i)
  have hU (i : ι) : (f i).range = U i := by
    let : IsTopologicalGroup (G₀ i) := topologicalGroup_of_lieGroup 𝓘(ℝ, E₀ i) ∞
    have ht : Subgroup.connectedComponentOfOne (G₀ i) = ⊤ := by
      ext x
      change x ∈ connectedComponent (1 : G₀ i) ↔ x ∈ (⊤ : Subgroup (G₀ i))
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      simp
    have hm := map_connectedComponentOfOne_eq_exponentialSubgroup (f i) (hf i)
    rw [ht] at hm
    have hm' : (⊤ : Subgroup (G₀ i)).map (f i) = (f i).range := by
      ext x
      exact ⟨fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, Subgroup.mem_top _, hy⟩⟩
    rw [hm'] at hm
    exact hm
  obtain ⟨hcomm, he⟩ := exponentialSubgroup_iSup_of_pairwise_lie_eq_zero p hp hps r hr hri V hV
  have hc : Pairwise (fun i j ↦ ∀ x y, Commute (f i x) (f j y)) := by
    intro i j hij x y
    have hx : f i x ∈ U i := by rw [← hU]; exact ⟨x, rfl⟩
    have hy : f j y ∈ U j := by rw [← hU]; exact ⟨y, rfl⟩
    exact hcomm hij _ _ hx hy
  refine ⟨hc, ?_⟩
  rw [MonoidHom.noncommPiCoprod_range, show (⨆ i, (f i).range) = ⨆ i, U i by simp only [hU]]
  exact he.trans (hsum.symm ▸ exponentialSubgroup_top_eq_connectedComponentOfOne)

set_option backward.isDefEq.respectTransparency false in
/-- The product of the exponential subgroups of prescribed factor
subspaces maps to the exponential subgroup of the sum of their
differential images, when those images pairwise commute.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem map_pi_exponentialSubgroups_eq_of_differential
    {ι : Type*} [Fintype ι] {E₀ G₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (E₀ i)] [∀ i, NormedSpace ℝ (E₀ i)]
    [∀ i, CompleteSpace (E₀ i)] [∀ i, Group (G₀ i)] [∀ i, TopologicalSpace (G₀ i)]
    [∀ i, ChartedSpace (E₀ i) (G₀ i)] [∀ i, LieGroup 𝓘(ℝ, E₀ i) ∞ (G₀ i)]
    [∀ i, T2Space (G₀ i)]
    (p : G →* H) (hp : IsCoveringMap (p : G → H))
    (hps : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (r : H →* Aˣ) (hr : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ r) (hri : Function.Injective r)
    (f : ∀ i, G₀ i →* G) (hf : ∀ i, ContMDiff 𝓘(ℝ, E₀ i) 𝓘(ℝ, E) ∞ (f i))
    (hc : Pairwise fun i j ↦ ∀ x y, Commute (f i x) (f j y))
    (W : ∀ i, Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E₀ i) (G₀ i))) :
    let V (i : ι) := (W i).map (LieGroups.homLieHom (f i) (hf i)).toLinearMap
    (Pairwise fun i j ↦ ∀ X ∈ V i, ∀ Y ∈ V j, ⁅X, Y⁆ = 0) →
    (Subgroup.pi Set.univ (fun i ↦ exponentialSubgroup (M := 𝓘(ℝ, E₀ i)) (W i))).map
      (MonoidHom.noncommPiCoprod f hc) = exponentialSubgroup (M := 𝓘(ℝ, E)) (⨆ i, V i) := by
  intro V hV
  rw [map_pi_noncommPiCoprod_eq_iSup]
  have hF (i : ι) :
      (exponentialSubgroup (M := 𝓘(ℝ, E₀ i)) (W i)).map (f i) =
        exponentialSubgroup (M := 𝓘(ℝ, E)) (V i) :=
    map_exponentialSubgroup_eq_of_differential (f i) (hf i) (W i)
  simp only [hF]
  exact (exponentialSubgroup_iSup_of_pairwise_lie_eq_zero p hp hps r hr hri V hV).2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A multiplication of commuting factor homomorphisms is a local
homeomorphism if the sum of the identity differentials is bijective.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem isLocalHomeomorph_factor_product_of_differential
    [FiniteDimensional ℝ E] [IsTopologicalGroup G]
    {ι : Type*} [Fintype ι] {E₀ G₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (E₀ i)] [∀ i, NormedSpace ℝ (E₀ i)]
    [∀ i, CompleteSpace (E₀ i)] [∀ i, FiniteDimensional ℝ (E₀ i)]
    [∀ i, Group (G₀ i)] [∀ i, TopologicalSpace (G₀ i)] [∀ i, IsTopologicalGroup (G₀ i)]
    [∀ i, ChartedSpace (E₀ i) (G₀ i)] [∀ i, LieGroup 𝓘(ℝ, E₀ i) ∞ (G₀ i)]
    [∀ i, T2Space (G₀ i)]
    (p : G →* H) (hp : IsCoveringMap (p : G → H))
    (hps : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (r : H →* Aˣ) (hr : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ r) (hri : Function.Injective r)
    (f : ∀ i, G₀ i →* G) (hf : ∀ i, ContMDiff 𝓘(ℝ, E₀ i) 𝓘(ℝ, E) ∞ (f i))
    (hc : Pairwise fun i j ↦ ∀ x y, Commute (f i x) (f j y)) :
    let d (i : ι) := LieGroups.homLieHom (f i) (hf i)
    (Pairwise fun i j ↦ ∀ X Y, ⁅d i X, d j Y⁆ = 0) →
    Function.Bijective (fun v : ∀ i, GroupLieAlgebra 𝓘(ℝ, E₀ i) (G₀ i) ↦ ∑ i, d i (v i)) →
    IsLocalHomeomorph (MonoidHom.noncommPiCoprod f hc : (∀ i, G₀ i) → G) := by
  classical
  intro d hd hbij
  let V (i : ι) := GroupLieAlgebra 𝓘(ℝ, E₀ i) (G₀ i)
  let (i : ι) : FiniteDimensional ℝ (V i) := inferInstanceAs (FiniteDimensional ℝ (E₀ i))
  let s : (∀ i, V i) →ₗ[ℝ] 𝔤 := ∑ i, (d i).toLinearMap.comp (LinearMap.proj i)
  have hs (v : ∀ i, V i) : s v = ∑ i, d i (v i) := by
    simp only [s, LinearMap.sum_apply, LinearMap.comp_apply]
    rfl
  have hs' : (s : (∀ i, V i) → 𝔤) = fun v ↦ ∑ i, d i (v i) := funext hs
  let e := (LinearEquiv.ofBijective s (hs'.symm ▸ hbij)).toContinuousLinearEquiv
  have he (v : ∀ i, V i) : e v = ∑ i, d i (v i) := hs v
  choose Ψ hΨ₀ hΨ₁ hΨ using fun i : ι ↦
    exists_lieGroupExp_localHomeomorph (I := 𝓘(ℝ, E₀ i)) (G := G₀ i)
  obtain ⟨Φ, hΦ₀, _, hΦ⟩ := exists_lieGroupExp_localHomeomorph (I := 𝓘(ℝ, E)) (G := G)
  let P := OpenPartialHomeomorph.pi Ψ
  have hP₀ : (0 : ∀ i, V i) ∈ P.source := fun i _ ↦ hΨ₀ i
  have hP₁ : P (0 : ∀ i, V i) = (1 : ∀ i, G₀ i) := funext hΨ₁
  let Ω := (P.symm.transHomeomorph e.toHomeomorph).trans Φ
  apply LieGroups.isLocalHomeomorph_hom_of_at_one (MonoidHom.noncommPiCoprod f hc) Ω
  · have h1 : (1 : ∀ i, G₀ i) ∈ P.target := hP₁ ▸ P.map_source hP₀
    have hz : P.symm (1 : ∀ i, G₀ i) = 0 := hP₁ ▸ P.left_inv hP₀
    exact ⟨h1, by change e (P.symm 1) ∈ Φ.source; rwa [hz, map_zero]⟩
  · intro x hx
    have hsx : x ∈ P.target := hx.1
    have htx : e (P.symm x) ∈ Φ.source := hx.2
    let v := P.symm x
    have hv : v ∈ P.source := P.map_target hsx
    have hval (i : ι) : f i (x i) = expG (d i (v i)) := by
      have h := congrFun (P.right_inv hsx) i
      change Ψ i (v i) = x i at h
      rw [← h, ← hΨ i (hv i (Set.mem_univ i)), lieGroupExp_naturality (f i) (hf i)]
      rfl
    have hexp (t : Finset ι) : expG (∑ i ∈ t, d i (v i)) =
        t.noncommProd (fun i ↦ f i (x i)) (fun i _ j _ h ↦ hc h _ _) := by
      induction t using Finset.induction_on with
      | empty => simp [lieGroupExp_zero]
      | insert i t hit ih =>
        rw [Finset.sum_insert hit, Finset.noncommProd_insert_of_notMem _ _ _ _ hit]
        have hz : ⁅d i (v i), ∑ j ∈ t, d j (v j)⁆ = 0 := by
          rw [lie_sum]
          refine Finset.sum_eq_zero fun j hj ↦ hd (show i ≠ j from ?_) _ _
          intro h
          exact hit (h.symm ▸ hj)
        rw [lieGroupExp_add_of_lie_eq_zero_of_cover p hp hps r hr hri _ _ hz, ← hval, ih]
    change MonoidHom.noncommPiCoprod f hc x = Φ (e v)
    rw [← hΦ htx, he]
    exact (hexp Finset.univ).symm

set_option backward.isDefEq.respectTransparency false in
/-- Injective maps onto independent summands spanning the target have
a bijective sum on the finite product of their domains.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem bijective_sum_of_independent_ranges
    {ι R V : Type*} [Fintype ι] [Ring R] [AddCommGroup V] [Module R V]
    {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
    (f : ∀ i, U i →ₗ[R] V) (hf : ∀ i, Function.Injective (f i))
    (hind : iSupIndep fun i ↦ (f i).range) (hsup : (⨆ i, (f i).range) = ⊤) :
    Function.Bijective (fun v : ∀ i, U i ↦ ∑ i, f i (v i)) := by
  classical
  let e := LinearEquiv.piCongrRight fun i ↦ LinearEquiv.ofInjective (f i) (hf i)
  let p : (Π₀ i, (f i).range) ≃ₗ[R] (∀ i, (f i).range) := DFinsupp.linearEquivFunOnFintype
  let g := e ≪≫ₗ p.symm ≪≫ₗ hind.linearEquiv hsup
  have he (v : ∀ i, U i) : g v = ∑ i, f i (v i) := by
    change DFinsupp.lsum ℕ (fun i ↦ (f i).range.subtype) (p.symm (e v)) = _
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply,
      DFinsupp.sum_eq_sum_fintype _ (fun _ ↦ rfl)]
    rfl
  exact (funext he : (g : (∀ i, U i) → V) = _) ▸ g.bijective

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The literal multiplication of connected factors gives a finite central
cover of the Levi identity component when their tangent images are
complementary and their centers satisfy the stated finiteness conditions.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_finiteCentralCover_connectedComponent_of_factor_product
    [FiniteDimensional ℝ E] [IsTopologicalGroup G]
    {ι : Type*} [Fintype ι] {E₀ G₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (E₀ i)] [∀ i, NormedSpace ℝ (E₀ i)]
    [∀ i, CompleteSpace (E₀ i)] [∀ i, FiniteDimensional ℝ (E₀ i)]
    [∀ i, Group (G₀ i)] [∀ i, TopologicalSpace (G₀ i)] [∀ i, IsTopologicalGroup (G₀ i)]
    [∀ i, ChartedSpace (E₀ i) (G₀ i)] [∀ i, LieGroup 𝓘(ℝ, E₀ i) ∞ (G₀ i)]
    [∀ i, T2Space (G₀ i)] [∀ i, ConnectedSpace (G₀ i)]
    (p : G →* H) (hp : IsCoveringMap (p : G → H))
    (hps : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (r : H →* Aˣ) (hr : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ r) (hri : Function.Injective r)
    (f : ∀ i, G₀ i →* G) (hf : ∀ i, ContMDiff 𝓘(ℝ, E₀ i) 𝓘(ℝ, E) ∞ (f i))
    (hk : ∀ i, Finite (f i).ker) (c : ι) (hci : Function.Injective (f c))
    (hfin : ∀ i ≠ c, Finite (Subgroup.center (G₀ i))) :
    let d (i : ι) := LieGroups.homLieHom (f i) (hf i)
    let V (i : ι) := (d i).toLinearMap.range
    (∀ i, Function.Injective (d i)) → iSupIndep V → (⨆ i, V i) = ⊤ →
    (Pairwise fun i j ↦ ∀ X ∈ V i, ∀ Y ∈ V j, ⁅X, Y⁆ = 0) →
    ∃ (hc : Pairwise fun i j ↦ ∀ x y, Commute (f i x) (f j y))
      (q : (∀ i, G₀ i) →* Subgroup.connectedComponentOfOne G),
      (Subgroup.connectedComponentOfOne G).subtype.comp q = MonoidHom.noncommPiCoprod f hc ∧
      Function.Surjective q ∧ IsCoveringMap (q : (∀ i, G₀ i) → Subgroup.connectedComponentOfOne G) ∧
      Finite q.ker ∧ q.ker ≤ Subgroup.center (∀ i, G₀ i) := by
  intro d V hdi hind hsup hV
  obtain ⟨hc, hq⟩ := exists_factor_product_range_eq_connectedComponentOfOne
    p hp hps r hr hri f hf hV hsup
  let m := MonoidHom.noncommPiCoprod f hc
  have hloc : IsLocalHomeomorph (m : (∀ i, G₀ i) → G) :=
    isLocalHomeomorph_factor_product_of_differential p hp hps r hr hri f hf hc
      (fun i j hij X Y ↦ hV hij _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩)
      (bijective_sum_of_independent_ranges (fun i ↦ (d i).toLinearMap) hdi hind hsup)
  have hopen : IsOpen (m.range : Set G) := by
    change IsOpen (Set.range m)
    rw [← Set.image_univ]
    exact hloc.isOpenMap _ isOpen_univ
  let S := Subgroup.connectedComponentOfOne G
  have hRange : m.range = S := hq
  let q : (∀ i, G₀ i) →* S := m.codRestrict S (fun x ↦ by
    rw [← hRange]
    exact ⟨x, rfl⟩)
  have hqs : Function.Surjective q := by
    intro y
    have hy : (y : G) ∈ m.range := by rw [hRange]; exact y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  have hqcont : Continuous q := Continuous.subtype_mk hloc.continuous _
  have hS : IsOpen (S : Set G) := by rw [← hRange]; exact hopen
  have hcomp : IsLocalHomeomorph ((Subtype.val : S → G) ∘ q) := hloc
  have hqLoc : IsLocalHomeomorph (q : (∀ i, G₀ i) → S) :=
    IsLocalHomeomorph.of_comp hcomp hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph hqcont
  have hker : q.ker = m.ker := by
    ext x
    exact ⟨fun hx ↦ congrArg Subtype.val hx, fun hx ↦ Subtype.ext hx⟩
  obtain ⟨hcent, hfinite⟩ := finite_central_ker_noncommPiCoprod f hc hk c hci hfin
  exact ⟨hc, q, rfl, hqs, LieGroups.isCoveringMap_hom_of_isLocalHomeomorph q hqLoc hqs,
    hker.symm ▸ hfinite, hker.symm ▸ hcent⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Multiplication of the connected central and simple Levi factors gives
a single finite covering of the identity component. The sum of the split
Cartan tangent images determines the Cartan image under this covering.
The Cartan centralizer descriptions then give the inducing and compact
inverse images for the same covering.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_levi_covering_product_with_inducing_and_compact_preimages
    [FiniteDimensional ℝ E] [IsTopologicalGroup G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {E₀ G₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (E₀ i)] [∀ i, NormedSpace ℝ (E₀ i)]
    [∀ i, CompleteSpace (E₀ i)] [∀ i, FiniteDimensional ℝ (E₀ i)]
    [∀ i, Group (G₀ i)] [∀ i, TopologicalSpace (G₀ i)] [∀ i, IsTopologicalGroup (G₀ i)]
    [∀ i, ChartedSpace (E₀ i) (G₀ i)] [∀ i, LieGroup 𝓘(ℝ, E₀ i) ∞ (G₀ i)]
    [∀ i, T2Space (G₀ i)] [∀ i, ConnectedSpace (G₀ i)]
    (p : G →* H) (hp : IsCoveringMap (p : G → H))
    (hps : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (r : H →* Aˣ) (hr : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ r) (hri : Function.Injective r)
    (f : ∀ i, G₀ i →* G) (hf : ∀ i, ContMDiff 𝓘(ℝ, E₀ i) 𝓘(ℝ, E) ∞ (f i))
    (hk : ∀ i, Finite (f i).ker) (c : ι) [IsMulTorsionFree (G₀ c)]
    (hci : Function.Injective (f c)) (hfin : ∀ i ≠ c, Finite (Subgroup.center (G₀ i)))
    (B K : Subgroup G) [DiscreteTopology ↥(B ⊓ K)]
    (m : B →* ↥(B ⊓ K)) (hm : Continuous m)
    (hret : ∀ z : ↥(B ⊓ K), m (Subgroup.inclusion inf_le_left z) = z)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (D C U : ∀ i, Subgroup (G₀ i)) [∀ i, ConnectedSpace (U i)]
    (hUC : ∀ i (x : G₀ i), ∃ u : U i, ∃ k : C i, (u : G₀ i) * (k : G₀ i) = x)
    (hUD : ∀ i, U i ≤ D i)
    (hU : ∀ i (x : U i), f i x ∈ B) (hC : ∀ i (x : C i), f i x ∈ K)
    (hcent : ∀ i ≠ c, Subgroup.center (G₀ i) ≤ C i)
    (W₀ : Submodule ℝ 𝔤) (W : ∀ i, Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E₀ i) (G₀ i))) :
    let S := Subgroup.connectedComponentOfOne G
    let d (i : ι) := LieGroups.homLieHom (f i) (hf i)
    let V (i : ι) := (d i).toLinearMap.range
    let A' (i : ι) := exponentialSubgroup (M := 𝓘(ℝ, E₀ i)) (W i)
    let A₀ := exponentialSubgroup (M := 𝓘(ℝ, E)) W₀
    (∀ i, Function.Injective (d i)) → iSupIndep V → (⨆ i, V i) = ⊤ →
    (Pairwise fun i j ↦ ∀ X ∈ V i, ∀ Y ∈ V j, ⁅X, Y⁆ = 0) →
    (⨆ i, (W i).map (d i).toLinearMap) = W₀ →
    (∀ i, D i ⊓ C i = Subgroup.centralizer (A' i : Set (G₀ i)) ⊓ C i) →
    B ⊓ K = Subgroup.centralizer (A₀ : Set G) ⊓ K →
    ∃ (hc : Pairwise fun i j ↦ ∀ x y, Commute (f i x) (f j y))
      (q : (∀ i, G₀ i) →* S),
      S.subtype.comp q = MonoidHom.noncommPiCoprod f hc ∧
      IsOpen (S : Set G) ∧ Function.Surjective q ∧ IsCoveringMap (q : (∀ i, G₀ i) → S) ∧
      Finite q.ker ∧ q.ker ≤ Subgroup.center (∀ i, G₀ i) ∧
      (Subgroup.pi Set.univ A').map (S.subtype.comp q) = A₀ ∧
      (B.comap S.subtype).comap q = Subgroup.pi Set.univ D ∧
      (K.comap S.subtype).comap q = Subgroup.pi Set.univ C := by
  intro S d V A' A₀ hdi hind hsup hcomm hCartan hfactor hM
  obtain ⟨hc, q, hq, hqs, hcover, hfinite, hcentral⟩ :=
    exists_finiteCentralCover_connectedComponent_of_factor_product
      p hp hps r hr hri f hf hk c hci hfin hdi hind hsup hcomm
  have hcoord (i : ι) (x : G₀ i) : (q (Pi.mulSingle i x) : G) = f i x :=
    (DFunLike.congr_fun hq (Pi.mulSingle i x)).trans (MonoidHom.noncommPiCoprod_mulSingle _ _ _)
  have hmap : (Subgroup.pi Set.univ A').map (S.subtype.comp q) = A₀ := by
    rw [hq]
    have hW : Pairwise fun i j ↦ ∀ X ∈ (W i).map (d i).toLinearMap,
        ∀ Y ∈ (W j).map (d j).toLinearMap, ⁅X, Y⁆ = 0 := by
      intro i j hij X hX Y hY
      obtain ⟨x, _, rfl⟩ := Submodule.mem_map.mp hX
      obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hY
      exact hcomm hij _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    calc
      _ = exponentialSubgroup (M := 𝓘(ℝ, E)) (⨆ i, (W i).map (d i).toLinearMap) :=
        map_pi_exponentialSubgroups_eq_of_differential p hp hps r hr hri f hf hc W hW
      _ = A₀ := congrArg (exponentialSubgroup (M := 𝓘(ℝ, E))) hCartan
  let (i : ι) : ConnectedSpace (A' i) := isConnected_iff_connectedSpace.mp
    (isPathConnected_exponentialSubgroup (M := 𝓘(ℝ, E₀ i)) (W i)).isConnected
  have hM' : B ⊓ K = Subgroup.centralizer
      ((S.subtype.comp q) '' (Subgroup.pi Set.univ A' : Set (∀ i, G₀ i))) ⊓ K := by
    change B ⊓ K = Subgroup.centralizer (↑((Subgroup.pi Set.univ A').map (S.subtype.comp q))) ⊓ K
    rw [hmap]
    exact hM
  have hD := factorBorel_images_of_positive_factor_product (S.subtype.comp q)
    B K D C U A' hUC hUD
    (fun i x ↦ by
      change (q (Pi.mulSingle i (x : G₀ i)) : G) ∈ B
      rw [hcoord]
      exact hU i x)
    (fun i x ↦ by
      change (q (Pi.mulSingle i (x : G₀ i)) : G) ∈ K
      rw [hcoord]
      exact hC i x) hfactor hM'
  have hpre := comap_inducing_and_compact_eq_of_identityComponent_factor_product
    q hcover.continuous hqs hfinite hcentral B K m hm hret D C U A' hUC hUD
    hD (fun i x ↦ (hcoord i x).symm ▸ hC i x)
    c hcent hfactor hM'
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
  exact ⟨hc, q, hq, isOpen_connectedComponent, hqs, hcover, hfinite, hcentral, hmap, hpre⟩

end Langlands.RealCoveringGroups
