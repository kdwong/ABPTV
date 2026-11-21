import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCompactFactorization

/-! # Restriction of the normalized inducing data to the original Levi -/

noncomputable section

open Topology
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" V:arg => 𝓘(ℝ, V)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- The original Iwasawa factors, finite Cartan retraction, and logarithm
restrict simultaneously to the Borel and compact subgroups of the Levi.
The restricted decomposition uses the kernel of the restricted
retraction.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_levi_inducing_data_of_ambient_factorization
    {G EG EL EB EK ED EC A : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    [NormedAddCommGroup ED] [NormedSpace ℝ ED] [FiniteDimensional ℝ ED]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [ChartedSpace EG G]
    (B P L K : Subgroup G) (hBP : B ≤ P) (hLP : L ≤ P) (hPK : P ⊓ K ≤ L)
    (hLc : IsClosed (L : Set G))
    [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L]
    [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    [ChartedSpace EK K] [CompactSpace K] [Finite ↥(B ⊓ K)]
    [ChartedSpace ED ↥(B ⊓ L)] [LieGroup (Chart ED) ∞ ↥(B ⊓ L)]
    [ChartedSpace EC ↥(K ⊓ L)] [LieGroup (Chart EC) ∞ ↥(K ⊓ L)]
    (hL : ContMDiff (Chart EL) (Chart EG) ∞ (L.subtype : L → G))
    (hB : ContMDiff (Chart EB) (Chart EG) ∞ (B.subtype : B → G))
    (hK : ContMDiff (Chart EK) (Chart EG) ∞ (K.subtype : K → G))
    (hD : ContMDiff (Chart ED) (Chart EG) ∞ ((B ⊓ L).subtype : ↥(B ⊓ L) → G))
    (hDi : ∀ x : ↥(B ⊓ L), Function.Injective
      (mfderiv (Chart ED) (Chart EG) (B ⊓ L).subtype x))
    (hC : ContMDiff (Chart EC) (Chart EG) ∞ ((K ⊓ L).subtype : ↥(K ⊓ L) → G))
    (hCi : ∀ x : ↥(K ⊓ L), Function.Injective
      (mfderiv (Chart EC) (Chart EG) (K ⊓ L).subtype x))
    (m : B →* ↥(B ⊓ K)) (hm : Continuous m)
    (hret : ∀ z : ↥(B ⊓ K), m (Subgroup.inclusion inf_le_left z) = z)
    (logA : B →* Multiplicative A)
    (hlog : ContMDiff (Chart EB) (Chart A) ∞ (fun x : B ↦ (logA x).toAdd))
    (hlogM : ∀ z : ↥(B ⊓ K), logA (Subgroup.inclusion inf_le_left z) = 1)
    (b : G → B) (k : G → K)
    (hb : ContMDiff (Chart EG) (Chart EB) ∞ b)
    (hk : ContMDiff (Chart EG) (Chart EK) ∞ k)
    (hBK : ∀ g, (b g : G) * (k g : G) = g ∧ m (b g) = 1) :
    let D := B.comap L.subtype
    let C := K.comap L.subtype
    let qD := L.subtype.subgroupComap B
    let qC := L.subtype.subgroupComap K
    let qM : ↥(D ⊓ C) →* ↥(B ⊓ K) := L.subtype.subgroupComap (B ⊓ K)
    ∃ cD : ChartedSpace ED D, let := cD
    ∃ cC : ChartedSpace EC C, let := cC
      LieGroup (Chart ED) ∞ D ∧ LieGroup (Chart EC) ∞ C ∧
      CompactSpace C ∧ Finite ↥(D ⊓ C) ∧
      ∃ (mL : D →* ↥(D ⊓ C)) (bL : L → D) (kL : L → C),
        Continuous mL ∧ qM.comp mL = m.comp qD ∧
        (∀ z : ↥(D ⊓ C), mL (Subgroup.inclusion inf_le_left z) = z) ∧
        ContMDiff (Chart ED) (Chart A) ∞ (fun x : D ↦ (logA (qD x)).toAdd) ∧
        (∀ z : ↥(D ⊓ C), logA (qD (Subgroup.inclusion inf_le_left z)) = 1) ∧
        ContMDiff (Chart EL) (Chart ED) ∞ bL ∧ ContMDiff (Chart EL) (Chart EC) ∞ kL ∧
        ∀ l, qD (bL l) = b l ∧ qC (kL l) = k l ∧
          (bL l : L) * (kL l : L) = l ∧ mL (bL l) = 1 := by
  intro D C qD qC qM
  let : CompleteSpace ED := FiniteDimensional.complete ℝ ED
  let : CompleteSpace EC := FiniteDimensional.complete ℝ EC
  obtain ⟨cD, lD, eD, heD, _, heDi, _⟩ :=
    exists_lieGroup_comap_subtype_of_inf (ED := ED) (EL := EL) B L
  let := cD
  let := lD
  obtain ⟨cC, lC, eC, heC, _, heCi, _⟩ :=
    exists_lieGroup_comap_subtype_of_inf (ED := EC) (EL := EL) K L
  let := cC
  let := lC
  have hcompact : CompactSpace C := by
    have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
    apply isCompact_iff_compactSpace.mp
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    have heq : L.subtype '' (C : Set L) = (K : Set G) ∩ (L : Set G) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy, y.property⟩
      · rintro ⟨hx, hxL⟩
        exact ⟨⟨x, hxL⟩, hx, rfl⟩
    change IsCompact (L.subtype '' (C : Set L))
    rw [heq]
    exact hKc.inter_right hLc
  have hMi : Function.Injective qM := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : ↥(B ⊓ K) ↦ (z : G)) h
  have hMs : Function.Surjective qM := by
    intro x
    let l : L := ⟨x, hPK ⟨hBP x.property.1, x.property.2⟩⟩
    exact ⟨⟨l, x.property⟩, Subtype.ext rfl⟩
  let eM := MulEquiv.ofBijective qM ⟨hMi, hMs⟩
  let mL : D →* ↥(D ⊓ C) := eM.symm.toMonoidHom.comp (m.comp qD)
  let : Finite ↥(D ⊓ C) := Finite.of_injective qM hMi
  let : DiscreteTopology ↥(B ⊓ K) := Finite.instDiscreteTopology
  have heM : Continuous (eM.symm : ↥(B ⊓ K) → ↥(D ⊓ C)) := continuous_of_discreteTopology
  have hqDc : Continuous qD :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hmL : Continuous mL := heM.comp (hm.comp hqDc)
  have hmLproj (x : D) : qM (mL x) = m (qD x) := eM.apply_symm_apply (m (qD x))
  have hretInput (z : ↥(D ⊓ C)) :
      qD (Subgroup.inclusion inf_le_left z) = Subgroup.inclusion inf_le_left (qM z) :=
    Subtype.ext rfl
  have hretL (z : ↥(D ⊓ C)) : mL (Subgroup.inclusion inf_le_left z) = z := by
    apply hMi
    rw [hmLproj, hretInput, hret]
  have hqD : ContMDiff (Chart ED) (Chart EB) ∞ qD :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom qD
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  have hFactors (J : Subgroup G) (hJ : J = L ⊓ K) [ChartedSpace EC J]
      (hJs : ContMDiff (Chart EC) (Chart EG) ∞ J.subtype)
      (hJi : ∀ x : J, Function.Injective (mfderiv (Chart EC) (Chart EG) J.subtype x)) :
      ∃ (b₀ : L → ↥(B ⊓ L)) (k₀ : L → J),
        ContMDiff (Chart EL) (Chart ED) ∞ b₀ ∧ ContMDiff (Chart EL) (Chart EC) ∞ k₀ ∧
        (∀ l, (b₀ l : G) = b l) ∧ ∀ l, (k₀ l : G) = k l := by
    subst J
    obtain ⟨b₀, k₀, hb₀, hk₀, hbb, hkk, _⟩ :=
      exists_smooth_leviBorelCompactFactors_of_injective_mfderiv B P L K hBP hLP hPK
        hL hD hDi hJs hJi (fun g ↦ (b g : G)) (fun g ↦ (k g : G))
        (fun g ↦ (b g).property) (fun g ↦ (k g).property) (hB.comp hb) (hK.comp hk)
        (fun g ↦ (hBK g).1)
    exact ⟨b₀, k₀, hb₀, hk₀, hbb, hkk⟩
  obtain ⟨b₀, k₀, hb₀, hk₀, hbb, hkk⟩ := hFactors (K ⊓ L) (inf_comm K L) hC hCi
  let bL := eD.symm ∘ b₀
  let kL := eC.symm ∘ k₀
  have hbL (l : L) : qD (bL l) = b l := by
    apply Subtype.ext
    change ((bL l : L) : G) = b l
    rw [← heD]
    simpa only [bL, Function.comp_apply, MulEquiv.apply_symm_apply] using hbb l
  have hkL (l : L) : qC (kL l) = k l := by
    apply Subtype.ext
    change ((kL l : L) : G) = k l
    rw [← heC]
    simpa only [kL, Function.comp_apply, MulEquiv.apply_symm_apply] using hkk l
  refine ⟨cD, cC, lD, lC, hcompact, inferInstance, mL, bL, kL, hmL,
    MonoidHom.ext hmLproj, hretL, hlog.comp hqD, ?_, heDi.comp hb₀, heCi.comp hk₀, ?_⟩
  · intro z
    rw [hretInput]
    exact hlogM (qM z)
  · intro l
    refine ⟨hbL l, hkL l, Subtype.ext ?_, hMi ?_⟩
    · exact (congrArg₂ (fun x : B ↦ fun y : K ↦ (x : G) * (y : G))
        (hbL l) (hkL l)).trans (hBK l).1
    · rw [hmLproj, hbL, (hBK l).2, map_one]

end Langlands.RealCoveringGroups
