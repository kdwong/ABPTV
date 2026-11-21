import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCartanKernelTopology
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteInducingComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieStructure

/-! # Normalized inducing maps on the identity component of a factor -/

noncomputable section

open LieGroups Topology
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

private theorem contMDiff_of_localDiffeomorph_comp
    {E F X Y Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace Y] [ChartedSpace F Y] [TopologicalSpace Z] [ChartedSpace F Z]
    {f : Y → Z} (hf : IsLocalDiffeomorph (Chart F) (Chart F) ∞ f)
    {g : X → Y} (hg : Continuous g) (hfg : ContMDiff (Chart E) (Chart F) ∞ (f ∘ g)) :
    ContMDiff (Chart E) (Chart F) ∞ g := by
  intro x
  have h := hf (g x)
  have heq := h.localInverse_eventuallyEq_left.comp_tendsto (hg.continuousAt (x := x))
  exact (h.localInverse_contMDiffAt.comp x hfg.contMDiffAt).congr_of_eventuallyEq heq.symm

set_option backward.isDefEq.respectTransparency false in
/-- Pullback along a local diffeomorphism of Borel groups preserves
the Borel differential image and the Cartan logarithm formula.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem borelCartanCoordinates_pullback_of_localDiffeomorph
    {ED EB EF D B F A : Type*}
    [NormedAddCommGroup ED] [NormedSpace ℝ ED] [CompleteSpace ED]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [CompleteSpace EF]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Group D] [TopologicalSpace D] [ChartedSpace ED D] [LieGroup (Chart ED) ∞ D]
    [Group B] [TopologicalSpace B] [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    [Group F] [TopologicalSpace F] [ChartedSpace EF F] [LieGroup (Chart EF) ∞ F]
    (q : D →* B) (hq : IsLocalDiffeomorph (Chart ED) (Chart EB) ∞ (q : D → B))
    (i : B →* F) (hi : ContMDiff (Chart EB) (Chart EF) ∞ i)
    (hii : Function.Injective (homLieHom i hi))
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart EF) F)) (c : a ≃ₗ[ℝ] A)
    (ℓ : B →* Multiplicative A)
    (hℓ : ContMDiff (Chart EB) (Chart A) ∞ (fun x ↦ (ℓ x).toAdd)) :
    let j := homLieHom i hi
    let jD := homLieHom (i.comp q) (hi.comp hq.contMDiff)
    (∀ X : GroupLieAlgebra (Chart EB) B, ∀ hX : j X ∈ a,
      mfderiv (Chart EB) (Chart A) (fun b ↦ (ℓ b).toAdd) 1 X = c ⟨j X, hX⟩) →
    Function.Injective jD ∧ jD.toLinearMap.range = j.toLinearMap.range ∧
    ∀ X : GroupLieAlgebra (Chart ED) D, ∀ hX : jD X ∈ a,
      mfderiv (Chart ED) (Chart A) (fun b ↦ ((ℓ.comp q) b).toAdd) 1 X = c ⟨jD X, hX⟩ := by
  intro j jD hCartan
  obtain ⟨e, _, he, _, _⟩ :=
    exists_real_complex_lieEquiv_of_localDiffeomorph (Chart ED) (Chart EB) q hq
  have hj (X : GroupLieAlgebra (Chart ED) D) : jD X = j (e X) := by
    rw [he]
    exact DFunLike.congr_fun (homLieDifferential_comp q i hq.contMDiff hi) X
  refine ⟨?_, ?_, ?_⟩
  · intro X Y h
    exact e.injective (hii ((hj X).symm.trans (h.trans (hj Y))))
  · ext Y
    constructor
    · rintro ⟨X, hX⟩
      exact ⟨e X, (hj X).symm.trans hX⟩
    · rintro ⟨X, hX⟩
      exact ⟨e.symm X, (hj _).trans ((congrArg j (e.apply_symm_apply X)).trans hX)⟩
  · intro X hX
    have hE : j (e X) ∈ a := hj X ▸ hX
    calc
      mfderiv (Chart ED) (Chart A) (fun b ↦ ((ℓ.comp q) b).toAdd) 1 X =
          mfderiv (Chart EB) (Chart A) (fun b ↦ (ℓ b).toAdd) 1 (e X) := by
        rw [he]
        exact mfderiv_comp_apply_of_eq (x := (1 : D)) (hℓ.mdifferentiableAt (by simp))
          (hq.contMDiff.mdifferentiableAt (by simp)) q.map_one X
      _ = c ⟨j (e X), hE⟩ := hCartan (e X) hE
      _ = c ⟨jD X, hX⟩ := congrArg c (Subtype.ext (hj X).symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- The original normalized maps restrict to the actual Borel and
compact subgroups of the identity component. The inducing kernel keeps
its simple connectedness and local path connectedness. The normalization
of the logarithmic differential is retained in the inherited Lie charts.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_connectedFactor_normalized_inducing_maps
    {G EG EB EK A : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (B K : Subgroup G) [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    [ChartedSpace EK K] [LieGroup (Chart EK) ∞ K] [CompactSpace K] [Finite ↥(B ⊓ K)]
    (m : B →* ↥(B ⊓ K)) (hm : Continuous m)
    (hret : ∀ z, m (Subgroup.inclusion inf_le_left z) = z)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (ℓ : B →* Multiplicative A)
    (hℓ : ContMDiff (Chart EB) (Chart A) ∞ (fun x ↦ (ℓ x).toAdd))
    (hℓM : ∀ z : ↥(B ⊓ K), ℓ (Subgroup.inclusion inf_le_left z) = 1)
    (b : G → B) (k : G → K)
    (hb : ContMDiff (Chart EG) (Chart EB) ∞ b) (hk : ContMDiff (Chart EG) (Chart EK) ∞ k)
    (hBK : ∀ x, (b x : G) * (k x : G) = x ∧ m (b x) = 1)
    (roots : Finset (A →ₗ[ℝ] ℝ)) :
    let S := Subgroup.connectedComponentOfOne G
    let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace EG G
    let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
    let D := B.comap S.subtype
    let F := K.comap S.subtype
    let qD := S.subtype.subgroupComap B
    let qF := S.subtype.subgroupComap K
    let qM : ↥(D ⊓ F) →* ↥(B ⊓ K) := S.subtype.subgroupComap (B ⊓ K)
    let ℓ₀ := ℓ.comp qD
    let d := mfderiv (Chart EB) (Chart A) (fun x ↦ (ℓ x).toAdd) 1
    let 𝔟 := GroupLieAlgebra (Chart EB) B
    Function.Surjective d →
    (∀ X : 𝔟, (∑ α ∈ roots, α) (d X) = LinearMap.trace ℝ 𝔟 (LieAlgebra.ad ℝ 𝔟 X)) →
    ∃ (cD : ChartedSpace EB D) (cF : ChartedSpace EK F),
      let := cD
      let := cF
      ∃ (lD : LieGroup (Chart EB) ∞ D) (lF : LieGroup (Chart EK) ∞ F),
      let := lD
      let := lF
      CompactSpace F ∧ Finite ↥(D ⊓ F) ∧
      ∃ (m₀ : D →* ↥(D ⊓ F)) (b₀ : S → D) (k₀ : S → F),
        Continuous m₀ ∧ qM.comp m₀ = m.comp qD ∧
        (∀ z, m₀ (Subgroup.inclusion inf_le_left z) = z) ∧
        SimplyConnectedSpace m₀.ker ∧ LocallyPathConnectedSpace m₀.ker ∧
        ContMDiff (Chart EG) (Chart EB) ∞ b₀ ∧ ContMDiff (Chart EG) (Chart EK) ∞ k₀ ∧
        (∀ x : S, qD (b₀ x) = b x ∧ qF (k₀ x) = k x) ∧
        (∀ x, (b₀ x : S) * (k₀ x : S) = x ∧ m₀ (b₀ x) = 1) ∧
        ContMDiff (Chart EB) (Chart A) ∞ (fun x : D ↦ (ℓ₀ x).toAdd) ∧
        (∀ z : ↥(D ⊓ F), ℓ₀ (Subgroup.inclusion inf_le_left z) = 1) ∧
        IsLocalDiffeomorph (Chart EB) (Chart EB) ∞ (qD : D → B) ∧
        Finite (D ⧸ Subgroup.connectedComponentOfOne D) ∧
        (m₀.ker.map D.subtype).map S.subtype = m.ker.map B.subtype ∧
        let d₀ := mfderiv (Chart EB) (Chart A) (fun x : D ↦ (ℓ₀ x).toAdd) 1
        let 𝔡 := GroupLieAlgebra (Chart EB) D
        Function.Surjective d₀ ∧
        ∀ X : 𝔡, (∑ α ∈ roots, α) (d₀ X) = LinearMap.trace ℝ 𝔡 (LieAlgebra.ad ℝ 𝔡 X) := by
  intro S _ hS D F qD qF qM ℓ₀ d 𝔟 hsurj htrace
  have hcomp := cartanRetraction_mem_identityComponent_of_connected_kernel
    B (B ⊓ K) inf_le_left m hret
  obtain ⟨m₀, eKer, hm₀, hpoint, hret₀, heKer, hsim, hlp⟩ :=
    exists_componentCartan_projection_with_kernel_topology B (B ⊓ K) inf_le_left m hm hret hcomp
  have hker : (m₀.ker.map D.subtype).map S.subtype = m.ker.map B.subtype := by
    ext x
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      let t : m₀.ker := ⟨b, hb⟩
      exact ⟨eKer t, (eKer t).property, congrArg Subtype.val (heKer t)⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨t, ht⟩ := eKer.surjective (⟨b, hb⟩ : m.ker)
      have h := heKer t
      rw [ht] at h
      exact ⟨((t : D) : S), ⟨t, t.property, rfl⟩, congrArg Subtype.val h.symm⟩
  have hSopen : IsOpenEmbedding (S.subtype : S → G) := hS.out.isOpenEmbedding_subtypeVal
  have hd : IsLocalHomeomorph (qD : D → B) := (hSopen.restrictPreimage (B : Set G)).isLocalHomeomorph
  have hf : IsOpenEmbedding (qF : F → K) := hSopen.restrictPreimage (K : Set G)
  let cD := localHomeomorphPullbackChartedSpace (V := EB) hd
  let cF := localHomeomorphPullbackChartedSpace (V := EK) hf.isLocalHomeomorph
  let := cD
  let := cF
  let lD := localHomeomorphPullback_lieGroup (V := EB) qD hd
  let lF := localHomeomorphPullback_lieGroup (V := EK) qF hf.isLocalHomeomorph
  let := lD
  let := lF
  have hqDiff : IsLocalDiffeomorph (Chart EB) (Chart EB) ∞ (qD : D → B) :=
    localHomeomorphPullback_isLocalDiffeomorph (U := D) (B := B) (f := qD) hd
  have hcmp : CompactSpace F := by
    apply isCompact_univ_iff.mp
    apply hf.isEmbedding.isCompact_iff.mpr
    have hrange : (qF : F → K) '' Set.univ = K.subtype ⁻¹' (S : Set G) := by
      ext x
      constructor
      · rintro ⟨y, _, rfl⟩
        exact ((y : F) : S).property
      · intro hx
        exact ⟨⟨⟨x, hx⟩, x.property⟩, Set.mem_univ _, rfl⟩
    rw [hrange]
    exact (isClosed_connectedComponent.preimage continuous_subtype_val).isCompact
  have htrans : qM.comp m₀ = m.comp qD := MonoidHom.ext fun x ↦ Subtype.ext (hpoint x)
  have hfin : Finite ↥(D ⊓ F) := Finite.of_injective qM fun x y h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : ↥(B ⊓ K) ↦ (z : G)) h))
  have hbS (x : G) : (b x : G) ∈ S := by
    let v : m.ker := ⟨b x, (hBK x).2⟩
    have hv : v ∈ connectedComponent (1 : m.ker) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ _
    have hval : Continuous (fun y : m.ker ↦ ((y : B) : G)) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact hval.mapsTo_connectedComponent (1 : m.ker) hv
  have hkS (x : S) : (k x : G) ∈ S := by
    have heq : (b x : G)⁻¹ * (x : G) = (k x : G) :=
      inv_mul_eq_iff_eq_mul.mpr (hBK (x : G)).1.symm
    exact heq ▸ S.mul_mem (S.inv_mem (hbS x)) x.property
  let b₀ (x : S) : D := ⟨⟨b x, hbS x⟩, (b x).property⟩
  let k₀ (x : S) : F := ⟨⟨k x, hkS x⟩, (k x).property⟩
  let O : TopologicalSpace.Opens G := ⟨(S : Set G), hS.out⟩
  have hsi : ContMDiff (Chart EG) (Chart EG) ∞ (S.subtype : S → G) :=
    contMDiff_subtype_val (U := O)
  have hqFDiff : IsLocalDiffeomorph (Chart EK) (Chart EK) ∞ (qF : F → K) :=
    localHomeomorphPullback_isLocalDiffeomorph (U := F) (B := K) (f := qF) hf.isLocalHomeomorph
  have hbcont : Continuous b₀ :=
    ((hb.continuous.comp continuous_subtype_val).subtype_val.subtype_mk _).subtype_mk _
  have hkcont : Continuous k₀ :=
    ((hk.continuous.comp continuous_subtype_val).subtype_val.subtype_mk _).subtype_mk _
  have hb₀ : ContMDiff (Chart EG) (Chart EB) ∞ b₀ :=
    contMDiff_of_localDiffeomorph_comp hqDiff hbcont (hb.comp hsi)
  have hk₀ : ContMDiff (Chart EG) (Chart EK) ∞ k₀ :=
    contMDiff_of_localDiffeomorph_comp hqFDiff hkcont (hk.comp hsi)
  have hBK₀ (x : S) : (b₀ x : S) * (k₀ x : S) = x ∧ m₀ (b₀ x) = 1 := by
    refine ⟨Subtype.ext (hBK (x : G)).1, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact (hpoint (b₀ x)).trans (congrArg (fun z : ↥(B ⊓ K) ↦ (z : G)) (hBK (x : G)).2)
  have hℓ₀ : ContMDiff (Chart EB) (Chart A) ∞ (fun x : D ↦ (ℓ₀ x).toAdd) :=
    hℓ.comp hqDiff.contMDiff
  have hℓM₀ (z : ↥(D ⊓ F)) : ℓ₀ (Subgroup.inclusion inf_le_left z) = 1 := hℓM (qM z)
  let : CompleteSpace EB := FiniteDimensional.complete ℝ EB
  obtain ⟨e, _, he, _, _⟩ :=
    exists_real_complex_lieEquiv_of_localDiffeomorph (Chart EB) (Chart EB) qD hqDiff
  let d₀ := mfderiv (Chart EB) (Chart A) (fun x : D ↦ (ℓ₀ x).toAdd) 1
  have hderiv (X : GroupLieAlgebra (Chart EB) D) : d₀ X = d (e X) := by
    rw [he]
    exact mfderiv_comp_apply_of_eq (x := (1 : D)) (hℓ.mdifferentiableAt (by simp))
      (hqDiff.contMDiff.mdifferentiableAt (by simp)) qD.map_one X
  let : Finite ↥(D ⊓ F) := hfin
  let : SimplyConnectedSpace m₀.ker := hsim
  have hcompD : Finite (D ⧸ Subgroup.connectedComponentOfOne D) :=
    finite_components_of_finite_character_connected_kernel (M := ↥(D ⊓ F)) m₀
  refine ⟨cD, cF, lD, lF, hcmp, hfin, m₀, b₀, k₀, hm₀, htrans, hret₀, hsim, hlp,
    hb₀, hk₀, fun _ ↦ ⟨rfl, rfl⟩, hBK₀, hℓ₀, hℓM₀, hqDiff, hcompD, hker, ?_, ?_⟩
  · intro X
    obtain ⟨Y, hY⟩ := hsurj X
    exact ⟨e.symm Y, (hderiv _).trans ((congrArg d (e.apply_symm_apply Y)).trans hY)⟩
  · intro X
    rw [hderiv, htrace, ← LieAlgebra.conj_ad_apply, LinearMap.trace_conj']

end Langlands.RealCoveringGroups
