import LanglandsLean.AlgebraicGroups.RootData.DerivedCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviConnectedProductCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorInducingData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverPullbackMonodromy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCartanRoots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitCentralFactor

/-! # The covering product of the original Levi -/

noncomputable section

open LieAlgebra LieGroups LieModule RealCoveringGroup
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

local instance originalLeviProduct_finiteDimensional {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] : FiniteDimensional ℝ (GroupLieAlgebra (Chart E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

section

variable {ι G X : Type*} [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    {H : Option ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)]
    (C : AlgebraicDoubleCover G X) (B K L : Subgroup G)
    (f : ∀ i, H i →* G)

set_option quotPrecheck false in
local notation "Q[" i "]" => doubleCoverPullbackSubgroup C (f i)
local notation "R[" i "]" => Subgroup.connectedComponentOfOne (Q[i])
set_option quotPrecheck false in
local notation "s[" i "]" => (doubleCoverPullback C (f i)).proj.comp (R[i]).subtype
local notation "T" => Subgroup.connectedComponentOfOne (C.preimage L)
set_option quotPrecheck false in
local notation "BL" => (preimageCover C L).preimage (B.subgroupOf L)
set_option quotPrecheck false in
local notation "KL" => (preimageCover C L).preimage (K.subgroupOf L)

/-- The specified finite central covering of the Levi identity component.
The factors are the connected pullbacks, and the maps into the covering
Levi are their second projections. The Borel and compact inverse images
use the composite of the first projection and the prescribed factor map.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
structure OriginalLeviCoveringProduct where
  levi_covering : IsCoveringMap (C.proj.subgroupComap L : C.preimage L → L)
  base_levi_locallyPathConnected : LocallyPathConnectedSpace L
  base_connected (i : ι) : ConnectedSpace (H (some i))
  base_finite_kernel (i : ι) : Finite (f (some i)).ker
  full_projection_covering (i : ι) :
    IsCoveringMap ((doubleCoverPullback C (f (some i))).proj : Q[some i] → H (some i))
  full_connected_or_split (i : ι) :
    ConnectedSpace (Q[some i]) ∨ ∃ sectionHom : H (some i) →* Q[some i],
      Continuous sectionHom ∧
        (doubleCoverPullback C (f (some i))).proj.comp sectionHom = MonoidHom.id (H (some i))
  projection_covering (i : Option ι) : IsCoveringMap (s[i] : R[i] → H i)
  projection_surjective (i : Option ι) : Function.Surjective (s[i])
  projection_finite_kernel (i : Option ι) : Finite (s[i]).ker
  center_projection_bijective : Function.Bijective (s[none])
  coordinate (i : Option ι) : R[i] →* C.preimage L
  coordinate_to_total (i : Option ι) :
    (C.preimage L).subtype.comp (coordinate i) =
      (doubleCoverPullbackToTotal C (f i)).comp (R[i]).subtype
  commute : Pairwise fun i j ↦ ∀ x y, Commute (coordinate i x) (coordinate j y)
  multiply : (∀ i, R[i]) →* T
  multiply_eq : (T).subtype.comp multiply = MonoidHom.noncommPiCoprod coordinate commute
  open_component : IsOpen (T : Set (C.preimage L))
  surjective : Function.Surjective multiply
  covering : IsCoveringMap (multiply : (∀ i, R[i]) → T)
  finite_kernel : Finite multiply.ker
  central_kernel : multiply.ker ≤ Subgroup.center (∀ i, R[i])
  borel_preimage : ((BL).comap (T).subtype).comap multiply =
    Subgroup.pi Set.univ (fun i ↦ (B.comap (f i)).comap (s[i]))
  compact_preimage : ((KL).comap (T).subtype).comap multiply =
    Subgroup.pi Set.univ (fun i ↦ (K.comap (f i)).comap (s[i]))

end

set_option backward.isDefEq.respectTransparency false in
/-- Construct the covering product from the split centre and the simple
ideal ranges of the original factor maps. The inducing subgroups are the
inverse images under those same maps, including at the central coordinate.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_originalLeviCoveringProduct
    {ι G X E A : Type*} [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (C : AlgebraicDoubleCover G X) (hC : IsTopologicalDoubleCover C) (B K L : Subgroup G)
    [ChartedSpace E L] [LieGroup (Chart E) ∞ L]
    [HasCentralRadical ℝ (GroupLieAlgebra (Chart E) L)]
    (r : L →* Aˣ) (hr : ContMDiff (Chart E) (Chart A) ∞ r) (hri : Function.Injective r)
    (j : ι ≃ {I : LieIdeal ℝ (derivedSeries ℝ (GroupLieAlgebra (Chart E) L) 1) // IsAtom I})
    {F H : Option ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, FiniteDimensional ℝ (F i)]
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    [∀ i, ChartedSpace (F i) (H i)] [∀ i, LieGroup (Chart (F i)) ∞ (H i)]
    [∀ i, T2Space (H i)] [∀ i, ConnectedSpace (H i)]
    [SimplyConnectedSpace (H none)] [LocallyPathConnectedSpace (H none)] [IsMulTorsionFree (H none)]
    (g : ∀ i, H i →* L) [∀ i, Finite (g i).ker]
    (hg : ∀ i, ContMDiff (Chart (F i)) (Chart E) ∞ (g i))
    (hg0 : Function.Injective (g none))
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) L)) [a.IsCartanSubalgebra]
    (aH : ∀ i, LieSubalgebra ℝ (GroupLieAlgebra (Chart (F i)) (H i)))
    [∀ i, (aH i).IsCartanSubalgebra]
    (ha : ∀ X ∈ a, ∀ Y ∈ a, ⁅X, Y⁆ = 0)
    (haH : ∀ i, aH i ≤ a.comap (homLieHom (g i) (hg i))) :
    let B_L := B.subgroupOf L
    let K_L := K.subgroupOf L
    let B_C := (preimageCover C L).preimage B_L
    let K_C := (preimageCover C L).preimage K_L
    let f (i : Option ι) := L.subtype.comp (g i)
    let B_H (i : Option ι) := B.comap (f i)
    let K_H (i : Option ι) := K.comap (f i)
    ∀ [DiscreteTopology ↥(B_C ⊓ K_C)]
      (m : B_C →* ↥(B_C ⊓ K_C)) [m_simplyConnected : SimplyConnectedSpace m.ker]
      [m_locallyPathConnected : LocallyPathConnectedSpace m.ker],
    Continuous m → (∀ z, m (Subgroup.inclusion inf_le_left z) = z) →
    ∀ (m_H : ∀ i, B_H i →* ↥(B_H i ⊓ K_H i))
      [∀ i, SimplyConnectedSpace (m_H i).ker] [∀ i, LocallyPathConnectedSpace (m_H i).ker]
      (b_H : ∀ i, H i → B_H i) (k_H : ∀ i, H i → K_H i),
    (∀ i (x : H i), (b_H i x : H i) * (k_H i x : H i) = x ∧ m_H i (b_H i x) = 1) →
    (∀ i ≠ none, Finite (Subgroup.center (H i))) →
    (∀ i ≠ none, Subgroup.center (H i) ≤ K_H i) →
    B_L ⊓ K_L = Subgroup.centralizer
      (exponentialSubgroup (M := Chart E) a.toSubmodule : Set L) ⊓ K_L →
    (∀ i, B_H i ⊓ K_H i = Subgroup.centralizer
      (exponentialSubgroup (M := Chart (F i)) (aH i).toSubmodule : Set (H i)) ⊓ K_H i) →
    (∀ i, Function.Injective (homLieHom (g i) (hg i))) →
    (∀ i, (homLieHom (g i) (hg i)).toLinearMap.range =
      i.elim (center ℝ (GroupLieAlgebra (Chart E) L)).toSubmodule
        (fun k ↦ (j k).val.toSubmodule.map
          (derivedSeries ℝ (GroupLieAlgebra (Chart E) L) 1).incl.toLinearMap)) →
    Nonempty (OriginalLeviCoveringProduct C B K L f) := by
  intro B_L K_L B_C K_C f B_H K_H hDiscrete m hmSimplyConnected hmLocallyPathConnected
    hm hret m_H _ _ b_H k_H hBK hfin hcent hM hMH hdi hV
  let : DiscreteTopology
      ↥(B_L.comap (C.proj.subgroupComap L) ⊓ K_L.comap (C.proj.subgroupComap L)) :=
    hDiscrete
  let m₀ : B_L.comap (C.proj.subgroupComap L) →*
      ↥(B_L.comap (C.proj.subgroupComap L) ⊓ K_L.comap (C.proj.subgroupComap L)) := m
  let : SimplyConnectedSpace m₀.ker := hmSimplyConnected
  let : LocallyPathConnectedSpace m₀.ker := hmLocallyPathConnected
  let U (i : Option ι) := (m_H i).ker.map (B_H i).subtype
  have htop (i : Option ι) :
      SimplyConnectedSpace (U i) ∧ LocallyPathConnectedSpace (U i) ∧ U i ≤ B_H i :=
    inducing_retraction_kernel_image_topology (B_H i) (m_H i)
  let (i : Option ι) : SimplyConnectedSpace (U i) := (htop i).1
  let (i : Option ι) : LocallyPathConnectedSpace (U i) := (htop i).2.1
  have hUB (i : Option ι) : U i ≤ B_H i := (htop i).2.2
  have hUK (i : Option ι) (x : H i) :
      ∃ u : U i, ∃ k : K_H i, (u : H i) * (k : H i) = x :=
    ⟨⟨b_H i x, b_H i x, (hBK i x).2, rfl⟩, k_H i x, (hBK i x).1⟩
  have hU (i : Option ι) : (U i).map (g i) ≤ B_L := by
    rintro _ ⟨x, hx, rfl⟩
    exact hUB i hx
  have hK (i : Option ι) : (K_H i).map (g i) ≤ K_L := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  obtain ⟨hs, hsZ, u, hu, _, hcomm, q, hq, hopen, hsurj, hcover, hfq, hcq, hB, hK⟩ :=
    exists_levi_covering_product_of_connected_pullbacks C hC L r hr hri j g hg hg0
      B_L K_L m₀ hm hret B_H K_H U hUK hUB hU hK hfin hcent a aH ha haH hM hMH hdi hV
  have hf (i : Option ι) : Continuous (f i) :=
    continuous_subtype_val.comp (hg i).continuous
  have hF (i : ι) : IsTopologicalDoubleCover (doubleCoverPullback C (f (some i))) :=
    isTopologicalDoubleCover_doubleCoverPullback C (f (some i)) hC (hf (some i))
  exact ⟨{
    levi_covering := preimage_proj_isCoveringMap C L hC
    base_levi_locallyPathConnected := ChartedSpace.locallyPathConnectedSpace E L
    base_connected := fun i ↦ inferInstanceAs (ConnectedSpace (H (some i)))
    base_finite_kernel := fun i ↦ by
      change Finite (L.subtype.comp (g (some i))).ker
      rw [MonoidHom.ker_comp_of_injective (g (some i)) L.subtype Subtype.val_injective]
      infer_instance
    full_projection_covering := hF
    full_connected_or_split := fun i ↦ by
      let : LocallyPathConnectedSpace (H (some i)) :=
        ChartedSpace.locallyPathConnectedSpace (F (some i)) (H (some i))
      let : PathConnectedSpace (H (some i)) := PathConnectedSpace.of_locallyPathConnectedSpace
      by_cases h : PathConnectedSpace (doubleCoverPullbackSubgroup C (f (some i)))
      · exact Or.inl h.connectedSpace
      · exact Or.inr (exists_doubleCoverPullback_section_of_not_pathConnected
          C (f (some i)) hC (hf (some i)) h)
    projection_covering := fun i ↦ (hs i).1
    projection_surjective := fun i ↦ (hs i).2.1
    projection_finite_kernel := fun i ↦ (hs i).2.2
    center_projection_bijective := hsZ
    coordinate := u
    coordinate_to_total := hu
    commute := hcomm
    multiply := q
    multiply_eq := hq
    open_component := hopen
    surjective := hsurj
    covering := hcover
    finite_kernel := hfq
    central_kernel := hcq
    borel_preimage := hB
    compact_preimage := hK }⟩

set_option backward.isDefEq.respectTransparency false in
/-- Inducing data in the pullback charts of a factor projection. This
applies to the full pullback and to the projection of its identity
component. The Cartan retraction projects to the original one on the
base Borel, and the actual Borel projection is a local diffeomorphism.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem originalLeviFactor_inducing_on_projection
    {G Q E J W : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (p : Q →* G) (hp : IsCoveringMap (p : Q → G)) (hs : Function.Surjective p)
    [p_finite : Finite p.ker]
    (B K : Subgroup G) [ChartedSpace J B] [LieGroup (Chart J) ∞ B]
    [ChartedSpace W K] [LieGroup (Chart W) ∞ K] [CompactSpace K]
    [Finite ↥(B ⊓ K)] [DiscreteTopology ↥(B ⊓ K)]
    (m : B →* ↥(B ⊓ K)) [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (hm : Continuous m) (hret : ∀ z, m (Subgroup.inclusion inf_le_left z) = z)
    (b : G → B) (k : G → K)
    (hb : ContMDiff (Chart E) (Chart J) ∞ b) (hk : ContMDiff (Chart E) (Chart W) ∞ k)
    (hBK : ∀ x, (b x : G) * (k x : G) = x ∧ m (b x) = 1) :
    let B_Q := B.comap p
    let K_Q := K.comap p
    let q_B := p.subgroupComap B
    let q_M : ↥(B_Q ⊓ K_Q) →* ↥(B ⊓ K) := p.subgroupComap (B ⊓ K)
    let hB := (hp.restrictPreimage (B : Set G)).isLocalHomeomorph
    let hK := (hp.restrictPreimage (K : Set G)).isLocalHomeomorph
    letI : ChartedSpace E Q := localHomeomorphPullbackChartedSpace (V := E) hp.isLocalHomeomorph
    letI : ChartedSpace J B_Q := localHomeomorphPullbackChartedSpace (V := J) hB
    letI : ChartedSpace W K_Q := localHomeomorphPullbackChartedSpace (V := W) hK
    LieGroup (Chart E) ∞ Q ∧ LieGroup (Chart J) ∞ B_Q ∧ LieGroup (Chart W) ∞ K_Q ∧
    CompactSpace K_Q ∧ Finite ↥(B_Q ⊓ K_Q) ∧
    IsLocalDiffeomorph (Chart J) (Chart J) ∞ q_B ∧
    ∃ (m_Q : B_Q →* ↥(B_Q ⊓ K_Q)) (b_Q : Q → B_Q) (k_Q : Q → K_Q),
      Continuous m_Q ∧ m_Q.comp (Subgroup.inclusion inf_le_left) = MonoidHom.id ↥(B_Q ⊓ K_Q) ∧
      q_M.comp m_Q = m.comp q_B ∧
      SimplyConnectedSpace m_Q.ker ∧ LocallyPathConnectedSpace m_Q.ker ∧
      ContMDiff (Chart E) (Chart J) ∞ b_Q ∧ ContMDiff (Chart E) (Chart W) ∞ k_Q ∧
      ∀ x, (b_Q x : Q) * (k_Q x : Q) = x := by
  intro B_Q K_Q q_B q_M hB hK
  let : ChartedSpace E Q := localHomeomorphPullbackChartedSpace (V := E) hp.isLocalHomeomorph
  let : ChartedSpace J B_Q := localHomeomorphPullbackChartedSpace (V := J) hB
  let : ChartedSpace W K_Q := localHomeomorphPullbackChartedSpace (V := W) hK
  obtain ⟨lieQ, lieB, lieK, hcompact, _, m_Q, b_Q, k_Q, hm_Q, hret_Q, hcomm, hc, hl,
      hb_Q, hk_Q, hBK_Q⟩ :=
    exists_leviFactor_inducing_data_of_covering p hp hs B K m hm hret b k hb hk hBK
  have hfinite : Finite ↥(B_Q ⊓ K_Q) := finite_comap_of_finite_ker p (B ⊓ K)
  have hq_B : IsLocalDiffeomorph (Chart J) (Chart J) ∞ q_B :=
    localHomeomorphPullback_isLocalDiffeomorph (V := J) hB
  exact ⟨lieQ, lieB, lieK, hcompact, hfinite, hq_B, m_Q, b_Q, k_Q, hm_Q,
    MonoidHom.ext hret_Q, hcomm, hc, hl, hb_Q, hk_Q, hBK_Q⟩

set_option backward.isDefEq.respectTransparency false in
attribute [local instance] realVectorGroupChartedSpace realVectorGroupLieGroup in
/-- The split central coordinate on the original real Levi, in ambient
logarithm coordinates. The positive exponential has the full central
Borel and trivial compact inverse image. Its logarithm is the original
ambient Borel logarithm evaluated on that exponential.

Blueprint: unitary_shimura.split_central_character_unitarity
-/
theorem exists_originalLevi_splitCentralCoordinate
    {G E E_L E_B V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E_L] [NormedSpace ℝ E_L] [FiniteDimensional ℝ E_L] [CompleteSpace E_L]
    [NormedAddCommGroup E_B] [NormedSpace ℝ E_B] [FiniteDimensional ℝ E_B] [CompleteSpace E_B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    [IsKilling ℝ (GroupLieAlgebra (Chart E) G)]
    (L B : Subgroup G) [ChartedSpace E_L L] [LieGroup (Chart E_L) ∞ L]
    [ChartedSpace E_B B] [LieGroup (Chart E_B) ∞ B]
    (hL : ContMDiff (Chart E_L) (Chart E) ∞ L.subtype)
    (hB : ContMDiff (Chart E_B) (Chart E) ∞ B.subtype)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra (Chart E) G)]
    (c : a ≃ₗ[ℝ] V) (ν : a →ₗ[ℝ] ℂ)
    (θ : MulAut G) (hθ : ContMDiff (Chart E) (Chart E) ∞ θ)
    (hθa : ∀ X : a, homLieDifferential (I := Chart E) (J := Chart E) θ.toMonoidHom
      (X : GroupLieAlgebra (Chart E) G) = -(X : GroupLieAlgebra (Chart E) G))
    (pos : Multiplicative V →* G) (hposi : Function.Injective pos)
    (hpos : ∀ X : V, pos (Multiplicative.ofAdd X) =
      lieGroupExp (I := Chart E) (c.symm X : GroupLieAlgebra (Chart E) G))
    (ℓ : B →* Multiplicative V)
    (hℓ : ContMDiff (Chart E_B) (Chart V) ∞ (fun b ↦ (ℓ b).toAdd)) :
    let dL := homLieHom L.subtype hL
    let dB := homLieHom B.subtype hB
    Function.Injective dL →
    dL.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule →
    Function.Injective dB →
    a.toSubmodule ≤ dB.toLinearMap.range →
    (∀ X : GroupLieAlgebra (Chart E_B) B, ∀ hX : dB X ∈ a,
      mfderiv (Chart E_B) (Chart V) (fun b ↦ (ℓ b).toAdd) 1 X = c ⟨dB X, hX⟩) →
    let Z := (imaginaryLeviCenterCartan a ν).map c.toLinearMap
    ∃ (p : Multiplicative Z →* L) (hp : ContMDiff (Chart Z) (Chart E_L) ∞ p),
      Function.Injective p ∧ Function.Injective (homLieHom p hp) ∧
      (homLieHom p hp).toLinearMap.range = (center ℝ (GroupLieAlgebra (Chart E_L) L)).toSubmodule ∧
      let p_G := L.subtype.comp p
      B.comap p_G = ⊤ ∧ (cartanFixedSubgroup θ).comap p_G = ⊥ ∧
      (∀ b : B.comap p_G, (ℓ (p_G.subgroupComap B b)).toAdd = ((b : Multiplicative Z).toAdd : V)) ∧
      ∀ X : GroupLieAlgebra (Chart Z) (Multiplicative Z),
        LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ X) = 0 := by
  intro dL dB hdLi hdL hdBi hBRange hBLog Z
  obtain ⟨cL, hcLi, hcLRange, hcL⟩ :=
    exists_originalLevi_centerCartan_linearMap_in_log_coordinates a ν dL hdLi hdL c
  let v := a.toSubmodule.subtype.comp c.symm.toLinearMap
  have hrange : (v.comp Z.subtype).range ≤ dB.toLinearMap.range := by
    rintro _ ⟨z, rfl⟩
    exact hBRange (c.symm (z : V)).property
  have hlog (Y : GroupLieAlgebra (Chart E_B) B) (z : Z) (hy : dB Y = v (z : V)) :
      mfderiv (Chart E_B) (Chart V) (fun b ↦ (ℓ b).toAdd) 1 Y = (z : V) := by
    have hmem : dB Y ∈ a := hy.symm ▸ (c.symm (z : V)).property
    rw [hBLog Y hmem]
    have he : (⟨dB Y, hmem⟩ : a) = c.symm (z : V) := Subtype.ext hy
    rw [he, c.apply_symm_apply]
  obtain ⟨p, hp, hpi, hpdi, hpRange, hpExp, q, hq, hqLog, htr⟩ :=
    exists_levi_splitCentral_covering_coordinate L.subtype hL L.subtype_injective B hB
      Z cL hcLi hcLRange v pos hposi hpos hcL ℓ hℓ hdBi hrange hlog
  let p_G := L.subtype.comp p
  have hpb : B.comap p_G = ⊤ := by
    apply top_unique
    intro x _
    change p_G x ∈ B
    have he := DFunLike.congr_fun hq x
    change (q x : G) = p_G x at he
    exact he ▸ (q x).property
  have hpk : (cartanFixedSubgroup θ).comap p_G = ⊥ :=
    comap_cartanFixedSubgroup_eq_bot_of_antifixed_exponential (v.comp Z.subtype) p_G
      (L.subtype_injective.comp hpi) (fun z ↦ (hpExp z).trans (hpos (z : V)))
      θ hθ (fun z ↦ hθa (c.symm (z : V)))
  exact ⟨p, hp, hpi, hpdi, hpRange, hpb, hpk, fun b ↦ hqLog b (p_G.subgroupComap B b) rfl, htr⟩

@[instance_reducible]
private def leviProductGroup {ι : Type*} {M : Type u} {H : ι → Type u}
    [Group M] [∀ i, Group (H i)] (i : Option ι) : Group (i.elim M H) :=
  Option.casesOn (motive := fun j ↦ Group (j.elim M H)) i
    (inferInstanceAs (Group M)) (fun j ↦ inferInstanceAs (Group (H j)))

@[instance_reducible]
private def leviProductTopology {ι : Type*} {M : Type u} {H : ι → Type u}
    [TopologicalSpace M] [∀ i, TopologicalSpace (H i)] (i : Option ι) :
    TopologicalSpace (i.elim M H) :=
  Option.casesOn (motive := fun j ↦ TopologicalSpace (j.elim M H)) i
    (inferInstanceAs (TopologicalSpace M)) (fun j ↦ inferInstanceAs (TopologicalSpace (H j)))

private theorem leviProduct_isTopologicalGroup {ι : Type*} {M : Type u} {H : ι → Type u}
    [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    (i : Option ι) : @IsTopologicalGroup (i.elim M H) (leviProductTopology i)
      (leviProductGroup i) := by
  cases i with
  | none => exact ‹IsTopologicalGroup M›
  | some j => exact inferInstanceAs (IsTopologicalGroup (H j))

private def leviProductHom {ι L : Type*} {M : Type u} {H : ι → Type u}
    [Group M] [∀ i, Group (H i)] [Group L] (gZ : M →* L) (gH : ∀ i, H i →* L)
    (i : Option ι) :
    letI : Group (i.elim M H) := leviProductGroup i
    i.elim M H →* L := by
  cases i with
  | none => exact gZ
  | some j => exact gH j

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
attribute [local instance] realVectorGroupChartedSpace realVectorGroupLieGroup in
/-- The product on the original covering Levi is the product of the
connected pullbacks of the specified simple maps and the positive
central map. The positive and compact factorizations are required
only on the simple factors.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_originalLeviCoveringProduct_of_splitCentre_and_simple_factors
    {ι G X E A : Type*} [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (C : AlgebraicDoubleCover G X) (hC : IsTopologicalDoubleCover C) (B K L : Subgroup G)
    [ChartedSpace E L] [LieGroup (Chart E) ∞ L]
    [HasCentralRadical ℝ (GroupLieAlgebra (Chart E) L)]
    (r : L →* Aˣ) (hr : ContMDiff (Chart E) (Chart A) ∞ r) (hri : Function.Injective r)
    (j : ι ≃ {I : LieIdeal ℝ (derivedSeries ℝ (GroupLieAlgebra (Chart E) L) 1) // IsAtom I})
    (Z : Submodule ℝ V) (gZ : Multiplicative Z →* L)
    (hgZ : ContMDiff (Chart Z) (Chart E) ∞ gZ) (hgZi : Function.Injective gZ)
    (hZd : Function.Injective (homLieHom gZ hgZ))
    (hZRange : (homLieHom gZ hgZ).toLinearMap.range =
      (center ℝ (GroupLieAlgebra (Chart E) L)).toSubmodule)
    (hBZ : B.comap (L.subtype.comp gZ) = ⊤)
    (hKZ : K.comap (L.subtype.comp gZ) = ⊥)
    {H F : ι → Type}
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    [∀ i, T2Space (H i)] [∀ i, ConnectedSpace (H i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, CompleteSpace (F i)]
    [∀ i, ChartedSpace (F i) (H i)] [∀ i, LieGroup (Chart (F i)) ∞ (H i)]
    (gH : ∀ i, H i →* L) (hgH : ∀ i, ContMDiff (Chart (F i)) (Chart E) ∞ (gH i))
    [∀ i, Finite (gH i).ker]
    (hHd : ∀ i, Function.Injective (homLieHom (gH i) (hgH i)))
    (hHRange : ∀ i, (homLieHom (gH i) (hgH i)).toLinearMap.range =
      (j i).val.toSubmodule.map (derivedSeries ℝ (GroupLieAlgebra (Chart E) L) 1).incl.toLinearMap)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) L)) [a.IsCartanSubalgebra]
    (aH : ∀ i, LieSubalgebra ℝ (GroupLieAlgebra (Chart (F i)) (H i)))
    [∀ i, (aH i).IsCartanSubalgebra]
    (ha : ∀ X ∈ a, ∀ Y ∈ a, ⁅X, Y⁆ = 0)
    (haH : ∀ i, aH i ≤ a.comap (homLieHom (gH i) (hgH i))) :
    let B_L := B.subgroupOf L
    let K_L := K.subgroupOf L
    let B_H (i : ι) := B.comap (L.subtype.comp (gH i))
    let K_H (i : ι) := K.comap (L.subtype.comp (gH i))
    ∀ [Finite ↥(B_L ⊓ K_L)]
      (m_L : B_L →* ↥(B_L ⊓ K_L)) [SimplyConnectedSpace m_L.ker] [LocallyPathConnectedSpace m_L.ker],
    Continuous m_L → (∀ z, m_L (Subgroup.inclusion inf_le_left z) = z) →
    ∀ (m_H : ∀ i, B_H i →* ↥(B_H i ⊓ K_H i))
      [∀ i, SimplyConnectedSpace (m_H i).ker] [∀ i, LocallyPathConnectedSpace (m_H i).ker]
      (b_H : ∀ i, H i → B_H i) (k_H : ∀ i, H i → K_H i),
    (∀ i (x : H i), (b_H i x : H i) * (k_H i x : H i) = x ∧ m_H i (b_H i x) = 1) →
    (∀ i, Finite (Subgroup.center (H i))) →
    (∀ i, Subgroup.center (H i) ≤ K_H i) →
    B.subgroupOf L ⊓ K.subgroupOf L = Subgroup.centralizer
      (exponentialSubgroup (M := Chart E) a.toSubmodule : Set L) ⊓ K.subgroupOf L →
    (∀ i, B_H i ⊓ K_H i = Subgroup.centralizer
      (exponentialSubgroup (M := Chart (F i)) (aH i).toSubmodule : Set (H i)) ⊓ K_H i) →
    let H' (i : Option ι) : Type := i.elim (Multiplicative Z) H
    letI : ∀ i, Group (H' i) := leviProductGroup (M := Multiplicative Z) (H := H)
    letI : ∀ i, TopologicalSpace (H' i) :=
      leviProductTopology (M := Multiplicative Z) (H := H)
    letI : IsTopologicalGroup (Multiplicative Z) :=
      topologicalGroup_of_lieGroup (G := Multiplicative Z) (Chart Z) ∞
    letI : ∀ i, IsTopologicalGroup (H' i) :=
      leviProduct_isTopologicalGroup (M := Multiplicative Z) (H := H)
    let g : ∀ i, H' i →* L := leviProductHom (M := Multiplicative Z) (H := H) (L := L) gZ gH
    Nonempty (OriginalLeviCoveringProduct (H := H') C B K L
      (fun i ↦ L.subtype.comp (g i))) := by
  intro B_L K_L B_H K_H _ m_L _ _ hm_L hret_L m_H _ _ b_H k_H hBK hfin hcent hM hMH
    H' g
  let : ∀ i, Group (H' i) := leviProductGroup (M := Multiplicative Z) (H := H)
  let : ∀ i, TopologicalSpace (H' i) :=
    leviProductTopology (M := Multiplicative Z) (H := H)
  let : IsTopologicalGroup (Multiplicative Z) :=
    topologicalGroup_of_lieGroup (G := Multiplicative Z) (Chart Z) ∞
  let : ∀ i, IsTopologicalGroup (H' i) :=
    leviProduct_isTopologicalGroup (M := Multiplicative Z) (H := H)
  let p_L := C.proj.subgroupComap L
  let B_C := B_L.comap p_L
  let K_C := K_L.comap p_L
  let : Finite p_L.ker := proj_ker_finite (preimageCover C L)
  let : Finite ↥(B_C ⊓ K_C) := finite_comap_of_finite_ker p_L (B_L ⊓ K_L)
  let hDiscrete : DiscreteTopology ↥(B_C ⊓ K_C) := Finite.instDiscreteTopology
  let : DiscreteTopology
      ↥((preimageCover C L).preimage (B.subgroupOf L) ⊓
        (preimageCover C L).preimage (K.subgroupOf L)) := hDiscrete
  obtain ⟨m, hm, hret, _, hsim, hpath⟩ :=
    exists_leviFactor_inducing_retraction_of_covering p_L (preimage_proj_isCoveringMap C L hC)
      B_L K_L m_L hm_L hret_L
  let := hsim
  let := hpath
  let F' (i : Option ι) : Type := i.elim Z F
  let (i : Option ι) : NormedAddCommGroup (F' i) := by cases i <;> dsimp [F'] <;> infer_instance
  let (i : Option ι) : NormedSpace ℝ (F' i) := by cases i <;> dsimp [F'] <;> infer_instance
  let (i : Option ι) : FiniteDimensional ℝ (F' i) := by cases i <;> dsimp [F'] <;> infer_instance
  let (i : Option ι) : CompleteSpace (F' i) := FiniteDimensional.complete ℝ (F' i)
  let (i : Option ι) : ChartedSpace (F' i) (H' i) := by cases i <;> dsimp [H', F'] <;> infer_instance
  let (i : Option ι) : LieGroup (Chart (F' i)) ∞ (H' i) := by
    cases i <;> dsimp [H', F'] <;> infer_instance
  let (i : Option ι) : T2Space (H' i) := by cases i <;> dsimp [H'] <;> infer_instance
  let (i : Option ι) : ConnectedSpace (H' i) := by
    cases i with
    | none => exact inferInstanceAs (ConnectedSpace Z)
    | some i => exact inferInstanceAs (ConnectedSpace (H i))
  let : SimplyConnectedSpace (H' none) := inferInstanceAs (SimplyConnectedSpace Z)
  let : LocallyPathConnectedSpace (H' none) := inferInstanceAs (LocallyPathConnectedSpace Z)
  let : IsAddTorsionFree Z := IsAddTorsionFree.of_isTorsionFree ℝ Z
  let : IsMulTorsionFree (H' none) := inferInstanceAs (IsMulTorsionFree (Multiplicative Z))
  have hg (i : Option ι) : ContMDiff (Chart (F' i)) (Chart E) ∞ (g i) := by
    cases i with
    | none => exact hgZ
    | some i => exact hgH i
  let (i : Option ι) : Finite (g i).ker := by
    cases i with
    | none =>
      change Finite gZ.ker
      rw [MonoidHom.ker_eq_bot _ hgZi]
      infer_instance
    | some i => exact inferInstanceAs (Finite (gH i).ker)
  let Z_L := GroupLieAlgebra (Chart Z) (Multiplicative Z)
  let dZ := homLieHom gZ hgZ
  have hdZ_center (X : Z_L) : dZ X ∈ (center ℝ (GroupLieAlgebra (Chart E) L)).toSubmodule := by
    rw [← hZRange]
    exact ⟨X, rfl⟩
  let : IsLieAbelian Z_L := by
    apply (isLieAbelian_iff_center_eq_top ℝ Z_L).mpr
    apply top_unique
    intro X _
    rw [LieModule.mem_maxTrivSubmodule]
    intro Y
    apply hZd
    rw [dZ.map_lie, map_zero]
    exact (LieModule.mem_maxTrivSubmodule ℝ _ _ _).mp (hdZ_center X) (dZ Y)
  let aZ : LieSubalgebra ℝ Z_L := ⊤
  let : aZ.IsCartanSubalgebra := inferInstanceAs ((⊤ : LieSubalgebra ℝ Z_L).IsCartanSubalgebra)
  let a' (i : Option ι) : LieSubalgebra ℝ (GroupLieAlgebra (Chart (F' i)) (H' i)) := by
    cases i with
    | none => exact aZ
    | some i => exact aH i
  let (i : Option ι) : (a' i).IsCartanSubalgebra := by
    cases i with
    | none => exact inferInstanceAs aZ.IsCartanSubalgebra
    | some i => exact inferInstanceAs (aH i).IsCartanSubalgebra
  have ha' (i : Option ι) : a' i ≤ a.comap (homLieHom (g i) (hg i)) := by
    cases i with
    | none =>
      intro X _
      change dZ X ∈ a
      exact Langlands.RootData.center_le_of_isCartanSubalgebra a (hdZ_center X)
    | some i => exact haH i
  let B' (i : Option ι) := B.comap (L.subtype.comp (g i))
  let K' (i : Option ι) := K.comap (L.subtype.comp (g i))
  have hB' : B' none = ⊤ := hBZ
  let m' (i : Option ι) : B' i →* ↥(B' i ⊓ K' i) := by
    cases i with
    | none => exact 1
    | some i => exact m_H i
  let b' (i : Option ι) : H' i → B' i := by
    cases i with
    | none => exact fun x ↦ ⟨x, hB'.symm ▸ Subgroup.mem_top x⟩
    | some i => exact b_H i
  let k' (i : Option ι) : H' i → K' i := by
    cases i with
    | none => exact fun _ ↦ 1
    | some i => exact k_H i
  have hkerZ : (m' none).ker = ⊤ := by
    change (1 : B' none →* ↥(B' none ⊓ K' none)).ker = ⊤
    exact MonoidHom.ker_one
  let eBZ : B' none ≃ₜ H' none :=
    (Homeomorph.setCongr (show (B' none : Set (H' none)) = Set.univ from
      congrArg (fun H : Subgroup (H' none) ↦ (H : Set (H' none))) hB')).trans
      (Homeomorph.Set.univ _)
  let eker : (m' none).ker ≃ₜ H' none :=
    ((Homeomorph.setCongr (show ((m' none).ker : Set (B' none)) = Set.univ from
      congrArg (fun H : Subgroup (B' none) ↦ (H : Set (B' none))) hkerZ)).trans
      (Homeomorph.Set.univ _)).trans eBZ
  let (i : Option ι) : SimplyConnectedSpace (m' i).ker := by
    cases i with
    | none => exact eker.toHomotopyEquiv.simplyConnectedSpace
    | some i => exact inferInstanceAs (SimplyConnectedSpace (m_H i).ker)
  let (i : Option ι) : LocallyPathConnectedSpace (m' i).ker := by
    cases i with
    | none => exact eker.isOpenEmbedding.locallyPathConnectedSpace
    | some i => exact inferInstanceAs (LocallyPathConnectedSpace (m_H i).ker)
  have hBK' (i : Option ι) (x : H' i) :
      (b' i x : H' i) * (k' i x : H' i) = x ∧ m' i (b' i x) = 1 := by
    cases i with
    | none => exact ⟨mul_one x, rfl⟩
    | some i => exact hBK i x
  have hfin' (i : Option ι) (hi : i ≠ none) : Finite (Subgroup.center (H' i)) := by
    cases i with
    | none => exact (hi rfl).elim
    | some i => exact hfin i
  have hcent' (i : Option ι) (hi : i ≠ none) : Subgroup.center (H' i) ≤ K' i := by
    cases i with
    | none => exact (hi rfl).elim
    | some i => exact hcent i
  have hMH' (i : Option ι) : B' i ⊓ K' i = Subgroup.centralizer
      (exponentialSubgroup (M := Chart (F' i)) (a' i).toSubmodule : Set (H' i)) ⊓ K' i := by
    cases i with
    | none =>
      change B' none ⊓ K' none = _ ⊓ K' none
      rw [show K' none = ⊥ from hKZ, inf_bot_eq, inf_bot_eq]
    | some i => exact hMH i
  have hdi (i : Option ι) : Function.Injective (homLieHom (g i) (hg i)) := by
    cases i with
    | none => exact hZd
    | some i => exact hHd i
  have hRange (i : Option ι) : (homLieHom (g i) (hg i)).toLinearMap.range =
      i.elim (center ℝ (GroupLieAlgebra (Chart E) L)).toSubmodule
        (fun k ↦ (j k).val.toSubmodule.map
          (derivedSeries ℝ (GroupLieAlgebra (Chart E) L) 1).incl.toLinearMap) := by
    cases i with
    | none => exact hZRange
    | some i => exact hHRange i
  exact exists_originalLeviCoveringProduct C hC B K L r hr hri j g hg hgZi a a' ha ha'
    m (m_simplyConnected := hsim) (m_locallyPathConnected := hpath)
    hm hret m' b' k' hBK' hfin' hcent' hM hMH' hdi hRange

end Langlands.RealCoveringGroups
