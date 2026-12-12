import LanglandsLean.AlgebraicGroups.RootData.DerivedCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveFactorTangent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCoverProductFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviFactorSubgroupImages
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringExponentialFactors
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
set_option maxHeartbeats 9500000 in
/-- Lift the product of the centre and the simple factors of the base Levi.
The Borel and compact subgroup equalities follow by inverse image along
the commutative square of the two multiplication maps.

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
    let f (i : Option ι) := L.subtype.comp (g i)
    let B_H (i : Option ι) := B.comap (f i)
    let K_H (i : Option ι) := K.comap (f i)
    ∀ [DiscreteTopology ↥(B_L ⊓ K_L)]
      (m : B_L →* ↥(B_L ⊓ K_L)),
    Continuous m → (∀ z : ↥(B_L ⊓ K_L), m (Subgroup.inclusion inf_le_left z) = z) →
    ∀ (m_H : ∀ i, B_H i →* ↥(B_H i ⊓ K_H i)) [∀ i, ConnectedSpace (m_H i).ker]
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
  intro B_L K_L f B_H K_H _ m hm hret m_H _ b_H k_H hBK hfin hcent hM hMH hdi hV
  let L₀ := Subgroup.connectedComponentOfOne L
  obtain ⟨hc, q, hq, hOpen, _, hqCover, hqFin, _, _, hqB, hqK⟩ :=
    exists_levi_product_of_base_simpleIdeals r hr hri j g hg hg0 hfin B_L K_L m hm hret
      B_H K_H m_H b_H k_H hBK (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      hcent a aH ha hdi hV (fun i _ hx ↦ haH i hx) hMH hM
  let p := C.proj.subgroupComap L
  let Q (i : Option ι) := doubleCoverPullbackSubgroup C (f i)
  let R (i : Option ι) := Subgroup.connectedComponentOfOne (Q i)
  let s (i : Option ι) := (doubleCoverPullback C (f i)).proj.comp (R i).subtype
  let w (i : Option ι) := (doubleCoverPullbackToTotal C (f i)).comp (R i).subtype
  have hp : IsCoveringMap (p : C.preimage L → L) := preimage_proj_isCoveringMap C L hC
  let : Finite p.ker := proj_ker_finite (preimageCover C L)
  have hf (i : Option ι) : Continuous (f i) := continuous_subtype_val.comp (hg i).continuous
  have hFull (i : Option ι) : IsTopologicalDoubleCover (doubleCoverPullback C (f i)) :=
    isTopologicalDoubleCover_doubleCoverPullback C (f i) hC (hf i)
  have hs (i : Option ι) : IsCoveringMap (s i : R i → H i) ∧
      Function.Surjective (s i) ∧ Finite (s i).ker := by
    let D := doubleCoverPullback C (f i)
    let : ChartedSpace (F i) (Q i) :=
      localHomeomorphPullbackChartedSpace (V := F i) (hFull i).isLocalHomeomorph
    let : LocallyConnectedSpace (Q i) := ChartedSpace.locallyConnectedSpace (F i) (Q i)
    have hopen : IsOpen (R i : Set (Q i)) := isOpen_connectedComponent
    have hloc : IsLocalHomeomorph (s i : R i → H i) :=
      (hFull i).isLocalHomeomorph.comp hopen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    have hsurj := surjective_hom_of_isLocalHomeomorph (s i) hloc
    let : Finite D.proj.ker := proj_ker_finite D
    change _ ∧ _ ∧ Finite (D.proj.comp (R i).subtype).ker
    rw [← MonoidHom.comap_ker]
    exact ⟨isCoveringMap_hom_of_isLocalHomeomorph (s i) hloc hsurj, hsurj,
      Finite.of_injective ((R i).subtype.subgroupComap D.proj.ker)
        (fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : D.proj.ker ↦ (z : Q i)) h)))⟩
  let (i : Option ι) : ConnectedSpace (R i) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let (i : Option ι) : Finite (s i).ker := (hs i).2.2
  have hw (i : Option ι) (x : R i) : C.proj (w i x) = (g i (s i x) : G) :=
    DFunLike.congr_fun (doubleCoverPullback_commutes C (f i)) (x : Q i)
  let u (i : Option ι) : R i →* C.preimage L := (w i).codRestrict (C.preimage L) fun x ↦ by
    change C.proj (w i x) ∈ L
    rw [hw]
    exact (g i (s i x)).property
  have hu (i : Option ι) : (C.preimage L).subtype.comp (u i) = w i := rfl
  have hcomp (i : Option ι) : p.comp (u i) = (g i).comp (s i) :=
    MonoidHom.ext fun x ↦ Subtype.ext (hw i x)
  have hsu (i : Option ι) : Continuous (u i) :=
    ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
  obtain ⟨z, ⟨_, hz, hzrange⟩, _⟩ :=
    existsUnique_covering_section_of_simplyConnected (s none) (hs none).1
  have hzs : Function.Surjective z := Set.range_eq_univ.mp
    (hzrange.trans (PreconnectedSpace.connectedComponent_eq_univ (1 : R none)))
  have hs0 : Function.Injective (s none) :=
    (show Function.RightInverse z (s none) from DFunLike.congr_fun hz).leftInverse_of_surjective hzs |>.injective
  have hucomm : Pairwise fun i k ↦ ∀ x y, Commute (u i x) (u k y) := by
    intro i k hik x y
    let hconn : ConnectedSpace (u k).range := isConnected_iff_connectedSpace.mp (isConnected_range (hsu k))
    have hx : u i x ∈ (Subgroup.centralizer (p '' ((u k).range : Set (C.preimage L)))).comap p := by
      change p (u i x) ∈ Subgroup.centralizer (p '' ((u k).range : Set (C.preimage L)))
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      change p (u k z) * p (u i x) = p (u i x) * p (u k z)
      rw [show p (u k z) = g k (s k z) from DFunLike.congr_fun (hcomp k) z,
        show p (u i x) = g i (s i x) from DFunLike.congr_fun (hcomp i) x]
      exact (hc hik (s i x) (s k z)).symm.eq
    rw [@centralizer_comap_image_eq_of_finite_ker _ _ _ _ _ _ _ p inferInstance (u k).range hconn] at hx
    exact ((Subgroup.mem_centralizer_iff.mp hx) (u k y) ⟨y, rfl⟩).symm
  let mult := MonoidHom.noncommPiCoprod u hucomm
  let sProd := MonoidHom.piMap s
  have hdiag : p.comp mult = (L₀.subtype.comp q).comp sProd := by
    apply MonoidHom.pi_ext
    intro i x
    have hsSingle : sProd (Pi.mulSingle i x) = Pi.mulSingle i (s i x) :=
      (Pi.mulSingle_op (fun k ↦ s k) (fun k ↦ (s k).map_one) i x).symm
    change p (MonoidHom.noncommPiCoprod u hucomm (Pi.mulSingle i x)) =
      (L₀.subtype.comp q) (sProd (Pi.mulSingle i x))
    rw [hsSingle, hq, MonoidHom.noncommPiCoprod_mulSingle, MonoidHom.noncommPiCoprod_mulSingle]
    exact DFunLike.congr_fun (hcomp i) x
  have hsProd : IsLocalHomeomorph (sProd : (∀ i, R i) → (∀ i, H i)) := by
    intro x
    choose e hx he using fun i ↦ (hs i).1.isLocalHomeomorph (x i)
    exact ⟨OpenPartialHomeomorph.pi e, fun i _ ↦ hx i, funext fun y ↦ funext fun i ↦ congrFun (he i) (y i)⟩
  have hmult : Continuous mult := by
    have h (t : Finset (Option ι)) : Continuous (fun x : ∀ i, R i ↦
        t.noncommProd (fun i ↦ u i (x i)) (fun i _ k _ hik ↦ hucomm hik _ _)) := by
      induction t using Finset.induction_on with
      | empty => simpa only [Finset.noncommProd_empty] using continuous_const
      | insert i t hi ht =>
        simp only [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
        exact ((hsu i).comp (continuous_apply i)).mul ht
    exact h Finset.univ
  have hloc : IsLocalHomeomorph (mult : (∀ i, R i) → C.preimage L) := by
    apply IsLocalHomeomorph.of_comp _ hp.isLocalHomeomorph hmult
    change IsLocalHomeomorph ((p.comp mult : (∀ i, R i) →* L) : (∀ i, R i) → L)
    rw [hdiag]
    exact (hOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp hqCover.isLocalHomeomorph).comp hsProd
  let T := Subgroup.connectedComponentOfOne (C.preimage L)
  obtain ⟨qCover, hQ, hOpenCover, hsurj, hcover⟩ :=
    exists_covering_connectedComponent_of_isLocalHomeomorph mult hloc
  let : Finite sProd.ker := Finite.of_injective
    (fun x : sProd.ker ↦ fun i ↦ (⟨(x : ∀ i, R i) i, congrFun (show sProd x = 1 from x.property) i⟩ : (s i).ker))
    (fun _ _ h ↦ Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i)))
  let : Finite (L₀.subtype.comp q).ker := by
    rw [MonoidHom.ker_comp_of_injective _ _ L₀.subtype_injective]
    exact hqFin
  have hqproj (x : ∀ i, R i) : p (qCover x : C.preimage L) = (q (sProd x) : L) :=
    (congrArg p (DFunLike.congr_fun hQ x)).trans (DFunLike.congr_fun hdiag x)
  let S := (L₀.subtype.comp q).ker.comap sProd
  let : Finite S := finite_comap_of_finite_ker sProd (L₀.subtype.comp q).ker
  have hle : qCover.ker ≤ S := by
    intro x hx
    change (q (sProd x) : L) = 1
    rw [← hqproj, MonoidHom.mem_ker.mp hx, Subgroup.coe_one, map_one]
  have hfinCover := Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  have hpre (D : Subgroup L) (hD : (D.comap L₀.subtype).comap q =
      Subgroup.pi Set.univ (fun i ↦ D.comap (g i))) :
      ((D.comap p).comap T.subtype).comap qCover =
        Subgroup.pi Set.univ (fun i ↦ (D.comap (g i)).comap (s i)) := by
    ext x
    change p (qCover x : C.preimage L) ∈ D ↔ (sProd x) ∈ Subgroup.pi Set.univ (fun i ↦ D.comap (g i))
    rw [hqproj]
    exact SetLike.ext_iff.mp hD (sProd x)
  exact ⟨{
    levi_covering := hp
    base_levi_locallyPathConnected := ChartedSpace.locallyPathConnectedSpace E L
    base_connected := fun i ↦ inferInstanceAs (ConnectedSpace (H (some i)))
    base_finite_kernel := fun i ↦ by
      change Finite (L.subtype.comp (g (some i))).ker
      rw [MonoidHom.ker_comp_of_injective (g (some i)) L.subtype Subtype.val_injective]
      infer_instance
    full_projection_covering := fun i ↦ hFull (some i)
    projection_covering := fun i ↦ (hs i).1
    projection_surjective := fun i ↦ (hs i).2.1
    projection_finite_kernel := fun i ↦ (hs i).2.2
    center_projection_bijective := ⟨hs0, (hs none).2.1⟩
    coordinate := u
    coordinate_to_total := hu
    commute := hucomm
    multiply := qCover
    multiply_eq := hQ
    open_component := hOpenCover
    surjective := hsurj
    covering := hcover
    finite_kernel := hfinCover
    central_kernel := LieGroups.ker_le_center_of_isCoveringMap qCover hcover
    borel_preimage := hpre B_L hqB
    compact_preimage := hpre K_L hqK }⟩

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
      IsLieAbelian (GroupLieAlgebra (Chart Z) (Multiplicative Z)) ∧
      (∀ (b : LieSubalgebra ℝ (GroupLieAlgebra (Chart E_L) L)) [b.IsCartanSubalgebra]
        (x : GroupLieAlgebra (Chart Z) (Multiplicative Z)), homLieHom p hp x ∈ b) ∧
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
  let d := homLieHom p hp
  have hcenter (x : GroupLieAlgebra (Chart Z) (Multiplicative Z)) :
      d x ∈ (center ℝ (GroupLieAlgebra (Chart E_L) L)).toSubmodule := by
    rw [← hpRange]
    exact ⟨x, rfl⟩
  let : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  exact ⟨p, hp, hpi, hpdi, hpRange, realVectorGroup_isLieAbelian Z,
    fun b _ x ↦ Langlands.RootData.center_le_of_isCartanSubalgebra b (hcenter x),
    hpb, hpk, fun b ↦ hqLog b (p_G.subgroupComap B b) rfl, htr⟩

end Langlands.RealCoveringGroups
