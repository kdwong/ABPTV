import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedFactorInducingMaps
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviPrincipalSeriesPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelLogarithmComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverPullback
import Mathlib.LinearAlgebra.Trace
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-! # Borel logarithms on the Levi covering product -/

noncomputable section

open LieAlgebra LieGroups LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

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
  have hpi : MonoidHom.piMap (fun j ↦ (C' j).subtype) (Pi.mulSingle i x) =
      Pi.mulSingle i (x : R i) := by
    funext j
    change ((Pi.mulSingle i x : ∀ k, C' k) j : R j) = Pi.mulSingle i (x : R i) j
    by_cases hj : j = i
    · subst j
      simp only [Pi.mulSingle_eq_same]
    · simp only [Pi.mulSingle_eq_of_ne hj, Subgroup.coe_one]
  rw [hpi]

/-- Restricting the product covering to one coordinate of an inverse-image
subgroup gives the original factor lift on that subgroup.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem factorProductSubgroupMap_mulSingle_coe
    {ι G : Type*} [Fintype ι] [DecidableEq ι] [Group G]
    {R : ι → Type*} [∀ i, Group (R i)]
    (S C : Subgroup G) (q : (∀ i, R i) →* S) (C' : ∀ i, Subgroup (R i))
    (hC : (C.comap S.subtype).comap q = Subgroup.pi Set.univ C')
    (f : ∀ i, R i →* G) (hc : Pairwise fun i j ↦ ∀ x y, Commute (f i x) (f j y))
    (hq : S.subtype.comp q = MonoidHom.noncommPiCoprod f hc)
    (i : ι) (x : C' i) :
    (factorProductSubgroupMap S C q C' hC (Pi.mulSingle i x) : G) = f i x := by
  rw [factorProductSubgroupMap_mulSingle_coe_of_coordinate]
  exact (DFunLike.congr_fun hq (Pi.mulSingle i (x : R i))).trans
    (MonoidHom.noncommPiCoprod_mulSingle f (hcomm := hc) i (x : R i))

set_option backward.isDefEq.respectTransparency false in
/-- The exact Borel inverse image on the binary Levi covering restricts
its central and simple coordinate homomorphisms into the actual Borel.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem exists_splitCenter_factorBorel_maps_of_comap
    {ι G Z : Type*} [DecidableEq ι] [Group G] [Group Z]
    {H : ι → Type*} [∀ i, Group (H i)]
    (S B : Subgroup G) (p : (Z × (∀ i, H i)) →* S)
    (D : ∀ i, Subgroup (H i))
    (hB : (B.comap S.subtype).comap p = (⊤ : Subgroup Z).prod (Subgroup.pi Set.univ D)) :
    ∃ (βZ : Z →* B) (β : ∀ i, D i →* B),
      (∀ z, (βZ z : G) = (p (z, 1) : G)) ∧
      ∀ i (x : D i), (β i x : G) = (p (1, Pi.mulSingle i (x : H i)) : G) := by
  let q := S.subtype.comp p
  let gZ := q.comp (MonoidHom.inl Z (∀ i, H i))
  let g (i : ι) := ((q.comp (MonoidHom.inr Z (∀ i, H i))).comp
    (MonoidHom.mulSingle H i)).comp (D i).subtype
  have hZ (z : Z) : gZ z ∈ B := by
    change (z, (1 : ∀ i, H i)) ∈ (B.comap S.subtype).comap p
    rw [hB]
    exact ⟨Subgroup.mem_top z, (Subgroup.pi Set.univ D).one_mem⟩
  have hD (i : ι) (x : D i) : g i x ∈ B := by
    change ((1 : Z), Pi.mulSingle i (x : H i)) ∈ (B.comap S.subtype).comap p
    rw [hB]
    refine ⟨Subgroup.mem_top _, fun j _ ↦ ?_⟩
    change Pi.mulSingle i (x : H i) j ∈ D j
    by_cases h : j = i
    · subst j
      rw [Pi.mulSingle_eq_same]
      exact x.property
    · rw [Pi.mulSingle_eq_of_ne h]
      exact (D j).one_mem
  exact ⟨gZ.codRestrict B hZ, (fun i ↦ (g i).codRestrict B (hD i)),
    (fun _ ↦ rfl), fun _ _ ↦ rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The exact subgroup inverse image of the Levi product implies the
base factor subgroup inclusions. The restricted factor product maps
commute with the original projections on each coordinate.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_factorSubgroup_maps_of_product_covering
    {ι G H : Type*} [Fintype ι] [DecidableEq ι] [Group G] [Group H]
    {R S : ι → Type*} [∀ i, Group (R i)] [∀ i, Group (S i)]
    (p : G →* H) (T : Subgroup G) (B : Subgroup H) (B₀ : ∀ i, Subgroup (S i))
    (s : ∀ i, R i →* S i) (hs : ∀ i, Function.Surjective (s i))
    (g : ∀ i, S i →* H) (f : ∀ i, R i →* G)
    (hcomm : ∀ i, p.comp (f i) = (g i).comp (s i))
    (hc : Pairwise fun i j ↦ ∀ x y, Commute (f i x) (f j y))
    (q : (∀ i, R i) →* T) (hq : T.subtype.comp q = MonoidHom.noncommPiCoprod f hc)
    (hB : ((B.comap p).comap T.subtype).comap q =
      Subgroup.pi Set.univ (fun i ↦ (B₀ i).comap (s i))) :
    let B' := B.comap p
    let D (i : ι) := (B₀ i).comap (s i)
    let qB := factorProductSubgroupMap T B' q D hB
    ∃ β : ∀ i, B₀ i →* B,
      (∀ i, B.subtype.comp (β i) = (g i).comp (B₀ i).subtype) ∧
      ∀ i, (p.subgroupComap B).comp (qB.comp (MonoidHom.mulSingle (fun j ↦ ↥(D j)) i)) =
        (β i).comp ((s i).subgroupComap (B₀ i)) := by
  intro B' D qB
  have hcoord (i : ι) (x : D i) : (qB (Pi.mulSingle i x) : G) = f i x :=
    factorProductSubgroupMap_mulSingle_coe T B' q D hB f hc hq i x
  have hmem (i : ι) (x : B₀ i) : g i x ∈ B := by
    obtain ⟨y, hy⟩ := hs i (x : S i)
    let z : D i := ⟨y, by
      change s i y ∈ B₀ i
      rw [hy]
      exact x.property⟩
    have hz : p ((qB (Pi.mulSingle i z) : B') : G) ∈ B :=
      (qB (Pi.mulSingle i z)).property
    rw [hcoord, show p (f i z) = g i (s i z) from DFunLike.congr_fun (hcomm i) (z : R i),
      show s i z = (x : S i) from hy] at hz
    exact hz
  let β (i : ι) : B₀ i →* B := ((g i).comp (B₀ i).subtype).codRestrict B (hmem i)
  refine ⟨β, fun _ ↦ rfl, ?_⟩
  intro i
  apply MonoidHom.ext
  intro x
  apply Subtype.ext
  change p (qB (Pi.mulSingle i x) : G) = g i (s i x)
  rw [hcoord]
  exact DFunLike.congr_fun (hcomm i) (x : R i)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse image on the connected covering product determines the
inverse image on each full base factor, since the factor projection
is surjective.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem factorSubgroups_eq_comap_of_product_covering
    {ι G H : Type*} [Fintype ι] [DecidableEq ι] [Group G] [Group H]
    {R S : ι → Type*} [∀ i, Group (R i)] [∀ i, Group (S i)]
    (p : G →* H) (T : Subgroup G) (B : Subgroup H) (B₀ : ∀ i, Subgroup (S i))
    (s : ∀ i, R i →* S i) (hs : ∀ i, Function.Surjective (s i))
    (g : ∀ i, S i →* H) (f : ∀ i, R i →* G)
    (hcomm : ∀ i, p.comp (f i) = (g i).comp (s i))
    (hc : Pairwise fun i j ↦ ∀ x y, Commute (f i x) (f j y))
    (q : (∀ i, R i) →* T) (hq : T.subtype.comp q = MonoidHom.noncommPiCoprod f hc)
    (hB : ((B.comap p).comap T.subtype).comap q =
      Subgroup.pi Set.univ (fun i ↦ (B₀ i).comap (s i))) :
    ∀ i, B.comap (g i) = B₀ i := by
  intro i
  apply SetLike.ext
  intro x
  obtain ⟨y, rfl⟩ := hs i x
  have hcoord : (q (Pi.mulSingle i y) : G) = f i y :=
    (DFunLike.congr_fun hq (Pi.mulSingle i y)).trans
      (MonoidHom.noncommPiCoprod_mulSingle f (hcomm := hc) i y)
  have hproj : p (q (Pi.mulSingle i y) : G) = g i (s i y) :=
    (congrArg p hcoord).trans (DFunLike.congr_fun (hcomm i) y)
  change g i (s i y) ∈ B ↔ s i y ∈ B₀ i
  rw [← hproj]
  change Pi.mulSingle i y ∈ ((B.comap p).comap T.subtype).comap q ↔ _
  rw [hB]
  constructor
  · intro h
    have hi := h i (Set.mem_univ i)
    rw [Pi.mulSingle_eq_same] at hi
    exact hi
  · intro hy j _
    change Pi.mulSingle i y j ∈ (B₀ j).comap (s j)
    by_cases h : j = i
    · subst j
      rwa [Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne h]
      exact (Subgroup.comap (s j) (B₀ j)).one_mem

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The original Borel logarithm pulls back to the actual inverse-image
Borel. The differential of the pullback is surjective when the original
differential is, and the positive-root trace formula is preserved.
The pulled-back logarithm vanishes on the actual lifted compact Cartan.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem leviBorel_logarithm_normalization_of_covering
    {G H E A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (p : G →* H) (hp : IsCoveringMap (p : G → H)) (B K : Subgroup H)
    [Finite ↥(B ⊓ K)] [ChartedSpace E B] [LieGroup (Chart E) ∞ B]
    (ℓ : B →* Multiplicative A) (hℓ : ContMDiff (Chart E) (Chart A) ∞ (fun b ↦ (ℓ b).toAdd))
    (r : Finset (A →ₗ[ℝ] ℝ)) :
    let D := mfderiv (Chart E) (Chart A) (fun b ↦ (ℓ b).toAdd) (1 : B)
    let L := GroupLieAlgebra (Chart E) B
    let B' := B.comap p
    let K' := K.comap p
    let pB := p.subgroupComap B
    let hB := (hp.restrictPreimage (B : Set H)).isLocalHomeomorph
    letI : ChartedSpace E B' := localHomeomorphPullbackChartedSpace (V := E) hB
    let ℓ' := ℓ.comp pB
    let D' := mfderiv (Chart E) (Chart A) (fun b ↦ (ℓ' b).toAdd) (1 : B')
    Function.Surjective D →
    (∀ X : L, (∑ α ∈ r, α) (D X) = LinearMap.trace ℝ L (LieAlgebra.ad ℝ L X)) →
    letI : LieGroup (Chart E) ∞ B' := localHomeomorphPullback_lieGroup (V := E) pB hB
    let L' := GroupLieAlgebra (Chart E) B'
    ContMDiff (Chart E) (Chart A) ∞ (fun b ↦ (ℓ' b).toAdd) ∧
    Function.Surjective D' ∧
    (∀ X : L', (∑ α ∈ r, α) (D' X) = LinearMap.trace ℝ L' (LieAlgebra.ad ℝ L' X)) ∧
    ℓ'.comp (Subgroup.inclusion (show B' ⊓ K' ≤ B' from inf_le_left)) = 1 := by
  intro D L B' K' pB hB ℓ' D' hsurj htrace L'
  let : ChartedSpace E B' := localHomeomorphPullbackChartedSpace (V := E) hB
  let : LieGroup (Chart E) ∞ B' := localHomeomorphPullback_lieGroup (V := E) pB hB
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd : IsLocalDiffeomorph (Chart E) (Chart E) ∞ pB :=
    localHomeomorphPullback_isLocalDiffeomorph (V := E) hB
  obtain ⟨e, _, he, _, _⟩ :=
    exists_real_complex_lieEquiv_of_localDiffeomorph (Chart E) (Chart E) pB hd
  have hD (X : L') : D' X = D (e X) := by
    rw [he]
    exact mfderiv_comp_apply_of_eq (x := (1 : B')) (hℓ.mdifferentiableAt (by simp))
      (hd.contMDiff.mdifferentiableAt (by simp)) pB.map_one X
  refine ⟨hℓ.comp hd.contMDiff, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨X, hX⟩ := hsurj a
    obtain ⟨Y, hY⟩ := e.surjective X
    exact ⟨Y, (hD Y).trans (hY ▸ hX)⟩
  · intro X
    rw [hD, htrace, ← LieAlgebra.conj_ad_apply, LinearMap.trace_conj']
  · let u : ↥(B ⊓ K) →* Multiplicative A :=
      ℓ.comp (Subgroup.inclusion (show B ⊓ K ≤ B from inf_le_left))
    have hu : u = 1 := vectorCharacter_eq_of_finiteIndex_eqOn (⊥ : Subgroup ↥(B ⊓ K)) u 1
      (fun b hb ↦ by rw [Subgroup.mem_bot.mp hb]; simp)
    apply MonoidHom.ext
    intro x
    exact DFunLike.congr_fun hu (p.subgroupComap (B ⊓ K) x)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- The logarithm on the Levi Borel restricts along the original
factor homomorphism by its differential in Cartan coordinates.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalLeviBorel_factor_logarithm_of_cartan_coordinates
    {E EF EB ED G F D A V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] [CompleteSpace EF]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [CompleteSpace EB]
    [NormedAddCommGroup ED] [NormedSpace ℝ ED] [FiniteDimensional ℝ ED] [CompleteSpace ED]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    [Group F] [TopologicalSpace F] [ChartedSpace EF F] [LieGroup (Chart EF) ∞ F]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
    [Finite (D ⧸ Subgroup.connectedComponentOfOne D)]
    (B : Subgroup G)
    [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    [ChartedSpace ED D] [LieGroup (Chart ED) ∞ D]
    (g : F →* G) (hg : ContMDiff (Chart EF) (Chart E) ∞ g)
    (hgi : Function.Injective (homLieHom g hg))
    (ρ : G →* Aˣ) (hρ : ContMDiff (Chart E) (Chart A) ∞ ρ)
    (hρi : Function.Injective (homLieHom ρ hρ))
    (hB : ContMDiff (Chart EB) (Chart E) ∞ B.subtype)
    (iD : D →* F) (hD : ContMDiff (Chart ED) (Chart EF) ∞ iD)
    (hDi : Function.Injective (homLieHom iD hD)) (hmap : ∀ x, g (iD x) ∈ B)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) G))
    (aD : LieSubalgebra ℝ (GroupLieAlgebra (Chart EF) F)) [aD.IsCartanSubalgebra]
    (X₀ : aD) (ha : aD ≤ a.comap (homLieHom g hg))
    (c : a ≃ₗ[ℝ] V) (cD : aD ≃ₗ[ℝ] W)
    (ℓ : B →* Multiplicative V) (ℓD : D →* Multiplicative W)
    (hℓ : ContMDiff (Chart EB) (Chart V) ∞ (fun x ↦ (ℓ x).toAdd))
    (hℓD : ContMDiff (Chart ED) (Chart W) ∞ (fun x ↦ (ℓD x).toAdd)) :
    let j := homLieHom B.subtype hB
    let jD := homLieHom iD hD
    let u := (homLieHom g hg).toLinearMap.comp aD.toSubmodule.subtype
    let v := u.codRestrict a.toSubmodule (fun X ↦ ha X.property)
    let d := (c.toLinearMap.comp (v.comp cD.symm.toLinearMap)).toContinuousLinearMap
    jD.toLinearMap.range = aD.toSubmodule ⊔
        (⨆ α : {α : aD.root // 0 < α.1 X₀}, (rootSpace aD (α.1.1 : aD → ℝ)).toSubmodule) →
    (∀ X : GroupLieAlgebra (Chart EB) B, ∀ hX : j X ∈ a,
      mfderiv (Chart EB) (Chart V) (fun x ↦ (ℓ x).toAdd) 1 X = c ⟨j X, hX⟩) →
    (∀ X : GroupLieAlgebra (Chart ED) D, ∀ hX : jD X ∈ aD,
      mfderiv (Chart ED) (Chart W) (fun x ↦ (ℓD x).toAdd) 1 X = cD ⟨jD X, hX⟩) →
    ∀ (x : D) (y : B), (y : G) = g (iD x) → (ℓ y).toAdd = d (ℓD x).toAdd := by
  intro j jD u v d hR hCartan hCartanD x y hy
  let β := (g.comp iD).codRestrict B hmap
  have hβ : B.subtype.comp β = g.comp iD := rfl
  have hβs : ContMDiff (Chart ED) (Chart EB) ∞ β := by
    apply TauCeti.Lie.contMDiff_of_continuous_monoidHom β
    apply continuous_induced_rng.mpr
    change Continuous (B.subtype.comp β)
    rw [hβ]
    exact hg.continuous.comp hD.continuous
  have hjβ (X : GroupLieAlgebra (Chart ED) D) :
      j (homLieHom β hβs X) = homLieHom g hg (jD X) := by
    have hleft := homLieDifferential_comp β B.subtype hβs hB
    have hright := homLieDifferential_comp iD g hD hg
    rw [hβ, hright] at hleft
    exact (DFunLike.congr_fun hleft X).symm
  let σ := (ρ.comp g).comp iD
  have hσ : ContMDiff (Chart ED) (Chart A) ∞ σ := (hρ.comp hg).comp hD
  have hσi : Function.Injective (homLieDifferential (I := Chart ED) (J := Chart A) σ) := by
    change Function.Injective (homLieDifferential ((ρ.comp g).comp iD))
    rw [homLieDifferential_comp iD (ρ.comp g) hD (hρ.comp hg),
      homLieDifferential_comp g ρ hg hρ]
    exact (hρi.comp hgi).comp hDi
  rw [show y = β x from Subtype.ext hy]
  refine originalBorel_vectorCharacter_comp_eq_of_cartan_differentials (Chart ED) (Chart EB)
    σ hσ hσi jD hDi aD X₀ hR β hβs ℓ ℓD hℓ hℓD d ?_ x
  intro X hX
  have hY : j (homLieHom β hβs X) ∈ a := (hjβ X).symm ▸ ha hX
  have hc' : c ⟨j (homLieHom β hβs X), hY⟩ = d (cD ⟨jD X, hX⟩) := by
    change c ⟨j (homLieHom β hβs X), hY⟩ = c (v (cD.symm (cD ⟨jD X, hX⟩)))
    rw [cD.symm_apply_apply]
    exact congrArg c (Subtype.ext (hjβ X))
  exact (hCartan _ hY).trans (hc'.trans (congrArg d (hCartanD X hX)).symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- On the Borel of the original factor's identity component, the
logarithm map and the restriction of the parameter use the same
Cartan differential of the factor inclusion into the ambient group.
The restricted parameter is real when its original Cartan values
are real.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalLinearLeviBorel_factor_logarithm_and_parameter
    {G H EG EL EH EB EI V W R : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [CompleteSpace EG]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL]
    [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH] [CompleteSpace EH]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [CompleteSpace EB]
    [NormedAddCommGroup EI] [NormedSpace ℝ EI] [FiniteDimensional ℝ EI] [CompleteSpace EI]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [Group G] [TopologicalSpace G] [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [ChartedSpace EH H] [LieGroup (Chart EH) ∞ H]
    (L B : Subgroup G)
    [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L]
    [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    (B_H : Subgroup H) [ChartedSpace EI B_H] [LieGroup (Chart EI) ∞ B_H]
    (g : H →* L) (hg : ContMDiff (Chart EH) (Chart EL) ∞ g)
    (hL : ContMDiff (Chart EL) (Chart EG) ∞ L.subtype)
    (hi : ContMDiff (Chart EB) (Chart EG) ∞ B.subtype)
    (hiH : ContMDiff (Chart EI) (Chart EH) ∞ B_H.subtype)
    (hiiH : Function.Injective (homLieHom B_H.subtype hiH))
    (ρ : G →* Rˣ) (hρ : ContMDiff (Chart EG) (Chart R) ∞ ρ)
    (hρi : Function.Injective (homLieHom ρ hρ))
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart EG) G))
    (aH : LieSubalgebra ℝ (GroupLieAlgebra (Chart EH) H)) [aH.IsCartanSubalgebra]
    (X₀ : aH) (c : a ≃ₗ[ℝ] V) (cH : aH ≃ₗ[ℝ] W)
    (ℓ : B →* Multiplicative V) (ℓH : B_H →* Multiplicative W)
    (hℓ : ContMDiff (Chart EB) (Chart V) ∞ (fun x ↦ (ℓ x).toAdd))
    (hℓH : ContMDiff (Chart EI) (Chart W) ∞ (fun x ↦ (ℓH x).toAdd))
    (d : aH →ₗ[ℝ] a) (ν : a →ₗ[ℝ] ℂ) :
    let j := homLieHom B.subtype hi
    let jH := homLieHom B_H.subtype hiH
    let f := L.subtype.comp g
    let hf := hL.comp hg
    let d_f := homLieHom f hf
    Function.Injective d_f →
    (∀ X : aH, (d X : GroupLieAlgebra (Chart EG) G) = d_f (X : GroupLieAlgebra (Chart EH) H)) →
    (∀ X : aH, (ν (d X)).im = 0) →
    jH.toLinearMap.range = aH.toSubmodule ⊔
      (⨆ α : {α : aH.root // 0 < α.1 X₀}, (rootSpace aH (α.1.1 : aH → ℝ)).toSubmodule) →
    (∀ X : GroupLieAlgebra (Chart EB) B, ∀ hX : j X ∈ a,
      mfderiv (Chart EB) (Chart V) (fun x ↦ (ℓ x).toAdd) 1 X = c ⟨j X, hX⟩) →
    (∀ X : GroupLieAlgebra (Chart EI) B_H, ∀ hX : jH X ∈ aH,
      mfderiv (Chart EI) (Chart W) (fun x ↦ (ℓH x).toAdd) 1 X = cH ⟨jH X, hX⟩) →
    let S := Subgroup.connectedComponentOfOne H
    let D := B_H.comap S.subtype
    let qD := S.subtype.subgroupComap B_H
    let D₀ := B.comap L.subtype
    ∀ [ChartedSpace EI D] [LieGroup (Chart EI) ∞ D]
      [Finite (D ⧸ Subgroup.connectedComponentOfOne D)],
    IsLocalDiffeomorph (Chart EI) (Chart EI) ∞ (qD : D → B_H) →
    ∀ (β : D →* D₀),
    (∀ x : D, (β x : L) = g ((qD x : B_H) : H)) →
    let e := (c.toLinearMap.comp (d.comp cH.symm.toLinearMap)).toContinuousLinearMap
    let νG := ν.comp c.symm.toLinearMap
    let νH := (ν.comp d).comp cH.symm.toLinearMap
    νG.comp e.toLinearMap = νH ∧ (∀ Y : W, (νH Y).im = 0) ∧
    ∀ x : D, ((ℓ.comp (L.subtype.subgroupComap B)) (β x)).toAdd =
      e (((ℓH.comp qD) x).toAdd) := by
  intro j jH f hf d_f hfi hd hreal hR hCartan hCartanH S D qD D₀
    _ _ _ hqD β hβ e νG νH
  let iD := B_H.subtype.comp qD
  have hiD : ContMDiff (Chart EI) (Chart EH) ∞ iD := hiH.comp hqD.contMDiff
  have hℓD : ContMDiff (Chart EI) (Chart W) ∞ (fun x : D ↦ ((ℓH.comp qD) x).toAdd) :=
    hℓH.comp hqD.contMDiff
  obtain ⟨hiiD, hRD, hCartanD⟩ :=
    borelCartanCoordinates_pullback_of_localDiffeomorph qD hqD B_H.subtype hiH hiiH aH cH ℓH hℓH hCartanH
  let q₀ := L.subtype.subgroupComap B
  have hβG (x : D) : (q₀ (β x) : G) = f (iD x) :=
    congrArg (fun z : L ↦ (z : G)) (hβ x)
  have hmap (x : D) : f (iD x) ∈ B := hβG x ▸ (q₀ (β x)).property
  have ha : aH ≤ a.comap d_f := by
    intro X hX
    change d_f X ∈ a
    rw [← hd ⟨X, hX⟩]
    exact (d ⟨X, hX⟩).property
  refine ⟨?_, (fun Y ↦ hreal (cH.symm Y)), ?_⟩
  · ext Y
    change ν (c.symm (c (d (cH.symm Y)))) = ν (d (cH.symm Y))
    rw [c.symm_apply_apply]
  · intro x
    have h := originalLeviBorel_factor_logarithm_of_cartan_coordinates B f hf hfi
      ρ hρ hρi hi iD hiD hiiD hmap a aH X₀ ha c cH ℓ (ℓH.comp qD) hℓ hℓD
      (hRD.trans hR) hCartan hCartanD x (q₀ (β x)) (hβG x)
    let Y := cH.symm (((ℓH.comp qD) x).toAdd)
    have hY : (⟨d_f (Y : GroupLieAlgebra (Chart EH) H), ha Y.property⟩ : a) = d Y :=
      Subtype.ext (hd Y).symm
    exact h.trans (congrArg c hY)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- On the prescribed linear Levi covering, the simple coordinate
logarithms and their restricted parameters are those of the original
full factors. The same Cartan differential gives both comparisons.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalLinearLevi_product_factor_logarithms_and_parameters
    {ι G EG EL EB V R Z : Type*} [DecidableEq ι] [Group Z]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [CompleteSpace EG]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [CompleteSpace EB]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    {H EH EI W : ι → Type*}
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    [∀ i, T2Space (H i)]
    [∀ i, NormedAddCommGroup (EH i)] [∀ i, NormedSpace ℝ (EH i)]
    [∀ i, FiniteDimensional ℝ (EH i)] [∀ i, CompleteSpace (EH i)]
    [∀ i, ChartedSpace (EH i) (H i)] [∀ i, LieGroup (Chart (EH i)) ∞ (H i)]
    [∀ i, NormedAddCommGroup (EI i)] [∀ i, NormedSpace ℝ (EI i)]
    [∀ i, FiniteDimensional ℝ (EI i)] [∀ i, CompleteSpace (EI i)]
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    [∀ i, FiniteDimensional ℝ (W i)]
    (L B : Subgroup G)
    [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L]
    [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    (B_H : ∀ i, Subgroup (H i))
    [∀ i, ChartedSpace (EI i) (B_H i)] [∀ i, LieGroup (Chart (EI i)) ∞ (B_H i)]
    (g : ∀ i, H i →* L) (hg : ∀ i, ContMDiff (Chart (EH i)) (Chart EL) ∞ (g i))
    (hL : ContMDiff (Chart EL) (Chart EG) ∞ L.subtype)
    (hB : ContMDiff (Chart EB) (Chart EG) ∞ B.subtype)
    (hB_H : ∀ i, ContMDiff (Chart (EI i)) (Chart (EH i)) ∞ (B_H i).subtype)
    (hi_H : ∀ i, Function.Injective (homLieHom (B_H i).subtype (hB_H i)))
    (ρ : G →* Rˣ) (hρ : ContMDiff (Chart EG) (Chart R) ∞ ρ)
    (hρi : Function.Injective (homLieHom ρ hρ))
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart EG) G))
    (a_H : ∀ i, LieSubalgebra ℝ (GroupLieAlgebra (Chart (EH i)) (H i)))
    [∀ i, (a_H i).IsCartanSubalgebra]
    (X₀ : ∀ i, a_H i) (c : a ≃ₗ[ℝ] V) (c_H : ∀ i, a_H i ≃ₗ[ℝ] W i)
    (ℓ : B →* Multiplicative V) (ℓ_H : ∀ i, B_H i →* Multiplicative (W i))
    (hℓ : ContMDiff (Chart EB) (Chart V) ∞ (fun y ↦ (ℓ y).toAdd))
    (hℓ_H : ∀ i, ContMDiff (Chart (EI i)) (Chart (W i)) ∞ (fun y ↦ (ℓ_H i y).toAdd))
    (d : ∀ i, a_H i →ₗ[ℝ] a) (ν : a →ₗ[ℝ] ℂ) :
    let j := homLieHom B.subtype hB
    let j_H i := homLieHom (B_H i).subtype (hB_H i)
    let d_f i := homLieHom (L.subtype.comp (g i)) (hL.comp (hg i))
    (∀ i, Function.Injective (d_f i)) →
    (∀ i (X : a_H i), (d i X : GroupLieAlgebra (Chart EG) G) = d_f i X) →
    (∀ i (X : a_H i), (ν (d i X)).im = 0) →
    (∀ i, (j_H i).toLinearMap.range = (a_H i).toSubmodule ⊔
      ⨆ α : {α : (a_H i).root // 0 < α.1 (X₀ i)}, (rootSpace (a_H i) α.1.1).toSubmodule) →
    (∀ X : GroupLieAlgebra (Chart EB) B, ∀ hX : j X ∈ a,
      mfderiv (Chart EB) (Chart V) (fun y ↦ (ℓ y).toAdd) 1 X = c ⟨j X, hX⟩) →
    (∀ i (X : GroupLieAlgebra (Chart (EI i)) (B_H i)), ∀ hX : j_H i X ∈ a_H i,
      mfderiv (Chart (EI i)) (Chart (W i)) (fun y ↦ (ℓ_H i y).toAdd) 1 X =
        c_H i ⟨j_H i X, hX⟩) →
    let S := Subgroup.connectedComponentOfOne L
    let T i := Subgroup.connectedComponentOfOne (H i)
    let D i := (B_H i).comap (T i).subtype
    let q_D i := (T i).subtype.subgroupComap (B_H i)
    let B₀ := B.comap L.subtype
    ∀ (p : (Z × (∀ i, T i)) →* S),
      (B₀.comap S.subtype).comap p = (⊤ : Subgroup Z).prod (Subgroup.pi Set.univ D) →
      (∀ i (x : T i), (p (1, Pi.mulSingle i x) : L) = g i (x : H i)) →
      ∀ [∀ i, ChartedSpace (EI i) (D i)] [∀ i, LieGroup (Chart (EI i)) ∞ (D i)]
        [∀ i, Finite (D i ⧸ Subgroup.connectedComponentOfOne (D i))],
      (∀ i, IsLocalDiffeomorph (Chart (EI i)) (Chart (EI i)) ∞ (q_D i : D i → B_H i)) →
      let e i := (c.toLinearMap.comp ((d i).comp (c_H i).symm.toLinearMap)).toContinuousLinearMap
      let νG := ν.comp c.symm.toLinearMap
      let νH i := (ν.comp (d i)).comp (c_H i).symm.toLinearMap
      (∀ i, νG.comp (e i).toLinearMap = νH i) ∧
      (∀ i (Y : W i), (νH i Y).im = 0) ∧
      ∀ i (x : D i) (y : B₀), (y : L) = (p (1, Pi.mulSingle i (x : T i)) : L) →
        ((ℓ.comp (L.subtype.subgroupComap B)) y).toAdd = e i (ℓ_H i (q_D i x)).toAdd := by
  intro j j_H d_f hfi hd hreal hR hCartan hCartan_H S T D q_D B₀ p hpB hpF
    _ _ _ hq e νG νH
  obtain ⟨_, β, _, hβ⟩ := exists_splitCenter_factorBorel_maps_of_comap S B₀ p D hpB
  have hFactor (i : ι) := originalLinearLeviBorel_factor_logarithm_and_parameter
    L B (B_H i) (g i) (hg i) hL hB (hB_H i) (hi_H i) ρ hρ hρi a (a_H i)
    (X₀ i) c (c_H i) ℓ (ℓ_H i) hℓ (hℓ_H i) (d i) ν (hfi i) (hd i) (hreal i)
    (hR i) hCartan (hCartan_H i) (hq i) (β i)
    (fun x ↦ (hβ i x).trans (hpF i (x : T i)))
  refine ⟨fun i ↦ (hFactor i).1, fun i ↦ (hFactor i).2.1, ?_⟩
  intro i x y hy
  have heq : y = β i x := Subtype.ext (hy.trans (hβ i x).symm)
  exact heq.symm ▸ (hFactor i).2.2 x

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- On the actual inducing subgroup of the Levi covering product, the
factor logarithms are the original base logarithms pulled back to the
factors. The coordinate map is the differential of the base factor
map between the original Cartan coordinates.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem leviProduct_logarithms_of_borel_cartan_coordinates
    {ι G H E A V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [Group G] [Group H] [TopologicalSpace H] [ChartedSpace E H] [LieGroup (Chart E) ∞ H]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R S F J W : ι → Type*} [∀ i, Group (R i)] [∀ i, Group (S i)]
    [∀ i, TopologicalSpace (S i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, CompleteSpace (F i)]
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
    [∀ i, FiniteDimensional ℝ (J i)] [∀ i, CompleteSpace (J i)]
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    [∀ i, FiniteDimensional ℝ (W i)]
    [∀ i, ChartedSpace (F i) (S i)] [∀ i, LieGroup (Chart (F i)) ∞ (S i)]
    (p : G →* H) (T : Subgroup G) (B : Subgroup H) (B₀ : ∀ i, Subgroup (S i))
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [CompleteSpace EB] [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    [∀ i, ChartedSpace (J i) (B₀ i)] [∀ i, LieGroup (Chart (J i)) ∞ (B₀ i)]
    [∀ i, IsTopologicalGroup (B₀ i)] [∀ i, T2Space (B₀ i)]
    [∀ i, Finite (B₀ i ⧸ Subgroup.connectedComponentOfOne (B₀ i))]
    (s : ∀ i, R i →* S i) (hs : ∀ i, Function.Surjective (s i))
    (g : ∀ i, S i →* H) (f : ∀ i, R i →* G)
    (hg : ∀ i, ContMDiff (Chart (F i)) (Chart E) ∞ (g i))
    (hi : ∀ i, Function.Injective (homLieHom (g i) (hg i)))
    (ρ : H →* Aˣ) (hρ : ContMDiff (Chart E) (Chart A) ∞ ρ)
    (hρi : Function.Injective (homLieHom ρ hρ))
    (hcomm : ∀ i, p.comp (f i) = (g i).comp (s i))
    (hc : Pairwise fun i j ↦ ∀ x y, Commute (f i x) (f j y))
    (q : (∀ i, R i) →* T) (hq : T.subtype.comp q = MonoidHom.noncommPiCoprod f hc)
    (hB : ((B.comap p).comap T.subtype).comap q =
      Subgroup.pi Set.univ (fun i ↦ (B₀ i).comap (s i)))
    (hBi : ContMDiff (Chart EB) (Chart E) ∞ B.subtype)
    (hB₀i : ∀ i, ContMDiff (Chart (J i)) (Chart (F i)) ∞ (B₀ i).subtype)
    (hB₀inj : ∀ i, Function.Injective (homLieHom (B₀ i).subtype (hB₀i i)))
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) H))
    (a₀ : ∀ i, LieSubalgebra ℝ (GroupLieAlgebra (Chart (F i)) (S i)))
    [∀ i, (a₀ i).IsCartanSubalgebra] (X₀ : ∀ i, a₀ i)
    (ha : ∀ i, a₀ i ≤ a.comap (homLieHom (g i) (hg i)))
    (c : a ≃ₗ[ℝ] V) (c₀ : ∀ i, a₀ i ≃ₗ[ℝ] W i)
    (ℓ : B →* Multiplicative V) (ℓ₀ : ∀ i, B₀ i →* Multiplicative (W i))
    (hℓ : ContMDiff (Chart EB) (Chart V) ∞ (fun x ↦ (ℓ x).toAdd))
    (hℓ₀ : ∀ i, ContMDiff (Chart (J i)) (Chart (W i)) ∞ (fun x ↦ (ℓ₀ i x).toAdd)) :
    let j := homLieHom B.subtype hBi
    let j₀ (i : ι) := homLieHom (B₀ i).subtype (hB₀i i)
    let dg (i : ι) := homLieHom (g i) (hg i)
    let u (i : ι) := (dg i).toLinearMap.comp (a₀ i).toSubmodule.subtype
    let v (i : ι) := (u i).codRestrict a.toSubmodule (fun X ↦ ha i X.property)
    let d (i : ι) := (c.toLinearMap.comp ((v i).comp (c₀ i).symm.toLinearMap)).toContinuousLinearMap
    let D (i : ι) := (B₀ i).comap (s i)
    let qB := factorProductSubgroupMap T (B.comap p) q D hB
    (∀ i, (j₀ i).toLinearMap.range = (a₀ i).toSubmodule ⊔
      (⨆ α : {α : (a₀ i).root // 0 < α.1 (X₀ i)},
        (rootSpace (a₀ i) (α.1.1 : a₀ i → ℝ)).toSubmodule)) →
    (∀ X : GroupLieAlgebra (Chart EB) B, ∀ hX : j X ∈ a,
      mfderiv (Chart EB) (Chart V) (fun x ↦ (ℓ x).toAdd) 1 X = c ⟨j X, hX⟩) →
    (∀ i (X : GroupLieAlgebra (Chart (J i)) (B₀ i)), ∀ hX : j₀ i X ∈ a₀ i,
      mfderiv (Chart (J i)) (Chart (W i)) (fun x ↦ (ℓ₀ i x).toAdd) 1 X =
        c₀ i ⟨j₀ i X, hX⟩) →
    ∀ i (x : D i),
      ((ℓ.comp (p.subgroupComap B)) (qB (Pi.mulSingle i x))).toAdd =
        d i (((ℓ₀ i).comp ((s i).subgroupComap (B₀ i))) x).toAdd := by
  intro j j₀ dg u v d D qB hR hCartan hCartan₀
  obtain ⟨β, hβ, hβB⟩ := exists_factorSubgroup_maps_of_product_covering p T B B₀ s hs g f hcomm hc q hq hB
  intro i x
  have hmap (z : B₀ i) : g i z ∈ B := by
    have he : (β i z : H) = g i z := DFunLike.congr_fun (hβ i) z
    exact he ▸ (β i z).property
  have hx := DFunLike.congr_fun (hβB i) x
  change p.subgroupComap B (qB (Pi.mulSingle i x)) =
    β i ((s i).subgroupComap (B₀ i) x) at hx
  change (ℓ (p.subgroupComap B (qB (Pi.mulSingle i x)))).toAdd =
    d i (ℓ₀ i ((s i).subgroupComap (B₀ i) x)).toAdd
  rw [hx]
  exact originalLeviBorel_factor_logarithm_of_cartan_coordinates B (g i) (hg i) (hi i)
    ρ hρ hρi hBi (B₀ i).subtype (hB₀i i) (hB₀inj i) hmap a (a₀ i) (X₀ i) (ha i) c (c₀ i)
    ℓ (ℓ₀ i) hℓ (hℓ₀ i) (hR i) hCartan (hCartan₀ i) _ _
    (DFunLike.congr_fun (hβ i) _)

set_option backward.isDefEq.respectTransparency false in
/-- The full pullback and its identity component have compatible Borel
logarithms, pulled back from the same subgroup of the base. Surjectivity
of the component projection extends the ambient logarithm identity to
the full pullback with the same Cartan linear map.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalLevi_fullBorel_logarithm_of_connected_pullback
    {G E H A A₀ : Type*} [Group G] [Group E] [Group H]
    [TopologicalSpace E] [TopologicalSpace H] [IsTopologicalGroup E] [IsTopologicalGroup H]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup A₀] [Module ℝ A₀]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (f : H →* G) (B : Subgroup G)
    (ℓ₀ : B →* Multiplicative A₀) (ℓ : B.comap f →* Multiplicative A) (d : A →ₗ[ℝ] A₀) :
    let P := doubleCoverPullbackSubgroup C f
    let D := doubleCoverPullback C f
    let q := C.proj.comp (doubleCoverPullbackToTotal C f)
    let R := Subgroup.connectedComponentOfOne P
    let s := D.proj.comp R.subtype
    let B_H := B.comap f
    let B_P := B.comap q
    let B_R := B_H.comap s
    let bP : B_P →* B_H := (D.proj.comp B_P.subtype).codRestrict B_H (fun x ↦ by
      change f (D.proj (x : P)) ∈ B
      have h : q (x : P) = f (D.proj (x : P)) :=
        DFunLike.congr_fun (doubleCoverPullback_commutes C f) (x : P)
      rw [← h]
      exact x.property)
    let iB : B_R →* B_P := (R.subtype.comp B_R.subtype).codRestrict B_P (fun x ↦ by
      change q ((x : R) : P) ∈ B
      have h : q ((x : R) : P) = f (D.proj ((x : R) : P)) :=
        DFunLike.congr_fun (doubleCoverPullback_commutes C f) ((x : R) : P)
      rw [h]
      exact x.property)
    let ℓP := ℓ.comp bP
    let ℓR := ℓ.comp (s.subgroupComap B_H)
    Function.Surjective s →
    (∀ x : B_R, d (ℓR x).toAdd = (ℓ₀ ((f.subgroupComap B) ((s.subgroupComap B_H) x))).toAdd) →
    B_P = D.preimage B_H ∧ ℓP.comp iB = ℓR ∧
    ∀ x : B_P, d (ℓP x).toAdd = (ℓ₀ ((q.subgroupComap B) x)).toAdd := by
  intro P D q R s B_H B_P B_R bP iB ℓP ℓR hs hlog
  have hq : q = f.comp D.proj := doubleCoverPullback_commutes C f
  refine ⟨?_, rfl, ?_⟩
  · change B.comap q = (B.comap f).comap D.proj
    rw [hq, Subgroup.comap_comap]
  · intro x
    obtain ⟨y, hy⟩ := hs (D.proj x)
    have hyB : s y ∈ B_H := hy.symm ▸ (bP x).property
    let z : B_R := ⟨y, hyB⟩
    have hz : s.subgroupComap B_H z = bP x := Subtype.ext hy
    have hB : f.subgroupComap B (bP x) = q.subgroupComap B x :=
      Subtype.ext ((DFunLike.congr_fun hq (x : P)).symm)
    have h := hlog z
    change d (ℓ (s.subgroupComap B_H z)).toAdd = (ℓ₀ (f.subgroupComap B (s.subgroupComap B_H z))).toAdd at h
    rw [hz, hB] at h
    exact h

set_option backward.isDefEq.respectTransparency false in
/-- The factor inclusion gives one map of logarithm coordinates that
both carries the simple coroots to the prescribed ambient coroots and
intertwines the original Borel logarithms. The comparison is on the
entire factor Borel.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalLeviFactor_logarithm_coordinates_of_simple_rankOne
    {E F EB EH G H V W A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [CompleteSpace EB]
    [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH] [CompleteSpace EH]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [ChartedSpace F H] [LieGroup (Chart F) ∞ H]
    [IsKilling ℝ (GroupLieAlgebra (Chart E) G)] [IsKilling ℝ (GroupLieAlgebra (Chart F) H)]
    (f : H →* G) (hf : ContMDiff (Chart F) (Chart E) ∞ f)
    (hfi : Function.Injective (homLieHom f hf))
    (B : Subgroup G) [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    (hB : ContMDiff (Chart EB) (Chart E) ∞ B.subtype)
    (ρ : G →* Aˣ) (hρ : ContMDiff (Chart E) (Chart A) ∞ ρ)
    (hρi : Function.Injective (homLieHom ρ hρ))
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) G)) [a.IsCartanSubalgebra]
    (aH : LieSubalgebra ℝ (GroupLieAlgebra (Chart F) H)) [aH.IsCartanSubalgebra]
    [IsTriangularizable ℝ aH (GroupLieAlgebra (Chart F) H)]
    (ΔH : (IsKilling.rootSystem aH).Base) (j : ΔH.support → a.root)
    (p : a.root → RealCoveringGroup.RealSL 2 →* G)
    (q : ΔH.support → RealCoveringGroup.RealSL 2 →* H)
    (hp : ∀ α, ContMDiff (Chart (ℝ × ℝ × ℝ)) (Chart E) ∞ (p α))
    (hq : ∀ α, ContMDiff (Chart (ℝ × ℝ × ℝ)) (Chart F) ∞ (q α))
    (hmap : ∀ α, f.comp (q α) = p (j α))
    (hpH : ∀ α, homLieDifferential (I := Chart (ℝ × ℝ × ℝ)) (J := Chart E) (p α)
      (sl2TangentLieEquiv.symm sl2H) = (IsKilling.coroot α.1 : GroupLieAlgebra (Chart E) G))
    (hqH : ∀ α : ΔH.support, homLieDifferential (I := Chart (ℝ × ℝ × ℝ)) (J := Chart F) (q α)
      (sl2TangentLieEquiv.symm sl2H) =
        ((IsKilling.rootSystem aH).coroot α : GroupLieAlgebra (Chart F) H))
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
  let basis := ΔH.toCoweightBasis
  let e := basis.constr ℝ (fun α ↦ IsKilling.coroot (j α).1)
  have he (α : ΔH.support) : e ((IsKilling.rootSystem aH).coroot α) = IsKilling.coroot (j α).1 := by
    rw [← ΔH.toCoweightBasis_apply α]
    exact basis.constr_basis ℝ _ α
  have heD : ∀ x : aH, (e x : GroupLieAlgebra (Chart E) G) =
      homLieHom f hf (x : GroupLieAlgebra (Chart F) H) := by
    have h : a.toSubmodule.subtype.comp e =
        (homLieHom f hf).toLinearMap.comp aH.toSubmodule.subtype := by
      apply basis.ext
      intro α
      change (e (basis α) : GroupLieAlgebra (Chart E) G) =
        homLieDifferential (I := Chart F) (J := Chart E) f (basis α : GroupLieAlgebra (Chart F) H)
      rw [show basis α = (IsKilling.rootSystem aH).coroot α from ΔH.toCoweightBasis_apply α,
        he, ← hqH α, ← ContinuousLinearMap.comp_apply, ← homLieDifferential_comp (q α) f (hq α) hf,
        hmap, hpH]
    exact fun x ↦ DFunLike.congr_fun h x
  have hei : Function.Injective e := by
    intro x y hxy
    apply Subtype.ext
    apply hfi
    rw [← heD, ← heD, hxy]
  let d := (c.toLinearMap.comp (e.comp cH.symm.toLinearMap)).toContinuousLinearMap
  have hCarta : aH ≤ a.comap (homLieHom f hf) := by
    intro x hx
    change homLieHom f hf x ∈ a
    rw [← heD (⟨x, hx⟩ : aH)]
    exact (e ⟨x, hx⟩).property
  refine ⟨d, c.injective.comp (hei.comp cH.symm.injective), ?_, ?_, ?_⟩
  · intro x
    change (c.symm (c (e (cH.symm (cH x)))) : GroupLieAlgebra (Chart E) G) = _
    rw [c.symm_apply_apply, cH.symm_apply_apply]
    exact heD x
  · intro α
    change c (e (cH.symm (cH ((IsKilling.rootSystem aH).coroot α)))) = _
    rw [cH.symm_apply_apply, he]
  · intro b
    have h := originalLeviBorel_factor_logarithm_of_cartan_coordinates B f hf hfi ρ hρ hρi
      hB B_H.subtype hBH hBHi (fun b : B_H ↦ hB_H b.property) a aH X₀ hCarta c cH
      ℓ ℓH hℓ hℓH hR hCartan hCartanH b (fB b) rfl
    let x := cH.symm (ℓH b).toAdd
    have heq : (⟨homLieHom f hf (x : GroupLieAlgebra (Chart F) H), hCarta x.property⟩ : a) = e x :=
      Subtype.ext (heD x).symm
    exact (h.trans (congrArg c heq)).symm

end Langlands.RealCoveringGroups
