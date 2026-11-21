import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviBorelKernelDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCompactFactorImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviPositiveFactorImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupInductionRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2LieAlgebra

/-! # Subgroup images for the original Levi factor homomorphisms -/

noncomputable section

open LieAlgebra LieAlgebra.IsKilling LieGroups LieModule RealCoveringGroup
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)
local notation "SL" => RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "sl" => SpecialLinear.sl (Fin 2) ℝ

local instance originalLeviSubgroupImageRegularity : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

local instance originalLeviSubgroupImageFinite {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G] [Group G] :
    FiniteDimensional ℝ (GroupLieAlgebra (Chart E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup in
/-- Restriction to an open subgroup identifies the inverse-image
Cartan and its exponential subgroup with their original images.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem cartanSubalgebra_openSubgroup_and_exponential_image
    {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    (S : Subgroup G) [Fact (IsOpen (S : Set G))]
    (hs : ContMDiff (Chart E) (Chart E) ∞ (S.subtype : S → G))
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) G)) [a.IsCartanSubalgebra] :
    let d := homLieHom S.subtype hs
    let a₀ := a.comap d
    a₀.IsCartanSubalgebra ∧ a₀.toSubmodule.map d.toLinearMap = a.toSubmodule ∧
      (exponentialSubgroup (M := Chart E) a₀.toSubmodule).map S.subtype =
        exponentialSubgroup (M := Chart E) a.toSubmodule ∧
      ∃ e : a₀ ≃ₗ⁅ℝ⁆ a, ∀ X : a₀,
        d (X : GroupLieAlgebra (Chart E) S) = (e X : GroupLieAlgebra (Chart E) G) := by
  intro d a₀
  have hd : Function.Bijective d := bijective_homLieDifferential_openSubgroup (Chart E) S
  let q : a₀ →ₗ⁅ℝ⁆ a :=
    { toFun := fun x ↦ ⟨d (x : GroupLieAlgebra (Chart E) S), x.property⟩
      map_add' := fun x y ↦ Subtype.ext (d.map_add _ _)
      map_smul' := fun r x ↦ Subtype.ext (d.map_smul r _)
      map_lie' := fun {x y} ↦ Subtype.ext (d.map_lie _ _) }
  have hqi : Function.Injective q := fun _ _ h ↦ Subtype.ext (hd.injective (congrArg Subtype.val h))
  have hqs : Function.Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := hd.surjective (y : GroupLieAlgebra (Chart E) G)
    have hx₀ : x ∈ a₀ := by
      change d x ∈ a
      rw [hx]
      exact y.property
    exact ⟨⟨x, hx₀⟩, Subtype.ext hx⟩
  have hmap : a₀.toSubmodule.map d.toLinearMap = a.toSubmodule := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hd.surjective y
      exact ⟨x, hy, rfl⟩
  have hExp := map_exponentialSubgroup_eq_of_differential S.subtype hs a₀.toSubmodule
  change _ = exponentialSubgroup (M := Chart E) (a₀.toSubmodule.map d.toLinearMap) at hExp
  rw [hmap] at hExp
  let e := LieEquiv.ofBijective q ⟨hqi, hqs⟩
  refine ⟨⟨hqi.lieAlgebra_isNilpotent, le_antisymm ?_ a₀.le_normalizer⟩, hmap, hExp, e, fun _ ↦ rfl⟩
  intro x hx
  have hdx : d x ∈ a.normalizer := by
    apply (a.mem_normalizer_iff _).mpr
    intro y hy
    obtain ⟨z, rfl⟩ := hd.surjective y
    have h := (a₀.mem_normalizer_iff x).mp hx z hy
    change d ⁅x, z⁆ ∈ a at h
    rw [d.map_lie] at h
    exact h
  change d x ∈ a
  rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hdx

section RankOne

variable
    {E F J T G H C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [CompleteSpace J] [FiniteDimensional ℝ J]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [ChartedSpace E G] [LieGroup (Chart E) ∞ G] [IsKilling ℝ (GroupLieAlgebra (Chart E) G)]
    [Group H] [TopologicalSpace H] [T2Space H] [ChartedSpace F H] [LieGroup (Chart F) ∞ H]
    [Group C] [TopologicalSpace C] [DiscreteTopology C]
    (A : Subgroup G) [ChartedSpace J A] [LieGroup (Chart J) ∞ A]
    (m : A →* C) (hm : Continuous m) [ConnectedSpace m.ker]
    (B : Subgroup H) [ChartedSpace T B] [LieGroup (Chart T) ∞ B]
    (hAs : ContMDiff (Chart J) (Chart E) ∞ A.subtype)
    (hBs : ContMDiff (Chart T) (Chart F) ∞ B.subtype)
    (p : G →* H) (hp : ContMDiff (Chart E) (Chart F) ∞ p)
    (θ : MulAut G) (η : MulAut H)
    (hθ : ContMDiff (Chart E) (Chart E) ∞ θ) (hθi : ContMDiff (Chart E) (Chart E) ∞ θ.symm)
    (hη : ContMDiff (Chart F) (Chart F) ∞ η) (hηi : ContMDiff (Chart F) (Chart F) ∞ η.symm)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra (Chart E) G)]
    (Δ : (rootSystem a).Base) (Y : a) (hY : ∀ i : Δ.support, 0 < i.val.val Y)
    (b : LieSubalgebra ℝ (GroupLieAlgebra (Chart F) H)) [b.IsCartanSubalgebra]
    (Z : b) (j : Δ.support → b.root) (hZ : ∀ i, 0 < (j i).val Z)
    (ψ : Δ.support → sl →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart E) G)
    (φ : b.root → sl →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart F) H)
    (hψ : ∀ i, ψ i ≠ 0)
    (hψE : ∀ i, ψ i sl2E ∈ rootSpace a (i.val.val : a → ℝ))
    (hψF : ∀ i, ψ i sl2F ∈ rootSpace a (-i.val.val : Weight ℝ a (GroupLieAlgebra (Chart E) G)))
    (hφH : ∀ i, φ i sl2H ∈ b)
    (hφE : ∀ i, φ i sl2E ∈ weightSpace (GroupLieAlgebra (Chart F) H) (i.val : b → ℝ))
    (hψτ : ∀ i X, ψ i (sl2NegativeTranspose X) =
      mulAutDifferential θ hθ hθi (ψ i X))
    (hφτ : ∀ i X, φ i (sl2NegativeTranspose X) =
      mulAutDifferential η hη hηi (φ i X))
    (q : Δ.support → SL →* G) (r : b.root → SL →* H)
    (hq : ∀ i, ContMDiff IS (Chart E) ∞ (q i))
    (hdq : ∀ i (X : GroupLieAlgebra IS SL),
      homLieDifferential (I := IS) (J := Chart E) (q i) X = ψ i (sl2TangentLieEquiv X))
    (hdr : ∀ i (X : GroupLieAlgebra IS SL),
      homLieDifferential (I := IS) (J := Chart F) (r i) X = φ i (sl2TangentLieEquiv X))
    (hqr : ∀ i, p.comp (q i) = r (j i))
    (hA : (homLieHom A.subtype hAs).toLinearMap.range ≤ a.toSubmodule ⊔
      (⨆ α : {α : a.root // 0 < α.val Y}, (rootSpace a α.val.val).toSubmodule))
    (hB : b.toSubmodule ⊔
      (⨆ β : {β : b.root // 0 < β.val Z}, (rootSpace b β.val.val).toSubmodule) ≤
      (homLieHom B.subtype hBs).toLinearMap.range)

include hm hY hZ hψ hψE hψF hφH hφE hψτ hφτ hq hdq hdr hqr hA hB in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The original simple rank-one identities give the Cartan and positive
Borel inclusions and intertwining of the Cartan involutions on the
identity component of the original source.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem originalLeviFactor_subgroup_images_of_rankOne_on_identityComponent :
    a ≤ b.comap (homLieHom p hp) ∧ (m.ker.map A.subtype).map p ≤ B ∧
      Set.EqOn (p.comp θ.toMonoidHom) (η.toMonoidHom.comp p) (connectedComponent (1 : G)) := by
  let dB := homLieHom B.subtype hBs
  let dp := homLieHom p hp
  have hdiff (i : Δ.support) (X : sl) : dp (ψ i X) = φ (j i) X := by
    let v := sl2TangentLieEquiv.symm X
    have hqv : homLieDifferential (I := IS) (J := Chart E) (q i) v = ψ i X := by
      simpa only [v, LieEquiv.apply_symm_apply] using hdq i v
    have hcomp := DFunLike.congr_fun (homLieDifferential_comp (q i) p (hq i) hp) v
    change homLieDifferential (I := IS) (J := Chart F) (p.comp (q i)) v =
      dp (homLieDifferential (I := IS) (J := Chart E) (q i) v) at hcomp
    rw [hqr i, hqv] at hcomp
    have hrv : homLieDifferential (I := IS) (J := Chart F) (r (j i)) v = φ (j i) X := by
      simpa only [v, LieEquiv.apply_symm_apply] using hdr (j i) v
    exact hcomp.symm.trans hrv
  have hH (i : Δ.support) : ψ i sl2H = ((rootSystem a).coroot i : GroupLieAlgebra (Chart E) G) :=
    (sl2Hom_imageTriple (ψ i) (hψ i)).h_eq_coroot (a.isNonZero_coe_root i.val) (hψE i) (hψF i)
  have htr (i : Δ.support) : IsSl2Triple
      ((rootSystem a).coroot i : GroupLieAlgebra (Chart E) G) (ψ i sl2E) (ψ i sl2F) :=
    hH i ▸ sl2Hom_imageTriple (ψ i) (hψ i)
  have hcartan : a ≤ b.comap dp := by
    let S := b.toSubmodule.comap (dp.toLinearMap.comp a.toSubmodule.subtype)
    have hs : Submodule.span ℝ (Set.range Δ.toCoweightBasis) ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change dp ((Δ.toCoweightBasis i : a) : GroupLieAlgebra (Chart E) G) ∈ b
      rw [Δ.toCoweightBasis_apply, ← hH i, hdiff]
      exact hφH (j i)
    rw [Module.Basis.span_eq] at hs
    exact fun x hx ↦ hs (show (⟨x, hx⟩ : a) ∈ (⊤ : Submodule ℝ a) from Submodule.mem_top)
  have hcartanB : a ≤ dB.range.comap dp := by
    intro x hx
    change dp x ∈ dB.toLinearMap.range
    exact hB (Submodule.mem_sup_left (hcartan hx))
  have hsimple (i : Δ.support) : dp (ψ i sl2E) ∈ dB.range := by
    rw [hdiff]
    have hi : (rootSpace b (j i).val).toSubmodule ≤ dB.toLinearMap.range :=
      (le_iSup (fun β : {β : b.root // 0 < β.val Z} ↦
        (rootSpace b β.val.val).toSubmodule) ⟨j i, hZ i⟩).trans (le_sup_right.trans hB)
    exact hi (weightSpace_le_genWeightSpace _ _ (hφE (j i)))
  have hτ (i : Δ.support) (X : sl) :
      dp (homLieHom θ.toMonoidHom hθ (ψ i X)) = homLieHom η.toMonoidHom hη (dp (ψ i X)) := by
    change dp (mulAutDifferential θ hθ hθi (ψ i X)) = mulAutDifferential η hη hηi (dp (ψ i X))
    rw [← hψτ i X, hdiff i (sl2NegativeTranspose X), hdiff i X, hφτ]
  refine ⟨hcartan, ?_, ?_⟩
  · let : Fact (IsOpen (m.ker : Set A)) := ⟨(isOpen_discrete {1}).preimage hm⟩
    let : ChartedSpace J m.ker := openSubgroupChartedSpace m.ker
    let : LieGroup (Chart J) ∞ m.ker := openSubgroupLieGroup (Chart J) m.ker
    let u := A.subtype.comp m.ker.subtype
    obtain ⟨hu, hdu⟩ := inducingCartanKernel_inclusion_smooth_and_differential_range A hAs m hm
    have hU : (homLieHom u hu).toLinearMap.range ≤ a.toSubmodule ⊔
        (⨆ α : {α : a.root // 0 < α.val Y}, (rootSpace a α.val.val).toSubmodule) :=
      hdu.le.trans hA
    have hR := range_comp_connected_positiveInducing_le_of_simpleRootVectors u B hu hBs p hp a Δ Y hY
      (fun i ↦ ψ i sl2E) (fun i ↦ ψ i sl2F) htr hψE hψF hU hcartanB hsimple
    rintro _ ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    exact hR ⟨⟨z, hz⟩, rfl⟩
  · exact comp_cartanInvolution_eqOn_identityComponent_of_simpleRootVectors p hp θ η hθ hη a Δ
      (fun i ↦ ψ i sl2E) (fun i ↦ ψ i sl2F) htr hψE hψF (fun i ↦ hτ i sl2E) (fun i ↦ hτ i sl2F)

include hm hY hZ hψ hψE hψF hφH hφE hψτ hφτ hq hdq hdr hqr hA hB in
set_option backward.isDefEq.respectTransparency false in
/-- For a connected source the same rank-one identities give a
homomorphism intertwining the Cartan involutions on the whole group.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem originalLeviFactor_subgroup_images_of_rankOne [ConnectedSpace G] :
    a ≤ b.comap (homLieHom p hp) ∧ (m.ker.map A.subtype).map p ≤ B ∧
      p.comp θ.toMonoidHom = η.toMonoidHom.comp p := by
  obtain ⟨hcartan, hpositive, hθcomp⟩ :=
    originalLeviFactor_subgroup_images_of_rankOne_on_identityComponent A m hm B hAs hBs
      p hp θ η hθ hθi hη hηi a Δ Y hY b Z j hZ ψ φ hψ hψE hψF hφH hφE
      hψτ hφτ q r hq hdq hdr hqr hA hB
  refine ⟨hcartan, hpositive, MonoidHom.ext fun x ↦ hθcomp ?_⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact Set.mem_univ _

include hm hY hZ hψ hψE hψF hφH hφE hψτ hφτ hq hdq hdr hqr hA hB in
set_option backward.isDefEq.respectTransparency false in
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup in
/-- For the restriction of the prescribed factor homomorphism, the
Cartan, positive inducing kernel, and compact subgroup have the
required images. The restricted Cartan retraction is characterized
here by the equality of its kernel image with the original one.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem originalLeviConnectedFactor_subgroup_images_of_rankOne :
    let S := Subgroup.connectedComponentOfOne G
    let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
    let : Fact (IsOpen (S : Set G)) := ⟨isOpen_connectedComponent⟩
    let D := A.comap S.subtype
    let K := (cartanFixedSubgroup θ).comap S.subtype
    ∀ (m₀ : D →* ↥(D ⊓ K)), (m₀.ker.map D.subtype).map S.subtype = m.ker.map A.subtype →
    ∀ (hs : ContMDiff (Chart E) (Chart E) ∞ (S.subtype : S → G)),
      let p₀ := p.comp S.subtype
      a.comap (homLieHom S.subtype hs) ≤ b.comap (homLieHom p₀ (hp.comp hs)) ∧
        (m₀.ker.map D.subtype).map p₀ ≤ B ∧ K.map p₀ ≤ cartanFixedSubgroup η := by
  intro S hLC hS D K m₀ hker hs p₀
  let := hLC
  let := hS
  obtain ⟨hcartan, hpositive, hθcomp⟩ :=
    originalLeviFactor_subgroup_images_of_rankOne_on_identityComponent A m hm B hAs hBs
      p hp θ η hθ hθi hη hηi a Δ Y hY b Z j hZ ψ φ hψ hψE hψF hφH hφE
      hψτ hφτ q r hq hdq hdr hqr hA hB
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    change (homLieHom (p.comp S.subtype) (hp.comp hs)) X ∈ b
    rw [homLieHom_comp S.subtype p hs hp]
    exact hcartan hX
  · change (m₀.ker.map D.subtype).map (p.comp S.subtype) ≤ B
    rw [← Subgroup.map_map, hker]
    exact hpositive
  · rintro _ ⟨x, hx, rfl⟩
    have hfixed : θ (x : G) = (x : G) := hx
    have heq : p (θ (x : G)) = η (p (x : G)) := hθcomp x.property
    change η (p (x : G)) = p (x : G)
    exact heq.symm.trans (congrArg p hfixed)

end RankOne

/-- A commuting square over the original factor map transports its
positive inducing and compact inclusions to the inverse images under
the covering projections.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem leviFactor_subgroup_images_of_lift
    {G H G' H' : Type*} [Group G] [Group H] [Group G'] [Group H']
    (U : Subgroup G) (B : Subgroup H) (θ : MulAut G) (η : MulAut H)
    (p : G →* H) (s : G' →* G) (t : H' →* H) (q : G' →* H')
    (hU : U.map p ≤ B) (hθ : p.comp θ.toMonoidHom = η.toMonoidHom.comp p)
    (hq : t.comp q = p.comp s) :
    (U.comap s).map q ≤ B.comap t ∧
      ((cartanFixedSubgroup θ).comap s).map q ≤ (cartanFixedSubgroup η).comap t := by
  refine ⟨?_, map_compact_preimage_le_of_cartanInvolution θ η p s t q hθ hq⟩
  rintro _ ⟨x, hx, rfl⟩
  change t (q x) ∈ B
  rw [show t (q x) = p (s x) from DFunLike.congr_fun hq x]
  exact hU ⟨s x, hx, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The same square transports containment of the original Cartan
subalgebras to their inverse images under the vertical differentials.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem leviFactor_cartan_comap_le_of_lift
    {E F J T G H G' H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [CompleteSpace J]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup (Chart F) ∞ H]
    [Group G'] [TopologicalSpace G'] [ChartedSpace J G'] [LieGroup (Chart J) ∞ G']
    [Group H'] [TopologicalSpace H'] [ChartedSpace T H'] [LieGroup (Chart T) ∞ H']
    (p : G →* H) (hp : ContMDiff (Chart E) (Chart F) ∞ p)
    (s : G' →* G) (hs : ContMDiff (Chart J) (Chart E) ∞ s)
    (t : H' →* H) (ht : ContMDiff (Chart T) (Chart F) ∞ t)
    (q : G' →* H') (hq : ContMDiff (Chart J) (Chart T) ∞ q)
    (hcomm : t.comp q = p.comp s)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) G))
    (b : LieSubalgebra ℝ (GroupLieAlgebra (Chart F) H))
    (ha : a ≤ b.comap (homLieHom p hp)) :
    a.comap (homLieHom s hs) ≤ (b.comap (homLieHom t ht)).comap (homLieHom q hq) := by
  have hd := homLieDifferential_comp q t hq ht
  rw [hcomm, homLieDifferential_comp s p hs hp] at hd
  intro X hX
  have h := DFunLike.congr_fun hd X
  change homLieHom p hp (homLieHom s hs X) = homLieHom t ht (homLieHom q hq X) at h
  change homLieHom t ht (homLieHom q hq X) ∈ b
  exact h ▸ ha hX

end Langlands.RealCoveringGroups
