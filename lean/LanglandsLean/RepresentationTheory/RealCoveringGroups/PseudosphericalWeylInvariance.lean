import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootConjugation

/-!
# Conjugation and centrality of normalized root elements

The home assertion is `unitary_shimura.pseudospherical_weyl_invariance`,
in `RepresentationTheory.RealCoveringGroups`. This module proves the signed
conjugation law, the nonmetaplectic centrality assertion in ABPTV Lemma 4.11(1),
and its spectral equivalence (2) for the original normalized family. Commutativity
of the original split Cartan, the central-radical property, and the action of
the Cartan involution on its Lie algebra remain explicit comparison hypotheses.
The original integrating rank-one homomorphisms and their actual differentials
are supplied for the metaplectic assertions.
The endpoint squares are derived through the constructed connected rank-one
cover. They are not hypotheses, and metaplecticity remains the existing smooth
nonfactorization predicate.

The original finite subgroup is `C.preimage M`. Its representations and the
existing `IsPseudosphericalMType` are retained. The cover on this subgroup is
the existing `preimageCover`, with the original distinguished kernel element.
The source cover is the already constructed `sl2DoubleCover`; no second source
cover, root family, or notion of pseudosphericity is defined.

The rotations at pi over two are proved to normalize the original covering
Cartan. The finite representation argument proves invariance under a supplied
automorphism satisfying the reflection formula. The root-length classification,
identification with the full Weyl action, and quotient-character action remain
separate parts of the staged assertion. These constituents are deliberately
not listed as a witness for the whole entry.
-/

noncomputable section
open scoped Manifold ContDiff
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

section NormalizedFamily

set_option backward.isDefEq.respectTransparency false

variable {EG HG G E : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B K M : Subgroup G}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK (C.preimage K)] [LieGroup IK ∞ (C.preimage K)]
  [CompactSpace (C.preimage K)]
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ}
  {hθi : ContMDiff IG IG ∞ θ.symm}
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [CompleteSpace EA] [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)]
  [LieGroup IA ∞ (borelThetaIntersection θ B)]

attribute [local instance] finiteDimensionalGroupLieAlgebra

variable {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  {φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)}
  {γ : a.root → ℝ → C.preimage K}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B K M θ hθ hθi a φ γ)

include hR

variable (hp : IsCoveringMap (C.proj : E → G))
  (hi : ContMDiff IK IG ∞ (C.proj.comp (C.preimage K).subtype))

include hp hi

/-- If every prescribed endpoint has nontrivial square, every element of the
center of the covering Cartan is central in the connected covering group.

Blueprint: unitary_shimura.covering_cartan_center_of_endpoint_squares
-/
theorem coveringCartan_center_le_global_center_of_endpoint_squares
    [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (hsq : ∀ α, (prescribedRootElements hR α : E) ^ 2 ≠ 1)
    (x : Subgroup.center (C.preimage M)) :
    ((x : C.preimage M) : E) ∈ Subgroup.center E := by
  apply (mem_global_center_iff_fixes_normalized_generators hR hp hAcomm x).mpr
  intro α
  have hx : Commute (x : C.preimage M) (prescribedRootElements hR α) :=
    (Subgroup.mem_center_iff.mp x.property (prescribedRootElements hR α)).symm
  exact ((commute_prescribedRootElements_iff_lieAdjoint hR hp hi ha hAcomm x α).mp hx).resolve_left (hsq α)

variable (f : a.root → (RealCoveringGroup.RealSL 2 →* G))
  (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
  (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
  (F : a.root → ((Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E))
  (hd : ∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj)

include hp hi hf hdf hd

private theorem prescribedRootElements_sq_eq_kernelImage
    (hF : ∀ α, Continuous (F α)) (α : a.root) :
    (prescribedRootElements hR α : E) ^ 2 = F α sl2DoubleCover.z := by
  have hγ := (hR.2.2.2.2.2 α).2.1
  have heq := congrFun (rootRotation_eq_sl2RotationLift_of_differential
    sl2DoubleCover sl2DoubleCover_isCoveringMap C hp K (φ α) (γ α)
    hγ hi (F α) (hF α) (f α) (hf α) (hd α) (hdf α)) Real.pi
  change ((γ α Real.pi : C.preimage K) : E) ^ 2 = F α sl2DoubleCover.z
  rw [heq, ← map_pow, sl2RotationLift_pi_sq]

variable {EE HE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE]
  [TopologicalSpace HE] {IE : ModelWithCorners ℝ EE HE} [ChartedSpace HE E]
  (hF : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IE ∞ (F α))

include hF

/-- In the original normalized family, a genuine representation is pseudospherical
exactly when it is irreducible and every nonmetaplectic prescribed endpoint acts
as the identity. All endpoint squares are derived from the actual smooth maps. -/
theorem isPseudosphericalMType_iff_nonmetaplectic_eq_one
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (C.preimage M) V)
    (hρ : (preimageCover C M).IsGenuine ρ) :
    IsPseudosphericalMType hR ρ ↔ Representation.IsIrreducible ρ ∧
      ∀ α : a.root,
        ¬ IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
          sl2DoubleCover (F α) → ρ (prescribedRootElements hR α) = 1 := by
  have hs := prescribedRootElements_sq_eq_kernelImage hR hp hi f hf hdf F hd
    (fun α ↦ (hF α).continuous)
  have hmeta (α : a.root)
      (hm : IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
        sl2DoubleCover (F α)) :
      prescribedRootElements hR α ^ 2 = (preimageCover C M).z := by
    apply Subtype.ext
    exact (hs α).trans ((isMetaplecticRankOneMap_iff_eq_kernel sl2DoubleCover
      sl2DoubleCover_isLocalDiffeomorph C (F α) (hF α) (f α) (hd α)).mp hm)
  have hnonmeta (α : a.root)
      (hm : ¬ IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
        sl2DoubleCover (F α)) : prescribedRootElements hR α ^ 2 = 1 := by
    have hzero : F α sl2DoubleCover.z = 1 := by
      by_contra hne
      exact hm ((isMetaplecticRankOneMap_iff_ne_one sl2DoubleCover
        sl2DoubleCover_isLocalDiffeomorph (F α) (hF α)).mpr hne)
    apply Subtype.ext
    exact (hs α).trans hzero
  constructor
  · rintro ⟨hirr, hps⟩
    refine ⟨hirr, fun α hm ↦ ?_⟩
    exact (representation_not_hasEigenvalue_neg_one_iff_eq_one ρ
      (prescribedRootElements hR α) (hnonmeta α hm)).mp (hps α)
  · rintro ⟨hirr, hps⟩
    refine ⟨hirr, fun α ↦ ?_⟩
    by_cases hm : IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
        sl2DoubleCover (F α)
    · exact genuine_not_hasEigenvalue_neg_one (preimageCover C M) ρ hρ
        (prescribedRootElements hR α) (hmeta α hm)
    · exact (representation_not_hasEigenvalue_neg_one_iff_eq_one ρ
        (prescribedRootElements hR α) (hnonmeta α hm)).mpr (hps α hm)

/-- Every nonmetaplectic prescribed endpoint is an involution in the center of
the original inverse-image Cartan. Both its square and its conjugation law are
derived from the original normalized maps and rotations. -/
theorem prescribedRootElements_sq_eq_one_and_mem_center_of_not_metaplectic
    [IsTopologicalGroup E] [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (α : a.root)
    (hm : ¬ IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
      sl2DoubleCover (F α)) :
    prescribedRootElements hR α ^ 2 = 1 ∧
      prescribedRootElements hR α ∈ Subgroup.center (C.preimage M) := by
  have hzero : F α sl2DoubleCover.z = 1 := by
    by_contra hne
    exact hm ((isMetaplecticRankOneMap_iff_ne_one sl2DoubleCover
      sl2DoubleCover_isLocalDiffeomorph (F α) (hF α)).mpr hne)
  have hsq : prescribedRootElements hR α ^ 2 = 1 := by
    apply Subtype.ext
    exact (prescribedRootElements_sq_eq_kernelImage hR hp hi f hf hdf F hd
      (fun β ↦ (hF β).continuous) α).trans hzero
  have hminv : (prescribedRootElements hR α)⁻¹ = prescribedRootElements hR α :=
    inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hsq)
  refine ⟨hsq, Subgroup.mem_center_iff.mpr ?_⟩
  intro x
  apply (mul_inv_eq_iff_eq_mul).mp
  apply Subtype.ext
  change (x : E) * (γ α Real.pi : E) * (x : E)⁻¹ = (γ α Real.pi : E)
  rcases normalizedRootRotation_conj_eq_or_reverse hR hp hi ha hAcomm x α with heq | hrev
  · exact heq Real.pi
  · have hγ := (hR.2.2.2.2.2 α).2.1
    exact (hrev Real.pi).trans
      ((congrArg (fun k : C.preimage K ↦ (k : E)) (hγ.map_neg Real.pi)).trans
        (congrArg (fun m : C.preimage M ↦ (m : E)) hminv))

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme CategoryTheory
  CategoryTheory.CartesianMonoidalCategory _root_.Langlands.AlgebraicGeometry _root_.Langlands.Tori in
open scoped CategoryTheory.MonObj Classical in
omit hf hdf hd hF in
/-- For the prescribed rotations, conjugating one endpoint by the other
acts on the first endpoint by the sign of the original root evaluated on
the original coroot at minus one.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem prescribedRootElements_conj_of_cartanInteger [IsTopologicalGroup E]
    (α β : a.root) {T : Grp (Over (Spec (CommRingCat.of ℝ)))}
    (χ : CharacterGroup (CommRingCat.of ℝ) T) (c : CocharacterGroup (CommRingCat.of ℝ) T)
    (n : ℤ) (hn : c.hom.hom ≫ χ.hom.hom = (𝟙 (multiplicativeGroup (CommRingCat.of ℝ))) ^ n)
    (hweight : LieGroups.lieAdjoint (I := IG) (C.proj (prescribedRootElements hR β : E))
        (φ α sl2E) = (characterRealUnit χ (cocharacterRealMap c (-1)) : ℝ) • φ α sl2E) :
    prescribedRootElements hR β * prescribedRootElements hR α * (prescribedRootElements hR β)⁻¹ =
      if characterRealUnit χ (cocharacterRealMap c (-1)) = 1
      then prescribedRootElements hR α else (prescribedRootElements hR α)⁻¹ := by
  let s := characterRealUnit χ (cocharacterRealMap c (-1))
  have hs : s = 1 ∨ s = -1 := by
    change characterRealUnit χ (cocharacterRealMap c (-1)) = 1 ∨
      characterRealUnit χ (cocharacterRealMap c (-1)) = -1
    rw [characterRealUnit_cocharacterRealMap_of_eq_zpow χ c n hn]
    rcases Int.even_or_odd n with he | ho
    · exact Or.inl he.neg_one_zpow
    · exact Or.inr ho.neg_one_zpow
  have hsR : (s : ℝ) = 1 ∨ (s : ℝ) = -1 := by
    rcases hs with he | ho
    · left
      simp [he]
    · right
      simp [ho]
  have hr := normalizedRootRotation_conj_of_upper_root_sign hR hp hi
    (prescribedRootElements hR β) α (s : ℝ) hsR hweight Real.pi
  show prescribedRootElements hR β * prescribedRootElements hR α *
      (prescribedRootElements hR β)⁻¹ =
        if s = 1 then prescribedRootElements hR α else (prescribedRootElements hR α)⁻¹
  apply Subtype.ext
  rcases hs with he | ho
  · have h1 : (s : ℝ) = 1 := congrArg (Units.val : ℝˣ → ℝ) he
    rw [if_pos he]
    rw [if_pos h1] at hr
    exact hr
  · have hne : s ≠ 1 := by
      intro h
      have hv := congrArg (Units.val : ℝˣ → ℝ) (ho.symm.trans h)
      norm_num at hv
    have hnR : (s : ℝ) ≠ 1 := by rw [ho]; norm_num
    rw [if_neg hnR] at hr
    rw [if_neg hne]
    exact hr.trans (congrArg (fun k : C.preimage K ↦ (k : E))
      ((hR.2.2.2.2.2 α).2.1.map_neg Real.pi))

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme CategoryTheory
  CategoryTheory.CartesianMonoidalCategory _root_.Langlands.AlgebraicGeometry _root_.Langlands.Tori in
open scoped CategoryTheory.MonObj Classical in
omit hf hdf hd hF in
/-- The signed conjugation of the original endpoints is expressed by the
parity of the algebraic Cartan integer.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem prescribedRootElements_conj_eq_ite_even [IsTopologicalGroup E]
    (α β : a.root) {T : Grp (Over (Spec (CommRingCat.of ℝ)))}
    (χ : CharacterGroup (CommRingCat.of ℝ) T) (c : CocharacterGroup (CommRingCat.of ℝ) T)
    (n : ℤ) (hn : c.hom.hom ≫ χ.hom.hom = (𝟙 (multiplicativeGroup (CommRingCat.of ℝ))) ^ n)
    (hweight : LieGroups.lieAdjoint (I := IG) (C.proj (prescribedRootElements hR β : E))
        (φ α sl2E) = (characterRealUnit χ (cocharacterRealMap c (-1)) : ℝ) • φ α sl2E) :
    prescribedRootElements hR β * prescribedRootElements hR α * (prescribedRootElements hR β)⁻¹ =
      if Even n then prescribedRootElements hR α else (prescribedRootElements hR α)⁻¹ := by
  have he : characterRealUnit χ (cocharacterRealMap c (-1)) = 1 ↔ Even n := by
    rw [characterRealUnit_cocharacterRealMap_of_eq_zpow χ c n hn]
    rcases Int.even_or_odd n with heven | hodd
    · simp [heven.neg_one_zpow, heven]
    · have hne : (-1 : ℝˣ) ≠ 1 := by
        intro hu
        have hv := congrArg (Units.val : ℝˣ → ℝ) hu
        norm_num at hv
      simp [hodd.neg_one_zpow, hne, Int.not_even_iff_odd.mpr hodd]
  simpa only [he] using prescribedRootElements_conj_of_cartanInteger hR hp hi α β χ c n hn hweight

/-- An endpoint square equals the covering involution exactly when its
normalized rank-one map is metaplectic.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem prescribedRootElements_sq_eq_kernel_iff_isMetaplectic (r : a.root) :
    prescribedRootElements hR r ^ 2 = (preimageCover C M).z ↔
      IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F r) := by
  rw [isMetaplecticRankOneMap_iff_eq_kernel sl2DoubleCover sl2DoubleCover_isLocalDiffeomorph
    C (F r) (hF r) (f r) (hd r)]
  rw [← prescribedRootElements_sq_eq_kernelImage hR hp hi f hf hdf F hd
    (fun r ↦ (hF r).continuous) r]
  exact Subtype.ext_iff

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme CategoryTheory
  CategoryTheory.CartesianMonoidalCategory _root_.Langlands.AlgebraicGeometry _root_.Langlands.Tori in
open scoped CategoryTheory.MonObj commutatorElement Classical in
/-- For the original prescribed rotations, the commutator of the endpoints
is the covering involution raised to the root-coroot integer when both
rank-one maps are metaplectic. The algebraic weight comparison is applied
at the value of the original coroot at minus one.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem commutatorElement_prescribedRootElements [IsTopologicalGroup E]
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -(h : _))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (α β : a.root) {T : Grp (Over (Spec (CommRingCat.of ℝ)))}
    (χ : CharacterGroup (CommRingCat.of ℝ) T) (c : CocharacterGroup (CommRingCat.of ℝ) T)
    (n : ℤ) (hn : c.hom.hom ≫ χ.hom.hom = (𝟙 (multiplicativeGroup (CommRingCat.of ℝ))) ^ n)
    (hweight : LieGroups.lieAdjoint (I := IG) (C.proj (prescribedRootElements hR β : E))
        (φ α sl2E) = (characterRealUnit χ (cocharacterRealMap c (-1)) : ℝ) • φ α sl2E) :
    ⁅prescribedRootElements hR α, prescribedRootElements hR β⁆ =
      if IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F α) ∧
        IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F β)
      then (preimageCover C M).z ^ n else 1 := by
  have hc := prescribedRootElements_conj_of_cartanInteger hR hp hi α β χ c n hn hweight
  have he := prescribedRootElements_sq_eq_kernel_iff_isMetaplectic hR hp hi f hf hdf F hd hF
  have hz : (preimageCover C M).z ^ 2 = 1 := by
    apply Subtype.ext
    change C.z ^ 2 = 1
    simpa only [pow_two] using C.z_mul_z
  have hcent (r : a.root) (h : prescribedRootElements hR r ^ 2 ≠ (preimageCover C M).z) :=
    (prescribedRootElements_sq_eq_one_and_mem_center_of_not_metaplectic hR hp hi f hf hdf F hd
      hF ha hAcomm r (fun hr ↦ h ((he r).mpr hr))).2
  simpa only [he] using commutatorElement_root_endpoints χ c n hn
    (prescribedRootElements hR α) (prescribedRootElements hR β) (preimageCover C M).z hz
    (hcent α) (hcent β) hc

end NormalizedFamily

end Langlands.RealCoveringGroups
