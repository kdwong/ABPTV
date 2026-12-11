import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalRankOneCompactCharacters
/-! Rank-one compact weights and original contravariant multiplicities.

Full unverified draft. The final original algebraic application constructs the nonlinear full
turn and the actual quarter-turn Weyl comparison and retains all four compact characters and
both original inducing signs. -/
noncomputable section
open Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Topology Classical Matrix.Norms.Operator
namespace Langlands.RealCoveringGroups
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] rankOneFDRepRealModule rankOneFDRepScalarTower
section OriginalRankOneGeometry
open LieAlgebra LieAlgebra.Orthogonal LieModule Matrix RealCoveringGroup
attribute [local instance] LieRing.ofAssociativeRing
/-- The fixed line of negative transpose in the actual real special-linear
Lie algebra is the line of its compact generator. -/
theorem typeBRankOne_sl2_fixed_line (X : SpecialLinear.sl (Fin 2) ℝ)
    (hX : sl2NegativeTranspose X = X) :
    ∃ r : ℝ, X = r • sl2CompactGenerator := by
  have h00 := congrArg (fun Y : SpecialLinear.sl (Fin 2) ℝ ↦ Y.val 0 0) hX
  have h11 := congrArg (fun Y : SpecialLinear.sl (Fin 2) ℝ ↦ Y.val 1 1) hX
  have h01 := congrArg (fun Y : SpecialLinear.sl (Fin 2) ℝ ↦ Y.val 0 1) hX
  change -X.val 0 0 = X.val 0 0 at h00; change -X.val 1 1 = X.val 1 1 at h11
  change -X.val 1 0 = X.val 0 1 at h01
  refine ⟨X.val 0 1, ?_⟩
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2CompactGenerator, sl2E, sl2F, SpecialLinear.val_single, Matrix.single] <;> linarith
/-- The centralizer of the diagonal generator in the actual special-linear
Lie algebra is its diagonal line. -/
theorem typeBRankOne_sl2_diagonal_line (X : SpecialLinear.sl (Fin 2) ℝ)
    (hX : ⁅sl2H, X⁆ = 0) : ∃ r : ℝ, X = r • sl2H := by
  have h01 := congrArg (fun Y : SpecialLinear.sl (Fin 2) ℝ ↦ Y.val 0 1) hX
  have h10 := congrArg (fun Y : SpecialLinear.sl (Fin 2) ℝ ↦ Y.val 1 0) hX
  have htr := X.property
  change Matrix.trace X.val = 0 at htr; simp only [Matrix.trace, Fin.sum_univ_two] at htr
  norm_num [SpecialLinear.sl_bracket, sl2H, SpecialLinear.val_singleSubSingle,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.single,
    LieRing.of_associative_ring_bracket] at h01 h10
  refine ⟨X.val 0 0, ?_⟩
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2H, SpecialLinear.val_singleSubSingle, Matrix.single] <;> linarith
set_option maxHeartbeats 1000000 in
/-- An automorphism of the real special-linear Lie algebra which preserves
the compact line acts on that line by one of its two signs. -/
theorem typeBRankOne_sl2_compact_line_sign
    (T : SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ SpecialLinear.sl (Fin 2) ℝ)
    (r : ℝ) (hT : T sl2CompactGenerator = r • sl2CompactGenerator) :
    r = 1 ∨ r = -1 := by
  have htriple (X : SpecialLinear.sl (Fin 2) ℝ) :
      ⁅sl2CompactGenerator, ⁅sl2CompactGenerator, ⁅sl2CompactGenerator, X⁆⁆⁆ =
        (-4 : ℝ) • ⁅sl2CompactGenerator, X⁆ := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2CompactGenerator, sl2E, sl2F, SpecialLinear.val_single,
        SpecialLinear.sl_bracket, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single,
        LieRing.of_associative_ring_bracket] <;> ring
  have hz : sl2CompactGenerator ≠ 0 := by
    intro H
    have H01 := congrArg (fun X : SpecialLinear.sl (Fin 2) ℝ ↦ X.val 0 1) H
    norm_num [sl2CompactGenerator, sl2E, sl2F, SpecialLinear.val_single, Matrix.single] at H01
  have hr : r ≠ 0 := by
    intro H; rw [H, zero_smul] at hT; exact hz (T.injective (hT.trans (map_zero T).symm))
  have H := congrArg T (htriple (T.symm sl2H))
  simp only [T.map_lie, map_smul, hT, T.apply_symm_apply, smul_lie, lie_smul, smul_smul] at H
  have H01 := congrArg (fun X : SpecialLinear.sl (Fin 2) ℝ ↦ X.val 0 1) H
  norm_num [sl2CompactGenerator, sl2H, sl2E, sl2F, SpecialLinear.val_single,
    SpecialLinear.val_singleSubSingle, SpecialLinear.sl_bracket, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.single, LieRing.of_associative_ring_bracket] at H01
  have hpoly : r * (r^2 - 1) = 0 := by nlinarith
  have hsq : r^2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_left hr)
  exact sq_eq_one_iff.mp hsq
variable {EG HG EK HK EA HA G E : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [BoundarylessManifold IG G]
  [T2Space G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
local notation "𝔤" => GroupLieAlgebra IG G
local notation "ISL" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local instance rankOneOriginalGeometryFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ EG)
local instance rankOneOriginalGeometryRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩
/-- In original rank one the given nonzero normalized root homomorphism
is an isomorphism of Lie algebras. -/
def typeBRankOne_originalRootLieEquiv (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (hφ : φ ≠ 0) :
    SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ 𝔤 := by
  have hinj := sl2Hom_injective_of_ne_zero φ hφ
  have hupper : Module.finrank ℝ 𝔤 ≤ 3 := by
    rw [← eB.toLinearEquiv.finrank_eq]; exact typeB_finrank_le_three_rank_one
  have hd : Module.finrank ℝ (SpecialLinear.sl (Fin 2) ℝ) = 3 := by
    rw [Module.finrank_eq_card_basis (TauCeti.slFinTwoBasis ℝ), Fintype.card_fin]
  have hlower := LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap) hinj
  rw [hd] at hlower
  let L := LinearEquiv.ofInjectiveOfFinrankEq φ.toLinearMap hinj
    (hd.trans (le_antisymm hupper hlower).symm)
  exact { L with map_lie' := fun {x y} ↦ φ.map_lie x y }
variable (C : AlgebraicDoubleCover G E) (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ)
  (hi : ContMDiff IG IG ∞ θ.symm) (B : Subgroup G)
local notation "A₀" => borelThetaIntersection θ B
local notation "K₀" => cartanFixedSubgroup θ
local notation "M₀" => compactCartanIntersection θ B
local notation "K̃" => C.preimage K₀
local notation "M̃" => C.preimage M₀
local notation "p" => C.proj.comp (K̃).subtype
variable [ChartedSpace HK (C.preimage ((cartanFixedSubgroup θ)))] [LieGroup IK ∞ (C.preimage
  ((cartanFixedSubgroup θ)))] [BoundarylessManifold IK (C.preimage ((cartanFixedSubgroup θ)))]
  [CompactSpace (C.preimage ((cartanFixedSubgroup θ)))] [ConnectedSpace (C.preimage
  ((cartanFixedSubgroup θ)))] [ChartedSpace HA ((borelThetaIntersection θ B))] [LieGroup IA ∞
  ((borelThetaIntersection θ B))] [IsKilling ℝ ((GroupLieAlgebra IG G))] (a : LieSubalgebra ℝ
  ((GroupLieAlgebra IG G))) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a ((GroupLieAlgebra IG G))]
  (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ ((GroupLieAlgebra IG G))) (rot : a.root → ℝ →
  (C.preimage ((cartanFixedSubgroup θ)))) (hR : IsNormalizedRootFamily (IG := IG) («IK» := IK) («IA»
  := IA) C B ((cartanFixedSubgroup θ)) ((compactCartanIntersection θ B)) θ hs hi a φ rot)
include hR
/-- The actual tangent map of each original rank-one normalized compact
rotation is bijective. The original covering projection and fixed-subgroup
differential identify its image, without any supplied circle comparison. -/
theorem typeBRankOne_original_rotation_tangent_bijective (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (hp : IsCoveringMap (C.proj : E → G))
    (hproj : ContMDiff IK IG ∞ p) (α : a.root) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ) IK (rot α) 0) := by
  let D := typeBRankOne_originalRootLieEquiv eB (φ α) (hR.2.2.2.2.2 α).1.2.1
  let d := (mfderiv IK IG p (1 : K̃)).toLinearMap; let Z := compactRootVectors hR α
  have hrot := (hR.2.2.2.2.2 α).2.1; letI : Finite (p).ker := preimage_proj_comp_ker_finite C K₀
  have hdi : Function.Injective d := injective_mfderiv_of_finite_ker p hproj
  have hD : ∀ X, D X = φ α X := fun _ ↦ rfl
  have hZ : d Z = D sl2CompactGenerator := hrot.mfderiv_rootCompactGenerator hproj
  have hfix (Y : GroupLieAlgebra IK K̃) : mulAutDifferential θ hs hi (d Y) = d Y := by
    have H := range_mfderiv_preimage_cartanFixedSubgroup θ C hs hi hp hproj
    have hY : d Y ∈ (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule := by
      rw [← H]; exact ⟨Y, rfl⟩
    exact (mem_fixedLieSubalgebra _ _).mp hY
  have hspan (Y : GroupLieAlgebra IK K̃) : ∃ r : ℝ, Y = r • Z := by
    let X := D.symm (d Y)
    have hX : sl2NegativeTranspose X = X := by
      apply D.injective; change φ α (sl2NegativeTranspose X) = D X
      rw [(hR.2.2.2.2.2 α).1.2.2.2.2.2]; rw [← hD X]
      simpa only [X, D.apply_symm_apply] using hfix Y
    obtain ⟨r, hr⟩ := typeBRankOne_sl2_fixed_line X hX
    refine ⟨r, hdi ?_⟩
    calc
      d Y = D X := (D.apply_symm_apply (d Y)).symm
      _ = D (r • sl2CompactGenerator) := congrArg D hr
      _ = d (r • Z) := by rw [map_smul, map_smul, hZ]
  have hZne : Z ≠ 0 := by
    intro H
    have H' : sl2CompactGenerator = 0 := D.injective (by
      change D sl2CompactGenerator = D 0
      rw [← hZ, H, map_zero, map_zero])
    have H01 := congrArg (fun X : SpecialLinear.sl (Fin 2) ℝ ↦ X.val 0 1) H'
    norm_num [sl2CompactGenerator, sl2E, sl2F, SpecialLinear.val_single, Matrix.single] at H01
  have hdf (r : ℝ) : mfderiv 𝓘(ℝ, ℝ) IK (rot α) 0 r = r • Z := by
    have H := (mfderiv 𝓘(ℝ, ℝ) IK (rot α) 0).map_smul r (1 : ℝ)
    simpa [Z, compactRootVectors, rootCompactGenerator_eq_mfderiv] using H
  constructor
  · intro r s H; rw [hdf, hdf] at H; exact smul_left_injective ℝ hZne H
  · intro Y; obtain ⟨r, hr⟩ := hspan Y; exact ⟨r, (hdf r).trans hr.symm⟩
/-- Each original rank-one normalized root rotation parametrizes the entire
original compact covering subgroup. -/
theorem typeBRankOne_original_rotation_surjective (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (hp : IsCoveringMap (C.proj : E → G))
    (hproj : ContMDiff IK IG ∞ p) (α : a.root) :
    Function.Surjective (rot α) := by
  have hrot := (hR.2.2.2.2.2 α).2.1
  exact typeBRankOne_rotation_surjective (rot α) hrot.1 hrot.2.1 hrot.2.2.1
    (typeBRankOne_original_rotation_tangent_bijective C θ hs hi B a φ rot hR
      eB hp hproj α).surjective
/-- Every original normalized compact root vector in rank one is one of
the two signs of any fixed original normalized root vector. -/
theorem typeBRankOne_original_rootVector_sign (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (hproj : ContMDiff IK IG ∞ p) (α β : a.root) :
    compactRootVectors hR β = compactRootVectors hR α ∨
      compactRootVectors hR β = -compactRootVectors hR α := by
  let Dα := typeBRankOne_originalRootLieEquiv eB (φ α) (hR.2.2.2.2.2 α).1.2.1
  let Dβ := typeBRankOne_originalRootLieEquiv eB (φ β) (hR.2.2.2.2.2 β).1.2.1
  let T := Dβ.trans Dα.symm; have hA (X) : Dα X = φ α X := rfl; have hB (X) : Dβ X = φ β X := rfl
  have hT (X) : Dα (T X) = Dβ X := by
    change Dα (Dα.symm (Dβ X)) = Dβ X; exact Dα.apply_symm_apply (Dβ X)
  have hfixed : sl2NegativeTranspose (T sl2CompactGenerator) = T sl2CompactGenerator := by
    apply Dα.injective
    change φ α (sl2NegativeTranspose (T sl2CompactGenerator)) = Dα (T sl2CompactGenerator)
    rw [(hR.2.2.2.2.2 α).1.2.2.2.2.2]; rw [← hA (T sl2CompactGenerator), hT]
    simpa only [hB, normalizedRootGenerator] using
      normalizedRootGenerator_cartan_fixed (hR.2.2.2.2.2 β).1
  obtain ⟨r, hr⟩ := typeBRankOne_sl2_fixed_line (T sl2CompactGenerator) hfixed
  have hφsign : φ β sl2CompactGenerator = φ α sl2CompactGenerator ∨
      φ β sl2CompactGenerator = -(φ α sl2CompactGenerator) := by
    rcases typeBRankOne_sl2_compact_line_sign T r hr with h | h
    · left
      have H := congrArg Dα hr
      rw [hT, map_smul] at H; simpa only [h, hA, hB, one_smul, neg_one_smul] using H
    · right
      have H := congrArg Dα hr
      rw [hT, map_smul] at H; simpa only [h, hA, hB, one_smul, neg_one_smul] using H
  letI : Finite (p).ker := preimage_proj_comp_ker_finite C K₀
  have hdi := injective_mfderiv_of_finite_ker p hproj
  have hα := ((hR.2.2.2.2.2 α).2.1).mfderiv_rootCompactGenerator hproj
  have hβ := ((hR.2.2.2.2.2 β).2.1).mfderiv_rootCompactGenerator hproj; rcases hφsign with h | h
  · exact Or.inl (hdi (hβ.trans (h.trans hα.symm)))
  · exact Or.inr (hdi (by rw [map_neg]; exact hβ.trans (h.trans (congrArg Neg.neg hα.symm))))
/-- Local smooth coordinates supplied by the original normalized rotation,
with no additional manifold structure on the covering group. -/
theorem typeBRankOne_original_rotation_localDiffeomorph (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (hp : IsCoveringMap (C.proj : E → G))
    (hproj : ContMDiff IK IG ∞ p) (α : a.root) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) IK ∞ (rot α) := by
  have hrot := (hR.2.2.2.2.2 α).2.1
  exact typeBRankOne_rotation_localDiffeomorph (rot α) hrot.1 hrot.2.1 hrot.2.2.1
    (typeBRankOne_original_rotation_tangent_bijective C θ hs hi B a φ rot hR eB hp hproj α)
variable (f : a.root → RealSL 2 →* G) (hf : ∀ α, ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ)) IG ∞ (f α)) (hdf : ∀ α
  (X : GroupLieAlgebra (𝓘(ℝ, ℝ × ℝ × ℝ)) (RealSL 2)), mfderiv (𝓘(ℝ, ℝ × ℝ × ℝ)) IG (f α) 1 X = φ α
  (sl2TangentLieEquiv X))
/-- The original rank-one split Cartan has dimension one. -/
theorem typeBRankOne_original_cartan_finrank
    (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤) (α : a.root) : Module.finrank ℝ a = 1 := by
  let D := typeBRankOne_originalRootLieEquiv eB (φ α) (hR.2.2.2.2.2 α).1.2.1
  let H : a := ⟨φ α sl2H, (hR.2.2.2.2.2 α).1.2.2.1⟩
  have hH : H ≠ 0 := by
    intro Hz; have H' : D sl2H = 0 := congrArg Subtype.val Hz
    exact sl2_isSl2Triple.1 (D.injective (H'.trans (map_zero D).symm))
  apply (finrank_eq_one_iff_of_nonzero' H hH).mpr; intro X; let Y := D.symm (X : 𝔤)
  have hD (Z) : D Z = φ α Z := rfl; have hDY : D Y = (X : 𝔤) := D.apply_symm_apply (X : 𝔤)
  have hY : ⁅sl2H, Y⁆ = 0 := by
    apply D.injective; change D ⁅sl2H, Y⁆ = D 0; rw [D.map_lie, map_zero, hD sl2H, hDY]
    change ⁅(H : 𝔤), (X : 𝔤)⁆ = 0
    exact congrArg (fun Z : a ↦ (Z : 𝔤)) (LieModule.IsTrivial.trivial H X)
  obtain ⟨r, hr⟩ := typeBRankOne_sl2_diagonal_line Y hY
  refine ⟨r, Subtype.ext ?_⟩
  calc
    ((r • H : a) : 𝔤) = D (r • sl2H) := (map_smul D r sl2H).symm
    _ = D Y := congrArg D hr.symm
    _ = X := D.apply_symm_apply (X : 𝔤)
/-- All original roots have the same length in rank one. -/
theorem typeBRankOne_original_rootLength_eq (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤) (α β : a.root) :
    ((IsKilling.rootSystem a).posRootForm ℤ).rootLength α =
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength β := by
  let Q := IsKilling.rootSystem a; let form := Q.posRootForm ℤ
  have hdim : Module.finrank ℝ (Module.Dual ℝ a) = 1 := by
    rw [Subspace.dual_finrank_eq, typeBRankOne_original_cartan_finrank C θ hs hi B a φ rot hR eB α]
  have hdep : ¬ LinearIndependent ℝ ![Q.root α, Q.root β] := by
    intro H; have Hcard := H.fintype_card_le_finrank; rw [Fintype.card_fin, hdim] at Hcard; omega
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := Q) α β hdep with H | H
  · apply FaithfulSMul.algebraMap_injective ℤ ℝ
    rw [form.algebraMap_rootLength, form.algebraMap_rootLength, H]
  · apply FaithfulSMul.algebraMap_injective ℤ ℝ
    rw [form.algebraMap_rootLength, form.algebraMap_rootLength, H]; simp
include hf hdf in
/-- The original integrated root map in rank one is a group isomorphism.
Its nontrivial scalar image follows from the original nonlinear full turn. -/
theorem exists_typeBRankOne_originalGroupEquiv [ConnectedSpace G]
    (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤) (hproj : ContMDiff IK IG ∞ p)
    (α : a.root) (hperiod : (rot α (2 * Real.pi) : E) = C.z) :
    ∃ e : RealSL 2 ≃ₜ* G, e.toMonoidHom = f α := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  letI : ConnectedSpace (RealSL 2) :=
    sl2IwasawaHomeomorph.symm.surjective.connectedSpace sl2IwasawaHomeomorph.symm.continuous
  let D := typeBRankOne_originalRootLieEquiv eB (φ α) (hR.2.2.2.2.2 α).1.2.1
  have hbij : Function.Bijective (LieGroups.homLieDifferential (I := ISL) (J := IG) (f α)) := by
    have H : (LieGroups.homLieDifferential (I := ISL) (J := IG) (f α) :
        GroupLieAlgebra ISL (RealSL 2) → 𝔤) = D ∘ sl2TangentLieEquiv := funext (hdf α)
    rw [H]; exact D.bijective.comp sl2TangentLieEquiv.bijective
  have hlocal := LieGroups.isLocalDiffeomorph_hom_of_bijective_differential (f α) (hf α) hbij
  have hrot := (hR.2.2.2.2.2 α).2.1
  have hneg : f α (-1) ≠ 1 := by
    intro H; have hπ := hrot.project_pi_eq_map_neg_one hproj (f α) (hf α) (hdf α)
    change C.proj (rot α Real.pi : E) = f α (-1) at hπ; rw [H] at hπ
    have hsq : (rot α Real.pi : E)^2 = 1 := by
      rcases (C.kernel_iff _).mp hπ with h | h
      · rw [h, one_pow]
      · rw [h, pow_two, C.z_mul_z]
    have htwo : (rot α (2 * Real.pi) : E) = (rot α Real.pi : E)^2 := by
      simpa only [← two_mul, pow_two, Subgroup.coe_mul] using
        congrArg (fun k : K̃ ↦ (k : E)) (hrot.2.2.1 Real.pi Real.pi)
    exact C.z_ne_one (hperiod.symm.trans (htwo.trans hsq))
  exact exists_realSL2_mulHomeomorph_of_local_of_neg_one (f α) hlocal.isLocalHomeomorph hneg
omit hR in
private theorem rankOne_rotation_int_mul {K : Type*} [Group K]
    (γ : ℝ → K) (h₀ : γ 0 = 1) (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (n : ℤ) (t : ℝ) : γ ((n : ℝ) * t) = (γ t)^n := by
  let r : Multiplicative ℝ →* K := {
      toFun := fun s ↦ γ s.toAdd
      map_one' := h₀
      map_mul' := fun s u ↦ hadd s.toAdd u.toAdd }
  have H := map_zpow r (Multiplicative.ofAdd t) n
  change γ ((Multiplicative.ofAdd t ^ n).toAdd) = (γ t)^n at H
  simpa only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul] using H
include hf hdf in
/-- The kernel of the original rank-one rotation is exactly four pi times
the integers. Both directions concern the actual original covering group. -/
theorem typeBRankOne_original_rotation_kernel [ConnectedSpace G]
    (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤) (hp : IsCoveringMap (C.proj : E → G))
    (hproj : ContMDiff IK IG ∞ p) (α : a.root)
    (hperiod : (rot α (2 * Real.pi) : E) = C.z) (t : ℝ) :
    rot α t = 1 ↔ ∃ n : ℤ, t = (n : ℝ) * (4 * Real.pi) := by
  obtain ⟨e, he⟩ := exists_typeBRankOne_originalGroupEquiv C θ hs hi B a φ rot hR
    f hf hdf eB hproj α hperiod
  have hfi : Function.Injective (f α) := by rw [← he]; exact e.injective
  have hrot := (hR.2.2.2.2.2 α).2.1
  have hfour : rot α (4 * Real.pi) = 1 :=
    hrot.four_pi_of_integrates C hp K₀ hproj (f α) (hf α) (hdf α)
  constructor
  · intro ht
    have hb : sl2Rotation t = 1 := hfi (by
      rw [← congrFun (hrot.project_eq_map_sl2Rotation hproj (f α) (hf α) (hdf α)) t,
        ht, map_one, map_one])
    have hc : Real.cos t = 1 := by
      simpa [sl2Rotation] using congrArg (fun g : RealSL 2 ↦ g.val (0 : Fin 2) (0 : Fin 2)) hb
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff t).mp hc
    have hkE : C.z^k = 1 := by
      have H := congrArg (fun u : K̃ ↦ (u : E))
        (rankOne_rotation_int_mul (rot α) hrot.2.1 hrot.2.2.1 k (2 * Real.pi))
      rw [hk, ht] at H; simpa [hperiod] using H.symm
    have hkeven : Even k := by
      rcases Int.even_or_odd k with h | h
      · exact h
      · obtain ⟨b, hb⟩ := h
        have hk' : k = 2 * b + 1 := by omega
        have hz2 : C.z^(2 : ℤ) = 1 := by simp [pow_two, C.z_mul_z]
        have H : C.z^k = C.z := by rw [hk', _root_.zpow_add, _root_.zpow_mul, hz2]; simp
        exact (C.z_ne_one (H.symm.trans hkE)).elim
    obtain ⟨b, hb⟩ := hkeven
    refine ⟨b, ?_⟩
    rw [← hk, hb]; push_cast; ring
  · rintro ⟨n, rfl⟩
    rw [rankOne_rotation_int_mul (rot α) hrot.2.1 hrot.2.2.1, hfour, _root_.one_zpow]
/-- Elements of the original compact Cartan fix the original diagonal
root direction under the actual group adjoint action. -/
theorem typeBRankOne_original_cartan_fixes_diagonal
    (hAcomm : ∀ x y : A₀, Commute (x : G) (y : G)) (α : a.root) (m : M̃) :
    LieGroups.lieAdjoint (I := IG) (C.proj (m : E)) (φ α sl2H) = φ α sl2H := by
  let hA := hR.2.2.2.1; let hH : a := ⟨φ α sl2H, (hR.2.2.2.2.2 α).1.2.2.1⟩
  let X := (subgroupLieAlgebraEquiv A₀ hA).symm hH
  have hdX : mfderiv IA IG (A₀).subtype (1 : A₀) X = φ α sl2H := by
    rw [← subgroupLieAlgebraEquiv_apply]
    exact congrArg Subtype.val ((subgroupLieAlgebraEquiv A₀ hA).apply_symm_apply hH)
  let g := C.proj (m : E); let c := (MulAut.conj g).toMonoidHom
  have hc : ContMDiff IG IG ∞ c := LieGroups.contMDiff_conjugation (I := IG) g
  have he : c.comp (A₀).subtype = (A₀).subtype := by
    ext x; change g * (x : G) * g⁻¹ = (x : G)
    rw [(hAcomm ⟨g, m.property.1⟩ x).eq, mul_assoc, mul_inv_cancel, mul_one]
  have H := LieGroups.homLieDifferential_comp (A₀).subtype c hA.1 hc; rw [he] at H
  have H' := (congrArg (fun L ↦ L X) H).symm
  change LieGroups.lieAdjoint (I := IG) g (mfderiv IA IG (A₀).subtype (1 : A₀) X) =
    mfderiv IA IG (A₀).subtype (1 : A₀) X at H'
  rw [hdX] at H'; exact H'
include hf hdf in
/-- The actual original rank-one compact Cartan is generated by the
prescribed original half turn. -/
theorem typeBRankOne_original_cartan_cyclic
    (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤) (hp : IsCoveringMap (C.proj : E → G))
    (hproj : ContMDiff IK IG ∞ p)
    (hAcomm : ∀ x y : A₀, Commute (x : G) (y : G)) (α : a.root) :
    (∀ m : M̃, ∃ k : ℤ, (prescribedRootElements hR α)^k = m) ∧
      Subgroup.closure ({prescribedRootElements hR α} : Set M̃) = ⊤ := by
  have hrot := (hR.2.2.2.2.2 α).2.1
  have Hm (m : M̃) : ∃ k : ℤ, (prescribedRootElements hR α)^k = m := by
    obtain ⟨t, ht⟩ := typeBRankOne_original_rotation_surjective C θ hs hi B a φ rot hR
      eB hp hproj α (coveredCartanInclusion hR m)
    have hformula := (original_rootRotation_lieAdjoint_cartan_and_upper IG IK p hproj
      (φ α) (rot α) hrot (f α) (hf α) (hdf α) t).1
    rw [ht] at hformula
    have hfix := typeBRankOne_original_cartan_fixes_diagonal C θ hs hi B a φ rot hR hAcomm α m
    change LieGroups.lieAdjoint (I := IG) (C.proj (m : E)) (φ α sl2H) = _ at hformula
    rw [hfix] at hformula
    have hsl : sl2H = Real.cos (2 * t) • sl2H -
        (2 * Real.sin (2 * t)) • sl2E + Real.sin (2 * t) • sl2CompactGenerator := by
      apply sl2Hom_injective_of_ne_zero (φ α) (hR.2.2.2.2.2 α).1.2.1
      simpa only [map_add, map_sub, map_smul, normalizedRootGenerator] using hformula
    have H00 := congrArg (fun X : SpecialLinear.sl (Fin 2) ℝ ↦ X.val 0 0) hsl
    have hc : Real.cos (2 * t) = 1 := by
      simpa [sl2H, sl2E, sl2F, sl2CompactGenerator, SpecialLinear.val_single,
        SpecialLinear.val_singleSubSingle, Matrix.single] using H00.symm
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (2 * t)).mp hc
    have ht' : (k : ℝ) * Real.pi = t := by linarith
    refine ⟨k, ?_⟩
    apply Subtype.ext
    have H := congrArg (fun x : K̃ ↦ (x : E))
      (rankOne_rotation_int_mul (rot α) hrot.2.1 hrot.2.2.1 k Real.pi)
    rw [ht', ht] at H; have hcm : (coveredCartanInclusion hR m : E) = (m : E) := rfl
    have hpres : (prescribedRootElements hR α : E) = (rot α Real.pi : E) := rfl
    rw [Subgroup.coe_zpow, hpres]; exact H.symm.trans hcm
  refine ⟨Hm, ?_⟩
  apply top_unique; intro m _; obtain ⟨k, rfl⟩ := Hm m
  exact (Subgroup.closure ({prescribedRootElements hR α} : Set M̃)).zpow_mem
    (Subgroup.subset_closure (Set.mem_singleton _)) k
local notation "Ñ" => (K̃ ⊓ Subgroup.normalizer (C.preimage A₀ : Set E) : Subgroup E)
local notation "D̃" => (C.preimage A₀).subgroupOf Ñ
section MatrixQuarterComparison
local notation "J₁" => Fin 1
local notation "T₁" => Unit ⊕ J₁
local notation "Mat₁" => Matrix (T₁ ⊕ J₁) (T₁ ⊕ J₁) ℝ
local notation "emb₁" => (Function.Embedding.inr : J₁ ↪ T₁)
local notation "Nm₁" => orthogonalProductSplitNormalizer emb₁
attribute [local instance] isCartanSubalgebra_typeBDiagonalCartan
  isTriangularizable_typeBDiagonalCartan
open scoped SpecialOrthogonalCayley
local instance (priority := 2000) rankOneQuarterMatrixTopology : TopologicalSpace Mat₁ :=
  let N : NormedAddCommGroup Mat₁ := inferInstance
  N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
/-- The actual original rank-one normalizer and its quarter-turn comparison
are constructed from the original matrix coordinates. -/
theorem exists_typeBRankOne_originalQuarterComparison_of_matrix_coordinates
    [IsKilling ℝ (typeB (Fin 1) ℝ)] (hproj : ContMDiff IK IG ∞ p)
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (F : G →* Mat₁ˣ) (hF : ContMDiff IG 𝓘(ℝ, Mat₁) ∞ F) (d : 𝔤 ≃ₗ⁅ℝ⁆ so' T₁ J₁ ℝ)
    (hd : ∀ X, matrixGroupLieDifferential F hF X = (d X : Mat₁)) (x : a ≃ₗ[ℝ] (J₁ → ℝ))
    (hx : ∀ X : a, (d (X : 𝔤) : Mat₁) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal emb₁ (x X))
        (orthogonalProductSplitDiagonal emb₁ (x X))ᵀ 0)
    (u : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J₁ ℝ)).root)
    (hu : ∀ (β : a.root) (X : a), β.1 X = (u β).1 (typeBDiagonalLinearEquiv (-(x X))))
    (c : K₀ →* (Matrix.specialOrthogonalGroup T₁ ℝ × Matrix.specialOrthogonalGroup J₁ ℝ))
    (hcs : Function.Surjective c)
    (hblock : ∀ k : K₀, (F k.val : Mat₁) = orthogonalProductBlockMatrix (c k))
    (hmem : ∀ g : G, g ∈ A₀ ↔ (F g : Mat₁) ∈ orthogonalSplitCartanMatrices emb₁)
    (hdir : ∀ t : J₁ → ℝ, ∃ g : A₀,
      (F g.val : Mat₁).toBlocks₁₂ = orthogonalProductSplitDiagonal emb₁ t) :
    ∃ (q : a.root → Ñ) (w : (Ñ ⧸ D̃) ≃* (IsKilling.rootSystem a).weylGroup),
      (∀ β, (q β : E) = (rot β (Real.pi / 2) : E)) ∧
        ∀ β, w (QuotientGroup.mk (q β)) = RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) β := by
  classical
  let L₀ := (K₀).subtype.range ⊓ Subgroup.normalizer (A₀ : Set G)
  let wm := orthogonalProductSplitWeylAction emb₁
  obtain ⟨_, q₀, _, _, _, hq₀⟩ := exists_orthogonalProductCompactWeylEquiv_of_range_preimage
    A₀ emb₁ F hmem hdir (K₀).subtype Subtype.val_injective c hcs hblock wm
    typeB_splitWeylAction_mem_ker_iff_cartan
  let q₁ := q₀.trans typeB_splitWeylEquiv
  have hq₁ (g : L₀) (v : Nm₁) (k : K₀) (hg : (K₀).subtype k = g.val) (hk : c k = v.val) :
      q₁ (QuotientGroup.mk g) = wm v := by
    change typeB_splitWeylEquiv (q₀ (QuotientGroup.mk g)) = wm v; rw [hq₀ g v k hg hk]
    rfl
  let idG := MonoidHom.id G
  have hid (X : 𝔤) : LieGroups.homLieDifferential (I := IG) (J := IG) idG X = X :=
    DFunLike.congr_fun (LieGroups.homLieDifferential_id (I := IG) (G := G)) X
  let k (β : a.root) : K₀ := (preimageCover C K₀).proj (rot β (Real.pi / 2))
  obtain ⟨w₀, v₀, hv₀, hw₀⟩ := exists_typeB_prescribedQuarter_weylEquiv_of_projection
    p a θ hs hi ha φ (fun β ↦ (hR.2.2.2.2.2 β).1) rot
    (fun β ↦ (hR.2.2.2.2.2 β).2.1) d x hx u hu idG contMDiff_id Function.injective_id
    (fun X ↦ ⟨X, hid X⟩) F hF (fun X ↦ by rw [hid, hd]) A₀ hmem hdir
    (K₀).subtype c hblock k (fun _ ↦ rfl) q₁ hq₁
  have hrange : (K₀).subtype.range = K₀ := by
    ext g
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.property, fun hg ↦ ⟨⟨g, hg⟩, rfl⟩⟩
  have Hdata : ∃ (r : a.root → ↥(K₀ ⊓ Subgroup.normalizer (A₀ : Set G)))
      (wB : (↥(K₀ ⊓ Subgroup.normalizer (A₀ : Set G)) ⧸
        (A₀).subgroupOf (K₀ ⊓ Subgroup.normalizer (A₀ : Set G))) ≃* (IsKilling.rootSystem a).weylGroup),
      (∀ β, (r β : G) = p (rot β (Real.pi / 2))) ∧
      ∀ β, wB (QuotientGroup.mk (r β)) = RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) β := by
    have H : ∃ (r : a.root → L₀) (wB : (L₀ ⧸ (A₀).subgroupOf L₀) ≃*
        (IsKilling.rootSystem a).weylGroup),
        (∀ β, (r β : G) = p (rot β (Real.pi / 2))) ∧
        ∀ β, wB (QuotientGroup.mk (r β)) = RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) β :=
      ⟨v₀, q₁.trans w₀, hv₀, hw₀⟩
    change (∃ (r : a.root → ↥((K₀).subtype.range ⊓ Subgroup.normalizer (A₀ : Set G)))
      (wB : (↥((K₀).subtype.range ⊓ Subgroup.normalizer (A₀ : Set G)) ⧸
        (A₀).subgroupOf ((K₀).subtype.range ⊓ Subgroup.normalizer (A₀ : Set G))) ≃*
          (IsKilling.rootSystem a).weylGroup),
        (∀ β, (r β : G) = p (rot β (Real.pi / 2))) ∧
        ∀ β, wB (QuotientGroup.mk (r β)) = RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) β) at H
    rw [hrange] at H; exact H
  obtain ⟨r, wB, hr, hwB⟩ := Hdata
  let q (β : a.root) : Ñ := ⟨(rot β (Real.pi / 2) : E), (rot β (Real.pi / 2)).property,
      ((A₀).le_normalizer_comap C.proj) (by
        change p (rot β (Real.pi / 2)) ∈ Subgroup.normalizer (A₀ : Set G); rw [← hr β]
        exact (r β).property.2)⟩
  let w := (normalizerQuotientComapEquiv C.proj C.surjective A₀ K₀).trans wB
  refine ⟨q, w, fun _ ↦ rfl, ?_⟩
  intro β; have Hval : C.proj (q β : E) = (r β : G) := (hr β).symm
  let rβ : ↥(K₀ ⊓ Subgroup.normalizer (A₀ : Set G)) :=
    ⟨C.proj (q β : E), by rw [Hval]; exact (r β).property⟩
  change wB (QuotientGroup.mk rβ) = _; have H : rβ = r β := Subtype.ext Hval
  exact (congrArg (fun n ↦ wB (QuotientGroup.mk n)) H).trans (hwB β)
end MatrixQuarterComparison
include hf hdf in
/-- The actual original quarter-turn class generates the full original
Weyl quotient and is its nonidentity involution. -/
theorem typeBRankOne_originalWeyl_quarter_data
    (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤) (hproj : ContMDiff IK IG ∞ p)
    (hAcomm : ∀ x y : A₀, Commute (x : G) (y : G)) (α : a.root)
    (q : a.root → Ñ) (hq : ∀ β, (q β : E) = (rot β (Real.pi / 2) : E))
    (w : (Ñ ⧸ D̃) ≃* (IsKilling.rootSystem a).weylGroup)
    (hw : ∀ β, w (QuotientGroup.mk (q β)) =
      RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) β) :
    (QuotientGroup.mk (q α) : Ñ ⧸ D̃)^2 = 1 ∧ (QuotientGroup.mk (q α) : Ñ ⧸ D̃) ≠ 1 ∧
      Subgroup.closure ({QuotientGroup.mk (q α)} : Set (Ñ ⧸ D̃)) = ⊤ := by
  let P := IsKilling.rootSystem a
  let π := QuotientGroup.mk' D̃
  have hwπ (β : a.root) : w (π (q β)) = RootPairing.weylGroup.ofIdx P β := by
    simpa only [π, QuotientGroup.mk'_apply] using hw β
  have hq2 : π (q α)^2 = 1 := w.injective (by
    rw [map_pow, hwπ, pow_two, RootPairing.weylGroup.ofIdx_mul_self, map_one])
  have hqne : π (q α) ≠ 1 := by
    intro h
    have heq : RootPairing.weylGroup.ofIdx P α = 1 :=
      (hwπ α).symm.trans (by simpa only [map_one] using congrArg w h)
    have hn := congrArg (fun g : P.weylGroup ↦ g • P.root α) heq
    simp only [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      P.reflection_apply_self, one_smul] at hn
    have hz : (2 : ℝ) • P.root α = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hn.symm
    exact P.ne_zero α ((smul_eq_zero.mp hz).resolve_left (by norm_num))
  have href (β : a.root) : π (q β) = π (q α) := by
    apply w.injective; rw [hwπ, hwπ]
    have hdim : Module.finrank ℝ (Module.Dual ℝ a) = 1 := by
      rw [Subspace.dual_finrank_eq,
        typeBRankOne_original_cartan_finrank C θ hs hi B a φ rot hR eB α]
    have hdep : ¬ LinearIndependent ℝ ![P.root β, P.root α] := by
      intro h
      have hc := h.fintype_card_le_finrank
      rw [Fintype.card_fin, hdim] at hc
      omega
    rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) β α hdep with h | h
    · rw [P.root.injective h]
    · let := P.indexNeg
      rw [(P.root_eq_neg_iff).mp h]
      apply RootPairing.weylGroup.ext
      intro v
      change P.reflection (-α) v = P.reflection α v
      rw [RootPairing.reflection_indexNeg_neg]
  have hall : Subgroup.closure (Set.range fun β ↦ π (q β)) = ⊤ := by
    apply Subgroup.map_injective (f := w.toMonoidHom) w.injective
    rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top_of_surjective _ w.surjective]
    have hfun : w.toMonoidHom ∘ (fun β ↦ π (q β)) = RootPairing.weylGroup.ofIdx P := funext hwπ
    rw [hfun]; exact typeBRankOne_rootReflections_generate P
  refine ⟨hq2, hqne, top_unique ?_⟩
  rw [← hall]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨β, rfl⟩
  change π (q β) ∈ Subgroup.closure {QuotientGroup.mk (q α)}
  rw [href β]
  exact Subgroup.subset_closure (Set.mem_singleton _)
section OriginalCompactClassification
variable [ConnectedSpace G] (eB : LieAlgebra.Orthogonal.typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ (GroupLieAlgebra IG
  G)) (hp : IsCoveringMap (C.proj : E → G)) (hproj : ContMDiff IK IG ∞ (C.proj.comp (C.preimage
  ((cartanFixedSubgroup θ))).subtype)) (α : a.root) (hperiod : (rot α (2 * Real.pi) : E) = C.z)
set_option Elab.async false in
include hf hdf in
/-- The character of the actual original compact subgroup associated with
an integral doubled weight. Its construction uses only the original
normalized root rotation and the original covering period. -/
def typeBRankOneOriginalCompactCharacter (m : ℤ) : Representation ℂ K̃ ℂ := by
  exact typeBRankOneCompactRepresentation (rot α) (hR.2.2.2.2.2 α).2.1.2.1
    (hR.2.2.2.2.2 α).2.1.2.2.1
    (typeBRankOne_original_rotation_surjective C θ hs hi B a φ rot hR eB hp hproj α)
    (fun t ht ↦ (typeBRankOne_original_rotation_kernel C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj α hperiod t).mp ht) m
include hf hdf in
/-- The original character has the prescribed value at every point of the
original normalized rotation. -/
theorem typeBRankOneOriginalCompactCharacter_rotation (m : ℤ) (t : ℝ) (v : ℂ) :
    typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj α hperiod m (rot α t) v = typeBRankOnePhase m t • v :=
  typeBRankOneCompactRepresentation_rotation _ _ _ _ _ m t v
include hf hdf in
/-- The actual original differential on the fixed normalized root is the
prescribed half-integral scalar. -/
theorem typeBRankOneOriginalCompactCharacter_differential
    (m : ℤ) (hρ : IsSmoothFiniteRepresentation (I := IK) inferInstance
      (typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
        f hf hdf eB hp hproj α hperiod m)) :
    imaginaryFiniteRepresentationDifferential inferInstance
      (typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
        f hf hdf eB hp hproj α hperiod m) hρ (compactRootVectors hR α) =
      ((m : ℂ) / 2) • 1 :=
  typeBRankOneCompactRepresentation_imaginaryDifferential _ _ _ _ _ m
    (typeBRankOne_original_rotation_localDiffeomorph C θ hs hi B a φ rot hR eB hp hproj α) hρ
include hf hdf in
/-- The half-integral character bound holds for the entire original root
family. In particular it supplies both the petite and half-level bounds. -/
theorem typeBRankOneOriginalCompactCharacter_level
    (m : ℤ) (hρ : IsSmoothFiniteRepresentation (I := IK) inferInstance
      (typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
        f hf hdf eB hp hproj α hperiod m))
    (c : ℝ) (hc : 0 ≤ c) (hm : ‖(m : ℂ) / 2‖ ≤ c) :
    HasRepresentationLevelAtMost inferInstance
      (typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
        f hf hdf eB hp hproj α hperiod m) hρ (compactRootVectors hR) c := by
  let ρ := typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj α hperiod m
  have hD := typeBRankOneOriginalCompactCharacter_differential C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj α hperiod m hρ
  refine ⟨hc, ?_⟩
  intro β z hz; obtain ⟨v, hv⟩ := hz.exists_hasEigenvector; have H := hv.apply_eq_smul
  rcases typeBRankOne_original_rootVector_sign C θ hs hi B a φ rot hR eB hproj α β with HZ | HZ
  · rw [HZ, hD] at H; have he : (m : ℂ) / 2 = z := mul_right_cancel₀ hv.2 H; rwa [← he]
  · rw [HZ, imaginaryFiniteRepresentationDifferential_neg, hD] at H
    have he : -((m : ℂ) / 2) = z := mul_right_cancel₀ hv.2 (by simpa using H)
    simpa only [← he, norm_neg] using hm
include hf hdf in
/-- Every listed character is a genuine irreducible petite type for all
the actual original normalized roots, as required by Definition 4.9. -/
theorem typeBRankOneOriginalCompactCharacter_properties
    (m : ℤ) (hm : IsTypeBRankOnePetiteDoubledWeight m) :
    let ρ := typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj α hperiod m
    Representation.IsIrreducible ρ ∧ (preimageCover C K₀).IsGenuine ρ ∧
      ∃ hρ : IsSmoothFiniteRepresentation (I := IK) inferInstance ρ,
        HasRepresentationLevelAtMost inferInstance ρ hρ (compactRootVectors hR) 2 := by
  intro ρ; let γ := rot α; let h₀ := (hR.2.2.2.2.2 α).2.1.2.1
  let hadd := (hR.2.2.2.2.2 α).2.1.2.2.1
  let hsurj := typeBRankOne_original_rotation_surjective C θ hs hi B a φ rot hR eB hp hproj α
  let hker := fun t ht ↦ (typeBRankOne_original_rotation_kernel C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj α hperiod t).mp ht
  let hloc := typeBRankOne_original_rotation_localDiffeomorph C θ hs hi B a φ rot hR eB hp hproj α
  obtain ⟨hiρ, hgρ, hρ, hbound⟩ :=
    typeBRankOneCompactRepresentation_petite γ h₀ hadd hsurj hker m hm hloc
  have hz : rot α (2 * Real.pi) = (preimageCover C K₀).z := Subtype.ext hperiod
  refine ⟨hiρ, ?_, hρ, ⟨by norm_num, ?_⟩⟩
  · intro v; have H := LinearMap.congr_fun hgρ v
    change ρ (rot α (2 * Real.pi)) v = -v at H; rwa [hz] at H
  · intro β z hzβ
    rcases typeBRankOne_original_rootVector_sign C θ hs hi B a φ rot hR eB hproj α β with H | H
    · rw [H] at hzβ; exact hbound z hzβ
    · rw [H, imaginaryFiniteRepresentationDifferential_neg] at hzβ
      obtain ⟨v, hv⟩ := hzβ.exists_hasEigenvector
      have heig : (imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
          (compactRootVectors hR α)).HasEigenvalue (-z) := by
        apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
        refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv.2⟩
        have H := hv.apply_eq_smul
        change -(imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
          (compactRootVectors hR α) v) = z • v at H
        simpa only [neg_smul, neg_neg] using congrArg Neg.neg H
      simpa only [norm_neg] using hbound (-z) heig
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
include hf hdf in
/-- Exhaustion and uniqueness for irreducible genuine petite types on the literal original compact
subgroup, retaining the complete original normalized root family in the hypotheses. -/
theorem existsUnique_typeBRankOneOriginalCompactCharacter
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K̃ V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := IK) hV ρ) (hgρ : (preimageCover C K₀).IsGenuine ρ)
    (hlevel : HasRepresentationLevelAtMost hV ρ hρ (compactRootVectors hR) 2) :
    ∃! m : ℤ, IsTypeBRankOnePetiteDoubledWeight m ∧ Nonempty (Representation.Equiv ρ
        (typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
          f hf hdf eB hp hproj α hperiod m)) := by
  have hrot := (hR.2.2.2.2.2 α).2.1
  have hz : rot α (2 * Real.pi) = (preimageCover C K₀).z := Subtype.ext hperiod
  have hg : ρ (rot α (2 * Real.pi)) = -1 := by rw [hz]; exact LinearMap.ext hgρ
  have hper := hrot.four_pi_of_integrates C hp K₀ hproj (f α) (hf α) (hdf α)
  exact existsUnique_typeBRankOneCompactRepresentation (rot α) hrot.2.1 hrot.2.2.1
    (typeBRankOne_original_rotation_surjective C θ hs hi B a φ rot hR eB hp hproj α)
    (fun t ht ↦ (typeBRankOne_original_rotation_kernel C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj α hperiod t).mp ht)
    (typeBRankOne_original_rotation_localDiffeomorph C θ hs hi B a φ rot hR eB hp hproj α)
    hper hV ρ hρ hg (hlevel.2 α)
local instance rankOneInducingRealModule (δ : FDRep ℂ M̃) : Module ℝ δ :=
  Module.restrictScalars ℝ ℂ δ
local instance rankOneInducingScalarTower (δ : FDRep ℂ M̃) : IsScalarTower ℝ ℂ δ :=
  IsScalarTower.restrictScalars ℝ ℂ δ
include hf hdf eB hp hproj α hperiod in
/-- Every actual original genuine irreducible inducing representation has one of the two half-level
compact extensions, with its inducing label identified on the original half-turn generator. -/
theorem exists_typeBRankOneOriginalInducingCharacter (hAcomm : ∀ x y : A₀, Commute (x : G) (y : G))
    (δ : FDRep ℂ M̃) [Representation.IsIrreducible δ.ρ]
    (hgδ : (preimageCover C M₀).IsGenuine δ.ρ) :
    ∃ (m₀ : ℤ) (eδ : δ ≃ₗ[ℂ] ℂ) (μ₀ : Representation ℂ K̃ δ)
      (hμ₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀),
      (m₀ = -1 ∨ m₀ = 1) ∧ μ₀.comp (coveredCartanInclusion hR) = δ.ρ ∧
        Representation.IsIrreducible μ₀ ∧ (preimageCover C K₀).IsGenuine μ₀ ∧
        HasRepresentationLevelAtMost inferInstance μ₀ hμ₀ (compactRootVectors hR) (1 / 2) ∧
        ∀ t v, μ₀ (rot α t) v = typeBRankOnePhase m₀ t • v := by
  let g := prescribedRootElements hR α
  obtain ⟨hcyclic, hgen⟩ := typeBRankOne_original_cartan_cyclic C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj hAcomm α
  letI : IsMulCommutative M̃ := IsMulCommutative.of_comm fun m n ↦ by
    obtain ⟨k, hk⟩ := hcyclic m; obtain ⟨l, hl⟩ := hcyclic n
    rw [← hk, ← hl, ← _root_.zpow_add, ← _root_.zpow_add, add_comm]
  have hdim : Module.finrank ℂ δ = 1 :=
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative δ.ρ
  obtain ⟨Eδ : ℂ ≃ₗ[ℂ] δ⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hdim; let eδ := Eδ.symm
  obtain ⟨c, hc⟩ := typeBRankOne_endomorphism_scalar eδ (δ.ρ g)
  have hg2 : g^2 = (preimageCover C M₀).z := by
    apply Subtype.ext; change (rot α Real.pi : E)^2 = C.z
    have H := congrArg (fun x : K̃ ↦ (x : E)) ((hR.2.2.2.2.2 α).2.1.2.2.1 Real.pi Real.pi)
    rw [← two_mul] at H
    have Hsq : (rot α Real.pi : E)^2 = (rot α (2 * Real.pi) : E) := by
      simpa only [pow_two, Subgroup.coe_mul] using H.symm
    exact Hsq.trans hperiod
  have hsq : δ.ρ g * δ.ρ g = -1 := by rw [← map_mul, ← pow_two, hg2]; exact LinearMap.ext hgδ
  rw [hc] at hsq
  have hc2 : c^2 = -1 := by
    have H := congrArg (fun T : Module.End ℂ δ ↦ eδ (T (eδ.symm 1))) hsq
    simpa [Module.End.mul_apply, smul_smul, pow_two] using H
  have hfactor : (c - Complex.I) * (c + Complex.I) = 0 := by
    calc
      _ = c^2 - Complex.I^2 := by ring
      _ = 0 := by rw [hc2]; norm_num
  obtain ⟨m₀, hm₀, hphase⟩ : ∃ m₀ : ℤ, (m₀ = -1 ∨ m₀ = 1) ∧ typeBRankOnePhase m₀ Real.pi = c := by
    rcases mul_eq_zero.mp hfactor with H | H
    · refine ⟨-1, Or.inl rfl, ?_⟩
      rw [typeBRankOnePhase_minus_one_pi, sub_eq_zero.mp H]
    · refine ⟨1, Or.inr rfl, ?_⟩
      rw [typeBRankOnePhase_one_pi, eq_neg_of_add_eq_zero_left H]
  let χ := typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj α hperiod m₀
  let μ₀ : Representation ℂ K̃ δ := eδ.symm.conjRingEquiv.toMonoidHom.comp χ
  let T : Representation.Equiv μ₀ χ := Representation.Equiv.mk eδ (fun k ↦ by
    ext v; change eδ (eδ.symm (χ k (eδ v))) = χ k (eδ v)
    rw [eδ.apply_symm_apply])
  have hcartan : ∀ m v, eδ (δ.ρ m v) = χ (coveredCartanInclusion hR m) (eδ v) := by
    apply typeBRankOne_intertwines_of_generator g hgen δ.ρ
      (χ.comp (coveredCartanInclusion hR)) eδ.toLinearMap
    intro v; rw [hc]; change eδ (c • v) = _; rw [eδ.map_smul]
    change c • eδ v = χ (rot α Real.pi) (eδ v)
    rw [typeBRankOneOriginalCompactCharacter_rotation, hphase]
  have hres : μ₀.comp (coveredCartanInclusion hR) = δ.ρ := by
    ext m v; apply eδ.injective
    exact (IntertwiningMap.isIntertwining μ₀ χ T.toIntertwiningMap
      (coveredCartanInclusion hR m) v).trans (hcartan m v).symm
  have hmset : IsTypeBRankOnePetiteDoubledWeight m₀ := by
    rcases hm₀ with rfl | rfl <;> simp [IsTypeBRankOnePetiteDoubledWeight]
  obtain ⟨_, _, hsχ, _⟩ := typeBRankOneOriginalCompactCharacter_properties C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj α hperiod m₀ hmset
  have hbound : ‖(m₀ : ℂ) / 2‖ ≤ (1 : ℝ) / 2 := by
    rcases hm₀ with rfl | rfl <;> norm_num [norm_div, Complex.norm_intCast]
  have hhalfχ := typeBRankOneOriginalCompactCharacter_level C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj α hperiod m₀ hsχ (1 / 2) (by norm_num) hbound
  let hsμ := isSmoothFiniteRepresentation_of_representationEquiv hsχ T.symm
  letI : Representation.IsIrreducible (μ₀.comp (coveredCartanInclusion hR)) :=
    hres.symm ▸ inferInstance
  have hiμ : Representation.IsIrreducible μ₀ := by
      letI : Representation.IsIrreducible χ :=
        typeBRankOneCompactRepresentation_irreducible _ _ _ _ _ m₀
      exact irreducible_of_representationEquiv T
  have hgμ : (preimageCover C K₀).IsGenuine μ₀ := by
    intro v; have H := LinearMap.congr_fun (DFunLike.congr_fun hres (preimageCover C M₀).z) v
    exact H.trans (hgδ v)
  have hhalfμ := (hasRepresentationLevelAtMost_iff_of_equiv inferInstance inferInstance
    μ₀ χ hsμ hsχ T (compactRootVectors hR) (1 / 2)).mpr hhalfχ
  refine ⟨m₀, eδ, μ₀, hsμ, hm₀, hres, hiμ, hgμ, hhalfμ, ?_⟩
  intro t v; apply eδ.injective
  calc
    eδ (μ₀ (rot α t) v) = χ (rot α t) (eδ v) :=
      IntertwiningMap.isIntertwining μ₀ χ T.toIntertwiningMap (rot α t) v
    _ = typeBRankOnePhase m₀ t • eδ v :=
      typeBRankOneOriginalCompactCharacter_rotation C θ hs hi B a φ rot hR
        f hf hdf eB hp hproj α hperiod m₀ t (eδ v)
    _ = eδ (typeBRankOnePhase m₀ t • v) := (eδ.map_smul _ v).symm
include hf hdf in
/-- Both half-level signs give actual original genuine pseudospherical inducing characters. -/
theorem typeBRankOneOriginalHalfCharacter_inducing
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (m₀ : ℤ) (hm₀ : m₀ = -1 ∨ m₀ = 1) :
    let μ₀ := typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj α hperiod m₀
    IsPseudosphericalMType hR (μ₀.comp (coveredCartanInclusion hR)) ∧
      (preimageCover C M₀).IsGenuine (μ₀.comp (coveredCartanInclusion hR)) := by
  intro μ₀
  have hmset : IsTypeBRankOnePetiteDoubledWeight m₀ := by
    rcases hm₀ with rfl | rfl <;> simp [IsTypeBRankOnePetiteDoubledWeight]
  obtain ⟨hiμ, hgμ, hsμ, _⟩ :=
    typeBRankOneOriginalCompactCharacter_properties C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj α hperiod m₀ hmset
  letI : Representation.IsIrreducible μ₀ := hiμ
  have hbound : ‖(m₀ : ℂ) / 2‖ ≤ (1 : ℝ) / 2 := by
    rcases hm₀ with rfl | rfl <;> norm_num [norm_div, Complex.norm_intCast]
  have hhalf := typeBRankOneOriginalCompactCharacter_level C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj α hperiod m₀ hsμ (1 / 2) (by norm_num) hbound
  letI : LieAlgebra.HasCentralRadical ℝ 𝔤 :=
    LieAlgebra.hasCentralRadical_of_radical_le ℝ _ (by rw [LieAlgebra.radical_eq_bot]; exact bot_le)
  have hfour (β : a.root) : rot β (4 * Real.pi) = 1 :=
    ((hR.2.2.2.2.2 β).2.1).four_pi_of_integrates C hp K₀ hproj (f β) (hf β) (hdf β)
  refine ⟨isPseudosphericalMType_comp_coveredCartanInclusion hR hp hproj ha inferInstance
    hfour μ₀ hsμ hhalf, ?_⟩
  intro v; exact hgμ v
include hf hdf eB hp hproj hperiod in
/-- The complete original rank-one table, after the original nonlinear period and actual
root-reflection comparison have been constructed. Every multiplicity is the literal
contravariant original Cartan Hom, with the full quotient action of Definition 10.5. -/
theorem typeBRankOne_originalTable_of_quarterComparison
    (hAcomm : ∀ x y : A₀, Commute (x : G) (y : G))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (q : a.root → Ñ) (hq : ∀ β, (q β : E) = (rot β (Real.pi / 2) : E))
    (w : (Ñ ⧸ D̃) ≃* (IsKilling.rootSystem a).weylGroup)
    (hw : ∀ β, w (QuotientGroup.mk (q β)) =
      RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) β) :
    ∃ (sgn : (Ñ ⧸ D̃) →* ℂˣ) (χ : ℤ → Representation ℂ K̃ ℂ),
      (sgn (QuotientGroup.mk (q α)) : ℂ) = -1 ∧
      (∀ m t v, χ m (rot α t) v = typeBRankOnePhase m t • v) ∧
      (∀ m, IsTypeBRankOnePetiteDoubledWeight m →
        Representation.IsIrreducible (χ m) ∧ (preimageCover C K₀).IsGenuine (χ m) ∧
        ∃ hχ : IsSmoothFiniteRepresentation (I := IK) inferInstance (χ m),
          HasRepresentationLevelAtMost inferInstance (χ m) hχ (compactRootVectors hR) 2) ∧
      (∀ m₀ : ℤ, (m₀ = -1 ∨ m₀ = 1) →
        IsPseudosphericalMType hR ((χ m₀).comp (coveredCartanInclusion hR)) ∧
          (preimageCover C M₀).IsGenuine ((χ m₀).comp (coveredCartanInclusion hR))) ∧
      (∀ (τ : FDRep ℂ K̃) (hiτ : Representation.IsIrreducible τ.ρ)
        (hsτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ.ρ)
        (hgτ : (preimageCover C K₀).IsGenuine τ.ρ),
        HasRepresentationLevelAtMost inferInstance τ.ρ hsτ (compactRootVectors hR) 2 →
        ∃! m : ℤ, IsTypeBRankOnePetiteDoubledWeight m ∧ Nonempty (Representation.Equiv τ.ρ (χ m))) ∧
      ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
        (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
        ∃ (m₀ : ℤ) (eδ : δ ≃ₗ[ℂ] ℂ) (μ₀ : Representation ℂ K̃ δ)
          (hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀)
          (hδ : μ₀.comp (coveredCartanInclusion hR) = δ.ρ),
          (m₀ = -1 ∨ m₀ = 1) ∧ Representation.IsIrreducible μ₀ ∧ (preimageCover C K₀).IsGenuine μ₀ ∧
          HasRepresentationLevelAtMost inferInstance μ₀ hsμ (compactRootVectors hR) (1 / 2) ∧
          ∀ m, IsTypeBRankOnePetiteDoubledWeight m →
            ((∃ T : CompactMultiplicity (C.preimage A₀) K̃ δ.ρ (χ m), T ≠ 0) ↔
              ∃ k : ℤ, m - m₀ = 4 * k) ∧
            Module.finrank ℂ (CompactMultiplicity (C.preimage A₀) K̃ δ.ρ (χ m)) =
              (if ∃ k : ℤ, m - m₀ = 4 * k then 1 else 0) ∧
            ((∃ k : ℤ, m - m₀ = 4 * k) → Nonempty (Representation.Equiv
                (compactMultiplicityRepresentation («μ» := χ m) hδ)
                (scalarCharacterTwist (if m = m₀ then 1 else sgn)
                  (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)))) := by
  classical
  obtain ⟨hQ2, hQne, hQgen⟩ := typeBRankOne_originalWeyl_quarter_data C θ hs hi B a φ rot hR
    f hf hdf eB hproj hAcomm α q hq w hw
  let sgn := typeBRankOneWeylSign (QuotientGroup.mk (q α)) hQ2 hQne hQgen
  let χ := typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
    f hf hdf eB hp hproj α hperiod
  have hsgn : (sgn (QuotientGroup.mk (q α)) : ℂ) = -1 :=
    typeBRankOneWeylSign_quarter _ hQ2 hQne hQgen
  have hχ (m : ℤ) (t : ℝ) (v : ℂ) : χ m (rot α t) v = typeBRankOnePhase m t • v :=
    typeBRankOneOriginalCompactCharacter_rotation C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj α hperiod m t v
  refine ⟨sgn, χ, hsgn, hχ, ?_, ?_, ?_, ?_⟩
  · intro m hm
    exact typeBRankOneOriginalCompactCharacter_properties C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj α hperiod m hm
  · intro m₀ hm₀
    exact typeBRankOneOriginalHalfCharacter_inducing C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj α hperiod ha m₀ hm₀
  · intro τ hiτ hsτ hgτ hτ; letI : Representation.IsIrreducible τ.ρ := hiτ
    exact existsUnique_typeBRankOneOriginalCompactCharacter C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj α hperiod inferInstance τ.ρ hsτ hgτ hτ
  · intro δ hps hgδ; letI : Representation.IsIrreducible δ.ρ := hps.1
    obtain ⟨m₀, eδ, μ₀, hsμ, hm₀, hδ, hiμ, hgμ, hhalfμ, hμ⟩ :=
      exists_typeBRankOneOriginalInducingCharacter C θ hs hi B a φ rot hR
        f hf hdf eB hp hproj α hperiod hAcomm δ hgδ
    obtain ⟨_, hgen⟩ := typeBRankOne_original_cartan_cyclic C θ hs hi B a φ rot hR
      f hf hdf eB hp hproj hAcomm α
    have hqin : Subgroup.inclusion (inf_le_left : Ñ ≤ K̃) (q α) = rot α (Real.pi / 2) :=
      Subtype.ext (hq α)
    have hqinv : Subgroup.inclusion (inf_le_left : Ñ ≤ K̃) (q α)⁻¹ = rot α (-Real.pi / 2) := by
      have H : rot α (-Real.pi / 2) = (rot α (Real.pi / 2))⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← (hR.2.2.2.2.2 α).2.1.2.2.1, neg_div, neg_add_cancel, (hR.2.2.2.2.2 α).2.1.2.1]
      rw [map_inv, hqin, H]
    refine ⟨m₀, eδ, μ₀, hsμ, hδ, hm₀, hiμ, hgμ, hhalfμ, ?_⟩
    intro m hm
    refine ⟨?_, ?_, ?_⟩
    · exact typeBRankOne_original_occurrence_iff (C.preimage A₀) K̃ δ.ρ (χ m) μ₀ hδ
        (rot α) m m₀ (hχ m) hμ (prescribedRootElements hR α) rfl hgen
        (LinearEquiv.refl ℂ ℂ) eδ
    · exact typeBRankOne_original_multiplicity_finrank (C.preimage A₀) K̃ δ.ρ (χ m) μ₀ hδ
        (rot α) m m₀ (hχ m) hμ (prescribedRootElements hR α) rfl hgen
        (LinearEquiv.refl ℂ ℂ) eδ
    · intro hc
      exact ⟨typeBRankOne_originalWeylMultiplicityEquiv (C.preimage A₀) K̃ δ.ρ (χ m) μ₀ hδ
        (rot α) m m₀ (hχ m) hμ (prescribedRootElements hR α) rfl hgen
        (LinearEquiv.refl ℂ ℂ) eδ (q α) hqin hqinv hQgen sgn hsgn hm hm₀ hc⟩
end OriginalCompactClassification
end OriginalRankOneGeometry
end Langlands.RealCoveringGroups
