import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealCompactRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactImaginaryRootReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NoncompactCorootDifference

/-!
# Original compact root reflections in an ideal

Home node: unitary_shimura.original_ideal_compact_root_reflection.
The compact exponentials are supplied by the original differential range.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance originalIdealCompactRootReflectionRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

section ComplexReflection
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
private theorem compact_ideal_root_adjoint_on_cartan
    [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra] (β : b.root)
    (E F : L) (ht : IsSl2Triple ((IsKilling.coroot β.1 : b) : L) E F)
    (he : E ∈ rootSpace b (β.1 : b → ℂ))
    (hf : F ∈ rootSpace b (-(β.1 : b → ℂ))) :
    let U := (2⁻¹ : ℂ) • (E - F)
    ∀ h : b,
      ⁅U, ⁅U, (h : L)⁆⁆ = (-(2⁻¹ : ℂ) * β.1 h) •
        ((IsKilling.coroot β.1 : b) : L) ∧
      ⁅U, ⁅U, ⁅U, (h : L)⁆⁆⁆ = -⁅U, (h : L)⁆ := by
  intro U h
  let H : L := ((IsKilling.coroot β.1 : b) : L)
  let Y := E - F
  have hHE : ⁅H, E⁆ = (2 : ℂ) • E := ht.lie_h_e_smul ℂ
  have hHF : ⁅H, F⁆ = -((2 : ℂ) • F) := ht.lie_lie_smul_f ℂ
  have hhE : ⁅(h : L), E⁆ = β.1 h • E :=
    IsKilling.lie_eq_smul_of_mem_rootSpace he h
  have hhF : ⁅(h : L), F⁆ = -(β.1 h) • F := by
    simpa only [Pi.neg_apply, LieSubalgebra.coe_bracket_of_module] using
      IsKilling.lie_eq_smul_of_mem_rootSpace hf h
  have hYH : ⁅Y, H⁆ = (-2 : ℂ) • (E + F) := by
    dsimp only [Y]
    rw [sub_lie, ← lie_skew E H, ← lie_skew F H, hHE, hHF]
    module
  have hYsum : ⁅Y, E + F⁆ = (2 : ℂ) • H := by
    dsimp only [Y]
    rw [lie_add, sub_lie, sub_lie, lie_self, lie_self, ht.lie_e_f,
      ← lie_skew F E, ht.lie_e_f]
    module
  have hYh : ⁅Y, (h : L)⁆ = -(β.1 h) • (E + F) := by
    dsimp only [Y]
    rw [sub_lie, ← lie_skew E (h : L), ← lie_skew F (h : L), hhE, hhF]
    module
  have hYYh : ⁅Y, ⁅Y, (h : L)⁆⁆ = (-(2 : ℂ) * β.1 h) • H := by
    rw [hYh, lie_smul, hYsum, smul_smul]
    module
  have hYYYh : ⁅Y, ⁅Y, ⁅Y, (h : L)⁆⁆⁆ = (-4 : ℂ) • ⁅Y, (h : L)⁆ := by
    rw [hYYh, lie_smul, hYH, hYh, smul_smul, smul_smul]
    module
  constructor
  · change ⁅(2⁻¹ : ℂ) • Y, ⁅(2⁻¹ : ℂ) • Y, (h : L)⁆⁆ = _
    rw [smul_lie, smul_lie, lie_smul, hYYh]
    module
  · change ⁅(2⁻¹ : ℂ) • Y, ⁅(2⁻¹ : ℂ) • Y, ⁅(2⁻¹ : ℂ) • Y, (h : L)⁆⁆⁆ = _
    rw [smul_lie, smul_lie, lie_smul, smul_lie, lie_smul, lie_smul, hYYYh]
    module

end ComplexReflection

variable {EG HG G EK HK K A : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  [T2Space K] [CompactSpace K] [ConnectedSpace K]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

local notation "L" => GroupLieAlgebra IG G

local instance originalIdealCompactRootReflectionTargetFinite : FiniteDimensional ℝ L := by
  change FiniteDimensional ℝ EG
  infer_instance

variable (p : K →* G) (hp : ContMDiff IK IG ∞ p)
  (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
  (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
  (hpf : ∀ k, θ (p k) = p k)
  (hrange : LinearMap.range (LieGroups.homLieHom p hp).toLinearMap =
    (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule)
  (Q : LieIdeal ℝ (GroupLieAlgebra IG G)) [IsKilling ℝ Q] [LieAlgebra.IsSemisimple ℝ Q]
  (θQ : Q ≃ₗ⁅ℝ⁆ Q) (hCartan : IsCartanInvolution θQ)
  (hθincl : ∀ X : Q, (θQ X : GroupLieAlgebra IG G) =
    mulAutDifferential θ hs hi (X : GroupLieAlgebra IG G))
  (b : LieSubalgebra ℝ Q) [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
  [IsKilling ℂ (ℂ ⊗[ℝ] Q)]

set_option maxHeartbeats 1500000 in
include hp hρ hρi hs hi hpf hrange hCartan hθincl in
/-- The original compact source realizes a compact imaginary root reflection
on every canonical coroot in the original ideal.

Blueprint: unitary_shimura.original_ideal_compact_root_reflection
-/
theorem exists_compact_ideal_conjugates_coroots_of_compact_reflection
    (β : (complexifiedLieSubalgebra b).root)
    (hComp : ∀ Z ∈ rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ),
      complexificationLieEquiv θQ Z = Z) :
    ∃ (k : K) (d : Q ≃ₗ⁅ℝ⁆ Q),
      (∀ X : Q, (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L)) ∧
      ∀ γ : (complexifiedLieSubalgebra b).root,
        complexificationLieEquiv d
            ((IsKilling.coroot γ.1 : complexifiedLieSubalgebra b) : ℂ ⊗[ℝ] Q) =
          ((IsKilling.coroot
            (((IsKilling.rootSystem (complexifiedLieSubalgebra b)).reflectionPerm β γ).1) :
              complexifiedLieSubalgebra b) : ℂ ⊗[ℝ] Q) := by
  classical
  let bC := complexifiedLieSubalgebra b
  let QC := ℂ ⊗[ℝ] Q
  obtain ⟨U, V, Z, hu, hv, hcor, ht, he, hf⟩ :=
    exists_normalized_compact_conjugate_root_triple b β θQ hCartan hComp
  let Ec : QC := (1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] V
  let Fc : QC := -((1 : ℂ) ⊗ₜ[ℝ] U) + Complex.I ⊗ₜ[ℝ] V
  let H : QC := ((IsKilling.coroot β.1 : bC) : QC)
  have htH : IsSl2Triple H Ec Fc := by
    dsimp only [H]
    rw [hcor]
    exact ht
  have hU : (2⁻¹ : ℂ) • (Ec - Fc) = (1 : ℂ) ⊗ₜ[ℝ] U := by
    dsimp only [Ec, Fc]
    module
  obtain ⟨k, d, hd, _, hrot⟩ := exists_compact_ideal_adjoint_of_cubic
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hθincl U hu Real.pi
  let dC := complexificationLieEquiv d
  let T : bC →ₗ[ℂ] QC :=
    (dC.toLinearEquiv.toLinearMap.comp bC.incl.toLinearMap) - bC.incl.toLinearMap +
      (β.1 : bC →ₗ[ℂ] ℂ).smulRight H
  have hT : T = 0 := by
    apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul b T
    intro X hX
    let XC : bC := ⟨(1 : ℂ) ⊗ₜ[ℝ] (X : Q), hX⟩
    obtain ⟨h2, h3⟩ := compact_ideal_root_adjoint_on_cartan bC β Ec Fc htH he hf XC
    rw [hU] at h2 h3
    have hCube : ⁅U, ⁅U, ⁅U, (X : Q)⁆⁆⁆ = -⁅U, (X : Q)⁆ := by
      simpa [XC, LieAlgebra.ExtendScalars.bracket_tmul, complexificationPart_tmul] using
        congrArg (complexificationPart Complex.reLm) h3
    have hExp : dC (XC : QC) = (XC : QC) +
        (2 : ℂ) • ⁅(1 : ℂ) ⊗ₜ[ℝ] U, ⁅(1 : ℂ) ⊗ₜ[ℝ] U, (XC : QC)⁆⁆ := by
      rw [show (XC : QC) = (1 : ℂ) ⊗ₜ[ℝ] (X : Q) from rfl,
        complexificationLieEquiv_tmul, hrot (X : Q) hCube]
      norm_num [LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.tmul_add,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
    change dC (XC : QC) - (XC : QC) + β.1 XC • H = 0
    rw [hExp, h2]
    module
  have hreflection (X : bC) : dC (X : QC) = (X : QC) - β.1 X • H := by
    have hz : T X = 0 := by rw [hT]; rfl
    change dC (X : QC) - (X : QC) + β.1 X • H = 0 at hz
    apply eq_of_sub_eq_zero
    calc
      dC (X : QC) - ((X : QC) - β.1 X • H) =
          dC (X : QC) - (X : QC) + β.1 X • H := by abel
      _ = 0 := hz
  refine ⟨k, d, hd, ?_⟩
  intro γ
  rw [hreflection]
  change _ = (((IsKilling.rootSystem bC).coroot
    ((IsKilling.rootSystem bC).reflectionPerm β γ) : bC) : QC)
  rw [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_coroot]
  rfl

set_option maxHeartbeats 800000 in
include hp hρ hρi hs hi hpf hrange hCartan hθincl in
/-- The original compact source conjugates noncompact coroots whose root
difference has Cartan integers two and one.

Blueprint: unitary_shimura.original_ideal_compact_root_reflection
-/
theorem exists_compact_ideal_conjugates_noncompact_coroots_of_difference
    (hfixed : ∀ X : complexifiedLieSubalgebra b,
      complexificationLieEquiv θQ (X : ℂ ⊗[ℝ] Q) = X)
    (β γ δ : (complexifiedLieSubalgebra b).root)
    (hdiff : (δ.1 : complexifiedLieSubalgebra b →ₗ[ℂ] ℂ) =
      (β.1 : _ →ₗ[ℂ] ℂ) - (γ.1 : _ →ₗ[ℂ] ℂ))
    (hδβ : δ.1 (IsKilling.coroot β.1) = 2)
    (hβδ : β.1 (IsKilling.coroot δ.1) = 1)
    (hβ : ∀ X ∈ rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ),
      complexificationLieEquiv θQ X = -X)
    (hγ : ∀ X ∈ rootSpace (complexifiedLieSubalgebra b) (γ.1 : _ → ℂ),
      complexificationLieEquiv θQ X = -X) :
    ∃ (k : K) (d : Q ≃ₗ⁅ℝ⁆ Q),
      (∀ X : Q, (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L)) ∧
      complexificationLieEquiv d
          ((IsKilling.coroot β.1 : complexifiedLieSubalgebra b) : ℂ ⊗[ℝ] Q) =
        ((IsKilling.coroot γ.1 : complexifiedLieSubalgebra b) : ℂ ⊗[ℝ] Q) := by
  let bC := complexifiedLieSubalgebra b
  let P := IsKilling.rootSystem bC
  let Θ := complexificationLieEquiv θQ
  have hInv : Function.Involutive Θ := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp [Θ]
    | tmul c X => rw [complexificationLieEquiv_tmul, complexificationLieEquiv_tmul, hCartan.1]
    | add X Y hX hY => simp only [map_add, hX, hY]
  let γneg := P.reflectionPerm γ γ
  have hneg : (γneg.1 : bC →ₗ[ℂ] ℂ) = -(γ.1 : bC →ₗ[ℂ] ℂ) := by
    change P.root (P.reflectionPerm γ γ) = -P.root γ
    rw [P.root_reflectionPerm, P.reflection_apply_self]
  have hγneg : ∀ X ∈ rootSpace bC (γneg.1 : bC → ℂ), Θ X = -X := by
    intro X hX
    have hmem : X ∈ rootSpace bC (-(γ.1 : bC → ℂ)) := by
      simpa only [show (γneg.1 : bC → ℂ) = -(γ.1 : bC → ℂ) from
        congrArg DFunLike.coe hneg] using hX
    exact opposite_root_is_noncompact_of_imaginary_noncompact bC γ Θ hInv
      (fun X ↦ ⟨X, hfixed X, rfl⟩) hγ X hmem
  have hsum : (δ.1 : bC →ₗ[ℂ] ℂ) =
      (β.1 : bC →ₗ[ℂ] ℂ) + (γneg.1 : bC →ₗ[ℂ] ℂ) := by
    rw [hneg, hdiff, sub_eq_add_neg]
  have hComp := compact_root_of_sum_of_noncompact_roots bC Θ hInv hfixed
    β γneg δ hsum hδβ hβ hγneg
  have hrefl : P.reflectionPerm δ β = γ := by
    apply P.root.injective
    rw [P.root_reflectionPerm, P.reflection_apply_root]
    change (β.1 : bC →ₗ[ℂ] ℂ) - β.1 (IsKilling.coroot δ.1) •
      (δ.1 : bC →ₗ[ℂ] ℂ) = (γ.1 : bC →ₗ[ℂ] ℂ)
    rw [hβδ, one_smul, hdiff]
    abel
  obtain ⟨k, d, hd, hAd⟩ := exists_compact_ideal_conjugates_coroots_of_compact_reflection
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hCartan hθincl b δ hComp
  have hrefl' : (IsKilling.rootSystem (complexifiedLieSubalgebra b)).reflectionPerm δ β = γ :=
    hrefl
  exact ⟨k, d, hd, by simpa only [hrefl'] using hAd β⟩

end Langlands.RealCoveringGroups

