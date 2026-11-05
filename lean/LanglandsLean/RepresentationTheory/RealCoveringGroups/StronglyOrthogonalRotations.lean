import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationProductPeriods
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleRootNormalization
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import TauCeti.Algebra.Lie.Sl2.Basic

/-! # Commutation of normalized rotations for strongly orthogonal roots -/

noncomputable section

open scoped ContDiff Manifold
open LieAlgebra LieModule

/-- Two roots are strongly orthogonal if they are distinct and nonopposite and
neither their sum nor their difference is a root.

Blueprint: unitary_shimura.strongly_orthogonal_rotations
-/
def RootPairing.IsStronglyOrthogonal {ι R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (i j : ι) : Prop :=
  i ≠ j ∧ P.root i ≠ -P.root j ∧
    P.root i + P.root j ∉ Set.range P.root ∧ P.root i - P.root j ∉ Set.range P.root

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] in
/-- A nonzero Lie homomorphism from the real trace-zero two-by-two matrices is injective.

Blueprint: unitary_shimura.strongly_orthogonal_rotations
-/
theorem sl2Hom_injective_of_ne_zero (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : φ ≠ 0) : Function.Injective φ := by
  let b := TauCeti.slFinTwoBasis ℝ
  have hvalues : φ ∘ b = ![φ sl2E, φ sl2F, φ sl2H] := by
    funext i
    fin_cases i <;> simp [b, sl2E, sl2F, sl2H, Function.comp_apply]
  have hb : LinearIndependent ℝ (φ ∘ b) := by
    rw [hvalues]
    exact TauCeti.linearIndependent_isSl2Triple (sl2Hom_imageTriple φ hφ)
  have he : b.constr ℝ (φ ∘ b) = φ.toLinearMap :=
    b.ext fun i ↦ by simp [Function.comp_apply]
  have hi := b.injective_constr_of_linearIndependent (R₂ := ℝ) hb
  rw [he] at hi
  exact hi

section LieAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
  [FiniteDimensional ℝ L] [IsKilling ℝ L]
  (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

private theorem lie_eq_zero_of_root_sum_absent (l m : a →ₗ[ℝ] ℝ)
    (hne : l + m ≠ 0) (hn : l + m ∉ Set.range (IsKilling.rootSystem a).root)
    {x y : L} (hx : x ∈ rootSpace a (l : a → ℝ)) (hy : y ∈ rootSpace a (m : a → ℝ)) :
    ⁅x, y⁆ = 0 := by
  by_contra hxy
  have hmem : ⁅x, y⁆ ∈ rootSpace a ((l + m : a →ₗ[ℝ] ℝ) : a → ℝ) :=
    lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
  have hW : rootSpace a ((l + m : a →ₗ[ℝ] ℝ) : a → ℝ) ≠ ⊥ := by
    intro h
    apply hxy
    simpa [h] using hmem
  let χ : Weight ℝ a L := ⟨(l + m : a →ₗ[ℝ] ℝ), hW⟩
  have hχ : χ.IsNonZero := by
    intro hz
    apply hne
    ext z
    exact congrFun hz z
  refine hn ⟨⟨χ, ?_⟩, ?_⟩
  · simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and] using hχ
  · ext z
    rfl

/-- For a strongly orthogonal pair, the two opposite root spaces for
one root commute with both opposite root spaces for the other.

Blueprint: unitary_shimura.strongly_orthogonal_rotations
-/
theorem lie_eq_zero_of_stronglyOrthogonal_rootSpaces
    (α β : a.root) (hαβ : (IsKilling.rootSystem a).IsStronglyOrthogonal α β)
    {X Y U V : L}
    (hX : X ∈ rootSpace a (α.1 : a → ℝ)) (hY : Y ∈ rootSpace a (-(α.1 : a → ℝ)))
    (hU : U ∈ rootSpace a (β.1 : a → ℝ)) (hV : V ∈ rootSpace a (-(β.1 : a → ℝ))) :
    ⁅X, U⁆ = 0 ∧ ⁅X, V⁆ = 0 ∧ ⁅Y, U⁆ = 0 ∧ ⁅Y, V⁆ = 0 := by
  let P := IsKilling.rootSystem a
  let l := P.root α
  let m := P.root β
  obtain ⟨hne, hnopp, hadd, hsub⟩ := hαβ
  have hsum₀ : l + m ≠ 0 := fun h ↦ hnopp (eq_neg_of_add_eq_zero_left h)
  have hsub₀ : l - m ≠ 0 := sub_ne_zero.mpr (P.root.injective.ne hne)
  have hnegsum : -l + -m = -(l + m) := by abel
  have hnegsub : -l + m = -(l - m) := by abel
  exact ⟨lie_eq_zero_of_root_sum_absent a l m hsum₀ hadd hX hU,
    lie_eq_zero_of_root_sum_absent a l (-m)
      (by simpa only [← sub_eq_add_neg] using hsub₀)
      (by simpa only [← sub_eq_add_neg] using hsub) hX hV,
    lie_eq_zero_of_root_sum_absent a (-l) m
      (by rwa [hnegsub, neg_ne_zero])
      (by rwa [hnegsub, P.neg_mem_range_root_iff]) hY hU,
    lie_eq_zero_of_root_sum_absent a (-l) (-m)
      (by rwa [hnegsum, neg_ne_zero])
      (by rwa [hnegsum, P.neg_mem_range_root_iff]) hY hV⟩

/-- For strongly orthogonal roots, a normalized compact generator commutes
with the other compact generator and with the other diagonal generator.

Blueprint: unitary_shimura.strongly_orthogonal_rotations
-/
theorem normalizedRootGenerator_lie_eq_zero_of_stronglyOrthogonal
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (α β : a.root) (hαβ : (IsKilling.rootSystem a).IsStronglyOrthogonal α β)
    (φ ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (hψ : ψ ≠ 0)
    (heφ : φ sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (heψ : ψ sl2E ∈ weightSpace L (β.1 : a → ℝ))
    (hτφ : ∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X))
    (hτψ : ∀ X, ψ (sl2NegativeTranspose X) = ϑ (ψ X)) :
    ⁅normalizedRootGenerator φ, normalizedRootGenerator ψ⁆ = 0 ∧
      ⁅normalizedRootGenerator φ, ψ sl2H⁆ = 0 := by
  let P := IsKilling.rootSystem a
  let l := P.root α
  let m := P.root β
  have hEφ : φ sl2E ∈ rootSpace a (l : a → ℝ) := weightSpace_le_genWeightSpace L _ heφ
  have hEψ : ψ sl2E ∈ rootSpace a (m : a → ℝ) := weightSpace_le_genWeightSpace L _ heψ
  have hFφ : φ sl2F ∈ rootSpace a ((-l : a →ₗ[ℝ] ℝ) : a → ℝ) :=
    cartan_root_hom_F_mem_rootSpace a ϑ ha α φ heφ hτφ
  have hFψ : ψ sl2F ∈ rootSpace a ((-m : a →ₗ[ℝ] ℝ) : a → ℝ) :=
    cartan_root_hom_F_mem_rootSpace a ϑ ha β ψ heψ hτψ
  obtain ⟨hEE, hEF, hFE, hFF⟩ :=
    lie_eq_zero_of_stronglyOrthogonal_rootSpaces a α β hαβ hEφ hFφ hEψ hFψ
  refine ⟨?_, ?_⟩
  · simp only [normalizedRootGenerator_eq, sub_lie, lie_sub, hEE, hEF, hFE, hFF, sub_self]
  · let h := IsKilling.coroot β.1
    obtain ⟨hne, hnopp, hadd, hsub⟩ := hαβ
    have hp : l h = 0 := P.pairing_eq_zero_of_add_notMem_of_sub_notMem hne hnopp hadd hsub
    have hEh := (Langlands.RootData.mem_lieRootSpace_iff a _ _).mp hEφ h
    have hFh := (Langlands.RootData.mem_lieRootSpace_iff a _ _).mp hFφ h
    have hzE : ⁅(h : L), φ sl2E⁆ = 0 := by simpa only [hp, zero_smul] using hEh
    have hzF : ⁅(h : L), φ sl2F⁆ = 0 := by
      simpa only [LinearMap.neg_apply, hp, neg_zero, zero_smul] using hFh
    rw [cartan_root_hom_H_eq_coroot a ϑ ha β ψ hψ heψ hτψ, ← lie_skew,
      normalizedRootGenerator_eq, lie_sub]
    change -(⁅(h : L), φ sl2E⁆ - ⁅(h : L), φ sl2F⁆) = 0
    rw [hzE, hzF, sub_self, neg_zero]

end LieAlgebra

local notation "S" => RealCoveringGroup.RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {EG HG G E : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B M : Subgroup G}
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}

local notation "K̃[" c "," t "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)

variable {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]] [CompactSpace K̃[C, θ]]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance stronglyOrthogonalMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance stronglyOrthogonalAmbientFinite : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

/-- A rank-one homomorphism maps the positive diagonal curve to the
exponential of the normalized diagonal generator.

Blueprint: unitary_shimura.strongly_orthogonal_rotations
-/
theorem map_sl2Diagonal_eq_lieGroupExp (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆
    GroupLieAlgebra IG G) (f : S →* G) (hf : ContMDiff IS IG ∞ f)
    (hdf : ∀ X : GroupLieAlgebra IS S, mfderiv IS IG f 1 X = φ (sl2TangentLieEquiv X))
    (t : ℝ) : f (sl2Diagonal t) = lieGroupExp (t • φ sl2H) := by
  have hd : (mfderiv IR IS sl2Diagonal 0 1 : GroupLieAlgebra IS S) =
      sl2TangentLieEquiv.symm sl2H := by
    apply sl2TangentLieEquiv.injective
    exact sl2TangentLinearEquiv_diagonal_generator.trans
      (sl2TangentLieEquiv.apply_symm_apply sl2H).symm
  calc
    f (sl2Diagonal t) =
        f (lieGroupExp (I := IS) (t • mfderiv IR IS sl2Diagonal 0 (1 : ℝ))) :=
      congrArg f (oneParameter_eq_lieGroupExp contMDiff_sl2Diagonal sl2Diagonal_zero
        sl2Diagonal_parameter_add t)
    _ = f (lieGroupExp (I := IS) (t • sl2TangentLieEquiv.symm sl2H)) :=
      congrArg (fun X : GroupLieAlgebra IS S ↦ f (lieGroupExp (I := IS) (t • X))) hd
    _ = _ := by
      rw [lieGroupExp_naturality f hf, map_smul, hdf, sl2TangentLieEquiv.apply_symm_apply]
      rfl

set_option maxHeartbeats 800000 in
/-- The lifted rotations of strongly orthogonal roots commute. The projected
rotation of either root commutes with the positive diagonal curve of the other.

Blueprint: unitary_shimura.strongly_orthogonal_rotations
-/
theorem normalizedRootRotations_commute_of_stronglyOrthogonal
    [IsKilling ℝ (GroupLieAlgebra IG G)]
    {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
    {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
    {γ : a.root → ℝ → K̃[C, θ]}
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
      C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
    (f : a.root → S →* G) (hf : ∀ α, ContMDiff IS IG ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra IS S),
      mfderiv IS IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (hp : IsCoveringMap (C.proj : E → G))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    {α β : a.root} (hαβ : (IsKilling.rootSystem a).IsStronglyOrthogonal α β) :
    (∀ s t, Commute (γ α s) (γ β t)) ∧
      (∀ s t, Commute (f α (sl2Rotation s)) (f β (sl2Diagonal t))) := by
  have hφ i := (hR.2.2.2.2.2 i).1
  have hγ i := (hR.2.2.2.2.2 i).2.1
  obtain ⟨hZZ, hZH⟩ := normalizedRootGenerator_lie_eq_zero_of_stronglyOrthogonal
    a _ ha α β hαβ (φ α) (φ β) (hφ β).2.1
    (hφ α).2.2.2.1 (hφ β).2.2.2.1 (hφ α).2.2.2.2.2 (hφ β).2.2.2.2.2
  have hrot i t := map_sl2Rotation_eq_lieGroupExp_normalizedRootGenerator
    (φ i) (f i) (hf i) (hdf i) t
  have hproj i t : C.proj (γ i t : E) = f i (sl2Rotation t) :=
    congrFun ((hγ i).project_eq_map_sl2Rotation (hφ i).1 (f i) (hf i) (hdf i)) t
  refine ⟨?_, ?_⟩
  · intro s t
    have hbase (u : ℝ) : Commute (C.proj (γ α s : E)) (C.proj (γ β u : E)) := by
      rw [hproj, hproj, hrot, hrot]
      apply commute_lieGroupExp_of_lie_eq_zero_of_faithful ρ hρ hρi
      rw [smul_lie, lie_smul, hZZ, smul_zero, smul_zero]
    let g : E := γ α s
    let v (u : ℝ) : E := γ β u
    have hv : Continuous v := continuous_subtype_val.comp (hγ β).1.continuous
    have hc : Continuous (fun u ↦ g * v u * g⁻¹) :=
      (continuous_const.mul hv).mul continuous_const
    have hpcomp : (C.proj : E → G) ∘ (fun u ↦ g * v u * g⁻¹) = (C.proj : E → G) ∘ v := by
      funext u
      change C.proj (g * v u * g⁻¹) = C.proj (v u)
      rw [map_mul, map_mul, map_inv, (hbase u).eq, mul_inv_cancel_right]
    have he := hp.eq_of_comp_eq hc hv (a := (0 : ℝ)) hpcomp (by simp [v, (hγ β).2.1])
    exact Subtype.ext (mul_inv_eq_iff_eq_mul.mp (congrFun he t))
  · intro s t
    rw [hrot, map_sl2Diagonal_eq_lieGroupExp (φ β) (f β) (hf β) (hdf β)]
    apply commute_lieGroupExp_of_lie_eq_zero_of_faithful ρ hρ hρi
    rw [smul_lie, lie_smul, hZH, smul_zero, smul_zero]

end Langlands.RealCoveringGroups
