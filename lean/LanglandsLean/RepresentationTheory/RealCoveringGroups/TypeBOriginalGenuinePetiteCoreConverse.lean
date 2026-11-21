import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalEvenSpinVolumeComparisons
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalOddSpinNormalizerMultiplicities
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalNormalizedProductConverse
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalExteriorConverseBounds

noncomputable section

open Matrix Module Set Representation RealCoveringGroup LieAlgebra LieModule
open LieAlgebra.Orthogonal Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator BigOperators

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 25

attribute [local instance] tensorAddCommGroup directSumTensorAddCommGroup
  LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan
open scoped SpecialOrthogonalCayley

attribute [local instance] originalGenuineConverseRealModule originalGenuineConverseScalarTower
  originalGenuineConverseTensorGroup originalEvenExteriorFinite

open DoubleCoverDifference

section RightSpinBounds

variable {n : ℕ}

variable {R V : Type*}

variable [Group R]

variable [TopologicalSpace R]

variable [IsTopologicalGroup R]

variable [ConnectedSpace R]

variable [T2Space R]

variable [AddCommGroup V]

variable [Module ℂ V]

variable [FiniteDimensional ℂ V]

local notation "J" => Fin (n + 1)
local notation "Qr" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
local notation "Qc" => QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ ((-1 : ℝ) : ℂ))
local notation "b" => Pi.basisFun ℂ J
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "Sr" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Ir" => 𝓘(ℝ, ↥Sr)

private theorem originalConverseNegativeComplex_ortho (i j : J) (hij : i ≠ j) :
    (Qc).IsOrtho (b i) (b j) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using negativeComplexCoordinate_ortho i j hij

variable [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

variable [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

variable (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)

variable (hpR : IsCoveringMap (CR.proj : R → _))

variable (ER : R ≃ₜ* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))

variable (hzER : (ER CR.z : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)

variable (hxER : ∀ g, (CR.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER g) : Module.End ℝ ((Fin (n + 1)) → ℝ)))

include hzER hxER in
set_option backward.isDefEq.respectTransparency false in
/-- Every actual right spin row is genuine and irreducible, smooth, and of
plane level at most one half, on its given carrier. -/
theorem typeBOriginalRightSpinRow_converse_properties
    (σ : Representation ℂ R V) (hrow : HasTypeBOriginalRightSpinRow ER.toMulEquiv σ) :
    IsIrreducible σ ∧ CR.IsGenuine σ ∧ HasTypeBRightCompactPlaneLevel CR hpR σ (1 / 2) := by
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  have transfer {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (τ : Representation ℂ R W) [IsIrreducible τ] (A : Representation.Equiv σ τ)
      (hg : CR.IsGenuine τ) (hhalf : HasTypeBRightCompactPlaneLevel CR hpR τ (1 / 2)) :
      IsIrreducible σ ∧ CR.IsGenuine σ ∧ HasTypeBRightCompactPlaneLevel CR hpR σ (1 / 2) := by
    obtain ⟨hs, hb⟩ := hhalf
    let hσ := isSmoothFiniteRepresentation_of_representationEquiv hs A.symm
    have hgσ : CR.IsGenuine σ := by
      intro v
      apply A.injective
      change A (σ CR.z v) = A (-v)
      have h := LinearMap.congr_fun (A.toIntertwiningMap.isIntertwining' CR.z) v
      change A (σ CR.z v) = τ CR.z (A v) at h
      exact h.trans ((hg (A v)).trans (map_neg A.toLinearEquiv v).symm)
    exact ⟨irreducible_of_representationEquiv A, hgσ, hσ,
      (hasRepresentationLevelAtMost_iff_of_equiv _ _ _ _ hσ hs A _ (1 / 2)).mpr hb⟩
  rcases Nat.even_or_odd (n + 1) with he | ho
  · have he' : Even (Fintype.card J) := by simpa using he
    obtain ⟨ε, hε, ⟨A⟩⟩ := hrow.2 he'
    obtain ⟨hiΓ, hg, hi, hhalf⟩ :=
      typeBRightEvenCompactHalfSpin_properties CR hpR ER hzER hxER he' ε hε
    letI : IsIrreducible (typeBRightEvenCompactHalfSpin ER.toMulEquiv he' ε) := hi
    exact transfer (typeBRightEvenCompactHalfSpin ER.toMulEquiv he' ε) A hg hhalf
  · have ho' : Odd (Fintype.card J) := by simpa using ho
    obtain ⟨A⟩ := hrow.1 ho'
    let F := typeBRightOddCliffordExteriorEquiv («J» := J) ho'
    let τ := F.toAlgHom.toMonoidHom.comp (typeBRightComplexCliffordHom ER.toMulEquiv)
    obtain ⟨hiΓ, hgΓ⟩ := typeBRightCartan_irreducible_genuine_of_clifford
      CR ER.toMulEquiv hxER originalConverseNegativeComplex_ortho hzER F.toAlgHom F.surjective
    letI : IsIrreducible (τ.comp
        (CR.preimage (diagonalSignsToSpecialOrthogonal («ι» := J)).range).subtype) := hiΓ
    letI : IsIrreducible τ := by
      let j := (CR.preimage (diagonalSignsToSpecialOrthogonal («ι» := J)).range).subtype
      letI : Nontrivial (Subrepresentation τ) := ⟨⟨⊥, ⊤, fun h ↦
        bot_ne_top (α := Subrepresentation (τ.comp j))
          (Subrepresentation.toSubmodule_injective
            (congrArg (fun P : Subrepresentation τ ↦ P.toSubmodule) h))⟩⟩
      constructor
      intro P
      let P' : Subrepresentation (τ.comp j) :=
        ⟨P.toSubmodule, fun m ↦ P.apply_mem_toSubmodule (j m)⟩
      rcases eq_bot_or_eq_top P' with h | h
      · exact Or.inl (Subrepresentation.toSubmodule_injective
          (congrArg (fun T : Subrepresentation (τ.comp j) ↦ T.toSubmodule) h))
      · exact Or.inr (Subrepresentation.toSubmodule_injective
          (congrArg (fun T : Subrepresentation (τ.comp j) ↦ T.toSubmodule) h))
    exact transfer τ A (fun v ↦ hgΓ v)
      (typeBRight_complexEvenAction_halfLevel CR hpR ER hxER F.toAlgHom)

end RightSpinBounds

section CompactEquivalences

variable {L R K H V V' W W' Z : Type*}

variable [Group L]

variable [Group R]

variable [Group K]

variable [Group H]

variable [AddCommGroup V]

variable [Module ℂ V]

variable [AddCommGroup V']

variable [Module ℂ V']

variable [AddCommGroup W]

variable [Module ℂ W]

variable [AddCommGroup W']

variable [Module ℂ W']

variable [AddCommGroup Z]

variable [Module ℂ Z]

/-- Factor equivalences give the corresponding equivalence on the entire
original compact group, through its actual product comparison. -/
def typeBOriginalExternalTensorEquiv (e : L × R ≃* K)
    {ρ : Representation ℂ L V} {ρ' : Representation ℂ L V'}
    {σ : Representation ℂ R W} {σ' : Representation ℂ R W'}
    (A : Representation.Equiv ρ ρ') (B : Representation.Equiv σ σ') :
    Representation.Equiv
      ((Representation.tprod (ρ.comp (MonoidHom.fst L R)) (σ.comp (MonoidHom.snd L R))).comp e.symm.toMonoidHom)
      ((Representation.tprod (ρ'.comp (MonoidHom.fst L R)) (σ'.comp (MonoidHom.snd L R))).comp e.symm.toMonoidHom) := by
  let F := TensorProduct.congr A.toLinearEquiv B.toLinearEquiv
  refine Representation.Equiv.mk F fun k ↦ ?_
  apply TensorProduct.ext'
  intro v w
  change A (ρ (e.symm k).1 v) ⊗ₜ[ℂ] B (σ (e.symm k).2 w) =
    ρ' (e.symm k).1 (A v) ⊗ₜ[ℂ] σ' (e.symm k).2 (B w)
  have hA := A.toIntertwiningMap.isIntertwining _ _ (e.symm k).1 v
  have hB := B.toIntertwiningMap.isIntertwining _ _ (e.symm k).2 w
  change A (ρ (e.symm k).1 v) = ρ' (e.symm k).1 (A v) at hA
  change B (σ (e.symm k).2 w) = σ' (e.symm k).2 (B w) at hB
  exact congrArg₂ (fun x y ↦ x ⊗ₜ[ℂ] y) hA hB

/-- A full compact equivalence preserves existence of a nonzero actual
contravariant inducing map. -/
theorem typeBOriginalOccurrence_of_compact_equiv
    {μ : Representation ℂ K V} {ν : Representation ℂ K V'}
    (A : Representation.Equiv μ ν) (q : H →* K) (δ : Representation ℂ H Z)
    (h : ∃ f : IntertwiningMap (ν.comp q) δ, f ≠ 0) :
    ∃ f : IntertwiningMap (μ.comp q) δ, f ≠ 0 := by
  obtain ⟨f, hf⟩ := h
  let A' : Representation.Equiv (μ.comp q) (ν.comp q) :=
    Representation.Equiv.mk A.toLinearEquiv (fun h ↦ A.toIntertwiningMap.isIntertwining' (q h))
  let g := f.comp A'.toIntertwiningMap
  refine ⟨g, fun hg ↦ hf ?_⟩
  ext v
  obtain ⟨x, rfl⟩ := A.surjective v
  exact congrArg (fun t : IntertwiningMap (μ.comp q) δ ↦ t x) hg

end CompactEquivalences

private theorem originalConverse_sign_parity_alternatives
    (k : ℕ) (hk : 0 < k) (ε γ : ℂ) (hε : ε * ε = 1) (hγ : γ * γ = 1) :
    (-1 : ℂ)^k * ε = γ ∨ (-1 : ℂ)^(k - 1) * ε = γ := by
  have hp : (-1 : ℂ)^k * (-1 : ℂ)^k = 1 := by rw [← mul_pow]; norm_num
  have hf : (γ - (-1 : ℂ)^k * ε) * (γ + (-1 : ℂ)^k * ε) = 0 := by
    calc
      _ = γ * γ - ((-1 : ℂ)^k * (-1 : ℂ)^k) * (ε * ε) := by ring
      _ = 0 := by rw [hγ, hp, hε]; ring
  rcases mul_eq_zero.mp hf with h | h
  · exact Or.inl (sub_eq_zero.mp h).symm
  · right
    have hneg : γ = -((-1 : ℂ)^k * ε) := eq_neg_iff_add_eq_zero.mpr h
    have hdegree : k = (k - 1) + 1 := by omega
    rw [hdegree, pow_succ] at hneg
    simpa only [mul_neg_one, neg_mul, neg_neg] using hneg.symm

section OriginalProductConverse

variable {n : ℕ}

variable {L R K V W I B D EK HK : Type*}

variable [Group L]

variable [TopologicalSpace L]

variable [IsTopologicalGroup L]

variable [CompactSpace L]

variable [T2Space L]

variable [Group R]

variable [TopologicalSpace R]

variable [IsTopologicalGroup R]

variable [CompactSpace R]

variable [T2Space R]

variable [AddCommGroup V]

variable [Module ℂ V]

variable [FiniteDimensional ℂ V]

variable [AddCommGroup W]

variable [Module ℂ W]

variable [FiniteDimensional ℂ W]

variable [NormedAddCommGroup EK]

variable [NormedSpace ℝ EK]

variable [FiniteDimensional ℝ EK]

variable [TopologicalSpace HK]

variable {IK : ModelWithCorners ℝ EK HK}

variable [Group K]

variable [TopologicalSpace K]

variable [ChartedSpace HK K]

variable [LieGroup IK ∞ K]

variable [Fintype B]

variable [DecidableEq B]

variable [Fintype D]

variable [DecidableEq D]

local notation "J₀" => Unit ⊕ Fin (n + 1)
local notation "Jₗ" => Fin (n + 2)
local notation "Jᵣ" => Fin (n + 1)
local notation "Uₗ" => (Fin 2 ⊕ Fin (Fintype.card Jₗ - 2)) ≃ Jₗ
local notation "Uᵣ" => (Fin 2 ⊕ Fin (Fintype.card Jᵣ - 2)) ≃ Jᵣ
local notation "Sₗ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jₗ ℝ)
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jᵣ ℝ)
local notation "Iₗ" => 𝓘(ℝ, ↥Sₗ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)

variable (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ) L)

variable (hpL : IsCoveringMap (CL.proj : L → _))

variable (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)

variable (hpR : IsCoveringMap (CR.proj : R → _))

variable (e : L × R ≃ₜ* K)

variable (rot : I → ℝ → K)

variable (hrot : ∀ i, ContMDiff 𝓘(ℝ, ℝ) IK ∞ (rot i))

variable (hrot0 : ∀ i, rot i 0 = 1)

variable (hcases : ∀ i,
      (∃ (eL : (Fin 2 ⊕ B) ≃ (Unit ⊕ Fin (n + 1))) (eR : (Fin 2 ⊕ D) ≃ (Fin (n + 1))) (d : ℝ),
        (d = 1 ∨ d = -1) ∧
          ((∀ t, (CL.proj (e.symm (rot i t)).1, CR.proj (e.symm (rot i t)).2) =
            orthogonalPairedPlaneRotation eL eR d t) ∨
           (∀ t, (CL.proj (e.symm (rot i t)).1, CR.proj (e.symm (rot i t)).2) =
            orthogonalPairedPlaneRotation eL eR d (-t)))) ∨
      (∃ eS : (Fin 2 ⊕ B) ≃ (Unit ⊕ Fin (n + 1)),
        (∀ t, (CL.proj (e.symm (rot i t)).1, CR.proj (e.symm (rot i t)).2) =
          orthogonalDoubledPlaneRotation (Q := (Fin (n + 1))) eS t) ∨
        (∀ t, (CL.proj (e.symm (rot i t)).1, CR.proj (e.symm (rot i t)).2) =
          orthogonalDoubledPlaneRotation (Q := (Fin (n + 1))) eS (-t))))

variable (z : K)

variable (hz : e (CL.z, CR.z) = z)

include hpL hpR hrot hrot0 hcases hz in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- The actual paired and doubled root curves give the original level-two
bound and the original genuine central scalar from the two factor bounds. -/
theorem typeBOriginalProduct_converse_of_plane_bounds
    (ρ : Representation ℂ L V) (σ : Representation ℂ R W)
    (hρz : ρ CL.z = 1) (hgσ : CR.IsGenuine σ)
    (cL cR : ℝ) (hshort : 2 * cL ≤ 2) (hlong : cL + cR ≤ 2) :
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI := typeACoveredCompactChartedSpace CL' hpL'
    letI := typeACoveredCompactLieGroup CL' hpL'
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ)
      (hσ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ),
      HasRepresentationLevelAtMost (I := Iₗ) inferInstance ρ hρ
        (fun f : Uₗ ↦ rootCompactGenerator (I := Iₗ)
          (typeACoveredCompactPlaneRotation CL' hpL' f)
          (typeACoveredCompactPlaneRotation_zero CL' hpL' f)) cL →
      HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
        (fun f : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation CR hpR f)
          (typeACoveredCompactPlaneRotation_zero CR hpR f)) cR →
      let μ := (Representation.tprod (ρ.comp (MonoidHom.fst L R)) (σ.comp (MonoidHom.snd L R))).comp e.symm.toMulEquiv.toMonoidHom
      ∃ hs : IsSmoothFiniteRepresentation (I := IK) inferInstance μ,
        μ z = -1 ∧ HasRepresentationLevelAtMost (I := IK) inferInstance μ hs
          (fun i ↦ rootCompactGenerator (rot i) (hrot0 i)) 2 := by
  intro CL' hpL'
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  intro hρ hσ hL hR μ
  have he := typeBOriginalCompactProduct_smooth (IK := IK) CL hpL CR hpR e
  let η (i : I) (t : ℝ) := e.symm (rot i t)
  have hη (i : I) : ContMDiff 𝓘(ℝ, ℝ) ((Iₗ).prod Iᵣ) ∞ (η i) :=
    he.2.comp (hrot i)
  have hη0 (i : I) : η i 0 = 1 := by simp [η, hrot0]
  let π := Representation.tprod (ρ.comp (MonoidHom.fst L R)) (σ.comp (MonoidHom.snd L R))
  obtain ⟨hT, hπ⟩ := isSmoothFiniteRepresentation_tprod
    (ρ.comp (MonoidHom.fst L R)) (σ.comp (MonoidHom.snd L R))
    inferInstance inferInstance (hρ.comp _ contMDiff_fst) (hσ.comp _ contMDiff_snd)
  have hπlevel := typeBOriginalProduct_level_of_factor_plane_bounds
    CL hpL CR hpR ρ σ η hη0 hcases 2 cL cR (by norm_num) hshort hlong
    hρ hσ hπ hη hL.2 hR.2
  let hs := hπ.comp e.symm.toMulEquiv.toMonoidHom he.2
  have hμlevel := hasRepresentationLevelAtMost_comp_of_restricted_rotations
    inferInstance π hπ e.symm.toMulEquiv.toMonoidHom he.2 (fun i : I ↦ i) η rot
    hη hrot hη0 hrot0 (fun _ _ ↦ rfl) 2 hπlevel
  refine ⟨hs, ?_, hμlevel⟩
  have hz' : e.symm z = (CL.z, CR.z) := by rw [← hz, e.symm_apply_apply]
  apply TensorProduct.ext'
  intro v w
  change ρ (e.symm z).1 v ⊗ₜ[ℂ] σ (e.symm z).2 w = -(v ⊗ₜ[ℂ] w)
  rw [hz', hρz, hgσ]
  simp [TensorProduct.tmul_neg]

include hpL hpR hrot hrot0 hcases hz in
set_option backward.isDefEq.respectTransparency false in
/-- Every actual right petite type gives a genuine irreducible petite
trivial-left type on the original compact group. -/
theorem typeBOriginalRightPetite_converse_properties
    (σ : Representation ℂ R W) (hσ : IsTypeBRightCompactPetite CR hpR σ) :
    let μ := typeBOriginalRightCompactPullback e.toMulEquiv σ
    IsIrreducible μ ∧ μ z = -1 ∧
      ∃ hs : IsSmoothFiniteRepresentation (I := IK) inferInstance μ,
        HasRepresentationLevelAtMost (I := IK) inferInstance μ hs
          (fun i ↦ rootCompactGenerator (rot i) (hrot0 i)) 2 := by
  intro μ
  let CL' := typeBPositiveCoordinateCover CL
  let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  obtain ⟨hsσ, hbσ⟩ := hσ.2.2
  let ρ := Representation.trivial ℂ L ℂ
  have hsρ : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ :=
    trivialComplexRepresentation_smooth
  have hρ0 := trivialComplexRepresentation_level_zero (I := Iₗ) (G := L)
    (fun f : Uₗ ↦ rootCompactGenerator (I := Iₗ)
      (typeACoveredCompactPlaneRotation CL' hpL' f)
      (typeACoveredCompactPlaneRotation_zero CL' hpL' f))
  obtain ⟨hsπ, hgπ, hbπ⟩ := typeBOriginalProduct_converse_of_plane_bounds
    CL hpL CR hpR e rot hrot hrot0 hcases z hz ρ σ (by rfl) hσ.1
      0 (3 / 2) (by norm_num) (by norm_num) hsρ hsσ hρ0 hbσ
  let π := Representation.tprod (ρ.comp (MonoidHom.fst L R)) (σ.comp (MonoidHom.snd L R))
  let A : Representation.Equiv (π.comp e.symm.toMulEquiv.toMonoidHom) μ :=
    Representation.Equiv.mk
      (Representation.TensorProduct.lid ℂ (σ.comp (MonoidHom.snd L R))).toLinearEquiv
      (fun k ↦ (Representation.TensorProduct.lid ℂ
        (σ.comp (MonoidHom.snd L R))).toIntertwiningMap.isIntertwining' (e.symm k))
  let hs := isSmoothFiniteRepresentation_of_representationEquiv hsπ A
  have hb := (hasRepresentationLevelAtMost_iff_of_equiv _ _ _ _ hsπ hs A _ 2).mp hbπ
  let q := (MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom
  have hq : Function.Surjective q := fun r ↦ ⟨e (1, r), by change (e.symm (e (1, r))).2 = r; rw [e.symm_apply_apply]⟩
  have hi : IsIrreducible μ :=
    (irreducible_comp_surjective_iff q hq σ).mpr hσ.2.1
  refine ⟨hi, ?_, hs, hb⟩
  have hz' : e.symm z = (CL.z, CR.z) := by rw [← hz, e.symm_apply_apply]
  ext v
  change σ (e.symm z).2 v = -v
  rw [hz']
  exact hσ.1 v

variable [ConnectedSpace R]

variable [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ))))]

variable [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ))))]

variable (ER : R ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ))))

variable (hzER : (ER CR.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ)))) = -1)

variable (hxER : ∀ g, (CR.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ)))
      (ER g) : Module.End ℝ ((Fin (n + 1)) → ℝ)))

include hpL hpR hrot hrot0 hcases hz hzER hxER in
set_option backward.isDefEq.respectTransparency false in
/-- Every native exterior or Hodge row with an actual right spin row is a
genuine irreducible petite type for all the original root rotations. -/
theorem typeBOriginalExteriorSpin_converse_properties
    (ρ : Representation ℂ L V) (σ : Representation ℂ R W)
    (hρ : HasTypeBOriginalNontrivialLeftExteriorRow CL ρ)
    (hσ : HasTypeBOriginalRightSpinRow ER.toMulEquiv σ) :
    let μ := (Representation.tprod (ρ.comp (MonoidHom.fst L R)) (σ.comp (MonoidHom.snd L R))).comp e.symm.toMulEquiv.toMonoidHom
    IsIrreducible μ ∧ μ z = -1 ∧
      ∃ hs : IsSmoothFiniteRepresentation (I := IK) inferInstance μ,
        HasRepresentationLevelAtMost (I := IK) inferInstance μ hs
          (fun i ↦ rootCompactGenerator (rot i) (hrot0 i)) 2 := by
  intro μ
  let CL' := typeBPositiveCoordinateCover CL
  let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  obtain ⟨hiρ, hzρ, hsρ, hbρ⟩ := typeBOriginalLeftRow_converse_properties CL hpL ρ hρ
  obtain ⟨hiσ, hgσ, hsσ, hbσ⟩ := typeBOriginalRightSpinRow_converse_properties
    CR hpR ER hzER hxER σ hσ
  letI : IsIrreducible ρ := hiρ
  letI : IsIrreducible σ := hiσ
  have hi := irreducible_externalTensorProduct ρ σ
  have hiμ : IsIrreducible μ :=
    (irreducible_comp_surjective_iff e.symm.toMulEquiv.toMonoidHom e.symm.surjective _).mpr hi
  obtain ⟨hs, hg, hb⟩ := typeBOriginalProduct_converse_of_plane_bounds
    CL hpL CR hpR e rot hrot hrot0 hcases z hz ρ σ hzρ hgσ
      1 (1 / 2) (by norm_num) (by norm_num) hsρ hsσ hbρ hbσ
  exact ⟨hiμ, hg, hs, hb⟩

end OriginalProductConverse



section ExplicitRowPredicates

variable {n : ℕ}

variable {L R : Type*}

variable [Group L]

variable [TopologicalSpace L]

variable [IsTopologicalGroup L]

variable [Group R]

local notation "J" => Fin (n + 1)
local notation "T" => Unit ⊕ J
local notation "Qr" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))

local instance originalConverseExplicitPositiveOrder : LinearOrder T :=
  inferInstanceAs (LinearOrder (Unit ⊕ₗ J))

theorem typeBOriginalExterior_is_row
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup T ℝ) L)
    (k : ℕ) (hk : 0 < k) (hk' : 2 * k < Fintype.card T) :
    HasTypeBOriginalNontrivialLeftExteriorRow CL
      ((compactExteriorPowerRepresentation («ι» := T) k).comp CL.proj) :=
  ⟨k, hk, Or.inl ⟨hk', ⟨Representation.Equiv.refl _⟩⟩⟩

theorem typeBOriginalMiddle_is_row
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup T ℝ) L)
    (k : ℕ) (hk₀ : 0 < k) (hk : 2 * k = Fintype.card T)
    (u : ℂ) (hu : u * u = (-1 : ℂ)^k) :
    HasTypeBOriginalNontrivialLeftExteriorRow (V := ↥(compactMiddleExteriorEigenspace k hk u).toSubmodule) CL
      ((compactMiddleExteriorEigenspace («J» := T) k hk u).toRepresentation.comp CL.proj) :=
  ⟨k, hk₀, Or.inr ⟨hk, u, hu, ⟨Representation.Equiv.refl _⟩⟩⟩

theorem typeBOriginalOddSpin_is_row (ER : R ≃* spinGroup Qr)
    (ho : Odd (Fintype.card J)) :
    HasTypeBOriginalRightSpinRow ER
      ((typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom.toMonoidHom.comp
        (typeBRightComplexCliffordHom ER)) := by
  refine ⟨fun _ ↦ ⟨Representation.Equiv.refl _⟩, fun he ↦ ?_⟩
  exact ((Nat.not_even_iff_odd.mpr ho) he).elim

theorem typeBOriginalEvenHalfSpin_is_row (ER : R ≃* spinGroup Qr)
    (he : Even (Fintype.card J)) (ε : ℂ) (hε : ε * ε = 1) :
    HasTypeBOriginalRightSpinRow ER (typeBRightEvenCompactHalfSpin ER he ε) := by
  refine ⟨fun ho ↦ ?_, fun _ ↦ ⟨ε, hε, ⟨Representation.Equiv.refl _⟩⟩⟩
  exact ((Nat.not_odd_iff_even.mpr he) ho).elim

end ExplicitRowPredicates


end Langlands.RealCoveringGroups
