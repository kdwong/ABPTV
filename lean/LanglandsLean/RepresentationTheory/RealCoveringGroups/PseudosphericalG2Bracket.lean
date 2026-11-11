import LanglandsLean.RepresentationTheory.RealCoveringGroups.FourTermCompactRootString
import LanglandsLean.RepresentationTheory.RealCoveringGroups.G2ShortRootString
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupAdjointQuartic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalLongRootBracket
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalBoundedRootBracket

/-! # The bracket comparison in type G₂ -/

noncomputable section

open scoped ContDiff Manifold
open LieAlgebra LieModule
open RootPairing.EmbeddedG2

namespace Langlands.RealCoveringGroups

variable {EG HG G E : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B M : Subgroup G}
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}

local notation "K̃[" c "," t "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)

variable [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]]
  [BoundarylessManifold IK K̃[C, θ]] [CompactSpace K̃[C, θ]]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance g2BracketMinSmoothness : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance g2BracketAmbientFinite : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
  {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
  {φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)}
  {γ : a.root → ℝ → K̃[C, θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
  (hp : IsCoveringMap (C.proj : E → G))
  (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
  (ha : ∀ h : a, mulAutDifferential θ hθ hθi
    (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))

local notation "k" => GroupLieAlgebra IK K̃[C, θ]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)

omit [IsTopologicalGroup E] [IsKilling ℝ (GroupLieAlgebra IG G)]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)] in
include hi ρ hρ hρi in
set_option backward.isDefEq.respectTransparency false in
/-- The quartic identity determines the quarter adjoint rotation on the
actual compact covering group.

Blueprint: unitary_shimura.quartic_compact_adjoint
-/
theorem lieAdjoint_normalizedRotation_quarter_of_quartic
    (α : a.root) (X : k)
    (h4 : let T := LieAlgebra.ad ℝ k (compactRootVectors hR α)
          T (T (T (T X))) + (10 : ℝ) • T (T X) + (9 : ℝ) • X = 0) :
    let T := LieAlgebra.ad ℝ k (compactRootVectors hR α)
    LieGroups.lieAdjoint (I := IK) (γ α (Real.pi / 2)) X =
      (1 / 6 : ℝ) • (T (T (T X)) + (7 : ℝ) • T X) := by
  let i := C.proj.comp (K̃[C, θ]).subtype
  let d := LieGroups.homLieHom i hi
  let Z := compactRootVectors hR α
  let W := normalizedRootGenerator (φ α)
  let T := LieAlgebra.ad ℝ k Z
  let S := LieAlgebra.ad ℝ (GroupLieAlgebra IG G) W
  let t := Real.pi / 2
  let : Finite i.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  have hdi : Function.Injective d := injective_mfderiv_of_finite_ker i hi
  have hZ : d Z = W := (hR.2.2.2.2.2 α).2.1.mfderiv_rootCompactGenerator hi
  have hcomm (U : k) : d (T U) = S (d U) := by
    change d ⁅Z, U⁆ = ⁅W, d U⁆
    rw [d.map_lie, hZ]
  have h4' : S (S (S (S (d X)))) + (10 : ℝ) • S (S (d X)) + (9 : ℝ) • d X = 0 := by
    change T (T (T (T X))) + (10 : ℝ) • T (T X) + (9 : ℝ) • X = 0 at h4
    simpa only [map_add, map_smul, map_zero, hcomm] using congrArg d h4
  have hproj : i (γ α t) = lieGroupExp (I := IG) (t • W) :=
    normalizedRotation_project_eq_lieGroupExp hR hi α t
  have hadj := (lieAdjoint_lieGroupExp_quarter_and_half_of_quartic ρ hρ hρi W (d X) h4').1
  apply hdi
  calc
    d (LieGroups.lieAdjoint (I := IK) (γ α t) X) =
        LieGroups.lieAdjoint (I := IG) (i (γ α t)) (d X) :=
      LieGroups.homLieDifferential_adjoint i hi (γ α t) X
    _ = (1 / 6 : ℝ) • (S (S (S (d X))) + (7 : ℝ) • S (d X)) := hproj.symm ▸ hadj
    _ = d ((1 / 6 : ℝ) • (T (T (T X)) + (7 : ℝ) • T X)) := by
      simp only [map_smul, map_add, hcomm]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

attribute [local instance] LieRing.ofAssociativeRing

local instance g2BracketRealEndAlgebra : Algebra ℝ (Module.End ℂ V) :=
  Algebra.compHom _ Complex.ofRealHom

variable (b : (IsKilling.rootSystem a).Base)
  (f : a.root → RealCoveringGroup.RealSL 2 →* G)
  (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
  (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
  (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
  (δ : Representation ℂ (C.preimage M) V) (hg : (preimageCover C M).IsGenuine δ)
  (hps : IsPseudosphericalMType hR δ)

include ρ hρ hρi f hf hdf hAcomm hg hps in
set_option maxHeartbeats 2000000 in
private theorem pseudosphericalLinearAction_map_lie_middle_of_four_term_string
    (α : a.root) (X₀ X₁ X₂ X₃ : k)
    (r₀ : ⁅compactRootVectors hR α, X₀⁆ = X₁)
    (r₁ : ⁅compactRootVectors hR α, X₁⁆ = (2 : ℝ) • X₂ - (3 : ℝ) • X₀)
    (r₂ : ⁅compactRootVectors hR α, X₂⁆ = (3 : ℝ) • X₃ - (2 : ℝ) • X₁)
    (r₃ : ⁅compactRootVectors hR α, X₃⁆ = -X₂)
    (hEnds : let D := pseudosphericalLinearAction hR hp hi ha b δ
             let Z := compactRootVectors hR α
             D ⁅Z, X₀⁆ = ⁅D Z, D X₀⁆ ∧ D ⁅Z, X₃⁆ = ⁅D Z, D X₃⁆) :
    let D := pseudosphericalLinearAction hR hp hi ha b δ
    let Z := compactRootVectors hR α
    D ⁅Z, X₁⁆ = ⁅D Z, D X₁⁆ ∧ D ⁅Z, X₂⁆ = ⁅D Z, D X₂⁆ := by
  let D := pseudosphericalLinearAction hR hp hi ha b δ
  let Z := compactRootVectors hR α
  let T := LieAlgebra.ad ℝ k Z
  let Q := LieGroups.lieAdjointEquiv (I := IK) (γ α (Real.pi / 2))
  change T X₀ = X₁ at r₀
  change T X₁ = (2 : ℝ) • X₂ - (3 : ℝ) • X₀ at r₁
  change T X₂ = (3 : ℝ) • X₃ - (2 : ℝ) • X₁ at r₂
  change T X₃ = -X₂ at r₃
  have hq (X : k)
      (h4 : T (T (T (T X))) + (10 : ℝ) • T (T X) + (9 : ℝ) • X = 0) :
      Q X = (1 / 6 : ℝ) • (T (T (T X)) + (7 : ℝ) • T X) :=
    lieAdjoint_normalizedRotation_quarter_of_quartic hR hi ρ hρ hρi α X h4
  have q₀ : Q X₀ = X₃ := by
    rw [hq X₀ (by simp only [r₀, r₁, r₂, r₃, map_smul, map_sub]; module)]
    simp only [r₀, r₁, r₂, map_smul, map_sub]
    module
  have q₁ : Q X₁ = -X₂ := by
    rw [hq X₁ (by simp only [r₀, r₁, r₂, r₃, map_smul, map_sub, map_neg]; module)]
    simp only [r₀, r₁, r₂, r₃, map_smul, map_sub]
    module
  have q₂ : Q X₂ = X₁ := by
    rw [hq X₂ (by simp only [r₀, r₁, r₂, r₃, map_smul, map_sub, map_neg]; module)]
    simp only [r₀, r₁, r₂, r₃, map_smul, map_sub, map_neg]
    module
  have q₃ : Q X₃ = -X₀ := by
    rw [hq X₃ (by simp only [r₀, r₁, r₂, r₃, map_smul, map_sub, map_neg]; module)]
    simp only [r₁, r₂, r₃, map_smul, map_sub, map_neg]
    module
  have hquarter := pseudosphericalLinearAction_quarter_bracket hR hp hi ha b f hf hdf
    ρ hρ hρi hAcomm δ hg hps α
  change D (T X₀) = ⁅D Z, D X₀⁆ ∧ D (T X₃) = ⁅D Z, D X₃⁆ at hEnds
  change D (T X₁) = ⁅D Z, D X₁⁆ ∧ D (T X₂) = ⁅D Z, D X₂⁆
  rcases prescribedRootElements_sq_eq_one_or_kernel hR α (f α) (hf α) (hdf α) with h | h
  · have hD0 : D Z = 0 := ((hquarter X₀).1 h).1
    have hinv (X : k) : D (Q X) = D X := ((hquarter X).1 h).2
    have hzero (X Y : k) (hXY : Q X = Y) (hYX : Q Y = -X) : D X = 0 ∧ D Y = 0 := by
      have hX := hinv X
      have hY := hinv Y
      rw [hXY] at hX
      rw [hYX, map_neg] at hY
      have hz : (2 : ℝ) • D X = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr (hX.symm.trans hY.symm)
      have hz' : D X = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
      exact ⟨hz', hX.trans hz'⟩
    obtain ⟨h₀, h₃⟩ := hzero X₀ X₃ q₀ q₃
    obtain ⟨h₂, h₁⟩ := hzero X₂ X₁ q₂ q₁
    constructor
    · rw [r₁, map_sub, map_smul, map_smul, h₂, h₀, smul_zero, smul_zero, sub_self,
        hD0, zero_lie]
    · rw [r₂, map_sub, map_smul, map_smul, h₃, h₁, smul_zero, smul_zero, sub_self,
        hD0, zero_lie]
  · have hbracket (X : k) (hX : Q (Q X) = -X) : ⁅D Z, D X⁆ = D (Q X) := by
      have hQm : Q.symm X = -Q X := by
        apply Q.injective
        change Q (Q.symm X) = Q (-Q X)
        rw [Q.apply_symm_apply, map_neg, hX, neg_neg]
      have hh := (hquarter X).2 h
      change ⁅D Z, D X⁆ = (1 / 2 : ℂ) • (D (Q X) - D (Q.symm X)) at hh
      rw [hQm, map_neg, sub_neg_eq_add, ← two_smul ℂ, smul_smul,
        show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at hh
      exact hh
    have h₁ : D X₁ = D X₃ := by
      rw [← r₀, hEnds.1, hbracket X₀ (by rw [q₀, q₃]), q₀]
    have h₂ : D X₂ = D X₀ := by
      have hh := hEnds.2.trans (hbracket X₃ (by rw [q₃, map_neg, q₀]))
      rw [r₃, q₃, map_neg, map_neg] at hh
      exact neg_injective hh
    constructor
    · rw [r₁, map_sub, map_smul, map_smul, hbracket X₁ (by rw [q₁, map_neg, q₂]),
        q₁, map_neg, h₂]
      module
    · rw [r₂, map_sub, map_smul, map_smul, hbracket X₂ (by rw [q₂, q₁]), q₂, h₁]
      module

include ρ hρ hρi f hf hdf hAcomm hg hps in
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The bracket comparison for a short root in type G₂ follows from
the comparison at the two long ends of its four-term string.

Blueprint: unitary_shimura.g2_compact_root_string
-/
theorem pseudosphericalLinearAction_map_lie_of_short_of_isG2
    [(IsKilling.rootSystem a).IsG2]
    (Pform : (IsKilling.rootSystem a).RootPositiveForm ℤ)
    (α β : a.root) (hshort : ∃ j, Pform.rootLength α < Pform.rootLength j) :
    let D := pseudosphericalLinearAction hR hp hi ha b δ
    let z := compactRootVectors hR
    D ⁅z α, z β⁆ = ⁅D (z α), D (z β)⁆ := by
  let P := IsKilling.rootSystem a
  let := P.indexNeg
  obtain ⟨j, hj⟩ := exists_pairingIn_neg_three_of_short_of_isG2 P Pform α hshort
  let : P.EmbeddedG2 := {
    long := j
    short := α
    pairingIn_long_short := hj }
  let j₀ := long P
  let j₁ := shortAddLong P
  let j₂ := twoShortAddLong P
  let j₃ := threeShortAddLong P
  let j₄ := threeShortAddTwoLong P
  let D := pseudosphericalLinearAction hR hp hi ha b δ
  let z := compactRootVectors hR
  let Z := z α
  let i := C.proj.comp (K̃[C, θ]).subtype
  let d := LieGroups.homLieHom i hi
  let : Finite i.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  have hdi : Function.Injective d := injective_mfderiv_of_finite_ker i hi
  have hproj (l : a.root) : d (z l) = normalizedRootGenerator (φ l) :=
    (hR.2.2.2.2.2 l).2.1.mfderiv_rootCompactGenerator hi
  let ϑ := mulAutDifferential θ hθ hθi
  have hφ (l : a.root) := (hR.2.2.2.2.2 l).1
  have hnz (l : a.root) : φ l ≠ 0 := (hφ l).2.1
  have hE (l : a.root) := (hφ l).2.2.2.1
  have hτ (l : a.root) := (hφ l).2.2.2.2.2
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, _, r₀', r₁', r₂', r₃'⟩ :=
    normalized_compact_four_term_string a ϑ ha φ hnz hE hτ
  let X₀ := z j₀
  let X₁ := c₁ • z j₁
  let X₂ := c₂ • z j₂
  let X₃ := c₃ • z j₃
  have hZ : d Z = normalizedRootGenerator (φ (short P)) := hproj α
  have hX₀ : d X₀ = normalizedRootGenerator (φ j₀) := hproj j₀
  have hX₁ : d X₁ = c₁ • normalizedRootGenerator (φ j₁) := by
    rw [show X₁ = c₁ • z j₁ from rfl, map_smul, hproj]
  have hX₂ : d X₂ = c₂ • normalizedRootGenerator (φ j₂) := by
    rw [show X₂ = c₂ • z j₂ from rfl, map_smul, hproj]
  have hX₃ : d X₃ = c₃ • normalizedRootGenerator (φ j₃) := by
    rw [show X₃ = c₃ • z j₃ from rfl, map_smul, hproj]
  have r₀ : ⁅Z, X₀⁆ = X₁ := by
    apply hdi
    simpa only [d.map_lie, hZ, hX₀, hX₁] using r₀'
  have r₁ : ⁅Z, X₁⁆ = (2 : ℝ) • X₂ - (3 : ℝ) • X₀ := by
    apply hdi
    simpa only [d.map_lie, map_sub, map_smul, hZ, hX₀, hX₁, hX₂] using r₁'
  have r₂ : ⁅Z, X₂⁆ = (3 : ℝ) • X₃ - (2 : ℝ) • X₁ := by
    apply hdi
    simpa only [d.map_lie, map_sub, map_smul, hZ, hX₁, hX₂, hX₃] using r₂'
  have r₃ : ⁅Z, X₃⁆ = -X₂ := by
    apply hdi
    simpa only [d.map_lie, map_neg, hZ, hX₂, hX₃] using r₃'
  have hmax₀ : ∀ l, Pform.rootLength l ≤ Pform.rootLength j₀ :=
    rootLength_max_of_pairingIn_neg_three_of_isG2 P Pform hj
  have hlen₃ : Pform.rootLength j₃ = Pform.rootLength j₀ :=
    FaithfulSMul.algebraMap_injective ℤ ℝ
      (by simpa only [Pform.algebraMap_rootLength, RootPairing.RootPositiveForm.toInvariantForm_form]
        using threeShortAddLongRoot_longRoot Pform.toInvariantForm)
  have hlen₄ : Pform.rootLength j₄ = Pform.rootLength j₀ :=
    FaithfulSMul.algebraMap_injective ℤ ℝ
      (by simpa only [Pform.algebraMap_rootLength, RootPairing.RootPositiveForm.toInvariantForm_form]
        using threeShortAddTwoLongRoot_longRoot Pform.toInvariantForm)
  have hLong (l : a.root) (hmax : ∀ v, Pform.rootLength v ≤ Pform.rootLength l) :
      D ⁅Z, z l⁆ = ⁅D Z, D (z l)⁆ := by
    have h := pseudosphericalLinearAction_map_lie_of_rootLength_max hR hp hi ha ρ hρ hρi
      b f hf hdf hAcomm δ hg hps Pform l hmax Z
    change D ⁅z l, Z⁆ = ⁅D (z l), D Z⁆ at h
    calc
      D ⁅Z, z l⁆ = D (-⁅z l, Z⁆) := by rw [lie_skew]
      _ = -⁅D (z l), D Z⁆ := by rw [map_neg, h]
      _ = ⁅D Z, D (z l)⁆ := by rw [lie_skew]
  have h₀ := hLong j₀ hmax₀
  have h₃ := hLong j₃ (fun l ↦ hlen₃.symm ▸ hmax₀ l)
  have h₄ := hLong j₄ (fun l ↦ hlen₄.symm ▸ hmax₀ l)
  have hX₃bracket : D ⁅Z, X₃⁆ = ⁅D Z, D X₃⁆ := by
    change D ⁅Z, c₃ • z j₃⁆ = ⁅D Z, D (c₃ • z j₃)⁆
    rw [lie_smul, map_smul, map_smul, lie_smul, h₃]
  obtain ⟨hX₁bracket, hX₂bracket⟩ :=
    pseudosphericalLinearAction_map_lie_middle_of_four_term_string hR hp hi ha ρ hρ hρi b
      f hf hdf hAcomm δ hg hps α X₀ X₁ X₂ X₃ r₀ r₁ r₂ r₃ ⟨h₀, hX₃bracket⟩
  have hscale (l : a.root) (c : ℝ) (hc : c ≠ 0)
      (h : D ⁅Z, c • z l⁆ = ⁅D Z, D (c • z l)⁆) :
      D ⁅Z, z l⁆ = ⁅D Z, D (z l)⁆ := by
    rw [lie_smul, map_smul, map_smul, lie_smul] at h
    have heq : c • (D ⁅Z, z l⁆ - ⁅D Z, D (z l)⁆) = 0 := by
      rw [smul_sub, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_left hc)
  have h₁ := hscale j₁ c₁ hc₁ hX₁bracket
  have h₂ := hscale j₂ c₂ hc₂ hX₂bracket
  have hself : D ⁅Z, z α⁆ = ⁅D Z, D (z α)⁆ := by change D ⁅Z, Z⁆ = ⁅D Z, D Z⁆; simp
  have hOpp (l : a.root) (h : D ⁅Z, z l⁆ = ⁅D Z, D (z l)⁆) :
      D ⁅Z, z (-l)⁆ = ⁅D Z, D (z (-l))⁆ := by
    rcases normalizedRootGenerator_opposite_eq_or_eq_neg a ϑ ha l φ hnz hE hτ with he | hn
    · have hz : z (-l) = z l := hdi (by rw [hproj, hproj]; exact he)
      rwa [hz]
    · have hz : z (-l) = -z l := hdi (by rw [hproj, map_neg, hproj]; exact hn)
      rw [hz, lie_neg, map_neg, map_neg, lie_neg, h]
  have hβ : β ∈ (Set.univ : Set a.root) := Set.mem_univ β
  rw [← setOfPred_index_eq_univ P] at hβ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hβ
  change D ⁅Z, z β⁆ = ⁅D Z, D (z β)⁆
  rcases hβ with he | he | he | he | he | he | he | he | he | he | he | he <;> rw [he]
  · exact h₀
  · exact hOpp j₀ h₀
  · exact hself
  · exact hOpp α hself
  · exact h₁
  · exact hOpp j₁ h₁
  · exact h₂
  · exact hOpp j₂ h₂
  · exact h₃
  · exact hOpp j₃ h₃
  · exact h₄
  · exact hOpp j₄ h₄

variable [(IsKilling.rootSystem a).IsIrreducible]

include hp hi ha ρ hρ hρi b f hf hdf hAcomm hg hps in
/-- For an irreducible root system, the prescribed endpoint operators
extend to a Lie algebra homomorphism on the actual compact Lie algebra.

Blueprint: unitary_shimura.g2_compact_root_string
-/
theorem exists_lieHom_agreeing_with_endpoints_of_irreducible :
    ∃ D : k →ₗ⁅ℝ⁆ Module.End ℂ V, ∀ α,
      D (compactRootVectors hR α) =
        pseudosphericalEndpointOperator δ (prescribedRootElements hR α) := by
  classical
  let P := IsKilling.rootSystem a
  let Pform := P.posRootForm ℤ
  by_cases hG2 : P.IsG2
  · let : P.IsG2 := hG2
    apply (exists_lieHom_agreeing_with_endpoints_iff hR hp hi ha b δ).mpr
    intro α β
    by_cases hmax : ∀ j, Pform.rootLength j ≤ Pform.rootLength (α : a.root)
    · have h := pseudosphericalLinearAction_map_lie_of_rootLength_max hR hp hi ha ρ hρ hρi
        b f hf hdf hAcomm δ hg hps Pform α hmax (compactRootVectors hR β)
      simpa only [pseudosphericalLinearAction_apply_root] using h
    · obtain ⟨j, hj⟩ := not_forall.mp hmax
      have h := pseudosphericalLinearAction_map_lie_of_short_of_isG2 hR hp hi ha ρ hρ hρi
        b f hf hdf hAcomm δ hg hps Pform α β ⟨j, lt_of_not_ge hj⟩
      simpa only [pseudosphericalLinearAction_apply_root] using h
  · let : P.IsNotG2 := (P.not_isG2_iff_isNotG2).mp hG2
    exact exists_lieHom_agreeing_with_endpoints_of_isNotG2 hR hp hi ha ρ hρ hρi
      b f hf hdf hAcomm δ hg hps Pform

variable [IK.Boundaryless] [ConnectedSpace K̃[C, θ]] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

include hp hi ha ρ hρ hρi b f hf hdf hAcomm hps in
set_option maxHeartbeats 1600000 in
/-- Every pseudospherical Cartan type has a unique smooth irreducible
pseudospherical compact extension under the rotation and Cartan generation
hypotheses, for an irreducible root system of arbitrary type.

Blueprint: unitary_shimura.g2_compact_root_string
-/
theorem existsUnique_pseudospherical_compact_extension_of_irreducible
    (hV : Module.Finite ℂ V) (e : V ≃ₗ[ℂ] F)
    {ι : Type*} [Fintype ι] (β : ι → a.root)
    (hβ : Pairwise fun i j ↦ (IsKilling.rootSystem a).IsStronglyOrthogonal (β i) (β j))
    (hπ : Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(Subgroup.closure (Set.range fun u : ι × ℝ ↦ γ (β u.1) u.2)), K̃[C, θ])) 1))
    (hM : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤) :
    ∃! μ : Representation ℂ K̃[C, θ] V,
      ∃ hμ : IsSmoothFiniteRepresentation (I := IK) hV μ,
        μ.comp (coveredCartanInclusion hR) = δ ∧ Representation.IsIrreducible μ ∧
        HasRepresentationLevelAtMost hV μ hμ (compactRootVectors hR) (1 / 2) := by
  apply existsUnique_pseudospherical_compact_extension_of_infinitesimal_action
    hR f hf hdf hp hi ha ρ hρ hρi hAcomm b hV e δ hps ?_ β hβ hπ hM
  intro hgen
  obtain ⟨D, hD⟩ := exists_lieHom_agreeing_with_endpoints_of_irreducible
    hR hp hi ha ρ hρ hρi b f hf hdf hAcomm δ hgen hps
  exact ⟨D, fun α _ ↦ hD α⟩

include hp hi ha ρ hρ hρi b f hf hdf hAcomm hps in
set_option maxHeartbeats 1600000 in
/-- For normalized data with an irreducible root system and a Cartan
involution, every pseudospherical Cartan type has a unique smooth
irreducible pseudospherical compact extension if the lifted endpoints
generate the covering Cartan.

Blueprint: unitary_shimura.pseudospherical_cartan_compact_extension
-/
theorem existsUnique_pseudospherical_compact_extension_of_irreducible_cartan
    (hCartan : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (hV : Module.Finite ℂ V) (e : V ≃ₗ[ℂ] F)
    (hM : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤) :
    ∃! μ : Representation ℂ K̃[C, θ] V,
      ∃ hμ : IsSmoothFiniteRepresentation (I := IK) hV μ,
        μ.comp (coveredCartanInclusion hR) = δ ∧ Representation.IsIrreducible μ ∧
        HasRepresentationLevelAtMost hV μ hμ (compactRootVectors hR) (1 / 2) := by
  apply existsUnique_pseudospherical_compact_extension_of_cartan_involution
    hR f hf hdf hp hi hCartan ha ρ hρ hρi hAcomm b hV e δ hps ?_ hM
  intro hgen
  obtain ⟨D, hD⟩ := exists_lieHom_agreeing_with_endpoints_of_irreducible
    hR hp hi ha ρ hρ hρi b f hf hdf hAcomm δ hgen hps
  exact ⟨D, fun α _ ↦ hD α⟩

end Langlands.RealCoveringGroups
