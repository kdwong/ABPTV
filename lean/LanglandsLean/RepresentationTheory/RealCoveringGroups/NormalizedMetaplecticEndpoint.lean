import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCartanEndpointGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticEndpointExistence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticRootLengths
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalNormalizedTransport

/-! # A nontrivial square among the prescribed simple endpoints -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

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

variable [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]] [BoundarylessManifold IK K̃[C, θ]]
  [CompactSpace K̃[C, θ]] [ConnectedSpace K̃[C, θ]]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
  {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
  {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
  {γ : a.root → ℝ → K̃[C, θ]}

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 60000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- Suppose the root endpoints generate the covering Cartan and the
projected Cartan has order at least two to the rank. The covering
involution is the square of a prescribed simple root endpoint.

Blueprint: unitary_shimura.covering_cartan_endpoint_generation
-/
theorem exists_prescribedRootElement_sq_eq_kernel_of_generate
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
      C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -(h : _))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f i))
    (hdf : ∀ i (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f i) 1 X = φ i (sl2TangentLieEquiv X))
    (b : (IsKilling.rootSystem a).Base) [Finite (C.preimage M)]
    (hcard : 2 ^ b.support.card ≤ Nat.card M)
    (hgen : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤) :
    ∃ i : a.root, i ∈ b.support ∧
      prescribedRootElements hR i ^ 2 = (preimageCover C M).z := by
  classical
  let : HasCentralRadical ℝ (GroupLieAlgebra IG G) :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  let m := prescribedRootElements hR
  let j := (C.preimage M).subtype
  let s (i : a.root) := (γ i (Real.pi / 2) : E)
  have hγ (i : a.root) := (hR.2.2.2.2.2 i).2.1
  have hsq (i : a.root) : s i ^ 2 = j (m i) := by
    change s i ^ 2 = (γ i Real.pi : E)
    have h := (hγ i).2.2.1 (Real.pi / 2) (Real.pi / 2)
    rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at h
    exact (pow_two (s i)).trans (congrArg Subtype.val h).symm
  have hneg (i : a.root) (t : ℝ) : (γ i (-t) : E) = (γ i t : E)⁻¹ :=
    congrArg Subtype.val ((hγ i).map_neg t)
  have hsign (i k : a.root) (t : ℝ) :
      j (m i) * (γ k t : E) * (j (m i))⁻¹ = (γ k t : E) ∨
        j (m i) * (γ k t : E) * (j (m i))⁻¹ = (γ k t : E)⁻¹ := by
    rcases normalizedRootRotation_conj_eq_or_reverse hR hp hi ha hAcomm (m i) k with h | h
    · exact Or.inl (h t)
    · exact Or.inr ((h t).trans (hneg k t))
  have href (i k : a.root) :
      s k * j (m i) * (s k)⁻¹ = j (m ((IsKilling.rootSystem a).reflectionPerm k i)) ∨
        s k * j (m i) * (s k)⁻¹ = (j (m ((IsKilling.rootSystem a).reflectionPerm k i)))⁻¹ := by
    obtain ⟨ε, h⟩ := normalizedQuarterRotation_conj_eq_or_reverse hR f hf hdf hp ha ρ hρ hρi i k
    have h' := congrArg (fun x : K̃[C, θ] ↦ (x : E)) (h Real.pi)
    cases ε
    · exact Or.inr (h'.trans (hneg _ _))
    · exact Or.inl h'
  have hclosure := closure_rootEndpoints_eq_closure_simple (IsKilling.rootSystem a) b j
    (Subgroup.subtype_injective _) m s hsq (fun i k ↦ hsign i k (Real.pi / 2)) href
  have hsqproj (i : a.root) : C.proj ((m i : E) ^ 2) = 1 := by
    change C.proj (j (m i) ^ 2) = 1
    rcases prescribedRootElements_sq_eq_one_or_kernel hR i (f i) (hf i) (hdf i) with h | h
    · rw [← map_pow j, show m i ^ 2 = 1 from h, map_one, map_one]
    · rw [← map_pow j, show m i ^ 2 = (preimageCover C M).z from h]
      exact C.proj_z
  have hconj (i k : a.root) : m k * m i * (m k)⁻¹ = m i ∨
      m k * m i * (m k)⁻¹ = (m i)⁻¹ := by
    rcases hsign k i Real.pi with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hcard' : 2 ^ Fintype.card b.support ≤ Nat.card M := by
    rw [Fintype.card_coe]
    exact hcard
  obtain ⟨i, hi⟩ := exists_endpoint_sq_eq_kernel_of_generates_of_card_le C M
    (fun i : b.support ↦ m i) (hclosure.symm.trans hgen) hcard'
    (fun i ↦ hsqproj i) (fun i k ↦ hconj i k)
  exact ⟨i.val, i.property, Subtype.ext hi⟩

set_option backward.isDefEq.respectTransparency false in
/-- Generation by the projected endpoints and the rank formula for the
Cartan imply the existence of a simple endpoint with nontrivial square.

Blueprint: unitary_shimura.covering_cartan_endpoint_generation
-/
theorem exists_prescribedRootElement_sq_eq_kernel_of_projected_generate
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
      C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
    (hCartan : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -(h : _))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f i))
    (hdf : ∀ i (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f i) 1 X = φ i (sl2TangentLieEquiv X))
    (b : (IsKilling.rootSystem a).Base) [Finite (C.preimage M)]
    (hcard : Nat.card M = 2 ^ b.support.card)
    (hgen : Subgroup.closure (Set.range fun i ↦ (preimageCover C M).proj
      (prescribedRootElements hR i)) = ⊤) :
    ∃ i : a.root, i ∈ b.support ∧
      prescribedRootElements hR i ^ 2 = (preimageCover C M).z :=
  exists_prescribedRootElement_sq_eq_kernel_of_generate hR hp hi ha hAcomm ρ hρ hρi f hf hdf
    b hcard.ge (prescribedRootElements_generate_of_projected_generate_of_cartan
      hR hp hi hCartan ha ρ hρ hρi f hf hdf hgen)

omit [BoundarylessManifold IK K̃[C, θ]] [ConnectedSpace K̃[C, θ]]
  [FiniteDimensional ℝ EK] [T2Space E] in
set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- For the prescribed endpoints, one nontrivial square gives the
metaplectic root-length criterion. Outside type G₂ the nontrivial squares
are exactly those of the long roots. In type G₂ all squares are nontrivial.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem prescribedRootElements_sq_criterion
    [(IsKilling.rootSystem a).IsIrreducible]
    (form : (IsKilling.rootSystem a).RootPositiveForm ℤ)
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
      C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
    (hp : IsCoveringMap (C.proj : E → G))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -(h : _))
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f i))
    (hdf : ∀ i (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f i) 1 X = φ i (sl2TangentLieEquiv X))
    (hparity : ∀ α β : a.root,
      prescribedRootElements hR β * prescribedRootElements hR α * (prescribedRootElements hR β)⁻¹ =
        if Even ((IsKilling.rootSystem a).pairingIn ℤ α β)
          then prescribedRootElements hR α else (prescribedRootElements hR α)⁻¹)
    (hne : ∃ i : a.root, prescribedRootElements hR i ^ 2 = (preimageCover C M).z) :
    let m := prescribedRootElements hR
    let z := (preimageCover C M).z
    ((IsKilling.rootSystem a).IsNotG2 →
      ∀ i, m i ^ 2 = z ↔ ∀ j, form.rootLength j ≤ form.rootLength i) ∧
    ((IsKilling.rootSystem a).IsG2 → ∀ i, m i ^ 2 = z) := by
  let P := IsKilling.rootSystem a
  let m := prescribedRootElements hR
  let Q := preimageCover C M
  have hz : Q.z ^ 2 = 1 := (pow_two Q.z).trans Q.z_mul_z
  have hs (i : a.root) : m i ^ 2 = 1 ∨ m i ^ 2 = Q.z :=
    prescribedRootElements_sq_eq_one_or_kernel hR i (f i) (hf i) (hdf i)
  obtain ⟨j, hj⟩ := hne
  constructor
  · intro h i
    let : P.IsNotG2 := h
    exact endpoint_sq_eq_kernel_iff_long_of_exists P form m Q.z hz Q.z_ne_one hs hparity
      (fun α β ↦ prescribedRootElements_sq_reflectionPerm hR f hf hdf hp ha ρ hρ hρi β α)
      ⟨j, fun h₁ ↦ Q.z_ne_one (hj.symm.trans h₁)⟩ i
  · intro h i
    let : P.IsG2 := h
    exact (endpoint_sq_eq_sq_of_isG2 P m Q.z hz hs hparity i j).trans hj

end Langlands.RealCoveringGroups
