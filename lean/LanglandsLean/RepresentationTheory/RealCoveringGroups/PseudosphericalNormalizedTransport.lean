import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedCompactGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactLieAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRootTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleRootNormalization
import Mathlib.Algebra.Lie.Weights.RootSystem

/-!
# Conjugation identities for the normalized rotations

The adjoint action of a normalized quarter rotation on the split Cartan is
the coroot reflection. These conjugations and the endpoint squares give the
comparison with the Cartan representation on any further covering group.
-/

noncomputable section

open scoped ContDiff Manifold
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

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

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
  {γ : a.root → ℝ → K̃[C, θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
  (f : a.root → RealCoveringGroup.RealSL 2 →* G)
  (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
  (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
  (hp : IsCoveringMap (C.proj : E → G))
  (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)

local instance : HasCentralRadical ℝ (GroupLieAlgebra IG G) :=
  hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)

include hR f hf hdf hp ha ρ hρ hρi

/-- Conjugation by a normalized quarter rotation sends a normalized root
rotation to that of the reflected root, up to reversal of the parameter.

Blueprint: unitary_shimura.pseudospherical_quarter_transport
-/
theorem normalizedQuarterRotation_conj_eq_or_reverse (α β : a.root) :
    ∃ ε : Bool, ∀ t : ℝ,
      γ β (Real.pi / 2) * γ α t * (γ β (Real.pi / 2))⁻¹ =
        γ ((IsKilling.rootSystem a).reflectionPerm β α) (if ε then t else -t) := by
  let P := IsKilling.rootSystem a
  have hφ := (hR.2.2.2.2.2 β).1
  have hγ := (hR.2.2.2.2.2 β).2.1
  have hH := normalizedRootHom_H_eq_coroot a _ θ hθ hθi ha hφ
  let w := P.coreflection β
  have hw (x : a) : α.1 x = (P.reflectionPerm β α).1 (w x) := by
    have hr := P.flip.coroot'_reflection (i := β) (j := P.reflectionPerm β α) x
    change P.root' (P.reflectionPerm β α) (w x) =
      P.root' (P.reflectionPerm β (P.reflectionPerm β α)) x at hr
    rw [P.reflectionPerm_involutive β α] at hr
    change P.root' α x = P.root' (P.reflectionPerm β α) (w x)
    exact hr.symm
  have hAd (x : a) : LieGroups.lieAdjoint (I := IG) (C.proj (γ β (Real.pi / 2) : E))
      (x : GroupLieAlgebra IG G) = (w x : GroupLieAlgebra IG G) := by
    have had := normalizedQuarterRotation_lieAdjoint_cartan_of_faithful ρ hρ hρi ha hφ hγ
      (f β) (hf β) (hdf β) x
    change LieGroups.lieAdjoint (I := IG) (C.proj (γ β (Real.pi / 2) : E))
      (x : GroupLieAlgebra IG G) = (x : GroupLieAlgebra IG G) - β.1 x • φ β sl2H at had
    rw [had, hH]
    simp only [w, P, RootPairing.coreflection_apply, RootPairing.root',
      IsKilling.rootSystem_toLinearMap_apply, IsKilling.rootSystem_root_apply,
      IsKilling.rootSystem_coroot_apply] <;> rfl
  rcases normalizedRootRotation_conj_eq_or_reverse_of_root_transport hR hp hφ.1 ha
      (γ β (Real.pi / 2)) α (P.reflectionPerm β α) w hw hAd with h | h
  · exact ⟨true, fun t ↦ Subtype.ext (h t)⟩
  · exact ⟨false, fun t ↦ Subtype.ext (h t)⟩

/-- The squares of the prescribed lifted endpoints are invariant under each
root reflection. Conjugation and inversion both fix every element of the
two-element central kernel.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem prescribedRootElements_sq_reflectionPerm (α β : a.root) :
    prescribedRootElements hR ((IsKilling.rootSystem a).reflectionPerm β α) ^ 2 =
      prescribedRootElements hR α ^ 2 := by
  let r := (IsKilling.rootSystem a).reflectionPerm β α
  let m (i : a.root) : E := prescribedRootElements hR i
  let s := (γ β (Real.pi / 2) : E)
  let j := (C.preimage M).subtype
  have hsq (i : a.root) : m i ^ 2 = 1 ∨ m i ^ 2 = C.z := by
    change j (prescribedRootElements hR i) ^ 2 = 1 ∨
      j (prescribedRootElements hR i) ^ 2 = C.z
    rw [← map_pow j]
    rcases prescribedRootElements_sq_eq_one_or_kernel hR i (f i) (hf i) (hdf i) with h | h
    · exact Or.inl (by rw [h, map_one])
    · exact Or.inr (congrArg j h)
  have hinv : (m r ^ 2)⁻¹ = m r ^ 2 := by
    rcases hsq r with h | h
    · rw [h, inv_one]
    · rw [h]
      exact inv_eq_of_mul_eq_one_right C.z_mul_z
  have hfix : MulAut.conj s (m α ^ 2) = m α ^ 2 := by
    rcases hsq α with h | h
    · rw [h, map_one]
    · rw [h, MulAut.conj_apply, ← C.z_central, mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨ε, h⟩ := normalizedQuarterRotation_conj_eq_or_reverse hR f hf hdf hp ha ρ hρ hρi α β
  have h' := congrArg (fun x : K̃[C, θ] ↦ (x : E)) (h Real.pi)
  apply Subtype.ext
  change m r ^ 2 = m α ^ 2
  rw [← hfix, map_pow]
  cases ε
  · have he : MulAut.conj s (m α) = (m r)⁻¹ :=
      h'.trans (congrArg Subtype.val ((hR.2.2.2.2.2 r).2.1.map_neg Real.pi))
    rw [he, inv_pow, hinv]
  · have he : MulAut.conj s (m α) = m r := h'
    rw [he]

/-- The quarter rotation transports an involutive endpoint to the prescribed
endpoint of the reflected root.

Blueprint: unitary_shimura.transported_root_rotations
-/
theorem prescribedRootElements_reflectionPerm_of_involutive (α β : a.root)
    (hα : prescribedRootElements hR α ^ 2 = 1) :
    let n : E := γ β (Real.pi / 2)
    (prescribedRootElements hR ((IsKilling.rootSystem a).reflectionPerm β α) : E) =
      n * (prescribedRootElements hR α : E) * n⁻¹ := by
  intro n
  let r := (IsKilling.rootSystem a).reflectionPerm β α
  let m (i : a.root) : E := prescribedRootElements hR i
  have hr : (prescribedRootElements hR r) ^ 2 = 1 :=
    (prescribedRootElements_sq_reflectionPerm hR f hf hdf hp ha ρ hρ hρi α β).trans hα
  have hsq : m r ^ 2 = 1 := congrArg (fun y : C.preimage M ↦ (y : E)) hr
  have hinv : (m r)⁻¹ = m r := inv_eq_of_mul_eq_one_right ((pow_two _).symm.trans hsq)
  obtain ⟨ε, h⟩ := normalizedQuarterRotation_conj_eq_or_reverse hR f hf hdf hp ha ρ hρ hρi α β
  have hπ := congrArg (fun x : K̃[C, θ] ↦ (x : E)) (h Real.pi)
  cases ε
  · have hrev : n * m α * n⁻¹ = (m r)⁻¹ :=
      hπ.trans (congrArg Subtype.val ((hR.2.2.2.2.2 r).2.1.map_neg Real.pi))
    exact (hrev.trans hinv).symm
  · exact hπ.symm


open scoped Classical in
/-- On the projected compact Cartan, reflection transports a coroot sign by
adding the reflecting coroot sign when the Cartan pairing is odd.

Blueprint: unitary_shimura.projected_cartan_sign_generation
-/
theorem projected_prescribedRootElements_reflection_eq_ite
    (hM : ∀ x : M, x ^ 2 = 1)
    (α β : a.root)
    (hparity : LieGroups.lieAdjoint (I := IG) (C.proj (prescribedRootElements hR α : E))
      (normalizedRootGenerator (φ β)) =
      if Even ((IsKilling.rootSystem a).pairingIn ℤ β α)
      then normalizedRootGenerator (φ β) else -normalizedRootGenerator (φ β)) :
    let p := (preimageCover C M).proj
    let m := fun i ↦ p (prescribedRootElements hR i)
    m ((IsKilling.rootSystem a).reflectionPerm β α) =
      if Even ((IsKilling.rootSystem a).pairingIn ℤ β α)
      then m α else m β * m α := by
  intro p m
  let r := (IsKilling.rootSystem a).reflectionPerm β α
  let n : E := γ β (Real.pi / 2)
  let n₀ := (IsKilling.rootSystem a).pairingIn ℤ β α
  have ht : C.proj (n * (prescribedRootElements hR α : E) * n⁻¹) = (m r : G) := by
    obtain ⟨ε, h⟩ := normalizedQuarterRotation_conj_eq_or_reverse hR f hf hdf hp ha ρ hρ hρi α β
    have hπ := congrArg (fun x : K̃[C, θ] ↦ (x : E)) (h Real.pi)
    cases ε
    · have hre : n * (prescribedRootElements hR α : E) * n⁻¹ =
          (prescribedRootElements hR r : E)⁻¹ :=
        hπ.trans (congrArg Subtype.val ((hR.2.2.2.2.2 r).2.1.map_neg Real.pi))
      have h' := congrArg C.proj hre
      rw [map_inv] at h'
      have hi : (m r)⁻¹ = m r :=
        inv_eq_of_mul_eq_one_right ((pow_two _).symm.trans (hM (m r)))
      exact h'.trans (congrArg (fun x : M ↦ (x : G)) hi)
    · exact congrArg C.proj hπ
  have he := quarterRotation_conj_eq_ite_of_lieAdjoint hR hp
    (hR.2.2.2.2.2 β).1.1 (prescribedRootElements hR α) β n₀ hparity
  have h := congrArg C.proj he
  change C.proj (n * (prescribedRootElements hR α : E) * n⁻¹) = _ at h
  rw [ht] at h
  by_cases hn : Even n₀
  · rw [if_pos hn] at h
    rw [if_pos hn]
    exact Subtype.ext h
  · rw [if_neg hn, map_mul] at h
    rw [if_neg hn]
    exact Subtype.ext h


/-- For the normalized root family, differential agreement at the simple
roots implies agreement and the level bound at every root on any further
covering group on which the action has been integrated.

Blueprint: unitary_shimura.pseudospherical_quarter_transport
-/
theorem normalized_pseudospherical_rotation_agreement_of_simple_roots
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (b : (IsKilling.rootSystem a).Base)
    {EU HU U V : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU]
    [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU}
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [ChartedSpace HU U]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (μ : Representation ℂ U V)
    (hμ : IsSmoothFiniteRepresentation (I := IU) hV μ)
    (q : U →* K̃[C, θ]) (hq : IsCoveringMap (q : U → K̃[C, θ]))
    (η : a.root → ℝ → U) (hη : ∀ α, ContMDiff 𝓘(ℝ, ℝ) IU ∞ (η α))
    (h0 : ∀ α, η α 0 = 1) (hadd : ∀ α s t, η α (s + t) = η α s * η α t)
    (hproj : ∀ α t, q (η α t) = γ α t)
    (δ : Representation ℂ (C.preimage M) V) (hg : (preimageCover C M).IsGenuine δ)
    (hps : IsPseudosphericalMType hR δ)
    (hsimple : ∀ α ∈ b.support,
      finiteRepresentationDifferential hV μ hμ (rootCompactGenerator (I := IU) (η α) (h0 α)) =
        pseudosphericalEndpointOperator δ (prescribedRootElements hR α)) :
    ∀ α, (finiteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := IU) (η α) (h0 α)) =
        pseudosphericalEndpointOperator δ (prescribedRootElements hR α)) ∧
      μ (η α Real.pi) = δ (prescribedRootElements hR α) ∧
      ∀ w : ℂ, (imaginaryFiniteRepresentationDifferential hV μ hμ
        (rootCompactGenerator (I := IU) (η α) (h0 α))).HasEigenvalue w → ‖w‖ ≤ 1 / 2 := by
  have hz : δ (preimageCover C M).z = -1 := LinearMap.ext hg
  have hj : Function.Injective (coveredCartanInclusion hR) := by
    intro m n h
    exact Subtype.ext (congrArg (fun x : K̃[C, θ] ↦ (x : E)) h)
  refine pseudospherical_rotation_agreement_of_simple_roots (IsKilling.rootSystem a) b hV μ hμ q hq
    (coveredCartanInclusion hR) hj
    η hη h0 hadd δ (prescribedRootElements hR) (preimageCover C M).z hz
    (fun α ↦ prescribedRootElements_sq_eq_one_or_kernel hR α (f α) (hf α) (hdf α)) hps.2
    (fun α ↦ (hproj α Real.pi).trans (Subtype.ext rfl)) ?_ ?_ ?_ hsimple
  · intro α _ n
    rcases normalizedRootRotation_conj_eq_or_reverse hR hp (hR.2.2.2.2.2 α).1.1 ha hAcomm n α
      with h | h
    · exact ⟨true, fun t ↦ by simp only [hproj]; exact Subtype.ext (h t)⟩
    · exact ⟨false, fun t ↦ by simp only [hproj]; exact Subtype.ext (h t)⟩
  · intro α
    obtain ⟨ε, h⟩ := normalizedQuarterRotation_conj_eq_or_reverse hR f hf hdf hp ha ρ hρ hρi α α
    refine ⟨ε, fun t ↦ ?_⟩
    have hc : Commute (γ α (Real.pi / 2)) (γ α t) := by
      rw [Commute, SemiconjBy, ← (hR.2.2.2.2.2 α).2.1.2.2.1,
        ← (hR.2.2.2.2.2 α).2.1.2.2.1, add_comm]
    simpa only [hproj, hc.eq, mul_assoc, mul_inv_cancel, mul_one] using h t
  · intro α β _
    obtain ⟨ε, h⟩ := normalizedQuarterRotation_conj_eq_or_reverse hR f hf hdf hp ha ρ hρ hρi α β
    exact ⟨ε, fun t ↦ by simpa only [hproj] using h t⟩

end Langlands.RealCoveringGroups
