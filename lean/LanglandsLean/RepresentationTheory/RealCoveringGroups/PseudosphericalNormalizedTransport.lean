import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalQuarterTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedCompactGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactLieAction

/-!
# Conjugation identities for the normalized rotations

The adjoint action of a normalized quarter rotation on the split Cartan is
the coroot reflection. These conjugations and the endpoint squares give the
comparison with the Cartan representation on any further covering group.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

/-!
## Transport of the simple-root comparison to all rotations

The projected conjugation law determines the corresponding conjugation of
lifted curves by covering uniqueness. The comparison with the Cartan action
then propagates by the induction principle for simple reflections.
-/

section

variable {E H K G M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [ChartedSpace H K]
  [Group G] [TopologicalSpace G] [Group M]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- With the indicated conjugation laws for the projected rotations, agreement
of the differentials at the simple roots implies agreement of the differentials,
endpoints and level bounds at every root.

Blueprint: unitary_shimura.pseudospherical_quarter_transport
-/
theorem pseudospherical_rotation_agreement_of_simple_roots
    {ι R X Y : Type*} [Finite ι] [CommRing R] [IsDomain R] [CharZero R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (P : RootPairing ι R X Y) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (q : K →* G) (hq : IsCoveringMap (q : K → G)) (j : M →* G) (hj : Function.Injective j)
    (γ : ι → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (h0 : ∀ i, γ i 0 = 1)
    (hmul : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (δ : Representation ℂ M V) (m : ι → M) (z : M) (hz : δ z = -1)
    (hsq : ∀ i, m i ^ 2 = 1 ∨ m i ^ 2 = z)
    (hps : ∀ i, ¬ Module.End.HasEigenvalue (δ (m i)) (-1 : ℂ))
    (hπ : ∀ i, q (γ i Real.pi) = j (m i))
    (hcartan : ∀ k ∈ b.support, ∀ n : M, ∃ ε : Bool, ∀ t,
      j n * q (γ k t) * (j n)⁻¹ = q (γ k (if ε then t else -t)))
    (hneg : ∀ i, ∃ ε : Bool, ∀ t,
      q (γ i t) = q (γ (P.reflectionPerm i i) (if ε then t else -t)))
    (hreflect : ∀ i k, k ∈ b.support → ∃ ε : Bool, ∀ t,
      q (γ k (Real.pi / 2)) * q (γ i t) * (q (γ k (Real.pi / 2)))⁻¹ =
        q (γ (P.reflectionPerm k i) (if ε then t else -t)))
    (hsimple : ∀ i ∈ b.support,
      finiteRepresentationDifferential hV μ hμ (rootCompactGenerator (I := I) (γ i) (h0 i)) =
        pseudosphericalEndpointOperator δ (m i)) :
    ∀ i, (finiteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := I) (γ i) (h0 i)) = pseudosphericalEndpointOperator δ (m i)) ∧
      μ (γ i Real.pi) = δ (m i) ∧
      ∀ w : ℂ, (imaginaryFiniteRepresentationDifferential hV μ hμ
        (rootCompactGenerator (I := I) (γ i) (h0 i))).HasEigenvalue w → ‖w‖ ≤ 1 / 2 := by
  have hinv (i : ι) (t : ℝ) : γ i (-t) = (γ i t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hmul, neg_add_cancel, h0]
  have hLift (i k : ι) (a : K) (ε : Bool)
      (hp : ∀ t, q a * q (γ i t) * (q a)⁻¹ = q (γ k (if ε then t else -t))) :
      (∀ t, a * γ i t * a⁻¹ = γ k (if ε then t else -t)) ∧
        j (if ε then m k else (m k)⁻¹) = q a * j (m i) * (q a)⁻¹ := by
    constructor
    · have hf : Continuous (fun t : ℝ ↦ a * γ i t * a⁻¹) :=
        (continuous_const.mul (hs i).continuous).mul continuous_const
      have hg : Continuous (fun t : ℝ ↦ γ k (if ε then t else -t)) := by
        cases ε
        · exact (hs k).continuous.comp continuous_neg
        · exact (hs k).continuous
      have he := hq.eq_of_comp_eq hf hg (a := (0 : ℝ))
        (funext fun t ↦ by simpa only [Function.comp_apply, map_mul, map_inv] using hp t)
        (by simp [h0])
      exact congrFun he
    · have he := (hp Real.pi).symm
      cases ε
      · simpa only [Bool.false_eq_true, if_false, hinv, map_inv, hπ] using he
      · simpa [hπ] using he
  let D (i : ι) := finiteRepresentationDifferential hV μ hμ
    (rootCompactGenerator (I := I) (γ i) (h0 i))
  have hAll (i : ι) : D i = pseudosphericalEndpointOperator δ (m i) := by
    refine b.induction_reflect i ?_ hsimple ?_
    · intro i hi
      obtain ⟨ε, hp⟩ := hneg i
      let k := P.reflectionPerm i i
      obtain ⟨hcurve, hm⟩ := hLift i k 1 ε (fun t ↦ by simpa using hp t)
      have he : (if ε then m k else (m k)⁻¹) = m i := hj (by simpa using hm)
      exact differential_eq_endpointOperator_of_conjugate_curves hV μ hμ
        (γ i) (γ k) (hs i) (hs k) (h0 i) (h0 k) δ (m i) (m k) 1 ε hcurve
        (by rw [he, map_one, one_mul, mul_one]) hi
    · intro i k hi hk
      obtain ⟨ε, hp⟩ := hreflect i k hk
      let l := P.reflectionPerm k i
      let a := γ k (Real.pi / 2)
      obtain ⟨hcurve, hm⟩ := hLift i l a ε hp
      obtain ⟨s, hsign⟩ := hcartan k hk (m i)
      have he := quarter_rotation_mul_eq_of_projected_conj hV μ hμ q j hj
        (γ k) (hs k) (h0 k) (hmul k) δ (m k) (m i) (if ε then m l else (m l)⁻¹)
        z hz (hsq k) (hps k) (hsimple k hk) (hπ k) s hsign hm
      exact differential_eq_endpointOperator_of_conjugate_curves hV μ hμ
        (γ i) (γ l) (hs i) (hs l) (h0 i) (h0 l) δ (m i) (m l) a ε hcurve he hi
  intro i
  exact ⟨hAll i, endpoint_eq_and_level_of_differential_eq_endpointOperator
    hV μ hμ (γ i) (hs i) (h0 i) (hmul i) δ (m i) z hz (hsq i) (hps i) (hAll i)⟩

end

open LieAlgebra LieModule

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

attribute [local instance] finiteDimensionalGroupLieAlgebra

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
