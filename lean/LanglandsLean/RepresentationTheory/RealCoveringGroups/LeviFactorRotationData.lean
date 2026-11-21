import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCoveredCompactTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalNormalizedTransport

/-! # Normalized rotations on the connected sources of the Levi factors -/

noncomputable section

open LieAlgebra LieModule RealCoveringGroup
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed factor cover maps continuously and surjectively over
the base onto the connected source of the original Levi factor. In the
split case its projection is injective. In the nonsplit case this map is
the inverse of the equivalence with the prescribed connected cover.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_prescribedCover_map_to_connectedLeviFactor
    {H G V W : Type*} [Group H] [Group G] [Group V] [Group W]
    [TopologicalSpace H] [IsTopologicalGroup H] [ConnectedSpace H]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace V] [IsTopologicalGroup V]
    [TopologicalSpace W] [ConnectedSpace W]
    (C : AlgebraicDoubleCover G V) (hC : IsTopologicalDoubleCover C)
    (f : H →* G) (hf : Continuous f) (D : AlgebraicDoubleCover H W)
    (hD : Continuous D.proj) (covered : Prop)
    (hnon : covered → ∃ e : doubleCoverPullbackSubgroup C f ≃ₜ* W,
      (∀ x, D.proj (e x) = (doubleCoverPullback C f).proj x) ∧
        e (doubleCoverPullback C f).z = D.z)
    (hsplit : ¬ covered → ∃ s : H →* doubleCoverPullbackSubgroup C f,
      Continuous s ∧ (doubleCoverPullback C f).proj.comp s = MonoidHom.id H) :
    let R := Subgroup.connectedComponentOfOne (doubleCoverPullbackSubgroup C f)
    let p := (doubleCoverPullback C f).proj.comp R.subtype
    let g := (doubleCoverPullbackToTotal C f).comp R.subtype
    ∃ v : W →* R, Continuous v ∧ Function.Surjective v ∧
      (∀ x, p (v x) = D.proj x) ∧
      (¬ covered → Function.Injective p ∧ v D.z = 1) ∧
      (covered → ∃ eR : R ≃ₜ* W, v = eR.symm.toMonoidHom ∧
        (∀ x, D.proj (eR x) = p x) ∧ g (v D.z) = C.z) := by
  intro R p g
  classical
  by_cases h : covered
  · obtain ⟨e, he, hz⟩ := hnon h
    obtain ⟨eR, hproj, hzR⟩ := exists_connectedLeviFactor_equiv_over_projection C f D e he hz
    refine ⟨eR.symm.toMonoidHom, eR.symm.continuous, eR.symm.surjective, ?_,
      fun hn ↦ (hn h).elim, fun _ ↦ ⟨eR, rfl, hproj, hzR⟩⟩
    intro x
    exact (hproj (eR.symm x)).symm.trans (congrArg D.proj (eR.apply_symm_apply x))
  · obtain ⟨s, hs, hp⟩ := hsplit h
    have hP := isTopologicalDoubleCover_doubleCoverPullback C f hC hf
    obtain ⟨u, _, hu⟩ := exists_topologicalMulEquiv_connectedComponent_of_cover_section
      (doubleCoverPullback C f).proj hP.isLocalHomeomorph s hs hp
    have hpu (x : H) : p (u x) = x := DFunLike.congr_fun hu x
    refine ⟨u.toMonoidHom.comp D.proj, u.continuous.comp hD, u.surjective.comp D.surjective,
      fun x ↦ hpu (D.proj x), fun _ ↦ ⟨?_, ?_⟩, fun hn ↦ (h hn).elim⟩
    · have hlu : Function.LeftInverse p u := hpu
      have hul : Function.LeftInverse u p := hlu.rightInverse_of_surjective u.surjective
      exact hul.injective
    · change u (D.proj D.z) = 1
      rw [D.proj_z, map_one]

/-- A homomorphism over the base restricts to the inverse images of the
same subgroup.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
def leviFactorPreimageHom {G E Q : Type*} [Group G] [Group E] [Group Q]
    (p : Q →* G) (q : E →* G) (v : E →* Q) (hv : ∀ x, p (v x) = q x)
    (S : Subgroup G) : S.comap q →* S.comap p :=
  (v.comp (S.comap q).subtype).codRestrict _ (fun x ↦
    show p (v x) ∈ S from (hv x).symm ▸ x.property)

private theorem leviFactorPreimageHom_surjective
    {G E Q : Type*} [Group G] [Group E] [Group Q]
    (p : Q →* G) (q : E →* G) (v : E →* Q) (hv : ∀ x, p (v x) = q x)
    (hsurj : Function.Surjective v) (S : Subgroup G) :
    Function.Surjective (leviFactorPreimageHom p q v hv S) := by
  intro x
  obtain ⟨y, hy⟩ := hsurj (x : Q)
  have hyS : q y ∈ S := by rw [← hv, hy]; exact x.property
  exact ⟨⟨y, hyS⟩, Subtype.ext hy⟩

private theorem leviFactorPreimageHom_continuous
    {G E Q : Type*} [Group G] [Group E] [Group Q]
    [TopologicalSpace E] [TopologicalSpace Q]
    (p : Q →* G) (q : E →* G) (v : E →* Q) (hv : ∀ x, p (v x) = q x)
    (hc : Continuous v) (S : Subgroup G) :
    Continuous (leviFactorPreimageHom p q v hv S) :=
  (hc.comp continuous_subtype_val).subtype_mk _

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [ChartedSpace F H] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, F) H) :=
  inferInstanceAs (FiniteDimensional ℝ F)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- The images of the prescribed normalized rotations give the smooth
generating rotations and Cartan half-turns on the actual factor source.
The period, projection, and reflection identities hold on that source.
If its projection is injective, the half-turns are involutive.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem leviFactor_rotations_of_prescribedCover
    {EG EK EQ ET G E Q A : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [FiniteDimensional ℝ EQ]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [Group E] [TopologicalSpace E] [T2Space E] [IsTopologicalGroup E]
    [Group Q] [TopologicalSpace Q]
    (D : AlgebraicDoubleCover G E) (hD : IsCoveringMap (D.proj : E → G))
    (p : Q →* G) (v : E →* Q) (hv : ∀ x, p (v x) = D.proj x)
    (hc : Continuous v) (hvS : Function.Surjective v)
    (B : Subgroup G) (θ : MulAut G)
    (hs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ)
    (hsi : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ.symm)
    [ChartedSpace ET (borelThetaIntersection θ B)]
    [LieGroup 𝓘(ℝ, ET) ∞ (borelThetaIntersection θ B)]
    [ChartedSpace EK (D.preimage (cartanFixedSubgroup θ))]
    [LieGroup 𝓘(ℝ, EK) ∞ (D.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (D.preimage (cartanFixedSubgroup θ))]
    [ConnectedSpace (D.preimage (cartanFixedSubgroup θ))]
    [ChartedSpace EQ ((cartanFixedSubgroup θ).comap p)]
    [LieGroup 𝓘(ℝ, EQ) ∞ ((cartanFixedSubgroup θ).comap p)]
    (hKproj : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞
      (D.proj.comp (D.preimage (cartanFixedSubgroup θ)).subtype))
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (hneg : ∀ X : a, mulAutDifferential θ hs hsi (X : GroupLieAlgebra 𝓘(ℝ, EG) G) =
      -(X : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (rot : a.root → ℝ → D.preimage (cartanFixedSubgroup θ))
    (hR : IsNormalizedRootFamily (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK)) (IA := 𝓘(ℝ, ET))
      D B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a φ rot)
    (f : a.root → RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (ρ : G →* Aˣ) (hρ : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ) :
    let K := cartanFixedSubgroup θ
    let M := compactCartanIntersection θ B
    let vK := leviFactorPreimageHom p D.proj v hv K
    let vM := leviFactorPreimageHom p D.proj v hv M
    let j : M.comap p →* K.comap p := Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
    let γ (α : a.root) (t : ℝ) := vK (rot α t)
    let m (α : a.root) := vM (prescribedRootElements hR α)
    (∀ α, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EQ) ∞ (γ α)) ∧
    (∀ α, γ α 0 = 1) ∧
    (∀ α s t, γ α (s + t) = γ α s * γ α t) ∧
    (∀ α, γ α (4 * Real.pi) = 1) ∧
    Subgroup.closure (Set.range fun z : a.root × ℝ ↦ γ z.1 z.2) = ⊤ ∧
    (∀ α t, p (γ α t) = f α (sl2Rotation t)) ∧
    (∀ α, j (m α) = γ α Real.pi) ∧
    (∀ α β, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
      γ β (Real.pi / 2) * γ α t * (γ β (Real.pi / 2))⁻¹ =
        γ ((IsKilling.rootSystem a).reflectionPerm β α) (ε * t)) ∧
    (Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤ →
      Subgroup.closure (Set.range m) = ⊤) ∧
    (Function.Injective p → ∀ α, m α ^ 2 = 1) := by
  intro K M vK vM j γ m
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let : CompleteSpace EQ := FiniteDimensional.complete ℝ EQ
  let : HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G) :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  let kmap : D.preimage (cartanFixedSubgroup θ) →* (cartanFixedSubgroup θ).comap p := vK
  have hvKs : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EQ) ∞ kmap :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom kmap
      (leviFactorPreimageHom_continuous p D.proj v hv hc K)
  have hrot (α : a.root) :=
    (hR.2.2.2.2.2 α).2.1
  have hgenK : Subgroup.closure (Set.range fun z : a.root × ℝ ↦ rot z.1 z.2) = ⊤ := by
    rw [closure_compactRootRotations_eq_connectedComponentOfOne hR hD hKproj hneg]
    apply SetLike.coe_injective
    exact PreconnectedSpace.connectedComponent_eq_univ _
  have hproj (α : a.root) (t : ℝ) : p (γ α t) = f α (sl2Rotation t) :=
    (hv (rot α t)).trans
      (congrFun ((hrot α).project_eq_map_sl2Rotation hKproj (f α) (hf α) (hdf α)) t)
  have hj (α : a.root) : j (m α) = γ α Real.pi := Subtype.ext rfl
  refine ⟨fun α ↦ hvKs.comp (hrot α).1, ?_, ?_, ?_, ?_, hproj, hj, ?_, ?_, ?_⟩
  · intro α
    change vK (rot α 0) = 1
    rw [(hrot α).2.1, map_one]
  · intro α s t
    change vK (rot α (s + t)) = vK (rot α s) * vK (rot α t)
    rw [(hrot α).2.2.1, map_mul]
  · intro α
    change vK (rot α (4 * Real.pi)) = 1
    rw [(hrot α).four_pi_of_integrates D hD K hKproj (f α) (hf α) (hdf α), map_one]
  · have h := congrArg (Subgroup.map vK) hgenK
    rw [MonoidHom.map_closure, ← Set.range_comp,
      Subgroup.map_top_of_surjective vK (leviFactorPreimageHom_surjective p D.proj v hv hvS K)] at h
    exact h
  · intro α β
    obtain ⟨ε, he⟩ := normalizedQuarterRotation_conj_eq_or_reverse hR f hf hdf hD hneg ρ hρ hρi α β
    cases ε
    · exact ⟨-1, Or.inr rfl, fun t ↦ by
        simpa only [map_mul, map_inv, Bool.false_eq_true, if_false, neg_one_mul] using
          congrArg vK (he t)⟩
    · exact ⟨1, Or.inl rfl, fun t ↦ by
        simpa only [map_mul, map_inv, if_true, one_mul] using congrArg vK (he t)⟩
  · intro hgenM
    have h := congrArg (Subgroup.map vM) hgenM
    rw [MonoidHom.map_closure, ← Set.range_comp,
      Subgroup.map_top_of_surjective vM (leviFactorPreimageHom_surjective p D.proj v hv hvS M)] at h
    exact h
  · intro hp α
    apply Subtype.ext
    apply hp
    change p ((m α : Q) ^ 2) = p 1
    have hπ : p (m α) = f α (-1) :=
      (congrArg (fun x : K.comap p ↦ p x) (hj α)).trans
        ((hproj α Real.pi).trans (congrArg (f α) sl2Rotation_pi))
    rw [map_pow, map_one, hπ, ← map_pow, neg_one_sq, map_one]

/-- The prescribed normalized rotations descend to the connected source
of the pullback, in both the split and nonsplit cases. Their half-turns
project to generators of the compact Cartan of the base factor.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem exists_originalLeviFactor_connectedRotations
    {H G V W I : Type*} [Group H] [Group G] [Group V] [Group W]
    [TopologicalSpace H] [IsTopologicalGroup H] [ConnectedSpace H]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace V] [IsTopologicalGroup V]
    [TopologicalSpace W] [ConnectedSpace W]
    (C : AlgebraicDoubleCover G V) (hC : IsTopologicalDoubleCover C)
    (f : H →* G) (hf : Continuous f) (D : AlgebraicDoubleCover H W)
    (hD : Continuous D.proj) (covered : Prop)
    (hnon : covered → ∃ e : doubleCoverPullbackSubgroup C f ≃ₜ* W,
      (∀ x, D.proj (e x) = (doubleCoverPullback C f).proj x) ∧
        e (doubleCoverPullback C f).z = D.z)
    (hsplit : ¬ covered → ∃ s : H →* doubleCoverPullbackSubgroup C f,
      Continuous s ∧ (doubleCoverPullback C f).proj.comp s = MonoidHom.id H)
    (B K : Subgroup H) (reflection : I → I → I) (q : I → RealSL 2 →* H)
    (rot : I → ℝ → D.preimage K) (m : I → D.preimage (B ⊓ K))
    (hcont : ∀ a, Continuous (rot a)) (hzero : ∀ a, rot a 0 = 1)
    (hmul : ∀ a s t, rot a (s + t) = rot a s * rot a t)
    (hper : ∀ a, rot a (4 * Real.pi) = 1)
    (hgen : Subgroup.closure (Set.range fun z : I × ℝ ↦ rot z.1 z.2) = ⊤)
    (hproj : ∀ a t, D.proj (rot a t) = q a (sl2Rotation t))
    (hhalf : ∀ a,
      (Subgroup.inclusion (Subgroup.comap_mono inf_le_right) :
        D.preimage (B ⊓ K) →* D.preimage K) (m a) = rot a Real.pi)
    (hgenM : Subgroup.closure (Set.range m) = ⊤)
    (hquarter : ∀ a b, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
      rot b (Real.pi / 2) * rot a t * (rot b (Real.pi / 2))⁻¹ =
        rot (reflection b a) (ε * t)) :
    let R := Subgroup.connectedComponentOfOne (doubleCoverPullbackSubgroup C f)
    let p := (doubleCoverPullback C f).proj.comp R.subtype
    ∃ (γ : I → ℝ → K.comap p) (endR : I → ↥(B.comap p ⊓ K.comap p)),
      (∀ a, Continuous (γ a)) ∧
      (∀ a, γ a 0 = 1) ∧
      (∀ a s t, γ a (s + t) = γ a s * γ a t) ∧
      (∀ a, γ a (4 * Real.pi) = 1) ∧
      Subgroup.closure (Set.range fun z : I × ℝ ↦ γ z.1 z.2) = ⊤ ∧
      (∀ a t, p (γ a t) = q a (sl2Rotation t)) ∧
      (∀ a, Subgroup.inclusion (show B.comap p ⊓ K.comap p ≤ K.comap p from inf_le_right)
        (endR a) = γ a Real.pi) ∧
      (∀ a b, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
        γ b (Real.pi / 2) * γ a t * (γ b (Real.pi / 2))⁻¹ =
          γ (reflection b a) (ε * t)) ∧
      Subgroup.closure (Set.range fun a ↦ q a (-1)) = B ⊓ K := by
  intro R p
  obtain ⟨v, hv, hvS, hp, _, _⟩ :=
    exists_prescribedCover_map_to_connectedLeviFactor C hC f hf D hD covered hnon hsplit
  let vK : D.preimage K →* K.comap p := leviFactorPreimageHom p D.proj v hp K
  let vM : D.preimage (B ⊓ K) →* ↥((B ⊓ K).comap p) :=
    leviFactorPreimageHom p D.proj v hp (B ⊓ K)
  let γ (a : I) (t : ℝ) := vK (rot a t)
  let endR (a : I) : ↥(B.comap p ⊓ K.comap p) :=
    ⟨(vM (m a) : R), (vM (m a)).property⟩
  have hhalfR (a : I) :
      Subgroup.inclusion (show B.comap p ⊓ K.comap p ≤ K.comap p from inf_le_right)
          (endR a) = γ a Real.pi := by
    apply Subtype.ext
    exact congrArg (fun x : D.preimage K ↦ v (x : W)) (hhalf a)
  refine ⟨γ, endR,
    fun a ↦ (leviFactorPreimageHom_continuous p D.proj v hp hv K).comp (hcont a),
    ?_, ?_, ?_, ?_, fun a t ↦ (hp (rot a t)).trans (hproj a t), hhalfR, ?_, ?_⟩
  · intro a
    change vK (rot a 0) = 1
    rw [hzero, map_one]
  · intro a s t
    change vK (rot a (s + t)) = vK (rot a s) * vK (rot a t)
    rw [hmul, map_mul]
  · intro a
    change vK (rot a (4 * Real.pi)) = 1
    rw [hper, map_one]
  · have h := congrArg (Subgroup.map vK) hgen
    rw [MonoidHom.map_closure, ← Set.range_comp,
      Subgroup.map_top_of_surjective vK (leviFactorPreimageHom_surjective p D.proj v hp hvS K)] at h
    exact h
  · intro a b
    obtain ⟨ε, hε, h⟩ := hquarter a b
    exact ⟨ε, hε, fun t ↦ by
      simpa only [γ, map_mul, map_inv] using congrArg vK (h t)⟩
  · let π := D.proj.comp (D.preimage (B ⊓ K)).subtype
    have hπ (a : I) : π (m a) = q a (-1) :=
      (congrArg (fun x : D.preimage K ↦ D.proj (x : W)) (hhalf a)).trans
        ((hproj a Real.pi).trans (congrArg (q a) sl2Rotation_pi))
    have himage : (⊤ : Subgroup (D.preimage (B ⊓ K))).map π = B ⊓ K := by
      ext x
      constructor
      · rintro ⟨y, _, rfl⟩
        exact y.property
      · intro hx
        obtain ⟨y, hy⟩ := D.surjective x
        have hyM : y ∈ D.preimage (B ⊓ K) := by
          change D.proj y ∈ B ⊓ K
          rwa [hy]
        exact ⟨⟨y, hyM⟩, Subgroup.mem_top _, hy⟩
    have h := congrArg (Subgroup.map π) hgenM
    rw [MonoidHom.map_closure, ← Set.range_comp, himage] at h
    simpa only [Function.comp_def, hπ] using h

set_option backward.isDefEq.respectTransparency false in
/-- The original normalized root family on the prescribed simple cover
gives the rotations on the connected source of the actual pullback.
The projected half-turns generate the full compact Cartan of the base.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_originalLeviFactor_connectedNormalizedRotations
    {EG EK ET G H V W A : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [T2Space H] [IsTopologicalGroup H] [ConnectedSpace H]
    [ChartedSpace EG H] [LieGroup 𝓘(ℝ, EG) ∞ H]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [T2Space W] [ConnectedSpace W]
    (C : AlgebraicDoubleCover G V) (hC : IsTopologicalDoubleCover C)
    (g : H →* G) (hg : Continuous g)
    (D : AlgebraicDoubleCover H W) (hD : IsCoveringMap (D.proj : W → H))
    (covered : Prop)
    (hnon : covered → ∃ e : doubleCoverPullbackSubgroup C g ≃ₜ* W,
      (∀ x, D.proj (e x) = (doubleCoverPullback C g).proj x) ∧
        e (doubleCoverPullback C g).z = D.z)
    (hsplit : ¬ covered → ∃ s : H →* doubleCoverPullbackSubgroup C g,
      Continuous s ∧ (doubleCoverPullback C g).proj.comp s = MonoidHom.id H)
    (B : Subgroup H) (θ : MulAut H)
    (hs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ)
    (hsi : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ.symm)
    [ChartedSpace ET (borelThetaIntersection θ B)] [LieGroup 𝓘(ℝ, ET) ∞ (borelThetaIntersection θ B)]
    [ChartedSpace EK (D.preimage (cartanFixedSubgroup θ))]
    [LieGroup 𝓘(ℝ, EK) ∞ (D.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (D.preimage (cartanFixedSubgroup θ))]
    [ConnectedSpace (D.preimage (cartanFixedSubgroup θ))]
    (hKproj : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞
      (D.proj.comp (D.preimage (cartanFixedSubgroup θ)).subtype))
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, EG) H)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) H)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) H)]
    (hneg : ∀ X : a, mulAutDifferential θ hs hsi (X : GroupLieAlgebra 𝓘(ℝ, EG) H) =
      -(X : GroupLieAlgebra 𝓘(ℝ, EG) H))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) H)
    (rot : a.root → ℝ → D.preimage (cartanFixedSubgroup θ))
    (hR : IsNormalizedRootFamily (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK)) (IA := 𝓘(ℝ, ET))
      D B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a φ rot)
    (hgenM : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤)
    (q : a.root → RealSL 2 →* H)
    (hq : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ (q α))
    (hdq : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) (q α) 1 X = φ α (sl2TangentLieEquiv X))
    (ρ : H →* Aˣ) (hρ : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ) :
    let K := cartanFixedSubgroup θ
    let R := Subgroup.connectedComponentOfOne (doubleCoverPullbackSubgroup C g)
    let p := (doubleCoverPullback C g).proj.comp R.subtype
    ∃ (γ : a.root → ℝ → K.comap p) (endR : a.root → ↥(B.comap p ⊓ K.comap p)),
      (∀ α, Continuous (γ α)) ∧ (∀ α, γ α 0 = 1) ∧
      (∀ α s t, γ α (s + t) = γ α s * γ α t) ∧ (∀ α, γ α (4 * Real.pi) = 1) ∧
      Subgroup.closure (Set.range fun z : a.root × ℝ ↦ γ z.1 z.2) = ⊤ ∧
      (∀ α t, p (γ α t) = q α (sl2Rotation t)) ∧
      (∀ α, Subgroup.inclusion (show B.comap p ⊓ K.comap p ≤ K.comap p from inf_le_right)
        (endR α) = γ α Real.pi) ∧
      (∀ α β, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
        γ β (Real.pi / 2) * γ α t * (γ β (Real.pi / 2))⁻¹ =
          γ ((IsKilling.rootSystem a).reflectionPerm β α) (ε * t)) ∧
      Subgroup.closure (Set.range fun α ↦ q α (-1)) = B ⊓ K := by
  intro K R p
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let : HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) H) :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  have hrot (α : a.root) := (hR.2.2.2.2.2 α).2.1
  have hgenK : Subgroup.closure (Set.range fun z : a.root × ℝ ↦ rot z.1 z.2) = ⊤ := by
    rw [closure_compactRootRotations_eq_connectedComponentOfOne hR hD hKproj hneg]
    apply SetLike.coe_injective
    exact PreconnectedSpace.connectedComponent_eq_univ _
  let eM : D.preimage (compactCartanIntersection θ B) ≃* D.preimage (B ⊓ K) :=
    MulEquiv.subgroupCongr (congrArg D.preimage (compactCartanIntersection_eq θ B))
  let m (α : a.root) := eM (prescribedRootElements hR α)
  have hm : Subgroup.closure (Set.range m) = ⊤ := by
    have h := congrArg (Subgroup.map eM.toMonoidHom) hgenM
    rw [MonoidHom.map_closure, ← Set.range_comp,
      Subgroup.map_top_of_surjective eM.toMonoidHom eM.surjective] at h
    exact h
  refine exists_originalLeviFactor_connectedRotations C hC g hg D hD.continuous covered hnon hsplit
    B K (fun β α ↦ (IsKilling.rootSystem a).reflectionPerm β α) q rot m
    (fun α ↦ (hrot α).1.continuous) (fun α ↦ (hrot α).2.1) (fun α ↦ (hrot α).2.2.1)
    (fun α ↦ (hrot α).four_pi_of_integrates D hD K hKproj (q α) (hq α) (hdq α)) hgenK
    (fun α ↦ congrFun ((hrot α).project_eq_map_sl2Rotation hKproj (q α) (hq α) (hdq α)))
    (fun α ↦ Subtype.ext rfl) hm ?_
  intro α β
  obtain ⟨ε, he⟩ := normalizedQuarterRotation_conj_eq_or_reverse hR q hq hdq hD hneg ρ hρ hρi α β
  cases ε
  · exact ⟨-1, Or.inr rfl, fun t ↦ by
      simpa only [Bool.false_eq_true, if_false, neg_one_mul] using he t⟩
  · exact ⟨1, Or.inl rfl, fun t ↦ by simpa only [if_true, one_mul] using he t⟩

end Langlands.RealCoveringGroups
