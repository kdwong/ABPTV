import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCoveredSeriesTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCartanConjugateConstituents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitSeriesTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRestrictionClasses

/-! # The chosen genuine Cartan coefficient on a simple Levi factor -/

noncomputable section

open LieAlgebra LieModule RealCoveringGroup
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The second projection on a full factor pullback restricts to
the inverse image of each ambient subgroup.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
def doubleCoverPullbackPreimageToAmbient
    {G X H : Type*} [Group G] [Group X] [Group H]
    (C : AlgebraicDoubleCover G X) (f : H →* G) (B : Subgroup G) :
    (doubleCoverPullback C f).preimage (B.comap f) →* C.preimage B :=
  ((doubleCoverPullbackToTotal C f).comp ((doubleCoverPullback C f).preimage (B.comap f)).subtype).codRestrict _
    (fun x ↦ by
      change C.proj x.val.val.2 ∈ B
      rw [← x.val.property]
      exact x.property)


local instance leviGenuineSeries_finiteDimensional {F H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [ChartedSpace F H] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, F) H) :=
  inferInstanceAs (FiniteDimensional ℝ F)

section PullbackConjugation

variable {H G X : Type*} [Group H] [Group G] [Group X]
  [TopologicalSpace H] [TopologicalSpace X] [IsTopologicalGroup X]
  (C : AlgebraicDoubleCover G X) (f : H →* G) (u : X) (a : H ≃ₜ* H)
  (ha : ∀ x, f (a x) = C.proj u * f x * (C.proj u)⁻¹)

local notation "P" => doubleCoverPullbackSubgroup C f
local notation "q" => C.proj.comp (doubleCoverPullbackToTotal C f)
local notation "e" => doubleCoverPullbackContinuousMulEquivOfConj C f u a ha

private theorem pullbackConj_projection (x : P) :
    q (e x) = C.proj u * q x * (C.proj u)⁻¹ := by
  change C.proj (u * x.val.2 * u⁻¹) = C.proj u * C.proj x.val.2 * (C.proj u)⁻¹
  rw [map_mul, map_mul, map_inv]

private def pullbackConjSubgroupEquiv (T : Subgroup G) (hu : C.proj u ∈ T) :
    T.comap q ≃* T.comap q := by
  have hT (x : P) : e x ∈ T.comap q ↔ x ∈ T.comap q := by
    change q (e x) ∈ T ↔ q x ∈ T
    rw [pullbackConj_projection C f u a ha]
    constructor
    · intro hx
      have h := T.mul_mem (T.mul_mem (T.inv_mem hu) hx) hu
      simpa [mul_assoc] using h
    · intro hx
      exact T.mul_mem (T.mul_mem hu hx) (T.inv_mem hu)
  exact
    { toFun := fun x ↦ ⟨e x, (hT x).mpr x.property⟩
      invFun := fun x ↦ ⟨(e).symm x, (hT ((e).symm x)).mp (by
        rw [(e).apply_symm_apply]
        exact x.property)⟩
      left_inv := fun x ↦ Subtype.ext ((e).symm_apply_apply x)
      right_inv := fun x ↦ Subtype.ext ((e).apply_symm_apply x)
      map_mul' := fun x y ↦ Subtype.ext ((e).map_mul (x : P) (y : P)) }

private theorem eq_curves_of_discrete_ker
    {Y Z : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [Group Z]
    (p : Y →* Z) [DiscreteTopology p.ker] (r s : ℝ → Y)
    (hr : Continuous r) (hs : Continuous s) (h₀ : r 0 = s 0) (hp : ∀ t, p (r t) = p (s t)) :
    ∀ t, r t = s t := by
  let c (t : ℝ) : p.ker := ⟨r t * (s t)⁻¹, by
    change p (r t * (s t)⁻¹) = 1
    rw [map_mul, map_inv, hp t, mul_inv_cancel]⟩
  have hc : Continuous c := (hr.mul hs.inv).subtype_mk _
  intro t
  have h := congrArg Subtype.val (TotallyDisconnectedSpace.eq_of_continuous c hc t 0)
  change r t * (s t)⁻¹ = r 0 * (s 0)⁻¹ at h
  rw [h₀, mul_inv_cancel, mul_inv_eq_one] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
set_option synthInstance.maxHeartbeats 240000 in
/-- For the original nonsplit factor, the distinguished constituent
has the same unitarizability for any two irreducible constituents of the
pullback of the ambient Cartan coefficient. Both compact extensions have
level at most one half. Conjugation by the ambient Cartan acts on the
original factor and preserves or reverses each projected root rotation.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem doubleCoverPullback_distinguished_unitarizable_iff_of_cartan_constituents
    {F Fₖ A A₀ U V W J : Type*}
    [IsTopologicalGroup H] [T2Space H] [T2Space X] [Finite f.ker]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Fₖ] [NormedSpace ℝ Fₖ] [FiniteDimensional ℝ Fₖ]
    [ChartedSpace F P] [LieGroup 𝓘(ℝ, F) ∞ P]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup A₀] [Module ℝ A₀]
    [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (B K : Subgroup G) [Finite ((B ⊓ K).comap q)]
    [ChartedSpace Fₖ (K.comap q)] [LieGroup 𝓘(ℝ, Fₖ) ∞ (K.comap q)]
    (hlift : ∀ x : C.preimage (B ⊓ K), ∃ b : H ≃ₜ* H, ∀ y,
      f (b y) = C.proj (x : X) * f y * (C.proj (x : X))⁻¹)
    (m : B.comap q →* (B ⊓ K).comap q) [ConnectedSpace m.ker] (hm : Continuous m)
    (hret : m.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_left)) =
      MonoidHom.id ((B ⊓ K).comap q))
    (ℓ : B.comap q →* Multiplicative A) (ℓ₀ : B →* Multiplicative A₀)
    (d : A →ₗ[ℝ] A₀) (hd : Function.Injective d)
    (hlog : ∀ x, d (ℓ x).toAdd = (ℓ₀ ((q).subgroupComap B x)).toAdd)
    (ρ : Representation ℂ (C.preimage (B ⊓ K)) U) [Representation.IsIrreducible ρ]
    (τ : Representation ℂ ((B ⊓ K).comap q) V) [Representation.IsIrreducible τ]
    (σ : Representation ℂ ((B ⊓ K).comap q) W) [Representation.IsIrreducible σ]
    (μ : Representation ℂ (K.comap q) V) (η : Representation ℂ (K.comap q) W)
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Fₖ)) inferInstance μ)
    (hη : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Fₖ)) inferInstance η)
    (rot : J → ℝ → K.comap q)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fₖ) ∞ (rot i))
    (h₀ : ∀ i, rot i 0 = 1)
    (hmul : ∀ i t z, rot i (t + z) = rot i t * rot i z)
    (hper : ∀ i, rot i (4 * Real.pi) = 1)
    (hgen : Subgroup.closure (Set.range fun p : J × ℝ ↦ rot p.1 p.2) = ⊤)
    (hμlevel : HasRepresentationLevelAtMost inferInstance μ hμ
      (fun i ↦ rootCompactGenerator (I := 𝓘(ℝ, Fₖ)) (rot i) (h₀ i)) (1 / 2))
    (hηlevel : HasRepresentationLevelAtMost inferInstance η hη
      (fun i ↦ rootCompactGenerator (I := 𝓘(ℝ, Fₖ)) (rot i) (h₀ i)) (1 / 2))
    (hrot : ∀ (x : C.preimage (B ⊓ K)) i,
      (∀ t, (C.proj (x : X))⁻¹ * q (rot i t) * C.proj (x : X) = q (rot i t)) ∨
        (∀ t, (C.proj (x : X))⁻¹ * q (rot i t) * C.proj (x : X) = q (rot i (-t))))
    (endM : J → (B ⊓ K).comap q)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let iM : (B ⊓ K).comap q →* K.comap q := Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
    let jM := (doubleCoverPullbackToTotal C f).subgroupComap (C.preimage (B ⊓ K))
    let R := normalizedPrincipalSeries 𝓘(ℝ, F) (B.comap q) (K.comap q) m ℓ τ roots ν
    let S := normalizedPrincipalSeries 𝓘(ℝ, F) (B.comap q) (K.comap q) m ℓ σ roots ν
    let : AddCommGroup R.toSubmodule := Submodule.addCommGroup (R := ℂ) R.toSubmodule
    let : AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule
    (∀ i, iM (endM i) = rot i Real.pi) →
    μ.comp iM = τ → η.comp iM = σ →
    (∃ i : Representation.IntertwiningMap τ (ρ.comp jM), Function.Injective i) →
    (∃ i : Representation.IntertwiningMap σ (ρ.comp jM), Function.Injective i) →
    (IsUnitarizableDistinguishedConstituent R.toRepresentation
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F) (B.comap q) (K.comap q) m ℓ τ roots ν) μ ↔
    IsUnitarizableDistinguishedConstituent S.toRepresentation
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F) (B.comap q) (K.comap q) m ℓ σ roots ν) η) := by
  classical
  intro iM jM R S addR addS hend hτ hσ ⟨v, hv⟩ ⟨w, hw⟩
  choose b hb using hlift
  let eM (x : C.preimage (B ⊓ K)) :=
    pullbackConjSubgroupEquiv C f (x⁻¹ : C.preimage (B ⊓ K)) (b x⁻¹) (hb x⁻¹) (B ⊓ K)
      (x⁻¹).property
  have hM (x : C.preimage (B ⊓ K)) (y : (B ⊓ K).comap q) :
      jM (eM x y) = x⁻¹ * jM y * x := by
    apply Subtype.ext
    change (x : X)⁻¹ * y.val.val.2 * ((x : X)⁻¹)⁻¹ = (x : X)⁻¹ * y.val.val.2 * (x : X)
    rw [inv_inv]
  obtain ⟨x, ⟨Fδ⟩⟩ :=
    exists_equiv_factorCartan_constituents_of_lifted_conj (N := ↥((B ⊓ K).comap q))
      jM eM hM ρ τ σ v hv w hw
  let u₁ : X := (x⁻¹ : C.preimage (B ⊓ K))
  let c := doubleCoverPullbackContinuousMulEquivOfConj C f u₁ (b x⁻¹) (hb x⁻¹)
  let eK := pullbackConjSubgroupEquiv C f u₁ (b x⁻¹) (hb x⁻¹) K (x⁻¹).property.2
  have heK : ContMDiff 𝓘(ℝ, Fₖ) 𝓘(ℝ, Fₖ) ∞ eK :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom eK.toMonoidHom
      ((c.continuous.comp continuous_subtype_val).subtype_mk _)
  have hfinite : Finite (q).ker := by
    let : Finite C.proj.ker := proj_ker_finite C
    let p (y : (q).ker) : f.ker × C.proj.ker :=
      (⟨y.val.val.1, y.val.property.trans y.property⟩, ⟨y.val.val.2, y.property⟩)
    exact Finite.of_injective p fun y z h ↦
      Subtype.ext (Subtype.ext (Prod.ext
        (congrArg (fun t : f.ker × C.proj.ker ↦ t.1.val) h)
        (congrArg (fun t : f.ker × C.proj.ker ↦ t.2.val) h)))
  let : Finite (q).ker := hfinite
  have hsign (i : J) : (∀ t, eK (rot i t) = rot i t) ∨ (∀ t, eK (rot i t) = rot i (-t)) := by
    have lift (s : ℝ → K.comap q) (hsc : Continuous s) (hs₀ : s 0 = 1)
        (hp : ∀ t, (C.proj (x : X))⁻¹ * q (rot i t) * C.proj (x : X) = q (s t)) :
        ∀ t, eK (rot i t) = s t := by
      have hproj (t : ℝ) : q (c (rot i t)) = q (s t) := by
        change q (doubleCoverPullbackContinuousMulEquivOfConj C f u₁ (b x⁻¹) (hb x⁻¹)
          (rot i t)) = q (s t)
        rw [pullbackConj_projection C f u₁ (b x⁻¹) (hb x⁻¹)]
        simpa only [u₁, Subgroup.coe_inv, map_inv, inv_inv] using hp t
      have hz : c (rot i 0) = (s 0 : P) := by
        rw [h₀ i, hs₀]
        exact c.map_one
      exact fun t ↦ Subtype.ext
        (eq_curves_of_discrete_ker q _ _ (c.continuous.comp (continuous_subtype_val.comp (hs i).continuous))
          (continuous_subtype_val.comp hsc) hz hproj t)
    rcases hrot x i with h | h
    · exact Or.inl (lift (rot i) (hs i).continuous (h₀ i) h)
    · exact Or.inr (lift (fun t ↦ rot i (-t)) ((hs i).continuous.comp continuous_neg)
        (by simpa only [neg_zero] using h₀ i) h)
  let μ' := μ.comp eK.toMonoidHom
  let hμ' := hμ.comp eK.toMonoidHom heK
  have hlevel' := hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
    inferInstance μ hμ eK.toMonoidHom heK id rot rot hs hs h₀ h₀ hsign (1 / 2) hμlevel
  have hends (i : J) (z : V) : Fδ (μ' (rot i Real.pi) z) = η (rot i Real.pi) (Fδ z) := by
    have hi (y : (B ⊓ K).comap q) : eK (iM y) = iM (eM x y) := Subtype.ext rfl
    rw [← hend i]
    change Fδ (μ (eK (iM (endM i))) z) = η (iM (endM i)) (Fδ z)
    rw [hi, show μ (iM (eM x (endM i))) = τ (eM x (endM i)) from DFunLike.congr_fun hτ _,
      show η (iM (endM i)) = σ (endM i) from DFunLike.congr_fun hσ _]
    exact DFunLike.congr_fun (Fδ.toIntertwiningMap.isIntertwining' (endM i)) z
  have hF := intertwines_of_pseudospherical_rotation_endpoints
    inferInstance inferInstance μ' η hμ' hη rot hs h₀ hmul hper
    hlevel'.2 hηlevel.2 hgen Fδ.toLinearEquiv.toLinearMap hends
  let Fκ : Representation.Equiv μ' η :=
    .mk Fδ.toLinearEquiv (fun g ↦ LinearMap.ext (hF g))
  let eB := pullbackConjSubgroupEquiv C f u₁ (b x⁻¹) (hb x⁻¹) B (x⁻¹).property.1
  let : DiscreteTopology ((B ⊓ K).comap q) := Finite.instDiscreteTopology
  let iB : (B ⊓ K).comap q →* B.comap q := Subgroup.inclusion (Subgroup.comap_mono inf_le_left)
  have hBE : Continuous eB :=
    (c.continuous.comp continuous_subtype_val).subtype_mk _
  have hm' (y : B.comap q) : m (eB y) = eM x (m y) := by
    apply DFunLike.congr_fun (compactCartanRetraction_comp_eq_of_connected_ker
      m m iB hret eB.toMonoidHom hBE hm (eM x).toMonoidHom ?_) y
    apply MonoidHom.ext
    intro z
    change m (iB (eM x z)) = eM x z
    exact DFunLike.congr_fun hret (eM x z)
  have hℓ (y : B.comap q) : ℓ (eB y) = ℓ y := by
    apply Multiplicative.toAdd.injective
    apply hd
    let v : B := ⟨C.proj u₁, (x⁻¹).property.1⟩
    have hy : (q).subgroupComap B (eB y) = v * ((q).subgroupComap B y) * v⁻¹ :=
      Subtype.ext (pullbackConj_projection C f u₁ (b x⁻¹) (hb x⁻¹) y)
    rw [hlog, hlog, hy]
    exact congrArg (fun z : Multiplicative A₀ ↦ z.toAdd) (by
      rw [map_mul, map_mul, map_inv, mul_comm (ℓ₀ v), mul_assoc, mul_inv_cancel, mul_one])
  exact (normalizedPrincipalSeries_distinguished_unitarizable_iff_of_automorphism
      c (B.comap q) (K.comap q) ((B ⊓ K).comap q) eB eK (eM x)
      (fun _ ↦ rfl) (fun _ ↦ rfl) m ℓ hm' hℓ τ μ roots ν).symm.trans
    (normalizedPrincipalSeries_distinguished_unitarizable_iff_of_type_equivs
      (E := F) (B.comap q) (K.comap q) ((B ⊓ K).comap q) m ℓ _ σ μ' η Fδ Fκ roots ν)

end PullbackConjugation

end Langlands.RealCoveringGroups
