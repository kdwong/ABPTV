import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightInducingClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSpinCartanVolume
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactSingleFactorClassification
/-! # Highest weights and full Weyl multiplicities on the actual right cover

The Cartan sign is specified by the actual central product of consecutive half rotations. In
even dimension its change with degree is the parity change in `typeAPetiteLastNegative`; in odd
dimension there is one sign. All coordinate, normalizer, and multiplicity constructions use the
given orthogonal cover. No extension to an ambient special linear cover is used.

Full draft, unverified. See right-single-factor-rows-proof.md. -/
noncomputable section
open CategoryTheory LieAlgebra Matrix Module RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct MonoidAlgebra Matrix.Norms.Operator BigOperators
namespace Langlands.RealCoveringGroups

attribute [local instance] canonicalComplexRealModule canonicalComplexScalarTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false
attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley
variable {n : ℕ} {R F V : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]
  [ConnectedSpace R] [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F] [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ V]
local notation "J" => Fin (n + 1)
local notation "r" => ((n + 1) / 2)
local notation "P" => Fin r
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥S)
local notation "Dₛ" => (diagonalSignsToSpecialOrthogonal (ι := J)).range
variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup ((Fin (n + 1))) ℝ) R)
  (hp : IsCoveringMap (C.proj : R → Matrix.specialOrthogonalGroup ((Fin (n + 1))) ℝ))
local notation "N" => typeBRightCompactNormalizer C
local notation "D" => (typeBRightCompactNormalizerPermutation C).ker
local notation "w" => typeBRightCompactWeylEquiv C
local notation "Γ" => C.preimage Dₛ
local notation "CΓ" => preimageCover C Dₛ
local notation "γ" => typeACoveredCompactPlaneRotation C hp
/-- Consecutive ordered planes and paired differential coordinates on the
actual right cover, with a fixed positive-root order. -/
structure TypeBRightCompactRowCoordinates where
  e : P → U
  he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false)
  he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true)
  opp : J → J
  ho : Function.Involutive opp
  p : P ↪ J
  h : J → ℝ
  d :
    letI := typeACoveredCompactChartedSpace C hp; letI := typeACoveredCompactLieGroup C hp
    (ℂ ⊗[ℝ] GroupLieAlgebra Iᵣ R) ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)
  hfix : (∃ x, opp x = x) → 2 * r + 1 = n + 1
  hneg : ∀ j, h (opp j) = -h j
  hinj : Function.Injective h
  hpos : ∀ i, 0 < h (p i)
  hsurj : ∀ j, 0 < h j → ∃ i, p i = j
  hanti : StrictAnti (h ∘ p)
  hd :
    letI := typeACoveredCompactChartedSpace C hp; letI := typeACoveredCompactLieGroup C hp
    ∀ i, d (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iᵣ) (γ (e i))
      (typeACoveredCompactPlaneRotation_zero C hp (e i))) =
        orthogonalPairingRootVector opp ho (p i) (p i)
/-- The actual cover has paired coordinates for its consecutive planes. -/
theorem exists_typeBRightCompactRowCoordinates :
    Nonempty (TypeBRightCompactRowCoordinates C hp) := by
  classical
  letI := typeACoveredCompactChartedSpace C hp; letI := typeACoveredCompactLieGroup C hp
  have hdifferent (i : P) : typeAConsecutivePlaneEmbedding n (i, false) ≠
      typeAConsecutivePlaneEmbedding n (i, true) := fun H ↦
    Bool.noConfusion (congrArg Prod.snd ((typeAConsecutivePlaneEmbedding n).injective H))
  choose e he₀ he₁ using fun i : P ↦ exists_typeA_planeIndexEquiv
    (typeAConsecutivePlaneEmbedding n (i, false))
    (typeAConsecutivePlaneEmbedding n (i, true)) (hdifferent i)
  obtain ⟨opp, ho, p, h, F, _, hpair, hfix, hneg, hinj, hpos, hsurj, hanti, hF, _, _⟩ :=
    exists_typeA_consecutivePairing_height_comparison (n := n)
  obtain ⟨dR, hdR⟩ := exists_typeBCoveredCompact_realLieEquiv_with_planes C hp
  obtain ⟨d, hd⟩ := exists_complexification_orthogonal_so_equiv_of_lieEquiv dR
  refine ⟨⟨e, he₀, he₁, opp, ho, p, h, d.trans F, hfix, hneg, hinj,
    hpos, hsurj, hanti, fun i ↦ ?_⟩⟩
  change F (d _) = _
  apply F.symm.injective
  change F.symm (F (d _)) = F.symm _
  rw [F.symm_apply_apply]
  apply Subtype.ext
  ext x y
  rw [hd, hF, hdR, he₀, he₁, (hpair i).1, (hpair i).2]
  simp [typeAConsecutivePlaneEmbedding, Matrix.single_apply]
  split_ifs <;> norm_num
/-- The determinant-one diagonal sign subgroup is abelian. -/
@[instance_reducible] def typeBRightDiagonalSignCommGroup : CommGroup Dₛ where
  mul_comm x y := by
    apply Subtype.ext; obtain ⟨a, ha⟩ := x.property; obtain ⟨b, hb⟩ := y.property
    change (x : Matrix.specialOrthogonalGroup J ℝ) * y = y * x
    rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm a b]
/-- A row highest weight is the paired highest weight with magnitudes
three halves in the first k positions and one half thereafter, with the
last-coordinate sign fixed by the inducing sign and the parity of k. -/
def HasTypeBRightCompactRowHighestWeight
    (Ξ : TypeBRightCompactRowCoordinates C hp) (b : TypeASpinLabel n)
    (k : ℕ) (ρ : Representation ℂ R V) : Prop :=
  letI := typeACoveredCompactChartedSpace C hp; letI := typeACoveredCompactLieGroup C hp
  ∃ hρ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance ρ,
    HasPairedCompactHighestWeight Ξ.p Ξ.opp Ξ.ho Ξ.h Ξ.d inferInstance ρ hρ
      (fun i ↦ (typeAGenuinePetiteDoubledWeight r k (typeAPetiteLastNegative b k) i : ℂ) / 2)
variable [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n +
  1)) ↦ (-1 : ℝ))))] [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _
  : (Fin (n + 1)) ↦ (-1 : ℝ))))] (E : R ≃ₜ* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ :
  (Fin (n + 1)) ↦ (-1 : ℝ)))) (hz : (E C.z : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun
  _ : (Fin (n + 1)) ↦ (-1 : ℝ)))) = -1) (hx : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
  (spinVectorAction (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ))) (E g) :
  Module.End ℝ ((Fin (n + 1)) → ℝ)))
include hz hx in
/-- The central half-turn product labels genuine finite-Cartan classes
under any identification with the actual orthogonal finite Cartan. -/
theorem exists_orthogonalCartanSpinClassLabels {T H : Type*} [CommGroup T] [Group H]
    (C₀ : AlgebraicDoubleCover T H) (a : H ≃* Γ) (ha : a C₀.z = (CΓ).z)
    (hfull : ∀ u : U, γ u (2 * Real.pi) = C.z) (e : P → U)
    (he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
    (he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true)) :
    ∃ (label : GenuineFiniteCartanClasses C₀ ≃ TypeASpinLabel n)
      (c : Even (n + 1) → Subgroup.center H),
      (∀ h, (a (c h).val).val =
        ((Finset.univ : Finset P).toList.map (fun i ↦ γ (e i) Real.pi)).prod) ∧
      ∀ (δ : FDRep ℂ H) (hi : IsIrreducible δ.ρ) (hg : C₀.IsGenuine δ.ρ)
        (h : Even (n + 1)) (v : δ),
        δ.ρ (c h).val v = ((-Complex.I) ^ r *
          (if (label (Quotient.mk _ ⟨δ, hi, hg⟩)).val then -1 else 1)) • v := by
  classical
  letI : Finite Γ := finite_typeBRightCompactCartan C
  letI : Finite H := Finite.of_equiv Γ a.symm.toEquiv
  let Qcomplex := QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ ((-1 : ℝ) : ℂ))
  let bcomplex := Pi.basisFun ℂ J
  have hComplex (i j : J) (hij : i ≠ j) : (Qcomplex).IsOrtho (bcomplex i) (bcomplex j) := by
    simpa only [Qcomplex, bcomplex, show ((-1 : ℝ) : ℂ) = -1 from by norm_num] using
      negativeComplexCoordinate_ortho i j hij
  have hnorm (i : J) : Qcomplex (bcomplex i) = -1 := by
    simpa only [Qcomplex, bcomplex, show ((-1 : ℝ) : ℂ) = -1 from by norm_num] using
      negativeComplexCoordinate_sq i
  letI : Module.Finite ℂ (ExteriorAlgebra ℂ (Fin (Fintype.card J / 2) → ℂ)) :=
    Module.Finite.of_basis (Pi.basisFun ℂ (Fin (Fintype.card J / 2))).ExteriorAlgebra
  let q := typeBRightComplexCliffordHom E.toMulEquiv
  let j : H →* R := (Γ).subtype.comp a.toMonoidHom
  have ha' : a.symm (CΓ).z = C₀.z := by rw [← ha, a.symm_apply_apply]
  have hback {Y : Type} [AddCommGroup Y] [Module ℂ Y]
      (δ : FDRep ℂ H) (τ : Representation ℂ Γ Y)
      (f : Representation.Equiv (δ.ρ.comp a.symm.toMonoidHom) τ) :
      Representation.Equiv δ.ρ (τ.comp a.toMonoidHom) :=
    Representation.Equiv.mk f.toLinearEquiv (fun h ↦ by
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, a.symm_apply_apply] using
        f.isIntertwining' (a h))
  have htransfer {Y : Type} [AddCommGroup Y] [Module ℂ Y]
      (τ : Representation ℂ Γ Y) (ht : IsIrreducible τ ∧ (CΓ).IsGenuine τ) :
      IsIrreducible (τ.comp a.toMonoidHom) ∧ C₀.IsGenuine (τ.comp a.toMonoidHom) := by
    refine ⟨(irreducible_comp_surjective_iff a.toMonoidHom a.surjective _).mpr ht.1, ?_⟩
    intro v
    change τ (a C₀.z) v = -v
    rw [ha]
    exact ht.2 v
  by_cases he : Even (n + 1)
  · let F := typeBRightEvenCliffordExteriorEquiv («J» := J) (by simpa using he)
    let η (b : TypeASpinLabel n) : ℂ := if b.val then -1 else 1
    let T (b : TypeASpinLabel n) := evenCliffordVolumeAction Qcomplex bcomplex hComplex F (η b)
    let τ (b : TypeASpinLabel n) := (T b).toMonoidHom.comp q
    let σ (b : TypeASpinLabel n) := FDRep.of ((τ b).comp j)
    have hΩ := normalizedCoordinateCliffordVolume_sq Qcomplex bcomplex hComplex hnorm
    have hσ (b : TypeASpinLabel n) : IsIrreducible (σ b).ρ ∧ C₀.IsGenuine (σ b).ρ := by
      have hb : η b * η b = 1 := by
        by_cases hb : b.val = true <;> norm_num [η, hb]
      exact htransfer _ (typeBRightCartan_explicit_halfSpin C E.toMulEquiv hx hComplex hz
        (by simpa using he) F hΩ (η b) hb)
    have hex (δ : FDRep ℂ H) (hi : IsIrreducible δ.ρ) (hg : C₀.IsGenuine δ.ρ) :
        ∃ b, Nonempty (Representation.Equiv δ.ρ (σ b).ρ) := by
      let δΓ := δ.ρ.comp a.symm.toMonoidHom
      letI : IsIrreducible δΓ :=
        (irreducible_comp_surjective_iff _ a.symm.surjective _).mpr hi
      have hgΓ : (CΓ).IsGenuine δΓ := by intro v; change δ.ρ (a.symm (CΓ).z) v = -v; rw [ha']; exact hg v
      obtain ⟨ε, hε, ⟨f⟩⟩ := typeBRightCartan_genuine_irreducible_equiv_halfSpin C
        E.toMulEquiv hz hx (by simpa using he) δΓ hgΓ
      have hε' : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp (by simpa only [pow_two] using hε)
      rcases hε' with rfl | rfl
      · exact ⟨⟨false, by simp⟩, ⟨hback δ _ f⟩⟩
      · exact ⟨⟨true, fun _ ↦ he⟩, ⟨hback δ _ f⟩⟩
    obtain ⟨cΓ, hcΓ⟩ : ∃ c : Subgroup.center Γ,
        c.val.val = ((Finset.univ : Finset P).toList.map (fun i ↦ γ (e i) Real.pi)).prod := by
      have hmem (i : P) : γ (e i) Real.pi ∈ Γ := by
        change C.proj (γ (e i) Real.pi) ∈ Dₛ
        rw [typeACoveredCompactPlaneRotation_proj, typeA_halfRotation_eq_pairDiagonalSigns]
        exact ⟨_, rfl⟩
      let lπ := (Finset.univ : Finset P).toList
      let aπ (i : P) : Γ := ⟨γ (e i) Real.pi, hmem i⟩
      let c' := (lπ.map aπ).prod
      have hc' : c'.val = (lπ.map fun i ↦ γ (e i) Real.pi).prod := by
        change (C.preimage Dₛ).subtype c' = _
        simp [c', map_list_prod, List.map_map, aπ, Function.comp_def]
      have hcproj : (C.proj c'.val).val = (-1 : Matrix J J ℝ) := by
        rw [hc']
        simp only [map_list_prod, List.map_map, Function.comp_def,
          typeACoveredCompactPlaneRotation_proj]
        apply (typeA_consecutivePlaneRotations_properties e he₀ he₁).2.2
        obtain ⟨m, hm⟩ := he
        omega
      have hcZ : c'.val ∈ Subgroup.center R := by
        rw [center_eq_preimage_center_of_preconnected C]
        change C.proj c'.val ∈ Subgroup.center (Matrix.specialOrthogonalGroup J ℝ)
        rw [Subgroup.mem_center_iff]
        intro g
        apply Subtype.ext
        change g.val * (C.proj c'.val).val = (C.proj c'.val).val * g.val
        rw [hcproj]
        simp
      refine ⟨⟨c', ?_⟩, hc'⟩
      rw [Subgroup.mem_center_iff]
      intro g
      exact Subtype.ext ((Subgroup.mem_center_iff.mp hcZ) g.val)
    let c := (Subgroup.centerCongr a).symm cΓ
    have hc : j c.val = ((Finset.univ : Finset P).toList.map (fun i ↦ γ (e i) Real.pi)).prod := by
      change ((Subgroup.centerCongr a) ((Subgroup.centerCongr a).symm cΓ)).val.val = _
      rw [MulEquiv.apply_symm_apply]
      exact hcΓ
    have hvol (b : TypeASpinLabel n) :
        T b (typeBEvenNormalizedVolume hComplex (by simpa using he)) = η b • 1 := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change F (typeBEvenNormalizedVolume hComplex (by simpa using he)).val v.val = η b • v.val
      rw [typeBEvenNormalizedVolume_val]
      exact Module.End.mem_eigenspace_iff.mp v.property
    have hσc (b : TypeASpinLabel n) (v : σ b) :
        (σ b).ρ c.val v = ((-Complex.I) ^ r * η b) • v := by
      change (τ b) (j c.val) v = _
      rw [hc]
      exact LinearMap.congr_fun (orthogonal_halfTurns_character_of_normalizedVolume C hp E hx
        e he₀ he₁ hComplex he (T b) (η b) (hvol b)) v
    have hd (b b' : TypeASpinLabel n)
        (hf : Nonempty (Representation.Equiv (σ b).ρ (σ b').ρ)) : b = b' := by
      obtain ⟨f⟩ := hf
      letI : IsIrreducible (σ b).ρ := (hσ b).1
      letI : Nontrivial (σ b) := IsSimpleModule.nontrivial ℂ[H] (Representation.asModule (σ b).ρ)
      obtain ⟨v, hv⟩ := exists_ne (0 : σ b)
      have hfv : f v ≠ 0 := fun h ↦ hv (f.injective (h.trans (map_zero f).symm))
      have h := LinearMap.congr_fun (f.isIntertwining' c.val) v
      change f ((σ b).ρ c.val v) = (σ b').ρ c.val (f v) at h
      rw [hσc, hσc, map_smul] at h
      have hη : η b = η b' := mul_left_cancel₀
        (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) (smul_left_injective ℂ hfv h)
      apply Subtype.ext
      cases hb : b.val <;> cases hb' : b'.val <;> try rfl
      all_goals norm_num [η, hb, hb'] at hη
    obtain ⟨label, hlabel⟩ := genuineFiniteCartanClassEquivOfRepresentatives C₀ σ hσ hex hd
    refine ⟨label, fun _ ↦ c, fun _ ↦ hc, ?_⟩
    intro δ hi hg _ v
    obtain ⟨b, ⟨f⟩⟩ := hex δ hi hg
    rw [hlabel δ hi hg b ⟨f⟩]
    apply f.injective
    change f (δ.ρ c.val v) =
      f (((-Complex.I) ^ r * (if b.val then -1 else 1)) • v)
    rw [map_smul]
    have hf := LinearMap.congr_fun (f.isIntertwining' c.val) v
    change f (δ.ρ c.val v) = (σ b).ρ c.val (f v) at hf
    simpa only [map_smul, η] using hf.trans (hσc b (f v))
  · have ho : Odd (Fintype.card J) := by simpa using Nat.not_even_iff_odd.mp he
    let F := typeBRightOddCliffordExteriorEquiv («J» := J) ho
    let τ := F.toAlgHom.toMonoidHom.comp q
    let σ (_ : TypeASpinLabel n) := FDRep.of (τ.comp j)
    have hσ (b : TypeASpinLabel n) : IsIrreducible (σ b).ρ ∧ C₀.IsGenuine (σ b).ρ := by
      exact htransfer _ (typeBRightCartan_irreducible_genuine_of_clifford C E.toMulEquiv hx
        hComplex hz F.toAlgHom F.surjective)
    have hex (δ : FDRep ℂ H) (hi : IsIrreducible δ.ρ) (hg : C₀.IsGenuine δ.ρ) :
        ∃ b, Nonempty (Representation.Equiv δ.ρ (σ b).ρ) := by
      let δΓ := δ.ρ.comp a.symm.toMonoidHom
      letI : IsIrreducible δΓ :=
        (irreducible_comp_surjective_iff _ a.symm.surjective _).mpr hi
      have hgΓ : (CΓ).IsGenuine δΓ := by intro v; change δ.ρ (a.symm (CΓ).z) v = -v; rw [ha']; exact hg v
      obtain ⟨f⟩ := typeBRightCartan_genuine_irreducible_equiv_spin C E.toMulEquiv hz hx ho δΓ hgΓ
      exact ⟨⟨false, by simp⟩, ⟨hback δ _ f⟩⟩
    have hd (b b' : TypeASpinLabel n)
        (_ : Nonempty (Representation.Equiv (σ b).ρ (σ b').ρ)) : b = b' := by
      apply Subtype.ext
      have hfalse (b : TypeASpinLabel n) : b.val = false := by
        cases h : b.val
        · rfl
        · exact (he (b.property h)).elim
      exact (hfalse b).trans (hfalse b').symm
    obtain ⟨label, _⟩ := genuineFiniteCartanClassEquivOfRepresentatives C₀ σ hσ hex hd
    exact ⟨label, fun h ↦ (he h).elim, fun h ↦ (he h).elim, fun _ _ _ h ↦ (he h).elim⟩

include hz hx in
/-- The genuine Cartan classes on the actual right cover have the spin
labels determined by the actual product of consecutive half rotations. -/
theorem exists_typeBRightCompactCartanClassLabels (Ξ : TypeBRightCompactRowCoordinates C hp) :
    ∃ (label : GenuineFiniteCartanClasses CΓ ≃ TypeASpinLabel n)
      (c : Even (n + 1) → Subgroup.center Γ),
      (∀ H, (c H).val.val =
        ((Finset.univ : Finset P).toList.map (fun i ↦ γ (Ξ.e i) Real.pi)).prod) ∧
      ∀ (δ : FDRep ℂ Γ) (hi : IsIrreducible δ.ρ) (hg : (CΓ).IsGenuine δ.ρ)
        (H : Even (n + 1)) (v : δ),
        δ.ρ (c H).val v = ((-Complex.I) ^ r *
          (if (label (Quotient.mk _ ⟨δ, hi, hg⟩)).val then -1 else 1)) • v := by
  letI := typeBRightDiagonalSignCommGroup (n := n)
  exact exists_orthogonalCartanSpinClassLabels C hp E hz hx CΓ (MulEquiv.refl Γ) rfl
    (typeBCoveredCompactPlaneRotation_two_pi_eq_z C hp E hz hx) Ξ.e Ξ.he₀ Ξ.he₁
include hz hx in
/-- The actual Cartan phase fixes the highest weight of every permitted
two-row compact representation, with its degree-dependent last sign. -/
theorem typeBRightCompactTwoRow_highestWeights
    [Nontrivial F] (hn : 1 ≤ n) (Ξ : TypeBRightCompactRowCoordinates C hp)
    (μ₀ : Representation ℂ R F) (hg₀ : C.IsGenuine μ₀)
    (hhalf : HasTypeBRightCompactPlaneLevel C hp μ₀ (1 / 2)) (b : TypeASpinLabel n)
    (hc : Even (n + 1) → ∀ v : F,
      μ₀ ((Finset.univ : Finset P).toList.map (fun i ↦ γ (Ξ.e i) Real.pi)).prod v =
        ((-Complex.I) ^ r * (if b.val then -1 else 1)) • v)
    (k : ℕ) (hk : k ≤ r) (ρ : Representation ℂ R V) (hρ : IsTypeBRightCompactPetite C hp ρ)
    (a : HasTypeBRightCompactTwoRowRestriction C μ₀ k ρ) :
    HasTypeBRightCompactRowHighestWeight C hp Ξ b 0 μ₀ ∧
      HasTypeBRightCompactRowHighestWeight C hp Ξ b k ρ := by
  classical
  letI := typeACoveredCompactChartedSpace C hp; letI := typeACoveredCompactLieGroup C hp
  obtain ⟨hs₀, hlevel₀⟩ := hhalf; obtain ⟨hsρ, hlevelρ⟩ := hρ.2.2
  have hlevelρ₂ := hlevelρ.mono (show (3 / 2 : ℝ) ≤ 2 by norm_num)
  have hfull : ∀ u : U, γ u (2 * Real.pi) = C.z :=
    typeBCoveredCompactPlaneRotation_two_pi_eq_z C hp E hz hx
  have hA (i : P) : μ₀ (γ (Ξ.e i) Real.pi) * μ₀ (γ (Ξ.e i) Real.pi) = -1 := by
    rw [← map_mul, ← typeACoveredCompactPlaneRotation_add C hp (Ξ.e i) Real.pi Real.pi,
      ← two_mul, hfull]
    exact LinearMap.ext hg₀
  have hlast (l : ℕ) (H : typeAPetiteLastNegative b l = true) (j : J) : Ξ.opp j ≠ j := by
    intro hj; have hfix := Ξ.hfix ⟨j, hj⟩
    have hnot : ¬ Even (n + 1) := by rintro ⟨m, hm⟩; omega
    simp [typeAPetiteLastNegative, hnot] at H
  let weight (l : ℕ) (i : P) :=
    (typeAGenuinePetiteDoubledWeight r l (typeAPetiteLastNegative b l) i : ℂ) / 2
  obtain ⟨x₀, hx₀, hsign₀⟩ := exists_typeA_spin_signs_on_covered_planes C hp Ξ.e Ξ.he₀ Ξ.he₁
    hfull hn μ₀ hg₀ b hc 0 (Nat.zero_le _)
  have H₀ := typeAGenuinePetite_spin_highestWeight_of_pseudospherical Ξ.p Ξ.opp Ξ.ho Ξ.h
    Ξ.hneg Ξ.hinj Ξ.hpos Ξ.hsurj Ξ.hanti (typeAPetiteLastNegative b 0) (hlast 0)
    Ξ.d inferInstance μ₀ hs₀ (fun i t ↦ γ (Ξ.e i) t)
    (fun i ↦ contMDiff_typeACoveredCompactPlaneRotation C hp (Ξ.e i))
    (fun i ↦ typeACoveredCompactPlaneRotation_zero C hp (Ξ.e i))
    (fun i ↦ typeACoveredCompactPlaneRotation_add C hp (Ξ.e i))
    (fun i ↦ typeACoveredCompactPlaneRotation_four_pi C hp (Ξ.e i))
    Ξ.hd (fun i ↦ hlevel₀.2 (Ξ.e i)) hA x₀ hx₀
    (fun i ↦ by simpa [typeAPetiteLastNegative, and_assoc] using hsign₀ i)
  have H₀W : HasPairedCompactHighestWeight Ξ.p Ξ.opp Ξ.ho Ξ.h Ξ.d inferInstance μ₀ hs₀
      (weight 0) := ⟨x₀, hx₀, H₀.1, H₀.2⟩
  refine ⟨⟨hs₀, H₀W⟩, ?_⟩
  obtain ⟨a⟩ := a
  cases k with
  | zero =>
    let eN := (Representation.TensorProduct.lid ℂ (μ₀.comp (N).subtype)).symm.trans a
    obtain ⟨ev⟩ := (typeBRightCompact_equiv_iff_normalizer C hp E hz hx μ₀ ρ hg₀ hρ.1
      (show HasTypeBRightCompactPlaneLevel C hp μ₀ 2 from ⟨hs₀, hlevel₀.mono (by norm_num)⟩)
      (show HasTypeBRightCompactPlaneLevel C hp ρ 2 from ⟨hsρ, hlevelρ₂⟩)).mpr ⟨eN⟩
    exact ⟨hsρ, HasPairedCompactHighestWeight.of_equiv Ξ.p Ξ.opp Ξ.ho Ξ.h Ξ.d
      inferInstance μ₀ hs₀ inferInstance ρ hsρ (weight 0) ev H₀W⟩
  | succ l =>
    let T := (twoRowDeletionKernel (ι := J) l).toSubmodule ⊗[ℂ] F
    obtain ⟨ν, hsν, ev, hν⟩ := exists_smooth_compact_extension_of_normalizerEquiv
      (N).subtype inferInstance (inferInstance : Module.Finite ℂ T) ρ hsρ _ a
    let Z (u : U) := rootCompactGenerator (I := Iᵣ) (γ u)
      (typeACoveredCompactPlaneRotation_zero C hp u)
    have hlevelν : HasRepresentationLevelAtMost (I := Iᵣ) inferInstance ν hsν Z 2 :=
      (hasRepresentationLevelAtMost_iff_of_equiv _ _ _ _ hsν hsρ ev Z 2).mpr hlevelρ₂
    have hνg (i : P) : ν (γ (Ξ.e i) (2 * Real.pi)) = -1 := by
      apply LinearMap.ext; intro v; rw [hfull]; apply ev.injective
      have H := ev.toIntertwiningMap.isIntertwining ν ρ (γ (Ξ.e i) (2 * Real.pi)) v
      rw [hfull] at H; exact (H.trans (hρ.1 (ev v))).trans (map_neg ev.toLinearEquiv v).symm
    choose q hq hw using fun i : P ↦ typeBRightCompactQuarter_rotation_data C hp (Ξ.e i)
    have hqw (i : P) : w (q i : N ⧸ D) = typeAPlaneSwap (typeAConsecutivePlaneEmbedding n) i := by
      rw [typeBRightCompactWeylEquiv_mk, hw i]; exact congrArg₂ Equiv.swap (Ξ.he₀ i) (Ξ.he₁ i)
    obtain ⟨x, hxne, hsign⟩ := exists_typeA_spin_signs_on_covered_planes C hp Ξ.e Ξ.he₀ Ξ.he₁
      hfull hn μ₀ hg₀ b hc (l + 1) hk
    have HνW : HasPairedCompactHighestWeight Ξ.p Ξ.opp Ξ.ho Ξ.h Ξ.d inferInstance ν hsν
        (weight (l + 1)) :=
      typeAGenuinePetite_highestWeight_of_normalizerTensor_extension hk
        (typeAConsecutivePlaneEmbedding n) Ξ.p Ξ.opp Ξ.ho Ξ.h
        Ξ.hneg Ξ.hinj Ξ.hpos Ξ.hsurj Ξ.hanti (typeAPetiteLastNegative b (l + 1)) (hlast (l + 1))
        Ξ.d D (N).subtype w inferInstance μ₀ hs₀ inferInstance ν hsν hν
        (fun i t ↦ γ (Ξ.e i) t)
        (fun i ↦ contMDiff_typeACoveredCompactPlaneRotation C hp (Ξ.e i))
        (fun i ↦ typeACoveredCompactPlaneRotation_zero C hp (Ξ.e i))
        (fun i ↦ typeACoveredCompactPlaneRotation_add C hp (Ξ.e i))
        (fun i ↦ typeACoveredCompactPlaneRotation_four_pi C hp (Ξ.e i))
        Ξ.hd (fun i ↦ hlevel₀.2 (Ξ.e i)) (fun i ↦ hlevelν.2 (Ξ.e i)) hνg hA q hq hqw x hxne hsign
    exact ⟨hsρ, HasPairedCompactHighestWeight.of_equiv Ξ.p Ξ.opp Ξ.ho Ξ.h Ξ.d
      inferInstance ν hsν inferInstance ρ hsρ (weight (l + 1)) ev HνW⟩
/-- Both actual quotient multiplicities of a right two-row restriction
are the same two-row representation, with the full actual quotient action. -/
theorem typeBRightCompactTwoRow_multiplicities
    (μ₀ : Representation ℂ R F) [IsIrreducible (μ₀.comp (Γ).subtype)]
    (k : ℕ) (ρ : Representation ℂ R V)
    (a : HasTypeBRightCompactTwoRowRestriction C μ₀ k ρ) :
    Nonempty (Representation.Equiv
      (normalizerMultiplicityRepresentation D (μ₀.comp (N).subtype) (ρ.comp (N).subtype))
      ((typeATwoRowFDRep n k).ρ.comp (w).toMonoidHom)) ∧
    Nonempty (Representation.Equiv
      (normalizerMultiplicityRepresentation D (ρ.comp (N).subtype) (μ₀.comp (N).subtype))
      ((typeATwoRowFDRep n k).ρ.comp (w).toMonoidHom)) := by
  classical
  letI : Finite N := finite_typeBRightCompactNormalizer C; letI : Finite D := inferInstance
  let c := typeBRightCompactNormalizerCartanEquiv C
  have hD : (μ₀.comp (N).subtype).comp (D).subtype = (μ₀.comp (Γ).subtype).comp c.toMonoidHom := rfl
  letI : IsIrreducible ((μ₀.comp (N).subtype).comp (D).subtype) := by
    rw [hD]; exact (irreducible_comp_surjective_iff c.toMonoidHom c.surjective _).mpr inferInstance
  let σ := (typeATwoRowFDRep n k).ρ.comp (w).toMonoidHom; obtain ⟨a⟩ := a
  let cov := ((normalizerTensorUnitEquiv D (μ₀.comp (N).subtype) σ).trans
    (normalizerMultiplicityEquiv D (μ₀.comp (N).subtype) a)).symm
  obtain ⟨dualCov⟩ := nonempty_dual_representationEquiv cov.symm
  have self : Nonempty (Representation.Equiv (Representation.dual σ) σ) := by
    dsimp only [σ]; rw [dual_comp_mulEquiv]
    exact (nonempty_representationEquiv_comp_mulEquiv_iff (w)
      (Representation.dual ((typeATwoRowFDRep n k).ρ)) (typeATwoRowFDRep n k).ρ).mpr
      ⟨(typeATwoRowFDRep_selfDual n k).symm⟩
  exact ⟨⟨cov⟩, ⟨(normalizerMultiplicityDualEquiv D (μ₀.comp (N).subtype)
    (ρ.comp (N).subtype)).trans (dualCov.trans self.some)⟩⟩
section ProductMultiplicity
variable {L : Type*} [Group L] (pL : L →* Matrix.specialOrthogonalGroup (Unit ⊕ (Fin (n + 1))) ℝ)
local notation "Nₚ" => (orthogonalProductSplitNormalizer
  (Function.Embedding.inr : J ↪ Unit ⊕ J)).comap (pL.prodMap C.proj)
local notation "wₚ" => typeBRightCompactProductWeylAction C pL
local notation "Dₚ" => (wₚ).ker
local notation "qₚ" => (MonoidHom.snd L R).comp (Nₚ).subtype
/-- The contravariant multiplicity for the full covered product normalizer
is inflated from the coordinate permutation factor of its full signed Weyl
quotient. This retains the entire original Weyl representation. -/
theorem typeBRightCompactTwoRow_fullProductMultiplicity (hL : Function.Surjective pL)
    (μ₀ : Representation ℂ R F) [IsIrreducible (μ₀.comp (Γ).subtype)]
    (k : ℕ) (ρ : Representation ℂ R V)
    (a : HasTypeBRightCompactTwoRowRestriction C μ₀ k ρ) :
    Nonempty (Representation.Equiv
      (normalizerMultiplicityRepresentation Dₚ (ρ.comp qₚ) (μ₀.comp qₚ))
      ((typeATwoRowFDRep n k).ρ.comp
        (SemidirectProduct.rightHom.comp (QuotientGroup.kerLift wₚ)))) := by
  obtain ⟨e⟩ := (typeBRightCompactTwoRow_multiplicities C μ₀ k ρ a).2
  exact ⟨typeBRightCompactSingleFactorMultiplicityEquiv C pL hL ρ μ₀ (typeATwoRowFDRep n k).ρ e⟩
end ProductMultiplicity
include hz hx in
/-- Every actual genuine inducing sign and every permitted degree occurs
with the stated highest weights and actual two-row multiplicities. The
preceding full-product theorem gives their full type B Weyl inflation. -/
theorem exists_typeBRightCompactSingleFactorRows (hn : 1 ≤ n) :
    ∃ (Ξ : TypeBRightCompactRowCoordinates C hp)
      (label : GenuineFiniteCartanClasses CΓ ≃ TypeASpinLabel n),
      ∀ (δ : FDRep ℂ Γ) (hi : IsIrreducible δ.ρ) (hg : (CΓ).IsGenuine δ.ρ),
        ∃ μ₀ : Representation ℂ R δ, μ₀.comp (Γ).subtype = δ.ρ ∧ C.IsGenuine μ₀ ∧ IsIrreducible μ₀ ∧
          HasTypeBRightCompactPlaneLevel C hp μ₀ (1 / 2) ∧
          HasTypeBRightCompactRowHighestWeight C hp Ξ (label (Quotient.mk _ ⟨δ, hi, hg⟩)) 0 μ₀ ∧
          ∀ k : ℕ, k ≤ r →
            let T := typeATwoRowFDRep n k ⊗[ℂ] δ; letI : Module ℝ T := Module.restrictScalars ℝ ℂ _
            letI : IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ _
            ∃ ρ : Representation ℂ R T,
              IsTypeBRightCompactPetite C hp ρ ∧ HasTypeBRightCompactTwoRowRestriction C μ₀ k ρ ∧
              HasTypeBRightCompactRowHighestWeight C hp Ξ (label (Quotient.mk _ ⟨δ, hi, hg⟩)) k ρ ∧
              Nonempty (Representation.Equiv
                (normalizerMultiplicityRepresentation D (μ₀.comp (N).subtype) (ρ.comp (N).subtype))
                ((typeATwoRowFDRep n k).ρ.comp (w).toMonoidHom)) ∧
              Nonempty (Representation.Equiv
                (normalizerMultiplicityRepresentation D (ρ.comp (N).subtype) (μ₀.comp (N).subtype))
                ((typeATwoRowFDRep n k).ρ.comp (w).toMonoidHom)) := by
  classical
  letI := typeACoveredCompactChartedSpace C hp; letI := typeACoveredCompactLieGroup C hp
  obtain ⟨Ξ⟩ := exists_typeBRightCompactRowCoordinates C hp
  obtain ⟨label, c, hcprod, hcχ⟩ := exists_typeBRightCompactCartanClassLabels C hp E hz hx Ξ
  refine ⟨Ξ, label, ?_⟩
  intro δ hi hg; letI : IsIrreducible δ.ρ := hi
  letI : Nontrivial (Representation.asModule δ.ρ) :=
    IsSimpleModule.nontrivial ℂ[Γ] (Representation.asModule δ.ρ)
  letI : Nontrivial δ := (Representation.asModuleEquiv δ.ρ).symm.toEquiv.nontrivial
  obtain ⟨μ₀, hres, hg₀, hi₀, hhalf, H⟩ :=
    exists_typeBRightCompactTwoRow_family C hp E hz hx hn δ.ρ hg
  letI : IsIrreducible (μ₀.comp (Γ).subtype) := hres.symm ▸ hi
  let b := label (Quotient.mk _ ⟨δ, hi, hg⟩)
  have hc (H : Even (n + 1)) (v : δ) :
      μ₀ ((Finset.univ : Finset P).toList.map (fun i ↦ γ (Ξ.e i) Real.pi)).prod v =
        ((-Complex.I) ^ r * (if b.val then -1 else 1)) • v := by
    rw [← hcprod H]
    exact (LinearMap.congr_fun (DFunLike.congr_fun hres (c H).val) v).trans (hcχ δ hi hg H v)
  let T₀ := typeATwoRowFDRep n 0 ⊗[ℂ] δ
  obtain ⟨ρ₀, hρ₀, a₀⟩ := H 0 (Nat.zero_le _)
  have hweight₀ := (typeBRightCompactTwoRow_highestWeights C hp E hz hx hn Ξ μ₀ hg₀ hhalf
    b hc 0 (Nat.zero_le _) ρ₀ hρ₀ a₀).1
  refine ⟨μ₀, hres, hg₀, hi₀, hhalf, hweight₀, ?_⟩
  intro k hk; let T := typeATwoRowFDRep n k ⊗[ℂ] δ
  obtain ⟨ρ, hρ, a⟩ := H k hk
  have hweight := (typeBRightCompactTwoRow_highestWeights C hp E hz hx hn Ξ μ₀ hg₀ hhalf b hc
    k hk ρ hρ a).2
  obtain ⟨hcov, hcontra⟩ := typeBRightCompactTwoRow_multiplicities C μ₀ k ρ a
  exact ⟨ρ, hρ, a, hweight, hcov, hcontra⟩
end Langlands.RealCoveringGroups
