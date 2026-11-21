import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactExteriorDegrees
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorOrbitWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicitySummands
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCompactIntertwinerLifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorCompactRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorOneColumn

/-!
# Exhaustion of the spherical petite compact types in type A

Home entry: `unitary_shimura.spherical_petite_compact_exhaustion`.
The classification retains the compact representations themselves.
-/

noncomputable section

open Module Set Representation
open scoped ContDiff Manifold MonoidAlgebra TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealCoveringGroups

variable {J V E H : Type*} [Fintype J] [DecidableEq J] [LinearOrder J] [Nonempty J]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

local notation "A" => specialLinearDiagonalCartan J
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "M" => (A ⊓ K)

variable [TopologicalSpace ↥(specialLinearOrthogonalSubgroup J)]
  [ChartedSpace H ↥(specialLinearOrthogonalSubgroup J)]
  [IsTopologicalGroup ↥(specialLinearOrthogonalSubgroup J)]
  [T2Space ↥(specialLinearOrthogonalSubgroup J)]
  [CompactSpace ↥(specialLinearOrthogonalSubgroup J)]

local notation "W[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "ET[" r "," s "]" => (W[r] ⊗[ℂ] W[s])
local notation "P[" k "," x "]" => compactExteriorTensorOrbitSpan k x
local notation "δ" => Representation.trivial ℂ ↥M ℂ
local notation "S[" ρ "]" => compactMultiplicityRepresentation (μ := ρ)
  (trivial_comp_cartan_inclusion A K)
set_option quotPrecheck false in
local notation "D[" k "]" => (twoRowDeletionKernel (ι := J) k).toRepresentation.comp
  (typeACompactWeylEquiv (ι := J)).toMonoidHom

local instance typeAExhaustionMultiplicityDiagonalRealModule (k : ℕ) : Module ℝ ET[k,k] :=
  Module.restrictScalars ℝ ℂ _
local instance typeAExhaustionMultiplicityDiagonalScalarTower (k : ℕ) : IsScalarTower ℝ ℂ ET[k,k] :=
  IsScalarTower.restrictScalars ℝ ℂ _
local instance typeAExhaustionMultiplicitySpanAddCommGroup (k : ℕ) (x : ET[k,k]) :
    AddCommGroup ↥(P[k,x]).toSubmodule :=
  Module.addCommMonoidToAddCommGroup ℂ
local instance typeAExhaustionMultiplicitySpanRealModule (k : ℕ) (x : ET[k,k]) :
    Module ℝ ↥(P[k,x]).toSubmodule :=
  Module.restrictScalars ℝ ℂ _
local instance typeAExhaustionMultiplicitySpanScalarTower (k : ℕ) (x : ET[k,k]) :
    IsScalarTower ℝ ℂ ↥(P[k,x]).toSubmodule :=
  IsScalarTower.restrictScalars ℝ ℂ _

set_option maxHeartbeats 1600000 in
/-- An irreducible compact representation containing a highest exterior
square in an injective realization is the entire corresponding compact orbit. -/
theorem typeA_compactEquiv_exterior_orbit_of_highest_vector
    (Q : K →* Matrix J J ℂ)
    (hQ : ∀ g : K, Q g = g.val.val.map (algebraMap ℝ ℂ))
    (hEntry : ∀ a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val a b))
    (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    [Nontrivial (CompactMultiplicity A K δ ρ)]
    (k : ℕ) (p : Fin (k + 1) × Bool ↪ J) (c : Fin (k + 1) → ℂ)
    (hc : ∀ i, c i * c i = -1) (hcard : 2 * (k + 1) ≤ Fintype.card J)
    (f : ρ.IntertwiningMap (matrixExteriorTensorOfDegrees Q Q (k + 1) (k + 1)))
    (hf : Function.Injective f) (v : V) (hv : v ≠ 0) (a : ℂ)
    (hvf : f v = a • (coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c)) :
    Nonempty (Representation.Equiv ρ
      (typeACompactExteriorTensorOrbitRepresentation (k + 1)
        (coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c))) := by
  let w := coordinatePairWedge p c
  let x := w ⊗ₜ[ℂ] w
  let r := (specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J)).symm.toMonoidHom
  let σ := matrixExteriorTensorOfDegrees Q Q (k+1) (k+1)
  let τ := typeACompactExteriorTensorOrbitRepresentation (k+1) x
  have hr (g : K) : (r g).val = g.val.val :=
    congrArg (fun t : K ↦ t.val.val)
      ((specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J)).apply_symm_apply g)
  have hσ (g : K) (z : ET[k+1,k+1]) :
      σ g z = compactExteriorTensorRepresentation (k+1) (r g) z := by
    change TensorProduct.map (exteriorPower.map (k+1) (Q g).toLin')
      (exteriorPower.map (k+1) (Q g).toLin') z = _
    rw [hQ]
    change _ = TensorProduct.map (exteriorPower.map (k+1)
      (((r g).val.map (algebraMap ℝ ℂ)).toLin'))
      (exteriorPower.map (k+1) (((r g).val.map (algebraMap ℝ ℂ)).toLin')) z
    rw [hr]
  let P := (P[k+1,x]).toSubmodule
  let N : Subrepresentation ρ :=
    { toSubmodule := P.comap f.toLinearMap
      apply_mem_toSubmodule := fun g z hz ↦ by
        change f z ∈ P at hz
        change f (ρ g z) ∈ P
        rw [f.isIntertwining ρ σ, hσ]
        exact (P[k+1,x]).apply_mem_toSubmodule (r g) hz }
  have hx : x ∈ P := Submodule.subset_span ⟨1, by simp⟩
  have hvN : v ∈ N := by
    change f v ∈ P
    rw [hvf]
    exact P.smul_mem a hx
  have hN : N = ⊤ := (eq_bot_or_eq_top N).resolve_left (fun h ↦ hv (by
    have he := congrArg Subrepresentation.toSubmodule h
    change v ∈ N.toSubmodule at hvN
    rw [he] at hvN
    exact (Submodule.mem_bot ℂ).mp hvN))
  have hmem (u : V) : f u ∈ P := by
    have he := congrArg Subrepresentation.toSubmodule hN
    change u ∈ N.toSubmodule
    rw [he]
    exact Submodule.mem_top
  let j : ρ.IntertwiningMap τ :=
    ⟨f.toLinearMap.codRestrict P hmem, fun g ↦ LinearMap.ext fun z ↦ Subtype.ext (by
      change f (ρ g z) = compactExteriorTensorRepresentation (k+1) (r g) (f z)
      rw [f.isIntertwining ρ σ, hσ])⟩
  have hj : Function.Injective j := fun _ _ he ↦ hf (congrArg Subtype.val he)
  have hfv : f v ≠ 0 := fun hz ↦ hv (hf (hz.trans (map_zero f).symm))
  have ha : a ≠ 0 := fun hz ↦ hfv (by rw [hvf, hz, zero_smul])
  have hxrange : x ∈ f.toLinearMap.range := by
    refine ⟨a⁻¹ • v, ?_⟩
    change f (a⁻¹ • v) = x
    rw [map_smul]
    change a⁻¹ • f v = x
    rw [hvf, smul_smul, inv_mul_cancel₀ ha, one_smul]
  have hPrange : P ≤ f.toLinearMap.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    obtain ⟨g', hg'⟩ :=
      (specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J)).symm.surjective g
    rw [← hg']
    change compactExteriorTensorRepresentation (k + 1) (r g') x ∈ f.toLinearMap.range
    rw [← hσ g' x]
    exact f.range.apply_mem_toSubmodule g' hxrange
  have hjs : Function.Surjective j := by
    intro y
    obtain ⟨u, hu⟩ := hPrange y.property
    exact ⟨u, Subtype.ext hu⟩
  exact ⟨j.ofBijective ⟨hj, hjs⟩⟩

/-- The degree-zero exterior tensor contains only the trivial compact type. -/
theorem typeA_compactEquiv_trivial_of_degree_zero
    (Q : K →* Matrix J J ℂ) (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (f : IntertwiningMap ρ (matrixExteriorTensorOfDegrees Q Q 0 0))
    (hf : Function.Injective f) :
    Nonempty (Representation.Equiv ρ (Representation.trivial ℂ K ℂ)) := by
  let e := matrixExteriorTensor_rightDegreeZeroEquiv Q 0
  let j := e.toIntertwiningMap.comp f
  let z := exteriorPower.zeroEquiv ℂ (J → ℂ)
  let q : IntertwiningMap ρ (Representation.trivial ℂ K ℂ) :=
    ⟨z.toLinearMap.comp j.toLinearMap, fun g ↦ LinearMap.ext fun v ↦ by
      change z (j (ρ g v)) = z (j v)
      have h := congrArg z (j.isIntertwining ρ (matrixExteriorPowerRepresentation Q 0) g v)
      simpa only [matrixExteriorPowerRepresentation_degreeZero_eq_one Q,
        MonoidHom.one_apply, Module.End.one_apply] using h⟩
  have hq : Function.Injective q := z.injective.comp (e.injective.comp hf)
  letI : Representation.IsIrreducible (Representation.trivial ℂ K ℂ) :=
    trivialComplexRepresentation_irreducible
  letI : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ K) ρ.asModule
  have hq0 : q ≠ 0 := fun hz ↦
    (LinearMap.ne_zero_of_injective hq) (by rw [hz]; rfl)
  exact ⟨q.ofBijective ⟨hq, (Representation.IsIrreducible.surjective_or_eq_zero q).resolve_right hq0⟩⟩

section Isotropic

attribute [local instance] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] {opp : J → J}
  [FiniteDimensional ℝ E] [I.Boundaryless]
  [LieGroup I ∞ ↥(specialLinearOrthogonalSubgroup J)]
  [ConnectedSpace ↥(specialLinearOrthogonalSubgroup J)]

local notation "𝔨" => GroupLieAlgebra I ↥K
local notation "𝔨ℂ" => (ℂ ⊗[ℝ] 𝔨)
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)

local instance typeAExhaustionIsotropicLEInfty : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance typeAExhaustionIsotropicRegularity : LieGroup I (minSmoothness ℝ 3) ↥K :=
  LieGroup.of_le (n := ∞) ENat.LEInfty.out

local instance typeAExhaustionMultiplicityExteriorAddCommGroup (r s : ℕ) : AddCommGroup ET[r,s] :=
  Module.addCommMonoidToAddCommGroup ℂ
local instance typeAExhaustionMultiplicityExteriorRealModule (r s : ℕ) : Module ℝ ET[r,s] :=
  Module.restrictScalars ℝ ℂ _
local instance typeAExhaustionMultiplicityExteriorScalarTower (r s : ℕ) : IsScalarTower ℝ ℂ ET[r,s] :=
  IsScalarTower.restrictScalars ℝ ℂ _

set_option maxHeartbeats 1600000 in
/-- Every spherical compact representation of level at most two in the
paired coordinates is trivial or one of the exterior-square compact orbits.
Both middle-degree orientations are retained.

Blueprint: unitary_shimura.spherical_petite_compact_exhaustion
-/
theorem typeA_sphericalCompact_exhaustion_of_isotropic_comparison
    (hopp : Function.Involutive opp) (p : ι ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (hEntry : ∀ a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val a b))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    [Nontrivial (CompactMultiplicity A K δ ρ)]
    (e : 𝔨ℂ ≃ₗ⁅ℂ⁆ L) (b : Basis J ℂ (J → ℂ))
    (hb : ∀ i x, (x = p i ∨ x = opp (p i)) → ∃ a c : ℂ, c * c = -1 ∧
      b x = a • (Pi.basisFun ℂ J (p i) + c • Pi.basisFun ℂ J (opp (p i))))
    (γ : ι → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h₀ : ∀ i, γ i 0 = 1)
    (he : ∀ i, e (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (γ i) (h₀ i)) =
      orthogonalPairingRootVector opp hopp (p i) (p i))
    (hrot : ∀ i t x, (((γ i t).val.val.map (algebraMap ℝ ℂ)).toLin') (b x) =
      Complex.exp ((((if x = opp (p i) then (1 : ℤ) else 0) -
        (if x = p i then 1 else 0) : ℤ) : ℂ) * Complex.I * (t : ℂ)) • b x)
    (hspan : (⨆ m : {m : ι → ℤ // ∀ i, |m i| ≤ 2}, ⨅ i,
      (imaginaryFiniteRepresentationDifferential hV ρ hρ
        (rootCompactGenerator (γ i) (h₀ i))).eigenspace (m.val i : ℂ)) = ⊤) :
    Nonempty (Representation.Equiv ρ (Representation.trivial ℂ K ℂ)) ∨
      ∃ (k : ℕ), 2 * (k + 1) ≤ Fintype.card J ∧
        ∃ (q : Fin (k + 1) × Bool ↪ J) (c : Fin (k + 1) → ℂ),
          (∀ i, c i * c i = -1) ∧
          Nonempty (Representation.Equiv ρ
            (typeACompactExteriorTensorOrbitRepresentation (k + 1)
              (coordinatePairWedge q c ⊗ₜ[ℂ] coordinatePairWedge q c))) := by
  classical
  let r := (specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J)).symm.toMonoidHom
  let Q : K →* Matrix J J ℂ := (algebraMap ℝ ℂ).mapMatrix.toMonoidHom.comp
    ((Matrix.specialOrthogonalGroup J ℝ).subtype.comp r)
  have hQ (g : K) : Q g = g.val.val.map (algebraMap ℝ ℂ) := by
    change ((r g).val.map (algebraMap ℝ ℂ)) = _
    exact congrArg (fun t : K ↦ t.val.val.map (algebraMap ℝ ℂ))
      ((specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J)).apply_symm_apply g)
  have hQE (a d : J) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : K ↦ Q g a d) :=
    (Complex.ofRealCLM.contDiff.contMDiff.comp (hEntry a d)).congr fun g ↦
      congrArg (fun C : Matrix J J ℂ ↦ C a d) (hQ g)
  let R (i : ι) := orthogonalPairingRootVector opp hopp (p i) (p i)
  let Z (i : ι) := rootCompactGenerator (I := I) (γ i) (h₀ i)
  have hE (i : ι) : e.symm (R i) = Complex.I ⊗ₜ[ℝ] Z i := by
    change e.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) = _
    rw [← he i, e.symm_apply_apply]
  let D := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom
  have hD (i : ι) : D (R i) = imaginaryFiniteRepresentationDifferential hV ρ hρ (Z i) := by
    change complexifiedFiniteRepresentationLieHom hV ρ hρ (e.symm (R i)) = _
    rw [hE, complexifiedFiniteRepresentationLieHom_apply,
      complexifiedFiniteRepresentationDifferential_tmul]
    rfl
  have hspan' : (⨆ m : {m : ι → ℤ // ∀ i, |m i| ≤ 2}, ⨅ i,
      (D (R i)).eigenspace (m.val i : ℂ)) = ⊤ := by
    simpa only [hD, Z] using hspan
  have hmodels := exists_orthogonalCompactIntertwiner_to_exteriorTensor
    hopp p h hh hinj hpos hsurj hV ρ hρ e Q hQE b
  dsimp only at hmodels
  obtain ⟨m, j, k, hm, hj, hk, v, ST, f, hf, hvf, hST⟩ := hmodels hspan' (by
    intro a d i ST
    rw [LieHom.comp_apply, LieEquiv.coe_toLieHom, hE,
      complexifiedFiniteRepresentationLieHom_apply,
      complexifiedFiniteRepresentationDifferential_tmul]
    exact imaginaryDifferential_matrixExteriorTensorOfDegrees_apply_pairedBasis
      Q a d _ _ (γ i) (hs i) (h₀ i) b p (opp ∘ p) i
      (fun t x ↦ by rw [hQ]; exact hrot i t x) ST)
  have hcard : 2 * Fintype.card ι ≤ Fintype.card J := by
    have hq : Function.Injective (opp ∘ p) := hopp.injective.comp p.injective
    have hpq (i l : ι) : p i ≠ opp (p l) := by
      intro hl
      have heq := congrArg h hl
      rw [hh] at heq
      linarith [hpos i, hpos l]
    let q : ι ⊕ ι → J := Sum.elim p (opp ∘ p)
    have hqi : Function.Injective q := by
      rintro (i | i) (l | l) hl
      · exact congrArg Sum.inl (p.injective hl)
      · exact (hpq i l hl).elim
      · exact (hpq l i hl.symm).elim
      · exact congrArg Sum.inr (hq hl)
    simpa only [Fintype.card_sum, two_mul] using Fintype.card_le_of_injective q hqi
  have hjc : 2 * j ≤ Fintype.card J := by
    rw [hj]
    exact (Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)).trans hcard
  have hkc : 2 * k ≤ Fintype.card J := by
    rw [hk]
    exact (Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)).trans hcard
  let : Fintype ↥M := @Fintype.ofFinite _ finite_typeACompactCartanIntersection
  obtain ⟨ℓ, hℓ⟩ := exists_ne (0 : CompactMultiplicity A K δ ρ)
  obtain ⟨u, hu⟩ := exists_trivial_intertwiner_of_invariant_functional ↥M _ ℓ hℓ
  have hu₀ : u 1 ≠ 0 := fun h ↦ one_ne_zero (hu (h.trans (map_zero u).symm))
  have hfix (g : ↥M) : ρ (Subgroup.inclusion (inf_le_right : M ≤ K) g) (u 1) = u 1 :=
    (u.isIntertwining _ _ g 1).symm
  have heq := typeAExteriorDegrees_eq_of_fixed_intertwiner Q hQ ρ j k hjc hkc f hf (u 1) hu₀ hfix
  subst heq
  rcases j with _ | j
  · exact Or.inl (typeA_compactEquiv_trivial_of_degree_zero Q ρ f hf)
  · have hpq (i l : ι) : p i ≠ opp (p l) := by
      intro hl
      have heq := congrArg h hl
      rw [hh] at heq
      linarith [hpos i, hpos l]
    obtain ⟨d, a, c, hc, hv'⟩ := exists_coordinatePairWedge_of_equal_exterior_degrees p
      (opp ∘ p) p.injective (hopp.injective.comp p.injective) hpq b hb m hm (j + 1)
      hj hk ST.1 ST.2 hST
    have hv : v ≠ 0 := fun hz ↦ (Basis.ne_zero _ ST) (by rw [← hvf, hz, map_zero])
    exact Or.inr ⟨j, hjc, d, c, hc,
      typeA_compactEquiv_exterior_orbit_of_highest_vector Q hQ hEntry ρ j d c hc hjc
        f hf v hv (a * a) (hvf.trans hv')⟩

end Isotropic

end Langlands.RealCoveringGroups
