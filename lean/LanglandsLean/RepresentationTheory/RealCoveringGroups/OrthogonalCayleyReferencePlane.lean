import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorOneColumn
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAHighestWeightPairing

/-! # An exterior realization from a single reference plane -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Matrix Module Set
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {J β ι V : Type*} [Fintype J] [DecidableEq J] [LinearOrder J]
  [Fintype β] [DecidableEq β] [Fintype ι]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local notation "K" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "W[" r "]" => (⋀[ℂ]^r (J → ℂ))
local notation "U[" r "," s "]" => (W[r] ⊗[ℂ] W[s])

local instance cayleyExteriorPowerTopologicalGroup : IsTopologicalGroup ↥K :=
  topologicalGroup_of_lieGroup Iₛ ∞


attribute [local instance] orthogonalExteriorCompactAddCommGroup

attribute [local instance] exteriorTensorLevelRealModule exteriorTensorLevelScalarTower

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- In the Cayley atlas, a smooth irreducible special orthogonal
representation of level at most one along a commuting family of
paired plane rotations embeds in a single exterior power. At level
zero along those planes the representation is trivial.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_specialOrthogonalCayleyIntertwiner_to_exteriorPower_of_bound
    {opp : J → J} (hopp : Function.Involutive opp) (p : ι ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (e : ι → (Fin 2 ⊕ β) ≃ J)
    (he₀ : ∀ i, e i (.inl 0) = opp (p i)) (he₁ : ∀ i, e i (.inl 1) = p i)
    (F : LieAlgebra.Orthogonal.so J ℂ ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (hF : ∀ i, (F.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) : Matrix J J ℂ) =
      Complex.I • (Matrix.single (opp (p i)) (p i) 1 - Matrix.single (p i) (opp (p i)) 1))
    (b : Basis J ℂ (J → ℂ))
    (hb : ∀ i x, (F.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) : Matrix J J ℂ).toLin' (b x) =
      (((if x = p i then (1 : ℤ) else 0) - (if x = opp (p i) then 1 else 0) : ℤ) : ℂ) • b x)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ ↥K V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ) hV ρ)
    (q : ℤ) (hq : q ≤ 1)
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
        (typeACompactPlaneRotation_zero (e i)))).HasEigenvalue z → ‖z‖ ≤ (q : ℝ)) :
    let Q : K →* Matrix J J ℂ :=
      (algebraMap ℝ ℂ).mapMatrix.toMonoidHom.comp (Matrix.specialOrthogonalGroup J ℝ).subtype
    ∃ r ≤ Fintype.card ι, ∃ f : ρ.IntertwiningMap (matrixExteriorPowerRepresentation Q r),
      Function.Injective f ∧ (q = 0 → r = 0 ∧ ρ = 1) := by
  intro Q
  obtain ⟨φ, hφ, hrot⟩ := exists_specialOrthogonalCayleyPairedRotations opp hopp p e he₀ he₁ F hF b hb
  have hQ (i j : J) : ContMDiff Iₛ 𝓘(ℝ, ℂ) ∞ (fun g : K ↦ Q g i j) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp (contMDiff_specialOrthogonalCayley_entry i j)
  have hQinj : Function.Injective Q := by
    intro g g' hgg'
    apply Subtype.ext
    ext a d
    exact Complex.ofReal_injective (congrArg (fun M : Matrix J J ℂ ↦ M a d) hgg')
  let w (i : ι) (t : ℝ) (x : J) := Complex.exp
    ((((if x = opp (p i) then (1 : ℤ) else 0) - (if x = p i then 1 else 0) : ℤ) : ℂ) *
      Complex.I * (t : ℂ))
  have hd (i : ι) (t : ℝ) (x : J) :
      (Q (typeACompactPlaneRotation (e i) t)).toLin' (b x) = w i t x • b x := hrot i t x
  have hc (i j : ι) (s t : ℝ) :
      Commute (typeACompactPlaneRotation (e i) s) (typeACompactPlaneRotation (e j) t) := by
    apply hQinj
    rw [map_mul, map_mul]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
    apply b.ext
    intro x
    simp only [LinearMap.comp_apply, hd, map_smul, smul_smul, mul_comm (w j t x) (w i s x)]
  let R (i : ι) := orthogonalPairingRootVector opp hopp (p i) (p i)
  let Z (i : ι) := rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
    (typeACompactPlaneRotation_zero (e i))
  have hφ' (i : ι) : φ (Complex.I ⊗ₜ[ℝ] Z i) = R i := hφ i
  let D := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp φ.symm.toLieHom
  have hD (i : ι) : D (R i) = imaginaryFiniteRepresentationDifferential hV ρ hρ (Z i) := by
    change complexifiedFiniteRepresentationLieHom hV ρ hρ (φ.symm (R i)) = _
    rw [← hφ' i, φ.symm_apply_apply, complexifiedFiniteRepresentationLieHom_apply,
      complexifiedFiniteRepresentationDifferential_tmul]
    rfl
  have hq₂ : q ≤ 2 := hq.trans (by norm_num)
  have hperiodic := periodic_iSup_jointBoundedImaginaryWeights_eq_top_of_bound hV ρ hρ
    (fun i ↦ typeACompactPlaneRotation (e i)) (fun i ↦ contMDiff_typeACompactPlaneRotation_cayley (e i))
    (fun i ↦ typeACompactPlaneRotation_zero (e i)) (fun i ↦ typeACompactPlaneRotation_add (e i))
    (fun i ↦ typeACompactPlaneRotation_two_pi (e i)) hc q hq₂ hl
  have hspan :
      (⨆ m : {m : ι → ℤ // ∀ i, |m i| ≤ q}, ⨅ i, (D (R i)).eigenspace (m.val i : ℂ)) = ⊤ := by
    simp only [hD]
    exact hperiodic
  let B (r s : ℕ) := Basis.tensorProduct (b.exteriorPower r) (b.exteriorPower s)
  let hU (r s : ℕ) : Module.Finite ℂ U[r,s] := Module.Finite.of_basis (B r s)
  let η (r s : ℕ) := matrixExteriorTensorOfDegrees Q Q r s
  let hη (r s : ℕ) := isSmoothFiniteRepresentation_matrixExteriorTensorOfDegrees Q Q r s
    (hU r s) hQ hQ
  let A (r s : ℕ) := (complexifiedFiniteRepresentationLieHom (hU r s) (η r s)
    (hη r s)).comp φ.symm.toLieHom
  have hA (r s : ℕ) (i : ι) (ST : powersetCard J r × powersetCard J s) :
      A r s (R i) (B r s ST) =
        (orthogonalExteriorPairWeight p (opp ∘ p) ST.1.val ST.2.val i : ℂ) • B r s ST := by
    change complexifiedFiniteRepresentationLieHom (hU r s) (η r s) (hη r s)
      (φ.symm (R i)) (B r s ST) = _
    rw [← hφ' i, φ.symm_apply_apply, complexifiedFiniteRepresentationLieHom_apply,
      complexifiedFiniteRepresentationDifferential_tmul]
    change imaginaryFiniteRepresentationDifferential (hU r s) (η r s) (hη r s) (Z i) (B r s ST) = _
    exact imaginaryDifferential_matrixExteriorTensorOfDegrees_apply_pairedBasis Q r s
      (hU r s) (hη r s) (typeACompactPlaneRotation (e i))
      (contMDiff_typeACompactPlaneRotation_cayley (e i)) (typeACompactPlaneRotation_zero (e i))
      b p (opp ∘ p) i (hrot i) ST
  exact exists_orthogonalCompactIntertwiner_to_exteriorPower_of_bound hopp p h hh hinj hpos hsurj
    hV ρ hρ φ Q hQ b q hq hspan hA

end

open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {J U X : Type*} [Fintype J] [DecidableEq J] [LinearOrder J]
  [Fintype U] [DecidableEq U] [AddCommGroup X] [Module ℂ X] [Module ℝ X]
  [IsScalarTower ℝ ℂ X]

local notation "K" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₛ" => 𝓘(ℝ, ↥S)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A bound of one on a reference plane gives a compact embedding in
one exterior power, of degree at most half the coordinate dimension.
A bound of zero on the reference plane makes the action trivial.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_specialOrthogonalCayleyIntertwiner_to_exteriorPower_of_reference_bound
    (e : (Fin 2 ⊕ U) ≃ J)
    (hX : Module.Finite ℂ X) (ρ : Representation ℂ ↥K X) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ) hX ρ) (q : ℤ) (hq : q ≤ 1)
    (hl : ∀ z, (imaginaryFiniteRepresentationDifferential hX ρ hρ
      (rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation e)
        (typeACompactPlaneRotation_zero e))).HasEigenvalue z → ‖z‖ ≤ (q : ℝ)) :
    let Q : K →* Matrix J J ℂ :=
      (algebraMap ℝ ℂ).mapMatrix.toMonoidHom.comp (Matrix.specialOrthogonalGroup J ℝ).subtype
    ∃ r ≤ Fintype.card J / 2, ∃ f : ρ.IntertwiningMap (matrixExteriorPowerRepresentation Q r),
      Function.Injective f ∧ (q = 0 → r = 0 ∧ ρ = 1) := by
  classical
  intro Q
  let : Nonempty J := ⟨e (.inl 0)⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := J))
  let f : Fin (n + 1) ≃ J := (Fintype.equivFinOfCardEq hn).symm
  obtain ⟨opp, ho, p, h, F, b, _, _, hh, hinj, hpos, hsurj, _, hF, hb, heig⟩ :=
    exists_typeA_consecutivePairing_height_comparison (n := n)
  let op := f ∘ opp ∘ f.symm
  let p' := p.trans f.toEmbedding
  let h' := h ∘ f.symm
  have ho' : Function.Involutive op := by
    intro x
    simp only [op, Function.comp_apply, Equiv.symm_apply_apply, ho _, Equiv.apply_symm_apply]
  obtain ⟨G, c, hG, _, hGc⟩ := exists_orthogonalPairedPlanes_reindex f opp ho p F hF b hb heig
  have hh' (x : J) : h' (op x) = -h' x := by
    simp only [h', op, Function.comp_apply, Equiv.symm_apply_apply, hh]
  have hpos' (i : Fin ((n + 1) / 2)) : 0 < h' (p' i) := by
    change 0 < h (f.symm (f (p i)))
    rw [Equiv.symm_apply_apply]
    exact hpos i
  have hsurj' (x : J) (hx : 0 < h' x) : ∃ i, p' i = x := by
    obtain ⟨i, hi⟩ := hsurj (f.symm x) hx
    exact ⟨i, (congrArg f hi).trans (f.apply_symm_apply x)⟩
  have hne (i : Fin ((n + 1) / 2)) : op (p' i) ≠ p' i := by
    intro hi
    have hn := hh' (p' i)
    rw [hi] at hn
    linarith [hpos' i]
  choose E hE₀ hE₁ using fun i ↦ exists_typeA_planeIndexEquiv (op (p' i)) (p' i) (hne i)
  have hbound (i : Fin ((n + 1) / 2)) : ∀ z,
      (imaginaryFiniteRepresentationDifferential hX ρ hρ
        (rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (E i))
          (typeACompactPlaneRotation_zero (E i)))).HasEigenvalue z → ‖z‖ ≤ (q : ℝ) := by
    obtain ⟨g, u, hu, hg⟩ := exists_typeACompactPlaneRotation_conjugate e (E i)
    exact rotationSpectralNormBound_of_conjugate_time_sign hX ρ hρ
      (typeACompactPlaneRotation e) (typeACompactPlaneRotation (E i))
      (contMDiff_typeACompactPlaneRotation_cayley e) (contMDiff_typeACompactPlaneRotation_cayley (E i))
      (typeACompactPlaneRotation_zero e) (typeACompactPlaneRotation_zero (E i))
      g u hu hg (q : ℝ) hl
  obtain ⟨r, hr, j, hj, hz⟩ :=
    exists_specialOrthogonalCayleyIntertwiner_to_exteriorPower_of_bound ho' p' h' hh'
      (hinj.comp f.symm.injective) hpos' hsurj' E hE₀ hE₁ G hG c hGc hX ρ hρ q hq hbound
  refine ⟨r, ?_, j, hj, hz⟩
  simpa only [Fintype.card_fin, hn] using hr

end Langlands.RealCoveringGroups
