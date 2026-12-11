import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorCompactOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactTypeLevel

/-! # Levels of exterior tensor squares along plane rotations

Home node: unitary_shimura.exterior_tensor_rotation_level.
-/

noncomputable section

open Matrix Module Set
open scoped BigOperators ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

/-- The sum of a coordinate indicator over an exterior subset is its membership indicator. -/
theorem typeC_sum_coordinateIndicator {ι : Type*} [LinearOrder ι] (j : ℕ) (p : ι) (S : powersetCard ι j) :
    (∑ i, if powersetCard.ofFinEmbEquiv.symm S i = p then (1 : ℤ) else 0) =
      if p ∈ S.val then 1 else 0 := by
  classical
  let e := S.val.orderEmbOfFin (powersetCard.card_eq S)
  change (∑ i, if e i = p then (1 : ℤ) else 0) = _
  rw [← Finset.sum_image (f := fun q : ι ↦ if q = p then (1 : ℤ) else 0)
    (g := e) (s := Finset.univ) e.injective.injOn]
  simp [e, Finset.image_orderEmbOfFin_univ]


variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

local notation "SO" => (Matrix.specialOrthogonalGroup ι ℝ : Type _)
local notation "W[" j "]" => (⋀[ℂ]^j (ι → ℂ))
local notation "V[" j "]" => (W[j] ⊗[ℂ] W[j])

omit [Fintype ι] in
/-- The sum of a single positive and a single negative coordinate weight
over any subset has absolute value at most one.

Blueprint: unitary_shimura.exterior_tensor_rotation_level
-/
theorem subset_planeWeight_bounds {j : ℕ} (a b : ι) (s : powersetCard ι j) :
    let m (i : ι) : ℤ := (if i = a then 1 else 0) - (if i = b then 1 else 0)
    let e := s.val.orderEmbOfFin s.property
    (-1 : ℤ) ≤ (∑ i, m (e i)) ∧ (∑ i, m (e i)) ≤ 1 := by
  cases Subsingleton.elim ‹DecidableEq ι› (LinearOrder.toDecidableEq (α := ι))
  intro m e
  change -1 ≤ (∑ i, ((if powersetCard.ofFinEmbEquiv.symm s i = a then (1 : ℤ) else 0) -
    (if powersetCard.ofFinEmbEquiv.symm s i = b then 1 else 0))) ∧
    (∑ i, ((if powersetCard.ofFinEmbEquiv.symm s i = a then (1 : ℤ) else 0) -
      (if powersetCard.ofFinEmbEquiv.symm s i = b then 1 else 0))) ≤ 1
  simp only [Finset.sum_sub_distrib, typeC_sum_coordinateIndicator]
  split_ifs <;> decide

omit [Fintype ι] in
/-- The sum of the weights on any exterior basis vector lies between
minus one and one when a single defining line has weight \(1\).

Blueprint: unitary_shimura.exterior_tensor_rotation_level
-/
theorem subset_singleWeight_bounds {j : ℕ} (p : ι) (S : powersetCard ι j) :
    let w := ∑ i, if powersetCard.ofFinEmbEquiv.symm S i = p then (1 : ℤ) else 0
    (-1 : ℤ) ≤ w ∧ w ≤ 1 := by
  cases Subsingleton.elim ‹DecidableEq ι› (LinearOrder.toDecidableEq (α := ι))
  dsimp only
  rw [typeC_sum_coordinateIndicator]
  split_ifs <;> decide

omit [Fintype ι] [DecidableEq ι] in
/-- Exterior products of diagonal rotation vectors have the sum of
their rotation weights.

Blueprint: unitary_shimura.exterior_tensor_rotation_level
-/
theorem exteriorPower_eigenbasis_of_diagonal_curve (j : ℕ)
    (e : Basis ι ℂ (ι → ℂ)) (B : Module.End ℂ (ι → ℂ)) (m : ι → ℤ) (t : ℝ)
    (he : ∀ i, B (e i) = Complex.exp ((m i : ℂ) * Complex.I * (t : ℂ)) • e i)
    (S : powersetCard ι j) :
    let c : ℤ := ∑ i, m (powersetCard.ofFinEmbEquiv.symm S i)
    exteriorPower.map j B (e.exteriorPower j S) =
      Complex.exp ((c : ℂ) * Complex.I * (t : ℂ)) • e.exteriorPower j S := by
  intro c
  let f := powersetCard.ofFinEmbEquiv.symm S
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
  change exteriorPower.ιMulti ℂ j (fun i ↦ B (e (f i))) =
    _ • exteriorPower.ιMulti ℂ j (fun i ↦ e (f i))
  simp_rw [he]
  rw [AlternatingMap.map_smul_univ, ← Complex.exp_sum]
  have hc : (c : ℂ) * Complex.I * (t : ℂ) =
      ∑ i, (m (f i) : ℂ) * Complex.I * (t : ℂ) := by
    dsimp only [c, f]
    push_cast
    simp only [Finset.sum_mul]
  rw [hc]

omit [Fintype ι] [DecidableEq ι] in
/-- The tensor of exterior basis vectors has the sum of the two exterior weights.

Blueprint: unitary_shimura.exterior_tensor_rotation_level
-/
theorem exteriorTensorOfDegrees_eigenbasis_of_diagonal_curves (j k : ℕ)
    {κ : Type*} [LinearOrder κ]
    (e : Basis ι ℂ (ι → ℂ)) (f : Basis κ ℂ (κ → ℂ))
    (B : Module.End ℂ (ι → ℂ)) (C : Module.End ℂ (κ → ℂ))
    (m : ι → ℤ) (n : κ → ℤ) (t : ℝ)
    (he : ∀ i, B (e i) = Complex.exp ((m i : ℂ) * Complex.I * (t : ℂ)) • e i)
    (hf : ∀ i, C (f i) = Complex.exp ((n i : ℂ) * Complex.I * (t : ℂ)) • f i)
    (s : powersetCard ι j × powersetCard κ k) :
    let c (S : powersetCard ι j) : ℤ := ∑ i, m (powersetCard.ofFinEmbEquiv.symm S i)
    let d (S : powersetCard κ k) : ℤ := ∑ i, n (powersetCard.ofFinEmbEquiv.symm S i)
    let b := Basis.tensorProduct (e.exteriorPower j) (f.exteriorPower k)
    TensorProduct.map (exteriorPower.map j B) (exteriorPower.map k C) (b s) =
      Complex.exp (((c s.1 + d s.2 : ℤ) : ℂ) * Complex.I * (t : ℂ)) • b s := by
  intro c d b
  have h₁ := exteriorPower_eigenbasis_of_diagonal_curve j e B m t he s.1
  have h₂ := exteriorPower_eigenbasis_of_diagonal_curve k f C n t hf s.2
  change exteriorPower.map j B (e.exteriorPower j s.1) =
    Complex.exp ((c s.1 : ℂ) * Complex.I * (t : ℂ)) • e.exteriorPower j s.1 at h₁
  change exteriorPower.map k C (f.exteriorPower k s.2) =
    Complex.exp ((d s.2 : ℂ) * Complex.I * (t : ℂ)) • f.exteriorPower k s.2 at h₂
  simp only [b, Basis.tensorProduct_apply', TensorProduct.map_tmul, h₁, h₂,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, ← Complex.exp_add, Int.cast_add]
  have hsum : (d s.2 : ℂ) * Complex.I * (t : ℂ) + (c s.1 : ℂ) * Complex.I * (t : ℂ) =
      ((c s.1 : ℂ) + (d s.2 : ℂ)) * Complex.I * (t : ℂ) := by ring
  rw [hsum]

omit [Fintype ι] [DecidableEq ι] in
/-- The tensor of exterior basis vectors has the sum of the two exterior weights.

Blueprint: unitary_shimura.exterior_tensor_rotation_level
-/
theorem exteriorTensorProduct_eigenbasis_of_diagonal_curves (j : ℕ)
    (e f : Basis ι ℂ (ι → ℂ)) (B C : Module.End ℂ (ι → ℂ)) (m n : ι → ℤ) (t : ℝ)
    (he : ∀ i, B (e i) = Complex.exp ((m i : ℂ) * Complex.I * (t : ℂ)) • e i)
    (hf : ∀ i, C (f i) = Complex.exp ((n i : ℂ) * Complex.I * (t : ℂ)) • f i)
    (s : powersetCard ι j × powersetCard ι j) :
    let c (S : powersetCard ι j) : ℤ := ∑ i, m (powersetCard.ofFinEmbEquiv.symm S i)
    let d (S : powersetCard ι j) : ℤ := ∑ i, n (powersetCard.ofFinEmbEquiv.symm S i)
    let b := Basis.tensorProduct (e.exteriorPower j) (f.exteriorPower j)
    TensorProduct.map (exteriorPower.map j B) (exteriorPower.map j C) (b s) =
      Complex.exp (((c s.1 + d s.2 : ℤ) : ℂ) * Complex.I * (t : ℂ)) • b s :=
  exteriorTensorOfDegrees_eigenbasis_of_diagonal_curves j j e f B C m n t he hf s

variable {E H α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

local instance exteriorTensorLevelRealModule (j k : ℕ) : Module ℝ (W[j] ⊗[ℂ] W[k]) :=
  Module.restrictScalars ℝ ℂ _

local instance exteriorTensorLevelScalarTower (j k : ℕ) : IsScalarTower ℝ ℂ (W[j] ⊗[ℂ] W[k]) :=
  IsScalarTower.restrictScalars ℝ ℂ _

section Pullback

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [ChartedSpace H Γ]

set_option backward.isDefEq.respectTransparency false in
/-- An exponential scalar orbit determines the differential on its vector. -/
theorem finiteRepresentationDifferential_apply_of_exponential_curve
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ Γ V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → Γ) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h₀ : γ 0 = 1)
    (v : V) (a : ℂ) (h : ∀ t : ℝ, ρ (γ t) v = Complex.exp (a * (t : ℂ)) • v) :
    finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator γ h₀) v = a • v := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  have hd := orbit_hasDerivAt_zero hV ρ hρ e γ hs h₀ v
  have he : (fun t ↦ e (ρ (γ t) v)) =
      fun t : ℝ ↦ Complex.exp (a * (t : ℂ)) • e v := by
    funext t; rw [h, map_smul]
  rw [he] at hd
  have hc : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have ha : HasDerivAt (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) a 0 := by
    simpa using ((hc.const_mul a).cexp)
  apply e.injective
  rw [finiteRepresentationDifferential_apply, map_smul]
  exact hd.unique (ha.smul_const (e v))

set_option backward.isDefEq.respectTransparency false in
/-- Differentiation of the rotation phases diagonalizes the imaginary
differential on the given basis.

Blueprint: unitary_shimura.exterior_tensor_rotation_level
-/
theorem imaginaryDifferential_apply_of_exponential_basis
    {η V : Type*} [Fintype η] [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ Γ V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → Γ) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h₀ : γ 0 = 1)
    (b : Basis η ℂ V) (m : η → ℤ)
    (ha : ∀ t i, ρ (γ t) (b i) = Complex.exp ((m i : ℂ) * Complex.I * (t : ℂ)) • b i)
    (i : η) :
    imaginaryFiniteRepresentationDifferential hV ρ hρ (rootCompactGenerator γ h₀) (b i) =
      -(m i : ℂ) • b i := by
  have hd := finiteRepresentationDifferential_apply_of_exponential_curve
    hV ρ hρ γ hs h₀ (b i) ((m i : ℂ) * Complex.I) (fun t ↦ ha t i)
  rw [finiteRepresentationDifferential_apply] at hd
  rw [imaginaryFiniteRepresentationDifferential_apply, hd, smul_smul]
  congr 1
  calc
    Complex.I * ((m i : ℂ) * Complex.I) = (m i : ℂ) * (Complex.I * Complex.I) := by ring
    _ = -(m i : ℂ) := by rw [Complex.I_mul_I, mul_neg_one]

/-- A nonzero basis coefficient of an eigenvector determines its eigenvalue. -/
theorem eigenvalue_eq_of_basis_coefficient
    {η V : Type*} [AddCommGroup V] [Module ℂ V] (b : Basis η ℂ V)
    (D : Module.End ℂ V) (w : η → ℂ) (hD : ∀ j, D (b j) = w j • b j)
    (v : V) (z : ℂ) (hv : D v = z • v) (i : η) (hi : b.repr v i ≠ 0) : w i = z := by
  have hcoord : (b.coord i).comp D = w i • b.coord i := by
    apply b.ext; intro j
    rw [LinearMap.comp_apply, hD, map_smul, LinearMap.smul_apply]
    by_cases hij : j = i
    · subst j; rfl
    · simp [Basis.coord_apply, hij]
  have h := congrArg (b.coord i) hv
  change ((b.coord i).comp D) v = (b.coord i) (z • v) at h
  rw [hcoord, LinearMap.smul_apply, map_smul] at h
  exact mul_right_cancel₀ hi h

/-- Every eigenvalue of an endomorphism diagonal in a basis is a basis eigenvalue. -/
theorem exists_eigenvalue_eq_basis_value
    {η V : Type*} [AddCommGroup V] [Module ℂ V] (b : Basis η ℂ V)
    (D : Module.End ℂ V) (w : η → ℂ) (hD : ∀ j, D (b j) = w j • b j)
    (v : V) (z : ℂ) (hv : v ≠ 0) (hz : D v = z • v) : ∃ i, w i = z := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (b.repr.map_ne_zero_iff.mpr hv)
  exact ⟨i, eigenvalue_eq_of_basis_coefficient b D w hD v z hz i hi⟩

set_option backward.isDefEq.respectTransparency false in
/-- A bound on the integral phase weights of a basis bounds every
eigenvalue of the imaginary differential of the rotation.

Blueprint: unitary_shimura.exterior_tensor_rotation_level
-/
theorem rotationSpectralNormBound_of_exponential_basis
    {η V : Type*} [Fintype η] [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ Γ V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → Γ) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h₀ : γ 0 = 1)
    (b : Basis η ℂ V) (m : η → ℤ)
    (ha : ∀ t i, ρ (γ t) (b i) = Complex.exp ((m i : ℂ) * Complex.I * (t : ℂ)) • b i)
    (c : ℝ) (hm : ∀ i, ‖(m i : ℂ)‖ ≤ c) :
    ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator γ h₀)).HasEigenvalue z → ‖z‖ ≤ c := by
  classical
  intro z hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_basis_value b _ (fun i ↦ -(m i : ℂ))
    (imaginaryDifferential_apply_of_exponential_basis hV ρ hρ γ hs h₀ b m ha)
    v z hv.2 hv.apply_eq_smul
  rw [← hi, norm_neg]
  exact hm i

set_option backward.isDefEq.respectTransparency false in
/-- The imaginary differential of the exterior tensor action in two
degrees is diagonal in the tensor basis formed from rotation eigenvectors.

Blueprint: unitary_shimura.exterior_tensor_rotation_level
-/
theorem imaginaryDifferential_matrixExteriorTensorOfDegrees_apply_basis
    (R S : Γ →* Matrix ι ι ℂ) (j k : ℕ)
    (hV : Module.Finite ℂ (W[j] ⊗[ℂ] W[k]))
    (hρ : IsSmoothFiniteRepresentation (I := I) hV (matrixExteriorTensorOfDegrees R S j k))
    (γ : ℝ → Γ) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h₀ : γ 0 = 1)
    (e f : Basis ι ℂ (ι → ℂ)) (m n : ι → ℤ)
    (he : ∀ t i, (R (γ t)).toLin' (e i) =
      Complex.exp ((m i : ℂ) * Complex.I * (t : ℂ)) • e i)
    (hf : ∀ t i, (S (γ t)).toLin' (f i) =
      Complex.exp ((n i : ℂ) * Complex.I * (t : ℂ)) • f i)
    (u : powersetCard ι j × powersetCard ι k) :
    let b := Basis.tensorProduct (e.exteriorPower j) (f.exteriorPower k)
    let d : ℤ := (∑ a, m (powersetCard.ofFinEmbEquiv.symm u.1 a)) +
      ∑ a, n (powersetCard.ofFinEmbEquiv.symm u.2 a)
    imaginaryFiniteRepresentationDifferential hV _ hρ (rootCompactGenerator γ h₀) (b u) =
      -(d : ℂ) • b u := by
  intro b d
  let w (x : powersetCard ι j × powersetCard ι k) : ℤ :=
    (∑ a, m (powersetCard.ofFinEmbEquiv.symm x.1 a)) +
      ∑ a, n (powersetCard.ofFinEmbEquiv.symm x.2 a)
  exact imaginaryDifferential_apply_of_exponential_basis hV _ hρ γ hs h₀ b w
    (fun t x ↦ exteriorTensorOfDegrees_eigenbasis_of_diagonal_curves j k e f _ _ m n t (he t) (hf t) x) u

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- If each exterior weight in either factor has absolute value at most one,
the tensor product has level at most two.

Blueprint: unitary_shimura.exterior_tensor_rotation_level
-/
theorem hasRepresentationLevelAtMost_matrixExteriorTensorProduct_of_weights
    (r s : Γ →* Matrix ι ι ℂ) (j : ℕ) (hV : Module.Finite ℂ V[j])
    (hρ : IsSmoothFiniteRepresentation (K := Γ) (W := V[j]) (I := I) hV
      (matrixExteriorTensorProductRepresentation r s j))
    (γ : α → ℝ → Γ) (hs : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
    (h0 : ∀ a, γ a 0 = 1)
    (hr : ∀ a, ∃ (e : Basis ι ℂ (ι → ℂ)) (m : ι → ℤ),
      (∀ t i, (r (γ a t)).toLin' (e i) =
        Complex.exp ((m i : ℂ) * Complex.I * (t : ℂ)) • e i) ∧
      ∀ S : powersetCard ι j,
        let w := ∑ i, m (powersetCard.ofFinEmbEquiv.symm S i)
        (-1 : ℤ) ≤ w ∧ w ≤ 1)
    (hs' : ∀ a, ∃ (e : Basis ι ℂ (ι → ℂ)) (m : ι → ℤ),
      (∀ t i, (s (γ a t)).toLin' (e i) =
        Complex.exp ((m i : ℂ) * Complex.I * (t : ℂ)) • e i) ∧
      ∀ S : powersetCard ι j,
        let w := ∑ i, m (powersetCard.ofFinEmbEquiv.symm S i)
        (-1 : ℤ) ≤ w ∧ w ≤ 1) :
    HasRepresentationLevelAtMost (K := Γ) (V := V[j]) (I := I) hV
      (matrixExteriorTensorProductRepresentation r s j) hρ
      (fun a ↦ rootCompactGenerator (I := I) (γ a) (h0 a)) 2 := by
  refine ⟨by norm_num, fun a z hz ↦ ?_⟩
  obtain ⟨e, m, he, hbound⟩ := hr a
  obtain ⟨f, m', hf, hbound'⟩ := hs' a
  let b := Basis.tensorProduct (e.exteriorPower j) (f.exteriorPower j)
  let w (s : powersetCard ι j × powersetCard ι j) : ℤ :=
    (∑ i, m (powersetCard.ofFinEmbEquiv.symm s.1 i)) +
      ∑ i, m' (powersetCard.ofFinEmbEquiv.symm s.2 i)
  refine rotationSpectralNormBound_of_exponential_basis hV _ hρ (γ a) (hs a) (h0 a) b w
    (fun t s ↦ exteriorTensorProduct_eigenbasis_of_diagonal_curves
      j e f _ _ m m' t (he t) (hf t) s) 2 (fun s ↦ ?_) z hz
  rw [Complex.norm_intCast, abs_le]
  obtain ⟨h₁, h₂⟩ := hbound s.1
  obtain ⟨h₃, h₄⟩ := hbound' s.2
  change (-2 : ℝ) ≤ (w s : ℝ) ∧ (w s : ℝ) ≤ 2
  have hw : (-2 : ℤ) ≤ w s ∧ w s ≤ 2 := by dsimp only [w]; omega
  exact_mod_cast hw

/-- If each exterior weight on a smooth rotation has absolute value at most
one, the exterior tensor square has level at most two.

Blueprint: unitary_shimura.exterior_tensor_rotation_level
-/
theorem hasRepresentationLevelAtMost_matrixExteriorTensor_of_weights
    (r : Γ →* Matrix ι ι ℂ) (j : ℕ) (hV : Module.Finite ℂ V[j])
    (hρ : IsSmoothFiniteRepresentation (K := Γ) (W := V[j]) (I := I) hV
      (matrixExteriorTensorRepresentation r j))
    (γ : α → ℝ → Γ) (hs : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
    (h0 : ∀ a, γ a 0 = 1)
    (hweight : ∀ a, ∃ (e : Basis ι ℂ (ι → ℂ)) (m : ι → ℤ),
      (∀ t i, (r (γ a t)).toLin' (e i) =
        Complex.exp ((m i : ℂ) * Complex.I * (t : ℂ)) • e i) ∧
      ∀ S : powersetCard ι j,
        let w := ∑ i, m (powersetCard.ofFinEmbEquiv.symm S i)
        (-1 : ℤ) ≤ w ∧ w ≤ 1) :
    HasRepresentationLevelAtMost (K := Γ) (V := V[j]) (I := I) hV
      (matrixExteriorTensorRepresentation r j) hρ
      (fun a ↦ rootCompactGenerator (I := I) (γ a) (h0 a)) 2 :=
  hasRepresentationLevelAtMost_matrixExteriorTensorProduct_of_weights r r j hV hρ γ hs h0
    hweight hweight

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- A pullback of an exterior tensor square has level at most two along smooth rotations
whose defining representation has one weight \(1\), one weight \(-1\),
and weight zero on the other basis lines.

Blueprint: unitary_shimura.exterior_tensor_rotation_level
-/
theorem hasRepresentationLevelAtMost_exteriorTensor_comp_of_single_plane
    (r : Γ →* SO) (j : ℕ) (hV : Module.Finite ℂ V[j])
    (hρ : IsSmoothFiniteRepresentation (K := Γ) (W := V[j]) (I := I) hV
      ((compactExteriorTensorRepresentation (ι := ι) j).comp r))
    (γ : α → ℝ → Γ) (hs : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
    (h0 : ∀ a, γ a 0 = 1)
    (hplane : ∀ a, ∃ (e : Basis ι ℂ (ι → ℂ)) (p q : ι), p ≠ q ∧
      ∀ t i, ((r (γ a t)).val.map (algebraMap ℝ ℂ)).toLin' (e i) =
        Complex.exp ((((if i = p then (1 : ℤ) else 0) -
          (if i = q then 1 else 0) : ℤ) : ℂ) * Complex.I * (t : ℂ)) • e i) :
    HasRepresentationLevelAtMost (K := Γ) (V := V[j]) (I := I) hV
      ((compactExteriorTensorRepresentation (ι := ι) j).comp r) hρ
      (fun a ↦ rootCompactGenerator (I := I) (γ a) (h0 a)) 2 := by
  let f : Γ →* Matrix ι ι ℂ := (algebraMap ℝ ℂ).mapMatrix.toMonoidHom.comp
    ((Matrix.specialOrthogonalGroup ι ℝ).subtype.comp r)
  have hEq : matrixExteriorTensorRepresentation f j =
      (compactExteriorTensorRepresentation (ι := ι) j).comp r := by
    ext g : 1
    rfl
  have hsm : IsSmoothFiniteRepresentation (K := Γ) (W := V[j]) (I := I) hV
      (matrixExteriorTensorRepresentation f j) := hEq.symm ▸ hρ
  have h := hasRepresentationLevelAtMost_matrixExteriorTensor_of_weights (I := I)
    f j hV hsm γ hs h0 (fun a ↦ by
      obtain ⟨e, p, q, _, he⟩ := hplane a
      refine ⟨e, (fun i ↦ (if i = p then 1 else 0) - (if i = q then 1 else 0)), he, ?_⟩
      exact subset_planeWeight_bounds p q)
  cases hEq
  exact h

end Pullback

variable [TopologicalSpace (Matrix.specialOrthogonalGroup ι ℝ)]
  [ChartedSpace H (Matrix.specialOrthogonalGroup ι ℝ)]

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- An exterior tensor square has level at most two along smooth rotations
whose defining representation has one weight \(1\), one weight \(-1\),
and weight zero on the other basis lines.

Blueprint: unitary_shimura.exterior_tensor_rotation_level
-/
theorem hasRepresentationLevelAtMost_exteriorTensor_of_single_plane
    (j : ℕ) (hV : Module.Finite ℂ V[j])
    (hρ : IsSmoothFiniteRepresentation (K := SO) (W := V[j]) (I := I) hV
      (compactExteriorTensorRepresentation (ι := ι) j))
    (γ : α → ℝ → SO) (hs : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
    (h0 : ∀ a, γ a 0 = 1)
    (hplane : ∀ a, ∃ (e : Basis ι ℂ (ι → ℂ)) (p q : ι), p ≠ q ∧
      ∀ t i, ((γ a t).val.map (algebraMap ℝ ℂ)).toLin' (e i) =
        Complex.exp ((((if i = p then (1 : ℤ) else 0) -
          (if i = q then 1 else 0) : ℤ) : ℂ) * Complex.I * (t : ℂ)) • e i) :
    HasRepresentationLevelAtMost (K := SO) (V := V[j]) (I := I) hV
      (compactExteriorTensorRepresentation (ι := ι) j) hρ
      (fun a ↦ rootCompactGenerator (I := I) (γ a) (h0 a)) 2 :=
  hasRepresentationLevelAtMost_exteriorTensor_comp_of_single_plane (I := I)
    (MonoidHom.id SO) j hV hρ γ hs h0 hplane

end Langlands.RealCoveringGroups
