import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCompactPetiteFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalInducingExtensionLabels
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBLeftExteriorEmbedding
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBLeftExteriorConstituents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactSpinClassification

/-!
# Exhaustion of the original genuine petite compact types

Unverified draft; see original-genuine-petite-exhaustion-proof.md.
The original nonzero contravariant Cartan occurrence is retained. Exterior
powers and middle Hodge eigenspaces use the original positive coordinates.
-/

noncomputable section

open Matrix Module Representation RealCoveringGroup LieAlgebra LieAlgebra.Orthogonal LieModule
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator BigOperators MonoidAlgebra

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async true
set_option autoImplicit false

attribute [local instance] LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan
open scoped SpecialOrthogonalCayley

local instance originalExhaustionRealModule (T : Type*) [AddCommGroup T] [Module ℂ T] :
    Module ℝ T := Module.restrictScalars ℝ ℂ T
local instance originalExhaustionScalarTower (T : Type*) [AddCommGroup T] [Module ℂ T] :
    IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ T
local instance originalExhaustionTensorGroup (V W : Type*)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] :
    AddCommGroup (V ⊗[ℂ] W) := TensorProduct.addCommGroup

section ExteriorCoordinates

variable {J T : Type} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

/-- Coordinate relabelling intertwines the actual exterior representations.
No choice of orientation of the relabelling is imposed. -/
def typeBOriginalExteriorCoordinateEquiv (e : J ≃ T) (k : ℕ) :
    Representation.Equiv
      ((compactExteriorPowerRepresentation («ι» := T) k).comp
        (specialOrthogonalReindex e).toMulEquiv.toMonoidHom)
      (compactExteriorPowerRepresentation («ι» := J) k) := by
  let A := LinearEquiv.funCongrLeft ℂ ℂ e
  have hleft : A.symm.toLinearMap.comp A.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact A.symm_apply_apply v
  have hright : A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact A.apply_symm_apply v
  let B : (⋀[ℂ]^k (T → ℂ)) ≃ₗ[ℂ] (⋀[ℂ]^k (J → ℂ)) :=
    { toLinearMap := exteriorPower.map k A.toLinearMap
      invFun := exteriorPower.map k A.symm.toLinearMap
      left_inv := fun v ↦ by
        change (exteriorPower.map k A.symm.toLinearMap).comp
          (exteriorPower.map k A.toLinearMap) v = v
        rw [← exteriorPower.map_comp, hleft, exteriorPower.map_id]
        rfl
      right_inv := fun v ↦ by
        change (exteriorPower.map k A.toLinearMap).comp
          (exteriorPower.map k A.symm.toLinearMap) v = v
        rw [← exteriorPower.map_comp, hright, exteriorPower.map_id]
        rfl }
  refine Representation.Equiv.mk B fun g ↦ ?_
  change (exteriorPower.map k A.toLinearMap).comp
      (exteriorPower.map k
        (((algebraMap ℝ ℂ).mapMatrix
          (specialOrthogonalReindex e g).val).toLin')) =
    (exteriorPower.map k (((algebraMap ℝ ℂ).mapMatrix g.val).toLin')).comp
      (exteriorPower.map k A.toLinearMap)
  rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
  congr 1
  apply LinearMap.ext
  intro v
  funext i
  simp only [LinearMap.comp_apply, Matrix.toLin'_apply, A,
    LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    specialOrthogonalCoordinateReindex_val, Matrix.reindex, Matrix.submatrix,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mulVec, dotProduct,
    Equiv.symm_apply_apply]
  exact (Fintype.sum_equiv e _ _ (fun j ↦ by simp)).symm

/-- The zeroth exterior representation of the actual orthogonal group is trivial. -/
theorem typeBOriginalExterior_degree_zero :
    compactExteriorPowerRepresentation («ι» := J) 0 = 1 := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  apply (exteriorPower.zeroEquiv ℂ (J → ℂ)).injective
  exact LinearMap.congr_fun
    (exteriorPower.zeroEquiv_naturality
      (((algebraMap ℝ ℂ).mapMatrix g.val).toLin')) v

end ExteriorCoordinates

section LeftRows

variable {n : ℕ} {L V : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

local notation "J₀" => Unit ⊕ Fin (n + 1)
local notation "Jₗ" => Fin (n + 2)
local notation "Uₗ" => (Fin 2 ⊕ Fin (Fintype.card Jₗ - 2)) ≃ Jₗ
local notation "Sₗ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jₗ ℝ)
local notation "Iₗ" => 𝓘(ℝ, ↥Sₗ)

local instance originalExhaustionPositiveCoordinateOrder : LinearOrder J₀ :=
  inferInstanceAs (LinearOrder (Unit ⊕ₗ Fin (n + 1)))

local instance originalExhaustionHodgeAddCommGroup
    (k : ℕ) (hk : 2 * k = Fintype.card J₀) (u : ℂ) :
    AddCommGroup ↥(compactMiddleExteriorEigenspace («J» := J₀) k hk u).toSubmodule :=
  Submodule.addCommGroup _

/-- A positive exterior degree in the original left coordinates: the full
exterior representation below middle degree, or a middle Hodge eigenspace. -/
def HasTypeBOriginalNontrivialLeftExteriorRow
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J₀ ℝ) L)
    (ρ : Representation ℂ L V) : Prop :=
  ∃ k : ℕ, 0 < k ∧
    ((2 * k < Fintype.card J₀ ∧ Nonempty (Representation.Equiv ρ
      ((compactExteriorPowerRepresentation («ι» := J₀) k).comp CL.proj))) ∨
     ∃ (hk : 2 * k = Fintype.card J₀) (u : ℂ), u * u = (-1 : ℂ)^k ∧
       Nonempty (Representation.Equiv ρ
         (((compactMiddleExteriorEigenspace («J» := J₀) k hk u).toRepresentation).comp CL.proj)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- The unit left-plane bound gives an exterior or Hodge row in the original
positive coordinates. The zero degree is excluded when the left action is nontrivial. -/
theorem typeBOriginalLeft_exterior_row_of_unit_bound
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J₀ ℝ) L)
    (hpL : IsCoveringMap (CL.proj : L → _))
    (ρ : Representation ℂ L V) [IsIrreducible ρ]
    (hz : ρ CL.z = 1) (hnontrivial : ρ ≠ 1) (e : Uₗ) :
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI := typeACoveredCompactChartedSpace CL' hpL'
    letI := typeACoveredCompactLieGroup CL' hpL'
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ),
      HasRepresentationLevelAtMost (I := Iₗ) inferInstance ρ hρ
        (fun _ : Unit ↦ rootCompactGenerator (I := Iₗ)
          (typeACoveredCompactPlaneRotation CL' hpL' e)
          (typeACoveredCompactPlaneRotation_zero CL' hpL' e)) 1 →
      HasTypeBOriginalNontrivialLeftExteriorRow CL ρ := by
  intro CL' hpL'
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  intro hρ hlevel
  obtain ⟨σ, hiσ, hres, k, hk, f, hf, _⟩ :=
    exists_typeBLeftFactor_exteriorEmbedding (n := n + 1) CL' hpL' inferInstance
      ρ hz e 1 (by omega) hρ (by simpa using hlevel)
  have hpositive : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst k
    apply hnontrivial
    have hσ : σ = 1 := by
      apply MonoidHom.ext
      intro g
      apply LinearMap.ext
      intro v
      apply hf
      have hfv := f.isIntertwining σ (compactExteriorPowerRepresentation («ι» := Jₗ) 0) g v
      simpa only [typeBOriginalExterior_degree_zero, MonoidHom.one_apply,
        Module.End.one_apply] using hfv
    rw [← hres, hσ]
    rfl
  let c := specialOrthogonalReindex (typeBPositiveCoordinateEquiv n)
  let σ₀ := σ.comp c.toMulEquiv.toMonoidHom
  letI : IsIrreducible σ₀ :=
    (irreducible_comp_surjective_iff c.toMulEquiv.toMonoidHom c.surjective σ).mpr hiσ
  have hres₀ : σ₀.comp CL.proj = ρ := hres
  let T := typeBOriginalExteriorCoordinateEquiv (typeBPositiveCoordinateEquiv n) k
  let f₀ : IntertwiningMap σ₀ (compactExteriorPowerRepresentation («ι» := J₀) k) :=
    T.toIntertwiningMap.comp
      (⟨f.toLinearMap, fun g ↦ f.isIntertwining' (c g)⟩ :
        IntertwiningMap σ₀
          ((compactExteriorPowerRepresentation («ι» := Jₗ) k).comp c.toMulEquiv.toMonoidHom))
  have hf₀ : Function.Injective f₀ := T.injective.comp hf
  have hk₀ : 2 * k ≤ Fintype.card J₀ := by
    simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin]
    omega
  have pullback {Y : Type} [AddCommMonoid Y] [Module ℂ Y]
      {ψ : Representation ℂ (Matrix.specialOrthogonalGroup J₀ ℝ) Y}
      (a : Representation.Equiv σ₀ ψ) :
      Nonempty (Representation.Equiv ρ (ψ.comp CL.proj)) := by
    rw [← hres₀]
    exact ⟨Representation.Equiv.mk a.toLinearEquiv
      (fun g ↦ a.toIntertwiningMap.isIntertwining' (CL.proj g))⟩
  refine ⟨k, hpositive, ?_⟩
  rcases orthogonalExteriorEmbedding_eq_row k hk₀ σ₀ f₀ hf₀ with
    ⟨hsmall, ⟨a⟩⟩ | ⟨hmiddle, u, hu, ⟨a⟩⟩
  · exact Or.inl ⟨hsmall, pullback a⟩
  · exact Or.inr ⟨hmiddle, u, hu, pullback a⟩

/-- For even right dimension the original positive dimension is odd, so every
nontrivial left row has an ordinary exterior degree in the stated range. -/
theorem typeBOriginalLeft_exterior_row_even_right
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J₀ ℝ) L)
    (ρ : Representation ℂ L V) (he : Even (n + 1))
    (h : HasTypeBOriginalNontrivialLeftExteriorRow CL ρ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (n + 1) / 2 ∧ Nonempty (Representation.Equiv ρ
      ((compactExteriorPowerRepresentation («ι» := J₀) k).comp CL.proj)) := by
  obtain ⟨r, hr⟩ := he
  obtain ⟨k, hk, hrow⟩ := h
  rcases hrow with ⟨hsmall, a⟩ | ⟨hmiddle, u, hu, a⟩
  · have hc : Fintype.card J₀ = n + 2 := by simp; omega
    exact ⟨k, hk, by rw [hc] at hsmall; omega, a⟩
  · simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin] at hmiddle
    omega

/-- For odd right dimension the original left row is an ordinary exterior
degree in the stated range or a Hodge constituent in the unique middle degree. -/
theorem typeBOriginalLeft_exterior_row_odd_right
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J₀ ℝ) L)
    (ρ : Representation ℂ L V) (ho : Odd (n + 1))
    (h : HasTypeBOriginalNontrivialLeftExteriorRow CL ρ) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ n / 2 ∧ Nonempty (Representation.Equiv ρ
      ((compactExteriorPowerRepresentation («ι» := J₀) k).comp CL.proj))) ∨
    ∃ (hk : 2 * ((n + 2) / 2) = Fintype.card J₀) (u : ℂ),
      u * u = (-1 : ℂ)^((n + 2) / 2) ∧ Nonempty (Representation.Equiv ρ
        (((compactMiddleExteriorEigenspace («J» := J₀) ((n + 2) / 2) hk u).toRepresentation).comp
          CL.proj)) := by
  obtain ⟨r, hr⟩ := ho
  obtain ⟨k, hk, hrow⟩ := h
  have hc : Fintype.card J₀ = n + 2 := by simp; omega
  rcases hrow with ⟨hsmall, a⟩ | ⟨hmiddle, u, hu, a⟩
  · exact Or.inl ⟨k, hk, by rw [hc] at hsmall; omega, a⟩
  · have hdegree : k = (n + 2) / 2 := by rw [hc] at hmiddle; omega
    subst k
    exact Or.inr ⟨hmiddle, u, hu, a⟩

end LeftRows

section CartanQuotient

variable {L R H Γ V W Z : Type*} [Group L] [Group R] [Group H] [Group Γ]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z]

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero original Cartan quotient of a tensor with trivial left action
gives a nonzero right Cartan quotient with the same specified inducing action. -/
theorem typeBOriginalTrivialLeft_nonzero_rightCartan_quotient
    (i : H →* L × R) (r : H →* Γ) (hr : Function.Surjective r)
    (j : Γ →* R) (hproj : ∀ h, (i h).2 = j (r h))
    (ρ : Representation ℂ L V) (hρ : ρ = 1) (σ : Representation ℂ R W)
    (δR : Representation ℂ Γ Z)
    (f : IntertwiningMap
      ((Representation.tprod (ρ.comp (MonoidHom.fst L R))
        (σ.comp (MonoidHom.snd L R))).comp i) (δR.comp r)) (hf : f ≠ 0) :
    ∃ g : IntertwiningMap (σ.comp j) δR, g ≠ 0 := by
  have hex : ∃ v : V, ∃ w : W, f (v ⊗ₜ[ℂ] w) ≠ 0 := by
    by_contra! h
    apply hf
    apply IntertwiningMap.ext
    apply TensorProduct.ext'
    intro v w
    exact h v w
  obtain ⟨v, w, hvw⟩ := hex
  let F : W →ₗ[ℂ] Z := f.toLinearMap.comp (TensorProduct.mk ℂ V W v)
  have hF (a : Γ) (x : W) : F (σ (j a) x) = δR a (F x) := by
    obtain ⟨b, rfl⟩ := hr a
    have h := f.isIntertwining _ _ b (v ⊗ₜ[ℂ] x)
    change f (v ⊗ₜ[ℂ] σ (j (r b)) x) = δR (r b) (f (v ⊗ₜ[ℂ] x))
    simp only [MonoidHom.comp_apply, Representation.tprod_apply,
      TensorProduct.map_tmul, hρ, MonoidHom.one_apply, Module.End.one_apply] at h
    change f (v ⊗ₜ[ℂ] σ ((i b).2) x) = δR (r b) (f (v ⊗ₜ[ℂ] x)) at h
    rw [hproj b] at h
    exact h
  let g : IntertwiningMap (σ.comp j) δR := ⟨F, fun a ↦ LinearMap.ext (hF a)⟩
  refine ⟨g, fun hg ↦ hvw ?_⟩
  exact congrArg (fun t : IntertwiningMap (σ.comp j) δR ↦ t w) hg

end CartanQuotient

section TrivialLeft

variable {L R V W : Type*} [Group L] [Group R]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- An irreducible trivial action is equivalent to the usual one-dimensional
trivial representation. -/
theorem typeBOriginalTrivialLeft_equiv_scalar
    (ρ : Representation ℂ L V) [IsIrreducible ρ] (hρ : ρ = 1) :
    Nonempty (Representation.Equiv ρ (Representation.trivial ℂ L ℂ)) := by
  letI : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[L] _
  letI : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let f : IntertwiningMap (Representation.trivial ℂ L ℂ) ρ :=
    ⟨LinearMap.toSpanSingleton ℂ V v, fun g ↦ by
      ext a
      simp [hρ, Representation.trivial]⟩
  have hf : f ≠ 0 := by
    intro h
    apply hv
    simpa [f] using congrArg (fun t : IntertwiningMap
      (Representation.trivial ℂ L ℂ) ρ ↦ t 1) h
  have hinj : Function.Injective f := by
    intro a b hab
    have hzero : (a - b) • v = 0 := by
      change a • v = b • v at hab
      rw [sub_smul, hab, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hv)
  exact ⟨(f.ofBijective ⟨hinj, (IsIrreducible.surjective_or_eq_zero f).resolve_right hf⟩).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Removing the one-dimensional trivial left factor gives an equivalence
of representations of the entire compact product. -/
theorem typeBOriginalTrivialLeft_tensor_equiv
    (ρ : Representation ℂ L V) [IsIrreducible ρ] (hρ : ρ = 1)
    (σ : Representation ℂ R W) :
    Nonempty (Representation.Equiv
      (Representation.tprod (ρ.comp (MonoidHom.fst L R))
        (σ.comp (MonoidHom.snd L R))) (σ.comp (MonoidHom.snd L R))) := by
  obtain ⟨a⟩ := typeBOriginalTrivialLeft_equiv_scalar ρ hρ
  let A := TensorProduct.congr a.toLinearEquiv (LinearEquiv.refl ℂ W)
  let b : Representation.Equiv
      (Representation.tprod (ρ.comp (MonoidHom.fst L R))
        (σ.comp (MonoidHom.snd L R)))
      (Representation.tprod (Representation.trivial ℂ (L × R) ℂ)
        (σ.comp (MonoidHom.snd L R))) :=
    Representation.Equiv.mk A fun g ↦ by
      apply TensorProduct.ext'
      intro v w
      have h := a.toIntertwiningMap.isIntertwining _ _ g.1 v
      simpa [A, Representation.tprod_apply, TensorProduct.map_tmul,
        TensorProduct.congr_tmul, Representation.trivial] using
        congrArg (fun z ↦ z ⊗ₜ[ℂ] σ g.2 w) h
  exact ⟨b.trans (Representation.TensorProduct.lid ℂ (σ.comp (MonoidHom.snd L R)))⟩

end TrivialLeft

section RightSpinRows

variable {n : ℕ} {R W : Type*} [Group R]
  [AddCommGroup W] [Module ℂ W]

local notation "J" => Fin (n + 1)
local notation "Qᵣ" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
local notation "Q꜀" => QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ ((-1 : ℝ) : ℂ))
local notation "b꜀" => Pi.basisFun ℂ J

private theorem originalExhaustionNegativeComplex_ortho (i j : J) (hij : i ≠ j) :
    Q꜀.IsOrtho (b꜀ i) (b꜀ j) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using negativeComplexCoordinate_ortho i j hij

/-- Equivalence with the explicit spin representation in odd right dimension
and with one of the two explicit half-spin representations in even dimension.
The signs are the volume eigenvalues; their highest-weight labels are supplied
by the separate inducing and multiplicity theorems. -/
def HasTypeBOriginalRightSpinRow (ER : R ≃* spinGroup Qᵣ)
    (σ : Representation ℂ R W) : Prop :=
  (∀ ho : Odd (Fintype.card J), Nonempty (Representation.Equiv σ
    ((typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom.toMonoidHom.comp
      (typeBRightComplexCliffordHom ER)))) ∧
  (∀ he : Even (Fintype.card J), ∃ ε : ℂ, ε * ε = 1 ∧
    Nonempty (Representation.Equiv σ
      ((evenCliffordVolumeAction Q꜀ b꜀ originalExhaustionNegativeComplex_ortho
        (typeBRightEvenCliffordExteriorEquiv («J» := J) he) ε).toMonoidHom.comp
        (typeBRightComplexCliffordHom ER))))

end RightSpinRows

section FactorExhaustion

variable {n : ℕ} {L R H V W Z : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [ConnectedSpace L] [T2Space L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [ConnectedSpace R] [T2Space R]
  [Group H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

local notation "J₀" => Unit ⊕ Fin (n + 1)
local notation "Jₗ" => Fin (n + 2)
local notation "Jᵣ" => Fin (n + 1)
local notation "Uₗ" => (Fin 2 ⊕ Fin (Fintype.card Jₗ - 2)) ≃ Jₗ
local notation "Uᵣ" => (Fin 2 ⊕ Fin (Fintype.card Jᵣ - 2)) ≃ Jᵣ
local notation "Sₗ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jₗ ℝ)
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jᵣ ℝ)
local notation "Iₗ" => 𝓘(ℝ, ↥Sₗ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)
local notation "Ds" => (diagonalSignsToSpecialOrthogonal («ι» := Jᵣ)).range

variable [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The actual factor dichotomy exhausts the exterior-spin and trivial-left
rows. In the trivial-left case the two-row restriction is over the prescribed
canonical half-level extension of the original inducing representation. -/
theorem typeBOriginalCompactFactor_exhaustion
    (hn : 1 ≤ n)
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J₀ ℝ) L)
    (hpL : IsCoveringMap (CL.proj : L → _))
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup Jᵣ ℝ) R)
    (hpR : IsCoveringMap (CR.proj : R → _))
    (ER : R ≃ₜ* spinGroup
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
    (hzER : (ER CR.z : CliffordAlgebra
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
    (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
        (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER r) : Module.End ℝ (Fin (n + 1) → ℝ)))
    (i : H →* L × R) (qR : H →* CR.preimage Ds) (hqR : Function.Surjective qR)
    (hqRval : ∀ h, (i h).2 = (qR h : R))
    (δR : Representation ℂ (CR.preimage Ds) Z) [IsIrreducible δR]
    (hgδR : (preimageCover CR Ds).IsGenuine δR)
    (μ₀ : Representation ℂ R Z) (hμres : μ₀.comp (CR.preimage Ds).subtype = δR)
    (hμhalf : HasTypeBRightCompactPlaneLevel CR hpR μ₀ (1 / 2))
    (ρ : Representation ℂ L V) (σ : Representation ℂ R W)
    [IsIrreducible ρ] [IsIrreducible σ]
    (hzρ : ρ CL.z = 1) (hgσ : CR.IsGenuine σ) :
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI := typeACoveredCompactChartedSpace CL' hpL'
    letI := typeACoveredCompactLieGroup CL' hpL'
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ)
      (hσ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ)
      (eL : Uₗ),
      HasRepresentationLevelAtMost (I := Iₗ) inferInstance ρ hρ
        (fun _ : Unit ↦ rootCompactGenerator (I := Iₗ)
          (typeACoveredCompactPlaneRotation CL' hpL' eL)
          (typeACoveredCompactPlaneRotation_zero CL' hpL' eL)) 1 →
      ((ρ = 1 ∧ HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
        (fun eR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation CR hpR eR)
          (typeACoveredCompactPlaneRotation_zero CR hpR eR)) (3 / 2)) ∨
       HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
        (fun eR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation CR hpR eR)
          (typeACoveredCompactPlaneRotation_zero CR hpR eR)) (1 / 2)) →
      ∀ (f : IntertwiningMap
        ((Representation.tprod (ρ.comp (MonoidHom.fst L R))
          (σ.comp (MonoidHom.snd L R))).comp i) (δR.comp qR)), f ≠ 0 →
      (ρ = 1 ∧ Nonempty (Representation.Equiv ρ (Representation.trivial ℂ L ℂ)) ∧
        ∃ k : ℕ, k ≤ (n + 1) / 2 ∧
          HasTypeBRightCompactTwoRowRestriction CR μ₀ k σ) ∨
      (ρ ≠ 1 ∧ HasTypeBOriginalNontrivialLeftExteriorRow CL ρ ∧
        HasTypeBOriginalRightSpinRow ER.toMulEquiv σ) := by
  intro CL' hpL'
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  intro hρ hσ eL hleft hdich f hf
  by_cases htrivial : ρ = 1
  · have hright : HasTypeBRightCompactPlaneLevel CR hpR σ (3 / 2) := by
      rcases hdich with ⟨_, hb⟩ | hb
      · exact ⟨hσ, hb⟩
      · exact ⟨hσ, hb.mono (by norm_num)⟩
    obtain ⟨fR, hfR⟩ := typeBOriginalTrivialLeft_nonzero_rightCartan_quotient
      i qR hqR (CR.preimage Ds).subtype hqRval ρ htrivial σ δR f hf
    letI : IsKilling ℝ (LieAlgebra.SpecialLinear.sl Jᵣ ℝ) := isKilling_typeASpecialLinear
    let Dₐ : LieAlgebra.SpecialLinear.sl Jᵣ ℝ ≃ₗ⁅ℝ⁆
        LieAlgebra.SpecialLinear.sl Jᵣ ℝ := LieEquiv.refl
    obtain ⟨μ, hres, hgμ, hiμ, hhalf, k, hk, hrow⟩ :=
      exists_typeBRightCompactTwoRow_of_cartan_quotient CR hpR ER hzER hxER Dₐ hn σ
        ⟨hgσ, inferInstance, hright⟩ δR hgδR fR hfR
    obtain ⟨hsμ, hbμ⟩ := hhalf
    obtain ⟨hs₀, hb₀⟩ := hμhalf
    have hμ : μ = μ₀ := eq_typeBCompact_of_half_level_cartan CR hpR inferInstance
      μ μ₀ hsμ hs₀ hbμ hb₀ (hres.trans hμres.symm)
    rw [hμ] at hrow
    exact Or.inl ⟨htrivial, typeBOriginalTrivialLeft_equiv_scalar ρ htrivial, k, hk, hrow⟩
  · have hhalf : HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
        (fun eR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation CR hpR eR)
          (typeACoveredCompactPlaneRotation_zero CR hpR eR)) (1 / 2) := by
      rcases hdich with ⟨hzero, _⟩ | hb
      · exact (htrivial hzero).elim
      · exact hb
    refine Or.inr ⟨htrivial,
      typeBOriginalLeft_exterior_row_of_unit_bound CL hpL ρ hzρ htrivial eL hρ hleft, ?_⟩
    exact ⟨fun ho ↦ typeBRightCompact_genuine_half_level_equiv_spin
        CR hpR ER hzER hxER ho σ hgσ hσ hhalf,
      fun he ↦ typeBRightCompact_genuine_half_level_equiv_halfSpin
        CR hpR ER hzER hxER he σ hgσ hσ hhalf⟩

end FactorExhaustion

section OriginalExhaustion

variable {n : ℕ} {L R K Z H G E X EK HK : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L] [ConnectedSpace L] [T2Space L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R] [ConnectedSpace R] [T2Space R]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z] [Group H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {IG : ModelWithCorners ℝ E X}
  [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K] [CompactSpace K]

local notation "J₀" => Unit ⊕ Fin (n + 1)
local notation "Jₗ" => Fin (n + 2)
local notation "Jᵣ" => Fin (n + 1)
local notation "Uₗ" => (Fin 2 ⊕ Fin (Fintype.card Jₗ - 2)) ≃ Jₗ
local notation "Uᵣ" => (Fin 2 ⊕ Fin (Fintype.card Jᵣ - 2)) ≃ Jᵣ
local notation "Sₗ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jₗ ℝ)
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jᵣ ℝ)
local notation "Iₗ" => 𝓘(ℝ, ↥Sₗ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)
local notation "𝔤" => GroupLieAlgebra IG G
local notation "M₀" => Matrix (J₀ ⊕ Jᵣ) (J₀ ⊕ Jᵣ) ℝ

local instance originalExhaustionRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance originalExhaustionTangentFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ E)
local instance (priority := 2000) originalExhaustionMatrixTopology : TopologicalSpace M₀ :=
  let N : NormedAddCommGroup M₀ := inferInstance
  N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance originalExhaustionMatrixComplete : CompleteSpace M₀ :=
  FiniteDimensional.complete ℝ _

variable
  [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
/-- Exhaustion for the original compact representation and original normalized
root rotations, with its specified nonzero original Cartan occurrence.
The Cartan projection and canonical extension are those constructed by
the original Cartan and inducing theorems.

-/
theorem exists_typeBOriginalGenuinePetite_exhaustion_of_normalized_roots
    (hn : 1 ≤ n) [IsKilling ℝ 𝔤] [IsKilling ℝ (typeB Jᵣ ℝ)]
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J₀ ℝ) L)
    (hpL : IsCoveringMap (CL.proj : L → Matrix.specialOrthogonalGroup J₀ ℝ))
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup Jᵣ ℝ) R)
    (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup Jᵣ ℝ))
    (ER : R ≃ₜ* spinGroup
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
    (hzER : (ER CR.z : CliffordAlgebra
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
    (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
        (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER r) : Module.End ℝ (Fin (n + 1) → ℝ)))
    (e : L × R ≃ₜ* K) (τ : FDRep ℂ K) [IsIrreducible τ.ρ]
    (hτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ.ρ)
    (q : H →* K) (hq : Function.Injective q) (m : H) (hm : q m = e (CL.z, 1))
    (δ : Representation ℂ H Z) (hδ : ¬ Module.End.HasEigenvalue (δ m) (-1))
    (f : IntertwiningMap (τ.ρ.comp q) δ) (hf : f ≠ 0)
    (w : K) (hw : e (CL.z, CR.z) = w) (hg : τ.ρ w = -1)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ X : a, mulAutDifferential θ hθ hθi (X : 𝔤) = -(X : 𝔤))
    (D₀ : 𝔤 ≃ₗ⁅ℝ⁆ so' J₀ Jᵣ ℝ)
    (hDθ : ∀ X, (D₀ (mulAutDifferential θ hθ hθi X) : M₀) = -(D₀ X : M₀)ᵀ)
    (x : a ≃ₗ[ℝ] (Jᵣ → ℝ))
    (hx : ∀ X : a, (D₀ (X : 𝔤) : M₀) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))
        (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))ᵀ 0)
    (u : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB Jᵣ ℝ)).root)
    (hu : ∀ (α : a.root) (X : a), α.1 X = (u α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (f₀ : G →* M₀ˣ) (hf₀ : ContMDiff IG 𝓘(ℝ, M₀) ∞ f₀)
    (hdf₀ : ∀ X, matrixGroupLieDifferential f₀ hf₀ X = (D₀ X : M₀))
    (j : K →* G)
    (hblock : ∀ k, (f₀ (j (e k)) : M₀) =
      orthogonalProductBlockMatrix (CL.proj k.1, CR.proj k.2))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (γ : a.root → ℝ → K)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a j θ hθ hθi α (φ α))
    (hγ : ∀ α, IsNormalizedRootRotation (IG := IG) (IK := IK) j (φ α) (γ α))
    (hlevel : HasRepresentationLevelAtMost (I := IK) inferInstance τ.ρ hτ
      (fun α ↦ rootCompactGenerator (γ α) (hγ α).2.1) 2)
    (qR : H →* CR.preimage (diagonalSignsToSpecialOrthogonal («ι» := Jᵣ)).range)
    (hqR : Function.Surjective qR)
    (hqRval : ∀ h, (e.symm (q h)).2 = (qR h : R))
    (δR : Representation ℂ
      (CR.preimage (diagonalSignsToSpecialOrthogonal («ι» := Jᵣ)).range) Z)
    [IsIrreducible δR]
    (hgδR : (preimageCover CR (diagonalSignsToSpecialOrthogonal («ι» := Jᵣ)).range).IsGenuine δR)
    (hδR : δR.comp qR = δ)
    (μ₀ : Representation ℂ R Z)
    (hμres : μ₀.comp (CR.preimage (diagonalSignsToSpecialOrthogonal («ι» := Jᵣ)).range).subtype = δR)
    (hμhalf : HasTypeBRightCompactPlaneLevel CR hpR μ₀ (1 / 2)) :
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI := typeACoveredCompactChartedSpace CL' hpL'
    letI := typeACoveredCompactLieGroup CL' hpL'
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∃ (ρ : FDRep ℂ L) (σ : FDRep ℂ R), IsIrreducible ρ.ρ ∧ IsIrreducible σ.ρ ∧
      ∃ (hρ : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ.ρ)
        (hσ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ.ρ),
        let π := Representation.tprod (ρ.ρ.comp (MonoidHom.fst L R))
          (σ.ρ.comp (MonoidHom.snd L R))
        Nonempty (Representation.Equiv π (τ.ρ.comp e.toMulEquiv.toMonoidHom)) ∧
        ρ.ρ CL.z = 1 ∧ CR.IsGenuine σ.ρ ∧
        ((ρ.ρ = 1 ∧ Nonempty (Representation.Equiv ρ.ρ (Representation.trivial ℂ L ℂ)) ∧
          ∃ k : ℕ, k ≤ (n + 1) / 2 ∧
            HasTypeBRightCompactTwoRowRestriction CR μ₀ k σ.ρ) ∨
         (ρ.ρ ≠ 1 ∧ HasTypeBOriginalNontrivialLeftExteriorRow CL ρ.ρ ∧
           HasTypeBOriginalRightSpinRow ER.toMulEquiv σ.ρ)) ∧
        (ρ.ρ = 1 → Nonempty (Representation.Equiv (τ.ρ.comp e.toMulEquiv.toMonoidHom)
          (σ.ρ.comp (MonoidHom.snd L R)))) := by
  intro CL' hpL'
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  obtain ⟨ρ, σ, hiρ, hiσ, hρ, hσ, ⟨T⟩, hzρ, hgσ, eL, hleft, hdich⟩ :=
    exists_typeBOriginalCompact_petite_factors_of_normalized_roots
      hn CL hpL CR hpR ER hzER hxER e τ hτ q hq m hm δ hδ f hf w hw hg
      a θ hθ hθi hneg D₀ hDθ x hx u hu f₀ hf₀ hdf₀ j hblock φ γ hφ hγ hlevel
  letI : IsIrreducible ρ.ρ := hiρ
  letI : IsIrreducible σ.ρ := hiσ
  let π := Representation.tprod (ρ.ρ.comp (MonoidHom.fst L R))
    (σ.ρ.comp (MonoidHom.snd L R))
  let i := e.symm.toMulEquiv.toMonoidHom.comp q
  let f' := cartanIntertwiner_pullback_compact_equiv e.toMulEquiv τ.ρ π T q δ f
  have hf' : f' ≠ 0 := cartanIntertwiner_pullback_compact_equiv_ne_zero
    e.toMulEquiv τ.ρ π T q δ f hf
  let g : IntertwiningMap (π.comp i) (δR.comp qR) :=
    { toLinearMap := f'.toLinearMap
      isIntertwining' := fun h ↦ by
        apply LinearMap.ext
        intro v
        change f' (π (e.symm (q h)) v) = δR (qR h) (f' v)
        have hleft := f'.isIntertwining _ _ h v
        change f' (π (e.symm (q h)) v) = δ h (f' v) at hleft
        have hright := LinearMap.congr_fun (DFunLike.congr_fun hδR h) (f' v)
        change δR (qR h) (f' v) = δ h (f' v) at hright
        exact hleft.trans hright.symm }
  have hg' : g ≠ 0 := by
    intro hzero
    apply hf'
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    exact congrArg (fun t : IntertwiningMap (π.comp i) (δR.comp qR) ↦ t v) hzero
  have hrows := typeBOriginalCompactFactor_exhaustion hn CL hpL CR hpR ER hzER hxER
    i qR hqR hqRval δR hgδR μ₀ hμres hμhalf ρ.ρ σ.ρ hzρ hgσ hρ hσ eL hleft hdich g hg'
  refine ⟨ρ, σ, hiρ, hiσ, hρ, hσ, ⟨T⟩, hzρ, hgσ, hrows, ?_⟩
  intro hzero
  obtain ⟨a⟩ := typeBOriginalTrivialLeft_tensor_equiv ρ.ρ hzero σ.ρ
  exact ⟨T.symm.trans a⟩

end OriginalExhaustion

section OriginalCartanApplication

open DoubleCoverDifference

variable {n : ℕ} {EG HG EK HK EA HA G E L R : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [ConnectedSpace L] [T2Space L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [ConnectedSpace R] [T2Space R]

local notation "J" => Fin (n + 1)
local notation "T" => Unit ⊕ J
local notation "Mat" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "VL" => Unit ⊕ Fin (Fintype.card J - 2)
local notation "VR" => Fin (Fintype.card J - 2)
local notation "𝔤" => GroupLieAlgebra IG G
local notation "Ds" => (diagonalSignsToSpecialOrthogonal («ι» := J)).range
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)

local instance originalExhaustionApplicationTangentFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ EG)
local instance originalExhaustionApplicationRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance (priority := 2000) originalExhaustionApplicationMatrixTopology : TopologicalSpace Mat :=
  let N : NormedAddCommGroup Mat := inferInstance
  N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

variable (C : AlgebraicDoubleCover G E)
  (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
  (B : Subgroup G)

local notation "A₀" => borelThetaIntersection θ B
local notation "K₀" => cartanFixedSubgroup θ
local notation "M₀" => compactCartanIntersection θ B
local notation "K̃" => C.preimage K₀
local notation "M̃" => C.preimage M₀
local notation "Ñ" => (K̃ ⊓ Subgroup.normalizer (C.preimage A₀ : Set E) : Subgroup E)
local notation "D̃" => (C.preimage A₀).subgroupOf Ñ

variable [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))]
  [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
  [BoundarylessManifold IK (C.preimage (cartanFixedSubgroup θ))]
  [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
  [ConnectedSpace (C.preimage (cartanFixedSubgroup θ))]
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]
  [IsKilling ℝ (GroupLieAlgebra IG G)] [IsKilling ℝ (typeB (Fin (n + 1)) ℝ)]

variable (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]

variable (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ (GroupLieAlgebra IG G))

variable (rot : a.root → ℝ → (C.preimage (cartanFixedSubgroup θ)))

variable (hR : IsNormalizedRootFamily (IG := IG) («IK» := IK) («IA» := IA)
    C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hi a φ rot)

variable (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ) L)
  (hpL : IsCoveringMap (CL.proj : L → _))

variable (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hpR : IsCoveringMap (CR.proj : R → _))

variable (e : L × R ≃ₜ* (C.preimage (cartanFixedSubgroup θ)))

local notation "Pc" => ↥(fiberProduct (G := ↥Ds)
  (doubleCoverPullback (H := ↥Ds) CL
    ((specialOrthogonalFixExtraLine («J» := J)).comp (Ds).subtype))
  (preimageCover CR Ds))

variable (m : (C.preimage (compactCartanIntersection θ B)) ≃*
  ↥(fiberProduct
    (G := ↥(diagonalSignsToSpecialOrthogonal («ι» := Fin (n + 1))).range)
    (doubleCoverPullback
      (H := ↥(diagonalSignsToSpecialOrthogonal («ι» := Fin (n + 1))).range) CL
      ((specialOrthogonalFixExtraLine («J» := Fin (n + 1))).comp
      (diagonalSignsToSpecialOrthogonal («ι» := Fin (n + 1))).range.subtype))
    (preimageCover CR (diagonalSignsToSpecialOrthogonal («ι» := Fin (n + 1))).range)))

variable (hm : ∀ y : C.preimage (compactCartanIntersection θ B),
  ((m y).val.1.val.2, (m y).val.2.val) = e.symm (coveredCartanInclusion hR y))

variable (hmz : m (preimageCover C (compactCartanIntersection θ B)).z =
  typeBSpinCartanDiagonal CL CR)

variable (α₀ : a.root)

variable (hms : m (prescribedRootElements hR α₀) = typeBSpinCartanShort CL CR)


variable [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  (ER : R ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
  (hzER : (ER CR.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
  (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER r) : Module.End ℝ (Fin (n + 1) → ℝ)))


include hR hpL hpR hm hmz hms hzER hxER in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5200000 in
/-- Exhaustion on the literal original compact and Cartan subgroups.
The actual Cartan projection and the canonical inducing extension are
constructed, and the nonzero original contravariant occurrence is preserved.

-/
theorem exists_typeBOriginalGenuinePetite_exhaustion_of_matrix_coordinates
    (hn : 1 ≤ n) (hp : IsCoveringMap (C.proj : E → G))
    (hproj : ContMDiff IK IG ∞ (C.proj.comp (K̃).subtype))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (F : G →* Matˣ) (hF : ContMDiff IG 𝓘(ℝ, Mat) ∞ F)
    (d₀ : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ)
    (hd₀ : ∀ X, matrixGroupLieDifferential F hF X = (d₀ X : Mat))
    (hθd : ∀ X, (d₀ (mulAutDifferential θ hs hi X) : Mat) = -(d₀ X : Mat)ᵀ)
    (x : a ≃ₗ[ℝ] (J → ℝ))
    (hx : ∀ X : a, (d₀ (X : 𝔤) : Mat) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))
        (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))ᵀ 0)
    (u₀ : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J ℝ)).root)
    (hu₀ : ∀ (α : a.root) (X : a), α.1 X = (u₀ α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (c : K₀ →* (Matrix.specialOrthogonalGroup T ℝ × Matrix.specialOrthogonalGroup J ℝ))
    (hblock : ∀ k : K₀, (F k.val : Mat) = orthogonalProductBlockMatrix (c k))
    (he : ∀ k : L × R, c ((preimageCover C K₀).proj (e k)) = (CL.proj k.1, CR.proj k.2))
    (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
    (hgδ : (preimageCover C M₀).IsGenuine δ.ρ)
    (τ : FDRep ℂ K̃) [IsIrreducible τ.ρ]
    (hτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ.ρ)
    (hgτ : (preimageCover C K₀).IsGenuine τ.ρ)
    (hlevel : HasRepresentationLevelAtMost (I := IK) inferInstance τ.ρ hτ
      (compactRootVectors hR) 2)
    (f : IntertwiningMap (τ.ρ.comp (coveredCartanInclusion hR)) δ.ρ) (hf : f ≠ 0) :
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI := typeACoveredCompactChartedSpace CL' hpL'
    letI := typeACoveredCompactLieGroup CL' hpL'
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∃ (δR : Representation ℂ (CR.preimage Ds) δ),
      IsIrreducible δR ∧ (preimageCover CR Ds).IsGenuine δR ∧
      δR.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
      ∃ (μ₀ : Representation ℂ R δ),
        μ₀.comp (CR.preimage Ds).subtype = δR ∧ CR.IsGenuine μ₀ ∧ IsIrreducible μ₀ ∧
        HasTypeBRightCompactPlaneLevel CR hpR μ₀ (1 / 2) ∧
        HasTypeBOriginalRightSpinRow ER.toMulEquiv μ₀ ∧
        ∃ (ρ : FDRep ℂ L) (σ : FDRep ℂ R), IsIrreducible ρ.ρ ∧ IsIrreducible σ.ρ ∧
          ∃ (hρ : IsSmoothFiniteRepresentation
              (I := 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule
                (LieAlgebra.Orthogonal.so (Fin (n + 2)) ℝ)))) inferInstance ρ.ρ)
            (hσ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ.ρ),
            let π := Representation.tprod (ρ.ρ.comp (MonoidHom.fst L R))
              (σ.ρ.comp (MonoidHom.snd L R))
            Nonempty (Representation.Equiv π (τ.ρ.comp e.toMulEquiv.toMonoidHom)) ∧
            ρ.ρ CL.z = 1 ∧ CR.IsGenuine σ.ρ ∧
            ((ρ.ρ = 1 ∧
              Nonempty (Representation.Equiv ρ.ρ (Representation.trivial ℂ L ℂ)) ∧
              ∃ k : ℕ, k ≤ (n + 1) / 2 ∧
                HasTypeBRightCompactTwoRowRestriction CR μ₀ k σ.ρ) ∨
             (ρ.ρ ≠ 1 ∧ HasTypeBOriginalNontrivialLeftExteriorRow CL ρ.ρ ∧
               HasTypeBOriginalRightSpinRow ER.toMulEquiv σ.ρ)) ∧
            (ρ.ρ = 1 → Nonempty (Representation.Equiv (τ.ρ.comp e.toMulEquiv.toMonoidHom)
              (σ.ρ.comp (MonoidHom.snd L R)))) := by
  intro CL' hpL'
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  letI : CompactSpace (L × R) :=
    Function.Surjective.compactSpace e.symm.continuous_toFun e.symm.surjective
  letI : CompactSpace L := Function.Surjective.compactSpace continuous_fst
    (fun l ↦ ⟨(l, (1 : R)), rfl⟩)
  letI : CompactSpace R := Function.Surjective.compactSpace continuous_snd
    (fun r ↦ ⟨((1 : L), r), rfl⟩)
  obtain ⟨Ξ, label, H⟩ := exists_typeBOriginalInducingExtensionLabels_of_matrix_coordinates
    (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
    (hR := hR) (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e)
    (m := m) (hm := hm) (hmz := hmz) (α₀ := α₀) (hms := hms)
    (ER := ER) (hzER := hzER) (hxER := hxER)
    hn hp hproj ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he
  obtain ⟨δR, hiδR, hgδR, μ₀, hs₀, hδR, hμres, hg₀, hi₀, hhalf₀,
    hweight₀, hodd₀, heven₀, hcanonical₀⟩ := H δ hps hgδ
  letI : IsIrreducible δR := hiδR
  let qR := (typeBSpinCartanRight CL CR).comp m.toMonoidHom
  have hqR : Function.Surjective qR :=
    (typeBSpinCartanRight_surjective CL CR).comp m.surjective
  have hqRval (y : M̃) :
      (e.symm (coveredCartanInclusion hR y)).2 = (qR y : R) :=
    (congrArg Prod.snd (hm y)).symm
  have hshort : coveredCartanInclusion hR (prescribedRootElements hR α₀) = e (CL.z, 1) := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    have H := hm (prescribedRootElements hR α₀)
    rw [hms] at H
    exact H.symm
  have hcentral : e (CL.z, CR.z) = (preimageCover C K₀).z := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    have H := hm (preimageCover C M₀).z
    rw [hmz] at H
    exact H
  have hscalar : τ.ρ (preimageCover C K₀).z = -1 := by
    apply LinearMap.ext
    intro v
    exact hgτ v
  have hblock' (k : L × R) :
      (F ((C.proj.comp (K̃).subtype) (e k)) : Mat) =
        orthogonalProductBlockMatrix (CL.proj k.1, CR.proj k.2) := by
    change (F (((preimageCover C K₀).proj (e k)).val) : Mat) = _
    rw [hblock, he]
  have hexhaustion := exists_typeBOriginalGenuinePetite_exhaustion_of_normalized_roots
    hn CL hpL CR hpR ER hzER hxER e τ hτ
    (coveredCartanInclusion hR)
    (fun y z h ↦ Subtype.ext (congrArg (fun k : K̃ ↦ (k : E)) h))
    (prescribedRootElements hR α₀) hshort δ.ρ (hps.2 α₀) f hf
    (preimageCover C K₀).z hcentral hscalar a θ hs hi ha d₀ hθd x hx u₀ hu₀
    F hF hd₀ (C.proj.comp (K̃).subtype) hblock' φ rot
    (fun α ↦ (hR.2.2.2.2.2 α).1)
    (fun α ↦ (hR.2.2.2.2.2 α).2.1)
    hlevel
    qR hqR hqRval δR hgδR hδR μ₀ hμres hhalf₀
  exact ⟨δR, hiδR, hgδR, hδR, μ₀, hμres, hg₀, hi₀, hhalf₀,
    ⟨hodd₀, heven₀⟩, hexhaustion⟩

end OriginalCartanApplication

end Langlands.RealCoveringGroups
