import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalLeftFactorRows
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalInducingDescent
/-! # Exhaustion of the original genuine petite compact types

Unverified draft; see original-genuine-petite-exhaustion-proof.md. The original nonzero
contravariant Cartan occurrence is retained. Exterior powers and middle Hodge eigenspaces use
the original positive coordinates. -/
noncomputable section
open Matrix Module Representation RealCoveringGroup LieAlgebra LieAlgebra.Orthogonal LieModule
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator BigOperators MonoidAlgebra
namespace Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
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
def typeBOriginalExteriorCoordinateEquiv (e : J ≃ T) (k : ℕ) : Representation.Equiv
      ((compactExteriorPowerRepresentation («ι» := T) k).comp
        (specialOrthogonalReindex e).toMulEquiv.toMonoidHom)
      (compactExteriorPowerRepresentation («ι» := J) k) := by
  exact (compactExteriorPower_coordinateReindexEquiv e k).symm
/-- The zeroth exterior representation of the actual orthogonal group is trivial. -/
theorem typeBOriginalExterior_degree_zero :
    compactExteriorPowerRepresentation («ι» := J) 0 = 1 := by
  apply MonoidHom.ext; intro g; apply LinearMap.ext; intro v
  apply (exteriorPower.zeroEquiv ℂ (J → ℂ)).injective
  exact LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality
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
local instance originalExhaustionHodgeAddCommGroup (k : ℕ) (hk : 2 * k = Fintype.card J₀) (u : ℂ) :
    AddCommGroup ↥(compactMiddleExteriorEigenspace («J» := J₀) k hk u).toSubmodule :=
  Submodule.addCommGroup _
/-- A positive exterior degree in the original left coordinates: the full
exterior representation below middle degree, or a middle Hodge eigenspace. -/
def HasTypeBOriginalNontrivialLeftExteriorRow
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J₀ ℝ) L)
    (ρ : Representation ℂ L V) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ((2 * k < Fintype.card J₀ ∧ Nonempty (Representation.Equiv ρ
      ((compactExteriorPowerRepresentation («ι» := J₀) k).comp CL.proj))) ∨
     ∃ (hk : 2 * k = Fintype.card J₀) (u : ℂ), u * u = (-1 : ℂ)^k ∧ Nonempty (Representation.Equiv ρ
         (((compactMiddleExteriorEigenspace («J» := J₀) k hk u).toRepresentation).comp CL.proj)))
/-- The unit left-plane bound gives an exterior or Hodge row in the original
positive coordinates. The zero degree is excluded when the left action is nontrivial. -/
theorem typeBOriginalLeft_exterior_row_of_unit_bound
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J₀ ℝ) L)
    (hpL : IsCoveringMap (CL.proj : L → _)) (ρ : Representation ℂ L V) [IsIrreducible ρ]
    (hz : ρ CL.z = 1) (hnontrivial : ρ ≠ 1) (e : Uₗ) :
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI := typeACoveredCompactChartedSpace CL' hpL'; letI := typeACoveredCompactLieGroup CL' hpL'
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ),
      HasRepresentationLevelAtMost (I := Iₗ) inferInstance ρ hρ
        (fun _ : Unit ↦ rootCompactGenerator (I := Iₗ) (typeACoveredCompactPlaneRotation CL' hpL' e)
          (typeACoveredCompactPlaneRotation_zero CL' hpL' e)) 1 →
      HasTypeBOriginalNontrivialLeftExteriorRow CL ρ := by
  intro CL' hpL'; letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'; intro hρ hlevel
  obtain ⟨σ, hiσ, hres, k, hk, f, hf, _⟩ :=
    exists_typeBLeftFactor_exteriorEmbedding (n := n + 1) CL' hpL' inferInstance
      ρ hz e 1 (by omega) hρ (by simpa using hlevel)
  have hpositive : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst k; apply hnontrivial
    have hσ : σ = 1 := by
      apply MonoidHom.ext; intro g; apply LinearMap.ext; intro v; apply hf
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
    T.toIntertwiningMap.comp (⟨f.toLinearMap, fun g ↦ f.isIntertwining' (c g)⟩ : IntertwiningMap σ₀
          ((compactExteriorPowerRepresentation («ι» := Jₗ) k).comp c.toMulEquiv.toMonoidHom))
  have hf₀ : Function.Injective f₀ := T.injective.comp hf
  have hk₀ : 2 * k ≤ Fintype.card J₀ := by
    simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin]; omega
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
end LeftRows
section CartanQuotient
variable {L R H Γ V W Z : Type*} [Group L] [Group R] [Group H] [Group Γ] [AddCommGroup V]
  [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
/-- A nonzero original Cartan quotient of a tensor with trivial left action
gives a nonzero right Cartan quotient with the same specified inducing action. -/
theorem typeBOriginalTrivialLeft_nonzero_rightCartan_quotient
    (i : H →* L × R) (r : H →* Γ) (hr : Function.Surjective r)
    (j : Γ →* R) (hproj : ∀ h, (i h).2 = j (r h))
    (ρ : Representation ℂ L V) (hρ : ρ = 1) (σ : Representation ℂ R W) (δR : Representation ℂ Γ Z)
    (f : IntertwiningMap ((Representation.tprod (ρ.comp (MonoidHom.fst L R))
        (σ.comp (MonoidHom.snd L R))).comp i) (δR.comp r)) (hf : f ≠ 0) :
    ∃ g : IntertwiningMap (σ.comp j) δR, g ≠ 0 := by
  have hex : ∃ v : V, ∃ w : W, f (v ⊗ₜ[ℂ] w) ≠ 0 := by
    by_contra! h
    apply hf; apply IntertwiningMap.ext; apply TensorProduct.ext'; intro v w; exact h v w
  obtain ⟨v, w, hvw⟩ := hex; let F : W →ₗ[ℂ] Z := f.toLinearMap.comp (TensorProduct.mk ℂ V W v)
  have hF (a : Γ) (x : W) : F (σ (j a) x) = δR a (F x) := by
    obtain ⟨b, rfl⟩ := hr a; have h := f.isIntertwining _ _ b (v ⊗ₜ[ℂ] x)
    change f (v ⊗ₜ[ℂ] σ (j (r b)) x) = δR (r b) (f (v ⊗ₜ[ℂ] x))
    simp only [MonoidHom.comp_apply, Representation.tprod_apply,
      TensorProduct.map_tmul, hρ, MonoidHom.one_apply, Module.End.one_apply] at h
    change f (v ⊗ₜ[ℂ] σ ((i b).2) x) = δR (r b) (f (v ⊗ₜ[ℂ] x)) at h; rw [hproj b] at h; exact h
  let g : IntertwiningMap (σ.comp j) δR := ⟨F, fun a ↦ LinearMap.ext (hF a)⟩
  refine ⟨g, fun hg ↦ hvw ?_⟩
  exact congrArg (fun t : IntertwiningMap (σ.comp j) δR ↦ t w) hg
end CartanQuotient
section TrivialLeft
variable {L R V W : Type*} [Group L] [Group R] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W]
/-- An irreducible trivial action is equivalent to the usual one-dimensional
trivial representation. -/
theorem typeBOriginalTrivialLeft_equiv_scalar
    (ρ : Representation ℂ L V) [IsIrreducible ρ] (hρ : ρ = 1) :
    Nonempty (Representation.Equiv ρ (Representation.trivial ℂ L ℂ)) := by
  letI : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[L] _
  letI : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let f : IntertwiningMap (Representation.trivial ℂ L ℂ) ρ :=
    ⟨LinearMap.toSpanSingleton ℂ V v, fun g ↦ by ext a; simp [hρ, Representation.trivial]⟩
  have hf : f ≠ 0 := by
    intro h; apply hv
    simpa [f] using congrArg (fun t : IntertwiningMap (Representation.trivial ℂ L ℂ) ρ ↦ t 1) h
  have hinj : Function.Injective f := by
    intro a b hab
    have hzero : (a - b) • v = 0 := by change a • v = b • v at hab; rw [sub_smul, hab, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hv)
  exact ⟨(f.ofBijective ⟨hinj, (IsIrreducible.surjective_or_eq_zero f).resolve_right hf⟩).symm⟩
/-- Removing the one-dimensional trivial left factor gives an equivalence
of representations of the entire compact product. -/
theorem typeBOriginalTrivialLeft_tensor_equiv
    (ρ : Representation ℂ L V) [IsIrreducible ρ] (hρ : ρ = 1)
    (σ : Representation ℂ R W) :
    Nonempty (Representation.Equiv (Representation.tprod (ρ.comp (MonoidHom.fst L R))
        (σ.comp (MonoidHom.snd L R))) (σ.comp (MonoidHom.snd L R))) := by
  exact exists_tensorEquiv_comp_of_trivial_left (MonoidHom.fst L R) (MonoidHom.snd L R) ρ σ hρ
end TrivialLeft
section RightSpinRows
variable {n : ℕ} {R W : Type*} [Group R] [AddCommGroup W] [Module ℂ W]
local notation "J" => Fin (n + 1)
local notation "Qᵣ" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
local notation "Q꜀" => QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ ((-1 : ℝ) : ℂ))
local notation "b꜀" => Pi.basisFun ℂ J

private theorem originalExhaustionNegativeComplex_ortho (i j : J) (hij : i ≠ j) :
    Q꜀.IsOrtho (b꜀ i) (b꜀ j) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using negativeComplexCoordinate_ortho i j hij
/-- Equivalence with the explicit spin representation in odd right dimension and with one of the two
explicit half-spin representations in even dimension. The signs are the volume eigenvalues;
their highest-weight labels are supplied by the separate inducing and multiplicity theorems. -/
def HasTypeBOriginalRightSpinRow (ER : R ≃* spinGroup Qᵣ) (σ : Representation ℂ R W) : Prop :=
  (∀ ho : Odd (Fintype.card J), Nonempty (Representation.Equiv σ
    ((typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom.toMonoidHom.comp
      (typeBRightComplexCliffordHom ER)))) ∧
  (∀ he : Even (Fintype.card J), ∃ ε : ℂ, ε * ε = 1 ∧ Nonempty (Representation.Equiv σ
      ((evenCliffordVolumeAction Q꜀ b꜀ originalExhaustionNegativeComplex_ortho
        (typeBRightEvenCliffordExteriorEquiv («J» := J) he) ε).toMonoidHom.comp
        (typeBRightComplexCliffordHom ER))))
end RightSpinRows
section FactorExhaustion
variable {n : ℕ} {L R H V W Z : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [ConnectedSpace L] [T2Space L] [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [ConnectedSpace R] [T2Space R] [Group H] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [AddCommGroup Z] [Module ℂ Z]
  [FiniteDimensional ℂ Z]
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
variable [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n +
  1)) ↦ (-1 : ℝ))))] [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _
  : (Fin (n + 1)) ↦ (-1 : ℝ))))]
/-- The actual factor dichotomy exhausts the exterior-spin and trivial-left
rows. In the trivial-left case the two-row restriction is over the prescribed
canonical half-level extension of the original inducing representation. -/
theorem typeBOriginalCompactFactor_exhaustion (hn : 1 ≤ n)
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J₀ ℝ) L)
    (hpL : IsCoveringMap (CL.proj : L → _))
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup Jᵣ ℝ) R)
    (hpR : IsCoveringMap (CR.proj : R → _))
    (ER : R ≃ₜ* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : Jᵣ ↦ (-1 : ℝ))))
    (hzER : (ER CR.z : CliffordAlgebra
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Jᵣ ↦ (-1 : ℝ)))) = -1)
    (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
        (fun _ : Jᵣ ↦ (-1 : ℝ))) (ER r) : Module.End ℝ (Jᵣ → ℝ)))
    (i : H →* L × R) (qR : H →* CR.preimage Ds) (hqR : Function.Surjective qR)
    (hqRval : ∀ h, (i h).2 = (qR h : R))
    (δR : Representation ℂ (CR.preimage Ds) Z) [IsIrreducible δR]
    (hgδR : (preimageCover CR Ds).IsGenuine δR)
    (μ₀ : Representation ℂ R Z) (hμres : μ₀.comp (CR.preimage Ds).subtype = δR)
    (hμhalf : HasTypeBRightCompactPlaneLevel CR hpR μ₀ (1 / 2))
    (ρ : Representation ℂ L V) (σ : Representation ℂ R W) [IsIrreducible ρ] [IsIrreducible σ]
    (hzρ : ρ CL.z = 1) (hgσ : CR.IsGenuine σ) :
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI := typeACoveredCompactChartedSpace CL' hpL'; letI := typeACoveredCompactLieGroup CL' hpL'
    letI := typeACoveredCompactChartedSpace CR hpR; letI := typeACoveredCompactLieGroup CR hpR
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ)
      (hσ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ)
      (eL : Uₗ),
      HasRepresentationLevelAtMost (I := Iₗ) inferInstance ρ hρ
        (fun _ : Unit ↦ rootCompactGenerator (I := Iₗ)
          (typeACoveredCompactPlaneRotation CL' hpL' eL)
          (typeACoveredCompactPlaneRotation_zero CL' hpL' eL)) 1 →
      ((ρ = 1 ∧ HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
        (fun eR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ) (typeACoveredCompactPlaneRotation CR hpR eR)
          (typeACoveredCompactPlaneRotation_zero CR hpR eR)) (3 / 2)) ∨
       HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
        (fun eR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ) (typeACoveredCompactPlaneRotation CR hpR eR)
          (typeACoveredCompactPlaneRotation_zero CR hpR eR)) (1 / 2)) →
      ∀ (f : IntertwiningMap ((Representation.tprod (ρ.comp (MonoidHom.fst L R))
          (σ.comp (MonoidHom.snd L R))).comp i) (δR.comp qR)), f ≠ 0 →
      (ρ = 1 ∧ Nonempty (Representation.Equiv ρ (Representation.trivial ℂ L ℂ)) ∧
        ∃ k : ℕ, k ≤ (n + 1) / 2 ∧ HasTypeBRightCompactTwoRowRestriction CR μ₀ k σ) ∨
      (ρ ≠ 1 ∧ HasTypeBOriginalNontrivialLeftExteriorRow CL ρ ∧
        HasTypeBOriginalRightSpinRow ER.toMulEquiv σ) := by
  intro CL' hpL'; letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'; letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR; intro hρ hσ eL hleft hdich f hf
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
      exists_typeBRightCompactTwoRow_of_cartan_quotient CR hpR ER hzER hxER hn σ
        ⟨hgσ, inferInstance, hright⟩ δR hgδR fR hfR
    obtain ⟨hsμ, hbμ⟩ := hhalf; obtain ⟨hs₀, hb₀⟩ := hμhalf
    have hμ : μ = μ₀ := eq_typeBCompact_of_half_level_cartan CR hpR inferInstance
      μ μ₀ hsμ hs₀ hbμ hb₀ (hres.trans hμres.symm)
    rw [hμ] at hrow
    exact Or.inl ⟨htrivial, typeBOriginalTrivialLeft_equiv_scalar ρ htrivial, k, hk, hrow⟩
  · have hhalf : HasRepresentationLevelAtMost (I := Iᵣ) inferInstance σ hσ
        (fun eR : Uᵣ ↦ rootCompactGenerator (I := Iᵣ) (typeACoveredCompactPlaneRotation CR hpR eR)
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
end Langlands.RealCoveringGroups
