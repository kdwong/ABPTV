import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinTableFiveShape
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalFinitePullbackDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationProjectionDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces

/-! # The compact-factor weights under isomorphisms of covers

Home node: `unitary_shimura.type_d_genuine_petite`.

An isomorphism of covers over the orthogonal group preserves the lifted
coordinate rotations. Its differential therefore preserves the specified
Cartan generators and transports the highest-weight vectors. The same
comparison preserves both factor orders in Table 5.
-/

noncomputable section

open CategoryTheory LieAlgebra LieGroups Matrix Module
  RealCoveringGroup Representation
open scoped ContDiff Manifold LieGroup Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley

attribute [local instance] LieRing.ofAssociativeRing

set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false

private local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "r" => ((n + 1) / 2)
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J

private local instance : IsUniformAddGroup ↥S := (S).toAddSubgroup.isUniformAddGroup
private local instance : CompleteSpace ↥S := FiniteDimensional.complete ℝ _

section Weight

variable {R R' : Type*}
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]
  [Group R'] [TopologicalSpace R'] [IsTopologicalGroup R'] [T2Space R']

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism over the orthogonal projection preserves the ordered
compact highest weight, including the last coordinate in even dimension. -/
theorem HasTypeDSpinFactorWeight.comp_coverEquiv
    (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
    (hp : IsCoveringMap (C.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
    (C' : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R')
    (hp' : IsCoveringMap (C'.proj : R' → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
    (e : R' ≃ₜ* R) (he : ∀ g, C.proj (e g) = C'.proj g)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (τ : Representation ℂ R V) (Λ : Fin r → ℤ)
    (H : HasTypeDSpinFactorWeight C hp hV τ Λ) :
    HasTypeDSpinFactorWeight C' hp' hV (τ.comp e.toMulEquiv.toMonoidHom) Λ := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactChartedSpace C' hp'
  letI := typeACoveredCompactLieGroup C hp
  letI := typeACoveredCompactLieGroup C' hp'
  obtain ⟨hs, opp, ho, p, h, d, f, hh, hinj, hpos, hpos', hanti, hf, hw⟩ := H
  have heₛ : ContMDiff Iₒ Iₒ ∞ e.toMulEquiv.toMonoidHom :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _ e.continuous
  have heᵢ : ContMDiff Iₒ Iₒ ∞ e.symm.toMulEquiv.toMonoidHom :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _ e.symm.continuous
  let eLie := LieGroups.equivLieEquiv e.toMulEquiv heₛ heᵢ
  let eC := complexificationLieEquiv eLie
  let d' := eC.trans d
  let hs' := hs.comp e.toMulEquiv.toMonoidHom heₛ
  have hcurve (q : U) :
      (fun t : ℝ ↦ e (typeACoveredCompactPlaneRotation C' hp' q t)) =
        fun t ↦ typeACoveredCompactPlaneRotation C hp q t := by
    apply hp.eq_of_comp_eq
      (e.continuous.comp (typeACoveredCompactPlaneRotation C' hp' q).continuous)
      (typeACoveredCompactPlaneRotation C hp q).continuous (a := (0 : ℝ))
    · funext t
      change C.proj (e (typeACoveredCompactPlaneRotation C' hp' q t)) =
        C.proj (typeACoveredCompactPlaneRotation C hp q t)
      rw [he,
        typeACoveredCompactPlaneRotation_proj, typeACoveredCompactPlaneRotation_proj]
    · change e (typeACoveredCompactPlaneRotation C' hp' q 0) =
        typeACoveredCompactPlaneRotation C hp q 0
      simp only [typeACoveredCompactPlaneRotation_zero, map_one]
  have hgen (q : U) : eLie (rootCompactGenerator (I := Iₒ)
      (typeACoveredCompactPlaneRotation C' hp' q)
      (typeACoveredCompactPlaneRotation_zero C' hp' q)) =
      rootCompactGenerator (I := Iₒ) (typeACoveredCompactPlaneRotation C hp q)
        (typeACoveredCompactPlaneRotation_zero C hp q) := by
    have H := rootCompactGenerator_comp_monoidHom e.toMulEquiv.toMonoidHom heₛ
      (typeACoveredCompactPlaneRotation C' hp' q)
      (contMDiff_typeACoveredCompactPlaneRotation C' hp' q)
      (typeACoveredCompactPlaneRotation_zero C' hp' q)
    change rootCompactGenerator (I := Iₒ)
      (fun t ↦ e (typeACoveredCompactPlaneRotation C' hp' q t)) _ =
        eLie (rootCompactGenerator (I := Iₒ) (typeACoveredCompactPlaneRotation C' hp' q)
          (typeACoveredCompactPlaneRotation_zero C' hp' q)) at H
    simpa only [hcurve q] using H.symm
  have hf' (i : Fin r) :
      f i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false) ∧
      f i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true) ∧
      d' (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₒ)
        (typeACoveredCompactPlaneRotation C' hp' (f i))
        (typeACoveredCompactPlaneRotation_zero C' hp' (f i))) =
          orthogonalPairingRootVector opp ho (p i) (p i) := by
    obtain ⟨h₀, h₁, hd⟩ := hf i
    refine ⟨h₀, h₁, ?_⟩
    simpa only [d', LieEquiv.trans_apply, eC, complexificationLieEquiv_tmul, hgen] using hd
  have hdiff (X : ℂ ⊗[ℝ] GroupLieAlgebra Iₒ R') :
      complexifiedFiniteRepresentationLieHom hV (τ.comp e.toMulEquiv.toMonoidHom) hs' X =
        complexifiedFiniteRepresentationLieHom hV τ hs (eC X) := by
    induction X using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul z X =>
      simp only [complexifiedFiniteRepresentationLieHom_apply, eC,
        complexificationLieEquiv_tmul, complexifiedFiniteRepresentationDifferential_tmul,
        eLie, LieGroups.equivLieEquiv_apply]
      rw [finiteRepresentationDifferential_comp_hom Iₒ Iₒ hV τ hs e.toMulEquiv.toMonoidHom heₛ]
    | add X Y hX hY => simp only [map_add, hX, hY]
  have hsymm (Y : skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)) :
      eC (d'.symm Y) = d.symm Y := by
    change eC (eC.symm (d.symm Y)) = d.symm Y
    exact eC.apply_symm_apply _
  obtain ⟨v, hv, hweight, hpositive⟩ := hw
  refine ⟨hs', opp, ho, p, h, d', f, hh, hinj, hpos, hpos', hanti, hf', v, hv, ?_, ?_⟩
  · intro i
    change complexifiedFiniteRepresentationLieHom hV (τ.comp e.toMulEquiv.toMonoidHom) hs'
      (d'.symm (orthogonalPairingRootVector opp ho (p i) (p i))) v = ((Λ i : ℂ) / 2) • v
    rw [hdiff, hsymm]
    exact hweight i
  · intro i j hij
    change complexifiedFiniteRepresentationLieHom hV (τ.comp e.toMulEquiv.toMonoidHom) hs'
      (d'.symm (orthogonalPairingRootVector opp ho i j)) v = 0
    rw [hdiff, hsymm]
    exact hpositive i j hij

end Weight

section Shape

variable {L R L' R' K : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]
  [Group L'] [TopologicalSpace L'] [IsTopologicalGroup L'] [T2Space L']
  [Group R'] [TopologicalSpace R'] [IsTopologicalGroup R'] [T2Space R'] [Group K]

private local instance {H : Type*} [Group H] (V : FDRep ℂ H) : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
private local instance {H : Type*} [Group H] (V : FDRep ℂ H) : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

/-- Pulling both compact factors back through isomorphisms over the
orthogonal projections preserves a right-factor row of Table 5. -/
theorem TypeDSpinTableFiveRightShape.comp_factorEquiv
    (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
    (hp : IsCoveringMap (C.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
    (C' : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R')
    (hp' : IsCoveringMap (C'.proj : R' → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
    (pL : L →* SO) (pL' : L' →* SO)
    (eL : L' ≃ₜ* L) (eR : R' ≃ₜ* R)
    (heL : ∀ g, pL (eL g) = pL' g) (heR : ∀ g, C.proj (eR g) = C'.proj g)
    (x : TypeDSpinTableFiveEntry n) (μ : FDRep ℂ (L × R))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (μ₀ : Representation ℂ (L × R) V)
    (H : TypeDSpinTableFiveRightShape C hp pL x μ hV μ₀) :
    TypeDSpinTableFiveRightShape C' hp' pL' x
      (FDRep.of (μ.ρ.comp (eL.toMulEquiv.toMonoidHom.prodMap eR.toMulEquiv.toMonoidHom))) hV
      (μ₀.comp (eL.toMulEquiv.toMonoidHom.prodMap eR.toMulEquiv.toMonoidHom)) := by
  obtain ⟨τ, τ₀, hτ, hτ₀, hres, ⟨T⟩⟩ := H
  refine ⟨FDRep.of (τ.ρ.comp eR.toMulEquiv.toMonoidHom), τ₀.comp eR.toMulEquiv.toMonoidHom,
    HasTypeDSpinFactorWeight.comp_coverEquiv C hp C' hp' eR heR _ τ.ρ _ hτ,
    HasTypeDSpinFactorWeight.comp_coverEquiv C hp C' hp' eR heR hV τ₀ _ hτ₀, ?_, ?_⟩
  · ext g v
    exact DFunLike.congr_fun (DFunLike.congr_fun hres (eL g.1, eR g.2)) v
  · refine ⟨Representation.Equiv.mk T.toLinearEquiv (fun g ↦ ?_)⟩
    have h := T.isIntertwining' (eL g.1, eR g.2)
    change T.toLinearEquiv.toLinearMap.comp
        (TensorProduct.map ((typeDSpinTableFiveOrdinaryFactor x).ρ (pL (eL g.1)))
          (τ.ρ (eR g.2))) =
      (μ.ρ (eL g.1, eR g.2)).comp T.toLinearEquiv.toLinearMap at h
    change T.toLinearEquiv.toLinearMap.comp
        (TensorProduct.map ((typeDSpinTableFiveOrdinaryFactor x).ρ (pL' g.1))
          (τ.ρ (eR g.2))) =
      (μ.ρ (eL g.1, eR g.2)).comp T.toLinearEquiv.toLinearMap
    simpa only [heL] using h

/-- Both factor orders of Table 5 are preserved by isomorphisms of the
two compact covers over their prescribed orthogonal projections. -/
theorem TypeDSpinTableFiveShape.comp_factorEquiv
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
    (hL : IsCoveringMap (CL.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
    (hR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
    (CL' : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L')
    (hL' : IsCoveringMap (CL'.proj : L' → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
    (CR' : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R')
    (hR' : IsCoveringMap (CR'.proj : R' → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
    (eL : L' ≃ₜ* L) (eR : R' ≃ₜ* R)
    (heL : ∀ g, CL.proj (eL g) = CL'.proj g)
    (heR : ∀ g, CR.proj (eR g) = CR'.proj g)
    (e : L × R ≃* K) (x : TypeDSpinTableFiveEntry n) (μ : FDRep ℂ K)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (μ₀ : Representation ℂ K V)
    (H : TypeDSpinTableFiveShape CL hL CR hR e x μ hV μ₀) :
    TypeDSpinTableFiveShape CL' hL' CR' hR'
      ((eL.toMulEquiv.prodCongr eR.toMulEquiv).trans e) x μ hV μ₀ := by
  rcases x with ⟨side, label, row⟩
  cases side
  · exact TypeDSpinTableFiveRightShape.comp_factorEquiv CL hL CL' hL' CR.proj CR'.proj
      eR eL heR heL _ _ hV _ H
  · exact TypeDSpinTableFiveRightShape.comp_factorEquiv CR hR CR' hR' CL.proj CL'.proj
      eL eR heL heR _ _ hV _ H

end Shape

end Langlands.RealCoveringGroups
