import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneSpectrum

/-! # Isotropic eigenvectors of the defining type A compact action

The home node is `unitary_shimura.type_a_compact_lie_algebra`.
-/

noncomputable section

open Matrix Module
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {J E H : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
local notation "U" => J → ℂ

section

variable {K : Type*} [Group K] [TopologicalSpace K] [ChartedSpace H K]

set_option backward.isDefEq.respectTransparency false in
/-- The eigenvalues of the imaginary matrix differential give the
exponential action of the actual compact curve on its defining module.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem definingRotation_apply_of_imaginaryMatrixEigenvector
    (q : K →* Matrix J J ℝ)
    (hEntry : ∀ p j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ q g p j))
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h₀ : γ 0 = 1)
    (hm : ∀ s t, γ (s + t) = γ s * γ t)
    (D : Matrix J J ℝ)
    (hD : ∀ p j, HasDerivAt (fun t ↦ q (γ t) p j) (D p j) 0)
    (b : U) (m : ℂ)
    (hb : (Complex.I • (D.map (algebraMap ℝ ℂ))).toLin' b = m • b) (t : ℝ) :
    ((q (γ t)).map (algebraMap ℝ ℂ)).toLin' b =
      Complex.exp ((-Complex.I * m) * (t : ℂ)) • b := by
  let Q := (algebraMap ℝ ℂ).mapMatrix.toMonoidHom.comp q
  let σ : Representation ℂ K U :=
    (Matrix.toLinAlgEquiv' (n := J) (R := ℂ)).toAlgHom.toMonoidHom.comp Q
  have hσ (g : K) (v : U) : σ g v = ((q g).map (algebraMap ℝ ℂ)).toLin' v := rfl
  let hU : Module.Finite ℂ U := inferInstance
  have hsm : IsSmoothFiniteRepresentation (I := I) hU σ := by
    let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact contDiff_mul.contMDiff⟩
    refine (isSmoothFiniteRepresentation_iff_contMDiff hU σ (LinearEquiv.refl ℂ U)).mpr ?_
    intro v
    apply contMDiff_pi_space.mpr
    intro p
    change ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g ↦ ∑ j, (q g p j : ℂ) * v j)
    exact contMDiff_finsetSum (t := Finset.univ) fun j _ ↦
      (Complex.ofRealCLM.contDiff.contMDiff.comp (hEntry p j)).mul contMDiff_const
  have hd := orbit_hasDerivAt_zero hU σ hsm (LinearEquiv.refl ℂ U) γ hs h₀ b
  have hd' : HasDerivAt (fun s ↦ σ (γ s) b) ((D.map (algebraMap ℝ ℂ)).toLin' b) 0 := by
    apply hasDerivAt_pi.mpr
    intro p
    change HasDerivAt (fun s ↦ ∑ j, (q (γ s) p j : ℂ) * b j)
      (∑ j, (D p j : ℂ) * b j) 0
    exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hD p j)).mul_const (b j)
  have hsmb : (D.map (algebraMap ℝ ℂ)).toLin' b = (-Complex.I * m) • b := by
    have he := congrArg (fun v : U ↦ (-Complex.I) • v) hb
    simpa only [map_smul, LinearMap.smul_apply, smul_smul, neg_mul,
      Complex.I_mul_I, neg_neg, one_smul] using he
  exact oneParameter_apply_of_eigenvector hU σ hsm γ hs h₀ hm b _ ((hd.unique hd').trans hsmb) t

end

variable [TopologicalSpace ↥(specialLinearOrthogonalSubgroup J)]
  [ChartedSpace H ↥(specialLinearOrthogonalSubgroup J)]

local notation "K" => specialLinearOrthogonalSubgroup J

/-- The exponential action for the orthogonal subgroup of the special
linear group, expressed in its defining matrix coefficients.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem typeA_definingRotation_apply_of_imaginaryMatrixEigenvector
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val p q))
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h₀ : γ 0 = 1)
    (hm : ∀ s t, γ (s + t) = γ s * γ t)
    (D : Matrix J J ℝ)
    (hD : ∀ p q, HasDerivAt (fun t ↦ (γ t).val.val p q) (D p q) 0)
    (b : U) (m : ℂ)
    (hb : (Complex.I • (D.map (algebraMap ℝ ℂ))).toLin' b = m • b) (t : ℝ) :
    ((γ t).val.val.map (algebraMap ℝ ℂ)).toLin' b =
      Complex.exp ((-Complex.I * m) * (t : ℂ)) • b := by
  let q : K →* Matrix J J ℝ :=
    { toFun := fun g ↦ g.val.val
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  exact definingRotation_apply_of_imaginaryMatrixEigenvector q hEntry γ hs h₀ hm D hD b m hb t

end Langlands.RealCoveringGroups
