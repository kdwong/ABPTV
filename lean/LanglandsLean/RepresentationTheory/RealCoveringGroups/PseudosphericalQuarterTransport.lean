import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalEndpointIntegration

/-!
# Transport of the prescribed infinitesimal action by quarter rotations

The represented quarter rotation intertwines the Cartan endpoint actions
according to conjugation by the projected quarter rotation. The same
identity for the prescribed infinitesimal operators follows by applying
the endpoint formula and differentiating the represented curves.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E H K G M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [Group G] [Group M]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- At a lifted quarter rotation the action on Cartan operators agrees with
conjugation by the projected quarter rotation.

Blueprint: unitary_shimura.pseudospherical_quarter_transport
-/
theorem quarter_rotation_mul_eq_of_projected_conj
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (q : K →* G) (j : M →* G) (hj : Function.Injective j)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (δ : Representation ℂ M V) (m n y z : M) (hz : δ z = -1)
    (hsq : m ^ 2 = 1 ∨ m ^ 2 = z)
    (hps : ¬ Module.End.HasEigenvalue (δ m) (-1 : ℂ))
    (hD : finiteRepresentationDifferential hV μ hμ (rootCompactGenerator (I := I) γ h0) =
      pseudosphericalEndpointOperator δ m)
    (hπ : q (γ Real.pi) = j m)
    (ε : Bool)
    (hsign : ∀ t, j n * q (γ t) * (j n)⁻¹ = q (γ (if ε then t else -t)))
    (hy : j y = q (γ (Real.pi / 2)) * j n * (q (γ (Real.pi / 2)))⁻¹) :
    μ (γ (Real.pi / 2)) * δ n = δ y * μ (γ (Real.pi / 2)) := by
  have hinv (t : ℝ) : γ (-t) = (γ t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hmul, neg_add_cancel, h0]
  have hconj : (MulAut.conj n) m = if ε then m else m⁻¹ := by
    apply hj
    change j (n * m * n⁻¹) = j (if ε then m else m⁻¹)
    rw [map_mul, map_mul, map_inv]
    cases ε
    · simpa only [Bool.false_eq_true, if_false, hinv, map_inv, hπ] using hsign Real.pi
    · simpa [hπ] using hsign Real.pi
  have hAct := mul_rotation_of_endpointOperator hV μ hμ γ hs h0 hmul δ m n z hz hsq hps hD
    ε hconj
  let t := Real.pi / 2
  let g := γ t
  have ht : t + t = Real.pi := by dsimp [t]; ring
  have hg : g * g = γ Real.pi := by
    change γ t * γ t = γ Real.pi
    rw [← hmul, ht]
  change j y = q g * j n * (q g)⁻¹ at hy
  change μ g * δ n = δ y * μ g
  cases ε
  · have hc : j n * (q g)⁻¹ = q g * j n := by
      apply (mul_inv_eq_iff_eq_mul).mp
      simpa only [Bool.false_eq_true, if_false, neg_neg, hinv, map_inv] using hsign (-t)
    have hy' : y = m * n := hj (by
      rw [hy, mul_assoc (q g), hc, ← mul_assoc, ← map_mul, hg, hπ, map_mul])
    have he : δ n * μ (γ (-t)) = μ g * δ n := by
      simpa only [Bool.false_eq_true, if_false, neg_neg] using hAct (-t)
    have hA : μ g * δ n * μ g = δ n := by
      rw [← he, mul_assoc, ← map_mul, hinv, inv_mul_cancel, map_one, mul_one]
    have hm : μ (γ Real.pi) = δ m :=
      (endpoint_eq_and_level_of_differential_eq_endpointOperator
        hV μ hμ γ hs h0 hmul δ m z hz hsq hps hD).1
    calc
      μ g * δ n = μ g * (μ g * δ n * μ g) := by rw [hA]
      _ = (μ g * μ g) * δ n * μ g := by simp only [mul_assoc]
      _ = δ y * μ g := by rw [← map_mul μ, hg, hm, hy', map_mul]
  · have hc : j n * q g = q g * j n := (mul_inv_eq_iff_eq_mul).mp (hsign t)
    have hy' : y = n := hj (hy.trans (by rw [← hc, mul_inv_cancel_right]))
    rw [hy']
    exact (hAct t).symm

/-- If a conjugation of rotations and its corresponding endpoint
intertwiner are known, the prescribed derivative transports across it.

Blueprint: unitary_shimura.pseudospherical_quarter_transport
-/
theorem differential_eq_endpointOperator_of_conjugate_curves
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (γ η : ℝ → K) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hη : ContMDiff 𝓘(ℝ, ℝ) I ∞ η)
    (hγ₀ : γ 0 = 1) (hη₀ : η 0 = 1)
    (δ : Representation ℂ M V) (m n : M) (a : K) (ε : Bool)
    (hcurve : ∀ t, a * γ t * a⁻¹ = η (if ε then t else -t))
    (hEnd : μ a * δ m = δ (if ε then n else n⁻¹) * μ a)
    (hD : finiteRepresentationDifferential hV μ hμ (rootCompactGenerator (I := I) γ hγ₀) =
      pseudosphericalEndpointOperator δ m) :
    finiteRepresentationDifferential hV μ hμ (rootCompactGenerator (I := I) η hη₀) =
      pseudosphericalEndpointOperator δ n := by
  let η' (t : ℝ) := η (if ε then t else -t)
  have hη' : ContMDiff 𝓘(ℝ, ℝ) I ∞ η' := by
    cases ε
    · exact hη.comp contDiff_neg.contMDiff
    · exact hη
  have hη'₀ : η' 0 = 1 := by simp [η', hη₀]
  have hact (t : ℝ) : μ (η' t) * μ a = μ a * μ (γ t) := by
    rw [← map_mul, ← map_mul]
    exact congrArg μ ((mul_inv_eq_iff_eq_mul).mp (hcurve t)).symm
  have hd := finiteRepresentationDifferential_mul_of_curve_intertwines hV μ hμ γ η'
    hγ hη' hγ₀ hη'₀ (μ a) hact
  rw [hD, pseudosphericalEndpointOperator_semiconj δ _ _ _ hEnd] at hd
  have ha : IsUnit (μ a) := ⟨μ.asGroupHom a, rfl⟩
  have h := ha.mul_right_cancel hd
  cases ε
  · have hr := rootCompactGenerator_reverse (I := I) η hη hη₀
    change finiteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := I) (fun t ↦ η (-t)) _) =
      pseudosphericalEndpointOperator δ n⁻¹ at h
    rw [hr, map_neg, pseudosphericalEndpointOperator_inv] at h
    exact neg_injective h
  · exact h

end Langlands.RealCoveringGroups
