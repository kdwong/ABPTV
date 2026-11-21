import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAIsotropicRotationComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalSphericalMultiplicity

/-! # Spherical multiplicities for a family of paired type A rotations

The home node is `unitary_shimura.type_a_spherical_petite_realization`.
-/

noncomputable section

open Matrix Module Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {J κ β E H V : Type*} [Fintype J] [DecidableEq J] [LinearOrder J] [Nonempty J]
  [Fintype κ] [Fintype β] [DecidableEq β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace ↥(specialLinearOrthogonalSubgroup J)]
  [ChartedSpace H ↥(specialLinearOrthogonalSubgroup J)]
  [LieGroup I ∞ ↥(specialLinearOrthogonalSubgroup J)]
  [IsTopologicalGroup ↥(specialLinearOrthogonalSubgroup J)]
  [T2Space ↥(specialLinearOrthogonalSubgroup J)]
  [CompactSpace ↥(specialLinearOrthogonalSubgroup J)]
  [ConnectedSpace ↥(specialLinearOrthogonalSubgroup J)]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local notation "A" => specialLinearDiagonalCartan J
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "M" => (A ⊓ K)
local notation "𝔨" => GroupLieAlgebra I ↥K
local notation "W" => LieAlgebra.Orthogonal.so J ℂ
local notation "WR" => LieAlgebra.Orthogonal.so J ℝ
local notation "sph[" ρ "]" => compactMultiplicityRepresentation (μ := ρ)
  (trivial_comp_cartan_inclusion A K)
set_option quotPrecheck false in
local notation "D[" k "]" => (twoRowDeletionKernel (ι := J) k).toRepresentation.comp
  (typeACompactWeylEquiv (ι := J)).toMonoidHom

local instance typeAPairedPlaneRegularity : LieGroup I (minSmoothness ℝ 3) ↥K :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- In the paired matrix coordinates, a nonzero spherical multiplicity
at level at most two is irreducible and is either trivial or a two-row
deletion representation in the indicated degree range.

Blueprint: unitary_shimura.type_a_spherical_petite_realization
-/
theorem typeA_sphericalMultiplicity_classEquiv_of_pairedPlaneRotations
    (opp : J → J) (hopp : Function.Involutive opp)
    (p : κ ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (hEntry : ∀ a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val a b))
    (D : 𝔨 ≃ₗ⁅ℝ⁆ WR)
    (hD : ∀ (η : ℝ → K) (_ : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1) a b,
      HasDerivAt (fun t ↦ (η t).val.val a b) ((D (rootCompactGenerator η h₀) : Matrix J J ℝ) a b) 0)
    (F : W ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (hF : ∀ i, (F.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) : Matrix J J ℂ) =
      Complex.I • (Matrix.single (opp (p i)) (p i) 1 - Matrix.single (p i) (opp (p i)) 1))
    (b : Basis J ℂ (J → ℂ))
    (hb : ∀ i x, (x = p i ∨ x = opp (p i)) → ∃ a c : ℂ, c * c = -1 ∧
      b x = a • (Pi.basisFun ℂ J (p i) + c • Pi.basisFun ℂ J (opp (p i))))
    (heig : ∀ i x,
      (F.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) : Matrix J J ℂ).toLin' (b x) =
      (((if x = p i then (1 : ℤ) else 0) - (if x = opp (p i) then 1 else 0) : ℤ) : ℂ) • b x)
    (e : κ → (Fin 2 ⊕ β) ≃ J)
    (he₀ : ∀ i, e i (.inl 0) = opp (p i)) (he₁ : ∀ i, e i (.inl 1) = p i)
    (γ : κ → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (h₀ : ∀ i, γ i 0 = 1)
    (hγ : ∀ i t, (γ i t).val = specialOrthogonalToSpecialLinear J (typeACompactPlaneRotation (e i) t))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    [Nontrivial (CompactMultiplicity A K (Representation.trivial ℂ ↥M ℂ) ρ)]
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (γ i) (h₀ i))).HasEigenvalue z → ‖z‖ ≤ 2) :
    IsIrreducible sph[ρ] ∧ (sph[ρ] = 1 ∨
      ∃ k, 2 * (k + 1) ≤ Fintype.card J ∧ Nonempty (Representation.Equiv sph[ρ] D[k])) := by
  classical
  let R := fun i : κ ↦ orthogonalPairingRootVector opp hopp (p i) (p i)
  let Z := fun i : κ ↦ rootCompactGenerator (I := I) (γ i) (h₀ i)
  obtain ⟨C,hC⟩ := exists_typeA_complexificationEquiv_so D
  have hDZ (i : κ) : (D (Z i) : Matrix J J ℝ) =
      Matrix.single (opp (p i)) (p i) 1 - Matrix.single (p i) (opp (p i)) 1 := by
    ext a d
    have hmat := hD (γ i) (hs i) (h₀ i) a d
    have he : (fun t ↦ (γ i t).val.val a d) =
        fun t ↦ (typeACompactPlaneRotation (e i) t).val a d :=
      funext fun t ↦ congrArg (fun g : Matrix.SpecialLinearGroup J ℝ ↦ g.val a d) (hγ i t)
    rw [he] at hmat
    simpa only [he₀, he₁] using hmat.unique (typeACompactPlaneRotation_entry_hasDerivAt (e i) a d)
  have hQ (i : κ) : (F.symm (R i) : Matrix J J ℂ) =
      Complex.I • ((D (Z i) : Matrix J J ℝ).map (algebraMap ℝ ℂ)) := by
    rw [hF, hDZ]
    congr 1
    ext a d
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.single_apply, map_sub]
    split_ifs <;> norm_num
  have hZ (i : κ) : (C.trans F) (Complex.I ⊗ₜ[ℝ] Z i) = R i := by
    apply F.symm.injective
    change F.symm (F (C (Complex.I ⊗ₜ[ℝ] Z i))) = F.symm (R i)
    rw [F.symm_apply_apply]
    apply Subtype.ext
    rw [hQ i]
    ext a d
    exact hC Complex.I (Z i) a d
  have hm (i : κ) (s t : ℝ) : γ i (s + t) = γ i s * γ i t := by
    apply Subtype.ext
    change (γ i (s + t)).val = (γ i s).val * (γ i t).val
    rw [hγ, hγ, hγ, typeACompactPlaneRotation_add, map_mul]
  have hp (i : κ) : γ i (2 * Real.pi) = 1 := by
    apply Subtype.ext
    rw [hγ, typeACompactPlaneRotation_two_pi, map_one]
    rfl
  let m (i : κ) (x : J) : ℤ :=
    (if x = opp (p i) then 1 else 0) - (if x = p i then 1 else 0)
  have hrot (i : κ) (t : ℝ) (x : J) :
      ((γ i t).val.val.map (algebraMap ℝ ℂ)).toLin' (b x) =
        Complex.exp ((m i x : ℂ) * Complex.I * (t : ℂ)) • b x := by
    have hv : (Complex.I • ((D (Z i) : Matrix J J ℝ).map (algebraMap ℝ ℂ))).toLin' (b x) =
        (-(m i x : ℂ)) • b x := by
      rw [← hQ i]
      convert heig i x using 2
      simp only [m, Int.cast_sub, neg_sub]
    have hr := typeA_definingRotation_apply_of_imaginaryMatrixEigenvector (I := I)
      hEntry (γ i) (hs i) (h₀ i) (hm i) _ (hD _ (hs i) (h₀ i)) (b x) _ hv t
    rw [hr]
    rw [neg_mul_neg, mul_comm Complex.I]
  let q : K →* Matrix J J ℝ :=
    { toFun := fun g ↦ g.val.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let P : K →* Module.End ℂ (J → ℂ) :=
    (Matrix.toLinAlgEquiv' (n := J) (R := ℂ)).toAlgHom.toMonoidHom.comp
      ((algebraMap ℝ ℂ).mapMatrix.toMonoidHom.comp q)
  have hPi : Function.Injective P := by
    intro g g' he
    apply Subtype.ext
    apply Subtype.ext
    have hmat := (Matrix.toLinAlgEquiv' (n := J) (R := ℂ)).injective he
    ext a d
    exact Complex.ofReal_injective (congrArg (fun X : Matrix J J ℂ ↦ X a d) hmat)
  have hc (i j : κ) (s t : ℝ) : Commute (γ i s) (γ j t) := by
    change γ i s * γ j t = γ j t * γ i s
    apply hPi
    rw [map_mul, map_mul]
    apply b.ext
    intro x
    have he (i : κ) (t : ℝ) :
        P (γ i t) (b x) = Complex.exp ((m i x : ℂ) * Complex.I * (t : ℂ)) • b x := hrot i t x
    simp only [Module.End.mul_apply, he, map_smul, smul_smul]
    rw [mul_comm]
  exact typeA_sphericalMultiplicity_classEquiv_of_isotropic_comparison
    hopp p h hh hinj hpos hsurj hEntry hV ρ hρ (C.trans F) b hb γ hs h₀ hZ hrot
    (periodic_iSup_jointBoundedImaginaryWeights_eq_top hV ρ hρ γ hs h₀ hm hp hc hl)

/-- Once the paired matrix coordinates are chosen, the actual disjoint
coordinate-plane rotations supply all spectral hypotheses for individual
spherical irreducibility. Only the level bounds on those rotations enter
the argument. The comparison of the real compact Lie algebra with the
skew matrices is required to preserve the matrix derivatives.

Blueprint: unitary_shimura.type_a_spherical_petite_realization
-/
theorem typeA_sphericalMultiplicity_irreducible_of_pairedPlaneRotations
    (opp : J → J) (hopp : Function.Involutive opp)
    (p : κ ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (hEntry : ∀ a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val a b))
    (D : 𝔨 ≃ₗ⁅ℝ⁆ WR)
    (hD : ∀ (η : ℝ → K) (_ : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1) a b,
      HasDerivAt (fun t ↦ (η t).val.val a b) ((D (rootCompactGenerator η h₀) : Matrix J J ℝ) a b) 0)
    (F : W ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (hF : ∀ i, (F.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) : Matrix J J ℂ) =
      Complex.I • (Matrix.single (opp (p i)) (p i) 1 - Matrix.single (p i) (opp (p i)) 1))
    (b : Basis J ℂ (J → ℂ))
    (hb : ∀ i x, (x = p i ∨ x = opp (p i)) → ∃ a c : ℂ, c * c = -1 ∧
      b x = a • (Pi.basisFun ℂ J (p i) + c • Pi.basisFun ℂ J (opp (p i))))
    (heig : ∀ i x,
      (F.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) : Matrix J J ℂ).toLin' (b x) =
      (((if x = p i then (1 : ℤ) else 0) - (if x = opp (p i) then 1 else 0) : ℤ) : ℂ) • b x)
    (e : κ → (Fin 2 ⊕ β) ≃ J)
    (he₀ : ∀ i, e i (.inl 0) = opp (p i)) (he₁ : ∀ i, e i (.inl 1) = p i)
    (γ : κ → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (h₀ : ∀ i, γ i 0 = 1)
    (hγ : ∀ i t, (γ i t).val = specialOrthogonalToSpecialLinear J (typeACompactPlaneRotation (e i) t))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    [Nontrivial (CompactMultiplicity A K (Representation.trivial ℂ ↥M ℂ) ρ)]
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (γ i) (h₀ i))).HasEigenvalue z → ‖z‖ ≤ 2) :
    IsIrreducible (compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A K)) :=
  (typeA_sphericalMultiplicity_classEquiv_of_pairedPlaneRotations opp hopp p h hh hinj
    hpos hsurj hEntry D hD F hF b hb heig e he₀ he₁ γ hs h₀ hγ hV ρ hρ hl).1

end Langlands.RealCoveringGroups
