import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExponentialAdjointCubic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import LieGroups.HomomorphismLieAlgebra

/-! # Adjoint action of an exponential in a faithful smooth realization -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance adjointCubicMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- Under the canonical tangent identification at the identity of the unit
group, the adjoint action is conjugation in the original normed algebra.

Blueprint: unitary_shimura.long_root_compact_adjoint
-/
theorem unitsLieAlgebraEquiv_lieAdjoint
    {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] (g : Bˣ)
    (v : GroupLieAlgebra 𝓘(ℝ, B) Bˣ) :
    LieGroups.unitsLieAlgebraEquiv (LieGroups.lieAdjoint (I := 𝓘(ℝ, B)) g v) =
      (g : B) * LieGroups.unitsLieAlgebraEquiv v * (↑(g⁻¹) : B) := by
  let J := 𝓘(ℝ, B)
  let L := ((ContinuousLinearMap.mul ℝ B).flip (↑(g⁻¹) : B)).comp
    (ContinuousLinearMap.mul ℝ B (g : B))
  let c : Bˣ → Bˣ := MulAut.conj g
  have hval : ContMDiff J J ∞ (Units.val : Bˣ → B) := Units.contMDiff_val
  have hc : ContMDiff J J ∞ c := LieGroups.contMDiff_conjugation g
  have hL : ContMDiff J J ∞ L := (L.contDiff (n := ∞)).contMDiff
  have he : (Units.val : Bˣ → B) ∘ c = L ∘ Units.val := by
    funext u
    rfl
  have h₁ := mfderiv_comp_apply_of_eq (1 : Bˣ)
    (hval.mdifferentiableAt (x := (1 : Bˣ)) (by simp))
    (hc.mdifferentiableAt (x := (1 : Bˣ)) (by simp)) ((MulAut.conj g).map_one) v
  have h₂ := mfderiv_comp_apply_of_eq (1 : Bˣ)
    (hL.mdifferentiableAt (x := (1 : B)) (by simp))
    (hval.mdifferentiableAt (x := (1 : Bˣ)) (by simp))
    (show ((1 : Bˣ) : B) = (1 : B) from rfl) v
  rw [he] at h₁
  rw [mfderiv_eq_fderiv, L.fderiv] at h₂
  have hf (w : GroupLieAlgebra J Bˣ) : LieGroups.unitsLieAlgebraEquiv w =
      mfderiv J J (Units.val : Bˣ → B) (1 : Bˣ) w :=
    congrArg (fun T : GroupLieAlgebra J Bˣ →L[ℝ] B ↦ T w)
      (LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val (A := B))
  rw [hf, hf]
  exact h₁.symm.trans h₂

variable {E H G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [LieGroup I ∞ G] [BoundarylessManifold I G] [T2Space G]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

set_option backward.isDefEq.respectTransparency false in
/-- The differential of a faithful smooth realization identifies adjoint
action by a group exponential with conjugation by the algebra exponential.

Blueprint: unitary_shimura.long_root_compact_adjoint
-/
theorem lieAdjoint_lieGroupExp_smul_eq_iff
    (ρ : G →* Aˣ) (hρ : ContMDiff I 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (Z X U : GroupLieAlgebra I G) (t : ℝ) :
    let d := (LieGroups.unitsLieAlgebraEquiv (A := A)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
    LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (t • Z)) X = U ↔
      NormedSpace.exp (t • d Z) * d X * NormedSpace.exp ((-t) • d Z) = d U := by
  let d := (LieGroups.unitsLieAlgebraEquiv (A := A)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
  let : Finite ρ.ker := Finite.of_injective (fun _ : ρ.ker ↦ PUnit.unit)
    (fun x y _ ↦ Subtype.ext
      (hρi ((MonoidHom.mem_ker.mp x.property).trans (MonoidHom.mem_ker.mp y.property).symm)))
  have hdi : Function.Injective d :=
    (LieGroups.unitsLieAlgebraEquiv (A := A)).injective.comp
      (injective_mfderiv_of_finite_ker ρ hρ)
  have hexp (s : ℝ) : (↑(ρ (lieGroupExp (I := I) (s • Z))) : A) =
      NormedSpace.exp (s • d Z) := by
    rw [lieGroupExp_naturality ρ hρ, units_val_lieGroupExp]
    change NormedSpace.exp (d (s • Z)) = _
    rw [map_smul]
  have hInv : (↑((ρ (lieGroupExp (I := I) (t • Z)))⁻¹) : A) =
      NormedSpace.exp ((-t) • d Z) := by
    rw [← map_inv, ← lieGroupExp_neg, ← neg_smul]
    exact hexp (-t)
  have hAdj : d (LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (t • Z)) X) =
      NormedSpace.exp (t • d Z) * d X * NormedSpace.exp ((-t) • d Z) := by
    change LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieDifferential ρ _) = _
    rw [LieGroups.homLieDifferential_adjoint ρ hρ, unitsLieAlgebraEquiv_lieAdjoint]
    change (↑(ρ (lieGroupExp (I := I) (t • Z))) : A) * d X *
      (↑((ρ (lieGroupExp (I := I) (t • Z)))⁻¹) : A) = _
    rw [hexp, hInv]
  change _ ↔ NormedSpace.exp (t • d Z) * d X * NormedSpace.exp ((-t) • d Z) = d U
  rw [← hAdj, hdi.eq_iff]

set_option backward.isDefEq.respectTransparency false in
/-- In a faithful smooth realization, the adjoint action of the exponential
obeys the sine and cosine formula on any vector satisfying the cubic identity.

Blueprint: unitary_shimura.long_root_compact_adjoint
-/
theorem lieAdjoint_lieGroupExp_smul_eq_of_cubic
    (ρ : G →* Aˣ) (hρ : ContMDiff I 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (Z X : GroupLieAlgebra I G) (hc : ⁅Z, ⁅Z, ⁅Z, X⁆⁆⁆ = -⁅Z, X⁆) (t : ℝ) :
    LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (t • Z)) X =
      X + Real.sin t • ⁅Z, X⁆ + (1 - Real.cos t) • ⁅Z, ⁅Z, X⁆⁆ := by
  let d := (LieGroups.unitsLieAlgebraEquiv (A := A)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
  have hdc : let T := LinearMap.mulLeft ℝ (d Z) - LinearMap.mulRight ℝ (d Z)
             T (T (T (d X))) = -T (d X) := by
    simpa only [d.map_lie, map_neg, Ring.lie_def, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using congrArg d hc
  apply (lieAdjoint_lieGroupExp_smul_eq_iff ρ hρ hρi Z X _ t).mpr
  change NormedSpace.exp (t • d Z) * d X * NormedSpace.exp ((-t) • d Z) = d _
  rw [exp_conj_eq_of_adjoint_cubic _ _ hdc]
  simp only [map_add, map_smul, d.map_lie, Ring.lie_def, LinearMap.sub_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]


omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth realization with finite kernel detects the adjoint action of
a group exponential by conjugation in its complete normed algebra.

Blueprint: unitary_shimura.long_root_compact_adjoint
-/
theorem lieAdjoint_lieGroupExp_smul_eq_iff_of_finite_ker
    (ρ : G →* Aˣ) (hρ : ContMDiff I 𝓘(ℝ, A) ∞ ρ) [Finite ρ.ker]
    (Z X U : GroupLieAlgebra I G) (t : ℝ) :
    let d := (LieGroups.unitsLieAlgebraEquiv (A := A)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
    LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (t • Z)) X = U ↔
      NormedSpace.exp (t • d Z) * d X * NormedSpace.exp ((-t) • d Z) = d U := by
  let d := (LieGroups.unitsLieAlgebraEquiv (A := A)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
  have hdi : Function.Injective d :=
    (LieGroups.unitsLieAlgebraEquiv (A := A)).injective.comp
      (injective_mfderiv_of_finite_ker ρ hρ)
  have hexp (s : ℝ) : (↑(ρ (lieGroupExp (I := I) (s • Z))) : A) =
      NormedSpace.exp (s • d Z) := by
    rw [lieGroupExp_naturality ρ hρ, units_val_lieGroupExp]
    change NormedSpace.exp (d (s • Z)) = _
    rw [map_smul]
  have hInv : (↑((ρ (lieGroupExp (I := I) (t • Z)))⁻¹) : A) =
      NormedSpace.exp ((-t) • d Z) := by
    rw [← map_inv, ← lieGroupExp_neg, ← neg_smul]
    exact hexp (-t)
  have hAdj : d (LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (t • Z)) X) =
      NormedSpace.exp (t • d Z) * d X * NormedSpace.exp ((-t) • d Z) := by
    change LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieDifferential ρ _) = _
    rw [LieGroups.homLieDifferential_adjoint ρ hρ, unitsLieAlgebraEquiv_lieAdjoint]
    change (↑(ρ (lieGroupExp (I := I) (t • Z))) : A) * d X *
      (↑((ρ (lieGroupExp (I := I) (t • Z)))⁻¹) : A) = _
    rw [hexp, hInv]
  change _ ↔ NormedSpace.exp (t • d Z) * d X * NormedSpace.exp ((-t) • d Z) = d U
  rw [← hAdj, hdi.eq_iff]

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
/-- For a smooth homomorphism with finite kernel, the adjoint action of an
exponential obeys the sine and cosine formula under the cubic bracket identity.

Blueprint: unitary_shimura.long_root_compact_adjoint
-/
theorem lieAdjoint_lieGroupExp_smul_eq_of_cubic_of_finite_ker
    (ρ : G →* Aˣ) (hρ : ContMDiff I 𝓘(ℝ, A) ∞ ρ) [Finite ρ.ker]
    (Z X : GroupLieAlgebra I G) (hc : ⁅Z, ⁅Z, ⁅Z, X⁆⁆⁆ = -⁅Z, X⁆) (t : ℝ) :
    LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (t • Z)) X =
      X + Real.sin t • ⁅Z, X⁆ + (1 - Real.cos t) • ⁅Z, ⁅Z, X⁆⁆ := by
  let d := (LieGroups.unitsLieAlgebraEquiv (A := A)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
  have hdc : let T := LinearMap.mulLeft ℝ (d Z) - LinearMap.mulRight ℝ (d Z)
             T (T (T (d X))) = -T (d X) := by
    simpa only [d.map_lie, map_neg, Ring.lie_def, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using congrArg d hc
  apply (lieAdjoint_lieGroupExp_smul_eq_iff_of_finite_ker ρ hρ Z X _ t).mpr
  change NormedSpace.exp (t • d Z) * d X * NormedSpace.exp ((-t) • d Z) = d _
  rw [exp_conj_eq_of_adjoint_cubic _ _ hdc]
  simp only [map_add, map_smul, d.map_lie, Ring.lie_def, LinearMap.sub_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]

end Langlands.RealCoveringGroups
