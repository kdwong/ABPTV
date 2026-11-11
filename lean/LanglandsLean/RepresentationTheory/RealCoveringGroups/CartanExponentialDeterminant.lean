import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupAdjointCubic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterPositiveRoots

/-!
# Adjoint determinants along split Cartan exponentials

The home entry is `unitary_shimura.cocharacter_conjugation`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {E H G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "𝔤" => GroupLieAlgebra I G
local notation "IA" => 𝓘(ℝ, A)

set_option backward.isDefEq.respectTransparency false in
/-- Conjugation by the exponential acts on an eigenvector of the
infinitesimal adjoint action by the exponential of its eigenvalue.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem lieAdjoint_lieGroupExp_eq_exp_smul_of_lie_eq_smul
    (ρ : G →* Aˣ) (hρ : ContMDiff I IA ∞ ρ)
    (hρi : Function.Injective (LieGroups.homLieDifferential (I := I) (J := IA) ρ))
    (Y X : 𝔤) (c : ℝ) (h : ⁅Y, X⁆ = c • X) :
    LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) Y) X = Real.exp c • X := by
  let D := (LieGroups.unitsLieAlgebraEquiv (A := A)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
  have hD : Function.Injective D := (LieGroups.unitsLieAlgebraEquiv (A := A)).injective.comp hρi
  have hb : D Y * D X - D X * D Y = c • D X := by
    have he : D (⁅Y, X⁆ : 𝔤) = D Y * D X - D X * D Y := D.map_lie Y X
    rw [h, map_smul] at he
    exact he.symm
  have hscale (r : ℝ) (Z : A) : Z * algebraMap ℝ A r = r • Z :=
    (Algebra.commutes r Z).symm.trans (Algebra.smul_def r Z).symm
  have hs : SemiconjBy (D X) (D Y + algebraMap ℝ A c) (D Y) := by
    change D X * (D Y + algebraMap ℝ A c) = D Y * D X
    rw [mul_add, hscale, add_comm]
    exact (sub_eq_iff_eq_add.mp hb).symm
  let g := lieGroupExp (I := I) Y
  have hρg : (ρ g : A) = NormedSpace.exp (D Y) := by
    change (ρ (lieGroupExp (I := I) Y) : A) = _
    rw [lieGroupExp_naturality ρ hρ, units_val_lieGroupExp]
    rfl
  have hp : (ρ g : A) * D X = Real.exp c • (D X * (ρ g : A)) := by
    let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
    have he := hs.exp_right.eq.symm
    rw [NormedSpace.exp_add_of_commute (Algebra.commutes c (D Y)).symm,
      ← NormedSpace.algebraMap_exp_comm, hscale, mul_smul_comm] at he
    rw [hρg]
    simpa only [Real.exp_eq_exp_ℝ] using he
  apply hD
  have ha : D (LieGroups.lieAdjoint (I := I) g X) =
      (ρ g : A) * D X * (↑((ρ g)⁻¹) : A) := by
    change LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := I) (J := IA) ρ
        (LieGroups.lieAdjoint (I := I) g X)) = _
    rw [LieGroups.homLieDifferential_adjoint ρ hρ, unitsLieAlgebraEquiv_lieAdjoint]
    rfl
  change D (LieGroups.lieAdjoint (I := I) g X) = D (Real.exp c • X)
  rw [ha, hp, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one, map_smul]

open LieAlgebra LieModule

local instance adjointExpFiniteDimensional [FiniteDimensional ℝ E] : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- On a sum of root spaces, the adjoint action of a Cartan exponential
has determinant equal to the exponential of the sum of the root values.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_det_adjoint_cartanExp_eq_exp_sum_roots
    [FiniteDimensional ℝ E] [IsKilling ℝ 𝔤]
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (ρ : G →* Aˣ) (hρ : ContMDiff I IA ∞ ρ)
    (hρi : Function.Injective (LieGroups.homLieDifferential (I := I) (J := IA) ρ))
    {ι : Type*} [Fintype ι] (α : ι → a.root) (hα : Function.Injective α)
    (V : Submodule ℝ 𝔤) (hV : V = ⨆ i, (rootSpace a (α i).1).toSubmodule) (Y : a) :
    let T := (LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (Y : 𝔤))).toLinearMap
    ∃ h : ∀ x ∈ V, T x ∈ V,
      LinearMap.det (T.restrict h) = Real.exp (∑ i, (α i).1 Y) := by
  let T := (LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (Y : 𝔤))).toLinearMap
  have hscalar (i : ι) (x : 𝔤) (hx : x ∈ rootSpace a (α i).1) :
      T x = Real.exp ((α i).1 Y) • x := by
    exact lieAdjoint_lieGroupExp_eq_exp_smul_of_lie_eq_smul ρ hρ hρi Y x _
      (IsKilling.lie_eq_smul_of_mem_rootSpace hx Y)
  have hstab : V ≤ V.comap T := by
    rw [hV]
    refine iSup_le fun i x hx ↦ ?_
    change T x ∈ ⨆ j, (rootSpace a (α j).1).toSubmodule
    rw [hscalar i x hx]
    exact (le_iSup (fun j ↦ (rootSpace a (α j).1).toSubmodule) i)
      ((rootSpace a (α i).1).smul_mem _ hx)
  let h : ∀ x ∈ V, T x ∈ V := fun _ hx ↦ hstab hx
  refine ⟨h, ?_⟩
  rw [det_eq_prod_of_rootSpace_scalars a α hα V hV (T.restrict h)
    (fun i ↦ Real.exp ((α i).1 Y)) (fun i v hv ↦ Subtype.ext (hscalar i v hv))]
  exact (Real.exp_sum Finset.univ _).symm

end Langlands.RealCoveringGroups
