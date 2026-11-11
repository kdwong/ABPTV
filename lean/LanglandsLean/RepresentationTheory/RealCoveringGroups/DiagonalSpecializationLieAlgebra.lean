import LanglandsLean.RepresentationTheory.RealCoveringGroups.DiagonalCartanWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationKernelLieAlgebra

/-!
# Specialization Lie algebras for an original Cartan element

The differential images of the actual specialization kernel and filtration
subgroup are identified using the original Cartan element and its diagonal
real weights. The torus section and projection retain their original
algebraic morphisms. No Killing-form hypothesis is imposed.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness kernelFiniteDimensional

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The actual specialization kernel has differential image equal to the
generalized root spaces positive on the original Cartan element, in an
ordered diagonal realization.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem specializationKernel_realDifferential_range_eq_positiveRootSpaces_of_diagonal
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)] (H : a)
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (m : Fin n → ℤ) (w : Fin n → ℝ) (hm : ∀ i k, m i < m k ↔ w i < w k)
    (hmat : ∀ t : ℝ, (generalLinearRealPointHom G.X.left n f
      (show pt ⟶ G.X from lieGroupExp (I := Chart G) (t • (H : Tangent G))) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ Real.exp (t * w i)))
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
        (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ P.arrow).hom.hom)) i k =
          if m i = m k then
            (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0)
    (U : Subobject (P : Grp (Over S)))
    [IsAffine (U : Grp (Over S)).X.left] [Smooth (U : Grp (Over S)).X.hom]
    (hU : U = equalizerSubobject r (0 : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))) :
    (LieGroups.homLieDifferential (I := Chart (U : Grp (Over S))) (J := Chart G)
      (show (pt ⟶ (U : Grp (Over S)).X) →* (pt ⟶ G.X) from
        ((yonedaGrp.map (U.arrow ≫ P.arrow)).app (op pt)).hom)).toLinearMap.range =
      ⨆ α : {α : a.root // 0 < (α.1 : a → ℝ) H},
        (rootSpace a (α.1.1 : a → ℝ)).toSubmodule := by
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let ρ : (pt ⟶ G.X) →* Mˣ := generalLinearRealPointHom G.X.left n f
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ
      (continuous_generalLinearRealPointHom G.X.left n f)
  let D := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
  have hexp (t : ℝ) : (ρ (lieGroupExp (I := Chart G) (t • (H : Tangent G))) : M) =
      NormedSpace.exp (t • D H) := by
    rw [lieGroupExp_naturality ρ hρ, units_val_lieGroupExp, map_smul, map_smul]
    rfl
  have hdiag : D H = Matrix.diagonal (fun i ↦ D H i i) := by
    apply matrix_eq_diagonal_of_exp_smul
    intro t
    exact ⟨_, (hexp t).symm.trans (hmat t)⟩
  have hw (i : Fin n) : D H i i = w i := by
    apply Real.exp_injective
    have hd := (hexp 1).symm.trans (hmat 1)
    rw [one_smul, hdiag, Matrix.exp_diagonal, Pi.exp_def] at hd
    have hi := congrArg (fun A : M ↦ A i i) hd
    simpa only [Matrix.diagonal_apply_eq, one_mul, Real.exp_eq_exp_ℝ] using hi
  have hDH : D H = Matrix.diagonal w := hdiag.trans (congrArg Matrix.diagonal (funext hw))
  have hρi : Function.Injective ρ := injective_generalLinearRealPointHom G.X.left n f
  let : Finite ρ.ker := by
    rw [ρ.ker_eq_bot_iff.mpr hρi]
    infer_instance
  have hDi : Function.Injective D := (LieGroups.unitsLieAlgebraEquiv (A := M)).injective.comp
    (injective_mfderiv_of_finite_ker ρ hρ)
  apply strictWeightRaising_eq_iSup_positiveRootSpace_of_diagonal a H D hDi w hDH
  intro X
  have hX := mem_specializationKernel_realDifferential_range_iff f m P hP hpoints r hr U hU X
  refine hX.trans ⟨?_, ?_⟩
  · intro h i k hik
    exact h i k (le_of_not_gt (fun hlt ↦ (not_lt_of_ge hik) ((hm k i).mp hlt)))
  · intro h i k hik
    exact h i k (le_of_not_gt (fun hlt ↦ (not_lt_of_ge hik) ((hm k i).mpr hlt)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The actual filtration subgroup has differential image equal to the
original Cartan plus its positive generalized root spaces when the algebraic
specialization is split by the prescribed Cartan projection and section.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem filtration_realDifferential_range_eq_cartan_sup_positiveRootSpaces
    {G T : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine T.X.left] [Smooth T.X.hom]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)] (H : a)
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (m : Fin n → ℤ) (w : Fin n → ℝ) (hm : ∀ i k, m i < m k ↔ w i < w k)
    (hmat : ∀ t : ℝ, (generalLinearRealPointHom G.X.left n f
      (show pt ⟶ G.X from lieGroupExp (I := Chart G) (t • (H : Tangent G))) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ Real.exp (t * w i)))
    (P : Subobject G) [IsAffine (P : Grp (Over S)).X.left]
    (hP : IsClosedSubgroupScheme G P) [Smooth (P : Grp (Over S)).X.hom]
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (j : T ⟶ G) (s : T ⟶ (P : Grp (Over S))) (p : (P : Grp (Over S)) ⟶ T)
    (hsp : s ≫ p = 𝟙 T) (hs : s ≫ P.arrow = j)
    (hcartan : (LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
      (show (pt ⟶ T.X) →* (pt ⟶ G.X) from
        ((yonedaGrp.map j).app (op pt)).hom)).toLinearMap.range = a.toSubmodule)
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
        (generalLinearPointHom G.X.left n B f (x ≫ ((p ≫ s) ≫ P.arrow).hom.hom)) i k =
          if m i = m k then
            (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0)
    (U : Subobject (P : Grp (Over S)))
    [IsAffine (U : Grp (Over S)).X.left] [Smooth (U : Grp (Over S)).X.hom]
    (hU : U = equalizerSubobject (p ≫ s) (0 : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))) :
    (LieGroups.homLieDifferential (I := Chart (P : Grp (Over S))) (J := Chart G)
      (show (pt ⟶ (P : Grp (Over S)).X) →* (pt ⟶ G.X) from
        ((yonedaGrp.map P.arrow).app (op pt)).hom)).toLinearMap.range =
      a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < (α.1 : a → ℝ) H},
        (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) := by
  have hkernel := specializationKernel_realDifferential_range_eq_positiveRootSpaces_of_diagonal
    a H f m w hm hmat P hP hpoints (p ≫ s) hr U hU
  have hsplit := specialization_realDifferential_range_eq_sup P.arrow p s hsp U hU
  rw [hs] at hsplit
  rw [hkernel, hcartan, sup_comm] at hsplit
  exact hsplit

end Langlands.RealCoveringGroups
