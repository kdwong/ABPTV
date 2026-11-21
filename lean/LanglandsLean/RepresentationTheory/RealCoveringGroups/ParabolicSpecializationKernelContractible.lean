import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationKernel
import LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation
import Mathlib.Topology.Homotopy.Contractible

/-!
# Contractibility of the real specialization kernel

Home entry: `unitary_shimura.normalized_parabolic_inducing_action`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme TauCeti Topology
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Matrix.Norms.Operator unitInterval

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ

local instance specializationContractionOver (G : Grp (Over S)) : G.X.left.Over S := ⟨G.X.hom⟩
local instance specializationContractionGrpObj (G : Grp (Over S)) : GrpObj (G.X.left.asOver S) := G.grp
local instance specializationContractionTopology (G : Grp (Over S)) : TopologicalSpace (pt ⟶ G.X) :=
  realPointsTopology G.X.left

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The real scalar action on the specialization kernel is jointly
continuous, contracts the kernel at zero, and is cocharacter conjugation
at each nonzero real scalar.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem exists_continuous_specializationKernel_realAction
    {G : Grp (Over S)} [IsAffine G.X.left]
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (m : Fin n → ℤ) (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (c : 𝔾ₘ RR ⟶ G)
    (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
      (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
      (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ P.arrow).hom.hom)) i k =
        if m i = m k then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0) :
    let U := equalizerSubobject r (0 : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    let N := (pt ⟶ (U : Grp (Over S)).X)
    let j := U.arrow.hom.hom ≫ P.arrow.hom.hom
    ∃ τ : ℝ →* Monoid.End N,
      Continuous (fun x : ℝ × N ↦ τ x.1 x.2) ∧
      (∀ x : N, τ 0 x = 1) ∧
      ∀ (a : ℝˣ) (x : N),
        τ (a : ℝ) x ≫ j =
          cocharacterRealMap c a * (x ≫ j) * (cocharacterRealMap c a)⁻¹ := by
  intro U
  let Q : Grp (Over S) := U
  let N := (pt ⟶ Q.X)
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsClosedImmersion U.arrow.hom.hom.left :=
    (cocharacterFiltrationScheme_specializationKernel f m P hP hpoints r hr).1
  let j : Q.X ⟶ G.X := U.arrow.hom.hom ≫ P.arrow.hom.hom
  let : IsClosedImmersion j.left := by
    change IsClosedImmersion (U.arrow.hom.hom.left ≫ P.arrow.hom.hom.left)
    infer_instance
  let R := generalLinearRealPointHom G.X.left n f
  let A := Matrix (Fin n) (Fin n) ℝ
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let mat (x : N) : A := R (x ≫ j)
  have hι : IsClosedEmbedding (fun x : N ↦ x ≫ j) :=
    isClosedEmbedding_realPoints_closedImmersion j
  have hR : IsClosedEmbedding (R : (pt ⟶ G.X) → Aˣ) :=
    isClosedEmbedding_generalLinearRealPointHom G.X.left n f
  have hmat : IsEmbedding mat :=
    Units.isOpenEmbedding_val.isEmbedding.comp (hR.isEmbedding.comp hι.isEmbedding)
  obtain ⟨τ, hτ, hτ₀, hτunit⟩ :=
    exists_specializationKernel_algebraAction f m P hP hpoints c hc r hr ℝ
  let F (x : ℝ × N) : N := τ x.1 x.2
  have hF : Continuous F := by
    apply hmat.continuous_iff.mpr
    change Continuous (fun x : ℝ × N ↦ mat (τ x.1 x.2))
    apply continuous_pi
    intro i
    apply continuous_pi
    intro k
    have hEq : (fun x : ℝ × N ↦ mat (τ x.1 x.2) i k) =
        (fun x : ℝ × N ↦ mat x.2 i k * x.1 ^ (m i - m k).toNat) := by
      funext x
      exact hτ x.1 x.2 i k
    rw [hEq]
    have hrow : Continuous (fun x : ℝ × N ↦ mat x.2 i) :=
      (continuous_apply i).comp (hmat.continuous.comp continuous_snd)
    have hentry : Continuous (fun x : ℝ × N ↦ mat x.2 i k) :=
      (continuous_apply k).comp hrow
    exact hentry.mul (continuous_fst.pow _)
  refine ⟨τ, hF, hτ₀, fun a x ↦ ?_⟩
  have hid : specOverHom ℝ (Algebra.ofId ℝ ℝ) = 𝟙 pt := by
    apply Over.OverMorphism.ext
    change Spec.map (𝟙 RR) = 𝟙 (Spec RR)
    exact Spec.map_id _
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, hid, Category.id_comp] using hτunit a x

set_option backward.isDefEq.respectTransparency false in
/-- Cocharacter conjugation contracts the real points of the specialization
kernel to the identity.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem contractibleSpace_specializationKernel_realPoints
    {G : Grp (Over S)} [IsAffine G.X.left]
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (m : Fin n → ℤ) (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (c : 𝔾ₘ RR ⟶ G)
    (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
      (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
      (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ P.arrow).hom.hom)) i k =
        if m i = m k then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0) :
    let U := equalizerSubobject r (0 : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    ContractibleSpace (pt ⟶ (U : Grp (Over S)).X) := by
  intro U
  let N := (pt ⟶ (U : Grp (Over S)).X)
  obtain ⟨τ, hF, hτ₀, _⟩ := exists_continuous_specializationKernel_realAction f m P hP hpoints c hc r hr
  let homotopy : (ContinuousMap.id N).Homotopy (ContinuousMap.const N 1) :=
    { toFun := fun x ↦ τ (1 - (x.1 : ℝ)) x.2
      continuous_toFun := hF.comp ((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
      map_zero_left := fun x ↦ by simp
      map_one_left := fun x ↦ by
        change τ (1 - (1 : ℝ)) x = 1
        rw [sub_self]
        exact hτ₀ x }
  exact (contractible_iff_id_nullhomotopic N).mpr ⟨1, ⟨homotopy⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- Every continuous character of the filtration group is trivial on
the real points of its specialization kernel.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem continuousCharacter_eq_one_on_specializationKernel
    {G : Grp (Over S)} [IsAffine G.X.left]
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (m : Fin n → ℤ) (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (c : 𝔾ₘ RR ⟶ G)
    (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
      (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
      (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ P.arrow).hom.hom)) i k =
        if m i = m k then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0)
    {A : Type*} [CommGroup A] [TopologicalSpace A] [T2Space A]
    (χ : (pt ⟶ (P : Grp (Over S)).X) →* A) (hχ : Continuous χ) :
    let U := equalizerSubobject r (0 : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    ∀ x : pt ⟶ (U : Grp (Over S)).X, χ (x ≫ U.arrow.hom.hom) = 1 := by
  intro U x
  let K : Grp (Over S) := P
  let Q : Grp (Over S) := U
  let i : (pt ⟶ Q.X) →* (pt ⟶ K.X) := ((yonedaGrp.map U.arrow).app (op pt)).hom
  let j : (pt ⟶ K.X) →* (pt ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op pt)).hom
  have hj : Function.Injective j := subgroupSchemePoints_injective G P pt
  have hi : Continuous i := continuous_realPoints_postcomp U.arrow.hom.hom
  obtain ⟨τ, hτ, hτ₀, hτunit⟩ :=
    exists_continuous_specializationKernel_realAction f m P hP hpoints c hc r hr
  let F : ℝ → A := fun t ↦ χ (i (τ t x))
  have hF : Continuous F := hχ.comp (hi.comp (hτ.comp (continuous_id.prodMk continuous_const)))
  have hclosed : IsClosed {t : ℝ | F t = χ (i x)} := isClosed_eq hF continuous_const
  have hsubset : ({0}ᶜ : Set ℝ) ⊆ {t : ℝ | F t = χ (i x)} := by
    intro t ht
    have ht₀ : t ≠ 0 := fun he ↦ ht (Set.mem_singleton_iff.mpr he)
    let a := Units.mk0 t ht₀
    have ha : cocharacterRealMap c a ∈ subgroupSchemePoints G P pt := by
      rw [hpoints ℝ]
      change (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c a) :
        Matrix (Fin n) (Fin n) ℝ).BlockTriangular (fun i ↦ -m i)
      rw [hc a]
      intro l k h
      have hne : l ≠ k := by
        intro he
        subst k
        exact (lt_irrefl _) h
      exact Matrix.diagonal_apply_ne _ hne
    obtain ⟨y, hy⟩ := (mem_subgroupSchemePoints_iff G P pt _).mp ha
    have hconj : i (τ t x) = y * i x * y⁻¹ := by
      apply hj
      rw [map_mul j, map_mul j, map_inv j]
      change (τ t x ≫ U.arrow.hom.hom) ≫ P.arrow.hom.hom =
        (y ≫ P.arrow.hom.hom) * ((x ≫ U.arrow.hom.hom) ≫ P.arrow.hom.hom) *
          (y ≫ P.arrow.hom.hom)⁻¹
      rw [Category.assoc, Category.assoc, hy]
      exact hτunit a x
    change χ (i (τ t x)) = _
    rw [hconj, map_mul, map_mul, map_inv, mul_comm (χ y), mul_assoc, mul_inv_cancel, mul_one]
  have hzero := closure_minimal hsubset hclosed ((dense_compl_singleton (0 : ℝ)) 0)
  change χ (i (τ 0 x)) = χ (i x) at hzero
  rw [hτ₀, map_one, map_one] at hzero
  exact hzero.symm

end Langlands.RealCoveringGroups
