import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicCoordinateInterchanges
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalAdjacentIntertwiner
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalFixedLine

/-! # Interblock intertwiners of the original scalar principal series -/

noncomputable section

open Matrix LieModule Relation Representation
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
set_option quotPrecheck false

variable {n : ℕ}

local notation "J" => Fin n
local notation "Mat" => Matrix J J ℝ
local notation "G" => Matrix.GeneralLinearGroup J ℝ
local notation "B" => typeAUpperTriangularSubgroup J
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "M" => ((B) ⊓ (K) : Subgroup G)
local notation "Iₘ" => 𝓘(ℝ, Mat)
local notation "Iₖ" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))
local notation "𝔤" => GroupLieAlgebra Iₘ G
local notation "C" => Fin (Fintype.card J - 2)
local notation "κ" =>
  ((GeneralLinearGroup.det.comp (K).subtype).ker.subtype.comp
    (typeASpecialOrthogonalToDeterminantKernel («J» := J)))
local notation "rot[" e "]" => (fun t ↦ κ (typeACompactPlaneRotation (e) t))
local notation "P[" p "]" =>
  normalizedPrincipalSeries Iₘ B K (1 : B →* ↥M) typeAUpperTriangularLog
    (Representation.trivial ℂ ↥M ℂ) (typeAMatrixPositiveRoots J) (typeAMatrixParameter (p))
local notation "d[" p "]" =>
  normalizedPrincipalSeriesLieAction Iₘ B K (1 : B →* ↥M) typeAUpperTriangularLog
    (Representation.trivial ℂ ↥M ℂ) (typeAMatrixPositiveRoots J) (typeAMatrixParameter (p))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- The original interblock intertwiners preserve spherical normalization
and are bijective on the indicated compact multiplicities.

Blueprint: unitary_shimura.type_a_spherical_interblock_intertwiners
-/
theorem exists_typeASphericalInterblockIntertwiner
    {L V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (o : J) (b : L → Bool) (lam : L → ℝ) {u v : List L} (hlen : u.length = n)
    (hseq : ReflTransGen (typeAParabolicAdjacentInterchange b lam) u v)
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V) :
    let := typeAOrthogonalChartedSpace o
    ∀ hμ : IsSmoothFiniteRepresentation (I := Iₖ) hV μ,
    (∀ (e : Fin 2 ⊕ C ≃ J) (hzero : rot[e] 0 = 1) z,
      (imaginaryFiniteRepresentationDifferential hV μ hμ
        (rootCompactGenerator rot[e] hzero)).HasEigenvalue z → ‖z‖ ≤ 2) →
    let pu : J → ℝ := typeAListInducingCoordinates lam u
    let pv : J → ℝ := typeAListInducingCoordinates lam v
    ∃ T : (P[pu]).toRepresentation.IntertwiningMap (P[pv]).toRepresentation,
      (∀ (X : ℂ ⊗[ℝ] 𝔤) (f : (P[pu]).toSubmodule),
        T ((d[pu]) X f) = (d[pv]) X (T f)) ∧
      Function.Bijective (fun f : μ.IntertwiningMap (P[pu]).toRepresentation ↦ T.comp f) ∧
      ∃ w : (P[pu]).toSubmodule, (∀ k : K, (P[pu]).toRepresentation k w = w) ∧
        w.val.val (1 : G) = 1 ∧ (T w).val.val (1 : G) = 1 := by
  intro atlas hμ hlevel pu pv
  let := atlas
  have hfixed (p : J → ℝ) : ∃ w : (P[p]).toSubmodule,
      (∀ k : K, (P[p]).toRepresentation k w = w) ∧ w.val.val (1 : G) = 1 := by
    obtain ⟨w, hw, hone, _⟩ := exists_typeASphericalFixedLine o
      (typeAMatrixParameter p) (typeAMatrixPositiveRoots J)
    exact ⟨w, hw, hone⟩
  choose w hw hone using hfixed
  have identity (p : J → ℝ) :
      ∃ T : (P[p]).toRepresentation.IntertwiningMap (P[p]).toRepresentation,
        (∀ (X : ℂ ⊗[ℝ] 𝔤) (f : (P[p]).toSubmodule),
          T ((d[p]) X f) = (d[p]) X (T f)) ∧ T (w p) = w p ∧
        Function.Bijective (fun f : μ.IntertwiningMap (P[p]).toRepresentation ↦ T.comp f) := by
    refine ⟨IntertwiningMap.id _, fun _ _ ↦ rfl, rfl, ?_⟩
    rw [show (fun f : μ.IntertwiningMap (P[p]).toRepresentation ↦
        (IntertwiningMap.id (P[p]).toRepresentation).comp f) = id from
      funext fun f ↦ DFunLike.ext _ _ fun _ ↦ rfl]
    exact Function.bijective_id
  have adjacent (p q : J → ℝ) (i j : J) (hstep : j.val = i.val + 1)
      (hq : q = p ∘ Equiv.swap i j) (hs₀ : 0 ≤ p i - p j) (hs₁ : p i - p j ≠ 1) :
      ∃ T : (P[p]).toRepresentation.IntertwiningMap (P[q]).toRepresentation,
        (∀ (X : ℂ ⊗[ℝ] 𝔤) (f : (P[p]).toSubmodule),
          T ((d[p]) X f) = (d[q]) X (T f)) ∧ T (w p) = w q ∧
        Function.Bijective (fun f : μ.IntertwiningMap (P[p]).toRepresentation ↦ T.comp f) := by
    by_cases hs : 0 < p i - p j
    · subst q
      let q : J → ℝ := p ∘ Equiv.swap i j
      let c : ℂ := ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (p i - p j - 1) : ℝ) : ℂ)
      obtain ⟨e, _, _, hzero, T, _, hlie, hfix, hc, hbij⟩ :=
        exists_typeASphericalAdjacentIntertwiner o (OrderIso.refl J) i j hstep p hs
      have hv := hfix ⟨w p, hw p⟩ ⟨w q, hw q⟩ (hone p) (hone q)
      refine ⟨c⁻¹ • T, ?_, ?_, ?_⟩
      · intro X f
        change c⁻¹ • T ((d[p]) X f) = (d[q]) X (c⁻¹ • T f)
        rw [hlie, map_smul]
      · change c⁻¹ • T (w p) = w q
        rw [hv, smul_smul, inv_mul_cancel₀ hc, one_smul]
      · have hscale : Function.Bijective (fun f : μ.IntertwiningMap (P[q]).toRepresentation ↦
            c⁻¹ • f) := (isUnit_iff_ne_zero.mpr (inv_ne_zero hc)).smul_bijective
        have hb := hbij hV μ hμ (hlevel e hzero) hs₁
        change Function.Bijective
          (fun f : μ.IntertwiningMap (P[p]).toRepresentation ↦ (c⁻¹ • T).comp f)
        have hcomp : (fun f : μ.IntertwiningMap (P[p]).toRepresentation ↦ (c⁻¹ • T).comp f) =
            (fun g : μ.IntertwiningMap (P[q]).toRepresentation ↦ c⁻¹ • g) ∘
              (fun f : μ.IntertwiningMap (P[p]).toRepresentation ↦ T.comp f) :=
          funext fun f ↦ IntertwiningMap.smul_comp _ _ _ _ T f
        rw [hcomp]
        exact hscale.comp hb
    · have hp : p i = p j := sub_eq_zero.mp (le_antisymm (le_of_not_gt hs) hs₀)
      have hij : i ≠ j := fun hij ↦ by
        have he := congrArg Fin.val hij
        omega
      have he : q = p := by
        rw [hq]
        funext k
        by_cases hki : k = i
        · subst k
          simpa [Function.comp_apply] using hp.symm
        by_cases hkj : k = j
        · subst k
          simpa [Function.comp_apply] using hp
        simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
      rw [he]
      exact identity p
  let coord (l : List L) : J → ℝ := typeAListInducingCoordinates lam l
  have chain {x y : List L} (h : ReflTransGen (typeAParabolicAdjacentInterchange b lam) x y)
      (hx : x.length = n) :
      y.length = n ∧ ∃ T : (P[coord x]).toRepresentation.IntertwiningMap
          (P[coord y]).toRepresentation,
        (∀ (X : ℂ ⊗[ℝ] 𝔤) (f : (P[coord x]).toSubmodule),
          T ((d[coord x]) X f) = (d[coord y]) X (T f)) ∧ T (w (coord x)) = w (coord y) ∧
        Function.Bijective (fun f : μ.IntertwiningMap (P[coord x]).toRepresentation ↦ T.comp f) := by
    induction h with
    | refl => exact ⟨hx, identity _⟩
    | @tail y z _ hstep ih =>
      obtain ⟨hy, T, hT, hTw, hTb⟩ := ih
      obtain ⟨hz, i, j, hsucc, he, hs₀, hs₁⟩ :=
        typeAParabolicAdjacentInterchange_inducingCoordinates hy hstep
      obtain ⟨S, hS, hSw, hSb⟩ := adjacent (coord y) (coord z) i j hsucc he hs₀ hs₁
      refine ⟨hz, S.comp T, ?_, ?_, ?_⟩
      · intro X f
        change S (T ((d[coord x]) X f)) = (d[coord z]) X (S (T f))
        rw [hT, hS]
      · change S (T (w (coord x))) = w (coord z)
        rw [hTw, hSw]
      · have hcomp (f : μ.IntertwiningMap (P[coord x]).toRepresentation) :
            (S.comp T).comp f = S.comp (T.comp f) := DFunLike.ext _ _ fun _ ↦ rfl
        simp only [hcomp]
        exact hSb.comp hTb
  obtain ⟨_, T, hT, hTw, hTb⟩ := chain hseq hlen
  refine ⟨T, hT, hTb, w pu, hw pu, hone pu, ?_⟩
  rw [hTw, hone]

end Langlands.RealCoveringGroups
