import LanglandsLean.RepresentationTheory.RealCoveringGroups.PairedNegativeClifford

/-! # The even Clifford action is the commutant of exterior parity -/

noncomputable section

open CliffordAlgebra Module LinearMap

namespace Langlands.RealCoveringGroups

variable {M V : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]

/-- In a complex Clifford algebra, the fixed points of the grade
involution form precisely the even Clifford subalgebra. -/
theorem cliffordInvolute_eq_self_iff_mem_even (Q : QuadraticForm ℂ M)
    (x : CliffordAlgebra Q) : CliffordAlgebra.involute x = x ↔ x ∈ CliffordAlgebra.even Q := by
  constructor
  · intro h
    have hx : x ∈ CliffordAlgebra.evenOdd Q 0 ⊔ CliffordAlgebra.evenOdd Q 1 := by
      rw [(CliffordAlgebra.evenOdd_isCompl Q).sup_eq_top]
      trivial
    obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp hx
    have ha : u + -v = u + v := calc
      _ = CliffordAlgebra.involute u + CliffordAlgebra.involute v := by
        rw [CliffordAlgebra.involute_eq_of_mem_even hu, CliffordAlgebra.involute_eq_of_mem_odd hv]
      _ = CliffordAlgebra.involute (u + v) := (map_add _ _ _).symm
      _ = _ := by rw [he, h]
    have hv' : -v = v := add_left_cancel ha
    have ht : (2 : ℂ) • v = 0 := by
      rw [two_smul]
      exact (congrArg (fun z ↦ v + z) hv'.symm).trans (by simp)
    have hv₀ : v = 0 := (smul_eq_zero.mp ht).resolve_left (by norm_num)
    rw [hv₀, add_zero] at he
    exact he ▸ hu
  · exact CliffordAlgebra.involute_eq_of_mem_even

local notation "E" => ExteriorAlgebra ℂ V
local notation "P" => (exteriorParity : Module.End ℂ E)

/-- In the paired exterior realization the Clifford grade involution
is conjugation by the exterior grade involution. -/
theorem cliffordExteriorAction_map_involute (Q : QuadraticForm ℂ M)
    (a : M →ₗ[ℂ] V) (d : M →ₗ[ℂ] Module.Dual ℂ V)
    (hQ : ∀ x, Q x = d x (a x) - (0 : M →ₗ[ℂ] ℂ) x ^ 2)
    (x : CliffordAlgebra Q) :
    let F := cliffordSpinExteriorAction Q a d 0 hQ
    F (CliffordAlgebra.involute x) = P * F x * P := by
  intro F
  let p := (CliffordAlgebra.involuteEquiv (Q := (0 : QuadraticForm ℂ V))).toLinearEquiv
  have hF (v : M) : F (CliffordAlgebra.ι Q v) = exteriorCreationContraction (a v) (d v) := by
    change cliffordSpinExteriorAction Q a d 0 hQ (CliffordAlgebra.ι Q v) = _
    simp [cliffordSpinExteriorAction_ι]
  have h : F.comp CliffordAlgebra.involute = (p.conjAlgEquiv ℂ).toAlgHom.comp F := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change F (CliffordAlgebra.involute (CliffordAlgebra.ι Q v)) =
      P * F (CliffordAlgebra.ι Q v) * P
    rw [CliffordAlgebra.involute_ι, map_neg, hF]
    apply LinearMap.ext
    intro z
    change -exteriorCreationContraction (a v) (d v) z =
      exteriorParity (exteriorCreationContraction (a v) (d v) (exteriorParity z))
    rw [exteriorParity_creationContraction]
    exact congrArg (fun y ↦ -exteriorCreationContraction (a v) (d v) y)
      (CliffordAlgebra.involute_involute z).symm
  exact DFunLike.congr_fun h x

variable (I : Type*) [Fintype I] [LinearOrder I]

local notation "Q" => QuadraticMap.weightedSumSquares ℂ (fun _ : I ⊕ I ↦ (-1 : ℂ))
local notation "S" => ExteriorAlgebra ℂ (I → ℂ)
local notation "J" => (exteriorParity : Module.End ℂ S)

/-- Under the full even-dimensional Clifford realization, an element
belongs to the even subalgebra exactly when its exterior operator
commutes with exterior parity. -/
theorem pairedNegativeClifford_even_iff_commute (x : CliffordAlgebra Q) :
    x ∈ CliffordAlgebra.even Q ↔ Commute J (pairedNegativeCliffordExteriorEquiv I x) := by
  let F := pairedNegativeCliffordExteriorEquiv I
  change x ∈ CliffordAlgebra.even Q ↔ Commute J (F x)
  have hinv : F (CliffordAlgebra.involute x) = J * F x * J := by
    change pairedNegativeCliffordExteriorAction I (CliffordAlgebra.involute x) =
      J * pairedNegativeCliffordExteriorAction I x * J
    unfold pairedNegativeCliffordExteriorAction
    exact cliffordExteriorAction_map_involute _ _ _ _ x
  have hJ : J * J = 1 := LinearMap.ext CliffordAlgebra.involute_involute
  rw [← cliffordInvolute_eq_self_iff_mem_even, ← F.injective.eq_iff, hinv]
  constructor
  · intro h
    change J * F x = F x * J
    have e := congrArg (fun a : Module.End ℂ S ↦ a * J) h
    rwa [mul_assoc (J * F x), hJ, mul_one] at e
  · intro h
    rw [h.eq, mul_assoc, hJ, mul_one]

end Langlands.RealCoveringGroups
