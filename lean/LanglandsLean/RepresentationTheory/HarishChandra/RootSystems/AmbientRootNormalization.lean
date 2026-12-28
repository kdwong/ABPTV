import LanglandsLean.AlgebraicGroups.RootData.DerivedCartan
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ReductiveRootNormalization

/-!
# Normalized root maps for the original ambient Cartan

The home node is `unitary_shimura.ambient_cartan_root_normalization`, in
`RepresentationTheory.HarishChandra`. The application is the reductive
normalization following ABPTV (4.3), p. 710.

The actual derived Cartan is obtained by taking the existing comap of the
original Cartan under the existing derived-ideal inclusion. Its Cartan and
triangularizability properties are proved from the original hypotheses.
Every original root restricts to a nonzero root there. The constructed Lie
homomorphism satisfies the original ambient root equations, and the sign
theorem also refers to that original root.

Central radical and the Cartan-involution hypotheses remain explicit.
This does not deduce them from the original algebraic group or identify
its algebraic coroot with the constructed Lie coroot.

## Conversion glossary

`LieSubalgebra.comap` is the literal intersection inside the original ideal.
The local homomorphisms use the existing ideal and subalgebra inclusions.
Restriction of a weight is ordinary composition with these inclusions;
its nonzero generalized eigenspace and nonvanishing are proved before it
is used as an element of Mathlib's existing root type.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open LieAlgebra LieModule Langlands.RootData

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasCentralRadical K L]
  (a : LieSubalgebra K L) [a.IsCartanSubalgebra]

theorem center_sup_derived_toSubmodule :
    (center K L).toSubmodule ⊔ (derivedSeries K L 1).toSubmodule = ⊤ := by
  rw [← LieSubmodule.sup_toSubmodule,
    (isCompl_center_derivedSeries (K := K) (L := L)).codisjoint.eq_top,
    LieSubmodule.top_toSubmodule]

local instance ambientDerivedCartan :
    (a.comap (derivedSeries K L 1).incl).IsCartanSubalgebra :=
  isCartanSubalgebra_comap_ideal a _ (center_sup_derived_toSubmodule (K := K) (L := L))

/-- The original Cartan intersects the actual derived ideal in a Cartan subalgebra; no second Cartan
is supplied.

Blueprint: unitary_shimura.ambient_cartan_root_normalization
-/
theorem isCartanSubalgebra_comap_derivedSeries :
    (a.comap (derivedSeries K L 1).incl).IsCartanSubalgebra := by
  infer_instance

local instance ambientDerivedKilling : IsKilling K (derivedSeries K L 1) :=
  isKilling_derivedSeries

local instance ambientDerivedTriangularizable [IsTriangularizable K a L] :
    IsTriangularizable K (a.comap (derivedSeries K L 1).incl) (derivedSeries K L 1) :=
  isTriangularizable_comap_ideal a _

omit [CharZero K] [HasCentralRadical K L] in
/-- Every root of the original Cartan vanishes on the original center.

Blueprint: unitary_shimura.ambient_cartan_root_normalization
-/
theorem root_apply_center_eq_zero (α : a.root) (z : a) (hz : (z : L) ∈ center K L) :
    α.1 z = 0 := by
  have he : toEnd K a L z = 0 := by
    ext y
    change ⁅(z : L), y⁆ = 0
    rw [← lie_skew, (mem_maxTrivSubmodule K L L z).mp hz y, neg_zero]
  exact Weight.apply_eq_zero_of_isNilpotent z ⟨1, by simpa only [pow_one] using he⟩ α.1

/-- Restriction of each nonzero root of the original Cartan gives a nonzero root of its actual
intersection with the derived ideal.

Blueprint: unitary_shimura.ambient_cartan_root_normalization
-/
theorem exists_root_comap_derivedSeries (α : a.root) :
    ∃ β : (a.comap (derivedSeries K L 1).incl).root,
      ∀ h : a.comap (derivedSeries K L 1).incl, β.1 h = α.1 ⟨h.1.1, h.2⟩ := by
  let D := derivedSeries K L 1
  let b := a.comap D.incl
  let χ : b → K := fun h ↦ α.1 ⟨h.1.1, h.2⟩
  have hχspace : genWeightSpace D χ ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := α.1.exists_ne_zero
    have hxD : x ∈ D := rootSpace_le_derivedSeries a (α.1 : a → K)
      (a.isNonZero_coe_root α) hx
    have hxr := mem_rootSpace_comap_ideal_of_mem a D
      (center_sup_derived_toSubmodule (K := K) (L := L)) (α.1 : a → K) ⟨x, hxD⟩ hx
    change (⟨x, hxD⟩ : D) ∈ genWeightSpace D χ at hxr
    intro hbot
    have hxzero : (⟨x, hxD⟩ : D) = 0 := by
      simpa only [hbot, LieSubmodule.mem_bot] using hxr
    exact hx0 (congrArg Subtype.val hxzero)
  have hχ : χ ≠ 0 := by
    intro hz
    apply a.isNonZero_coe_root α
    change (α.1 : a → K) = 0
    ext h
    obtain ⟨z, hzC, d, hd, heq⟩ := exists_mem_center_add_mem_cartan_comap a D
      (center_sup_derived_toSubmodule (K := K) (L := L)) h
    let zA : a := ⟨z, center_le_of_isCartanSubalgebra a hzC⟩
    let dA : a := ⟨(d : L), hd⟩
    have hh : h = zA + dA := Subtype.ext heq
    have hαz : α.1 zA = 0 := root_apply_center_eq_zero a α zA hzC
    have hαd : α.1 dA = 0 := congrFun hz (⟨d, hd⟩ : b)
    change (α.1 : a →ₗ[K] K) h = 0
    rw [hh, map_add]
    simp only [Weight.toLinear_apply, hαz, hαd, add_zero]
  let β : Weight K b D := ⟨χ, hχspace⟩
  have hβnz : β.IsNonZero := hχ
  have hβ : β ∈ b.root := by
    simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and] using hβnz
  exact ⟨⟨β, hβ⟩, fun _ ↦ rfl⟩

end Langlands.RealCoveringGroups

namespace Langlands.RealCoveringGroups

open LieAlgebra LieModule Langlands.RootData

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [HasCentralRadical ℝ L] (a : LieSubalgebra ℝ L)
  [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

local instance originalDerivedCartan :
    (a.comap (derivedSeries ℝ L 1).incl).IsCartanSubalgebra :=
  isCartanSubalgebra_comap_derivedSeries a

local instance originalDerivedKilling : IsKilling ℝ (derivedSeries ℝ L 1) :=
  isKilling_derivedSeries

local instance originalDerivedTriangularizable :
    IsTriangularizable ℝ (a.comap (derivedSeries ℝ L 1).incl) (derivedSeries ℝ L 1) :=
  isTriangularizable_comap_ideal a _

/-- Construct a normalized nonzero sl2 homomorphism for a root of the original ambient Cartan. The
derived Cartan and the restricted root are constructed from the original ones.

Blueprint: unitary_shimura.ambient_cartan_root_normalization
-/
theorem exists_ambient_cartan_root_sl2Hom (ϑ : L ≃ₗ⁅ℝ⁆ L)
    (hϑ : IsCartanInvolution (derivedLieEquiv ϑ))
    (ha : ∀ h : a, ϑ (h : L) = -(h : L)) (α : a.root) :
    ∃ β : (a.comap (derivedSeries ℝ L 1).incl).root,
      (∀ h : a.comap (derivedSeries ℝ L 1).incl, β.1 h = α.1 ⟨h.1.1, h.2⟩) ∧
      ∃ φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L,
        φ ≠ 0 ∧
        φ sl2H = ((IsKilling.coroot β.1 : derivedSeries ℝ L 1) : L) ∧
        φ sl2E ∈ weightSpace L (α.1 : a → ℝ) ∧
        ∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X) := by
  obtain ⟨β, hβ⟩ := exists_root_comap_derivedSeries a α
  have hb : ∀ h : a.comap (derivedSeries ℝ L 1).incl,
      derivedLieEquiv ϑ (h : derivedSeries ℝ L 1) = -(h : derivedSeries ℝ L 1) := by
    intro h
    exact Subtype.ext (ha ⟨h.1.1, h.2⟩)
  obtain ⟨φ, hφ, hH, hE, hτ⟩ :=
    exists_derived_cartan_root_sl2Hom (a.comap (derivedSeries ℝ L 1).incl) ϑ hϑ hb β
  refine ⟨β, hβ, φ, hφ, hH, ?_, hτ⟩
  let x : derivedSeries ℝ L 1 := ⟨φ sl2E, sl2Hom_mem_derivedSeries φ sl2E⟩
  have hx : x ∈ weightSpace (derivedSeries ℝ L 1)
      (fun h : a.comap (derivedSeries ℝ L 1).incl ↦ (α.1 : a →ₗ[ℝ] ℝ) ⟨h.1.1, h.2⟩) := by
    apply (mem_weightSpace (M := derivedSeries ℝ L 1) _ _).mpr
    intro h
    apply Subtype.ext
    have hh := (mem_weightSpace (M := L) _ _).mp hE h
    rw [hβ h] at hh
    exact hh
  exact (mem_weightSpace_comap_ideal_iff a (derivedSeries ℝ L 1)
    (center_sup_derived_toSubmodule (K := ℝ) (L := L)) (α.1 : a →ₗ[ℝ] ℝ)
    (root_apply_center_eq_zero a α) x).mp hx

/-- Two nonzero normalized homomorphisms for a root of the original ambient Cartan have compact
generators equal up to sign; no derived Cartan or restricted root is supplied.

Blueprint: unitary_shimura.ambient_cartan_root_normalization
-/
theorem ambient_cartan_root_generator_eq_or_eq_neg (ϑ : L ≃ₗ⁅ℝ⁆ L)
    (ha : ∀ h : a, ϑ (h : L) = -(h : L)) (α : a.root)
    (φ ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : φ ≠ 0) (hψ : ψ ≠ 0)
    (heφ : φ sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (heψ : ψ sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτφ : ∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X))
    (hτψ : ∀ X, ψ (sl2NegativeTranspose X) = ϑ (ψ X)) :
    normalizedRootGenerator ψ = normalizedRootGenerator φ ∨
      normalizedRootGenerator ψ = -normalizedRootGenerator φ := by
  obtain ⟨β, hβ⟩ := exists_root_comap_derivedSeries a α
  have hb : ∀ h : a.comap (derivedSeries ℝ L 1).incl,
      derivedLieEquiv ϑ (h : derivedSeries ℝ L 1) = -(h : derivedSeries ℝ L 1) := by
    intro h
    exact Subtype.ext (ha ⟨h.1.1, h.2⟩)
  have hφ' : φ sl2E ∈ weightSpace L (β.1 : a.comap (derivedSeries ℝ L 1).incl → ℝ) := by
    apply (mem_weightSpace (M := L) _ _).mpr
    intro h
    rw [hβ h]
    exact (mem_weightSpace (M := L) _ _).mp heφ ⟨h.1.1, h.2⟩
  have hψ' : ψ sl2E ∈ weightSpace L (β.1 : a.comap (derivedSeries ℝ L 1).incl → ℝ) := by
    apply (mem_weightSpace (M := L) _ _).mpr
    intro h
    rw [hβ h]
    exact (mem_weightSpace (M := L) _ _).mp heψ ⟨h.1.1, h.2⟩
  exact derived_cartan_root_generator_eq_or_eq_neg
    (a.comap (derivedSeries ℝ L 1).incl) ϑ hb β φ ψ hφ hψ hφ' hψ' hτφ hτψ

end Langlands.RealCoveringGroups
