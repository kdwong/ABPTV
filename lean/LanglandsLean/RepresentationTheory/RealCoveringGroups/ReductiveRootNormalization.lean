import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleRootNormalization
import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Lie.Reductive.Basic

/-!
# Reduction of root normalization to the derived Lie algebra

## Knowledge base

The home node is `unitary_shimura.semisimple_root_normalization`, in
`RepresentationTheory.RealCoveringGroups`. These are auxiliary reductions
for the normalization following ABPTV (4.3), p. 710, not a proof of the full
reductive root-rotation theorem.

The derived ideal is Mathlib's actual `LieAlgebra.derivedSeries K L 1`.
Nonzero generalized root spaces lie in it. The existing matrix sl2 is
perfect, so all its Lie homomorphisms factor uniquely through that ideal.
An actual Lie automorphism restricts to the same ideal, and the Cartan
intertwining condition is preserved by the restriction.

For a finite-dimensional characteristic-zero Lie algebra with central
solvable radical, the checked reductive decomposition gives a direct sum
of the actual center and derived ideal, and nondegeneracy of the intrinsic
Killing form on that ideal. Its central-complement proof uses the existing
adjoint Casimir, and requires no separate ideal-complement assumption.
Normalization in the original ideal then gives root homomorphisms into
the original ambient algebra, allowing a nonzero ambient center.
The central-radical and Cartan subalgebra comparisons from the original
algebraic group required by ABPTV remain separate assertions.

No replacement root space, ideal, Lie algebra, or bracket is introduced.
The restricted homomorphism and automorphism have values in the original
ideal, with its inherited operations and its existing inclusion.
-/

noncomputable section
open LieAlgebra LieModule
namespace Langlands.RealCoveringGroups

private theorem bracket_mem_derived {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (x y : L) : ⁅x, y⁆ ∈ derivedSeries K L 1 := by
  change ⁅x, y⁆ ∈ ⁅(⊤ : LieIdeal K L), ⊤⁆
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

/-- Every simultaneous root eigenspace for a nonzero function lies in the actual derived ideal.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem weightSpace_le_derivedSeries {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (a : LieSubalgebra K L) (χ : a → K) (hχ : χ ≠ 0) :
    (weightSpace L χ).toSubmodule ≤ (derivedSeries K L 1).toSubmodule := by
  obtain ⟨h, hh⟩ : ∃ h : a, χ h ≠ 0 := by
    by_contra! h
    exact hχ (funext h)
  intro x hx
  have he := (mem_weightSpace (M := L) χ x).mp hx h
  have hm : χ h • x ∈ derivedSeries K L 1 := by
    rw [← he]
    exact bracket_mem_derived (K := K) (h : L) x
  have hs := (derivedSeries K L 1).smul_mem (χ h)⁻¹ hm
  simpa [smul_smul, hh] using hs

/-- The existing real trace-zero matrix Lie algebra equals its derived ideal.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem sl2_derivedSeries_one_eq_top : derivedSeries ℝ (SpecialLinear.sl (Fin 2) ℝ) 1 = ⊤ := by
  apply top_unique
  intro X _
  have he : sl2E ∈ derivedSeries ℝ (SpecialLinear.sl (Fin 2) ℝ) 1 := by
    have hb := bracket_mem_derived (K := ℝ) sl2H sl2E
    rw [sl2_isSl2Triple.lie_h_e_smul ℝ] at hb
    have hs := (derivedSeries ℝ (SpecialLinear.sl (Fin 2) ℝ) 1).smul_mem (2⁻¹ : ℝ) hb
    simpa [smul_smul] using hs
  have hf : sl2F ∈ derivedSeries ℝ (SpecialLinear.sl (Fin 2) ℝ) 1 := by
    have hb := bracket_mem_derived (K := ℝ) sl2H sl2F
    rw [sl2_isSl2Triple.lie_lie_smul_f ℝ] at hb
    have hs := (derivedSeries ℝ (SpecialLinear.sl (Fin 2) ℝ) 1).smul_mem (-(2⁻¹ : ℝ)) hb
    norm_num [smul_neg, smul_smul] at hs
    exact hs
  have hh : sl2H ∈ derivedSeries ℝ (SpecialLinear.sl (Fin 2) ℝ) 1 := by
    rw [← sl2_isSl2Triple.lie_e_f]
    exact bracket_mem_derived (K := ℝ) sl2E sl2F
  have hX : X = X.val 0 0 • sl2H + X.val 0 1 • sl2E + X.val 1 0 • sl2F := by
    have ht := X.property
    change Matrix.trace X.val = 0 at ht
    have hdiag : X.val 1 1 = -X.val 0 0 := by
      have ht' : X.val 0 0 + X.val 1 1 = 0 := by
        simpa [Matrix.trace, Fin.sum_univ_two] using ht
      linarith
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2H, sl2E, sl2F, SpecialLinear.val_singleSubSingle,
        SpecialLinear.val_single, Matrix.single, hdiag]
  rw [hX]
  exact add_mem (add_mem ((derivedSeries ℝ _ 1).smul_mem _ hh)
    ((derivedSeries ℝ _ 1).smul_mem _ he)) ((derivedSeries ℝ _ 1).smul_mem _ hf)

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Every value of a Lie homomorphism from the existing real sl2 belongs to the actual derived ideal of its codomain.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem sl2Hom_mem_derivedSeries (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (X : SpecialLinear.sl (Fin 2) ℝ) : φ X ∈ derivedSeries ℝ L 1 := by
  apply (LieIdeal.derivedSeries_map_le (f := φ) 1)
  apply LieIdeal.mem_map
  simpa only [sl2_derivedSeries_one_eq_top] using (LieSubmodule.mem_top X)


/-- Every nonzero generalized root space for a nilpotent Lie subalgebra lies in the actual derived ideal. No diagonalizability or ambient semisimplicity is assumed.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem rootSpace_le_derivedSeries {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (a : LieSubalgebra K L) [LieRing.IsNilpotent a]
    (χ : a → K) (hχ : χ ≠ 0) :
    (rootSpace a χ).toSubmodule ≤ (derivedSeries K L 1).toSubmodule := by
  obtain ⟨h, hh⟩ : ∃ h : a, χ h ≠ 0 := by
    by_contra! h
    exact hχ (funext h)
  intro x hx
  obtain ⟨n, hn⟩ := (mem_genWeightSpace (M := L) χ x).mp hx h
  let T : Module.End K L := toEnd K a L h - χ h • 1
  change (T ^ n) x = 0 at hn
  have aux : ∀ n : ℕ, ∀ y : L, (T ^ n) y = 0 → y ∈ derivedSeries K L 1 := by
    intro n
    induction n with
    | zero =>
      intro y hy
      have hy0 : y = 0 := by simpa only [pow_zero, Module.End.one_apply] using hy
      exact hy0 ▸ (derivedSeries K L 1).zero_mem
    | succ n ih =>
      intro y hy
      have hTy : T y ∈ derivedSeries K L 1 := by
        apply ih
        simpa only [pow_succ, Module.End.mul_apply] using hy
      have he : χ h • y = ⁅(h : L), y⁆ - T y := by
        change χ h • y = ⁅(h : L), y⁆ - (⁅(h : L), y⁆ - χ h • y)
        abel
      have hm : χ h • y ∈ derivedSeries K L 1 := by
        rw [he]
        exact sub_mem (bracket_mem_derived (K := K) (h : L) y) hTy
      have hs := (derivedSeries K L 1).smul_mem (χ h)⁻¹ hm
      simpa [smul_smul, hh] using hs
  exact aux n x hn

/-- The homomorphism from sl2 to the actual derived ideal obtained by restricting the codomain of a given Lie homomorphism.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
def sl2HomDerived (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) :
    SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ derivedSeries ℝ L 1 where
  toFun X := ⟨φ X, sl2Hom_mem_derivedSeries φ X⟩
  map_add' X Y := Subtype.ext (φ.map_add X Y)
  map_smul' c X := Subtype.ext (φ.map_smul c X)
  map_lie' {X Y} := Subtype.ext (φ.map_lie X Y)

/-- Composing the derived-ideal homomorphism with the existing inclusion recovers the original homomorphism.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem sl2HomDerived_incl (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) :
    (derivedSeries ℝ L 1).incl.comp (sl2HomDerived φ) = φ := rfl

/-- The factorization of an sl2 homomorphism through the existing derived-ideal inclusion is unique.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem sl2HomDerived_eq_iff (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ derivedSeries ℝ L 1) :
    (derivedSeries ℝ L 1).incl.comp ψ = φ ↔ ψ = sl2HomDerived φ := by
  constructor
  · intro h
    apply LieHom.ext
    intro X
    exact Subtype.ext (DFunLike.congr_fun h X)
  · rintro rfl
    rfl

/-- Restriction of the codomain to the actual derived ideal preserves nonvanishing.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem sl2HomDerived_ne_zero_iff (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) :
    sl2HomDerived φ ≠ 0 ↔ φ ≠ 0 := by
  constructor
  · intro h hz
    apply h
    apply LieHom.ext
    intro X
    apply Subtype.ext
    change φ X = 0
    exact DFunLike.congr_fun hz X
  · intro h hz
    apply h
    apply LieHom.ext
    intro X
    exact congrArg (fun ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ derivedSeries ℝ L 1 ↦ (ψ X : L)) hz

/-- The restriction of an actual Lie automorphism to the actual derived ideal. The inverse is the restriction of the original inverse.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
def derivedLieEquiv {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (ϑ : L ≃ₗ⁅K⁆ L) : derivedSeries K L 1 ≃ₗ⁅K⁆ derivedSeries K L 1 where
  toFun x := ⟨ϑ x, (LieIdeal.derivedSeries_map_le (f := ϑ.toLieHom) 1)
    (LieIdeal.mem_map x.property)⟩
  invFun x := ⟨ϑ.symm x, (LieIdeal.derivedSeries_map_le (f := ϑ.symm.toLieHom) 1)
    (LieIdeal.mem_map x.property)⟩
  left_inv x := Subtype.ext (ϑ.symm_apply_apply x)
  right_inv x := Subtype.ext (ϑ.apply_symm_apply x)
  map_add' x y := Subtype.ext (ϑ.map_add x y)
  map_smul' c x := Subtype.ext (ϑ.map_smul c x)
  map_lie' {x y} := Subtype.ext (ϑ.map_lie x y)

/-- Restriction to the actual derived ideal preserves involutivity.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem derivedLieEquiv_involutive {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (ϑ : L ≃ₗ⁅K⁆ L) (hϑ : Function.Involutive ϑ) :
    Function.Involutive (derivedLieEquiv ϑ) :=
  fun x ↦ Subtype.ext (hϑ x)

/-- The original Cartan-intertwining identity is equivalent to that identity on the actual derived ideal.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem sl2HomDerived_cartan_iff (ϑ : L ≃ₗ⁅ℝ⁆ L)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) :
    (∀ X, sl2HomDerived φ (sl2NegativeTranspose X) =
      derivedLieEquiv ϑ (sl2HomDerived φ X)) ↔
    (∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X)) := by
  constructor
  · intro h X
    exact congrArg Subtype.val (h X)
  · intro h X
    exact Subtype.ext (h X)


/-- In a finite-dimensional characteristic-zero Lie algebra with central solvable radical, an ideal disjoint from the center has nondegenerate intrinsic Killing form. The structural disjointness is an explicit hypothesis.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem isKilling_ideal_of_disjoint_center {K L : Type*}
    [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [HasCentralRadical K L]
    (I : LieIdeal K L) (hI : Disjoint I (center K L)) : IsKilling K I := by
  let J : LieIdeal K L := I ⊓ I.killingCompl
  have hJ : IsSolvable J := by
    apply LieIdeal.isSolvable_of_killingForm_apply_lie_eq_zero
    intro x hx y hy
    have hyI : y ∈ I := (LieSubmodule.lie_le_left J J hy).1
    rw [LieModule.traceForm_comm]
    exact (LieIdeal.mem_killingCompl K L I).mp hx.2 y hyI
  have hJC : J ≤ center K L := by
    simpa only [radical_eq_center] using (LieIdeal.solvable_iff_le_radical K L J).mp hJ
  have hJ0 : J = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    have hxc := hJC hx
    have hxc' : x ∈ I ⊓ center K L := ⟨hx.1, hxc⟩
    simpa only [hI.eq_bot] using hxc'
  constructor
  apply le_bot_iff.mp
  intro x hx
  have hxJ : (x : L) ∈ J := by
    refine ⟨x.property, ?_⟩
    apply (LieIdeal.mem_killingCompl K L I).mpr
    intro y hy
    have hh := (LieIdeal.mem_killingCompl K I ⊤).mp hx ⟨y, hy⟩ (LieSubmodule.mem_top _)
    rw [LieIdeal.killingForm_eq] at hh
    exact hh
  have hx0 : (x : L) = 0 := by
    simpa only [hJ0, LieSubmodule.mem_bot] using hxJ
  exact Subtype.ext hx0


/-- An ideal which, together with the center, spans the Lie algebra contains its actual derived ideal.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem derivedSeries_le_of_center_sup_eq_top {K L : Type*}
    [Field K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (hI : center K L ⊔ I = ⊤) : derivedSeries K L 1 ≤ I := by
  change (derivedSeries K L 1).toSubmodule ≤ I.toSubmodule
  have hD : (derivedSeries K L 1).toSubmodule =
      Submodule.span K {⁅x, y⁆ | (x : L) (y : L)} := coe_derivedSeries_one_eq K L
  rw [hD]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, y, rfl⟩
  have hsup : (center K L).toSubmodule ⊔ I.toSubmodule = ⊤ := by
    rw [← LieSubmodule.sup_toSubmodule, hI, LieSubmodule.top_toSubmodule]
  have hx : x ∈ (center K L).toSubmodule ⊔ I.toSubmodule := by
    rw [hsup]
    exact Submodule.mem_top
  obtain ⟨z, hz, i, hi, rfl⟩ := Submodule.mem_sup.mp hx
  have hz' : ⁅y, z⁆ = 0 := (mem_maxTrivSubmodule K L L z).mp hz y
  rw [add_lie, ← lie_skew z y, hz', neg_zero, zero_add]
  exact lie_mem_left K L I i y hi

/-- If every actual Lie ideal has an ideal complement, the actual derived ideal is disjoint from the center.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem derivedSeries_disjoint_center_of_complemented {K L : Type*}
    [Field K] [LieRing L] [LieAlgebra K L] [ComplementedLattice (LieIdeal K L)] :
    Disjoint (derivedSeries K L 1) (center K L) := by
  obtain ⟨I, hI⟩ := exists_isCompl (center K L)
  exact hI.disjoint.symm.mono_left (derivedSeries_le_of_center_sup_eq_top I hI.codisjoint.eq_top)

/-- A finite-dimensional characteristic-zero Lie algebra with central radical and an ideal complement for every ideal has nondegenerate Killing form on its actual derived ideal.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem isKilling_derivedSeries_of_complemented {K L : Type*}
    [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [HasCentralRadical K L]
    [ComplementedLattice (LieIdeal K L)] : IsKilling K (derivedSeries K L 1) :=
  isKilling_ideal_of_disjoint_center _ derivedSeries_disjoint_center_of_complemented


/-- A finite-dimensional characteristic-zero Lie algebra with central solvable radical is the direct sum of its original center and actual derived ideal.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem isCompl_center_derivedSeries {K L : Type*}
    [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [HasCentralRadical K L] :
    IsCompl (center K L) (derivedSeries K L 1) :=
  TauCeti.isCompl_center_derivedSeries K L

/-- A finite-dimensional characteristic-zero Lie algebra with central solvable radical has nondegenerate intrinsic Killing form on its actual derived ideal, without an ideal-complement hypothesis.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem isKilling_derivedSeries {K L : Type*}
    [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [HasCentralRadical K L] :
    IsKilling K (derivedSeries K L 1) :=
  TauCeti.isKilling_derivedSeries

section Reductive

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [HasCentralRadical ℝ L]

local instance reductiveNormalizationDerivedKilling : IsKilling ℝ (derivedSeries ℝ L 1) :=
  isKilling_derivedSeries

variable (b : LieSubalgebra ℝ (derivedSeries ℝ L 1))
  [b.IsCartanSubalgebra] [IsTriangularizable ℝ b (derivedSeries ℝ L 1)]

/-- Normalize a root of a splitting Cartan in the actual derived ideal and include the resulting homomorphism in the original ambient algebra. The ambient center may be nonzero; nondegeneracy of the derived Killing form is deduced from the central radical.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem exists_derived_cartan_root_sl2Hom (ϑ : L ≃ₗ⁅ℝ⁆ L)
    (hϑ : IsCartanInvolution (derivedLieEquiv ϑ))
    (hb : ∀ h : b, derivedLieEquiv ϑ (h : derivedSeries ℝ L 1) = -(h : derivedSeries ℝ L 1))
    (α : b.root) :
    ∃ φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L,
      φ ≠ 0 ∧ φ sl2H = ((IsKilling.coroot α.1 : derivedSeries ℝ L 1) : L) ∧
      φ sl2E ∈ weightSpace L (α.1 : b → ℝ) ∧
      ∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X) := by
  obtain ⟨ψ, hψ, hh, he, hτ⟩ := exists_cartan_root_sl2Hom b (derivedLieEquiv ϑ) hϑ hb α
  refine ⟨(derivedSeries ℝ L 1).incl.comp ψ, ?_, ?_, ?_, ?_⟩
  · intro hz
    apply hψ
    apply LieHom.ext
    intro X
    exact Subtype.ext (DFunLike.congr_fun hz X)
  · exact congrArg Subtype.val hh
  · apply (mem_weightSpace (M := L) (α.1 : b → ℝ) _).mpr
    intro h
    exact congrArg Subtype.val ((mem_weightSpace (M := derivedSeries ℝ L 1) _ _).mp he h)
  · intro X
    exact congrArg Subtype.val (hτ X)

/-- Two nonzero ambient homomorphisms for the same actual derived-Cartan root, intertwining the actual automorphism, have compact generators equal up to sign. Their reduction to the derived ideal is proved, not assumed.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem derived_cartan_root_generator_eq_or_eq_neg (ϑ : L ≃ₗ⁅ℝ⁆ L)
    (hb : ∀ h : b, derivedLieEquiv ϑ (h : derivedSeries ℝ L 1) = -(h : derivedSeries ℝ L 1))
    (α : b.root) (φ ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : φ ≠ 0) (hψ : ψ ≠ 0)
    (heφ : φ sl2E ∈ weightSpace L (α.1 : b → ℝ))
    (heψ : ψ sl2E ∈ weightSpace L (α.1 : b → ℝ))
    (hτφ : ∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X))
    (hτψ : ∀ X, ψ (sl2NegativeTranspose X) = ϑ (ψ X)) :
    normalizedRootGenerator ψ = normalizedRootGenerator φ ∨
      normalizedRootGenerator ψ = -normalizedRootGenerator φ := by
  have heφD : sl2HomDerived φ sl2E ∈ weightSpace (derivedSeries ℝ L 1) (α.1 : b → ℝ) := by
    apply (mem_weightSpace (M := derivedSeries ℝ L 1) _ _).mpr
    intro h
    apply Subtype.ext
    exact (mem_weightSpace (M := L) _ _).mp heφ h
  have heψD : sl2HomDerived ψ sl2E ∈ weightSpace (derivedSeries ℝ L 1) (α.1 : b → ℝ) := by
    apply (mem_weightSpace (M := derivedSeries ℝ L 1) _ _).mpr
    intro h
    apply Subtype.ext
    exact (mem_weightSpace (M := L) _ _).mp heψ h
  have hs := cartan_root_generator_eq_or_eq_neg b (derivedLieEquiv ϑ) hb α
    (sl2HomDerived φ) (sl2HomDerived ψ)
    ((sl2HomDerived_ne_zero_iff φ).mpr hφ) ((sl2HomDerived_ne_zero_iff ψ).mpr hψ)
    heφD heψD ((sl2HomDerived_cartan_iff ϑ φ).mpr hτφ)
    ((sl2HomDerived_cartan_iff ϑ ψ).mpr hτψ)
  rcases hs with h | h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (congrArg Subtype.val h)

end Reductive


end Langlands.RealCoveringGroups
