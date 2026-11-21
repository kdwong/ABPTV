import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinNormalizedProducts
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinVectorAction

/-! # Spin groups of orthogonal summands

The inclusions of quadratic summands induce homomorphisms on the
original Clifford spin groups. Each homomorphism acts by the given
spin action on its own summand and fixes vectors in the orthogonal
summand. The two spin images commute.
-/

noncomputable section

open CliffordAlgebra

namespace Langlands.ClassicalAndExceptionalGroups

variable {U V W : Type*}
  [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]
  {Q : QuadraticForm ℝ U} {P : QuadraticForm ℝ V} {R : QuadraticForm ℝ W}

private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

/-- A quadratic vector of value plus or minus one gives the scalar
minus one in the corresponding real spin group. -/
theorem neg_one_mem_spinGroup_of_unit (a : U) (ha : Q a = 1 ∨ Q a = -1) :
    (-1 : CliffordAlgebra Q) ∈ spinGroup Q := by
  rcases ha with ha | ha
  · have h := vector_product_mem_spinGroup Q [-a, a] (by simp [ha])
      (by change Even 2; decide) (by simp [ha])
    simpa [map_neg, neg_mul, CliffordAlgebra.ι_sq_scalar, ha] using h
  · have h := vector_product_mem_spinGroup Q [a, a] (by simp [ha])
      (by change Even 2; decide) (by simp [ha])
    simpa [CliffordAlgebra.ι_sq_scalar, ha] using h

/-- The nonidentity scalar in a real spin group. -/
def spinScalarNegOne (a : U) (ha : Q a = 1 ∨ Q a = -1) : spinGroup Q :=
  ⟨-1, neg_one_mem_spinGroup_of_unit a ha⟩

@[simp] theorem coe_spinScalarNegOne (a : U) (ha : Q a = 1 ∨ Q a = -1) :
    (spinScalarNegOne a ha : CliffordAlgebra Q) = -1 := rfl

theorem spinScalarNegOne_ne_one (a : U) (ha : Q a = 1 ∨ Q a = -1) :
    spinScalarNegOne a ha ≠ 1 := by
  intro h
  have he : (-1 : CliffordAlgebra Q) = 1 := congrArg Subtype.val h
  have hs : (-1 : ℝ) = 1 := (algebraMap ℝ (CliffordAlgebra Q)).injective (by simpa using he)
  norm_num at hs

theorem spinScalarNegOne_mul_self (a : U) (ha : Q a = 1 ∨ Q a = -1) :
    spinScalarNegOne a ha * spinScalarNegOne a ha = 1 :=
  Subtype.ext (by change (-1 : CliffordAlgebra Q) * -1 = 1; simp)

theorem spinVectorAction_scalarNegOne (a : U) (ha : Q a = 1 ∨ Q a = -1) :
    spinVectorAction Q (spinScalarNegOne a ha) = 1 := by
  let z := spinScalarNegOne a ha
  have hzinv : z⁻¹ = z := inv_eq_of_mul_eq_one_right (spinScalarNegOne_mul_self a ha)
  apply Units.ext
  apply LinearMap.ext
  intro v
  apply clifford_ι_injective Q
  rw [ι_spinVectorAction, hzinv]
  change (-1 : CliffordAlgebra Q) * CliffordAlgebra.ι Q v * (-1) = CliffordAlgebra.ι Q v
  simp

private theorem clifford_map_vector_prod (f : Q →qᵢ R) (l : List U) :
    CliffordAlgebra.map f (l.map (CliffordAlgebra.ι Q)).prod =
      ((l.map f).map (CliffordAlgebra.ι R)).prod := by
  rw [map_list_prod, List.map_map, List.map_map]
  simp only [CliffordAlgebra.map_apply_ι, Function.comp_def]

/-- A quadratic isometry induces a homomorphism on the spin subgroups
of the two Clifford algebras. -/
def spinMap (f : Q →qᵢ R) : spinGroup Q →* spinGroup R where
  toFun x := ⟨CliffordAlgebra.map f x, by
    obtain ⟨l, hunit, heven, hnorm, hx⟩ :=
      exists_normalized_vector_product_of_spinGroup Q x
    have hvalue : (l.map f).map R = l.map Q := by
      rw [List.map_map]
      congr 1
      funext v
      exact f.map_app v
    rw [hx, clifford_map_vector_prod]
    refine vector_product_mem_spinGroup R (l.map f) ?_ ?_ (by rwa [hvalue])
    · rintro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      rw [f.map_app]
      rcases hunit u hu with h | h <;> simp [h]
    · simpa only [List.length_map] using heven⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ (x : CliffordAlgebra Q) y)

@[simp] theorem coe_spinMap (f : Q →qᵢ R) (x : spinGroup Q) :
    (spinMap f x : CliffordAlgebra R) = CliffordAlgebra.map f x := rfl

section Topology

variable [TopologicalSpace (CliffordAlgebra Q)] [IsModuleTopology ℝ (CliffordAlgebra Q)]
  [TopologicalSpace (CliffordAlgebra R)] [IsModuleTopology ℝ (CliffordAlgebra R)]

/-- The homomorphism is continuous for the inherited Clifford topologies. -/
theorem continuous_spinMap (f : Q →qᵢ R) : Continuous (spinMap f) := by
  let : ContinuousAdd (CliffordAlgebra R) := IsModuleTopology.toContinuousAdd ℝ _
  exact ((IsModuleTopology.continuous_of_linearMap
    (CliffordAlgebra.map f).toLinearMap).comp continuous_subtype_val).subtype_mk _

end Topology

/-- The spin action is natural on vectors in the image of the
quadratic isometry. -/
theorem spinVectorAction_spinMap (f : Q →qᵢ R) (x : spinGroup Q) (v : U) :
    (spinVectorAction R (spinMap f x) : Module.End ℝ W) (f v) =
      f ((spinVectorAction Q x : Module.End ℝ U) v) := by
  apply clifford_ι_injective R
  have h := congrArg (CliffordAlgebra.map f) (ι_spinVectorAction Q x v)
  simp only [map_mul, CliffordAlgebra.map_apply_ι, ← coe_spinMap, map_inv] at h
  exact (ι_spinVectorAction R (spinMap f x) (f v)).trans h.symm

private theorem clifford_prod_mul_orthogonal_vector (f : Q →qᵢ R) (l : List U) (v : W)
    (h : ∀ u ∈ l, R.IsOrtho (f u) v) :
    ((l.map f).map (CliffordAlgebra.ι R)).prod * CliffordAlgebra.ι R v =
      (-1 : ℝ) ^ l.length •
        (CliffordAlgebra.ι R v * ((l.map f).map (CliffordAlgebra.ι R)).prod) := by
  induction l with
  | nil => simp
  | cons u l ih =>
    have hu := h u List.mem_cons_self
    have hl := ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
    have hs := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho hu
    let U := CliffordAlgebra.ι R (f u)
    let V := CliffordAlgebra.ι R v
    let P := ((l.map f).map (CliffordAlgebra.ι R)).prod
    change (U * P) * V = (-1 : ℝ) ^ (l.length + 1) • (V * (U * P))
    calc
      (U * P) * V = U * (P * V) := mul_assoc _ _ _
      _ = (-1 : ℝ) ^ l.length • ((U * V) * P) := by
        change U * (((l.map f).map (CliffordAlgebra.ι R)).prod * CliffordAlgebra.ι R v) = _
        rw [hl, mul_smul_comm, mul_assoc]
      _ = _ := by
        change (-1 : ℝ) ^ l.length •
          ((CliffordAlgebra.ι R (f u) * CliffordAlgebra.ι R v) * P) = _
        rw [hs, neg_mul, mul_assoc, smul_neg, pow_succ, mul_neg, mul_one, neg_smul]

private theorem commute_spinMap_vector_of_orthogonal (f : Q →qᵢ R) (x : spinGroup Q) (v : W)
    (h : ∀ u, R.IsOrtho (f u) v) :
    Commute (spinMap f x : CliffordAlgebra R) (CliffordAlgebra.ι R v) := by
  obtain ⟨l, _, heven, _, hx⟩ := exists_normalized_vector_product_of_spinGroup Q x
  change CliffordAlgebra.map f x * CliffordAlgebra.ι R v =
    CliffordAlgebra.ι R v * CliffordAlgebra.map f x
  rw [hx, clifford_map_vector_prod, clifford_prod_mul_orthogonal_vector f l v (fun u _ ↦ h u),
    heven.neg_one_pow, one_smul]

/-- A spin element from a quadratic summand fixes every vector
orthogonal to that summand. -/
theorem spinVectorAction_spinMap_eq_self_of_orthogonal
    (f : Q →qᵢ R) (x : spinGroup Q) (v : W) (h : ∀ u, R.IsOrtho (f u) v) :
    (spinVectorAction R (spinMap f x) : Module.End ℝ W) v = v := by
  apply clifford_ι_injective R
  rw [ι_spinVectorAction, (commute_spinMap_vector_of_orthogonal f x v h).eq, mul_assoc]
  rw [show (spinMap f x : CliffordAlgebra R) *
    ((spinMap f x)⁻¹ : spinGroup R) = 1 from congrArg Subtype.val (mul_inv_cancel (spinMap f x)),
    mul_one]

/-- The spin images of orthogonal subspaces commute in the spin group
of the ambient quadratic form. -/
theorem spinMap_commute_of_orthogonal (f : Q →qᵢ R) (g : P →qᵢ R)
    (h : ∀ u v, R.IsOrtho (f u) (g v)) (x : spinGroup Q) (y : spinGroup P) :
    Commute (spinMap f x) (spinMap g y) := by
  apply Subtype.ext
  obtain ⟨l, hunit, heven, hnorm, hy⟩ := exists_normalized_vector_product_of_spinGroup P y
  change (spinMap f x : CliffordAlgebra R) * CliffordAlgebra.map g y =
    CliffordAlgebra.map g y * (spinMap f x : CliffordAlgebra R)
  rw [hy, clifford_map_vector_prod]
  change Commute (spinMap f x : CliffordAlgebra R) ((l.map g).map (CliffordAlgebra.ι R)).prod
  clear hy hunit heven hnorm
  induction l with
  | nil => exact Commute.one_right _
  | cons v l ih =>
    exact (commute_spinMap_vector_of_orthogonal f x (g v) (fun u ↦ h u v)).mul_right ih

/-- Multiplication of the two commuting images gives the natural
homomorphism from the product of the two spin groups. -/
def spinOrthogonalProductHom (f : Q →qᵢ R) (g : P →qᵢ R)
    (h : ∀ u v, R.IsOrtho (f u) (g v)) : spinGroup Q × spinGroup P →* spinGroup R where
  toFun x := spinMap f x.1 * spinMap g x.2
  map_one' := by simp
  map_mul' x y := by
    change spinMap f (x.1 * y.1) * spinMap g (x.2 * y.2) =
      (spinMap f x.1 * spinMap g x.2) * (spinMap f y.1 * spinMap g y.2)
    rw [map_mul, map_mul]
    exact (spinMap_commute_of_orthogonal f g h y.1 x.2).mul_mul_mul_comm _ _

end Langlands.ClassicalAndExceptionalGroups
