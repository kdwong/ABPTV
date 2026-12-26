import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalCompactSingleEdgeMatrix
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCDoubleEdgeRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCBaseAdjacency
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixRootSystem
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearPetiteSphericalSign

/-! # Rank-two sign exclusions for prescribed compact type C rotations -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "R" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "KC" => symplecticOrthogonalSubgroup ι

attribute [local instance] LieRing.ofAssociativeRing


private theorem singleEdge_brackets_of_signs (X Y X' Y' : R)
    (hX : X' = X ∨ X' = -X) (hY : Y' = Y ∨ Y' = -Y)
    (h : ⁅X, ⁅X, Y⁆⁆ = -Y ∧ ⁅Y, ⁅X, Y⁆⁆ = X) :
    ⁅X', ⁅X', Y'⁆⁆ = -Y' ∧ ⁅Y', ⁅X', Y'⁆⁆ = X' := by
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
    simp only [neg_lie, lie_neg, neg_neg, h.1, h.2, and_self]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup ι)] [T2Space ↥(symplecticOrthogonalSubgroup ι)]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The compact type C rotations for the short difference roots
`e_i-e_j` and `e_j-e_k`, in either orientation, have no common negative
quarter eigenvector at level at most two.

Blueprint: unitary_shimura.classical_compact_single_edge_matrix
-/
theorem eq_zero_of_typeC_compactSingleEdge_exp_quarterRotations_neg
    (i j k : ι) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (α β : ℝ → KC)
    (hα : let X := symplecticMatrixRootVector (.inl i) (.inl j) -
        symplecticMatrixRootVector (.inl j) (.inl i)
      (∀ t, (α t).val.val = NormedSpace.exp (t • X)) ∨
      (∀ t, (α t).val.val = NormedSpace.exp ((-t) • X)))
    (hβ : let Y := symplecticMatrixRootVector (.inl j) (.inl k) -
        symplecticMatrixRootVector (.inl k) (.inl j)
      (∀ t, (β t).val.val = NormedSpace.exp (t • Y)) ∨
      (∀ t, (β t).val.val = NormedSpace.exp ((-t) • Y)))
    (hsα : ContMDiff 𝓘(ℝ, ℝ) I ∞ α) (hsβ : ContMDiff 𝓘(ℝ, ℝ) I ∞ β)
    (hα₀ : α 0 = 1) (hβ₀ : β 0 = 1)
    (ha : ∀ s t, α (s + t) = α s * α t) (hb : ∀ s t, β (s + t) = β s * β t)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hlα : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator α hα₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlβ : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator β hβ₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (v : V) (hvα : ρ (α (Real.pi / 2)) v = -v) (hvβ : ρ (β (Real.pi / 2)) v = -v) :
    v = 0 := by
  obtain ⟨D, hDi, hD⟩ := exists_typeC_compactMatrixLieDifferential hEntry
  have horient (γ : ℝ → KC) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1) (U : R)
      (h : (∀ t, (γ t).val.val = NormedSpace.exp (t • U)) ∨
        (∀ t, (γ t).val.val = NormedSpace.exp ((-t) • U))) :
      D (rootCompactGenerator γ h0) = U ∨ D (rootCompactGenerator γ h0) = -U := by
    rcases h with h | h
    · exact Or.inl (typeC_tangent_eq_of_curve_matrix_exp D hD γ hs h0 U h)
    · exact Or.inr (typeC_tangent_eq_of_curve_matrix_exp D hD γ hs h0 (-U) (fun t ↦ by
        simpa only [neg_smul, smul_neg] using h t))
  have h := singleEdge_brackets_of_signs _ _ _ _
    (horient α hsα hα₀ _ hα) (horient β hsβ hβ₀ _ hβ)
    (typeC_compactSingleEdge_matrix_brackets i j k hij hjk hik)
  have hαp := typeC_shortDifferenceRotation_two_pi i j hij α hα₀ ha hα
  have hβp := typeC_shortDifferenceRotation_two_pi j k hjk β hβ₀ hb hβ
  refine eq_zero_of_compactA2_quarterRotations_neg hV ρ hρ α β hsα hsβ hα₀ hβ₀
    ha hb hαp hβp hlα hlβ ⟨hDi ?_, hDi ?_⟩ v hvα hvβ
  · simpa only [D.map_lie, map_neg] using h.1
  · simpa only [D.map_lie] using h.2

end

open Matrix LieAlgebra LieModule
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "SMat" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "Sp" => (Matrix.symplecticGroup ι ℝ : Type _)
local notation "KC" => symplecticOrthogonalSubgroup ι

variable {EG HG G EK HK K EC HC : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K] [CompactSpace K]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC] [CompleteSpace EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC} [IC.Boundaryless]
  [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace HC ↥(symplecticOrthogonalSubgroup ι)]
  [LieGroup IC ∞ ↥(symplecticOrthogonalSubgroup ι)] [T2Space ↥(symplecticOrthogonalSubgroup ι)]

local notation "𝔤" => GroupLieAlgebra IG G
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp ι ℝ

attribute [local instance] finiteDimensionalGroupLieAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
omit [BoundarylessManifold IG G] [T2Space G] in
/-- If two prescribed roots have the type C coordinates (e_i-e_j,2e_i),
the projected compact quarter rotations have no common negative eigenvector
in a smooth representation of level at most two.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem eq_zero_of_typeC_prescribedDoubleEdge_quarterRotations_neg_of_matrix_exponential
    (i j : ι) (hij : i ≠ j)
    (hEntry : ∀ p q, ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hd : ∀ H ∈ a, (d H : SMat).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (α β : a.root)
    (hα : (∀ H : a, α.1 H = (d H : SMat) (.inl i) (.inl i) - (d H : SMat) (.inl j) (.inl j)) ∨
      (∀ H : a, α.1 H = (d H : SMat) (.inl j) (.inl j) - (d H : SMat) (.inl i) (.inl i)))
    (hβ : ∀ H : a, β.1 H = (d H : SMat) (.inl i) (.inl i) -
      (-(d H : SMat) (.inl i) (.inl i)))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t, (η α t).val.val = NormedSpace.exp
      (t • (d (normalizedRootGenerator (φ α)) : SMat)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (η α))
    (h0 : ∀ α, η α 0 = 1)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := IC) hV ρ)
    (hl : HasRepresentationLevelAtMost hV ρ hρ
      (fun α ↦ rootCompactGenerator (I := IC) (η α) (h0 α)) 2)
    (v : V) (hvα : ρ (η α (Real.pi / 2)) v = -v) (hvβ : ρ (η β (Real.pi / 2)) v = -v) :
    v = 0 := by
  have hm (α : a.root) (s t : ℝ) : η α (s + t) = η α s * η α t :=
    symplecticCompactMatrixExponential_add (η α) _ (hη α) s t
  let X := symplecticMatrixRootVector (.inl i) (.inl j) -
    symplecticMatrixRootVector (.inl j) (.inl i)
  have hexpα : (∀ t, (η α t).val.val = NormedSpace.exp (t • X)) ∨
      (∀ t, (η α t).val.val = NormedSpace.exp ((-t) • X)) := by
    rcases hα with h | h
    · exact typeCPrescribedRootRotation_eq_exp_at_positions_of_matrix_exponential
        b d a hd θ hθ hθi hneg α (φ α) (hφ α) (η α) (hη α)
        (.inl i) (.inl j) (fun he ↦ hij (Sum.inl.inj he)) h
    · have he := typeCPrescribedRootRotation_eq_exp_at_positions_of_matrix_exponential
        b d a hd θ hθ hθi hneg α (φ α) (hφ α) (η α) (hη α)
        (.inl j) (.inl i) (fun he ↦ hij.symm (Sum.inl.inj he)) h
      have hX : symplecticMatrixRootVector (.inl j) (.inl i) -
          symplecticMatrixRootVector (.inl i) (.inl j) = -X := by simp [X, neg_sub]
      dsimp only at he
      rw [hX] at he
      rcases he with he | he
      · exact Or.inr (fun t ↦ by simpa only [smul_neg, neg_smul] using he t)
      · exact Or.inl (fun t ↦ by simpa only [smul_neg, neg_smul, neg_neg] using he t)
  have hexpβ := typeCPrescribedRootRotation_eq_exp_at_positions_of_matrix_exponential
    b d a hd θ hθ hθi hneg β (φ β) (hφ β) (η β) (hη β)
    (.inl i) (.inr i) (by simp) hβ
  exact eq_zero_of_typeC_compactDoubleEdge_exp_quarterRotations_neg i j hij hEntry
    (η α) (η β) hexpα hexpβ (hs α) (hs β) (h0 α) (h0 β) (hm α) (hm β)
    hV ρ hρ (hl.2 α) (hl.2 β) v hvα hvβ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
omit [BoundarylessManifold IG G] [T2Space G] in
/-- If two prescribed roots have the type C coordinates `e_i-e_j` and
`e_j-e_k`, the projected compact quarter rotations have no common negative
eigenvector in a smooth representation of level at most two.

Blueprint: unitary_shimura.classical_compact_single_edge_matrix
-/
theorem eq_zero_of_typeC_prescribedSingleEdge_quarterRotations_neg_of_matrix_exponential
    (i j k : ι) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hEntry : ∀ p q, ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hd : ∀ H ∈ a, (d H : SMat).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (α β : a.root)
    (hα : ∀ H : a, α.1 H = (d H : SMat) (.inl i) (.inl i) - (d H : SMat) (.inl j) (.inl j))
    (hβ : ∀ H : a, β.1 H = (d H : SMat) (.inl j) (.inl j) - (d H : SMat) (.inl k) (.inl k))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t, (η α t).val.val = NormedSpace.exp
      (t • (d (normalizedRootGenerator (φ α)) : SMat)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (η α))
    (h0 : ∀ α, η α 0 = 1)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := IC) hV ρ)
    (hl : HasRepresentationLevelAtMost hV ρ hρ
      (fun α ↦ rootCompactGenerator (I := IC) (η α) (h0 α)) 2)
    (v : V) (hvα : ρ (η α (Real.pi / 2)) v = -v) (hvβ : ρ (η β (Real.pi / 2)) v = -v) :
    v = 0 := by
  have hm (α : a.root) (s t : ℝ) : η α (s + t) = η α s * η α t :=
    symplecticCompactMatrixExponential_add (η α) _ (hη α) s t
  have hexpα := typeCPrescribedRootRotation_eq_exp_at_positions_of_matrix_exponential
    b d a hd θ hθ hθi hneg α (φ α) (hφ α) (η α) (hη α)
    (.inl i) (.inl j) (fun he ↦ hij (Sum.inl.inj he)) hα
  have hexpβ := typeCPrescribedRootRotation_eq_exp_at_positions_of_matrix_exponential
    b d a hd θ hθ hθi hneg β (φ β) (hφ β) (η β) (hη β)
    (.inl j) (.inl k) (fun he ↦ hjk (Sum.inl.inj he)) hβ
  exact eq_zero_of_typeC_compactSingleEdge_exp_quarterRotations_neg i j k hij hjk hik hEntry
    (η α) (η β) hexpα hexpβ (hs α) (hs β) (h0 α) (h0 β) (hm α) (hm β)
    hV ρ hρ (hl.2 α) (hl.2 β) v hvα hvβ

section OrderedBase

omit [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

variable {n : ℕ} [TopologicalSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [ChartedSpace HC ↥(symplecticOrthogonalSubgroup (Fin n))]
  [LieGroup IC ∞ ↥(symplecticOrthogonalSubgroup (Fin n))]
  [T2Space ↥(symplecticOrthogonalSubgroup (Fin n))]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3300000 in
/-- For the ordered diagonal symplectic base, every adjacent pair of
projected prescribed quarter rotations excludes a common negative
eigenvector at level at most two.

Blueprint: unitary_shimura.symplectic_matrix_root_system
-/
theorem exists_typeC_base_prescribed_quarter_exclusion_of_matrix_exponential
    (hEntry : ∀ p q, ContMDiff IC 𝓘(ℝ, ℝ) ∞
      (fun g : symplecticOrthogonalSubgroup (Fin n) ↦ g.val.val p q))
    (b : K →* G)
    (d : 𝔤 ≃ₗ⁅ℝ⁆ LieAlgebra.Symplectic.sp (Fin n) ℝ)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hd : ∀ H : 𝔤, H ∈ a ↔ (d H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → symplecticOrthogonalSubgroup (Fin n))
    (hη : ∀ α t, (η α t).val.val = NormedSpace.exp
      (t • (d (normalizedRootGenerator (φ α)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (η α)) (h0 : ∀ α, η α 0 = 1) :
    let P := IsKilling.rootSystem a
    IsEmpty P.EmbeddedG2 ∧ ∃ (B : P.Base) (s : B.support ≃ Fin n),
      (∀ i j, B.cartanMatrix i j = CartanMatrix.C n (s i) (s j)) ∧
      (∀ (i : B.support) (H : a),
        i.val.val H =
          if ((s i : Fin n) : ℕ) + 1 < n then
            (d H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (.inl (s i)) (.inl (s i)) -
              (d H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
                (.inl (Order.succ (s i))) (.inl (Order.succ (s i)))
          else (d H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (.inl (s i)) (.inl (s i)) +
            (d H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (.inl (s i)) (.inl (s i))) ∧
      ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
        (hV : Module.Finite ℂ V) (ρ : Representation ℂ (symplecticOrthogonalSubgroup (Fin n)) V)
        (hρ : IsSmoothFiniteRepresentation (I := IC) hV ρ),
        HasRepresentationLevelAtMost hV ρ hρ
          (fun α ↦ rootCompactGenerator (I := IC) (η α) (h0 α)) 2 →
      ∀ (α β : B.support), AreAdjacentRoots P α β → ∀ v : V,
        ρ (η α (Real.pi / 2)) v = -v → ρ (η β (Real.pi / 2)) v = -v → v = 0 := by
  obtain ⟨hG2, B, s, hcart, hcoord⟩ := exists_based_typeC_coordinates_of_symplecticLieEquiv a d hd
  refine ⟨hG2, B, s, hcart, hcoord, ?_⟩
  intro W _ _ _ _ hV ρ hρ hl
  let c (i : Fin n) (H : a) := (d H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (.inl i) (.inl i)
  have hpair (α β : B.support) (hab : ((s α : Fin n) : ℕ) + 1 = (s β : Fin n))
      (v : W) (hva : ρ (η α (Real.pi / 2)) v = -v)
      (hvb : ρ (η β (Real.pi / 2)) v = -v) : v = 0 := by
    have ha : ((s α : Fin n) : ℕ) + 1 < n := hab ▸ (s β).isLt
    have hne : s α ≠ s β := fun h ↦ by
      have he := congrArg Fin.val h
      omega
    have hsucc : Order.succ (s α) = s β :=
      Fin.ext ((Fin.val_orderSucc_of_lt ha).trans hab)
    have ha' (H : a) : α.val.val H = c (s α) H - c (s β) H := by
      simpa only [if_pos ha, hsucc] using hcoord α H
    by_cases hb : ((s β : Fin n) : ℕ) + 1 < n
    · have hk := Fin.val_orderSucc_of_lt hb
      have hbk : s β ≠ Order.succ (s β) := fun h ↦ by
        have he := congrArg Fin.val h
        omega
      have hak : s α ≠ Order.succ (s β) := fun h ↦ by
        have he := congrArg Fin.val h
        omega
      have hb' (H : a) : β.val.val H = c (s β) H - c (Order.succ (s β)) H := by
        simpa only [if_pos hb] using hcoord β H
      exact eq_zero_of_typeC_prescribedSingleEdge_quarterRotations_neg_of_matrix_exponential (s α) (s β)
        (Order.succ (s β)) hne hbk hak hEntry b d a (fun H hH ↦ (hd H).mp hH)
        θ hθ hθi hneg α β ha' hb' φ hφ η hη hs h0 hV ρ hρ hl v hva hvb
    · have hb' (H : a) : β.val.val H = c (s β) H - (-c (s β) H) := by
        simpa only [if_neg hb, sub_neg_eq_add] using hcoord β H
      exact eq_zero_of_typeC_prescribedDoubleEdge_quarterRotations_neg_of_matrix_exponential (s β) (s α)
        hne.symm hEntry b d a (fun H hH ↦ (hd H).mp hH)
        θ hθ hθi hneg α β (Or.inr ha') hb' φ hφ η hη hs h0 hV ρ hρ hl v hva hvb
  intro α β hab v hva hvb
  rcases typeC_adjacent_indices_consecutive s hcart α β hab with h | h
  · exact hpair α β h v hva hvb
  · exact hpair β α h v hvb hva

end OrderedBase

end Langlands.RealCoveringGroups
