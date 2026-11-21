import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAPairedPlaneMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalPairedPlaneCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicReindex
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAConsecutivePairing

/-! # Individual spherical irreducibility for the consecutive type A rotations

The home node is `unitary_shimura.type_a_spherical_petite_realization`.
-/

noncomputable section

open Matrix Module Representation LieAlgebra.Orthogonal
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

private def evenPairedOrdering (l : ℕ) : Fin l ⊕ Fin l → ℝ :=
  Sum.elim (fun i ↦ -((i.val : ℝ) + 1)) (fun i ↦ (i.val : ℝ) + 1)

private theorem evenPairedOrdering_injective (l : ℕ) : Function.Injective (evenPairedOrdering l) := by
  rintro (i | i) (j | j) h
  · refine congrArg Sum.inl (Fin.ext ?_)
    change -((i.val : ℝ) + 1) = -((j.val : ℝ) + 1) at h
    exact_mod_cast (show (i.val : ℝ) = (j.val : ℝ) by linarith)
  · change -((i.val : ℝ) + 1) = (j.val : ℝ) + 1 at h
    linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val]
  · change (i.val : ℝ) + 1 = -((j.val : ℝ) + 1) at h
    linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val]
  · refine congrArg Sum.inr (Fin.ext ?_)
    change (i.val : ℝ) + 1 = (j.val : ℝ) + 1 at h
    exact_mod_cast (show (i.val : ℝ) = (j.val : ℝ) by linarith)

private theorem evenPairedOrdering_nonzero (l : ℕ) (x : Fin l ⊕ Fin l) :
    evenPairedOrdering l x ≠ 0 := by
  cases x with
  | inl i =>
    change -((i.val : ℝ) + 1) ≠ 0
    exact (neg_neg_of_pos (by positivity)).ne
  | inr i =>
    change (i.val : ℝ) + 1 ≠ 0
    exact (show 0 < (i.val : ℝ) + 1 by positivity).ne'

variable {n : ℕ} {β E H V : Type*} [Fintype β] [DecidableEq β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace ↥(specialLinearOrthogonalSubgroup (Fin (n+1)))]
  [ChartedSpace H ↥(specialLinearOrthogonalSubgroup (Fin (n+1)))]
  [LieGroup I ∞ ↥(specialLinearOrthogonalSubgroup (Fin (n+1)))]
  [IsTopologicalGroup ↥(specialLinearOrthogonalSubgroup (Fin (n+1)))]
  [T2Space ↥(specialLinearOrthogonalSubgroup (Fin (n+1)))]
  [CompactSpace ↥(specialLinearOrthogonalSubgroup (Fin (n+1)))]
  [ConnectedSpace ↥(specialLinearOrthogonalSubgroup (Fin (n+1)))]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local notation "J" => Fin (n+1)
local notation "A" => specialLinearDiagonalCartan J
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "M" => (A ⊓ K)
local notation "𝔨" => GroupLieAlgebra I ↥K
local notation "P" => Fin ((n+1)/2)

local instance typeAConsecutiveSphericalRegularity : LieGroup I (minSmoothness ℝ 3) ↥K :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

section Reindex

variable {T : Type*} [Fintype T] [DecidableEq T]

set_option backward.isDefEq.respectTransparency false in
private theorem typeA_spherical_irreducible_via_reindex
    (f : T ≃ J) (opp : T → T) (ho : Function.Involutive opp)
    (p : P ↪ T) (h : T → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (hleft : ∀ i, f (opp (p i)) = (typeAConsecutivePairIndex (n := n) i).castSucc)
    (hright : ∀ i, f (p i) = (typeAConsecutivePairIndex (n := n) i).succ)
    (F : so T ℂ ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (hF : ∀ i, (F.symm (orthogonalPairingRootVector opp ho (p i) (p i)) : Matrix T T ℂ) =
      Complex.I • (Matrix.single (opp (p i)) (p i) 1 - Matrix.single (p i) (opp (p i)) 1))
    (b : Basis T ℂ (T → ℂ))
    (hb : ∀ i x, (x = p i ∨ x = opp (p i)) → ∃ a c : ℂ, c * c = -1 ∧
      b x = a • (Pi.basisFun ℂ T (p i) + c • Pi.basisFun ℂ T (opp (p i))))
    (heig : ∀ i x,
      (F.symm (orthogonalPairingRootVector opp ho (p i) (p i)) : Matrix T T ℂ).toLin' (b x) =
        (((if x = p i then (1 : ℤ) else 0) - (if x = opp (p i) then 1 else 0) : ℤ) : ℂ) • b x)
    (hEntry : ∀ a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val a b))
    (D : 𝔨 ≃ₗ⁅ℝ⁆ so J ℝ)
    (hD : ∀ (η : ℝ → K) (_ : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1) a b,
      HasDerivAt (fun t ↦ (η t).val.val a b) ((D (rootCompactGenerator η h₀) : Matrix J J ℝ) a b) 0)
    (e : Fin n → (Fin 2 ⊕ β) ≃ J)
    (he₀ : ∀ i, e i (.inl 0) = i.castSucc) (he₁ : ∀ i, e i (.inl 1) = i.succ)
    (γ : Fin n → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (h₀ : ∀ i, γ i 0 = 1)
    (hγ : ∀ i t, (γ i t).val = specialOrthogonalToSpecialLinear J (typeACompactPlaneRotation (e i) t))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    [Nontrivial (CompactMultiplicity A K (Representation.trivial ℂ ↥M ℂ) ρ)]
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (γ i) (h₀ i))).HasEigenvalue z → ‖z‖ ≤ 2) :
    IsIrreducible (compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A K)) := by
  let op := f ∘ opp ∘ f.symm
  let hp : Function.Involutive op := fun x ↦ by
    simp only [op, Function.comp_apply, Equiv.symm_apply_apply, ho _, Equiv.apply_symm_apply]
  let p' := p.trans f.toEmbedding
  let h' := h ∘ f.symm
  obtain ⟨G, c, hG, hc, hd⟩ := exists_orthogonalPairedPlanes_reindex f opp ho p F hF b hb heig
  have hneg (x : J) : h' (op x) = -h' x := by
    simp only [h', op, Function.comp_apply, Equiv.symm_apply_apply, hh]
  have hpos' (i : P) : 0 < h' (p' i) := by
    change 0 < h (f.symm (f (p i)))
    rw [Equiv.symm_apply_apply]
    exact hpos i
  have hsurj' (x : J) (hx : 0 < h' x) : ∃ i, p' i = x := by
    obtain ⟨i, hi⟩ := hsurj (f.symm x) hx
    exact ⟨i, (congrArg f hi).trans (f.apply_symm_apply x)⟩
  let a := typeAConsecutivePairIndex (n := n)
  have hL (i : P) : e (a i) (.inl 0) = op (p' i) := by
    rw [he₀]
    change (a i).castSucc = f (opp (f.symm (f (p i))))
    rw [Equiv.symm_apply_apply, hleft]
  have hR (i : P) : e (a i) (.inl 1) = p' i := (he₁ _).trans (hright i).symm
  exact typeA_sphericalMultiplicity_irreducible_of_pairedPlaneRotations op hp p' h' hneg
    (hinj.comp f.symm.injective) hpos' hsurj' hEntry D hD G hG c hc hd (e ∘ a) hL hR
    (γ ∘ a) (fun i ↦ hs (a i)) (fun i ↦ h₀ (a i)) (fun i ↦ hγ (a i)) hV ρ hρ (fun i ↦ hl (a i))

end Reindex

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- For the standard special linear group the full spherical Weyl
multiplicity of an irreducible compact representation with level at most
two on the consecutive compact rotations is irreducible. The rotations
are compared with their actual matrix actions in every dimension.

Blueprint: unitary_shimura.type_a_spherical_petite_realization
-/
theorem typeA_sphericalMultiplicity_irreducible_of_consecutivePlaneRotations
    (hEntry : ∀ a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val a b))
    (e : Fin n → (Fin 2 ⊕ β) ≃ J)
    (he₀ : ∀ i, e i (.inl 0) = i.castSucc) (he₁ : ∀ i, e i (.inl 1) = i.succ)
    (γ : Fin n → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (h₀ : ∀ i, γ i 0 = 1)
    (hγ : ∀ i t, (γ i t).val = specialOrthogonalToSpecialLinear J (typeACompactPlaneRotation (e i) t))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    [Nontrivial (CompactMultiplicity A K (Representation.trivial ℂ ↥M ℂ) ρ)]
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (γ i) (h₀ i))).HasEigenvalue z → ‖z‖ ≤ 2) :
    IsIrreducible (compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A K)) := by
  classical
  let l := (n+1)/2
  obtain ⟨D, _, hD⟩ := exists_typeA_compactLieEquiv_so hEntry e he₀ he₁ γ hs h₀ hγ
  by_cases hn : 2 * l = n+1
  · obtain ⟨f, hL, hR⟩ := exists_typeAEvenPairingEquiv n hn
    let p : P ↪ (Fin l ⊕ Fin l) := ⟨Sum.inr, Sum.inr_injective⟩
    obtain ⟨F,b,hF,hb,hbD⟩ := exists_orthogonalEvenPairedPlaneCoordinates (κ := P)
    let h := evenPairedOrdering l
    have hneg : ∀ x, h (orthogonalEvenOpposite x) = -h x := by
      rintro (i | i) <;> simp [h, evenPairedOrdering, orthogonalEvenOpposite]
    have hpos (i : P) : 0 < h (p i) := by change 0 < (i.val : ℝ) + 1; positivity
    have hsurj (x : Fin l ⊕ Fin l) (hx : 0 < h x) : ∃ i, p i = x := by
      rcases x with i | i
      · change 0 < -((i.val : ℝ) + 1) at hx
        exact (not_lt_of_ge (neg_nonpos.mpr (by positivity)) hx).elim
      · exact ⟨i, rfl⟩
    exact typeA_spherical_irreducible_via_reindex f orthogonalEvenOpposite
      orthogonalEvenOpposite_involutive p h hneg (evenPairedOrdering_injective l) hpos hsurj
      hL hR F hF b hb hbD hEntry D hD e he₀ he₁ γ hs h₀ hγ hV ρ hρ hl
  · have hn' : 2 * l + 1 = n+1 := by dsimp only [l] at *; omega
    obtain ⟨f, hL, hR⟩ := exists_typeAOddPairingEquiv n hn'
    let T := Unit ⊕ (Fin l ⊕ Fin l)
    let p : P ↪ T := ⟨fun i ↦ .inr (.inr i), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩
    obtain ⟨F,b,hF,hb,hbD⟩ := exists_orthogonalOddPairedPlaneCoordinates (κ := P)
    let h : T → ℝ := Sum.elim (fun _ ↦ 0) (evenPairedOrdering l)
    have hneg : ∀ x, h (orthogonalOddOpposite x) = -h x := by
      rintro (u | (i | i)) <;>
        simp [h, evenPairedOrdering, orthogonalOddOpposite, orthogonalEvenOpposite]
    have hinj : Function.Injective h := by
      rintro (u | x) (v | y) he
      · exact congrArg Sum.inl (Subsingleton.elim u v)
      · exact (evenPairedOrdering_nonzero l y he.symm).elim
      · exact (evenPairedOrdering_nonzero l x he).elim
      · exact congrArg Sum.inr (evenPairedOrdering_injective l he)
    have hpos (i : P) : 0 < h (p i) := by change 0 < (i.val : ℝ) + 1; positivity
    have hsurj (x : T) (hx : 0 < h x) : ∃ i, p i = x := by
      rcases x with u | (i | i)
      · exact (lt_irrefl (0 : ℝ) hx).elim
      · change 0 < -((i.val : ℝ) + 1) at hx
        exact (not_lt_of_ge (neg_nonpos.mpr (by positivity)) hx).elim
      · exact ⟨i, rfl⟩
    exact typeA_spherical_irreducible_via_reindex f orthogonalOddOpposite
      orthogonalOddOpposite_involutive p h hneg hinj hpos hsurj hL hR F hF b hb hbD hEntry D hD
      e he₀ he₁ γ hs h₀ hγ hV ρ hρ hl

end Langlands.RealCoveringGroups
