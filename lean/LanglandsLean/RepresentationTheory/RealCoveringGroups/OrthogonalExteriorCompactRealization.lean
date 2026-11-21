import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorRotationLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactHighestWeight
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorHighestWeights

/-! # Exterior realization of bounded orthogonal compact highest weights

The home node is `unitary_shimura.orthogonal_exterior_weights`.
-/

noncomputable section

open Module Set
open scoped BigOperators ContDiff Manifold MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {E H K V J ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [IsTopologicalGroup K] [T2Space K] [ConnectedSpace K] [CompactSpace K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [Fintype J] [DecidableEq J] [LinearOrder J] [Fintype ι] {opp : J → J}

local notation "𝔨" => GroupLieAlgebra I K
local notation "𝔨ℂ" => (ℂ ⊗[ℝ] 𝔨)
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)
local notation "W[" r "]" => (⋀[ℂ]^r (J → ℂ))
local notation "U[" r "," s "]" => (W[r] ⊗[ℂ] W[s])

local instance orthogonalExteriorCompactLEInfty : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance orthogonalExteriorCompactRegularity : LieGroup I (minSmoothness ℝ 3) K :=
  LieGroup.of_le (n := ∞) ENat.LEInfty.out

local instance orthogonalExteriorCompactRealModule (r s : ℕ) : Module ℝ U[r,s] :=
  Module.restrictScalars ℝ ℂ _
local instance orthogonalExteriorCompactScalarTower (r s : ℕ) : IsScalarTower ℝ ℂ U[r,s] :=
  IsScalarTower.restrictScalars ℝ ℂ _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ K] [T2Space K]
  [ConnectedSpace K] [CompactSpace K] [IsTopologicalGroup K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [Fintype ι] in
/-- The differential weights of the tensor basis are the signed
incidence weights on the two exterior subsets.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem imaginaryDifferential_matrixExteriorTensorOfDegrees_apply_pairedBasis
    (Q : K →* Matrix J J ℂ) (r s : ℕ) (hU : Module.Finite ℂ U[r,s])
    (hσ : IsSmoothFiniteRepresentation (I := I) hU (matrixExteriorTensorOfDegrees Q Q r s))
    (γ : ℝ → K) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h₀ : γ 0 = 1)
    (b : Basis J ℂ (J → ℂ)) (p q : ι → J) (i : ι)
    (hb : ∀ t x, (Q (γ t)).toLin' (b x) = Complex.exp
      ((((if x = q i then (1 : ℤ) else 0) - (if x = p i then 1 else 0) : ℤ) : ℂ) *
        Complex.I * (t : ℂ)) • b x)
    (ST : powersetCard J r × powersetCard J s) :
    let B := Basis.tensorProduct (b.exteriorPower r) (b.exteriorPower s)
    imaginaryFiniteRepresentationDifferential hU _ hσ (rootCompactGenerator γ h₀) (B ST) =
      (orthogonalExteriorPairWeight p q ST.1.val ST.2.val i : ℂ) • B ST := by
  classical
  let m (x : J) : ℤ := (if x = q i then 1 else 0) - (if x = p i then 1 else 0)
  have hS (j : ℕ) (S : powersetCard J j) (x : J) :
      (∑ a, if powersetCard.ofFinEmbEquiv.symm S a = x then (1 : ℤ) else 0) =
        if x ∈ S.val then 1 else 0 := by
    by_cases hx : x ∈ S.val
    · obtain ⟨a, rfl⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S x).mpr hx
      simp only [(powersetCard.ofFinEmbEquiv.symm S).injective.eq_iff, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, if_pos hx]
    · have hn (a : Fin j) : powersetCard.ofFinEmbEquiv.symm S a ≠ x :=
        fun h ↦ hx ((powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S x).mp ⟨a, h⟩)
      simp only [if_neg (hn _), Finset.sum_const_zero, if_neg hx]
  have he := imaginaryDifferential_matrixExteriorTensorOfDegrees_apply_basis Q Q r s
    hU hσ γ hγ h₀ b b m m hb hb ST
  dsimp only at he ⊢
  rw [he]
  congr 1
  unfold m orthogonalExteriorPairWeight
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hS, hS, hS, hS]
  push_cast
  ring

local instance orthogonalExteriorCompactAddCommGroup (r s : ℕ) : AddCommGroup U[r,s] :=
  Module.addCommMonoidToAddCommGroup ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- A smooth irreducible orthogonal compact representation whose rotation
weights have integral bound $q\le 2$ embeds into the tensor product
of the two exterior powers determined by its highest weight. The embedding
carries a highest-weight vector to a specified tensor of basis wedges.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_orthogonalCompactIntertwiner_to_exteriorTensor_of_bound
    (hopp : Function.Involutive opp) (p : ι ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (e : 𝔨ℂ ≃ₗ⁅ℂ⁆ L) (Q : K →* Matrix J J ℂ)
    (hQ : ∀ a b, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : K ↦ Q g a b))
    (b : Basis J ℂ (J → ℂ)) (q : ℤ) (hq : q ≤ 2) :
    let R := fun i : ι ↦ orthogonalPairingRootVector opp hopp (p i) (p i)
    let D := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom
    let σ (r s : ℕ) := matrixExteriorTensorOfDegrees Q Q r s
    let B (r s : ℕ) := Basis.tensorProduct (b.exteriorPower r) (b.exteriorPower s)
    let hU (r s : ℕ) : Module.Finite ℂ U[r,s] := Module.Finite.of_basis (B r s)
    let hσ (r s : ℕ) := isSmoothFiniteRepresentation_matrixExteriorTensorOfDegrees Q Q r s
      (hU r s) hQ hQ
    let F (r s : ℕ) := (complexifiedFiniteRepresentationLieHom (hU r s) (σ r s)
      (hσ r s)).comp e.symm.toLieHom
    (⨆ m : {m : ι → ℤ // ∀ i, |m i| ≤ q}, ⨅ i, (D (R i)).eigenspace (m.val i : ℂ)) = ⊤ →
    (∀ r s i ST, F r s (R i) (B r s ST) =
      (orthogonalExteriorPairWeight p (opp ∘ p) ST.1.val ST.2.val i : ℂ) • B r s ST) →
    ∃ (m : ι → ℤ) (r s : ℕ),
      (∀ i, |m i| ≤ q) ∧
      r = (Finset.univ.filter fun i ↦ m i ≠ 0).card ∧
      s = (Finset.univ.filter fun i ↦ |m i| = 2).card ∧
      ∃ (v : V) (ST : powersetCard J r × powersetCard J s) (f : ρ.IntertwiningMap (σ r s)),
        Function.Injective f ∧ f v = B r s ST ∧
          (∀ i, orthogonalExteriorPairWeight p (opp ∘ p) ST.1.val ST.2.val i = m i) := by
  classical
  intro R D σ B hU hσ F hspan hF
  let := hV
  let : Nontrivial V := IsSimpleModule.nontrivial ℂ[K] ρ.asModule
  let : LieRingModule L V := LieRingModule.compLieHom V D
  let : LieModule ℂ L V := LieModule.compLieHom V D
  let H₀ := orthogonalPairingDiagonal opp hopp (fun x ↦ (h x : ℂ)) (by
    intro x
    rw [hh, Complex.ofReal_neg])
  have hpq (i j : ι) : p i ≠ opp (p j) := by
    intro he
    have h' := congrArg h he
    rw [hh] at h'
    linarith [hpos i, hpos j]
  have hcover (x : J) : (∃ i, p i = x) ∨ (∃ i, opp (p i) = x) ∨ opp x = x := by
    rcases lt_trichotomy 0 (h x) with hx | hx | hx
    · exact Or.inl (hsurj x hx)
    · exact Or.inr (Or.inr (hinj (by rw [hh, ← hx, neg_zero])))
    · obtain ⟨i, hi⟩ := hsurj (opp x) (by rw [hh]; exact neg_pos.mpr hx)
      exact Or.inr (Or.inl ⟨i, (congrArg opp hi).trans (hopp x)⟩)
  have hsum (a : J → ℂ) (ha : ∀ x, a (opp x) = -a x) :
      orthogonalPairingDiagonal opp hopp a ha = ∑ i, a (p i) • R i :=
    orthogonalPairingDiagonal_eq_sum_coordinates hopp p hpq hcover a ha
  have hs₀ : (⨆ m : {m : ι → ℤ // ∀ i, |m i| ≤ q}, ⨅ i,
      (LieModule.toEnd ℂ L V (R i)).eigenspace (m.val i : ℂ)) = ⊤ := hspan
  have hH₀ : H₀ = ∑ i, (h (p i) : ℂ) • R i := hsum _ _
  obtain ⟨m, z, v, hv, hvD, hvH, hvmax⟩ :=
    exists_maximal_real_jointEigenvector_of_iSup_eq_top (opp := opp) (V := V)
      (S := {m : ι → ℤ // ∀ i, |m i| ≤ q}) H₀ R
      (fun i ↦ (h (p i) : ℂ)) hH₀ (fun m i ↦ (m.val i : ℂ)) hs₀
  let : Preorder ι := Preorder.lift (fun i ↦ -h (p i))
  have hdec : StrictAnti (h ∘ p) := fun i j hij ↦ neg_lt_neg_iff.mp hij
  have hdom := orthogonalPairing_dominance_of_maximal opp hopp p h hh hpos hdec
    m.val v hv z hvD hvH hvmax
  have hdom' (i j : ι) (hij : h (p j) < h (p i)) : |m.val j| ≤ m.val i :=
    hdom.1 i j (neg_lt_neg hij)
  let r := (Finset.univ.filter fun i ↦ m.val i ≠ 0).card
  let s := (Finset.univ.filter fun i ↦ |m.val i| = 2).card
  obtain ⟨ST, hST, huD, hline, huP⟩ :=
    exists_orthogonalExterior_highestWeight_line (U := U[r,s]) hopp p h hh hinj hpos hsurj
      m.val (fun i ↦ (m.property i).trans hq) hdom' hdom.2 r s rfl rfl
      (B r s) (F r s) (fun i ST ↦ hF r s i ST)
  let u := B r s ST
  let : LieRingModule L U[r,s] := LieRingModule.compLieHom U[r,s] (F r s)
  let : LieModule ℂ L U[r,s] := LieModule.compLieHom U[r,s] (F r s)
  let χ (a : J → ℂ) (_ha : ∀ x, a (opp x) = -a x) : ℂ := ∑ i, a (p i) * (m.val i : ℂ)
  have hvχ (a : J → ℂ) (ha : ∀ x, a (opp x) = -a x) :
      D (orthogonalPairingDiagonal opp hopp a ha) v = χ a ha • v := by
    change ⁅orthogonalPairingDiagonal opp hopp a ha, v⁆ = _
    rw [hsum]
    exact lie_eq_sum_smul_of_jointEigenvector R _ _ v hvD
  have huχ (a : J → ℂ) (ha : ∀ x, a (opp x) = -a x) :
      F r s (orthogonalPairingDiagonal opp hopp a ha) u = χ a ha • u := by
    change ⁅orthogonalPairingDiagonal opp hopp a ha, u⁆ = _
    rw [hsum]
    exact lie_eq_sum_smul_of_jointEigenvector R _ _ u huD
  have hχ (w : U[r,s]) (hw : ∀ a ha,
      F r s (orthogonalPairingDiagonal opp hopp a ha) w = χ a ha • w) : w ∈ ℂ ∙ u := by
    apply hline
    intro i
    let a (x : J) : ℂ := (if x = p i then 1 else 0) - (if x = opp (p i) then 1 else 0)
    have ha (x : J) : a (opp x) = -a x := by
      have ho : opp x = p i ↔ x = opp (p i) :=
        ⟨fun he ↦ by rw [← he, hopp], fun he ↦ by rw [he, hopp]⟩
      simp only [a, ho, hopp.injective.eq_iff, neg_sub]
    have hR : orthogonalPairingDiagonal opp hopp a ha = R i := by
      apply Subtype.ext
      exact (orthogonalPairingRootVector_eq_diagonal opp hopp (p i)).symm
    have hc : χ a ha = (m.val i : ℂ) := by
      simp only [χ, a, if_neg (hpq _ _), sub_zero, p.injective.eq_iff, ite_mul, zero_mul,
        one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change F r s (R i) w = _
    rw [← hR, hw, hc]
  have hP (α : ℂ) (hα : 0 < α.re)
      (X : L) (hX : X ∈ (LieModule.toEnd ℂ L L H₀).eigenspace α) :
      D X v = 0 ∧ F r s X u = 0 := by
    refine ⟨lie_eq_zero_of_positive_eigenspace_of_maximal H₀ z v hvH hvmax hα X hX, ?_⟩
    let A := (LinearMap.applyₗ (R := ℂ) (M := U[r,s]) u).comp (F r s).toLinearMap
    exact LinearMap.mem_ker.mp
      (orthogonalPairing_positive_eigenspace_le_ker opp hopp h hh A huP α hα hX)
  obtain ⟨f, hf, hfv⟩ := exists_orthogonalCompactIntertwiner_of_highestWeight_line
    (U := U[r,s]) hopp h hh hinj hV (hU r s) ρ (σ r s) hρ (hσ r s) e v u hv hST
    χ hvχ huχ hχ hP
  refine ⟨m.val, r, s, m.property, rfl, rfl, v, ST, f, hf, hfv, ?_⟩
  intro i
  have he := (hF r s i ST).symm.trans (huD i)
  exact Int.cast_injective ((smul_left_injective ℂ hST) he)

/-- The exterior tensor realization for the weight bound two.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_orthogonalCompactIntertwiner_to_exteriorTensor
    (hopp : Function.Involutive opp) (p : ι ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (e : 𝔨ℂ ≃ₗ⁅ℂ⁆ L) (Q : K →* Matrix J J ℂ)
    (hQ : ∀ a b, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : K ↦ Q g a b))
    (b : Basis J ℂ (J → ℂ)) :
    let R := fun i : ι ↦ orthogonalPairingRootVector opp hopp (p i) (p i)
    let D := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom
    let σ (r s : ℕ) := matrixExteriorTensorOfDegrees Q Q r s
    let B (r s : ℕ) := Basis.tensorProduct (b.exteriorPower r) (b.exteriorPower s)
    let hU (r s : ℕ) : Module.Finite ℂ U[r,s] := Module.Finite.of_basis (B r s)
    let hσ (r s : ℕ) := isSmoothFiniteRepresentation_matrixExteriorTensorOfDegrees Q Q r s
      (hU r s) hQ hQ
    let F (r s : ℕ) := (complexifiedFiniteRepresentationLieHom (hU r s) (σ r s)
      (hσ r s)).comp e.symm.toLieHom
    (⨆ m : {m : ι → ℤ // ∀ i, |m i| ≤ 2}, ⨅ i, (D (R i)).eigenspace (m.val i : ℂ)) = ⊤ →
    (∀ r s i ST, F r s (R i) (B r s ST) =
      (orthogonalExteriorPairWeight p (opp ∘ p) ST.1.val ST.2.val i : ℂ) • B r s ST) →
    ∃ (m : ι → ℤ) (r s : ℕ),
      (∀ i, |m i| ≤ 2) ∧
      r = (Finset.univ.filter fun i ↦ m i ≠ 0).card ∧
      s = (Finset.univ.filter fun i ↦ |m i| = 2).card ∧
      ∃ (v : V) (ST : powersetCard J r × powersetCard J s) (f : ρ.IntertwiningMap (σ r s)),
        Function.Injective f ∧ f v = B r s ST ∧
          (∀ i, orthogonalExteriorPairWeight p (opp ∘ p) ST.1.val ST.2.val i = m i) :=
  exists_orthogonalCompactIntertwiner_to_exteriorTensor_of_bound hopp p h hh hinj hpos hsurj
    hV ρ hρ e Q hQ b 2 le_rfl

end Langlands.RealCoveringGroups
