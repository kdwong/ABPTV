import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAPairedExteriorGrassmannQuotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGrassmannQuotientWeight
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOddGrassmannWeightProfile

/-! # The lowest exterior type in the odd successive Grassmannian quotient -/

noncomputable section

open Matrix Module Representation
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

local notation "T[" r "]" => (Unit ⊕ (Fin r ⊕ Fin r))
local notation "K[" J "]" => typeAGeneralLinearOrthogonalSubgroup J
local notation "SO[" J "]" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "Iₛ[" J "]" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))
local notation "𝔨[" J "]" => GroupLieAlgebra Iₛ[J] SO[J]
local notation "ιₛ[" U "]" => ((GeneralLinearGroup.det.comp (K[U]).subtype).ker.subtype.comp
  (typeASpecialOrthogonalToDeterminantKernel (J := U)))
local notation "op[" r "]" => (orthogonalOddOpposite (ι := Fin r))
local notation "ho[" r "]" => (orthogonalOddOpposite_involutive (ι := Fin r))
local notation "L[" r "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op[r])
local notation "Planes[" r "]" => (Fin r → (Fin 2 ⊕ Fin (Fintype.card T[r] - 2)) ≃ T[r])
local notation "W[" J "," q "]" => (⋀[ℂ]^q (J → ℂ))
local notation "V[" J "," q "]" => (W[J,q] ⊗[ℂ] W[J,q])
local notation "Z[" A "," b "]" => typeAOrthogonalGrassmannCompactFiniteFunctions A b

local instance oddExteriorLowestOrder (r : ℕ) : LinearOrder T[r] := by
  let : LinearOrder (Fin r ⊕ Fin r) := inferInstanceAs (LinearOrder (Fin r ⊕ₗ Fin r))
  let : LinearOrder Unit := LinearOrder.ofSubsingleton
  exact inferInstanceAs (LinearOrder (Unit ⊕ₗ (Fin r ⊕ Fin r)))

local instance oddExteriorLowestRegularity {J : Type*} [Fintype J] [DecidableEq J] :
    LieGroup Iₛ[J] (minSmoothness ℝ 3) SO[J] :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance oddExteriorLowestTensorGroup {J : Type*} (q : ℕ) : AddCommGroup V[J,q] :=
  Module.addCommMonoidToAddCommGroup ℂ

local instance oddExteriorLowestTensorReal {J : Type*} (q : ℕ) : Module ℝ V[J,q] :=
  Module.restrictScalars ℝ ℂ _

local instance oddExteriorLowestTensorTower {J : Type*} (q : ℕ) : IsScalarTower ℝ ℂ V[J,q] :=
  IsScalarTower.restrictScalars ℝ ℂ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4600000 in
/-- The prescribed exterior type attains the shifted norm bound in the
odd successive quotient, and every type attaining the bound is equivalent
to this exterior type.

Blueprint: unitary_shimura.type_a_odd_exterior_lowest_grassmann_type
-/
theorem exists_typeAOddExteriorLowestGrassmannType (r k : ℕ) (hk : k + 1 ≤ r)
    (hV : Module.Finite ℂ V[T[r],k + 1]) :
    let n : Fin r ↪ T[r] := ⟨fun i ↦ .inr (.inl i), fun _ _ he ↦ Sum.inl.inj (Sum.inr.inj he)⟩
    let b : T[r] := .inl ()
    let A := typeAGrassmannCoordinateBlock n ((Nat.le_succ k).trans hk)
    let A' := typeAGrassmannCoordinateBlock n hk
    ∀ f : (Z[A,b]).toRepresentation.IntertwiningMap (Z[A',b]).toRepresentation,
      Function.Injective f →
      let μ := typeAExteriorHighestWeight (l := r) (k + 1) false
      let h : T[r] → ℝ := Sum.elim (fun _ ↦ 0) (evenDecreasingPairHeight r)
      let Q := orthogonalPairingRootVector op[r] ho[r]
      let Z (e : Planes[r]) (i : Fin r) := Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T[r]])
        (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))
      ∃ (p : Fin (k + 1) × Bool ↪ T[r]) (c : Fin (k + 1) → ℂ), (∀ i, c i * c i = -1) ∧
        let x := coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c
        let P := typeAOrthogonalExteriorOrbit (k + 1) x
        let ρ := P.toRepresentation
        let τ : Representation ℂ SO[T[r]] P.toSubmodule := ρ.comp ιₛ[T[r]]
        letI : Module ℝ P.toSubmodule := Module.restrictScalars ℝ ℂ _
        letI : IsScalarTower ℝ ℂ P.toSubmodule := IsScalarTower.restrictScalars ℝ ℂ _
        IsIrreducible ρ ∧
        (∃ z : ρ.IntertwiningMap (typeAOrthogonalGrassmannQuotient A A' b f), Function.Injective z) ∧
        ∃ (hP : Module.Finite ℂ P.toSubmodule)
          (hsP : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hP τ)
          (e : Planes[r]) (φ : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ L[r]) (v : P.toSubmodule),
          (∀ i, e i (.inl 0) = .inr (.inl i) ∧ e i (.inl 1) = .inr (.inr i) ∧
            φ (Z e i) = Q (.inr (.inr i)) (.inr (.inr i))) ∧
          v ≠ 0 ∧
          (∀ i, complexifiedFiniteRepresentationDifferential hP τ hsP
            (φ.symm (Q (.inr (.inr i)) (.inr (.inr i)))) v = (μ i : ℂ) • v) ∧
          (∀ i j, h j < h i → complexifiedFiniteRepresentationDifferential hP τ hsP
            (φ.symm (Q i j)) v = 0) ∧
          ∀ {U : Type*} [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]
            (σ : Representation ℂ K[T[r]] U) [IsIrreducible σ]
            (w₀ : σ.IntertwiningMap (typeAOrthogonalGrassmannQuotient A A' b f)), Function.Injective w₀ →
              let υ : Representation ℂ SO[T[r]] U := σ.comp ιₛ[T[r]]
              ∃ (hU : Module.Finite ℂ U) (hsU : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hU υ)
                (e' : Planes[r]) (φ' : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ L[r]) (w : U) (m : Fin r → ℤ),
                (∀ i, e' i (.inl 0) = .inr (.inl i) ∧ e' i (.inl 1) = .inr (.inr i) ∧
                  φ' (Z e' i) = Q (.inr (.inr i)) (.inr (.inr i))) ∧
                w ≠ 0 ∧
                (∀ i, complexifiedFiniteRepresentationDifferential hU υ hsU
                  (φ'.symm (Q (.inr (.inr i)) (.inr (.inr i)))) w = (m i : ℂ) • w) ∧
                (∀ i j, h j < h i → complexifiedFiniteRepresentationDifferential hU υ hsU
                  (φ'.symm (Q i j)) w = 0) ∧
                typeACompactWeightNorm true μ ≤ typeACompactWeightNorm true m ∧
                (typeACompactWeightNorm true μ = typeACompactWeightNorm true m → Nonempty (ρ.Equiv σ)) := by
  intro n b A A' f hf μ h Q Z
  let a : Fin r ↪ T[r] := ⟨fun i ↦ .inr (.inr i), fun _ _ he ↦ Sum.inr.inj (Sum.inr.inj he)⟩
  obtain ⟨F, B, hF, hb, heig⟩ := exists_orthogonalOddPairedPlaneCoordinates (κ := Fin r)
  choose e he₀ he₁ using fun i : Fin r ↦ exists_typeA_planeIndexEquiv (n i) (a i)
    (fun he ↦ Sum.inl_ne_inr (Sum.inr.inj he))
  have hh (t : T[r]) : h (op[r] t) = -h t := by
    rcases t with u | (i | i) <;>
      simp [h, evenDecreasingPairHeight, orthogonalOddOpposite, orthogonalEvenOpposite]
  have hpositive (i : Fin r) : 0 < h (a i) := by
    have hi : (i.val : ℝ) < (r : ℝ) := by exact_mod_cast i.isLt
    exact sub_pos.mpr hi
  have hnonzero (t : Fin r ⊕ Fin r) : evenDecreasingPairHeight r t ≠ 0 := by
    rcases t with i | i
    · exact neg_ne_zero.mpr (hpositive i).ne'
    · exact (hpositive i).ne'
  have hinj : Function.Injective h := by
    rintro (u | x) (v | y) he
    · exact congrArg Sum.inl (Subsingleton.elim u v)
    · exact (hnonzero y he.symm).elim
    · exact (hnonzero x he).elim
    · exact congrArg Sum.inr (evenDecreasingPairHeight_injective r he)
  have hsurj (t : T[r]) (ht : 0 < h t) : ∃ i, a i = t := by
    rcases t with u | (i | i)
    · exact (lt_irrefl (0 : ℝ) ht).elim
    · exact (not_lt_of_ge (neg_nonpos.mpr (hpositive i).le) ht).elim
    · exact ⟨i, rfl⟩
  have horder : StrictAnti (h ∘ a) := by
    intro i j hij
    have hi : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (show i.val < j.val from hij)
    exact sub_lt_sub_left hi _
  have hdim : 2 * (k + 1) < Fintype.card T[r] := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    omega
  obtain ⟨φ, hs, p, c, hc, hrot, _, hIP, hw, hr, z, hz⟩ :=
    exists_typeAExteriorGrassmannQuotient_of_pairedPlanes_of_lt
      op[r] ho[r] a h hh hinj hpositive hsurj horder e he₀ he₁ F hF B hb heig k hk hdim b hV f hf
  let x := coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c
  let P := typeAOrthogonalExteriorOrbit (k + 1) x
  let ρ := P.toRepresentation
  let τ : Representation ℂ SO[T[r]] P.toSubmodule := ρ.comp ιₛ[T[r]]
  let : IsIrreducible ρ := hIP
  let : Module ℝ P.toSubmodule := Module.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ P.toSubmodule := IsScalarTower.restrictScalars ℝ ℂ _
  let := hV
  have hx : x ≠ 0 := by
    intro he
    have hbot : P.toSubmodule = ⊥ := by
      change Submodule.span ℂ (Set.range
        (fun g : K[T[r]] ↦ typeAOrthogonalExteriorTensorRepresentation (k + 1) g x)) = ⊥
      simp [he]
    let : Subsingleton P.toSubmodule := Submodule.subsingleton_iff_eq_bot.mpr hbot
    exact (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
      (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  let j := P.toSubmodule.subtype
  have hj : Function.Injective j := Subtype.val_injective
  let hP := Module.Finite.of_injective j hj
  let σ₀ := compactExteriorTensorRepresentation (ι := T[r]) (k + 1)
  have hjg (t : SO[T[r]]) (u : P.toSubmodule) : j (τ t u) = σ₀ t (j u) :=
    LinearMap.congr_fun (typeAOrthogonalExteriorTensor_apply_specialOrthogonal (k + 1) t) u.val
  let hsP := isSmoothFiniteRepresentation_of_injective_intertwining hV hP σ₀ τ hs j hj hjg
  let v : P.toSubmodule := ⟨x, Submodule.subset_span ⟨1, by
    change typeAOrthogonalExteriorTensorRepresentation (k + 1) 1 x = x
    rw [map_one, Module.End.one_apply]⟩⟩
  have hv : v ≠ 0 := fun he ↦ hx (congrArg Subtype.val he)
  have hnat (X : L[r]) :
      j (complexifiedFiniteRepresentationDifferential hP τ hsP (φ.symm X) v) =
        complexifiedFiniteRepresentationDifferential hV σ₀ hs (φ.symm X) x :=
    complexifiedFiniteRepresentationDifferential_natural_of_intertwining
      hV hP σ₀ τ hs hsP j hjg (φ.symm X) v
  have hvD (i : Fin r) : complexifiedFiniteRepresentationDifferential hP τ hsP
      (φ.symm (Q (a i) (a i))) v = (μ i : ℂ) • v := by
    apply hj
    rw [hnat, map_smul]
    exact hw i
  have hvR (i j' : T[r]) (hij : h j' < h i) : complexifiedFiniteRepresentationDifferential hP τ hsP
      (φ.symm (Q i j')) v = 0 := by
    apply hj
    rw [hnat, map_zero]
    exact hr i j' hij
  have hrot' (i : Fin r) : e i (.inl 0) = .inr (.inl i) ∧ e i (.inl 1) = .inr (.inr i) ∧
      φ (Z e i) = Q (a i) (a i) := ⟨he₀ i, he₁ i, hrot i⟩
  refine ⟨p, c, hc, hIP, ⟨z, hz⟩, hP, hsP, e, φ, v, hrot', hv, hvD, hvR, ?_⟩
  intro U _ _ _ _ σ hIσ w₀ hw₀ υ
  obtain ⟨hU, hsU, e', φ', w, m, he, hw₀', hwD, hwR, _, _, hle, heq⟩ :=
    exists_typeAOddGrassmannHighestWeight_of_successiveQuotient r k hk σ f hf w₀ hw₀
  refine ⟨hU, hsU, e', φ', w, m, he, hw₀', hwD, hwR, hle, ?_⟩
  intro hem
  have hm : m = μ := heq.mp hem
  obtain ⟨⟨g, hg⟩, _⟩ := (exists_injective_typeAOddGrassmannSuccessiveQuotient_iff r k hk ρ f hf).mp ⟨z, hz⟩
  obtain ⟨⟨g', hg'⟩, _⟩ := (exists_injective_typeAOddGrassmannSuccessiveQuotient_iff r k hk σ f hf).mp ⟨w₀, hw₀⟩
  obtain ⟨u, hu, _⟩ := (exists_injective_typeAOrthogonalGrassmannCompactFinite_iff A' b ρ).mp ⟨g, hg⟩
  obtain ⟨u', hu', _⟩ := (exists_injective_typeAOrthogonalGrassmannCompactFinite_iff A' b σ).mp ⟨g', hg'⟩
  exact exists_typeAOddGrassmannOrthogonalEquiv_of_matching_weights r A' A' hP hU ρ σ hsP hsU
    u u' hu hu' e e' φ φ' v w hv hw₀' μ hrot' he hvD (hm ▸ hwD) hvR hwR

end Langlands.RealCoveringGroups
