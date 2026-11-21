import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBExteriorTensorWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBMiddleExteriorHodge

/-! # Coordinates in the type B middle Hodge decomposition

Home node: unitary_shimura.type_b_middle_exterior_hodge.
-/

noncomputable section

open Matrix Module Representation Set
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "I" => (Unit ⊕ J)
local notation "IL" => (Unit ⊕ₗ J)
local notation "z" => (toLex (Sum.inl () : I) : IL)
local notation "X[" k "]" => powersetCard J k
local notation "W[" X "," k "]" => (⋀[ℂ]^k (X → ℂ))
local notation "V[" r "," s "]" => (W[I,r] ⊗[ℂ] W[J,s])
local notation "P[" k "," b "]" => (powersetCard IL (k + Bool.toNat b) × X[k])
local notation "B[" k "," b "]" => Basis.tensorProduct
  (Basis.exteriorPower (k + Bool.toNat b) (Pi.basisFun ℂ IL)) (Basis.exteriorPower k (Pi.basisFun ℂ J))
set_option quotPrecheck false in
local notation "e" => (⟨Sum.inr, Sum.inr_injective⟩ : J ↪ I)
local notation "N" => orthogonalProductSplitNormalizer e
set_option quotPrecheck false in
local notation "M" => (orthogonalProductSplitWeylAction e).ker
local notation "ρ[" k "," b "]" => typeBExteriorTensorRepresentation (J := J) (k + Bool.toNat b) k
local notation "H[" k "," b "]" => typeBExteriorHodge (J := J) k b

local instance typeBMiddleHodgeCoordinateModule (r s : ℕ) : Module ℂ V[r,s] := TensorProduct.instModule

local instance typeBMiddleHodgeCoordinateAddCommGroup (r s : ℕ) : AddCommGroup V[r,s] :=
  Module.addCommMonoidToAddCommGroup ℂ

omit [LinearOrder J] in
private theorem card_right_middle (k : ℕ) (h : Fintype.card J = 2 * k) :
    k + k = Fintype.card J := by omega

omit [LinearOrder J] in
private theorem card_left_middle (k : ℕ) (h : Fintype.card J = 2 * k + 1) :
    k + 1 + (k + 1) = Fintype.card IL := by
  change _ = Fintype.card (Unit ⊕ J)
  simp only [Fintype.card_sum, Fintype.card_unit]
  omega

private def hodgeIndex (k : ℕ) (b : Bool)
    (h : Fintype.card J = 2 * k + b.toNat) : Equiv.Perm P[k,b] :=
  match b with
  | false => Equiv.prodCongr (Equiv.refl _) (powersetCard.compl (card_right_middle k h))
  | true => Equiv.prodCongr (powersetCard.compl (card_left_middle k h)) (Equiv.refl _)

private def hodgeSign (k : ℕ) (b : Bool)
    (h : Fintype.card J = 2 * k + b.toNat) : P[k,b] → ℂ :=
  match b with
  | false => fun p ↦ orthogonalHodgeSign (card_right_middle k h) p.2
  | true => fun p ↦ orthogonalHodgeSign (card_left_middle k h) p.1

private theorem hodgeIndex_involutive (k : ℕ) (b : Bool)
    (h : Fintype.card J = 2 * k + b.toNat) (p : P[k,b]) :
    hodgeIndex k b h (hodgeIndex k b h p) = p := by
  cases b with
  | false => exact Prod.ext rfl (Subtype.ext (compl_compl p.2.val))
  | true => exact Prod.ext (Subtype.ext (compl_compl p.1.val)) rfl

private theorem hodgeSign_ne_zero (k : ℕ) (b : Bool)
    (h : Fintype.card J = 2 * k + b.toNat) (p : P[k,b]) :
    hodgeSign k b h p ≠ 0 := by
  cases b with
  | false =>
    change orthogonalHodgeSign (card_right_middle k h) p.2 ≠ 0
    rcases orthogonalHodgeSign_eq_one_or_neg_one (card_right_middle k h) p.2 with he | he <;>
      simp [he]
  | true =>
    change orthogonalHodgeSign (card_left_middle k h) p.1 ≠ 0
    rcases orthogonalHodgeSign_eq_one_or_neg_one (card_left_middle k h) p.1 with he | he <;>
      simp [he]

set_option backward.isDefEq.respectTransparency false in
private theorem hodge_basis (k : ℕ) (b : Bool)
    (h : Fintype.card J = 2 * k + b.toNat) (p : P[k,b]) :
    H[k,b] (B[k,b] p) = hodgeSign k b h p • B[k,b] (hodgeIndex k b h p) := by
  cases b with
  | false => exact typeBExteriorHodge_right_basis k (card_right_middle k h) p.1 p.2
  | true => exact typeBExteriorHodge_left_basis k (card_left_middle k h) p.1 p.2

set_option backward.isDefEq.respectTransparency false in
private theorem hodge_coord (k : ℕ) (b : Bool) (h : Fintype.card J = 2 * k + b.toNat)
    (x : V[k + b.toNat,k]) (p : P[k,b]) :
    B[k,b].repr (H[k,b] x) p = hodgeSign k b h (hodgeIndex k b h p) *
      B[k,b].repr x (hodgeIndex k b h p) := by
  let C := hodgeIndex k b h
  let ν := hodgeSign k b h
  have he : (B[k,b].coord p).comp H[k,b] = ν (C p) • B[k,b].coord (C p) := by
    apply (B[k,b]).ext
    intro q
    simp only [LinearMap.comp_apply, hodge_basis k b h, map_smul, LinearMap.smul_apply,
      Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    change ν q * (if C q = p then 1 else 0) =
      ν (C p) * (if q = C p then 1 else 0)
    by_cases hq : q = C p
    · subst q
      rw [hodgeIndex_involutive k b h]
      simp
    · have hp : C q ≠ p := fun hh ↦ hq ((hodgeIndex_involutive k b h q).symm.trans (congrArg C hh))
      rw [if_neg hp, if_neg hq, mul_zero, mul_zero]
  exact LinearMap.congr_fun he x

omit [Fintype J] in
private theorem exteriorIndex_of_membership {k : ℕ} (b : Bool)
    (S : powersetCard IL (k + b.toNat)) (T : X[k])
    (h0 : z ∈ S ↔ b = true)
    (h1 : ∀ j, toLex (Sum.inr j : I) ∈ S ↔ j ∈ T) :
    S = typeBExteriorIndex b T := by
  apply Subtype.ext
  ext i
  refine Lex.rec (fun j ↦ ?_) i
  cases j with
  | inl u =>
    cases u
    exact h0.trans (mem_typeBExteriorIndex_additional b T).symm
  | inr j => exact (h1 j).trans (mem_typeBExteriorIndex_shared b T j).symm

private theorem hodgeIndex_diag_off [Nonempty J] (k : ℕ) (b : Bool)
    (h : Fintype.card J = 2 * k + b.toNat) (T : X[k]) :
    let p := hodgeIndex k b h (typeBExteriorIndex b T, T)
    p.1 ≠ typeBExteriorIndex b p.2 := by
  intro p he
  cases b with
  | false =>
    change typeBExteriorIndex false T =
      typeBExteriorIndex false (powersetCard.compl (card_right_middle k h) T) at he
    obtain ⟨j⟩ := ‹Nonempty J›
    have hh : j ∈ T ↔ j ∈ powersetCard.compl (card_right_middle k h) T := by
      rw [← mem_typeBExteriorIndex_shared false T j, he, mem_typeBExteriorIndex_shared]
    rw [powersetCard.mem_compl] at hh
    tauto
  | true =>
    change powersetCard.compl (card_left_middle k h) (typeBExteriorIndex true T) =
      typeBExteriorIndex true T at he
    have hz : z ∈ typeBExteriorIndex true T :=
      (mem_typeBExteriorIndex_additional true T).mpr rfl
    have hn : z ∉ powersetCard.compl (card_left_middle k h) (typeBExteriorIndex true T) := by
      rw [powersetCard.mem_compl]
      exact not_not.mpr hz
    exact hn (he.symm ▸ hz)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
private theorem invariant_support_hodge (k : ℕ) (b : Bool)
    (h : Fintype.card J = 2 * k + b.toNat) (x : V[k + b.toNat,k])
    (hx : x ∈ Representation.invariants ((ρ[k,b]).comp (M).subtype))
    (p : P[k,b]) (hp : B[k,b].repr x p ≠ 0) :
    p.1 = typeBExteriorIndex b p.2 ∨
      (hodgeIndex k b h p).1 = typeBExteriorIndex b (hodgeIndex k b h p).2 := by
  have hr : 2 * (k + b.toNat) ≤ Fintype.card J + 1 := by
    cases b <;> simp at h ⊢ <;> omega
  have hs : 2 * k ≤ Fintype.card J := by omega
  let R := Finset.univ.filter fun j ↦ toLex (Sum.inr j : I) ∈ p.1.val
  rcases typeB_exteriorTensor_support_of_bounded_degrees _ k hr hs x hx p hp with he | hc
  · obtain ⟨hR, hd⟩ := he
    left
    apply exteriorIndex_of_membership b p.1 p.2
    · cases b with
      | false =>
        simp only [Bool.false_eq_true, iff_false]
        intro hz
        change z ∈ p.1.val at hz
        rw [if_pos hz] at hd
        change k + 0 = k + 1 at hd
        omega
      | true =>
        simp only [iff_true]
        by_contra hz
        change z ∉ p.1.val at hz
        rw [if_neg hz, add_zero] at hd
        change k + 1 = k at hd
        omega
    · intro j
      change toLex (Sum.inr j : I) ∈ p.1.val ↔ j ∈ p.2.val
      have hj := congrArg (fun T : Finset J ↦ j ∈ T) hR
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using iff_of_eq hj
  · obtain ⟨hR, hz, _, _⟩ := hc
    have hRc : R = p.2.valᶜ := by
      rw [hR, compl_compl]
    have hshared (j : J) :
        toLex (Sum.inr j : I) ∈ p.1.val ↔ j ∉ p.2.val := by
      have hj := congrArg (fun S : Finset J ↦ j ∈ S) hRc
      simpa only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] using iff_of_eq hj
    right
    cases b with
    | false =>
      change p.1 = typeBExteriorIndex false (powersetCard.compl (card_right_middle k h) p.2)
      apply exteriorIndex_of_membership false p.1 (powersetCard.compl (card_right_middle k h) p.2)
      · simp only [Bool.false_eq_true, iff_false]
        exact hz
      · intro j
        rw [powersetCard.mem_compl]
        exact hshared j
    | true =>
      change powersetCard.compl (card_left_middle k h) p.1 = typeBExteriorIndex true p.2
      apply exteriorIndex_of_membership true (powersetCard.compl (card_left_middle k h) p.1) p.2
      · rw [powersetCard.mem_compl]
        simp only [iff_true]
        exact hz
      · intro j
        rw [powersetCard.mem_compl]
        change (toLex (Sum.inr j : I) ∉ p.1.val) ↔ j ∈ p.2.val
        rw [hshared, not_not]

set_option backward.isDefEq.respectTransparency false in
private theorem diagonalProjection_hodgeLift_zero [Nonempty J] (k : ℕ) (b : Bool)
    (h : Fintype.card J = 2 * k + b.toNat) (f : X[k] → ℂ) :
    typeBExteriorDiagonalProjection k b (H[k,b] (typeBExteriorDiagonalLift k b f)) = 0 := by
  funext S
  change B[k,b].repr (H[k,b] (typeBExteriorDiagonalLift k b f))
    (typeBExteriorIndex b S, S) = 0
  rw [hodge_coord k b h, typeBExteriorDiagonalLift_coord,
    if_neg (hodgeIndex_diag_off k b h S), mul_zero]

set_option quotPrecheck false in
local notation "U[" k "," b "," a "]" =>
  (Representation.invariants ((ρ[k,b]).comp (M).subtype) ⊓ (H[k,b]).eigenspace a)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- The diagonal projection identifies the kernel-fixed vectors in a middle
Hodge eigenspace with the space of coefficient functions on shared subsets.

Blueprint: unitary_shimura.type_b_middle_exterior_hodge
-/
def typeBMiddleHodgeCoordinateEquiv [Nonempty J] (k : ℕ) (b : Bool)
    (h : Fintype.card J = 2 * k + b.toNat) (a : ℂ)
    (ha : a * a = (-1 : ℂ) ^ (k + b.toNat)) :
    (X[k] → ℂ) ≃ₗ[ℂ] ↥(U[k,b,a]) := by
  let L := typeBExteriorDiagonalLift (J := J) k b
  let P := typeBExteriorDiagonalProjection (J := J) k b
  let H := H[k,b]
  let I₀ := Representation.invariants ((ρ[k,b]).comp (M).subtype)
  let G := L + a⁻¹ • H.comp L
  have ha₀ : a ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at ha
    exact (pow_ne_zero _ (by norm_num)) ha.symm
  have hH (x : V[k + b.toNat,k]) (hx : x ∈ I₀) : H x ∈ I₀ := by
    rw [Representation.mem_invariants] at hx ⊢
    intro g
    change ρ[k,b] g.val (H x) = H x
    have he := typeBExteriorHodge_commutes (J := J) k b h g.val x
    exact he.symm.trans (congrArg H (hx g))
  have hG (f : X[k] → ℂ) : G f ∈ U[k,b,a] := by
    apply Submodule.mem_inf.mpr
    constructor
    · exact I₀.add_mem (typeBExteriorDiagonalLift_mem_invariants k b f)
        (I₀.smul_mem _ (hH (L f) (typeBExteriorDiagonalLift_mem_invariants k b f)))
    · apply Module.End.mem_eigenspace_iff.mpr
      change H (L f + a⁻¹ • H (L f)) = a • (L f + a⁻¹ • H (L f))
      rw [map_add, map_smul, show H (H (L f)) = (-1 : ℂ) ^ (k + b.toNat) • L f from
        typeBExteriorHodge_sq k b h (L f), ← ha, smul_smul, inv_mul_cancel_left₀ ha₀,
        smul_add, smul_smul, mul_inv_cancel₀ ha₀, one_smul]
      exact add_comm _ _
  have hPG (f : X[k] → ℂ) : P (G f) = f := by
    change P (L f + a⁻¹ • H (L f)) = f
    rw [map_add, map_smul, show P (H (L f)) = 0 from diagonalProjection_hodgeLift_zero k b h f,
      smul_zero, add_zero]
    exact typeBExteriorDiagonalProjection_lift k b f
  let P₀ := P.comp (U[k,b,a]).subtype
  have hinj : Function.Injective P₀ := by
    apply (injective_iff_map_eq_zero P₀).mpr
    intro x hx
    obtain ⟨hxI, hxH⟩ := Submodule.mem_inf.mp x.property
    have hxE : H x.val = a • x.val := Module.End.mem_eigenspace_iff.mp hxH
    have hzero (p : P[k,b]) (hp : p.1 = typeBExteriorIndex b p.2) :
        B[k,b].repr x.val p = 0 := by
      have he := congrFun hx p.2
      change B[k,b].repr x.val (typeBExteriorIndex b p.2, p.2) = 0 at he
      have hp' : p = (typeBExteriorIndex b p.2, p.2) := Prod.ext hp rfl
      exact (congrArg (B[k,b].repr x.val) hp').trans he
    apply Subtype.ext
    apply (B[k,b]).repr.injective
    apply Finsupp.ext
    intro p
    change B[k,b].repr x.val p = B[k,b].repr (0 : V[k + b.toNat,k]) p
    have h0 : B[k,b].repr (0 : V[k + b.toNat,k]) = 0 := (B[k,b]).repr.map_zero
    rw [h0, Finsupp.zero_apply]
    by_contra hp
    rcases invariant_support_hodge k b h x.val hxI p hp with hd | hd
    · exact hp (hzero p hd)
    · have he := congrArg
        (fun y : V[k + b.toNat,k] ↦ B[k,b].repr y (hodgeIndex k b h p)) hxE
      change B[k,b].repr (H[k,b] x.val) (hodgeIndex k b h p) =
        B[k,b].repr (a • x.val) (hodgeIndex k b h p) at he
      rw [hodge_coord k b h, hodgeIndex_involutive k b h, map_smul, Finsupp.smul_apply, smul_eq_mul,
        hzero _ hd, mul_zero] at he
      exact hp ((mul_eq_zero.mp he).resolve_left (hodgeSign_ne_zero k b h p))
  refine
    { toFun := fun f ↦ ⟨G f, hG f⟩
      invFun := P₀
      left_inv := hPG
      right_inv := fun x ↦ hinj (hPG (P₀ x))
      map_add' := fun f g ↦ Subtype.ext (map_add G f g)
      map_smul' := fun c f ↦ Subtype.ext (map_smul G c f) }

theorem typeBMiddleHodgeCoordinateEquiv_apply [Nonempty J] (k : ℕ) (b : Bool)
    (h : Fintype.card J = 2 * k + b.toNat) (a : ℂ)
    (ha : a * a = (-1 : ℂ) ^ (k + b.toNat)) (f : X[k] → ℂ) :
    (typeBMiddleHodgeCoordinateEquiv k b h a ha f).val =
      typeBExteriorDiagonalLift k b f + a⁻¹ • H[k,b] (typeBExteriorDiagonalLift k b f) :=
  rfl

set_option quotPrecheck false in
local notation "S[" k "," b "," h "," a "]" => typeBMiddleHodgeSubrepresentation (J := J) k b h a
set_option quotPrecheck false in
local notation "μ[" k "," b "," h "," a "]" => (S[k,b,h,a]).toRepresentation
set_option quotPrecheck false in
local notation "T[" l "]" => (signedSubsetRepresentation (ι := J) l).comp
  (typeB_splitWeylEquiv (J := J)).toMonoidHom

local instance typeBMiddleHodgeSubspaceAddCommGroup (k : ℕ) (b : Bool)
    (h : Fintype.card J = 2 * k + b.toNat) (a : ℂ) :
    AddCommGroup ↥(S[k,b,h,a]).toSubmodule :=
  Module.addCommMonoidToAddCommGroup ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The fixed vectors of each middle Hodge eigenspace in type B afford the
signed subset representation of the indicated degree.

Blueprint: unitary_shimura.type_b_middle_exterior_hodge
-/
def typeBMiddleHodgeFixedEquiv [Nonempty J] (k l : ℕ) (b : Bool)
    (h : Fintype.card J = 2 * k + b.toNat) (a : ℂ)
    (ha : a * a = (-1 : ℂ) ^ (k + b.toNat))
    (hl : if b then k + l = Fintype.card J else l = k) :
    Representation.Equiv (Representation.quotientToInvariants μ[k,b,h,a] M) T[l] := by
  let E₀ := exists_typeBExteriorSubsetEquiv (J := J) k l b hl
  let E := E₀.choose
  let S := S[k,b,h,a]
  let τ := μ[k,b,h,a]
  let F := Representation.invariants (τ.comp (M).subtype)
  let U := U[k,b,a]
  have hmem (x : S.toSubmodule) :
      x ∈ F ↔ x.val ∈ Representation.invariants ((ρ[k,b]).comp (M).subtype) := by
    change (∀ g : ↥M, τ g.val x = x) ↔ (∀ g : ↥M, ρ[k,b] g.val x.val = x.val)
    exact ⟨fun hx g ↦ congrArg Subtype.val (hx g), fun hx g ↦ Subtype.ext (hx g)⟩
  let A : U ≃ₗ[ℂ] F :=
    { toFun := fun x ↦ ⟨⟨x.val, x.property.2⟩, (hmem _).mpr x.property.1⟩
      invFun := fun x ↦ ⟨x.val.val, ⟨(hmem x.val).mp x.property, x.val.property⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
  let C := typeBMiddleHodgeCoordinateEquiv (J := J) k b h a ha
  refine (Representation.Equiv.mk (E.symm.trans (C.trans A)) ?_).symm
  intro q
  refine Quotient.inductionOn q ?_
  intro g
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  let w := orthogonalProductSplitWeylAction e g
  let v := E.symm f
  let d := if b then totalCoordinateSign w else 1
  have hd : E.symm (signedSubsetRepresentation l w f) = d • signedSubsetRepresentation k w v := by
    apply E.injective
    rw [E.apply_symm_apply, E₀.choose_spec w v]
    exact congrArg (signedSubsetRepresentation l w) (E.apply_symm_apply f).symm
  change (C (E.symm (signedSubsetRepresentation l w f))).val = ρ[k,b] g (C v).val
  have hc (u : X[k] → ℂ) : (C u).val =
      typeBExteriorDiagonalLift k b u + a⁻¹ • H[k,b] (typeBExteriorDiagonalLift k b u) :=
    typeBMiddleHodgeCoordinateEquiv_apply k b h a ha u
  let L := typeBExteriorDiagonalLift (J := J) k b
  let u := d • signedSubsetRepresentation k w v
  have h₁ : ρ[k,b] g (L v) = L u :=
    (typeBExteriorDiagonalLift_intertwines k b g v).trans (map_smul L d _).symm
  have h₂ : ρ[k,b] g (H[k,b] (L v)) = H[k,b] (L u) :=
    (typeBExteriorHodge_commutes (J := J) k b h g (L v)).symm.trans (congrArg H[k,b] h₁)
  rw [hd, hc, hc]
  change L u + a⁻¹ • H[k,b] (L u) = ρ[k,b] g (L v + a⁻¹ • H[k,b] (L v))
  rw [map_add, map_smul (ρ[k,b] g), h₁, h₂]

set_option backward.isDefEq.respectTransparency false in
/-- The spherical multiplicity of a maximal-degree type B Hodge eigenspace
is the signed subset representation of the indicated degree.

Blueprint: unitary_shimura.type_b_middle_exterior_hodge
-/
def typeBMiddleHodgeSphericalEquiv [Nonempty J] (k l : ℕ) (b : Bool)
    (h : Fintype.card J = 2 * k + b.toNat) (a : ℂ)
    (ha : a * a = (-1 : ℂ) ^ (k + b.toNat))
    (hl : if b then k + l = Fintype.card J else l = k) :
    Representation.Equiv
      (normalizerMultiplicityRepresentation M μ[k,b,h,a] (Representation.trivial ℂ N ℂ))
      T[l] :=
  typeBSphericalEquiv_of_fixedEquiv (J := J) μ[k,b,h,a] l
    (typeBMiddleHodgeFixedEquiv (J := J) k l b h a ha hl)

/-- The whole spherical multiplicity of each maximal-degree type B
Hodge eigenspace is irreducible.

Blueprint: unitary_shimura.type_b_middle_exterior_hodge
-/
theorem typeBMiddleHodgeSpherical_irreducible [Nonempty J] (k l : ℕ) (b : Bool)
    (h : Fintype.card J = 2 * k + b.toNat) (a : ℂ)
    (ha : a * a = (-1 : ℂ) ^ (k + b.toNat))
    (hl : if b then k + l = Fintype.card J else l = k) :
    Representation.IsIrreducible
      (normalizerMultiplicityRepresentation M μ[k,b,h,a] (Representation.trivial ℂ N ℂ)) := by
  have hl' : l ≤ Fintype.card J := by
    cases b
    · simp only [Bool.false_eq_true, if_false] at hl
      omega
    · simp only [if_true] at hl
      omega
  let w := typeB_splitWeylEquiv (J := J)
  have hT : Representation.IsIrreducible T[l] :=
    (irreducible_comp_surjective_iff w.toMonoidHom w.surjective
      (signedSubsetRepresentation (ι := J) l)).mpr (signedSubsetRepresentation_irreducible l hl')
  exact @irreducible_of_representationEquiv _ _ _ _ _ _ _ _ _ T[l] hT
    (typeBMiddleHodgeSphericalEquiv (J := J) k l b h a ha hl)

end Langlands.RealCoveringGroups
