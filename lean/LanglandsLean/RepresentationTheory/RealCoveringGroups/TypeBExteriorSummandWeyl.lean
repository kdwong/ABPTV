import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerTensorPullback
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.MultiplicityTensorDirectSum
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.RepresentationTensorEigenspace
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDTableFour
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBMiddleExteriorSpherical

/-! Fixed-vector comparisons for the ordinary exterior and the two middle
Hodge contributions to the type B multiplicity. -/

noncomputable section

open Matrix Module Representation
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] tensorAddCommGroup

set_option quotPrecheck false
set_option Elab.async false

private def restrictSubrepresentation {k G H V : Type*} [Field k] [Monoid G] [Monoid H]
    [AddCommMonoid V] [Module k V] {ρ : Representation k H V}
    (C : Subrepresentation ρ) (p : G →* H) : Subrepresentation (ρ.comp p) where
  toSubmodule := C.toSubmodule
  apply_mem_toSubmodule g _ hv := C.apply_mem_toSubmodule (p g) hv

section FixedSpaces

variable {k G N X Y Z : Type*} [Field k] [Group G] [Group N]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z]

/-- The contragredient is Hom to the trivial one-dimensional representation. -/
private def dualEquivLinHomTrivial (ρ : Representation k G X) :
    Representation.Equiv ρ.dual (linHom ρ (Representation.trivial k G k)) := by
  refine Representation.Equiv.mk (LinearEquiv.refl k _) ?_
  intro g
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro x
  rfl

/-- A change of the source representation acts on Hom by inverse
precomposition. -/
private def representationLinHomSourceCongr {ρ : Representation k G X}
    {σ : Representation k G Y} (e : ρ.Equiv σ) (τ : Representation k G Z) :
    Representation.Equiv (linHom ρ τ) (linHom σ τ) := by
  let E : (X →ₗ[k] Z) ≃ₗ[k] (Y →ₗ[k] Z) :=
    LinearEquiv.arrowCongr e.toLinearEquiv (LinearEquiv.refl k Z)
  refine Representation.Equiv.mk E ?_
  intro g
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro y
  change τ g (f (ρ g⁻¹ (e.symm y))) = τ g (f (e.symm (σ g⁻¹ y)))
  exact congrArg (fun x ↦ τ g (f x))
    (e.symm.toIntertwiningMap.isIntertwining σ ρ g⁻¹ y).symm

private theorem invariantsSubsingleton_of_injective (H : Subgroup G)
    {α : Representation k G X} {β : Representation k G Y}
    (f : IntertwiningMap α β) (hf : Function.Injective f)
    (hβ : Subsingleton ↥(invariants (β.comp H.subtype))) :
    Subsingleton ↥(invariants (α.comp H.subtype)) := by
  let F (x : invariants (α.comp H.subtype)) :
      invariants (β.comp H.subtype) :=
    ⟨f x.val, fun h ↦ by
      change β h.val (f x.val) = f x.val
      rw [← f.isIntertwining α β h.val]
      exact congrArg f (x.property h)⟩
  exact ⟨fun x y ↦ Subtype.ext (hf (congrArg Subtype.val (hβ.elim (F x) (F y))))⟩

private def intertwiningMapDual {ρ : Representation k G X} {σ : Representation k G Y}
    (f : IntertwiningMap ρ σ) : IntertwiningMap σ.dual ρ.dual :=
  ⟨LinearMap.dualMap f.toLinearMap, fun g ↦ by
    apply LinearMap.ext
    intro ℓ
    apply LinearMap.ext
    intro x
    change ℓ (σ g⁻¹ (f x)) = ℓ (f (ρ g⁻¹ x))
    exact congrArg ℓ (f.isIntertwining ρ σ g⁻¹ x).symm⟩

private theorem intertwiningMapDual_injective_of_surjective
    {ρ : Representation k G X} {σ : Representation k G Y}
    (f : IntertwiningMap ρ σ) (hf : Function.Surjective f) :
    Function.Injective (intertwiningMapDual f) := by
  intro u v huv
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact LinearMap.congr_fun huv x

end FixedSpaces

set_option backward.isDefEq.respectTransparency false in
private def exteriorPowerPullbackEquivDual
    {G ι : Type*} [Group G] [Fintype ι] [LinearOrder ι]
    (p : G →* Matrix.specialOrthogonalGroup ι ℝ) (k : ℕ) :
    let α := (compactExteriorPowerRepresentation k).comp p
    Representation.Equiv α (Representation.dual α) := by
  let ρ := compactExteriorPowerRepresentation (ι := ι) k
  let α := ρ.comp p
  let e := compactExteriorPowerEquivDual (ι := ι) k
  refine Representation.Equiv.mk e.toLinearEquiv ?_
  intro g
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change (e (ρ (p g) x)) y = (e x) (ρ (p g⁻¹) y)
  rw [map_inv]
  exact LinearMap.congr_fun
    (e.toIntertwiningMap.isIntertwining ρ (Representation.dual ρ) (p g) x) y

section OrthogonalNormalizer

variable {J : Type} [Fintype J] [LinearOrder J]

local notation "I" => Unit ⊕ J
local notation "IL" => Unit ⊕ₗ J
local notation "O[" X "]" => (Matrix.specialOrthogonalGroup X ℝ : Type _)
local notation "shared" => (⟨Sum.inr, Sum.inr_injective⟩ : J ↪ I)
local notation "N" => orthogonalProductSplitNormalizer shared
local notation "M" => (orthogonalProductSplitWeylAction shared).ker
local notation "p" => ((MonoidHom.fst O[I] O[J]).comp (N).subtype)
local notation "q" => ((MonoidHom.snd O[I] O[J]).comp (N).subtype)
local notation "L[" r "]" => (compactExteriorPowerRepresentation (ι := I) r).comp p
local notation "R[" m "]" => (compactExteriorPowerRepresentation (ι := J) m).comp q
local notation "τ[" r "," m "]" => typeBExteriorTensorRepresentation (J := J) r m
local notation "B[" d "]" =>
  (signedSubsetRepresentation (ι := J) d).comp (typeB_splitWeylEquiv (J := J)).toMonoidHom
local notation "C[" m "," b "," h "," a "]" => typeBMiddleHodgeSubrepresentation (J := J) m b h a

set_option maxHeartbeats 600000 in
/-- The left exterior contragredient may be replaced by the left
exterior representation by means of the complex bilinear coordinate form. -/
def typeBExteriorDualTensorEquiv {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (r : ℕ) (η : Representation ℂ N Y) :
    Representation.Equiv (Representation.tprod (Representation.dual (L[r])) η)
      (Representation.tprod (L[r]) η) := by
  let A := compactExteriorPowerRepresentation (ι := I) r
  let d := compactExteriorPowerEquivDual (ι := IL) r
  let e : Module.Dual ℂ (⋀[ℂ]^r (I → ℂ)) ≃ₗ[ℂ] (⋀[ℂ]^r (I → ℂ)) :=
    d.toLinearEquiv.symm
  refine Representation.Equiv.mk
    (TensorProduct.congr e (LinearEquiv.refl ℂ Y)) ?_
  intro g
  apply TensorProduct.ext'
  intro f y
  change TensorProduct.congr e (LinearEquiv.refl ℂ Y)
      (TensorProduct.map ((Representation.dual (L[r])) g) (η g) (f ⊗ₜ[ℂ] y)) =
    TensorProduct.map ((L[r]) g) (η g)
      (TensorProduct.congr e (LinearEquiv.refl ℂ Y) (f ⊗ₜ[ℂ] y))
  rw [TensorProduct.map_tmul, TensorProduct.congr_tmul,
    TensorProduct.congr_tmul, TensorProduct.map_tmul]
  have hd : (Representation.dual (L[r])) g f = (Representation.dual A) (p g) f := by
    apply LinearMap.ext
    intro x
    change f (A (p g⁻¹) x) = f (A ((p g)⁻¹) x)
    rw [map_inv]
  rw [hd]
  exact congrArg (fun z ↦ z ⊗ₜ[ℂ] η g y)
    (d.symm.toIntertwiningMap.isIntertwining (Representation.dual A) A (p g) f)

/-- In incompatible degrees the ordinary exterior summand contributes
zero to the contravariant multiplicity. -/
theorem typeBExteriorDualTensor_invariants_subsingleton (r m : ℕ)
    (hr : 2 * r ≤ Fintype.card J + 1) (hm : 2 * m ≤ Fintype.card J)
    (hne : ¬ (r = m ∨ r = m + 1)) :
    Subsingleton (↥(invariants (((Representation.dual (L[r])).tprod (R[m])).comp
      (M).subtype))) := by
  let e := quotientInvariantsEquiv (k := ℂ) (G := N)
    (X := Module.Dual ℂ (⋀[ℂ]^r (I → ℂ)) ⊗[ℂ] (⋀[ℂ]^m (J → ℂ)))
    (Y := (⋀[ℂ]^r (I → ℂ)) ⊗[ℂ] (⋀[ℂ]^m (J → ℂ))) M
      (typeBExteriorDualTensorEquiv (J := J) r (R[m]))
  apply Subsingleton.intro
  intro x y
  apply e.injective
  have hz (z : ↥(invariants (k := ℂ) (G := M)
      (V := (⋀[ℂ]^r (I → ℂ)) ⊗[ℂ] (⋀[ℂ]^m (J → ℂ)))
      ((τ[r,m]).comp (M).subtype))) : z = 0 := by
    apply Subtype.ext
    by_contra hn
    exact hne (typeB_exteriorTensor_degrees_of_nonzero_invariant r m hr hm
      z.val hn z.property)
  exact (hz (e x)).trans (hz (e y)).symm

/-- The compatible ordinary exterior summand contributes the signed
subset representation of the selected degree. -/
def typeBExteriorDualTensorFixedEquiv [Nonempty J] (m d : ℕ) (additional : Bool)
    (hr : 2 * (m + additional.toNat) ≤ Fintype.card J + 1)
    (hm : 2 * m ≤ Fintype.card J)
    (hn : ¬ (m + additional.toNat = (Fintype.card J + 1) / 2 ∧ m = Fintype.card J / 2))
    (hd : if additional then m + d = Fintype.card J else d = m) :
    Representation.Equiv
      (((Representation.dual (L[m + additional.toNat])).tprod (R[m])).quotientToInvariants M)
      B[d] :=
  (quotientInvariantsEquiv M
    (typeBExteriorDualTensorEquiv (J := J) (m + additional.toNat) (R[m]))).trans
      (typeBExteriorTensorFixedEquiv (J := J) m d additional hr hm hn hd)

set_option backward.isDefEq.respectTransparency false in
/-- The right middle Hodge summand of a tensor representation is
the tensor with the right Hodge eigenspace. -/
def typeBExteriorTensorRightHodgeEquiv (m : ℕ)
    (h : Fintype.card J = 2 * m + false.toNat) (a : ℂ) :
    let hk : 2 * m = Fintype.card J := by simpa using h.symm
    let S := compactMiddleExteriorEigenspace (J := J) m hk a
    Representation.Equiv (Representation.tprod (L[m]) (S.toRepresentation.comp q))
      (C[m,false,h,a]).toRepresentation := by
  intro hk S
  exact representationTensorRightEigenspaceEquiv
    (α := L[m]) (β := R[m]) (restrictSubrepresentation S q)
    (C[m,false,h,a]) (orthogonalHodgeOperator (ι := J) m) a
    (by simp only [S, restrictSubrepresentation, compactMiddleExteriorEigenspace])
    (by rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The left middle Hodge summand of a tensor representation is
the tensor with the left Hodge eigenspace. -/
def typeBExteriorTensorLeftHodgeEquiv (m : ℕ)
    (h : Fintype.card J = 2 * m + true.toNat) (a : ℂ) :
    let hk : 2 * (m + 1) = Fintype.card IL := by simp at h ⊢; omega
    let S := compactMiddleExteriorEigenspace (J := IL) (m + 1) hk a
    Representation.Equiv (Representation.tprod (S.toRepresentation.comp p) (R[m]))
      (C[m,true,h,a]).toRepresentation := by
  intro hk S
  exact representationTensorLeftEigenspaceEquiv
    (α := L[m + 1]) (β := R[m]) (restrictSubrepresentation S p)
    (C[m,true,h,a]) (orthogonalHodgeOperator (ι := IL) (m + 1)) a
    (by simp only [S, restrictSubrepresentation, compactMiddleExteriorEigenspace])
    (by rfl)

/-- In even dimension each of the two right middle Hodge eigenspaces
gives the signed subset representation of middle degree. -/
def typeBExteriorRightMiddleFixedEquiv [Nonempty J] (m : ℕ)
    (h : Fintype.card J = 2 * m + false.toNat) (a : ℂ)
    (ha : a * a = (-1 : ℂ) ^ (m + false.toNat)) :
    let hk : 2 * m = Fintype.card J := by simpa using h.symm
    let S := compactMiddleExteriorEigenspace (J := J) m hk a
    Representation.Equiv
      (((Representation.dual (L[m])).tprod (S.toRepresentation.comp q)).quotientToInvariants M)
      B[m] := by
  intro hk S
  letI : AddCommGroup S.toSubmodule := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup ↥(C[m,false,h,a]).toSubmodule :=
    Module.addCommMonoidToAddCommGroup ℂ
  let e := typeBExteriorDualTensorEquiv (J := J) (Y := S.toSubmodule) m
    (S.toRepresentation.comp q)
  exact (quotientInvariantsEquiv M (e.trans (typeBExteriorTensorRightHodgeEquiv m h a))).trans
    (typeBMiddleHodgeFixedEquiv (J := J) m m false h a ha (by simp))

set_option backward.isDefEq.respectTransparency false in
/-- In odd dimension the contravariant multiplicity for each left
middle Hodge eigenspace is the signed subset representation in the
left exterior degree. -/
def typeBExteriorLeftMiddleFixedEquiv [Nonempty J] (m : ℕ)
    (h : Fintype.card J = 2 * m + true.toNat) (a : ℂ)
    (ha : a * a = (-1 : ℂ) ^ (m + true.toNat)) :
    let hk : 2 * (m + 1) = Fintype.card IL := by simp at h ⊢; omega
    let S := compactMiddleExteriorEigenspace (J := IL) (m + 1) hk a
    Representation.Equiv
      (((Representation.dual (S.toRepresentation.comp p)).tprod
        (R[m])).quotientToInvariants M) B[m + 1] := by
  intro hk S
  letI : AddCommGroup S.toSubmodule := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup ↥(C[m,true,h,a]).toSubmodule :=
    Module.addCommMonoidToAddCommGroup ℂ
  let A : Representation ℂ N S.toSubmodule := S.toRepresentation.comp p
  let R : Representation ℂ N (⋀[ℂ]^m (J → ℂ)) := R[m]
  let t := Representation.trivial ℂ N ℂ
  let e := representationDualTensorEquiv (k := ℂ) (G := N)
    (X := S.toSubmodule) (Y := ⋀[ℂ]^m (J → ℂ)) A R
  let d := (exteriorPowerPullbackEquivDual (G := N) (ι := J) q m).trans
    (dualEquivLinHomTrivial R)
  refine (quotientInvariantsEquiv (k := ℂ) (G := N)
    (X := Module.Dual ℂ S.toSubmodule ⊗[ℂ] (⋀[ℂ]^m (J → ℂ)))
    (Y := S.toSubmodule →ₗ[ℂ] (⋀[ℂ]^m (J → ℂ))) M e).trans ?_
  refine (normalizerMultiplicityEquiv M A d).trans ?_
  refine (normalizerMultiplicityTensorHomEquiv M A R t).symm.trans ?_
  refine (quotientInvariantsEquiv M (representationLinHomSourceCongr
    (typeBExteriorTensorLeftHodgeEquiv (J := J) m h a) t)).trans ?_
  exact typeBMiddleHodgeSphericalEquiv (J := J) m (m + 1) true h a ha
    (by simp at h ⊢; omega)

set_option backward.isDefEq.respectTransparency false in
/-- The right Hodge constituent cannot contribute when the ambient
ordinary exterior powers have no fixed tensors. -/
theorem typeBExteriorRightHodge_invariants_subsingleton (r m : ℕ)
    (hr : 2 * r ≤ Fintype.card J + 1) (hm : 2 * m = Fintype.card J) (a : ℂ)
    (hne : ¬ (r = m ∨ r = m + 1)) :
    let S := compactMiddleExteriorEigenspace (J := J) m hm a
    Subsingleton ↥(invariants
      (((Representation.dual (L[r])).tprod (S.toRepresentation.comp q)).comp (M).subtype)) := by
  intro S
  let T : Representation ℂ N _ := Representation.dual (L[r])
  let j : IntertwiningMap (S.toRepresentation.comp q) (R[m]) :=
    ⟨S.toSubmodule.subtype, fun _ ↦ rfl⟩
  let i : IntertwiningMap T T := IntertwiningMap.id T
  apply invariantsSubsingleton_of_injective M (i.tensor j)
  · let : Module.Free ℂ (Module.Dual ℂ (⋀[ℂ]^r (I → ℂ))) := Module.Free.of_divisionRing ℂ _
    let : Module.Free ℂ S.toSubmodule := Module.Free.of_divisionRing ℂ S.toSubmodule
    exact TensorProduct.map_injective_of_flat_flat _ _ Function.injective_id Subtype.val_injective
  · exact typeBExteriorDualTensor_invariants_subsingleton (J := J) r m hr hm.le hne

set_option backward.isDefEq.respectTransparency false in
/-- The dual of a left Hodge constituent embeds in the dual of the
ordinary exterior power by precomposition with the Hodge projection. -/
theorem typeBExteriorLeftHodge_invariants_subsingleton (r m : ℕ)
    (hr : 2 * r = Fintype.card IL) (hm : 2 * m ≤ Fintype.card J) (a : ℂ)
    (ha : a * a = (-1 : ℂ)^r) (hne : ¬ (r = m ∨ r = m + 1)) :
    let S := compactMiddleExteriorEigenspace (J := IL) r hr a
    Subsingleton ↥(invariants
      (((Representation.dual (S.toRepresentation.comp p)).tprod (R[m])).comp
        (M).subtype)) := by
  intro S
  letI : AddCommGroup S.toSubmodule := Module.addCommMonoidToAddCommGroup ℂ
  let A : Representation ℂ N S.toSubmodule := S.toRepresentation.comp p
  let D := compactMiddleExteriorProjection (J := IL) r hr a ha
  let j : IntertwiningMap (L[r]) A :=
    ⟨D.toLinearMap, fun g ↦ D.isIntertwining' (p g)⟩
  have hj : Function.Surjective j := compactMiddleExteriorProjection_surjective r hr a ha
  let i := intertwiningMapDual (k := ℂ) (G := N)
    (X := ⋀[ℂ]^r (I → ℂ)) (Y := S.toSubmodule) j
  let e : IntertwiningMap (R[m]) (R[m]) := IntertwiningMap.id (R[m])
  apply invariantsSubsingleton_of_injective M (i.tensor e)
  · let : Module.Free ℂ (Module.Dual ℂ (⋀[ℂ]^r (I → ℂ))) := Module.Free.of_divisionRing ℂ _
    let : Module.Free ℂ (⋀[ℂ]^m (J → ℂ)) := Module.Free.of_divisionRing ℂ _
    have hi : Function.Injective i :=
      intertwiningMapDual_injective_of_surjective (k := ℂ) (G := N)
        (X := ⋀[ℂ]^r (I → ℂ)) (Y := S.toSubmodule) j hj
    exact TensorProduct.map_injective_of_flat_flat _ _ hi Function.injective_id
  · have hr' : 2 * r ≤ Fintype.card J + 1 := by simpa [Nat.add_comm] using hr.le
    exact typeBExteriorDualTensor_invariants_subsingleton (J := J) r m hr' hm hne

end OrthogonalNormalizer

end Langlands.RealCoveringGroups
