import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedCartanCharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCharacterAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInductionStages
import Mathlib.Algebra.Group.Action.TransferInstance

/-! # Tensoring by the associated pseudospherical character

A character of the projected centre extends to the original compact Cartan.
On a genuine pseudospherical class, its tensor product depends only on the
restriction to the projected centre, by the central-character classification.
-/

noncomputable section

open CategoryTheory
open scoped MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

/-- Multiplication identifies the tensor product by a one-dimensional
character with the corresponding scalar twist. -/
def characterTensorEquivScalarTwist
    {D V : Type*} [Group D] [AddCommGroup V] [Module ℂ V]
    (χ : D →* ℂˣ) (ρ : Representation ℂ D V) :
    ((scalarCharacterTwist χ (1 : Representation ℂ D ℂ)).tprod ρ).Equiv
      (scalarCharacterTwist χ ρ) := by
  refine Representation.Equiv.mk (TensorProduct.lid ℂ V) fun g ↦ ?_
  apply TensorProduct.ext'
  intro a v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.tprod_apply,
    TensorProduct.map_tmul, TensorProduct.lid_tmul, scalarCharacterTwist, MonoidHom.coe_mk,
    OneHom.coe_mk, LinearMap.smul_apply, MonoidHom.one_apply, Module.End.one_apply]
  simp only [map_smul, smul_smul, smul_eq_mul]

private theorem scalarCharacterTwist_irreducible
    {D V : Type*} [Group D] [AddCommGroup V] [Module ℂ V]
    (χ : D →* ℂˣ) (ρ : Representation ℂ D V) [Representation.IsIrreducible ρ] :
    Representation.IsIrreducible (scalarCharacterTwist χ ρ) := by
  let e : Subrepresentation (scalarCharacterTwist χ ρ) ≃o Subrepresentation ρ := {
    toFun := fun W ↦ ⟨W.toSubmodule, fun g v hv ↦ by
      have hw := W.toSubmodule.smul_mem (↑((χ g)⁻¹) : ℂ) (W.apply_mem_toSubmodule g hv)
      change (↑((χ g)⁻¹) : ℂ) • ((χ g : ℂ) • ρ g v) ∈ W.toSubmodule at hw
      rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hw⟩
    invFun := fun W ↦ ⟨W.toSubmodule, fun g v hv ↦
      W.toSubmodule.smul_mem (χ g : ℂ) (W.apply_mem_toSubmodule g hv)⟩
    left_inv := fun _ ↦ Subrepresentation.toSubmodule_injective rfl
    right_inv := fun _ ↦ Subrepresentation.toSubmodule_injective rfl
    map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff.mpr inferInstance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The image of transpose acts on the representation classes by tensoring
with any extension of the corresponding character to the original compact
Cartan. Between any two classes there is a unique acting character. -/
def AssociatedCharacterTensorActionOnClasses
    {M' M D J : Type*} [Group M'] [CommGroup M] [Group D]
    (C : RealCoveringGroup.AlgebraicDoubleCover M D) (n : J → Subgroup.center D)
    (p : M' →* (Subgroup.center D).map C.proj) (P : ObjectProperty (FDRep ℂ D)) : Prop :=
  let Z := (Subgroup.center D).map C.proj
  let pZ := C.proj.subgroupMap (Subgroup.center D)
  let H : Subgroup Z := Subgroup.closure (Set.range (pZ ∘ n))
  let A : Subgroup (M' →* ℂˣ) :=
    (MonoidHom.compHom' (P := ℂˣ) ((QuotientGroup.mk' H).comp p)).range
  let X := Quotient (isIsomorphicSetoid P.FullSubcategory)
  ∃ act : A →* Equiv.Perm X,
    (∀ x y : X, ∃! δ : A, (act δ).toFun x = y) ∧
    ∀ δ : A,
      (∃ ξ : M →* ℂˣ, ξ.comp (Z.subtype.comp p) = δ.val) ∧
      ∀ (ξ : M →* ℂˣ), ξ.comp (Z.subtype.comp p) = δ.val →
        ∀ π : P.FullSubcategory,
          ∃ h : P (FDRep.of (scalarCharacterTwist (ξ.comp C.proj) π.obj.ρ)),
            (act δ).toFun (Quotient.mk _ π) = Quotient.mk _ ⟨_, h⟩

section

variable {M' M D I J : Type*} [Group M'] [CommGroup M] [Group D]
    (C : RealCoveringGroup.AlgebraicDoubleCover M D) (m : I → M')
    (n : J → Subgroup.center D)

local notation "Z₀" => (Subgroup.center D).map C.proj
local notation "pZ" => C.proj.subgroupMap (Subgroup.center D)
local notation "H" => Subgroup.closure (Set.range (fun j ↦ pZ (n j)))
local notation "Q" => Z₀ ⧸ H
local notation "q" => QuotientGroup.mk' H
local notation "S" => Set.ofPred (fun χ : Subgroup.center D →* ℂˣ ↦
  (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1 ∧ ∀ j, χ (n j) = 1)

set_option backward.isDefEq.respectTransparency false in
set_option quotPrecheck false in
set_option maxHeartbeats 1500000 in
/-- The image of transpose acts freely and transitively between any two
genuine pseudospherical classes. Every extension of an acting character to
the original compact Cartan yields the same tensor twist on these classes. -/
theorem associated_pseudospherical_tensor_action
    [Fintype D] [Finite M] (p : M' →* Z₀) (hp : Function.Surjective p)
    (P : ObjectProperty (FDRep ℂ D))
    (hP : ∀ π : FDRep ℂ D,
      P π ↔ Representation.IsIrreducible π.ρ ∧ ∃ χ : S, HasCentralCharacter π.ρ χ.1) :
    AssociatedCharacterTensorActionOnClasses C n p P := by
  let Classes := Quotient (isIsomorphicSetoid P.FullSubcategory)
  let T' : (Q →* ℂˣ) →* (M' →* ℂˣ) := MonoidHom.compHom' ((q).comp p)
  have hs : Function.Surjective ((q).comp p) := (QuotientGroup.mk'_surjective H).comp hp
  have hi : Function.Injective T' := by
    intro ξ ζ h
    apply MonoidHom.ext
    intro z
    obtain ⟨x, hx⟩ := hs z
    rw [← hx]
    exact DFunLike.congr_fun h x
  let eT := MonoidHom.ofInjective hi
  have hspec (χ : Subgroup.center D →* ℂˣ) (hχ : χ ∈ S) :
      (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1 := hχ.1
  let e := centralCharacterEquiv C P S hspec hP
  letI := quotientCharacterAction C n
  letI : MulAction (Q →* ℂˣ) Classes := e.mulAction (Q →* ℂˣ)
  refine ⟨(MulAction.toPermHom (Q →* ℂˣ) Classes).comp eT.symm.toMonoidHom, ?_, ?_⟩
  · intro x y
    obtain ⟨ξ₀, hξ₀, hu⟩ := existsUnique_quotientCharacterAction_smul C n (e x) (e y)
    refine ⟨eT ξ₀, ?_, fun δ hd ↦ ?_⟩
    · change e.symm (eT.symm (eT ξ₀) • e x) = y
      rw [eT.symm_apply_apply, hξ₀, e.symm_apply_apply]
    · change e.symm (eT.symm δ • e x) = y at hd
      have h := hu (eT.symm δ) (by rw [← hd, e.apply_symm_apply])
      rw [← h, eT.apply_symm_apply]
  · intro δ
    let η := eT.symm δ
    have hη : T' η = δ.val := MonoidHom.apply_ofInjective_symm hi δ
    have hex : ∃ ξ : M →* ℂˣ, ξ.comp (Z₀).subtype = η.comp q := by
      let : HasEnoughRootsOfUnity ℂ (Monoid.exponent M) :=
        HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
      exact MonoidHom.domRestrict_surjective (M := ℂ) Z₀ (η.comp q)
    refine ⟨?_, ?_⟩
    · obtain ⟨ξ, hξ⟩ := hex
      exact ⟨ξ, MonoidHom.ext fun x ↦
        (DFunLike.congr_fun hξ (p x)).trans (DFunLike.congr_fun hη x)⟩
    · intro ξ hξ π
      have hξZ (z : Z₀) : ξ z.val = η (q z) := by
        obtain ⟨x, rfl⟩ := hp z
        exact (DFunLike.congr_fun hξ x).trans (DFunLike.congr_fun hη x).symm
      let χ := e (Quotient.mk _ π)
      have hχ : HasCentralCharacter π.obj.ρ χ.val :=
        centralCharacterEquiv_hasCentralCharacter C P S hspec hP π
      let χ' : S := η • χ
      let π' := FDRep.of (scalarCharacterTwist (ξ.comp C.proj) π.obj.ρ)
      have hχ' : HasCentralCharacter π'.ρ χ'.val := by
        intro z v
        change (ξ (C.proj z.val) : ℂ) • π.obj.ρ z.val v =
          ((χ.val z * η (q (pZ z)) : ℂˣ) : ℂ) • v
        rw [hχ, smul_smul, ← Units.val_mul, mul_comm]
        exact congrArg (fun u : ℂˣ ↦ (χ.val z * u : ℂˣ) • v) (hξZ (pZ z))
      letI : Representation.IsIrreducible π.obj.ρ := ((hP π.obj).mp π.property).1
      have hπ' : P π' := (hP π').mpr
        ⟨scalarCharacterTwist_irreducible _ _, χ', hχ'⟩
      refine ⟨hπ', e.injective ?_⟩
      change e (e.symm χ') = e (Quotient.mk _ ⟨π', hπ'⟩)
      rw [e.apply_symm_apply]
      apply Subtype.ext
      have : Nontrivial π.obj := by
        let ρ : Representation ℂ D π.obj := π.obj.ρ
        let : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[D] ρ.asModule
        exact ρ.asModuleEquiv.symm.toEquiv.nontrivial
      exact hχ'.eq (centralCharacterEquiv_hasCentralCharacter C P S hspec hP ⟨π', hπ'⟩)

/-- The projected centre and its quotient have the stated transpose images
when the long endpoints generate the kernel and the images of the remaining
endpoints are precisely the projected nonmetaplectic endpoints. -/
theorem associated_compactCartan_character_comparison
    [Fintype D] [Finite M]
    {G : Type*} [Group G]
    (j : M →* G) (hj : Function.Injective j)
    (f : M' →* G) (himage : f.range = (j.comp (Z₀).subtype).range)
    (long : I → Prop)
    (hf : f.ker = Subgroup.closure (Set.range (fun i : {i // long i} ↦ m i.1)))
    (hshort : Set.range (fun i : {i // ¬ long i} ↦ f (m i.1)) =
      Set.range (fun k ↦ j (C.proj (n k).val)))
    (hsq : ∀ i, m i ^ 2 = 1)
    (P : ObjectProperty (FDRep ℂ D))
    (hP : ∀ π : FDRep ℂ D,
      P π ↔ Representation.IsIrreducible π.ρ ∧ ∃ χ : S, HasCentralCharacter π.ρ χ.1) :
    ∃ p : M' →* Z₀, (j.comp (Z₀).subtype).comp p = f ∧ Function.Surjective p ∧
      p.ker = Subgroup.closure (Set.range (fun i : {i // long i} ↦ m i.1)) ∧
      (∀ δ : M' →* ℂˣ, (∃! ξ : Z₀ →* ℂˣ, ξ.comp p = δ) ↔
        ∀ i, long i → δ (m i) = 1) ∧
      (∀ δ : M' →* ℂˣ,
        (∃ ξ : Z₀ →* ℂˣ, ξ.comp p = δ ∧ ∀ k, ξ (pZ (n k)) = 1) ↔
          ∀ i, (δ (m i) : ℂ) ≠ -1) ∧
      (∀ δ : M' →* ℂˣ, (∃! ξ : Q →* ℂˣ, ξ.comp ((q).comp p) = δ) ↔
        ∀ i, (δ (m i) : ℂ) ≠ -1) ∧
      AssociatedCharacterTensorActionOnClasses C n p P := by
  let jZ := j.comp (Z₀).subtype
  have hjZ : Function.Injective jZ := hj.comp Subtype.val_injective
  obtain ⟨p, hpj, hp, hpf⟩ := exists_associated_compactCartan_center_map f jZ hjZ himage
  have hpk : p.ker = Subgroup.closure (Set.range (fun i : {i // long i} ↦ m i.1)) := hpf.trans hf
  have hproj : Set.range (fun i : {i // ¬ long i} ↦ p (m i.1)) =
      Set.range (fun k ↦ pZ (n k)) := by
    apply Set.image_injective.mpr hjZ
    simp only [← Set.range_comp', show ∀ x, jZ (p x) = f x from DFunLike.congr_fun hpj]
    exact hshort
  have hqker : ((q).comp p).ker = Subgroup.closure (Set.range m) := by
    ext x
    change (↑(p x) : Q) = 1 ↔ x ∈ Subgroup.closure (Set.range m)
    rw [QuotientGroup.eq_one_iff]
    have hx := SetLike.ext_iff.mp (associated_compactCartan_quotient_ker p m long hpk) x
    change (↑(p x) : Z₀ ⧸ Subgroup.closure (Set.range
      (fun i : {i // ¬ long i} ↦ p (m i.1)))) = 1 ↔
      x ∈ Subgroup.closure (Set.range m) at hx
    rw [QuotientGroup.eq_one_iff, hproj] at hx
    exact hx
  refine ⟨p, hpj, hp, hpk, associated_compactCartan_transpose_iff p hp m long hpk,
    ?_, ?_, associated_pseudospherical_tensor_action C n p hp P hP⟩
  · intro δ
    rw [← associated_compactCartan_transpose_short_trivial_iff p hp m long hpk hsq δ]
    constructor
    · rintro ⟨ξ, hξ, hn⟩
      refine ⟨ξ, hξ, fun i hi ↦ ?_⟩
      have hm := show p (m i) ∈ Set.range (fun k ↦ pZ (n k)) from
        hproj ▸ (show p (m i) ∈ Set.range (fun a : {a // ¬ long a} ↦ p (m a.1)) from ⟨⟨i, hi⟩, rfl⟩)
      obtain ⟨k, hk⟩ := hm
      rw [← hk, hn]
    · rintro ⟨ξ, hξ, hm⟩
      refine ⟨ξ, hξ, fun k ↦ ?_⟩
      obtain ⟨i, hi⟩ := (hproj.symm ▸ Set.mem_range_self k :
        pZ (n k) ∈ Set.range (fun i : {i // ¬ long i} ↦ p (m i.1)))
      rw [← hi, hm i.1 i.2]
  · intro δ
    exact existsUnique_character_comp_iff_no_neg_one ((q).comp p)
      ((QuotientGroup.mk'_surjective H).comp hp) m hqker.symm hsq δ

end

end Langlands.RealCoveringGroups
