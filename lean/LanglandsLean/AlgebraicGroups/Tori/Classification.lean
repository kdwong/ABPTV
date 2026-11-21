import LanglandsLean.AlgebraicGroups.Tori.Torus
import LanglandsLean.AlgebraicGroups.Forms.HopfDescent
import Mathlib.Algebra.Category.CommHopfAlgCat
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.Flat.Basic

/-!
# The classification of tori as an equivalence of categories (G0.C M6)

The head theorem of plan G0.C: for a finite Galois extension `E/k`
with `Γ = Gal(E/k)`, the character-lattice functor is a (contravariant)
equivalence

\[ \{\text{tori over } k \text{ split by } E\}^{\mathrm{op}}
   \;\simeq\; \{\Gamma\text{-lattices}\} . \]

Carriers (design decision D-c, revised): tori are presented
algebra-first (D-a) as the opposite of the full subcategory of
`CommHopfAlgCat k` on the torus algebras; `Γ`-lattices are the full
subcategory of `Rep ℤ Γ` on finite free `ℤ`-modules.

* `TorusAlgCat k E` — coordinate algebras of tori split by `E`.
* `TorusCat k E := (TorusAlgCat k E)ᵒᵖ` — the category of tori.
* `LatticeCat Γ` — `Γ`-lattices.
* `charLatticeFunctor` — `A ↦ X^*(Spec A)` with its Galois action;
  covariant on algebras = contravariant on tori.
* `toriClassification : (TorusCat k E)ᵒᵖ ≌ LatticeCat Γ` — **the
  classification theorem** `tori.f_tori_galois_module_classification`
  at the fixed finite level (the continuous `Gal(k_s/k)` statement
  is KB-level by design decision D-b).

Full faithfulness follows from the group-like basis over the splitting
field and descent of equivariant Hopf morphisms. Essential surjectivity
uses the fixed algebra of the semilinear action on the group algebra.
-/

open CategoryTheory
open Langlands.ReductiveGroups
open scoped TensorProduct

namespace Langlands.Tori

universe u

variable (k E : Type u) [Field k] [Field E] [Algebra k E]

/-! ### The category of tori -/

/-- The torus algebras among commutative `k`-Hopf algebras. -/
def torusAlgebraProp : ObjectProperty (CommHopfAlgCat.{u} k) :=
  fun A => IsTorusAlgebra k E A

/-- **The category of coordinate algebras of tori split by `E`**:
the full subcategory of commutative `k`-Hopf algebras on the torus
algebras.

Blueprint: tori.f_tori_galois_module_classification
-/
abbrev TorusAlgCat := (torusAlgebraProp k E).FullSubcategory

/-- **The category of tori over `k` split by `E`**: opposite to the
category of their coordinate algebras (`Spec` is contravariant).

Blueprint: tori.f_tori_galois_module_classification
-/
abbrev TorusCat := (TorusAlgCat k E)ᵒᵖ

/-! ### The category of Galois lattices -/

variable (Γ : Type u) [Group Γ]

/-- The lattices among representations: finite free `ℤ`-modules. -/
def latticeProp : ObjectProperty (Rep.{u} ℤ Γ) :=
  fun V => Module.Free ℤ V ∧ Module.Finite ℤ V

/-- **The category of `Γ`-lattices**: finite free `ℤ`-modules with
`Γ`-action, as the full subcategory of `Rep ℤ Γ`.

Blueprint: tori.f_tori_galois_module_classification
-/
abbrev LatticeCat := (latticeProp Γ).FullSubcategory

variable {Γ}

/-! ### The character-lattice functor -/

section CharRep
variable (A : Type u) [CommRing A] [HopfAlgebra k A]

/-- The character lattice with its Galois action, as an object of
`Rep ℤ Gal(E/k)`.

Blueprint: tori.f_tori_galois_module_classification
-/
noncomputable def charLatticeRep : Rep.{u} ℤ (E ≃ₐ[k] E) :=
  Rep.of (charRep k E A)

end CharRep

/-- **The character-lattice functor** `A ↦ X^*(Spec A)`: covariant
on coordinate algebras, i.e. contravariant on tori.

Blueprint: tori.f_tori_galois_module_classification
-/
noncomputable def charLatticeFunctor :
    TorusAlgCat k E ⥤ LatticeCat (E ≃ₐ[k] E) where
  obj A :=
    haveI : IsTorusAlgebra k E A.obj := A.property
    ⟨charLatticeRep k E A.obj,
      charLattice_free k E A.obj,
      charLattice_finite k E A.obj⟩
  map {A B} f :=
    ⟨Rep.ofHom
      { toLinearMap := (charLatticeMap k E f.hom.hom).toIntLinearMap
        isIntertwining' := fun γ => by
          apply LinearMap.ext
          intro x
          exact charLatticeMap_galAct k E f.hom.hom γ x }⟩
  map_id A := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change charLatticeMap k E (BialgHom.id k A.obj) x = x
    exact DFunLike.congr_fun (charLatticeMap_id k E A.obj) x
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change charLatticeMap k E (g.hom.hom.comp f.hom.hom) x =
      charLatticeMap k E g.hom.hom (charLatticeMap k E f.hom.hom x)
    exact DFunLike.congr_fun (charLatticeMap_comp k E f.hom.hom g.hom.hom) x

private theorem charLatticeMap_injective
    {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
    [IsTorusAlgebra k E A] :
    Function.Injective (charLatticeMap k E (A := A) (B := B)) := by
  intro f g h
  let F := Bialgebra.TensorProduct.map (BialgHom.id E E) f
  let G := Bialgebra.TensorProduct.map (BialgHom.id E E) g
  have hcomp :
      F.comp (Langlands.ReductiveGroups.charLift E (E ⊗[k] A)) =
        G.comp (Langlands.ReductiveGroups.charLift E (E ⊗[k] A)) := by
    apply MonoidAlgebra.bialgHom_ext
    · intro x
      have hx := congrArg (fun y : CharLattice E (E ⊗[k] B) ↦ y.toMul.val)
        (DFunLike.congr_fun h (Additive.ofMul x))
      change F x.val = G x.val at hx
      simpa [Langlands.ReductiveGroups.charLift] using hx
    · exact Subsingleton.elim _ _
  have hFG : F = G := by
    apply BialgHom.ext
    intro x
    obtain ⟨z, rfl⟩ :=
      (Langlands.ReductiveGroups.IsDiagonalizableAlgebra.bijective_charLift
        (R := E) (A := E ⊗[k] A)).surjective x
    exact DFunLike.congr_fun hcomp z
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight : B →ₐ[k] E ⊗[k] B) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k E).injective
  apply BialgHom.ext
  intro x
  apply hinj
  exact DFunLike.congr_fun hFG ((1 : E) ⊗ₜ[k] x)

section Equivalence

variable [FiniteDimensional k E] [IsGalois k E]

/-- Faithfulness: a Hopf map is determined by its action on
characters, since characters span the coordinate algebra after
extension of scalars and extension of scalars is faithful.

Blueprint: tori.f_tori_galois_module_classification
-/
instance charLatticeFunctor_faithful : (charLatticeFunctor k E).Faithful where
  map_injective := by
    intro A B f g h
    let : IsTorusAlgebra k E A.obj := A.property
    apply ObjectProperty.hom_ext
    apply CommHopfAlgCat.hom_ext
    apply charLatticeMap_injective k E
    apply AddMonoidHom.ext
    intro x
    exact congrArg (fun φ : (charLatticeFunctor k E).obj A ⟶
      (charLatticeFunctor k E).obj B ↦ φ.hom.hom x) h

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] in
set_option backward.isDefEq.respectTransparency false in
/-- For tori split by `E`, every Galois-equivariant homomorphism
of character lattices is induced by a unique Hopf-algebra
homomorphism.

Blueprint: tori.classification_hom_level
-/
theorem existsUnique_bialgHom_of_equivariant
    [IsTorusAlgebra k E A] [IsTorusAlgebra k E B]
    (g : CharLattice E (E ⊗[k] A) →+ CharLattice E (E ⊗[k] B))
    (hg : ∀ γ x, g (charRep k E A γ x) = charRep k E B γ (g x)) :
    ∃! f : A →ₐc[k] B, charLatticeMap k E f = g := by
  let e := BialgEquiv.ofBijective (charLift E (E ⊗[k] A))
    IsDiagonalizableAlgebra.bijective_charLift
  let gₘ : GroupLike E (E ⊗[k] A) →* GroupLike E (E ⊗[k] B) := g.toMultiplicative
  let F : E ⊗[k] A →ₐc[E] E ⊗[k] B :=
    (charLift E (E ⊗[k] B)).comp
      ((MonoidAlgebra.mapDomainBialgHom E gₘ).comp e.symm.toBialgHom)
  have hF (x : GroupLike E (E ⊗[k] A)) :
      F x.val = (g (Additive.ofMul x)).toMul.val := by
    have he : e (MonoidAlgebra.single x (1 : E)) = x.val := by
      simp [e, charLift]
    have hx : e.symm x.val = MonoidAlgebra.single x 1 := by
      rw [← he]
      exact e.symm_apply_apply _
    change (charLift E (E ⊗[k] B))
      (MonoidAlgebra.mapDomainBialgHom E gₘ (e.symm x.val)) = _
    rw [hx, MonoidAlgebra.mapDomainBialgHom_single]
    simp [charLift, gₘ]
    rfl
  have heq (γ : E ≃ₐ[k] E) (z : E ⊗[k] A) :
      F (galAlgAut k E A γ z) = galAlgAut k E B γ (F z) := by
    have hsemi (D : Type u) [CommRing D] [HopfAlgebra k D] (c : E) (z : E ⊗[k] D) :
        galAlgAut k E D γ (c • z) = γ c • galAlgAut k E D γ z := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
      | tmul x a => simp [TensorProduct.smul_tmul', smul_eq_mul]
    obtain ⟨w, rfl⟩ := e.surjective z
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      change F (galAlgAut k E A γ (e (x + y))) = galAlgAut k E B γ (F (e (x + y)))
      change F (galAlgAut k E A γ (e x)) = galAlgAut k E B γ (F (e x)) at hx
      change F (galAlgAut k E A γ (e y)) = galAlgAut k E B γ (F (e y)) at hy
      simp only [map_add, hx, hy]
    | single x c =>
      have h : e (MonoidAlgebra.single x c) = c • x.val := by
        simp [e, charLift]
      change F (galAlgAut k E A γ (e (MonoidAlgebra.single x c))) =
        galAlgAut k E B γ (F (e (MonoidAlgebra.single x c)))
      rw [h, hsemi, map_smul, map_smul, hsemi, hF]
      change (γ c • F ((charGalAct k E A γ x).val)) = _
      rw [hF]
      exact congrArg (fun y : CharLattice E (E ⊗[k] B) ↦ γ c • y.toMul.val)
        (hg γ (Additive.ofMul x))
  obtain ⟨f, hf, _⟩ := Langlands.Forms.existsUnique_bialgHom_baseChange F heq
  have hfg : charLatticeMap k E f = g := by
    apply AddMonoidHom.ext
    intro x
    apply congrArg Additive.ofMul
    apply GroupLike.val_injective
    exact (DFunLike.congr_fun hf x.toMul.val).trans (hF x.toMul)
  exact ⟨f, hfg, fun f' hf' ↦ charLatticeMap_injective k E (hf'.trans hfg.symm)⟩

/-- Fullness: every equivariant lattice map is induced by a Hopf map.

Blueprint: tori.f_tori_galois_module_classification
-/
instance charLatticeFunctor_full : (charLatticeFunctor k E).Full where
  map_surjective := by
    intro A B p
    let : IsTorusAlgebra k E A.obj := A.property
    let : IsTorusAlgebra k E B.obj := B.property
    let g : CharLattice E (E ⊗[k] A.obj) →+ CharLattice E (E ⊗[k] B.obj) :=
      p.hom.hom.toLinearMap.toAddMonoidHom
    have hg (γ : E ≃ₐ[k] E) (x : CharLattice E (E ⊗[k] A.obj)) :
        g (charRep k E A.obj γ x) = charRep k E B.obj γ (g x) :=
      Rep.hom_comm_apply p.hom γ x
    obtain ⟨f, hf, _⟩ := existsUnique_bialgHom_of_equivariant k E g hg
    refine ⟨⟨CommHopfAlgCat.ofHom f⟩, ?_⟩
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun hf x

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Every finite free `ℤ`-module with
Galois action arises, up to isomorphism of representations, as the
character lattice of a torus split by `E`.

Blueprint: tori.twisted_form_of_lattice
-/
theorem exists_charLatticeRep_iso
    (V : Rep.{u} ℤ (E ≃ₐ[k] E))
    (hfree : Module.Free ℤ V) (hfin : Module.Finite ℤ V) :
    ∃ T : TorusAlgCat k E,
      Nonempty ((charLatticeFunctor k E).obj T ≅ ⟨V, hfree, hfin⟩) := by
  cases V
  rename_i L hL mL r
  have hm : mL = AddCommGroup.toIntModule L := Subsingleton.elim _ _
  subst mL
  let V := Rep.of r
  let σ : (E ≃ₐ[k] E) →* Multiplicative (AddAut V) :=
    { toFun := fun γ ↦ Multiplicative.ofAdd
        { toFun := V.ρ γ
          invFun := V.ρ γ⁻¹
          left_inv := fun x ↦ by
            have h := DFunLike.congr_fun (map_mul V.ρ γ⁻¹ γ) x
            simpa using h.symm
          right_inv := fun x ↦ by
            have h := DFunLike.congr_fun (map_mul V.ρ γ γ⁻¹) x
            simpa using h.symm
          map_add' := map_add (V.ρ γ) }
      map_one' := by
        apply Multiplicative.toAdd.injective
        apply AddEquiv.ext
        intro x
        change V.ρ 1 x = x
        exact DFunLike.congr_fun (map_one V.ρ) x
      map_mul' := fun γ δ ↦ by
        apply Multiplicative.toAdd.injective
        apply AddEquiv.ext
        intro x
        change V.ρ (γ * δ) x = V.ρ γ (V.ρ δ x)
        exact DFunLike.congr_fun (map_mul V.ρ γ δ) x }
  let A := twistedGroupAlgebra k E V σ
  letI : HopfAlgebra k A := twistedGroupAlgebraHopf k E V σ
  let e := twistedGroupAlgebraBaseChange k E V σ
  let θ : CharLattice E (E ⊗[k] A) ≃ₗ[ℤ] V :=
    ((MulEquiv.toAdditive ((groupLikeCongr e).trans (diagGroupLikeEquiv E V).symm)).trans
      (AddEquiv.additiveMultiplicative V)).toIntLinearEquiv
  have hθ (x : CharLattice E (E ⊗[k] A)) :
      e x.toMul.val = AddMonoidAlgebra.single (θ x) 1 := by
    have h := (diagGroupLikeEquiv E V).apply_symm_apply (groupLikeCongr e x.toMul)
    exact (congrArg GroupLike.val h).symm
  letI : Module.Free ℤ V := hfree
  letI : Module.Finite ℤ V := hfin
  have htorus : IsTorusAlgebra k E A := by
    refine ⟨⟨⟨?_, ?_⟩⟩, Module.Free.of_equiv θ.symm,
      Module.Finite.of_surjective θ.symm.toLinearMap θ.symm.surjective⟩
    · have hlin : LinearIndependent E (GroupLike.val (R := E) (A := E ⊗[k] A)) :=
        linearIndep_groupLikeVal
      have h : Function.Injective
          (Finsupp.linearCombination E (GroupLike.val (R := E) (A := E ⊗[k] A))) := hlin
      intro p q hpq
      apply MonoidAlgebra.coeff_injective
      apply h
      have heval (w : MonoidAlgebra E (GroupLike E (E ⊗[k] A))) :
          Finsupp.linearCombination E GroupLike.val w.coeff = charLift E (E ⊗[k] A) w := by
        induction w using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => simp [ha, hb]
        | single x c => simp [charLift]
      rwa [heval, heval]
    · intro z
      obtain ⟨w, hw⟩ : ∃ w : MonoidAlgebra E (GroupLike E (E ⊗[k] A)),
          e (charLift E (E ⊗[k] A) w) = e z := by
        have h (x : AddMonoidAlgebra E V) :
            x ∈ (e.toAlgEquiv.toAlgHom.comp
              (charLift E (E ⊗[k] A)).toAlgHom).range := by
          induction x using AddMonoidAlgebra.induction_linear with
          | zero => exact (Subalgebra.zero_mem _)
          | add a b ha hb => exact (Subalgebra.add_mem _ ha hb)
          | single v c =>
            let x := θ.symm v
            refine ⟨MonoidAlgebra.single x.toMul c, ?_⟩
            change e (charLift E (E ⊗[k] A) (MonoidAlgebra.single x.toMul c)) = _
            simp only [charLift, BialgHom.ofAlgHom_apply, MonoidAlgebra.lift_single, map_smul]
            change c • e x.toMul.val = _
            rw [hθ, θ.apply_symm_apply]
            simp
        exact h (e z)
      exact ⟨w, e.injective hw⟩
  let T : TorusAlgCat k E := ⟨CommHopfAlgCat.of k A, htorus⟩
  refine ⟨T, ⟨ObjectProperty.isoMk (latticeProp (E ≃ₐ[k] E))
    (Rep.mkIso (Representation.Equiv.mk θ ?_))⟩⟩
  intro γ
  apply LinearMap.ext
  intro x
  apply AddMonoidAlgebra.single_left_injective (R := E) one_ne_zero
  change AddMonoidAlgebra.single (θ (charRep k E A γ x)) 1 =
    AddMonoidAlgebra.single (V.ρ γ (θ x)) 1
  rw [← hθ]
  change e (galAlgAut k E A γ x.toMul.val) = _
  change twistedGroupAlgebraBaseChange k E V σ
    (galAlgAut k E (twistedGroupAlgebra k E V σ) γ x.toMul.val) = _
  rw [twistedGroupAlgebraBaseChange_galAlgAut]
  change semilinearAut k E V σ γ (e x.toMul.val) = _
  rw [hθ, semilinearAut_single, map_one]
  rfl

/-- Every Galois lattice is the character lattice of a torus split by the
given extension, by descent of the group algebra.

Blueprint: tori.f_tori_galois_module_classification
-/
instance charLatticeFunctor_essSurj : (charLatticeFunctor k E).EssSurj where
  mem_essImage := by
    intro V
    obtain ⟨T, ⟨e⟩⟩ := exists_charLatticeRep_iso k E V.obj V.property.1 V.property.2
    exact ⟨T, ⟨by simpa using e⟩⟩

instance : (charLatticeFunctor k E).IsEquivalence where

/-- **The classification of tori** (finite Galois level): the
character lattice is a contravariant equivalence from tori split by
`E` to `Gal(E/k)`-lattices. This is the head statement of
`tori.f_tori_galois_module_classification`; its content is the three
instances above (full, faithful, essentially surjective).

Blueprint: tori.f_tori_galois_module_classification
-/
noncomputable def toriClassification :
    (TorusCat k E)ᵒᵖ ≌ LatticeCat (E ≃ₐ[k] E) :=
  (opOpEquivalence (TorusAlgCat k E)).trans
    (charLatticeFunctor k E).asEquivalence

end Equivalence

end Langlands.Tori
