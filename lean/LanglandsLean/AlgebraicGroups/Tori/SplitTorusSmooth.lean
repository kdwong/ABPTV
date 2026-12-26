import LanglandsLean.AlgebraicGroups.Tori.SplitTorusScheme
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Smoothness of split tori

An algebra homomorphism from the group algebra of a free abelian group to a quotient by a
square-zero ideal lifts by lifting the units attached to a lattice basis. This proves smoothness
of the split torus associated to a finite free abelian group.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open scoped CategoryTheory.MonObj

namespace Langlands.Tori

private theorem formallySmooth_addMonoidAlgebra (k M : Type*) [Field k] [AddCommGroup M]
    [Module.Free ℤ M] : Algebra.FormallySmooth k (AddMonoidAlgebra k M) := by
  classical
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro B _ _ I hI f
  let β := Module.Free.chooseBasis ℤ M
  let q : B →+* B ⧸ I := Ideal.Quotient.mk I
  let f₀ := ((AddMonoidAlgebra.lift k (B ⧸ I) M).symm f).toHomUnits
  have hl (j) : ∃ u : Bˣ, Units.map q.toMonoidHom u = f₀ (Multiplicative.ofAdd (β j)) := by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := I)
      (f₀ (Multiplicative.ofAdd (β j)) : B ⧸ I)
    have hunit : IsUnit (q b) := by
      change IsUnit (Ideal.Quotient.mk I b)
      rw [hb]
      exact (f₀ (Multiplicative.ofAdd (β j))).isUnit
    have hnil : IsNilpotent I := ⟨2, hI⟩
    have hu : IsUnit b := (hnil.isUnit_quotient_mk_iff).mp hunit
    refine ⟨hu.unit, Units.ext ?_⟩
    change q (↑hu.unit) = _
    rwa [hu.unit_spec]
  choose u hu using hl
  let l : M →ₗ[ℤ] Additive Bˣ := β.constr ℤ (fun j ↦ Additive.ofMul (u j))
  let g : Multiplicative M →* Bˣ := l.toAddMonoidHom.toMultiplicativeLeft
  have hg : (Units.map q.toMonoidHom).comp g = f₀ := by
    apply MonoidHom.toAdditiveRight.injective
    apply AddMonoidHom.toIntLinearMap_injective
    apply β.ext
    intro j
    change Additive.ofMul (Units.map q.toMonoidHom ((l (β j)).toMul)) =
      Additive.ofMul (f₀ (Multiplicative.ofAdd (β j)))
    simpa only [l, Module.Basis.constr_basis, toMul_ofMul] using
      congrArg Additive.ofMul (hu j)
  refine ⟨AddMonoidAlgebra.lift k B M ((Units.coeHom B).comp g), ?_⟩
  apply (AddMonoidAlgebra.lift k (B ⧸ I) M).symm.injective
  apply MonoidHom.ext
  intro x
  rw [AddMonoidAlgebra.lift_symm_apply]
  change q (AddMonoidAlgebra.lift k B M ((Units.coeHom B).comp g)
    (AddMonoidAlgebra.single x.toAdd 1)) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  exact congrArg (fun h : Multiplicative M →* (B ⧸ I)ˣ ↦ (h x : B ⧸ I)) hg

/-- The structure morphism of a split torus is smooth. -/
theorem IsSplitTorus.smooth {k : Type*} [Field k]
    {T : Grp (Over (Spec (.of k)))} (hT : IsSplitTorus k T) : Smooth T.X.hom := by
  obtain ⟨M, hfree, ⟨e⟩⟩ := hT
  let := hfree
  have hm : (inferInstance : Module ℤ M) = AddCommGroup.toIntModule M :=
    Subsingleton.elim _ _
  have hfg : AddGroup.FG M := by
    apply Module.Finite.iff_addGroup_fg.mp
    exact hm ▸ (inferInstance : Module.Finite ℤ M)
  let : AddMonoid.FG M := AddGroup.fg_iff_addMonoid_fg.mp hfg
  let : Algebra.FinitePresentation k (AddMonoidAlgebra k M) :=
    Algebra.FinitePresentation.of_finiteType.mp (AddMonoidAlgebra.finiteType_of_fg k M)
  have hformal : Algebra.FormallySmooth k (AddMonoidAlgebra k M) :=
    @formallySmooth_addMonoidAlgebra k M _ _ (hm ▸ hfree)
  let : Algebra.Smooth k (AddMonoidAlgebra k M) := ⟨hformal, inferInstance⟩
  have hs : Smooth (Langlands.AlgebraicGeometry.diagGroupOver (.of k) M).hom := by
    change Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    change (algebraMap k (AddMonoidAlgebra k M)).Smooth
    rw [RingHom.smooth_algebraMap]
    infer_instance
  let forget := Grp.forget (Over (Spec (.of k))) ⋙ Over.forget (Spec (.of k))
  let i := (forget.mapIso e).hom
  have hi : i ≫ (Langlands.AlgebraicGeometry.diagGroupOver (.of k) M).hom = T.X.hom := Over.w e.hom.hom.hom
  rw [← hi]
  exact HasRingHomProperty.comp_of_isOpenImmersion (P := @Smooth) i _ hs

end Langlands.Tori
