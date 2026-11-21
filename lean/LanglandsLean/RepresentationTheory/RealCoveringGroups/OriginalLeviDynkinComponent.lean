import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviComponentRootHoms

/-! # Simple ideals of the derived Levi indexed by the retained diagram -/

noncomputable section

open LieAlgebra LieModule Langlands.RootData

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {L J : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [LieRing J] [LieAlgebra ℝ J] [FiniteDimensional ℝ J] [HasCentralRadical ℝ J]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ν : a →ₗ[ℝ] ℂ)
    (d : J →ₗ⁅ℝ⁆ L) (hdi : Function.Injective d)
    (hd : d.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule)
    (b : LieSubalgebra ℝ J) [b.IsCartanSubalgebra] [IsTriangularizable ℝ b J]
    (e : b ≃ₗ⁅ℝ⁆ a) (he : ∀ x : b, d (x : J) = (e x : L))

local notation "D" => derivedSeries ℝ J 1
local notation "c" => b.comap (derivedSeries ℝ J 1).incl

local instance leviComponentCartanIsCartan : (c).IsCartanSubalgebra :=
  isCartanSubalgebra_comap_derivedSeries b

local instance leviComponentCartanTriangularizable : IsTriangularizable ℝ c D :=
  isTriangularizable_comap_ideal b D

local instance leviComponentLieKilling : IsKilling ℝ D := isKilling_derivedSeries

include hdi hd he in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_pairing_equiv_retained_simple_roots
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : ∀ x : a, θ (x : L) = -(x : L))
    (θJ : J ≃ₗ⁅ℝ⁆ J) (hθJ : ∀ x : J, d (θJ x) = θ (d x))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ α, φ α ≠ 0)
    (hE : ∀ α, φ α sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θ (φ α X))
    (Δ : (IsKilling.rootSystem a).Base)
    (hdom : ∀ i ∈ Δ.support, 0 ≤ (ν (IsKilling.coroot i.1)).im) :
    let T : Set a.root := {i ∈ Δ.support | (ν (IsKilling.coroot i.1)).im = 0}
    ∃ (ΔJ : (IsKilling.rootSystem c).Base) (s : T ≃ ΔJ.support),
      (∀ x y : T, (IsKilling.rootSystem c).pairing (s x) (s y) =
        (IsKilling.rootSystem a).pairing x y) ∧
      ∀ i : T, ∀ x : c, (((s i : ΔJ.support) : (c).root).val x) = i.val.val (e ⟨x.1.1, x.2⟩) := by
  intro T
  obtain ⟨r, ΔJ, hs, hp, hval⟩ :=
    exists_derivedLevi_basedRootComparison a ν d hdi hd b e he θ hθ θJ hθJ φ hφ hE hτ Δ hdom
  let U : Set a.root := {i | (ν (IsKilling.coroot i.1)).im = 0}
  let u : T ≃ {i : U // i.1 ∈ Δ.support} :=
    { toFun := fun i ↦ ⟨⟨i.1, i.2.2⟩, i.2.1⟩
      invFun := fun i ↦ ⟨i.1.1, i.2, i.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let s : T ≃ ΔJ.support := u.trans (r.subtypeEquiv fun i ↦ (hs i).symm)
  exact ⟨ΔJ, s, (fun x y ↦ hp (u x).1 (u y).1), fun i x ↦ hval (u i).1 x⟩

include hdi hd he in
set_option backward.isDefEq.respectTransparency false in
/-- Each connected component of the vanishing ambient simple roots
determines a unique simple ideal of the actual derived Levi.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_derivedLevi_simpleIdeals_of_dominant_imaginaryPart
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : ∀ x : a, θ (x : L) = -(x : L))
    (θJ : J ≃ₗ⁅ℝ⁆ J) (hθJ : ∀ x : J, d (θJ x) = θ (d x))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ α, φ α ≠ 0)
    (hE : ∀ α, φ α sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θ (φ α X))
    (Δ : (IsKilling.rootSystem a).Base)
    (hdom : ∀ i ∈ Δ.support, 0 ≤ (ν (IsKilling.coroot i.1)).im) :
    let T : Set a.root := {i ∈ Δ.support | (ν (IsKilling.coroot i.1)).im = 0}
    ∃ (ΔJ : (IsKilling.rootSystem c).Base) (s : T ≃ ΔJ.support),
      ∀ i : T, ∃! I : LieIdeal ℝ D, IsAtom I ∧ ∀ j : T,
        ((s j : ΔJ.support) : (c).root) ∈ I.rootSet ↔
          Relation.EqvGen (fun x y : T ↦ x ≠ y ∧ (IsKilling.rootSystem a).pairing x y ≠ 0) i j := by
  intro T
  obtain ⟨ΔJ, s, hp, _⟩ :=
    exists_pairing_equiv_retained_simple_roots a ν d hdi hd b e he θ hθ θJ hθJ φ hφ hE hτ Δ hdom
  exact ⟨ΔJ, s, exists_unique_atom_of_dynkinComponent_of_pairing c ΔJ (IsKilling.rootSystem a) T s hp⟩

include hdi hd he in
set_option backward.isDefEq.respectTransparency false in
/-- The connected components of the retained simple-root diagram index
all the simple ideals of the actual derived Levi. The ideal indexed by a
component contains precisely the simple root spaces in that component
and is characterized by containing a prescribed positive simple root
vector from it in its ambient image.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_equiv_retainedDynkinComponents_derivedLevi_simpleIdeals
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : ∀ x : a, θ (x : L) = -(x : L))
    (θJ : J ≃ₗ⁅ℝ⁆ J) (hθJ : ∀ x : J, d (θJ x) = θ (d x))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ α, φ α ≠ 0)
    (hE : ∀ α, φ α sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θ (φ α X))
    (Δ : (IsKilling.rootSystem a).Base)
    (hdom : ∀ i ∈ Δ.support, 0 ≤ (ν (IsKilling.coroot i.1)).im) :
    let T : Set a.root := {i ∈ Δ.support | (ν (IsKilling.coroot i.1)).im = 0}
    let p := fun x y : T ↦ x ≠ y ∧ (IsKilling.rootSystem a).pairing x y ≠ 0
    let q := Relation.EqvGen.setoid p
    Finite (Quotient q) ∧
      ∃ (ΔJ : (IsKilling.rootSystem c).Base) (s : T ≃ ΔJ.support)
        (f : Quotient q ≃ {I : LieIdeal ℝ D // IsAtom I}),
        (∀ i j : T, ((s j : ΔJ.support) : (c).root) ∈ (f (Quotient.mk q i)).val.rootSet ↔
          Relation.EqvGen p i j) ∧
        ∀ (i : T) (I : LieIdeal ℝ D) (hI : IsAtom I),
          φ i.val sl2E ∈ (I.toSubmodule.map (D).incl.toLinearMap).map d.toLinearMap ↔
            f (Quotient.mk q i) = ⟨I, hI⟩ := by
  intro T p q
  obtain ⟨ΔJ, s, hp, hval⟩ :=
    exists_pairing_equiv_retained_simple_roots a ν d hdi hd b e he θ hθ θJ hθJ φ hφ hE hτ Δ hdom
  obtain ⟨f, hf⟩ :=
    exists_equiv_dynkinComponents_simpleIdeals_of_pairing c ΔJ (IsKilling.rootSystem a) T s hp
  let : Finite T := Finite.of_injective (fun x : T ↦ (x : a.root)) Subtype.val_injective
  refine ⟨Finite.of_surjective (Quotient.mk q) Quotient.mk_surjective, ΔJ, s, f, hf, ?_⟩
  intro i I hI
  obtain ⟨ψ, hψ, hψne, hψE, _⟩ := exists_derivedLeviRootHom a ν d hdi hd b e he
    i.val i.property.2 ((s i : ΔJ.support) : (c).root) (hval i) (φ i.val) (hφ i.val)
    (weightSpace_le_genWeightSpace L _ (hE i.val))
    (cartan_root_hom_F_mem_rootSpace a θ hθ i.val (φ i.val) (hE i.val) (hτ i.val))
  have hmem (A : LieIdeal ℝ D) :
      φ i.val sl2E ∈ (A.toSubmodule.map (D).incl.toLinearMap).map d.toLinearMap ↔ ψ sl2E ∈ A := by
    constructor
    · rintro ⟨_, ⟨X, hX, rfl⟩, hx⟩
      have hE' : X = ψ sl2E := Subtype.ext (hdi (hx.trans (hψ sl2E).symm))
      exact hE' ▸ hX
    · intro h
      exact ⟨(ψ sl2E : J), ⟨ψ sl2E, h, rfl⟩, hψ sl2E⟩
  let A := f (Quotient.mk q i)
  have hA : ψ sl2E ∈ A.val := ((hf i i).mpr (Relation.EqvGen.refl i)) hψE
  rw [hmem I]
  change ψ sl2E ∈ I ↔ A = ⟨I, hI⟩
  constructor
  · intro hx
    by_contra hne
    have hne' : A.val ≠ I := fun h ↦ hne (Subtype.ext h)
    have hdisj := A.property.disjoint_of_ne hI hne'
    have hz : ψ sl2E = 0 := (LieSubmodule.mem_bot _).mp (hdisj.le_bot ⟨hA, hx⟩)
    exact (sl2Hom_imageTriple ψ hψne).e_ne_zero hz
  · intro h
    have h' : A.val = I := congrArg Subtype.val h
    rw [← h']
    exact hA

end Langlands.RealCoveringGroups
