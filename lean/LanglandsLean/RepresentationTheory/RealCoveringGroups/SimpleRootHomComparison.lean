import LanglandsLean.AlgebraicGroups.RootData.SplitCartanLieBasis
import LanglandsLean.AlgebraicGroups.RootData.RootIdealGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.SemisimpleRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRelations

noncomputable section

open LieAlgebra LieModule IsKilling Langlands.RootData

namespace Langlands.RealCoveringGroups

attribute [local instance 2000] Complex.addCommGroup Complex.instSemiring Module.complexToReal

variable {D D' : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D]
  [IsKilling ℝ D] [LieAlgebra.IsSimple ℝ D]
  [LieRing D'] [LieAlgebra ℝ D'] [FiniteDimensional ℝ D']
  [IsKilling ℝ D'] [LieAlgebra.IsSimple ℝ D']
  {a : LieSubalgebra ℝ D} [a.IsCartanSubalgebra] [IsTriangularizable ℝ a D]
  {a' : LieSubalgebra ℝ D'} [a'.IsCartanSubalgebra] [IsTriangularizable ℝ a' D']

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A matching of the Cartan matrices of simple split Lie algebras
identifies their specified normalized simple root homomorphisms
and split Cartans. Parameter transport along the restricted map
is characterized by the values on matched simple coroots.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_lieEquiv_intertwining_simpleRootHoms
    (b : (rootSystem a).Base) (b' : (rootSystem a').Base)
    (u : b.support ≃ b'.support) (hA : b.cartanMatrix.reindex u u = b'.cartanMatrix)
    (φ : b.support → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ D)
    (hφ : ∀ i, φ i ≠ 0)
    (hE : ∀ i, φ i sl2E ∈ rootSpace a (i.val.val : a → ℝ))
    (hF : ∀ i, φ i sl2F ∈ rootSpace a (-i.val.val : Weight ℝ a D))
    (ψ : b'.support → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ D')
    (hψ : ∀ i, ψ i ≠ 0)
    (hE' : ∀ i, ψ i sl2E ∈ rootSpace a' (i.val.val : a' → ℝ))
    (hF' : ∀ i, ψ i sl2F ∈ rootSpace a' (-i.val.val : Weight ℝ a' D')) :
    ∃ (d : D ≃ₗ⁅ℝ⁆ D') (hmap : a.map d.toLieHom = a'),
      (∀ (i : b.support) (X : SpecialLinear.sl (Fin 2) ℝ), d (φ i X) = ψ (u i) X) ∧
      ∀ (ν : a →ₗ[ℝ] ℂ) (ν' : a' →ₗ[ℝ] ℂ),
        ν'.comp (d.ofSubalgebras a a' hmap).toLinearEquiv.toLinearMap = ν ↔
          ∀ i : b.support, ν' ((rootSystem a').coroot (u i)) = ν ((rootSystem a).coroot i) := by
  have hH (i : b.support) : φ i sl2H = ((rootSystem a).coroot i : D) :=
    (sl2Hom_imageTriple (φ i) (hφ i)).h_eq_coroot (a.isNonZero_coe_root i) (hE i) (hF i)
  have hH' (i : b'.support) : ψ i sl2H = ((rootSystem a').coroot i : D') :=
    (sl2Hom_imageTriple (ψ i) (hψ i)).h_eq_coroot (a'.isNonZero_coe_root i) (hE' i) (hF' i)
  have hT (i : b.support) :
      IsSl2Triple ((rootSystem a).coroot i : D) (φ i sl2E) (φ i sl2F) :=
    hH i ▸ sl2Hom_imageTriple (φ i) (hφ i)
  have hT' (i : b'.support) :
      IsSl2Triple ((rootSystem a').coroot i : D') (ψ i sl2E) (ψ i sl2F) :=
    hH' i ▸ sl2Hom_imageTriple (ψ i) (hψ i)
  obtain ⟨B, hB, hBh, hBe, hBf⟩ := exists_lieBasis_of_simpleRootTriples b _ _ hT hE hF
  obtain ⟨B', hB', hBh', hBe', hBf'⟩ := exists_lieBasis_of_simpleRootTriples b' _ _ hT' hE' hF'
  obtain ⟨d, hd⟩ := exists_lieEquiv_of_reindex_preserving_simpleRootTriples B B' u
    (by rw [hB, hB', hA])
  have hφψ (i : b.support) (X : SpecialLinear.sl (Fin 2) ℝ) : d (φ i X) = ψ (u i) X := by
    have h := hd i
    rw [hBh i, hBh' (u i), ← hH i, ← hH' (u i), hBe, hBe', hBf, hBf'] at h
    conv_lhs => rw [sl2_eq_generator_sum X]
    conv_rhs => rw [sl2_eq_generator_sum X]
    simp only [map_add, map_smul, h.1, h.2.1, h.2.2]
  have hcoroot (i : b.support) :
      d ((rootSystem a).coroot i : D) = ((rootSystem a').coroot (u i) : D') := by
    rw [← hH i, ← hH' (u i)]
    exact hφψ i sl2H
  let C := b.toCoweightBasis.equiv b'.toCoweightBasis u
  have hC₀ : a'.toSubmodule.subtype.comp C.toLinearMap =
      d.toLinearEquiv.toLinearMap.comp a.toSubmodule.subtype := by
    apply b.toCoweightBasis.ext
    intro i
    change (C (b.toCoweightBasis i) : D') = d (b.toCoweightBasis i : D)
    rw [show C (b.toCoweightBasis i) = b'.toCoweightBasis (u i) from Module.Basis.equiv_apply _ _ _ _,
      b.toCoweightBasis_apply, b'.toCoweightBasis_apply]
    exact (hcoroot i).symm
  have hC (X : a) : (C X : D') = d (X : D) := DFunLike.congr_fun hC₀ X
  have hmap : a.map d.toLieHom = a' := by
    ext y
    change (∃ x ∈ a, d x = y) ↔ y ∈ a'
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hC ⟨x, hx⟩]
      exact (C ⟨x, hx⟩).property
    · intro hy
      let x := C.symm ⟨y, hy⟩
      refine ⟨x, x.property, (hC x).symm.trans ?_⟩
      exact congrArg Subtype.val (C.apply_symm_apply ⟨y, hy⟩)
  let F := d.ofSubalgebras a a' hmap
  have hF (i : b.support) : F ((rootSystem a).coroot i) = (rootSystem a').coroot (u i) :=
    Subtype.ext (hcoroot i)
  refine ⟨d, hmap, hφψ, fun ν ν' ↦ ?_⟩
  change ν'.comp F.toLinearEquiv.toLinearMap = ν ↔ _
  constructor
  · intro h i
    have h' := DFunLike.congr_fun h ((rootSystem a).coroot i)
    change ν' (F ((rootSystem a).coroot i)) = ν ((rootSystem a).coroot i) at h'
    simpa only [hF] using h'
  · intro h
    apply b.toCoweightBasis.ext
    intro i
    change ν' (F (b.toCoweightBasis i)) = ν (b.toCoweightBasis i)
    rw [b.toCoweightBasis_apply, hF]
    exact h i

set_option backward.isDefEq.respectTransparency false in
/-- A prescribed linear isomorphism of split Cartans extends to the
ambient simple Lie algebras when it identifies the matched simple
coroots and their Cartan matrices agree.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_lieEquiv_extending_cartan_of_matched_simpleCoroots
    (b : (rootSystem a).Base) (b' : (rootSystem a').Base)
    (u : b.support ≃ b'.support)
    (hpair : ∀ i j : b.support, (rootSystem a).pairing i j =
      (rootSystem a').pairing (u i) (u j))
    (c : a ≃ₗ[ℝ] a')
    (hc : ∀ i : b.support, c ((rootSystem a).coroot i) = (rootSystem a').coroot (u i)) :
    ∃ (d : D ≃ₗ⁅ℝ⁆ D') (hmap : a.map d.toLieHom = a'),
      (d.ofSubalgebras a a' hmap).toLinearEquiv = c := by
  obtain ⟨B, hB, hBh⟩ := exists_lieBasis_of_rootSystemBase b
  obtain ⟨B', hB', hBh'⟩ := exists_lieBasis_of_rootSystemBase b'
  have hA : B.A.reindex u u = B'.A := by
    rw [hB, hB']
    ext i j
    apply Int.cast_injective (α := ℝ)
    change (algebraMap ℤ ℝ (b.cartanMatrix (u.symm i) (u.symm j))) =
      algebraMap ℤ ℝ (b'.cartanMatrix i j)
    rw [RootPairing.Base.algebraMap_cartanMatrixIn_apply,
      RootPairing.Base.algebraMap_cartanMatrixIn_apply]
    simpa only [u.apply_symm_apply] using hpair (u.symm i) (u.symm j)
  obtain ⟨d, hd⟩ := exists_lieEquiv_of_reindex_preserving_simpleRootTriples B B' u hA
  have h : d.toLinearEquiv.toLinearMap.comp a.toSubmodule.subtype =
      a'.toSubmodule.subtype.comp c.toLinearMap := by
    apply b.toCoweightBasis.ext
    intro i
    change d (b.toCoweightBasis i : D) = (c (b.toCoweightBasis i) : D')
    rw [b.toCoweightBasis_apply, hc, ← hBh, ← hBh']
    exact (hd i).1
  have hcoe (X : a) : d (X : D) = (c X : D') := DFunLike.congr_fun h X
  have hmap : a.map d.toLieHom = a' := by
    ext y
    change (∃ x ∈ a, d x = y) ↔ y ∈ a'
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hcoe ⟨x, hx⟩).symm ▸ (c ⟨x, hx⟩).property
    · intro hy
      obtain ⟨x, hx⟩ := c.surjective ⟨y, hy⟩
      exact ⟨x, x.property, (hcoe x).trans (congrArg Subtype.val hx)⟩
  refine ⟨d, hmap, LinearEquiv.ext fun X ↦ Subtype.ext ?_⟩
  exact hcoe X

end Langlands.RealCoveringGroups
