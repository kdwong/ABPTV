import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveredImaginaryCorootConjugacy
import LanglandsLean.AlgebraicGroups.RootData.WeylRootLength

/-!
# Weyl transport of normalized split generators in the original double cover

Home node: `unitary_shimura.normalized_generators_weyl_transport`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct Matrix Matrix.Norms.Operator
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

attribute [local instance] finiteDimensionalGroupLieAlgebra

set_option maxHeartbeats 1000000 in
/-- The half compact root generator has cubic adjoint action on the split Cartan.
Twice its second adjoint action is the difference between the root reflection
and the identity. -/
theorem half_normalizedRootGenerator_cartan
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (β : a.root) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (hφ : φ ≠ 0)
    (he : φ sl2E ∈ weightSpace L (β.1 : a → ℝ))
    (hτ : ∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X)) (h : a) :
    let Y : L := (2⁻¹ : ℝ) • normalizedRootGenerator φ
    ⁅Y, ⁅Y, ⁅Y, (h : L)⁆⁆⁆ = -⁅Y, (h : L)⁆ ∧
    (2 : ℝ) • ⁅Y, ⁅Y, (h : L)⁆⁆ =
      -(β.1 h • ((IsKilling.coroot β.1 : a) : L)) := by
  let Z := normalizedRootGenerator φ
  let X := φ sl2E
  let V := φ sl2F
  let H := φ sl2H
  have hZeq : Z = X - V := normalizedRootGenerator_eq φ
  have ht : IsSl2Triple H X V := sl2Hom_imageTriple φ hφ
  have hHX : ⁅H, X⁆ = (2 : ℝ) • X := ht.lie_h_e_smul ℝ
  have hHV : ⁅H, V⁆ = -((2 : ℝ) • V) := ht.lie_lie_smul_f ℝ
  have hhX : ⁅(h : L), X⁆ = β.1 h • X := (mem_weightSpace (M := L) _ _).mp he h
  have hhV : ⁅(h : L), V⁆ = -(β.1 h) • V := by
    have hv := cartan_root_hom_F_mem_rootSpace a ϑ ha β φ he hτ
    simpa only [V, Pi.neg_apply, LieSubalgebra.coe_bracket_of_module] using
      IsKilling.lie_eq_smul_of_mem_rootSpace hv h
  have hZH : ⁅Z, H⁆ = (-2 : ℝ) • (X + V) := by
    rw [hZeq, sub_lie, ← lie_skew X H, ← lie_skew V H, hHX, hHV]
    module
  have hZsum : ⁅Z, X + V⁆ = (2 : ℝ) • H := by
    rw [hZeq, lie_add (X - V) X V, sub_lie, sub_lie, lie_self, lie_self, ht.lie_e_f,
      ← lie_skew V X, ht.lie_e_f]
    module
  have hZh : ⁅Z, (h : L)⁆ = -(β.1 h) • (X + V) := by
    rw [hZeq, sub_lie, ← lie_skew X (h : L), ← lie_skew V (h : L), hhX, hhV]
    module
  have hZZh : ⁅Z, ⁅Z, (h : L)⁆⁆ = (-(2 : ℝ) * β.1 h) • H := by
    rw [hZh, lie_smul (-(β.1 h)) Z (X + V), hZsum, smul_smul]
    module
  have hZZZh : ⁅Z, ⁅Z, ⁅Z, (h : L)⁆⁆⁆ = (-4 : ℝ) • ⁅Z, (h : L)⁆ := by
    rw [hZZh, lie_smul (-(2 : ℝ) * β.1 h) Z H, hZH, hZh, smul_smul, smul_smul]
    module
  change
    ⁅(2⁻¹ : ℝ) • Z, ⁅(2⁻¹ : ℝ) • Z, ⁅(2⁻¹ : ℝ) • Z, (h : L)⁆⁆⁆ =
      -⁅(2⁻¹ : ℝ) • Z, (h : L)⁆ ∧
    (2 : ℝ) • ⁅(2⁻¹ : ℝ) • Z, ⁅(2⁻¹ : ℝ) • Z, (h : L)⁆⁆ = _
  constructor
  · rw [smul_lie, smul_lie, lie_smul, smul_lie, lie_smul, lie_smul, hZZZh]
    module
  · rw [smul_lie, smul_lie, lie_smul, hZZh,
      show H = ((IsKilling.coroot β.1 : a) : L) from
        cartan_root_hom_H_eq_coroot a ϑ ha β φ hφ he hτ]
    module

section

variable {G D E F : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F D] [LieGroup 𝓘(ℝ, F) ∞ D]
  (C : RealCoveringGroup.AlgebraicDoubleCover D G)
  (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, F)) (IE := 𝓘(ℝ, E)) C)
  (θ : MulAut D) (hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ)
  (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ.symm)

include hC hs hi

section

set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (ρ : D →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
  (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
  (hρi : Function.Injective ρ)
  [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
  (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, E) G)]
  (ϑ : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
  (hϑ : ∀ x, doubleCoverDifferential hC (ϑ x) =
    mulAutDifferential θ hs hi (doubleCoverDifferential hC x))
  (ha : ∀ h : a, ϑ (h : GroupLieAlgebra 𝓘(ℝ, E) G) = -(h : _))
  (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
  (hφ : ∀ j, φ j ≠ 0)
  (he : ∀ j : a.root,
    φ j sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, E) G) (j.1 : a → ℝ))
  (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X))

include hρ hρi hϑ ha hφ he hτ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The exponential of half pi times a normalized compact root generator acts on
its original split Cartan by the root reflection and lies in the identity component
of the original inverse-image fixed subgroup.

Blueprint: unitary_shimura.normalized_generators_weyl_transport
-/
theorem exists_preimageIdentity_adjoint_eq_root_reflection
    (β : a.root) :
    ∃ u : C.preimage (cartanFixedSubgroup θ),
      u ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
      ∀ h : a, LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (u : G) (h : GroupLieAlgebra 𝓘(ℝ, E) G) =
        (h : GroupLieAlgebra 𝓘(ℝ, E) G) - β.1 h •
          ((IsKilling.coroot β.1 : a) : GroupLieAlgebra 𝓘(ℝ, E) G) := by
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F)
  let L := GroupLieAlgebra I G
  let e := doubleCoverDifferential hC
  let θd := mulAutDifferential θ hs hi
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.complete ℝ _
  let : Finite C.proj.ker := proj_ker_finite C
  let r := ρ.comp C.proj
  have hr : ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ r := hρ.comp hC.2
  let : Finite r.ker := by
    change Finite (ρ.comp C.proj).ker
    rw [MonoidHom.ker_comp_of_injective C.proj ρ hρi]
    infer_instance
  let Z := normalizedRootGenerator (φ β)
  let Y : L := (2⁻¹ : ℝ) • Z
  have hfix : ϑ Z = Z := by
    simpa only [Z, normalizedRootGenerator, sl2NegativeTranspose_compactGenerator] using
      (hτ β sl2CompactGenerator).symm
  have hZ : θd (e Z) = e Z := (hϑ Z).symm.trans (congrArg e hfix)
  have hY : θd (e Y) = e Y := by
    dsimp only [Y]
    rw [map_smul, map_smul, hZ]
  let K := C.preimage (cartanFixedSubgroup θ)
  let p (t : ℝ) := lieGroupExp (I := I) (t • Y)
  have hproj (t : ℝ) : C.proj (p t) = lieGroupExp (I := J) (t • e Y) := by
    rw [show p t = lieGroupExp (I := I) (t • Y) from rfl,
      lieGroupExp_naturality C.proj hC.2]
    change lieGroupExp (I := J) (e (t • Y)) = _
    rw [map_smul]
  have hp (t : ℝ) : p t ∈ K := by
    change C.proj (p t) ∈ cartanFixedSubgroup θ
    apply (mem_cartanFixedSubgroup θ (C.proj (p t))).mpr
    rw [hproj]
    have h := lieGroupExp_naturality θ.toMonoidHom hs (t • e Y)
    change θ (lieGroupExp (I := J) (t • e Y)) =
      lieGroupExp (I := J) (θd (t • e Y)) at h
    have hscale : θd (t • e Y) = t • e Y :=
      (θd.map_smul t (e Y)).trans (congrArg (fun z : GroupLieAlgebra J D ↦ t • z) hY)
    exact h.trans (congrArg (fun z : GroupLieAlgebra J D ↦ lieGroupExp (I := J) z) hscale)
  let q (t : ℝ) : K := ⟨p t, hp t⟩
  have hq : Continuous q := (contMDiff_lieGroupExp_smul (I := I) Y).continuous.subtype_mk _
  have hq₀ : q 0 = 1 := Subtype.ext (by simp [q, p, lieGroupExp_zero])
  have hpi : Real.pi ∈ connectedComponent (0 : ℝ) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  refine ⟨q Real.pi, ?_, ?_⟩
  · simpa only [hq₀] using hq.mapsTo_connectedComponent 0 hpi
  · intro h
    obtain ⟨hCube, hSquare⟩ :=
      half_normalizedRootGenerator_cartan a ϑ ha β (φ β) (hφ β) (he β) (hτ β) h
    change LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (Real.pi • Y)) (h : L) = _
    rw [lieAdjoint_lieGroupExp_smul_eq_of_cubic_of_finite_ker r hr Y (h : L) hCube,
      Real.sin_pi, zero_smul, add_zero, Real.cos_pi, sub_neg_eq_add,
      one_add_one_eq_two, hSquare, ← sub_eq_add_neg]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- A root reflection is realized, simultaneously on all original normalized split
compact generators up to sign, by an element of the original inverse-image identity component.

Blueprint: unitary_shimura.normalized_generators_weyl_transport
-/
theorem exists_preimageIdentity_conjugates_generators_of_reflection
    (β : a.root) :
    ∃ u : C.preimage (cartanFixedSubgroup θ),
      u ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
      ∀ α : a.root,
        LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (u : G) (normalizedRootGenerator (φ α)) =
            normalizedRootGenerator (φ ((IsKilling.rootSystem a).reflectionPerm β α)) ∨
          LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (u : G) (normalizedRootGenerator (φ α)) =
            -normalizedRootGenerator (φ ((IsKilling.rootSystem a).reflectionPerm β α)) := by
  obtain ⟨u, hu, hAa⟩ := exists_preimageIdentity_adjoint_eq_root_reflection
    C hC θ hs hi ρ hρ hρi a ϑ hϑ ha φ hφ he hτ β
  let I := 𝓘(ℝ, E)
  let L := GroupLieAlgebra I G
  let A := LieGroups.lieAdjointEquiv (I := I) (u : G)
  have hcomm (x : L) : ϑ (A x) = A (ϑ x) :=
    doubleCover_lieAdjoint_commutes_of_fixed_projection C hC θ hs hi ϑ hϑ u x
  let P := IsKilling.rootSystem a
  let w := P.coreflection β
  have hAa' (h : a) : A (h : L) = (w h : L) := by
    change A (h : L) = (h : L) - β.1 h • ((IsKilling.coroot β.1 : a) : L)
    exact hAa h
  refine ⟨u, hu, fun α ↦ ?_⟩
  let δ := P.reflectionPerm β α
  let αL : a →ₗ[ℝ] ℝ := α.1
  let βL : a →ₗ[ℝ] ℝ := β.1
  have hβH : βL (P.coroot β) = 2 := P.pairing_same β
  have hw (h : a) : α.1 h = δ.1 (w h) := by
    change (P.root α) h = (P.root (P.reflectionPerm β α)) (P.coreflection β h)
    rw [P.root_reflectionPerm, P.reflection_apply, P.coreflection_apply]
    change αL h = αL (h - βL h • P.coroot β) -
      αL (P.coroot β) * βL (h - βL h • P.coroot β)
    simp only [map_sub, map_smul, hβH]
    ring
  let f := A.toLieHom.comp (φ α)
  have hf : f ≠ 0 := by
    intro hz
    apply hφ α
    exact DFunLike.ext _ _ (fun X ↦ A.injective
      ((DFunLike.congr_fun hz X).trans A.map_zero.symm))
  have hef : f sl2E ∈ weightSpace L (δ.1 : a → ℝ) := by
    apply (mem_weightSpace (M := L) _ _).mpr
    intro h
    have hh : A (w.symm h : L) = (h : L) := by rw [hAa', w.apply_symm_apply]
    have hroot : α.1 (w.symm h) = δ.1 h := by rw [hw, w.apply_symm_apply]
    change ⁅(h : L), A (φ α sl2E)⁆ = δ.1 h • A (φ α sl2E)
    calc
      ⁅(h : L), A (φ α sl2E)⁆ = ⁅A (w.symm h : L), A (φ α sl2E)⁆ := by rw [hh]
      _ = A ⁅(w.symm h : L), φ α sl2E⁆ := (A.map_lie _ _).symm
      _ = A (α.1 (w.symm h) • φ α sl2E) :=
        congrArg A ((mem_weightSpace (M := L) _ _).mp (he α) (w.symm h))
      _ = δ.1 h • A (φ α sl2E) := by rw [hroot]; exact A.map_smul _ _
  have hτf (X) : f (sl2NegativeTranspose X) = ϑ (f X) :=
    (congrArg A (hτ α X)).trans (hcomm (φ α X)).symm
  have hsign := cartan_root_generator_eq_or_eq_neg a ϑ ha δ (φ δ) f
    (hφ δ) hf (he δ) hef (hτ δ) hτf
  change A (normalizedRootGenerator (φ α)) = normalizedRootGenerator (φ δ) ∨
    A (normalizedRootGenerator (φ α)) = -normalizedRootGenerator (φ δ) at hsign
  exact hsign

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- Every element of the split Weyl group is realized on each original normalized
compact generator up to sign by the original inverse-image identity component.

Blueprint: unitary_shimura.normalized_generators_weyl_transport
-/
theorem exists_preimageIdentity_conjugates_generators_of_weyl
    (g : (IsKilling.rootSystem a).weylGroup) (α : a.root) :
    ∃ u : C.preimage (cartanFixedSubgroup θ),
      u ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
      (LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (u : G) (normalizedRootGenerator (φ α)) =
          normalizedRootGenerator (φ ((IsKilling.rootSystem a).weylGroupToPerm g α)) ∨
        LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (u : G) (normalizedRootGenerator (φ α)) =
          -normalizedRootGenerator (φ ((IsKilling.rootSystem a).weylGroupToPerm g α))) := by
  let P := IsKilling.rootSystem a
  let K := C.preimage (cartanFixedSubgroup θ)
  let Z (j : a.root) := normalizedRootGenerator (φ j)
  let Q (v : P.Aut) : Prop := ∀ α : a.root, ∃ u : K,
    u ∈ connectedComponent (1 : K) ∧
      (LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (u : G) (Z α) =
          Z ((RootPairing.Equiv.indexHom P v) α) ∨
        LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (u : G) (Z α) =
          -Z ((RootPairing.Equiv.indexHom P v) α))
  have hQ (v : P.Aut) (hv : v ∈ P.weylGroup) : Q v := by
    induction hv using RootPairing.weylGroup.induction P with
    | mem β =>
      intro α
      obtain ⟨u, hu, hgen⟩ := exists_preimageIdentity_conjugates_generators_of_reflection
        C hC θ hs hi ρ hρ hρi a ϑ hϑ ha φ hφ he hτ β
      exact ⟨u, hu, hgen α⟩
    | one =>
      intro α
      refine ⟨1, mem_connectedComponent, Or.inl ?_⟩
      change LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (1 : G) (Z α) = Z α
      simp only [LieGroups.lieAdjoint_one, ContinuousLinearMap.id_apply]
    | mul x y hx hy ihx ihy =>
      intro α
      obtain ⟨u, hu, hgu⟩ := ihy α
      obtain ⟨v, hv, hgv⟩ := ihx ((RootPairing.Equiv.indexHom P y) α)
      refine ⟨v * u, (Subgroup.connectedComponentOfOne K).mul_mem hv hu, ?_⟩
      change LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) ((v * u : K) : G) (Z α) =
          Z ((RootPairing.Equiv.indexHom P (x * y)) α) ∨
        LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) ((v * u : K) : G) (Z α) =
          -Z ((RootPairing.Equiv.indexHom P (x * y)) α)
      rw [map_mul, Equiv.Perm.mul_apply, Subgroup.coe_mul,
        LieGroups.lieAdjoint_mul, ContinuousLinearMap.comp_apply]
      rcases hgu with hgu | hgu <;> rcases hgv with hgv | hgv
      · exact Or.inl (by rw [hgu, hgv])
      · exact Or.inr (by rw [hgu, hgv])
      · exact Or.inr (by rw [hgu, map_neg, hgv])
      · exact Or.inl (by rw [hgu, map_neg, hgv, neg_neg])
  exact hQ g.1 g.2 α

end

set_option backward.isDefEq.respectTransparency false in
/-- Original normalized compact generators for equal-length split roots in an
irreducible root system are conjugate up to sign in the original inverse-image
identity component, including type G2.

Blueprint: unitary_shimura.normalized_generators_weyl_transport
-/
theorem exists_preimageIdentity_conjugates_generators_of_rootLength_eq
    {n : ℕ} (ρ : D →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [(IsKilling.rootSystem a).IsIrreducible]
    (ϑ : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hϑ : ∀ x, doubleCoverDifferential hC (ϑ x) =
      mulAutDifferential θ hs hi (doubleCoverDifferential hC x))
    (ha : ∀ h : a, ϑ (h : GroupLieAlgebra 𝓘(ℝ, E) G) = -(h : _))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root,
      φ j sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, E) G) (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X))
    (α δ : a.root)
    (hlen : ((IsKilling.rootSystem a).posRootForm ℤ).rootLength α =
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength δ) :
    ∃ u : C.preimage (cartanFixedSubgroup θ),
      u ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
      (LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (u : G) (normalizedRootGenerator (φ α)) =
          normalizedRootGenerator (φ δ) ∨
        LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (u : G) (normalizedRootGenerator (φ α)) =
          -normalizedRootGenerator (φ δ)) := by
  let P := IsKilling.rootSystem a
  obtain ⟨g, hg⟩ :=
    (Langlands.RootData.exists_weylGroup_smul_root_eq_iff_rootLength_eq
      P (P.posRootForm ℤ) α δ).mpr hlen
  have hindex : P.weylGroupToPerm g α = δ :=
    P.root.injective ((P.weylGroup_apply_root g α).symm.trans hg)
  obtain ⟨u, hu, hgen⟩ := exists_preimageIdentity_conjugates_generators_of_weyl
    C hC θ hs hi ρ hρ hρi a ϑ hϑ ha φ hφ he hτ g α
  have hZ : normalizedRootGenerator (φ (P.weylGroupToPerm g α)) =
      normalizedRootGenerator (φ δ) :=
    congrArg (fun j : a.root ↦ normalizedRootGenerator (φ j)) hindex
  exact ⟨u, hu, hgen.imp (fun h ↦ h.trans hZ) (fun h ↦ h.trans (congrArg Neg.neg hZ))⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- Suppose that a strongly orthogonal family of split roots has zero common kernel.
For each split root of the same length as a member of the family, its normalized
generator is conjugate, up to sign and the factor $i$, to a noncompact imaginary
coroot at the prescribed fundamental Cartan. The conjugating element belongs to
the identity component of the inverse image of the fixed subgroup. -/
theorem exists_preimageIdentity_conjugates_split_generator_of_stronglyOrthogonal_family
    [CompactSpace (cartanFixedSubgroup θ)]
    {n : ℕ} (ρ : D →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, F) D)]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    (ϑ : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hϑ : ∀ x, doubleCoverDifferential hC (ϑ x) =
      mulAutDifferential θ hs hi (doubleCoverDifferential hC x))
    (a b : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [b.IsCartanSubalgebra]
    (ha : ∀ x : a, ϑ (x : GroupLieAlgebra 𝓘(ℝ, E) G) = -(x : _))
    (hbStable : ∀ x ∈ b, ϑ x ∈ b)
    (hbCentral : ∀ x : fixedLieSubalgebra ϑ,
      (∀ y ∈ b ⊓ fixedLieSubalgebra ϑ, ⁅(x : _), y⁆ = 0) ↔
        (x : GroupLieAlgebra 𝓘(ℝ, E) G) ∈ b)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, E) G) (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X))
    [(IsKilling.rootSystem a).IsIrreducible]
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (hker : (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)) = ⊥)
    (i j : a.root) (hj : j ∈ S)
    (hijlen : ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j) :
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    let bC := complexifiedLieSubalgebra b
    letI : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    ∃ k : C.preimage (cartanFixedSubgroup θ),
      k ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
      ∃ β : bC.root,
        (((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] L) =
          complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
            (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ i)) ∨
        ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] L) =
          -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
            (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ i))) ∧
        (∀ z : bC, ∃ z' : bC, complexificationLieEquiv ϑ (z : ℂ ⊗[ℝ] L) =
          (z' : ℂ ⊗[ℝ] L) ∧ β.1 z' = β.1 z) ∧
        (∀ z ∈ rootSpace bC (β.1 : bC → ℂ), complexificationLieEquiv ϑ z = -z) := by
  intro L bC
  let : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
  let I := 𝓘(ℝ, E)
  let e := doubleCoverDifferential hC
  let θd := mulAutDifferential θ hs hi
  let ϑC := complexificationLieEquiv ϑ
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  have hCartan : IsCartanInvolution ϑ :=
    cartanInvolution_of_intertwining_lieEquiv e ϑ θd hθ hϑ
  let Z (j : a.root) := normalizedRootGenerator (φ j)
  obtain ⟨w, hw, hW⟩ := exists_preimageIdentity_conjugates_generators_of_rootLength_eq
    C hC θ hs hi ρ hρ hρi a ϑ hϑ ha φ hφ he hτ i j hijlen
  obtain ⟨c, b₁, hb₁, hsum, hBC, _, hc, hstable₁, hfix, _⟩ :=
    exists_cayley_realCartan_fixes_commonRootKernel a ϑ ha S hS φ
      (fun j _ ↦ hφ j) (fun j _ ↦ he j) (fun j _ ↦ hτ j)
  let : b₁.IsCartanSubalgebra := hb₁
  have hbT : b₁.toSubmodule = Submodule.span ℝ (Z '' (↑S : Set a.root)) := by
    rw [hker, Submodule.map_bot, bot_sup_eq] at hsum
    exact hsum
  have hcentral := centralizes_fixedPart_iff_mem_of_fixed_cartan ϑ b₁ (hbT.trans hfix.symm)
  let aC := complexifiedLieSubalgebra a
  let : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let t := aC.map c.toLieHom
  let : t.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  have hstablet (z : t) : ϑC (z : ℂ ⊗[ℝ] L) ∈ t := by
    change ϑC (z : ℂ ⊗[ℝ] L) ∈ (complexifiedLieSubalgebra a).map c.toLieHom
    rw [← hBC]
    exact complexificationLieEquiv_mem_complexifiedLieSubalgebra b₁ ϑ hstable₁
      (by rw [hBC]; exact z.property)
  obtain ⟨f₀, _, hcor₀, _, _⟩ := exists_cayleyCartan_rootEquiv_preserves_length a c
  let β := f₀ j
  have hcor : ((IsKilling.coroot β.1 : t) : ℂ ⊗[ℝ] L) = Complex.I ⊗ₜ[ℝ] Z j :=
    (hcor₀ j).trans (hc j hj).1
  obtain ⟨_, hNC, _⟩ := noncompact_imaginary_root_of_normalized_cayley a ϑ hCartan.1
    ha j (φ j) (hφ j) (he j) (hτ j) c (hc j hj).2 β (hcor₀ j) hstablet
  obtain ⟨u, hu, huMap⟩ := exists_preimageIdentity_maps_fundamentalCartan C hC θ hs hi ρ hρ hρi
    hθ ϑ hϑ b₁ b hcentral hbCentral
  let A := LieGroups.lieAdjointEquiv (I := I) (u : G)
  let AC := complexificationLieEquiv A
  have hcomm (x : L) : ϑ (A x) = A (ϑ x) :=
    doubleCover_lieAdjoint_commutes_of_fixed_projection C hC θ hs hi ϑ hϑ u x
  have hcommC (z : ℂ ⊗[ℝ] L) : ϑC (AC z) = AC (ϑC z) :=
    complexificationLieEquiv_commutes ϑ A hcomm z
  let t' := t.map AC.toLieHom
  let : t'.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv t AC
  have hMap : t' = bC := calc
    t' = (complexifiedLieSubalgebra b₁).map AC.toLieHom :=
      congrArg (fun d : LieSubalgebra ℂ (ℂ ⊗[ℝ] L) ↦ d.map AC.toLieHom) hBC.symm
    _ = complexifiedLieSubalgebra (b₁.map A.toLieHom) :=
      (complexifiedLieSubalgebra_map_lieEquiv b₁ A).symm
    _ = bC := congrArg complexifiedLieSubalgebra huMap
  obtain ⟨F, hcorF, hspace, hlenF⟩ := exists_rootEquiv_of_complexCartan_map t AC
  have hstable : ∀ z : t', ϑC (z : ℂ ⊗[ℝ] L) ∈ t' := by
    intro z
    let w : ℂ ⊗[ℝ] L := z
    change ϑC w ∈ t'
    have hw : w ∈ bC := hMap ▸ (show w ∈ t' from z.property)
    exact hMap.symm ▸ complexificationLieEquiv_mem_complexifiedLieSubalgebra b ϑ hbStable hw
  have hNC' : ∀ z ∈ rootSpace t' ((F β).1 : t' → ℂ), ϑC z = -z := by
    intro z hz
    obtain ⟨x, rfl⟩ := AC.surjective z
    change ϑC (AC x) = -AC x
    rw [hcommC, hNC x ((hspace β x).mp hz), map_neg]
  have hβne := t'.isNonZero_coe_root (F β)
  obtain ⟨_, X, _, ht, hX, _⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hβne
  have hImag := (root_isImaginary_and_noncompact_of_neg_eigenvector
    t' (F β) X hX ht.e_ne_zero ϑC hstable (hNC' X hX)).1
  let K := C.preimage (cartanFixedSubgroup θ)
  let k : K := u * w
  have hk : k ∈ connectedComponent (1 : K) :=
    (Subgroup.connectedComponentOfOne K).mul_mem hu hw
  have hWC :
      complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (w : G))
          (Complex.I ⊗ₜ[ℝ] Z i) = Complex.I ⊗ₜ[ℝ] Z j ∨
      complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (w : G))
          (Complex.I ⊗ₜ[ℝ] Z i) = -(Complex.I ⊗ₜ[ℝ] Z j) := by
    simp only [complexificationLieEquiv_tmul]
    exact hW.imp (congrArg (fun X : L ↦ Complex.I ⊗ₜ[ℝ] X))
      (fun h ↦ (congrArg (fun X : L ↦ Complex.I ⊗ₜ[ℝ] X) h).trans
        (TensorProduct.tmul_neg _ _))
  have hmul : complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (k : G))
        (Complex.I ⊗ₜ[ℝ] Z i) = AC
      (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (w : G))
        (Complex.I ⊗ₜ[ℝ] Z i)) := by
    simp only [AC, complexificationLieEquiv_tmul]
    change Complex.I ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := I) ((u * w : K) : G) (Z i) = _
    rw [Subgroup.coe_mul, LieGroups.lieAdjoint_mul, ContinuousLinearMap.comp_apply]
    rfl
  have hresult (d : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) (hd : d = t') [d.IsCartanSubalgebra] :
      ∃ γ : d.root,
        (((IsKilling.coroot γ.1 : d) : ℂ ⊗[ℝ] L) =
          complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (k : G))
            (Complex.I ⊗ₜ[ℝ] Z i) ∨
        ((IsKilling.coroot γ.1 : d) : ℂ ⊗[ℝ] L) =
          -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (k : G))
            (Complex.I ⊗ₜ[ℝ] Z i)) ∧
        (∀ z : d, ∃ z' : d, ϑC (z : ℂ ⊗[ℝ] L) = (z' : ℂ ⊗[ℝ] L) ∧ γ.1 z' = γ.1 z) ∧
        (∀ z ∈ rootSpace d (γ.1 : d → ℂ), ϑC z = -z) := by
    subst d
    refine ⟨F β, ?_, hImag, hNC'⟩
    rcases hWC with hWC | hWC
    · exact Or.inl (by rw [hcorF β, hcor, hmul, hWC])
    · exact Or.inr (by rw [hcorF β, hcor, hmul, hWC, map_neg, neg_neg])
  exact ⟨k, hk, hresult bC hMap.symm⟩

end

end Langlands.RealCoveringGroups
