import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviDynkinBase
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviComponentCartanBase
import LanglandsLean.AlgebraicGroups.RootData.DynkinComponentTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimpleRootHomComparison

/-! # The original simple root homomorphisms on each derived Levi ideal -/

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

local instance leviRootHomsDerivedCartan : (c).IsCartanSubalgebra :=
  isCartanSubalgebra_comap_derivedSeries b

local instance leviRootHomsDerivedTriangularizable : IsTriangularizable ℝ c D :=
  isTriangularizable_comap_ideal b D

local instance leviRootHomsDerivedKilling : IsKilling ℝ D := isKilling_derivedSeries

include hdi hd he in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- A retained root homomorphism lifts to the derived Levi and its
positive and negative generators lie in the corresponding root spaces.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_derivedLeviRootHom
    (α : a.root) (hα : (ν (IsKilling.coroot α.1)).im = 0)
    (β : (c).root) (hβ : ∀ x : c, β.1 x = α.1 (e ⟨x.1.1, x.2⟩))
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (hn : φ ≠ 0)
    (hE : φ sl2E ∈ rootSpace a (α.1 : a → ℝ))
    (hF : φ sl2F ∈ rootSpace a (-α.1 : Weight ℝ a L)) :
    ∃ ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ D,
      (∀ X, d (ψ X : J) = φ X) ∧ ψ ≠ 0 ∧
      ψ sl2E ∈ rootSpace c (β.1 : c → ℝ) ∧
      ψ sl2F ∈ rootSpace c (-β.1 : Weight ℝ c D) := by
  let u := d.equivRangeOfInjective hdi
  have hm (X : SpecialLinear.sl (Fin 2) ℝ) : φ X ∈ d.range := by
    change φ X ∈ d.toLinearMap.range
    rw [hd]
    exact sl2_image_mem_imaginaryParameterCentralizer a ν α hα φ hE hF X
  let p : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ d.range :=
    { toFun := fun X ↦ ⟨φ X, hm X⟩
      map_add' := fun X Y ↦ Subtype.ext (φ.map_add X Y)
      map_smul' := fun s X ↦ Subtype.ext (φ.map_smul s X)
      map_lie' := fun {X Y} ↦ Subtype.ext (φ.map_lie X Y) }
  let f := u.symm.toLieHom.comp p
  have hf (X : SpecialLinear.sl (Fin 2) ℝ) : d (f X) = φ X :=
    congrArg Subtype.val (u.apply_symm_apply (p X))
  have hfn : f ≠ 0 := by
    intro hz
    apply hn
    apply LieHom.ext
    intro X
    rw [← hf X, hz, LieHom.zero_apply, map_zero]
    rfl
  have hbr (x y : J) : ⁅x, y⁆ ∈ D := by
    simpa only [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero] using
      (LieSubmodule.lie_mem_lie (I := (⊤ : LieIdeal ℝ J)) (N := (⊤ : LieIdeal ℝ J))
        (LieSubmodule.mem_top x) (LieSubmodule.mem_top y))
  have ht := sl2Hom_imageTriple f hfn
  have hH : f sl2H ∈ D := ht.lie_e_f ▸ hbr _ _
  have hE' : f sl2E ∈ D := by
    have h := hbr (f sl2H) (f sl2E)
    rw [ht.lie_h_e_smul ℝ] at h
    exact ((D).toSubmodule.smul_mem_iff (by norm_num : (2 : ℝ) ≠ 0)).mp h
  have hF' : f sl2F ∈ D := by
    have h := hbr (f sl2H) (f sl2F)
    rw [ht.lie_lie_smul_f ℝ] at h
    exact ((D).toSubmodule.smul_mem_iff (by norm_num : (2 : ℝ) ≠ 0)).mp ((D).neg_mem_iff.mp h)
  let ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ D :=
    { toFun := fun X ↦ ⟨f X, by
        rw [sl2_eq_generator_sum X, map_add, map_add, map_smul, map_smul, map_smul]
        exact (D).add_mem ((D).add_mem ((D).smul_mem _ hH) ((D).smul_mem _ hE')) ((D).smul_mem _ hF')⟩
      map_add' := fun X Y ↦ Subtype.ext (f.map_add X Y)
      map_smul' := fun s X ↦ Subtype.ext (f.map_smul s X)
      map_lie' := fun {X Y} ↦ Subtype.ext (f.map_lie X Y) }
  have hnψ : ψ ≠ 0 := by
    intro hz
    apply hfn
    apply LieHom.ext
    intro X
    exact congrArg (fun g : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ D ↦ (g X : J)) hz
  refine ⟨ψ, hf, hnψ, ?_, ?_⟩
  · apply (mem_lieRootSpace_iff c _ _).mpr
    intro x
    apply Subtype.ext
    apply hdi
    change d ⁅(x.1 : J), f sl2E⁆ = d (β.1 x • f sl2E)
    rw [d.map_lie, map_smul, hf, hβ, he (⟨x.1.1, x.2⟩ : b)]
    exact IsKilling.lie_eq_smul_of_mem_rootSpace hE _
  · apply (mem_lieRootSpace_iff c _ _).mpr
    intro x
    apply Subtype.ext
    apply hdi
    change d ⁅(x.1 : J), f sl2F⁆ = d ((-(β.1 x)) • f sl2F)
    rw [d.map_lie, map_smul, hf, hβ, he (⟨x.1.1, x.2⟩ : b)]
    exact IsKilling.lie_eq_smul_of_mem_rootSpace hF _

include hdi hd he in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- A simple split Lie algebra with a base indexed by a retained Dynkin
component and with the corresponding Cartan pairings identifies with
the simple ideal of the derived Levi. The identification intertwines
the prescribed normalized root homomorphisms through the original
inclusion of the Levi into the ambient Lie algebra.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_derivedLevi_componentLieEquiv
    {U : Type*} [LieRing U] [LieAlgebra ℝ U] [FiniteDimensional ℝ U]
    [IsKilling ℝ U] [LieAlgebra.IsSimple ℝ U]
    (aU : LieSubalgebra ℝ U) [aU.IsCartanSubalgebra] [IsTriangularizable ℝ aU U]
    (ΔU : (IsKilling.rootSystem aU).Base)
    (ψ : ΔU.support → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ U)
    (hψ : ∀ j, ψ j ≠ 0)
    (hψE : ∀ j, ψ j sl2E ∈ rootSpace aU (j.val.val : aU → ℝ))
    (hψF : ∀ j, ψ j sl2F ∈ rootSpace aU (-j.val.val : Weight ℝ aU U))
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : ∀ x : a, θ (x : L) = -(x : L))
    (θJ : J ≃ₗ⁅ℝ⁆ J) (hθJ : ∀ x : J, d (θJ x) = θ (d x))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ α, φ α ≠ 0)
    (hφE : ∀ α, φ α sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θ (φ α X))
    (Δ : (IsKilling.rootSystem a).Base)
    (hdom : ∀ i ∈ Δ.support, 0 ≤ (ν (IsKilling.coroot i.1)).im) :
    let T : Set a.root := {i ∈ Δ.support | (ν (IsKilling.coroot i.1)).im = 0}
    ∀ i : T,
      let E : Set T := {j | Relation.EqvGen
        (fun x y : T ↦ x ≠ y ∧ (IsKilling.rootSystem a).pairing x y ≠ 0) i j}
      ∀ sU : E ≃ ΔU.support,
      (∀ j k : E, (IsKilling.rootSystem aU).pairing (sU j) (sU k) =
        (IsKilling.rootSystem a).pairing j.val.val k.val.val) →
      ∃ (I : LieIdeal ℝ D) (u : U ≃ₗ⁅ℝ⁆ I), IsAtom I ∧
        (∀ j : T, φ j.val sl2E ∈
          (I.toSubmodule.map (D).incl.toLinearMap).map d.toLinearMap ↔ j ∈ E) ∧
        ∀ (j : E) (X : SpecialLinear.sl (Fin 2) ℝ),
          d (((u (ψ (sU j) X) : I) : D) : J) = φ j.val.val X := by
  classical
  intro T i E sU hU
  obtain ⟨r, ΔJ, hr, hp, hev⟩ :=
    exists_derivedLevi_basedRootComparison a ν d hdi hd b e he θ hθ θJ hθJ φ hφ hφE hτ Δ hdom
  let V : Set a.root := {α | (ν (IsKilling.coroot α.1)).im = 0}
  let t : T ≃ {i : V // i.1 ∈ Δ.support} :=
    { toFun := fun j ↦ ⟨⟨j.1, j.2.2⟩, j.2.1⟩
      invFun := fun j ↦ ⟨j.1.1, j.2, j.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let s := t.trans (r.subtypeEquiv fun j ↦ (hr j).symm)
  have hpair (j k : T) :
      (IsKilling.rootSystem c).pairing (s j) (s k) = (IsKilling.rootSystem a).pairing j k :=
    hp (t j).1 (t k).1
  obtain ⟨I, ⟨hI, hE⟩, _⟩ :=
    exists_unique_atom_of_dynkinComponent_of_pairing c ΔJ (IsKilling.rootSystem a) T s hpair i
  let : IsKilling ℝ I := isKilling_ideal I
  let : LieAlgebra.IsSimple ℝ I := LieAlgebra.IsSemisimple.isSimple_of_isAtom I hI
  let hIJ : IsCompl I.toSubmodule Iᶜ.toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I))
  let aI := (c).comap I.incl
  let : aI.IsCartanSubalgebra := isCartanSubalgebra_comap_of_complementary_ideal c I Iᶜ hIJ
  let : IsTriangularizable ℝ aI I := isTriangularizable_comap_ideal c I
  obtain ⟨rI, ΔI, hrI, hbI, _, _, hpI, hevI⟩ :=
    exists_complementaryIdeal_base c ΔJ I Iᶜ hIJ
  let k : ΔI.support → T := fun j ↦ s.symm ⟨rI j.1, (hbI j.1).mp j.2⟩
  have hk (j : ΔI.support) : ((s (k j) : ΔJ.support) : (c).root) = rI j.1 :=
    congrArg Subtype.val (s.apply_symm_apply ⟨rI j.1, (hbI j.1).mp j.2⟩)
  let kE : ΔI.support → E := fun j ↦ ⟨k j, (hE (k j)).mp
    ((hk j).symm ▸ (hrI ▸ Set.mem_range_self j.1))⟩
  have hki : Function.Injective kE := fun x y h ↦ Subtype.ext (rI.injective
    ((hk x).symm.trans ((congrArg (fun j : E ↦ ((s j.1 : ΔJ.support) : (c).root)) h).trans (hk y))))
  have hks : Function.Surjective kE := by
    intro j
    obtain ⟨x, hx⟩ : ((s j.1 : ΔJ.support) : (c).root) ∈ Set.range rI :=
      hrI.symm ▸ (hE j.1).mpr j.2
    let y : ΔI.support := ⟨x, (hbI x).mpr (hx.symm ▸ (s j.1).2)⟩
    refine ⟨y, Subtype.ext (s.injective (Subtype.ext ?_))⟩
    exact (hk y).trans hx
  let v : ΔI.support ≃ E := Equiv.ofBijective kE ⟨hki, hks⟩
  have hlabel (j : ΔI.support) : rI j.1 = (s (v j).1 : (c).root) := (hk j).symm
  let u₀ : ΔU.support ≃ ΔI.support := sU.symm.trans v.symm
  have hA : ΔU.cartanMatrix.reindex u₀ u₀ = ΔI.cartanMatrix := by
    ext x y
    apply Int.cast_injective (α := ℝ)
    change ((ΔU.cartanMatrix (sU (v x)) (sU (v y)) : ℤ) : ℝ) =
      ((ΔI.cartanMatrix x y : ℤ) : ℝ)
    rw [show ((ΔU.cartanMatrix (sU (v x)) (sU (v y)) : ℤ) : ℝ) =
      (IsKilling.rootSystem aU).pairing (sU (v x)) (sU (v y))
      from RootPairing.Base.algebraMap_cartanMatrixIn_apply ℤ ΔU _ _,
      show ((ΔI.cartanMatrix x y : ℤ) : ℝ) = (IsKilling.rootSystem aI).pairing x y
      from RootPairing.Base.algebraMap_cartanMatrixIn_apply ℤ ΔI x y,
      hpI, hlabel, hlabel, hpair, hU]
  have hfam (j : ΔI.support) :
      ∃ f : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ I,
        f ≠ 0 ∧ f sl2E ∈ rootSpace aI (j.val.val : aI → ℝ) ∧
        f sl2F ∈ rootSpace aI (-j.val.val : Weight ℝ aI I) ∧
        ∀ X, d (((f X : I) : D) : J) = φ (v j).val.val X := by
    let α := (v j).val.val
    have hα : (ν (IsKilling.coroot α.1)).im = 0 := (v j).1.2.2
    have hroot (x : c) : (rI j.1).1 x = α.1 (e ⟨x.1.1, x.2⟩) := by
      rw [hlabel]
      exact hev ⟨α, hα⟩ x
    obtain ⟨g, hg, hgn, hgE, hgF⟩ := exists_derivedLeviRootHom a ν d hdi hd b e he
      α hα (rI j.1) hroot (φ α) (hφ α) (weightSpace_le_genWeightSpace L _ (hφE α))
      (cartan_root_hom_F_mem_rootSpace a θ hθ α (φ α) (hφE α) (hτ α))
    have hgI : (rI j.1) ∈ I.rootSet := hrI ▸ Set.mem_range_self j.1
    have hgEI : g sl2E ∈ I := hgI hgE
    have hneg : (-(rI j.1).1 : Weight ℝ c D) =
        ((IsKilling.rootSystem c).reflectionPerm (rI j.1) (rI j.1)).1 := by
      apply Weight.ext
      intro x
      have h := congrArg (fun f : Module.Dual ℝ c ↦ f x)
        ((IsKilling.rootSystem c).root_reflectionPerm (rI j.1) (rI j.1))
      rw [RootPairing.reflection_apply_self] at h
      exact h.symm
    have hgFI : g sl2F ∈ I := by
      rw [hneg] at hgF
      exact ((I.reflectionPerm_mem_rootSet_iff _ _).mpr hgI) hgF
    have hgHI : g sl2H ∈ I := by
      rw [← sl2_isSl2Triple.lie_e_f, g.map_lie]
      exact I.lie_mem hgFI
    let f : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ I :=
      { toFun := fun X ↦ ⟨g X, by
          rw [sl2_eq_generator_sum X, map_add, map_add, map_smul, map_smul, map_smul]
          exact I.add_mem (I.add_mem (I.smul_mem _ hgHI) (I.smul_mem _ hgEI)) (I.smul_mem _ hgFI)⟩
        map_add' := fun X Y ↦ Subtype.ext (g.map_add X Y)
        map_smul' := fun z X ↦ Subtype.ext (g.map_smul z X)
        map_lie' := fun {X Y} ↦ Subtype.ext (g.map_lie X Y) }
    refine ⟨f, fun hz ↦ hgn ?_, ?_, ?_, hg⟩
    · apply LieHom.ext
      intro X
      exact congrArg (fun z : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ I ↦ (z X : D)) hz
    · apply (mem_lieRootSpace_iff aI _ _).mpr
      intro x
      apply Subtype.ext
      change ⁅(x.1 : D), g sl2E⁆ = j.val.val x • g sl2E
      rw [← hevI j.1 x]
      exact IsKilling.lie_eq_smul_of_mem_rootSpace hgE ⟨x.1.1, x.2⟩
    · apply (mem_lieRootSpace_iff aI _ _).mpr
      intro x
      apply Subtype.ext
      change ⁅(x.1 : D), g sl2F⁆ = -(j.val.val x) • g sl2F
      rw [← hevI j.1 x]
      exact IsKilling.lie_eq_smul_of_mem_rootSpace hgF ⟨x.1.1, x.2⟩
  choose f hfn hFE hFF hfd using hfam
  obtain ⟨u, _, hu, _⟩ :=
    exists_lieEquiv_intertwining_simpleRootHoms ΔU ΔI u₀ hA ψ hψ hψE hψF f hfn hFE hFF
  refine ⟨I, u, hI, ?_, ?_⟩
  · intro j
    let α := j.val
    let β : (c).root := s j
    have hβ (x : c) : β.1 x = α.1 (e ⟨x.1.1, x.2⟩) := hev (t j).1 x
    obtain ⟨g, hg, hgn, hgE, _⟩ := exists_derivedLeviRootHom a ν d hdi hd b e he
      α j.property.2 β hβ (φ α) (hφ α) (weightSpace_le_genWeightSpace L _ (hφE α))
      (cartan_root_hom_F_mem_rootSpace a θ hθ α (φ α) (hφE α) (hτ α))
    have hmem : φ α sl2E ∈ (I.toSubmodule.map (D).incl.toLinearMap).map d.toLinearMap ↔
        g sl2E ∈ I := by
      rw [← hg sl2E]
      constructor
      · rintro ⟨_, ⟨Y, hY, rfl⟩, hYeq⟩
        have hYeq' : Y = g sl2E := Subtype.ext (hdi hYeq)
        exact hYeq' ▸ hY
      · intro h
        exact ⟨(g sl2E : J), ⟨g sl2E, h, rfl⟩, rfl⟩
    have hspan : (rootSpace c β.1).toSubmodule = ℝ ∙ g sl2E :=
      eq_span_singleton_of_mem_of_finrank_eq_one
        (IsKilling.finrank_rootSpace_eq_one β.1 ((c).isNonZero_coe_root β)) hgE
        (sl2Hom_imageTriple g hgn).e_ne_zero
    have hroot : β ∈ I.rootSet ↔ g sl2E ∈ I := by
      change (rootSpace c β.1) ≤ I.restr c ↔ _
      rw [← LieSubmodule.toSubmodule_le_toSubmodule, hspan, Submodule.span_singleton_le_iff_mem]
      rfl
    exact hmem.trans (hroot.symm.trans (hE j))
  · intro j X
    rw [hu]
    simpa only [u₀, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hfd (v.symm j) X

end Langlands.RealCoveringGroups
