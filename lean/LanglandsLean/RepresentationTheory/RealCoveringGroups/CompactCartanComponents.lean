import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanPositivity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactAdjointConjugacy
import Mathlib.Topology.Homotopy.Lifting

/-! # Split Cartan normalizers and compact components -/

noncomputable section

open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- In a faithful inverse-transpose realization, a vector negated by the
Cartan involution can be conjugated into the split Cartan by an element
of the identity component of the compact subgroup.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_compactIdentity_lieAdjoint_mem_of_splitCartan
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (θ : MulAut G) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    {n : ℕ} (ρ : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    (hρθ : ∀ g, (ρ (θ g) : Matrix (Fin n) (Fin n) ℝ) =
      (↑((ρ g)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (ha : ∀ x : a, mulAutDifferential θ hs hi (x : GroupLieAlgebra 𝓘(ℝ, E) G) = -(x : _))
    (H : a) (hH : ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G, ⁅(H : GroupLieAlgebra 𝓘(ℝ, E) G), X⁆ = 0 ↔ X ∈ a)
    (X : GroupLieAlgebra 𝓘(ℝ, E) G) (hX : mulAutDifferential θ hs hi X = -X) :
    ∃ u : cartanFixedSubgroup θ, u ∈ connectedComponent (1 : cartanFixedSubgroup θ) ∧
      LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (u : G) X ∈ a := by
  let I := 𝓘(ℝ, E)
  let M := Matrix (Fin n) (Fin n) ℝ
  let J := 𝓘(ℝ, M)
  let V := GroupLieAlgebra I G
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let : FiniteDimensional ℝ V := inferInstanceAs (FiniteDimensional ℝ E)
  let : Finite ρ.ker := by rw [ρ.ker_eq_bot_iff.mpr hρi]; infer_instance
  let ϑ := mulAutDifferential θ hs hi
  let e := LieGroups.unitsLieAlgebraEquiv (A := M)
  let d := e.toLieHom.comp (LieGroups.homLieHom ρ hρ)
  have hdi : Function.Injective (LieGroups.homLieDifferential (I := I) (J := J) ρ) :=
    injective_mfderiv_of_finite_ker (I := I) (J := J) ρ hρ
  have hd : Function.Injective d := e.injective.comp hdi
  let B : LinearMap.BilinForm ℝ V :=
    LinearMap.mk₂ ℝ (fun X Y ↦ (d X * d Y).trace)
      (fun x y z ↦ by rw [map_add, add_mul, Matrix.trace_add])
      (fun r x y ↦ by rw [map_smul, Matrix.smul_mul, Matrix.trace_smul])
      (fun x y z ↦ by rw [map_add, mul_add, Matrix.trace_add])
      (fun r x y ↦ by rw [map_smul, Matrix.mul_smul, Matrix.trace_smul])
  have hB (X Z Y : V) : B X ⁅Z, Y⁆ = -B ⁅X, Y⁆ Z := by
    change (d X * d ⁅Z, Y⁆).trace = -(d ⁅X, Y⁆ * d Z).trace
    have hc (U V W : Matrix (Fin n) (Fin n) ℝ) :
        (U * (V * W - W * V)).trace = -((U * W - W * U) * V).trace := by
      rw [mul_sub, sub_mul, Matrix.trace_sub, Matrix.trace_sub,
        ← mul_assoc U V W, Matrix.trace_mul_cycle U V W, ← mul_assoc U W V]
      ring
    rw [d.map_lie, d.map_lie]
    exact hc (d X) (d Z) (d Y)
  have hdef (Z : V) (hZ : ϑ Z = Z) (hz : B Z Z = 0) : Z = 0 := by
    have h := matrixLieDifferential_neg_transpose θ hs ρ hρ hρθ Z
    change d (ϑ Z) = -(d Z)ᵀ at h
    rw [hZ] at h
    have ht : (d Z)ᵀ = -d Z := (neg_eq_iff_eq_neg.mp h.symm)
    have hh : (d Z * (d Z)ᵀ).trace = 0 := by
      change (d Z * d Z).trace = 0 at hz
      rw [ht, mul_neg, Matrix.trace_neg, hz, neg_zero]
    have hsum : (∑ i, ∑ j, d Z i j * d Z i j) = 0 := hh
    apply hd
    rw [map_zero]
    ext i j
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (d Z i j))).mp hsum i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_self_nonneg (d Z i j))).mp hrow j (Finset.mem_univ j))
  let K := cartanFixedSubgroup θ
  let K₀ := Subgroup.connectedComponentOfOne K
  let C := K₀.map K.subtype
  have hC : IsCompact (C : Set G) := isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hcomm (g : G) (hg : g ∈ K) (X : V) :
      ϑ (LieGroups.lieAdjoint (I := I) g X) = LieGroups.lieAdjoint (I := I) g (ϑ X) := by
    change LieGroups.homLieDifferential (I := I) (J := I) θ.toMonoidHom
      (LieGroups.lieAdjoint (I := I) g X) = _
    rw [LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs g X]
    change LieGroups.lieAdjoint (I := I) (θ g) (ϑ X) = _
    rw [(mem_cartanFixedSubgroup θ g).mp hg]
  have hCexp (Z : V) (hZ : ϑ Z = Z) (t : ℝ) : lieGroupExp (I := I) (t • Z) ∈ C := by
    let p (s : ℝ) : G := lieGroupExp (I := I) (s • Z)
    have hpK (s : ℝ) : p s ∈ K := by
      apply (mem_cartanFixedSubgroup θ (p s)).mpr
      have h := lieGroupExp_naturality θ.toMonoidHom hs (s • Z)
      change θ (p s) = lieGroupExp (I := I) (ϑ (s • Z)) at h
      rw [map_smul, hZ] at h
      exact h
    let q (s : ℝ) : K := ⟨p s, hpK s⟩
    have hq : Continuous q := (contMDiff_lieGroupExp_smul (I := I) Z).continuous.subtype_mk _
    have hq₀ : q 0 = 1 := Subtype.ext (by simp [q, p, lieGroupExp_zero])
    refine ⟨q t, ?_, rfl⟩
    change q t ∈ connectedComponent (1 : K)
    have ht : t ∈ connectedComponent (0 : ℝ) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ _
    simpa only [hq₀] using hq.mapsTo_connectedComponent 0 ht
  obtain ⟨g, hg, hcent⟩ := exists_lieAdjoint_lie_eq_zero_of_cartan_involution
    ρ hρ hdi ϑ B hB hdef C hC hCexp
    (fun g hg ↦ hcomm g (by obtain ⟨u, _, rfl⟩ := hg; exact u.property))
    (H : V) X (ha H) hX
  obtain ⟨u, hu, rfl⟩ := hg
  exact ⟨u, hu, (hH _).mp hcent⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- For a faithful inverse-transpose realization, every component of the
compact fixed subgroup contains an element preserving the split Cartan
under the adjoint action. The Cartan is abelian and is the centralizer
of the specified regular element.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_compactIdentity_mul_lieAdjoint_preserves_cartan
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (θ : MulAut G) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    {n : ℕ} (ρ : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    (hρθ : ∀ g, (ρ (θ g) : Matrix (Fin n) (Fin n) ℝ) =
      (↑((ρ g)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (ha : ∀ x : a, mulAutDifferential θ hs hi (x : GroupLieAlgebra 𝓘(ℝ, E) G) = -(x : _))
    (hab : ∀ x y : a, ⁅(x : GroupLieAlgebra 𝓘(ℝ, E) G), (y : GroupLieAlgebra 𝓘(ℝ, E) G)⁆ = 0)
    (H : a) (hH : ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G, ⁅(H : GroupLieAlgebra 𝓘(ℝ, E) G), X⁆ = 0 ↔ X ∈ a)
    (k : cartanFixedSubgroup θ) :
    ∃ u : cartanFixedSubgroup θ, u ∈ connectedComponent (1 : cartanFixedSubgroup θ) ∧
      let A := LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) ((u : G) * (k : G))
      (∀ X ∈ a, A X ∈ a) ∧ (∀ X ∈ a, A.symm X ∈ a) := by
  let I := 𝓘(ℝ, E)
  let V := GroupLieAlgebra I G
  let : FiniteDimensional ℝ V := inferInstanceAs (FiniteDimensional ℝ E)
  let ϑ := mulAutDifferential θ hs hi
  let X := LieGroups.lieAdjoint (I := I) (k : G) (H : V)
  have hX : ϑ X = -X := by
    change LieGroups.homLieDifferential (I := I) (J := I) θ.toMonoidHom
      (LieGroups.lieAdjoint (I := I) (k : G) (H : V)) = _
    rw [LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs (k : G) (H : V)]
    change LieGroups.lieAdjoint (I := I) (θ k) (ϑ H) = _
    rw [(mem_cartanFixedSubgroup θ (k : G)).mp k.property, ha H, map_neg]
  obtain ⟨u, hu, hmem⟩ := exists_compactIdentity_lieAdjoint_mem_of_splitCartan
    θ hs hi ρ hρ hρi hρθ a ha H hH X hX
  refine ⟨u, hu, ?_⟩
  let A := LieGroups.lieAdjointEquiv (I := I) ((u : G) * (k : G))
  have hAH : A (H : V) ∈ a := by
    change LieGroups.lieAdjoint (I := I) ((u : G) * (k : G)) (H : V) ∈ a
    rwa [LieGroups.lieAdjoint_mul, ContinuousLinearMap.comp_apply]
  have hb (Y : V) (hY : Y ∈ a) : A.symm Y ∈ a := by
    apply (hH _).mp
    apply A.injective
    change A ⁅(H : V), A.symm Y⁆ = A (0 : V)
    rw [LieEquiv.map_lie, A.apply_symm_apply, map_zero]
    exact hab ⟨_, hAH⟩ ⟨_, hY⟩
  have hmap : a.toSubmodule.map A.symm.toLinearMap = a.toSubmodule :=
    Submodule.eq_of_le_of_finrank_le
      (by rintro _ ⟨Y, hY, rfl⟩; exact hb Y hY)
      (LinearEquiv.finrank_map_eq A.symm.toLinearEquiv a.toSubmodule).ge
  refine ⟨fun Y hY ↦ ?_, hb⟩
  have hy : Y ∈ a.toSubmodule.map A.symm.toLinearMap := hmap.symm ▸ hY
  obtain ⟨Z, hZ, he⟩ := hy
  have he' : A.symm Z = Y := he
  rw [← he', A.apply_symm_apply]
  exact hZ

set_option backward.isDefEq.respectTransparency false in
/-- If every component meets the compact subgroup, every compact component
meets the normalizer, and the normalizer quotient is generated by classes
of elements in the identity component, then every ambient component
meets the compact Cartan intersection.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_compactCartan_mem_connectedComponent_of_normalizer_generators
    {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K T : Subgroup G)
    (hK : ∀ x : G, ∃ k : K, (k : G) ∈ connectedComponent x)
    (hN : ∀ k : K, ∃ u ∈ Subgroup.connectedComponentOfOne G,
      u * (k : G) ∈ K ⊓ Subgroup.normalizer (T : Set G))
    (r : ι → ↥(K ⊓ Subgroup.normalizer (T : Set G)))
    (hr : ∀ i, (r i : G) ∈ Subgroup.connectedComponentOfOne G)
    (hgen : let N := K ⊓ Subgroup.normalizer (T : Set G)
      let : (T.subgroupOf N).Normal := Subgroup.normal_subgroupOf_of_le_normalizer inf_le_right
      Subgroup.closure (Set.range fun i ↦ (QuotientGroup.mk (r i) : N ⧸ T.subgroupOf N)) = ⊤) :
    ∀ x : G, ∃ m : ↥(K ⊓ T), (m : G) ∈ connectedComponent x := by
  let N := K ⊓ Subgroup.normalizer (T : Set G)
  let : (T.subgroupOf N).Normal := Subgroup.normal_subgroupOf_of_le_normalizer inf_le_right
  let G₀ := Subgroup.connectedComponentOfOne G
  let U := G₀.comap N.subtype
  let q := QuotientGroup.mk' (T.subgroupOf N)
  have hU : U.map q = ⊤ := by
    apply top_unique
    change Subgroup.closure (Set.range fun i ↦ q (r i)) = ⊤ at hgen
    rw [← hgen]
    exact (Subgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact ⟨r i, hr i, rfl⟩)
  intro x
  obtain ⟨k, hk⟩ := hK x
  obtain ⟨u, hu, hn⟩ := hN k
  let n : N := ⟨u * (k : G), hn⟩
  obtain ⟨d, hd, hdn⟩ : q n ∈ U.map q := hU.symm ▸ Subgroup.mem_top (q n)
  obtain ⟨z, hz, he⟩ := (QuotientGroup.mk'_eq_mk' (T.subgroupOf N)).mp hdn
  let m : ↥(K ⊓ T) := ⟨z, z.property.1, hz⟩
  have he' : (d : G) * (m : G) = u * (k : G) := congrArg Subtype.val he
  have hm : ((d : G)⁻¹ * u) * (k : G) = (m : G) := by
    rw [mul_assoc, ← he', inv_mul_cancel_left]
  have hdu : (d : G)⁻¹ * u ∈ G₀ := G₀.mul_mem (G₀.inv_mem hd) hu
  have hmul : Continuous (fun y : G ↦ y * (k : G)) := continuous_id.mul_const _
  have h := hmul.mapsTo_connectedComponent (1 : G) hdu
  refine ⟨m, ?_⟩
  rw [connectedComponent_eq hk, ← hm]
  simpa only [one_mul] using h

/-- The identity component is a normal subgroup, since conjugation is
continuous and fixes the identity. -/
theorem connectedComponentOfOne_normal
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    (Subgroup.connectedComponentOfOne G).Normal := by
  constructor
  intro x hx g
  have hg : Continuous (fun y : G ↦ g * y * g⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have h := hg.mapsTo_connectedComponent (1 : G) hx
  change g * x * g⁻¹ ∈ connectedComponent (1 : G)
  simpa only [mul_one, mul_inv_cancel] using h

set_option backward.isDefEq.respectTransparency false in
/-- A subgroup meeting every connected component surjects onto the
quotient by the identity component. -/
theorem surjective_componentQuotient_of_meets_components
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : Subgroup G) (hM : ∀ x : G, ∃ m : M, (m : G) ∈ connectedComponent x) :
    let G₀ := Subgroup.connectedComponentOfOne G
    let : G₀.Normal := connectedComponentOfOne_normal G
    Function.Surjective ((QuotientGroup.mk' G₀).comp M.subtype) := by
  dsimp only
  intro y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨m, hm⟩ := hM x
  refine ⟨m, ?_⟩
  symm
  apply QuotientGroup.eq.mpr
  have hc : Continuous (fun z : G ↦ x⁻¹ * z) := continuous_const.mul continuous_id
  have h := hc.mapsTo_connectedComponent x hm
  change x⁻¹ * (m : G) ∈ connectedComponent (1 : G)
  simpa only [inv_mul_cancel] using h

/-- If a subgroup of the inducing subgroup meets every connected component,
every group element is a product of an inducing-subgroup element and an
element of the identity component.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_mul_identityComponent_of_meets_components
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (B M : Subgroup G) (hMB : M ≤ B)
    (hM : ∀ x : G, ∃ m : M, (m : G) ∈ connectedComponent x) :
    ∀ g : G, ∃ b : B, ∃ s : Subgroup.connectedComponentOfOne G, (b : G) * (s : G) = g := by
  let G₀ := Subgroup.connectedComponentOfOne G
  let : G₀.Normal := connectedComponentOfOne_normal G
  let q := QuotientGroup.mk' G₀
  have hq := surjective_componentQuotient_of_meets_components M hM
  intro g
  obtain ⟨m, hm⟩ := hq (q g)
  have hm' : q (m : G) = q g := hm
  have hs : (m : G)⁻¹ * g ∈ G₀ := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q ((m : G)⁻¹ * g) = 1
    rw [map_mul, map_inv, hm', inv_mul_cancel]
  exact ⟨⟨m, hMB m.property⟩, ⟨(m : G)⁻¹ * g, hs⟩, mul_inv_cancel_left (m : G) g⟩

/-- If a subgroup meets every component of a locally path-connected group,
its inverse image under a covering homomorphism meets every component of
the covering group. In particular every element of the cover is a product
of an element of the identity component and an element of that inverse image.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_identityComponent_mul_preimage_of_coveringMap
    {K E : Type*} [Group K] [Group E] [TopologicalSpace K] [TopologicalSpace E]
    [IsTopologicalGroup K] [LocallyPathConnectedSpace K]
    (p : E →* K) (hp : IsCoveringMap (p : E → K))
    (M : Subgroup K) (hM : ∀ x : K, ∃ m : M, (m : K) ∈ connectedComponent x) (x : E) :
    ∃ u ∈ connectedComponent (1 : E), ∃ m : M.comap p, x = u * (m : E) := by
  obtain ⟨m, hm⟩ := hM (p x)
  have hx : p x ∈ connectedComponent (m : K) := by
    rw [← connectedComponent_eq hm]
    exact mem_connectedComponent
  have hmul : Continuous (fun y : K ↦ y * (m : K)⁻¹) := continuous_id.mul_const _
  have hdiff : p x * (m : K)⁻¹ ∈ pathComponent (1 : K) := by
    rw [pathComponent_eq_connectedComponent]
    simpa only [mul_inv_cancel] using hmul.mapsTo_connectedComponent (m : K) hx
  obtain ⟨γ⟩ := hdiff
  obtain ⟨Γ, hΓ, hΓ₀⟩ := hp.exists_path_lifts γ.toContinuousMap (1 : E)
    (γ.source.trans (p.map_one.symm))
  have hΓ₁ : p (Γ 1) = p x * (m : K)⁻¹ :=
    (congrFun hΓ 1).trans γ.target
  have hu : Γ 1 ∈ connectedComponent (1 : E) := by
    have h := Γ.continuous.mapsTo_connectedComponent (0 : unitInterval)
      (show (1 : unitInterval) ∈ connectedComponent (0 : unitInterval) by
        rw [PreconnectedSpace.connectedComponent_eq_univ]
        exact Set.mem_univ _)
    rwa [hΓ₀] at h
  have hproj : p ((Γ 1)⁻¹ * x) = m := by
    rw [map_mul, map_inv, hΓ₁, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨Γ 1, hu, ⟨(Γ 1)⁻¹ * x, ?_⟩, ?_⟩
  · change p ((Γ 1)⁻¹ * x) ∈ M
    rw [hproj]
    exact m.property
  · exact (mul_inv_cancel_left _ _).symm

end Langlands.RealCoveringGroups
