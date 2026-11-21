import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveringSubgroupDifferential
import Mathlib.Algebra.Lie.Weights.Killing

/-!
# Split Cartan subalgebras under the actual covering differential

The inverse image of the original split Cartan under a real Lie algebra
isomorphism is a split Cartan. Restriction identifies the original roots
and their actual root spaces, preserving their values at corresponding
Cartan elements. The existing indexed sums of positive root spaces,
and their sums with the Cartan, therefore agree under inverse image.

For a smooth covering, the actual inverse-image subgroup has the original
subspace topology and the Lie charts pulled back from the base subgroup.
Its actual inclusion differential has the Cartan-plus-positive image
prescribed by the same original base Cartan and element.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {Lhat L : Type*} [LieRing Lhat] [LieAlgebra ℝ Lhat]
  [LieRing L] [LieAlgebra ℝ L]

private theorem map_comap_of_lieEquiv (r : Lhat ≃ₗ⁅ℝ⁆ L) (a : LieSubalgebra ℝ L) :
    (a.comap r.toLieHom).map r.toLieHom = a := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨r.symm x, ?_, r.apply_symm_apply x⟩
    change r (r.symm x) ∈ a
    simpa only [r.apply_symm_apply] using hx

set_option backward.isDefEq.respectTransparency false in
/-- The actual inverse image of a Cartan under a Lie isomorphism is a Cartan. -/
theorem isCartanSubalgebra_comap_lieEquiv
    (r : Lhat ≃ₗ⁅ℝ⁆ L) (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] :
    (a.comap r.toLieHom).IsCartanSubalgebra := by
  let b := a.comap r.toLieHom
  let e : b ≃ₗ⁅ℝ⁆ a := r.ofSubalgebras b a (map_comap_of_lieEquiv r a)
  have hn : LieRing.IsNilpotent b := e.injective.lieAlgebra_isNilpotent
  refine ⟨hn, le_antisymm ?_ b.le_normalizer⟩
  intro x hx
  have hrx : r x ∈ a.normalizer := by
    apply (a.mem_normalizer_iff _).mpr
    intro y hy
    have hyb : r.symm y ∈ b := by
      change r (r.symm y) ∈ a
      simpa only [r.apply_symm_apply] using hy
    have hb := (b.mem_normalizer_iff x).mp hx (r.symm y) hyb
    change r ⁅x, r.symm y⁆ ∈ a at hb
    rw [r.map_lie, r.apply_symm_apply] at hb
    exact hb
  rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hrx

attribute [local instance] isCartanSubalgebra_comap_lieEquiv

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint action of the actual inverse-image Cartan is triangularizable
over the reals when the original Cartan is split and the Killing form is nondegenerate. -/
theorem isTriangularizable_comap_lieEquiv
    [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (r : Lhat ≃ₗ⁅ℝ⁆ L) (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a L] :
    IsTriangularizable ℝ (a.comap r.toLieHom) Lhat := by
  let b := a.comap r.toLieHom
  let e : b ≃ₗ⁅ℝ⁆ a := r.ofSubalgebras b a (map_comap_of_lieEquiv r a)
  have hspan : (⨆ α : Weight ℝ a L, (rootSpace a (α : a → ℝ)).toSubmodule) = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top']
    rfl
  refine ⟨fun X ↦ ?_⟩
  let Q := ⨆ t : ℝ, (LieModule.toEnd ℝ b Lhat X).maxGenEigenspace t
  have hsource : (⊤ : Submodule ℝ L) ≤ Q.map r.toLinearMap := by
    rw [← hspan]
    refine iSup_le fun α ↦ ?_
    intro y hy
    refine ⟨r.symm y, ?_, r.apply_symm_apply y⟩
    have heigen : LieModule.toEnd ℝ b Lhat X (r.symm y) = α (e X) • r.symm y := by
      apply r.injective
      change r ⁅(X : Lhat), r.symm y⁆ = r (α (e X) • r.symm y)
      rw [r.map_lie, map_smul, r.apply_symm_apply]
      exact IsKilling.lie_eq_smul_of_mem_rootSpace hy (e X)
    exact (le_iSup (fun t : ℝ ↦ (LieModule.toEnd ℝ b Lhat X).maxGenEigenspace t)
      (α (e X))) (Module.End.eigenspace_le_maxGenEigenspace
        ((Module.End.mem_eigenspace_iff).mpr heigen))
  apply top_unique
  intro z _
  obtain ⟨w, hw, hweq⟩ := hsource (show r z ∈ (⊤ : Submodule ℝ L) from trivial)
  exact r.injective hweq ▸ hw

section Roots

variable [FiniteDimensional ℝ Lhat] [FiniteDimensional ℝ L]
  [IsKilling ℝ Lhat] [IsKilling ℝ L]

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a real Lie isomorphism identifies the existing root spaces
for the two prescribed split Cartan subalgebras. -/
theorem mem_rootSpace_of_lieEquiv_restrict_iff
    (r : Lhat ≃ₗ⁅ℝ⁆ L) (b : LieSubalgebra ℝ Lhat) (a : LieSubalgebra ℝ L)
    [b.IsCartanSubalgebra] [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ b Lhat] [IsTriangularizable ℝ a L]
    (e : b ≃ₗ⁅ℝ⁆ a) (he : ∀ X : b, r (X : Lhat) = (e X : L))
    (α : a → ℝ) (x : Lhat) :
    r x ∈ rootSpace a α ↔ x ∈ rootSpace b (fun X ↦ α (e X)) := by
  constructor
  · intro hx
    apply weightSpace_le_genWeightSpace Lhat _
    apply (mem_weightSpace _ _).mpr
    intro X
    apply r.injective
    change r ⁅(X : Lhat), x⁆ = r (α (e X) • x)
    rw [r.map_lie, map_smul, he X]
    exact IsKilling.lie_eq_smul_of_mem_rootSpace hx (e X)
  · intro hx
    apply weightSpace_le_genWeightSpace L _
    apply (mem_weightSpace _ _).mpr
    intro Y
    obtain ⟨X, rfl⟩ := e.surjective Y
    change ⁅(e X : L), r x⁆ = α (e X) • r x
    have hlie : ⁅(X : Lhat), x⁆ = α (e X) • x :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hx X
    rw [← he X, ← r.map_lie, hlie, map_smul]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_root_of_lieEquiv_restrict
    (r : Lhat ≃ₗ⁅ℝ⁆ L) (b : LieSubalgebra ℝ Lhat) (a : LieSubalgebra ℝ L)
    [b.IsCartanSubalgebra] [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ b Lhat] [IsTriangularizable ℝ a L]
    (e : b ≃ₗ⁅ℝ⁆ a) (he : ∀ X : b, r (X : Lhat) = (e X : L))
    (α : a.root) : ∃ β : b.root, ∀ X : b, β.1 X = α.1 (e X) := by
  classical
  obtain ⟨x, hx, hxne⟩ := α.1.exists_ne_zero
  have hpre : r.symm x ∈ rootSpace b (fun X ↦ α.1 (e X)) :=
    (mem_rootSpace_of_lieEquiv_restrict_iff r b a e he _ _).mp
      (by simpa only [r.apply_symm_apply] using hx)
  have hne : r.symm x ≠ 0 := fun h ↦ hxne
    (r.symm.injective (h.trans r.symm.map_zero.symm))
  let w : Weight ℝ b Lhat := ⟨fun X ↦ α.1 (e X), fun h ↦ hne (by
    have hpre' : r.symm x ∈ genWeightSpace Lhat (fun X ↦ α.1 (e X)) := hpre
    rw [h] at hpre'
    exact hpre')⟩
  have hw : w.IsNonZero := by
    intro h
    apply a.isNonZero_coe_root α
    funext Y
    obtain ⟨X, rfl⟩ := e.surjective Y
    exact congrFun h X
  exact ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩, fun X ↦ rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A real Lie isomorphism restricting to the prescribed Cartan isomorphism
gives a root bijection preserving all Cartan values and actual root spaces. -/
theorem exists_rootEquiv_of_lieEquiv_restrict
    (r : Lhat ≃ₗ⁅ℝ⁆ L) (b : LieSubalgebra ℝ Lhat) (a : LieSubalgebra ℝ L)
    [b.IsCartanSubalgebra] [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ b Lhat] [IsTriangularizable ℝ a L]
    (e : b ≃ₗ⁅ℝ⁆ a) (he : ∀ X : b, r (X : Lhat) = (e X : L)) :
    ∃ F : a.root ≃ b.root,
      (∀ α : a.root, ∀ X : b, (F α).1 X = α.1 (e X)) ∧
      ∀ α : a.root, ∀ x : Lhat,
        r x ∈ rootSpace a (α.1 : a → ℝ) ↔ x ∈ rootSpace b ((F α).1 : b → ℝ) := by
  classical
  choose f hf using exists_root_of_lieEquiv_restrict r b a e he
  have hinj : Function.Injective f := by
    intro α β h
    apply Subtype.ext
    apply Weight.ext
    intro Y
    obtain ⟨X, rfl⟩ := e.surjective Y
    change α.1 (e X) = β.1 (e X)
    rw [← hf α X, h, hf β X]
  have heinv (Y : a) : r.symm (Y : L) = (e.symm Y : Lhat) := by
    apply r.injective
    change r (r.symm (Y : L)) = r (e.symm Y : Lhat)
    rw [r.apply_symm_apply, he, e.apply_symm_apply]
  have hsurj : Function.Surjective f := by
    intro β
    obtain ⟨α, hα⟩ := exists_root_of_lieEquiv_restrict r.symm a b e.symm heinv β
    refine ⟨α, Subtype.ext (Weight.ext fun X ↦ ?_)⟩
    rw [hf, hα, e.symm_apply_apply]
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf, ?_⟩
  intro α x
  change r x ∈ rootSpace a (α.1 : a → ℝ) ↔ x ∈ rootSpace b ((f α).1 : b → ℝ)
  have hfun : (fun X : b ↦ α.1 (e X)) = ((f α).1 : b → ℝ) :=
    funext fun X ↦ (hf α X).symm
  simpa only [hfun] using mem_rootSpace_of_lieEquiv_restrict_iff r b a e he α.1 x

end Roots

attribute [local instance] isTriangularizable_comap_lieEquiv

section Pullback

variable [FiniteDimensional ℝ Lhat] [FiniteDimensional ℝ L] [IsKilling ℝ L]

set_option backward.isDefEq.respectTransparency false in
/-- The roots of the original split Cartan correspond to the roots of its
actual inverse image, with the values given by restriction of the same isomorphism. -/
theorem exists_rootEquiv_comap_lieEquiv
    (r : Lhat ≃ₗ⁅ℝ⁆ L) (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a L] :
    ∃ F : a.root ≃ (a.comap r.toLieHom).root,
      (∀ α : a.root, ∀ X : a.comap r.toLieHom,
        (F α).1 X = α.1 ⟨r (X : Lhat), X.property⟩) ∧
      ∀ α : a.root, ∀ x : Lhat, r x ∈ rootSpace a (α.1 : a → ℝ) ↔
        x ∈ rootSpace (a.comap r.toLieHom) ((F α).1 : a.comap r.toLieHom → ℝ) := by
  let : IsKilling ℝ Lhat := r.symm.isKilling
  let b := a.comap r.toLieHom
  let e : b ≃ₗ⁅ℝ⁆ a := r.ofSubalgebras b a (map_comap_of_lieEquiv r a)
  exact exists_rootEquiv_of_lieEquiv_restrict r b a e (fun X ↦ rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Nonvanishing of every original root at the prescribed element implies
nonvanishing of every inverse-image root at its corresponding element. -/
theorem regular_comap_lieEquiv
    (r : Lhat ≃ₗ⁅ℝ⁆ L) (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a L] (H : a) (Hhat : a.comap r.toLieHom)
    (hH : r (Hhat : Lhat) = (H : L)) (hreg : ∀ α : a.root, α.1 H ≠ 0) :
    ∀ β : (a.comap r.toLieHom).root, β.1 Hhat ≠ 0 := by
  obtain ⟨F, hval, _⟩ := exists_rootEquiv_comap_lieEquiv r a
  have hH' : (⟨r (Hhat : Lhat), Hhat.property⟩ : a) = H := Subtype.ext hH
  intro β
  obtain ⟨α, rfl⟩ := F.surjective β
  rw [hval, hH']
  exact hreg α

set_option backward.isDefEq.respectTransparency false in
/-- At any prescribed Cartan element, the original positive root sum pulls
back to the positive root sum of the actual inverse-image Cartan. -/
theorem positive_root_sum_comap_lieEquiv
    (r : Lhat ≃ₗ⁅ℝ⁆ L) (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a L] (H : a) (Hhat : a.comap r.toLieHom)
    (hH : r (Hhat : Lhat) = (H : L)) :
    (⨆ β : {β : (a.comap r.toLieHom).root // 0 < β.1 Hhat},
      (rootSpace (a.comap r.toLieHom) (β.1.1 : a.comap r.toLieHom → ℝ)).toSubmodule) =
    (⨆ α : {α : a.root // 0 < α.1 H},
      (rootSpace a (α.1.1 : a → ℝ)).toSubmodule).comap r.toLinearMap := by
  classical
  let b := a.comap r.toLieHom
  obtain ⟨F, hval, hroot⟩ := exists_rootEquiv_comap_lieEquiv r a
  have hH' : (⟨r (Hhat : Lhat), Hhat.property⟩ : a) = H := Subtype.ext hH
  have hvalue (α : a.root) : (F α).1 Hhat = α.1 H := by rw [hval, hH']
  have hspace (α : a.root) : (rootSpace a (α.1 : a → ℝ)).toSubmodule.comap
      r.toLinearMap = (rootSpace b ((F α).1 : b → ℝ)).toSubmodule := by
    ext x
    exact hroot α x
  have hiSup : (⨆ α : {α : a.root // 0 < α.1 H},
      (rootSpace a (α.1.1 : a → ℝ)).toSubmodule).comap r.toLinearMap =
      ⨆ α : {α : a.root // 0 < α.1 H},
        (rootSpace a (α.1.1 : a → ℝ)).toSubmodule.comap r.toLinearMap :=
    (Submodule.orderIsoMapComap r.toLinearEquiv).symm.map_iSup _
  rw [hiSup]
  simp_rw [hspace]
  apply le_antisymm
  · refine iSup_le fun β ↦ ?_
    obtain ⟨α, hα⟩ := F.surjective β.1
    have hpos : 0 < α.1 H := by rw [← hvalue, hα]; exact β.property
    rw [← hα]
    exact le_iSup (fun α : {α : a.root // 0 < α.1 H} ↦
      (rootSpace b ((F α.1).1 : b → ℝ)).toSubmodule) ⟨α, hpos⟩
  · refine iSup_le fun α ↦ ?_
    have hpos : 0 < (F α.1).1 Hhat := by rw [hvalue]; exact α.property
    exact le_iSup (fun β : {β : b.root // 0 < β.1 Hhat} ↦
      (rootSpace b (β.1.1 : b → ℝ)).toSubmodule) ⟨F α.1, hpos⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original Cartan-plus-positive subspace pulls back to the corresponding
subspace of the actual inverse-image Cartan at the corresponding element. -/
theorem cartan_sup_positive_root_sum_comap_lieEquiv
    (r : Lhat ≃ₗ⁅ℝ⁆ L) (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a L] (H : a) (Hhat : a.comap r.toLieHom)
    (hH : r (Hhat : Lhat) = (H : L)) :
    (a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
      (rootSpace a (α.1.1 : a → ℝ)).toSubmodule)).comap r.toLinearMap =
    (a.comap r.toLieHom).toSubmodule ⊔
      (⨆ β : {β : (a.comap r.toLieHom).root // 0 < β.1 Hhat},
        (rootSpace (a.comap r.toLieHom) (β.1.1 : a.comap r.toLieHom → ℝ)).toSubmodule) := by
  have hsup : (a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
      (rootSpace a (α.1.1 : a → ℝ)).toSubmodule)).comap r.toLinearMap =
      a.toSubmodule.comap r.toLinearMap ⊔
        (⨆ α : {α : a.root // 0 < α.1 H},
          (rootSpace a (α.1.1 : a → ℝ)).toSubmodule).comap r.toLinearMap :=
    (Submodule.orderIsoMapComap r.toLinearEquiv).symm.map_sup _ _
  rw [hsup, ← positive_root_sum_comap_lieEquiv r a H Hhat hH]
  rfl

end Pullback

open scoped ContDiff Manifold

local instance splitCartanPullbackRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance splitCartanPullbackFiniteLie
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := by
  change FiniteDimensional ℝ E
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The original inverse-image subgroup has smooth inclusion whose actual
differential image is its Cartan plus its own positive root sum.

Blueprint: unitary_shimura.infinitesimal_character -/
theorem coveringPreimage_differential_range_eq_cartan_sup_positive_roots
    {EG EE ES G E : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [FiniteDimensional ℝ EE]
    [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
    [Group G] [TopologicalSpace G] [ChartedSpace EG G]
    [LieGroup 𝓘(ℝ, EG) ∞ G] [T2Space G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E] [T2Space E]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (p : E →* G) (hp : IsCoveringMap (p : E → G))
    (hpd : IsLocalDiffeomorph 𝓘(ℝ, EE) 𝓘(ℝ, EG) ∞ p)
    (r : GroupLieAlgebra 𝓘(ℝ, EE) E ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (hr : ∀ X, r X = LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG)) p X)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (H : a) (Hhat : a.comap r.toLieHom)
    (hH : r (Hhat : GroupLieAlgebra 𝓘(ℝ, EE) E) = (H : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (S : Subgroup G) [ChartedSpace ES S] [LieGroup 𝓘(ℝ, ES) ∞ S]
    (hi : ContMDiff 𝓘(ℝ, ES) 𝓘(ℝ, EG) ∞ (S.subtype : S → G))
    (hS : (LieGroups.homLieDifferential (I := 𝓘(ℝ, ES)) (J := 𝓘(ℝ, EG))
      S.subtype).toLinearMap.range = a.toSubmodule ⊔
        (⨆ α : {α : a.root // 0 < α.1 H},
          (rootSpace a (α.1.1 : a → ℝ)).toSubmodule)) :
    let q := p.subgroupComap S
    let hq : IsCoveringMap (q : S.comap p → S) := hp.restrictPreimage (S : Set G)
    let charts := localHomeomorphPullbackChartedSpace (V := ES) hq.isLocalHomeomorph
    let := charts
    let lie := localHomeomorphPullback_lieGroup (V := ES) q hq.isLocalHomeomorph
    let := lie
    ContMDiff 𝓘(ℝ, ES) 𝓘(ℝ, EE) ∞ ((S.comap p).subtype : S.comap p → E) ∧
      (LieGroups.homLieDifferential (I := 𝓘(ℝ, ES)) (J := 𝓘(ℝ, EE))
        (S.comap p).subtype).toLinearMap.range = (a.comap r.toLieHom).toSubmodule ⊔
          (⨆ β : {β : (a.comap r.toLieHom).root // 0 < β.1 Hhat},
            (rootSpace (a.comap r.toLieHom)
              (β.1.1 : a.comap r.toLieHom → ℝ)).toSubmodule) := by
  have hlinear : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EE))
      (J := 𝓘(ℝ, EG)) p).toLinearMap = r.toLinearMap := by
    ext X
    exact (hr X).symm
  obtain ⟨hsub, hrange⟩ :=
    coveringPreimage_subtype_smooth_and_differential_range p hp hpd S hi
  refine ⟨hsub, ?_⟩
  rw [hrange, hS, hlinear]
  exact cartan_sup_positive_root_sum_comap_lieEquiv r a H Hhat hH


end Langlands.RealCoveringGroups
