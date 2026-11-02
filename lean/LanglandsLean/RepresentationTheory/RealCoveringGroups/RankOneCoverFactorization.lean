import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Factorization through actual rank-one double covers

The cover is always Ma's existing `AlgebraicDoubleCover`, and every map is
an existing `MonoidHom` between the original groups. Algebraic descent uses
its two-element kernel; continuous descent uses the actual quotient-map
property; smooth descent is proved using local inverses under an explicit
`IsLocalDiffeomorph` hypothesis. That hypothesis is not inferred from the
current smooth-cover predicate.

The metaplectic definition uses the existing matrix
`Matrix.SpecialLinearGroup (Fin 2) ℝ` and literal absence of a smooth factor.
The supplied normalized integrated maps and differential comparisons are
the surrounding rank-one context. Kernel and square criteria are theorems,
not substitute definitions. Neither rank-one integration nor the source
rotation period is constructed here.

## Knowledge base

The home cluster is `unitary_shimura.rank_one_cover_factorization` and
`unitary_shimura.metaplectic_roots`, in `RepresentationTheory.RealCoveringGroups`.
-/

noncomputable section

open scoped Manifold ContDiff
open Filter

namespace Langlands.RealCoveringGroups

variable {S U G E : Type*} [Group S] [Group U] [Group G] [Group E]

/-- A homomorphism factors through the given central double cover if and only
if it sends the original distinguished kernel element to the identity.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem doubleCover_factors_iff (q : RealCoveringGroup.AlgebraicDoubleCover S U)
    (Φ : U →* E) : (∃ Ψ : S →* E, Ψ.comp q.proj = Φ) ↔ Φ q.z = 1 := by
  constructor
  · rintro ⟨Ψ, hΨ⟩
    have h := congrArg (fun f : U →* E ↦ f q.z) hΨ
    simpa only [MonoidHom.comp_apply, q.proj_z, map_one] using h.symm
  · intro hz
    have hk : q.proj.ker ≤ Φ.ker := by
      intro x hx
      change Φ x = 1
      rcases (q.kernel_iff x).mp hx with rfl | rfl
      · exact map_one Φ
      · exact hz
    let Ψ := q.proj.liftOfSurjective q.surjective ⟨Φ, hk⟩
    refine ⟨Ψ, ?_⟩
    exact congrArg Subtype.val
      ((q.proj.liftOfSurjective q.surjective).symm_apply_apply ⟨Φ, hk⟩)

/-- For an actual covering projection and continuous homomorphism,
the algebraic factor is continuous by the quotient-map property.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem doubleCover_continuous_factors_iff
    [TopologicalSpace S] [TopologicalSpace U] [TopologicalSpace E]
    (q : RealCoveringGroup.AlgebraicDoubleCover S U)
    (hq : IsCoveringMap (q.proj : U → S))
    (Φ : U →* E) (hΦ : Continuous Φ) :
    (∃ Ψ : S →* E, Continuous Ψ ∧ Ψ.comp q.proj = Φ) ↔ Φ q.z = 1 := by
  constructor
  · rintro ⟨Ψ, _, hΨ⟩
    exact (doubleCover_factors_iff q Φ).mp ⟨Ψ, hΨ⟩
  · intro hz
    obtain ⟨Ψ, hΨ⟩ := (doubleCover_factors_iff q Φ).mpr hz
    refine ⟨Ψ, (hq.isQuotientMap q.surjective).continuous_iff.mpr ?_, hΨ⟩
    change Continuous (Ψ.comp q.proj)
    rw [hΨ]
    exact hΦ

section Smooth

variable {FS HS FU HU FE HE : Type*}
  [NormedAddCommGroup FS] [NormedSpace ℝ FS] [TopologicalSpace HS]
  [NormedAddCommGroup FU] [NormedSpace ℝ FU] [TopologicalSpace HU]
  [NormedAddCommGroup FE] [NormedSpace ℝ FE] [TopologicalSpace HE]
  {IS : ModelWithCorners ℝ FS HS} {IU : ModelWithCorners ℝ FU HU}
  {IE : ModelWithCorners ℝ FE HE}
  [TopologicalSpace S] [ChartedSpace HS S]
  [TopologicalSpace U] [ChartedSpace HU U]
  [TopologicalSpace E] [ChartedSpace HE E]

omit [Group S] [Group U] [Group E] in
/-- A map is smooth if and only if its composite with a surjective local
diffeomorphism is smooth. Smooth descent follows from actual local inverses.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem contMDiff_iff_comp_of_surjective_isLocalDiffeomorph (q : U → S) (hs : Function.Surjective q)
    (hq : IsLocalDiffeomorph IU IS ∞ q) (f : S → E) :
    ContMDiff IS IE ∞ f ↔ ContMDiff IU IE ∞ (f ∘ q) := by
  constructor
  · intro hf
    exact hf.comp hq.contMDiff
  · intro hf x
    obtain ⟨u, rfl⟩ := hs x
    have hi := (hq u).localInverse_contMDiffAt
    have hh := hf.contMDiffAt.comp (q u) hi
    apply hh.congr_of_eventuallyEq
    filter_upwards [(hq u).localInverse_eventuallyEq_right] with y hy
    change f y = f (q ((hq u).localInverse y))
    exact congrArg f hy.symm


/-- For a smooth homomorphism and an actual local-diffeomorphism projection,
smooth factorization is equivalent to killing the distinguished kernel element.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem doubleCover_smooth_factors_iff (q : RealCoveringGroup.AlgebraicDoubleCover S U)
    (hq : IsLocalDiffeomorph IU IS ∞ (q.proj : U → S))
    (Φ : U →* E) (hΦ : ContMDiff IU IE ∞ Φ) :
    (∃ Ψ : S →* E, ContMDiff IS IE ∞ Ψ ∧ Ψ.comp q.proj = Φ) ↔ Φ q.z = 1 := by
  constructor
  · rintro ⟨Ψ, _, hΨ⟩
    exact (doubleCover_factors_iff q Φ).mp ⟨Ψ, hΨ⟩
  · intro hz
    obtain ⟨Ψ, hΨ⟩ := (doubleCover_factors_iff q Φ).mpr hz
    refine ⟨Ψ, (contMDiff_iff_comp_of_surjective_isLocalDiffeomorph (IS := IS) (IU := IU) (IE := IE)
      q.proj q.surjective hq Ψ).mpr ?_, hΨ⟩
    change ContMDiff IU IE ∞ (Ψ.comp q.proj)
    rw [hΨ]
    exact hΦ


end Smooth

/-- The commuting diagram sends the source distinguished kernel element
to either the identity or the original target distinguished kernel element.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem doubleCover_kernel_image (q : RealCoveringGroup.AlgebraicDoubleCover S U)
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (Φ : U →* E) (φ : S →* G) (hd : C.proj.comp Φ = φ.comp q.proj) :
    Φ q.z = 1 ∨ Φ q.z = C.z := by
  apply (C.kernel_iff _).mp
  have h := congrArg (fun f : U →* G ↦ f q.z) hd
  simpa only [MonoidHom.comp_apply, q.proj_z, map_one] using h

/-- Under the actual commuting diagram, the image of the source kernel
element is the target distinguished element exactly when it is nonidentity.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem doubleCover_kernel_image_eq_z_iff (q : RealCoveringGroup.AlgebraicDoubleCover S U)
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (Φ : U →* E) (φ : S →* G) (hd : C.proj.comp Φ = φ.comp q.proj) :
    Φ q.z = C.z ↔ Φ q.z ≠ 1 := by
  constructor
  · intro h
    rw [h]
    exact C.z_ne_one
  · intro h
    exact (doubleCover_kernel_image q C Φ φ hd).resolve_left h

/-- Applying the actual homomorphism transports the given square identity
of the actual source element. This does not construct that source element.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem doubleCover_image_sq (q : RealCoveringGroup.AlgebraicDoubleCover S U)
    (Φ : U →* E) (r : U) (hr : r ^ 2 = q.z) :
    (Φ r) ^ 2 = Φ q.z := by rw [← map_pow, hr]

end Langlands.RealCoveringGroups

namespace Langlands.RealCoveringGroups

section ActualRankOne

variable {U E G : Type*} [Group U] [Group E] [Group G]
  {FS HS FU HU FE HE : Type*}
  [NormedAddCommGroup FS] [NormedSpace ℝ FS] [TopologicalSpace HS]
  [NormedAddCommGroup FU] [NormedSpace ℝ FU] [TopologicalSpace HU]
  [NormedAddCommGroup FE] [NormedSpace ℝ FE] [TopologicalSpace HE]
  {IS : ModelWithCorners ℝ FS HS} {IU : ModelWithCorners ℝ FU HU}
  {IE : ModelWithCorners ℝ FE HE}
  [ChartedSpace HS (Matrix.SpecialLinearGroup (Fin 2) ℝ)]
  [TopologicalSpace U] [ChartedSpace HU U]
  [TopologicalSpace E] [ChartedSpace HE E]

/-- The lifted rank-one map is metaplectic if there is no smooth group
homomorphism from the actual linear SL₂ group through which it factors.

The surrounding rank-one context supplies the normalized integrated map,
its commuting diagram, and its actual differential comparison. This
definition neither constructs those maps nor substitutes an order condition.

Blueprint: unitary_shimura.metaplectic_roots
-/
def IsMetaplecticRankOneMap
    (q : RealCoveringGroup.AlgebraicDoubleCover
      (Matrix.SpecialLinearGroup (Fin 2) ℝ) U) (Φ : U →* E) : Prop :=
  ¬ ∃ Ψ : Matrix.SpecialLinearGroup (Fin 2) ℝ →* E,
    ContMDiff IS IE ∞ Ψ ∧ Ψ.comp q.proj = Φ

/-- For a smooth actual rank-one map, smooth nonfactorization is equivalent
to a nonidentity image of the original kernel element. The local
diffeomorphism hypothesis supplies the proved smooth descent argument.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem isMetaplecticRankOneMap_iff_ne_one
    (q : RealCoveringGroup.AlgebraicDoubleCover
      (Matrix.SpecialLinearGroup (Fin 2) ℝ) U)
    (hq : IsLocalDiffeomorph IU IS ∞ (q.proj : U → Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (Φ : U →* E) (hΦ : ContMDiff IU IE ∞ Φ) :
    IsMetaplecticRankOneMap (IS := IS) (IE := IE) q Φ ↔ Φ q.z ≠ 1 :=
  not_congr (doubleCover_smooth_factors_iff q hq Φ hΦ)

/-- The actual commuting diagram identifies smooth nonfactorization with
the original target distinguished kernel element.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem isMetaplecticRankOneMap_iff_eq_kernel
    (q : RealCoveringGroup.AlgebraicDoubleCover
      (Matrix.SpecialLinearGroup (Fin 2) ℝ) U)
    (hq : IsLocalDiffeomorph IU IS ∞ (q.proj : U → Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (Φ : U →* E) (hΦ : ContMDiff IU IE ∞ Φ)
    (φ : Matrix.SpecialLinearGroup (Fin 2) ℝ →* G)
    (hd : C.proj.comp Φ = φ.comp q.proj) :
    IsMetaplecticRankOneMap (IS := IS) (IE := IE) q Φ ↔ Φ q.z = C.z :=
  (isMetaplecticRankOneMap_iff_ne_one q hq Φ hΦ).trans
    (doubleCover_kernel_image_eq_z_iff q C Φ φ hd).symm

/-- For an actual source element with the stated source-cover square,
metaplecticity implies and is implied by the corresponding target-cover
square. The order criterion is a consequence of the nonfactorization definition.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem isMetaplecticRankOneMap_iff_image_sq_eq_kernel
    (q : RealCoveringGroup.AlgebraicDoubleCover
      (Matrix.SpecialLinearGroup (Fin 2) ℝ) U)
    (hq : IsLocalDiffeomorph IU IS ∞ (q.proj : U → Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (Φ : U →* E) (hΦ : ContMDiff IU IE ∞ Φ)
    (φ : Matrix.SpecialLinearGroup (Fin 2) ℝ →* G)
    (hd : C.proj.comp Φ = φ.comp q.proj) (r : U) (hr : r ^ 2 = q.z) :
    IsMetaplecticRankOneMap (IS := IS) (IE := IE) q Φ ↔ (Φ r) ^ 2 = C.z := by
  rw [doubleCover_image_sq q Φ r hr]
  exact isMetaplecticRankOneMap_iff_eq_kernel q hq C Φ hΦ φ hd

/-- For an actual source element with the stated source-cover square,
smooth factorization is equivalent to the square of its image being one.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem not_isMetaplecticRankOneMap_iff_image_sq_eq_one
    (q : RealCoveringGroup.AlgebraicDoubleCover
      (Matrix.SpecialLinearGroup (Fin 2) ℝ) U)
    (hq : IsLocalDiffeomorph IU IS ∞ (q.proj : U → Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (Φ : U →* E) (hΦ : ContMDiff IU IE ∞ Φ) (r : U) (hr : r ^ 2 = q.z) :
    ¬ IsMetaplecticRankOneMap (IS := IS) (IE := IE) q Φ ↔ (Φ r) ^ 2 = 1 := by
  rw [isMetaplecticRankOneMap_iff_ne_one q hq Φ hΦ,
    not_not, doubleCover_image_sq q Φ r hr]

end ActualRankOne

end Langlands.RealCoveringGroups
