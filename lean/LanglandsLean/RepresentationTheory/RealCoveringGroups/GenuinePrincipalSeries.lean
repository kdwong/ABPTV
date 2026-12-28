import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedPrincipalSeries

/-!
# Genuineness of normalized principal series

For the inverse-image subgroups of one central double cover, a genuine
inducing representation gives a genuine compact action on the normalized
principal series and on all its joint-action subquotients.

`Multiplicative A` regards the additive split logarithm as a group homomorphism.
Home node: `unitary_shimura.normalized_principal_series`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

/-- A genuine inducing Cartan representation gives genuine normalized
induction when the logarithm vanishes at the covering involution.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem isGenuine_normalizedPrincipalSeries_of_logarithm_eq_one
    {G Ghat E H A W : Type*} [Group G] [Group Ghat] [TopologicalSpace Ghat]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (IG : ModelWithCorners ℝ E H) [ChartedSpace H Ghat] [LieGroup IG ∞ Ghat]
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat) (B K M : Subgroup G) (hMB : M ≤ B)
    (m : C.preimage B →* C.preimage M)
    (hret : ∀ x : C.preimage M, m (Subgroup.inclusion (Subgroup.comap_mono hMB) x) = x)
    (logA : C.preimage B →* Multiplicative A) (hlogz : logA (preimageCover C B).z = 1)
    (δ : Representation ℂ (C.preimage M) W)
    (hδ : (preimageCover C M).IsGenuine δ)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let P := normalizedPrincipalSeries IG (C.preimage B) (C.preimage K) m
      logA δ positiveRoots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    (preimageCover C K).IsGenuine P.toRepresentation := by
  let zB := (preimageCover C B).z
  let zM := (preimageCover C M).z
  let σ := normalizedInducingRepresentation m logA δ positiveRoots ν
  have hmz : m zB = zM := hret zM
  have hz (v : W) : σ zB v = -v := by
    let ρ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ positiveRoots, α)
    change Complex.exp ((ν + ρ) (logA zB).toAdd) • δ (m zB) v = -v
    rw [hlogz, hmz]
    simpa using hδ v
  dsimp only
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change f.val.val (x * C.z) = -f.val.val x
  rw [← C.z_central x]
  exact (f.val.property zB x).trans (hz _)

/-- A genuine inducing Cartan representation gives a genuine normalized
principal series when the Cartan projection is a retraction and the split
logarithm is pulled back from the base Borel.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem isGenuine_normalizedPrincipalSeries
    {G Ghat E H A W : Type*} [Group G] [Group Ghat] [TopologicalSpace Ghat]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (IG : ModelWithCorners ℝ E H) [ChartedSpace H Ghat] [LieGroup IG ∞ Ghat]
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat) (B K M : Subgroup G) (hMB : M ≤ B)
    (m : C.preimage B →* C.preimage M)
    (hret : ∀ x : C.preimage M, m (Subgroup.inclusion (Subgroup.comap_mono hMB) x) = x)
    (logA : B →* Multiplicative A) (δ : Representation ℂ (C.preimage M) W)
    (hδ : (preimageCover C M).IsGenuine δ)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let P := normalizedPrincipalSeries IG (C.preimage B) (C.preimage K) m
      (logA.comp (C.proj.subgroupComap B)) δ positiveRoots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    (preimageCover C K).IsGenuine P.toRepresentation := by
  apply isGenuine_normalizedPrincipalSeries_of_logarithm_eq_one IG C B K M hMB m hret
    (logA.comp (C.proj.subgroupComap B)) _ δ hδ positiveRoots ν
  change logA ((preimageCover C B).proj (preimageCover C B).z) = 1
  rw [(preimageCover C B).proj_z, map_one]

/-- If the compact action of an algebra module is genuine, its action on
each algebra subquotient is genuine. -/
theorem isGenuine_algebraAction_subquotient
    {G Ghat A V : Type*} [Group G] [Group Ghat] [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat) (K : Subgroup G)
    (κ : C.preimage K →* A)
    (hρ : (preimageCover C K).IsGenuine (algebraActionRepresentation κ V))
    (S : Submodule A V) (N : Submodule A S) :
    (preimageCover C K).IsGenuine
      (algebraActionRepresentation κ (S ⧸ N)) := by
  let z := (preimageCover C K).z
  have hz (s : S) : algebraActionRepresentation κ S z s = -s := by
    apply Subtype.ext
    exact hρ s.val
  intro q
  obtain ⟨s, rfl⟩ := N.mkQ_surjective q
  calc
    algebraActionRepresentation κ (S ⧸ N) z (N.mkQ s) =
        N.mkQ (algebraActionRepresentation κ S z s) :=
      ((algebraActionIntertwiner κ N.mkQ).isIntertwining _ _ z s).symm
    _ = -N.mkQ s := by rw [hz, map_neg]

end Langlands.RealCoveringGroups
