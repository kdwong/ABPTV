import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealCompactRotations

/-!
# Weyl transport of the original normalized generators in an ideal

Home node: unitary_shimura.original_ideal_weyl_transport.
Every Weyl representative is an element of the original compact source.
The original ideal inclusion and prescribed normalized homomorphisms remain fixed.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance originalIdealWeylTransportRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {EG HG G EK HK K A : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  [T2Space K] [ConnectedSpace K]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

local notation "L" => GroupLieAlgebra IG G

local instance originalIdealWeylTransportTargetFinite : FiniteDimensional ℝ L := by
  change FiniteDimensional ℝ EG
  infer_instance

variable (p : K →* G) (hp : ContMDiff IK IG ∞ p)
  (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
  (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
  (hpf : ∀ k, θ (p k) = p k)
  (hrange : LinearMap.range (LieGroups.homLieHom p hp).toLinearMap =
    (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule)
  (Q : LieIdeal ℝ (GroupLieAlgebra IG G)) [IsKilling ℝ Q] (θQ : Q ≃ₗ⁅ℝ⁆ Q)
  (hθincl : ∀ X : Q, (θQ X : GroupLieAlgebra IG G) =
    mulAutDifferential θ hs hi (X : GroupLieAlgebra IG G))
  (a : LieSubalgebra ℝ Q) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Q]
  (ha : ∀ H : a, θQ (H : Q) = -(H : Q))
  (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Q)
  (hφ : ∀ α, φ α ≠ 0)
  (he : ∀ α, φ α sl2E ∈ weightSpace Q (α.1 : a → ℝ))
  (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θQ (φ α X))

include hp hρ hρi hs hi hpf hrange hθincl ha hφ he hτ in
/-- One original compact element transports every normalized ideal
generator by a prescribed split reflection, up to its individual sign.

Blueprint: unitary_shimura.original_ideal_weyl_transport
-/
theorem exists_compact_conjugates_ideal_generators_of_reflection (β : a.root) :
    ∃ k : K, ∀ α : a.root,
      LieGroups.lieAdjoint (I := IG) (p k) ((normalizedRootGenerator (φ α) : Q) : L) =
          ((normalizedRootGenerator (φ ((IsKilling.rootSystem a).reflectionPerm β α)) : Q) : L) ∨
      LieGroups.lieAdjoint (I := IG) (p k) ((normalizedRootGenerator (φ α) : Q) : L) =
          -((normalizedRootGenerator (φ ((IsKilling.rootSystem a).reflectionPerm β α)) : Q) : L) := by
  obtain ⟨k, c, hc, hcomm, _, hreflection⟩ := exists_compact_ideal_root_reflection
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hθincl a ha φ hφ he hτ β
  let P := IsKilling.rootSystem a
  let w := P.coreflection β
  have hca (H : a) : c (H : Q) = (w H : Q) := hreflection H
  refine ⟨k, fun α ↦ ?_⟩
  let δ := P.reflectionPerm β α
  let αL : a →ₗ[ℝ] ℝ := α.1
  let βL : a →ₗ[ℝ] ℝ := β.1
  have hw (H : a) : α.1 H = δ.1 (w H) := by
    change (P.root α) H = (P.root (P.reflectionPerm β α)) (P.coreflection β H)
    rw [P.root_reflectionPerm, P.reflection_apply, P.coreflection_apply]
    change αL H = αL (H - βL H • P.coroot β) -
      αL (P.coroot β) * βL (H - βL H • P.coroot β)
    have hβH : βL (P.coroot β) = 2 := P.pairing_same β
    simp only [map_sub, map_smul, hβH]
    ring
  let f := c.toLieHom.comp (φ α)
  have hf : f ≠ 0 := by
    intro hz
    apply hφ α
    exact DFunLike.ext _ _ (fun X ↦ c.injective
      ((DFunLike.congr_fun hz X).trans c.map_zero.symm))
  have hef : f sl2E ∈ weightSpace Q (δ.1 : a → ℝ) := by
    apply (mem_weightSpace (M := Q) _ _).mpr
    intro H
    have hh : c (w.symm H : Q) = (H : Q) := by rw [hca, w.apply_symm_apply]
    have hroot : α.1 (w.symm H) = δ.1 H := by rw [hw, w.apply_symm_apply]
    change ⁅(H : Q), c (φ α sl2E)⁆ = δ.1 H • c (φ α sl2E)
    calc
      ⁅(H : Q), c (φ α sl2E)⁆ = ⁅c (w.symm H : Q), c (φ α sl2E)⁆ := by rw [hh]
      _ = c ⁅(w.symm H : Q), φ α sl2E⁆ := (c.map_lie _ _).symm
      _ = c (α.1 (w.symm H) • φ α sl2E) :=
        congrArg c ((mem_weightSpace (M := Q) _ _).mp (he α) (w.symm H))
      _ = δ.1 H • c (φ α sl2E) := by rw [hroot]; exact c.map_smul _ _
  have hτf (X) : f (sl2NegativeTranspose X) = θQ (f X) :=
    (congrArg c (hτ α X)).trans (hcomm (φ α X)).symm
  have hsign := cartan_root_generator_eq_or_eq_neg a θQ ha δ (φ δ) f
    (hφ δ) hf (he δ) hef (hτ δ) hτf
  change c (normalizedRootGenerator (φ α)) = normalizedRootGenerator (φ δ) ∨
    c (normalizedRootGenerator (φ α)) = -normalizedRootGenerator (φ δ) at hsign
  rcases hsign with hsign | hsign
  · exact Or.inl ((hc _).symm.trans (congrArg (fun X : Q ↦ (X : L)) hsign))
  · exact Or.inr ((hc _).symm.trans (congrArg (fun X : Q ↦ (X : L)) hsign))

set_option maxHeartbeats 800000 in
include hp hρ hρi hs hi hpf hrange hθincl ha hφ he hτ in
/-- Every split Weyl element transports a prescribed original normalized
ideal generator by the original compact adjoint action, up to sign.

Blueprint: unitary_shimura.original_ideal_weyl_transport
-/
theorem exists_compact_conjugates_ideal_generators_of_weyl
    (g : (IsKilling.rootSystem a).weylGroup) (α : a.root) :
    ∃ k : K,
      LieGroups.lieAdjoint (I := IG) (p k) ((normalizedRootGenerator (φ α) : Q) : L) =
          ((normalizedRootGenerator (φ ((IsKilling.rootSystem a).weylGroupToPerm g α)) : Q) : L) ∨
      LieGroups.lieAdjoint (I := IG) (p k) ((normalizedRootGenerator (φ α) : Q) : L) =
          -((normalizedRootGenerator (φ ((IsKilling.rootSystem a).weylGroupToPerm g α)) : Q) : L) := by
  let P := IsKilling.rootSystem a
  let Z (β : a.root) : L := ((normalizedRootGenerator (φ β) : Q) : L)
  let S (v : P.Aut) : Prop := ∀ β : a.root, ∃ k : K,
    LieGroups.lieAdjoint (I := IG) (p k) (Z β) = Z ((RootPairing.Equiv.indexHom P v) β) ∨
      LieGroups.lieAdjoint (I := IG) (p k) (Z β) = -Z ((RootPairing.Equiv.indexHom P v) β)
  have hS (v : P.Aut) (hv : v ∈ P.weylGroup) : S v := by
    induction hv using RootPairing.weylGroup.induction P with
    | mem β =>
        obtain ⟨k, hk⟩ := exists_compact_conjugates_ideal_generators_of_reflection
          p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hθincl a ha φ hφ he hτ β
        exact fun α ↦ ⟨k, hk α⟩
    | one =>
        intro β
        refine ⟨1, Or.inl ?_⟩
        simp only [map_one, LieGroups.lieAdjoint_one, ContinuousLinearMap.id_apply,
          Equiv.Perm.one_apply]
    | mul x y hx hy ihx ihy =>
        intro β
        obtain ⟨u, hu⟩ := ihy β
        obtain ⟨v, hv⟩ := ihx ((RootPairing.Equiv.indexHom P y) β)
        refine ⟨v * u, ?_⟩
        have hAd : LieGroups.lieAdjoint (I := IG) (p (v * u)) (Z β) =
            LieGroups.lieAdjoint (I := IG) (p v)
              (LieGroups.lieAdjoint (I := IG) (p u) (Z β)) := by
          rw [p.map_mul]
          exact congrArg (fun F : L →L[ℝ] L ↦ F (Z β))
            (LieGroups.lieAdjoint_mul (I := IG) (p v) (p u))
        have hindex : (RootPairing.Equiv.indexHom P (x * y)) β =
            (RootPairing.Equiv.indexHom P x) ((RootPairing.Equiv.indexHom P y) β) :=
          congrArg (fun f : Equiv.Perm a.root ↦ f β)
            ((RootPairing.Equiv.indexHom P).map_mul x y)
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact Or.inl (hAd.trans ((congrArg (LieGroups.lieAdjoint (I := IG) (p v)) hu).trans
            (hv.trans (congrArg Z hindex.symm))))
        · exact Or.inr (hAd.trans ((congrArg (LieGroups.lieAdjoint (I := IG) (p v)) hu).trans
            (hv.trans (congrArg (fun α ↦ -Z α) hindex.symm))))
        · exact Or.inr (hAd.trans ((congrArg (LieGroups.lieAdjoint (I := IG) (p v)) hu).trans
            (((LieGroups.lieAdjoint (I := IG) (p v)).map_neg _).trans
              ((congrArg Neg.neg hv).trans (congrArg (fun α ↦ -Z α) hindex.symm)))))
        · exact Or.inl (hAd.trans ((congrArg (LieGroups.lieAdjoint (I := IG) (p v)) hu).trans
            (((LieGroups.lieAdjoint (I := IG) (p v)).map_neg _).trans
              (((congrArg Neg.neg hv).trans (neg_neg _)).trans (congrArg Z hindex.symm)))))
  exact hS g.1 g.2 α

include hp hρ hρi hs hi hpf hrange hθincl ha hφ he hτ in
/-- Equal-length roots in an original irreducible ideal give original
normalized generators conjugate under the same original compact group.

Blueprint: unitary_shimura.original_ideal_weyl_transport
-/
theorem exists_compact_conjugates_ideal_generators_of_rootLength_eq
    [(IsKilling.rootSystem a).IsIrreducible] (α δ : a.root)
    (hlen : ((IsKilling.rootSystem a).posRootForm ℤ).rootLength α =
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength δ) :
    ∃ k : K,
      LieGroups.lieAdjoint (I := IG) (p k) ((normalizedRootGenerator (φ α) : Q) : L) =
          ((normalizedRootGenerator (φ δ) : Q) : L) ∨
      LieGroups.lieAdjoint (I := IG) (p k) ((normalizedRootGenerator (φ α) : Q) : L) =
          -((normalizedRootGenerator (φ δ) : Q) : L) := by
  let P := IsKilling.rootSystem a
  obtain ⟨g, hg⟩ :=
    (Langlands.RootData.exists_weylGroup_smul_root_eq_iff_rootLength_eq
      P (P.posRootForm ℤ) α δ).mpr hlen
  have hindex : P.weylGroupToPerm g α = δ :=
    P.root.injective ((P.weylGroup_apply_root g α).symm.trans hg)
  obtain ⟨k, hk⟩ := exists_compact_conjugates_ideal_generators_of_weyl
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hθincl a ha φ hφ he hτ g α
  have hindex' : (IsKilling.rootSystem a).weylGroupToPerm g α = δ := hindex
  exact ⟨k, by simpa only [hindex'] using hk⟩

end Langlands.RealCoveringGroups
