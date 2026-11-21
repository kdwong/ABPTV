import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductBorelLogarithms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviRotationTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactOccurrence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction

/-! # Compact rotations on the Levi covering product -/

namespace Langlands.RealCoveringGroups

open RealCoveringGroup Representation
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Each factor rotation maps, under the exact compact subgroup map of the
Levi product, to an original Levi rotation up to reversal. The comparison
uses the simple rank-one identities downstairs and the reflection
identities for the prescribed rotations. It applies to either degree
of the projection from the connected source of a factor.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem exists_factorProduct_compactRotation_eq_or_reverse
    {ι G H U I J X Y X' Y' : Type*} [Fintype ι] [DecidableEq ι] [Finite I]
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [Group U]
    {R : ι → Type*} [∀ i, Group (R i)] [∀ i, TopologicalSpace (R i)]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup X'] [Module ℝ X'] [AddCommGroup Y'] [Module ℝ Y']
    (P : RootPairing I ℝ X Y) (Q : RootPairing J ℝ X' Y')
    [P.IsCrystallographic] [P.IsReduced] (Δ : P.Base)
    (p : G →* H) (hp : IsCoveringMap (p : G → H))
    (S K : Subgroup G) (K' : ∀ i, Subgroup (R i))
    (f : ∀ i, R i →* G)
    (hcom : Pairwise fun i k ↦ ∀ x y, Commute (f i x) (f k y))
    (q : (∀ i, R i) →* S) (hq : S.subtype.comp q = MonoidHom.noncommPiCoprod f hcom)
    (hK : (K.comap S.subtype).comap q = Subgroup.pi Set.univ K')
    (i : ι) (hfi : Continuous (f i))
    (u : R i →* U) (g : U →* H) (hproj : p.comp (f i) = g.comp u)
    (ρ : I → RealSL 2 →* U) (τ : J → RealSL 2 →* H)
    (j : Δ.support → J) (hj : ∀ a : Δ.support, g.comp (ρ a) = τ (j a))
    (γ : I → ℝ → K' i) (ξ : J → ℝ → K)
    (hγc : ∀ a, Continuous (γ a)) (hξc : ∀ a, Continuous (ξ a))
    (hγ₀ : ∀ a, γ a 0 = 1) (hξ₀ : ∀ a, ξ a 0 = 1)
    (hγp : ∀ a t, u (γ a t) = ρ a (sl2Rotation t))
    (hξp : ∀ a t, p (ξ a t) = τ a (sl2Rotation t))
    (hneg : ∀ a t, ξ a (-t) = (ξ a t)⁻¹)
    (hγ : ∀ a b, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t : ℝ,
      γ b (Real.pi / 2) * γ a t * (γ b (Real.pi / 2))⁻¹ =
        γ (P.reflectionPerm b a) (e * t))
    (hξ : ∀ a b, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ t : ℝ,
      ξ b (Real.pi / 2) * ξ a t * (ξ b (Real.pi / 2))⁻¹ =
        ξ (Q.reflectionPerm b a) (e * t)) :
    let qK := factorProductSubgroupMap S K q K' hK
    ∀ a, ∃ b : J,
      (∀ t, qK (Pi.mulSingle i (γ a t)) = ξ b t) ∨
      (∀ t, qK (Pi.mulSingle i (γ a t)) = ξ b (-t)) := by
  intro qK
  let F := qK.comp (MonoidHom.mulSingle (fun k ↦ ↥(K' k)) i)
  have hF (x : K' i) : (F x : G) = f i x :=
    factorProductSubgroupMap_mulSingle_coe S K q K' hK f hcom hq i x
  have hsimple (a : Δ.support) : ∀ t : ℝ, F (γ a t) = ξ (j a) t := by
    have hpath : (fun t ↦ f i (γ a t)) = fun t ↦ (ξ (j a) t : G) := by
      apply hp.eq_of_comp_eq (hfi.comp (continuous_subtype_val.comp (hγc a)))
        (continuous_subtype_val.comp (hξc (j a))) (a := (0 : ℝ))
      · funext t
        change p (f i (γ a t)) = p (ξ (j a) t)
        rw [show p (f i (γ a t)) = g (u (γ a t)) from
          DFunLike.congr_fun hproj ((γ a t : K' i) : R i), hγp, hξp]
        exact DFunLike.congr_fun (hj a) (sl2Rotation t)
      · change f i ((γ a 0 : K' i) : R i) = (ξ (j a) 0 : G)
        simp only [hγ₀, hξ₀, Subgroup.coe_one, map_one]
    intro t
    exact Subtype.ext ((hF (γ a t)).trans (congrFun hpath t))
  intro a
  obtain ⟨b, e, he, h⟩ := exists_map_rotation_eq_or_reverse_of_simple P Q Δ F γ ξ j hsimple
    hneg hγ hξ a
  refine ⟨b, ?_⟩
  rcases he with rfl | rfl
  · exact Or.inl (fun t ↦ by
      change F (γ a t) = ξ b t
      simpa only [one_mul] using h t)
  · exact Or.inr (fun t ↦ by
      change F (γ a t) = ξ b (-t)
      simpa only [neg_one_mul] using h t)

/-- The same choices of matched ambient roots give the signed rotation
identities for the product criterion and the half-turn identities for
selecting its Cartan tensor.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem exists_factorProduct_rotationIndices_and_halfTurns
    {ι G J : Type*} [Fintype ι] [DecidableEq ι] [Group G]
    {R A : ι → Type*} [∀ i, Group (R i)]
    (S K : Subgroup G) (q : (∀ i, R i) →* S) (K' : ∀ i, Subgroup (R i))
    (hK : (K.comap S.subtype).comap q = Subgroup.pi Set.univ K')
    (γ : ∀ i, A i → ℝ → K' i) (ξ : J → ℝ → K)
    (hξneg : ∀ j t, ξ j (-t) = (ξ j t)⁻¹) :
    let qK := factorProductSubgroupMap S K q K' hK
    (∀ i a, ∃ j : J,
      (∀ t, qK (Pi.mulSingle i (γ i a t)) = ξ j t) ∨
      (∀ t, qK (Pi.mulSingle i (γ i a t)) = ξ j (-t))) →
    ∃ s : (Σ i, A i) → J,
      (∀ a : Σ i, A i,
        (∀ t, qK (Pi.mulSingle a.1 (γ a.1 a.2 t)) = ξ (s a) t) ∨
        (∀ t, qK (Pi.mulSingle a.1 (γ a.1 a.2 t)) = ξ (s a) (-t))) ∧
      (∀ i a,
        qK (Pi.mulSingle i (γ i a Real.pi)) = ξ (s ⟨i, a⟩) Real.pi ∨
        qK (Pi.mulSingle i (γ i a Real.pi)) = (ξ (s ⟨i, a⟩) Real.pi)⁻¹) := by
  intro qK h
  classical
  have hh (a : Σ i, A i) := h a.1 a.2
  choose s hs using hh
  refine ⟨s, hs, fun i a ↦ ?_⟩
  rcases hs ⟨i, a⟩ with hpos | hrev
  · exact Or.inl (hpos Real.pi)
  · exact Or.inr ((hrev Real.pi).trans (hξneg (s ⟨i, a⟩) Real.pi))

set_option backward.isDefEq.respectTransparency false in
/-- The signed compact rotation comparison of the product transports
ambient compact Cartan conjugation to the projected rotations of the
full factor. The factor rotation and the corresponding product
rotation have the same image under the second projection.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem doubleCoverPullback_projected_rotation_conjugation_of_product
    {ι G X H I J : Type*} [Fintype ι] [DecidableEq ι]
    [Group G] [Group X] [Group H]
    {R : ι → Type*} [∀ i, Group (R i)]
    (C : AlgebraicDoubleCover G X) (f : H →* G) (B K : Subgroup G)
    (S K₀ : Subgroup X) (K' : ∀ i, Subgroup (R i))
    (g : ∀ i, R i →* X)
    (hcom : Pairwise fun i k ↦ ∀ x y, Commute (g i x) (g k y))
    (p : (∀ i, R i) →* S) (hp : S.subtype.comp p = MonoidHom.noncommPiCoprod g hcom)
    (hK : (K₀.comap S.subtype).comap p = Subgroup.pi Set.univ K')
    (i : ι) (γ : I → ℝ → K' i) (ξ : J → ℝ → K₀) :
    let q := C.proj.comp (doubleCoverPullbackToTotal C f)
    let pK := factorProductSubgroupMap S K₀ p K' hK
    ∀ (rot : I → ℝ → K.comap q),
    (∀ a t, g i (γ a t) = doubleCoverPullbackToTotal C f (rot a t)) →
    (∀ a, ∃ j : J,
      (∀ t, pK (Pi.mulSingle i (γ a t)) = ξ j t) ∨
      (∀ t, pK (Pi.mulSingle i (γ a t)) = ξ j (-t))) →
    (∀ (x : C.preimage (B ⊓ K)) j,
      (∀ t, C.proj (ξ j t) * C.proj (x : X) = C.proj (x : X) * C.proj (ξ j t)) ∨
      (∀ t, C.proj (ξ j t) * C.proj (x : X) = C.proj (x : X) * C.proj (ξ j (-t)))) →
    ∀ (x : C.preimage (B ⊓ K)) a,
      (∀ t, (C.proj (x : X))⁻¹ * q (rot a t) * C.proj (x : X) = q (rot a t)) ∨
      (∀ t, (C.proj (x : X))⁻¹ * q (rot a t) * C.proj (x : X) = q (rot a (-t))) := by
  intro q pK rot hg hmatch hξ x a
  have hcoord (t : ℝ) : q (rot a t) = C.proj (pK (Pi.mulSingle i (γ a t))) :=
    congrArg C.proj ((hg a t).symm.trans
      (factorProductSubgroupMap_mulSingle_coe S K₀ p K' hK g hcom hp i (γ a t)).symm)
  let z := C.proj (x : X)
  have hconj {y w : G} (h : y * z = z * w) : z⁻¹ * y * z = w := by
    calc
      z⁻¹ * y * z = z⁻¹ * (y * z) := mul_assoc _ _ _
      _ = z⁻¹ * (z * w) := congrArg (z⁻¹ * ·) h
      _ = w := by simp only [← mul_assoc, inv_mul_cancel, one_mul]
  obtain ⟨j, hpos | hrev⟩ := hmatch a
  · have hval (t : ℝ) : q (rot a t) = C.proj (ξ j t) := by rw [hcoord t, hpos t]
    rcases hξ x j with hc | hc
    · exact Or.inl (fun t ↦ by simpa only [hval] using hconj (hc t))
    · exact Or.inr (fun t ↦ by simpa only [hval] using hconj (hc t))
  · have hval (t : ℝ) : q (rot a t) = C.proj (ξ j (-t)) := by rw [hcoord t, hrev t]
    rcases hξ x j with hc | hc
    · exact Or.inl (fun t ↦ by simpa only [hval] using hconj (hc (-t)))
    · exact Or.inr (fun t ↦ by simpa only [hval] using hconj (hc (-t)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- A selected factor Cartan coefficient extends inside the restriction
along the compact homomorphism of the product coordinate. The same
signed rotations as in the product comparison bound its level.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem exists_compactExtension_of_factorProductCartan_coordinate
    {ι G₀ E F U V I J : Type*} [DecidableEq ι] [Group G₀] [TopologicalSpace G₀]
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (S B₀ K₀ : Subgroup G₀) (p : (∀ i, G i) →* S) (hp : Continuous p)
    (B K : ∀ i, Subgroup (G i))
    (hB : (B₀.comap S.subtype).comap p = Subgroup.pi Set.univ B)
    (hK : (K₀.comap S.subtype).comap p = Subgroup.pi Set.univ K)
    (i : ι) [Finite ↥(B i ⊓ K i)]
    [ChartedSpace E K₀] [LieGroup 𝓘(ℝ, E) ∞ K₀]
    [ChartedSpace F (K i)] [LieGroup 𝓘(ℝ, F) ∞ (K i)]
    (κ : Representation ℂ K₀ U)
    (hκ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E)) inferInstance κ)
    (γ : I → ℝ → K i) (ξ : J → ℝ → K₀)
    (hsγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ (γ a))
    (hsξ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (ξ j))
    (hγ₀ : ∀ a, γ a 0 = 1) (hξ₀ : ∀ j, ξ j 0 = 1)
    (hmul : ∀ a s t, γ a (s + t) = γ a s * γ a t)
    (hper : ∀ a, γ a (4 * Real.pi) = 1)
    (hgen : Subgroup.closure (Set.range fun z : I × ℝ ↦ γ z.1 z.2) = ⊤)
    (hlevel : HasRepresentationLevelAtMost inferInstance κ hκ
      (fun j ↦ rootCompactGenerator (I := 𝓘(ℝ, E)) (ξ j) (hξ₀ j)) (1 / 2))
    (m : I → ↥(B i ⊓ K i)) (τ : Representation ℂ ↥(B i ⊓ K i) V) :
    let M (j : ι) := B j ⊓ K j
    let iK : M i →* K i := Subgroup.inclusion inf_le_right
    let i₀ : ↥(B₀ ⊓ K₀) →* K₀ := Subgroup.inclusion inf_le_right
    let pK := factorProductSubgroupMap S K₀ p K hK
    let hI := (exists_factorProductCartanMap S B₀ K₀ p B K M (fun _ ↦ rfl) hB hK).choose
    let q := factorProductSubgroupMap S (B₀ ⊓ K₀) p M hI
    let qi := q.comp (MonoidHom.mulSingle (fun j ↦ ↥(M j)) i)
    let ρ := κ.comp i₀
    (∀ a, iK (m a) = γ a Real.pi) →
    (∀ a, ∃ j : J,
      (∀ t, pK (Pi.mulSingle i (γ a t)) = ξ j t) ∨
      (∀ t, pK (Pi.mulSingle i (γ a t)) = ξ j (-t))) →
    (∃ e : IntertwiningMap τ (ρ.comp qi), Function.Injective e) →
    ∃ (μ : Representation ℂ (K i) V)
      (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, F)) inferInstance μ),
      μ.comp iK = τ ∧
      HasRepresentationLevelAtMost inferInstance μ hμ
        (fun a ↦ rootCompactGenerator (I := 𝓘(ℝ, F)) (γ a) (hγ₀ a)) (1 / 2) := by
  intro M iK i₀ pK hI q qi ρ hm hmatch ⟨a, ha⟩
  let kCoord : K i →* K₀ := pK.comp (MonoidHom.mulSingle (fun j ↦ ↥(K j)) i)
  have hcont : Continuous kCoord := by
    apply continuous_induced_rng.mpr
    change Continuous (fun k : K i ↦ (kCoord k : G₀))
    have hEq : (fun k : K i ↦ (kCoord k : G₀)) =
        fun k : K i ↦ (p (Pi.mulSingle i (k : G i)) : G₀) :=
      funext (factorProductSubgroupMap_mulSingle_coe_of_coordinate S K₀ p K hK i)
    rw [hEq]
    exact continuous_subtype_val.comp (hp.comp
      ((continuous_mulSingle i).comp continuous_subtype_val))
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hk : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ kCoord :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom kCoord hcont
  let κi : Representation ℂ (K i) U := κ.comp kCoord
  let hκi := hκ.comp kCoord hk
  choose j hj using hmatch
  have hκiLevel := hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
    inferInstance κ hκ kCoord hk j ξ γ hsξ hsγ hξ₀ hγ₀ hj (1 / 2) hlevel
  have hkM : kCoord.comp iK = i₀.comp qi := by
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    exact (factorProductSubgroupMap_mulSingle_coe_of_coordinate S K₀ p K hK i (iK x)).trans
      (factorProductSubgroupMap_mulSingle_coe_of_coordinate S (B₀ ⊓ K₀) p M hI i x).symm
  have hκM : κi.comp iK = ρ.comp qi := by
    apply MonoidHom.ext
    intro x
    exact congrArg (fun k : K₀ ↦ κ k) (DFunLike.congr_fun hkM x)
  let a' : IntertwiningMap τ (κi.comp iK) :=
    ⟨a.toLinearMap, fun x ↦ by rw [hκM]; exact a.isIntertwining' x⟩
  have ha' : Function.Injective a' := ha
  obtain ⟨μ, hμ, hres, hμlevel, _⟩ := exists_compactExtension_of_cartanEmbedding
    iK κi hκi γ hsγ hγ₀ hmul hper hgen hκiLevel m hm τ a' ha'
  exact ⟨μ, hμ, hres, hμlevel⟩

end Langlands.RealCoveringGroups
