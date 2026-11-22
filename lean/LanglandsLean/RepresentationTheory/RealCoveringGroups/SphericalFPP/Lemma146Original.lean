import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.SplitLinearFPP
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.TypeBCoroots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.ImaginaryTypeB
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OddOrthogonalGroup

/-! # ABPTV Lemma 14.6 for the original full orthogonal group

The group is the existing full isometry group of signature (n+1,n).
The Section 8 reduction is expressly admitted, with its real split
type-B factor and the inherited original parameter coordinates. The
root-factor identification is verified separately in ImaginaryTypeB;
its actual simple coroots are constructed in TypeBCoroots. The general
FPP theorem is applied with the primitive Section 13 inputs, so no
independent FPP hypothesis occurs. This is task 12 of the fixed inventory.

## Conversion glossary

`Multiplicative A` denotes the additive split Cartan space `A` regarded as a
multiplicative group, so that its logarithm is a group homomorphism from the
original parabolic subgroup. It does not change the Cartan space or its
parameter functionals. Complex tensor products are complexifications of the
original real Lie algebra or Cartan representation.
-/

noncomputable section

open LieAlgebra LieModule Module RootPairing TauCeti Matrix Representation
open scoped Manifold ContDiff TensorProduct ComplexOrder Classical

namespace Langlands.RealCoveringGroups

local notation "CM[" S "," K "," μ "]" =>
  CompactMultiplicity S K (Representation.trivial ℂ ↥(S ⊓ K) ℂ) μ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- Lemma 14.6 for the original normalized principal series of the full
orthogonal group, including nonreal parameters. The hypotheses h8 and
the Section 13 identities have the expressly admitted paper status.
The type-B base and all coroot pairings are conclusions of the root-set
comparison, and spherical FPP is supplied by the proved general theorem.

Blueprint: unitary_shimura.orthogonal_spherical_bound
-/
theorem lemma146_original_orthogonal
    {G F L A₀ F₀ M₀ : Type*} {r s₀ : ℕ} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [ChartedSpace F G] [LieGroup 𝓘(ℝ, F) ∞ G]
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [AddCommGroup A₀] [Module ℝ A₀] [Group M₀]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [FiniteDimensional ℝ F₀]
    [TopologicalSpace (splitOddOrthogonalGroup (r + 1 + s₀))]
    [ChartedSpace F₀ (splitOddOrthogonalGroup (r + 1 + s₀))]
    [LieGroup 𝓘(ℝ, F₀) ∞ (splitOddOrthogonalGroup (r + 1 + s₀))]
    (B K S : Subgroup G) (a : LieSubalgebra ℝ L)
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (m : B →* ↥(S ⊓ K)) (logA : B →* Multiplicative A₀)
    (roots : Finset (A₀ →ₗ[ℝ] ℝ)) (cA : a →ₗ[ℝ] A₀)
    (e : Basis (Fin (r + 1)) ℝ (Dual ℝ a))
    (heB : Set.range (IsKilling.rootSystem a).root = Langlands.RootData.rootSetB e)
    (μ : Representation ℂ K (ℂ ⊗[ℝ] L))
    (hbracket : ∀ k x y, μ k ⁅x,y⁆ = ⁅μ k x, μ k y⁆)
    (hfix : ∀ m : ↥(S ⊓ K), ∀ H : complexifiedLieSubalgebra a,
      μ (Subgroup.inclusion (inf_le_right : S ⊓ K ≤ K) m) (H : ℂ ⊗[ℝ] L) =
        (H : ℂ ⊗[ℝ] L))
    (c : InnerProductSpace.Core ℂ CM[S,K,μ])
    (B₀ K₀ : Subgroup (splitOddOrthogonalGroup (r + 1 + s₀)))
    (m₀ : B₀ →* M₀)
    (logA₀ : B₀ →* Multiplicative (Fin (r + 1 + s₀) → ℝ))
    (roots₀ : Finset ((Fin (r + 1 + s₀) → ℝ) →ₗ[ℝ] ℝ))
    (ν₀ : (Fin (r + 1 + s₀) → ℝ) →ₗ[ℝ] ℂ)
    (x : Fin (r + 1) → ℝ) (z : Fin s₀ → ℂ)
    (hcoordinates : ∀ i, ν₀ (Pi.single i 1) = Fin.append (fun j ↦ (x j : ℂ)) z i)
    (hz : ∀ i, (z i).im ≠ 0)
    (horder : ∀ i : Fin r, x i.succ ≤ x i.castSucc)
    (hnonneg : 0 ≤ x (Fin.last r))
    (h8 : ∀ (q₀ : (Fin (r + 1 + s₀) → ℝ) →ₗ[ℝ] ℂ)
      (u : Fin (r + 1) → ℝ) (v : Fin s₀ → ℂ),
      (∀ i, q₀ (Pi.single i 1) = Fin.append (fun j ↦ (u j : ℂ)) v i) →
      (∀ i, (v i).im ≠ 0) →
      SphericalPrincipalSeriesUnitarizable (F := F₀) B₀ K₀ m₀ logA₀ roots₀ q₀ →
      ∃ q : A₀ →ₗ[ℝ] ℂ, (∀ H, (q H).im = 0) ∧
        (∀ i, e.equivFun (Complex.reLm.comp (q.comp cA)) i = u i) ∧
        SphericalPrincipalSeriesUnitarizable (F := F) B K m logA roots q)
    (hbad : 1 / 2 < x (Fin.last r) ∨ ∃ i : Fin r, 1 < x i.castSucc - x i.succ) :
    let h := complexifiedLieSubalgebra a
    let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    let P := IsKilling.rootSystem a
    let b := (exists_typeB_simple_coroot_pairings P e heB).choose
    ∀ (E Fneg : h.root → ℂ ⊗[ℝ] L)
      (_ht : ∀ γ, IsSl2Triple ((IsKilling.coroot γ.1 : h) : ℂ ⊗[ℝ] L) (E γ) (Fneg γ))
      (_he : ∀ γ, E γ ∈ rootSpace h (γ.1 : h → ℂ))
      (_hf : ∀ γ, Fneg γ ∈ rootSpace h (-(γ.1 : h → ℂ)))
      (Q : h.root → ℂ → Module.End ℂ CM[S,K,μ])
      (QD : h.root → ℂ → Module.End ℂ (Dual ℂ (ℂ ⊗[ℝ] L)))
      (T : (Dual ℝ a) → Module.End ℂ CM[S,K,μ]),
      (∀ γ (z : ℝ), 0 ≤ z → ∀ f, (Q γ (z : ℂ) f).toLinearMap = QD γ (z : ℂ) f.toLinearMap) →
      (∀ γ (z : ℝ), 0 ≤ z →
        let D := LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) ((2⁻¹ : ℂ) • (E γ - Fneg γ))
        (∀ f, -D.dualMap f = 0 → QD γ (z : ℂ) f = f) ∧
        (∀ f, -D.dualMap f = Complex.I • f →
          QD γ (z : ℂ) f = ((1 - (z : ℂ)) / (1 + (z : ℂ))) • f) ∧
        (∀ f, -D.dualMap f = -Complex.I • f →
          QD γ (z : ℂ) f = ((1 - (z : ℂ)) / (1 + (z : ℂ))) • f)) →
      (∀ (w₀ : P.weylGroup),
        (∀ β, b.IsPos β → ¬ b.IsPos (P.weylGroupToPerm w₀ β)) →
        ∀ q, (∀ β : b.support, 0 ≤ P.toLinearMap q (P.coroot β)) →
        w₀ • q = -q → ∀ x y, c.inner x (T q y) = star (c.inner y (T q x))) →
      (∀ (w₀ : P.weylGroup),
        (∀ β, b.IsPos β → ¬ b.IsPos (P.weylGroupToPerm w₀ β)) →
        ∀ (f : a.root ≃ h.root),
        (∀ (α : a.root) (X : a) (Z : h),
          (Z : ℂ ⊗[ℝ] L) = 1 ⊗ₜ[ℝ] (X : L) → (f α).1 Z = (α.1 X : ℂ)) →
        ∀ (uL lL : List b.support),
        wordProd P b uL * wordProd P b lL = w₀ →
        uL.length = (inversions P b (wordProd P b uL)).ncard →
        lL.length = (inversions P b (wordProd P b lL)).ncard →
        uL.length + lL.length = (inversions P b w₀).ncard →
        ∀ q, (∀ β : b.support, 0 ≤ P.toLinearMap q (P.coroot β)) →
        T q =
          ((reducedWeylFactors P b uL).map (fun v ↦
            Q (f v.1) ((P.toLinearMap q (P.coroot
              (P.weylGroupToPerm (wordProd P b lL)⁻¹ v.2)) : ℝ) : ℂ))).prod *
          ((reducedWeylFactors P b lL).map (fun v ↦
            Q (f v.1) ((P.toLinearMap q (P.coroot v.2) : ℝ) : ℂ))).prod) →
      (∀ (w₀ : P.weylGroup),
        (∀ β, b.IsPos β → ¬ b.IsPos (P.weylGroupToPerm w₀ β)) →
        ∀ ν : A₀ →ₗ[ℝ] ℂ, (∀ H, (ν H).im = 0) →
        (∀ β : b.support, 0 ≤ (ν (cA (P.coroot β))).re) →
        SphericalPrincipalSeriesUnitarizable (F := F) B K m logA roots ν →
        w₀ • (Complex.reLm.comp (ν.comp cA)) = -(Complex.reLm.comp (ν.comp cA)) ∧
          ∀ x, 0 ≤ c.inner x (T (Complex.reLm.comp (ν.comp cA)) x)) →
      ¬ SphericalPrincipalSeriesUnitarizable (F := F₀) B₀ K₀ m₀ logA₀ roots₀ ν₀ := by
  classical
  dsimp only
  let h := complexifiedLieSubalgebra a
  let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  let P := IsKilling.rootSystem a
  let hB := exists_typeB_simple_coroot_pairings P e heB
  let b := hB.choose
  let s := hB.choose_spec.choose
  have hpair := hB.choose_spec.choose_spec
  intro E Fneg ht he hf Q QD T hrestrict h13_rankone h13_adjoint h13_12 h13_10
  have hFPP := sphericalFPP_split_linear B K S a m logA roots cA b μ hbracket hfix c
    E Fneg ht he hf Q QD T hrestrict h13_rankone h13_adjoint h13_12 h13_10
  intro hu
  obtain ⟨q, hreal, hcoords, hunit⟩ := h8 ν₀ x z hcoordinates hz hu
  let qR := Complex.reLm.comp (q.comp cA)
  have hdom (β : b.support) : 0 ≤ (q (cA (P.coroot β))).re := by
    change 0 ≤ P.toLinearMap qR (P.coroot β)
    have hβ : s.symm (s β) = β := s.symm_apply_apply β
    rw [← hβ]
    refine Fin.lastCases ?_ (fun i ↦ ?_) (s β)
    · rw [hpair.2.2.2, hcoords]
      positivity
    · rw [hpair.2.2.1, hcoords, hcoords]
      exact sub_nonneg.mpr (horder i)
  have hdom' (H : A₀) (hH : H ∈ b.support.image (cA ∘ P.coroot)) : 0 ≤ (q H).re := by
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hH
    exact hdom ⟨β, hβ⟩
  have hbound := hFPP q hreal hdom' hunit
  rcases hbad with hlast | ⟨i, hgap⟩
  · have hb := hbound (cA (P.coroot (s.symm (Fin.last r))))
      (Finset.mem_image.mpr ⟨s.symm (Fin.last r), (s.symm (Fin.last r)).property, rfl⟩)
    change P.toLinearMap qR (P.coroot (s.symm (Fin.last r))) ≤ 1 at hb
    rw [hpair.2.2.2, hcoords] at hb
    linarith
  · have hb := hbound (cA (P.coroot (s.symm i.castSucc)))
      (Finset.mem_image.mpr ⟨s.symm i.castSucc, (s.symm i.castSucc).property, rfl⟩)
    change P.toLinearMap qR (P.coroot (s.symm i.castSucc)) ≤ 1 at hb
    rw [hpair.2.2.1, hcoords, hcoords] at hb
    exact (not_le_of_gt hgap) hb

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- A unitary original spherical constituent has largest real coordinate
at most n-1/2. The boundary remains permitted by this necessary condition.

Blueprint: unitary_shimura.orthogonal_spherical_bound
-/
theorem lemma146_first_real_coordinate_le
    {G F L A₀ F₀ M₀ : Type*} {r s₀ : ℕ} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [ChartedSpace F G] [LieGroup 𝓘(ℝ, F) ∞ G]
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [AddCommGroup A₀] [Module ℝ A₀] [Group M₀]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [FiniteDimensional ℝ F₀]
    [TopologicalSpace (splitOddOrthogonalGroup (r + 1 + s₀))]
    [ChartedSpace F₀ (splitOddOrthogonalGroup (r + 1 + s₀))]
    [LieGroup 𝓘(ℝ, F₀) ∞ (splitOddOrthogonalGroup (r + 1 + s₀))]
    (B K S : Subgroup G) (a : LieSubalgebra ℝ L)
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (m : B →* ↥(S ⊓ K)) (logA : B →* Multiplicative A₀)
    (roots : Finset (A₀ →ₗ[ℝ] ℝ)) (cA : a →ₗ[ℝ] A₀)
    (e : Basis (Fin (r + 1)) ℝ (Dual ℝ a))
    (heB : Set.range (IsKilling.rootSystem a).root = Langlands.RootData.rootSetB e)
    (μ : Representation ℂ K (ℂ ⊗[ℝ] L))
    (hbracket : ∀ k x y, μ k ⁅x,y⁆ = ⁅μ k x, μ k y⁆)
    (hfix : ∀ m : ↥(S ⊓ K), ∀ H : complexifiedLieSubalgebra a,
      μ (Subgroup.inclusion (inf_le_right : S ⊓ K ≤ K) m) (H : ℂ ⊗[ℝ] L) =
        (H : ℂ ⊗[ℝ] L))
    (c : InnerProductSpace.Core ℂ CM[S,K,μ])
    (B₀ K₀ : Subgroup (splitOddOrthogonalGroup (r + 1 + s₀)))
    (m₀ : B₀ →* M₀)
    (logA₀ : B₀ →* Multiplicative (Fin (r + 1 + s₀) → ℝ))
    (roots₀ : Finset ((Fin (r + 1 + s₀) → ℝ) →ₗ[ℝ] ℝ))
    (ν₀ : (Fin (r + 1 + s₀) → ℝ) →ₗ[ℝ] ℂ)
    (x : Fin (r + 1) → ℝ) (z : Fin s₀ → ℂ)
    (hcoordinates : ∀ i, ν₀ (Pi.single i 1) = Fin.append (fun j ↦ (x j : ℂ)) z i)
    (hz : ∀ i, (z i).im ≠ 0)
    (horder : ∀ i : Fin r, x i.succ ≤ x i.castSucc)
    (hnonneg : 0 ≤ x (Fin.last r))
    (h8 : ∀ (q₀ : (Fin (r + 1 + s₀) → ℝ) →ₗ[ℝ] ℂ)
      (u : Fin (r + 1) → ℝ) (v : Fin s₀ → ℂ),
      (∀ i, q₀ (Pi.single i 1) = Fin.append (fun j ↦ (u j : ℂ)) v i) →
      (∀ i, (v i).im ≠ 0) →
      SphericalPrincipalSeriesUnitarizable (F := F₀) B₀ K₀ m₀ logA₀ roots₀ q₀ →
      ∃ q : A₀ →ₗ[ℝ] ℂ, (∀ H, (q H).im = 0) ∧
        (∀ i, e.equivFun (Complex.reLm.comp (q.comp cA)) i = u i) ∧
        SphericalPrincipalSeriesUnitarizable (F := F) B K m logA roots q)
    :
    let h := complexifiedLieSubalgebra a
    let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    let P := IsKilling.rootSystem a
    let b := (exists_typeB_simple_coroot_pairings P e heB).choose
    ∀ (E Fneg : h.root → ℂ ⊗[ℝ] L)
      (_ht : ∀ γ, IsSl2Triple ((IsKilling.coroot γ.1 : h) : ℂ ⊗[ℝ] L) (E γ) (Fneg γ))
      (_he : ∀ γ, E γ ∈ rootSpace h (γ.1 : h → ℂ))
      (_hf : ∀ γ, Fneg γ ∈ rootSpace h (-(γ.1 : h → ℂ)))
      (Q : h.root → ℂ → Module.End ℂ CM[S,K,μ])
      (QD : h.root → ℂ → Module.End ℂ (Dual ℂ (ℂ ⊗[ℝ] L)))
      (T : (Dual ℝ a) → Module.End ℂ CM[S,K,μ]),
      (∀ γ (z : ℝ), 0 ≤ z → ∀ f, (Q γ (z : ℂ) f).toLinearMap = QD γ (z : ℂ) f.toLinearMap) →
      (∀ γ (z : ℝ), 0 ≤ z →
        let D := LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) ((2⁻¹ : ℂ) • (E γ - Fneg γ))
        (∀ f, -D.dualMap f = 0 → QD γ (z : ℂ) f = f) ∧
        (∀ f, -D.dualMap f = Complex.I • f →
          QD γ (z : ℂ) f = ((1 - (z : ℂ)) / (1 + (z : ℂ))) • f) ∧
        (∀ f, -D.dualMap f = -Complex.I • f →
          QD γ (z : ℂ) f = ((1 - (z : ℂ)) / (1 + (z : ℂ))) • f)) →
      (∀ (w₀ : P.weylGroup),
        (∀ β, b.IsPos β → ¬ b.IsPos (P.weylGroupToPerm w₀ β)) →
        ∀ q, (∀ β : b.support, 0 ≤ P.toLinearMap q (P.coroot β)) →
        w₀ • q = -q → ∀ x y, c.inner x (T q y) = star (c.inner y (T q x))) →
      (∀ (w₀ : P.weylGroup),
        (∀ β, b.IsPos β → ¬ b.IsPos (P.weylGroupToPerm w₀ β)) →
        ∀ (f : a.root ≃ h.root),
        (∀ (α : a.root) (X : a) (Z : h),
          (Z : ℂ ⊗[ℝ] L) = 1 ⊗ₜ[ℝ] (X : L) → (f α).1 Z = (α.1 X : ℂ)) →
        ∀ (uL lL : List b.support),
        wordProd P b uL * wordProd P b lL = w₀ →
        uL.length = (inversions P b (wordProd P b uL)).ncard →
        lL.length = (inversions P b (wordProd P b lL)).ncard →
        uL.length + lL.length = (inversions P b w₀).ncard →
        ∀ q, (∀ β : b.support, 0 ≤ P.toLinearMap q (P.coroot β)) →
        T q =
          ((reducedWeylFactors P b uL).map (fun v ↦
            Q (f v.1) ((P.toLinearMap q (P.coroot
              (P.weylGroupToPerm (wordProd P b lL)⁻¹ v.2)) : ℝ) : ℂ))).prod *
          ((reducedWeylFactors P b lL).map (fun v ↦
            Q (f v.1) ((P.toLinearMap q (P.coroot v.2) : ℝ) : ℂ))).prod) →
      (∀ (w₀ : P.weylGroup),
        (∀ β, b.IsPos β → ¬ b.IsPos (P.weylGroupToPerm w₀ β)) →
        ∀ ν : A₀ →ₗ[ℝ] ℂ, (∀ H, (ν H).im = 0) →
        (∀ β : b.support, 0 ≤ (ν (cA (P.coroot β))).re) →
        SphericalPrincipalSeriesUnitarizable (F := F) B K m logA roots ν →
        w₀ • (Complex.reLm.comp (ν.comp cA)) = -(Complex.reLm.comp (ν.comp cA)) ∧
          ∀ x, 0 ≤ c.inner x (T (Complex.reLm.comp (ν.comp cA)) x)) →
      SphericalPrincipalSeriesUnitarizable (F := F₀) B₀ K₀ m₀ logA₀ roots₀ ν₀ →
        x 0 ≤ (r + 1 + s₀ : ℕ) - (1 / 2 : ℝ) := by
  classical
  dsimp only
  let h := complexifiedLieSubalgebra a
  let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  let P := IsKilling.rootSystem a
  let b := (exists_typeB_simple_coroot_pairings P e heB).choose
  intro E Fneg ht he hf Q QD T hrestrict h13_rankone h13_adjoint h13_12 h13_10 hu
  by_contra hbound
  have hlarge : (r + 1 : ℕ) - (1 / 2 : ℝ) < x 0 := by
    have hs : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg s₀
    push_cast at hbound ⊢
    linarith
  have hbad : 1 / 2 < x (Fin.last r) ∨ ∃ i : Fin r, 1 < x i.castSucc - x i.succ := by
    exact (typeB_violation_of_first_coordinate_gt x hlarge).symm
  exact lemma146_original_orthogonal (F₀ := F₀) B K S a m logA roots cA e heB μ
    hbracket hfix c B₀ K₀ m₀ logA₀ roots₀ ν₀ x z hcoordinates hz horder hnonneg h8 hbad
    E Fneg ht he hf Q QD T hrestrict h13_rankone h13_adjoint h13_12 h13_10 hu

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.lemma146_original_orthogonal
#print axioms Langlands.RealCoveringGroups.lemma146_first_real_coordinate_le
