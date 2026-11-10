import LanglandsLean.RepresentationTheory.RealCoveringGroups.OddTypeBStronglyOrthogonal
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealCompactRootReflection
import LanglandsLean.AlgebraicGroups.RootData.ShortRootDifferences

/-!
# Original odd-B noncompact short-coroot comparison

Home node: unitary_shimura.original_ideal_exceptional_comparisons.
Only the original compact group acts on the original ideal.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

local instance originalIdealOddShortCorootRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

private theorem odd_ideal_rootEquiv_to_realCartan
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [IsKilling ℂ (ℂ ⊗[ℝ] L)]
    (a b : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
    (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (hbc : complexifiedLieSubalgebra b = (complexifiedLieSubalgebra a).map c.toLieHom) :
    ∃ f : a.root ≃ (complexifiedLieSubalgebra b).root,
      (∀ i, ((IsKilling.coroot (f i).1 : complexifiedLieSubalgebra b) : ℂ ⊗[ℝ] L) =
        c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot i.1 : a) : L))) ∧
      (∀ i j, (IsKilling.rootSystem a).pairingIn ℤ i j =
        (IsKilling.rootSystem (complexifiedLieSubalgebra b)).pairingIn ℤ (f i) (f j)) ∧
      ∀ i, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
        ((IsKilling.rootSystem (complexifiedLieSubalgebra b)).posRootForm ℤ).rootLength (f i) := by
  let aC := complexifiedLieSubalgebra a
  let : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let t := aC.map c.toLieHom
  let : t.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  obtain ⟨f, _, hcor, hpair, hlen⟩ := exists_cayleyCartan_rootEquiv_preserves_length a c
  have hresult (d : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) (hd : d = t) [d.IsCartanSubalgebra] :
      ∃ g : a.root ≃ d.root,
        (∀ i, ((IsKilling.coroot (g i).1 : d) : ℂ ⊗[ℝ] L) =
          c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot i.1 : a) : L))) ∧
        (∀ i j, (IsKilling.rootSystem a).pairingIn ℤ i j =
          (IsKilling.rootSystem d).pairingIn ℤ (g i) (g j)) ∧
        ∀ i, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
          ((IsKilling.rootSystem d).posRootForm ℤ).rootLength (g i) := by
    subst d
    exact ⟨f, hcor, hpair, hlen⟩
  exact hresult (complexifiedLieSubalgebra b) hbc

private theorem odd_ideal_root_sub_eq_of_pairingIn_eq
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [IsKilling ℂ (ℂ ⊗[ℝ] L)]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (b : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) [b.IsCartanSubalgebra]
    (f : a.root ≃ b.root)
    (hpair : ∀ i j, (IsKilling.rootSystem a).pairingIn ℤ i j =
      (IsKilling.rootSystem b).pairingIn ℤ (f i) (f j))
    (i j k : a.root)
    (hsub : (IsKilling.rootSystem a).root k =
      (IsKilling.rootSystem a).root i - (IsKilling.rootSystem a).root j) :
    ((f k).1 : b →ₗ[ℂ] ℂ) = ((f i).1 : b →ₗ[ℂ] ℂ) - ((f j).1 : b →ₗ[ℂ] ℂ) := by
  let P := IsKilling.rootSystem a
  let Q := IsKilling.rootSystem b
  let D : b →ₗ[ℂ] ℂ := (f k).1 - ((f i).1 : b →ₗ[ℂ] ℂ) + ((f j).1 : b →ₗ[ℂ] ℂ)
  have hzero (r : a.root) : D (Q.coroot (f r)) = 0 := by
    have hz : P.pairingIn ℤ k r = P.pairingIn ℤ i r - P.pairingIn ℤ j r := by
      apply FaithfulSMul.algebraMap_injective ℤ ℝ
      rw [map_sub, P.algebraMap_pairingIn, P.algebraMap_pairingIn, P.algebraMap_pairingIn]
      exact LinearMap.congr_fun hsub (IsKilling.coroot r.1)
    change Q.pairing (f k) (f r) - Q.pairing (f i) (f r) + Q.pairing (f j) (f r) = 0
    rw [← Q.algebraMap_pairingIn ℤ (f k) (f r),
      ← Q.algebraMap_pairingIn ℤ (f i) (f r),
      ← Q.algebraMap_pairingIn ℤ (f j) (f r),
      ← hpair k r, ← hpair i r, ← hpair j r, hz, map_sub]
    ring
  have hle : Submodule.span ℂ (Set.range Q.coroot) ≤ D.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q, rfl⟩
    obtain ⟨r, rfl⟩ := f.surjective q
    exact hzero r
  have hD : D = 0 := by
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← RootPairing.IsRootSystem.span_coroot_eq_top (P := Q)]
    exact hle
  have hid : D = ((f k).1 : b →ₗ[ℂ] ℂ) -
      (((f i).1 : b →ₗ[ℂ] ℂ) - ((f j).1 : b →ₗ[ℂ] ℂ)) := by
    dsimp only [D]
    abel
  exact sub_eq_zero.mp (hid.symm.trans hD)

private theorem odd_ideal_noncompact_of_coroot_eq
    {V : Type*} [LieRing V] [LieAlgebra ℂ V] [FiniteDimensional ℂ V] [IsKilling ℂ V]
    (b d : LieSubalgebra ℂ V) [b.IsCartanSubalgebra] [d.IsCartanSubalgebra]
    (hbd : b = d) (α : b.root) (β : d.root)
    (hcor : ((IsKilling.coroot α.1 : b) : V) = ((IsKilling.coroot β.1 : d) : V))
    (θ : V ≃ₗ⁅ℂ⁆ V) (hNC : ∀ z ∈ rootSpace b (α.1 : b → ℂ), θ z = -z) :
    ∀ z ∈ rootSpace d (β.1 : d → ℂ), θ z = -z := by
  subst d
  have hEq : α = β := by
    apply (IsKilling.rootSystem b).coroot.injective
    exact Subtype.ext hcor
  subst β
  exact hNC

variable {EG HG G EK HK K A : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  [T2Space K] [CompactSpace K] [ConnectedSpace K]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

local notation "L" => GroupLieAlgebra IG G

local instance originalIdealOddShortCorootTargetFinite : FiniteDimensional ℝ L := by
  change FiniteDimensional ℝ EG
  infer_instance

variable (p : K →* G) (hp : ContMDiff IK IG ∞ p)
  (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
  (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
  (hpf : ∀ k, θ (p k) = p k)
  (hrange : LinearMap.range (LieGroups.homLieHom p hp).toLinearMap =
    (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule)
  (Q : LieIdeal ℝ (GroupLieAlgebra IG G)) [IsKilling ℝ Q] [LieAlgebra.IsSemisimple ℝ Q]
  (θQ : Q ≃ₗ⁅ℝ⁆ Q) (hCartan : IsCartanInvolution θQ)
  (hθincl : ∀ X : Q, (θQ X : GroupLieAlgebra IG G) =
    mulAutDifferential θ hs hi (X : GroupLieAlgebra IG G))
  (a : LieSubalgebra ℝ Q) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Q]
  [(IsKilling.rootSystem a).IsIrreducible]
  (ha : ∀ H : a, θQ (H : Q) = -(H : Q))
  (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Q)
  (hφ : ∀ α, φ α ≠ 0)
  (he : ∀ α, φ α sl2E ∈ weightSpace Q (α.1 : a → ℝ))
  (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θQ (φ α X))
  (b : LieSubalgebra ℝ Q) [b.IsCartanSubalgebra]
  (hcent : ∀ X : fixedLieSubalgebra θQ,
    (∀ Y ∈ b ⊓ fixedLieSubalgebra θQ, ⁅(X : Q), Y⁆ = 0) ↔ (X : Q) ∈ b)

set_option maxHeartbeats 1500000 in
include hp hρ hρi hs hi hpf hrange hCartan hθincl ha hφ he hτ hcent in
/-- Every noncompact strictly short coroot in odd B is conjugate up to sign
by the original compact group to an original normalized split generator.

Blueprint: unitary_shimura.original_ideal_exceptional_comparisons
-/
theorem exists_compact_ideal_conjugates_odd_b_noncompact_short_coroot
    (hbStable : ∀ X ∈ b, θQ X ∈ b)
    {J : Type*} [Fintype J] [Nonempty J]
    (coords : Module.Basis ((J × Fin 2) ⊕ Unit) ℝ (Module.Dual ℝ a))
    (scale : ℝ) (hscale : 0 < scale)
    (hform : ∀ i j, ((IsKilling.rootSystem a).posRootForm ℤ).form (coords i) (coords j) =
      if i = j then scale else 0)
    (hroots : Set.range (IsKilling.rootSystem a).root = Langlands.RootData.rootSetB coords) :
    let bC := complexifiedLieSubalgebra b
    let : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    let : IsKilling ℂ (ℂ ⊗[ℝ] Q) := isKilling_complexification
    ∀ η : bC.root,
      (∀ X ∈ rootSpace bC (η.1 : bC → ℂ), complexificationLieEquiv θQ X = -X) →
      (∃ ξ, ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength η <
        ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength ξ) →
      ∃ (α : a.root) (k : K) (d : Q ≃ₗ⁅ℝ⁆ Q),
        (∀ X : Q, (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L)) ∧
        (((IsKilling.coroot η.1 : bC) : ℂ ⊗[ℝ] Q) =
            complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) ∨
          ((IsKilling.coroot η.1 : bC) : ℂ ⊗[ℝ] Q) =
            -complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α))) := by
  classical
  intro bC _ _
  let ϑC := complexificationLieEquiv θQ
  let Z (j : a.root) := normalizedRootGenerator (φ j)
  obtain ⟨S, s, hsMem, _, hS, hker, hsShort, _⟩ :=
    exists_stronglyOrthogonal_family_with_short_of_rootSetB_odd
      a coords scale hscale hform hroots
  let j := s
  have hj : j ∈ S := hsMem
  obtain ⟨c, b₁, hb₁, hsum, hBC, _, hc, hstable₁, hfix, _⟩ :=
    exists_cayley_realCartan_fixes_commonRootKernel a θQ ha S hS φ
      (fun j _ ↦ hφ j) (fun j _ ↦ he j) (fun j _ ↦ hτ j)
  let : b₁.IsCartanSubalgebra := hb₁
  have hbT : b₁.toSubmodule = Submodule.span ℝ (Z '' (↑S : Set a.root)) := by
    rw [hker, Submodule.map_bot, bot_sup_eq] at hsum
    exact hsum
  have hcentral (x : fixedLieSubalgebra θQ) :
      (∀ y ∈ b₁ ⊓ fixedLieSubalgebra θQ, ⁅(x : Q), y⁆ = 0) ↔ (x : Q) ∈ b₁ := by
    constructor
    · intro hx
      have hn : (x : Q) ∈ b₁.normalizer := by
        apply (b₁.mem_normalizer_iff (x : Q)).mpr
        intro y hy
        have hyT : y ∈ Submodule.span ℝ (Z '' (↑S : Set a.root)) := hbT ▸ hy
        have hyB : y ∈ (b₁ ⊓ fixedLieSubalgebra θQ).toSubmodule := hfix.symm ▸ hyT
        rw [hx y hyB]
        exact b₁.zero_mem
      rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hn
    · intro hx y hy
      have hyB : y ∈ b₁ := (show y ∈ b₁ ∧ y ∈ fixedLieSubalgebra θQ from hy).1
      exact congrArg Subtype.val (trivial_lie_zero b₁ b₁ ⟨_, hx⟩ ⟨_, hyB⟩)
  let aC := complexifiedLieSubalgebra a
  let : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let t := aC.map c.toLieHom
  let : t.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  have hstablet (z : t) : ϑC (z : ℂ ⊗[ℝ] Q) ∈ t := by
    change ϑC (z : ℂ ⊗[ℝ] Q) ∈ (complexifiedLieSubalgebra a).map c.toLieHom
    rw [← hBC]
    exact complexificationLieEquiv_mem_complexifiedLieSubalgebra b₁ θQ hstable₁
      (by rw [hBC]; exact z.property)
  obtain ⟨f₀, _, hcor₀, _, _⟩ := exists_cayleyCartan_rootEquiv_preserves_length a c
  let β := f₀ j
  have hcor : ((IsKilling.coroot β.1 : t) : ℂ ⊗[ℝ] Q) = Complex.I ⊗ₜ[ℝ] Z j :=
    (hcor₀ j).trans (hc j hj).1
  obtain ⟨_, hNC, _⟩ := noncompact_imaginary_root_of_normalized_cayley a θQ hCartan.1
    ha j (φ j) (hφ j) (he j) (hτ j) c (hc j hj).2 β (hcor₀ j) hstablet
  obtain ⟨u, dU, hdU, huMap⟩ := exists_compact_maps_ideal_fundamentalCartan
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hCartan hθincl b₁ b hcentral hcent
  let AC := complexificationLieEquiv dU
  have hcomm (X : Q) : θQ (dU X) = dU (θQ X) := by
    apply Subtype.ext
    rw [hθincl, hdU, hdU]
    change LieGroups.homLieDifferential (I := IG) (J := IG) θ.toMonoidHom
      (LieGroups.lieAdjoint (I := IG) (p u) (X : L)) = _
    rw [LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs]
    change LieGroups.lieAdjoint (I := IG) (θ (p u))
        (mulAutDifferential θ hs hi (X : L)) =
      LieGroups.lieAdjoint (I := IG) (p u) (θQ X : L)
    rw [hpf u, ← hθincl]
  have hcommC (z : ℂ ⊗[ℝ] Q) : ϑC (AC z) = AC (ϑC z) :=
    complexificationLieEquiv_commutes θQ dU hcomm z
  let t' := t.map AC.toLieHom
  let : t'.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv t AC
  have hMap : t' = bC := calc
    t' = (complexifiedLieSubalgebra b₁).map AC.toLieHom :=
      congrArg (fun d : LieSubalgebra ℂ (ℂ ⊗[ℝ] Q) ↦ d.map AC.toLieHom) hBC.symm
    _ = complexifiedLieSubalgebra (b₁.map dU.toLieHom) :=
      (complexifiedLieSubalgebra_map_lieEquiv b₁ dU).symm
    _ = bC := congrArg complexifiedLieSubalgebra huMap
  obtain ⟨F, hcorF, hspace, hlenF⟩ := exists_rootEquiv_of_complexCartan_map t AC
  have hstable : ∀ z : t', ϑC (z : ℂ ⊗[ℝ] Q) ∈ t' := by
    intro z
    let w : ℂ ⊗[ℝ] Q := z
    change ϑC w ∈ t'
    have hw : w ∈ bC := hMap ▸ (show w ∈ t' from z.property)
    exact hMap.symm ▸ complexificationLieEquiv_mem_complexifiedLieSubalgebra b θQ hbStable hw
  have hNC' : ∀ z ∈ rootSpace t' ((F β).1 : t' → ℂ), ϑC z = -z := by
    intro z hz
    obtain ⟨x, rfl⟩ := AC.surjective z
    change ϑC (AC x) = -AC x
    rw [hcommC, hNC x ((hspace β x).mp hz), map_neg]
  let c' := c.trans AC
  have hbc : bC = aC.map c'.toLieHom := by
    calc
      bC = t' := hMap.symm
      _ = (aC.map c.toLieHom).map AC.toLieHom := rfl
      _ = aC.map c'.toLieHom := by
        ext z
        constructor
        · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨c x, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨f, hcorf, hpairf, hlenf⟩ :=
    odd_ideal_rootEquiv_to_realCartan a b c' hbc
  have hcs : ((IsKilling.coroot (f j).1 : bC) : ℂ ⊗[ℝ] Q) =
      AC (Complex.I ⊗ₜ[ℝ] Z j) := by
    rw [hcorf]
    change AC (c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : Q))) = _
    rw [(hc j hj).1]
  have hNCs : ∀ z ∈ rootSpace bC ((f j).1 : bC → ℂ), ϑC z = -z := by
    apply odd_ideal_noncompact_of_coroot_eq t' bC hMap (F β) (f j) ?_ ϑC hNC'
    exact (hcorF β).trans ((congrArg AC hcor).trans hcs.symm)
  have hfixed₁ (x : Q) (hx : x ∈ b₁) : θQ x = x := by
    have hxT : x ∈ Submodule.span ℝ (Z '' (↑S : Set a.root)) := hbT ▸ hx
    have hxF : x ∈ (b₁ ⊓ fixedLieSubalgebra θQ).toSubmodule := hfix.symm ▸ hxT
    exact (mem_fixedLieSubalgebra θQ x).mp
      (show x ∈ b₁ ∧ x ∈ fixedLieSubalgebra θQ from hxF).2
  have hfixedReal (x : Q) (hx : x ∈ b) : θQ x = x := by
    have hxM : x ∈ b₁.map dU.toLieHom := huMap.symm ▸ hx
    obtain ⟨y, hy, hyx⟩ := hxM
    rw [← hyx]
    change θQ (dU y) = dU y
    rw [hcomm, hfixed₁ y hy]
  have hfixedC (z : bC) : ϑC (z : ℂ ⊗[ℝ] Q) = z := by
    obtain ⟨hr, hi⟩ := (mem_complexifiedLieSubalgebra_iff b (z : ℂ ⊗[ℝ] Q)).mp z.property
    calc
      ϑC (z : ℂ ⊗[ℝ] Q) = ϑC ((1 : ℂ) ⊗ₜ[ℝ] complexificationPart Complex.reLm z +
          Complex.I ⊗ₜ[ℝ] complexificationPart Complex.imLm z) :=
        congrArg ϑC (complexification_eq_parts (z : ℂ ⊗[ℝ] Q))
      _ = (1 : ℂ) ⊗ₜ[ℝ] complexificationPart Complex.reLm z +
          Complex.I ⊗ₜ[ℝ] complexificationPart Complex.imLm z := by
        change complexificationLieEquiv θQ _ = _
        simp only [map_add, complexificationLieEquiv_tmul, hfixedReal _ hr, hfixedReal _ hi]
      _ = z := (complexification_eq_parts (z : ℂ ⊗[ℝ] Q)).symm
  let P := IsKilling.rootSystem a
  let R := IsKilling.rootSystem bC
  let B := P.posRootForm ℤ
  have hjshort : ∃ ξ : a.root, B.rootLength j < B.rootLength ξ := by
    obtain ⟨ξ, _, hξ⟩ := hsShort
    exact ⟨ξ, hξ⟩
  intro η hηNC hηshort
  obtain ⟨r, rfl⟩ := f.surjective η
  have hrshort : ∃ ξ : a.root, B.rootLength r < B.rootLength ξ := by
    obtain ⟨ξ, hξ⟩ := hηshort
    obtain ⟨q, rfl⟩ := f.surjective ξ
    refine ⟨q, ?_⟩
    rw [hlenf r, hlenf q]
    exact hξ
  by_cases hrj : r = j
  · refine ⟨j, u, dU, hdU, Or.inl ?_⟩
    simpa only [hrj] using hcs
  by_cases hneg : P.root j = -P.root r
  · have hroot : P.root r = -P.root j := by rw [hneg, neg_neg]
    have hr : r = P.reflectionPerm j j := P.root.injective (by
      rw [P.root_reflectionPerm, P.reflection_apply_self]
      exact hroot)
    have hcorNeg : (IsKilling.coroot r.1 : a) = -(IsKilling.coroot j.1 : a) := by
      change P.coroot r = -P.coroot j
      rw [hr, P.coroot_reflectionPerm, P.coreflection_apply_self]
    have hresult : ((IsKilling.coroot (f r).1 : bC) : ℂ ⊗[ℝ] Q) =
        -AC (Complex.I ⊗ₜ[ℝ] Z j) := by
      rw [hcorf r, hcorNeg]
      change c' ((1 : ℂ) ⊗ₜ[ℝ] (-((IsKilling.coroot j.1 : a) : Q))) = _
      rw [TensorProduct.tmul_neg, map_neg, ← hcorf j]
      exact congrArg Neg.neg hcs
    exact ⟨j, u, dU, hdU, Or.inr hresult⟩
  obtain ⟨δ, hδ, hδj, hjδ⟩ :=
    Langlands.RootData.exists_difference_root_of_short_roots_of_rootSetB
      P B coords scale hscale
        (fun i k ↦ by by_cases h : i = k <;> simpa [h] using hform i k)
        hroots j r hjshort hrshort (Ne.symm hrj) hneg
  have hdiff := odd_ideal_root_sub_eq_of_pairingIn_eq a bC f hpairf j r δ hδ
  have hδjZ : P.pairingIn ℤ δ j = 2 := by
    have h := (P.algebraMap_pairingIn ℤ δ j).trans hδj
    change (P.pairingIn ℤ δ j : ℝ) = 2 at h
    exact_mod_cast h
  have hjδZ : P.pairingIn ℤ j δ = 1 := by
    have h := (P.algebraMap_pairingIn ℤ j δ).trans hjδ
    change (P.pairingIn ℤ j δ : ℝ) = 1 at h
    exact_mod_cast h
  have hδjC : (f δ).1 (IsKilling.coroot (f j).1) = 2 := by
    change R.pairing (f δ) (f j) = 2
    rw [← R.algebraMap_pairingIn ℤ, ← hpairf δ j, hδjZ]
    norm_num
  have hjδC : (f j).1 (IsKilling.coroot (f δ).1) = 1 := by
    change R.pairing (f j) (f δ) = 1
    rw [← R.algebraMap_pairingIn ℤ, ← hpairf j δ, hjδZ]
    norm_num
  obtain ⟨v, dV, hdV, hvcor⟩ :=
    exists_compact_ideal_conjugates_noncompact_coroots_of_difference
      p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hCartan hθincl b hfixedC
        (f j) (f r) (f δ) hdiff hδjC hjδC hNCs hηNC
  let d := dU.trans dV
  have hd (X : Q) : (d X : L) = LieGroups.lieAdjoint (I := IG) (p (v * u)) (X : L) := by
    change (dV (dU X) : L) = _
    rw [hdV, hdU, map_mul, LieGroups.lieAdjoint_mul, ContinuousLinearMap.comp_apply]
  refine ⟨j, v * u, d, hd, Or.inl ?_⟩
  have hcomp : complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] Z j) =
      complexificationLieEquiv dV (AC (Complex.I ⊗ₜ[ℝ] Z j)) := by
    simp only [d, AC, complexificationLieEquiv_tmul]
    rfl
  exact hvcor.symm.trans ((congrArg (complexificationLieEquiv dV) hcs).trans hcomp.symm)

end Langlands.RealCoveringGroups
