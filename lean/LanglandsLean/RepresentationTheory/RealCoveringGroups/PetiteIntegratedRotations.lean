import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteRotationRecovery
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothFiniteRepresentationUnits
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationTorusDescent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedCoverRotationKernel

/-!
# Petite rotations in the integrated graph

For a prescribed Lie algebra action, lift each compact rotation through the
graph covering. The rank-one recovery lemma identifies the represented
quarter rotation and proves the level bound. The period then holds in both
projections of the graph and hence in the covering group itself.

Home node: `unitary_shimura.petite_integrated_rotations`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

private theorem rotation_nat_mul {K : Type*} [Group K] (γ : ℝ → K) (h₀ : γ 0 = 1)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t) (n : ℕ) (t : ℝ) :
    γ ((n : ℝ) * t) = γ t ^ n := by
  induction n with
  | zero => simpa using h₀
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hadd, ih, pow_succ]

variable {E H K V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
  [T2Space K] [ConnectedSpace K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

local instance petiteGraphMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance petiteGraphRealEndAlgebra : Algebra ℝ (Module.End ℂ V) :=
  Algebra.compHom _ Complex.ofRealHom

local instance petiteGraphModelComplete : CompleteSpace E := FiniteDimensional.complete ℝ E

local instance petiteGraphTargetComplete : CompleteSpace F := FiniteDimensional.complete ℂ F

local instance petiteGraphEndFinite : FiniteDimensional ℝ (F →L[ℂ] F) :=
  FiniteDimensional.trans ℝ ℂ (F →L[ℂ] F)

set_option maxHeartbeats 1500000 in
/-- The graph integration of a Lie algebra action with the prescribed petite
generators has the required quarter actions and periods on the lifted rotations.

Blueprint: unitary_shimura.petite_integrated_rotations
-/
theorem exists_integrated_petite_quarter_rotations
    {ι N : Type*} [Group N] (hV : Module.Finite ℂ V) (e : V ≃ₗ[ℂ] F)
    (D : GroupLieAlgebra I K →ₗ⁅ℝ⁆ Module.End ℂ V)
    (γ : ι → ℝ → K) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h0 : ∀ i, γ i 0 = 1) (hadd : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hperiod : ∀ i, γ i (4 * Real.pi) = 1)
    (j : N →* K) (hj : Function.Injective j) (τ : Representation ℂ N V) (n : ι → N)
    (hn : ∀ i, j (n i) = γ i (Real.pi / 2))
    (A S : ι → Module.End ℂ V) (hA : ∀ i, A i * A i = -1) (hS : ∀ i, S i * S i = 1)
    (hAS : ∀ i, Commute (A i) (S i))
    (hD : ∀ i, D (rootCompactGenerator (I := I) (γ i) (h0 i)) =
      A i * (S i - (1 / 2 : ℂ) • 1))
    (hτ : ∀ i, τ (n i) = ((Real.sqrt 2 : ℂ) / 2) • (S i * (1 + A i))) :
    let d := LieGroups.unitsLieAlgebraEquiv.symm.toLieHom.comp
      (complexContinuousEndLieEquiv.symm.toLieHom.comp
        (((e.conjAlgEquiv ℂ).restrictScalars ℝ).toLieEquiv.toLieHom.comp D))
    ∃ C : LieGroups.LieHomomorphismGraphIntegration d,
      let J := 𝓘(ℝ, LieGroups.lieSubalgebraModelSubmodule (LieGroups.lieHomomorphismGraph d))
      ∃ (μ : Representation ℂ C.Carrier V) (hμ : IsSmoothFiniteRepresentation (I := J) hV μ)
        (η : ι → ℝ → C.Carrier) (hη₀ : ∀ i, η i 0 = 1),
        IsCoveringMap (C.sourceHom : C.Carrier → K) ∧
        (∀ x v, e (μ x v) = (C.targetHom x : F →L[ℂ] F) (e v)) ∧
        (∀ X, finiteRepresentationDifferential hV μ hμ X =
          D (LieGroups.homLieDifferential (I := J) (J := I) C.sourceHom X)) ∧
        ∀ i, ContMDiff 𝓘(ℝ, ℝ) J ∞ (η i) ∧
          (∀ s t, η i (s + t) = η i s * η i t) ∧
          (∀ t, C.sourceHom (η i t) = γ i t) ∧
          LieGroups.homLieDifferential (I := J) (J := I) C.sourceHom
            (rootCompactGenerator (I := J) (η i) (hη₀ i)) =
            rootCompactGenerator (I := I) (γ i) (h0 i) ∧
          μ (η i (Real.pi / 2)) = τ (n i) ∧
          (∀ z : ℂ, (imaginaryFiniteRepresentationDifferential hV μ hμ
            (rootCompactGenerator (I := J) (η i) (hη₀ i))).HasEigenvalue z → ‖z‖ ≤ 2) ∧
          η i (4 * Real.pi) = 1 := by
  intro d
  obtain ⟨C, μ, hμ, hcover, hact, hdiff⟩ :=
    exists_smoothFiniteRepresentation_on_graph (I := I) hV e D
  refine ⟨C, ?_⟩
  intro J
  let q := C.sourceHom
  let dq := LinearEquiv.ofBijective
    (LieGroups.homLieDifferential (I := J) (J := I) q).toLinearMap C.sourceDifferential_bijective
  let X (i : ι) := dq.symm (rootCompactGenerator (I := I) (γ i) (h0 i))
  let η (i : ι) (t : ℝ) := lieGroupExp (I := J) (t • X i)
  have hη (i : ι) : ContMDiff 𝓘(ℝ, ℝ) J ∞ (η i) := contMDiff_lieGroupExp_smul _
  have hη₀ (i : ι) : η i 0 = 1 := by
    change lieGroupExp (I := J) ((0 : ℝ) • X i) = 1
    rw [zero_smul, lieGroupExp_zero]
  have hηadd (i : ι) (s t : ℝ) : η i (s + t) = η i s * η i t := lieGroupExp_smul_add _ s t
  have hX (i : ι) : LieGroups.homLieDifferential (I := J) (J := I) q (X i) =
      rootCompactGenerator (I := I) (γ i) (h0 i) := dq.apply_symm_apply _
  have hZ (i : ι) : rootCompactGenerator (I := J) (η i) (hη₀ i) = X i := by
    rw [rootCompactGenerator_eq_mfderiv]
    exact mfderiv_lieGroupExp_smul_zero _
  have hproj (i : ι) (t : ℝ) : q (η i t) = γ i t := by
    change q (lieGroupExp (I := J) (t • X i)) = _
    rw [lieGroupExp_naturality q C.contMDiff_sourceHom]
    change lieGroupExp (I := I) (LieGroups.homLieDifferential (I := J) (J := I) q (t • X i)) = _
    rw [map_smul, hX, rootCompactGenerator_eq_mfderiv]
    exact (oneParameter_eq_lieGroupExp (hγ i) (h0 i) (hadd i) t).symm
  refine ⟨μ, hμ, η, hη₀, hcover, hact, hdiff, fun i ↦
    ⟨hη i, hηadd i, hproj i, by rw [hZ, hX], ?_⟩⟩
  have hDi : finiteRepresentationDifferential hV μ hμ (rootCompactGenerator (I := J) (η i) (hη₀ i)) =
      A i * (S i - (1 / 2 : ℂ) • 1) := by rw [hdiff, hZ, hX, hD]
  obtain ⟨hq, hlevel⟩ := petite_quarter_and_level_of_differential_eq hV μ hμ (η i) (hη i)
    (hη₀ i) (hηadd i) (A i) (S i) (hA i) (hS i) (hAS i) hDi
  have hquarter : μ (η i (Real.pi / 2)) = τ (n i) := hq.trans (hτ i).symm
  refine ⟨hquarter, hlevel, ?_⟩
  have ht : (4 : ℝ) * Real.pi = (8 : ℕ) * (Real.pi / 2) := by push_cast; ring
  have hn8 : n i ^ 8 = 1 := by
    apply hj
    rw [map_pow, hn, ← rotation_nat_mul (γ i) (h0 i) (hadd i), ← ht, hperiod, map_one]
  have hμ₁ : μ (η i (4 * Real.pi)) = μ 1 := by
    rw [ht, rotation_nat_mul (η i) (hη₀ i) (hηadd i), map_pow, hquarter, ← map_pow, hn8,
      map_one, map_one]
  have htarget : C.targetHom (η i (4 * Real.pi)) = C.targetHom 1 := by
    apply Units.ext
    apply ContinuousLinearMap.ext
    intro f
    obtain ⟨v, rfl⟩ := e.surjective f
    rw [← hact, ← hact, hμ₁]
  have hsource : q (η i (4 * Real.pi)) = q 1 := by rw [hproj, hperiod, map_one]
  exact C.presentation.injective (Prod.ext hsource htarget)

set_option maxHeartbeats 2700000 in
private theorem exists_petite_extension_of_rotation_control
    {ι N G EG HG L : Type*} [Group N] [Group G] [TopologicalSpace G] [Fintype L]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
    (hV : Module.Finite ℂ V) (e : V ≃ₗ[ℂ] F)
    (D : GroupLieAlgebra I K →ₗ⁅ℝ⁆ Module.End ℂ V)
    (γ : ι → ℝ → K) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h0 : ∀ i, γ i 0 = 1) (hadd : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hperiod : ∀ i, γ i (4 * Real.pi) = 1)
    (j : N →* K) (hj : Function.Injective j) (τ : Representation ℂ N V) (n : ι → N)
    (hn : ∀ i, j (n i) = γ i (Real.pi / 2)) (hnGen : Subgroup.closure (Set.range n) = ⊤)
    (A S : ι → Module.End ℂ V) (hA : ∀ i, A i * A i = -1) (hS : ∀ i, S i * S i = 1)
    (hAS : ∀ i, Commute (A i) (S i))
    (hD : ∀ i, D (rootCompactGenerator (I := I) (γ i) (h0 i)) =
      A i * (S i - (1 / 2 : ℂ) • 1))
    (hτ : ∀ i, τ (n i) = ((Real.sqrt 2 : ℂ) / 2) • (S i * (1 + A i)))
    (β : L → ι) (p : K →* G) (Φ : L → RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (Φ i))
    (hΦinj : ∀ i, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (Φ i) 1))
    (hproj : ∀ i t, p (γ (β i) t) = Φ i (sl2Rotation t))
    (hcomm : Pairwise fun i j ↦ ∀ s t : ℝ, Commute (γ (β i) s) (γ (β j) t))
    (hdiag : ∀ i j, j ≠ i → ∀ s t : ℝ, Commute (Φ j (sl2Rotation t)) (Φ i (sl2Diagonal s)))
    (hControl : (Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(Subgroup.closure (Set.range fun u : L × ℝ ↦ γ (β u.1) u.2)), K)) 1)) ∨
      (let d := LieGroups.unitsLieAlgebraEquiv.symm.toLieHom.comp
        (complexContinuousEndLieEquiv.symm.toLieHom.comp
          (((e.conjAlgEquiv ℂ).restrictScalars ℝ).toLieEquiv.toLieHom.comp D))
       ∀ (C : LieGroups.LieHomomorphismGraphIntegration d),
         let J := 𝓘(ℝ, LieGroups.lieSubalgebraModelSubmodule (LieGroups.lieHomomorphismGraph d))
         ∀ (η : L → ℝ → C.Carrier) (hη₀ : ∀ i, η i 0 = 1),
           IsCoveringMap (C.sourceHom : C.Carrier → K) →
           (∀ i, ContMDiff 𝓘(ℝ, ℝ) J ∞ (η i)) →
           (∀ i s t, η i (s + t) = η i s * η i t) →
           (∀ i, η i (4 * Real.pi) = 1) →
           (∀ i t, C.sourceHom (η i t) = γ (β i) t) →
           (∀ i, LieGroups.homLieDifferential (I := J) (J := I) C.sourceHom
             (rootCompactGenerator (I := J) (η i) (hη₀ i)) =
             rootCompactGenerator (I := I) (γ (β i)) (h0 (β i))) →
           C.sourceHom.ker ≤ Subgroup.closure (Set.range fun u : L × ℝ ↦ η u.1 u.2))) :
    ∃ (μ : Representation ℂ K V) (hμ : IsSmoothFiniteRepresentation (I := I) hV μ),
      μ.comp j = τ ∧ (∀ X, finiteRepresentationDifferential hV μ hμ X = D X) ∧
      ∀ i z, (imaginaryFiniteRepresentationDifferential hV μ hμ
        (rootCompactGenerator (I := I) (γ i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 2 := by
  obtain ⟨C, μ, hμ, η, hη₀, hcover, hact, hdiff, hrot⟩ :=
    exists_integrated_petite_quarter_rotations hV e D γ hγ h0 hadd hperiod j hj τ n hn
      A S hA hS hAS hD hτ
  let d := LieGroups.unitsLieAlgebraEquiv.symm.toLieHom.comp
    (complexContinuousEndLieEquiv.symm.toLieHom.comp
      (((e.conjAlgEquiv ℂ).restrictScalars ℝ).toLieEquiv.toLieHom.comp D))
  let EJ := LieGroups.lieSubalgebraModelSubmodule (LieGroups.lieHomomorphismGraph d)
  let J := 𝓘(ℝ, EJ)
  let q := C.sourceHom
  have hqLoc : IsLocalDiffeomorph J I ∞ q := C.isLocalDiffeomorph_sourceHom
  let : IsTopologicalGroup C.Carrier := topologicalGroup_of_lieGroup (I := J) (n := ∞)
  let : LocallyPathConnectedSpace C.Carrier := ChartedSpace.locallyPathConnectedSpace EJ C.Carrier
  let : PathConnectedSpace C.Carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  have hqc := LieGroups.isQuotientCoveringMap_hom_of_isLocalHomeomorph q hqLoc.isLocalHomeomorph
    C.sourceHom_surjective
  let r (i : L) : Multiplicative ℝ →* C.Carrier :=
    { toFun := fun t ↦ η (β i) t.toAdd
      map_one' := hη₀ (β i)
      map_mul' := (hrot (β i)).2.1 }
  have hqr (i : L) (t : ℝ) : q (r i (Multiplicative.ofAdd t)) = γ (β i) t :=
    (hrot (β i)).2.2.1 t
  have hT : (⨆ i, (q.comp (r i)).range) =
      Subgroup.closure (Set.range fun u : L × ℝ ↦ γ (β u.1) u.2) := by
    apply le_antisymm
    · refine iSup_le fun i ↦ ?_
      rintro _ ⟨t, rfl⟩
      exact Subgroup.subset_closure ⟨(i, t.toAdd), (hqr i t.toAdd).symm⟩
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨⟨i, t⟩, rfl⟩
      exact le_iSup (fun j ↦ (q.comp (r j)).range) i ⟨Multiplicative.ofAdd t, hqr i t⟩
  have hpair : Function.Injective (fun y ↦ (q y, μ.asGroupHom y)) := by
    intro x y h
    apply C.presentation.injective
    apply Prod.ext
    · exact congrArg (fun z : K × (Module.End ℂ V)ˣ ↦ z.1) h
    · apply Units.ext
      apply ContinuousLinearMap.ext
      intro f
      obtain ⟨v, rfl⟩ := e.surjective f
      have he : μ x = μ y := congrArg Units.val (congrArg Prod.snd h)
      change (C.targetHom x : F →L[ℂ] F) (e v) = (C.targetHom y : F →L[ℂ] F) (e v)
      rw [← hact, ← hact, he]
  have hπrot : Real.pi = Real.pi / 2 + Real.pi / 2 := by ring
  have hπproj (i : L) : q (r i (Multiplicative.ofAdd Real.pi)) = j (n (β i) ^ 2) := by
    rw [hqr, map_pow, hn, pow_two]
    conv_lhs => rw [hπrot, hadd]
  have hπact (i : L) : μ.asGroupHom (r i (Multiplicative.ofAdd Real.pi)) =
      τ.asGroupHom (n (β i) ^ 2) := by
    apply Units.ext
    change μ (η (β i) Real.pi) = τ (n (β i) ^ 2)
    rw [hπrot, (hrot (β i)).2.1, map_mul, (hrot (β i)).2.2.2.2.1, map_pow, pow_two]
  have hqrProj (i : L) (t : ℝ) :
      p (q (r i (Multiplicative.ofAdd t))) = Φ i (sl2Rotation t) := by
    rw [hqr, hproj]
  have hrCont (i : L) : Continuous (fun t : ℝ ↦ r i (Multiplicative.ofAdd t)) :=
    (hrot (β i)).1.continuous
  have hrPeriod (i : L) : r i (Multiplicative.ofAdd (4 * Real.pi)) = 1 :=
    (hrot (β i)).2.2.2.2.2.2
  have hrComm : Pairwise fun i j ↦ ∀ s t, Commute (q (r i s)) (q (r j t)) := by
    intro i j hij s t
    change Commute (q (r i (Multiplicative.ofAdd s.toAdd))) (q (r j (Multiplicative.ofAdd t.toAdd)))
    rw [hqr, hqr]
    exact hcomm hij _ _
  have hqInj : Function.Injective q := by
    rcases hControl with hπ | hker
    · exact injective_cover_of_commuting_rotation_endpoints q hqc μ.asGroupHom hpair p Φ
        hΦ hΦinj r hqrProj hrCont hrPeriod hrComm hdiag (by rwa [hT]) j hj τ.asGroupHom
        (fun i ↦ n (β i) ^ 2) hπproj hπact
    · have hk := hker C (η ∘ β) (fun i ↦ hη₀ (β i)) hcover (fun i ↦ (hrot (β i)).1)
        (fun i ↦ (hrot (β i)).2.1) hrPeriod (fun i ↦ (hrot (β i)).2.2.1)
        (fun i ↦ (hrot (β i)).2.2.2.1)
      have hrange : Subgroup.closure (Set.range fun u : L × ℝ ↦ η (β u.1) u.2) =
          ⨆ i, (r i).range := by
        apply le_antisymm
        · apply (Subgroup.closure_le _).mpr
          rintro _ ⟨⟨i, t⟩, rfl⟩
          exact le_iSup (fun j ↦ (r j).range) i ⟨Multiplicative.ofAdd t, rfl⟩
        · refine iSup_le fun i ↦ ?_
          rintro _ ⟨t, rfl⟩
          exact Subgroup.subset_closure ⟨(i, t.toAdd), rfl⟩
      have hk' : q.ker ≤ ⨆ i, (r i).range := by
        change q.ker ≤ Subgroup.closure (Set.range fun u : L × ℝ ↦ η (β u.1) u.2) at hk
        rwa [hrange] at hk
      obtain ⟨_, hEnd⟩ := compact_rotation_group_and_kernel_endpoints q hcover
        p Φ hΦ hΦinj r hqrProj hrCont hrPeriod hrComm hdiag
      exact injective_of_kernel_in_endpointSubgroup q μ.asGroupHom hpair j hj τ.asGroupHom
        (fun i ↦ r i (Multiplicative.ofAdd Real.pi)) (fun i ↦ n (β i) ^ 2)
        hπproj hπact ((le_inf hk' le_rfl).trans hEnd)
  have hqBij : Function.Bijective q := ⟨hqInj, C.sourceHom_surjective⟩
  let qe := MulEquiv.ofBijective q hqBij
  let qd := hqLoc.diffeomorphOfBijective hqBij
  have hqinv : ContMDiff I J ∞ qe.symm := by
    have he : (qe.symm : K → C.Carrier) = qd.symm := by
      funext y
      exact hqInj ((qe.apply_symm_apply y).trans (qd.apply_symm_apply y).symm)
    rw [he]
    exact qd.contMDiff_invFun
  let μK : Representation ℂ K V := μ.comp qe.symm.toMonoidHom
  have hμq (y : C.Carrier) : μK (q y) = μ y := by
    change μ (qe.symm (qe y)) = μ y
    rw [qe.symm_apply_apply]
  have hμK : IsSmoothFiniteRepresentation (I := I) hV μK :=
    (isSmoothFiniteRepresentation_iff_contMDiff hV μK e).mpr fun v ↦
      ((isSmoothFiniteRepresentation_iff_contMDiff hV μ e).mp hμ v).comp hqinv
  have hrestriction : μK.comp j = τ := by
    apply MonoidHom.eq_of_eqOn_dense hnGen
    rintro _ ⟨i, rfl⟩
    change μK (j (n i)) = τ (n i)
    rw [hn, ← (hrot i).2.2.1 (Real.pi / 2), hμq]
    exact (hrot i).2.2.2.2.1
  have hder (X : GroupLieAlgebra J C.Carrier) : finiteRepresentationDifferential hV μK hμK
      (LieGroups.homLieDifferential (I := J) (J := I) q X) =
      finiteRepresentationDifferential hV μ hμ X := by
    apply LinearMap.ext
    intro v
    apply e.injective
    rw [finiteRepresentationDifferential_apply, finiteRepresentationDifferential_apply,
      finiteOrbitDerivative_map hV μK e hμK, finiteOrbitDerivative_map hV μ e hμ]
    let g : K → F := fun y ↦ e (μK y v)
    have he : g ∘ q = fun y ↦ e (μ y v) := funext fun y ↦ by simp only [g, Function.comp_apply, hμq]
    rw [← he]
    have hg := ((isSmoothFiniteRepresentation_iff_contMDiff hV μK e).mp hμK v).mdifferentiableAt
      (x := (1 : K)) (by simp)
    exact (mfderiv_comp_apply_of_eq (f := q) (g := g) (1 : C.Carrier) hg
      (hqLoc.contMDiff.mdifferentiableAt (by simp)) (map_one q) X).symm
  have hDK (Y : GroupLieAlgebra I K) : finiteRepresentationDifferential hV μK hμK Y = D Y := by
    obtain ⟨X, rfl⟩ := C.sourceDifferential_bijective.surjective Y
    exact (hder X).trans (hdiff X)
  refine ⟨μK, hμK, hrestriction, hDK, fun i z hz ↦ ?_⟩
  let Z := rootCompactGenerator (I := J) (η i) (hη₀ i)
  have he := hder Z
  rw [show LieGroups.homLieDifferential (I := J) (J := I) q Z = _ from (hrot i).2.2.2.1] at he
  have hIm : imaginaryFiniteRepresentationDifferential hV μK hμK
      (rootCompactGenerator (I := I) (γ i) (h0 i)) =
      imaginaryFiniteRepresentationDifferential hV μ hμ Z := by
    ext v
    simp only [imaginaryFiniteRepresentationDifferential_apply]
    exact congrArg (fun u : V ↦ Complex.I • u) (LinearMap.congr_fun he v)
  exact (hrot i).2.2.2.2.2.1 z (hIm ▸ hz)

set_option maxHeartbeats 2300000 in
/-- Under the fundamental-group hypothesis for a subgroup generated by
commuting root rotations, the integrated action descends to the compact
group and extends the prescribed normalizer action.

Blueprint: unitary_shimura.petite_integrated_rotations
-/
theorem exists_petite_extension_of_lieHom_and_rotation_descent
    {ι N G EG HG L : Type*} [Group N] [Group G] [TopologicalSpace G] [Fintype L]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
    (hV : Module.Finite ℂ V) (e : V ≃ₗ[ℂ] F)
    (D : GroupLieAlgebra I K →ₗ⁅ℝ⁆ Module.End ℂ V)
    (γ : ι → ℝ → K) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h0 : ∀ i, γ i 0 = 1) (hadd : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hperiod : ∀ i, γ i (4 * Real.pi) = 1)
    (j : N →* K) (hj : Function.Injective j) (τ : Representation ℂ N V) (n : ι → N)
    (hn : ∀ i, j (n i) = γ i (Real.pi / 2)) (hnGen : Subgroup.closure (Set.range n) = ⊤)
    (A S : ι → Module.End ℂ V) (hA : ∀ i, A i * A i = -1) (hS : ∀ i, S i * S i = 1)
    (hAS : ∀ i, Commute (A i) (S i))
    (hD : ∀ i, D (rootCompactGenerator (I := I) (γ i) (h0 i)) =
      A i * (S i - (1 / 2 : ℂ) • 1))
    (hτ : ∀ i, τ (n i) = ((Real.sqrt 2 : ℂ) / 2) • (S i * (1 + A i)))
    (β : L → ι) (p : K →* G) (Φ : L → RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (Φ i))
    (hΦinj : ∀ i, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (Φ i) 1))
    (hproj : ∀ i t, p (γ (β i) t) = Φ i (sl2Rotation t))
    (hcomm : Pairwise fun i j ↦ ∀ s t : ℝ, Commute (γ (β i) s) (γ (β j) t))
    (hdiag : ∀ i j, j ≠ i → ∀ s t : ℝ, Commute (Φ j (sl2Rotation t)) (Φ i (sl2Diagonal s)))
    (hπ : Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(Subgroup.closure (Set.range fun u : L × ℝ ↦ γ (β u.1) u.2)), K)) 1)) :
    ∃ (μ : Representation ℂ K V) (hμ : IsSmoothFiniteRepresentation (I := I) hV μ),
      μ.comp j = τ ∧ (∀ X, finiteRepresentationDifferential hV μ hμ X = D X) ∧
      ∀ i z, (imaginaryFiniteRepresentationDifferential hV μ hμ
        (rootCompactGenerator (I := I) (γ i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 2 :=
  exists_petite_extension_of_rotation_control hV e D γ hγ h0 hadd hperiod j hj τ n hn hnGen A S hA hS hAS hD hτ
    β p Φ hΦ hΦinj hproj hcomm hdiag (Or.inl hπ)

set_option maxHeartbeats 2500000 in
/-- The petite extension descends for a compact Cartan-fixed group when
the commuting rotation tangents span their common Lie centralizer.

Blueprint: unitary_shimura.petite_integrated_rotations
-/
theorem exists_petite_extension_of_lieHom_and_cartan_fixed_rotations
    {ι N G EG HG L : Type*} [Group N] [Group G] [TopologicalSpace G] [Fintype L]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G] [LieGroup IG ∞ G]
    [BoundarylessManifold IG G] [BoundarylessManifold I K] [CompactSpace K]
    [FiniteDimensional ℝ (GroupLieAlgebra IG G)] [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra IG G)]
    (hV : Module.Finite ℂ V) (e : V ≃ₗ[ℂ] F)
    (D : GroupLieAlgebra I K →ₗ⁅ℝ⁆ Module.End ℂ V)
    (γ : ι → ℝ → K) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h0 : ∀ i, γ i 0 = 1) (hadd : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hperiod : ∀ i, γ i (4 * Real.pi) = 1)
    (j : N →* K) (hj : Function.Injective j) (τ : Representation ℂ N V) (n : ι → N)
    (hn : ∀ i, j (n i) = γ i (Real.pi / 2)) (hnGen : Subgroup.closure (Set.range n) = ⊤)
    (A S : ι → Module.End ℂ V) (hA : ∀ i, A i * A i = -1) (hS : ∀ i, S i * S i = 1)
    (hAS : ∀ i, Commute (A i) (S i))
    (hD : ∀ i, D (rootCompactGenerator (I := I) (γ i) (h0 i)) =
      A i * (S i - (1 / 2 : ℂ) • 1))
    (hτ : ∀ i, τ (n i) = ((Real.sqrt 2 : ℂ) / 2) • (S i * (1 + A i)))
    (β : L → ι) (p : K →* G) (Φ : L → RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (Φ i))
    (hΦinj : ∀ i, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (Φ i) 1))
    (hproj : ∀ i t, p (γ (β i) t) = Φ i (sl2Rotation t))
    (hcomm : Pairwise fun i j ↦ ∀ s t : ℝ, Commute (γ (β i) s) (γ (β j) t))
    (hdiag : ∀ i j, j ≠ i → ∀ s t : ℝ, Commute (Φ j (sl2Rotation t)) (Φ i (sl2Diagonal s)))
    (hp : ContMDiff I IG ∞ p)
    (hpD : Function.Injective (LieGroups.homLieDifferential (I := I) (J := IG) p))
    (θ : GroupLieAlgebra IG G ≃ₗ⁅ℝ⁆ GroupLieAlgebra IG G) (hθ : IsCartanInvolution θ)
    (hfix : ∀ X : GroupLieAlgebra I K,
      θ (LieGroups.homLieDifferential (I := I) (J := IG) p X) =
        LieGroups.homLieDifferential (I := I) (J := IG) p X)
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (ρ : G →* Rˣ) (hρ : ContMDiff IG 𝓘(ℝ, R) ∞ ρ)
    (hρD : Function.Injective (LieGroups.homLieDifferential (I := IG) (J := 𝓘(ℝ, R)) ρ))
    (hcent : ∀ X : GroupLieAlgebra I K,
      (∀ i, ⁅rootCompactGenerator (I := I) (γ (β i)) (h0 (β i)), X⁆ = 0) ↔
      X ∈ Submodule.span ℝ (Set.range fun i ↦ rootCompactGenerator (I := I)
        (γ (β i)) (h0 (β i)))) :
    ∃ (μ : Representation ℂ K V) (hμ : IsSmoothFiniteRepresentation (I := I) hV μ),
      μ.comp j = τ ∧ (∀ X, finiteRepresentationDifferential hV μ hμ X = D X) ∧
      ∀ i z, (imaginaryFiniteRepresentationDifferential hV μ hμ
        (rootCompactGenerator (I := I) (γ i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 2 := by
  apply exists_petite_extension_of_rotation_control hV e D γ hγ h0 hadd hperiod j hj τ n hn hnGen A S hA hS hAS hD hτ
    β p Φ hΦ hΦinj hproj hcomm hdiag
  right
  intro d C J η hη₀ hCover hη hηadd hηper hηproj hηdiff
  exact ker_le_lifted_rotationSubgroup_of_cartan_fixed C.sourceHom C.contMDiff_sourceHom
    hCover C.sourceHom_surjective C.sourceDifferential_bijective.injective p hp hpD θ hθ hfix
    ρ hρ hρD η hη hη₀ hηadd (4 * Real.pi) (by positivity) hηper
    (fun i j hij s t ↦ by rw [hηproj, hηproj]; exact hcomm hij s t)
    (fun X ↦ by simpa only [hηdiff] using hcent X)

end Langlands.RealCoveringGroups
