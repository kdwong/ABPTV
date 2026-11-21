import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedCoverRotationKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationTorusDescent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LiftedSelfCentralizingCompactRoots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedCompactGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalIntegratedRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneLiftedRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.StronglyOrthogonalRotations
import Mathlib.RepresentationTheory.Irreducible

/-!
# Descent of the normalized pseudospherical action

The graph projection is a smooth isomorphism under the hypotheses on the
chosen commuting rotations. The resulting action on the original compact
group restricts to the prescribed Cartan representation.
-/

noncomputable section

open scoped ContDiff Manifold
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {EG HG G E : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B M : Subgroup G}
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}

local notation "K̃[" c "," t "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)

variable {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]
  [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]]
  [CompactSpace K̃[C, θ]] [ConnectedSpace K̃[C, θ]]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance compactExtensionMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance compactExtensionAmbientFinite : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
  {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
  {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
  {γ : a.root → ℝ → K̃[C, θ]}
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {V F : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

local instance compactExtensionRealEndAlgebra : Algebra ℝ (Module.End ℂ V) :=
  Algebra.compHom _ Complex.ofRealHom

local instance compactExtensionSpaceComplete : CompleteSpace F := FiniteDimensional.complete ℂ F

local instance compactExtensionEndFinite : FiniteDimensional ℝ (F →L[ℂ] F) :=
  FiniteDimensional.trans ℝ ℂ (F →L[ℂ] F)

omit [BoundarylessManifold IG G] [T2Space G] [IsTopologicalGroup E] [T2Space E]
  [FiniteDimensional ℝ EK] [IK.Boundaryless] [ConnectedSpace K̃[C, θ]]
  [IsKilling ℝ (GroupLieAlgebra IG G)] [IsTriangularizable ℝ a (GroupLieAlgebra IG G)] in
/-- If the projected endpoints generate the finite Cartan and an endpoint
squares to the covering involution, the endpoints generate its full preimage.

Blueprint: unitary_shimura.pseudospherical_conditional_compact_extension
-/
theorem prescribedRootElements_generate_of_projected_generate
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
      C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
    (hgen : Subgroup.closure (Set.range fun α ↦ (preimageCover C M).proj
      (prescribedRootElements hR α)) = ⊤)
    (hz : ∃ α, prescribedRootElements hR α ^ 2 = (preimageCover C M).z) :
    Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤ := by
  let Q := preimageCover C M
  let U := Subgroup.closure (Set.range (prescribedRootElements hR))
  have hmap : U.map Q.proj = ⊤ := by
    change (Subgroup.closure (Set.range (prescribedRootElements hR))).map Q.proj = ⊤
    rw [MonoidHom.map_closure, ← Set.range_comp]
    exact hgen
  obtain ⟨α, hα⟩ := hz
  have hzU : Q.z ∈ U :=
    hα ▸ U.pow_mem (Subgroup.subset_closure ⟨α, rfl⟩) 2
  apply top_unique
  intro m _
  have hm : Q.proj m ∈ U.map Q.proj := by rw [hmap]; exact Subgroup.mem_top _
  obtain ⟨x, hx, heq⟩ := hm
  rcases (Q.same_fibre_iff m x).mp heq.symm with h | h
  · exact h.symm ▸ hx
  · exact h.symm ▸ U.mul_mem hzU hx

/-- A representation whose restriction to a subgroup is irreducible is itself
irreducible.

Blueprint: unitary_shimura.pseudospherical_cartan_compact_extension
-/
theorem isIrreducible_of_restriction {H K W : Type*} [Group H] [Group K]
    [AddCommGroup W] [Module ℂ W] (μ : Representation ℂ K W) (j : H →* K)
    [Representation.IsIrreducible (μ.comp j)] : Representation.IsIrreducible μ := by
  let : Nontrivial (Subrepresentation μ) := ⟨⟨⊥, ⊤, fun h ↦
    bot_ne_top (α := Subrepresentation (μ.comp j)) (Subrepresentation.toSubmodule_injective
      (congrArg (fun U : Subrepresentation μ ↦ U.toSubmodule) h))⟩⟩
  constructor
  intro U
  let U' : Subrepresentation (μ.comp j) :=
    ⟨U.toSubmodule, fun m ↦ U.apply_mem_toSubmodule (j m)⟩
  rcases eq_bot_or_eq_top U' with h | h
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (congrArg (fun T : Subrepresentation (μ.comp j) ↦ T.toSubmodule) h))
  · exact Or.inr (Subrepresentation.toSubmodule_injective
      (congrArg (fun T : Subrepresentation (μ.comp j) ↦ T.toSubmodule) h))

set_option maxHeartbeats 3400000 in
private theorem exists_pseudospherical_compact_extension_aux
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
      C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (hp : IsCoveringMap (C.proj : E → G))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (b : (IsKilling.rootSystem a).Base)
    (hV : Module.Finite ℂ V) (e : V ≃ₗ[ℂ] F)
    (δ : Representation ℂ (C.preimage M) V) (hg : (preimageCover C M).IsGenuine δ)
    (hps : IsPseudosphericalMType hR δ)
    (D : GroupLieAlgebra IK K̃[C, θ] →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hsimple : ∀ α ∈ b.support,
      D (compactRootVectors hR α) = pseudosphericalEndpointOperator δ (prescribedRootElements hR α))
    {ι : Type*} [Fintype ι] (β : ι → a.root)
    (hfi : ∀ i, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f (β i)) 1))
    (hcomm : Pairwise fun i j ↦ ∀ s t, Commute (γ (β i) s) (γ (β j) t))
    (hdiag : ∀ i j, j ≠ i → ∀ s t : ℝ,
      Commute (f (β j) (sl2Rotation t)) (f (β i) (sl2Diagonal s)))
    (hControl : Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(Subgroup.closure (Set.range fun u : ι × ℝ ↦ γ (β u.1) u.2)), K̃[C, θ])) 1) ∨
      (ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype) ∧
        IsCartanInvolution (mulAutDifferential θ hθ hθi) ∧
        ∀ X : GroupLieAlgebra IK K̃[C, θ], (∀ i, ⁅compactRootVectors hR (β i), X⁆ = 0) ↔
          X ∈ Submodule.span ℝ (Set.range fun i ↦ compactRootVectors hR (β i))))
    (hM : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤) :
    ∃ (μ : Representation ℂ K̃[C, θ] V) (hμ : IsSmoothFiniteRepresentation (I := IK) hV μ),
      μ.comp (coveredCartanInclusion hR) = δ ∧ Representation.IsIrreducible μ ∧
      (∀ X, finiteRepresentationDifferential hV μ hμ X = D X) ∧
      HasRepresentationLevelAtMost hV μ hμ (compactRootVectors hR) (1 / 2) := by
  obtain ⟨S, μ, hμ, η, h₀, hcover, hact, hdiff, hrot⟩ :=
    exists_integrated_normalized_pseudospherical_rotations hR f hf hdf hp ha ρ hρ hρi
      hAcomm b hV e δ hg hps D hsimple
  let d := LieGroups.unitsLieAlgebraEquiv.symm.toLieHom.comp
    (complexContinuousEndLieEquiv.symm.toLieHom.comp
      (((e.conjAlgEquiv ℂ).restrictScalars ℝ).toLieEquiv.toLieHom.comp D))
  let EU := LieGroups.lieSubalgebraModelSubmodule (LieGroups.lieHomomorphismGraph d)
  let IU := 𝓘(ℝ, EU)
  let q := S.sourceHom
  have hqLoc : IsLocalDiffeomorph IU IK ∞ q := S.isLocalDiffeomorph_sourceHom
  let : IsTopologicalGroup S.Carrier := topologicalGroup_of_lieGroup (I := IU) (n := ∞)
  let : LocallyPathConnectedSpace S.Carrier := ChartedSpace.locallyPathConnectedSpace EU S.Carrier
  let : PathConnectedSpace S.Carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  have hqc := LieGroups.isQuotientCoveringMap_hom_of_isLocalHomeomorph q hqLoc.isLocalHomeomorph
    S.sourceHom_surjective
  let r (i : ι) : Multiplicative ℝ →* S.Carrier :=
    { toFun := fun t ↦ η (β i) t.toAdd
      map_one' := h₀ (β i)
      map_mul' := (hrot (β i)).2.1 }
  have hproj (i : ι) (t : ℝ) : q (r i (Multiplicative.ofAdd t)) = γ (β i) t :=
    (hrot (β i)).2.2.1 t
  have hS : (⨆ i, (q.comp (r i)).range) =
      Subgroup.closure (Set.range fun u : ι × ℝ ↦ γ (β u.1) u.2) := by
    apply le_antisymm
    · apply iSup_le
      rintro i _ ⟨s, rfl⟩
      exact Subgroup.subset_closure ⟨(i, s.toAdd), (hproj i s.toAdd).symm⟩
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨⟨i, t⟩, rfl⟩
      exact le_iSup (fun j ↦ (q.comp (r j)).range) i ⟨Multiplicative.ofAdd t, hproj i t⟩
  have hpair : Function.Injective (fun y ↦ (q y, μ.asGroupHom y)) := by
    intro x y h
    apply S.presentation.injective
    apply Prod.ext
    · change q x = q y
      exact congrArg (fun z : K̃[C, θ] × (Module.End ℂ V)ˣ ↦ z.1) h
    · apply Units.ext
      apply ContinuousLinearMap.ext
      intro w
      obtain ⟨v, rfl⟩ := e.surjective w
      have hxy : μ x = μ y := congrArg Units.val (congrArg Prod.snd h)
      change (S.targetHom x : F →L[ℂ] F) (e v) = (S.targetHom y : F →L[ℂ] F) (e v)
      rw [← hact, ← hact, hxy]
  have hj : Function.Injective (coveredCartanInclusion hR) := by
    intro x y h
    exact Subtype.ext (congrArg (fun k : K̃[C, θ] ↦ (k : E)) h)
  let p := C.proj.comp (K̃[C, θ]).subtype
  have hpr (i : ι) (t : ℝ) : p (q (r i (Multiplicative.ofAdd t))) = f (β i) (sl2Rotation t) := by
    rw [hproj]
    have h := (hR.2.2.2.2.2 (β i)).2.1
    exact congrFun (h.project_eq_map_sl2Rotation (hR.2.2.2.2.2 (β i)).1.1
      (f (β i)) (hf (β i)) (hdf (β i))) t
  have hrComm : Pairwise fun i j ↦ ∀ s t, Commute (q (r i s)) (q (r j t)) := by
    intro i j hij s t
    change Commute (q (r i (Multiplicative.ofAdd s.toAdd)))
      (q (r j (Multiplicative.ofAdd t.toAdd)))
    rw [hproj, hproj]
    exact hcomm hij s.toAdd t.toAdd
  let m := prescribedRootElements hR ∘ β
  have hprEnd (i : ι) : q (r i (Multiplicative.ofAdd Real.pi)) = coveredCartanInclusion hR (m i) :=
    (hproj i Real.pi).trans (Subtype.ext rfl)
  have hactEnd (i : ι) : μ.asGroupHom (r i (Multiplicative.ofAdd Real.pi)) = δ.asGroupHom (m i) :=
    Units.ext (hrot (β i)).2.2.2.2.2.1
  have hqi : Function.Injective q := by
    rcases hControl with hπ | ⟨hi, hCartan, hcentral⟩
    · exact injective_cover_of_commuting_rotation_endpoints q hqc μ.asGroupHom hpair
        p (f ∘ β) (fun i ↦ hf (β i)) hfi r hpr
        (fun i ↦ (hrot (β i)).1.continuous) (fun i ↦ (hrot (β i)).2.2.2.2.2.2.2)
        hrComm hdiag (by rwa [hS]) (coveredCartanInclusion hR) hj δ.asGroupHom m hprEnd hactEnd
    · let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
      let : Finite p.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
      let : Finite ρ.ker := by rw [ρ.ker_eq_bot_iff.mpr hρi]; infer_instance
      let dp := LieGroups.homLieDifferential (I := IK) (J := IG) p
      have hpD : Function.Injective dp := injective_mfderiv_of_finite_ker p hi
      have hfix (X : GroupLieAlgebra IK K̃[C, θ]) : mulAutDifferential θ hθ hθi (dp X) = dp X := by
        have hrange := range_mfderiv_preimage_cartanFixedSubgroup θ C hθ hθi hp hi
        have hmem : dp X ∈ (fixedLieSubalgebra (mulAutDifferential θ hθ hθi)).toSubmodule := by
          rw [← hrange]
          exact ⟨X, rfl⟩
        exact (mem_fixedLieSubalgebra _ _).mp hmem
      let c (i : ι) := η (β i)
      have hc (i : ι) : ContMDiff 𝓘(ℝ, ℝ) IU ∞ (c i) := (hrot (β i)).1
      have hc₀ (i : ι) : c i 0 = 1 := h₀ (β i)
      have hcd (i : ι) : LieGroups.homLieDifferential (I := IU) (J := IK) q
          (rootCompactGenerator (I := IU) (c i) (hc₀ i)) = compactRootVectors hR (β i) :=
        (hrot (β i)).2.2.2.1
      have hker := ker_le_lifted_rotationSubgroup_of_cartan_fixed q S.contMDiff_sourceHom
        hcover S.sourceHom_surjective S.sourceDifferential_bijective.injective p hi hpD
        (mulAutDifferential θ hθ hθi) hCartan hfix ρ hρ
        (injective_mfderiv_of_finite_ker ρ hρ) c hc hc₀ (fun i ↦ (hrot (β i)).2.1)
        (4 * Real.pi) (by positivity) (fun i ↦ (hrot (β i)).2.2.2.2.2.2.2)
        (fun i j hij s t ↦ hrComm hij (Multiplicative.ofAdd s) (Multiplicative.ofAdd t))
        (fun X ↦ by simpa only [hcd] using hcentral X)
      have hT : Subgroup.closure (Set.range fun u : ι × ℝ ↦ c u.1 u.2) = ⨆ i, (r i).range := by
        apply le_antisymm
        · refine (Subgroup.closure_le _).mpr ?_
          rintro _ ⟨⟨i, t⟩, rfl⟩
          exact le_iSup (fun j ↦ (r j).range) i ⟨Multiplicative.ofAdd t, rfl⟩
        · refine iSup_le ?_
          rintro i _ ⟨t, rfl⟩
          exact Subgroup.subset_closure ⟨(i, t.toAdd), rfl⟩
      obtain ⟨_, hEnd⟩ := compact_rotation_group_and_kernel_endpoints q hcover
        p (f ∘ β) (fun i ↦ hf (β i)) hfi r hpr (fun i ↦ (hc i).continuous)
        (fun i ↦ (hrot (β i)).2.2.2.2.2.2.2) hrComm hdiag
      exact injective_of_kernel_in_endpointSubgroup q μ.asGroupHom hpair
        (coveredCartanInclusion hR) hj δ.asGroupHom (fun i ↦ r i (Multiplicative.ofAdd Real.pi))
        m hprEnd hactEnd ((le_inf (hT ▸ hker) le_rfl).trans hEnd)
  have hqbij : Function.Bijective q := ⟨hqi, S.sourceHom_surjective⟩
  let qe := MulEquiv.ofBijective q hqbij
  let qd := hqLoc.diffeomorphOfBijective hqbij
  have hqiSmooth : ContMDiff IK IU ∞ qe.symm := by
    have he : (qe.symm : K̃[C, θ] → S.Carrier) = qd.symm := by
      funext y
      exact hqi ((qe.apply_symm_apply y).trans (qd.apply_symm_apply y).symm)
    rw [he]
    exact qd.contMDiff_invFun
  let μ₀ : Representation ℂ K̃[C, θ] V := μ.comp qe.symm.toMonoidHom
  have hμq (y : S.Carrier) : μ₀ (q y) = μ y := by
    change μ (qe.symm (qe y)) = μ y
    rw [qe.symm_apply_apply]
  have hμ₀ : IsSmoothFiniteRepresentation (I := IK) hV μ₀ :=
    (isSmoothFiniteRepresentation_iff_contMDiff hV μ₀ e).mpr fun v ↦
      ((isSmoothFiniteRepresentation_iff_contMDiff hV μ e).mp hμ v).comp hqiSmooth
  have hCartan : μ₀.comp (coveredCartanInclusion hR) = δ := by
    apply MonoidHom.eq_of_eqOn_dense hM
    rintro _ ⟨α, rfl⟩
    change μ₀ (coveredCartanInclusion hR (prescribedRootElements hR α)) = _
    rw [show coveredCartanInclusion hR (prescribedRootElements hR α) = γ α Real.pi from Subtype.ext rfl,
      ← (hrot α).2.2.1 Real.pi, hμq]
    exact (hrot α).2.2.2.2.2.1
  have hder (X : GroupLieAlgebra IU S.Carrier) :
      finiteRepresentationDifferential hV μ₀ hμ₀
        (LieGroups.homLieDifferential (I := IU) (J := IK) q X) =
      finiteRepresentationDifferential hV μ hμ X := by
    apply LinearMap.ext
    intro v
    apply e.injective
    rw [finiteRepresentationDifferential_apply, finiteRepresentationDifferential_apply,
      finiteOrbitDerivative_map hV μ₀ e hμ₀, finiteOrbitDerivative_map hV μ e hμ]
    let g : K̃[C, θ] → F := fun y ↦ e (μ₀ y v)
    have hEq : g ∘ q = fun y ↦ e (μ y v) := funext fun y ↦ by simp only [g, Function.comp_apply, hμq]
    rw [← hEq]
    have hg₀ := ((isSmoothFiniteRepresentation_iff_contMDiff hV μ₀ e).mp hμ₀ v).mdifferentiableAt
      (x := (1 : K̃[C, θ])) (by simp)
    exact (mfderiv_comp_apply_of_eq (f := q) (g := g) (1 : S.Carrier) hg₀
      (hqLoc.contMDiff.mdifferentiableAt (by simp)) (map_one q) X).symm
  have hD (Y : GroupLieAlgebra IK K̃[C, θ]) : finiteRepresentationDifferential hV μ₀ hμ₀ Y = D Y := by
    obtain ⟨X, rfl⟩ := S.sourceDifferential_bijective.surjective Y
    exact (hder X).trans (hdiff X)
  refine ⟨μ₀, hμ₀, hCartan, ?_, hD, ⟨by norm_num, fun α w hw ↦ ?_⟩⟩
  · let : Representation.IsIrreducible (μ₀.comp (coveredCartanInclusion hR)) :=
      hCartan.symm ▸ hps.1
    exact isIrreducible_of_restriction μ₀ (coveredCartanInclusion hR)
  · rcases hrot α with ⟨_, _, _, hZ, _, _, hlevel, _⟩
    let Z := rootCompactGenerator (I := IU) (η α) (h₀ α)
    have h' := hder Z
    rw [hZ] at h'
    have hIm : imaginaryFiniteRepresentationDifferential hV μ₀ hμ₀ (compactRootVectors hR α) =
        imaginaryFiniteRepresentationDifferential hV μ hμ Z := by
      ext v
      simp only [imaginaryFiniteRepresentationDifferential_apply]
      exact congrArg (fun u : V ↦ Complex.I • u) (LinearMap.congr_fun h' v)
    apply hlevel w
    rwa [← hIm]

/-- The prescribed genuine pseudospherical action extends to the original
compact covering group under the stated infinitesimal, rotation and Cartan
generation hypotheses.

Blueprint: unitary_shimura.pseudospherical_conditional_compact_extension
-/
theorem exists_pseudospherical_compact_extension_of_commuting_rotations
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
      C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (hp : IsCoveringMap (C.proj : E → G))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (b : (IsKilling.rootSystem a).Base)
    (hV : Module.Finite ℂ V) (e : V ≃ₗ[ℂ] F)
    (δ : Representation ℂ (C.preimage M) V) (hg : (preimageCover C M).IsGenuine δ)
    (hps : IsPseudosphericalMType hR δ)
    (D : GroupLieAlgebra IK K̃[C, θ] →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hsimple : ∀ α ∈ b.support,
      D (compactRootVectors hR α) = pseudosphericalEndpointOperator δ (prescribedRootElements hR α))
    {ι : Type*} [Fintype ι] (β : ι → a.root)
    (hfi : ∀ i, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f (β i)) 1))
    (hcomm : Pairwise fun i j ↦ ∀ s t, Commute (γ (β i) s) (γ (β j) t))
    (hdiag : ∀ i j, j ≠ i → ∀ s t : ℝ,
      Commute (f (β j) (sl2Rotation t)) (f (β i) (sl2Diagonal s)))
    (hπ : Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(Subgroup.closure (Set.range fun u : ι × ℝ ↦ γ (β u.1) u.2)), K̃[C, θ])) 1))
    (hM : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤) :
    ∃ (μ : Representation ℂ K̃[C, θ] V) (hμ : IsSmoothFiniteRepresentation (I := IK) hV μ),
      μ.comp (coveredCartanInclusion hR) = δ ∧ Representation.IsIrreducible μ ∧
      (∀ X, finiteRepresentationDifferential hV μ hμ X = D X) ∧
      HasRepresentationLevelAtMost hV μ hμ (compactRootVectors hR) (1 / 2) :=
  exists_pseudospherical_compact_extension_aux hR f hf hdf hp ha ρ hρ hρi hAcomm b hV e
    δ hg hps D hsimple β hfi hcomm hdiag (Or.inl hπ) hM

set_option maxHeartbeats 1000000 in
/-- A pairwise strongly orthogonal family suffices for the rotation
hypotheses in compact descent.

Blueprint: unitary_shimura.pseudospherical_conditional_compact_extension
-/
theorem exists_pseudospherical_compact_extension_of_stronglyOrthogonal_roots
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
      C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (hp : IsCoveringMap (C.proj : E → G))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (b : (IsKilling.rootSystem a).Base)
    (hV : Module.Finite ℂ V) (e : V ≃ₗ[ℂ] F)
    (δ : Representation ℂ (C.preimage M) V) (hg : (preimageCover C M).IsGenuine δ)
    (hps : IsPseudosphericalMType hR δ)
    (D : GroupLieAlgebra IK K̃[C, θ] →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hsimple : ∀ α ∈ b.support,
      D (compactRootVectors hR α) = pseudosphericalEndpointOperator δ (prescribedRootElements hR α))
    {ι : Type*} [Fintype ι] (β : ι → a.root)
    (hβ : Pairwise fun i j ↦ (IsKilling.rootSystem a).IsStronglyOrthogonal (β i) (β j))
    (hπ : Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(Subgroup.closure (Set.range fun u : ι × ℝ ↦ γ (β u.1) u.2)), K̃[C, θ])) 1))
    (hM : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤) :
    ∃ (μ : Representation ℂ K̃[C, θ] V) (hμ : IsSmoothFiniteRepresentation (I := IK) hV μ),
      μ.comp (coveredCartanInclusion hR) = δ ∧ Representation.IsIrreducible μ ∧
      (∀ X, finiteRepresentationDifferential hV μ hμ X = D X) ∧
      HasRepresentationLevelAtMost hV μ hμ (compactRootVectors hR) (1 / 2) := by
  apply exists_pseudospherical_compact_extension_of_commuting_rotations
    hR f hf hdf hp ha ρ hρ hρi hAcomm b hV e δ hg hps D hsimple β ?_ ?_ ?_ hπ hM
  · intro i x y hxy
    apply sl2TangentLieEquiv.injective
    apply sl2Hom_injective_of_ne_zero (φ (β i)) (hR.2.2.2.2.2 (β i)).1.2.1
    exact (hdf (β i) x).symm.trans (hxy.trans (hdf (β i) y))
  · intro i j hij
    exact (normalizedRootRotations_commute_of_stronglyOrthogonal
      hR f hf hdf hp ha ρ hρ hρi (hβ hij)).1
  · intro i j hij s t
    exact (normalizedRootRotations_commute_of_stronglyOrthogonal
      hR f hf hdf hp ha ρ hρ hρi (hβ hij)).2 t s

omit [IsTopologicalGroup E] [T2Space E] [FiniteDimensional ℝ EK] [IK.Boundaryless]
  [ConnectedSpace K̃[C, θ]] [IsKilling ℝ (GroupLieAlgebra IG G)]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)] in
set_option maxHeartbeats 1200000 in
/-- When the lifted endpoints generate the finite Cartan, a nongenuine
pseudospherical Cartan representation extends trivially to the compact group.

Blueprint: unitary_shimura.pseudospherical_conditional_compact_extension
-/
theorem exists_pseudospherical_compact_extension_of_nongenuine
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
      C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (hV : Module.Finite ℂ V) (δ : Representation ℂ (C.preimage M) V)
    (hng : ¬ (preimageCover C M).IsGenuine δ) (hps : IsPseudosphericalMType hR δ)
    (hM : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤) :
    ∃ (μ : Representation ℂ K̃[C, θ] V) (hμ : IsSmoothFiniteRepresentation (I := IK) hV μ),
      μ.comp (coveredCartanInclusion hR) = δ ∧ Representation.IsIrreducible μ ∧
      HasRepresentationLevelAtMost hV μ hμ (compactRootVectors hR) 0 := by
  let Q := preimageCover C M
  let : Representation.IsIrreducible δ := hps.1
  let T : δ.IntertwiningMap δ :=
    ⟨δ Q.z, fun m ↦ by
      change δ Q.z * δ m = δ m * δ Q.z
      rw [← map_mul, ← map_mul, Q.z_central]⟩
  have hT : T + 1 ≠ 0 := by
    intro h
    apply hng
    intro v
    have hv := congrArg (fun S : δ.IntertwiningMap δ ↦ S v) h
    change δ Q.z v + v = 0 at hv
    exact eq_neg_of_add_eq_zero_left hv
  have hsurj :=
    (Representation.IsIrreducible.surjective_or_eq_zero (T + 1)).resolve_right hT
  have hz : δ Q.z = 1 := by
    ext v
    obtain ⟨w, rfl⟩ := hsurj v
    change δ Q.z (δ Q.z w + w) = δ Q.z w + w
    have hsq : δ Q.z (δ Q.z w) = w := by
      change (δ Q.z * δ Q.z) w = w
      rw [← map_mul, Q.z_mul_z, map_one, Module.End.one_apply]
    rw [map_add, hsq, add_comm]
  have hm (α : a.root) : δ (prescribedRootElements hR α) = 1 := by
    apply (not_hasEigenvalue_neg_one_iff_eq_one _ ?_).mp (hps.2 α)
    rw [← map_pow]
    rcases prescribedRootElements_sq_eq_one_or_kernel hR α (f α) (hf α) (hdf α) with h | h
    · rw [h, map_one]
    · exact (congrArg δ h).trans hz
  have hδ : ∀ m, δ m = 1 := by
    have hle : Subgroup.closure (Set.range (prescribedRootElements hR)) ≤ δ.ker :=
      (Subgroup.closure_le _).mpr (by rintro _ ⟨α, rfl⟩; exact hm α)
    rw [hM] at hle
    exact fun m ↦ hle (Subgroup.mem_top m)
  let μ := Representation.trivial ℂ K̃[C, θ] V
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  have hμ : IsSmoothFiniteRepresentation (I := IK) hV μ := by
    apply (isSmoothFiniteRepresentation_iff_contMDiff hV μ e).mpr
    intro v
    change ContMDiff IK _ ∞ (fun _ : K̃[C, θ] ↦ e v)
    exact contMDiff_const
  have hres : μ.comp (coveredCartanInclusion hR) = δ := by
    apply MonoidHom.ext
    intro m
    exact (hδ m).symm
  have : Representation.IsIrreducible (μ.comp (coveredCartanInclusion hR)) := hres.symm ▸ hps.1
  refine ⟨μ, hμ, hres, isIrreducible_of_restriction μ (coveredCartanInclusion hR),
    le_rfl, fun α w hw ↦ ?_⟩
  have hγ := (hR.2.2.2.2.2 α).2.1
  have hd : finiteRepresentationDifferential hV μ hμ (compactRootVectors hR α) = 0 :=
    finiteRepresentationDifferential_eq_zero_of_trivial_curve hV μ hμ (γ α) hγ.1 hγ.2.1
      (fun _ ↦ rfl)
  obtain ⟨v, hv, hvne⟩ := hw.exists_hasEigenvector
  have h := (Module.End.mem_eigenspace_iff.mp hv).symm
  change w • v = Complex.I • finiteRepresentationDifferential hV μ hμ (compactRootVectors hR α) v at h
  rw [hd, LinearMap.zero_apply, smul_zero] at h
  rw [(smul_eq_zero.mp h).resolve_right hvne, norm_zero]

set_option maxHeartbeats 1600000 in
/-- A prescribed infinitesimal action for genuine types gives existence and
uniqueness of the compact extension under the rotation and Cartan hypotheses.

Blueprint: unitary_shimura.pseudospherical_conditional_compact_extension
-/
theorem existsUnique_pseudospherical_compact_extension_of_infinitesimal_action
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
      C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (b : (IsKilling.rootSystem a).Base)
    (hV : Module.Finite ℂ V) (e : V ≃ₗ[ℂ] F)
    (δ : Representation ℂ (C.preimage M) V) (hps : IsPseudosphericalMType hR δ)
    (hLie : (preimageCover C M).IsGenuine δ →
      ∃ D : GroupLieAlgebra IK K̃[C, θ] →ₗ⁅ℝ⁆ Module.End ℂ V, ∀ α ∈ b.support,
        D (compactRootVectors hR α) =
          pseudosphericalEndpointOperator δ (prescribedRootElements hR α))
    {ι : Type*} [Fintype ι] (β : ι → a.root)
    (hβ : Pairwise fun i j ↦ (IsKilling.rootSystem a).IsStronglyOrthogonal (β i) (β j))
    (hπ : Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(Subgroup.closure (Set.range fun u : ι × ℝ ↦ γ (β u.1) u.2)), K̃[C, θ])) 1))
    (hM : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤) :
    ∃! μ : Representation ℂ K̃[C, θ] V,
      ∃ hμ : IsSmoothFiniteRepresentation (I := IK) hV μ,
        μ.comp (coveredCartanInclusion hR) = δ ∧ Representation.IsIrreducible μ ∧
        HasRepresentationLevelAtMost hV μ hμ (compactRootVectors hR) (1 / 2) := by
  classical
  have hex : ∃ (μ : Representation ℂ K̃[C, θ] V) (hμ : IsSmoothFiniteRepresentation (I := IK) hV μ),
      μ.comp (coveredCartanInclusion hR) = δ ∧ Representation.IsIrreducible μ ∧
      HasRepresentationLevelAtMost hV μ hμ (compactRootVectors hR) (1 / 2) := by
    by_cases hgen : (preimageCover C M).IsGenuine δ
    · obtain ⟨D, hD⟩ := hLie hgen
      obtain ⟨μ, hμ, hres, hirr, _, hlevel⟩ :=
        exists_pseudospherical_compact_extension_of_stronglyOrthogonal_roots
          hR f hf hdf hp ha ρ hρ hρi hAcomm b hV e δ hgen hps D hD β hβ hπ hM
      exact ⟨μ, hμ, hres, hirr, hlevel⟩
    · obtain ⟨μ, hμ, hres, hirr, hlevel⟩ :=
        exists_pseudospherical_compact_extension_of_nongenuine hR f hf hdf hV δ hgen hps hM
      exact ⟨μ, hμ, hres, hirr, hlevel.mono (by norm_num)⟩
  obtain ⟨μ, hμ, hres, hirr, hlevel⟩ := hex
  have hperiod (α : a.root) : γ α (4 * Real.pi) = 1 :=
    IsNormalizedRootRotation.four_pi_of_integrates C hp (cartanFixedSubgroup θ)
      (hR.2.2.2.2.2 α).2.1 hi (f α) (hf α) (hdf α)
  let : HasCentralRadical ℝ (GroupLieAlgebra IG G) :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  refine ⟨μ, ⟨hμ, hres, hirr, hlevel⟩, ?_⟩
  rintro ν ⟨hν, hνres, _, hνlevel⟩
  exact eq_of_pseudospherical_compact_restriction_eq hR hp hi ha hV hperiod ν μ
    hν hμ hνlevel hlevel (hνres.trans hres.symm)

set_option maxHeartbeats 2100000 in
/-- For the Cartan fixed compact cover, the prescribed infinitesimal action
gives a unique pseudospherical compact extension when the lifted endpoints
generate the covering Cartan.

Blueprint: unitary_shimura.pseudospherical_cartan_compact_extension
-/
theorem existsUnique_pseudospherical_compact_extension_of_cartan_involution
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
      C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
    (hCartan : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (b : (IsKilling.rootSystem a).Base)
    (hV : Module.Finite ℂ V) (e : V ≃ₗ[ℂ] F)
    (δ : Representation ℂ (C.preimage M) V) (hps : IsPseudosphericalMType hR δ)
    (hLie : (preimageCover C M).IsGenuine δ →
      ∃ D : GroupLieAlgebra IK K̃[C, θ] →ₗ⁅ℝ⁆ Module.End ℂ V, ∀ α ∈ b.support,
        D (compactRootVectors hR α) =
          pseudosphericalEndpointOperator δ (prescribedRootElements hR α))
    (hM : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤) :
    ∃! μ : Representation ℂ K̃[C, θ] V,
      ∃ hμ : IsSmoothFiniteRepresentation (I := IK) hV μ,
        μ.comp (coveredCartanInclusion hR) = δ ∧ Representation.IsIrreducible μ ∧
        HasRepresentationLevelAtMost hV μ hμ (compactRootVectors hR) (1 / 2) := by
  classical
  have hex : ∃ (μ : Representation ℂ K̃[C, θ] V) (hμ : IsSmoothFiniteRepresentation (I := IK) hV μ),
      μ.comp (coveredCartanInclusion hR) = δ ∧ Representation.IsIrreducible μ ∧
      HasRepresentationLevelAtMost hV μ hμ (compactRootVectors hR) (1 / 2) := by
    by_cases hg : (preimageCover C M).IsGenuine δ
    · obtain ⟨D, hD⟩ := hLie hg
      obtain ⟨S, hS, hcent⟩ := exists_selfCentralizing_compactRootVectors_of_stronglyOrthogonal_roots
        hR hp hi ha
      let β : (↑S : Set a.root) → a.root := Subtype.val
      have hβ : Pairwise fun i j ↦ (IsKilling.rootSystem a).IsStronglyOrthogonal (β i) (β j) :=
        fun i j hij ↦ hS i.property j.property (fun he ↦ hij (Subtype.ext he))
      have hrange : Set.range (fun i ↦ compactRootVectors hR (β i)) =
          compactRootVectors hR '' (↑S : Set a.root) := by
        ext X
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨β j, j.property, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨⟨j, hj⟩, rfl⟩
      have hcentral (X : GroupLieAlgebra IK K̃[C, θ]) :
          (∀ i, ⁅compactRootVectors hR (β i), X⁆ = 0) ↔
          X ∈ Submodule.span ℝ (Set.range fun i ↦ compactRootVectors hR (β i)) := by
        rw [hrange, ← hcent X]
        exact ⟨fun h j hj ↦ h ⟨j, hj⟩, fun h j ↦ h j.1 j.2⟩
      have hfi (i : (↑S : Set a.root)) :
          Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f (β i)) 1) := by
        intro x y hxy
        apply sl2TangentLieEquiv.injective
        apply sl2Hom_injective_of_ne_zero (φ (β i)) (hR.2.2.2.2.2 (β i)).1.2.1
        exact (hdf (β i) x).symm.trans (hxy.trans (hdf (β i) y))
      obtain ⟨μ, hμ, hres, hirr, _, hlevel⟩ :=
        exists_pseudospherical_compact_extension_aux hR f hf hdf hp ha ρ hρ hρi
          hAcomm b hV e δ hg hps D hD β hfi
          (fun _ _ hij ↦ (normalizedRootRotations_commute_of_stronglyOrthogonal
            hR f hf hdf hp ha ρ hρ hρi (hβ hij)).1)
          (fun i j hij s t ↦ (normalizedRootRotations_commute_of_stronglyOrthogonal
            hR f hf hdf hp ha ρ hρ hρi (hβ hij)).2 t s)
          (Or.inr ⟨hi, hCartan, hcentral⟩) hM
      exact ⟨μ, hμ, hres, hirr, hlevel⟩
    · obtain ⟨μ, hμ, hres, hirr, hlevel⟩ :=
        exists_pseudospherical_compact_extension_of_nongenuine hR f hf hdf hV δ hg hps hM
      exact ⟨μ, hμ, hres, hirr, hlevel.mono (by norm_num)⟩
  obtain ⟨μ, hμ, hres, hirr, hlevel⟩ := hex
  have hperiod (α : a.root) : γ α (4 * Real.pi) = 1 :=
    IsNormalizedRootRotation.four_pi_of_integrates C hp (cartanFixedSubgroup θ)
      (hR.2.2.2.2.2 α).2.1 hi (f α) (hf α) (hdf α)
  let : HasCentralRadical ℝ (GroupLieAlgebra IG G) :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  refine ⟨μ, ⟨hμ, hres, hirr, hlevel⟩, ?_⟩
  rintro ν ⟨hν, hνres, _, hνlevel⟩
  exact eq_of_pseudospherical_compact_restriction_eq hR hp hi ha hV hperiod ν μ
    hν hμ hνlevel hlevel (hνres.trans hres.symm)

end Langlands.RealCoveringGroups
