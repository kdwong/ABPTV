# Preservation of the numbered results of ABPTV

The reference revision is `c3863ce916cae85f3bc6f228628ff3afd87627e1`. The catalogue covers all fourteen paper sections. The original and experimental qualified names are identical in every row. The baseline distinguishes five entries without a principal Lean witness from the entries with witnesses.

The linked archive contains each original source module in full, including its universes, section variables, local instances, proofs and definitions. The declaration catalogue records the original name, the experimental name, the source signature, the source location and the module digest for every witness and every auxiliary declaration cited in the numbered text. [Original modules](reduction/baseline/statement-sources.zip) · [Declaration catalogue](reduction/baseline/declarations.json) · [Numbered entries](reduction/baseline/numbered-entries.json).

The status beneath each heading reproduces the mathematical assessment at the reference revision. A theorem whose proof takes a mathematical input as an argument retains that input even when its Lean axiom report lists only the standard foundational axioms. [Direct and transitive admission records](reduction/baseline/admission-uses.json) · [Lean prerequisite paths](docs/knowledge/paper/lean-dependencies.json) · [Independent verification results](REDUCTION_PROGRESS.md).

A written signature below is read in its original module context. In particular, the Section 8 reduction for Theorem 1.4 and the four explicit comparison hypotheses of Theorem 1.5 are declared before the displayed theorem command. [Context of Theorem 1.4](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/Theorem14.lean) · [Context of Theorem 1.5](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/Theorem15.lean).

## Definition 1.1 — Pseudospherical complementary series

Reference assessment. The complementary-series set is defined for specified constituent families. Existence and identification of the original constituents are separate assertions in Section 5.

**Langlands.RealCoveringGroups.complementarySeries**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ComplementarySeries.lean).

```lean
def complementarySeries (ρ : ∀ ν, Representation ℂ K (V ν))
    (σ : ∀ ν, L →ₗ⁅ℝ⁆ Module.End ℂ (V ν)) : Set (A →ₗ[ℝ] ℂ)
```

**Langlands.RealCoveringGroups.distinguishedComplementarySeries**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/DistinguishedConstituentActions.lean).

```lean
def distinguishedComplementarySeries (μ : Representation ℂ K U)
    (r : ∀ ν, Representation ℂ K (W ν))
    (d : ∀ ν, (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ (W ν)) : Set (A →ₗ[ℝ] ℂ)
```

**Langlands.RealCoveringGroups.IsUnitarizableDistinguishedConstituent**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/DistinguishedConstituentActions.lean).

```lean
def IsUnitarizableDistinguishedConstituent : Prop
```

## Conjecture 1.3 — The unitary Shimura correspondence

Reference assessment. The general equality is a conjecture in the paper. The parameter map and complementary-series definitions do not prove the equality.

The numbered declaration mapping assigns no complete witness to this entry.

## Theorem 1.4 — The classical injection

Reference assessment. The pointwise inclusion for every complex parameter and every linear pseudospherical inducing character is verified by applying the admitted forward Section 8 reduction to Theorem 13.24. The transpose of the Cartan isomorphism is injective.

Explicit admissions recorded for this entry include `section8-forward-reduction`.

**Langlands.RealCoveringGroups.theorem14**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/Theorem14.lean).

```lean
theorem theorem14 (ν : A →ₗ[ℝ] ℂ)
    (hν : IsUnitarizableDistinguishedConstituent
      (normalizedPrincipalSeries IG B K m logA δ roots ν).toRepresentation
      (normalizedPrincipalSeriesLieAction IG B K m logA δ roots ν) μ) :
    IsUnitarizableDistinguishedConstituent
      (normalizedPrincipalSeries IG' B' K' m' logA' δ' roots'
        (ν.comp D.toLinearMap)).toRepresentation
      (normalizedPrincipalSeriesLieAction IG' B' K' m' logA' δ' roots'
        (ν.comp D.toLinearMap)) μ'
```

## Theorem 1.5 — Metaplectic–orthogonal unitarity equivalence

Reference assessment. For every irreducible Harish-Chandra module containing the prescribed half-determinant compact type, the verified Section 5 parametrization identifies a normalized constituent. The pointwise proof uses this result, the admitted same-rank identification of Lemma 14.1, Theorem 14.2, and determinant-one restriction. Their conclusions are explicit proof arguments in the supplied-family context.

Explicit admissions recorded for this entry include `14.1`.

**Langlands.RealCoveringGroups.theorem15**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/Theorem15.lean).

```lean
theorem theorem15 (n : ℕ) (hn : 0 < n)
    (π : JointRepresentation.{0} (KM n)
      (ℂ ⊗[ℝ] GroupLieAlgebra (IM n) (GM n)))
    (hHC : IsHarishChandraModule (IG := IM n) (IK := IKM n) (iM n)
      π.compactAction π.lieAction)
    (hirr : IsSimpleModule (jointActionAlgebra π.compactAction π.lieAction) π.V)
    (hdet : π.ContainsCompactType (detHalf n))
    (θπ : JointRepresentation.{0} (KO n) (ℂ ⊗[ℝ] LO n))
    (hθ : thetaLift n n
      (Quotient.mk _ ⟨π, True.intro⟩)
      (Quotient.mk _ ⟨θπ, True.intro⟩)) :
    π.IsUnitarizable ↔
      IsUnitarizable (θπ.compactAction.comp (iSO n)) (realLieAction θπ.lieAction)
```

## Definition 1.6 — The associated group in simply laced type and type $G_2$

Reference assessment. The associated-group definition specifies the root system, integral lattice, and split realization. The Cartan image assertions are assessed separately in Section 6.

**Langlands.RealCoveringGroups.isAssociatedSplitLinearGroup_iff_of_retained**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedSplitLinearGroup.lean).

```lean
theorem isAssociatedSplitLinearGroup_iff_of_retained (long : I)
    (hmax : ∀ i, P.RootForm (P.root i) (P.root i) ≤ P.RootForm (P.root long) (P.root long))
    (h : (∀ i, relativeRootLength P long i = 1) ∨ P.IsG2)
    (G : Grp (Over S)) (T : Subobject G) :
    IsAssociatedSplitLinearGroup P long hmax G T ↔
      Nonempty (SplitRealRootDatum (associatedRootDatum P) G T)
```

## Definition 1.7 — The associated group in the dual realization

Reference assessment. The dual realization of the associated-group definition is formalized. The character comparison is proved for the original geometric cover and chosen split realizations in Lemma 6.4; the full Cartan image assertion is assessed separately in Lemma 6.3.

**Langlands.RealCoveringGroups.isAssociatedSplitLinearGroup_iff_of_dual**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedSplitLinearGroup.lean).

```lean
theorem isAssociatedSplitLinearGroup_iff_of_dual (long : I)
    (hmax : ∀ i, P.RootForm (P.root i) (P.root i) ≤ P.RootForm (P.root long) (P.root long))
    (h : ¬ ∀ i, relativeRootLength P long i = 1) (hG₂ : ¬ P.IsG2)
    (G : Grp (Over S)) (T : Subobject G) :
    let := P.not_isG2_iff_isNotG2.mp hG₂
    IsAssociatedSplitLinearGroup P long hmax G T ↔
      Nonempty (SplitRealRootDatum (associatedDualRootDatum P long hmax) G T)
```

## Proposition 2.2 — Genuine representations with prescribed central character

Reference assessment. For a double cover of an abelian Lie group with finitely many connected components, Lean verifies the smooth central-character bijection, finite-dimensionality of irreducible smooth locally finite representations, the squared-dimension formula, and the decomposition of smooth induction.

**Langlands.RealCoveringGroups.smooth_abelian_covering_central_character_spec**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SmoothCentralCharacter.lean).

```lean
theorem smooth_abelian_covering_central_character_spec
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyConnectedSpace G] [IsTopologicalGroup E] [T2Space E]
    [Finite (G ⧸ Subgroup.connectedComponentOfOne G)]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hp : IsCoveringMap (C.proj : E → G)) :
    letI : Fact (IsOpen (Subgroup.center E : Set E)) :=
      ⟨isOpen_center_of_abelian_coveringMap C hp⟩
    (∀ σ : FDRep ℂ E,
      letI : Module ℝ σ := Module.restrictScalars ℝ ℂ σ
      letI : IsScalarTower ℝ ℂ σ := IsScalarTower.restrictScalars ℝ ℂ σ
      Representation.IsIrreducible σ.ρ → C.IsGenuine σ.ρ →
      IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ σ) σ.ρ →
      ∃! χ : Subgroup.center E →* ℂˣ,
        HasCentralCharacter σ.ρ χ ∧ (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1 ∧
        ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun z : Subgroup.center E ↦ (χ z : ℂ))) ∧
    ∀ (χ : Subgroup.center E →* ℂˣ), (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1 →
      ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun z : Subgroup.center E ↦ (χ z : ℂ)) →
      ∃ π : FDRep ℂ E,
        letI : Module ℝ π := Module.restrictScalars ℝ ℂ π
        letI : IsScalarTower ℝ ℂ π := IsScalarTower.restrictScalars ℝ ℂ π
        Representation.IsIrreducible π.ρ ∧ C.IsGenuine π.ρ ∧ HasCentralCharacter π.ρ χ ∧
        IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ π) π.ρ ∧
        (∀ σ : Rep ℂ E, Representation.IsIrreducible σ.ρ →
          HasCentralCharacter σ.ρ χ → Nonempty (Representation.Equiv π.ρ σ.ρ)) ∧
        Module.finrank ℂ π ^ 2 = (Subgroup.center E).index ∧
        Nonempty (Representation.Equiv
          (smoothFiniteCoinducedSubrepresentation I (MonoidHom.id E) (Subgroup.center E).subtype
            (centralCharacterRepresentation χ)).toRepresentation
          (Representation.directSum (fun _ : Fin (Module.finrank ℂ π) ↦ π.ρ)))
```

**Langlands.RealCoveringGroups.existsUnique_smooth_genuine_central_character**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SmoothCentralCharacter.lean).

```lean
theorem existsUnique_smooth_genuine_central_character
    {G V : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyConnectedSpace G] [IsTopologicalGroup E] [T2Space E]
    [Finite (G ⧸ Subgroup.connectedComponentOfOne G)]
    [AddCommGroup V] [Module ℂ V]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (hp : IsCoveringMap (C.proj : E → G))
    (ρ : Representation ℂ E V) [ρ.IsIrreducible] (hg : C.IsGenuine ρ)
    (hs : letI : Module ℝ V := Module.restrictScalars ℝ ℂ V
          letI : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
          IsSmoothLocallyFinite (I := I) ρ) :
    letI : Fact (IsOpen (Subgroup.center E : Set E)) := ⟨isOpen_center_of_abelian_coveringMap C hp⟩
    Module.Finite ℂ V ∧ ∃! χ : Subgroup.center E →* ℂˣ,
      HasCentralCharacter ρ χ ∧ (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1 ∧
      ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun z : Subgroup.center E ↦ (χ z : ℂ))
```

## Lemma 3.5 — The normalized identification of roots and coroots

Reference assessment. The normalized root–coroot identity is proved by normalizedWeightToCoweight_root in AssociatedRootDatum. Its relative root-length factor is the reciprocal of the paper's t(alpha).

**Langlands.RealCoveringGroups.associatedDualScaling_root**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedRootDatum.lean).

```lean
theorem associatedDualScaling_root (long i : ι) :
    associatedDualScaling P long (P.root i) =
      (2 * relativeRootLength P long i) • P.coroot i
```

**Langlands.RealCoveringGroups.associatedScaling**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedRootDatum.lean).

```lean
def associatedScaling : Y ≃ₗ[ℚ] Y
```

**Langlands.RealCoveringGroups.associatedDualScaling**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedRootDatum.lean).

```lean
def associatedDualScaling (long : ι) : X ≃ₗ[ℚ] Y
```

## Lemma 3.8 — The image of the centre modulo two

Reference assessment. Evaluation at minus one identifies the original compact Cartan with the coroot lattice modulo twice that lattice. The projected centre is the reduction of the intersection of the coroot lattice with twice the image of the weight lattice under the normalized weight-to-coweight map.

**Langlands.RealCoveringGroups.exists_original_compact_cartan_lattice_center**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalCartanLatticeCenter.lean).

```lean
theorem exists_original_compact_cartan_lattice_center
    [ConnectedSpace E] (hG : IsGeometricallyAlmostSimple ℝ ℂ G) :
    letI : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    letI : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    letI : Smooth (T[P]).X.hom := hT.smooth
    letI : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
    letI : IsCommMonObj (T[P]).X := hT.isCommMonObj
    ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
      (htri : IsTriangularizable ℝ a 𝔤) (hkill : IsKilling ℝ 𝔤),
      letI := ha
      letI := htri
      letI := hkill
      letI : Module ℚ a := Module.compHom a (algebraMap ℚ ℝ)
      letI : Module ℚ (Module.Dual ℝ a) := Module.compHom (Module.Dual ℝ a) (algebraMap ℚ ℝ)
      let Q := (IsKilling.rootSystem a).restrictScalarsRat
      let L := Q.corootSpan ℤ
      let L₂ := (2 : ℤ) • (⊤ : Submodule ℤ L)
      ∀ (long : a.root),
        (∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long)) →
        let ψ := associatedLatticeMap Q.flip
          (associatedDualScaling Q long : _ →ₗ[ℚ] _) L
        ∃ (eA : GroupLieAlgebra (Chart T[P]) (S ⟶ (T[P]).X) ≃ₗ[ℝ] a)
          (κ : L →ₗ[ℤ] Additive (CocharacterGroup R T[P]))
          (e : Multiplicative (L ⧸ L₂) ≃* M),
          (∀ v, (eA v : 𝔤) = LieGroups.homLieDifferential
            (I := Chart T[P]) (J := Chart G)
            (show (S ⟶ (T[P]).X) →* (S ⟶ G.X) from
              ((yonedaGrp.map P.arrow).app (op S)).hom) v) ∧
          (∀ x, eA (cocharacterIntegralDifferential T[P] (κ x)) =
            ((x : Submodule.span ℚ (Set.range (IsKilling.rootSystem a).coroot)) : a)) ∧
          (∀ x, (e (Multiplicative.ofAdd (Submodule.Quotient.mk x)) : S ⟶ G.X) =
            ((yonedaGrp.map P.arrow).app (op S)).hom (cocharacterRealMap (κ x).toMul (-1))) ∧
          (ψ.range.map L₂.mkQ).toAddSubgroup.toSubgroup.map e.toMonoidHom =
            (Subgroup.center (C.preimage M)).map (preimageCover C M).proj
```

## Lemma 3.10 — A torus commutator formula

Reference assessment. The real Hilbert-symbol formula is proved for every root and arbitrary lifts of points of the original split Cartan.

**Langlands.RealCoveringGroups.exists_original_cartan_commutator_eq_realHilbertSymbol**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalCartanCommutator.lean).

```lean
theorem exists_original_cartan_commutator_eq_realHilbertSymbol
    [ConnectedSpace E] (hG : IsGeometricallyAlmostSimple ℝ ℂ G) :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
    ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
      (htri : IsTriangularizable ℝ a 𝔤) (hkill : IsKilling ℝ 𝔤),
      let := ha
      let := htri
      let := hkill
      let : Module ℚ a := Module.compHom a (algebraMap ℚ ℝ)
      let : Module ℚ (Module.Dual ℝ a) := Module.compHom (Module.Dual ℝ a) (algebraMap ℚ ℝ)
      let Q := (IsKilling.rootSystem a).restrictScalarsRat
      ∃ (eA : GroupLieAlgebra (Chart T[P]) (S ⟶ (T[P]).X) ≃ₗ[ℝ] a)
        (χ : a.root → CharacterGroup R T[P]) (c : a.root → CocharacterGroup R T[P]),
        (∀ v, (eA v : 𝔤) = LieGroups.homLieDifferential
          (I := Chart T[P]) (J := Chart G)
          (show (S ⟶ (T[P]).X) →* (S ⟶ G.X) from
            ((yonedaGrp.map P.arrow).app (op S)).hom) v) ∧
        (∀ α v, characterTangentFunctional T[P] (χ α) v = α.1 (eA v)) ∧
        (∀ α, χ α ≠ (0 : T[P] ⟶ 𝔾ₘ R) ∧ ∃ X : 𝔤, X ≠ 0 ∧
          IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left (χ α) X) ∧
        (∀ ξ : CharacterGroup R T[P], ξ ≠ (0 : T[P] ⟶ 𝔾ₘ R) →
          (∃ X : 𝔤, X ≠ 0 ∧
            IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left ξ X) →
          ∃ α, χ α = ξ) ∧
        (∀ α, IsAlgebraicCoroot P.arrow (χ α) (c α)) ∧
        ∀ long : a.root,
          (∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long)) →
          ∃ t : a.root → ℤ, (∀ i, (t i : ℚ) * relativeRootLength Q long i = 1) ∧
            let j := ((yonedaGrp.map P.arrow).app (op S)).hom
            ∀ (α : a.root) (b : S ⟶ (T[P]).X) (x : ℝˣ) (u v : E),
              C.proj u = j b → C.proj v = j (cocharacterRealMap (c α) x) →
              ⁅u, v⁆ = if (characterRealUnit (χ α) b : ℝ) < 0 ∧ (x : ℝ) < 0
                then C.z ^ t α else 1
```

## Lemma 3.12 — The centre in simply laced type and type $G_2$

Reference assessment. Both centre equalities are verified for the prescribed Borel and connected double cover in simply laced type and type G2. The continuous section over the identity component is constructed in the proof.

**Langlands.RealCoveringGroups.original_splitCartan_centers_of_simplyLaced_or_G2**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalSplitCartanCenters.lean).

```lean
theorem original_splitCartan_centers_of_simplyLaced_or_G2
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] [ConnectedSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hRoot : ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)] [LieAlgebra.IsSimple ℝ (Tangent G)],
      let Q := IsKilling.rootSystem a
      Q.IsG2 ∨ ∀ α β, (Q.posRootForm ℤ).rootLength β ≤ (Q.posRootForm ℤ).rootLength α) :
    let B := subgroupSchemePoints G B₀ S
    let M := compactCartanIntersection θ B
    let A := borelThetaIntersection θ B
    let A₀ := Subgroup.connectedComponentOfOne A
    (Subgroup.center (C.preimage M)).map (C.preimage M).subtype = Subgroup.center E ∧
      ∃ s : A₀ →* E, Continuous s ∧ (∀ x : A₀, C.proj (s x) = ((x : A) : S ⟶ G.X)) ∧
        (Subgroup.center (C.preimage A)).map (C.preimage A).subtype =
          Subgroup.center E ⊔ s.range
```

## Definition 4.1 — The split linear group and its double cover

Reference assessment. The split-group, covering, and subgroup definitions are formalized. Existence and structural assertions have their own proofs and records.

**Langlands.RealCoveringGroups.IsConnectedLieGroupDoubleCover**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CentralDoubleCover.lean).

```lean
def IsConnectedLieGroupDoubleCover
    [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EE]
    [LieGroup IG ∞ G] [LieGroup IE ∞ E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) : Prop
```

**Langlands.RealCoveringGroups.cartanFixedSubgroup**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/Notation.lean).

```lean
def cartanFixedSubgroup (θ : MulAut G) : Subgroup G
```

**Langlands.RealCoveringGroups.borelThetaIntersection**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/Notation.lean).

```lean
def borelThetaIntersection (θ : MulAut G) (B : Subgroup G) : Subgroup G
```

**Langlands.RealCoveringGroups.compactCartanIntersection**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/Notation.lean).

```lean
def compactCartanIntersection (θ : MulAut G) (B : Subgroup G) : Subgroup G
```

**Langlands.RealCoveringGroups.CompactType**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CompactTypes.lean).

```lean
def CompactType [LieGroup I ∞ K] [CompactSpace K]
```

**Langlands.RealCoveringGroups.IsBorelPositiveSystem**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/RootParameters.lean).

```lean
def IsBorelPositiveSystem (b : LieSubalgebra ℝ L) (β : (IsKilling.rootSystem a).Base) : Prop
```

## Definition 4.4 — Metaplectic roots

Reference assessment. Metaplecticity is defined as failure of the actual lifted rank-one map to factor through the linear group.

**Langlands.RealCoveringGroups.IsMetaplecticRankOneMap**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/RankOneCoverFactorization.lean).

```lean
def IsMetaplecticRankOneMap
    (q : RealCoveringGroup.AlgebraicDoubleCover
      (Matrix.SpecialLinearGroup (Fin 2) ℝ) U) (Φ : U →* E) : Prop
```

## Lemma 4.5 — The root-length criterion

Reference assessment. The root-length criterion is verified for the original split Cartan, including the G2 convention.

**Langlands.RealCoveringGroups.exists_original_metaplectic_root_criterion**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalMetaplecticRootCriterion.lean).

```lean
theorem exists_original_metaplectic_root_criterion
    [ConnectedSpace E]
    (hG : IsGeometricallyAlmostSimple ℝ ℂ G) :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
          (hrad : HasCentralRadical ℝ 𝔤),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kt)
            (χ : a.root → CharacterGroup R T[P]) (c : a.root → CocharacterGroup R T[P])
            (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
            (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B K M θ hs hsi a φ rot),
            let metaplectic α := IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W))
              sl2DoubleCover (F α)
            (∀ α, χ α ≠ (0 : T[P] ⟶ 𝔾ₘ R) ∧
              IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left (χ α) (φ α sl2E)) ∧
            (∀ ξ : CharacterGroup R T[P], ξ ≠ (0 : T[P] ⟶ 𝔾ₘ R) →
              (∃ X : 𝔤, X ≠ 0 ∧
                IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left ξ X) →
              ∃ α, χ α = ξ) ∧
            (∀ α, IsAlgebraicCoroot P.arrow (χ α) (c α)) ∧
            (∀ α, @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c α ≫ P.arrow))
              (1 : ℝˣ) (1 : ℝ)) (φ α sl2H)) ∧
            (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α)) ∧
            (∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
              @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 X)
                (φ α (sl2TangentLieEquiv X))) ∧
            (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, W) ∞ (F α)) ∧
            (∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj) ∧
            ContMDiff IK (Chart G) ∞ (C.proj.comp (Kt).subtype) ∧
            (∀ x : a, mulAutDifferential θ hs hsi (x : 𝔤) = -(x : 𝔤)) ∧
            let := hR.2.2.2.2.1
            let := (letI := hrad; isSimple_realLie_of_geometricallyAlmostSimple G hG)
            let Q := IsKilling.rootSystem a
            let form := Q.posRootForm ℤ
            (Q.IsNotG2 → ∀ α, metaplectic α ↔ ∀ β, form.rootLength β ≤ form.rootLength α) ∧
            (Q.IsG2 → ∀ α, metaplectic α) ∧
            ∃ eA : GroupLieAlgebra (Chart T[P]) (S ⟶ (T[P]).X) ≃ₗ[ℝ] a,
              (∀ v, (eA v : 𝔤) = LieGroups.homLieDifferential
                (I := Chart T[P]) (J := Chart G)
                (show (S ⟶ (T[P]).X) →* (S ⟶ G.X) from ((yonedaGrp.map P.arrow).app (op S)).hom) v) ∧
              (∀ α v, characterTangentFunctional T[P] (χ α) v = α.1 (eA v)) ∧
              (∀ α, eA (mfderiv 𝓘(ℝ, ℝ) (Chart T[P]) (cocharacterRealMap (c α))
                (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.1) ∧
              Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤
```

## Lemma 4.8 — The commutator of two coroot endpoints

Reference assessment. The commutator formula is verified for the prescribed original coroot endpoints.

**Langlands.RealCoveringGroups.exists_original_prescribedRootElements_commutator_of_normalized**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalCartanLatticeCenter.lean).

```lean
theorem exists_original_prescribedRootElements_commutator_of_normalized
    [ConnectedSpace E] (hG : IsGeometricallyAlmostSimple ℝ ℂ G) :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kt)
            (χ : a.root → CharacterGroup R T[P]) (c : a.root → CocharacterGroup R T[P])
            (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
            (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B K M θ hs hsi a φ rot),
            let m := prescribedRootElements hR
            let metaplectic α := IsMetaplecticRankOneMap
              (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W)) sl2DoubleCover (F α)
            (∀ α, χ α ≠ (0 : T[P] ⟶ 𝔾ₘ R) ∧
              IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left (χ α)
                (φ α sl2E)) ∧
            (∀ ξ : CharacterGroup R T[P], ξ ≠ (0 : T[P] ⟶ 𝔾ₘ R) →
              (∃ X : 𝔤, X ≠ 0 ∧
                IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left ξ X) →
              ∃ α, χ α = ξ) ∧
            (∀ α, IsAlgebraicCoroot P.arrow (χ α) (c α)) ∧
            (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α)) ∧
            (∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
              mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 v = φ α (sl2TangentLieEquiv v)) ∧
            (∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj) ∧
            (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, W) ∞ (F α)) ∧
            ∀ (α β : a.root) (n : ℤ),
              (c β).hom.hom ≫ (χ α).hom.hom = (𝟙 (multiplicativeGroup R)) ^ n →
              ⁅m α, m β⁆ = if metaplectic α ∧ metaplectic β then (preimageCover C M).z ^ n
                else 1
```

**Langlands.RealCoveringGroups.commutatorElement_original_coroots_eq_normalized**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalEndpointCommutatorAssembly.lean).

```lean
theorem commutatorElement_original_coroots_eq_normalized
    (j : T ⟶ G) (hT : IsSplitTorus ℝ T)
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
      C B K M θ hθ hθi a φ rot)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hi : ContMDiff IK (Chart G) ∞ (C.proj.comp (C.preimage K).subtype))
    (eA : Tangent T ≃ₗ[ℝ] a)
    (χ : a.root → CharacterGroup R T) (c : a.root → CocharacterGroup R T)
    (hχ : let : j.hom.hom.left.IsOver (Spec R) := ⟨Over.w j.hom.hom⟩
      ∀ α, IsAlgebraicAdjointWeight G.X.left T.X.left j.hom.hom.left (χ α) (φ α sl2E))
    (hχd : ∀ α v, characterTangentFunctional T (χ α) v = α.1 (eA v))
    (hcd : ∀ β, eA (mfderiv 𝓘(ℝ, ℝ) (Chart T) (cocharacterRealMap (c β))
      (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot β.1)
    (hdc : ∀ β, mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c β ≫ j))
      (1 : ℝˣ) (1 : ℝ) = φ β sl2H)
    (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α))
    (hdf : ∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 v = φ α (sl2TangentLieEquiv v))
    (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
    (hd : ∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj)
    (hF : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IE ∞ (F α))
    {X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (Q : RootPairing a.root ℚ X Y) [Q.IsRootSystem] [Q.IsCrystallographic]
    (hpair : ∀ α β, Q.pairingIn ℤ α β = (IsKilling.rootSystem a).pairingIn ℤ α β)
    (long : a.root) (t : a.root → ℤ)
    (ht : ∀ α, (t α : ℚ) * relativeRootLength Q long α = 1)
    (hmeta : ∀ α, IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
      sl2DoubleCover (F α) ↔ ¬ (2 : ℤ) ∣ t α)
    (hsq : ∀ x : M, x ^ 2 = 1)
    (α β : a.root) :
    ⁅prescribedRootElements hR α, prescribedRootElements hR β⁆ =
      (preimageCover C M).z ^ integralNormalizedCorootForm Q long t ht
        (Q.corootSpanMem ℤ α) (Q.corootSpanMem ℤ β)
```

## Definition 4.9 — Levels and pseudospherical types

Reference assessment. The spectral level and the pseudospherical endpoint condition are formalized.

**Langlands.RealCoveringGroups.HasRepresentationLevelAtMost**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CompactTypeLevel.lean).

```lean
def HasRepresentationLevelAtMost (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ K V) (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (Z : ι → GroupLieAlgebra I K) (c : ℝ) : Prop
```

**Langlands.RealCoveringGroups.HasCompactTypeLevelAtMost**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CompactTypeLevel.lean).

```lean
def HasCompactTypeLevelAtMost (Z : ι → GroupLieAlgebra I K) (c : ℝ) :
    CompactType (I := I) (K := K) → Prop
```

**Langlands.RealCoveringGroups.IsPseudosphericalMType**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PseudosphericalTypes.lean).

```lean
def IsPseudosphericalMType {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (C.preimage M) V) : Prop
```

**Langlands.RealCoveringGroups.IsPseudosphericalCompactType**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PseudosphericalTypes.lean).

```lean
def IsPseudosphericalCompactType (τ : CompactType (I := IK) (K := C.preimage K)) : Prop
```

**Langlands.RealCoveringGroups.IsFineCompactType**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PseudosphericalTypes.lean).

```lean
def IsFineCompactType (τ : CompactType (I := IK) (K := C.preimage K)) : Prop
```

**Langlands.RealCoveringGroups.IsPetiteCompactType**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PseudosphericalTypes.lean).

```lean
def IsPetiteCompactType (τ : CompactType (I := IK) (K := C.preimage K)) : Prop
```

**Langlands.RealCoveringGroups.IsPseudosphericalRepresentation**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PseudosphericalTypes.lean).

```lean
def IsPseudosphericalRepresentation {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ E V) : Prop
```

## Lemma 4.11 — Centrality, Weyl invariance, and the character action

Reference assessment. Centrality, the endpoint criterion, Weyl invariance, and the character action are verified under the stated original-group hypotheses.

**Langlands.RealCoveringGroups.exists_original_pseudospherical_centrality_and_weyl**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalPseudosphericalWeylInvariance.lean).

```lean
theorem exists_original_pseudospherical_centrality_and_weyl :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
    let D := C.preimage M
    let p := preimageCover C M
    let TR := subgroupSchemePoints G P S
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kt)
            (χ : a.root → CharacterGroup R T[P]) (c : a.root → CocharacterGroup R T[P])
            (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
            (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B K M θ hs hsi a φ rot)
            (hR' : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B K (K ⊓ TR) θ hs hsi a φ rot),
            let m := prescribedRootElements hR
            let metaplectic α := IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W))
              sl2DoubleCover (F α)
            (∀ α, χ α ≠ (0 : T[P] ⟶ 𝔾ₘ R) ∧
              IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left (χ α) (φ α sl2E)) ∧
            (∀ ξ : CharacterGroup R T[P], ξ ≠ (0 : T[P] ⟶ 𝔾ₘ R) →
              (∃ X : 𝔤, X ≠ 0 ∧
                IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left ξ X) →
              ∃ α, χ α = ξ) ∧
            (∀ α, IsAlgebraicCoroot P.arrow (χ α) (c α)) ∧
            (∀ α, @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c α ≫ P.arrow))
              (1 : ℝˣ) (1 : ℝ)) (φ α sl2H)) ∧
            (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α)) ∧
            (∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
              @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 X)
                (φ α (sl2TangentLieEquiv X))) ∧
            (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, W) ∞ (F α)) ∧
            (∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj) ∧
            (∀ α, ¬ metaplectic α → m α ^ 2 = 1) ∧
            (∀ {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ D V),
              p.IsGenuine ρ → Representation.IsIrreducible ρ →
              (IsPseudosphericalMType hR ρ ↔ ∀ α, ¬ metaplectic α → ρ (m α) = 1)) ∧
            (Function.Bijective (realNormalizerQuotientToComplex G P hP.1 hT K)) ∧
            (∀ {V : Type*} [AddCommGroup V] [Module ℂ V]
              (ρ : Representation ℂ (C.preimage (K ⊓ TR)) V),
              (preimageCover C (K ⊓ TR)).IsGenuine ρ → IsPseudosphericalMType hR' ρ →
              ∀ (n : ↥(Kt ⊓ Subgroup.normalizer ((TR.comap C.proj : Subgroup E) : Set E))),
                Nonempty (Representation.Equiv ρ
                  (ρ.comp (compactNormalizerConj (TR.comap C.proj) Kt n).toMonoidHom))) ∧
            ∃ (hz : ∀ α, ¬ metaplectic α → m α ∈ Subgroup.center D),
              (∀ {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ D V)
                (centralChar : Subgroup.center D →* ℂˣ), p.IsGenuine ρ → Representation.IsIrreducible ρ →
                HasCentralCharacter ρ centralChar →
                (IsPseudosphericalMType hR ρ ↔
                  ∀ (α : a.root) (hα : ¬ metaplectic α), centralChar ⟨m α, hz α hα⟩ = 1))
```

**Langlands.RealCoveringGroups.exists_original_pseudospherical_class_action**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalPseudosphericalClassAction.lean).

```lean
theorem exists_original_pseudospherical_class_action :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
    let D := C.preimage M
    let p := preimageCover C M
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kt)
            (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
            (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B K M θ hs hsi a φ rot),
            let m := prescribedRootElements hR
            let metaplectic α := IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W))
              sl2DoubleCover (F α)
            (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α)) ∧
            (∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
              @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 X)
                (φ α (sl2TangentLieEquiv X))) ∧
            (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, W) ∞ (F α)) ∧
            (∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj) ∧
            ∃ (hz : ∀ α, ¬ metaplectic α → m α ∈ Subgroup.center D),
              let Z₀ := Subgroup.map p.proj (Subgroup.center D)
              let pZ := p.proj.subgroupMap (Subgroup.center D)
              let H₀ := Subgroup.closure (Set.range (fun α : {α : a.root // ¬ metaplectic α} ↦
                pZ ⟨m α.1, hz α.1 α.2⟩))
              (Subgroup.map Z₀.subtype H₀ =
                Subgroup.closure (Set.range (fun α : {α : a.root // ¬ metaplectic α} ↦
                  p.proj (m α.1)))) ∧
              let P₀ : ObjectProperty (FDRep ℂ D) :=
                fun π ↦ p.IsGenuine π.ρ ∧ IsPseudosphericalMType hR π.ρ
              QuotientCharacterActionOnClasses P₀ ((QuotientGroup.mk' H₀).comp pZ)
```

## Lemma 4.18 — The highest-weight test for level

Reference assessment. The highest-weight criterion, constituent independence, and half-integrality are verified for the original double cover and componentwise tested roots.

**Langlands.RealCoveringGroups.exists_original_compact_type_highestWeight_level**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalCompactTypeHighestWeight.lean).

```lean
theorem exists_original_compact_type_highestWeight_level :
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A₀)
      (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A₀) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kt)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C Borel K M₀ θ hs hsi a φ rot) (hRad : HasCentralRadical ℝ 𝔤),
            let := hRad
            ∃ hCartan : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hs hsi)),
              let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, W₀) ∞
              let S := Subgroup.connectedComponentOfOne Kt
              let : LocallyConnectedSpace Kt := ChartedSpace.locallyConnectedSpace (Fin nK → ℝ) Kt
              let : Fact (IsOpen (S : Set Kt)) := ⟨isOpen_connectedComponent⟩
              let p := (C.proj.comp (Kt).subtype).comp S.subtype
              ∃ hp : ContMDiff IK (Chart G) ∞ p,
                let d := LieGroups.homLieHom p hp
                ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
                  [IsScalarTower ℝ ℂ V] (hV : Module.Finite ℂ V)
                  («μ» : Representation ℂ Kt V) [Representation.IsIrreducible «μ»]
                  (hμ : IsSmoothFiniteRepresentation (I := IK) hV «μ»),
                ∀ {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET]
                  [FiniteDimensional ℝ ET] [TopologicalSpace HT]
                  (IT : ModelWithCorners ℝ ET HT) [IT.Boundaryless]
                  (T : Subgroup S) [ChartedSpace HT T] [LieGroup IT ∞ T]
                  (hiT : ContMDiff IT IK ∞ T.subtype)
                  (hconn : IsConnected (T : Set S))
                  (hab : ∀ x ∈ T, ∀ y ∈ T, Commute x y)
                  (hmax : ∀ Q : Subgroup S, T ≤ Q → IsClosed (Q : Set S) →
                    IsConnected (Q : Set S) →
                    (∀ x ∈ Q, ∀ y ∈ Q, Commute x y) → Q = T)
                  (b : LieSubalgebra ℝ 𝔤) [b.IsCartanSubalgebra]
                  (hbStable : ∀ X ∈ b, mulAutDifferential θ hs hsi X ∈ b)
                  (hTorus : b.comap d = (LieGroups.homLieHom T.subtype hiT).range),
                  let B := complexifiedLieSubalgebra (b.comap d)
                  ∃ hB : B.IsCartanSubalgebra,
                    let := hB
                    let DC := derivedSeries ℂ (ℂ ⊗[ℝ] GroupLieAlgebra IK S) 1
                    let B' := B.comap DC.incl
                    let rootSpan := Submodule.span ℂ
                      (Set.range fun β : B.root ↦ (β.1 : Dual ℂ B))
                    ∃ Pκ : RootPairing B.root ℂ rootSpan B',
                      Pκ.IsRootSystem ∧ Pκ.IsCrystallographic ∧ Pκ.IsReduced ∧
                      (∀ β : B.root, (Pκ.root β : Dual ℂ B) = (β.1 : Dual ℂ B)) ∧
                      ∀ Δ : Pκ.Base, ∃ H₀ : B,
                        (∀ β : B.root, β.1 H₀ = (Δ.height β : ℂ)) ∧
                        ∀ {U : Type*} [AddCommGroup U] [Module ℂ U] [Module ℝ U]
                          [IsScalarTower ℝ ℂ U] [Nontrivial U] (hU : Module.Finite ℂ U)
                          (σ : Representation ℂ S U) [Representation.IsIrreducible σ]
                          (hσ : IsSmoothFiniteRepresentation (I := IK) hU σ)
                          (j : σ.IntertwiningMap («μ».comp S.subtype)), Function.Injective j →
                          let dσ := complexifiedFiniteRepresentationLieHom hU σ hσ
                          let : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra IK S) U :=
                            LieRingModule.compLieHom U dσ
                          let : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra IK S) U :=
                            LieModule.compLieHom U dσ
                          ∀ (highest : Dual ℂ B) (v : U),
                            IsHighestWeightVector B (positiveRootSubalgebra B H₀) highest v →
                            ∀ k : ℝ, 0 ≤ k →
                              ∀ (ψ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
                                (rot' : a.root → ℝ → Kt)
                                (hR' : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
                                  C Borel K M₀ θ hs hsi a ψ rot'),
                              (HasRepresentationLevelAtMost hV «μ» hμ (compactRootVectors hR') k ↔
                                ∀ X : B,
                                  d.toLinearMap.baseChange ℂ
                                    (X : ℂ ⊗[ℝ] GroupLieAlgebra IK S) ∈
                                      reductiveLevelCorootSet (mulAutDifferential θ hs hsi) hCartan b →
                                  (highest X).re ≤ k) ∧
                              ∀ X : B,
                                d.toLinearMap.baseChange ℂ
                                  (X : ℂ ⊗[ℝ] GroupLieAlgebra IK S) ∈
                                    reductiveLevelCorootSet (mulAutDifferential θ hs hsi) hCartan b →
                                ∃ n : ℤ, highest X = (n : ℂ) / 2
```

## Lemma 4.19 — Pseudospherical types of a split linear group

Reference assessment. The compact and Cartan criteria and their component-character identifications are verified for possibly disconnected split linear groups.

**Langlands.RealCoveringGroups.original_linear_pseudospherical_types**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalLinearPseudosphericalTypes.lean).

```lean
theorem original_linear_pseudospherical_types
    {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK (cartanFixedSubgroup θ)]
    [LieGroup IK ∞ (cartanFixedSubgroup θ)] [BoundarylessManifold IK (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)]
    (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (hK : ContMDiff IK (Chart G) ∞ (KC).subtype)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)]
    (eA : Tangent T ≃ₗ[ℝ] a)
    (heA : let J : (SR ⟶ (T).X) →* (SR ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op SR)).hom
      ∀ v, (eA v : Tangent G) =
        LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J v)
    (ha : ∀ x : a, mulAutDifferential θ hs hi (x : Tangent G) = -(x : Tangent G))
    (hab : ∀ x y : a, ⁅(x : Tangent G), (y : Tangent G)⁆ = 0)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G)
    (rot : a.root → ℝ → KC)
    (hφ : ∀ i : a.root, IsNormalizedRootHom (C := ↥KC) (IG := Chart G) (IC := IK)
      a (KC).subtype θ hs hi i (φ i))
    (hr : ∀ i, IsNormalizedRootRotation (K := ↥KC) (IG := Chart G) (IK := IK)
      (KC).subtype (φ i) (rot i))
    (f : a.root → RealCoveringGroup.RealSL 2 →* (SR ⟶ G.X))
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f i))
    (hdf : ∀ i (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f i) 1 v = φ i (sl2TangentLieEquiv v))
    (χ : a.root → CharacterGroup RR T)
    (hχ : let : (j).left.IsOver (Spec RR) := ⟨Over.w j⟩
      ∀ i, χ i ≠ (0 : T ⟶ 𝔾ₘ RR) ∧ IsAlgebraicAdjointWeight G.X.left
        (T).X.left (j).left (χ i) (φ i sl2E))
    (hχall : let : (j).left.IsOver (Spec RR) := ⟨Over.w j⟩
      ∀ ξ : CharacterGroup RR T, ξ ≠ (0 : T ⟶ 𝔾ₘ RR) →
        (∃ X : Tangent G, X ≠ 0 ∧ IsAlgebraicAdjointWeight G.X.left (T).X.left (j).left ξ X) →
          ∃ i, χ i = ξ)
    (hdχ : ∀ i v, characterTangentFunctional T (χ i) v = i.1 (eA v))
    (c : a.root → CocharacterGroup RR T)
    (hdc : ∀ i, mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c i ≫ P.arrow))
      (1 : ℝˣ) (1 : ℝ) = φ i sl2H) :
    let : IsTopologicalGroup (SR ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
    let : IsTopologicalGroup ↥KC := topologicalGroup_of_lieGroup IK ∞
    let G₀ := Subgroup.connectedComponentOfOne (SR ⟶ G.X)
    let : G₀.Normal := connectedComponentOfOne_normal _
    let Q := (SR ⟶ G.X) ⧸ G₀
    let q := QuotientGroup.mk' G₀
    let qM := q.comp (MC).subtype
    let qK := q.comp (KC).subtype
    Function.Surjective qM ∧ Function.Surjective qK ∧ Finite Q ∧
      qK.ker = Subgroup.connectedComponentOfOne ↥KC ∧
      ∃ m : a.root → ↥MC,
        (∀ i, (m i : SR ⟶ G.X) = cocharacterRealMap (c i ≫ P.arrow) (-1)) ∧
        (∀ δ : ↥MC →* ℂˣ,
          ((∀ i, (δ (m i) : ℂ) ≠ -1) ↔ ∀ i, δ (m i) = 1) ∧
          ((∀ i, δ (m i) = 1) ↔ ∀ x ∈ qM.ker, δ x = 1) ∧
          ((∀ i, (δ (m i) : ℂ) ≠ -1) ↔ ∃! charQ : Q →* ℂˣ, charQ.comp qM = δ)) ∧
        ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
          (hV : Module.Finite ℂ V) (ρ : Representation ℂ ↥KC V) [Representation.IsIrreducible ρ]
          (hρ : IsSmoothFiniteRepresentation (I := IK) hV ρ),
          let L := HasRepresentationLevelAtMost hV ρ hρ
            (fun i ↦ rootCompactGenerator (rot i) (hr i).2.1) (1 / 2)
          (L ↔ ∀ k ∈ Subgroup.connectedComponentOfOne ↥KC, ρ k = 1) ∧
            (L ↔ Module.finrank ℂ V = 1 ∧ ∃! charQ : Q →* ℂˣ,
              ∀ k v, ρ k v = (charQ (qK k) : ℂ) • v)
```

## Lemma 4.20 — Restriction and comparison of complementary series

Reference assessment. The restriction and full-Cartan comparisons are verified in the algebraic (g,K)-module formulation. Unitarizability means existence of an invariant positive-definite Hermitian form.

**Langlands.RealCoveringGroups.exists_original_geometric_complementarySeries_prescribed_cartan_maps**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalGeometricArbitraryCartanComplementarySeries.lean).

```lean
theorem exists_original_geometric_complementarySeries_prescribed_cartan_maps
    (G₁ G₂ : Grp (Over S))
    [IsAffine G₁.X.left] [Smooth G₁.X.hom] [GeometricallyConnected G₁.X.hom]
    [IsAffine G₂.X.left] [Smooth G₂.X.hom] [GeometricallyConnected G₂.X.hom]
    (T₁ B₁ : Subobject G₁) (T₂ B₂ : Subobject G₂)
    (hT₁ : IsGeometricMaximalTorus ℝ ℂ G₁ T₁)
    (hT₂ : IsGeometricMaximalTorus ℝ ℂ G₂ T₂)
    (hSplit₁ : IsSplitTorus ℝ (T₁ : Grp (Over S)))
    (hSplit₂ : IsSplitTorus ℝ (T₂ : Grp (Over S)))
    (hB₁ : IsGeometricBorelSubgroup ℝ ℂ G₁ B₁)
    (hB₂ : IsGeometricBorelSubgroup ℝ ℂ G₂ B₂)
    (hTB₁ : T₁ ≤ B₁) (hTB₂ : T₂ ≤ B₂)
    (ϑ₁ : G₁ ⟶ G₁) (ϑ₂ : G₂ ⟶ G₂)
    (hϑ₁ : ϑ₁ ≫ ϑ₁ = 𝟙 G₁) (hϑ₂ : ϑ₂ ≫ ϑ₂ = 𝟙 G₂)
    (θ₁ : MulAut (pt ⟶ G₁.X)) (θ₂ : MulAut (pt ⟶ G₂.X))
    (hreal₁ : ∀ x, θ₁ x = x ≫ ϑ₁.hom.hom)
    (hreal₂ : ∀ x, θ₂ x = x ≫ ϑ₂.hom.hom)
    (hc₁ : @IsCompact (points ℝ G₁.X.left ℂ) (complexPointsTopology G₁.X.left)
      {z | z ≫ ϑ₁.hom.hom = points.map ℝ G₁.X.left Complex.conjAe.toAlgHom z})
    (hc₂ : @IsCompact (points ℝ G₂.X.left ℂ) (complexPointsTopology G₂.X.left)
      {z | z ≫ ϑ₂.hom.hom = points.map ℝ G₂.X.left Complex.conjAe.toAlgHom z})
    (hA₁ : borelThetaIntersection θ₁ (subgroupSchemePoints G₁ B₁ pt) =
      subgroupSchemePoints G₁ T₁ pt)
    (hA₂ : borelThetaIntersection θ₂ (subgroupSchemePoints G₂ B₂ pt) =
      subgroupSchemePoints G₂ T₂ pt) :
    let A₁ := (T₁ : Grp (Over S))
    let A₂ := (T₂ : Grp (Over S))
    let C₁ := (B₁ : Grp (Over S))
    let C₂ := (B₂ : Grp (Over S))
    let : IsClosedImmersion T₁.arrow.hom.hom.left := hT₁.1
    let : IsClosedImmersion T₂.arrow.hom.hom.left := hT₂.1
    let : IsClosedImmersion B₁.arrow.hom.hom.left :=
      isClosedSubgroupScheme_of_geometricBorel G₁ B₁ hB₁
    let : IsClosedImmersion B₂.arrow.hom.hom.left :=
      isClosedSubgroupScheme_of_geometricBorel G₂ B₂ hB₂
    let : IsAffine A₁.X.left := isAffine_of_isAffineHom T₁.arrow.hom.hom.left
    let : IsAffine A₂.X.left := isAffine_of_isAffineHom T₂.arrow.hom.hom.left
    let : IsAffine C₁.X.left := isAffine_of_isAffineHom B₁.arrow.hom.hom.left
    let : IsAffine C₂.X.left := isAffine_of_isAffineHom B₂.arrow.hom.hom.left
    let : Smooth A₁.X.hom := hSplit₁.smooth
    let : Smooth A₂.X.hom := hSplit₂.smooth
    let : Smooth C₁.X.hom := (smooth_geometricallyConnected_of_geometricBorel G₁ B₁ hB₁).1
    let : Smooth C₂.X.hom := (smooth_geometricallyConnected_of_geometricBorel G₂ B₂ hB₂).1
    let Q₁ := subgroupSchemePoints G₁ B₁ pt
    let Q₂ := subgroupSchemePoints G₂ B₂ pt
    let K₁ := cartanFixedSubgroup θ₁
    letI monoidK₁ : Monoid K₁ := (Subgroup.toGroup K₁).toMonoid
    let K₂ := cartanFixedSubgroup θ₂
    letI monoidK₂ : Monoid K₂ := (Subgroup.toGroup K₂).toMonoid
    let M₁ := compactCartanIntersection θ₁ Q₁
    let M₂ := compactCartanIntersection θ₂ Q₂
    let i₁ : (pt ⟶ C₁.X) →* (pt ⟶ G₁.X) :=
      ((yonedaGrp.map B₁.arrow).app (op pt)).hom
    let i₂ : (pt ⟶ C₂.X) →* (pt ⟶ G₂.X) :=
      ((yonedaGrp.map B₂.arrow).app (op pt)).hom
    let j₁ : (pt ⟶ A₁.X) →* (pt ⟶ G₁.X) :=
      ((yonedaGrp.map T₁.arrow).app (op pt)).hom
    let j₂ : (pt ⟶ A₂.X) →* (pt ⟶ G₂.X) :=
      ((yonedaGrp.map T₂.arrow).app (op pt)).hom
    let cT₁ := LieGroups.lieAlgebraModelEquiv (I := Chart A₁) (G := pt ⟶ A₁.X)
    let cT₂ := LieGroups.lieAlgebraModelEquiv (I := Chart A₂) (G := pt ⟶ A₂.X)
    ∃ (a₁ : LieSubalgebra ℝ (Tangent G₁)) (hCartan₁ : a₁.IsCartanSubalgebra)
      (a₂ : LieSubalgebra ℝ (Tangent G₂)) (hCartan₂ : a₂.IsCartanSubalgebra),
      let := hCartan₁
      let := hCartan₂
      ∃ (H₁ : a₁) (H₂ : a₂) (c₁ : a₁ ≃ₗ[ℝ] Model A₁) (c₂ : a₂ ≃ₗ[ℝ] Model A₂)
        (m₁ : Q₁ →* M₁) (m₂ : Q₂ →* M₂)
        (log₁ : Q₁ →* Multiplicative (Model A₁))
        (log₂ : Q₂ →* Multiplicative (Model A₂))
        (s₁ : A₁ ⟶ C₁) (p₁ : C₁ ⟶ A₁) (s₂ : A₂ ⟶ C₂) (p₂ : C₂ ⟶ A₂),
        (∀ α : a₁.root, α.1 H₁ ≠ 0) ∧ (∀ α : a₂.root, α.1 H₂ ≠ 0) ∧
        (LieGroups.homLieDifferential (I := Chart C₁) (J := Chart G₁) i₁).toLinearMap.range = a₁.toSubmodule ⊔
            (⨆ α : {α : a₁.root // 0 < α.1 H₁},
              (rootSpace a₁ (α.1.1 : a₁ → ℝ)).toSubmodule) ∧
        (LieGroups.homLieDifferential (I := Chart C₂) (J := Chart G₂) i₂).toLinearMap.range = a₂.toSubmodule ⊔
            (⨆ α : {α : a₂.root // 0 < α.1 H₂},
              (rootSpace a₂ (α.1.1 : a₂ → ℝ)).toSubmodule) ∧
        s₁ ≫ B₁.arrow = T₁.arrow ∧ s₁ ≫ p₁ = 𝟙 A₁ ∧
        s₂ ≫ B₂.arrow = T₂.arrow ∧ s₂ ≫ p₂ = 𝟙 A₂ ∧
        (∀ x : pt ⟶ C₁.X, (m₁ (i₁.rangeRestrict x) : pt ⟶ G₁.X) *
          j₁ (lieGroupExp (I := Chart A₁) (cT₁.symm (log₁ (i₁.rangeRestrict x)).toAdd)) =
            j₁ (x ≫ p₁.hom.hom)) ∧
        (∀ x : pt ⟶ C₂.X, (m₂ (i₂.rangeRestrict x) : pt ⟶ G₂.X) *
          j₂ (lieGroupExp (I := Chart A₂) (cT₂.symm (log₂ (i₂.rangeRestrict x)).toAdd)) =
            j₂ (x ≫ p₂.hom.hom)) ∧
        (∀ X : Tangent A₁, (c₁.symm (cT₁ X) : Tangent G₁) =
          LieGroups.homLieDifferential (I := Chart A₁) (J := Chart G₁) j₁ X) ∧
        (∀ X : Tangent A₂, (c₂.symm (cT₂ X) : Tangent G₂) =
          LieGroups.homLieDifferential (I := Chart A₂) (J := Chart G₂) j₂ X) ∧
        ∀ (e₀ : Tangent G₁ ≃ₗ⁅ℝ⁆ Tangent G₂) (hmap₀ : a₁.map e₀.toLieHom = a₂),
            let F := c₂.symm.trans ((e₀.ofSubalgebras a₁ a₂ hmap₀).symm.toLinearEquiv.trans c₁)
            let roots₁ := (Finset.univ.filter (fun α : a₁.root ↦ 0 < α.1 H₁)).image
              (fun α ↦ (α.1 : a₁ →ₗ[ℝ] ℝ).comp c₁.symm.toLinearMap)
            let roots₂ := (Finset.univ.filter (fun α : a₂.root ↦ 0 < α.1 H₂)).image
              (fun α ↦ (α.1 : a₂ →ₗ[ℝ] ℝ).comp c₂.symm.toLinearMap)
            let P := fun (δ : Representation ℂ M₁ ℂ) (ν : Model A₁ →ₗ[ℝ] ℂ) ↦
              normalizedPrincipalSeries (Chart G₁) Q₁ K₁ m₁ log₁ δ roots₁ ν
            let Q := fun (δ : Representation ℂ M₂ ℂ) (ν : Model A₂ →ₗ[ℝ] ℂ) ↦
              normalizedPrincipalSeries (Chart G₂) Q₂ K₂ m₂ log₂ δ roots₂ ν
            let : ∀ (δ : Representation ℂ M₁ ℂ) (ν : Model A₁ →ₗ[ℝ] ℂ),
                AddCommGroup (P δ ν).toSubmodule :=
              fun δ ν ↦ Submodule.addCommGroup (R := ℂ)
                (M := Representation.coindV Q₁.subtype
                  (normalizedInducingRepresentation m₁ log₁ δ roots₁ ν))
                (P δ ν).toSubmodule
            let : ∀ (δ : Representation ℂ M₂ ℂ) (ν : Model A₂ →ₗ[ℝ] ℂ),
                AddCommGroup (Q δ ν).toSubmodule :=
              fun δ ν ↦ Submodule.addCommGroup (R := ℂ)
                (M := Representation.coindV Q₂.subtype
                  (normalizedInducingRepresentation m₂ log₂ δ roots₂ ν))
                (Q δ ν).toSubmodule
            let C₁ := fun (δ : Representation ℂ M₁ ℂ) («μ» : Representation ℂ K₁ ℂ) ↦
              distinguishedComplementarySeries (A := Model A₁) (L := Tangent G₁)
                (W := fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ (P δ ν).toSubmodule)
                «μ» (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦
                  Subrepresentation.toRepresentation (A := ℂ) (G := K₁)
                    (W := Representation.coindV Q₁.subtype
                      (normalizedInducingRepresentation m₁ log₁ δ roots₁ ν))
                    (ρ := (Representation.coind Q₁.subtype
                      (normalizedInducingRepresentation m₁ log₁ δ roots₁ ν)).comp K₁.subtype)
                    (P δ ν))
                (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeriesLieAction (Chart G₁)
                  Q₁ K₁ m₁ log₁ δ roots₁ ν)
            let C₂ := fun (δ : Representation ℂ M₂ ℂ) («μ» : Representation ℂ K₂ ℂ) ↦
              distinguishedComplementarySeries (A := Model A₂) (L := Tangent G₂)
                (W := fun ν : Model A₂ →ₗ[ℝ] ℂ ↦ (Q δ ν).toSubmodule)
                «μ» (fun ν : Model A₂ →ₗ[ℝ] ℂ ↦
                  Subrepresentation.toRepresentation (A := ℂ) (G := K₂)
                    (W := Representation.coindV Q₂.subtype
                      (normalizedInducingRepresentation m₂ log₂ δ roots₂ ν))
                    (ρ := (Representation.coind Q₂.subtype
                      (normalizedInducingRepresentation m₂ log₂ δ roots₂ ν)).comp K₂.subtype)
                    (Q δ ν))
                (fun ν : Model A₂ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeriesLieAction (Chart G₂)
                  Q₂ K₂ m₂ log₂ δ roots₂ ν)
            C₁ (Representation.trivial ℂ M₁ ℂ) (Representation.trivial ℂ K₁ ℂ) =
              (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ ν.comp F.toLinearMap) ⁻¹'
                C₂ (Representation.trivial ℂ M₂ ℂ) (Representation.trivial ℂ K₂ ℂ) ∧
            ∀ (δ₁ : Representation ℂ M₁ ℂ) (δ₂ : Representation ℂ M₂ ℂ),
              (∀ x : M₁, (x : pt ⟶ G₁.X) ∈
                Subgroup.connectedComponentOfOne (pt ⟶ G₁.X) → δ₁ x = 1) →
              (∀ x : M₂, (x : pt ⟶ G₂.X) ∈
                Subgroup.connectedComponentOfOne (pt ⟶ G₂.X) → δ₂ x = 1) →
              ∃ (μ₁ : Representation ℂ K₁ ℂ) (μ₂ : Representation ℂ K₂ ℂ),
                μ₁.comp (Subgroup.inclusion
                  ((compactCartanIntersection_eq θ₁ Q₁).le.trans inf_le_right)) = δ₁ ∧
                μ₂.comp (Subgroup.inclusion
                  ((compactCartanIntersection_eq θ₂ Q₂).le.trans inf_le_right)) = δ₂ ∧
                (∀ x : (Subgroup.connectedComponentOfOne (pt ⟶ G₁.X)).comap K₁.subtype,
                  μ₁ (x : K₁) = 1) ∧
                (∀ x : (Subgroup.connectedComponentOfOne (pt ⟶ G₂.X)).comap K₂.subtype,
                  μ₂ (x : K₂) = 1) ∧
                C₁ δ₁ μ₁ = (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ ν.comp F.toLinearMap) ⁻¹'
                  C₂ δ₂ μ₂
```

**Langlands.RealCoveringGroups.exists_original_geometric_complementarySeries_prescribed_torus_maps**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalGeometricTorusMapComplementarySeries.lean).

```lean
theorem exists_original_geometric_complementarySeries_prescribed_torus_maps
    (G₁ G₂ : Grp (Over S))
    [IsAffine G₁.X.left] [Smooth G₁.X.hom] [GeometricallyConnected G₁.X.hom]
    [IsAffine G₂.X.left] [Smooth G₂.X.hom] [GeometricallyConnected G₂.X.hom]
    (T₁ B₁ : Subobject G₁) (T₂ B₂ : Subobject G₂)
    (hT₁ : IsGeometricMaximalTorus ℝ ℂ G₁ T₁)
    (hT₂ : IsGeometricMaximalTorus ℝ ℂ G₂ T₂)
    (hSplit₁ : IsSplitTorus ℝ (T₁ : Grp (Over S)))
    (hSplit₂ : IsSplitTorus ℝ (T₂ : Grp (Over S)))
    (hB₁ : IsGeometricBorelSubgroup ℝ ℂ G₁ B₁)
    (hB₂ : IsGeometricBorelSubgroup ℝ ℂ G₂ B₂)
    (hTB₁ : T₁ ≤ B₁) (hTB₂ : T₂ ≤ B₂)
    (ϑ₁ : G₁ ⟶ G₁) (ϑ₂ : G₂ ⟶ G₂)
    (hϑ₁ : ϑ₁ ≫ ϑ₁ = 𝟙 G₁) (hϑ₂ : ϑ₂ ≫ ϑ₂ = 𝟙 G₂)
    (θ₁ : MulAut (pt ⟶ G₁.X)) (θ₂ : MulAut (pt ⟶ G₂.X))
    (hreal₁ : ∀ x, θ₁ x = x ≫ ϑ₁.hom.hom)
    (hreal₂ : ∀ x, θ₂ x = x ≫ ϑ₂.hom.hom)
    (hc₁ : @IsCompact (points ℝ G₁.X.left ℂ) (complexPointsTopology G₁.X.left)
      {z | z ≫ ϑ₁.hom.hom = points.map ℝ G₁.X.left Complex.conjAe.toAlgHom z})
    (hc₂ : @IsCompact (points ℝ G₂.X.left ℂ) (complexPointsTopology G₂.X.left)
      {z | z ≫ ϑ₂.hom.hom = points.map ℝ G₂.X.left Complex.conjAe.toAlgHom z})
    (hA₁ : borelThetaIntersection θ₁ (subgroupSchemePoints G₁ B₁ pt) =
      subgroupSchemePoints G₁ T₁ pt)
    (hA₂ : borelThetaIntersection θ₂ (subgroupSchemePoints G₂ B₂ pt) =
      subgroupSchemePoints G₂ T₂ pt) :
    let A₁ := (T₁ : Grp (Over S))
    let A₂ := (T₂ : Grp (Over S))
    let C₁ := (B₁ : Grp (Over S))
    let C₂ := (B₂ : Grp (Over S))
    let : IsClosedImmersion T₁.arrow.hom.hom.left := hT₁.1
    let : IsClosedImmersion T₂.arrow.hom.hom.left := hT₂.1
    let : IsClosedImmersion B₁.arrow.hom.hom.left :=
      isClosedSubgroupScheme_of_geometricBorel G₁ B₁ hB₁
    let : IsClosedImmersion B₂.arrow.hom.hom.left :=
      isClosedSubgroupScheme_of_geometricBorel G₂ B₂ hB₂
    let : IsAffine A₁.X.left := isAffine_of_isAffineHom T₁.arrow.hom.hom.left
    let : IsAffine A₂.X.left := isAffine_of_isAffineHom T₂.arrow.hom.hom.left
    let : IsAffine C₁.X.left := isAffine_of_isAffineHom B₁.arrow.hom.hom.left
    let : IsAffine C₂.X.left := isAffine_of_isAffineHom B₂.arrow.hom.hom.left
    let : Smooth A₁.X.hom := hSplit₁.smooth
    let : Smooth A₂.X.hom := hSplit₂.smooth
    let : Smooth C₁.X.hom := (smooth_geometricallyConnected_of_geometricBorel G₁ B₁ hB₁).1
    let : Smooth C₂.X.hom := (smooth_geometricallyConnected_of_geometricBorel G₂ B₂ hB₂).1
    let Q₁ := subgroupSchemePoints G₁ B₁ pt
    let Q₂ := subgroupSchemePoints G₂ B₂ pt
    let K₁ := cartanFixedSubgroup θ₁
    letI monoidK₁ : Monoid K₁ := (Subgroup.toGroup K₁).toMonoid
    let K₂ := cartanFixedSubgroup θ₂
    letI monoidK₂ : Monoid K₂ := (Subgroup.toGroup K₂).toMonoid
    let M₁ := compactCartanIntersection θ₁ Q₁
    let M₂ := compactCartanIntersection θ₂ Q₂
    let i₁ : (pt ⟶ C₁.X) →* (pt ⟶ G₁.X) :=
      ((yonedaGrp.map B₁.arrow).app (op pt)).hom
    let i₂ : (pt ⟶ C₂.X) →* (pt ⟶ G₂.X) :=
      ((yonedaGrp.map B₂.arrow).app (op pt)).hom
    let j₁ : (pt ⟶ A₁.X) →* (pt ⟶ G₁.X) :=
      ((yonedaGrp.map T₁.arrow).app (op pt)).hom
    let j₂ : (pt ⟶ A₂.X) →* (pt ⟶ G₂.X) :=
      ((yonedaGrp.map T₂.arrow).app (op pt)).hom
    let cT₁ := LieGroups.lieAlgebraModelEquiv (I := Chart A₁) (G := pt ⟶ A₁.X)
    let cT₂ := LieGroups.lieAlgebraModelEquiv (I := Chart A₂) (G := pt ⟶ A₂.X)
    ∃ (a₁ : LieSubalgebra ℝ (Tangent G₁)) (hCartan₁ : a₁.IsCartanSubalgebra)
      (a₂ : LieSubalgebra ℝ (Tangent G₂)) (hCartan₂ : a₂.IsCartanSubalgebra),
      let := hCartan₁
      let := hCartan₂
      ∃ (H₁ : a₁) (H₂ : a₂) (c₁ : a₁ ≃ₗ[ℝ] Model A₁) (c₂ : a₂ ≃ₗ[ℝ] Model A₂)
        (m₁ : Q₁ →* M₁) (m₂ : Q₂ →* M₂)
        (log₁ : Q₁ →* Multiplicative (Model A₁))
        (log₂ : Q₂ →* Multiplicative (Model A₂))
        (s₁ : A₁ ⟶ C₁) (p₁ : C₁ ⟶ A₁) (s₂ : A₂ ⟶ C₂) (p₂ : C₂ ⟶ A₂),
        (∀ α : a₁.root, α.1 H₁ ≠ 0) ∧ (∀ α : a₂.root, α.1 H₂ ≠ 0) ∧
        (LieGroups.homLieDifferential (I := Chart C₁) (J := Chart G₁) i₁).toLinearMap.range = a₁.toSubmodule ⊔
            (⨆ α : {α : a₁.root // 0 < α.1 H₁},
              (rootSpace a₁ (α.1.1 : a₁ → ℝ)).toSubmodule) ∧
        (LieGroups.homLieDifferential (I := Chart C₂) (J := Chart G₂) i₂).toLinearMap.range = a₂.toSubmodule ⊔
            (⨆ α : {α : a₂.root // 0 < α.1 H₂},
              (rootSpace a₂ (α.1.1 : a₂ → ℝ)).toSubmodule) ∧
        s₁ ≫ B₁.arrow = T₁.arrow ∧ s₁ ≫ p₁ = 𝟙 A₁ ∧
        s₂ ≫ B₂.arrow = T₂.arrow ∧ s₂ ≫ p₂ = 𝟙 A₂ ∧
        (∀ x : pt ⟶ C₁.X, (m₁ (i₁.rangeRestrict x) : pt ⟶ G₁.X) *
          j₁ (lieGroupExp (I := Chart A₁) (cT₁.symm (log₁ (i₁.rangeRestrict x)).toAdd)) =
            j₁ (x ≫ p₁.hom.hom)) ∧
        (∀ x : pt ⟶ C₂.X, (m₂ (i₂.rangeRestrict x) : pt ⟶ G₂.X) *
          j₂ (lieGroupExp (I := Chart A₂) (cT₂.symm (log₂ (i₂.rangeRestrict x)).toAdd)) =
            j₂ (x ≫ p₂.hom.hom)) ∧
        (∀ X : Tangent A₁, (c₁.symm (cT₁ X) : Tangent G₁) =
          LieGroups.homLieDifferential (I := Chart A₁) (J := Chart G₁) j₁ X) ∧
        (∀ X : Tangent A₂, (c₂.symm (cT₂ X) : Tangent G₂) =
          LieGroups.homLieDifferential (I := Chart A₂) (J := Chart G₂) j₂ X) ∧
        ∀ (e₀ : Tangent G₁ ≃ₗ⁅ℝ⁆ Tangent G₂),
          (LieGroups.homLieDifferential (I := Chart A₁) (J := Chart G₁) j₁).toLinearMap.range.map e₀.toLinearEquiv.toLinearMap =
              (LieGroups.homLieDifferential (I := Chart A₂) (J := Chart G₂) j₂).toLinearMap.range →
          ∃ hmap₀ : a₁.map e₀.toLieHom = a₂,
            let F := c₂.symm.trans ((e₀.ofSubalgebras a₁ a₂ hmap₀).symm.toLinearEquiv.trans c₁)
            let roots₁ := (Finset.univ.filter (fun α : a₁.root ↦ 0 < α.1 H₁)).image
              (fun α ↦ (α.1 : a₁ →ₗ[ℝ] ℝ).comp c₁.symm.toLinearMap)
            let roots₂ := (Finset.univ.filter (fun α : a₂.root ↦ 0 < α.1 H₂)).image
              (fun α ↦ (α.1 : a₂ →ₗ[ℝ] ℝ).comp c₂.symm.toLinearMap)
            let P := fun (δ : Representation ℂ M₁ ℂ) (ν : Model A₁ →ₗ[ℝ] ℂ) ↦
              normalizedPrincipalSeries (Chart G₁) Q₁ K₁ m₁ log₁ δ roots₁ ν
            let Q := fun (δ : Representation ℂ M₂ ℂ) (ν : Model A₂ →ₗ[ℝ] ℂ) ↦
              normalizedPrincipalSeries (Chart G₂) Q₂ K₂ m₂ log₂ δ roots₂ ν
            let : ∀ (δ : Representation ℂ M₁ ℂ) (ν : Model A₁ →ₗ[ℝ] ℂ),
                AddCommGroup (P δ ν).toSubmodule :=
              fun δ ν ↦ Submodule.addCommGroup (R := ℂ)
                (M := Representation.coindV Q₁.subtype
                  (normalizedInducingRepresentation m₁ log₁ δ roots₁ ν))
                (P δ ν).toSubmodule
            let : ∀ (δ : Representation ℂ M₂ ℂ) (ν : Model A₂ →ₗ[ℝ] ℂ),
                AddCommGroup (Q δ ν).toSubmodule :=
              fun δ ν ↦ Submodule.addCommGroup (R := ℂ)
                (M := Representation.coindV Q₂.subtype
                  (normalizedInducingRepresentation m₂ log₂ δ roots₂ ν))
                (Q δ ν).toSubmodule
            let C₁ := fun (δ : Representation ℂ M₁ ℂ) («μ» : Representation ℂ K₁ ℂ) ↦
              distinguishedComplementarySeries (A := Model A₁) (L := Tangent G₁)
                (W := fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ (P δ ν).toSubmodule)
                «μ» (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦
                  Subrepresentation.toRepresentation (A := ℂ) (G := K₁)
                    (W := Representation.coindV Q₁.subtype
                      (normalizedInducingRepresentation m₁ log₁ δ roots₁ ν))
                    (ρ := (Representation.coind Q₁.subtype
                      (normalizedInducingRepresentation m₁ log₁ δ roots₁ ν)).comp K₁.subtype)
                    (P δ ν))
                (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeriesLieAction (Chart G₁)
                  Q₁ K₁ m₁ log₁ δ roots₁ ν)
            let C₂ := fun (δ : Representation ℂ M₂ ℂ) («μ» : Representation ℂ K₂ ℂ) ↦
              distinguishedComplementarySeries (A := Model A₂) (L := Tangent G₂)
                (W := fun ν : Model A₂ →ₗ[ℝ] ℂ ↦ (Q δ ν).toSubmodule)
                «μ» (fun ν : Model A₂ →ₗ[ℝ] ℂ ↦
                  Subrepresentation.toRepresentation (A := ℂ) (G := K₂)
                    (W := Representation.coindV Q₂.subtype
                      (normalizedInducingRepresentation m₂ log₂ δ roots₂ ν))
                    (ρ := (Representation.coind Q₂.subtype
                      (normalizedInducingRepresentation m₂ log₂ δ roots₂ ν)).comp K₂.subtype)
                    (Q δ ν))
                (fun ν : Model A₂ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeriesLieAction (Chart G₂)
                  Q₂ K₂ m₂ log₂ δ roots₂ ν)
            C₁ (Representation.trivial ℂ M₁ ℂ) (Representation.trivial ℂ K₁ ℂ) =
              (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ ν.comp F.toLinearMap) ⁻¹'
                C₂ (Representation.trivial ℂ M₂ ℂ) (Representation.trivial ℂ K₂ ℂ) ∧
            ∀ (δ₁ : Representation ℂ M₁ ℂ) (δ₂ : Representation ℂ M₂ ℂ),
              (∀ x : M₁, (x : pt ⟶ G₁.X) ∈
                Subgroup.connectedComponentOfOne (pt ⟶ G₁.X) → δ₁ x = 1) →
              (∀ x : M₂, (x : pt ⟶ G₂.X) ∈
                Subgroup.connectedComponentOfOne (pt ⟶ G₂.X) → δ₂ x = 1) →
              ∃ (μ₁ : Representation ℂ K₁ ℂ) (μ₂ : Representation ℂ K₂ ℂ),
                μ₁.comp (Subgroup.inclusion
                  ((compactCartanIntersection_eq θ₁ Q₁).le.trans inf_le_right)) = δ₁ ∧
                μ₂.comp (Subgroup.inclusion
                  ((compactCartanIntersection_eq θ₂ Q₂).le.trans inf_le_right)) = δ₂ ∧
                (∀ x : (Subgroup.connectedComponentOfOne (pt ⟶ G₁.X)).comap K₁.subtype,
                  μ₁ (x : K₁) = 1) ∧
                (∀ x : (Subgroup.connectedComponentOfOne (pt ⟶ G₂.X)).comap K₂.subtype,
                  μ₂ (x : K₂) = 1) ∧
                C₁ δ₁ μ₁ = (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ ν.comp F.toLinearMap) ⁻¹'
                C₂ δ₂ μ₂
```

**Langlands.RealCoveringGroups.isUnitarizable_iff_comp_finiteIndex**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/FiniteIndexUnitarity.lean).

```lean
theorem isUnitarizable_iff_comp_finiteIndex [Nontrivial V]
    (H : Subgroup K) [H.FiniteIndex]
    (ρ : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (adj : K → L → L)
    (hcov : ∀ k X v, ρ k (σ X v) = σ (adj k X) (ρ k v))
    (hirr : ∀ S : Submodule ℂ V,
      (∀ k v, v ∈ S → ρ k v ∈ S) → (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤) :
    IsUnitarizable ρ σ ↔ IsUnitarizable (ρ.comp H.subtype) σ
```

## Lemma 5.1 — Central characters of the covering compact Cartan

Reference assessment. Lean verifies the corrected restriction bijection in part (1), including the named exclusions of all split Spin groups of rank at least two and all even-rank split symplectic groups. Both named families in part (2) are verified.

**Langlands.RealCoveringGroups.exists_original_pseudospherical_global_central_character_bijection**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalPseudosphericalCentralCharacters.lean).

```lean
theorem exists_original_pseudospherical_global_central_character_bijection
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (hSp : ∀ n : ℕ, 1 ≤ n →
      ¬ Nonempty ((S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin (2 * n)) ℝ))
    (hSpin : ∀ r : ℕ, 2 ≤ r → ¬ Nonempty ((S ⟶ G.X) ≃ₜ* spinGroup
      (QuadraticMap.weightedSumSquares ℝ
        (Sum.elim (fun _ : Fin (r + 1) ↦ (1 : ℝ))
          (fun _ : Fin r ↦ (-1 : ℝ)))))) :
    let B := subgroupSchemePoints G B₀ S
    let A := borelThetaIntersection θ B
    let Kt := C.preimage (cartanFixedSubgroup θ)
    let D := C.preimage (compactCartanIntersection θ B)
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ Tangent) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent)
            (rot : a.root → ℝ → Kt)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a φ rot),
            let P : ObjectProperty (FDRep ℂ D) :=
              fun δ ↦ (preimageCover C (compactCartanIntersection θ B)).IsGenuine δ.ρ ∧
                IsPseudosphericalMType hR δ.ρ
            let X := Quotient (isIsomorphicSetoid P.FullSubcategory)
            ∃ (j : Subgroup.center E →* Subgroup.center D)
              (e : X ≃ {χ : Subgroup.center E →* ℂˣ |
                χ ⟨C.z, z_mem_center C⟩ = -1}),
              (∀ z, (((j z : D) : E)) = (z : E)) ∧
              ∀ (δ : P.FullSubcategory) (z : Subgroup.center E) (v : δ.obj),
                δ.obj.ρ (j z : D) v =
                  (((e (Quotient.mk _ δ)).1 z : ℂ) • v)
```

## Proposition 5.2 — Extension to the maximal compact group

Reference assessment. For the given Borel and connected double cover, Lean verifies the unique same-space extension and the restriction bijection for all pseudospherical types.

**Langlands.RealCoveringGroups.exists_original_pseudospherical_compact_extension**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/NormalizedFamilyOnSplitCartan.lean).

```lean
theorem exists_original_pseudospherical_compact_extension
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀) :
    let Q := subgroupSchemePoints G B₀ S
    let A := borelThetaIntersection θ Q
    let Kt := C.preimage (cartanFixedSubgroup θ)
    let Mt := C.preimage (compactCartanIntersection θ Q)
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ 𝔤[G]) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤[G]) (rot : a.root → ℝ → Kt)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C Q (cartanFixedSubgroup θ) (compactCartanIntersection θ Q) θ hs hsi a φ rot),
            (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
              (hV : Module.Finite ℂ V) (δ : Representation ℂ Mt V),
              IsPseudosphericalMType hR δ → ∃! σ : Representation ℂ Kt V,
                isSmoothHalfLevelExtension (q := nK) hV (coveredCartanInclusion hR)
                  (compactRootVectors hR) δ σ) ∧
            ∃ q : {τ : CompactType (I := IK) (K := Kt) // IsPseudosphericalCompactType hR τ} ≃
                Quotient (isIsomorphicSetoid (pseudosphericalCartanRepresentations hR).FullSubcategory),
              ∀ τ : (pseudosphericalCompactRepresentations hR).FullSubcategory,
                let res := Action.res (FGModuleCat ℂ) (coveredCartanInclusion hR)
                ∃ hres : pseudosphericalCartanRepresentations hR (res.obj τ.obj),
                  q ⟨compactTypeMk τ.obj τ.property.choose τ.property.choose_spec.1,
                    (hasCompactTypeLevelAtMost_mk (compactRootVectors hR) (1 / 2)
                      τ.obj τ.property.choose τ.property.choose_spec.1).mpr τ.property.choose_spec.2⟩ =
                    Quotient.mk _ ⟨res.obj τ.obj, hres⟩
```

## Lemma 5.4 — Transitivity of the real-form normalizer

Reference assessment. Lean verifies the lifts of complex normalizer conjugations to the original connected double cover and transitivity on both genuine pseudospherical type spaces.

**Langlands.RealCoveringGroups.exists_original_pseudospherical_normalizer_transitivity**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalPseudosphericalNormalizerTransitivity.lean).

```lean
theorem exists_original_pseudospherical_normalizer_transitivity
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀) :
    let B := subgroupSchemePoints G B₀ S
    let A := borelThetaIntersection θ B
    let Kt := C.preimage (cartanFixedSubgroup θ)
    let D := C.preimage (compactCartanIntersection θ B)
    let j := realPointComplexificationHom G
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ Tangent) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent)
            (rot : a.root → ℝ → Kt)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a φ rot),
            (∀ δ₁ δ₂ : FDRep ℂ D,
              (preimageCover C (compactCartanIntersection θ B)).IsGenuine δ₁.ρ →
              (preimageCover C (compactCartanIntersection θ B)).IsGenuine δ₂.ρ →
              IsPseudosphericalMType hR δ₁.ρ → IsPseudosphericalMType hR δ₂.ρ →
              ∃ (g : CG[G]) (α : E ≃ₜ* E) (αM : D ≃ₜ* D) (αK : Kt ≃ₜ* Kt),
                g ∈ Subgroup.normalizer (j.range : Set CG[G]) ∧
                (∀ x : E, j (C.proj (α x)) = g * j (C.proj x) * g⁻¹) ∧
                α C.z = C.z ∧
                (∀ x : D, (αM x : E) = α (x : E)) ∧
                (∀ x : Kt, (αK x : E) = α (x : E)) ∧
                Nonempty (Representation.Equiv (δ₁.ρ.comp αM.toMulEquiv.toMonoidHom) δ₂.ρ)) ∧
            (∀ μ₁ μ₂ : FDRep ℂ Kt,
              (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ₁.ρ →
              (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ₂.ρ →
              pseudosphericalCompactRepresentations hR μ₁ →
              pseudosphericalCompactRepresentations hR μ₂ →
              ∃ (g : CG[G]) (α : E ≃ₜ* E) (αM : D ≃ₜ* D) (αK : Kt ≃ₜ* Kt),
                g ∈ Subgroup.normalizer (j.range : Set CG[G]) ∧
                (∀ x : E, j (C.proj (α x)) = g * j (C.proj x) * g⁻¹) ∧
                α C.z = C.z ∧
                (∀ x : D, (αM x : E) = α (x : E)) ∧
                (∀ x : Kt, (αK x : E) = α (x : E)) ∧
                Nonempty (Representation.Equiv (μ₁.ρ.comp αK.toMulEquiv.toMonoidHom) μ₂.ρ))
```

## Definition 5.5 — The distinguished constituent

Reference assessment. Lean verifies multiplicity one and the unique irreducible constituent of the original normalized principal series containing the compact extension, for every genuine pseudospherical inducing type and complex parameter.

**Langlands.RealCoveringGroups.HasDistinguishedJointTypeSubquotient**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/DistinguishedInducedConstituent.lean).

```lean
def HasDistinguishedJointTypeSubquotient
    (μ : Representation ℂ K U) (ρ : Representation ℂ K W)
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ W) : Prop
```

**Langlands.RealCoveringGroups.distinguishedJointConstituent**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ChosenDistinguishedConstituent.lean).

```lean
abbrev distinguishedJointConstituent (h : HasDistinguishedJointTypeSubquotient μ ρ d)
```

**Langlands.RealCoveringGroups.distinguishedJointRepresentation**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/NormalizedDistinguishedHarishChandra.lean).

```lean
def distinguishedJointRepresentation
    {K g U : Type*} {V : Type u} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {μ : Representation ℂ K U} {ρ : Representation ℂ K V}
    {d : g →ₗ⁅ℂ⁆ Module.End ℂ V} (hJ : HasDistinguishedJointTypeSubquotient μ ρ d) :
    JointRepresentation.{u} K g
```

**Langlands.RealCoveringGroups.exists_original_distinguished_constituent**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalDistinguishedConstituent.lean).

```lean
theorem exists_original_distinguished_constituent
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (Ehat Ghat : Type*) [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat]
    [CompleteSpace Ehat] [FiniteDimensional ℝ Ehat]
    [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat] [ConnectedSpace Ghat]
    [ChartedSpace Ehat Ghat] [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat]
    (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ G.X) Ghat)
    (hC : IsLieGroupDoubleCover (IE := 𝓘(ℝ, Ehat)) (IG := Chart G) C) :
    HasOriginalDistinguishedConstituent G B θ Ehat Ghat C
```

## Proposition 5.6 — Pseudospherical parameters at fixed infinitesimal character

Reference assessment. Lean verifies the original class bijections in parts (1)–(3), using the distinguished constituents of Definition 5.5 at each normalized infinitesimal character. In corrected part (4), equality of the Cartan types for the two normalized families permits direct application of corrected Lemma 5.1(1) under its group exclusions. The central-character bijections evaluate by the scalar action on every representative.

**Langlands.RealCoveringGroups.exists_original_pseudospherical_class_bijections**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalPseudosphericalClassBijections.lean).

```lean
theorem exists_original_pseudospherical_class_bijections
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (Ehat : Type*) (Ghat : Type u) [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat]
    [CompleteSpace Ehat] [FiniteDimensional ℝ Ehat]
    [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat] [ConnectedSpace Ghat]
    [ChartedSpace Ehat Ghat] [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat]
    (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ G.X) Ghat)
    (hC : IsLieGroupDoubleCover (IE := 𝓘(ℝ, Ehat)) (IG := Chart G) C) :
    let Q := subgroupSchemePoints G B pt
    let K := cartanFixedSubgroup θ
    let M := compactCartanIntersection θ Q
    let Qhat := C.preimage Q
    let Khat := C.preimage K
    let Mhat := C.preimage M
    ∃ (T : Subobject G) (hT : IsGeometricMaximalTorus ℝ ℂ G T)
      (hSplit : IsSplitTorus ℝ (T : Grp (Over S))),
      T ≤ B ∧ borelThetaIntersection θ Q = subgroupSchemePoints G T pt ∧
      HasOriginalPseudosphericalClassBijectionsOnCartan G B T hT hSplit θ Ehat Ghat C
```

**Langlands.RealCoveringGroups.exists_covering_pseudospherical_class_bijections**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CoveringPseudosphericalClassBijections.lean).

```lean
theorem exists_covering_pseudospherical_class_bijections
    {EG EE EB EK ET G A : Type*} {E : Type u}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [FiniteDimensional ℝ EE]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [Group E] [TopologicalSpace E] [T2Space E] [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    [LieAlgebra.IsSimple ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, EG)) (IE := 𝓘(ℝ, EE)) C)
    (B : Subgroup G) (θ : MulAut G)
    (hs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ) (hsi : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    [ChartedSpace EB (C.preimage B)] [LieGroup 𝓘(ℝ, EB) ∞ (C.preimage B)]
    [ChartedSpace EK (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup 𝓘(ℝ, EK) ∞ (C.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
    [ConnectedSpace (C.preimage (cartanFixedSubgroup θ))]
    [Finite (C.preimage (compactCartanIntersection θ B))]
    [ChartedSpace ET (borelThetaIntersection θ B)]
    [LieGroup 𝓘(ℝ, ET) ∞ (borelThetaIntersection θ B)]
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EE) ∞ (C.preimage B).subtype)
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EE) ∞ (C.preimage (cartanFixedSubgroup θ)).subtype)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) [a.IsCartanSubalgebra]
    (hcartan : IsCartanInvolution (mulAutDifferential θ hs hsi))
    (hneg : ∀ X : a, mulAutDifferential θ hs hsi (X : GroupLieAlgebra 𝓘(ℝ, EG) G) =
      -(X : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (rot : a.root → ℝ → C.preimage (cartanFixedSubgroup θ))
    (hR : IsNormalizedRootFamily (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK)) (IA := 𝓘(ℝ, ET))
      C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a φ rot)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (hgenM : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤)
    (hcomm : ∀ x y : borelThetaIntersection θ B, Commute (x : G) (y : G))
    {n : ℕ} (R : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hRs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ R)
    (hRi : Function.Injective R)
    (hRθ : ∀ x, (R (θ x) : Matrix (Fin n) (Fin n) ℝ) =
      (↑((R x)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (H : a) (hH : ∀ X : GroupLieAlgebra 𝓘(ℝ, EG) G,
      ⁅(H : GroupLieAlgebra 𝓘(ℝ, EG) G), X⁆ = 0 ↔ X ∈ a)
    (hreg : ∀ α : a.root, α.1 H ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      (C.proj.comp (C.preimage B).subtype)).toLinearMap.range = a.toSubmodule ⊔
        (⨆ α : {α : a.root // 0 < α.1 H}, (rootSpace a (α.1.1 : a → ℝ)).toSubmodule))
    (c : a ≃ₗ[ℝ] A) (m : C.preimage B →* C.preimage (compactCartanIntersection θ B))
    (hm : Continuous m) (logA : C.preimage B →* Multiplicative A)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun x : C.preimage B ↦ (logA x).toAdd))
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) (C.preimage B))
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (C.proj.comp (C.preimage B).subtype) 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun x : C.preimage B ↦ (logA x).toAdd) 1 Y =
        c ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (C.proj.comp (C.preimage B).subtype) 1 Y, hY⟩)
    (hret : ∀ x : C.preimage (compactCartanIntersection θ B), m (Subgroup.inclusion
      (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_left)) x) = x)
    (hlogM : logA.comp (Subgroup.inclusion
      (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_left))) = 1)
    (b : E → C.preimage B) (k : E → C.preimage (cartanFixedSubgroup θ))
    (hb : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EB) ∞ b) (hk : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EK) ∞ k)
    (hprod : ∀ x, (b x : E) * (k x : E) = x) :
    let K := cartanFixedSubgroup θ
    let Khat := C.preimage K
    let Bhat := C.preimage B
    let g := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EE) E
    let Z := Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)
    let : IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G) := hR.2.2.2.2.1
    let : MulAction (IsKilling.rootSystem a).weylGroup (A →ₗ[ℝ] ℂ) :=
      originalComplexInducingParameterAction a c
    let roots := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H)).image
      (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    let Q := genuinePseudosphericalCompactRepresentations hR
    let D := genuinePseudosphericalCartanRepresentations hR
    let res := Action.res (FGModuleCat ℂ) (coveredCartanInclusion hR)
    ∃ (χ : (A →ₗ[ℝ] ℂ) → (Z →ₐ[ℂ] ℂ))
      (r : Quotient (isIsomorphicSetoid Q.FullSubcategory) ≃
        Quotient (isIsomorphicSetoid D.FullSubcategory)),
      (∀ ν ν', χ ν = χ ν' ↔ ∃ w : (IsKilling.rootSystem a).weylGroup, ν = w • ν') ∧
      (∀ a₀ : Q.FullSubcategory, ∃ hd : D (res.obj a₀.obj),
        r (Quotient.mk _ a₀) = Quotient.mk _ ⟨res.obj a₀.obj, hd⟩) ∧
      ∀ ν : A →ₗ[ℝ] ℂ,
        let JProp : JointRepresentation.{u} Khat g → Prop :=
          genuineHarishChandraRepresentationsContainingCompactType C K EK Q (χ ν)
        ∃ e : Quotient (isIsomorphicSetoid Q.FullSubcategory) ≃
            JointRepresentation.IsomorphismClasses JProp,
          (∀ (a₀ : Q.FullSubcategory) (X : {X // JProp X}),
            e (Quotient.mk _ a₀) = Quotient.mk _ X ↔ X.1.ContainsCompactType a₀.obj) ∧
          ∀ d₀ : D.FullSubcategory,
            ∃ (μ : Representation ℂ Khat d₀.obj) (hμ : Q (FDRep.of μ)),
              μ.comp (coveredCartanInclusion hR) = d₀.obj.ρ ∧
              r (Quotient.mk _ ⟨FDRep.of μ, hμ⟩) = Quotient.mk _ d₀ ∧
              let P := normalizedPrincipalSeries 𝓘(ℝ, EE) Bhat Khat m logA d₀.obj.ρ roots ν
              let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
              let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EE) Bhat Khat m logA d₀.obj.ρ roots ν
              ∃ (hJ : HasDistinguishedJointTypeSubquotient (W := P.toSubmodule) μ P.toRepresentation d)
                (hJP : JProp (distinguishedJointRepresentation (V := P.toSubmodule) hJ)),
                (r.symm.trans e) (Quotient.mk _ d₀) =
                  Quotient.mk _ ⟨distinguishedJointRepresentation (V := P.toSubmodule) hJ, hJP⟩
```

## Definition 6.1 — The associated root datum

Reference assessment. The prescribed lattices, associated root data, and associated split-group definition are formalized. The centre-image comparison is a separate assertion.

**Langlands.RealCoveringGroups.associatedRootDatum**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedRootDatum.lean).

```lean
def associatedRootDatum (P : RootPairing ι ℚ X Y) [Finite ι] [P.IsRootSystem]
    [P.IsCrystallographic] :
    let L := associatedCocharacterLattice P (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap
      (P.corootSpan ℤ)
    RootDatum ι (Dual ℤ L) L
```

**Langlands.RealCoveringGroups.associatedDualRootDatum**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedRootDatum.lean).

```lean
def associatedDualRootDatum [P.IsNotG2] (long : ι)
    (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long)) :
    let L := associatedCocharacterLattice P.flip (associatedDualScaling P long).toLinearMap
      (P.corootSpan ℤ)
    RootDatum ι (Dual ℤ L) L
```

**Langlands.RealCoveringGroups.IsAssociatedSplitLinearGroup**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedSplitLinearGroup.lean).

```lean
def IsAssociatedSplitLinearGroup (long : I)
    (hmax : ∀ i, P.RootForm (P.root i) (P.root i) ≤ P.RootForm (P.root long) (P.root long))
    (G : Grp (Over S)) (T : Subobject G) : Prop
```

**Langlands.RealCoveringGroups.associatedSplitLinearGroup**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedSplitLinearGroup.lean).

```lean
def associatedSplitLinearGroup
    (h : ∃ (G : Grp (Over S)) (T : Subobject G), IsAssociatedSplitLinearGroup P long hmax G T) :
    Grp (Over S)
```

## Lemma 6.3 — The image of the associated Cartan map

Reference assessment. Lean verifies both centre-image equalities on the original embedded Cartans for the map prescribed by Definition 6.1 in every root-system case. The transitive axiom check reports only propext, Classical.choice, and Quot.sound.

**Langlands.RealCoveringGroups.exists_original_associated_cartan_images**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalAssociatedCartanImage.lean).

```lean
theorem exists_original_associated_cartan_images
    [ConnectedSpace E] (hG : IsGeometricallyAlmostSimple ℝ ℂ G) :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
    let : IsCommMonObj (T[P]).X := hT.isCommMonObj
    ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
      (htri : IsTriangularizable ℝ a 𝔤) (hkill : IsKilling ℝ 𝔤),
      let := ha
      let := htri
      let := hkill
      let : Module ℚ a := Module.compHom a (algebraMap ℚ ℝ)
      let : Module ℚ (Module.Dual ℝ a) := Module.compHom (Module.Dual ℝ a) (algebraMap ℚ ℝ)
      let : IsScalarTower ℚ ℝ a := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
      let : IsScalarTower ℚ ℝ (Module.Dual ℝ a) :=
        IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
      let Q := (IsKilling.rootSystem a).restrictScalarsRat
      ∀ (long : a.root)
        (hmax : ∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long)),
        let : Nonempty a.root := ⟨long⟩
        let := originalAssociatedImage_simple G hG
        let : Q.IsIrreducible := rationalRootPairing_isIrreducible (IsKilling.rootSystem a)
        ∀ (G' : Grp (Over (Spec R))) (P' : Subobject G')
          (ϑ' : G' ⟶ G') (_hϑ' : ϑ' ≫ ϑ' = 𝟙 G')
          (θ' : MulAut (S ⟶ G'.X)) (_hθ' : ∀ x, θ' x = x ≫ ϑ'.hom.hom)
          (B' : Subgroup (S ⟶ G'.X))
          (_hA' : borelThetaIntersection θ' B' = subgroupSchemePoints G' P' S)
          (_hK' : CompactSpace (cartanFixedSubgroup θ')),
          let i : (S ⟶ (T[P]).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
          let j : (S ⟶ (T[P']).X) →* (S ⟶ G'.X) := ((yonedaGrp.map P'.arrow).app (op S)).hom
          let ZA := (Subgroup.center (C.preimage A)).map (C.proj.comp (C.preimage A).subtype)
          let ZM := (Subgroup.center (C.preimage M)).map (C.proj.comp (C.preimage M).subtype)
          let compare := fun {J X Y : Type} [AddCommGroup X] [AddCommGroup Y]
              {D : RootDatum J X Y} (d : SplitRealRootDatum D G' P')
              (ψ : Y →ₗ[ℤ] Q.corootSpan ℤ) ↦
            ∃ (eA : GroupLieAlgebra (Chart T[P]) (S ⟶ (T[P]).X) ≃ₗ[ℝ] a)
              (κ : Q.corootSpan ℤ →ₗ[ℤ] Additive (CocharacterGroup R T[P])),
              (∀ v, (eA v : 𝔤) = LieGroups.homLieDifferential (I := Chart T[P])
                (J := Chart G) i v) ∧
              (∀ x, LieGroups.homLieDifferential (I := Chart T[P]) (J := Chart G)
                i (cocharacterIntegralDifferential T[P] (κ x)) = (x.val.val : 𝔤)) ∧
              ∃! f : T[P'] ⟶ T[P], (∀ y, d.cocharacter y ≫ f = (κ (ψ y)).toMul) ∧
                let Ψ := actualCartanSourceMap j (subgroupSchemePoints_injective G' P' S)
                  (i.rangeRestrict.comp ((yonedaGrp.map f).app (op S)).hom)
                Ψ.range = ZA.subgroupOf i.range ∧
                  ((compactCartanIntersection θ' B').subgroupOf j.range).map Ψ =
                    ZM.subgroupOf i.range
          (((∀ k, relativeRootLength Q long k = 1) ∨ Q.IsG2) →
            ∀ d : SplitRealRootDatum (associatedRootDatum Q) G' P',
              compare d (associatedLatticeMap Q
                (associatedScaling : _ ≃ₗ[ℚ] _).toLinearMap (Q.corootSpan ℤ))) ∧
          (∀ h : ¬((∀ k, relativeRootLength Q long k = 1) ∨ Q.IsG2),
            let : Q.IsNotG2 := Q.not_isG2_iff_isNotG2.mp (fun hG₂ ↦ h (Or.inr hG₂))
            ∀ d : SplitRealRootDatum (associatedDualRootDatum Q long hmax) G' P',
              compare d (associatedLatticeMap Q.flip (associatedDualScaling Q long).toLinearMap
                (Q.corootSpan ℤ)))
```

**Langlands.RealCoveringGroups.exists_cartanParameterPullback_equiv**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedCartanDifferential.lean).

```lean
theorem exists_cartanParameterPullback_equiv (f : A ⟶ B)
    (e : Model A ≃ₗ[ℝ] Model B) (he : e.toLinearMap = cartanMapDifferential f) :
    ∃ E : (Model B →ₗ[ℝ] ℂ) ≃ₗ[ℂ] (Model A →ₗ[ℝ] ℂ),
      E.toLinearMap = cartanParameterPullback f
```

## Lemma 6.4 — The character parametrization from the associated group

Reference assessment. The original geometric declaration proves all four assertions for the actual compact Cartan map, including the identity-component equality and the extension-independent tensor action. The targeted kernel and axiom checks passed.

**Langlands.RealCoveringGroups.exists_original_geometric_associated_cartan_characters**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalAssociatedCartanCharacters.lean).

```lean
theorem exists_original_geometric_associated_cartan_characters
    [ConnectedSpace E] (hG : IsGeometricallyAlmostSimple ℝ ℂ G) :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
    let : IsCommMonObj (T[P]).X := hT.isCommMonObj
    let : CommGroup (CocharacterGroup R T[P]) := inferInstanceAs (CommGroup (𝔾ₘ R ⟶ T[P]))
    ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
      (htri : IsTriangularizable ℝ a 𝔤) (hkill : IsKilling ℝ 𝔤),
      let := ha
      let := htri
      let := hkill
      let Q := (IsKilling.rootSystem a).restrictScalarsRat
      ∃ (long : a.root)
        (hmax : ∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long))
        (hred : Q.IsReduced) (hirr : Q.IsIrreducible),
        let := hred
        let := hirr
        ∃ κ : Q.corootSpan ℤ →ₗ[ℤ] Additive (CocharacterGroup R T[P]),
          (∀ x, LieGroups.homLieDifferential (I := Chart T[P]) (J := Chart G)
            (show (S ⟶ (T[P]).X) →* (S ⟶ G.X) from ((yonedaGrp.map P.arrow).app (op S)).hom)
            (cocharacterIntegralDifferential T[P] (κ x)) = (x.val.val : 𝔤)) ∧
          OriginalAssociatedCartanCharacterCases (W := W) G P hP hT θ B hA C a Q long hmax κ
```

## Conjecture 7.1 — Equality of the pseudospherical complementary series

Reference assessment. The complementary-series equality remains conjectural. Formal definitions of its two sides do not constitute a proof.

The numbered declaration mapping assigns no complete witness to this entry.

## Proposition 8.1 — Reduction through standard Levi subgroups

Reference assessment. The reduction to complex parameters is proved under the stated real-parameter hypothesis and Knapp induction results, with the prescribed split realizations supplied.

Explicit admissions recorded for this entry include `knapp-induction`.

**Langlands.RealCoveringGroups.originalAlgebraic_proposition81**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalProposition81.lean).

```lean
theorem originalAlgebraic_proposition81
    [ChartedSpace EB (C.preimage (BorelPoints G_alg B_alg))]
    [LieGroup 𝓘(ℝ, EB) ∞ (C.preimage (BorelPoints G_alg B_alg))]
    [ChartedSpace ET (borelThetaIntersection θ (BorelPoints G_alg B_alg))]
    [LieGroup 𝓘(ℝ, ET) ∞ (borelThetaIntersection θ (BorelPoints G_alg B_alg))]
    [Finite (C.preimage (compactCartanIntersection θ (BorelPoints G_alg B_alg)))]
    [IsKilling ℝ (GroupLieAlgebra (Chart G_alg) (RP G_alg))] [IsSimple ℝ (GroupLieAlgebra (Chart G_alg) (RP G_alg))]
    (hs : ContMDiff (Chart G_alg) (Chart G_alg) ∞ θ)
    (hsi : ContMDiff (Chart G_alg) (Chart G_alg) ∞ θ.symm)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart G_alg) (RP G_alg))) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra (Chart G_alg) (RP G_alg))]
    (ha : ∀ X : a, mulAutDifferential θ hs hsi (X : GroupLieAlgebra (Chart G_alg) (RP G_alg)) = -X)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart G_alg) (RP G_alg))
    (rot : a.root → ℝ → (C.preimage (cartanFixedSubgroup θ)))
    (hR : IsNormalizedRootFamily (IG := (Chart G_alg)) (IK := 𝓘(ℝ, EK)) (IA := 𝓘(ℝ, ET))
      C (BorelPoints G_alg B_alg) (cartanFixedSubgroup θ) (compactCartanIntersection θ (BorelPoints G_alg B_alg)) θ hs hsi a φ rot)
    (Φ : a.root → RealCoveringGroup.RealSL 2 →* (RP G_alg))
    (hΦ : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G_alg) ∞ (Φ α))
    (hdΦ : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G_alg) (Φ α) 1 X = φ α (sl2TangentLieEquiv X))
    (hAcomm : ∀ u v : borelThetaIntersection θ (BorelPoints G_alg B_alg), Commute (u : (RP G_alg)) (v : (RP G_alg)))
    (R : (RP G_alg) →* Dˣ) (hlin : ContMDiff (Chart G_alg) 𝓘(ℝ, D) ∞ R) (hlininj : Function.Injective R)
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EH) ∞ (C.preimage (BorelPoints G_alg B_alg)).subtype)
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EH) ∞ (C.preimage (cartanFixedSubgroup θ)).subtype)
    (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := (Chart G_alg))
      (C.proj.comp (C.preimage (BorelPoints G_alg B_alg)).subtype)).toLinearMap.range = a.toSubmodule ⊔
      (⨆ β : {β : a.root // 0 < β.1 H₀}, (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (m : (C.preimage (BorelPoints G_alg B_alg)) →* (C.preimage (compactCartanIntersection θ (BorelPoints G_alg B_alg)))) (hm : Continuous m) (logA : (C.preimage (BorelPoints G_alg B_alg)) →* Multiplicative A)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : (C.preimage (BorelPoints G_alg B_alg)) ↦ (logA y).toAdd))
    (c₀ : a ≃ₗ[ℝ] A)
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) (C.preimage (BorelPoints G_alg B_alg)))
      (hY : mfderiv 𝓘(ℝ, EB) (Chart G_alg) (C.proj.comp (C.preimage (BorelPoints G_alg B_alg)).subtype) 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun y : (C.preimage (BorelPoints G_alg B_alg)) ↦ (logA y).toAdd) 1 Y =
        c₀ ⟨mfderiv 𝓘(ℝ, EB) (Chart G_alg) (C.proj.comp (C.preimage (BorelPoints G_alg B_alg)).subtype) 1 Y, hY⟩)
    (δ : Representation ℂ (C.preimage (compactCartanIntersection θ (BorelPoints G_alg B_alg))) V) (κ : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) V)

    [Representation.IsIrreducible κ]
    [Representation.IsIrreducible (κ.comp
      ((C.preimage (BorelPoints G_alg B_alg)).comap (C.preimage (cartanFixedSubgroup θ)).subtype).subtype)]
    [Nontrivial V]
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) (inferInstance : Module.Finite ℂ V) κ)
    (hlevel : HasRepresentationLevelAtMost inferInstance κ hμ (compactRootVectors hR) (1 / 2))
    (hgen : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine κ)
    (hlogM : logA.comp ((C.preimage (cartanFixedSubgroup θ)).subtype.subgroupComap (C.preimage (BorelPoints G_alg B_alg))) = 1)
    (hres : δ.comp (m.comp ((C.preimage (cartanFixedSubgroup θ)).subtype.subgroupComap (C.preimage (BorelPoints G_alg B_alg)))) = κ.comp ((C.preimage (BorelPoints G_alg B_alg)).comap (C.preimage (cartanFixedSubgroup θ)).subtype).subtype)
    (b : Ghat → (C.preimage (BorelPoints G_alg B_alg))) (k : Ghat → (C.preimage (cartanFixedSubgroup θ))) (hBK : ∀ g, (b g : Ghat) * (k g : Ghat) = g)
    (hb : ContMDiff 𝓘(ℝ, EH) 𝓘(ℝ, EB) ∞ b) (hk : ContMDiff 𝓘(ℝ, EH) 𝓘(ℝ, EK) ∞ k)
    (hret : ∀ x : C.preimage (compactCartanIntersection θ (BorelPoints G_alg B_alg)),
      m (Subgroup.inclusion (Subgroup.comap_mono
        ((compactCartanIntersection_eq θ (BorelPoints G_alg B_alg)).le.trans inf_le_left)) x) = x)
    (Δ : (IsKilling.rootSystem a).Base)
    (ℓ : (BorelPoints G_alg B_alg) →* Multiplicative A) (hlog_pullback : logA = ℓ.comp (C.proj.subgroupComap (BorelPoints G_alg B_alg)))
    (hSimple₀ : ∀ α ∈ Δ.support,
      IsAddIndecomposable (fun β : a.root ↦ (β.val : a →ₗ[ℝ] ℝ))
        {β : a.root | 0 < β.val H₀} α)
    {E'B E'K D' : Type*} {A' : Type}
    [NormedAddCommGroup E'B] [NormedSpace ℝ E'B] [FiniteDimensional ℝ E'B]
    [NormedAddCommGroup E'K] [NormedSpace ℝ E'K] [FiniteDimensional ℝ E'K]
    [IsKilling ℝ (GroupLieAlgebra (Chart G_alg') (RP G_alg'))] [IsSimple ℝ (GroupLieAlgebra (Chart G_alg') (RP G_alg'))]
    [HasCentralRadical ℝ (GroupLieAlgebra (Chart G_alg') (RP G_alg'))]
    [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A']
    [NormedRing D'] [NormedAlgebra ℝ D'] [CompleteSpace D']
    (a' : LieSubalgebra ℝ (GroupLieAlgebra (Chart G_alg') (RP G_alg')))
    [a'.IsCartanSubalgebra] [IsTriangularizable ℝ a' (GroupLieAlgebra (Chart G_alg') (RP G_alg'))]
    (Δ' : (IsKilling.rootSystem a').Base)
    (e : a'.root ≃ a.root) (hΔ : ∀ α, α ∈ Δ'.support ↔ e α ∈ Δ.support)
    (D₀ : a' ≃ₗ[ℝ] a) (c' : a' ≃ₗ[ℝ] A')
    (s t : a'.root → ℝ)
    (G_E : ConnectedDynkinSubdiagram Δ → Grp (Over S))
    (G'_E : ConnectedDynkinSubdiagram Δ' → Grp (Over S))
    (Gℓ_E : ConnectedDynkinSubdiagram Δ → Grp (Over S))
    (X_E : ConnectedDynkinSubdiagram Δ → Type)
    [∀ E, Group (X_E E)] [∀ E, TopologicalSpace (X_E E)]
    (C_E : ∀ E, AlgebraicDoubleCover (RP (G_E E)) (X_E E))
    [∀ E, IsTopologicalGroup (X_E E)] [∀ E, T2Space (X_E E)] [∀ E, ConnectedSpace (X_E E)]
    (orig : OriginalSubdiagramRealization Δ G_E)
    (hC_E : ∀ E, letI := orig.geometry.affine E; IsTopologicalDoubleCover (C_E E))
    (linear : OriginalSubdiagramRealization Δ' G'_E)
    (reference : OriginalAssociatedSubdiagramRealization orig Gℓ_E)
    (hcoroot : ∀ α, D₀ (IsKilling.coroot α.val) = s α • IsKilling.coroot (e α).val)
    (hroot : ∀ α x, (e α).val (D₀ x) = t α * α.val x)
    (M' : Subgroup (RP G_alg')) [CompactSpace (cartanFixedSubgroup θ')] [Finite M']
    (hM' : M' = (BorelPoints G_alg' B_alg') ⊓ (cartanFixedSubgroup θ')) (hsq' : ∀ x : M', x ^ 2 = 1)
    (hmeet' : ∀ g : (RP G_alg'), ∃ x : M', (x : (RP G_alg')) ∈ connectedComponent g)
    [ChartedSpace E'B (BorelPoints G_alg' B_alg')] [LieGroup 𝓘(ℝ, E'B) ∞ (BorelPoints G_alg' B_alg')]
    [ChartedSpace E'K (cartanFixedSubgroup θ')] [LieGroup 𝓘(ℝ, E'K) ∞ (cartanFixedSubgroup θ')]
    (m' : (BorelPoints G_alg' B_alg') →* M') (logA' : (BorelPoints G_alg' B_alg') →* Multiplicative A')
    (μ' : Representation ℂ (cartanFixedSubgroup θ') ℂ)
    (hm' : Continuous m')
    (hret' : ∀ x : M', m' (Subgroup.inclusion (hM'.le.trans inf_le_left) x) = x)
    (hlog' : ContMDiff 𝓘(ℝ, E'B) 𝓘(ℝ, A') ∞ (fun x : (BorelPoints G_alg' B_alg') ↦ (logA' x).toAdd))
    (hlogM₀ : logA'.comp (Subgroup.inclusion (hM'.le.trans inf_le_left)) = 1)
    (b' : (RP G_alg') → (BorelPoints G_alg' B_alg')) (k' : (RP G_alg') → (cartanFixedSubgroup θ')) (hBK' : ∀ g, (b' g : (RP G_alg')) * (k' g : (RP G_alg')) = g)
    (hb' : ContMDiff (Chart G_alg') 𝓘(ℝ, E'B) ∞ b') (hk' : ContMDiff (Chart G_alg') 𝓘(ℝ, E'K) ∞ k')
    (hB' : ContMDiff 𝓘(ℝ, E'B) (Chart G_alg') ∞ (BorelPoints G_alg' B_alg').subtype)
    (hK' : ContMDiff 𝓘(ℝ, E'K) (Chart G_alg') ∞ (cartanFixedSubgroup θ').subtype)
    (R' : (RP G_alg') →* D'ˣ) (hR' : ContMDiff (Chart G_alg') 𝓘(ℝ, D') ∞ R')
    (hRi' : Function.Injective R')
    (ϑ' : GroupLieAlgebra (Chart G_alg') (RP G_alg') ≃ₗ⁅ℝ⁆ GroupLieAlgebra (Chart G_alg') (RP G_alg'))
    (ha' : ∀ X : a', ϑ' (X : GroupLieAlgebra (Chart G_alg') (RP G_alg')) = -(X : GroupLieAlgebra (Chart G_alg') (RP G_alg')))
    (φ' : a'.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart G_alg') (RP G_alg'))
    (hφ' : ∀ β, φ' β ≠ 0) (hH' : ∀ β, φ' β sl2H ∈ a')
    (hE' : ∀ β, φ' β sl2E ∈ weightSpace (GroupLieAlgebra (Chart G_alg') (RP G_alg')) (β.val : a' → ℝ))
    (hτ' : ∀ β X, φ' β (sl2NegativeTranspose X) = ϑ' (φ' β X))
    (H' : a') (hreg' : ∀ β : a'.root, β.val H' ≠ 0)
    (hSimple' : ∀ α ∈ Δ'.support,
      IsAddIndecomposable (fun β : a'.root ↦ (β.val : a' →ₗ[ℝ] ℝ)) {β : a'.root | 0 < β.val H'} α)
    (hBimage' : (LieGroups.homLieDifferential (I := 𝓘(ℝ, E'B)) (J := (Chart G_alg'))
      (BorelPoints G_alg' B_alg').subtype).toLinearMap.range =
      a'.toSubmodule ⊔ (⨆ β : {β : a'.root // 0 < β.val H'},
        (rootSpace a' (β.val.val : a' → ℝ)).toSubmodule))
    (hsum' : Function.Surjective ((mfderiv 𝓘(ℝ, E'B) (Chart G_alg') (BorelPoints G_alg' B_alg').subtype 1).coprod
      (mfderiv 𝓘(ℝ, E'K) (Chart G_alg') (cartanFixedSubgroup θ').subtype 1)))
    (hlogCartan' : ∀ (X : GroupLieAlgebra 𝓘(ℝ, E'B) (BorelPoints G_alg' B_alg'))
      (hX : mfderiv 𝓘(ℝ, E'B) (Chart G_alg') (BorelPoints G_alg' B_alg').subtype 1 X ∈ a'),
      mfderiv 𝓘(ℝ, E'B) 𝓘(ℝ, A') (fun y : (BorelPoints G_alg' B_alg') ↦ (logA' y).toAdd) 1 X =
        c' ⟨mfderiv 𝓘(ℝ, E'B) (Chart G_alg') (BorelPoints G_alg' B_alg').subtype 1 X, hX⟩)
    (rot' : a'.root → ℝ → (cartanFixedSubgroup θ'))
    (hr' : ∀ α, IsNormalizedRootRotation (IG := (Chart G_alg')) (IK := 𝓘(ℝ, E'K))
      (cartanFixedSubgroup θ').subtype (φ' α) (rot' α))
    (hpi' : ∀ α, rot' α Real.pi ∈ (BorelPoints G_alg' B_alg').comap (cartanFixedSubgroup θ').subtype)
    (hconj' : ∀ α (x : (BorelPoints G_alg' B_alg').comap (cartanFixedSubgroup θ').subtype),
      (∀ t : ℝ, rot' α t * (x : (cartanFixedSubgroup θ')) = (x : (cartanFixedSubgroup θ')) * rot' α t) ∨
      (∀ t : ℝ, rot' α t * (x : (cartanFixedSubgroup θ')) = (x : (cartanFixedSubgroup θ')) * rot' α (-t)))
    (Φ' : a'.root → RealCoveringGroup.RealSL 2 →* (RP G_alg'))
    (hΦ' : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G_alg') ∞ (Φ' α))
    (hdΦ' : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G_alg') (Φ' α) 1 X = φ' α (sl2TangentLieEquiv X))
    (hmcomp : ∀ y : (BorelPoints G_alg' B_alg'), (y : (RP G_alg')) ∈ Subgroup.connectedComponentOfOne (RP G_alg') →
      (m' y : (RP G_alg')) ∈ Subgroup.connectedComponentOfOne (RP G_alg'))
    (hμ' : ∀ x : (Subgroup.connectedComponentOfOne (RP G_alg')).comap (cartanFixedSubgroup θ').subtype, μ' (x : (cartanFixedSubgroup θ')) = 1)
    (T : Subobject G_alg) (T' : Subobject G_alg')
    (datum : OriginalSimpleFactorBorelDatum G_alg T B_alg θ a H₀)
    (datum' : OriginalSimpleFactorBorelDatum G_alg' T' B_alg' θ' a' H')
    (hScaleD : ∀ α, s α = if (IsKilling.rootSystem a).IsG2 ∨
      (∀ β, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength β ≤
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength (e α)) then 2 else 1) :
    let Bhat := C.preimage (BorelPoints G_alg B_alg)
    let Khat := C.preimage (cartanFixedSubgroup θ)
    let Mhat := C.preimage (compactCartanIntersection θ (BorelPoints G_alg B_alg))
    let I := 𝓘(ℝ, EH)
    let I' := (Chart G_alg')
    let roots := (Finset.univ.filter (fun α : a.root ↦ 0 < α.val H₀)).image
      (fun α ↦ (α.val : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
    let roots' := (Finset.univ.filter (fun α : a'.root ↦ 0 < α.val H')).image
      (fun α ↦ (α.val : a' →ₗ[ℝ] ℝ).comp c'.symm.toLinearMap)
    let δ' := μ'.comp (Subgroup.inclusion (hM'.le.trans inf_le_right))
    let δ₀ := Representation.trivial ℂ M' ℂ
    let μ₀ := Representation.trivial ℂ (cartanFixedSubgroup θ') ℂ
    let P z := normalizedPrincipalSeries I Bhat Khat m logA δ roots z
    let P' z := normalizedPrincipalSeries I' (BorelPoints G_alg' B_alg') (cartanFixedSubgroup θ') m' logA' δ' roots' z
    let Q z := normalizedPrincipalSeries I' (BorelPoints G_alg' B_alg') (cartanFixedSubgroup θ') m' logA' δ₀ roots' z
    let : ∀ z, AddCommGroup (P z).toSubmodule :=
      fun z ↦ Submodule.addCommGroup (R := ℂ) (P z).toSubmodule
    let : ∀ z, AddCommGroup (P' z).toSubmodule :=
      fun z ↦ Submodule.addCommGroup (R := ℂ) (P' z).toSubmodule
    let : ∀ z, AddCommGroup (Q z).toSubmodule :=
      fun z ↦ Submodule.addCommGroup (R := ℂ) (Q z).toSubmodule
    let d z := normalizedPrincipalSeriesLieAction I Bhat Khat m logA δ roots z
    let d' z := normalizedPrincipalSeriesLieAction I' (BorelPoints G_alg' B_alg') (cartanFixedSubgroup θ') m' logA' δ' roots' z
    let d₀ z := normalizedPrincipalSeriesLieAction I' (BorelPoints G_alg' B_alg') (cartanFixedSubgroup θ') m' logA' δ₀ roots' z
    let : MulAction (IsKilling.rootSystem a').weylGroup (A' →ₗ[ℝ] ℂ) :=
      originalComplexInducingParameterAction a' c'
    let D := c'.symm.trans (D₀.trans c₀)
    (∀ ν : A →ₗ[ℝ] ℂ, (∀ α ∈ Δ.support, 0 ≤ (ν (c₀ (IsKilling.coroot α.val))).im) →
      let ν' := ν.comp D.toLinearMap
      OriginalAlgebraicLeviHypotheses
        G_alg C hC.isTopologicalDoubleCover B_alg θ a c₀ (ν.comp c₀.toLinearMap) Δ H₀ ℓ κ
        G_alg' B_alg' θ' a' c' D₀ Δ' H' logA' μ' G_E G'_E Gℓ_E X_E C_E orig hC_E linear reference
        (IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra I Ghat)
          (V := (P ν).toSubmodule) (P ν).toRepresentation (d ν) κ)
        (IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra I' (RP G_alg'))
          (V := (P' ν').toSubmodule) (P' ν').toRepresentation (d' ν') μ')) →
    DistinguishedUnitaryShimuraCorrespondence
      (L := GroupLieAlgebra I Ghat) (L' := GroupLieAlgebra I' (RP G_alg'))
      (W := fun ν ↦ (P ν).toSubmodule) (W' := fun ν ↦ (P' ν).toSubmodule)
      D κ (fun ν ↦ (P ν).toRepresentation) d
      μ' (fun ν ↦ (P' ν).toRepresentation) d'
```

**Langlands.RealCoveringGroups.originalAlgebraicLevis_dominant_ambientUnitary_iff**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalAlgebraicDominantComparison.lean).

```lean
theorem originalAlgebraicLevis_dominant_ambientUnitary_iff
    {V : Type}
    {U : Type}
    {X : Type}
    [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    [NormedAddCommGroup U]
    [NormedSpace ℂ U]
    [NormedSpace ℝ U]
    [IsScalarTower ℝ ℂ U]
    [Module.Finite ℂ U]
    [Group X]
    [TopologicalSpace X]
    [IsTopologicalGroup X]
    [T2Space X]
    [ConnectedSpace X]
    (G : Grp (Over S))
    [IsAffine G.X.left]
    [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    [IsKilling ℝ (Tangent G)]
    [IsSimple ℝ (Tangent G)]
    (C : AlgebraicDoubleCover (RP G) X)
    (hC : IsTopologicalDoubleCover C)
    (B_alg : Subobject G)
    (θ : MulAut (RP G))
    (a : LieSubalgebra ℝ (Tangent G))
    [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (c : a ≃ₗ[ℝ] V)
    (ν : a →ₗ[ℝ] ℂ)
    (Δ : (rootSystem a).Base)
    (Y : a)
    (ℓ : (subgroupSchemePoints G B_alg pt) →* Multiplicative V)
    (κ : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) U)
    {V' : Type}
    [NormedAddCommGroup V']
    [NormedSpace ℝ V']
    [FiniteDimensional ℝ V']
    (G' : Grp (Over S))
    [IsAffine G'.X.left]
    [Smooth G'.X.hom]
    [GeometricallyConnected G'.X.hom]
    [IsKilling ℝ (Tangent G')]
    [IsSimple ℝ (Tangent G')]
    (B_alg' : Subobject G')
    (θ' : MulAut (RP G'))
    (a' : LieSubalgebra ℝ (Tangent G'))
    [a'.IsCartanSubalgebra]
    [IsTriangularizable ℝ a' (Tangent G')]
    (c' : a' ≃ₗ[ℝ] V')
    (D : a' ≃ₗ[ℝ] a)
    (Δ' : (rootSystem a').Base)
    (Y' : a')
    (ℓ' : (subgroupSchemePoints G' B_alg' pt) →* Multiplicative V')
    (κ' : Representation ℂ (cartanFixedSubgroup θ') ℂ)
    (rootMatch : a'.root ≃ a.root)
    (kD : a'.root → ℝ)
    (lD : a'.root → ℝ)
    (G_E : ConnectedDynkinSubdiagram Δ → Grp (Over S))
    (G'_E : ConnectedDynkinSubdiagram Δ' → Grp (Over S))
    (Gℓ_E : ConnectedDynkinSubdiagram Δ → Grp (Over S))
    (X_E : ConnectedDynkinSubdiagram Δ → Type)
    [∀ E, Group (X_E E)] [∀ E, TopologicalSpace (X_E E)]
    (C_E : ∀ E, AlgebraicDoubleCover (RP (G_E E)) (X_E E))
    [∀ E, IsTopologicalGroup (X_E E)] [∀ E, T2Space (X_E E)] [∀ E, ConnectedSpace (X_E E)]
    (orig : OriginalSubdiagramRealization Δ G_E)
    (hC_E : ∀ E, letI := orig.geometry.affine E; IsTopologicalDoubleCover (C_E E))
    (linear : OriginalSubdiagramRealization Δ' G'_E)
    (reference : OriginalAssociatedSubdiagramRealization orig Gℓ_E)
    (U_G : Prop)
    (U_G' : Prop)
    (hLog : OriginalBorelLogarithmInCompatibleCharts (subgroupSchemePoints G B_alg pt) a c ℓ)
    (hLog' : OriginalBorelLogarithmInCompatibleCharts (subgroupSchemePoints G' B_alg' pt) a' c' ℓ')
    (hdom : ∀ α ∈ Δ.support, 0 ≤ (ν (coroot α.val)).im)
    (hYsimple : ∀ α : Δ.support, 0 < α.val.val Y)
    (hYsimple' : ∀ α : Δ'.support, 0 < α.val.val Y')
    (hBase : ∀ α, α ∈ Δ'.support ↔ rootMatch α ∈ Δ.support)
    (hD : ∀ α, D (coroot α.val) = kD α • coroot (rootMatch α).val)
    (hDr : ∀ α x, (rootMatch α).val (D x) = lD α * α.val x)
    (hScaleD : ∀ α, kD α = if (rootSystem a).IsG2 ∨
      (∀ β, ((rootSystem a).posRootForm ℤ).rootLength β ≤
        ((rootSystem a).posRootForm ℤ).rootLength (rootMatch α)) then 2 else 1)
    (T : Subobject G) (T' : Subobject G')
    (datum : OriginalSimpleFactorBorelDatum G T B_alg θ a Y)
    (datum' : OriginalSimpleFactorBorelDatum G' T' B_alg' θ' a' Y')
    {E_T E_KC : Type}
    [NormedAddCommGroup E_T] [NormedSpace ℝ E_T] [CompleteSpace E_T]
    [ChartedSpace E_T (borelThetaIntersection θ (subgroupSchemePoints G B_alg pt))]
    [LieGroup 𝓘(ℝ, E_T) ∞ (borelThetaIntersection θ (subgroupSchemePoints G B_alg pt))]
    [NormedAddCommGroup E_KC] [NormedSpace ℝ E_KC] [FiniteDimensional ℝ E_KC]
    [ChartedSpace E_KC (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup 𝓘(ℝ, E_KC) ∞ (C.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
    (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (φ : a.root → sl →ₗ⁅ℝ⁆ Tangent G)
    (ξ : a.root → ℝ → C.preimage (cartanFixedSubgroup θ))
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := 𝓘(ℝ, E_KC)) (IA := 𝓘(ℝ, E_T))
      C (subgroupSchemePoints G B_alg pt) (cartanFixedSubgroup θ)
      (compactCartanIntersection θ (subgroupSchemePoints G B_alg pt)) θ hs hi a φ ξ)
    (p : a.root → SL →* RP G) (hp : ∀ α, ContMDiff IS (Chart G) ∞ (p α))
    (hdp : ∀ α (x : GroupLieAlgebra IS SL),
      homLieDifferential (I := IS) (J := Chart G) (p α) x = φ α (sl2TangentLieEquiv x))
    (hκ : letI := complexModuleReal U; letI := complexModuleScalarTower U
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E_KC)) inferInstance κ)
    (hgenκ : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine κ)
    (hirrκ : IsIrreducible (κ.comp ((C.preimage (subgroupSchemePoints G B_alg pt)).comap
      (C.preimage (cartanFixedSubgroup θ)).subtype).subtype))
    (hκlevel : letI := complexModuleReal U; letI := complexModuleScalarTower U
      HasRepresentationLevelAtMost inferInstance κ hκ (compactRootVectors hR) (1 / 2))
    (hκ' : ∀ z : (Subgroup.connectedComponentOfOne (RP G')).comap (cartanFixedSubgroup θ').subtype,
      κ' (z : cartanFixedSubgroup θ') = 1)
    (h : OriginalAlgebraicLeviHypotheses G C hC B_alg θ a c ν Δ Y ℓ
      κ G' B_alg' θ' a' c' D Δ' Y' ℓ' κ'
      G_E G'_E Gℓ_E X_E C_E orig hC_E linear reference U_G U_G') : U_G ↔ U_G'
```

## Definition 9.1 — Petite Weyl representations

Reference assessment. Both clauses of Definition 9.1 are formalized and kernel-checked: adjacent simple roots and adjacent long roots in every embedded G2 subsystem. No classification theorem is claimed.

**Langlands.RealCoveringGroups.IsPetiteWeylRepresentation**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PetiteWeylRepresentations.lean).

```lean
def IsPetiteWeylRepresentation [Fintype ι] [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] (b : P.Base)
    (ρ : Representation ℂ P.weylGroup V) : Prop
```

## Proposition 9.2 — The classical list of petite Weyl representations

Reference assessment. The classical Cartan types give Weyl-group identifications respecting the prescribed simple reflections. Lean verifies the exhaustive list for types A, B, C, and D, including both middle-degree constituents.

**Langlands.RealCoveringGroups.petiteWeylRepresentation_typeA**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalWeylCartan.lean).

```lean
theorem petiteWeylRepresentation_typeA {n : ℕ} (h : TauCeti.HasCartanType P b (.A n))
    (hρ : IsPetiteWeylRepresentation P b ρ) :
    ∃ q : Perm (Fin (n + 1)) ≃* P.weylGroup,
      Nonempty (Representation.Equiv (ρ.comp q.toMonoidHom)
        (Representation.trivial ℂ (Perm (Fin (n + 1))) ℂ)) ∨
      ∃ j, 2 * (j + 1) ≤ n + 1 ∧ Nonempty (Representation.Equiv
        (ρ.comp q.toMonoidHom) (twoRowDeletionKernel (ι := Fin (n + 1)) j).toRepresentation)
```

**Langlands.RealCoveringGroups.petiteWeylRepresentation_typeC_in_coordinates**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeCWeylCoordinateClassification.lean).

```lean
theorem petiteWeylRepresentation_typeC_in_coordinates {n : ℕ}
    (e : Basis (Fin (n + 1)) ℝ M) (hroots : Set.range P.root = rootSetC e)
    (s : b.support ≃ Fin (n + 1))
    (hc : ∀ i j, b.cartanMatrix i j = CartanMatrix.C (n + 1) (s i) (s j))
    (hs : ∀ i : b.support, P.root i =
      if ((s i : Fin (n + 1)) : ℕ) + 1 < n + 1 then e (s i) - e (Order.succ (s i))
        else e (s i) + e (s i))
    (hρ : IsPetiteWeylRepresentation P b ρ) :
    let J := Fin (n + 1)
    let q := signedPermutationWeylEquiv_of_rootSetC P e hroots
    let R := ρ.comp q.toMonoidHom
    Nonempty (Representation.Equiv R (Representation.trivial ℂ (SignedPermutation J) ℂ)) ∨
      (∃ j, 2 * (j + 1) ≤ n + 1 ∧ Nonempty (Representation.Equiv R
        ((twoRowDeletionKernel (ι := J) j).toRepresentation.comp SemidirectProduct.rightHom))) ∨
      ∃ k, k ≤ n + 1 ∧ Nonempty (Representation.Equiv R (signedSubsetRepresentation (ι := J) k))
```

**Langlands.RealCoveringGroups.petiteWeylRepresentation_typeD**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalWeylCartan.lean).

```lean
theorem petiteWeylRepresentation_typeD {n : ℕ} (hn : 4 ≤ n + 2)
    (h : TauCeti.HasCartanType P b (.D (n + 2))) (hρ : IsPetiteWeylRepresentation P b ρ) :
    ∃ q : evenSignedPermutation (ι := Fin (n + 2)) ≃* P.weylGroup,
      let H := evenSignedPermutation (ι := Fin (n + 2))
      let R := ρ.comp q.toMonoidHom
      Nonempty (Representation.Equiv R (Representation.trivial ℂ H ℂ)) ∨
        (∃ j, 2 * (j + 1) ≤ n + 2 ∧ Nonempty (Representation.Equiv R
          ((twoRowDeletionKernel (ι := Fin (n + 2)) j).toRepresentation.comp
            (SemidirectProduct.rightHom.comp H.subtype)))) ∨
        ∃ k, k ≤ n + 2 ∧
          ((2 * k ≠ n + 2 ∧ Nonempty (Representation.Equiv R
            ((signedSubsetRepresentation (ι := Fin (n + 2)) k).comp H.subtype))) ∨
           ∃ (hk : 2 * k = n + 2) (s : ℂ), (s = 1 ∨ s = -1) ∧
             Nonempty (Representation.Equiv R
               (evenSignedSubsetEigenspace (ι := Fin (n + 2)) k
                 (by simpa only [Fintype.card_fin] using hk) s).toRepresentation))
```

## Lemma 10.2 — Normalizer representations over a fixed type

Reference assessment. The tensor and covariant multiplicity constructions give inverse bijections of irreducible classes for the original compact normalizer. The formal proof includes the full real Weyl quotient, the conjugation formula, and the evaluation isomorphism.

**Langlands.RealCoveringGroups.originalNormalizerTypeEquiv**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalNormalizerTypeCorrespondence.lean).

```lean
def originalNormalizerTypeEquiv (hp : Function.Surjective p) [Finite p.ker]
    {F : Type} [AddCommGroup F] [Module ℂ F]
    (δ : Representation ℂ ↥(Ã ⊓ K̃) F) [Representation.IsIrreducible δ]
    (μ₀ : Representation ℂ K̃ F)
    (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : Ã ⊓ K̃ ≤ K̃)) = δ) :
    WeylType A₀ (⊤ : Subgroup (S ⟶ G.X)) ≃ NormalizerType δ
```

**Langlands.RealCoveringGroups.originalCompactNormalizerWeylEquiv**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalNormalizerTypeCorrespondence.lean).

```lean
def originalCompactNormalizerWeylEquiv (hp : Function.Surjective p) :
    Q Ã K̃ ≃* Q A₀ (⊤ : Subgroup (S ⟶ G.X))
```

## Definition 10.5 — The action on compact multiplicity spaces

Reference assessment. The contravariant Hom space, its action of the compact normalizer quotient, formula (10.6), Frobenius reciprocity for the normalized principal series at every complex parameter, and the irreducibility criterion are verified.

**Langlands.RealCoveringGroups.CompactMultiplicity**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CompactMultiplicityWeylAction.lean).

```lean
abbrev CompactMultiplicity (δ : Representation ℂ ↥(A ⊓ K) F)
    (μ : Representation ℂ K V)
```

**Langlands.RealCoveringGroups.compactMultiplicityRepresentation**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CompactMultiplicityWeylAction.lean).

```lean
def compactMultiplicityRepresentation :
    Representation ℂ (↥N ⧸ D) (CompactMultiplicity A K δ μ)
```

**Langlands.RealCoveringGroups.exists_compactMultiplicityEquiv_normalizedPrincipalSeries**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CompactMultiplicityPrincipalSeries.lean).

```lean
theorem exists_compactMultiplicityEquiv_normalizedPrincipalSeries
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [DiscreteTopology ↥M]
    (r : ↥M →* B) (hr : ∀ x : ↥M, (r x : G) = (x : G)) (hM : M = B ⊓ K)
    (m : B →* ↥M) (hmr : m.comp r = MonoidHom.id ↥M) (hm : Continuous m)
    (logA : B →* Multiplicative L) (hlogM : logA.comp r = 1)
    (hlog : ContMDiff IB 𝓘(ℝ, L) ∞ (fun y : B ↦ (logA y).toAdd))
    (hu : ContMDiff IK IG ∞ (K.subtype : K → G))
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff IG IB ∞ b) (hk : ContMDiff IG IK ∞ k)
    (δ : Representation ℂ ↥M F) (roots : Finset (L →ₗ[ℝ] ℝ))
    (μ : Representation ℂ K U) (hU : Module.Finite ℂ U)
    (hμ : IsSmoothFiniteRepresentation (I := IK) hU μ) (ν : L →ₗ[ℝ] ℂ) :
    let P := normalizedPrincipalSeries IG B K m logA δ roots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    ∃ e : μ.IntertwiningMap P.toRepresentation ≃ₗ[ℂ] CompactMultiplicity A K δ μ,
      ∀ f v, e f v = (f v).val.val 1
```

## Definition 10.7 — Petite compact types and their Weyl constituents

Reference assessment. Both sets in Definition 10.7 and equation (10.8) are verified, including independence of the compact and Weyl representatives.

**Langlands.RealCoveringGroups.petiteCompactTypes**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PetiteTypeSets.lean).

```lean
def petiteCompactTypes : Set (CompactType (I := IK) (K := K))
```

**Langlands.RealCoveringGroups.petiteWeylConstituents**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PetiteTypeSets.lean).

```lean
def petiteWeylConstituents : Set (WeylType A K)
```

**Langlands.RealCoveringGroups.coveredPetiteCompactTypes**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PetiteTypeSets.lean).

```lean
abbrev coveredPetiteCompactTypes : Set (CompactType (I := IK₀) (K := K̃[C, θ]))
```

**Langlands.RealCoveringGroups.coveredPetiteWeylConstituents**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PetiteTypeSets.lean).

```lean
abbrev coveredPetiteWeylConstituents {μ₀ : Representation ℂ K̃[C, θ] F}
    (hδ : μ₀.comp
      (Subgroup.inclusion (inf_le_right : Ã[C, θ, B] ⊓ K̃[C, θ] ≤ K̃[C, θ])) = δ) :
    Set (WeylType Ã[C, θ, B] K̃[C, θ])
```

## Lemma 10.9 — Petite constituents for classical linear groups

Reference assessment. Both assertions are verified for every pseudospherical character of the original classical split linear group. The set of Weyl constituents is the set of irreducible petite classes, and each entire multiplicity of a petite compact type containing the inducing character is irreducible and petite. The Weyl identification sends the prescribed quarter turns to their root reflections and works for every simple base. The focused checks use only standard axioms.

**Langlands.RealCoveringGroups.exists_originalClassical_petite_classification**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalClassicalPetiteClassification.lean).

```lean
theorem exists_originalClassical_petite_classification
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (P : Subobject G) (hP : IsGeometricMaximalTorus ℝ ℂ G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    (B : Subgroup (Sℝ ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P Sℝ) :
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
    let t : (Sℝ ⟶ T.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
    let K := cartanFixedSubgroup θ
    let A := subgroupSchemePoints G P Sℝ
    let N : Subgroup (Sℝ ⟶ G.X) := K ⊓ Subgroup.normalizer (A : Set (Sℝ ⟶ G.X))
    let : (A.subgroupOf N).Normal := normal_subgroupOf_inf_normalizer A K
    let iM := Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
    let : HasCentralRadical ℝ Lie[G] := (exists_original_algebraic_cartan_realization G ϑ hϑ θ hθ hc).1
    let D := derivedSeries ℝ Lie[G] 1
    let : IsKilling ℝ D := isKilling_derivedSeries
    (∀ (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]],
      (LieGroups.homLieDifferential (I := Iₐ T) (J := Iₐ G) t).toLinearMap.range = a.toSubmodule →
        HasClassicalDerivedCartanTypes a) →
    ∃ (nK : ℕ) (sK : ChartedSpace (Fin nK → ℝ) K),
      letI := sK
      let J := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLie : LieGroup J ∞ K) (hKc : CompactSpace K),
        letI := hLie
        letI := hKc
        ∃ (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ) (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm)
          (a : LieSubalgebra ℝ Lie[G]) (hCarta : a.IsCartanSubalgebra),
          letI := hCarta
          ∃ hSplit : IsTriangularizable ℝ a Lie[G],
            letI := hSplit
            let aD := a.comap D.incl
            letI : aD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
            letI : IsTriangularizable ℝ aD D := Langlands.RootData.isTriangularizable_comap_ideal a D
            let Q := IsKilling.rootSystem aD
            (LieGroups.homLieDifferential (I := Iₐ T) (J := Iₐ G) t).toLinearMap.range = a.toSubmodule ∧
            ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G])
              (rot : a.root → ℝ → K) (χ : a.root → CharacterGroup R T) (c : a.root → CocharacterGroup R T),
              (∀ α, IsNormalizedRootHom (IG := Iₐ G) (IC := J) a K.subtype θ hs hi α (φ α)) ∧
              (∀ α, IsAlgebraicCoroot P.arrow (χ α) (c α)) ∧
              (∀ ξ : CharacterGroup R T, ξ ≠ (0 : T ⟶ 𝔾ₘ R) →
                (∃ X : Lie[G], X ≠ 0 ∧ IsAlgebraicAdjointWeight G.X.left
                  T.X.left P.arrow.hom.hom.left ξ X) → ∃ α, χ α = ξ) ∧
              ∃ hr : ∀ α, IsNormalizedRootRotation (IG := Iₐ G) (IK := J) K.subtype (φ α) (rot α),
                let Z := fun α ↦ rootCompactGenerator (I := J) (rot α) (hr α).2.1
                ∃ (q : a.root ≃ aD.root) (w : N ⧸ A.subgroupOf N ≃* Q.weylGroup)
                  (v : a.root → N) (m : a.root → ↥(A ⊓ K)),
                  (∀ α (X : aD), (q α).1 X = α.1 ⟨X.val.val, X.property⟩) ∧
                  (∀ α, (Q.coroot (q α)).val.val = φ α sl2H) ∧
                  (∀ α, (v α).val = (rot α (Real.pi / 2)).val) ∧
                  (∀ α, w (QuotientGroup.mk (v α)) = RootPairing.weylGroup.ofIdx Q (q α)) ∧
                  (∀ α, (m α).val = cocharacterRealMap (c α ≫ P.arrow) (-1)) ∧
                  ∀ δ : ↥(A ⊓ K) →* ℂˣ, (∀ α, (δ (m α) : ℂ) ≠ -1) →
                    ∃ (κ : K →* ℂˣ) (hκ : κ.comp iM = δ),
                      let δR := scalarCharacterTwist δ (1 : Representation ℂ ↥(A ⊓ K) ℂ)
                      let μ₀ := scalarCharacterTwist κ (1 : Representation ℂ K ℂ)
                      let hδ : μ₀.comp iM = δR := by
                        change scalarCharacterTwist (κ.comp iM) (1 : Representation ℂ ↥(A ⊓ K) ℂ) =
                          scalarCharacterTwist δ (1 : Representation ℂ ↥(A ⊓ K) ℂ)
                        rw [hκ]
                      ∀ b : Q.Base, PetiteWeylClassification (I := J) Q b A K Z w hδ
```

**Langlands.RealCoveringGroups.exists_originalClassical_petite_iff_and_individual**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalClassicalPetiteClassification.lean).

```lean
theorem exists_originalClassical_petite_iff_and_individual
    [HasCentralRadical ℝ Lie[G]] (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ)
    (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (cartanFixedSubgroup θ)]
    [LieGroup 𝓘(ℝ, V) ∞ (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)]
    (hK : ContMDiff 𝓘(ℝ, V) (Iₐ G) ∞ (cartanFixedSubgroup θ).subtype)
    (P : Subobject G) (hP : IsGeometricMaximalTorus ℝ ℂ G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    :
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let t : (Sℝ ⟶ T.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
    let K := cartanFixedSubgroup θ
    let A := subgroupSchemePoints G P Sℝ
    let D := derivedSeries ℝ Lie[G] 1
    let : IsKilling ℝ D := isKilling_derivedSeries
    ∀ (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]],
      ∀ (eA : Lie[T] ≃ₗ[ℝ] a),
        (∀ X, (eA X : Lie[G]) =
          LieGroups.homLieDifferential (I := Iₐ T) (J := Iₐ G) t X) →
        (∀ X : a, mulAutDifferential θ hs hi (X : Lie[G]) = -(X : Lie[G])) →
        (∀ X Y : a, ⁅(X : Lie[G]), (Y : Lie[G])⁆ = 0) →
        HasClassicalDerivedCartanTypes a →
        ∀ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]),
          (∀ α, IsNormalizedRootHom (IG := Iₐ G) (IC := 𝓘(ℝ, V)) a K.subtype θ hs hi α (φ α)) →
          ∀ (rot : a.root → ℝ → K),
            ∀ (hr : ∀ α, IsNormalizedRootRotation (IG := Iₐ G) (IK := 𝓘(ℝ, V))
              K.subtype (φ α) (rot α)),
            ∀ (f : a.root → RealCoveringGroup.RealSL 2 →* (Sℝ ⟶ G.X)),
              (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Iₐ G) ∞ (f α)) →
              (∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
                mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Iₐ G) (f α) 1 v = φ α (sl2TangentLieEquiv v)) →
              ∀ (χ : a.root → CharacterGroup R T),
                let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
                (∀ α, χ α ≠ (0 : T ⟶ 𝔾ₘ R) ∧ IsAlgebraicAdjointWeight G.X.left
                  T.X.left P.arrow.hom.hom.left (χ α) (φ α sl2E)) →
                (∀ ξ : CharacterGroup R T, ξ ≠ (0 : T ⟶ 𝔾ₘ R) →
                  (∃ X : Lie[G], X ≠ 0 ∧ IsAlgebraicAdjointWeight G.X.left
                    T.X.left P.arrow.hom.hom.left ξ X) → ∃ α, χ α = ξ) →
                (∀ α X, characterTangentFunctional T (χ α) X = α.1 (eA X)) →
                ∀ (c : a.root → CocharacterGroup R T),
                  (∀ α, mfderiv 𝓘(ℝ, ℝ) (Iₐ G) (cocharacterRealMap (c α ≫ P.arrow))
                    (1 : ℝˣ) (1 : ℝ) = φ α sl2H) →
                  let N : Subgroup (Sℝ ⟶ G.X) := K ⊓ Subgroup.normalizer (A : Set (Sℝ ⟶ G.X))
                  let : (A.subgroupOf N).Normal := normal_subgroupOf_inf_normalizer A K
                  let aD := a.comap D.incl
                  let : aD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
                  let : IsTriangularizable ℝ aD D := Langlands.RootData.isTriangularizable_comap_ideal a D
                  let Q := IsKilling.rootSystem aD
                  let Z := fun α ↦ rootCompactGenerator (I := 𝓘(ℝ, V)) (rot α) (hr α).2.1
                  let iM := Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
                  ∃ (q : a.root ≃ aD.root) (w : N ⧸ A.subgroupOf N ≃* Q.weylGroup) (v : a.root → N)
                      (m : a.root → ↥(A ⊓ K)),
                    (∀ α (X : aD), (q α).1 X = α.1 ⟨X.val.val, X.property⟩) ∧
                    (∀ α, (Q.coroot (q α)).val.val = φ α sl2H) ∧
                    (∀ α, (v α).val = (rot α (Real.pi / 2)).val) ∧
                    (∀ α, w (QuotientGroup.mk (v α)) = RootPairing.weylGroup.ofIdx Q (q α)) ∧
                    (∀ α, (m α).val = cocharacterRealMap (c α ≫ P.arrow) (-1)) ∧
                    ∀ δ : ↥(A ⊓ K) →* ℂˣ, (∀ α, (δ (m α) : ℂ) ≠ -1) →
                      ∃ (κ : K →* ℂˣ) (hκ : κ.comp iM = δ),
                        let δR := scalarCharacterTwist δ (1 : Representation ℂ ↥(A ⊓ K) ℂ)
                        let μ₀ := scalarCharacterTwist κ (1 : Representation ℂ K ℂ)
                        let hδ : μ₀.comp iM = δR := by
                          change scalarCharacterTwist (κ.comp iM) (1 : Representation ℂ ↥(A ⊓ K) ℂ) =
                            scalarCharacterTwist δ (1 : Representation ℂ ↥(A ⊓ K) ℂ)
                          rw [hκ]
                        ∀ b : Q.Base, PetiteWeylClassification (I := 𝓘(ℝ, V)) Q b A K Z w hδ
```

## Proposition 11.1 — Parametrization of genuine petite types

Reference assessment. Lean verifies the bijection for the prescribed Borel and the original connected nonlinear double cover in simply laced type. It verifies existence and uniqueness up to isomorphism of the petite extensions, the Cartan isotypy, and the contravariant Weyl multiplicity.

**Langlands.RealCoveringGroups.exists_original_petite_compact_type_bijection**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalPetiteParametrization.lean).

```lean
theorem exists_original_petite_compact_type_bijection
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (t : TauCeti.DynkinType) (hsl : t.IsSimplyLaced)
    (hType : ∃ (hSimple : LieAlgebra.IsSimple ℝ 𝔤[G]),
      let := hSimple
      let : IsKilling ℝ 𝔤[G] := inferInstance
      ∃ (a : LieSubalgebra ℝ 𝔤[G]) (ha : a.IsCartanSubalgebra)
        (htri : IsTriangularizable ℝ a 𝔤[G])
        (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
        (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
        let := ha
        let := htri
        (∀ x : a, mulAutDifferential θ hs hsi (x : 𝔤[G]) = -(x : 𝔤[G])) ∧
          ∃ b : (IsKilling.rootSystem a).Base, TauCeti.HasCartanType (IsKilling.rootSystem a) b t) :
    type_of% (originalPetiteParametrization G ϑ hϑ θ hθ hc C hp hG B₀ hB t hsl hType)
```

## Lemma 12.1 — Linear special linear groups

Reference assessment. The displayed compact types together with the trivial type exhaust the spherical petite family. Detection follows directly from the admitted Theorem 13.23.

Explicit admissions recorded for this entry include `13.23`.

**Langlands.RealCoveringGroups.lemma12_1_proved_with_theorem13_23**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalPetiteDetection.lean).

```lean
theorem lemma12_1_proved_with_theorem13_23
    (f : Fin 2 ⊕ U ≃ J) (R : η → GroupLieAlgebra Iₖ K)
    (hR : ∃ a, R a = rootCompactGenerator (typeACompactPlaneRotation f)
        (typeACompactPlaneRotation_zero f) ∨
      R a = -rootCompactGenerator (typeACompactPlaneRotation f)
        (typeACompactPlaneRotation_zero f))
    (π : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hπ : IsSmoothLocallyFinite (I := Iₖ) π)
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → π k v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hsph : Module.finrank ℂ π.invariants = 1) (v : π.invariants) (hv : v ≠ 0)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : IsInvariantHermitianForm π σ B)
    (hpos : 0 < (B (v : V) (v : V)).re)
    (h13_23 : IsNonnegativeOnCompactFamily (typeASphericalPetiteFDReps R) π B →
      IsUnitarizable π σ) :
    IsUnitarizable π σ ↔
      IsNonnegativeOnCompactFamily {τ | IsTypeAExteriorSquareType τ.ρ} π B
```

**Langlands.RealCoveringGroups.typeA_sphericalCompact_exhaustion_of_pairedPlaneRotations**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeAPairedCompactExhaustion.lean).

```lean
theorem typeA_sphericalCompact_exhaustion_of_pairedPlaneRotations
    (opp : J → J) (hopp : Function.Involutive opp)
    (p : κ ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (hEntry : ∀ a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val a b))
    (D : 𝔨 ≃ₗ⁅ℝ⁆ WR)
    (hD : ∀ (η : ℝ → K) (_ : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1) a b,
      HasDerivAt (fun t ↦ (η t).val.val a b) ((D (rootCompactGenerator η h₀) : Matrix J J ℝ) a b) 0)
    (F : W ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (hF : ∀ i, (F.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) : Matrix J J ℂ) =
      Complex.I • (Matrix.single (opp (p i)) (p i) 1 - Matrix.single (p i) (opp (p i)) 1))
    (b : Basis J ℂ (J → ℂ))
    (hb : ∀ i x, (x = p i ∨ x = opp (p i)) → ∃ a c : ℂ, c * c = -1 ∧
      b x = a • (Pi.basisFun ℂ J (p i) + c • Pi.basisFun ℂ J (opp (p i))))
    (heig : ∀ i x,
      (F.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) : Matrix J J ℂ).toLin' (b x) =
      (((if x = p i then (1 : ℤ) else 0) - (if x = opp (p i) then 1 else 0) : ℤ) : ℂ) • b x)
    (e : κ → (Fin 2 ⊕ β) ≃ J)
    (he₀ : ∀ i, e i (.inl 0) = opp (p i)) (he₁ : ∀ i, e i (.inl 1) = p i)
    (γ : κ → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (h₀ : ∀ i, γ i 0 = 1)
    (hγ : ∀ i t, (γ i t).val = specialOrthogonalToSpecialLinear J (typeACompactPlaneRotation (e i) t))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    [Nontrivial (CompactMultiplicity A K (Representation.trivial ℂ ↥M ℂ) ρ)]
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (γ i) (h₀ i))).HasEigenvalue z → ‖z‖ ≤ 2) :
    Nonempty (Representation.Equiv ρ (Representation.trivial ℂ K ℂ)) ∨
      ∃ (k : ℕ), 2 * (k + 1) ≤ Fintype.card J ∧
        ∃ (q : Fin (k + 1) × Bool ↪ J) (c : Fin (k + 1) → ℂ),
          (∀ i, c i * c i = -1) ∧
          Nonempty (Representation.Equiv ρ
            (typeACompactExteriorTensorOrbitRepresentation (k + 1)
              (coordinatePairWedge q c ⊗ₜ[ℂ] coordinatePairWedge q c)))
```

## Lemma 12.2 — The special linear double cover

Reference assessment. The connected double cover of SL(n,R) has the prescribed spin or half-spin inducing types and precisely the genuine petite compact classes indexed by the second row length. The theorem computes the highest weights with their signs and the entire Weyl multiplicity for the actual compact normalizer quotient.

**Langlands.RealCoveringGroups.exists_typeA_genuine_petite_compact_classification**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeAGenuinePetiteClassification.lean).

```lean
theorem exists_typeA_genuine_petite_compact_classification (hn : 1 ≤ n) :
    letI : ChartedSpace ↥Sₒ Kc := typeACoveredCompactChartedSpace Co hpo
    letI : LieGroup Iₒ ∞ Kc := typeACoveredCompactLieGroup Co hpo
    ∃ (ι : Type) (e : ι → U) (opp : J → J) (ho : Function.Involutive opp)
      (p : Fin r ↪ J) (h : J → ℝ)
      (d : (ℂ ⊗[ℝ] GroupLieAlgebra Iₒ Kc) ≃ₗ⁅ℂ⁆
        skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
      (label : GenuineFiniteCartanClasses Cc ≃ TypeASpinLabel n)
      (F : Quotient (isIsomorphicSetoid (TypeAGenuinePetiteCompactObjects C hp e).FullSubcategory) ≃
        TypeASpinLabel n × Fin (r + 1))
      (a₀ : Fin r → ι) (c : Even (n + 1) → Mc),
      (∀ i j : J, i ≠ j → ∃ a, e a (.inl 0) = i ∧ e a (.inl 1) = j) ∧
      (∀ i, h (opp i) = -h i) ∧ Function.Injective h ∧
      (∀ i, 0 < h (p i)) ∧ (∀ i, 0 < h i → ∃ j, p j = i) ∧ StrictAnti (h ∘ p) ∧
      ((∃ i, opp i = i) → Odd (n + 1)) ∧
      (∀ i : Fin r, e (a₀ i) (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false) ∧
        e (a₀ i) (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true) ∧
        d (Complex.I ⊗ₜ[ℝ] Z (e (a₀ i))) = orthogonalPairingRootVector opp ho (p i) (p i)) ∧
      (∀ H, iM (c H) = ((Finset.univ : Finset (Fin r)).toList.map
        (fun i ↦ γ (e (a₀ i)) Real.pi)).prod) ∧
      (∀ (δ : FDRep ℂ Mc) (hi : Representation.IsIrreducible δ.ρ)
        (hg : (Cc).IsGenuine δ.ρ) (H : Even (n + 1)) (v : δ),
        δ.ρ (c H) v = ((-Complex.I) ^ r *
          (if (label (Quotient.mk _ ⟨δ, hi, hg⟩)).val then -1 else 1)) • v) ∧
      ∀ (δ : FDRep ℂ Mc) (hi : Representation.IsIrreducible δ.ρ)
        (hg : (Cc).IsGenuine δ.ρ) (k : Fin (r + 1)),
        let b := label (Quotient.mk _ ⟨δ, hi, hg⟩)
        TypeAGenuinePetiteDegreeWitness C hp e p opp ho h d F δ b k
```

## Lemma 12.4 — Linear symplectic groups

Reference assessment. The displayed compact types together with the trivial type exhaust the spherical petite family. Detection follows directly from the admitted Theorem 13.23.

Explicit admissions recorded for this entry include `13.23`.

**Langlands.RealCoveringGroups.lemma12_4_proved_with_theorem13_23**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SymplecticPetiteExhaustion.lean).

```lean
theorem lemma12_4_proved_with_theorem13_23
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hEntry : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val i j))
    (hβ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    {η : Type*} (γ : η → ℝ → K) (hγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
    (h₀ : ∀ a, γ a 0 = 1)
    (p q : η → J ⊕ J) (hpq : ∀ a, p a ≠ q a) (c : η → ℝ) (hc : ∀ a, c a ≠ 0)
    (hExp : ∀ a t, (γ a t).val.val = NormedSpace.exp (t •
      (c a • symplecticMatrixRootVector (p a) (q a) -
        (c a)⁻¹ • symplecticMatrixRootVector (q a) (p a))))
    {L₀ V : Type*} [LieRing L₀] [LieAlgebra ℝ L₀] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (σ : L₀ →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → ρ k v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hsph : Module.finrank ℂ ρ.invariants = 1) (v : ρ.invariants) (hv : v ≠ 0)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : IsInvariantHermitianForm ρ σ B)
    (hpos : 0 < (B (v : V) (v : V)).re)
    (P : Set (FDRep ℂ K))
    (hP : ∀ τ, τ ∈ P ↔ ∃ hτ hi,
      compactTypeMk τ hτ hi ∈ petiteCompactTypes A K (IK := I) (fun a ↦ rootCompactGenerator (I := I) (γ a) (h₀ a)) (Representation.trivial ℂ ↥(A ⊓ K) ℂ))
    (h13_23 : IsNonnegativeOnCompactFamily P ρ B → IsUnitarizable ρ σ)
    (α : ∀ i j : J, i ≠ j → ℝ → K)
    (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
    (h0α : ∀ i j hij, α i j hij 0 = 1)
    (hα : ∀ i j hij t, (α i j hij t).val =
      symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t))
    (hphase : ∀ i, ∃ a, rootCompactGenerator (I := I) (γ a) (h₀ a) = Z i ∨
      rootCompactGenerator (I := I) (γ a) (h₀ a) = -Z i)
    (hshort : ∀ i j hij, ∃ a,
      rootCompactGenerator (I := I) (γ a) (h₀ a) = rootCompactGenerator (I := I) (α i j hij) (h0α i j hij) ∨
      rootCompactGenerator (I := I) (γ a) (h₀ a) = -rootCompactGenerator (I := I) (α i j hij) (h0α i j hij)) :
    (∀ positive k, k ≤ n →
      IsSymplecticPetiteTableEntry (I := I) e (fun a ↦ rootCompactGenerator (I := I) (γ a) (h₀ a)) (symplecticEvenHighestWeight positive k) T[k]) ∧
    (∀ k, 2 * (k + 1) ≤ n →
      IsSymplecticPetiteTableEntry (I := I) e (fun a ↦ rootCompactGenerator (I := I) (γ a) (h₀ a)) (symplecticBalancedHighestWeight (k + 1)) T₂[k]) ∧
    IsSymplecticPetiteTableEntry (I := I) e (fun a ↦ rootCompactGenerator (I := I) (γ a) (h₀ a)) (symplecticBalancedHighestWeight 0)
      (Representation.trivial ℂ W ℂ) ∧
    (IsUnitarizable ρ σ ↔ IsNonnegativeOnSymplecticPetiteFamily (I := I) e ρ B)
```

**Langlands.RealCoveringGroups.symplectic_petite_table_and_spherical_detection**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeCSymplecticPetiteTable.lean).

```lean
theorem symplectic_petite_table_and_spherical_detection
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hEntry : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val i j))
    (hβ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    {η : Type*} (γ : η → ℝ → K) (hγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
    (h₀ : ∀ a, γ a 0 = 1)
    (p q : η → J ⊕ J) (hpq : ∀ a, p a ≠ q a) (c : η → ℝ) (hc : ∀ a, c a ≠ 0)
    (hExp : ∀ a t, (γ a t).val.val = NormedSpace.exp (t •
      (c a • symplecticMatrixRootVector (p a) (q a) -
        (c a)⁻¹ • symplecticMatrixRootVector (q a) (p a))))
    {L₀ V : Type*} [LieRing L₀] [LieAlgebra ℝ L₀] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (σ : L₀ →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → ρ k v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hsph : Module.finrank ℂ ρ.invariants = 1) (v : ρ.invariants) (hv : v ≠ 0)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : IsInvariantHermitianForm ρ σ B)
    (hpos : 0 < (B (v : V) (v : V)).re)
    (P : Set (FDRep ℂ K))
    (_hP : ∀ τ, τ ∈ P ↔ ∃ hτ hi,
      compactTypeMk τ hτ hi ∈ petiteCompactTypes A K (IK := I) rootTangents[γ,h₀] δ)
    (h13_23 : IsNonnegativeOnCompactFamily P ρ B → IsUnitarizable ρ σ)
    (hcomparison : IsNonnegativeOnSymplecticPetiteFamily (I := I) e ρ B →
      IsNonnegativeOnCompactFamily P ρ B) :
    (∀ positive k, k ≤ n →
      IsSymplecticPetiteTableEntry (I := I) e rootTangents[γ,h₀] (symplecticEvenHighestWeight positive k) T[k]) ∧
    (∀ k, 2 * (k + 1) ≤ n →
      IsSymplecticPetiteTableEntry (I := I) e rootTangents[γ,h₀] (symplecticBalancedHighestWeight (k + 1)) T₂[k]) ∧
    IsSymplecticPetiteTableEntry (I := I) e rootTangents[γ,h₀] (symplecticBalancedHighestWeight 0)
      (Representation.trivial ℂ W ℂ) ∧
    (IsUnitarizable ρ σ ↔ IsNonnegativeOnSymplecticPetiteFamily (I := I) e ρ B)
```

## Lemma 12.5 — The metaplectic group

Reference assessment. Lean verifies exhaustion and realization for the original connected metaplectic cover and prescribed geometric Borel. The theorem identifies the two genuine pseudospherical characters, computes the half-integral highest weights, and determines each full Weyl multiplicity representation.

**Langlands.RealCoveringGroups.exists_original_typeC_metaplecticPetiteTable**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalTypeCMetaplecticPetite.lean).

```lean
theorem exists_original_typeC_metaplecticPetiteTable
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X))) : ∀
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (n : ℕ) (eSp : (S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin (n + 1)) ℝ),
    let J := Fin (n + 1)
    let B := subgroupSchemePoints G B₀ S
    let A₀ := borelThetaIntersection θ B
    let K₀ := cartanFixedSubgroup θ
    let M₀ := compactCartanIntersection θ B
    let A := symplecticDiagonalMatrixSubgroup J
    let K := symplecticOrthogonalSubgroup J
    ∃ (eG : (S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup J ℝ),
      (∀ x, x ∈ A₀ ↔ eG x ∈ A) ∧ (∀ x, x ∈ K₀ ↔ eG x ∈ K) ∧
      let D := symplecticCoverOfEquiv C eG.toMulEquiv
      ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A₀)
        (cK : ChartedSpace (Fin nK → ℝ) (C.preimage K₀)),
        let := cA
        let := cK
        let IA := 𝓘(ℝ, Fin nA → ℝ)
        let IK := 𝓘(ℝ, Fin nK → ℝ)
        ∃ (hLA : LieGroup IA ∞ A₀) (hLK : LieGroup IK ∞ (C.preimage K₀))
          (hcomp : CompactSpace (C.preimage K₀)),
          let := hLA
          let := hLK
          let := hcomp
          ∃ (a : LieSubalgebra ℝ Tangent) (ha : a.IsCartanSubalgebra)
            (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
            (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
            let := ha
            ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent)
              (rot : a.root → ℝ → C.preimage K₀)
              (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
                C B K₀ M₀ θ hs hi a φ rot),
              ∃ (mK : ℕ) (c' : ChartedSpace (Fin mK → ℝ) ↥(Subgroup.comap D.proj K)),
                let := c'
                let IC := 𝓘(ℝ, Fin mK → ℝ)
                ∃ (hL' : LieGroup IC ∞ ↥(Subgroup.comap D.proj K)),
                  let := hL'
                  ∃ (ek : ↥(C.preimage K₀) ≃* ↥(Subgroup.comap D.proj K))
                    (eℂ : (ℂ ⊗[ℝ] GroupLieAlgebra IC ↥(Subgroup.comap D.proj K)) ≃ₗ⁅ℂ⁆ Matrix J J ℂ)
                    (χ : Bool → (Subgroup.comap D.proj K →* ℂˣ)),
                    (∀ u : C.preimage K₀, (ek u : E) = u.val) ∧
                    ContMDiff IK IC ∞ ek ∧ ContMDiff IC IK ∞ ek.symm ∧
                    (∀ ε, Continuous (χ ε) ∧ χ ε (preimageCover D K).z = -1) ∧
                    (∀ ε u, (χ ε u : ℂ) ^ 2 =
                      if ε then (symplecticCompactDeterminant J ((D.proj.subgroupComap K) u) : ℂ)
                      else ((symplecticCompactDeterminant J ((D.proj.subgroupComap K) u) : ℂ))⁻¹) ∧
                    (∃ j : C.preimage M₀ →* D.preimage K,
                      (∀ u : C.preimage M₀, (j u : E) = u.val) ∧
                      Function.Injective (fun ε ↦ (χ ε).comp j) ∧
                      ∀ σ : FDRep ℂ (C.preimage M₀),
                        (preimageCover C M₀).IsGenuine σ.ρ ∧ IsPseudosphericalMType hR σ.ρ ↔
                          Representation.IsIrreducible σ.ρ ∧
                            ∃ ε, ∀ u v, σ.ρ u v = (χ ε (j u) : ℂ) • v) ∧
                    IsTypeCMetaplecticPetiteTable D
                      (fun α ↦ rootCompactGenerator (fun t ↦ ek (rot α t))
                        (by rw [(hR.2.2.2.2.2 α).2.1.2.1, map_one])) eℂ χ
```

**Langlands.RealCoveringGroups.typeC_genuinePetite_multiplicity_table**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeCMetaplecticPetiteTable.lean).

```lean
theorem typeC_genuinePetite_multiplicity_table
    (hp : IsLocalDiffeomorph IU I ∞ pK)
    (χ : K̃ →* ℂˣ) (hχ : Continuous χ)
    (hχz : χ (preimageCover C K).z = -1)
    (positive : Bool) (hsq : ∀ u, (χ u : ℂ) ^ 2 =
      if positive then (symplecticCompactDeterminant J (pK u) : ℂ)
      else ((symplecticCompactDeterminant J (pK u) : ℂ))⁻¹)
    (γ : R → ℝ → K̃) (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) IU ∞ (γ j))
    (h₀ : ∀ j, γ j 0 = 1) (hadd : ∀ j s t, γ j (s + t) = γ j s * γ j t)
    (hper : ∀ j, pK (γ j (2 * Real.pi)) = 1)
    (l r : R → J ⊕ J) (hlr : ∀ j, l j ≠ r j) (c : R → ℝ) (hc : ∀ j, c j ≠ 0)
    (hexp : ∀ j t, (pK (γ j t)).val.val = NormedSpace.exp (t •
      (c j • root (l j) (r j) - (c j)⁻¹ • root (r j) (l j))))
    (hphase : ∀ i : J, ∃ j, pK ∘ γ j = β i ∨ pK ∘ γ j = fun t ↦ β i (-t))
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (e : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hEntry : ∀ x y, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val x y))
    (α : ∀ i j : J, i ≠ j → ℝ → K)
    (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
    (h0α : ∀ i j hij, α i j hij 0 = 1)
    (hα : ∀ i j hij t, (α i j hij t).val =
      symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t))
    (hshort : ∀ i j hij, ∃ a, pK ∘ γ a = α i j hij ∨ pK ∘ γ a = fun t ↦ α i j hij (-t))
    (μ : FDRep ℂ K̃) [Representation.IsIrreducible μ.ρ]
    (hμ : IsSmoothFiniteRepresentation (I := IU) inferInstance μ.ρ)
    (hgen : (preimageCover C K).IsGenuine μ.ρ)
    (hpet : HasRepresentationLevelAtMost inferInstance μ.ρ hμ
      (fun j ↦ rootCompactGenerator (I := IU) (γ j) (h₀ j)) 2)
    (hocc : Nontrivial (CompactMultiplicity Ã K̃
      (scalarCharacterTwist ((χ).comp jM)
        (Representation.trivial ℂ ↥M̃ ℂ)) μ.ρ)) :
    ∃ (τ : Representation ℂ K μ) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ)
      (m : J → ℤ),
      Representation.IsIrreducible τ ∧ μ.ρ = scalarCharacterTwist χ (τ.comp pK) ∧
      HasSymplecticCompactHighestWeight e (FDRep.of τ) hτ m ∧
      ((∃ k, k ≤ n + 1 ∧ m = symplecticEvenHighestWeight (!positive) k ∧
        Nonempty ((F[χ, μ.ρ]).Equiv ((T[k]).comp q))) ∨
       (∃ k, 2 * (k + 1) ≤ n + 1 ∧ m = symplecticBalancedHighestWeight (k + 1) ∧
        Nonempty ((F[χ, μ.ρ]).Equiv ((T₂[k]).comp q))))
```

**Langlands.RealCoveringGroups.IsTypeCMetaplecticPetiteTable**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeCMetaplecticTableStatement.lean).

```lean
def IsTypeCMetaplecticPetiteTable {R : Type*} (Y : R → 𝔨̃)
    (e : (ℂ ⊗[ℝ] 𝔨̃) ≃ₗ⁅ℂ⁆ L) (χ : Bool → (K̃ →* ℂˣ)) : Prop
```

## Lemma 12.7 — Linear split even spin groups

Reference assessment. The displayed compact types together with the trivial type exhaust the spherical petite family. Detection follows directly from the admitted Theorem 13.23.

Explicit admissions recorded for this entry include `13.23`.

**Langlands.RealCoveringGroups.lemma12_7_proved_with_theorem13_23**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalPetiteDetection.lean).

```lean
theorem lemma12_7_proved_with_theorem13_23
    (e : Fin 2 ⊕ U ≃ J) (f : Fin 2 ⊕ W ≃ J)
    (R : η → GroupLieAlgebra Iₖ K)
    (hR : ∀ d : ℝ, d = 1 ∨ d = -1 → ∃ a,
      R a = rootCompactGenerator (orthogonalPairedPlaneRotation e f d)
          (orthogonalPairedPlaneRotation_zero e f d) ∨
      R a = -rootCompactGenerator (orthogonalPairedPlaneRotation e f d)
          (orthogonalPairedPlaneRotation_zero e f d))
    (π : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hπ : IsSmoothLocallyFinite (I := Iₖ) π)
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → π k v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hsph : Module.finrank ℂ π.invariants = 1) (v : π.invariants) (hv : v ≠ 0)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : IsInvariantHermitianForm π σ B)
    (hpos : 0 < (B (v : V) (v : V)).re)
    (h13_23 : IsNonnegativeOnCompactFamily (sphericalPetiteFDReps («K» := K) (I := Iₖ) N M R) π B →
      IsUnitarizable π σ) :
    IsUnitarizable π σ ↔
      IsNonnegativeOnCompactFamily {τ | IsTypeDCompactTableType τ.ρ} π B
```

**Langlands.RealCoveringGroups.typeD_sphericalMultiplicity_classEquiv_of_exteriorEmbeddings**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeDSphericalExteriorReduction.lean).

```lean
theorem typeD_sphericalMultiplicity_classEquiv_of_exteriorEmbeddings [Nonempty J]
    (ρ : Representation ℂ O X) (σ : Representation ℂ O Y)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    (r s : ℕ) (hr : 2 * r ≤ Fintype.card J) (hs : 2 * s ≤ Fintype.card J)
    (i : IntertwiningMap ρ π[r]) (j : IntertwiningMap σ π[s])
    (hi : Function.Injective i) (hj : Function.Injective j)
    [Nontrivial (NormalizerMultiplicity M source[ρ,σ] triv)] :
    let m := normalizerMultiplicityRepresentation M source[ρ,σ] triv
    r = s ∧ Representation.IsIrreducible m ∧
      ((2 * r ≠ Fintype.card J ∧ Nonempty (Representation.Equiv m subsetType[r])) ∨
      ∃ (h : 2 * r = Fintype.card J) (a b : ℂ),
        a * a = (-1 : ℂ)^r ∧ b * b = (-1 : ℂ)^r ∧
        Nonempty (Representation.Equiv m middleType[r,h,a*b]))
```

## Lemma 12.8 — Covers of split even spin groups

Reference assessment. Lean verifies all Table 5 rows on the original connected double cover in every rank at least three. The proof includes the prescribed Cartan and Weyl identifications, inducing chirality, the middle Hodge sign, the contravariant multiplicity, and exhaustion.

**Langlands.RealCoveringGroups.exists_original_typeD_genuine_petite_compact_classification**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeDOriginalGenuinePetite.lean).

```lean
theorem exists_original_typeD_genuine_petite_compact_classification
    (hn : 1 ≤ n) (e₀ : Gℝ ≃ₜ* spinGroup P₀)
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀) :
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A[B₀])
      (cK : ChartedSpace (Fin nK → ℝ) Kc),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A[B₀]) (hLK : LieGroup IK ∞ Kc) (hcomp : CompactSpace Kc),
      let := hLA
      let := hLK
      let := hcomp
      ∃ (hSimple : LieAlgebra.IsSimple ℝ 𝔤),
      let := hSimple
      let : IsKilling ℝ 𝔤 := inferInstance
      ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
        (hs : ContMDiff (I G) (I G) ∞ θ) (hsi : ContMDiff (I G) (I G) ∞ θ.symm),
      let := ha
      ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kc)
        (hR : IsNormalizedRootFamily (IG := I G) (IK := IK) (IA := IA)
          C B[B₀] K M[B₀] θ hs hsi a φ rot)
        (κ : (N[B₀] ⧸ D[B₀]) ≃* W),
      ∃ (t₂L : T2Space (spinGroup P₊)) (t₂R : T2Space (spinGroup P₋)),
      letI := t₂L
      letI := t₂R
      ∃ (CL : AlgebraicDoubleCover SO (spinGroup P₊))
        (CR : AlgebraicDoubleCover SO (spinGroup P₋))
        (hL : IsCoveringMap (CL.proj : spinGroup P₊ → SO))
        (hC : IsCoveringMap (CR.proj : spinGroup P₋ → SO))
        (e : (spinGroup P₊ × spinGroup P₋) ≃ₜ* Kc),
      (∀ x, (CL.proj x).val = LinearMap.toMatrixAlgEquiv'
        (spinVectorAction P₊ x : Module.End ℝ (J → ℝ))) ∧
      (∀ y, (CR.proj y).val = LinearMap.toMatrixAlgEquiv'
        (spinVectorAction P₋ y : Module.End ℝ (J → ℝ))) ∧
      e (CL.z, CR.z) = (preimageCover C K).z ∧
      (∀ g : N[B₀], ∃ v : orthogonalProductSplitNormalizer (Function.Embedding.refl J),
        v.val = (CL.proj.prodMap CR.proj)
            (e.symm ((Subgroup.inclusion inf_le_left : N[B₀] →* Kc) g)) ∧
        κ (QuotientGroup.mk g) = typeD_splitWeylAction v) ∧
      (∀ δ : FDRep ℂ (C.preimage M[B₀]),
        genuinePseudosphericalCartanRepresentations hR δ ↔
          Representation.IsIrreducible δ.ρ ∧ (preimageCover C M[B₀]).IsGenuine δ.ρ) ∧
      let Pet := (typeDSpinPetiteCompactObjects hR).FullSubcategory
      let Cart := (genuinePseudosphericalCartanRepresentations hR).FullSubcategory
      let Row (δ : Cart) (x : TypeDSpinTableFiveEntry (n + 1)) (mu : Pet) :=
        ∃ (μ₀ : Representation ℂ Kc δ.obj)
          (hs₀ : IsSmoothFiniteRepresentation («I» := IK) inferInstance μ₀)
          (hres : μ₀.comp (coveredCartanInclusion hR) = δ.obj.ρ),
          HasRepresentationLevelAtMost («I» := IK) _ μ₀ hs₀ (compactRootVectors hR) (1 / 2) ∧
          TypeDSpinTableFiveShape CL hL CR hC e.toMulEquiv x mu.obj inferInstance μ₀ ∧
          IsIsotypicOfType ℂ[C.preimage M[B₀]]
            (Representation.asModule (mu.obj.ρ.comp (coveredCartanInclusion hR)))
            (Representation.asModule δ.obj.ρ) ∧
          Nonempty (Representation.Equiv (compactMultiplicityRepresentation («μ» := mu.obj.ρ) hres)
            ((typeDSpinWeylFDRep x.weylRow).ρ.comp κ.toMonoidHom))
      (∀ (δ : Cart) (u : TypeDSpinWeylRows (n + 1)),
        ∃ x : TypeDSpinTableFiveEntry (n + 1), x.weylRow = u ∧ ∃ mu : Pet, Row δ x mu) ∧
      (∀ x : TypeDSpinTableFiveEntry (n + 1), ∃ (δ : Cart) (mu : Pet), Row δ x mu) ∧
      (∀ mu : Pet, ∃ (δ : Cart) (x : TypeDSpinTableFiveEntry (n + 1)) (nu : Pet),
        Nonempty (mu ≅ nu) ∧ Row δ x nu)
```

## Lemma 12.9 — Linear split odd spin groups

Reference assessment. The displayed compact types together with the trivial type exhaust the spherical petite family. Detection follows directly from the admitted Theorem 13.23.

Explicit admissions recorded for this entry include `13.23`.

**Langlands.RealCoveringGroups.lemma12_9_proved_with_theorem13_23**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalPetiteDetection.lean).

```lean
theorem lemma12_9_proved_with_theorem13_23
    (e a : Fin 2 ⊕ U ≃ J₀) (f : Fin 2 ⊕ W ≃ J)
    (R : η → GroupLieAlgebra Iₖ K)
    (hR : ∀ d : ℝ, d = 1 ∨ d = -1 → ∃ b,
      R b = rootCompactGenerator (orthogonalPairedPlaneRotation e f d)
          (orthogonalPairedPlaneRotation_zero e f d) ∨
      R b = -rootCompactGenerator (orthogonalPairedPlaneRotation e f d)
          (orthogonalPairedPlaneRotation_zero e f d))
    (hshort : ∃ b, R b = rootCompactGenerator (orthogonalDoubledPlaneRotation (Q := J) a)
        (orthogonalDoubledPlaneRotation_zero a) ∨
      R b = -rootCompactGenerator (orthogonalDoubledPlaneRotation (Q := J) a)
        (orthogonalDoubledPlaneRotation_zero a))
    (π : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hπ : IsSmoothLocallyFinite (I := Iₖ) π)
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → π k v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hsph : Module.finrank ℂ π.invariants = 1) (v : π.invariants) (hv : v ≠ 0)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : IsInvariantHermitianForm π σ B)
    (hpos : 0 < (B (v : V) (v : V)).re)
    (h13_23 : IsNonnegativeOnCompactFamily (sphericalPetiteFDReps («K» := K) (I := Iₖ) N M R) π B →
      IsUnitarizable π σ) :
    IsUnitarizable π σ ↔
      IsNonnegativeOnCompactFamily {τ | IsTypeBCompactTableType τ.ρ} π B
```

**Langlands.RealCoveringGroups.lemma12_9_rankOne_proved_with_theorem13_23**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalPetiteDetection.lean).

```lean
theorem lemma12_9_rankOne_proved_with_theorem13_23
    (hcard : Fintype.card J = 1) (a : Fin 2 ⊕ U ≃ J₀)
    (R : η → GroupLieAlgebra Iₖ K)
    (hshort : ∃ b, R b = rootCompactGenerator (orthogonalDoubledPlaneRotation (Q := J) a)
        (orthogonalDoubledPlaneRotation_zero a) ∨
      R b = -rootCompactGenerator (orthogonalDoubledPlaneRotation (Q := J) a)
        (orthogonalDoubledPlaneRotation_zero a))
    (π : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hπ : IsSmoothLocallyFinite (I := Iₖ) π)
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → π k v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hsph : Module.finrank ℂ π.invariants = 1) (v : π.invariants) (hv : v ≠ 0)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : IsInvariantHermitianForm π σ B)
    (hpos : 0 < (B (v : V) (v : V)).re)
    (h13_23 : IsNonnegativeOnCompactFamily (sphericalPetiteFDReps («K» := K) (I := Iₖ) N M R) π B →
      IsUnitarizable π σ) :
    IsUnitarizable π σ ↔
      IsNonnegativeOnCompactFamily {τ | IsTypeBCompactTableType τ.ρ} π B
```

**Langlands.RealCoveringGroups.exists_typeBOriginal_petiteTable_projection**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeBOriginalPetiteTable.lean).

```lean
theorem exists_typeBOriginal_petiteTable_projection
    [IsKilling ℝ Lie[G]] [ConnectedSpace (Sℝ ⟶ G.X)]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ) (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (cartanFixedSubgroup θ)] [LieGroup 𝓘(ℝ, V) ∞ (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)]
    (hK : ContMDiff 𝓘(ℝ, V) (Iₐ G) ∞ (cartanFixedSubgroup θ).subtype)
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    {r : ℕ} (hRank : 0 < r) (e₀ : typeB (Fin r) ℝ ≃ₗ⁅ℝ⁆ Lie[G]) :
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let t : (Sℝ ⟶ T.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
    let K := cartanFixedSubgroup θ
    let A := subgroupSchemePoints G P Sℝ
    ∀ (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]],
      (homLieDifferential (I := Iₐ T) (J := Iₐ G) t).toLinearMap.range = a.toSubmodule →
      (∀ X : a, mulAutDifferential θ hs hi (X : Lie[G]) = -(X : Lie[G])) →
      ∀ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]),
        (∀ α, IsNormalizedRootHom (IG := Iₐ G) (IC := 𝓘(ℝ, V)) a K.subtype θ hs hi α (φ α)) →
        ∀ (rot : a.root → ℝ → K)
          (hr : ∀ α, IsNormalizedRootRotation (IG := Iₐ G) (IK := 𝓘(ℝ, V))
            K.subtype (φ α) (rot α)),
          let J := Fin r
          let U := Unit ⊕ J
          let B := Matrix (U ⊕ J) (U ⊕ J) ℝ
          let ed : J ↪ U := Function.Embedding.inr
          let Iₘ := ModelWithCorners.prod 𝓘(ℝ, ↥𝔬[U]) 𝓘(ℝ, ↥𝔬[J])
          let Z := fun α ↦ rootCompactGenerator (I := 𝓘(ℝ, V)) (rot α) (hr α).2.1
          let U₀ := if r = 1 then Fin 0 else Unit ⊕ Fin (r-2)
          let : Fintype U₀ := by
            dsimp only [U₀]
            split <;> infer_instance
          let : DecidableEq U₀ := by
            dsimp only [U₀]
            split <;> infer_instance
          Finite ↥(A ⊓ K) ∧
          ∃ (f : (Sℝ ⟶ G.X) →* Bˣ) (c : K →* (SO[U] × SO[J])),
            (∀ g, g ∈ A ↔ (f g : B) ∈ orthogonalSplitCartanMatrices ed) ∧
            (∀ x : J → ℝ, ∃ g : A, (f g.val : B).toBlocks₁₂ =
              orthogonalProductSplitDiagonal ed x) ∧
            Function.Surjective c ∧ IsLocalDiffeomorph 𝓘(ℝ, V) Iₘ ∞ c ∧
            (∀ k : K, (f k.val : B) = orthogonalProductBlockMatrix (c k)) ∧
            IsStandardOrthogonalGeneratorFamily (U := U₀) (V := Fin (r-2))
              (fun α ↦ homLieDifferential (I := 𝓘(ℝ, V)) (J := Iₘ) c (Z α))
```

## Lemma 12.10 — Covers of split odd spin groups

Reference assessment. The full original-group theorem exists_original_typeB_lemma1210 and the original rank-one companion are verified. The actual Clifford Spin covers, compact Cartan and common full Weyl quotient are constructed; exhaustion, converse, both parity tables, all Hodge signs and all inducing signs are included. All 382 fixed principal statements have accepted proofs and standard-axiom reports.

**Langlands.RealCoveringGroups.exists_original_typeB_lemma1210**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeBOriginalLemma1210.lean).

```lean
theorem exists_original_typeB_lemma1210
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec ℝₐ))))
    (hA : A₀ = subgroupSchemePoints G P Sℝ)
    {n₀ : ℕ} [ChartedSpace (Fin n₀ → ℝ) K₀]
    [LieGroup 𝓘(ℝ, Fin n₀ → ℝ) ∞ K₀]
    (hK : ContMDiff 𝓘(ℝ, Fin n₀ → ℝ) I[G] ∞ (K₀).subtype)
    (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]]
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G])
    (rot : a.root → ℝ → K̃)
    (hR : IsNormalizedRootFamily (IG := I[G]) («IK» := IK) («IA» := IA)
      C B K₀ M₀ θ hs hi a φ rot)
    (hproj : ContMDiff IK I[G] ∞ (C.proj.comp (K̃).subtype))
    (hCartan : IsCartanInvolution (mulAutDifferential θ hs hi))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : Lie[G]) = -(X : Lie[G]))
    (f : a.root → RealSL 2 →* (Sℝ ⟶ G.X))
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I[G] ∞ (f α))
    (hdf : ∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I[G] (f α) 1 v = φ α (sl2TangentLieEquiv v))
    (hn : 1 ≤ n) (eB : typeB (Fin (n + 1)) ℝ ≃ₗ⁅ℝ⁆ Lie[G]) :
    let T₀ := (P : Grp (Over (Spec ℝₐ)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T₀.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T₀.X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec ℝₐ) := ⟨Over.w P.arrow.hom.hom⟩
    ∀ (eA : Lie[T₀] ≃ₗ[ℝ] a)
      (heA : let t : (Sℝ ⟶ T₀.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
        ∀ X, (eA X : Lie[G]) = LieGroups.homLieDifferential (I := I[T₀]) («J» := I[G]) t X)
      (χ : a.root → CharacterGroup ℝₐ T₀)
      (hχ : ∀ α, IsAlgebraicAdjointWeight G.X.left T₀.X.left P.arrow.hom.hom.left
        (χ α) (φ α sl2E))
      (hχd : ∀ α X, characterTangentFunctional T₀ (χ α) X = α.1 (eA X))
      (κ : a.root → CocharacterGroup ℝₐ T₀)
      (hκd : ∀ α, eA (mfderiv 𝓘(ℝ, ℝ) I[T₀] (cocharacterRealMap (κ α))
        (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.1),

      letI : PathConnectedSpace L := pathConnectedSpace_definite_spinGroup 1 (Or.inl rfl)
        (by simp <;> omega)
      letI : PathConnectedSpace R := pathConnectedSpace_definite_spinGroup (-1) (Or.inr rfl)
        (by simp <;> omega)
      ∃ (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup T ℝ) L)
        (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R)
        (hL : IsCoveringMap (CL.proj : L → _)) (hRight : IsCoveringMap (CR.proj : R → _))
        (hTL : T2Space L) (hTR : T2Space R),
        letI := hTL
        letI := hTR
        (CL.z : CliffordAlgebra Q₊) = -1 ∧
        (∀ g, (CL.proj g).val = LinearMap.toMatrixAlgEquiv'
          (spinVectorAction Q₊ g : Module.End ℝ (T → ℝ))) ∧
        (CR.z : CliffordAlgebra Q₋) = -1 ∧
        (∀ g, (CR.proj g).val = LinearMap.toMatrixAlgEquiv'
          (spinVectorAction Q₋ g : Module.End ℝ (J → ℝ))) ∧
      let Mat := Matrix (T ⊕ J) (T ⊕ J) ℝ
      let emb : J ↪ T := Function.Embedding.inr
      let Nm := orthogonalProductSplitNormalizer emb
      let Np := Nm.comap (CL.proj.prodMap CR.proj)
      let wp := typeBSpinProductWeylAction CL CR
      let Ds := (diagonalSignsToSpecialOrthogonal («ι» := J)).range
      let Pc := fiberProduct
        (doubleCoverPullback CL (specialOrthogonalFixExtraLine.comp Ds.subtype))
        (preimageCover CR Ds)
      ∃ (F : (Sℝ ⟶ G.X) →* Matˣ) (hF : ContMDiff I[G] 𝓘(ℝ, Mat) ∞ F)
        (d₀ : Lie[G] ≃ₗ⁅ℝ⁆ so' T J ℝ) (x : a ≃ₗ[ℝ] (J → ℝ))
        (u₀ : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J ℝ)).root)
        (c : K₀ →* (Matrix.specialOrthogonalGroup T ℝ × Matrix.specialOrthogonalGroup J ℝ))
        (e : L × R ≃ₜ* K̃) (α₀ : a.root)
        (d : Ñ ≃* Np) (u : Ñ ⧸ D̃ ≃* SignedPermutation J) (m : M̃ ≃* Pc)
        (w : SignedPermutation J ≃* (IsKilling.rootSystem a).weylGroup) (v : a.root → Ñ),
        (∀ X, matrixGroupLieDifferential F hF X = (d₀ X : Mat)) ∧
        (∀ X, (d₀ (mulAutDifferential θ hs hi X) : Mat) = -(d₀ X : Mat)ᵀ) ∧
        (∀ X : a, (d₀ (X : Lie[G]) : Mat) =
          Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal emb (x X))
            (orthogonalProductSplitDiagonal emb (x X))ᵀ 0) ∧
        (∀ (α : a.root) (X : a), α.1 X = (u₀ α).1 (typeBDiagonalLinearEquiv (-(x X)))) ∧
        IsCoveringMap (c : K₀ → _) ∧ Function.Surjective c ∧
        (∀ k : K₀, (F k.val : Mat) = orthogonalProductBlockMatrix (c k)) ∧
        (∀ g, g ∈ A₀ ↔ (F g : Mat) ∈ orthogonalSplitCartanMatrices emb) ∧
        (∀ t : J → ℝ, ∃ g : A₀,
          (F g.val : Mat).toBlocks₁₂ = orthogonalProductSplitDiagonal emb t) ∧
        (∀ k, c ((preimageCover C K₀).proj (e k)) = (CL.proj k.1, CR.proj k.2)) ∧
        e (CL.z, 1) = rot α₀ Real.pi ∧ e (CL.z, CR.z) = (preimageCover C K₀).z ∧
        (∀ α : a.root,
          let form := (IsKilling.rootSystem a).posRootForm ℤ
          let Long := ∀ β, form.rootLength β ≤ form.rootLength α
          (Long → (rot α (2 * Real.pi) : E) = C.z) ∧
            (¬ Long → (rot α (2 * Real.pi) : E) = 1)) ∧
        (∀ g : Ñ, (d g).val = e.symm ⟨g.val, g.property.1⟩) ∧
        (wp.ker).comap d.toMonoidHom = D̃ ∧
        (∀ g : Ñ, u (QuotientGroup.mk g) = wp (d g)) ∧
        (∀ h : M̃, ((m h).val.1.val.2, (m h).val.2.val) =
          e.symm ⟨h.val, h.property.2⟩) ∧
        m (prescribedRootElements hR α₀) = typeBSpinCartanShort CL CR ∧
        m (preimageCover C M₀).z = typeBSpinCartanDiagonal CL CR ∧
        (∃ q : M̃ →* CR.preimage Ds, Function.Surjective q ∧
          (∀ h, (q h : R) = (m h).val.2.val) ∧
          (∀ h, q h = 1 ↔ h = 1 ∨ h = prescribedRootElements hR α₀) ∧
          q (preimageCover C M₀).z = (preimageCover CR Ds).z) ∧
        (∀ α, (v α).val = (rot α (Real.pi / 2)).val) ∧
        (∀ α, (u.trans w) (QuotientGroup.mk (v α)) =
          RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) α) ∧
        (∀ α, ((v α) ^ 2).val = (prescribedRootElements hR α : E)) ∧
        Finite M̃ ∧ Finite D̃ ∧ Finite Ñ
        ∧
    (
    (
    letI := typeACoveredCompactChartedSpace CR hRight
    letI := typeACoveredCompactLieGroup CR hRight
    ∃ (Ξ : TypeBRightCompactRowCoordinates CR hRight)
      (label : GenuineFiniteCartanClasses (preimageCover CR Ds) ≃ TypeASpinLabel n),
      ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
        (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
        ∃ (σ : Representation ℂ (CR.preimage Ds) δ)
          (hiσ : Representation.IsIrreducible σ) (hgσ : (preimageCover CR Ds).IsGenuine σ)
          (μR : Representation ℂ R δ)
          (hsR : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))) inferInstance μR),
          σ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
          μR.comp (CR.preimage Ds).subtype = σ ∧ CR.IsGenuine μR ∧ Representation.IsIrreducible μR ∧
          HasTypeBRightCompactPlaneLevel CR hRight μR (1 / 2) ∧
          HasTypeBRightCompactRowHighestWeight CR hRight Ξ
            (label (Quotient.mk _ ⟨FDRep.of σ, hiσ, hgσ⟩)) 0 μR ∧
          (∀ ho : Odd (Fintype.card J), Nonempty (Representation.Equiv μR
            ((typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom.toMonoidHom.comp
              (typeBRightComplexCliffordHom («J» := J) (MulEquiv.refl R))))) ∧
          (∀ he : Even (Fintype.card J), ∃ ε : ℂ, ε * ε = 1 ∧
            Nonempty (Representation.Equiv μR
              ((evenCliffordVolumeAction (QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ ((-1 : ℝ) : ℂ))) (Pi.basisFun ℂ J) originalLemma1210NegativeComplex_ortho
                (typeBRightEvenCliffordExteriorEquiv («J» := J) he) ε).toMonoidHom.comp
                (typeBRightComplexCliffordHom («J» := J) (MulEquiv.refl R))))) ∧
          let «μ» := μR.comp ((MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom)
          ∃ hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance «μ»,
            «μ».comp (coveredCartanInclusion hR) = δ.ρ ∧
            (preimageCover C K₀).IsGenuine «μ» ∧ Representation.IsIrreducible «μ» ∧
            HasRepresentationLevelAtMost (I := IK) inferInstance «μ» hsμ
              (compactRootVectors hR) (1 / 2) ∧
            ∀ (ν : Representation ℂ K̃ δ)
              (hsν : IsSmoothFiniteRepresentation (I := IK) inferInstance ν),
              ν.comp (coveredCartanInclusion hR) = δ.ρ →
              HasRepresentationLevelAtMost (I := IK) inferInstance ν hsν
                (compactRootVectors hR) (1 / 2) → ν = «μ»
    )
    ∧
    (
    ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
    (hgδ : (preimageCover C M₀).IsGenuine δ.ρ)
    (τ : FDRep ℂ K̃) [Representation.IsIrreducible τ.ρ]
    (hτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ.ρ)
    (hgτ : (preimageCover C K₀).IsGenuine τ.ρ)
    (hlevel : HasRepresentationLevelAtMost (I := IK) inferInstance τ.ρ hτ
      (compactRootVectors hR) 2)
    (f : IntertwiningMap (τ.ρ.comp (coveredCartanInclusion hR)) δ.ρ) (hf : f ≠ 0),
    let CL' := typeBPositiveCoordinateCover CL
    let hL' := typeBPositiveCoordinateCover_isCoveringMap CL hL
    letI := typeACoveredCompactChartedSpace CL' hL'
    letI := typeACoveredCompactLieGroup CL' hL'
    letI := typeACoveredCompactChartedSpace CR hRight
    letI := typeACoveredCompactLieGroup CR hRight
    ∃ (δR : Representation ℂ (CR.preimage Ds) δ),
      Representation.IsIrreducible δR ∧ (preimageCover CR Ds).IsGenuine δR ∧
      δR.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
      ∃ (μ₀ : Representation ℂ R δ),
        μ₀.comp (CR.preimage Ds).subtype = δR ∧ CR.IsGenuine μ₀ ∧ Representation.IsIrreducible μ₀ ∧
        HasTypeBRightCompactPlaneLevel CR hRight μ₀ (1 / 2) ∧
        HasTypeBOriginalRightSpinRow (n := n) (MulEquiv.refl R) μ₀ ∧
        ∃ (ρ : FDRep ℂ L) (σ : FDRep ℂ R), Representation.IsIrreducible ρ.ρ ∧ Representation.IsIrreducible σ.ρ ∧
          ∃ (hρ : IsSmoothFiniteRepresentation
              (I := 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule
                (LieAlgebra.Orthogonal.so (Fin (n + 2)) ℝ)))) inferInstance ρ.ρ)
            (hσ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))) inferInstance σ.ρ),
            let π := Representation.tprod (ρ.ρ.comp (MonoidHom.fst L R))
              (σ.ρ.comp (MonoidHom.snd L R))
            Nonempty (Representation.Equiv π (τ.ρ.comp e.toMulEquiv.toMonoidHom)) ∧
            ρ.ρ CL.z = 1 ∧ CR.IsGenuine σ.ρ ∧
            ((ρ.ρ = 1 ∧
              Nonempty (Representation.Equiv ρ.ρ (Representation.trivial ℂ L ℂ)) ∧
              ∃ k : ℕ, k ≤ (n + 1) / 2 ∧
                HasTypeBRightCompactTwoRowRestriction CR μ₀ k σ.ρ) ∨
             (ρ.ρ ≠ 1 ∧ HasTypeBOriginalNontrivialLeftExteriorRow CL ρ.ρ ∧
               HasTypeBOriginalRightSpinRow (n := n) (MulEquiv.refl R) σ.ρ)) ∧
            (ρ.ρ = 1 → Nonempty (Representation.Equiv (τ.ρ.comp e.toMulEquiv.toMonoidHom)
              (σ.ρ.comp (MonoidHom.snd L R))))
    )
    ∧
    (
    ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
      (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
      ∃ (δR : Representation ℂ (CR.preimage Ds) δ)
        (hiδR : Representation.IsIrreducible δR) (hgδR : (preimageCover CR Ds).IsGenuine δR),
        δR.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
        ∃ μR : Representation ℂ R δ,
          μR.comp (CR.preimage Ds).subtype = δR ∧ CR.IsGenuine μR ∧ Representation.IsIrreducible μR ∧
          HasTypeBRightCompactPlaneLevel CR hRight μR (1 / 2) ∧
          (∀ (k : ℕ) (hk : k ≤ (n + 1) / 2), ∃ ν : FDRep ℂ R,
            IsTypeBRightCompactPetite CR hRight ν.ρ ∧
            HasTypeBRightCompactTwoRowRestriction CR μR k ν.ρ) ∧
          (∀ (k : ℕ) (hk : k ≤ (n + 1) / 2) (ν : FDRep ℂ R)
            (hν : IsTypeBRightCompactPetite CR hRight ν.ρ)
            (a : HasTypeBRightCompactTwoRowRestriction CR μR k ν.ρ),
            let «μ» := typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ
            Representation.IsIrreducible «μ» ∧ (preimageCover C K₀).IsGenuine «μ» ∧
              ∃ hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance «μ»,
                HasRepresentationLevelAtMost (I := IK) inferInstance «μ» hsμ
                  (compactRootVectors hR) 2 ∧
                ∃ f : IntertwiningMap («μ».comp (coveredCartanInclusion hR)) δ.ρ, f ≠ 0) ∧
          (∀ (ρ : FDRep ℂ L) (σ : FDRep ℂ R)
            (hρ : HasTypeBOriginalNontrivialLeftExteriorRow CL ρ.ρ)
            (hσ : HasTypeBOriginalRightSpinRow (n := n) (MulEquiv.refl R) σ.ρ),
            let «μ» := (Representation.tprod (ρ.ρ.comp (MonoidHom.fst L R)) (σ.ρ.comp (MonoidHom.snd L R))).comp e.symm.toMulEquiv.toMonoidHom
            Representation.IsIrreducible «μ» ∧ (preimageCover C K₀).IsGenuine «μ» ∧
              ∃ hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance «μ»,
                HasRepresentationLevelAtMost (I := IK) inferInstance «μ» hsμ
                  (compactRootVectors hR) 2 ∧
                ∃ f : IntertwiningMap («μ».comp (coveredCartanInclusion hR)) δ.ρ, f ≠ 0)
    )
    ∧
    (
    ∀ ho : Odd (Fintype.card J),
    let spin := (typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom.toMonoidHom.comp
      (typeBRightComplexCliffordHom («J» := J) (MulEquiv.refl R))
      ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
        (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
        ∃ (μR : Representation ℂ R δ) (μ₀ : Representation ℂ K̃ δ)
          (hs₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀)
          (hres : μ₀.comp (coveredCartanInclusion hR) = δ.ρ),
          μ₀ = typeBOriginalRightCompactPullback e.toMulEquiv μR ∧
          CR.IsGenuine μR ∧ HasTypeBRightCompactPlaneLevel CR hRight μR (1 / 2) ∧
          (preimageCover C K₀).IsGenuine μ₀ ∧
          HasRepresentationLevelAtMost (I := IK) inferInstance μ₀ hs₀
            (compactRootVectors hR) (1 / 2) ∧
          Nonempty (Representation.Equiv μ₀
            (typeBOriginalRightCompactPullback e.toMulEquiv spin)) ∧
          Nonempty (Representation.Equiv
            (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀) («μ» := μ₀) hres)
            (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)) ∧
          Nonempty (Representation.Equiv
            (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀)
              (V := ((⋀[ℂ]^0 (T → ℂ)) ⊗[ℂ] SpinSpace[J]))
              («μ» := typeBOriginalExteriorProductCompact CL e.toMulEquiv spin 0) hres)
            (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)) ∧
          (∀ (k : ℕ) (hk : 0 < k) (hk' : 2 * k < Fintype.card J),
            Nonempty (Representation.Equiv
              (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀)
                (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] SpinSpace[J]))
                («μ» := typeBOriginalExteriorProductCompact CL e.toMulEquiv spin k) hres)
              (((signedSubsetRepresentation («ι» := J) k).prod
                (signedSubsetRepresentation («ι» := J) (Fintype.card J + 1 - k))).comp
                  u.toMonoidHom)) ∧
            ∃ f : CompactMultiplicity (F := δ) (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] SpinSpace[J])) (C.preimage A₀) K̃ δ.ρ
              (typeBOriginalExteriorProductCompact CL e.toMulEquiv spin k), f ≠ 0) ∧
          (∀ (m : ℕ) (hmiddle : Fintype.card J = 2 * m + 1) (a : ℂ)
            (ha : a * a = (-1 : ℂ)^(m + 1)),
            let hk : 2 * (m + 1) = Fintype.card (Unit ⊕ₗ J) := by
              have hcard : Fintype.card (Unit ⊕ₗ J) = 1 + Fintype.card J := by simp
              omega
            Nonempty (Representation.Equiv
              (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀)
                (V := ↥(compactMiddleExteriorEigenspace («J» := Unit ⊕ₗ J) (m + 1) hk a).toSubmodule ⊗[ℂ] SpinSpace[J])
                («μ» := typeBOriginalMiddleProductCompact («J» := J) (V := SpinSpace[J])
                CL e.toMulEquiv spin (m + 1) hk a) hres)
              ((signedSubsetRepresentation («ι» := J) (m + 1)).comp u.toMonoidHom)) ∧
            ∃ f : CompactMultiplicity (F := δ)
              (V := ↥(compactMiddleExteriorEigenspace («J» := Unit ⊕ₗ J) (m + 1) hk a).toSubmodule ⊗[ℂ] SpinSpace[J])
              (C.preimage A₀) K̃ δ.ρ
              (typeBOriginalMiddleProductCompact CL e.toMulEquiv spin (m + 1) hk a), f ≠ 0) ∧
          (∀ (k : ℕ) (hk : k ≤ (n + 1) / 2) (ν : FDRep ℂ R)
            (a : HasTypeBRightCompactTwoRowRestriction CR μR k ν.ρ),
            Nonempty (Representation.Equiv
              (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀)
                («μ» := typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ) hres)
              ((typeATwoRowFDRep n k).ρ.comp
                (SemidirectProduct.rightHom.comp u.toMonoidHom))) ∧
            ∃ f : CompactMultiplicity (F := δ) (C.preimage A₀) K̃ δ.ρ
              (typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ), f ≠ 0)
    )
    ∧
    (
    ∀ heven : Even (n + 1),
    let heSpin : Even (Fintype.card J) := by
        change Even (Fintype.card (Fin (n + 1)))
        simpa only [Fintype.card_fin] using heven
    ∃ (Ξ : TypeBRightCompactRowCoordinates CR hRight)
      (label : GenuineFiniteCartanClasses (preimageCover CR Ds) ≃ TypeASpinLabel n),
      (∀ b₀ : TypeASpinLabel n, ∃ (σ : FDRep ℂ (CR.preimage Ds))
        (hiσ : Representation.IsIrreducible σ.ρ) (hgσ : (preimageCover CR Ds).IsGenuine σ.ρ),
        label (Quotient.mk _ ⟨σ, hiσ, hgσ⟩) = b₀ ∧
        IsPseudosphericalMType hR
          (σ.ρ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom)) ∧
        (preimageCover C M₀).IsGenuine
          (σ.ρ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom))) ∧
      ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
        (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
        ∃ (δR : Representation ℂ (CR.preimage Ds) δ)
          (hiδR : Representation.IsIrreducible δR) (hgδR : (preimageCover CR Ds).IsGenuine δR),
          δR.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
          let b₀ := label (Quotient.mk _ ⟨FDRep.of δR, hiδR, hgδR⟩)
          let «γ» := typeBSpinLabelSign b₀
          ∃ (μR : Representation ℂ R δ) (μ₀ : Representation ℂ K̃ δ)
            (hs₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀)
            (hres : μ₀.comp (coveredCartanInclusion hR) = δ.ρ),
            μ₀ = typeBOriginalRightCompactPullback e.toMulEquiv μR ∧
            μR.comp (CR.preimage Ds).subtype = δR ∧
            CR.IsGenuine μR ∧ Representation.IsIrreducible μR ∧
            HasTypeBRightCompactPlaneLevel CR hRight μR (1 / 2) ∧
            HasTypeBRightCompactRowHighestWeight CR hRight Ξ b₀ 0 μR ∧
            (preimageCover C K₀).IsGenuine μ₀ ∧
            HasRepresentationLevelAtMost (I := IK) inferInstance μ₀ hs₀
              (compactRootVectors hR) (1 / 2) ∧
            Nonempty (Representation.Equiv μ₀ (typeBOriginalRightCompactPullback e.toMulEquiv
              (typeBRightEvenCompactHalfSpin (n := n) (MulEquiv.refl R) heSpin «γ»))) ∧
            HasTypeBRightCompactRowHighestWeight CR hRight Ξ b₀ 0
              (typeBRightEvenCompactHalfSpin (n := n) (MulEquiv.refl R) heSpin «γ») ∧
            Nonempty (Representation.Equiv (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀) («μ» := μ₀) hres)
              (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)) ∧
            Nonempty (Representation.Equiv (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀)
              (V := ((⋀[ℂ]^0 (T → ℂ)) ⊗[ℂ] HalfSpace[J,heSpin,«γ»]))
              («μ» := typeBOriginalExteriorProductCompact CL e.toMulEquiv
                (typeBRightEvenCompactHalfSpin (n := n) (MulEquiv.refl R) heSpin «γ») 0) hres)
              (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)) ∧
            Subsingleton (CompactMultiplicity (F := δ)
              (V := ((⋀[ℂ]^0 (T → ℂ)) ⊗[ℂ] HalfSpace[J,heSpin,-«γ»])) (C.preimage A₀) K̃ δ.ρ
              (typeBOriginalExteriorProductCompact CL e.toMulEquiv
                (typeBRightEvenCompactHalfSpin (n := n) (MulEquiv.refl R) heSpin (-«γ»)) 0)) ∧
            (∀ (k : ℕ) (hk₀ : 0 < k) (hk : 2 * k ≤ Fintype.card J),
              let b₁ := typeBSpinLabelParityShift heven b₀ k
              let b₂ := typeBSpinLabelParityShift heven b₀ (k + 1)
              let S₁ := typeBRightEvenCompactHalfSpin (n := n) (MulEquiv.refl R) heSpin (typeBSpinLabelSign b₁)
              let S₂ := typeBRightEvenCompactHalfSpin (n := n) (MulEquiv.refl R) heSpin (typeBSpinLabelSign b₂)
              HasTypeBRightCompactRowHighestWeight CR hRight Ξ b₁ 0 S₁ ∧
              HasTypeBRightCompactRowHighestWeight CR hRight Ξ b₂ 0 S₂ ∧
              Nonempty (Representation.Equiv (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀)
                (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HalfSpace[J,heSpin,typeBSpinLabelSign b₁]))
                («μ» := typeBOriginalExteriorProductCompact CL e.toMulEquiv S₁ k) hres)
                ((signedSubsetRepresentation («ι» := J) k).comp u.toMonoidHom)) ∧
              Nonempty (Representation.Equiv (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀)
                (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HalfSpace[J,heSpin,typeBSpinLabelSign b₂]))
                («μ» := typeBOriginalExteriorProductCompact CL e.toMulEquiv S₂ k) hres)
                ((signedSubsetRepresentation («ι» := J) (Fintype.card J + 1 - k)).comp
                  u.toMonoidHom)) ∧
              (∃ f : CompactMultiplicity (F := δ)
                (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HalfSpace[J,heSpin,typeBSpinLabelSign b₁]))
                (C.preimage A₀) K̃ δ.ρ
                (typeBOriginalExteriorProductCompact CL e.toMulEquiv S₁ k), f ≠ 0) ∧
              ∃ f : CompactMultiplicity (F := δ)
                (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HalfSpace[J,heSpin,typeBSpinLabelSign b₂]))
                (C.preimage A₀) K̃ δ.ρ
                (typeBOriginalExteriorProductCompact CL e.toMulEquiv S₂ k), f ≠ 0) ∧
            (∀ (k : ℕ) (hk : k ≤ (n + 1) / 2) (ν : FDRep ℂ R)
              (hν : IsTypeBRightCompactPetite CR hRight ν.ρ)
              (a : HasTypeBRightCompactTwoRowRestriction CR
                (typeBRightEvenCompactHalfSpin (n := n) (MulEquiv.refl R) heSpin «γ») k ν.ρ),
              HasTypeBRightCompactRowHighestWeight CR hRight Ξ b₀ k ν.ρ ∧
              Nonempty (Representation.Equiv (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀)
                («μ» := typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ) hres)
                ((typeATwoRowFDRep n k).ρ.comp
                  (SemidirectProduct.rightHom.comp u.toMonoidHom))) ∧
              ∃ f : CompactMultiplicity (F := δ) (C.preimage A₀) K̃ δ.ρ
                (typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ), f ≠ 0) ∧
            (∀ (k : ℕ) (ν : FDRep ℂ R)
              (a : HasTypeBRightCompactTwoRowRestriction CR
                (typeBRightEvenCompactHalfSpin (n := n) (MulEquiv.refl R) heSpin (-«γ»)) k ν.ρ),
              Subsingleton (CompactMultiplicity (F := δ) (C.preimage A₀) K̃ δ.ρ
                (typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ)))
    )
    )
```

**Langlands.RealCoveringGroups.exists_typeBRankOneOriginalTable_of_algebraic_group**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeBOriginalRankOneTableMultiplicities.lean).

```lean
theorem exists_typeBRankOneOriginalTable_of_algebraic_group
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec ℝₐ))))
    (hA : A₀ = subgroupSchemePoints G P Sℝ)
    {n₀ : ℕ} [ChartedSpace (Fin n₀ → ℝ) K₀]
    [LieGroup 𝓘(ℝ, Fin n₀ → ℝ) ∞ K₀]
    (hK : ContMDiff 𝓘(ℝ, Fin n₀ → ℝ) I[G] ∞ (K₀).subtype)
    (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]]
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G])
    (rot : a.root → ℝ → K̃)
    (hR : IsNormalizedRootFamily (IG := I[G]) («IK» := IK) («IA» := IA)
      C B K₀ M₀ θ hs hi a φ rot)
    (hproj : ContMDiff IK I[G] ∞ (C.proj.comp (K̃).subtype))
    (hCartan : IsCartanInvolution (mulAutDifferential θ hs hi))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : Lie[G]) = -(X : Lie[G]))
    (f : a.root → RealCoveringGroup.RealSL 2 →* (Sℝ ⟶ G.X))
    (hf : ∀ β, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I[G] ∞ (f β))
    (hdf : ∀ β (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I[G] (f β) 1 X = φ β (sl2TangentLieEquiv X))
    (eB : LieAlgebra.Orthogonal.typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ Lie[G]) :
    (
    let T₀ := (P : Grp (Over (Spec ℝₐ)));
    let : IsClosedImmersion P.arrow.hom.hom.left := hP;
    let : IsAffine T₀.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left;
    let : Smooth T₀.X.hom := hT.smooth;
    let : P.arrow.hom.hom.left.IsOver (Spec ℝₐ) := ⟨Over.w P.arrow.hom.hom⟩;
    ∀ (eA : Lie[T₀] ≃ₗ[ℝ] a)
      (heA : let t : (Sℝ ⟶ T₀.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom;
        ∀ X, (eA X : Lie[G]) = LieGroups.homLieDifferential (I := I[T₀]) (J := I[G]) t X)
      (χ : a.root → CharacterGroup ℝₐ T₀)
      (hχ : ∀ β, IsAlgebraicAdjointWeight G.X.left T₀.X.left P.arrow.hom.hom.left
        (χ β) (φ β sl2E))
      (hχd : ∀ β X, characterTangentFunctional T₀ (χ β) X = β.1 (eA X))
      (κ : a.root → CocharacterGroup ℝₐ T₀)
      (hκd : ∀ β, eA (mfderiv 𝓘(ℝ, ℝ) I[T₀] (cocharacterRealMap (κ β))
        (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot β.1),
      ∃ (α : a.root) (q : a.root → Ñ)
        (w : (Ñ ⧸ D̃) ≃* (IsKilling.rootSystem a).weylGroup),
        (∀ β, (q β : E) = (rot β (Real.pi / 2) : E)) ∧
        (∀ β, w (QuotientGroup.mk (q β)) = RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) β) ∧
        (∀ β, (rot β (2 * Real.pi) : E) = C.z) ∧
        ∃ (sgn : (Ñ ⧸ D̃) →* ℂˣ) (χ : ℤ → Representation ℂ K̃ ℂ),
          (sgn (QuotientGroup.mk (q α)) : ℂ) = -1 ∧
          (∀ m t v, χ m (rot α t) v = typeBRankOnePhase m t • v) ∧
          (∀ m, IsTypeBRankOnePetiteDoubledWeight m →
            Representation.IsIrreducible (χ m) ∧ (preimageCover C K₀).IsGenuine (χ m) ∧
            ∃ hχ : IsSmoothFiniteRepresentation (I := IK) inferInstance (χ m),
              HasRepresentationLevelAtMost inferInstance (χ m) hχ (compactRootVectors hR) 2) ∧
          (∀ m₀ : ℤ, (m₀ = -1 ∨ m₀ = 1) →
            IsPseudosphericalMType hR ((χ m₀).comp (coveredCartanInclusion hR)) ∧
              (preimageCover C M₀).IsGenuine ((χ m₀).comp (coveredCartanInclusion hR))) ∧
          (∀ (τ : FDRep ℂ K̃) (hiτ : Representation.IsIrreducible τ.ρ)
            (hsτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ.ρ)
            (hgτ : (preimageCover C K₀).IsGenuine τ.ρ),
            HasRepresentationLevelAtMost inferInstance τ.ρ hsτ (compactRootVectors hR) 2 →
            ∃! m : ℤ, IsTypeBRankOnePetiteDoubledWeight m ∧ Nonempty (Representation.Equiv τ.ρ (χ m))) ∧
          ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
            (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
            ∃ (m₀ : ℤ) (eδ : δ ≃ₗ[ℂ] ℂ) (μ₀ : Representation ℂ K̃ δ)
              (hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀)
              (hδ : μ₀.comp (coveredCartanInclusion hR) = δ.ρ),
              (m₀ = -1 ∨ m₀ = 1) ∧ Representation.IsIrreducible μ₀ ∧ (preimageCover C K₀).IsGenuine μ₀ ∧
              HasRepresentationLevelAtMost inferInstance μ₀ hsμ (compactRootVectors hR) (1 / 2) ∧
              ∀ m, IsTypeBRankOnePetiteDoubledWeight m →
                ((∃ T : CompactMultiplicity (C.preimage A₀) K̃ δ.ρ (χ m), T ≠ 0) ↔
                  ∃ k : ℤ, m - m₀ = 4 * k) ∧
                Module.finrank ℂ (CompactMultiplicity (C.preimage A₀) K̃ δ.ρ (χ m)) =
                  (if ∃ k : ℤ, m - m₀ = 4 * k then 1 else 0) ∧
                ((∃ k : ℤ, m - m₀ = 4 * k) →
                  Nonempty (Representation.Equiv
                    (compactMultiplicityRepresentation («μ» := χ m) hδ)
                    (scalarCharacterTwist (if m = m₀ then 1 else sgn)
                      (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ))))
    )
```

## Proposition 12.11 — The set of petite Weyl constituents

Reference assessment. The permanent declarations originalCovered_proposition1211 and originalCovered_proposition1211_for_normalized_family prove the full equality on the original connected nonlinear cover, constructing Table 6 and preserving the Weyl identification of the prescribed normalized family. The focused module and dependency check passed on 2026-11-21; both declarations and the three case results use only propext, Classical.choice and Quot.sound. All 100 tracked statements are verified. Full-project compilation is deferred by user instruction.

**Langlands.RealCoveringGroups.originalCovered_proposition1211**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalCoveredPetiteConstituents.lean).

```lean
theorem originalCovered_proposition1211
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (t : TauCeti.DynkinType)
    (hScope : t.IsSimplyLaced ∨ (∃ n : ℕ, t = .B (n + 2)) ∨ (∃ n : ℕ, t = .C (n + 1)))
    (hType :
      letI : LieAlgebra.IsSimple ℝ Lie[G] :=
        isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G
          (show IsGeometricallyAlmostSimple ℝ ℂ G from hG.isGeometricallyAlmostSimple) ϑ hϑ θ hθ hc
      letI : IsKilling ℝ Lie[G] := inferInstance
      ∃ (a₀ : LieSubalgebra ℝ Lie[G]) (ha₀ : a₀.IsCartanSubalgebra)
        (htri₀ : IsTriangularizable ℝ a₀ Lie[G])
        (hs₀ : ContMDiff (J G) (J G) ∞ θ) (hi₀ : ContMDiff (J G) (J G) ∞ θ.symm),
        letI := ha₀
        letI := htri₀
        (∀ x : a₀, mulAutDifferential θ hs₀ hi₀ (x : Lie[G]) = -(x : Lie[G])) ∧
          ∃ b₀ : (IsKilling.rootSystem a₀).Base, TauCeti.HasCartanType (IsKilling.rootSystem a₀) b₀ t) :
    OriginalCoveredPetiteConstituentEquality G θ C B₀
```

**Langlands.RealCoveringGroups.originalCovered_proposition1211_for_normalized_family**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalCoveredPetiteConstituents.lean).

```lean
theorem originalCovered_proposition1211_for_normalized_family
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    [IsKilling ℝ Lie[G]] {nA nK : ℕ}
    [ChartedSpace (Fin nA → ℝ) A] [LieGroup 𝓘(ℝ, Fin nA → ℝ) ∞ A]
    [ChartedSpace (Fin nK → ℝ) Kc] [LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ Kc] [CompactSpace Kc]
    {a : LieSubalgebra ℝ Lie[G]} [a.IsCartanSubalgebra]
    {hs : ContMDiff (J G) (J G) ∞ θ} {hi : ContMDiff (J G) (J G) ∞ θ.symm}
    {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]} {rot : a.root → ℝ → Kc}
    (hR : IsNormalizedRootFamily (IG := J G) (IK := 𝓘(ℝ, Fin nK → ℝ))
      (IA := 𝓘(ℝ, Fin nA → ℝ)) C B K M θ hs hi a φ rot)
    (t : TauCeti.DynkinType)
    (hScope : t.IsSimplyLaced ∨ (∃ n : ℕ, t = .B (n + 2)) ∨ (∃ n : ℕ, t = .C (n + 1))) :
    letI : IsTriangularizable ℝ a Lie[G] := hR.2.2.2.2.1
    let Q := IsKilling.rootSystem a
    let IK := 𝓘(ℝ, Fin nK → ℝ)
    ∀ (b₀ : Q.Base), TauCeti.HasCartanType Q b₀ t →
      ∃ (w : W ≃* Q.weylGroup) (v : a.root → ↥N),
        (∀ α, (v α : E) = (rot α (Real.pi / 2) : E)) ∧
        (∀ α, w (QuotientGroup.mk (v α)) = weylGroup.ofIdx Q α) ∧
        ∀ (b : Q.Base) (δ : FDRep ℂ Mc), (preimageCover C M).IsGenuine δ.ρ →
          IsPseudosphericalMType hR δ.ρ →
          ∃ (κ : Representation ℂ Kc δ)
            (hκ : IsSmoothFiniteRepresentation (I := IK) inferInstance κ)
            (hδ : κ.comp (coveredCartanInclusion hR) = δ.ρ),
            HasRepresentationLevelAtMost _ κ hκ (compactRootVectors hR) (1 / 2) ∧
              petiteWeylConstituents (IK := IK) Ac Kc (compactRootVectors hR) δ.ρ hδ =
                petiteIrreducibleWeylTypes Ac Kc Q b w
```

## Lemma 13.7 — Equality of the formal Weyl operators

Reference assessment. The complete ordered-product identity is verified for both prescribed associated Cartan maps, every Weyl representation, and every fixed reflection word. This includes the complexified Cartan transpose, equality of the ordinary domains, and the rational identity after scalar extension. Only standard Lean axioms occur.

**Langlands.RealCoveringGroups.associated_rational_weylWordOperator_eq**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedWeylOperators.lean).

```lean
theorem associated_rational_weylWordOperator_eq (P : RootPairing ι ℚ X Y)
    (b : Module.Basis κ ℚ Y)
    (σ : Representation ℂ P.weylGroup E)
    (word : List ι) :
    let σF := (Module.End.baseChangeHom ℂ
      (FractionRing (MvPolynomial κ ℂ)) E).toMonoidHom.comp σ
    weylWordOperator P σF (RootPairing.weylGroup.ofIdx P) (fun _ ↦ 2) word
        (genericCartanParameter b) =
      weylWordOperator P σF (RootPairing.weylGroup.ofIdx P) (fun _ ↦ 1) word
        ((genericCartanParameter b).comp (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap)
```

**Langlands.RealCoveringGroups.associatedDual_rational_weylWordOperator_eq**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedWeylOperators.lean).

```lean
theorem associatedDual_rational_weylWordOperator_eq (P : RootPairing ι ℚ X Y)
    [Fintype ι] [P.IsRootSystem] (long : ι) (b : Module.Basis κ ℚ Y)
    (σ : Representation ℂ P.weylGroup E)
    (word : List ι) :
    let σF := (Module.End.baseChangeHom ℂ
      (FractionRing (MvPolynomial κ ℂ)) E).toMonoidHom.comp σ
    weylWordOperator P σF (RootPairing.weylGroup.ofIdx P)
        (fun i ↦ 2 * relativeRootLength P long i) word (genericCartanParameter b) =
      weylWordOperator P.flip σF (RootPairing.weylGroup.ofIdx P) (fun _ ↦ 1) word
        ((genericCartanParameter b).comp (associatedDualScaling P long).toLinearMap)
```

**Langlands.RealCoveringGroups.associated_complex_weylWordOperator_eq**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedWeylOperators.lean).

```lean
theorem associated_complex_weylWordOperator_eq (P : RootPairing ι ℚ X Y)
    [Module ℂ E] (σ : Representation ℂ P.weylGroup E) (word : List ι)
    (ν : Module.Dual ℂ (ℂ ⊗[ℚ] Y)) :
    weylWordOperator P σ (RootPairing.weylGroup.ofIdx P) (fun _ ↦ 2) word
        ((ν.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℂ Y 1)) =
      weylWordOperator P σ (RootPairing.weylGroup.ofIdx P) (fun _ ↦ 1) word
        ((LinearMap.restrictScalars ℚ
          ((LinearEquiv.baseChange ℚ ℂ Y Y associatedScaling).dualMap ν)).comp
            (TensorProduct.mk ℚ ℂ Y 1))
```

**Langlands.RealCoveringGroups.associatedDual_complex_weylWordOperator_eq**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedWeylOperators.lean).

```lean
theorem associatedDual_complex_weylWordOperator_eq (P : RootPairing ι ℚ X Y)
    [Fintype ι] [P.IsRootSystem] (long : ι) [Module ℂ E]
    (σ : Representation ℂ P.weylGroup E) (word : List ι)
    (ν : Module.Dual ℂ (ℂ ⊗[ℚ] Y)) :
    weylWordOperator P σ (RootPairing.weylGroup.ofIdx P)
        (fun i ↦ 2 * relativeRootLength P long i) word
        ((ν.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℂ Y 1)) =
      weylWordOperator P.flip σ (RootPairing.weylGroup.ofIdx P) (fun _ ↦ 1) word
        ((LinearMap.restrictScalars ℚ
          ((LinearEquiv.baseChange ℚ ℂ X Y (associatedDualScaling P long)).dualMap ν)).comp
            (TensorProduct.mk ℚ ℂ X 1))
```

## Theorem 13.10 — The invariant Hermitian form on the distinguished quotient

Reference assessment. Theorem 13.10 is an accepted paper input, as explicitly requested by the owner. Its invariant-form criterion and the identification with the normalized long intertwiner are retained as explicit hypotheses in subsequent deductions. No proof of Theorem 13.10 is asserted; the separately verified foundations for invariant forms and radical quotients remain available.

The numbered declaration mapping assigns no complete witness to this entry.

## Definition 13.11 — Detection of unitarity

Reference assessment. The definitions of unitarity on a compact family, detection for a fixed inducing type, and spherical detection are formalized on the existing normalized principal series and distinguished quotient, for all complex inducing parameters. Positive rescaling and negative-vector statements are proved. The negative-eigenvalue comparison assumes Theorem 13.10 and the identification of restricted forms with the long-intertwiner matrices.

Explicit admissions recorded for this entry include `13.10`.

**Langlands.RealCoveringGroups.DetectsUnitarity**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PrincipalSeriesUnitarityDetection.lean).

```lean
def DetectsUnitarity (F : Set (FDRep ℂ K)) : Prop
```

**Langlands.RealCoveringGroups.DetectsSphericalUnitarity**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PrincipalSeriesUnitarityDetection.lean).

```lean
def DetectsSphericalUnitarity {M : Type*} [Group M]
    (m : B →* M) (F : Set (FDRep ℂ K)) : Prop
```

**Langlands.RealCoveringGroups.IsNormalizedHermitianForm**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CompactUnitarityDetection.lean).

```lean
def IsNormalizedHermitianForm (μ : Representation ℂ K U) (ρ : Representation ℂ K V)
    (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V) (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop
```

## Lemma 13.13 — The normalized rank-one scalars

Reference assessment. The original normalized joint rank-one integral, its Frobenius comparison for every multiplicity map, all three scalar families, the exact floor-indexed product, excluded-space vanishing, and meromorphic existence and uniqueness passed 27 focused source checks and 54 standard-axiom checks.

**Langlands.RealCoveringGroups.exists_original_rankOne_intertwiner_and_scalar_continuation**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalRankOneScalarFamily.lean).

```lean
theorem exists_original_rankOne_intertwiner_and_scalar_continuation
    {E EG EB EK G G₀ A M V D U : Type*}
    [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [Group G₀] [TopologicalSpace G₀] [T2Space G₀] [ChartedSpace EG G₀]
    [LieGroup 𝓘(ℝ, EG) ∞ G₀]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V] [CompleteSpace V]
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (B K : Subgroup G) [Finite (B.comap K.subtype)]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, E) ∞ B.subtype)
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, E) ∞ K.subtype)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EK) ∞ k)
    (q : G →* G₀) (hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EG) ∞ q)
    (e : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G₀)
    (he : ∀ X, e X = LieGroups.homLieDifferential (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, EG)) q X)
    (R : G₀ →* Dˣ) (hR : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, D) ∞ R) (hRi : Function.Injective R)
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G₀)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G₀))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G₀)]
    (ϑ : GroupLieAlgebra 𝓘(ℝ, EG) G₀ ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G₀)
    (ha : ∀ X : a, ϑ (X : GroupLieAlgebra 𝓘(ℝ, EG) G₀) =
      -(X : GroupLieAlgebra 𝓘(ℝ, EG) G₀))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G₀)
    (hφ : ∀ α, φ α ≠ 0) (hH : ∀ α, φ α sl2H ∈ a)
    (hE : ∀ α, φ α sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, EG) G₀) (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = ϑ (φ α X))
    (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      (q.comp B.subtype)).toLinearMap.range = a.toSubmodule ⊔
      (⨆ β : {β : a.root // 0 < β.1 H₀}, (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (m : B →* M) (hm : Continuous m) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M V) (μ : Representation ℂ K V)
    (hlogM : logA.comp (K.subtype.subgroupComap B) = 1)
    (hres : δ.comp (m.comp (K.subtype.subgroupComap B)) =
      μ.comp (B.comap K.subtype).subtype)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (c₀ : a ≃ₗ[ℝ] A)
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) B)
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (q.comp B.subtype) 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun y : B ↦ (logA y).toAdd) 1 Y =
        c₀ ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (q.comp B.subtype) 1 Y, hY⟩)
    (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α)
    (r : ℝ → K)
    (hr : IsNormalizedRootRotation (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK))
      (q.comp K.subtype) (φ α) r)
    (hpi : r Real.pi ∈ B.comap K.subtype)
    (hconj : ∀ x : B.comap K.subtype,
      (∀ t : ℝ, r t * (x : K) = (x : K) * r t) ∨
      (∀ t : ℝ, r t * (x : K) = (x : K) * r (-t)))
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) (inferInstance : Module.Finite ℂ V) μ)
    (h4 : r (4 * Real.pi) = 1)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance μ hμ
      (rootCompactGenerator (I := 𝓘(ℝ, EK)) r hr.2.1)).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (h2 : r (2 * Real.pi) = 1 ∨ ∀ v : V, μ (r (2 * Real.pi)) v = -v)
    (Φ : RealCoveringGroup.RealSL 2 →* G₀)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) Φ 1 X = φ α (sl2TangentLieEquiv X))
    (ν : A →ₗ[ℝ] ℂ) {s : ℝ} (hs : 0 < s)
    (hν : ν (c₀ ⟨φ α sl2H, hH α⟩) = (s : ℂ)) :
    let roots := (Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)).image
      (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
    let Hα := c₀ ⟨φ α sl2H, hH α⟩
    let αA := (α.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap
    let η := ν - ν Hα • (Algebra.linearMap ℝ ℂ).comp αA
    let P := normalizedPrincipalSeries 𝓘(ℝ, E) B K m logA δ roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, E) B K m logA δ roots η
    let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m logA δ roots ν
    let dQ := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m logA δ roots η


    ∃ κ : ℝ, (κ = 0 ∨ κ = 1 / 2) ∧ centeredSineKernelMoment s κ ≠ 0 ∧
      ∃ T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation,
        (∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
          (centeredSineKernelMoment s κ)⁻¹ • μ (r (-(Real.pi / 2)))
            (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
              f.val.val ((r t * u : K) : G))) ∧
        (∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) (f : P.toSubmodule),
          T (dP X f) = dQ X (T f)) ∧
        (∀ (f : P.toSubmodule) (g : Q.toSubmodule) (w : V),
          (∀ u : K, f.val.val (u : G) = μ u w) →
          (∀ u : K, g.val.val (u : G) = μ u w) → T f = g) ∧
        ∀ (τ : Representation ℂ K U) (κ' : ℝ), κ' = κ ∨ κ' = -κ → ∀ n : ℕ,
          let S := absoluteRotationWeightSubrepresentation
            (B.comap K.subtype) τ r hconj (κ' + 2 * (n : ℝ))
          let H := Representation.IntertwiningMap S.toRepresentation
            (μ.comp (B.comap K.subtype).subtype)
          ∃ R : ℂ → Module.End ℂ H,
            (∀ (φ : H) (v : S.toSubmodule),
              MeromorphicOn (fun z ↦ (R z φ) v) Set.univ) ∧
            (∀ (t : ℝ), 0 < t → ∀ (φ : H) (v : S.toSubmodule),
              (R (t : ℂ) φ) v =
                (centeredSineKernelMoment t κ')⁻¹ • μ (r (-(Real.pi / 2)))
                  (∫ x in (0 : ℝ)..Real.pi, ((Real.sin x ^ (t - 1) : ℝ) : ℂ) •
                    φ ⟨τ (r x) v, rotation_apply_mem_absoluteRotationWeightSpace
                      τ r _ x v v.property⟩)) ∧
            (∀ z : ℂ, R z = rankOneScalarProduct ((1 + κ' : ℝ) : ℂ) z n • 1) ∧
            ∀ (φ : H)
              (Φ : Representation.IntertwiningMap
                (τ.comp (B.comap K.subtype).subtype)
                (μ.comp (B.comap K.subtype).subtype))
              (F : Representation.IntertwiningMap τ P.toRepresentation),
              (∀ u : S.toSubmodule, Φ u = φ u) →
              (∀ u : U, Φ u = (F u).val.val (1 : G)) →
              ∀ v : S.toSubmodule,
                ((T.comp F) v).val.val (1 : G) = (R (s : ℂ) φ) v
```

**Langlands.RealCoveringGroups.isNormalizedRankOneMultiplicityFamily_of_original_integrals**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalStandardRankOneFamily.lean).

```lean
theorem isNormalizedRankOneMultiplicityFamily_of_original_integrals
    {E H G A M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (IG : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup IG ∞ G]
    [AddCommGroup A] [Module ℝ A] [Group M]
    [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W] [CompleteSpace W]
    (B K : Subgroup G) (m : B →* M) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M W) (roots : Finset (A →ₗ[ℝ] ℝ))
    (ν η : ℝ → A →ₗ[ℝ] ℂ) (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W)
    (r : ℝ → K) (κ : ℝ) :
    let P := fun s ↦ normalizedPrincipalSeries IG B K m logA δ roots (ν s)
    let Q := fun s ↦ normalizedPrincipalSeries IG B K m logA δ roots (η s)
    let Mμ := Representation.IntertwiningMap
      (μ.comp (B.comap K.subtype).subtype) (μ₀.comp (B.comap K.subtype).subtype)
    ∀ (T : ∀ s : ℝ, 0 < s →
        Representation.IntertwiningMap (P s).toRepresentation (Q s).toRepresentation),
      (∀ (s : ℝ) (hs : 0 < s) (f : (P s).toSubmodule) (u : K),
        (T s hs f).val.val (u : G) =
          (centeredSineKernelMoment s κ)⁻¹ • μ₀ (r (-(Real.pi / 2)))
            (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
              f.val.val ((r t * u : K) : G))) →
      ∀ (S : ℂ → Module.End ℂ Mμ),
        (∀ (φ : Mμ) (v : V), MeromorphicOn (fun z ↦ (S z φ) v) univ) →
        (∀ (s : ℝ) (hs : 0 < s) (φ : Mμ),
          ∃ F : Representation.IntertwiningMap μ (P s).toRepresentation,
            (∀ v : V, φ v = (F v).val.val (1 : G)) ∧
            ∀ v : V, (S (s : ℂ) φ) v = (((T s hs).comp F) v).val.val (1 : G)) →
        IsNormalizedRankOneMultiplicityFamily (B.comap K.subtype) r μ μ₀ κ S
```

**Langlands.RealCoveringGroups.normalizedRankOneFamily_absoluteWeight_ordinary_formula**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/StandardRankOneMultiplicityFamily.lean).

```lean
theorem normalizedRankOneFamily_absoluteWeight_ordinary_formula
    (C : Subgroup K) (r : ℝ → K) (hπ : r Real.pi ∈ C)
    (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W) {κ : ℝ}
    (hκ : κ = 0 ∨ κ = 1 / 2 ∨ κ = -(1 / 2))
    (hweights : ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
      (∀ t : ℝ, μ₀ (r t) w₁ =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
      ∀ t : ℝ, μ₀ (r t) w₂ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • w₂)
    (S : ℂ → Module.End ℂ
      (Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype)))
    (hS : IsNormalizedRankOneMultiplicityFamily C r μ μ₀ κ S) (n : ℕ)
    (φ : Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype))
    (v : V) (hv : v ∈ absoluteRotationWeightSpace μ r (κ + 2 * (n : ℝ))) (z : ℂ)
    (hcont : ContinuousAt (fun w ↦ (S w φ) v) z)
    (hden : ∀ j ∈ Finset.range n, ((1 + κ : ℝ) : ℂ) + 2 * (j : ℂ) + z ≠ 0) :
    (S z φ) v = rankOneScalarProduct ((1 + κ : ℝ) : ℂ) z n • φ v
```

## Proposition 13.18 — Simple intertwiners on petite types

Reference assessment. The actual petite compact multiplicity space has the normalized simple Weyl factor as a meromorphic identity, with all three eigenvalue formulas at ordinary parameters. The contributing-weight and quarter-rotation comparisons and the metaplectic kernel alternative are proved. Four focused source checks, the complete proof, and eleven standard-axiom checks passed.

**Langlands.RealCoveringGroups.original_petite_simple_intertwiner**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalPetiteSimpleIntertwiner.lean).

```lean
theorem original_petite_simple_intertwiner
    {G G₀ E H EK HK V W : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IE : ModelWithCorners ℝ E H} [ChartedSpace H G]
    [Group G₀] (C : RealCoveringGroup.AlgebraicDoubleCover G₀ G)
    (A : Subgroup G) (K₀ : Subgroup G₀)
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK (C.preimage K₀)]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [CompleteSpace W]
    (μ : Representation ℂ (C.preimage K₀) V)
    (μ₀ : Representation ℂ (C.preimage K₀) W)
    (hV : Module.Finite ℂ V) (hμ : IsSmoothFiniteRepresentation (I := IK) hV μ)
    (hW : Module.Finite ℂ W) (hμ₀ : IsSmoothFiniteRepresentation (I := IK) hW μ₀)
    (hgen : (preimageCover C K₀).IsGenuine μ₀)
    (F : (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* G)
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IE ∞ F)
    (f : RealCoveringGroup.RealSL 2 →* G₀)
    (hd : C.proj.comp F = f.comp sl2DoubleCover.proj)
    (r : ℝ → C.preimage K₀) (hr : ContMDiff 𝓘(ℝ, ℝ) IK ∞ r)
    (h0 : r 0 = 1) (hadd : ∀ s t, r (s + t) = r s * r t)
    (hlift : ∀ t : ℝ, (r t : G) =
      F (sl2RotationLift sl2DoubleCover sl2DoubleCover_isCoveringMap t))
    (hπ : (r Real.pi : G) ∈ A)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := IK) r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlevel₀ : ∀ z, (imaginaryFiniteRepresentationDifferential hW μ₀ hμ₀
      (rootCompactGenerator (I := IK) r h0)).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (n : ↥(C.preimage K₀ ⊓ Subgroup.normalizer A))
    (hn : Subgroup.inclusion
      (inf_le_left : C.preimage K₀ ⊓ Subgroup.normalizer A ≤ C.preimage K₀) n =
        r (Real.pi / 2)) :
    let metaplectic := IsMetaplecticRankOneMap
      (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover F
    let κ : ℝ := if metaplectic then 1 / 2 else 0
    let τ : ℂ := if metaplectic then 2 else 1
    let i := Subgroup.inclusion (inf_le_right : A ⊓ C.preimage K₀ ≤ C.preimage K₀)
    let M := CompactMultiplicity A (C.preimage K₀) (μ₀.comp i) μ
    let Q := compactMultiplicityRepresentation (μ := μ) (μ₀ := μ₀) rfl
      (QuotientGroup.mk n)
    ∀ S : ℂ → Module.End ℂ M,
      (∀ φ v, MeromorphicOn (fun z ↦ (S z φ) v) univ) →
      (∀ (s : ℝ), 0 < s → ∀ φ v, (S (s : ℂ) φ) v =
        rankOneMultiplicityIntegral r μ μ₀ κ s φ.toLinearMap v) →
      (∀ (φ : M) (v : V) (z : ℂ),
        (fun w ↦ (S w φ) v) =ᶠ[𝓝[≠] z]
          (fun w ↦ (normalizedWeylFactor Q (τ * w) φ) v)) ∧
      (∀ z : ℂ, 1 + τ * z ≠ 0 →
        (∀ φ v, ContinuousAt (fun w ↦ (S w φ) v) z) →
        S z = normalizedWeylFactor Q (τ * z))
```

**Langlands.RealCoveringGroups.associated_compact_petite_simple_intertwiner_ordinary**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedPetiteSimpleFactors.lean).

```lean
theorem associated_compact_petite_simple_intertwiner_ordinary
    (hV : Module.Finite ℂ V) (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hW : Module.Finite ℂ W) (hμ₀ : IsSmoothFiniteRepresentation (I := I) hW μ₀)
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t) (h4 : r (4 * Real.pi) = 1)
    (hπ : (r Real.pi : G) ∈ A)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlevel₀ : ∀ z, (imaginaryFiniteRepresentationDifferential hW μ₀ hμ₀
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (κ : ℝ)
    (hTwo : (κ = 0 ∧ r (2 * Real.pi) = 1) ∨
      (κ = 1 / 2 ∧ ∀ w : W, μ₀ (r (2 * Real.pi)) w = -w))
    (n : ↥(K ⊓ Subgroup.normalizer A)) (hn : iN n = r (Real.pi / 2))
    (S : ℂ → Module.End ℂ M)
    (hmer : ∀ φ v, MeromorphicOn (fun z ↦ (S z φ) v) univ)
    (hreal : ∀ (s : ℝ), 0 < s → ∀ φ v, (S (s : ℂ) φ) v =
      rankOneMultiplicityIntegral r μ μ₀ κ s φ.toLinearMap v)
 :
    ∀ s : ℝ, 0 ≤ s → ∀ φ v,
      toMeromorphicNFAt (fun z ↦ (S z φ) v)
        (((1 - κ) * s : ℝ) : ℂ) (((1 - κ) * s : ℝ) : ℂ) =
      (normalizedWeylFactor
        (compactMultiplicityRepresentation (μ := μ) (μ₀ := μ₀) rfl
          (QuotientGroup.mk n)) (s : ℂ) φ) v
```

**Langlands.RealCoveringGroups.associated_compact_petite_simple_intertwiner_ordinary_of_extension**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AssociatedPetiteSimpleFactors.lean).

```lean
theorem associated_compact_petite_simple_intertwiner_ordinary_of_extension
    (hV : Module.Finite ℂ V) (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hW : Module.Finite ℂ W) (hμ₀ : IsSmoothFiniteRepresentation (I := I) hW μ₀)
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t) (h4 : r (4 * Real.pi) = 1)
    (hπ : (r Real.pi : G) ∈ A)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlevel₀ : ∀ z, (imaginaryFiniteRepresentationDifferential hW μ₀ hμ₀
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (κ : ℝ)
    (hTwo : (κ = 0 ∧ r (2 * Real.pi) = 1) ∨
      (κ = 1 / 2 ∧ ∀ w : W, μ₀ (r (2 * Real.pi)) w = -w))
    (n : ↥(K ⊓ Subgroup.normalizer A)) (hn : iN n = r (Real.pi / 2))
    (δ : Representation ℂ ↥(A ⊓ K) W)
    (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)) = δ)
    (S : ℂ → Module.End ℂ (CompactMultiplicity A K δ μ))
    (hmer : ∀ φ v, MeromorphicOn (fun z ↦ (S z φ) v) univ)
    (hreal : ∀ (s : ℝ), 0 < s → ∀ φ v, (S (s : ℂ) φ) v =
      rankOneMultiplicityIntegral r μ μ₀ κ s φ.toLinearMap v)
 :
    ∀ s : ℝ, 0 ≤ s → ∀ φ v,
      toMeromorphicNFAt (fun z ↦ (S z φ) v)
        (((1 - κ) * s : ℝ) : ℂ) (((1 - κ) * s : ℝ) : ℂ) =
      (normalizedWeylFactor
        (compactMultiplicityRepresentation (μ := μ) (μ₀ := μ₀) hδ
          (QuotientGroup.mk n)) (s : ℂ) φ) v
```

## Corollary 13.19 — Intertwiners on petite multiplicity spaces

Reference assessment. The linear and genuine-cover formulas are proved assuming factorization (13.12), including transformed parameters, meromorphic equality, and all common ordinary values.

Explicit admissions recorded for this entry include `13.12`.

**Langlands.RealCoveringGroups.original_petite_intertwiner_product**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PetiteIntertwinerProducts.lean).

```lean
theorem original_petite_intertwiner_product
    {G G₀ E H EK HK V W : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IE : ModelWithCorners ℝ E H} [ChartedSpace H G]
    [Group G₀] (C : RealCoveringGroup.AlgebraicDoubleCover G₀ G)
    (A : Subgroup G) (K₀ : Subgroup G₀)
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK (C.preimage K₀)]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [CompleteSpace W]
    (P : RootPairing ι ℚ X Y)
    (μ : Representation ℂ (C.preimage K₀) V)
    (μ₀ : Representation ℂ (C.preimage K₀) W)
    (hV : Module.Finite ℂ V) (hμ : IsSmoothFiniteRepresentation (I := IK) hV μ)
    (hW : Module.Finite ℂ W) (hμ₀ : IsSmoothFiniteRepresentation (I := IK) hW μ₀)
    (hgen : (preimageCover C K₀).IsGenuine μ₀)
    (F : ι → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* G)
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IE ∞ (F i))
    (f : ι → RealCoveringGroup.RealSL 2 →* G₀)
    (hd : ∀ i, C.proj.comp (F i) = (f i).comp sl2DoubleCover.proj)
    (r : ι → ℝ → C.preimage K₀) (hr : ∀ i, ContMDiff 𝓘(ℝ, ℝ) IK ∞ (r i))
    (h0 : ∀ i, r i 0 = 1) (hadd : ∀ i s t, r i (s + t) = r i s * r i t)
    (hlift : ∀ i t, (r i t : G) =
      F i (sl2RotationLift sl2DoubleCover sl2DoubleCover_isCoveringMap t))
    (hπ : ∀ i, (r i Real.pi : G) ∈ A)
    (hlevel : ∀ i z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := IK) (r i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlevel₀ : ∀ i z, (imaginaryFiniteRepresentationDifferential hW μ₀ hμ₀
      (rootCompactGenerator (I := IK) (r i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (n : ι → ↥(C.preimage K₀ ⊓ Subgroup.normalizer A))
    (hn : ∀ i, Subgroup.inclusion
      (inf_le_left : C.preimage K₀ ⊓ Subgroup.normalizer A ≤ C.preimage K₀) (n i) =
        r i (Real.pi / 2)) :
    let metaplectic (i : ι) := IsMetaplecticRankOneMap
      (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F i)
    let κ (i : ι) : ℝ := if metaplectic i then 1 / 2 else 0
    let τ (i : ι) : ℚ := if metaplectic i then 2 else 1
    let j := Subgroup.inclusion (inf_le_right : A ⊓ C.preimage K₀ ≤ C.preimage K₀)
    let M := CompactMultiplicity A (C.preimage K₀) (μ₀.comp j) μ
    let σ := compactMultiplicityRepresentation (μ := μ) (μ₀ := μ₀) rfl
    ∀ S : ι → ℂ → Module.End ℂ M,
      (∀ i φ v, MeromorphicOn (fun z ↦ (S i z φ) v) univ) →
      (∀ i (s : ℝ), 0 < s → ∀ φ v, (S i (s : ℂ) φ) v =
        rankOneMultiplicityIntegral (r i) μ μ₀ (κ i) s φ.toLinearMap v) →
      (∀ i z, 1 + (τ i : ℂ) * z ≠ 0 →
        ∀ φ v, ContinuousAt (fun t ↦ (S i t φ) v) z) →
      ∀ (word : List ι) (T : (Y →ₗ[ℚ] ℂ) → Module.End ℂ M),
        (∀ ν, WeylWordRegular P τ word ν →
          T ν = intertwinerWordOperator P S word ν) →
        ∀ ν, WeylWordRegular P τ word ν →
          T ν = weylWordOperator P σ (fun i ↦ QuotientGroup.mk (n i)) τ word ν
```

**Langlands.RealCoveringGroups.compact_petite_intertwiner_product**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PetiteIntertwinerProducts.lean).

```lean
theorem compact_petite_intertwiner_product
    (P : RootPairing ι ℚ X Y)
    (hV : Module.Finite ℂ V) (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hW : Module.Finite ℂ W) (hμ₀ : IsSmoothFiniteRepresentation (I := I) hW μ₀)
    (r : ι → ℝ → K) (hr : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (r i))
    (h0 : ∀ i, r i 0 = 1) (hadd : ∀ i s t, r i (s + t) = r i s * r i t)
    (h4 : ∀ i, r i (4 * Real.pi) = 1) (hπ : ∀ i, (r i Real.pi : G) ∈ A)
    (hlevel : ∀ i z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := I) (r i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlevel₀ : ∀ i z, (imaginaryFiniteRepresentationDifferential hW μ₀ hμ₀
      (rootCompactGenerator (I := I) (r i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (κ : ι → ℝ) (τ : ι → ℚ)
    (hscale : ∀ (i : ι) (z : ℂ), z / ((1 - κ i : ℝ) : ℂ) = (τ i : ℂ) * z)
    (hTwo : ∀ i, (κ i = 0 ∧ r i (2 * Real.pi) = 1) ∨
      (κ i = 1 / 2 ∧ ∀ w : W, μ₀ (r i (2 * Real.pi)) w = -w))
    (n : ι → ↥(K ⊓ Subgroup.normalizer A))
    (hn : ∀ i, iN (n i) = r i (Real.pi / 2))
    (S : ι → ℂ → Module.End ℂ M)
    (hmer : ∀ i φ v, MeromorphicOn (fun z ↦ (S i z φ) v) univ)
    (hreal : ∀ i (s : ℝ), 0 < s → ∀ φ v, (S i (s : ℂ) φ) v =
      rankOneMultiplicityIntegral (r i) μ μ₀ (κ i) s φ.toLinearMap v)
    (hcont : ∀ i z, 1 + (τ i : ℂ) * z ≠ 0 →
      ∀ φ v, ContinuousAt (fun t ↦ (S i t φ) v) z)
    (word : List ι) (T : (Y →ₗ[ℚ] ℂ) → Module.End ℂ M)
    (hfactor : ∀ ν, WeylWordRegular P τ word ν →
      T ν = intertwinerWordOperator P S word ν) :
    ∀ ν, WeylWordRegular P τ word ν →
      T ν = weylWordOperator P
        (compactMultiplicityRepresentation (μ := μ) (μ₀ := μ₀) rfl)
        (fun i ↦ QuotientGroup.mk (n i)) τ word ν
```

**Langlands.RealCoveringGroups.linear_petite_intertwiner_product**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PetiteIntertwinerProducts.lean).

```lean
theorem linear_petite_intertwiner_product
    (P : RootPairing ι ℚ X Y)
    (hV : Module.Finite ℂ V) (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hW : Module.Finite ℂ W) (hμ₀ : IsSmoothFiniteRepresentation (I := I) hW μ₀)
    (r : ι → ℝ → K) (hr : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (r i))
    (h0 : ∀ i, r i 0 = 1) (hadd : ∀ i s t, r i (s + t) = r i s * r i t)
    (h2 : ∀ i, r i (2 * Real.pi) = 1) (hπ : ∀ i, (r i Real.pi : G) ∈ A)
    (hlevel : ∀ i z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := I) (r i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlevel₀ : ∀ i z, (imaginaryFiniteRepresentationDifferential hW μ₀ hμ₀
      (rootCompactGenerator (I := I) (r i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (n : ι → ↥(K ⊓ Subgroup.normalizer A))
    (hn : ∀ i, iN (n i) = r i (Real.pi / 2))
    (S : ι → ℂ → Module.End ℂ M)
    (hmer : ∀ i φ v, MeromorphicOn (fun z ↦ (S i z φ) v) univ)
    (hreal : ∀ i (s : ℝ), 0 < s → ∀ φ v, (S i (s : ℂ) φ) v =
      rankOneMultiplicityIntegral (r i) μ μ₀ 0 s φ.toLinearMap v)
    (hcont : ∀ i z, 1 + z ≠ 0 → ∀ φ v, ContinuousAt (fun t ↦ (S i t φ) v) z)
    (word : List ι) (T : (Y →ₗ[ℚ] ℂ) → Module.End ℂ M)
    (hfactor : ∀ ν, WeylWordRegular P (fun _ ↦ 1) word ν →
      T ν = intertwinerWordOperator P S word ν) :
    ∀ ν, WeylWordRegular P (fun _ ↦ 1) word ν →
      T ν = weylWordOperator P
        (compactMultiplicityRepresentation (μ := μ) (μ₀ := μ₀) rfl)
        (fun i ↦ QuotientGroup.mk (n i)) (fun _ ↦ 1) word ν
```

## Proposition 13.21 — Transfer of positivity on petite types

Reference assessment. Positivity transfer on the original compact multiplicity spaces is proved using Theorem 13.10 and factorization (13.12), including differing multiplicities, zero eigenvalues, and common removable ordinary values.

Explicit admissions recorded for this entry include `13.10`, `13.12`.

**Langlands.RealCoveringGroups.original_petite_positivity_transfer**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalPetitePositivityTransfer.lean).

```lean
theorem original_petite_positivity_transfer [Finite W]
    (P : RootPairing ι ℚ X Y) (Q : RootPairing ι ℚ U V)
    (hF₀ : Module.Finite ℂ F₀)
    (hμ₀ : IsSmoothFiniteRepresentation (I := I) hF₀ μ₀)
    (hF₀' : Module.Finite ℂ F₀')
    (hμ₀' : IsSmoothFiniteRepresentation (I := I') hF₀' μ₀')
    (r : ι → ℝ → K) (hr : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (r i))
    (h0 : ∀ i, r i 0 = 1) (hadd : ∀ i s t, r i (s + t) = r i s * r i t)
    (h4 : ∀ i, r i (4 * Real.pi) = 1) (hπ : ∀ i, (r i Real.pi : G) ∈ A)
    (hlevel₀ : ∀ i z, (imaginaryFiniteRepresentationDifferential hF₀ μ₀ hμ₀
      (rootCompactGenerator (I := I) (r i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (κ : ι → ℝ) (τ : ι → ℚ)
    (hscale : ∀ (i : ι) (z : ℂ), z / ((1 - κ i : ℝ) : ℂ) = (τ i : ℂ) * z)
    (hTwo : ∀ i, (κ i = 0 ∧ r i (2 * Real.pi) = 1) ∨
      (κ i = 1 / 2 ∧ ∀ w : F₀, μ₀ (r i (2 * Real.pi)) w = -w))
    (n : ι → ↥(K ⊓ Subgroup.normalizer A))
    (hn : ∀ i, iN (n i) = r i (Real.pi / 2))
    (r' : ι → ℝ → K') (hr' : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I' ∞ (r' i))
    (h0' : ∀ i, r' i 0 = 1) (hadd' : ∀ i s t, r' i (s + t) = r' i s * r' i t)
    (h2' : ∀ i, r' i (2 * Real.pi) = 1) (hπ' : ∀ i, (r' i Real.pi : G') ∈ A')
    (hlevel₀' : ∀ i z, (imaginaryFiniteRepresentationDifferential hF₀' μ₀' hμ₀'
      (rootCompactGenerator (I := I') (r' i) (h0' i))).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (n' : ι → ↥(K' ⊓ Subgroup.normalizer A'))
    (hn' : ∀ i, iN' (n' i) = r' i (Real.pi / 2))
    (hC : ∀ μ, μ ∈ C ↔ ∃ hs hi, compactTypeMk μ hs hi ∈ petiteCompactTypes A K
      (fun i ↦ rootCompactGenerator (I := I) (r i) (h0 i)) (μ₀.comp iM))
    (hC' : ∀ μ, μ ∈ C' ↔ ∃ hs hi, compactTypeMk μ hs hi ∈ petiteCompactTypes A' K'
      (fun i ↦ rootCompactGenerator (I := I') (r' i) (h0' i)) (μ₀'.comp iM'))
    (q : W ≃* W') (hlabels : ∀ i, q (QuotientGroup.mk (n i)) = QuotientGroup.mk (n' i))
    (hSigma : (weylTypeEquivOfMulEquiv q) '' petiteWeylConstituents A' K'
      (fun i ↦ rootCompactGenerator (I := I') (r' i) (h0' i)) (μ₀'.comp iM') rfl =
        petiteWeylConstituents A K
          (fun i ↦ rootCompactGenerator (I := I) (r i) (h0 i)) (μ₀.comp iM) rfl)
    (D : V →ₗ[ℚ] Y) (hcoroot : ∀ i, D (Q.coroot i) = τ i • P.coroot i)
    (hreflection : ∀ i y, D (Q.coreflection i y) = P.coreflection i (D y))
    (S : ∀ μ : C, ι → ℂ → Module.End ℂ (M μ))
    (S' : ∀ μ : C', ι → ℂ → Module.End ℂ (M' μ))
    (hmer : ∀ μ i φ v, MeromorphicOn (fun z ↦ (S μ i z φ) v) univ)
    (hmer' : ∀ μ i φ v, MeromorphicOn (fun z ↦ (S' μ i z φ) v) univ)
    (hreal : ∀ μ i (s : ℝ), 0 < s → ∀ φ v, (S μ i (s : ℂ) φ) v =
      rankOneMultiplicityIntegral (r i) μ.val.ρ μ₀ (κ i) s φ.toLinearMap v)
    (hreal' : ∀ μ i (s : ℝ), 0 < s → ∀ φ v, (S' μ i (s : ℂ) φ) v =
      rankOneMultiplicityIntegral (r' i) μ.val.ρ μ₀' 0 s φ.toLinearMap v)
    (hcont : ∀ μ i z, 1 + (τ i : ℂ) * z ≠ 0 →
      ∀ φ v, ContinuousAt (fun t ↦ (S μ i t φ) v) z)
    (hcont' : ∀ μ i z, 1 + z ≠ 0 →
      ∀ φ v, ContinuousAt (fun t ↦ (S' μ i t φ) v) z)
    (word : List ι)
    (T : ∀ μ : C, (Y →ₗ[ℚ] ℂ) → Module.End ℂ (M μ))
    (T' : ∀ μ : C', (V →ₗ[ℚ] ℂ) → Module.End ℂ (M' μ))
    (hfactor : ∀ μ η, WeylWordRegular P τ word η →
      T μ η = intertwinerWordOperator P (S μ) word η)
    (hfactor' : ∀ μ η, WeylWordRegular Q (fun _ ↦ 1) word η →
      T' μ η = intertwinerWordOperator Q (S' μ) word η)
    (ν : Y →ₗ[ℚ] ℂ)
    (hc : ∀ μ x (l : M μ →ₗ[ℂ] ℂ),
      ContinuousAt (fun t : ℂ ↦ l (T μ (t • ν) x)) 1)
    (hc' : ∀ μ x (l : M' μ →ₗ[ℂ] ℂ),
      ContinuousAt (fun t : ℂ ↦ l (T' μ (t • (ν.comp D)) x)) 1)
    (c : ∀ μ : C, InnerProductSpace.Core ℂ (M μ))
    (c' : ∀ μ : C', InnerProductSpace.Core ℂ (M' μ))
    (π : Representation ℂ K J) (π' : Representation ℂ K' J')
    (b : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (b' : J' →ₗ⋆[ℂ] J' →ₗ[ℂ] ℂ)
    (h13_10 : (∀ μ x y, (c μ).inner (T μ ν x) y = (c μ).inner x (T μ ν y)) ∧
      (IsNonnegativeOnCompactFamily C π b ↔
        ∀ μ x, 0 ≤ ((c μ).inner x (T μ ν x)).re))
    (h13_10' : (∀ μ x y, (c' μ).inner (T' μ (ν.comp D) x) y =
        (c' μ).inner x (T' μ (ν.comp D) y)) ∧
      (IsNonnegativeOnCompactFamily C' π' b' ↔
        ∀ μ x, 0 ≤ ((c' μ).inner x (T' μ (ν.comp D) x)).re)) :
    IsNonnegativeOnCompactFamily C π b ↔ IsNonnegativeOnCompactFamily C' π' b'
```

**Langlands.RealCoveringGroups.petite_positivity_transfer**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PetitePositivityTransfer.lean).

```lean
theorem petite_positivity_transfer
    {K K' J J' : Type*} [Group K] [Group K']
    [AddCommGroup J] [Module ℂ J] [AddCommGroup J'] [Module ℂ J']
    [Module ℝ J] [IsScalarTower ℝ ℂ J]
    [Module ℝ J'] [IsScalarTower ℝ ℂ J']
    (C : Set (FDRep ℂ K)) (C' : Set (FDRep ℂ K'))
    (π : Representation ℂ K J) (π' : Representation ℂ K' J')
    (b : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (b' : J' →ₗ⋆[ℂ] J' →ₗ[ℂ] ℂ)
    (E : C → Type) (E' : C' → Type)
    [∀ μ, AddCommGroup (E μ)] [∀ μ, Module ℂ (E μ)] [∀ μ, Module.Finite ℂ (E μ)]
    [∀ μ, AddCommGroup (E' μ)] [∀ μ, Module ℂ (E' μ)] [∀ μ, Module.Finite ℂ (E' μ)]
    (ρ : ∀ μ, Representation ℂ Γ (E μ)) (ρ' : ∀ μ, Representation ℂ Γ (E' μ))
    (c : ∀ μ, InnerProductSpace.Core ℂ (E μ))
    (c' : ∀ μ, InnerProductSpace.Core ℂ (E' μ))
    (T : ∀ μ, (Y →ₗ[ℚ] ℂ) → Module.End ℂ (E μ))
    (T' : ∀ μ, (V →ₗ[ℚ] ℂ) → Module.End ℂ (E' μ))
    (P : RootPairing ι ℚ X Y) (Q : RootPairing ι ℚ U V)
    (s : ι → Γ) (τ : ι → ℚ) (D : V →ₗ[ℚ] Y)
    (hcoroot : ∀ i, D (Q.coroot i) = τ i • P.coroot i)
    (hreflection : ∀ i y, D (Q.coreflection i y) = P.coreflection i (D y))
    (word : List ι) (ν : Y →ₗ[ℚ] ℂ)
    (h19 : ∀ μ η, WeylWordRegular P τ word η →
      T μ η = weylWordOperator P (ρ μ) s τ word η)
    (h19' : ∀ μ η, WeylWordRegular Q (fun _ ↦ 1) word η →
      T' μ η = weylWordOperator Q (ρ' μ) s (fun _ ↦ 1) word η)
    (hc : ∀ μ x (l : E μ →ₗ[ℂ] ℂ),
      ContinuousAt (fun t : ℂ ↦ l (T μ (t • ν) x)) 1)
    (hc' : ∀ μ x (l : E' μ →ₗ[ℂ] ℂ),
      ContinuousAt (fun t : ℂ ↦ l (T' μ (t • (ν.comp D)) x)) 1)
    (h10 : (∀ μ x y, (c μ).inner (T μ ν x) y = (c μ).inner x (T μ ν y)) ∧
      (IsNonnegativeOnCompactFamily C π b ↔
        ∀ μ x, 0 ≤ ((c μ).inner x (T μ ν x)).re))
    (h10' : (∀ μ x y, (c' μ).inner (T' μ (ν.comp D) x) y =
        (c' μ).inner x (T' μ (ν.comp D) y)) ∧
      (IsNonnegativeOnCompactFamily C' π' b' ↔
        ∀ μ x, 0 ≤ ((c' μ).inner x (T' μ (ν.comp D) x)).re))
    (hconst : ∀ (σ : FDRep ℂ Γ) (_ : IsIrreducible σ.ρ),
      (∃ μ, ∃ f : IntertwiningMap σ.ρ (ρ μ), Function.Injective f) ↔
      (∃ μ, ∃ f : IntertwiningMap σ.ρ (ρ' μ), Function.Injective f)) :
    IsNonnegativeOnCompactFamily C π b ↔ IsNonnegativeOnCompactFamily C' π' b'
```

## Corollary 13.22 — Both inclusions under detection

Reference assessment. Both real-parameter inclusions, equality under both detection hypotheses, and injectivity are proved. The statements of Theorem 13.10 and Proposition 13.21 remain explicit hypotheses.

Explicit admissions recorded for this entry include `13.10`.

**Langlands.RealCoveringGroups.corollary1322_real**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PrincipalSeriesPetiteInclusions.lean).

```lean
theorem corollary1322_real
    (hreal13_10 : ∀ ν : A →ₗ[ℝ] ℂ, (∀ x, (ν x).im = 0) →
    let X := (distinguishedJointRepresentation (K := K) (g := ℂ ⊗[ℝ] GroupLieAlgebra IG G) (U := U)
      (V := (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toSubmodule) (μ := μ) (ρ :=
      (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toRepresentation) (d :=
      (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν))) (hJ (ν)))
    let X' := (distinguishedJointRepresentation (K := K') (g := ℂ ⊗[ℝ] GroupLieAlgebra IG' G') (U :=
      ℂ) (V := (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
      ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)).toSubmodule) (μ := (Representation.trivial ℂ
      K' ℂ)) (ρ := (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ)
      roots' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)).toRepresentation) (d :=
      (normalizedPrincipalSeriesLieAction IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
      ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν))) (hJ' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp
      D.toLinearMap) ν)))
    let : Module ℝ X.V := Module.restrictScalars ℝ ℂ X.V
    let : IsScalarTower ℝ ℂ X.V := IsScalarTower.restrictScalars ℝ ℂ X.V
    let : Module ℝ X'.V := Module.restrictScalars ℝ ℂ X'.V
    let : IsScalarTower ℝ ℂ X'.V := IsScalarTower.restrictScalars ℝ ℂ X'.V
    (∃ b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ,
      IsNormalizedHermitianForm μ X.compactAction (realLieAction X.lieAction) b) ↔
      ∃ b' : X'.V →ₗ⋆[ℂ] X'.V →ₗ[ℂ] ℂ,
        IsNormalizedHermitianForm (Representation.trivial ℂ K' ℂ) X'.compactAction (realLieAction
          X'.lieAction) b')
    (hreal13_21 : ∀ ν : A →ₗ[ℝ] ℂ, (∀ x, (ν x).im = 0) →
    let X := (distinguishedJointRepresentation (K := K) (g := ℂ ⊗[ℝ] GroupLieAlgebra IG G) (U := U)
      (V := (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toSubmodule) (μ := μ) (ρ :=
      (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toRepresentation) (d :=
      (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν))) (hJ (ν)))
    let X' := (distinguishedJointRepresentation (K := K') (g := ℂ ⊗[ℝ] GroupLieAlgebra IG' G') (U :=
      ℂ) (V := (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
      ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)).toSubmodule) (μ := (Representation.trivial ℂ
      K' ℂ)) (ρ := (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ)
      roots' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)).toRepresentation) (d :=
      (normalizedPrincipalSeriesLieAction IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
      ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν))) (hJ' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp
      D.toLinearMap) ν)))
    let : Module ℝ X.V := Module.restrictScalars ℝ ℂ X.V
    let : IsScalarTower ℝ ℂ X.V := IsScalarTower.restrictScalars ℝ ℂ X.V
    let : Module ℝ X'.V := Module.restrictScalars ℝ ℂ X'.V
    let : IsScalarTower ℝ ℂ X'.V := IsScalarTower.restrictScalars ℝ ℂ X'.V
    ∀ (b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ) (b' : X'.V →ₗ⋆[ℂ] X'.V →ₗ[ℂ] ℂ),
      IsNormalizedHermitianForm μ X.compactAction (realLieAction X.lieAction) b →
      IsNormalizedHermitianForm (Representation.trivial ℂ K' ℂ) X'.compactAction (realLieAction
        X'.lieAction) b' →
      (IsNonnegativeOnCompactFamily C X.compactAction b ↔
        IsNonnegativeOnCompactFamily C' X'.compactAction b'))
    :
    (DetectsSphericalUnitarity IG' B' K' logA' roots' m' C' →
      (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) '' ((distinguishedComplementarySeries μ (fun ν ↦
        (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toRepresentation) (fun ν ↦
        (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν)))) ∩ {ν | ∀ x, (ν x).im = 0})
        ⊆
        (distinguishedComplementarySeries (Representation.trivial ℂ K' ℂ) (fun η ↦
          (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
          (η)).toRepresentation) (fun η ↦ (normalizedPrincipalSeriesLieAction IG' B' K' m' logA'
          (Representation.trivial ℂ M' ℂ) roots' (η)))) ∩ {η | ∀ x, (η x).im = 0}) ∧
    (DetectsUnitarity IG B K m logA δ roots μ C →
      (distinguishedComplementarySeries (Representation.trivial ℂ K' ℂ) (fun η ↦
        (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
        (η)).toRepresentation) (fun η ↦ (normalizedPrincipalSeriesLieAction IG' B' K' m' logA'
        (Representation.trivial ℂ M' ℂ) roots' (η)))) ∩ {η | ∀ x, (η x).im = 0} ⊆
        (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) '' ((distinguishedComplementarySeries μ (fun ν ↦
          (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toRepresentation) (fun ν ↦
          (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν)))) ∩ {ν | ∀ x, (ν x).im =
          0}))
```

**Langlands.RealCoveringGroups.corollary1322**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PrincipalSeriesPetiteInclusions.lean).

```lean
theorem corollary1322 :
    (DetectsSphericalUnitarity IG' B' K' logA' roots' m' C' →
      (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) '' ((distinguishedComplementarySeries μ (fun ν ↦
        (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toRepresentation) (fun ν ↦
        (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν)))) ∩ S) ⊆
        (distinguishedComplementarySeries (Representation.trivial ℂ K' ℂ) (fun η ↦
        (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
        (η)).toRepresentation) (fun η ↦ (normalizedPrincipalSeriesLieAction IG' B' K' m' logA'
        (Representation.trivial ℂ M' ℂ) roots' (η)))) ∩ S') ∧
    (DetectsUnitarity IG B K m logA δ roots μ C →
      (distinguishedComplementarySeries (Representation.trivial ℂ K' ℂ) (fun η ↦
        (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
        (η)).toRepresentation) (fun η ↦ (normalizedPrincipalSeriesLieAction IG' B' K' m' logA'
        (Representation.trivial ℂ M' ℂ) roots' (η)))) ∩ S' ⊆ (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp
        D.toLinearMap) '' ((distinguishedComplementarySeries μ (fun ν ↦ (normalizedPrincipalSeries
        IG B K m logA δ roots (ν)).toRepresentation) (fun ν ↦ (normalizedPrincipalSeriesLieAction IG
        B K m logA δ roots (ν)))) ∩ S))
```

## Theorem 13.23 — Spherical unitarity detection for classical groups

Reference assessment. Theorem 13.23 is the sole admitted spherical detection result for Lemmas 12.1, 12.4, 12.7, and 12.9, and is also used in Theorem 13.24. It is an explicit theorem hypothesis h13_23; no proof of the external theorem is asserted.

The numbered declaration mapping assigns no complete witness to this entry.

## Theorem 13.24 — Classical complementary series inclusion

Reference assessment. The real-parameter inclusion and injectivity are proved using the admitted Theorem 13.23 and the prerequisite statements retained in Corollary 13.22. The arbitrary complex-parameter assertion of Theorem 1.4 remains separate.

Explicit admissions recorded for this entry include `13.10`, `13.23`.

**Langlands.RealCoveringGroups.theorem1324**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalComplementaryInclusion.lean).

```lean
theorem theorem1324 :
    (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) '' ((distinguishedComplementarySeries μ (fun ν ↦
        (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toRepresentation) (fun ν ↦
        (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν)))) ∩ {ν | ∀ x, (ν x).im = 0})
        ⊆
        (distinguishedComplementarySeries (Representation.trivial ℂ K' ℂ) (fun η ↦
          (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
          (η)).toRepresentation) (fun η ↦ (normalizedPrincipalSeriesLieAction IG' B' K' m' logA'
          (Representation.trivial ℂ M' ℂ) roots' (η)))) ∩ {η | ∀ x, (η x).im = 0}
```

**Langlands.RealCoveringGroups.theorem1324_unitarizable**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalComplementaryInclusion.lean).

```lean
theorem theorem1324_unitarizable (ν : A →ₗ[ℝ] ℂ) (hνreal : ∀ x, (ν x).im = 0)
    (hν : IsUnitarizableDistinguishedConstituent
      (normalizedPrincipalSeries IG B K m logA δ roots ν).toRepresentation
      (normalizedPrincipalSeriesLieAction IG B K m logA δ roots ν) μ) :
    IsUnitarizableDistinguishedConstituent
      (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ)
        roots' (ν.comp D.toLinearMap)).toRepresentation
      (normalizedPrincipalSeriesLieAction IG' B' K' m' logA'
        (Representation.trivial ℂ M' ℂ) roots' (ν.comp D.toLinearMap))
      (Representation.trivial ℂ K' ℂ)
```

**Langlands.RealCoveringGroups.theorem1324_injOn**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ClassicalComplementaryInclusion.lean).

```lean
theorem theorem1324_injOn :
    Set.InjOn (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap)
      (distinguishedComplementarySeries μ
        (fun ν ↦ (normalizedPrincipalSeries IG B K m logA δ roots ν).toRepresentation)
        (fun ν ↦ normalizedPrincipalSeriesLieAction IG B K m logA δ roots ν) ∩
        {ν | ∀ x, (ν x).im = 0})
```

## Lemma 14.1 — Identification of the theta partner

Reference assessment. Lemma 14.1 is explicitly admitted by the owner for Theorem 14.2, including nonvanishing and the inverse identification on the distinguished families. Its proof and the oscillator construction are not formalized.

The numbered declaration mapping assigns no complete witness to this entry.

## Theorem 14.2 — Equality of the complementary series

Reference assessment. Both unitarity implications and the theta bijection are proved for all complex parameters on the supplied original orthogonal family and the chosen distinguished constituents of the normalized metaplectic principal series. Lemma 14.8 supplies h148 on these classes. Signed normalization then proves Fact 0(b), which the Lean proof invokes.

Explicit admissions recorded for this entry include `real-parameter-reduction`, `14.1`, `facts-0-2`, `ab-induction`, `li-results`, `joint-harmonics`, `przebinda`.

**Langlands.RealCoveringGroups.theorem142_original_unitarizable**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ThetaOriginalMetaplecticUnitarity.lean).

```lean
theorem theorem142_original_unitarizable (n : ℕ) (ν : Fin n → ℂ) :
    U (JO n ν) ↔ U (constituentClasses D hJ n ν)
```

**Langlands.RealCoveringGroups.theorem142_original**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ThetaOriginalMetaplecticUnitarity.lean).

```lean
theorem theorem142_original (n : ℕ)
    (theta : Set.range (JO n) → Set.range (constituentClasses D hJ n))
    (h14_1 : ∀ ν, (theta ⟨JO n ν, ⟨ν, rfl⟩⟩).val = constituentClasses D hJ n ν)
    (h14_1_inj : Function.Injective theta) :
    Set.BijOn theta {π | U π.val} {τ | U τ.val}
```

**Langlands.RealCoveringGroups.theorem142_unitarizable_of_metaplectic_bound**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ThetaMetaplecticUnitarity.lean).

```lean
theorem theorem142_unitarizable_of_metaplectic_bound (n : ℕ) (ν : Fin n → ℂ) :
    U (JO n ν) ↔ U (JM n ν)
```

## Lemma 14.6 — An orthogonal bound on real coordinates

Reference assessment. For a unitary spherical constituent of the full odd orthogonal group, (8.3) supplies the real factor in its prescribed paired Cartan coordinates. The general spherical FPP theorem bounds the adjacent differences by one and the last real coordinate by one half. This proves Lemma 14.6 and its weak endpoint for arbitrary nonreal remaining coordinates.

Explicit admissions recorded for this entry include `real-parameter-reduction`, `13.10`, `13.12`.

**Langlands.RealCoveringGroups.lemma146_original_orthogonal**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SphericalFPP/Lemma146Original.lean).

```lean
theorem lemma146_original_orthogonal
    (hbad : 1 / 2 < v (Fin.last r) ∨ ∃ i : Fin r, 1 < v i.castSucc - v i.succ) :
    ¬ SphericalPrincipalSeriesUnitarizable (F := E) B₀ K₀ m₀ log₀ roots₀ ν₀
```

**Langlands.RealCoveringGroups.h146**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SphericalFPP/Lemma146Original.lean).

```lean
theorem h146 (hunit : SphericalPrincipalSeriesUnitarizable (F := E) B₀ K₀ m₀ log₀ roots₀ ν₀) :
    v 0 ≤ (r + 1 + s : ℕ) - (1 / 2 : ℝ)
```

## Lemma 14.8 — A metaplectic bound on real coordinates

Reference assessment. The original genuine metaplectic principal-series deduction and its weak coordinate endpoint are proved from the Section 8 reduction, the full original form construction of Theorem 13.10, and factorization (13.12). The original Haar trace proves the required Hermitian symmetry. Proposition 13.18 and canonical ordinary values prove the associated-root simple factor, including zero. Both genuine signs and the prescribed complex-parameter real factor are retained.

Explicit admissions recorded for this entry include `real-parameter-reduction`, `13.10`, `13.12`.

**Langlands.RealCoveringGroups.lemma148_original_metaplectic**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/MetaplecticPrincipalSeriesBound.lean).

```lean
theorem lemma148_original_metaplectic
    (ν₀ : (Fin (r + 1 + s₀) → ℝ) →ₗ[ℝ] ℂ)
    (x : Fin (r + 1) → ℝ) (z : Fin s₀ → ℂ)
    (hcoordinates : ∀ i, ν₀ (Pi.single i 1) = Fin.append (fun j ↦ (x j : ℂ)) z i)
    (hz : ∀ i, (z i).im ≠ 0)
    (horder : ∀ i : Fin r, x i.succ ≤ x i.castSucc)
    (hnonneg : 0 ≤ x (Fin.last r))
    (h8 : (∀ i, ν₀ (Pi.single i 1) = Fin.append (fun j ↦ (x j : ℂ)) z i) →
      (∀ i, (z i).im ≠ 0) →
      IsUnitarizableDistinguishedConstituent
        (normalizedPrincipalSeries 𝓘(ℝ, F₀) (C₀.preimage B₀) (C₀.preimage K₀)
          m₀ log₀ δ₀ roots₀ ν₀).toRepresentation
        (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F₀) (C₀.preimage B₀) (C₀.preimage K₀)
          m₀ log₀ δ₀ roots₀ ν₀) μ₀ →
      ∃ ν : (Fin (r + 1) → ℝ) →ₗ[ℝ] ℂ, (∀ H, (ν H).im = 0) ∧
        (∀ i, eRoot.equivFun (Complex.reLm.comp ν) i = x i) ∧
        IsUnitarizableDistinguishedConstituent
          (normalizedPrincipalSeries 𝓘(ℝ, F₁) (C₁.preimage B₁) (C₁.preimage K₁)
            m₁ log₁ δ₁ roots₁ ν).toRepresentation
          (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F₁) (C₁.preimage B₁) (C₁.preimage K₁)
            m₁ log₁ δ₁ roots₁ ν) μ₀₁)
    (hbad : 1 / 2 < x (Fin.last r) ∨ ∃ i : Fin r, 1 < x i.castSucc - x i.succ) :
    ¬ IsUnitarizableDistinguishedConstituent
      (normalizedPrincipalSeries 𝓘(ℝ, F₀) (C₀.preimage B₀) (C₀.preimage K₀)
        m₀ log₀ δ₀ roots₀ ν₀).toRepresentation
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F₀) (C₀.preimage B₀) (C₀.preimage K₀)
        m₀ log₀ δ₀ roots₀ ν₀) μ₀
```

**Langlands.RealCoveringGroups.lemma148_original_first_real_coordinate_le**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/MetaplecticPrincipalSeriesBound.lean).

```lean
theorem lemma148_original_first_real_coordinate_le
    (ν₀ : (Fin (r + 1 + s₀) → ℝ) →ₗ[ℝ] ℂ)
    (x : Fin (r + 1) → ℝ) (z : Fin s₀ → ℂ)
    (hcoordinates : ∀ i, ν₀ (Pi.single i 1) = Fin.append (fun j ↦ (x j : ℂ)) z i)
    (hz : ∀ i, (z i).im ≠ 0)
    (horder : ∀ i : Fin r, x i.succ ≤ x i.castSucc)
    (hnonneg : 0 ≤ x (Fin.last r))
    (h8 : (∀ i, ν₀ (Pi.single i 1) = Fin.append (fun j ↦ (x j : ℂ)) z i) →
      (∀ i, (z i).im ≠ 0) →
      IsUnitarizableDistinguishedConstituent
        (normalizedPrincipalSeries 𝓘(ℝ, F₀) (C₀.preimage B₀) (C₀.preimage K₀)
          m₀ log₀ δ₀ roots₀ ν₀).toRepresentation
        (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F₀) (C₀.preimage B₀) (C₀.preimage K₀)
          m₀ log₀ δ₀ roots₀ ν₀) μ₀ →
      ∃ ν : (Fin (r + 1) → ℝ) →ₗ[ℝ] ℂ, (∀ H, (ν H).im = 0) ∧
        (∀ i, eRoot.equivFun (Complex.reLm.comp ν) i = x i) ∧
        IsUnitarizableDistinguishedConstituent
          (normalizedPrincipalSeries 𝓘(ℝ, F₁) (C₁.preimage B₁) (C₁.preimage K₁)
            m₁ log₁ δ₁ roots₁ ν).toRepresentation
          (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F₁) (C₁.preimage B₁) (C₁.preimage K₁)
            m₁ log₁ δ₁ roots₁ ν) μ₀₁)
    (hu₀ : IsUnitarizableDistinguishedConstituent
      (normalizedPrincipalSeries 𝓘(ℝ, F₀) (C₀.preimage B₀) (C₀.preimage K₀)
        m₀ log₀ δ₀ roots₀ ν₀).toRepresentation
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F₀) (C₀.preimage B₀) (C₀.preimage K₀)
        m₀ log₀ δ₀ roots₀ ν₀) μ₀) :
    x 0 ≤ (r + 1 : ℕ) - (1 / 2 : ℝ)
```

## Corollary 14.12 — Detection of metaplectic unitarity

Reference assessment. Original compact-family detection is proved from Proposition 13.21, admitted spherical detection 13.23, and the corrected theta deduction from the proved Lemma 14.8. The deduction retains the original normalized forms, compact isotypic subspaces and common comparison domain. The orthogonal bound of Lemma 14.6 is not required.

Explicit admissions recorded for this entry include `13.10`, `13.12`, `13.23`, `facts-0-2`, `ab-induction`, `li-results`, `joint-harmonics`, `przebinda`.

**Langlands.RealCoveringGroups.corollary1412**

The experimental declaration has the same qualified name. [Source module](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/MetaplecticUnitarityDetection.lean).

```lean
theorem corollary1412 :
    IsUnitarizable XM.compactAction (realLieAction XM.lieAction) ↔
      IsNonnegativeOnCompactFamily CM XM.compactAction BM
```
