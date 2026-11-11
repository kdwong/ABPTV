# Diagonal comparison and the original compact endpoint

Date: 2026-11-02.

The full goal `unitary_shimura.root_rotation_structure` remains staged and
has no Lean witness. This review concerns the proved conditional comparison
`unitary_shimura.rank_one_coroot_comparison` and the differential lemmas
used in its proof.

## Mathematical statements and their scope

Let \(G\) be the original real-point group of a real affine algebraic group,
with its regular-function topology and a prescribed compatible
finite-dimensional real Lie structure without boundary. Let
\(\lambda:\mathbb G_{m,\mathbb R}\to\mathbf G\) be an original algebraic
cocharacter. Let \(\varphi:\mathfrak{sl}_2(\mathbb R)\to\operatorname{Lie}(G)\)
be a Lie algebra homomorphism, and let \(\Phi:\mathrm{SL}_2(\mathbb R)\to G\)
be smooth with full actual differential \(\varphi\). The comparison proves
\[
d(\lambda_{\mathbb R})_1(1)=\varphi(H)
\quad\Longrightarrow\quad
\Phi\begin{pmatrix}x&0\\0&x^{-1}\end{pmatrix}=\lambda_{\mathbb R}(x)
\quad(x\in\mathbb R^\times).
\]
The conclusion includes every negative real parameter and \(x=-1\).
Neither algebraicity of \(\Phi\) nor a value at minus one is assumed.

If the original cocharacter factors through the original torus subgroup
scheme, whose point subgroup is the stated \(A=B\cap\theta(B)\), and
\(\varphi\) intertwines negative transpose with the actual Cartan
differential, then \(\Phi(-I)\in M=A\cap G^\theta\). The actual covering
rotation and every normalized compact curve have their prescribed
endpoints in the original covering preimage of \(M\). Membership in this
subgroup is a conclusion, not a hypothesis.

These are conditional assertions. They do not identify the original
algebraic coroot, prove its differential identity, identify the original
algebraic Cartan and roots with their Lie counterparts, or construct the
compatible subgroup Lie structures required by the full theorem.

## Relation to ABPTV

The diagonal comparison is the display immediately before (4.7), p. 711;
its evaluation at minus one is (4.7). The endpoint membership is stated in
(4.6), p. 711. The differential and faithful-representation arguments are
auxiliary justifications, without separate ABPTV theorem numbers.

## Proof and reuse

1. Smoothness of the original cocharacter follows from its continuity for
   the existing regular-function topology and automatic smoothness of
   continuous homomorphisms between finite-dimensional real Lie groups.
2. The positive diagonal derivative is computed through the original
   matrix inclusion and the existing tangent Lie algebra isomorphism.
   The usual real exponential, regarded as a real unit, has derivative
   one at zero. The actual manifold chain rule compares both curves.
3. Uniqueness of smooth one-parameter subgroups proves equality at every
   positive parameter.
4. A faithful algebraic representation is constructed from the original
   algebraic group. The represented value of \(\Phi(-I)\) is the proved
   imaginary diagonal exponential. The same formula for the actual
   algebraic cocharacter is supplied by
   `tori.cocharacter_neg_one_exponential`. The smooth representation
   chain rule identifies the exponents; faithfulness gives equality in
   the original group. Multiplication gives every negative parameter.
5. Literal factorization through the original subgroup-scheme inclusion
   gives torus membership. The existing Cartan-fixed rotation theorem
   gives fixed-subgroup membership. Their intersection is the existing
   `compactCartanIntersection`; the commuting covering diagram and the
   normalized-curve differential comparison give the covering endpoint.

All group schemes, point groups, topologies, cocharacters, tangent
brackets, matrix groups, subgroup images, covering preimages and normalized
curve predicates are the existing ones. No replacement definition or
additional axiom is introduced. Explicit tangent-carrier annotations use
Mathlib's existing model vector spaces.

## Lean evidence

The following source checks completed successfully:

- `CocharacterSmoothRealPoints.lean` and `RealUnitExponential.lean`;
- `Sl2DiagonalDifferential.lean` and `RepresentationCurveDifferential.lean`;
- `AffineCorootComparison.lean`;
- `AffineCorootEndpoint.lean`;
- the `AlgebraicGroups.Tori` and `RepresentationTheory.RealCoveringGroups`
  umbrella modules.

The axiom reports for both comparison theorems, all three endpoint
theorems, and the new differential and smoothness lemmas contain only
`propext`, `Classical.choice`, and `Quot.sound`. The complete signatures
were inspected: the cocharacter differential identity and original torus
point-subgroup identification remain explicit, and there is no endpoint
membership or faithful-representation hypothesis.

Local records are under `ABPTV/tmp/`:

- `affine-coroot-comparison-production.log`;
- `affine-coroot-comparison-verification.log`;
- `affine-coroot-endpoint-production-second.log`;
- `affine-coroot-endpoint-verification.log`;
- `coroot-differential-aux-verification.log`;
- `cocharacter-smooth-diagonal-verification.log`;
- `coroot-comparison-tori-umbrella.log`;
- `coroot-comparison-real-covering-umbrella.log`.

## Design review

The design ledger was amended before the comparison and endpoint work.
The comparison and its endpoint corollaries belong to one mathematical
node in `RepresentationTheory.RealCoveringGroups`. General cocharacter
smoothness and real-unit differential lemmas remain in
`AlgebraicGroups.Tori`; the source diagonal calculation belongs to the
existing special-linear tangent node. The arbitrary smooth-curve
representation differential belongs to the existing linear integration
node. Principal declaration markers and node witness lists agree.

The full root-rotation statement is retained without a Lean witness. Its
status is not inferred from the conditional comparison. The topic catalogue
and `START_HERE.md` now count 32 proved result entries and 17 formalized
definition entries in the primary real-covering-groups topic.

The design linter reports the same 15 inherited findings in untouched
files and no findings in the new modules. No commit or push was made.

The local blueprint verification found 345 statements and 960 dependency
edges in the full graph, and 98 statements and 298 edges in the ABPTV
topic graph, at this comparison checkpoint. Both graphs were acyclic.
The new comparison has dependency paths to the full root-rotation goal
and both principal ABPTV goals. Its local page returned HTTP 200 with
status proved; the full theorem page returned HTTP 200 with status
staged. The later derived-Cartan positive-form extension is recorded
separately.
