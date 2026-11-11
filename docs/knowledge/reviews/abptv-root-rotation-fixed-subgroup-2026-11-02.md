# Constructed rotations in the original fixed subgroup

The full root-rotation theorem remains staged. This change proves the
construction, membership, sign, period and representation assertions under
the explicit ambient Lie-Cartan and original subgroup-Lie hypotheses. It
does not deduce those hypotheses from the original algebraic group or
identify the algebraic coroot.

## Mathematical assertions

For a smooth rank-one homomorphism with its prescribed full differential,
the image of the original matrix rotation is the actual group exponential
of the normalized compact generator. Intertwining negative transpose with
the actual Cartan differential fixes that generator. Exponential naturality
therefore places the whole rotation in the original Cartan-fixed subgroup.
The actual projection equation places its covering lift in Ma's original
inverse-image subgroup.

For the original affine algebraic real-point group, assume central radical
of its actual tangent Lie algebra, the original ambient splitting Cartan,
and the stated positivity and negation conditions on the actual Cartan
differential. The normalized Lie homomorphism, its smooth integration,
the smooth covering lift and its actual rotation are constructed. The
derived Cartan and restricted root are constructed rather than supplied.
The rotation has the actual projected generator, its exponential formula,
the four-pi period, the two-pi kernel image and the endpoint-square and
metaplectic alternatives. The sign theorem gives equality or reversal of
normalized curves in the original total cover and inversion of endpoints.

For the original inverse image of the fixed subgroup, retain its prescribed
finite-dimensional boundaryless Lie structure with its inherited topology
and smooth original projection. The fixed-subgroup differential-range
theorem supplies the required generator range. Normalized one-parameter
existence constructs a smooth curve in that same subgroup. Uniqueness of
the original covering lift identifies this subgroup curve with the image
of the same constructed source rotation. Its exponential, periods, square
alternatives and sign uniqueness follow. No range equality, normalized
map, integrating map, lift, curve or period is an assumption.

The final corollary applies the proved periods to every smooth finite
complex representation of this original subgroup. The eigenvalues of the
actual imaginary representation differential at the constructed generator
are half-integral, and are integral in the nonmetaplectic case. The
representation is a representation of the original subgroup; it need not
extend to the total covering group.

These assertions follow ABPTV's normalization and integration following
(4.3), p. 710, the exponential and sign discussion following (4.6), p. 711,
the square and period discussion following (4.7), p. 711, and the spectral
paragraph preceding Remark 4.10, p. 712. They are not separately numbered
theorems of ABPTV.

## Verification and alignment

The three new modules and the extended RealCoveringGroups umbrella check
without errors or warnings:

- `CartanFixedRootRotations.lean`;
- `AffineCartanRootRotations.lean`;
- `AffineCompactRootRotations.lean`.

All eight principal declarations depend only on `propext`, `Classical.choice`
and `Quot.sound`. The quantified statements of the two original-group
constructions, the sign theorem and the spectral corollary were inspected.
The Lie hypotheses and prescribed subgroup structure remain explicit.
Neither a normalized root family, a derived Cartan, a restricted root, a
faithful representation, a curve nor a period is hidden among the inputs
to the existence theorems. No public mathematical definition, `sorry`,
`admit`, or axiom declaration was introduced.

The knowledge check reports zero errors and twenty-two warnings: the
dirty-checkout warning and twenty-one inherited placeholder references.
The strict reverse check reports 673 matched declarations, 69 inherited
MD-only references, zero Lean-only references and zero cross-mismatches.
Design lint retains fifteen findings in unchanged inherited files, with
none in the new modules. The changes preserve the original carriers,
group laws, topology, Lie brackets, Cartans, roots and covering projections.

The new proved node is linked into the full theorem's prerequisites. The
prepared local preview has 342 nodes and 935 edges in its full graph and
95 nodes and 273 edges in the ABPTV view. Both graphs are acyclic. The new
node has dependency paths to the full root-rotation theorem and both main
ABPTV goals. HTTP checks confirm its proved badge and the full theorem's
staged badge. The full theorem has no Lean witness.

These changes remain local. No full project build, commit or push was
performed for this change.

## Remaining assertions

The central-radical and ambient Cartan/root hypotheses must still be
deduced and identified from the original split reductive algebraic group
and its Borel--Cartan setting. The specified original subgroup Lie
structure and its compatibility have not been constructed here.

The algebraic coroot identity at every nonzero real parameter, including
negative parameters and minus one, remains unproved. Consequently the
prescribed endpoint has not been proved to belong to the original M or
its covering preimage. The new fixed-subgroup membership theorem proves
membership in K and its covering preimage, which is a separate assertion.
