# The half-rotation and the diagonal exponential

The full root-rotation theorem remains staged. The new proved node is
`unitary_shimura.sl2_half_rotation_diagonal`, a prerequisite of that full
theorem. Its source is the diagonal coroot comparison preceding ABPTV
(4.7), and its evaluation at minus one, p. 711. The new lemma is a
representation-theoretic ingredient of that comparison, not a separately
numbered result of ABPTV.

## Assertions proved

For every finite-dimensional complex normed space V and every real Lie
algebra homomorphism from the original real matrix sl2 to End_C(V),

    exp(pi rho(J)) = exp(i pi rho(H)).

Here H is diag(1,-1), E and F are the original upper and lower matrix
units, and J = E - F. Both exponentials are the existing endomorphism
exponentials. The stronger three-endomorphism version assumes only
[e,f] = h, [h,e] = 2e and [h,f] = -2f. The zero representation and the
zero-dimensional space are included.

Put a = i(e+f)/2 and k = -i(e-f). Their commutators with a satisfy
[a,h] = k and [a,k] = -h. Differentiating the conjugate exponential gives
exp(ta) h exp(-ta) = cos(t)h + sin(t)k. Thus S = exp(pi a/2) intertwines
h with k. The existing Cartan eigenspace decomposition and its weight
shifts by two show that P = exp(i pi h) commutes with e and f, hence
with S. Existing exponential semiconjugacy now gives
S P = exp(i pi k) S = exp(pi(e-f)) S. Invertibility of S proves the
identity. No parity, irreducibility, diagonalizability or period is an
assumption of the principal theorem.

For every actual smooth rank-one map Phi with full differential phi,
and every actual smooth finite-dimensional complex representation R of
its original finite-dimensional Hausdorff boundaryless real Lie group,

    R(Phi(-I)) = exp(i pi dR_1(phi(H))).

The differential is the existing `smoothRepresentationLieHom`, with the
original units tangent equivalence and finite-dimensional endomorphism
conversion. The actual matrix rotation and the actual universal rotation
have the same generator, so one-parameter uniqueness compares their
images. The existing representation-exponential theorem at pi and the
new half-rotation lemma give the stated endpoint formula. No algebraicity
of Phi or faithful representation is required for this operator identity.

## Verification and alignment

`Sl2HalfRotationDiagonal.lean`, `RankOneHalfRotation.lean`, and the extended
RealCoveringGroups umbrella all check without errors or warnings. All
three principal declarations depend only on `propext`, `Classical.choice`
and `Quot.sound`. Their quantified statements were inspected. Neither a
spectral decomposition, parity condition, period nor algebraic rank-one
map occurs as a hidden hypothesis.

No new public mathematical definition, replacement carrier, group law,
Lie bracket, representation, `sorry`, `admit`, or axiom declaration was
introduced. Scalar restrictions used for differentiation and exponential
semiconjugacy are the canonical restrictions, local to the proof. The
source files satisfy the 100-character line convention and the module
size limit. Existing theorem signatures and docstrings are unchanged.

The knowledge check reports zero errors and twenty-two warnings: the
dirty-checkout warning and twenty-one inherited placeholder references.
The strict reverse check reports 676 matched declarations, 69 inherited
MD-only references, zero Lean-only references and zero cross-mismatches.
Design lint retains fifteen findings in unchanged inherited files, with
none in the new files.

The prepared local preview has 343 nodes and 941 edges in the full graph,
and 96 nodes and 279 edges in the ABPTV view. Both are acyclic. The new
node has dependency paths to the full root-rotation theorem and both main
ABPTV goals. Its local page returns HTTP 200 and displays proved. The full
root-rotation theorem still has status staged and no Lean witness.

The changes remain local. No full project build, commit or push was
performed for this change.

## Remaining comparison

The new formula identifies the represented half-rotation. It does not
identify the original algebraic coroot, deduce its actual differential,
or prove that its represented value at minus one equals this imaginary
diagonal exponential.

For an algebraic cocharacter, that further negative-value assertion can
be approached through its actual complex-valued points and the curve
t maps to lambda_C(exp(it)). Laurent regular functions provide the
required differentiability. This is a further proof obligation; no
such assertion is claimed as proved here. Combining it with the checked
half-rotation identity and a faithful representation would give the
negative-component comparison, once the original cocharacter and its
differential have been identified.

The algebraic deduction of the central-radical and ambient Cartan/root
hypotheses, the prescribed subgroup Lie structure and its compatibility,
the coroot identity for all nonzero real parameters, and endpoint membership
in the original M remain obligations of the full theorem.
