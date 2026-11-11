# The algebraic cocharacter at minus one

The full root-rotation theorem remains staged. The new proved node is
`tori.cocharacter_neg_one_exponential`. Its source is the diagonal coroot
comparison preceding ABPTV (4.7), and its evaluation at minus one, p. 711.
This is an auxiliary algebraic assertion, not a separately numbered
theorem of ABPTV.

## Assertion and proof

Let lambda be any actual cocharacter from the existing real multiplicative
group scheme to the existing real general linear group scheme of rank n.
Let R_lambda be its standard complex linear action on C^n, and put
C_lambda(t) = R_lambda(exp(t)). Then C_lambda is differentiable and

    R_lambda(-1) = exp(i pi C_lambda'(0)).

The original scheme morphism constructs a homomorphism on complex-valued
points. Its group law is the original Langlands Yoneda group law. Pulling
back the original matrix coordinates gives one family of Laurent
polynomials for both real and complex point values. No complex
homomorphism or coordinate family is assumed.

For every real Laurent polynomial p, differentiation of p(exp(ct)) at
t = 0 gives c d_p, for one fixed d_p and every complex c. The proof is
Laurent induction: for a T^m the derivative is c a m, including negative
integer m; addition preserves the assertion. Applying this calculation
to the matrix entries and the existing standard linear action constructs
an endomorphism D. The actual curves F_c(t) = lambda_C(exp(ct)) have
derivative cD at zero. Their one-parameter subgroup law and the existing
endomorphism exponential theorem give F_c(t) = exp(tcD).

Compatibility with the original real points identifies F_1 with C_lambda
and D with C_lambda'(0). Taking c = i and t = pi gives the value at minus
one. The argument includes n = 0 and the trivial cocharacter.

## Verification and alignment

`CocharacterNegativeExponential.lean` and the extended Tori umbrella check
without errors or warnings. The original complex-point constructor and
the new exponential theorem both depend only on `propext`,
`Classical.choice` and `Quot.sound`. The complete quantified signature was
inspected: n and the original algebraic cocharacter are the only inputs.
Differentiability, the complex-point homomorphism, the Laurent coordinate
family and the value at minus one are conclusions.

No new public mathematical definition, replacement group, representation
space, `sorry`, `admit`, or axiom declaration is introduced. The private
matrix differentiation uses Mathlib's existing elementwise norm and the
original topology. Its conclusion and the public theorem are expressed
in the original continuous-endomorphism algebra. Scalar restriction is
the canonical Mathlib restriction. The new Lean file has 227 lines and
no line exceeds 100 characters. Existing theorem signatures and
docstrings are unchanged.

The knowledge check reports zero errors and twenty-two warnings: one
dirty-checkout warning and twenty-one inherited placeholder references.
The strict reverse check reports 678 matched declarations, 69 inherited
Markdown-only references, zero Lean-only references and zero
cross-mismatches. This resolves the preceding checkpoint's unmatched
marker for the complex-point constructor. Design lint retains fifteen
findings in unchanged inherited files, with none in the new module.

The new theorem is an explicit prerequisite of the full root-rotation
theorem. Its primary topic is AlgebraicGroups.Tori. The counts of proved
results and formalized definitions in the RealCoveringGroups topic are
unchanged.

The prepared local preview has 344 nodes and 946 edges in the full graph,
and 97 nodes and 284 edges in the ABPTV view. Both graphs are acyclic.
The new node has dependency paths to the full root-rotation theorem and
both main ABPTV goals. Its local page returns HTTP 200 and displays proved;
the full root-rotation theorem still displays staged.

No full project build, commit or push was performed for these changes.

## Remaining assertions of the full theorem

For an actual smooth integrated root map Phi and an actual smooth complex
representation R, the preceding half-rotation theorem proves

    R(Phi(-I)) = exp(i pi dR_1(phi(H))).

The new theorem supplies the corresponding exponential formula for an
actual algebraic cocharacter. To conclude the original coroot comparison,
the original algebraic coroot must still be identified and its positive
curve derivative must be proved equal to dR_1(phi(H)). Equality of these
represented values then gives equality in the group for a faithful R.
No algebraicity of the smooth integrated Phi is assumed or inferred.

The deduction of central radical and the ambient Cartan/root comparisons
from the original split reductive algebraic group, the prescribed subgroup
Lie structure and its compatibility, the complete coroot identity for
all nonzero real parameters, and endpoint membership in the original M
remain obligations. The full root-rotation theorem has no Lean witness.
