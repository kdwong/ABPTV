# Section 13: positive semidefinite Hermitian radical quotient

Date: 2026-11-10 UTC.

## Mathematical result

The full elementary lemma unitary_shimura.hermitian_quotient has a checked Lean proof.
For any complex vector space and positive semidefinite Hermitian form, the literal
radical is its diagonal-null set, and the actual quotient carries the induced positive
definite Hermitian form. Both the given group representation and real Lie algebra
homomorphism descend to the quotient and preserve the form. An invariant scalar-product
core is constructed. No finiteness, topology, completeness, or irreducibility is added
to these main results.

The operator remark is also proved: the existing form (innerₛₗ ℂ).compl₂ T has radical
equal to the actual kernel of every symmetric linear operator on a normed complex
inner-product space. This includes the stated finite-dimensional self-adjoint case.

This proves only the radical-quotient prerequisite of ABPTV Theorem 13.10. The long
intertwiner, its distinguished-image theorem, analytic unitarization, and Theorems 1.4
and 1.5 remain separate obligations.

## Definitions and alignment

The radical is Mathlib's existing semilinear-map kernel. Its literal universal vanishing
condition is proved. The quotient is Submodule.Quotient; its form uses
LinearMap.IsRefl.liftQ₂, and its group representation uses Representation.quotient.
The real Lie action is the actual induced mapQ action, including addition, real scalar
multiplication, and bracket laws. No substitute carrier or new definition is introduced.

Four Blueprint-marked declarations witness this existing lemma and its operator remark.
Four additional declarations are supporting lemmas or corollaries, not four more original
paper results. Static review and compiler diagnostics corrected quotient evaluation
without changing the principal mathematical statements.

## Formal verification

- Toolchain: leanprover/lean4:v4.33.0.
- Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d.
- RealCoveringGroup: be76493e5a4a835dd723eece3037feb048febff8.
- Final immutable run: run-20261110-193926.
- Compiler flags: -j1 -DElab.async=false -DmaxHeartbeats=1200000.
- Normal kernel, no output-object option, and no shared build outputs.
- Compiler exit 0, zero stderr bytes, and no error diagnostics.
- Completed 2026-11-10T19:40:08.4540253Z; elapsed 41.79 seconds.
- Source SHA-256: 7C4C25F128BF075F56F7C0A5C4D9C12D792070A94F2EF5033470C6DCAE13353B.
- Gate SHA-256: B078101FCE5AC96E5105CE48352E2B7EA3223A5271E166C8BAEFD2B7E6D05C7B.
- Each of all eight declarations has exactly propext, Classical.choice, and Quot.sound
  as its transitive axioms. The gate rejects any other axiom, including sorryAx.

The compiled gate contains the exact source declarations with only an extra Lean
metaprogramming import and the axiom audit appended. Per-run source copies, preflight
and result JSON, stdout, and empty stderr are retained. This is a focused file/axiom
check, not a whole-project build.

## Cohort and integration status

Fixed Section 13 theorem/lemma cohort: one verified, seven unverified, one newly verified.
Two formalized definitions, one staged definition, and one staged example are counted
separately. Eight Lean declarations supporting one original lemma are not eight new
original results.

The verified source and the same blueprint node are integrated locally as
uncommitted changes. The two Section 13 catalogue links point to the admitted node.
The publication snapshot, shared aggregate counts/progress, and shared umbrella remain
untouched pending their owner. Post-integration knowledge/reverse-reference and design
checks are recorded separately with their baseline. No commit, push, site refresh, or
new whole-project build is claimed here.

## Post-integration checks

The canonical source is byte-identical to the verified immutable source copy and is
uncommitted. The same node identifier was promoted, and both local Section 13 links
were updated. No new source, helper, or metadata assertion is counted as a second
original theorem.

- Knowledge check: passed, 0 errors and 37 warnings, exactly the baseline warning set.
- Reverse links: passed, 0 cross-mismatches. Four new balanced links bring the checked
  forward/reverse pairs from 1845 to 1849; the 479 lean-only warnings are unchanged.
- Design lint: the whole-repository command still fails on the same 16 pre-existing
  findings. Its complete output is identical to baseline, with no finding in
  HermitianQuotient.lean.
- A coherent private preview was generated without replacing the shared preview.
  The result page and both affected Section 13 catalogue pages passed the browser
  math-render checks: 28 rendered KaTeX elements on the result, zero KaTeX errors,
  and zero math-render issues. The result payload records status proved.
- The browser log retains one generic non-math 404 console message on the result
  page; no failed KaTeX request or math-render diagnostic occurred.

The shared umbrella import and global progress/count updates remain owner-held.
The active publisher is repairing its separate frozen snapshot. No commit, push,
new whole-project build, or shared-preview replacement is claimed for this change.
