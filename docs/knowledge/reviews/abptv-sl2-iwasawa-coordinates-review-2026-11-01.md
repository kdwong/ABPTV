---
agent: independent-sl2-iwasawa-reviewer
target:
  node_id: unitary_shimura.sl2_iwasawa_coordinates
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/sl2_iwasawa_coordinates.md
decision: accepted
created_at: "2026-11-01"
inputs:
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/Sl2IwasawaCoordinates.lean
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/sl2_iwasawa_coordinates.md
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/RankOneRotationLift.lean
  - docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/topics.md
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: pass
generality:
  reviewed: true
  prompt: "Are the literal factors and continuous coordinates proved for every matrix in the original real SL2, without replacing that group by a coordinate product or assuming the desired decomposition?"
  verdict: "Yes. The determinant equation supplies every nonvanishing condition. The real rank-one scope is deliberate. No covering group, smooth atlas, integrated root map, or group-level coroot comparison is constructed by this coordinate theorem."
---

# Independent review of the actual SL2 Iwasawa coordinates

All twenty-four principal declarations are accepted. This is a review of
the stated continuous matrix-coordinate theorem. It does not admit the
node, construct a connected double cover, or establish the full
root-rotation structure theorem.

The source attribution is appropriately limited. ABPTV, the discussion
following (4.7) on p. 711, supplies the rank-one covering application.
The coordinate theorem is explicitly presented as standard background
used in that application, rather than as a separately numbered theorem
or an explicit coordinate calculation stated in ABPTV. Its algebraic
and continuity proofs are supplied here.

**Definitions.** All matrices belong to Ma's existing `RealSL 2`, which
is the existing determinant-one real matrix group with Mathlib's matrix
subspace topology. The circle is the existing complex unit circle.
The circle rotation is the literal matrix
\[
R(z)=\begin{pmatrix}\operatorname{Re}z&\operatorname{Im}z\\
-\operatorname{Im}z&\operatorname{Re}z\end{pmatrix}.
\]
Its determinant is one by the unit-circle norm equation. The diagonal
map specializes the existing `SpecialLinearGroup.diag2` at \(e^t\),
whose inverse entry is \(e^{-t}\). The unipotent map is the existing
\((0,1)\) transvection. Their private matrix comparisons prove the
displayed formulas; no second group or multiplication is defined.

The logarithmic, circle, and unipotent coordinates transcribe the
written formulas literally. In particular, the circle coordinate is
\(a/r-i c/r\), and the radius uses the first column \((a,c)\), not
the first row. The sign convention agrees with the previously
constructed clockwise rotation: `sl2CircleRotation_exp` proves
\(R(e^{it})=R(t)\). Since `Circle.exp` has the normalization \(e^{it}\),
there is no additional factor of \(2\pi\).

**Proof.** Put \(D=a^2+c^2\). If \(D=0\), nonnegativity of the two
squares gives \(a=c=0\), contradicting \(ad-bc=1\). Thus
\(D>0\), \(r=\sqrt D>0\), and \(r^2=D\). Consequently
\[
\left|\frac a r-i\frac c r\right|^2=1.
\]
This proves that the written normalized coordinate is an actual element
of the existing circle; its membership is not an additional hypothesis.

For \(x=(ab+cd)/D\), the determinant equation gives
\[
ax-\frac cD=b,\qquad cx+\frac aD=d.
\]
Indeed, after multiplication by \(D\), the differences are respectively
\(c(ad-bc-1)\) and \(-a(ad-bc-1)\). Since \(e^{\log r}=r\), direct
multiplication therefore gives
\[
R(z)A(\log r)N(x)
=\begin{pmatrix}a&ax-c/D\\c&cx+a/D\end{pmatrix}
=g.
\]
This is the actual equality of the original special-linear matrices.

Matrix entries, the real exponential, the square root, and the scalar
operations used in the formulas are continuous. Division by \(r\) and
\(D\) is legitimate everywhere by the established strict positivity.
The real logarithm is continuous on the positive radius range. The
subspace topologies on the circle and special linear group give the
stated continuity assertions. Substitution of the identity matrix gives
\(r=1\), \(z=1\), \(\log r=0\), and \(x=0\). \(\square\)

The twenty-four declarations were reviewed in the following groups:

| Assertions | Number |
|---|---:|
| Literal circle, diagonal, and unipotent maps | 3 |
| Rotation-exponential comparison and their identity values | 4 |
| Continuity of the three matrix maps | 3 |
| The four coordinate definitions | 4 |
| Strict positivity of the radius | 1 |
| Continuity of the four coordinates | 4 |
| The four coordinates at the identity | 4 |
| Actual matrix factorization | 1 |

Every listed declaration has its exact node marker. The staged node's
twenty-four Lean links agree with this list. The dependency on the actual
rank-one rotation is logical and supplies the convention used by the
rotation-exponential comparison. No source theorem or desired
factorization is assumed in the proof.

The observed final artifact has timestamp 2026-11-01 17:07:03 and size
881824 bytes. The author confirmed the final narrow compilation and
the imported twenty-four-declaration axiom check both exited zero,
without diagnostics. The complete log
`tmp/abptv-sl2-iwasawa-axioms.log` outside the repository was inspected:
all twenty-four declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`. There is no custom axiom or
`sorryAx`. The deterministic knowledge check completed with zero errors
and twenty-two warnings concerning unrelated existing placeholders and
the uncommitted working tree; its record is
`tmp/abptv-sl2-iwasawa-review-check.log` outside the repository.

The limitations are substantive. The stated coordinate theorem does not
itself assert a homeomorphism with the coordinate product, construct a
covering group or its smooth structure, or integrate a root Lie
homomorphism. In particular, positive diagonal matrices
\(A(t)=\operatorname{diag}(e^t,e^{-t})\) cover only the positive component
of the real split diagonal torus. The source element \(-I=R(\pi)\)
lies in its other component. A Lie-level identity
\(\varphi(H)=h_\alpha\), or membership of a positive one-parameter
subgroup in the actual target torus, alone does not establish the target
coroot comparison at \(-1\). That step requires the actual integrated
algebraic coroot map, or a suitable actual group-centralizer comparison.
Thus membership of the target pi endpoint in the prescribed actual
\(A\), and consequently \(M\), is not supplied by this Iwasawa theorem.

Reviewed source SHA256:
`4B802417244CC5C3F56303A7E420F2E97CB5EF660B3FB11249B39336273E69C2`.
Reviewed node SHA256:
`F1F528F3D9D57577028B4D1963BE7B65E533344B06FD11950DD26E301C8F6233`.
