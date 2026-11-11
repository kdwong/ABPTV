# Section 4: saved work and requested pause

Date: 2026-11-03. The owner requested: “save the current work and pause”. The owner subsequently reactivated the objective. This record describes the state saved at that pause.

The objective “Finish all the proofs for Section 4” is paused and remains incomplete. This record supersedes the earlier pause record of the same date and includes the subsequent verified results. All current source changes are retained locally. No commit or publication to an external service is asserted. The Lean language server has been closed; no proof examination, build, or preview synchronization remains in progress. The local preview remains available.

## Mathematical arrangement retained

The former combined root-rotation assertion is an overview of four separate results: I, algebraic root homomorphisms; II, construction of rotations in the original compact subgroups; III, periods of the integrated rotations; and IV, the spectral consequence. Results III and IV have verified conditional proofs. Results I and II still require the original algebraic comparisons A1.1–A1.3. These conditional results do not establish the complete original assertion.

The Cartan fixed subgroup is treated as the algebraic equalizer of the Cartan involution and the identity. The unnecessary explicit construction of local charts was abandoned. Its unfinished draft is retained outside the repository at `C:/Users/kayue/Desktop/ABPTV/tmp/section-four-proof-work/CartanFixedLieStructure-analytic-draft.lean`; it is not evidence for the theorem and must not be resumed.

The general comparison between algebraic real points and their real Lie group, smoothness in characteristic zero, the original Cartan comparison, and the original coroot comparison remain formally incomplete. The verified equalizer and coroot-reflection constituents retain their precise hypotheses.

## Most recent verified results

Under the explicit original comparison and integration hypotheses, part 4 of Lemma 4.11 now gives the full quotient-character action on the isomorphism classes of the original genuine pseudospherical representations. The action satisfies the identity and composition laws. Its effect on the actual central character of each representative is proved, and a unique quotient character carries any specified class to another. Nonemptiness is not assumed. The original representation predicates, subgroups, endpoints, and definition of a metaplectic root are retained.

The general central-character correspondence is stated for actual representation isomorphism classes. It is a corollary of the existing finite central-character theorem, rather than a replacement definition of the classes. Its application to the original family is in `PseudosphericalClassAction.lean`; the general correspondence is in `CentralCharacterClasses.lean`.

The previously verified results on signed conjugation, nonmetaplectic centrality and spectral conditions, inverse quarter-rotation equivalence, existence of central characters, and quotient-character descent are retained. Identification with the full Weyl-group action remains incomplete.

The original Cartan-integer commutator formula of Lemma 4.8 is restored as a corollary in the existing metaplectic-root entry. Its written proof is recorded, but the original algebraic root-value comparison required for the exponent is not yet formally verified. No independent theorem goal has been added for the corollary.

Lemma 4.18 has its own staged entry and catalogue location. Its highest-weight and geometric comparisons remain formally unverified. The complete assertions of Lemmas 4.19–4.20 remain requirements of the objective.

## Verification retained

- The combined topic examination `lake build LanglandsLean.RepresentationTheory.RealCoveringGroups` completed successfully with 9,057 jobs, including the collection and both new modules. No full-project build is asserted.
- The examination of twenty-two declarations found only `propext`, `Classical.choice`, and `Quot.sound`. No new assertion uses `sorryAx` or a custom axiom.
- The final local Lean examinations succeeded with no diagnostics.
- Structural examination: zero errors and twenty-two inherited warnings.
- Reverse examination: 699 matches, 69 Markdown-only references, three inherited Lean-only declarations, and zero cross-mismatches.
- Design examination: fifteen inherited findings, with none in the changed files.
- The three final changed pages rendered without reported issues. Synchronization compared 1,129 files, updated six, and successfully examined all three live pages.

The installed proof workflow records four cycles out of eight, with no consecutive stuck cycle. The logs and durable progress records remain under `C:/Users/kayue/Desktop/ABPTV/tmp/section-four-proof-work/`. The current archive and its integrity record are identified in `section-four-resumed-status.json` in that directory.

## Requirements on resumption

1. Complete original comparisons A1.1–A1.3, including the shared real-point Lie comparison, characteristic-zero smoothness, original coroot differential, and the original compact subgroups. Then complete construction results I and II and the original applications of III and IV.
2. Identify the action of the actual quarter-rotation representatives with the full Weyl-group action.
3. Verify the root-length classification of Lemma 4.5 and the original Cartan-integer sign comparison in Lemma 4.8.
4. Verify the highest-weight criterion of Lemma 4.18 and all the assertions of Lemmas 4.19–4.20. In Lemma 4.20, retain finite-index unitarizability, restriction of the principal and distinguished representations, and the unitarity sets for locally isomorphic groups.
5. Complete the supplementary algebraic cocharacter existence assertion.

The detailed accounts are `abptv-lemma-four-eleven-2026-11-03.md` and `abptv-section-four-comparison-proofs-2026-11-03.md` in this directory. Use the owner-approved installed Lean proof workflow. Resume mathematical work only upon the owner's request.
