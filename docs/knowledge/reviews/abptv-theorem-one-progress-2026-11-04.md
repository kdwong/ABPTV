# Theorem I: saved progress

Saved on 2026-11-04 at the user's request. Theorem I remains staged. Its full
mathematical statement and hypotheses are identical to the saved baseline.
No admission, declaration links, or publication as a proved theorem have been made.

## Completed work

- `ConnectedRankOneCoverLift.lean` proves existence and uniqueness of a smooth
  lift from any prescribed connected smooth double cover of real SL2 into any
  smooth central double cover. Its final file-level Lean check passed without
  diagnostics. The source and target are the originally prescribed groups.
- The proof identifies the constructed source cover with the prescribed cover:
  the lifted rotation at two pi identifies their nonidentity kernel elements;
  the resulting homomorphism is bijective; the local covering inverses give
  smoothness of its inverse. Covering uniqueness proves uniqueness of the lift.
- `AlgebraicRootHomomorphisms.lean` contains the proposed proof of the normalized
  Lie homomorphism for the original algebraic root and coroot, followed by the
  proposed integration, all-parameter diagonal identity, and unique-lift theorem.
  The latter constructs the base homomorphism before quantifying over the covers.
- The design ledger records this construction. No new mathematical definition
  or additional hypothesis was introduced.

## Verification still required

The final `AlgebraicRootHomomorphisms.lean` has not yet passed Lean verification.
The earlier check used the previous form of the concurrent coroot comparison
and was stopped after that comparison changed. The source now uses the new
nonzero-weight conclusion. Its latest version must be checked afresh.

The lifting theorem has passed its file-level check; its final axiom report is
still required. The new Theorem I declarations have not been added to the topic
import or to the knowledge metadata. The full project checks, admission,
dependency reconciliation, and webpage publication remain to be performed.

## Concurrent work

The chat `01a1a219-835a-7ab1-b9e9-09491b200476` ("Formalize A1.1") owns
`AlgebraicRootReflection.lean`, `AlgebraicCartanCoroot.lean`, and the related
original-coroot comparison files. Those files were not edited by this task.
Its latest change states the derived root as a nonzero weight, preserving the
mathematical assertion. At this checkpoint its original-geometric-hypotheses
comparison remains under verification. Consult its current result before
rebuilding or changing those files.

Other concurrent chats work on Section 5 (`01a1a221-ec27-7033-98a9-f615f57d6d00`)
and staged statements (`01a1a3de-05ce-7cb1-8ac2-77b92e0b8996`). Preserve their
changes. The shared workspace already contained extensive uncommitted work.

## Continuation

1. Check the current original-coroot comparison and its compiled declarations.
   A private copy of its prerequisites is available under
   `../tmp/theorem-I-checked-lib`; its `AlgebraicRootReflection` object may predate
   the latest source and must be rebuilt before using the changed conclusion.
2. Run the file-level check of `AlgebraicRootHomomorphisms.lean`, resolve its
   remaining proof obligations, and obtain axiom reports for all three new
   declarations. Require no `sorryAx` or custom axiom.
3. Add the verified declarations and imports, update the two knowledge entries
   and the review, and run the required checks. Admit Theorem I only after the
   unchanged statement and all conclusions have been verified.
4. Reconcile current catalogues and counts without overwriting concurrent edits.
   Publish a fresh site, prepare it, and update the actual served directory
   `C:/Users/kayue/Desktop/ABPTV/tmp/site` on port 8766. Publishing another
   directory alone does not update the user's webpage. Earlier HTTP/UI attempts
   were blocked; do not bypass those restrictions.

## Saved evidence

The source copies, statement baseline, available verification logs, and hashes
are in `C:/Users/kayue/Desktop/ABPTV/tmp/theorem-I-checkpoint-20261104/`.
The working source files remain in the project. No commit or push was made.

## Completed continuation

The continuation completed Theorem I with its written statement and formal
hypotheses unchanged. Both public declarations and the general connected-cover
lifting theorem are verified with only the standard axioms. The final
whole-project build passed all 9,166 jobs. The theorem status, dependencies,
catalogues, and served webpage have been updated and checked. See the
[completed verification](abptv-theorem-one-2026-11-04.md). The final proof copies
and verification records are saved in the `final` subdirectory of the checkpoint
above. The preceding sections retain the state at the original pause.
