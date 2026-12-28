---
id: harish_chandra.separating_grading
title: The compact stabilizer of a separating grading
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.separating_positive
- harish_chandra.relative_weights
- harish_chandra.select_eigenspace
- harish_chandra.derived_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SeparatingGrading
  declarations:
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.separating_grading
---

# The compact stabilizer of a separating grading

**Proposition.** Let $`(\mathfrak g,K)`$ be a Harish-Chandra pair
with $`\mathfrak g`$ reductive. Let $`D:V\to [\mathfrak g,\mathfrak g]`$
be real linear. Suppose that the simultaneous weight vectors of
$`\mathrm{ad}D`$ with real weights span $`\mathfrak g`$ and
that their weights lie on a finite set of lines with chosen
generators $`\gamma_i`$, or vanish. If some $`o`$ satisfies
$`\gamma_i(o)>0`$ for all $`i`$, there is an $`x`$ in this chamber
such that $`Z_K(Dx)=Z_K(D(V))`$.

**Proof.** Choose a finite spanning set of joint eigenvectors.
By [[node:harish_chandra.separating_positive|separation in the chamber]]
choose $`x`$ distinguishing its distinct weights. By the direct
sum decomposition into eigenspaces for $`\mathrm{ad}Dx`$,
each such eigenspace is a joint weight space.
For $`k\in Z_K(Dx)`$ the operator $`\mathrm{Ad}(k)`$
preserves these spaces. It therefore commutes with
$`\mathrm{ad}D(v)`$ for every $`v`$. Thus
$`\mathrm{Ad}(k)D(v)-D(v)`$ is central. The difference lies
in the derived ideal, so it vanishes by reductivity. The
reverse inclusion is immediate. $`\square`$
