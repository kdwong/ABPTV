---
id: unitary_shimura.adjacent_face
title: The common face of adjacent sign chambers
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.relative_chambers
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.AdjacentFace
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.SignChamber.adjacent_face
---

# The common face of adjacent sign chambers

**Lemma.** Let $`x,y`$ be regular points for the finite real
arrangement $`(\gamma_i)`$. Write $`S,T`$ for their respective sets
of negative indices. If $`S\subseteq T`$ and $`T\setminus S=\lbrace r\rbrace`$,
then $`\gamma_r(x)>0>\gamma_r(y)`$ and there exists $`z`$ such that

$$
\gamma_r(z)=0,\qquad
\gamma_i(x)\gamma_i(z)>0,\quad
\gamma_i(y)\gamma_i(z)>0\quad(i\ne r).
$$

**Proof.** The signs at $`r`$ follow immediately from the assumption.
Set $`z=-\gamma_r(y)x+\gamma_r(x)y`$. The two coefficients are
positive and $`\gamma_r(z)=0`$. All other forms have the same strict
sign at $`x`$ and $`y`$ and therefore at $`z`$. $`\square`$
