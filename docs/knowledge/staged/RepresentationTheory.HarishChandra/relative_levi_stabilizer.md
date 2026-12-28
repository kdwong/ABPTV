---
id: harish_chandra.relative_levi_stabilizer
title: The full compact group of the Levi of a wall
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.reductive_centralizer_pair
- harish_chandra.relative_levi
- harish_chandra.pair_factor
- harish_chandra.stabilizer_vanishing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLeviExists
  declarations:
  - Langlands.HarishChandra.Parabolic.relative_levi_stabilizer
---

# The full compact group of the Levi of a wall

**Theorem.** Let $`e:(\mathfrak m,C)\hookrightarrow (\mathfrak g,K)`$ be a closed embedding of pairs. Suppose
$`D=eJ`$ for a real linear family $`J:V\to\mathfrak z(\mathfrak m)^C`$.
Assume the hypotheses of [[node:harish_chandra.reductive_centralizer_pair|the reductive centralizer proposition]]
and suppose in addition that the conjugate-linear map fixes
$`\mathrm{Ad}(U)D(V)`$. For any real linear form $`f`$ on $`V`$
one can choose the Levi pair of the wall $`\ker f`$ with full
compact group $`Z_K(D(\ker f))`$.

**Proof.** Take the reductive pair centralizing $`D(\ker f)`$.
By [[node:harish_chandra.stabilizer_vanishing|vanishing on the complex stabilizer]]
the regular functions vanishing on the real stabilizer vanish
on the full complex stabilizer. Since $`e(C)`$ fixes $`D(\ker f)`$,
the conditions on regular functions for a closed factorization
are satisfied. Centrality gives the corresponding Lie algebra
inclusion. Apply the closed factorization of pairs to obtain
the required embedding. The image of the resulting larger
compact group is closed and is cut out by the regular
functions just considered. It therefore contains every
element fixing $`D(\ker f)`$. The reverse inclusion follows
from the defining fixed vector condition. $`\square`$
