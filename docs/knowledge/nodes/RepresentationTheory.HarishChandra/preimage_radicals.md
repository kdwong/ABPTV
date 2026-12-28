---
id: harish_chandra.preimage_radicals
title: Nilradicals in an inverse image of a parabolic
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PreimageRadicals
  declarations:
  - Langlands.HarishChandra.Parabolic.preimage_radicals
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nilradicals in an inverse image of a parabolic

**Lemma.** In a commutative square of Lie algebra maps $`rc=ys`$ with $`c,y`$ injective, suppose $`\mathrm{im}c=r^{-1}(\mathrm{im}y)`$ and $`rt=1`$. For any further projection $`z`$ on the codomain of $`s`$ there is a vector space isomorphism $`\ker r\oplus\ker z\to\ker(zs)`$ carrying $`(u,v)`$ to the unique preimage of $`u+t(yv)`$ under $`c`$.

**Proof.** The inverse image assumption gives the required vector $`X`$ and $`ysX=rcX=yv`$ gives $`sX=v`$. The map $`X\mapsto(cX-t(ysX),sX)`$ is a linear inverse. $`\square`$
