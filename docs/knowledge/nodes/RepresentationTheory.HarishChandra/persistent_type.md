---
id: harish_chandra.persistent_type
title: A common simple quotient for an uncountable subfamily
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.isotypic
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.PersistentType
  declarations:
  - Langlands.HarishChandra.persistent_type
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A common simple quotient for an uncountable subfamily

Let $`V`$ be a countably spanned rational representation of a reductive complex algebraic group $`C`$. Suppose that $`U_z`$ is a proper $`C`$-submodule of $`V`$ for every $`z`$ in an uncountable set $`D\subset\mathbb C`$.

**Theorem.** There exists a single irreducible finite-dimensional rational representation $`T`$ of $`C`$ such that $`\mathrm{Hom}_C(V/U_z,T)\ne0`$ for uncountably many $`z\in D`$.

**Proof.** Let $`W`$ consist of all vectors belonging to $`U_z`$ for all but countably many $`z`$ in $`D`$. This is a submodule. If it were the whole module, the union of the exceptional sets for a countable spanning set would contain $`D`$. By complete reducibility, some simple submodule $`T`$ is not contained in $`W`$. It is rational and finite dimensional. At every parameter for which $`T`$ is not contained in $`U_z`$, the inclusion of $`T`$ into $`V/U_z`$ admits an equivariant retraction. $`\square`$
