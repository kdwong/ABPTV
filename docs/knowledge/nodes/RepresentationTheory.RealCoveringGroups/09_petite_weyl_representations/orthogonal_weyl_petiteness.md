---
id: unitary_shimura.orthogonal_weyl_petiteness
title: Petiteness of the based type B and D Weyl representations
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.petite_classical_classification
- unitary_shimura.signed_subset_representations
- unitary_shimura.two_row_polytabloids
- unitary_shimura.petite_rank_two_relations
- unitary_shimura.petite_weyl_definition
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 9.2 and Lemma 10.9, pp. 727–729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalWeylCartan
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalWeylPetiteness
  declarations:
  - Langlands.RealCoveringGroups.isEmpty_embeddedG2_of_typeB_cartan
  - Langlands.RealCoveringGroups.isEmpty_embeddedG2_of_typeD_cartan
  - Langlands.RealCoveringGroups.typeBStandardSimpleReflection
  - Langlands.RealCoveringGroups.typeDStandardSimpleReflection
  - Langlands.RealCoveringGroups.typeBStandardSimpleReflection_castSucc
  - Langlands.RealCoveringGroups.typeBStandardSimpleReflection_last
  - Langlands.RealCoveringGroups.typeDStandardSimpleReflection_castSucc
  - Langlands.RealCoveringGroups.typeDStandardSimpleReflection_last
  - Langlands.RealCoveringGroups.exists_typeB_weylEquiv_signedSubset_and_twoRow_petite
  - Langlands.RealCoveringGroups.exists_typeD_weylEquiv_signedSubset_and_twoRow_petite
verification:
  alignment: pending
---

# Petiteness of the based type B and D Weyl representations

**Proposition.** Let $`P`$ be a finite reduced crystallographic real root system with base $`\Delta`$. Suppose that its Cartan matrix, in the prescribed ordering of $`\Delta`$, is the standard matrix of type $`B_n`$ with $`n\geq1`$ or $`D_n`$ with $`n\geq4`$. Identify its Weyl group with the full or even signed permutation group by matching the simple reflections. In type $`B_n`$, each signed subset representation $`Q_k`$ is petite in the sense of [[node:unitary_shimura.petite_weyl_definition|Definition 9.1]]. In type $`D_n`$, each restriction of $`Q_k`$ is petite, including each of the two complement eigenspaces when $`2k=n`$. In both cases the two-row deletion kernels, with action through the projection to the permutation group, are petite.

**Proof.** For an invariant positive definite form, the two opposite Cartan entries on each edge determine the ratio of the squared lengths at its endpoints. The simple roots in type $`B_n`$ have squared lengths in $`\lbrace c,2c\rbrace`$ for some $`c>0`$, and the simple roots in type $`D_n`$ have equal squared lengths. Every root is conjugate to a simple root. A subsystem of type $`G_2`$ would contain roots whose squared lengths have ratio $`3`$, which is impossible in either case.

For adjacent simple roots, the sign condition in [[node:unitary_shimura.petite_weyl_definition|Definition 9.1]] excludes a nonzero vector that has eigenvalue $`-1`$ for both corresponding reflections. On the ordinary chain, consecutive swaps satisfy this exclusion on subset representations. For the end edge in type $`B_n`$, the two reflections are a coordinate swap and a sign change at one of its coordinates. For the signed fork edge in type $`D_n`$, the two reflections are those in the signed fork lemma. These exclusions prove the assertion for $`Q_k`$ and its indicated restrictions. The complement eigenspaces inherit the exclusion as invariant subspaces. On the subset permutation representation obtained by forgetting the signs, the type $`B_n`$ sign change acts trivially and the type $`D_n`$ signed fork reflection acts by the ordinary transposition on its two coordinates. The same exclusion therefore holds, and it passes to each two-row deletion kernel. $`\square`$
