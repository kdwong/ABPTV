---
id: harish_chandra.central_part
title: The central projection and compatible characters
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.central_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralPart
  declarations:
  - Langlands.HarishChandra.IsCentralSplitting.part_kernel
  - Langlands.HarishChandra.IsCentralSplitting.part_section
  - Langlands.HarishChandra.IsCentralSplitting.part_idem
  - Langlands.HarishChandra.IsCentralSplitting.part_adjoint
  - Langlands.HarishChandra.IsCentralSplitting.part_compact
  - Langlands.HarishChandra.IsCentralSplitting.part_bracket
  - Langlands.HarishChandra.IsCentralSplitting.character
---

# The central projection and compatible characters

**Lemma.** For a central splitting, $`\epsilon=1-jr`$ projects onto $`\ker r`$ and vanishes on the section, compact Lie algebra and all brackets. It satisfies $`\epsilon(\mathrm{Ad}(k)X)=\epsilon(X)`$. For any linear functional $`f`$ the form $`f\epsilon`$ is a compatible Lie algebra character.

**Proof.** The projection identities follow from $`rj=1`$. The compact embedding is contained in the image of $`j`$. Equivariance and pointwise invariance of the kernel give the identity for the compact action. Since the kernel is central,
$`[X,Y]=[jrX,jrY]=jr[X,Y]`$. Thus $`\epsilon`$ kills all brackets. The assertion about $`f\epsilon`$ follows. $`\square`$
