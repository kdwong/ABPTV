import Lake
open Lake DSL

package «LanglandsLean» where

require "leanprover-community" / mathlib @ git "v4.33.0"

require realcoveringgroup from git
  "https://github.com/jiajunma/realcoveringgroup.git" @
  "be76493e5a4a835dd723eece3037feb048febff8"

require lieIntegration from "vendor/lie-integration"

lean_lib HarishChandra where
  roots := #[`LanglandsLean.RepresentationTheory.HarishChandra,
             `LanglandsLean.AlgebraicGeometry.Comodule,
             `LanglandsLean.AlgebraicGroups.LinearAlgebraicGroups.InvariantDerivations,
             `LanglandsLean.AlgebraicGroups.ReductiveGroups.RationalSubgroupClosure,
             `LanglandsLean.AlgebraicGroups.RootData.DerivedCartan,
             `LanglandsLean.AlgebraicGroups.RootData.LieEquivCartanRoots,
             `LanglandsLean.AlgebraicGroups.RootData.LieRootSystem]

@[default_target]
lean_lib «LanglandsLean» where
