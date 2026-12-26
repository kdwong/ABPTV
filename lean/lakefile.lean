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
             `LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraActionRestriction,
             `LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules,
             `LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraSubquotients,
             `LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionAlgebra,
             `LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionGenerators,
             `LanglandsLean.RepresentationTheory.RealCoveringGroups.JointRepresentationClasses,
             `LanglandsLean.RepresentationTheory.RealCoveringGroups.RationalRestriction,
             `LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleMultiplicity]

@[default_target]
lean_lib «LanglandsLean» where
