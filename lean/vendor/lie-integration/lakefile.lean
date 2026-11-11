import Lake
open Lake DSL

package lieIntegration where

require "leanprover-community" / mathlib @ git "v4.33.0"

lean_lib LieGroups where
lean_lib DifferentialGeometry where

lean_lib TauCeti where

lean_lib Compat where
