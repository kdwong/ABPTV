import Lake
open Lake DSL

package «LanglandsLean» where

require "leanprover-community" / mathlib @ git "v4.33.0"

require realcoveringgroup from git
  "https://github.com/jiajunma/realcoveringgroup.git" @
  "be76493e5a4a835dd723eece3037feb048febff8"

require lieIntegration from "vendor/lie-integration"

@[default_target]
lean_lib «LanglandsLean» where
