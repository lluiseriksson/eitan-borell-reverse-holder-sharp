import Lake
open Lake DSL

package «eitan_reverse_holder» where
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib «EitanReverseHolder» where
  roots := #[`EitanReverseHolder]
