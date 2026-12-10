import Lake
open Lake DSL

package «komlos_weighted_lift» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «KomlosWeightedLift» where
  roots := #[`KomlosWeightedLift]

lean_lib «AuditAxioms» where
  roots := #[`AuditAxioms]
