import Lean
import Driver
import Example
import Limit

open Lean

/- A build-time check. No declarations are added to the theorem modules. -/
run_cmd do
  let wanted := #[`Price,`Policy,`Scan,`Cut,`Payment,`Fractional,`Online,
                  `Streaming,`Driver,`Example,`Limit]
  let permitted := #[``propext,``Classical.choice,``Quot.sound]
  let executable := #[``Window.init,``Window.select,``Window.step,``Window.run,
                      ``Window.dispatch,``Window.ledger,``Window.emit,``Window.batch,
                      ``Window.assigned]
  let h := (← getEnv).header
  let mut seen := #[]
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for modName in h.moduleNames, data in h.moduleData do
    if wanted.contains modName then
      seen := seen.push modName
      for c in data.constants do
        declarations := declarations + 1
        if c.isTheorem then theorems := theorems + 1
        if c.type.hasSorry || ((c.value? true).any Expr.hasSorry) then
          throwError "unfinished term in {c.name}"
        if let .axiomInfo _ := c then
          throwError "new axiom {c.name}"
        for ax in ← collectAxioms c.name do
          unless permitted.contains ax do
            throwError "unapproved axiom {ax} in {c.name}"
  for modName in wanted do
    unless seen.contains modName do throwError "missed module {modName}"
  for f in executable do
    unless (← collectAxioms f).isEmpty do throwError "executable {f} depends on axioms"
  logInfo m!"AUDIT PASS {seen.size} modules, {declarations} declarations, {theorems} theorem declarations, 0 unfinished terms, 0 unapproved axioms, {executable.size} axiom-free entry points"
