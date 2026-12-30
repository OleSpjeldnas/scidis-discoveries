import Lean
import Main
import Integer
import Endpoint

open Lean

-- Independently inspect declarations of every project module in the
-- compiler environment. Exclude the Lean distribution.
run_cmd do
  let env ← getEnv
  let units := ("Three Adversary Tree Integer LowerBound Padding Complete Forecast Endpoint " ++
    "Geometry Coins Credit Windows Program Safe Cone Reserve Sparse Plans Wait Bridge Protect " ++
    "Regions Range Endpoints Coverage Engine Charge Shape CloseGame CloseProof Debit High HighProof Main").splitOn " "
  let mut count : Nat := 0
  let mut found : Nat := 0
  let mut proofs : Nat := 0
  for mod in env.header.moduleNames, dat in env.header.moduleData do
    if units.contains mod.toString then
      found := found + 1
      for decl in dat.constants do
        count := count + 1
        if let .axiomInfo _ := decl then
          throwError "Local axiom {decl.name}"
        if decl.type.hasSorry || (decl.value?.any (·.hasSorry)) then
          throwError "Unfinished proof {decl.name}"
        if let .thmInfo _ := decl then
          proofs := proofs + 1
        let deps ← collectAxioms decl.name
        for dep in deps do
          if ![ ``propext, ``Classical.choice, ``Quot.sound ].contains dep then
            throwError "Disallowed dependency {dep} for {decl.name}"
  unless found == units.length do
    throwError "Missing imports, got {found} modules, expected {units.length}"
  logInfo m!"PASS environment scan of {found} modules, {count} declarations, {proofs} theorems, all dependencies checked"

