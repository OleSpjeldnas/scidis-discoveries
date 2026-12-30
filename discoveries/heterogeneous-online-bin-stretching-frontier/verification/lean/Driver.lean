/- Exact batch driver for the streaming interface. -/
import Streaming
open Window

/- Exact batch driver for replay. Each line is two comma-separated lists
   of positive rationals separated by "|" (integer or numerator/denominator).
   A refusal is printed as "-" and leaves the state unchanged. -/
def readNumber (s : String) : Rat :=
  match s.splitOn "/" with
  | [n,d] => (n.toNat! : Rat) / (d.toNat! : Rat)
  | _ => (s.toNat! : Rat)

def readNumbers (s : String) : List Rat :=
  if s.isEmpty then [] else (s.splitOn ",").map readNumber

def traceStream (cs jobs : List Rat) : List String :=
  (batch cs jobs).map fun w =>
    match w.2 with
    | some i => toString i
    | none => "-"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match line.trimAscii.toString.splitOn "|" with
    | [cs,js] =>
      let outputs := traceStream (readNumbers cs) (readNumbers js)
      IO.println (String.intercalate "," outputs)
    | _ => throw (IO.userError "expected capacities|jobs")

