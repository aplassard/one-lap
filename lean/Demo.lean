import SwitchTracks

/-!
Generate a wiring list and one period for any positive even size.
Run e.g. `lake env lean --run Demo.lean 6` after `lake build`.
-/

open SwitchTracks SwitchTracks.Family SwitchTracks.Port

private def showPort {n : Nat} : Port (Fin n) → String
  | stem v => s!"{v.val}.stem"
  | selected v => s!"{v.val}.selected"
  | other v => s!"{v.val}.other"

private def showLayout (k : Nat) : IO Unit := do
  let n := 2 * k + 1 + 1
  let w := railway k
  IO.println s!"{n} switches, {3 * n / 2} tracks, {(circuit k).length} traversals per period"
  IO.println "Connect each of these pairs once."
  for i in List.finRange n do
    if i.val < (mirror i).val then
      IO.println s!"  {showPort (stem i)} -- {showPort (w.mate (stem i))}"
  for i in List.finRange n do
    IO.println s!"  {showPort (selected i)} -- {showPort (w.mate (selected i))}"
  IO.println "Arrival ports, including the return to the start"
  let path := SwitchTracks.trace w (other 0) (2 * n + 1)
  IO.println (String.intercalate " → " (path.map showPort))

def main (args : List String) : IO UInt32 := do
  match args with
  | [s] =>
    if let some n := s.toNat? then
      if 0 < n && n % 2 == 0 then
        showLayout (n / 2 - 1)
        return 0
  | _ => pure ()
  IO.eprintln "Supply one positive even switch count, e.g. 6."
  return 1
