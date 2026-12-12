import Lean

open Lean

/- Auxiliary executable. No proof module imports this file. Follow kernel
   constants directly, including types, bodies and constructor types. -/
abbrev Seen := Std.HashMap Name (Array Name)

def walk (env : Environment) (n : Name) (depth : Nat) : StateT Seen IO (Array Name) := do
  match depth with
  | 0 => throw <| IO.userError s!"Limit reached at {n}"
  | d+1 =>
    if let some hit := (← get)[n]? then return hit
    let some ci := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
    modify (·.insert n #[])
    let mut inputs := ci.type.getUsedConstants
    let mut result := #[]
    match ci with
    | .axiomInfo _ => result := #[n]
    | .defnInfo v => inputs := inputs ++ v.value.getUsedConstants
    | .thmInfo v => inputs := inputs ++ v.value.getUsedConstants
    | .opaqueInfo v => inputs := inputs ++ v.value.getUsedConstants
    | .inductInfo v => inputs := inputs ++ v.ctors.toArray
    | _ => pure ()
    for k in inputs do
      for ax in ← walk env k d do
        unless result.contains ax do result := result.push ax
    modify (·.insert n result)
    return result

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Radio}] {} 0
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut names : Array Name := #[]
  let mut modules := 0
  let mut thms := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if (`Radio).isPrefixOf m then
      IO.println s!"module {m} ({md.constants.size} declarations)"
      modules := modules + 1
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe or partial {ci.name}"
        if ci matches .axiomInfo _ then throw <| IO.userError s!"Local axiom {ci.name}"
        if ci matches .thmInfo _ then thms := thms + 1
        names := names.push ci.name
  let (table, _) ← (names.mapM fun n => do return (n, ← walk env n 10000)).run {}
  for (n, deps) in table do
    for a in deps do
      unless allowed.contains a do throw <| IO.userError s!"Disallowed {a} in {n}"
    IO.println s!"{n}  {deps.toList}"
  IO.println s!"PASS {modules} modules, {names.size} declarations, {thms} theorems including generated declarations"
