import Free6.Final
/-!
Dependency report for `scripts/check_free6.sh` (not part of any library; a discovery tool).
Prints every constant of the namespace `PowerProducts.Slide` that the proof term of
`PowerProducts.Free6.free6_solutions` depends on, transitively (auxiliary constants omitted).
-/
open Lean Elab Command

partial def collectDeps (env : Environment) (n : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains n then return seen
  let mut seen := seen.insert n
  match env.find? n with
  | none => return seen
  | some ci =>
    let mut used : Array Name := ci.type.getUsedConstants
    match ci.value? (allowOpaque := true) with
    | some v => used := used ++ v.getUsedConstants
    | none => pure ()
    for m in used do
      if (`PowerProducts).isPrefixOf m then
        seen := collectDeps env m seen
      else
        seen := seen.insert m
    return seen

elab "#slide_deps " id:ident : command => do
  let env ← getEnv
  let s := collectDeps env id.getId {}
  let l := s.toList.filter (fun m => (`PowerProducts.Slide).isPrefixOf m && !m.isInternal)
  let l := (l.map toString).toArray.qsort (· < ·)
  let l := l.filter (fun m => (m.splitOn "._").length == 1 && (m.splitOn ".match_").length == 1 &&
    (m.splitOn ".proof_").length == 1)
  for m in l do
    IO.println s!"SLIDE_DEP {m}"

#slide_deps PowerProducts.Free6.free6_solutions
