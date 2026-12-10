import AbsorbedSmall

open AFKAbsorbed
open AFKBipartite (PadEdge)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def coreEdges : List Edge :=
  (List.finRange 6).flatMap fun c =>
    (List.finRange 76).flatMap fun j =>
      (List.finRange (gsz j.val)).map fun t => ⟨c,j,t⟩

def padEdges : List PadEdge :=
  (List.finRange 6).flatMap fun i =>
    (List.finRange 5).flatMap fun j =>
      (List.finRange 6).map fun k => ⟨i,j,k⟩

def fullEdges : List FullEdge := coreEdges.map Sum.inl ++ padEdges.map Sum.inr

def oneEdges : List OneEdge :=
  ((List.finRange 76).flatMap fun j =>
    (List.finRange (gsz j.val)).map fun t => Sum.inl ⟨j,t⟩) ++ padEdges.map Sum.inr

def savePairs (file : String) (rows : List (ℕ × ℕ)) : IO Unit := do
  let lines := rows.map fun (a,b) => s!"({a}, {b})"
  IO.FS.writeFile file ("[\n" ++ String.intercalate ",\n" lines ++ "\n]\n")

#eval savePairs "lean-edges-6.txt" (fullEdges.map (fun e => ((fullA e).val, (fullB e).val)))
#eval savePairs "lean-edges-1.txt" (oneEdges.map (fun e => ((oneA e).val, (oneB e).val)))
