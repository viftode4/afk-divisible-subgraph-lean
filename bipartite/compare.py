"""Check the exact Lean and Python edge sets."""
from ast import literal_eval
import json
from pathlib import Path
import sys

folder = Path(__file__).resolve().parent
copies = int(sys.argv[1])
data = json.loads((folder/f'edges-{copies}.json').read_text())
lean_edges = literal_eval((folder/f'lean-edges-{copies}.txt').read_text())
python_edges = [tuple(edge) for edge in data['edges']]
assert len(lean_edges) == len(python_edges) == len(set(lean_edges)) == len(set(python_edges))
assert set(lean_edges) == set(python_edges)
print(f"Lean and Python agree on all {len(lean_edges)} edges on {data['vertices']} vertices.")
