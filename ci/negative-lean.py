"""Recheck the theorem signatures, then require a proof failure in each
altered declaration. These are sensitivity tests, not disproofs of the edits."""
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory

formal = Path(__file__).resolve().parents[1] / "formal"
header = """import LinkBridge

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Switches
variable {α : Type*} [DecidableEq α] {b : Finset α → Finset α}
variable {M F S C P Q : Family α} {T U V : Finset α} {k r : ℕ}
variable {w : Finset α → Finset α → ℕ} {D : ℕ}
"""
cases = [
    ("weaker switch hypothesis","LinkPhase","switch_cover","Marking k F P b","Marking k P P b"),
    ("cover also the reference","LinkPhase","switch_cover","Covers (F \\ P) C","Covers F C"),
    ("strict switch budget","LinkPhase","switch_cover","C.card ≤","C.card <"),
    ("wrong schedule size","LinkBridge","erdos_719_switches","Schedule r","Schedule (r+1)"),
    ("wrong simplex order","LinkBridge","erdos_719_switches","simplices H r","simplices H (r+1)"),
    ("strict decomposition bound","LinkBridge","erdos_719_switches","D.card ≤","D.card <"),
    ("wrong uniformity","LinkBridge","erdos_719_switches","H.IsUniform r","H.IsUniform (r+1)"),
    ("smaller face in twin test","LinkBridge","erdos_719_twin","Twin r","Twin (r-1)"),
    ("test only the packing","LinkBridge","erdos_719_twin","Twin r (simplices H r)","Twin r M"),
    ("wrong forbidden order","LinkBridge","erdos_719_twin","n r (r + 1)","n r (r + 2)"),
    ("wrong input for weights","LinkLoad","Load.hereditary","Load k F D w","Load k P D w"),
    ("wrong family for marking","LinkLoad","Load.hereditary","Marking k Q P b","Marking k F Q b")
]


def run(path, change):
    text = header
    regions = []
    for i, (label, module, name, old, new) in enumerate(cases):
        source = (formal / (module + ".lean")).read_text()
        block = source.split("theorem " + name + " ", 1)[1].split("\n\n", 1)[0]
        if block.count(old) != 1:
            raise ValueError(f"{label} changed upstream")
        body = block.replace(old, new) if change else block
        text += f"\ntheorem control_{i} " + body + "\n"
        last = text.count("\n")
        start = last - body.split(":= by\n", 1)[1].count("\n") - 1
        anchor = text.splitlines()[start - 1].rindex("by")
        regions.append((label, (start, anchor), (last + 1, 0)))
    path.write_text(text + "\nend Sauer.Switches\n")
    cmd = ["lake", "env", "lean", "-j1", str(path.relative_to(formal))]
    result = sp.run(cmd, cwd=formal, text=True, capture_output=True)
    log = result.stdout + result.stderr
    if not change:
        if result.returncode:
            raise RuntimeError(log)
        print(f"Accepted {len(regions)} unchanged copies.", flush=True)
        return
    if result.returncode != 1 or any(term in log.lower() for term in
            ["unknown module", "unknown identifier", "unexpected token", "unexpected end",
             "invalid field", "maximum recursion", "maximum number of heartbeats", "out of memory"]):
        raise RuntimeError(log)
    errors = [(int(x), int(y)) for x, y in re.findall(r"Negative.lean:(\d+):(\d+): error", log)]
    for label, first, last in regions:
        if not any(first <= x < last for x in errors):
            raise RuntimeError(f"No proof error for {label}.\n{log}")
        print(f"Rejected edit to {label} as expected.", flush=True)
    if any(not any(first <= x < last for _, first, last in regions) for x in errors):
        raise RuntimeError(log)


with TemporaryDirectory(dir=formal) as folder:
    file = Path(folder) / "Negative.lean"
    run(file, False)
    run(file, True)
