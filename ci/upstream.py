"""Upstream comparison and verification of axiom reports for the main results."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess as sp

root = Path(__file__).resolve().parents[1]
formal = root / "formal"
rev = "7f9b65c76dcfa68df420cf2418345bcdad40c19d"
upstream = {
    "FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean":
    "0823fba654c8fd849c821338e6624aefac6935a92836523dde9eb6524874949a",
    "FormalConjectures/ErdosProblems/719.lean":
    "7aa1bb617ff3de9f3a68e6f2e91e5055acd2eecced677628f341a342130f18d5",
}
reports = {
    "Sauer.MaximalSize.hit",
    "Sauer.Packed.add",
    "Sauer.Pays.mono",
    "Sauer.Private.clear",
    "Sauer.Private.eq",
    "Sauer.Private.meet",
    "Sauer.Private.share",
    "Sauer.Private.unique",
    "Sauer.Small.Apart.combine",
    "Sauer.Small.Apart.disjoint",
    "Sauer.Small.Apart.mono",
    "Sauer.Small.FourBound.components",
    "Sauer.Small.Paid.combine",
    "Sauer.Small.pack_glue",
    "Sauer.Switches.Gate.touch",
    "Sauer.Switches.Light.one",
    "Sauer.Switches.Load.capacity",
    "Sauer.Switches.Load.hereditary",
    "Sauer.Switches.Marking.cost",
    "Sauer.Switches.Marking.move",
    "Sauer.Switches.Marking.origin",
    "Sauer.Switches.Marking.pays_self",
    "Sauer.Switches.Marking.phase",
    "Sauer.Switches.Marking.restrict",
    "Sauer.Switches.Marking.start",
    "Sauer.Switches.Marking.total",
    "Sauer.Switches.Marking.unique_alt",
    "Sauer.Switches.Price.buy",
    "Sauer.Switches.Price.le",
    "Sauer.Switches.Schedule.pay",
    "Sauer.Switches.Short.separate",
    "Sauer.Switches.Short.step",
    "Sauer.Switches.Twin.count",
    "Sauer.Switches.Twin.escape",
    "Sauer.Switches.assign",
    "Sauer.Switches.at_core",
    "Sauer.Switches.at_one_tip",
    "Sauer.Switches.combine",
    "Sauer.Switches.core_mono",
    "Sauer.Switches.core_size",
    "Sauer.Switches.discount",
    "Sauer.Switches.enough",
    "Sauer.Switches.erdos_719_of_schedule",
    "Sauer.Switches.erdos_719_switches",
    "Sauer.Switches.erdos_719_twin",
    "Sauer.Switches.fractional",
    "Sauer.Switches.individual",
    "Sauer.Switches.lift_pack",
    "Sauer.Switches.lift_sub",
    "Sauer.Switches.lift_touch",
    "Sauer.Switches.miss_core",
    "Sauer.Switches.mono",
    "Sauer.Switches.not_paid",
    "Sauer.Switches.owner",
    "Sauer.Switches.payment_cost",
    "Sauer.Switches.payment_size",
    "Sauer.Switches.schedule_cover",
    "Sauer.Switches.smallest",
    "Sauer.Switches.sparse_conclusion",
    "Sauer.Switches.sparse_of_twin",
    "Sauer.Switches.sparse_price",
    "Sauer.Switches.switch_cover",
    "Sauer.Switches.twin_cover",
    "Sauer.Switches.untouched",
    "Sauer.Touch.common",
    "Sauer.Touch.keep",
    "Sauer.Touch.side",
    "Sauer.Touch.symm",
    "Sauer.Touch.unique",
    "Sauer.after_cover",
    "Sauer.erdos_719_of_cover",
    "Sauer.in_contact",
    "Sauer.long_contact",
    "Sauer.mark_sub",
    "Sauer.marked",
    "Sauer.mem_overlap",
    "Sauer.pack_exists",
    "Sauer.partition_of_packing",
    "Sauer.self_touch",
    "Sauer.simplex",
    "Sauer.touching_face",
    "Sauer.vanish",
}


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def extract(text, pat):
    m = re.search(pat, text, re.S)
    require(m, "Pattern missing: " + pat)
    return m[1]


def compare(directory):
    data = {}
    for path, digest in upstream.items():
        name = path.split("/")[-1]
        if directory is not None:
            raw = (directory/name).read_bytes()
        else:
            url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{rev}/{path}"
            raw = sp.check_output(["curl", "-fsSL", "--retry", "4", "--max-time", "75", url])
        require(hashlib.sha256(raw).hexdigest() == digest, f"Unexpected upstream {name}")
        data[name] = raw.decode()
    local = (formal/"Statement.lean").read_text()
    for name in ("IsUniform", "ContainsCompleteHypergraph", "IsCompleteHypergraphDecomposition",
                 "extremalNumber", "cliqueExtremalNumber"):
        pattern = r"(?m)^((?:noncomputable )?def " + name + r" .*?)\n\n"
        require(extract(local, pattern) == extract(data["Finite.lean"], pattern), name)
    def statement(text, name):
        return " ".join(extract(text, r"theorem "+name+r" :(.*?) := by").split())
    stmt = statement(data["719.lean"], "erdos_719")
    prefix = "∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),"
    require(stmt.startswith(prefix), "Unexpected upstream quantifiers")
    body = stmt[len(prefix):]

    source = (formal / "LinkBridge.lean").read_text()
    for target,condition in [
            ("erdos_719_switches"," Schedule r (simplices H r) →"),
            ("erdos_719_twin"," (∃ M, MaximalSize (simplices H r) M ∧ ∀ U ∈ M, ∃ B D, Twin r (simplices H r) U B D) →")]:
        require(statement(source,target) == prefix + condition + body, "Condition or restricted conclusion changed")
        print(f"Five definitions and the restricted #719 conclusion match Formal Conjectures at {rev}.")
        print("Inserted hypothesis only:", condition.strip())

def audit(log):
    actual = set()
    for line in log.read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        if not m:
            require(not line.strip(), "Unparsed axiom report: " + line)
            continue
        actual.add(m[1])
        used = set(m[3].split(", ")) if m[3] else set()
        require(used <= {"propext", "Classical.choice", "Quot.sound"}, line)
    require(actual == reports, f"Unexpected or missing reports {actual ^ reports}")
    print(f"{len(actual)} reports checked. Only standard axioms.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", action="store_true")
    parser.add_argument("--source-dir", type=Path)
    parser.add_argument("--axioms", type=Path)
    args = parser.parse_args()
    if args.upstream or args.source_dir:
        compare(args.source_dir)
    if args.axioms:
        audit(args.axioms)
    if not any((args.upstream, args.source_dir, args.axioms)):
        parser.error("Choose --upstream, --source-dir or --axioms.")
