#!/usr/bin/env python3
# usage: lean436_export_cone_check_v2.py EXPORT REQUESTED_FILE
# Reconstructs declaration names from a lean4export NDJSON file and checks that every requested
# fully qualified name is the name of a declaration entry (def/thm/axiom/opaque/inductive/quot).
import json, sys
exp, req = sys.argv[1], sys.argv[2]
names = {0: ""}
decl_names = set()
ndecl = 0
with open(exp, encoding="utf-8") as fh:
    for line in fh:
        line = line.strip()
        if not line:
            continue
        try:
            o = json.loads(line)
        except Exception:
            continue
        if "str" in o and "in" in o:
            v = o["str"]
            strs_pre = names.get(v["pre"], "")
            names[o["in"]] = strs_pre + "." + v["str"] if v["pre"] else v["str"]
        elif "num" in o and "in" in o:
            v = o["num"]
            pre = names.get(v["pre"], "")
            names[o["in"]] = pre + "." + str(v["i"]) if v["pre"] else str(v["i"])
        else:
            for k in ("def", "thm", "axiom", "opaque", "inductive", "quot"):
                if k in o:
                    v = o[k]
                    ndecl += 1
                    if k == "inductive":
                        for t in v.get("types", []):
                            decl_names.add(names.get(t.get("name"), "?"))
                    else:
                        decl_names.add(names.get(v.get("name"), "?"))
requested = [l.strip() for l in open(req, encoding="utf-8") if l.strip()]
missing = [r for r in requested if r not in decl_names]
print(json.dumps({"export_decl_entries": ndecl, "requested": len(requested),
                  "requested_present": len(requested) - len(missing), "missing": missing}, allow_nan=False))
sys.exit(0 if requested and not missing else 1)
