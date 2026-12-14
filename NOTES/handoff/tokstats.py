"""Summarize token usage of subagent transcripts (JSONL) without printing their content."""
import json, sys, glob, os, re
from collections import Counter, defaultdict

files = sorted(glob.glob(sys.argv[1]), key=os.path.getmtime)[-int(sys.argv[2]):]
tot = Counter()
by_tool_chars = Counter()
by_tool_calls = Counter()
read_targets = Counter()
bash_kinds = Counter()
per_agent = []
for f in files:
    a = Counter()
    pending = {}
    turns = 0
    with open(f) as fh:
        for line in fh:
            try:
                d = json.loads(line)
            except Exception:
                continue
            m = d.get("message") or {}
            if d.get("type") == "assistant":
                u = m.get("usage") or {}
                turns += 1
                for k in ("input_tokens", "cache_creation_input_tokens", "cache_read_input_tokens", "output_tokens"):
                    a[k] += u.get(k, 0) or 0
                for c in m.get("content") or []:
                    if isinstance(c, dict) and c.get("type") == "tool_use":
                        name = c.get("name")
                        inp = c.get("input") or {}
                        if name == "Bash":
                            cmd = inp.get("command", "")
                            kind = ("build" if "lake-capped" in cmd else
                                    "sed/cat read" if re.search(r"\b(sed -n|cat |head|tail)\b", cmd) else
                                    "grep" if "grep" in cmd else
                                    "git/gh" if re.search(r"\b(git|gh)\b", cmd) else "other")
                            pending[c["id"]] = ("Bash:" + kind, None)
                        elif name == "Read":
                            pending[c["id"]] = ("Read", os.path.basename(inp.get("file_path", "?")))
                        else:
                            pending[c["id"]] = (name, None)
            elif d.get("type") == "user":
                for c in m.get("content") or [] if isinstance(m.get("content"), list) else []:
                    if isinstance(c, dict) and c.get("type") == "tool_result":
                        key, tgt = pending.get(c.get("tool_use_id"), ("?", None))
                        content = c.get("content")
                        n = len(json.dumps(content)) if content is not None else 0
                        by_tool_chars[key] += n
                        by_tool_calls[key] += 1
                        if tgt:
                            read_targets[tgt] += n
    per_agent.append((os.path.basename(f)[6:14], turns, a))
    tot.update(a)

print("per agent: id turns  fresh_in  cache_write  cache_read  output")
for i, t, a in per_agent:
    print(f"{i} {t:4d} {a['input_tokens']:9d} {a['cache_creation_input_tokens']:11d} {a['cache_read_input_tokens']:11d} {a['output_tokens']:8d}")
print("TOTAL", {k: v for k, v in tot.items()})
n = len(per_agent)
print(f"mean per agent: cache_read {tot['cache_read_input_tokens']//n}, cache_write {tot['cache_creation_input_tokens']//n}, output {tot['output_tokens']//n}, turns {sum(t for _,t,_ in per_agent)//n}")
print("\ntool results (chars, calls):")
for k, v in by_tool_chars.most_common(14):
    print(f"  {k:22s} {v:9d} chars  {by_tool_calls[k]:4d} calls  {v//max(1,by_tool_calls[k]):6d}/call")
print("\nRead targets (chars):")
for k, v in read_targets.most_common(12):
    print(f"  {k:40s} {v:8d}")
