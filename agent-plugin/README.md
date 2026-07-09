# Econlib Tools

A plugin for proving theorems in **Lean 4 + [Econlib](https://github.com/danlyng/Econlib)** with a
coding agent. It bundles:

- **`econlib-proving`** — a search-first, fast-feedback skill for stating theorems faithfully and
  building proofs against the Lean elaborator.
- **`econlib-search`** — an MCP server exposing `loogle` (type- and pattern-shaped) and `search`
  (semantic) tools over both Econlib and Mathlib.

Works with **Claude Code** and **Codex**. The search server is also usable directly from any
MCP-capable client.

## Install

### Claude Code

Point Claude Code at this directory with `--plugin-dir` (the folder containing `.claude-plugin/`).
The flag applies for the session:

```bash
claude --plugin-dir ./agent-plugin
```

This registers the `econlib-proving` skill and the `econlib-search` MCP server. If you edit the
plugin mid-session, run `/reload-plugins` to pick up the changes.

### Codex

Register this directory as a local source, then install `econlib-tools`:

```bash
codex plugin marketplace add ./agent-plugin
codex plugin add econlib-tools
```

You can also run `codex`, open `/plugins`, install `econlib-tools`, and toggle it on. Installing
enables the bundled skill; the `econlib-search` MCP server is picked up from the plugin's config.

### MCP server only

To use search without the plugin, add the HTTP endpoint directly:

```
https://mcp.lean4.party/mcp
```

## Using it well

Agents are most reliable when the **ask is precise**. Before handing off a proof, say exactly what
statement you want and how it fits into your model — the exact hypotheses and conclusion, both
directions of an iff, uniqueness rather than mere existence, the full statement of any named
theorem. A vague request produces a theorem that looks right but proves something weaker.

See the [full guide](https://lean4.party/agents) for more.

## Links

- Guide: <https://lean4.party/agents>
- Econlib source: <https://github.com/danlyng/Econlib>
