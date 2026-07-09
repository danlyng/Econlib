---
name: "econlib-proving"
description: "Lean 4 + Econlib theorem proving workflow. Use this skill when working with Lean proofs with Econlib as a dependency."
---

# Theorem Proving in Lean4 and Econlib

This skill helps you build models and prove theorems about economics and political science in Lean 4. The guiding principle is **fast feedback**: rather than one-shot a complicated proof, incrementally build it up by stating smaller lemmas and discharging them with checks from the Lean elaborator. Every step you take should be checked against the elaborator before the next step.

## Before You Start

* Verify that the `econlib-search` MCP server is available.
* Sketch the mathematics of the proof before formalizing. Make sure you understand *precisely* the claim you are trying to prove and ensure that the shape of the statement is semantically accurate. Most lean4 errors are SEMANTIC (theorems that suggest one conclusion but actually prove a weaker one). Avoid this mistake up front by pinning down the statement shape.
* Search for existing infrastructure and declarations. Econlib is a large library of existing mathematical and economic infrastructure that is already available. Be sure you are not duplicating effort by searching the repository carefully for intermediate lemmas or mathematical facts that will be useful. 

## Workflow

1. **Search before you write.** The MCP server `econlib-search` includes two search tools: `loogle` for type-shaped search and `search` for semantic search. Both search over BOTH Mathlib and Econlib. You may also `grep` over `GLOSSARY.md` in the econlib checkout (see `.lake/packages/econlib`).
2. **State the theorem first.** Write the theorem signature and confirm the statement is faithful to the request. Make sure:
  * The theorem is *complete*. If asked to prove an iff, ensure both directions are present. If a uniqueness claim is made, ensure that you demonstrate uniqueness, not just existence. 
  * The theorem is *semantically correct*. If a hostile reviewer read the name and docstring of the theorem, would they agree it has been formalized in full?
  * The theorem is *not vacuous*. The hypotheses should be jointly satisfiable.
  * If you are asked to prove a named, well-known theorem, be especially careful that your encoding correctly reflects the *entire* theorem.
3. **Write the scaffold**. Compose the proof skeleton as a sequence of `have ... := by sorry` and sublemmas. The skeleton tells you whether the *decomposition* is sound before you commit time to the leaves. If the skeleton's final step doesn't close the goal even with all `have`s admitted, the decomposition is wrong — fix that before going deeper.
4. **Discharge `sorry`s in order of risk.** Pick the hardest-looking sublemma first. If that one turns out to be false or unprovable as stated, it us better to discover that early.
5. Once you are done, **confirm the full build** using `lake build`.

## Guidelines

### Use `lake build` and `lake env lean` as the builder and typechecking tool
Use `lake build` or `lake env lean` to quickly typecheck and inspect goal state.

### Write good proof scaffolds
Proof scaffolds are intended to ensure that the pieces of the intended proof strategy compose as you expect. Scaffolds should be detailed and not handwave steps: It is better to catch issues early than have to work around them once tactics are being written.

When writing scaffolds, first write the headline theorem with a series of `have` statements with sorry bodies. Then write the necessary lemmas, also with `sorry` bodies. Declarations (theorems, lemmas, defs, structures, etc) should be named according to Mathlib convention; avoid eponymous names unless it is well-justified.

## Econlib Tour
