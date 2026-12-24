# Working in AlphaCentauri

The contract for AI agents working in this repository. [`README.md`](README.md) says what the project is.

## Directions

The directions in [autoreview](https://github.com/FormalizedFormalLogic/autoreview) are binding here. Before writing Lean code, refactoring, reviewing, or opening a pull request, read its [`AGENTS.md`](https://github.com/FormalizedFormalLogic/autoreview/blob/main/AGENTS.md), which says which files your task needs, and then those files in full. Where they disagree with this file, this file wins.

If they are not available as a local checkout, clone the repository outside this project. If you cannot reach it, say so instead of guessing what it says.

## Setup

Proof work uses the `lean4` plugin (marketplace `lean4-skills`, providing `/lean4:autoprove` etc.)
and the `lean-lsp` MCP server (defined in `.mcp.json`; requires `uv` and `ripgrep`):

```
/plugin marketplace add cameronfreer/lean4-skills
/plugin install lean4@lean4-skills
```

This file is the only instruction file here; no `CLAUDE.md` is checked in. Claude Code reads
`AGENTS.md` through its built-in `agents-md` plugin, whose default mode steps in only for a project
with no instruction file of its own — a `CLAUDE.md`, `.claude/CLAUDE.md` or `CLAUDE.local.md`
anywhere from the filesystem root down to the working directory makes it stand down and leaves this
file unread; never create one of them.

## Particular to AlphaCentauri

- **Code goes only in `AlphaCentauri/` and `AlphaCentauri.lean`**, the root module. `.github/`, `lakefile.toml`, `Justfile`, `lefthook.yml`, `README.md` and `AGENTS.md` are human-owned.
- **Directories**: `AlphaCentauri/InterpretabilityLogic/`, a directory Foundation used to have, and the generators are the only exceptions to mirroring Foundation's.
- **Generic material**: what is destined for Foundation goes to the mirrored path of the file it belongs with. `AlphaCentauri/ToMathlib/` stands in for Foundation's `Vorspiel` and takes what mentions no notion of Foundation.
- **Search before defining**: Foundation and Mathlib.
- **Before a pull request**, build with `lake build AlphaCentauri --wfail`.
- **The pre-push hook** runs the checks of CI. Install it once per clone with `just hooks` (needs [lefthook](https://lefthook.dev)).
