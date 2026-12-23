---
title: "Read the module header before recovering Lean commands"
date: 2026-12-23
tags: [lean, header, scope]
---

# Read the module header before recovering Lean commands

Commands and metadata after a final import were interpreted as additional module names. A nonimported since.lean could alter a score by 30 points. Read one qualified identifier after each import, end each quoted component at its closing bracket, and consume modifiers only with the entire import. Test against Lean.Parser.parseHeader, first-body holes, colliding filenames and duplicate locations.
