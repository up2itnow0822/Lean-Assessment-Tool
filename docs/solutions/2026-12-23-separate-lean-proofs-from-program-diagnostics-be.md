---
title: "Separate Lean proofs from program diagnostics before scoring"
date: 2026-12-23
tags: [lean, projection, regression]
---

# Separate Lean proofs from program diagnostics before scoring

Erasing whole tactic blocks can hide real data holes, while treating every tactic as code can grade a proof subgoal. Use Lean's final declaration type, original term ranges and each tactic's goal type. Retain data-producing blocks, remove proof contexts from diagnostics, and fingerprint the projected token neighborhood. Exercise paired proof edits through both CLI engines. Regression coverage lives in tests/test_boundaries.py.
