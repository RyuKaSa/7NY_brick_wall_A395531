# Verification

## Level 1: Lean kernel

- **Status:** passed, 2026-12-21. `lean proof/Proof.lean`, Lean 4.29.0, core library only, about 25 s.
- **Output:**
```
[1, 1, 2, 1, 1, 2, 3, 1]
20
'Bricks.udovenko' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bricks.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```
The first two lines are small tests (`#eval`): the rows of bricks 1 to 8, and the width of row 1 after 8 bricks.
- **Search of the file:** no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern` or `unsafe`.
- The original material had no `lean-toolchain` file. This repo adds one (`leanprover/lean4:v4.29.0`); the proof file is unchanged.

## Level 2: statement fidelity (Claude, AI review, light check)

- **Status:** passed, 2026-12-21.
- The model (`Fits`, `search`, `width`, `row`, `Leftmost`, lines 19-37) places each brick on the highest row whose bricks below cover its full length (or on the ground), as in the definition of OEIS A395531. `Leftmost n b` says that brick b is the first brick of row n.
- `Bricks.main` proves that a(n) exists and is unique, and that a(a(m)) = a(m)(a(m)+3)/2 − m for every m ≥ 1. This is the conjecture in the entry, with n = a(m).

## Level 3: human review (RyuKaSa)

- **Status:** not yet.
