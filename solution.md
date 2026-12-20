# Brick wall (A395531): the solution

_The text below was written by Claude Opus 5.5 and is copied without change from the original attempt._

## The idea of the proof

The free length on top of each row is a countdown timer. Bricks go up the rows in passes.
A pass of length p resets timer p and decreases all shorter timers by one.
Between row m and row a(m), each older timer fires exactly one time. The formula is then a simple sum.

## How to read the Lean file

| Lines | Content |
|---|---|
| 19-37 | The rules of the wall: `Fits`, `search`, `width`, `row`, `Leftmost` |
| `row_spec` | Check that each brick goes on the highest row where it fits |
| `pass_gaps` | The countdown rule |
| `Phase`, `phase_step`, `phase_end` | The count between row m and row a(m) |
| `main` | The sequence exists, it is unique, and the conjecture is true |

To check it, paste `Proof.lean` into live.lean-lang.org, or run `lean Proof.lean` with Lean 4.29.
