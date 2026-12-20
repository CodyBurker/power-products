import PowerProducts

/-!
Agent DS (exp/beauty-ds): the solution that the rules of candidate SS give at n = 32 (N = 64),
checked by the kernel against the ORIGINAL specification.  Scratch file, not part of the library:
`lake env lean research/beautiful/ds/Example32.lean`.

What is checked here: the displayed pairs are a `Solution 32`.  What is NOT checked in Lean: that
the general rules of SS produce these pairs (that is `ss.py` / `example.py 32`, TESTED).

Tiles (one per column of odd part k; L/R = side):
  slide   17 + 25 = 42, 19 + 27 = 46, 21 + 29 = 50, 23 + 31 = 54      (columns 15, 13, 11, 9)
  five    33 + 35 + 37 = 47 + 58                                      (column 3)
  six     38 + 39 + 43 = 34 + 41 + 45                                 (column 1, cells 2..64)
  quads   49 + 55 = 51 + 53,  57 + 63 = 59 + 61                       (columns 5, 7)
  loose   1 ^ 62
-/
open PowerProducts

def ss32 : Solution 32 where
  lhs := [(1, 62), (4, 41), (16, 34), (32, 45), (6, 33), (12, 35), (24, 37), (5, 49), (40, 55),
          (14, 59), (28, 61), (18, 54), (22, 50), (13, 19), (52, 27), (30, 42)]
  rhs := [(2, 39), (8, 38), (64, 43), (3, 47), (48, 58), (10, 53), (20, 51), (7, 57), (56, 63),
          (9, 23), (36, 31), (11, 21), (44, 29), (26, 46), (15, 17), (60, 25)]
  valid := by decide
  eqProd := by decide

#print axioms ss32
