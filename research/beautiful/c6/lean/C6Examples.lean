import PowerProducts

/-!
# C6 — kernel-checked worked examples of the FREE COLUMN candidate (Agent C, adjustment 6)

GENERATED from `scripts/build_fc.py` (rules of `CANDIDATE_FREE_COLUMN.md` §2, no search). Each is a
`Solution n` of the immutable specification, checked by `decide` (kernel only).
* n = 39 (d = 0): crumbs 77, 62, 58 on the cells 1, 2, 4.
* n = 38 (d = +1): 64 = 2^t is a crumb; column 1 holds crumbs only.
* n = 53 (d = −1): the square (p²)^n = p^(2n).
These certify the three displayed examples, not the construction.
-/

set_option maxRecDepth 100000

namespace PowerProducts.C6

open PowerProducts

/-- FREE COLUMN, n = 39: crumbs [77, 62, 58]. -/
def fc39 : Solution 39 where
  lhs := [(1, 77), (3, 54), (4, 58), (5, 33), (8, 69), (11, 31), (12, 21), (14, 53), (15, 27), (18, 57), (26, 74), (28, 51), (34, 66), (36, 63), (38, 65), (40, 39), (44, 47), (48, 46), (60, 43), (64, 73)]
  rhs := [(2, 62), (6, 50), (7, 49), (9, 59), (10, 37), (13, 29), (16, 67), (17, 25), (19, 23), (20, 35), (22, 78), (24, 71), (30, 70), (32, 75), (52, 45), (56, 55), (68, 41), (72, 61), (76, 42)]
  valid := by decide
  eqProd := by decide

/-- FREE COLUMN, n = 38: crumbs [73, 71, 65, 64, 62, 37]. -/
def fc38 : Solution 38 where
  lhs := [(1, 73), (2, 71), (4, 65), (6, 54), (7, 49), (10, 33), (11, 31), (15, 27), (16, 62), (17, 67), (18, 59), (20, 47), (24, 75), (26, 70), (36, 61), (38, 69), (44, 43), (56, 55), (60, 39)]
  rhs := [(3, 58), (5, 35), (8, 64), (9, 57), (12, 21), (13, 29), (14, 53), (19, 23), (22, 74), (28, 51), (30, 66), (32, 37), (34, 42), (40, 45), (48, 50), (52, 41), (68, 25), (72, 63), (76, 46)]
  valid := by decide
  eqProd := by decide

/-- FREE COLUMN, n = 53: crumbs [86, 51, 47], square (49, 53, 106). -/
def fc53 : Solution 53 where
  lhs := [(1, 86), (3, 79), (10, 78), (12, 74), (15, 39), (16, 99), (18, 43), (19, 35), (22, 67), (23, 31), (25, 29), (26, 75), (28, 102), (32, 105), (34, 94), (36, 65), (40, 97), (42, 54), (44, 73), (49, 53), (52, 95), (60, 59), (76, 55), (84, 33), (92, 58), (96, 83), (100, 62)]
  rhs := [(2, 51), (4, 47), (5, 82), (6, 81), (7, 106), (8, 103), (9, 45), (11, 71), (13, 77), (14, 41), (17, 37), (20, 27), (21, 87), (24, 70), (30, 98), (38, 90), (46, 89), (48, 85), (50, 91), (56, 61), (64, 101), (68, 57), (72, 63), (80, 66), (88, 69), (104, 93)]
  valid := by decide
  eqProd := by decide

end PowerProducts.C6

#print axioms PowerProducts.C6.fc39
#print axioms PowerProducts.C6.fc38
#print axioms PowerProducts.C6.fc53
