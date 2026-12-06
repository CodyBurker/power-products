import PowerProducts.CubeCert

/-!
# Compact certificate data

Certificates for `n > 1000` are stored as bit-packed `Nat` literals and decoded here.  The
generator is `scripts/cube_pack.py`; it is untrusted, and the kernel checks every use.

Layout of the packed gadget data (least significant field first):

* one 7-rough column pair `(R0, R1)` is shared by a run of consecutive gadgets; only the run
  lengths are stored, the rough values are recomputed by `nextRough` from 11;
* each gadget stores `ia` (index of `a` in the 7-smooth table), `d1 = iau - ia`,
  `d2 = iav - ia`, `alpha`, `beta - alpha - 1`, `gamma - beta - 1`;
* `e` is stored as its first value followed by deltas;
* repaired pairs are stored as `(base, exponent)` values.

`P0, P1, Q0, Q1` are recomputed from `a, au, av` (with `Q0 = gcd a au`), and the base cube
values follow from `R0, R1`.  Nothing in the packed data is trusted: the assembled lists are
checked by `fastPermCheck` and by `decide` on the repaired part.
-/

set_option maxRecDepth 100000

namespace PowerProducts

/-- The 7-smooth numbers up to 20000, in increasing order (enough for `n <= 10000`). -/
def smoothTable : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14,
    15, 16, 18, 20, 21, 24, 25, 27, 28, 30, 32, 35,
    36, 40, 42, 45, 48, 49, 50, 54, 56, 60, 63, 64,
    70, 72, 75, 80, 81, 84, 90, 96, 98, 100, 105, 108,
    112, 120, 125, 126, 128, 135, 140, 144, 147, 150, 160, 162,
    168, 175, 180, 189, 192, 196, 200, 210, 216, 224, 225, 240,
    243, 245, 250, 252, 256, 270, 280, 288, 294, 300, 315, 320,
    324, 336, 343, 350, 360, 375, 378, 384, 392, 400, 405, 420,
    432, 441, 448, 450, 480, 486, 490, 500, 504, 512, 525, 540,
    560, 567, 576, 588, 600, 625, 630, 640, 648, 672, 675, 686,
    700, 720, 729, 735, 750, 756, 768, 784, 800, 810, 840, 864,
    875, 882, 896, 900, 945, 960, 972, 980, 1000, 1008, 1024, 1029,
    1050, 1080, 1120, 1125, 1134, 1152, 1176, 1200, 1215, 1225, 1250, 1260,
    1280, 1296, 1323, 1344, 1350, 1372, 1400, 1440, 1458, 1470, 1500, 1512,
    1536, 1568, 1575, 1600, 1620, 1680, 1701, 1715, 1728, 1750, 1764, 1792,
    1800, 1875, 1890, 1920, 1944, 1960, 2000, 2016, 2025, 2048, 2058, 2100,
    2160, 2187, 2205, 2240, 2250, 2268, 2304, 2352, 2400, 2401, 2430, 2450,
    2500, 2520, 2560, 2592, 2625, 2646, 2688, 2700, 2744, 2800, 2835, 2880,
    2916, 2940, 3000, 3024, 3072, 3087, 3125, 3136, 3150, 3200, 3240, 3360,
    3375, 3402, 3430, 3456, 3500, 3528, 3584, 3600, 3645, 3675, 3750, 3780,
    3840, 3888, 3920, 3969, 4000, 4032, 4050, 4096, 4116, 4200, 4320, 4374,
    4375, 4410, 4480, 4500, 4536, 4608, 4704, 4725, 4800, 4802, 4860, 4900,
    5000, 5040, 5103, 5120, 5145, 5184, 5250, 5292, 5376, 5400, 5488, 5600,
    5625, 5670, 5760, 5832, 5880, 6000, 6048, 6075, 6125, 6144, 6174, 6250,
    6272, 6300, 6400, 6480, 6561, 6615, 6720, 6750, 6804, 6860, 6912, 7000,
    7056, 7168, 7200, 7203, 7290, 7350, 7500, 7560, 7680, 7776, 7840, 7875,
    7938, 8000, 8064, 8100, 8192, 8232, 8400, 8505, 8575, 8640, 8748, 8750,
    8820, 8960, 9000, 9072, 9216, 9261, 9375, 9408, 9450, 9600, 9604, 9720,
    9800, 10000, 10080, 10125, 10206, 10240, 10290, 10368, 10500, 10584, 10752, 10800,
    10935, 10976, 11025, 11200, 11250, 11340, 11520, 11664, 11760, 11907, 12000, 12005,
    12096, 12150, 12250, 12288, 12348, 12500, 12544, 12600, 12800, 12960, 13122, 13125,
    13230, 13440, 13500, 13608, 13720, 13824, 14000, 14112, 14175, 14336, 14400, 14406,
    14580, 14700, 15000, 15120, 15309, 15360, 15435, 15552, 15625, 15680, 15750, 15876,
    16000, 16128, 16200, 16384, 16464, 16800, 16807, 16875, 17010, 17150, 17280, 17496,
    17500, 17640, 17920, 18000, 18144, 18225, 18375, 18432, 18522, 18750, 18816, 18900,
    19200, 19208, 19440, 19600, 19683, 19845, 20000]

/-- The `i`-th entry of `smoothTable` (0 if out of range, which never happens). -/
def smoothAt (i : Nat) : Nat := smoothTable.getD i 0

/-- `k` is 7-rough: not divisible by 2, 3, 5 or 7. -/
def certDecodeRough7 (k : Nat) : Bool :=
  k % 2 != 0 && k % 3 != 0 && k % 5 != 0 && k % 7 != 0

/-- Least 7-rough number `>= j`, searching at most 64 steps (the gaps are at most 10). -/
def nextRoughGo (j : Nat) : Nat → Nat
  | 0 => j
  | f + 1 => if certDecodeRough7 j then j else nextRoughGo (j + 1) f

/-- Least 7-rough number strictly greater than `k`. -/
def nextRough (k : Nat) : Nat := nextRoughGo (k + 1) 64

/-- Split the low `w` bits off `x`. -/
def takeField (x w : Nat) : Nat × Nat := (x &&& (2 ^ w - 1), x >>> w)

/-- Read `n` fields of width `w`, least significant first. -/
def readFields (x w : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => (x &&& (2 ^ w - 1)) :: readFields (x >>> w) w n

/-- The six packed fields of one cube gadget. -/
abbrev GadgetFields := Nat × Nat × Nat × Nat × Nat × Nat

/-- Read `k` gadgets, six fields each. -/
def readGadgets (x w0 w1 w2 wa wb wg : Nat) : Nat → List GadgetFields
  | 0 => []
  | k + 1 =>
    let p1 := takeField x w0
    let p2 := takeField p1.2 w1
    let p3 := takeField p2.2 w2
    let p4 := takeField p3.2 wa
    let p5 := takeField p4.2 wb
    let p6 := takeField p5.2 wg
    (p1.1, p2.1, p3.1, p4.1, p5.1, p6.1) ::
      readGadgets p6.2 w0 w1 w2 wa wb wg k

/-- Read `k` pairs of fields of width `w`. -/
def readPairs (x w : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 =>
    let p1 := takeField x w
    let p2 := takeField p1.2 w
    (p1.1, p2.1) :: readPairs p2.2 w k

/-- Cumulative sums of a list of deltas, starting from `x`. -/
def cumulate (x : Nat) : List Nat → List Nat
  | [] => []
  | d :: ds => let y := x + d; y :: cumulate y ds

/-- First exponent (absolute) followed by deltas. -/
def readEs (x ew dw K : Nat) : List Nat :=
  let e0 := x &&& (2 ^ ew - 1)
  e0 :: cumulate e0 (readFields (x >>> ew) dw (K - 1))

/-- The `(R0, R1)` pairs of the runs, expanded to one pair per run entry. -/
def expandRuns (k : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | n :: ns =>
    List.replicate n (k, nextRough k) ++
      expandRuns (nextRough (nextRough k)) ns

/-- Rebuild one `CubeParams` from its six packed fields, its rough pair and its exponent. -/
def mkCube (k1 k2 : Nat) (f : GadgetFields) (e : Nat) : CubeParams :=
  let (ia, d1, d2, al, db, dg) := f
  let a := smoothAt ia
  let au := smoothAt (ia + d1)
  let av := smoothAt (ia + d2)
  let Q0 := Nat.gcd a au
  let P0 := a / Q0
  let P1 := au / Q0
  let Q1 := av / P0
  let be := al + db + 1
  let ga := be + dg + 1
  { C := 1, P0 := P0, P1 := P1, Q0 := Q0, Q1 := Q1, R0 := k1, R1 := k2,
    e := e, α := al, β := be, γ := ga }

/-- Zip rough pairs, gadget fields and exponents into `CubeParams`. -/
def mkCubes : List (Nat × Nat) → List GadgetFields → List Nat → List CubeParams
  | (k1, k2) :: ks, f :: fs, e :: es => mkCube k1 k2 f e :: mkCubes ks fs es
  | _, _, _ => []

/-- Assemble the cube-gadget part of a certificate from packed data. -/
noncomputable def packedCubes (runs : Nat) (cw nr : Nat) (g : Nat) (w0 w1 w2 wa wb wg K : Nat)
    (e : Nat) (ew dw : Nat) : List CubeParams :=
  mkCubes (expandRuns 11 (readFields runs cw nr))
    (readGadgets g w0 w1 w2 wa wb wg K) (readEs e ew dw K)

/-- Assemble one side of the repaired leftover. -/
noncomputable def packedPairs (x w n : Nat) : List (Nat × ℕ) := readPairs x w n

/-! ## Sanity checks of the decoder primitives -/

example : smoothAt 0 = 1 := by decide
example : smoothAt 5 = 6 := by decide
example : nextRough 13 = 17 := by decide
example : nextRough 19 = 23 := by decide
example : readFields (0b110101) 2 3 = [1, 1, 3] := by decide
example : expandRuns 11 [2, 1] = [(11, 13), (11, 13), (17, 19)] := by decide

end PowerProducts
