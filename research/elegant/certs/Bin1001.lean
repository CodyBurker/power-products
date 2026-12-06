import PowerProducts.Basic
import PowerProducts.CubeCert
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace PowerProducts.Elegant


open PowerProducts

/-- x^(t+2d) (r³x)^(t+d) = (rx)^(t+3d) (r²x)^t. -/
theorem gp_ap_balanced (x r t d : ℕ) :
    prodPow [(x, t + 2*d), (r^3 * x, t + d)] = prodPow [(r * x, t + 3*d), (r^2 * x, t)] := by
  simp only [prodPow_cons, prodPow_nil, mul_pow, pow_add, ← pow_mul]
  ring

/-- Multiplicative parallelogram x·r^{0,p,q,p+q} against additive a + δ{p,0,p+q,q}. -/
theorem parallelogram_balanced (x r p q a δ : ℕ) :
    prodPow [(x, a + p*δ), (x * r^(p+q), a + q*δ)] =
      prodPow [(x * r^p, a), (x * r^q, a + (p+q)*δ)] := by
  simp only [prodPow_cons, prodPow_nil, mul_pow, pow_add, ← pow_mul]
  ring

/-- Universal 3-gadget: x^(βe) (x r^(α+β))^(αe) = (x r^α)^((α+β)e). -/
theorem triple_balanced (x r α β e : ℕ) :
    prodPow [(x, β*e), (x * r^(α+β), α*e)] = prodPow [(x * r^α, (α+β)*e)] := by
  simp only [prodPow_cons, prodPow_nil, mul_pow, pow_add, ← pow_mul]
  ring

/-- Sum of the exponents attached to the key `k`. -/
def keySum (k : ℕ) (L : List (ℕ × ℕ)) : ℕ := ((L.filter (fun t => t.1 = k)).map Prod.snd).sum

theorem keySum_nil (k : ℕ) : keySum k [] = 0 := rfl

theorem keySum_cons (k a e : ℕ) (L : List (ℕ × ℕ)) :
    keySum k ((a, e) :: L) = (if a = k then e else 0) + keySum k L := by
  unfold keySum
  by_cases h : a = k
  · simp [h]
  · simp [h]

/-- Grouping: the product of `a^e` over a list equals the product over keys of `k^(keySum k)`. -/
theorem prod_pow_eq_keys (K : Finset ℕ) :
    ∀ L : List (ℕ × ℕ), (∀ t ∈ L, t.1 ∈ K) →
      (L.map (fun t => t.1 ^ t.2)).prod = ∏ k ∈ K, k ^ keySum k L
  | [], _ => by simp [keySum_nil]
  | (a, e) :: L, h => by
      have ha : a ∈ K := h (a, e) (by simp)
      have ih := prod_pow_eq_keys K L (fun t ht => h t (by simp [ht]))
      simp only [List.map_cons, List.prod_cons, keySum_cons, pow_add, Finset.prod_mul_distrib]
      rw [ih]
      congr 1
      rw [Finset.prod_eq_single a (fun k _ hk => by simp [Ne.symm hk]) (fun h' => absurd ha h')]
      simp

/-- Column split: `prodPow` of bases `k * 2^i` = (∏ k^e) * 2^(Σ i e). -/
theorem prodPow_column (L : List (ℕ × ℕ × ℕ)) :
    prodPow (L.map fun t => (t.1 * 2 ^ t.2.1, t.2.2)) =
      ((L.map fun t => (t.1, t.2.2)).map (fun t => t.1 ^ t.2)).prod *
        2 ^ (L.map fun t => t.2.1 * t.2.2).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
      obtain ⟨k, i, e⟩ := t
      simp only [List.map_cons, prodPow_cons, List.prod_cons, List.sum_cons, ih, mul_pow,
        pow_add, ← pow_mul]
      ring

/-- **Binary design lemma.** Bases are written `k * 2^i` (entries `(k, i, e)`). If for every
`k ≠ 1` the exponents attached to `k` have equal sums on both sides, and the 2-adic weighted
sums `Σ i·e` agree, then both sides have the same product. (No primality is used.) -/
theorem column_design_balanced (Lp Lm : List (ℕ × ℕ × ℕ))
    (hk : ∀ k, k ≠ 1 → keySum k (Lp.map fun t => (t.1, t.2.2)) =
      keySum k (Lm.map fun t => (t.1, t.2.2)))
    (h2 : (Lp.map fun t => t.2.1 * t.2.2).sum = (Lm.map fun t => t.2.1 * t.2.2).sum) :
    prodPow (Lp.map fun t => (t.1 * 2 ^ t.2.1, t.2.2)) =
      prodPow (Lm.map fun t => (t.1 * 2 ^ t.2.1, t.2.2)) := by
  rw [prodPow_column, prodPow_column, h2]
  congr 1
  set K : Finset ℕ := ((Lp ++ Lm).map Prod.fst).toFinset
  have hp : ∀ t ∈ Lp.map (fun t => (t.1, t.2.2)), t.1 ∈ K := by
    intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    simp [K]
    exact Or.inl ⟨u.2.1, u.2.2, hu⟩
  have hm : ∀ t ∈ Lm.map (fun t => (t.1, t.2.2)), t.1 ∈ K := by
    intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    simp [K]
    exact Or.inr ⟨u.2.1, u.2.2, hu⟩
  rw [prod_pow_eq_keys K _ hp, prod_pow_eq_keys K _ hm]
  apply Finset.prod_congr rfl
  intro k _
  by_cases h1 : k = 1
  · subst h1; simp
  · rw [hk k h1]

/-- The extra base of the n ≡ 1 (mod 4) fix splits: (a*b)^e = a^e * b^e. -/
theorem prodPow_mul_split (a b e : ℕ) : prodPow [(a * b, e)] = prodPow [(a, e), (b, e)] := by
  simp [mul_pow]


/-! ## Column-grouped certificates (linear-time checkable) -/

/-- A column: odd part `k` and entries `(i, e, side)`; base `k * 2^i`, exponent `e`. -/
abbrev Col := ℕ × List (ℕ × ℕ × Bool)

def colSide (b : Bool) (c : Col) : List (ℕ × ℕ) :=
  (c.2.filter (fun t => t.2.2 == b)).map fun t => (c.1 * 2 ^ t.1, t.2.1)

def sideList (b : Bool) (cols : List Col) : List (ℕ × ℕ) := cols.flatMap (colSide b)

def eSum (b : Bool) (es : List (ℕ × ℕ × Bool)) : ℕ :=
  ((es.filter (fun t => t.2.2 == b)).map fun t => t.2.1).sum

def iSumCol (b : Bool) (es : List (ℕ × ℕ × Bool)) : ℕ :=
  ((es.filter (fun t => t.2.2 == b)).map fun t => t.1 * t.2.1).sum

def iSum (b : Bool) (cols : List Col) : ℕ := (cols.map fun c => iSumCol b c.2).sum

def colOK (c : Col) : Bool := c.1 == 1 || eSum true c.2 == eSum false c.2

def designOK (cols : List Col) : Bool :=
  cols.all colOK && iSum true cols == iSum false cols

theorem prodPow_colSide (b : Bool) (k : ℕ) (es : List (ℕ × ℕ × Bool)) :
    prodPow (colSide b (k, es)) = k ^ eSum b es * 2 ^ iSumCol b es := by
  induction es with
  | nil => simp [colSide, eSum, iSumCol]
  | cons t es ih =>
      obtain ⟨i, e, c⟩ := t
      by_cases h : c = b
      · subst h
        simp only [colSide, eSum, iSumCol, List.filter_cons, beq_self_eq_true, ite_true,
          List.map_cons, prodPow_cons, List.sum_cons] at ih ⊢
        rw [ih, mul_pow, pow_add, pow_add, ← pow_mul]
        ring
      · have hb : (c == b) = false := by simpa using h
        simp only [colSide, eSum, iSumCol, List.filter_cons, hb] at ih ⊢
        simpa using ih

/-- `prodPow` of one side: (∏ over columns of k^(eSum)) * 2^(iSum). -/
theorem prodPow_sideList (b : Bool) (cols : List Col) :
    prodPow (sideList b cols) = (cols.map fun c => c.1 ^ eSum b c.2).prod * 2 ^ iSum b cols := by
  induction cols with
  | nil => simp [sideList, iSum]
  | cons c cols ih =>
      obtain ⟨k, es⟩ := c
      simp only [sideList, List.flatMap_cons, prodPow_append] at ih ⊢
      rw [ih, prodPow_colSide]
      simp only [List.map_cons, List.prod_cons, iSum, List.sum_cons, pow_add]
      ring

/-- **Certificate theorem**: a column-grouped design that passes the linear check balances. -/
theorem designOK_balanced (cols : List Col) (h : designOK cols = true) :
    prodPow (sideList true cols) = prodPow (sideList false cols) := by
  simp only [designOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hc, h2⟩ := h
  rw [prodPow_sideList, prodPow_sideList, h2]
  congr 1
  congr 1
  apply List.map_congr_left
  intro c hcm
  have := hc c hcm
  simp only [colOK, Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h1 | h1
  · rw [h1]; simp
  · rw [h1]

/-! ## Certificates with the extra base `3 * j` (n ≡ 1 mod 4) -/

theorem prod_map_pow_ite (cols : List Col) (m e : ℕ) :
    (cols.map fun c => c.1 ^ (if c.1 = m then e else 0)).prod
      = m ^ (e * (cols.map Prod.fst).count m) := by
  induction cols with
  | nil => simp
  | cons c cols ih =>
      simp only [List.map_cons, List.prod_cons, ih, List.count_cons]
      by_cases h : c.1 = m
      · subst h; simp [mul_add, pow_add, mul_comm]
      · have : (c.1 == m) = false := by simpa using h
        simp [h, this]

/-- ghost exponent that the extra base `3 * j` contributes to the column of `k` -/
def gx (j e k : ℕ) : ℕ := (if k = 3 then e else 0) + (if k = j then e else 0)

/-- linear check with the extra base `3 * j` (exponent `e`) on the `true` side -/
def designOK1 (j e : ℕ) (cols : List Col) : Bool :=
  (cols.map Prod.fst).count 3 == 1 && (cols.map Prod.fst).count j == 1 &&
  cols.all (fun c => c.1 == 1 || eSum true c.2 + gx j e c.1 == eSum false c.2) &&
  iSum true cols == iSum false cols

theorem designOK1_balanced (j e : ℕ) (cols : List Col) (h : designOK1 j e cols = true) :
    prodPow (sideList true cols ++ [(3 * j, e)]) = prodPow (sideList false cols) := by
  simp only [designOK1, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h3, hj⟩, hc⟩, h2⟩ := h
  rw [prodPow_append, prodPow_sideList, prodPow_sideList, h2]
  have hsplit : (cols.map fun c => c.1 ^ (eSum true c.2 + gx j e c.1)).prod
      = (cols.map fun c => c.1 ^ eSum true c.2).prod * (3 * j) ^ e := by
    have : (fun c : Col => c.1 ^ (eSum true c.2 + gx j e c.1)) = fun c =>
        c.1 ^ eSum true c.2 * (c.1 ^ (if c.1 = 3 then e else 0) * c.1 ^ (if c.1 = j then e else 0)) := by
      funext c; simp only [gx, pow_add]
    rw [this, List.prod_map_mul, List.prod_map_mul, prod_map_pow_ite, prod_map_pow_ite, h3, hj]
    simp [mul_pow]
  have hcong : (cols.map fun c => c.1 ^ (eSum true c.2 + gx j e c.1)).prod
      = (cols.map fun c => c.1 ^ eSum false c.2).prod := by
    congr 1
    apply List.map_congr_left
    intro c hcm
    have := hc c hcm
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h1 | h1
    · rw [h1]; simp
    · rw [h1]
  rw [← hcong, hsplit]
  simp
  ring



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cols1001 : List Col := [
  (1, [(0, 511, true), (1, 1501, false), (2, 1779, false), (3, 1362, false), (4, 995, false), (5, 1018, false), (6, 1994, false), (7, 1749, false), (8, 1357, false), (9, 1443, false), (10, 1998, true)]),
  (3, [(0, 1547, false), (1, 1346, true), (2, 1358, true), (3, 1699, false), (4, 1359, true), (5, 1838, false), (6, 1593, false), (7, 1970, false), (8, 1445, true), (9, 1394, true)]),
  (5, [(0, 1381, true), (1, 1005, true), (2, 1379, false), (3, 1383, true), (4, 1986, true), (5, 1385, false), (6, 1003, true), (7, 1999, false), (8, 1995, false)]),
  (7, [(0, 1391, true), (1, 1389, true), (2, 1387, false), (3, 1009, true), (4, 1007, true), (5, 1982, true), (6, 1997, false), (7, 2001, false), (8, 1393, false)]),
  (9, [(0, 501, false), (1, 503, true), (2, 1323, false), (3, 1327, true), (4, 1001, false), (5, 1325, true), (6, 1329, false), (7, 999, true)]),
  (11, [(0, 1331, false), (1, 1335, true), (2, 1310, false), (3, 1337, false), (4, 1333, true), (5, 1326, true), (6, 1314, true), (7, 1330, false)]),
  (13, [(0, 1339, false), (1, 1353, false), (2, 1349, true), (3, 1341, true), (4, 1343, true), (5, 1345, false), (6, 1347, false), (7, 1351, true)]),
  (15, [(0, 1371, false), (1, 1367, true), (2, 1365, true), (3, 1363, false), (4, 1369, false), (5, 1373, true), (6, 1377, false), (7, 1375, true)]),
  (17, [(0, 1781, false), (1, 1141, true), (2, 1139, true), (3, 1010, false), (4, 1785, false), (5, 1149, true), (6, 1147, true)]),
  (19, [(0, 1022, false), (1, 1783, false), (2, 1153, true), (3, 1145, true), (4, 1787, false), (5, 1143, true), (6, 1151, true)]),
  (21, [(0, 1155, true), (1, 1805, false), (2, 1026, false), (3, 1165, true), (4, 1157, true), (5, 1163, true), (6, 1809, false)]),
  (23, [(0, 1167, true), (1, 1169, true), (2, 1807, false), (3, 1811, false), (4, 1038, false), (5, 1161, true), (6, 1159, true)]),
  (25, [(0, 1833, false), (1, 1181, true), (2, 1829, false), (3, 1179, true), (4, 1171, true), (5, 1042, false), (6, 1173, true)]),
  (27, [(0, 1175, true), (1, 1185, true), (2, 1177, true), (3, 1183, true), (4, 1831, false), (5, 1054, false), (6, 1835, false)]),
  (29, [(0, 1058, false), (1, 1857, false), (2, 1187, true), (3, 1195, true), (4, 1197, true), (5, 1853, false), (6, 1189, true)]),
  (31, [(0, 1201, true), (1, 1199, true), (2, 1855, false), (3, 1191, true), (4, 1193, true), (5, 1070, false), (6, 1859, false)]),
  (33, [(0, 1205, true), (1, 1207, false), (2, 1209, true), (3, 1002, true), (4, 1006, false), (5, 1203, false)]),
  (35, [(0, 1217, true), (1, 1211, false), (2, 1213, true), (3, 1086, true), (4, 1215, false), (5, 1090, false)]),
  (37, [(0, 1106, false), (1, 1225, true), (2, 1102, true), (3, 1219, false), (4, 1221, true), (5, 1223, false)]),
  (39, [(0, 1122, false), (1, 1229, true), (2, 1231, false), (3, 1227, false), (4, 1233, true), (5, 1118, true)]),
  (41, [(0, 1134, true), (1, 1235, false), (2, 1239, false), (3, 1138, false), (4, 1241, true), (5, 1237, true)]),
  (43, [(0, 1243, false), (1, 1249, true), (2, 1245, true), (3, 1154, false), (4, 1150, true), (5, 1247, false)]),
  (45, [(0, 1251, false), (1, 1166, true), (2, 1170, false), (3, 1255, false), (4, 1257, true), (5, 1253, true)]),
  (47, [(0, 1263, false), (1, 1259, false), (2, 1265, true), (3, 1182, true), (4, 1186, false), (5, 1261, true)]),
  (49, [(0, 1269, true), (1, 1198, true), (2, 1267, false), (3, 1273, true), (4, 1202, false), (5, 1271, false)]),
  (51, [(0, 1275, false), (1, 1279, false), (2, 1218, false), (3, 1214, true), (4, 1281, true), (5, 1277, true)]),
  (53, [(0, 1234, false), (1, 1287, false), (2, 1289, true), (3, 1283, false), (4, 1285, true), (5, 1230, true)]),
  (55, [(0, 1250, false), (1, 1246, true), (2, 1297, true), (3, 1293, true), (4, 1295, false), (5, 1291, false)]),
  (57, [(0, 1299, false), (1, 1266, false), (2, 1303, false), (3, 1305, true), (4, 1301, true), (5, 1262, true)]),
  (59, [(0, 1307, false), (1, 1309, true), (2, 1278, true), (3, 1313, true), (4, 1311, false), (5, 1282, false)]),
  (61, [(0, 1294, true), (1, 1321, true), (2, 1319, false), (3, 1298, false), (4, 1317, true), (5, 1315, false)]),
  (63, [(0, 1013, true), (1, 1954, true), (2, 1011, true), (3, 1987, false), (4, 1991, false)]),
  (65, [(0, 1993, false), (1, 1950, true), (2, 1017, true), (3, 1989, false), (4, 1015, true)]),
  (67, [(0, 1983, false), (1, 1019, true), (2, 1979, false), (3, 1021, true), (4, 1922, true)]),
  (69, [(0, 1025, true), (1, 1981, false), (2, 1985, false), (3, 1918, true), (4, 1023, true)]),
  (71, [(0, 1029, true), (1, 1971, false), (2, 1027, true), (3, 1890, true), (4, 1975, false)]),
  (73, [(0, 1033, true), (1, 1977, false), (2, 1973, false), (3, 1886, true), (4, 1031, true)]),
  (75, [(0, 1037, true), (1, 1963, false), (2, 1967, false), (3, 1858, true), (4, 1035, true)]),
  (77, [(0, 1965, false), (1, 1039, true), (2, 1041, true), (3, 1854, true), (4, 1969, false)]),
  (79, [(0, 1955, false), (1, 1043, true), (2, 1959, false), (3, 1045, true), (4, 1826, true)]),
  (81, [(0, 1822, true), (1, 1049, true), (2, 1961, false), (3, 1047, true), (4, 1957, false)]),
  (83, [(0, 1053, true), (1, 1051, true), (2, 1794, true), (3, 1951, false), (4, 1947, false)]),
  (85, [(0, 1949, false), (1, 1057, true), (2, 1055, true), (3, 1790, true), (4, 1953, false)]),
  (87, [(0, 1061, true), (1, 1939, false), (2, 1059, true), (3, 1762, true), (4, 1943, false)]),
  (89, [(0, 1065, true), (1, 1063, true), (2, 1758, true), (3, 1941, false), (4, 1945, false)]),
  (91, [(0, 1730, true), (1, 1069, true), (2, 1931, false), (3, 1935, false), (4, 1067, true)]),
  (93, [(0, 1933, false), (1, 1071, true), (2, 1726, true), (3, 1073, true), (4, 1937, false)]),
  (95, [(0, 1927, false), (1, 1077, true), (2, 1923, false), (3, 1698, true), (4, 1075, true)]),
  (97, [(0, 1925, false), (1, 1929, false), (2, 1079, true), (3, 1694, true), (4, 1081, true)]),
  (99, [(0, 1085, true), (1, 1919, false), (2, 1083, true), (3, 1915, false), (4, 1666, true)]),
  (101, [(0, 1089, true), (1, 1921, false), (2, 1917, false), (3, 1087, true), (4, 1662, true)]),
  (103, [(0, 1093, true), (1, 1907, false), (2, 1634, true), (3, 1091, true), (4, 1911, false)]),
  (105, [(0, 1909, false), (1, 1630, true), (2, 1095, true), (3, 1913, false), (4, 1097, true)]),
  (107, [(0, 1101, true), (1, 1099, true), (2, 1602, true), (3, 1903, false), (4, 1899, false)]),
  (109, [(0, 1901, false), (1, 1103, true), (2, 1105, true), (3, 1598, true), (4, 1905, false)]),
  (111, [(0, 1891, false), (1, 1109, true), (2, 1895, false), (3, 1570, true), (4, 1107, true)]),
  (113, [(0, 1113, true), (1, 1893, false), (2, 1897, false), (3, 1566, true), (4, 1111, true)]),
  (115, [(0, 1115, true), (1, 1887, false), (2, 1883, false), (3, 1117, true), (4, 1538, true)]),
  (117, [(0, 1889, false), (1, 1121, true), (2, 1885, false), (3, 1534, true), (4, 1119, true)]),
  (119, [(0, 1125, true), (1, 1875, false), (2, 1506, true), (3, 1879, false), (4, 1123, true)]),
  (121, [(0, 1127, true), (1, 1881, false), (2, 1129, true), (3, 1877, false), (4, 1502, true)]),
  (123, [(0, 1871, false), (1, 1867, false), (2, 1131, true), (3, 1133, true), (4, 1474, true)]),
  (125, [(0, 1137, true), (1, 1470, true), (2, 1869, false), (3, 1135, true), (4, 1873, false)]),
  (127, [(0, 1409, false), (1, 1405, true), (2, 1403, false), (3, 1407, true)]),
  (129, [(0, 1413, true), (1, 1415, true), (2, 1417, false), (3, 1411, false)]),
  (131, [(0, 1425, false), (1, 1423, true), (2, 1419, false), (3, 1421, true)]),
  (133, [(0, 1426, false), (1, 1406, false), (2, 1422, true), (3, 1410, true)]),
  (135, [(0, 1429, true), (1, 1431, true), (2, 1433, false), (3, 1427, false)]),
  (137, [(0, 1435, false), (1, 1439, true), (2, 1437, true), (3, 1441, false)]),
  (139, [(0, 1453, true), (1, 1457, false), (2, 1451, false), (3, 1455, true)]),
  (141, [(0, 1442, true), (1, 1454, true), (2, 1458, false), (3, 1438, false)]),
  (143, [(0, 1461, true), (1, 1459, false), (2, 1463, true), (3, 1465, false)]),
  (145, [(0, 1471, true), (1, 1467, false), (2, 1469, true), (3, 1473, false)]),
  (147, [(0, 1477, true), (1, 1475, false), (2, 1479, true), (3, 1481, false)]),
  (149, [(0, 1483, false), (1, 1489, false), (2, 1487, true), (3, 1485, true)]),
  (151, [(0, 1509, false), (1, 1507, true), (2, 1505, true), (3, 1503, false)]),
  (153, [(0, 1515, true), (1, 1517, false), (2, 1511, false), (3, 1513, true)]),
  (155, [(0, 1518, true), (1, 1522, false), (2, 1486, false), (3, 1490, true)]),
  (157, [(0, 1525, false), (1, 1519, false), (2, 1521, true), (3, 1523, true)]),
  (159, [(0, 1531, true), (1, 1533, false), (2, 1527, false), (3, 1529, true)]),
  (161, [(0, 1541, false), (1, 1537, true), (2, 1535, false), (3, 1539, true)]),
  (163, [(0, 1553, true), (1, 1557, false), (2, 1555, true), (3, 1551, false)]),
  (165, [(0, 1565, false), (1, 1561, true), (2, 1559, false), (3, 1563, true)]),
  (167, [(0, 1569, true), (1, 1571, true), (2, 1567, false), (3, 1573, false)]),
  (169, [(0, 1575, false), (1, 1581, false), (2, 1577, true), (3, 1579, true)]),
  (171, [(0, 1586, false), (1, 1554, true), (2, 1550, false), (3, 1582, true)]),
  (173, [(0, 1587, true), (1, 1585, true), (2, 1583, false), (3, 1589, false)]),
  (175, [(0, 1599, false), (1, 1605, false), (2, 1603, true), (3, 1601, true)]),
  (177, [(0, 1609, true), (1, 1611, true), (2, 1607, false), (3, 1613, false)]),
  (179, [(0, 1621, false), (1, 1617, true), (2, 1619, true), (3, 1615, false)]),
  (181, [(0, 1625, true), (1, 1623, false), (2, 1627, true), (3, 1629, false)]),
  (183, [(0, 1637, false), (1, 1635, true), (2, 1633, true), (3, 1631, false)]),
  (185, [(0, 1645, false), (1, 1643, true), (2, 1641, true), (3, 1639, false)]),
  (187, [(0, 1649, true), (1, 1651, true), (2, 1647, false), (3, 1653, false)]),
  (189, [(0, 1659, true), (1, 1661, false), (2, 1657, true), (3, 1655, false)]),
  (191, [(0, 1665, true), (1, 1663, false), (2, 1667, true), (3, 1669, false)]),
  (193, [(0, 1671, false), (1, 1675, true), (2, 1677, false), (3, 1673, true)]),
  (195, [(0, 1681, true), (1, 1679, false), (2, 1683, true), (3, 1685, false)]),
  (197, [(0, 1691, true), (1, 1689, true), (2, 1687, false), (3, 1693, false)]),
  (199, [(0, 1703, false), (1, 1709, false), (2, 1705, true), (3, 1707, true)]),
  (201, [(0, 1710, true), (1, 1714, false), (2, 1678, false), (3, 1682, true)]),
  (203, [(0, 1717, false), (1, 1715, true), (2, 1713, true), (3, 1711, false)]),
  (205, [(0, 1725, false), (1, 1723, true), (2, 1719, false), (3, 1721, true)]),
  (207, [(0, 1727, false), (1, 1729, true), (2, 1733, false), (3, 1731, true)]),
  (209, [(0, 1737, true), (1, 1735, false), (2, 1739, true), (3, 1741, false)]),
  (211, [(0, 1755, true), (1, 1751, false), (2, 1757, false), (3, 1753, true)]),
  (213, [(0, 1765, false), (1, 1763, true), (2, 1761, true), (3, 1759, false)]),
  (215, [(0, 1771, true), (1, 1773, false), (2, 1769, true), (3, 1767, false)]),
  (217, [(0, 1789, true), (1, 1791, false), (2, 1775, false), (3, 1777, true)]),
  (219, [(0, 1795, true), (1, 1797, true), (2, 1799, false), (3, 1793, false)]),
  (221, [(0, 1823, false), (1, 1821, true), (2, 1819, true), (3, 1817, false)]),
  (223, [(0, 1839, false), (1, 1825, false), (2, 1837, true), (3, 1827, true)]),
  (225, [(0, 1847, false), (1, 1843, true), (2, 1841, false), (3, 1845, true)]),
  (227, [(0, 1849, false), (1, 1863, false), (2, 1861, true), (3, 1851, true)]),
  (229, [(0, 1902, true), (1, 1906, false), (2, 1870, false), (3, 1874, true)]),
  (231, [(0, 1545, false), (1, 1595, true), (2, 1865, false), (3, 1815, true)]),
  (233, [(0, 1701, true), (1, 1449, false), (2, 1549, true), (3, 1801, false)]),
  (235, [(0, 1447, false), (1, 1399, false), (2, 1355, true), (3, 1491, true)]),
  (237, [(0, 1778, false), (1, 1966, true), (2, 1806, false), (3, 1618, true)]),
  (239, [(0, 1390, false), (1, 1397, true), (2, 1803, true), (3, 1810, false)]),
  (241, [(0, 1742, false), (1, 1842, false), (2, 1938, true), (3, 1646, true)]),
  (243, [(0, 1374, true), (1, 1747, false), (2, 1401, false), (3, 1774, true)]),
  (245, [(0, 1361, true), (1, 1614, false), (2, 1746, true), (3, 1493, false)]),
  (247, [(0, 1378, false), (1, 1499, true), (2, 1934, false), (3, 1813, true)]),
  (249, [(0, 1395, true), (1, 1650, false), (2, 1342, false), (3, 1597, true)]),
  (251, [(0, 1074, false), (1, 1591, true), (2, 517, false)]),
  (253, [(0, 2002, true), (1, 507, false), (2, 1495, false)]),
  (255, [(0, 997, false), (1, 993, false), (2, 1990, true)]),
  (257, [(0, 505, false), (1, 1014, true), (2, 509, false)]),
  (259, [(0, 1034, true), (1, 519, false), (2, 515, false)]),
  (261, [(0, 521, false), (1, 525, false), (2, 1046, true)]),
  (263, [(0, 523, false), (1, 527, false), (2, 1050, true)]),
  (265, [(0, 533, false), (1, 1062, true), (2, 529, false)]),
  (267, [(0, 531, false), (1, 535, false), (2, 1066, true)]),
  (269, [(0, 1078, true), (1, 537, false), (2, 541, false)]),
  (271, [(0, 539, false), (1, 543, false), (2, 1082, true)]),
  (273, [(0, 545, false), (1, 549, false), (2, 1094, true)]),
  (275, [(0, 547, false), (1, 551, false), (2, 1098, true)]),
  (277, [(0, 553, false), (1, 557, false), (2, 1110, true)]),
  (279, [(0, 1114, true), (1, 555, false), (2, 559, false)]),
  (281, [(0, 1126, true), (1, 561, false), (2, 565, false)]),
  (283, [(0, 1130, true), (1, 563, false), (2, 567, false)]),
  (285, [(0, 1142, true), (1, 569, false), (2, 573, false)]),
  (287, [(0, 575, false), (1, 571, false), (2, 1146, true)]),
  (289, [(0, 1158, true), (1, 577, false), (2, 581, false)]),
  (291, [(0, 579, false), (1, 583, false), (2, 1162, true)]),
  (293, [(0, 589, false), (1, 1174, true), (2, 585, false)]),
  (295, [(0, 587, false), (1, 1178, true), (2, 591, false)]),
  (297, [(0, 1190, true), (1, 597, false), (2, 593, false)]),
  (299, [(0, 595, false), (1, 1194, true), (2, 599, false)]),
  (301, [(0, 601, false), (1, 605, false), (2, 1206, true)]),
  (303, [(0, 603, false), (1, 607, false), (2, 1210, true)]),
  (305, [(0, 1222, true), (1, 609, false), (2, 613, false)]),
  (307, [(0, 611, false), (1, 1226, true), (2, 615, false)]),
  (309, [(0, 1238, true), (1, 621, false), (2, 617, false)]),
  (311, [(0, 619, false), (1, 623, false), (2, 1242, true)]),
  (313, [(0, 629, false), (1, 625, false), (2, 1254, true)]),
  (315, [(0, 1258, true), (1, 627, false), (2, 631, false)]),
  (317, [(0, 637, false), (1, 633, false), (2, 1270, true)]),
  (319, [(0, 1274, true), (1, 635, false), (2, 639, false)]),
  (321, [(0, 1286, true), (1, 641, false), (2, 645, false)]),
  (323, [(0, 643, false), (1, 1290, true), (2, 647, false)]),
  (325, [(0, 649, false), (1, 653, false), (2, 1302, true)]),
  (327, [(0, 655, false), (1, 651, false), (2, 1306, true)]),
  (329, [(0, 661, false), (1, 657, false), (2, 1318, true)]),
  (331, [(0, 659, false), (1, 1322, true), (2, 663, false)]),
  (333, [(0, 1334, true), (1, 665, false), (2, 669, false)]),
  (335, [(0, 671, false), (1, 667, false), (2, 1338, true)]),
  (337, [(0, 677, false), (1, 1350, true), (2, 673, false)]),
  (339, [(0, 675, false), (1, 679, false), (2, 1354, true)]),
  (341, [(0, 681, false), (1, 1366, true), (2, 685, false)]),
  (343, [(0, 1370, true), (1, 683, false), (2, 687, false)]),
  (345, [(0, 1382, true), (1, 693, false), (2, 689, false)]),
  (347, [(0, 691, false), (1, 1386, true), (2, 695, false)]),
  (349, [(0, 697, false), (1, 701, false), (2, 1398, true)]),
  (351, [(0, 699, false), (1, 1402, true), (2, 703, false)]),
  (353, [(0, 1414, true), (1, 709, false), (2, 705, false)]),
  (355, [(0, 711, false), (1, 1418, true), (2, 707, false)]),
  (357, [(0, 713, false), (1, 717, false), (2, 1430, true)]),
  (359, [(0, 715, false), (1, 719, false), (2, 1434, true)]),
  (361, [(0, 725, false), (1, 1446, true), (2, 721, false)]),
  (363, [(0, 723, false), (1, 1450, true), (2, 727, false)]),
  (365, [(0, 1462, true), (1, 729, false), (2, 733, false)]),
  (367, [(0, 735, false), (1, 731, false), (2, 1466, true)]),
  (369, [(0, 737, false), (1, 741, false), (2, 1478, true)]),
  (371, [(0, 739, false), (1, 743, false), (2, 1482, true)]),
  (373, [(0, 745, false), (1, 749, false), (2, 1494, true)]),
  (375, [(0, 747, false), (1, 1498, true), (2, 751, false)]),
  (377, [(0, 757, false), (1, 753, false), (2, 1510, true)]),
  (379, [(0, 755, false), (1, 759, false), (2, 1514, true)]),
  (381, [(0, 761, false), (1, 765, false), (2, 1526, true)]),
  (383, [(0, 767, false), (1, 763, false), (2, 1530, true)]),
  (385, [(0, 1542, true), (1, 773, false), (2, 769, false)]),
  (387, [(0, 771, false), (1, 1546, true), (2, 775, false)]),
  (389, [(0, 1558, true), (1, 777, false), (2, 781, false)]),
  (391, [(0, 1562, true), (1, 779, false), (2, 783, false)]),
  (393, [(0, 1574, true), (1, 789, false), (2, 785, false)]),
  (395, [(0, 1578, true), (1, 787, false), (2, 791, false)]),
  (397, [(0, 793, false), (1, 1590, true), (2, 797, false)]),
  (399, [(0, 799, false), (1, 795, false), (2, 1594, true)]),
  (401, [(0, 1606, true), (1, 801, false), (2, 805, false)]),
  (403, [(0, 807, false), (1, 803, false), (2, 1610, true)]),
  (405, [(0, 813, false), (1, 809, false), (2, 1622, true)]),
  (407, [(0, 811, false), (1, 815, false), (2, 1626, true)]),
  (409, [(0, 1638, true), (1, 821, false), (2, 817, false)]),
  (411, [(0, 819, false), (1, 1642, true), (2, 823, false)]),
  (413, [(0, 825, false), (1, 1654, true), (2, 829, false)]),
  (415, [(0, 1658, true), (1, 827, false), (2, 831, false)]),
  (417, [(0, 833, false), (1, 837, false), (2, 1670, true)]),
  (419, [(0, 839, false), (1, 1674, true), (2, 835, false)]),
  (421, [(0, 1686, true), (1, 845, false), (2, 841, false)]),
  (423, [(0, 843, false), (1, 1690, true), (2, 847, false)]),
  (425, [(0, 853, false), (1, 849, false), (2, 1702, true)]),
  (427, [(0, 851, false), (1, 855, false), (2, 1706, true)]),
  (429, [(0, 857, false), (1, 861, false), (2, 1718, true)]),
  (431, [(0, 1722, true), (1, 859, false), (2, 863, false)]),
  (433, [(0, 1734, true), (1, 865, false), (2, 869, false)]),
  (435, [(0, 871, false), (1, 1738, true), (2, 867, false)]),
  (437, [(0, 877, false), (1, 873, false), (2, 1750, true)]),
  (439, [(0, 875, false), (1, 1754, true), (2, 879, false)]),
  (441, [(0, 881, false), (1, 885, false), (2, 1766, true)]),
  (443, [(0, 883, false), (1, 887, false), (2, 1770, true)]),
  (445, [(0, 893, false), (1, 889, false), (2, 1782, true)]),
  (447, [(0, 1786, true), (1, 891, false), (2, 895, false)]),
  (449, [(0, 897, false), (1, 1798, true), (2, 901, false)]),
  (451, [(0, 1802, true), (1, 899, false), (2, 903, false)]),
  (453, [(0, 905, false), (1, 1814, true), (2, 909, false)]),
  (455, [(0, 1818, true), (1, 911, false), (2, 907, false)]),
  (457, [(0, 913, false), (1, 1830, true), (2, 917, false)]),
  (459, [(0, 915, false), (1, 1834, true), (2, 919, false)]),
  (461, [(0, 925, false), (1, 1846, true), (2, 921, false)]),
  (463, [(0, 923, false), (1, 1850, true), (2, 927, false)]),
  (465, [(0, 929, false), (1, 1862, true), (2, 933, false)]),
  (467, [(0, 1866, true), (1, 931, false), (2, 935, false)]),
  (469, [(0, 937, false), (1, 941, false), (2, 1878, true)]),
  (471, [(0, 943, false), (1, 939, false), (2, 1882, true)]),
  (473, [(0, 1894, true), (1, 945, false), (2, 949, false)]),
  (475, [(0, 947, false), (1, 951, false), (2, 1898, true)]),
  (477, [(0, 953, false), (1, 957, false), (2, 1910, true)]),
  (479, [(0, 955, false), (1, 1914, true), (2, 959, false)]),
  (481, [(0, 961, false), (1, 1926, true), (2, 965, false)]),
  (483, [(0, 963, false), (1, 1930, true), (2, 967, false)]),
  (485, [(0, 973, false), (1, 1942, true), (2, 969, false)]),
  (487, [(0, 975, false), (1, 1946, true), (2, 971, false)]),
  (489, [(0, 1958, true), (1, 981, false), (2, 977, false)]),
  (491, [(0, 1962, true), (1, 979, false), (2, 983, false)]),
  (493, [(0, 1974, true), (1, 985, false), (2, 989, false)]),
  (495, [(0, 991, false), (1, 987, false), (2, 1978, true)]),
  (497, [(0, 1030, false), (1, 513, false), (2, 1543, true)]),
  (499, [(0, 1743, false), (1, 1697, false), (2, 1695, true)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified_binary_1001 : Nonempty (Solution 1001) :=
  ⟨{ lhs := sideList true cols1001 ++ [(3 * 499, 1745)], rhs := sideList false cols1001,
      valid := isPermOfRange_of_fastPermCheck (by decide +kernel),
      eqProd := designOK1_balanced 499 1745 cols1001 (by decide +kernel) }⟩

end PowerProducts.Elegant

#print axioms PowerProducts.Elegant.certified_binary_1001
