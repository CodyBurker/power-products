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
noncomputable def cols1000 : List Col := [
  (1, [(0, 1970, true), (1, 1018, true), (2, 1785, true), (3, 1651, true), (4, 1806, true), (5, 1410, true), (6, 511, true), (7, 1810, true), (8, 1709, true), (9, 1645, true), (10, 1403, true)]),
  (3, [(0, 1201, true), (1, 1205, true), (2, 1203, false), (3, 1207, false), (4, 1387, true), (5, 1002, false), (6, 1381, true), (7, 1385, false), (8, 1383, false), (9, 1006, true)]),
  (5, [(0, 1001, false), (1, 1997, true), (2, 1993, true), (3, 1395, true), (4, 1003, false), (5, 1986, false), (6, 1393, false), (7, 1391, false), (8, 1389, true)]),
  (7, [(0, 1005, false), (1, 1995, true), (2, 1411, true), (3, 1982, false), (4, 1409, false), (5, 1007, false), (6, 1999, true), (7, 1407, false), (8, 1405, true)]),
  (9, [(0, 1337, false), (1, 1329, false), (2, 503, false), (3, 1335, false), (4, 1339, true), (5, 1333, true), (6, 1331, true), (7, 501, true)]),
  (11, [(0, 1343, false), (1, 1342, false), (2, 1345, false), (3, 1347, true), (4, 1330, false), (5, 1326, true), (6, 1341, true), (7, 1346, true)]),
  (13, [(0, 1363, true), (1, 1351, false), (2, 1355, true), (3, 1357, true), (4, 1349, true), (5, 1353, false), (6, 1361, false), (7, 1359, false)]),
  (15, [(0, 1377, false), (1, 1375, false), (2, 1369, false), (3, 1365, true), (4, 1379, true), (5, 1373, true), (6, 1367, false), (7, 1371, true)]),
  (17, [(0, 1145, false), (1, 1137, false), (2, 1010, true), (3, 1139, false), (4, 1777, true), (5, 1781, true), (6, 1147, false)]),
  (19, [(0, 1141, false), (1, 1022, true), (2, 1149, false), (3, 1143, false), (4, 1779, true), (5, 1783, true), (6, 1151, false)]),
  (21, [(0, 1163, false), (1, 1026, true), (2, 1153, false), (3, 1155, false), (4, 1801, true), (5, 1805, true), (6, 1161, false)]),
  (23, [(0, 1159, false), (1, 1803, true), (2, 1807, true), (3, 1165, false), (4, 1157, false), (5, 1038, true), (6, 1167, false)]),
  (25, [(0, 1179, false), (1, 1171, false), (2, 1042, true), (3, 1829, true), (4, 1825, true), (5, 1177, false), (6, 1169, false)]),
  (27, [(0, 1831, true), (1, 1054, true), (2, 1175, false), (3, 1183, false), (4, 1827, true), (5, 1181, false), (6, 1173, false)]),
  (29, [(0, 1195, false), (1, 1185, false), (2, 1193, false), (3, 1058, true), (4, 1853, true), (5, 1187, false), (6, 1849, true)]),
  (31, [(0, 1851, true), (1, 1191, false), (2, 1855, true), (3, 1197, false), (4, 1070, true), (5, 1189, false), (6, 1199, false)]),
  (33, [(0, 1215, false), (1, 1213, true), (2, 1086, false), (3, 1209, true), (4, 1090, true), (5, 1211, false)]),
  (35, [(0, 1221, true), (1, 1217, true), (2, 1102, false), (3, 1223, false), (4, 1219, false), (5, 1106, true)]),
  (37, [(0, 1231, false), (1, 1122, true), (2, 1225, true), (3, 1118, false), (4, 1227, false), (5, 1229, true)]),
  (39, [(0, 1235, false), (1, 1134, false), (2, 1233, true), (3, 1237, true), (4, 1138, true), (5, 1239, false)]),
  (41, [(0, 1154, true), (1, 1247, false), (2, 1245, true), (3, 1241, true), (4, 1243, false), (5, 1150, false)]),
  (43, [(0, 1255, false), (1, 1170, true), (2, 1166, false), (3, 1249, true), (4, 1253, true), (5, 1251, false)]),
  (45, [(0, 1261, true), (1, 1259, false), (2, 1186, true), (3, 1263, false), (4, 1257, true), (5, 1182, false)]),
  (47, [(0, 1265, true), (1, 1267, false), (2, 1202, true), (3, 1198, false), (4, 1271, false), (5, 1269, true)]),
  (49, [(0, 1275, false), (1, 1214, false), (2, 1277, true), (3, 1279, false), (4, 1273, true), (5, 1218, true)]),
  (51, [(0, 1283, false), (1, 1281, true), (2, 1234, true), (3, 1230, false), (4, 1287, false), (5, 1285, true)]),
  (53, [(0, 1289, true), (1, 1293, true), (2, 1250, true), (3, 1291, false), (4, 1246, false), (5, 1295, false)]),
  (55, [(0, 1303, false), (1, 1266, true), (2, 1262, false), (3, 1301, true), (4, 1299, false), (5, 1297, true)]),
  (57, [(0, 1305, true), (1, 1307, false), (2, 1282, true), (3, 1311, false), (4, 1309, true), (5, 1278, false)]),
  (59, [(0, 1313, true), (1, 1319, false), (2, 1315, false), (3, 1317, true), (4, 1294, false), (5, 1298, true)]),
  (61, [(0, 1314, true), (1, 1323, false), (2, 1325, true), (3, 1310, false), (4, 1321, true), (5, 1327, false)]),
  (63, [(0, 1954, false), (1, 1989, true), (2, 1009, false), (3, 1011, false), (4, 1985, true)]),
  (65, [(0, 1015, false), (1, 1950, false), (2, 1013, false), (3, 1987, true), (4, 1991, true)]),
  (67, [(0, 1019, false), (1, 1977, true), (2, 1922, false), (3, 1981, true), (4, 1017, false)]),
  (69, [(0, 1918, false), (1, 1983, true), (2, 1021, false), (3, 1023, false), (4, 1979, true)]),
  (71, [(0, 1973, true), (1, 1027, false), (2, 1969, true), (3, 1890, false), (4, 1025, false)]),
  (73, [(0, 1031, false), (1, 1886, false), (2, 1971, true), (3, 1975, true), (4, 1029, false)]),
  (75, [(0, 1033, false), (1, 1858, false), (2, 1961, true), (3, 1965, true), (4, 1035, false)]),
  (77, [(0, 1037, false), (1, 1039, false), (2, 1967, true), (3, 1854, false), (4, 1963, true)]),
  (79, [(0, 1041, false), (1, 1953, true), (2, 1957, true), (3, 1826, false), (4, 1043, false)]),
  (81, [(0, 1047, false), (1, 1822, false), (2, 1045, false), (3, 1955, true), (4, 1959, true)]),
  (83, [(0, 1949, true), (1, 1794, false), (2, 1049, false), (3, 1051, false), (4, 1945, true)]),
  (85, [(0, 1951, true), (1, 1947, true), (2, 1790, false), (3, 1055, false), (4, 1053, false)]),
  (87, [(0, 1059, false), (1, 1937, true), (2, 1762, false), (3, 1057, false), (4, 1941, true)]),
  (89, [(0, 1939, true), (1, 1943, true), (2, 1061, false), (3, 1063, false), (4, 1758, false)]),
  (91, [(0, 1929, true), (1, 1065, false), (2, 1730, false), (3, 1933, true), (4, 1067, false)]),
  (93, [(0, 1071, false), (1, 1726, false), (2, 1931, true), (3, 1935, true), (4, 1069, false)]),
  (95, [(0, 1921, true), (1, 1698, false), (2, 1075, false), (3, 1073, false), (4, 1925, true)]),
  (97, [(0, 1694, false), (1, 1927, true), (2, 1079, false), (3, 1077, false), (4, 1923, true)]),
  (99, [(0, 1917, true), (1, 1666, false), (2, 1913, true), (3, 1083, false), (4, 1081, false)]),
  (101, [(0, 1087, false), (1, 1915, true), (2, 1662, false), (3, 1919, true), (4, 1085, false)]),
  (103, [(0, 1089, false), (1, 1634, false), (2, 1091, false), (3, 1905, true), (4, 1909, true)]),
  (105, [(0, 1093, false), (1, 1630, false), (2, 1911, true), (3, 1907, true), (4, 1095, false)]),
  (107, [(0, 1901, true), (1, 1099, false), (2, 1602, false), (3, 1097, false), (4, 1897, true)]),
  (109, [(0, 1899, true), (1, 1598, false), (2, 1103, false), (3, 1101, false), (4, 1903, true)]),
  (111, [(0, 1889, true), (1, 1893, true), (2, 1105, false), (3, 1107, false), (4, 1570, false)]),
  (113, [(0, 1895, true), (1, 1111, false), (2, 1566, false), (3, 1891, true), (4, 1109, false)]),
  (115, [(0, 1115, false), (1, 1881, true), (2, 1113, false), (3, 1885, true), (4, 1538, false)]),
  (117, [(0, 1887, true), (1, 1534, false), (2, 1883, true), (3, 1119, false), (4, 1117, false)]),
  (119, [(0, 1506, false), (1, 1877, true), (2, 1873, true), (3, 1123, false), (4, 1121, false)]),
  (121, [(0, 1875, true), (1, 1879, true), (2, 1502, false), (3, 1125, false), (4, 1127, false)]),
  (123, [(0, 1865, true), (1, 1131, false), (2, 1474, false), (3, 1129, false), (4, 1869, true)]),
  (125, [(0, 1135, false), (1, 1871, true), (2, 1133, false), (3, 1867, true), (4, 1470, false)]),
  (127, [(0, 1413, true), (1, 1417, false), (2, 1415, false), (3, 1419, true)]),
  (129, [(0, 1427, true), (1, 1421, true), (2, 1423, false), (3, 1425, false)]),
  (131, [(0, 1429, true), (1, 1431, false), (2, 1435, true), (3, 1433, false)]),
  (133, [(0, 1438, false), (1, 1422, true), (2, 1442, true), (3, 1426, false)]),
  (135, [(0, 1439, false), (1, 1441, false), (2, 1443, true), (3, 1437, true)]),
  (137, [(0, 1445, true), (1, 1447, false), (2, 1449, false), (3, 1451, true)]),
  (139, [(0, 1467, true), (1, 1461, true), (2, 1465, false), (3, 1463, false)]),
  (141, [(0, 1471, false), (1, 1469, true), (2, 1475, true), (3, 1473, false)]),
  (143, [(0, 1481, false), (1, 1483, true), (2, 1477, true), (3, 1479, false)]),
  (145, [(0, 1458, false), (1, 1454, true), (2, 1490, true), (3, 1486, false)]),
  (147, [(0, 1487, false), (1, 1489, false), (2, 1485, true), (3, 1491, true)]),
  (149, [(0, 1499, true), (1, 1493, true), (2, 1495, false), (3, 1497, false)]),
  (151, [(0, 1503, false), (1, 1501, true), (2, 1507, true), (3, 1505, false)]),
  (153, [(0, 1515, true), (1, 1509, true), (2, 1513, false), (3, 1511, false)]),
  (155, [(0, 1531, true), (1, 1527, false), (2, 1529, false), (3, 1525, true)]),
  (157, [(0, 1539, true), (1, 1535, false), (2, 1537, false), (3, 1533, true)]),
  (159, [(0, 1541, true), (1, 1545, false), (2, 1543, false), (3, 1547, true)]),
  (161, [(0, 1518, true), (1, 1550, false), (2, 1554, true), (3, 1522, false)]),
  (163, [(0, 1553, false), (1, 1549, true), (2, 1555, true), (3, 1551, false)]),
  (165, [(0, 1557, true), (1, 1561, false), (2, 1563, true), (3, 1559, false)]),
  (167, [(0, 1565, true), (1, 1569, false), (2, 1567, false), (3, 1571, true)]),
  (169, [(0, 1577, false), (1, 1579, true), (2, 1575, false), (3, 1573, true)]),
  (171, [(0, 1593, false), (1, 1595, true), (2, 1589, true), (3, 1591, false)]),
  (173, [(0, 1603, true), (1, 1601, false), (2, 1597, true), (3, 1599, false)]),
  (175, [(0, 1611, true), (1, 1609, false), (2, 1605, true), (3, 1607, false)]),
  (177, [(0, 1582, true), (1, 1618, true), (2, 1614, false), (3, 1586, false)]),
  (179, [(0, 1613, true), (1, 1615, false), (2, 1617, false), (3, 1619, true)]),
  (181, [(0, 1623, false), (1, 1621, true), (2, 1625, false), (3, 1627, true)]),
  (183, [(0, 1631, false), (1, 1635, true), (2, 1633, false), (3, 1629, true)]),
  (185, [(0, 1643, true), (1, 1639, false), (2, 1637, true), (3, 1641, false)]),
  (187, [(0, 1657, false), (1, 1653, true), (2, 1655, false), (3, 1659, true)]),
  (189, [(0, 1661, true), (1, 1663, false), (2, 1665, false), (3, 1667, true)]),
  (191, [(0, 1675, true), (1, 1671, false), (2, 1673, false), (3, 1669, true)]),
  (193, [(0, 1678, false), (1, 1650, false), (2, 1682, true), (3, 1646, true)]),
  (195, [(0, 1681, false), (1, 1677, true), (2, 1679, false), (3, 1683, true)]),
  (197, [(0, 1691, true), (1, 1687, false), (2, 1685, true), (3, 1689, false)]),
  (199, [(0, 1699, true), (1, 1697, false), (2, 1695, false), (3, 1693, true)]),
  (201, [(0, 1701, true), (1, 1703, false), (2, 1705, false), (3, 1707, true)]),
  (203, [(0, 1723, true), (1, 1717, true), (2, 1721, false), (3, 1719, false)]),
  (205, [(0, 1729, false), (1, 1725, true), (2, 1727, false), (3, 1731, true)]),
  (207, [(0, 1733, true), (1, 1739, true), (2, 1737, false), (3, 1735, false)]),
  (209, [(0, 1741, true), (1, 1745, false), (2, 1743, false), (3, 1747, true)]),
  (211, [(0, 1753, false), (1, 1755, true), (2, 1751, false), (3, 1749, true)]),
  (213, [(0, 1761, false), (1, 1763, true), (2, 1757, true), (3, 1759, false)]),
  (215, [(0, 1769, false), (1, 1765, true), (2, 1771, true), (3, 1767, false)]),
  (217, [(0, 1795, true), (1, 1789, true), (2, 1793, false), (3, 1791, false)]),
  (219, [(0, 1811, true), (1, 1809, false), (2, 1797, true), (3, 1799, false)]),
  (221, [(0, 1815, false), (1, 1819, true), (2, 1813, true), (3, 1817, false)]),
  (223, [(0, 1821, true), (1, 1823, false), (2, 1833, false), (3, 1835, true)]),
  (225, [(0, 1843, true), (1, 1841, false), (2, 1837, true), (3, 1839, false)]),
  (227, [(0, 1859, true), (1, 1845, true), (2, 1847, false), (3, 1857, false)]),
  (229, [(0, 1874, true), (1, 1870, false), (2, 1842, false), (3, 1838, true)]),
  (231, [(0, 1453, false), (1, 1455, true), (2, 1397, true), (3, 1399, false)]),
  (233, [(0, 1587, false), (1, 1358, true), (2, 1517, false), (3, 1746, true)]),
  (235, [(0, 1523, true), (1, 1966, true), (2, 1711, false), (3, 1778, false)]),
  (237, [(0, 1775, true), (1, 1713, true), (2, 1714, false), (3, 1774, false)]),
  (239, [(0, 1647, false), (1, 1649, false), (2, 1934, true), (3, 1362, true)]),
  (241, [(0, 1519, false), (1, 1715, true), (2, 1938, false), (3, 1742, true)]),
  (243, [(0, 1902, true), (1, 1581, true), (2, 1773, false), (3, 1710, false)]),
  (245, [(0, 1378, false), (1, 1406, false), (2, 1390, true), (3, 1394, true)]),
  (247, [(0, 1457, false), (1, 1863, false), (2, 1459, true), (3, 1861, true)]),
  (249, [(0, 1787, true), (1, 1585, true), (2, 1998, false), (3, 1374, false)]),
  (251, [(0, 1074, true), (1, 509, true), (2, 1583, false)]),
  (253, [(0, 517, true), (1, 1030, false), (2, 513, true)]),
  (255, [(0, 507, true), (1, 1014, true), (2, 1521, false)]),
  (257, [(0, 1401, true), (1, 505, true), (2, 1906, false)]),
  (259, [(0, 515, true), (1, 519, true), (2, 1034, false)]),
  (261, [(0, 1046, false), (1, 525, true), (2, 521, true)]),
  (263, [(0, 1050, false), (1, 523, true), (2, 527, true)]),
  (265, [(0, 533, true), (1, 529, true), (2, 1062, false)]),
  (267, [(0, 535, true), (1, 531, true), (2, 1066, false)]),
  (269, [(0, 537, true), (1, 1078, false), (2, 541, true)]),
  (271, [(0, 543, true), (1, 539, true), (2, 1082, false)]),
  (273, [(0, 545, true), (1, 1094, false), (2, 549, true)]),
  (275, [(0, 1098, false), (1, 551, true), (2, 547, true)]),
  (277, [(0, 1110, false), (1, 557, true), (2, 553, true)]),
  (279, [(0, 1114, false), (1, 559, true), (2, 555, true)]),
  (281, [(0, 565, true), (1, 561, true), (2, 1126, false)]),
  (283, [(0, 1130, false), (1, 567, true), (2, 563, true)]),
  (285, [(0, 1142, false), (1, 573, true), (2, 569, true)]),
  (287, [(0, 575, true), (1, 571, true), (2, 1146, false)]),
  (289, [(0, 577, true), (1, 1158, false), (2, 581, true)]),
  (291, [(0, 1162, false), (1, 583, true), (2, 579, true)]),
  (293, [(0, 589, true), (1, 1174, false), (2, 585, true)]),
  (295, [(0, 587, true), (1, 1178, false), (2, 591, true)]),
  (297, [(0, 597, true), (1, 593, true), (2, 1190, false)]),
  (299, [(0, 1194, false), (1, 599, true), (2, 595, true)]),
  (301, [(0, 605, true), (1, 1206, false), (2, 601, true)]),
  (303, [(0, 603, true), (1, 1210, false), (2, 607, true)]),
  (305, [(0, 613, true), (1, 609, true), (2, 1222, false)]),
  (307, [(0, 1226, false), (1, 615, true), (2, 611, true)]),
  (309, [(0, 621, true), (1, 1238, false), (2, 617, true)]),
  (311, [(0, 1242, false), (1, 623, true), (2, 619, true)]),
  (313, [(0, 629, true), (1, 625, true), (2, 1254, false)]),
  (315, [(0, 631, true), (1, 627, true), (2, 1258, false)]),
  (317, [(0, 633, true), (1, 1270, false), (2, 637, true)]),
  (319, [(0, 635, true), (1, 1274, false), (2, 639, true)]),
  (321, [(0, 641, true), (1, 645, true), (2, 1286, false)]),
  (323, [(0, 643, true), (1, 647, true), (2, 1290, false)]),
  (325, [(0, 653, true), (1, 1302, false), (2, 649, true)]),
  (327, [(0, 651, true), (1, 1306, false), (2, 655, true)]),
  (329, [(0, 1318, false), (1, 661, true), (2, 657, true)]),
  (331, [(0, 1322, false), (1, 663, true), (2, 659, true)]),
  (333, [(0, 669, true), (1, 665, true), (2, 1334, false)]),
  (335, [(0, 671, true), (1, 667, true), (2, 1338, false)]),
  (337, [(0, 673, true), (1, 677, true), (2, 1350, false)]),
  (339, [(0, 1354, false), (1, 675, true), (2, 679, true)]),
  (341, [(0, 685, true), (1, 1366, false), (2, 681, true)]),
  (343, [(0, 683, true), (1, 687, true), (2, 1370, false)]),
  (345, [(0, 689, true), (1, 1382, false), (2, 693, true)]),
  (347, [(0, 695, true), (1, 1386, false), (2, 691, true)]),
  (349, [(0, 1398, false), (1, 697, true), (2, 701, true)]),
  (351, [(0, 703, true), (1, 699, true), (2, 1402, false)]),
  (353, [(0, 709, true), (1, 705, true), (2, 1414, false)]),
  (355, [(0, 1418, false), (1, 707, true), (2, 711, true)]),
  (357, [(0, 717, true), (1, 1430, false), (2, 713, true)]),
  (359, [(0, 1434, false), (1, 715, true), (2, 719, true)]),
  (361, [(0, 721, true), (1, 1446, false), (2, 725, true)]),
  (363, [(0, 723, true), (1, 727, true), (2, 1450, false)]),
  (365, [(0, 729, true), (1, 1462, false), (2, 733, true)]),
  (367, [(0, 731, true), (1, 1466, false), (2, 735, true)]),
  (369, [(0, 1478, false), (1, 741, true), (2, 737, true)]),
  (371, [(0, 739, true), (1, 743, true), (2, 1482, false)]),
  (373, [(0, 745, true), (1, 1494, false), (2, 749, true)]),
  (375, [(0, 747, true), (1, 751, true), (2, 1498, false)]),
  (377, [(0, 757, true), (1, 753, true), (2, 1510, false)]),
  (379, [(0, 1514, false), (1, 755, true), (2, 759, true)]),
  (381, [(0, 761, true), (1, 1526, false), (2, 765, true)]),
  (383, [(0, 763, true), (1, 767, true), (2, 1530, false)]),
  (385, [(0, 773, true), (1, 769, true), (2, 1542, false)]),
  (387, [(0, 1546, false), (1, 775, true), (2, 771, true)]),
  (389, [(0, 781, true), (1, 777, true), (2, 1558, false)]),
  (391, [(0, 783, true), (1, 779, true), (2, 1562, false)]),
  (393, [(0, 785, true), (1, 789, true), (2, 1574, false)]),
  (395, [(0, 787, true), (1, 791, true), (2, 1578, false)]),
  (397, [(0, 793, true), (1, 797, true), (2, 1590, false)]),
  (399, [(0, 795, true), (1, 799, true), (2, 1594, false)]),
  (401, [(0, 801, true), (1, 805, true), (2, 1606, false)]),
  (403, [(0, 803, true), (1, 807, true), (2, 1610, false)]),
  (405, [(0, 809, true), (1, 813, true), (2, 1622, false)]),
  (407, [(0, 815, true), (1, 811, true), (2, 1626, false)]),
  (409, [(0, 817, true), (1, 821, true), (2, 1638, false)]),
  (411, [(0, 1642, false), (1, 823, true), (2, 819, true)]),
  (413, [(0, 1654, false), (1, 825, true), (2, 829, true)]),
  (415, [(0, 831, true), (1, 1658, false), (2, 827, true)]),
  (417, [(0, 1670, false), (1, 837, true), (2, 833, true)]),
  (419, [(0, 839, true), (1, 835, true), (2, 1674, false)]),
  (421, [(0, 841, true), (1, 845, true), (2, 1686, false)]),
  (423, [(0, 1690, false), (1, 843, true), (2, 847, true)]),
  (425, [(0, 849, true), (1, 1702, false), (2, 853, true)]),
  (427, [(0, 851, true), (1, 1706, false), (2, 855, true)]),
  (429, [(0, 857, true), (1, 861, true), (2, 1718, false)]),
  (431, [(0, 1722, false), (1, 863, true), (2, 859, true)]),
  (433, [(0, 869, true), (1, 865, true), (2, 1734, false)]),
  (435, [(0, 1738, false), (1, 867, true), (2, 871, true)]),
  (437, [(0, 1750, false), (1, 873, true), (2, 877, true)]),
  (439, [(0, 875, true), (1, 879, true), (2, 1754, false)]),
  (441, [(0, 885, true), (1, 1766, false), (2, 881, true)]),
  (443, [(0, 887, true), (1, 883, true), (2, 1770, false)]),
  (445, [(0, 893, true), (1, 1782, false), (2, 889, true)]),
  (447, [(0, 891, true), (1, 1786, false), (2, 895, true)]),
  (449, [(0, 901, true), (1, 1798, false), (2, 897, true)]),
  (451, [(0, 1802, false), (1, 903, true), (2, 899, true)]),
  (453, [(0, 909, true), (1, 905, true), (2, 1814, false)]),
  (455, [(0, 907, true), (1, 911, true), (2, 1818, false)]),
  (457, [(0, 1830, false), (1, 917, true), (2, 913, true)]),
  (459, [(0, 1834, false), (1, 915, true), (2, 919, true)]),
  (461, [(0, 921, true), (1, 1846, false), (2, 925, true)]),
  (463, [(0, 923, true), (1, 927, true), (2, 1850, false)]),
  (465, [(0, 933, true), (1, 1862, false), (2, 929, true)]),
  (467, [(0, 935, true), (1, 931, true), (2, 1866, false)]),
  (469, [(0, 937, true), (1, 1878, false), (2, 941, true)]),
  (471, [(0, 939, true), (1, 943, true), (2, 1882, false)]),
  (473, [(0, 949, true), (1, 1894, false), (2, 945, true)]),
  (475, [(0, 947, true), (1, 951, true), (2, 1898, false)]),
  (477, [(0, 953, true), (1, 1910, false), (2, 957, true)]),
  (479, [(0, 959, true), (1, 955, true), (2, 1914, false)]),
  (481, [(0, 1926, false), (1, 965, true), (2, 961, true)]),
  (483, [(0, 963, true), (1, 1930, false), (2, 967, true)]),
  (485, [(0, 969, true), (1, 1942, false), (2, 973, true)]),
  (487, [(0, 1946, false), (1, 971, true), (2, 975, true)]),
  (489, [(0, 977, true), (1, 1958, false), (2, 981, true)]),
  (491, [(0, 1962, false), (1, 979, true), (2, 983, true)]),
  (493, [(0, 1974, false), (1, 985, true), (2, 989, true)]),
  (495, [(0, 991, true), (1, 987, true), (2, 1978, false)]),
  (497, [(0, 999, true), (1, 1994, false), (2, 995, true)]),
  (499, [(0, 993, true), (1, 1990, false), (2, 997, true)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified_binary_1000 : Nonempty (Solution 1000) :=
  ⟨{ lhs := sideList true cols1000, rhs := sideList false cols1000,
      valid := isPermOfRange_of_fastPermCheck (by decide +kernel),
      eqProd := designOK_balanced cols1000 (by decide +kernel) }⟩

end PowerProducts.Elegant

#print axioms PowerProducts.Elegant.certified_binary_1000
