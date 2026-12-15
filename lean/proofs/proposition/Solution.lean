import Target

def WuSeven.start (p : ℕ) : ℕ := 2 ^ 68 % (p - 1)

def WuSeven.step (p x : ℕ) : ℕ := (2 ^ 300 % (p - 1)) * x % (p - 1)

def WuSeven.orbit (p x : ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 => step p (orbit p x n)

theorem WuSeven.orbit_start (p n : ℕ) :
    orbit p (start p) n = 2 ^ (300 * n + 68) % (p - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbit, ih, step, ← Nat.mul_mod, ← pow_add]
    congr 2
    omega

theorem WuSeven.orbit_add (p x n m : ℕ) :
    orbit p x (n + m) = orbit p (orbit p x n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, orbit, orbit, ih]

theorem WuSeven.orbit_period {p x L : ℕ} (h : orbit p x L = x) (n : ℕ) :
    orbit p x n = orbit p x (n % L) := by
  have hmul (k : ℕ) : orbit p x (L * k) = x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, orbit_add, ih, h]
  calc
    orbit p x n = orbit p x (L * (n / L) + n % L) := by
      congr 1
      exact (Nat.div_add_mod n L).symm
    _ = orbit p x (n % L) := by rw [orbit_add, hmul]

def WuSeven.powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, a, e =>
    if e = 0 then 1 % m else
      let z := powMod m fuel (a * a % m) (e / 2)
      if e % 2 = 0 then z else a * z % m

theorem WuSeven.powMod_spec (m fuel a e : ℕ) (he : e < 2 ^ fuel) :
    powMod m fuel a e = a ^ e % m := by
  induction fuel generalizing a e with
  | zero =>
    have hz : e = 0 := by simpa using Nat.lt_one_iff.mp he
    simp [powMod, hz]
  | succ fuel ih =>
    by_cases hz : e = 0
    · simp [powMod, hz]
    have he' : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at he
      omega
    have hpart : (a * a % m) ^ (e / 2) % m = a ^ (2 * (e / 2)) % m := by
      rw [pow_mul, pow_two]
      have hm : a * a % m ≡ a * a [MOD m] := Nat.mod_mod (a * a) m
      exact hm.pow _
    rw [powMod, ite_eq_right hz, ih _ _ he', hpart]
    split
    · rename_i h
      rw [show 2 * (e / 2) = e by omega]
    · rename_i h
      rw [Nat.mul_mod_mod, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]

def WuSeven.safe (p x : ℕ) : Bool :=
  if x + 2 < 4096 then decide ((powMod p 12 2 (x + 2) + 3) % p ≠ 0)
  else decide ((2 ^ (x + 2) + 3) % p ≠ 0)

theorem WuSeven.safe_spec (p x : ℕ) :
    safe p x = true ↔ (2 ^ (x + 2) + 3) % p ≠ 0 := by
  by_cases h : x + 2 < 4096
  · simp [safe, h, powMod_spec p 12 2 (x + 2) h]
  · simp [safe, h]

def WuSeven.cycleCheck (p a x : ℕ) : List ℕ → Bool
  | [] => decide (x = a)
  | y :: rest => decide (x = y) && safe p y && cycleCheck p a (step p y) rest

theorem WuSeven.cycleCheck_spec {p a x : ℕ} {states : List ℕ}
    (h : cycleCheck p a x states = true) :
    orbit p x states.length = a ∧ ∀ n < states.length, safe p (orbit p x n) = true := by
  induction states generalizing x with
  | nil =>
    have hxa : x = a := by simpa [cycleCheck] using h
    exact ⟨hxa, fun n hn => (Nat.not_lt_zero n hn).elim⟩
  | cons y rest ih =>
    simp only [cycleCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hxy, hy⟩, hrest⟩ := h
    subst x
    obtain ⟨hclose, hsafe⟩ := ih hrest
    have hstep (n : ℕ) : orbit p y (n + 1) = orbit p (step p y) n := by
      rw [Nat.add_comm, orbit_add]
      rfl
    refine ⟨by simpa only [List.length_cons, hstep] using hclose, ?_⟩
    intro n hn
    cases n with
    | zero => exact hy
    | succ n =>
      rw [hstep]
      exact hsafe n (by simpa using hn)

/-- Residue cycles for the primes that pass the modular obstruction check. -/
def WuSeven.cycleData : ℕ → List (ℕ × List ℕ)
  | 0 =>
    [(7, [4]), (13, [4]), (19, [4]), (31, [16]), (43, [4])]
  | 1 =>
    [(67, [58]), (79, [22])]
  | 2 =>
    [(103, [16, 52]), (109, [76, 40, 4]), (127, [4]), (139, [4, 124, 118, 70, 100, 64, 52, 94, 16, 82, 58])]
  | 3 =>
    [(151, [106]), (163, [22, 148, 112, 76, 40, 4, 130, 94, 58]), (181, [76]), (199, [58])]
  | 4 =>
    [(211, [46]), (223, [118, 34, 70]), (229, [196, 28, 4])]
  | 5 =>
    [(271, [76, 256, 166]), (277, [4, 124, 256, 208, 100, 64, 52, 232, 16, 220, 196]), (283, [118, 142, 190, 4, 196, 16, 220, 64, 34, 256, 136, 178, 262, 148, 202, 28, 244, 112, 130, 166, 238, 100, 106])]
  | 6 =>
    [(307, [220, 256]), (313, [256]), (331, [256])]
  | 7 =>
    [(367, [256]), (379, [130, 256, 4])]
  | 8 =>
    [(421, [256]), (439, [178, 256, 4])]
  | 9 =>
    [(463, [256]), (487, [184, 310, 274, 76, 202, 166, 454, 94, 58, 346, 472, 436, 238, 364, 328, 130, 256, 220, 22, 148, 112, 400, 40, 4, 292, 418, 382]), (499, [244, 124, 112, 310, 280, 28, 202, 70, 256, 424, 142, 64, 106, 160, 16, 400, 40, 4, 100, 10, 250, 274, 376, 436, 442, 94, 358, 484, 148, 214, 370, 286, 178, 466, 196, 418, 490, 298, 478, 496, 448])]
  | 10 =>
    [(523, [94, 364, 310, 112, 256, 436, 400]), (541, [76, 256, 436]), (547, [256])]
  | 11 =>
    [(571, [196, 256, 346])]
  | 12 =>
    [(607, [52]), (619, [262, 400, 238, 52, 136, 118, 166, 244, 448, 316, 256, 4, 58, 532, 298, 304, 82]), (631, [256]), (643, [616, 40, 136, 334, 622, 574, 154, 10, 34, 244, 316, 304, 520, 484, 490, 382, 400, 76, 130, 442, 604, 256, 100, 340, 514, 592, 472, 64, 346, 406, 610, 148, 118, 16, 568, 262, 634, 358, 190, 4, 142, 226, 640, 250, 208, 322, 196, 538, 160, 544, 52, 562, 370])]
  | 13 =>
    [(673, [256]), (691, [556, 676, 256, 346, 376, 616, 466, 646, 16, 496, 196])]
  | 14 =>
    [(709, [316, 28, 352, 76, 652, 4, 556, 112, 700, 304, 484, 16, 100, 448, 676, 508, 520, 64, 400, 376, 580, 616, 664, 256, 184, 88, 196, 340, 532]), (727, [520, 388, 256, 124, 718, 586, 454, 322, 190, 58, 652]), (733, [256]), (739, [256])]
  | 15 =>
    [(751, [106]), (757, [508, 256, 4]), (787, [778, 376, 406, 568, 28, 256, 544, 370, 688, 676, 454, 670, 736])]
  | 16 =>
    [(811, [346, 796, 436, 76, 526, 166, 616, 256, 706]), (823, [412, 670, 88, 598, 346, 16, 34, 586, 526, 604, 256, 544, 334, 196, 622, 808, 484]), (829, [4, 400, 256, 760, 652, 616, 328, 508, 292, 220, 472])]
  | 17 =>
    [(859, [256]), (883, [130, 382, 634, 4, 256, 508, 760])]
  | 18 =>
    [(907, [256]), (919, [832, 256, 220, 562, 526, 868]), (937, [256])]
  | 19 =>
    [(967, [4, 676, 256, 760, 928, 340, 466, 508, 844, 634, 886]), (991, [256])]
  | 20 =>
    [(1039, [406, 22, 850, 946, 220, 196, 118, 124, 922, 142, 202, 916, 382, 982, 856, 706, 478, 256, 832, 628, 484, 16, 52, 688, 160, 520, 652, 562, 10, 292, 430, 100, 844, 148, 1000, 136, 442, 658, 322, 268, 352, 106, 604])]
  | 21 =>
    [(1051, [256]), (1063, [670, 382, 706, 76, 652, 4, 202, 112, 346, 1012, 130, 724, 454, 94, 1030, 508, 166, 418, 400, 22, 580, 616, 310, 256, 184, 796, 904, 1048, 886]), (1087, [1066, 256, 850]), (1093, [256])]
  | 22 =>
    [(1117, [256]), (1123, [322, 256])]
  | 23 =>
    [(1171, [256])]
  | 24 =>
    [(1213, [52]), (1231, [256]), (1237, [880, 400, 856, 52, 136, 736, 784, 244, 448, 316, 256, 4, 676, 532, 916, 304, 700])]
  | 25 =>
    [(1279, [1012, 580, 292, 526, 256, 76, 382]), (1291, [226, 16, 766, 1036, 256, 646, 1096])]
  | 26 =>
    [(1303, [256]), (1321, [256]), (1327, [1036, 256])]
  | 27 =>
    [(1381, [556, 676, 256, 1036, 376, 616, 1156, 1336, 16, 496, 196])]
  | 28 =>
    [(1423, [184, 1354, 1138, 1156, 562, 256, 400, 1336, 310, 40, 418, 742, 4]), (1447, [226, 256])]
  | 29 =>
    [(1453, [520, 388, 256, 124, 1444, 1312, 1180, 1048, 916, 784, 652]), (1459, [1156, 310, 1246, 1048, 1174, 166, 940, 580, 544, 832, 1444, 922, 724, 850, 1300, 616, 256, 220, 508, 1120, 598, 400, 526, 976, 292, 1390, 1354, 184, 796, 274, 76, 202, 652, 1426, 1066, 1030, 1318, 472, 1408, 1210, 1336, 328, 1102, 742, 706, 994, 148, 1084, 886, 1012, 4, 778, 418, 382, 670, 1282, 760, 562, 688, 1138, 454, 94, 58, 346, 958, 436, 238, 364, 814, 130, 1228, 1192, 22, 634, 112, 1372, 40, 490, 1264, 904, 868]), (1471, [1306, 676, 46, 886, 256, 1096, 466]), (1483, [880, 256, 802])]
  | 30 =>
    [(1531, [526, 256]), (1543, [16, 772, 1012, 256])]
  | 31 =>
    [(1567, [616, 364, 1354, 1156, 256, 436, 400, 94, 1408, 832, 634, 1300, 1480, 1444, 1138, 886, 310, 112, 778, 958, 922]), (1579, [1138, 406, 1354, 178, 718, 148, 136, 850, 184, 1150, 1270, 442, 790, 598, 976, 1366, 1042, 1384, 760, 16, 100, 1414, 1342, 892, 52, 1114, 256, 22, 532, 958, 70, 832, 466, 940, 352, 622, 1126, 1120, 688, 1144, 838, 898, 484, 658, 562, 1540, 946, 784, 166, 1432, 1060, 1102, 970, 934, 1498, 1078, 820, 1180, 274, 1318, 742, 298, 1468, 496, 1522, 1228, 574, 826, 34, 1396, 46, 682, 712, 1294, 592, 544, 244, 736, 1444, 346, 190, 4, 814, 748, 730, 1012, 802, 1462, 64, 400, 922, 634, 412, 208, 1300, 1024, 88, 550, 676, 280, 172, 286, 604, 1408, 910, 1348, 1324, 1174, 1420, 196, 436, 358, 1054, 670, 1426, 628, 1558, 664, 994, 1084, 1252, 724, 580, 1258, 1156, 124, 1564, 1096, 538, 1390, 1192]), (1597, [424, 256, 4])]
  | 32 =>
    [(1621, [1156, 796, 436, 76, 1336, 976, 616, 256, 1516]), (1627, [988, 706, 1120, 616, 664, 40, 22, 256, 466])]
  | 33 =>
    [(1657, [832, 400, 256, 760, 1480, 616, 328, 1336, 1120, 1048, 472]), (1663, [1138, 832, 988, 550, 1588, 16, 850, 490, 478, 256, 304, 1192, 1000, 772, 1540, 790, 1042, 718, 1372, 1006, 52, 1516, 346]), (1669, [208, 1432, 364, 4, 220, 424, 1636, 1576, 1612, 256, 736, 448, 1288, 784, 1420, 1372, 400, 316, 700, 136, 808, 1072, 580]), (1699, [1576, 262, 1024, 334, 424, 1372, 1396, 64, 976, 1300, 298, 724, 4, 910, 718, 1186, 682, 1486, 1012, 1000, 1666, 1210, 1048, 700, 1336, 1696, 394, 490, 256, 508, 106, 1192, 1198, 16, 244, 1174, 1348, 1030, 850, 652, 604, 1570, 1444, 796, 1102, 250, 1690])]
  | 34 =>
    [(1723, [256]), (1747, [976, 1102, 382, 256])]
  | 35 =>
    [(1759, [1744, 1690, 172, 82, 1654, 1504, 22, 358, 232, 1378, 1168, 148, 970, 442, 640, 346, 676, 772, 736, 310, 250, 712, 1198, 796, 1606, 1522, 1114, 388, 880, 256, 490, 622, 1012, 646, 124, 100, 988, 1534, 670, 994, 1312, 94, 1210, 352, 454, 196, 952, 1108, 610, 1456, 40, 1450, 262, 268, 46, 1228, 1444, 484, 844, 1588, 430, 1084, 1498, 244, 934, 16, 580, 808, 1162, 370, 1546, 226, 1600]), (1783, [1642, 1444, 1246, 1048, 850, 652, 454, 256, 58])]
  | 36 =>
    [(1801, [256]), (1831, [256])]
  | 37 =>
    [(1867, [1462, 1636, 100, 1498, 160, 904, 256, 700, 1156, 1120, 730, 1792, 1168, 628, 376, 1378, 1348, 712, 664, 766, 316, 106, 1252, 916, 1630, 346, 742, 1300, 814, 214, 556]), (1879, [394, 316, 1426, 76, 652, 256, 1702, 1060, 1384, 1396, 214, 1144, 622])]
  | 39 =>
    [(1951, [256]), (1987, [256]), (1999, [562, 256, 1624])]
  | 40 =>
    [(2011, [406, 1576, 256, 766, 706, 1186, 1366, 1936, 1396, 1696, 1306]), (2029, [1504, 1660, 1816, 1972, 100, 256, 412, 568, 724, 880, 1036, 1192, 1348])]
  | 41 =>
    [(2083, [1978, 1156, 1084, 1564, 1834, 34, 1624, 46, 850, 1042, 1150, 430, 1066, 1684, 340, 1666, 460, 172, 10, 1090, 136, 250, 184, 1318, 4, 436, 1720, 100, 490, 1360, 418, 1840, 688, 40, 196, 544, 1000, 736, 1108, 16, 1744, 634, 400, 1960, 1276, 1672, 1114, 670, 160, 784, 94, 1918, 862, 268, 64, 730, 454, 1600, 1594, 940, 442, 292, 598, 640, 1054, 376, 1426, 1366, 1072, 256, 838, 1816, 154, 130, 1678, 1768, 1168, 310, 478, 52, 1504, 1540, 1300, 124, 1024, 1270, 1018, 616, 520, 466, 826, 508, 1240, 1912, 208, 1852, 1996, 1036, 496, 2014, 916, 1990, 382, 2080, 1864, 1222, 2032, 796, 1402, 832, 1162, 1738, 2062, 1984, 1810, 1582, 1714, 1528, 2074, 1210, 724, 1882, 1102, 1444, 1246, 484, 706, 2002, 1690, 994, 82, 610, 1948, 2050, 676, 814, 1282, 244, 1612, 820, 1936, 742, 1762, 514, 1894, 328, 358, 1546, 1954, 622, 1174, 964, 976, 202, 1198, 1498, 886, 802, 2056, 1330, 1312, 1432, 2020, 1570, 406, 532, 1774, 1822, 808, 628, 1828, 1462, 1126])]
  | 42 =>
    [(2131, [586, 1006, 1996, 526, 256, 76, 2086]), (2143, [1138, 256])]
  | 43 =>
    [(2179, [1246, 1840, 256, 850, 1444, 2038, 454, 1048, 1642, 58, 652])]
  | 44 =>
    [(2203, [1816, 4, 2008, 1702, 28, 844, 904, 196, 1504, 1924, 1372, 1720, 256, 796, 1030, 1792, 1168, 604, 1534, 1570, 2026, 1930, 2182, 970, 298, 2062, 184, 2086, 1222, 1288, 1390, 1948, 208, 922, 424, 1456, 2050, 766, 1384, 1138, 958, 880, 1360, 100, 1756, 712, 700, 1282, 580, 496, 166, 1858, 1270, 1162, 1996, 82, 1528, 760, 574, 1888, 916]), (2221, [2116, 256, 736]), (2239, [1828, 70, 916, 1372, 1840, 1378, 256, 1048, 94, 1294, 52, 1192, 124, 88, 640, 382, 1354, 2116, 130, 742, 310, 220, 1600, 2074, 28, 814, 1444, 736, 1894, 550, 1762])]
  | _ => []

def WuSeven.candidateCycle (p : ℕ) : List ℕ :=
  ((cycleData (p / 50)).lookup p).getD []

def WuSeven.certify (p : ℕ) : Bool :=
  let states := candidateCycle p
  !states.isEmpty && cycleCheck p (start p) (start p) states

def WuSeven.obstruction (p : ℕ) : Bool :=
  let d := (p - 1) / (start p).gcd (p - 1)
  if d < 4096 then decide (powMod p 12 (p - 3) d ≠ powMod p 12 4 d)
  else false

theorem WuSeven.obstruction_sound {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (ho : obstruction p = true) (n : ℕ) : safe p (orbit p (start p) n) = true := by
  let g := (start p).gcd (p - 1)
  let d := (p - 1) / g
  have hg : g ∣ p - 1 := Nat.gcd_dvd_right _ _
  have hprod : g * d = p - 1 := Nat.mul_div_cancel' hg
  have hd : d < 4096 := by
    by_contra h
    simp [obstruction, d, g, h] at ho
  have hbad : (p - 3) ^ d % p ≠ 4 ^ d % p := by
    simpa [obstruction, d, g, hd, powMod_spec p 12 _ d hd] using ho
  have hn : g ∣ orbit p (start p) n := by
    induction n with
    | zero => exact Nat.gcd_dvd_left _ _
    | succ n ih =>
      exact (Nat.dvd_mod_iff hg).mpr (dvd_mul_of_dvd_right ih _)
  obtain ⟨k, hk⟩ := hn
  apply (safe_spec _ _).mpr
  intro hz
  have hp3 : 3 ≤ p := by have h := hp.two_le; omega
  have hc : (p - 3) ≡ 2 ^ (orbit p (start p) n + 2) [MOD p] := by
    apply Nat.ModEq.add_right_cancel' 3
    change (p - 3 + 3) % p = _
    rw [Nat.sub_add_cancel hp3, Nat.mod_self, hz]
  have hF := Nat.ModEq.pow_card_sub_one_eq_one hp ((Nat.coprime_primes Nat.prime_two hp).2 h2.symm)
  have he : (g * k + 2) * d = (p - 1) * k + 2 * d := by rw [← hprod]; ring
  have h4 : 2 ^ ((orbit p (start p) n + 2) * d) ≡ 4 ^ d [MOD p] := by
    rw [hk, he, pow_add, pow_mul, pow_mul]
    have hcycle : (2 ^ (p - 1)) ^ k ≡ 1 [MOD p] := by simpa only [one_pow] using hF.pow k
    have four : (2 : ℕ) ^ 2 = 4 := by decide
    rw [four]
    simpa only [one_mul] using hcycle.mul (Nat.ModEq.refl (4 ^ d))
  exact hbad ((hc.pow d).trans (by rwa [← pow_mul]))

def WuSeven.trialFactors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

def WuSeven.hasSmallProperFactor (p : ℕ) : Bool :=
  trialFactors.any fun d => decide (d < p ∧ p % d = 0)

theorem WuSeven.noSmallProperFactor {p : ℕ} (hp : p.Prime) :
    hasSmallProperFactor p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨d, hd, htest⟩ := List.any_eq_true.mp h
  obtain ⟨hlt, hmod⟩ := of_decide_eq_true htest
  have hd2 : 2 ≤ d := by
    have hAll : trialFactors.all (fun x => decide (2 ≤ x)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hAll d hd)
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_iff_mod_eq_zero.mpr hmod) with he | he <;> omega

def WuSeven.primeScan (p : ℕ) : Bool :=
  if 2251 ≤ p ∨ p = 2 ∨ p = 1399 ∨ p < 2 ∨ hasSmallProperFactor p = true then true
  else obstruction p || certify p

theorem WuSeven.ordinary_safe {p n : ℕ} (hp : p.Prime) (hlt : p < 2251) (h2 : p ≠ 2) (he : p ≠ 1399)
    (hc : primeScan p = true) : safe p (orbit p (start p) n) = true := by
  have hc' : obstruction p = true ∨ certify p = true := by
    simpa [primeScan, not_le.mpr hlt, not_lt.mpr hp.two_le, noSmallProperFactor hp, h2, he] using hc
  rcases hc' with ho | hscan
  · exact obstruction_sound hp h2 ho n
  simp only [certify, Bool.and_eq_true, Bool.not_eq_true'] at hscan
  obtain ⟨hperiod, hsafe⟩ := cycleCheck_spec hscan.2
  have hL : 0 < (candidateCycle p).length := by
    cases hstates : candidateCycle p with
    | nil => simp [hstates] at hscan
    | cons x xs => simp
  rw [orbit_period hperiod]
  exact hsafe _ (Nat.mod_lt _ hL)

theorem WuSeven.exponent_reduce {p e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    (2 ^ (e + 2) + 3) % p = (2 ^ (e % (p - 1) + 2) + 3) % p := by
  have hcoprime : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 h2.symm
  have hF := Nat.ModEq.pow_card_sub_one_eq_one hp hcoprime
  have hdiv := Nat.mod_add_div e (p - 1)
  have he : e + 2 = (e % (p - 1) + 2) + (p - 1) * (e / (p - 1)) := by omega
  change (2 ^ (e + 2) + 3) ≡ (2 ^ (e % (p - 1) + 2) + 3) [MOD p]
  rw [he, pow_add, pow_mul]
  have hcycle : (2 ^ (p - 1)) ^ (e / (p - 1)) ≡ 1 [MOD p] := by
    simpa only [one_pow] using hF.pow (e / (p - 1))
  simpa only [mul_one] using ((Nat.ModEq.refl (2 ^ (e % (p - 1) + 2))).mul hcycle).add_right 3

theorem WuSeven.term_mod {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (n : ℕ) :
    (2 ^ (2 ^ (300 * n + 68) + 2) + 3) % p =
      (2 ^ (orbit p (start p) n + 2) + 3) % p := by
  rw [orbit_start]
  exact exponent_reduce hp h2

theorem WuSeven.scan_chunk_0 :
    ((List.range' 0 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_1 :
    ((List.range' 50 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_2 :
    ((List.range' 100 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_3 :
    ((List.range' 150 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_4 :
    ((List.range' 200 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_5 :
    ((List.range' 250 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_6 :
    ((List.range' 300 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_7 :
    ((List.range' 350 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_8 :
    ((List.range' 400 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_9 :
    ((List.range' 450 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_10 :
    ((List.range' 500 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_11 :
    ((List.range' 550 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_12 :
    ((List.range' 600 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_13 :
    ((List.range' 650 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_14 :
    ((List.range' 700 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_15 :
    ((List.range' 750 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_16 :
    ((List.range' 800 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_17 :
    ((List.range' 850 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_18 :
    ((List.range' 900 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_19 :
    ((List.range' 950 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_20 :
    ((List.range' 1000 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_21 :
    ((List.range' 1050 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_22 :
    ((List.range' 1100 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_23 :
    ((List.range' 1150 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_24 :
    ((List.range' 1200 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_25 :
    ((List.range' 1250 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_26 :
    ((List.range' 1300 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_27 :
    ((List.range' 1350 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_28 :
    ((List.range' 1400 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_29 :
    ((List.range' 1450 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_30 :
    ((List.range' 1500 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_31 :
    ((List.range' 1550 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_32 :
    ((List.range' 1600 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_33 :
    ((List.range' 1650 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_34 :
    ((List.range' 1700 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_35 :
    ((List.range' 1750 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_36 :
    ((List.range' 1800 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_37 :
    ((List.range' 1850 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_38 :
    ((List.range' 1900 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_39 :
    ((List.range' 1950 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_40 :
    ((List.range' 2000 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_41 :
    ((List.range' 2050 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_42 :
    ((List.range' 2100 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_43 :
    ((List.range' 2150 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_44 :
    ((List.range' 2200 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_45 :
    ((List.range' 2250 50).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunks (k : Fin 46) :
    ((List.range' (50 * k.val) 50).all primeScan) = true := by
  fin_cases k
  · exact scan_chunk_0
  · exact scan_chunk_1
  · exact scan_chunk_2
  · exact scan_chunk_3
  · exact scan_chunk_4
  · exact scan_chunk_5
  · exact scan_chunk_6
  · exact scan_chunk_7
  · exact scan_chunk_8
  · exact scan_chunk_9
  · exact scan_chunk_10
  · exact scan_chunk_11
  · exact scan_chunk_12
  · exact scan_chunk_13
  · exact scan_chunk_14
  · exact scan_chunk_15
  · exact scan_chunk_16
  · exact scan_chunk_17
  · exact scan_chunk_18
  · exact scan_chunk_19
  · exact scan_chunk_20
  · exact scan_chunk_21
  · exact scan_chunk_22
  · exact scan_chunk_23
  · exact scan_chunk_24
  · exact scan_chunk_25
  · exact scan_chunk_26
  · exact scan_chunk_27
  · exact scan_chunk_28
  · exact scan_chunk_29
  · exact scan_chunk_30
  · exact scan_chunk_31
  · exact scan_chunk_32
  · exact scan_chunk_33
  · exact scan_chunk_34
  · exact scan_chunk_35
  · exact scan_chunk_36
  · exact scan_chunk_37
  · exact scan_chunk_38
  · exact scan_chunk_39
  · exact scan_chunk_40
  · exact scan_chunk_41
  · exact scan_chunk_42
  · exact scan_chunk_43
  · exact scan_chunk_44
  · exact scan_chunk_45

theorem WuSeven.prime_scan_true {p : ℕ} (hp : p < 2251) : primeScan p = true := by
  let k : Fin 46 := ⟨p / 50, by omega⟩
  apply (List.all_eq_true.mp (scan_chunks k)) p
  apply List.mem_range'.mpr
  refine ⟨p % 50, Nat.mod_lt _ (by decide), ?_⟩
  dsimp [k]
  have h := Nat.mod_add_div p 50
  omega

theorem WuSeven.exceptional_safe (n : ℕ) (hn : n % 29 ≠ 19) :
    safe 1399 (orbit 1399 (start 1399) n) = true := by
  have hcycle : orbit 1399 (start 1399) 29 = start 1399 := by decide +kernel
  rw [orbit_period hcycle]
  have hsmall : n % 29 < 29 := Nat.mod_lt _ (by decide)
  generalize hk : n % 29 = k at *
  have hcheck : ∀ j : Fin 29, j.val ≠ 19 →
      safe 1399 (orbit 1399 (start 1399) j.val) = true := by
    intro j
    fin_cases j <;> decide +kernel
  exact hcheck ⟨k, hsmall⟩ hn

theorem WuSeven.factor_2251 (n : ℕ) : 2251 ∣ 2 ^ (2 ^ (300 * n + 68) + 2) + 3 := by
  have hp : Nat.Prime 2251 := by norm_num
  have hcycle : orbit 2251 (start 2251) 1 = start 2251 := by decide +kernel
  rw [Nat.dvd_iff_mod_eq_zero, term_mod hp (by decide), orbit_period hcycle, Nat.mod_one]
  decide +kernel

theorem WuSeven.exclude_prime {p : ℕ} (hp : p.Prime) (hlt : p < 2251)
    {n : ℕ} (hn : n % 29 ≠ 19) :
    ¬ p ∣ 2 ^ (2 ^ (300 * n + 68) + 2) + 3 := by
  by_cases h2 : p = 2
  · subst p
    have hpw : 2 ∣ (2 : ℕ) ^ (2 ^ (300 * n + 68) + 2) :=
      dvd_pow_self 2 (Nat.succ_ne_zero _)
    intro hd
    have hthree := Nat.dvd_sub hd hpw
    rw [Nat.add_sub_cancel_left] at hthree
    norm_num at hthree
  · have hs : safe p (orbit p (start p) n) = true := by
      by_cases he : p = 1399
      · subst p
        exact exceptional_safe n hn
      · exact ordinary_safe hp hlt h2 he (prime_scan_true hlt)
    rw [Nat.dvd_iff_mod_eq_zero, term_mod hp h2]
    exact (safe_spec p _).mp hs

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  let N : ℕ := 2 ^ (2 ^ (300 * n + 68) + 2) + 3
  have hN : N ≠ 1 := Nat.ne_of_gt ((by decide : 1 < 3).trans_le (Nat.le_add_left 3 _))
  have hp := Nat.minFac_prime hN
  apply le_antisymm (Nat.minFac_le_of_dvd (by decide) (WuSeven.factor_2251 n))
  by_contra! hlt
  exact WuSeven.exclude_prime hp hlt hn (Nat.minFac_dvd N)
