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

def WuSeven.scan (p a : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x => safe p x && (if step p x = a then true else scan p a fuel (step p x))

theorem WuSeven.scan_spec {p a fuel x : ℕ} (h : scan p a fuel x = true) :
    ∃ L : ℕ, 0 < L ∧ orbit p x L = a ∧ ∀ n < L, safe p (orbit p x n) = true := by
  induction fuel generalizing x with
  | zero => simp [scan] at h
  | succ fuel ih =>
    simp only [scan, Bool.and_eq_true] at h
    by_cases hclose : step p x = a
    · refine ⟨1, by decide, hclose, fun n hn => ?_⟩
      obtain rfl : n = 0 := by omega
      exact h.1
    · have htail : scan p a fuel (step p x) = true := by simpa [hclose] using h.2
      obtain ⟨L, hL, hr, hs⟩ := ih htail
      have handoff (n : ℕ) : orbit p x (n + 1) = orbit p (step p x) n := by
        rw [Nat.add_comm, orbit_add]
        rfl
      refine ⟨L + 1, by omega, (handoff L).trans hr, fun n hn => ?_⟩
      cases n with
      | zero => exact h.1
      | succ n =>
        rw [handoff]
        exact hs n (by omega)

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

def WuSeven.primeScan (p : ℕ) : Bool :=
  if 2251 ≤ p ∨ p = 2 ∨ p = 1399 ∨ ¬ p.Prime then true
  else obstruction p || scan p (start p) 174 (start p)

theorem WuSeven.ordinary_safe {p n : ℕ} (hp : p.Prime) (hlt : p < 2251) (h2 : p ≠ 2) (he : p ≠ 1399)
    (hc : primeScan p = true) : safe p (orbit p (start p) n) = true := by
  have hc' : obstruction p = true ∨ scan p (start p) 174 (start p) = true := by
    simpa [primeScan, not_le.mpr hlt, hp, h2, he] using hc
  rcases hc' with ho | hscan
  · exact obstruction_sound hp h2 ho n
  obtain ⟨L, hL, hperiod, hsafe⟩ := scan_spec hscan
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
    ((List.range' 0 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_1 :
    ((List.range' 100 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_2 :
    ((List.range' 200 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_3 :
    ((List.range' 300 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_4 :
    ((List.range' 400 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_5 :
    ((List.range' 500 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_6 :
    ((List.range' 600 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_7 :
    ((List.range' 700 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_8 :
    ((List.range' 800 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_9 :
    ((List.range' 900 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_10 :
    ((List.range' 1000 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_11 :
    ((List.range' 1100 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_12 :
    ((List.range' 1200 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_13 :
    ((List.range' 1300 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_14 :
    ((List.range' 1400 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_15 :
    ((List.range' 1500 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_16 :
    ((List.range' 1600 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_17 :
    ((List.range' 1700 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_18 :
    ((List.range' 1800 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_19 :
    ((List.range' 1900 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_20 :
    ((List.range' 2000 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_21 :
    ((List.range' 2100 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunk_22 :
    ((List.range' 2200 100).all primeScan) = true := by
  decide +kernel

theorem WuSeven.scan_chunks (k : Fin 23) :
    ((List.range' (100 * k.val) 100).all primeScan) = true := by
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

theorem WuSeven.prime_scan_true {p : ℕ} (hp : p < 2251) : primeScan p = true := by
  let k : Fin 23 := ⟨p / 100, by omega⟩
  apply (List.all_eq_true.mp (scan_chunks k)) p
  apply List.mem_range'.mpr
  refine ⟨p % 100, Nat.mod_lt _ (by decide), ?_⟩
  dsimp [k]
  have h := Nat.mod_add_div p 100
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
