module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolae Mihalache, Francois Vigneron,
   "Factorization of the quadratic Misiurewicz-Thurston polynomials", arXiv:2506.17662,
   https://arxiv.org/abs/2506.17662. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17662.MisiurewiczPolynomials

/-!
# Complete Factorization of Quadratic Misiurewicz–Thurston Polynomials

This module formalizes the main factorization theorem (Theorem 2, `thm:fact_mis`), its proof in
Section 2 (`par:factorization`), the quotient factorization remark (`eq:polyMisSimple`), the
composite-period example $q_{2,4}$ / $s_{2,4}$, and integer coefficient lifts of $m_{\ell, n}$
(`eq:mis_red`) from Nicolae Mihalache and François Vigneron, *Factorization of the quadratic
Misiurewicz-Thurston polynomials* (`arXiv:2506.17662`):

- The hyperbolic multiplicity function $\eta_\ell(k) = \lfloor (\ell - 1) / k \rfloor + 2$
  (`hyperbolicMultiplicity`, `eq:defMultHyp`), the floor-divisibility identities
  (`div_eq_sum_ite_dvd`, `div_eq_card_filter_Icc_dvd`, `eq:floorSumDelta`), and the step
  recurrence (`hyperbolicMultiplicity_pred`, `eq:recEta`).
- Degree consistency (`sum_hyperbolicMultiplicity_card_eq`, `eq:MisDeg`) via Möbius inversion.
- Trailing coefficient stabilization $p_n(z) \equiv p_{n+k}(z) \pmod{z^{n+1}}$ and the exact
  multiplicity $\ell + 1 = \eta_\ell(1)$ of $0 \in \mathrm{Hyp}(1)$ in $q_{\ell, n}$
  (`rootMultiplicity_zero_misiurewiczPoly`).
- **Theorem 2 (`misiurewiczPoly_eq_prod`, `eq:MisFactor`)**: for all $\ell \in \mathbb{N}$ and
  $n \ge 1$,
  $$q_{\ell, n}(z) = \prod_{k \mid n} \left( h_k(z)^{\eta_\ell(k)}
    \prod_{j = 2}^{\ell} m_{j, k}(z) \right),$$
  together with the exact root-multiplicity characterization
  (`rootMultiplicity_misiurewiczPoly_of_mem_hyperbolicCenters`,
  `rootMultiplicity_misiurewiczPoly_of_mem_misiurewiczPoints`).
- **Remark (`simpleMisiurewiczQuot_eq_prod`, `eq:polyMisSimple`)**, the inductive divisibility
  step (`prod_gleasonPoly_gcd_mul_prod_misiurewiczReducedPoly_mul_dvd`, `eq:proofB`), and
  **Example** (`card_hyperbolicCenters_four`, `misiurewiczPoly_two_four`,
  `simpleMisiurewiczQuot_two_four`,
  `gleasonPoly_four_sq_dvd_and_not_cube_dvd_misiurewiczPoly_two_four`).
-/

public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_2506_17662

/-! ### Hyperbolic multiplicity `η_ℓ(k)` and floor-divisibility identities -/

/-- The hyperbolic multiplicity $\eta_\ell(k) := \lfloor (\ell - 1) / k \rfloor + 2$ for
$\ell \in \mathbb{N}$ and $k \ge 1$ (`eq:defMultHyp`). At $\ell = 0$ and $k \ge 1$,
$\lfloor -1 / k \rfloor + 2 = 1$. -/
@[expose] def hyperbolicMultiplicity (ℓ k : ℕ) : ℕ :=
  (((ℓ : ℤ) - 1) / (k : ℤ) + 2).toNat

/-- At $\ell = 0$ and $k \ge 1$, $\eta_0(k) = 1$. -/
@[simp] theorem hyperbolicMultiplicity_zero_left {k : ℕ} (hk : 1 ≤ k) :
    hyperbolicMultiplicity 0 k = 1 := by
  rcases Nat.exists_eq_add_of_le hk with ⟨r, rfl⟩
  rw [add_comm, hyperbolicMultiplicity,
    show ((0 : ℕ) : ℤ) - 1 = Int.negSucc 0 by norm_num,
    Int.negSucc_ediv]
  · change (-((0 : ℤ) / ↑(r + 1) + 1) + 2).toNat = 1
    rw [Int.zero_ediv]
    norm_num
  · positivity

/-- For $\ell \ge 1$ and $k \ge 1$, $\eta_\ell(k) = (\ell - 1) / k + 2$. -/
@[simp] theorem hyperbolicMultiplicity_of_one_le {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) :
    hyperbolicMultiplicity ℓ k = (ℓ - 1) / k + 2 := by
  rcases Nat.exists_eq_add_of_le hk with ⟨r, rfl⟩
  have hsub : ((ℓ : ℤ) - 1) = (((ℓ - 1 : ℕ)) : ℤ) := by omega
  rw [hyperbolicMultiplicity, hsub, ← Int.natCast_ediv]
  norm_cast

private lemma int_ediv_eq_floor {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [FloorRing R] (a : ℤ) {b : ℤ} (hb : 0 < b) :
    a / b = ⌊(a : R) / (b : R)⌋ := by
  have hbR : (0 : R) < (b : R) := Int.cast_pos.mpr hb
  symm
  rw [Int.floor_eq_iff]
  refine ⟨(le_div_iff₀ hbR).mpr ?_, (div_lt_iff₀ hbR).mpr ?_⟩
  · exact_mod_cast Int.ediv_mul_le a hb.ne'
  · exact_mod_cast Int.lt_ediv_add_one_mul_self a hb

private lemma hyperbolicMultiplicity_cast_int {ℓ k : ℕ} (hk : 1 ≤ k) :
    (hyperbolicMultiplicity ℓ k : ℤ) = ((ℓ : ℤ) - 1) / (k : ℤ) + 2 := by
  rcases ℓ with _ | ℓ
  · rw [hyperbolicMultiplicity_zero_left hk]
    rcases Nat.exists_eq_add_of_le hk with ⟨r, rfl⟩
    rw [add_comm, show ((0 : ℕ) : ℤ) - 1 = Int.negSucc 0 by norm_num, Int.negSucc_ediv]
    · change (1 : ℤ) = 2 + -((0 : ℤ) / ↑(1 + r) + 1)
      rw [Int.zero_ediv]
      norm_num
    · positivity
  · rw [hyperbolicMultiplicity_of_one_le (by omega) hk]
    have hsub : (((ℓ + 1 : ℕ) : ℤ) - 1) = ((ℓ : ℕ) : ℤ) := by omega
    rw [hsub, ← Int.natCast_ediv]
    norm_cast

/-- Rational floor formula for $\eta_\ell(k)$ (`eq:defMultHyp`, `MisFactor.tex:277-280`): for
$\ell \in \mathbb{N}$ and $k \ge 1$, $\eta_\ell(k) =
  \lfloor (\ell - 1) / k \rfloor + 2$ in $\mathbb{Q}$. -/
theorem hyperbolicMultiplicity_eq_floor_rat {ℓ k : ℕ} (hk : 1 ≤ k) :
    (hyperbolicMultiplicity ℓ k : ℤ) = ⌊((ℓ : ℚ) - 1) / (k : ℚ)⌋ + 2 := by
  rw [hyperbolicMultiplicity_cast_int hk,
    int_ediv_eq_floor (R := ℚ) ((ℓ : ℤ) - 1) (by omega)]
  push_cast
  rfl

/-- Real floor formula for $\eta_\ell(k)$ (`eq:defMultHyp`, `MisFactor.tex:277-280`): for
$\ell \in \mathbb{N}$ and $k \ge 1$, $\eta_\ell(k) =
  \lfloor (\ell - 1) / k \rfloor + 2$ in $\mathbb{R}$. -/
theorem hyperbolicMultiplicity_eq_floor_real {ℓ k : ℕ} (hk : 1 ≤ k) :
    (hyperbolicMultiplicity ℓ k : ℤ) = ⌊((ℓ : ℝ) - 1) / (k : ℝ)⌋ + 2 := by
  rw [hyperbolicMultiplicity_cast_int hk,
    int_ediv_eq_floor (R := ℝ) ((ℓ : ℤ) - 1) (by omega)]
  push_cast
  rfl

/-- At $\ell = 1$ and $k \ge 1$, $\eta_1(k) = 2$. -/
theorem hyperbolicMultiplicity_one_left {k : ℕ} (hk : 1 ≤ k) :
    hyperbolicMultiplicity 1 k = 2 := by
  simp [hyperbolicMultiplicity_of_one_le le_rfl hk]

/-- At $k = 1$, $\eta_\ell(1) = \ell + 1$ for every $\ell \in \mathbb{N}$. -/
@[simp] theorem hyperbolicMultiplicity_one_right (ℓ : ℕ) :
    hyperbolicMultiplicity ℓ 1 = ℓ + 1 := by
  rcases ℓ with _ | ℓ
  · simp
  · simp

/-- Floor-divisibility identity (`eq:floorSumDelta`): for $m \in \mathbb{N}$ and $k \ge 1$,
$\lfloor m / k \rfloor = \sum_{j = 1}^{m} \mathbf{1}_{k \mid j}$. -/
theorem div_eq_sum_ite_dvd (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    m / k = ∑ j ∈ Finset.Icc 1 m, if k ∣ j then 1 else 0 := by
  have hk_pos : 0 < k := hk
  induction m with
  | zero => simp
  | succ r ih =>
    have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [Nat.succ_div, ih, hIcc, Finset.sum_insert hnot]
    ring

/-- Divisor-counting cardinality form of `eq:floorSumDelta` (`MisFactor.tex:315`): for
$m \in \mathbb{N}$ and $k \ge 1$,
$\lfloor m / k \rfloor = \lvert \{ j \in [1, m] : k \mid j \} \rvert$. -/
theorem div_eq_card_filter_Icc_dvd (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    m / k = ((Finset.Icc 1 m).filter fun j => k ∣ j).card := by
  rw [div_eq_sum_ite_dvd m hk, Finset.card_filter]

/-- Recurrence relation for $\eta_\ell(k)$ (`eq:recEta`): for $\ell \ge 2$ and $k \ge 1$,
$\eta_{\ell - 1}(k) = \eta_\ell(k) - 1$ if $k \mid \ell - 1$, and $\eta_\ell(k)$ otherwise. -/
theorem hyperbolicMultiplicity_pred {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 1 ≤ k) :
    hyperbolicMultiplicity (ℓ - 1) k =
      if k ∣ ℓ - 1 then hyperbolicMultiplicity ℓ k - 1 else hyperbolicMultiplicity ℓ k := by
  rw [hyperbolicMultiplicity_of_one_le (by omega) hk,
    hyperbolicMultiplicity_of_one_le (by omega) hk]
  have hpred2 : ℓ - 1 - 1 = ℓ - 2 := by omega
  have hsucc : ℓ - 1 = (ℓ - 2) + 1 := by omega
  rw [hpred2, hsucc, Nat.succ_div, ← hsucc]
  set q : ℕ := (ℓ - 2) / k
  by_cases hdiv : k ∣ ℓ - 1 <;> simp [hdiv]

/-- Möbius inversion identity for $2^n$ (`MisFactor.tex:320`): for every $n \ge 1$,
$\sum_{k \mid n} \sum_{m \mid k} \mu(k / m) 2^m = 2^n$. -/
theorem sum_divisor_moebius_two_pow {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ n.divisors, ∑ m ∈ k.divisors,
      (ArithmeticFunction.moebius (k / m) : ℤ) * 2 ^ m = 2 ^ n := by
  have hinner : ∀ k ∈ n.divisors,
      ∑ m ∈ k.divisors, (ArithmeticFunction.moebius (k / m) : ℤ) * 2 ^ m =
        2 * ((hyperbolicCenters k).card : ℤ) := by
    intro k hk
    rw [card_hyperbolicCenters (Nat.pos_of_mem_divisors hk), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := Nat.pos_of_mem_divisors hm
    have hexp : m = (m - 1) + 1 := by omega
    rw [show (2 : ℤ) ^ m = (2 : ℤ) ^ (m - 1) * 2 by rw [← pow_succ, ← hexp]]
    ring
  have hsum_hyp : ∑ k ∈ n.divisors, ((hyperbolicCenters k).card : ℤ) = (2 : ℤ) ^ (n - 1) := by
    have hdeg := congr_arg Polynomial.natDegree (mandelbrotPoly_eq_prod_gleasonPoly hn)
    rw [natDegree_mandelbrotPoly hn,
      Polynomial.natDegree_prod _ _ (fun k _ => gleasonPoly_ne_zero k)] at hdeg
    simp only [natDegree_gleasonPoly] at hdeg
    exact_mod_cast hdeg.symm
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hsum_hyp, ← pow_succ',
    show (n - 1) + 1 = n by omega]

/-! ### Degree consistency (`eq:MisDeg`) -/

private lemma sum_two_pow_Icc {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (∑ j ∈ Finset.Icc 2 ℓ, 2 ^ (j - 1)) + 2 = 2 ^ ℓ := by
  rcases Nat.exists_eq_add_of_le hℓ with ⟨m, rfl⟩
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hIcc : Finset.Icc 2 (2 + (m + 1)) = insert (2 + (m + 1)) (Finset.Icc 2 (2 + m)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : 2 + (m + 1) ∉ Finset.Icc 2 (2 + m) := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hpow : 2 ^ (2 + (m + 1)) = 2 ^ (2 + m) + 2 ^ (2 + (m + 1) - 1) := by
      have hexp : 2 + (m + 1) = (2 + m) + 1 := by omega
      rw [hexp, pow_succ]
      simp only [Nat.add_sub_cancel]
      ring
    linarith [ih (by omega)]

/-- Degree consistency identity (`eq:MisDeg`): for every $\ell \in \mathbb{N}$ and $n \ge 1$,
$$\sum_{k \mid n} \left( \eta_\ell(k) \lvert \mathrm{Hyp}(k) \rvert +
  \sum_{j = 2}^{\ell} \lvert \mathrm{Mis}(j, k) \rvert \right) = 2^{\ell + n - 1}.$$ -/
theorem sum_hyperbolicMultiplicity_card_eq (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ n.divisors,
        (hyperbolicMultiplicity ℓ k * (hyperbolicCenters k).card +
          ∑ j ∈ Finset.Icc 2 ℓ, (misiurewiczPoints j k).card) =
      2 ^ (ℓ + n - 1) := by
  have hdeg_n := congr_arg Polynomial.natDegree (mandelbrotPoly_eq_prod_gleasonPoly hn)
  rw [natDegree_mandelbrotPoly hn,
    Polynomial.natDegree_prod _ _ (fun k _ => gleasonPoly_ne_zero k)] at hdeg_n
  simp only [natDegree_gleasonPoly] at hdeg_n
  rcases ℓ with _ | ℓ
  · simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 2), Finset.sum_empty, add_zero,
      zero_add]
    have hsum1 : ∑ k ∈ n.divisors, hyperbolicMultiplicity 0 k * (hyperbolicCenters k).card =
        ∑ k ∈ n.divisors, (hyperbolicCenters k).card := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hyperbolicMultiplicity_zero_left (Nat.pos_of_mem_divisors hk), one_mul]
    rw [hsum1, ← hdeg_n]
  · rcases ℓ with _ | ℓ
    · simp only [Finset.Icc_eq_empty_of_lt (by decide : 1 < 2), Finset.sum_empty, add_zero]
      have hsum2 : ∑ k ∈ n.divisors, hyperbolicMultiplicity 1 k * (hyperbolicCenters k).card =
          2 * ∑ k ∈ n.divisors, (hyperbolicCenters k).card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hyperbolicMultiplicity_one_left (Nat.pos_of_mem_divisors hk)]
      rw [hsum2, ← hdeg_n, show 1 + n - 1 = (n - 1) + 1 by omega, pow_succ]
      ring
    · set L : ℕ := ℓ + 2
      have hinner : ∀ k ∈ n.divisors,
          hyperbolicMultiplicity L k + ∑ j ∈ Finset.Icc 2 L, misiurewiczCountFactor j k =
            2 ^ L := by
        intro k hk
        have hk_pos : 1 ≤ k := Nat.pos_of_mem_divisors hk
        have hIcc_shift :
            (∑ j ∈ Finset.Icc 2 L, if k ∣ j - 1 then (1 : ℕ) else 0) =
              ∑ i ∈ Finset.Icc 1 (L - 1), if k ∣ i then 1 else 0 := by
          refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_Icc] at hj ⊢
            omega
          · intro j₁ hj₁ j₂ hj₂ heq
            simp only [Finset.mem_Icc] at hj₁ hj₂
            omega
          · intro i hi
            simp only [Finset.mem_Icc] at hi
            refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _
            rfl
        have hsum_Phi : (∑ j ∈ Finset.Icc 2 L, misiurewiczCountFactor j k) +
            (L - 1) / k = ∑ j ∈ Finset.Icc 2 L, 2 ^ (j - 1) := by
          rw [div_eq_sum_ite_dvd (L - 1) hk_pos, ← hIcc_shift, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
          have hj0 : j ≠ 0 := by omega
          have hpow1 : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow
          by_cases hkj : k ∣ j - 1
          · simp [misiurewiczCountFactor_def, hj0, hkj, Nat.sub_add_cancel hpow1]
          · simp [misiurewiczCountFactor_def, hj0, hkj]
        rw [hyperbolicMultiplicity_of_one_le (by omega) hk_pos]
        have hpow_tot := sum_two_pow_Icc (by omega : 2 ≤ L)
        omega
      have htot : ∑ k ∈ n.divisors,
            (hyperbolicMultiplicity L k * (hyperbolicCenters k).card +
              ∑ j ∈ Finset.Icc 2 L, (misiurewiczPoints j k).card) =
          2 ^ L * ∑ k ∈ n.divisors, (hyperbolicCenters k).card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hmis_sum : ∑ j ∈ Finset.Icc 2 L, (misiurewiczPoints j k).card =
            (∑ j ∈ Finset.Icc 2 L, misiurewiczCountFactor j k) *
              (hyperbolicCenters k).card := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ =>
            card_misiurewiczPoints j (Nat.pos_of_mem_divisors hk)
        rw [hmis_sum, ← Nat.add_mul, hinner k hk]
      have hexp : L + n - 1 = L + (n - 1) := by dsimp [L]; omega
      rw [htot, ← hdeg_n, hexp, pow_add 2 L (n - 1)]

/-! ### Trailing coefficient stabilization and multiplicity at `0 ∈ Hyp(1)` -/

private lemma X_dvd_mandelbrotPoly {m : ℕ} (hm : 1 ≤ m) :
    Polynomial.X ∣ Complex.mandelbrotPoly m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · rw [Complex.mandelbrotPoly_succ]
      exact dvd_add (dvd_pow (ih (by omega)) (by decide : 2 ≠ 0)) dvd_rfl

private lemma X_sq_dvd_mandelbrotPoly_sub_X {m : ℕ} (hm : 1 ≤ m) :
    Polynomial.X ^ 2 ∣ Complex.mandelbrotPoly m - Polynomial.X := by
  rcases eq_or_lt_of_le hm with rfl | hgt
  · simp
  · have hm1 : m = (m - 1) + 1 := by omega
    rw [hm1, Complex.mandelbrotPoly_succ, add_sub_cancel_right]
    exact pow_dvd_pow_of_dvd (X_dvd_mandelbrotPoly (by omega)) 2

/-- Trailing coefficient stabilization (`MisFactor.tex:328`): for all $n, k \in \mathbb{N}$,
$z^{n + 1} \mid p_{n + k}(z) - p_n(z)$. -/
theorem X_pow_dvd_mandelbrotPoly_sub (n k : ℕ) :
    Polynomial.X ^ (n + 1) ∣
      Complex.mandelbrotPoly (n + k) - Complex.mandelbrotPoly n := by
  induction n with
  | zero =>
    rw [zero_add, pow_one, Complex.mandelbrotPoly_zero, sub_zero]
    rcases k with _ | k
    · simp
    · exact X_dvd_mandelbrotPoly (by omega)
  | succ n ih =>
    rcases n with _ | n
    · rw [zero_add, Complex.mandelbrotPoly_one,
        show 1 + k = k + 1 by ring, Complex.mandelbrotPoly_succ, add_sub_cancel_right]
      rcases k with _ | k
      · simp
      · exact pow_dvd_pow_of_dvd (X_dvd_mandelbrotPoly (Nat.succ_pos k)) 2
    · have hrew : (n + 1) + 1 + k = ((n + 1) + k) + 1 := by ring
      rw [hrew, Complex.mandelbrotPoly_succ, Complex.mandelbrotPoly_succ,
        add_sub_add_right_eq_sub, sq_sub_sq]
      have hsum : Polynomial.X ∣
          Complex.mandelbrotPoly ((n + 1) + k) + Complex.mandelbrotPoly (n + 1) :=
        dvd_add (X_dvd_mandelbrotPoly (by omega))
          (X_dvd_mandelbrotPoly (Nat.succ_pos n))
      have hmul := mul_dvd_mul hsum ih
      rwa [mul_comm Polynomial.X, ← pow_succ] at hmul

/-- Trailing congruence for $q_{\ell, n}$ (`MisFactor.tex:333`): for all $\ell \ge 1$ and $n \ge 1$,
$z^{\ell + 2} \mid q_{\ell, n}(z) - 2^{\ell - 1} z^{\ell + 1}$. -/
theorem X_pow_dvd_misiurewiczPoly_sub_monomial {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    Polynomial.X ^ (ℓ + 2) ∣
      misiurewiczPoly ℓ n - Polynomial.C ((2 : ℂ) ^ (ℓ - 1)) * Polynomial.X ^ (ℓ + 1) := by
  rcases Nat.exists_eq_add_of_le hℓ with ⟨r, rfl⟩
  induction r with
  | zero =>
    simp only [add_zero, misiurewiczPoly_one_left, tsub_self, pow_zero, map_one, one_mul]
    obtain ⟨R, hR⟩ := X_sq_dvd_mandelbrotPoly_sub_X hn
    have hp : Complex.mandelbrotPoly n = Polynomial.X + Polynomial.X ^ 2 * R := by
      linear_combination hR
    refine ⟨2 * R + Polynomial.X * R ^ 2, ?_⟩
    rw [hp]
    ring
  | succ r ih =>
    have hih := ih (by omega)
    obtain ⟨A, hA⟩ := hih
    have hq_prev : misiurewiczPoly (1 + r) n =
        Polynomial.C ((2 : ℂ) ^ r) * Polynomial.X ^ (1 + r + 1) +
          Polynomial.X ^ (1 + r + 2) * A := by
      have hsub : 1 + r - 1 = r := by omega
      rw [hsub] at hA
      linear_combination hA
    obtain ⟨B, hB⟩ := X_sq_dvd_mandelbrotPoly_sub_X (by omega : 1 ≤ 1 + r)
    have hp_prev : Complex.mandelbrotPoly (1 + r) = Polynomial.X + Polynomial.X ^ 2 * B := by
      linear_combination hB
    have hstep_eq : misiurewiczPoly (1 + (r + 1)) n =
        misiurewiczPoly (1 + r) n *
          (misiurewiczPoly (1 + r) n + Polynomial.C 2 * Complex.mandelbrotPoly (1 + r)) := by
      rw [show 1 + (r + 1) = (1 + r) + 1 by ring, misiurewiczPoly_succ_left,
        simpleMisiurewiczQuot_of_one_le (by omega),
        show (1 + r) + 1 + n - 1 = (1 + r) + n by omega,
        show (1 + r) + 1 - 1 = 1 + r by omega, misiurewiczPoly_def]
      simp only [map_ofNat]
      ring
    have hexp1 : 1 + r + 1 = r + 2 := by ring
    have hexp2 : 1 + r + 2 = r + 3 := by ring
    have hexp3 : 1 + (r + 1) - 1 = r + 1 := by omega
    have hexp4 : 1 + (r + 1) + 1 = r + 3 := by ring
    have hexp5 : 1 + (r + 1) + 2 = r + 4 := by ring
    rw [hstep_eq, hq_prev, hp_prev, hexp1, hexp2, hexp3, hexp4, hexp5]
    refine ⟨Polynomial.C ((2 : ℂ) ^ r) *
        (Polynomial.C ((2 : ℂ) ^ r) * Polynomial.X ^ r +
          Polynomial.X ^ (r + 1) * A + Polynomial.C 2 * B) +
      A * (Polynomial.C 2 + Polynomial.X *
        (Polynomial.C ((2 : ℂ) ^ r) * Polynomial.X ^ r +
          Polynomial.X ^ (r + 1) * A + Polynomial.C 2 * B)), ?_⟩
    simp only [pow_succ, map_pow, map_mul, map_ofNat]
    ring

private lemma rootMultiplicity_eq_of_dvd_of_not_dvd {P : ℂ[X]} (hP : P ≠ 0) {z : ℂ} {m : ℕ}
    (hdvd : (Polynomial.X - Polynomial.C z) ^ m ∣ P)
    (hnot : ¬ ((Polynomial.X - Polynomial.C z) ^ (m + 1) ∣ P)) :
    P.rootMultiplicity z = m :=
  le_antisymm
    ((Polynomial.rootMultiplicity_le_iff hP z m).mpr hnot)
    ((Polynomial.le_rootMultiplicity_iff hP).mpr hdvd)

/-- For all $\ell \in \mathbb{N}$ and $n \ge 1$, the root multiplicity of $0 \in \mathrm{Hyp}(1)$
in $q_{\ell, n}$ is $\ell + 1 = \eta_\ell(1)$ (`MisFactor.tex:335`). -/
theorem rootMultiplicity_zero_misiurewiczPoly (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (misiurewiczPoly ℓ n).rootMultiplicity 0 = hyperbolicMultiplicity ℓ 1 := by
  rw [hyperbolicMultiplicity_one_right]
  have hdvd1 : (Polynomial.X - Polynomial.C (0 : ℂ)) ^ (ℓ + 1) ∣ misiurewiczPoly ℓ n := by
    simp only [map_zero, sub_zero, misiurewiczPoly_def]
    exact X_pow_dvd_mandelbrotPoly_sub ℓ n
  have hnot : ¬ ((Polynomial.X - Polynomial.C (0 : ℂ)) ^ (ℓ + 2) ∣ misiurewiczPoly ℓ n) := by
    simp only [map_zero, sub_zero]
    rcases ℓ with _ | ℓ
    · intro hdvd2
      obtain ⟨R, hR⟩ := X_sq_dvd_mandelbrotPoly_sub_X hn
      have hp : Complex.mandelbrotPoly n = Polynomial.X + Polynomial.X ^ 2 * R := by
        linear_combination hR
      rw [misiurewiczPoly_zero_left, hp] at hdvd2
      have hX2 : Polynomial.X ^ 2 ∣ Polynomial.X :=
        (dvd_add_left (dvd_mul_right _ _)).mp hdvd2
      have hdeg := Polynomial.natDegree_le_of_dvd hX2 Polynomial.X_ne_zero
      simp at hdeg
    · intro hdvd2
      have hdvd_diff := dvd_sub (X_pow_dvd_misiurewiczPoly_sub_monomial (by omega) hn) hdvd2
      have hterm : Polynomial.X ^ (ℓ + 1 + 2) ∣
          Polynomial.C ((2 : ℂ) ^ (ℓ + 1 - 1)) * Polynomial.X ^ (ℓ + 1 + 1) := by
        simpa using hdvd_diff
      have hne : Polynomial.C ((2 : ℂ) ^ (ℓ + 1 - 1)) * Polynomial.X ^ (ℓ + 1 + 1) ≠ 0 := by
        refine mul_ne_zero ?_ (pow_ne_zero _ Polynomial.X_ne_zero)
        exact Polynomial.C_ne_zero.mpr (pow_ne_zero _ (by norm_num))
      have hdeg := Polynomial.natDegree_le_of_dvd hterm hne
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C_mul_X_pow _ _
        (pow_ne_zero _ (by norm_num))] at hdeg
      omega
  exact rootMultiplicity_eq_of_dvd_of_not_dvd (misiurewiczPoly_ne_zero ℓ hn) hdvd1 hnot

/-- Second form of the difference-of-squares recurrence (`eq:factorDiffSquares`,
`MisFactor.tex:349`): for all $\ell, n \in \mathbb{N}$,
$q_{\ell + 1, n}(z) = q_{\ell, n}(z) (q_{\ell, n}(z) + 2 p_\ell(z))$. -/
theorem misiurewiczPoly_succ_left_eq_mul_add_two_mul (ℓ n : ℕ) :
    misiurewiczPoly (ℓ + 1) n =
      misiurewiczPoly ℓ n * (misiurewiczPoly ℓ n + 2 * Complex.mandelbrotPoly ℓ) := by
  rw [misiurewiczPoly_succ_left, simpleMisiurewiczQuot_of_one_le (by omega),
    show ℓ + 1 + n - 1 = ℓ + n by omega, Nat.add_sub_cancel, misiurewiczPoly_def]
  ring

/-! ### Main Factorization Theorem (`thm:fact_mis`, `eq:MisFactor`) -/

private lemma isCoprime_of_separable_of_disjoint {P Q : ℂ[X]} (hP : P.Separable) (_hQ : Q.Separable)
    (hdisj : ∀ z : ℂ, P.eval z = 0 → Q.eval z = 0 → False) : IsCoprime P Q := by
  set g : ℂ[X] := EuclideanDomain.gcd P Q
  have hgP : g ∣ P := EuclideanDomain.gcd_dvd_left P Q
  have hgQ : g ∣ Q := EuclideanDomain.gcd_dvd_right P Q
  have hg0 : g ≠ 0 := fun h0 => hP.ne_zero (zero_dvd_iff.mp (h0 ▸ hgP))
  by_cases hdeg : g.natDegree = 0
  · obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hdeg
    have ha0 : a ≠ 0 := fun h0 => hg0 (by rw [← ha, h0, map_zero])
    rcases (isUnit_C.mpr (Ne.isUnit ha0)).exists_left_inv with ⟨w, hw⟩
    refine ⟨w * EuclideanDomain.gcdA P Q, w * EuclideanDomain.gcdB P Q, ?_⟩
    calc
      w * EuclideanDomain.gcdA P Q * P + w * EuclideanDomain.gcdB P Q * Q
          = w * (P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q) := by ring
      _ = w * g := by rw [← EuclideanDomain.gcd_eq_gcd_ab P Q]
      _ = 1 := by rw [← ha, hw]
  · have hdeg_pos : 0 < g.degree := by
      rw [Polynomial.degree_eq_natDegree hg0]
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root g hdeg_pos.ne'
    rw [Polynomial.IsRoot] at hc
    exact False.elim (hdisj c
      (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hgP hc)
      (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hgQ hc))

private noncomputable def misFactorProd (ℓ n : ℕ) : ℂ[X] :=
  ∏ k ∈ n.divisors,
    (gleasonPoly k ^ hyperbolicMultiplicity ℓ k *
      ∏ j ∈ Finset.Icc 2 ℓ, misiurewiczReducedPoly j k)

private lemma monic_misFactorProd (ℓ n : ℕ) : (misFactorProd ℓ n).Monic := by
  refine Polynomial.monic_prod_of_monic _ _ fun k _ => ?_
  refine ((monic_gleasonPoly k).pow _).mul ?_
  exact Polynomial.monic_prod_of_monic _ _ fun j _ => monic_misiurewiczReducedPoly j k

private lemma natDegree_misFactorProd (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (misFactorProd ℓ n).natDegree = 2 ^ (ℓ + n - 1) := by
  rw [misFactorProd, Polynomial.natDegree_prod _ _ (fun k _ =>
      mul_ne_zero (pow_ne_zero _ (gleasonPoly_ne_zero k))
        (Finset.prod_ne_zero_iff.mpr fun j _ => misiurewiczReducedPoly_ne_zero j k))]
  have hcongr : ∀ k ∈ n.divisors,
      (gleasonPoly k ^ hyperbolicMultiplicity ℓ k *
        ∏ j ∈ Finset.Icc 2 ℓ, misiurewiczReducedPoly j k).natDegree =
      hyperbolicMultiplicity ℓ k * (hyperbolicCenters k).card +
        ∑ j ∈ Finset.Icc 2 ℓ, (misiurewiczPoints j k).card := by
    intro k _
    rw [Polynomial.natDegree_mul (pow_ne_zero _ (gleasonPoly_ne_zero k))
          (Finset.prod_ne_zero_iff.mpr fun j _ => misiurewiczReducedPoly_ne_zero j k),
      Polynomial.natDegree_pow, natDegree_gleasonPoly,
      Polynomial.natDegree_prod _ _ (fun j _ => misiurewiczReducedPoly_ne_zero j k)]
    simp only [natDegree_misiurewiczReducedPoly]
  rw [Finset.sum_congr rfl hcongr, sum_hyperbolicMultiplicity_card_eq ℓ hn]

private lemma gleasonPoly_one_eq_X : gleasonPoly 1 = Polynomial.X := by
  rw [gleasonPoly_def, hyperbolicCenters_one, Finset.prod_singleton, map_zero, sub_zero]

/-- **Theorem 2 (`thm:fact_mis`, `eq:MisFactor`)**: for every $\ell \in \mathbb{N}$ and $n \ge 1$,
the Misiurewicz–Thurston polynomial $q_{\ell, n}(z)$ factors completely into reduced Gleason
polynomials $h_k(z)$ and reduced Misiurewicz polynomials $m_{j, k}(z)$ as
$$q_{\ell, n}(z) = \prod_{k \mid n} \left( h_k(z)^{\eta_\ell(k)}
  \prod_{j = 2}^{\ell} m_{j, k}(z) \right).$$ -/
theorem misiurewiczPoly_eq_prod (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    misiurewiczPoly ℓ n =
      ∏ k ∈ n.divisors,
        (gleasonPoly k ^ hyperbolicMultiplicity ℓ k *
          ∏ j ∈ Finset.Icc 2 ℓ, misiurewiczReducedPoly j k) := by
  change misiurewiczPoly ℓ n = misFactorProd ℓ n
  induction ℓ with
  | zero =>
    rw [misiurewiczPoly_zero_left, mandelbrotPoly_eq_prod_gleasonPoly hn, misFactorProd]
    refine Finset.prod_congr rfl fun k hk => ?_
    simp [hyperbolicMultiplicity_zero_left (Nat.pos_of_mem_divisors hk)]
  | succ ℓ ih =>
    rcases ℓ with _ | ℓ
    · rw [misiurewiczPoly_one_left, mandelbrotPoly_eq_prod_gleasonPoly hn, misFactorProd,
        ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k hk => ?_
      simp [hyperbolicMultiplicity_one_left (Nat.pos_of_mem_divisors hk)]
    · set L : ℕ := ℓ + 2
      have hL_pred : L - 1 = ℓ + 1 := by dsimp [L]
      have hfactor_cop : ∀ k ∈ n.divisors,
          IsCoprime (gleasonPoly k ^ hyperbolicMultiplicity L k)
            (∏ j ∈ Finset.Icc 2 L, misiurewiczReducedPoly j k) := by
        intro k hk
        have hk1 : 1 ≤ k := Nat.pos_of_mem_divisors hk
        refine IsCoprime.pow_left (IsCoprime.prod_right fun j hj => ?_)
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        refine isCoprime_of_separable_of_disjoint
          (separable_gleasonPoly k) (separable_misiurewiczReducedPoly j k) fun z hz1 hz2 => ?_
        rw [eval_gleasonPoly_eq_zero_iff, ← misiurewiczPoints_zero_left] at hz1
        rw [eval_misiurewiczReducedPoly_eq_zero_iff] at hz2
        have hdisj := misiurewiczPoints_disjoint (ℓ₁ := 0) (n₁ := k) (ℓ₂ := j) (n₂ := k)
          hk1 hk1 (by intro h; injection h with h1 _; exact absurd h1 (by omega))
        exact Finset.disjoint_left.mp hdisj hz1 hz2
      have hpair_cop : (n.divisors : Set ℕ).Pairwise fun k₁ k₂ =>
          IsCoprime
            (gleasonPoly k₁ ^ hyperbolicMultiplicity L k₁ *
              ∏ j ∈ Finset.Icc 2 L, misiurewiczReducedPoly j k₁)
            (gleasonPoly k₂ ^ hyperbolicMultiplicity L k₂ *
              ∏ j ∈ Finset.Icc 2 L, misiurewiczReducedPoly j k₂) := by
        intro k₁ hk₁_mem k₂ hk₂_mem hne
        have hk₁ : 1 ≤ k₁ := Nat.pos_of_mem_divisors hk₁_mem
        have hk₂ : 1 ≤ k₂ := Nat.pos_of_mem_divisors hk₂_mem
        refine IsCoprime.mul_left ?_ ?_
        · refine IsCoprime.mul_right ?_ ?_
          · refine IsCoprime.pow_left (IsCoprime.pow_right ?_)
            refine isCoprime_of_separable_of_disjoint
              (separable_gleasonPoly k₁) (separable_gleasonPoly k₂) fun z hz1 hz2 => ?_
            rw [eval_gleasonPoly_eq_zero_iff] at hz1 hz2
            exact Finset.disjoint_left.mp (hyperbolicCenters_disjoint hne) hz1 hz2
          · refine IsCoprime.pow_left (IsCoprime.prod_right fun j hj => ?_)
            have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
            refine isCoprime_of_separable_of_disjoint
              (separable_gleasonPoly k₁) (separable_misiurewiczReducedPoly j k₂) fun z hz1 hz2 => ?_
            rw [eval_gleasonPoly_eq_zero_iff, ← misiurewiczPoints_zero_left] at hz1
            rw [eval_misiurewiczReducedPoly_eq_zero_iff] at hz2
            have hdisj := misiurewiczPoints_disjoint (ℓ₁ := 0) (n₁ := k₁) (ℓ₂ := j) (n₂ := k₂)
              hk₁ hk₂ (by intro h; injection h with h1 _; exact absurd h1 (by omega))
            exact Finset.disjoint_left.mp hdisj hz1 hz2
        · refine IsCoprime.prod_left fun j₁ hj₁ => IsCoprime.mul_right ?_ ?_
          · have hj₁2 : 2 ≤ j₁ := (Finset.mem_Icc.mp hj₁).1
            refine IsCoprime.pow_right (isCoprime_of_separable_of_disjoint
              (separable_misiurewiczReducedPoly j₁ k₁) (separable_gleasonPoly k₂)
              fun z hz1 hz2 => ?_)
            rw [eval_misiurewiczReducedPoly_eq_zero_iff] at hz1
            rw [eval_gleasonPoly_eq_zero_iff, ← misiurewiczPoints_zero_left] at hz2
            have hdisj := misiurewiczPoints_disjoint (ℓ₁ := j₁) (n₁ := k₁) (ℓ₂ := 0) (n₂ := k₂)
              hk₁ hk₂ (by intro h; injection h with h1 _; exact absurd h1 (by omega))
            exact Finset.disjoint_left.mp hdisj hz1 hz2
          · refine IsCoprime.prod_right fun j₂ hj₂ => ?_
            refine isCoprime_of_separable_of_disjoint
              (separable_misiurewiczReducedPoly j₁ k₁)
              (separable_misiurewiczReducedPoly j₂ k₂) fun z hz1 hz2 => ?_
            rw [eval_misiurewiczReducedPoly_eq_zero_iff] at hz1 hz2
            have hdisj := misiurewiczPoints_disjoint (ℓ₁ := j₁) (n₁ := k₁) (ℓ₂ := j₂) (n₂ := k₂)
              hk₁ hk₂ (fun hpair => hne (Prod.mk.inj hpair).2)
            exact Finset.disjoint_left.mp hdisj hz1 hz2
      have hdvd_tot : misFactorProd L n ∣ misiurewiczPoly L n := by
        refine Finset.prod_dvd_of_coprime hpair_cop fun k hk => ?_
        have hk_dvd : k ∣ n := (Nat.mem_divisors.mp hk).1
        have hk_pos : 1 ≤ k := Nat.pos_of_mem_divisors hk
        refine (hfactor_cop k hk).mul_dvd ?_ ?_
        · by_cases hk1 : k = 1
          · subst hk1
            rw [gleasonPoly_one_eq_X, hyperbolicMultiplicity_one_right, misiurewiczPoly_def]
            exact X_pow_dvd_mandelbrotPoly_sub L n
          · have hpred_dvd : gleasonPoly k ^ hyperbolicMultiplicity (L - 1) k ∣
                misiurewiczPoly (L - 1) n := by
              rw [hL_pred, ih]
              have hterm_dvd :
                  gleasonPoly k ^ hyperbolicMultiplicity (ℓ + 1) k *
                    ∏ j ∈ Finset.Icc 2 (ℓ + 1), misiurewiczReducedPoly j k ∣
                  misFactorProd (ℓ + 1) n :=
                Finset.dvd_prod_of_mem _ hk
              exact dvd_trans (dvd_mul_right _ _) hterm_dvd
            rw [hyperbolicMultiplicity_pred (by omega : 2 ≤ L) hk_pos] at hpred_dvd
            by_cases hkL1 : k ∣ L - 1
            · simp only [hkL1, ↓reduceIte] at hpred_dvd
              have hη_ge2 : 2 ≤ hyperbolicMultiplicity L k := by
                rw [hyperbolicMultiplicity_of_one_le (by omega) hk_pos]
                exact Nat.le_add_left 2 _
              have hexp_eq : hyperbolicMultiplicity L k =
                  (hyperbolicMultiplicity L k - 1) + 1 := by omega
              have hdvd_p : gleasonPoly k ∣ Complex.mandelbrotPoly (L - 1) := by
                rw [mandelbrotPoly_eq_prod_gleasonPoly (by omega : 1 ≤ L - 1)]
                exact Finset.dvd_prod_of_mem _
                  (Nat.mem_divisors.mpr ⟨hkL1, by dsimp [L]; omega⟩)
              have hdvd_q1 : gleasonPoly k ∣ misiurewiczPoly (L - 1) n :=
                dvd_trans (dvd_pow_self _ (by omega : hyperbolicMultiplicity L k - 1 ≠ 0))
                  hpred_dvd
              have hdvd_s : gleasonPoly k ∣ simpleMisiurewiczQuot L n := by
                rw [simpleMisiurewiczQuot_of_one_le (by omega),
                  show L + n - 1 = (L - 1) + n by omega,
                  show Complex.mandelbrotPoly ((L - 1) + n) + Complex.mandelbrotPoly (L - 1) =
                    misiurewiczPoly (L - 1) n + 2 * Complex.mandelbrotPoly (L - 1) by
                    rw [misiurewiczPoly_def]; ring]
                exact dvd_add hdvd_q1 (dvd_mul_of_dvd_right hdvd_p _)
              have hstep : misiurewiczPoly L n =
                  misiurewiczPoly (L - 1) n * simpleMisiurewiczQuot L n := by
                rw [show L = (L - 1) + 1 by omega]
                exact misiurewiczPoly_succ_left (L - 1) n
              rw [hexp_eq, pow_succ, hstep]
              exact mul_dvd_mul hpred_dvd hdvd_s
            · simp only [hkL1, ↓reduceIte] at hpred_dvd
              exact dvd_trans hpred_dvd
                (misiurewiczPoly_dvd_of_le_left (by omega : L - 1 ≤ L) n)
        · refine Finset.prod_dvd_of_coprime ?_ fun j hj => ?_
          · intro j₁ _ j₂ _ hne
            refine isCoprime_of_separable_of_disjoint
              (separable_misiurewiczReducedPoly j₁ k)
              (separable_misiurewiczReducedPoly j₂ k) fun z hz1 hz2 => ?_
            rw [eval_misiurewiczReducedPoly_eq_zero_iff] at hz1 hz2
            have hdisj := misiurewiczPoints_disjoint (ℓ₁ := j₁) (n₁ := k) (ℓ₂ := j₂) (n₂ := k)
              hk_pos hk_pos (fun hpair => hne (Prod.mk.inj hpair).1)
            exact Finset.disjoint_left.mp hdisj hz1 hz2
          · have hj_le : j ≤ L := (Finset.mem_Icc.mp hj).2
            exact dvd_trans (misiurewiczReducedPoly_dvd_misiurewiczPoly j hk_pos)
              (dvd_trans (misiurewiczPoly_dvd_of_dvd_right j hn hk_dvd)
                (misiurewiczPoly_dvd_of_le_left hj_le n))
      exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (monic_misFactorProd L n) (monic_misiurewiczPoly L hn) hdvd_tot
        (by rw [natDegree_misFactorProd L hn, natDegree_misiurewiczPoly L hn])

/-! ### Root multiplicity characterization (`MisFactor.tex:281-282`) -/

private lemma rootMultiplicity_pow_of_ne_zero {P : ℂ[X]} (hP : P ≠ 0) (z : ℂ) (k : ℕ) :
    (P ^ k).rootMultiplicity z = k * P.rootMultiplicity z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hP) hP), ih]
    ring

private lemma rootMultiplicity_finset_prod_of_ne_zero {ι : Type*} (s : Finset ι) (f : ι → ℂ[X])
    (hf : ∀ i ∈ s, f i ≠ 0) (z : ℂ) :
    (∏ i ∈ s, f i).rootMultiplicity z = ∑ i ∈ s, (f i).rootMultiplicity z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (hf a (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma rootMultiplicity_separable_of_eval_eq_zero {P : ℂ[X]} (hP : P.Separable) {z : ℂ}
    (hz : P.eval z = 0) : P.rootMultiplicity z = 1 := by
  have hdvd1 : (Polynomial.X - Polynomial.C z) ^ 1 ∣ P := by
    rw [pow_one]
    exact Polynomial.dvd_iff_isRoot.mpr hz
  have hnot2 : ¬ ((Polynomial.X - Polynomial.C z) ^ 2 ∣ P) := by
    rintro ⟨Q, rfl⟩
    obtain ⟨u, v, huv⟩ := (hP : IsCoprime _ _)
    have h1 := congr_arg (Polynomial.eval z) huv
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow] at h1
  exact rootMultiplicity_eq_of_dvd_of_not_dvd hP.ne_zero hdvd1 hnot2

private lemma rootMultiplicity_gleason_mul_misiurewiczReduced (ℓ d : ℕ) (z : ℂ) :
    (gleasonPoly d ^ hyperbolicMultiplicity ℓ d *
      ∏ j ∈ Finset.Icc 2 ℓ, misiurewiczReducedPoly j d).rootMultiplicity z =
    hyperbolicMultiplicity ℓ d * (gleasonPoly d).rootMultiplicity z +
      ∑ j ∈ Finset.Icc 2 ℓ, (misiurewiczReducedPoly j d).rootMultiplicity z := by
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero
        (pow_ne_zero _ (gleasonPoly_ne_zero d))
        (Finset.prod_ne_zero_iff.mpr fun j _ => misiurewiczReducedPoly_ne_zero j d)),
    rootMultiplicity_pow_of_ne_zero (gleasonPoly_ne_zero d),
    rootMultiplicity_finset_prod_of_ne_zero _ _
      (fun j _ => misiurewiczReducedPoly_ne_zero j d)]

/-- Root-multiplicity characterization in Theorem 2 (`MisFactor.tex:281-282`):
if $k \mid n$ and $z \in \mathrm{Hyp}(k)$, then $z$ is a root of $q_{\ell, n}$ of exact
multiplicity $\eta_\ell(k)$. -/
theorem rootMultiplicity_misiurewiczPoly_of_mem_hyperbolicCenters (ℓ : ℕ) {n k : ℕ} (hn : 1 ≤ n)
    (hkn : k ∣ n) {z : ℂ} (hz : z ∈ hyperbolicCenters k) :
    (misiurewiczPoly ℓ n).rootMultiplicity z = hyperbolicMultiplicity ℓ k := by
  have hk_mem : k ∈ n.divisors := Nat.mem_divisors.mpr ⟨hkn, by omega⟩
  rw [misiurewiczPoly_eq_prod ℓ hn,
    rootMultiplicity_finset_prod_of_ne_zero _ _ (fun d _ =>
      mul_ne_zero (pow_ne_zero _ (gleasonPoly_ne_zero d))
        (Finset.prod_ne_zero_iff.mpr fun j _ => misiurewiczReducedPoly_ne_zero j d)),
    Finset.sum_eq_single k]
  · rw [rootMultiplicity_gleason_mul_misiurewiczReduced,
      rootMultiplicity_separable_of_eval_eq_zero (separable_gleasonPoly k)
        (eval_gleasonPoly_eq_zero_iff.mpr hz),
      mul_one]
    have hsum0 : ∑ j ∈ Finset.Icc 2 ℓ, (misiurewiczReducedPoly j k).rootMultiplicity z = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      refine Polynomial.rootMultiplicity_eq_zero fun heval => ?_
      rw [Polynomial.IsRoot, eval_misiurewiczReducedPoly_eq_zero_iff] at heval
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hk1 : 1 ≤ k := (mem_hyperbolicCenters_iff.mp hz).1
      have hdisj := misiurewiczPoints_disjoint (ℓ₁ := 0) (n₁ := k) (ℓ₂ := j) (n₂ := k)
        hk1 hk1 (by intro h; injection h with h1 _; exact absurd h1 (by omega))
      rw [misiurewiczPoints_zero_left] at hdisj
      exact Finset.disjoint_left.mp hdisj hz heval
    rw [hsum0, add_zero]
  · intro d hd_mem hdk
    rw [rootMultiplicity_gleason_mul_misiurewiczReduced]
    have hg0 : (gleasonPoly d).rootMultiplicity z = 0 := by
      refine Polynomial.rootMultiplicity_eq_zero fun heval => ?_
      rw [Polynomial.IsRoot, eval_gleasonPoly_eq_zero_iff] at heval
      exact Finset.disjoint_left.mp (hyperbolicCenters_disjoint hdk.symm) hz heval
    have hm0 : ∑ j ∈ Finset.Icc 2 ℓ, (misiurewiczReducedPoly j d).rootMultiplicity z = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      refine Polynomial.rootMultiplicity_eq_zero fun heval => ?_
      rw [Polynomial.IsRoot, eval_misiurewiczReducedPoly_eq_zero_iff] at heval
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hk1 : 1 ≤ k := (mem_hyperbolicCenters_iff.mp hz).1
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_mem
      have hdisj := misiurewiczPoints_disjoint (ℓ₁ := 0) (n₁ := k) (ℓ₂ := j) (n₂ := d)
        hk1 hd1 (by intro h; injection h with h1 _; exact absurd h1 (by omega))
      rw [misiurewiczPoints_zero_left] at hdisj
      exact Finset.disjoint_left.mp hdisj hz heval
    rw [hg0, mul_zero, hm0, add_zero]
  · intro hnot
    exact absurd hk_mem hnot

/-- Simple-root part of Theorem 2 (`MisFactor.tex:282`): if $2 \le j \le \ell$, $k \mid n$, and
$z \in \mathrm{Mis}(j, k)$, then $(q_{\ell, n}).\mathrm{rootMultiplicity}(z) = 1$. -/
theorem rootMultiplicity_misiurewiczPoly_of_mem_misiurewiczPoints {ℓ j n k : ℕ} (hj2 : 2 ≤ j)
    (hjℓ : j ≤ ℓ) (hn : 1 ≤ n) (hkn : k ∣ n) {z : ℂ} (hz : z ∈ misiurewiczPoints j k) :
    (misiurewiczPoly ℓ n).rootMultiplicity z = 1 := by
  have hk_mem : k ∈ n.divisors := Nat.mem_divisors.mpr ⟨hkn, by omega⟩
  have hj_mem : j ∈ Finset.Icc 2 ℓ := Finset.mem_Icc.mpr ⟨hj2, hjℓ⟩
  have hk1 : 1 ≤ k := ((mem_misiurewiczPoints_iff (by omega : 1 ≤ j)).mp hz).1
  rw [misiurewiczPoly_eq_prod ℓ hn,
    rootMultiplicity_finset_prod_of_ne_zero _ _ (fun d _ =>
      mul_ne_zero (pow_ne_zero _ (gleasonPoly_ne_zero d))
        (Finset.prod_ne_zero_iff.mpr fun i _ => misiurewiczReducedPoly_ne_zero i d)),
    Finset.sum_eq_single k]
  · rw [rootMultiplicity_gleason_mul_misiurewiczReduced]
    have hg0 : (gleasonPoly k).rootMultiplicity z = 0 := by
      refine Polynomial.rootMultiplicity_eq_zero fun heval => ?_
      rw [Polynomial.IsRoot, eval_gleasonPoly_eq_zero_iff, ← misiurewiczPoints_zero_left] at heval
      have hdisj := misiurewiczPoints_disjoint (ℓ₁ := 0) (n₁ := k) (ℓ₂ := j) (n₂ := k)
        hk1 hk1 (by intro h; injection h with h1 _; exact absurd h1 (by omega))
      exact Finset.disjoint_left.mp hdisj heval hz
    rw [hg0, mul_zero, zero_add, Finset.sum_eq_single j]
    · exact rootMultiplicity_separable_of_eval_eq_zero (separable_misiurewiczReducedPoly j k)
        (eval_misiurewiczReducedPoly_eq_zero_iff.mpr hz)
    · intro i _ hij
      refine Polynomial.rootMultiplicity_eq_zero fun heval => ?_
      rw [Polynomial.IsRoot, eval_misiurewiczReducedPoly_eq_zero_iff] at heval
      have hdisj := misiurewiczPoints_disjoint (ℓ₁ := i) (n₁ := k) (ℓ₂ := j) (n₂ := k)
        hk1 hk1 (fun hpair => hij (Prod.mk.inj hpair).1)
      exact Finset.disjoint_left.mp hdisj heval hz
    · intro hnot
      exact absurd hj_mem hnot
  · intro d hd_mem hdk
    rw [rootMultiplicity_gleason_mul_misiurewiczReduced]
    have hg0 : (gleasonPoly d).rootMultiplicity z = 0 := by
      refine Polynomial.rootMultiplicity_eq_zero fun heval => ?_
      rw [Polynomial.IsRoot, eval_gleasonPoly_eq_zero_iff, ← misiurewiczPoints_zero_left] at heval
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_mem
      have hdisj := misiurewiczPoints_disjoint (ℓ₁ := 0) (n₁ := d) (ℓ₂ := j) (n₂ := k)
        hd1 hk1 (by intro h; injection h with h1 _; exact absurd h1 (by omega))
      exact Finset.disjoint_left.mp hdisj heval hz
    have hm0 : ∑ i ∈ Finset.Icc 2 ℓ, (misiurewiczReducedPoly i d).rootMultiplicity z = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      refine Polynomial.rootMultiplicity_eq_zero fun heval => ?_
      rw [Polynomial.IsRoot, eval_misiurewiczReducedPoly_eq_zero_iff] at heval
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_mem
      have hdisj := misiurewiczPoints_disjoint (ℓ₁ := i) (n₁ := d) (ℓ₂ := j) (n₂ := k)
        hd1 hk1 (fun hpair => hdk (Prod.mk.inj hpair).2)
      exact Finset.disjoint_left.mp hdisj heval hz
    rw [hg0, mul_zero, hm0, add_zero]
  · intro hnot
    exact absurd hk_mem hnot

/-! ### Integer coefficient lift of `misiurewiczReducedPoly` (`eq:mis_red`) -/

/-- Every reduced Misiurewicz–Thurston polynomial $m_{\ell, n}(z)$ has integer coefficients
(`eq:mis_red`), i.e. is the image of a monic polynomial in $\mathbb{Z}[X]$. -/
theorem exists_misiurewiczReducedPolyInt (ℓ n : ℕ) :
    ∃ M : ℤ[X], M.Monic ∧ M.map (Int.castRingHom ℂ) = misiurewiczReducedPoly ℓ n := by
  induction ℓ using Nat.strong_induction_on generalizing n with
  | ind ℓ ihℓ =>
    rcases ℓ with _ | ℓ
    · simpa only [misiurewiczReducedPoly_zero_left] using exists_gleasonPolyInt n
    · rcases ℓ with _ | ℓ
      · refine ⟨1, Polynomial.monic_one, ?_⟩
        simp [misiurewiczReducedPoly_one_left]
      · induction n using Nat.strong_induction_on with
        | ind n ihn =>
          by_cases hn0 : n = 0
          · subst hn0
            refine ⟨1, Polynomial.monic_one, ?_⟩
            simp [misiurewiczReducedPoly_def]
          · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
            set L : ℕ := ℓ + 2
            choose H hH_mon hH_map using exists_gleasonPolyInt
            choose M hM_mon hM_map using fun (j : ℕ) (hj : j < L) (d : ℕ) => ihℓ j hj d
            choose Mp hMp_mon hMp_map using fun (d : ℕ) (hd : d < n) => ihn d hd
            let P : ℤ[X] :=
              (∏ k ∈ n.divisors,
                (H k ^ hyperbolicMultiplicity L k *
                  ∏ j ∈ (Finset.Icc 2 (L - 1)).attach, M j.1 (by
                    have := (Finset.mem_Icc.mp j.2).2; dsimp [L]; omega) k)) *
              (∏ k ∈ n.properDivisors.attach,
                Mp k.1 (Nat.mem_properDivisors.mp k.2).2)
            have hP_mon : P.Monic := by
              refine Polynomial.Monic.mul ?_ ?_
              · refine Polynomial.monic_prod_of_monic _ _ fun k _ => ?_
                refine ((hH_mon k).pow _).mul ?_
                exact Polynomial.monic_prod_of_monic _ _ fun j _ => hM_mon j.1 _ k
              · exact Polynomial.monic_prod_of_monic _ _ fun k _ => hMp_mon k.1 _
            have hIcc_split : Finset.Icc 2 L = insert L (Finset.Icc 2 (L - 1)) := by
              ext x
              simp only [Finset.mem_Icc, Finset.mem_insert]
              omega
            have hL_not_mem : L ∉ Finset.Icc 2 (L - 1) := by dsimp [L]; simp
            have hP_map : P.map (Int.castRingHom ℂ) * misiurewiczReducedPoly L n =
                misiurewiczPoly L n := by
              have hfac := misiurewiczPoly_eq_prod L hn1
              rw [hIcc_split] at hfac
              have hprod_split :
                  (∏ k ∈ n.divisors,
                    (gleasonPoly k ^ hyperbolicMultiplicity L k *
                      ∏ j ∈ insert L (Finset.Icc 2 (L - 1)), misiurewiczReducedPoly j k)) =
                  (∏ k ∈ n.divisors,
                    (gleasonPoly k ^ hyperbolicMultiplicity L k *
                      ∏ j ∈ Finset.Icc 2 (L - 1), misiurewiczReducedPoly j k)) *
                  (∏ k ∈ n.divisors, misiurewiczReducedPoly L k) := by
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun k _ => ?_
                rw [Finset.prod_insert hL_not_mem]
                ring
              rw [hprod_split, ← Nat.cons_self_properDivisors hn0,
                Finset.prod_cons, Finset.prod_cons] at hfac
              simp only [P, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, hH_map]
              have hM_congr : ∀ k ∈ n.divisors,
                  (∏ j ∈ (Finset.Icc 2 (L - 1)).attach,
                    (M j.1 (by have := (Finset.mem_Icc.mp j.2).2; dsimp [L]; omega) k).map
                      (Int.castRingHom ℂ)) =
                  ∏ j ∈ Finset.Icc 2 (L - 1), misiurewiczReducedPoly j k := by
                intro k _
                rw [Finset.prod_congr rfl (fun j _ => hM_map j.1 _ k),
                  Finset.prod_attach (Finset.Icc 2 (L - 1)) (fun j => misiurewiczReducedPoly j k)]
              have hMp_congr :
                  (∏ k ∈ n.properDivisors.attach,
                    (Mp k.1 (Nat.mem_properDivisors.mp k.2).2).map (Int.castRingHom ℂ)) =
                  ∏ k ∈ n.properDivisors, misiurewiczReducedPoly L k := by
                rw [Finset.prod_congr rfl (fun k _ => hMp_map k.1 _),
                  Finset.prod_attach n.properDivisors (fun k => misiurewiczReducedPoly L k)]
              rw [Finset.prod_congr rfl (fun k hk => by rw [hM_congr k hk]), hMp_congr, hfac,
                ← Nat.cons_self_properDivisors hn0, Finset.prod_cons]
              ring
            have hdvdC : P.map (Int.castRingHom ℂ) ∣
                (misiurewiczPolyInt L n).map (Int.castRingHom ℂ) := by
              rw [map_misiurewiczPolyInt_complex, ← hP_map]
              exact dvd_mul_right _ _
            have hrem0 : misiurewiczPolyInt L n %ₘ P = 0 := by
              apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
              rw [Polynomial.map_modByMonic _ hP_mon, Polynomial.map_zero]
              exact (Polynomial.modByMonic_eq_zero_iff_dvd (hP_mon.map _)).mpr hdvdC
            have hdiv := Polynomial.modByMonic_add_div (misiurewiczPolyInt L n) P
            rw [hrem0, zero_add] at hdiv
            refine ⟨misiurewiczPolyInt L n /ₘ P, ?_, ?_⟩
            · have hm := monic_misiurewiczPolyInt L hn1
              rw [← hdiv, Polynomial.Monic, Polynomial.leadingCoeff_mul, hP_mon.leadingCoeff,
                one_mul] at hm
              exact hm
            · apply mul_left_cancel₀ (hP_mon.map (Int.castRingHom ℂ)).ne_zero
              rw [← Polynomial.map_mul, hdiv, map_misiurewiczPolyInt_complex, hP_map]

/-! ### Factorization of `s_{ℓ, n}` (`eq:polyMisSimple`) and Example `q_{2, 4}` -/

/-- **Remark (`eq:polyMisSimple`)**: for every $\ell \ge 1$ and $n \ge 1$, the simple-root
quotient polynomial $s_{\ell, n}(z) = q_{\ell, n}(z) / q_{\ell - 1, n}(z)$ factors as
$$s_{\ell, n}(z) = \left( \prod_{k \mid \gcd(n, \ell - 1)} h_k(z) \right)
  \left( \prod_{k \mid n} m_{\ell, k}(z) \right).$$ -/
theorem simpleMisiurewiczQuot_eq_prod {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    simpleMisiurewiczQuot ℓ n =
      (∏ k ∈ (n.gcd (ℓ - 1)).divisors, gleasonPoly k) *
        (∏ k ∈ n.divisors, misiurewiczReducedPoly ℓ k) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  rcases eq_or_lt_of_le hℓ with rfl | hgt
  · rw [simpleMisiurewiczQuot_one_left]
    simp only [Nat.sub_self, Nat.gcd_zero_right, misiurewiczReducedPoly_one_left,
      Finset.prod_const_one, mul_one]
    exact mandelbrotPoly_eq_prod_gleasonPoly hn
  · have hq_prev_ne : misiurewiczPoly (ℓ - 1) n ≠ 0 := misiurewiczPoly_ne_zero (ℓ - 1) hn
    apply mul_left_cancel₀ hq_prev_ne
    have hstep : misiurewiczPoly (ℓ - 1) n * simpleMisiurewiczQuot ℓ n = misiurewiczPoly ℓ n := by
      have hℓ1 : (ℓ - 1) + 1 = ℓ := by omega
      rw [← hℓ1, misiurewiczPoly_succ_left]
      simp only [Nat.add_sub_cancel]
    rw [hstep, misiurewiczPoly_eq_prod ℓ hn, misiurewiczPoly_eq_prod (ℓ - 1) hn]
    have hgcd_prod : ∏ k ∈ (n.gcd (ℓ - 1)).divisors, gleasonPoly k =
        ∏ k ∈ n.divisors, (if k ∣ ℓ - 1 then gleasonPoly k else 1) := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, ne_eq]
      constructor
      · rintro ⟨⟨hkm, hkL⟩, _⟩
        exact ⟨⟨hkm, hn0⟩, hkL⟩
      · rintro ⟨⟨hkm, _⟩, hkL⟩
        exact ⟨⟨hkm, hkL⟩, Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hn)⟩
    have hIcc_split : Finset.Icc 2 ℓ = insert ℓ (Finset.Icc 2 (ℓ - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_mem : ℓ ∉ Finset.Icc 2 (ℓ - 1) := by
      simp only [Finset.mem_Icc, not_and_or]
      right
      omega
    rw [hgcd_prod, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk_pos : 1 ≤ k := Nat.pos_of_mem_divisors hk
    have hℓ2 : 2 ≤ ℓ := by omega
    rw [hyperbolicMultiplicity_pred hℓ2 hk_pos]
    conv_lhs => rw [hIcc_split, Finset.prod_insert hnot_mem]
    have hη_pos : 1 ≤ hyperbolicMultiplicity ℓ k := by
      rw [hyperbolicMultiplicity_of_one_le hℓ hk_pos]
      exact Nat.le_add_left 1 _
    have hexp : (hyperbolicMultiplicity ℓ k - 1) + 1 = hyperbolicMultiplicity ℓ k := by omega
    by_cases hkL : k ∣ ℓ - 1
    · simp only [hkL, ↓reduceIte]
      calc
        gleasonPoly k ^ hyperbolicMultiplicity ℓ k *
              (misiurewiczReducedPoly ℓ k *
                ∏ j ∈ Finset.Icc 2 (ℓ - 1), misiurewiczReducedPoly j k)
            = gleasonPoly k ^ ((hyperbolicMultiplicity ℓ k - 1) + 1) *
                (misiurewiczReducedPoly ℓ k *
                  ∏ j ∈ Finset.Icc 2 (ℓ - 1), misiurewiczReducedPoly j k) := by
              rw [hexp]
        _ = (gleasonPoly k ^ (hyperbolicMultiplicity ℓ k - 1) *
              (∏ j ∈ Finset.Icc 2 (ℓ - 1), misiurewiczReducedPoly j k)) *
              gleasonPoly k * misiurewiczReducedPoly ℓ k := by
              rw [pow_succ]
              ring
    · simp only [hkL, ↓reduceIte, mul_one]
      ring

/-- Divisibility step in the proof of Theorem 2 (`eq:proofB`, `MisFactor.tex:368-369`):
for all $\ell \ge 1$ and $n \ge 1$,
$$\left( \prod_{k \mid \gcd(n, \ell - 1)} h_k \right)
  \left( \prod_{k \mid n} m_{\ell, k} \right) q_{\ell - 1, n} \;\Big|\; q_{\ell, n}.$$ -/
theorem prod_gleasonPoly_gcd_mul_prod_misiurewiczReducedPoly_mul_dvd {ℓ n : ℕ}
    (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    (∏ k ∈ (n.gcd (ℓ - 1)).divisors, gleasonPoly k) *
        (∏ k ∈ n.divisors, misiurewiczReducedPoly ℓ k) * misiurewiczPoly (ℓ - 1) n ∣
      misiurewiczPoly ℓ n := by
  rw [← simpleMisiurewiczQuot_eq_prod hℓ hn, mul_comm,
    ← misiurewiczPoly_eq_mul_simpleMisiurewiczQuot hℓ n]

private lemma divisors_four : (4 : ℕ).divisors = {1, 2, 4} := by decide

private lemma divisors_gcd_four_one : (Nat.gcd 4 1).divisors = {1} := by decide

/-- Intermediate identity in the worked example (`MisFactor.tex:410`):
$s_{2, 4}(z) = p_4(z)^2 + 2z$. -/
theorem simpleMisiurewiczQuot_two_four_eq :
    simpleMisiurewiczQuot 2 4 = Complex.mandelbrotPoly 4 ^ 2 + 2 * Polynomial.X := by
  rw [simpleMisiurewiczQuot_of_one_le (by decide : 1 ≤ 2),
    show 2 + 4 - 1 = 4 + 1 by decide, show 2 - 1 = 1 by decide,
    Complex.mandelbrotPoly_succ, Complex.mandelbrotPoly_one]
  ring

/-- Intermediate identity in the worked example (`MisFactor.tex:399`):
$q_{2, 4}(z) = p_4(z)^2 (p_4(z)^2 + 2z)$. -/
theorem misiurewiczPoly_two_four_eq :
    misiurewiczPoly 2 4 =
      Complex.mandelbrotPoly 4 ^ 2 * (Complex.mandelbrotPoly 4 ^ 2 + 2 * Polynomial.X) := by
  rw [misiurewiczPoly_succ_left 1 4, misiurewiczPoly_one_left,
    show (1 + 1 : ℕ) = 2 by decide, simpleMisiurewiczQuot_two_four_eq]

/-- **Example (`MisFactor.tex:406`)**: for the composite period $n = 4$ and pre-period $\ell = 2$,
$$q_{2, 4}(z) = h_1(z)^3 h_2(z)^2 h_4(z)^2 m_{2, 1}(z) m_{2, 2}(z) m_{2, 4}(z).$$ -/
theorem misiurewiczPoly_two_four :
    misiurewiczPoly 2 4 =
      gleasonPoly 1 ^ 3 * gleasonPoly 2 ^ 2 * gleasonPoly 4 ^ 2 *
        misiurewiczReducedPoly 2 1 * misiurewiczReducedPoly 2 2 * misiurewiczReducedPoly 2 4 := by
  have hIcc2 : Finset.Icc 2 2 = {2} := by decide
  rw [misiurewiczPoly_eq_prod 2 (by decide : 1 ≤ 4), divisors_four,
    Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.prod_singleton, hIcc2, Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_singleton]
  simp only [hyperbolicMultiplicity_one_right,
    hyperbolicMultiplicity_of_one_le (by decide : 1 ≤ 2) (by decide : 1 ≤ 2),
    hyperbolicMultiplicity_of_one_le (by decide : 1 ≤ 2) (by decide : 1 ≤ 4)]
  norm_num
  ring

/-- **Example (`MisFactor.tex:410`)**: for $n = 4$ and $\ell = 2$,
$$s_{2, 4}(z) = h_1(z) m_{2, 1}(z) m_{2, 2}(z) m_{2, 4}(z).$$ -/
theorem simpleMisiurewiczQuot_two_four :
    simpleMisiurewiczQuot 2 4 =
      gleasonPoly 1 * misiurewiczReducedPoly 2 1 *
        misiurewiczReducedPoly 2 2 * misiurewiczReducedPoly 2 4 := by
  rw [simpleMisiurewiczQuot_eq_prod (by decide : 1 ≤ 2) (by decide : 1 ≤ 4),
    divisors_gcd_four_one, divisors_four,
    Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.prod_singleton, Finset.prod_singleton]
  ring

/-- **Example (`MisFactor.tex:402-403`)**: there are $\lvert \mathrm{Hyp}(4) \rvert = 6$
hyperbolic centers of exact order $4$. -/
theorem card_hyperbolicCenters_four : (hyperbolicCenters 4).card = 6 := by
  have hdeg := congr_arg Polynomial.natDegree
    (mandelbrotPoly_eq_prod_gleasonPoly (by decide : 1 ≤ 4))
  rw [natDegree_mandelbrotPoly (by decide : 1 ≤ 4),
    Polynomial.natDegree_prod _ _ (fun k _ => gleasonPoly_ne_zero k)] at hdeg
  simp only [natDegree_gleasonPoly] at hdeg
  rw [divisors_four,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton, hyperbolicCenters_one, hyperbolicCenters_two] at hdeg
  simp only [Finset.card_singleton] at hdeg
  omega

/-- **Example (`MisFactor.tex:401-402`)**: $h_4(z)^2 \mid q_{2, 4}(z)$ and
$h_4(z)^3 \nmid q_{2, 4}(z)$ in $\mathbb{C}[X]$. -/
theorem gleasonPoly_four_sq_dvd_and_not_cube_dvd_misiurewiczPoly_two_four :
    gleasonPoly 4 ^ 2 ∣ misiurewiczPoly 2 4 ∧ ¬ (gleasonPoly 4 ^ 3 ∣ misiurewiczPoly 2 4) := by
  refine ⟨?_, ?_⟩
  · rw [misiurewiczPoly_two_four]
    exact ⟨gleasonPoly 1 ^ 3 * gleasonPoly 2 ^ 2 * misiurewiczReducedPoly 2 1 *
      misiurewiczReducedPoly 2 2 * misiurewiczReducedPoly 2 4, by ring⟩
  · intro hdvd
    have hpos : 0 < (hyperbolicCenters 4).card := by
      rw [card_hyperbolicCenters_four]
      decide
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    have hlin : Polynomial.X - Polynomial.C z ∣ gleasonPoly 4 :=
      Polynomial.dvd_iff_isRoot.mpr (eval_gleasonPoly_eq_zero_iff.mpr hz)
    have hcube : (Polynomial.X - Polynomial.C z) ^ 3 ∣ misiurewiczPoly 2 4 :=
      dvd_trans (pow_dvd_pow_of_dvd hlin 3) hdvd
    have hle : 3 ≤ (misiurewiczPoly 2 4).rootMultiplicity z :=
      (Polynomial.le_rootMultiplicity_iff (misiurewiczPoly_ne_zero 2 (by decide))).mpr hcube
    have hmult : (misiurewiczPoly 2 4).rootMultiplicity z = 2 := by
      rw [rootMultiplicity_misiurewiczPoly_of_mem_hyperbolicCenters 2 (by decide : 1 ≤ 4)
        dvd_rfl hz, hyperbolicMultiplicity_of_one_le (by decide : 1 ≤ 2) (by decide : 1 ≤ 4)]
    omega

end Papers.arxiv_2506_17662
