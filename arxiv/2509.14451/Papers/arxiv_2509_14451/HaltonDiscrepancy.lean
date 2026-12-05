module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuya Kawamata, Kosuke Mitarai, Keisuke
   Fujii, "Quasi-Monte Carlo Method for Linear Combination Unitaries via Classical
   Post-Processing", arXiv:2509.14451, https://arxiv.org/abs/2509.14451. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2509_14451.HadamardTest

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Halton Sequence and Star-Discrepancy Bound

This module formalizes the radical-inverse function $\phi_b$, the $d$-dimensional Halton
sequence, the star discrepancy $D^*(\{\mathbf{x}_k\}, K)$ on $[0, 1]^d$, and an unconditional
proof (under standard Lean axioms) of the classical star-discrepancy bound
$D^*(\{\mathbf{x}_k\}, K) = \mathcal{O}((\log K)^d / K)$ (Theorem 2.35 of Leobacher and
Pillichshammer, cited in Section III.A, `main.tex:288`, of `arXiv:2509.14451`).

## Main definitions

* `Papers.arxiv_2509_14451.radicalInverse`: the base-$b$ radical-inverse function
  $\phi_b(n) = \sum_{j \ge 0} d_j b^{-(j+1)} \in [0, 1)$.
* `Papers.arxiv_2509_14451.haltonPoint`, `Papers.arxiv_2509_14451.primeHaltonBases`: the
  $d$-dimensional Halton sequence in pairwise coprime bases (and specifically the first $d$
  primes $p_1, \dots, p_d$).
* `Papers.arxiv_2509_14451.localDiscrepancy`, `Papers.arxiv_2509_14451.starDiscrepancy`:
  the local discrepancy and star discrepancy $D^*(\{\mathbf{x}_k\}, K)$ on $[0, 1]^d$.

## Main results

* `Papers.arxiv_2509_14451.halton_elemBox_count_error_le_one`: for pairwise coprime bases
  $b_1, \dots, b_d \ge 2$, every elementary box $E$ satisfies
  $|A(E; K) - K \cdot \mathrm{Vol}(E)| \le 1$ (via `Nat.chineseRemainderOfList`).
* `Papers.arxiv_2509_14451.halton_starDiscrepancy_le`: explicit non-asymptotic bound
  $D^*(\mathrm{halton}, K) \le \frac{d}{K} + \frac{1}{K}\prod_{j=1}^d ((b_j - 1)(\log K /
  \log b_j + 1) + 1)$ for all $K \ge 1$.
* `Papers.arxiv_2509_14451.halton_starDiscrepancy_isBigO`:
  $D^*(\mathrm{halton}, K) = \mathcal{O}((\log K)^d / K)$ as $K \to \infty$
  (`main.tex:288`).
-/

public section

namespace Papers.arxiv_2509_14451

open Finset Filter Asymptotics

/-! ### Radical inverse function and digit reversal -/

/-- Base-$b$ radical-inverse function $\phi_b(n) = \sum_{j=0}^{m-1} d_j b^{-(j+1)} \in [0, 1)$,
evaluated via Horner's scheme on `Nat.digits b n`. -/
noncomputable def radicalInverse (b n : ℕ) : ℝ :=
  (Nat.digits b n).foldr (fun (d : ℕ) (acc : ℝ) ↦ ((d : ℝ) + acc) / (b : ℝ)) 0

/-- At `n = 0`, the radical inverse vanishes: $\phi_b(0) = 0$. -/
@[simp]
theorem radicalInverse_zero (b : ℕ) : radicalInverse b 0 = 0 := by
  simp [radicalInverse]

/-- Recursive equation for the radical inverse: for `2 ≤ b` and `0 < n`,
$\phi_b(n) = ((n \bmod b) + \phi_b(n / b)) / b$. -/
theorem radicalInverse_eq_of_pos {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    radicalInverse b n = (((n % b : ℕ) : ℝ) + radicalInverse b (n / b)) / (b : ℝ) := by
  unfold radicalInverse
  rw [Nat.digits_def' (by omega : 1 < b) hn, List.foldr_cons]

/-- Uniform recurrence holding for all `n : ℕ` (including `n = 0`). -/
theorem radicalInverse_eq {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    radicalInverse b n = (((n % b : ℕ) : ℝ) + radicalInverse b (n / b)) / (b : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [radicalInverse_zero]
  · exact radicalInverse_eq_of_pos hb hn

/-- Every value of the radical inverse lies in `[0, 1)`. -/
theorem radicalInverse_mem_Ico {b : ℕ} (hb : 2 ≤ b) :
    ∀ n : ℕ, radicalInverse b n ∈ Set.Ico (0 : ℝ) 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [radicalInverse_zero]
    · have hlt : n / b < n := Nat.div_lt_self hn (by omega)
      have hih := ih (n / b) hlt
      rw [radicalInverse_eq_of_pos hb hn]
      have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmod_le : ((n % b : ℕ) : ℝ) ≤ (b : ℝ) - 1 := by
        have hlt_b : n % b < b := Nat.mod_lt n (by omega)
        have hle : n % b + 1 ≤ b := hlt_b
        have : ((n % b : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hle
        linarith
      constructor
      · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) hih.1) hbpos.le
      · rw [div_lt_one hbpos]
        linarith [hih.2]

/-- The $e$-digit base-$b$ reversal of `n mod b^e`. -/
def digitRev (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | e + 1, n => (n % b) * b ^ e + digitRev b e (n / b)

private lemma digitRev_lt {b : ℕ} (hb : 0 < b) : ∀ e n : ℕ, digitRev b e n < b ^ e
  | 0, _ => by simp [digitRev]
  | e + 1, n => by
    have hih := digitRev_lt hb e (n / b)
    have hmod : n % b < b := Nat.mod_lt n hb
    have h1 : (n % b) * b ^ e + digitRev b e (n / b) < (n % b + 1) * b ^ e := by
      rw [add_mul, one_mul]
      exact Nat.add_lt_add_left hih _
    have h2 : (n % b + 1) * b ^ e ≤ b * b ^ e := Nat.mul_le_mul_right _ hmod
    simpa [digitRev, pow_succ'] using lt_of_lt_of_le h1 h2

private lemma pow_mul_radicalInverse {b : ℕ} (hb : 2 ≤ b) :
    ∀ e n : ℕ, (b : ℝ) ^ e * radicalInverse b n =
      (digitRev b e n : ℝ) + radicalInverse b (n / b ^ e)
  | 0, n => by simp [digitRev]
  | e + 1, n => by
    have hbpos : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc
      (b : ℝ) ^ (e + 1) * radicalInverse b n
          = (b : ℝ) ^ e * ((b : ℝ) * radicalInverse b n) := by rw [pow_succ]; ring
      _ = (b : ℝ) ^ e * (((n % b : ℕ) : ℝ) + radicalInverse b (n / b)) := by
            rw [radicalInverse_eq hb n, mul_div_cancel₀ _ hbpos]
      _ = ((n % b : ℕ) : ℝ) * (b : ℝ) ^ e + (b : ℝ) ^ e * radicalInverse b (n / b) := by ring
      _ = ((n % b : ℕ) : ℝ) * (b : ℝ) ^ e +
            ((digitRev b e (n / b) : ℝ) + radicalInverse b ((n / b) / b ^ e)) := by
            rw [pow_mul_radicalInverse hb e (n / b)]
      _ = (digitRev b (e + 1) n : ℝ) + radicalInverse b (n / b ^ (e + 1)) := by
            rw [Nat.div_div_eq_div_mul, ← pow_succ']
            simp only [digitRev, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
            ring

private lemma radicalInverse_mem_elem_iff {b : ℕ} (hb : 2 ≤ b) (e a n : ℕ) :
    radicalInverse b n ∈
        Set.Ico ((a : ℝ) / (b : ℝ) ^ e) (((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ e) ↔
      digitRev b e n = a := by
  have hbpow : (0 : ℝ) < (b : ℝ) ^ e := pow_pos (Nat.cast_pos.mpr (by omega)) e
  have hmem := radicalInverse_mem_Ico hb (n / b ^ e)
  have hscale := pow_mul_radicalInverse hb e n
  constructor
  · intro ⟨hlo, hhi⟩
    rw [div_le_iff₀ hbpow, mul_comm] at hlo
    rw [lt_div_iff₀ hbpow, mul_comm] at hhi
    rw [hscale] at hlo hhi
    have h1 : (a : ℝ) < (digitRev b e n : ℝ) + 1 := by linarith [hmem.2]
    have h2 : (digitRev b e n : ℝ) < ((a + 1 : ℕ) : ℝ) := by linarith [hmem.1]
    have h1' : a < digitRev b e n + 1 := by exact_mod_cast h1
    have h2' : digitRev b e n < a + 1 := by exact_mod_cast h2
    omega
  · intro heq
    rw [Set.mem_Ico, div_le_iff₀ hbpow, lt_div_iff₀ hbpow,
      mul_comm (radicalInverse b n), hscale, heq]
    push_cast
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma digitRev_mod {b : ℕ} (hb : 0 < b) :
    ∀ e n : ℕ, digitRev b e (n % b ^ e) = digitRev b e n
  | 0, _ => rfl
  | e + 1, n => by
    simp only [digitRev]
    have hmod1 : (n % b ^ (e + 1)) % b = n % b := by
      rw [pow_succ']
      exact Nat.mod_mul_right_mod n b (b ^ e)
    have hdiv : (n % b ^ (e + 1)) / b = (n / b) % b ^ e := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    rw [hmod1, hdiv, digitRev_mod hb e (n / b)]

private lemma digitRev_injOn {b : ℕ} (hb : 0 < b) :
    ∀ e {x y : ℕ}, x < b ^ e → y < b ^ e → digitRev b e x = digitRev b e y → x = y
  | 0, x, y, hx, hy, _ => by
    simp only [pow_zero] at hx hy; omega
  | e + 1, x, y, hx, hy, h => by
    simp only [digitRev] at h
    have hrx : digitRev b e (x / b) < b ^ e := digitRev_lt hb e (x / b)
    have hry : digitRev b e (y / b) < b ^ e := digitRev_lt hb e (y / b)
    have hbpos : 0 < b ^ e := pow_pos hb e
    have hmod_eq : x % b = y % b := by
      have h1 := congrArg (· / b ^ e) h
      rw [mul_comm (x % b), mul_comm (y % b), Nat.mul_add_div hbpos, Nat.mul_add_div hbpos,
        Nat.div_eq_of_lt hrx, Nat.div_eq_of_lt hry, add_zero, add_zero] at h1
      exact h1
    have hrev_eq : digitRev b e (x / b) = digitRev b e (y / b) := by
      rw [hmod_eq] at h
      exact Nat.add_left_cancel h
    have hx' : x / b < b ^ e := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [pow_succ] using hx)
    have hy' : y / b < b ^ e := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [pow_succ] using hy)
    have hdiv_eq : x / b = y / b := digitRev_injOn hb e hx' hy' hrev_eq
    have hxm := Nat.div_add_mod x b
    have hym := Nat.div_add_mod y b
    rw [hdiv_eq, hmod_eq] at hxm
    omega

private lemma exists_mod_of_digitRev {b : ℕ} (hb : 0 < b) (e a : ℕ) (ha : a < b ^ e) :
    ∃ r < b ^ e, ∀ n : ℕ, digitRev b e n = a ↔ n ≡ r [MOD b ^ e] := by
  let f : Fin (b ^ e) → Fin (b ^ e) := fun x ↦ ⟨digitRev b e x.1, digitRev_lt hb e x.1⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    exact Fin.ext (digitRev_injOn hb e x.2 y.2 (congrArg Fin.val hxy))
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  obtain ⟨r, hr⟩ := hsurj ⟨a, ha⟩
  refine ⟨r.1, r.2, fun n ↦ ?_⟩
  have hfa : digitRev b e r.1 = a := congrArg Fin.val hr
  constructor
  · intro hn
    have hmod_lt : n % b ^ e < b ^ e := Nat.mod_lt n (pow_pos hb e)
    have heq : digitRev b e (n % b ^ e) = digitRev b e r.1 := by
      rw [digitRev_mod hb e n, hn, hfa]
    have hmod_eq : n % b ^ e = r.1 := digitRev_injOn hb e hmod_lt r.2 heq
    rw [Nat.ModEq, hmod_eq, Nat.mod_eq_of_lt r.2]
  · intro hmod
    have hmod' : n % b ^ e = r.1 % b ^ e := hmod
    rw [← digitRev_mod hb e n, hmod', Nat.mod_eq_of_lt r.2, hfa]

/-! ### Halton sequence and elementary-box equidistribution -/

/-- The $d$-dimensional Halton sequence in bases `b : Fin d → ℕ`:
$\mathbf{x}_n = (\phi_{b_0}(n), \dots, \phi_{b_{d-1}}(n))$ (`main.tex:271, 288`). -/
noncomputable def haltonPoint {d : ℕ} (b : Fin d → ℕ) (n : ℕ) : Fin d → ℝ :=
  fun j ↦ radicalInverse (b j) n

/-- The standard prime bases `(2, 3, 5, ..., p_d)` for the $d$-dimensional Halton sequence. -/
noncomputable def primeHaltonBases (d : ℕ) : Fin d → ℕ :=
  fun j ↦ Nat.nth Nat.Prime j.1

/-- Every prime Halton base is at least `2`. -/
theorem primeHaltonBases_ge_two {d : ℕ} (j : Fin d) : 2 ≤ primeHaltonBases d j :=
  (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j.1).two_le

/-- Distinct prime Halton bases are coprime. -/
theorem primeHaltonBases_coprime {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    Nat.Coprime (primeHaltonBases d i) (primeHaltonBases d j) := by
  have hpi := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1
  have hpj := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j.1
  have hne : primeHaltonBases d i ≠ primeHaltonBases d j := fun heq ↦
    hij (Fin.ext ((Nat.nth_injective Nat.infinite_setOfPred_prime) heq))
  exact (Nat.coprime_primes hpi hpj).mpr hne

/-- Every point of the Halton sequence lies in `[0, 1)^d`. -/
theorem haltonPoint_mem_Ico {d : ℕ} {b : Fin d → ℕ} (hb : ∀ j, 2 ≤ b j) (n : ℕ) (j : Fin d) :
    haltonPoint b n j ∈ Set.Ico (0 : ℝ) 1 :=
  radicalInverse_mem_Ico (hb j) n

/-- Every point of the Halton sequence lies in the closed unit hypercube `[0, 1]^d`. -/
theorem haltonPoint_mem_unitCube {d : ℕ} {b : Fin d → ℕ} (hb : ∀ j, 2 ≤ b j) (n : ℕ) :
    haltonPoint b n ∈ hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)) := by
  rw [mem_hyperrect_iff]
  intro j
  have h := haltonPoint_mem_Ico hb n j
  exact ⟨h.1, h.2.le⟩

private lemma card_range_filter_modEq {M R : ℕ} (hM : 0 < M) (hR : R < M) (K : ℕ) :
    |(((Finset.range K).filter (fun n ↦ n ≡ R [MOD M])).card : ℝ) - (K : ℝ) / (M : ℝ)| ≤ 1 := by
  let q := K / M
  let s := K % M
  have hdiv : M * q + s = K := Nat.div_add_mod K M
  have hs_lt : s < M := Nat.mod_lt K hM
  have hcard : ((Finset.range K).filter (fun n ↦ n ≡ R [MOD M])).card =
      q + if R < s then 1 else 0 := by
    let target := Finset.range (q + if R < s then 1 else 0)
    have hbij : ((Finset.range K).filter (fun n ↦ n ≡ R [MOD M])).card = target.card := by
      refine Finset.card_bij (fun n _ ↦ n / M) ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_range] at hn
        simp only [target, Finset.mem_range]
        have hmod : n % M = R := by
          have hmeq : n % M = R % M := hn.2
          rw [hmeq, Nat.mod_eq_of_lt hR]
        have hn_eq : M * (n / M) + R = n := by rw [← hmod, Nat.div_add_mod]
        split_ifs with hRs
        · have : M * (n / M) < M * (q + 1) := by
            calc
              M * (n / M) ≤ M * (n / M) + R := Nat.le_add_right _ _
              _ = n := hn_eq
              _ < M * q + s := by omega
              _ < M * q + M := Nat.add_lt_add_left hs_lt _
              _ = M * (q + 1) := by ring
          exact Nat.lt_of_mul_lt_mul_left this
        · by_contra hge
          push Not at hge
          have : M * q + s ≤ M * (n / M) + R := by
            have h1 : M * q ≤ M * (n / M) := Nat.mul_le_mul_left M hge
            omega
          omega
      · intro n₁ hn₁ n₂ hn₂ hdiv_eq
        simp only [Finset.mem_filter] at hn₁ hn₂
        have hm1 : n₁ % M = R := by
          have h1 : n₁ % M = R % M := hn₁.2
          rw [h1, Nat.mod_eq_of_lt hR]
        have hm2 : n₂ % M = R := by
          have h2 : n₂ % M = R % M := hn₂.2
          rw [h2, Nat.mod_eq_of_lt hR]
        have hd1 := Nat.div_add_mod n₁ M
        have hd2 := Nat.div_add_mod n₂ M
        rw [hdiv_eq, hm1] at hd1
        rw [hm2] at hd2
        omega
      · intro t ht
        simp only [target, Finset.mem_range] at ht
        refine ⟨M * t + R, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, ?_⟩
          · split_ifs at ht with hRs
            · have hle : t ≤ q := by omega
              rcases Nat.eq_or_lt_of_le hle with rfl | hlt
              · omega
              · have : M * (t + 1) ≤ M * q := Nat.mul_le_mul_left M hlt
                rw [mul_add, mul_one] at this
                omega
            · have : M * (t + 1) ≤ M * q := Nat.mul_le_mul_left M ht
              rw [mul_add, mul_one] at this
              omega
          · rw [Nat.ModEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hR]
        · rw [Nat.mul_add_div hM, Nat.div_eq_of_lt hR, add_zero]
    rw [hbij, Finset.card_range]
  rw [hcard]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hK_eq : (K : ℝ) / (M : ℝ) = (q : ℝ) + (s : ℝ) / (M : ℝ) := by
    have hK_cast : (K : ℝ) = (M : ℝ) * (q : ℝ) + (s : ℝ) := by exact_mod_cast hdiv.symm
    rw [hK_cast, add_div, mul_div_cancel_left₀ _ hMpos.ne']
  have hs_lo : 0 ≤ (s : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg _) hMpos.le
  have hs_hi : (s : ℝ) / (M : ℝ) ≤ 1 := by
    rw [div_le_one hMpos]
    exact_mod_cast hs_lt.le
  rw [hK_eq, Nat.cast_add]
  split_ifs <;> rw [abs_le] <;> constructor <;> push_cast <;> linarith

private lemma list_prod_finRange {d : ℕ} (f : Fin d → ℕ) :
    ((List.finRange d).map f).prod = ∏ j : Fin d, f j := by
  rw [Finset.prod, ← Multiset.prod_coe]
  rfl

/-- **Elementary-box equidistribution for the Halton sequence**: for pairwise coprime bases
$b_0, \dots, b_{d-1} \ge 2$ and any elementary box
$E = \prod_{j=0}^{d-1} [a_j / b_j^{e_j}, (a_j + 1) / b_j^{e_j})$ with $a_j < b_j^{e_j}$,
$$\left| \#\{k < K : \mathbf{x}_k \in E\} - K \cdot \prod_{j=0}^{d-1} b_j^{-e_j} \right| \le 1.$$ -/
theorem halton_elemBox_count_error_le_one {d : ℕ} {b : Fin d → ℕ}
    (hb : ∀ j, 2 ≤ b j) (hcop : ∀ i j, i ≠ j → Nat.Coprime (b i) (b j))
    (e a : Fin d → ℕ) (ha : ∀ j, a j < b j ^ e j) (K : ℕ) :
    |(((Finset.range K).filter (fun k ↦
        ∀ j : Fin d, haltonPoint b k j ∈
          Set.Ico ((a j : ℝ) / (b j : ℝ) ^ e j)
            (((a j + 1 : ℕ) : ℝ) / (b j : ℝ) ^ e j))).card : ℝ) -
        (K : ℝ) * ∏ j : Fin d, ((1 : ℝ) / (b j : ℝ) ^ e j)| ≤ 1 := by
  have hmod_j : ∀ j : Fin d, ∃ r < b j ^ e j,
      ∀ n, digitRev (b j) (e j) n = a j ↔ n ≡ r [MOD b j ^ e j] := fun j ↦
    exists_mod_of_digitRev (by have := hb j; omega) (e j) (a j) (ha j)
  choose r hr_lt hr_iff using hmod_j
  let s : Fin d → ℕ := fun j ↦ b j ^ e j
  have hpair : (List.finRange d).Pairwise (Function.onFun Nat.Coprime s) := by
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange d)
    intro i j _ _ hij
    exact (hcop i j hij).pow (e i) (e j)
  let crt := Nat.chineseRemainderOfList r s (List.finRange d) hpair
  let M : ℕ := ∏ j : Fin d, s j
  have hMpos : 0 < M := Finset.prod_pos fun j _ ↦ pow_pos (by have := hb j; omega) (e j)
  let R : ℕ := crt.1 % M
  have hR_lt : R < M := Nat.mod_lt crt.1 hMpos
  have hR_mod : ∀ j : Fin d, R ≡ r j [MOD s j] := fun j ↦ by
    have hdvd : s j ∣ M := Finset.dvd_prod_of_mem s (Finset.mem_univ j)
    have h1 : R ≡ crt.1 [MOD s j] := (Nat.mod_modEq crt.1 M).of_dvd hdvd
    exact h1.trans (crt.2 j (List.mem_finRange j))
  have hiff_all : ∀ k : ℕ,
      (∀ j : Fin d, haltonPoint b k j ∈
          Set.Ico ((a j : ℝ) / (b j : ℝ) ^ e j)
            (((a j + 1 : ℕ) : ℝ) / (b j : ℝ) ^ e j)) ↔
      k ≡ R [MOD M] := by
    intro k
    have h1 : (∀ j : Fin d, haltonPoint b k j ∈
        Set.Ico ((a j : ℝ) / (b j : ℝ) ^ e j)
          (((a j + 1 : ℕ) : ℝ) / (b j : ℝ) ^ e j)) ↔
        ∀ j : Fin d, k ≡ R [MOD s j] := by
      constructor
      · intro hk j
        have hd := (radicalInverse_mem_elem_iff (hb j) (e j) (a j) k).mp (hk j)
        exact ((hr_iff j k).mp hd).trans (hR_mod j).symm
      · intro hk j
        have hd := (hr_iff j k).mpr ((hk j).trans (hR_mod j))
        exact (radicalInverse_mem_elem_iff (hb j) (e j) (a j) k).mpr hd
    rw [h1]
    constructor
    · intro hk
      have hlist : k ≡ R [MOD ((List.finRange d).map s).prod] := by
        have hstep : ∀ (l : List (Fin d)), l.Pairwise (Function.onFun Nat.Coprime s) →
            (∀ j ∈ l, k ≡ R [MOD s j]) → k ≡ R [MOD (l.map s).prod] := by
          intro l
          induction l with
          | nil => intros; simp [Nat.modEq_one]
          | cons hd tl ih =>
            intro hp hall
            rw [List.pairwise_cons] at hp
            rw [List.map_cons, List.prod_cons]
            have hcop_prod : Nat.Coprime (s hd) (tl.map s).prod := by
              rw [Nat.coprime_list_prod_right_iff]
              intro m hm
              rw [List.mem_map] at hm
              obtain ⟨j, hj, rfl⟩ := hm
              exact hp.1 j hj
            exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_prod).mp
              ⟨hall hd List.mem_cons_self, ih hp.2 (fun j hj ↦ hall j (List.mem_cons_of_mem _ hj))⟩
        exact hstep (List.finRange d) hpair (fun j _ ↦ hk j)
      rwa [list_prod_finRange s] at hlist
    · intro hmod j
      exact hmod.of_dvd (Finset.dvd_prod_of_mem s (Finset.mem_univ j))
  have hfilter : (Finset.range K).filter (fun k ↦
      ∀ j : Fin d, haltonPoint b k j ∈
        Set.Ico ((a j : ℝ) / (b j : ℝ) ^ e j)
          (((a j + 1 : ℕ) : ℝ) / (b j : ℝ) ^ e j)) =
      (Finset.range K).filter (fun k ↦ k ≡ R [MOD M]) := by
    ext k
    simp only [Finset.mem_filter, hiff_all]
  rw [hfilter]
  have hprod_eq : (K : ℝ) * ∏ j : Fin d, ((1 : ℝ) / (b j : ℝ) ^ e j) = (K : ℝ) / (M : ℝ) := by
    simp only [one_div, Finset.prod_inv_distrib, ← div_eq_mul_inv, M, s, Nat.cast_prod,
      Nat.cast_pow]
  rw [hprod_eq]
  exact card_range_filter_modEq hMpos hR_lt K

/-! ### $b$-adic decomposition of intervals `[0, t)` -/

/-- Exact decomposition of `[0, q / b^m)` (for `q < b^m`) into disjoint elementary $b$-adic
intervals `(e, a)` representing `[a / b^e, (a + 1) / b^e)`. -/
def elemCover1D (b : ℕ) : ℕ → ℕ → Finset (ℕ × ℕ)
  | 0, _ => ∅
  | m + 1, q =>
    elemCover1D b m (q / b) ∪
      (Finset.range (q % b)).image (fun c ↦ (m + 1, (q / b) * b + c))

private lemma elemCover1D_fst_le (b : ℕ) :
    ∀ m q : ℕ, ∀ p ∈ elemCover1D b m q, p.1 ≤ m
  | 0, _, _, hp => by simp [elemCover1D] at hp
  | m + 1, q, p, hp => by
    simp only [elemCover1D, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hp
    rcases hp with hp | ⟨c, _, rfl⟩
    · exact Nat.le_succ_of_le (elemCover1D_fst_le b m (q / b) p hp)
    · exact le_rfl

private lemma elemCover1D_disjoint_new (b m q : ℕ) :
    Disjoint (elemCover1D b m (q / b))
      ((Finset.range (q % b)).image (fun c ↦ (m + 1, (q / b) * b + c))) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have hle := elemCover1D_fst_le b m (q / b) p hp1
  simp only [Finset.mem_image, Finset.mem_range] at hp2
  obtain ⟨c, _, rfl⟩ := hp2
  omega

private lemma elemCover1D_snd_lt {b : ℕ} (hb : 2 ≤ b) :
    ∀ m q : ℕ, q < b ^ m → ∀ p ∈ elemCover1D b m q, p.2 < b ^ p.1
  | 0, _, _, _, hp => by simp [elemCover1D] at hp
  | m + 1, q, hq, p, hp => by
    simp only [elemCover1D, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hp
    have hq' : q / b < b ^ m :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ] using hq)
    rcases hp with hp | ⟨c, hc, rfl⟩
    · exact elemCover1D_snd_lt hb m (q / b) hq' p hp
    · dsimp only
      have h1 : (q / b) * b + c < (q / b) * b + q % b := Nat.add_lt_add_left hc _
      have h2 : (q / b) * b + q % b = q := by
        rw [mul_comm]; exact Nat.div_add_mod q b
      omega

private lemma elemCover1D_card_le {b : ℕ} (hb : 2 ≤ b) :
    ∀ m q : ℕ, (elemCover1D b m q).card ≤ m * (b - 1)
  | 0, _ => by simp [elemCover1D]
  | m + 1, q => by
    rw [elemCover1D, Finset.card_union_of_disjoint (elemCover1D_disjoint_new b m q)]
    have h1 := elemCover1D_card_le hb m (q / b)
    have h2 : ((Finset.range (q % b)).image (fun c ↦ (m + 1, (q / b) * b + c))).card ≤ b - 1 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_range]
      have := Nat.mod_lt q (by omega : 0 < b)
      omega
    calc
      (elemCover1D b m (q / b)).card +
          ((Finset.range (q % b)).image (fun c ↦ (m + 1, (q / b) * b + c))).card
          ≤ m * (b - 1) + (b - 1) := Nat.add_le_add h1 h2
      _ = (m + 1) * (b - 1) := by ring

private lemma elemCover1D_sum_len_of_lt {b : ℕ} (hb : 2 ≤ b) :
    ∀ m q : ℕ, q < b ^ m →
      ∑ p ∈ elemCover1D b m q, ((1 : ℝ) / (b : ℝ) ^ p.1) = (q : ℝ) / (b : ℝ) ^ m
  | 0, q, hq => by
    have hq0 : q = 0 := by simp only [pow_zero] at hq; omega
    subst hq0; simp [elemCover1D]
  | m + 1, q, hq => by
    have hq' : q / b < b ^ m :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ] using hq)
    rw [elemCover1D, Finset.sum_union (elemCover1D_disjoint_new b m q),
      elemCover1D_sum_len_of_lt hb m (q / b) hq']
    have hinj : Set.InjOn (fun c ↦ (m + 1, (q / b) * b + c)) (Finset.range (q % b) : Set ℕ) := by
      intro c₁ _ c₂ _ h
      have h' : (q / b) * b + c₁ = (q / b) * b + c₂ := congrArg Prod.snd h
      omega
    rw [Finset.sum_image hinj]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hbne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : ((q : ℕ) : ℝ) = ((q / b : ℕ) : ℝ) * (b : ℝ) + ((q % b : ℕ) : ℝ) := by
      have h := Nat.div_add_mod q b
      have : (q / b) * b + q % b = q := by linarith
      exact_mod_cast this.symm
    rw [hdiv, pow_succ]
    field_simp [hbne]

private lemma elemCover1D_mem_iff {b : ℕ} (hb : 2 ≤ b) :
    ∀ m q : ℕ, q < b ^ m → ∀ x : ℝ,
      x ∈ Set.Ico (0 : ℝ) ((q : ℝ) / (b : ℝ) ^ m) ↔
        ∃ p ∈ elemCover1D b m q,
          x ∈ Set.Ico ((p.2 : ℝ) / (b : ℝ) ^ p.1) (((p.2 + 1 : ℕ) : ℝ) / (b : ℝ) ^ p.1)
  | 0, q, hq, x => by
    have hq0 : q = 0 := by simp only [pow_zero] at hq; omega
    subst hq0
    simp [elemCover1D]
  | m + 1, q, hq, x => by
    have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbpow : (0 : ℝ) < (b : ℝ) ^ (m + 1) := pow_pos hbpos (m + 1)
    have hq' : q / b < b ^ m :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ] using hq)
    have hsplit_eq : ((q / b : ℕ) : ℝ) / (b : ℝ) ^ m =
        ((((q / b) * b : ℕ) : ℝ)) / (b : ℝ) ^ (m + 1) := by
      rw [Nat.cast_mul, pow_succ]
      field_simp [hbpos.ne']
    have hq_eq : ((q : ℕ) : ℝ) = (((q / b) * b : ℕ) : ℝ) + ((q % b : ℕ) : ℝ) := by
      have h := Nat.div_add_mod q b
      have : (q / b) * b + q % b = q := by linarith
      exact_mod_cast this.symm
    constructor
    · intro ⟨hx0, hxhi⟩
      by_cases hlt : x < ((q / b : ℕ) : ℝ) / (b : ℝ) ^ m
      · obtain ⟨p, hp, hpx⟩ := (elemCover1D_mem_iff hb m (q / b) hq' x).mp ⟨hx0, hlt⟩
        exact ⟨p, Finset.mem_union_left _ hp, hpx⟩
      · push Not at hlt
        rw [hsplit_eq] at hlt
        let k : ℕ := ⌊x * (b : ℝ) ^ (m + 1)⌋₊
        have hx_nn : 0 ≤ x * (b : ℝ) ^ (m + 1) := mul_nonneg hx0 hbpow.le
        have hk_le : (k : ℝ) ≤ x * (b : ℝ) ^ (m + 1) := Nat.floor_le hx_nn
        have hk_gt : x * (b : ℝ) ^ (m + 1) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have hqb_le_k : (q / b) * b ≤ k := by
          have : (((q / b) * b : ℕ) : ℝ) ≤ x * (b : ℝ) ^ (m + 1) := (div_le_iff₀ hbpow).mp hlt
          exact Nat.le_floor this
        have hk_lt_q : k < q := by
          have : x * (b : ℝ) ^ (m + 1) < (q : ℝ) := (lt_div_iff₀ hbpow).mp hxhi
          have : (k : ℝ) < (q : ℝ) := lt_of_le_of_lt hk_le this
          exact_mod_cast this
        let c : ℕ := k - (q / b) * b
        have hc_lt : c < q % b := by
          have h : (q / b) * b + q % b = q := by rw [mul_comm]; exact Nat.div_add_mod q b
          omega
        refine ⟨(m + 1, (q / b) * b + c), Finset.mem_union_right _ ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc_lt, rfl⟩
        · have hk_eq : (q / b) * b + c = k := by omega
          rw [hk_eq]
          simp only [Set.mem_Ico, div_le_iff₀ hbpow, lt_div_iff₀ hbpow]
          exact ⟨hk_le, by push_cast; linarith⟩
    · intro ⟨p, hp, hpx⟩
      simp only [elemCover1D, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hp
      rcases hp with hp | ⟨c, hc, rfl⟩
      · have hx := (elemCover1D_mem_iff hb m (q / b) hq' x).mpr ⟨p, hp, hpx⟩
        refine ⟨hx.1, lt_of_lt_of_le hx.2 ?_⟩
        rw [hsplit_eq, hq_eq]
        exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (q % b)]) hbpow.le
      · simp only [Set.mem_Ico] at hpx
        refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hbpow.le) hpx.1, lt_of_lt_of_le hpx.2 ?_⟩
        refine div_le_div_of_nonneg_right ?_ hbpow.le
        have h1 : (q / b) * b + c + 1 ≤ q := by
          have h : (q / b) * b + q % b = q := by rw [mul_comm]; exact Nat.div_add_mod q b
          omega
        exact_mod_cast h1

private lemma elemCover1D_pairwise_disjoint {b : ℕ} (hb : 2 ≤ b) :
    ∀ m q : ℕ, q < b ^ m →
      (elemCover1D b m q : Set (ℕ × ℕ)).PairwiseDisjoint
        (fun p ↦ Set.Ico ((p.2 : ℝ) / (b : ℝ) ^ p.1)
          (((p.2 + 1 : ℕ) : ℝ) / (b : ℝ) ^ p.1))
  | 0, _, _ => by simp [elemCover1D]
  | m + 1, q, hq => by
    have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbpow : (0 : ℝ) < (b : ℝ) ^ (m + 1) := pow_pos hbpos (m + 1)
    have hq' : q / b < b ^ m :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ] using hq)
    have hih := elemCover1D_pairwise_disjoint hb m (q / b) hq'
    have hsplit_eq : ((q / b : ℕ) : ℝ) / (b : ℝ) ^ m =
        ((((q / b) * b : ℕ) : ℝ)) / (b : ℝ) ^ (m + 1) := by
      rw [Nat.cast_mul, pow_succ]
      field_simp [hbpos.ne']
    intro p₁ hp₁ p₂ hp₂ hne
    simp only [Finset.mem_coe, elemCover1D, Finset.mem_union, Finset.mem_image,
      Finset.mem_range] at hp₁ hp₂
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases hp₁ with hp₁ | ⟨c₁, hc₁, rfl⟩ <;> rcases hp₂ with hp₂ | ⟨c₂, hc₂, rfl⟩
    · exact Set.disjoint_left.mp (hih hp₁ hp₂ hne) hx₁ hx₂
    · have h1 := ((elemCover1D_mem_iff hb m (q / b) hq' x).mpr ⟨p₁, hp₁, hx₁⟩).2
      rw [hsplit_eq] at h1
      have h2 : (((q / b) * b : ℕ) : ℝ) / (b : ℝ) ^ (m + 1) ≤ x := by
        refine le_trans (div_le_div_of_nonneg_right ?_ hbpow.le) hx₂.1
        exact_mod_cast Nat.le_add_right ((q / b) * b) c₂
      linarith
    · have h2 := ((elemCover1D_mem_iff hb m (q / b) hq' x).mpr ⟨p₂, hp₂, hx₂⟩).2
      rw [hsplit_eq] at h2
      have h1 : (((q / b) * b : ℕ) : ℝ) / (b : ℝ) ^ (m + 1) ≤ x := by
        refine le_trans (div_le_div_of_nonneg_right ?_ hbpow.le) hx₁.1
        exact_mod_cast Nat.le_add_right ((q / b) * b) c₁
      linarith
    · have hcne : c₁ ≠ c₂ := fun h ↦ hne (by rw [h])
      have h1_lt : x * (b : ℝ) ^ (m + 1) < (((q / b) * b + c₁ + 1 : ℕ) : ℝ) :=
        (lt_div_iff₀ hbpow).mp hx₁.2
      have h1_ge : (((q / b) * b + c₁ : ℕ) : ℝ) ≤ x * (b : ℝ) ^ (m + 1) :=
        (div_le_iff₀ hbpow).mp hx₁.1
      have h2_lt : x * (b : ℝ) ^ (m + 1) < (((q / b) * b + c₂ + 1 : ℕ) : ℝ) :=
        (lt_div_iff₀ hbpow).mp hx₂.2
      have h2_ge : (((q / b) * b + c₂ : ℕ) : ℝ) ≤ x * (b : ℝ) ^ (m + 1) :=
        (div_le_iff₀ hbpow).mp hx₂.1
      rcases lt_or_gt_of_ne hcne with hlt | hgt
      · have : (((q / b) * b + c₁ + 1 : ℕ) : ℝ) ≤ (((q / b) * b + c₂ : ℕ) : ℝ) := by
          exact_mod_cast (show (q / b) * b + c₁ + 1 ≤ (q / b) * b + c₂ by omega)
        linarith
      · have : (((q / b) * b + c₂ + 1 : ℕ) : ℝ) ≤ (((q / b) * b + c₁ : ℕ) : ℝ) := by
          exact_mod_cast (show (q / b) * b + c₂ + 1 ≤ (q / b) * b + c₁ by omega)
        linarith

/-- Extended 1D elementary cover of `[0, q / b^m)` valid for all `q ≤ b^m` (including `q = b^m`,
where `[0, 1)` is a single elementary interval `(0, 0)`). -/
def elemCover1DLe (b m q : ℕ) : Finset (ℕ × ℕ) :=
  if q = b ^ m then {(0, 0)} else elemCover1D b m q

private lemma elemCover1DLe_card_le {b : ℕ} (hb : 2 ≤ b) (m q : ℕ) :
    (elemCover1DLe b m q).card ≤ m * (b - 1) + 1 := by
  unfold elemCover1DLe
  split_ifs
  · simp
  · exact Nat.le_succ_of_le (elemCover1D_card_le hb m q)

private lemma elemCover1DLe_snd_lt {b : ℕ} (hb : 2 ≤ b) {m q : ℕ} (hq : q ≤ b ^ m) :
    ∀ p ∈ elemCover1DLe b m q, p.2 < b ^ p.1 := by
  unfold elemCover1DLe
  split_ifs with h
  · intro p hp
    simp only [Finset.mem_singleton] at hp
    subst hp
    simp
  · exact elemCover1D_snd_lt hb m q (lt_of_le_of_ne hq h)

private lemma elemCover1DLe_sum_len {b : ℕ} (hb : 2 ≤ b) {m q : ℕ} (hq : q ≤ b ^ m) :
    ∑ p ∈ elemCover1DLe b m q, ((1 : ℝ) / (b : ℝ) ^ p.1) = (q : ℝ) / (b : ℝ) ^ m := by
  unfold elemCover1DLe
  split_ifs with h
  · subst h
    have hbpow : (b : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))
    simp [div_self hbpow]
  · exact elemCover1D_sum_len_of_lt hb m q (lt_of_le_of_ne hq h)

private lemma elemCover1DLe_mem_iff {b : ℕ} (hb : 2 ≤ b) {m q : ℕ} (hq : q ≤ b ^ m) (x : ℝ) :
    x ∈ Set.Ico (0 : ℝ) ((q : ℝ) / (b : ℝ) ^ m) ↔
      ∃ p ∈ elemCover1DLe b m q,
        x ∈ Set.Ico ((p.2 : ℝ) / (b : ℝ) ^ p.1) (((p.2 + 1 : ℕ) : ℝ) / (b : ℝ) ^ p.1) := by
  unfold elemCover1DLe
  split_ifs with h
  · subst h
    have hbpow : (b : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))
    simp [div_self hbpow]
  · exact elemCover1D_mem_iff hb m q (lt_of_le_of_ne hq h) x

private lemma elemCover1DLe_pairwise_disjoint {b : ℕ} (hb : 2 ≤ b) {m q : ℕ} (hq : q ≤ b ^ m) :
    (elemCover1DLe b m q : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p ↦ Set.Ico ((p.2 : ℝ) / (b : ℝ) ^ p.1) (((p.2 + 1 : ℕ) : ℝ) / (b : ℝ) ^ p.1)) := by
  unfold elemCover1DLe
  split_ifs with h
  · simp
  · exact elemCover1D_pairwise_disjoint hb m q (lt_of_le_of_ne hq h)

/-! ### Star discrepancy and Halton sequence bound (Theorem 2.35) -/

/-- Local discrepancy of the first `K` points of a sequence `x : ℕ → Fin d → ℝ` at a corner
`t ∈ [0, 1]^d`:
$\Delta_K(\mathbf{t}) = \frac{1}{K} \#\{k < K : \mathbf{x}_k \in [\mathbf{0}, \mathbf{t}]\}
  - \prod_{j=1}^d t_j$. -/
noncomputable def localDiscrepancy {d : ℕ} (x : ℕ → Fin d → ℝ) (K : ℕ) (t : Fin d → ℝ) : ℝ :=
  (((Finset.range K).filter (fun k ↦ ∀ j : Fin d, x k j ≤ t j)).card : ℝ) / (K : ℝ) -
    ∏ j : Fin d, t j

/-- The star discrepancy $D^*(\{\mathbf{x}_k\}, K)$ on $[0, 1]^d$
(Sec. III.A Eq. (282) on $[0, 1]^d$, `main.tex:282`):
$D^*(\{\mathbf{x}_k\}, K) = \sup_{\mathbf{t} \in [0, 1]^d} |\Delta_K(\mathbf{t})|$. -/
noncomputable def starDiscrepancy {d : ℕ} (x : ℕ → Fin d → ℝ) (K : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ t ∈ hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)),
    r = |localDiscrepancy x K t|}

private lemma bddAbove_localDiscrepancy {d : ℕ} (x : ℕ → Fin d → ℝ) (K : ℕ) :
    BddAbove {r : ℝ | ∃ t ∈ hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)),
      r = |localDiscrepancy x K t|} := by
  refine ⟨2, ?_⟩
  rintro r ⟨t, ht, rfl⟩
  rw [mem_hyperrect_iff] at ht
  have hcard_le : (((Finset.range K).filter (fun k ↦ ∀ j : Fin d, x k j ≤ t j)).card : ℝ) /
      (K : ℝ) ≤ 1 := by
    by_cases hK : K = 0
    · subst hK; simp
    · have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
      rw [div_le_one hKpos]
      have hle : ((Finset.range K).filter (fun k ↦ ∀ j : Fin d, x k j ≤ t j)).card ≤ K :=
        (Finset.card_filter_le _ _).trans (by simp)
      exact_mod_cast hle
  have hcard_nn : 0 ≤ (((Finset.range K).filter (fun k ↦ ∀ j : Fin d, x k j ≤ t j)).card : ℝ) /
      (K : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hprod_nn : 0 ≤ ∏ j : Fin d, t j := Finset.prod_nonneg fun j _ ↦ (ht j).1
  have hprod_le : ∏ j : Fin d, t j ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ (ht j).1) (fun j _ ↦ (ht j).2)
  unfold localDiscrepancy
  rw [abs_le]
  constructor <;> linarith

/-- Pointwise bound: for every `t ∈ [0, 1]^d`, `|localDiscrepancy x K t| ≤ starDiscrepancy x K`. -/
theorem abs_localDiscrepancy_le_starDiscrepancy {d : ℕ} (x : ℕ → Fin d → ℝ) (K : ℕ)
    {t : Fin d → ℝ}
    (ht : t ∈ hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ))) :
    |localDiscrepancy x K t| ≤ starDiscrepancy x K :=
  le_csSup (bddAbove_localDiscrepancy x K) ⟨t, ht, rfl⟩

/-- Nonnegativity of `starDiscrepancy`. -/
theorem starDiscrepancy_nonneg {d : ℕ} (x : ℕ → Fin d → ℝ) (K : ℕ) :
    0 ≤ starDiscrepancy x K := by
  have h0 : (fun _ : Fin d ↦ (0 : ℝ)) ∈
      hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)) := by
    rw [mem_hyperrect_iff]; intro _; exact ⟨le_rfl, zero_le_one⟩
  exact (abs_nonneg _).trans (abs_localDiscrepancy_le_starDiscrepancy x K h0)

/-- Indicator-sum representation of `localDiscrepancy`. -/
theorem localDiscrepancy_eq_sum_indicator {d : ℕ} (x : ℕ → Fin d → ℝ) (K : ℕ) (t : Fin d → ℝ) :
    localDiscrepancy x K t =
      ∑ k ∈ Finset.range K,
        (1 / (K : ℝ)) * (if ∀ j : Fin d, x k j ≤ t j then (1 : ℝ) else 0) -
        ∏ j : Fin d, t j := by
  classical
  unfold localDiscrepancy
  rw [← Finset.mul_sum, Finset.sum_boole, one_div_mul_eq_div]

private lemma halton_box_count_bound {d : ℕ} {b : Fin d → ℕ}
    (hb : ∀ j, 2 ≤ b j) (hcop : ∀ i j, i ≠ j → Nat.Coprime (b i) (b j))
    (m q : Fin d → ℕ) (hq : ∀ j, q j ≤ b j ^ m j) (K : ℕ) :
    |(((Finset.range K).filter (fun k ↦
        ∀ j : Fin d, haltonPoint b k j < (q j : ℝ) / (b j : ℝ) ^ m j)).card : ℝ) -
        (K : ℝ) * ∏ j : Fin d, ((q j : ℝ) / (b j : ℝ) ^ m j)| ≤
      ∏ j : Fin d, (((m j * (b j - 1) + 1 : ℕ) : ℝ)) := by
  classical
  let cov : Fin d → Finset (ℕ × ℕ) := fun j ↦ elemCover1DLe (b j) (m j) (q j)
  let boxes : Finset (Fin d → ℕ × ℕ) := Fintype.piFinset cov
  let S (P : Fin d → ℕ × ℕ) : Finset ℕ :=
    (Finset.range K).filter (fun k ↦
      ∀ j : Fin d, haltonPoint b k j ∈
        Set.Ico (((P j).2 : ℝ) / (b j : ℝ) ^ (P j).1)
          ((((P j).2 + 1 : ℕ) : ℝ) / (b j : ℝ) ^ (P j).1))
  have hdisj : (boxes : Set (Fin d → ℕ × ℕ)).PairwiseDisjoint S := by
    intro P₁ hP₁ P₂ hP₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk₁ hk₂
    have hex : ∃ j : Fin d, P₁ j ≠ P₂ j := Function.ne_iff.mp hne
    obtain ⟨j, hj⟩ := hex
    simp only [Finset.mem_coe, boxes, Fintype.mem_piFinset] at hP₁ hP₂
    simp only [S, Finset.mem_filter] at hk₁ hk₂
    exact Set.disjoint_left.mp
      (elemCover1DLe_pairwise_disjoint (hb j) (hq j) (hP₁ j) (hP₂ j) hj) (hk₁.2 j) (hk₂.2 j)
  have hunion : (Finset.range K).filter (fun k ↦
      ∀ j : Fin d, haltonPoint b k j < (q j : ℝ) / (b j : ℝ) ^ m j) =
      boxes.biUnion S := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_biUnion, boxes, Fintype.mem_piFinset, S]
    constructor
    · intro ⟨hkK, hklt⟩
      have hex : ∀ j : Fin d, ∃ p ∈ cov j,
          haltonPoint b k j ∈ Set.Ico ((p.2 : ℝ) / (b j : ℝ) ^ p.1)
            (((p.2 + 1 : ℕ) : ℝ) / (b j : ℝ) ^ p.1) := fun j ↦
        (elemCover1DLe_mem_iff (hb j) (hq j) (haltonPoint b k j)).mp
          ⟨(haltonPoint_mem_Ico hb k j).1, hklt j⟩
      choose P hP using hex
      exact ⟨P, fun j ↦ (hP j).1, hkK, fun j ↦ (hP j).2⟩
    · rintro ⟨P, hP, hkK, hmem⟩
      refine ⟨hkK, fun j ↦ ?_⟩
      exact ((elemCover1DLe_mem_iff (hb j) (hq j) (haltonPoint b k j)).mpr
        ⟨P j, hP j, hmem j⟩).2
  have hcard_eq : (((Finset.range K).filter (fun k ↦
      ∀ j : Fin d, haltonPoint b k j < (q j : ℝ) / (b j : ℝ) ^ m j)).card : ℝ) =
      ∑ P ∈ boxes, ((S P).card : ℝ) := by
    rw [hunion, Finset.card_biUnion hdisj, Nat.cast_sum]
  have hvol_eq : (K : ℝ) * ∏ j : Fin d, ((q j : ℝ) / (b j : ℝ) ^ m j) =
      ∑ P ∈ boxes, (K : ℝ) * ∏ j : Fin d, ((1 : ℝ) / (b j : ℝ) ^ (P j).1) := by
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [← elemCover1DLe_sum_len (hb _) (hq _)]
    exact Finset.prod_univ_sum cov (fun j (p : ℕ × ℕ) ↦ (1 : ℝ) / (b j : ℝ) ^ p.1)
  rw [hcard_eq, hvol_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ P ∈ boxes, (((S P).card : ℝ) - (K : ℝ) * ∏ j : Fin d, ((1 : ℝ) / (b j : ℝ) ^ (P j).1))|
        ≤ ∑ P ∈ boxes, |((S P).card : ℝ) -
            (K : ℝ) * ∏ j : Fin d, ((1 : ℝ) / (b j : ℝ) ^ (P j).1)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _P ∈ boxes, (1 : ℝ) := by
          refine Finset.sum_le_sum fun P hP ↦ ?_
          simp only [boxes, Fintype.mem_piFinset] at hP
          exact halton_elemBox_count_error_le_one hb hcop (fun j ↦ (P j).1) (fun j ↦ (P j).2)
            (fun j ↦ elemCover1DLe_snd_lt (hb j) (hq j) (P j) (hP j)) K
    _ = (boxes.card : ℝ) := by simp
    _ ≤ ∏ j : Fin d, (((m j * (b j - 1) + 1 : ℕ) : ℝ)) := by
          rw [Fintype.card_piFinset, Nat.cast_prod]
          refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun j _ ↦ ?_
          exact_mod_cast elemCover1DLe_card_le (hb j) (m j) (q j)

private lemma prod_sub_prod_le_sum_sub :
    ∀ {d : ℕ} {u v : Fin d → ℝ},
      (∀ j, 0 ≤ u j) → (∀ j, u j ≤ v j) → (∀ j, v j ≤ 1) →
      ∏ j : Fin d, v j - ∏ j : Fin d, u j ≤ ∑ j : Fin d, (v j - u j)
  | 0, _, _, _, _, _ => by simp
  | d + 1, u, v, hu, huv, hv => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hih := prod_sub_prod_le_sum_sub (fun j : Fin d ↦ hu j.succ)
      (fun j : Fin d ↦ huv j.succ) (fun j : Fin d ↦ hv j.succ)
    have hpu_nn : 0 ≤ ∏ j : Fin d, u j.succ := Finset.prod_nonneg fun j _ ↦ hu j.succ
    have hpu_le : ∏ j : Fin d, u j.succ ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ ↦ hu j.succ) (fun j _ ↦ (huv j.succ).trans (hv j.succ))
    have h1 : (v 0 - u 0) * ∏ j : Fin d, u j.succ ≤ v 0 - u 0 :=
      mul_le_of_le_one_right (sub_nonneg.mpr (huv 0)) hpu_le
    have h2 : v 0 * (∏ j : Fin d, v j.succ - ∏ j : Fin d, u j.succ) ≤
        ∏ j : Fin d, v j.succ - ∏ j : Fin d, u j.succ := by
      have hdiff_nn : 0 ≤ ∏ j : Fin d, v j.succ - ∏ j : Fin d, u j.succ :=
        sub_nonneg.mpr (Finset.prod_le_prod₀ (fun j _ ↦ hu j.succ) (fun j _ ↦ huv j.succ))
      exact mul_le_of_le_one_left hdiff_nn (hv 0)
    linarith

/-- **Explicit non-asymptotic Halton star-discrepancy bound** (Leobacher & Pillichshammer 2014,
Theorem 2.35; `main.tex:288`): for any $d$ pairwise coprime bases $b_0, \dots, b_{d-1} \ge 2$ and
any $K \ge 1$,
$$D^*(\mathrm{haltonPoint}\, b, K) \le \frac{d}{K} +
  \frac{1}{K} \prod_{j=0}^{d-1} \left((b_j - 1)\left(\frac{\log K}{\log b_j} + 1\right)
  + 1\right).$$ -/
theorem halton_starDiscrepancy_le {d : ℕ} {b : Fin d → ℕ}
    (hb : ∀ j, 2 ≤ b j) (hcop : ∀ i j, i ≠ j → Nat.Coprime (b i) (b j))
    {K : ℕ} (hK : 1 ≤ K) :
    starDiscrepancy (haltonPoint b) K ≤
      (d : ℝ) / (K : ℝ) +
      (1 / (K : ℝ)) *
        ∏ j : Fin d, (((b j : ℝ) - 1) * (Real.log (K : ℝ) / Real.log (b j : ℝ) + 1) + 1) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  -- Choose resolution m_j = ⌊log K / log b_j⌋ + 1 so b_j^{m_j} > K
  let m : Fin d → ℕ := fun j ↦ ⌊Real.log (K : ℝ) / Real.log (b j : ℝ)⌋₊ + 1
  have hlogb_pos : ∀ j : Fin d, 0 < Real.log (b j : ℝ) := fun j ↦
    Real.log_pos (by have := hb j; exact_mod_cast (show 1 < b j by omega))
  have hm_le : ∀ j : Fin d, (m j : ℝ) ≤ Real.log (K : ℝ) / Real.log (b j : ℝ) + 1 := fun j ↦ by
    have hnn : 0 ≤ Real.log (K : ℝ) / Real.log (b j : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hK)) (hlogb_pos j).le
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hnn]
  have hpow_gt : ∀ j : Fin d, (K : ℝ) < (b j : ℝ) ^ m j := fun j ↦ by
    have hlt : Real.log (K : ℝ) / Real.log (b j : ℝ) < (m j : ℝ) := by
      simp only [m, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hmul : Real.log (K : ℝ) < (m j : ℝ) * Real.log (b j : ℝ) :=
      (div_lt_iff₀ (hlogb_pos j)).mp hlt
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log hKpos, ← Real.log_pow,
      Real.exp_log (pow_pos (Nat.cast_pos.mpr (by have := hb j; omega)) (m j))] at hexp
    exact hexp
  have hinv_le : ∀ j : Fin d, (1 : ℝ) / (b j : ℝ) ^ m j ≤ 1 / (K : ℝ) := fun j ↦
    one_div_le_one_div_of_le hKpos (hpow_gt j).le
  -- Bound the product of elementary-box counts
  have hbox_prod_le :
      ∏ j : Fin d, (((m j * (b j - 1) + 1 : ℕ) : ℝ)) ≤
        ∏ j : Fin d, (((b j : ℝ) - 1) * (Real.log (K : ℝ) / Real.log (b j : ℝ) + 1) + 1) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun j _ ↦ ?_
    have hb1 : ((b j - 1 : ℕ) : ℝ) = (b j : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := hb j; omega), Nat.cast_one]
    have hb_ge1 : (0 : ℝ) ≤ (b j : ℝ) - 1 := by
      have hbj : (2 : ℝ) ≤ (b j : ℝ) := by exact_mod_cast hb j
      linarith
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, hb1]
    nlinarith [hm_le j]
  -- Apply csSup_le over all t ∈ [0, 1]^d
  have hne : {r : ℝ | ∃ t ∈ hyperrect (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)),
      r = |localDiscrepancy (haltonPoint b) K t|}.Nonempty := by
    refine ⟨_, ⟨fun _ ↦ 0, ?_, rfl⟩⟩
    rw [mem_hyperrect_iff]; intro _; exact ⟨le_rfl, zero_le_one⟩
  refine csSup_le hne ?_
  rintro r ⟨t, ht, rfl⟩
  rw [mem_hyperrect_iff] at ht
  let qLo : Fin d → ℕ := fun j ↦ ⌊t j * (b j : ℝ) ^ m j⌋₊
  let qHi : Fin d → ℕ := fun j ↦ min (b j ^ m j) (qLo j + 1)
  have hbpow_pos : ∀ j : Fin d, (0 : ℝ) < (b j : ℝ) ^ m j := fun j ↦
    pow_pos (Nat.cast_pos.mpr (by have := hb j; omega)) (m j)
  have hqLo_le : ∀ j, qLo j ≤ b j ^ m j := fun j ↦ by
    have : t j * (b j : ℝ) ^ m j ≤ ((b j ^ m j : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; nlinarith [(ht j).2, hbpow_pos j]
    exact Nat.floor_le_of_le this
  have hqHi_le : ∀ j, qHi j ≤ b j ^ m j := fun j ↦ min_le_left _ _
  let tLo : Fin d → ℝ := fun j ↦ (qLo j : ℝ) / (b j : ℝ) ^ m j
  let tHi : Fin d → ℝ := fun j ↦ (qHi j : ℝ) / (b j : ℝ) ^ m j
  have htLo_le : ∀ j, tLo j ≤ t j := fun j ↦ by
    rw [div_le_iff₀ (hbpow_pos j)]
    exact Nat.floor_le (mul_nonneg (ht j).1 (hbpow_pos j).le)
  have ht_le_tHi : ∀ j, t j ≤ tHi j := fun j ↦ by
    simp only [tHi, qHi]
    by_cases h : qLo j + 1 ≤ b j ^ m j
    · rw [min_eq_right h, le_div_iff₀ (hbpow_pos j)]
      push_cast
      exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_left (by omega), Nat.cast_pow, div_self (hbpow_pos j).ne']
      exact (ht j).2
  have htHi_sub_tLo : ∀ j, tHi j - tLo j ≤ 1 / (K : ℝ) := fun j ↦ by
    have hq_sub : (qHi j : ℝ) - (qLo j : ℝ) ≤ 1 := by
      have : qHi j ≤ qLo j + 1 := min_le_right _ _
      have : (qHi j : ℝ) ≤ (qLo j : ℝ) + 1 := by exact_mod_cast this
      linarith
    calc
      tHi j - tLo j = ((qHi j : ℝ) - (qLo j : ℝ)) / (b j : ℝ) ^ m j := by
        simp only [tHi, tLo, sub_div]
      _ ≤ 1 / (b j : ℝ) ^ m j := div_le_div_of_nonneg_right hq_sub (hbpow_pos j).le
      _ ≤ 1 / (K : ℝ) := hinv_le j
  -- Sandwich the point count between the lower and upper b-adic boxes
  let countLo := ((Finset.range K).filter (fun k ↦ ∀ j, haltonPoint b k j < tLo j)).card
  let countMid := ((Finset.range K).filter (fun k ↦ ∀ j, haltonPoint b k j ≤ t j)).card
  let countHi := ((Finset.range K).filter (fun k ↦ ∀ j, haltonPoint b k j < tHi j)).card
  have hcount_lo_le : countLo ≤ countMid := by
    refine Finset.card_le_card fun k hk ↦ ?_
    simp only [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, fun j ↦ (hk.2 j).le.trans (htLo_le j)⟩
  have hcount_mid_le : countMid ≤ countHi := by
    refine Finset.card_le_card fun k hk ↦ ?_
    simp only [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, fun j ↦ ?_⟩
    by_cases h1 : t j < 1
    · have hlt_bm : qLo j < b j ^ m j := by
        have : t j * (b j : ℝ) ^ m j < ((b j ^ m j : ℕ) : ℝ) := by
          rw [Nat.cast_pow]; nlinarith [hbpow_pos j]
        have hfl : (qLo j : ℝ) < ((b j ^ m j : ℕ) : ℝ) :=
          lt_of_le_of_lt (Nat.floor_le (mul_nonneg (ht j).1 (hbpow_pos j).le)) this
        exact_mod_cast hfl
      have hqHi_eq : qHi j = qLo j + 1 := min_eq_right hlt_bm
      have ht_lt : t j < tHi j := by
        simp only [tHi, hqHi_eq, lt_div_iff₀ (hbpow_pos j)]
        push_cast
        exact Nat.lt_floor_add_one _
      exact lt_of_le_of_lt (hk.2 j) ht_lt
    · have ht1 : t j = 1 := le_antisymm (ht j).2 (not_lt.mp h1)
      have hqLo_eq : qLo j = b j ^ m j := by
        simp only [qLo, ht1, one_mul]
        rw [← Nat.cast_pow, Nat.floor_natCast]
      have hqHi_eq : qHi j = b j ^ m j := by simp [qHi, hqLo_eq]
      have htHi1 : tHi j = 1 := by
        simp only [tHi, hqHi_eq, Nat.cast_pow, div_self (hbpow_pos j).ne']
      rw [htHi1]
      exact (haltonPoint_mem_Ico hb k j).2
  -- Volume gap between upper and lower boxes is ≤ d / K
  have hvol_gap : ∏ j : Fin d, tHi j - ∏ j : Fin d, tLo j ≤ (d : ℝ) / (K : ℝ) := by
    have h1 := prod_sub_prod_le_sum_sub
      (u := tLo) (v := tHi)
      (fun j ↦ div_nonneg (Nat.cast_nonneg _) (hbpow_pos j).le)
      (fun j ↦ (htLo_le j).trans (ht_le_tHi j))
      (fun j ↦ by
        simp only [tHi]
        rw [div_le_one (hbpow_pos j)]
        have : (qHi j : ℝ) ≤ ((b j ^ m j : ℕ) : ℝ) := by exact_mod_cast hqHi_le j
        simpa [Nat.cast_pow] using this)
    calc
      ∏ j : Fin d, tHi j - ∏ j : Fin d, tLo j ≤ ∑ j : Fin d, (tHi j - tLo j) := h1
      _ ≤ ∑ _j : Fin d, (1 / (K : ℝ)) := Finset.sum_le_sum fun j _ ↦ htHi_sub_tLo j
      _ = (d : ℝ) / (K : ℝ) := by simp [div_eq_mul_inv]
  have hprod_lo_le : ∏ j : Fin d, tLo j ≤ ∏ j : Fin d, t j :=
    Finset.prod_le_prod₀ (fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (hbpow_pos j).le)
      (fun j _ ↦ htLo_le j)
  have hprod_le_hi : ∏ j : Fin d, t j ≤ ∏ j : Fin d, tHi j :=
    Finset.prod_le_prod₀ (fun j _ ↦ (ht j).1) (fun j _ ↦ ht_le_tHi j)
  -- Apply elementary-box count bounds to tLo and tHi
  let B : ℝ := ∏ j : Fin d, (((m j * (b j - 1) + 1 : ℕ) : ℝ))
  have herrLo := halton_box_count_bound hb hcop m qLo hqLo_le K
  have herrHi := halton_box_count_bound hb hcop m qHi hqHi_le K
  have hB_le : B / (K : ℝ) ≤ (1 / (K : ℝ)) *
      ∏ j : Fin d, (((b j : ℝ) - 1) * (Real.log (K : ℝ) / Real.log (b j : ℝ) + 1) + 1) := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hbox_prod_le hKpos.le
  have hlo_div : (countLo : ℝ) / (K : ℝ) ≥ ∏ j : Fin d, tLo j - B / (K : ℝ) := by
    have h1 := (abs_le.mp herrLo).1
    have h2 : (K : ℝ) * ∏ j : Fin d, tLo j - B ≤ (countLo : ℝ) := by linarith
    have h3 := div_le_div_of_nonneg_right h2 hKpos.le
    rw [sub_div, mul_div_cancel_left₀ _ hKpos.ne'] at h3
    exact h3
  have hhi_div : (countHi : ℝ) / (K : ℝ) ≤ ∏ j : Fin d, tHi j + B / (K : ℝ) := by
    have h1 := (abs_le.mp herrHi).2
    have h2 : (countHi : ℝ) ≤ (K : ℝ) * ∏ j : Fin d, tHi j + B := by linarith
    have h3 := div_le_div_of_nonneg_right h2 hKpos.le
    rw [add_div, mul_div_cancel_left₀ _ hKpos.ne'] at h3
    exact h3
  have hmid_lo : (countLo : ℝ) / (K : ℝ) ≤ (countMid : ℝ) / (K : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcount_lo_le) hKpos.le
  have hmid_hi : (countMid : ℝ) / (K : ℝ) ≤ (countHi : ℝ) / (K : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcount_mid_le) hKpos.le
  unfold localDiscrepancy
  rw [abs_le]
  constructor <;> linarith

/-- Explicit constant for the Halton star-discrepancy bound `C * (log K)^d / K` for all `K ≥ 2`. -/
noncomputable def haltonDiscrepancyConst {d : ℕ} (b : Fin d → ℕ) : ℝ :=
  (d : ℝ) / (Real.log 2) ^ d +
    ∏ j : Fin d, (((b j : ℝ) - 1) * (1 / Real.log (b j : ℝ) + 1 / Real.log 2) + 1 / Real.log 2)

/-- Non-asymptotic `C * (log K)^d / K` form of Theorem 2.35 (`main.tex:288`) valid for every
$K \ge 2$ and every $d$ pairwise coprime bases $b_0, \dots, b_{d-1} \ge 2$. -/
theorem halton_starDiscrepancy_le_const_mul_log_pow_div {d : ℕ} {b : Fin d → ℕ}
    (hb : ∀ j, 2 ≤ b j) (hcop : ∀ i j, i ≠ j → Nat.Coprime (b i) (b j))
    {K : ℕ} (hK : 2 ≤ K) :
    starDiscrepancy (haltonPoint b) K ≤
      haltonDiscrepancyConst b * ((Real.log (K : ℝ)) ^ d / (K : ℝ)) := by
  have hK1 : 1 ≤ K := by omega
  have hbase := halton_starDiscrepancy_le hb hcop hK1
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogK_ge : Real.log 2 ≤ Real.log (K : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hK)
  have hlogK_pos : 0 < Real.log (K : ℝ) := lt_of_lt_of_le hlog2_pos hlogK_ge
  have h1_le : 1 ≤ Real.log (K : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogK_ge
  have hterm1 : (d : ℝ) / (K : ℝ) ≤
      ((d : ℝ) / (Real.log 2) ^ d) * ((Real.log (K : ℝ)) ^ d / (K : ℝ)) := by
    have hpow : (Real.log 2) ^ d ≤ (Real.log (K : ℝ)) ^ d :=
      pow_le_pow_left₀ hlog2_pos.le hlogK_ge d
    have hpow_pos : 0 < (Real.log 2) ^ d := pow_pos hlog2_pos d
    have hratio : 1 ≤ (Real.log (K : ℝ)) ^ d / (Real.log 2) ^ d :=
      (one_le_div hpow_pos).mpr hpow
    have hrew : ((d : ℝ) / (Real.log 2) ^ d) * ((Real.log (K : ℝ)) ^ d / (K : ℝ)) =
        ((d : ℝ) / (K : ℝ)) * ((Real.log (K : ℝ)) ^ d / (Real.log 2) ^ d) := by ring
    rw [hrew]
    exact le_mul_of_one_le_right (div_nonneg (Nat.cast_nonneg _) hKpos.le) hratio
  have hterm2 :
      (1 / (K : ℝ)) *
        ∏ j : Fin d, (((b j : ℝ) - 1) * (Real.log (K : ℝ) / Real.log (b j : ℝ) + 1) + 1) ≤
      (∏ j : Fin d,
          (((b j : ℝ) - 1) * (1 / Real.log (b j : ℝ) + 1 / Real.log 2) + 1 / Real.log 2)) *
        ((Real.log (K : ℝ)) ^ d / (K : ℝ)) := by
    have hprod :
        ∏ j : Fin d, (((b j : ℝ) - 1) * (Real.log (K : ℝ) / Real.log (b j : ℝ) + 1) + 1) ≤
        (∏ j : Fin d,
            (((b j : ℝ) - 1) * (1 / Real.log (b j : ℝ) + 1 / Real.log 2) + 1 / Real.log 2)) *
          (Real.log (K : ℝ)) ^ d := by
      have hpow_eq : (Real.log (K : ℝ)) ^ d = ∏ _j : Fin d, Real.log (K : ℝ) := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hpow_eq, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ ?_ fun j _ ↦ ?_
      · intro j _
        have hlogb : 0 < Real.log (b j : ℝ) :=
          Real.log_pos (by have := hb j; exact_mod_cast (show 1 < b j by omega))
        have hb1 : 0 ≤ (b j : ℝ) - 1 := by
          have hbj : (2 : ℝ) ≤ (b j : ℝ) := by exact_mod_cast hb j
          linarith
        positivity
      · have hb1 : 0 ≤ (b j : ℝ) - 1 := by
          have hbj : (2 : ℝ) ≤ (b j : ℝ) := by exact_mod_cast hb j
          linarith
        have hlogb : 0 < Real.log (b j : ℝ) :=
          Real.log_pos (by have := hb j; exact_mod_cast (show 1 < b j by omega))
        have hmul_eq : (((b j : ℝ) - 1) * (1 / Real.log (b j : ℝ) + 1 / Real.log 2) +
              1 / Real.log 2) * Real.log (K : ℝ) =
            ((b j : ℝ) - 1) * (Real.log (K : ℝ) / Real.log (b j : ℝ) +
              Real.log (K : ℝ) / Real.log 2) + Real.log (K : ℝ) / Real.log 2 := by ring
        rw [hmul_eq]
        nlinarith [h1_le, hb1]
    have h1 := mul_le_mul_of_nonneg_left hprod (one_div_nonneg.mpr hKpos.le)
    refine h1.trans_eq ?_
    ring
  unfold haltonDiscrepancyConst
  rw [add_mul]
  exact hbase.trans (add_le_add hterm1 hterm2)

/-- **Asymptotic Halton star-discrepancy theorem** (Theorem 2.35 of Leobacher & Pillichshammer
2014, cited at `main.tex:288`):
$$D^*(\mathrm{haltonPoint}\, b, K) = \mathcal{O}\!\left(\frac{(\log K)^d}{K}\right)
  \quad (K \to \infty).$$ -/
theorem halton_starDiscrepancy_isBigO {d : ℕ} {b : Fin d → ℕ}
    (hb : ∀ j, 2 ≤ b j) (hcop : ∀ i j, i ≠ j → Nat.Coprime (b i) (b j)) :
    (fun K : ℕ ↦ starDiscrepancy (haltonPoint b) K) =O[atTop]
      (fun K : ℕ ↦ (Real.log (K : ℝ)) ^ d / (K : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (haltonDiscrepancyConst b) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with K hK
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogK_pos : 0 < Real.log (K : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (starDiscrepancy_nonneg _ _),
    abs_of_nonneg (div_nonneg (pow_nonneg hlogK_pos.le d) hKpos.le)]
  exact halton_starDiscrepancy_le_const_mul_log_pow_div hb hcop hK

end Papers.arxiv_2509_14451
