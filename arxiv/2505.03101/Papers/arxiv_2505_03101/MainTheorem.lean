module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "Multiplication of polynomials
   over the binary field", arXiv:2505.03101v1, https://arxiv.org/abs/2505.03101v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2505_03101.SpecialMul

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Binary Polynomial Multiplication (Theorem 5.4 and Theorem 1.1)

This module completes the formalization of Chunlei Liu, "Multiplication of polynomials over the
binary field" (`arXiv:2505.03101`), proving Theorem 5.4 and the headline Theorem 1.1 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

## Main declarations

- `Papers.«arxiv-2505.03101».fastSMACircuit`: constructive bit-level circuit for
  $\mathrm{SMA}(f, g, m)$ instantiating the $\mathrm{GF}(2^{2^L})$ multiplication gadget via
  Barrett reduction (`barrettModMulGadget`) around one recursive level of `coarseSMACircuit L`.
- `Papers.«arxiv-2505.03101».fastSMACircuit_eval_poly`, `fastSMACircuit_eval`: exact polynomial
  and coefficient-wise correctness of `fastSMACircuit` for every $m \in \mathbb{N}$.
- `Papers.«arxiv-2505.03101».fastSMACircuit_totalCount_le_logb`,
  `fastSMACircuit_totalCount_le_log`, `fastSMACircuit_totalCount_isBigO`: Theorem 5.4, showing
  that `fastSMACircuit m` uses $O(2^m m (\log m)^2)$ bit operations.
- `Papers.«arxiv-2505.03101».polyMulBitCircuit`: constructive bit-level circuit multiplying two
  polynomials of degree $< n$ over $\mathrm{GF}(2)$ for arbitrary $n \in \mathbb{N}$ by
  zero-padding to $2^{\lceil \log_2 n \rceil}$ and invoking `fastSMACircuit`.
- `Papers.«arxiv-2505.03101».polyMulBitCircuit_eval_poly`, `polyMulBitCircuit_eval`: exact
  polynomial and coefficient-wise correctness for every $n \in \mathbb{N}$.
- `Papers.«arxiv-2505.03101».polyMulBitCircuit_totalCount_le_logb`,
  `polyMulBitCircuit_totalCount_isBigO`, `exists_fast_gf2_polyMul_circuit`: Theorem 1.1,
  showing that two polynomials of degree $< n$ over $\mathrm{GF}(2)$ can be multiplied in
  $O(n \log n (\log \log n)^2)$ bit operations.

## Source correspondence

* Section 5, Theorem 5.4 (`main.tex`, lines 555-567):
  `fastSMACircuit`, `fastSMACircuit_eval_poly`, `fastSMACircuit_totalCount_le_logb`,
  `fastSMACircuit_totalCount_le_log`, `fastSMACircuit_totalCount_isBigO`.
* Section 1, Theorem 1.1 (`main.tex`, lines 62-63 and 568):
  `polyMulBitCircuit`, `polyMulBitCircuit_eval_poly`, `polyMulBitCircuit_eval`,
  `polyMulBitCircuit_totalCount_le_logb`, `polyMulBitCircuit_totalCount_isBigO`,
  `exists_fast_gf2_polyMul_circuit`.
-/

public section

namespace Papers.arxiv_2505_03101

open Filter Asymptotics

/-! ### 1. Arithmetic and Logarithmic Helpers -/

private lemma nat_add_two_le_two_pow_succ (L : ℕ) : L + 2 ≤ 2 ^ (L + 1) := by
  induction L with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ']
    omega

private lemma logb_add_two_le_succ (L : ℕ) :
    Real.logb 2 ((L : ℝ) + 2) ≤ (L : ℝ) + 1 := by
  have hpos : (0 : ℝ) < (L : ℝ) + 2 := by positivity
  have hle : (L : ℝ) + 2 ≤ (2 : ℝ) ^ (L + 1) := by
    exact_mod_cast nat_add_two_le_two_pow_succ L
  calc
    Real.logb 2 ((L : ℝ) + 2) ≤ Real.logb 2 ((2 : ℝ) ^ (L + 1)) :=
      Real.logb_le_logb_of_le (by norm_num) hpos hle
    _ = ((L + 1 : ℕ) : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    _ = (L : ℝ) + 1 := by push_cast; ring

private lemma smaL_le_logb_add_one {m : ℕ} (hm : 1 ≤ m) :
    (smaL m : ℝ) ≤ Real.logb 2 (m : ℝ) + 1 := by
  have hL : 1 ≤ smaL m := smaL_pos hm
  have hpow : 2 ^ (smaL m - 1) ≤ m := by
    have hm1 : 1 < m + 1 := by omega
    have hlt : 2 ^ (smaL m - 1) < m + 1 := by
      simpa [smaL_def] using two_pow_pred_clog_lt_self hm1
    omega
  have hpowR : (2 : ℝ) ^ (smaL m - 1) ≤ (m : ℝ) := by exact_mod_cast hpow
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (smaL m - 1) := by positivity
  have hlog : ((smaL m - 1 : ℕ) : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    calc
      ((smaL m - 1 : ℕ) : ℝ) = Real.logb 2 ((2 : ℝ) ^ (smaL m - 1)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 (m : ℝ) := Real.logb_le_logb_of_le (by norm_num) hpos hpowR
  have hcast : ((smaL m - 1 : ℕ) : ℝ) = (smaL m : ℝ) - 1 := by simpa using Nat.cast_sub hL
  linarith

private lemma one_le_logb_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
  calc
    (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 (m : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hm)

private lemma two_le_logb_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  calc
    (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    _ ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num; exact_mod_cast hn)

private lemma clog_two_le_logb_add_one {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
  have hcpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos one_lt_two (by omega)
  have hpow : 2 ^ (Nat.clog 2 n - 1) ≤ n := by
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := two_pow_pred_clog_lt_self (by omega)
    omega
  have hpowR : (2 : ℝ) ^ (Nat.clog 2 n - 1) ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog : ((Nat.clog 2 n - 1 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc
      ((Nat.clog 2 n - 1 : ℕ) : ℝ) = Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 n - 1)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hpowR
  have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    simpa using Nat.cast_sub hcpos
  linarith

private lemma two_pow_clog_le_two_mul {n : ℕ} (hn : 1 ≤ n) :
    2 ^ Nat.clog 2 n ≤ 2 * n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · norm_num
  · have hcpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos one_lt_two hgt
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := two_pow_pred_clog_lt_self hgt
    have hsplit : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      conv_lhs => rw [show Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 by omega]
      rw [pow_succ']
    omega

private lemma one_lt_log_sixteen : (1 : ℝ) < Real.log (16 : ℝ) := by
  have hexp : Real.exp 1 < (16 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (16 : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp

/-! ### 2. Fast Special Multiplication Circuit (Theorem 5.4) -/

private noncomputable def coarseSMACircuitForBarrett (L : ℕ) :
    ArithCircuit (ZMod 2) (Fin (2 ^ L) ⊕ Fin (2 ^ L)) (Fin (2 * 2 ^ L)) :=
  (coarseSMACircuit L).mapOutput (Fin.cast (by ring : 2 * 2 ^ L = 2 ^ (L + 1)))

private lemma coarseSMACircuitForBarrett_totalCount (L : ℕ) :
    (coarseSMACircuitForBarrett L).totalCount = (coarseSMACircuit L).totalCount :=
  ArithCircuit.totalCount_mapOutput _ _

private lemma coarseSMACircuitForBarrett_eval (L : ℕ) (x y : Fin (2 ^ L) → ZMod 2)
    (k : Fin (2 * 2 ^ L)) :
    (coarseSMACircuitForBarrett L).eval (Sum.elim x y) k =
      (polyOfVec x * polyOfVec y).coeff k.val := by
  rw [coarseSMACircuitForBarrett, ArithCircuit.eval_mapOutput]
  exact coarseSMACircuit_eval L x y (Fin.cast (by ring) k)

private noncomputable def fastGF2PowMulGadget (L : ℕ) :
    ArithCircuit (ZMod 2) (Fin (2 ^ L) ⊕ Fin (2 ^ L)) (Fin (2 ^ L)) :=
  let β := chosenCantorBasis L
  let hβ := chosenCantorBasis_isCantorBasis L
  let μ := minpoly (ZMod 2) (cantorTop β)
  barrettModMulGadget (coarseSMACircuitForBarrett L) μ
    hβ.natDegree_minpoly_cantorTop (monic_minpoly_cantorTop β)

private lemma fastGF2PowMulGadget_eval (L : ℕ) (x y : Fin (2 ^ L) → ZMod 2) (j : Fin (2 ^ L)) :
    (fastGF2PowMulGadget L).eval (Sum.elim x y) j =
      (chosenCantorBasis_isCantorBasis L).powerBasis.repr
        ((∑ i, x i • (chosenCantorBasis_isCantorBasis L).powerBasis i) *
          (∑ i, y i • (chosenCantorBasis_isCantorBasis L).powerBasis i)) j := by
  let β := chosenCantorBasis L
  let hβ := chosenCantorBasis_isCantorBasis L
  let μ := minpoly (ZMod 2) (cantorTop β)
  exact mulGadget_of_modMulGadget hβ.powerBasis (cantorTop β) hβ.powerBasis_apply μ
    hβ.natDegree_minpoly_cantorTop (monic_minpoly_cantorTop β)
    (minpoly.aeval (ZMod 2) (cantorTop β)) (fastGF2PowMulGadget L)
    (barrettModMulGadget_eval (coarseSMACircuitForBarrett L)
      (coarseSMACircuitForBarrett_eval L) μ hβ.natDegree_minpoly_cantorTop
      (monic_minpoly_cantorTop β))
    x y j

private lemma fastGF2PowMulGadget_totalCount_le {L : ℕ} (hL : 1 ≤ L) :
    ((fastGF2PowMulGadget L).totalCount : ℝ) ≤ 1297 * (2 ^ L : ℝ) * (L : ℝ) ^ 2 := by
  have hbar_nat : (fastGF2PowMulGadget L).totalCount ≤
      3 * (coarseSMACircuit L).totalCount + 2 ^ L := by
    have h := barrettModMulGadget_totalCount_le (coarseSMACircuitForBarrett L)
      (minpoly (ZMod 2) (cantorTop (chosenCantorBasis L)))
      (chosenCantorBasis_isCantorBasis L).natDegree_minpoly_cantorTop
      (monic_minpoly_cantorTop (chosenCantorBasis L))
    rwa [coarseSMACircuitForBarrett_totalCount] at h
  have hbar : ((fastGF2PowMulGadget L).totalCount : ℝ) ≤
      3 * ((coarseSMACircuit L).totalCount : ℝ) + (2 ^ L : ℝ) := by
    exact_mod_cast hbar_nat
  have hcoarse := coarseSMACircuit_totalCount_le L
  have hLR : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hlog : Real.logb 2 ((L : ℝ) + 2) ≤ (L : ℝ) + 1 := logb_add_two_le_succ L
  have h2pow : (2 ^ (L + 2) : ℝ) = 4 * (2 ^ L : ℝ) := by ring
  have hf1 : 3 * (L : ℝ) + 9 ≤ 12 * (L : ℝ) := by linarith
  have hf2 : 4 * (L : ℝ) + 3 + Real.logb 2 ((L : ℝ) + 2) ≤ 9 * (L : ℝ) := by linarith
  have hf2_nonneg : (0 : ℝ) ≤ 4 * (L : ℝ) + 3 + Real.logb 2 ((L : ℝ) + 2) := by
    have hln : (0 : ℝ) ≤ Real.logb 2 ((L : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  have hcoarse' : ((coarseSMACircuit L).totalCount : ℝ) ≤ 432 * (2 ^ L : ℝ) * (L : ℝ) ^ 2 := by
    calc
      ((coarseSMACircuit L).totalCount : ℝ)
        ≤ (2 ^ (L + 2) : ℝ) * (3 * (L : ℝ) + 9) *
            (4 * (L : ℝ) + 3 + Real.logb 2 ((L : ℝ) + 2)) := hcoarse
      _ = 4 * (2 ^ L : ℝ) * (3 * (L : ℝ) + 9) *
            (4 * (L : ℝ) + 3 + Real.logb 2 ((L : ℝ) + 2)) := by rw [h2pow]
      _ ≤ 4 * (2 ^ L : ℝ) * (12 * (L : ℝ)) * (9 * (L : ℝ)) := by
        refine mul_le_mul ?_ hf2 hf2_nonneg (by positivity)
        exact mul_le_mul_of_nonneg_left hf1 (by positivity)
      _ = 432 * (2 ^ L : ℝ) * (L : ℝ) ^ 2 := by ring
  have hpow_le : (2 ^ L : ℝ) ≤ (2 ^ L : ℝ) * (L : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
    have hpos : (0 : ℝ) ≤ (2 ^ L : ℝ) := by positivity
    nlinarith
  linarith

/-- Constructive bit-level circuit for $\mathrm{SMA}(f, g, m)$ instantiating the
$\mathrm{GF}(2^{2^L})$ multiplication gadget via Barrett reduction around `coarseSMACircuit L`
(Theorem 5.4). -/
noncomputable def fastSMACircuit :
    (m : ℕ) → ArithCircuit (ZMod 2) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ (m + 1)))
  | 0 => smaBase0Circuit
  | n + 1 =>
    smaBitCircuitWith (Nat.succ_pos n)
      (chosenCantorBasis_isCantorBasis (smaL (n + 1)))
      (fastGF2PowMulGadget (smaL (n + 1)))

/-- Polynomial correctness of `fastSMACircuit`: computes the exact product
`polyOfVec f * polyOfVec g` over $\mathbb{F}_2[X]$ for every $m \in \mathbb{N}$. -/
theorem fastSMACircuit_eval_poly (m : ℕ) (f g : Fin (2 ^ m) → ZMod 2) :
    polyOfVec ((fastSMACircuit m).eval (Sum.elim f g)) = polyOfVec f * polyOfVec g := by
  cases m with
  | zero => exact smaBase0Circuit_eval_poly f g
  | succ n =>
    exact smaBitCircuitWith_eval_poly (Nat.succ_pos n)
      (chosenCantorBasis_isCantorBasis (smaL (n + 1)))
      (fastGF2PowMulGadget (smaL (n + 1)))
      (fastGF2PowMulGadget_eval (smaL (n + 1))) f g

/-- Coefficient-wise correctness of `fastSMACircuit`. -/
theorem fastSMACircuit_eval (m : ℕ) (f g : Fin (2 ^ m) → ZMod 2) (k : Fin (2 ^ (m + 1))) :
    (fastSMACircuit m).eval (Sum.elim f g) k = (polyOfVec f * polyOfVec g).coeff k.val := by
  rw [← fastSMACircuit_eval_poly m f g, coeff_polyOfVec, dite_eq_left k.isLt]

/-- Theorem 5.4 (explicit base-$2$ logarithmic bound): for every $m \ge 2$, `fastSMACircuit m`
uses at most $83092 \cdot 2^m m (\log_2 m)^2$ bit operations. -/
theorem fastSMACircuit_totalCount_le_logb {m : ℕ} (hm : 2 ≤ m) :
    ((fastSMACircuit m).totalCount : ℝ) ≤
      83092 * (2 ^ m : ℝ) * (m : ℝ) * (Real.logb 2 (m : ℝ)) ^ 2 := by
  cases m with
  | zero => omega
  | succ n =>
    let m := n + 1
    have hm1 : 1 ≤ m := Nat.succ_pos n
    have hm2 : 2 ≤ m := hm
    have hL1 : 1 ≤ smaL m := smaL_pos hm1
    have hLle : smaL m ≤ m := smaL_le hm1
    have hbase : ((fastSMACircuit m).totalCount : ℝ) ≤
        (2 ^ (m + 2) : ℝ) * (3 * (m : ℝ) + 7) * (1 + Real.logb 2 ((m : ℝ) + 2)) +
          (2 ^ (m - smaL m + 1) : ℝ) * (3 * (m : ℝ) + 9) *
            ((fastGF2PowMulGadget (smaL m)).totalCount : ℝ) :=
      smaBitCircuitWith_totalCount_le hm1 (chosenCantorBasis_isCantorBasis (smaL m))
        (fastGF2PowMulGadget (smaL m))
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := one_le_logb_of_two_le hm2
    have hlog_sq : Real.logb 2 (m : ℝ) ≤ (Real.logb 2 (m : ℝ)) ^ 2 := by nlinarith
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hlog_m2 : Real.logb 2 ((m : ℝ) + 2) ≤ 2 * Real.logb 2 (m : ℝ) := by
      calc
        Real.logb 2 ((m : ℝ) + 2) ≤ Real.logb 2 (2 * (m : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
        _ = 1 + Real.logb 2 (m : ℝ) := by
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
        _ ≤ 2 * Real.logb 2 (m : ℝ) := by linarith
    have h1_log : 1 + Real.logb 2 ((m : ℝ) + 2) ≤ 3 * (Real.logb 2 (m : ℝ)) ^ 2 := by
      nlinarith
    have hterm1 : (2 ^ (m + 2) : ℝ) * (3 * (m : ℝ) + 7) * (1 + Real.logb 2 ((m : ℝ) + 2)) ≤
        84 * (2 ^ m : ℝ) * (m : ℝ) * (Real.logb 2 (m : ℝ)) ^ 2 := by
      have h2m2 : (2 ^ (m + 2) : ℝ) = 4 * (2 ^ m : ℝ) := by ring
      have h3m7 : 3 * (m : ℝ) + 7 ≤ 7 * (m : ℝ) := by linarith
      have hnonneg : (0 : ℝ) ≤ 1 + Real.logb 2 ((m : ℝ) + 2) := by
        have hln : (0 : ℝ) ≤ Real.logb 2 ((m : ℝ) + 2) :=
          Real.logb_nonneg (by norm_num) (by linarith)
        linarith
      calc
        (2 ^ (m + 2) : ℝ) * (3 * (m : ℝ) + 7) * (1 + Real.logb 2 ((m : ℝ) + 2))
          = 4 * (2 ^ m : ℝ) * (3 * (m : ℝ) + 7) * (1 + Real.logb 2 ((m : ℝ) + 2)) := by rw [h2m2]
        _ ≤ 4 * (2 ^ m : ℝ) * (7 * (m : ℝ)) * (3 * (Real.logb 2 (m : ℝ)) ^ 2) := by
          refine mul_le_mul ?_ h1_log hnonneg (by positivity)
          exact mul_le_mul_of_nonneg_left h3m7 (by positivity)
        _ = 84 * (2 ^ m : ℝ) * (m : ℝ) * (Real.logb 2 (m : ℝ)) ^ 2 := by ring
    have hL_bound : (smaL m : ℝ) ≤ 2 * Real.logb 2 (m : ℝ) := by
      have h := smaL_le_logb_add_one hm1
      linarith
    have hL_sq : (smaL m : ℝ) ^ 2 ≤ 4 * (Real.logb 2 (m : ℝ)) ^ 2 := by
      have hL_nn : (0 : ℝ) ≤ (smaL m : ℝ) := by positivity
      nlinarith
    have hpow_m1 : 2 ^ (m - smaL m + 1) * 2 ^ smaL m = 2 ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    have hpow_m1R : (2 ^ (m - smaL m + 1) : ℝ) * (2 ^ smaL m : ℝ) = 2 * (2 ^ m : ℝ) := by
      have h : (2 ^ (m - smaL m + 1) : ℝ) * (2 ^ smaL m : ℝ) = (2 ^ (m + 1) : ℝ) := by
        exact_mod_cast hpow_m1
      rw [h]; ring
    have hgad : ((fastGF2PowMulGadget (smaL m)).totalCount : ℝ) ≤
        1297 * (2 ^ smaL m : ℝ) * (smaL m : ℝ) ^ 2 :=
      fastGF2PowMulGadget_totalCount_le hL1
    have hterm2 : (2 ^ (m - smaL m + 1) : ℝ) * (3 * (m : ℝ) + 9) *
          ((fastGF2PowMulGadget (smaL m)).totalCount : ℝ) ≤
        83008 * (2 ^ m : ℝ) * (m : ℝ) * (Real.logb 2 (m : ℝ)) ^ 2 := by
      have h3m9 : 3 * (m : ℝ) + 9 ≤ 8 * (m : ℝ) := by linarith
      calc
        (2 ^ (m - smaL m + 1) : ℝ) * (3 * (m : ℝ) + 9) *
            ((fastGF2PowMulGadget (smaL m)).totalCount : ℝ)
          ≤ (2 ^ (m - smaL m + 1) : ℝ) * (3 * (m : ℝ) + 9) *
              (1297 * (2 ^ smaL m : ℝ) * (smaL m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hgad (by positivity)
        _ = 1297 * ((2 ^ (m - smaL m + 1) : ℝ) * (2 ^ smaL m : ℝ)) *
              (3 * (m : ℝ) + 9) * (smaL m : ℝ) ^ 2 := by ring
        _ = 2594 * (2 ^ m : ℝ) * (3 * (m : ℝ) + 9) * (smaL m : ℝ) ^ 2 := by
          rw [hpow_m1R]; ring
        _ ≤ 2594 * (2 ^ m : ℝ) * (8 * (m : ℝ)) * (4 * (Real.logb 2 (m : ℝ)) ^ 2) := by
          refine mul_le_mul ?_ hL_sq (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left h3m9 (by positivity)
        _ = 83008 * (2 ^ m : ℝ) * (m : ℝ) * (Real.logb 2 (m : ℝ)) ^ 2 := by ring
    linarith

/-- Theorem 5.4 (explicit natural-logarithm bound): for every $m \ge 2$, `fastSMACircuit m`
uses at most $(83092 / (\ln 2)^2) \cdot 2^m m (\ln m)^2$ bit operations. -/
theorem fastSMACircuit_totalCount_le_log {m : ℕ} (hm : 2 ≤ m) :
    ((fastSMACircuit m).totalCount : ℝ) ≤
      (83092 / (Real.log 2) ^ 2) * (2 ^ m : ℝ) * (m : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
  have h := fastSMACircuit_totalCount_le_logb hm
  have hlogb : (Real.logb 2 (m : ℝ)) ^ 2 = (Real.log (m : ℝ)) ^ 2 / (Real.log 2) ^ 2 := by
    rw [Real.logb, div_pow]
  rw [hlogb] at h
  exact le_trans h (le_of_eq (by ring))

/-- Theorem 5.4 (asymptotic form): the bit-operation count of `fastSMACircuit m` is
$O(2^m m (\log m)^2)$ as $m \to \infty$. -/
theorem fastSMACircuit_totalCount_isBigO :
    (fun m : ℕ ↦ ((fastSMACircuit m).totalCount : ℝ)) =O[atTop]
      (fun m : ℕ ↦ (2 ^ m : ℝ) * (m : ℝ) * (Real.log (m : ℝ)) ^ 2) := by
  refine IsBigO.of_bound (83092 / (Real.log 2) ^ 2) ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hbound := fastSMACircuit_totalCount_le_log hm
  have hlog_nn : (0 : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hrhs_nn : (0 : ℝ) ≤ (2 ^ m : ℝ) * (m : ℝ) * (Real.log (m : ℝ)) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  linarith

/-! ### 3. General Binary Polynomial Multiplication Circuit (Theorem 1.1) -/

private def padPairCircuit (n m : ℕ) :
    ArithCircuit (ZMod 2) (Fin n ⊕ Fin n) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) :=
  ArithCircuit.constWire fun s ↦
    match s with
    | .inl i => if h : i.val < n then .input (.inl ⟨i.val, h⟩) else .const 0
    | .inr i => if h : i.val < n then .input (.inr ⟨i.val, h⟩) else .const 0

private lemma padPairCircuit_totalCount (n m : ℕ) : (padPairCircuit n m).totalCount = 0 :=
  ArithCircuit.totalCount_constWire _

private def padVec (n M : ℕ) (f : Fin n → ZMod 2) : Fin M → ZMod 2 :=
  fun i ↦ if h : i.val < n then f ⟨i.val, h⟩ else 0

private lemma polyOfVec_padVec {n M : ℕ} (h : n ≤ M) (f : Fin n → ZMod 2) :
    polyOfVec (padVec n M f) = polyOfVec f := by
  ext k
  rw [coeff_polyOfVec, coeff_polyOfVec]
  by_cases hkn : k < n
  · have hkM : k < M := lt_of_lt_of_le hkn h
    simp [padVec, hkn, hkM]
  · by_cases hkM : k < M
    · simp [padVec, hkn, hkM]
    · simp [hkn, hkM]

private lemma padPairCircuit_eval (n m : ℕ) (f g : Fin n → ZMod 2) :
    (padPairCircuit n m).eval (Sum.elim f g) =
      Sum.elim (padVec n (2 ^ m) f) (padVec n (2 ^ m) g) := by
  ext s
  cases s with
  | inl i =>
    simp only [padPairCircuit, ArithCircuit.eval_constWire, Sum.elim_inl, padVec]
    split_ifs <;> rfl
  | inr i =>
    simp only [padPairCircuit, ArithCircuit.eval_constWire, Sum.elim_inr, padVec]
    split_ifs <;> rfl

/-- Constructive bit-level circuit multiplying two polynomials of degree $< n$ over
$\mathrm{GF}(2)$ for arbitrary $n \in \mathbb{N}$ (Theorem 1.1). -/
noncomputable def polyMulBitCircuit (n : ℕ) :
    ArithCircuit (ZMod 2) (Fin n ⊕ Fin n) (Fin (2 * n)) :=
  let m := Nat.clog 2 n
  have hle : 2 * n ≤ 2 ^ (m + 1) := by
    have hnm : n ≤ 2 ^ m := Nat.le_pow_clog one_lt_two n
    rw [pow_succ']
    omega
  (ArithCircuit.compose (padPairCircuit n m) (fastSMACircuit m)).mapOutput
    (Fin.castLE hle)

/-- Total bit-operation count of `polyMulBitCircuit n` equals that of
`fastSMACircuit (Nat.clog 2 n)`. -/
theorem polyMulBitCircuit_totalCount (n : ℕ) :
    (polyMulBitCircuit n).totalCount = (fastSMACircuit (Nat.clog 2 n)).totalCount := by
  dsimp only [polyMulBitCircuit]
  rw [ArithCircuit.totalCount_mapOutput, ArithCircuit.totalCount_compose,
    padPairCircuit_totalCount, zero_add]

/-- Coefficient-wise correctness of `polyMulBitCircuit n` for every $n \in \mathbb{N}$. -/
theorem polyMulBitCircuit_eval (n : ℕ) (f g : Fin n → ZMod 2) (k : Fin (2 * n)) :
    (polyMulBitCircuit n).eval (Sum.elim f g) k = (polyOfVec f * polyOfVec g).coeff k.val := by
  have hnm : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
  dsimp only [polyMulBitCircuit]
  rw [ArithCircuit.eval_mapOutput, Function.comp_apply, ArithCircuit.eval_compose,
    padPairCircuit_eval, fastSMACircuit_eval, polyOfVec_padVec hnm, polyOfVec_padVec hnm]
  rfl

/-- Polynomial correctness of `polyMulBitCircuit n`: computes the exact product
`polyOfVec f * polyOfVec g` over $\mathbb{F}_2[X]$ for every $n \in \mathbb{N}$. -/
theorem polyMulBitCircuit_eval_poly (n : ℕ) (f g : Fin n → ZMod 2) :
    polyOfVec ((polyMulBitCircuit n).eval (Sum.elim f g)) = polyOfVec f * polyOfVec g := by
  ext k
  rw [coeff_polyOfVec]
  split_ifs with hk
  · exact polyMulBitCircuit_eval n f g ⟨k, hk⟩
  · exact (coeff_polyOfVec_mul_ge f g (Nat.not_lt.mp hk)).symm

/-- Theorem 1.1 (explicit base-$2$ logarithmic bound): for every $n \ge 4$,
`polyMulBitCircuit n` uses at most $1329472 \cdot n \log_2 n (\log_2 \log_2 n)^2$ bit
operations. -/
theorem polyMulBitCircuit_totalCount_le_logb {n : ℕ} (hn : 4 ≤ n) :
    ((polyMulBitCircuit n).totalCount : ℝ) ≤
      1329472 * (n : ℝ) * Real.logb 2 (n : ℝ) *
        (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 := by
  let m := Nat.clog 2 n
  have hm2 : 2 ≤ m := by
    have h4 : 2 = Nat.clog 2 4 := by decide
    rw [h4]
    exact Nat.clog_mono_right 2 hn
  have hbase : ((polyMulBitCircuit n).totalCount : ℝ) ≤
      83092 * (2 ^ m : ℝ) * (m : ℝ) * (Real.logb 2 (m : ℝ)) ^ 2 := by
    rw [polyMulBitCircuit_totalCount]
    exact fastSMACircuit_totalCount_le_logb hm2
  have h2m : (2 ^ m : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast two_pow_clog_le_two_mul (by omega : 1 ≤ n)
  have hlog2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := two_le_logb_of_four_le hn
  have hm_le : (m : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
    have h := clog_two_le_logb_add_one (by omega : 2 ≤ n)
    linarith
  have hloglog1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) hlog2
  have hlogm : Real.logb 2 (m : ℝ) ≤ 2 * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    calc
      Real.logb 2 (m : ℝ) ≤ Real.logb 2 (2 * Real.logb 2 (n : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) hm_pos hm_le
      _ = 1 + Real.logb 2 (Real.logb 2 (n : ℝ)) := by
        rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
      _ ≤ 2 * Real.logb 2 (Real.logb 2 (n : ℝ)) := by linarith
  have hlogm_nn : (0 : ℝ) ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m))
  have hlogm_sq : (Real.logb 2 (m : ℝ)) ^ 2 ≤ 4 * (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 := by
    nlinarith
  calc
    ((polyMulBitCircuit n).totalCount : ℝ)
      ≤ 83092 * (2 ^ m : ℝ) * (m : ℝ) * (Real.logb 2 (m : ℝ)) ^ 2 := hbase
    _ ≤ 83092 * (2 * (n : ℝ)) * (2 * Real.logb 2 (n : ℝ)) *
          (4 * (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2) := by
      refine mul_le_mul ?_ hlogm_sq (by positivity) (by positivity)
      refine mul_le_mul ?_ hm_le (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left h2m (by norm_num)
    _ = 1329472 * (n : ℝ) * Real.logb 2 (n : ℝ) *
          (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 := by ring

/-- Theorem 1.1 (asymptotic form for `polyMulBitCircuit`): the bit-operation count of
`polyMulBitCircuit n` is $O(n \log n (\log \log n)^2)$ as $n \to \infty$. -/
theorem polyMulBitCircuit_totalCount_isBigO :
    (fun n : ℕ ↦ ((polyMulBitCircuit n).totalCount : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hll16_pos : (0 : ℝ) < Real.log (Real.log (16 : ℝ)) := Real.log_pos one_lt_log_sixteen
  let c2 : ℝ := (1 + |Real.log (Real.log 2)| / Real.log (Real.log (16 : ℝ))) / Real.log 2
  have hc2_pos : (0 : ℝ) < c2 := by positivity
  refine IsBigO.of_bound (1329472 / Real.log 2 * c2 ^ 2) ?_
  filter_upwards [eventually_ge_atTop 16] with n hn
  have hbase := polyMulBitCircuit_totalCount_le_logb (by omega : 4 ≤ n)
  have hlogn_ge : Real.log (16 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogn_gt1 : (1 : ℝ) < Real.log (n : ℝ) := lt_of_lt_of_le one_lt_log_sixteen hlogn_ge
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hlln_ge : Real.log (Real.log (16 : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (by linarith [one_lt_log_sixteen]) hlogn_ge
  have hlln_pos : (0 : ℝ) < Real.log (Real.log (n : ℝ)) := lt_of_lt_of_le hll16_pos hlln_ge
  have hlogb_logb : Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ c2 * Real.log (Real.log (n : ℝ)) := by
    have hrew : Real.logb 2 (Real.logb 2 (n : ℝ)) =
        (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2)) / Real.log 2 := by
      rw [Real.logb, Real.logb, Real.log_div (ne_of_gt hlogn_pos) (ne_of_gt hlog2_pos)]
    rw [hrew]
    have hneg_le : -Real.log (Real.log 2) ≤
        (|Real.log (Real.log 2)| / Real.log (Real.log (16 : ℝ))) * Real.log (Real.log (n : ℝ)) := by
      calc
        -Real.log (Real.log 2) ≤ |Real.log (Real.log 2)| := neg_le_abs _
        _ = (|Real.log (Real.log 2)| / Real.log (Real.log (16 : ℝ))) *
              Real.log (Real.log (16 : ℝ)) := by
          field_simp [ne_of_gt hll16_pos]
        _ ≤ (|Real.log (Real.log 2)| / Real.log (Real.log (16 : ℝ))) *
              Real.log (Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlln_ge (by positivity)
    have hnum : Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2) ≤
        (1 + |Real.log (Real.log 2)| / Real.log (Real.log (16 : ℝ))) *
          Real.log (Real.log (n : ℝ)) := by linarith
    calc
      (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2)) / Real.log 2
        ≤ ((1 + |Real.log (Real.log 2)| / Real.log (Real.log (16 : ℝ))) *
            Real.log (Real.log (n : ℝ))) / Real.log 2 :=
          div_le_div_of_nonneg_right hnum (le_of_lt hlog2_pos)
      _ = c2 * Real.log (Real.log (n : ℝ)) := by dsimp only [c2]; ring
  have hlogb_logb_nn : (0 : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) :=
    Real.logb_nonneg (by norm_num) (le_trans (by norm_num : (1 : ℝ) ≤ 2)
      (two_le_logb_of_four_le (by omega : 4 ≤ n)))
  have hlogb_logb_sq : (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 ≤
      c2 ^ 2 * (Real.log (Real.log (n : ℝ))) ^ 2 := by
    have hmul : Real.logb 2 (Real.logb 2 (n : ℝ)) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
        (c2 * Real.log (Real.log (n : ℝ))) * (c2 * Real.log (Real.log (n : ℝ))) :=
      mul_le_mul hlogb_logb hlogb_logb hlogb_logb_nn (by positivity)
    nlinarith
  have hbound : ((polyMulBitCircuit n).totalCount : ℝ) ≤
      (1329472 / Real.log 2 * c2 ^ 2) *
        ((n : ℝ) * Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) := by
    calc
      ((polyMulBitCircuit n).totalCount : ℝ)
        ≤ 1329472 * (n : ℝ) * Real.logb 2 (n : ℝ) *
            (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2 := hbase
      _ ≤ 1329472 * (n : ℝ) * (Real.log (n : ℝ) / Real.log 2) *
            (c2 ^ 2 * (Real.log (Real.log (n : ℝ))) ^ 2) := by
        rw [Real.logb]
        exact mul_le_mul_of_nonneg_left hlogb_logb_sq (by positivity)
      _ = (1329472 / Real.log 2 * c2 ^ 2) *
            ((n : ℝ) * Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) := by ring
  have hrhs_nn : (0 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 := by
    positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  exact hbound

/-- Theorem 1.1 (`main`, headline statement): there exists a family of binary arithmetic
circuits multiplying any two polynomials of degree $< n$ over $\mathrm{GF}(2)$ in
$O(n \log n (\log \log n)^2)$ elementary bit operations. -/
theorem exists_fast_gf2_polyMul_circuit :
    ∃ alg : (n : ℕ) → ArithCircuit (ZMod 2) (Fin n ⊕ Fin n) (Fin (2 * n)),
      (∀ (n : ℕ) (f g : Fin n → ZMod 2),
        polyOfVec ((alg n).eval (Sum.elim f g)) = polyOfVec f * polyOfVec g) ∧
      ((fun n : ℕ ↦ ((alg n).totalCount : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2)) :=
  ⟨polyMulBitCircuit, polyMulBitCircuit_eval_poly, polyMulBitCircuit_totalCount_isBigO⟩

/-- Non-vacuity witness: evaluating `polyMulBitCircuit 2` on $(1 + X, 1 + X)$ over
$\mathrm{GF}(2)$ yields $1 + X^2$. -/
theorem polyMulBitCircuit_example_two :
    polyOfVec ((polyMulBitCircuit 2).eval (Sum.elim (fun _ : Fin 2 ↦ (1 : ZMod 2))
      (fun _ : Fin 2 ↦ (1 : ZMod 2)))) = 1 + Polynomial.X ^ 2 := by
  rw [polyMulBitCircuit_eval_poly]
  have h1 : polyOfVec (fun _ : Fin 2 ↦ (1 : ZMod 2)) = 1 + Polynomial.X := by
    rw [polyOfVec_def, Fin.sum_univ_two]
    simp
  rw [h1]
  have h2 : (1 + Polynomial.X : Polynomial (ZMod 2)) * (1 + Polynomial.X) =
      1 + (2 : Polynomial (ZMod 2)) * Polynomial.X + Polynomial.X ^ 2 := by ring
  rw [h2]
  have hchar : (2 : Polynomial (ZMod 2)) = 0 := by
    calc
      (2 : Polynomial (ZMod 2)) = Polynomial.C (1 + 1 : ZMod 2) := by rw [map_add, map_one]; ring
      _ = 0 := by simp [show (1 + 1 : ZMod 2) = 0 by decide]
  rw [hchar, zero_mul, add_zero]

end Papers.arxiv_2505_03101

end
