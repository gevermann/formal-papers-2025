module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Wouter
   Rozendaal, Nicolas Saussay, Gilles Zémor, "Upper Bounds on the Minimum Distance of Structured
   LDPC Codes", arXiv:2501.19125, https://arxiv.org/abs/2501.19125. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François Arnault, Philippe Gaborit, Wouter Rozendaal, Nicolas Saussay, and Gilles Zémor,
"Upper Bounds on the Minimum Distance of Structured LDPC Codes", arXiv:2501.19125 (v1),
https://arxiv.org/abs/2501.19125. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2501_19125/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2501_19125.Basic
public import Papers.arxiv_2501_19125.CodewordBound

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Asymptotic Minimum-Distance Upper Bound for Structured LDPC Codes

This module completes the proof of the main theorem of
`arXiv:2501.19125v1`: for any fixed column weight $r \ge 3$ and any $\epsilon > 0$, the minimum
Hamming distance $d_{\min}$ of every binary $(n, m, r)$-structured LDPC code satisfies
$d_{\min} = O(n^{\frac{r-2}{r-1} + \epsilon})$ as $n \to \infty$.

## Main declarations

* `shellWeight`: the reduced multiset weight $c = k(r - 2) + r$.
* `optimalTolerance`: the explicit tolerance choice
  $t = \max(2k + 1, \lceil (r(k + 1)!(m + c)^c / m)^{1/(k + c)} \rceil)$ satisfying
  `\eqref{eq:packing condition 3}` and $t > 2k$.
* `exponent_eq_add_eps`: exact exponent decomposition
  $\frac{c - 1}{k + c} = \frac{r - 2}{r - 1} + \frac{1}{(r - 1)(k(r - 1) + r)}$.
* `thm_classical_upper_bound_explicit_k`: uniform bound
  $d_{\min} \le C_{r, k} \, n^{\frac{r-2}{r-1} + \frac{1}{(r-1)(k(r-1)+r)}}$ for all $n \ge 1$ and
  all $(n, m, r)$-structured LDPC codes.
* `thm_classical_upper_bound`: Theorem 1 for arbitrary
  $\epsilon > 0$.
* `maxStructuredLDPCDist` and `thm_classical_upper_bound_isBigO`: canonical `Asymptotics.IsBigO`
  formulation $d_{\min}(n, r) = O(n^{\frac{r-2}{r-1} + \epsilon})$ as $n \to \infty$.

## Source correspondence

* `main.tex` (`arXiv:2501.19125v1`):
  * Tolerance choice (`main.tex:168`): `optimalTolerance`, `optimalTolerance_packing`,
    `optimalTolerance_le`.
  * Exponent identity (`main.tex:169`): `exponent_eq_add_eps`.
  * `\label{thm:classical upper bound}` (`main.tex:81-84`, `157-170`):
    `thm_classical_upper_bound_explicit_k`, `thm_classical_upper_bound`,
    `thm_classical_upper_bound_isBigO`.

## Formalization Notes

None in this module. The case $m < r(t + k)$ (where $m$ is bounded by a function of $r$ and $k$
alone) is discharged uniformly via the parity-check Singleton bound `hammingMinDist_checkedBy_le`
($d_{\min} \le m + 1$).
-/

@[expose] public section

open Asymptotics Filter Finset Matrix Set
open TauCeti (LinearCode)

namespace Papers.arxiv_2501_19125

/-! ### Tolerance choice and polynomial upper bound -/

/-- The reduced weight parameter $c = k(r - 2) + r$. -/
def shellWeight (r k : ℕ) : ℕ :=
  k * (r - 2) + r

/-- Defining equation for `shellWeight`. -/
theorem shellWeight_def (r k : ℕ) : shellWeight r k = k * (r - 2) + r :=
  rfl

/-- Explicit tolerance parameter $t = \max(2k + 1, \lceil (r(k + 1)!(m + c)^c / m)^{1/(k + c)}
\rceil)$ for $c = k(r - 2) + r$. -/
noncomputable def optimalTolerance (r k m : ℕ) : ℕ :=
  max (2 * k + 1)
    ⌈(((r * Nat.factorial (k + 1) : ℝ) *
        ((m + shellWeight r k : ℝ) ^ shellWeight r k)) / (m : ℝ)) ^
      ((1 : ℝ) / ((k + shellWeight r k : ℕ) : ℝ))⌉₊

/-- Defining equation for `optimalTolerance`. -/
theorem optimalTolerance_def (r k m : ℕ) :
    optimalTolerance r k m =
      max (2 * k + 1)
        ⌈(((r * Nat.factorial (k + 1) : ℝ) *
            ((m + shellWeight r k : ℝ) ^ shellWeight r k)) / (m : ℝ)) ^
          ((1 : ℝ) / ((k + shellWeight r k : ℕ) : ℝ))⌉₊ :=
  rfl

theorem two_mul_k_lt_optimalTolerance (r k m : ℕ) :
    2 * k < optimalTolerance r k m :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * k)) (le_max_left _ _)

/-- `optimalTolerance r k m` satisfies the finite-length packing inequality
`\eqref{eq:packing condition 3}` whenever $r \ge 3$ and $m \ge 1$. -/
theorem optimalTolerance_packing {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) (k : ℕ) :
    r * Nat.factorial (k + 1) * (m + shellWeight r k) ^ shellWeight r k ≤
      m * (optimalTolerance r k m) ^ (k + shellWeight r k) := by
  let c := shellWeight r k
  have hc_pos : 1 ≤ c := by dsimp [c, shellWeight]; omega
  have hkc_pos : 0 < k + c := by omega
  have hkc_ne : ((k + c : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let X : ℝ := ((r * Nat.factorial (k + 1) : ℝ) * ((m + c : ℝ) ^ c)) / (m : ℝ)
  have hX_nonneg : 0 ≤ X := by positivity
  have hceil : X ^ ((1 : ℝ) / ((k + c : ℕ) : ℝ)) ≤ (optimalTolerance r k m : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    dsimp [optimalTolerance, X, c]
    exact_mod_cast le_max_right (2 * k + 1) _
  have hpow : (X ^ ((1 : ℝ) / ((k + c : ℕ) : ℝ))) ^ (k + c) ≤
      (optimalTolerance r k m : ℝ) ^ (k + c) :=
    pow_le_pow_left₀ (Real.rpow_nonneg hX_nonneg _) hceil (k + c)
  have hcancel : (X ^ ((1 : ℝ) / ((k + c : ℕ) : ℝ))) ^ (k + c) = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_nonneg, one_div_mul_cancel hkc_ne,
      Real.rpow_one]
  rw [hcancel, div_le_iff₀ hm_pos] at hpow
  have hnat : (r * Nat.factorial (k + 1) * (m + c) ^ c : ℝ) ≤
      (m * (optimalTolerance r k m) ^ (k + c) : ℝ) := by
    simpa [X, mul_comm, mul_left_comm, mul_assoc] using hpow
  exact_mod_cast hnat

/-- Leading constant $C_t(r, k)$ bounding `optimalTolerance r k m / m ^ ((c - 1) / (k + c))`. -/
noncomputable def toleranceLeadConst (r k : ℕ) : ℝ :=
  max ((2 * k + 1 : ℕ) : ℝ)
    ((((r * Nat.factorial (k + 1) : ℝ) *
        ((shellWeight r k + 1 : ℝ) ^ shellWeight r k)) ^
      ((1 : ℝ) / ((k + shellWeight r k : ℕ) : ℝ))) + 1)

private lemma toleranceLeadConst_pos (r k : ℕ) : 0 < toleranceLeadConst r k := by
  dsimp [toleranceLeadConst]
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- Polynomial upper bound $t \le C_t(r, k) \, m^{\frac{c - 1}{k + c}}$ for $r \ge 3$ and $m \ge 1$.
-/
theorem optimalTolerance_le {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) (k : ℕ) :
    (optimalTolerance r k m : ℝ) ≤
      toleranceLeadConst r k *
        (m : ℝ) ^ (((shellWeight r k - 1 : ℕ) : ℝ) / ((k + shellWeight r k : ℕ) : ℝ)) := by
  let c := shellWeight r k
  have hc_ge3 : 3 ≤ c := by dsimp [c, shellWeight]; omega
  have hkc_pos : 0 < k + c := by omega
  have hkc_nonneg : (0 : ℝ) ≤ (1 : ℝ) / ((k + c : ℕ) : ℝ) := by positivity
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hexp_nonneg : (0 : ℝ) ≤ ((c - 1 : ℕ) : ℝ) / ((k + c : ℕ) : ℝ) := by positivity
  have hmpow_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (((c - 1 : ℕ) : ℝ) / ((k + c : ℕ) : ℝ)) :=
    Real.one_le_rpow hm_ge1 hexp_nonneg
  let A : ℝ := (r * Nat.factorial (k + 1) : ℝ) * ((c + 1 : ℝ) ^ c)
  have hA_ge1 : 1 ≤ A := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hf1 : (1 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k + 1)
    have hc1 : (1 : ℝ) ≤ (c + 1 : ℝ) ^ c := one_le_pow₀ (by linarith)
    dsimp [A]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hr1 hf1) hc1
  have hmc_le : (m + c : ℝ) ≤ (c + 1 : ℝ) * (m : ℝ) := by
    have hc_nonneg : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    nlinarith
  have hmc_pow : (m + c : ℝ) ^ c ≤ ((c + 1 : ℝ) ^ c) * ((m : ℝ) ^ c) := by
    calc
      (m + c : ℝ) ^ c ≤ ((c + 1 : ℝ) * (m : ℝ)) ^ c := pow_le_pow_left₀ (by positivity) hmc_le c
      _ = ((c + 1 : ℝ) ^ c) * ((m : ℝ) ^ c) := mul_pow _ _ c
  have hX_le :
      (((r * Nat.factorial (k + 1) : ℝ) * ((m + c : ℝ) ^ c)) / (m : ℝ)) ≤
        A * ((m : ℝ) ^ (c - 1)) := by
    rw [div_le_iff₀ hm_pos]
    have hmpow_split : (m : ℝ) ^ c = (m : ℝ) ^ (c - 1) * (m : ℝ) := by
      conv_lhs => rw [show c = (c - 1) + 1 by omega, pow_succ]
    calc
      (r * Nat.factorial (k + 1) : ℝ) * ((m + c : ℝ) ^ c)
          ≤ (r * Nat.factorial (k + 1) : ℝ) * (((c + 1 : ℝ) ^ c) * ((m : ℝ) ^ c)) := by gcongr
      _ = A * ((m : ℝ) ^ (c - 1) * (m : ℝ)) := by dsimp [A]; rw [hmpow_split]; ring
      _ = (A * ((m : ℝ) ^ (c - 1))) * (m : ℝ) := by ring
  let Y : ℝ :=
    (((r * Nat.factorial (k + 1) : ℝ) * ((m + c : ℝ) ^ c)) / (m : ℝ)) ^
      ((1 : ℝ) / ((k + c : ℕ) : ℝ))
  have hY_le : Y ≤ (A ^ ((1 : ℝ) / ((k + c : ℕ) : ℝ))) *
      ((m : ℝ) ^ (((c - 1 : ℕ) : ℝ) / ((k + c : ℕ) : ℝ))) := by
    calc
      Y ≤ (A * ((m : ℝ) ^ (c - 1))) ^ ((1 : ℝ) / ((k + c : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hX_le hkc_nonneg
      _ = (A ^ ((1 : ℝ) / ((k + c : ℕ) : ℝ))) *
          (((m : ℝ) ^ (c - 1)) ^ ((1 : ℝ) / ((k + c : ℕ) : ℝ))) :=
        Real.mul_rpow (by positivity) (by positivity)
      _ = (A ^ ((1 : ℝ) / ((k + c : ℕ) : ℝ))) *
          ((m : ℝ) ^ (((c - 1 : ℕ) : ℝ) / ((k + c : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast (m : ℝ) (c - 1), ← Real.rpow_mul (by positivity),
          mul_one_div]
  have hceil_le : (⌈Y⌉₊ : ℝ) ≤
      (A ^ ((1 : ℝ) / ((k + c : ℕ) : ℝ)) + 1) *
        ((m : ℝ) ^ (((c - 1 : ℕ) : ℝ) / ((k + c : ℕ) : ℝ))) := by
    have hcl : (⌈Y⌉₊ : ℝ) ≤ Y + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    calc
      (⌈Y⌉₊ : ℝ) ≤ Y + 1 := hcl
      _ ≤ (A ^ ((1 : ℝ) / ((k + c : ℕ) : ℝ))) *
            ((m : ℝ) ^ (((c - 1 : ℕ) : ℝ) / ((k + c : ℕ) : ℝ))) +
          1 * ((m : ℝ) ^ (((c - 1 : ℕ) : ℝ) / ((k + c : ℕ) : ℝ))) := by linarith
      _ = (A ^ ((1 : ℝ) / ((k + c : ℕ) : ℝ)) + 1) *
            ((m : ℝ) ^ (((c - 1 : ℕ) : ℝ) / ((k + c : ℕ) : ℝ))) := by ring
  have h2k_le : ((2 * k + 1 : ℕ) : ℝ) ≤
      ((2 * k + 1 : ℕ) : ℝ) * ((m : ℝ) ^ (((c - 1 : ℕ) : ℝ) / ((k + c : ℕ) : ℝ))) := by
    nlinarith [show (0 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) by positivity]
  rw [optimalTolerance_def, Nat.cast_max]
  refine max_le ?_ ?_
  · exact h2k_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact hceil_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-! ### Exact exponent identity and main theorem -/

/-- Exact exponent decomposition from `arXiv:2501.19125v1` (`main.tex:169`):
for $r \ge 3$ and $c = k(r - 2) + r$,
$\frac{c - 1}{k + c} = \frac{r - 2}{r - 1} + \frac{1}{(r - 1)(k(r - 1) + r)}$. -/
theorem exponent_eq_add_eps {r : ℕ} (hr : 3 ≤ r) (k : ℕ) :
    ((shellWeight r k - 1 : ℕ) : ℝ) / ((k + shellWeight r k : ℕ) : ℝ) =
      ((r : ℝ) - 2) / ((r : ℝ) - 1) +
        1 / (((r : ℝ) - 1) * ((k : ℝ) * ((r : ℝ) - 1) + (r : ℝ))) := by
  have hc_ge1 : 1 ≤ shellWeight r k := by dsimp [shellWeight]; omega
  rw [Nat.cast_sub hc_ge1, Nat.cast_add]
  have hc_cast : (shellWeight r k : ℝ) = (k : ℝ) * ((r : ℝ) - 2) + (r : ℝ) := by
    dsimp [shellWeight]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ r)]
    push_cast
    ring
  rw [hc_cast]
  have hr1 : (r : ℝ) - 1 ≠ 0 := by
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hden : (k : ℝ) * ((r : ℝ) - 1) + (r : ℝ) ≠ 0 := by
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hkc_eq : (k : ℝ) + ((k : ℝ) * ((r : ℝ) - 2) + (r : ℝ)) =
      (k : ℝ) * ((r : ℝ) - 1) + (r : ℝ) := by ring
  rw [hkc_eq]
  field_simp [hr1, hden]
  ring

/-- For fixed $r \ge 3$ and $\epsilon > 0$, there exists $k \in \mathbb{N}$ such that
$\frac{1}{(r - 1)(k(r - 1) + r)} \le \epsilon$. -/
theorem exists_k_eps_le {r : ℕ} (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 1 / (((r : ℝ) - 1) * ((k : ℝ) * ((r : ℝ) - 1) + (r : ℝ))) ≤ ε := by
  have hr1_ge2 : (2 : ℝ) ≤ (r : ℝ) - 1 := by
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  let k : ℕ := ⌈1 / (((r : ℝ) - 1) * ε)⌉₊
  refine ⟨k, ?_⟩
  have hk_ge : 1 / (((r : ℝ) - 1) * ε) ≤ (k : ℝ) := Nat.le_ceil _
  have hprod : 1 / ε ≤ ((r : ℝ) - 1) * (k : ℝ) := by
    rw [div_le_iff₀ hε]
    rw [div_le_iff₀ (by positivity)] at hk_ge
    nlinarith
  have hden_ge : 1 / ε ≤ ((r : ℝ) - 1) * ((k : ℝ) * ((r : ℝ) - 1) + (r : ℝ)) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by
      have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk_le : (k : ℝ) ≤ (k : ℝ) * ((r : ℝ) - 1) + (r : ℝ) := by nlinarith
    exact hprod.trans (mul_le_mul_of_nonneg_left hk_le (by linarith))
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hε] at hden_ge
  linarith

private noncomputable def explicitKConst (r k : ℕ) : ℝ :=
  let c := shellWeight r k
  let Ct := toleranceLeadConst r k
  let C1 := (2 * (k + 1) : ℝ) + Ct * ((k + 1) * r : ℝ)
  let C2 := (((r : ℝ) * (Ct + (k : ℝ))) ^
    (((k + c : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) + 1
  max C1 C2

private lemma explicitKConst_pos (r k : ℕ) : 0 < explicitKConst r k := by
  dsimp [explicitKConst]
  have hCt := toleranceLeadConst_pos r k
  have hC1 : 0 < (2 * (k + 1) : ℝ) + toleranceLeadConst r k * ((k + 1) * r : ℝ) := by positivity
  exact lt_of_lt_of_le hC1 (le_max_left _ _)

/-- **Theorem 1, explicit-$k$ form**:
for any $r \ge 3$ and $k \in \mathbb{N}$, there exists $C > 0$ (depending only on $r$ and $k$) such
that for every $n \ge 1$, every $m$, and every binary $(n, m, r)$-structured LDPC code
$C_{\mathrm{code}}$,
$d_{\min}(C_{\mathrm{code}}) \le C \, n^{\frac{r-2}{r-1} + \frac{1}{(r-1)(k(r-1)+r)}}$. -/
theorem thm_classical_upper_bound_explicit_k {r : ℕ} (hr : 3 ≤ r) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (C_code : LinearCode (ZMod 2) (Fin n)),
      IsStructuredLDPCCode n m r C_code →
        (Set.hammingMinDist (C_code : Set (Fin n → ZMod 2)) : ℝ) ≤
          C * (n : ℝ) ^ (((r : ℝ) - 2) / ((r : ℝ) - 1) +
            1 / (((r : ℝ) - 1) * ((k : ℝ) * ((r : ℝ) - 1) + (r : ℝ)))) := by
  refine ⟨explicitKConst r k, explicitKConst_pos r k, ?_⟩
  intro n m C_code hC
  rw [← exponent_eq_add_eps hr k]
  rcases hC with ⟨hm, M, hM, rfl⟩
  obtain ⟨hr_ge, hrm, _, _⟩ := hM.existence_bounds
  have hm_pos_nat : 1 ≤ m := by omega
  let c := shellWeight r k
  let t := optimalTolerance r k m
  let Ct := toleranceLeadConst r k
  let α : ℝ := ((c - 1 : ℕ) : ℝ) / ((k + c : ℕ) : ℝ)
  have hc_ge3 : 3 ≤ c := by dsimp [c, shellWeight]; omega
  have hα_nonneg : 0 ≤ α := by dsimp [α]; positivity
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos_nat
  have hmn_real : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
  have hm_pow_le_n : (m : ℝ) ^ α ≤ (n : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) hmn_real hα_nonneg
  have hn_pow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ α :=
    Real.one_le_rpow (le_trans hm_ge1 hmn_real) hα_nonneg
  have hm_pow_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ α :=
    Real.one_le_rpow hm_ge1 hα_nonneg
  have ht_le : (t : ℝ) ≤ Ct * (m : ℝ) ^ α := optimalTolerance_le hr hm_pos_nat k
  by_cases htm : r * (t + k) ≤ m
  · have hdist := hammingMinDist_le_of_packing hm hM (two_mul_k_lt_optimalTolerance r k m) htm
      (optimalTolerance_packing hr hm_pos_nat k)
    have hdist_r : (Set.hammingMinDist (structuredLDPCCode hm M : Set (Fin n → ZMod 2)) : ℝ) ≤
        ((2 * (k + 1) + t * (k + 1) * r : ℕ) : ℝ) := by exact_mod_cast hdist
    have hC1_le : ((2 * (k + 1) + t * (k + 1) * r : ℕ) : ℝ) ≤
        ((2 * (k + 1) : ℝ) + Ct * ((k + 1) * r : ℝ)) * (n : ℝ) ^ α := by
      have hcast : ((2 * (k + 1) + t * (k + 1) * r : ℕ) : ℝ) =
          (2 * (k + 1) : ℝ) + (t : ℝ) * ((k + 1) * r : ℝ) := by
        push_cast; ring
      rw [hcast]
      have hkr_nonneg : (0 : ℝ) ≤ ((k + 1) * r : ℝ) := by positivity
      have ht_term : (t : ℝ) * ((k + 1) * r : ℝ) ≤
          (Ct * ((k + 1) * r : ℝ)) * (n : ℝ) ^ α := by
        calc
          (t : ℝ) * ((k + 1) * r : ℝ) ≤ (Ct * (m : ℝ) ^ α) * ((k + 1) * r : ℝ) :=
            mul_le_mul_of_nonneg_right ht_le hkr_nonneg
          _ = (Ct * ((k + 1) * r : ℝ)) * (m : ℝ) ^ α := by ring
          _ ≤ (Ct * ((k + 1) * r : ℝ)) * (n : ℝ) ^ α :=
            mul_le_mul_of_nonneg_left hm_pow_le_n (by
              have := toleranceLeadConst_pos r k; positivity)
      nlinarith [show (0 : ℝ) ≤ (2 * (k + 1) : ℝ) by positivity]
    exact hdist_r.trans (hC1_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)))
  · have hm_lt : m < r * (t + k) := Nat.lt_of_not_ge htm
    have hm_lt_r : (m : ℝ) < (r : ℝ) * ((t : ℝ) + (k : ℝ)) := by exact_mod_cast hm_lt
    have hk_le : (k : ℝ) ≤ (k : ℝ) * (m : ℝ) ^ α := by
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    have hm_bound1 : (m : ℝ) ≤ ((r : ℝ) * (Ct + (k : ℝ))) * (m : ℝ) ^ α := by
      have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have htk_le : (t : ℝ) + (k : ℝ) ≤ (Ct + (k : ℝ)) * (m : ℝ) ^ α := by linarith
      calc
        (m : ℝ) ≤ (r : ℝ) * ((t : ℝ) + (k : ℝ)) := hm_lt_r.le
        _ ≤ (r : ℝ) * ((Ct + (k : ℝ)) * (m : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left htk_le hr_nonneg
        _ = ((r : ℝ) * (Ct + (k : ℝ))) * (m : ℝ) ^ α := by ring
    let β : ℝ := ((k + 1 : ℕ) : ℝ) / ((k + c : ℕ) : ℝ)
    have hkc_pos : (0 : ℝ) < ((k + c : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hαβ : α + β = 1 := by
      dsimp [α, β]
      rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_add, Nat.cast_add]
      push_cast
      field_simp [hkc_pos.ne']
      ring
    have hm_split : (m : ℝ) ^ β * (m : ℝ) ^ α = (m : ℝ) := by
      rw [← Real.rpow_add (by positivity), add_comm β α, hαβ, Real.rpow_one]
    have hmβ_le : (m : ℝ) ^ β ≤ (r : ℝ) * (Ct + (k : ℝ)) := by
      have hmpow_pos : 0 < (m : ℝ) ^ α := Real.rpow_pos_of_pos (by positivity) α
      conv_lhs at hm_bound1 => rw [← hm_split]
      exact le_of_mul_le_mul_right hm_bound1 hmpow_pos
    let γ : ℝ := ((k + c : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)
    have hγ_nonneg : 0 ≤ γ := by dsimp [γ]; positivity
    have hβγ : β * γ = 1 := by
      dsimp [β, γ]
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk1_ne, hkc_pos.ne']
    have hm_le_const : (m : ℝ) ≤ ((r : ℝ) * (Ct + (k : ℝ))) ^ γ := by
      calc
        (m : ℝ) = ((m : ℝ) ^ β) ^ γ := by
          rw [← Real.rpow_mul (by positivity), hβγ, Real.rpow_one]
        _ ≤ ((r : ℝ) * (Ct + (k : ℝ))) ^ γ :=
          Real.rpow_le_rpow (by positivity) hmβ_le hγ_nonneg
    have hdist_sing : (Set.hammingMinDist (structuredLDPCCode hm M : Set (Fin n → ZMod 2)) : ℝ) ≤
        (m : ℝ) + 1 := by
      have hnat := hammingMinDist_checkedBy_le (parityCheckMatrix hm M)
      exact_mod_cast hnat
    have hC2_le : (m : ℝ) + 1 ≤ (((r : ℝ) * (Ct + (k : ℝ))) ^ γ + 1) * (n : ℝ) ^ α := by
      have hCt_nonneg : 0 ≤ Ct := (toleranceLeadConst_pos r k).le
      have hpos_c : 0 ≤ ((r : ℝ) * (Ct + (k : ℝ))) ^ γ + 1 :=
        add_nonneg (Real.rpow_nonneg (by positivity) γ) zero_le_one
      nlinarith
    exact hdist_sing.trans (hC2_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)))

/-- **Theorem 1**:
for a fixed column weight parameter $r \ge 3$ and any fixed $\epsilon > 0$, there exists a constant
$C > 0$ such that for all blocklengths $n$, all $m$, and every binary $(n, m, r)$-structured LDPC
code $C_{\mathrm{code}}$,
$d_{\min}(C_{\mathrm{code}}) \le C \, n^{\frac{r-2}{r-1} + \epsilon}$. -/
theorem thm_classical_upper_bound {r : ℕ} (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (C_code : LinearCode (ZMod 2) (Fin n)),
      IsStructuredLDPCCode n m r C_code →
        (Set.hammingMinDist (C_code : Set (Fin n → ZMod 2)) : ℝ) ≤
          C * (n : ℝ) ^ (((r : ℝ) - 2) / ((r : ℝ) - 1) + ε) := by
  obtain ⟨k, hk⟩ := exists_k_eps_le hr hε
  obtain ⟨C, hC_pos, hbound⟩ := thm_classical_upper_bound_explicit_k hr k
  refine ⟨C, hC_pos, fun n m C_code hC ↦ ?_⟩
  obtain ⟨_, _, hmn, _⟩ := hC.parameter_bounds
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hexp :
      ((r : ℝ) - 2) / ((r : ℝ) - 1) +
        1 / (((r : ℝ) - 1) * ((k : ℝ) * ((r : ℝ) - 1) + (r : ℝ))) ≤
      ((r : ℝ) - 2) / ((r : ℝ) - 1) + ε := by linarith
  calc
    (Set.hammingMinDist (C_code : Set (Fin n → ZMod 2)) : ℝ)
        ≤ C * (n : ℝ) ^ (((r : ℝ) - 2) / ((r : ℝ) - 1) +
            1 / (((r : ℝ) - 1) * ((k : ℝ) * ((r : ℝ) - 1) + (r : ℝ)))) :=
      hbound n m C_code hC
    _ ≤ C * (n : ℝ) ^ (((r : ℝ) - 2) / ((r : ℝ) - 1) + ε) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hexp) hC_pos.le

/-- Worst-case minimum Hamming distance over all binary $(n, m, r)$-structured LDPC codes of
blocklength $n$ ($0$ if no such code exists at blocklength $n$). -/
noncomputable def maxStructuredLDPCDist (n r : ℕ) : ℕ :=
  sSup { d : ℕ | ∃ (m : ℕ) (C : LinearCode (ZMod 2) (Fin n)),
    IsStructuredLDPCCode n m r C ∧ Set.hammingMinDist (C : Set (Fin n → ZMod 2)) = d }

/-- Defining equation for `maxStructuredLDPCDist`. -/
theorem maxStructuredLDPCDist_def (n r : ℕ) :
    maxStructuredLDPCDist n r =
      sSup { d : ℕ | ∃ (m : ℕ) (C : LinearCode (ZMod 2) (Fin n)),
        IsStructuredLDPCCode n m r C ∧ Set.hammingMinDist (C : Set (Fin n → ZMod 2)) = d } :=
  rfl

private lemma bddAbove_structuredLDPCDistSet (n r : ℕ) :
    BddAbove { d : ℕ | ∃ (m : ℕ) (C : LinearCode (ZMod 2) (Fin n)),
      IsStructuredLDPCCode n m r C ∧ Set.hammingMinDist (C : Set (Fin n → ZMod 2)) = d } := by
  refine ⟨n + 1, ?_⟩
  rintro d ⟨m, C, ⟨hm, M, _, rfl⟩, rfl⟩
  exact (hammingMinDist_checkedBy_le (parityCheckMatrix hm M)).trans (by omega)

/-- **Theorem 1, `Asymptotics.IsBigO` form**:
for any fixed column weight $r \ge 3$ and any $\epsilon > 0$,
$\max d_{\min}(n, r) = O(n^{\frac{r-2}{r-1} + \epsilon})$ as $n \to \infty$. -/
theorem thm_classical_upper_bound_isBigO {r : ℕ} (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ (maxStructuredLDPCDist n r : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (((r : ℝ) - 2) / ((r : ℝ) - 1) + ε) := by
  obtain ⟨C, hC_pos, hbound⟩ := thm_classical_upper_bound hr hε
  rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
  refine Filter.Eventually.of_forall fun _ ↦ ⟨C, fun n _ ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  let S := { d : ℕ | ∃ (m : ℕ) (C_code : LinearCode (ZMod 2) (Fin n)),
    IsStructuredLDPCCode n m r C_code ∧ Set.hammingMinDist (C_code : Set (Fin n → ZMod 2)) = d }
  by_cases hS : S.Nonempty
  · have hle_nat : maxStructuredLDPCDist n r ≤
        ⌊C * (n : ℝ) ^ (((r : ℝ) - 2) / ((r : ℝ) - 1) + ε)⌋₊ := by
      rw [maxStructuredLDPCDist_def]
      refine csSup_le hS ?_
      rintro d ⟨m, C_code, hC, rfl⟩
      exact Nat.le_floor (hbound n m C_code hC)
    have hle_real : (maxStructuredLDPCDist n r : ℝ) ≤
        (⌊C * (n : ℝ) ^ (((r : ℝ) - 2) / ((r : ℝ) - 1) + ε)⌋₊ : ℝ) := by exact_mod_cast hle_nat
    exact hle_real.trans (Nat.floor_le (by positivity))
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    have hzero : maxStructuredLDPCDist n r = 0 := by
      rw [maxStructuredLDPCDist_def]
      change sSup S = 0
      simp [hS]
    rw [hzero, Nat.cast_zero]
    positivity

end Papers.arxiv_2501_19125
