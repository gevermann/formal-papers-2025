module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Hays Whitlatch, "Counting
   Cholesky factorizations of the zero matrix over $\mathbb{F}_2$", arXiv:2512.12496,
   https://arxiv.org/abs/2512.12496. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Central
public import Papers.arxiv_2512_12496.EkhadZeilberger
public import Papers.arxiv_2512_12496.PressingAndLPN

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 3 Asymptotics, Near-Miss Bounds, and LPN Cholesky Bridges

This module formalizes Section 3 of *Counting Cholesky factorizations of the zero matrix over
$\mathbb{F}_2$* (`arXiv:2512.12496`) by Joshua Cooper and Hays Whitlatch, together with bridge
corollaries linking the Section 1–2 LPN/pressable-graph results (`PressingAndLPN.lean`) directly
to `choleskyRootFinset` and `choleskyZeroFinset` (`CholeskyRoots.lean`), in Lean with standard
axioms:
- Cross-module Cholesky root bridge corollaries for symmetric LPN matrices, pressable bicolored
  graphs, and the `3 × 3` rank-slice discrepancy witness.
- The asymptotic constants $\alpha$, $\beta$, and $\beta' = 2^{-1/4}\beta$, summability and
  positivity of the defining theta series, and rigorous verification of the near-miss inequality
  $7 \cdot 10^{-7} < |\beta' - \alpha| < 8 \cdot 10^{-7}$.
- Central binomial Stirling asymptotics, the local Gaussian approximation at fixed offset, and
  dominated convergence (Tannery's theorem) for the even and odd two-sided sums.
- Theorem 3 (`|\mathcal{B}_n| = (1 + o(1)) 2^{n^2/4 + n} n^{-3/2} c_n` with $c_n = \alpha$ for
  $n$ even and $c_n = \beta'$ for $n$ odd) for $\mathcal{B}_n$, $\mathcal{C}_n$, and
  $\mathcal{A}_n$, together with the vanishing-density remarks relative to all $2^{n^2}$ binary
  matrices and all $2^{n(n+1)/2}$ upper-triangular binary matrices.

## Main declarations

- `card_choleskyRootFinset_eq_choleskyZeroFinset_of_isLPNForm`,
  `card_choleskyRootFinset_bicoloredAdjMatrix_of_isPressableGraph`,
  `card_choleskyRootFinset_ne_choleskyZeroRankFinset_counterexample`: bridge corollaries between
  `PressingAndLPN` and `CholeskyRoots`.
- `evenThetaSummand`, `oddThetaSummand`, `alphaConst`, `betaConst`, `betaPrimeConst`,
  `summable_evenThetaSummand`, `summable_oddThetaSummand`, `betaPrimeConst_eq`, `alphaConst_pos`,
  `betaConst_pos`, `betaPrimeConst_pos`, `abs_betaPrimeConst_sub_alphaConst_bounds`: asymptotic
  constants, series convergence, positivity, and the near-miss inequality.
- `tendsto_centralBinom_mul_sqrt_div_four_pow`, `tendsto_choose_half_div_two_pow`,
  `tendsto_intChoose_div_choose_half`, `tendsto_intChoose_div_two_pow_local_gaussian`,
  `isEquivalent_intChoose_div_two_pow_local_gaussian`: Stirling central binomial limits and local
  Gaussian approximation.
- `tendsto_card_upperSqZeroFinset_even_normalized`, `tendsto_card_upperSqZeroFinset_even_div`,
  `tendsto_card_upperSqZeroFinset_odd_normalized`, `tendsto_card_upperSqZeroFinset_odd_div`:
  even and odd asymptotic formulas via Tannery's theorem.
- `asymptoticLeadTerm`, `tendsto_card_upperSqZeroFinset_div_asymptoticLeadTerm`,
  `isEquivalent_card_upperSqZeroFinset_asymptoticLeadTerm`,
  `isEquivalent_card_choleskyZeroFinset_asymptoticLeadTerm`,
  `isEquivalent_card_upperInvolutionFinset_asymptoticLeadTerm`,
  `theorem3_asymptotic_decomposition`: headline asymptotic equivalence and explicit $o(1)$
  decomposition.
- `card_upperTriFinset`, `tendsto_card_upperSqZeroFinset_div_two_pow_sq`,
  `tendsto_card_upperSqZeroFinset_div_card_upperTriFinset`: upper-triangular matrix count
  $2^{n(n+1)/2}$ and vanishing density results.

## Source correspondence

- `main.tex` (`arXiv:2512.12496`):
  - Section 1–2 bridges:
    `card_choleskyRootFinset_eq_choleskyZeroFinset_of_isLPNForm`,
    `card_choleskyRootFinset_bicoloredAdjMatrix_of_isPressableGraph`,
    `card_choleskyRootFinset_ne_choleskyZeroRankFinset_counterexample`.
  - Section 3, local central binomial approximation (`\label{eq1}`, line 394):
    `tendsto_intChoose_div_two_pow_local_gaussian`,
    `isEquivalent_intChoose_div_two_pow_local_gaussian`.
  - Section 3, even and odd cases (lines 410–412, 439–441):
    `tendsto_card_upperSqZeroFinset_even_normalized`, `tendsto_card_upperSqZeroFinset_even_div`,
    `tendsto_card_upperSqZeroFinset_odd_normalized`, `tendsto_card_upperSqZeroFinset_odd_div`.
  - Section 3, Theorem 3 (lines 445–463): `asymptoticLeadTerm`,
    `tendsto_card_upperSqZeroFinset_div_asymptoticLeadTerm`,
    `isEquivalent_card_upperSqZeroFinset_asymptoticLeadTerm`,
    `theorem3_asymptotic_decomposition`.
  - Section 3, density and near-miss inequality (line 464 & Footnote 2):
    `card_upperTriFinset`, `tendsto_card_upperSqZeroFinset_div_two_pow_sq`,
    `tendsto_card_upperSqZeroFinset_div_card_upperTriFinset`,
    `abs_betaPrimeConst_sub_alphaConst_bounds`.

## Formalization Notes

None in Section 3 (the rank-slice and symmetry errata for Corollary `\label{cor:factorization}`
are documented in `Papers/arxiv_2512_12496/PressingAndLPN.lean` and bridged here via
`card_choleskyRootFinset_ne_choleskyZeroRankFinset_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2512_12496

open Filter Topology
open scoped Asymptotics Matrix

section LPNCholeskyRootBridges

private lemma choleskyRootFinset_eq_univ_filter {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    [DecidablePred
      fun U : Matrix (Fin n) (Fin n) (ZMod 2) ↦ U.IsUpperTriangular ∧ Uᵀ * U = M] :
    choleskyRootFinset n M =
      Finset.univ.filter
        (fun U : Matrix (Fin n) (Fin n) (ZMod 2) ↦ U.IsUpperTriangular ∧ Uᵀ * U = M) := by
  ext U; simp

private lemma choleskyZeroRankFinset_eq_univ_filter (n r : ℕ)
    [DecidablePred
      fun U : Matrix (Fin n) (Fin n) (ZMod 2) ↦
        U.IsUpperTriangular ∧ U.rank = r ∧ Uᵀ * U = 0] :
    choleskyZeroRankFinset n r =
      Finset.univ.filter
        (fun U : Matrix (Fin n) (Fin n) (ZMod 2) ↦
          U.IsUpperTriangular ∧ U.rank = r ∧ Uᵀ * U = 0) := by
  ext U; simp

/-- Bridge from `PressingAndLPN.cholesky_card_eq_of_isLPNForm` to `choleskyRootFinset` and
`choleskyZeroFinset`: for any symmetric $n \times n$ matrix $A$ over $\mathbb{F}_2$ in LPN form of
rank $r$, $|\mathrm{choleskyRootFinset}\ n\ A| = |\mathcal{C}_{n - r}|$. -/
theorem card_choleskyRootFinset_eq_choleskyZeroFinset_of_isLPNForm {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hSymm : A.IsSymm) (hLPN : IsLPNForm A)
    (hr : A.rank = r) :
    (choleskyRootFinset n A).card = (choleskyZeroFinset (n - r)).card := by
  classical
  rw [choleskyZeroFinset_eq_choleskyRootFinset, choleskyRootFinset_eq_univ_filter,
    choleskyRootFinset_eq_univ_filter]
  exact cholesky_card_eq_of_isLPNForm hSymm hLPN hr

/-- Bridge for pressable bicolored graphs: if a bicolored graph $B$ on $\mathrm{Fin}\ n$ is
pressable and its augmented adjacency matrix $M$ has rank $r$, then
$|\mathrm{choleskyRootFinset}\ n\ M| = |\mathcal{C}_{n - r}|$. -/
theorem card_choleskyRootFinset_bicoloredAdjMatrix_of_isPressableGraph {n r : ℕ}
    {B : BicoloredGraph (Fin n)} (hpress : BicoloredGraph.IsPressableGraph n B)
    (hr : (BicoloredGraph.bicoloredAdjMatrix B).rank = r) :
    (choleskyRootFinset n (BicoloredGraph.bicoloredAdjMatrix B)).card =
      (choleskyZeroFinset (n - r)).card :=
  card_choleskyRootFinset_eq_choleskyZeroFinset_of_isLPNForm
    (BicoloredGraph.bicoloredAdjMatrix_isSymm B)
    ((isPressableGraph_iff_isLPNForm B).mp hpress) hr

/-- Rank-slice evaluation $|\mathcal{C}_3(1)| = 5$. -/
theorem card_choleskyZeroRankFinset_three_one : (choleskyZeroRankFinset 3 1).card = 5 := by
  rw [card_choleskyZeroRankFinset_eq_zeroRootRankCount]; decide

/-- Bridge form of the rank-slice discrepancy witness: for
$A = \mathrm{diag}(1, 1, 0)$ over $\mathbb{F}_2$, $A$ is symmetric, in LPN form, and of rank $2$,
with $|\mathrm{choleskyRootFinset}\ 3\ A| = |\mathcal{C}_{3 - 2}| = 1$, whereas
$|\mathrm{choleskyRootFinset}\ 3\ A| \ne |\mathcal{C}_3(3 - 2)|$ (since $1 \ne 5$). -/
theorem card_choleskyRootFinset_ne_choleskyZeroRankFinset_counterexample :
    let A : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.diagonal ![1, 1, 0]
    A.IsSymm ∧ IsLPNForm A ∧ A.rank = 2 ∧
      (choleskyRootFinset 3 A).card = (choleskyZeroFinset (3 - 2)).card ∧
      (choleskyRootFinset 3 A).card ≠ (choleskyZeroRankFinset 3 (3 - 2)).card := by
  classical
  obtain ⟨hSymm, hLPN, hrank, hcard1, hne1⟩ := corollary_factorization_rank_slice_counterexample
  let A : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.diagonal ![1, 1, 0]
  have hroot : (choleskyRootFinset 3 A).card = 1 := by
    rw [choleskyRootFinset_eq_univ_filter]; exact hcard1
  have hzero : (choleskyRootFinset 3 A).card = (choleskyZeroFinset (3 - 2)).card :=
    card_choleskyRootFinset_eq_choleskyZeroFinset_of_isLPNForm hSymm hLPN hrank
  have hslice : (choleskyZeroRankFinset 3 (3 - 2)).card ≠ 1 := by
    rw [choleskyZeroRankFinset_eq_univ_filter]; exact hne1
  exact ⟨hSymm, hLPN, hrank, hzero, fun h ↦ hslice (h ▸ hroot)⟩

end LPNCholeskyRootBridges

section AsymptoticConstants

/-- The $j$-th summand $(6j + 1) 2^{-3j^2 - j}$ of the even asymptotic constant $\alpha$. -/
noncomputable def evenThetaSummand (j : ℤ) : ℝ :=
  (6 * (j : ℝ) + 1) * (2 : ℝ) ^ (-3 * j ^ 2 - j)

/-- Definitional unfolding lemma for `evenThetaSummand`. -/
theorem evenThetaSummand_def (j : ℤ) :
    evenThetaSummand j = (6 * (j : ℝ) + 1) * (2 : ℝ) ^ (-3 * j ^ 2 - j) := rfl

/-- The $j$-th summand $(6j + 2) 2^{-3j^2 - 2j}$ of the odd asymptotic constants $\beta$ and
$\beta'$. -/
noncomputable def oddThetaSummand (j : ℤ) : ℝ :=
  (6 * (j : ℝ) + 2) * (2 : ℝ) ^ (-3 * j ^ 2 - 2 * j)

/-- Definitional unfolding lemma for `oddThetaSummand`. -/
theorem oddThetaSummand_def (j : ℤ) :
    oddThetaSummand j = (6 * (j : ℝ) + 2) * (2 : ℝ) ^ (-3 * j ^ 2 - 2 * j) := rfl

/-- The even asymptotic constant
$\alpha = \frac{2^{3/2}}{\sqrt{\pi}} \sum_{j \in \mathbb{Z}} (6j + 1) 2^{-3j^2 - j}$. -/
noncomputable def alphaConst : ℝ :=
  (2 : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt Real.pi * ∑' j : ℤ, evenThetaSummand j

/-- Definitional unfolding lemma for `alphaConst`. -/
theorem alphaConst_def :
    alphaConst = (2 : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt Real.pi * ∑' j : ℤ, evenThetaSummand j :=
  rfl

/-- The normalized odd asymptotic constant
$\beta = \frac{2\sqrt{2}}{\sqrt{\pi}} \sum_{j \in \mathbb{Z}} (6j + 2) 2^{-3j^2 - 2j}$. -/
noncomputable def betaConst : ℝ :=
  2 * Real.sqrt 2 / Real.sqrt Real.pi * ∑' j : ℤ, oddThetaSummand j

/-- Definitional unfolding lemma for `betaConst`. -/
theorem betaConst_def :
    betaConst = 2 * Real.sqrt 2 / Real.sqrt Real.pi * ∑' j : ℤ, oddThetaSummand j := rfl

/-- The unified odd asymptotic constant
$\beta' = \frac{2^{5/4}}{\sqrt{\pi}} \sum_{j \in \mathbb{Z}} (6j + 2) 2^{-3j^2 - 2j}$. -/
noncomputable def betaPrimeConst : ℝ :=
  (2 : ℝ) ^ ((5 : ℝ) / 4) / Real.sqrt Real.pi * ∑' j : ℤ, oddThetaSummand j

/-- Definitional unfolding lemma for `betaPrimeConst`. -/
theorem betaPrimeConst_def :
    betaPrimeConst =
      (2 : ℝ) ^ ((5 : ℝ) / 4) / Real.sqrt Real.pi * ∑' j : ℤ, oddThetaSummand j := rfl

private lemma two_mul_sqrt_two_eq_rpow : (2 : ℝ) * Real.sqrt 2 = (2 : ℝ) ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow]
  calc
    (2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.rpow_one]
    _ = (2 : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2) := (Real.rpow_add (by norm_num) _ _).symm
    _ = (2 : ℝ) ^ ((3 : ℝ) / 2) := by norm_num

/-- Relationship $\beta' = 2^{-1/4} \beta$. -/
theorem betaPrimeConst_eq : betaPrimeConst = (2 : ℝ) ^ (-(1 : ℝ) / 4) * betaConst := by
  rw [betaPrimeConst_def, betaConst_def, two_mul_sqrt_two_eq_rpow]
  have hpow : (2 : ℝ) ^ (-(1 : ℝ) / 4) * (2 : ℝ) ^ ((3 : ℝ) / 2) = (2 : ℝ) ^ ((5 : ℝ) / 4) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; norm_num
  rw [← hpow]; ring

private lemma summable_half_pow_natAbs (C : ℝ) :
    Summable fun j : ℤ ↦ C * (1 / 2 : ℝ) ^ j.natAbs := by
  have hsum : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_add_one_of_neg_add_one ?_ ?_
  · refine (hsum.mul_left (C / 2)).congr fun n ↦ ?_
    rw [show ((n : ℤ) + 1).natAbs = n + 1 by omega, pow_succ']; ring
  · refine (hsum.mul_left (C / 2)).congr fun n ↦ ?_
    rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, pow_succ']; ring

private lemma nat_add_one_le_two_pow (m : ℕ) : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
  exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := m))

private lemma abs_thetaTerm_le {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (j : ℤ) :
    |(6 * (j : ℝ) + a) * (2 : ℝ) ^ (-3 * j ^ 2 - (b : ℤ) * j)| ≤
      (8 * (2 : ℝ) ^ b) * (1 / 2 : ℝ) ^ j.natAbs := by
  set m : ℕ := j.natAbs
  have hj_le : |(j : ℝ)| ≤ (m : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have ha_abs : |(a : ℝ)| = (a : ℝ) := abs_of_nonneg (Nat.cast_nonneg a)
  have hlin : |6 * (j : ℝ) + a| ≤ 8 * (2 : ℝ) ^ m := by
    have ha_le : (a : ℝ) ≤ 2 := by exact_mod_cast ha
    calc
      |6 * (j : ℝ) + a| ≤ |6 * (j : ℝ)| + |(a : ℝ)| := abs_add_le _ _
      _ = 6 * |(j : ℝ)| + a := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), ha_abs]
      _ ≤ 6 * (m : ℝ) + 2 := by gcongr
      _ ≤ 8 * ((m : ℝ) + 1) := by linarith [show (0 : ℝ) ≤ m by positivity]
      _ ≤ 8 * (2 : ℝ) ^ m := by gcongr; exact nat_add_one_le_two_pow m
  have hexp_ge : 2 * (m : ℤ) - (b : ℤ) ≤ 3 * j ^ 2 + (b : ℤ) * j := by
    have hsq : j ^ 2 = (m : ℤ) ^ 2 := (Int.natAbs_sq j).symm
    have hneg : -(m : ℤ) ≤ j := by
      have : |j| = (m : ℤ) := Int.abs_eq_natAbs j
      linarith [neg_abs_le j]
    have hbj : -(b : ℤ) * (m : ℤ) ≤ (b : ℤ) * j := by nlinarith [show (0 : ℤ) ≤ b by positivity]
    have hquad : 2 * (m : ℤ) - (b : ℤ) ≤ 3 * (m : ℤ) ^ 2 - (b : ℤ) * (m : ℤ) := by
      cases m with
      | zero => simp
      | succ k =>
          have hk : (0 : ℤ) ≤ k := Nat.cast_nonneg k
          have hb' : (b : ℤ) ≤ 2 := by exact_mod_cast hb
          push_cast; nlinarith [mul_nonneg (sub_nonneg.mpr hb') hk]
    linarith
  have hzpow : (2 : ℝ) ^ (-3 * j ^ 2 - (b : ℤ) * j) ≤ (2 : ℝ) ^ b * (1 / 4 : ℝ) ^ m := by
    refine (zpow_le_zpow_right₀ (by norm_num)
      (show -3 * j ^ 2 - (b : ℤ) * j ≤ (b : ℤ) - 2 * (m : ℤ) by linarith)).trans_eq ?_
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_natCast, zpow_neg,
      show 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) from by push_cast; rfl, zpow_natCast, pow_mul,
      ← inv_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← one_div]
  rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
  calc
    |6 * (j : ℝ) + a| * (2 : ℝ) ^ (-3 * j ^ 2 - (b : ℤ) * j)
      ≤ (8 * (2 : ℝ) ^ m) * ((2 : ℝ) ^ b * (1 / 4 : ℝ) ^ m) := by gcongr
    _ = (8 * (2 : ℝ) ^ b) * ((2 : ℝ) * (1 / 4 : ℝ)) ^ m := by rw [mul_pow]; ring
    _ = (8 * (2 : ℝ) ^ b) * (1 / 2 : ℝ) ^ m := by norm_num

private lemma abs_evenThetaSummand_le (j : ℤ) :
    |evenThetaSummand j| ≤ 16 * (1 / 2 : ℝ) ^ j.natAbs := by
  have h := abs_thetaTerm_le (a := 1) (b := 1) (by norm_num) (by norm_num) j
  push_cast at h; norm_num at h; simpa [evenThetaSummand_def] using h

private lemma abs_oddThetaSummand_le (j : ℤ) :
    |oddThetaSummand j| ≤ 32 * (1 / 2 : ℝ) ^ j.natAbs := by
  have h := abs_thetaTerm_le (a := 2) (b := 2) (by norm_num) (by norm_num) j
  push_cast at h; norm_num at h; simpa [oddThetaSummand_def] using h

/-- Summability of the even theta series `∑' j : ℤ, evenThetaSummand j`. -/
theorem summable_evenThetaSummand : Summable evenThetaSummand :=
  (summable_half_pow_natAbs 16).of_norm_bounded fun j ↦ by
    simpa [Real.norm_eq_abs] using abs_evenThetaSummand_le j

/-- Summability of the odd theta series `∑' j : ℤ, oddThetaSummand j`. -/
theorem summable_oddThetaSummand : Summable oddThetaSummand :=
  (summable_half_pow_natAbs 32).of_norm_bounded fun j ↦ by
    simpa [Real.norm_eq_abs] using abs_oddThetaSummand_le j

private lemma tsum_int_split_three {f : ℤ → ℝ} (hf : Summable f) :
    ∑' j : ℤ, f j =
      (f 0 + ∑ m ∈ Finset.range 3, (f ((m + 1 : ℕ) : ℤ) + f (-((m + 1 : ℕ) : ℤ)))) +
        ∑' k : ℕ, (f ((k + 4 : ℕ) : ℤ) + f (-((k + 4 : ℕ) : ℤ))) := by
  have hpos : Summable fun m : ℕ ↦ f ((m : ℤ) + 1) := hf.comp_injective fun a b h ↦ by omega
  have hneg : Summable fun m : ℕ ↦ f (-((m : ℤ) + 1)) := hf.comp_injective fun a b h ↦ by omega
  have h1 :
      ∑' j : ℤ, f j = f 0 + ∑' m : ℕ, (f ((m : ℤ) + 1) + f (-((m : ℤ) + 1))) := by
    rw [tsum_of_add_one_of_neg_add_one hpos hneg, hpos.tsum_add hneg]; ring
  have h2 := (hpos.add hneg).sum_add_tsum_nat_add 3
  have hsum :
      (∑ m ∈ Finset.range 3, (f ((m : ℤ) + 1) + f (-((m : ℤ) + 1)))) =
        ∑ m ∈ Finset.range 3, (f ((m + 1 : ℕ) : ℤ) + f (-((m + 1 : ℕ) : ℤ))) :=
    Finset.sum_congr rfl fun m _ ↦ by push_cast; rfl
  have htail :
      (∑' k : ℕ, (f (((k + 3 : ℕ) : ℤ) + 1) + f (-(((k + 3 : ℕ) : ℤ) + 1)))) =
        ∑' k : ℕ, (f ((k + 4 : ℕ) : ℤ) + f (-((k + 4 : ℕ) : ℤ))) :=
    tsum_congr fun k ↦ by
      rw [show (((k + 3 : ℕ) : ℤ) + 1) = ((k + 4 : ℕ) : ℤ) by push_cast; ring]
  rw [h1, ← h2, hsum, htail, add_assoc]

private lemma even_partial_sum_three :
    evenThetaSummand 0 +
        ∑ m ∈ Finset.range 3,
          (evenThetaSummand ((m + 1 : ℕ) : ℤ) + evenThetaSummand (-((m + 1 : ℕ) : ℤ))) =
      190643155 / 1073741824 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    evenThetaSummand_def]
  norm_num

private lemma odd_partial_sum_three :
    oddThetaSummand 0 +
        ∑ m ∈ Finset.range 3,
          (oddThetaSummand ((m + 1 : ℕ) : ℤ) + oddThetaSummand (-((m + 1 : ℕ) : ℤ))) =
      453427205 / 2147483648 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    oddThetaSummand_def]
  norm_num

private lemma theta_pair_tail_bound {a b E : ℕ} (ha : a ≤ 2) (hb : (E : ℤ) ≤ 48 - 4 * (b : ℤ))
    (k : ℕ) :
    let m : ℕ := k + 4
    |((6 * (m : ℝ) + a) * (2 : ℝ) ^ (-3 * (m : ℤ) ^ 2 - b * m)) +
        ((6 * (-(m : ℝ)) + a) * (2 : ℝ) ^ (-3 * (-(m : ℤ)) ^ 2 - b * (-(m : ℤ))))| ≤
      (64 / (2 : ℝ) ^ E) * (1 / 2 : ℝ) ^ k := by
  intro m
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast (Nat.le_add_left 4 k)
  have hm_eq : (m : ℤ) = (k : ℤ) + 4 := by push_cast [m]; rfl
  have hm_pow : 12 * (m : ℝ) ≤ 64 * (2 : ℝ) ^ k :=
    (show 12 * (m : ℝ) ≤ 64 * ((k : ℝ) + 1) by
      push_cast [m]; linarith [show (0 : ℝ) ≤ k by positivity]).trans
      (by gcongr; exact nat_add_one_le_two_pow k)
  have hexp1 : (E : ℤ) + 2 * (k : ℤ) ≤ 3 * (m : ℤ) ^ 2 + b * (m : ℤ) := by
    have : 48 - 4 * (b : ℤ) + 2 * (k : ℤ) ≤ 3 * (m : ℤ) ^ 2 + (b : ℤ) * (m : ℤ) := by
      rw [hm_eq]; nlinarith [show (0 : ℤ) ≤ k by positivity, show (0 : ℤ) ≤ b by positivity]
    omega
  have hexp2 : (E : ℤ) + 2 * (k : ℤ) ≤ 3 * (-((m : ℤ))) ^ 2 + (b : ℤ) * (-((m : ℤ))) := by
    have : 48 - 4 * (b : ℤ) + 2 * (k : ℤ) ≤ 3 * (-((m : ℤ))) ^ 2 + (b : ℤ) * (-((m : ℤ))) := by
      rw [hm_eq]; nlinarith [show (0 : ℤ) ≤ k by positivity, show (0 : ℤ) ≤ b by positivity]
    omega
  have hz1 : (2 : ℝ) ^ (-3 * (m : ℤ) ^ 2 - b * (m : ℤ)) ≤ (2 : ℝ) ^ (-((E : ℤ) + 2 * (k : ℤ))) :=
    zpow_le_zpow_right₀ (by norm_num) (by linarith)
  have hz2 : (2 : ℝ) ^ (-3 * (-((m : ℤ))) ^ 2 - b * (-((m : ℤ)))) ≤
      (2 : ℝ) ^ (-((E : ℤ) + 2 * (k : ℤ))) := zpow_le_zpow_right₀ (by norm_num) (by linarith)
  have ha_le : (a : ℝ) ≤ 2 := by exact_mod_cast ha
  have ha1 : |((6 * (m : ℝ) + a) * (2 : ℝ) ^ (-3 * (m : ℤ) ^ 2 - b * m))| ≤
      (6 * (m : ℝ) + a) * (2 : ℝ) ^ (-((E : ℤ) + 2 * (k : ℤ))) := by
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _), abs_of_nonneg (by positivity)]
    gcongr
  have ha2 : |((6 * (-(m : ℝ)) + a) * (2 : ℝ) ^ (-3 * (-(m : ℤ)) ^ 2 - b * (-(m : ℤ))))| ≤
      (6 * (m : ℝ) - a) * (2 : ℝ) ^ (-((E : ℤ) + 2 * (k : ℤ))) := by
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _),
      abs_of_nonpos (by linarith), show -(6 * (-(m : ℝ)) + a) = 6 * (m : ℝ) - a by ring]
    gcongr; linarith
  have hpow : (2 : ℝ) ^ (-((E : ℤ) + 2 * (k : ℤ))) = (1 / (2 : ℝ) ^ E) * (1 / 4 : ℝ) ^ k := by
    rw [zpow_neg, zpow_add₀ (by norm_num), zpow_natCast, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ)
      from by push_cast; rfl, zpow_natCast, pow_mul, mul_inv, show (2 : ℝ) ^ 2 = 4 by norm_num,
      ← inv_pow (4 : ℝ) k, ← one_div ((2 : ℝ) ^ E), ← one_div (4 : ℝ)]
  calc
    |_ + _| ≤ |_| + |_| := abs_add_le _ _
    _ ≤ (12 * (m : ℝ)) * (2 : ℝ) ^ (-((E : ℤ) + 2 * (k : ℤ))) := by linarith [ha1, ha2]
    _ ≤ (64 * (2 : ℝ) ^ k) * ((1 / (2 : ℝ) ^ E) * (1 / 4 : ℝ) ^ k) := by rw [hpow]; gcongr
    _ = (64 / (2 : ℝ) ^ E) * (1 / 2 : ℝ) ^ k := by
        rw [← mul_assoc, mul_right_comm 64 ((2 : ℝ) ^ k) (1 / (2 : ℝ) ^ E), mul_assoc, ← mul_pow]
        norm_num [div_eq_mul_inv]

private lemma tsum_evenThetaSummand_bounds :
    190643155 / 1073741824 - (1 / 2 ^ 37 : ℝ) ≤ ∑' j : ℤ, evenThetaSummand j ∧
      ∑' j : ℤ, evenThetaSummand j ≤ 190643155 / 1073741824 + (1 / 2 ^ 37 : ℝ) := by
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 ^ 38 : ℝ) * (1 / 2 : ℝ) ^ k) (1 / 2 ^ 37 : ℝ) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (1 / 2 ^ 38 : ℝ)
    rwa [show (1 / 2 ^ 38 : ℝ) * (1 - 1 / 2 : ℝ)⁻¹ = 1 / 2 ^ 37 by norm_num] at h
  have htail : |∑' k : ℕ, (evenThetaSummand ((k + 4 : ℕ) : ℤ) +
      evenThetaSummand (-((k + 4 : ℕ) : ℤ)))| ≤ (1 / 2 ^ 37 : ℝ) := by
    rw [← Real.norm_eq_abs]; refine tsum_of_norm_bounded hgeom fun k ↦ ?_
    simpa [Real.norm_eq_abs, evenThetaSummand_def,
      show (64 / (2 : ℝ) ^ 44) = 1 / 2 ^ 38 by norm_num]
      using theta_pair_tail_bound (a := 1) (b := 1) (E := 44) (by norm_num) (by norm_num) k
  rw [tsum_int_split_three summable_evenThetaSummand, even_partial_sum_three]
  obtain ⟨hl, hu⟩ := abs_le.mp htail; exact ⟨by linarith, by linarith⟩

private lemma tsum_oddThetaSummand_bounds :
    453427205 / 2147483648 - (1 / 2 ^ 33 : ℝ) ≤ ∑' j : ℤ, oddThetaSummand j ∧
      ∑' j : ℤ, oddThetaSummand j ≤ 453427205 / 2147483648 + (1 / 2 ^ 33 : ℝ) := by
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 ^ 34 : ℝ) * (1 / 2 : ℝ) ^ k) (1 / 2 ^ 33 : ℝ) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (1 / 2 ^ 34 : ℝ)
    rwa [show (1 / 2 ^ 34 : ℝ) * (1 - 1 / 2 : ℝ)⁻¹ = 1 / 2 ^ 33 by norm_num] at h
  have htail : |∑' k : ℕ, (oddThetaSummand ((k + 4 : ℕ) : ℤ) +
      oddThetaSummand (-((k + 4 : ℕ) : ℤ)))| ≤ (1 / 2 ^ 33 : ℝ) := by
    rw [← Real.norm_eq_abs]; refine tsum_of_norm_bounded hgeom fun k ↦ ?_
    simpa [Real.norm_eq_abs, oddThetaSummand_def, show (64 / (2 : ℝ) ^ 40) = 1 / 2 ^ 34 by norm_num]
      using theta_pair_tail_bound (a := 2) (b := 2) (E := 40) (by norm_num) (by norm_num) k
  rw [tsum_int_split_three summable_oddThetaSummand, odd_partial_sum_three]
  obtain ⟨hl, hu⟩ := abs_le.mp htail; exact ⟨by linarith, by linarith⟩

/-- Positivity of the even theta series sum `∑' j : ℤ, evenThetaSummand j`. -/
theorem tsum_evenThetaSummand_pos : 0 < ∑' j : ℤ, evenThetaSummand j := by
  linarith [tsum_evenThetaSummand_bounds.1,
    show (0 : ℝ) < 190643155 / 1073741824 - 1 / 2 ^ 37 by norm_num]

/-- Positivity of the odd theta series sum `∑' j : ℤ, oddThetaSummand j`. -/
theorem tsum_oddThetaSummand_pos : 0 < ∑' j : ℤ, oddThetaSummand j := by
  linarith [tsum_oddThetaSummand_bounds.1,
    show (0 : ℝ) < 453427205 / 2147483648 - 1 / 2 ^ 33 by norm_num]

/-- Positivity of $\alpha$. -/
theorem alphaConst_pos : 0 < alphaConst :=
  mul_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.sqrt_pos.mpr Real.pi_pos))
    tsum_evenThetaSummand_pos

/-- Positivity of $\beta$. -/
theorem betaConst_pos : 0 < betaConst :=
  mul_pos (div_pos (by positivity) (Real.sqrt_pos.mpr Real.pi_pos)) tsum_oddThetaSummand_pos

/-- Positivity of $\beta'$. -/
theorem betaPrimeConst_pos : 0 < betaPrimeConst := by
  rw [betaPrimeConst_eq]; exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) betaConst_pos

private lemma two_rpow_neg_one_fourth_bounds :
    (840896415 / 1000000000 : ℝ) < (2 : ℝ) ^ (-(1 : ℝ) / 4) ∧
      (2 : ℝ) ^ (-(1 : ℝ) / 4) < (840896416 / 1000000000 : ℝ) := by
  have hpow4 : ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ (4 : ℕ) = (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg]
  exact ⟨lt_of_pow_lt_pow_left₀ 4 (Real.rpow_nonneg (by norm_num) _) (by rw [hpow4]; norm_num),
    lt_of_pow_lt_pow_left₀ 4 (by positivity) (by rw [hpow4]; norm_num)⟩

private lemma prefactor_alpha_bounds :
    (1595 / 1000 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt Real.pi ∧
      (2 : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt Real.pi < (1596 / 1000 : ℝ) := by
  have hsqrt8 : (2 : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt Real.pi = Real.sqrt (8 / Real.pi) := by
    have hnum : (2 : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt 8 := by
      have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = (8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [← Real.sqrt_sq (Real.rpow_nonneg (by norm_num) _), hsq]
    rw [hnum, Real.sqrt_div (by norm_num)]
  rw [hsqrt8]
  constructor
  · refine Real.lt_sqrt_of_sq_lt ?_
    have h8pi : (8 : ℝ) / 3.1416 < 8 / Real.pi :=
      div_lt_div_of_pos_left (by norm_num) Real.pi_pos Real.pi_lt_d4
    linarith [show (1595 / 1000 : ℝ) ^ 2 < 8 / 3.1416 by norm_num]
  · refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    have h8pi : (8 : ℝ) / Real.pi < 8 / 3.1415 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_d4
    linarith [show (8 : ℝ) / 3.1415 < (1596 / 1000 : ℝ) ^ 2 by norm_num]

/-- Exact near-miss bounds $7 \cdot 10^{-7} < \alpha - \beta' < 8 \cdot 10^{-7}$. -/
theorem alphaConst_sub_betaPrimeConst_bounds :
    7 * (10 : ℝ) ^ (-7 : ℤ) < alphaConst - betaPrimeConst ∧
      alphaConst - betaPrimeConst < 8 * (10 : ℝ) ^ (-7 : ℤ) := by
  have hfactor : alphaConst - betaPrimeConst =
      ((2 : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt Real.pi) * (∑' j : ℤ, evenThetaSummand j -
        (2 : ℝ) ^ (-(1 : ℝ) / 4) * ∑' j : ℤ, oddThetaSummand j) := by
    rw [alphaConst_def, betaPrimeConst_eq, betaConst_def, two_mul_sqrt_two_eq_rpow]; ring
  obtain ⟨he_lo, he_hi⟩ := tsum_evenThetaSummand_bounds
  obtain ⟨ho_lo, ho_hi⟩ := tsum_oddThetaSummand_bounds
  obtain ⟨hr_lo, hr_hi⟩ := two_rpow_neg_one_fourth_bounds
  obtain ⟨hp_lo, hp_hi⟩ := prefactor_alpha_bounds
  have ho_pos := tsum_oddThetaSummand_pos
  have hr_pos : (0 : ℝ) < (2 : ℝ) ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
  have hprod_hi : (2 : ℝ) ^ (-(1 : ℝ) / 4) * ∑' j : ℤ, oddThetaSummand j <
      (840896416 / 1000000000 : ℝ) * (453427205 / 2147483648 + 1 / 2 ^ 33) := by
    calc _ ≤ (2 : ℝ) ^ (-(1 : ℝ) / 4) * (453427205 / 2147483648 + 1 / 2 ^ 33) := by gcongr
      _ < _ := by gcongr
  have hprod_lo : (840896415 / 1000000000 : ℝ) * (453427205 / 2147483648 - 1 / 2 ^ 33) <
      (2 : ℝ) ^ (-(1 : ℝ) / 4) * ∑' j : ℤ, oddThetaSummand j := by
    calc _ < (2 : ℝ) ^ (-(1 : ℝ) / 4) * (453427205 / 2147483648 - 1 / 2 ^ 33) := by gcongr
      _ ≤ _ := by gcongr
  set D : ℝ := ∑' j : ℤ, evenThetaSummand j -
    (2 : ℝ) ^ (-(1 : ℝ) / 4) * ∑' j : ℤ, oddThetaSummand j
  have hD_lo : (190643155 / 1073741824 - 1 / 2 ^ 37) -
      (840896416 / 1000000000 : ℝ) * (453427205 / 2147483648 + 1 / 2 ^ 33) < D := by
    dsimp [D]; linarith
  have hD_hi : D < (190643155 / 1073741824 + 1 / 2 ^ 37) -
      (840896415 / 1000000000 : ℝ) * (453427205 / 2147483648 - 1 / 2 ^ 33) := by
    dsimp [D]; linarith
  have hD_pos : 0 < D := lt_trans (by norm_num) hD_lo
  rw [hfactor]
  change 7 * (10 : ℝ) ^ (-7 : ℤ) < ((2 : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt Real.pi) * D ∧
    ((2 : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt Real.pi) * D < 8 * (10 : ℝ) ^ (-7 : ℤ)
  constructor
  · have h1 : (1595 / 1000 : ℝ) * ((190643155 / 1073741824 - 1 / 2 ^ 37) -
        (840896416 / 1000000000 : ℝ) * (453427205 / 2147483648 + 1 / 2 ^ 33)) <
        ((2 : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt Real.pi) * D := by gcongr
    linarith [show 7 * (10 : ℝ) ^ (-7 : ℤ) < (1595 / 1000 : ℝ) *
      ((190643155 / 1073741824 - 1 / 2 ^ 37) -
        (840896416 / 1000000000 : ℝ) * (453427205 / 2147483648 + 1 / 2 ^ 33)) by norm_num]
  · have h1 : ((2 : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt Real.pi) * D < (1596 / 1000 : ℝ) *
        ((190643155 / 1073741824 + 1 / 2 ^ 37) -
          (840896415 / 1000000000 : ℝ) * (453427205 / 2147483648 - 1 / 2 ^ 33)) := by gcongr
    linarith [show (1596 / 1000 : ℝ) * ((190643155 / 1073741824 + 1 / 2 ^ 37) -
      (840896415 / 1000000000 : ℝ) * (453427205 / 2147483648 - 1 / 2 ^ 33)) <
      8 * (10 : ℝ) ^ (-7 : ℤ) by norm_num]

/-- Strict ordering $\beta' < \alpha$. -/
theorem betaPrimeConst_lt_alphaConst : betaPrimeConst < alphaConst := by
  linarith [alphaConst_sub_betaPrimeConst_bounds.1,
    show (0 : ℝ) < 7 * (10 : ℝ) ^ (-7 : ℤ) by positivity]

/-- Non-equality $\alpha \ne \beta'$ of the even and odd asymptotic constants. -/
theorem alphaConst_ne_betaPrimeConst : alphaConst ≠ betaPrimeConst :=
  betaPrimeConst_lt_alphaConst.ne'

/-- The near-miss inequality $7 \cdot 10^{-7} < |\beta' - \alpha| < 8 \cdot 10^{-7}$
between the even and odd asymptotic constants. -/
theorem abs_betaPrimeConst_sub_alphaConst_bounds :
    7 * (10 : ℝ) ^ (-7 : ℤ) < |betaPrimeConst - alphaConst| ∧
      |betaPrimeConst - alphaConst| < 8 * (10 : ℝ) ^ (-7 : ℤ) := by
  rw [abs_of_neg (sub_lt_zero.mpr betaPrimeConst_lt_alphaConst), neg_sub]
  exact alphaConst_sub_betaPrimeConst_bounds

end AsymptoticConstants

section LocalBinomialAndTannery

private lemma two_mul_add_one_mul_centralBinom_sq_le (m : ℕ) :
    (2 * m + 1) * (Nat.centralBinom m) ^ 2 ≤ 4 ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : (2 * (m + 1) + 1) * ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 ≤
        (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
      rw [Nat.succ_mul_centralBinom_succ]
      calc (2 * (m + 1) + 1) * (2 * (2 * m + 1) * Nat.centralBinom m) ^ 2
          = 4 * (2 * m + 3) * (2 * m + 1) * ((2 * m + 1) * (Nat.centralBinom m) ^ 2) := by ring
        _ ≤ 4 * (2 * m + 3) * (2 * m + 1) * 4 ^ (2 * m) := Nat.mul_le_mul_left _ ih
        _ ≤ (16 * (m + 1) ^ 2) * 4 ^ (2 * m) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
            rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (m + 1) ^ 2)
    calc (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (Nat.centralBinom (m + 1)) ^ 2)
        = (2 * (m + 1) + 1) * ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 := by ring
      _ ≤ (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := hmul

private lemma centralBinom_le_four_pow_div_sqrt (m : ℕ) :
    (Nat.centralBinom m : ℝ) ≤ (4 : ℝ) ^ m / Real.sqrt (2 * (m : ℝ) + 1) := by
  have hnat : ((2 * m + 1 : ℕ) : ℝ) * (Nat.centralBinom m : ℝ) ^ 2 ≤ ((4 : ℝ) ^ m) ^ 2 := by
    have hreal : ((2 * m + 1 : ℕ) : ℝ) * (Nat.centralBinom m : ℝ) ^ 2 ≤ (4 : ℝ) ^ (2 * m) := by
      exact_mod_cast two_mul_add_one_mul_centralBinom_sq_le m
    simpa [pow_mul, mul_comm 2 m] using hreal
  have hsqrt : Real.sqrt (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) ≤ (4 : ℝ) ^ m := by
    have hsq :
        (Real.sqrt (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ)) ^ 2 ≤ ((4 : ℝ) ^ m) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; simpa [Nat.cast_add, Nat.cast_mul] using hnat
    exact le_of_sq_le_sq hsq (by positivity)
  have hcomm : (Nat.centralBinom m : ℝ) * Real.sqrt (2 * (m : ℝ) + 1) ≤ (4 : ℝ) ^ m := by
    linarith [mul_comm (Real.sqrt (2 * (m : ℝ) + 1)) (Nat.centralBinom m : ℝ)]
  exact (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr hcomm

private lemma choose_two_mul_add_one_eq_centralBinom_succ (m : ℕ) :
    2 * (2 * m + 1).choose m = Nat.centralBinom (m + 1) := by
  have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]; congr 1; omega
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = 2 * m + 2 by omega,
    Nat.choose_succ_succ, hsym, two_mul]

private lemma choose_two_mul_add_one_le (m : ℕ) :
    ((2 * m + 1).choose m : ℝ) ≤ 2 * (4 : ℝ) ^ m / Real.sqrt (2 * (m : ℝ) + 3) := by
  have heq : ((2 * m + 1).choose m : ℝ) = (Nat.centralBinom (m + 1) : ℝ) / 2 := by
    have hr : 2 * ((2 * m + 1).choose m : ℝ) = (Nat.centralBinom (m + 1) : ℝ) := by
      exact_mod_cast choose_two_mul_add_one_eq_centralBinom_succ m
    linarith
  rw [heq]
  calc (Nat.centralBinom (m + 1) : ℝ) / 2
      ≤ ((4 : ℝ) ^ (m + 1) / Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1)) / 2 := by
        gcongr; exact centralBinom_le_four_pow_div_sqrt (m + 1)
    _ = 2 * (4 : ℝ) ^ m / Real.sqrt (2 * (m : ℝ) + 3) := by push_cast; rw [pow_succ]; ring_nf

private lemma add_one_mul_choose_eq_nat (N m : ℕ) :
    (N + 1).choose (m + 1) * (m + 1) = (N + 1) * N.choose m := by
  rcases le_or_gt m N with hle | hlt
  · calc (N + 1).choose (m + 1) * (m + 1)
        = (N.choose m + N.choose (m + 1)) * (m + 1) := by rw [Nat.choose_succ_succ]
      _ = N.choose m * (m + 1) + N.choose m * (N - m) := by
          rw [add_mul, Nat.choose_succ_right_eq]
      _ = N.choose m * (m + 1 + (N - m)) := by ring
      _ = (N + 1) * N.choose m := by rw [show m + 1 + (N - m) = N + 1 by omega]; ring
  · simp [Nat.choose_eq_zero_of_lt (by omega : N + 1 < m + 1), Nat.choose_eq_zero_of_lt hlt]

private lemma intChoose_diff_eq (N : ℕ) (k : ℤ) :
    ((intChoose N k : ℝ) - (intChoose N (k - 1) : ℝ)) =
      (((N : ℝ) + 1 - 2 * (k : ℝ)) / ((N : ℝ) + 1)) * (intChoose (N + 1) k : ℝ) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [intChoose_of_neg N hk, intChoose_of_neg N (by omega), intChoose_of_neg (N + 1) hk]; simp
  · rw [show (0 : ℤ) - 1 = -1 from rfl, intChoose_of_neg N (by decide : (-1 : ℤ) < 0)]
    simp [intChoose_def, div_self (by positivity : (N : ℝ) + 1 ≠ 0)]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = ((m + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
    rw [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega,
      intChoose_natCast, intChoose_natCast, intChoose_natCast]
    have hmul : (((N + 1).choose (m + 1) : ℝ) * ((m : ℝ) + 1)) =
        ((N : ℝ) + 1) * (N.choose m : ℝ) := by
      exact_mod_cast add_one_mul_choose_eq_nat N m
    have hadd : ((N + 1).choose (m + 1) : ℝ) = (N.choose m : ℝ) + (N.choose (m + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ N m
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp; nlinarith

private lemma intChoose_le_choose_half (M : ℕ) (k : ℤ) : intChoose M k ≤ M.choose (M / 2) := by
  by_cases h0 : 0 ≤ k
  · rw [intChoose_nonneg M h0]; exact Nat.choose_le_middle k.toNat M
  · rw [intChoose_of_neg M (not_le.mp h0)]; exact Nat.zero_le _

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [Real.zero_rpow (by norm_num), zero_mul]
  · rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]

private lemma centralBinom_mul_sqrt_div_four_pow_eq {n : ℕ} (hn : 1 ≤ n) :
    (Nat.centralBinom n : ℝ) * Real.sqrt n / (4 : ℝ) ^ n =
      Stirling.stirlingSeq (2 * n) / (Stirling.stirlingSeq n) ^ 2 := by
  have hcb_nat :
      Nat.centralBinom n * Nat.factorial n * Nat.factorial n = Nat.factorial (2 * n) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left n zero_lt_two)
    simpa [Nat.centralBinom_eq_two_mul_choose, show 2 * n - n = n by omega] using h
  have hcb :
      (Nat.centralBinom n : ℝ) * (Nat.factorial n : ℝ) ^ 2 = (Nat.factorial (2 * n) : ℝ) := by
    have h : (Nat.centralBinom n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial n : ℝ) =
        (Nat.factorial (2 * n) : ℝ) := by exact_mod_cast hcb_nat
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq_2n : Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) = 2 * Real.sqrt n := by
    rw [show 2 * ((2 * n : ℕ) : ℝ) = 4 * (n : ℝ) by push_cast; ring,
      Real.sqrt_mul (by norm_num), hsq4]
  have hpow_2n : (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) =
      (4 : ℝ) ^ n * (((n : ℝ) / Real.exp 1) ^ n) ^ 2 := by
    push_cast; rw [mul_div_assoc, mul_pow, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
      mul_comm 2 n, pow_mul]
  have hcb_div :
      (Nat.centralBinom n : ℝ) = (Nat.factorial (2 * n) : ℝ) / (Nat.factorial n : ℝ) ^ 2 :=
    eq_div_of_mul_eq (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hcb
  unfold Stirling.stirlingSeq; rw [hcb_div, hsq_2n, hpow_2n]
  have hsqrt_sq : (Real.sqrt (2 * (n : ℝ))) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hdiv_ne : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 :=
    pow_ne_zero n (div_ne_zero hn_pos.ne' (Real.exp_pos 1).ne')
  have hsq_n : Real.sqrt (2 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp; rw [hsqrt_sq, Real.sq_sqrt (Nat.cast_nonneg n)]; ring

/-- Central binomial Stirling asymptotic:
$\frac{\sqrt{n}}{4^n} \binom{2n}{n} \to \frac{1}{\sqrt{\pi}}$ as $n \to \infty$. -/
theorem tendsto_centralBinom_mul_sqrt_div_four_pow :
    Tendsto (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * Real.sqrt n / (4 : ℝ) ^ n)
      atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  have hlim : Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq (2 * n) / (Stirling.stirlingSeq n) ^ 2)
      atTop (𝓝 (Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2)) :=
    Tendsto.div
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_id.const_mul_atTop' zero_lt_two))
      (Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2)
      (pow_ne_zero 2 (Real.sqrt_pos.mpr Real.pi_pos).ne')
  have hval : Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2 = 1 / Real.sqrt Real.pi := by
    have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
  rw [hval] at hlim
  exact hlim.congr' (eventually_atTop.mpr
    ⟨1, fun n hn ↦ (centralBinom_mul_sqrt_div_four_pow_eq hn).symm⟩)

private lemma tendsto_atTop_of_even_odd {α : Type*} [TopologicalSpace α] {f : ℕ → α} {L : α}
    (heven : Tendsto (fun n : ℕ ↦ f (2 * n)) atTop (𝓝 L))
    (hodd : Tendsto (fun n : ℕ ↦ f (2 * n + 1)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  rw [Filter.tendsto_iff_eventually]; intro p hp
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (heven.eventually hp)
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hodd.eventually hp)
  refine eventually_atTop.mpr ⟨2 * max N1 N2 + 2, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact hN1 m (by omega)
  · exact hN2 m (by omega)

private lemma tendsto_two_mul_add (c : ℕ) : Tendsto (fun n : ℕ ↦ 2 * n + c) atTop atTop := by
  rw [tendsto_atTop_atTop]; exact fun b ↦ ⟨b, fun n hn ↦ by omega⟩

/-- Central binomial asymptotic for arbitrary $N$:
$\frac{\binom{N}{\lfloor N/2 \rfloor}}{2^N} / \sqrt{\frac{2}{\pi N}} \to 1$ as $N \to \infty$. -/
theorem tendsto_choose_half_div_two_pow :
    Tendsto (fun N : ℕ ↦ ((N.choose (N / 2) : ℝ) / (2 : ℝ) ^ N) / Real.sqrt (2 / (Real.pi * N)))
      atTop (𝓝 1) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  refine tendsto_atTop_of_even_odd ?_ ?_
  · have hlim : Tendsto (fun n : ℕ ↦
        ((Nat.centralBinom n : ℝ) * Real.sqrt n / (4 : ℝ) ^ n) * Real.sqrt Real.pi)
        atTop (𝓝 ((1 / Real.sqrt Real.pi) * Real.sqrt Real.pi)) :=
      tendsto_centralBinom_mul_sqrt_div_four_pow.mul tendsto_const_nhds
    rw [one_div_mul_cancel hpi] at hlim
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only
    have hpow : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
    have hsqrt : Real.sqrt (2 / (Real.pi * ((2 * n : ℕ) : ℝ))) =
        1 / (Real.sqrt Real.pi * Real.sqrt n) := by
      have harg : (2 : ℝ) / (Real.pi * ((2 * n : ℕ) : ℝ)) = 1 / (Real.pi * (n : ℝ)) := by
        push_cast; field_simp
      rw [harg, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul Real.pi_pos.le]
    rw [show 2 * n / 2 = n by omega, ← Nat.centralBinom_eq_two_mul_choose, hpow, hsqrt]
    have hsqn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
    field_simp
  · have hcb_shift : Tendsto (fun n : ℕ ↦
        (Nat.centralBinom (n + 1) : ℝ) * Real.sqrt (n + 1) / (4 : ℝ) ^ (n + 1))
        atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        tendsto_centralBinom_mul_sqrt_div_four_pow.comp (tendsto_add_atTop_nat 1)
    have hratio : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (2 * ((n : ℝ) + 1))) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop two_pos))
      rw [sub_zero] at h1; refine h1.congr fun n ↦ ?_
      have hden : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp; ring
    have hsqrt_ratio :
        Tendsto (fun n : ℕ ↦ Real.sqrt ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))))
          atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.sqrt_one] using
        (Real.continuous_sqrt.tendsto 1).comp hratio
    have hlim : Tendsto (fun n : ℕ ↦
        ((Nat.centralBinom (n + 1) : ℝ) * Real.sqrt (n + 1) / (4 : ℝ) ^ (n + 1)) *
          Real.sqrt Real.pi * Real.sqrt ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))))
        atTop (𝓝 ((1 / Real.sqrt Real.pi) * Real.sqrt Real.pi * 1)) :=
      (hcb_shift.mul tendsto_const_nhds).mul hsqrt_ratio
    rw [one_div_mul_cancel hpi, mul_one] at hlim
    refine hlim.congr fun n ↦ ?_
    have hcb : ((2 * n + 1).choose n : ℝ) = (Nat.centralBinom (n + 1) : ℝ) / 2 := by
      have hr : 2 * ((2 * n + 1).choose n : ℝ) = (Nat.centralBinom (n + 1) : ℝ) := by
        exact_mod_cast choose_two_mul_add_one_eq_centralBinom_succ n
      linarith
    have hpow : (2 : ℝ) ^ (2 * n + 1) = (4 : ℝ) ^ (n + 1) / 2 := by
      rw [pow_succ, pow_succ, pow_mul]; norm_num; ring
    have hsqrt : Real.sqrt (2 / (Real.pi * ((2 * n + 1 : ℕ) : ℝ))) =
        1 / (Real.sqrt Real.pi * Real.sqrt (n + 1) *
          Real.sqrt ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1)))) := by
      have hprod : Real.pi * ((n : ℝ) + 1) * ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) =
          Real.pi * ((2 * n + 1 : ℕ) : ℝ) / 2 := by
        push_cast
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), hprod,
        ← Real.sqrt_one, ← Real.sqrt_div (by norm_num)]
      congr 1; rw [one_div_div]
    rw [show (2 * n + 1) / 2 = n by omega, hcb, hpow, hsqrt]
    have hsq1 : Real.sqrt (n + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq2 : Real.sqrt ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp

private lemma choose_add_mul_prod (N k m : ℕ) (h : k + m ≤ N) :
    (N.choose (k + m) : ℝ) * (∏ i ∈ Finset.range m, ((k : ℝ) + i + 1)) =
      (N.choose k : ℝ) * (∏ i ∈ Finset.range m, ((N : ℝ) - k - i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hstep : (N.choose (k + (m + 1)) : ℝ) * ((k : ℝ) + m + 1) =
        (N.choose (k + m) : ℝ) * ((N : ℝ) - k - m) := by
      have hr : (N.choose (k + (m + 1)) : ℝ) * ((k + m + 1 : ℕ) : ℝ) =
          (N.choose (k + m) : ℝ) * ((N - (k + m) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq N (k + m)
      have hsub : ((N - (k + m) : ℕ) : ℝ) = (N : ℝ) - k - m := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      push_cast at hr ⊢; rw [← hsub]; exact hr
    calc (N.choose (k + (m + 1)) : ℝ) *
          ((∏ i ∈ Finset.range m, ((k : ℝ) + i + 1)) * ((k : ℝ) + m + 1))
        = ((N.choose (k + (m + 1)) : ℝ) * ((k : ℝ) + m + 1)) *
            (∏ i ∈ Finset.range m, ((k : ℝ) + i + 1)) := by ring
      _ = (N.choose (k + m) : ℝ) * (∏ i ∈ Finset.range m, ((k : ℝ) + i + 1)) *
            ((N : ℝ) - k - m) := by rw [hstep]; ring
      _ = (N.choose k : ℝ) * ((∏ i ∈ Finset.range m, ((N : ℝ) - k - i)) * ((N : ℝ) - k - m)) := by
          rw [ih (by omega)]; ring

private def halfAnchor (d : ℤ) (N : ℕ) : ℕ :=
  if 0 ≤ d then N / 2 else (N + 1) / 2

private lemma tendsto_halfAnchor_div_nat (d : ℤ) :
    Tendsto (fun N : ℕ ↦ (halfAnchor d N : ℝ) / (N : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hbd : ∀ᶠ N : ℕ in atTop,
      1 / 2 - 1 / (N : ℝ) ≤ (halfAnchor d N : ℝ) / (N : ℝ) ∧
        (halfAnchor d N : ℝ) / (N : ℝ) ≤ 1 / 2 + 1 / (N : ℝ) := by
    refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hlo : (N : ℝ) / 2 - 1 ≤ (halfAnchor d N : ℝ) := by
      dsimp [halfAnchor]; split_ifs
      · have hr : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : N ≤ 2 * (N / 2) + 1)
        linarith
      · have hr : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : N ≤ 2 * ((N + 1) / 2))
        linarith
    have hhi : (halfAnchor d N : ℝ) ≤ (N : ℝ) / 2 + 1 := by
      dsimp [halfAnchor]; split_ifs
      · have hr : 2 * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (by omega : 2 * (N / 2) ≤ N)
        linarith
      · have hr : 2 * (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
          exact_mod_cast (by omega : 2 * ((N + 1) / 2) ≤ N + 1)
        linarith
    constructor
    · rw [le_div_iff₀ hN_pos, sub_mul, one_div_mul_cancel hN_pos.ne']; linarith
    · rw [div_le_iff₀ hN_pos, add_mul, one_div_mul_cancel hN_pos.ne']; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_
    (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)
  · simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  · simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Ratio of a shifted binomial coefficient at fixed integer offset `d` to the central binomial
coefficient tends to `1` as `N → ∞`:
$\binom{N}{\lfloor N/2 \rfloor + d} / \binom{N}{\lfloor N/2 \rfloor} \to 1$. -/
theorem tendsto_intChoose_div_choose_half (d : ℤ) :
    Tendsto (fun N : ℕ ↦ (intChoose N ((N / 2 : ℕ) + d) : ℝ) / (N.choose (N / 2) : ℝ))
      atTop (𝓝 1) := by
  let factor : ℕ → ℕ → ℝ := fun i N ↦
    ((N : ℝ) - (halfAnchor d N : ℝ) - (i : ℝ)) / ((halfAnchor d N : ℝ) + (i : ℝ) + 1)
  have hfactor : ∀ i : ℕ, Tendsto (factor i) atTop (𝓝 1) := by
    intro i
    have hnum : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (halfAnchor d N : ℝ) / (N : ℝ) - (i : ℝ) / (N : ℝ))
        atTop (𝓝 (1 - 1 / 2 - 0)) :=
      (tendsto_const_nhds.sub (tendsto_halfAnchor_div_nat d)).sub
        (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ))
    have hden : Tendsto (fun N : ℕ ↦ (halfAnchor d N : ℝ) / (N : ℝ) + ((i : ℝ) + 1) / (N : ℝ))
        atTop (𝓝 (1 / 2 + 0)) :=
      (tendsto_halfAnchor_div_nat d).add (tendsto_const_div_atTop_nhds_zero_nat ((i : ℝ) + 1))
    have hlim := hnum.div hden (by norm_num)
    rw [show (1 - 1 / 2 - 0 : ℝ) / (1 / 2 + 0) = 1 by norm_num] at hlim
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    dsimp [factor]; field_simp; ring
  have hprod : Tendsto (fun N : ℕ ↦ ∏ i ∈ Finset.range d.natAbs, factor i N) atTop (𝓝 1) := by
    simpa using tendsto_finsetProd (Finset.range d.natAbs) fun i _ ↦ hfactor i
  refine hprod.congr' (eventually_atTop.mpr ⟨2 * d.natAbs + 2, fun N hN ↦ ?_⟩)
  dsimp only [factor]
  have hcb_pos : (0 : ℝ) < (N.choose (N / 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self N 2)
  have hden_ne : (∏ i ∈ Finset.range d.natAbs, ((halfAnchor d N : ℝ) + (i : ℝ) + 1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro i _; positivity
  rw [Finset.prod_div_distrib]
  by_cases hd : 0 ≤ d
  · have hm : ((N / 2 : ℕ) : ℤ) + d = ((N / 2 + d.natAbs : ℕ) : ℤ) := by omega
    have hanch : halfAnchor d N = N / 2 := by simp [halfAnchor, hd]
    have hle : halfAnchor d N + d.natAbs ≤ N := by rw [hanch]; omega
    rw [hm, intChoose_natCast]
    have hmul := choose_add_mul_prod N (halfAnchor d N) d.natAbs hle
    rw [hanch] at hmul ⊢; field_simp; linarith [hmul]
  · have hd' : d < 0 := not_le.mp hd
    have hsym_idx : (N : ℤ) - (((N / 2 : ℕ) : ℤ) + d) = (((N + 1) / 2 + d.natAbs : ℕ) : ℤ) := by
      omega
    have hanch : halfAnchor d N = (N + 1) / 2 := by simp [halfAnchor, hd]
    have hle : halfAnchor d N + d.natAbs ≤ N := by rw [hanch]; omega
    have hchoose_sym : N.choose ((N + 1) / 2) = N.choose (N / 2) := by
      rw [← Nat.choose_symm (by omega : (N + 1) / 2 ≤ N)]; congr 1; omega
    rw [← intChoose_symm N (((N / 2 : ℕ) : ℤ) + d), hsym_idx, intChoose_natCast]
    have hmul := choose_add_mul_prod N (halfAnchor d N) d.natAbs hle
    rw [hanch, hchoose_sym] at hmul
    rw [hanch]; field_simp; linarith [hmul]

/-- Local Gaussian binomial approximation at fixed integer offset `d`:
$2^{-N} \binom{N}{\lfloor N/2 \rfloor + d} / \bigl(\sqrt{\frac{2}{\pi N}}
\exp\bigl(-\frac{2((\lfloor N/2 \rfloor + d) - N/2)^2}{N}\bigr)\bigr) \to 1$ as $N \to \infty$. -/
theorem tendsto_intChoose_div_two_pow_local_gaussian (d : ℤ) :
    Tendsto (fun N : ℕ ↦
        ((intChoose N ((N / 2 : ℕ) + d) : ℝ) / (2 : ℝ) ^ N) /
          (Real.sqrt (2 / (Real.pi * N)) *
            Real.exp (-2 * (((N / 2 : ℕ) : ℝ) + (d : ℝ) - (N : ℝ) / 2) ^ 2 / N)))
      atTop (𝓝 1) := by
  have hexp_arg :
      Tendsto (fun N : ℕ ↦ -2 * (((N / 2 : ℕ) : ℝ) + (d : ℝ) - (N : ℝ) / 2) ^ 2 / N)
        atTop (𝓝 0) := by
    have hbd : ∀ᶠ N : ℕ in atTop,
        -((2 * ((|d| : ℝ) + 1) ^ 2) / (N : ℝ)) ≤
          -2 * (((N / 2 : ℕ) : ℝ) + (d : ℝ) - (N : ℝ) / 2) ^ 2 / N ∧
          -2 * (((N / 2 : ℕ) : ℝ) + (d : ℝ) - (N : ℝ) / 2) ^ 2 / N ≤ 0 := by
      refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hhalf : |((N / 2 : ℕ) : ℝ) - (N : ℝ) / 2| ≤ 1 := by
        have hr1 : 2 * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (by omega : 2 * (N / 2) ≤ N)
        have hr2 : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : N ≤ 2 * (N / 2) + 1)
        rw [abs_le]; constructor <;> linarith
      have hd_abs : |(d : ℝ)| = (|d| : ℝ) := by rw [← Int.cast_abs]
      have habs : |((N / 2 : ℕ) : ℝ) + (d : ℝ) - (N : ℝ) / 2| ≤ (|d| : ℝ) + 1 := by
        calc |((N / 2 : ℕ) : ℝ) + (d : ℝ) - (N : ℝ) / 2|
            = |(((N / 2 : ℕ) : ℝ) - (N : ℝ) / 2) + (d : ℝ)| := by ring_nf
          _ ≤ |((N / 2 : ℕ) : ℝ) - (N : ℝ) / 2| + |(d : ℝ)| := abs_add_le _ _
          _ ≤ 1 + (|d| : ℝ) := by linarith [hhalf, hd_abs]
          _ = (|d| : ℝ) + 1 := add_comm _ _
      have hsq : (((N / 2 : ℕ) : ℝ) + (d : ℝ) - (N : ℝ) / 2) ^ 2 ≤ ((|d| : ℝ) + 1) ^ 2 := by
        rw [← sq_abs]; gcongr
      exact ⟨by rw [neg_mul, neg_div, neg_le_neg_iff]; gcongr,
        by rw [neg_mul, neg_div, neg_nonpos]; positivity⟩
    have hlim0 : Tendsto (fun N : ℕ ↦ -((2 * ((|d| : ℝ) + 1) ^ 2) / (N : ℝ))) atTop (𝓝 0) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (2 * ((|d| : ℝ) + 1) ^ 2)).neg
      rwa [neg_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim0 tendsto_const_nhds
      (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)
  have hexp :
      Tendsto (fun N : ℕ ↦
          Real.exp (-2 * (((N / 2 : ℕ) : ℝ) + (d : ℝ) - (N : ℝ) / 2) ^ 2 / N))
        atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hexp_arg
  have hcomb :
      Tendsto (fun N : ℕ ↦
          ((intChoose N ((N / 2 : ℕ) + d) : ℝ) / (N.choose (N / 2) : ℝ)) *
            (((N.choose (N / 2) : ℝ) / (2 : ℝ) ^ N) / Real.sqrt (2 / (Real.pi * N))) /
            Real.exp (-2 * (((N / 2 : ℕ) : ℝ) + (d : ℝ) - (N : ℝ) / 2) ^ 2 / N))
        atTop (𝓝 (1 * 1 / 1)) :=
    ((tendsto_intChoose_div_choose_half d).mul tendsto_choose_half_div_two_pow).div hexp one_ne_zero
  rw [mul_one, div_one] at hcomb
  refine hcomb.congr' (eventually_atTop.mpr ⟨1, fun N _ ↦ ?_⟩)
  have hcb_ne : (N.choose (N / 2) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.div_le_self N 2)).ne'
  field_simp

/-- Asymptotic equivalence form of the local Gaussian binomial approximation
at fixed integer offset `d`:
$2^{-N} \binom{N}{\lfloor N/2 \rfloor + d} \sim \sqrt{\frac{2}{\pi N}}
\exp\bigl(-\frac{2((\lfloor N/2 \rfloor + d) - N/2)^2}{N}\bigr)$. -/
theorem isEquivalent_intChoose_div_two_pow_local_gaussian (d : ℤ) :
    (fun N : ℕ ↦ (intChoose N ((N / 2 : ℕ) + d) : ℝ) / (2 : ℝ) ^ N) ~[atTop]
      (fun N : ℕ ↦ Real.sqrt (2 / (Real.pi * N)) *
        Real.exp (-2 * (((N / 2 : ℕ) : ℝ) + (d : ℝ) - (N : ℝ) / 2) ^ 2 / N)) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_intChoose_div_two_pow_local_gaussian d)

private noncomputable def evenScaledSummand (n : ℕ) (j : ℤ) : ℝ :=
  ((2 * (n : ℝ)) ^ ((3 : ℝ) / 2) / (4 : ℝ) ^ n) *
    ((intChoose (2 * n) ((n : ℤ) - 3 * j) : ℝ) -
      (intChoose (2 * n) ((n : ℤ) - 3 * j - 1) : ℝ)) *
    (2 : ℝ) ^ (-3 * j ^ 2 - j)

private noncomputable def oddScaledSummand (n : ℕ) (j : ℤ) : ℝ :=
  ((2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2) / (2 * (4 : ℝ) ^ n)) *
    ((intChoose (2 * n + 1) ((n : ℤ) - 3 * j) : ℝ) -
      (intChoose (2 * n + 1) ((n : ℤ) - 3 * j - 1) : ℝ)) *
    (2 : ℝ) ^ (-3 * j ^ 2 - 2 * j)

private lemma abs_evenScaledSummand_le (n : ℕ) (j : ℤ) :
    ‖evenScaledSummand n j‖ ≤ 2 * |6 * (j : ℝ) + 1| * (2 : ℝ) ^ (-3 * j ^ 2 - j) := by
  rw [Real.norm_eq_abs, evenScaledSummand, intChoose_diff_eq]; push_cast
  have h1 : (2 * (n : ℝ) + 1 - 2 * ((n : ℝ) - 3 * (j : ℝ))) = 6 * (j : ℝ) + 1 := by ring
  have hpos_cb : |((intChoose (2 * n + 1) ((n : ℤ) - 3 * j) : ℕ) : ℝ)| =
      (intChoose (2 * n + 1) ((n : ℤ) - 3 * j) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [h1, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)),
    abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _),
    abs_div, abs_of_pos (by positivity : 0 < 2 * (n : ℝ) + 1), hpos_cb]
  have hcb_le : (intChoose (2 * n + 1) ((n : ℤ) - 3 * j) : ℝ) ≤
      2 * (4 : ℝ) ^ n / Real.sqrt (2 * (n : ℝ) + 3) := by
    have hnat : intChoose (2 * n + 1) ((n : ℤ) - 3 * j) ≤ (2 * n + 1).choose n := by
      simpa [show (2 * n + 1) / 2 = n by omega] using
        intChoose_le_choose_half (2 * n + 1) ((n : ℤ) - 3 * j)
    exact (Nat.cast_le.mpr hnat).trans (choose_two_mul_add_one_le n)
  have hrpow_le :
      (2 * (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ (2 * (n : ℝ) + 1) * Real.sqrt (2 * (n : ℝ) + 3) := by
    rw [rpow_three_halves_eq_mul_sqrt (by positivity)]; gcongr <;> linarith
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  calc _ ≤ (2 * (n : ℝ)) ^ ((3 : ℝ) / 2) / (4 : ℝ) ^ n * (|6 * (j : ℝ) + 1| / (2 * (n : ℝ) + 1) *
          (2 * (4 : ℝ) ^ n / Real.sqrt (2 * (n : ℝ) + 3))) * (2 : ℝ) ^ (-3 * j ^ 2 - j) := by gcongr
    _ = ((2 * (n : ℝ)) ^ ((3 : ℝ) / 2) / ((2 * (n : ℝ) + 1) * Real.sqrt (2 * (n : ℝ) + 3))) *
          (2 * |6 * (j : ℝ) + 1| * (2 : ℝ) ^ (-3 * j ^ 2 - j)) := by field_simp
    _ ≤ 1 * (2 * |6 * (j : ℝ) + 1| * (2 : ℝ) ^ (-3 * j ^ 2 - j)) := by
        gcongr; rwa [div_le_one (by positivity)]
    _ = 2 * |6 * (j : ℝ) + 1| * (2 : ℝ) ^ (-3 * j ^ 2 - j) := one_mul _

private lemma abs_oddScaledSummand_le (n : ℕ) (j : ℤ) :
    ‖oddScaledSummand n j‖ ≤ 2 * |6 * (j : ℝ) + 2| * (2 : ℝ) ^ (-3 * j ^ 2 - 2 * j) := by
  rw [Real.norm_eq_abs, oddScaledSummand, intChoose_diff_eq]; push_cast
  have h1 : (2 * (n : ℝ) + 1 + 1 - 2 * ((n : ℝ) - 3 * (j : ℝ))) = 6 * (j : ℝ) + 2 := by ring
  have h2 : (2 * (n : ℝ) + 1 + 1) = 2 * (n : ℝ) + 2 := by ring
  have hpos_cb : |((intChoose (2 * n + 2) ((n : ℤ) - 3 * j) : ℕ) : ℝ)| =
      (intChoose (2 * n + 2) ((n : ℤ) - 3 * j) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [h1, h2, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)),
    abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _),
    abs_div, abs_of_pos (by positivity : 0 < 2 * (n : ℝ) + 2), hpos_cb]
  have hcb_le : (intChoose (2 * n + 2) ((n : ℤ) - 3 * j) : ℝ) ≤
      4 * (4 : ℝ) ^ n / Real.sqrt (2 * (n : ℝ) + 3) := by
    have hnat : intChoose (2 * n + 2) ((n : ℤ) - 3 * j) ≤ Nat.centralBinom (n + 1) := by
      simpa [Nat.centralBinom_eq_two_mul_choose, show (2 * n + 2) / 2 = n + 1 by omega,
        show 2 * (n + 1) = 2 * n + 2 by omega] using
        intChoose_le_choose_half (2 * n + 2) ((n : ℤ) - 3 * j)
    have hrhs : (4 : ℝ) ^ (n + 1) / Real.sqrt (2 * ((n + 1 : ℕ) : ℝ) + 1) =
        4 * (4 : ℝ) ^ n / Real.sqrt (2 * (n : ℝ) + 3) := by push_cast; rw [pow_succ]; ring_nf
    exact (Nat.cast_le.mpr hnat).trans ((centralBinom_le_four_pow_div_sqrt (n + 1)).trans_eq hrhs)
  have hrpow_le :
      (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ (2 * (n : ℝ) + 2) * Real.sqrt (2 * (n : ℝ) + 3) := by
    rw [rpow_three_halves_eq_mul_sqrt (by positivity)]; gcongr <;> linarith
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  calc _ ≤ (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2) / (2 * (4 : ℝ) ^ n) *
          (|6 * (j : ℝ) + 2| / (2 * (n : ℝ) + 2) *
            (4 * (4 : ℝ) ^ n / Real.sqrt (2 * (n : ℝ) + 3))) *
          (2 : ℝ) ^ (-3 * j ^ 2 - 2 * j) := by gcongr
    _ = ((2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2) / ((2 * (n : ℝ) + 2) * Real.sqrt (2 * (n : ℝ) + 3))) *
          (2 * |6 * (j : ℝ) + 2| * (2 : ℝ) ^ (-3 * j ^ 2 - 2 * j)) := by field_simp; ring
    _ ≤ 1 * (2 * |6 * (j : ℝ) + 2| * (2 : ℝ) ^ (-3 * j ^ 2 - 2 * j)) := by
        gcongr; rwa [div_le_one (by positivity)]
    _ = 2 * |6 * (j : ℝ) + 2| * (2 : ℝ) ^ (-3 * j ^ 2 - 2 * j) := one_mul _

private lemma summable_even_bound :
    Summable fun j : ℤ ↦ 2 * |6 * (j : ℝ) + 1| * (2 : ℝ) ^ (-3 * j ^ 2 - j) := by
  refine (summable_half_pow_natAbs 32).of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
  have h := abs_evenThetaSummand_le j
  rw [evenThetaSummand_def, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)] at h
  linarith

private lemma summable_odd_bound :
    Summable fun j : ℤ ↦ 2 * |6 * (j : ℝ) + 2| * (2 : ℝ) ^ (-3 * j ^ 2 - 2 * j) := by
  refine (summable_half_pow_natAbs 64).of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
  have h := abs_oddThetaSummand_le j
  rw [oddThetaSummand_def, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)] at h
  linarith

private lemma tendsto_evenScaledSummand (j : ℤ) :
    Tendsto (fun n : ℕ ↦ evenScaledSummand n j) atTop
      (𝓝 ((2 : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt Real.pi * evenThetaSummand j)) := by
  have hsqrt_n : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp (tendsto_natCast_div_add_atTop (1 : ℝ))
  have hpref : Tendsto (fun n : ℕ ↦
      (2 : ℝ) ^ ((3 : ℝ) / 2) * ((n : ℝ) / (2 * (n : ℝ) + 1)) * Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 / 2) * 1)) :=
    (tendsto_const_nhds.mul Stirling.tendsto_self_div_two_mul_self_add_one).mul hsqrt_n
  have hchoose_ratio : Tendsto (fun n : ℕ ↦
      (intChoose (2 * n + 1) (((2 * n + 1) / 2 : ℕ) + (-3 * j)) : ℝ) /
        ((2 * n + 1).choose ((2 * n + 1) / 2) : ℝ)) atTop (𝓝 1) :=
    (tendsto_intChoose_div_choose_half (-3 * j)).comp (tendsto_two_mul_add 1)
  have hcb_shift : Tendsto (fun n : ℕ ↦
      2 * ((Nat.centralBinom (n + 1) : ℝ) * Real.sqrt (n + 1) / (4 : ℝ) ^ (n + 1)))
      atTop (𝓝 (2 * (1 / Real.sqrt Real.pi))) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      tendsto_const_nhds.mul
        (tendsto_centralBinom_mul_sqrt_div_four_pow.comp (tendsto_add_atTop_nat 1))
  have hprod := ((hpref.mul hchoose_ratio).mul hcb_shift).mul
    (tendsto_const_nhds (x := evenThetaSummand j))
  rw [show ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 / 2) * 1) * 1 * (2 * (1 / Real.sqrt Real.pi)) *
      evenThetaSummand j = (2 : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt Real.pi * evenThetaSummand j
    by ring] at hprod
  refine hprod.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
  dsimp only; simp_rw [show (2 * n + 1) / 2 = n by omega]
  rw [evenScaledSummand, intChoose_diff_eq, evenThetaSummand_def]; push_cast
  have hcb_eq : ((2 * n + 1).choose n : ℝ) = (Nat.centralBinom (n + 1) : ℝ) / 2 := by
    have hr : 2 * ((2 * n + 1).choose n : ℝ) = (Nat.centralBinom (n + 1) : ℝ) := by
      exact_mod_cast choose_two_mul_add_one_eq_centralBinom_succ n
    linarith
  have hrpow :
      (2 * (n : ℝ)) ^ ((3 : ℝ) / 2) = (2 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg n),
      rpow_three_halves_eq_mul_sqrt (Nat.cast_nonneg n), mul_assoc]
  rw [show (n : ℤ) + (-3 * j) = (n : ℤ) - 3 * j by ring, hcb_eq,
    show (2 * (n : ℝ) + 1 - 2 * ((n : ℝ) - 3 * (j : ℝ))) = 6 * (j : ℝ) + 1 by ring,
    hrpow, Real.sqrt_div (Nat.cast_nonneg n), pow_succ' (4 : ℝ) n]
  have hcb_ne : (Nat.centralBinom (n + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero _)
  have hsq_ne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp; ring

private lemma tendsto_oddScaledSummand (j : ℤ) :
    Tendsto (fun n : ℕ ↦ oddScaledSummand n j) atTop
      (𝓝 (2 * Real.sqrt 2 / Real.sqrt Real.pi * oddThetaSummand j)) := by
  have hratio_n : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (2 * (n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds))
    rw [sub_zero] at h1; refine h1.congr fun n ↦ ?_
    have hden : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp; ring
  have hsqrt_2 : Tendsto (fun n : ℕ ↦ Real.sqrt ((2 * (n : ℝ) + 1) / ((n : ℝ) + 1)))
      atTop (𝓝 (Real.sqrt 2)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 2) := by
      have h1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (2 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [sub_zero] at h1; refine h1.congr fun n ↦ ?_
      have hden : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    simpa only [Function.comp_def] using (Real.continuous_sqrt.tendsto 2).comp hdiv
  have hpref : Tendsto (fun n : ℕ ↦
      2 * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) *
        Real.sqrt ((2 * (n : ℝ) + 1) / ((n : ℝ) + 1))) atTop (𝓝 (2 * 1 * Real.sqrt 2)) :=
    (tendsto_const_nhds.mul hratio_n).mul hsqrt_2
  have hchoose_ratio : Tendsto (fun n : ℕ ↦
      (intChoose (2 * n + 2) (((2 * n + 2) / 2 : ℕ) + (-3 * j - 1)) : ℝ) /
        ((2 * n + 2).choose ((2 * n + 2) / 2) : ℝ)) atTop (𝓝 1) :=
    (tendsto_intChoose_div_choose_half (-3 * j - 1)).comp (tendsto_two_mul_add 2)
  have hcb_shift : Tendsto (fun n : ℕ ↦
      (Nat.centralBinom (n + 1) : ℝ) * Real.sqrt (n + 1) / (4 : ℝ) ^ (n + 1))
      atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      tendsto_centralBinom_mul_sqrt_div_four_pow.comp (tendsto_add_atTop_nat 1)
  have hprod := ((hpref.mul hchoose_ratio).mul hcb_shift).mul
    (tendsto_const_nhds (x := oddThetaSummand j))
  rw [show (2 * 1 * Real.sqrt 2) * 1 * (1 / Real.sqrt Real.pi) * oddThetaSummand j =
      2 * Real.sqrt 2 / Real.sqrt Real.pi * oddThetaSummand j by ring] at hprod
  refine hprod.congr fun n ↦ ?_
  simp_rw [show (2 * n + 2) / 2 = n + 1 by omega]
  rw [oddScaledSummand, intChoose_diff_eq, oddThetaSummand_def]
  have hcb_eq : (2 * n + 2).choose (n + 1) = Nat.centralBinom (n + 1) := by
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1) = 2 * n + 2 by omega]
  rw [hcb_eq, show ((n + 1 : ℕ) : ℤ) + (-3 * j - 1) = (n : ℤ) - 3 * j by omega]
  push_cast
  rw [show (2 * (n : ℝ) + 1 + 1 - 2 * ((n : ℝ) - 3 * (j : ℝ))) = 6 * (j : ℝ) + 2 by ring,
    show 2 * (n : ℝ) + 1 + 1 = 2 * (n : ℝ) + 2 by ring,
    rpow_three_halves_eq_mul_sqrt (by positivity), Real.sqrt_div (by positivity),
    pow_succ' (4 : ℝ) n]
  have hcb_ne : (Nat.centralBinom (n + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero _)
  have hsq_ne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp; ring

private lemma tendsto_tsum_evenScaledSummand :
    Tendsto (fun n : ℕ ↦ ∑' j : ℤ, evenScaledSummand n j) atTop (𝓝 alphaConst) := by
  have hlim := tendsto_tsum_of_dominated_convergence summable_even_bound
    tendsto_evenScaledSummand (Eventually.of_forall abs_evenScaledSummand_le)
  simpa only [tsum_mul_left, ← alphaConst_def] using hlim

private lemma tendsto_tsum_oddScaledSummand :
    Tendsto (fun n : ℕ ↦ ∑' j : ℤ, oddScaledSummand n j) atTop (𝓝 betaConst) := by
  have hlim := tendsto_tsum_of_dominated_convergence summable_odd_bound
    tendsto_oddScaledSummand (Eventually.of_forall abs_oddScaledSummand_le)
  simpa only [tsum_mul_left, ← betaConst_def] using hlim

end LocalBinomialAndTannery

section Theorem3AndDensity

/-- Even-dimension normalized asymptotic:
$\frac{2^{-n^2} |\mathcal{B}_{2n}|}{2^{2n} / (2n)^{3/2}} \to \alpha$ as $n \to \infty$. -/
theorem tendsto_card_upperSqZeroFinset_even_normalized :
    Tendsto (fun n : ℕ ↦
        ((2 : ℝ) ^ (-(n : ℤ) ^ 2) * ((upperSqZeroFinset (2 * n)).card : ℝ)) /
          ((2 : ℝ) ^ (2 * n) / (2 * (n : ℝ)) ^ ((3 : ℝ) / 2)))
      atTop (𝓝 alphaConst) := by
  refine tendsto_tsum_evenScaledSummand.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
  dsimp only; rw [card_upperSqZeroFinset_even]
  set S : ℝ := ∑' j : ℤ, ((intChoose (2 * n) ((n : ℤ) - 3 * j) : ℤ) -
    (intChoose (2 * n) ((n : ℤ) - 3 * j - 1) : ℤ) : ℝ) *
    (2 : ℝ) ^ ((n : ℤ) ^ 2 - 3 * j ^ 2 - j)
  have hmul :
      ((2 : ℝ) ^ (-(n : ℤ) ^ 2) * S) / ((2 : ℝ) ^ (2 * n) / (2 * (n : ℝ)) ^ ((3 : ℝ) / 2)) =
        ((2 * (n : ℝ)) ^ ((3 : ℝ) / 2) / (4 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ) ^ 2)) * S := by
    have h2n : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
    rw [h2n, div_div_eq_mul_div]; ring
  rw [hmul, ← tsum_mul_left]; refine tsum_congr fun j ↦ ?_; rw [evenScaledSummand]
  have hcast : ((intChoose (2 * n) ((n : ℤ) - 3 * j) : ℤ) -
      (intChoose (2 * n) ((n : ℤ) - 3 * j - 1) : ℤ) : ℝ) =
      (intChoose (2 * n) ((n : ℤ) - 3 * j) : ℝ) -
        (intChoose (2 * n) ((n : ℤ) - 3 * j - 1) : ℝ) := by push_cast; rfl
  have hexp : (2 : ℝ) ^ (-(n : ℤ) ^ 2) * (2 : ℝ) ^ ((n : ℤ) ^ 2 - 3 * j ^ 2 - j) =
      (2 : ℝ) ^ (-3 * j ^ 2 - j) := by rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  rw [hcast, ← hexp]; ring

/-- Even-dimension ratio asymptotic:
$\frac{|\mathcal{B}_{2n}|}{2^{(2n)^2/4 + 2n} / (2n)^{3/2}} \to \alpha$ as $n \to \infty$. -/
theorem tendsto_card_upperSqZeroFinset_even_div :
    Tendsto (fun n : ℕ ↦
        ((upperSqZeroFinset (2 * n)).card : ℝ) /
          ((2 : ℝ) ^ (((2 * n : ℕ) : ℝ) ^ 2 / 4 + ((2 * n : ℕ) : ℝ)) /
            ((2 * n : ℕ) : ℝ) ^ ((3 : ℝ) / 2)))
      atTop (𝓝 alphaConst) := by
  refine tendsto_card_upperSqZeroFinset_even_normalized.congr'
    (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
  dsimp only
  have hpow : (2 : ℝ) ^ (((2 * n : ℕ) : ℝ) ^ 2 / 4 + ((2 * n : ℕ) : ℝ)) =
      (2 : ℝ) ^ ((n : ℤ) ^ 2) * (2 : ℝ) ^ (2 * n) := by
    have hexp : (((2 * n : ℕ) : ℝ) ^ 2 / 4 + ((2 * n : ℕ) : ℝ)) =
        (((n : ℤ) ^ 2 + 2 * (n : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_intCast, zpow_add₀ (by norm_num),
      show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) from by push_cast; rfl, zpow_natCast]
  rw [hpow, Nat.cast_mul, Nat.cast_ofNat, zpow_neg 2 ((n : ℤ) ^ 2)]
  have hne1 : (2 : ℝ) ^ ((n : ℤ) ^ 2) ≠ 0 := (zpow_pos (by norm_num) _).ne'
  have hne2 : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
  field_simp

/-- Odd-dimension normalized asymptotic:
$\frac{2^{-(n^2 + n)} |\mathcal{B}_{2n+1}|}{2^{2n+1} / (2n+1)^{3/2}} \to \beta$
as $n \to \infty$. -/
theorem tendsto_card_upperSqZeroFinset_odd_normalized :
    Tendsto (fun n : ℕ ↦
        ((2 : ℝ) ^ (-((n : ℤ) ^ 2 + n)) * ((upperSqZeroFinset (2 * n + 1)).card : ℝ)) /
          ((2 : ℝ) ^ (2 * n + 1) / (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2)))
      atTop (𝓝 betaConst) := by
  refine tendsto_tsum_oddScaledSummand.congr fun n ↦ ?_
  rw [card_upperSqZeroFinset_odd]
  set S : ℝ := ∑' j : ℤ, ((intChoose (2 * n + 1) ((n : ℤ) - 3 * j) : ℤ) -
    (intChoose (2 * n + 1) ((n : ℤ) - 3 * j - 1) : ℤ) : ℝ) *
    (2 : ℝ) ^ ((n : ℤ) ^ 2 + (n : ℤ) - 3 * j ^ 2 - 2 * j)
  have hmul : ((2 : ℝ) ^ (-((n : ℤ) ^ 2 + n)) * S) /
      ((2 : ℝ) ^ (2 * n + 1) / (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2)) =
        ((2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2) / (2 * (4 : ℝ) ^ n) *
          (2 : ℝ) ^ (-((n : ℤ) ^ 2 + n))) * S := by
    have h2n1 : (2 : ℝ) ^ (2 * n + 1) = 2 * (4 : ℝ) ^ n := by rw [pow_succ', pow_mul]; norm_num
    rw [h2n1, div_div_eq_mul_div]; ring
  rw [hmul, ← tsum_mul_left]; refine tsum_congr fun j ↦ ?_; rw [oddScaledSummand]
  have hcast : ((intChoose (2 * n + 1) ((n : ℤ) - 3 * j) : ℤ) -
      (intChoose (2 * n + 1) ((n : ℤ) - 3 * j - 1) : ℤ) : ℝ) =
      (intChoose (2 * n + 1) ((n : ℤ) - 3 * j) : ℝ) -
        (intChoose (2 * n + 1) ((n : ℤ) - 3 * j - 1) : ℝ) := by push_cast; rfl
  have hexp :
      (2 : ℝ) ^ (-((n : ℤ) ^ 2 + n)) * (2 : ℝ) ^ ((n : ℤ) ^ 2 + (n : ℤ) - 3 * j ^ 2 - 2 * j) =
        (2 : ℝ) ^ (-3 * j ^ 2 - 2 * j) := by rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  rw [hcast, ← hexp]; ring

/-- Odd-dimension ratio asymptotic in unified scaling:
$\frac{|\mathcal{B}_{2n+1}|}{2^{(2n+1)^2/4 + 2n + 1} / (2n+1)^{3/2}} \to \beta'$
as $n \to \infty$. -/
theorem tendsto_card_upperSqZeroFinset_odd_div :
    Tendsto (fun n : ℕ ↦
        ((upperSqZeroFinset (2 * n + 1)).card : ℝ) /
          ((2 : ℝ) ^ (((2 * n + 1 : ℕ) : ℝ) ^ 2 / 4 + ((2 * n + 1 : ℕ) : ℝ)) /
            ((2 * n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)))
      atTop (𝓝 betaPrimeConst) := by
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(1 : ℝ) / 4) *
      (((2 : ℝ) ^ (-((n : ℤ) ^ 2 + n)) * ((upperSqZeroFinset (2 * n + 1)).card : ℝ)) /
        ((2 : ℝ) ^ (2 * n + 1) / (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2))))
      atTop (𝓝 ((2 : ℝ) ^ (-(1 : ℝ) / 4) * betaConst)) :=
    tendsto_const_nhds.mul tendsto_card_upperSqZeroFinset_odd_normalized
  rw [← betaPrimeConst_eq] at hlim
  refine hlim.congr fun n ↦ ?_
  have hexp : (((2 * n + 1 : ℕ) : ℝ) ^ 2 / 4 + ((2 * n + 1 : ℕ) : ℝ)) =
      ((((n : ℤ) ^ 2 + (n : ℤ)) + ((2 * n + 1 : ℕ) : ℤ) : ℤ) : ℝ) + (1 : ℝ) / 4 := by
    push_cast; ring
  have hpow : (2 : ℝ) ^ (((2 * n + 1 : ℕ) : ℝ) ^ 2 / 4 + ((2 * n + 1 : ℕ) : ℝ)) =
      (2 : ℝ) ^ ((n : ℤ) ^ 2 + (n : ℤ)) * (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [hexp, Real.rpow_add (by norm_num), Real.rpow_intCast, zpow_add₀ (by norm_num), zpow_natCast]
  rw [hpow, show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg (by norm_num),
    zpow_neg 2 _, show ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 by push_cast; ring]
  have hne1 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hne2 : (2 : ℝ) ^ ((n : ℤ) ^ 2 + (n : ℤ)) ≠ 0 := (zpow_pos (by norm_num) _).ne'
  have hne3 : (2 : ℝ) ^ (2 * n + 1) ≠ 0 := by positivity
  field_simp

/-- The leading asymptotic term $\frac{2^{n^2/4 + n}}{n^{3/2}} c_n$, where $c_n = \alpha$ if
$n$ is even and $c_n = \beta'$ if $n$ is odd. -/
noncomputable def asymptoticLeadTerm (n : ℕ) : ℝ :=
  ((2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 + (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) *
    (if Even n then alphaConst else betaPrimeConst)

/-- Definitional unfolding lemma for `asymptoticLeadTerm`. -/
theorem asymptoticLeadTerm_def (n : ℕ) :
    asymptoticLeadTerm n =
      ((2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 + (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) *
        (if Even n then alphaConst else betaPrimeConst) := rfl

private lemma asymptoticLeadTerm_pos {n : ℕ} (hn : 1 ≤ n) : 0 < asymptoticLeadTerm n := by
  rw [asymptoticLeadTerm_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hconst : 0 < if Even n then alphaConst else betaPrimeConst := by
    split_ifs <;> [exact alphaConst_pos; exact betaPrimeConst_pos]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos hn_pos _)) hconst

/-- Ratio limit form of the main asymptotic estimate:
$\frac{|\mathcal{B}_n|}{\mathrm{asymptoticLeadTerm}(n)} \to 1$ as $n \to \infty$. -/
theorem tendsto_card_upperSqZeroFinset_div_asymptoticLeadTerm :
    Tendsto (fun n : ℕ ↦ ((upperSqZeroFinset n).card : ℝ) / asymptoticLeadTerm n)
      atTop (𝓝 1) := by
  refine tendsto_atTop_of_even_odd ?_ ?_
  · have heven : Tendsto (fun m : ℕ ↦ ((upperSqZeroFinset (2 * m)).card : ℝ) /
        ((2 : ℝ) ^ (((2 * m : ℕ) : ℝ) ^ 2 / 4 + ((2 * m : ℕ) : ℝ)) /
          ((2 * m : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) / alphaConst)
        atTop (𝓝 (alphaConst / alphaConst)) :=
      tendsto_card_upperSqZeroFinset_even_div.div tendsto_const_nhds alphaConst_pos.ne'
    rw [div_self alphaConst_pos.ne'] at heven
    refine heven.congr' (eventually_atTop.mpr ⟨1, fun m _ ↦ ?_⟩)
    dsimp only; have hev : Even (2 * m) := even_two.mul_right m
    simp only [asymptoticLeadTerm_def, hev, ↓reduceIte]; ring
  · have hodd : Tendsto (fun m : ℕ ↦ ((upperSqZeroFinset (2 * m + 1)).card : ℝ) /
        ((2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) ^ 2 / 4 + ((2 * m + 1 : ℕ) : ℝ)) /
          ((2 * m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) / betaPrimeConst)
        atTop (𝓝 (betaPrimeConst / betaPrimeConst)) :=
      tendsto_card_upperSqZeroFinset_odd_div.div tendsto_const_nhds betaPrimeConst_pos.ne'
    rw [div_self betaPrimeConst_pos.ne'] at hodd
    refine hodd.congr fun m ↦ ?_
    have hno : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
    simp only [asymptoticLeadTerm_def, hno, ↓reduceIte]; ring

/-- Asymptotic equivalence for $\mathcal{B}_n$:
$|\mathcal{B}_n| \sim \frac{2^{n^2/4 + n}}{n^{3/2}} (\alpha \text{ or } \beta')$
as $n \to \infty$. -/
theorem isEquivalent_card_upperSqZeroFinset_asymptoticLeadTerm :
    (fun n : ℕ ↦ ((upperSqZeroFinset n).card : ℝ)) ~[atTop] asymptoticLeadTerm :=
  Asymptotics.isEquivalent_of_tendsto_one tendsto_card_upperSqZeroFinset_div_asymptoticLeadTerm

/-- Asymptotic equivalence for $\mathcal{C}_n$:
$|\mathcal{C}_n| \sim \frac{2^{n^2/4 + n}}{n^{3/2}} (\alpha \text{ or } \beta')$
as $n \to \infty$. -/
theorem isEquivalent_card_choleskyZeroFinset_asymptoticLeadTerm :
    (fun n : ℕ ↦ ((choleskyZeroFinset n).card : ℝ)) ~[atTop] asymptoticLeadTerm := by
  refine isEquivalent_card_upperSqZeroFinset_asymptoticLeadTerm.congr_left ?_
  filter_upwards with n; exact_mod_cast card_upperSqZeroFinset_eq_card_choleskyZeroFinset n

/-- Asymptotic equivalence for $\mathcal{A}_n$:
$|\mathcal{A}_n| \sim \frac{2^{n^2/4 + n}}{n^{3/2}} (\alpha \text{ or } \beta')$
as $n \to \infty$. -/
theorem isEquivalent_card_upperInvolutionFinset_asymptoticLeadTerm :
    (fun n : ℕ ↦ ((upperInvolutionFinset n).card : ℝ)) ~[atTop] asymptoticLeadTerm := by
  refine isEquivalent_card_upperSqZeroFinset_asymptoticLeadTerm.congr_left ?_
  filter_upwards with n
  exact_mod_cast (card_upperInvolutionFinset_eq_card_upperSqZeroFinset n).symm

/-- Explicit $1 + o(1)$ asymptotic decomposition for $n \ge 1$: there exists `err : ℕ → ℝ`
with `err n → 0` such that for all `n ≥ 1`, $|\mathcal{B}_n| = (1 + \mathrm{err}(n))
\frac{2^{n^2/4 + n}}{n^{3/2}} (\alpha \text{ or } \beta')$. -/
theorem theorem3_asymptotic_decomposition :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n →
        ((upperSqZeroFinset n).card : ℝ) =
          (1 + err n) * ((2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 + (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) *
            (if Even n then alphaConst else betaPrimeConst) := by
  refine ⟨fun n ↦ ((upperSqZeroFinset n).card : ℝ) / asymptoticLeadTerm n - 1, ?_, fun n hn ↦ ?_⟩
  · simpa only [sub_self] using
      tendsto_card_upperSqZeroFinset_div_asymptoticLeadTerm.sub
        (tendsto_const_nhds (x := (1 : ℝ)))
  · have hpos : asymptoticLeadTerm n ≠ 0 := (asymptoticLeadTerm_pos hn).ne'
    rw [mul_assoc, ← asymptoticLeadTerm_def]; field_simp; ring

/-- Exact count of $n \times n$ upper-triangular binary matrices:
$|\mathcal{U}_n| = 2^{n(n+1)/2}$. -/
theorem card_upperTriFinset (n : ℕ) : (upperTriFinset n).card = 2 ^ (n * (n + 1) / 2) := by
  classical
  let s_le : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let s_lt : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let s_gt : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  let s_eq : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 = p.2
  let e : upperTriFinset n ≃ (s_le → ZMod 2) :=
    { toFun := fun U p ↦ U.1 p.1.1 p.1.2
      invFun := fun g ↦
        ⟨Matrix.of fun i j ↦
            if h : i ≤ j then g ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩ else 0,
          mem_upperTriFinset.mpr fun i j hij ↦ by
            have hnot : ¬ i ≤ j := not_le.mpr hij; simp [hnot]⟩
      left_inv := fun U ↦ Subtype.ext (by
        ext i j; by_cases h : i ≤ j
        · simp [h]
        · simp [h, (mem_upperTriFinset.mp U.2) (not_le.mp h)])
      right_inv := fun g ↦ by ext ⟨⟨i, j⟩, hp⟩; simp [(Finset.mem_filter.mp hp).2] }
  have hcard_tri : (upperTriFinset n).card = 2 ^ s_le.card := by
    rw [← Fintype.card_coe (upperTriFinset n), Fintype.card_congr e, Fintype.card_fun,
      ZMod.card, Fintype.card_coe]
  have hpart1 : s_le.card + s_gt.card = n * n := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n))) (p := fun p ↦ p.1 ≤ p.2)
    have hgt : (Finset.univ.filter fun p : Fin n × Fin n ↦ ¬p.1 ≤ p.2) = s_gt := by
      ext p; simp [s_gt, not_le]
    rw [hgt, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h; exact h
  have hlt_gt : s_lt.card = s_gt.card := by
    refine Finset.card_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap)
      (fun _ hp ↦ by
        simp only [s_lt, s_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (fun _ hp ↦ by
        simp only [s_lt, s_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hpart2 : s_eq.card + s_lt.card = s_le.card := by
    have h := Finset.card_filter_add_card_filter_not (s := s_le) (p := fun p ↦ p.1 = p.2)
    have h1 : s_le.filter (fun p ↦ p.1 = p.2) = s_eq := by
      ext p; simp only [s_le, s_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨le_of_eq h, h⟩⟩
    have h2 : s_le.filter (fun p ↦ ¬p.1 = p.2) = s_lt := by
      ext p; simp only [s_le, s_lt, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne, fun hlt ↦ ⟨hlt.le, hlt.ne⟩⟩
    rw [h1, h2] at h; exact h
  have heq_card : s_eq.card = n := by
    refine (Finset.card_bij' (fun p _ ↦ p.1) (fun i _ ↦ (i, i))
      (fun _ _ ↦ Finset.mem_univ _) (fun i _ ↦ by simp [s_eq])
      (fun p hp ↦ by
        simp only [s_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp; ext <;> simp [hp])
      (fun _ _ ↦ rfl)).trans (Finset.card_fin n)
  have hs_le : 2 * s_le.card = n * (n + 1) := by
    rw [show n * (n + 1) = n * n + n by ring]; omega
  rw [hcard_tri, ← hs_le, Nat.mul_div_right _ zero_lt_two]

private lemma tendsto_card_upperSqZeroFinset_div_zero_of_exp_bound
    {D : ℕ → ℝ} {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    (hexp : ∀ n : ℕ, N₀ ≤ n →
      (0 : ℝ) < D n ∧ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 + (n : ℝ)) / D n ≤ (1 / 2 : ℝ) ^ n) :
    Tendsto (fun n : ℕ ↦ ((upperSqZeroFinset n).card : ℝ) / D n) atTop (𝓝 0) := by
  have hlead : Tendsto (fun n : ℕ ↦ asymptoticLeadTerm n / D n) atTop (𝓝 0) := by
    let C : ℝ := max alphaConst betaPrimeConst
    have hC_pos : 0 < C := lt_max_of_lt_left alphaConst_pos
    have hbd : ∀ᶠ n : ℕ in atTop,
        0 ≤ asymptoticLeadTerm n / D n ∧ asymptoticLeadTerm n / D n ≤ C * (1 / 2 : ℝ) ^ n := by
      refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
      obtain ⟨hD_pos, hdiv_le⟩ := hexp n hn
      refine ⟨div_nonneg (asymptoticLeadTerm_pos (by omega)).le hD_pos.le, ?_⟩
      rw [asymptoticLeadTerm_def]
      have hc_le : (if Even n then alphaConst else betaPrimeConst) ≤ C := by
        split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
      have hden_ge : 1 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      have hc_nonneg : 0 ≤ (if Even n then alphaConst else betaPrimeConst) := by
        split_ifs <;> [exact alphaConst_pos.le; exact betaPrimeConst_pos.le]
      calc ((2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 + (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) *
            (if Even n then alphaConst else betaPrimeConst) / D n
          = ((2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 + (n : ℝ)) / D n) *
              ((if Even n then alphaConst else betaPrimeConst) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
              ring
        _ ≤ (1 / 2 : ℝ) ^ n * (C / 1) := by gcongr
        _ = C * (1 / 2 : ℝ) ^ n := by ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
  have hprod : Tendsto (fun n : ℕ ↦
      (((upperSqZeroFinset n).card : ℝ) / asymptoticLeadTerm n) * (asymptoticLeadTerm n / D n))
      atTop (𝓝 (1 * 0)) := tendsto_card_upperSqZeroFinset_div_asymptoticLeadTerm.mul hlead
  rw [mul_zero] at hprod
  refine hprod.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hne : asymptoticLeadTerm n ≠ 0 := (asymptoticLeadTerm_pos hn).ne'
  field_simp

/-- Vanishing density of $|\mathcal{B}_n|$ among all $2^{n^2}$ binary $n \times n$ matrices
as $n \to \infty$. -/
theorem tendsto_card_upperSqZeroFinset_div_two_pow_sq :
    Tendsto (fun n : ℕ ↦ ((upperSqZeroFinset n).card : ℝ) / (2 : ℝ) ^ (n ^ 2))
      atTop (𝓝 0) := by
  refine tendsto_card_upperSqZeroFinset_div_zero_of_exp_bound (N₀ := 3) (by omega) fun n hn ↦ ?_
  refine ⟨by positivity, ?_⟩
  rw [← Real.rpow_natCast (2 : ℝ) (n ^ 2), ← Real.rpow_sub (by norm_num)]
  have hexp_le : (n : ℝ) ^ 2 / 4 + (n : ℝ) - ((n ^ 2 : ℕ) : ℝ) ≤ -(n : ℝ) := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hprod : (0 : ℝ) ≤ (n : ℝ) * (3 * (n : ℝ) - 8) := mul_nonneg (by positivity) (by linarith)
    push_cast; linarith
  calc (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 + (n : ℝ) - ((n ^ 2 : ℕ) : ℝ))
      ≤ (2 : ℝ) ^ (-(n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    _ = (1 / 2 : ℝ) ^ n := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, one_div]

/-- Vanishing density of $|\mathcal{B}_n|$ among all $2^{n(n+1)/2}$ upper-triangular binary
$n \times n$ matrices as $n \to \infty$. -/
theorem tendsto_card_upperSqZeroFinset_div_card_upperTriFinset :
    Tendsto (fun n : ℕ ↦ ((upperSqZeroFinset n).card : ℝ) / ((upperTriFinset n).card : ℝ))
      atTop (𝓝 0) := by
  refine tendsto_card_upperSqZeroFinset_div_zero_of_exp_bound (N₀ := 7) (by omega) fun n hn ↦ ?_
  rw [card_upperTriFinset, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨by positivity, ?_⟩
  have hdiv_ge : ((n : ℝ) * ((n : ℝ) + 1) - 1) / 2 ≤ ((n * (n + 1) / 2 : ℕ) : ℝ) := by
    have hr : ((n * (n + 1) : ℕ) : ℝ) ≤ 2 * ((n * (n + 1) / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : n * (n + 1) ≤ 2 * (n * (n + 1) / 2) + 1)
    push_cast at hr ⊢; linarith
  have hexp_le : (n : ℝ) ^ 2 / 4 + (n : ℝ) - ((n * (n + 1) / 2 : ℕ) : ℝ) ≤ -(n : ℝ) := by
    have hn7 : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpoly : (n : ℝ) ^ 2 / 4 + (n : ℝ) - ((n : ℝ) * ((n : ℝ) + 1) - 1) / 2 ≤ -(n : ℝ) := by
      nlinarith
    linarith [hdiv_ge, hpoly]
  rw [← Real.rpow_natCast (2 : ℝ) (n * (n + 1) / 2), ← Real.rpow_sub (by norm_num)]
  calc (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 + (n : ℝ) - ((n * (n + 1) / 2 : ℕ) : ℝ))
      ≤ (2 : ℝ) ^ (-(n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    _ = (1 / 2 : ℝ) ^ n := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, one_div]

end Theorem3AndDensity

end Papers.arxiv_2512_12496
