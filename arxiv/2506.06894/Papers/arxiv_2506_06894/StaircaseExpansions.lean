module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, "Proof of a
   conjecture by Starr and log-concavity for random commuting permutations", arXiv:2506.06894 (v1),
   https://arxiv.org/abs/2506.06894v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.PoincareComposition
public import Papers.arxiv_2506_06894.Defs
public import Papers.arxiv_2506_06894.StaircaseZ

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Specializations and Poincaré Expansions of Descending-Staircase Series

This module specializes the complete asymptotic expansion of $Z_m^{[\ell]}(t)$ as $t \to 0^+$ to
$Z_\ell^{[\ell]}(t)$ and $Z_{\ell-1}^{[\ell]}(t)$, proves the vanishing of all higher terms via
the trivial zeros $\zeta(-2(k+1)) = 0$, establishes all-orders Poincaré expansions for the scaled
functions $U_\ell(t)$, $V_\ell(t)$, and saddle-point ratio $h_\ell(t)$ ($\ell \ge 4$), and
derives the small-$t$ limits $h_\ell(t) / t \to 1$, $t^{\ell+1} Z_{\ell+1}^{[\ell]}(t) \to
\ell \mathcal{K}_\ell$, and $t^{\ell+2} Z_{\ell+2}^{[\ell]}(t) \to \ell(\ell + 1)\mathcal{K}_\ell$
from Abdelmalek Abdesselam, *Proof of a conjecture by Starr and log-concavity for random commuting
permutations* (`arXiv:2506.06894v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_06894.coeff_pow_eq_sum_piFinset`: composition-index formula for
  `PowerSeries.coeff n (PowerSeries.mk d ^ k)` when `d 0 = 0`.
- `Papers.arxiv_2506_06894.staircaseZCoeff_self_eq`,
  `Papers.arxiv_2506_06894.staircaseZ_self_expansion_high`,
  `Papers.arxiv_2506_06894.staircaseZ_two_self_expansion`: Lemma 2.2 formulas and simplified
  $O(t^\infty)$ expansions of $Z_\ell^{[\ell]}(t)$ for $\ell \ge 3$ and $\ell = 2$.
- `Papers.arxiv_2506_06894.staircaseZCoeff_pred_eq`,
  `Papers.arxiv_2506_06894.staircaseZ_pred_expansion_high`,
  `Papers.arxiv_2506_06894.staircaseZ_two_one_expansion`,
  `Papers.arxiv_2506_06894.staircaseZ_three_two_expansion`: Lemma 2.3 formulas and simplified
  $O(t^\infty)$ expansions of $Z_{\ell-1}^{[\ell]}(t)$ for $\ell \ge 4$, $\ell = 2$, and $\ell = 3$.
- `Papers.arxiv_2506_06894.hasAllOrdersPoincareExpansion_scaledZSelf`,
  `Papers.arxiv_2506_06894.hasAllOrdersPoincareExpansion_scaledZPred`,
  `Papers.arxiv_2506_06894.coeff_mk_constB_mul_inv_constA`,
  `Papers.arxiv_2506_06894.hasAllOrdersPoincareExpansion_saddleRatio`: all-orders Poincaré
  expansions of $U_\ell$, $V_\ell$, and $h_\ell$ ($\ell \ge 4$) in powers of $t$.
- `Papers.arxiv_2506_06894.tendsto_saddleRatio_div_id`,
  `Papers.arxiv_2506_06894.tendsto_staircaseZ_succ_mul_pow_nhdsGT_zero`,
  `Papers.arxiv_2506_06894.tendsto_staircaseZ_add_two_mul_pow_nhdsGT_zero`: small-$t$ limits
  $h_\ell(t) \sim t$, $Z_{\ell+1}^{[\ell]}(t) \sim \ell \mathcal{K}_\ell t^{-\ell-1}$, and
  $Z_{\ell+2}^{[\ell]}(t) \sim \ell(\ell+1)\mathcal{K}_\ell t^{-\ell-2}$ for $\ell \ge 2$.

## Source correspondence

Source file: `BivariateAsymptoticsV1.tex` (`arXiv:2506.06894v1`):
- Lines 663--720: `staircaseZCoeff_self_eq`,
  `staircaseZ_self_expansion_high`, `staircaseZ_two_self_expansion`.
- Lines 683--755:
  `staircaseZCoeff_pred_eq`, `staircaseZ_pred_expansion_high`, `staircaseZ_two_one_expansion`,
  `staircaseZ_three_two_expansion`.
- Lines 756--779, 837: `hasAllOrdersPoincareExpansion_scaledZSelf`,
  `hasAllOrdersPoincareExpansion_scaledZPred`, `coeff_mk_constB_mul_inv_constA`,
  `hasAllOrdersPoincareExpansion_saddleRatio`, `tendsto_saddleRatio_div_id`,
  `tendsto_staircaseZ_succ_mul_pow_nhdsGT_zero`,
  `tendsto_staircaseZ_add_two_mul_pow_nhdsGT_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_06894

open Asymptotics Filter Finset Topology

/-! ### Formal power series composition coefficients -/

private lemma coeff_pow_eq_sum_piFinset_of_le {R : Type*} [CommRing R] {d : ℕ → R}
    (hd0 : d 0 = 0) :
    ∀ (k : ℕ) {n M : ℕ}, n ≤ M →
      PowerSeries.coeff n (PowerSeries.mk d ^ k) =
        ∑ idx ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 M),
          if (∑ i : Fin k, idx i) = n then ∏ i : Fin k, d (idx i) else 0
  | 0, n, M, _ => by
      have hpi : Fintype.piFinset (fun _ : Fin 0 ↦ Finset.Icc 1 M) = {Fin.elim0} := by
        ext k
        exact iff_of_true (Fintype.mem_piFinset.mpr fun i ↦ Fin.elim0 i)
          (Finset.mem_singleton.mpr (Subsingleton.elim k Fin.elim0))
      rw [pow_zero, PowerSeries.coeff_one, hpi, Finset.sum_singleton]
      simp [eq_comm]
  | k + 1, n, M, hnM => by
      rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Nat.succ_eq_add_one]
      have hstep : ∀ a ∈ Finset.Icc 1 M,
          (if a ≤ n then
            PowerSeries.coeff a (PowerSeries.mk d) *
              PowerSeries.coeff (n - a) (PowerSeries.mk d ^ k)
          else 0) =
            ∑ idx' ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 M),
              if a + (∑ i : Fin k, idx' i) = n then d a * ∏ i : Fin k, d (idx' i) else 0 := by
        intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        split_ifs with han
        · rw [PowerSeries.coeff_mk, coeff_pow_eq_sum_piFinset_of_le hd0 k (M := M) (by omega),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx' _ ↦ ?_
          split_ifs with h1 h2 h2 <;> first | rfl | omega | rw [mul_zero]
        · exact (Finset.sum_eq_zero fun idx' _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega).symm
      have hrange :
          ∑ a ∈ Finset.range (n + 1),
            PowerSeries.coeff a (PowerSeries.mk d) *
              PowerSeries.coeff (n - a) (PowerSeries.mk d ^ k) =
          ∑ a ∈ Finset.Icc 1 M,
            if a ≤ n then
              PowerSeries.coeff a (PowerSeries.mk d) *
                PowerSeries.coeff (n - a) (PowerSeries.mk d ^ k)
            else 0 := by
        by_cases hn0 : n = 0
        · subst hn0
          rw [Finset.sum_range_one, PowerSeries.coeff_mk, hd0, zero_mul]
          exact (Finset.sum_eq_zero fun a ha ↦ by
            have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
            simp [show ¬a ≤ 0 by omega]).symm
        · rw [Finset.sum_range_succ', PowerSeries.coeff_mk, hd0, zero_mul, add_zero]
          have h1 :
              ∑ a ∈ Finset.range n,
                PowerSeries.coeff (a + 1) (PowerSeries.mk d) *
                  PowerSeries.coeff (n - (a + 1)) (PowerSeries.mk d ^ k) =
              ∑ a ∈ Finset.Icc 1 n,
                if a ≤ n then
                  PowerSeries.coeff a (PowerSeries.mk d) *
                    PowerSeries.coeff (n - a) (PowerSeries.mk d ^ k)
                else 0 :=
            Finset.sum_bij (fun a _ ↦ a + 1)
              (fun a ha ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ha; omega⟩)
              (fun _ _ _ _ h ↦ by omega)
              (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hb).2; omega),
                by have := (Finset.mem_Icc.mp hb).1; omega⟩)
              (fun a ha ↦ by have := Finset.mem_range.mp ha; rw [ite_eq_left_iff.mpr (by omega)])
          rw [h1]
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right hnM) fun a ha hnot ↦ ?_
          have ha1 := (Finset.mem_Icc.mp ha).1
          simp [show ¬a ≤ n from fun hle ↦ hnot (Finset.mem_Icc.mpr ⟨ha1, hle⟩)]
      rw [hrange, Finset.sum_congr rfl hstep, ← Finset.sum_product']
      refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2)
        (fun p hp ↦ Fintype.mem_piFinset.mpr <| Fin.cases (Finset.mem_product.mp hp).1
          (Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2))
        (fun _ _ _ _ heq ↦ Prod.ext (by simpa using congr_fun heq 0)
          (funext fun i ↦ by simpa using congr_fun heq i.succ))
        (fun idx hidx ↦ ⟨(idx 0, Fin.tail idx), Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mp hidx 0,
            Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hidx i.succ⟩,
          Fin.cons_self_tail idx⟩)
        (fun _ _ ↦ by simp [Fin.sum_univ_succ, Fin.prod_univ_succ])

/-- Composition-index expansion for the `n`-th coefficient of the `k`-th power of a formal power
series `PowerSeries.mk d` with zero constant term `d 0 = 0`. -/
theorem coeff_pow_eq_sum_piFinset {R : Type*} [CommRing R] {d : ℕ → R} (hd0 : d 0 = 0)
    (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk d ^ k) =
      ∑ idx ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 n),
        if (∑ i : Fin k, idx i) = n then ∏ i : Fin k, d (idx i) else 0 :=
  coeff_pow_eq_sum_piFinset_of_le hd0 k le_rfl

/-! ### Zeta-product and asymptotic-sum helpers -/

private lemma nat_factorial_pred_mul {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
  have hnat : n.factorial = n * (n - 1).factorial :=
    (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
  exact_mod_cast hnat

private lemma zetaProdConst_succ {n : ℕ} (hn : 1 ≤ n) :
    zetaProdConst (n + 1) = (n : ℝ) * realZeta ((n : ℝ) + 1) * zetaProdConst n := by
  rw [zetaProdConst_def, zetaProdConst_def, Finset.prod_Icc_succ_top (by omega : 2 ≤ n + 1),
    Nat.add_sub_cancel, nat_factorial_pred_mul hn]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

private lemma prod_fin_filter_ne_zeta {ℓ r : ℕ} (hr : r < ℓ) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ (r : ℤ)),
      realZeta ((-(r : ℤ) + (j : ℤ) + 1 : ℤ) : ℝ)) =
      (∏ k ∈ Finset.Ico (1 - (r : ℤ)) 1, realZeta (k : ℝ)) *
        (∏ k ∈ Finset.Icc 2 (ℓ - r), realZeta (k : ℝ)) := by
  let S : Finset (Fin ℓ) := Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ (r : ℤ))
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun j : Fin ℓ ↦ j.1 < r)]
  congr 1
  · refine Finset.prod_bij (fun j _ ↦ 1 - (r : ℤ) + (j : ℤ))
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by have := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ by
        have hk' := Finset.mem_Ico.mp hk
        refine ⟨⟨(k + (r : ℤ) - 1).toNat, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩,
            by simp; omega⟩, by simp; omega⟩)
      (fun j _ ↦ by
        rw [show ((-(r : ℤ) + (j : ℤ) + 1 : ℤ) : ℝ) = ((1 - (r : ℤ) + (j : ℤ) : ℤ) : ℝ) by
          push_cast; ring])
  · refine Finset.prod_bij (fun j _ ↦ j.1 + 1 - r)
      (fun j hj ↦ by
        have h1 := Finset.mem_filter.mp hj
        have h2 := (Finset.mem_filter.mp h1.1).2
        have h3 : ¬ j.1 < r := h1.2
        have h4 : j.1 < ℓ := j.isLt
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have h1 : ¬ j₁.1 < r := (Finset.mem_filter.mp hj₁).2
        have h2 : ¬ j₂.1 < r := (Finset.mem_filter.mp hj₂).2
        exact Fin.ext (by omega))
      (fun k hk ↦ by
        have hk' := Finset.mem_Icc.mp hk
        refine ⟨⟨k + r - 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩,
            by simp; omega⟩, by simp; omega⟩)
      (fun j hj ↦ by
        have h1 := Finset.mem_filter.mp hj
        have h2 : ¬ j.1 < r := h1.2
        congr 1
        exact_mod_cast (by omega : -(r : ℤ) + (j : ℤ) + 1 = ((j.1 + 1 - r : ℕ) : ℤ)))

private lemma staircaseZCoeff_neg_self_eq {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    staircaseZCoeff ℓ (m : ℤ) (-(m : ℤ)) 0 =
      ((m - 1).factorial : ℝ) * ∏ k ∈ Finset.Icc 2 ℓ, realZeta (k : ℝ) := by
  have hmem : -(m : ℤ) ∈ staircasePoleSet ℓ (m : ℤ) := by rw [mem_staircasePoleSet]; omega
  rw [staircaseZCoeff_of_neg_mem (by omega) hmem 0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    show (-(-(m : ℤ)) - 1).toNat = m - 1 by omega,
    show -(m : ℤ) + (m : ℤ) = ((0 : ℕ) : ℤ) by ring]
  have hprod := prod_fin_filter_ne_zeta (ℓ := ℓ) (r := 0) hℓ
  simp only [Nat.cast_zero, neg_zero, sub_zero, Finset.Ico_self, Finset.prod_empty, one_mul,
    Nat.sub_zero, zero_add] at hprod ⊢
  rw [hprod]

private lemma staircaseZCoeff_neg_one_eq_zero (ℓ : ℕ) (m : ℤ) {a : ℤ} (ha : a < 0) :
    staircaseZCoeff ℓ m a 1 = 0 := by
  by_cases hmem : a ∈ staircasePoleSet ℓ m
  · simp [staircaseZCoeff_of_neg_mem ha hmem 1]
  · exact staircaseZCoeff_of_neg_not_mem ha hmem 1

private lemma staircaseZ_expansion_of_subset {ℓ : ℕ} {m : ℤ} {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (S₀ : Finset ℤ) (hsub : S₀ ⊆ staircaseExpSet ℓ m N)
    (hzero : ∀ a ∈ staircaseExpSet ℓ m N, a ∉ S₀ → ∀ b ∈ Finset.range 2,
      staircaseZCoeff ℓ m a b = 0)
    {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, ∑ a ∈ S₀, ∑ b ∈ Finset.range 2,
      staircaseZCoeff ℓ m a b * t ^ a * (-Real.log t) ^ b = g t) :
    (fun t : ℝ ↦ staircaseZ ℓ m t - g t) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ ((N : ℝ) + 1 - ε)) := by
  refine (staircaseZ_asymptotic_expansion_isBigO ℓ m N hε).congr_left fun t ↦ ?_
  rw [← hg t]
  congr 1
  refine (Finset.sum_subset hsub fun a ha hnot ↦ ?_).symm
  exact Finset.sum_eq_zero fun b hb ↦ by rw [hzero a ha hnot b hb, zero_mul, zero_mul]

/-! ### Specializations for $Z_\ell^{[\ell]}(t)$ -/

/-- Complete explicit evaluation of the asymptotic expansion coefficients
$\mathscr{C}_{a,b}^{[\ell]}(\ell, \ell - 1, \dots, 1)$ of $Z_\ell^{[\ell]}(t)$ for all
$\ell \ge 1$, $a \in \mathbb{Z}$, and $b \in \mathbb{N}$. -/
theorem staircaseZCoeff_self_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : ℤ) (b : ℕ) :
    staircaseZCoeff ℓ (ℓ : ℤ) a b =
      if 0 ≤ a ∧ b = 0 then
        ((-1 : ℝ) ^ a.toNat / (a.toNat.factorial : ℝ)) *
          ∏ j : Fin ℓ, realZeta ((-(a + (ℓ : ℤ)) + (j : ℤ) + 1 : ℤ) : ℝ)
      else if -(ℓ : ℤ) ≤ a ∧ a ≤ -1 ∧ b = 0 then
        (∏ k ∈ Finset.Ico (-(a + (ℓ : ℤ)) + 1) 1, realZeta (k : ℝ)) *
          zetaProdConst (-a).toNat
      else 0 := by
  by_cases ha0 : 0 ≤ a
  · have hnot : a ∉ staircasePoleSet ℓ (ℓ : ℤ) := by rw [mem_staircasePoleSet]; omega
    rw [staircaseZCoeff_of_nonneg_not_mem ha0 hnot b]
    split_ifs <;> first | rfl | omega
  · have ha_lt : a < 0 := lt_of_not_ge ha0
    by_cases hmem : a ∈ staircasePoleSet ℓ (ℓ : ℤ)
    · rw [staircaseZCoeff_of_neg_mem ha_lt hmem b]
      have hbounds : -(ℓ : ℤ) ≤ a ∧ a ≤ -1 := by rw [mem_staircasePoleSet] at hmem; omega
      by_cases hb : b = 0
      · subst hb
        rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_left_iff.mpr (by omega)]
        let r : ℕ := (a + (ℓ : ℤ)).toNat
        have hr_eq : (r : ℤ) = a + (ℓ : ℤ) := by omega
        have hprod := prod_fin_filter_ne_zeta (ℓ := ℓ) (r := r) (by omega)
        rw [show 1 - (r : ℤ) = -(a + (ℓ : ℤ)) + 1 by omega,
          show ℓ - r = (-a).toNat by omega] at hprod
        rw [show (-a - 1).toNat = (-a).toNat - 1 by omega, zetaProdConst_def]
        conv_lhs => rw [← hr_eq, hprod]
        ring
      · split_ifs <;> first | rfl | omega
    · rw [staircaseZCoeff_of_neg_not_mem ha_lt hmem b]
      have hnot : ¬ (-(ℓ : ℤ) ≤ a ∧ a ≤ -1) := fun h ↦
        hmem (mem_staircasePoleSet.mpr ⟨h.1, by omega⟩)
      split_ifs <;> first | rfl | omega

/-- Leading coefficient $\mathscr{C}_{-\ell, 0}^{[\ell]}(\ell, \dots, 1) = \mathcal{K}_\ell$
for $\ell \ge 1$. -/
theorem staircaseZCoeff_self_neg_self {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    staircaseZCoeff ℓ (ℓ : ℤ) (-(ℓ : ℤ)) 0 = zetaProdConst ℓ := by
  rw [staircaseZCoeff_neg_self_eq hℓ hℓ, zetaProdConst_def]

/-- Subleading coefficient $\mathscr{C}_{-\ell+1, 0}^{[\ell]}(\ell, \dots, 1) =
\zeta(0)\mathcal{K}_{\ell-1}$ for $\ell \ge 2$. -/
theorem staircaseZCoeff_self_neg_self_add_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    staircaseZCoeff ℓ (ℓ : ℤ) (-(ℓ : ℤ) + 1) 0 = realZeta 0 * zetaProdConst (ℓ - 1) := by
  rw [staircaseZCoeff_self_eq (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (by omega),
    show Finset.Ico (-(-(ℓ : ℤ) + 1 + (ℓ : ℤ)) + 1) 1 = {0} by
      rw [show -(-(ℓ : ℤ) + 1 + (ℓ : ℤ)) + 1 = (0 : ℤ) by ring]; decide,
    Finset.prod_singleton, Int.cast_zero, show (-(-(ℓ : ℤ) + 1)).toNat = ℓ - 1 by omega]

/-- Third coefficient $\mathscr{C}_{-\ell+2, 0}^{[\ell]}(\ell, \dots, 1) =
\zeta(-1)\zeta(0)\mathcal{K}_{\ell-2}$ for $\ell \ge 3$. -/
theorem staircaseZCoeff_self_neg_self_add_two {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    staircaseZCoeff ℓ (ℓ : ℤ) (-(ℓ : ℤ) + 2) 0 =
      realZeta (-1) * realZeta 0 * zetaProdConst (ℓ - 2) := by
  rw [staircaseZCoeff_self_eq (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (by omega),
    show Finset.Ico (-(-(ℓ : ℤ) + 2 + (ℓ : ℤ)) + 1) 1 = {-1, 0} by
      rw [show -(-(ℓ : ℤ) + 2 + (ℓ : ℤ)) + 1 = (-1 : ℤ) by ring]; decide,
    Finset.prod_pair (by decide), show (-(-(ℓ : ℤ) + 2)).toNat = ℓ - 2 by omega]
  norm_num

/-- Constant-term coefficient $\mathscr{C}_{0,0}^{[2]}(2, 1) = \zeta(-1)\zeta(0)$ for $\ell = 2$. -/
theorem staircaseZCoeff_two_self_zero :
    staircaseZCoeff 2 2 0 0 = realZeta (-1) * realZeta 0 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, staircaseZCoeff_self_eq (by decide)]
  simp [Fin.prod_univ_two]; norm_num

/-- Vanishing of intermediate coefficients $\mathscr{C}_{a,b}^{[\ell]}(\ell, \dots, 1) = 0$ for
$\ell \ge 3$ and $-\ell + 3 \le a \le -1$. -/
theorem staircaseZCoeff_self_eq_zero_of_middle {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {a : ℤ}
    (ha1 : -(ℓ : ℤ) + 3 ≤ a) (ha2 : a ≤ -1) (b : ℕ) :
    staircaseZCoeff ℓ (ℓ : ℤ) a b = 0 := by
  rcases eq_or_lt_of_le hℓ with rfl | _
  · omega
  · have hmem : a ∈ staircasePoleSet ℓ (ℓ : ℤ) := by rw [mem_staircasePoleSet]; omega
    rw [staircaseZCoeff_of_neg_mem (by omega) hmem b]
    split_ifs with hb
    · let hj0 : Fin ℓ := ⟨(a + (ℓ : ℤ) - 3).toNat, by omega⟩
      have hj_mem : hj0 ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + (ℓ : ℤ)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj0]; omega⟩
      have hzero : realZeta ((-(a + (ℓ : ℤ)) + (hj0 : ℤ) + 1 : ℤ) : ℝ) = 0 := by
        rw [show -(a + (ℓ : ℤ)) + (hj0 : ℤ) + 1 = -2 by simp [hj0]; omega]
        simpa using realZeta_neg_two_mul_succ 0
      rw [Finset.prod_eq_zero hj_mem hzero, mul_zero]
    · rfl

/-- Vanishing of nonnegative-index coefficients $\mathscr{C}_{a,b}^{[\ell]}(\ell, \dots, 1) = 0$
when $\ell \ge 3, a \ge 0$ or $\ell = 2, a \ge 1$. -/
theorem staircaseZCoeff_self_eq_zero_of_nonneg {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {a : ℤ}
    (ha : (3 ≤ ℓ ∧ 0 ≤ a) ∨ (ℓ = 2 ∧ 1 ≤ a)) (b : ℕ) :
    staircaseZCoeff ℓ (ℓ : ℤ) a b = 0 := by
  have ha0 : 0 ≤ a := by rcases ha with h | h <;> omega
  have hnot : a ∉ staircasePoleSet ℓ (ℓ : ℤ) := by rw [mem_staircasePoleSet]; omega
  rw [staircaseZCoeff_of_nonneg_not_mem ha0 hnot b]
  split_ifs with hb
  · have hex : ∃ (j : Fin ℓ) (k : ℕ), -(a + (ℓ : ℤ)) + (j : ℤ) + 1 = -2 * ((k : ℤ) + 1) := by
      by_cases ha_zero : a = 0
      · have hℓ3 : 3 ≤ ℓ := by rcases ha with h | h <;> omega
        exact ⟨⟨ℓ - 3, by omega⟩, 0, by subst ha_zero; simp only [Nat.cast_zero, zero_add]; omega⟩
      · rcases Int.emod_two_eq_zero_or_one a with hev | hod
        · exact ⟨⟨ℓ - 1, by omega⟩, (a / 2 - 1).toNat, by simp only; omega⟩
        · exact ⟨⟨ℓ - 2, by omega⟩, (a / 2).toNat, by simp only; omega⟩
    obtain ⟨j, k, hjk⟩ := hex
    have hzero : realZeta ((-(a + (ℓ : ℤ)) + (j : ℤ) + 1 : ℤ) : ℝ) = 0 := by
      rw [hjk]
      simpa [Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_one,
        Int.cast_natCast] using realZeta_neg_two_mul_succ k
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hzero, mul_zero]
  · rfl

/-- Simplified small-$t$ asymptotic expansion of $Z_\ell^{[\ell]}(t)$ for $\ell \ge 3$ to order
$O(t^{N + 1 - \varepsilon})$. -/
theorem staircaseZ_self_expansion_high {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℝ ↦
      staircaseZ ℓ (ℓ : ℤ) t -
        (zetaProdConst ℓ * t ^ (-(ℓ : ℤ)) +
          realZeta 0 * zetaProdConst (ℓ - 1) * t ^ (-(ℓ : ℤ) + 1) +
          realZeta (-1) * realZeta 0 * zetaProdConst (ℓ - 2) * t ^ (-(ℓ : ℤ) + 2)))
      =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ ((N : ℝ) + 1 - ε)) := by
  let S₀ : Finset ℤ := {-(ℓ : ℤ), -(ℓ : ℤ) + 1, -(ℓ : ℤ) + 2}
  refine staircaseZ_expansion_of_subset hε S₀ (fun a ha ↦ ?_) (fun a ha hnot b _ ↦ ?_) fun t ↦ ?_
  · rw [mem_staircaseExpSet, mem_staircasePoleSet]
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> exact ⟨Or.inr (by omega), by omega⟩
  · rw [mem_staircaseExpSet, mem_staircasePoleSet] at ha
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    by_cases ha0 : 0 ≤ a
    · exact staircaseZCoeff_self_eq_zero_of_nonneg (by omega) (Or.inl ⟨hℓ, ha0⟩) b
    · exact staircaseZCoeff_self_eq_zero_of_middle hℓ (by omega) (by omega) b
  · have h01 : -(ℓ : ℤ) ∉ ({-(ℓ : ℤ) + 1, -(ℓ : ℤ) + 2} : Finset ℤ) := by simp
    simp only [S₀, Finset.sum_insert h01, Finset.sum_pair (by omega : -(ℓ : ℤ) + 1 ≠ -(ℓ : ℤ) + 2),
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_one,
      staircaseZCoeff_self_neg_self (ℓ := ℓ) (by omega),
      staircaseZCoeff_self_neg_self_add_one (ℓ := ℓ) (by omega),
      staircaseZCoeff_self_neg_self_add_two hℓ,
      staircaseZCoeff_neg_one_eq_zero ℓ (ℓ : ℤ) (by omega : -(ℓ : ℤ) < 0),
      staircaseZCoeff_neg_one_eq_zero ℓ (ℓ : ℤ) (by omega : -(ℓ : ℤ) + 1 < 0),
      staircaseZCoeff_neg_one_eq_zero ℓ (ℓ : ℤ) (by omega : -(ℓ : ℤ) + 2 < 0)]
    ring

/-- Simplified small-$t$ asymptotic expansion of $Z_2^{[2]}(t)$ to order
$O(t^{N + 1 - \varepsilon})$. -/
theorem staircaseZ_two_self_expansion (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℝ ↦
      staircaseZ 2 2 t -
        (realZeta 2 * t ^ (-2 : ℤ) + realZeta 0 * t ^ (-1 : ℤ) + realZeta (-1) * realZeta 0))
      =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ ((N : ℝ) + 1 - ε)) := by
  let S₀ : Finset ℤ := {-2, -1, 0}
  refine staircaseZ_expansion_of_subset hε S₀ (fun a ha ↦ ?_) (fun a ha hnot b _ ↦ ?_) fun t ↦ ?_
  · rw [mem_staircaseExpSet, mem_staircasePoleSet]
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> first | exact ⟨Or.inr (by omega), by omega⟩ |
      exact ⟨Or.inl le_rfl, by omega⟩
  · rw [mem_staircaseExpSet, mem_staircasePoleSet] at ha
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact staircaseZCoeff_self_eq_zero_of_nonneg (by decide) (Or.inr ⟨rfl, by omega⟩) b
  · have h_20 : staircaseZCoeff 2 2 (-2) 0 = realZeta 2 := by
      simpa [zetaProdConst_two] using staircaseZCoeff_self_neg_self (ℓ := 2) (by decide)
    have h_10 : staircaseZCoeff 2 2 (-1) 0 = realZeta 0 := by
      simpa using staircaseZCoeff_self_neg_self_add_one (ℓ := 2) (by decide)
    have h_01 : staircaseZCoeff 2 2 0 1 = 0 :=
      staircaseZCoeff_of_nonneg_not_mem le_rfl (by rw [mem_staircasePoleSet]; decide) 1 |>.trans
        (by simp)
    simp only [S₀, Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0} : Finset ℤ)),
      Finset.sum_pair (by decide : (-1 : ℤ) ≠ 0), Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, pow_zero, pow_one, zpow_zero, mul_one, h_20, h_10, staircaseZCoeff_two_self_zero,
      h_01, staircaseZCoeff_neg_one_eq_zero 2 2 (by decide : (-2 : ℤ) < 0),
      staircaseZCoeff_neg_one_eq_zero 2 2 (by decide : (-1 : ℤ) < 0)]
    ring

/-! ### Specializations for $Z_{\ell-1}^{[\ell]}(t)$ -/

private lemma staircaseZCoeff_pred_zero_zero_sum {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    staircaseZCoeff ℓ ((ℓ : ℤ) - 1) 0 0 =
      ∑ j ∈ Finset.range (ℓ - 1),
        deriv realZeta (-(ℓ : ℝ) + 2 + (j : ℝ)) *
          ∏ r ∈ (Finset.range (ℓ - 1)).erase j, realZeta (-(ℓ : ℝ) + 2 + (r : ℝ)) := by
  have hmem : (0 : ℤ) ∈ staircasePoleSet ℓ ((ℓ : ℤ) - 1) := by rw [mem_staircasePoleSet]; omega
  rw [staircaseZCoeff_of_nonneg_mem_zero le_rfl hmem]
  simp only [Int.toNat_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    harmonic_zero, Rat.cast_zero, zero_mul, zero_add]
  refine Finset.sum_bij (fun j _ ↦ j.1)
    (fun j hj ↦ Finset.mem_range.mpr
      (by have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; rw [Finset.mem_range] at hk; omega⟩, rfl⟩)
    (fun j _ ↦ by
      have harg : (((-((ℓ : ℤ) - 1) + (j : ℤ) + 1 : ℤ) : ℝ)) =
          -(ℓ : ℝ) + 2 + (j.1 : ℝ) := by push_cast; ring
      rw [harg]
      congr 1
      refine Finset.prod_bij (fun r _ ↦ r.1)
        (fun r hr ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hr).2.2 (Fin.ext h),
          Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; have := r.isLt; omega)⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by have hk' := Finset.mem_range.mp (Finset.mem_erase.mp hk).2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨by simp; have hk' := Finset.mem_range.mp (Finset.mem_erase.mp hk).2; omega,
             fun h ↦ (Finset.mem_erase.mp hk).1 (congrArg Fin.val h)⟩⟩, rfl⟩)
        (fun r _ ↦ by
          rw [show (((-((ℓ : ℤ) - 1) + (r : ℤ) + 1 : ℤ) : ℝ)) =
            -(ℓ : ℝ) + 2 + (r.1 : ℝ) by push_cast; ring]))

/-- Derivative-of-product formula for $\mathscr{C}_{0,0}^{[\ell]}(\ell - 1, \dots, 0)$ when
$\ell \ge 2$. -/
theorem staircaseZCoeff_pred_zero_zero_eq_deriv_prod {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    staircaseZCoeff ℓ ((ℓ : ℤ) - 1) 0 0 =
      deriv (fun x : ℝ ↦ ∏ k ∈ Finset.range (ℓ - 1),
        realZeta (x - (ℓ : ℝ) + 2 + (k : ℝ))) 0 := by
  let f : ℕ → ℝ → ℝ := fun k x ↦ realZeta (x - (ℓ : ℝ) + 2 + (k : ℝ))
  have hd : ∀ k ∈ Finset.range (ℓ - 1),
      HasDerivAt (f k) (deriv realZeta (-(ℓ : ℝ) + 2 + (k : ℝ))) 0 := by
    intro k hk
    have hk_lt : k < ℓ - 1 := Finset.mem_range.mp hk
    have hne1 : -(ℓ : ℝ) + 2 + (k : ℝ) ≠ 1 := by
      have : (k : ℝ) ≤ (ℓ : ℝ) - 2 := by exact_mod_cast (by omega : k ≤ ℓ - 2)
      linarith
    have hdz := hasDerivAt_realZeta hne1
    have hdz' : HasDerivAt realZeta (deriv realZeta (-(ℓ : ℝ) + 2 + (k : ℝ)))
        (-(ℓ : ℝ) + 2 + (k : ℝ)) := by rw [← hdz.deriv] at hdz; exact hdz
    have hdf : HasDerivAt (fun x : ℝ ↦ x - (ℓ : ℝ) + 2 + (k : ℝ)) 1 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).sub_const (ℓ : ℝ)).add_const 2).add_const (k : ℝ)
    have hdz0 : HasDerivAt realZeta (deriv realZeta (-(ℓ : ℝ) + 2 + (k : ℝ)))
        ((0 : ℝ) - (ℓ : ℝ) + 2 + (k : ℝ)) := by
      rwa [show (0 : ℝ) - (ℓ : ℝ) + 2 + (k : ℝ) = -(ℓ : ℝ) + 2 + (k : ℝ) by ring]
    simpa [f, Function.comp_def] using hdz0.scomp (0 : ℝ) hdf
  rw [show (fun x : ℝ ↦ ∏ k ∈ Finset.range (ℓ - 1), realZeta (x - (ℓ : ℝ) + 2 + (k : ℝ))) =
      ∏ k ∈ Finset.range (ℓ - 1), f k by ext x; simp [f],
    deriv_finsetProd fun k hk ↦ (hd k hk).differentiableAt, staircaseZCoeff_pred_zero_zero_sum hℓ]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [(hd j hj).deriv, smul_eq_mul, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun r _ ↦ by simp [f]

/-- Complete explicit evaluation of the asymptotic expansion coefficients
$\mathscr{C}_{a,b}^{[\ell]}(\ell - 1, \dots, 0)$ of $Z_{\ell-1}^{[\ell]}(t)$ for all
$\ell \ge 2$, $a \in \mathbb{Z}$, and $b \in \mathbb{N}$. -/
theorem staircaseZCoeff_pred_eq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : ℤ) (b : ℕ) :
    staircaseZCoeff ℓ ((ℓ : ℤ) - 1) a b =
      if 1 ≤ a ∧ b = 0 then
        ((-1 : ℝ) ^ a.toNat / (a.toNat.factorial : ℝ)) *
          ∏ j : Fin ℓ, realZeta ((-(a + ((ℓ : ℤ) - 1)) + (j : ℤ) + 1 : ℤ) : ℝ)
      else if a = 0 ∧ b = 1 then
        ∏ k ∈ Finset.Ico (-(ℓ : ℤ) + 2) 1, realZeta (k : ℝ)
      else if a = 0 ∧ b = 0 then
        deriv (fun x : ℝ ↦ ∏ k ∈ Finset.range (ℓ - 1),
          realZeta (x - (ℓ : ℝ) + 2 + (k : ℝ))) 0
      else if -(ℓ : ℤ) + 1 ≤ a ∧ a ≤ -1 ∧ b = 0 then
        (∏ k ∈ Finset.Ico (-(a + (ℓ : ℤ)) + 2) 1, realZeta (k : ℝ)) *
          (((-a - 1).toNat.factorial : ℝ) *
            ∏ k ∈ Finset.Icc 2 (-a + 1).toNat, realZeta (k : ℝ))
      else 0 := by
  by_cases ha1 : 1 ≤ a
  · have hnot : a ∉ staircasePoleSet ℓ ((ℓ : ℤ) - 1) := by rw [mem_staircasePoleSet]; omega
    rw [staircaseZCoeff_of_nonneg_not_mem (by omega) hnot b]
    split_ifs <;> first | rfl | omega
  · by_cases ha0 : a = 0
    · subst ha0
      have hmem : (0 : ℤ) ∈ staircasePoleSet ℓ ((ℓ : ℤ) - 1) := by rw [mem_staircasePoleSet]; omega
      rcases Nat.lt_trichotomy b 1 with hb0 | hb1 | hb2
      · have hb_eq : b = 0 := by omega
        subst hb_eq
        simp [staircaseZCoeff_pred_zero_zero_eq_deriv_prod hℓ]
      · subst hb1
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
          staircaseZCoeff_of_nonneg_mem_one le_rfl hmem, Int.toNat_zero, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
        refine Finset.prod_bij (fun j _ ↦ -(ℓ : ℤ) + 2 + (j : ℤ))
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by have := (Finset.mem_filter.mp hj).2; omega⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by omega))
          (fun k hk ↦ by
            have hk' := Finset.mem_Ico.mp hk
            exact ⟨⟨(k + (ℓ : ℤ) - 2).toNat, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, by simp; omega⟩)
          (fun j _ ↦ by
            rw [show -(0 + ((ℓ : ℤ) - 1)) + (j : ℤ) + 1 = -(ℓ : ℤ) + 2 + (j : ℤ) by ring])
      · rw [staircaseZCoeff_of_two_le ℓ ((ℓ : ℤ) - 1) 0 hb2]
        split_ifs <;> first | rfl | omega
    · have ha_lt : a < 0 := by omega
      by_cases hmem : a ∈ staircasePoleSet ℓ ((ℓ : ℤ) - 1)
      · rw [staircaseZCoeff_of_neg_mem ha_lt hmem b]
        have hbounds : -(ℓ : ℤ) + 1 ≤ a ∧ a ≤ -1 := by rw [mem_staircasePoleSet] at hmem; omega
        by_cases hb : b = 0
        · subst hb
          rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left ⟨hbounds.1, hbounds.2, rfl⟩]
          let r : ℕ := (a + ((ℓ : ℤ) - 1)).toNat
          have hr_eq : (r : ℤ) = a + ((ℓ : ℤ) - 1) := by omega
          have hprod := prod_fin_filter_ne_zeta (ℓ := ℓ) (r := r) (by omega)
          rw [show 1 - (r : ℤ) = -(a + (ℓ : ℤ)) + 2 by omega,
            show ℓ - r = (-a + 1).toNat by omega] at hprod
          conv_lhs => rw [← hr_eq, hprod]
          ring
        · split_ifs <;> first | rfl | omega
      · rw [staircaseZCoeff_of_neg_not_mem ha_lt hmem b]
        have hnot : ¬ (-(ℓ : ℤ) + 1 ≤ a ∧ a ≤ -1) := fun h ↦
          hmem (mem_staircasePoleSet.mpr ⟨by omega, by omega⟩)
        split_ifs <;> first | rfl | omega

/-- Leading coefficient $\mathscr{C}_{-\ell+1, 0}^{[\ell]}(\ell - 1, \dots, 0) =
\mathcal{K}_\ell / (\ell - 1)$ for $\ell \ge 2$. -/
theorem staircaseZCoeff_pred_neg_pred {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    staircaseZCoeff ℓ ((ℓ : ℤ) - 1) (-(ℓ : ℤ) + 1) 0 = zetaProdConst ℓ / ((ℓ : ℝ) - 1) := by
  rw [show ((ℓ : ℤ) - 1) = ((ℓ - 1 : ℕ) : ℤ) by omega,
    show -(ℓ : ℤ) + 1 = -((ℓ - 1 : ℕ) : ℤ) by omega,
    staircaseZCoeff_neg_self_eq (by omega) (by omega)]
  have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : ℓ ≠ 1))
  have hfac : ((ℓ - 1).factorial : ℝ) = ((ℓ : ℝ) - 1) * ((ℓ - 2).factorial : ℝ) := by
    rw [nat_factorial_pred_mul (by omega : 1 ≤ ℓ - 1),
      Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one, show ℓ - 1 - 1 = ℓ - 2 by omega]
  rw [zetaProdConst_def, show ℓ - 1 - 1 = ℓ - 2 by omega, hfac]
  field_simp [hℓ1]

/-- Subleading coefficient $\mathscr{C}_{-\ell+2, 0}^{[\ell]}(\ell - 1, \dots, 0) =
\zeta(0)\mathcal{K}_{\ell-1} / (\ell - 2)$ for $\ell \ge 3$. -/
theorem staircaseZCoeff_pred_neg_pred_add_one {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    staircaseZCoeff ℓ ((ℓ : ℤ) - 1) (-(ℓ : ℤ) + 2) 0 =
      realZeta 0 * zetaProdConst (ℓ - 1) / ((ℓ : ℝ) - 2) := by
  rw [staircaseZCoeff_pred_eq (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (by omega),
    show Finset.Ico (-(-(ℓ : ℤ) + 2 + (ℓ : ℤ)) + 2) 1 = {0} by
      rw [show -(-(ℓ : ℤ) + 2 + (ℓ : ℤ)) + 2 = (0 : ℤ) by ring]; decide,
    Finset.prod_singleton, Int.cast_zero,
    show (-(-(ℓ : ℤ) + 2) - 1).toNat = ℓ - 3 by omega,
    show (-(-(ℓ : ℤ) + 2) + 1).toNat = ℓ - 1 by omega]
  have hℓ2 : (ℓ : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : ℓ ≠ 2))
  have hfac : ((ℓ - 2).factorial : ℝ) = ((ℓ : ℝ) - 2) * ((ℓ - 3).factorial : ℝ) := by
    rw [nat_factorial_pred_mul (by omega : 1 ≤ ℓ - 2),
      Nat.cast_sub (by omega : 2 ≤ ℓ), Nat.cast_ofNat, show ℓ - 2 - 1 = ℓ - 3 by omega]
  rw [zetaProdConst_def, show ℓ - 1 - 1 = ℓ - 2 by omega, hfac]
  field_simp [hℓ2]

/-- Third coefficient $\mathscr{C}_{-\ell+3, 0}^{[\ell]}(\ell - 1, \dots, 0) =
\zeta(-1)\zeta(0)\mathcal{K}_{\ell-2} / (\ell - 3)$ for $\ell \ge 4$. -/
theorem staircaseZCoeff_pred_neg_pred_add_two {ℓ : ℕ} (hℓ : 4 ≤ ℓ) :
    staircaseZCoeff ℓ ((ℓ : ℤ) - 1) (-(ℓ : ℤ) + 3) 0 =
      realZeta (-1) * realZeta 0 * zetaProdConst (ℓ - 2) / ((ℓ : ℝ) - 3) := by
  rw [staircaseZCoeff_pred_eq (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (by omega),
    show Finset.Ico (-(-(ℓ : ℤ) + 3 + (ℓ : ℤ)) + 2) 1 = {-1, 0} by
      rw [show -(-(ℓ : ℤ) + 3 + (ℓ : ℤ)) + 2 = (-1 : ℤ) by ring]; decide,
    Finset.prod_pair (by decide),
    show (-(-(ℓ : ℤ) + 3) - 1).toNat = ℓ - 4 by omega,
    show (-(-(ℓ : ℤ) + 3) + 1).toNat = ℓ - 2 by omega]
  have hℓ3 : (ℓ : ℝ) - 3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : ℓ ≠ 3))
  have hfac : ((ℓ - 3).factorial : ℝ) = ((ℓ : ℝ) - 3) * ((ℓ - 4).factorial : ℝ) := by
    rw [nat_factorial_pred_mul (by omega : 1 ≤ ℓ - 3),
      Nat.cast_sub (by omega : 3 ≤ ℓ), Nat.cast_ofNat, show ℓ - 3 - 1 = ℓ - 4 by omega]
  rw [zetaProdConst_def, show ℓ - 2 - 1 = ℓ - 3 by omega, hfac]
  norm_num; field_simp [hℓ3]

/-- Vanishing of the logarithmic constant coefficient $\mathscr{C}_{0,1}^{[\ell]}(\ell - 1, \dots,
0) = 0$ for $\ell \ge 4$. -/
theorem staircaseZCoeff_pred_zero_one_eq_zero {ℓ : ℕ} (hℓ : 4 ≤ ℓ) :
    staircaseZCoeff ℓ ((ℓ : ℤ) - 1) 0 1 = 0 := by
  have hmem : (0 : ℤ) ∈ staircasePoleSet ℓ ((ℓ : ℤ) - 1) := by rw [mem_staircasePoleSet]; omega
  rw [staircaseZCoeff_of_nonneg_mem_one le_rfl hmem]
  let hj0 : Fin ℓ := ⟨ℓ - 4, by omega⟩
  have hj_mem : hj0 ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ 0 + ((ℓ : ℤ) - 1)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj0]; omega⟩
  have hzero : realZeta ((-(0 + ((ℓ : ℤ) - 1)) + (hj0 : ℤ) + 1 : ℤ) : ℝ) = 0 := by
    rw [show -(0 + ((ℓ : ℤ) - 1)) + (hj0 : ℤ) + 1 = -2 by simp [hj0]; omega]
    simpa using realZeta_neg_two_mul_succ 0
  rw [Finset.prod_eq_zero hj_mem hzero, mul_zero]

/-- Constant-term coefficient $\mathscr{C}_{0,0}^{[4]}(3, 2, 1, 0) =
\zeta'(-2)\zeta(-1)\zeta(0)$ for $\ell = 4$. -/
theorem staircaseZCoeff_pred_zero_zero_four :
    staircaseZCoeff 4 3 0 0 = deriv realZeta (-2) * realZeta (-1) * realZeta 0 := by
  rw [show (3 : ℤ) = ((4 : ℕ) : ℤ) - 1 from rfl, staircaseZCoeff_pred_zero_zero_sum (by decide)]
  have h2 : realZeta (-(4 : ℝ) + 2 + ((0 : ℕ) : ℝ)) = 0 := by
    rw [show -(4 : ℝ) + 2 + ((0 : ℕ) : ℝ) = -2 * ((0 : ℕ) + 1) by norm_num]
    exact realZeta_neg_two_mul_succ 0
  rw [Finset.sum_eq_single 0]
  · rw [show ((Finset.range (4 - 1)).erase 0) = {1, 2} by decide, Finset.prod_pair (by decide)]
    norm_num; ring
  · intro j hj hne
    have hm : 0 ∈ (Finset.range (4 - 1)).erase j :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_range.mpr (by decide)⟩
    rw [Finset.prod_eq_zero hm h2, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by decide)) h

/-- Constant-term coefficient $\mathscr{C}_{0,0}^{[5]}(4, 3, 2, 1, 0) =
\zeta(-3)\zeta'(-2)\zeta(-1)\zeta(0)$ for $\ell = 5$. -/
theorem staircaseZCoeff_pred_zero_zero_five :
    staircaseZCoeff 5 4 0 0 = realZeta (-3) * deriv realZeta (-2) * realZeta (-1) * realZeta 0 := by
  rw [show (4 : ℤ) = ((5 : ℕ) : ℤ) - 1 from rfl, staircaseZCoeff_pred_zero_zero_sum (by decide)]
  have h2 : realZeta (-(5 : ℝ) + 2 + ((1 : ℕ) : ℝ)) = 0 := by
    rw [show -(5 : ℝ) + 2 + ((1 : ℕ) : ℝ) = -2 * ((0 : ℕ) + 1) by norm_num]
    exact realZeta_neg_two_mul_succ 0
  rw [Finset.sum_eq_single 1]
  · rw [show ((Finset.range (5 - 1)).erase 1) = {0, 2, 3} by decide,
      Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    norm_num; ring
  · intro j hj hne
    have hm : 1 ∈ (Finset.range (5 - 1)).erase j :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_range.mpr (by decide)⟩
    rw [Finset.prod_eq_zero hm h2, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by decide)) h

/-- Vanishing of the constant-term coefficient $\mathscr{C}_{0,0}^{[\ell]}(\ell - 1, \dots, 0) = 0$
for all $\ell \ge 6$. -/
theorem staircaseZCoeff_pred_zero_zero_six_le {ℓ : ℕ} (hℓ : 6 ≤ ℓ) :
    staircaseZCoeff ℓ ((ℓ : ℤ) - 1) 0 0 = 0 := by
  rw [staircaseZCoeff_pred_zero_zero_sum (by omega)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j = ℓ - 4
  · subst hj
    have hm4 : ℓ - 6 ∈ (Finset.range (ℓ - 1)).erase (ℓ - 4) :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hz4 : realZeta (-(ℓ : ℝ) + 2 + ((ℓ - 6 : ℕ) : ℝ)) = 0 := by
      rw [show -(ℓ : ℝ) + 2 + ((ℓ - 6 : ℕ) : ℝ) = -2 * ((1 : ℕ) + 1) by
        rw [Nat.cast_sub (by omega : 6 ≤ ℓ)]; norm_num; ring]
      exact realZeta_neg_two_mul_succ 1
    rw [Finset.prod_eq_zero hm4 hz4, mul_zero]
  · have hm2 : ℓ - 4 ∈ (Finset.range (ℓ - 1)).erase j :=
      Finset.mem_erase.mpr ⟨fun h ↦ hj h.symm, Finset.mem_range.mpr (by omega)⟩
    have hz2 : realZeta (-(ℓ : ℝ) + 2 + ((ℓ - 4 : ℕ) : ℝ)) = 0 := by
      rw [show -(ℓ : ℝ) + 2 + ((ℓ - 4 : ℕ) : ℝ) = -2 * ((0 : ℕ) + 1) by
        rw [Nat.cast_sub (by omega : 4 ≤ ℓ)]; norm_num; ring]
      exact realZeta_neg_two_mul_succ 0
    rw [Finset.prod_eq_zero hm2 hz2, mul_zero]

/-- Vanishing of intermediate negative-index coefficients $\mathscr{C}_{a,b}^{[\ell]}(\ell - 1,
\dots, 0) = 0$ for $\ell \ge 5$ and $-\ell + 4 \le a \le -1$. -/
theorem staircaseZCoeff_pred_eq_zero_of_middle {ℓ : ℕ} (hℓ : 5 ≤ ℓ) {a : ℤ}
    (ha1 : -(ℓ : ℤ) + 4 ≤ a) (ha2 : a ≤ -1) (b : ℕ) :
    staircaseZCoeff ℓ ((ℓ : ℤ) - 1) a b = 0 := by
  have hmem : a ∈ staircasePoleSet ℓ ((ℓ : ℤ) - 1) := by rw [mem_staircasePoleSet]; omega
  rw [staircaseZCoeff_of_neg_mem (by omega) hmem b]
  split_ifs with hb
  · let hj0 : Fin ℓ := ⟨(a + (ℓ : ℤ) - 4).toNat, by omega⟩
    have hj_mem : hj0 ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℤ) ≠ a + ((ℓ : ℤ) - 1)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj0]; omega⟩
    have hzero : realZeta ((-(a + ((ℓ : ℤ) - 1)) + (hj0 : ℤ) + 1 : ℤ) : ℝ) = 0 := by
      rw [show -(a + ((ℓ : ℤ) - 1)) + (hj0 : ℤ) + 1 = -2 by simp [hj0]; omega]
      simpa using realZeta_neg_two_mul_succ 0
    rw [Finset.prod_eq_zero hj_mem hzero, mul_zero]
  · rfl

/-- Vanishing of positive-index coefficients $\mathscr{C}_{a,b}^{[\ell]}(\ell - 1, \dots, 0) = 0$
for $\ell \ge 3$ and $a \ge 1$. -/
theorem staircaseZCoeff_pred_eq_zero_of_pos {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {a : ℤ} (ha : 1 ≤ a) (b : ℕ) :
    staircaseZCoeff ℓ ((ℓ : ℤ) - 1) a b = 0 := by
  have hnot : a ∉ staircasePoleSet ℓ ((ℓ : ℤ) - 1) := by rw [mem_staircasePoleSet]; omega
  rw [staircaseZCoeff_of_nonneg_not_mem (by omega) hnot b]
  split_ifs with hb
  · have hex :
        ∃ (j : Fin ℓ) (k : ℕ), -(a + ((ℓ : ℤ) - 1)) + (j : ℤ) + 1 = -2 * ((k : ℤ) + 1) := by
      rcases Int.emod_two_eq_zero_or_one a with hev | hod
      · exact ⟨⟨ℓ - 2, by omega⟩, (a / 2 - 1).toNat, by simp only; omega⟩
      · exact ⟨⟨ℓ - 3, by omega⟩, (a / 2).toNat, by simp only; omega⟩
    obtain ⟨j, k, hjk⟩ := hex
    have hzero : realZeta ((-(a + ((ℓ : ℤ) - 1)) + (j : ℤ) + 1 : ℤ) : ℝ) = 0 := by
      rw [hjk]
      simpa [Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_one,
        Int.cast_natCast] using realZeta_neg_two_mul_succ k
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hzero, mul_zero]
  · rfl

/-- Leading coefficient $\mathscr{C}_{-1,0}^{[2]}(1, 0) = \zeta(2)$ for $\ell = 2$. -/
theorem staircaseZCoeff_two_one_neg_one : staircaseZCoeff 2 1 (-1) 0 = realZeta 2 := by
  have h := staircaseZCoeff_pred_neg_pred (ℓ := 2) (by decide)
  rw [zetaProdConst_two, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, div_one] at h
  exact h

/-- Logarithmic coefficient $\mathscr{C}_{0,1}^{[2]}(1, 0) = \zeta(0)$ for $\ell = 2$. -/
theorem staircaseZCoeff_two_one_zero_one : staircaseZCoeff 2 1 0 1 = realZeta 0 := by
  rw [show (1 : ℤ) = ((2 : ℕ) : ℤ) - 1 from rfl, staircaseZCoeff_pred_eq (by decide)]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
    show Finset.Ico (-((2 : ℕ) : ℤ) + 2) 1 = {0} by decide, Finset.prod_singleton, Int.cast_zero]

/-- Constant-term coefficient $\mathscr{C}_{0,0}^{[2]}(1, 0) = \zeta'(0)$ for $\ell = 2$. -/
theorem staircaseZCoeff_two_one_zero_zero : staircaseZCoeff 2 1 0 0 = deriv realZeta 0 := by
  rw [show (1 : ℤ) = ((2 : ℕ) : ℤ) - 1 from rfl, staircaseZCoeff_pred_zero_zero_sum (by decide)]
  simp

/-- Linear coefficient $\mathscr{C}_{1,0}^{[2]}(1, 0) = -\zeta(-1)\zeta(0)$ for $\ell = 2$. -/
theorem staircaseZCoeff_two_one_one : staircaseZCoeff 2 1 1 0 = -realZeta (-1) * realZeta 0 := by
  rw [show (1 : ℤ) = ((2 : ℕ) : ℤ) - 1 from rfl, staircaseZCoeff_pred_eq (by decide),
    ite_eq_left_iff.mpr (by omega)]
  norm_num [Fin.prod_univ_two]

/-- Vanishing of higher coefficients $\mathscr{C}_{a,b}^{[2]}(1, 0) = 0$ for $a \ge 2$. -/
theorem staircaseZCoeff_two_one_eq_zero_of_two_le {a : ℤ} (ha : 2 ≤ a) (b : ℕ) :
    staircaseZCoeff 2 1 a b = 0 := by
  have hnot : a ∉ staircasePoleSet 2 1 := by rw [mem_staircasePoleSet]; omega
  rw [staircaseZCoeff_of_nonneg_not_mem (by omega) hnot b]
  split_ifs with hb
  · have hex : ∃ (j : Fin 2) (k : ℕ), -(a + 1) + (j : ℤ) + 1 = -2 * ((k : ℤ) + 1) := by
      rcases Int.emod_two_eq_zero_or_one a with hev | hod
      · exact ⟨0, (a / 2 - 1).toNat, by simp only [Fin.coe_ofNat_eq_mod]; omega⟩
      · exact ⟨1, (a / 2).toNat - 1, by simp only [Fin.coe_ofNat_eq_mod]; omega⟩
    obtain ⟨j, k, hjk⟩ := hex
    have hzero : realZeta ((-(a + 1) + (j : ℤ) + 1 : ℤ) : ℝ) = 0 := by
      rw [hjk]
      simpa [Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_one,
        Int.cast_natCast] using realZeta_neg_two_mul_succ k
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hzero, mul_zero]
  · rfl

/-- Leading coefficient $\mathscr{C}_{-2,0}^{[3]}(2, 1, 0) = \zeta(2)\zeta(3)$ for $\ell = 3$. -/
theorem staircaseZCoeff_three_two_neg_two :
    staircaseZCoeff 3 2 (-2) 0 = realZeta 2 * realZeta 3 := by
  have h := staircaseZCoeff_pred_neg_pred (ℓ := 3) (by decide)
  rw [zetaProdConst_three, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num,
    show ((3 : ℕ) : ℤ) - 1 = 2 by decide, show -((3 : ℕ) : ℤ) + 1 = -2 by decide] at h
  rw [h]; ring

/-- Subleading coefficient $\mathscr{C}_{-1,0}^{[3]}(2, 1, 0) = \zeta(0)\zeta(2)$ for $\ell = 3$. -/
theorem staircaseZCoeff_three_two_neg_one :
    staircaseZCoeff 3 2 (-1) 0 = realZeta 0 * realZeta 2 := by
  have h := staircaseZCoeff_pred_neg_pred_add_one (ℓ := 3) (by decide)
  rw [show (3 - 1 : ℕ) = 2 from rfl, zetaProdConst_two,
    show ((3 : ℕ) : ℝ) - 2 = 1 by norm_num, div_one] at h
  exact h

/-- Logarithmic coefficient $\mathscr{C}_{0,1}^{[3]}(2, 1, 0) = \zeta(-1)\zeta(0)$ for
$\ell = 3$. -/
theorem staircaseZCoeff_three_two_zero_one :
    staircaseZCoeff 3 2 0 1 = realZeta (-1) * realZeta 0 := by
  rw [show (2 : ℤ) = ((3 : ℕ) : ℤ) - 1 from rfl, staircaseZCoeff_pred_eq (by decide),
    ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
    show Finset.Ico (-((3 : ℕ) : ℤ) + 2) 1 = {-1, 0} by decide, Finset.prod_pair (by decide)]
  norm_num

/-- Constant-term coefficient $\mathscr{C}_{0,0}^{[3]}(2, 1, 0) =
\zeta'(-1)\zeta(0) + \zeta(-1)\zeta'(0)$ for $\ell = 3$. -/
theorem staircaseZCoeff_three_two_zero_zero :
    staircaseZCoeff 3 2 0 0 =
      deriv realZeta (-1) * realZeta 0 + realZeta (-1) * deriv realZeta 0 := by
  rw [show (2 : ℤ) = ((3 : ℕ) : ℤ) - 1 from rfl, staircaseZCoeff_pred_zero_zero_sum (by decide),
    show Finset.range (3 - 1) = {0, 1} by decide, Finset.sum_pair (by decide),
    show (({0, 1} : Finset ℕ).erase 0) = {1} by decide,
    show (({0, 1} : Finset ℕ).erase 1) = {0} by decide,
    Finset.prod_singleton, Finset.prod_singleton]
  norm_num; ring

/-- Simplified small-$t$ asymptotic expansion of $Z_{\ell-1}^{[\ell]}(t)$ for $\ell \ge 4$ to order
$O(t^{N + 1 - \varepsilon})$. -/
theorem staircaseZ_pred_expansion_high {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℝ ↦
      staircaseZ ℓ ((ℓ : ℤ) - 1) t -
        (zetaProdConst ℓ / ((ℓ : ℝ) - 1) * t ^ (-(ℓ : ℤ) + 1) +
          realZeta 0 * zetaProdConst (ℓ - 1) / ((ℓ : ℝ) - 2) * t ^ (-(ℓ : ℤ) + 2) +
          realZeta (-1) * realZeta 0 * zetaProdConst (ℓ - 2) / ((ℓ : ℝ) - 3) *
            t ^ (-(ℓ : ℤ) + 3) +
          staircaseZCoeff ℓ ((ℓ : ℤ) - 1) 0 0))
      =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ ((N : ℝ) + 1 - ε)) := by
  let S₀ : Finset ℤ := {-(ℓ : ℤ) + 1, -(ℓ : ℤ) + 2, -(ℓ : ℤ) + 3, 0}
  refine staircaseZ_expansion_of_subset hε S₀ (fun a ha ↦ ?_) (fun a ha hnot b _ ↦ ?_) fun t ↦ ?_
  · rw [mem_staircaseExpSet, mem_staircasePoleSet]
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> exact ⟨Or.inr (by omega), by omega⟩
  · rw [mem_staircaseExpSet, mem_staircasePoleSet] at ha
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    by_cases ha1 : 1 ≤ a
    · exact staircaseZCoeff_pred_eq_zero_of_pos (by omega) ha1 b
    · have hℓ5 : 5 ≤ ℓ := by omega
      exact staircaseZCoeff_pred_eq_zero_of_middle hℓ5 (by omega) (by omega) b
  · have ha0 : -(ℓ : ℤ) + 1 ∉ ({-(ℓ : ℤ) + 2, -(ℓ : ℤ) + 3, 0} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have ha1 : -(ℓ : ℤ) + 2 ∉ ({-(ℓ : ℤ) + 3, 0} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    simp only [S₀, Finset.sum_insert ha0, Finset.sum_insert ha1,
      Finset.sum_pair (by omega : -(ℓ : ℤ) + 3 ≠ 0), Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, pow_zero, pow_one, zpow_zero, mul_one,
      staircaseZCoeff_pred_neg_pred (ℓ := ℓ) (by omega),
      staircaseZCoeff_pred_neg_pred_add_one (ℓ := ℓ) (by omega),
      staircaseZCoeff_pred_neg_pred_add_two hℓ,
      staircaseZCoeff_pred_zero_one_eq_zero hℓ,
      staircaseZCoeff_neg_one_eq_zero ℓ ((ℓ : ℤ) - 1) (by omega : -(ℓ : ℤ) + 1 < 0),
      staircaseZCoeff_neg_one_eq_zero ℓ ((ℓ : ℤ) - 1) (by omega : -(ℓ : ℤ) + 2 < 0),
      staircaseZCoeff_neg_one_eq_zero ℓ ((ℓ : ℤ) - 1) (by omega : -(ℓ : ℤ) + 3 < 0)]
    ring

/-- Simplified small-$t$ asymptotic expansion of $Z_1^{[2]}(t)$ to order
$O(t^{N + 1 - \varepsilon})$. -/
theorem staircaseZ_two_one_expansion (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℝ ↦
      staircaseZ 2 1 t -
        (realZeta 2 * t ^ (-1 : ℤ) + realZeta 0 * (-Real.log t) + deriv realZeta 0 -
          realZeta (-1) * realZeta 0 * t))
      =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ ((N : ℝ) + 1 - ε)) := by
  let S₀ : Finset ℤ := {-1, 0, 1}
  have hbig :
      (fun t : ℝ ↦
        staircaseZ 2 1 t -
          (realZeta 2 * t ^ (-1 : ℤ) + realZeta 0 * (-Real.log t) + deriv realZeta 0 -
            realZeta (-1) * realZeta 0 * t))
        =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (((N + 1 : ℕ) : ℝ) + 1 - ε)) := by
    refine staircaseZ_expansion_of_subset hε S₀ (fun a ha ↦ ?_) (fun a ha hnot b _ ↦ ?_) fun t ↦ ?_
    · rw [mem_staircaseExpSet, mem_staircasePoleSet]
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> first | exact ⟨Or.inr (by omega), by omega⟩ |
        exact ⟨Or.inl (by omega), by omega⟩
    · rw [mem_staircaseExpSet, mem_staircasePoleSet] at ha
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact staircaseZCoeff_two_one_eq_zero_of_two_le (by omega) b
    · have h11 : staircaseZCoeff 2 1 1 1 = 0 :=
        staircaseZCoeff_of_nonneg_not_mem (by decide) (by rw [mem_staircasePoleSet]; decide) 1
          |>.trans (by simp)
      simp only [S₀, Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
        Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, pow_zero, pow_one, zpow_zero, zpow_one, mul_one,
        staircaseZCoeff_two_one_neg_one, staircaseZCoeff_two_one_zero_zero,
        staircaseZCoeff_two_one_zero_one, staircaseZCoeff_two_one_one, h11,
        staircaseZCoeff_neg_one_eq_zero 2 1 (by decide : (-1 : ℤ) < 0)]
      ring
  refine hbig.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 _).le,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 _).le]
  exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by push_cast; linarith)

/-- Simplified small-$t$ asymptotic expansion of $Z_2^{[3]}(t)$ to order
$O(t^{N + 1 - \varepsilon})$. -/
theorem staircaseZ_three_two_expansion (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℝ ↦
      staircaseZ 3 2 t -
        (realZeta 2 * realZeta 3 * t ^ (-2 : ℤ) +
          realZeta 0 * realZeta 2 * t ^ (-1 : ℤ) +
          realZeta (-1) * realZeta 0 * (-Real.log t) +
          (deriv realZeta (-1) * realZeta 0 + realZeta (-1) * deriv realZeta 0)))
      =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ ((N : ℝ) + 1 - ε)) := by
  let S₀ : Finset ℤ := {-2, -1, 0}
  refine staircaseZ_expansion_of_subset hε S₀ (fun a ha ↦ ?_) (fun a ha hnot b _ ↦ ?_) fun t ↦ ?_
  · rw [mem_staircaseExpSet, mem_staircasePoleSet]
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> exact ⟨Or.inr (by omega), by omega⟩
  · rw [mem_staircaseExpSet, mem_staircasePoleSet] at ha
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact staircaseZCoeff_pred_eq_zero_of_pos (ℓ := 3) (by decide) (by omega) b
  · simp only [S₀, Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0} : Finset ℤ)),
      Finset.sum_pair (by decide : (-1 : ℤ) ≠ 0), Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, pow_zero, pow_one, zpow_zero, mul_one, staircaseZCoeff_three_two_neg_two,
      staircaseZCoeff_three_two_neg_one, staircaseZCoeff_three_two_zero_zero,
      staircaseZCoeff_three_two_zero_one,
      staircaseZCoeff_neg_one_eq_zero 3 2 (by decide : (-2 : ℤ) < 0),
      staircaseZCoeff_neg_one_eq_zero 3 2 (by decide : (-1 : ℤ) < 0)]
    ring

/-! ### All-orders Poincaré expansions for $U_\ell$, $V_\ell$, and $h_\ell$ ($\ell \ge 4$) -/

private lemma constA_one_mul_zetaProdConst {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (zetaProdConst ℓ)⁻¹ * (realZeta 0 * zetaProdConst (ℓ - 1)) = constA ℓ 1 := by
  have hrec := zetaProdConst_succ (n := ℓ - 1) (by omega)
  rw [show ℓ - 1 + 1 = ℓ by omega, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one,
    show (ℓ : ℝ) - 1 + 1 = (ℓ : ℝ) by ring] at hrec
  have hK : zetaProdConst (ℓ - 1) ≠ 0 := zetaProdConst_ne_zero (ℓ - 1)
  have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : ℓ ≠ 1))
  have hz : realZeta (ℓ : ℝ) ≠ 0 := (realZeta_nat_pos hℓ).ne'
  rw [constA_one, hrec]; field_simp [hK, hℓ1, hz]

private lemma constA_two_mul_zetaProdConst {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (zetaProdConst ℓ)⁻¹ * (realZeta (-1) * realZeta 0 * zetaProdConst (ℓ - 2)) = constA ℓ 2 := by
  have hrec1 := zetaProdConst_succ (n := ℓ - 1) (by omega)
  have hrec2 := zetaProdConst_succ (n := ℓ - 2) (by omega)
  rw [show ℓ - 1 + 1 = ℓ by omega, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one,
    show (ℓ : ℝ) - 1 + 1 = (ℓ : ℝ) by ring] at hrec1
  rw [show ℓ - 2 + 1 = ℓ - 1 by omega, Nat.cast_sub (by omega : 2 ≤ ℓ), Nat.cast_ofNat,
    show (ℓ : ℝ) - 2 + 1 = (ℓ : ℝ) - 1 by ring] at hrec2
  have hK : zetaProdConst (ℓ - 2) ≠ 0 := zetaProdConst_ne_zero (ℓ - 2)
  have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : ℓ ≠ 1))
  have hℓ2 : (ℓ : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : ℓ ≠ 2))
  have hz1 : realZeta (ℓ : ℝ) ≠ 0 := (realZeta_nat_pos (by omega)).ne'
  have hz2 : realZeta ((ℓ : ℝ) - 1) ≠ 0 := by
    simpa [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] using
      (realZeta_nat_pos (j := ℓ - 1) (by omega)).ne'
  rw [constA_two, hrec1, hrec2]; field_simp [hK, hℓ1, hℓ2, hz1, hz2]

private lemma constB_top_eq {ℓ : ℕ} (hℓ : 4 ≤ ℓ) :
    ((ℓ : ℝ) - 1) * (zetaProdConst ℓ)⁻¹ * staircaseZCoeff ℓ ((ℓ : ℤ) - 1) 0 0 =
      constB ℓ (ℓ - 1) := by
  rcases Nat.lt_or_ge ℓ 6 with hlt6 | hge6
  · have h45 : ℓ = 4 ∨ ℓ = 5 := by omega
    rcases h45 with rfl | rfl
    · have hK4 : zetaProdConst 4 = 6 * realZeta 2 * realZeta 3 * realZeta 4 := by
        rw [zetaProdConst_def, show Finset.Icc 2 4 = {2, 3, 4} by decide,
          Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
        norm_num; ring
      have hz2 : realZeta 2 ≠ 0 := (realZeta_nat_pos (by decide)).ne'
      have hz3 : realZeta 3 ≠ 0 := (realZeta_nat_pos (by decide)).ne'
      have hz4 : realZeta 4 ≠ 0 := (realZeta_nat_pos (by decide)).ne'
      rw [constB_def, show (4 : ℕ) - 1 = 3 from rfl, hK4,
        show ((4 : ℕ) : ℤ) - 1 = 3 from rfl, staircaseZCoeff_pred_zero_zero_four]
      norm_num; field_simp [hz2, hz3, hz4]; ring
    · have hK5 : zetaProdConst 5 =
          24 * realZeta 2 * realZeta 3 * realZeta 4 * realZeta 5 := by
        rw [zetaProdConst_def, show Finset.Icc 2 5 = {2, 3, 4, 5} by decide,
          Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_pair (by decide)]
        norm_num; ring
      have hz2 : realZeta 2 ≠ 0 := (realZeta_nat_pos (by decide)).ne'
      have hz3 : realZeta 3 ≠ 0 := (realZeta_nat_pos (by decide)).ne'
      have hz4 : realZeta 4 ≠ 0 := (realZeta_nat_pos (by decide)).ne'
      have hz5 : realZeta 5 ≠ 0 := (realZeta_nat_pos (by decide)).ne'
      rw [constB_def, show (5 : ℕ) - 1 = 4 from rfl, hK5,
        show ((5 : ℕ) : ℤ) - 1 = 4 from rfl, staircaseZCoeff_pred_zero_zero_five]
      norm_num; field_simp [hz2, hz3, hz4, hz5]; ring
  · rw [staircaseZCoeff_pred_zero_zero_six_le hge6, mul_zero, constB_def]
    split_ifs <;> first | rfl | omega

private lemma isLittleO_id_nhdsGT_zero :
    (id : ℝ → ℝ) =o[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  rw [isLittleO_one_iff]; exact tendsto_id.mono_left nhdsWithin_le_nhds

private lemma pow_mul_rpow_isBigO_pow (a M : ℕ) :
    (fun t : ℝ ↦ t ^ a * t ^ ((M : ℝ) + 1 - 1 / 2)) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ M) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
  rw [one_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg ht0.le a),
    Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 _).le,
    Real.norm_of_nonneg (pow_nonneg ht0.le M),
    ← Real.rpow_natCast t a, ← Real.rpow_natCast t M, ← Real.rpow_add ht0]
  exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by linarith)

/-- All-orders Poincaré expansion of the scaled series
$U_\ell(t) = \mathcal{K}_\ell^{-1} t^\ell Z_\ell^{[\ell]}(t)$ in powers of $t$ as $t \to 0^+$
for $\ell \ge 4$. -/
theorem hasAllOrdersPoincareExpansion_scaledZSelf {ℓ : ℕ} (hℓ : 4 ≤ ℓ) :
    HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k t ↦ t ^ k) (scaledZSelf ℓ)
      (constA ℓ) := by
  intro N
  set M := max N 3
  have hge3 : HasPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k t ↦ t ^ k) (scaledZSelf ℓ)
      (constA ℓ) M := by
    rw [hasPoincareExpansion_iff]
    have hbig := staircaseZ_self_expansion_high (by omega : 3 ≤ ℓ) M (ε := 1 / 2) (by norm_num)
    have hmul : (fun t : ℝ ↦ (zetaProdConst ℓ)⁻¹ * t ^ ℓ) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ ℓ) :=
      (isBigO_refl (fun t : ℝ ↦ t ^ ℓ) _).const_mul_left (zetaProdConst ℓ)⁻¹
    refine ((hmul.mul hbig).trans (pow_mul_rpow_isBigO_pow ℓ M)).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range M := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      exact Finset.mem_range.mpr (by rcases hk with rfl | rfl | rfl <;> omega)
    have hsum :
        ∑ k ∈ Finset.range M, t ^ k • constA ℓ k =
          ∑ k ∈ ({0, 1, 2} : Finset ℕ), t ^ k • constA ℓ k := by
      refine (Finset.sum_subset hsub fun k _ hnot ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [constA_of_three_le ℓ (by omega), smul_zero]
    rw [scaledZSelf_apply, hsum, Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [pow_zero, pow_one, smul_eq_mul, one_mul, constA_zero]
    rw [← constA_one_mul_zetaProdConst (by omega), ← constA_two_mul_zetaProdConst (by omega)]
    have hK : zetaProdConst ℓ ≠ 0 := zetaProdConst_ne_zero ℓ
    have hp0 : t ^ ℓ * t ^ (-(ℓ : ℤ)) = 1 := by
      rw [← zpow_natCast t ℓ, ← zpow_add₀ ht.ne', add_neg_cancel, zpow_zero]
    have hp1 : t ^ ℓ * t ^ (-(ℓ : ℤ) + 1) = t := by
      rw [← zpow_natCast t ℓ, ← zpow_add₀ ht.ne',
        show ((ℓ : ℤ) + (-(ℓ : ℤ) + 1)) = 1 by ring, zpow_one]
    have hp2 : t ^ ℓ * t ^ (-(ℓ : ℤ) + 2) = t ^ 2 := by
      rw [← zpow_natCast t ℓ, ← zpow_add₀ ht.ne',
        show ((ℓ : ℤ) + (-(ℓ : ℤ) + 2)) = ((2 : ℕ) : ℤ) by ring, zpow_natCast]
    rw [show (zetaProdConst ℓ)⁻¹ * t ^ ℓ *
        (staircaseZ ℓ (ℓ : ℤ) t -
          (zetaProdConst ℓ * t ^ (-(ℓ : ℤ)) +
            realZeta 0 * zetaProdConst (ℓ - 1) * t ^ (-(ℓ : ℤ) + 1) +
            realZeta (-1) * realZeta 0 * zetaProdConst (ℓ - 2) * t ^ (-(ℓ : ℤ) + 2))) =
        (zetaProdConst ℓ)⁻¹ * t ^ ℓ * staircaseZ ℓ (ℓ : ℤ) t -
          (((zetaProdConst ℓ)⁻¹ * zetaProdConst ℓ) * (t ^ ℓ * t ^ (-(ℓ : ℤ))) +
            ((zetaProdConst ℓ)⁻¹ * (realZeta 0 * zetaProdConst (ℓ - 1))) *
              (t ^ ℓ * t ^ (-(ℓ : ℤ) + 1)) +
            ((zetaProdConst ℓ)⁻¹ * (realZeta (-1) * realZeta 0 * zetaProdConst (ℓ - 2))) *
              (t ^ ℓ * t ^ (-(ℓ : ℤ) + 2))) by ring,
      hp0, hp1, hp2, inv_mul_cancel₀ hK, one_mul]
    ring
  exact hge3.mono (isAsymptoticScale_pow isLittleO_id_nhdsGT_zero) (le_max_left N 3)

/-- All-orders Poincaré expansion of the scaled series
$V_\ell(t) = (\ell - 1)\mathcal{K}_\ell^{-1} t^{\ell-1} Z_{\ell-1}^{[\ell]}(t)$ in powers of
$t$ as $t \to 0^+$ for $\ell \ge 4$. -/
theorem hasAllOrdersPoincareExpansion_scaledZPred {ℓ : ℕ} (hℓ : 4 ≤ ℓ) :
    HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k t ↦ t ^ k) (scaledZPred ℓ)
      (constB ℓ) := by
  intro N
  set M := max N ℓ
  have hge : HasPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k t ↦ t ^ k) (scaledZPred ℓ)
      (constB ℓ) M := by
    rw [hasPoincareExpansion_iff]
    have hbig := staircaseZ_pred_expansion_high hℓ M (ε := 1 / 2) (by norm_num)
    have hmul : (fun t : ℝ ↦ ((ℓ : ℝ) - 1) * (zetaProdConst ℓ)⁻¹ * t ^ (ℓ - 1)) =O[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ t ^ (ℓ - 1)) :=
      (isBigO_refl (fun t : ℝ ↦ t ^ (ℓ - 1)) _).const_mul_left _
    refine ((hmul.mul hbig).trans (pow_mul_rpow_isBigO_pow (ℓ - 1) M)).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hsub : ({0, 1, 2, ℓ - 1} : Finset ℕ) ⊆ Finset.range M := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      exact Finset.mem_range.mpr (by rcases hk with rfl | rfl | rfl | rfl <;> omega)
    have hsum :
        ∑ k ∈ Finset.range M, t ^ k • constB ℓ k =
          ∑ k ∈ ({0, 1, 2, ℓ - 1} : Finset ℕ), t ^ k • constB ℓ k := by
      refine (Finset.sum_subset hsub fun k _ hnot ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hB0 : constB ℓ k = 0 := by rw [constB_def]; split_ifs <;> first | rfl | omega
      rw [hB0, smul_zero]
    have h0ne : (0 : ℕ) ∉ ({1, 2, ℓ - 1} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have h1ne : (1 : ℕ) ∉ ({2, ℓ - 1} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    rw [scaledZPred_apply, hsum, Finset.sum_insert h0ne, Finset.sum_insert h1ne,
      Finset.sum_pair (by omega : (2 : ℕ) ≠ ℓ - 1)]
    simp only [pow_zero, pow_one, smul_eq_mul, one_mul, constB_zero]
    have hK : zetaProdConst ℓ ≠ 0 := zetaProdConst_ne_zero ℓ
    have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : ℓ ≠ 1))
    have hℓ2 : (ℓ : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : ℓ ≠ 2))
    have hℓ3 : (ℓ : ℝ) - 3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : ℓ ≠ 3))
    have hA1 := constA_one_mul_zetaProdConst (ℓ := ℓ) (by omega)
    have hA2 := constA_two_mul_zetaProdConst (ℓ := ℓ) (by omega)
    have hB1 : ((ℓ : ℝ) - 1) * (zetaProdConst ℓ)⁻¹ *
        (realZeta 0 * zetaProdConst (ℓ - 1) / ((ℓ : ℝ) - 2)) = constB ℓ 1 := by
      rw [constB_one, mul_div_assoc', mul_assoc ((ℓ : ℝ) - 1), hA1, constA_one]
      field_simp [hℓ1, hℓ2]
    have hB2 : ((ℓ : ℝ) - 1) * (zetaProdConst ℓ)⁻¹ *
        (realZeta (-1) * realZeta 0 * zetaProdConst (ℓ - 2) / ((ℓ : ℝ) - 3)) = constB ℓ 2 := by
      rw [constB_two, mul_div_assoc', mul_assoc ((ℓ : ℝ) - 1), hA2, constA_two]
      field_simp [hℓ1, hℓ2, hℓ3]
    have hcast : ((ℓ - 1 : ℕ) : ℤ) = (ℓ : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
    have hp0 : t ^ (ℓ - 1) * t ^ (-(ℓ : ℤ) + 1) = 1 := by
      rw [← zpow_natCast t (ℓ - 1), hcast, ← zpow_add₀ ht.ne',
        show ((ℓ : ℤ) - 1 + (-(ℓ : ℤ) + 1)) = 0 by ring, zpow_zero]
    have hp1 : t ^ (ℓ - 1) * t ^ (-(ℓ : ℤ) + 2) = t := by
      rw [← zpow_natCast t (ℓ - 1), hcast, ← zpow_add₀ ht.ne',
        show ((ℓ : ℤ) - 1 + (-(ℓ : ℤ) + 2)) = 1 by ring, zpow_one]
    have hp2 : t ^ (ℓ - 1) * t ^ (-(ℓ : ℤ) + 3) = t ^ 2 := by
      rw [← zpow_natCast t (ℓ - 1), hcast, ← zpow_add₀ ht.ne',
        show ((ℓ : ℤ) - 1 + (-(ℓ : ℤ) + 3)) = ((2 : ℕ) : ℤ) by ring, zpow_natCast]
    rw [← constB_top_eq hℓ, ← hB1, ← hB2,
      show ((ℓ : ℝ) - 1) * (zetaProdConst ℓ)⁻¹ * t ^ (ℓ - 1) *
        (staircaseZ ℓ ((ℓ : ℤ) - 1) t -
          (zetaProdConst ℓ / ((ℓ : ℝ) - 1) * t ^ (-(ℓ : ℤ) + 1) +
            realZeta 0 * zetaProdConst (ℓ - 1) / ((ℓ : ℝ) - 2) * t ^ (-(ℓ : ℤ) + 2) +
            realZeta (-1) * realZeta 0 * zetaProdConst (ℓ - 2) / ((ℓ : ℝ) - 3) *
              t ^ (-(ℓ : ℤ) + 3) +
            staircaseZCoeff ℓ ((ℓ : ℤ) - 1) 0 0)) =
        ((ℓ : ℝ) - 1) * (zetaProdConst ℓ)⁻¹ * t ^ (ℓ - 1) * staircaseZ ℓ ((ℓ : ℤ) - 1) t -
          ((((ℓ : ℝ) - 1) * (zetaProdConst ℓ)⁻¹ * (zetaProdConst ℓ / ((ℓ : ℝ) - 1))) *
              (t ^ (ℓ - 1) * t ^ (-(ℓ : ℤ) + 1)) +
            (((ℓ : ℝ) - 1) * (zetaProdConst ℓ)⁻¹ *
              (realZeta 0 * zetaProdConst (ℓ - 1) / ((ℓ : ℝ) - 2))) *
              (t ^ (ℓ - 1) * t ^ (-(ℓ : ℤ) + 2)) +
            (((ℓ : ℝ) - 1) * (zetaProdConst ℓ)⁻¹ *
              (realZeta (-1) * realZeta 0 * zetaProdConst (ℓ - 2) / ((ℓ : ℝ) - 3))) *
              (t ^ (ℓ - 1) * t ^ (-(ℓ : ℤ) + 3)) +
            t ^ (ℓ - 1) * (((ℓ : ℝ) - 1) * (zetaProdConst ℓ)⁻¹ *
              staircaseZCoeff ℓ ((ℓ : ℤ) - 1) 0 0)) by ring,
      hp0, hp1, hp2, mul_one,
      show ((ℓ : ℝ) - 1) * (zetaProdConst ℓ)⁻¹ * (zetaProdConst ℓ / ((ℓ : ℝ) - 1)) = 1 by
        field_simp [hK, hℓ1]]
    ring
  exact hge.mono (isAsymptoticScale_pow isLittleO_id_nhdsGT_zero) (le_max_left N ℓ)

/-- Power-series coefficient identity identifying `coeff j (mk (constB ℓ) * (mk (constA ℓ))⁻¹)`
with `constC ℓ (j + 1)`. -/
theorem coeff_mk_constB_mul_inv_constA {ℓ : ℕ} (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.mk (constB ℓ) * (PowerSeries.mk (constA ℓ))⁻¹) =
      constC ℓ (j + 1) := by
  let d : ℕ → ℝ := fun k ↦ if k = 0 then 0 else constA ℓ k
  let D : PowerSeries ℝ := PowerSeries.mk d
  let P : PowerSeries ℝ := PowerSeries.mk fun k ↦ (-1 : ℝ) ^ k
  have hd0 : d 0 = 0 := by simp [d]
  have hD0 : PowerSeries.constantCoeff D = 0 := by simp [D, hd0]
  have h1D : 1 + D = PowerSeries.mk (constA ℓ) := by
    ext (_ | _) <;> simp [D, d, PowerSeries.coeff_one]
  have hPD : P.subst D * PowerSeries.mk (constA ℓ) = 1 := by
    have hsub := congrArg
      (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' hD0))
      (PowerSeries.mk_neg_one_pow_mul_one_add_eq_one ℝ)
    rw [map_mul, map_add, map_one, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom,
      h1D] at hsub
    exact hsub
  have hinv : (PowerSeries.mk (constA ℓ))⁻¹ = P.subst D :=
    ((PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr hPD).symm
  rw [hinv, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.succ_eq_add_one, constC_def]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ j := Finset.mem_range_succ_iff.mp hm
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_subst_eq_sum_range P hD0 (j - m)]
  congr 1
  have hstep : ∀ k ∈ Finset.range (j + 1),
      (-1 : ℝ) ^ k * PowerSeries.coeff (j - m) (D ^ k) =
        (-1 : ℝ) ^ k *
          ∑ idx ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 j),
            if m + (∑ i : Fin k, idx i) = j then ∏ i : Fin k, constA ℓ (idx i) else 0 := by
    intro k _
    rw [coeff_pow_eq_sum_piFinset_of_le hd0 k (M := j) (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    simp only [show ((∑ i : Fin k, idx i) = j - m ↔ m + (∑ i : Fin k, idx i) = j) by omega]
    split_ifs with hsum
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hidx i)).1
      simp [d, show idx i ≠ 0 by omega]
    · rfl
  rw [Finset.sum_subset (Finset.range_mono (by omega : j - m + 1 ≤ j + 1)) (fun k hk hnot ↦ by
    have hgt : j - m < k := by simp only [Finset.mem_range] at hk hnot; omega
    have hcoeff0 : PowerSeries.coeff (j - m) (D ^ k) = 0 := by
      rw [coeff_pow_eq_sum_piFinset hd0 k (j - m)]
      refine Finset.sum_eq_zero fun idx hidx ↦ ite_eq_right_iff.mpr fun h ↦ by
        have hge : k ≤ ∑ i : Fin k, idx i :=
          (by simp : k = ∑ _ : Fin k, (1 : ℕ)).trans_le
            (Finset.sum_le_sum fun i _ ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hidx i)).1)
        omega
    simp [hcoeff0])]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  dsimp only [P]
  rw [PowerSeries.coeff_mk, smul_eq_mul]
  exact hstep k hk

/-- All-orders Poincaré expansion of the saddle-point ratio
$h_\ell(t) = (\ell - 1) Z_{\ell-1}^{[\ell]}(t) / Z_\ell^{[\ell]}(t)$ in powers of $t$ as
$t \to 0^+$ for $\ell \ge 4$, with coefficients `constC ℓ`. -/
theorem hasAllOrdersPoincareExpansion_saddleRatio {ℓ : ℕ} (hℓ : 4 ≤ ℓ) :
    HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k t ↦ t ^ k) (saddleRatio ℓ)
      (constC ℓ) := by
  have hdiv := (hasAllOrdersPoincareExpansion_scaledZPred hℓ).div_pow
    isLittleO_id_nhdsGT_zero (hasAllOrdersPoincareExpansion_scaledZSelf hℓ) (by simp)
  have hmul := hdiv.mul_psi isLittleO_id_nhdsGT_zero
  have hcongr_f : (fun t : ℝ ↦ t * (scaledZPred ℓ t / scaledZSelf ℓ t)) =ᶠ[𝓝[>] (0 : ℝ)]
      saddleRatio ℓ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hc : (zetaProdConst ℓ)⁻¹ * t ^ ℓ ≠ 0 :=
      mul_ne_zero (inv_ne_zero (zetaProdConst_ne_zero ℓ)) (pow_ne_zero ℓ ht.ne')
    have hpow : t * t ^ (ℓ - 1) = t ^ ℓ := by
      conv_rhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
    rw [scaledZPred_apply, scaledZSelf_apply, saddleRatio_apply, mul_div_assoc',
      show t * (((ℓ : ℝ) - 1) * (zetaProdConst ℓ)⁻¹ * t ^ (ℓ - 1) *
          staircaseZ ℓ ((ℓ : ℤ) - 1) t) =
        ((zetaProdConst ℓ)⁻¹ * (t * t ^ (ℓ - 1))) *
          (((ℓ : ℝ) - 1) * staircaseZ ℓ ((ℓ : ℤ) - 1) t) by ring,
      hpow,
      show (zetaProdConst ℓ)⁻¹ * t ^ ℓ * staircaseZ ℓ (ℓ : ℤ) t =
        ((zetaProdConst ℓ)⁻¹ * t ^ ℓ) * staircaseZ ℓ (ℓ : ℤ) t from rfl,
      mul_div_mul_left _ _ hc]
  intro N
  refine ((hmul.congr_left hcongr_f) N).congr_coeff fun k _ ↦ ?_
  cases k with
  | zero => simp [constC_zero]
  | succ j => exact coeff_mk_constB_mul_inv_constA j

/-! ### Limits for $h_\ell(t)/t$, $Z_{\ell+1}^{[\ell]}(t)$, and $Z_{\ell+2}^{[\ell]}(t)$ -/

private lemma tendsto_pow_mul_neg_log_pow_nhdsGT_zero {k : ℕ} (hk : 1 ≤ k) (b : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ k * (-Real.log t) ^ b) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [pow_zero, mul_one]
    have hp : Tendsto (fun t : ℝ ↦ t ^ k) (𝓝 (0 : ℝ)) (𝓝 (0 ^ k)) :=
      (continuous_pow k).continuousAt.tendsto
    rw [zero_pow (by omega)] at hp
    exact hp.mono_left nhdsWithin_le_nhds
  · have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
    let r : ℝ := -(1 / (2 * (b : ℝ)))
    have hr : r < 0 := neg_neg_of_pos (by positivity)
    have hpow := (isLittleO_log_rpow_nhdsGT_zero hr).neg_left.pow (Nat.pos_of_ne_zero hb)
    have hmul := (isBigO_refl (fun t : ℝ ↦ t ^ k) (𝓝[>] (0 : ℝ))).mul_isLittleO hpow
    have hbd : (fun t : ℝ ↦ t ^ k * (t ^ r) ^ b) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
      have hrb : r * (b : ℝ) = -1 / 2 := by dsimp only [r]; field_simp [hbpos.ne']
      rw [one_mul, norm_one, Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0.le k)
          (pow_nonneg (Real.rpow_pos_of_pos ht0 r).le b)),
        ← Real.rpow_natCast t k, ← Real.rpow_natCast (t ^ r) b, ← Real.rpow_mul ht0.le,
        ← Real.rpow_add ht0, hrb]
      exact Real.rpow_le_one ht0.le ht1.le (by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith)
    rw [← isLittleO_one_iff (F := ℝ)]
    exact hmul.trans_isBigO hbd

private lemma tendsto_staircaseZ_mul_pow_nhdsGT_zero {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    Tendsto (fun t : ℝ ↦ staircaseZ ℓ (m : ℤ) t * t ^ m) (𝓝[>] (0 : ℝ))
      (𝓝 (staircaseZCoeff ℓ (m : ℤ) (-(m : ℤ)) 0)) := by
  have hexp := staircaseZ_asymptotic_expansion_isBigO ℓ (m : ℤ) 0 (ε := 1 / 2) (by norm_num)
  have hrem_scale : (fun t : ℝ ↦ t ^ m * t ^ ((0 : ℝ) + 1 - 1 / 2)) =o[𝓝[>] (0 : ℝ)]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [isLittleO_one_iff]
    have htend : Tendsto (fun t : ℝ ↦ t ^ ((m : ℝ) + 1 / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hmpos : (0 : ℝ) < (m : ℝ) + 1 / 2 := by positivity
      have h0 : Tendsto (fun t : ℝ ↦ t ^ ((m : ℝ) + 1 / 2)) (𝓝 0)
          (𝓝 ((0 : ℝ) ^ ((m : ℝ) + 1 / 2))) :=
        (Real.continuousAt_rpow_const 0 ((m : ℝ) + 1 / 2) (Or.inr hmpos.le)).tendsto
      rw [Real.zero_rpow hmpos.ne'] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← Real.rpow_natCast t m, ← Real.rpow_add ht]; congr 1; ring
  have hrem := ((isBigO_refl (fun t : ℝ ↦ t ^ m) (𝓝[>] (0 : ℝ))).mul hexp).trans_isLittleO
    (hrem_scale.congr_left fun t ↦ by simp)
  have hsum_tend :
      Tendsto (fun t : ℝ ↦
        (∑ a ∈ staircaseExpSet ℓ (m : ℤ) 0,
          ∑ b ∈ Finset.range 2,
            staircaseZCoeff ℓ (m : ℤ) a b * t ^ a * (-Real.log t) ^ b) * t ^ m)
        (𝓝[>] (0 : ℝ)) (𝓝 (staircaseZCoeff ℓ (m : ℤ) (-(m : ℤ)) 0)) := by
    have hlead : -(m : ℤ) ∈ staircaseExpSet ℓ (m : ℤ) 0 :=
      mem_staircaseExpSet.mpr ⟨Or.inr (mem_staircasePoleSet.mpr ⟨le_rfl, by omega⟩), by omega⟩
    have hrest :
        Tendsto (fun t : ℝ ↦
          ∑ a ∈ (staircaseExpSet ℓ (m : ℤ) 0).erase (-(m : ℤ)),
            ∑ b ∈ Finset.range 2,
              staircaseZCoeff ℓ (m : ℤ) a b * (t ^ (m + a).toNat * (-Real.log t) ^ b))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using tendsto_finsetSum ((staircaseExpSet ℓ (m : ℤ) 0).erase (-(m : ℤ)))
        (a := fun _ ↦ (0 : ℝ)) fun a ha ↦ by
          have hmem := mem_staircaseExpSet.mp (Finset.mem_of_mem_erase ha)
          have hne : a ≠ -(m : ℤ) := (Finset.mem_erase.mp ha).1
          have hk : 1 ≤ (m + a).toNat := by
            rcases hmem.1 with ha0 | hpole
            · omega
            · rw [mem_staircasePoleSet] at hpole; omega
          simpa using tendsto_finsetSum (Finset.range 2) (a := fun _ ↦ (0 : ℝ)) fun b _ ↦ by
            simpa using (tendsto_pow_mul_neg_log_pow_nhdsGT_zero hk b).const_mul
              (staircaseZCoeff ℓ (m : ℤ) a b)
    refine (by simpa using tendsto_const_nhds.add hrest :
      Tendsto (fun t : ℝ ↦ staircaseZCoeff ℓ (m : ℤ) (-(m : ℤ)) 0 +
        ∑ a ∈ (staircaseExpSet ℓ (m : ℤ) 0).erase (-(m : ℤ)),
          ∑ b ∈ Finset.range 2,
            staircaseZCoeff ℓ (m : ℤ) a b * (t ^ (m + a).toNat * (-Real.log t) ^ b))
        (𝓝[>] (0 : ℝ)) (𝓝 (staircaseZCoeff ℓ (m : ℤ) (-(m : ℤ)) 0))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← Finset.add_sum_erase _ _ hlead, add_mul]
    have h1 := staircaseZCoeff_neg_one_eq_zero ℓ (m : ℤ) (by omega : -(m : ℤ) < 0)
    have hlead_eq :
        (∑ b ∈ Finset.range 2,
          staircaseZCoeff ℓ (m : ℤ) (-(m : ℤ)) b * t ^ (-(m : ℤ)) * (-Real.log t) ^ b) * t ^ m =
          staircaseZCoeff ℓ (m : ℤ) (-(m : ℤ)) 0 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        mul_one, h1, zero_mul, add_zero]
      rw [mul_assoc, ← zpow_natCast t m, ← zpow_add₀ ht.ne', neg_add_cancel, zpow_zero, mul_one]
    rw [hlead_eq, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hmem := mem_staircaseExpSet.mp (Finset.mem_of_mem_erase ha)
    have hne : a ≠ -(m : ℤ) := (Finset.mem_erase.mp ha).1
    have hge : -(m : ℤ) + 1 ≤ a := by
      rcases hmem.1 with ha0 | hpole
      · omega
      · rw [mem_staircasePoleSet] at hpole; omega
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hpow_eq : t ^ a * t ^ m = t ^ (m + a).toNat := by
      rw [← zpow_natCast t m, ← zpow_natCast t (m + a).toNat, ← zpow_add₀ ht.ne']
      congr 1; omega
    calc staircaseZCoeff ℓ (m : ℤ) a b * (t ^ (m + a).toNat * (-Real.log t) ^ b)
        = staircaseZCoeff ℓ (m : ℤ) a b * ((t ^ a * t ^ m) * (-Real.log t) ^ b) := by
          rw [hpow_eq]
      _ = staircaseZCoeff ℓ (m : ℤ) a b * t ^ a * (-Real.log t) ^ b * t ^ m := by ring
  have hzero : Tendsto (fun t : ℝ ↦
      t ^ m * (staircaseZ ℓ (m : ℤ) t -
        ∑ a ∈ staircaseExpSet ℓ (m : ℤ) 0,
          ∑ b ∈ Finset.range 2, staircaseZCoeff ℓ (m : ℤ) a b * t ^ a * (-Real.log t) ^ b))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (isLittleO_one_iff (F := ℝ)).mp hrem
  simpa [mul_sub, mul_comm] using hzero.add hsum_tend

/-- Leading small-$t$ linear asymptotic $h_\ell(t) / t \to 1$ as $t \to 0^+$ for all $\ell \ge 2$.
-/
theorem tendsto_saddleRatio_div_id {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Tendsto (fun t : ℝ ↦ saddleRatio ℓ t / t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h1 := tendsto_staircaseZ_mul_pow_nhdsGT_zero (ℓ := ℓ) (m := ℓ - 1) (by omega) (by omega)
  have h2 := tendsto_staircaseZ_mul_pow_nhdsGT_zero (ℓ := ℓ) (m := ℓ) (by omega) (by omega)
  rw [show (-((ℓ - 1 : ℕ) : ℤ)) = -(ℓ : ℤ) + 1 by omega,
    show ((ℓ - 1 : ℕ) : ℤ) = (ℓ : ℤ) - 1 by omega,
    staircaseZCoeff_pred_neg_pred hℓ] at h1
  rw [staircaseZCoeff_self_neg_self (by omega)] at h2
  have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : ℓ ≠ 1))
  have hnum : Tendsto (fun t : ℝ ↦ ((ℓ : ℝ) - 1) * (staircaseZ ℓ ((ℓ : ℤ) - 1) t * t ^ (ℓ - 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 (zetaProdConst ℓ)) := by
    simpa [mul_div_cancel₀ _ hℓ1] using h1.const_mul ((ℓ : ℝ) - 1)
  have hdiv := hnum.div h2 (zetaProdConst_ne_zero ℓ)
  rw [div_self (zetaProdConst_ne_zero ℓ)] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hpow : t * t ^ (ℓ - 1) = t ^ ℓ := by
    conv_rhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
  have hpow_ne : t ^ (ℓ - 1) ≠ 0 := pow_ne_zero (ℓ - 1) ht.ne'
  rw [Pi.div_apply, saddleRatio_apply, div_div, ← hpow,
    show ((ℓ : ℝ) - 1) * (staircaseZ ℓ ((ℓ : ℤ) - 1) t * t ^ (ℓ - 1)) =
      ((ℓ : ℝ) - 1) * staircaseZ ℓ ((ℓ : ℤ) - 1) t * t ^ (ℓ - 1) by ring,
    show staircaseZ ℓ (ℓ : ℤ) t * (t * t ^ (ℓ - 1)) =
      staircaseZ ℓ (ℓ : ℤ) t * t * t ^ (ℓ - 1) by ring,
    mul_div_mul_right _ _ hpow_ne]

/-- Leading small-$t$ asymptotic $t^{\ell+1} Z_{\ell+1}^{[\ell]}(t) \to \ell \mathcal{K}_\ell$
as $t \to 0^+$ for all $\ell \ge 2$. -/
theorem tendsto_staircaseZ_succ_mul_pow_nhdsGT_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Tendsto (fun t : ℝ ↦ staircaseZ ℓ ((ℓ : ℤ) + 1) t * t ^ (ℓ + 1)) (𝓝[>] (0 : ℝ))
      (𝓝 ((ℓ : ℝ) * zetaProdConst ℓ)) := by
  have h := tendsto_staircaseZ_mul_pow_nhdsGT_zero (ℓ := ℓ) (m := ℓ + 1) (by omega) (by omega)
  have hlim : staircaseZCoeff ℓ ((ℓ + 1 : ℕ) : ℤ) (-((ℓ + 1 : ℕ) : ℤ)) 0 =
      (ℓ : ℝ) * zetaProdConst ℓ := by
    rw [staircaseZCoeff_neg_self_eq (by omega) (by omega), Nat.add_sub_cancel, zetaProdConst_def,
      nat_factorial_pred_mul (by omega : 1 ≤ ℓ)]
    ring
  rw [hlim] at h
  simpa using h

/-- Leading small-$t$ asymptotic $t^{\ell+2} Z_{\ell+2}^{[\ell]}(t) \to
\ell(\ell + 1)\mathcal{K}_\ell$ as $t \to 0^+$ for all $\ell \ge 2$. -/
theorem tendsto_staircaseZ_add_two_mul_pow_nhdsGT_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Tendsto (fun t : ℝ ↦ staircaseZ ℓ ((ℓ : ℤ) + 2) t * t ^ (ℓ + 2)) (𝓝[>] (0 : ℝ))
      (𝓝 ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * zetaProdConst ℓ)) := by
  have h := tendsto_staircaseZ_mul_pow_nhdsGT_zero (ℓ := ℓ) (m := ℓ + 2) (by omega) (by omega)
  have hlim : staircaseZCoeff ℓ ((ℓ + 2 : ℕ) : ℤ) (-((ℓ + 2 : ℕ) : ℤ)) 0 =
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) * zetaProdConst ℓ := by
    rw [staircaseZCoeff_neg_self_eq (by omega) (by omega), show ℓ + 2 - 1 = ℓ + 1 by omega,
      zetaProdConst_def, nat_factorial_pred_mul (by omega : 1 ≤ ℓ + 1), Nat.add_sub_cancel,
      nat_factorial_pred_mul (by omega : 1 ≤ ℓ)]
    push_cast; ring
  rw [hlim] at h
  simpa using h

end Papers.arxiv_2506_06894
