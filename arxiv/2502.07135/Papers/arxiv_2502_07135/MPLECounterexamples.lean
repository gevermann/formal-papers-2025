module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Galanis, Leslie Ann Goldberg,
   Xusheng Zhang, "One-Shot Learning for k-SAT", arXiv:2502.07135,
   https://arxiv.org/abs/2502.07135, DOI: https://doi.org/10.1016/j.ic.2025.105385. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07135.Defs
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Literal Counterexamples for MPLE Bounds in Weighted $k$-SAT

This module proves rigorous disproofs of three literally interpreted statements from
`arXiv:2502.07135` (`arxiv_sub3.tex`), showing why the
corresponding hypotheses require localization (compactness in $\beta$, fixed-level vs.
exponential failure probability) when stated precisely:

1. **`(eq: GKK bound 2)` (`gkk_second_deriv_inf_real_eq_zero`)**: On the empty formula with all-true
   assignment, all $n$ variables are flippable, yet the infimum over all $\beta \in \mathbb{R}$ of
   $-\partial^2 F(\beta; \sigma)/\partial \beta^2$ equals $0$, not $\Omega(n)$, because
   $e^\beta / (e^\beta + 1)^2 \to 0$ as $\beta \to +\infty$.
2. **`thm: consistent` (`thm_consistent_literal_false`, `thm_consistent_emptyFormula_nonvacuous`)**:
   At $\beta^* = 0, d = 3, k = 30$ (satisfying `(eq:k/2 condition 2)`), on the empty formula the
   Gibbs distribution is uniform and central binomial fluctuations give constant probability bounded
   away from $0$ that $|\hat{\beta}_{\mathrm{MPLE}} - 0| > C/\sqrt{n}$, refuting the literal
   $1 - e^{-\Omega(n)}$ bound for $O(n^{-1/2})$ error.
3. **`thm: algo bound` (`thm_algo_bound_literal_false`)**: For any $B > 0$, $d, k \ge 3$,
   constants $C, c > 0$, and arbitrary estimator sequence, Le Cam's two-point $\chi^2$ method
   between $\beta = 0$ and $\beta = 3C/\sqrt{n}$ on the empty formula rules out simultaneous
   $1 - e^{-cn}$ concentration at error $C/\sqrt{n}$.

## Main declarations

- `Papers.arxiv_2502_07135.gkk_second_deriv_inf_real_eq_zero`
- `Papers.arxiv_2502_07135.thm_consistent_emptyFormula_nonvacuous`
- `Papers.arxiv_2502_07135.thm_consistent_literal_false`
- `Papers.arxiv_2502_07135.thm_algo_bound_literal_false`

## Source correspondence

- `arxiv_sub3.tex`:
  - `(eq: GKK bound 2)` (`arxiv_sub3.tex:387`): `gkk_second_deriv_inf_real_eq_zero`.
  - `thm: consistent` (`arxiv_sub3.tex:351-366`): `thm_consistent_emptyFormula_nonvacuous`,
    `thm_consistent_literal_false`.
  - `thm: algo bound` (`arxiv_sub3.tex:135-149`): `thm_algo_bound_literal_false`.
-/

public section

namespace Papers.arxiv_2502_07135

open Finset

/-! ### 1. Empty Formula Identities and `(eq: GKK bound 2)` Disproof -/

section EmptyFormulaHelpers

private lemma flippableCount_emptyFormula (n k : ℕ) (σ : Fin n → Bool) :
    flippableCount (KSATFormula.emptyFormula n k) σ = n := by
  rw [flippableCount_def, Finset.filter_true_of_mem fun v _ ↦ KSATFormula.isFlippable_iff.mpr
    ⟨KSATFormula.satisfies_emptyFormula σ, KSATFormula.satisfies_emptyFormula _⟩,
    Finset.card_univ, Fintype.card_fin]

private lemma flippableTrueCount_emptyFormula (n k : ℕ) (σ : Fin n → Bool) :
    flippableTrueCount (KSATFormula.emptyFormula n k) σ = trueCount σ := by
  rw [flippableTrueCount_def, trueCount_def]
  congr 1; ext v; simp

private lemma flippableFalseCount_emptyFormula (n k : ℕ) (σ : Fin n → Bool) :
    flippableFalseCount (KSATFormula.emptyFormula n k) σ = falseCount σ := by
  rw [flippableFalseCount_def, falseCount_def]
  congr 1; ext v; simp

private lemma mpleEst_emptyFormula (n k : ℕ) {σ : Fin n → Bool} (h0 : 0 < trueCount σ)
    (hn : trueCount σ < n) :
    mpleEst (KSATFormula.emptyFormula n k) σ =
      Real.log ((trueCount σ : ℝ) / ((n - trueCount σ : ℕ) : ℝ)) := by
  have hu : HasUniqueMPLE (KSATFormula.emptyFormula n k) σ := by
    rw [hasUniqueMPLE_iff, flippableTrueCount_emptyFormula, flippableFalseCount_emptyFormula,
      falseCount_eq]
    omega
  rw [mpleEst_of_hasUniqueMPLE hu, flippableTrueCount_emptyFormula,
    flippableFalseCount_emptyFormula, falseCount_eq]

private lemma gibbsPartition_emptyFormula (n k : ℕ) (β : ℝ) :
    gibbsPartition (KSATFormula.emptyFormula n k) β = (1 + Real.exp β) ^ n := by
  rw [gibbsPartition_def]
  have h1 : (∑ σ : Fin n → Bool,
      if (KSATFormula.emptyFormula n k).Satisfies σ then gibbsWeight β σ else 0) =
      ∑ σ : Fin n → Bool, ∏ i : Fin n, if σ i = true then Real.exp β else 1 := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [ite_eq_left_of_eq_true _ _ (eq_true (KSATFormula.satisfies_emptyFormula σ)),
      gibbsWeight_def]
    have hsum : β * (trueCount σ : ℝ) = ∑ i : Fin n, if σ i = true then β else 0 := by
      rw [trueCount_def, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by cases σ i <;> simp
    rw [hsum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by cases σ i <;> simp
  rw [h1, ← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) ↦ if b = true then Real.exp β else 1)]
  simp [add_comm]

private lemma gibbsProb_emptyFormula (n k : ℕ) (β : ℝ) (σ : Fin n → Bool) :
    gibbsProb (KSATFormula.emptyFormula n k) β σ =
      gibbsWeight β σ / (1 + Real.exp β) ^ n := by
  rw [gibbsProb_of_satisfies (KSATFormula.satisfies_emptyFormula σ), gibbsPartition_emptyFormula]

private lemma gibbsProb_emptyFormula_zero (n k : ℕ) (σ : Fin n → Bool) :
    gibbsProb (KSATFormula.emptyFormula n k) 0 σ = 1 / (2 : ℝ) ^ n := by
  rw [gibbsProb_emptyFormula, gibbsWeight_def, zero_mul, Real.exp_zero]; norm_num

private lemma exp_neg_mul_lt_inv_mul_exp {A B c : ℝ} (hB : 0 < B) (hc : 0 < c) {n : ℕ}
    (hn : (A + Real.log B) / c < n) : Real.exp (-c * n) < (1 / B) * Real.exp (-A) := by
  have hexp := Real.exp_lt_exp.mpr ((div_lt_iff₀' hc).mp hn)
  rw [Real.exp_add, Real.exp_log hB] at hexp
  have hinv := (inv_lt_inv₀ (Real.exp_pos _) (by positivity)).mpr hexp
  rwa [← Real.exp_neg, show -(c * (n : ℝ)) = -c * n by ring,
    show (Real.exp A * B)⁻¹ = (1 / B) * Real.exp (-A) by rw [Real.exp_neg]; ring] at hinv

end EmptyFormulaHelpers

/-- On the empty formula with all-true assignment and `n ≥ 1`, all `n` variables are flippable
and the negative second derivative of `logPseudoLikelihood` is strictly positive for all `β : ℝ`,
yet its infimum over all `β ∈ ℝ` equals `0`. -/
theorem gkk_second_deriv_inf_real_eq_zero (n k : ℕ) (hn : 1 ≤ n) :
    (KSATFormula.emptyFormula n k).InClass 3 ∧
      (KSATFormula.emptyFormula n k).Satisfies (allTrue n) ∧
      flippableCount (KSATFormula.emptyFormula n k) (allTrue n) = n ∧
      (∀ β : ℝ,
        0 < -deriv (fun b ↦ mpleGrad (KSATFormula.emptyFormula n k) b (allTrue n)) β) ∧
      sInf (Set.range fun β : ℝ ↦
        -deriv (fun b ↦ mpleGrad (KSATFormula.emptyFormula n k) b (allTrue n)) β) = 0 := by
  have hSat := KSATFormula.satisfies_emptyFormula (n := n) (k := k) (allTrue n)
  have hFlip := flippableCount_emptyFormula n k (allTrue n)
  have hDeriv : ∀ β : ℝ, -deriv (fun b ↦ mpleGrad (KSATFormula.emptyFormula n k) b (allTrue n)) β =
      (Real.exp β / (Real.exp β + 1) ^ 2) * (n : ℝ) := fun β ↦ by
    rw [(hasDerivAt_mpleGrad hSat β).deriv, hFlip]; ring
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hPos : ∀ β : ℝ,
      0 < -deriv (fun b ↦ mpleGrad (KSATFormula.emptyFormula n k) b (allTrue n)) β :=
    fun β ↦ by rw [hDeriv β]; positivity
  have hbb : BddBelow (Set.range fun β : ℝ ↦
      -deriv (fun b ↦ mpleGrad (KSATFormula.emptyFormula n k) b (allTrue n)) β) :=
    ⟨0, fun _ ⟨b, hb⟩ ↦ hb ▸ (hPos b).le⟩
  refine ⟨KSATFormula.emptyFormula_inClass n k 3, hSat, hFlip, hPos,
    le_antisymm ?_ (le_csInf ⟨_, 0, rfl⟩ fun _ ⟨β, hb⟩ ↦ hb ▸ (hPos β).le)⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let β := Real.log ((n : ℝ) / ε)
  have hExp : Real.exp β = (n : ℝ) / ε := Real.exp_log (div_pos hnPos hε)
  have hle := csInf_le hbb ⟨β, rfl⟩
  have hfrac : Real.exp β / (Real.exp β + 1) ^ 2 < 1 / Real.exp β := by
    rw [div_lt_div_iff₀ (by positivity) (Real.exp_pos β)]; nlinarith [Real.exp_pos β]
  have hBound : (Real.exp β / (Real.exp β + 1) ^ 2) * (n : ℝ) < ε := by
    calc (Real.exp β / (Real.exp β + 1) ^ 2) * (n : ℝ)
      _ < (1 / Real.exp β) * (n : ℝ) := mul_lt_mul_of_pos_right hfrac hnPos
      _ = ε := by rw [hExp]; field_simp [hnPos.ne', hε.ne']
  linarith [hDeriv β]

/-! ### 2. Literal `thm: consistent` Disproof -/

section ConsistentDisproof

/-- Non-vacuity of the parameter regime `β* = 0, d = 3, k = 30` under the `(k/2)` degree
condition. -/
theorem thm_consistent_emptyFormula_nonvacuous :
    (3 : ℕ) ≥ 3 ∧ (30 : ℕ) ≥ 3 ∧
      (3 : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt 30)) *
        (1 + Real.exp (-|(0 : ℝ)|)) ^ ((30 : ℝ) / 2) ∧
      ∀ n : ℕ,
        (KSATFormula.emptyFormula n 30).InClass 3 ∧
          (KSATFormula.emptyFormula n 30).IsSatisfiable := by
  refine ⟨le_rfl, by omega, ?_, fun n ↦
    ⟨KSATFormula.emptyFormula_inClass n 30 3, KSATFormula.isSatisfiable_emptyFormula n 30⟩⟩
  simp only [abs_zero, neg_zero, Real.exp_zero]
  have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp3 : Real.exp 3 < 21 := by
    rw [show Real.exp (3 : ℝ) = Real.exp 1 ^ 3 by simp [← Real.exp_nat_mul]]
    nlinarith [(Real.exp_pos 1).le, sq_nonneg (Real.exp 1)]
  have hsqrt : Real.sqrt 30 < 6 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hpow : ((1 + 1 : ℝ) ^ ((30 : ℝ) / 2)) = 32768 := by
    norm_num [show (30 : ℝ) / 2 = ((15 : ℕ) : ℝ) by norm_num]
  rw [hpow, one_div, mul_comm, ← div_eq_mul_inv,
    le_div_iff₀ (mul_pos (Real.exp_pos 3) (by positivity))]
  nlinarith [Real.exp_pos 3, Real.sqrt_nonneg 30]

private lemma card_trueCount_eq (n j : ℕ) :
    (Finset.univ.filter (fun σ : Fin n → Bool ↦ trueCount σ = j)).card = Nat.choose n j := by
  calc (Finset.univ.filter (fun σ : Fin n → Bool ↦ trueCount σ = j)).card
    _ = ((Finset.univ : Finset (Fin n)).powersetCard j).card := by
      refine Finset.card_bij (fun σ _ ↦ Finset.univ.filter fun i ↦ σ i = true) ?_ ?_ ?_
      · intro σ hσ
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [← trueCount_def, (Finset.mem_filter.mp hσ).2]⟩
      · intro σ₁ _ σ₂ _ hEq; funext i
        have hi : i ∈ Finset.univ.filter (fun v ↦ σ₁ v = true) ↔
            i ∈ Finset.univ.filter (fun v ↦ σ₂ v = true) := by rw [hEq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp_all
      · intro S hS
        refine ⟨fun i ↦ decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          by ext i; simp⟩
        rw [trueCount_def, show Finset.univ.filter (fun i : Fin n ↦ decide (i ∈ S) = true) = S
          by ext i; simp, (Finset.mem_powersetCard.mp hS).2]
    _ = Nat.choose n j := by simp

private lemma centralBinom_div_four_pow_ge :
    ∀ m : ℕ, 1 ≤ m → 1 / (2 * Real.sqrt m) ≤ (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => norm_num [Nat.centralBinom]
    | succ k =>
      have ih' := ih (by omega)
      have hrec : ((k + 2 : ℕ) : ℝ) * (Nat.centralBinom (k + 2) : ℝ) =
          2 * (2 * ((k + 1 : ℕ) : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ (k + 1)
      have hk2 : (0 : ℝ) < k + 2 := by positivity
      have hcb : (Nat.centralBinom (k + 2) : ℝ) / (4 : ℝ) ^ (k + 2) =
          ((2 * ((k + 1 : ℕ) : ℝ) + 1) / (2 * ((k + 2 : ℕ) : ℝ))) *
            ((Nat.centralBinom (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1)) := by
        rw [show (4 : ℝ) ^ (k + 2) = 4 * (4 : ℝ) ^ (k + 1) by ring]
        field_simp [hk2.ne']; nlinarith [hrec]
      have hstep : 1 / (2 * Real.sqrt (k + 2 : ℕ)) ≤
          ((2 * ((k + 1 : ℕ) : ℝ) + 1) / (2 * ((k + 2 : ℕ) : ℝ))) *
            (1 / (2 * Real.sqrt (k + 1 : ℕ))) := by
        have hs1 : 0 < Real.sqrt (k + 1 : ℕ) := by positivity
        have hs2 : 0 < Real.sqrt (k + 2 : ℕ) := by positivity
        rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : (2 * ((k + 2 : ℕ) : ℝ) * Real.sqrt (k + 1 : ℕ)) ^ 2 ≤
            ((2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.sqrt (k + 2 : ℕ)) ^ 2 := by
          simp_rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          push_cast; nlinarith
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k + 2 : ℕ)) hs1.le,
          mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k + 1 : ℕ) + 1) hs2.le]
      rw [hcb]
      exact hstep.trans (mul_le_mul_of_nonneg_left ih' (by positivity))

private lemma choose_two_mul_add_ge (m L : ℕ) (hL : 2 * L ≤ m) :
    ∀ r : ℕ, r ≤ L →
      (Nat.centralBinom m : ℝ) * (((m - L : ℕ) : ℝ) / ((m + L : ℕ) : ℝ)) ^ L ≤
        (Nat.choose (2 * m) (m + r) : ℝ) := by
  intro r hr
  have hp_nn : 0 ≤ ((m - L : ℕ) : ℝ) / ((m + L : ℕ) : ℝ) := by positivity
  have hp_le : ((m - L : ℕ) : ℝ) / ((m + L : ℕ) : ℝ) ≤ 1 := by
    rcases eq_or_lt_of_le (Nat.zero_le (m + L)) with h0 | hpos
    · have : m = 0 := by omega
      subst this; simp
    · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (by exact_mod_cast (by omega : m - L ≤ m + L))
  have hpow : (((m - L : ℕ) : ℝ) / ((m + L : ℕ) : ℝ)) ^ L ≤
      (((m - L : ℕ) : ℝ) / ((m + L : ℕ) : ℝ)) ^ r := pow_le_pow_of_le_one hp_nn hp_le hr
  have hrec : ∀ s : ℕ, s ≤ L →
      (Nat.centralBinom m : ℝ) * (((m - L : ℕ) : ℝ) / ((m + L : ℕ) : ℝ)) ^ s ≤
        (Nat.choose (2 * m) (m + s) : ℝ) := by
    intro s hs
    induction s with
    | zero => simp [Nat.centralBinom_eq_two_mul_choose]
    | succ s ih =>
      have hmL_pos : (0 : ℝ) < ((m + L : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hch := Nat.choose_succ_right_eq (2 * m) (m + s)
      rw [show 2 * m - (m + s) = m - s by omega] at hch
      have hchR : (Nat.choose (2 * m) (m + s + 1) : ℝ) * ((m + s + 1 : ℕ) : ℝ) =
          (Nat.choose (2 * m) (m + s) : ℝ) * ((m - s : ℕ) : ℝ) := by exact_mod_cast hch
      have hstep : (((m - L : ℕ) : ℝ) / ((m + L : ℕ) : ℝ)) *
          (Nat.choose (2 * m) (m + s) : ℝ) ≤ (Nat.choose (2 * m) (m + (s + 1)) : ℝ) := by
        have hle1 : ((m - L : ℕ) : ℝ) ≤ ((m - s : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m - L ≤ m - s)
        have hle2 : ((m + s + 1 : ℕ) : ℝ) ≤ ((m + L : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m + s + 1 ≤ m + L)
        rw [div_mul_eq_mul_div, div_le_iff₀ hmL_pos]
        calc ((m - L : ℕ) : ℝ) * (Nat.choose (2 * m) (m + s) : ℝ)
          _ ≤ (Nat.choose (2 * m) (m + s) : ℝ) * ((m - s : ℕ) : ℝ) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)
          _ = (Nat.choose (2 * m) (m + s + 1) : ℝ) * ((m + s + 1 : ℕ) : ℝ) := hchR.symm
          _ ≤ (Nat.choose (2 * m) (m + (s + 1)) : ℝ) * ((m + L : ℕ) : ℝ) := by
            rw [Nat.add_assoc]; exact mul_le_mul_of_nonneg_left hle2 (Nat.cast_nonneg _)
      calc (Nat.centralBinom m : ℝ) * (((m - L : ℕ) : ℝ) / ((m + L : ℕ) : ℝ)) ^ (s + 1)
        _ = (((m - L : ℕ) : ℝ) / ((m + L : ℕ) : ℝ)) *
            ((Nat.centralBinom m : ℝ) * (((m - L : ℕ) : ℝ) / ((m + L : ℕ) : ℝ)) ^ s) := by ring
        _ ≤ (((m - L : ℕ) : ℝ) / ((m + L : ℕ) : ℝ)) * (Nat.choose (2 * m) (m + s) : ℝ) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) hp_nn
        _ ≤ (Nat.choose (2 * m) (m + (s + 1)) : ℝ) := hstep
  exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans (hrec r hr)

private lemma one_sub_div_add_pow_ge {m L : ℕ} (hL : 2 * L ≤ m) (hm : 1 ≤ m) :
    Real.exp (-(2 * (L : ℝ) ^ 2 / ((m : ℝ) - L))) ≤
      (((m - L : ℕ) : ℝ) / ((m + L : ℕ) : ℝ)) ^ L := by
  have hsub_pos : (0 : ℝ) < (m : ℝ) - L := by
    have : (L : ℝ) < m := by exact_mod_cast (by omega : L < m)
    linarith
  have hadd_pos : (0 : ℝ) < (m + L : ℕ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((m - L : ℕ) : ℝ) = (m : ℝ) - L := Nat.cast_sub (by omega)
  have hle : ((m + L : ℕ) : ℝ) / ((m - L : ℕ) : ℝ) ≤ Real.exp (2 * (L : ℝ) / ((m : ℝ) - L)) := by
    rw [hcast, show ((m + L : ℕ) : ℝ) / ((m : ℝ) - L) =
      2 * (L : ℝ) / ((m : ℝ) - L) + 1 by push_cast; field_simp [hsub_pos.ne']; ring]
    exact Real.add_one_le_exp _
  have hpow : ((((m - L : ℕ) : ℝ) / ((m + L : ℕ) : ℝ)) ^ L)⁻¹ ≤
      Real.exp (2 * (L : ℝ) ^ 2 / ((m : ℝ) - L)) := by
    rw [← inv_pow, inv_div]
    calc (((m + L : ℕ) : ℝ) / ((m - L : ℕ) : ℝ)) ^ L
      _ ≤ (Real.exp (2 * (L : ℝ) / ((m : ℝ) - L))) ^ L :=
        pow_le_pow_left₀ (by rw [hcast]; positivity) hle L
      _ = Real.exp (2 * (L : ℝ) ^ 2 / ((m : ℝ) - L)) := by
        rw [← Real.exp_nat_mul]; ring_nf
  have hpos_rhs : 0 < (((m - L : ℕ) : ℝ) / ((m + L : ℕ) : ℝ)) ^ L :=
    pow_pos (div_pos (by rw [hcast]; exact hsub_pos) hadd_pos) L
  rw [Real.exp_neg]
  calc (Real.exp (2 * (L : ℝ) ^ 2 / ((m : ℝ) - L)))⁻¹
    _ ≤ ((((m - L : ℕ) : ℝ) / ((m + L : ℕ) : ℝ)) ^ L)⁻¹⁻¹ := inv_anti₀ (inv_pos.mpr hpos_rhs) hpow
    _ = (((m - L : ℕ) : ℝ) / ((m + L : ℕ) : ℝ)) ^ L := inv_inv _

private lemma log_add_div_sub_ge {m r : ℕ} (hr : r < m) :
    (2 * (r : ℝ)) / ((m : ℝ) + r) ≤
      Real.log (((m + r : ℕ) : ℝ) / ((m - r : ℕ) : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsub_pos : (0 : ℝ) < (m : ℝ) - r := by
    have : (r : ℝ) < m := by exact_mod_cast hr
    linarith
  have hadd_pos : (0 : ℝ) < (m : ℝ) + r := by positivity
  have hle : ((m : ℝ) - r) / ((m : ℝ) + r) ≤ Real.exp (-(2 * (r : ℝ) / ((m : ℝ) + r))) := by
    rw [show ((m : ℝ) - r) / ((m : ℝ) + r) =
      -(2 * (r : ℝ) / ((m : ℝ) + r)) + 1 by field_simp [hadd_pos.ne']; ring]
    exact Real.add_one_le_exp _
  have hlog : Real.log (((m : ℝ) - r) / ((m : ℝ) + r)) ≤ -(2 * (r : ℝ) / ((m : ℝ) + r)) :=
    (Real.log_le_log (div_pos hsub_pos hadd_pos) hle).trans_eq (Real.log_exp _)
  rw [Nat.cast_sub hr.le, show ((m + r : ℕ) : ℝ) = (m : ℝ) + r by push_cast; rfl,
    show ((m : ℝ) + r) / ((m : ℝ) - r) = (((m : ℝ) - r) / ((m : ℝ) + r))⁻¹ by rw [inv_div],
    Real.log_inv]
  linarith

/-- Literal `thm: consistent` disproof: for any `C > 0`, `c > 0`, and `n₀ : ℕ`, there exist
`n ≥ n₀` and a satisfiable formula `Φ ∈ Φ_{n, 30, 3}` (the empty formula) whose Gibbs probability
at `β* = 0` that `HasUniqueMPLE Φ σ` and `|mpleEst Φ σ - 0| ≤ C / √n` is strictly smaller than
`1 - exp (-c * n)`. -/
theorem thm_consistent_literal_false {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (n₀ : ℕ) :
    ∃ n ≥ n₀, ∃ Φ : KSATFormula n 30, Φ.InClass 3 ∧ Φ.IsSatisfiable ∧
      gibbsEventProb Φ 0 {σ | HasUniqueMPLE Φ σ ∧ |mpleEst Φ σ - 0| ≤ C / Real.sqrt n} <
        1 - Real.exp (-c * n) := by
  classical
  let K : ℝ := 4 * (2 * C + 3) ^ 2
  let m : ℕ := max 4 (max n₀ (max (Nat.ceil ((4 * C + 6) ^ 2))
    (Nat.ceil ((K + Real.log 2) / (2 * c)) + 1)))
  have hm4 : 4 ≤ m := le_max_left _ _
  have hmC : (4 * C + 6) ^ 2 ≤ (m : ℝ) :=
    Nat.ceil_le.mp (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hm_exp : (K + Real.log 2) / (2 * c) < (m : ℝ) := by
    have h1 : (Nat.ceil ((K + Real.log 2) / (2 * c)) : ℝ) + 1 ≤ m := by
      exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith [Nat.le_ceil ((K + Real.log 2) / (2 * c))]
  have hm1 : 1 ≤ m := by omega
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  let n : ℕ := 2 * m
  have hn0 : n₀ ≤ n := by
    have : n₀ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  let a : ℕ := Nat.ceil (C * Real.sqrt n)
  let s : ℕ := Nat.ceil (Real.sqrt n)
  let L : ℕ := a + s
  have hsqrt_m_ge2 : 2 ≤ Real.sqrt m :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm ▸ Real.sqrt_le_sqrt (by exact_mod_cast hm4)
  have hsqrt_m_geC : 4 * C + 6 ≤ Real.sqrt m :=
    (Real.sqrt_sq (by positivity : 0 ≤ 4 * C + 6)).symm ▸ Real.sqrt_le_sqrt hmC
  have hsqrt_n_le : Real.sqrt n ≤ 2 * Real.sqrt m := by
    rw [show (n : ℝ) = 2 * m by push_cast [n]; rfl, Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      (Real.sqrt_nonneg m)
  have hL_le : (L : ℝ) ≤ (2 * C + 3) * Real.sqrt m := by
    have ha_le : (a : ℝ) < C * Real.sqrt n + 1 := Nat.ceil_lt_add_one (by positivity)
    have hs_le : (s : ℝ) < Real.sqrt n + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (L : ℝ) ≤ (C + 1) * Real.sqrt n + 2 := by push_cast [L]; linarith
    have h2 : (C + 1) * Real.sqrt n + 2 ≤ (C + 1) * (2 * Real.sqrt m) + Real.sqrt m := by
      nlinarith [mul_le_mul_of_nonneg_left hsqrt_n_le (by positivity : 0 ≤ C + 1)]
    linarith
  have h2L_le_m : 2 * L ≤ m := by
    exact_mod_cast calc (2 * L : ℝ)
      _ ≤ (4 * C + 6) * Real.sqrt m := by linarith
      _ ≤ Real.sqrt m * Real.sqrt m := mul_le_mul_of_nonneg_right hsqrt_m_geC (Real.sqrt_nonneg m)
      _ = m := Real.mul_self_sqrt hmPos.le
  have ha_pos : 1 ≤ a := Nat.ceil_pos.mpr
    (mul_pos hC (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))))
  let Φ := KSATFormula.emptyFormula n 30
  let E : Set (Fin n → Bool) := {σ | HasUniqueMPLE Φ σ ∧ |mpleEst Φ σ - 0| ≤ C / Real.sqrt n}
  refine ⟨n, hn0, Φ, KSATFormula.emptyFormula_inClass n 30 3,
    KSATFormula.isSatisfiable_emptyFormula n 30, ?_⟩
  let B : Finset (Fin n → Bool) :=
    (Finset.Ico a (a + s)).biUnion fun r ↦ Finset.univ.filter fun σ ↦ trueCount σ = m + r
  have hB_sub : ∀ σ ∈ B, σ ∈ Eᶜ := by
    intro σ hσ hE
    rcases Finset.mem_biUnion.mp hσ with ⟨r, hr, hσf⟩
    rw [Finset.mem_filter] at hσf
    have hr_mem := Finset.mem_Ico.mp hr
    have hrm : r < m := by omega
    have hest : mpleEst Φ σ = Real.log (((m + r : ℕ) : ℝ) / ((m - r : ℕ) : ℝ)) := by
      rw [mpleEst_emptyFormula n 30 (by rw [hσf.2]; omega) (by rw [hσf.2]; omega), hσf.2,
        show n - (m + r) = m - r by omega]
    have hlog := hest ▸ log_add_div_sub_ge hrm
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hlow : C / Real.sqrt n < mpleEst Φ σ := by
      have ha_r : C * Real.sqrt n ≤ r := (Nat.le_ceil _).trans (by exact_mod_cast hr_mem.1)
      have h1 : 2 * C / Real.sqrt n ≤ (2 * (r : ℝ)) / n := by
        rw [div_le_div_iff₀ hsqrt_pos hn_pos]
        calc 2 * C * (n : ℝ)
          _ = 2 * C * (Real.sqrt n * Real.sqrt n) := by rw [Real.mul_self_sqrt hn_pos.le]
          _ ≤ 2 * (r : ℝ) * Real.sqrt n := by
              nlinarith [mul_le_mul_of_nonneg_left ha_r (Real.sqrt_nonneg n)]
      have h2 : (2 * (r : ℝ)) / n < (2 * (r : ℝ)) / ((m : ℝ) + r) := div_lt_div_of_pos_left
        (by exact_mod_cast (by omega : 0 < 2 * r)) (by positivity)
        (by exact_mod_cast (by omega : m + r < n))
      have h3 : C / Real.sqrt n < 2 * C / Real.sqrt n := by
        rw [mul_div_assoc]; linarith [div_pos hC hsqrt_pos]
      linarith
    have habs : C / Real.sqrt n < |mpleEst Φ σ - 0| := by
      rw [sub_zero, abs_of_pos (lt_trans (div_pos hC hsqrt_pos) hlow)]; exact hlow
    exact absurd hE.2 (not_le.mpr habs)
  have hB_prob_le : ∑ σ ∈ B, gibbsProb Φ 0 σ ≤ gibbsEventProb Φ 0 Eᶜ := by
    rw [gibbsEventProb_def]
    calc ∑ σ ∈ B, gibbsProb Φ 0 σ
      _ = ∑ σ ∈ B, @ite ℝ (σ ∈ Eᶜ) (Classical.propDecidable _) (gibbsProb Φ 0 σ) 0 :=
        Finset.sum_congr rfl fun σ hσ ↦
          (ite_eq_left_of_eq_true _ _ (eq_true (hB_sub σ hσ))).symm
      _ ≤ ∑ σ : Fin n → Bool,
          @ite ℝ (σ ∈ Eᶜ) (Classical.propDecidable _) (gibbsProb Φ 0 σ) 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun σ ↦ by
          split_ifs <;> [exact gibbsProb_nonneg Φ 0 σ; exact le_rfl]
  have hB_sum : ∑ σ ∈ B, gibbsProb Φ 0 σ =
      ∑ r ∈ Finset.Ico a (a + s), (Nat.choose (2 * m) (m + r) : ℝ) / (4 : ℝ) ^ m := by
    rw [Finset.sum_biUnion fun r₁ _ r₂ _ hne ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro σ _ h1 h2
      exact hne (by omega)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hp : ∀ σ : Fin n → Bool, gibbsProb Φ 0 σ = 1 / (4 : ℝ) ^ m := fun σ ↦ by
      rw [gibbsProb_emptyFormula_zero, show (2 : ℝ) ^ n = (4 : ℝ) ^ m by
        rw [show n = 2 * m from rfl, pow_mul]; norm_num]
    simp_rw [hp, Finset.sum_const, nsmul_eq_mul, card_trueCount_eq, mul_one_div,
      show n = 2 * m from rfl]
  have hK_bound : 2 * (L : ℝ) ^ 2 / ((m : ℝ) - L) ≤ K := by
    have hLsq : (L : ℝ) ^ 2 ≤ (2 * C + 3) ^ 2 * m := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le 2
      rwa [mul_pow, Real.sq_sqrt hmPos.le] at h1
    have hsub : (m : ℝ) / 2 ≤ (m : ℝ) - L := by
      have : (2 * L : ℝ) ≤ m := by exact_mod_cast h2L_le_m
      linarith
    rw [div_le_iff₀ (by linarith)]
    calc 2 * (L : ℝ) ^ 2 ≤ 2 * ((2 * C + 3) ^ 2 * m) := by linarith
      _ = K * ((m : ℝ) / 2) := by simp only [K]; ring
      _ ≤ K * ((m : ℝ) - L) := mul_le_mul_of_nonneg_left hsub (by positivity)
  have hterm_ge : ∀ r ∈ Finset.Ico a (a + s),
      (1 / (2 * Real.sqrt m)) * Real.exp (-K) ≤
        (Nat.choose (2 * m) (m + r) : ℝ) / (4 : ℝ) ^ m := fun r hr ↦ by
    have hrL : r ≤ L := by have := (Finset.mem_Ico.mp hr).2; omega
    have hK_exp := Real.exp_le_exp.mpr (by linarith : -K ≤ -(2 * (L : ℝ) ^ 2 / ((m : ℝ) - L)))
    calc (1 / (2 * Real.sqrt m)) * Real.exp (-K)
      _ ≤ ((Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m) *
          (((m - L : ℕ) : ℝ) / ((m + L : ℕ) : ℝ)) ^ L :=
        mul_le_mul (centralBinom_div_four_pow_ge m hm1)
          (hK_exp.trans (one_sub_div_add_pow_ge h2L_le_m hm1)) (Real.exp_pos _).le (by positivity)
      _ = ((Nat.centralBinom m : ℝ) * (((m - L : ℕ) : ℝ) / ((m + L : ℕ) : ℝ)) ^ L) /
          (4 : ℝ) ^ m := by ring
      _ ≤ (Nat.choose (2 * m) (m + r) : ℝ) / (4 : ℝ) ^ m :=
        div_le_div_of_nonneg_right (choose_two_mul_add_ge m L h2L_le_m r hrL) (by positivity)
  have hEcompl_ge : (1 / 2 : ℝ) * Real.exp (-K) ≤ gibbsEventProb Φ 0 Eᶜ := by
    have hsum_ge : (s : ℝ) * ((1 / (2 * Real.sqrt m)) * Real.exp (-K)) ≤
        ∑ r ∈ Finset.Ico a (a + s), (Nat.choose (2 * m) (m + r) : ℝ) / (4 : ℝ) ^ m := by
      simpa [Finset.sum_const, Nat.card_Ico, show a + s - a = s by omega, nsmul_eq_mul]
        using Finset.sum_le_sum hterm_ge
    have hs_ge : Real.sqrt m ≤ s :=
      (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m ≤ n))).trans (Nat.le_ceil _)
    have hsqrt_m_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmPos
    have hbase : (1 / 2 : ℝ) * Real.exp (-K) ≤
        (s : ℝ) * ((1 / (2 * Real.sqrt m)) * Real.exp (-K)) := by
      calc (1 / 2 : ℝ) * Real.exp (-K)
        _ = Real.sqrt m * ((1 / (2 * Real.sqrt m)) * Real.exp (-K)) := by
          field_simp [hsqrt_m_pos.ne']
        _ ≤ (s : ℝ) * ((1 / (2 * Real.sqrt m)) * Real.exp (-K)) :=
          mul_le_mul_of_nonneg_right hs_ge (by positivity)
    linarith [hB_sum, hB_prob_le]
  have hexp_lt : Real.exp (-c * (n : ℝ)) < (1 / 2 : ℝ) * Real.exp (-K) :=
    exp_neg_mul_lt_inv_mul_exp (by norm_num) hc (by
      rw [show (n : ℝ) = 2 * m by push_cast [n]; rfl]
      exact (div_lt_iff₀' (by positivity : 0 < 2 * c)).mp hm_exp |>.trans_eq (by ring)
        |> (div_lt_iff₀ hc).mpr)
  change gibbsEventProb Φ 0 E < 1 - Real.exp (-c * n)
  rw [show gibbsEventProb Φ 0 E = 1 - gibbsEventProb Φ 0 Eᶜ by
    have := gibbsEventProb_compl (KSATFormula.isSatisfiable_emptyFormula n 30) 0 E; linarith]
  linarith

end ConsistentDisproof

/-! ### 3. Literal `thm: algo bound` Disproof -/

section AlgoBoundDisproof

private lemma exp_sub_one_div_add_one_le {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (Real.exp t - 1) / (Real.exp t + 1) ∧
      (Real.exp t - 1) / (Real.exp t + 1) ≤ t / 2 := by
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hpos : 0 < Real.exp t + 1 := by positivity
  refine ⟨div_nonneg (by linarith) hpos.le, ?_⟩
  let f : ℝ → ℝ := fun x ↦ (x / 2) * (Real.exp x + 1) - (Real.exp x - 1)
  have hf_mono : Monotone f := by
    refine monotone_of_deriv_nonneg (fun x ↦ (((differentiableAt_id.div_const 2).mul
        (Real.differentiableAt_exp.add_const 1)).sub (Real.differentiableAt_exp.sub_const 1)))
      fun x ↦ ?_
    have hd : HasDerivAt f ((1 / 2) * (Real.exp x + 1) + (x / 2) * Real.exp x - Real.exp x) x :=
      (((hasDerivAt_id x).div_const 2).mul ((Real.hasDerivAt_exp x).add_const 1)).sub
        ((Real.hasDerivAt_exp x).sub_const 1)
    rw [hd.deriv]
    have hmul : Real.exp x * (1 - x) ≤ 1 := by
      calc Real.exp x * (1 - x)
        _ ≤ Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_left
          (by simpa [add_comm, sub_eq_add_neg] using Real.add_one_le_exp (-x))
          (Real.exp_pos x).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have hf0 := hf_mono ht
  dsimp only [f] at hf0
  rw [zero_div, zero_mul, Real.exp_zero, sub_self, sub_zero] at hf0
  exact (div_le_iff₀ hpos).mpr (by linarith)

private lemma sum_chiSq_emptyFormula_le (n k : ℕ) (hn : 1 ≤ n) (C : ℝ) :
    let δ := 3 * C / Real.sqrt n
    ∑ σ : Fin n → Bool,
      (gibbsProb (KSATFormula.emptyFormula n k) δ σ) ^ 2 /
        gibbsProb (KSATFormula.emptyFormula n k) 0 σ ≤
      Real.exp (9 * C ^ 2 / 4) := by
  intro δ
  have hnum : ∀ σ : Fin n → Bool, (gibbsProb (KSATFormula.emptyFormula n k) δ σ) ^ 2 /
      gibbsProb (KSATFormula.emptyFormula n k) 0 σ =
      ((2 : ℝ) ^ n / (1 + Real.exp δ) ^ (2 * n)) * gibbsWeight (2 * δ) σ := fun σ ↦ by
    rw [gibbsProb_emptyFormula, gibbsProb_emptyFormula_zero, gibbsWeight_def, gibbsWeight_def,
      div_pow, div_div_eq_mul_div, div_one,
      show (Real.exp (δ * (trueCount σ : ℝ))) ^ 2 = Real.exp ((2 * δ) * (trueCount σ : ℝ)) by
        rw [← Real.exp_nat_mul]; ring_nf, ← pow_mul, mul_comm n 2]
    ring
  simp_rw [hnum, ← Finset.mul_sum]
  have hsum : ∑ σ : Fin n → Bool, gibbsWeight (2 * δ) σ = (1 + Real.exp (2 * δ)) ^ n := by
    have hZ := gibbsPartition_emptyFormula n k (2 * δ)
    rw [gibbsPartition_def] at hZ
    have hcongr : (∑ σ : Fin n → Bool,
        if (KSATFormula.emptyFormula n k).Satisfies σ then gibbsWeight (2 * δ) σ else 0) =
        ∑ σ : Fin n → Bool, gibbsWeight (2 * δ) σ :=
      Finset.sum_congr rfl fun σ _ ↦
        ite_eq_left_of_eq_true _ _ (eq_true (KSATFormula.satisfies_emptyFormula σ))
    linarith
  have hid : ((2 : ℝ) ^ n / (1 + Real.exp δ) ^ (2 * n)) * (1 + Real.exp (2 * δ)) ^ n =
      (1 + ((Real.exp δ - 1) / (Real.exp δ + 1)) ^ 2) ^ n := by
    have hexp2 : Real.exp (2 * δ) = (Real.exp δ) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    rw [show (1 + Real.exp δ) ^ (2 * n) = ((1 + Real.exp δ) ^ 2) ^ n by rw [← pow_mul, mul_comm],
      ← div_pow, ← mul_pow, hexp2]
    congr 1; field_simp [(by positivity : Real.exp δ + 1 ≠ 0)]; ring
  rw [hsum, hid]
  have hratio : ((Real.exp δ - 1) / (Real.exp δ + 1)) ^ 2 ≤ (|δ| / 2) ^ 2 := by
    rcases le_total 0 δ with hδ | hδ
    · obtain ⟨h0, hle⟩ := exp_sub_one_div_add_one_le hδ
      rw [abs_of_nonneg hδ]; exact pow_le_pow_left₀ h0 hle 2
    · obtain ⟨hp0, hple⟩ := exp_sub_one_div_add_one_le (neg_nonneg.mpr hδ)
      have hneg : -(Real.exp δ - 1) / (Real.exp δ + 1) =
          (Real.exp (-δ) - 1) / (Real.exp (-δ) + 1) := by
        rw [Real.exp_neg]; field_simp [(Real.exp_pos δ).ne']; ring
      rw [show ((Real.exp δ - 1) / (Real.exp δ + 1)) ^ 2 =
        ((Real.exp (-δ) - 1) / (Real.exp (-δ) + 1)) ^ 2 by
          rw [← hneg, show -(Real.exp δ - 1) / (Real.exp δ + 1) =
            -((Real.exp δ - 1) / (Real.exp δ + 1)) by ring, neg_sq], abs_of_nonpos hδ]
      exact pow_le_pow_left₀ hp0 hple 2
  have hbase : 1 + ((Real.exp δ - 1) / (Real.exp δ + 1)) ^ 2 ≤ Real.exp (|δ| ^ 2 / 4) := by
    calc 1 + ((Real.exp δ - 1) / (Real.exp δ + 1)) ^ 2
      _ ≤ |δ| ^ 2 / 4 + 1 := by linarith
      _ ≤ Real.exp (|δ| ^ 2 / 4) := Real.add_one_le_exp _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have harg : (n : ℝ) * (|δ| ^ 2 / 4) = 9 * C ^ 2 / 4 := by
    rw [sq_abs]; simp only [δ]; rw [div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']; ring
  calc (1 + ((Real.exp δ - 1) / (Real.exp δ + 1)) ^ 2) ^ n
    _ ≤ (Real.exp (|δ| ^ 2 / 4)) ^ n := pow_le_pow_left₀ (by positivity) hbase n
    _ = Real.exp ((n : ℝ) * (|δ| ^ 2 / 4)) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp (9 * C ^ 2 / 4) := by rw [harg]

/-- Literal `thm: algo bound` disproof: for any `B > 0`, `d, k ≥ 3`, constants `C, c > 0`,
threshold `n₀`, and arbitrary formula-aware estimator sequence `est`, there exist `n ≥ n₀`, a
satisfiable formula `Φ ∈ Φ_{n, k, d}`, and `|βstar| ≤ B` such that the Gibbs probability of
`|est n Φ σ - βstar| ≤ C / √n` is strictly smaller than `1 - exp (-c * n)`. -/
theorem thm_algo_bound_literal_false {B C c : ℝ} (hB : 0 < B) (hC : 0 < C) (hc : 0 < c)
    {d k : ℕ} (hd : 3 ≤ d) (_hk : 3 ≤ k) (n₀ : ℕ)
    (est : ∀ n, KSATFormula n k → (Fin n → Bool) → ℝ) :
    ∃ n ≥ n₀, ∃ Φ : KSATFormula n k, Φ.InClass d ∧ Φ.IsSatisfiable ∧
      ∃ βstar : ℝ, |βstar| ≤ B ∧
        gibbsEventProb Φ βstar {σ | |est n Φ σ - βstar| ≤ C / Real.sqrt n} <
          1 - Real.exp (-c * n) := by
  classical
  let n : ℕ := max 1 (max n₀ (max (Nat.ceil ((3 * C / B) ^ 2))
    (Nat.ceil ((9 * C ^ 2 / 4 + Real.log 4) / c) + 1)))
  have hn1 : 1 ≤ n := le_max_left _ _
  have hnn0 : n₀ ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnB : (3 * C / B) ^ 2 ≤ (n : ℝ) :=
    Nat.ceil_le.mp (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hn_exp : (9 * C ^ 2 / 4 + Real.log 4) / c < (n : ℝ) := by
    have h1 : (Nat.ceil ((9 * C ^ 2 / 4 + Real.log 4) / c) : ℝ) + 1 ≤ n := by
      exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith [Nat.le_ceil ((9 * C ^ 2 / 4 + Real.log 4) / c)]
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  let Φ := KSATFormula.emptyFormula n k
  have hIn : Φ.InClass d := (KSATFormula.emptyFormula_inClass n k 3).mono hd
  have hSat : Φ.IsSatisfiable := KSATFormula.isSatisfiable_emptyFormula n k
  let δ : ℝ := 3 * C / Real.sqrt n
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_B : |δ| ≤ B := by
    rw [abs_of_pos hδ_pos, div_le_iff₀ hsqrt_pos]
    have h1 : 3 * C / B ≤ Real.sqrt n :=
      (Real.sqrt_sq (by positivity : 0 ≤ 3 * C / B)).symm ▸ Real.sqrt_le_sqrt hnB
    linarith [(div_le_iff₀ hB).mp h1]
  let A₀ : Set (Fin n → Bool) := {σ | |est n Φ σ - 0| ≤ C / Real.sqrt n}
  let A₁ : Set (Fin n → Bool) := {σ | |est n Φ σ - δ| ≤ C / Real.sqrt n}
  by_cases h0 : gibbsEventProb Φ 0 A₀ < 1 - Real.exp (-c * n)
  · exact ⟨n, hnn0, Φ, hIn, hSat, 0, by simp [hB.le], h0⟩
  · refine ⟨n, hnn0, Φ, hIn, hSat, δ, hδ_le_B, ?_⟩
    by_contra h1
    push Not at h0 h1
    have hdisj : A₁ ⊆ A₀ᶜ := fun σ hσ1 hσ0 ↦ by
      have ha1 : |est n Φ σ - δ| ≤ C / Real.sqrt n := hσ1
      have ha0 : |est n Φ σ - 0| ≤ C / Real.sqrt n := hσ0
      have htri : δ = |(est n Φ σ - 0) - (est n Φ σ - δ)| := by
        rw [show (est n Φ σ - 0) - (est n Φ σ - δ) = δ by ring, abs_of_pos hδ_pos]
      have hle : |(est n Φ σ - 0) - (est n Φ σ - δ)| ≤
          |est n Φ σ - 0| + |est n Φ σ - δ| := abs_sub _ _
      have h3 : 2 * (C / Real.sqrt n) < δ := by
        rw [show δ = 3 * (C / Real.sqrt n) by simp only [δ]; ring]; linarith [div_pos hC hsqrt_pos]
      linarith
    have hp0A1 : gibbsEventProb Φ 0 A₁ ≤ Real.exp (-c * n) := by
      calc gibbsEventProb Φ 0 A₁ ≤ gibbsEventProb Φ 0 A₀ᶜ := gibbsEventProb_mono hdisj
        _ = 1 - gibbsEventProb Φ 0 A₀ := gibbsEventProb_compl hSat 0 A₀
        _ ≤ Real.exp (-c * n) := by linarith
    let S : Finset (Fin n → Bool) := Finset.univ.filter fun σ ↦ σ ∈ A₁
    have hp0_sum : ∑ σ ∈ S, gibbsProb Φ 0 σ = gibbsEventProb Φ 0 A₁ := by
      rw [gibbsEventProb_def, ← Finset.sum_filter]
    have hp1_sum : ∑ σ ∈ S, gibbsProb Φ δ σ = gibbsEventProb Φ δ A₁ := by
      rw [gibbsEventProb_def, ← Finset.sum_filter]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun σ ↦ Real.sqrt (gibbsProb Φ 0 σ))
      (fun σ ↦ gibbsProb Φ δ σ / Real.sqrt (gibbsProb Φ 0 σ))
    have hfg : ∑ σ ∈ S, Real.sqrt (gibbsProb Φ 0 σ) *
        (gibbsProb Φ δ σ / Real.sqrt (gibbsProb Φ 0 σ)) = gibbsEventProb Φ δ A₁ := by
      rw [← hp1_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hpos : 0 < gibbsProb Φ 0 σ := by rw [gibbsProb_emptyFormula_zero]; positivity
      field_simp [(Real.sqrt_pos.mpr hpos).ne']
    have hf2 : ∑ σ ∈ S, (Real.sqrt (gibbsProb Φ 0 σ)) ^ 2 = gibbsEventProb Φ 0 A₁ := by
      rw [← hp0_sum]; exact Finset.sum_congr rfl fun σ _ ↦ Real.sq_sqrt (gibbsProb_nonneg Φ 0 σ)
    have hg2 : ∑ σ ∈ S, (gibbsProb Φ δ σ / Real.sqrt (gibbsProb Φ 0 σ)) ^ 2 ≤
        Real.exp (9 * C ^ 2 / 4) := by
      calc ∑ σ ∈ S, (gibbsProb Φ δ σ / Real.sqrt (gibbsProb Φ 0 σ)) ^ 2
        _ = ∑ σ ∈ S, (gibbsProb Φ δ σ) ^ 2 / gibbsProb Φ 0 σ :=
          Finset.sum_congr rfl fun σ _ ↦ by rw [div_pow, Real.sq_sqrt (gibbsProb_nonneg Φ 0 σ)]
        _ ≤ ∑ σ : Fin n → Bool, (gibbsProb Φ δ σ) ^ 2 / gibbsProb Φ 0 σ :=
          Finset.sum_le_univ_sum_of_nonneg fun σ ↦ div_nonneg (sq_nonneg _) (gibbsProb_nonneg Φ 0 σ)
        _ ≤ Real.exp (9 * C ^ 2 / 4) := sum_chiSq_emptyFormula_le n k hn1 C
    rw [hfg, hf2] at hcs
    have hdiv := exp_neg_mul_lt_inv_mul_exp (by norm_num : (0 : ℝ) < 4) hc hn_exp
    have hexp_prod : Real.exp (-c * (n : ℝ)) * Real.exp (9 * C ^ 2 / 4) < 1 / 4 := by
      calc Real.exp (-c * (n : ℝ)) * Real.exp (9 * C ^ 2 / 4)
        _ < ((1 / 4 : ℝ) * Real.exp (-(9 * C ^ 2 / 4))) * Real.exp (9 * C ^ 2 / 4) :=
          mul_lt_mul_of_pos_right hdiv (Real.exp_pos _)
        _ = 1 / 4 := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hexp_half : Real.exp (-c * (n : ℝ)) < 1 / 2 := by
      have : 1 ≤ Real.exp (9 * C ^ 2 / 4) := Real.one_le_exp (by positivity)
      nlinarith [Real.exp_pos (-c * (n : ℝ))]
    have hsq_lhs : (1 / 4 : ℝ) < (gibbsEventProb Φ δ A₁) ^ 2 := by
      have : 1 / 2 < gibbsEventProb Φ δ A₁ := by linarith
      nlinarith
    have hsq_rhs : (gibbsEventProb Φ δ A₁) ^ 2 ≤
        Real.exp (-c * (n : ℝ)) * Real.exp (9 * C ^ 2 / 4) :=
      hcs.trans (mul_le_mul hp0A1 hg2 (by positivity) (Real.exp_pos _).le)
    linarith

end AlgoBoundDisproof

end Papers.arxiv_2502_07135
