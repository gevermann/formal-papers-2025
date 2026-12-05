module

/- Source paper attribution (adapted work):
Title: Counting records in a random, non-uniform, permutation
Authors: Boris Pittel
Source: arXiv:2501.06905 (v1), https://arxiv.org/abs/2501.06905
Copyright: Copyright (c) 2025 Boris Pittel
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2501_06905.Model
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.Fin.Rotate

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2501_06905.MarkedUpper

/-!
# BMB Extremal Permutation, Lower Bounds, and Exact Asymptotic Order

Formalization of the Banderier–Beier–Mehlhorn (BMB) permutation $\bar X$, the non-asymptotic
and asymptotic lower bounds of order $(1 - p)\sqrt{n / p}$ on $\mathbb{E}[\lambda_u(X)]$,
$\mathbb{E}[\lambda(X)]$, and $\max_{\bar X} \mathbb{E}[\lambda(X)]$, the combined exact order
$\max_{\bar X} \mathbb{E}[\lambda(X)] = \Theta((1 - p)\sqrt{n / p})$, and concrete
intended-domain non-vacuity sequence checks (`arXiv:2501.06905v1`, Abstract and Section 2).

## Main declarations

- `Papers.arxiv_2501_06905.bmbShift`, `Papers.arxiv_2501_06905.bmbPerm`: shift index
  $k = \min(n - 1, \lfloor \sqrt{n / p} \rfloor)$ and the cyclic BMB permutation
  $(n - k, n - k + 1, \dots, n, 1, 2, \dots, n - k - 1)$ in 0-indexed `Fin n`.
- `Papers.arxiv_2501_06905.bmbPerm_lt_of_le_bmbShift`,
  `Papers.arxiv_2501_06905.bmbPerm_lt_of_bmbShift_lt`: order structure of `bmbPerm`.
- `Papers.arxiv_2501_06905.expectedUnmarkedRecords_bmbPerm_ge`,
  `Papers.arxiv_2501_06905.expectedRecords_bmbPerm_ge`,
  `Papers.arxiv_2501_06905.maxExpectedRecords_ge`: non-asymptotic lower bounds under
  $32 \le n p$ and $4096 \le n / p$.
- `Papers.arxiv_2501_06905.isBigO_bmbPerm_unmarked_of_eventually_le`,
  `Papers.arxiv_2501_06905.isBigO_bmbPerm_of_eventually_le`,
  `Papers.arxiv_2501_06905.isBigO_maxExpectedRecords_of_eventually_le`,
  `Papers.arxiv_2501_06905.isBigO_bmbPerm_of_tendsto`,
  `Papers.arxiv_2501_06905.isBigO_maxExpectedRecords_of_tendsto`,
  `Papers.arxiv_2501_06905.isBigO_bmbPerm_of_isLittleO_inv`,
  `Papers.arxiv_2501_06905.isBigO_maxExpectedRecords_of_isLittleO_inv`,
  `Papers.arxiv_2501_06905.tendsto_expectedRecords_bmbPerm_atTop`,
  `Papers.arxiv_2501_06905.tendsto_maxExpectedRecords_atTop`,
  `Papers.arxiv_2501_06905.isBigO_bmbPerm_of_isLittleO`,
  `Papers.arxiv_2501_06905.isBigO_maxExpectedRecords_of_isLittleO`: asymptotic lower bounds and
  divergence in Pittel's regime $p \gg n^{-1}$ and $1 - p \gg n^{-1/2}$.
- `Papers.arxiv_2501_06905.maxExpectedRecords_isTheta_of_tendsto`,
  `Papers.arxiv_2501_06905.exactOrder_maxExpectedRecords_isTheta`: exact asymptotic order
  $\max_{\bar X} \mathbb{E}[\lambda(X)] = \Theta((1 - p)\sqrt{n / p})$.
- `Papers.arxiv_2501_06905.halfProbSeq`, `Papers.arxiv_2501_06905.invCbrtProbSeq`,
  `Papers.arxiv_2501_06905.nonvacuity_half_seq`,
  `Papers.arxiv_2501_06905.nonvacuity_invCbrt_seq`,
  `Papers.arxiv_2501_06905.halfProbSeq_isTheta`,
  `Papers.arxiv_2501_06905.invCbrtProbSeq_isTheta`: non-vacuity checks on $p_n = 1/2$ and
  $p_n = \min(1, n^{-1/3})$.

## Source correspondence

- `main.tex` (`arXiv:2501.06905v1`), lines 73, 80–83, and
  413–421.

## Formalization Notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2501_06905

open MeasureTheory ProbabilityTheory
open scoped Asymptotics Filter Finset

section BMBPermutation

/-- Shift parameter $k = \min(n - 1, \lfloor \sqrt{n / p} \rfloor)$ for the BMB permutation
on `Fin n`. -/
noncomputable def bmbShift (n : ℕ) (p : unitInterval) : ℕ :=
  min (n - 1) ⌊Real.sqrt ((n : ℝ) / (p : ℝ))⌋₊

/-- Definitional unfolding of `Papers.arxiv_2501_06905.bmbShift`. -/
theorem bmbShift_def (n : ℕ) (p : unitInterval) :
    bmbShift n p = min (n - 1) ⌊Real.sqrt ((n : ℝ) / (p : ℝ))⌋₊ := rfl

/-- Upper bound `bmbShift n p ≤ n - 1`. -/
theorem bmbShift_le_sub_one (n : ℕ) (p : unitInterval) : bmbShift n p ≤ n - 1 := by
  rw [bmbShift_def]
  exact min_le_left _ _

/-- Upper bound `bmbShift n p ≤ ⌊Real.sqrt (n / p)⌋₊`. -/
theorem bmbShift_le_floor_sqrt (n : ℕ) (p : unitInterval) :
    bmbShift n p ≤ ⌊Real.sqrt ((n : ℝ) / (p : ℝ))⌋₊ := by
  rw [bmbShift_def]
  exact min_le_right _ _

/-- The 0-indexed Banderier–Beier–Mehlhorn permutation on `Fin n`, corresponding to
$(n - k, n - k + 1, \dots, n, 1, 2, \dots, n - k - 1)$ with $k = \mathrm{bmbShift}\;n\;p$. -/
noncomputable def bmbPerm (n : ℕ) (p : unitInterval) : Equiv.Perm (Fin n) :=
  match n with
  | 0 => 1
  | m + 1 => finCycle (-(Fin.ofNat (m + 1) (bmbShift (m + 1) p + 1)))

/-- On `Fin 0`, `bmbPerm 0 p = 1`. -/
@[simp]
theorem bmbPerm_zero (p : unitInterval) : bmbPerm 0 p = 1 := rfl

/-- Evaluation of `bmbPerm` at `m + 1`. -/
theorem bmbPerm_succ (m : ℕ) (p : unitInterval) :
    bmbPerm (m + 1) p = finCycle (-(Fin.ofNat (m + 1) (bmbShift (m + 1) p + 1))) := rfl

/-- Explicit value of `bmbPerm n p i` in the prefix `(i : ℕ) ≤ bmbShift n p`. -/
theorem bmbPerm_val_of_le_bmbShift {n : ℕ} (p : unitInterval) {i : Fin n}
    (hi : (i : ℕ) ≤ bmbShift n p) :
    (bmbPerm n p i : ℕ) = n - (bmbShift n p + 1) + (i : ℕ) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [bmbPerm_succ, finCycle_apply, ← sub_eq_add_neg]
    set k : ℕ := bmbShift (m + 1) p
    have hk : k ≤ m := bmbShift_le_sub_one (m + 1) p
    rcases eq_or_lt_of_le hk with hkm_eq | hkm
    · have hcast : Fin.ofNat (m + 1) (k + 1) = 0 := by
        ext
        simp [hkm_eq]
      rw [hcast, sub_zero]
      omega
    · have hc_val : (Fin.ofNat (m + 1) (k + 1) : ℕ) = k + 1 := by
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [Fin.sub_def, Fin.val_mk, hc_val, Nat.mod_eq_of_lt (by omega)]

/-- Explicit value of `bmbPerm n p i` in the suffix `bmbShift n p < (i : ℕ)`. -/
theorem bmbPerm_val_of_bmbShift_lt {n : ℕ} (p : unitInterval) {i : Fin n}
    (hi : bmbShift n p < (i : ℕ)) :
    (bmbPerm n p i : ℕ) = (i : ℕ) - (bmbShift n p + 1) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [bmbPerm_succ, finCycle_apply, ← sub_eq_add_neg]
    set k : ℕ := bmbShift (m + 1) p
    have hkm : k < m := lt_of_lt_of_le hi (Nat.lt_succ_iff.mp i.isLt)
    have hc_val : (Fin.ofNat (m + 1) (k + 1) : ℕ) = k + 1 := by
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [Fin.sub_def, Fin.val_mk, hc_val]
    have hsplit : m + 1 - (k + 1) + (i : ℕ) = ((i : ℕ) - (k + 1)) + (m + 1) := by omega
    rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- In the prefix `[0, bmbShift n p]`, `bmbPerm n p` is strictly increasing. -/
theorem bmbPerm_lt_of_le_bmbShift {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hj : (j : ℕ) ≤ bmbShift n p) (hi : (i : ℕ) ≤ bmbShift n p) (hji : j < i) :
    bmbPerm n p j < bmbPerm n p i := by
  rw [Fin.lt_def, bmbPerm_val_of_le_bmbShift p hj, bmbPerm_val_of_le_bmbShift p hi]
  have hval : (j : ℕ) < (i : ℕ) := hji
  omega

/-- Every suffix element `bmbShift n p < (j : ℕ)` maps strictly below every prefix element
`(i : ℕ) ≤ bmbShift n p` under `bmbPerm n p`. -/
theorem bmbPerm_lt_of_bmbShift_lt {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hi : (i : ℕ) ≤ bmbShift n p) (hj : bmbShift n p < (j : ℕ)) :
    bmbPerm n p j < bmbPerm n p i := by
  rw [Fin.lt_def, bmbPerm_val_of_bmbShift_lt p hj, bmbPerm_val_of_le_bmbShift p hi]
  have hjn : (j : ℕ) < n := j.isLt
  omega

end BMBPermutation

section NonAsymptoticLowerBound

private lemma card_filter_val_lt {n t : ℕ} (ht : t ≤ n) :
    #(Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < t)) = t := by
  have hbij : #(Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < t)) =
      #(Finset.univ : Finset (Fin t)) := by
    symm
    refine Finset.card_bij (fun (a : Fin t) _ ↦ ⟨a.1, lt_of_lt_of_le a.2 ht⟩)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
      (fun a₁ _ a₂ _ h ↦ Fin.ext (congrArg (Fin.val (n := n)) h))
      (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma bmb_param_bounds {n : ℕ} {p : unitInterval}
    (hnp : 32 ≤ (n : ℝ) * (p : ℝ)) (hdiv : 4096 ≤ (n : ℝ) / (p : ℝ)) :
    0 < (p : ℝ) ∧ 0 < (n : ℝ) ∧ 64 ≤ Real.sqrt ((n : ℝ) / (p : ℝ)) ∧
      ((bmbShift n p : ℝ) + 1) ≤ (n : ℝ) / 2 ∧ bmbShift n p = ⌊Real.sqrt ((n : ℝ) / (p : ℝ))⌋₊ ∧
      bmbShift n p + 1 ≤ n ∧
      8 ≤ ⌊Real.sqrt ((n : ℝ) / (p : ℝ)) / 8⌋₊ ∧
      Real.sqrt ((n : ℝ) / (p : ℝ)) / 16 ≤ (⌊Real.sqrt ((n : ℝ) / (p : ℝ)) / 8⌋₊ : ℝ) ∧
      ⌊Real.sqrt ((n : ℝ) / (p : ℝ)) / 8⌋₊ ≤ bmbShift n p := by
  have hp_nonneg : 0 ≤ (p : ℝ) := p.2.1
  have hp_le_one : (p : ℝ) ≤ 1 := p.2.2
  have hp_pos : 0 < (p : ℝ) := by
    by_contra hp0
    have hpeq : (p : ℝ) = 0 := le_antisymm (not_lt.mp hp0) hp_nonneg
    rw [hpeq, mul_zero] at hnp
    linarith
  have hn_ge : (32 : ℝ) ≤ (n : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set s : ℝ := Real.sqrt ((n : ℝ) / (p : ℝ))
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_ge : 64 ≤ s := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hs_sq : s ^ 2 = (n : ℝ) / (p : ℝ) := Real.sq_sqrt (by positivity)
  have hs_mul_le : s ^ 2 ≤ (n : ℝ) ^ 2 / 32 := by
    rw [hs_sq, div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 32)]
    nlinarith
  have h2s_sq : (2 * s) ^ 2 ≤ ((n : ℝ) / 2) ^ 2 := by nlinarith
  have h2s_le : 2 * s ≤ (n : ℝ) / 2 := by nlinarith
  have hfl_le : (⌊s⌋₊ : ℝ) + 1 ≤ (n : ℝ) / 2 := by
    have h1 : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs_nonneg
    linarith
  have hfl_lt_n : (⌊s⌋₊ : ℝ) + 1 < (n : ℝ) := by linarith
  have hfl_succ_le : ⌊s⌋₊ + 1 ≤ n := by
    exact_mod_cast hfl_lt_n.le
  have hshift_eq : bmbShift n p = ⌊s⌋₊ := by
    rw [bmbShift_def]
    exact min_eq_right (by dsimp only [s] at hfl_succ_le ⊢; omega)
  have hshift_cast : ((bmbShift n p : ℝ) + 1) ≤ (n : ℝ) / 2 := by
    rw [hshift_eq]
    exact hfl_le
  have hshift_succ_le : bmbShift n p + 1 ≤ n := by
    rw [hshift_eq]
    exact hfl_succ_le
  have hr_ge : 8 ≤ ⌊s / 8⌋₊ := Nat.le_floor (by norm_cast; linarith)
  have hs16 : s / 16 ≤ (⌊s / 8⌋₊ : ℝ) := by
    have hlt : s / 8 < (⌊s / 8⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (s / 8)
    have hr1 : (1 : ℝ) ≤ (⌊s / 8⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊s / 8⌋₊)
    linarith
  have hr_le_shift : ⌊s / 8⌋₊ ≤ bmbShift n p := by
    rw [hshift_eq]
    exact Nat.floor_mono (by linarith)
  exact ⟨hp_pos, hn_pos, hs_ge, hshift_cast, hshift_eq, hshift_succ_le, hr_ge, hs16, hr_le_shift⟩

private lemma integral_markedFunc_eq_sum {n : ℕ} (p : unitInterval) (g : Finset (Fin n) → ℝ) :
    ∫ ω : MarkedPerm n, g ω.marked ∂markedPermMeasure n p =
      ∑ M : Finset (Fin n), (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - #M) * g M := by
  rw [integral_markedPermMeasure_fibers]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  congr 1
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_coe, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]

private lemma probReal_good_ge_three_fourths {n : ℕ} {p : unitInterval} (k : ℕ)
    (hk_le : ((k : ℝ) + 1) ≤ (n : ℝ) / 2) (hk_nat : k + 1 ≤ n) (hnp : 32 ≤ (n : ℝ) * (p : ℝ)) :
    let Tbot : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ k < (j : ℕ))
    (n : ℝ) / 2 ≤ (#Tbot : ℝ) ∧
      (3 / 4 : ℝ) ≤ (markedPermMeasure n p).real
        {ω : MarkedPerm n | (1 / 2 : ℝ) * ((p : ℝ) * (#Tbot : ℝ)) < (#(Tbot ∩ ω.marked) : ℝ)} := by
  intro Tbot
  let Ttop : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) ≤ k)
  have hTtop_eq : Ttop = Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k + 1) := by
    ext j
    simp [Ttop]
  have hTtop_card : #Ttop = k + 1 := by
    rw [hTtop_eq]
    exact card_filter_val_lt hk_nat
  have hunion : Ttop ∪ Tbot = Finset.univ := by
    ext j
    simp only [Ttop, Tbot, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact le_or_gt (j : ℕ) k
  have hdj : Disjoint Ttop Tbot := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Ttop, Tbot, Finset.mem_filter] at h1 h2
    omega
  have hsum_card : #Ttop + #Tbot = n := by
    rw [← Finset.card_union_of_disjoint hdj, hunion, Finset.card_univ, Fintype.card_fin]
  have hTbot_nat : #Tbot = n - (k + 1) := by
    rw [hTtop_card] at hsum_card
    omega
  have hTbot_real : (n : ℝ) / 2 ≤ (#Tbot : ℝ) := by
    rw [hTbot_nat, Nat.cast_sub hk_nat, Nat.cast_add, Nat.cast_one]
    linarith
  refine ⟨hTbot_real, ?_⟩
  let G : Set (MarkedPerm n) :=
    {ω : MarkedPerm n | (1 / 2 : ℝ) * ((p : ℝ) * (#Tbot : ℝ)) < (#(Tbot ∩ ω.marked) : ℝ)}
  have hGc_eq : Gᶜ = {ω : MarkedPerm n |
      (#(Tbot ∩ ω.marked) : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((p : ℝ) * (#Tbot : ℝ))} := by
    ext ω
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    norm_num
  have hlaw : HasLaw (fun ω : MarkedPerm n ↦ #(Tbot ∩ ω.marked)) Bin(#Tbot, p)
      (markedPermMeasure n p) :=
    hasLaw_card_inter_markedPermMeasure n p Tbot
  have hchernoff := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hlaw
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← hGc_eq] at hchernoff
  have hp_nonneg : 0 ≤ (p : ℝ) := p.2.1
  have h16 : (16 : ℝ) ≤ (p : ℝ) * (#Tbot : ℝ) := by nlinarith
  have hexp_le : -((p : ℝ) * (#Tbot : ℝ)) * (1 / 2 : ℝ) ^ 2 / 2 ≤ -2 := by linarith
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
    have he2 : (Real.exp 1) ^ 2 = Real.exp 2 := by
      rw [sq, ← Real.exp_add]
      norm_num
    linarith
  have hexp_neg2 : Real.exp (-2) ≤ 1 / 4 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp2
  have hGc_le : (markedPermMeasure n p).real Gᶜ ≤ 1 / 4 :=
    hchernoff.trans ((Real.exp_le_exp.mpr hexp_le).trans hexp_neg2)
  rw [probReal_compl_eq_one_sub (MeasurableSet.of_discrete)] at hGc_le
  linarith

private lemma fiber_unmarked_ge {n : ℕ} {p : unitInterval} {i : Fin n} (M : Finset (Fin n))
    (hik : (i : ℕ) ≤ bmbShift n p) (hiM : i ∉ M)
    (hc0_pos : 0 < (1 / 4 : ℝ) * (p : ℝ) * (n : ℝ))
    (hM_lb : (1 / 4 : ℝ) * (p : ℝ) * (n : ℝ) ≤ (#M : ℝ)) :
    let T₂ : Finset (Fin n) := Finset.univ.filter (· < i)
    let T₃ : Finset (Fin n) :=
      Finset.univ.filter (fun u : Fin n ↦ i < u ∧ (u : ℕ) ≤ bmbShift n p)
    1 - (#(T₂ ∩ M) : ℝ) * (#(T₃ ∩ M) : ℝ) / ((1 / 4 : ℝ) * (p : ℝ) * (n : ℝ)) ≤
      (@Equiv.Perm.uniformMeasure {x : Fin n // x ∈ M} ⊤).real
        {τ : Equiv.Perm {x : Fin n // x ∈ M} |
          (⟨M, τ⟩ : MarkedPerm n) ∈ unmarkedRecordEvent (bmbPerm n p) i} := by
  classical
  intro T₂ T₃
  let _ : MeasurableSpace (Equiv.Perm {x : Fin n // x ∈ M}) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm {x : Fin n // x ∈ M}) := ⟨fun _ ↦ trivial⟩
  let μM : Measure (Equiv.Perm {x : Fin n // x ∈ M}) :=
    @Equiv.Perm.uniformMeasure {x : Fin n // x ∈ M} ⊤
  let bad : Set (Equiv.Perm {x : Fin n // x ∈ M}) :=
    {τ | ∃ q : {j : Fin n // j ∈ T₂ ∩ M} × {u : Fin n // u ∈ T₃ ∩ M},
      τ ⟨q.1.1, (Finset.mem_inter.mp q.1.2).2⟩ = ⟨q.2.1, (Finset.mem_inter.mp q.2.2).2⟩}
  have hsub : badᶜ ⊆ {τ : Equiv.Perm {x : Fin n // x ∈ M} |
      (⟨M, τ⟩ : MarkedPerm n) ∈ unmarkedRecordEvent (bmbPerm n p) i} := by
    intro τ hτ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, bad, not_exists] at hτ
    change (⟨M, τ⟩ : MarkedPerm n) ∈ unmarkedRecordEvent (bmbPerm n p) i
    rw [mem_unmarkedRecordEvent_iff]
    refine ⟨hiM, ?_⟩
    rw [isLTRMax_iff]
    intro j hji
    rw [markedPermApply_of_notMem _ (k := i) hiM]
    by_cases hjM : j ∈ M
    · rw [markedPermApply_of_mem _ hjM]
      set u : Fin n := (τ ⟨j, hjM⟩).1
      have huM : u ∈ M := (τ ⟨j, hjM⟩).2
      have hui : u ≠ i := fun heq ↦ hiM (heq ▸ huM)
      have hj2 : j ∈ T₂ ∩ M :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, hjM⟩
      have hu_not3 : u ∉ T₃ := by
        intro hu3
        have hu3M : u ∈ T₃ ∩ M := Finset.mem_inter.mpr ⟨hu3, huM⟩
        have hbad := hτ (⟨j, hj2⟩, ⟨u, hu3M⟩)
        apply hbad
        ext
        rfl
      simp only [T₃, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hu_not3
      rcases lt_or_gt_of_ne hui with hu_lt | hi_lt
      · have hu_le : (u : ℕ) ≤ bmbShift n p := le_trans (le_of_lt hu_lt) hik
        exact bmbPerm_lt_of_le_bmbShift p hu_le hik hu_lt
      · exact bmbPerm_lt_of_bmbShift_lt p hik (hu_not3 hi_lt)
    · rw [markedPermApply_of_notMem _ hjM]
      exact bmbPerm_lt_of_le_bmbShift p (le_trans (le_of_lt hji) hik) hik hji
  have hcompl_le : 1 - μM.real bad ≤
      μM.real {τ : Equiv.Perm {x : Fin n // x ∈ M} |
        (⟨M, τ⟩ : MarkedPerm n) ∈ unmarkedRecordEvent (bmbPerm n p) i} := by
    rw [← probReal_compl_eq_one_sub (MeasurableSet.of_discrete)]
    exact measureReal_mono hsub (measure_ne_top _ _)
  have hbad_eq : bad = ⋃ q : {j : Fin n // j ∈ T₂ ∩ M} × {u : Fin n // u ∈ T₃ ∩ M},
      {τ : Equiv.Perm {x : Fin n // x ∈ M} |
        τ ⟨q.1.1, (Finset.mem_inter.mp q.1.2).2⟩ = ⟨q.2.1, (Finset.mem_inter.mp q.2.2).2⟩} := by
    ext τ
    simp [bad]
  have hbad_le : μM.real bad ≤
      (#(T₂ ∩ M) : ℝ) * (#(T₃ ∩ M) : ℝ) / (#M : ℝ) := by
    rw [hbad_eq]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have hterm (q : {j : Fin n // j ∈ T₂ ∩ M} × {u : Fin n // u ∈ T₃ ∩ M}) :
        μM.real {τ : Equiv.Perm {x : Fin n // x ∈ M} |
          τ ⟨q.1.1, (Finset.mem_inter.mp q.1.2).2⟩ = ⟨q.2.1, (Finset.mem_inter.mp q.2.2).2⟩} =
          (#M : ℝ)⁻¹ := by
      rw [Equiv.Perm.uniformMeasure_real_apply_eq, Fintype.card_coe]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
      nsmul_eq_mul, Nat.cast_mul, div_eq_mul_inv]
    rfl
  have hdiv_le : (#(T₂ ∩ M) : ℝ) * (#(T₃ ∩ M) : ℝ) / (#M : ℝ) ≤
      (#(T₂ ∩ M) : ℝ) * (#(T₃ ∩ M) : ℝ) / ((1 / 4 : ℝ) * (p : ℝ) * (n : ℝ)) := by
    have hnum : 0 ≤ (#(T₂ ∩ M) : ℝ) * (#(T₃ ∩ M) : ℝ) := by positivity
    exact div_le_div_of_nonneg_left hnum hc0_pos hM_lb
  linarith [hcompl_le, hbad_le, hdiv_le]

private lemma probReal_unmarkedRecordEvent_bmbPerm_ge_quarter {n : ℕ} {p : unitInterval} {i : Fin n}
    (hnp : 32 ≤ (n : ℝ) * (p : ℝ)) (hdiv : 4096 ≤ (n : ℝ) / (p : ℝ))
    (hir : (i : ℕ) < ⌊Real.sqrt ((n : ℝ) / (p : ℝ)) / 8⌋₊) :
    (1 / 4 : ℝ) * (1 - (p : ℝ)) ≤
      (markedPermMeasure n p).real (unmarkedRecordEvent (bmbPerm n p) i) := by
  obtain ⟨hp_pos, hn_pos, _, hshift_cast, hshift_eq, hshift_succ, _, _, hr_le⟩ :=
    bmb_param_bounds hnp hdiv
  set k : ℕ := bmbShift n p
  set s : ℝ := Real.sqrt ((n : ℝ) / (p : ℝ))
  have hik : (i : ℕ) ≤ k := le_of_lt (lt_of_lt_of_le hir hr_le)
  let Tbot : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ k < (j : ℕ))
  let T₂ : Finset (Fin n) := Finset.univ.filter (· < i)
  let T₃ : Finset (Fin n) := Finset.univ.filter (fun u : Fin n ↦ i < u ∧ (u : ℕ) ≤ k)
  obtain ⟨hTbot_real, hG_ge⟩ := probReal_good_ge_three_fourths k hshift_cast hshift_succ hnp
  let PG : Finset (Fin n) → Prop :=
    fun M ↦ (1 / 2 : ℝ) * ((p : ℝ) * (#Tbot : ℝ)) < (#(Tbot ∩ M) : ℝ)
  have hi_not_Tbot : i ∉ Tbot := by
    simp only [Tbot, Finset.mem_filter, not_and, not_lt]
    intro _
    exact hik
  have hi_not_T₂ : i ∉ T₂ := by simp [T₂]
  have hi_not_T₃ : i ∉ T₃ := by simp [T₃]
  have hPG_erase : ∀ M : Finset (Fin n), PG (M.erase i) ↔ PG M := fun M ↦ by
    have hinter : Tbot ∩ M.erase i = Tbot ∩ M := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun heq ↦ hi_not_Tbot (heq ▸ h1), h2⟩⟩
    simp only [PG, hinter]
  have hnot_and : (3 / 4 : ℝ) * (1 - (p : ℝ)) ≤
      (markedPermMeasure n p).real {ω : MarkedPerm n | i ∉ ω.marked ∧ PG ω.marked} := by
    rw [probReal_notMem_and_of_dependsOn_erase p i PG hPG_erase]
    have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    nlinarith
  have hprod_erase : ∀ M : Finset (Fin n),
      (#(T₂ ∩ M.erase i) : ℝ) * (#(T₃ ∩ M.erase i) : ℝ) = (#(T₂ ∩ M) : ℝ) * (#(T₃ ∩ M) : ℝ) :=
    fun M ↦ by
      have h2 : T₂ ∩ M.erase i = T₂ ∩ M := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun heq ↦ hi_not_T₂ (heq ▸ h1), h2⟩⟩
      have h3 : T₃ ∩ M.erase i = T₃ ∩ M := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun heq ↦ hi_not_T₃ (heq ▸ h1), h2⟩⟩
      rw [h2, h3]
  have hdj23 : Disjoint T₂ T₃ := by
    rw [Finset.disjoint_left]
    intro u h2 h3
    simp only [T₂, T₃, Finset.mem_filter] at h2 h3
    exact lt_asymm h2.2 h3.2.1
  have hcard2 : (#T₂ : ℝ) ≤ s / 8 := by
    have hT2_eq : T₂ = Finset.Iio i := by
      ext x
      simp [T₂]
    have hT2_nat : #T₂ = (i : ℕ) := by rw [hT2_eq, Fin.card_Iio]
    rw [hT2_nat]
    have hir_real : (i : ℝ) < (⌊s / 8⌋₊ : ℝ) := by exact_mod_cast hir
    exact (hir_real.trans_le (Nat.floor_le (by positivity))).le
  have hcard3 : (#T₃ : ℝ) ≤ s := by
    have hT3_le_k : #T₃ ≤ k := by
      have himg : T₃.image Fin.val ⊆ Finset.Ioc 0 k := by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        simp only [T₃, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have hiu : (i : ℕ) < (u : ℕ) := hu.1
        exact Finset.mem_Ioc.mpr ⟨by omega, hu.2⟩
      calc
        #T₃ = #(T₃.image Fin.val) := (Finset.card_image_of_injective T₃ Fin.val_injective).symm
        _ ≤ #(Finset.Ioc 0 k) := Finset.card_le_card himg
        _ = k := by simp
    have hT3_real : (#T₃ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hT3_le_k
    exact hT3_real.trans (hshift_eq ▸ Nat.floor_le (Real.sqrt_nonneg _))
  set c0 : ℝ := (1 / 4 : ℝ) * (p : ℝ) * (n : ℝ)
  have hc0_pos : 0 < c0 := by positivity
  let badTerm : Finset (Fin n) → ℝ := fun M ↦ (#(T₂ ∩ M) : ℝ) * (#(T₃ ∩ M) : ℝ) / c0
  let w : Finset (Fin n) → ℝ := fun M ↦ (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - #M)
  have hw_nonneg : ∀ M : Finset (Fin n), 0 ≤ w M := fun M ↦ by
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    positivity
  have hfiber (M : Finset (Fin n)) :
      (if i ∉ M ∧ PG M then (1 : ℝ) else 0) - (if i ∉ M then badTerm M else 0) ≤
        (@Equiv.Perm.uniformMeasure {x : Fin n // x ∈ M} ⊤).real
          {τ : Equiv.Perm {x : Fin n // x ∈ M} |
            (⟨M, τ⟩ : MarkedPerm n) ∈ unmarkedRecordEvent (bmbPerm n p) i} := by
    let _ : MeasurableSpace (Equiv.Perm {x : Fin n // x ∈ M}) := ⊤
    let _ : MeasurableSingletonClass (Equiv.Perm {x : Fin n // x ∈ M}) := ⟨fun _ ↦ trivial⟩
    have hprob_nn : 0 ≤ (@Equiv.Perm.uniformMeasure {x : Fin n // x ∈ M} ⊤).real
        {τ : Equiv.Perm {x : Fin n // x ∈ M} |
          (⟨M, τ⟩ : MarkedPerm n) ∈ unmarkedRecordEvent (bmbPerm n p) i} :=
      measureReal_nonneg
    have hbad_nn : 0 ≤ badTerm M := by positivity
    split_ifs with h1 h2
    · exact absurd h2 h1.1
    · have hM_lb : c0 ≤ (#M : ℝ) := by
        have hinter_le : #(Tbot ∩ M) ≤ #M := Finset.card_le_card Finset.inter_subset_right
        have hinter_real : (#(Tbot ∩ M) : ℝ) ≤ (#M : ℝ) := by exact_mod_cast hinter_le
        have hc0_le : c0 ≤ (1 / 2 : ℝ) * ((p : ℝ) * (#Tbot : ℝ)) := by
          dsimp only [c0]
          nlinarith
        exact hc0_le.trans (le_trans (le_of_lt h1.2) hinter_real)
      exact fiber_unmarked_ge M hik h1.1 hc0_pos hM_lb
    · linarith
    · linarith
  have hsum_le :
      (∑ M : Finset (Fin n), w M * (if i ∉ M ∧ PG M then (1 : ℝ) else 0)) -
        (∑ M : Finset (Fin n), w M * (if i ∉ M then badTerm M else 0)) ≤
        (markedPermMeasure n p).real (unmarkedRecordEvent (bmbPerm n p) i) := by
    rw [probReal_markedPermMeasure_eq_sum_uniformMeasure, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun M _ ↦ ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hfiber M) (hw_nonneg M)
  have hsum1 :
      (∑ M : Finset (Fin n), w M * (if i ∉ M ∧ PG M then (1 : ℝ) else 0)) =
        (markedPermMeasure n p).real {ω : MarkedPerm n | i ∉ ω.marked ∧ PG ω.marked} := by
    rw [← integral_markedFunc_eq_sum p (fun M ↦ if i ∉ M ∧ PG M then (1 : ℝ) else 0)]
    have hind : (fun ω : MarkedPerm n ↦ if i ∉ ω.marked ∧ PG ω.marked then (1 : ℝ) else 0) =
        {ω : MarkedPerm n | i ∉ ω.marked ∧ PG ω.marked}.indicator (1 : MarkedPerm n → ℝ) := by
      ext ω
      by_cases hω : i ∉ ω.marked ∧ PG ω.marked <;> simp [hω]
    rw [hind, integral_indicator_one MeasurableSet.of_discrete]
  have hbad_erase : ∀ M : Finset (Fin n), badTerm (M.erase i) = badTerm M := fun M ↦ by
    simp only [badTerm, hprod_erase M]
  have hsum2 :
      (∑ M : Finset (Fin n), w M * (if i ∉ M then badTerm M else 0)) ≤
        (1 / 2 : ℝ) * (1 - (p : ℝ)) := by
    rw [← integral_markedFunc_eq_sum p (fun M ↦ if i ∉ M then badTerm M else 0),
      integral_ite_notMem_of_erase p i badTerm hbad_erase]
    have hint_bad :
        (∫ ω : MarkedPerm n, badTerm ω.marked ∂markedPermMeasure n p) =
          ((p : ℝ) ^ 2 * (#T₂ : ℝ) * (#T₃ : ℝ)) / c0 := by
      simp only [badTerm]
      rw [integral_div, integral_prod_card_inter_markedPermMeasure p hdj23]
    rw [hint_bad]
    have hprod_le : (#T₂ : ℝ) * (#T₃ : ℝ) ≤ s ^ 2 / 8 := by
      have h2_nn : 0 ≤ (#T₂ : ℝ) := Nat.cast_nonneg _
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      nlinarith
    have hs_sq : s ^ 2 = (n : ℝ) / (p : ℝ) := Real.sq_sqrt (by positivity)
    have hfrac_le : ((p : ℝ) ^ 2 * (#T₂ : ℝ) * (#T₃ : ℝ)) / c0 ≤ 1 / 2 := by
      have hnum_le : (p : ℝ) ^ 2 * (#T₂ : ℝ) * (#T₃ : ℝ) ≤ (p : ℝ) ^ 2 * (s ^ 2 / 8) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _)
      have hdiv_step : ((p : ℝ) ^ 2 * (#T₂ : ℝ) * (#T₃ : ℝ)) / c0 ≤
          ((p : ℝ) ^ 2 * (s ^ 2 / 8)) / c0 :=
        div_le_div_of_nonneg_right hnum_le hc0_pos.le
      have hcalc : ((p : ℝ) ^ 2 * (s ^ 2 / 8)) / c0 = 1 / 2 := by
        rw [hs_sq]
        dsimp only [c0]
        field_simp [hp_pos.ne', hn_pos.ne']
        ring
      exact hdiv_step.trans_eq hcalc
    have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    nlinarith
  linarith [hsum_le, hsum1, hnot_and, hsum2]

/-- **Non-asymptotic BMB lower bound on unmarked records**: if $32 \le np$ and
$4096 \le n / p$, then
$\frac{1}{256}(1 - p)\sqrt{n / p} \le \mathbb{E}[\lambda_u(X(\bar X_{\mathrm{BMB}}))]$. -/
theorem expectedUnmarkedRecords_bmbPerm_ge {n : ℕ} {p : unitInterval}
    (hnp : 32 ≤ (n : ℝ) * (p : ℝ)) (hdiv : 4096 ≤ (n : ℝ) / (p : ℝ)) :
    (1 / 256 : ℝ) * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) ≤
      expectedUnmarkedRecords (bmbPerm n p) p := by
  obtain ⟨_, _, _, _, hshift_eq, hshift_succ, _, hs16, hr_le⟩ :=
    bmb_param_bounds hnp hdiv
  set s : ℝ := Real.sqrt ((n : ℝ) / (p : ℝ))
  set r : ℕ := ⌊s / 8⌋₊
  have hr_le_n : r ≤ n := le_trans hr_le (le_trans (Nat.le_succ _) hshift_succ)
  let R : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r)
  have hR_card : #R = r := card_filter_val_lt hr_le_n
  have hsum_ge :
      ∑ i ∈ R, (markedPermMeasure n p).real (unmarkedRecordEvent (bmbPerm n p) i) ≤
        expectedUnmarkedRecords (bmbPerm n p) p := by
    rw [expectedUnmarkedRecords_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
      (fun _ _ _ ↦ measureReal_nonneg)
  have hterm_ge :
      (r : ℝ) * ((1 / 4 : ℝ) * (1 - (p : ℝ))) ≤
        ∑ i ∈ R, (markedPermMeasure n p).real (unmarkedRecordEvent (bmbPerm n p) i) := by
    have hconst : (r : ℝ) * ((1 / 4 : ℝ) * (1 - (p : ℝ))) =
        ∑ _i ∈ R, (1 / 4 : ℝ) * (1 - (p : ℝ)) := by
      rw [Finset.sum_const, hR_card, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    exact probReal_unmarkedRecordEvent_bmbPerm_ge_quarter hnp hdiv (Finset.mem_filter.mp hi).2
  have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have h64 : (1 / 64 : ℝ) * (1 - (p : ℝ)) * s ≤ (r : ℝ) * ((1 / 4 : ℝ) * (1 - (p : ℝ))) := by
    have hmul : (s / 16) * ((1 / 4 : ℝ) * (1 - (p : ℝ))) ≤
        (r : ℝ) * ((1 / 4 : ℝ) * (1 - (p : ℝ))) :=
      mul_le_mul_of_nonneg_right hs16 (by positivity)
    linarith
  have h256 : (1 / 256 : ℝ) * (1 - (p : ℝ)) * s ≤ (1 / 64 : ℝ) * (1 - (p : ℝ)) * s := by
    have hprod : 0 ≤ (1 - (p : ℝ)) * s := mul_nonneg h1p hs_nn
    linarith
  exact h256.trans (h64.trans (hterm_ge.trans hsum_ge))

/-- **Non-asymptotic BMB lower bound on total records**: if $32 \le np$ and
$4096 \le n / p$, then
$\frac{1}{256}(1 - p)\sqrt{n / p} \le \mathbb{E}[\lambda(X(\bar X_{\mathrm{BMB}}))]$. -/
theorem expectedRecords_bmbPerm_ge {n : ℕ} {p : unitInterval}
    (hnp : 32 ≤ (n : ℝ) * (p : ℝ)) (hdiv : 4096 ≤ (n : ℝ) / (p : ℝ)) :
    (1 / 256 : ℝ) * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) ≤
      expectedRecords (bmbPerm n p) p := by
  rw [expectedRecords_eq_add]
  have h1 := expectedUnmarkedRecords_bmbPerm_ge hnp hdiv
  have h2 := expectedMarkedRecords_nonneg (bmbPerm n p) p
  linarith

/-- **Non-asymptotic lower bound on worst-case expected records**: if $32 \le np$ and
$4096 \le n / p$, then
$\frac{1}{256}(1 - p)\sqrt{n / p} \le \max_{\bar X} \mathbb{E}[\lambda(X(\bar X))]$. -/
theorem maxExpectedRecords_ge {n : ℕ} {p : unitInterval}
    (hnp : 32 ≤ (n : ℝ) * (p : ℝ)) (hdiv : 4096 ≤ (n : ℝ) / (p : ℝ)) :
    (1 / 256 : ℝ) * (1 - (p : ℝ)) * Real.sqrt ((n : ℝ) / (p : ℝ)) ≤
      maxExpectedRecords n p :=
  (expectedRecords_bmbPerm_ge hnp hdiv).trans (expectedRecords_le_maxExpectedRecords _ _)

end NonAsymptoticLowerBound

section AsymptoticLowerBounds

private lemma eventually_div_ge_4096_of_eventually_mul_ge_32 {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, 32 ≤ (n : ℝ) * (p n : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop, 4096 ≤ (n : ℝ) / (p n : ℝ) := by
  filter_upwards [hp, Filter.eventually_ge_atTop (4096 : ℕ)] with n hnp hn4096
  have hp_nonneg : 0 ≤ (p n : ℝ) := (p n).2.1
  have hp_pos : 0 < (p n : ℝ) := by
    by_contra hp0
    have hpeq : (p n : ℝ) = 0 := le_antisymm (not_lt.mp hp0) hp_nonneg
    rw [hpeq, mul_zero] at hnp
    linarith
  have hn_real : (4096 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4096
  have hn_div : (n : ℝ) ≤ (n : ℝ) / (p n : ℝ) := by
    rw [le_div_iff₀ hp_pos]
    exact mul_le_of_le_one_right (by linarith) (p n).2.2
  exact hn_real.trans hn_div

/-- Asymptotic BMB lower bound on unmarked records whenever `32 ≤ n * p n` eventually. -/
theorem isBigO_bmbPerm_unmarked_of_eventually_le {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, 32 ≤ (n : ℝ) * (p n : ℝ)) :
    (fun n : ℕ ↦ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ expectedUnmarkedRecords (bmbPerm n (p n)) (p n)) := by
  refine Asymptotics.IsBigO.of_bound (256 : ℝ) ?_
  filter_upwards [hp, eventually_div_ge_4096_of_eventually_mul_ge_32 hp] with n hnp hdiv
  have hge := expectedUnmarkedRecords_bmbPerm_ge hnp hdiv
  have h1p : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
  have hlhs_nn : 0 ≤ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ)) :=
    mul_nonneg h1p (Real.sqrt_nonneg _)
  have hrhs_nn : 0 ≤ expectedUnmarkedRecords (bmbPerm n (p n)) (p n) :=
    expectedUnmarkedRecords_nonneg _ _
  rw [Real.norm_eq_abs, abs_of_nonneg hlhs_nn, Real.norm_eq_abs, abs_of_nonneg hrhs_nn]
  linarith

/-- Asymptotic BMB lower bound on total records whenever `32 ≤ n * p n` eventually. -/
theorem isBigO_bmbPerm_of_eventually_le {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, 32 ≤ (n : ℝ) * (p n : ℝ)) :
    (fun n : ℕ ↦ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ expectedRecords (bmbPerm n (p n)) (p n)) := by
  refine Asymptotics.IsBigO.of_bound (256 : ℝ) ?_
  filter_upwards [hp, eventually_div_ge_4096_of_eventually_mul_ge_32 hp] with n hnp hdiv
  have hge := expectedRecords_bmbPerm_ge hnp hdiv
  have h1p : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
  have hlhs_nn : 0 ≤ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ)) :=
    mul_nonneg h1p (Real.sqrt_nonneg _)
  have hrhs_nn : 0 ≤ expectedRecords (bmbPerm n (p n)) (p n) := expectedRecords_nonneg _ _
  rw [Real.norm_eq_abs, abs_of_nonneg hlhs_nn, Real.norm_eq_abs, abs_of_nonneg hrhs_nn]
  linarith

/-- Asymptotic lower bound on worst-case expected records whenever `32 ≤ n * p n` eventually. -/
theorem isBigO_maxExpectedRecords_of_eventually_le {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, 32 ≤ (n : ℝ) * (p n : ℝ)) :
    (fun n : ℕ ↦ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ maxExpectedRecords n (p n)) := by
  refine Asymptotics.IsBigO.of_bound (256 : ℝ) ?_
  filter_upwards [hp, eventually_div_ge_4096_of_eventually_mul_ge_32 hp] with n hnp hdiv
  have hge := maxExpectedRecords_ge hnp hdiv
  have h1p : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
  have hlhs_nn : 0 ≤ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ)) :=
    mul_nonneg h1p (Real.sqrt_nonneg _)
  have hrhs_nn : 0 ≤ maxExpectedRecords n (p n) := maxExpectedRecords_nonneg _ _
  rw [Real.norm_eq_abs, abs_of_nonneg hlhs_nn, Real.norm_eq_abs, abs_of_nonneg hrhs_nn]
  linarith

/-- Asymptotic BMB lower bound under $n p_n \to \infty$. -/
theorem isBigO_bmbPerm_of_tendsto {p : ℕ → unitInterval}
    (hp : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop) :
    (fun n : ℕ ↦ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ expectedRecords (bmbPerm n (p n)) (p n)) :=
  isBigO_bmbPerm_of_eventually_le (hp.eventually_ge_atTop 32)

/-- Asymptotic lower bound on worst-case expected records under $n p_n \to \infty$. -/
theorem isBigO_maxExpectedRecords_of_tendsto {p : ℕ → unitInterval}
    (hp : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop) :
    (fun n : ℕ ↦ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ maxExpectedRecords n (p n)) :=
  isBigO_maxExpectedRecords_of_eventually_le (hp.eventually_ge_atTop 32)

private lemma tendsto_mul_atTop_of_isLittleO_inv {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[Filter.atTop] (fun n : ℕ ↦ (p n : ℝ))) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  set M : ℝ := max b 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right b 1)
  have hbound := hp.def (inv_pos.mpr hM_pos)
  filter_upwards [hbound, Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le),
    Real.norm_eq_abs, abs_of_nonneg (p n).2.1] at hn
  have hMn : M ≤ (n : ℝ) * (p n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hn (mul_nonneg hn_pos.le hM_pos.le)
    have hleft : (n : ℝ) * M * (n : ℝ)⁻¹ = M := by
      field_simp [hn_pos.ne']
    have hright : (n : ℝ) * M * (M⁻¹ * (p n : ℝ)) = (n : ℝ) * (p n : ℝ) := by
      field_simp [hM_pos.ne']
    rw [hleft, hright] at hmul
    exact hmul
  exact (le_max_left b 1).trans hMn

/-- Asymptotic BMB lower bound under $p \gg n^{-1}$. -/
theorem isBigO_bmbPerm_of_isLittleO_inv {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[Filter.atTop] (fun n : ℕ ↦ (p n : ℝ))) :
    (fun n : ℕ ↦ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ expectedRecords (bmbPerm n (p n)) (p n)) :=
  isBigO_bmbPerm_of_tendsto (tendsto_mul_atTop_of_isLittleO_inv hp)

/-- Asymptotic worst-case lower bound under $p \gg n^{-1}$. -/
theorem isBigO_maxExpectedRecords_of_isLittleO_inv {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[Filter.atTop] (fun n : ℕ ↦ (p n : ℝ))) :
    (fun n : ℕ ↦ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ maxExpectedRecords n (p n)) :=
  isBigO_maxExpectedRecords_of_tendsto (tendsto_mul_atTop_of_isLittleO_inv hp)

/-- Under $p \gg n^{-1}$ and $1 - p \gg n^{-1/2}$, $\mathbb{E}[\lambda(X(\bar X_{\mathrm{BMB}}))]
\to \infty$. -/
theorem tendsto_expectedRecords_bmbPerm_atTop {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[Filter.atTop] (fun n : ℕ ↦ (p n : ℝ)))
    (h1p : (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) =o[Filter.atTop] (fun n : ℕ ↦ 1 - (p n : ℝ))) :
    Filter.Tendsto (fun n : ℕ ↦ expectedRecords (bmbPerm n (p n)) (p n))
      Filter.atTop Filter.atTop := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_mul_atTop_of_isLittleO_inv hp
  have hev32 : ∀ᶠ n : ℕ in Filter.atTop, 32 ≤ (n : ℝ) * (p n : ℝ) :=
    htend.eventually_ge_atTop 32
  have hev4096 := eventually_div_ge_4096_of_eventually_mul_ge_32 hev32
  rw [Filter.tendsto_atTop]
  intro B
  set M : ℝ := 256 * max B 1
  have hM_pos : 0 < M := by positivity
  have hbound := h1p.def (inv_pos.mpr hM_pos)
  filter_upwards [hev32, hev4096, hbound, Filter.eventually_ge_atTop (1 : ℕ)] with
    n hnp hdiv hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hrpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
  have h1p_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
  rw [hrpow, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
    Real.norm_eq_abs, abs_of_nonneg h1p_nn] at hn
  have hM_le : M ≤ (1 - (p n : ℝ)) * Real.sqrt (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hn (mul_nonneg hsqrt_pos.le hM_pos.le)
    have hleft : Real.sqrt (n : ℝ) * M * (Real.sqrt (n : ℝ))⁻¹ = M := by
      field_simp [hsqrt_pos.ne']
    have hright : Real.sqrt (n : ℝ) * M * (M⁻¹ * (1 - (p n : ℝ))) =
        (1 - (p n : ℝ)) * Real.sqrt (n : ℝ) := by
      field_simp [hM_pos.ne']
    rw [hleft, hright] at hmul
    exact hmul
  have hp_pos : 0 < (p n : ℝ) := by
    by_contra hp0
    have hpeq : (p n : ℝ) = 0 := le_antisymm (not_lt.mp hp0) (p n).2.1
    rw [hpeq, mul_zero] at hnp
    linarith
  have hn_le_div : (n : ℝ) ≤ (n : ℝ) / (p n : ℝ) := by
    rw [le_div_iff₀ hp_pos]
    exact mul_le_of_le_one_right hn_pos.le (p n).2.2
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) / (p n : ℝ)) :=
    Real.sqrt_le_sqrt hn_le_div
  have hB_le : B ≤ (1 / 256 : ℝ) * (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ)) := by
    have h1 : M ≤ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ)) :=
      hM_le.trans (mul_le_mul_of_nonneg_left hsqrt_le h1p_nn)
    have hB_max : B ≤ max B 1 := le_max_left B 1
    dsimp only [M] at h1
    linarith
  exact hB_le.trans (expectedRecords_bmbPerm_ge hnp hdiv)

/-- Under $p \gg n^{-1}$ and $1 - p \gg n^{-1/2}$, $\max_{\bar X}\mathbb{E}[\lambda(X)]
\to \infty$. -/
theorem tendsto_maxExpectedRecords_atTop {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[Filter.atTop] (fun n : ℕ ↦ (p n : ℝ)))
    (h1p : (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) =o[Filter.atTop] (fun n : ℕ ↦ 1 - (p n : ℝ))) :
    Filter.Tendsto (fun n : ℕ ↦ maxExpectedRecords n (p n)) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun n ↦ expectedRecords_le_maxExpectedRecords (bmbPerm n (p n)) (p n))
    (tendsto_expectedRecords_bmbPerm_atTop hp h1p)

/-- Asymptotic BMB lower bound and divergence in Pittel's regime $p \gg n^{-1}$ and
$1 - p \gg n^{-1/2}$. -/
theorem isBigO_bmbPerm_of_isLittleO {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[Filter.atTop] (fun n : ℕ ↦ (p n : ℝ)))
    (h1p : (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) =o[Filter.atTop] (fun n ↦ 1 - (p n : ℝ))) :
    (fun n : ℕ ↦ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ))) =O[Filter.atTop]
        (fun n : ℕ ↦ expectedRecords (bmbPerm n (p n)) (p n)) ∧
      Filter.Tendsto (fun n : ℕ ↦ expectedRecords (bmbPerm n (p n)) (p n))
        Filter.atTop Filter.atTop :=
  ⟨isBigO_bmbPerm_of_isLittleO_inv hp, tendsto_expectedRecords_bmbPerm_atTop hp h1p⟩

/-- Asymptotic worst-case lower bound and divergence in Pittel's regime $p \gg n^{-1}$ and
$1 - p \gg n^{-1/2}$. -/
theorem isBigO_maxExpectedRecords_of_isLittleO {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[Filter.atTop] (fun n : ℕ ↦ (p n : ℝ)))
    (h1p : (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) =o[Filter.atTop] (fun n ↦ 1 - (p n : ℝ))) :
    (fun n : ℕ ↦ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ))) =O[Filter.atTop]
        (fun n : ℕ ↦ maxExpectedRecords n (p n)) ∧
      Filter.Tendsto (fun n : ℕ ↦ maxExpectedRecords n (p n)) Filter.atTop Filter.atTop :=
  ⟨isBigO_maxExpectedRecords_of_isLittleO_inv hp, tendsto_maxExpectedRecords_atTop hp h1p⟩

end AsymptoticLowerBounds

section ExactOrder

/-- **Main exact-order theorem (divergence form)**: under $n p_n \to \infty$ and
$1 - p_n \ge c \, n^{-1/2} \log n$ eventually ($c > 0$),
$\max_{\bar X} \mathbb{E}[\lambda(X)] = \Theta((1 - p_n)\sqrt{n / p_n})$. -/
theorem maxExpectedRecords_isTheta_of_tendsto {p : ℕ → unitInterval} {c : ℝ} (hc : 0 < c)
    (hp : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop)
    (h1p : ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ≤ 1 - (p n : ℝ)) :
    (fun n : ℕ ↦ maxExpectedRecords n (p n)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ))) :=
  ⟨corollary1_maxExpectedRecords_isBigO hc hp h1p, isBigO_maxExpectedRecords_of_tendsto hp⟩

/-- **Main exact-order theorem**: under $p_n \gg n^{-1}$ (`n⁻¹ =o p_n`) and
$1 - p_n \ge c \, n^{-1/2} \log n$ eventually ($c > 0$),
$\max_{\bar X} \mathbb{E}[\lambda(X)] = \Theta((1 - p_n)\sqrt{n / p_n})$. -/
theorem exactOrder_maxExpectedRecords_isTheta {p : ℕ → unitInterval} {c : ℝ} (hc : 0 < c)
    (hp : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[Filter.atTop] (fun n : ℕ ↦ (p n : ℝ)))
    (h1p : ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ≤ 1 - (p n : ℝ)) :
    (fun n : ℕ ↦ maxExpectedRecords n (p n)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ))) :=
  maxExpectedRecords_isTheta_of_tendsto hc (tendsto_mul_atTop_of_isLittleO_inv hp) h1p

end ExactOrder

section NonVacuity

/-- Constant $1 / 2$ marking-probability sequence. -/
noncomputable def halfProbSeq : ℕ → unitInterval :=
  fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩

/-- Slowly decaying marking-probability sequence $p_n = \min(1, n^{-1/3})$. -/
noncomputable def invCbrtProbSeq (n : ℕ) : unitInterval :=
  ⟨min 1 ((n : ℝ) ^ (-(1 / 3 : ℝ))),
    le_min zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    min_le_left _ _⟩

private lemma rpow_neg_half_mul_log_le_two {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ≤ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hrpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
  have hlog_eq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
    rw [Real.log_sqrt hn_pos.le]
    ring
  have hlog_le : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
    Real.log_le_self hsqrt_pos.le
  rw [hrpow, hlog_eq]
  have hmul : (Real.sqrt (n : ℝ))⁻¹ * (2 * Real.log (Real.sqrt (n : ℝ))) ≤
      (Real.sqrt (n : ℝ))⁻¹ * (2 * Real.sqrt (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hsqrt_pos.le)
  have hright : (Real.sqrt (n : ℝ))⁻¹ * (2 * Real.sqrt (n : ℝ)) = 2 := by
    field_simp [hsqrt_pos.ne']
  exact hmul.trans_eq hright

/-- Intended-domain non-vacuity check for the constant sequence `p n = 1 / 2`. -/
theorem nonvacuity_half_seq :
    (∀ n : ℕ, 2 ≤ n → 0 < (halfProbSeq n : ℝ) ∧ (halfProbSeq n : ℝ) < 1) ∧
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (halfProbSeq n : ℝ)) Filter.atTop Filter.atTop ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
        c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ≤ 1 - (halfProbSeq n : ℝ)) ∧
      (∃ n : ℕ, 32 ≤ (n : ℝ) * (halfProbSeq n : ℝ) ∧
        4096 ≤ (n : ℝ) / (halfProbSeq n : ℝ)) ∧
      (0 : ℝ) < (1 / 256 : ℝ) * (1 - (halfProbSeq 2048 : ℝ)) *
        Real.sqrt ((2048 : ℝ) / (halfProbSeq 2048 : ℝ)) ∧
      (1 / 256 : ℝ) * (1 - (halfProbSeq 2048 : ℝ)) *
        Real.sqrt ((2048 : ℝ) / (halfProbSeq 2048 : ℝ)) ≤
        expectedUnmarkedRecords (bmbPerm 2048 (halfProbSeq 2048)) (halfProbSeq 2048) := by
  have hval (n : ℕ) : (halfProbSeq n : ℝ) = 1 / 2 := rfl
  refine ⟨fun _ _ ↦ by norm_num [hval], ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [hval]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num)
  · refine ⟨1 / 4, by norm_num, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    rw [hval]
    have h2 := rpow_neg_half_mul_log_le_two hn
    linarith
  · exact ⟨2048, by norm_num [hval], by norm_num [hval]⟩
  · rw [hval]
    have hsqrt : 0 < Real.sqrt ((2048 : ℝ) / (1 / 2 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
    positivity
  · exact expectedUnmarkedRecords_bmbPerm_ge (by norm_num [hval]) (by norm_num [hval])

/-- Intended-domain non-vacuity check for `p n = min 1 (n ^ (-1 / 3))`, verifying both
$p \gg n^{-1}$ and $1 - p \ge c n^{-1/2} \log n$. -/
theorem nonvacuity_invCbrt_seq :
    (∀ n : ℕ, 2 ≤ n → 0 < (invCbrtProbSeq n : ℝ) ∧ (invCbrtProbSeq n : ℝ) < 1) ∧
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (invCbrtProbSeq n : ℝ))
        Filter.atTop Filter.atTop ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
        c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ≤ 1 - (invCbrtProbSeq n : ℝ)) ∧
      (∃ n : ℕ, 32 ≤ (n : ℝ) * (invCbrtProbSeq n : ℝ) ∧
        4096 ≤ (n : ℝ) / (invCbrtProbSeq n : ℝ)) ∧
      (0 : ℝ) < (1 / 256 : ℝ) * (1 - (invCbrtProbSeq 512 : ℝ)) *
        Real.sqrt ((512 : ℝ) / (invCbrtProbSeq 512 : ℝ)) ∧
      (1 / 256 : ℝ) * (1 - (invCbrtProbSeq 512 : ℝ)) *
        Real.sqrt ((512 : ℝ) / (invCbrtProbSeq 512 : ℝ)) ≤
        expectedUnmarkedRecords (bmbPerm 512 (invCbrtProbSeq 512)) (invCbrtProbSeq 512) := by
  have hp_eq_of_ge1 {n : ℕ} (hn : 1 ≤ n) :
      (invCbrtProbSeq n : ℝ) = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle1 : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    exact min_eq_right hle1
  have h512_val : (invCbrtProbSeq 512 : ℝ) = 1 / 8 := by
    rw [hp_eq_of_ge1 (by omega)]
    have h512 : ((512 : ℕ) : ℝ) = (8 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h512, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    rw [hp_eq_of_ge1 (by omega)]
    exact ⟨Real.rpow_pos_of_pos (by linarith) _,
      Real.rpow_lt_one_of_one_lt_of_neg hn1 (by norm_num)⟩
  · have htend_rpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 / 3 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
    refine htend_rpow.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [hp_eq_of_ge1 hn]
    symm
    calc
      (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + -(1 / 3 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ (2 / 3 : ℝ) := by norm_num
  · refine ⟨1 / 4, by norm_num, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (8 : ℕ)] with n hn8
    rw [hp_eq_of_ge1 (by omega)]
    have hn_real : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
    have hle8 : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (8 : ℝ) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hn_real (by norm_num)
    have h8_val : (8 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 2 := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h8, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    have h2 := rpow_neg_half_mul_log_le_two (by omega : 1 ≤ n)
    linarith
  · exact ⟨512, by norm_num [h512_val], by norm_num [h512_val]⟩
  · rw [h512_val]
    have hsqrt : 0 < Real.sqrt ((512 : ℝ) / (1 / 8 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
    positivity
  · exact expectedUnmarkedRecords_bmbPerm_ge (by norm_num [h512_val]) (by norm_num [h512_val])

/-- Concrete `IsTheta` instantiation of the main exact-order theorem on `halfProbSeq`
(`p = 1/2`). -/
theorem halfProbSeq_isTheta :
    (fun n : ℕ ↦ maxExpectedRecords n (halfProbSeq n)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (1 - (halfProbSeq n : ℝ)) * Real.sqrt ((n : ℝ) / (halfProbSeq n : ℝ))) := by
  obtain ⟨_, htend, ⟨c, hc, h1p⟩, _⟩ := nonvacuity_half_seq
  exact maxExpectedRecords_isTheta_of_tendsto hc htend h1p

/-- Concrete `IsTheta` instantiation of the main exact-order theorem on `invCbrtProbSeq`. -/
theorem invCbrtProbSeq_isTheta :
    (fun n : ℕ ↦ maxExpectedRecords n (invCbrtProbSeq n)) =Θ[Filter.atTop]
      (fun n : ℕ ↦
        (1 - (invCbrtProbSeq n : ℝ)) * Real.sqrt ((n : ℝ) / (invCbrtProbSeq n : ℝ))) := by
  obtain ⟨_, htend, ⟨c, hc, h1p⟩, _⟩ := nonvacuity_invCbrt_seq
  exact maxExpectedRecords_isTheta_of_tendsto hc htend h1p

end NonVacuity

end Papers.arxiv_2501_06905
