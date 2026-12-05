module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Yankovskiy, "Positional
   queuetions", arXiv:2512.11185 (v1), https://arxiv.org/abs/2512.11185. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11185.GSPQueuetion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Second-Price Positional Queuetions: Theorem 3 and Counterexamples

This module formalizes Theorem 3 in Section 5 of Vladimir Yankovskiy,
*"Positional queuetions"* (`arXiv:2512.11185v1`,
`main.tex`, lines 226–238), together with compiling counterexamples
for Lemma 3 and Theorem 3 (`README.md#formalization-notes` Items 2–3):

- **Theorem 3 — Extremal GSP equilibrium and maximum organizer revenue (`main.tex:226-238`)**:
  - Extremal GSP bid profile $B_{\sigma(k)} = \sum_{i \ge k} t_{\sigma(i)} v_{\sigma(i-1)}$
    (`gspMaxBid`, `main.tex:233`).
  - When $t_i > 0$ and $v_i > 0$, `gspMaxBid t v σ ∘ σ` is strictly decreasing
    (`strictAnti_gspMaxBid`), so `Tuple.sortDesc (gspMaxBid t v σ) = σ` (`sortDesc_gspMaxBid`) and
    `gspMaxBid t v σ` is a strategic-form `GameTheory.IsNashEquilibrium` of
    `(gspMechanism t).inducedGame v` (`isNashEquilibrium_gspMechanism_gspMaxBid`).
  - Sharp revenue upper bound `gspRevenue t B σ ≤ vcgMaxRevenue t v σ` across all GSP Nash
    equilibria with queue order $\sigma$ (`gspRevenue_le_vcgMaxRevenue_of_isGSPNashEquilibrium`),
    exact attainment `gspRevenue_gspMaxBid`, and revenue equivalence with VCG
    (`isGSPNashEquilibrium_gspMaxBid_and_gspRevenue_le`).
- **Compiling counterexamples (`README.md#formalization-notes` Items 2–3)**:
  - `exists_gspNashEquilibrium_not_printedLemma3`: $N = 3$ counterexample to the mis-indexed upper
    bound in Lemma 3 (`main.tex:186, 222`), also witnessing `GameTheory.IsNashEquilibrium`.
  - `exists_gspNashEquilibrium_gspRevenue_ne_printedTheorem3`: $N = 2$ counterexample to the
    unshifted display formulas in Theorem 3 (`main.tex:227, 237`), also witnessing
    `GameTheory.IsNashEquilibrium`.
  - `exists_monotone_no_gspNashEquilibrium`: $N = 3$ counterexample showing that under the literal
    "non-descending" wording (`Monotone (v ∘ σ)`) in `main.tex:227`, no GSP Nash equilibrium
    exists at all.

## Main declarations

- `Papers.«arxiv-2512.11185».gspMaxBid`,
  `Papers.«arxiv-2512.11185».strictAnti_gspMaxBid`,
  `Papers.«arxiv-2512.11185».sortDesc_gspMaxBid`,
  `Papers.«arxiv-2512.11185».isGSPNashEquilibrium_gspMaxBid`,
  `Papers.«arxiv-2512.11185».isNashEquilibrium_gspMechanism_gspMaxBid`,
  `Papers.«arxiv-2512.11185».gspNextBid_le_gspMaxBid_of_isGSPNashEquilibrium`,
  `Papers.«arxiv-2512.11185».gspRevenue_gspMaxBid`,
  `Papers.«arxiv-2512.11185».gspRevenue_le_vcgMaxRevenue_of_isGSPNashEquilibrium`,
  `Papers.«arxiv-2512.11185».isGSPNashEquilibrium_gspMaxBid_and_gspRevenue_le`: Theorem 3
  extremal GSP equilibrium and maximum organizer revenue (`main.tex:226-238`).
- `Papers.«arxiv-2512.11185».gspPrintedTheorem3Revenue`,
  `Papers.«arxiv-2512.11185».exists_gspNashEquilibrium_not_printedLemma3`,
  `Papers.«arxiv-2512.11185».exists_gspNashEquilibrium_gspRevenue_ne_printedTheorem3`,
  `Papers.«arxiv-2512.11185».exists_monotone_no_gspNashEquilibrium`: compiling counterexamples
  for Lemma 3 and Theorem 3 (`README.md#formalization-notes` Items 2–3).

## Source correspondence

- `main.tex`, lines 183–224 (Lemma 3 counterexample):
  `exists_gspNashEquilibrium_not_printedLemma3`.
- `main.tex`, lines 226–238 (Theorem 3, proof, and counterexamples):
  `gspMaxBid`, `strictAnti_gspMaxBid`, `sortDesc_gspMaxBid`, `isGSPNashEquilibrium_gspMaxBid`,
  `isNashEquilibrium_gspMechanism_gspMaxBid`, `gspNextBid_le_gspMaxBid_of_isGSPNashEquilibrium`,
  `gspRevenue_gspMaxBid`, `gspRevenue_le_vcgMaxRevenue_of_isGSPNashEquilibrium`,
  `isGSPNashEquilibrium_gspMaxBid_and_gspRevenue_le`, `gspPrintedTheorem3Revenue`,
  `exists_gspNashEquilibrium_gspRevenue_ne_printedTheorem3`,
  `exists_monotone_no_gspNashEquilibrium`.
-/

public section

namespace Papers.arxiv_2512_11185

open Finset

variable {N : ℕ}

/-! ### Theorem 3: Extremal GSP Equilibrium and Maximum Organizer Revenue -/

/-- Extremal GSP equilibrium bid profile $B_{\sigma(k)} = \sum_{i \ge k} t_{\sigma(i)}
v_{\sigma(i-1)}$ (`main.tex:233`, with index $v_{\sigma(i-1)}$ matching the VCG-to-GSP image of
`vcgMaxBid v σ`). -/
def gspMaxBid (t v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : Fin N → ℝ :=
  gspBidOfVCG t (vcgMaxBid v σ) σ

/-- Definitional equality for `gspMaxBid`. -/
theorem gspMaxBid_def (t v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    gspMaxBid t v σ = gspBidOfVCG t (vcgMaxBid v σ) σ := by
  rfl

/-- Explicit slot evaluation of `gspMaxBid`:
$\mathrm{gspMaxBid}(t, v, \sigma)(\sigma(k)) = \sum_{i \ge k} t_{\sigma(i)} v_{\sigma(i-1)}$. -/
@[simp, grind =]
theorem gspMaxBid_apply_slot (t v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    gspMaxBid t v σ (σ k) =
      ∑ i : Fin N with k ≤ i, t (σ i) * v (σ (vcgPrevSlot i)) := by
  simp [gspMaxBid_def]

/-- Next-slot bid under `gspMaxBid t v σ`:
$\mathrm{gspNextBid}(\mathrm{gspMaxBid}(t, v, \sigma), \sigma, i) =
\sum_{j > i} t_{\sigma(j)} v_{\sigma(j-1)}$. -/
@[simp]
theorem gspNextBid_gspMaxBid (t v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    gspNextBid (gspMaxBid t v σ) σ i =
      ∑ j : Fin N with i < j, t (σ j) * v (σ (vcgPrevSlot j)) := by
  simp [gspMaxBid_def]

/-- When $t_i > 0$ and $v_i > 0$ for all $i$, the extremal GSP bid profile `gspMaxBid t v σ ∘ σ`
is strictly decreasing (`StrictAnti`). -/
theorem strictAnti_gspMaxBid {t v : Fin N → ℝ} (σ : Equiv.Perm (Fin N))
    (ht : ∀ i, 0 < t i) (hv : ∀ i, 0 < v i) :
    StrictAnti (gspMaxBid t v σ ∘ σ) := by
  intro j k hjk
  simp only [Function.comp_apply, gspMaxBid_apply_slot]
  let sk : Finset (Fin N) := {i : Fin N | k ≤ i}
  let sj : Finset (Fin N) := {i : Fin N | j ≤ i}
  have hsub : sk ⊆ sj := by
    intro i hi
    simp only [sk, sj, mem_filter, mem_univ, true_and] at hi ⊢
    exact (le_of_lt hjk).trans hi
  have hmem_j : j ∈ sj := by simp [sj]
  have hnotmem_j : j ∉ sk := by simp [sk, not_le_of_gt hjk]
  have hsplit := Finset.sum_sdiff hsub (f := fun i ↦ t (σ i) * v (σ (vcgPrevSlot i)))
  have hsdiff_pos : 0 < ∑ i ∈ sj \ sk, t (σ i) * v (σ (vcgPrevSlot i)) :=
    sum_pos (fun i _ ↦ mul_pos (ht (σ i)) (hv (σ (vcgPrevSlot i))))
      ⟨j, Finset.mem_sdiff.mpr ⟨hmem_j, hnotmem_j⟩⟩
  change ∑ i ∈ sk, t (σ i) * v (σ (vcgPrevSlot i)) <
    ∑ i ∈ sj, t (σ i) * v (σ (vcgPrevSlot i))
  linarith

/-- When $t_i > 0$ and $v_i > 0$, `Tuple.sortDesc (gspMaxBid t v σ) = σ` uniquely (no ties
occur). -/
theorem sortDesc_gspMaxBid {t v : Fin N → ℝ} (σ : Equiv.Perm (Fin N))
    (ht : ∀ i, 0 < t i) (hv : ∀ i, 0 < v i) :
    Tuple.sortDesc (gspMaxBid t v σ) = σ :=
  sortDesc_eq_of_strictAnti (strictAnti_gspMaxBid σ ht hv)

/-- When $t_i > 0$, $v_i \ge 0$, and $v \circ \sigma$ is non-increasing (`Antitone (v ∘ σ)`), the
extremal bid profile `gspMaxBid t v σ` forms a GSP Nash equilibrium (`main.tex:233`). -/
theorem isGSPNashEquilibrium_gspMaxBid {t v : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (ht : ∀ i, 0 < t i) (hv : ∀ i, 0 ≤ v i) (hσ : Antitone (v ∘ σ)) :
    IsGSPNashEquilibrium t v (gspMaxBid t v σ) σ := by
  have hvcg := isVCGNashEquilibrium_vcgMaxBid ht hσ
  have hb_nonneg : ∀ i, 0 ≤ vcgMaxBid v σ i := fun i ↦ by
    rw [vcgMaxBid_def]
    exact hv _
  simpa [gspMaxBid_def] using isGSPNashEquilibrium_gspBidOfVCG ht hb_nonneg hvcg

/-- **Mechanism-game Theorem 3 attainment**: when $t_i > 0$, $v_i > 0$, and `Antitone (v ∘ σ)`,
the extremal bid profile `gspMaxBid t v σ` is directly a strategic-form Nash equilibrium
`GameTheory.IsNashEquilibrium ((gspMechanism t).inducedGame v) (gspMaxBid t v σ)` inducing queue
order `Tuple.sortDesc (gspMaxBid t v σ) = σ`. -/
theorem isNashEquilibrium_gspMechanism_gspMaxBid {t v : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (ht : ∀ i, 0 < t i) (hv : ∀ i, 0 < v i) (hσ : Antitone (v ∘ σ)) :
    GameTheory.IsNashEquilibrium ((gspMechanism t).inducedGame v) (gspMaxBid t v σ) := by
  refine isNashEquilibrium_gspMechanism_of_isGSPNashEquilibrium ?_
  rw [sortDesc_gspMaxBid σ ht hv]
  exact isGSPNashEquilibrium_gspMaxBid ht (fun i ↦ le_of_lt (hv i)) hσ

/-- In any GSP Nash equilibrium $(B, \sigma)$ with $t_i > 0$, telescoping adjacent downward
deviations from slot $i$ to the end of the queue bounds `gspNextBid B σ i` above by
`gspNextBid (gspMaxBid t v σ) σ i`. -/
theorem gspNextBid_le_gspMaxBid_of_isGSPNashEquilibrium {t v B : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)} (ht : ∀ i, 0 < t i) (hne : IsGSPNashEquilibrium t v B σ)
    (i : Fin N) :
    gspNextBid B σ i ≤ gspNextBid (gspMaxBid t v σ) σ i := by
  obtain ⟨_, _, hright⟩ := (isGSPNashEquilibrium_iff_interval_sums ht).mp hne
  induction hd : N - 1 - i.1 using Nat.strong_induction_on generalizing i with
  | ind d ih =>
    by_cases hnext : i.1 + 1 < N
    · let inext : Fin N := ⟨i.1 + 1, hnext⟩
      have hadj : i.1 + 1 = inext.1 := rfl
      have hlt : i < inext := Fin.lt_def.mpr (by dsimp [inext]; omega)
      have hstep := hright i inext hlt
      have hfilter : ({m : Fin N | i < m ∧ m ≤ inext} : Finset (Fin N)) = {inext} := by
        ext m
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.lt_def, Fin.le_def,
          Fin.ext_iff, inext]
        omega
      rw [hfilter, sum_singleton] at hstep
      have hih : gspNextBid B σ inext ≤ gspNextBid (gspMaxBid t v σ) σ inext :=
        ih (N - 1 - inext.1) (by dsimp [inext]; omega) inext rfl
      have hmax_step : gspNextBid (gspMaxBid t v σ) σ i =
          t (σ inext) * v (σ i) + gspNextBid (gspMaxBid t v σ) σ inext := by
        rw [gspNextBid_gspMaxBid, gspNextBid_gspMaxBid]
        have hset : ({j : Fin N | i < j} : Finset (Fin N)) =
            insert inext ({j : Fin N | inext < j} : Finset (Fin N)) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff, inext]
          omega
        have hnotmem : inext ∉ ({j : Fin N | inext < j} : Finset (Fin N)) := by simp
        rw [hset, sum_insert hnotmem, vcgPrevSlot_of_adj hadj]
      linarith
    · rw [gspNextBid_of_last B σ hnext, gspNextBid_of_last (gspMaxBid t v σ) σ hnext]

/-- At the extremal GSP bid profile `gspMaxBid t v σ`, the organizer's GSP revenue equals
`vcgMaxRevenue t v σ` ($\sum_{i} \sum_{j > i} t_{\sigma(i)} t_{\sigma(j)} v_{\sigma(j-1)}$). -/
@[simp]
theorem gspRevenue_gspMaxBid (t v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    gspRevenue t (gspMaxBid t v σ) σ = vcgMaxRevenue t v σ := by
  rw [gspMaxBid_def, gspRevenue_gspBidOfVCG, vcgRevenue_vcgMaxBid]

/-- **Theorem 3 upper bound (`main.tex:226-238`, repaired)**: in any GSP Nash equilibrium
$(B, \sigma)$ with $t_i > 0$, the organizer's GSP revenue is at most
`vcgMaxRevenue t v σ` ($\sum_{i} \sum_{j > i} t_{\sigma(i)} t_{\sigma(j)} v_{\sigma(j-1)}$). -/
theorem gspRevenue_le_vcgMaxRevenue_of_isGSPNashEquilibrium {t v B : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)} (ht : ∀ i, 0 < t i) (hne : IsGSPNashEquilibrium t v B σ) :
    gspRevenue t B σ ≤ vcgMaxRevenue t v σ := by
  rw [← gspRevenue_gspMaxBid t v σ, gspRevenue_def, gspRevenue_def]
  refine sum_le_sum fun i _ ↦ ?_
  rw [gspSlotPayment_def, gspSlotPayment_def]
  exact mul_le_mul_of_nonneg_left
    (gspNextBid_le_gspMaxBid_of_isGSPNashEquilibrium ht hne i)
    (le_of_lt (ht (σ i)))

/-- **Theorem 3 (`main.tex:226-238`, repaired attainment and revenue equivalence with VCG)**: when
$t_i > 0$, $v_i \ge 0$, and $\sigma$ sorts $v_i$ in non-ascending order (`Antitone (v ∘ σ)`),
`gspMaxBid t v σ` is a GSP Nash equilibrium achieving `vcgMaxRevenue t v σ`, which upper-bounds
the organizer's GSP revenue across all GSP Nash equilibria with queue order $\sigma$ and coincides
with the maximum VCG equilibrium revenue `vcgRevenue t (vcgMaxBid v σ) σ`. -/
theorem isGSPNashEquilibrium_gspMaxBid_and_gspRevenue_le {t v : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)} (ht : ∀ i, 0 < t i) (hv : ∀ i, 0 ≤ v i)
    (hσ : Antitone (v ∘ σ)) :
    IsGSPNashEquilibrium t v (gspMaxBid t v σ) σ ∧
      gspRevenue t (gspMaxBid t v σ) σ = vcgMaxRevenue t v σ ∧
      gspRevenue t (gspMaxBid t v σ) σ = vcgRevenue t (vcgMaxBid v σ) σ ∧
      ∀ B : Fin N → ℝ, IsGSPNashEquilibrium t v B σ →
        gspRevenue t B σ ≤ vcgMaxRevenue t v σ :=
  ⟨isGSPNashEquilibrium_gspMaxBid ht hv hσ, gspRevenue_gspMaxBid t v σ,
    by rw [gspRevenue_gspMaxBid, vcgRevenue_vcgMaxBid],
    fun _ hB ↦ gspRevenue_le_vcgMaxRevenue_of_isGSPNashEquilibrium ht hB⟩

/-- Display formula $\sum_{i} \sum_{j \le i} t_{\sigma(j)} t_{\sigma(i)} v_{\sigma(i)}$ printed in
the statement of Theorem 3 (`main.tex:227`). -/
def gspPrintedTheorem3Revenue (t v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N with j ≤ i, t (σ j) * t (σ i) * v (σ i)

/-- Definitional equality for `gspPrintedTheorem3Revenue`. -/
theorem gspPrintedTheorem3Revenue_def (t v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    gspPrintedTheorem3Revenue t v σ =
      ∑ i : Fin N, ∑ j : Fin N with j ≤ i, t (σ j) * t (σ i) * v (σ i) := by
  rfl

/-! ### Compiling Counterexamples for Lemma 3 and Theorem 3 (`README.md#formalization-notes` Items
2–3) -/

/-- **Counterexample to the printed upper bound in Lemma 3 (`main.tex:186, 222`,
`README.md#formalization-notes`
Item 2)**: for $N = 3$ participants with service times $t = (1, 1, 1) > 0$, waiting-time values
$w = (3, 2, 1) > 0$, ratios $v = w / t = (3, 2, 1)$, and sorted queue order $\sigma = 1$, the
extremal GSP bid profile $B = \mathrm{gspMaxBid}(t, v, 1) = (8, 5, 2)$ has
$\mathrm{Tuple.sortDesc}\, B = 1$ and forms a strategic-form `GameTheory.IsNashEquilibrium` of
`(gspMechanism t).inducedGame v` (hence `IsGSPNashEquilibrium t v B 1`), yet at interior slots
$j = 1 < k = 2$ we have $B_{\sigma(1)} - B_{\sigma(2)} = 5 - 2 = 3 > 2 =
v_{\sigma(1)} t_{\sigma(0)}$, violating `IsGSPPrintedLemma3Condition t v B 1`. -/
theorem exists_gspNashEquilibrium_not_printedLemma3 :
    ∃ (t w B : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)),
      (∀ i, 0 < t i) ∧ (∀ i, 0 < w i) ∧
        let v := timeValueRatio t w
        σ = Tuple.sortDesc B ∧
        Antitone (v ∘ σ) ∧
        GameTheory.IsNashEquilibrium ((gspMechanism t).inducedGame v) B ∧
        IsGSPNashEquilibrium t v B σ ∧
        ¬IsGSPPrintedLemma3Condition t v B σ := by
  let t : Fin 3 → ℝ := ![1, 1, 1]
  let w : Fin 3 → ℝ := ![3, 2, 1]
  let v : Fin 3 → ℝ := timeValueRatio t w
  let σ : Equiv.Perm (Fin 3) := 1
  let B : Fin 3 → ℝ := gspMaxBid t v σ
  have ht : ∀ i, 0 < t i := by intro i; fin_cases i <;> norm_num [t]
  have hw : ∀ i, 0 < w i := by intro i; fin_cases i <;> norm_num [w]
  have hv_pos : ∀ i, 0 < v i := fun i ↦ by
    dsimp [v]
    rw [timeValueRatio_apply]
    exact div_pos (hw i) (ht i)
  have hσ : Antitone (v ∘ σ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [v, t, w, σ, timeValueRatio_apply]; norm_num
  have hsort : σ = Tuple.sortDesc B := (sortDesc_gspMaxBid σ ht hv_pos).symm
  have hgame : GameTheory.IsNashEquilibrium ((gspMechanism t).inducedGame v) B :=
    isNashEquilibrium_gspMechanism_gspMaxBid ht hv_pos hσ
  have hne : IsGSPNashEquilibrium t v B σ :=
    isGSPNashEquilibrium_gspMaxBid ht (fun i ↦ le_of_lt (hv_pos i)) hσ
  have hnot : ¬IsGSPPrintedLemma3Condition t v B σ := by
    intro hprint
    have h12 := ((isGSPPrintedLemma3Condition_iff.mp hprint) 1 2 (by decide) (by decide)).2
    have hprev1 : vcgPrevSlot (1 : Fin 3) = 0 := vcgPrevSlot_of_adj (by decide)
    have hprev2 : vcgPrevSlot (2 : Fin 3) = 1 := vcgPrevSlot_of_adj (by decide)
    have hfilter_lhs1 : ({i : Fin 3 | (1 : Fin 3) ≤ i} : Finset (Fin 3)) = {1, 2} := by decide
    have hfilter_lhs2 : ({i : Fin 3 | (2 : Fin 3) ≤ i} : Finset (Fin 3)) = {2} := by decide
    have hfilter_rhs :
        ({i : Fin 3 | vcgPrevSlot (1 : Fin 3) ≤ i ∧ i < vcgPrevSlot (2 : Fin 3)} :
          Finset (Fin 3)) = {0} := by
      rw [hprev1, hprev2]
      decide
    have hB1 : B (σ 1) = 5 := by
      dsimp [B]
      rw [gspMaxBid_apply_slot, hfilter_lhs1]
      have hne12 : (1 : Fin 3) ≠ 2 := by decide
      rw [sum_pair hne12, hprev1, hprev2]
      dsimp [σ, v, t, w]
      norm_num [timeValueRatio_apply]
    have hB2 : B (σ 2) = 2 := by
      dsimp [B]
      rw [gspMaxBid_apply_slot, hfilter_lhs2, sum_singleton, hprev2]
      dsimp [σ, v, t, w]
      norm_num [timeValueRatio_apply]
    have hrhs : v (σ (vcgPrevSlot 2)) *
        (∑ i : Fin 3 with vcgPrevSlot 1 ≤ i ∧ i < vcgPrevSlot 2, t (σ i)) = 2 := by
      rw [hfilter_rhs, sum_singleton, hprev2]
      dsimp [σ, v, t, w]
      norm_num [timeValueRatio_apply]
    linarith
  exact ⟨t, w, B, σ, ht, hw, hsort, hσ, hgame, hne, hnot⟩

/-- **Counterexample to the printed revenue formulas in Theorem 3 (`main.tex:227, 237`,
`README.md#formalization-notes`
Item 3a)**: for $N = 2$ participants with service times $t = (1, 1) > 0$, waiting-time values
$w = (2, 1) > 0$, ratios $v = w / t = (2, 1)$, and sorted queue order $\sigma = 1$, the extremal
GSP bid profile $B = \mathrm{gspMaxBid}(t, v, 1) = (4, 2)$ satisfies $\mathrm{Tuple.sortDesc}\, B
= 1$ and `GameTheory.IsNashEquilibrium ((gspMechanism t).inducedGame v) B`, achieving maximum
revenue `gspRevenue t B 1 = 2`, whereas `vcgPrintedRevenue t v 1 = 1 ≠ 2` (`main.tex:237`) and
`gspPrintedTheorem3Revenue t v 1 = 4 ≠ 2` (`main.tex:227`). -/
theorem exists_gspNashEquilibrium_gspRevenue_ne_printedTheorem3 :
    ∃ (t w B : Fin 2 → ℝ) (σ : Equiv.Perm (Fin 2)),
      (∀ i, 0 < t i) ∧ (∀ i, 0 < w i) ∧
        let v := timeValueRatio t w
        σ = Tuple.sortDesc B ∧
        Antitone (v ∘ σ) ∧
        GameTheory.IsNashEquilibrium ((gspMechanism t).inducedGame v) B ∧
        IsGSPNashEquilibrium t v B σ ∧
        (∀ B' : Fin 2 → ℝ, IsGSPNashEquilibrium t v B' σ →
          gspRevenue t B' σ ≤ gspRevenue t B σ) ∧
        gspRevenue t B σ = 2 ∧
        vcgPrintedRevenue t v σ = 1 ∧
        gspPrintedTheorem3Revenue t v σ = 4 ∧
        gspRevenue t B σ ≠ vcgPrintedRevenue t v σ ∧
        gspRevenue t B σ ≠ gspPrintedTheorem3Revenue t v σ := by
  let t : Fin 2 → ℝ := ![1, 1]
  let w : Fin 2 → ℝ := ![2, 1]
  let v : Fin 2 → ℝ := timeValueRatio t w
  let σ : Equiv.Perm (Fin 2) := 1
  let B : Fin 2 → ℝ := gspMaxBid t v σ
  have ht : ∀ i, 0 < t i := by intro i; fin_cases i <;> norm_num [t]
  have hw : ∀ i, 0 < w i := by intro i; fin_cases i <;> norm_num [w]
  have hv_pos : ∀ i, 0 < v i := fun i ↦ by
    dsimp [v]
    rw [timeValueRatio_apply]
    exact div_pos (hw i) (ht i)
  have hσ : Antitone (v ∘ σ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [v, t, w, σ, timeValueRatio_apply]
  have hsort : σ = Tuple.sortDesc B := (sortDesc_gspMaxBid σ ht hv_pos).symm
  have hgame : GameTheory.IsNashEquilibrium ((gspMechanism t).inducedGame v) B :=
    isNashEquilibrium_gspMechanism_gspMaxBid ht hv_pos hσ
  have hne : IsGSPNashEquilibrium t v B σ :=
    isGSPNashEquilibrium_gspMaxBid ht (fun i ↦ le_of_lt (hv_pos i)) hσ
  have hfilter0 : ({j : Fin 2 | (0 : Fin 2) < j} : Finset (Fin 2)) = {1} := by decide
  have hfilter1 : ({j : Fin 2 | (1 : Fin 2) < j} : Finset (Fin 2)) = ∅ := by decide
  have hfilter_le0 : ({j : Fin 2 | j ≤ (0 : Fin 2)} : Finset (Fin 2)) = {0} := by decide
  have hfilter_le1 : ({j : Fin 2 | j ≤ (1 : Fin 2)} : Finset (Fin 2)) = {0, 1} := by decide
  have hprev1 : vcgPrevSlot (1 : Fin 2) = 0 := vcgPrevSlot_of_adj (by decide)
  have hrev_max : gspRevenue t B σ = 2 := by
    dsimp [B]
    rw [gspRevenue_gspMaxBid, vcgMaxRevenue_def, Fin.sum_univ_two,
      hfilter0, hfilter1, sum_singleton, sum_empty, hprev1]
    dsimp [σ, v, t, w]
    norm_num [timeValueRatio_apply]
  have hrev_vcg_print : vcgPrintedRevenue t v σ = 1 := by
    rw [vcgPrintedRevenue_def, Fin.sum_univ_two, hfilter0, hfilter1, sum_singleton, sum_empty]
    dsimp [v, t, w, σ]
    norm_num [timeValueRatio_apply]
  have hrev_gsp_print : gspPrintedTheorem3Revenue t v σ = 4 := by
    rw [gspPrintedTheorem3Revenue_def, Fin.sum_univ_two, hfilter_le0, hfilter_le1,
      sum_singleton]
    have hne01 : (0 : Fin 2) ≠ 1 := by decide
    rw [sum_pair hne01]
    dsimp [v, t, w, σ]
    norm_num [timeValueRatio_apply]
  refine ⟨t, w, B, σ, ht, hw, hsort, hσ, hgame, hne, ?_, hrev_max, hrev_vcg_print,
    hrev_gsp_print, by linarith, by linarith⟩
  intro B' hB'
  have hle := gspRevenue_le_vcgMaxRevenue_of_isGSPNashEquilibrium ht hB'
  have hmax_eq : vcgMaxRevenue t v σ = gspRevenue t B σ := (gspRevenue_gspMaxBid t v σ).symm
  linarith

/-- **Counterexample to the literal "non-descending" wording in Theorem 3 (`main.tex:227`,
`README.md#formalization-notes` Item 3b)**: for $N = 3$ participants with service times
$t = (1, 1, 1) > 0$,
waiting-time values $w = (1, 2, 3) > 0$, ratios $v = w / t = (1, 2, 3)$, and $\sigma = 1$,
$v \circ \sigma$ is sorted in non-descending order (`Monotone (v ∘ σ)`), yet NO bid vector $B$
forms a GSP Nash equilibrium with queue order $\sigma$ (upward deviation of slot $2$ to slot $1$
forces $3 \le B_1$, while downward deviation of slot $0$ to slot $2$ forces $B_1 \le 2$). -/
theorem exists_monotone_no_gspNashEquilibrium :
    ∃ (t w : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)),
      (∀ i, 0 < t i) ∧ (∀ i, 0 < w i) ∧
        let v := timeValueRatio t w
        Monotone (v ∘ σ) ∧
        ∀ B : Fin 3 → ℝ, ¬IsGSPNashEquilibrium t v B σ := by
  let t : Fin 3 → ℝ := ![1, 1, 1]
  let w : Fin 3 → ℝ := ![1, 2, 3]
  let v : Fin 3 → ℝ := timeValueRatio t w
  let σ : Equiv.Perm (Fin 3) := 1
  have ht : ∀ i, 0 < t i := by intro i; fin_cases i <;> norm_num [t]
  have hw : ∀ i, 0 < w i := by intro i; fin_cases i <;> norm_num [w]
  have hmono : Monotone (v ∘ σ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [v, t, w, σ, timeValueRatio_apply]; norm_num
  refine ⟨t, w, σ, ht, hw, hmono, fun B hne ↦ ?_⟩
  obtain ⟨_, hleft, hright⟩ := (isGSPNashEquilibrium_iff_interval_sums ht).mp hne
  have hup := hleft 1 2 (by decide)
  have hdown := hright 0 2 (by decide)
  have hf12 : ({i : Fin 3 | (1 : Fin 3) ≤ i ∧ i < 2} : Finset (Fin 3)) = {1} := by decide
  have hf02 : ({i : Fin 3 | (0 : Fin 3) < i ∧ i ≤ 2} : Finset (Fin 3)) = {1, 2} := by decide
  have hne12 : (1 : Fin 3) ≠ 2 := by decide
  have hnext2 : gspNextBid B σ 2 = 0 := gspNextBid_of_last B σ (by decide)
  have hnext0 : gspNextBid B σ 0 = B (σ 1) := gspNextBid_of_adj B σ (by decide)
  rw [hf12, sum_singleton, hnext2, sub_zero] at hup
  rw [hf02, sum_pair hne12, hnext0, hnext2, sub_zero] at hdown
  dsimp [σ, v, t, w] at hup hdown
  norm_num [timeValueRatio_apply] at hup hdown
  linarith

end Papers.arxiv_2512_11185
