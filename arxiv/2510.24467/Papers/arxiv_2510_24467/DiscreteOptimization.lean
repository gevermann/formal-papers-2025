module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław M. S. Halkiewicz, "The
   Omniscient, yet Lazy, Investor", arXiv:2510.24467 (v1), https://arxiv.org/abs/2510.24467.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2510_24467.DiscreteGrid

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Optimization of Trading Frequency and Uniqueness

This module formalizes Section 5 (`\label{sec:optimization}`) and Appendix A.1 of
Stanisław M. S. Halkiewicz, *The Omniscient, yet Lazy, Investor* (`arXiv:2510.24467v1`):

1. **Existence of an optimal resolution on the finite feasible set**:
   when `c_0 < T` and `1 / 2 < W`, `feasibleFinset` is a nonempty finite initial segment
   `{0, ..., m_max}`, so `detProfit` attains a global maximum on it.
2. **Forward difference calculus and the marginal stopping rule**:
   the forward difference formula
   `Δ R_m = 2 ^ m * (2 * Φ_{m+1} - Φ_m - s̄) - Δ L_m`,
   the sharp repaired stopping theorem showing that whenever `Δ R_m` is antitone on
   `{0, ..., m_max - 1}` (in particular whenever `A_m = 2 ^ m * Φ_m` is discretely concave,
   `s̄ ≥ 0`, and `L_m` is discretely convex), `R_m` is unimodal on `{0, ..., m_max}` and the
   stopping index `min {m < m_max : Δ R_m ≤ 0}` (or `m_max` if `Δ R_m > 0` for all `m < m_max`)
   is the least global maximizer, together with monotone comparative statics of `stoppingIndex`
   in `s̄`, `c_0`, `W`, and increasing marginal laziness costs `Δ L_m`,
   and a concrete counterexample showing why monotonicity of `L_m` and `2 Φ_{m+1} - Φ_m` alone
   does not suffice without discrete convexity of `L_m` and concavity of `A_m`.
3. **Strict unimodality, uniqueness, and power-law laziness costs**:
   under discrete strict concavity of `A_m = 2 ^ m * Φ_m` and discrete convexity/monotonicity of
   `L_m` (`IsRegularProfitModel`), `Δ R_m` is strictly decreasing, `R_m` is strictly increasing
   up to `m^* = stoppingIndex R mMax` and strictly decreasing from `m^* + 1` onward, and `m^*`
   is the unique maximizer whenever `m^* = mMax` or `Δ R_{m^*} < 0`; this applies to power-law
   laziness costs `L_m = λ * 2 ^ (α * m)` (`λ ≥ 0`, `α ≥ 1`) and is instantiated on a
   non-degenerate feasible model.

## Main declarations

* `Papers.arxiv_2510_24467.fwdDiff`, `Papers.arxiv_2510_24467.secondFwdDiff`,
  `Papers.arxiv_2510_24467.detScaledPhi`.
* `Papers.arxiv_2510_24467.exists_max_detProfit_on_feasible`.
* `Papers.arxiv_2510_24467.fwdDiff_detProfit_eq`,
  `Papers.arxiv_2510_24467.secondFwdDiff_detProfit_eq`,
  `Papers.arxiv_2510_24467.stoppingIndex`,
  `Papers.arxiv_2510_24467.stoppingRule_isLeast_maximizer_of_antitone_fwdDiff`,
  `Papers.arxiv_2510_24467.stoppingIndex_anti_sBar`,
  `Papers.arxiv_2510_24467.stoppingIndex_anti_of_fwdDiff_le`,
  `Papers.arxiv_2510_24467.stoppingIndex_anti_c0`,
  `Papers.arxiv_2510_24467.stoppingIndex_anti_W`,
  `Papers.arxiv_2510_24467.counterexample_thm_stopping_raw`.
* `Papers.arxiv_2510_24467.IsRegularProfitModel`,
  `Papers.arxiv_2510_24467.strictAntiOn_fwdDiff_detProfit_of_isRegularProfitModel`,
  `Papers.arxiv_2510_24467.existsUnique_maximizer_detProfit_of_isRegularProfitModel`,
  `Papers.arxiv_2510_24467.powerLawLazinessCost`,
  `Papers.arxiv_2510_24467.powerLawLazinessCost_monotone`,
  `Papers.arxiv_2510_24467.secondFwdDiff_powerLawLazinessCost_nonneg`,
  `Papers.arxiv_2510_24467.fwdDiff_detProfit_powerLaw`,
  `Papers.arxiv_2510_24467.existsUnique_maximizer_detProfit_powerLaw`,
  `Papers.arxiv_2510_24467.exists_nondegenerate_isRegularProfitModel`.

## Source correspondence

* `for_arxiv.tex` (Section 5 `\label{sec:optimization}` and Appendix A `\label{app:proofs}`):
  * Proposition 5.1 (`\label{prop:existence-finite}`): `exists_max_detProfit_on_feasible`.
  * `\label{eq:DeltaR}`: `fwdDiff_detProfit_eq`.
  * Theorem 5.2 (`\label{thm:stopping}`, `\label{eq:threshold}`): `stoppingIndex`,
    `stoppingRule_isLeast_maximizer_of_antitone_fwdDiff`, `counterexample_thm_stopping_raw`
    (see `README.md#formalization-notes`).
  * Assumption 2 (`\label{ass:regularity}`): `IsRegularProfitModel`.
  * Proposition 5.3 (`\label{prop:unique}`):
    `strictAntiOn_fwdDiff_detProfit_of_isRegularProfitModel`,
    `existsUnique_maximizer_detProfit_of_isRegularProfitModel` (uniqueness uses the tie-breaking
    guard `mStar = mMax ∨ fwdDiff R mStar < 0`; see `README.md#formalization-notes`).
  * Corollary 5.4 (`\label{cor:power}`): `powerLawLazinessCost`,
    `powerLawLazinessCost_monotone`, `secondFwdDiff_powerLawLazinessCost_nonneg`,
    `fwdDiff_detProfit_powerLaw`, `existsUnique_maximizer_detProfit_powerLaw` (under strict
    discrete concavity of `A_m` and `mStar = mMax ∨ fwdDiff R mStar < 0`; see
    `README.md#formalization-notes`).
  * Section 5.4 comparative statics of `m^\star`: `stoppingIndex_anti_sBar`,
    `stoppingIndex_anti_of_fwdDiff_le`, `stoppingIndex_anti_c0`, `stoppingIndex_anti_W`.
-/

@[expose] public section

open Finset Real

namespace Papers.arxiv_2510_24467

/-! ### 1. Discrete Forward Differences and Existence on the Feasible Set -/

section DiscreteDifferences

/-- First forward difference `Δ f_m = f(m + 1) - f(m)` of a sequence `f : ℕ → ℝ`. -/
def fwdDiff (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  f (m + 1) - f m

/-- Definitional expansion of `fwdDiff`. -/
theorem fwdDiff_def (f : ℕ → ℝ) (m : ℕ) : fwdDiff f m = f (m + 1) - f m :=
  rfl

/-- Second forward difference `Δ² f_m = f(m + 2) - 2 f(m + 1) + f(m)` of `f : ℕ → ℝ`. -/
def secondFwdDiff (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  f (m + 2) - 2 * f (m + 1) + f m

/-- Definitional expansion of `secondFwdDiff`. -/
theorem secondFwdDiff_def (f : ℕ → ℝ) (m : ℕ) :
    secondFwdDiff f m = f (m + 2) - 2 * f (m + 1) + f m :=
  rfl

/-- Iterating `fwdDiff` twice equals `secondFwdDiff`. -/
theorem fwdDiff_fwdDiff_eq_secondFwdDiff (f : ℕ → ℝ) (m : ℕ) :
    fwdDiff (fwdDiff f) m = secondFwdDiff f m := by
  simp only [fwdDiff, secondFwdDiff]
  ring

/-- Scaled deterministic move `A_m = 2 ^ m * Φ(m; T, W, c_0)`. -/
noncomputable def detScaledPhi (T W c0 : ℝ) (m : ℕ) : ℝ :=
  (2 : ℝ) ^ m * detPhi T W c0 m

/-- Definitional expansion of `detScaledPhi`. -/
theorem detScaledPhi_def (T W c0 : ℝ) (m : ℕ) :
    detScaledPhi T W c0 m = (2 : ℝ) ^ m * detPhi T W c0 m :=
  rfl

/-- **Existence of a maximizer on the finite feasible set**: for `c_0 < T` and `1 / 2 < W`,
`detProfit T W c0 sBar L` attains a maximum at some `mStar ∈ feasibleFinset T W c0 hW`. -/
theorem exists_max_detProfit_on_feasible {T W c0 : ℝ} (hW : 1 / 2 < W) (hc0 : 0 < c0)
    (hc0T : c0 < T) (sBar : ℝ) (L : ℕ → ℝ) :
    ∃ mStar ∈ feasibleFinset T W c0 hW,
      ∀ m ∈ feasibleFinset T W c0 hW,
        detProfit T W c0 sBar L m ≤ detProfit T W c0 sBar L mStar :=
  Finset.exists_max_image (feasibleFinset T W c0 hW) (detProfit T W c0 sBar L)
    (feasibleFinset_nonempty hW hc0 hc0T)

/-- **Forward difference of deterministic profit**:
`Δ R_m = 2 ^ m * (2 * Φ_{m+1} - Φ_m - s̄) - Δ L_m`. -/
theorem fwdDiff_detProfit_eq (T W c0 sBar : ℝ) (L : ℕ → ℝ) (m : ℕ) :
    fwdDiff (detProfit T W c0 sBar L) m =
      (2 : ℝ) ^ m * (2 * detPhi T W c0 (m + 1) - detPhi T W c0 m - sBar) - fwdDiff L m := by
  simp only [fwdDiff, detProfit_def, pow_succ]
  ring

/-- Second forward difference of deterministic profit:
`Δ² R_m = Δ² A_m - 2 ^ m * s̄ - Δ² L_m` where `A_m = 2 ^ m * Φ_m`. -/
theorem secondFwdDiff_detProfit_eq (T W c0 sBar : ℝ) (L : ℕ → ℝ) (m : ℕ) :
    secondFwdDiff (detProfit T W c0 sBar L) m =
      secondFwdDiff (detScaledPhi T W c0) m - (2 : ℝ) ^ m * sBar - secondFwdDiff L m := by
  simp only [secondFwdDiff, detProfit_def, detScaledPhi_def, pow_succ]
  ring

private lemma antitoneOn_Iic_of_fwdDiff_nonpos {g : ℕ → ℝ} {N : ℕ}
    (hg : ∀ m < N, fwdDiff g m ≤ 0) :
    AntitoneOn g (Finset.Iic N) := by
  intro a _ b hb hab
  simp only [Finset.coe_Iic, Set.mem_Iic] at hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
      have had : a + d < N := by omega
      have hstep : g (a + d + 1) ≤ g (a + d) := sub_nonpos.mp (hg (a + d) had)
      exact hstep.trans (ih (by omega))

private lemma strictAntiOn_Iic_of_fwdDiff_neg {g : ℕ → ℝ} {N : ℕ}
    (hg : ∀ m < N, fwdDiff g m < 0) :
    StrictAntiOn g (Finset.Iic N) := by
  intro a _ b hb hab
  simp only [Finset.coe_Iic, Set.mem_Iic] at hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  clear hab
  induction k with
  | zero =>
      simpa [fwdDiff] using hg a (by omega)
  | succ k ih =>
      have hak : a + k + 1 < N := by omega
      have hstep : g (a + k + 1 + 1) < g (a + k + 1) := sub_neg.mp (hg (a + k + 1) hak)
      exact hstep.trans (ih (by omega))

/-- If `secondFwdDiff f m ≤ 0` for all `m < N`, then `fwdDiff f` is antitone on `Finset.Iic N`. -/
theorem antitoneOn_fwdDiff_of_secondFwdDiff_nonpos {f : ℕ → ℝ} {N : ℕ}
    (hf : ∀ m < N, secondFwdDiff f m ≤ 0) :
    AntitoneOn (fwdDiff f) (Finset.Iic N) :=
  antitoneOn_Iic_of_fwdDiff_nonpos fun m hm ↦ by
    rw [fwdDiff_fwdDiff_eq_secondFwdDiff]
    exact hf m hm

/-- If `secondFwdDiff f m < 0` for all `m < N`, then `fwdDiff f` is strictly antitone on
`Finset.Iic N`. -/
theorem strictAntiOn_fwdDiff_of_secondFwdDiff_neg {f : ℕ → ℝ} {N : ℕ}
    (hf : ∀ m < N, secondFwdDiff f m < 0) :
    StrictAntiOn (fwdDiff f) (Finset.Iic N) :=
  strictAntiOn_Iic_of_fwdDiff_neg fun m hm ↦ by
    rw [fwdDiff_fwdDiff_eq_secondFwdDiff]
    exact hf m hm

end DiscreteDifferences

/-! ### 2. Marginal Stopping Rule, Comparative Statics, and Raw-Statement Counterexample -/

section MarginalStoppingRule

/-- Marginal stopping index on `{0, ..., mMax}`: the smallest `m < mMax` with `Δ R_m ≤ 0`, or
`mMax` if `Δ R_m > 0` for every `m < mMax`. -/
noncomputable def stoppingIndex (R : ℕ → ℝ) (mMax : ℕ) : ℕ :=
  if h : ∃ m < mMax, fwdDiff R m ≤ 0 then Nat.find h else mMax

/-- `stoppingIndex R mMax` always lies in `{0, ..., mMax}`. -/
theorem stoppingIndex_le_mMax (R : ℕ → ℝ) (mMax : ℕ) : stoppingIndex R mMax ≤ mMax := by
  classical
  by_cases h : ∃ m < mMax, fwdDiff R m ≤ 0
  · simp only [stoppingIndex, h, ↓reduceDIte]
    exact (Nat.find_spec h).1.le
  · simp [stoppingIndex, h]

/-- Every index strictly below `stoppingIndex R mMax` has strictly positive forward difference
`0 < Δ R_m`. -/
theorem fwdDiff_pos_of_lt_stoppingIndex {R : ℕ → ℝ} {mMax m : ℕ}
    (hm : m < stoppingIndex R mMax) :
    0 < fwdDiff R m := by
  classical
  by_cases h : ∃ k < mMax, fwdDiff R k ≤ 0
  · simp only [stoppingIndex, h, ↓reduceDIte] at hm
    have hm_lt : m < mMax := hm.trans (Nat.find_spec h).1
    have hnot := Nat.find_min h hm
    push Not at hnot
    exact hnot hm_lt
  · simp only [stoppingIndex, h, ↓reduceDIte] at hm
    push Not at h
    exact h m hm

/-- If `stoppingIndex R mMax < mMax`, then `Δ R_{m^*} ≤ 0`. -/
theorem fwdDiff_stoppingIndex_nonpos {R : ℕ → ℝ} {mMax : ℕ}
    (hm : stoppingIndex R mMax < mMax) :
    fwdDiff R (stoppingIndex R mMax) ≤ 0 := by
  classical
  by_cases h : ∃ k < mMax, fwdDiff R k ≤ 0
  · simp only [stoppingIndex, h, ↓reduceDIte]
    exact (Nat.find_spec h).2
  · simp only [stoppingIndex, h, ↓reduceDIte] at hm
    exact (lt_irrefl mMax hm).elim

/-- Boundary case 1: if `0 < mMax` and `Δ R_0 ≤ 0`, then `stoppingIndex R mMax = 0`. -/
theorem stoppingIndex_eq_zero_of_fwdDiff_zero_nonpos {R : ℕ → ℝ} {mMax : ℕ}
    (hmMax : 0 < mMax) (h0 : fwdDiff R 0 ≤ 0) :
    stoppingIndex R mMax = 0 := by
  apply Nat.le_antisymm _ (Nat.zero_le _)
  classical
  have hex : ∃ m < mMax, fwdDiff R m ≤ 0 := ⟨0, hmMax, h0⟩
  simp only [stoppingIndex, hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨hmMax, h0⟩

/-- Boundary case 2: if `Δ R_m > 0` for all `m < mMax`, then `stoppingIndex R mMax = mMax`. -/
theorem stoppingIndex_eq_mMax_of_forall_pos {R : ℕ → ℝ} {mMax : ℕ}
    (hall : ∀ m < mMax, 0 < fwdDiff R m) :
    stoppingIndex R mMax = mMax := by
  classical
  have hnot : ¬ ∃ m < mMax, fwdDiff R m ≤ 0 := by
    push Not
    exact hall
  simp [stoppingIndex, hnot]

/-- **Sharp marginal stopping rule**: whenever `Δ R` is antitone on `{0, ..., mMax - 1}`
(e.g. when `A_m = 2 ^ m * Φ_m` is discretely concave, `s̄ ≥ 0`, and `L_m` is discretely convex),
`R` is unimodal on `{0, ..., mMax}` (strictly increasing up to `m^* = stoppingIndex R mMax` and
nonincreasing from `m^*` to `mMax`), and `m^*` is the least global maximizer of `R` on
`{0, ..., mMax}`. -/
theorem stoppingRule_isLeast_maximizer_of_antitone_fwdDiff {R : ℕ → ℝ} {mMax : ℕ}
    (hant : AntitoneOn (fwdDiff R) (Finset.Iio mMax)) :
    let mStar := stoppingIndex R mMax
    (∀ a b, a < b → b ≤ mStar → R a < R b) ∧
    (∀ a b, mStar ≤ a → a ≤ b → b ≤ mMax → R b ≤ R a) ∧
    (∀ m ≤ mMax, R m ≤ R mStar) ∧
    (∀ m ≤ mMax, R mStar ≤ R m → mStar ≤ m) := by
  dsimp only
  have hmStar_le : stoppingIndex R mMax ≤ mMax := stoppingIndex_le_mMax R mMax
  have hinc : ∀ a b, a < b → b ≤ stoppingIndex R mMax → R a < R b := by
    intro a b hab hb
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
    clear hab
    induction k with
    | zero =>
        have hpos : 0 < fwdDiff R a :=
          fwdDiff_pos_of_lt_stoppingIndex (mMax := mMax) (by omega)
        simpa [fwdDiff] using hpos
    | succ k ih =>
        have hpos : 0 < fwdDiff R (a + k + 1) :=
          fwdDiff_pos_of_lt_stoppingIndex (mMax := mMax) (by omega)
        have hstep : R (a + k + 1) < R (a + k + 1 + 1) := sub_pos.mp hpos
        exact (ih (by omega)).trans hstep
  have hdec : ∀ a b, stoppingIndex R mMax ≤ a → a ≤ b → b ≤ mMax → R b ≤ R a := by
    intro a b ha hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simp
    | succ d ih =>
        have had_lt : a + d < mMax := by omega
        have hmStar_lt : stoppingIndex R mMax < mMax :=
          lt_of_le_of_lt (ha.trans (Nat.le_add_right a d)) had_lt
        have hmStar_mem : stoppingIndex R mMax ∈ (Finset.Iio mMax : Set ℕ) := by
          simp [hmStar_lt]
        have had_mem : a + d ∈ (Finset.Iio mMax : Set ℕ) := by
          simp [had_lt]
        have hdiff_le : fwdDiff R (a + d) ≤ fwdDiff R (stoppingIndex R mMax) :=
          hant hmStar_mem had_mem (by omega)
        have hnonpos : fwdDiff R (a + d) ≤ 0 :=
          hdiff_le.trans (fwdDiff_stoppingIndex_nonpos hmStar_lt)
        have hstep : R (a + d + 1) ≤ R (a + d) := sub_nonpos.mp hnonpos
        exact hstep.trans (ih (by omega))
  refine ⟨hinc, hdec, ?_, ?_⟩
  · intro m hm
    rcases le_total m (stoppingIndex R mMax) with hle | hge
    · rcases hle.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (hinc m (stoppingIndex R mMax) hlt le_rfl).le
    · exact hdec (stoppingIndex R mMax) m le_rfl hge hm
  · intro m hm hge
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge hge (hinc m (stoppingIndex R mMax) hlt le_rfl)

/-- Monotone comparative statics in the spread `s̄`: higher per-trade execution cost `s̄₁ ≤ s̄₂`
weakly lowers the marginal stopping index `stoppingIndex`. -/
theorem stoppingIndex_anti_sBar (T W c0 : ℝ) (L : ℕ → ℝ) (mMax : ℕ) {s₁ s₂ : ℝ}
    (hs : s₁ ≤ s₂) :
    stoppingIndex (detProfit T W c0 s₂ L) mMax ≤ stoppingIndex (detProfit T W c0 s₁ L) mMax := by
  classical
  have hle : ∀ m : ℕ,
      fwdDiff (detProfit T W c0 s₂ L) m ≤ fwdDiff (detProfit T W c0 s₁ L) m := by
    intro m
    rw [fwdDiff_detProfit_eq, fwdDiff_detProfit_eq]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    nlinarith
  by_cases h₂ : ∃ m < mMax, fwdDiff (detProfit T W c0 s₂ L) m ≤ 0
  · by_cases h₁ : ∃ m < mMax, fwdDiff (detProfit T W c0 s₁ L) m ≤ 0
    · simp only [stoppingIndex, h₂, h₁, ↓reduceDIte]
      exact Nat.find_mono (fun m ⟨hm, hfm⟩ ↦ ⟨hm, (hle m).trans hfm⟩)
    · simp only [stoppingIndex, h₂, h₁, ↓reduceDIte]
      exact (Nat.find_spec h₂).1.le
  · have h₁ : ¬ ∃ m < mMax, fwdDiff (detProfit T W c0 s₁ L) m ≤ 0 := by
      rintro ⟨m, hm, hfm⟩
      exact h₂ ⟨m, hm, (hle m).trans hfm⟩
    simp [stoppingIndex, h₂, h₁]

/-- Monotone comparative statics in the laziness cost `L`: increasing marginal laziness costs
`Δ L₁ m ≤ Δ L₂ m` on `{0, ..., mMax - 1}` weakly lowers `stoppingIndex`. -/
theorem stoppingIndex_anti_of_fwdDiff_le (T W c0 sBar : ℝ) {L₁ L₂ : ℕ → ℝ} (mMax : ℕ)
    (hL : ∀ m < mMax, fwdDiff L₁ m ≤ fwdDiff L₂ m) :
    stoppingIndex (detProfit T W c0 sBar L₂) mMax ≤
      stoppingIndex (detProfit T W c0 sBar L₁) mMax := by
  classical
  have hle : ∀ m < mMax,
      fwdDiff (detProfit T W c0 sBar L₂) m ≤ fwdDiff (detProfit T W c0 sBar L₁) m := by
    intro m hm
    rw [fwdDiff_detProfit_eq, fwdDiff_detProfit_eq]
    linarith [hL m hm]
  by_cases h₂ : ∃ m < mMax, fwdDiff (detProfit T W c0 sBar L₂) m ≤ 0
  · by_cases h₁ : ∃ m < mMax, fwdDiff (detProfit T W c0 sBar L₁) m ≤ 0
    · simp only [stoppingIndex, h₂, h₁, ↓reduceDIte]
      exact Nat.find_mono (fun m ⟨hm, hfm⟩ ↦ ⟨hm, (hle m hm).trans hfm⟩)
    · simp only [stoppingIndex, h₂, h₁, ↓reduceDIte]
      exact (Nat.find_spec h₂).1.le
  · have h₁ : ¬ ∃ m < mMax, fwdDiff (detProfit T W c0 sBar L₁) m ≤ 0 := by
      rintro ⟨m, hm, hfm⟩
      exact h₂ ⟨m, hm, (hle m hm).trans hfm⟩
    simp [stoppingIndex, h₂, h₁]

private lemma stoppingIndex_le_of_fwdDiff_le {R₁ R₂ : ℕ → ℝ} {mMax : ℕ}
    (hle : ∀ m < mMax, fwdDiff R₂ m ≤ fwdDiff R₁ m) :
    stoppingIndex R₂ mMax ≤ stoppingIndex R₁ mMax := by
  classical
  by_cases h₂ : ∃ m < mMax, fwdDiff R₂ m ≤ 0
  · by_cases h₁ : ∃ m < mMax, fwdDiff R₁ m ≤ 0
    · simp only [stoppingIndex, h₂, h₁, ↓reduceDIte]
      exact Nat.find_mono (fun m ⟨hm, hfm⟩ ↦ ⟨hm, (hle m hm).trans hfm⟩)
    · simp only [stoppingIndex, h₂, h₁, ↓reduceDIte]
      exact (Nat.find_spec h₂).1.le
  · have h₁ : ¬ ∃ m < mMax, fwdDiff R₁ m ≤ 0 := by
      rintro ⟨m, hm, hfm⟩
      exact h₂ ⟨m, hm, (hle m hm).trans hfm⟩
    simp [stoppingIndex, h₂, h₁]

private lemma detPhi_sq_of_isFeasibleLevel {T W c0 : ℝ} (hT : 0 < T) (hW : 0 < W)
    (hc0 : 0 < c0) {m : ℕ} (hm : isFeasibleLevel T W c0 m) :
    detPhi T W c0 m ^ 2 = T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c0 ^ 2 := by
  rw [detPhi_def]
  exact Real.sq_sqrt ((isFeasibleLevel_iff_radicand_pos hT hW hc0 m).mp hm).le

private lemma detPhi_succ_le_half_detPhi {T W c0 : ℝ} (hT : 0 < T) (hW : 1 / 2 ≤ W)
    (hc0 : 0 < c0) {m : ℕ} (hm1 : isFeasibleLevel T W c0 (m + 1)) :
    detPhi T W c0 (m + 1) ≤ (1 / 2) * detPhi T W c0 m := by
  have hWpos : 0 < W := by linarith
  have hm : isFeasibleLevel T W c0 m := isFeasibleLevel_of_le hW hc0 (Nat.le_succ m) hm1
  have hsq1 : detPhi T W c0 (m + 1) ^ 2 = T ^ 2 / (4 : ℝ) ^ (m + 1) - W ^ (2 * (m + 1)) * c0 ^ 2 :=
    detPhi_sq_of_isFeasibleLevel hT hWpos hc0 hm1
  have hsq0 : detPhi T W c0 m ^ 2 = T ^ 2 / (4 : ℝ) ^ m - W ^ (2 * m) * c0 ^ 2 :=
    detPhi_sq_of_isFeasibleLevel hT hWpos hc0 hm
  have h4 : (4 : ℝ) ^ (m + 1) = (4 : ℝ) ^ m * 4 := pow_succ 4 m
  have hWpow : W ^ (2 * (m + 1)) = W ^ (2 * m) * W ^ 2 := by
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
  have hdiff : ((1 / 2) * detPhi T W c0 m) ^ 2 - detPhi T W c0 (m + 1) ^ 2 =
      (W ^ 2 - 1 / 4) * (W ^ (2 * m) * c0 ^ 2) := by
    rw [mul_pow, hsq0, hsq1, h4, hWpow]
    ring
  have hW2 : 0 ≤ W ^ 2 - 1 / 4 := by nlinarith
  have hnonneg : 0 ≤ ((1 / 2) * detPhi T W c0 m) ^ 2 - detPhi T W c0 (m + 1) ^ 2 := by
    rw [hdiff]
    exact mul_nonneg hW2 (by positivity)
  have hsq_le : detPhi T W c0 (m + 1) ^ 2 ≤ ((1 / 2) * detPhi T W c0 m) ^ 2 :=
    sub_nonneg.mp hnonneg
  have hrhs_nonneg : 0 ≤ (1 / 2) * detPhi T W c0 m := by
    rw [detPhi_def]
    positivity
  exact (abs_le_of_sq_le_sq' hsq_le hrhs_nonneg).2

private lemma two_mul_detPhi_succ_sub_detPhi_le_of_sq {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hab₁ : a₁ ≤ (1 / 2) * b₁) (hab₂ : a₂ ≤ (1 / 2) * b₂)
    (hb_sq : 0 ≤ b₁ ^ 2 - b₂ ^ 2) (hdiff_sq : b₁ ^ 2 - b₂ ^ 2 ≤ 4 * (a₁ ^ 2 - a₂ ^ 2)) :
    2 * a₂ - b₂ ≤ 2 * a₁ - b₁ := by
  have ha_id : 2 * (a₁ - a₂) * (a₁ + a₂) = 2 * (a₁ ^ 2 - a₂ ^ 2) := by ring
  have hb_id : (b₁ - b₂) * (b₁ + b₂) = b₁ ^ 2 - b₂ ^ 2 := by ring
  have ha_nonneg : 0 ≤ a₁ - a₂ :=
    nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (a₁ - a₂) * (a₁ + a₂)) (by linarith)
  have hsum_le : 2 * (a₁ + a₂) ≤ b₁ + b₂ := by linarith
  have hmul : (b₁ - b₂) * (b₁ + b₂) ≤ 2 * (a₁ - a₂) * (b₁ + b₂) := by
    calc (b₁ - b₂) * (b₁ + b₂)
        = b₁ ^ 2 - b₂ ^ 2 := hb_id
      _ ≤ 4 * (a₁ ^ 2 - a₂ ^ 2) := hdiff_sq
      _ = 2 * (a₁ - a₂) * (2 * (a₁ + a₂)) := by linarith
      _ ≤ 2 * (a₁ - a₂) * (b₁ + b₂) := mul_le_mul_of_nonneg_left hsum_le (by linarith)
  have hlin : b₁ - b₂ ≤ 2 * (a₁ - a₂) := le_of_mul_le_mul_right hmul (by linarith)
  linarith

private lemma isFeasibleLevel_of_W_le_c_le {T W₁ W₂ c₁ c₂ : ℝ}
    (hW₁ : 0 ≤ W₁) (hW : W₁ ≤ W₂) (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) {k : ℕ}
    (hk : isFeasibleLevel T W₂ c₂ k) :
    isFeasibleLevel T W₁ c₁ k := by
  rw [isFeasibleLevel_def] at hk ⊢
  have hpow : W₁ ^ k ≤ W₂ ^ k := pow_le_pow_left₀ hW₁ hW k
  have hmul : W₁ ^ k * c₁ ≤ W₂ ^ k * c₂ :=
    mul_le_mul hpow hc hc₁ (pow_nonneg (hW₁.trans hW) k)
  exact hmul.trans_lt hk

private lemma two_mul_detPhi_succ_sub_detPhi_anti {T W₁ W₂ c₁ c₂ : ℝ} (hT : 0 < T)
    (hW₁ : 1 / 2 ≤ W₁) (hW : W₁ ≤ W₂) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) {m : ℕ}
    (hm1 : isFeasibleLevel T W₂ c₂ (m + 1)) :
    2 * detPhi T W₂ c₂ (m + 1) - detPhi T W₂ c₂ m ≤
      2 * detPhi T W₁ c₁ (m + 1) - detPhi T W₁ c₁ m := by
  have hW₁pos : 0 < W₁ := by linarith
  have hW₂ : 1 / 2 ≤ W₂ := hW₁.trans hW
  have hW₂pos : 0 < W₂ := by linarith
  have hc₂ : 0 < c₂ := hc₁.trans_le hc
  have hm2_0 : isFeasibleLevel T W₂ c₂ m :=
    isFeasibleLevel_of_le hW₂ hc₂ (Nat.le_succ m) hm1
  have hm1_1 : isFeasibleLevel T W₁ c₁ (m + 1) :=
    isFeasibleLevel_of_W_le_c_le hW₁pos.le hW hc₁.le hc hm1
  have hm1_0 : isFeasibleLevel T W₁ c₁ m :=
    isFeasibleLevel_of_W_le_c_le hW₁pos.le hW hc₁.le hc hm2_0
  set a₁ := detPhi T W₁ c₁ (m + 1)
  set a₂ := detPhi T W₂ c₂ (m + 1)
  set b₁ := detPhi T W₁ c₁ m
  set b₂ := detPhi T W₂ c₂ m
  have ha₁ : 0 < a₁ := detPhi_pos_of_isFeasibleLevel hT hW₁pos hc₁ hm1_1
  have ha₂ : 0 < a₂ := detPhi_pos_of_isFeasibleLevel hT hW₂pos hc₂ hm1
  have hab₁ : a₁ ≤ (1 / 2) * b₁ := detPhi_succ_le_half_detPhi hT hW₁ hc₁ hm1_1
  have hab₂ : a₂ ≤ (1 / 2) * b₂ := detPhi_succ_le_half_detPhi hT hW₂ hc₂ hm1
  have ha₁_sq : a₁ ^ 2 = T ^ 2 / (4 : ℝ) ^ (m + 1) - W₁ ^ (2 * (m + 1)) * c₁ ^ 2 :=
    detPhi_sq_of_isFeasibleLevel hT hW₁pos hc₁ hm1_1
  have ha₂_sq : a₂ ^ 2 = T ^ 2 / (4 : ℝ) ^ (m + 1) - W₂ ^ (2 * (m + 1)) * c₂ ^ 2 :=
    detPhi_sq_of_isFeasibleLevel hT hW₂pos hc₂ hm1
  have hb₁_sq : b₁ ^ 2 = T ^ 2 / (4 : ℝ) ^ m - W₁ ^ (2 * m) * c₁ ^ 2 :=
    detPhi_sq_of_isFeasibleLevel hT hW₁pos hc₁ hm1_0
  have hb₂_sq : b₂ ^ 2 = T ^ 2 / (4 : ℝ) ^ m - W₂ ^ (2 * m) * c₂ ^ 2 :=
    detPhi_sq_of_isFeasibleLevel hT hW₂pos hc₂ hm2_0
  have hWpow_m : W₁ ^ (2 * m) ≤ W₂ ^ (2 * m) :=
    pow_le_pow_left₀ hW₁pos.le hW (2 * m)
  have hc_sq : c₁ ^ 2 ≤ c₂ ^ 2 := by nlinarith
  have hW_sq : W₁ ^ 2 ≤ W₂ ^ 2 := by nlinarith
  have h4W₁ : 1 ≤ 4 * W₁ ^ 2 := by nlinarith
  have hb_sq : 0 ≤ b₁ ^ 2 - b₂ ^ 2 := by
    have h1 : W₁ ^ (2 * m) * c₁ ^ 2 ≤ W₂ ^ (2 * m) * c₂ ^ 2 :=
      mul_le_mul hWpow_m hc_sq (sq_nonneg c₁) (pow_nonneg hW₂pos.le (2 * m))
    linarith
  have hW_succ : W₂ ^ (2 * (m + 1)) - W₁ ^ (2 * (m + 1)) =
      W₁ ^ 2 * (W₂ ^ (2 * m) - W₁ ^ (2 * m)) + (W₂ ^ 2 - W₁ ^ 2) * W₂ ^ (2 * m) := by
    have h1 : W₁ ^ (2 * (m + 1)) = W₁ ^ 2 * W₁ ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 + 2 * m by ring, pow_add]
    have h2 : W₂ ^ (2 * (m + 1)) = W₂ ^ 2 * W₂ ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 + 2 * m by ring, pow_add]
    rw [h1, h2]
    ring
  have hW_ineq : W₂ ^ (2 * m) - W₁ ^ (2 * m) ≤
      4 * (W₂ ^ (2 * (m + 1)) - W₁ ^ (2 * (m + 1))) := by
    rw [hW_succ]
    have hterm1 : W₂ ^ (2 * m) - W₁ ^ (2 * m) ≤
        4 * W₁ ^ 2 * (W₂ ^ (2 * m) - W₁ ^ (2 * m)) := by
      have hprod : 0 ≤ (4 * W₁ ^ 2 - 1) * (W₂ ^ (2 * m) - W₁ ^ (2 * m)) :=
        mul_nonneg (sub_nonneg.mpr h4W₁) (sub_nonneg.mpr hWpow_m)
      linarith
    have hterm2 : 0 ≤ (W₂ ^ 2 - W₁ ^ 2) * W₂ ^ (2 * m) :=
      mul_nonneg (sub_nonneg.mpr hW_sq) (pow_nonneg hW₂pos.le (2 * m))
    linarith
  have hdiff_sq : b₁ ^ 2 - b₂ ^ 2 ≤ 4 * (a₁ ^ 2 - a₂ ^ 2) := by
    have ha_id : a₁ ^ 2 - a₂ ^ 2 =
        (W₂ ^ (2 * (m + 1)) - W₁ ^ (2 * (m + 1))) * c₂ ^ 2 +
          W₁ ^ (2 * (m + 1)) * (c₂ ^ 2 - c₁ ^ 2) := by
      rw [ha₁_sq, ha₂_sq]
      ring
    have hb_id : b₁ ^ 2 - b₂ ^ 2 =
        (W₂ ^ (2 * m) - W₁ ^ (2 * m)) * c₂ ^ 2 + W₁ ^ (2 * m) * (c₂ ^ 2 - c₁ ^ 2) := by
      rw [hb₁_sq, hb₂_sq]
      ring
    have hc_term : W₁ ^ (2 * m) * (c₂ ^ 2 - c₁ ^ 2) ≤
        4 * W₁ ^ (2 * (m + 1)) * (c₂ ^ 2 - c₁ ^ 2) := by
      have hW1_succ : W₁ ^ (2 * (m + 1)) = W₁ ^ 2 * W₁ ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 + 2 * m by ring, pow_add]
      rw [hW1_succ]
      have hprod : 0 ≤ (4 * W₁ ^ 2 - 1) * (W₁ ^ (2 * m) * (c₂ ^ 2 - c₁ ^ 2)) :=
        mul_nonneg (sub_nonneg.mpr h4W₁)
          (mul_nonneg (pow_nonneg hW₁pos.le (2 * m)) (sub_nonneg.mpr hc_sq))
      linarith
    have hW_term : (W₂ ^ (2 * m) - W₁ ^ (2 * m)) * c₂ ^ 2 ≤
        4 * (W₂ ^ (2 * (m + 1)) - W₁ ^ (2 * (m + 1))) * c₂ ^ 2 := by
      have hprod : 0 ≤ (4 * (W₂ ^ (2 * (m + 1)) - W₁ ^ (2 * (m + 1))) -
          (W₂ ^ (2 * m) - W₁ ^ (2 * m))) * c₂ ^ 2 :=
        mul_nonneg (sub_nonneg.mpr hW_ineq) (sq_nonneg c₂)
      linarith
    rw [ha_id, hb_id]
    linarith
  exact two_mul_detPhi_succ_sub_detPhi_le_of_sq ha₁ ha₂ hab₁ hab₂ hb_sq hdiff_sq

/-- Monotone comparative statics in the initial microstructure amplitude `c_0`: for `1 / 2 ≤ W`
and `0 < c₁ ≤ c₂` feasible at `mMax`, higher `c_0` weakly lowers `stoppingIndex`. -/
theorem stoppingIndex_anti_c0 {T W : ℝ} (hT : 0 < T) (hW : 1 / 2 ≤ W)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) (sBar : ℝ) (L : ℕ → ℝ) {mMax : ℕ}
    (hmMax : isFeasibleLevel T W c₂ mMax) :
    stoppingIndex (detProfit T W c₂ sBar L) mMax ≤
      stoppingIndex (detProfit T W c₁ sBar L) mMax := by
  refine stoppingIndex_le_of_fwdDiff_le fun m hm ↦ ?_
  have hm1 : isFeasibleLevel T W c₂ (m + 1) :=
    isFeasibleLevel_of_le hW (hc₁.trans_le hc) (Nat.succ_le_of_lt hm) hmMax
  have hphi : 2 * detPhi T W c₂ (m + 1) - detPhi T W c₂ m ≤
      2 * detPhi T W c₁ (m + 1) - detPhi T W c₁ m :=
    two_mul_detPhi_succ_sub_detPhi_anti hT hW le_rfl hc₁ hc hm1
  rw [fwdDiff_detProfit_eq, fwdDiff_detProfit_eq]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  nlinarith

/-- Monotone comparative statics in the scaling parameter `W`: for `1 / 2 ≤ W₁ ≤ W₂` and
`0 < c_0` feasible at `(W₂, mMax)`, higher `W` weakly lowers `stoppingIndex`. -/
theorem stoppingIndex_anti_W {T : ℝ} (hT : 0 < T) {W₁ W₂ : ℝ} (hW₁ : 1 / 2 ≤ W₁)
    (hW : W₁ ≤ W₂) {c0 : ℝ} (hc0 : 0 < c0) (sBar : ℝ) (L : ℕ → ℝ) {mMax : ℕ}
    (hmMax : isFeasibleLevel T W₂ c0 mMax) :
    stoppingIndex (detProfit T W₂ c0 sBar L) mMax ≤
      stoppingIndex (detProfit T W₁ c0 sBar L) mMax := by
  refine stoppingIndex_le_of_fwdDiff_le fun m hm ↦ ?_
  have hm1 : isFeasibleLevel T W₂ c0 (m + 1) :=
    isFeasibleLevel_of_le (hW₁.trans hW) hc0 (Nat.succ_le_of_lt hm) hmMax
  have hphi : 2 * detPhi T W₂ c0 (m + 1) - detPhi T W₂ c0 m ≤
      2 * detPhi T W₁ c0 (m + 1) - detPhi T W₁ c0 m :=
    two_mul_detPhi_succ_sub_detPhi_anti hT hW₁ hW hc0 le_rfl hm1
  rw [fwdDiff_detProfit_eq, fwdDiff_detProfit_eq]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  nlinarith

private lemma detPhi_ten_quarter_one_zero :
    (9949 / 1000 : ℝ) < detPhi 10 (1 / 4) 1 0 ∧ detPhi 10 (1 / 4) 1 0 < 995 / 100 := by
  have hrad : (10 : ℝ) ^ 2 / (4 : ℝ) ^ 0 - (1 / 4 : ℝ) ^ (2 * 0) * 1 ^ 2 = 99 := by norm_num
  rw [detPhi_def, hrad]
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9949 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 995 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma detPhi_ten_quarter_one_one :
    (499 / 100 : ℝ) < detPhi 10 (1 / 4) 1 1 ∧ detPhi 10 (1 / 4) 1 1 < 4994 / 1000 := by
  have hrad :
      (10 : ℝ) ^ 2 / (4 : ℝ) ^ 1 - (1 / 4 : ℝ) ^ (2 * 1) * 1 ^ 2 = 399 / 16 := by
    norm_num
  rw [detPhi_def, hrad]
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 499 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4994 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma detPhi_ten_quarter_one_two :
    (2498 / 1000 : ℝ) < detPhi 10 (1 / 4) 1 2 ∧ detPhi 10 (1 / 4) 1 2 < 24995 / 10000 := by
  have hrad :
      (10 : ℝ) ^ 2 / (4 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ (2 * 2) * 1 ^ 2 = 1599 / 256 := by
    norm_num
  rw [detPhi_def, hrad]
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2498 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 24995 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Counterexample to the unamended statement of Theorem 5.2**:
with `(T, W, c_0, s̄) = (10, 1 / 4, 1, 0)` and the monotone laziness cost `L(0) = 0`,
`L(m) = 1 / 25` for `m ≥ 1`, `L` is monotone and `2 Φ_{m+1} - Φ_m` is strictly antitone on
`{0, 1}`, yet `Δ R_0 < 0 < Δ R_1` (`Δ R` is not antitone), `R_0 < R_2` (`R` is not unimodal),
and `stoppingIndex R 2 = 0` is strictly suboptimal. -/
theorem counterexample_thm_stopping_raw :
    let T : ℝ := 10
    let W : ℝ := 1 / 4
    let c0 : ℝ := 1
    let sBar : ℝ := 0
    let L : ℕ → ℝ := fun m ↦ if m = 0 then 0 else 1 / 25
    let R : ℕ → ℝ := detProfit T W c0 sBar L
    Monotone L ∧
    (2 * detPhi T W c0 2 - detPhi T W c0 1 < 2 * detPhi T W c0 1 - detPhi T W c0 0) ∧
    fwdDiff R 0 < 0 ∧
    0 < fwdDiff R 1 ∧
    stoppingIndex R 2 = 0 ∧
    R 0 < R 2 := by
  intro T W c0 sBar L R
  obtain ⟨h0_lo, h0_hi⟩ := detPhi_ten_quarter_one_zero
  obtain ⟨h1_lo, h1_hi⟩ := detPhi_ten_quarter_one_one
  obtain ⟨h2_lo, h2_hi⟩ := detPhi_ten_quarter_one_two
  have hL_mono : Monotone L := by
    intro a b hab
    simp only [L]
    split_ifs with ha hb
    · exact le_rfl
    · norm_num
    · omega
    · exact le_rfl
  have hdiff0 : fwdDiff R 0 < 0 := by
    rw [fwdDiff_detProfit_eq]
    have hL0 : fwdDiff L 0 = 1 / 25 := by simp [fwdDiff, L]
    rw [hL0]
    norm_num [T, W, c0, sBar] at h0_lo h1_hi ⊢
    linarith
  have hdiff1 : 0 < fwdDiff R 1 := by
    rw [fwdDiff_detProfit_eq]
    have hL1 : fwdDiff L 1 = 0 := by simp [fwdDiff, L]
    rw [hL1]
    norm_num [T, W, c0, sBar] at h1_hi h2_lo ⊢
    linarith
  have hg_anti : 2 * detPhi T W c0 2 - detPhi T W c0 1 <
      2 * detPhi T W c0 1 - detPhi T W c0 0 := by
    norm_num [T, W, c0] at h0_lo h1_lo h1_hi h2_hi ⊢
    linarith
  refine ⟨hL_mono, hg_anti, hdiff0, hdiff1,
    stoppingIndex_eq_zero_of_fwdDiff_zero_nonpos (by norm_num) hdiff0.le, ?_⟩
  have hR0 : R 0 < 995 / 100 := by
    simp only [R, detProfit_def, L, T, W, c0, sBar]
    norm_num at h0_hi ⊢
    linarith
  have hR2 : (995 / 100 : ℝ) < R 2 := by
    simp only [R, detProfit_def, L, T, W, c0, sBar]
    norm_num at h2_lo ⊢
    linarith
  exact hR0.trans hR2

end MarginalStoppingRule

/-! ### 3. Regularity, Strict Unimodality, Uniqueness, and Power-Law Laziness Costs -/

section StrictUnimodalityAndPowerLaw

/-- **Regularity assumption (`\label{ass:regularity}`)**: on `{0, ..., mMax}`, the scaled
exploitable move `A_m = 2 ^ m * Φ_m` is strictly discretely concave (`Δ² A_m < 0` whenever
`m + 2 ≤ mMax`), and the laziness cost `L_m` is discretely convex (`0 ≤ Δ² L_m`) and
nondecreasing (`0 ≤ Δ L_m`). -/
structure IsRegularProfitModel (T W c0 : ℝ) (L : ℕ → ℝ) (mMax : ℕ) : Prop where
  /-- Strict discrete concavity of `A_m = 2 ^ m * Φ_m` on `{0, ..., mMax}`. -/
  strictConcave_scaledPhi :
    ∀ m : ℕ, m + 2 ≤ mMax → secondFwdDiff (detScaledPhi T W c0) m < 0
  /-- Discrete convexity of `L_m` on `{0, ..., mMax}`. -/
  convex_laziness : ∀ m : ℕ, m + 2 ≤ mMax → 0 ≤ secondFwdDiff L m
  /-- Monotonicity of `L_m` on `{0, ..., mMax}`. -/
  monotone_laziness : ∀ m : ℕ, m + 1 ≤ mMax → 0 ≤ fwdDiff L m

/-- Under `IsRegularProfitModel` and `0 ≤ s̄`, the forward difference `Δ R_m` is strictly
decreasing on `{0, ..., mMax - 1}` (`Δ R_{m+1} - Δ R_m < 0` for `m + 2 ≤ mMax`). -/
theorem strictAntiOn_fwdDiff_detProfit_of_isRegularProfitModel {T W c0 sBar : ℝ}
    (hsBar : 0 ≤ sBar) {L : ℕ → ℝ} {mMax : ℕ}
    (hreg : IsRegularProfitModel T W c0 L mMax) :
    StrictAntiOn (fwdDiff (detProfit T W c0 sBar L)) (Finset.Iio mMax) := by
  rcases Nat.eq_zero_or_pos mMax with rfl | hmMax
  · intro x hx
    simp at hx
  · have hsub : (Finset.Iio mMax : Set ℕ) ⊆ (Finset.Iic (mMax - 1) : Set ℕ) := by
      intro m hm
      simp only [Finset.coe_Iio, Set.mem_Iio, Finset.coe_Iic, Set.mem_Iic] at hm ⊢
      omega
    refine (strictAntiOn_fwdDiff_of_secondFwdDiff_neg fun m hm ↦ ?_).mono hsub
    rw [secondFwdDiff_detProfit_eq]
    have hA := hreg.strictConcave_scaledPhi m (by omega)
    have hL := hreg.convex_laziness m (by omega)
    have hs : 0 ≤ (2 : ℝ) ^ m * sBar := by positivity
    linarith

/-- **Strict unimodality and uniqueness of the optimal trading resolution**: under
`IsRegularProfitModel` and `0 ≤ s̄`, `detProfit T W c0 sBar L` is strictly increasing up to
`m^* = stoppingIndex R mMax`, strictly decreasing from `m^* + 1` to `mMax`, `m^*` is the least
global maximizer on `{0, ..., mMax}`, and whenever `m^* = mMax` or `Δ R_{m^*} < 0`, `m^*` is
the **unique** global maximizer on `{0, ..., mMax}`. -/
theorem existsUnique_maximizer_detProfit_of_isRegularProfitModel {T W c0 sBar : ℝ}
    (hsBar : 0 ≤ sBar) {L : ℕ → ℝ} {mMax : ℕ}
    (hreg : IsRegularProfitModel T W c0 L mMax) :
    let R := detProfit T W c0 sBar L
    let mStar := stoppingIndex R mMax
    (∀ a b, a < b → b ≤ mStar → R a < R b) ∧
    (∀ a b, mStar + 1 ≤ a → a < b → b ≤ mMax → R b < R a) ∧
    (∀ m ≤ mMax, R m ≤ R mStar) ∧
    ((mStar = mMax ∨ fwdDiff R mStar < 0) →
      ∃! m ∈ Finset.Iic mMax, ∀ k ∈ Finset.Iic mMax, R k ≤ R m) := by
  dsimp only
  have hsanti : StrictAntiOn (fwdDiff (detProfit T W c0 sBar L)) (Finset.Iio mMax) :=
    strictAntiOn_fwdDiff_detProfit_of_isRegularProfitModel hsBar hreg
  have hstop := stoppingRule_isLeast_maximizer_of_antitone_fwdDiff hsanti.antitoneOn
  have hmStar_le : stoppingIndex (detProfit T W c0 sBar L) mMax ≤ mMax :=
    stoppingIndex_le_mMax (detProfit T W c0 sBar L) mMax
  have hsdec_succ : ∀ a b, stoppingIndex (detProfit T W c0 sBar L) mMax + 1 ≤ a →
      a < b → b ≤ mMax → detProfit T W c0 sBar L b < detProfit T W c0 sBar L a := by
    intro a b ha hab hb
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
    clear hab
    induction k with
    | zero =>
        have ha_lt : a < mMax := by omega
        have hmStar_lt : stoppingIndex (detProfit T W c0 sBar L) mMax < mMax := by omega
        have hnonpos : fwdDiff (detProfit T W c0 sBar L)
            (stoppingIndex (detProfit T W c0 sBar L) mMax) ≤ 0 :=
          fwdDiff_stoppingIndex_nonpos hmStar_lt
        have hlt_diff : fwdDiff (detProfit T W c0 sBar L) a < 0 :=
          (hsanti (by simp [hmStar_lt]) (by simp [ha_lt]) (by omega)).trans_le hnonpos
        exact sub_neg.mp hlt_diff
    | succ k ih =>
        have hak_lt : a + k + 1 < mMax := by omega
        have hmStar_lt : stoppingIndex (detProfit T W c0 sBar L) mMax < mMax := by omega
        have hnonpos : fwdDiff (detProfit T W c0 sBar L)
            (stoppingIndex (detProfit T W c0 sBar L) mMax) ≤ 0 :=
          fwdDiff_stoppingIndex_nonpos hmStar_lt
        have hlt_diff : fwdDiff (detProfit T W c0 sBar L) (a + k + 1) < 0 :=
          (hsanti (by simp [hmStar_lt]) (by simp [hak_lt]) (by omega)).trans_le hnonpos
        exact (sub_neg.mp hlt_diff).trans (ih (by omega))
  refine ⟨hstop.1, hsdec_succ, hstop.2.2.1, fun hstrict ↦ ?_⟩
  refine ⟨stoppingIndex (detProfit T W c0 sBar L) mMax,
    ⟨Finset.mem_Iic.mpr hmStar_le, fun k hk ↦ hstop.2.2.1 k (Finset.mem_Iic.mp hk)⟩, ?_⟩
  intro m ⟨hm_mem, hm_max⟩
  have hm_le : m ≤ mMax := Finset.mem_Iic.mp hm_mem
  have hmStar_le_m : stoppingIndex (detProfit T W c0 sBar L) mMax ≤ m :=
    hstop.2.2.2 m hm_le (hm_max (stoppingIndex (detProfit T W c0 sBar L) mMax)
      (Finset.mem_Iic.mpr hmStar_le))
  rcases hmStar_le_m.eq_or_lt with rfl | hlt
  · rfl
  · exfalso
    rcases hstrict with heq_max | hneg_star
    · omega
    · have hstep1 : detProfit T W c0 sBar L (stoppingIndex (detProfit T W c0 sBar L) mMax + 1) <
          detProfit T W c0 sBar L (stoppingIndex (detProfit T W c0 sBar L) mMax) :=
        sub_neg.mp hneg_star
      have hge_step : detProfit T W c0 sBar L m ≤
          detProfit T W c0 sBar L (stoppingIndex (detProfit T W c0 sBar L) mMax + 1) := by
        rcases (Nat.succ_le_of_lt hlt).eq_or_lt with rfl | hgt1
        · exact le_rfl
        · exact (hsdec_succ (stoppingIndex (detProfit T W c0 sBar L) mMax + 1) m
            le_rfl hgt1 hm_le).le
      exact not_lt_of_ge (hm_max (stoppingIndex (detProfit T W c0 sBar L) mMax)
        (Finset.mem_Iic.mpr hmStar_le)) (hge_step.trans_lt hstep1)

/-- Power-law laziness cost `L_m = λ * 2 ^ (α * m)` at dyadic resolution `m`. -/
noncomputable def powerLawLazinessCost (lam alpha : ℝ) (m : ℕ) : ℝ :=
  lam * (2 : ℝ) ^ (alpha * (m : ℝ))

/-- Definitional expansion of `powerLawLazinessCost`. -/
theorem powerLawLazinessCost_def (lam alpha : ℝ) (m : ℕ) :
    powerLawLazinessCost lam alpha m = lam * (2 : ℝ) ^ (alpha * (m : ℝ)) :=
  rfl

private lemma two_rpow_alpha_ge_two {alpha : ℝ} (halpha : 1 ≤ alpha) :
    (2 : ℝ) ≤ (2 : ℝ) ^ alpha := by
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) halpha

private lemma powerLawLazinessCost_step (lam alpha : ℝ) (m : ℕ) :
    powerLawLazinessCost lam alpha (m + 1) =
      powerLawLazinessCost lam alpha m * (2 : ℝ) ^ alpha := by
  simp only [powerLawLazinessCost_def, Nat.cast_add, Nat.cast_one]
  have harg : alpha * ((m : ℝ) + 1) = alpha * (m : ℝ) + alpha := by ring
  rw [harg, Real.rpow_add two_pos]
  ring

/-- For `0 ≤ λ` and `1 ≤ α`, `powerLawLazinessCost lam alpha` is monotone (`0 ≤ Δ L_m`). -/
theorem powerLawLazinessCost_monotone {lam alpha : ℝ} (hlam : 0 ≤ lam) (halpha : 1 ≤ alpha) :
    Monotone (powerLawLazinessCost lam alpha) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rw [powerLawLazinessCost_step]
  have hbase : (1 : ℝ) ≤ (2 : ℝ) ^ alpha := by linarith [two_rpow_alpha_ge_two halpha]
  have hnonneg : 0 ≤ powerLawLazinessCost lam alpha m := by
    simp only [powerLawLazinessCost_def]
    positivity
  nlinarith

/-- For `0 ≤ λ` and `1 ≤ α`, `powerLawLazinessCost lam alpha` is discretely convex
(`0 ≤ Δ² L_m`). -/
theorem secondFwdDiff_powerLawLazinessCost_nonneg {lam alpha : ℝ} (hlam : 0 ≤ lam)
    (_halpha : 1 ≤ alpha) (m : ℕ) :
    0 ≤ secondFwdDiff (powerLawLazinessCost lam alpha) m := by
  rw [secondFwdDiff_def, show m + 2 = (m + 1) + 1 by ring,
    powerLawLazinessCost_step, powerLawLazinessCost_step]
  have hfac :
      powerLawLazinessCost lam alpha m * (2 : ℝ) ^ alpha * (2 : ℝ) ^ alpha -
        2 * (powerLawLazinessCost lam alpha m * (2 : ℝ) ^ alpha) +
        powerLawLazinessCost lam alpha m =
      powerLawLazinessCost lam alpha m * ((2 : ℝ) ^ alpha - 1) ^ 2 := by ring
  rw [hfac]
  have hnonneg : 0 ≤ powerLawLazinessCost lam alpha m := by
    simp only [powerLawLazinessCost_def]
    positivity
  exact mul_nonneg hnonneg (sq_nonneg _)

/-- Forward difference of deterministic profit under a power-law laziness cost
`L_m = λ * 2 ^ (α * m)`. -/
theorem fwdDiff_detProfit_powerLaw (T W c0 sBar lam alpha : ℝ) (m : ℕ) :
    fwdDiff (detProfit T W c0 sBar (powerLawLazinessCost lam alpha)) m =
      (2 : ℝ) ^ m * (2 * detPhi T W c0 (m + 1) - detPhi T W c0 m - sBar) -
        lam * ((2 : ℝ) ^ (alpha * ((m + 1 : ℕ) : ℝ)) - (2 : ℝ) ^ (alpha * (m : ℝ))) := by
  rw [fwdDiff_detProfit_eq, fwdDiff_def, powerLawLazinessCost_def, powerLawLazinessCost_def]
  ring

/-- **Power-law laziness cost uniqueness**: for `0 ≤ λ`, `1 ≤ α`, and `0 ≤ s̄`, if
`A_m = 2 ^ m * Φ_m` is strictly discretely concave on `{0, ..., mMax}` and
`m^* = mMax ∨ Δ R_{m^*} < 0`, then `detProfit T W c0 sBar (powerLawLazinessCost lam alpha)` has
a unique global maximizer on `{0, ..., mMax}`. -/
theorem existsUnique_maximizer_detProfit_powerLaw {T W c0 sBar lam alpha : ℝ}
    (hsBar : 0 ≤ sBar) (hlam : 0 ≤ lam) (halpha : 1 ≤ alpha) {mMax : ℕ}
    (hA : ∀ m : ℕ, m + 2 ≤ mMax → secondFwdDiff (detScaledPhi T W c0) m < 0)
    (hstrict : stoppingIndex (detProfit T W c0 sBar (powerLawLazinessCost lam alpha)) mMax = mMax ∨
      fwdDiff (detProfit T W c0 sBar (powerLawLazinessCost lam alpha))
        (stoppingIndex (detProfit T W c0 sBar (powerLawLazinessCost lam alpha)) mMax) < 0) :
    ∃! m ∈ Finset.Iic mMax, ∀ k ∈ Finset.Iic mMax,
      detProfit T W c0 sBar (powerLawLazinessCost lam alpha) k ≤
        detProfit T W c0 sBar (powerLawLazinessCost lam alpha) m := by
  have hreg : IsRegularProfitModel T W c0 (powerLawLazinessCost lam alpha) mMax :=
    { strictConcave_scaledPhi := hA
      convex_laziness := fun m _ ↦ secondFwdDiff_powerLawLazinessCost_nonneg hlam halpha m
      monotone_laziness := fun m _ ↦
        sub_nonneg.mpr (powerLawLazinessCost_monotone hlam halpha (Nat.le_succ m)) }
  exact (existsUnique_maximizer_detProfit_of_isRegularProfitModel hsBar hreg).2.2.2 hstrict

/-- Intended-domain non-vacuity witness: for `(T, W, c_0, s̄) = (1, 1, 1 / 5, 1 / 100)`
and power-law laziness cost `L_m = (1 / 1000) * 2 ^ ((7 / 5) * m)`, the feasible set is
`{0, 1, 2}` (`mMax = 2`), `IsRegularProfitModel` holds, and `detProfit` has a unique
maximizer on `{0, 1, 2}`. -/
theorem exists_nondegenerate_isRegularProfitModel :
    ∃ (T W c0 sBar : ℝ) (L : ℕ → ℝ) (mMax : ℕ),
      0 < T ∧ 1 / 2 < W ∧ 0 < c0 ∧ c0 < T ∧ 0 ≤ sBar ∧ 0 < mMax ∧
      IsRegularProfitModel T W c0 L mMax ∧
      ∃! m ∈ Finset.Iic mMax, ∀ k ∈ Finset.Iic mMax,
        detProfit T W c0 sBar L k ≤ detProfit T W c0 sBar L m := by
  let T : ℝ := 1
  let W : ℝ := 1
  let c0 : ℝ := 1 / 5
  let sBar : ℝ := 1 / 100
  let L : ℕ → ℝ := powerLawLazinessCost (1 / 1000) (7 / 5)
  have hA0 : secondFwdDiff (detScaledPhi T W c0) 0 < 0 := by
    have h0 : detScaledPhi T W c0 0 = √(24 / 25) := by
      simp only [detScaledPhi_def, detPhi_def, T, W, c0]
      norm_num
    have h1 : detScaledPhi T W c0 1 = 2 * √(21 / 100) := by
      simp only [detScaledPhi_def, detPhi_def, T, W, c0]
      norm_num
    have h2 : detScaledPhi T W c0 2 = 4 * √(9 / 400) := by
      simp only [detScaledPhi_def, detPhi_def, T, W, c0]
      norm_num
    have h0_hi : √(24 / 25) < (98 / 100 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 98 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h1_lo : (45 / 100 : ℝ) < √(21 / 100) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 45 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2_hi : √(9 / 400) < (16 / 100 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [secondFwdDiff_def, h0, h1, h2]
    linarith
  have hreg : IsRegularProfitModel T W c0 L 2 :=
    { strictConcave_scaledPhi := fun m hm ↦ by
        have hm0 : m = 0 := by omega
        subst hm0
        exact hA0
      convex_laziness := fun m _ ↦
        secondFwdDiff_powerLawLazinessCost_nonneg (by norm_num) (by norm_num) m
      monotone_laziness := fun m _ ↦
        sub_nonneg.mpr (powerLawLazinessCost_monotone (by norm_num) (by norm_num) (Nat.le_succ m)) }
  have hdiff0 : fwdDiff (detProfit T W c0 sBar L) 0 < 0 := by
    rw [fwdDiff_detProfit_eq]
    have h0 : detPhi T W c0 0 = √(24 / 25) := by simp [detPhi_def, T, W, c0]; norm_num
    have h1 : detPhi T W c0 1 = √(21 / 100) := by simp [detPhi_def, T, W, c0]; norm_num
    have h0_lo : (97 / 100 : ℝ) < √(24 / 25) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 97 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h1_hi : √(21 / 100) < (46 / 100 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 46 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hL0 : 0 ≤ fwdDiff L 0 :=
      sub_nonneg.mpr (powerLawLazinessCost_monotone (by norm_num) (by norm_num) (Nat.le_succ 0))
    rw [h0, h1]
    simp only [sBar] at hL0 ⊢
    linarith
  have hstop0 : stoppingIndex (detProfit T W c0 sBar L) 2 = 0 :=
    stoppingIndex_eq_zero_of_fwdDiff_zero_nonpos (by norm_num) hdiff0.le
  refine ⟨T, W, c0, sBar, L, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hreg,
    (existsUnique_maximizer_detProfit_of_isRegularProfitModel (by norm_num) hreg).2.2.2
      (Or.inr (by rwa [hstop0]))⟩

end StrictUnimodalityAndPowerLaw

end Papers.arxiv_2510_24467
