module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Joaquim Fernandes, "Equivalence of
   Halting Problem to Convergence of Power Series", arXiv:2509.16270 (v1),
   https://arxiv.org/abs/2509.16270. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16270.SeriesCodes

import PaperLib.Computability.Primrec.Arithmetic

/-!
# Section 3: From Halting to Power Series Convergence

This module formalizes Section 3 of Antonio Joaquim Fernandes, *Equivalence of Halting Problem to
Convergence of Power Series* (`arXiv:2509.16270v1`):

- **Section 3.1 (Encoding Program Execution)**:
  - Step-bounded halting indicator `haltedByStep P x n` and the $\{0, 1\}$-valued execution
    tracking function `executionTracker P x n` ($f(n)$ in equation (192)).
  - Monotonicity, primitive recursiveness, $f(0) = 0$, and the halting/divergence equivalences
    (line 199): $P(x)\downarrow \iff \exists n_0, \forall n \ge n_0, f(n) = 1$
    (`programHalts_iff_exists_forall_ge_executionTracker_eq_one`) and
    $P(x)\uparrow \iff \forall n, f(n) = 0$
    (`programDiverges_iff_forall_executionTracker_eq_zero`), together with the exact first halting
    step `firstHaltingStep`.
- **Section 3.2 (Power Series Construction, Theorem 3, Corollaries 1 & 2)**:
  - Factorial coefficients $a_n \in \{0, n!\}$ (`haltingSeriesCoeffNat`, `haltingSeriesCoeff`),
    their uniform primitive recursiveness (`primrec_haltingSeriesCoeffNat_uncurry`), uniform
    computable real/complex series code reductions (`exists_haltingSeriesRealCode`,
    `exists_haltingSeriesComplexCode`), and the power series $S(z) = \sum_{n=0}^{\infty} a_n z^n$
    (`haltingPowerSeries`).
  - **Theorem 3** (`theorem3_nonhalting_sum_eq_zero_and_converges_everywhere`,
    `theorem3_halting_ratio_identity`, `theorem3_halting_ratio_tendsto_atTop`,
    `theorem3_halting_converges_iff_eq_zero`, `theorem3_halting_power_series_dichotomy`):
    (1) If $P(x)\uparrow$, then $S(z) = 0$ and the series converges for all $z \in \mathbb{C}$
        (radius $R = \infty$).
    (2) If $P(x)\downarrow$, then the ratio $|a_{n+1} z^{n+1} / (a_n z^n)| = (n + 1)|z| \to \infty$
        for all $z \neq 0$ and $n \ge n_0$, so $S(z)$ converges only at $z = 0$ (where $S(0) = 0$)
        and diverges for all $z \neq 0$ (radius $R = 0$).
  - **Corollary 1** (`corollary1_converges_some_nonzero_iff_programDiverges`,
    `corollary1_not_converges_some_nonzero_iff_programHalts`,
    `corollary1_manyOneEquiv_programDiverges`, `corollary1_decidability_equivalence`): equivalence
    between determining whether $S(z)$ converges for some $z \neq 0$ and solving the Halting Problem
    for $P$ and $x$, together with the computable reduction.
  - **Corollary 2** (`corollary2_undecidable_converges_some_nonzero`): undecidability of
    determining whether $S(z)$ converges for some $z \neq 0$.
-/

public section

open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2509_16270

open Computability Weihrauch Filter PaperLib.Computability

private lemma powerSeriesPartialSum_def (a : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    powerSeriesPartialSum a N z = ∑ n ∈ Finset.range (N + 1), a n * z ^ n := by
  induction N with
  | zero => simp [powerSeriesPartialSum_zero_index]
  | succ k ih => rw [powerSeriesPartialSum_succ, ih, ← Finset.sum_range_succ]

/-! ### Section 3.1: Encoding Program Execution -/

/-- Step-bounded halting test: `haltedByStep P x n = true` iff program `P` on input `x` halts
within `n` steps under `Nat.Partrec.Code.evaln`. -/
def haltedByStep (P : Nat.Partrec.Code) (x n : ℕ) : Bool :=
  (Nat.Partrec.Code.evaln n P x).isSome

/-- `haltedByStep P x n = true` iff there exists an output `y` in `Nat.Partrec.Code.evaln n P x`. -/
theorem haltedByStep_eq_true_iff {P : Nat.Partrec.Code} {x n : ℕ} :
    haltedByStep P x n = true ↔ ∃ y : ℕ, y ∈ Nat.Partrec.Code.evaln n P x := by
  simp [haltedByStep, Option.isSome_iff_exists]

/-- At step `n = 0`, `haltedByStep P x 0 = false`. -/
@[simp, grind =]
theorem haltedByStep_zero (P : Nat.Partrec.Code) (x : ℕ) :
    haltedByStep P x 0 = false := by
  rw [Bool.eq_false_iff, Ne, haltedByStep_eq_true_iff]
  rintro ⟨y, hy⟩
  exact Nat.not_lt_zero x (Nat.Partrec.Code.evaln_bound hy)

/-- Monotonicity of `haltedByStep` in the step bound `n`. -/
theorem haltedByStep_mono {P : Nat.Partrec.Code} {x m n : ℕ} (hmn : m ≤ n)
    (hm : haltedByStep P x m = true) : haltedByStep P x n = true := by
  obtain ⟨y, hy⟩ := haltedByStep_eq_true_iff.mp hm
  exact haltedByStep_eq_true_iff.mpr ⟨y, Nat.Partrec.Code.evaln_mono hmn hy⟩

/-- The joint predicate `haltedByStep P x n` is primitive recursive. -/
theorem primrec_haltedByStep :
    Primrec (fun p : (Nat.Partrec.Code × ℕ) × ℕ ↦ haltedByStep p.1.1 p.1.2 p.2) := by
  have hevaln : Primrec (fun p : (Nat.Partrec.Code × ℕ) × ℕ ↦
      Nat.Partrec.Code.evaln p.2 p.1.1 p.1.2) :=
    Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.snd.pair (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst))
  exact Primrec.option_isSome.comp hevaln

/-- **Section 3.1, Equation (192)**: the execution-tracking function $f : \mathbb{N} \to \{0, 1\}$
defined by $f(n) = 1$ if $P(x)$ has halted by step $n$, and $0$ otherwise. -/
def executionTracker (P : Nat.Partrec.Code) (x n : ℕ) : ℕ :=
  if haltedByStep P x n then 1 else 0

/-- At step `n = 0`, `executionTracker P x 0 = 0`. -/
@[simp, grind =]
theorem executionTracker_zero (P : Nat.Partrec.Code) (x : ℕ) :
    executionTracker P x 0 = 0 := by
  simp [executionTracker]

/-- `executionTracker P x n` takes values in `{0, 1}`. -/
theorem executionTracker_eq_zero_or_one (P : Nat.Partrec.Code) (x n : ℕ) :
    executionTracker P x n = 0 ∨ executionTracker P x n = 1 := by
  dsimp [executionTracker]
  split_ifs with h
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `executionTracker P x n = 1` iff `haltedByStep P x n = true`. -/
@[simp, grind =]
theorem executionTracker_eq_one_iff {P : Nat.Partrec.Code} {x n : ℕ} :
    executionTracker P x n = 1 ↔ haltedByStep P x n = true := by
  dsimp [executionTracker]
  split_ifs with h <;> simp [h]

/-- `executionTracker P x n = 0` iff `haltedByStep P x n = false`. -/
@[simp, grind =]
theorem executionTracker_eq_zero_iff {P : Nat.Partrec.Code} {x n : ℕ} :
    executionTracker P x n = 0 ↔ haltedByStep P x n = false := by
  dsimp [executionTracker]
  split_ifs with h <;> simp [h]

/-- `executionTracker P x` is monotone in `n`. -/
theorem monotone_executionTracker (P : Nat.Partrec.Code) (x : ℕ) :
    Monotone (executionTracker P x) := by
  intro m n hmn
  rcases executionTracker_eq_zero_or_one P x m with hm0 | hm1
  · rw [hm0]
    exact Nat.zero_le _
  · rw [hm1]
    have htrue := haltedByStep_mono hmn (executionTracker_eq_one_iff.mp hm1)
    rw [executionTracker_eq_one_iff.mpr htrue]

/-- `executionTracker` is jointly primitive recursive in `(P, x, n)`. -/
theorem primrec_executionTracker :
    Primrec (fun p : (Nat.Partrec.Code × ℕ) × ℕ ↦ executionTracker p.1.1 p.1.2 p.2) := by
  have hcond : PrimrecPred (fun p : (Nat.Partrec.Code × ℕ) × ℕ ↦
      haltedByStep p.1.1 p.1.2 p.2 = true) :=
    PrimrecRel.comp Primrec.eq primrec_haltedByStep (Primrec.const true)
  exact Primrec.ite hcond (Primrec.const 1) (Primrec.const 0)

/-- For fixed `P` and `x`, `executionTracker P x : ℕ → ℕ` is primitive recursive. -/
theorem primrec_executionTracker_apply (P : Nat.Partrec.Code) (x : ℕ) :
    Primrec (executionTracker P x) :=
  primrec_executionTracker.comp ((Primrec.const (P, x)).pair Primrec.id)

/-- For fixed `P` and `x`, `executionTracker P x : ℕ → ℕ` is computable. -/
theorem computable_executionTracker (P : Nat.Partrec.Code) (x : ℕ) :
    Computable (executionTracker P x) :=
  (primrec_executionTracker_apply P x).to_comp

/-- `ProgramHalts P x` holds iff `executionTracker P x n = 1` for some step `n`. -/
theorem programHalts_iff_exists_executionTracker_eq_one {P : Nat.Partrec.Code} {x : ℕ} :
    ProgramHalts P x ↔ ∃ n : ℕ, executionTracker P x n = 1 := by
  rw [programHalts_iff, Part.dom_iff_mem]
  simp only [Nat.Partrec.Code.evaln_complete, executionTracker_eq_one_iff,
    haltedByStep_eq_true_iff]
  exact ⟨fun ⟨y, n, h⟩ ↦ ⟨n, y, h⟩, fun ⟨n, y, h⟩ ↦ ⟨y, n, h⟩⟩

/-- **Section 3.1, Line 199**: $P(x)\downarrow$ if and only if there exists some
$n_0 \in \mathbb{N}$ such that $f(n) = 1$ for all $n \ge n_0$. -/
theorem programHalts_iff_exists_forall_ge_executionTracker_eq_one {P : Nat.Partrec.Code} {x : ℕ} :
    ProgramHalts P x ↔ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → executionTracker P x n = 1 := by
  rw [programHalts_iff_exists_executionTracker_eq_one]
  refine ⟨fun ⟨n₀, hn₀⟩ ↦ ⟨n₀, fun n hn ↦ ?_⟩, fun ⟨n₀, hn₀⟩ ↦ ⟨n₀, hn₀ n₀ le_rfl⟩⟩
  have hle : 1 ≤ executionTracker P x n := hn₀ ▸ monotone_executionTracker P x hn
  rcases executionTracker_eq_zero_or_one P x n with h0 | h1
  · omega
  · exact h1

/-- **Section 3.1, Dual Divergence Characterization**: $P(x)\uparrow$ if and only if $f(n) = 0$
for all $n \in \mathbb{N}$. -/
theorem programDiverges_iff_forall_executionTracker_eq_zero {P : Nat.Partrec.Code} {x : ℕ} :
    ProgramDiverges P x ↔ ∀ n : ℕ, executionTracker P x n = 0 := by
  rw [programDiverges_iff_not_programHalts, programHalts_iff_exists_executionTracker_eq_one,
    not_exists]
  refine forall_congr' fun n ↦ ?_
  rcases executionTracker_eq_zero_or_one P x n with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The first step $n_0$ at which a halting computation $P(x)\downarrow$ halts. -/
noncomputable def firstHaltingStep {P : Nat.Partrec.Code} {x : ℕ} (h : ProgramHalts P x) : ℕ :=
  Nat.find (programHalts_iff_exists_executionTracker_eq_one.mp h)

/-- The first halting step satisfies $n_0 \ge 1$ because `executionTracker P x 0 = 0`. -/
theorem one_le_firstHaltingStep {P : Nat.Partrec.Code} {x : ℕ} (h : ProgramHalts P x) :
    1 ≤ firstHaltingStep h := by
  have hspec : executionTracker P x (firstHaltingStep h) = 1 :=
    Nat.find_spec (programHalts_iff_exists_executionTracker_eq_one.mp h)
  by_contra hlt
  have h0 : firstHaltingStep h = 0 := by omega
  rw [h0, executionTracker_zero] at hspec
  omega

/-- Before `firstHaltingStep h`, `executionTracker P x n = 0`. -/
theorem executionTracker_eq_zero_of_lt_firstHaltingStep {P : Nat.Partrec.Code} {x : ℕ}
    (h : ProgramHalts P x) {n : ℕ} (hn : n < firstHaltingStep h) :
    executionTracker P x n = 0 := by
  have hnot : ¬ executionTracker P x n = 1 :=
    Nat.find_min (programHalts_iff_exists_executionTracker_eq_one.mp h) hn
  rcases executionTracker_eq_zero_or_one P x n with h0 | h1
  · exact h0
  · exact False.elim (hnot h1)

/-- From `firstHaltingStep h` onward, `executionTracker P x n = 1`. -/
theorem executionTracker_eq_one_of_firstHaltingStep_le {P : Nat.Partrec.Code} {x : ℕ}
    (h : ProgramHalts P x) {n : ℕ} (hn : firstHaltingStep h ≤ n) :
    executionTracker P x n = 1 := by
  have hspec : executionTracker P x (firstHaltingStep h) = 1 :=
    Nat.find_spec (programHalts_iff_exists_executionTracker_eq_one.mp h)
  have hle : 1 ≤ executionTracker P x n := hspec ▸ monotone_executionTracker P x hn
  rcases executionTracker_eq_zero_or_one P x n with h0 | h1
  · omega
  · exact h1

/-! ### Section 3.2: Power Series Construction, Theorem 3, and Corollaries 1–2 -/

/-- Natural-number coefficient $a_n \in \{0, n!\}$ of the halting power series (Equation (204)). -/
def haltingSeriesCoeffNat (P : Nat.Partrec.Code) (x n : ℕ) : ℕ :=
  if executionTracker P x n = 0 then 0 else n.factorial

/-- **Section 3.2, Equation (204)**: complex coefficient $a_n \in \mathbb{C}$ defined by $a_n = 0$
if $f(n) = 0$ and $a_n = n!$ if $f(n) = 1$. -/
def haltingSeriesCoeff (P : Nat.Partrec.Code) (x n : ℕ) : ℂ :=
  (haltingSeriesCoeffNat P x n : ℂ)

/-- Unfolding lemma for `haltingSeriesCoeff`. -/
theorem haltingSeriesCoeff_def (P : Nat.Partrec.Code) (x n : ℕ) :
    haltingSeriesCoeff P x n = (haltingSeriesCoeffNat P x n : ℂ) := by rfl

/-- When `executionTracker P x n = 0`, `haltingSeriesCoeff P x n = 0`. -/
@[simp, grind =]
theorem haltingSeriesCoeff_of_executionTracker_eq_zero {P : Nat.Partrec.Code} {x n : ℕ}
    (h : executionTracker P x n = 0) :
    haltingSeriesCoeff P x n = 0 := by
  simp [haltingSeriesCoeff, haltingSeriesCoeffNat, h]

/-- When `executionTracker P x n = 1`, `haltingSeriesCoeff P x n = (n.factorial : ℂ)`. -/
@[simp, grind =]
theorem haltingSeriesCoeff_of_executionTracker_eq_one {P : Nat.Partrec.Code} {x n : ℕ}
    (h : executionTracker P x n = 1) :
    haltingSeriesCoeff P x n = (n.factorial : ℂ) := by
  simp [haltingSeriesCoeff, haltingSeriesCoeffNat, h]

/-- At `n = 0`, `haltingSeriesCoeff P x 0 = 0`. -/
@[grind =]
theorem haltingSeriesCoeff_zero (P : Nat.Partrec.Code) (x : ℕ) :
    haltingSeriesCoeff P x 0 = 0 := by
  simp

/-- For every program `P` and input `x`, `haltingSeriesCoeffNat P x : ℕ → ℕ` is primitive
recursive. -/
theorem primrec_haltingSeriesCoeffNat (P : Nat.Partrec.Code) (x : ℕ) :
    Primrec (haltingSeriesCoeffNat P x) := by
  have hcond : PrimrecPred (fun n : ℕ ↦ executionTracker P x n = 0) :=
    PrimrecRel.comp Primrec.eq (primrec_executionTracker_apply P x) (Primrec.const 0)
  exact Primrec.ite hcond (Primrec.const 0) Primrec.nat_factorial

/-- For every program `P` and input `x`, `haltingSeriesCoeffNat P x : ℕ → ℕ` is computable. -/
theorem computable_haltingSeriesCoeffNat (P : Nat.Partrec.Code) (x : ℕ) :
    Computable (haltingSeriesCoeffNat P x) :=
  (primrec_haltingSeriesCoeffNat P x).to_comp

/-- The coefficient sequence `haltingSeriesCoeff P x : ℕ → ℂ` is a computable sequence of complex
numbers (`(Representation.natRep, cauchyRepComplex)`-computable). -/
theorem isComputableMap_haltingSeriesCoeff (P : Nat.Partrec.Code) (x : ℕ) :
    IsComputableMap Representation.natRep cauchyRepComplex
      ((haltingSeriesCoeff P x : ℕ → ℂ) : ℕ →. ℂ) := by
  refine isComputableMap_nat_cauchyRepComplex_iff.mpr
    ⟨fun n _ ↦ (haltingSeriesCoeffNat P x n : ℚ), fun _ _ ↦ 0,
      ((computable_rat_ofNat.comp (computable_haltingSeriesCoeffNat P x)).comp
        Computable.fst).to₂,
      (Computable.const (0 : ℚ)).to₂, fun n ℓ ↦ ?_⟩
  simp only [haltingSeriesCoeff, Rat.cast_natCast, Rat.cast_zero, zero_mul, add_zero, sub_self,
    norm_zero]
  positivity

/-- The coefficient family `((P, x), n) ↦ haltingSeriesCoeffNat P x n` is jointly primitive
recursive in `(P, x, n)`. -/
theorem primrec_haltingSeriesCoeffNat_uncurry :
    Primrec (fun p : (Nat.Partrec.Code × ℕ) × ℕ ↦ haltingSeriesCoeffNat p.1.1 p.1.2 p.2) := by
  have hcond : PrimrecPred (fun p : (Nat.Partrec.Code × ℕ) × ℕ ↦
      executionTracker p.1.1 p.1.2 p.2 = 0) :=
    PrimrecRel.comp Primrec.eq primrec_executionTracker (Primrec.const 0)
  exact Primrec.ite hcond (Primrec.const 0) (Primrec.nat_factorial.comp Primrec.snd)

/-- Uniform computable reduction (Corollary 1, line 257): there exists a computable map producing,
for every `(P, x)`, a valid `IsRealSeriesCode` encoding the real coefficients
`n ↦ (haltingSeriesCoeffNat P x n : ℝ)`. -/
theorem exists_haltingSeriesRealCode :
    ∃ code : Nat.Partrec.Code × ℕ → Nat.Partrec.Code, Computable code ∧
      ∀ px : Nat.Partrec.Code × ℕ,
        IsRealSeriesCode (code px) (fun n : ℕ ↦ (haltingSeriesCoeffNat px.1 px.2 n : ℝ)) := by
  have hf : Computable₂ (fun px : Nat.Partrec.Code × ℕ ↦ fun n : ℕ ↦
      (haltingSeriesCoeffNat px.1 px.2 n : ℚ)) :=
    (computable_rat_ofNat.comp primrec_haltingSeriesCoeffNat_uncurry.to_comp).to₂
  obtain ⟨code, hcomp, hcode⟩ := exists_computable_realSeriesCode_of_rat hf
  exact ⟨code, hcomp, fun px ↦ by simpa using hcode px⟩

/-- Uniform computable reduction (Corollary 1, line 257): there exists a computable map producing,
for every `(P, x)`, a valid `IsComplexSeriesCode` encoding `haltingSeriesCoeff P x`. -/
theorem exists_haltingSeriesComplexCode :
    ∃ code : Nat.Partrec.Code × ℕ → Nat.Partrec.Code, Computable code ∧
      ∀ px : Nat.Partrec.Code × ℕ,
        IsComplexSeriesCode (code px) (haltingSeriesCoeff px.1 px.2) := by
  have hf : Computable₂ (fun px : Nat.Partrec.Code × ℕ ↦ fun n : ℕ ↦
      (haltingSeriesCoeffNat px.1 px.2 n : ℚ)) :=
    (computable_rat_ofNat.comp primrec_haltingSeriesCoeffNat_uncurry.to_comp).to₂
  obtain ⟨code, hcomp, hcode⟩ := exists_computable_complexSeriesCode_of_rat hf
  refine ⟨code, hcomp, fun px ↦ ?_⟩
  convert hcode px using 1
  ext n
  simp [haltingSeriesCoeff]

/-- **Section 3.2, Equation (213)**: the halting power series
$S(z) = \sum_{n=0}^{\infty} a_n z^n$. -/
noncomputable def haltingPowerSeries (P : Nat.Partrec.Code) (x : ℕ) (z : ℂ) : ℂ :=
  powerSeriesSum (haltingSeriesCoeff P x) z

/-- **Theorem 3, Case 1 (Coefficients)**: if $P(x)\uparrow$, then $a_n = 0$ for all
$n \in \mathbb{N}$. -/
theorem theorem3_nonhalting_coeff_eq_zero {P : Nat.Partrec.Code} {x : ℕ}
    (h : ProgramDiverges P x) (n : ℕ) :
    haltingSeriesCoeff P x n = 0 :=
  haltingSeriesCoeff_of_executionTracker_eq_zero
    (programDiverges_iff_forall_executionTracker_eq_zero.mp h n)

/-- **Theorem 3, Case 1 (Partial Sums)**: if $P(x)\uparrow$, then $S_N(z) = 0$ for all
$N \in \mathbb{N}$ and $z \in \mathbb{C}$. -/
theorem theorem3_nonhalting_partialSum_eq_zero {P : Nat.Partrec.Code} {x : ℕ}
    (h : ProgramDiverges P x) (N : ℕ) (z : ℂ) :
    powerSeriesPartialSum (haltingSeriesCoeff P x) N z = 0 := by
  rw [powerSeriesPartialSum_def]
  exact Finset.sum_eq_zero fun n _ ↦ by simp [theorem3_nonhalting_coeff_eq_zero h n]

/-- **Theorem 3, Case 1 ($P(x)\uparrow$)**: if the program does not halt, then $S(z) = 0$ for all
$z \in \mathbb{C}$ and the power series converges everywhere on $\mathbb{C}$ (with radius of
convergence $\infty$). -/
theorem theorem3_nonhalting_sum_eq_zero_and_converges_everywhere {P : Nat.Partrec.Code} {x : ℕ}
    (h : ProgramDiverges P x) :
    (∀ z : ℂ, haltingPowerSeries P x z = 0 ∧
      PowerSeriesConvergesAt (haltingSeriesCoeff P x) z) ∧
    powerSeriesRadius (haltingSeriesCoeff P x) = ⊤ := by
  have hconv : ∀ z : ℂ, PowerSeriesConvergesAt (haltingSeriesCoeff P x) z := fun z ↦
    powerSeriesConvergesAt_iff_tendsto_partialSums.mpr
      ⟨0, by simp [theorem3_nonhalting_partialSum_eq_zero h]⟩
  refine ⟨fun z ↦ ⟨?_, hconv z⟩, ?_⟩
  · simp [haltingPowerSeries, powerSeriesSum_def, theorem3_nonhalting_coeff_eq_zero h]
  · rw [powerSeriesRadius_def]
    refine eq_top_iff.mpr (ENNReal.le_of_forall_nnreal_lt fun r _ ↦ ?_)
    simpa using (hconv (r : ℂ)).le_radius

/-- **Theorem 3, Case 2 (Initial Zero Coefficients)**: if $P(x)\downarrow$ at step
$n_0 = \mathrm{firstHaltingStep}\,h$, then $a_n = 0$ for all $n < n_0$. -/
theorem theorem3_halting_coeff_of_lt {P : Nat.Partrec.Code} {x : ℕ}
    (h : ProgramHalts P x) {n : ℕ} (hn : n < firstHaltingStep h) :
    haltingSeriesCoeff P x n = 0 :=
  haltingSeriesCoeff_of_executionTracker_eq_zero
    (executionTracker_eq_zero_of_lt_firstHaltingStep h hn)

/-- **Theorem 3, Case 2 (Tail Factorial Coefficients)**: if $P(x)\downarrow$ at step
$n_0 = \mathrm{firstHaltingStep}\,h$, then $a_n = n!$ for all $n \ge n_0$. -/
theorem theorem3_halting_coeff_of_ge {P : Nat.Partrec.Code} {x : ℕ}
    (h : ProgramHalts P x) {n : ℕ} (hn : firstHaltingStep h ≤ n) :
    haltingSeriesCoeff P x n = (n.factorial : ℂ) :=
  haltingSeriesCoeff_of_executionTracker_eq_one
    (executionTracker_eq_one_of_firstHaltingStep_le h hn)

/-- **Theorem 3, Case 2 (Ratio Test Identity, Equation (242))**: if $P(x)\downarrow$, then for all
$z \neq 0$ and all $n \ge \mathrm{firstHaltingStep}\,h$,
$\left|\frac{a_{n+1} z^{n+1}}{a_n z^n}\right| = (n + 1)|z|$. -/
theorem theorem3_halting_ratio_identity {P : Nat.Partrec.Code} {x : ℕ}
    (h : ProgramHalts P x) {z : ℂ} (hz : z ≠ 0) {n : ℕ} (hn : firstHaltingStep h ≤ n) :
    ‖(haltingSeriesCoeff P x (n + 1) * z ^ (n + 1)) /
        (haltingSeriesCoeff P x n * z ^ n)‖ = ((n + 1 : ℕ) : ℝ) * ‖z‖ := by
  have hn1 : firstHaltingStep h ≤ n + 1 := le_trans hn (Nat.le_succ n)
  rw [theorem3_halting_coeff_of_ge h hn, theorem3_halting_coeff_of_ge h hn1, norm_div, norm_mul,
    norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow, norm_pow, Nat.factorial_succ,
    Nat.cast_mul, pow_succ]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow_ne : ‖z‖ ^ n ≠ 0 := pow_ne_zero n (norm_ne_zero_iff.mpr hz)
  calc
    ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) * (‖z‖ ^ n * ‖z‖) / ((n.factorial : ℝ) * ‖z‖ ^ n) =
        (((n + 1 : ℕ) : ℝ) * ‖z‖) * ((n.factorial : ℝ) * ‖z‖ ^ n) /
          ((n.factorial : ℝ) * ‖z‖ ^ n) := by ring
    _ = ((n + 1 : ℕ) : ℝ) * ‖z‖ := mul_div_cancel_right₀ _ (mul_ne_zero hfac_ne hpow_ne)

/-- **Theorem 3, Case 2 (Ratio Test Limit, Equation (242))**: if $P(x)\downarrow$ and $z \neq 0$,
then $\left|\frac{a_{n+1} z^{n+1}}{a_n z^n}\right| \to \infty$ as $n \to \infty$. -/
theorem theorem3_halting_ratio_tendsto_atTop {P : Nat.Partrec.Code} {x : ℕ}
    (h : ProgramHalts P x) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun n : ℕ ↦ ‖(haltingSeriesCoeff P x (n + 1) * z ^ (n + 1)) /
      (haltingSeriesCoeff P x n * z ^ n)‖) atTop atTop := by
  have hlin : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖z‖) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).atTop_mul_const
      (norm_pos_iff.mpr hz)
  refine hlin.congr' ?_
  filter_upwards [eventually_ge_atTop (firstHaltingStep h)] with n hn
  exact (theorem3_halting_ratio_identity h hz hn).symm

/-- **Theorem 3, Case 2 (Zero Radius of Convergence)**: if $P(x)\downarrow$, then the
Cauchy--Hadamard radius of convergence of $S(z)$ is $0$. -/
theorem theorem3_halting_radius_eq_zero {P : Nat.Partrec.Code} {x : ℕ}
    (h : ProgramHalts P x) :
    powerSeriesRadius (haltingSeriesCoeff P x) = 0 := by
  rw [powerSeriesRadius_def]
  apply FormalMultilinearSeries.ofScalars_radius_eq_zero_of_tendsto ℂ (haltingSeriesCoeff P x)
  have hlin : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine hlin.congr' ?_
  filter_upwards [eventually_ge_atTop (firstHaltingStep h)] with n hn
  have hn1 : firstHaltingStep h ≤ n + 1 := le_trans hn (Nat.le_succ n)
  rw [Nat.succ_eq_add_one, theorem3_halting_coeff_of_ge h hn, theorem3_halting_coeff_of_ge h hn1,
    Complex.norm_natCast, Complex.norm_natCast, Nat.factorial_succ, Nat.cast_mul]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (mul_div_cancel_right₀ (((n + 1 : ℕ) : ℝ)) hfac_ne).symm

/-- **Theorem 3, Case 2 ($P(x)\downarrow$)**: if the program halts, then $S(0) = 0$ and the power
series $S(z)$ converges at $z$ if and only if $z = 0$ (diverging for all $z \neq 0$). -/
theorem theorem3_halting_converges_iff_eq_zero {P : Nat.Partrec.Code} {x : ℕ}
    (h : ProgramHalts P x) :
    haltingPowerSeries P x 0 = 0 ∧
      ∀ z : ℂ, PowerSeriesConvergesAt (haltingSeriesCoeff P x) z ↔ z = 0 := by
  refine ⟨by simp [haltingPowerSeries], fun z ↦ ⟨fun hconv ↦ ?_, fun hz0 ↦ ?_⟩⟩
  · by_contra hzne
    have hrad : powerSeriesRadius (haltingSeriesCoeff P x) < (‖z‖₊ : ℝ≥0∞) := by
      rw [theorem3_halting_radius_eq_zero h]
      exact ENNReal.coe_pos.mpr (nnNorm_pos.mpr hzne)
    exact not_powerSeriesConvergesAt_of_powerSeriesRadius_lt hrad hconv
  · subst hz0
    exact powerSeriesConvergesAt_zero _

/-- **Theorem 3 (Full Dichotomy)**:
1. If $P(x)\uparrow$, then $S(z) = 0$ and $S(z)$ converges for all $z \in \mathbb{C}$.
2. If $P(x)\downarrow$, then $S(z)$ converges only at $z = 0$ and diverges for all $z \neq 0$. -/
theorem theorem3_halting_power_series_dichotomy (P : Nat.Partrec.Code) (x : ℕ) :
    (ProgramDiverges P x →
      ∀ z : ℂ, haltingPowerSeries P x z = 0 ∧
        PowerSeriesConvergesAt (haltingSeriesCoeff P x) z) ∧
    (ProgramHalts P x →
      PowerSeriesConvergesAt (haltingSeriesCoeff P x) 0 ∧
        ∀ z : ℂ, z ≠ 0 → ¬ PowerSeriesConvergesAt (haltingSeriesCoeff P x) z) := by
  refine ⟨fun hdiv ↦ (theorem3_nonhalting_sum_eq_zero_and_converges_everywhere hdiv).1,
    fun hhalt ↦ ⟨powerSeriesConvergesAt_zero _, fun z hzne ↦ ?_⟩⟩
  rw [(theorem3_halting_converges_iff_eq_zero hhalt).2 z]
  exact hzne

/-- **Corollary 1 (Forward and Reverse Implication)**: $S(z)$ converges for some $z \neq 0$ if and
only if $P(x)\uparrow$ (the program does not halt). -/
theorem corollary1_converges_some_nonzero_iff_programDiverges (P : Nat.Partrec.Code) (x : ℕ) :
    (∃ z : ℂ, z ≠ 0 ∧ PowerSeriesConvergesAt (haltingSeriesCoeff P x) z) ↔
      ProgramDiverges P x := by
  refine ⟨fun ⟨z, hzne, hconv⟩ ↦ ?_, fun hdiv ↦ ?_⟩
  · rw [programDiverges_iff_not_programHalts]
    intro hhalt
    exact (theorem3_halting_power_series_dichotomy P x).2 hhalt |>.2 z hzne hconv
  · exact ⟨1, one_ne_zero,
      ((theorem3_nonhalting_sum_eq_zero_and_converges_everywhere hdiv).1 1).2⟩

/-- **Corollary 1 (Halting Equivalence)**: $P(x)\downarrow$ if and only if $S(z)$ diverges for all
$z \neq 0$. -/
theorem corollary1_not_converges_some_nonzero_iff_programHalts (P : Nat.Partrec.Code) (x : ℕ) :
    ¬ (∃ z : ℂ, z ≠ 0 ∧ PowerSeriesConvergesAt (haltingSeriesCoeff P x) z) ↔
      ProgramHalts P x := by
  rw [corollary1_converges_some_nonzero_iff_programDiverges, not_programDiverges_iff_programHalts]

/-- Equivalence of nonzero convergence of $S(z)$ with convergence at $z = 1$ and with convergence
everywhere on $\mathbb{C}$. -/
theorem corollary1_converges_at_one_iff_programDiverges (P : Nat.Partrec.Code) (x : ℕ) :
    PowerSeriesConvergesAt (haltingSeriesCoeff P x) 1 ↔ ProgramDiverges P x := by
  refine ⟨fun h1 ↦ (corollary1_converges_some_nonzero_iff_programDiverges P x).mp
    ⟨1, one_ne_zero, h1⟩,
    fun hdiv ↦ ((theorem3_nonhalting_sum_eq_zero_and_converges_everywhere hdiv).1 1).2⟩

/-- **Corollary 1 (Many-One Equivalence)**: on the halting-series family `(P, x) ↦ S_{P, x}`,
determining whether $S_{P, x}(z)$ converges for some $z \neq 0$ is many-one equivalent
(`ManyOneEquiv`) to the complement of the Halting Problem (`ProgramDiverges`). -/
theorem corollary1_manyOneEquiv_programDiverges :
    ManyOneEquiv
      (fun px : Nat.Partrec.Code × ℕ ↦
        ∃ z : ℂ, z ≠ 0 ∧ PowerSeriesConvergesAt (haltingSeriesCoeff px.1 px.2) z)
      (fun px : Nat.Partrec.Code × ℕ ↦ ProgramDiverges px.1 px.2) := by
  have heq : (fun px : Nat.Partrec.Code × ℕ ↦
      ∃ z : ℂ, z ≠ 0 ∧ PowerSeriesConvergesAt (haltingSeriesCoeff px.1 px.2) z) =
      fun px : Nat.Partrec.Code × ℕ ↦ ProgramDiverges px.1 px.2 := by
    ext ⟨P, x⟩
    exact corollary1_converges_some_nonzero_iff_programDiverges P x
  rw [heq]

/-- **Corollary 1 (Decidability Equivalence)**: determining whether $S(z)$ converges for some
$z \neq 0$ across pairs $(P, x)$ is decidable (`ComputablePred`) if and only if the Halting Problem
is decidable. -/
theorem corollary1_decidability_equivalence :
    ComputablePred (fun px : Nat.Partrec.Code × ℕ ↦
      ∃ z : ℂ, z ≠ 0 ∧ PowerSeriesConvergesAt (haltingSeriesCoeff px.1 px.2) z) ↔
    ComputablePred (fun px : Nat.Partrec.Code × ℕ ↦ px ∈ HaltingProblem) := by
  have heq : (fun px : Nat.Partrec.Code × ℕ ↦
      ∃ z : ℂ, z ≠ 0 ∧ PowerSeriesConvergesAt (haltingSeriesCoeff px.1 px.2) z) =
      fun px : Nat.Partrec.Code × ℕ ↦ ¬ (px ∈ HaltingProblem) := by
    ext ⟨P, x⟩
    rw [corollary1_converges_some_nonzero_iff_programDiverges, mem_haltingProblem_iff,
      programDiverges_iff_not_programHalts]
  rw [heq]
  exact ⟨fun h ↦ by simpa using h.not, fun h ↦ h.not⟩

/-- **Corollary 2**: determining whether $S(z)$ converges for some $z \neq 0$ is undecidable. -/
theorem corollary2_undecidable_converges_some_nonzero :
    ¬ ComputablePred (fun px : Nat.Partrec.Code × ℕ ↦
      ∃ z : ℂ, z ≠ 0 ∧ PowerSeriesConvergesAt (haltingSeriesCoeff px.1 px.2) z) :=
  fun h ↦ turing_halting_problem_undecidable (corollary1_decidability_equivalence.mp h)

end Papers.arxiv_2509_16270

end
