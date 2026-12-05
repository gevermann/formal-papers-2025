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

public import Papers.arxiv_2509_16270.HaltingToPowerSeries

import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.RE

/-!
# Section 4: From Power Series to Halting — Analysis and Refutation of Theorems 4 and 5

This module formalizes the sound definitions and valid intermediate results of Section 4 of
Antonio Joaquim Fernandes, *Equivalence of Halting Problem to Convergence of Power Series*
(`arXiv:2509.16270v1`), and proves standard-Lean-axioms refutations of the irreparably false
claims in **Theorem 4** (`main.tex`, lines 291–299) and **Theorem 5** (`main.tex`, lines 303–361),
as documented in `Papers/arxiv_2509_16270/README.md`:

- **Section 4.1 (Program Construction $Q$ and Theorem 4 — Refuted)**:
  - Partial sums at $z = 1$ (`realSeriesPartialSum`), convergence at $z = 1$
    (`RealSeriesConvergesAtOne`, `realSeriesConvergesAtOne_iff_powerSeriesConvergesAt_one`),
    program $Q$'s linear threshold check $|S_N(1)| > N$ for $N \ge 1$ (`programQStepTriggers`,
    `ProgramQHalts`), and its realization as a `Nat.Partrec.Code` program on computable rational
    coefficient sequences (`exists_programQ_code`).
  - Sound facts from the proof of Theorem 4 (`theorem4_converges_partialSums_bounded`,
    `theorem4_converges_eventually_not_triggers`) and standing-hypothesis non-vacuity
    (`nonvacuity_section4_computable_real_series`).
  - Explicit computable-real counterexamples and literal refutations of Theorem 4:
    - `counterexample_theorem4_diverges_bounded_not_halts` ($a_n = (-1)^n$, bounded partial sums),
    - `counterexample_theorem4_diverges_unbounded_not_halts` ($a_0 = 0$, $a_n = 1/2$ for $n \ge 1$,
      unbounded partial sums $S_N(1) = N/2 \to \infty$),
    - `counterexample_theorem4_converges_but_halts` ($a_0 = 2$, $a_n = 0$ for $n \ge 1$),
    - `refute_theorem4_divergent_implies_programQ_halts`,
    - `refute_theorem4_unbounded_implies_programQ_halts`.
- **Section 4.2 (Theorem 5 — Cauchy Criterion, Step 2(b) Refutation, and Impossibility of Any
  Computable Reduction to the Halting Problem)**:
  - Sound Step 1 Cauchy characterizations (`realSeriesConvergesAtOne_iff_eps_cauchy`,
    `realSeriesConvergesAtOne_iff_dyadic_cauchy`).
  - Refutation of the literal Step 2(b) finite check with $N \le k$
    (`step2LiteralCauchyCheck`, `ProgramPSLiteralHalts`,
    `counterexample_theorem5_step2_literal_never_halts`).
  - Flipped halting series construction $b_{P, x}(n) = 1 - f_{P, x}(n) \in \{0, 1\}$
    (`flippedHaltingSeries`, `exists_flippedHaltingSeriesRealCode`,
    `realSeriesConvergesAtOne_flippedHaltingSeries_iff`) and literal impossibility theorems
    refuting Theorem 5 in full generality:
    - `refute_theorem5_no_computable_reduction` (no computable transformation produces a program
      halting iff $S(1)$ diverges),
    - `refute_theorem5_opposite_polarity` (no computable transformation produces a program halting
      iff $S(1)$ converges),
    - `refute_theorem5_no_computable_reduction_complex` (complex-coefficient analogue).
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

/-! ### Section 4.1: Program Construction $Q$ and Refutation of Theorem 4 -/

/-- The `N`-th partial sum $S_N(1) = \sum_{n=0}^{N} a_n$ of a real power series evaluated at
$z = 1$ (Section 4.1, line 285). -/
def realSeriesPartialSum (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), a n

/-- Definitional formula for `realSeriesPartialSum`. -/
theorem realSeriesPartialSum_def (a : ℕ → ℝ) (N : ℕ) :
    realSeriesPartialSum a N = ∑ n ∈ Finset.range (N + 1), a n := by
  rfl

/-- At `N = 0`, `realSeriesPartialSum a 0 = a 0`. -/
@[simp, grind =]
theorem realSeriesPartialSum_zero (a : ℕ → ℝ) :
    realSeriesPartialSum a 0 = a 0 := by simp [realSeriesPartialSum]

/-- Step recurrence for `realSeriesPartialSum`. -/
@[simp, grind =]
theorem realSeriesPartialSum_succ (a : ℕ → ℝ) (N : ℕ) :
    realSeriesPartialSum a (N + 1) = realSeriesPartialSum a N + a (N + 1) := by
  simp [realSeriesPartialSum, Finset.sum_range_succ]

/-- Compatibility between `realSeriesPartialSum` and `powerSeriesPartialSum` at $z = 1$. -/
theorem powerSeriesPartialSum_ofReal_one (a : ℕ → ℝ) (N : ℕ) :
    powerSeriesPartialSum (fun n : ℕ ↦ (a n : ℂ)) N 1 = (realSeriesPartialSum a N : ℂ) := by
  simp [powerSeriesPartialSum_def, realSeriesPartialSum_def]

/-- Convergence of a real power series $\sum_{n=0}^{\infty} a_n z^n$ at $z = 1$. -/
def RealSeriesConvergesAtOne (a : ℕ → ℝ) : Prop :=
  ∃ L : ℝ, Tendsto (realSeriesPartialSum a) atTop (𝓝 L)

/-- Characterization of `RealSeriesConvergesAtOne` via Cauchy partial sums. -/
theorem realSeriesConvergesAtOne_iff_cauchySeq {a : ℕ → ℝ} :
    RealSeriesConvergesAtOne a ↔ CauchySeq (realSeriesPartialSum a) :=
  ⟨fun ⟨_, hL⟩ ↦ hL.cauchySeq, fun hc ↦ cauchySeq_tendsto_of_complete hc⟩

/-- Convergence of a real series at $z = 1$ is equivalent to complex `PowerSeriesConvergesAt` at
$z = 1$ of its complexified coefficient sequence. -/
theorem realSeriesConvergesAtOne_iff_powerSeriesConvergesAt_one {a : ℕ → ℝ} :
    RealSeriesConvergesAtOne a ↔ PowerSeriesConvergesAt (fun n : ℕ ↦ (a n : ℂ)) 1 := by
  rw [realSeriesConvergesAtOne_iff_cauchySeq, powerSeriesConvergesAt_iff_cauchySeq,
    Metric.cauchySeq_iff, Metric.cauchySeq_iff]
  simp only [powerSeriesPartialSum_ofReal_one, dist_eq_norm,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- **Section 4.1, Line 286**: step-$N$ divergence check of program $Q$ ($N \ge 1$ and
$|S_N(1)| > N$). -/
def programQStepTriggers (a : ℕ → ℝ) (N : ℕ) : Prop :=
  1 ≤ N ∧ (N : ℝ) < |realSeriesPartialSum a N|

/-- **Section 4.1, Lines 281–289**: program $Q$ halts on series `a` if its divergence check
$|S_N(1)| > N$ triggers at some step $N \ge 1$. -/
def ProgramQHalts (a : ℕ → ℝ) : Prop :=
  ∃ N : ℕ, programQStepTriggers a N

/-- The `N`-th partial sum $\sum_{n=0}^{N} f(n)$ of a rational sequence `f : ℕ → ℚ`. -/
def ratSeriesPartialSum (f : ℕ → ℚ) (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.range (N + 1), f n

/-- Casting `ratSeriesPartialSum f N` to `ℝ` agrees with `realSeriesPartialSum`. -/
@[simp, grind =]
theorem coe_ratSeriesPartialSum (f : ℕ → ℚ) (N : ℕ) :
    ((ratSeriesPartialSum f N : ℚ) : ℝ) = realSeriesPartialSum (fun n ↦ (f n : ℝ)) N := by
  simp [ratSeriesPartialSum, realSeriesPartialSum_def]

/-- If `f : ℕ → ℚ` is computable, then its partial-sum sequence `ratSeriesPartialSum f : ℕ → ℚ` is
computable. -/
theorem computable_ratSeriesPartialSum {f : ℕ → ℚ} (hf : Computable f) :
    Computable (ratSeriesPartialSum f) := by
  let codeRec : ℕ → ℕ := fun N ↦ Nat.rec (motive := fun _ ↦ ℕ) (ratEncode (f 0))
    (fun k acc ↦ ratEncode (Denumerable.ofNat ℚ acc + f (k + 1))) N
  have hcode : Computable codeRec :=
    Computable.nat_rec Computable.id (Computable.const (ratEncode (f 0)))
      (Computable.encode.comp (computable_rat_add.comp
        ((Computable.ofNat ℚ).comp (Computable.snd.comp Computable.snd))
        (hf.comp (Computable.succ.comp (Computable.fst.comp Computable.snd))))).to₂
  have hcode_eq : ∀ N : ℕ, codeRec N = ratEncode (ratSeriesPartialSum f N) := by
    intro N; induction N with
    | zero => simp [codeRec, ratSeriesPartialSum]
    | succ k ih =>
      change ratEncode (Denumerable.ofNat ℚ (codeRec k) + f (k + 1)) = _
      rw [ih, Denumerable.ofNat_encode]; simp [ratSeriesPartialSum, Finset.sum_range_succ]
  exact ((Computable.ofNat ℚ).comp hcode).of_eq fun N ↦
    (hcode_eq N).symm ▸ Denumerable.ofNat_encode _

/-- Effective realization of program $Q$ as a `Nat.Partrec.Code` for any computable rational
coefficient sequence `f : ℕ → ℚ`. -/
theorem exists_programQ_code {f : ℕ → ℚ} (hf : Computable f) :
    ∃ Q : Nat.Partrec.Code,
      ProgramHalts Q 0 ↔ ProgramQHalts (fun n : ℕ ↦ (f n : ℝ)) := by
  have hcheck : ComputablePred (fun N : ℕ ↦ 1 ≤ N ∧ (N : ℚ) < |ratSeriesPartialSum f N|) :=
    ((PrimrecRel.comp Primrec.nat_le (Primrec.const 1) Primrec.id).computablePred).and
      (computablePred_rat_lt.decide.comp (computable_rat_ofNat.pair
        (computable_rat_abs.comp (computable_ratSeriesPartialSum hf)))).computablePred
  obtain ⟨Q, hQ⟩ := TauCeti.Enumeration.rePred_iff_exists_code.mp
    (ComputablePred.rePred_exists (p := fun _ N : ℕ ↦ 1 ≤ N ∧ (N : ℚ) < |ratSeriesPartialSum f N|)
      ((hcheck.decide.comp Computable.snd).computablePred))
  refine ⟨Q, programHalts_iff.trans ((hQ 0).symm.trans ?_)⟩
  refine ⟨fun ⟨N, h1, h2⟩ ↦ ⟨N, h1, ?_⟩, fun ⟨N, h1, h2⟩ ↦ ⟨N, h1, ?_⟩⟩
  · simpa [Rat.cast_abs] using (Rat.cast_lt (K := ℝ)).mpr h2
  · refine (Rat.cast_lt (K := ℝ)).mp ?_; simpa [Rat.cast_abs] using h2

/-- **Sound Fact from Theorem 4's Proof**: if $S(1)$ converges, then its partial sums $S_N(1)$ are
bounded (`∃ B : ℝ, ∀ N : ℕ, |realSeriesPartialSum a N| ≤ B`). -/
theorem theorem4_converges_partialSums_bounded {a : ℕ → ℝ}
    (h : RealSeriesConvergesAtOne a) :
    ∃ B : ℝ, ∀ N : ℕ, |realSeriesPartialSum a N| ≤ B := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hL) 1 zero_lt_one
  refine ⟨max (|L| + 1) (∑ k ∈ Finset.range (N₀ + 1), |realSeriesPartialSum a k|), fun N ↦ ?_⟩
  by_cases hle : N ≤ N₀
  · exact (Finset.single_le_sum (fun k _ ↦ abs_nonneg (realSeriesPartialSum a k))
      (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  · have hlt := hN₀ N (by omega); rw [Real.dist_eq] at hlt
    have htri := abs_add_le (realSeriesPartialSum a N - L) L; rw [sub_add_cancel] at htri
    exact (by linarith : |realSeriesPartialSum a N| ≤ |L| + 1).trans (le_max_left _ _)

/-- **Sound Fact from Theorem 4's Proof**: if $S(1)$ converges, then for all sufficiently large
$N$, $|S_N(1)| \le N$, so program $Q$'s threshold condition holds at most finitely often. -/
theorem theorem4_converges_eventually_not_triggers {a : ℕ → ℝ}
    (h : RealSeriesConvergesAtOne a) :
    ∀ᶠ N : ℕ in atTop, ¬ programQStepTriggers a N := by
  obtain ⟨B, hB⟩ := theorem4_converges_partialSums_bounded h
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt B
  filter_upwards [eventually_ge_atTop N₀] with N hN htrig
  have h2 : B < (N : ℝ) := hN₀.trans_le (by exact_mod_cast hN)
  linarith [hB N, htrig.2]

private lemma not_programQHalts_of_le_id {a : ℕ → ℝ}
    (h : ∀ N : ℕ, 1 ≤ N → |realSeriesPartialSum a N| ≤ (N : ℝ)) :
    ¬ ProgramQHalts a :=
  fun ⟨N, hN1, hNlt⟩ ↦ hNlt.not_ge (h N hN1)

private lemma computable_rat_to_real_seq {f : ℕ → ℚ} (hf : Computable f) :
    IsComputableMap Representation.natRep cauchyRepReal
      (((fun n : ℕ ↦ (f n : ℝ)) : ℕ → ℝ) : ℕ →. ℝ) :=
  isComputableMap_nat_cauchyRepReal_iff.mpr
    ⟨fun n _ ↦ f n, (hf.comp Computable.fst).to₂, fun _ _ ↦ by rw [sub_self, abs_zero]; positivity⟩

private lemma realSeriesPartialSum_neg_one_pow (N : ℕ) :
    realSeriesPartialSum (fun n : ℕ ↦ (-1 : ℝ) ^ n) N = if Even N then 1 else 0 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [realSeriesPartialSum_succ, ih]
    rcases Nat.even_or_odd k with hk | hk <;> simp [hk, Nat.even_add_one]

/-- The alternating coefficient sequence $a_n = (-1)^n$ is a computable sequence of real numbers. -/
theorem isComputableMap_neg_one_pow :
    IsComputableMap Representation.natRep cauchyRepReal
      (((fun n : ℕ ↦ (-1 : ℝ) ^ n) : ℕ → ℝ) : ℕ →. ℝ) := by
  convert computable_rat_to_real_seq
    (computable_rat_pow.comp (Computable.const (-1 : ℚ)) Computable.id) using 2
  ext n; simp

/-- **Counterexample 1 for Theorem 4 (Divergent Computable Series with Bounded Partial
Sums)**: for the alternating series $a_n = (-1)^n$, the coefficients are computable reals, $S(1)$
diverges, $|S_N(1)| \le 1 \le N$ for all $N \ge 1$, program $Q$ does not halt, and its realized
`Nat.Partrec.Code` program diverges on input `0`. -/
theorem counterexample_theorem4_diverges_bounded_not_halts :
    IsComputableMap Representation.natRep cauchyRepReal
        (((fun n : ℕ ↦ (-1 : ℝ) ^ n) : ℕ → ℝ) : ℕ →. ℝ) ∧
      ¬ RealSeriesConvergesAtOne (fun n : ℕ ↦ (-1 : ℝ) ^ n) ∧
      (∀ N : ℕ, |realSeriesPartialSum (fun n : ℕ ↦ (-1 : ℝ) ^ n) N| ≤ 1) ∧
      ¬ ProgramQHalts (fun n : ℕ ↦ (-1 : ℝ) ^ n) ∧
      ∃ Q : Nat.Partrec.Code,
        (ProgramHalts Q 0 ↔ ProgramQHalts (fun n : ℕ ↦ (-1 : ℝ) ^ n)) ∧
        ProgramDiverges Q 0 := by
  have hbnd : ∀ N : ℕ, |realSeriesPartialSum (fun n : ℕ ↦ (-1 : ℝ) ^ n) N| ≤ 1 := fun N ↦ by
    rw [realSeriesPartialSum_neg_one_pow]; split_ifs <;> norm_num
  have hnhalt := not_programQHalts_of_le_id fun N hN1 ↦ (hbnd N).trans (by exact_mod_cast hN1)
  have hdiv : ¬ RealSeriesConvergesAtOne (fun n : ℕ ↦ (-1 : ℝ) ^ n) := fun hconv ↦ by
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp (realSeriesConvergesAtOne_iff_cauchySeq.mp hconv))
      (1 / 2) (by norm_num)
    have hstep := hN N le_rfl (N + 1) (Nat.le_succ N)
    rw [Real.dist_eq, abs_sub_comm, realSeriesPartialSum_succ, add_sub_cancel_left,
      abs_neg_one_pow] at hstep; linarith
  obtain ⟨Q, hQ⟩ := exists_programQ_code
    (computable_rat_pow.comp (Computable.const (-1 : ℚ)) Computable.id)
  have hQ' : ProgramHalts Q 0 ↔ ProgramQHalts (fun n : ℕ ↦ (-1 : ℝ) ^ n) := by
    simpa [Rat.cast_pow, Rat.cast_neg, Rat.cast_one] using hQ
  exact ⟨isComputableMap_neg_one_pow, hdiv, hbnd, hnhalt,
    ⟨Q, hQ', programDiverges_iff_not_programHalts.mpr (hQ'.not.mpr hnhalt)⟩⟩

/-- Coefficient sequence $a_0 = 0$, $a_n = 1/2$ ($n \ge 1$) for Counterexample 2. -/
noncomputable def halfTailSeries (n : ℕ) : ℝ :=
  if n = 0 then 0 else (1 / 2 : ℝ)

@[simp, grind =]
theorem realSeriesPartialSum_halfTailSeries (N : ℕ) :
    realSeriesPartialSum halfTailSeries N = (N : ℝ) / 2 := by
  induction N with
  | zero => simp [halfTailSeries]
  | succ k ih => rw [realSeriesPartialSum_succ, ih]; dsimp [halfTailSeries]; push_cast; ring

/-- The coefficient sequence `halfTailSeries` ($a_0 = 0$, $a_n = 1/2$ for $n \ge 1$) is a
computable sequence of real numbers. -/
theorem isComputableMap_halfTailSeries :
    IsComputableMap Representation.natRep cauchyRepReal
      ((halfTailSeries : ℕ → ℝ) : ℕ →. ℝ) := by
  convert computable_rat_to_real_seq (Primrec.ite
    (PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const 0))
    (Primrec.const (0 : ℚ)) (Primrec.const (1 / 2 : ℚ))).to_comp using 2
  ext n; dsimp [halfTailSeries]; split_ifs <;> norm_num

/-- **Counterexample 2 for Theorem 4 (Divergent Computable Series with Unbounded Partial
Sums Where $Q$ Never Halts)**: for $a_0 = 0$ and $a_n = 1/2$ ($n \ge 1$), the coefficients are
computable reals, $S(1)$ diverges with $S_N(1) = N / 2 \to \infty$, yet $|S_N(1)| = N / 2 \le N$
for all $N \ge 1$, so program $Q$ never halts. -/
theorem counterexample_theorem4_diverges_unbounded_not_halts :
    IsComputableMap Representation.natRep cauchyRepReal
        ((halfTailSeries : ℕ → ℝ) : ℕ →. ℝ) ∧
      ¬ RealSeriesConvergesAtOne halfTailSeries ∧
      Tendsto (realSeriesPartialSum halfTailSeries) atTop atTop ∧
      ¬ ProgramQHalts halfTailSeries := by
  have htend : Tendsto (realSeriesPartialSum halfTailSeries) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)).congr
      fun N ↦ by rw [realSeriesPartialSum_halfTailSeries]; ring
  refine ⟨isComputableMap_halfTailSeries, fun hconv ↦ ?_, htend,
    not_programQHalts_of_le_id fun N _ ↦ ?_⟩
  · obtain ⟨B, hB⟩ := theorem4_converges_partialSums_bounded hconv
    obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop B).exists
    linarith [(le_abs_self _).trans (hB N)]
  · rw [realSeriesPartialSum_halfTailSeries, abs_of_nonneg (by positivity)]; linarith

/-- **Counterexample 3 for Theorem 4 (Convergent Computable Series Where $Q$ Halts)**: for
$a_0 = 2$ and $a_n = 0$ ($n \ge 1$), the coefficients are computable reals and $S(1) = 2$ converges,
yet $|S_1(1)| = 2 > 1$, so program $Q$ halts at step $N = 1$. -/
theorem counterexample_theorem4_converges_but_halts :
    IsComputableMap Representation.natRep cauchyRepReal
        (((fun n : ℕ ↦ if n = 0 then (2 : ℝ) else 0) : ℕ → ℝ) : ℕ →. ℝ) ∧
      RealSeriesConvergesAtOne (fun n : ℕ ↦ if n = 0 then (2 : ℝ) else 0) ∧
      ProgramQHalts (fun n : ℕ ↦ if n = 0 then (2 : ℝ) else 0) := by
  have hcomp : IsComputableMap Representation.natRep cauchyRepReal
      (((fun n : ℕ ↦ if n = 0 then (2 : ℝ) else 0) : ℕ → ℝ) : ℕ →. ℝ) := by
    convert computable_rat_to_real_seq (Primrec.ite
      (PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const 0))
      (Primrec.const (2 : ℚ)) (Primrec.const (0 : ℚ))).to_comp using 2
    ext n; dsimp; split_ifs <;> norm_num
  have hsum : ∀ N : ℕ, realSeriesPartialSum (fun n : ℕ ↦ if n = 0 then (2 : ℝ) else 0) N = 2 :=
    fun N ↦ by induction N with | zero => simp | succ k ih => simp [realSeriesPartialSum_succ, ih]
  refine ⟨hcomp, ⟨2, tendsto_const_nhds.congr fun N ↦ (hsum N).symm⟩, ⟨1, le_rfl, ?_⟩⟩
  rw [hsum 1]; norm_num

/-- **Standing-Hypothesis Non-Vacuity for Section 4**: there exist genuine computable real power
series (with valid `IsRealSeriesCode` Gödel codes) that converge at $z = 1$ and ones that diverge
at $z = 1$. -/
theorem nonvacuity_section4_computable_real_series :
    (∃ (c : Nat.Partrec.Code) (a : ℕ → ℝ),
      IsRealSeriesCode c a ∧ RealSeriesConvergesAtOne a) ∧
    (∃ (c : Nat.Partrec.Code) (a : ℕ → ℝ),
      IsRealSeriesCode c a ∧ ¬ RealSeriesConvergesAtOne a) :=
  ⟨⟨_, _, (exists_isRealSeriesCode_iff.mpr
      counterexample_theorem4_converges_but_halts.1).choose_spec,
    counterexample_theorem4_converges_but_halts.2.1⟩,
    ⟨_, _, (exists_isRealSeriesCode_iff.mpr isComputableMap_neg_one_pow).choose_spec,
      counterexample_theorem4_diverges_bounded_not_halts.2.1⟩⟩

/-- **Literal Refutation of Theorem 4** (`main.tex`, lines 291–293, `arXiv:2509.16270v1`):
under Section 4's standing assumption that $a : \mathbb{N} \to \mathbb{R}$ is a computable sequence
of real numbers, the claim *"If $S(1)$ diverges, then $Q$ halts"* is false. -/
theorem refute_theorem4_divergent_implies_programQ_halts :
    ¬ (∀ a : ℕ → ℝ,
        IsComputableMap Representation.natRep cauchyRepReal (a : ℕ →. ℝ) →
        ¬ RealSeriesConvergesAtOne a → ProgramQHalts a) := fun h ↦
  counterexample_theorem4_diverges_bounded_not_halts.2.2.2.1
    (h _ counterexample_theorem4_diverges_bounded_not_halts.1
      counterexample_theorem4_diverges_bounded_not_halts.2.1)

/-- **Stronger Refutation of Theorem 4's Proof Claim** (`main.tex`, line 296, `arXiv:2509.16270v1`):
even restricting to divergent computable real power series whose partial sums tend to $+\infty$,
program $Q$'s linear threshold check $|S_N(1)| > N$ need not trigger. -/
theorem refute_theorem4_unbounded_implies_programQ_halts :
    ¬ (∀ a : ℕ → ℝ,
        IsComputableMap Representation.natRep cauchyRepReal (a : ℕ →. ℝ) →
        ¬ RealSeriesConvergesAtOne a →
        Tendsto (realSeriesPartialSum a) atTop atTop →
        ProgramQHalts a) := fun h ↦
  counterexample_theorem4_diverges_unbounded_not_halts.2.2.2
    (h _ counterexample_theorem4_diverges_unbounded_not_halts.1
      counterexample_theorem4_diverges_unbounded_not_halts.2.1
      counterexample_theorem4_diverges_unbounded_not_halts.2.2.1)

/-! ### Section 4.2: Cauchy Criterion and Refutation of Theorem 5 -/

/-- **Theorem 5, Step 1 (Equation (319))**: $S(1)$ converges if and only if
$\forall \epsilon > 0,\ \exists N \in \mathbb{N},\ \forall m, n \ge N$,
$|S_m(1) - S_n(1)| < \epsilon$. -/
theorem realSeriesConvergesAtOne_iff_eps_cauchy {a : ℕ → ℝ} :
    RealSeriesConvergesAtOne a ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
        |realSeriesPartialSum a m - realSeriesPartialSum a n| < ε := by
  rw [realSeriesConvergesAtOne_iff_cauchySeq, Metric.cauchySeq_iff]
  simp only [Real.dist_eq]
  exact ⟨fun h ε hε ↦ (h ε hε).imp fun _ hN _ _ hm hn ↦ hN _ hm _ hn,
    fun h ε hε ↦ (h ε hε).imp fun _ hN _ hm _ hn ↦ hN _ _ hm hn⟩

/-- Dyadic Cauchy characterization of $S(1)$ convergence:
$\forall k \ge 1,\ \exists N \in \mathbb{N},\ \forall m, n \ge N,\ |S_m(1) - S_n(1)| < 2^{-k}$. -/
theorem realSeriesConvergesAtOne_iff_dyadic_cauchy {a : ℕ → ℝ} :
    RealSeriesConvergesAtOne a ↔
      ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
        |realSeriesPartialSum a m - realSeriesPartialSum a n| < (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [realSeriesConvergesAtOne_iff_eps_cauchy]
  refine ⟨fun h k _ ↦ h _ (by positivity), fun h ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
    Tendsto (fun k : ℕ ↦ ((2⁻¹ : ℝ)) ^ k) atTop (𝓝 0)).eventually (gt_mem_nhds hε)).and
    (eventually_ge_atTop 1)).exists
  obtain ⟨N, hN⟩ := h k hk.2
  refine ⟨N, fun m n hm hn ↦ (hN m n hm hn).trans ?_⟩
  simpa [zpow_neg, zpow_natCast, inv_pow] using hk.1

/-- **Theorem 5, Step 2(b) (Literal Bounded Cauchy Check with $N \le k$, lines 337–340)**:
there exists $N \le k$ such that for all $m, n \ge N$ with $m, n \le k$,
$|S_m(1) - S_n(1)| < 2^{-k}$. -/
def step2LiteralCauchyCheck (a : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ N : ℕ, N ≤ k ∧ ∀ m n : ℕ, N ≤ m → m ≤ k → N ≤ n → n ≤ k →
    |realSeriesPartialSum a m - realSeriesPartialSum a n| < (2 : ℝ) ^ (-(k : ℤ))

/-- Literal halting condition of $P_S$ from Theorem 5, Step 2(c) (line 341): halt if for some
$k \ge 1$, no $N \le k$ satisfies Step 2(b). -/
def ProgramPSLiteralHalts (a : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ¬ step2LiteralCauchyCheck a k

/-- **Refutation of Theorem 5, Step 2(b)**: because $N = k \le k$ forces $m = n = k$ and
$|S_k(1) - S_k(1)| = 0 < 2^{-k}$, `step2LiteralCauchyCheck a k` holds for EVERY series `a` and
EVERY `k : ℕ`, so the literal program `ProgramPSLiteralHalts a` never halts on any series. -/
theorem counterexample_theorem5_step2_literal_never_halts (a : ℕ → ℝ) :
    (∀ k : ℕ, step2LiteralCauchyCheck a k) ∧ ¬ ProgramPSLiteralHalts a := by
  have hall : ∀ k : ℕ, step2LiteralCauchyCheck a k := fun k ↦
    ⟨k, le_rfl, fun m n hm1 hm2 hn1 hn2 ↦ by
      rw [le_antisymm hm2 hm1, le_antisymm hn2 hn1, sub_self, abs_zero]; positivity⟩
  exact ⟨hall, fun ⟨k, _, hnot⟩ ↦ hnot (hall k)⟩

/-- Flipped $\{0, 1\}$-valued halting series coefficient $b_{P, x}(n) = 1 - f_{P, x}(n)$: equals
`1` while `P` has not halted on `x` by step `n`, and `0` once `P(x)` has halted. -/
def flippedHaltingSeriesNat (P : Nat.Partrec.Code) (x n : ℕ) : ℕ :=
  if executionTracker P x n = 0 then 1 else 0

/-- Real-valued flipped halting series $b_{P, x}(n) \in \{0, 1\} \subset \mathbb{R}$. -/
def flippedHaltingSeries (P : Nat.Partrec.Code) (x n : ℕ) : ℝ :=
  (flippedHaltingSeriesNat P x n : ℝ)

/-- Joint primitive recursiveness of `flippedHaltingSeriesNat` in `((P, x), n)`. -/
theorem primrec_flippedHaltingSeriesNat_uncurry :
    Primrec (fun p : (Nat.Partrec.Code × ℕ) × ℕ ↦ flippedHaltingSeriesNat p.1.1 p.1.2 p.2) :=
  Primrec.ite (PrimrecRel.comp Primrec.eq primrec_executionTracker (Primrec.const 0))
    (Primrec.const 1) (Primrec.const 0)

/-- Uniform computable code constructor for `flippedHaltingSeries`. -/
theorem exists_flippedHaltingSeriesRealCode :
    ∃ code : Nat.Partrec.Code × ℕ → Nat.Partrec.Code, Computable code ∧
      ∀ px : Nat.Partrec.Code × ℕ,
        IsRealSeriesCode (code px) (flippedHaltingSeries px.1 px.2) := by
  obtain ⟨code, hcomp, hcode⟩ := exists_computable_realSeriesCode_of_rat
    (computable_rat_ofNat.comp primrec_flippedHaltingSeriesNat_uncurry.to_comp).to₂
  exact ⟨code, hcomp, fun px ↦ by convert hcode px using 1; ext n; simp [flippedHaltingSeries]⟩

/-- Uniform computable complex code constructor for `flippedHaltingSeries`. -/
theorem exists_flippedHaltingSeriesComplexCode :
    ∃ code : Nat.Partrec.Code × ℕ → Nat.Partrec.Code, Computable code ∧
      ∀ px : Nat.Partrec.Code × ℕ,
        IsComplexSeriesCode (code px) (fun n : ℕ ↦ (flippedHaltingSeries px.1 px.2 n : ℂ)) := by
  obtain ⟨code, hcomp, hcode⟩ := exists_computable_complexSeriesCode_of_rat
    (computable_rat_ofNat.comp primrec_flippedHaltingSeriesNat_uncurry.to_comp).to₂
  exact ⟨code, hcomp, fun px ↦ by convert hcode px using 1; ext n; simp [flippedHaltingSeries]⟩

/-- The flipped halting series $\sum_{n=0}^{\infty} b_{P, x}(n)$ converges at $z = 1$ if and only
if $P(x)\downarrow$. -/
theorem realSeriesConvergesAtOne_flippedHaltingSeries_iff (P : Nat.Partrec.Code) (x : ℕ) :
    RealSeriesConvergesAtOne (flippedHaltingSeries P x) ↔ ProgramHalts P x := by
  refine ⟨fun hconv ↦ ?_, fun hhalt ↦ ?_⟩
  · by_contra hnhalt
    have hsum : ∀ N : ℕ, realSeriesPartialSum (flippedHaltingSeries P x) N = (N : ℝ) + 1 :=
      fun N ↦ by
      rw [realSeriesPartialSum_def]; simp [flippedHaltingSeries, flippedHaltingSeriesNat,
        programDiverges_iff_forall_executionTracker_eq_zero.mp
          (programDiverges_iff_not_programHalts.mpr hnhalt)]
    obtain ⟨B, hB⟩ := theorem4_converges_partialSums_bounded hconv
    obtain ⟨N, hN⟩ := exists_nat_gt B
    have hle := (hsum N ▸ hB N); rw [abs_of_nonneg (by positivity)] at hle; linarith
  · obtain ⟨n₀, hn₀⟩ := programHalts_iff_exists_forall_ge_executionTracker_eq_one.mp hhalt
    refine ⟨realSeriesPartialSum (flippedHaltingSeries P x) n₀, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop n₀] with N hN
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [realSeriesPartialSum_succ, ← ih]
      simp [flippedHaltingSeries, flippedHaltingSeriesNat, hn₀ (k + 1) (by omega)]

private lemma not_exists_partrec_code_reduction
    {code : Nat.Partrec.Code × ℕ → Nat.Partrec.Code} (hcode_comp : Computable code)
    (T : Nat.Partrec.Code →. Nat.Partrec.Code × ℕ) (hT : Partrec T)
    (hspec : ∀ px : Nat.Partrec.Code × ℕ, ∃ pxOut ∈ T (code px),
      (¬ (px ∈ HaltingProblem) ↔ ProgramHalts pxOut.1 pxOut.2)) : False := by
  have hdom : ∀ px, (T (code px)).Dom := fun px ↦ Part.dom_iff_mem.mpr ⟨_, (hspec px).choose_spec.1⟩
  have hf : Computable (fun px ↦ (T (code px)).get (hdom px)) :=
    (hT.comp hcode_comp).of_eq fun px ↦ (Part.some_get (hdom px)).symm
  refine isOneOneComplete_haltingProblem.isManyOneComplete.not_rePred_not
    (REPred.of_manyOneReducible ⟨_, hf, fun px ↦ ?_⟩ isOneOneComplete_haltingProblem.rePred)
  obtain ⟨pxOut, hmem, hiff⟩ := hspec px
  simpa [mem_haltingProblem_iff, Part.get_eq_of_mem hmem (hdom px)] using hiff

/-- **Partial-Computable Refutation of Theorem 5**: there exists **no** partial computable
reduction `T : Nat.Partrec.Code →. Nat.Partrec.Code × ℕ` (`Partrec T`) that halts on every valid
`IsRealSeriesCode c a` and outputs `(P_S, x_S)` with $S(1)$ converging iff $P_S(x_S)\uparrow$. -/
theorem refute_theorem5_no_partrec_reduction :
    ¬ ∃ T : Nat.Partrec.Code →. Nat.Partrec.Code × ℕ,
      Partrec T ∧
      ∀ (c : Nat.Partrec.Code) (a : ℕ → ℝ),
        IsRealSeriesCode c a →
        ∃ pxOut : Nat.Partrec.Code × ℕ,
          pxOut ∈ T c ∧
          (RealSeriesConvergesAtOne a ↔ ProgramDiverges pxOut.1 pxOut.2) ∧
          (¬ RealSeriesConvergesAtOne a ↔ ProgramHalts pxOut.1 pxOut.2) := by
  rintro ⟨T, hT, hspec⟩
  obtain ⟨code, hcode_comp, hcode⟩ := exists_flippedHaltingSeriesRealCode
  refine not_exists_partrec_code_reduction hcode_comp T hT fun px ↦ ?_
  obtain ⟨pxOut, hmem, _, h2⟩ := hspec (code px) (flippedHaltingSeries px.1 px.2) (hcode px)
  exact ⟨pxOut, hmem, by
    rw [mem_haltingProblem_iff, ← realSeriesConvergesAtOne_flippedHaltingSeries_iff px.1 px.2]
    exact h2⟩

/-- **Literal Refutation of Theorem 5** (`main.tex`, lines 303–309, `arXiv:2509.16270v1`):
there exists **no** computable transformation `T : Nat.Partrec.Code → Nat.Partrec.Code × ℕ` that,
given any valid code `c` for a computable real power series `a`, produces a program and input
`(P_S, x_S)` such that $S(1)$ converges iff $P_S(x_S)\uparrow$ and $S(1)$ diverges iff
$P_S(x_S)\downarrow$. -/
theorem refute_theorem5_no_computable_reduction :
    ¬ ∃ T : Nat.Partrec.Code → Nat.Partrec.Code × ℕ,
      Computable T ∧
      ∀ (c : Nat.Partrec.Code) (a : ℕ → ℝ),
        IsRealSeriesCode c a →
        (RealSeriesConvergesAtOne a ↔ ProgramDiverges (T c).1 (T c).2) ∧
        (¬ RealSeriesConvergesAtOne a ↔ ProgramHalts (T c).1 (T c).2) := fun ⟨T, hT, hspec⟩ ↦
  refute_theorem5_no_partrec_reduction
    ⟨(T : _ →. _), hT.partrec, fun c a hc ↦ ⟨T c, Part.mem_some _, hspec c a hc⟩⟩

/-- **Opposite-Polarity Refutation of Theorem 5**: reversing the halting polarity does not repair
Theorem 5 either—there exists no computable transformation `T` mapping every valid computable real
power series code `c` for `a` to `(P_S, x_S)` halting iff $S(1)$ converges. -/
theorem refute_theorem5_opposite_polarity :
    ¬ ∃ T : Nat.Partrec.Code → Nat.Partrec.Code × ℕ,
      Computable T ∧
      ∀ (c : Nat.Partrec.Code) (a : ℕ → ℝ),
        IsRealSeriesCode c a →
        (RealSeriesConvergesAtOne a ↔ ProgramHalts (T c).1 (T c).2) := by
  rintro ⟨T, hT, hspec⟩
  obtain ⟨code, hcode_comp, hcode⟩ := exists_haltingSeriesRealCode
  refine not_exists_partrec_code_reduction hcode_comp (T : _ →. _) hT.partrec fun px ↦
    ⟨T (code px), Part.mem_some _, ?_⟩
  rw [mem_haltingProblem_iff, ← programDiverges_iff_not_programHalts,
    ← corollary1_converges_at_one_iff_programDiverges px.1 px.2,
    show haltingSeriesCoeff px.1 px.2 = fun n ↦ ((haltingSeriesCoeffNat px.1 px.2 n : ℝ) : ℂ) by
      ext n; simp [haltingSeriesCoeff_def],
    ← realSeriesConvergesAtOne_iff_powerSeriesConvergesAt_one]
  exact hspec (code px) _ (hcode px)

/-- **Partial-Computable Complex Refutation of Theorem 5**: the same impossibility holds for
partial computable functions `T : Nat.Partrec.Code →. Nat.Partrec.Code × ℕ` required to halt only
on valid `IsComplexSeriesCode c a`. -/
theorem refute_theorem5_no_partrec_reduction_complex :
    ¬ ∃ T : Nat.Partrec.Code →. Nat.Partrec.Code × ℕ,
      Partrec T ∧
      ∀ (c : Nat.Partrec.Code) (a : ℕ → ℂ),
        IsComplexSeriesCode c a →
        ∃ pxOut : Nat.Partrec.Code × ℕ,
          pxOut ∈ T c ∧
          (PowerSeriesConvergesAt a 1 ↔ ProgramDiverges pxOut.1 pxOut.2) ∧
          (¬ PowerSeriesConvergesAt a 1 ↔ ProgramHalts pxOut.1 pxOut.2) := by
  rintro ⟨T, hT, hspec⟩
  obtain ⟨code, hcode_comp, hcode⟩ := exists_flippedHaltingSeriesComplexCode
  refine not_exists_partrec_code_reduction hcode_comp T hT fun px ↦ ?_
  obtain ⟨pxOut, hmem, _, h2⟩ := hspec (code px) _ (hcode px)
  exact ⟨pxOut, hmem, by
    rw [mem_haltingProblem_iff, ← realSeriesConvergesAtOne_flippedHaltingSeries_iff px.1 px.2,
      realSeriesConvergesAtOne_iff_powerSeriesConvergesAt_one]
    exact h2⟩

/-- **Complex-Coefficient Refutation of Theorem 5**: the same impossibility holds for computable
complex power series codes `IsComplexSeriesCode`. -/
theorem refute_theorem5_no_computable_reduction_complex :
    ¬ ∃ T : Nat.Partrec.Code → Nat.Partrec.Code × ℕ,
      Computable T ∧
      ∀ (c : Nat.Partrec.Code) (a : ℕ → ℂ),
        IsComplexSeriesCode c a →
        (PowerSeriesConvergesAt a 1 ↔ ProgramDiverges (T c).1 (T c).2) ∧
        (¬ PowerSeriesConvergesAt a 1 ↔ ProgramHalts (T c).1 (T c).2) := fun ⟨T, hT, hspec⟩ ↦
  refute_theorem5_no_partrec_reduction_complex
    ⟨(T : _ →. _), hT.partrec, fun c a hc ↦ ⟨T c, Part.mem_some _, hspec c a hc⟩⟩

private abbrev ratCode : ℚ → ℕ := ratEncode
private abbrev ratDecode : ℕ → ℚ := Denumerable.ofNat ℚ
private def evalnApproxRat (c : Nat.Partrec.Code) (t n ℓ : ℕ) : ℚ :=
  ratDecode ((Nat.Partrec.Code.evaln t c (Nat.pair n ℓ)).getD 0)

private def evalnAllHalted (c : Nat.Partrec.Code) (t ℓ : ℕ) : ℕ → Bool
  | 0 => (Nat.Partrec.Code.evaln t c (Nat.pair 0 ℓ)).isSome
  | k + 1 => evalnAllHalted c t ℓ k && (Nat.Partrec.Code.evaln t c (Nat.pair (k + 1) ℓ)).isSome

private def evalnPartialSum (c : Nat.Partrec.Code) (t ℓ : ℕ) : ℕ → ℚ
  | 0 => evalnApproxRat c t 0 ℓ
  | k + 1 => evalnPartialSum c t ℓ k + evalnApproxRat c t (k + 1) ℓ

private def programQWitness (c : Nat.Partrec.Code) (w : ℕ) : Prop :=
  1 ≤ w.unpair.1 ∧
    evalnAllHalted c w.unpair.2.unpair.2 (w.unpair.2.unpair.1 + w.unpair.1 + 2) w.unpair.1 = true ∧
    (w.unpair.1 : ℚ) + ((2 : ℚ)⁻¹) ^ w.unpair.2.unpair.1 <
      |evalnPartialSum c w.unpair.2.unpair.2 (w.unpair.2.unpair.1 + w.unpair.1 + 2) w.unpair.1|

private lemma computablePred_programQWitness :
    ComputablePred (fun p : Nat.Partrec.Code × ℕ ↦ programQWitness p.1 p.2) := by
  classical
  have hevaln : Primrec (fun q : (Nat.Partrec.Code × ℕ) × (ℕ × ℕ) ↦
      Nat.Partrec.Code.evaln q.1.2 q.1.1 (Nat.pair q.2.1 q.2.2)) :=
    Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.snd.comp Primrec.fst).pair (Primrec.fst.comp Primrec.fst)).pair
        (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
  have hstep : Primrec (fun q : (Nat.Partrec.Code × ℕ) × (ℕ × ℕ) ↦
      (Nat.Partrec.Code.evaln q.1.2 q.1.1 (Nat.pair q.2.1 q.2.2)).isSome) :=
    Primrec.option_isSome.comp hevaln
  have hall : Primrec (fun q : (Nat.Partrec.Code × ℕ) × (ℕ × ℕ) ↦
      evalnAllHalted q.1.1 q.1.2 q.2.2 q.2.1) := by
    have hp0 : Primrec (fun q : (Nat.Partrec.Code × ℕ) × (ℕ × ℕ) ↦ (q.1, (0, q.2.2))) :=
      Primrec.fst.pair ((Primrec.const (0 : ℕ)).pair (Primrec.snd.comp Primrec.snd))
    have hs : Primrec (fun r : ((Nat.Partrec.Code × ℕ) × (ℕ × ℕ)) × (ℕ × Bool) ↦
        r.2.2 && (Nat.Partrec.Code.evaln r.1.1.2 r.1.1.1 (Nat.pair (r.2.1 + 1) r.1.2.2)).isSome) :=
      Primrec.and.comp (Primrec.snd.comp Primrec.snd) (hstep.comp
        ((Primrec.fst.comp Primrec.fst).pair
          ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
    exact ((Primrec.nat_rec (hstep.comp hp0) hs.to₂).comp
      Primrec.id (Primrec.fst.comp Primrec.snd)).of_eq fun q ↦ by
        induction q.2.1 with | zero => rfl | succ k ih =>
          simp only [evalnAllHalted]; exact congrArg (· && _) ih
  have hratCode : Computable ratCode := Computable.encode
  have hratDecode : Computable ratDecode := Computable.ofNat ℚ
  have happrox : Computable (fun q : (Nat.Partrec.Code × ℕ) × (ℕ × ℕ) ↦
      evalnApproxRat q.1.1 q.1.2 q.2.1 q.2.2) :=
    hratDecode.comp (Primrec.option_getD.comp hevaln (Primrec.const (0 : ℕ))).to_comp
  let sumCode : (Nat.Partrec.Code × ℕ) × (ℕ × ℕ) → ℕ := fun q ↦
    Nat.rec (motive := fun _ ↦ ℕ) (ratCode (evalnApproxRat q.1.1 q.1.2 0 q.2.2))
      (fun k acc ↦ ratCode (ratDecode acc + evalnApproxRat q.1.1 q.1.2 (k + 1) q.2.2)) q.2.1
  have hsumCode : Computable sumCode := by
    have hf0 : Computable (fun q : (Nat.Partrec.Code × ℕ) × (ℕ × ℕ) ↦ (q.1, (0, q.2.2))) :=
      Computable.fst.pair ((Computable.const (0 : ℕ)).pair (Computable.snd.comp Computable.snd))
    have hnext : Computable (fun r : ((Nat.Partrec.Code × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) ↦
        (r.1.1, (r.2.1 + 1, r.1.2.2))) :=
      (Computable.fst.comp Computable.fst).pair
        ((Computable.succ.comp (Computable.fst.comp Computable.snd)).pair
          (Computable.snd.comp (Computable.snd.comp Computable.fst)))
    exact Computable.nat_rec (Computable.fst.comp Computable.snd)
      (hratCode.comp (happrox.comp hf0))
      (hratCode.comp (computable_rat_add.comp
        (hratDecode.comp (Computable.snd.comp Computable.snd)) (happrox.comp hnext))).to₂
  have hsum_eq : ∀ q : (Nat.Partrec.Code × ℕ) × (ℕ × ℕ),
      sumCode q = ratCode (evalnPartialSum q.1.1 q.1.2 q.2.2 q.2.1) := by
    intro ⟨⟨c, t⟩, ⟨N, ℓ⟩⟩
    induction N with
    | zero => rfl
    | succ k ih =>
      change ratCode (ratDecode (sumCode ((c, t), (k, ℓ))) + evalnApproxRat c t (k + 1) ℓ) = _
      rw [ih]; dsimp only [ratCode, ratDecode]; rw [Denumerable.ofNat_encode]; rfl
  have hN : Computable (fun p : Nat.Partrec.Code × ℕ ↦ p.2.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hm : Computable (fun p : Nat.Partrec.Code × ℕ ↦ p.2.unpair.2.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp
      (Computable.unpair.comp Computable.snd)))
  have ht : Computable (fun p : Nat.Partrec.Code × ℕ ↦ p.2.unpair.2.unpair.2) :=
    Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp
      (Computable.unpair.comp Computable.snd)))
  have hunpack : Computable (fun p : Nat.Partrec.Code × ℕ ↦
      ((p.1, p.2.unpair.2.unpair.2),
        (p.2.unpair.1, p.2.unpair.2.unpair.1 + p.2.unpair.1 + 2))) :=
    (Computable.fst.pair ht).pair
      (hN.pair (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hm hN)
        (Computable.const (2 : ℕ))))
  have hsum : Computable (fun p : Nat.Partrec.Code × ℕ ↦
      evalnPartialSum p.1 p.2.unpair.2.unpair.2
        (p.2.unpair.2.unpair.1 + p.2.unpair.1 + 2) p.2.unpair.1) :=
    (hratDecode.comp (hsumCode.comp hunpack)).of_eq fun p ↦ by
      rw [hsum_eq]; dsimp only [ratCode, ratDecode]; rw [Denumerable.ofNat_encode]
  exact ((PrimrecRel.comp Primrec.nat_le
      (Primrec.const (1 : ℕ)) Primrec.id).computablePred.decide.comp hN).computablePred.and
    (((PrimrecRel.comp Primrec.eq hall (Primrec.const true)).computablePred.decide.comp
      hunpack).computablePred.and (computablePred_rat_lt.decide.comp
      ((computable_rat_add.comp (computable_rat_ofNat.comp hN)
        (computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) hm)).pair
        (computable_rat_abs.comp hsum))).computablePred)

private lemma abs_realSeriesPartialSum_sub_evalnPartialSum_lt
    {c : Nat.Partrec.Code} {a : ℕ → ℝ} (hc : IsRealSeriesCode c a)
    {t N m : ℕ} (hhalt : evalnAllHalted c t (m + N + 2) N = true) :
    |realSeriesPartialSum a N - (evalnPartialSum c t (m + N + 2) N : ℝ)| <
      (2 : ℝ) ^ (-(m : ℤ)) := by
  have hterm : ∀ k : ℕ, (Nat.Partrec.Code.evaln t c (Nat.pair k (m + N + 2))).isSome = true →
      |a k - (evalnApproxRat c t k (m + N + 2) : ℝ)| ≤ (2 : ℝ) ^ (-((m + N + 2 : ℕ) : ℤ)) := by
    intro k hsome
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨q, hq, hbq⟩ := isRealSeriesCode_iff.mp hc k (m + N + 2)
    have hyq : y = ratEncode q := Part.some_inj.mp
      ((Part.eq_some_iff.mpr (Nat.Partrec.Code.evaln_sound hy)).symm.trans hq)
    have happrox : evalnApproxRat c t k (m + N + 2) = q := by
      dsimp [evalnApproxRat, ratDecode]
      rw [hy, hyq, Option.getD_some]
      exact Denumerable.ofNat_encode q
    rwa [happrox]
  have hstep : ∀ k : ℕ, evalnAllHalted c t (m + N + 2) k = true →
      |realSeriesPartialSum a k - (evalnPartialSum c t (m + N + 2) k : ℝ)| ≤
        ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((m + N + 2 : ℕ) : ℤ)) := by
    intro k hk
    induction k with
    | zero => simpa [realSeriesPartialSum_zero, evalnPartialSum] using hterm 0 hk
    | succ k ih =>
      simp only [evalnAllHalted, Bool.and_eq_true] at hk
      rw [realSeriesPartialSum_succ]; simp only [evalnPartialSum, Rat.cast_add]
      have htri := abs_add_le (realSeriesPartialSum a k - (evalnPartialSum c t (m + N + 2) k : ℝ))
        (a (k + 1) - (evalnApproxRat c t (k + 1) (m + N + 2) : ℝ))
      rw [sub_add_sub_comm] at htri
      have h1 := ih hk.1; have h2 := hterm (k + 1) hk.2; push_cast at h1 h2 ⊢; linarith
  have hmul := mul_lt_mul_of_pos_right
    (by exact_mod_cast (Nat.lt_succ_self (N + 1)).trans_le Nat.lt_two_pow_self.le :
      ((N + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (N + 2 : ℤ))
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-((m + N + 2 : ℕ) : ℤ)))
  have hexp : (2 : ℝ) ^ (N + 2 : ℤ) * (2 : ℝ) ^ (-((m + N + 2 : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-(m : ℤ)) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; omega
  exact (hstep N hhalt).trans_lt (hmul.trans_eq hexp)

private lemma exists_evalnAllHalted {c : Nat.Partrec.Code} {a : ℕ → ℝ}
    (hc : IsRealSeriesCode c a) (ℓ N : ℕ) : ∃ t : ℕ, evalnAllHalted c t ℓ N = true := by
  have hmono : ∀ t₁ t₂ j : ℕ, evalnAllHalted c t₁ ℓ j = true →
      evalnAllHalted c (max t₁ t₂) ℓ j = true := fun t₁ t₂ j ↦ by
    induction j with
    | zero => exact fun hj ↦ Option.isSome_iff_exists.mpr ⟨_, Nat.Partrec.Code.evaln_mono
        (le_max_left _ _) (Option.isSome_iff_exists.mp hj).choose_spec⟩
    | succ j ih =>
      simp only [evalnAllHalted, Bool.and_eq_true]; rintro ⟨h1, h2⟩
      exact ⟨ih h1, Option.isSome_iff_exists.mpr ⟨_, Nat.Partrec.Code.evaln_mono
        (le_max_left _ _) (Option.isSome_iff_exists.mp h2).choose_spec⟩⟩
  induction N with
  | zero =>
    obtain ⟨q, hq, _⟩ := isRealSeriesCode_iff.mp hc 0 ℓ
    obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp (Part.eq_some_iff.mp hq)
    exact ⟨t, Option.isSome_iff_exists.mpr ⟨ratEncode q, ht⟩⟩
  | succ k ih =>
    obtain ⟨t₁, ht₁⟩ := ih; obtain ⟨q, hq, _⟩ := isRealSeriesCode_iff.mp hc (k + 1) ℓ
    obtain ⟨t₂, ht₂⟩ := Nat.Partrec.Code.evaln_complete.mp (Part.eq_some_iff.mp hq)
    refine ⟨max t₁ t₂, ?_⟩; simp only [evalnAllHalted, Bool.and_eq_true]
    exact ⟨hmono t₁ t₂ k ht₁, Option.isSome_iff_exists.mpr
      ⟨ratEncode q, Nat.Partrec.Code.evaln_mono (le_max_right _ _) ht₂⟩⟩

/-- Uniform computable builder for program $Q$: constructs a total computable map
`makeQ : Nat.Partrec.Code → Nat.Partrec.Code` such that for every valid `IsRealSeriesCode c a`,
`makeQ c` halts on `0` if and only if `ProgramQHalts a` (`∃ N ≥ 1, |S_N(1)| > N`). -/
theorem exists_computable_programQ_code :
    ∃ makeQ : Nat.Partrec.Code → Nat.Partrec.Code,
      Computable makeQ ∧
      ∀ (c : Nat.Partrec.Code) (a : ℕ → ℝ),
        IsRealSeriesCode c a →
        (ProgramHalts (makeQ c) 0 ↔ ProgramQHalts a) := by
  classical
  let search : Nat.Partrec.Code →. ℕ := fun c ↦
    Nat.rfind (fun w ↦ Part.some (decide (programQWitness c w)))
  obtain ⟨u, hu⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp
    ((Partrec.rfind computablePred_programQWitness.decide.partrec.to₂).comp
      (primrec_programDecode.to_comp.comp (Computable.fst.comp Computable.unpair))))
  refine ⟨fun c ↦ Nat.Partrec.Code.curry u (programEncode c),
    Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const u) primrec_programEncode.to_comp,
    fun c a hc ↦ ?_⟩
  rw [programHalts_iff, Nat.Partrec.Code.eval_curry,
    show u.eval (Nat.pair (programEncode c) 0) = search c by
      simpa [programDecode_programEncode] using congrFun hu (Nat.pair (programEncode c) 0)]
  refine ⟨fun hdom ↦ ?_, fun ⟨N, hN1, hNlt⟩ ↦ ?_⟩
  · obtain ⟨hN1, hhalt, hq⟩ := of_decide_eq_true
      (by simpa using (Nat.mem_rfind.mp (Part.get_mem hdom)).1 :
        decide (programQWitness c ((search c).get hdom)) = true)
    set w := (search c).get hdom
    set S : ℝ := (evalnPartialSum c w.unpair.2.unpair.2
      (w.unpair.2.unpair.1 + w.unpair.1 + 2) w.unpair.1 : ℝ)
    have herr := abs_realSeriesPartialSum_sub_evalnPartialSum_lt hc hhalt
    have hqR : (w.unpair.1 : ℝ) + (2 : ℝ) ^ (-(w.unpair.2.unpair.1 : ℤ)) < |S| := by
      simpa [Rat.cast_abs, zpow_neg, zpow_natCast, inv_pow] using (Rat.cast_lt (K := ℝ)).mpr hq
    have htri := abs_sub_abs_le_abs_sub S (realSeriesPartialSum a w.unpair.1)
    rw [abs_sub_comm] at htri; exact ⟨w.unpair.1, hN1, by linarith⟩
  · have htend : Tendsto (fun m : ℕ ↦ (2 : ℝ) * ((2⁻¹ : ℝ)) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
        Tendsto (fun m : ℕ ↦ ((2⁻¹ : ℝ)) ^ m) atTop (𝓝 0)).const_mul (2 : ℝ)
    obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds (sub_pos.mpr hNlt))).exists
    obtain ⟨t, hhalt⟩ := exists_evalnAllHalted hc (m + N + 2) N
    set S : ℝ := (evalnPartialSum c t (m + N + 2) N : ℝ)
    have herr := abs_realSeriesPartialSum_sub_evalnPartialSum_lt hc hhalt
    have htri := abs_add_le S (realSeriesPartialSum a N - S); rw [add_sub_cancel] at htri
    have hm' : 2 * (2 : ℝ) ^ (-(m : ℤ)) < |realSeriesPartialSum a N| - (N : ℝ) := by
      simpa [zpow_neg, zpow_natCast, inv_pow] using hm
    have hqQ : (N : ℚ) + ((2 : ℚ)⁻¹) ^ m < |evalnPartialSum c t (m + N + 2) N| := by
      refine (Rat.cast_lt (K := ℝ)).mp ?_
      rw [Rat.cast_abs]; push_cast; rw [inv_pow, ← zpow_natCast, ← zpow_neg]; linarith
    exact Nat.rfind_dom.mpr ⟨Nat.pair N (Nat.pair m t), ⟨Part.mem_some_iff.mpr ((decide_eq_true
      (p := programQWitness c (Nat.pair N (Nat.pair m t)))
      ⟨by simpa using hN1, by simpa using hhalt, by simpa using hqQ⟩).symm), fun {_} _ ↦ trivial⟩⟩

/-- Valid half of Theorem 4 (`main.tex`, line 293): there exists a computable real power series
(the zero series `a n = 0`) that converges at $z = 1$ and for which program $Q$ does not halt. -/
theorem theorem4_converges_may_not_halt :
    ∃ (c : Nat.Partrec.Code) (a : ℕ → ℝ),
      IsRealSeriesCode c a ∧ RealSeriesConvergesAtOne a ∧ ¬ ProgramQHalts a := by
  obtain ⟨c, _, hc⟩ := exists_computable_realSeriesCode_of_rat
    (α := Unit) (f := fun _ _ ↦ (0 : ℚ)) (Computable.const (0 : ℚ)).to₂
  exact ⟨c (), fun _ ↦ 0, by simpa using hc (),
    ⟨0, tendsto_const_nhds.congr fun _ ↦ by simp [realSeriesPartialSum_def]⟩,
    not_programQHalts_of_le_id fun _ _ ↦ by simp [realSeriesPartialSum_def]⟩

/-- **Program-Level Refutation of Theorem 4**: there is no map `makeQ` taking valid real series
codes `c` to programs `makeQ c` whose halting on `0` characterizes `ProgramQHalts a` and halts
whenever $S(1)$ diverges. -/
theorem refute_theorem4_program_form :
    ¬ ∃ makeQ : Nat.Partrec.Code → Nat.Partrec.Code,
      (∀ (c : Nat.Partrec.Code) (a : ℕ → ℝ),
        IsRealSeriesCode c a → (ProgramHalts (makeQ c) 0 ↔ ProgramQHalts a)) ∧
      (∀ (c : Nat.Partrec.Code) (a : ℕ → ℝ),
        IsRealSeriesCode c a → ¬ RealSeriesConvergesAtOne a → ProgramHalts (makeQ c) 0) := by
  rintro ⟨_, hiff, hdiv⟩
  obtain ⟨c, hc⟩ := exists_isRealSeriesCode_iff.mpr isComputableMap_neg_one_pow
  exact counterexample_theorem4_diverges_bounded_not_halts.2.2.2.1
    ((hiff c _ hc).mp (hdiv c _ hc counterexample_theorem4_diverges_bounded_not_halts.2.1))

end Papers.arxiv_2509_16270

end
