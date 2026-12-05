module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Tutberidze, "Maximal operators of $T$
   means with respect to the Vilenkin system", arXiv:2509.19321 (v1),
   https://arxiv.org/abs/2509.19321. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19321.Defs
public import Papers.arxiv_2509_19321.Divergence
public import Papers.arxiv_2509_19321.Interpolation

/-!
# Maximal Operator Bounds and Almost-Everywhere Convergence for Monotone $T$ Means

This module formalizes the boundedness and almost-everywhere convergence results of Giorgi
Tutberidze, *Maximal operators of $T$ means with respect to the Vilenkin system*
(`arXiv:2509.19321v1`), using only standard Lean axioms:

- Concrete counterexample (`eq_2b_literal_counterexample`) to the literal Abel identity
  `\label{2b}`.
- Pointwise maximal majorizations `(7)` and `(18)`:
  `tMaximal_le_fejerMaximal`, `tMaximalFun_le_fejerMaximal`, and
  `tMaximal_le_const_mul_fejerMaximal`.
- Theorems 1 and 2 (`theorem1_part_a`, `theorem1`, `theorem2_part_a`, `theorem2`) and
  Corollaries 0 and 4 (`corollary0_bounded`, `corollary0`, `corollary0_invCesaroPaper`,
  `corollary4_bounded`, `corollary4`, `corollary4_clamped`).
- Counterexample (`corollary2_counterexample_summable`) to literal Corollary 2
  for summable weights, sharp repaired Corollary 2 (`corollary2`) under
  `\lim_{n \to \infty} Q_n = \infty`, and Corollaries 1, 5, and 6 (`corollary1`,
  `corollary1_invCesaroPaper`, `corollary5`, `corollary6`, `corollary6_clamped`).
- Concrete non-vacuity witness (`standing_hypotheses_nonvacuous`) on the Walsh group.
-/

public section

open Filter MeasureTheory Set PaperLib.Vilenkin
open Vilenkin hiding eWeakLpNorm
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2509_19321

/-! ### Section 1: Literal equation `(2b)` counterexample and pointwise majorizations -/

/-- Counterexample to the literal Abel identity `\label{2b}` (`G.Tuttberidze.tex:298`): for
`q := fun _ ↦ 1` and `n = 2`, the right-hand side evaluates to `1` while `Q_2 = 2`. -/
theorem eq_2b_literal_counterexample :
    let q : ℕ → ℝ := fun _ ↦ 1
    let n : ℕ := 2
    (∑ j ∈ Finset.range (n - 1), (q j - q (j + 1)) * (j : ℝ)) +
        q (n - 1) * ((n - 1 : ℕ) : ℝ) = 1 ∧
      sumWeight q n = 2 ∧
      (∑ j ∈ Finset.range (n - 1), (q j - q (j + 1)) * (j : ℝ)) +
        q (n - 1) * ((n - 1 : ℕ) : ℝ) ≠ sumWeight q n := by
  dsimp only
  simp [sumWeight_def]

private lemma tMaximal_le_of_abel_bound {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {q : ℕ → ℝ}
    (hq_nonneg : ∀ k, 0 ≤ q k) {K : ℝ} (hK : 0 < K)
    (habel : ∀ n : ℕ, 1 ≤ n →
      sumWeight q n = 0 ∨
        (0 < sumWeight q n ∧
          (sumWeight q n)⁻¹ *
            ((∑ j ∈ Finset.range (n - 1), |q j - q (j + 1)| * ((j + 1 : ℕ) : ℝ)) +
              q (n - 1) * (n : ℝ)) ≤ K))
    (f : ℕ → Group m → ℂ) (x : Group m) :
    tMaximal m hm q f x ≤ ENNReal.ofReal K * fejerMaximal m hm f x := by
  by_cases htop : fejerMaximal m hm f x = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hK).ne']; exact le_top
  · set B : ℝ := (fejerMaximal m hm f x).toReal
    have hB_nn : 0 ≤ B := ENNReal.toReal_nonneg
    have hfejer_le : ∀ k : ℕ, ‖martingaleFejerMean m hm k f x‖ ≤ B := fun k ↦ by
      have h1 : ‖martingaleFejerMean m hm k f x‖ₑ ≤ ENNReal.ofReal B := by
        rw [ENNReal.ofReal_toReal htop, fejerMaximal_def]
        exact le_iSup (fun j : ℕ ↦ ‖martingaleFejerMean m hm j f x‖ₑ) k
      rw [← ofReal_norm] at h1
      exact (ENNReal.ofReal_le_ofReal_iff hB_nn).1 h1
    rw [tMaximal_def]
    refine iSup_le fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
      rcases habel n hn with hQ0 | ⟨hQ_pos, hbd⟩
      · simp [martingaleTMean_def, hQ0]
      · have hnorm : ‖martingaleTMean m hm q n f x‖ ≤ K * B := by
          rw [martingaleTMean_abel m hm q hn f x, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hQ_pos.le]
          have h1 :
              ‖∑ j ∈ Finset.range (n - 1),
                  ((q j - q (j + 1) : ℝ) : ℂ) * ((j + 1 : ℕ) : ℂ) *
                    martingaleFejerMean m hm (j + 1) f x‖ ≤
                ∑ j ∈ Finset.range (n - 1), |q j - q (j + 1)| * ((j + 1 : ℕ) : ℝ) * B := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (hfejer_le (j + 1)) (by positivity)
          have h2 :
              ‖(q (n - 1) : ℂ) * (n : ℂ) * martingaleFejerMean m hm n f x‖ ≤
                q (n - 1) * (n : ℝ) * B := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq_nonneg (n - 1)),
              Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (hfejer_le n)
              (mul_nonneg (hq_nonneg (n - 1)) (Nat.cast_nonneg n))
          have hsum := (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by
            rw [← Finset.sum_mul, ← add_mul]))
          calc (sumWeight q n)⁻¹ * _
              ≤ (sumWeight q n)⁻¹ *
                  (((∑ j ∈ Finset.range (n - 1), |q j - q (j + 1)| * ((j + 1 : ℕ) : ℝ)) +
                    q (n - 1) * (n : ℝ)) * B) :=
                mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hQ_pos.le)
            _ = ((sumWeight q n)⁻¹ *
                  ((∑ j ∈ Finset.range (n - 1), |q j - q (j + 1)| * ((j + 1 : ℕ) : ℝ)) +
                    q (n - 1) * (n : ℝ))) * B := (mul_assoc ..).symm
            _ ≤ K * B := mul_le_mul_of_nonneg_right hbd hB_nn
        rw [← ofReal_norm, ← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hK.le]
        exact ENNReal.ofReal_le_ofReal hnorm

/-- Pointwise maximal majorization `(7)` (`\label{12aaaa}`, `G.Tuttberidze.tex:492`): for a
non-increasing non-negative sequence `q` with `0 < q 0`, `T^* f(x) ≤ σ^* f(x)`. -/
theorem tMaximal_le_fejerMaximal {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {q : ℕ → ℝ}
    (hq_anti : Antitone q) (hq_nonneg : ∀ k, 0 ≤ q k) (hq0 : 0 < q 0)
    (f : ℕ → Group m → ℂ) (x : Group m) :
    tMaximal m hm q f x ≤ fejerMaximal m hm f x := by
  have h := tMaximal_le_of_abel_bound hm hq_nonneg (K := 1) one_pos (fun n hn ↦ ?_) f x
  · simpa using h
  · have hQ_pos : 0 < sumWeight q n := sumWeight_pos_of_pos_zero hq_nonneg hq0 hn
    refine Or.inr ⟨hQ_pos, ?_⟩
    have habs :
        ∑ j ∈ Finset.range (n - 1), |q j - q (j + 1)| * ((j + 1 : ℕ) : ℝ) =
          ∑ j ∈ Finset.range (n - 1), (q j - q (j + 1)) * ((j + 1 : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [abs_of_nonneg (sub_nonneg.2 (hq_anti (Nat.le_succ j)))]
    rw [habs, ← sumWeight_abel q hn, inv_mul_cancel₀ hQ_pos.ne']

/-- Pointwise maximal majorization for integrable functions `f : Group m → ℂ` and non-increasing
weights `q`. -/
theorem tMaximalFun_le_fejerMaximal {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {q : ℕ → ℝ}
    (hq_anti : Antitone q) (hq_nonneg : ∀ k, 0 ≤ q k) (hq0 : 0 < q 0)
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) (x : Group m) :
    tMaximalFun m hm q f x ≤ fejerMaximal m hm (fun n ↦ partialSum m hm (radix m n) f) x := by
  rw [← tMaximal_partialSum_radix hm q hf x]
  exact tMaximal_le_fejerMaximal hm hq_anti hq_nonneg hq0 _ x

/-- Pointwise maximal majorization `(18)` (`\label{12aaaaa}`, `G.Tuttberidze.tex:686`): for a
non-decreasing non-negative sequence `q` with `q_{n - 1} / Q_n ≤ C / n` (`n ≥ 1`),
`T^* f(x) ≤ 2 C σ^* f(x)`. -/
theorem tMaximal_le_const_mul_fejerMaximal {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {q : ℕ → ℝ}
    (hq_mono : Monotone q) (hq_nonneg : ∀ k, 0 ≤ q k) {C : ℝ} (hC : 0 < C)
    (hcond : ∀ n : ℕ, 1 ≤ n → q (n - 1) / sumWeight q n ≤ C / (n : ℝ))
    (f : ℕ → Group m → ℂ) (x : Group m) :
    tMaximal m hm q f x ≤ ENNReal.ofReal (2 * C) * fejerMaximal m hm f x := by
  refine tMaximal_le_of_abel_bound hm hq_nonneg (K := 2 * C) (by positivity) (fun n hn ↦ ?_) f x
  have hQ_nn : 0 ≤ sumWeight q n := by
    rw [sumWeight_def]; exact Finset.sum_nonneg fun k _ ↦ hq_nonneg k
  rcases eq_or_lt_of_le hQ_nn with hQ0 | hQ_pos
  · exact Or.inl hQ0.symm
  · refine Or.inr ⟨hQ_pos, ?_⟩
    have hneg :
        ∑ j ∈ Finset.range (n - 1), |q j - q (j + 1)| * ((j + 1 : ℕ) : ℝ) =
          -(∑ j ∈ Finset.range (n - 1), (q j - q (j + 1)) * ((j + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hq_mono (Nat.le_succ j)))]; ring
    have hcoeff :
        (∑ j ∈ Finset.range (n - 1), |q j - q (j + 1)| * ((j + 1 : ℕ) : ℝ)) +
            q (n - 1) * (n : ℝ) ≤
          2 * q (n - 1) * (n : ℝ) := by linarith [sumWeight_abel q hn]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hmul := mul_le_mul_of_nonneg_left (hcond n hn) (by positivity : 0 ≤ 2 * (n : ℝ))
    have hL : 2 * (n : ℝ) * (q (n - 1) / sumWeight q n) =
        (sumWeight q n)⁻¹ * (2 * q (n - 1) * (n : ℝ)) := by field_simp [hQ_pos.ne']
    have hR : 2 * (n : ℝ) * (C / (n : ℝ)) = 2 * C := by field_simp [hn_pos.ne']
    exact (mul_le_mul_of_nonneg_left hcoeff (inv_nonneg.2 hQ_pos.le)).trans (by linarith)

/-! ### Section 2: Theorems 1 and 2 and Corollaries 0 and 4 -/

/-- Theorem 1 a) (`\label{theorem1}`, `G.Tuttberidze.tex:388-391`): for a bounded Vilenkin group
and a non-increasing non-negative sequence `q` with `0 < q 0`, `T^*` is bounded from
`H_{1/2}(G_m)` to `weak-L_{1/2}(G_m)`. -/
theorem theorem1_part_a {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {q : ℕ → ℝ} (hq_anti : Antitone q) (hq_nonneg : ∀ k, 0 ≤ q k) (hq0 : 0 < q 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ},
      MemMartingaleHardy m hm (1 / 2) f →
        Vilenkin.eWeakLpNorm m hm (1 / 2) (tMaximal m hm q f) ≤
          C * eMartingaleHardyNorm m hm (1 / 2) f := by
  obtain ⟨C, hC_lt, hC⟩ := theoremW1_weisz hm hbdd
  exact ⟨C, hC_lt, fun {f} hf ↦ (Vilenkin.eWeakLpNorm_mono hm (by norm_num)
    (tMaximal_le_fejerMaximal hm hq_anti hq_nonneg hq0 f)).trans (hC hf)⟩

/-- Theorem 1 (`\label{theorem1}`, `G.Tuttberidze.tex:388-404`), combining Part a)
(`(H_{1/2}, weak-L_{1/2})` boundedness) and the sharp repaired Part b) (`(H_p, weak-L_p)`
unboundedness for `0 < p < 1 / 2`). -/
theorem theorem1 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {q : ℕ → ℝ} (hq_anti : Antitone q) (hq_nonneg : ∀ k, 0 ≤ q k) (hq0 : 0 < q 0) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ},
      MemMartingaleHardy m hm (1 / 2) f →
        Vilenkin.eWeakLpNorm m hm (1 / 2) (tMaximal m hm q f) ≤
          C * eMartingaleHardyNorm m hm (1 / 2) f) ∧
    (∀ {p : ℝ}, 0 < p → p < 1 / 2 → ∀ {c : ℝ}, 0 < c →
      (∀ n : ℕ, 1 ≤ n → c / (n : ℝ) ≤ q (n + 1) / sumWeight q (n + 2)) →
      ∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
        (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleTMean m hm q n f)) = ⊤) :=
  ⟨theorem1_part_a hm hbdd hq_anti hq_nonneg hq0,
    fun {_} hp0 hp2 {_} hc hcond ↦ theorem1_part_b hm hbdd hp0 hp2 hq_anti hq_nonneg hc hcond⟩

/-- Theorem 2 a) (`\label{theorem2}`, `G.Tuttberidze.tex:432-439`): for a bounded Vilenkin group
and a non-decreasing non-negative sequence `q` satisfying `\label{Tmeanscond}`, `T^*` is bounded
from `H_{1/2}(G_m)` to `weak-L_{1/2}(G_m)`. -/
theorem theorem2_part_a {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {q : ℕ → ℝ} (hq_mono : Monotone q) (hq_nonneg : ∀ k, 0 ≤ q k)
    (hcond : Asymptotics.IsBigO atTop (fun n : ℕ ↦ q (n - 1) / sumWeight q n)
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ))) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ},
      MemMartingaleHardy m hm (1 / 2) f →
        Vilenkin.eWeakLpNorm m hm (1 / 2) (tMaximal m hm q f) ≤
          C * eMartingaleHardyNorm m hm (1 / 2) f := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_div_sumWeight_le_of_isBigO hq_nonneg hcond
  obtain ⟨C_W, hC_W_lt, hC_W⟩ := theoremW1_weisz hm hbdd
  let c : ℝ≥0 := ⟨2 * C₀, by positivity⟩
  have hc_pos : 0 < c := by change (0 : ℝ) < 2 * C₀; positivity
  have hc_eq : ENNReal.ofReal (2 * C₀) = (c : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl
  refine ⟨(c : ℝ≥0∞) * C_W, ENNReal.mul_lt_top ENNReal.coe_lt_top hC_W_lt, fun {f} hf ↦ ?_⟩
  calc Vilenkin.eWeakLpNorm m hm (1 / 2) (tMaximal m hm q f)
      ≤ Vilenkin.eWeakLpNorm m hm (1 / 2) (fun x ↦ (c : ℝ≥0∞) * fejerMaximal m hm f x) :=
        Vilenkin.eWeakLpNorm_mono hm (by norm_num) fun x ↦ by
          rw [← hc_eq]
          exact tMaximal_le_const_mul_fejerMaximal hm hq_mono hq_nonneg hC₀_pos hC₀ f x
    _ ≤ (c : ℝ≥0∞) * Vilenkin.eWeakLpNorm m hm (1 / 2) (fejerMaximal m hm f) :=
        Vilenkin.eWeakLpNorm_const_mul_le hm (by norm_num) hc_pos _
    _ ≤ (c : ℝ≥0∞) * (C_W * eMartingaleHardyNorm m hm (1 / 2) f) :=
        mul_le_mul_right (hC_W hf) (c : ℝ≥0∞)
    _ = ((c : ℝ≥0∞) * C_W) * eMartingaleHardyNorm m hm (1 / 2) f := (mul_assoc ..).symm

/-- Theorem 2 (`\label{theorem2}`, `G.Tuttberidze.tex:432-449`), combining Part a)
(`(H_{1/2}, weak-L_{1/2})` boundedness under `\label{Tmeanscond}`) and Part b)
(`(H_p, weak-L_p)` unboundedness for `0 < p < 1 / 2`). -/
theorem theorem2 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {q : ℕ → ℝ} (hq_mono : Monotone q) (hq_nonneg : ∀ k, 0 ≤ q k) :
    (Asymptotics.IsBigO atTop (fun n : ℕ ↦ q (n - 1) / sumWeight q n)
        (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) →
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ},
        MemMartingaleHardy m hm (1 / 2) f →
          Vilenkin.eWeakLpNorm m hm (1 / 2) (tMaximal m hm q f) ≤
            C * eMartingaleHardyNorm m hm (1 / 2) f) ∧
    ((∃ k₀, 0 < q k₀) → ∀ {p : ℝ}, 0 < p → p < 1 / 2 →
      ∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
        (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleTMean m hm q n f)) = ⊤) :=
  ⟨theorem2_part_a hm hbdd hq_mono hq_nonneg,
    fun hq_pos {_} hp0 hp2 ↦ theorem2_part_b hm hbdd hp0 hp2 hq_mono hq_nonneg hq_pos⟩

private noncomputable def rieszLogShiftWeight : ℕ → ℝ
  | 0 => 1
  | k + 1 => ((k + 1 : ℕ) : ℝ)⁻¹

private lemma rieszLogShiftWeight_pos (k : ℕ) : 0 < rieszLogShiftWeight k := by
  cases k with
  | zero => norm_num [rieszLogShiftWeight]
  | succ k => dsimp only [rieszLogShiftWeight]; positivity

private lemma antitone_rieszLogShiftWeight : Antitone rieszLogShiftWeight := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  cases k with
  | zero => simp [rieszLogShiftWeight]
  | succ k =>
    dsimp only [rieszLogShiftWeight]
    exact inv_anti₀ (by positivity) (Nat.cast_le.2 (Nat.le_succ (k + 1)))

private lemma sumWeight_rieszLogShiftWeight_eq {n : ℕ} (hn : 1 ≤ n) :
    sumWeight rieszLogShiftWeight n = 1 + sumWeight rieszLogWeight n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [sumWeight_def, sumWeight_def, Finset.sum_range_succ', Finset.sum_range_succ',
    rieszLogWeight_zero, add_zero, add_comm]
  simp [rieszLogShiftWeight]

private lemma martingaleRieszLogMean_eq_scale_shift {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n : ℕ}
    (hn : 2 ≤ n) (f : ℕ → Group m → ℂ) (x : Group m) :
    martingaleRieszLogMean m hm n f x =
      ((((1 + sumWeight rieszLogWeight n) / sumWeight rieszLogWeight n : ℝ) : ℂ)) *
        martingaleTMean m hm rieszLogShiftWeight n f x := by
  have hQ_pos : 0 < sumWeight rieszLogWeight n :=
    lt_of_lt_of_le zero_lt_one (one_le_sumWeight_rieszLogWeight hn)
  have hQs : sumWeight rieszLogShiftWeight n = 1 + sumWeight rieszLogWeight n :=
    sumWeight_rieszLogShiftWeight_eq (by omega)
  have hsum :
      ∑ k ∈ Finset.range n, (rieszLogWeight k : ℂ) * martingalePartialSum m hm k f x =
        ∑ k ∈ Finset.range n, (rieszLogShiftWeight k : ℂ) * martingalePartialSum m hm k f x := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | zero => simp [martingalePartialSum_def]
    | succ k => simp [rieszLogShiftWeight]
  rw [martingaleRieszLogMean_def, martingaleTMean_def, martingaleTMean_def, hsum, hQs, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  have h1 : 1 + sumWeight rieszLogWeight n ≠ 0 := by linarith
  field_simp [hQ_pos.ne', h1]

private lemma rieszLogMaximal_le_two_mul_shift {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (f : ℕ → Group m → ℂ) (x : Group m) :
    rieszLogMaximal m hm f x ≤ 2 * tMaximal m hm rieszLogShiftWeight f x := by
  rw [rieszLogMaximal_def, tMaximal_def]
  refine iSup_le fun n ↦ ?_
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  · have hQ1 : 1 ≤ sumWeight rieszLogWeight n := one_le_sumWeight_rieszLogWeight hn
    have hQ_pos : 0 < sumWeight rieszLogWeight n := lt_of_lt_of_le zero_lt_one hQ1
    have hfac : (1 + sumWeight rieszLogWeight n) / sumWeight rieszLogWeight n ≤ 2 := by
      rw [div_le_iff₀ hQ_pos]; linarith
    have hnn : 0 ≤ (1 + sumWeight rieszLogWeight n) / sumWeight rieszLogWeight n := by positivity
    rw [← martingaleRieszLogMean_def, martingaleRieszLogMean_eq_scale_shift hm hn f x, eNorm_mul,
      ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hnn]
    calc ENNReal.ofReal ((1 + sumWeight rieszLogWeight n) / sumWeight rieszLogWeight n) *
          ‖martingaleTMean m hm rieszLogShiftWeight n f x‖ₑ
        ≤ ENNReal.ofReal 2 * tMaximal m hm rieszLogShiftWeight f x :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hfac) (by
            rw [tMaximal_def]
            exact le_iSup (fun k ↦ ‖martingaleTMean m hm rieszLogShiftWeight k f x‖ₑ) n)
      _ = 2 * tMaximal m hm rieszLogShiftWeight f x := by norm_num

/-- Boundedness part of Corollary 0 (`\label{cor0}`, `G.Tuttberidze.tex:408-412`): `U^{\alpha, *}`,
`V^{\alpha, *}`, and `R^*` are bounded from `H_{1/2}(G_m)` to `weak-L_{1/2}(G_m)`. -/
theorem corollary0_bounded {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ}, MemMartingaleHardy m hm (1 / 2) f →
      Vilenkin.eWeakLpNorm m hm (1 / 2) (invCesaroMaximal m hm α f) ≤
        C * eMartingaleHardyNorm m hm (1 / 2) f) ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ}, MemMartingaleHardy m hm (1 / 2) f →
      Vilenkin.eWeakLpNorm m hm (1 / 2) (powerTMaximal m hm α f) ≤
        C * eMartingaleHardyNorm m hm (1 / 2) f) ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ}, MemMartingaleHardy m hm (1 / 2) f →
      Vilenkin.eWeakLpNorm m hm (1 / 2) (rieszLogMaximal m hm f) ≤
        C * eMartingaleHardyNorm m hm (1 / 2) f) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [fun f ↦ funext (invCesaroMaximal_def m hm α f)] using
      theorem1_part_a hm hbdd (antitone_invCesaroWeight hα0 hα1)
        (fun k ↦ (invCesaroWeight_pos hα0 k).le) (invCesaroWeight_pos hα0 0)
  · simpa only [fun f ↦ funext (powerTMaximal_def m hm α f)] using
      theorem1_part_a hm hbdd (antitone_powerTWeight hα1)
        (fun k ↦ (powerTWeight_pos α k).le) (powerTWeight_pos α 0)
  · obtain ⟨C, hC_lt, hC⟩ := theorem1_part_a hm hbdd antitone_rieszLogShiftWeight
      (fun k ↦ (rieszLogShiftWeight_pos k).le) (rieszLogShiftWeight_pos 0)
    refine ⟨2 * C, ENNReal.mul_lt_top (by norm_num) hC_lt, fun {f} hf ↦ ?_⟩
    calc Vilenkin.eWeakLpNorm m hm (1 / 2) (rieszLogMaximal m hm f)
        ≤ Vilenkin.eWeakLpNorm m hm (1 / 2)
            (fun x ↦ ((2 : ℝ≥0) : ℝ≥0∞) * tMaximal m hm rieszLogShiftWeight f x) :=
          Vilenkin.eWeakLpNorm_mono hm (by norm_num) fun x ↦ by
            simpa using rieszLogMaximal_le_two_mul_shift hm f x
      _ ≤ ((2 : ℝ≥0) : ℝ≥0∞) *
            Vilenkin.eWeakLpNorm m hm (1 / 2) (tMaximal m hm rieszLogShiftWeight f) :=
          Vilenkin.eWeakLpNorm_const_mul_le hm (by norm_num) (by norm_num) _
      _ ≤ 2 * (C * eMartingaleHardyNorm m hm (1 / 2) f) := by
          simpa using mul_le_mul_right (hC hf) (2 : ℝ≥0∞)
      _ = (2 * C) * eMartingaleHardyNorm m hm (1 / 2) f := (mul_assoc ..).symm

/-- Corollary 0 (`\label{cor0}`, `G.Tuttberidze.tex:408-412`): `U^{\alpha, *}`, `V^{\alpha, *}`,
and `R^*` are bounded from `H_{1/2}` to `weak-L_{1/2}`, and unbounded from `H_p` to `weak-L_p`
for every `0 < p < 1 / 2`. -/
theorem corollary0 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ((∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ}, MemMartingaleHardy m hm (1 / 2) f →
        Vilenkin.eWeakLpNorm m hm (1 / 2) (invCesaroMaximal m hm α f) ≤
          C * eMartingaleHardyNorm m hm (1 / 2) f) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ}, MemMartingaleHardy m hm (1 / 2) f →
        Vilenkin.eWeakLpNorm m hm (1 / 2) (powerTMaximal m hm α f) ≤
          C * eMartingaleHardyNorm m hm (1 / 2) f) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ}, MemMartingaleHardy m hm (1 / 2) f →
        Vilenkin.eWeakLpNorm m hm (1 / 2) (rieszLogMaximal m hm f) ≤
          C * eMartingaleHardyNorm m hm (1 / 2) f)) ∧
    (∀ {p : ℝ}, 0 < p → p < 1 / 2 →
      ((∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
          (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleInvCesaroMean m hm α n f)) = ⊤ ∧
          Vilenkin.eWeakLpNorm m hm p (invCesaroMaximal m hm α f) = ⊤) ∧
        ¬ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ}, MemMartingaleHardy m hm p f →
          Vilenkin.eWeakLpNorm m hm p (invCesaroMaximal m hm α f) ≤
            C * eMartingaleHardyNorm m hm p f) ∧
      ((∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
          (⨆ n : ℕ, eWeakLpNorm m hm p (martingalePowerTMean m hm α n f)) = ⊤ ∧
          Vilenkin.eWeakLpNorm m hm p (powerTMaximal m hm α f) = ⊤) ∧
        ¬ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ}, MemMartingaleHardy m hm p f →
          Vilenkin.eWeakLpNorm m hm p (powerTMaximal m hm α f) ≤
            C * eMartingaleHardyNorm m hm p f) ∧
      ((∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
          (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleRieszLogMean m hm n f)) = ⊤ ∧
          Vilenkin.eWeakLpNorm m hm p (rieszLogMaximal m hm f) = ⊤) ∧
        ¬ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ}, MemMartingaleHardy m hm p f →
          Vilenkin.eWeakLpNorm m hm p (rieszLogMaximal m hm f) ≤
            C * eMartingaleHardyNorm m hm p f)) := by
  refine ⟨corollary0_bounded hm hbdd hα0 hα1, fun {_} hp0 hp2 ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := corollary0_unbounded hm hbdd hp0 hp2 hα0 hα1
  exact ⟨⟨h1, not_bounded_of_eWeakLpNorm_eq_top hm (h1.imp fun _ ⟨hf, _, htop⟩ ↦ ⟨hf, htop⟩)⟩,
    ⟨h2, not_bounded_of_eWeakLpNorm_eq_top hm (h2.imp fun _ ⟨hf, _, htop⟩ ↦ ⟨hf, htop⟩)⟩,
    ⟨h3, not_bounded_of_eWeakLpNorm_eq_top hm (h3.imp fun _ ⟨hf, _, htop⟩ ↦ ⟨hf, htop⟩)⟩⟩

private lemma invCesaroMaximalPaper_le_invCesaroMaximal {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {α : ℝ} (hα0 : 0 < α) (f : ℕ → Group m → ℂ) (x : Group m) :
    invCesaroMaximalPaper m hm α f x ≤ invCesaroMaximal m hm α f x := by
  rw [invCesaroMaximalPaper_def, invCesaroMaximal_def, tMaximal_def]
  refine iSup_le fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [martingaleInvCesaroMeanPaper_def]
  · have hmul := martingaleInvCesaroMeanPaper_eq_mul m hm hα0 hn f x
    have hden_pos : 0 < α + (n : ℝ) := by positivity
    have hratio_le : (n : ℝ) / (α + (n : ℝ)) ≤ 1 := by rw [div_le_one hden_pos]; linarith
    have hnorm : ‖martingaleInvCesaroMeanPaper m hm α n f x‖ ≤
        ‖martingaleInvCesaroMean m hm α n f x‖ := by
      rw [hmul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg n) hden_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) hratio_le
    have hen : ‖martingaleInvCesaroMeanPaper m hm α n f x‖ₑ ≤
        ‖martingaleInvCesaroMean m hm α n f x‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hnorm
    exact hen.trans (by
      rw [martingaleInvCesaroMean_def]
      exact le_iSup (fun k ↦ ‖martingaleTMean m hm (invCesaroWeight α) k f x‖ₑ) n)

/-- Corollary 0 (`\label{cor0}`, `G.Tuttberidze.tex:408-412`) for the literal `1 / A_n^\alpha`
normalization (`invCesaroMaximalPaper`): bounded from `H_{1/2}` to `weak-L_{1/2}` and unbounded
from `H_p` to `weak-L_p` for `0 < p < 1 / 2`. -/
theorem corollary0_invCesaroPaper {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ}, MemMartingaleHardy m hm (1 / 2) f →
      Vilenkin.eWeakLpNorm m hm (1 / 2) (invCesaroMaximalPaper m hm α f) ≤
        C * eMartingaleHardyNorm m hm (1 / 2) f) ∧
    (∀ {p : ℝ}, 0 < p → p < 1 / 2 →
      (∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
        (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleInvCesaroMeanPaper m hm α n f)) = ⊤ ∧
        Vilenkin.eWeakLpNorm m hm p (invCesaroMaximalPaper m hm α f) = ⊤) ∧
      ¬ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ}, MemMartingaleHardy m hm p f →
        Vilenkin.eWeakLpNorm m hm p (invCesaroMaximalPaper m hm α f) ≤
          C * eMartingaleHardyNorm m hm p f) := by
  refine ⟨?_, fun {_} hp0 hp2 ↦ ?_⟩
  · obtain ⟨C, hC_lt, hC⟩ := (corollary0_bounded hm hbdd hα0 hα1).1
    exact ⟨C, hC_lt, fun {f} hf ↦ (Vilenkin.eWeakLpNorm_mono hm (by norm_num)
      (invCesaroMaximalPaper_le_invCesaroMaximal hm hα0 f)).trans (hC hf)⟩
  · have hunb := corollary0_unbounded_invCesaroPaper hm hbdd hp0 hp2 hα0 hα1
    exact ⟨hunb, not_bounded_of_eWeakLpNorm_eq_top hm (hunb.imp fun _ ⟨hf, _, htop⟩ ↦ ⟨hf, htop⟩)⟩

/-- Boundedness part of Corollary 4 (`\label{cor4}`, `G.Tuttberidze.tex:455-459`):
`B^{\alpha, \beta, *}` is bounded from `H_{1/2}(G_m)` to `weak-L_{1/2}(G_m)` for `0 < α` and
`1 ≤ β`. -/
theorem corollary4_bounded {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {α : ℝ} (hα : 0 < α) {β : ℕ} (hβ : 1 ≤ β) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ}, MemMartingaleHardy m hm (1 / 2) f →
      Vilenkin.eWeakLpNorm m hm (1 / 2) (iterLogTMaximal m hm α β f) ≤
        C * eMartingaleHardyNorm m hm (1 / 2) f := by
  simpa only [fun f ↦ funext (iterLogTMaximal_def m hm α β f)] using
    theorem2_part_a hm hbdd (monotone_iterLogTWeight hα.le β)
      (iterLogTWeight_nonneg α β) (isBigO_iterLogTWeight_div_sumWeight hα hβ)

/-- Corollary 4 (`\label{cor4}`, `G.Tuttberidze.tex:455-459`): `B^{\alpha, \beta, *}` is bounded
from `H_{1/2}` to `weak-L_{1/2}`, and unbounded from `H_p` to `weak-L_p` for `0 < p < 1 / 2`. -/
theorem corollary4 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {α : ℝ} (hα : 0 < α) {β : ℕ} (hβ : 1 ≤ β) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ}, MemMartingaleHardy m hm (1 / 2) f →
      Vilenkin.eWeakLpNorm m hm (1 / 2) (iterLogTMaximal m hm α β f) ≤
        C * eMartingaleHardyNorm m hm (1 / 2) f) ∧
    (∀ {p : ℝ}, 0 < p → p < 1 / 2 →
      (∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
        (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleIterLogTMean m hm α β n f)) = ⊤ ∧
        Vilenkin.eWeakLpNorm m hm p (iterLogTMaximal m hm α β f) = ⊤) ∧
      ¬ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ}, MemMartingaleHardy m hm p f →
        Vilenkin.eWeakLpNorm m hm p (iterLogTMaximal m hm α β f) ≤
          C * eMartingaleHardyNorm m hm p f) := by
  refine ⟨corollary4_bounded hm hbdd hα hβ, fun {_} hp0 hp2 ↦ ?_⟩
  have hunb := corollary4_unbounded hm hbdd hp0 hp2 hα.le β
  exact ⟨hunb, not_bounded_of_eWeakLpNorm_eq_top hm (hunb.imp fun _ ⟨hf, _, htop⟩ ↦ ⟨hf, htop⟩)⟩

/-- Corollary 4 (`\label{cor4}`, `G.Tuttberidze.tex:455-459`) for the clamped natural iterated
logarithm (`clampedIterLogTMaximal`): bounded from `H_{1/2}` to `weak-L_{1/2}` and unbounded from
`H_p` to `weak-L_p` for `0 < p < 1 / 2`. -/
theorem corollary4_clamped {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {α : ℝ} (hα : 0 < α) {β : ℕ} (hβ : 1 ≤ β) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ}, MemMartingaleHardy m hm (1 / 2) f →
      Vilenkin.eWeakLpNorm m hm (1 / 2) (clampedIterLogTMaximal m hm α β f) ≤
        C * eMartingaleHardyNorm m hm (1 / 2) f) ∧
    (∀ {p : ℝ}, 0 < p → p < 1 / 2 →
      (∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
        (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleClampedIterLogTMean m hm α β n f)) = ⊤ ∧
        Vilenkin.eWeakLpNorm m hm p (clampedIterLogTMaximal m hm α β f) = ⊤) ∧
      ¬ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ}, MemMartingaleHardy m hm p f →
        Vilenkin.eWeakLpNorm m hm p (clampedIterLogTMaximal m hm α β f) ≤
          C * eMartingaleHardyNorm m hm p f) := by
  refine ⟨?_, fun {_} hp0 hp2 ↦ ?_⟩
  · simpa only [fun f ↦ funext (clampedIterLogTMaximal_def m hm α β f)] using
      theorem2_part_a hm hbdd (monotone_clampedIterLogTWeight hα.le β)
        (clampedIterLogTWeight_nonneg α β) (clampedIterLogTWeight_growth hα hβ).2
  · have hunb := corollary4_unbounded_clamped hm hbdd hp0 hp2 hα hβ
    exact ⟨hunb, not_bounded_of_eWeakLpNorm_eq_top hm (hunb.imp fun _ ⟨hf, _, htop⟩ ↦ ⟨hf, htop⟩)⟩

/-! ### Section 3: Counterexample to literal Corollary 2 and weak-type `(1, 1)` interpolation -/

private lemma integrable_vilenkinFun {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (r : ℕ) :
    Integrable (vilenkinFun m r) (haarMeasure m hm) :=
  Integrable.of_bound (measurable_vilenkinFun m r).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ (norm_vilenkinFun m r x).le)

/-- Counterexample to literal Corollary 2 (`\label{cor2}`, `G.Tuttberidze.tex:414-417`):
for the summable positive non-increasing sequence `q_k = (1 / 2)^k` and the integrable Vilenkin
character `f = \psi_1`, `T_n f(x) → (1 / 4) f(x) ≠ f(x)` for every `x ∈ G_m`. -/
theorem corollary2_counterexample_summable {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) :
    let q : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    let f : Group m → ℂ := vilenkinFun m 1
    Antitone q ∧ (∀ k, 0 < q k) ∧ 0 < q 0 ∧ Integrable f (haarMeasure m hm) ∧
      ∀ x : Group m,
        Tendsto (fun n ↦ tMean m hm q n f x) atTop (𝓝 ((1 / 4 : ℂ) * f x)) ∧
        (1 / 4 : ℂ) * f x ≠ f x ∧
        ¬ Tendsto (fun n ↦ tMean m hm q n f x) atTop (𝓝 (f x)) := by
  dsimp only
  let q : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let f : Group m → ℂ := vilenkinFun m 1
  have hq_anti : Antitone q := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [q]; rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  have hq_pos : ∀ k, 0 < q k := fun k ↦ pow_pos (by norm_num) k
  have hQ_eq : ∀ n : ℕ, sumWeight q n = 2 - 2 * (1 / 2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => simp [sumWeight_def]
    | succ n ih => rw [sumWeight_succ, ih]; dsimp only [q]; rw [pow_succ]; ring
  have hS_eq : ∀ (k : ℕ) (x : Group m),
      partialSum m hm k f x = if 1 < k then f x else 0 := fun k x ↦ by
    rw [partialSum_def]
    by_cases hk : 1 < k
    · rw [ite_eq_left_iff.2 (fun h ↦ absurd hk h), Finset.sum_eq_single 1]
      · simp [f, fourierCoeff_vilenkinFun]
      · intro j _ hj1; simp [f, fourierCoeff_vilenkinFun, Ne.symm hj1]
      · intro hnot; exact absurd (Finset.mem_range.2 hk) hnot
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hk)]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hj1 : 1 ≠ j := by have := Finset.mem_range.1 hj; omega
        simp [f, fourierCoeff_vilenkinFun, hj1]
  refine ⟨hq_anti, hq_pos, hq_pos 0, integrable_vilenkinFun hm 1, fun x ↦ ?_⟩
  have hT_eq : ∀ n : ℕ, 2 ≤ n →
      tMean m hm q n f x =
        (((1 - (3 / 2 : ℝ) / sumWeight q n : ℝ) : ℂ)) * f x := fun n hn ↦ by
    have hQ_pos : 0 < sumWeight q n :=
      sumWeight_pos_of_pos_zero (fun k ↦ (hq_pos k).le) (hq_pos 0) (by omega)
    have hsub : Finset.range 2 ⊆ Finset.range n := Finset.range_mono hn
    have hsplit : ∑ k ∈ Finset.range n, (q k : ℂ) * partialSum m hm k f x =
        ((sumWeight q n - (3 / 2 : ℝ) : ℝ) : ℂ) * f x := by
      rw [← Finset.sum_sdiff hsub]
      have hlo : ∑ k ∈ Finset.range 2, (q k : ℂ) * partialSum m hm k f x = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, hS_eq 0 x, hS_eq 1 x]; simp
      have hhi : ∑ k ∈ Finset.range n \ Finset.range 2, (q k : ℂ) * partialSum m hm k f x =
          (∑ k ∈ Finset.range n \ Finset.range 2, (q k : ℂ)) * f x := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k hk ↦ by
          have hk2 : 1 < k := by
            have := (Finset.mem_sdiff.1 hk).2; simp only [Finset.mem_range, not_lt] at this; omega
          rw [hS_eq k x, ite_eq_left_iff.2 (fun h ↦ absurd hk2 h)]
      have hwt : ∑ k ∈ Finset.range n \ Finset.range 2, q k = sumWeight q n - 3 / 2 := by
        have h := Finset.sum_sdiff hsub (f := q)
        rw [Finset.sum_range_succ, Finset.sum_range_one] at h
        have h01 : q 0 + q 1 = 3 / 2 := by norm_num [q]
        rw [sumWeight_def, ← h, h01]; ring
      rw [hhi, hlo, add_zero, ← Complex.ofReal_sum, hwt]
    rw [tMean_def, hsplit, ← mul_assoc]
    congr 1; rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1; field_simp [hQ_pos.ne']
  have htend_Q : Tendsto (sumWeight q) atTop (𝓝 (2 : ℝ)) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [show sumWeight q = fun n ↦ 2 - 2 * (1 / 2 : ℝ) ^ n from funext hQ_eq]
    simpa using tendsto_const_nhds.sub (hpow.const_mul (2 : ℝ))
  have htend_c : Tendsto (fun n ↦ 1 - (3 / 2 : ℝ) / sumWeight q n) atTop (𝓝 (1 / 4 : ℝ)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (3 / 2 : ℝ))).div htend_Q (by norm_num : (2 : ℝ) ≠ 0))
    simpa [show (1 : ℝ) - (3 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using h
  have htend : Tendsto (fun n ↦ tMean m hm q n f x) atTop (𝓝 ((1 / 4 : ℂ) * f x)) := by
    have h1 := ((Complex.continuous_ofReal.tendsto (1 / 4 : ℝ)).comp htend_c).mul_const (f x)
    rw [show (((1 / 4 : ℝ) : ℂ)) = (1 / 4 : ℂ) by push_cast; rfl] at h1
    exact h1.congr' (eventually_atTop.2 ⟨2, fun n hn ↦ (hT_eq n hn).symm⟩)
  have hne : (1 / 4 : ℂ) * f x ≠ f x := fun heq ↦ by
    have hfx : f x ≠ 0 := fun h0 ↦ by
      have h1 := norm_vilenkinFun m 1 x; rw [show vilenkinFun m 1 x = 0 from h0, norm_zero] at h1
      norm_num at h1
    have hcoef : (1 / 4 : ℂ) = 1 := mul_right_cancel₀ hfx (by simpa using heq)
    norm_num at hcoef
  exact ⟨htend, hne, fun hlim ↦ hne (tendsto_nhds_unique htend hlim)⟩

/-- Pointwise convergence of regular $T$ means (`Q_n → ∞`) on every radix Vilenkin polynomial
`S_{M_N} g`. -/
theorem tendsto_tMean_partialSum_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {q : ℕ → ℝ}
    (hreg : Tendsto (sumWeight q) atTop atTop) (N : ℕ) (g : Group m → ℂ) (x : Group m) :
    Tendsto (fun n ↦ tMean m hm q n (partialSum m hm (radix m N) g) x) atTop
      (𝓝 (partialSum m hm (radix m N) g x)) := by
  let M : ℕ := radix m N
  let P : Group m → ℂ := partialSum m hm M g
  have hP_stab : ∀ k : ℕ, M ≤ k → partialSum m hm k P x = P x := fun k hk ↦ by
    rw [partialSum_def, show P x = ∑ j ∈ Finset.range M, fourierCoeff m hm g j *
        vilenkinFun m j x from partialSum_def m hm M g x, ← Finset.sum_sdiff (Finset.range_mono hk)]
    have hzero : ∑ j ∈ Finset.range k \ Finset.range M,
        fourierCoeff m hm P j * vilenkinFun m j x = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hnot : ¬ j < M := by
          have := (Finset.mem_sdiff.1 hj).2; simpa [Finset.mem_range] using this
        rw [fourierCoeff_partialSum hm M g j, ite_eq_right_iff.2 (fun h ↦ absurd h hnot), zero_mul]
    rw [hzero, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [fourierCoeff_partialSum hm M g j,
        ite_eq_left_iff.2 (fun h ↦ absurd (Finset.mem_range.1 hj) h)]
  let C_P : ℂ := ∑ k ∈ Finset.range M, (q k : ℂ) * (partialSum m hm k P x - P x)
  have hdiff_ev : ∀ᶠ n in atTop,
      tMean m hm q n P x - P x = ((sumWeight q n : ℝ) : ℂ)⁻¹ * C_P := by
    filter_upwards [eventually_ge_atTop M, hreg.eventually_gt_atTop (0 : ℝ)] with n hn hQ_pos
    have hQ_ne : ((sumWeight q n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hQ_pos.ne'
    have hsub : tMean m hm q n P x - P x = ((sumWeight q n : ℝ) : ℂ)⁻¹ *
        ∑ k ∈ Finset.range n, (q k : ℂ) * (partialSum m hm k P x - P x) := by
      rw [tMean_def, Finset.sum_congr rfl (fun k _ ↦ mul_sub (q k : ℂ) _ _),
        Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub, ← Complex.ofReal_sum, ← sumWeight_def,
        ← mul_assoc, inv_mul_cancel₀ hQ_ne, one_mul]
    rw [hsub, ← Finset.sum_sdiff (Finset.range_mono hn)]
    have htail : ∑ k ∈ Finset.range n \ Finset.range M,
        (q k : ℂ) * (partialSum m hm k P x - P x) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hMk : M ≤ k := by
          have := (Finset.mem_sdiff.1 hk).2; simpa [Finset.mem_range] using this
        rw [hP_stab k hMk, sub_self, mul_zero]
    rw [htail, zero_add]
  have hinv_zero : Tendsto (fun n : ℕ ↦ ((sumWeight q n : ℝ) : ℂ)⁻¹ * C_P) atTop (𝓝 0) := by
    simpa [Complex.ofReal_inv] using ((Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp hreg)).mul_const C_P
  exact tendsto_sub_nhds_zero_iff.1 (hinv_zero.congr' (hdiff_ev.mono fun _ h ↦ h.symm))

private lemma martingaleTMean_add {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (q : ℕ → ℝ) (n : ℕ)
    {f g : ℕ → Group m → ℂ}
    (hf : Martingale f (cylinderFiltration m) (haarMeasure m hm))
    (hg : Martingale g (cylinderFiltration m) (haarMeasure m hm)) (x : Group m) :
    martingaleTMean m hm q n (fun r y ↦ f r y + g r y) x =
      martingaleTMean m hm q n f x + martingaleTMean m hm q n g x := by
  have hfc : ∀ j : ℕ, martingaleFourierCoeff m hm (fun r y ↦ f r y + g r y) j =
      martingaleFourierCoeff m hm f j + martingaleFourierCoeff m hm g j := fun j ↦ by
    rw [martingaleFourierCoeff_def]
    exact (((tendsto_fourierCoeff_martingale hm hf j).add
      (tendsto_fourierCoeff_martingale hm hg j)).congr fun r ↦
        (fourierCoeff_add hm (hf.integrable r) (hg.integrable r) j).symm).limUnder_eq
  rw [martingaleTMean_def, martingaleTMean_def, martingaleTMean_def, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [martingalePartialSum_def, martingalePartialSum_def, martingalePartialSum_def,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hfc j, add_mul]

private lemma martingaleTMean_smul {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (q : ℕ → ℝ) (n : ℕ)
    (c : ℂ) {f : ℕ → Group m → ℂ}
    (hf : Martingale f (cylinderFiltration m) (haarMeasure m hm)) (x : Group m) :
    martingaleTMean m hm q n (fun r y ↦ c * f r y) x =
      c * martingaleTMean m hm q n f x := by
  have hfc : ∀ j : ℕ, martingaleFourierCoeff m hm (fun r y ↦ c * f r y) j =
      c * martingaleFourierCoeff m hm f j := fun j ↦ by
    rw [martingaleFourierCoeff_def]
    exact (((tendsto_fourierCoeff_martingale hm hf j).const_mul c).congr fun r ↦
      (fourierCoeff_smul m hm c (f r) j).symm).limUnder_eq
  rw [martingaleTMean_def, martingaleTMean_def, mul_left_comm c ((sumWeight q n : ℝ) : ℂ)⁻¹]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [martingalePartialSum_def, martingalePartialSum_def, mul_left_comm c (q k : ℂ)]
  congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hfc j, mul_assoc]

/-- Weak-type `(1, 1)` maximal inequality for `tMaximalFun m hm q` whenever `T^* f ≤ K σ^* f` for
some finite constant `K < ⊤`, obtained via repaired Proposition 2 (`proposition2_weisz`) and
Theorem W1 (`theoremW1_weisz`). -/
theorem tMaximal_weakTypeOneOne_of_le_fejerMaximal {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbdd : IsBounded m) {q : ℕ → ℝ} {K : ℝ≥0∞} (hK : K < ⊤)
    (hdom : ∀ (f : ℕ → Group m → ℂ) (x : Group m),
      tMaximal m hm q f x ≤ K * fejerMaximal m hm f x) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : Group m → ℂ}, Integrable f (haarMeasure m hm) →
      Vilenkin.eWeakLpNorm m hm 1 (tMaximalFun m hm q f) ≤
        C * ENNReal.ofReal (∫ x, ‖f x‖ ∂haarMeasure m hm) := by
  obtain ⟨C_W, hC_W_lt, hC_W⟩ := theoremW1_weisz hm hbdd
  let C_F : ℝ := Vilenkin.fejerL1Const (supBound m)
  have hC_F_nn : 0 ≤ C_F := Vilenkin.fejerL1Const_nonneg (supBound m)
  have hC_F : ∀ (n : ℕ) {f : Group m → ℂ}, Integrable f (haarMeasure m hm) →
      ∀ {B : ℝ}, (∀ t, ‖f t‖ ≤ B) → ∀ x, ‖fejerMean m hm n f x‖ ≤ C_F * B :=
    Vilenkin.norm_fejerMean_le_of_bound hm (le_supBound hbdd)
  have hadd : ∀ {f g : ℕ → Group m → ℂ},
      Martingale f (cylinderFiltration m) (haarMeasure m hm) →
      Martingale g (cylinderFiltration m) (haarMeasure m hm) →
      ∀ x, tMaximal m hm q (fun n y ↦ f n y + g n y) x ≤
        tMaximal m hm q f x + tMaximal m hm q g x := fun {f g} hf hg x ↦ by
    rw [tMaximal_def]; refine iSup_le fun n ↦ ?_
    rw [martingaleTMean_add hm q n hf hg x]
    exact (eNorm_add_le _ _).trans (add_le_add
      (by rw [tMaximal_def]; exact le_iSup (fun k ↦ ‖martingaleTMean m hm q k f x‖ₑ) n)
      (by rw [tMaximal_def]; exact le_iSup (fun k ↦ ‖martingaleTMean m hm q k g x‖ₑ) n))
  have hsmul : ∀ (c : ℂ) {f : ℕ → Group m → ℂ},
      Martingale f (cylinderFiltration m) (haarMeasure m hm) →
      ∀ x, tMaximal m hm q (fun n y ↦ c * f n y) x ≤ ‖c‖ₑ * tMaximal m hm q f x :=
    fun c {f} hf x ↦ by
      rw [tMaximal_def]; refine iSup_le fun n ↦ ?_
      rw [martingaleTMean_smul hm q n c hf x, eNorm_mul]
      exact mul_le_mul_right
        (by rw [tMaximal_def]; exact le_iSup (fun k ↦ ‖martingaleTMean m hm q k f x‖ₑ) n) ‖c‖ₑ
  have hHp : ∃ Cp : ℝ≥0∞, Cp < ⊤ ∧ ∀ f, MemMartingaleHardy m hm (1 / 2) f →
      Vilenkin.eWeakLpNorm m hm (1 / 2) (tMaximal m hm q f) ≤
        Cp * eMartingaleHardyNorm m hm (1 / 2) f := by
    refine ⟨K * C_W, ENNReal.mul_lt_top hK hC_W_lt, fun f hf ↦ ?_⟩
    rcases eq_or_ne K 0 with rfl | hK0
    · rw [zero_mul, zero_mul, Vilenkin.eWeakLpNorm_le_iff]; intro t
      have hzero : ∀ x, tMaximal m hm q f x = 0 := fun x ↦
        le_antisymm (by simpa using hdom f x) bot_le
      simp [hzero]
    · let c : ℝ≥0 := K.toNNReal
      have hc_pos : 0 < c := ENNReal.toNNReal_pos hK0 hK.ne
      have hc_eq : (c : ℝ≥0∞) = K := ENNReal.coe_toNNReal hK.ne
      calc Vilenkin.eWeakLpNorm m hm (1 / 2) (tMaximal m hm q f)
          ≤ Vilenkin.eWeakLpNorm m hm (1 / 2) (fun x ↦ (c : ℝ≥0∞) * fejerMaximal m hm f x) :=
            Vilenkin.eWeakLpNorm_mono hm (by norm_num) fun x ↦ by rw [hc_eq]; exact hdom f x
        _ ≤ (c : ℝ≥0∞) * Vilenkin.eWeakLpNorm m hm (1 / 2) (fejerMaximal m hm f) :=
            Vilenkin.eWeakLpNorm_const_mul_le hm (by norm_num) hc_pos _
        _ ≤ K * (C_W * eMartingaleHardyNorm m hm (1 / 2) f) := by
            rw [hc_eq]; exact mul_le_mul_right (hC_W hf) K
        _ = (K * C_W) * eMartingaleHardyNorm m hm (1 / 2) f := (mul_assoc ..).symm
  have hLinf : ∃ Cinf : ℝ≥0∞, Cinf < ⊤ ∧ ∀ {f : Group m → ℂ} {M : ℝ},
      Integrable f (haarMeasure m hm) → 0 ≤ M → (∀ x, ‖f x‖ ≤ M) →
        ∀ x, tMaximal m hm q (fun n ↦ partialSum m hm (radix m n) f) x ≤
          Cinf * ENNReal.ofReal M := by
    refine ⟨K * ENNReal.ofReal C_F, ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top,
      fun {f M} hf _ hbound x ↦ ?_⟩
    have hfejer : fejerMaximal m hm (fun n ↦ partialSum m hm (radix m n) f) x ≤
        ENNReal.ofReal C_F * ENNReal.ofReal M := by
      rw [fejerMaximal_def]; refine iSup_le fun n ↦ ?_
      rw [martingaleFejerMean_partialSum_radix hm n hf x, ← ofReal_norm,
        ← ENNReal.ofReal_mul hC_F_nn]
      exact ENNReal.ofReal_le_ofReal (hC_F n hf hbound x)
    calc tMaximal m hm q (fun n ↦ partialSum m hm (radix m n) f) x
        ≤ K * fejerMaximal m hm (fun n ↦ partialSum m hm (radix m n) f) x := hdom _ x
      _ ≤ K * (ENNReal.ofReal C_F * ENNReal.ofReal M) := mul_le_mul_right hfejer K
      _ = (K * ENNReal.ofReal C_F) * ENNReal.ofReal M := (mul_assoc ..).symm
  obtain ⟨C, hC_lt, hC⟩ := proposition2_weisz hm hbdd (p := 1 / 2) (by norm_num) (by norm_num)
    (tMaximal m hm q) hadd hsmul hHp hLinf
  refine ⟨C, hC_lt, fun {f} hf ↦ ?_⟩
  simpa only [show tMaximal m hm q (fun n ↦ partialSum m hm (radix m n) f) =
    tMaximalFun m hm q f from funext fun x ↦ tMaximal_partialSum_radix hm q hf x] using hC hf

private lemma ae_tendsto_tMean_of_le_fejerMaximal {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbdd : IsBounded m) {q : ℕ → ℝ} (hreg : Tendsto (sumWeight q) atTop atTop)
    {K : ℝ≥0∞} (hK : K < ⊤)
    (hdom : ∀ (f : ℕ → Group m → ℂ) (x : Group m),
      tMaximal m hm q f x ≤ K * fejerMaximal m hm f x)
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) :
    ∀ᵐ x ∂haarMeasure m hm, Tendsto (fun n ↦ tMean m hm q n f x) atTop (𝓝 (f x)) := by
  have hadd : ∀ n {f₁ f₂ : Group m → ℂ}, Integrable f₁ (haarMeasure m hm) →
      Integrable f₂ (haarMeasure m hm) → ∀ x,
      tMean m hm q n (fun y ↦ f₁ y + f₂ y) x = tMean m hm q n f₁ x + tMean m hm q n f₂ x :=
    fun n {f₁ f₂} h1 h2 x ↦ by
      rw [tMean_def, tMean_def, tMean_def, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (q k : ℂ) * partialSum m hm k (f₁ + f₂) x = _
      rw [partialSum_add hm k h1 h2 x, mul_add]
  have hsmul : ∀ n (c : ℂ) {f₁ : Group m → ℂ}, Integrable f₁ (haarMeasure m hm) → ∀ x,
      tMean m hm q n (fun y ↦ c * f₁ y) x = c * tMean m hm q n f₁ x :=
    fun n c {f₁} _ x ↦ by
      rw [tMean_def, tMean_def, mul_left_comm c ((sumWeight q n : ℝ) : ℂ)⁻¹]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (q k : ℂ) * partialSum m hm k (c • f₁) x = _
      rw [partialSum_smul, mul_left_comm]
  obtain ⟨C, hC_lt, hC⟩ := tMaximal_weakTypeOneOne_of_le_fejerMaximal hm hbdd hK hdom
  refine ae_tendsto_of_weakTypeOneOne hm (tMean m hm q) hadd hsmul
    ⟨C, hC_lt, fun {g} hg ↦ ?_⟩ (fun N g _ x ↦ tendsto_tMean_partialSum_radix hm hreg N g x) hf
  rw [show (fun x ↦ ⨆ n : ℕ, ‖tMean m hm q n g x‖ₑ) = tMaximalFun m hm q g from
    funext fun x ↦ (tMaximalFun_def m hm q g x).symm]
  exact hC hg

/-! ### Section 4: Corollaries 2, 1, 5, and 6 (almost-everywhere convergence) -/

/-- Sharp repaired Corollary 2 (`\label{cor2}`, `G.Tuttberidze.tex:414-417`): for a bounded
Vilenkin group, a regular (`Q_n → ∞`) non-increasing non-negative sequence `q` with `0 < q 0`,
and `f ∈ L^1(G_m)`, `T_n f → f` almost everywhere. -/
theorem corollary2 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {q : ℕ → ℝ} (hq_anti : Antitone q) (hq_nonneg : ∀ k, 0 ≤ q k) (hq0 : 0 < q 0)
    (hreg : Tendsto (sumWeight q) atTop atTop)
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) :
    ∀ᵐ x ∂haarMeasure m hm, Tendsto (fun n ↦ tMean m hm q n f x) atTop (𝓝 (f x)) :=
  ae_tendsto_tMean_of_le_fejerMaximal hm hbdd hreg (K := 1) (by norm_num)
    (fun g x ↦ by rw [one_mul]; exact tMaximal_le_fejerMaximal hm hq_anti hq_nonneg hq0 g x) hf

/-- Divergence of the cumulative weight sum `Q_n` for `rieszLogWeight` (harmonic series). -/
theorem tendsto_sumWeight_rieszLogWeight :
    Tendsto (sumWeight rieszLogWeight) atTop atTop := by
  have hpow : ∀ k : ℕ, (k : ℝ) / 2 ≤ sumWeight rieszLogWeight (2 ^ k) := fun k ↦ by
    induction k with
    | zero => simp [sumWeight_def]
    | succ k ih =>
      have hsub : Finset.range (2 ^ k) ⊆ Finset.range (2 ^ (k + 1)) :=
        Finset.range_mono (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
      have hsdiff : Finset.range (2 ^ (k + 1)) \ Finset.range (2 ^ k) =
          Finset.Ico (2 ^ k) (2 ^ (k + 1)) := by
        ext j; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico, not_lt]; omega
      have hsplit : sumWeight rieszLogWeight (2 ^ (k + 1)) = sumWeight rieszLogWeight (2 ^ k) +
          ∑ j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), rieszLogWeight j := by
        rw [sumWeight_def, sumWeight_def, ← Finset.sum_sdiff hsub, hsdiff, add_comm]
      have hblock : (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), rieszLogWeight j := by
        have hterm : ∀ j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
            ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ≤ rieszLogWeight j := fun j hj ↦ by
          have hj_pos : 1 ≤ j := (Nat.one_le_pow k 2 (by omega)).trans (Finset.mem_Ico.1 hj).1
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj_pos
          rw [rieszLogWeight_succ]
          exact inv_anti₀ (by positivity) (Nat.cast_le.2 (Finset.mem_Ico.1 hj).2.le)
        calc (1 / 2 : ℝ) = ((2 ^ k : ℕ) : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
              rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
              have hne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [hne]
          _ = ∑ _ ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
              rw [Finset.sum_const, Nat.card_Ico,
                show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ]; omega, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), rieszLogWeight j := Finset.sum_le_sum hterm
      rw [hsplit]; push_cast; linarith
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * B)
  refine ⟨2 ^ k, fun n hn ↦ ?_⟩
  linarith [hpow k, sumWeight_mono rieszLogWeight_nonneg hn]

/-- Divergence of `sumWeight (invCesaroWeight α)` for `0 < α`. -/
theorem tendsto_sumWeight_invCesaroWeight {α : ℝ} (hα0 : 0 < α) :
    Tendsto (sumWeight (invCesaroWeight α)) atTop atTop := by
  have hbinom_ge : ∀ k : ℕ, (1 : ℝ) ≤ cesaroBinom α k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [cesaroBinom_succ]
      have hfac : (1 : ℝ) ≤ (α + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
        rw [one_le_div (by positivity)]; linarith
      nlinarith
  have hcomp : ∀ k : ℕ, α * rieszLogWeight k ≤ invCesaroWeight α k := fun k ↦ by
    cases k with
    | zero => simp
    | succ k =>
      rw [rieszLogWeight_succ, invCesaroWeight_def]
      have h1 : α ≤ ((k + 1 : ℕ) : ℝ) * cesaroBinom (α - 1) (k + 1) := by
        rw [natCast_succ_mul_cesaroBinom_sub_one α k]; nlinarith [hbinom_ge k]
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  have hsum_le : ∀ n : ℕ, α * sumWeight rieszLogWeight n ≤ sumWeight (invCesaroWeight α) n :=
    fun n ↦ by
      rw [sumWeight_def, sumWeight_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ hcomp k
  exact tendsto_atTop_mono hsum_le (tendsto_sumWeight_rieszLogWeight.const_mul_atTop hα0)

/-- Divergence of `sumWeight (powerTWeight α)` for `0 < α`. -/
theorem tendsto_sumWeight_powerTWeight {α : ℝ} (hα0 : 0 < α) :
    Tendsto (sumWeight (powerTWeight α)) atTop atTop := by
  have hcomp : ∀ k : ℕ, rieszLogWeight k ≤ powerTWeight α k := fun k ↦ by
    cases k with
    | zero => simp
    | succ k =>
      rw [rieszLogWeight_succ, powerTWeight_succ, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k) (by linarith)
  have hsum_le : ∀ n : ℕ, sumWeight rieszLogWeight n ≤ sumWeight (powerTWeight α) n := fun n ↦ by
    rw [sumWeight_def, sumWeight_def]; exact Finset.sum_le_sum fun k _ ↦ hcomp k
  exact tendsto_atTop_mono hsum_le tendsto_sumWeight_rieszLogWeight

private lemma rieszLogMean_eq_scale_shift {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n : ℕ} (hn : 2 ≤ n)
    (f : Group m → ℂ) (x : Group m) :
    rieszLogMean m hm n f x =
      ((((1 + sumWeight rieszLogWeight n) / sumWeight rieszLogWeight n : ℝ) : ℂ)) *
        tMean m hm rieszLogShiftWeight n f x := by
  have hQ_pos : 0 < sumWeight rieszLogWeight n :=
    lt_of_lt_of_le zero_lt_one (one_le_sumWeight_rieszLogWeight hn)
  have hQs : sumWeight rieszLogShiftWeight n = 1 + sumWeight rieszLogWeight n :=
    sumWeight_rieszLogShiftWeight_eq (by omega)
  have hsum :
      ∑ k ∈ Finset.range n, (rieszLogWeight k : ℂ) * partialSum m hm k f x =
        ∑ k ∈ Finset.range n, (rieszLogShiftWeight k : ℂ) * partialSum m hm k f x := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | zero => simp [partialSum_zero]
    | succ k => simp [rieszLogShiftWeight]
  rw [rieszLogMean_def, tMean_def, tMean_def, hsum, hQs, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  have h1 : 1 + sumWeight rieszLogWeight n ≠ 0 := by linarith
  field_simp [hQ_pos.ne', h1]

/-- Corollary 1 (`\label{cor1}`, `G.Tuttberidze.tex:419-428`): for a bounded Vilenkin group,
`0 < α ≤ 1`, and `f ∈ L^1(G_m)`, `R_n f → f`, `U_n^\alpha f → f`, and `V_n^\alpha f → f` almost
everywhere. -/
theorem corollary1 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) :
    (∀ᵐ x ∂haarMeasure m hm, Tendsto (fun n ↦ rieszLogMean m hm n f x) atTop (𝓝 (f x))) ∧
    (∀ᵐ x ∂haarMeasure m hm, Tendsto (fun n ↦ invCesaroMean m hm α n f x) atTop (𝓝 (f x))) ∧
    (∀ᵐ x ∂haarMeasure m hm, Tendsto (fun n ↦ powerTMean m hm α n f x) atTop (𝓝 (f x))) := by
  refine ⟨?_, ?_, ?_⟩
  · have hreg_shift : Tendsto (sumWeight rieszLogShiftWeight) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · rw [sumWeight_rieszLogShiftWeight_eq (Nat.one_le_iff_ne_zero.2 hn0)]; linarith)
        tendsto_sumWeight_rieszLogWeight
    have hshift := corollary2 hm hbdd antitone_rieszLogShiftWeight
      (fun k ↦ (rieszLogShiftWeight_pos k).le) (rieszLogShiftWeight_pos 0) hreg_shift hf
    have hfac_tend :
        Tendsto (fun n ↦ ((((1 + sumWeight rieszLogWeight n) /
            sumWeight rieszLogWeight n : ℝ) : ℂ))) atTop (𝓝 (1 : ℂ)) := by
      have hreal : Tendsto (fun n ↦ (1 + sumWeight rieszLogWeight n) /
          sumWeight rieszLogWeight n) atTop (𝓝 (1 : ℝ)) := by
        have h1 : Tendsto (fun n ↦ (sumWeight rieszLogWeight n)⁻¹ + 1) atTop (𝓝 (0 + 1)) :=
          (tendsto_inv_atTop_zero.comp tendsto_sumWeight_rieszLogWeight).add tendsto_const_nhds
        rw [zero_add] at h1
        refine h1.congr' (eventually_atTop.2 ⟨2, fun n hn ↦ ?_⟩)
        have hQ_pos : 0 < sumWeight rieszLogWeight n :=
          lt_of_lt_of_le zero_lt_one (one_le_sumWeight_rieszLogWeight hn)
        field_simp [hQ_pos.ne']
      have hc := (Complex.continuous_ofReal.tendsto 1).comp hreal
      simpa only [Function.comp_def, Complex.ofReal_one] using hc
    filter_upwards [hshift] with x hx
    have hmul := hfac_tend.mul hx
    rw [one_mul] at hmul
    exact hmul.congr' (eventually_atTop.2
      ⟨2, fun n hn ↦ (rieszLogMean_eq_scale_shift hm hn f x).symm⟩)
  · simpa only [invCesaroMean_def] using
      corollary2 hm hbdd (antitone_invCesaroWeight hα0 hα1)
        (fun k ↦ (invCesaroWeight_pos hα0 k).le) (invCesaroWeight_pos hα0 0)
        (tendsto_sumWeight_invCesaroWeight hα0) hf
  · simpa only [powerTMean_def] using
      corollary2 hm hbdd (antitone_powerTWeight hα1) (fun k ↦ (powerTWeight_pos α k).le)
        (powerTWeight_pos α 0) (tendsto_sumWeight_powerTWeight hα0) hf

/-- Corollary 1 (`\label{cor1}`, `G.Tuttberidze.tex:419-428`) for the literal `1 / A_n^\alpha`
normalization (`invCesaroMeanPaper`): for `0 < α ≤ 1` and `f ∈ L^1(G_m)`,
`U_{n, \mathrm{paper}}^\alpha f → f` almost everywhere. -/
theorem corollary1_invCesaroPaper {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) :
    ∀ᵐ x ∂haarMeasure m hm,
      Tendsto (fun n ↦ invCesaroMeanPaper m hm α n f x) atTop (𝓝 (f x)) := by
  have hU := (corollary1 hm hbdd hα0 hα1 hf).2.1
  have hfac_real : Tendsto (fun n : ℕ ↦ (n : ℝ) / (α + (n : ℝ))) atTop (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ (α / (n : ℝ) + 1)⁻¹) atTop (𝓝 ((0 + 1 : ℝ)⁻¹)) :=
      ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds).inv₀
        (by norm_num)
    rw [zero_add, inv_one] at hinv
    refine hinv.congr' (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [div_add_one hn_ne, inv_div]
  have hfac :
      Tendsto (fun n : ℕ ↦ ((((n : ℝ) / (α + (n : ℝ)) : ℝ) : ℂ))) atTop (𝓝 (1 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto 1).comp hfac_real
  filter_upwards [hU] with x hx
  have hmul := hfac.mul hx
  rw [one_mul] at hmul
  exact hmul.congr' (eventually_atTop.2
    ⟨1, fun n hn ↦ (invCesaroMeanPaper_eq_mul_invCesaroMean m hm hα0 hn f x).symm⟩)

/-- Corollary 5 (`\label{cor5}`, `G.Tuttberidze.tex:463-468`): for a bounded Vilenkin group, a
non-decreasing non-negative sequence `q` with `∃ k₀, 0 < q k₀` and `\label{Tmeanscond}`, and
`f ∈ L^1(G_m)`, `T_n f → f` almost everywhere. -/
theorem corollary5 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {q : ℕ → ℝ} (hq_mono : Monotone q) (hq_nonneg : ∀ k, 0 ≤ q k) (hq_pos : ∃ k₀, 0 < q k₀)
    (hcond : Asymptotics.IsBigO atTop (fun n : ℕ ↦ q (n - 1) / sumWeight q n)
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)))
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) :
    ∀ᵐ x ∂haarMeasure m hm, Tendsto (fun n ↦ tMean m hm q n f x) atTop (𝓝 (f x)) := by
  obtain ⟨k₀, hk₀⟩ := hq_pos
  obtain ⟨C, hC_pos, hC⟩ := exists_div_sumWeight_le_of_isBigO hq_nonneg hcond
  have hreg : Tendsto (sumWeight q) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨M, hM⟩ := exists_nat_ge (B / q k₀)
    refine ⟨k₀ + M, fun n hn ↦ ?_⟩
    have hsub : Finset.Ico k₀ n ⊆ Finset.range n := fun k hk ↦
      Finset.mem_range.2 (Finset.mem_Ico.1 hk).2
    have hge : ((n - k₀ : ℕ) : ℝ) * q k₀ ≤ sumWeight q n := by
      rw [sumWeight_def]
      calc ((n - k₀ : ℕ) : ℝ) * q k₀
          = ∑ _ ∈ Finset.Ico k₀ n, q k₀ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Ico k₀ n, q k :=
            Finset.sum_le_sum fun k hk ↦ hq_mono (Finset.mem_Ico.1 hk).1
        _ ≤ ∑ k ∈ Finset.range n, q k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hq_nonneg k
    have hMn : (M : ℝ) ≤ ((n - k₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ n - k₀)
    have hBM : B ≤ (M : ℝ) * q k₀ := (div_le_iff₀ hk₀).1 hM
    nlinarith
  exact ae_tendsto_tMean_of_le_fejerMaximal hm hbdd hreg
    (K := ENNReal.ofReal (2 * C)) ENNReal.ofReal_lt_top
    (tMaximal_le_const_mul_fejerMaximal hm hq_mono hq_nonneg hC_pos hC) hf

/-- Corollary 6 (`\label{cor6}`, `G.Tuttberidze.tex:472-474`): for a bounded Vilenkin group,
`0 < α`, `1 ≤ β`, and `f ∈ L^1(G_m)`, `B_n^{\alpha, \beta} f → f` almost everywhere. -/
theorem corollary6 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {α : ℝ} (hα : 0 < α) {β : ℕ} (hβ : 1 ≤ β)
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) :
    ∀ᵐ x ∂haarMeasure m hm, Tendsto (fun n ↦ iterLogTMean m hm α β n f x) atTop (𝓝 (f x)) := by
  simpa only [iterLogTMean_def] using
    corollary5 hm hbdd (monotone_iterLogTWeight hα.le β) (iterLogTWeight_nonneg α β)
      ⟨1, iterLogTWeight_succ_pos α β 0⟩ (isBigO_iterLogTWeight_div_sumWeight hα hβ) hf

/-- Corollary 6 (`\label{cor6}`, `G.Tuttberidze.tex:472-474`) for the clamped natural iterated
logarithm (`clampedIterLogTMean`): for `0 < α`, `1 ≤ β`, and `f ∈ L^1(G_m)`,
`B_{n, \mathrm{clamped}}^{\alpha, \beta} f → f` almost everywhere. -/
theorem corollary6_clamped {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {α : ℝ} (hα : 0 < α) {β : ℕ} (hβ : 1 ≤ β)
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) :
    ∀ᵐ x ∂haarMeasure m hm,
      Tendsto (fun n ↦ clampedIterLogTMean m hm α β n f x) atTop (𝓝 (f x)) := by
  have hgrow := clampedIterLogTWeight_growth hα hβ
  simpa only [clampedIterLogTMean_def] using
    corollary5 hm hbdd (monotone_clampedIterLogTWeight hα.le β)
      (clampedIterLogTWeight_nonneg α β) hgrow.1 hgrow.2 hf

/-! ### Section 5: Non-vacuity witness on the Walsh group -/

/-- Non-vacuity witness: on the Walsh group `m := fun _ ↦ 2`, the standing hypotheses of
Theorems 1–2 and Corollaries 0–6 are jointly satisfied by `rieszLogWeight`,
`invCesaroWeight (1 / 2)`, `powerTWeight (1 / 2)`, `iterLogTWeight 1 1`,
`clampedIterLogTWeight 1 1`, and the non-constant integrable Vilenkin character
`vilenkinFun m 1`. -/
theorem standing_hypotheses_nonvacuous :
    let m : ℕ → ℕ := fun _ ↦ 2
    let hm : ∀ k, 2 ≤ m k := fun _ ↦ le_rfl
    IsBounded m ∧
      ((∀ k, 0 ≤ rieszLogWeight k) ∧ (∀ k, 0 < rieszLogWeight (k + 1)) ∧
        Tendsto (sumWeight rieszLogWeight) atTop atTop) ∧
      (Antitone (invCesaroWeight (1 / 2)) ∧ (∀ k, 0 ≤ invCesaroWeight (1 / 2) k) ∧
        0 < invCesaroWeight (1 / 2) 0 ∧ Tendsto (sumWeight (invCesaroWeight (1 / 2))) atTop atTop ∧
        ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
          c / (n : ℝ) ≤
            invCesaroWeight (1 / 2) (n + 1) / sumWeight (invCesaroWeight (1 / 2)) (n + 2)) ∧
      (Antitone (powerTWeight (1 / 2)) ∧ (∀ k, 0 ≤ powerTWeight (1 / 2) k) ∧
        0 < powerTWeight (1 / 2) 0 ∧ Tendsto (sumWeight (powerTWeight (1 / 2))) atTop atTop ∧
        ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
          c / (n : ℝ) ≤
            powerTWeight (1 / 2) (n + 1) / sumWeight (powerTWeight (1 / 2)) (n + 2)) ∧
      (Monotone (iterLogTWeight 1 1) ∧ (∀ k, 0 ≤ iterLogTWeight 1 1 k) ∧
        (∃ k₀, 0 < iterLogTWeight 1 1 k₀) ∧
        Asymptotics.IsBigO atTop
          (fun n : ℕ ↦ iterLogTWeight 1 1 (n - 1) / sumWeight (iterLogTWeight 1 1) n)
          (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ))) ∧
      (Monotone (clampedIterLogTWeight 1 1) ∧ (∀ k, 0 ≤ clampedIterLogTWeight 1 1 k) ∧
        (∃ k₀, 0 < clampedIterLogTWeight 1 1 k₀) ∧
        Asymptotics.IsBigO atTop
          (fun n : ℕ ↦
            clampedIterLogTWeight 1 1 (n - 1) / sumWeight (clampedIterLogTWeight 1 1) n)
          (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ))) ∧
      (Integrable (vilenkinFun m 1) (haarMeasure m hm) ∧
        ∃ x y : Group m, vilenkinFun m 1 x ≠ vilenkinFun m 1 y) := by
  dsimp only
  let m : ℕ → ℕ := fun _ ↦ 2
  let hm : ∀ k, 2 ≤ m k := fun _ ↦ le_rfl
  have hnonconst : ∃ x y : Group m, vilenkinFun m 1 x ≠ vilenkinFun m 1 y := by
    by_contra h; push Not at h
    have hint0 : ∫ x, vilenkinFun m 1 x ∂haarMeasure m hm = 0 := by
      simpa [fourierCoeff_def, vilenkinFun_zero] using fourierCoeff_vilenkinFun m hm 1 0
    have hint_const : ∫ x, vilenkinFun m 1 x ∂haarMeasure m hm = vilenkinFun m 1 0 := by
      rw [integral_congr_ae (ae_of_all _ fun x ↦ h x 0), integral_const]; simp
    have h1 := norm_vilenkinFun m 1 0
    rw [hint_const.symm.trans hint0, norm_zero] at h1; norm_num at h1
  have hclamped := clampedIterLogTWeight_growth (α := 1) (β := 1) (by norm_num) le_rfl
  refine ⟨⟨2, fun _ ⟨_, hk⟩ ↦ hk ▸ le_rfl⟩,
    ⟨rieszLogWeight_nonneg, rieszLogWeight_succ_pos, tendsto_sumWeight_rieszLogWeight⟩,
    ⟨antitone_invCesaroWeight (by norm_num) (by norm_num),
      fun k ↦ (invCesaroWeight_pos (by norm_num) k).le, invCesaroWeight_pos (by norm_num) 0,
      tendsto_sumWeight_invCesaroWeight (by norm_num), (1 / 2 : ℝ) / 3, by norm_num,
      fun _ hn ↦ invCesaroWeight_div_sumWeight_ge (by norm_num) (by norm_num) hn⟩,
    ⟨antitone_powerTWeight (by norm_num), fun k ↦ (powerTWeight_pos (1 / 2) k).le,
      powerTWeight_pos (1 / 2) 0, tendsto_sumWeight_powerTWeight (by norm_num), (1 / 2 : ℝ) / 8,
      by norm_num, fun _ hn ↦ powerTWeight_div_sumWeight_ge (by norm_num) (by norm_num) hn⟩,
    ⟨monotone_iterLogTWeight (by norm_num) 1, iterLogTWeight_nonneg 1 1,
      ⟨1, iterLogTWeight_succ_pos 1 1 0⟩, isBigO_iterLogTWeight_div_sumWeight (by norm_num) le_rfl⟩,
    ⟨monotone_clampedIterLogTWeight (by norm_num) 1, clampedIterLogTWeight_nonneg 1 1,
      hclamped.1, hclamped.2⟩,
    integrable_vilenkinFun hm 1, hnonconst⟩

end Papers.arxiv_2509_19321
