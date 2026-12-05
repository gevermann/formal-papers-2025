module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonin Novak, Andrzej Gnatowski, Premysl
   Sucha, "Urgent Samples in Clinical Laboratories: Stochastic Batching to Minimize Patient
   Turnaround Time", arXiv:2512.06820 (v2), https://arxiv.org/abs/2512.06820, DOI:
   https://doi.org/10.1007/s10729-026-09756-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Data.Fintype.Sum
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Papers.arxiv_2512_06820.Defs
public import Papers.arxiv_2512_06820.OnlinePolicies

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed

/-!
# Piecewise-Linear Transport CDFs and Stochastic Batching MIQP

Formalization of Section 4.4 (Equations `(4.1)–(4.24)` and Figure 4.4 with the `cdf_ortjip.txt`
ward data) for `arXiv:2512.06820v2`:

- **Piecewise-linear empirical CDF evaluation**: recursive knot interpolation `evalCdfPoints` and
  `evalPiecewiseLinearCdf`, exact knot recovery, endpoint clamping, `[0, 1]` range bounds,
  monotonicity, continuity, and the direct bridge `stieltjes_evalPiecewiseLinearCdf` /
  `isProbabilityMeasure_evalPiecewiseLinearCdf` to `StieltjesFunction ℝ` and its Borel
  probability measure on `ℝ`.
- **Empirical ward CDF instantiation**: the 43-knot `ortjip` transportation distribution from
  `cdf_ortjip.txt` in minutes (`ortjipCdfMinutes`) and seconds (`ortjipCdfSeconds`), verified
  against `IsPiecewiseLinearCdf`, `StieltjesFunction ℝ`, and the cropped horizon
  `cdf_ortjip_crop.txt`.
- **Stochastic two-batch MIQP `(4.1)–(4.24)`**: objective `stochasticMIQPObjective`, repaired
  feasibility predicate `IsStochasticMIQPFeasible` vs. printed literal
  `IsPrintedStochasticMIQPFeasible`, structural indicator/probability identities, universal
  feasibility (`exists_isStochasticMIQPFeasible`), DES controller coupling (`miqpOnlineAction`),
  and an `ortjip` waiting witness.
- **Compiled-source discrepancy witness**: `stochasticMIQP_softDeadlineSum_counterexample`
  demonstrating on `dxA5000Spec` and `ortjipCdfSeconds` why the printed inner sum in Equation
  `(4.15)` overpenalizes soft deadlines relative to individual expectations.

## Source correspondence

- Section 4.4, Figure 4.4, Equations `(4.1)–(4.24)` (`main_arxiv.tex` L726–888).
- `cdf_ortjip.txt`, `cdf_ortjip_crop.txt`.

## Formalization notes

- Equation `(4.15)` (`main_arxiv.tex` L848) prints an extra inner sum
  `\sum_{j \in \overline{V_t}}` inside the per-sample soft-deadline inequality
  `∀ j ∈ \overline{V_t}`; counterexample proved in
  `stochasticMIQP_softDeadlineSum_counterexample`.
- Minor notation typo in Equation `(4.4)` (L837) writes `V` for `V_t`.
-/

@[expose] public section

namespace Papers.arxiv_2512_06820

open Optimization (IsBinary)

/-! ### Piecewise-linear empirical CDF evaluation -/

section PiecewiseLinearCdfEval

/-- Evaluates a piecewise-linear function specified by sorted `(x, y)` knots `pts` with constant
endpoint clamping (`pts[0].2` below the first abscissa and `pts.getLast.2` above the last). -/
noncomputable def evalCdfPoints : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | [(_, y₀)], _ => y₀
  | (x₀, y₀) :: (x₁, y₁) :: rest, x =>
    @ite _ (x ≤ x₀) (Classical.propDecidable _) y₀
      (@ite _ (x ≤ x₁) (Classical.propDecidable _)
        (y₀ + ((x - x₀) / (x₁ - x₀)) * (y₁ - y₀))
        (evalCdfPoints ((x₁, y₁) :: rest) x))

@[simp]
lemma evalCdfPoints_nil (x : ℝ) : evalCdfPoints [] x = 0 := rfl

@[simp]
lemma evalCdfPoints_singleton (p : ℝ × ℝ) (x : ℝ) : evalCdfPoints [p] x = p.2 := rfl

lemma evalCdfPoints_of_le_head {p : ℝ × ℝ} {rest : List (ℝ × ℝ)} {x : ℝ} (hx : x ≤ p.1) :
    evalCdfPoints (p :: rest) x = p.2 := by
  cases rest with
  | nil => rfl
  | cons q tail =>
    dsimp [evalCdfPoints]
    simp only [ite_eq_left_iff]
    intro h
    exact absurd hx h

lemma evalCdfPoints_of_mem_Icc {x₀ y₀ x₁ y₁ : ℝ} {rest : List (ℝ × ℝ)} {x : ℝ}
    (h0 : x₀ ≤ x) (h1 : x ≤ x₁) (_hlt : x₀ < x₁) :
    evalCdfPoints ((x₀, y₀) :: (x₁, y₁) :: rest) x =
      y₀ + ((x - x₀) / (x₁ - x₀)) * (y₁ - y₀) := by
  rcases eq_or_lt_of_le h0 with rfl | hx₀
  · rw [evalCdfPoints_of_le_head le_rfl]
    ring
  · dsimp [evalCdfPoints]
    simp only [not_le.mpr hx₀, ↓reduceIte, h1]

lemma evalCdfPoints_of_lt {x₀ y₀ x₁ y₁ : ℝ} {rest : List (ℝ × ℝ)} {x : ℝ}
    (hlt : x₀ < x₁) (h1 : x₁ < x) :
    evalCdfPoints ((x₀, y₀) :: (x₁, y₁) :: rest) x = evalCdfPoints ((x₁, y₁) :: rest) x := by
  have hx₀ : x₀ < x := hlt.trans h1
  dsimp [evalCdfPoints]
  simp only [not_le.mpr hx₀, not_le.mpr h1, ↓reduceIte]

private lemma evalCdfPoints_pairwise_cons {a b : ℝ × ℝ} {rest : List (ℝ × ℝ)}
    (hpw : (a :: b :: rest).Pairwise fun p q ↦ p.1 < q.1 ∧ p.2 ≤ q.2) :
    a.1 < b.1 ∧ a.2 ≤ b.2 ∧ (b :: rest).Pairwise fun p q ↦ p.1 < q.1 ∧ p.2 ≤ q.2 := by
  rw [List.pairwise_cons] at hpw
  exact ⟨(hpw.1 b (by simp)).1, (hpw.1 b (by simp)).2, hpw.2⟩

private lemma seg_linear_mem_Icc {x₀ y₀ x₁ y₁ x : ℝ} (hlt : x₀ < x₁)
    (h0 : x₀ ≤ x) (h1 : x ≤ x₁) (hy : y₀ ≤ y₁) :
    y₀ ≤ y₀ + ((x - x₀) / (x₁ - x₀)) * (y₁ - y₀) ∧
      y₀ + ((x - x₀) / (x₁ - x₀)) * (y₁ - y₀) ≤ y₁ := by
  have hden : 0 < x₁ - x₀ := sub_pos.mpr hlt
  have hnum0 : 0 ≤ (x - x₀) / (x₁ - x₀) := div_nonneg (sub_nonneg.mpr h0) hden.le
  have hnum1 : (x - x₀) / (x₁ - x₀) ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hdy : 0 ≤ y₁ - y₀ := sub_nonneg.mpr hy
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hnum0 hdy)
  · have hmul : ((x - x₀) / (x₁ - x₀)) * (y₁ - y₀) ≤ 1 * (y₁ - y₀) :=
      mul_le_mul_of_nonneg_right hnum1 hdy
    linarith

lemma evalCdfPoints_of_last_le :
    ∀ {pts : List (ℝ × ℝ)} (hne : pts ≠ []),
      (pts.Pairwise fun p q ↦ p.1 < q.1) →
      ∀ {x : ℝ}, (pts.getLast hne).1 ≤ x → evalCdfPoints pts x = (pts.getLast hne).2
  | [], hne, _, _, _ => absurd rfl hne
  | [_], _, _, _, _ => rfl
  | (x₀, y₀) :: (x₁, y₁) :: rest, _, hpw, x, hx => by
    rw [List.pairwise_cons] at hpw
    have h01 : x₀ < x₁ := hpw.1 (x₁, y₁) (by simp)
    have hrest_pw : ((x₁, y₁) :: rest).Pairwise fun p q ↦ p.1 < q.1 := hpw.2
    have hlast_eq : ((x₀, y₀) :: (x₁, y₁) :: rest).getLast (by simp) =
        ((x₁, y₁) :: rest).getLast (by simp) := List.getLast_cons (by simp)
    have h1_le_last : x₁ ≤ (((x₁, y₁) :: rest).getLast (by simp)).1 := by
      cases rest with
      | nil => simp
      | cons r rs =>
        have hmem := List.getLast_mem (l := (x₁, y₁) :: r :: rs) (by simp)
        rcases List.mem_cons.mp hmem with heq | hmem'
        · rw [heq]
        · exact ((List.pairwise_cons.mp hrest_pw).1 _ hmem').le
    rw [hlast_eq] at hx ⊢
    rcases eq_or_lt_of_le (h1_le_last.trans hx) with hx1 | hx1
    · have hx1_last : x = x₁ := hx1.symm
      have hxlast : (((x₁, y₁) :: rest).getLast (by simp)).1 = x₁ :=
        le_antisymm (hx1_last ▸ hx) h1_le_last
      have htail_nil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons r rs =>
          exfalso
          have hmem := List.getLast_mem (l := (x₁, y₁) :: r :: rs) (by simp)
          rcases List.mem_cons.mp hmem with heq | hmem'
          · rw [List.getLast_cons (by simp)] at hxlast
            have hlt_last := (List.pairwise_cons.mp hrest_pw).1 _
              (List.getLast_mem (l := r :: rs) (by simp))
            have hxlast' : ((r :: rs).getLast (by simp)).1 = x₁ := by
              simpa [List.getLast_cons] using hxlast
            linarith
          · have hlt_last := (List.pairwise_cons.mp hrest_pw).1 _ hmem'
            linarith
      subst htail_nil
      rw [evalCdfPoints_of_mem_Icc (h01.le.trans hx1.le) hx1.symm.le h01, hx1.symm]
      simp only [List.getLast_singleton]
      rw [div_self (sub_ne_zero.mpr h01.ne')]
      ring
    · rw [evalCdfPoints_of_lt h01 hx1]
      exact evalCdfPoints_of_last_le (by simp) hrest_pw hx

lemma evalCdfPoints_knot :
    ∀ {pts : List (ℝ × ℝ)}, (pts.Pairwise fun p q ↦ p.1 < q.1) →
      ∀ {i : ℕ} (hi : i < pts.length), evalCdfPoints pts (pts[i].1) = pts[i].2
  | [], _, i, hi => by simp at hi
  | [_], _, 0, _ => rfl
  | [_], _, i + 1, hi => by simp at hi
  | (x₀, y₀) :: (x₁, y₁) :: rest, hpw, 0, _ => evalCdfPoints_of_le_head le_rfl
  | (x₀, y₀) :: (x₁, y₁) :: rest, hpw, i + 1, hi => by
    rw [List.pairwise_cons] at hpw
    have h01 : x₀ < x₁ := hpw.1 (x₁, y₁) (by simp)
    have hi' : i < ((x₁, y₁) :: rest).length := Nat.lt_of_succ_lt_succ hi
    cases i with
    | zero =>
      change evalCdfPoints ((x₀, y₀) :: (x₁, y₁) :: rest) x₁ = y₁
      rw [evalCdfPoints_of_mem_Icc h01.le le_rfl h01]
      rw [div_self (sub_ne_zero.mpr h01.ne')]
      ring
    | succ k =>
      have h1k : x₁ < ((x₁, y₁) :: rest)[k + 1].1 :=
        (List.pairwise_iff_getElem.mp hpw.2) 0 (k + 1) (Nat.zero_lt_succ _) hi'
          (Nat.zero_lt_succ k)
      change evalCdfPoints ((x₀, y₀) :: (x₁, y₁) :: rest) (((x₁, y₁) :: rest)[k + 1].1) =
        ((x₁, y₁) :: rest)[k + 1].2
      rw [evalCdfPoints_of_lt h01 h1k]
      exact evalCdfPoints_knot hpw.2 hi'

lemma evalCdfPoints_monotone :
    ∀ {pts : List (ℝ × ℝ)},
      (pts.Pairwise fun p q ↦ p.1 < q.1 ∧ p.2 ≤ q.2) →
      Monotone (evalCdfPoints pts)
  | [], _ => fun _ _ _ ↦ le_rfl
  | [_], _ => fun _ _ _ ↦ le_rfl
  | (x₀, y₀) :: (x₁, y₁) :: rest, hpw => by
    obtain ⟨h01, hy01, htail_pw⟩ := evalCdfPoints_pairwise_cons hpw
    have iht := evalCdfPoints_monotone htail_pw
    have hhead1 : evalCdfPoints ((x₁, y₁) :: rest) x₁ = y₁ :=
      evalCdfPoints_of_le_head le_rfl
    intro a b hab
    let f := evalCdfPoints ((x₀, y₀) :: (x₁, y₁) :: rest)
    change f a ≤ f b
    by_cases ha0 : a ≤ x₀
    · rw [show f a = y₀ from evalCdfPoints_of_le_head ha0]
      by_cases hb0 : b ≤ x₀
      · rw [show f b = y₀ from evalCdfPoints_of_le_head hb0]
      · have hb0' : x₀ ≤ b := le_of_not_ge hb0
        by_cases hb1 : b ≤ x₁
        · rw [show f b = y₀ + ((b - x₀) / (x₁ - x₀)) * (y₁ - y₀) from
            evalCdfPoints_of_mem_Icc hb0' hb1 h01]
          exact (seg_linear_mem_Icc h01 hb0' hb1 hy01).1
        · have hb1' : x₁ < b := lt_of_not_ge hb1
          rw [show f b = evalCdfPoints ((x₁, y₁) :: rest) b from evalCdfPoints_of_lt h01 hb1']
          have hle := iht hb1'.le
          rw [hhead1] at hle
          exact hy01.trans hle
    · have ha0' : x₀ ≤ a := le_of_not_ge ha0
      by_cases ha1 : a ≤ x₁
      · rw [show f a = y₀ + ((a - x₀) / (x₁ - x₀)) * (y₁ - y₀) from
          evalCdfPoints_of_mem_Icc ha0' ha1 h01]
        by_cases hb1 : b ≤ x₁
        · rw [show f b = y₀ + ((b - x₀) / (x₁ - x₀)) * (y₁ - y₀) from
            evalCdfPoints_of_mem_Icc (ha0'.trans hab) hb1 h01]
          have hden : 0 < x₁ - x₀ := sub_pos.mpr h01
          have hdiv : (a - x₀) / (x₁ - x₀) ≤ (b - x₀) / (x₁ - x₀) :=
            div_le_div_of_nonneg_right (sub_le_sub_right hab x₀) hden.le
          exact add_le_add_right (mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr hy01)) y₀
        · have hb1' : x₁ < b := lt_of_not_ge hb1
          rw [show f b = evalCdfPoints ((x₁, y₁) :: rest) b from evalCdfPoints_of_lt h01 hb1']
          have hle := iht hb1'.le
          rw [hhead1] at hle
          exact (seg_linear_mem_Icc h01 ha0' ha1 hy01).2.trans hle
      · have ha1' : x₁ < a := lt_of_not_ge ha1
        have hb1' : x₁ < b := lt_of_lt_of_le ha1' hab
        rw [show f a = evalCdfPoints ((x₁, y₁) :: rest) a from evalCdfPoints_of_lt h01 ha1',
          show f b = evalCdfPoints ((x₁, y₁) :: rest) b from evalCdfPoints_of_lt h01 hb1']
        exact iht hab

lemma evalCdfPoints_continuous :
    ∀ {pts : List (ℝ × ℝ)},
      (pts.Pairwise fun p q ↦ p.1 < q.1 ∧ p.2 ≤ q.2) →
      Continuous (evalCdfPoints pts)
  | [], _ => continuous_const
  | [_], _ => continuous_const
  | (x₀, y₀) :: (x₁, y₁) :: rest, hpw => by
    classical
    obtain ⟨h01, _, htail_pw⟩ := evalCdfPoints_pairwise_cons hpw
    have hcont_tail : Continuous (evalCdfPoints ((x₁, y₁) :: rest)) :=
      evalCdfPoints_continuous htail_pw
    have hhead1 : evalCdfPoints ((x₁, y₁) :: rest) x₁ = y₁ :=
      evalCdfPoints_of_le_head le_rfl
    let seg : ℝ → ℝ := fun x ↦ y₀ + ((x - x₀) / (x₁ - x₀)) * (y₁ - y₀)
    have hcont_seg : Continuous seg := by fun_prop
    let midFn : ℝ → ℝ := fun x ↦
      if x ≤ x₁ then seg x else evalCdfPoints ((x₁, y₁) :: rest) x
    have hcont_mid : Continuous midFn :=
      hcont_seg.if_le hcont_tail continuous_id continuous_const fun x hx ↦ by
        have hx1 : x = x₁ := hx
        subst hx1
        simp [seg, hhead1, div_self (sub_ne_zero.mpr h01.ne')]
    have hcont_full : Continuous (fun x ↦ if x ≤ x₀ then y₀ else midFn x) :=
      continuous_const.if_le hcont_mid continuous_id continuous_const fun x hx ↦ by
        have hx0 : x = x₀ := hx
        subst hx0
        simp [midFn, h01.le, seg]
    refine hcont_full.congr fun x ↦ ?_
    by_cases hx0 : x ≤ x₀
    · simp only [hx0, ↓reduceIte]
      exact (evalCdfPoints_of_le_head (p := (x₀, y₀)) hx0).symm
    · have hx0' : x₀ ≤ x := le_of_not_ge hx0
      by_cases hx1 : x ≤ x₁
      · simp [hx0, midFn, hx1, seg, evalCdfPoints_of_mem_Icc hx0' hx1 h01]
      · have hx1' : x₁ < x := lt_of_not_ge hx1
        simp [hx0, midFn, hx1, evalCdfPoints_of_lt h01 hx1']

private lemma mem_zip_fst_snd {α β : Type*} :
    ∀ {xs : List α} {ys : List β} {p : α × β}, p ∈ xs.zip ys → p.1 ∈ xs ∧ p.2 ∈ ys
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | _ :: xs, _ :: ys, p, h => by
    rw [List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨List.mem_cons_self, List.mem_cons_self⟩
    · have h' := mem_zip_fst_snd h
      exact ⟨List.mem_cons_of_mem _ h'.1, List.mem_cons_of_mem _ h'.2⟩

private lemma getLast_zip_eq {α β : Type*} :
    ∀ {xs : List α} {ys : List β} (_ : xs.length = ys.length)
      (hx : xs ≠ []) (hy : ys ≠ []) (hz : xs.zip ys ≠ []),
      (xs.zip ys).getLast hz = (xs.getLast hx, ys.getLast hy)
  | [], _, _, hx, _, _ => absurd rfl hx
  | _, [], _, _, hy, _ => absurd rfl hy
  | [_], [_], _, _, _, _ => rfl
  | _ :: _ :: _, [_], hlen, _, _, _ => by simp at hlen
  | [_], _ :: _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: x :: xs, _ :: y :: ys, hlen, _, _, _ => by
    have hlen' : (x :: xs).length = (y :: ys).length := Nat.succ.inj hlen
    have hz' : (x :: xs).zip (y :: ys) ≠ [] := by simp
    simp only [List.zip_cons_cons, List.getLast_cons (List.cons_ne_nil _ _)]
    exact getLast_zip_eq hlen' (List.cons_ne_nil x xs) (List.cons_ne_nil y ys) hz'

private lemma zip_pairwise_of_length_eq {xs ys : List ℝ} (hlen : xs.length = ys.length)
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· ≤ ·)) :
    (xs.zip ys).Pairwise fun p q ↦ p.1 < q.1 ∧ p.2 ≤ q.2 := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.pairwise_cons] at hxs hys
      rw [List.zip_cons_cons, List.pairwise_cons]
      refine ⟨fun q hq ↦ ?_, ih hlen hxs.2 hys.2⟩
      obtain ⟨hxq, hyq⟩ := mem_zip_fst_snd hq
      exact ⟨hxs.1 q.1 hxq, hys.1 q.2 hyq⟩

private lemma zip_pairwise_fst_of_length_eq {xs ys : List ℝ} (hlen : xs.length = ys.length)
    (hxs : xs.Pairwise (· < ·)) :
    (xs.zip ys).Pairwise fun p q ↦ p.1 < q.1 := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.pairwise_cons] at hxs
      rw [List.zip_cons_cons, List.pairwise_cons]
      exact ⟨fun q hq ↦ hxs.1 q.1 (mem_zip_fst_snd hq).1, ih hlen hxs.2⟩

/-- Evaluates a `PiecewiseLinearCdf` knot table at real offset `x` via piecewise-linear
interpolation with constant endpoint clamping. -/
noncomputable def evalPiecewiseLinearCdf (c : PiecewiseLinearCdf) (x : ℝ) : ℝ :=
  evalCdfPoints (c.xs.zip c.ys) x

lemma evalPiecewiseLinearCdf_def (c : PiecewiseLinearCdf) (x : ℝ) :
    evalPiecewiseLinearCdf c x = evalCdfPoints (c.xs.zip c.ys) x := rfl

/-- Below or at the first abscissa knot of an admissible `PiecewiseLinearCdf`, the evaluated CDF
equals `0`. -/
theorem evalPiecewiseLinearCdf_of_le_head {c : PiecewiseLinearCdf} (hc : IsPiecewiseLinearCdf c)
    {x : ℝ} (hxs : ∀ hx : c.xs ≠ [], x ≤ c.xs.head hx) :
    evalPiecewiseLinearCdf c x = 0 := by
  rw [isPiecewiseLinearCdf_iff] at hc
  rcases hc with ⟨hne, hlen, _, _, _, hy0, _⟩
  rcases List.exists_cons_of_ne_nil hne with ⟨x₀, xs', hx_eq⟩
  have hyne : c.ys ≠ [] := fun hy ↦ by
    rw [hy] at hlen
    exact hne (List.length_eq_zero_iff.mp hlen)
  rcases List.exists_cons_of_ne_nil hyne with ⟨y₀, ys', hy_eq⟩
  have hy0_eq : y₀ = 0 := by simpa [hy_eq] using hy0
  have hx' : x ≤ x₀ := by simpa [hx_eq] using hxs hne
  rw [evalPiecewiseLinearCdf_def, hx_eq, hy_eq, List.zip_cons_cons,
    evalCdfPoints_of_le_head hx', hy0_eq]

/-- At or above the last abscissa knot of an admissible `PiecewiseLinearCdf`, the evaluated CDF
equals `1`. -/
theorem evalPiecewiseLinearCdf_of_last_le {c : PiecewiseLinearCdf} (hc : IsPiecewiseLinearCdf c)
    {x : ℝ} (hxs : ∀ hx : c.xs ≠ [], c.xs.getLast hx ≤ x) :
    evalPiecewiseLinearCdf c x = 1 := by
  rw [isPiecewiseLinearCdf_iff] at hc
  rcases hc with ⟨hne, hlen, hxs_pw, _, _, _, hyl⟩
  have hyne : c.ys ≠ [] := fun hy ↦ by rw [hy] at hlen; exact hne (List.length_eq_zero_iff.mp hlen)
  have hzip_ne : c.xs.zip c.ys ≠ [] := by
    cases hx : c.xs <;> cases hy : c.ys <;> simp_all
  have hzip_pw : (c.xs.zip c.ys).Pairwise fun p q ↦ p.1 < q.1 :=
    zip_pairwise_fst_of_length_eq hlen hxs_pw
  have hlast_pair : (c.xs.zip c.ys).getLast hzip_ne = (c.xs.getLast hne, c.ys.getLast hyne) :=
    getLast_zip_eq hlen hne hyne hzip_ne
  have hyl_eq : c.ys.getLast hyne = 1 := by
    have := List.getLast?_eq_some_getLast hyne
    rw [hyl] at this
    exact Option.some.inj this.symm
  rw [evalPiecewiseLinearCdf_def,
    evalCdfPoints_of_last_le hzip_ne hzip_pw (by rw [hlast_pair]; exact hxs hne),
    hlast_pair, hyl_eq]

/-- At each knot abscissa `c.xs[i]`, `evalPiecewiseLinearCdf c` recovers `c.ys[i]`. -/
theorem evalPiecewiseLinearCdf_knot {c : PiecewiseLinearCdf} (hc : IsPiecewiseLinearCdf c)
    {i : ℕ} (hi : i < c.xs.length) :
    evalPiecewiseLinearCdf c (c.xs[i]) = c.ys[i]'(hc.2.1 ▸ hi) := by
  rw [isPiecewiseLinearCdf_iff] at hc
  have hzip_pw := zip_pairwise_fst_of_length_eq hc.2.1 hc.2.2.1
  have hzip_len : i < (c.xs.zip c.ys).length := by
    rw [List.length_zip, ← hc.2.1, min_self]
    exact hi
  have hknot := evalCdfPoints_knot hzip_pw hzip_len
  simp only [List.getElem_zip] at hknot
  simpa [evalPiecewiseLinearCdf_def] using hknot

lemma evalCdfPoints_segment :
    ∀ {pts : List (ℝ × ℝ)}, (pts.Pairwise fun p q ↦ p.1 < q.1) →
      ∀ {i : ℕ} (hi : i + 1 < pts.length) {x : ℝ},
        pts[i].1 ≤ x → x ≤ pts[i + 1].1 →
        evalCdfPoints pts x =
          pts[i].2 +
            ((x - pts[i].1) / (pts[i + 1].1 - pts[i].1)) * (pts[i + 1].2 - pts[i].2)
  | [], _, _, hi, _, _, _ => by simp at hi
  | [_], _, _, hi, _, _, _ => by simp at hi
  | (x₀, y₀) :: (x₁, y₁) :: rest, hpw, 0, _, _, h0, h1 => by
    have h01 : x₀ < x₁ := (List.pairwise_cons.mp hpw).1 (x₁, y₁) (by simp)
    exact evalCdfPoints_of_mem_Icc h0 h1 h01
  | (x₀, y₀) :: (x₁, y₁) :: rest, hpw, i + 1, hi, x, hx0, hx1 => by
    have hpw' := List.pairwise_cons.mp hpw
    have h01 : x₀ < x₁ := hpw'.1 (x₁, y₁) (by simp)
    have hi' : i + 1 < ((x₁, y₁) :: rest).length := Nat.lt_of_succ_lt_succ hi
    cases i with
    | zero =>
      rcases eq_or_lt_of_le hx0 with hx_eq | hx_lt
      · have hknot := evalCdfPoints_knot hpw (i := 1) (Nat.lt_of_succ_lt hi)
        rw [← hx_eq]
        simpa [sub_self, zero_div, zero_mul, add_zero] using hknot
      · rw [evalCdfPoints_of_lt h01 hx_lt]
        exact evalCdfPoints_segment hpw'.2 hi' hx0 hx1
    | succ k =>
      have h1k : x₁ < ((x₁, y₁) :: rest)[k + 1].1 :=
        (List.pairwise_iff_getElem.mp hpw'.2) 0 (k + 1) (Nat.zero_lt_succ _)
          (Nat.lt_of_succ_lt hi') (Nat.zero_lt_succ k)
      have hx_lt : x₁ < x := lt_of_lt_of_le h1k hx0
      rw [evalCdfPoints_of_lt h01 hx_lt]
      exact evalCdfPoints_segment hpw'.2 hi' hx0 hx1

/-- On any consecutive knot interval `[c.xs[i], c.xs[i + 1]]`, `evalPiecewiseLinearCdf c` agrees
with linear interpolation between `(c.xs[i], c.ys[i])` and `(c.xs[i + 1], c.ys[i + 1])`. -/
theorem evalPiecewiseLinearCdf_segment {c : PiecewiseLinearCdf} (hc : IsPiecewiseLinearCdf c)
    {i : ℕ} (hi : i + 1 < c.xs.length) {x : ℝ} (h0 : c.xs[i] ≤ x) (h1 : x ≤ c.xs[i + 1]) :
    evalPiecewiseLinearCdf c x =
      c.ys[i]'(hc.2.1 ▸ Nat.lt_of_succ_lt hi) +
        ((x - c.xs[i]) / (c.xs[i + 1] - c.xs[i])) *
          (c.ys[i + 1]'(hc.2.1 ▸ hi) - c.ys[i]'(hc.2.1 ▸ Nat.lt_of_succ_lt hi)) := by
  rw [isPiecewiseLinearCdf_iff] at hc
  have hzip_pw := zip_pairwise_fst_of_length_eq hc.2.1 hc.2.2.1
  have hzip_len : i + 1 < (c.xs.zip c.ys).length := by
    rw [List.length_zip, ← hc.2.1, min_self]
    exact hi
  have hseg := evalCdfPoints_segment hzip_pw hzip_len
    (by simpa [List.getElem_zip] using h0) (by simpa [List.getElem_zip] using h1)
  simp only [List.getElem_zip] at hseg
  simpa [evalPiecewiseLinearCdf_def] using hseg

/-- `evalPiecewiseLinearCdf c` is monotone non-decreasing on `ℝ`. -/
theorem monotone_evalPiecewiseLinearCdf {c : PiecewiseLinearCdf} (hc : IsPiecewiseLinearCdf c) :
    Monotone (evalPiecewiseLinearCdf c) := by
  rw [isPiecewiseLinearCdf_iff] at hc
  exact evalCdfPoints_monotone (zip_pairwise_of_length_eq hc.2.1 hc.2.2.1 hc.2.2.2.1)

/-- `evalPiecewiseLinearCdf c` is continuous on `ℝ`. -/
theorem continuous_evalPiecewiseLinearCdf {c : PiecewiseLinearCdf} (hc : IsPiecewiseLinearCdf c) :
    Continuous (evalPiecewiseLinearCdf c) := by
  rw [isPiecewiseLinearCdf_iff] at hc
  exact evalCdfPoints_continuous (zip_pairwise_of_length_eq hc.2.1 hc.2.2.1 hc.2.2.2.1)

/-- Every value of `evalPiecewiseLinearCdf c x` lies in `[0, 1]`. -/
theorem evalPiecewiseLinearCdf_mem_Icc {c : PiecewiseLinearCdf} (hc : IsPiecewiseLinearCdf c)
    (x : ℝ) : evalPiecewiseLinearCdf c x ∈ Set.Icc (0 : ℝ) 1 := by
  have hc' := hc
  rw [isPiecewiseLinearCdf_iff] at hc'
  have hne := hc'.1
  rcases List.exists_cons_of_ne_nil hne with ⟨x₀, xs', hx_eq⟩
  let xL := c.xs.getLast hne
  have h0_le_L : x₀ ≤ xL := by
    have hxL_eq : xL = (x₀ :: xs').getLast (by simp) := by simp [xL, hx_eq]
    cases xs' with
    | nil => simp [hxL_eq]
    | cons a as =>
      have hpw := hc'.2.2.1
      rw [hx_eq, List.pairwise_cons] at hpw
      exact (hpw.1 _ (by simp [hxL_eq])).le
  have hmono := monotone_evalPiecewiseLinearCdf hc
  have hx₀ : evalPiecewiseLinearCdf c x₀ = 0 :=
    evalPiecewiseLinearCdf_of_le_head hc fun _ ↦ by simp [hx_eq]
  have hxL : evalPiecewiseLinearCdf c xL = 1 :=
    evalPiecewiseLinearCdf_of_last_le hc fun _ ↦ le_rfl
  constructor
  · by_cases hx : x ≤ x₀
    · rw [evalPiecewiseLinearCdf_of_le_head hc fun _ ↦ by simpa [hx_eq] using hx]
    · exact hx₀ ▸ hmono (le_of_not_ge hx)
  · by_cases hx : xL ≤ x
    · rw [evalPiecewiseLinearCdf_of_last_le hc fun _ ↦ hx]
    · exact hxL ▸ hmono (le_of_not_ge hx)

/-- Canonical Mathlib `StieltjesFunction ℝ` induced by an admissible `PiecewiseLinearCdf`. -/
noncomputable def stieltjes_evalPiecewiseLinearCdf {c : PiecewiseLinearCdf}
    (hc : IsPiecewiseLinearCdf c) : StieltjesFunction ℝ where
  toFun := evalPiecewiseLinearCdf c
  mono' := monotone_evalPiecewiseLinearCdf hc
  right_continuous' _ := (continuous_evalPiecewiseLinearCdf hc).continuousWithinAt

/-- Coercion of `stieltjes_evalPiecewiseLinearCdf hc` recovers `evalPiecewiseLinearCdf c`. -/
@[simp]
lemma coe_stieltjes_evalPiecewiseLinearCdf {c : PiecewiseLinearCdf}
    (hc : IsPiecewiseLinearCdf c) :
    (stieltjes_evalPiecewiseLinearCdf hc : ℝ → ℝ) = evalPiecewiseLinearCdf c := rfl

/-- Any admissible `PiecewiseLinearCdf` tends to `0` at `-∞`. -/
lemma tendsto_evalPiecewiseLinearCdf_atBot {c : PiecewiseLinearCdf}
    (hc : IsPiecewiseLinearCdf c) :
    Filter.Tendsto (evalPiecewiseLinearCdf c) Filter.atBot (nhds 0) := by
  have hc' := hc
  rw [isPiecewiseLinearCdf_iff] at hc'
  let x₀ := c.xs.head hc'.1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_le_atBot x₀] with x hx
  exact (evalPiecewiseLinearCdf_of_le_head hc fun _ ↦ hx).symm

/-- Any admissible `PiecewiseLinearCdf` tends to `1` at `+∞`. -/
lemma tendsto_evalPiecewiseLinearCdf_atTop {c : PiecewiseLinearCdf}
    (hc : IsPiecewiseLinearCdf c) :
    Filter.Tendsto (evalPiecewiseLinearCdf c) Filter.atTop (nhds 1) := by
  have hc' := hc
  rw [isPiecewiseLinearCdf_iff] at hc'
  let xL := c.xs.getLast hc'.1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop xL] with x hx
  exact (evalPiecewiseLinearCdf_of_last_le hc fun _ ↦ hx).symm

/-- Every admissible `PiecewiseLinearCdf` induces a Borel probability measure on `ℝ` via
`StieltjesFunction.measure` whose cumulative distribution function on `(-∞, x]` equals
`evalPiecewiseLinearCdf c x`. -/
theorem isProbabilityMeasure_evalPiecewiseLinearCdf {c : PiecewiseLinearCdf}
    (hc : IsPiecewiseLinearCdf c) :
    MeasureTheory.IsProbabilityMeasure (stieltjes_evalPiecewiseLinearCdf hc).measure ∧
      ∀ x : ℝ,
        (stieltjes_evalPiecewiseLinearCdf hc).measure (Set.Iic x) =
          ENNReal.ofReal (evalPiecewiseLinearCdf c x) := by
  have hbot := tendsto_evalPiecewiseLinearCdf_atBot hc
  have htop := tendsto_evalPiecewiseLinearCdf_atTop hc
  refine ⟨(stieltjes_evalPiecewiseLinearCdf hc).isProbabilityMeasure hbot htop, fun x ↦ ?_⟩
  simpa using (stieltjes_evalPiecewiseLinearCdf hc).measure_Iic hbot x

end PiecewiseLinearCdfEval

/-! ### Empirical `ortjip` ward transportation CDF (`cdf_ortjip.txt`) -/

section OrtjipWardCdf

/-- Exact 43 `(minute, probability)` knots from `cdf_ortjip.txt`
used in Figure 4.4. -/
def ortjipCdfKnotsMinRat : List (ℚ × ℚ) :=
  [ (0, 0)
  , (11, 0.004219409282700421586)
  , (12, 0.01265822784810126563)
  , (13, 0.01687763713080168634)
  , (16, 0.02109704641350210880)
  , (17, 0.03797468354430379861)
  , (19, 0.04219409282700421759)
  , (20, 0.07172995780590717130)
  , (21, 0.09282700421940928703)
  , (22, 0.1139240506329113889)
  , (23, 0.1265822784810126667)
  , (24, 0.1645569620253164445)
  , (25, 0.2109704641350211018)
  , (26, 0.2616033755274261852)
  , (27, 0.2953586497890295370)
  , (28, 0.3248945147679324630)
  , (29, 0.3881856540084387963)
  , (30, 0.4345991561181434815)
  , (31, 0.4767932489451476852)
  , (32, 0.5443037974683544444)
  , (33, 0.5949367088607594445)
  , (34, 0.6371308016877637037)
  , (35, 0.6835443037974683334)
  , (36, 0.7215189873417721111)
  , (37, 0.7468354430379746667)
  , (38, 0.7637130801687763704)
  , (39, 0.7763713080168775926)
  , (40, 0.7890295358649789259)
  , (41, 0.8143459915611814814)
  , (42, 0.8438818565400844074)
  , (43, 0.8607594936708861111)
  , (44, 0.8902953586497890370)
  , (45, 0.9198312236286919630)
  , (49, 0.9240506329113924444)
  , (50, 0.9324894514767932963)
  , (51, 0.9493670886075948889)
  , (52, 0.9620253164556962222)
  , (53, 0.9746835443037974445)
  , (54, 0.9789029535864979259)
  , (55, 0.9831223628691982963)
  , (63, 0.9873417721518987777)
  , (64, 1)
  , (75, 1)
  ]

/-- Piecewise-linear transportation CDF for hospital ward `ortjip` in minutes (Figure 4.4). -/
noncomputable def ortjipCdfMinutes : PiecewiseLinearCdf where
  xs := ortjipCdfKnotsMinRat.map fun p ↦ (p.1 : ℝ)
  ys := ortjipCdfKnotsMinRat.map fun p ↦ (p.2 : ℝ)

/-- Piecewise-linear transportation CDF for hospital ward `ortjip` scaled to seconds (`S^B_1 - r_j`
in `(4.8)`). -/
noncomputable def ortjipCdfSeconds : PiecewiseLinearCdf where
  xs := ortjipCdfKnotsMinRat.map fun p ↦ ((p.1 * 60 : ℚ) : ℝ)
  ys := ortjipCdfKnotsMinRat.map fun p ↦ (p.2 : ℝ)

private def AdjChain {α : Type*} (r : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => r a b ∧ AdjChain r (b :: t)

private lemma pairwise_of_adjChain {α : Type*} {r : α → α → Prop}
    (htrans : ∀ {a b c : α}, r a b → r b c → r a c) :
    ∀ {l : List α}, AdjChain r l → l.Pairwise r
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton r _
  | _ :: b :: t, h => by
    have htail : (b :: t).Pairwise r := pairwise_of_adjChain (r := r) htrans h.2
    refine List.pairwise_cons.mpr ⟨fun c hc ↦ ?_, htail⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact h.1
    · exact htrans h.1 ((List.pairwise_cons.mp htail).1 c hc')

private lemma list_pairwise_map_ratCast_lt {α : Type*} {L : List α} (f : α → ℚ)
    (h : (L.map f).Pairwise (· < ·)) :
    (L.map fun a ↦ ((f a : ℚ) : ℝ)).Pairwise (· < ·) := by
  rw [List.pairwise_map] at h ⊢
  exact h.imp fun {a b} hab ↦ by exact_mod_cast hab

private lemma list_pairwise_map_ratCast_le {α : Type*} {L : List α} (f : α → ℚ)
    (h : (L.map f).Pairwise (· ≤ ·)) :
    (L.map fun a ↦ ((f a : ℚ) : ℝ)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map] at h ⊢
  exact h.imp fun {a b} hab ↦ by exact_mod_cast hab

private lemma ortjip_xs_rat_pairwise :
    (ortjipCdfKnotsMinRat.map Prod.fst).Pairwise (· < ·) := by
  refine pairwise_of_adjChain (fun hab hbc ↦ hab.trans hbc) ?_
  simp only [ortjipCdfKnotsMinRat, List.map_cons, List.map_nil, AdjChain]
  iterate 42 refine ⟨by norm_num, ?_⟩
  trivial

private lemma ortjip_xs60_rat_pairwise :
    (ortjipCdfKnotsMinRat.map fun p ↦ p.1 * 60).Pairwise (· < ·) := by
  refine pairwise_of_adjChain (fun hab hbc ↦ hab.trans hbc) ?_
  simp only [ortjipCdfKnotsMinRat, List.map_cons, List.map_nil, AdjChain]
  iterate 42 refine ⟨by norm_num, ?_⟩
  trivial

private lemma ortjip_ys_rat_pairwise :
    (ortjipCdfKnotsMinRat.map Prod.snd).Pairwise (· ≤ ·) := by
  refine pairwise_of_adjChain (fun hab hbc ↦ hab.trans hbc) ?_
  simp only [ortjipCdfKnotsMinRat, List.map_cons, List.map_nil, AdjChain]
  iterate 42 refine ⟨by norm_num, ?_⟩
  trivial

private lemma ortjip_ys_mem_Icc :
    ∀ q ∈ ortjipCdfKnotsMinRat.map Prod.snd, 0 ≤ q ∧ q ≤ 1 := by
  have hpw := ortjip_ys_rat_pairwise
  intro q hq
  rw [List.mem_map] at hq
  rcases hq with ⟨⟨x, y⟩, hmem, rfl⟩
  have hcons : ortjipCdfKnotsMinRat.map Prod.snd =
      0 :: (ortjipCdfKnotsMinRat.drop 1).map Prod.snd := by
    simp [ortjipCdfKnotsMinRat]
  have hq_ge : 0 ≤ y := by
    have hmem_map : y ∈ ortjipCdfKnotsMinRat.map Prod.snd := List.mem_map.mpr ⟨(x, y), hmem, rfl⟩
    rw [hcons, List.mem_cons] at hmem_map
    rcases hmem_map with rfl | htail
    · exact le_rfl
    · rw [hcons, List.pairwise_cons] at hpw
      exact hpw.1 y htail
  have hq_le : y ≤ 1 := by
    have hmem_map : y ∈ ortjipCdfKnotsMinRat.map Prod.snd := List.mem_map.mpr ⟨(x, y), hmem, rfl⟩
    have hne : ortjipCdfKnotsMinRat.map Prod.snd ≠ [] := by simp [ortjipCdfKnotsMinRat]
    have hlast : (ortjipCdfKnotsMinRat.map Prod.snd).getLast hne = 1 := by
      simp [ortjipCdfKnotsMinRat]
    have hle_last : ∀ {l : List ℚ} (hne' : l ≠ []), l.Pairwise (· ≤ ·) →
        ∀ a ∈ l, a ≤ l.getLast hne' := by
      intro l
      induction l with
      | nil => intro hne'; exact absurd rfl hne'
      | cons hd tl ih =>
        intro _ hpw' a ha
        cases tl with
        | nil =>
          simp only [List.mem_singleton] at ha
          rw [ha]; rfl
        | cons hd2 tl2 =>
          rw [List.mem_cons] at ha
          rw [List.getLast_cons (List.cons_ne_nil hd2 tl2)]
          rw [List.pairwise_cons] at hpw'
          rcases ha with rfl | ha'
          · exact hpw'.1 _ (List.getLast_mem (l := hd2 :: tl2) (List.cons_ne_nil hd2 tl2))
          · exact ih (List.cons_ne_nil hd2 tl2) hpw'.2 a ha'
    simpa [hlast] using hle_last hne hpw y hmem_map
  exact ⟨hq_ge, hq_le⟩

/-- `ortjipCdfMinutes` satisfies `IsPiecewiseLinearCdf`. -/
theorem isPiecewiseLinearCdf_ortjipCdfMinutes : IsPiecewiseLinearCdf ortjipCdfMinutes := by
  rw [isPiecewiseLinearCdf_iff]
  refine ⟨by decide, by simp [ortjipCdfMinutes],
    list_pairwise_map_ratCast_lt Prod.fst ortjip_xs_rat_pairwise,
    list_pairwise_map_ratCast_le Prod.snd ortjip_ys_rat_pairwise, ?_, ?_, ?_⟩
  · intro y hy
    simp only [ortjipCdfMinutes, List.mem_map] at hy
    rcases hy with ⟨p, hp, rfl⟩
    have hq := ortjip_ys_mem_Icc p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩
  · simp [ortjipCdfMinutes, ortjipCdfKnotsMinRat]
  · simp [ortjipCdfMinutes, ortjipCdfKnotsMinRat]

/-- `ortjipCdfSeconds` satisfies `IsPiecewiseLinearCdf`. -/
theorem isPiecewiseLinearCdf_ortjipCdfSeconds : IsPiecewiseLinearCdf ortjipCdfSeconds := by
  rw [isPiecewiseLinearCdf_iff]
  refine ⟨by decide, by simp [ortjipCdfSeconds],
    list_pairwise_map_ratCast_lt (fun p : ℚ × ℚ ↦ p.1 * 60) ortjip_xs60_rat_pairwise,
    list_pairwise_map_ratCast_le Prod.snd ortjip_ys_rat_pairwise, ?_, ?_, ?_⟩
  · intro y hy
    simp only [ortjipCdfSeconds, List.mem_map] at hy
    rcases hy with ⟨p, hp, rfl⟩
    have hq := ortjip_ys_mem_Icc p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩
  · simp [ortjipCdfSeconds, ortjipCdfKnotsMinRat]
  · simp [ortjipCdfSeconds, ortjipCdfKnotsMinRat]

/-- Both `ortjipCdfMinutes` and `ortjipCdfSeconds` induce Borel probability measures on `ℝ`
matching `evalPiecewiseLinearCdf` on `(-∞, x]`, with certainty (`1`) at and beyond `64` min
(`3840` s) and cropped value `0.2953586497890295370` at `27` min (`1620` s) matching
`cdf_ortjip_crop.txt`. -/
theorem ortjipCdf_spec :
    MeasureTheory.IsProbabilityMeasure
        (stieltjes_evalPiecewiseLinearCdf isPiecewiseLinearCdf_ortjipCdfMinutes).measure ∧
      (∀ x : ℝ,
        (stieltjes_evalPiecewiseLinearCdf isPiecewiseLinearCdf_ortjipCdfMinutes).measure
            (Set.Iic x) =
          ENNReal.ofReal (evalPiecewiseLinearCdf ortjipCdfMinutes x)) ∧
      MeasureTheory.IsProbabilityMeasure
        (stieltjes_evalPiecewiseLinearCdf isPiecewiseLinearCdf_ortjipCdfSeconds).measure ∧
      (∀ x : ℝ,
        (stieltjes_evalPiecewiseLinearCdf isPiecewiseLinearCdf_ortjipCdfSeconds).measure
            (Set.Iic x) =
          ENNReal.ofReal (evalPiecewiseLinearCdf ortjipCdfSeconds x)) ∧
      evalPiecewiseLinearCdf ortjipCdfMinutes 0 = 0 ∧
      evalPiecewiseLinearCdf ortjipCdfMinutes 27 = (0.2953586497890295370 : ℚ) ∧
      evalPiecewiseLinearCdf ortjipCdfMinutes 64 = 1 ∧
      evalPiecewiseLinearCdf ortjipCdfSeconds 1620 = (0.2953586497890295370 : ℚ) ∧
      evalPiecewiseLinearCdf ortjipCdfSeconds 3840 = 1 := by
  have hm := isPiecewiseLinearCdf_ortjipCdfMinutes
  have hs := isPiecewiseLinearCdf_ortjipCdfSeconds
  have hmc := isProbabilityMeasure_evalPiecewiseLinearCdf hm
  have hsc := isProbabilityMeasure_evalPiecewiseLinearCdf hs
  refine ⟨hmc.1, hmc.2, hsc.1, hsc.2, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ortjipCdfMinutes, ortjipCdfKnotsMinRat] using
      evalPiecewiseLinearCdf_knot hm (i := 0) (by decide)
  · simpa [ortjipCdfMinutes, ortjipCdfKnotsMinRat] using
      evalPiecewiseLinearCdf_knot hm (i := 14) (by decide)
  · simpa [ortjipCdfMinutes, ortjipCdfKnotsMinRat] using
      evalPiecewiseLinearCdf_knot hm (i := 41) (by decide)
  · have hx : ortjipCdfSeconds.xs[14]'(by decide) = 1620 := by
      simp [ortjipCdfSeconds, ortjipCdfKnotsMinRat]; norm_num
    have hy : ortjipCdfSeconds.ys[14]'(by decide) = (0.2953586497890295370 : ℚ) := by
      simp [ortjipCdfSeconds, ortjipCdfKnotsMinRat]
    simpa [hx, hy] using evalPiecewiseLinearCdf_knot hs (i := 14) (by decide)
  · have hx : ortjipCdfSeconds.xs[41]'(by decide) = 3840 := by
      simp [ortjipCdfSeconds, ortjipCdfKnotsMinRat]; norm_num
    have hy : ortjipCdfSeconds.ys[41]'(by decide) = 1 := by
      simp [ortjipCdfSeconds, ortjipCdfKnotsMinRat]
    simpa [hx, hy] using evalPiecewiseLinearCdf_knot hs (i := 41) (by decide)

end OrtjipWardCdf

/-! ### Stochastic two-batch MIQP `(4.1)–(4.24)` and DES controller bridge -/

section StochasticMIQPModel

variable {ιV ιVb : Type*}

/-- Objective function `(4.1)` (`L832–833`) of the stochastic two-batch MIQP: sum of
available vital flow times plus expected flow times of transiting vitals plus `M`-weighted soft
deadline violation slacks. -/
def stochasticMIQPObjective [Fintype ιV] [Fintype ιVb]
    (sampleV : ιV → LabSample) (sampleVb : ιVb → LabSample)
    (δ M : ℝ) (v : StochasticMIQPVars ιV ιVb) : ℝ :=
  (∑ j : ιV, (v.C j - (sampleV j).regTime)) +
    (∑ j : ιVb, (v.prp1 j * (v.sb1 + δ + (sampleVb j).procTime - (sampleVb j).regTime) +
      v.prp2 j * (v.sb2 + δ + (sampleVb j).procTime - (sampleVb j).regTime))) +
    M * ((∑ j : ιV, v.xi j) + ∑ j : ιVb, v.xib j)

lemma stochasticMIQPObjective_def [Fintype ιV] [Fintype ιVb]
    (sampleV : ιV → LabSample) (sampleVb : ιVb → LabSample)
    (δ M : ℝ) (v : StochasticMIQPVars ιV ιVb) :
    stochasticMIQPObjective sampleV sampleVb δ M v =
      (∑ j : ιV, (v.C j - (sampleV j).regTime)) +
        (∑ j : ιVb, (v.prp1 j * (v.sb1 + δ + (sampleVb j).procTime - (sampleVb j).regTime) +
          v.prp2 j * (v.sb2 + δ + (sampleVb j).procTime - (sampleVb j).regTime))) +
        M * ((∑ j : ιV, v.xi j) + ∑ j : ιVb, v.xib j) := rfl

/-- Repaired feasibility predicate for the stochastic two-batch MIQP `(4.2)–(4.24)` (`L835–858`),
with the per-sample soft-deadline bound (Equation `(4.15)` without the spurious inner
sum over `\overline{V}_t`) for transiting samples. -/
def IsStochasticMIQPFeasible [Fintype ιV] [Fintype ιVb]
    (sampleV : ιV → LabSample) (sampleVb : ιVb → LabSample)
    (cdf : ιVb → ℝ → ℝ) (spec : CentrifugeSpec) (t sb0 D : ℝ)
    (v : StochasticMIQPVars ιV ιVb) : Prop :=
  max t (sb0 + spec.cycleTime) ≤ v.sb1 ∧
    v.sb1 + spec.cycleTime ≤ v.sb2 ∧
    (∑ j : ιV, v.y1 j) + (∑ j : ιVb, v.prp1 j) ≤ (spec.capacity : ℝ) ∧
    (∀ j : ιV, v.y1 j + v.y2 j = 1) ∧
    (∀ j : ιV, v.y1 j = 1 → v.C j = v.sb1 + spec.cycleTime + (sampleV j).procTime) ∧
    (∀ j : ιV, v.y2 j = 1 → v.C j = v.sb2 + spec.cycleTime + (sampleV j).procTime) ∧
    (∀ j : ιVb, v.pr1 j = cdf j (v.sb1 - (sampleVb j).regTime)) ∧
    (∀ j : ιVb, v.pr1 j = 1 - v.pr2 j) ∧
    (∀ j : ιVb, v.yb2 j = 1 → v.prp1 j = 0) ∧
    (∀ j : ιVb, v.yb2 j = 1 → v.prp2 j = 1) ∧
    (∀ j : ιVb, v.yb2 j = 0 → v.prp1 j = v.pr1 j) ∧
    (∀ j : ιVb, v.yb2 j = 0 → v.prp2 j = v.pr2 j) ∧
    (∀ j : ιV, v.C j - (sampleV j).regTime ≤ D + v.xi j) ∧
    (∀ j : ιVb,
      v.prp1 j * (v.sb1 + spec.cycleTime + (sampleVb j).procTime - (sampleVb j).regTime) +
        v.prp2 j * (v.sb2 + spec.cycleTime + (sampleVb j).procTime - (sampleVb j).regTime) ≤
        D + v.xib j) ∧
    (∀ j : ιV, IsBinary (v.y1 j) ∧ IsBinary (v.y2 j)) ∧
    (∀ j : ιVb, IsBinary (v.yb2 j)) ∧
    0 ≤ v.sb1 ∧ 0 ≤ v.sb2 ∧
    (∀ j : ιV, 0 ≤ v.C j) ∧
    (∀ j : ιVb, v.pr1 j ∈ Set.Icc (0 : ℝ) 1 ∧ v.pr2 j ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ j : ιVb, v.prp1 j ∈ Set.Icc (0 : ℝ) 1 ∧ v.prp2 j ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ j : ιV, 0 ≤ v.xi j) ∧
    (∀ j : ιVb, 0 ≤ v.xib j)

lemma isStochasticMIQPFeasible_def [Fintype ιV] [Fintype ιVb]
    (sampleV : ιV → LabSample) (sampleVb : ιVb → LabSample)
    (cdf : ιVb → ℝ → ℝ) (spec : CentrifugeSpec) (t sb0 D : ℝ)
    (v : StochasticMIQPVars ιV ιVb) :
    IsStochasticMIQPFeasible sampleV sampleVb cdf spec t sb0 D v =
      (max t (sb0 + spec.cycleTime) ≤ v.sb1 ∧
        v.sb1 + spec.cycleTime ≤ v.sb2 ∧
        (∑ j : ιV, v.y1 j) + (∑ j : ιVb, v.prp1 j) ≤ (spec.capacity : ℝ) ∧
        (∀ j : ιV, v.y1 j + v.y2 j = 1) ∧
        (∀ j : ιV, v.y1 j = 1 → v.C j = v.sb1 + spec.cycleTime + (sampleV j).procTime) ∧
        (∀ j : ιV, v.y2 j = 1 → v.C j = v.sb2 + spec.cycleTime + (sampleV j).procTime) ∧
        (∀ j : ιVb, v.pr1 j = cdf j (v.sb1 - (sampleVb j).regTime)) ∧
        (∀ j : ιVb, v.pr1 j = 1 - v.pr2 j) ∧
        (∀ j : ιVb, v.yb2 j = 1 → v.prp1 j = 0) ∧
        (∀ j : ιVb, v.yb2 j = 1 → v.prp2 j = 1) ∧
        (∀ j : ιVb, v.yb2 j = 0 → v.prp1 j = v.pr1 j) ∧
        (∀ j : ιVb, v.yb2 j = 0 → v.prp2 j = v.pr2 j) ∧
        (∀ j : ιV, v.C j - (sampleV j).regTime ≤ D + v.xi j) ∧
        (∀ j : ιVb,
          v.prp1 j * (v.sb1 + spec.cycleTime + (sampleVb j).procTime - (sampleVb j).regTime) +
            v.prp2 j * (v.sb2 + spec.cycleTime + (sampleVb j).procTime - (sampleVb j).regTime) ≤
            D + v.xib j) ∧
        (∀ j : ιV, IsBinary (v.y1 j) ∧ IsBinary (v.y2 j)) ∧
        (∀ j : ιVb, IsBinary (v.yb2 j)) ∧
        0 ≤ v.sb1 ∧ 0 ≤ v.sb2 ∧
        (∀ j : ιV, 0 ≤ v.C j) ∧
        (∀ j : ιVb, v.pr1 j ∈ Set.Icc (0 : ℝ) 1 ∧ v.pr2 j ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ j : ιVb, v.prp1 j ∈ Set.Icc (0 : ℝ) 1 ∧ v.prp2 j ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ j : ιV, 0 ≤ v.xi j) ∧
        (∀ j : ιVb, 0 ≤ v.xib j)) := rfl

/-- Literal printed constraint system `(4.2)–(4.24)` reproducing the double sum over
`\overline{V}_t` inside Equation `(4.15)` (`main_arxiv.tex` L848). -/
def IsPrintedStochasticMIQPFeasible [Fintype ιV] [Fintype ιVb]
    (sampleV : ιV → LabSample) (sampleVb : ιVb → LabSample)
    (cdf : ιVb → ℝ → ℝ) (spec : CentrifugeSpec) (t sb0 D : ℝ)
    (v : StochasticMIQPVars ιV ιVb) : Prop :=
  max t (sb0 + spec.cycleTime) ≤ v.sb1 ∧
    v.sb1 + spec.cycleTime ≤ v.sb2 ∧
    (∑ j : ιV, v.y1 j) + (∑ j : ιVb, v.prp1 j) ≤ (spec.capacity : ℝ) ∧
    (∀ j : ιV, v.y1 j + v.y2 j = 1) ∧
    (∀ j : ιV, v.y1 j = 1 → v.C j = v.sb1 + spec.cycleTime + (sampleV j).procTime) ∧
    (∀ j : ιV, v.y2 j = 1 → v.C j = v.sb2 + spec.cycleTime + (sampleV j).procTime) ∧
    (∀ j : ιVb, v.pr1 j = cdf j (v.sb1 - (sampleVb j).regTime)) ∧
    (∀ j : ιVb, v.pr1 j = 1 - v.pr2 j) ∧
    (∀ j : ιVb, v.yb2 j = 1 → v.prp1 j = 0) ∧
    (∀ j : ιVb, v.yb2 j = 1 → v.prp2 j = 1) ∧
    (∀ j : ιVb, v.yb2 j = 0 → v.prp1 j = v.pr1 j) ∧
    (∀ j : ιVb, v.yb2 j = 0 → v.prp2 j = v.pr2 j) ∧
    (∀ j : ιV, v.C j - (sampleV j).regTime ≤ D + v.xi j) ∧
    (∀ j₀ : ιVb,
      (∑ j : ιVb,
        (v.prp1 j * (v.sb1 + spec.cycleTime + (sampleVb j).procTime - (sampleVb j).regTime) +
          v.prp2 j * (v.sb2 + spec.cycleTime + (sampleVb j).procTime - (sampleVb j).regTime))) ≤
        D + v.xib j₀) ∧
    (∀ j : ιV, IsBinary (v.y1 j) ∧ IsBinary (v.y2 j)) ∧
    (∀ j : ιVb, IsBinary (v.yb2 j)) ∧
    0 ≤ v.sb1 ∧ 0 ≤ v.sb2 ∧
    (∀ j : ιV, 0 ≤ v.C j) ∧
    (∀ j : ιVb, v.pr1 j ∈ Set.Icc (0 : ℝ) 1 ∧ v.pr2 j ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ j : ιVb, v.prp1 j ∈ Set.Icc (0 : ℝ) 1 ∧ v.prp2 j ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ j : ιV, 0 ≤ v.xi j) ∧
    (∀ j : ιVb, 0 ≤ v.xib j)

lemma isPrintedStochasticMIQPFeasible_def [Fintype ιV] [Fintype ιVb]
    (sampleV : ιV → LabSample) (sampleVb : ιVb → LabSample)
    (cdf : ιVb → ℝ → ℝ) (spec : CentrifugeSpec) (t sb0 D : ℝ)
    (v : StochasticMIQPVars ιV ιVb) :
    IsPrintedStochasticMIQPFeasible sampleV sampleVb cdf spec t sb0 D v =
      (max t (sb0 + spec.cycleTime) ≤ v.sb1 ∧
        v.sb1 + spec.cycleTime ≤ v.sb2 ∧
        (∑ j : ιV, v.y1 j) + (∑ j : ιVb, v.prp1 j) ≤ (spec.capacity : ℝ) ∧
        (∀ j : ιV, v.y1 j + v.y2 j = 1) ∧
        (∀ j : ιV, v.y1 j = 1 → v.C j = v.sb1 + spec.cycleTime + (sampleV j).procTime) ∧
        (∀ j : ιV, v.y2 j = 1 → v.C j = v.sb2 + spec.cycleTime + (sampleV j).procTime) ∧
        (∀ j : ιVb, v.pr1 j = cdf j (v.sb1 - (sampleVb j).regTime)) ∧
        (∀ j : ιVb, v.pr1 j = 1 - v.pr2 j) ∧
        (∀ j : ιVb, v.yb2 j = 1 → v.prp1 j = 0) ∧
        (∀ j : ιVb, v.yb2 j = 1 → v.prp2 j = 1) ∧
        (∀ j : ιVb, v.yb2 j = 0 → v.prp1 j = v.pr1 j) ∧
        (∀ j : ιVb, v.yb2 j = 0 → v.prp2 j = v.pr2 j) ∧
        (∀ j : ιV, v.C j - (sampleV j).regTime ≤ D + v.xi j) ∧
        (∀ j₀ : ιVb,
          (∑ j : ιVb,
            (v.prp1 j * (v.sb1 + spec.cycleTime + (sampleVb j).procTime - (sampleVb j).regTime) +
              v.prp2 j * (v.sb2 + spec.cycleTime + (sampleVb j).procTime - (sampleVb j).regTime))) ≤
            D + v.xib j₀) ∧
        (∀ j : ιV, IsBinary (v.y1 j) ∧ IsBinary (v.y2 j)) ∧
        (∀ j : ιVb, IsBinary (v.yb2 j)) ∧
        0 ≤ v.sb1 ∧ 0 ≤ v.sb2 ∧
        (∀ j : ιV, 0 ≤ v.C j) ∧
        (∀ j : ιVb, v.pr1 j ∈ Set.Icc (0 : ℝ) 1 ∧ v.pr2 j ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ j : ιVb, v.prp1 j ∈ Set.Icc (0 : ℝ) 1 ∧ v.prp2 j ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ j : ιV, 0 ≤ v.xi j) ∧
        (∀ j : ιVb, 0 ≤ v.xib j)) := rfl

section StructureProperties

variable [Fintype ιV] [Fintype ιVb]
variable {sampleV : ιV → LabSample} {sampleVb : ιVb → LabSample}
variable {cdf : ιVb → ℝ → ℝ} {spec : CentrifugeSpec} {t sb0 D : ℝ}
variable {v : StochasticMIQPVars ιV ιVb}

/-- Every available sample is uniquely assigned to batch 1 (`y1 = 1, y2 = 0`) or batch 2
(`y1 = 0, y2 = 1`). -/
theorem IsStochasticMIQPFeasible.y_dichotomy
    (hf : IsStochasticMIQPFeasible sampleV sampleVb cdf spec t sb0 D v) (j : ιV) :
    (v.y1 j = 1 ∧ v.y2 j = 0) ∨ (v.y1 j = 0 ∧ v.y2 j = 1) := by
  have hsum := hf.2.2.2.1 j
  have hbin := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j
  rcases hbin.1 with hy1 | hy1
  · exact Or.inr ⟨hy1, by linarith⟩
  · exact Or.inl ⟨hy1, by linarith⟩

/-- Explicit bilinear completion identity for available vital samples `(4.5)–(4.7)`. -/
theorem IsStochasticMIQPFeasible.completion_eq
    (hf : IsStochasticMIQPFeasible sampleV sampleVb cdf spec t sb0 D v) (j : ιV) :
    v.C j = v.y1 j * (v.sb1 + spec.cycleTime + (sampleV j).procTime) +
      v.y2 j * (v.sb2 + spec.cycleTime + (sampleV j).procTime) := by
  rcases hf.y_dichotomy j with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf.2.2.2.2.1 j h1, h1, h2]; ring
  · rw [hf.2.2.2.2.2.1 j h2, h1, h2]; ring

/-- Conservation of decision-conditioned inclusion probabilities across batches 1 and 2
(`prp1 j + prp2 j = 1`). -/
theorem IsStochasticMIQPFeasible.prp1_add_prp2_eq_one
    (hf : IsStochasticMIQPFeasible sampleV sampleVb cdf spec t sb0 D v) (j : ιVb) :
    v.prp1 j + v.prp2 j = 1 := by
  have hyb := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j
  rcases hyb with h0 | h1
  · rw [hf.2.2.2.2.2.2.2.2.2.2.1 j h0, hf.2.2.2.2.2.2.2.2.2.2.2.1 j h0]
    have hpr := hf.2.2.2.2.2.2.2.1 j
    linarith
  · rw [hf.2.2.2.2.2.2.2.2.1 j h1, hf.2.2.2.2.2.2.2.2.2.1 j h1]
    norm_num

/-- Equivalent bilinear representation of indicator constraints `(4.10)–(4.13)`:
`prp1 j = (1 - yb2 j) * pr1 j` and `prp2 j = (1 - yb2 j) * pr2 j + yb2 j`. -/
theorem IsStochasticMIQPFeasible.prp_eq_bilinear
    (hf : IsStochasticMIQPFeasible sampleV sampleVb cdf spec t sb0 D v) (j : ιVb) :
    v.prp1 j = (1 - v.yb2 j) * v.pr1 j ∧
      v.prp2 j = (1 - v.yb2 j) * v.pr2 j + v.yb2 j := by
  have hyb := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j
  rcases hyb with h0 | h1
  · rw [hf.2.2.2.2.2.2.2.2.2.2.1 j h0, hf.2.2.2.2.2.2.2.2.2.2.2.1 j h0, h0]
    constructor <;> ring
  · rw [hf.2.2.2.2.2.2.2.2.1 j h1, hf.2.2.2.2.2.2.2.2.2.1 j h1, h1]
    constructor <;> ring

/-- Soft-deadline slack lower bounds `(4.14)–(4.15)` and `(4.23)–(4.24)`. -/
theorem IsStochasticMIQPFeasible.slack_ge_max
    (hf : IsStochasticMIQPFeasible sampleV sampleVb cdf spec t sb0 D v) :
    (∀ j : ιV, max 0 (v.C j - (sampleV j).regTime - D) ≤ v.xi j) ∧
      (∀ j : ιVb,
        max 0 (v.prp1 j * (v.sb1 + spec.cycleTime + (sampleVb j).procTime - (sampleVb j).regTime) +
          v.prp2 j * (v.sb2 + spec.cycleTime + (sampleVb j).procTime - (sampleVb j).regTime) - D) ≤
          v.xib j) := by
  refine ⟨fun j ↦ max_le (hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j) ?_,
    fun j ↦ max_le (hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j) ?_⟩
  · linarith [hf.2.2.2.2.2.2.2.2.2.2.2.2.1 j]
  · linarith [hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j]

end StructureProperties

/-- Global feasibility (`L1089`): for any finite instance with nonnegative `t`, cycle time `δ`,
available sample processing times `p_j`, and `[0, 1]`-valued arrival CDFs, postponing all samples
to batch 2 satisfies every constraint of `IsStochasticMIQPFeasible`, unconditionally in `N`. -/
theorem exists_isStochasticMIQPFeasible [Fintype ιV] [Fintype ιVb]
    (sampleV : ιV → LabSample) (sampleVb : ιVb → LabSample)
    (cdf : ιVb → ℝ → ℝ) (spec : CentrifugeSpec) (t sb0 D : ℝ)
    (ht : 0 ≤ t) (hδ : 0 ≤ spec.cycleTime)
    (hpV : ∀ j : ιV, 0 ≤ (sampleV j).procTime)
    (hcdf : ∀ j : ιVb, ∀ x : ℝ, cdf j x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ v : StochasticMIQPVars ιV ιVb,
      IsStochasticMIQPFeasible sampleV sampleVb cdf spec t sb0 D v := by
  let s1 := max t (sb0 + spec.cycleTime)
  let s2 := s1 + spec.cycleTime
  let Cfn : ιV → ℝ := fun j ↦ s2 + spec.cycleTime + (sampleV j).procTime
  let v : StochasticMIQPVars ιV ιVb :=
    { sb1 := s1
      sb2 := s2
      y1 := fun _ ↦ 0
      y2 := fun _ ↦ 1
      C := Cfn
      xi := fun j ↦ max 0 (Cfn j - (sampleV j).regTime - D)
      yb2 := fun _ ↦ 1
      pr1 := fun j ↦ cdf j (s1 - (sampleVb j).regTime)
      pr2 := fun j ↦ 1 - cdf j (s1 - (sampleVb j).regTime)
      prp1 := fun _ ↦ 0
      prp2 := fun _ ↦ 1
      xib := fun j ↦ max 0 (s2 + spec.cycleTime + (sampleVb j).procTime -
        (sampleVb j).regTime - D) }
  have hs1 : 0 ≤ s1 := ht.trans (le_max_left _ _)
  have hs2 : 0 ≤ s2 := by dsimp [s2]; linarith
  refine ⟨v, le_rfl, le_rfl, ?_, fun _ ↦ by simp [v], fun _ h1 ↦ by simp [v] at h1,
    fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ by dsimp [v]; ring, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ h0 ↦ by simp [v] at h0, fun _ h0 ↦ by simp [v] at h0,
    fun j ↦ by simp only [v]; linarith [le_max_right (0 : ℝ) (Cfn j - (sampleV j).regTime - D)],
    fun j ↦ ?_,
    fun _ ↦ ⟨Optimization.isBinary_zero, Optimization.isBinary_one⟩,
    fun _ ↦ Optimization.isBinary_one, hs1, hs2,
    fun j ↦ by dsimp [v, Cfn]; linarith [hpV j],
    fun j ↦ ⟨hcdf j _,
      ⟨by linarith [(hcdf j (s1 - (sampleVb j).regTime)).2],
        by linarith [(hcdf j (s1 - (sampleVb j).regTime)).1]⟩⟩,
    fun _ ↦ ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩,
    fun _ ↦ le_max_left _ _, fun _ ↦ le_max_left _ _⟩
  · simp [v]
  · simp only [v, zero_mul, zero_add, one_mul]
    linarith [le_max_right (0 : ℝ) (s2 + spec.cycleTime + (sampleVb j).procTime -
      (sampleVb j).regTime - D)]

/-- Concrete online DES dispatching decision derived from a stochastic MIQP solution `v`
(`L862–870`): if no vital samples are available or in transit (`inTransitVitals = []` and
`availVitals = []`), falls back to `lookAheadStep`; otherwise schedules wakeup at `v.sb1` when
`st.now < v.sb1` or dispatches `y1 = 1` vitals filled up to `spec.capacity` by Priority-FIFO
over the rest of `st.available`. -/
noncomputable def miqpOnlineAction {J ιV ιVb : Type*} (sample : J → LabSample)
    (spec : CentrifugeSpec) (vitalTimeout nonVitalTimeout minAge lastArr : ℝ)
    (st : DESState J) (availVitals : List J) (inTransitVitals : List J)
    (vitalIdx : J → Option ιV) (v : StochasticMIQPVars ιV ιVb) : DispatchAction J :=
  if availVitals.isEmpty && inTransitVitals.isEmpty then
    lookAheadStep sample spec vitalTimeout nonVitalTimeout minAge lastArr st
  else if isCentrifugeIdle spec st && !st.available.isEmpty then
    if @decide (st.now < v.sb1) (Classical.propDecidable _) then
      .scheduleWakeup v.sb1
    else
      let chosenVitals := (st.available.filter fun j ↦
        match vitalIdx j with
        | some i => @decide (v.y1 i = 1) (Classical.propDecidable _)
        | none => false).take spec.capacity
      let restAvail := st.available.filter fun j ↦
        !@decide (j ∈ chosenVitals) (Classical.propDecidable _)
      let filler :=
        selectPriorityFifoBatch sample (spec.capacity - chosenVitals.length) restAvail
      .startBatch (chosenVitals ++ filler)
  else
    .wait

lemma miqpOnlineAction_def {J ιV ιVb : Type*} (sample : J → LabSample)
    (spec : CentrifugeSpec) (vitalTimeout nonVitalTimeout minAge lastArr : ℝ)
    (st : DESState J) (availVitals : List J) (inTransitVitals : List J)
    (vitalIdx : J → Option ιV) (v : StochasticMIQPVars ιV ιVb) :
    miqpOnlineAction sample spec vitalTimeout nonVitalTimeout minAge lastArr st
        availVitals inTransitVitals vitalIdx v =
      (if availVitals.isEmpty && inTransitVitals.isEmpty then
        lookAheadStep sample spec vitalTimeout nonVitalTimeout minAge lastArr st
      else if isCentrifugeIdle spec st && !st.available.isEmpty then
        if @decide (st.now < v.sb1) (Classical.propDecidable _) then
          .scheduleWakeup v.sb1
        else
          let chosenVitals := (st.available.filter fun j ↦
            match vitalIdx j with
            | some i => @decide (v.y1 i = 1) (Classical.propDecidable _)
            | none => false).take spec.capacity
          let restAvail := st.available.filter fun j ↦
            !@decide (j ∈ chosenVitals) (Classical.propDecidable _)
          let filler :=
            selectPriorityFifoBatch sample (spec.capacity - chosenVitals.length) restAvail
          .startBatch (chosenVitals ++ filler)
      else
        .wait) := rfl

/-- When no vital samples are available or in transit (`L869–870`), `miqpOnlineAction` coincides
with `lookAheadStep`. -/
theorem miqpOnlineAction_no_vitals {J ιV ιVb : Type*} (sample : J → LabSample)
    (spec : CentrifugeSpec) (vitalTimeout nonVitalTimeout minAge lastArr : ℝ)
    (st : DESState J) (vitalIdx : J → Option ιV) (v : StochasticMIQPVars ιV ιVb) :
    miqpOnlineAction sample spec vitalTimeout nonVitalTimeout minAge lastArr st [] [] vitalIdx v =
      lookAheadStep sample spec vitalTimeout nonVitalTimeout minAge lastArr st := by
  simp [miqpOnlineAction_def]

/-- Every batch launched by `miqpOnlineAction` respects centrifuge capacity `spec.capacity`. -/
theorem miqpOnlineAction_batch_card_le {J ιV ιVb : Type*} (sample : J → LabSample)
    (spec : CentrifugeSpec) (vitalTimeout nonVitalTimeout minAge lastArr : ℝ)
    (st : DESState J) (availVitals inTransitVitals : List J)
    (vitalIdx : J → Option ιV) (v : StochasticMIQPVars ιV ιVb) {batch : List J}
    (h : miqpOnlineAction sample spec vitalTimeout nonVitalTimeout minAge lastArr st
      availVitals inTransitVitals vitalIdx v = .startBatch batch) :
    batch.length ≤ spec.capacity := by
  classical
  rw [miqpOnlineAction_def] at h
  split_ifs at h with hno _ _
  · exact lookAheadStep_batch_card_le sample spec vitalTimeout nonVitalTimeout minAge lastArr st h
  · cases h
    rw [List.length_append]
    let chosenVitals := (st.available.filter fun j ↦
      match vitalIdx j with
      | some i => @decide (v.y1 i = 1) (Classical.propDecidable _)
      | none => false).take spec.capacity
    have h1 : chosenVitals.length ≤ spec.capacity := List.length_take_le _ _
    have h2 := selectPriorityFifoBatch_length_le sample
      (spec.capacity - chosenVitals.length)
      (st.available.filter fun j ↦ !@decide (j ∈ chosenVitals) (Classical.propDecidable _))
    change chosenVitals.length +
        (selectPriorityFifoBatch sample (spec.capacity - chosenVitals.length)
          (st.available.filter fun j ↦
            !@decide (j ∈ chosenVitals) (Classical.propDecidable _))).length ≤
      spec.capacity
    omega

/-- Any wakeup scheduled by `miqpOnlineAction` from an MIQP-feasible `v` satisfies `st.now ≤ w`
(Figure 4.1, L524–526). -/
theorem miqpOnlineAction_wakeup_ge_now {J ιV ιVb : Type*} [Fintype ιV] [Fintype ιVb]
    (sample : J → LabSample) (sampleV : ιV → LabSample) (sampleVb : ιVb → LabSample)
    (cdf : ιVb → ℝ → ℝ) (spec : CentrifugeSpec) (vitalTimeout nonVitalTimeout minAge lastArr : ℝ)
    (sb0 D : ℝ) (st : DESState J) (availVitals inTransitVitals : List J)
    (vitalIdx : J → Option ιV) (v : StochasticMIQPVars ιV ιVb) {w : ℝ}
    (hfeas : IsStochasticMIQPFeasible sampleV sampleVb cdf spec st.now sb0 D v)
    (hw : miqpOnlineAction sample spec vitalTimeout nonVitalTimeout minAge lastArr st
      availVitals inTransitVitals vitalIdx v = .scheduleWakeup w) :
    st.now ≤ w := by
  classical
  rw [miqpOnlineAction_def] at hw
  split_ifs at hw with hno hidle hlt
  · rw [lookAheadStep_def] at hw
    dsimp only at hw
    by_cases h1 : (isCentrifugeIdle spec st && !st.available.isEmpty) = true
    · simp only [h1, ↓reduceIte] at hw
      by_cases h2 :
          ((decide (spec.capacity ≤ st.available.length) ||
              (st.available.any fun j ↦ decide ((sample j).priority = Priority.vital)) &&
                (consideredVitals sample minAge st).isEmpty ||
              @decide (lastArr + thresholdActiveTimeout sample vitalTimeout nonVitalTimeout
                st.available ≤ st.now) (Classical.propDecidable _) &&
                (consideredVitals sample minAge st).isEmpty ||
              @decide (lastArr + thresholdActiveTimeout sample vitalTimeout nonVitalTimeout
                st.available ≤ st.now) (Classical.propDecidable _) &&
                st.available.any fun j ↦ decide ((sample j).priority = Priority.vital)) =
            true)
      · simp only [h2, ↓reduceIte] at hw; cases hw
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hw
        by_cases h3 :
            ((!@decide (lastArr + thresholdActiveTimeout sample vitalTimeout nonVitalTimeout
              st.available ≤ st.now) (Classical.propDecidable _)) = true)
        · simp only [h3, ↓reduceIte] at hw
          cases hw
          by_contra hlt'
          have hle : lastArr +
              thresholdActiveTimeout sample vitalTimeout nonVitalTimeout st.available ≤ st.now :=
            (not_le.mp hlt').le
          simp only [@decide_eq_true _ (Classical.propDecidable _) hle, Bool.not_true] at h3
          exact Bool.noConfusion h3
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hw; cases hw
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hw; cases hw
  · cases hw
    exact (le_max_left st.now (sb0 + spec.cycleTime)).trans hfeas.1

end StochasticMIQPModel

/-! ### Empirical `ortjip` waiting witness and Equation `(4.15)` counterexample -/

section WitnessesAndErratum

/-- Concrete optimal waiting witness using `dxA5000Spec` (`N = 56`, `δ = 900` s) and
`ortjipCdfSeconds` (`cdf_ortjip.txt`): at `t = 1860` s (`31` min), with `1` available vital sample
(`r = 1800, τ = 60, p = 300`) and `80` transiting vital samples (`r = 0, p = 300`), both immediate
dispatch (`sb1 = 1860`, `pr1 = 0.4767932489451476852`, total batch-1 expectation `39.14` ≤ `56`)
and delaying 1 minute (`sb1 = 1920`, `pr1 = 0.5443037974683544444`, total batch-1 expectation
`44.54` ≤ `56`) are MIQP-feasible, and delaying strictly lowers `stochasticMIQPObjective` because
`80 * 900 * (0.5443037974683544444 - 0.4767932489451476852) = 4860.759... > 81 * 60 = 4860`. -/
theorem stochasticMIQP_ortjip_wait_witness :
    let sampleV : Unit → LabSample := fun _ ↦
      { regTime := 1800, transportTime := 60, procTime := 300, priority := .vital, ward := 0 }
    let sampleVb : Fin 80 → LabSample := fun _ ↦
      { regTime := 0, transportTime := 1900, procTime := 300, priority := .vital, ward := 0 }
    let cdf : Fin 80 → ℝ → ℝ := fun _ ↦ evalPiecewiseLinearCdf ortjipCdfSeconds
    let vImm : StochasticMIQPVars Unit (Fin 80) :=
      { sb1 := 1860
        sb2 := 2760
        y1 := fun _ ↦ 1
        y2 := fun _ ↦ 0
        C := fun _ ↦ 3060
        xi := fun _ ↦ 0
        yb2 := fun _ ↦ 0
        pr1 := fun _ ↦ (0.4767932489451476852 : ℚ)
        pr2 := fun _ ↦ 1 - (0.4767932489451476852 : ℚ)
        prp1 := fun _ ↦ (0.4767932489451476852 : ℚ)
        prp2 := fun _ ↦ 1 - (0.4767932489451476852 : ℚ)
        xib := fun _ ↦ 0 }
    let vWait : StochasticMIQPVars Unit (Fin 80) :=
      { sb1 := 1920
        sb2 := 2820
        y1 := fun _ ↦ 1
        y2 := fun _ ↦ 0
        C := fun _ ↦ 3120
        xi := fun _ ↦ 0
        yb2 := fun _ ↦ 0
        pr1 := fun _ ↦ (0.5443037974683544444 : ℚ)
        pr2 := fun _ ↦ 1 - (0.5443037974683544444 : ℚ)
        prp1 := fun _ ↦ (0.5443037974683544444 : ℚ)
        prp2 := fun _ ↦ 1 - (0.5443037974683544444 : ℚ)
        xib := fun _ ↦ 0 }
    IsStochasticMIQPFeasible sampleV sampleVb cdf dxA5000Spec 1860 0 3600 vImm ∧
      IsStochasticMIQPFeasible sampleV sampleVb cdf dxA5000Spec 1860 0 3600 vWait ∧
      stochasticMIQPObjective sampleV sampleVb 900 10000 vWait <
        stochasticMIQPObjective sampleV sampleVb 900 10000 vImm := by
  intro sampleV sampleVb cdf vImm vWait
  have hs := isPiecewiseLinearCdf_ortjipCdfSeconds
  have h1860 : evalPiecewiseLinearCdf ortjipCdfSeconds 1860 = (0.4767932489451476852 : ℚ) := by
    have hx : ortjipCdfSeconds.xs[18]'(by decide) = 1860 := by
      simp [ortjipCdfSeconds, ortjipCdfKnotsMinRat]; norm_num
    have hy : ortjipCdfSeconds.ys[18]'(by decide) = (0.4767932489451476852 : ℚ) := by
      simp [ortjipCdfSeconds, ortjipCdfKnotsMinRat]
    simpa [hx, hy] using evalPiecewiseLinearCdf_knot hs (i := 18) (by decide)
  have h1920 : evalPiecewiseLinearCdf ortjipCdfSeconds 1920 = (0.5443037974683544444 : ℚ) := by
    have hx : ortjipCdfSeconds.xs[19]'(by decide) = 1920 := by
      simp [ortjipCdfSeconds, ortjipCdfKnotsMinRat]; norm_num
    have hy : ortjipCdfSeconds.ys[19]'(by decide) = (0.5443037974683544444 : ℚ) := by
      simp [ortjipCdfSeconds, ortjipCdfKnotsMinRat]
    simpa [hx, hy] using evalPiecewiseLinearCdf_knot hs (i := 19) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [isStochasticMIQPFeasible_def]
    refine ⟨?_, ?_, ?_, fun _ ↦ ?_, fun _ _ ↦ ?_, fun _ h2 ↦ ?_,
      fun _ ↦ ?_, fun _ ↦ ?_, fun _ h1 ↦ ?_, fun _ h1 ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ⟨Optimization.isBinary_one, Optimization.isBinary_zero⟩,
      fun _ ↦ Optimization.isBinary_zero, by norm_num, by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
      fun _ ↦ ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩ <;>
      simp_all [vImm, sampleV, sampleVb, cdf, dxA5000Spec_cycleTime, dxA5000Spec_capacity] <;>
      norm_num
  · rw [isStochasticMIQPFeasible_def]
    refine ⟨?_, ?_, ?_, fun _ ↦ ?_, fun _ _ ↦ ?_, fun _ h2 ↦ ?_,
      fun _ ↦ ?_, fun _ ↦ ?_, fun _ h1 ↦ ?_, fun _ h1 ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ⟨Optimization.isBinary_one, Optimization.isBinary_zero⟩,
      fun _ ↦ Optimization.isBinary_zero, by norm_num, by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
      fun _ ↦ ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩ <;>
      simp_all [vWait, sampleV, sampleVb, cdf, dxA5000Spec_cycleTime, dxA5000Spec_capacity] <;>
      norm_num
  · simp only [stochasticMIQPObjective_def, vWait, vImm, sampleV, sampleVb,
      Finset.sum_const, Finset.card_univ, Fintype.card_unit, Fintype.card_fin, nsmul_eq_mul]
    norm_num

/-- Discrepancy counterexample for Equation `(4.15)` (`main_arxiv.tex` L848) at
`t = 3839` s with `sb0 = 0`, `D = 5100` s (`85` min), and `dxA5000Spec`: a nonempty arrived vital
set `V_t` (`Unit`, `r = 3839, τ = 0, p = 300`, `arrival ≤ t`) together with two strictly
transiting vital samples `\overline{V_t}` (`Fin 2`, `r = 0, τ = 3840, p = 300`, `r ≤ t < arrival`)
governed by `ortjipCdfSeconds` (`cdf 3839 < 1`) satisfy the per-sample soft deadline (`1200 ≤ 5100`
and `5039 + 15 * (1 - y40) ≤ 5100`) with zero slack `xi = 0, xib = 0`, whereas the printed double
sum evaluates to `≥ 10078 > 5100` and forces `4978 ≤ xib j` for every `j`, strictly inflating the
optimal penalty by `9956 * M` for any `0 < M`. -/
theorem stochasticMIQP_softDeadlineSum_counterexample {M : ℝ} (hM : 0 < M) :
    let sampleV : Unit → LabSample := fun _ ↦
      { regTime := 3839, transportTime := 0, procTime := 300, priority := .vital, ward := 0 }
    let sampleVb : Fin 2 → LabSample := fun _ ↦
      { regTime := 0, transportTime := 3840, procTime := 300, priority := .vital, ward := 0 }
    let cdf : Fin 2 → ℝ → ℝ := fun _ ↦ evalPiecewiseLinearCdf ortjipCdfSeconds
    let p3839 : ℝ := (0.9873417721518987777 : ℚ) +
      (59 / 60 : ℝ) * (1 - (0.9873417721518987777 : ℚ))
    let vZeroSlack : StochasticMIQPVars Unit (Fin 2) :=
      { sb1 := 3839
        sb2 := 4739
        y1 := fun _ ↦ 1
        y2 := fun _ ↦ 0
        C := fun _ ↦ 5039
        xi := fun _ ↦ 0
        yb2 := fun _ ↦ 0
        pr1 := fun _ ↦ p3839
        pr2 := fun _ ↦ 1 - p3839
        prp1 := fun _ ↦ p3839
        prp2 := fun _ ↦ 1 - p3839
        xib := fun _ ↦ 0 }
    (IsSampleTimingRegular (sampleV ()) ∧ (sampleV ()).priority = .vital ∧
        (sampleV ()).arrival ≤ 3839) ∧
      (∀ j, IsSampleTimingRegular (sampleVb j) ∧ (sampleVb j).priority = .vital ∧
        (sampleVb j).regTime ≤ 3839 ∧ 3839 < (sampleVb j).arrival ∧
        cdf j (3839 - (sampleVb j).regTime) < 1) ∧
      IsCentrifugeSpecRegular dxA5000Spec ∧
      IsStochasticMIQPFeasible sampleV sampleVb cdf dxA5000Spec 3839 0 5100 vZeroSlack ∧
      ¬ IsPrintedStochasticMIQPFeasible sampleV sampleVb cdf dxA5000Spec 3839 0 5100 vZeroSlack ∧
      ∀ v : StochasticMIQPVars Unit (Fin 2),
        IsPrintedStochasticMIQPFeasible sampleV sampleVb cdf dxA5000Spec 3839 0 5100 v →
          stochasticMIQPObjective sampleV sampleVb 900 M vZeroSlack + 9956 * M ≤
            stochasticMIQPObjective sampleV sampleVb 900 M v := by
  intro sampleV sampleVb cdf p3839 vZeroSlack
  have hs := isPiecewiseLinearCdf_ortjipCdfSeconds
  have hx40 : ortjipCdfSeconds.xs[40]'(by decide) = 3780 := by
    simp [ortjipCdfSeconds, ortjipCdfKnotsMinRat]; norm_num
  have hy40 : ortjipCdfSeconds.ys[40]'(by decide) = (0.9873417721518987777 : ℚ) := by
    simp [ortjipCdfSeconds, ortjipCdfKnotsMinRat]
  have hx41 : ortjipCdfSeconds.xs[41]'(by decide) = 3840 := by
    simp [ortjipCdfSeconds, ortjipCdfKnotsMinRat]; norm_num
  have hy41 : ortjipCdfSeconds.ys[41]'(by decide) = 1 := by
    simp [ortjipCdfSeconds, ortjipCdfKnotsMinRat]
  have hseg : ∀ {x : ℝ}, 3780 ≤ x → x ≤ 3840 →
      evalPiecewiseLinearCdf ortjipCdfSeconds x =
        (0.9873417721518987777 : ℚ) +
          ((x - 3780) / 60) * (1 - (0.9873417721518987777 : ℚ)) := by
    intro x hlo hhi
    have hraw := evalPiecewiseLinearCdf_segment hs (i := 40) (by decide)
      (by simpa [hx40] using hlo) (by simpa [hx41] using hhi)
    rw [hx40, hy40, hx41, hy41] at hraw
    convert hraw using 2
    ring
  have h3839 : evalPiecewiseLinearCdf ortjipCdfSeconds 3839 = p3839 := by
    dsimp [p3839]
    rw [hseg (by norm_num) (by norm_num)]
    norm_num
  refine ⟨⟨by simp [sampleV], rfl, by simp [sampleV]⟩,
    fun _ ↦ ⟨by simp [sampleVb], rfl, by simp [sampleVb], by simp [sampleVb]; norm_num,
      by simp [cdf, sampleVb, h3839]; dsimp [p3839]; norm_num⟩,
    isCentrifugeSpecRegular_dxA5000Spec, ?_, ?_, ?_⟩
  · rw [isStochasticMIQPFeasible_def]
    refine ⟨?_, ?_, ?_, fun _ ↦ ?_, fun _ _ ↦ ?_, fun _ h2 ↦ ?_, fun _ ↦ ?_,
      fun _ ↦ ?_, fun _ h1 ↦ ?_, fun _ h1 ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ⟨Optimization.isBinary_one, Optimization.isBinary_zero⟩,
      fun _ ↦ Optimization.isBinary_zero, by norm_num, by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun _ ↦ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩ <;>
      simp_all [vZeroSlack, sampleV, sampleVb, cdf, dxA5000Spec_cycleTime, dxA5000Spec_capacity] <;>
      norm_num [p3839]
  · intro hp
    rw [isPrintedStochasticMIQPFeasible_def] at hp
    have hsum := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0
    simp only [vZeroSlack, sampleVb, dxA5000Spec_cycleTime, Fin.sum_univ_two] at hsum
    dsimp [p3839] at hsum
    linarith
  · intro v hp
    rw [isPrintedStochasticMIQPFeasible_def] at hp
    rcases hp with ⟨hsb1, hsb2, _, hyV, hC1, hC2, hcdf, hpr, hyb11, hyb12, hyb01, hyb02, _, hsdVb,
      hbinV, hbinVb, _, _, _, _, hprpIcc, hxi_nn, _⟩
    have hs1 : 3839 ≤ v.sb1 := (le_max_left _ _).trans hsb1
    have hs2 : v.sb1 + 900 ≤ v.sb2 := by simpa [dxA5000Spec_cycleTime] using hsb2
    have hC_ge : 5039 ≤ v.C () := by
      have hsumV := hyV ()
      rcases (hbinV ()).1 with hy10 | hy11
      · have hy21 : v.y2 () = 1 := by linarith
        have hCeq := hC2 () hy21
        simp only [sampleV, dxA5000Spec_cycleTime] at hCeq
        linarith
      · have hCeq := hC1 () hy11
        simp only [sampleV, dxA5000Spec_cycleTime] at hCeq
        linarith
    let term0 : ℝ := p3839 * (3839 + 900 + 300) + (1 - p3839) * (4739 + 900 + 300)
    have hterm0_bounds : (5039 : ℝ) ≤ term0 ∧ term0 ≤ 5040 := by
      dsimp [term0, p3839]
      constructor <;> norm_num
    have hterm_ge : ∀ j : Fin 2,
        term0 ≤ v.prp1 j * (v.sb1 + 900 + (sampleVb j).procTime - (sampleVb j).regTime) +
          v.prp2 j * (v.sb2 + 900 + (sampleVb j).procTime - (sampleVb j).regTime) := by
      intro j
      rcases hbinVb j with hyb0 | hyb1
      · have hpr1_eq : v.pr1 j = evalPiecewiseLinearCdf ortjipCdfSeconds v.sb1 := by
          rw [hcdf j]
          simp [cdf, sampleVb]
        have hprp1_eq : v.prp1 j = evalPiecewiseLinearCdf ortjipCdfSeconds v.sb1 := by
          rw [hyb01 j hyb0, hpr1_eq]
        have hprp2_eq : v.prp2 j = 1 - evalPiecewiseLinearCdf ortjipCdfSeconds v.sb1 := by
          rw [hyb02 j hyb0]
          have h9 := hpr j
          linarith
        have hprp2_nn : 0 ≤ v.prp2 j := (hprpIcc j).2.1
        have hdrop_sb2 :
            v.sb1 + 1200 + 900 * (1 - evalPiecewiseLinearCdf ortjipCdfSeconds v.sb1) ≤
              v.prp1 j * (v.sb1 + 900 + (sampleVb j).procTime - (sampleVb j).regTime) +
                v.prp2 j * (v.sb2 + 900 + (sampleVb j).procTime - (sampleVb j).regTime) := by
          have h1 : v.prp2 j * (v.sb1 + 2100) ≤ v.prp2 j * (v.sb2 + 1200) :=
            mul_le_mul_of_nonneg_left (by linarith) hprp2_nn
          simp only [sampleVb, sub_zero]
          rw [hprp2_eq] at h1
          rw [hprp1_eq, hprp2_eq]
          linarith
        by_cases hsb1_ge : 3840 ≤ v.sb1
        · have hcdf_le : evalPiecewiseLinearCdf ortjipCdfSeconds v.sb1 ≤ 1 :=
            (evalPiecewiseLinearCdf_mem_Icc hs v.sb1).2
          have h5040 : (5040 : ℝ) ≤
              v.sb1 + 1200 + 900 * (1 - evalPiecewiseLinearCdf ortjipCdfSeconds v.sb1) := by
            linarith
          exact hterm0_bounds.2.trans (h5040.trans hdrop_sb2)
        · have hsb1_le : v.sb1 ≤ 3840 := (not_le.mp hsb1_ge).le
          have hcdf_seg := hseg (by linarith) hsb1_le
          have hdiff :
              term0 ≤ v.sb1 + 1200 + 900 * (1 - evalPiecewiseLinearCdf ortjipCdfSeconds v.sb1) := by
            rw [hcdf_seg]
            dsimp [term0, p3839]
            have hident :
                (v.sb1 + 1200 + 900 * (1 - ((0.9873417721518987777 : ℚ) +
                    ((v.sb1 - 3780) / 60) * (1 - (0.9873417721518987777 : ℚ))))) -
                  (((0.9873417721518987777 : ℚ) +
                      (59 / 60 : ℝ) * (1 - (0.9873417721518987777 : ℚ))) * (3839 + 900 + 300) +
                    (1 - ((0.9873417721518987777 : ℚ) +
                      (59 / 60 : ℝ) * (1 - (0.9873417721518987777 : ℚ)))) * (4739 + 900 + 300)) =
                  (v.sb1 - 3839) * (1 - 15 * (1 - (0.9873417721518987777 : ℚ))) := by
              ring
            have hpos : 0 ≤ (v.sb1 - 3839) * (1 - 15 * (1 - (0.9873417721518987777 : ℚ))) :=
              mul_nonneg (sub_nonneg.mpr hs1) (by norm_num)
            linarith
          exact hdiff.trans hdrop_sb2
      · rw [hyb11 j hyb1, hyb12 j hyb1]
        simp only [sampleVb, zero_mul, zero_add, one_mul, sub_zero]
        linarith [hterm0_bounds.2]
    have ht0 := hterm0_bounds.1.trans (hterm_ge 0)
    have ht1 := hterm0_bounds.1.trans (hterm_ge 1)
    have hprint0 := hsdVb 0
    have hprint1 := hsdVb 1
    simp only [dxA5000Spec_cycleTime, Fin.sum_univ_two] at hprint0 hprint1
    have hx0 : 4978 ≤ v.xib 0 := by linarith
    have hx1 : 4978 ≤ v.xib 1 := by linarith
    simp only [stochasticMIQPObjective_def, Fin.sum_univ_two, Fintype.sum_unique]
    have hv0 : vZeroSlack.prp1 0 * (vZeroSlack.sb1 + 900 + (sampleVb 0).procTime -
        (sampleVb 0).regTime) + vZeroSlack.prp2 0 * (vZeroSlack.sb2 + 900 +
        (sampleVb 0).procTime - (sampleVb 0).regTime) = term0 := by
      simp [vZeroSlack, sampleVb, term0]
    have hv1 : vZeroSlack.prp1 1 * (vZeroSlack.sb1 + 900 + (sampleVb 1).procTime -
        (sampleVb 1).regTime) + vZeroSlack.prp2 1 * (vZeroSlack.sb2 + 900 +
        (sampleVb 1).procTime - (sampleVb 1).regTime) = term0 := by
      simp [vZeroSlack, sampleVb, term0]
    have hV_le : vZeroSlack.C () - (sampleV ()).regTime ≤ v.C () - (sampleV ()).regTime := by
      simp only [vZeroSlack, sampleV]
      linarith
    have hxi_nn0 : 0 ≤ v.xi () := hxi_nn ()
    have hpen : M * (vZeroSlack.xi () + (vZeroSlack.xib 0 + vZeroSlack.xib 1)) + 9956 * M ≤
        M * (v.xi () + (v.xib 0 + v.xib 1)) := by
      simp only [vZeroSlack]
      nlinarith
    have hge0 := hterm_ge 0
    have hge1 := hterm_ge 1
    linarith

end WitnessesAndErratum

end Papers.arxiv_2512_06820
