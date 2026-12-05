module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine El-Hayek, Robert Elsässer, Stefan
   Schmid, "An Almost Tight Lower Bound for Plurality Consensus with Undecided State Dynamics in
   the Population Protocol Model", arXiv:2505.02765, https://arxiv.org/abs/2505.02765. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Azuma
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Moments.Bernstein

/-!
# Appendix A: Useful Probabilistic Theorems

Formalization of the two appendix theorems cited by `arXiv:2505.02765`, Appendix A:

* **Theorem A.1 (`oliveto_witt_negative_drift`)**:
  Oliveto–Witt negative drift theorem with scaling (Oliveto & Witt 2015, Theorem 2), proved
  unconditionally under standard Lean axioms along `Cslib.Probability.PMF.seqProcess` with
  explicit universal constant `40` (and sharper exponent `-10 * ε * ℓ / (132 * r ^ 2)`).
* **Theorem A.2 (`bernstein_inequality`)**:
  Bernstein's inequality for independent bounded zero-mean random variables, recalled directly
  from `TauCeti.Probability.Moments.Bernstein`.
-/

public section

namespace Papers.arxiv_2505_02765

open MeasureTheory ProbabilityTheory Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Theorem A.2: Bernstein's Inequality -/

/-- **Bernstein's inequality** (`arXiv:2505.02765`, Theorem A.2):
for independent zero-mean random variables `X₁, …, Xₙ` satisfying `|Xᵢ| ≤ M` almost surely
and any `t > 0`,
`P(∑ i, Xᵢ ≥ t) ≤ exp (-(1/2 * t²) / (∑ i, E[Xᵢ²] + (1/3) * M * t))`. -/
theorem bernstein_inequality {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ} {M t : ℝ}
    (h_indep : iIndepFun X μ)
    (h_meas : ∀ i, AEMeasurable (X i) μ)
    (h_mean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (h_bound : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M)
    (ht : 0 < t) :
    μ.real {ω | t ≤ ∑ i : Fin n, X i ω} ≤
      Real.exp (-(1 / 2 * t ^ 2) /
        ((∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂μ) + 1 / 3 * M * t)) := by
  have hL2 : ∀ i ∈ (Finset.univ : Finset (Fin n)), MemLp (X i) 2 μ := fun i _ =>
    MemLp.of_bound (h_meas i).aestronglyMeasurable M (by
      filter_upwards [h_bound i] with ω hω
      rwa [Real.norm_eq_abs])
  have hup : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μ, X i ω ≤ M := fun i _ => by
    filter_upwards [h_bound i] with ω hω using (le_abs_self _).trans hω
  refine (h_indep.measureReal_sum_ge_le_of_ae_le hL2 (fun i _ => h_mean i) hup ht.le).trans_eq ?_
  congr 1
  have hden : (∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂μ) + M * t / 3 =
      (∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂μ) + 1 / 3 * M * t := by ring
  rw [hden, div_mul_eq_div_div_swap]
  ring

/-! ### Elementary analytic helpers for Theorem A.1 -/

private theorem nonneg_on_Ici_zero {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (f' x) x) (hnn : ∀ x : ℝ, 0 < x → 0 ≤ f' x)
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ f u := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (Set.mem_Ioi.mp (interior_Ici (a := (0 : ℝ)) ▸ hx)).le).differentiableAt
        |>.differentiableWithinAt)
      fun x hx => by
        rw [interior_Ici] at hx
        exact (hd x (Set.mem_Ioi.mp hx).le).deriv.symm ▸ hnn x hx
  simpa only [hf0] using hmono (le_rfl : (0 : ℝ) ≤ 0) hu hu

/-- Elementary global bound: for all `x : ℝ`, `exp (-x) ≤ 1 - x + (x² / 2) * exp |x|`. -/
private theorem exp_neg_le_one_sub_add_half_sq_mul_exp_abs (x : ℝ) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 * Real.exp |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hquad : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
      have hnn := nonneg_on_Ici_zero
        (f := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t))
        (f' := fun t => -1 + t + Real.exp (-t))
        (by norm_num)
        (fun t _ => by
          have h1 : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
            (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
          have h2 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
            ((hasDerivAt_pow 2 t).div_const 2)
          exact (h2.sub h1).congr_deriv (by norm_num))
        (fun t _ => by linarith [Real.add_one_le_exp (-t)]) hx
      linarith
    have hexp1 : 1 ≤ Real.exp x := Real.one_le_exp hx
    nlinarith [sq_nonneg x]
  · set y := -x
    have hy : 0 ≤ y := by linarith
    have habs : |x| = y := by rw [abs_of_neg hx]
    have hsq : x ^ 2 = y ^ 2 := by simp [y]
    rw [habs, hsq]
    have hprime : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 + (t + t ^ 2 / 2 - 1) * Real.exp t := fun t ht =>
      nonneg_on_Ici_zero
        (f := fun s => 1 + (s + s ^ 2 / 2 - 1) * Real.exp s)
        (f' := fun s => (2 * s + s ^ 2 / 2) * Real.exp s)
        (by norm_num)
        (fun s _ => by
          have hd1 := ((hasDerivAt_id' s).add ((hasDerivAt_pow 2 s).div_const 2)).sub_const 1
          exact ((hasDerivAt_const s (1 : ℝ)).add (hd1.mul (Real.hasDerivAt_exp s))).congr_deriv
            (by norm_num; ring))
        (fun s hs => mul_nonneg (by nlinarith) (Real.exp_pos s).le) ht
    have hmain : 0 ≤ 1 + y + y ^ 2 / 2 * Real.exp y - Real.exp y :=
      nonneg_on_Ici_zero
        (f := fun s => 1 + s + s ^ 2 / 2 * Real.exp s - Real.exp s)
        (f' := fun s => 1 + (s + s ^ 2 / 2 - 1) * Real.exp s)
        (by norm_num)
        (fun s _ => by
          have hd1 := (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s)
          have hd2 := ((hasDerivAt_pow 2 s).div_const 2).mul (Real.hasDerivAt_exp s)
          exact ((hd1.add hd2).sub (Real.hasDerivAt_exp s)).congr_deriv (by norm_num; ring))
        (fun s hs => hprime s hs.le) hy
    linarith

private theorem exp_tenth_le : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
  have h1 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  rw [Real.exp_neg] at h1
  have hpos : 0 < Real.exp (1 / 10 : ℝ) := Real.exp_pos _
  rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 9 / 10) hpos] at h1
  linarith

private theorem exp_neg_nine_tenths_le : Real.exp (-(9 / 10 : ℝ)) ≤ 5 / 12 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) 4
  have hval : ∑ i ∈ Finset.range 4, (9 / 10 : ℝ) ^ i / (i.factorial : ℝ) = 24265 / 10000 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hge : (12 / 5 : ℝ) ≤ Real.exp (9 / 10 : ℝ) := by linarith
  rw [Real.exp_neg]
  have hpos : 0 < Real.exp (9 / 10 : ℝ) := Real.exp_pos _
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 12 / 5) hge
  linarith

private theorem sum_range_geometric_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, q ^ j ≤ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := by linarith
  have hmul : (1 - q) * ∑ j ∈ Finset.range N, q ^ j = 1 - q ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hle : (1 - q) * ∑ j ∈ Finset.range N, q ^ j ≤ 1 := by
    rw [hmul]
    linarith [pow_nonneg hq0 N]
  have hdiv : ∑ j ∈ Finset.range N, q ^ j ≤ 1 / (1 - q) :=
    (le_div_iff₀' h1q).mpr hle
  rwa [one_div] at hdiv

private theorem sum_range_succ_mul_geometric_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * q ^ j ≤ (1 - q)⁻¹ ^ 2 := by
  have h1q : 0 < 1 - q := by linarith
  have hmul : (1 - q) * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * q ^ j =
      (∑ j ∈ Finset.range N, q ^ j) - (N : ℝ) * q ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
      ring
  have hle : (1 - q) * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * q ^ j ≤ (1 - q)⁻¹ := by
    rw [hmul]
    have hnn : 0 ≤ (N : ℝ) * q ^ N := mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hq0 N)
    linarith [sum_range_geometric_le hq0 hq1 N]
  calc ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * q ^ j
      = (1 - q)⁻¹ * ((1 - q) * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * q ^ j) := by
        field_simp [h1q.ne']
    _ ≤ (1 - q)⁻¹ * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h1q.le)
    _ = (1 - q)⁻¹ ^ 2 := (sq _).symm

private theorem sum_range_succ_sq_mul_geometric_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ 2 * q ^ j ≤ (1 + q) * (1 - q)⁻¹ ^ 3 := by
  have h1q : 0 < 1 - q := by linarith
  have hmul : (1 - q) * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ 2 * q ^ j =
      (∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * q ^ j) - (N : ℝ) ^ 2 * q ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
      ring
  have hlin : ∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * q ^ j ≤
      (1 + q) * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * q ^ j := by
    have hsplit : ∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * q ^ j =
        (∑ j ∈ Finset.range N, ((j : ℝ) + 1) * q ^ j) +
        (∑ j ∈ Finset.range N, (j : ℝ) * q ^ j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hshift : ∑ j ∈ Finset.range N, (j : ℝ) * q ^ j ≤
        q * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * q ^ j := by
      cases N with
      | zero => simp
      | succ M =>
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_succ, pow_succ]
        calc ∑ k ∈ Finset.range M, ((k : ℝ) + 1) * (q ^ k * q)
            = q * ∑ k ∈ Finset.range M, ((k : ℝ) + 1) * q ^ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ ≤ q * ∑ k ∈ Finset.range (M + 1), ((k : ℝ) + 1) * q ^ k := by
              refine mul_le_mul_of_nonneg_left ?_ hq0
              rw [Finset.sum_range_succ]
              have hnn : 0 ≤ ((M : ℝ) + 1) * q ^ M := by positivity
              linarith
    linarith
  have hle : (1 - q) * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ 2 * q ^ j ≤
      (1 + q) * (1 - q)⁻¹ ^ 2 := by
    rw [hmul]
    have hnn : 0 ≤ (N : ℝ) ^ 2 * q ^ N := by positivity
    have hB := sum_range_succ_mul_geometric_le hq0 hq1 N
    have h1q_pos : 0 ≤ 1 + q := by linarith
    nlinarith
  calc ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ 2 * q ^ j
      = (1 - q)⁻¹ * ((1 - q) * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ 2 * q ^ j) := by
        field_simp [h1q.ne']
    _ ≤ (1 - q)⁻¹ * ((1 + q) * (1 - q)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h1q.le)
    _ = (1 + q) * (1 - q)⁻¹ ^ 3 := by ring

/-- Layer-cake bound on an arbitrary discrete `PMF`: exponential tail bounds on `|d x| / r`
imply summability and expectation bounds for any monotone nonnegative function `f (|d x|)`. -/
private theorem tsum_toReal_mul_le_of_tail {α : Type*} (p : PMF α) (d : α → ℝ) {r B : ℝ}
    (hr : 0 < r)
    (htail : ∀ j : ℕ, (p.toOuterMeasure {x | (j : ℝ) * r ≤ |d x|}).toReal ≤ Real.exp (-(j : ℝ)))
    (f : ℝ → ℝ) (hf_nn : ∀ u, 0 ≤ u → 0 ≤ f u)
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hB : ∀ N : ℕ, ∑ j ∈ Finset.range N, f (((j : ℝ) + 1) * r) * Real.exp (-(j : ℝ)) ≤ B) :
    Summable (fun x => (p x).toReal * f |d x|) ∧
      ∑' x, (p x).toReal * f |d x| ≤ B := by
  classical
  have hterm_nn (x : α) : 0 ≤ (p x).toReal * f |d x| :=
    mul_nonneg ENNReal.toReal_nonneg (hf_nn _ (abs_nonneg _))
  have hfin (s : Finset α) : ∑ x ∈ s, (p x).toReal * f |d x| ≤ B := by
    let idx (x : α) : ℕ := Nat.floor (|d x| / r)
    let N : ℕ := s.sup idx + 1
    have hmaps : ∀ x ∈ s, idx x ∈ Finset.range N := fun x hx =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := idx) hx))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (Finset.sum_le_sum fun j _ => ?_).trans (hB N)
    have hpt : ∀ x ∈ s.filter (fun x => idx x = j),
        (p x).toReal * f |d x| ≤ (p x).toReal * f (((j : ℝ) + 1) * r) := by
      intro x hx
      have hj : idx x = j := (Finset.mem_filter.mp hx).2
      have hlt : |d x| / r < (j : ℝ) + 1 := by
        rw [← hj]
        exact Nat.lt_floor_add_one _
      have hle : |d x| ≤ ((j : ℝ) + 1) * r := ((div_lt_iff₀ hr).mp hlt).le
      exact mul_le_mul_of_nonneg_left
        (hf_mono (Set.mem_Ici.mpr (abs_nonneg _)) (Set.mem_Ici.mpr (by positivity)) hle)
        ENNReal.toReal_nonneg
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hf_nn _ (by positivity))
    have hsub : ↑(s.filter fun x => idx x = j) ⊆ {x : α | (j : ℝ) * r ≤ |d x|} := by
      intro x hx
      have hj : idx x = j := (Finset.mem_filter.mp hx).2
      have hge : (j : ℝ) ≤ |d x| / r := by
        rw [← hj]
        exact Nat.floor_le (div_nonneg (abs_nonneg _) hr.le)
      exact (le_div_iff₀ hr).mp hge
    have hsum_le : ∑ x ∈ s.filter (fun x => idx x = j), (p x).toReal ≤
        (p.toOuterMeasure {x | (j : ℝ) * r ≤ |d x|}).toReal := by
      have h1 : ∑ x ∈ s.filter (fun x => idx x = j), p x ≤
          p.toOuterMeasure {x | (j : ℝ) * r ≤ |d x|} := by
        rw [PMF.toOuterMeasure_apply]
        calc ∑ x ∈ s.filter (fun x => idx x = j), p x
            = ∑ x ∈ s.filter (fun x => idx x = j),
                ({x : α | (j : ℝ) * r ≤ |d x|}).indicator (⇑p) x := by
              refine Finset.sum_congr rfl fun x hx => ?_
              rw [Set.indicator_of_mem (hsub hx)]
          _ ≤ ∑' x, ({x : α | (j : ℝ) * r ≤ |d x|}).indicator (⇑p) x :=
              sum_le_tsum _
      rw [← ENNReal.toReal_sum fun x _ => PMF.apply_ne_top p x]
      exact ENNReal.toReal_mono (toOuterMeasure_ne_top p _) h1
    exact hsum_le.trans (htail j)
  have hsumm : Summable (fun x => (p x).toReal * f |d x|) :=
    summable_of_sum_le hterm_nn hfin
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin⟩

/-- One-step exponential moment upper bound `E[exp (λ |d|)] ≤ 2` when `λ r ≤ 1/10`. -/
private theorem tsum_mul_exp_abs_le_two {α : Type*} (p : PMF α) (d : α → ℝ) {r lam : ℝ}
    (hr : 0 < r) (hlam0 : 0 ≤ lam) (hlamr : lam * r ≤ 1 / 10)
    (htail : ∀ j : ℕ, (p.toOuterMeasure {x | (j : ℝ) * r ≤ |d x|}).toReal ≤ Real.exp (-(j : ℝ))) :
    ∑' x, p x * ENNReal.ofReal (Real.exp (lam * |d x|)) ≤ ENNReal.ofReal 2 := by
  have hq : Real.exp (-(1 - lam * r)) ≤ 5 / 12 := by
    refine (Real.exp_le_exp.mpr ?_).trans exp_neg_nine_tenths_le
    linarith
  have hbound : ∀ N : ℕ, ∑ j ∈ Finset.range N,
      Real.exp (lam * (((j : ℝ) + 1) * r)) * Real.exp (-(j : ℝ)) ≤ 2 := fun N => by
    have hrew (j : ℕ) :
        Real.exp (lam * (((j : ℝ) + 1) * r)) * Real.exp (-(j : ℝ)) =
          Real.exp (lam * r) * (Real.exp (-(1 - lam * r))) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    simp_rw [hrew, ← Finset.mul_sum]
    have hsum_le : ∑ j ∈ Finset.range N, (Real.exp (-(1 - lam * r))) ^ j ≤
        ∑ j ∈ Finset.range N, (5 / 12 : ℝ) ^ j :=
      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (Real.exp_pos _).le hq j
    have hgeo := sum_range_geometric_le (by norm_num : (0 : ℝ) ≤ 5 / 12) (by norm_num) N
    have hexp_le : Real.exp (lam * r) ≤ 10 / 9 := (Real.exp_le_exp.mpr hlamr).trans exp_tenth_le
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, (Real.exp (-(1 - lam * r))) ^ j :=
      Finset.sum_nonneg fun j _ => pow_nonneg (Real.exp_pos _).le j
    have h1 : Real.exp (lam * r) * ∑ j ∈ Finset.range N, (Real.exp (-(1 - lam * r))) ^ j ≤
        (10 / 9 : ℝ) * (1 - 5 / 12 : ℝ)⁻¹ :=
      mul_le_mul hexp_le (hsum_le.trans hgeo) hsum_nn (by norm_num)
    have h2 : (10 / 9 : ℝ) * (1 - 5 / 12 : ℝ)⁻¹ ≤ 2 := by norm_num
    exact h1.trans h2
  obtain ⟨hsumm, htsum⟩ := tsum_toReal_mul_le_of_tail p d hr htail
    (fun u => Real.exp (lam * u)) (fun _ _ => (Real.exp_pos _).le)
    (fun _ _ _ _ huv => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv hlam0)) hbound
  have heq : ∑' x, p x * ENNReal.ofReal (Real.exp (lam * |d x|)) =
      ENNReal.ofReal (∑' x, (p x).toReal * Real.exp (lam * |d x|)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hsumm]
    refine tsum_congr fun x => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top p x)]
  rw [heq]
  exact ENNReal.ofReal_le_ofReal htsum

/-- One-step drift contraction `E[exp (-λ d)] ≤ 1 - λ ε + 5 λ² r²` when `E[d] ≥ ε` and
`λ r ≤ 1/10`. -/
private theorem tsum_mul_exp_neg_le_of_drift {α : Type*} (p : PMF α) (d : α → ℝ) {r ε lam : ℝ}
    (hr : 0 < r) (hlam0 : 0 ≤ lam) (hlamr : lam * r ≤ 1 / 10)
    (hdrift : ε ≤ ∑' x, (p x).toReal * d x)
    (htail : ∀ j : ℕ, (p.toOuterMeasure {x | (j : ℝ) * r ≤ |d x|}).toReal ≤ Real.exp (-(j : ℝ))) :
    ∑' x, p x * ENNReal.ofReal (Real.exp (-(lam * d x))) ≤
      ENNReal.ofReal (1 - lam * ε + 5 * lam ^ 2 * r ^ 2) := by
  have hq : Real.exp (-(1 - lam * r)) ≤ 5 / 12 := by
    refine (Real.exp_le_exp.mpr ?_).trans exp_neg_nine_tenths_le
    linarith
  -- First moment summability from tail bound
  have hlin_bound : ∀ N : ℕ, ∑ j ∈ Finset.range N, (((j : ℝ) + 1) * r) * Real.exp (-(j : ℝ)) ≤
      r * (1 - 5 / 12 : ℝ)⁻¹ ^ 2 := fun N => by
    have hrew (j : ℕ) : (((j : ℝ) + 1) * r) * Real.exp (-(j : ℝ)) =
        r * (((j : ℝ) + 1) * (Real.exp (-1 : ℝ)) ^ j) := by
      rw [← Real.exp_nat_mul]; ring_nf
    simp_rw [hrew, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    have hle1 : Real.exp (-1 : ℝ) ≤ 5 / 12 :=
      (Real.exp_le_exp.mpr (by norm_num)).trans exp_neg_nine_tenths_le
    exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le hle1 j) (by positivity)).trans
      (sum_range_succ_mul_geometric_le (by norm_num) (by norm_num) N)
  obtain ⟨hsumm_abs, _⟩ := tsum_toReal_mul_le_of_tail p d hr htail (fun u => u) (fun _ hu => hu)
    (fun _ _ _ _ huv => huv) hlin_bound
  have hsumm_d : Summable (fun x => (p x).toReal * d x) :=
    Summable.of_norm_bounded hsumm_abs fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  -- Remainder bound: ∑' x, (p x).toReal * ((lam * |d x|)^2 / 2 * exp (lam * |d x|)) ≤ 5 λ² r²
  have hrem_bound : ∀ N : ℕ, ∑ j ∈ Finset.range N,
      ((lam * (((j : ℝ) + 1) * r)) ^ 2 / 2 * Real.exp (lam * (((j : ℝ) + 1) * r))) *
        Real.exp (-(j : ℝ)) ≤ 5 * lam ^ 2 * r ^ 2 := fun N => by
    have hrew (j : ℕ) :
        ((lam * (((j : ℝ) + 1) * r)) ^ 2 / 2 * Real.exp (lam * (((j : ℝ) + 1) * r))) *
          Real.exp (-(j : ℝ)) =
        (lam ^ 2 * r ^ 2 / 2 * Real.exp (lam * r)) *
          (((j : ℝ) + 1) ^ 2 * (Real.exp (-(1 - lam * r))) ^ j) := by
      rw [← Real.exp_nat_mul]
      have hexp : Real.exp (lam * (((j : ℝ) + 1) * r)) * Real.exp (-(j : ℝ)) =
          Real.exp (lam * r) * Real.exp ((j : ℝ) * -(1 - lam * r)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      calc ((lam * (((j : ℝ) + 1) * r)) ^ 2 / 2 * Real.exp (lam * (((j : ℝ) + 1) * r))) *
            Real.exp (-(j : ℝ))
          = (lam * (((j : ℝ) + 1) * r)) ^ 2 / 2 *
              (Real.exp (lam * (((j : ℝ) + 1) * r)) * Real.exp (-(j : ℝ))) := by ring
        _ = (lam * (((j : ℝ) + 1) * r)) ^ 2 / 2 *
              (Real.exp (lam * r) * Real.exp ((j : ℝ) * -(1 - lam * r))) := by rw [hexp]
        _ = (lam ^ 2 * r ^ 2 / 2 * Real.exp (lam * r)) *
              (((j : ℝ) + 1) ^ 2 * Real.exp ((j : ℝ) * -(1 - lam * r))) := by ring
    simp_rw [hrew, ← Finset.mul_sum]
    have hsum_le : ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ 2 * (Real.exp (-(1 - lam * r))) ^ j ≤
        (1 + 5 / 12 : ℝ) * (1 - 5 / 12 : ℝ)⁻¹ ^ 3 :=
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.exp_pos _).le hq j) (by positivity)).trans
        (sum_range_succ_sq_mul_geometric_le (by norm_num) (by norm_num) N)
    have hexp_le : Real.exp (lam * r) ≤ 10 / 9 := (Real.exp_le_exp.mpr hlamr).trans exp_tenth_le
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N,
        ((j : ℝ) + 1) ^ 2 * (Real.exp (-(1 - lam * r))) ^ j :=
      Finset.sum_nonneg fun j _ => by positivity
    have hcoef_le : lam ^ 2 * r ^ 2 / 2 * Real.exp (lam * r) ≤ lam ^ 2 * r ^ 2 / 2 * (10 / 9) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hprod := mul_le_mul hcoef_le hsum_le hsum_nn (by positivity)
    have hnum : (1 / 2 : ℝ) * (10 / 9) * ((1 + 5 / 12) * (1 - 5 / 12)⁻¹ ^ 3) ≤ 5 := by norm_num
    have hprod' : lam ^ 2 * r ^ 2 / 2 * (10 / 9) * ((1 + 5 / 12) * (1 - 5 / 12)⁻¹ ^ 3) ≤
        5 * lam ^ 2 * r ^ 2 := by
      have hsq_nn : 0 ≤ lam ^ 2 * r ^ 2 := by positivity
      calc lam ^ 2 * r ^ 2 / 2 * (10 / 9) * ((1 + 5 / 12) * (1 - 5 / 12)⁻¹ ^ 3)
          = lam ^ 2 * r ^ 2 * ((1 / 2 : ℝ) * (10 / 9) * ((1 + 5 / 12) * (1 - 5 / 12)⁻¹ ^ 3)) := by
            ring
        _ ≤ lam ^ 2 * r ^ 2 * 5 := mul_le_mul_of_nonneg_left hnum hsq_nn
        _ = 5 * lam ^ 2 * r ^ 2 := by ring
    exact hprod.trans hprod'
  obtain ⟨hsumm_rem, htsum_rem⟩ := tsum_toReal_mul_le_of_tail p d hr htail
    (fun u => (lam * u) ^ 2 / 2 * Real.exp (lam * u))
    (fun _ _ => by positivity)
    (fun u hu v hv huv => mul_le_mul
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hlam0 hu) (mul_le_mul_of_nonneg_left huv hlam0) 2)
        (by norm_num))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv hlam0))
      (Real.exp_pos _).le (by positivity))
    hrem_bound
  have hpt (x : α) : (p x).toReal * Real.exp (-(lam * d x)) ≤
      (p x).toReal - lam * ((p x).toReal * d x) +
        (p x).toReal * ((lam * |d x|) ^ 2 / 2 * Real.exp (lam * |d x|)) := by
    have h1 := exp_neg_le_one_sub_add_half_sq_mul_exp_abs (lam * d x)
    rw [abs_mul, abs_of_nonneg hlam0] at h1
    have hsq : (lam * d x) ^ 2 = (lam * |d x|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
    rw [hsq] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (ENNReal.toReal_nonneg (a := p x))
    linarith
  have hsumm_rhs : Summable fun x =>
      (p x).toReal - lam * ((p x).toReal * d x) +
        (p x).toReal * ((lam * |d x|) ^ 2 / 2 * Real.exp (lam * |d x|)) :=
    ((summable_toReal p).sub (hsumm_d.mul_left lam)).add hsumm_rem
  have hsumm_lhs : Summable fun x => (p x).toReal * Real.exp (-(lam * d x)) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
      hpt hsumm_rhs
  have htsum_le := hsumm_lhs.tsum_le_tsum hpt hsumm_rhs
  rw [((summable_toReal p).sub (hsumm_d.mul_left lam)).tsum_add hsumm_rem,
    (summable_toReal p).tsum_sub (hsumm_d.mul_left lam), tsum_toReal, tsum_mul_left] at htsum_le
  have hreal_le : ∑' x, (p x).toReal * Real.exp (-(lam * d x)) ≤
      1 - lam * ε + 5 * lam ^ 2 * r ^ 2 := by
    have hdrift' : lam * ε ≤ lam * ∑' x, (p x).toReal * d x :=
      mul_le_mul_of_nonneg_left hdrift hlam0
    linarith
  have heq : ∑' x, p x * ENNReal.ofReal (Real.exp (-(lam * d x))) =
      ENNReal.ofReal (∑' x, (p x).toReal * Real.exp (-(lam * d x))) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hsumm_lhs]
    refine tsum_congr fun x => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top p x)]
  rw [heq]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-! ### Prefix marginal of `seqProcess` -/

private theorem seqProcess_map_take {α : Type*} (step : ∀ t : ℕ, (Fin t → α) → PMF α) :
    ∀ {n k : ℕ} (hk : k ≤ n), (seqProcess step n).map (Fin.take k hk) = seqProcess step k
  | 0, k, hk => by
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    have hfun : Fin.take 0 le_rfl = (id : (Fin 0 → α) → Fin 0 → α) :=
      funext fun h => Subsingleton.elim _ _
    rw [hfun, PMF.map_id]
  | n + 1, k, hk => by
    rcases Nat.of_le_succ hk with hkn | rfl
    · rw [seqProcess, PMF.map_bind]
      have hinner : (fun h : Fin n → α =>
          ((step n h).map fun a => Fin.snoc (α := fun _ => α) h a).map (Fin.take k hk)) =
          fun h => PMF.pure (Fin.take k hkn h) := by
        funext h
        rw [PMF.map_comp]
        have hconst : (Fin.take k hk ∘ fun a => Fin.snoc (α := fun _ => α) h a) =
            fun _ => Fin.take k hkn h := funext fun a => by
          ext i
          exact Fin.snoc_castSucc (α := fun _ => α) _ _ (Fin.castLE hkn i)
        rw [hconst]
        ext y
        rw [PMF.map_apply, PMF.pure_apply]
        by_cases hy : y = Fin.take k hkn h
        · subst hy; simp [(step n h).tsum_coe]
        · simp [hy]
      rw [hinner]
      change (seqProcess step n).map (Fin.take k hkn) = seqProcess step k
      exact seqProcess_map_take step hkn
    · have hfun : Fin.take (n + 1) le_rfl = (id : (Fin (n + 1) → α) → Fin (n + 1) → α) :=
        funext fun _ => rfl
      rw [hfun, PMF.map_id]

/-! ### Theorem A.1: Oliveto–Witt Negative Drift Theorem -/

/-- **Oliveto–Witt negative drift theorem with scaling, sharp exponential form**
(`arXiv:2505.02765`, Theorem A.1; Oliveto & Witt 2015, Theorem 2).

Along a discrete sequential process `seqProcess step`, if `X` starts at `X₀ ≥ b`, has positive
drift at least `ε > 0` whenever `a < X_t < b`, satisfies exponential jump tails
`P(|X_{t+1} - X_t| ≥ j r | history) ≤ e^{-j}`, and `1 ≤ r² ≤ ε (b - a) / (132 log (r / ε))`
(`0 < ε < r`), then for any horizon `N ≤ exp (ε (b - a) / (132 r²))`, the probability of hitting
`X_t ≤ a` within `N` steps is at most `40 * exp (-10 * ε (b - a) / (132 r²))`. -/
theorem oliveto_witt_negative_drift_sharp {α : Type*}
    (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (X : ∀ t : ℕ, (Fin t → α) → ℝ)
    {a b ε r : ℝ} (hε : 0 < ε) (hr_pos : 0 < r) (hε_lt_r : ε < r)
    (hr1 : 1 ≤ r ^ 2)
    (hscale : r ^ 2 ≤ ε * (b - a) / (132 * Real.log (r / ε)))
    (hX0 : b ≤ X 0 Fin.elim0)
    (N : ℕ) (hN : (N : ℝ) ≤ Real.exp (ε * (b - a) / (132 * r ^ 2)))
    (hdrift : ∀ t, t < N → ∀ h ∈ (seqProcess step t).support,
      a < X t h → X t h < b →
        ε ≤ ∑' x : α, (step t h x).toReal * (X (t + 1) (Fin.snoc h x) - X t h))
    (htail : ∀ t, t < N → ∀ h ∈ (seqProcess step t).support, ∀ j : ℕ,
      ((step t h).toOuterMeasure
        {x : α | (j : ℝ) * r ≤ |X (t + 1) (Fin.snoc h x) - X t h|}).toReal ≤
        Real.exp (-(j : ℝ))) :
    ((seqProcess step N).toOuterMeasure
        {h : Fin N → α | ∃ (t : ℕ) (ht : t ≤ N), X t (Fin.take t ht h) ≤ a}).toReal ≤
      40 * Real.exp (-(10 * ε * (b - a) / (132 * r ^ 2))) := by
  classical
  set ℓ := b - a
  have hlog_pos : 0 < Real.log (r / ε) := Real.log_pos ((one_lt_div hε).mpr hε_lt_r)
  have hℓ_pos : 0 < ℓ := by
    have h2 : 1 * (132 * Real.log (r / ε)) ≤ ε * ℓ :=
      (le_div_iff₀ (by positivity)).mp (hr1.trans hscale)
    nlinarith
  set lam := ε / (10 * r ^ 2)
  have hlam_pos : 0 < lam := by positivity
  have hlamr : lam * r ≤ 1 / 10 := by
    have h1 : lam * r = ε / (10 * r) := by dsimp only [lam]; field_simp
    rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set η := ε ^ 2 / (20 * r ^ 2)
  have hη_pos : 0 < η := by positivity
  have hη_lt1 : η < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have h1mη_eq : 1 - lam * ε + 5 * lam ^ 2 * r ^ 2 = 1 - η := by
    dsimp only [lam, η]; field_simp; ring
  let surv (t : ℕ) (h : Fin t → α) : Prop :=
    ∀ (s : ℕ) (hs : s ≤ t), a < X s (Fin.take s hs h)
  let pot (t : ℕ) (h : Fin t → α) : ℝ≥0∞ :=
    if surv t h then ENNReal.ofReal (Real.exp (lam * (b - X t h))) else 0
  let E (t : ℕ) : ℝ≥0∞ := ∑' h : Fin t → α, seqProcess step t h * pot t h
  let M (t : ℕ) : ℝ≥0∞ :=
    ∑' h : Fin t → α, seqProcess step t h *
      if surv t h then
        ∑' x : α, step t h x * ENNReal.ofReal (Real.exp (lam * (b - X (t + 1) (Fin.snoc h x))))
      else 0
  -- One-step inequality: M t ≤ ofReal (1 - η) * E t + ofReal 2
  have hM_le (t : ℕ) (ht : t < N) :
      M t ≤ ENNReal.ofReal (1 - η) * E t + ENNReal.ofReal 2 := by
    have hpt (h : Fin t → α) :
        seqProcess step t h *
          (if surv t h then
            ∑' x : α, step t h x * ENNReal.ofReal (Real.exp (lam * (b - X (t + 1) (Fin.snoc h x))))
          else 0) ≤
        ENNReal.ofReal (1 - η) * (seqProcess step t h * pot t h) +
          seqProcess step t h * ENNReal.ofReal 2 := by
      by_cases hh : h ∈ (seqProcess step t).support
      · by_cases hs : surv t h
        · rw [ite_eq_left hs]
          simp only [pot, ite_eq_left hs]
          have hXt_gt_a : a < X t h := by
            have := hs t le_rfl
            simpa [show Fin.take t le_rfl h = h from funext fun _ => rfl] using this
          by_cases hXb : X t h < b
          · have hstep := tsum_mul_exp_neg_le_of_drift (step t h)
              (fun x => X (t + 1) (Fin.snoc h x) - X t h) hr_pos hlam_pos.le hlamr
              (hdrift t ht h hh hXt_gt_a hXb) (htail t ht h hh)
            rw [h1mη_eq] at hstep
            have hfac :
                (∑' x : α, step t h x *
                  ENNReal.ofReal (Real.exp (lam * (b - X (t + 1) (Fin.snoc h x))))) =
                ENNReal.ofReal (Real.exp (lam * (b - X t h))) *
                  ∑' x : α, step t h x *
                    ENNReal.ofReal (Real.exp (-(lam * (X (t + 1) (Fin.snoc h x) - X t h)))) := by
              rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun x => ?_
              have harg : lam * (b - X (t + 1) (Fin.snoc h x)) =
                  lam * (b - X t h) + -(lam * (X (t + 1) (Fin.snoc h x) - X t h)) := by ring
              rw [harg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
              ring
            rw [hfac]
            calc seqProcess step t h *
                  (ENNReal.ofReal (Real.exp (lam * (b - X t h))) *
                    ∑' x : α, step t h x *
                      ENNReal.ofReal (Real.exp (-(lam * (X (t + 1) (Fin.snoc h x) - X t h)))))
                ≤ seqProcess step t h *
                    (ENNReal.ofReal (Real.exp (lam * (b - X t h))) * ENNReal.ofReal (1 - η)) :=
                  mul_le_mul_right (mul_le_mul_right hstep _) _
              _ = ENNReal.ofReal (1 - η) *
                    (seqProcess step t h * ENNReal.ofReal (Real.exp (lam * (b - X t h)))) := by
                  ring
              _ ≤ _ := le_self_add
          · push Not at hXb
            have hstep := tsum_mul_exp_abs_le_two (step t h)
              (fun x => X (t + 1) (Fin.snoc h x) - X t h) hr_pos hlam_pos.le hlamr
              (htail t ht h hh)
            have hle_abs :
                (∑' x : α, step t h x *
                  ENNReal.ofReal (Real.exp (lam * (b - X (t + 1) (Fin.snoc h x))))) ≤
                ∑' x : α, step t h x *
                  ENNReal.ofReal (Real.exp (lam * |X (t + 1) (Fin.snoc h x) - X t h|)) := by
              refine tsum_le_tsum fun x => mul_le_mul_right (ENNReal.ofReal_le_ofReal
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hlam_pos.le))) _
              have hneg := neg_le_abs (X (t + 1) (Fin.snoc h x) - X t h)
              linarith
            exact (mul_le_mul_right (hle_abs.trans hstep) _).trans le_add_self
        · simp [pot, hs]
      · rw [((seqProcess step t).apply_eq_zero_iff h).mpr hh]
        simp
    calc M t ≤ ∑' h : Fin t → α,
          (ENNReal.ofReal (1 - η) * (seqProcess step t h * pot t h) +
            seqProcess step t h * ENNReal.ofReal 2) := tsum_le_tsum hpt
      _ = (∑' h : Fin t → α, ENNReal.ofReal (1 - η) * (seqProcess step t h * pot t h)) +
            (∑' h : Fin t → α, seqProcess step t h * ENNReal.ofReal 2) := tsum_add
      _ = ENNReal.ofReal (1 - η) * E t + ENNReal.ofReal 2 := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, (seqProcess step t).tsum_coe, one_mul]
  -- E (t + 1) ≤ M t
  have hE_succ_le (t : ℕ) : E (t + 1) ≤ M t := by
    dsimp only [E, M]
    rw [seqProcess, tsum_bind_mul]
    refine tsum_le_tsum fun h => ?_
    rw [tsum_map_mul]
    refine mul_le_mul_right ?_ _
    by_cases hs : surv t h
    · rw [ite_eq_left hs]
      refine tsum_le_tsum fun x => mul_le_mul_right ?_ _
      dsimp only [pot]
      split_ifs <;> simp
    · rw [ite_eq_right hs]
      have hzero : ∀ x : α, pot (t + 1) (Fin.snoc h x) = 0 := fun x => by
        dsimp only [pot]
        refine ite_eq_right fun hs1 => hs fun s hst => ?_
        have h1 := hs1 s (Nat.le_succ_of_le hst)
        have htake : Fin.take s (Nat.le_succ_of_le hst) (Fin.snoc (α := fun _ => α) h x) =
            Fin.take s hst h := by
          ext i
          exact Fin.snoc_castSucc (α := fun _ => α) _ _ (Fin.castLE hst i)
        rwa [htake] at h1
      simp [hzero]
  -- Induction: E t ≤ ofReal (2 / η) for all t ≤ N
  have hE_bound (t : ℕ) (ht : t ≤ N) : E t ≤ ENNReal.ofReal (2 / η) := by
    induction t with
    | zero =>
      dsimp only [E]
      rw [seqProcess, tsum_eq_single Fin.elim0 fun h hh =>
        absurd (Subsingleton.elim h Fin.elim0) hh, PMF.pure_apply_self, one_mul]
      dsimp only [pot]
      split_ifs
      · refine ENNReal.ofReal_le_ofReal ?_
        have hexp1 : Real.exp (lam * (b - X 0 Fin.elim0)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hlam_pos.le (by linarith))
        have h2η : 1 ≤ 2 / η := by rw [one_le_div hη_pos]; linarith
        exact hexp1.trans h2η
      · exact zero_le
    | succ t ih =>
      have ht_lt : t < N := Nat.lt_of_succ_le ht
      calc E (t + 1) ≤ M t := hE_succ_le t
        _ ≤ ENNReal.ofReal (1 - η) * E t + ENNReal.ofReal 2 := hM_le t ht_lt
        _ ≤ ENNReal.ofReal (1 - η) * ENNReal.ofReal (2 / η) + ENNReal.ofReal 2 := by
            gcongr; exact ih ht_lt.le
        _ = ENNReal.ofReal ((1 - η) * (2 / η) + 2) := by
            rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity)
              (by norm_num)]
        _ = ENNReal.ofReal (2 / η) := by congr 1; field_simp [hη_pos.ne']; ring
  -- Bound each first-hit event at time t + 1
  let Hit (t : ℕ) : Set (Fin N → α) :=
    {h | ∃ (ht : t + 1 ≤ N), surv t (Fin.take t (Nat.le_of_succ_le ht) h) ∧
      X (t + 1) (Fin.take (t + 1) ht h) ≤ a}
  have hcover :
      {h : Fin N → α | ∃ (t : ℕ) (ht : t ≤ N), X t (Fin.take t ht h) ≤ a} ⊆
        ⋃ t ∈ Finset.range N, Hit t := by
    rintro h ⟨t₀, ht₀, hXle⟩
    have hex : ∃ s : ℕ, ∃ hs : s ≤ N, X s (Fin.take s hs h) ≤ a := ⟨t₀, ht₀, hXle⟩
    obtain ⟨hmN, hmX⟩ := Nat.find_spec hex
    have hm_ne0 : Nat.find hex ≠ 0 := by
      intro hm0
      have h0 : X 0 (Fin.take 0 (Nat.zero_le N) h) ≤ a := by
        revert hmN hmX
        rw [hm0]
        intro _ hmX
        exact hmX
      rw [Subsingleton.elim (Fin.take 0 (Nat.zero_le N) h) Fin.elim0] at h0
      linarith
    obtain ⟨t, ht_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
    have htN : t + 1 ≤ N := by omega
    have htX : X (t + 1) (Fin.take (t + 1) htN h) ≤ a := by
      revert hmN hmX
      rw [ht_eq]
      intro _ hmX
      exact hmX
    refine Set.mem_iUnion₂.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_of_succ_le htN), htN, ?_, htX⟩
    intro s hst
    have hs_lt : s < Nat.find hex := by omega
    have hnot := Nat.find_min hex hs_lt
    push Not at hnot
    have htake : Fin.take s hst (Fin.take t (Nat.le_of_succ_le htN) h) =
        Fin.take s (hst.trans (Nat.le_of_succ_le htN)) h := funext fun _ => rfl
    rw [htake]
    exact hnot (hst.trans (Nat.le_of_succ_le htN))
  have hhit_le (t : ℕ) (ht : t ∈ Finset.range N) :
      ((seqProcess step N).toOuterMeasure (Hit t)).toReal ≤
        (2 / η) * Real.exp (-(lam * ℓ)) := by
    have ht_lt : t < N := Finset.mem_range.mp ht
    have ht1 : t + 1 ≤ N := ht_lt
    let HitShort : Set (Fin (t + 1) → α) :=
      {h' | surv t (Fin.init h') ∧ X (t + 1) h' ≤ a}
    have hpre : Hit t = Fin.take (t + 1) ht1 ⁻¹' HitShort := by
      ext h
      simp only [Hit, HitShort, Set.mem_ofPred_eq, Set.mem_preimage]
      have hinit : Fin.init (Fin.take (t + 1) ht1 h) = Fin.take t (Nat.le_of_succ_le ht1) h :=
        funext fun _ => rfl
      rw [hinit]
      exact ⟨fun ⟨_, hs, hx⟩ => ⟨hs, hx⟩, fun ⟨hs, hx⟩ => ⟨ht1, hs, hx⟩⟩
    have hmarkov : (seqProcess step (t + 1)).toOuterMeasure HitShort *
        ENNReal.ofReal (Real.exp (lam * ℓ)) ≤ ENNReal.ofReal (2 / η) := by
      have hM_t : M t ≤ ENNReal.ofReal (2 / η) := by
        calc M t ≤ ENNReal.ofReal (1 - η) * E t + ENNReal.ofReal 2 := hM_le t ht_lt
          _ ≤ ENNReal.ofReal (1 - η) * ENNReal.ofReal (2 / η) + ENNReal.ofReal 2 := by
              gcongr; exact hE_bound t ht_lt.le
          _ = ENNReal.ofReal ((1 - η) * (2 / η) + 2) := by
              rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity)
                (by norm_num)]
          _ = ENNReal.ofReal (2 / η) := by congr 1; field_simp [hη_pos.ne']; ring
      refine le_trans ?_ hM_t
      rw [toOuterMeasure_eq_tsum_mul_indicator, ← ENNReal.tsum_mul_right, seqProcess]
      simp_rw [mul_assoc]
      rw [tsum_bind_mul]
      refine tsum_le_tsum fun h => ?_
      rw [tsum_map_mul]
      refine mul_le_mul_right ?_ _
      by_cases hs : surv t h
      · rw [ite_eq_left hs]
        refine tsum_le_tsum fun x => ?_
        refine mul_le_mul_right ?_ _
        by_cases hmem : Fin.snoc (α := fun _ => α) h x ∈ HitShort
        · simp only [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hXa : X (t + 1) (Fin.snoc h x) ≤ a := hmem.2
          exact mul_le_mul_of_nonneg_left (by dsimp only [ℓ]; linarith) hlam_pos.le
        · simp [Set.indicator_of_notMem hmem]
      · rw [ite_eq_right hs, nonpos_iff_eq_zero, tsum_eq_zero_iff]
        intro x
        have hx : Fin.snoc (α := fun _ => α) h x ∉ HitShort := fun hmem => by
          have h1 := hmem.1
          rw [Fin.init_snoc] at h1
          exact hs h1
        simp [Set.indicator_of_notMem hx]
    have hpush : (seqProcess step N).toOuterMeasure (Hit t) =
        (seqProcess step (t + 1)).toOuterMeasure HitShort := by
      rw [hpre, ← PMF.toOuterMeasure_map_apply, seqProcess_map_take step ht1]
    rw [hpush]
    have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (by positivity)] at hm
    have hdiv := (le_div_iff₀ (Real.exp_pos (lam * ℓ))).mpr hm
    simpa [div_eq_mul_inv, Real.exp_neg] using hdiv
  -- Union bound over t < N and final exponent algebra
  have hunion :
      ((seqProcess step N).toOuterMeasure
        {h : Fin N → α | ∃ (t : ℕ) (ht : t ≤ N), X t (Fin.take t ht h) ≤ a}).toReal ≤
      (N : ℝ) * ((2 / η) * Real.exp (-(lam * ℓ))) := by
    calc ((seqProcess step N).toOuterMeasure _).toReal
        ≤ ((seqProcess step N).toOuterMeasure (⋃ t ∈ Finset.range N, Hit t)).toReal :=
          toOuterMeasure_toReal_mono _ hcover
      _ ≤ ∑ t ∈ Finset.range N, ((seqProcess step N).toOuterMeasure (Hit t)).toReal :=
          toOuterMeasure_toReal_biUnion_finset_le _ _ _
      _ ≤ ∑ _t ∈ Finset.range N, (2 / η) * Real.exp (-(lam * ℓ)) :=
          Finset.sum_le_sum hhit_le
      _ = (N : ℝ) * ((2 / η) * Real.exp (-(lam * ℓ))) := by simp
  refine hunion.trans ?_
  have hlog_le : Real.log (r / ε) ≤ ε * ℓ / (132 * r ^ 2) := by
    have h1 : r ^ 2 * (132 * Real.log (r / ε)) ≤ ε * ℓ := (le_div_iff₀ (by positivity)).mp hscale
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hratio_sq : r ^ 2 / ε ^ 2 ≤ Real.exp (2 * (ε * ℓ / (132 * r ^ 2))) := by
    have heq : r ^ 2 / ε ^ 2 = Real.exp (2 * Real.log (r / ε)) := by
      rw [show (2 : ℝ) * Real.log (r / ε) = Real.log ((r / ε) ^ 2) by
        rw [Real.log_pow]; norm_num, Real.exp_log (by positivity), div_pow]
    rw [heq]
    exact Real.exp_le_exp.mpr (by linarith)
  have h2η_eq : 2 / η = 40 * (r ^ 2 / ε ^ 2) := by dsimp only [η]; field_simp; ring
  rw [h2η_eq]
  calc (N : ℝ) * (40 * (r ^ 2 / ε ^ 2) * Real.exp (-(lam * ℓ)))
      ≤ Real.exp (ε * ℓ / (132 * r ^ 2)) *
          (40 * Real.exp (2 * (ε * ℓ / (132 * r ^ 2))) * Real.exp (-(lam * ℓ))) := by
        gcongr
    _ = 40 * Real.exp (ε * ℓ / (132 * r ^ 2) + 2 * (ε * ℓ / (132 * r ^ 2)) - lam * ℓ) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
    _ ≤ 40 * Real.exp (-(10 * ε * ℓ / (132 * r ^ 2))) := by
        gcongr
        have hlam_eq : lam * ℓ = ε * ℓ / (10 * r ^ 2) := by dsimp only [lam]; ring
        rw [hlam_eq]
        have hpos_x : 0 ≤ ε * ℓ / r ^ 2 := by positivity
        have hdiff : ε * ℓ / (132 * r ^ 2) + 2 * (ε * ℓ / (132 * r ^ 2)) - ε * ℓ / (10 * r ^ 2) -
            (-(10 * ε * ℓ / (132 * r ^ 2))) = -(2 / 1320 : ℝ) * (ε * ℓ / r ^ 2) := by ring
        linarith

/-- **Oliveto–Witt negative drift theorem** (`arXiv:2505.02765`, Theorem A.1): the `O(exp (-ε ℓ
/ (132 r²)))` tail bound with explicit constant
`40`. -/
theorem oliveto_witt_negative_drift {α : Type*}
    (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (X : ∀ t : ℕ, (Fin t → α) → ℝ)
    {a b ε r : ℝ} (hε : 0 < ε) (hr_pos : 0 < r) (hε_lt_r : ε < r)
    (hr1 : 1 ≤ r ^ 2)
    (hscale : r ^ 2 ≤ ε * (b - a) / (132 * Real.log (r / ε)))
    (hX0 : b ≤ X 0 Fin.elim0)
    (N : ℕ) (hN : (N : ℝ) ≤ Real.exp (ε * (b - a) / (132 * r ^ 2)))
    (hdrift : ∀ t, t < N → ∀ h ∈ (seqProcess step t).support,
      a < X t h → X t h < b →
        ε ≤ ∑' x : α, (step t h x).toReal * (X (t + 1) (Fin.snoc h x) - X t h))
    (htail : ∀ t, t < N → ∀ h ∈ (seqProcess step t).support, ∀ j : ℕ,
      ((step t h).toOuterMeasure
        {x : α | (j : ℝ) * r ≤ |X (t + 1) (Fin.snoc h x) - X t h|}).toReal ≤
        Real.exp (-(j : ℝ))) :
    ((seqProcess step N).toOuterMeasure
        {h : Fin N → α | ∃ (t : ℕ) (ht : t ≤ N), X t (Fin.take t ht h) ≤ a}).toReal ≤
      40 * Real.exp (-(ε * (b - a) / (132 * r ^ 2))) := by
  refine (oliveto_witt_negative_drift_sharp step X hε hr_pos hε_lt_r hr1 hscale hX0 N hN
    hdrift htail).trans ?_
  have hlog_pos : 0 < Real.log (r / ε) := Real.log_pos ((one_lt_div hε).mpr hε_lt_r)
  have hℓ_pos : 0 < b - a := by
    have h2 : 1 * (132 * Real.log (r / ε)) ≤ ε * (b - a) :=
      (le_div_iff₀ (by positivity)).mp (hr1.trans hscale)
    nlinarith
  have hx : 0 ≤ ε * (b - a) / (132 * r ^ 2) := by positivity
  gcongr
  have h10 : 10 * ε * (b - a) / (132 * r ^ 2) = 10 * (ε * (b - a) / (132 * r ^ 2)) := by ring
  linarith

end Papers.arxiv_2505_02765
