module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emma Caizergues, François Durand, Marc Noy,
Élie de Panafieu, and Vlady Ravelomanana, "Probability of a Condorcet Winner for Large
Electorates: An Analytic Combinatorics Approach", arXiv:2505.06028 (v1),
https://arxiv.org/abs/2505.06028. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Analytic.Multivariate.CumulantSmoothness
public import PaperLib.Combinatorics.Analytic.Multivariate.Defs
public import PaperLib.Combinatorics.Analytic.Multivariate.LaplaceMethod
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2505_06028.AsymptoticTaylor
public import Papers.arxiv_2505_06028.AsymptoticTaylorOne
public import Papers.arxiv_2505_06028.SingularityContour

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantitative Taylor Remainder Bounds (`arXiv:2505.06028`, Appendix A.4)

Formalizes the truncated Taylor evaluation bounds and uniform contour remainder estimate
`exists_asymptTaylor_approx` used in Theorem `\label{th:asympt_expansion}` (`arxiv.tex`,
Appendix A.4, lines 3126–3453).

## Main declarations

- `evalSeriesTrunc`: truncated $y$-series evaluation $\sum_{k < m} y^k P_k(i\bm{t})$.
- `exists_asymptTaylor_approx`: uniform $O(y^r (\|\bm{t}\| + 1)^{3r})$ remainder bound for the
  rescaled contour integrand $F(\bm{t}, y)$ on the shrinking region
  $y (\|\bm{t}\| + 1) \le \delta_0$, $y (\|\bm{t}\| + 1)^3 \le \delta_1$, uniformly over bounded
  deviation vectors $\|\bm{d}\| \le D$.

## Source correspondence

- `arxiv.tex`:
  - Appendix A.4 (`\label{th:asympt_expansion}`, lines 3216–3304).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06028

open Filter MvPowerSeries
open scoped Matrix Topology

/-! ### 1. Truncated Power-Series Evaluation and Algebraic Remainder Bounds -/

/-- Truncated complex polynomial evaluation $\sum_{k < m} y^k P_k(i\bm{t})$ of a formal power
series $P \in \mathbb{R}[\bm{X}]\llbracket T \rrbracket$. -/
noncomputable def evalSeriesTrunc {d : ℕ} (P : PowerSeries (MvPolynomial (Fin d) ℝ))
    (m : ℕ) (y : ℝ) (t : Fin d → ℂ) : ℂ :=
  ∑ k ∈ Finset.range m, (y : ℂ) ^ k * evalIPoly (PowerSeries.coeff k P) t

/-- Unfolding definition of `evalSeriesTrunc`. -/
theorem evalSeriesTrunc_def {d : ℕ} (P : PowerSeries (MvPolynomial (Fin d) ℝ))
    (m : ℕ) (y : ℝ) (t : Fin d → ℂ) :
    evalSeriesTrunc P m y t =
      ∑ k ∈ Finset.range m, (y : ℂ) ^ k * evalIPoly (PowerSeries.coeff k P) t := by
  rfl

/-- Total degree upper bound predicate for multivariate polynomials. -/
def DegLe {d : ℕ} (D : ℕ) (P : MvPolynomial (Fin d) ℝ) : Prop :=
  ∀ m ∈ P.support, ∑ j : Fin d, m j ≤ D

/-- Unfolding characterization of `DegLe`. -/
theorem degLe_iff {d : ℕ} {D : ℕ} {P : MvPolynomial (Fin d) ℝ} :
    DegLe D P ↔ ∀ m ∈ P.support, ∑ j : Fin d, m j ≤ D := by
  rfl

/-- Monotonicity of `DegLe` in the degree bound. -/
theorem degLe_mono {d : ℕ} {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) {P : MvPolynomial (Fin d) ℝ}
    (hP : DegLe D₁ P) : DegLe D₂ P :=
  fun m hm ↦ (hP m hm).trans h

private lemma degLe_zero {d : ℕ} (D : ℕ) : DegLe D (0 : MvPolynomial (Fin d) ℝ) := by
  intro m hm; simp at hm

private lemma degLe_C {d : ℕ} (D : ℕ) (c : ℝ) :
    DegLe D (MvPolynomial.C c : MvPolynomial (Fin d) ℝ) := by
  intro m hm
  rw [← MvPolynomial.monomial_zero'] at hm
  have hm0 : m = 0 := by simpa using MvPolynomial.support_monomial_subset hm
  subst hm0; simp

/-- Degree bound for a coordinate variable `X j`. -/
theorem degLe_X {d : ℕ} (j : Fin d) :
    DegLe 1 (MvPolynomial.X j : MvPolynomial (Fin d) ℝ) := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm; simp [Finsupp.single_apply]

/-- Degree bound for scalar multiplication `C c * P`. -/
theorem degLe_C_mul {d : ℕ} {D : ℕ} (c : ℝ) {P : MvPolynomial (Fin d) ℝ}
    (hP : DegLe D P) : DegLe D (MvPolynomial.C c * P) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul (MvPolynomial.C c) P hm) with
    ⟨a, ha, b, hb, rfl⟩
  rw [← MvPolynomial.monomial_zero'] at ha
  have ha0 : a = 0 := by simpa using MvPolynomial.support_monomial_subset ha
  subst ha0; simpa using hP b hb

private lemma degLe_mul {d : ℕ} {D₁ D₂ : ℕ} {P Q : MvPolynomial (Fin d) ℝ}
    (hP : DegLe D₁ P) (hQ : DegLe D₂ Q) : DegLe (D₁ + D₂) (P * Q) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hm) with ⟨a, ha, b, hb, rfl⟩
  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
  exact Nat.add_le_add (hP a ha) (hQ b hb)

private lemma degLe_sum {ι : Type*} {d : ℕ} {D : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin d) ℝ) (hf : ∀ i ∈ s, DegLe D (f i)) :
    DegLe D (∑ i ∈ s, f i) := by
  intro m hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨i, hi, hmi⟩
  exact hf i hi m hmi

/-- Degree bound for polynomial powers `P ^ n`. -/
theorem degLe_pow {d : ℕ} {D : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : DegLe D P) (n : ℕ) : DegLe (n * D) (P ^ n) := by
  induction n with
  | zero => simpa using degLe_C 0 (1 : ℝ)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact degLe_mul ih hP

private lemma degLe_neg {d : ℕ} {D : ℕ} {P : MvPolynomial (Fin d) ℝ} (hP : DegLe D P) :
    DegLe D (-P) := by
  intro m hm
  have : m ∈ P.support := by simpa using hm
  exact hP m this

/-- Degree scaling bound for products of polynomial power series. -/
theorem degLe_series_mul {d c : ℕ} {P Q : PowerSeries (MvPolynomial (Fin d) ℝ)}
    (hP : ∀ k, DegLe (c * k) (PowerSeries.coeff k P))
    (hQ : ∀ k, DegLe (c * k) (PowerSeries.coeff k Q)) :
    ∀ k, DegLe (c * k) (PowerSeries.coeff k (P * Q)) := fun k ↦ by
  rw [PowerSeries.coeff_mul]
  refine degLe_sum _ _ fun p hp ↦ ?_
  have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
  have hmul := degLe_mul (hP p.1) (hQ p.2)
  rwa [← Nat.mul_add, hsum] at hmul

private lemma degLe_series_pow {d c : ℕ} {P : PowerSeries (MvPolynomial (Fin d) ℝ)}
    (hP : ∀ k, DegLe (c * k) (PowerSeries.coeff k P)) (n : ℕ) :
    ∀ k, DegLe (c * k) (PowerSeries.coeff k (P ^ n)) := by
  induction n with
  | zero =>
    intro k; rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact degLe_C _ 1
    · exact degLe_zero _
  | succ n ih =>
    rw [pow_succ]
    exact degLe_series_mul ih hP

private lemma degLe_series_prod {ι : Type*} {d c : ℕ} (s : Finset ι)
    (f : ι → PowerSeries (MvPolynomial (Fin d) ℝ))
    (hf : ∀ i ∈ s, ∀ k, DegLe (c * k) (PowerSeries.coeff k (f i))) :
    ∀ k, DegLe (c * k) (PowerSeries.coeff k (∏ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k; rw [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs
    · exact degLe_C _ 1
    · exact degLe_zero _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact degLe_series_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `evalIPoly` respects addition. -/
theorem evalIPoly_add {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ) (t : Fin d → ℂ) :
    evalIPoly (P + Q) t = evalIPoly P t + evalIPoly Q t := by
  simp [evalIPoly_def]

/-- `evalIPoly` respects subtraction. -/
theorem evalIPoly_sub {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ) (t : Fin d → ℂ) :
    evalIPoly (P - Q) t = evalIPoly P t - evalIPoly Q t := by
  simp only [evalIPoly_def]
  exact map_sub (MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) (fun j ↦ Complex.I * t j)) P Q

/-- `evalIPoly` respects multiplication. -/
theorem evalIPoly_mul {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ) (t : Fin d → ℂ) :
    evalIPoly (P * Q) t = evalIPoly P t * evalIPoly Q t := by
  simp [evalIPoly_def]

/-- `evalIPoly` on constants. -/
theorem evalIPoly_C {d : ℕ} (c : ℝ) (t : Fin d → ℂ) :
    evalIPoly (MvPolynomial.C c) t = (c : ℂ) := by
  simp [evalIPoly_def]

/-- `evalIPoly` on variables. -/
theorem evalIPoly_X {d : ℕ} (j : Fin d) (t : Fin d → ℂ) :
    evalIPoly (MvPolynomial.X j) t = Complex.I * t j := by
  simp [evalIPoly_def]

/-- `evalIPoly` respects finite sums. -/
theorem evalIPoly_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin d) ℝ) (t : Fin d → ℂ) :
    evalIPoly (∑ i ∈ s, f i) t = ∑ i ∈ s, evalIPoly (f i) t := by
  simp [evalIPoly_def]

/-- `evalIPoly` respects powers. -/
theorem evalIPoly_pow {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (n : ℕ) (t : Fin d → ℂ) :
    evalIPoly (P ^ n) t = evalIPoly P t ^ n := by
  simp [evalIPoly_def]

/-- Norm bound for `evalSeriesTrunc` on `y * (‖t‖ + 1) ^ c ≤ 1`. -/
theorem norm_evalSeriesTrunc_le {d c : ℕ} {P : PowerSeries (MvPolynomial (Fin d) ℝ)}
    {m : ℕ} {y : ℝ} {t : Fin d → ℂ} (hy : 0 ≤ y) (hyt : y * (‖t‖ + 1) ^ c ≤ 1)
    (hP : ∀ k < m, DegLe (c * k) (PowerSeries.coeff k P)) :
    ‖evalSeriesTrunc P m y t‖ ≤ ∑ k ∈ Finset.range m, polyL1Norm (PowerSeries.coeff k P) := by
  rw [evalSeriesTrunc_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hkm : k < m := Finset.mem_range.mp hk
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy]
  calc y ^ k * ‖evalIPoly (PowerSeries.coeff k P) t‖
      ≤ y ^ k * (polyL1Norm (PowerSeries.coeff k P) * (‖t‖ + 1) ^ (c * k)) :=
        mul_le_mul_of_nonneg_left (norm_evalIPoly_le (hP k hkm) t) (by positivity)
    _ = polyL1Norm (PowerSeries.coeff k P) * (y * (‖t‖ + 1) ^ c) ^ k := by
        rw [mul_pow, pow_mul]; ring
    _ ≤ polyL1Norm (PowerSeries.coeff k P) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hyt) (polyL1Norm_nonneg _)
    _ = polyL1Norm (PowerSeries.coeff k P) := mul_one _

/-- Product truncation remainder bound for `evalSeriesTrunc`. -/
theorem norm_evalSeriesTrunc_mul_sub_le {d c : ℕ}
    {P Q : PowerSeries (MvPolynomial (Fin d) ℝ)} {m : ℕ} {y : ℝ} {t : Fin d → ℂ}
    (hy : 0 ≤ y) (hyt : y * (‖t‖ + 1) ^ c ≤ 1)
    (hP : ∀ k < m, DegLe (c * k) (PowerSeries.coeff k P))
    (hQ : ∀ k < m, DegLe (c * k) (PowerSeries.coeff k Q)) :
    ‖evalSeriesTrunc P m y t * evalSeriesTrunc Q m y t - evalSeriesTrunc (P * Q) m y t‖ ≤
      (∑ k ∈ Finset.range m, polyL1Norm (PowerSeries.coeff k P)) *
        (∑ k ∈ Finset.range m, polyL1Norm (PowerSeries.coeff k Q)) *
        y ^ m * (‖t‖ + 1) ^ (c * m) := by
  classical
  let term : ℕ × ℕ → ℂ := fun p ↦
    (y : ℂ) ^ (p.1 + p.2) * evalIPoly (PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q) t
  have hmul_eq : evalSeriesTrunc P m y t * evalSeriesTrunc Q m y t =
      ∑ p ∈ Finset.range m ×ˢ Finset.range m, term p := by
    rw [evalSeriesTrunc_def, evalSeriesTrunc_def, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [term]
    rw [pow_add, evalIPoly_mul]
    ring
  have htrunc_eq : evalSeriesTrunc (P * Q) m y t =
      ∑ p ∈ (Finset.range m ×ˢ Finset.range m).filter (fun p ↦ p.1 + p.2 < m), term p := by
    rw [evalSeriesTrunc_def]
    have hsplit : (∑ k ∈ Finset.range m,
          (y : ℂ) ^ k * evalIPoly (PowerSeries.coeff k (P * Q)) t) =
        ∑ k ∈ Finset.range m, ∑ p ∈ Finset.antidiagonal k, term p := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PowerSeries.coeff_mul, evalIPoly_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      dsimp only [term]
      rw [Finset.mem_antidiagonal.mp hp]
    rw [hsplit, ← Finset.sum_sigma (Finset.range m) Finset.antidiagonal (fun q ↦ term q.2)]
    symm
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p⟩) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ by simpa using congr_arg Sigma.snd h) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hp.2, Finset.mem_antidiagonal.mpr rfl⟩
    · rcases Finset.mem_sigma.mp hq with ⟨hk, hp_anti⟩
      have hk_eq : q.2.1 + q.2.2 = q.1 := Finset.mem_antidiagonal.mp hp_anti
      have hlt : q.2.1 + q.2.2 < m := hk_eq ▸ Finset.mem_range.mp hk
      refine ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hlt⟩, ?_⟩
      cases q; exact Sigma.ext hk_eq (heq_of_eq rfl)
  have hdiff : evalSeriesTrunc P m y t * evalSeriesTrunc Q m y t - evalSeriesTrunc (P * Q) m y t =
      ∑ p ∈ (Finset.range m ×ˢ Finset.range m).filter (fun p ↦ m ≤ p.1 + p.2), term p := by
    rw [hmul_eq, htrunc_eq]
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range m ×ˢ Finset.range m)
      (fun p : ℕ × ℕ ↦ p.1 + p.2 < m) term
    simp_rw [not_lt] at hpart
    rw [← hpart]
    ring
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ (Finset.range m ×ˢ Finset.range m).filter (fun p ↦ m ≤ p.1 + p.2), ‖term p‖
      ≤ ∑ p ∈ (Finset.range m ×ˢ Finset.range m).filter (fun p ↦ m ≤ p.1 + p.2),
          (polyL1Norm (PowerSeries.coeff p.1 P) * polyL1Norm (PowerSeries.coeff p.2 Q)) *
            (y ^ m * (‖t‖ + 1) ^ (c * m)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        have hdeg : DegLe (c * (p.1 + p.2))
            (PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q) := by
          rw [Nat.mul_add]
          exact degLe_mul (hP p.1 hp.1.1) (hQ p.2 hp.1.2)
        dsimp only [term]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy]
        have hpow_le : y ^ (p.1 + p.2) * (‖t‖ + 1) ^ (c * (p.1 + p.2)) ≤
            y ^ m * (‖t‖ + 1) ^ (c * m) := by
          have hyt_m : (y * (‖t‖ + 1) ^ c) ^ (p.1 + p.2) ≤ (y * (‖t‖ + 1) ^ c) ^ m :=
            pow_le_pow_of_le_one (by positivity) hyt hp.2
          simpa only [mul_pow, ← pow_mul] using hyt_m
        calc y ^ (p.1 + p.2) * ‖evalIPoly (PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q) t‖
            ≤ y ^ (p.1 + p.2) *
                (polyL1Norm (PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q) *
                  (‖t‖ + 1) ^ (c * (p.1 + p.2))) :=
              mul_le_mul_of_nonneg_left (norm_evalIPoly_le hdeg t) (by positivity)
          _ ≤ (polyL1Norm (PowerSeries.coeff p.1 P) * polyL1Norm (PowerSeries.coeff p.2 Q)) *
                (y ^ (p.1 + p.2) * (‖t‖ + 1) ^ (c * (p.1 + p.2))) := by
              rw [mul_left_comm]
              exact mul_le_mul_of_nonneg_right (polyL1Norm_mul _ _) (by positivity)
          _ ≤ (polyL1Norm (PowerSeries.coeff p.1 P) * polyL1Norm (PowerSeries.coeff p.2 Q)) *
                (y ^ m * (‖t‖ + 1) ^ (c * m)) :=
              mul_le_mul_of_nonneg_left hpow_le
                (mul_nonneg (polyL1Norm_nonneg _) (polyL1Norm_nonneg _))
    _ ≤ ∑ p ∈ Finset.range m ×ˢ Finset.range m,
          (polyL1Norm (PowerSeries.coeff p.1 P) * polyL1Norm (PowerSeries.coeff p.2 Q)) *
            (y ^ m * (‖t‖ + 1) ^ (c * m)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
          mul_nonneg (mul_nonneg (polyL1Norm_nonneg _) (polyL1Norm_nonneg _)) (by positivity)
    _ = _ := by
        rw [← Finset.sum_mul, Finset.sum_product]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        ring

/-- Power truncation remainder bound for `evalSeriesTrunc`. -/
theorem norm_evalSeriesTrunc_pow_sub_le {d c : ℕ}
    {P : PowerSeries (MvPolynomial (Fin d) ℝ)} {m : ℕ} (hm : 1 ≤ m)
    (hP : ∀ k, DegLe (c * k) (PowerSeries.coeff k P)) (a : ℕ) :
    ∃ M ≥ 0, ∀ {y : ℝ} {t : Fin d → ℂ}, 0 ≤ y → y * (‖t‖ + 1) ^ c ≤ 1 →
      ‖evalSeriesTrunc P m y t ^ a - evalSeriesTrunc (P ^ a) m y t‖ ≤
        M * y ^ m * (‖t‖ + 1) ^ (c * m) := by
  let L_P : ℝ := ∑ k ∈ Finset.range m, polyL1Norm (PowerSeries.coeff k P)
  have hLP_nn : 0 ≤ L_P := Finset.sum_nonneg fun _ _ ↦ polyL1Norm_nonneg _
  induction a with
  | zero =>
    refine ⟨0, le_rfl, fun {y} {t} _ _ ↦ ?_⟩
    have hm_split : m = (m - 1) + 1 := by omega
    rw [pow_zero, pow_zero, evalSeriesTrunc_def, hm_split, Finset.sum_range_succ']
    simp [evalIPoly_def]
  | succ a ih =>
    rcases ih with ⟨M_a, hMa_nn, ha_bd⟩
    let L_Pa : ℝ := ∑ k ∈ Finset.range m, polyL1Norm (PowerSeries.coeff k (P ^ a))
    have hLPa_nn : 0 ≤ L_Pa := Finset.sum_nonneg fun _ _ ↦ polyL1Norm_nonneg _
    refine ⟨M_a * L_P + L_Pa * L_P, by positivity, fun {y} {t} hy hyt ↦ ?_⟩
    have htrunc_P : ‖evalSeriesTrunc P m y t‖ ≤ L_P :=
      norm_evalSeriesTrunc_le hy hyt fun k _ ↦ hP k
    have hmul_bd := norm_evalSeriesTrunc_mul_sub_le (P := P ^ a) (Q := P) (m := m) hy hyt
      (fun k _ ↦ degLe_series_pow hP a k) (fun k _ ↦ hP k)
    rw [pow_succ, pow_succ, show evalSeriesTrunc P m y t ^ a * evalSeriesTrunc P m y t -
        evalSeriesTrunc (P ^ a * P) m y t =
      (evalSeriesTrunc P m y t ^ a - evalSeriesTrunc (P ^ a) m y t) * evalSeriesTrunc P m y t +
      (evalSeriesTrunc (P ^ a) m y t * evalSeriesTrunc P m y t -
        evalSeriesTrunc (P ^ a * P) m y t) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    calc ‖evalSeriesTrunc P m y t ^ a - evalSeriesTrunc (P ^ a) m y t‖ *
            ‖evalSeriesTrunc P m y t‖ +
          ‖evalSeriesTrunc (P ^ a) m y t * evalSeriesTrunc P m y t -
            evalSeriesTrunc (P ^ a * P) m y t‖
        ≤ (M_a * y ^ m * (‖t‖ + 1) ^ (c * m)) * L_P +
            L_Pa * L_P * y ^ m * (‖t‖ + 1) ^ (c * m) :=
          add_le_add (mul_le_mul (ha_bd hy hyt) htrunc_P (norm_nonneg _) (by positivity)) hmul_bd
      _ = (M_a * L_P + L_Pa * L_P) * y ^ m * (‖t‖ + 1) ^ (c * m) := by ring

/-- Finite-product truncation remainder bound for `evalSeriesTrunc`. -/
theorem norm_evalSeriesTrunc_prod_sub_le {ι : Type*} {d c : ℕ} (s : Finset ι)
    (f : ι → PowerSeries (MvPolynomial (Fin d) ℝ)) {m : ℕ} (hm : 1 ≤ m)
    (hf : ∀ i ∈ s, ∀ k, DegLe (c * k) (PowerSeries.coeff k (f i))) :
    ∃ M ≥ 0, ∀ {y : ℝ} {t : Fin d → ℂ}, 0 ≤ y → y * (‖t‖ + 1) ^ c ≤ 1 →
      ‖(∏ i ∈ s, evalSeriesTrunc (f i) m y t) -
          evalSeriesTrunc (∏ i ∈ s, f i) m y t‖ ≤
        M * y ^ m * (‖t‖ + 1) ^ (c * m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, fun {y} {t} _ _ ↦ ?_⟩
    have hm_split : m = (m - 1) + 1 := by omega
    rw [Finset.prod_empty, Finset.prod_empty, evalSeriesTrunc_def, hm_split, Finset.sum_range_succ']
    simp [evalIPoly_def]
  | insert a s ha ih =>
    have hfs : ∀ i ∈ s, ∀ k, DegLe (c * k) (PowerSeries.coeff k (f i)) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rcases ih hfs with ⟨M_s, hMs_nn, hs_bd⟩
    let L_a : ℝ := ∑ k ∈ Finset.range m, polyL1Norm (PowerSeries.coeff k (f a))
    let L_s : ℝ := ∑ k ∈ Finset.range m, polyL1Norm (PowerSeries.coeff k (∏ i ∈ s, f i))
    have hLa_nn : 0 ≤ L_a := Finset.sum_nonneg fun _ _ ↦ polyL1Norm_nonneg _
    have hLs_nn : 0 ≤ L_s := Finset.sum_nonneg fun _ _ ↦ polyL1Norm_nonneg _
    refine ⟨L_a * M_s + L_a * L_s, by positivity, fun {y} {t} hy hyt ↦ ?_⟩
    have htrunc_a : ‖evalSeriesTrunc (f a) m y t‖ ≤ L_a :=
      norm_evalSeriesTrunc_le hy hyt fun k _ ↦ hf a (Finset.mem_insert_self a s) k
    have hmul_bd := norm_evalSeriesTrunc_mul_sub_le (P := f a) (Q := ∏ i ∈ s, f i) (m := m) hy hyt
      (fun k _ ↦ hf a (Finset.mem_insert_self a s) k)
      (fun k _ ↦ degLe_series_prod s f hfs k)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      show evalSeriesTrunc (f a) m y t * ∏ i ∈ s, evalSeriesTrunc (f i) m y t -
          evalSeriesTrunc (f a * ∏ i ∈ s, f i) m y t =
        evalSeriesTrunc (f a) m y t *
          ((∏ i ∈ s, evalSeriesTrunc (f i) m y t) - evalSeriesTrunc (∏ i ∈ s, f i) m y t) +
        (evalSeriesTrunc (f a) m y t * evalSeriesTrunc (∏ i ∈ s, f i) m y t -
          evalSeriesTrunc (f a * ∏ i ∈ s, f i) m y t) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    calc ‖evalSeriesTrunc (f a) m y t‖ *
            ‖(∏ i ∈ s, evalSeriesTrunc (f i) m y t) - evalSeriesTrunc (∏ i ∈ s, f i) m y t‖ +
          ‖evalSeriesTrunc (f a) m y t * evalSeriesTrunc (∏ i ∈ s, f i) m y t -
            evalSeriesTrunc (f a * ∏ i ∈ s, f i) m y t‖
        ≤ L_a * (M_s * y ^ m * (‖t‖ + 1) ^ (c * m)) +
            L_a * L_s * y ^ m * (‖t‖ + 1) ^ (c * m) :=
          add_le_add (mul_le_mul htrunc_a (hs_bd hy hyt) (norm_nonneg _) hLa_nn) hmul_bd
      _ = (L_a * M_s + L_a * L_s) * y ^ m * (‖t‖ + 1) ^ (c * m) := by ring

private lemma evalIPoly_expMomentPoly {d : ℕ} {F : MvPowerSeries (Fin d) ℝ}
    {ζ : Fin d → ℝ} (hζ : ∀ j, 0 ≤ ζ j) (hconv : F.ConvergesNear ζ)
    (q : ℕ) (t : Fin d → ℂ) :
    evalIPoly (expMomentPoly F ζ q) t =
      (1 / (q.factorial : ℂ)) * ∑' m : Fin d →₀ ℕ,
        ((MvPowerSeries.coeff m F : ℝ) : ℂ) * (∏ j : Fin d, (ζ j : ℂ) ^ (m j)) *
          (∑ j : Fin d, (m j : ℂ) * (Complex.I * t j)) ^ q := by
  rw [expMomentPoly_def, evalIPoly_mul, evalIPoly_C, evalIPoly_sum]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  congr 1
  have hterm : ∀ f : Fin q → Fin d, Summable (fun m : Fin d →₀ ℕ ↦
      ((MvPowerSeries.coeff m F : ℝ) : ℂ) * (∏ j : Fin d, (ζ j : ℂ) ^ (m j)) *
        ((∏ i : Fin q, (m (f i) : ℂ)) * ∏ i : Fin q, (Complex.I * t (f i)))) := fun f ↦ by
    have hdom := (summable_abs_coeff_mul_prod_mul_sum_pow hζ hconv q).mul_right
      (∏ i : Fin q, ‖Complex.I * t (f i)‖)
    refine Summable.of_norm_bounded hdom fun m ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod,
      norm_prod, norm_prod]
    have h1 : (∏ j : Fin d, ‖(ζ j : ℂ) ^ (m j)‖) = ∏ j : Fin d, ζ j ^ (m j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hζ j)]
    have h2 : (∏ i : Fin q, ‖(m (f i) : ℂ)‖) = ∏ i : Fin q, (m (f i) : ℝ) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Complex.norm_natCast]
    rw [h1, h2, ← mul_assoc]
    have hprod_le : (∏ i : Fin q, (m (f i) : ℝ)) ≤ (∑ j : Fin d, (m j : ℝ)) ^ q := by
      calc (∏ i : Fin q, (m (f i) : ℝ))
          ≤ ∏ _i : Fin q, (∑ j : Fin d, (m j : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦
              Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ (f i))
        _ = (∑ j : Fin d, (m j : ℝ)) ^ q := by simp
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le
      (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ j) _)))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hsplit : ∑ f : Fin q → Fin d, evalIPoly (MvPolynomial.C (∑' m : Fin d →₀ ℕ,
        MvPowerSeries.coeff m F * (∏ j : Fin d, ζ j ^ (m j)) * ∏ i : Fin q, (m (f i) : ℝ)) *
        ∏ i : Fin q, MvPolynomial.X (f i)) t =
      ∑ f : Fin q → Fin d, ∑' m : Fin d →₀ ℕ,
        ((MvPowerSeries.coeff m F : ℝ) : ℂ) * (∏ j : Fin d, (ζ j : ℂ) ^ (m j)) *
          ((∏ i : Fin q, (m (f i) : ℂ)) * ∏ i : Fin q, (Complex.I * t (f i))) := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [evalIPoly_mul, evalIPoly_C]
    have hprod_X : evalIPoly (∏ i : Fin q, (MvPolynomial.X (f i) : MvPolynomial (Fin d) ℝ)) t =
        ∏ i : Fin q, (Complex.I * t (f i)) := by
      simp [evalIPoly_def]
    rw [hprod_X, Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    push_cast; ring
  rw [hsplit, ← Summable.tsum_finsetSum (fun f _ ↦ hterm f)]
  refine tsum_congr fun m ↦ ?_
  rw [← Finset.mul_sum, Fintype.sum_pow]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ (Finset.prod_mul_distrib).symm

/-! ### 2. Explicit $k = 1$ Taylor Polynomial Formula -/

/-- Exponential Taylor series factor $S_1$ for $A(\bm{\zeta} e^{i y \bm{t}})$. -/
noncomputable def remS1 {d : ℕ} (A : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  PowerSeries.mk fun q ↦ expMomentPoly A (Real.expVec τ) q

/-- Unfolding definition of `remS1`. -/
theorem remS1_def {d : ℕ} (A : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) :
    remS1 A τ = PowerSeries.mk fun q ↦ expMomentPoly A (Real.expVec τ) q := by rfl

/-- Subcritical denominator series factor $S_2$. -/
noncomputable def remS2 {d : ℕ} (τ : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  ∏ j ∈ MvPowerSeries.subcriticalSet τ, PowerSeries.mk fun m ↦
    MvPolynomial.C (PowerSeries.coeff m (subcriticalFactorSeries (Real.expVec τ j))) *
      MvPolynomial.X j ^ m

/-- Unfolding definition of `remS2`. -/
theorem remS2_def {d : ℕ} (τ : Fin d → ℝ) :
    remS2 τ = ∏ j ∈ MvPowerSeries.subcriticalSet τ, PowerSeries.mk fun m ↦
      MvPolynomial.C (PowerSeries.coeff m (subcriticalFactorSeries (Real.expVec τ j))) *
        MvPolynomial.X j ^ m := by rfl

/-- Critical denominator series factor $S_3$. -/
noncomputable def remS3 {d : ℕ} (τ : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  ∏ j ∈ MvPowerSeries.criticalSet τ, PowerSeries.mk fun m ↦
    MvPolynomial.C (PowerSeries.coeff m criticalFactorSeries) * MvPolynomial.X j ^ m

/-- Unfolding definition of `remS3`. -/
theorem remS3_def {d : ℕ} (τ : Fin d → ℝ) :
    remS3 τ = ∏ j ∈ MvPowerSeries.criticalSet τ, PowerSeries.mk fun m ↦
      MvPolynomial.C (PowerSeries.coeff m criticalFactorSeries) * MvPolynomial.X j ^ m := by rfl

/-- Deviation exponential series factor $S_4(\bm{d})$. -/
noncomputable def remS4 {d : ℕ} (dvec : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  PowerSeries.mk fun q ↦
    MvPolynomial.C (1 / (q.factorial : ℝ)) *
      (- ∑ j : Fin d, MvPolynomial.C (dvec j) * MvPolynomial.X j) ^ q

/-- Unfolding definition of `remS4`. -/
theorem remS4_def {d : ℕ} (dvec : Fin d → ℝ) :
    remS4 dvec = PowerSeries.mk fun q ↦
      MvPolynomial.C (1 / (q.factorial : ℝ)) *
        (- ∑ j : Fin d, MvPolynomial.C (dvec j) * MvPolynomial.X j) ^ q := by rfl

/-- Normalized shifted $B$-series $U_B$. -/
noncomputable def remUB {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  let ζ := Real.expVec τ
  let Z := B.evalReal ζ
  PowerSeries.mk fun q ↦ if q = 0 then 0 else MvPolynomial.C (1 / Z) * expMomentPoly B ζ q

/-- Unfolding definition of `remUB`. -/
theorem remUB_def {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) :
    remUB B τ = PowerSeries.mk fun q ↦
      if q = 0 then 0 else MvPolynomial.C (1 / B.evalReal (Real.expVec τ)) *
        expMomentPoly B (Real.expVec τ) q := by rfl

/-- Order-$m$ logarithmic cumulant Taylor polynomial. -/
noncomputable def remLogTerm {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ)
    (m : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ a ∈ Finset.Ico 1 (m + 1),
    MvPolynomial.C ((-1 : ℝ) ^ (a - 1) / (a : ℝ)) * PowerSeries.coeff m (remUB B τ ^ a)

/-- Unfolding definition of `remLogTerm`. -/
theorem remLogTerm_def {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) (m : ℕ) :
    remLogTerm B τ m = ∑ a ∈ Finset.Ico 1 (m + 1),
      MvPolynomial.C ((-1 : ℝ) ^ (a - 1) / (a : ℝ)) * PowerSeries.coeff m (remUB B τ ^ a) := by rfl

/-- Cubic-and-higher logarithmic cumulant tail series $E_{\mathrm{tail}}$. -/
noncomputable def remETail {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  PowerSeries.mk fun m ↦ if m = 0 then 0 else remLogTerm B τ (m + 2)

/-- Unfolding definition of `remETail`. -/
theorem remETail_def {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) :
    remETail B τ = PowerSeries.mk fun m ↦ if m = 0 then 0 else remLogTerm B τ (m + 2) := by rfl

/-- Exponential of cubic-and-higher cumulant tail series $S_5$. -/
noncomputable def remS5 {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  PowerSeries.mk fun m ↦
    ∑ s ∈ Finset.range (m + 1),
      MvPolynomial.C (1 / (s.factorial : ℝ)) * PowerSeries.coeff m (remETail B τ ^ s)

/-- Unfolding definition of `remS5`. -/
theorem remS5_def {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) :
    remS5 B τ = PowerSeries.mk fun m ↦
      ∑ s ∈ Finset.range (m + 1),
        MvPolynomial.C (1 / (s.factorial : ℝ)) * PowerSeries.coeff m (remETail B τ ^ s) := by rfl

/-- Identification of `asymptTaylorPoly` with `remS1 * remS2 * remS3 * remS4 * remS5`. -/
theorem asymptTaylorPoly_eq_remProd {d : ℕ} (B A : MvPowerSeries (Fin d) ℝ)
    (τ : Fin d → ℝ) (k : ℕ) (dvec : Fin d → ℝ) :
    asymptTaylorPoly B A τ k dvec =
      PowerSeries.coeff k (remS1 A τ * remS2 τ * remS3 τ * remS4 dvec * remS5 B τ) := by
  rw [asymptTaylorPoly_def]
  rfl

/-- Identification of `remLogTerm` with `logCumulantTaylorPoly`. -/
theorem remLogTerm_eq_logCumulantTaylorPoly {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (τ : Fin d → ℝ) (m : ℕ) :
    remLogTerm B τ m = logCumulantTaylorPoly B τ m := by
  rw [remLogTerm, logCumulantTaylorPoly_def]
  rfl

/-! ### 2. Analytic Factor Taylor Approximations -/

/-- Taylor remainder bound for `Complex.log (1 + u)` on `‖u‖ ≤ 1 / 2`. -/
theorem norm_log_one_add_sub_sum_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) {N : ℕ} (hN : 1 ≤ N) :
    ‖Complex.log (1 + u) -
        ∑ a ∈ Finset.Ico 1 N, ((-1 : ℂ) ^ (a - 1) / (a : ℂ)) * u ^ a‖ ≤
      2 * ‖u‖ ^ N := by
  let h : ℝ → ℂ := fun s ↦ Complex.log (1 + (s : ℂ) * u) -
    ∑ a ∈ Finset.Ico 1 N, ((-1 : ℂ) ^ (a - 1) / (a : ℂ)) * ((s : ℂ) * u) ^ a
  let h' : ℝ → ℂ := fun s ↦ u * (-((s : ℂ) * u)) ^ (N - 1) / (1 + (s : ℂ) * u)
  have hsu_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖(s : ℂ) * u‖ ≤ 1 / 2 := fun s hs ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    nlinarith [hs.2, norm_nonneg u]
  have hslit : ∀ s ∈ Set.Icc (0 : ℝ) 1, 1 + (s : ℂ) * u ∈ Complex.slitPlane := fun s hs ↦
    Complex.mem_slitPlane_iff.mpr <| Or.inl <| by
      have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hsu_le s hs))).1
      simp only [Complex.add_re, Complex.one_re]; linarith
  have hgeom : ∀ (x : ℂ) (m : ℕ),
      (1 - x) * ∑ b ∈ Finset.range m, x ^ b = 1 - x ^ m := fun x m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt h (h' s) (Set.Icc (0 : ℝ) 1) s := fun s hs ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * u) u s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const u
    have hlog_d : HasDerivAt (fun x : ℝ ↦ Complex.log (1 + (x : ℂ) * u))
        (u / (1 + (s : ℂ) * u)) s :=
      (hlin.const_add 1).clog_real (hslit s hs)
    have hterm_d : ∀ a ∈ Finset.Ico 1 N, HasDerivAt
        (fun x : ℝ ↦ ((-1 : ℂ) ^ (a - 1) / (a : ℂ)) * ((x : ℂ) * u) ^ a)
        (u * (-((s : ℂ) * u)) ^ (a - 1)) s := fun a ha ↦ by
      have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
      have ha_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine ((hlin.pow a).const_mul ((-1 : ℂ) ^ (a - 1) / (a : ℂ))).congr_deriv ?_
      rw [show (-((s : ℂ) * u)) ^ (a - 1) = (-1 : ℂ) ^ (a - 1) * ((s : ℂ) * u) ^ (a - 1) by
        rw [← mul_pow, neg_one_mul]]
      field_simp [ha_ne]
    have hsum_d := HasDerivAt.fun_sum (u := Finset.Ico 1 N) (fun a ha ↦ hterm_d a ha)
    refine (hlog_d.sub hsum_d).congr_deriv ?_ |>.hasDerivWithinAt
    have hreindex : (∑ a ∈ Finset.Ico 1 N, u * (-((s : ℂ) * u)) ^ (a - 1)) =
        u * ∑ b ∈ Finset.range (N - 1), (-((s : ℂ) * u)) ^ b := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun a _ ↦ a - 1) (fun a ha ↦ ?_)
        (fun a₁ ha₁ a₂ ha₂ h ↦ by
          have h1 := (Finset.mem_Ico.mp ha₁).1
          have h2 := (Finset.mem_Ico.mp ha₂).1
          omega)
        (fun b hb ↦ ⟨b + 1, Finset.mem_Ico.mpr ⟨by omega, by
          have := Finset.mem_range.mp hb; omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
      have ha_m := Finset.mem_Ico.mp ha
      exact Finset.mem_range.mpr (by omega)
    have hne : 1 + (s : ℂ) * u ≠ 0 := Complex.slitPlane_ne_zero (hslit s hs)
    have hg := hgeom (-((s : ℂ) * u)) (N - 1)
    rw [sub_neg_eq_add] at hg
    dsimp only [h']
    rw [hreindex, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
    linear_combination -u * hg
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖h' s‖ ≤ 2 * ‖u‖ ^ N := fun s hs ↦ by
    have htri := norm_sub_norm_le (1 : ℂ) (-((s : ℂ) * u))
    rw [sub_neg_eq_add, norm_one, norm_neg] at htri
    have hden : (1 / 2 : ℝ) ≤ ‖1 + (s : ℂ) * u‖ := by linarith [hsu_le s ⟨hs.1, hs.2.le⟩]
    have hnum : ‖u * (-((s : ℂ) * u)) ^ (N - 1)‖ ≤ ‖u‖ ^ N := by
      rw [norm_mul, norm_pow, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      calc ‖u‖ * (s * ‖u‖) ^ (N - 1) ≤ ‖u‖ * (1 * ‖u‖) ^ (N - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hs.1 (norm_nonneg u))
              (mul_le_mul_of_nonneg_right hs.2.le (norm_nonneg u)) _) (norm_nonneg u)
        _ = ‖u‖ ^ (1 + (N - 1)) := by rw [one_mul, pow_add, pow_one]
        _ = ‖u‖ ^ N := by congr 1; omega
    dsimp only [h']; rw [norm_div]
    exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq (by ring)
  have h0 : h 0 = 0 := by
    dsimp only [h]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.log_one]
    suffices hsum0 : (∑ a ∈ Finset.Ico 1 N,
        ((-1 : ℂ) ^ (a - 1) / (a : ℂ)) * (0 : ℂ) ^ a) = 0 by
      rw [hsum0, sub_zero]
    exact Finset.sum_eq_zero fun a ha ↦ by
      have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
      rw [zero_pow (by omega), mul_zero]
  have hm := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  rw [h0, sub_zero] at hm
  simpa [h] using hm

/-- Exponential Taylor remainder bound for an analytic multivariate power series near $\bm{\zeta}$.
-/
theorem evalComplex_sub_evalSeriesTrunc_le {d : ℕ} (hd : 1 ≤ d)
    {F : MvPowerSeries (Fin d) ℝ} {ζ : Fin d → ℝ} (hζ_pos : ∀ j, 0 < ζ j)
    (hF : F.ConvergesNear ζ) (m : ℕ) :
    ∃ δ_F > 0, ∃ M_F ≥ 0, ∀ {y : ℝ} {t : Fin d → ℂ}, 0 ≤ y →
      y * (‖t‖ + 1) ≤ δ_F →
      let w : Fin d → ℂ := fun j ↦ Complex.I * (y : ℂ) * t j
      ‖F.evalComplex (fun j ↦ (ζ j : ℂ) * Complex.exp (w j)) -
          evalSeriesTrunc (PowerSeries.mk fun q ↦ expMomentPoly F ζ q) m y t‖ ≤
        M_F * y ^ m * (‖t‖ + 1) ^ m := by
  have hconv_copy := hF
  rw [convergesNear_def] at hconv_copy
  rcases hconv_copy with ⟨R, hR_lt, hR_conv⟩
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
  have hR_ratio : ∀ j : Fin d, 1 < R j / ζ j := fun j ↦
    (one_lt_div (hζ_pos j)).mpr (by simpa [abs_of_pos (hζ_pos j)] using hR_lt j)
  let δ_F : ℝ := min 1 ((Finset.univ.inf' hne fun j : Fin d ↦ Real.log (R j / ζ j)) / 2)
  have hδ_pos : 0 < δ_F := lt_min zero_lt_one
    (half_pos ((Finset.lt_inf'_iff hne).mpr fun j _ ↦ Real.log_pos (hR_ratio j)))
  let ζ' : Fin d → ℝ := fun j ↦ ζ j * Real.exp δ_F
  have hζ'_pos : ∀ j, 0 < ζ' j := fun j ↦ mul_pos (hζ_pos j) (Real.exp_pos _)
  have hζ'_conv : F.ConvergesNear ζ' := by
    rw [convergesNear_def]
    refine ⟨R, fun j ↦ ?_, hR_conv⟩
    have hlog_le : 2 * δ_F ≤ Real.log (R j / ζ j) := by
      have h1 : δ_F ≤ (Finset.univ.inf' hne fun j : Fin d ↦ Real.log (R j / ζ j)) / 2 :=
        min_le_right _ _
      linarith [Finset.inf'_le (fun k : Fin d ↦ Real.log (R k / ζ k)) (Finset.mem_univ j)]
    have hexp_lt : Real.exp δ_F < R j / ζ j := by
      rw [← Real.log_lt_log_iff (Real.exp_pos _) (zero_lt_one.trans (hR_ratio j)), Real.log_exp]
      linarith
    rw [abs_of_pos (hζ'_pos j)]
    exact (lt_div_iff₀' (hζ_pos j)).mp hexp_lt
  have hsum_ζ' : Summable (fun α : Fin d →₀ ℕ ↦
      |MvPowerSeries.coeff α F| * (∏ j : Fin d, ζ' j ^ (α j)) *
        (∑ j : Fin d, (α j : ℝ)) ^ m) :=
    summable_abs_coeff_mul_prod_mul_sum_pow (fun j ↦ (hζ'_pos j).le) hζ'_conv m
  let M_F : ℝ := ∑' α : Fin d →₀ ℕ,
    |MvPowerSeries.coeff α F| * (∏ j : Fin d, ζ' j ^ (α j)) * (∑ j : Fin d, (α j : ℝ)) ^ m
  have hMF_nn : 0 ≤ M_F := tsum_nonneg fun α ↦
    mul_nonneg (mul_nonneg (abs_nonneg _)
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ'_pos j).le _))
      (by positivity)
  refine ⟨δ_F, hδ_pos, M_F, hMF_nn, fun {y} {t} hy hyt ↦ ?_⟩
  intro w
  let S : (Fin d →₀ ℕ) → ℝ := fun α ↦ ∑ j : Fin d, (α j : ℝ)
  let L : (Fin d →₀ ℕ) → ℂ := fun α ↦ ∑ j : Fin d, (α j : ℂ) * w j
  have hw_le : ‖w‖ ≤ δ_F := (pi_norm_le_iff_of_nonneg hδ_pos.le).mpr fun j ↦ by
    have hwj : ‖w j‖ ≤ y * (‖t‖ + 1) := by
      rw [show w j = Complex.I * (y : ℂ) * t j from rfl, norm_mul, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_of_nonneg hy]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm t j).trans (by linarith)) hy
    exact hwj.trans hyt
  have hL_le : ∀ α : Fin d →₀ ℕ, ‖L α‖ ≤ S α * ‖w‖ := fun α ↦ (norm_sum_le _ _).trans <| by
    dsimp only [S]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w j) (Nat.cast_nonneg _)
  have hL_exp : ∀ α : Fin d →₀ ℕ,
      (∏ j : Fin d, ζ j ^ (α j)) * Real.exp ‖L α‖ ≤ ∏ j : Fin d, ζ' j ^ (α j) := fun α ↦ by
    have hexp_le : Real.exp ‖L α‖ ≤ Real.exp (δ_F * S α) :=
      Real.exp_le_exp.mpr ((hL_le α).trans ((mul_le_mul_of_nonneg_left hw_le
        (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)).trans_eq (mul_comm _ _)))
    have hprod_exp : (∏ j : Fin d, ζ' j ^ (α j)) =
        (∏ j : Fin d, ζ j ^ (α j)) * Real.exp (δ_F * S α) := by
      simp_rw [ζ', mul_pow, Finset.prod_mul_distrib, ← Real.exp_nat_mul, ← Real.exp_sum]
      congr 2
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm (α j : ℝ) δ_F
    rw [hprod_exp]
    exact mul_le_mul_of_nonneg_left hexp_le
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ_pos j).le _)
  have hsum_exp : Summable (fun α : Fin d →₀ ℕ ↦
      ((MvPowerSeries.coeff α F : ℝ) : ℂ) * (∏ j : Fin d, (ζ j : ℂ) ^ (α j)) *
        Complex.exp (L α)) := by
    have hsum0 := summable_abs_coeff_mul_prod_mul_sum_pow (fun j ↦ (hζ'_pos j).le) hζ'_conv 0
    have hsum0' : Summable (fun α : Fin d →₀ ℕ ↦
        |MvPowerSeries.coeff α F| * ∏ j : Fin d, ζ' j ^ (α j)) := by
      simpa using hsum0
    refine Summable.of_norm_bounded hsum0' fun α ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod, Complex.norm_exp]
    have hprod_ζ : (∏ j : Fin d, ‖(ζ j : ℂ) ^ (α j)‖) = ∏ j : Fin d, ζ j ^ (α j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hζ_pos j).le]
    rw [hprod_ζ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Complex.re_le_norm _))
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ_pos j).le _)).trans (hL_exp α)
  have hsum_q : ∀ q : ℕ, Summable (fun α : Fin d →₀ ℕ ↦
      ((MvPowerSeries.coeff α F : ℝ) : ℂ) * (∏ j : Fin d, (ζ j : ℂ) ^ (α j)) *
        (L α ^ q / (q.factorial : ℂ))) := fun q ↦ by
    have hdom := (summable_abs_coeff_mul_prod_mul_sum_pow (fun j ↦ (hζ_pos j).le) hF q).mul_right
      (‖w‖ ^ q / (q.factorial : ℝ))
    refine Summable.of_norm_bounded hdom fun α ↦ ?_
    rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_prod,
      Complex.norm_natCast]
    have hprod_ζ : (∏ j : Fin d, ‖(ζ j : ℂ) ^ (α j)‖) = ∏ j : Fin d, ζ j ^ (α j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hζ_pos j).le]
    rw [hprod_ζ]
    have hLq : ‖L α‖ ^ q / (q.factorial : ℝ) ≤ S α ^ q * (‖w‖ ^ q / (q.factorial : ℝ)) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hL_le α) q
      rw [mul_pow] at h1
      calc ‖L α‖ ^ q / (q.factorial : ℝ) ≤ S α ^ q * ‖w‖ ^ q / (q.factorial : ℝ) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = S α ^ q * (‖w‖ ^ q / (q.factorial : ℝ)) := by ring
    calc |MvPowerSeries.coeff α F| * (∏ j : Fin d, ζ j ^ (α j)) *
            (‖L α‖ ^ q / (q.factorial : ℝ))
        ≤ |MvPowerSeries.coeff α F| * (∏ j : Fin d, ζ j ^ (α j)) *
            (S α ^ q * (‖w‖ ^ q / (q.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hLq (mul_nonneg (abs_nonneg _)
            (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ_pos j).le _))
      _ = _ := by dsimp only [S]; ring
  have hFeval : F.evalComplex (fun j ↦ (ζ j : ℂ) * Complex.exp (w j)) =
      ∑' α : Fin d →₀ ℕ, ((MvPowerSeries.coeff α F : ℝ) : ℂ) *
        (∏ j : Fin d, (ζ j : ℂ) ^ (α j)) * Complex.exp (L α) := by
    rw [evalComplex_def]
    refine tsum_congr fun α ↦ ?_
    have hprod : (∏ j : Fin d, ((ζ j : ℂ) * Complex.exp (w j)) ^ (α j)) =
        (∏ j : Fin d, (ζ j : ℂ) ^ (α j)) * Complex.exp (L α) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← Complex.exp_nat_mul, ← Complex.exp_sum]; rfl
    rw [hprod, mul_assoc]
  have htrunc_eq : evalSeriesTrunc (PowerSeries.mk fun q ↦ expMomentPoly F ζ q) m y t =
      ∑' α : Fin d →₀ ℕ, ((MvPowerSeries.coeff α F : ℝ) : ℂ) *
        (∏ j : Fin d, (ζ j : ℂ) ^ (α j)) *
          ∑ q ∈ Finset.range m, L α ^ q / (q.factorial : ℂ) := by
    have hterm_q : ∀ q : ℕ, (y : ℂ) ^ q * evalIPoly (expMomentPoly F ζ q) t =
        ∑' α : Fin d →₀ ℕ, ((MvPowerSeries.coeff α F : ℝ) : ℂ) *
          (∏ j : Fin d, (ζ j : ℂ) ^ (α j)) * (L α ^ q / (q.factorial : ℂ)) := fun q ↦ by
      rw [evalIPoly_expMomentPoly (fun j ↦ (hζ_pos j).le) hF q t, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun α ↦ ?_
      have hLq : L α ^ q = (y : ℂ) ^ q * (∑ j : Fin d, (α j : ℂ) * (Complex.I * t j)) ^ q := by
        rw [← mul_pow, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [w]; ring
      rw [hLq]; ring
    rw [evalSeriesTrunc_def]
    simp_rw [PowerSeries.coeff_mk, hterm_q]
    rw [← Summable.tsum_finsetSum fun q _ ↦ hsum_q q]
    refine tsum_congr fun α ↦ ?_
    rw [Finset.mul_sum]
  rw [hFeval, htrunc_eq]
  have hsum_all : Summable (fun α : Fin d →₀ ℕ ↦
      ((MvPowerSeries.coeff α F : ℝ) : ℂ) * (∏ j : Fin d, (ζ j : ℂ) ^ (α j)) *
        ∑ q ∈ Finset.range m, L α ^ q / (q.factorial : ℂ)) :=
    (summable_sum fun q _ ↦ hsum_q q).congr fun α ↦ (Finset.mul_sum _ _ _).symm
  rw [← hsum_exp.tsum_sub hsum_all]
  have hw_norm_bd : ‖w‖ ≤ y * (‖t‖ + 1) := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ by
    rw [show w j = Complex.I * (y : ℂ) * t j from rfl, norm_mul, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_of_nonneg hy]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm t j).trans (by linarith)) hy
  have hmaj : Summable (fun α : Fin d →₀ ℕ ↦
      (|MvPowerSeries.coeff α F| * (∏ j : Fin d, ζ' j ^ (α j)) * S α ^ m) *
        (y ^ m * (‖t‖ + 1) ^ m)) := hsum_ζ'.mul_right (y ^ m * (‖t‖ + 1) ^ m)
  have hterm_bd : ∀ α : Fin d →₀ ℕ,
      ‖((MvPowerSeries.coeff α F : ℝ) : ℂ) * (∏ j : Fin d, (ζ j : ℂ) ^ (α j)) *
          Complex.exp (L α) -
        ((MvPowerSeries.coeff α F : ℝ) : ℂ) * (∏ j : Fin d, (ζ j : ℂ) ^ (α j)) *
          ∑ q ∈ Finset.range m, L α ^ q / (q.factorial : ℂ)‖ ≤
        (|MvPowerSeries.coeff α F| * (∏ j : Fin d, ζ' j ^ (α j)) * S α ^ m) *
          (y ^ m * (‖t‖ + 1) ^ m) := fun α ↦ by
    rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
    have hprod_ζ : (∏ j : Fin d, ‖(ζ j : ℂ) ^ (α j)‖) = ∏ j : Fin d, ζ j ^ (α j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hζ_pos j).le]
    rw [hprod_ζ]
    have hLm : ‖L α‖ ^ m ≤ S α ^ m * (y ^ m * (‖t‖ + 1) ^ m) := by
      calc ‖L α‖ ^ m ≤ (S α * ‖w‖) ^ m := pow_le_pow_left₀ (norm_nonneg _) (hL_le α) m
        _ ≤ (S α * (y * (‖t‖ + 1))) ^ m := pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left hw_norm_bd
              (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) m
        _ = S α ^ m * (y ^ m * (‖t‖ + 1) ^ m) := by rw [mul_pow, mul_pow]
    calc |MvPowerSeries.coeff α F| * (∏ j : Fin d, ζ j ^ (α j)) *
            ‖Complex.exp (L α) - ∑ q ∈ Finset.range m, L α ^ q / (q.factorial : ℂ)‖
        ≤ |MvPowerSeries.coeff α F| * (∏ j : Fin d, ζ j ^ (α j)) *
            ((S α ^ m * (y ^ m * (‖t‖ + 1) ^ m)) * Real.exp ‖L α‖) :=
          mul_le_mul_of_nonneg_left ((Complex.norm_exp_sub_sum_le_norm_mul_exp (L α) m).trans
            (mul_le_mul_of_nonneg_right hLm (Real.exp_pos _).le))
            (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ_pos j).le _))
      _ = |MvPowerSeries.coeff α F| * ((∏ j : Fin d, ζ j ^ (α j)) * Real.exp ‖L α‖) *
            S α ^ m * (y ^ m * (‖t‖ + 1) ^ m) := by ring
      _ ≤ (|MvPowerSeries.coeff α F| * (∏ j : Fin d, ζ' j ^ (α j)) * S α ^ m) *
            (y ^ m * (‖t‖ + 1) ^ m) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hL_exp α) (abs_nonneg _)) (by positivity)) (by positivity)
  have hnorm_le := norm_tsum_le_tsum_norm (Summable.of_norm_bounded hmaj hterm_bd).norm
  exact hnorm_le.trans ((Summable.tsum_le_tsum hterm_bd
    (Summable.of_norm_bounded hmaj hterm_bd).norm hmaj).trans_eq
    (by rw [tsum_mul_right]; dsimp only [M_F, S]; ring))

private lemma scalar_powerSeries_trunc_approx {f : ℕ → ℝ} (F : PowerSeries ℝ)
    (hunit : PowerSeries.constantCoeff (PowerSeries.mk f) ≠ 0)
    (hinv : F = (PowerSeries.mk f)⁻¹) (r : ℕ) (hr : 1 ≤ r) :
    ∃ M ≥ 0, ∀ u : ℂ, ‖u‖ ≤ 1 →
      ‖(∑ m ∈ Finset.range r, (f m : ℂ) * u ^ m) *
          (∑ m ∈ Finset.range r, ((PowerSeries.coeff m F : ℝ) : ℂ) * u ^ m) - 1‖ ≤
        M * ‖u‖ ^ r := by
  let P : PowerSeries ℂ := PowerSeries.mk fun m ↦ if m < r then (f m : ℂ) else 0
  let Q : PowerSeries ℂ :=
    PowerSeries.mk fun m ↦ if m < r then ((PowerSeries.coeff m F : ℝ) : ℂ) else 0
  have hmul_id : PowerSeries.mk f * F = 1 := by
    rw [hinv]
    exact PowerSeries.mul_inv_cancel _ hunit
  have hlow : ∀ k < r, PowerSeries.coeff k (P * Q) = if k = 0 then (1 : ℂ) else 0 := fun k hk ↦ by
    rw [PowerSeries.coeff_mul]
    have hcoeff : ∑ p ∈ Finset.antidiagonal k, PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q =
        ∑ p ∈ Finset.antidiagonal k,
          ((PowerSeries.coeff p.1 (PowerSeries.mk f) * PowerSeries.coeff p.2 F : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
      simp [P, Q, show p.1 < r by omega, show p.2 < r by omega]
    rw [hcoeff, ← Complex.ofReal_sum, ← PowerSeries.coeff_mul, hmul_id, PowerSeries.coeff_one]
    split_ifs <;> simp
  have hpoly_eq : ∀ u : ℂ,
      (∑ m ∈ Finset.range r, (f m : ℂ) * u ^ m) *
          (∑ m ∈ Finset.range r, ((PowerSeries.coeff m F : ℝ) : ℂ) * u ^ m) - 1 =
        ∑ k ∈ Finset.Ico r (2 * r), PowerSeries.coeff k (P * Q) * u ^ k := fun u ↦ by
    have hprod : (∑ m ∈ Finset.range r, (f m : ℂ) * u ^ m) *
          (∑ m ∈ Finset.range r, ((PowerSeries.coeff m F : ℝ) : ℂ) * u ^ m) =
        ∑ k ∈ Finset.range (2 * r), PowerSeries.coeff k (P * Q) * u ^ k := by
      have h1 : (∑ m ∈ Finset.range r, (f m : ℂ) * u ^ m) *
            (∑ m ∈ Finset.range r, ((PowerSeries.coeff m F : ℝ) : ℂ) * u ^ m) =
          ∑ p ∈ Finset.range r ×ˢ Finset.range r,
            PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q * u ^ (p.1 + p.2) := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        simp only [P, Q, PowerSeries.coeff_mk, Finset.mem_range.mp h1, Finset.mem_range.mp h2,
          ↓reduceIte, pow_add]
        ring
      have h2 : (∑ k ∈ Finset.range (2 * r), PowerSeries.coeff k (P * Q) * u ^ k) =
          ∑ k ∈ Finset.range (2 * r), ∑ p ∈ Finset.antidiagonal k,
            PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q * u ^ (p.1 + p.2) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [PowerSeries.coeff_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp ↦ by rw [Finset.mem_antidiagonal.mp hp]
      rw [h1, h2, ← Finset.sum_sigma (Finset.range (2 * r)) Finset.antidiagonal
        (fun q ↦ PowerSeries.coeff q.2.1 P * PowerSeries.coeff q.2.2 Q * u ^ (q.2.1 + q.2.2))]
      refine Finset.sum_bij_ne_zero (fun p _ _ ↦ ⟨p.1 + p.2, p⟩) (fun p hp _ ↦ ?_)
        (fun _ _ _ _ _ _ h ↦ by simpa using congr_arg Sigma.snd h) (fun q hq hqne ↦ ?_)
        (fun _ _ _ ↦ rfl)
      · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [Finset.mem_range] at hp1 hp2
        exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
          Finset.mem_antidiagonal.mpr rfl⟩
      · rcases Finset.mem_sigma.mp hq with ⟨_, hp_anti⟩
        have hsum : q.2.1 + q.2.2 = q.1 := Finset.mem_antidiagonal.mp hp_anti
        have hp1 : q.2.1 < r := by
          by_contra hlt; apply hqne; simp [P, hlt]
        have hp2 : q.2.2 < r := by
          by_contra hlt; apply hqne; simp [Q, hlt]
        refine ⟨q.2, Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp1, Finset.mem_range.mpr hp2⟩,
          hqne, ?_⟩
        cases q; exact Sigma.ext hsum (heq_of_eq rfl)
    rw [hprod, ← Finset.sum_range_add_sum_Ico _ (show r ≤ 2 * r by omega)]
    have hfirst : (∑ k ∈ Finset.range r, PowerSeries.coeff k (P * Q) * u ^ k) = 1 := by
      have h0mem : 0 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 0]
      · rw [hlow 0 (by omega)]; simp
      · intro k hk hkne
        rw [hlow k (Finset.mem_range.mp hk)]; simp [hkne]
      · intro h; exact False.elim (h h0mem)
    rw [hfirst, add_sub_cancel_left]
  refine ⟨∑ k ∈ Finset.Ico r (2 * r), ‖PowerSeries.coeff k (P * Q)‖,
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun u hu ↦ ?_⟩
  rw [hpoly_eq u]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg u) hu (Finset.mem_Ico.mp hk).1) (norm_nonneg _)

/-- Order-$r$ Taylor approximation for $(1 - x e^u)^{-1}$ when $0 < x < 1$. -/
theorem subcritical_factor_approx {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (r : ℕ) (hr : 1 ≤ r) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ u : ℂ, ‖u‖ ≤ δ →
      1 - (x : ℂ) * Complex.exp u ≠ 0 ∧
      ‖(1 - (x : ℂ) * Complex.exp u)⁻¹ -
          ∑ m ∈ Finset.range r,
            ((PowerSeries.coeff m (subcriticalFactorSeries x) : ℝ) : ℂ) * u ^ m‖ ≤
        M * ‖u‖ ^ r := by
  let f : ℕ → ℝ := fun m ↦ if m = 0 then 1 - x else -(x / (m.factorial : ℝ))
  have hunit : PowerSeries.constantCoeff (PowerSeries.mk f) ≠ 0 := by
    rw [PowerSeries.constantCoeff_mk]; dsimp only [f]; simp; linarith
  obtain ⟨M₀, hM₀_nn, hM₀⟩ :=
    scalar_powerSeries_trunc_approx (subcriticalFactorSeries x) hunit
      (subcriticalFactorSeries_def x) r hr
  let Q : ℂ → ℂ := fun u ↦
    ∑ m ∈ Finset.range r, ((PowerSeries.coeff m (subcriticalFactorSeries x) : ℝ) : ℂ) * u ^ m
  let LQ : ℝ := ∑ m ∈ Finset.range r, |PowerSeries.coeff m (subcriticalFactorSeries x)|
  have hLQ_nn : 0 ≤ LQ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hQ_bd : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖Q u‖ ≤ LQ := fun u hu ↦
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun m _ ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg u) hu)
  let δ : ℝ := min 1 ((1 - x) / (2 * x * Real.exp 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (sub_pos.mpr hx1) (by positivity))
  refine ⟨δ, hδ_pos, (2 / (1 - x)) * (M₀ + x * Real.exp 1 * LQ), by positivity, fun u hu ↦ ?_⟩
  have hu1 : ‖u‖ ≤ 1 := hu.trans (min_le_left _ _)
  have hexp1 : ‖Complex.exp u - 1‖ ≤ ‖u‖ * Real.exp 1 := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp u 1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu1) (norm_nonneg u))
  have hden_ge : (1 - x) / 2 ≤ ‖1 - (x : ℂ) * Complex.exp u‖ := by
    have hsplit : 1 - (x : ℂ) * Complex.exp u =
        ((1 - x : ℝ) : ℂ) - (x : ℂ) * (Complex.exp u - 1) := by push_cast; ring
    have htri := norm_sub_norm_le ((1 - x : ℝ) : ℂ) ((x : ℂ) * (Complex.exp u - 1))
    rw [← hsplit, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hx1).le, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hx0.le] at htri
    have hsmall : x * ‖Complex.exp u - 1‖ ≤ (1 - x) / 2 := by
      have hu2 : ‖u‖ ≤ (1 - x) / (2 * x * Real.exp 1) := hu.trans (min_le_right _ _)
      have hpos : 0 < 2 * x * Real.exp 1 := by positivity
      calc x * ‖Complex.exp u - 1‖ ≤ x * (‖u‖ * Real.exp 1) :=
            mul_le_mul_of_nonneg_left hexp1 hx0.le
        _ ≤ x * (((1 - x) / (2 * x * Real.exp 1)) * Real.exp 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu2 (Real.exp_pos 1).le) hx0.le
        _ = (1 - x) / 2 := by field_simp [hx0.ne', (Real.exp_pos 1).ne']
    linarith
  have hden_ne : 1 - (x : ℂ) * Complex.exp u ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hden_ge; linarith
  refine ⟨hden_ne, ?_⟩
  have hP_diff : (1 - (x : ℂ) * Complex.exp u) - ∑ m ∈ Finset.range r, (f m : ℂ) * u ^ m =
      -(x : ℂ) * (Complex.exp u - ∑ m ∈ Finset.range r, u ^ m / (m.factorial : ℂ)) := by
    have hr_split : r = (r - 1) + 1 := by omega
    have hP_eq : (∑ m ∈ Finset.range r, (f m : ℂ) * u ^ m) =
        1 - (x : ℂ) * ∑ m ∈ Finset.range r, u ^ m / (m.factorial : ℂ) := by
      rw [hr_split, Finset.sum_range_succ', Finset.sum_range_succ']
      dsimp only [f]
      simp only [↓reduceIte, Nat.succ_ne_zero, pow_zero, mul_one, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_natCast,
        Nat.factorial_zero, Nat.cast_one, div_one]
      rw [mul_add, mul_one, Finset.mul_sum]
      have hsum' : (∑ k ∈ Finset.range (r - 1),
            -((x : ℂ) / ((k + 1).factorial : ℂ)) * u ^ (k + 1)) =
          -(∑ k ∈ Finset.range (r - 1), (x : ℂ) * (u ^ (k + 1) / ((k + 1).factorial : ℂ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum']; ring
    rw [hP_eq]; ring
  have hP_bd : ‖(1 - (x : ℂ) * Complex.exp u) - ∑ m ∈ Finset.range r, (f m : ℂ) * u ^ m‖ ≤
      x * Real.exp 1 * ‖u‖ ^ r := by
    rw [hP_diff, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    calc x * ‖Complex.exp u - ∑ m ∈ Finset.range r, u ^ m / (m.factorial : ℂ)‖
        ≤ x * (‖u‖ ^ r * Real.exp ‖u‖) :=
          mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_sum_le_norm_mul_exp u r) hx0.le
      _ ≤ x * (‖u‖ ^ r * Real.exp 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu1)
            (pow_nonneg (norm_nonneg u) r)) hx0.le
      _ = x * Real.exp 1 * ‖u‖ ^ r := by ring
  have hid : (1 - (x : ℂ) * Complex.exp u)⁻¹ - Q u =
      (1 - (x : ℂ) * Complex.exp u)⁻¹ *
        ((1 - (∑ m ∈ Finset.range r, (f m : ℂ) * u ^ m) * Q u) -
          ((1 - (x : ℂ) * Complex.exp u) - ∑ m ∈ Finset.range r, (f m : ℂ) * u ^ m) * Q u) := by
    field_simp [hden_ne]; ring
  rw [hid, norm_mul, norm_inv]
  have hinv_le : ‖1 - (x : ℂ) * Complex.exp u‖⁻¹ ≤ 2 / (1 - x) := by
    rw [inv_le_comm₀ (by linarith) (div_pos zero_lt_two (sub_pos.mpr hx1))]
    simpa [one_div_div] using hden_ge
  have hnum_le : ‖(1 - (∑ m ∈ Finset.range r, (f m : ℂ) * u ^ m) * Q u) -
        ((1 - (x : ℂ) * Complex.exp u) - ∑ m ∈ Finset.range r, (f m : ℂ) * u ^ m) * Q u‖ ≤
      (M₀ + x * Real.exp 1 * LQ) * ‖u‖ ^ r := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_sub_rev, norm_mul]
    have h1 := hM₀ u hu1
    have h2 : ‖(1 - (x : ℂ) * Complex.exp u) - ∑ m ∈ Finset.range r, (f m : ℂ) * u ^ m‖ *
        ‖Q u‖ ≤ x * Real.exp 1 * LQ * ‖u‖ ^ r := by
      calc _ ≤ (x * Real.exp 1 * ‖u‖ ^ r) * LQ :=
            mul_le_mul hP_bd (hQ_bd u hu1) (norm_nonneg _) (by positivity)
        _ = x * Real.exp 1 * LQ * ‖u‖ ^ r := by ring
    linarith
  calc ‖1 - (x : ℂ) * Complex.exp u‖⁻¹ * _
      ≤ (2 / (1 - x)) * ((M₀ + x * Real.exp 1 * LQ) * ‖u‖ ^ r) :=
        mul_le_mul hinv_le hnum_le (norm_nonneg _) (by positivity)
    _ = (2 / (1 - x)) * (M₀ + x * Real.exp 1 * LQ) * ‖u‖ ^ r := by ring

/-- Order-$r$ Taylor approximation for $u / (e^u - 1)$ near $u = 0$. -/
theorem critical_factor_approx (r : ℕ) (hr : 1 ≤ r) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ u : ℂ, u ≠ 0 → ‖u‖ ≤ δ →
      Complex.exp u - 1 ≠ 0 ∧
      ‖u / (Complex.exp u - 1) -
          ∑ m ∈ Finset.range r,
            ((PowerSeries.coeff m criticalFactorSeries : ℝ) : ℂ) * u ^ m‖ ≤
        M * ‖u‖ ^ r := by
  let f : ℕ → ℝ := fun m ↦ 1 / ((m + 1).factorial : ℝ)
  have hunit : PowerSeries.constantCoeff (PowerSeries.mk f) ≠ 0 := by
    rw [PowerSeries.constantCoeff_mk]; dsimp only [f]; norm_num
  obtain ⟨M₀, hM₀_nn, hM₀⟩ :=
    scalar_powerSeries_trunc_approx criticalFactorSeries hunit criticalFactorSeries_def r hr
  let Q : ℂ → ℂ := fun u ↦
    ∑ m ∈ Finset.range r, ((PowerSeries.coeff m criticalFactorSeries : ℝ) : ℂ) * u ^ m
  let LQ : ℝ := ∑ m ∈ Finset.range r, |PowerSeries.coeff m criticalFactorSeries|
  have hLQ_nn : 0 ≤ LQ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hQ_bd : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖Q u‖ ≤ LQ := fun u hu ↦
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun m _ ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg u) hu)
  let δ : ℝ := 1 / (2 * Real.exp 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]; rw [div_le_one (by positivity)]; linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨δ, hδ_pos, 2 * (M₀ + Real.exp 1 * LQ), by positivity, fun u hu0 hu ↦ ?_⟩
  have hu1 : ‖u‖ ≤ 1 := hu.trans hδ_le1
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hratio_diff : ∀ m : ℕ, (Complex.exp u - 1) / u -
        ∑ k ∈ Finset.range m, (f k : ℂ) * u ^ k =
      (Complex.exp u - ∑ k ∈ Finset.range (m + 1), u ^ k / (k.factorial : ℂ)) / u := fun m ↦ by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [sub_add_eq_sub_sub, sub_right_comm, sub_div (Complex.exp u - 1), sub_right_inj,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]; push_cast
    rw [pow_succ]; field_simp [hu0]
  have hratio_ge : (1 / 2 : ℝ) ≤ ‖(Complex.exp u - 1) / u‖ := by
    have h1 := hratio_diff 1
    simp only [Finset.range_one, Finset.sum_singleton, f, zero_add, Nat.factorial_one,
      Nat.cast_one, div_one, pow_zero, mul_one, Complex.ofReal_one] at h1
    have hrem : ‖(Complex.exp u - 1) / u - 1‖ ≤ 1 / 2 := by
      rw [h1, norm_div]
      calc ‖Complex.exp u - ∑ k ∈ Finset.range 2, u ^ k / (k.factorial : ℂ)‖ / ‖u‖
          ≤ (‖u‖ ^ 2 * Real.exp ‖u‖) / ‖u‖ :=
            div_le_div_of_nonneg_right (Complex.norm_exp_sub_sum_le_norm_mul_exp u 2) hu_pos.le
        _ = ‖u‖ * Real.exp ‖u‖ := by rw [sq, mul_assoc, mul_div_cancel_left₀ _ hu_pos.ne']
        _ ≤ δ * Real.exp 1 :=
            mul_le_mul hu (Real.exp_le_exp.mpr hu1) (Real.exp_pos _).le hδ_pos.le
        _ = 1 / 2 := by dsimp only [δ]; field_simp [(Real.exp_pos 1).ne']
    have htri := norm_sub_norm_le (1 : ℂ) (1 - (Complex.exp u - 1) / u)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at htri
    linarith
  have hratio_ne : (Complex.exp u - 1) / u ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hratio_ge; linarith
  have hexp_ne : Complex.exp u - 1 ≠ 0 := fun h0 ↦ hratio_ne (by simp [h0])
  refine ⟨hexp_ne, ?_⟩
  have hP_bd : ‖(Complex.exp u - 1) / u - ∑ m ∈ Finset.range r, (f m : ℂ) * u ^ m‖ ≤
      Real.exp 1 * ‖u‖ ^ r := by
    rw [hratio_diff r, norm_div]
    calc ‖Complex.exp u - ∑ k ∈ Finset.range (r + 1), u ^ k / (k.factorial : ℂ)‖ / ‖u‖
        ≤ (‖u‖ ^ (r + 1) * Real.exp ‖u‖) / ‖u‖ :=
          div_le_div_of_nonneg_right (Complex.norm_exp_sub_sum_le_norm_mul_exp u (r + 1)) hu_pos.le
      _ = ‖u‖ ^ r * Real.exp ‖u‖ := by
          rw [pow_succ, mul_assoc, mul_comm ‖u‖, ← mul_assoc, mul_div_cancel_right₀ _ hu_pos.ne']
      _ ≤ ‖u‖ ^ r * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu1) (pow_nonneg hu_pos.le r)
      _ = Real.exp 1 * ‖u‖ ^ r := mul_comm _ _
  have hid : u / (Complex.exp u - 1) - Q u =
      ((Complex.exp u - 1) / u)⁻¹ *
        ((1 - (∑ m ∈ Finset.range r, (f m : ℂ) * u ^ m) * Q u) -
          ((Complex.exp u - 1) / u - ∑ m ∈ Finset.range r, (f m : ℂ) * u ^ m) * Q u) := by
    rw [inv_div]; field_simp [hexp_ne, hu0]; ring
  rw [hid, norm_mul, norm_inv]
  have hinv_le : ‖(Complex.exp u - 1) / u‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) zero_lt_two]
    exact (by norm_num : (2 : ℝ)⁻¹ = 1 / 2).symm ▸ hratio_ge
  have hnum_le : ‖(1 - (∑ m ∈ Finset.range r, (f m : ℂ) * u ^ m) * Q u) -
        ((Complex.exp u - 1) / u - ∑ m ∈ Finset.range r, (f m : ℂ) * u ^ m) * Q u‖ ≤
      (M₀ + Real.exp 1 * LQ) * ‖u‖ ^ r := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_sub_rev, norm_mul]
    have h1 := hM₀ u hu1
    have h2 : ‖(Complex.exp u - 1) / u - ∑ m ∈ Finset.range r, (f m : ℂ) * u ^ m‖ * ‖Q u‖ ≤
        Real.exp 1 * LQ * ‖u‖ ^ r := by
      calc _ ≤ (Real.exp 1 * ‖u‖ ^ r) * LQ :=
            mul_le_mul hP_bd (hQ_bd u hu1) (norm_nonneg _) (by positivity)
        _ = Real.exp 1 * LQ * ‖u‖ ^ r := by ring
    linarith
  calc ‖(Complex.exp u - 1) / u‖⁻¹ * _
      ≤ 2 * ((M₀ + Real.exp 1 * LQ) * ‖u‖ ^ r) :=
        mul_le_mul hinv_le hnum_le (norm_nonneg _) zero_le_two
    _ = 2 * (M₀ + Real.exp 1 * LQ) * ‖u‖ ^ r := by ring

/-- Degree bound for coefficients of `remS1`. -/
theorem degLe_remS1 {d : ℕ} (A : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) :
    ∀ k, DegLe (1 * k) (PowerSeries.coeff k (remS1 A τ)) := fun k ↦ by
  rw [one_mul, remS1, PowerSeries.coeff_mk]
  exact expMomentPoly_mem_support_deg_le A (Real.expVec τ) k

/-- Degree bound for coefficients of `remS2`. -/
theorem degLe_remS2 {d : ℕ} (τ : Fin d → ℝ) :
    ∀ k, DegLe (1 * k) (PowerSeries.coeff k (remS2 τ)) :=
  degLe_series_prod _ _ fun j _ k ↦ by
    rw [one_mul, PowerSeries.coeff_mk]
    exact degLe_C_mul _ (by simpa using degLe_pow (degLe_X j) k)

/-- Degree bound for coefficients of `remS3`. -/
theorem degLe_remS3 {d : ℕ} (τ : Fin d → ℝ) :
    ∀ k, DegLe (1 * k) (PowerSeries.coeff k (remS3 τ)) :=
  degLe_series_prod _ _ fun j _ k ↦ by
    rw [one_mul, PowerSeries.coeff_mk]
    exact degLe_C_mul _ (by simpa using degLe_pow (degLe_X j) k)

/-- Degree bound for coefficients of `remS4`. -/
theorem degLe_remS4 {d : ℕ} (dvec : Fin d → ℝ) :
    ∀ k, DegLe (1 * k) (PowerSeries.coeff k (remS4 dvec)) := fun k ↦ by
  rw [one_mul, remS4, PowerSeries.coeff_mk]
  refine degLe_C_mul _ ?_
  have hlin : DegLe 1 (- ∑ j : Fin d, MvPolynomial.C (dvec j) * MvPolynomial.X j) :=
    degLe_neg (degLe_sum _ _ fun j _ ↦ degLe_C_mul _ (degLe_X j))
  simpa using degLe_pow hlin k

/-- Degree bound for coefficients of `remUB`. -/
theorem degLe_remUB {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) :
    ∀ k, DegLe (1 * k) (PowerSeries.coeff k (remUB B τ)) := fun k ↦ by
  rw [one_mul, remUB, PowerSeries.coeff_mk]
  split_ifs
  · exact degLe_zero _
  · exact degLe_C_mul _ (expMomentPoly_mem_support_deg_le B (Real.expVec τ) k)

/-- Degree bound for `remLogTerm`. -/
theorem degLe_remLogTerm {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) (m : ℕ) :
    DegLe m (remLogTerm B τ m) :=
  degLe_sum _ _ fun a _ ↦
    degLe_C_mul _ (by simpa using degLe_series_pow (degLe_remUB B τ) a m)

/-- Degree bound for coefficients of `remETail`. -/
theorem degLe_remETail {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) :
    ∀ m, DegLe (3 * m) (PowerSeries.coeff m (remETail B τ)) := fun m ↦ by
  rw [remETail, PowerSeries.coeff_mk]
  split_ifs with hm
  · exact degLe_zero _
  · exact degLe_mono (by omega) (degLe_remLogTerm B τ (m + 2))

/-- Degree bound for coefficients of `remS5`. -/
theorem degLe_remS5 {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) :
    ∀ m, DegLe (3 * m) (PowerSeries.coeff m (remS5 B τ)) := fun m ↦ by
  rw [remS5, PowerSeries.coeff_mk]
  exact degLe_sum _ _ fun s _ ↦ degLe_C_mul _ (degLe_series_pow (degLe_remETail B τ) s m)

end Papers.arxiv_2505_06028

end
