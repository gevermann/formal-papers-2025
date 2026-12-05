module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Yang, Qipeng Zhang, "Limit cycles
   appearing from the perturbation of a cubic isochronous center", arXiv:2503.09014,
   https://arxiv.org/abs/2503.09014. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09014.Defs
public import Papers.arxiv_2503_09014.TrigReduction
public import Papers.arxiv_2503_09014.ZeroBound
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Interval.Set.Infinite

/-!
# Algebraic Structure and Zero Bound of the Abelian Integral for $S_2^*$

Section 2 algebraic reductions, counterexamples, sharp repairs, and multiplicity zero-count
bound for the Abelian integral `abelianIntegral` of Jihua Yang and Qipeng Zhang, *Limit cycles
appearing from the perturbation of a cubic isochronous center* (`arXiv:2503.09014`).

## Main declarations

1. **Polar decomposition `(2.1)` and repaired Green identities `(2.3)`–`(2.4)`**:
   `evalTwo_eq_sum`, `integratingFactorMu_s2StarOrbit`, `abelianIntegral_eq_2_1`, `cDeltaRepaired`,
   `cDeltaRepaired_independent_of_delta`, `abelianIntegral_eq_2_3_repaired`,
   `i1Fun_eq_2_4_repaired`, and `disprove_eq_2_3_cDelta`.
2. **Reductions `(2.5)`–`(2.6)` and `N = 2` decomposition**: `iijIntegral_eq_zero_of_odd`,
   `iijIntegral_eq_2_5_ne_four`, `iijIntegral_eq_2_5_four`, `jNIntegral`,
   `jNIntegral_one_eq_2_6`, and `jNIntegral_two_decomp`.
3. **Derivatives of `A_k(h)` (`(2.10)`)**: `contDiffOn_akIntegral`, `hasDerivAt_akIntegral`,
   `hasDerivAt_akIntegral_zero`, `hasDerivAt_akIntegral_one`, `hasDerivAt_akIntegral_two`,
   `disprove_eq_2_10_ak1`, and `disprove_eq_2_10_ak2`.
4. **Equation `(2.12)` and `dI₁/dh` representation (`main.tex:193–198`)**: `jNIntegral_eq_2_12`,
   `disprove_deriv_i1Fun_at_n_one`, and `deriv_i1Fun_repaired`.
5. **Smoothness, zero-count bound, and witness**: `contDiffOn_abelianIntegral`,
   `abelianIntegral_vanishing_order_sum_le`, `abelianIntegral_zero_count_le`, and
   `abelianIntegral_zero_X_one`.

## Source correspondence

- `main.tex:93–95` (Eq `(2.1)`), `main.tex:101–121` (Eqs `(2.3)`–`(2.4)`),
  `main.tex:138–155` (Eqs `(2.5)`–`(2.6)` and unnumbered `N = 2` decomposition),
  `main.tex:172–174` (Eq `(2.10)`), `main.tex:186–190` (Eq `(2.12)`), and
  `main.tex:193–199` (unnumbered `dI₁/dh` display and Rolle zero-count bound).

## Formalization Notes

1. `main.tex:103, 110–111` (inner boundary sign in Eq `(2.3)` and `C_δ`): refuted by
   `disprove_eq_2_3_cDelta` and repaired via `cDeltaRepaired` in `abelianIntegral_eq_2_3_repaired`.
2. `main.tex:173` (`dA_1/dh` and `dA_2/dh` in Eq `(2.10)`): refuted by `disprove_eq_2_10_ak1` and
   `disprove_eq_2_10_ak2`, and repaired in `hasDerivAt_akIntegral_one` and
   `hasDerivAt_akIntegral_two`.
3. `main.tex:193–198` (unnumbered `dI₁/dh` display at `M = [(n + 1)/2] = 1`): refuted at `n = 1`
   by `disprove_deriv_i1Fun_at_n_one`, proved for all `M ≥ 2` in `deriv_i1Fun_repaired`, and
   handled directly for `M = 1` in `abelianIntegral_vanishing_order_sum_le`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2503_09014

open PaperLib

private lemma one_sub_mul_sin_pos {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) :
    0 < 1 - h * Real.sin θ := by
  have : h * Real.sin θ ≤ |h| := (le_abs_self _).trans <|
    (abs_mul h _).symm ▸ mul_le_of_le_one_right (abs_nonneg h) (Real.abs_sin_le_one θ)
  linarith [abs_lt.mpr hh]

private lemma continuous_s2StarRadius {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    Continuous (s2StarRadius h) := by
  rw [show s2StarRadius h = _ from funext (s2StarRadius_apply h)]
  exact (continuous_const.div (by fun_prop) fun θ ↦ (one_sub_mul_sin_two_pos hh θ).ne').sqrt

private lemma continuous_s2StarOrbit {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    Continuous (s2StarOrbit h) :=
  (((continuous_s2StarRadius hh).mul Real.continuous_cos).prodMk
    ((continuous_s2StarRadius hh).mul Real.continuous_sin)).congr
    fun _ ↦ by simp [s2StarOrbit_apply, Dynamics.polarCoord_def]

private lemma ii_r_trig {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (k : ℤ) (a b : ℕ) :
    IntervalIntegrable (fun θ ↦ s2StarRadius h θ ^ k * Real.cos θ ^ a * Real.sin θ ^ b)
      volume 0 (2 * Real.pi) :=
  (((continuous_s2StarRadius hh).zpow₀ _ fun θ ↦ Or.inl (s2StarRadius_pos hh θ).ne').mul
    (Real.continuous_cos.pow a) |>.mul (Real.continuous_sin.pow b)).intervalIntegrable _ _

private lemma hasDerivAt_s2StarOrbit_fst {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    HasDerivAt (fun φ ↦ (s2StarOrbit h φ).1) (s2StarRadius h θ ^ 3 * Real.cos (2 * θ) *
      Real.cos θ - s2StarRadius h θ * Real.sin θ) θ := by
  simp only [s2StarOrbit_apply, Dynamics.polarCoord_def]
  exact ((hasDerivAt_s2StarRadius hh θ).mul (Real.hasDerivAt_cos θ)).congr_deriv (by ring)

private lemma hasDerivAt_s2StarOrbit_snd {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    HasDerivAt (fun φ ↦ (s2StarOrbit h φ).2) (s2StarRadius h θ ^ 3 * Real.cos (2 * θ) *
      Real.sin θ + s2StarRadius h θ * Real.cos θ) θ := by
  simp only [s2StarOrbit_apply, Dynamics.polarCoord_def]
  exact ((hasDerivAt_s2StarRadius hh θ).mul (Real.hasDerivAt_sin θ)).congr_deriv (by ring)

/-! ### 1. Polynomial Expansion and Eq `(2.1)` (`main.tex:92–95`) -/

/-- Expansion of `evalTwo f p` as a sum over monomials of total degree at most `n`. -/
theorem evalTwo_eq_sum {n : ℕ} {f : MvPolynomial (Fin 2) ℝ} (hf : f.totalDegree ≤ n)
    (p : ℝ × ℝ) :
    evalTwo f p = ∑ k ∈ Finset.range (n + 1), ∑ q ∈ Finset.antidiagonal k,
      coeffTwo f q.1 q.2 * p.1 ^ q.1 * p.2 ^ q.2 := by
  rw [evalTwo_apply, MvPolynomial.eval_eq']
  let e : ℕ × ℕ → (Fin 2 →₀ ℕ) := fun q ↦ Finsupp.single 0 q.1 + Finsupp.single 1 q.2
  have he : Function.Injective e := fun _ _ hq ↦
    Prod.ext (by simpa [e] using congrArg (· 0) hq) (by simpa [e] using congrArg (· 1) hq)
  have hsub : f.support ⊆ ((Finset.range (n + 1)).biUnion antidiagonal).image e := fun d hd ↦
    Finset.mem_image.mpr ⟨(d 0, d 1), mem_biUnion.mpr ⟨d 0 + d 1, Finset.mem_range.mpr <|
      Nat.lt_succ_of_le <| (show d 0 + d 1 ≤ f.totalDegree by
        have h1 := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ m ↦ m) hd
        rwa [Finsupp.sum_fintype d _ fun _ ↦ rfl, Fin.sum_univ_two] at h1).trans hf,
      mem_antidiagonal.mpr rfl⟩, by ext i; fin_cases i <;> simp [e]⟩
  rw [sum_subset hsub fun d _ hd ↦ by rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul],
    sum_image (fun _ _ _ _ h ↦ he h), sum_biUnion fun _ _ _ _ hij ↦ disjoint_left.mpr
      fun q hi hj ↦ hij <| (mem_antidiagonal.mp hi).symm.trans (mem_antidiagonal.mp hj)]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun q _ ↦ by
    rw [coeffTwo_def, Fin.prod_univ_two]; simp [e, mul_assoc]

/-- Integrating factor along `s2StarOrbit h`:
`μ(s2StarOrbit h θ) = 2 h^2 / (x(θ)^2 + y(θ)^2)^2`. -/
theorem integratingFactorMu_s2StarOrbit {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    integratingFactorMu (s2StarOrbit h θ) =
      2 * h ^ 2 / ((s2StarOrbit h θ).1 ^ 2 + (s2StarOrbit h θ).2 ^ 2) ^ 2 := by
  have hmem := (mem_s2StarPuncturedAnnulus_iff_firstIntegralH.mp
    (s2StarOrbit_mem_puncturedAnnulus hh θ)).1
  have hH := firstIntegralH_s2StarOrbit hh θ; rw [firstIntegralH_apply, div_eq_iff hmem.ne'] at hH
  rw [integratingFactorMu_apply, show 1 + 2 * (s2StarOrbit h θ).1 * (s2StarOrbit h θ).2 =
      ((s2StarOrbit h θ).1 ^ 2 + (s2StarOrbit h θ).2 ^ 2) / h from
    (eq_div_iff hh.1.ne').mpr (by linarith [hH]), div_pow, div_div_eq_mul_div]

private lemma integratingFactorMu_s2StarOrbit_eq {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    integratingFactorMu (s2StarOrbit h θ) = 2 * (1 - h * Real.sin (2 * θ)) ^ 2 := by
  rw [integratingFactorMu_s2StarOrbit hh θ, s2StarOrbit_apply,
    Dynamics.fst_sq_add_snd_sq_polarCoord, sq_s2StarRadius hh θ]
  field_simp [hh.1.ne', (one_sub_mul_sin_two_pos hh θ).ne']

private lemma abelianIntegral_eq_2_1_side {n : ℕ} {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.totalDegree ≤ n) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {w : ℝ → ℝ} (hw : Continuous w) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
        integratingFactorMu (s2StarOrbit h θ) * evalTwo f (s2StarOrbit h θ) * w θ =
      2 * h ^ 2 * ∑ k ∈ Finset.range (n + 1), ∑ p ∈ antidiagonal k, coeffTwo f p.1 p.2 *
        ∫ θ in (0 : ℝ)..2 * Real.pi, ((s2StarOrbit h θ).1 ^ p.1 * (s2StarOrbit h θ).2 ^ p.2 /
          ((s2StarOrbit h θ).1 ^ 2 + (s2StarOrbit h θ).2 ^ 2) ^ 2) * w θ := by
  let T i j θ := ((s2StarOrbit h θ).1 ^ i * (s2StarOrbit h θ).2 ^ j /
    ((s2StarOrbit h θ).1 ^ 2 + (s2StarOrbit h θ).2 ^ 2) ^ 2) * w θ
  have horb := continuous_s2StarOrbit hh
  have hne θ : ((s2StarOrbit h θ).1 ^ 2 + (s2StarOrbit h θ).2 ^ 2) ^ 2 ≠ 0 := by
    rw [s2StarOrbit_apply, Dynamics.fst_sq_add_snd_sq_polarCoord]
    exact pow_ne_zero _ (pow_ne_zero _ (s2StarRadius_pos hh θ).ne')
  have hcont i j : Continuous (fun θ ↦ coeffTwo f i j * T i j θ) := by
    dsimp [T]; fun_prop (disch := exact hne)
  rw [intervalIntegral.integral_congr (g := fun θ ↦ (2 * h ^ 2) * ∑ k ∈ Finset.range (n + 1),
      ∑ p ∈ antidiagonal k, coeffTwo f p.1 p.2 * T p.1 p.2 θ) fun θ _ ↦ by
      dsimp only; rw [integratingFactorMu_s2StarOrbit hh θ, evalTwo_eq_sum hf]
      simp_rw [mul_sum, sum_mul]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun _ _ ↦
      (continuous_finsetSum _ fun p _ ↦ hcont p.1 p.2).intervalIntegrable _ _]
  exact congrArg _ <| sum_congr rfl fun _ _ ↦ by
    rw [intervalIntegral.integral_finsetSum fun p _ ↦ (hcont p.1 p.2).intervalIntegrable _ _,
      sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _]

/-- Equation `(2.1)` (`main.tex:94`): polar decomposition of `abelianIntegral` into monomial line
integrals with kernel `(x^2 + y^2)^(-2)`. -/
theorem abelianIntegral_eq_2_1 {n : ℕ} {f g : MvPolynomial (Fin 2) ℝ}
    (hf : f.totalDegree ≤ n) (hg : g.totalDegree ≤ n) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    abelianIntegral f g h =
      2 * h ^ 2 *
        ((∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal k,
            coeffTwo g p.1 p.2 * ∫ θ in (0 : ℝ)..2 * Real.pi,
              ((s2StarOrbit h θ).1 ^ p.1 * (s2StarOrbit h θ).2 ^ p.2 /
                ((s2StarOrbit h θ).1 ^ 2 + (s2StarOrbit h θ).2 ^ 2) ^ 2) *
                deriv (fun φ ↦ (s2StarOrbit h φ).1) θ) -
          ∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal k,
            coeffTwo f p.1 p.2 * ∫ θ in (0 : ℝ)..2 * Real.pi,
              ((s2StarOrbit h θ).1 ^ p.1 * (s2StarOrbit h θ).2 ^ p.2 /
                ((s2StarOrbit h θ).1 ^ 2 + (s2StarOrbit h θ).2 ^ 2) ^ 2) *
                deriv (fun φ ↦ (s2StarOrbit h φ).2) θ) := by
  have hr := continuous_s2StarRadius hh; have horb := continuous_s2StarOrbit hh
  have hdx : Continuous fun θ ↦ deriv (fun φ ↦ (s2StarOrbit h φ).1) θ := by
    simp_rw [fun θ ↦ (hasDerivAt_s2StarOrbit_fst hh θ).deriv]; fun_prop
  have hdy : Continuous fun θ ↦ deriv (fun φ ↦ (s2StarOrbit h φ).2) θ := by
    simp_rw [fun θ ↦ (hasDerivAt_s2StarOrbit_snd hh θ).deriv]; fun_prop
  have hint p {w : ℝ → ℝ} (hw : Continuous w) : IntervalIntegrable (fun θ ↦ integratingFactorMu
      (s2StarOrbit h θ) * evalTwo p (s2StarOrbit h θ) * w θ) volume 0 (2 * Real.pi) :=
    (((by simp_rw [integratingFactorMu_s2StarOrbit_eq hh]; fun_prop : Continuous _).mul
      (by simp_rw [evalTwo_eq_sum le_rfl]; fun_prop)).mul hw).intervalIntegrable _ _
  rw [abelianIntegral_def]; simp_rw [mul_sub, ← mul_assoc]
  rw [intervalIntegral.integral_sub (hint g hdx) (hint f hdy),
    abelianIntegral_eq_2_1_side hg hh hdx, abelianIntegral_eq_2_1_side hf hh hdy]

/-! ### 2. Repaired Green Identity `(2.3)`–`(2.4)` and Erratum Disproof (`main.tex:100–121`) -/

/-- Repaired boundary constant `C_δ` from `(2.3)` (correcting the opposite signs on the two
`∮_{r = δ}` terms in `main.tex:110–111`). -/
def cDeltaRepaired (n : ℕ) (f g : MvPolynomial (Fin 2) ℝ) (δ : ℝ) : ℝ :=
  -2 * (∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal k, coeffTwo g p.1 p.2 *
      ∫ θ in (0 : ℝ)..2 * Real.pi, δ ^ ((p.1 : ℤ) + p.2 - 3) * Real.cos θ ^ p.1 *
        Real.sin θ ^ p.2 * (-Real.sin θ)) +
    2 * (∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal k, coeffTwo f p.1 p.2 *
      ∫ θ in (0 : ℝ)..2 * Real.pi, δ ^ ((p.1 : ℤ) + p.2 - 3) * Real.cos θ ^ p.1 *
        Real.sin θ ^ p.2 * Real.cos θ) +
    (∑ k ∈ Finset.Icc 1 (n + 1), ∑ p ∈ Finset.antidiagonal k, if p.1 + p.2 = 4 then
      greenCoeff f g p.1 p.2 * ∫ θ in (0 : ℝ)..2 * Real.pi, Real.log δ * Real.cos θ ^ p.1 *
        Real.sin θ ^ p.2
    else greenCoeff f g p.1 p.2 * ∫ θ in (0 : ℝ)..2 * Real.pi,
      (δ ^ ((p.1 : ℤ) + p.2 - 4) / ((p.1 : ℝ) + p.2 - 4)) * Real.cos θ ^ p.1 * Real.sin θ ^ p.2)

/-- Defining equality for `cDeltaRepaired`. -/
theorem cDeltaRepaired_def (n : ℕ) (f g : MvPolynomial (Fin 2) ℝ) (δ : ℝ) :
    cDeltaRepaired n f g δ =
      -2 * (∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal k, coeffTwo g p.1 p.2 *
          ∫ θ in (0 : ℝ)..2 * Real.pi, δ ^ ((p.1 : ℤ) + p.2 - 3) * Real.cos θ ^ p.1 *
            Real.sin θ ^ p.2 * (-Real.sin θ)) +
        2 * (∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal k, coeffTwo f p.1 p.2 *
          ∫ θ in (0 : ℝ)..2 * Real.pi, δ ^ ((p.1 : ℤ) + p.2 - 3) * Real.cos θ ^ p.1 *
            Real.sin θ ^ p.2 * Real.cos θ) +
        (∑ k ∈ Finset.Icc 1 (n + 1), ∑ p ∈ Finset.antidiagonal k, if p.1 + p.2 = 4 then
          greenCoeff f g p.1 p.2 * ∫ θ in (0 : ℝ)..2 * Real.pi, Real.log δ * Real.cos θ ^ p.1 *
            Real.sin θ ^ p.2
        else greenCoeff f g p.1 p.2 * ∫ θ in (0 : ℝ)..2 * Real.pi, (δ ^ ((p.1 : ℤ) + p.2 - 4) /
          ((p.1 : ℝ) + p.2 - 4)) * Real.cos θ ^ p.1 * Real.sin θ ^ p.2) := by rfl

private lemma hasDerivAt_cos_pow_mul_sin_pow (p q : ℕ) (θ : ℝ) :
    HasDerivAt (fun φ ↦ Real.cos φ ^ p * Real.sin φ ^ q)
      ((q : ℝ) * Real.cos θ ^ (p + 1) * Real.sin θ ^ (q - 1) -
        (p : ℝ) * Real.cos θ ^ (p - 1) * Real.sin θ ^ (q + 1)) θ := by
  refine (((Real.hasDerivAt_cos θ).fun_pow p).mul ((Real.hasDerivAt_sin θ).fun_pow q)).congr_deriv
    ?_
  rcases p with _ | p <;> rcases q with _ | q <;> simp [pow_succ] <;> ring

private lemma trig_ibp_cancel (p q : ℕ) :
    (q : ℝ) * ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos θ ^ (p + 1) * Real.sin θ ^ (q - 1) =
      (p : ℝ) * ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos θ ^ (p - 1) * Real.sin θ ^ (q + 1) := by
  have ii (c : ℝ) a b : IntervalIntegrable (fun θ ↦ c * Real.cos θ ^ a * Real.sin θ ^ b)
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hasDerivAt_cos_pow_mul_sin_pow p q θ) ((ii _ _ _).sub (ii _ _ _))
  rw [intervalIntegral.integral_sub (ii _ _ _) (ii _ _ _)] at h
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul] at h; simp at h; linarith

private def dScale (δ : ℝ) (m : ℕ) : ℝ :=
  if m = 3 then Real.log δ else δ ^ ((m : ℤ) - 3) / ((m : ℝ) - 3)

private def trigInt (i j : ℕ) : ℝ := ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos θ ^ i * Real.sin θ ^ j

private def phiU (h : ℝ) (m : ℕ) : ℝ → ℝ :=
  if m = 3 then fun θ ↦ Real.log (s2StarRadius h θ)
  else fun θ ↦ s2StarRadius h θ ^ ((m : ℤ) - 3) / ((m : ℝ) - 3)

private lemma iijIntegral_eq_phiU (h : ℝ) {m i j : ℕ} (hij : i + j = m + 1) :
    iijIntegral h i j =
      ∫ θ in (0 : ℝ)..2 * Real.pi, phiU h m θ * Real.cos θ ^ i * Real.sin θ ^ j := by
  by_cases hm : m = 3
  · simp only [iijIntegral_def, phiU, hm, show i + j = 4 by omega, ↓reduceIte]
  simp only [iijIntegral_def, phiU, hm, show i + j ≠ 4 by omega, ↓reduceIte,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    have hc : (i : ℤ) + j - 4 = (m : ℤ) - 3 := by omega
    rw [hc, show (i : ℝ) + j - 4 = (m : ℝ) - 3 by exact_mod_cast hc]; ring

private lemma hasDerivAt_phiU {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (m : ℕ) (θ : ℝ) :
    HasDerivAt (phiU h m)
      (s2StarRadius h θ ^ ((m : ℤ) - 4) * (s2StarRadius h θ ^ 3 * Real.cos (2 * θ))) θ := by
  have hr_ne := (s2StarRadius_pos hh θ).ne'
  by_cases hm : m = 3 <;> simp only [phiU, hm, ↓reduceIte]
  · exact ((hasDerivAt_s2StarRadius hh θ).log hr_ne).congr_deriv <| by
      rw [show ((3 : ℕ) : ℤ) - 4 = -1 by norm_num, zpow_neg_one, div_eq_inv_mul]
  · refine (((hasDerivAt_zpow ((m : ℤ) - 3) _ (Or.inl hr_ne)).comp θ
      (hasDerivAt_s2StarRadius hh θ)).div_const ((m : ℝ) - 3)).congr_deriv ?_
    rw [show ((m : ℤ) - 3) - 1 = (m : ℤ) - 4 by omega]; push_cast
    field_simp [show (m : ℝ) - 3 ≠ 0 from fun h0 ↦ hm (by exact_mod_cast sub_eq_zero.mp h0)]

private lemma ii_r_cos2_trig {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (k : ℤ) (a b : ℕ) :
    IntervalIntegrable (fun θ ↦ s2StarRadius h θ ^ k *
        (s2StarRadius h θ ^ 3 * Real.cos (2 * θ)) * Real.cos θ ^ a * Real.sin θ ^ b)
      volume 0 (2 * Real.pi) :=
  let hr := continuous_s2StarRadius hh
  ((((hr.zpow₀ _ fun θ ↦ Or.inl (s2StarRadius_pos hh θ).ne').mul ((hr.pow 3).mul
    (by fun_prop))).mul (Real.continuous_cos.pow a)).mul
    (Real.continuous_sin.pow b)).intervalIntegrable _ _

private lemma integral_radius_ibp_eval {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {m p q : ℕ}
    (hpq : p + q = m + 1) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, s2StarRadius h θ ^ ((m : ℤ) - 4) *
        (s2StarRadius h θ ^ 3 * Real.cos (2 * θ)) * Real.cos θ ^ p * Real.sin θ ^ q =
      (p : ℝ) * iijIntegral h (p - 1) (q + 1) - (q : ℝ) * iijIntegral h (p + 1) (q - 1) := by
  have hr := continuous_s2StarRadius hh
  have hphiU : Continuous (phiU h m) := by
    by_cases hm : m = 3 <;> simp only [phiU, hm, ↓reduceIte]
    exacts [hr.log fun θ ↦ (s2StarRadius_pos hh θ).ne',
      (hr.zpow₀ _ fun θ ↦ Or.inl (s2StarRadius_pos hh θ).ne').div_const _]
  have hc (c : ℝ) a b : IntervalIntegrable (fun θ ↦ phiU h m θ *
      (c * Real.cos θ ^ a * Real.sin θ ^ b)) volume 0 (2 * Real.pi) :=
    (hphiU.mul (by fun_prop)).intervalIntegrable _ _
  have h1 := ii_r_cos2_trig hh ((m : ℤ) - 4) p q
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ ((hasDerivAt_phiU hh m
    θ).mul (hasDerivAt_cos_pow_mul_sin_pow p q θ)).congr_deriv (by ring))
    (h1.add ((hc q (p + 1) (q - 1)).sub (hc p (p - 1) (q + 1))))
  have hev a b (c : ℝ) (hc0 : c = 0 ∨ a + b = m + 1) : ∫ θ in (0 : ℝ)..2 * Real.pi,
      phiU h m θ * (c * Real.cos θ ^ a * Real.sin θ ^ b) = c * iijIntegral h a b := by
    rcases hc0 with rfl | hab; · simp
    rw [iijIntegral_eq_phiU h hab, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hrp : phiU h m (2 * Real.pi) = phiU h m 0 := by dsimp only [phiU]; split_ifs <;>
    simp only [show s2StarRadius h (2 * Real.pi) = s2StarRadius h 0 by
      simpa using s2StarRadius_periodic h 0]
  simp only [Pi.mul_apply, hrp, Real.cos_two_pi, Real.cos_zero, Real.sin_two_pi, Real.sin_zero,
    sub_self, intervalIntegral.integral_add h1 ((hc _ _ _).sub (hc _ _ _)),
    intervalIntegral.integral_sub (hc _ _ _) (hc _ _ _),
    hev (p + 1) (q - 1) q (by rcases q with _ | _ <;> [exact Or.inl Nat.cast_zero; omega]),
    hev (p - 1) (q + 1) p (by rcases p with _ | _ <;> [exact Or.inl Nat.cast_zero; omega])]
    at hftc; linarith

private lemma integral_r_pow_sub_three (h : ℝ) {m p q : ℕ} (hpq : p + q = m + 1) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, s2StarRadius h θ ^ ((m : ℤ) - 3) *
        Real.cos θ ^ p * Real.sin θ ^ q =
      if m = 3 then trigInt p q else ((m : ℝ) - 3) * iijIntegral h p q := by
  split_ifs with hm; · subst hm; simp [trigInt]
  rw [iijIntegral_eq_phiU h hpq, ← intervalIntegral.integral_const_mul]
  have hne : (m : ℝ) - 3 ≠ 0 := fun h0 ↦ hm (by exact_mod_cast sub_eq_zero.mp h0)
  exact intervalIntegral.integral_congr fun θ _ ↦ by simp only [phiU, hm, ↓reduceIte]; field_simp

private lemma sum_antidiag_swap (k : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ p ∈ antidiagonal k, F p.1 p.2 = ∑ p ∈ antidiagonal k, F p.2 p.1 :=
  sum_nbij' Prod.swap Prod.swap (fun _ hp ↦ by simp_all [add_comm])
    (fun _ hp ↦ by simp_all [add_comm]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma sum_antidiag_drop2 (m : ℕ) (C Φ : ℕ → ℕ → ℝ) :
    ∑ p ∈ antidiagonal (m + 1),
        (if 2 ≤ p.1 then -2 * ((p.2 : ℝ) + 1) * C (p.1 - 2) (p.2 + 1) * Φ p.1 p.2 else 0) =
      ∑ q ∈ antidiagonal m, -2 * (q.2 : ℝ) * C q.1 q.2 * Φ (q.1 + 2) (q.2 - 1) := by
  let G (q : ℕ × ℕ) := -2 * (q.2 : ℝ) * C q.1 q.2 * Φ (q.1 + 2) (q.2 - 1)
  rw [← sum_filter (p := fun p : ℕ × ℕ ↦ 2 ≤ p.1), show ∑ q ∈ antidiagonal m, G q =
      ∑ q ∈ (antidiagonal m).filter (fun q : ℕ × ℕ ↦ 1 ≤ q.2), G q from by
    rw [sum_filter]; exact sum_congr rfl fun q _ ↦ by rcases q with ⟨_, _ | _⟩ <;> simp [G]]
  refine sum_nbij' (fun p ↦ (p.1 - 2, p.2 + 1)) (fun q ↦ (q.1 + 2, q.2 - 1))
    (fun _ h ↦ by simp only [mem_filter, mem_antidiagonal] at h ⊢; omega)
    (fun _ h ↦ by simp only [mem_filter, mem_antidiagonal] at h ⊢; exact ⟨by omega, by omega⟩)
    (fun _ h ↦ by simp only [mem_filter] at h; ext <;> simp; omega)
    (fun _ h ↦ by simp only [mem_filter] at h; ext <;> simp; omega) fun p h ↦ by
      simp only [mem_filter] at h; dsimp [G]; rw [Nat.sub_add_cancel h.2]; push_cast; ring

private lemma sum_antidiag_drop1 (m : ℕ) (C Φ : ℕ → ℕ → ℝ) :
    ∑ p ∈ antidiagonal (m + 1),
        (if 1 ≤ p.2 then 2 * (5 - (p.2 : ℝ)) * C p.1 (p.2 - 1) * Φ p.1 p.2 else 0) =
      ∑ q ∈ antidiagonal m, C q.1 q.2 * (2 * (4 - (q.2 : ℝ)) * Φ q.1 (q.2 + 1)) := by
  rw [← sum_filter (p := fun p : ℕ × ℕ ↦ 1 ≤ p.2)]
  refine sum_nbij' (fun p ↦ (p.1, p.2 - 1)) (fun q ↦ (q.1, q.2 + 1))
    (fun _ h ↦ by simp only [mem_filter, mem_antidiagonal] at h ⊢; omega)
    (fun _ h ↦ by simp only [mem_filter, mem_antidiagonal] at h ⊢; exact ⟨by omega, by omega⟩)
    (fun _ h ↦ by simp only [mem_filter] at h; ext <;> simp; omega)
    (fun _ _ ↦ by ext <;> simp) fun p h ↦ by
      simp only [mem_filter] at h; rw [show p.2 - 1 + 1 = p.2 by omega, Nat.cast_sub h.2]
      push_cast; ring

private lemma sum_antidiagonal_succ_greenCoeff (f g : MvPolynomial (Fin 2) ℝ) (m : ℕ)
    (Φ : ℕ → ℕ → ℝ) :
    ∑ p ∈ antidiagonal (m + 1), greenCoeff f g p.1 p.2 * Φ p.1 p.2 =
      ∑ q ∈ antidiagonal m, (coeffTwo g q.1 q.2 * (-2 * (q.2 : ℝ) * Φ (q.1 + 2) (q.2 - 1) +
        2 * (4 - (q.2 : ℝ)) * Φ q.1 (q.2 + 1)) + coeffTwo f q.1 q.2 *
        (-2 * (q.1 : ℝ) * Φ (q.1 - 1) (q.2 + 2) + 2 * (4 - (q.1 : ℝ)) * Φ (q.1 + 1) q.2)) := by
  simp_rw [greenCoeff_def, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_antidiag_drop2,
    sum_antidiag_drop1]
  rw [sum_antidiag_swap (m + 1) (fun a b ↦
      if 2 ≤ b then -2 * ((a : ℝ) + 1) * coeffTwo f (a + 1) (b - 2) * Φ a b else 0),
    sum_antidiag_drop2 m (fun a b ↦ coeffTwo f b a) (fun a b ↦ Φ b a),
    ← sum_antidiag_swap m fun a b ↦ -2 * (a : ℝ) * coeffTwo f a b * Φ (a - 1) (b + 2),
    sum_antidiag_swap (m + 1) (fun a b ↦
      if 1 ≤ a then 2 * (5 - (a : ℝ)) * coeffTwo f (a - 1) b * Φ a b else 0),
    sum_antidiag_drop1 m (fun a b ↦ coeffTwo f b a) (fun a b ↦ Φ b a),
    ← sum_antidiag_swap m fun a b ↦ coeffTwo f a b * (2 * (4 - (a : ℝ)) * Φ (a + 1) b)]
  simp_rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring

private lemma monomial_fg_ibp {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (a b : ℕ) :
    2 * (∫ θ in (0 : ℝ)..2 * Real.pi, ((s2StarOrbit h θ).1 ^ a * (s2StarOrbit h θ).2 ^ b /
          ((s2StarOrbit h θ).1 ^ 2 + (s2StarOrbit h θ).2 ^ 2) ^ 2) *
          deriv (fun φ ↦ (s2StarOrbit h φ).1) θ) =
      -2 * (b : ℝ) * iijIntegral h (a + 2) (b - 1) +
        2 * (4 - (b : ℝ)) * iijIntegral h a (b + 1) -
        (if a + b = 3 then 2 * trigInt a (b + 1) else 0) ∧
    -2 * (∫ θ in (0 : ℝ)..2 * Real.pi, ((s2StarOrbit h θ).1 ^ a * (s2StarOrbit h θ).2 ^ b /
          ((s2StarOrbit h θ).1 ^ 2 + (s2StarOrbit h θ).2 ^ 2) ^ 2) *
          deriv (fun φ ↦ (s2StarOrbit h φ).2) θ) =
      -2 * (a : ℝ) * iijIntegral h (a - 1) (b + 2) +
        2 * (4 - (a : ℝ)) * iijIntegral h (a + 1) b -
        (if a + b = 3 then 2 * trigInt (a + 1) b else 0) := by
  let rC θ :=
    s2StarRadius h θ ^ (((a + b : ℕ) : ℤ) - 4) * (s2StarRadius h θ ^ 3 * Real.cos (2 * θ))
  let r3 θ := s2StarRadius h θ ^ (((a + b : ℕ) : ℤ) - 3)
  have hm3 θ : s2StarRadius h θ ^ (((a + b : ℕ) : ℤ) - 4) * s2StarRadius h θ = r3 θ := by
    rw [← zpow_add_one₀ (s2StarRadius_pos hh θ).ne']; congr 1; ring
  have hbase θ : ((s2StarOrbit h θ).1 ^ a * (s2StarOrbit h θ).2 ^ b /
      ((s2StarOrbit h θ).1 ^ 2 + (s2StarOrbit h θ).2 ^ 2) ^ 2) =
      s2StarRadius h θ ^ (((a + b : ℕ) : ℤ) - 4) * (Real.cos θ ^ a * Real.sin θ ^ b) := by
    simp_rw [s2StarOrbit_apply, Dynamics.fst_sq_add_snd_sq_polarCoord, Dynamics.polarCoord_def]
    simp_rw [mul_pow]
    rw [mul_mul_mul_comm, ← pow_add, mul_div_right_comm, ← pow_mul, ← zpow_natCast,
      ← zpow_natCast, ← zpow_sub₀ (s2StarRadius_pos hh θ).ne']; rfl
  have hstep (s c : ℝ) (p q u v : ℕ) (hpq : p + q = a + b + 1) (huv : u + v = a + b + 1)
      (w : ℝ → ℝ) (hw : ∀ θ, w θ = rC θ * Real.cos θ ^ p * Real.sin θ ^ q +
        c * (r3 θ * Real.cos θ ^ u * Real.sin θ ^ v)) :
      s * ∫ θ in (0 : ℝ)..2 * Real.pi, w θ =
        s * ((p : ℝ) * iijIntegral h (p - 1) (q + 1) - (q : ℝ) * iijIntegral h (p + 1) (q - 1) +
          c * ((a : ℝ) + b - 3) * iijIntegral h u v) +
          (if a + b = 3 then s * c * trigInt u v else 0) := by
    rw [intervalIntegral.integral_congr fun θ _ ↦ hw θ, intervalIntegral.integral_add
      (ii_r_cos2_trig hh _ _ _) ((ii_r_trig hh _ _ _).const_mul _),
      intervalIntegral.integral_const_mul, integral_radius_ibp_eval hh hpq,
      integral_r_pow_sub_three h huv]; simp only [Nat.cast_add]; split_ifs with hm
    · linear_combination -s * c * iijIntegral h u v * (by exact_mod_cast hm : (a : ℝ) + b = 3)
    · ring
  constructor
  · rw [hstep 2 (-1) (a + 1) b a (b + 1) (by omega) (by omega) _ fun θ ↦ by
        rw [hbase θ, (hasDerivAt_s2StarOrbit_fst hh θ).deriv, pow_succ (Real.cos θ) a,
          pow_succ (Real.sin θ) b]; dsimp only [rC, r3] at hm3 ⊢
        linear_combination -(Real.cos θ ^ a * Real.sin θ ^ b * Real.sin θ) * hm3 θ]
    simp only [Nat.add_sub_cancel, show a + 1 + 1 = a + 2 by omega]; push_cast; split_ifs <;> ring
  · rw [hstep (-2) 1 a (b + 1) (a + 1) b (by omega) (by omega) _ fun θ ↦ by
        rw [hbase θ, (hasDerivAt_s2StarOrbit_snd hh θ).deriv, pow_succ (Real.cos θ) a,
          pow_succ (Real.sin θ) b]; dsimp only [rC, r3] at hm3 ⊢
        linear_combination (Real.cos θ ^ a * Real.sin θ ^ b * Real.cos θ) * hm3 θ]
    simp only [Nat.add_sub_cancel, show b + 1 + 1 = b + 2 by omega]; push_cast; split_ifs <;> ring

private lemma icc_one_succ_eq_image (n : ℕ) :
    Finset.Icc 1 (n + 1) = (Finset.range (n + 1)).image (· + 1) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  exact ⟨fun hk ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨_, _, h⟩ ↦ by omega⟩

private lemma sum_greenCoeff_dScale (n : ℕ) (f g : MvPolynomial (Fin 2) ℝ) (δ : ℝ) :
    (∑ k ∈ Finset.Icc 1 (n + 1), ∑ p ∈ antidiagonal k, if p.1 + p.2 = 4 then
      greenCoeff f g p.1 p.2 *
        ∫ θ in (0 : ℝ)..2 * Real.pi, Real.log δ * Real.cos θ ^ p.1 * Real.sin θ ^ p.2
    else greenCoeff f g p.1 p.2 * ∫ θ in (0 : ℝ)..2 * Real.pi,
      (δ ^ ((p.1 : ℤ) + p.2 - 4) / ((p.1 : ℝ) + p.2 - 4)) * Real.cos θ ^ p.1 * Real.sin θ ^ p.2) =
      ∑ m ∈ Finset.range (n + 1), ∑ p ∈ antidiagonal (m + 1),
        greenCoeff f g p.1 p.2 * (dScale δ m * trigInt p.1 p.2) := by
  rw [icc_one_succ_eq_image, sum_image (fun _ _ _ _ h ↦ by omega)]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun p hp ↦ ?_
  have hp_eq := mem_antidiagonal.mp hp
  simp only [dScale, trigInt, show (p.1 + p.2 = 4 ↔ m = 3) by omega,
    ← intervalIntegral.integral_const_mul]
  split_ifs with hm; · congr 2; ext θ; ring
  have hc1 : (p.1 : ℤ) + p.2 - 4 = (m : ℤ) - 3 := by omega
  rw [hc1, show (p.1 : ℝ) + p.2 - 4 = (m : ℝ) - 3 by exact_mod_cast hc1]; congr 2; ext θ; ring

private lemma cDeltaRepaired_eq_m3 (n : ℕ) (f g : MvPolynomial (Fin 2) ℝ) (δ : ℝ) :
    cDeltaRepaired n f g δ =
      ∑ m ∈ Finset.range (n + 1), ∑ q ∈ antidiagonal m, if m = 3 then
        coeffTwo g q.1 q.2 * (2 * trigInt q.1 (q.2 + 1)) +
          coeffTwo f q.1 q.2 * (2 * trigInt (q.1 + 1) q.2)
      else 0 := by
  have hdC (m : ℕ) : δ ^ ((m : ℤ) - 3) = (if m = 3 then 1 else 0) + ((m : ℝ) - 3) * dScale δ m :=
    by by_cases hm : m = 3; · subst hm; simp
       simp [dScale, hm]; field_simp [show (m : ℝ) - 3 ≠ 0 from
         fun h0 ↦ hm (by exact_mod_cast sub_eq_zero.mp h0)]
  rw [cDeltaRepaired_def, sum_greenCoeff_dScale]
  simp_rw [fun m ↦ sum_antidiagonal_succ_greenCoeff f g m (fun i j ↦ dScale δ m * trigInt i j),
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun q hq ↦ ?_
  have hg_d : (q.2 : ℝ) * trigInt (q.1 + 2) (q.2 - 1) = ((q.1 : ℝ) + 1) * trigInt q.1 (q.2 + 1) :=
    by simpa [trigInt] using trig_ibp_cancel (q.1 + 1) q.2
  have hf_d : (q.2 + 1 : ℝ) * trigInt (q.1 + 1) q.2 = (q.1 : ℝ) * trigInt (q.1 - 1) (q.2 + 2) :=
    by simpa [trigInt] using trig_ibp_cancel q.1 (q.2 + 1)
  have htr i j (c : ℝ) (w : ℝ → ℝ) (hw : ∀ θ, Real.cos θ ^ q.1 * Real.sin θ ^ q.2 * w θ =
      c * (Real.cos θ ^ i * Real.sin θ ^ j)) :
      (∫ θ in (0 : ℝ)..2 * Real.pi, δ ^ ((q.1 : ℤ) + q.2 - 3) * Real.cos θ ^ q.1 *
        Real.sin θ ^ q.2 * w θ) = c * δ ^ ((m : ℤ) - 3) * trigInt i j := by
    rw [trigInt, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [show (q.1 : ℤ) + q.2 - 3 = (m : ℤ) - 3 by have := mem_antidiagonal.mp hq; omega]
    linear_combination δ ^ ((m : ℤ) - 3) * hw θ
  rw [htr q.1 (q.2 + 1) (-1) _ fun _ ↦ by rw [pow_succ]; ring,
    htr (q.1 + 1) q.2 1 _ fun _ ↦ by rw [pow_succ]; ring, hdC m,
    show (m : ℝ) = q.1 + q.2 by exact_mod_cast (mem_antidiagonal.mp hq).symm]
  split_ifs <;> linear_combination
    coeffTwo g q.1 q.2 * (-2 * dScale δ m * hg_d) + coeffTwo f q.1 q.2 * (2 * dScale δ m * hf_d)

private lemma cDeltaRepaired_eq_zero_of_le_two {n : ℕ} (hn : n ≤ 2)
    (f g : MvPolynomial (Fin 2) ℝ) (δ : ℝ) : cDeltaRepaired n f g δ = 0 :=
  (cDeltaRepaired_eq_m3 n f g δ).trans <| sum_eq_zero fun m hm ↦ sum_eq_zero fun _ _ ↦ by
    simp [show m ≠ 3 by rw [Finset.mem_range] at hm; omega]

/-- Independence of `cDeltaRepaired n f g δ` from `δ > 0`. -/
theorem cDeltaRepaired_independent_of_delta (n : ℕ) (f g : MvPolynomial (Fin 2) ℝ)
    {δ₁ δ₂ : ℝ} (_hδ₁ : 0 < δ₁) (_hδ₂ : 0 < δ₂) :
    cDeltaRepaired n f g δ₁ = cDeltaRepaired n f g δ₂ := by
  rw [cDeltaRepaired_eq_m3, cDeltaRepaired_eq_m3]

/-- Repaired Green identity `(2.3)` (`main.tex:102–111`) using `cDeltaRepaired`. -/
theorem abelianIntegral_eq_2_3_repaired {n : ℕ} {f g : MvPolynomial (Fin 2) ℝ}
    (hf : f.totalDegree ≤ n) (hg : g.totalDegree ≤ n) (δ : ℝ)
    {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    abelianIntegral f g h =
      h ^ 2 *
        (∑ k ∈ Finset.Icc 1 (n + 1), ∑ p ∈ Finset.antidiagonal k,
          greenCoeff f g p.1 p.2 * iijIntegral h p.1 p.2 - cDeltaRepaired n f g δ) := by
  rw [abelianIntegral_eq_2_1 hf hg hh, cDeltaRepaired_eq_m3,
    show ∀ X Y : ℝ, 2 * h ^ 2 * (X - Y) = h ^ 2 * (2 * X - 2 * Y) from fun _ _ ↦ by ring]
  congr 1; rw [icc_one_succ_eq_image, sum_image (fun _ _ _ _ h ↦ by omega)]
  simp_rw [fun m ↦ sum_antidiagonal_succ_greenCoeff f g m (iijIntegral h), mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun q hq ↦ ?_
  have hg1 := congrArg (coeffTwo g q.1 q.2 * ·) (monomial_fg_ibp hh q.1 q.2).1
  have hf1 := congrArg (coeffTwo f q.1 q.2 * ·) (monomial_fg_ibp hh q.1 q.2).2
  rw [mem_antidiagonal.mp hq] at hg1 hf1
  split_ifs with hm <;> simp only [hm, ↓reduceIte] at hg1 hf1 <;> linear_combination hg1 + hf1

/-- Repaired representation `(2.4)` (`main.tex:116`) for `i1Fun f g h`. -/
theorem i1Fun_eq_2_4_repaired {n : ℕ} {f g : MvPolynomial (Fin 2) ℝ}
    (hf : f.totalDegree ≤ n) (hg : g.totalDegree ≤ n) (δ : ℝ)
    {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    i1Fun f g h =
      ∑ k ∈ Finset.Icc 1 (n + 1), ∑ p ∈ Finset.antidiagonal k,
        greenCoeff f g p.1 p.2 * iijIntegral h p.1 p.2 - cDeltaRepaired n f g δ := by
  rw [i1Fun_def, abelianIntegral_eq_2_3_repaired hf hg δ hh,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hh.1.ne')]

private lemma coeffTwo_X_one (i j : ℕ) :
    coeffTwo (MvPolynomial.X 1) i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  rw [coeffTwo_def, MvPolynomial.coeff_X]; split_ifs with h1 h2 h2 <;> try rfl
  · exact absurd ⟨by simpa using (congrArg (· 0) h1).symm,
      by simpa using (congrArg (· 1) h1).symm⟩ h2
  · exact absurd (by simp [h2.1, h2.2]) h1

/-- Disproof of Eq `(2.3)` (`main.tex:100,103,110–111`) with the paper's `cDelta` sign for all
`δ > 0`, including all small radii `δ ∈ (0, 1/2)` satisfying `∀ θ, δ < s2StarRadius (1/2) θ`
(witnessed at `n = 1, f = 0, g = MvPolynomial.X 1, h = 1 / 2`). -/
theorem disprove_eq_2_3_cDelta :
    (0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 ∧
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 ∧
      (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      (∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ θ : ℝ, δ < s2StarRadius (1 / 2) θ) ∧
      (∀ θ : ℝ, (1 / 4 : ℝ) < s2StarRadius (1 / 2) θ) ∧
      ∀ δ : ℝ, 0 < δ →
        abelianIntegral 0 (MvPolynomial.X 1) (1 / 2) ≠
          (1 / 2 : ℝ) ^ 2 *
            (∑ k ∈ Finset.Icc 1 (1 + 1), ∑ p ∈ Finset.antidiagonal k,
              greenCoeff 0 (MvPolynomial.X 1) p.1 p.2 * iijIntegral (1 / 2) p.1 p.2 -
              cDelta 1 0 (MvPolynomial.X 1) δ) := by
  have hsmall : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ θ : ℝ, δ < s2StarRadius (1 / 2) θ := by
    intro δ hδ θ
    have hden_pos : 0 < 1 - (1 / 2 : ℝ) * Real.sin (2 * θ) :=
      one_sub_mul_sin_two_pos ⟨by norm_num, by norm_num⟩ θ
    have hden_le : 1 - (1 / 2 : ℝ) * Real.sin (2 * θ) ≤ 3 / 2 := by
      linarith [Real.neg_one_le_sin (2 * θ)]
    have hrad : δ ^ 2 < (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) * Real.sin (2 * θ)) := by
      have h13 : (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) * Real.sin (2 * θ)) := by
        rw [le_div_iff₀ hden_pos]; linarith
      nlinarith [hδ.1, hδ.2]
    rw [s2StarRadius_apply, ← Real.sqrt_sq hδ.1.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg δ) hrad
  refine ⟨by simp, (MvPolynomial.totalDegree_X (1 : Fin 2)).le, ⟨by norm_num, by norm_num⟩,
    ⟨1 / 2, by norm_num, hsmall⟩, fun θ ↦ hsmall (1 / 4) ⟨by norm_num, by norm_num⟩ θ,
    fun δ hδ heq ↦ ?_⟩
  rw [abelianIntegral_eq_2_3_repaired (by simp) (MvPolynomial.totalDegree_X (1 : Fin 2)).le
    δ ⟨by norm_num, by norm_num⟩] at heq
  have hcd := mul_left_cancel₀ (by norm_num : ((1 / 2 : ℝ) ^ 2) ≠ 0) heq
  rw [sub_right_inj, cDelta_def, cDeltaRepaired_def] at hcd
  have hzero : (∑ k ∈ Finset.range (1 + 1), ∑ p ∈ Finset.antidiagonal k,
      coeffTwo (MvPolynomial.X 1) p.1 p.2 *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          δ ^ ((p.1 : ℤ) + p.2 - 3) * Real.cos θ ^ p.1 * Real.sin θ ^ p.2 * (-Real.sin θ)) =
      0 := by
    have h0 : ∀ i j, coeffTwo (0 : MvPolynomial (Fin 2) ℝ) i j = 0 := fun _ _ ↦ by
      rw [coeffTwo_def]; simp
    simp only [h0, zero_mul, sum_const_zero, mul_zero, sub_zero] at hcd
    linarith
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.antidiagonal_zero, sum_singleton,
    show antidiagonal 1 = {(0, 1), (1, 0)} by decide, sum_pair (by decide : (0, 1) ≠ (1, 0)),
    coeffTwo_X_one, Nat.cast_zero, Nat.cast_one] at hzero
  norm_num at hzero
  rw [show (fun x : ℝ ↦ (δ ^ 2)⁻¹ * Real.sin x * Real.sin x) =
      fun x ↦ (δ ^ 2)⁻¹ * Real.sin x ^ 2 from funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul, integral_sin_sq, Real.sin_zero, Real.sin_two_pi] at hzero
  have hpos : 0 < (δ ^ 2)⁻¹ * Real.pi := mul_pos (inv_pos.mpr (pow_pos hδ 2)) Real.pi_pos
  linarith

/-! ### 3. Reductions `(2.5)`–`(2.6)` and `N = 2` Decomposition (`main.tex:138–156`) -/

/-- Auxiliary integral `I_{i,j}(h)` vanishes whenever `i + j` is odd. -/
theorem iijIntegral_eq_zero_of_odd (h : ℝ) {i j : ℕ} (hodd : Odd (i + j)) :
    iijIntegral h i j = 0 := by
  let F θ := s2StarRadius h θ ^ ((i : ℤ) + j - 4) * Real.cos θ ^ i * Real.sin θ ^ j
  rw [iijIntegral_def, ite_eq_right_iff.mpr fun h4 ↦
    ((Nat.not_odd_iff_even.mpr ⟨2, by omega⟩) (h4 ▸ hodd)).elim]
  suffices h0 : ∫ θ in (0 : ℝ)..2 * Real.pi, F θ = 0 from mul_eq_zero_of_right _ h0
  by_cases hInt : IntervalIntegrable F volume 0 (2 * Real.pi); swap
  · exact intervalIntegral.integral_undef hInt
  have hpi : Real.pi ∈ uIcc (0 : ℝ) (2 * Real.pi) :=
    mem_uIcc.mpr (Or.inl ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hInt.mono_set (uIcc_subset_uIcc left_mem_uIcc hpi))
    (hInt.mono_set (uIcc_subset_uIcc hpi right_mem_uIcc))
  have hneg : (fun θ ↦ F (θ + Real.pi)) = fun θ ↦ -F θ := funext fun θ ↦ by
    dsimp [F]; rw [show s2StarRadius h (θ + Real.pi) = s2StarRadius h θ by
        simp [s2StarRadius_apply, mul_add, Real.sin_add_two_pi], Real.cos_add_pi,
      Real.sin_add_pi, neg_pow (Real.cos θ) i, neg_pow (Real.sin θ) j, show s2StarRadius h θ ^
        ((i : ℤ) + j - 4) * ((-1 : ℝ) ^ i * Real.cos θ ^ i) * ((-1 : ℝ) ^ j * Real.sin θ ^ j) =
        (-1 : ℝ) ^ (i + j) * F θ by rw [pow_add]; ring, hodd.neg_one_pow, neg_one_mul]
  rw [show ∫ θ in Real.pi..2 * Real.pi, F θ = ∫ θ in (0 : ℝ)..Real.pi, F (θ + Real.pi) by
    simp [zero_add, two_mul], hneg, intervalIntegral.integral_neg] at hsplit; linarith

private lemma clampSinArg_pos {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    0 < 1 - h * max (-1) (min 1 s) := by
  nlinarith [hh.1, hh.2, max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left 1 s)]

private lemma clampSinArg_sin (h u : ℝ) :
    1 - h * max (-1) (min 1 (Real.sin u)) = 1 - h * Real.sin u := by
  simp [min_eq_right (Real.sin_le_one u), max_eq_right (Real.neg_one_le_sin u)]

/-- Equation `(2.5)` (`main.tex:141`) for `i + j = 2N` with `1 ≤ N` and `N ≠ 2`. -/
theorem iijIntegral_eq_2_5_ne_four {i j N : ℕ} (_hN : 1 ≤ N) (hN2 : N ≠ 2)
    (hij : i + j = 2 * N) :
    ∃ d : Fin (N + 1) → ℝ, ∀ h ∈ Ioo (0 : ℝ) 1,
      iijIntegral h i j = ∑ k : Fin (N + 1), d k * h ^ ((N : ℤ) - 2) *
        ∫ θ in (-Real.pi)..Real.pi,
          Real.sin θ ^ (k : ℕ) / (1 - h * Real.sin θ) ^ ((N : ℤ) - 2) := by
  obtain ⟨d₀, hd₀⟩ := lemma_2_1_even_uniform hij
  refine ⟨fun k ↦ (2 * (N : ℝ) - 4)⁻¹ * d₀ k, fun h hh ↦ ?_⟩
  let f s := (1 - h * max (-1) (min 1 s)) ^ (-((N : ℤ) - 2))
  have hf_eq : ∫ θ in (0 : ℝ)..2 * Real.pi, s2StarRadius h θ ^ ((i : ℤ) + j - 4) *
      Real.cos θ ^ i * Real.sin θ ^ j = h ^ ((N : ℤ) - 2) * ∫ θ in (0 : ℝ)..2 * Real.pi,
        f (Real.sin (2 * θ)) * Real.cos θ ^ i * Real.sin θ ^ j := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [show (i : ℤ) + j - 4 = 2 * ((N : ℤ) - 2) by omega, zpow_mul, zpow_ofNat,
      sq_s2StarRadius hh θ, div_zpow, div_eq_mul_inv, ← zpow_neg]
    dsimp [f]; rw [clampSinArg_sin]; ring
  rw [iijIntegral_def, ite_eq_right_iff.mpr fun h4 ↦ (hN2 (by omega)).elim, show (i : ℝ) + j - 4
      = 2 * (N : ℝ) - 4 by exact_mod_cast (by omega : (i : ℤ) + j - 4 = 2 * (N : ℤ) - 4), hf_eq,
    hd₀ f ((by fun_prop : Continuous _).zpow₀ _ fun s ↦ Or.inl (clampSinArg_pos hh s).ne'),
    mul_sum, mul_sum]
  exact sum_congr rfl fun k _ ↦ by
    rw [intervalIntegral.integral_congr (g := fun θ ↦ Real.sin θ ^ (k : ℕ) /
        (1 - h * Real.sin θ) ^ ((N : ℤ) - 2)) fun θ _ ↦ by
      dsimp [f]; rw [clampSinArg_sin, zpow_neg, inv_mul_eq_div, mul_comm]]; ring

/-- Equation `(2.5)` (`main.tex:142`) for `i + j = 4`. -/
theorem iijIntegral_eq_2_5_four {i j : ℕ} (hij : i + j = 4) :
    ∃ d : Fin 3 → ℝ, ∀ h ∈ Ioo (0 : ℝ) 1,
      iijIntegral h i j = ∑ k : Fin 3, d k *
        (Real.log h * (∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ (k : ℕ)) - akIntegral k h) := by
  obtain ⟨d₀, hd₀⟩ := lemma_2_1_even_uniform (i := i) (j := j) (N := 2) hij
  refine ⟨fun k ↦ (1 / 2 : ℝ) * d₀ k, fun h hh ↦ ?_⟩
  let f s := Real.log h - Real.log (1 - h * max (-1) (min 1 s))
  have hf_eq : (∫ θ in (0 : ℝ)..2 * Real.pi, Real.log (s2StarRadius h θ) * Real.cos θ ^ i *
      Real.sin θ ^ j) = (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..2 * Real.pi,
        f (Real.sin (2 * θ)) * Real.cos θ ^ i * Real.sin θ ^ j := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [s2StarRadius_apply, Real.log_sqrt (div_pos hh.1 (one_sub_mul_sin_two_pos hh θ)).le,
      Real.log_div hh.1.ne' (one_sub_mul_sin_two_pos hh θ).ne']; simp [f, clampSinArg_sin]; ring
  rw [iijIntegral_def, ite_eq_left_iff.mpr fun h4 ↦ (h4 hij).elim, hf_eq, hd₀ f
    (continuous_const.sub ((by fun_prop : Continuous _).log
      fun s ↦ (clampSinArg_pos hh s).ne')), mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show ∫ θ in (-Real.pi)..Real.pi, f (Real.sin θ) * Real.sin θ ^ (k : ℕ) =
      Real.log h * (∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ (k : ℕ)) - akIntegral k h from by
    have ii₂ : IntervalIntegrable (fun θ ↦ Real.sin θ ^ (k : ℕ) * Real.log (1 - h * Real.sin θ))
        volume (-Real.pi) Real.pi := ((Real.continuous_sin.pow (k : ℕ)).mul
        ((by fun_prop : Continuous _).log fun θ ↦
          (one_sub_mul_sin_pos ⟨by linarith [hh.1], hh.2⟩ θ).ne')).intervalIntegrable _ _
    rw [akIntegral_def, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _) ii₂]
    exact intervalIntegral.integral_congr fun θ _ ↦ by simp [f, clampSinArg_sin]; ring]; ring

/-- Homogeneous degree-`2N` component `J_N(h) = ∑_{i+j=2N} c_{i,j} I_{i,j}(h)`. -/
def jNIntegral (f g : MvPolynomial (Fin 2) ℝ) (N : ℕ) (h : ℝ) : ℝ :=
  ∑ p ∈ antidiagonal (2 * N), greenCoeff f g p.1 p.2 * iijIntegral h p.1 p.2

/-- Defining equality for `jNIntegral`. -/
theorem jNIntegral_def (f g : MvPolynomial (Fin 2) ℝ) (N : ℕ) (h : ℝ) :
    jNIntegral f g N h =
      ∑ p ∈ antidiagonal (2 * N), greenCoeff f g p.1 p.2 * iijIntegral h p.1 p.2 := by rfl

/-- Equation `(2.6)` (`main.tex:148`): `J_1(h) = c₀ / h + c₁` on `(0, 1)`. -/
theorem jNIntegral_one_eq_2_6 (f g : MvPolynomial (Fin 2) ℝ) :
    ∃ c₀ c₁ : ℝ, ∀ h ∈ Ioo (0 : ℝ) 1, jNIntegral f g 1 h = c₀ / h + c₁ := by
  classical
  let dOf (p : ℕ × ℕ) : Fin 2 → ℝ := if hp : p ∈ antidiagonal 2 then
    (iijIntegral_eq_2_5_ne_four le_rfl (by norm_num) (mem_antidiagonal.mp hp)).choose else 0
  refine ⟨∑ p ∈ antidiagonal 2, greenCoeff f g p.1 p.2 * (dOf p 0 * (2 * Real.pi)),
    ∑ p ∈ antidiagonal 2, greenCoeff f g p.1 p.2 * (dOf p 1 * (-Real.pi)), fun h hh ↦ ?_⟩
  have ii {u : ℝ → ℝ} (hu : Continuous u) : IntervalIntegrable u volume (-Real.pi) Real.pi :=
    hu.intervalIntegrable _ _
  have hsin1 : ∫ θ in (-Real.pi)..Real.pi, Real.sin θ = 0 := by
    simpa only [pow_one] using integral_sin_pow_odd_eq_zero (k := 1) ⟨0, rfl⟩
  have hi0 : ∫ θ in (-Real.pi)..Real.pi, (1 : ℝ) / (1 - h * Real.sin θ) ^ ((1 : ℤ) - 2) =
      2 * Real.pi := by
    simp_rw [show (1 : ℤ) - 2 = -1 by rfl, zpow_neg_one, div_inv_eq_mul, one_mul]
    rw [intervalIntegral.integral_sub (ii continuous_const) (ii (by fun_prop)),
      intervalIntegral.integral_const_mul, hsin1]; simp; ring
  have hi1 : ∫ θ in (-Real.pi)..Real.pi, Real.sin θ / (1 - h * Real.sin θ) ^ ((1 : ℤ) - 2) =
      -Real.pi * h := by
    rw [show (fun θ : ℝ ↦ Real.sin θ / (1 - h * Real.sin θ) ^ ((1 : ℤ) - 2)) =
        fun θ ↦ Real.sin θ - h * Real.sin θ ^ 2 from funext fun _ ↦ by simp; ring,
      intervalIntegral.integral_sub (ii Real.continuous_sin) (ii (by fun_prop)),
      intervalIntegral.integral_const_mul, hsin1,
      show ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ 2 = Real.pi by simp]; ring
  rw [jNIntegral_def, show 2 * 1 = 2 by rfl, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  simp only [dOf, hp, ↓reduceDIte]
  rw [(iijIntegral_eq_2_5_ne_four le_rfl (by norm_num) (mem_antidiagonal.mp hp)).choose_spec h hh,
    Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, Nat.cast_one, hi0, hi1]
  rw [show h ^ ((1 : ℤ) - 2) = h⁻¹ by norm_num]; field_simp [hh.1.ne']

/-- Decomposition of `J_2(h)` in `ln h` and `A_0, A_1, A_2` (`main.tex:153–155`). -/
theorem jNIntegral_two_decomp (f g : MvPolynomial (Fin 2) ℝ) :
    ∃ c₀ d₀ d₁ d₂ : ℝ, ∀ h ∈ Ioo (0 : ℝ) 1,
      jNIntegral f g 2 h =
        c₀ * Real.log h + (d₀ * akIntegral 0 h + d₁ * akIntegral 1 h + d₂ * akIntegral 2 h) := by
  classical
  let S (k : Fin 3) := ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ (k : ℕ)
  let dOf (p : ℕ × ℕ) : Fin 3 → ℝ := if hp : p ∈ antidiagonal 4 then
    (iijIntegral_eq_2_5_four (mem_antidiagonal.mp hp)).choose else 0
  refine ⟨∑ p ∈ antidiagonal 4, greenCoeff f g p.1 p.2 * ∑ k : Fin 3, dOf p k * S k,
    -(∑ p ∈ antidiagonal 4, greenCoeff f g p.1 p.2 * dOf p 0),
    -(∑ p ∈ antidiagonal 4, greenCoeff f g p.1 p.2 * dOf p 1),
    -(∑ p ∈ antidiagonal 4, greenCoeff f g p.1 p.2 * dOf p 2), fun h hh ↦ ?_⟩
  rw [jNIntegral_def, show 2 * 2 = 4 by rfl]
  simp_rw [neg_mul, sum_mul, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  simp only [dOf, hp, ↓reduceDIte, S]
  rw [(iijIntegral_eq_2_5_four (mem_antidiagonal.mp hp)).choose_spec h hh]
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]; ring

/-! ### 4. Derivatives of `A_k(h)` and Eq `(2.10)` Errata (`main.tex:171–174`) -/

private lemma contDiffOn_akIntegrand (k : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞)
    (Function.uncurry fun h θ : ℝ ↦ Real.sin θ ^ k * Real.log (1 - h * Real.sin θ))
    (Ioo (-1 : ℝ) 1 ×ˢ uIcc (-Real.pi) Real.pi) :=
  (((Real.contDiff_sin.comp contDiff_snd).pow k).contDiffOn).mul
    ((contDiffOn_const.sub (contDiffOn_fst.mul
      (Real.contDiff_sin.comp contDiff_snd).contDiffOn)).log
      fun p hp ↦ (one_sub_mul_sin_pos hp.1 p.2).ne')

/-- `akIntegral k` is `C^∞` on `(-1, 1)`. -/
theorem contDiffOn_akIntegral (k : ℕ) : ContDiffOn ℝ ∞ (akIntegral k) (Ioo (-1 : ℝ) 1) := by
  rw [show akIntegral k = fun h ↦ ∫ θ in (-Real.pi)..Real.pi,
      Real.sin θ ^ k * Real.log (1 - h * Real.sin θ) from funext (akIntegral_def k)]
  exact (contDiffOn_akIntegrand k).parametric_intervalIntegral isOpen_Ioo

/-- Parametric derivative of `A_k(h)` on `(-1, 1)`. -/
theorem hasDerivAt_akIntegral (k : ℕ) {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (akIntegral k)
      (-∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ (k + 1) / (1 - h * Real.sin θ)) h := by
  let F (x θ : ℝ) := Real.sin θ ^ k * Real.log (1 - x * Real.sin θ)
  have hpt θ : HasDerivAt (fun x ↦ F x θ) (-(Real.sin θ ^ (k + 1) / (1 - h * Real.sin θ))) h :=
    (((((hasDerivAt_id' h).mul_const (Real.sin θ)).const_sub 1).log
      (one_sub_mul_sin_pos hh θ).ne').const_mul (Real.sin θ ^ k)).congr_deriv
      (by rw [pow_succ]; ring)
  have hint :
      IntervalIntegrable (fun θ ↦ fderiv ℝ (fun x ↦ F x θ) h) volume (-Real.pi) Real.pi :=
    (((((Real.continuous_sin.pow (k + 1)).div (by fun_prop) fun θ ↦ (one_sub_mul_sin_pos hh
      θ).ne').neg).smul (continuous_const (y := (1 : ℝ →L[ℝ] ℝ)))).congr fun θ ↦ by
        ext; simp [(hpt θ).hasFDerivAt.fderiv, smul_eq_mul, mul_comm]).intervalIntegrable _ _
  have hfderiv := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (isOpen_Ioo.mem_nhds hh) ((contDiffOn_akIntegrand k).of_le
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)))).hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply hint (1 : ℝ)] at hfderiv
  rw [show akIntegral k = _ from funext (akIntegral_def k), ← intervalIntegral.integral_neg]
  exact hfderiv.congr_deriv <| intervalIntegral.integral_congr fun θ _ ↦ by
    simp [(hpt θ).hasFDerivAt.fderiv]

private lemma sqrt_one_sub_sq_ne {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : Real.sqrt (1 - h ^ 2) ≠ 0 :=
  (Real.sqrt_pos.mpr (by nlinarith [hh.1, hh.2])).ne'

private lemma akIntegral_deriv_eq_2_11 (k : ℕ) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (akIntegral k) (-((h ^ (k + 1))⁻¹ * ∑ i ∈ Finset.range (k + 2),
      (-1 : ℝ) ^ i * (Nat.choose (k + 1) i : ℝ) * lkIntegral (1 - (i : ℤ)) h)) h := by
  have hh' : h ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hh.1], hh.2⟩
  refine (hasDerivAt_akIntegral k hh').congr_deriv ?_
  rw [show (∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ (k + 1) / (1 - h * Real.sin θ)) =
      ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ (k + 1) / (1 - h * Real.sin θ) ^ (1 : ℤ) by simp,
    eq_2_11 (k + 1) 1 hh' hh.1.ne']

/-- Derivative of `A_0(h)` on `(0, 1)`. -/
theorem hasDerivAt_akIntegral_zero {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (akIntegral 0)
      (2 * Real.pi / h - 2 * Real.pi / (h * Real.sqrt (1 - h ^ 2))) h := by
  refine (akIntegral_deriv_eq_2_11 0 hh).congr_deriv ?_
  simp only [sum_range_succ, sum_range_zero, zero_add]; norm_num [Nat.choose]
  rw [lkIntegral_one ⟨by linarith [hh.1], hh.2⟩, lkIntegral_zero]
  field_simp [hh.1.ne', sqrt_one_sub_sq_ne hh]; ring

/-- Repaired derivative of `A_1(h)` on `(0, 1)` (`h^2` in denominators instead of `h`). -/
theorem hasDerivAt_akIntegral_one {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (akIntegral 1)
      (2 * Real.pi / h ^ 2 - 2 * Real.pi / (h ^ 2 * Real.sqrt (1 - h ^ 2))) h := by
  refine (akIntegral_deriv_eq_2_11 1 hh).congr_deriv ?_
  simp only [sum_range_succ, sum_range_zero, zero_add]; norm_num [Nat.choose]
  rw [lkIntegral_one ⟨by linarith [hh.1], hh.2⟩, lkIntegral_zero, lkIntegral_neg_one]
  field_simp [hh.1.ne', sqrt_one_sub_sq_ne hh]; ring

/-- Disproof of the `dA_1/dh` formula in Eq `(2.10)` (`main.tex:173`), witnessed at `h = 3/5`. -/
theorem disprove_eq_2_10_ak1 :
    ∃ h ∈ Ioo (0 : ℝ) 1,
      deriv (akIntegral 1) h ≠ 2 * Real.pi / h - 2 * Real.pi / (h * Real.sqrt (1 - h ^ 2)) :=
  ⟨3 / 5, ⟨by norm_num, by norm_num⟩, fun heq ↦ by
    rw [(hasDerivAt_akIntegral_one ⟨by norm_num, by norm_num⟩).deriv,
      show 1 - (3 / 5 : ℝ) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at heq
    ring_nf at heq; linarith [Real.pi_pos]⟩

/-- Repaired derivative of `A_2(h)` on `(0, 1)` (`+ 2π/h^3` instead of `- 2π/h^3`). -/
theorem hasDerivAt_akIntegral_two {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (akIntegral 2)
      (Real.pi / h + 2 * Real.pi / h ^ 3 - 2 * Real.pi / (h ^ 3 * Real.sqrt (1 - h ^ 2))) h := by
  refine (akIntegral_deriv_eq_2_11 2 hh).congr_deriv ?_
  simp only [sum_range_succ, sum_range_zero, zero_add]; norm_num [Nat.choose]
  rw [lkIntegral_one ⟨by linarith [hh.1], hh.2⟩, lkIntegral_zero, lkIntegral_neg_one,
    lkIntegral_neg_two]
  field_simp [hh.1.ne', sqrt_one_sub_sq_ne hh]; ring

/-- Disproof of the `dA_2/dh` formula in Eq `(2.10)` (`main.tex:173`), witnessed at `h = 3/5`. -/
theorem disprove_eq_2_10_ak2 :
    ∃ h ∈ Ioo (0 : ℝ) 1,
      deriv (akIntegral 2) h ≠
        Real.pi / h - 2 * Real.pi / h ^ 3 - 2 * Real.pi / (h ^ 3 * Real.sqrt (1 - h ^ 2)) :=
  ⟨3 / 5, ⟨by norm_num, by norm_num⟩, fun heq ↦ by
    rw [(hasDerivAt_akIntegral_two ⟨by norm_num, by norm_num⟩).deriv,
      show 1 - (3 / 5 : ℝ) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at heq
    ring_nf at heq; linarith [Real.pi_pos]⟩

/-! ### 5. Eq `(2.12)` and Unnumbered `dI_1/dh` Equality (`M = 1` Disproof and `M ≥ 2` Repair) -/

section
open _root_.Polynomial

private lemma natDegree_one_sub_X_sq : (1 - X ^ 2 : Polynomial ℝ).natDegree ≤ 2 :=
  (natDegree_sub_le _ _).trans (by simp)

private lemma natDegree_mul_one_sub_sq {p : Polynomial ℝ} {k m : ℕ} (hp : p.natDegree ≤ k) :
    (p * (1 - X ^ 2) ^ m).natDegree ≤ k + 2 * m :=
  natDegree_mul_le.trans <|
    Nat.add_le_add hp ((natDegree_pow_le_of_le m natDegree_one_sub_X_sq).trans (by omega))

private lemma natDegree_quad (a b c : ℝ) : (C a * X ^ 2 + C b * X + C c).natDegree ≤ 2 :=
  (natDegree_add_le _ _).trans <| max_le ((natDegree_add_le _ _).trans <| max_le
    ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2))
    ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by decide)))) (by simp)

private lemma zpow_neg_three (h : ℝ) : h ^ (-3 : ℤ) = (h ^ 3)⁻¹ := by rw [zpow_neg]; norm_cast

private lemma lk_term_poly_split {N k i : ℕ} (hN : 3 ≤ N) (hk : k ≤ N) :
    ∃ φ ψ : Polynomial ℝ, i ≤ k → φ.natDegree ≤ 2 * N - 3 ∧ ψ.natDegree ≤ 2 ∧
      ∀ h ∈ Ioo (0 : ℝ) 1, h ^ (N - k) * lkIntegral ((N : ℤ) - 2 - i) h =
        (1 - h ^ 2) ^ ((5 : ℝ) / 2 - N) * φ.eval h + ψ.eval h := by
  by_cases hik : i ≤ k; swap; · exact ⟨0, 0, fun h ↦ (hik h).elim⟩
  by_cases hi : i ≤ N - 3
  · obtain ⟨P, hP_deg, hP_eq⟩ := lkIntegral_pos_poly_rpow (k := N - 2 - i) (by omega)
    refine ⟨X ^ (N - k) * P.comp (X ^ 2) * (1 - X ^ 2) ^ i, 0, fun _ ↦
      ⟨(natDegree_mul_one_sub_sq (k := N - k + (N - 3 - i)) (natDegree_mul_le.trans <|
        Nat.add_le_add (natDegree_X_pow_le _) (natDegree_comp_le.trans <| (Nat.mul_le_mul
          hP_deg.le (natDegree_X_pow_le 2)).trans (by omega)))).trans (by omega), by simp,
      fun h hh ↦ ?_⟩⟩
    rw [show (N : ℤ) - 2 - i = ((N - 2 - i : ℕ) : ℤ) by omega, hP_eq h ⟨by linarith [hh.1], hh.2⟩,
      show (1 : ℝ) / 2 - ((N - 2 - i : ℕ) : ℝ) = (5 : ℝ) / 2 - N + i by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring,
      Real.rpow_add (by nlinarith [hh.1, hh.2]), Real.rpow_natCast]
    simp [eval_mul, eval_pow, eval_comp]; ring
  · obtain ⟨Q, hQ_deg, hQ_eq⟩ := lkIntegral_neg_nat (i - (N - 2))
    refine ⟨0, X ^ (N - k) * Q.comp (X ^ 2), fun _ ↦ ⟨by simp, natDegree_mul_le.trans <|
      (Nat.add_le_add (natDegree_X_pow_le _) (natDegree_comp_le.trans <| (Nat.mul_le_mul hQ_deg.le
        (natDegree_X_pow_le 2)).trans (by omega : (i - (N - 2)) / 2 * 2 ≤ i - (N - 2)))).trans
        (by omega), fun h _ ↦ ?_⟩⟩
    rw [show (N : ℤ) - 2 - i = -((i - (N - 2) : ℕ) : ℤ) by omega, hQ_eq h]
    simp [eval_mul, eval_pow, eval_comp]

/-- Equation `(2.12)` (`main.tex:187`): for `3 ≤ N`,
`J_N(h) = h^(-2) ((1 - h^2)^(5/2 - N) φ(h) + ψ(h))` with `deg φ ≤ 2N - 3` and `deg ψ ≤ 2`. -/
theorem jNIntegral_eq_2_12 (f g : MvPolynomial (Fin 2) ℝ) {N : ℕ} (hN : 3 ≤ N) :
    ∃ φ ψ : Polynomial ℝ, φ.natDegree ≤ 2 * N - 3 ∧ ψ.natDegree ≤ 2 ∧
      ∀ h ∈ Ioo (0 : ℝ) 1,
        jNIntegral f g N h =
          h ^ (-2 : ℤ) * ((1 - h ^ 2) ^ ((5 : ℝ) / 2 - N) * φ.eval h + ψ.eval h) := by
  classical
  let dOf p : Fin (N + 1) → ℝ := if hp : p ∈ antidiagonal (2 * N) then (iijIntegral_eq_2_5_ne_four
    (by omega : 1 ≤ N) (by omega) (mem_antidiagonal.mp hp)).choose else 0
  choose φOf ψOf hlkOf using fun (k : Fin (N + 1)) (i : ℕ) ↦
    lk_term_poly_split (i := i) hN (Nat.lt_succ_iff.mp k.2)
  let coeff p (k : Fin (N + 1)) i :=
    greenCoeff f g p.1 p.2 * dOf p k * ((-1 : ℝ) ^ i * (Nat.choose k i : ℝ))
  let mk (F : Fin (N + 1) → ℕ → Polynomial ℝ) := ∑ p ∈ antidiagonal (2 * N),
    ∑ k : Fin (N + 1), ∑ i ∈ Finset.range ((k : ℕ) + 1), C (coeff p k i) * F k i
  have hdeg {B} F (hF : ∀ k : Fin (N + 1), ∀ i ≤ (k : ℕ), (F k i).natDegree ≤ B) :
      (mk F).natDegree ≤ B := natDegree_sum_le_of_forall_le _ _ fun _ _ ↦
    natDegree_sum_le_of_forall_le _ _ fun k _ ↦ natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (natDegree_C_mul_le _ _).trans (hF k i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  refine ⟨mk φOf, mk ψOf, hdeg φOf fun k i hik ↦ (hlkOf k i hik).1,
    hdeg ψOf fun k i hik ↦ (hlkOf k i hik).2.1, fun h hh ↦ ?_⟩
  have hev F : (mk F).eval h = ∑ p ∈ antidiagonal (2 * N), ∑ k : Fin (N + 1),
      ∑ i ∈ Finset.range ((k : ℕ) + 1), coeff p k i * (F k i).eval h := by
    change (evalRingHom h) (mk F) = _; simp only [mk, map_sum, map_mul, coe_evalRingHom, eval_C]
  rw [jNIntegral_def, hev, hev, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  simp only [coeff, dOf, hp, ↓reduceDIte]
  rw [(iijIntegral_eq_2_5_ne_four (by omega : 1 ≤ N) (by omega)
    (mem_antidiagonal.mp hp)).choose_spec h hh, mul_add]
  simp_rw [mul_sum]; rw [← sum_add_distrib]; refine sum_congr rfl fun k _ ↦ ?_
  rw [eq_2_11 (k : ℕ) ((N : ℤ) - 2) ⟨by linarith [hh.1], hh.2⟩ hh.1.ne']
  simp_rw [mul_sum]; rw [← sum_add_distrib]; refine sum_congr rfl fun i hi ↦ ?_
  have hpow : h ^ ((N : ℤ) - 2) * (h ^ (k : ℕ))⁻¹ = h ^ (-2 : ℤ) * h ^ (N - (k : ℕ)) := by
    rw [← zpow_natCast h, ← zpow_neg, ← zpow_natCast h, ← zpow_add₀ hh.1.ne',
      ← zpow_add₀ hh.1.ne']; congr 1; omega
  set c := greenCoeff f g p.1 p.2 * _ * ((-1 : ℝ) ^ i * (Nat.choose k i : ℝ))
  linear_combination c * lkIntegral ((N : ℤ) - 2 - i) h * hpow +
    h ^ (-2 : ℤ) * c * (hlkOf k i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2.2 h hh

private lemma abelianIntegral_zero_X_one_aux :
    ∀ h ∈ Ioo (0 : ℝ) 1, abelianIntegral 0 (MvPolynomial.X 1) h = -2 * Real.pi * h := by
  intro h hh
  let Q θ := 2 * h ^ 2 * Real.cos (2 * θ) * Real.cos θ * Real.sin θ +
    2 * h ^ 2 * Real.sin (2 * θ) * Real.sin θ ^ 2
  have hG : ∫ θ in (0 : ℝ)..2 * Real.pi, Q θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ (((((Real.hasDerivAt_cos
        (2 * θ)).comp θ ((hasDerivAt_id' θ).const_mul 2)).fun_pow 2).const_mul (-(h ^ 2 / 4))).add
        (((Real.hasDerivAt_sin θ).fun_pow 4).const_mul (h ^ 2))).congr_deriv <| by
          dsimp [Q]; rw [Real.sin_two_mul]; ring)
      ((by fun_prop : Continuous Q).intervalIntegrable _ _)]
    simp [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi]
  rw [abelianIntegral_def, intervalIntegral.integral_congr (g := fun θ ↦ Q θ - 2 * h *
      Real.sin θ ^ 2) fun θ _ ↦ by
      have hs : s2StarRadius h θ ^ 2 * (1 - h * Real.sin (2 * θ)) = h := by
        rw [sq_s2StarRadius hh θ, div_mul_cancel₀ _ (one_sub_mul_sin_two_pos hh θ).ne']
      rw [integratingFactorMu_s2StarOrbit_eq hh θ, (hasDerivAt_s2StarOrbit_fst hh θ).deriv]
      simp only [evalTwo_apply, map_zero, zero_mul, sub_zero, MvPolynomial.eval_X,
        s2StarOrbit_apply, Dynamics.polarCoord_def, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      dsimp [Q]; linear_combination (2 * Real.cos (2 * θ) * Real.cos θ * Real.sin θ *
        (s2StarRadius h θ ^ 2 * (1 - h * Real.sin (2 * θ)) + h) -
        2 * (1 - h * Real.sin (2 * θ)) * Real.sin θ ^ 2) * hs,
    intervalIntegral.integral_sub ((by fun_prop : Continuous Q).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), hG, zero_sub,
    intervalIntegral.integral_const_mul,
    show ∫ θ in (0 : ℝ)..2 * Real.pi, Real.sin θ ^ 2 = Real.pi by simp]; ring

/-- Disproof of the unnumbered `dI_1/dh` equality (`main.tex:193–198`) at `n = 1`
(`M = (1 + 1) / 2 = 1`), witnessed at `f = 0`, `g = MvPolynomial.X 1`. -/
theorem disprove_deriv_i1Fun_at_n_one :
    (0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 ∧
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 ∧
      (∀ h ∈ Ioo (0 : ℝ) 1, deriv (i1Fun 0 (MvPolynomial.X 1)) h = 2 * Real.pi / h ^ 2) ∧
      ¬ ∃ φ ψ : Polynomial ℝ,
          φ.natDegree ≤ 2 * ((1 + 1) / 2) - 1 ∧ ψ.natDegree ≤ 2 * ((1 + 1) / 2) - 1 ∧
          ∀ h ∈ Ioo (0 : ℝ) 1,
            deriv (i1Fun 0 (MvPolynomial.X 1)) h =
              h ^ (-3 : ℤ) * (1 - h ^ 2) ^ ((3 : ℝ) / 2 - (((1 + 1) / 2 : ℕ) : ℝ)) *
                (φ.eval h + ψ.eval h * Real.sqrt (1 - h ^ 2)) := by
  have hderiv h (hh : h ∈ Ioo (0 : ℝ) 1) :
      deriv (i1Fun 0 (MvPolynomial.X 1)) h = 2 * Real.pi / h ^ 2 :=
    ((((hasDerivAt_inv hh.1.ne').const_mul (-2 * Real.pi)).congr_deriv
      (by field_simp [hh.1.ne'])).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds hh] with x hx
        rw [i1Fun_def, abelianIntegral_zero_X_one_aux x hx]; field_simp [hx.1.ne'])).deriv
  refine ⟨by simp, (MvPolynomial.totalDegree_X (1 : Fin 2)).le, hderiv, ?_⟩
  rintro ⟨φ, ψ, -, -, heq⟩; let φ' : Polynomial ℝ := (1 - X ^ 2) * ψ - C (2 * Real.pi) * X
  have hroot : {x : ℝ | (φ' ^ 2 - (1 - X ^ 2) * φ ^ 2).IsRoot x}.Infinite :=
    (Set.Ioo_infinite zero_lt_one).mono fun h hh ↦ by
      have h1h : 0 ≤ 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
      have h0 := congrArg (h ^ 3 * ·) ((hderiv h hh).symm.trans (heq h hh))
      rw [show h ^ 3 * (2 * Real.pi / h ^ 2) = 2 * Real.pi * h by field_simp [hh.1.ne'],
        show ((1 + 1) / 2 : ℕ) = 1 by rfl, Nat.cast_one, show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow, zpow_neg_three] at h0
      change (φ' ^ 2 - (1 - X ^ 2) * φ ^ 2).eval h = 0
      simp only [φ', eval_sub, eval_pow, eval_mul, eval_one, eval_X, eval_C, sub_eq_zero]
      rw [show (1 - h ^ 2) * ψ.eval h - 2 * Real.pi * h = -(Real.sqrt (1 - h ^ 2) * φ.eval h) by
        linear_combination -h0 - (Real.sqrt (1 - h ^ 2) * (φ.eval h + ψ.eval h *
          Real.sqrt (1 - h ^ 2))) * mul_inv_cancel₀ (pow_ne_zero 3 hh.1.ne') -
          ψ.eval h * Real.sq_sqrt h1h, neg_sq, mul_pow, Real.sq_sqrt h1h]
  simpa [φ', Real.pi_ne_zero] using congrArg (eval 1)
    (polynomial_radical_sq_eq_zero_imp (eq_zero_of_infinite_isRoot _ hroot)).1

private lemma i1Fun_eq_sum_jNIntegral {n : ℕ} {f g : MvPolynomial (Fin 2) ℝ}
    (hf : f.totalDegree ≤ n) (hg : g.totalDegree ≤ n) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    i1Fun f g h = (∑ N ∈ Finset.Icc 1 ((n + 1) / 2), jNIntegral f g N h) -
      cDeltaRepaired n f g 1 := by
  rw [i1Fun_eq_2_4_repaired hf hg 1 hh]; congr 1
  have hodd : ∑ k ∈ (Finset.Icc 1 (n + 1)).filter (fun k ↦ ¬ Even k),
      ∑ p ∈ antidiagonal k, greenCoeff f g p.1 p.2 * iijIntegral h p.1 p.2 = 0 :=
    sum_eq_zero fun k hk ↦ sum_eq_zero fun p hp ↦ by
      rw [mem_filter, Nat.not_even_iff_odd] at hk
      rw [iijIntegral_eq_zero_of_odd h (mem_antidiagonal.mp hp ▸ hk.2), mul_zero]
  rw [← sum_filter_add_sum_filter_not (Finset.Icc 1 (n + 1)) Even, hodd, add_zero]
  exact (sum_nbij' (fun N ↦ 2 * N) (fun k ↦ k / 2)
    (fun _ hN ↦ by simp only [Finset.mem_Icc, mem_filter] at hN ⊢; exact ⟨⟨by omega, by omega⟩,
      even_two_mul _⟩)
    (fun _ hk ↦ by simp only [mem_filter, Finset.mem_Icc] at hk ⊢; obtain ⟨N, rfl⟩ := hk.2; omega)
    (fun _ _ ↦ by omega)
    (fun _ hk ↦ by simp only [mem_filter] at hk; obtain ⟨N, rfl⟩ := hk.2; omega)
    (fun N _ ↦ jNIntegral_def f g N h)).symm

private lemma rpow_three_halves_sub_mul_pow {M k : ℕ} (hkM : k ≤ M) {h : ℝ}
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    (1 - h ^ 2) ^ ((3 : ℝ) / 2 - M) * (1 - h ^ 2) ^ (M - k) =
      (1 - h ^ 2) ^ ((3 : ℝ) / 2 - k) := by
  rw [← Real.rpow_natCast (1 - h ^ 2) (M - k), ← Real.rpow_add (by nlinarith [hh.1, hh.2])]
  congr 1; rw [Nat.cast_sub hkM]; ring

private lemma rpow_three_halves_sub_mul_sqrt {M : ℕ} (h2M : 2 ≤ M) {h : ℝ}
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    (1 - h ^ 2) ^ ((3 : ℝ) / 2 - M) * (1 - h ^ 2) ^ (M - 2) * Real.sqrt (1 - h ^ 2) = 1 := by
  rw [rpow_three_halves_sub_mul_pow h2M hh, show (3 : ℝ) / 2 - (2 : ℕ) = -(1 / 2 : ℝ) by norm_num,
    Real.sqrt_eq_rpow, ← Real.rpow_add (by nlinarith [hh.1, hh.2])]; norm_num

private lemma hasDerivAt_jNIntegral_one {M : ℕ} (h2M : 2 ≤ M) (f g : MvPolynomial (Fin 2) ℝ) :
    ∃ φ ψ : Polynomial ℝ, φ.natDegree ≤ 2 * M - 1 ∧ ψ.natDegree ≤ 2 * M - 1 ∧
      ∀ h ∈ Ioo (0 : ℝ) 1, HasDerivAt (jNIntegral f g 1) (h ^ (-3 : ℤ) *
        (1 - h ^ 2) ^ ((3 : ℝ) / 2 - M) * (φ.eval h + ψ.eval h * Real.sqrt (1 - h ^ 2))) h := by
  obtain ⟨c₀, c₁, hc⟩ := jNIntegral_one_eq_2_6 f g
  refine ⟨0, C (-c₀) * X * (1 - X ^ 2) ^ (M - 2), by simp,
    (natDegree_mul_one_sub_sq ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans (by omega),
    fun h hh ↦ ((((hasDerivAt_inv hh.1.ne').const_mul c₀).add_const c₁).congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioo.mem_nhds hh] with x hx
          rw [hc x hx, div_eq_mul_inv])).congr_deriv ?_⟩
  simp only [eval_zero, zero_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub, eval_one]
  rw [show c₀ * -(h ^ 2)⁻¹ = h ^ (-3 : ℤ) * (-c₀ * h) by
    rw [zpow_neg_three]; field_simp [hh.1.ne']]
  linear_combination (-c₀ * h * h ^ (-3 : ℤ)) * (rpow_three_halves_sub_mul_sqrt h2M hh).symm

private lemma hasDerivAt_jNIntegral_two {M : ℕ} (h2M : 2 ≤ M) (f g : MvPolynomial (Fin 2) ℝ) :
    ∃ φ ψ : Polynomial ℝ, φ.natDegree ≤ 2 * M - 1 ∧ ψ.natDegree ≤ 2 * M - 1 ∧
      ∀ h ∈ Ioo (0 : ℝ) 1, HasDerivAt (jNIntegral f g 2) (h ^ (-3 : ℤ) *
        (1 - h ^ 2) ^ ((3 : ℝ) / 2 - M) * (φ.eval h + ψ.eval h * Real.sqrt (1 - h ^ 2))) h := by
  obtain ⟨c₀, d₀, d₁, d₂, hc⟩ := jNIntegral_two_decomp f g
  let φ₀ := C (-2 * Real.pi * d₀) * X ^ 2 + C (-2 * Real.pi * d₁) * X + C (-2 * Real.pi * d₂)
  let ψ₀ := C (c₀ + 2 * Real.pi * d₀ + Real.pi * d₂) * X ^ 2 + C (2 * Real.pi * d₁) * X +
    C (2 * Real.pi * d₂)
  refine ⟨φ₀ * (1 - X ^ 2) ^ (M - 2), ψ₀ * (1 - X ^ 2) ^ (M - 2),
    (natDegree_mul_one_sub_sq (natDegree_quad _ _ _)).trans (by omega),
    (natDegree_mul_one_sub_sq (natDegree_quad _ _ _)).trans (by omega), fun h hh ↦
    ((((Real.hasDerivAt_log hh.1.ne').const_mul c₀).add ((((hasDerivAt_akIntegral_zero
      hh).const_mul d₀).add ((hasDerivAt_akIntegral_one hh).const_mul d₁)).add
      ((hasDerivAt_akIntegral_two hh).const_mul d₂))).congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioo.mem_nhds hh] with x hx; exact hc x hx)).congr_deriv ?_⟩
  simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_add, eval_C, φ₀, ψ₀,
    zpow_neg_three]
  rw [eq_inv_of_mul_eq_one_left (by linear_combination rpow_three_halves_sub_mul_sqrt h2M hh :
    (1 - h ^ 2) ^ ((3 : ℝ) / 2 - M) * ((1 - h ^ 2) ^ (M - 2) * Real.sqrt (1 - h ^ 2)) = 1)]
  field_simp [hh.1.ne', sqrt_one_sub_sq_ne hh,
    pow_ne_zero (M - 2) (by nlinarith [hh.1, hh.2] : 1 - h ^ 2 ≠ 0)]; ring

private lemma hasDerivAt_jNIntegral_ge3 {N M : ℕ} (hN : 3 ≤ N) (hNM : N ≤ M)
    (f g : MvPolynomial (Fin 2) ℝ) :
    ∃ φ ψ : Polynomial ℝ, φ.natDegree ≤ 2 * M - 1 ∧ ψ.natDegree ≤ 2 * M - 1 ∧
      ∀ h ∈ Ioo (0 : ℝ) 1, HasDerivAt (jNIntegral f g N) (h ^ (-3 : ℤ) *
        (1 - h ^ 2) ^ ((3 : ℝ) / 2 - M) * (φ.eval h + ψ.eval h * Real.sqrt (1 - h ^ 2))) h := by
  obtain ⟨φ₀, ψ₀, hφ₀, hψ₀, hJ⟩ := jNIntegral_eq_2_12 f g hN
  let A := C (2 * (N : ℝ) - 3) * X ^ 2 + C 0 * X + C (-2)
  refine ⟨(A * φ₀ + X * (1 - X ^ 2) * derivative φ₀) * (1 - X ^ 2) ^ (M - N),
    (C (-2) * ψ₀ + X * derivative ψ₀) * (1 - X ^ 2) ^ (M - 2),
    (natDegree_mul_one_sub_sq (k := 2 * N - 1) ((natDegree_add_le _ _).trans <| max_le
      (natDegree_mul_le.trans <| (Nat.add_le_add (natDegree_quad _ _ _) hφ₀).trans (by omega))
      (natDegree_mul_le.trans <| (Nat.add_le_add (natDegree_mul_le.trans <| Nat.add_le_add
        natDegree_X_le natDegree_one_sub_X_sq) ((natDegree_derivative_le _).trans
        (Nat.sub_le_sub_right hφ₀ 1))).trans (by omega : 1 + 2 + (2 * N - 3 - 1) ≤ 2 * N - 1)))
      ).trans (by omega),
    (natDegree_mul_one_sub_sq (k := 2) ((natDegree_add_le _ _).trans <| max_le
      ((natDegree_C_mul_le _ _).trans hψ₀) (natDegree_mul_le.trans <| (Nat.add_le_add
        natDegree_X_le ((natDegree_derivative_le _).trans (Nat.sub_le_sub_right hψ₀ 1))).trans
        (by omega)))).trans (by omega), fun h hh ↦ ?_⟩
  have h1h : 0 < 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
  have hx2 : HasDerivAt (fun x : ℝ ↦ x ^ (-2 : ℤ)) (-2 * h ^ (-3 : ℤ)) h := by
    simpa using (hasDerivAt_zpow (-2) h (Or.inl hh.1.ne')).congr_deriv (by norm_num)
  have hrp : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ ((5 : ℝ) / 2 - N))
      (((5 : ℝ) / 2 - N) * (1 - h ^ 2) ^ ((3 : ℝ) / 2 - N) * (-2 * h)) h :=
    ((((hasDerivAt_id' h).pow 2).const_sub 1).rpow_const (Or.inl h1h.ne')).congr_deriv
      (by rw [show (5 : ℝ) / 2 - N - 1 = (3 : ℝ) / 2 - N by ring]; simp; ring)
  refine ((hx2.mul ((hrp.mul (φ₀.hasDerivAt h)).add (ψ₀.hasDerivAt h))).congr_of_eventuallyEq
    (by filter_upwards [isOpen_Ioo.mem_nhds hh] with x hx; exact hJ x hx)).congr_deriv ?_
  simp only [A, eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_one,
    Pi.add_apply, Pi.mul_apply]
  rw [show (1 - h ^ 2) ^ ((5 : ℝ) / 2 - N) = (1 - h ^ 2) * (1 - h ^ 2) ^ ((3 : ℝ) / 2 - N) from by
      rw [show (5 : ℝ) / 2 - N = 1 + ((3 : ℝ) / 2 - N) by ring, Real.rpow_add h1h, Real.rpow_one],
    show h ^ (-2 : ℤ) = h * h ^ (-3 : ℤ) by rw [zpow_neg, zpow_neg_three]; field_simp [hh.1.ne'],
    ← rpow_three_halves_sub_mul_pow hNM hh]
  linear_combination ((-2 * ψ₀.eval h + h * (derivative ψ₀).eval h) *
    h ^ (-3 : ℤ)) * (rpow_three_halves_sub_mul_sqrt (by omega : 2 ≤ M) hh).symm

/-- Repaired unnumbered `dI_1/dh` equality (`main.tex:193–198`) for all `n` with
`2 ≤ (n + 1) / 2` (`n ≥ 3`). -/
theorem deriv_i1Fun_repaired {n : ℕ} (hn : 2 ≤ (n + 1) / 2)
    {f g : MvPolynomial (Fin 2) ℝ} (hf : f.totalDegree ≤ n) (hg : g.totalDegree ≤ n) :
    ∃ φ ψ : Polynomial ℝ,
      φ.natDegree ≤ 2 * ((n + 1) / 2) - 1 ∧ ψ.natDegree ≤ 2 * ((n + 1) / 2) - 1 ∧
      ∀ h ∈ Ioo (0 : ℝ) 1,
        deriv (i1Fun f g) h =
          h ^ (-3 : ℤ) * (1 - h ^ 2) ^ ((3 : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ)) *
            (φ.eval h + ψ.eval h * Real.sqrt (1 - h ^ 2)) := by
  classical
  set M := (n + 1) / 2
  have hterm (N : ℕ) : ∃ φN ψN : Polynomial ℝ, N ∈ Finset.Icc 1 M →
      φN.natDegree ≤ 2 * M - 1 ∧ ψN.natDegree ≤ 2 * M - 1 ∧ ∀ h ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (jNIntegral f g N) (h ^ (-3 : ℤ) * (1 - h ^ 2) ^ ((3 : ℝ) / 2 - M) *
          (φN.eval h + ψN.eval h * Real.sqrt (1 - h ^ 2))) h :=
    match N with
    | 0 => ⟨0, 0, fun h ↦ by simp at h⟩
    | 1 => let ⟨φ, ψ, h⟩ := hasDerivAt_jNIntegral_one hn f g; ⟨φ, ψ, fun _ ↦ h⟩
    | 2 => let ⟨φ, ψ, h⟩ := hasDerivAt_jNIntegral_two hn f g; ⟨φ, ψ, fun _ ↦ h⟩
    | k + 3 => if hk : k + 3 ≤ M then
        let ⟨φ, ψ, h⟩ := hasDerivAt_jNIntegral_ge3 (by omega) hk f g; ⟨φ, ψ, fun _ ↦ h⟩
      else ⟨0, 0, fun h ↦ (hk (Finset.mem_Icc.mp h).2).elim⟩
  choose φOf ψOf hφψ using hterm
  refine ⟨∑ N ∈ Finset.Icc 1 M, φOf N, ∑ N ∈ Finset.Icc 1 M, ψOf N,
    natDegree_sum_le_of_forall_le _ _ fun N hN ↦ (hφψ N hN).1,
    natDegree_sum_le_of_forall_le _ _ fun N hN ↦ (hφψ N hN).2.1, fun h hh ↦ ?_⟩
  refine (((HasDerivAt.sum (u := Finset.Icc 1 M) fun N hN ↦ (hφψ N hN).2.2 h hh).sub_const
    (cDeltaRepaired n f g 1)).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds hh] with x hx
      rw [i1Fun_eq_sum_jNIntegral hf hg hx, Finset.sum_apply])).deriv.trans ?_
  simp only [← coe_evalRingHom, map_sum, sum_add_distrib, sum_mul, ← mul_sum]

/-! ### 6. Smoothness, Zero Multiplicity Bound, and Witness -/

private lemma coe_nat_le_infty (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

/-- `abelianIntegral f g` is `C^∞` on `(0, 1)`. -/
theorem contDiffOn_abelianIntegral (f g : MvPolynomial (Fin 2) ℝ) :
    ContDiffOn ℝ ∞ (abelianIntegral f g) (Ioo (0 : ℝ) 1) := by
  let R (p : ℝ × ℝ) := Real.sqrt (p.1 / (1 - p.1 * Real.sin (2 * p.2)))
  let ev (q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) := ∑ k ∈ Finset.range (q.totalDegree + 1),
    ∑ r ∈ antidiagonal k, coeffTwo q r.1 r.2 * (R p * Real.cos p.2) ^ r.1 *
      (R p * Real.sin p.2) ^ r.2
  let F h θ := 2 * (1 - h * Real.sin (2 * θ)) ^ 2 *
    (ev g (h, θ) * (R (h, θ) ^ 3 * Real.cos (2 * θ) * Real.cos θ - R (h, θ) * Real.sin θ) -
      ev f (h, θ) * (R (h, θ) ^ 3 * Real.cos (2 * θ) * Real.sin θ + R (h, θ) * Real.cos θ))
  let U : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ uIcc 0 (2 * Real.pi)
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) R U := (contDiffOn_fst.div (contDiffOn_const.sub
    (contDiffOn_fst.mul (by fun_prop))) fun p hp ↦ (one_sub_mul_sin_two_pos (Set.mem_prod.mp
      hp).1 p.2).ne').sqrt fun p hp ↦ (div_pos (Set.mem_prod.mp hp).1.1
      (one_sub_mul_sin_two_pos (Set.mem_prod.mp hp).1 p.2)).ne'
  have hev q : ContDiffOn ℝ (⊤ : ℕ∞) (ev q) U := ContDiffOn.sum fun _ _ ↦ ContDiffOn.sum
    fun r _ ↦ (contDiffOn_const.mul ((hR.mul (by fun_prop)).pow r.1)).mul
      ((hR.mul (by fun_prop)).pow r.2)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) U := (contDiffOn_const.mul
    ((contDiffOn_const.sub (contDiffOn_fst.mul (by fun_prop))).pow 2)).mul (((hev g).mul
      ((((hR.pow 3).mul (by fun_prop)).mul (by fun_prop)).sub (hR.mul (by fun_prop)))).sub
      ((hev f).mul ((((hR.pow 3).mul (by fun_prop)).mul (by fun_prop)).add
        (hR.mul (by fun_prop)))))
  refine (hF.parametric_intervalIntegral (μ := volume) isOpen_Ioo).congr fun h hh ↦ ?_
  have hR_eq θ : R (h, θ) = s2StarRadius h θ := (s2StarRadius_apply h θ).symm
  have hev_eq q θ : ev q (h, θ) = evalTwo q (s2StarOrbit h θ) := by
    rw [evalTwo_eq_sum le_rfl]; simp [ev, hR_eq, s2StarOrbit_apply, Dynamics.polarCoord_def]
  rw [abelianIntegral_def]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [integratingFactorMu_s2StarOrbit_eq hh θ, (hasDerivAt_s2StarOrbit_fst hh θ).deriv,
    (hasDerivAt_s2StarOrbit_snd hh θ).deriv, ← hev_eq f, ← hev_eq g]; simp only [F, hR_eq]

/-- Total vanishing order bound for `abelianIntegral f g` on `(0, 1)` (`main.tex:199`):
at most `4 * ((n + 1) / 2) + 1` counted with multiplicity. -/
theorem abelianIntegral_vanishing_order_sum_le {n : ℕ} (hn : 1 ≤ n)
    {f g : MvPolynomial (Fin 2) ℝ} (hf : f.totalDegree ≤ n) (hg : g.totalDegree ≤ n)
    (hI : ∃ h ∈ Ioo (0 : ℝ) 1, abelianIntegral f g h ≠ 0)
    (S : Finset ℝ) (hS : (S : Set ℝ) ⊆ Ioo (0 : ℝ) 1) (m : ℝ → ℕ)
    (hm : ∀ x ∈ S, 1 ≤ m x ∧ HasVanishingOrderAt (abelianIntegral f g) x (m x)) :
    ∑ x ∈ S, m x ≤ 4 * ((n + 1) / 2) + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hSne; · simp
  set M := (n + 1) / 2; let mt x := min (m x) (4 * M + 2)
  have hI1_cd : ContDiffOn ℝ ∞ (i1Fun f g) (Ioo (0 : ℝ) 1) :=
    ((contDiffOn_abelianIntegral f g).div (contDiffOn_id.pow 2)
      fun h hh ↦ pow_ne_zero 2 hh.1.ne').congr fun h _ ↦ i1Fun_def f g h
  have hI1_at {y} (hy : y ∈ Ioo (0 : ℝ) 1) (k : ℕ) : ContDiffAt ℝ k (i1Fun f g) y :=
    (hI1_cd.of_le (coe_nat_le_infty k)).contDiffAt (isOpen_Ioo.mem_nhds hy)
  have hI1_van x (hx : x ∈ S) : HasVanishingOrderAt (i1Fun f g) x (mt x) :=
    (hasVanishingOrderAt_mul_left_iff_of_ne_zero (w := fun y ↦ y ^ 2) (f₂ := i1Fun f g)
      (by filter_upwards [isOpen_Ioo.mem_nhds (hS hx)] with y hy
          rw [i1Fun_def, mul_div_cancel₀ _ (pow_ne_zero 2 hy.1.ne')])
      (contDiffAt_id.pow 2) (hI1_at (hS hx) (mt x)) (pow_ne_zero 2 (hS hx).1.ne')
      le_rfl).mp ((hm x hx).2.mono (min_le_left _ _))
  have hmt_le : ∑ x ∈ S, mt x ≤ 4 * M + 1 := by
    rcases eq_or_lt_of_le (by omega : 1 ≤ M) with hM1 | hM2
    · obtain ⟨c₀, c₁, hc⟩ := jNIntegral_one_eq_2_6 f g; let P := C c₁ * X + C c₀
      have hi1_eq y (hy : y ∈ Ioo (0 : ℝ) 1) : P.eval y = y * i1Fun f g y := by
        rw [i1Fun_eq_sum_jNIntegral hf hg hy, cDeltaRepaired_eq_zero_of_le_two (by omega),
          sub_zero, show (n + 1) / 2 = 1 by omega, Finset.Icc_self, sum_singleton, hc y hy]
        simp [P]; field_simp [hy.1.ne']; ring
      have hP0 : P ≠ 0 := fun h0 ↦ let ⟨h₀, hh₀, hne⟩ := hI; hne <| by
        simpa [h0, i1Fun_def, hh₀.1.ne'] using hi1_eq h₀ hh₀
      exact (Papers.arxiv_2503_09014.Polynomial.sum_hasVanishingOrderAt_le_natDegree hP0 S
        fun x hx ↦ (hasVanishingOrderAt_mul_left_iff_of_ne_zero
          (by filter_upwards [isOpen_Ioo.mem_nhds (hS hx)] with y hy; exact hi1_eq y hy)
          contDiff_id.contDiffAt (hI1_at (hS hx) (mt x)) (hS hx).1.ne' le_rfl).mpr
          (hI1_van x hx)).trans (((natDegree_add_le _ _).trans <| max_le
            ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp)).trans (by omega))
    · obtain ⟨T, m', hT, hm', hrolle⟩ := iteratedRolle_multiplicity_bound (N := 4 * M + 1)
        (by omega) isOpen_Ioo Subset.rfl (hI1_cd.of_le (coe_nat_le_infty _)) hSne hS mt
        fun x hx ↦ ⟨le_min (hm x hx).1 (by omega), min_le_right _ _, hI1_van x hx⟩
      obtain ⟨φ, ψ, hφ, hψ, hderiv⟩ := deriv_i1Fun_repaired (by omega : 2 ≤ M) hf hg
      have hne : φ ≠ 0 ∨ ψ ≠ 0 := by
        by_contra h0; push Not at h0; obtain ⟨x₀, hx₀⟩ := hSne; obtain ⟨h₀, hh₀, hne0⟩ := hI
        have hc := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (hI1_cd.differentiableOn (by simp))
          (fun y hy ↦ by simp [hderiv y hy, h0.1, h0.2]) (hS hx₀) hh₀
        rw [(hI1_van x₀ hx₀).apply_eq_zero (le_min (hm x₀ hx₀).1 (by omega)), eq_comm, i1Fun_def,
          div_eq_zero_iff] at hc; exact hne0 (hc.resolve_right (pow_ne_zero 2 hh₀.1.ne'))
      have hrad_van x (hx : x ∈ T) : HasVanishingOrderAt
          (fun y ↦ φ.eval y + ψ.eval y * Real.sqrt (1 - y ^ 2)) x (m' x) :=
        have hx1h : 0 < 1 - x ^ 2 := by nlinarith [(hT hx).1, (hT hx).2]
        have hcx : ContDiffAt ℝ (m' x) (fun y : ℝ ↦ 1 - y ^ 2) x := by fun_prop
        (hasVanishingOrderAt_mul_left_iff_of_ne_zero
          (w := fun y ↦ (y ^ 3)⁻¹ * (1 - y ^ 2) ^ ((3 : ℝ) / 2 - M))
          (f₂ := fun y ↦ φ.eval y + ψ.eval y * Real.sqrt (1 - y ^ 2))
          (by filter_upwards [isOpen_Ioo.mem_nhds (hT hx)] with y hy
              rw [hderiv y hy, zpow_neg_three])
          (((contDiffAt_id.pow 3).inv (pow_ne_zero 3 (hT hx).1.ne')).mul
            (hcx.rpow contDiffAt_const hx1h.ne'))
          ((φ.contDiff_aeval (𝕜 := ℝ) (m' x)).contDiffAt.add
            ((ψ.contDiff_aeval (𝕜 := ℝ) (m' x)).contDiffAt.mul (hcx.sqrt hx1h.ne')))
          (mul_ne_zero (inv_ne_zero (pow_ne_zero 3 (hT hx).1.ne'))
            (Real.rpow_pos_of_pos hx1h _).ne') le_rfl).mp (hm' x hx).2.2
      exact hrolle.trans ((Nat.add_le_add_left ((polynomial_radical_vanishing_order_sum_le hne T
        (hT.trans (Ioo_subset_Ioo (by norm_num) le_rfl)) m' hrad_van).trans
        (by omega : 2 * max φ.natDegree (ψ.natDegree + 1) ≤ 4 * M)) 1).trans (by omega))
  exact (Finset.sum_le_sum fun x hx ↦ by
    have := (single_le_sum (fun _ _ ↦ Nat.zero_le _) hx).trans hmt_le; dsimp [mt] at this ⊢
    omega).trans hmt_le

/-- Distinct-zero count bound for `abelianIntegral f g` on `(0, 1)` (`main.tex:199`). -/
theorem abelianIntegral_zero_count_le {n : ℕ} (hn : 1 ≤ n) {f g : MvPolynomial (Fin 2) ℝ}
    (hf : f.totalDegree ≤ n) (hg : g.totalDegree ≤ n)
    (hI : ∃ h ∈ Ioo (0 : ℝ) 1, abelianIntegral f g h ≠ 0)
    (S : Finset ℝ) (hS : (S : Set ℝ) ⊆ Ioo (0 : ℝ) 1)
    (hzero : ∀ x ∈ S, abelianIntegral f g x = 0) : S.card ≤ 4 * ((n + 1) / 2) + 1 :=
  (Finset.card_eq_sum_ones S ▸ abelianIntegral_vanishing_order_sum_le hn hf hg hI S hS (fun _ ↦ 1)
    fun x hx ↦ ⟨le_rfl, (hasVanishingOrderAt_iff).mpr fun j hj ↦ by
      rw [Nat.lt_one_iff.mp hj, iteratedDeriv_zero, hzero x hx]⟩)

/-- Explicit non-vacuity witness: `I(h) = -2π h` for `f = 0`, `g = MvPolynomial.X 1`. -/
theorem abelianIntegral_zero_X_one : ∀ h ∈ Ioo (0 : ℝ) 1,
    abelianIntegral 0 (MvPolynomial.X 1) h = -2 * Real.pi * h := abelianIntegral_zero_X_one_aux

end

end Papers.arxiv_2503_09014

end
