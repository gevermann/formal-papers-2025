module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tseganesh Getachew Gebrehana, Hunduma
   Legesse Geleta, "Bounded Composition Operators on Hilbert Space of Complex-Valued Harmonic
   Functions", arXiv:2503.10162 (v1), https://arxiv.org/abs/2503.10162. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10162.Defs

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.PSeries

/-!
# Self-Map Necessary Condition and Non-Isometric Affine Symbols on $H_h^2(\mathbb{D})$

Formalizes Theorem 3.2 and Example 3.3 of Gebrehana and Geleta
(`arXiv:2503.10162v1`, `main.tex:266-292`) under standard Lean axioms: every holomorphic symbol
generating a bounded composition operator on $H_h^2(\mathbb{D})$ maps $\mathbb{D}$ into itself,
while interior affine symbols $\phi(z) = a z + b$ ($|a| < 1$, $|b| \le 1 - |a|$) induce bounded
non-isometric composition operators (with boundary counterexamples at $(a, b) = (1, 0)$ and
$(0, 1)$).

## Main declarations

* `Papers.arxiv_2503_10162.harmonicSeriesPartial`,
  `norm_le_one_of_differentiableOn_of_compOp_monomial`,
  `mapsTo_ball_of_differentiableOn_of_compOp`,
  `mapsTo_ball_of_compOp_reproducingKernel`,
  `compOp_eval_poly`, `compOp_eval_reproducingKernel`: Theorem 3.2, every analytic symbol
  $\phi$ on $\mathbb{D}$ whose composition operator acts boundedly on $H_h^2(\mathbb{D})$ maps
  $\mathbb{D}$ into $\mathbb{D}$.
* `Papers.arxiv_2503_10162.differentiableOn_affine`, `mapsTo_affine_of_norm_lt`,
  `mapsTo_affine_of_pos`, `norm_compOp_affine_basis_one_sq`, `not_isometry_compOp_affine`,
  `isometry_compOp_affine_one_zero`, `not_mapsTo_affine_zero_one`,
  `not_isometry_compOp_affine_half_quarter`: Example 3.3 for affine symbols $\phi(z) = a z + b$,
  its boundary counterexamples, and a concrete interior witness.

## Source correspondence

In `main.tex` (`arXiv:2503.10162v1`):
- Theorem 3.2 (`main.tex:266-288`): `harmonicSeriesPartial`,
  `norm_le_one_of_differentiableOn_of_compOp_monomial`,
  `mapsTo_ball_of_differentiableOn_of_compOp`,
  `mapsTo_ball_of_compOp_reproducingKernel`,
  `compOp_eval_poly`, `compOp_eval_reproducingKernel`.
- Example 3.3 (`main.tex:290-292`): `differentiableOn_affine`, `mapsTo_affine_of_norm_lt`,
  `mapsTo_affine_of_pos`, `norm_compOp_affine_basis_one_sq`, `not_isometry_compOp_affine`,
  `isometry_compOp_affine_one_zero`, `not_mapsTo_affine_zero_one`,
  `not_isometry_compOp_affine_half_quarter`.

## Formalization notes

In Example 3.3 (`main.tex:290-292`), the conditions $|a| \le 1$ and $|b| \le 1 - |a|$ include
$a = 1, b = 0$ (where $\phi(z) = z$ induces the identity isometry) and $a = 0, b = 1$ (where
$\phi(z) = 1 \notin \mathbb{D}$ is not a self-map of $\mathbb{D}$); moreover, for $|a| < 1$ and
$|b| \le 1 - |a|$ with $\phi(\mathbb{D}) \subseteq \mathbb{D}$ (i.e., $|b| < 1 - |a|$, or
$|b| = 1 - |a|$ with $0 < |a|$), $C_\phi f$ does belong to $H_h^2(\mathbb{D})$ and fails to be
an isometry.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_10162

open Complex Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate Real

private lemma hardySpace_eq_of_eqOn_diskFunction {x y : TauCeti.HardySpace}
    (h : Set.EqOn x.diskFunction y.diskFunction (Metric.ball (0 : ℂ) 1)) : x = y := by
  refine sub_eq_zero.mp ((TauCeti.HardySpace.eqOn_diskFunction_zero_iff _).mp fun z hz ↦ ?_)
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [sub_eq_add_neg, ← neg_one_smul ℂ y,
    TauCeti.HardySpace.diskFunction_add _ _ hz1,
    TauCeti.HardySpace.diskFunction_smul]
  simp [h hz]

/-! ### 1. Theorem 3.2: Bounded Composition Operators Induce Self-Maps of $\mathbb{D}$ -/

/-- Partial-sum test function $f_{c, N}(z) = \sum_{n=0}^{N-1} \frac{\bar{c}^n}{n + 1} z^n$ in
$H_h^2(\mathbb{D})$ used in Theorem 3.2. -/
def harmonicSeriesPartial (c : ℂ) (N : ℕ) : HarmonicHardySpace :=
  ofPair (∑ n ∈ Finset.range N, (((n + 1 : ℂ)⁻¹ * (starRingEnd ℂ c) ^ n)) • TauCeti.hardyBasis n) 0

theorem harmonicSeriesPartial_def (c : ℂ) (N : ℕ) :
    harmonicSeriesPartial c N =
      ofPair (∑ n ∈ Finset.range N,
        (((n + 1 : ℂ)⁻¹ * (starRingEnd ℂ c) ^ n)) • TauCeti.hardyBasis n) 0 := by
  simp only [harmonicSeriesPartial]

@[simp]
theorem harmonicSeriesPartial_apply (c : ℂ) (N : ℕ) :
    harmonicSeriesPartial c N =
      ofPair (∑ n ∈ Finset.range N,
        (((n + 1 : ℂ)⁻¹ * (starRingEnd ℂ c) ^ n)) • TauCeti.hardyBasis n) 0 := by
  simp only [harmonicSeriesPartial]

private lemma norm_sum_range_orthonormal_sq (a : ℕ → ℂ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, a n • TauCeti.hardyBasis n‖ ^ 2 =
      ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have horth : ⟪∑ n ∈ Finset.range N, a n • TauCeti.hardyBasis n,
        a N • TauCeti.hardyBasis N⟫_ℂ = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hne : n ≠ N := Nat.ne_of_lt (Finset.mem_range.mp hn)
      rw [inner_smul_left, inner_smul_right, TauCeti.hardyBasis.orthonormal.2 hne]
      simp
    rw [Finset.sum_range_succ, norm_add_sq (𝕜 := ℂ), horth, ih, Finset.sum_range_succ, norm_smul,
      TauCeti.hardyBasis.orthonormal.1 N, mul_one]
    simp

private lemma norm_harmonicSeriesPartial_sq {c : ℂ} (hc : ‖c‖ = 1) (N : ℕ) :
    ‖harmonicSeriesPartial c N‖ ^ 2 = ∑ n ∈ Finset.range N, ((n + 1 : ℝ)⁻¹) ^ 2 := by
  rw [harmonicSeriesPartial_apply, norm_sq_eq, holoPart_ofPair, antiHoloPart_ofPair]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [norm_sum_range_orthonormal_sq]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_conj, hc, one_pow, mul_one]
  congr 2
  exact_mod_cast Complex.norm_natCast (n + 1)

private lemma real_pow_unbounded_of_one_lt {r : ℝ} (hr : 1 < r) (C : ℝ) :
    ∃ n : ℕ, C < r ^ n := by
  let δ : ℝ := r - 1
  have hδ : 0 < δ := sub_pos.mpr hr
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * δ ≤ r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hr0 : 0 ≤ r := by linarith
      calc 1 + ((n + 1 : ℕ) : ℝ) * δ
          = (1 + (n : ℝ) * δ) + δ := by push_cast; ring
        _ ≤ (1 + (n : ℝ) * δ) * r := by
            nlinarith [show (0 : ℝ) ≤ (n : ℝ) * δ by positivity]
        _ ≤ r ^ n * r := mul_le_mul_of_nonneg_right ih hr0
        _ = r ^ (n + 1) := (pow_succ r n).symm
  obtain ⟨n, hn⟩ := exists_nat_gt ((max C 0) / δ)
  refine ⟨n, ?_⟩
  have hn' : max C 0 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
  have hC : C ≤ max C 0 := le_max_left C 0
  linarith [hbern n]

/-- First step of Theorem 3.2: if a bounded linear operator $T$ on $H_h^2(\mathbb{D})$ acts as
composition by $\phi$ on all monomials $e_n(z) = z^n$, then $|\phi(z)| \le 1$ for all
$z \in \mathbb{D}$. -/
theorem norm_le_one_of_differentiableOn_of_compOp_monomial
    (T : HarmonicHardySpace →L[ℂ] HarmonicHardySpace) {φ : ℂ → ℂ}
    (hT_mono : ∀ (n : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
      eval (T (ofPair (TauCeti.hardyBasis n) 0)) z = φ z ^ n)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖φ z‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  let C : ℝ := Real.sqrt 2 * (‖T‖ / Real.sqrt (1 - ‖z‖ ^ 2))
  obtain ⟨n, hn⟩ := real_pow_unbounded_of_one_lt hgt C
  have hen_norm : ‖ofPair (TauCeti.hardyBasis n) 0‖ = 1 := by
    have hsq : ‖ofPair (TauCeti.hardyBasis n) 0‖ ^ 2 = 1 := by
      simp [norm_sq_eq, TauCeti.hardyBasis.orthonormal.1 n]
    nlinarith [norm_nonneg (ofPair (TauCeti.hardyBasis n) 0),
      sq_nonneg (1 - ‖ofPair (TauCeti.hardyBasis n) 0‖)]
  have hbound : ‖φ z‖ ^ n ≤ C := by
    calc ‖φ z‖ ^ n
        = ‖φ z ^ n‖ := (norm_pow (φ z) n).symm
      _ = ‖eval (T (ofPair (TauCeti.hardyBasis n) 0)) z‖ := by rw [hT_mono n z hz]
      _ ≤ Real.sqrt 2 * (‖T (ofPair (TauCeti.hardyBasis n) 0)‖ / Real.sqrt (1 - ‖z‖ ^ 2)) :=
          norm_eval_le _ hz
      _ ≤ Real.sqrt 2 * ((‖T‖ * ‖ofPair (TauCeti.hardyBasis n) 0‖) / Real.sqrt (1 - ‖z‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (T.le_opNorm _) (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _)
      _ = C := by simp [C, hen_norm]
  linarith

/-- Theorem 3.2 (`main.tex:266-288`): if $\phi$ is analytic on $\mathbb{D}$ and there is a
bounded linear operator $T$ on $H_h^2(\mathbb{D})$ acting as composition by $\phi$ on
holomorphic polynomials, then $\phi$ maps $\mathbb{D}$ into $\mathbb{D}$. -/
theorem mapsTo_ball_of_differentiableOn_of_compOp
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (T : HarmonicHardySpace →L[ℂ] HarmonicHardySpace)
    (hT_poly : ∀ (c : ℕ → ℂ) (N : ℕ) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      eval (T (ofPair (∑ n ∈ Finset.range N, c n • TauCeti.hardyBasis n) 0)) z =
        ∑ n ∈ Finset.range N, c n * φ z ^ n) :
    Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  have hT_mono : ∀ (n : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
      eval (T (ofPair (TauCeti.hardyBasis n) 0)) z = φ z ^ n := by
    intro n z hz
    have h := hT_poly (fun k ↦ if k = n then (1 : ℂ) else 0) (n + 1) hz
    have hsum1 : (∑ k ∈ Finset.range (n + 1),
        (if k = n then (1 : ℂ) else 0) • TauCeti.hardyBasis k) = TauCeti.hardyBasis n := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn; simp [hkn]
      · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
    have hsum2 : (∑ k ∈ Finset.range (n + 1),
        (if k = n then (1 : ℂ) else 0) * φ z ^ k) = φ z ^ n := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn; simp [hkn]
      · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
    rwa [hsum1, hsum2] at h
  intro z₀ hz₀
  have hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ ≤ 1 := fun z hz ↦
    norm_le_one_of_differentiableOn_of_compOp_monomial T hT_mono hz
  by_contra hnot
  rw [mem_ball_zero_iff] at hnot
  push Not at hnot
  have hz₀_norm : ‖φ z₀‖ = 1 := le_antisymm (hle z₀ hz₀) hnot
  have hmax : IsMaxOn (norm ∘ φ) (Metric.ball (0 : ℂ) 1) z₀ := fun z hz ↦ by
    dsimp only [Function.comp_apply]
    rw [hz₀_norm]
    exact hle z hz
  have hconst : Set.EqOn φ (Function.const ℂ (φ z₀)) (Metric.ball (0 : ℂ) 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected Metric.isOpen_ball hφ hz₀ hmax
  let c : ℂ := φ z₀
  have hc : ‖c‖ = 1 := hz₀_norm
  have hφ0 : φ 0 = c := hconst (Metric.mem_ball_self zero_lt_one)
  have hsum2 : Summable fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) ^ 2 := by
    have hp : Summable fun n : ℕ ↦ (((n : ℝ) ^ (2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have hshift : Summable fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
      (summable_nat_add_iff 1).mpr hp
    refine hshift.congr fun n ↦ ?_
    rw [Real.rpow_two, inv_pow]
    push_cast
    rfl
  let B : ℝ := ∑' n : ℕ, ((n + 1 : ℝ)⁻¹) ^ 2
  have hB_nonneg : 0 ≤ B := tsum_nonneg fun _ ↦ sq_nonneg _
  have hharm_bound : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ((n + 1 : ℝ)⁻¹) ≤ Real.sqrt 2 * ‖T‖ * Real.sqrt B := by
    intro N
    have heval_eq : eval (T (harmonicSeriesPartial c N)) 0 =
        ∑ n ∈ Finset.range N, ((n + 1 : ℂ)⁻¹) := by
      rw [harmonicSeriesPartial_apply,
        hT_poly (fun n ↦ (n + 1 : ℂ)⁻¹ * (starRingEnd ℂ c) ^ n) N
          (Metric.mem_ball_self zero_lt_one), hφ0]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hcc : starRingEnd ℂ c * c = 1 := by
        rw [Complex.conj_mul', hc]
        norm_num
      calc ((n + 1 : ℂ)⁻¹ * (starRingEnd ℂ c) ^ n) * c ^ n
          = (n + 1 : ℂ)⁻¹ * (starRingEnd ℂ c * c) ^ n := by rw [mul_pow]; ring
        _ = (n + 1 : ℂ)⁻¹ := by rw [hcc, one_pow, mul_one]
    have heval_norm : ‖eval (T (harmonicSeriesPartial c N)) 0‖ =
        ∑ n ∈ Finset.range N, ((n + 1 : ℝ)⁻¹) := by
      rw [heval_eq]
      have hcast : (∑ n ∈ Finset.range N, ((n + 1 : ℂ)⁻¹)) =
          ((∑ n ∈ Finset.range N, ((n + 1 : ℝ)⁻¹) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    have hfN_norm : ‖harmonicSeriesPartial c N‖ ≤ Real.sqrt B := by
      have hsq : ‖harmonicSeriesPartial c N‖ ^ 2 ≤ (Real.sqrt B) ^ 2 := by
        rw [norm_harmonicSeriesPartial_sq hc N, Real.sq_sqrt hB_nonneg]
        exact hsum2.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
      nlinarith [norm_nonneg (harmonicSeriesPartial c N), Real.sqrt_nonneg B,
        sq_nonneg (Real.sqrt B - ‖harmonicSeriesPartial c N‖)]
    calc ∑ n ∈ Finset.range N, ((n + 1 : ℝ)⁻¹)
        = ‖eval (T (harmonicSeriesPartial c N)) 0‖ := heval_norm.symm
      _ ≤ Real.sqrt 2 * (‖T (harmonicSeriesPartial c N)‖ /
            Real.sqrt (1 - ‖(0 : ℂ)‖ ^ 2)) :=
          norm_eval_le _ (Metric.mem_ball_self zero_lt_one)
      _ = Real.sqrt 2 * ‖T (harmonicSeriesPartial c N)‖ := by simp
      _ ≤ Real.sqrt 2 * (‖T‖ * ‖harmonicSeriesPartial c N‖) :=
          mul_le_mul_of_nonneg_left (T.le_opNorm _) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt 2 * (‖T‖ * Real.sqrt B) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hfN_norm (norm_nonneg T))
            (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * ‖T‖ * Real.sqrt B := by ring
  have hsummable_harm : Summable fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hharm_bound
  have hsummable_nat : Summable fun n : ℕ ↦ (n : ℝ)⁻¹ := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa [Nat.cast_add, Nat.cast_one] using hsummable_harm
  exact Real.not_summable_natCast_inv hsummable_nat

/-- Reproducing-kernel proof of the self-map necessary condition: if a bounded linear operator
$T$ on $H_h^2(\mathbb{D})$ satisfies $(T K_\alpha)(z) = (1 - \bar\alpha \phi(z))^{-1} +
(1 - \alpha \overline{\phi(z)})^{-1}$ wherever $1 - \bar\alpha \phi(z) \ne 0$, then
$\phi$ maps $\mathbb{D}$ into $\mathbb{D}$. -/
theorem mapsTo_ball_of_compOp_reproducingKernel
    (T : HarmonicHardySpace →L[ℂ] HarmonicHardySpace) {φ : ℂ → ℂ}
    (hT_rk : ∀ (α : Metric.ball (0 : ℂ) 1) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      1 - starRingEnd ℂ (α : ℂ) * φ z ≠ 0 →
      eval (T (reproducingKernel α)) z =
        (1 - starRingEnd ℂ (α : ℂ) * φ z)⁻¹ + (1 - (α : ℂ) * starRingEnd ℂ (φ z))⁻¹) :
    Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  intro z₀ hz₀
  by_contra hnot
  rw [mem_ball_zero_iff] at hnot
  push Not at hnot
  have hφ_ne : φ z₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hconj_ne : starRingEnd ℂ (φ z₀) ≠ 0 := (map_ne_zero _).mpr hφ_ne
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have h1z₀ : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
  let C : ℝ := ‖T‖ / Real.sqrt (1 - ‖z₀‖ ^ 2)
  have hC_nn : 0 ≤ C := div_nonneg (norm_nonneg T) (Real.sqrt_nonneg _)
  let r : ℝ := max (1 / 2) (1 - ((2 * (C + 1)) ^ 2)⁻¹)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr_lt : r < 1 := by
    refine max_lt (by norm_num) ?_
    have hpos : 0 < ((2 * (C + 1)) ^ 2)⁻¹ := by positivity
    linarith
  have h1r_le : 1 - r ≤ ((2 * (C + 1)) ^ 2)⁻¹ := by
    have : 1 - ((2 * (C + 1)) ^ 2)⁻¹ ≤ r := le_max_right _ _
    linarith
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  let αc : ℂ := (r : ℂ) * (starRingEnd ℂ (φ z₀))⁻¹
  have hα_norm_le : ‖αc‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_inv, Complex.norm_conj]
    exact mul_le_of_le_one_right hr_pos.le (inv_le_one_of_one_le₀ hnot)
  have hα_mem : αc ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt hα_norm_le hr_lt
  let α : Metric.ball (0 : ℂ) 1 := ⟨αc, hα_mem⟩
  have hconj_α : starRingEnd ℂ αc * φ z₀ = (r : ℂ) := by
    dsimp only [αc]
    rw [map_mul, Complex.conj_ofReal, map_inv₀, RingHomCompTriple.comp_apply,
      RingHom.id_apply, mul_assoc, inv_mul_cancel₀ hφ_ne, mul_one]
  have hα_conj : αc * starRingEnd ℂ (φ z₀) = (r : ℂ) := by
    dsimp only [αc]
    rw [mul_assoc, inv_mul_cancel₀ hconj_ne, mul_one]
  have hden_ne : 1 - starRingEnd ℂ (α : ℂ) * φ z₀ ≠ 0 := by
    change 1 - starRingEnd ℂ αc * φ z₀ ≠ 0
    rw [hconj_α]
    exact_mod_cast h1r_pos.ne'
  have heval_rk : eval (T (reproducingKernel α)) z₀ = 2 * ((1 - (r : ℂ))⁻¹) := by
    rw [hT_rk α hz₀ hden_ne]
    change (1 - starRingEnd ℂ αc * φ z₀)⁻¹ + (1 - αc * starRingEnd ℂ (φ z₀))⁻¹ = _
    rw [hconj_α, hα_conj, two_mul]
  have hnorm_lhs : ‖eval (T (reproducingKernel α)) z₀‖ = 2 / (1 - r) := by
    rw [heval_rk, norm_mul, Complex.norm_ofNat, norm_inv, div_eq_mul_inv]
    congr 2
    rw [show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg h1r_pos.le]
  have h1α_pos : 0 < 1 - ‖(α : ℂ)‖ ^ 2 := by
    have := mem_ball_zero_iff.mp α.property
    nlinarith [norm_nonneg (α : ℂ)]
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have h1r2_le : 1 - r ^ 2 ≤ 1 - ‖(α : ℂ)‖ ^ 2 := by
    have hsq : ‖(α : ℂ)‖ ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hα_norm_le 2
    linarith
  have hupper : ‖eval (T (reproducingKernel α)) z₀‖ ≤ 2 * C / Real.sqrt (1 - r ^ 2) := by
    calc ‖eval (T (reproducingKernel α)) z₀‖
        ≤ Real.sqrt 2 * (‖T (reproducingKernel α)‖ / Real.sqrt (1 - ‖z₀‖ ^ 2)) :=
          norm_eval_le _ hz₀
      _ ≤ Real.sqrt 2 * ((‖T‖ * ‖reproducingKernel α‖) / Real.sqrt (1 - ‖z₀‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (T.le_opNorm _) (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * (C * (Real.sqrt 2 / Real.sqrt (1 - ‖(α : ℂ)‖ ^ 2))) := by
          rw [norm_reproducingKernel]
          dsimp only [C]
          ring
      _ = 2 * C / Real.sqrt (1 - ‖(α : ℂ)‖ ^ 2) := by
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          calc Real.sqrt 2 * (C * (Real.sqrt 2 / Real.sqrt (1 - ‖(α : ℂ)‖ ^ 2)))
              = (Real.sqrt 2 * Real.sqrt 2) * C / Real.sqrt (1 - ‖(α : ℂ)‖ ^ 2) := by ring
            _ = 2 * C / Real.sqrt (1 - ‖(α : ℂ)‖ ^ 2) := by rw [hsq2]
      _ ≤ 2 * C / Real.sqrt (1 - r ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr h1r2_pos)
            (Real.sqrt_le_sqrt h1r2_le)
  rw [hnorm_lhs, div_le_div_iff₀ h1r_pos (Real.sqrt_pos.mpr h1r2_pos)] at hupper
  have hsqrt_ge : Real.sqrt (1 - r) ≤ Real.sqrt (1 - r ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    nlinarith
  have hmul_le : 2 * Real.sqrt (1 - r) ≤ 2 * C * (1 - r) := by linarith
  have hstep : Real.sqrt (1 - r) ≤ C * (Real.sqrt (1 - r) * Real.sqrt (1 - r)) := by
    rw [Real.mul_self_sqrt h1r_pos.le]
    linarith
  have hdiv : 1 ≤ C * Real.sqrt (1 - r) := by
    have hpos_rt : 0 < Real.sqrt (1 - r) := Real.sqrt_pos.mpr h1r_pos
    nlinarith [mul_le_mul_of_nonneg_left hstep (inv_pos.mpr hpos_rt).le,
      inv_mul_cancel₀ hpos_rt.ne']
  have hrt_le : Real.sqrt (1 - r) ≤ (2 * (C + 1))⁻¹ := by
    calc Real.sqrt (1 - r)
        ≤ Real.sqrt (((2 * (C + 1)) ^ 2)⁻¹) := Real.sqrt_le_sqrt h1r_le
      _ = (2 * (C + 1))⁻¹ := by
          rw [Real.sqrt_inv, Real.sqrt_sq (by positivity)]
  have hcontra : C * Real.sqrt (1 - r) ≤ 1 / 2 := by
    calc C * Real.sqrt (1 - r)
        ≤ C * (2 * (C + 1))⁻¹ := mul_le_mul_of_nonneg_left hrt_le hC_nn
      _ ≤ (C + 1) * (2 * (C + 1))⁻¹ := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [show C + 1 ≠ 0 by linarith]
  linarith

/-- Every `compOp` satisfies the polynomial evaluation hypothesis of
`mapsTo_ball_of_differentiableOn_of_compOp`. -/
theorem compOp_eval_poly {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (c : ℕ → ℂ) (N : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    eval (compOp hφ hmaps (ofPair (∑ n ∈ Finset.range N, c n • TauCeti.hardyBasis n) 0)) z =
      ∑ n ∈ Finset.range N, c n * φ z ^ n := by
  rw [eval_compOp hφ hmaps _ hz, eval_ofPair, TauCeti.HardySpace.diskFunction_zero,
    map_zero, add_zero]
  have hφz : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hmaps hz)
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      TauCeti.HardySpace.diskFunction_add _ _ hφz, ih,
      TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis]

/-- Every `compOp` satisfies the reproducing-kernel evaluation hypothesis of
`mapsTo_ball_of_compOp_reproducingKernel`. -/
theorem compOp_eval_reproducingKernel {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (α : Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    eval (compOp hφ hmaps (reproducingKernel α)) z =
      (1 - starRingEnd ℂ (α : ℂ) * φ z)⁻¹ + (1 - (α : ℂ) * starRingEnd ℂ (φ z))⁻¹ := by
  rw [eval_compOp hφ hmaps _ hz, eval_reproducingKernel α (hmaps hz)]

/-! ### 2. Example 3.3: Non-Isometric Affine Composition Operators -/

/-- The affine map $\phi(z) = a z + b$ is complex-differentiable on $\mathbb{D}$. -/
theorem differentiableOn_affine (a b : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ a * z + b) (Metric.ball (0 : ℂ) 1) :=
  (((differentiable_const a).mul differentiable_id).add (differentiable_const b)).differentiableOn

/-- If $|b| < 1 - |a|$, then $\phi(z) = a z + b$ maps $\mathbb{D}$ into itself. -/
theorem mapsTo_affine_of_norm_lt {a b : ℂ} (hb : ‖b‖ < 1 - ‖a‖) :
    Set.MapsTo (fun z : ℂ ↦ a * z + b) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz ⊢
  have hmul : ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hz.le (norm_nonneg a)
  calc ‖a * z + b‖
      ≤ ‖a * z‖ + ‖b‖ := norm_add_le _ _
    _ = ‖a‖ * ‖z‖ + ‖b‖ := by rw [norm_mul]
    _ < 1 := by linarith

/-- If $0 < |a|$ and $|b| \le 1 - |a|$, then $\phi(z) = a z + b$ maps $\mathbb{D}$ into
itself. -/
theorem mapsTo_affine_of_pos {a b : ℂ} (ha0 : 0 < ‖a‖) (hb : ‖b‖ ≤ 1 - ‖a‖) :
    Set.MapsTo (fun z : ℂ ↦ a * z + b) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz ⊢
  have hmul : ‖a‖ * ‖z‖ < ‖a‖ * 1 := mul_lt_mul_of_pos_left hz ha0
  calc ‖a * z + b‖
      ≤ ‖a * z‖ + ‖b‖ := norm_add_le _ _
    _ = ‖a‖ * ‖z‖ + ‖b‖ := by rw [norm_mul]
    _ < 1 := by linarith

/-- For $\phi(z) = a z + b$ mapping $\mathbb{D}$ into $\mathbb{D}$,
$\|C_\phi(e_1)\|_{H_h^2(\mathbb{D})}^2 = |a|^2 + |b|^2$. -/
theorem norm_compOp_affine_basis_one_sq {a b : ℂ}
    (hmaps : Set.MapsTo (fun z : ℂ ↦ a * z + b) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    ‖compOp (differentiableOn_affine a b) hmaps (ofPair (TauCeti.hardyBasis 1) 0)‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hcomp_eq : compHardySpace (differentiableOn_affine a b) hmaps (TauCeti.hardyBasis 1) =
      b • TauCeti.hardyBasis 0 + a • TauCeti.hardyBasis 1 := by
    refine hardySpace_eq_of_eqOn_diskFunction fun z hz ↦ ?_
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [diskFunction_compHardySpace _ _ _ hz,
      TauCeti.HardySpace.diskFunction_hardyBasis,
      TauCeti.HardySpace.diskFunction_add _ _ hz1,
      TauCeti.HardySpace.diskFunction_smul,
      TauCeti.HardySpace.diskFunction_smul,
      TauCeti.HardySpace.diskFunction_hardyBasis,
      TauCeti.HardySpace.diskFunction_hardyBasis]
    simp only [pow_zero, pow_one, mul_one]
    ring
  have horth : ⟪b • TauCeti.hardyBasis 0, a • TauCeti.hardyBasis 1⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right,
      TauCeti.hardyBasis.orthonormal.2 (by decide : (0 : ℕ) ≠ 1)]
    simp
  rw [norm_sq_eq, holoPart_compOp, antiHoloPart_compOp, holoPart_ofPair, antiHoloPart_ofPair,
    map_zero, norm_zero, zero_pow two_ne_zero, add_zero,
    hcomp_eq, norm_add_sq (𝕜 := ℂ), horth]
  simp only [norm_smul, TauCeti.hardyBasis.orthonormal.1 0,
    TauCeti.hardyBasis.orthonormal.1 1, mul_one, map_zero, mul_zero, add_zero]
  ring

/-- Example 3.3 (`main.tex:290-292`): for $\phi(z) = a z + b$ mapping $\mathbb{D}$ into
$\mathbb{D}$ with $|a| < 1$ and $|b| \le 1 - |a|$, $C_\phi$ is not an isometry on
$H_h^2(\mathbb{D})$. -/
theorem not_isometry_compOp_affine {a b : ℂ}
    (hmaps : Set.MapsTo (fun z : ℂ ↦ a * z + b) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1 - ‖a‖) :
    ¬ Isometry (compOp (differentiableOn_affine a b) hmaps) := by
  intro hiso
  have hnorm := (AddMonoidHomClass.isometry_iff_norm _).mp hiso
    (ofPair (TauCeti.hardyBasis 1) 0)
  have hsq : ‖compOp (differentiableOn_affine a b) hmaps (ofPair (TauCeti.hardyBasis 1) 0)‖ ^ 2 =
      ‖ofPair (TauCeti.hardyBasis 1) 0‖ ^ 2 := by rw [hnorm]
  rw [norm_compOp_affine_basis_one_sq hmaps] at hsq
  have hrhs : ‖ofPair (TauCeti.hardyBasis 1) 0‖ ^ 2 = 1 := by
    simp [norm_sq_eq, TauCeti.hardyBasis.orthonormal.1 1]
  rw [hrhs] at hsq
  have hb_lt : ‖b‖ < 1 := by
    have h0 := hmaps (Metric.mem_ball_self zero_lt_one)
    rw [mem_ball_zero_iff] at h0
    simpa using h0
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  have hb0 : 0 ≤ ‖b‖ := norm_nonneg b
  by_cases ha_eq : ‖a‖ = 0
  · nlinarith
  · have ha_pos : 0 < ‖a‖ := lt_of_le_of_ne ha0 (Ne.symm ha_eq)
    have hb2 : ‖b‖ ^ 2 ≤ (1 - ‖a‖) ^ 2 := by nlinarith
    nlinarith

/-- Boundary counterexample to Example 3.3 (`main.tex:290-292`): for $a = 1, b = 0$,
$|a| \le 1$ and $|b| \le 1 - |a|$ hold, $\phi(z) = z$ maps $\mathbb{D}$ into $\mathbb{D}$, and
$C_\phi$ is an isometry. -/
theorem isometry_compOp_affine_one_zero :
    ‖(1 : ℂ)‖ ≤ 1 ∧ ‖(0 : ℂ)‖ ≤ 1 - ‖(1 : ℂ)‖ ∧
      ∃ hmaps : Set.MapsTo (fun z : ℂ ↦ (1 : ℂ) * z + 0)
        (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1),
        Isometry (compOp (differentiableOn_affine 1 0) hmaps) := by
  have hmaps : Set.MapsTo (fun z : ℂ ↦ (1 : ℂ) * z + 0)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    intro z hz; simpa using hz
  refine ⟨by norm_num, by norm_num, hmaps, ?_⟩
  refine AddMonoidHomClass.isometry_of_norm _ fun f ↦ ?_
  have hid : compOp (differentiableOn_affine 1 0) hmaps f = f := by
    apply harmonicHardySpace_ext <;>
      refine hardySpace_eq_of_eqOn_diskFunction fun z hz ↦ ?_
    · simp [holoPart_compOp, diskFunction_compHardySpace _ _ _ hz]
    · simp [antiHoloPart_compOp, diskFunction_compHardySpace _ _ _ hz]
  rw [hid]

/-- Boundary counterexample to Example 3.3 (`main.tex:290-292`): for $a = 0, b = 1$,
$|a| \le 1$ and $|b| \le 1 - |a|$ hold, yet $\phi(z) = 1$ does not map $\mathbb{D}$ into
$\mathbb{D}$. -/
theorem not_mapsTo_affine_zero_one :
    ‖(0 : ℂ)‖ ≤ 1 ∧ ‖(1 : ℂ)‖ ≤ 1 - ‖(0 : ℂ)‖ ∧
      ¬ Set.MapsTo (fun z : ℂ ↦ (0 : ℂ) * z + 1)
        (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  refine ⟨by norm_num, by norm_num, fun hmaps ↦ ?_⟩
  have h0 := hmaps (Metric.mem_ball_self zero_lt_one)
  rw [mem_ball_zero_iff] at h0
  norm_num at h0

/-- Non-vacuity witness for `not_isometry_compOp_affine`: for $a = 1/2$ and $b = 1/4$,
$|a| < 1$, $|b| < 1 - |a|$, $\phi(z) = \frac{1}{2} z + \frac{1}{4}$ maps $\mathbb{D}$ into
$\mathbb{D}$, and $C_\phi$ is not an isometry on $H_h^2(\mathbb{D})$. -/
theorem not_isometry_compOp_affine_half_quarter :
    ∃ hmaps : Set.MapsTo (fun z : ℂ ↦ (1 / 2 : ℂ) * z + (1 / 4 : ℂ))
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1),
      ¬ Isometry (compOp (differentiableOn_affine (1 / 2 : ℂ) (1 / 4 : ℂ)) hmaps) := by
  have ha : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hb_lt : ‖(1 / 4 : ℂ)‖ < 1 - ‖(1 / 2 : ℂ)‖ := by norm_num
  have hmaps : Set.MapsTo (fun z : ℂ ↦ (1 / 2 : ℂ) * z + (1 / 4 : ℂ))
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    mapsTo_affine_of_norm_lt hb_lt
  exact ⟨hmaps, not_isometry_compOp_affine hmaps ha hb_lt.le⟩

end Papers.arxiv_2503_10162
