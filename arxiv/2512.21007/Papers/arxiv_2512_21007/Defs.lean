module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović, Nikola Tuneski,
   "Toeplitz and symmetric Toeplitz determinants for inverse functions of certain classes of
   univalent functions", arXiv:2512.21007 (v1), https://arxiv.org/abs/2512.21007v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SchlichtSubclasses.RootTransform
public import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses
public import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Preliminaries, Toeplitz Determinants, and Inverse Taylor Coefficients

This module formalizes the preliminary characterizations, Hermitian and symmetric Toeplitz
determinant formulas, and inverse Taylor coefficient identities under standard Lean axioms for
Milutin Obradović and Nikola Tuneski, *"Toeplitz and symmetric Toeplitz determinants for inverse
functions of certain classes of univalent functions"* (`arXiv:2512.21007v1`, Section 1), working
directly on `Complex.taylorCoeffZero`, `Complex.IsNormalizedAnalytic`, `Complex.IsSchlicht`,
`Complex.IsNoshiroWarschawski`, `Complex.IsStarlikeUnivalent`, `Complex.IsConvexAnalytic`,
`Matrix.symmToeplitzSubmatrix`, `Complex.taylorSymmToeplitzDet`, and
`Function.invFunOn f (Metric.ball 0 1)`:

* **Subclass differential characterizations**: punctured-disc and removable-singularity `dslope`
  characterizations of the starlike class $\mathcal{S}^\star$ (`Complex.IsStarlikeUnivalent`), and
  equivalence of the convex class $\mathcal{C}$ (`Complex.IsConvexAnalytic`) with pointwise
  positivity $\mathrm{Re}(1 + z f''(z) / f'(z)) > 0$ on `Metric.ball (0 : ℂ) 1` (showing via
  isolated zeros that a critical point of multiplicity $m \ge 1$ forces radial blow-up to
  $-\infty$).
* **Hermitian Toeplitz matrices and determinants**: `toeplitzMatrix f q n` and
  `toeplitzDet f q n` ($T_{q,n}(f)$), Hermitian symmetry and real-valuedness when
  $\mathrm{Im}\,a_n = 0$, and the explicit polynomial formulas for $T_{2,1}(f)$ and $T_{3,1}(f)$.
* **Symmetric Toeplitz determinant specializations**: germ congruence and the explicit formulas
  $T^s_{2,2}(f) = a_2^2 - a_3^2$, $T^s_{2,3}(f) = a_3^2 - a_4^2$,
  $T^s_{3,1}(f) = 1 - 2 a_2^2 + 2 a_2^2 a_3 - a_3^2$ (when $a_1 = 1$), and
  $T^s_{3,2}(f) = (a_2 - a_4)(a_2^2 - 2 a_3^2 + a_2 a_4)$ on `Complex.taylorSymmToeplitzDet`.
* **Holomorphic inverse and inverse Taylor coefficients**: complex differentiability of
  `Function.invFunOn f (Metric.ball 0 1)` on $f(\mathbb{D})$ and on the Koebe disc $B(0, 1/4)$, and
  the inverse Taylor coefficient formulas $A_0 = 0$, $A_1 = 1$, $A_2 = -a_2$,
  $A_3 = -a_3 + 2 a_2^2$, and $A_4 = -a_4 + 5 a_2 a_3 - 5 a_2^3$ for $f \in \mathcal{S}$.

## Main declarations

* `Papers.arxiv_2512_21007.isStarlikeUnivalent_iff_re_pos`,
  `Papers.arxiv_2512_21007.ne_zero_of_isStarlikeUnivalent`,
  `Papers.arxiv_2512_21007.isStarlikeUnivalent_iff_dslope`,
  `Papers.arxiv_2512_21007.isConvexAnalytic_iff_re_pos`: differential characterizations of
  $\mathcal{S}^\star$ and $\mathcal{C}$.
* `Papers.arxiv_2512_21007.toeplitzMatrix`,
  `Papers.arxiv_2512_21007.isHermitian_toeplitzMatrix`,
  `Papers.arxiv_2512_21007.isHermitian_toeplitzMatrix_one`,
  `Papers.arxiv_2512_21007.toeplitzDet`,
  `Papers.arxiv_2512_21007.im_toeplitzDet_eq_zero`,
  `Papers.arxiv_2512_21007.im_toeplitzDet_one_eq_zero`,
  `Papers.arxiv_2512_21007.toeplitzDet_two_one`,
  `Papers.arxiv_2512_21007.re_toeplitzDet_two_one`,
  `Papers.arxiv_2512_21007.toeplitzDet_three_one`,
  `Papers.arxiv_2512_21007.re_toeplitzDet_three_one`: Hermitian Toeplitz matrices and
  determinants $T_{q,n}(f)$.
* `Papers.arxiv_2512_21007.taylorSymmToeplitzDet_congr`,
  `Papers.arxiv_2512_21007.taylorSymmToeplitzDet_two_two`,
  `Papers.arxiv_2512_21007.taylorSymmToeplitzDet_two_three`,
  `Papers.arxiv_2512_21007.taylorSymmToeplitzDet_three_one_of_one`,
  `Papers.arxiv_2512_21007.taylorSymmToeplitzDet_three_two`: symmetric Toeplitz determinant
  specializations on `Complex.taylorSymmToeplitzDet`.
* `Papers.arxiv_2512_21007.differentiableOn_invFunOn_image`,
  `Papers.arxiv_2512_21007.differentiableOn_invFunOn_quarter`,
  `Papers.arxiv_2512_21007.taylorCoeffZero_invFunOn_zero`,
  `Papers.arxiv_2512_21007.taylorCoeffZero_invFunOn_one`,
  `Papers.arxiv_2512_21007.taylorCoeffZero_invFunOn_two`,
  `Papers.arxiv_2512_21007.taylorCoeffZero_invFunOn_three`,
  `Papers.arxiv_2512_21007.taylorCoeffZero_invFunOn_four`: holomorphicity and origin Taylor
  coefficients of $f^{-1}$ for $f \in \mathcal{S}$.

## Source correspondence

In `MONT-2025-6-v1.tex` (Section 1, lines 179–295):

* `\label{eq-1}` and subclass definitions (lines 181–194): `Complex.taylorCoeffZero`,
  `Complex.IsNormalizedAnalytic`, `Complex.IsSchlicht`, `Complex.IsNoshiroWarschawski`,
  `Complex.IsStarlikeUnivalent`, `isStarlikeUnivalent_iff_re_pos`,
  `ne_zero_of_isStarlikeUnivalent`, `isStarlikeUnivalent_iff_dslope`, `Complex.IsConvexAnalytic`,
  `isConvexAnalytic_iff_re_pos`.
* Hermitian Toeplitz determinant definition and `\label{eq-2}`, `\label{eq-3}` (lines 198–236):
  `toeplitzMatrix`, `toeplitzMatrix_def`, `toeplitzMatrix_apply`, `toeplitzMatrix_apply_of_le`,
  `toeplitzMatrix_apply_of_gt`, `toeplitzMatrix_congr`, `isHermitian_toeplitzMatrix`,
  `isHermitian_toeplitzMatrix_one`, `toeplitzDet`, `toeplitzDet_def`, `toeplitzDet_congr`,
  `im_toeplitzDet_eq_zero`, `im_toeplitzDet_one_eq_zero`, `toeplitzDet_two_one`,
  `re_toeplitzDet_two_one`, `toeplitzDet_three_one`, `re_toeplitzDet_three_one`.
* Symmetric Toeplitz determinant definition and `\label{eq-4}` (lines 209–219, 253–261):
  `Matrix.symmToeplitzSubmatrix`, `Complex.taylorSymmToeplitzDet`,
  `taylorSymmToeplitzDet_congr`, `taylorSymmToeplitzDet_two_two`,
  `taylorSymmToeplitzDet_two_three`, `taylorSymmToeplitzDet_three_one_of_one`,
  `taylorSymmToeplitzDet_three_two`.
* Inverse expansion `\label{eq-5}` and inverse coefficient identities `\label{eq-6}`
  (lines 281–294): `differentiableOn_invFunOn_image`, `differentiableOn_invFunOn_quarter`,
  `Complex.IsSchlicht.hasSum_invFunOn_ball_quarter`, `taylorCoeffZero_invFunOn_zero`,
  `taylorCoeffZero_invFunOn_one`, `taylorCoeffZero_invFunOn_two`,
  `taylorCoeffZero_invFunOn_three`, `taylorCoeffZero_invFunOn_four`.

## Formalization Notes

None.
-/

public section

open Complex Filter Function Metric PaperLib Set
open scoped Topology

namespace Papers.arxiv_2512_21007

/-! ### Differential characterizations of the starlike and convex subclasses -/

/-- Punctured-disc analytic characterization of $\mathcal{S}^\star$: a function belongs to
`Complex.IsStarlikeUnivalent` if and only if it belongs to `Complex.IsNormalizedAnalytic` and
satisfies $\mathrm{Re}(z f'(z) / f(z)) > 0$ for all nonzero $z \in B(0, 1)$ (positivity of the real
part automatically precludes $f(z) = 0$). -/
theorem isStarlikeUnivalent_iff_re_pos {f : ℂ → ℂ} :
    Complex.IsStarlikeUnivalent f ↔
      Complex.IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (z * deriv f z / f z).re := by
  rw [Complex.isStarlikeUnivalent_iff_re_mul_deriv_div_pos]
  refine ⟨fun ⟨hf, h⟩ ↦ ⟨hf, fun z hz hz0 ↦ (h z hz hz0).2⟩,
    fun ⟨hf, h⟩ ↦ ⟨hf, fun z hz hz0 ↦ ⟨?_, h z hz hz0⟩⟩⟩
  intro hfz
  have hpos := h z hz hz0
  simp [hfz] at hpos

/-- Every starlike univalent function is nonvanishing away from `0` on `Metric.ball (0 : ℂ) 1`. -/
theorem ne_zero_of_isStarlikeUnivalent {f : ℂ → ℂ} (hf : Complex.IsStarlikeUnivalent f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) : f z ≠ 0 :=
  ((Complex.isStarlikeUnivalent_iff_re_mul_deriv_div_pos.mp hf).2 z hz hz0).1

/-- Removable-singularity characterization of $\mathcal{S}^\star$ across the full open unit disc
via `dslope f 0 z = f(z) / z` (with `dslope f 0 0 = f'(0) = 1`). -/
theorem isStarlikeUnivalent_iff_dslope {f : ℂ → ℂ} :
    Complex.IsStarlikeUnivalent f ↔
      Complex.IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 ∧ 0 < (deriv f z / dslope f 0 z).re := by
  rw [isStarlikeUnivalent_iff_re_pos]
  refine ⟨fun ⟨hf, h⟩ ↦ ⟨hf, fun z hz ↦ ?_⟩, fun ⟨hf, hd⟩ ↦ ⟨hf, fun z hz hz0 ↦ ?_⟩⟩
  · rcases eq_or_ne z 0 with rfl | hz0
    · simp [dslope_same, hf.deriv_zero]
    · have hpos := h z hz hz0
      have hfz : f z ≠ 0 := fun h0 ↦ by simp [h0] at hpos
      have hdsl : dslope f 0 z = z⁻¹ * f z := by
        rw [dslope_of_ne f hz0, slope_def_field, hf.map_zero, sub_zero, sub_zero, inv_mul_eq_div,
          div_eq_inv_mul]
      refine ⟨by rw [hdsl]; exact mul_ne_zero (inv_ne_zero hz0) hfz, ?_⟩
      have hdiv : deriv f z / dslope f 0 z = z * deriv f z / f z := by
        rw [hdsl]; field_simp [hz0, hfz]
      rwa [hdiv]
  · obtain ⟨hd_ne, hd_pos⟩ := hd z hz
    have hdsl : dslope f 0 z = z⁻¹ * f z := by
      rw [dslope_of_ne f hz0, slope_def_field, hf.map_zero, sub_zero, sub_zero, inv_mul_eq_div,
        div_eq_inv_mul]
    have hfz : f z ≠ 0 := fun h0 ↦ hd_ne (by simp [hdsl, h0])
    have hdiv : z * deriv f z / f z = deriv f z / dslope f 0 z := by
      rw [hdsl]; field_simp [hz0, hfz]
    rwa [hdiv]

/-- Equivalence showing that for $f \in \mathcal{A}$, pointwise positivity
$\mathrm{Re}(1 + z f''(z) / f'(z)) > 0$ on `Metric.ball (0 : ℂ) 1` already precludes any critical
point of `f` in `Metric.ball (0 : ℂ) 1` (a zero of `deriv f` of multiplicity $m \ge 1$ at
$z_0 \neq 0$ forces $\mathrm{Re}(1 + z f''(z) / f'(z)) \to -\infty$ radially along
$z(t) = (1 - t) z_0$ as $t \to 0^+$). -/
theorem isConvexAnalytic_iff_re_pos {f : ℂ → ℂ} :
    Complex.IsConvexAnalytic f ↔
      Complex.IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (1 + z * deriv (deriv f) z / deriv f z).re := by
  rw [Complex.isConvexAnalytic_iff]
  refine ⟨fun ⟨hf, _, hre⟩ ↦ ⟨hf, hre⟩, fun ⟨hf, hre⟩ ↦ ⟨hf, fun z₀ hz₀ ↦ ?_, hre⟩⟩
  intro hd0
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ one_ne_zero (hf.deriv_zero.symm.trans (h ▸ hd0))
  have han : AnalyticOnNhd ℂ (deriv f) (Metric.ball 0 1) :=
    (hf.differentiableOn.analyticOnNhd isOpen_ball).deriv
  have hnot_ev : ¬ ∀ᶠ z in 𝓝 z₀, deriv f z = 0 := fun hev ↦
    one_ne_zero (hf.deriv_zero.symm.trans
      (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected hz₀ hev h0_mem))
  obtain ⟨m, g, hg_an, hg_ne, hg_eq⟩ :=
    (han z₀ hz₀).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot_ev
  have hg_ev : deriv f =ᶠ[𝓝 z₀] fun w ↦ (w - z₀) ^ m • g w := hg_eq
  have hm_ne : m ≠ 0 := by
    rintro rfl
    apply hg_ne
    have hval := hg_ev.self_of_nhds
    simpa [hd0] using hval.symm
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne
  let L : ℝ := (z₀ * (deriv g z₀ / g z₀)).re
  have hφ_cont : ContinuousAt (fun z : ℂ ↦ (z * (deriv g z / g z)).re) z₀ :=
    Complex.continuous_re.continuousAt.comp
      (continuousAt_id.mul (hg_an.deriv.continuousAt.div hg_an.continuousAt hg_ne))
  have hev_z : ∀ᶠ z in 𝓝 z₀,
      (deriv f =ᶠ[𝓝 z] fun w ↦ (w - z₀) ^ m • g w) ∧ DifferentiableAt ℂ g z ∧ g z ≠ 0 ∧
        (z * (deriv g z / g z)).re < L + 1 := by
    filter_upwards [hg_ev.eventuallyEq_nhds,
      (hg_an.eventually_analyticAt).mono fun _ h ↦ h.differentiableAt,
      hg_an.continuousAt.eventually_ne hg_ne,
      hφ_cont.eventually (gt_mem_nhds (show L < L + 1 by linarith))] with z h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  let γ : ℝ → ℂ := fun t ↦ (1 - (t : ℂ)) * z₀
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_tendsto : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 z₀) := by
    have h0 : γ 0 = z₀ := by simp [γ]
    exact h0 ▸ (hγ_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  let δ : ℝ := min 1 (1 / (4 + |L|))
  have hδ_pos : 0 < δ := by positivity
  have hev_Ioo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 δ := Ioo_mem_nhdsGT hδ_pos
  have hev_t : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ∈ Set.Ioo 0 δ ∧
        ((deriv f =ᶠ[𝓝 (γ t)] fun w ↦ (w - z₀) ^ m • g w) ∧
          DifferentiableAt ℂ g (γ t) ∧ g (γ t) ≠ 0 ∧
          (γ t * (deriv g (γ t) / g (γ t))).re < L + 1) :=
    hev_Ioo.and (hγ_tendsto.eventually hev_z)
  obtain ⟨t, ⟨ht_pos, ht_δ⟩, h1, h2, h3, h4⟩ := hev_t.exists
  have ht_lt_one : t < 1 := ht_δ.trans_le (min_le_left _ _)
  have ht_lt_inv : t < 1 / (4 + |L|) := ht_δ.trans_le (min_le_right _ _)
  have hγt_mem : γ t ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have h1t : ‖(1 : ℂ) - (t : ℂ)‖ = 1 - t := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    calc
      ‖γ t‖ = (1 - t) * ‖z₀‖ := by rw [norm_mul, h1t]
      _ < (1 - t) * 1 := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz₀) (by linarith)
      _ < 1 := by linarith
  have hsub_eq : γ t - z₀ = -(t : ℂ) * z₀ := by simp [γ]; ring
  have ht_c_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have hsub_ne : γ t - z₀ ≠ 0 := by
    rw [hsub_eq]
    exact mul_ne_zero (neg_ne_zero.mpr ht_c_ne) hz₀_ne
  have hd_val : deriv f (γ t) = (γ t - z₀) ^ m * g (γ t) := by
    simpa only [smul_eq_mul] using h1.self_of_nhds
  have hd2_val : deriv (deriv f) (γ t) =
      (m : ℂ) * (γ t - z₀) ^ (m - 1) * g (γ t) + (γ t - z₀) ^ m * deriv g (γ t) := by
    rw [h1.deriv_eq]
    have hp : HasDerivAt (fun w : ℂ ↦ (w - z₀) ^ m) ((m : ℂ) * (γ t - z₀) ^ (m - 1) * 1) (γ t) :=
      ((hasDerivAt_id (γ t)).sub_const z₀).pow m
    have hsmul : HasDerivAt (fun w : ℂ ↦ (w - z₀) ^ m • g w)
        ((γ t - z₀) ^ m • deriv g (γ t) +
          ((m : ℂ) * (γ t - z₀) ^ (m - 1) * 1) • g (γ t)) (γ t) :=
      hp.smul h2.hasDerivAt
    rw [hsmul.deriv]
    simp only [smul_eq_mul]
    ring
  have hpow_split : (γ t - z₀) ^ m = (γ t - z₀) ^ (m - 1) * (γ t - z₀) := by
    rw [← pow_succ, Nat.sub_add_cancel hm_pos]
  have hpow_ne : (γ t - z₀) ^ (m - 1) ≠ 0 := pow_ne_zero _ hsub_ne
  have hlog_deriv :
      deriv (deriv f) (γ t) / deriv f (γ t) =
        (m : ℂ) / (γ t - z₀) + deriv g (γ t) / g (γ t) := by
    rw [hd2_val, hd_val, hpow_split]
    field_simp [hpow_ne, hsub_ne, h3]
  have hmain_eq :
      1 + γ t * deriv (deriv f) (γ t) / deriv f (γ t) =
        1 + (((m : ℝ) * (1 - 1 / t) : ℝ) : ℂ) + γ t * (deriv g (γ t) / g (γ t)) := by
    rw [mul_div_assoc, hlog_deriv, mul_add]
    have hrad_term : γ t * ((m : ℂ) / (γ t - z₀)) = (((m : ℝ) * (1 - 1 / t) : ℝ) : ℂ) := by
      rw [hsub_eq]
      dsimp [γ]
      push_cast
      field_simp [ht_c_ne, hz₀_ne]
      ring
    rw [hrad_term, add_assoc]
  have hre_pos_t := hre (γ t) hγt_mem
  rw [hmain_eq, Complex.add_re, Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre_pos_t
  have h1_lt_inv_t : 1 < 1 / t := (lt_div_iff₀ ht_pos).mpr (by linarith)
  have hm_le : (m : ℝ) * (1 - 1 / t) ≤ 1 - 1 / t := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    nlinarith
  have h4_lt_inv_t : 4 + |L| < 1 / t := by
    rw [lt_div_iff₀ ht_pos]
    have hmul_lt := mul_lt_mul_of_pos_left ht_lt_inv (by positivity : (0 : ℝ) < 4 + |L|)
    rwa [mul_one_div_cancel (by positivity : (4 + |L| : ℝ) ≠ 0)] at hmul_lt
  linarith [le_abs_self L]

/-! ### Hermitian Toeplitz matrices and determinants -/

/-- The $q \times q$ Hermitian Toeplitz matrix associated with `f` starting at Taylor index `n`,
with `(i, j)`-entry $a_{n + j - i}$ for $i \le j$ and $\overline{a}_{n + i - j}$ for $j < i$, where
$a_k = f^{(k)}(0) / k!$ is `Complex.taylorCoeffZero f k`. -/
noncomputable def toeplitzMatrix (f : ℂ → ℂ) (q n : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦
    if (i : ℕ) ≤ (j : ℕ) then Complex.taylorCoeffZero f (n + (j : ℕ) - (i : ℕ))
    else starRingEnd ℂ (Complex.taylorCoeffZero f (n + (i : ℕ) - (j : ℕ)))

/-- Definitional formula for `toeplitzMatrix`. -/
theorem toeplitzMatrix_def (f : ℂ → ℂ) (q n : ℕ) :
    toeplitzMatrix f q n =
      Matrix.of fun i j : Fin q ↦
        if (i : ℕ) ≤ (j : ℕ) then Complex.taylorCoeffZero f (n + (j : ℕ) - (i : ℕ))
        else starRingEnd ℂ (Complex.taylorCoeffZero f (n + (i : ℕ) - (j : ℕ))) := by
  rfl

/-- Entrywise evaluation of `toeplitzMatrix`. -/
@[simp, grind =] theorem toeplitzMatrix_apply (f : ℂ → ℂ) (q n : ℕ) (i j : Fin q) :
    toeplitzMatrix f q n i j =
      if (i : ℕ) ≤ (j : ℕ) then Complex.taylorCoeffZero f (n + (j : ℕ) - (i : ℕ))
      else starRingEnd ℂ (Complex.taylorCoeffZero f (n + (i : ℕ) - (j : ℕ))) := by
  rfl

/-- Upper-triangular and diagonal entries ($i \le j$) of `toeplitzMatrix` equal $a_{n + j - i}$. -/
theorem toeplitzMatrix_apply_of_le (f : ℂ → ℂ) {q n : ℕ} {i j : Fin q} (hij : (i : ℕ) ≤ (j : ℕ)) :
    toeplitzMatrix f q n i j = Complex.taylorCoeffZero f (n + (j : ℕ) - (i : ℕ)) := by
  rw [toeplitzMatrix_apply, ite_eq_left hij]

/-- Strict lower-triangular entries ($j < i$) of `toeplitzMatrix` equal
$\overline{a}_{n + i - j}$. -/
theorem toeplitzMatrix_apply_of_gt (f : ℂ → ℂ) {q n : ℕ} {i j : Fin q} (hij : (j : ℕ) < (i : ℕ)) :
    toeplitzMatrix f q n i j =
      starRingEnd ℂ (Complex.taylorCoeffZero f (n + (i : ℕ) - (j : ℕ))) := by
  rw [toeplitzMatrix_apply, ite_eq_right (not_le.mpr hij)]

/-- `toeplitzMatrix f q n` depends only on the germ of `f` at `0`. -/
theorem toeplitzMatrix_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (q n : ℕ) :
    toeplitzMatrix f q n = toeplitzMatrix g q n := by
  have htc : ∀ k : ℕ, Complex.taylorCoeffZero f k = Complex.taylorCoeffZero g k := fun k ↦ by
    rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, h.iteratedDeriv_eq k]
  ext i j
  simp only [toeplitzMatrix_apply, htc]

/-- Whenever $\mathrm{Im}\,a_n = 0$, `toeplitzMatrix f q n` is a Hermitian matrix. -/
theorem isHermitian_toeplitzMatrix {f : ℂ → ℂ} {q n : ℕ}
    (hn : (Complex.taylorCoeffZero f n).im = 0) :
    (toeplitzMatrix f q n).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
  · rw [toeplitzMatrix_apply_of_gt f hij, toeplitzMatrix_apply_of_le f hij.le]
    exact Complex.conj_conj _
  · have hji : (j : ℕ) ≤ (i : ℕ) := hij.symm.le
    have hij' : (i : ℕ) ≤ (j : ℕ) := hij.le
    rw [toeplitzMatrix_apply_of_le f hji, toeplitzMatrix_apply_of_le f hij',
      show n + (i : ℕ) - (j : ℕ) = n by omega, show n + (j : ℕ) - (i : ℕ) = n by omega]
    exact Complex.conj_eq_iff_im.mpr hn
  · rw [toeplitzMatrix_apply_of_le f hij.le, toeplitzMatrix_apply_of_gt f hij]
    rfl

/-- For any function with `Complex.taylorCoeffZero f 1 = 1`, `toeplitzMatrix f q 1` is
Hermitian. -/
theorem isHermitian_toeplitzMatrix_one {f : ℂ → ℂ} (q : ℕ)
    (h1 : Complex.taylorCoeffZero f 1 = 1) :
    (toeplitzMatrix f q 1).IsHermitian :=
  isHermitian_toeplitzMatrix (by rw [h1]; simp)

/-- The Hermitian Toeplitz determinant $T_{q,n}(f) = \det(\mathrm{toeplitzMatrix}\;f\;q\;n)$. -/
noncomputable def toeplitzDet (f : ℂ → ℂ) (q n : ℕ) : ℂ :=
  (toeplitzMatrix f q n).det

/-- Definitional formula for `toeplitzDet`. -/
theorem toeplitzDet_def (f : ℂ → ℂ) (q n : ℕ) :
    toeplitzDet f q n = (toeplitzMatrix f q n).det := by
  rfl

/-- `toeplitzDet f q n` depends only on the germ of `f` at `0`. -/
theorem toeplitzDet_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (q n : ℕ) :
    toeplitzDet f q n = toeplitzDet g q n := by
  rw [toeplitzDet, toeplitzMatrix_congr h q n, toeplitzDet]

/-- Whenever $\mathrm{Im}\,a_n = 0$, the Hermitian Toeplitz determinant $T_{q,n}(f)$ is real
($\mathrm{Im}\,T_{q,n}(f) = 0$). -/
theorem im_toeplitzDet_eq_zero {f : ℂ → ℂ} {q n : ℕ}
    (hn : (Complex.taylorCoeffZero f n).im = 0) :
    (toeplitzDet f q n).im = 0 := by
  have hH := isHermitian_toeplitzMatrix (q := q) hn
  have hconj : star (toeplitzDet f q n) = toeplitzDet f q n := by
    rw [toeplitzDet, ← Matrix.det_conjTranspose, hH.eq]
  exact Complex.conj_eq_iff_im.mp hconj

/-- Whenever `Complex.taylorCoeffZero f 1 = 1`, $T_{q,1}(f)$ has zero imaginary part. -/
theorem im_toeplitzDet_one_eq_zero {f : ℂ → ℂ} (q : ℕ)
    (h1 : Complex.taylorCoeffZero f 1 = 1) :
    (toeplitzDet f q 1).im = 0 :=
  im_toeplitzDet_eq_zero (by rw [h1]; simp)

/-- Second Hermitian Toeplitz determinant formula $T_{2,1}(f) = 1 - |a_2|^2$ when $a_1 = 1$. -/
theorem toeplitzDet_two_one {f : ℂ → ℂ} (h1 : Complex.taylorCoeffZero f 1 = 1) :
    toeplitzDet f 2 1 = ((1 - ‖Complex.taylorCoeffZero f 2‖ ^ 2 : ℝ) : ℂ) := by
  rw [toeplitzDet, Matrix.det_fin_two]
  simp only [toeplitzMatrix_apply, Fin.val_zero, Fin.val_one, le_refl, zero_le,
    not_le.mpr zero_lt_one, ↓reduceIte, add_zero, Nat.sub_zero, Nat.add_sub_cancel, h1]
  rw [one_mul, Complex.mul_conj']
  push_cast
  ring

/-- Real-part form $\mathrm{Re}\,T_{2,1}(f) = 1 - |a_2|^2$ when $a_1 = 1$. -/
theorem re_toeplitzDet_two_one {f : ℂ → ℂ} (h1 : Complex.taylorCoeffZero f 1 = 1) :
    (toeplitzDet f 2 1).re = 1 - ‖Complex.taylorCoeffZero f 2‖ ^ 2 := by
  rw [toeplitzDet_two_one h1, Complex.ofReal_re]

/-- Third Hermitian Toeplitz determinant formula
$T_{3,1}(f) = 2\,\mathrm{Re}(a_2^2 \overline{a}_3) - 2 |a_2|^2 - |a_3|^2 + 1$ when $a_1 = 1$. -/
theorem toeplitzDet_three_one {f : ℂ → ℂ} (h1 : Complex.taylorCoeffZero f 1 = 1) :
    toeplitzDet f 3 1 =
      ((2 * (Complex.taylorCoeffZero f 2 ^ 2 *
            starRingEnd ℂ (Complex.taylorCoeffZero f 3)).re -
          2 * ‖Complex.taylorCoeffZero f 2‖ ^ 2 -
          ‖Complex.taylorCoeffZero f 3‖ ^ 2 + 1 : ℝ) : ℂ) := by
  rw [toeplitzDet, Matrix.det_fin_three]
  simp only [toeplitzMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two, le_refl, zero_le,
    show (1 : ℕ) ≤ 2 by decide, show ¬ (1 : ℕ) ≤ 0 by decide, show ¬ (2 : ℕ) ≤ 0 by decide,
    show ¬ (2 : ℕ) ≤ 1 by decide, ↓reduceIte, add_zero, Nat.sub_zero,
    show 1 + 1 - 1 = 1 by decide, show 1 + 2 - 1 = 2 by decide, h1]
  set a₂ : ℂ := Complex.taylorCoeffZero f 2
  set a₃ : ℂ := Complex.taylorCoeffZero f 3
  set w : ℂ := a₂ ^ 2 * starRingEnd ℂ a₃
  have hw_conj : starRingEnd ℂ w = a₃ * (starRingEnd ℂ a₂) ^ 2 := by
    simp [w, mul_comm]
  have hw_sum : a₂ * a₂ * starRingEnd ℂ a₃ + a₃ * starRingEnd ℂ a₂ * starRingEnd ℂ a₂ =
      ((2 * w.re : ℝ) : ℂ) := by
    calc
      a₂ * a₂ * starRingEnd ℂ a₃ + a₃ * starRingEnd ℂ a₂ * starRingEnd ℂ a₂
        = w + starRingEnd ℂ w := by rw [hw_conj]; dsimp [w]; ring
      _ = ((2 * w.re : ℝ) : ℂ) := Complex.add_conj w
  have ha₂ : a₂ * starRingEnd ℂ a₂ = (‖a₂‖ : ℂ) ^ 2 := Complex.mul_conj' a₂
  have ha₃ : a₃ * starRingEnd ℂ a₃ = (‖a₃‖ : ℂ) ^ 2 := Complex.mul_conj' a₃
  push_cast at hw_sum ⊢
  linear_combination -2 * ha₂ - ha₃ + hw_sum

/-- Real-part form
$\mathrm{Re}\,T_{3,1}(f) = 2\,\mathrm{Re}(a_2^2 \overline{a}_3) - 2 |a_2|^2 - |a_3|^2 + 1$
when $a_1 = 1$. -/
theorem re_toeplitzDet_three_one {f : ℂ → ℂ} (h1 : Complex.taylorCoeffZero f 1 = 1) :
    (toeplitzDet f 3 1).re =
      2 * (Complex.taylorCoeffZero f 2 ^ 2 *
            starRingEnd ℂ (Complex.taylorCoeffZero f 3)).re -
        2 * ‖Complex.taylorCoeffZero f 2‖ ^ 2 -
        ‖Complex.taylorCoeffZero f 3‖ ^ 2 + 1 := by
  rw [toeplitzDet_three_one h1, Complex.ofReal_re]

/-! ### Symmetric Toeplitz determinant specializations -/

/-- `Complex.taylorSymmToeplitzDet f q n` depends only on the germ of `f` at `0`. -/
theorem taylorSymmToeplitzDet_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (q n : ℕ) :
    Complex.taylorSymmToeplitzDet f q n = Complex.taylorSymmToeplitzDet g q n := by
  have htc : Complex.taylorCoeffZero f = Complex.taylorCoeffZero g := by
    ext k
    rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, h.iteratedDeriv_eq k]
  rw [Complex.taylorSymmToeplitzDet_def, Complex.taylorSymmToeplitzDet_def, htc]

/-- Explicit formula $T^s_{2,2}(f) = a_2^2 - a_3^2$. -/
theorem taylorSymmToeplitzDet_two_two (f : ℂ → ℂ) :
    Complex.taylorSymmToeplitzDet f 2 2 =
      Complex.taylorCoeffZero f 2 ^ 2 - Complex.taylorCoeffZero f 3 ^ 2 :=
  Complex.taylorSymmToeplitzDet_two f 2

/-- Explicit formula $T^s_{2,3}(f) = a_3^2 - a_4^2$. -/
theorem taylorSymmToeplitzDet_two_three (f : ℂ → ℂ) :
    Complex.taylorSymmToeplitzDet f 2 3 =
      Complex.taylorCoeffZero f 3 ^ 2 - Complex.taylorCoeffZero f 4 ^ 2 :=
  Complex.taylorSymmToeplitzDet_two f 3

/-- Explicit formula $T^s_{3,1}(f) = 1 - 2 a_2^2 + 2 a_2^2 a_3 - a_3^2$ when $a_1 = 1$. -/
theorem taylorSymmToeplitzDet_three_one_of_one {f : ℂ → ℂ}
    (h1 : Complex.taylorCoeffZero f 1 = 1) :
    Complex.taylorSymmToeplitzDet f 3 1 =
      1 - 2 * Complex.taylorCoeffZero f 2 ^ 2 +
        2 * Complex.taylorCoeffZero f 2 ^ 2 * Complex.taylorCoeffZero f 3 -
        Complex.taylorCoeffZero f 3 ^ 2 := by
  rw [Complex.taylorSymmToeplitzDet_three f 1, h1]
  ring

/-- Explicit factored formula $T^s_{3,2}(f) = (a_2 - a_4)(a_2^2 - 2 a_3^2 + a_2 a_4)$. -/
theorem taylorSymmToeplitzDet_three_two (f : ℂ → ℂ) :
    Complex.taylorSymmToeplitzDet f 3 2 =
      (Complex.taylorCoeffZero f 2 - Complex.taylorCoeffZero f 4) *
        (Complex.taylorCoeffZero f 2 ^ 2 - 2 * Complex.taylorCoeffZero f 3 ^ 2 +
          Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 4) :=
  Complex.taylorSymmToeplitzDet_three f 2

/-! ### Holomorphic inverse properties and inverse Taylor coefficients -/

/-- For $f \in \mathcal{S}$, `Function.invFunOn f (Metric.ball 0 1)` is complex differentiable on
the image domain `f '' Metric.ball 0 1`. -/
theorem differentiableOn_invFunOn_image {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    DifferentiableOn ℂ (Function.invFunOn f (Metric.ball 0 1)) (f '' Metric.ball 0 1) :=
  hf.differentiableOn.invFunOn isOpen_ball hf.injOn

/-- By Koebe's $1/4$-theorem, for every $f \in \mathcal{S}$, `Function.invFunOn f (Metric.ball 0 1)`
is complex differentiable on `Metric.ball (0 : ℂ) (1 / 4)`. -/
theorem differentiableOn_invFunOn_quarter {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    DifferentiableOn ℂ (Function.invFunOn f (Metric.ball 0 1)) (Metric.ball 0 (1 / 4)) :=
  (differentiableOn_invFunOn_image hf).mono
    (Complex.ball_one_fourth_subset_image_of_isSchlicht hf)

/-- Zeroth inverse Taylor coefficient $A_0 = 0$ for $f \in \mathcal{S}$. -/
theorem taylorCoeffZero_invFunOn_zero {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 0 = 0 :=
  hf.isNormalizedAnalytic.taylorCoeffZero_localInv_zero hf.isLocalInverseAtZero_invFunOn

/-- First inverse Taylor coefficient $A_1 = 1$ for $f \in \mathcal{S}$. -/
theorem taylorCoeffZero_invFunOn_one {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 1 = 1 :=
  hf.isNormalizedAnalytic.taylorCoeffZero_localInv_one hf.isLocalInverseAtZero_invFunOn

/-- Second inverse Taylor coefficient formula $A_2 = -a_2$ for $f \in \mathcal{S}$. -/
theorem taylorCoeffZero_invFunOn_two {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 2 =
      -Complex.taylorCoeffZero f 2 :=
  hf.isNormalizedAnalytic.taylorCoeffZero_localInv_two hf.isLocalInverseAtZero_invFunOn

/-- Third inverse Taylor coefficient formula $A_3 = -a_3 + 2 a_2^2$ for $f \in \mathcal{S}$. -/
theorem taylorCoeffZero_invFunOn_three {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 3 =
      -Complex.taylorCoeffZero f 3 + 2 * Complex.taylorCoeffZero f 2 ^ 2 := by
  rw [hf.isNormalizedAnalytic.taylorCoeffZero_localInv_three hf.isLocalInverseAtZero_invFunOn]
  ring

/-- Fourth inverse Taylor coefficient formula $A_4 = -a_4 + 5 a_2 a_3 - 5 a_2^3$ for
$f \in \mathcal{S}$. -/
theorem taylorCoeffZero_invFunOn_four {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4 =
      -Complex.taylorCoeffZero f 4 +
        5 * Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 3 -
        5 * Complex.taylorCoeffZero f 2 ^ 3 := by
  rw [hf.isNormalizedAnalytic.taylorCoeffZero_localInv_four hf.isLocalInverseAtZero_invFunOn]
  ring

end Papers.arxiv_2512_21007
