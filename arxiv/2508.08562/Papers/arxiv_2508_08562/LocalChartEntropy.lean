module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carfagnini, "A note on small
   probabilities for spherical random fields at a critical regime", arXiv:2508.08562 (v1),
   https://arxiv.org/abs/2508.08562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertQuadratic
public import Papers.arxiv_2508_08562.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Local Spherical Charts and Dudley Entropy Integral Bounds on $\mathbb{S}^2$

Establishes the local bi-Lipschitz chart geometry and Dudley entropy integral asymptotics used in
the small-ball upper bound and Chung's law of the iterated logarithm on $\mathbb{S}^2$:

1. Constructs an explicit $\mathrm{SO}(3)$-transported local bi-Lipschitz chart
   $F : \mathbb{R} \times \mathbb{R} \to \mathbb{S}^2$ around any $x \in \mathbb{S}^2$ mapping
   $[0, r]^2$ into $B_r(x)$ for $0 < r < 1/4$.
2. Establishes the Dudley entropy integral bound along the Chung sequence
   $r_n = e^{-n} \lfloor e^{n^2} \rfloor^{-1}$ using `Real.integral_rpow_mul_sqrt_neg_log_le`.

## Main declarations

* `Papers.arxiv_2508_08562.northPole`,
  `Papers.arxiv_2508_08562.exists_so3_smul_northPole_eq`,
  `Papers.arxiv_2508_08562.northChart`,
  `Papers.arxiv_2508_08562.exists_sphere2_local_chart`: $\mathrm{SO}(3)$ transitivity and local
  bi-Lipschitz chart on $\mathbb{S}^2$.
* `Papers.arxiv_2508_08562.chungSeqRadius`,
  `Papers.arxiv_2508_08562.chungSeqRadius_bounds`,
  `Papers.arxiv_2508_08562.dudley_entropy_integral_crit_bound`,
  `Papers.arxiv_2508_08562.dudley_bound_le_half_inv_phi`: Dudley entropy integral bound along
  the Chung sequence $r_n$.

## Source correspondence

* `Final_Paper.tex`:
  - Section 3.1 (`\label{prop.weak.SD}`, lines 348–360):
    `exists_sphere2_local_chart` (part (ii) local bi-Lipschitz chart).
  - Section 3.2 (`\label{prop.weak.Chung}`, lines 425–515):
    `chungSeqRadius`, `chungSeqRadius_bounds`, `dudley_entropy_integral_crit_bound`,
    `dudley_bound_le_half_inv_phi`.

## Formalization notes

* In `Final_Paper.tex` (Section 3.2, lines 500–507, equation
  `\label{eqn.const2}`), the substitution $t = \varepsilon^2 / (r_n^2 |\ln \varepsilon|)$ at
  $\varepsilon = c \sqrt{n} r_n$ gives $t = c^2 n / |\ln(c r_n \sqrt{n})| \asymp n^{-1}$ rather
  than $c n |\ln(c r_n \sqrt{n})|$, and the resulting Dudley entropy integral over
  $(0, c\sqrt{n}\,r_n]$ is of exact order $\Theta(\sqrt{r_n^2 n \ln n})$ rather than
  $O(\sqrt{(r_n^2 / n^3) \ln n})$ as printed in `\label{eqn.const2}`. Since
  $\sqrt{r_n^2 n \ln n} / \phi(r_n)^{-1} \asymp (\ln n) / \sqrt{n} \to 0$, the asymptotic bound
  `dudley_bound_le_half_inv_phi` required in `\label{eqn.bound.u}` still holds unconditionally.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2508_08562

/-! ### 1. Local Bi-Lipschitz Chart on $\mathbb{S}^2$ -/

private lemma so3_smul_coe (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : Sphere2) :
    ((g • x : Sphere2) : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 (g.1.mulVec x.1.ofLp) := by
  change ((Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩ • x : Sphere2) :
      EuclideanSpace ℝ (Fin 3)) = _
  simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]

/-- The north pole $(0, 0, 1) \in \mathbb{S}^2$. -/
@[expose] def northPole : Sphere2 :=
  ⟨WithLp.toLp 2 ![0, 0, 1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num⟩

/-- Unfolding of `northPole`. -/
theorem northPole_def :
    northPole = ⟨WithLp.toLp 2 ![0, 0, 1], northPole.2⟩ := rfl

/-- Zero-th coordinate of `northPole`. -/
@[simp] theorem northPole_ofLp_zero : northPole.1.ofLp 0 = 0 := rfl

/-- First coordinate of `northPole`. -/
@[simp] theorem northPole_ofLp_one : northPole.1.ofLp 1 = 0 := rfl

/-- Second coordinate of `northPole`. -/
@[simp] theorem northPole_ofLp_two : northPole.1.ofLp 2 = 1 := rfl

private lemma sphere2_coord_sq_sum (x : Sphere2) :
    (x.1.ofLp 0) ^ 2 + (x.1.ofLp 1) ^ 2 + (x.1.ofLp 2) ^ 2 = 1 := by
  have hsq : ‖x.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq

private def frameMatrix3 (x₀ x₁ x₂ s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -x₁ / s else if j = 1 then -x₀ * x₂ / s else x₀)
    else if i = 1 then (if j = 0 then x₀ / s else if j = 1 then -x₁ * x₂ / s else x₁)
    else (if j = 0 then 0 else if j = 1 then s else x₂)

private lemma sphere2_frame_unitary {x₀ x₁ x₂ s : ℝ} (hs_ne : s ≠ 0)
    (hs_sq : s ^ 2 = x₀ ^ 2 + x₁ ^ 2) (hnorm : x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 = 1) :
    frameMatrix3 x₀ x₁ x₂ s * star (frameMatrix3 x₀ x₁ x₂ s) = 1 ∧
      (frameMatrix3 x₀ x₁ x₂ s).det = 1 := by
  have hsum1 : x₂ ^ 2 + s ^ 2 = 1 := by linarith
  have hs2_ne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [frameMatrix3, Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.of_apply,
        Fin.sum_univ_three, Matrix.one_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.reduceEqDiff, ↓reduceIte]
    · field_simp [hs_ne]; linear_combination -hs_sq + x₀ ^ 2 * hsum1
    · field_simp [hs_ne]; linear_combination (x₀ * x₁) * hsum1
    · field_simp [hs_ne]; ring
    · field_simp [hs_ne]; linear_combination (x₀ * x₁) * hsum1
    · field_simp [hs_ne]; linear_combination -hs_sq + x₁ ^ 2 * hsum1
    · field_simp [hs_ne]; ring
    · field_simp [hs_ne]; ring
    · field_simp [hs_ne]; ring
    · linear_combination hsum1
  · apply mul_right_cancel₀ hs2_ne; rw [one_mul]
    simp only [frameMatrix3, Matrix.det_fin_three, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.reduceEq]
    calc _ = x₁ ^ 2 * x₂ ^ 2 * (s⁻¹ * s) * (s⁻¹ * s) + x₁ ^ 2 * s ^ 2 * (s⁻¹ * s) +
            x₀ ^ 2 * x₂ ^ 2 * (s⁻¹ * s) * (s⁻¹ * s) + x₀ ^ 2 * s ^ 2 * (s⁻¹ * s) := by ring
      _ = (x₀ ^ 2 + x₁ ^ 2) * (x₂ ^ 2 + s ^ 2) := by rw [inv_mul_cancel₀ hs_ne]; ring
      _ = s ^ 2 := by linear_combination (x₀ ^ 2 + x₁ ^ 2) * hsum1 - hs_sq

/-- Transitivity of $\mathrm{SO}(3)$ on $\mathbb{S}^2$: every point $x \in \mathbb{S}^2$ is the
image of `northPole` under some rotation $g \in \mathrm{SO}(3)$. -/
theorem exists_so3_smul_northPole_eq (x : Sphere2) :
    ∃ g : Matrix.specialOrthogonalGroup (Fin 3) ℝ, g • northPole = x := by
  set x₀ : ℝ := x.1.ofLp 0; set x₁ : ℝ := x.1.ofLp 1; set x₂ : ℝ := x.1.ofLp 2
  have hnorm : x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 = 1 := sphere2_coord_sq_sum x
  by_cases hxy0 : x₀ = 0 ∧ x₁ = 0
  · have hx₂_sq : x₂ ^ 2 = 1 := by rw [hxy0.1, hxy0.2] at hnorm; linarith
    rcases sq_eq_one_iff.mp hx₂_sq with hx₂ | hx₂
    · refine ⟨1, Subtype.ext ?_⟩; ext i
      fin_cases i <;> simp [so3_smul_coe, northPole, x₀, x₁, x₂, hxy0.1, hxy0.2, hx₂]
    · let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, -1]
      have hM_mem : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
        Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr (by
          ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_three]),
          by simp [M, Matrix.det_diagonal, Fin.prod_univ_three]⟩
      refine ⟨⟨M, hM_mem⟩, Subtype.ext ?_⟩; ext i
      fin_cases i <;>
        simp [so3_smul_coe, northPole, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          x₀, x₁, x₂, hxy0.1, hxy0.2, hx₂]
  · have hs2_pos : 0 < x₀ ^ 2 + x₁ ^ 2 := by
      by_contra hle; push Not at hle
      exact hxy0 ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x₀, sq_nonneg x₁]),
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x₀, sq_nonneg x₁])⟩
    set s : ℝ := Real.sqrt (x₀ ^ 2 + x₁ ^ 2)
    have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hs2_pos).ne'
    have hs_sq : s ^ 2 = x₀ ^ 2 + x₁ ^ 2 := Real.sq_sqrt hs2_pos.le
    obtain ⟨hM_unit, hM_det⟩ := sphere2_frame_unitary hs_ne hs_sq hnorm
    refine ⟨⟨frameMatrix3 x₀ x₁ x₂ s, Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨Matrix.mem_unitaryGroup_iff.mpr hM_unit, hM_det⟩⟩, Subtype.ext ?_⟩; ext i
    fin_cases i <;> simp [so3_smul_coe, northPole, frameMatrix3, Matrix.vecHead, Matrix.vecTail,
      x₀, x₁, x₂]

/-- Coordinate chart around `northPole` sending $(u, v)$ with $(u/4)^2 + (v/4)^2 \le 1$ to
$(u/4, v/4, \sqrt{1 - (u/4)^2 - (v/4)^2}) \in \mathbb{S}^2$. -/
@[expose] def northChart (p : ℝ × ℝ) : Sphere2 :=
  if h : (p.1 / 4) ^ 2 + (p.2 / 4) ^ 2 ≤ 1 then
    ⟨WithLp.toLp 2 ![p.1 / 4, p.2 / 4, Real.sqrt (1 - ((p.1 / 4) ^ 2 + (p.2 / 4) ^ 2))], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖WithLp.toLp 2
          ![p.1 / 4, p.2 / 4, Real.sqrt (1 - ((p.1 / 4) ^ 2 + (p.2 / 4) ^ 2))]‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
          Real.norm_eq_abs, sq_abs]
        rw [Real.sq_sqrt (by linarith)]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2
        ![p.1 / 4, p.2 / 4, Real.sqrt (1 - ((p.1 / 4) ^ 2 + (p.2 / 4) ^ 2))])]⟩
  else northPole

/-- Value of `northChart` at the origin. -/
@[simp] theorem northChart_zero : northChart (0, 0) = northPole := by
  apply Subtype.ext; ext i
  have h0 : ((0 : ℝ) / 4) ^ 2 + ((0 : ℝ) / 4) ^ 2 ≤ 1 := by norm_num
  fin_cases i <;> simp [northChart, northPole]

/-- Coordinate vector of `northChart p` on the disk `(p.1 / 4) ^ 2 + (p.2 / 4) ^ 2 ≤ 1`. -/
theorem northChart_coe_of_le {p : ℝ × ℝ} (hp : (p.1 / 4) ^ 2 + (p.2 / 4) ^ 2 ≤ 1) :
    (northChart p).1 = WithLp.toLp 2
      ![p.1 / 4, p.2 / 4, Real.sqrt (1 - ((p.1 / 4) ^ 2 + (p.2 / 4) ^ 2))] := by
  simp [northChart, hp]

/-- Zero-th coordinate of `northChart p` on the chart domain. -/
theorem northChart_ofLp_zero {p : ℝ × ℝ} (hp : (p.1 / 4) ^ 2 + (p.2 / 4) ^ 2 ≤ 1) :
    (northChart p).1.ofLp 0 = p.1 / 4 := by
  simp [northChart, hp]

/-- First coordinate of `northChart p` on the chart domain. -/
theorem northChart_ofLp_one {p : ℝ × ℝ} (hp : (p.1 / 4) ^ 2 + (p.2 / 4) ^ 2 ≤ 1) :
    (northChart p).1.ofLp 1 = p.2 / 4 := by
  simp [northChart, hp]

/-- Second coordinate of `northChart p` on the chart domain. -/
theorem northChart_ofLp_two {p : ℝ × ℝ} (hp : (p.1 / 4) ^ 2 + (p.2 / 4) ^ 2 ≤ 1) :
    (northChart p).1.ofLp 2 = Real.sqrt (1 - ((p.1 / 4) ^ 2 + (p.2 / 4) ^ 2)) := by
  simp [northChart, hp]

private lemma northChart_coord_apply {p : ℝ × ℝ}
    (hp : (p.1 / 4) ^ 2 + (p.2 / 4) ^ 2 ≤ 1) :
    (northChart p).1.ofLp 0 = p.1 / 4 ∧
    (northChart p).1.ofLp 1 = p.2 / 4 ∧
    (northChart p).1.ofLp 2 = Real.sqrt (1 - ((p.1 / 4) ^ 2 + (p.2 / 4) ^ 2)) :=
  ⟨northChart_ofLp_zero hp, northChart_ofLp_one hp, northChart_ofLp_two hp⟩

private lemma northChart_bilipschitz_box {r : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4)
    {p q : ℝ × ℝ}
    (hp1 : p.1 ∈ Set.Icc (0 : ℝ) r) (hp2 : p.2 ∈ Set.Icc (0 : ℝ) r)
    (hq1 : q.1 ∈ Set.Icc (0 : ℝ) r) (hq2 : q.2 ∈ Set.Icc (0 : ℝ) r) :
    (1 / 4 : ℝ) * Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) ≤
      geodesicDist (northChart p) (northChart q) ∧
    geodesicDist (northChart p) (northChart q) ≤
      Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  have hbox_le : ∀ a b : ℝ, 0 ≤ a → a ≤ r → 0 ≤ b → b ≤ r →
      (a / 4) ^ 2 + (b / 4) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 + (1 / 16 : ℝ) ^ 2 :=
    fun a b ha0 har hb0 hbr ↦ by
      have ha : (a / 4) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith only [ha0, har, hr0, hr4]
      have hb : (b / 4) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith only [hb0, hbr, hr0, hr4]
      linarith only [ha, hb]
  have hp_box := hbox_le p.1 p.2 hp1.1 hp1.2 hp2.1 hp2.2
  have hq_box := hbox_le q.1 q.2 hq1.1 hq1.2 hq2.1 hq2.2
  have hp_s1 : (p.1 / 4) ^ 2 + (p.2 / 4) ^ 2 ≤ 1 := by linarith only [hp_box]
  have hq_s1 : (q.1 / 4) ^ 2 + (q.2 / 4) ^ 2 ≤ 1 := by linarith only [hq_box]
  have hpc := northChart_coord_apply hp_s1
  have hqc := northChart_coord_apply hq_s1
  obtain ⟨zp, hzp_eq⟩ : ∃ zp : ℝ, zp = (northChart p).1.ofLp 2 := ⟨_, rfl⟩
  obtain ⟨zq, hzq_eq⟩ : ∃ zq : ℝ, zq = (northChart q).1.ofLp 2 := ⟨_, rfl⟩
  have hzp_def : zp = Real.sqrt (1 - ((p.1 / 4) ^ 2 + (p.2 / 4) ^ 2)) := hzp_eq.trans hpc.2.2
  have hzq_def : zq = Real.sqrt (1 - ((q.1 / 4) ^ 2 + (q.2 / 4) ^ 2)) := hzq_eq.trans hqc.2.2
  have hzp_sq : zp ^ 2 = 1 - ((p.1 / 4) ^ 2 + (p.2 / 4) ^ 2) := by
    rw [hzp_def]; exact Real.sq_sqrt (by linarith only [hp_s1])
  have hzq_sq : zq ^ 2 = 1 - ((q.1 / 4) ^ 2 + (q.2 / 4) ^ 2) := by
    rw [hzq_def]; exact Real.sq_sqrt (by linarith only [hq_s1])
  have hzp_ge : 1 / 2 ≤ zp := by
    rw [hzp_def]; exact Real.le_sqrt_of_sq_le (by linarith only [hp_box])
  have hzq_ge : 1 / 2 ≤ zq := by
    rw [hzq_def]; exact Real.le_sqrt_of_sq_le (by linarith only [hq_box])
  have hnorm_sq_eq : ‖(northChart p).1 - (northChart q).1‖ ^ 2 =
      (p.1 / 4 - q.1 / 4) ^ 2 + (p.2 / 4 - q.2 / 4) ^ 2 + (zp - zq) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hpc.1, hpc.2.1, hqc.1, hqc.2.1,
      ← hzp_eq, ← hzq_eq]
  obtain ⟨d2, hd2_eq⟩ : ∃ d2 : ℝ, d2 = Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := ⟨_, rfl⟩
  have hd2_nn : 0 ≤ d2 := hd2_eq ▸ Real.sqrt_nonneg _
  have hd2_sq : d2 ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
    rw [hd2_eq]; exact Real.sq_sqrt (by positivity)
  rw [← hd2_eq]; constructor
  · have hlb_norm : (1 / 4 : ℝ) * d2 ≤ ‖(northChart p).1 - (northChart q).1‖ := by
      have hsq : ((1 / 4 : ℝ) * d2) ^ 2 ≤ ‖(northChart p).1 - (northChart q).1‖ ^ 2 := by
        rw [hnorm_sq_eq]; nlinarith only [sq_nonneg (zp - zq), hd2_sq]
      nlinarith only [hsq, hd2_nn, norm_nonneg ((northChart p).1 - (northChart q).1)]
    exact hlb_norm.trans (norm_sub_le_geodesicDist (northChart p) (northChart q))
  · have hz_diff_sq : (zp - zq) ^ 2 ≤ (p.1 / 4 - q.1 / 4) ^ 2 + (p.2 / 4 - q.2 / 4) ^ 2 := by
      have hsum_ge1 : 1 ≤ (zp + zq) ^ 2 := by
        have h1 : 1 ≤ zp + zq := by linarith only [hzp_ge, hzq_ge]
        nlinarith only [h1]
      have hprod_eq : ((zp - zq) * (zp + zq)) ^ 2 =
          ((q.1 / 4 - p.1 / 4) * (q.1 / 4 + p.1 / 4) +
            (q.2 / 4 - p.2 / 4) * (q.2 / 4 + p.2 / 4)) ^ 2 := by
        congr 1; linear_combination hzp_sq - hzq_sq
      have hcs : ((q.1 / 4 - p.1 / 4) * (q.1 / 4 + p.1 / 4) +
          (q.2 / 4 - p.2 / 4) * (q.2 / 4 + p.2 / 4)) ^ 2 ≤
          ((p.1 / 4 - q.1 / 4) ^ 2 + (p.2 / 4 - q.2 / 4) ^ 2) *
            ((q.1 / 4 + p.1 / 4) ^ 2 + (q.2 / 4 + p.2 / 4) ^ 2) := by
        have hdiff : ((p.1 / 4 - q.1 / 4) ^ 2 + (p.2 / 4 - q.2 / 4) ^ 2) *
            ((q.1 / 4 + p.1 / 4) ^ 2 + (q.2 / 4 + p.2 / 4) ^ 2) -
            ((q.1 / 4 - p.1 / 4) * (q.1 / 4 + p.1 / 4) +
              (q.2 / 4 - p.2 / 4) * (q.2 / 4 + p.2 / 4)) ^ 2 =
            ((q.1 / 4 - p.1 / 4) * (q.2 / 4 + p.2 / 4) -
              (q.2 / 4 - p.2 / 4) * (q.1 / 4 + p.1 / 4)) ^ 2 := by ring
        have hnn := sq_nonneg ((q.1 / 4 - p.1 / 4) * (q.2 / 4 + p.2 / 4) -
          (q.2 / 4 - p.2 / 4) * (q.1 / 4 + p.1 / 4))
        linarith only [hdiff, hnn]
      have hsum_le1 : (q.1 / 4 + p.1 / 4) ^ 2 + (q.2 / 4 + p.2 / 4) ^ 2 ≤ 1 := by
        have h1 : 0 ≤ q.1 / 4 + p.1 / 4 := by linarith only [hq1.1, hp1.1]
        have h2 : q.1 / 4 + p.1 / 4 ≤ 1 / 2 := by linarith only [hq1.2, hp1.2, hr4]
        have h3 : 0 ≤ q.2 / 4 + p.2 / 4 := by linarith only [hq2.1, hp2.1]
        have h4 : q.2 / 4 + p.2 / 4 ≤ 1 / 2 := by linarith only [hq2.2, hp2.2, hr4]
        have hs1 : (q.1 / 4 + p.1 / 4) ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith only [h1, h2]
        have hs2 : (q.2 / 4 + p.2 / 4) ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith only [h3, h4]
        linarith only [hs1, hs2]
      calc (zp - zq) ^ 2 = (zp - zq) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (zp - zq) ^ 2 * (zp + zq) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_ge1 (sq_nonneg _)
        _ = ((zp - zq) * (zp + zq)) ^ 2 := by ring
        _ ≤ ((p.1 / 4 - q.1 / 4) ^ 2 + (p.2 / 4 - q.2 / 4) ^ 2) *
              ((q.1 / 4 + p.1 / 4) ^ 2 + (q.2 / 4 + p.2 / 4) ^ 2) := hprod_eq ▸ hcs
        _ ≤ ((p.1 / 4 - q.1 / 4) ^ 2 + (p.2 / 4 - q.2 / 4) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hsum_le1 (by positivity)
        _ = (p.1 / 4 - q.1 / 4) ^ 2 + (p.2 / 4 - q.2 / 4) ^ 2 := mul_one _
    have hub_norm : ‖(northChart p).1 - (northChart q).1‖ ≤ (1 / 2 : ℝ) * d2 := by
      have hsq : ‖(northChart p).1 - (northChart q).1‖ ^ 2 ≤ ((1 / 2 : ℝ) * d2) ^ 2 := by
        rw [hnorm_sq_eq]; nlinarith only [hz_diff_sq, hd2_sq]
      nlinarith only [hsq, hd2_nn, norm_nonneg ((northChart p).1 - (northChart q).1)]
    have hjord := two_div_pi_mul_geodesicDist_le_norm_sub (northChart p) (northChart q)
    have hpi_pos := Real.pi_pos; have hpi4 := Real.pi_lt_four
    have hmul := mul_le_mul_of_nonneg_left (hjord.trans hub_norm)
      (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    have hlhs : (Real.pi / 2) * ((2 / Real.pi) * geodesicDist (northChart p) (northChart q)) =
        geodesicDist (northChart p) (northChart q) := by field_simp [hpi_pos.ne']
    nlinarith only [hmul, hlhs, hd2_nn, hpi4, geodesicDist_nonneg (northChart p) (northChart q)]

/-- Local bi-Lipschitz chart on $\mathbb{S}^2$: for every $x \in \mathbb{S}^2$ and every
$r \in (0, 1/4)$, there exists $F : \mathbb{R} \times \mathbb{R} \to \mathbb{S}^2$ sending
$(0, 0)$ to $x$, mapping $[0, r]^2$ into the open geodesic ball $B_r(x)$, and satisfying
$\frac{1}{4} \|p - q\|_2 \le d_{\mathbb{S}^2}(F(p), F(q)) \le \|p - q\|_2$ on $[0, r]^2$. -/
theorem exists_sphere2_local_chart (x : Sphere2) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    ∃ F : ℝ × ℝ → Sphere2,
      F (0, 0) = x ∧
      (∀ u ∈ Set.Icc (0 : ℝ) r, ∀ v ∈ Set.Icc (0 : ℝ) r, F (u, v) ∈ geodesicBall x r) ∧
      (∀ p q : ℝ × ℝ,
        p.1 ∈ Set.Icc (0 : ℝ) r → p.2 ∈ Set.Icc (0 : ℝ) r →
        q.1 ∈ Set.Icc (0 : ℝ) r → q.2 ∈ Set.Icc (0 : ℝ) r →
        (1 / 4 : ℝ) * Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) ≤ geodesicDist (F p) (F q) ∧
        geodesicDist (F p) (F q) ≤ Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)) := by
  obtain ⟨g, hg⟩ := exists_so3_smul_northPole_eq x
  refine ⟨fun p ↦ g • northChart p, ?_, ?_, ?_⟩
  · dsimp only; rw [northChart_zero, hg]
  · intro u hu v hv
    rw [mem_geodesicBall, ← hg, geodesicDist_so3]
    set s := (u / 4) ^ 2 + (v / 4) ^ 2
    have hs_le : s ≤ r ^ 2 / 8 := by
      have hu1 : 0 ≤ u / 4 := by linarith [hu.1]
      have hu2 : u / 4 ≤ r / 4 := by linarith [hu.2]
      have hv1 : 0 ≤ v / 4 := by linarith [hv.1]
      have hv2 : v / 4 ≤ r / 4 := by linarith [hv.2]
      dsimp [s]; nlinarith
    have hs1 : s ≤ 1 := by nlinarith [hr.1, hr.2]
    set z := Real.sqrt (1 - s)
    have hz0 : 0 ≤ z := Real.sqrt_nonneg _
    have hz_sq : z ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
    have hc := northChart_coord_apply (p := (u, v)) hs1
    have hnorm_sq : ‖northPole.1 - (northChart (u, v)).1‖ ^ 2 ≤ r ^ 2 / 4 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hc.1, hc.2.1, hc.2.2, northPole,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
      have h1mz : 1 - z ≤ s := by
        have : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
        nlinarith
      have hsum : (0 - u / 4) ^ 2 + (0 - v / 4) ^ 2 + (1 - z) ^ 2 = 2 * (1 - z) := by
        dsimp [s] at hz_sq; linarith
      linarith
    have hnorm_le : ‖northPole.1 - (northChart (u, v)).1‖ ≤ r / 2 := by
      nlinarith [norm_nonneg (northPole.1 - (northChart (u, v)).1), hr.1]
    have hjord := two_div_pi_mul_geodesicDist_le_norm_sub northPole (northChart (u, v))
    have hpi4 := Real.pi_lt_four; have hpi_pos := Real.pi_pos
    have hmul := mul_le_mul_of_nonneg_left (hjord.trans hnorm_le)
      (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    have hlhs : (Real.pi / 2) * ((2 / Real.pi) * geodesicDist northPole (northChart (u, v))) =
        geodesicDist northPole (northChart (u, v)) := by field_simp [hpi_pos.ne']
    nlinarith [geodesicDist_nonneg northPole (northChart (u, v)), hr.1]
  · intro p q hp1 hp2 hq1 hq2
    rw [geodesicDist_so3]
    exact northChart_bilipschitz_box hr.1 hr.2 hp1 hp2 hq1 hq2

/-! ### 2. Dudley Entropy Integral Asymptotic Bound along the Chung Sequence -/

/-- The Chung sequence of radii $r_n = e^{-n} \lfloor e^{n^2} \rfloor^{-1}$. -/
@[expose] def chungSeqRadius (n : ℕ) : ℝ :=
  Real.exp (-(n : ℝ)) * ((Nat.floor (Real.exp ((n : ℝ) ^ 2)) : ℝ))⁻¹

/-- Unfolding of `chungSeqRadius`. -/
theorem chungSeqRadius_def (n : ℕ) :
    chungSeqRadius n = Real.exp (-(n : ℝ)) * ((Nat.floor (Real.exp ((n : ℝ) ^ 2)) : ℝ))⁻¹ := rfl

/-- Two-sided exponential bounds $e^{-n - n^2} \le r_n \le 2 e^{-n - n^2}$ for $n \ge 2$. -/
theorem chungSeqRadius_bounds {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-(n : ℝ) - (n : ℝ) ^ 2) ≤ chungSeqRadius n ∧
      chungSeqRadius n ≤ 2 * Real.exp (-(n : ℝ) - (n : ℝ) ^ 2) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hexp_ge4 : 4 ≤ Real.exp ((n : ℝ) ^ 2) := by
    have h1 := Real.add_one_le_exp ((n : ℝ) ^ 2); nlinarith
  set d : ℕ := Nat.floor (Real.exp ((n : ℝ) ^ 2))
  have hd_le : (d : ℝ) ≤ Real.exp ((n : ℝ) ^ 2) := Nat.floor_le (Real.exp_nonneg _)
  have hd_ge_half : Real.exp ((n : ℝ) ^ 2) / 2 ≤ (d : ℝ) := by
    linarith [Nat.sub_one_lt_floor (Real.exp ((n : ℝ) ^ 2))]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hexp_split : Real.exp (-(n : ℝ) - (n : ℝ) ^ 2) =
      Real.exp (-(n : ℝ)) * (Real.exp ((n : ℝ) ^ 2))⁻¹ := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_neg]
  rw [chungSeqRadius_def, hexp_split]; constructor
  · exact mul_le_mul_of_nonneg_left (inv_anti₀ hd_pos hd_le) (Real.exp_nonneg _)
  · have hinv : ((d : ℝ))⁻¹ ≤ 2 * (Real.exp ((n : ℝ) ^ 2))⁻¹ := by
      rw [inv_le_comm₀ hd_pos (by positivity)]
      have : (2 * (Real.exp ((n : ℝ) ^ 2))⁻¹)⁻¹ = Real.exp ((n : ℝ) ^ 2) / 2 := by
        field_simp [(Real.exp_pos _).ne']
      linarith
    calc Real.exp (-(n : ℝ)) * ((d : ℝ))⁻¹
        ≤ Real.exp (-(n : ℝ)) * (2 * (Real.exp ((n : ℝ) ^ 2))⁻¹) :=
          mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg _)
      _ = 2 * (Real.exp (-(n : ℝ)) * (Real.exp ((n : ℝ) ^ 2))⁻¹) := by ring

private lemma dudley_integrand_pointwise_le {C_cov C_D M₀ r_n D_n L_n : ℝ} {n : ℕ}
    (hC_cov : 0 < C_cov) (hC_D : 0 < C_D) (hM₀_pos : 0 < M₀)
    (hn4 : (4 : ℝ) ≤ (n : ℝ))
    (hr_pos : 0 < r_n) (hr_ge : Real.exp (-(n : ℝ) - (n : ℝ) ^ 2) ≤ r_n)
    (hD_eq : D_n = C_D * Real.sqrt (n : ℝ) * r_n) (hDn_lt1 : D_n < 1)
    (hL_eq : L_n = r_n * (M₀ ^ (1 / 3 : ℝ) * (n : ℝ)))
    (hM₀_cov : C_cov * (2 * C_D + 1) ≤ M₀) (hM₀_8 : 8 * C_D ^ 3 ≤ M₀)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) D_n) :
    Real.sqrt (Real.log (max 1 (C_cov * psi r_n ε))) ≤
      Real.sqrt 3 * Real.sqrt (-Real.log (L_n⁻¹ * ε)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hL_pos : 0 < L_n := by rw [hL_eq]; positivity
  rcases eq_or_lt_of_le hε.1 with rfl | hε0
  · simp [psi_def]
  have hε1 : ε < 1 := lt_of_le_of_lt hε.2 hDn_lt1
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = ε / r_n := ⟨_, rfl⟩
  have hs0 : 0 < s := hs_def ▸ div_pos hε0 hr_pos
  have hε_eq : ε = r_n * s := by rw [hs_def]; field_simp [hr_pos.ne']
  have hs_le : s ≤ C_D * Real.sqrt (n : ℝ) := by
    rw [hs_def, div_le_iff₀ hr_pos, ← hD_eq]; exact hε.2
  have hs_le_n : s ≤ C_D * (n : ℝ) := hs_le.trans (mul_le_mul_of_nonneg_left
    (by nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt hn_pos.le]) hC_D.le)
  have hlog_rn : -Real.log r_n ≤ 2 * (n : ℝ) ^ 2 := by
    have h1 := Real.log_le_log (Real.exp_pos _) hr_ge; rw [Real.log_exp] at h1; nlinarith
  have hlog_s : -Real.log s ≤ s⁻¹ := by
    by_cases hs1 : 1 ≤ s
    · linarith [Real.log_nonneg hs1, inv_pos.mpr hs0]
    · rw [← Real.log_inv]; exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hs0)).trans (by linarith)
  have habs_log_ε : |Real.log ε| ≤ 2 * (n : ℝ) ^ 2 + s⁻¹ := by
    rw [abs_of_neg (Real.log_neg hε0 hε1), hε_eq, Real.log_mul hr_pos.ne' hs0.ne']; linarith
  have hL_cubed : (L_n / ε) ^ 3 = M₀ * (n : ℝ) ^ 3 / s ^ 3 := by
    rw [hL_eq, hε_eq, mul_div_mul_left _ _ hr_pos.ne', div_pow, mul_pow,
      ← Real.rpow_natCast (M₀ ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hM₀_pos.le]
    norm_num
  have hpsi_bd : C_cov * psi r_n ε ≤ (L_n / ε) ^ 3 := by
    rw [psi_eq_mul, hL_cubed,
      show C_cov * (r_n ^ 2 * |Real.log ε| / ε ^ 2) = C_cov * |Real.log ε| / s ^ 2 by
        rw [hε_eq]; field_simp [hr_pos.ne', hs0.ne'],
      div_le_div_iff₀ (sq_pos_of_pos hs0) (pow_pos hs0 3)]
    have hnum : C_cov * |Real.log ε| * s ≤ M₀ * (n : ℝ) ^ 3 := by
      calc C_cov * |Real.log ε| * s ≤ C_cov * (2 * (n : ℝ) ^ 2 + s⁻¹) * s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs_log_ε hC_cov.le) hs0.le
        _ = 2 * C_cov * (n : ℝ) ^ 2 * s + C_cov := by field_simp [hs0.ne']
        _ ≤ 2 * C_cov * (n : ℝ) ^ 2 * (C_D * (n : ℝ)) + C_cov * (n : ℝ) ^ 3 := by
            have := mul_le_mul_of_nonneg_left hs_le_n (by positivity : 0 ≤ 2 * C_cov * (n : ℝ) ^ 2)
            have := mul_le_mul_of_nonneg_left (by nlinarith : (1 : ℝ) ≤ (n : ℝ) ^ 3) hC_cov.le
            linarith
        _ = C_cov * (2 * C_D + 1) * (n : ℝ) ^ 3 := by ring
        _ ≤ M₀ * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hM₀_cov (by positivity)
    calc C_cov * |Real.log ε| * s ^ 3 = (C_cov * |Real.log ε| * s) * s ^ 2 := by ring
      _ ≤ (M₀ * (n : ℝ) ^ 3) * s ^ 2 := mul_le_mul_of_nonneg_right hnum (sq_nonneg s)
      _ = M₀ * (n : ℝ) ^ 3 * s ^ 2 := by ring
  have hone_le_cub : 1 ≤ (L_n / ε) ^ 3 := by
    rw [hL_cubed, one_le_div (pow_pos hs0 3)]
    have hs3 : s ^ 3 ≤ C_D ^ 3 * (n : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ hs0.le hs_le_n 3; rwa [mul_pow] at this
    nlinarith [pow_pos hn_pos 3, pow_pos hC_D 3]
  have hlog_le : Real.log (max 1 (C_cov * psi r_n ε)) ≤ 3 * (-Real.log (L_n⁻¹ * ε)) := by
    have h1 := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (max_le hone_le_cub hpsi_bd)
    rw [Real.log_pow, show Real.log (L_n / ε) = -Real.log (L_n⁻¹ * ε) by
      rw [← show (L_n / ε)⁻¹ = L_n⁻¹ * ε by field_simp [hL_pos.ne', hε0.ne'],
        Real.log_inv, neg_neg]] at h1
    exact_mod_cast h1
  calc Real.sqrt (Real.log (max 1 (C_cov * psi r_n ε)))
      ≤ Real.sqrt (3 * (-Real.log (L_n⁻¹ * ε))) := Real.sqrt_le_sqrt hlog_le
    _ = Real.sqrt 3 * Real.sqrt (-Real.log (L_n⁻¹ * ε)) := Real.sqrt_mul zero_le_three _

/-- Dudley entropy integral upper bound along the Chung sequence $r_n$: for
$D_n = C_D \sqrt{n}\, r_n$,
$\int_0^{D_n} \sqrt{\ln \max(1, C_{\mathrm{cov}} \psi(r_n, \varepsilon))}\,d\varepsilon \le
C_{\mathrm{ent}} \sqrt{r_n^2 n \ln n}$ for all sufficiently large $n$. -/
theorem dudley_entropy_integral_crit_bound {C_cov C_D : ℝ} (hC_cov : 0 < C_cov) (hC_D : 0 < C_D) :
    ∃ (C_ent : ℝ) (N₀ : ℕ), 0 < C_ent ∧ ∀ n : ℕ, N₀ ≤ n →
      let r_n := chungSeqRadius n
      let D_n := C_D * Real.sqrt (n : ℝ) * r_n
      (∫ ε in Set.Ioc (0 : ℝ) D_n,
        Real.sqrt (Real.log (max 1 (C_cov * psi r_n ε)))) ≤
        C_ent * Real.sqrt (r_n ^ 2 * (n : ℝ) * Real.log (n : ℝ)) := by
  let M₀ : ℝ := max 1 (max (C_cov * (2 * C_D + 1)) (8 * C_D ^ 3))
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _; have hM₀_pos : 0 < M₀ := by linarith
  let c₀ : ℝ := 1 + 1 / (2 * |Real.log (1 / 2)|)
  let C_ent : ℝ := Real.sqrt 3 * c₀ * C_D
  let N₀ : ℕ := max 4 (max (⌈4 * C_D + 4⌉₊ + 1) (⌈(M₀ / C_D ^ 3) ^ 2⌉₊ + 2))
  refine ⟨C_ent, N₀, by dsimp [C_ent, c₀]; positivity, fun n hn ↦ ?_⟩; dsimp only
  obtain ⟨r_n, hr_eq⟩ : ∃ r_n : ℝ, r_n = chungSeqRadius n := ⟨_, rfl⟩
  obtain ⟨D_n, hD_eq⟩ : ∃ D_n : ℝ, D_n = C_D * Real.sqrt (n : ℝ) * r_n := ⟨_, rfl⟩
  rw [← hr_eq, ← hD_eq]
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hr_bds := hr_eq ▸ chungSeqRadius_bounds (by omega : 2 ≤ n)
  have hr_pos : 0 < r_n := lt_of_lt_of_le (Real.exp_pos _) hr_bds.1
  have hDn_pos : 0 < D_n := by rw [hD_eq]; positivity
  have hDn_lt1 : D_n < 1 := by
    have h1 := Real.add_one_le_exp ((n : ℝ) ^ 2)
    have h3 : (⌈4 * C_D + 4⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hexp_n2 : 2 * C_D * (n : ℝ) + 4 ≤ Real.exp ((n : ℝ) ^ 2) := by
      nlinarith [Nat.le_ceil (4 * C_D + 4)]
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt hn_pos.le]
    have hr_le : r_n ≤ 2 * (Real.exp ((n : ℝ) ^ 2))⁻¹ := by
      calc r_n ≤ 2 * Real.exp (-(n : ℝ) - (n : ℝ) ^ 2) := hr_bds.2
        _ = 2 * ((Real.exp (n : ℝ))⁻¹ * (Real.exp ((n : ℝ) ^ 2))⁻¹) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_neg]
        _ ≤ 2 * (1 * (Real.exp ((n : ℝ) ^ 2))⁻¹) := by
            gcongr; exact inv_le_one_of_one_le₀ (Real.one_le_exp hn_pos.le)
        _ = 2 * (Real.exp ((n : ℝ) ^ 2))⁻¹ := by ring
    calc D_n = C_D * Real.sqrt (n : ℝ) * r_n := hD_eq
      _ ≤ C_D * (n : ℝ) * (2 * (Real.exp ((n : ℝ) ^ 2))⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le hC_D.le) hr_le hr_pos.le (by positivity)
      _ = (2 * C_D * (n : ℝ)) / Real.exp ((n : ℝ) ^ 2) := by ring
      _ < 1 := (div_lt_one (Real.exp_pos _)).mpr (by linarith)
  obtain ⟨L_n, hL_eq⟩ : ∃ L_n : ℝ, L_n = r_n * (M₀ ^ (1 / 3 : ℝ) * (n : ℝ)) := ⟨_, rfl⟩
  have hL_pos : 0 < L_n := by rw [hL_eq]; positivity
  obtain ⟨a_n, ha_eq⟩ : ∃ a_n : ℝ, a_n = D_n / L_n := ⟨_, rfl⟩
  have ha_pos : 0 < a_n := by rw [ha_eq]; positivity
  have ha_le_half : a_n ≤ 1 / 2 := by
    have hM₀_8 : 8 * C_D ^ 3 ≤ M₀ := (le_max_right _ _).trans (le_max_right _ _)
    have hM₀_rpow : 2 * C_D ≤ M₀ ^ (1 / 3 : ℝ) := le_of_pow_le_pow_left₀ (n := 3) (by norm_num)
      (by positivity) (by
        rw [← Real.rpow_natCast (M₀ ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hM₀_pos.le]
        norm_num; linarith)
    have hsqrt_le_half_n : Real.sqrt (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
      nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt hn_pos.le]
    have ha_simp : a_n = (C_D * Real.sqrt (n : ℝ)) / (M₀ ^ (1 / 3 : ℝ) * (n : ℝ)) := by
      rw [ha_eq, hD_eq, hL_eq]; field_simp [hr_pos.ne', hM₀_pos.ne', hn_pos.ne']
    rw [ha_simp, div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [Real.rpow_nonneg hM₀_pos.le (1 / 3 : ℝ)]
  have hpt : ∀ ε ∈ Set.Icc (0 : ℝ) D_n,
      Real.sqrt (Real.log (max 1 (C_cov * psi r_n ε))) ≤
        Real.sqrt 3 * Real.sqrt (-Real.log (L_n⁻¹ * ε)) := fun ε hε ↦
    dudley_integrand_pointwise_le hC_cov hC_D hM₀_pos hn_real hr_pos hr_bds.1 hD_eq hDn_lt1
      hL_eq ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) hε
  have hint_rhs : IntervalIntegrable
      (fun ε : ℝ ↦ Real.sqrt 3 * Real.sqrt (-Real.log (L_n⁻¹ * ε))) volume 0 D_n := by
    have hcomp := ((Real.intervalIntegrable_rpow_mul_sqrt_neg_log (p := 0) (a := a_n)
      zero_lt_one ha_pos).const_mul (Real.sqrt 3)).comp_mul_left (c := L_n⁻¹)
    simp only [neg_zero, Real.rpow_zero, one_mul] at hcomp
    rwa [zero_div, show a_n / L_n⁻¹ = D_n by rw [ha_eq]; field_simp [hL_pos.ne']] at hcomp
  have hmeas_lhs : Measurable (fun ε : ℝ ↦ Real.sqrt (Real.log (max 1 (C_cov * psi r_n ε)))) := by
    have hpsi_m : Measurable (fun ε : ℝ ↦ psi r_n ε) := by
      simp_rw [psi_eq_mul]
      exact (measurable_const.mul Real.measurable_log.norm).div (measurable_id.pow_const 2)
    exact Real.continuous_sqrt.measurable.comp
      (Real.measurable_log.comp (measurable_const.max (measurable_const.mul hpsi_m)))
  have hint_lhs : IntervalIntegrable
      (fun ε : ℝ ↦ Real.sqrt (Real.log (max 1 (C_cov * psi r_n ε)))) volume 0 D_n := by
    refine hint_rhs.mono_fun hmeas_lhs.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc] with ε hε
    rw [uIoc_of_le hDn_pos.le] at hε
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact hpt ε (Ioc_subset_Icc_self hε)
  rw [← intervalIntegral.integral_of_le hDn_pos.le]
  have hmono_int := intervalIntegral.integral_mono_on hDn_pos.le hint_lhs hint_rhs hpt
  have hscale : (∫ ε in (0 : ℝ)..D_n, Real.sqrt 3 * Real.sqrt (-Real.log (L_n⁻¹ * ε))) =
      Real.sqrt 3 * L_n * ∫ u in (0 : ℝ)..a_n, u ^ (-(0 : ℝ)) * Real.sqrt (-Real.log u) := by
    rw [intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.mul_integral_comp_mul_left
      (f := fun u : ℝ ↦ Real.sqrt (-Real.log u)) (a := (0 : ℝ)) (b := D_n) (c := L_n⁻¹)
    rw [mul_zero, show L_n⁻¹ * D_n = a_n by rw [ha_eq]; field_simp [hL_pos.ne']] at hcomp
    rw [← show (∫ u in (0 : ℝ)..a_n, Real.sqrt (-Real.log u)) =
        ∫ u in (0 : ℝ)..a_n, u ^ (-(0 : ℝ)) * Real.sqrt (-Real.log u) from
      intervalIntegral.integral_congr fun u _ ↦ by simp, ← hcomp, ← mul_assoc]
    congr 1; field_simp [hL_pos.ne']
  have hlambert := Real.integral_rpow_mul_sqrt_neg_log_le (p := 0) (a := a_n) (a₀ := 1 / 2)
    zero_lt_one ha_pos ha_le_half (by norm_num)
  simp only [sub_zero, Real.rpow_one] at hlambert
  rw [show 1 / 1 + 1 / (2 * 1 ^ 2 * |Real.log (1 / 2)|) = c₀ by dsimp [c₀]; norm_num] at hlambert
  have hLa : L_n * a_n = D_n := by rw [ha_eq]; field_simp [hL_pos.ne']
  have hlog_an : -Real.log a_n ≤ Real.log (n : ℝ) := by
    have hsqrt_rpow : Real.sqrt (n : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hn_pos.le, div_eq_mul_inv]
      have h1 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hpos_rpow : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      field_simp [hpos_rpow.ne']; linarith
    have ha_simp : a_n = C_D * M₀ ^ (-(1 / 3 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have ha1 : a_n = (C_D * Real.sqrt (n : ℝ)) / (M₀ ^ (1 / 3 : ℝ) * (n : ℝ)) := by
        rw [ha_eq, hD_eq, hL_eq]; field_simp [hr_pos.ne', hM₀_pos.ne', hn_pos.ne']
      rw [ha1, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hM₀_pos.le, ← hsqrt_rpow]; ring
    have h3 : (⌈(M₀ / C_D ^ 3) ^ 2⌉₊ : ℝ) + 2 ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hn_ge_const : (M₀ / C_D ^ 3) ^ 2 ≤ (n : ℝ) := by
      linarith [Nat.le_ceil ((M₀ / C_D ^ 3) ^ 2)]
    have hpow6 : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 6 ≤ (C_D * M₀ ^ (-(1 / 3 : ℝ))) ^ 6 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 6, ← Real.rpow_mul hn_pos.le,
        mul_pow, ← Real.rpow_natCast (M₀ ^ (-(1 / 3 : ℝ))) 6, ← Real.rpow_mul hM₀_pos.le]
      norm_num
      rw [inv_eq_one_div, ← div_eq_mul_inv,
        div_le_div_iff₀ (pow_pos hn_pos 3) (sq_pos_of_pos hM₀_pos)]
      have h4 : M₀ ^ 2 ≤ C_D ^ 6 * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hn_ge_const (pow_nonneg hC_D.le 6)
        have heq : C_D ^ 6 * (M₀ / C_D ^ 3) ^ 2 = M₀ ^ 2 := by field_simp [hC_D.ne']
        linarith
      have hn_le_n3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
      nlinarith [h4, hn_le_n3, pow_pos hC_D 6]
    have hinv_le_an : (n : ℝ)⁻¹ ≤ a_n := by
      rw [ha_simp]
      calc (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_neg_one]; congr 1; norm_num
        _ ≤ (C_D * M₀ ^ (-(1 / 3 : ℝ))) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow6)
              (Real.rpow_nonneg hn_pos.le _)
    have hlog := Real.log_le_log (inv_pos.mpr hn_pos) hinv_le_an
    rw [Real.log_inv] at hlog; linarith
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  calc (∫ ε in (0 : ℝ)..D_n, Real.sqrt (Real.log (max 1 (C_cov * psi r_n ε))))
      ≤ Real.sqrt 3 * L_n * (c₀ * a_n * Real.sqrt (-Real.log a_n)) := by
          rw [hscale] at hmono_int
          exact hmono_int.trans (mul_le_mul_of_nonneg_left hlambert (by positivity))
    _ = Real.sqrt 3 * c₀ * D_n * Real.sqrt (-Real.log a_n) := by
          rw [show Real.sqrt 3 * L_n * (c₀ * a_n * Real.sqrt (-Real.log a_n)) =
            Real.sqrt 3 * c₀ * (L_n * a_n) * Real.sqrt (-Real.log a_n) by ring, hLa]
    _ ≤ Real.sqrt 3 * c₀ * D_n * Real.sqrt (Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_an) (by positivity)
    _ = C_ent * (r_n * Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
          dsimp [C_ent]; rw [hD_eq]; ring
    _ = C_ent * Real.sqrt (r_n ^ 2 * (n : ℝ) * Real.log (n : ℝ)) := by
          congr 1; rw [Real.sqrt_mul (mul_nonneg (sq_nonneg r_n) hn_pos.le),
            Real.sqrt_mul (sq_nonneg r_n), Real.sqrt_sq hr_pos.le]

/-- Asymptotic dominance of the Dudley entropy bound over $\phi(r_n)^{-1}$: for any
$C_{\mathrm{ent}} \in \mathbb{R}$,
$C_{\mathrm{ent}} \sqrt{r_n^2 n \ln n} \le \frac{1}{2} \phi(r_n)^{-1}$
for all sufficiently large $n$. -/
theorem dudley_bound_le_half_inv_phi (C_ent : ℝ) :
    ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      let r_n := chungSeqRadius n
      C_ent * Real.sqrt (r_n ^ 2 * (n : ℝ) * Real.log (n : ℝ)) ≤ (1 / 2) * (phi r_n)⁻¹ := by
  let N₁ : ℕ := max (192 ^ 4) (⌈(4 * C_ent ^ 2) ^ 2⌉₊ + 1)
  refine ⟨N₁, fun n hn ↦ ?_⟩; dsimp only
  set r_n : ℝ := chungSeqRadius n
  have hn_big : (192 ^ 4 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hr_bds := chungSeqRadius_bounds (by linarith [le_trans (le_max_left _ _) hn] : 2 ≤ n)
  have hr_pos : 0 < r_n := lt_of_lt_of_le (Real.exp_pos _) hr_bds.1
  have hr_le_exp : r_n ≤ Real.exp (-(n : ℝ) ^ 2) := by
    calc r_n ≤ 2 * Real.exp (-(n : ℝ) - (n : ℝ) ^ 2) := hr_bds.2
      _ = (2 * (Real.exp (n : ℝ))⁻¹) * Real.exp (-(n : ℝ) ^ 2) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]; ring
      _ ≤ 1 * Real.exp (-(n : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          have h1 : (2 : ℝ) ≤ Real.exp (n : ℝ) := by linarith [Real.add_one_le_exp (n : ℝ)]
          rw [mul_inv_le_iff₀ (Real.exp_pos _), one_mul]; exact h1
      _ = Real.exp (-(n : ℝ) ^ 2) := one_mul _
  have habs_log_ge : (n : ℝ) ^ 2 ≤ |Real.log r_n| := by
    have h1 := Real.log_le_log hr_pos hr_le_exp; rw [Real.log_exp] at h1
    rw [abs_of_neg (by nlinarith)]; linarith
  have habs_log_le : |Real.log r_n| ≤ (n : ℝ) ^ 3 := by
    have h1 := Real.log_le_log (Real.exp_pos _) hr_bds.1; rw [Real.log_exp] at h1
    have hlog_neg : Real.log r_n < 0 :=
      Real.log_neg hr_pos (lt_of_le_of_lt hr_le_exp (Real.exp_lt_one_iff.mpr (by nlinarith)))
    rw [abs_of_neg hlog_neg]; nlinarith
  have habs_log_pos : 0 < |Real.log r_n| := by nlinarith
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog_abs_ge : Real.log (n : ℝ) ≤ Real.log |Real.log r_n| :=
    Real.log_le_log hn_pos (by nlinarith)
  have hlog_abs_pos : 0 < Real.log |Real.log r_n| := lt_of_lt_of_le hlog_n_pos hlog_abs_ge
  have hphi_pos : 0 < phi r_n := by
    rw [phi_def]
    exact Real.sqrt_pos.mpr (div_pos hlog_abs_pos (mul_pos (sq_pos_of_pos hr_pos) habs_log_pos))
  have hC_ent_le : 4 * C_ent ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h3 : (⌈(4 * C_ent ^ 2) ^ 2⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hn
    have hsq : (4 * C_ent ^ 2) ^ 2 ≤ ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
      norm_num; linarith [Nat.le_ceil ((4 * C_ent ^ 2) ^ 2)]
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hn_pos.le _) hsq
  have hlog_abs_le3 : Real.log |Real.log r_n| ≤ 3 * Real.log (n : ℝ) := by
    calc Real.log |Real.log r_n|
        ≤ Real.log ((n : ℝ) ^ 3) := Real.log_le_log habs_log_pos habs_log_le
      _ = 3 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog_n_le : Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have hpow8 : ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 8 = (n : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul hn_pos.le]; norm_num
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 8 : ℝ))
    have h2 : Real.log (n : ℝ) = 8 * Real.log ((n : ℝ) ^ (1 / 8 : ℝ)) := by
      conv_lhs => rw [← hpow8, Real.log_pow]; norm_num
    linarith
  have h192_le : 192 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hpow4 : (192 : ℝ) ^ 4 ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hn_pos.le]
      have hexp4 : ((1 / 4 : ℝ) * (4 : ℕ)) = 1 := by norm_num
      rw [hexp4, Real.rpow_one]; exact hn_big
    exact le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (Real.rpow_nonneg hn_pos.le _) hpow4
  have hlog_prod_le : Real.log (n : ℝ) * Real.log |Real.log r_n| ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    calc Real.log (n : ℝ) * Real.log |Real.log r_n|
        ≤ Real.log (n : ℝ) * (3 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_abs_le3 hlog_n_pos.le
      _ = 3 * Real.log (n : ℝ) ^ 2 := by ring
      _ ≤ 3 * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by
          gcongr
      _ = 192 * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by ring
      _ = 192 * (n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right h192_le (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
  have hsq_le : (C_ent * Real.sqrt (r_n ^ 2 * (n : ℝ) * Real.log (n : ℝ))) ^ 2 ≤
      ((1 / 2) * (phi r_n)⁻¹) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, inv_pow, phi_def,
      Real.sq_sqrt (by positivity),
      show ((1 / 2 : ℝ) ^ 2 * (Real.log |Real.log r_n| / (r_n ^ 2 * |Real.log r_n|))⁻¹) =
        (r_n ^ 2 * |Real.log r_n|) / (4 * Real.log |Real.log r_n|) by
          field_simp [hlog_abs_pos.ne']; ring,
      le_div_iff₀ (mul_pos (by norm_num) hlog_abs_pos)]
    have hcoeff : (4 * C_ent ^ 2) * (n : ℝ) * (Real.log (n : ℝ) * Real.log |Real.log r_n|) ≤
        (n : ℝ) ^ 2 := by
      calc (4 * C_ent ^ 2) * (n : ℝ) * (Real.log (n : ℝ) * Real.log |Real.log r_n|)
          ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hC_ent_le hn_pos.le) hlog_prod_le
              (by positivity) (by positivity)
        _ = ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) := by ring
        _ = (n : ℝ) ^ 2 := by
            rw [← Real.rpow_add hn_pos]; norm_num; ring
    calc C_ent ^ 2 * (r_n ^ 2 * (n : ℝ) * Real.log (n : ℝ)) * (4 * Real.log |Real.log r_n|)
        = r_n ^ 2 * ((4 * C_ent ^ 2) * (n : ℝ) * (Real.log (n : ℝ) * Real.log |Real.log r_n|)) := by
          ring
      _ ≤ r_n ^ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hcoeff (sq_nonneg r_n)
      _ ≤ r_n ^ 2 * |Real.log r_n| := mul_le_mul_of_nonneg_left habs_log_ge (sq_nonneg r_n)
  nlinarith [Real.sqrt_nonneg (r_n ^ 2 * (n : ℝ) * Real.log (n : ℝ)), inv_nonneg.mpr hphi_pos.le]

end Papers.arxiv_2508_08562
