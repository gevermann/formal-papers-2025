module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvra Kanti Chakraborty, Atanu Manna,
   "Extending Hridaya Kolam to Even-Ordered Dot Patterns and Their Applications",
   arXiv:2507.02874 (v1), https://arxiv.org/abs/2507.02874v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2507_02874.EulerianWalk
public import Papers.arxiv_2507_02874.KolamMatrix

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Polar Coordinate Generation Algorithm, Euclidean Symmetry, and Circular-Arc Curves

This module formalizes Subsection 3.3 (Algorithm 1, `1MainTEX.tex`, lines 371–408), Subsection 3.4
(Table 1 coprimality verification), Subsection 3.5 (`1MainTEX.tex`, lines 594–630), and
Subsection 3.6 (`1MainTEX.tex`, lines 632–658, Figure 12) of Suvra Kanti Chakraborty and Atanu
Manna, *Extending Hridaya Kolam to Even-Ordered Dot Patterns and Their Applications*
(`arXiv:2507.02874v1`).

## Main declarations

- `Papers.arxiv_2507_02874.extendedSeq`: the $n$-fold repetition $S'$ of the $m$-term modular
  generator sequence (`Algorithm 1`, line 392), bridged to `kolamMatrix` via
  `getElem_extendedSeq_eq_kolamMatrix`.
- `Papers.arxiv_2507_02874.kolamPolarList`: the $(m \cdot n + 1)$-element list of polar
  coordinates $(r_i, \theta_i)$ returned by `Algorithm 1`, closed by appending the initial point
  $(m, 0)$ at the end, bridged to `extendedSeq` (`getElem_kolamPolarList`) and `stepVertex`
  (`polarStep_eq_stepVertex`).
- `Papers.arxiv_2507_02874.polarToEuclidean`, `Papers.arxiv_2507_02874.rotate2D`, and
  `Papers.arxiv_2507_02874.rotate2D_deltaTheta_polarStep`: conversion to
  `EuclideanSpace ℝ (Fin 2)` and Euclidean $n$-fold rotational symmetry by
  $\Delta\theta = 2\pi / n$.
- `Papers.arxiv_2507_02874.polarStep_euclidean_injective`: when $m > 0$, $n > 0$, and
  $\gcd(m, n) = 1$, the first $m \cdot n$ polar points map injectively to distinct points in
  `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2507_02874.table1_even_coprime_pairs` and
  `Papers.arxiv_2507_02874.extended_arm_counts_m20`: verification of the even-dot coprimality
  hypotheses for Table 1 / Subsection 3.4 and Subsection 3.5 (`Figure 11`).
- `Papers.arxiv_2507_02874.circularArcPoint`, `Papers.arxiv_2507_02874.circularArcCenter`,
  `Papers.arxiv_2507_02874.circularArcRadius`, and
  `Papers.arxiv_2507_02874.norm_circularArcPoint_sub_center`: exact rational circular-arc
  parameterization using the outward right normal (`rightNormal`), together with outward/inward
  bulge theorems on consecutive Kolam steps (`inner_midpoint_rightNormal_kolamStep_pos`,
  `circularArcPoint_outward_norm_gt`, `circularArcPoint_inward_inner_neg`) and the
  `figure12_m4_n5_arcs_witness` instantiation for $(m, n) = (4, 5)$.

## Source correspondence

- Section 3 (`1MainTEX.tex`, line 218): row-major equivalence between $S'$ and the $m \times n$
  Kolam matrix.
- Algorithm 1 (`1MainTEX.tex`, lines 374–408): computation of $\Delta\theta = 2\pi / n$, $S$,
  $S'$, $(r_i, \theta_i)$, closing point $C[0]$, and $n$-fold rotational symmetry.
- Subsection 3.4 / Table 1 and Subsection 3.5 (`1MainTEX.tex`, lines 594–630): coprime even-dot
  parameter tables including $m = 20$ with $n \in \{7, 13, 19, 23, 27, 91\}$.
- Subsection 3.6 (`1MainTEX.tex`, lines 632–658, Figure 12): outward-bulging, straight-line, and
  inward-bulging circular arcs between consecutive Kolam vertices.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_02874

/-- Extended sequence $S'$ formed by repeating `generatorList m n` $n$ times (`Algorithm 1`,
line 392). -/
def extendedSeq (m n : ℕ) : List ℕ :=
  (List.replicate n (generatorList m n)).flatten

/-- Unfolding lemma for `extendedSeq`. -/
lemma extendedSeq_def (m n : ℕ) :
    extendedSeq m n = (List.replicate n (generatorList m n)).flatten := by
  unfold extendedSeq
  rfl

/-- Length of `extendedSeq m n` is $m \cdot n$. -/
@[simp]
theorem length_extendedSeq (m n : ℕ) : (extendedSeq m n).length = m * n := by
  simp [extendedSeq_def, Nat.mul_comm]

private theorem getElem_flatten_replicate {α : Type*} (k m : ℕ) (l : List α)
    (hl : l.length = m) (i : ℕ) (hi : i < (List.replicate k l).flatten.length) :
    (List.replicate k l).flatten[i] = l[i % m]'(by
      have hm : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · simp [hl] at hi
        · exact h
      rw [hl]
      exact Nat.mod_lt i hm) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
      simp only [List.replicate_succ, List.flatten_cons]
      by_cases him : i < m
      · have hlt : i < l.length := hl ▸ him
        rw [List.getElem_append_left hlt]
        congr 1
        exact (Nat.mod_eq_of_lt him).symm
      · have hle : l.length ≤ i := hl ▸ Nat.not_lt.mp him
        rw [List.getElem_append_right hle]
        have hi' : i - l.length < (List.replicate k l).flatten.length := by
          simp only [List.replicate_succ, List.flatten_cons, List.length_append] at hi
          omega
        rw [ih (i - l.length) hi']
        congr 1
        have hsub : i - l.length = i - m := by rw [hl]
        rw [hsub, ← Nat.mod_eq_sub_mod (Nat.not_lt.mp him)]

/-- Entry $i < m \cdot n$ of `extendedSeq m n` equals `modularSeq m n (i % m)`. -/
theorem getElem_extendedSeq {m n i : ℕ} (hi : i < (extendedSeq m n).length) :
    (extendedSeq m n)[i] = modularSeq m n (i % m) := by
  have hi' : i < (List.replicate n (generatorList m n)).flatten.length := by
    simpa [extendedSeq_def] using hi
  simp only [extendedSeq_def]
  rw [getElem_flatten_replicate n m (generatorList m n) (length_generatorList m n) i hi',
    getElem_generatorList]

/-- Angular step $\Delta\theta = 2\pi / n$ (`Algorithm 1`, line 380). -/
noncomputable def deltaTheta (n : ℕ) : ℝ :=
  2 * Real.pi / (n : ℝ)

/-- Polar coordinate pair $(r_i, \theta_i)$ computed at step $i$ of `Algorithm 1`
(lines 396–397). -/
noncomputable def polarStep (m n i : ℕ) : ℝ × ℝ :=
  ((modularSeq m n (i % m) : ℝ), ((i % n : ℕ) : ℝ) * deltaTheta n)

/-- Complete closed list of $(m \cdot n + 1)$ polar coordinates returned by `Algorithm 1`
(lines 393–402), with $C[0]$ appended at the end to close the loop. -/
noncomputable def kolamPolarList (m n : ℕ) : List (ℝ × ℝ) :=
  ((List.range (m * n)).map (polarStep m n)) ++ [polarStep m n 0]

/-- Unfolding lemma for `kolamPolarList`. -/
lemma kolamPolarList_def (m n : ℕ) :
    kolamPolarList m n = ((List.range (m * n)).map (polarStep m n)) ++ [polarStep m n 0] := by
  unfold kolamPolarList
  rfl

/-- Length of `kolamPolarList m n` is $m \cdot n + 1$. -/
@[simp]
theorem length_kolamPolarList (m n : ℕ) : (kolamPolarList m n).length = m * n + 1 := by
  simp [kolamPolarList_def]

/-- Initial polar coordinate $C[0]$ is $(m, 0)$ when $m > 0$ and $n > 0$. -/
theorem head_kolamPolarList {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (kolamPolarList m n)[0]'(by simp) = ((m : ℝ), 0) := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  simp [kolamPolarList_def, polarStep, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn, hmn]

/-- Final polar coordinate $C[m \cdot n]$ equals $C[0]$, closing the loop (`Algorithm 1`,
line 401). -/
theorem last_kolamPolarList {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (kolamPolarList m n)[m * n]'(by simp) = (kolamPolarList m n)[0]'(by simp) := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  simp [kolamPolarList_def, hmn]

/-- Conversion from polar coordinates $(r, \theta)$ to Cartesian points in the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polarToEuclidean (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2]

/-- Squared Euclidean norm of `polarToEuclidean (r, θ)` equals $r^2$. -/
theorem norm_sq_polarToEuclidean (r θ : ℝ) :
    ‖polarToEuclidean (r, θ)‖ ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, polarToEuclidean, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
  calc
    (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
    _ = r ^ 2 := mul_one _

/-- Euclidean norm of `polarToEuclidean (r, θ)` equals $r$ when $0 \le r$. -/
theorem norm_polarToEuclidean {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖polarToEuclidean (r, θ)‖ = r := by
  have hsq : ‖polarToEuclidean (r, θ)‖ ^ 2 = r ^ 2 := norm_sq_polarToEuclidean r θ
  nlinarith [norm_nonneg (polarToEuclidean (r, θ))]

private theorem eq_of_cos_sin_eq_of_mem_Ico {θ₁ θ₂ : ℝ}
    (h1_lo : 0 ≤ θ₁) (h1_hi : θ₁ < 2 * Real.pi)
    (h2_lo : 0 ≤ θ₂) (h2_hi : θ₂ < 2 * Real.pi)
    (hcos : Real.cos θ₁ = Real.cos θ₂) (hsin : Real.sin θ₁ = Real.sin θ₂) :
    θ₁ = θ₂ := by
  by_cases hp1 : θ₁ ≤ Real.pi <;> by_cases hp2 : θ₂ ≤ Real.pi
  · exact Real.injOn_cos ⟨h1_lo, hp1⟩ ⟨h2_lo, hp2⟩ hcos
  · have hs1 : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi h1_lo hp1
    have hs2 : 0 < Real.sin (2 * Real.pi - θ₂) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_two_pi_sub] at hs2
    linarith
  · have hs1 : 0 < Real.sin (2 * Real.pi - θ₁) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_two_pi_sub] at hs1
    have hs2 : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_nonneg_of_le_pi h2_lo hp2
    linarith
  · have hq1 : 2 * Real.pi - θ₁ ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    have hq2 : 2 * Real.pi - θ₂ ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    have hcos' : Real.cos (2 * Real.pi - θ₁) = Real.cos (2 * Real.pi - θ₂) := by
      rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos]
    have hsub := Real.injOn_cos hq1 hq2 hcos'
    linarith

/-- When $m > 0$, $n > 0$, and $\gcd(m, n) = 1$, the $m \cdot n$ steps of `Algorithm 1` map to
pairwise distinct points in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
theorem polarStep_euclidean_injective {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) :
    Function.Injective fun i : Fin (m * n) ↦ polarToEuclidean (polarStep m n i.val) := by
  intro i₁ i₂ h
  have hr_eq : (modularSeq m n (i₁.val % m) : ℝ) = (modularSeq m n (i₂.val % m) : ℝ) := by
    have hnorm := congrArg norm h
    dsimp only at hnorm
    unfold polarStep at hnorm
    rw [norm_polarToEuclidean (Nat.cast_nonneg _), norm_polarToEuclidean (Nat.cast_nonneg _)]
      at hnorm
    exact hnorm
  have hr_nat : modularSeq m n (i₁.val % m) = modularSeq m n (i₂.val % m) :=
    Nat.cast_injective hr_eq
  have hr_pos : 0 < (modularSeq m n (i₁.val % m) : ℝ) := by
    have h1 := (Finset.mem_Icc.mp (modularSeq_mem_Icc hm hcop (Nat.mod_lt i₁.val hm))).1
    exact Nat.cast_pos.mpr (by omega)
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
  simp only [polarToEuclidean, polarStep, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  rw [← hr_eq] at h0 h1
  have hcos : Real.cos (((i₁.val % n : ℕ) : ℝ) * deltaTheta n) =
      Real.cos (((i₂.val % n : ℕ) : ℝ) * deltaTheta n) :=
    mul_left_cancel₀ (ne_of_gt hr_pos) h0
  have hsin : Real.sin (((i₁.val % n : ℕ) : ℝ) * deltaTheta n) =
      Real.sin (((i₂.val % n : ℕ) : ℝ) * deltaTheta n) :=
    mul_left_cancel₀ (ne_of_gt hr_pos) h1
  let c₁ : ℕ := i₁.val % n
  let c₂ : ℕ := i₂.val % n
  have hc₁ : c₁ < n := Nat.mod_lt _ hn
  have hc₂ : c₂ < n := Nat.mod_lt _ hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hθ₁_nonneg : 0 ≤ (c₁ : ℝ) * deltaTheta n := by
    unfold deltaTheta
    positivity
  have hθ₂_nonneg : 0 ≤ (c₂ : ℝ) * deltaTheta n := by
    unfold deltaTheta
    positivity
  have hθ₁_lt : (c₁ : ℝ) * deltaTheta n < 2 * Real.pi := by
    unfold deltaTheta
    rw [← mul_div_assoc, div_lt_iff₀ hn_pos]
    have hc₁_lt : (c₁ : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hc₁
    nlinarith [Real.pi_pos]
  have hθ₂_lt : (c₂ : ℝ) * deltaTheta n < 2 * Real.pi := by
    unfold deltaTheta
    rw [← mul_div_assoc, div_lt_iff₀ hn_pos]
    have hc₂_lt : (c₂ : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hc₂
    nlinarith [Real.pi_pos]
  have hθ_eq : (c₁ : ℝ) * deltaTheta n = (c₂ : ℝ) * deltaTheta n :=
    eq_of_cos_sin_eq_of_mem_Ico hθ₁_nonneg hθ₁_lt hθ₂_nonneg hθ₂_lt hcos hsin
  have hδ_ne : deltaTheta n ≠ 0 := by
    unfold deltaTheta
    exact div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (ne_of_gt hn_pos)
  have hc_eq : c₁ = c₂ := Nat.cast_injective (mul_right_cancel₀ hδ_ne hθ_eq)
  have hv : stepVertex hm hn hcop i₁ = stepVertex hm hn hcop i₂ := by
    ext
    · simp [hr_nat]
    · simpa using hc_eq
  exact (stepVertexEquiv hm hn hcop).injective (by simpa [stepVertexEquiv_apply] using hv)

/-! ### Algorithm 1, Matrix, and Rotational Symmetry Bridges -/

/-- For every step $i < m \cdot n$, the $i$-th entry of `kolamPolarList m n` pairs the $i$-th
entry of `extendedSeq m n` with angle $(i \bmod n) \cdot \Delta\theta$. -/
theorem getElem_kolamPolarList {m n i : ℕ} (hi : i < m * n) :
    (kolamPolarList m n)[i]'(by simp; omega) =
      (((extendedSeq m n)[i]'(by simp [hi]) : ℝ), ((i % n : ℕ) : ℝ) * deltaTheta n) := by
  have hi' : i < ((List.range (m * n)).map (polarStep m n)).length := by
    simp [hi]
  simp only [kolamPolarList_def, List.getElem_append_left hi', List.getElem_map,
    List.getElem_range]
  rw [getElem_extendedSeq]
  rfl

/-- Row-major indexing of `extendedSeq m n` agrees with `kolamMatrix m n`. -/
theorem getElem_extendedSeq_eq_kolamMatrix {m n : ℕ} (r : Fin m) (c : Fin n) :
    (extendedSeq m n)[r.val * n + c.val]'(by
      rw [length_extendedSeq]
      nlinarith [r.isLt, c.isLt]) = kolamMatrix m n r c := by
  rw [getElem_extendedSeq, kolamMatrix_apply]

/-- For $m > 0$, $n > 0$, and $\gcd(m, n) = 1$, `polarStep m n i.val` equals the polar coordinate
pair determined by `stepVertex hm hn hcop i`. -/
theorem polarStep_eq_stepVertex {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (i : Fin (m * n)) :
    polarStep m n i.val =
      (((stepVertex hm hn hcop i).1.val : ℝ),
        ((stepVertex hm hn hcop i).2.val : ℝ) * deltaTheta n) := by
  simp [polarStep]

/-- Counterclockwise rotation of a vector in `EuclideanSpace ℝ (Fin 2)` by angle $\varphi$. -/
noncomputable def rotate2D (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![v 0 * Real.cos φ - v 1 * Real.sin φ,
    v 0 * Real.sin φ + v 1 * Real.cos φ]

/-- Counterclockwise rotation by $\varphi$ advances the polar angle by $\varphi$. -/
theorem rotate2D_polarToEuclidean (φ r θ : ℝ) :
    rotate2D φ (polarToEuclidean (r, θ)) = polarToEuclidean (r, θ + φ) := by
  ext i
  fin_cases i
  · simp only [rotate2D, polarToEuclidean, WithLp.ofLp_toLp, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.cos_add]
    ring
  · simp only [rotate2D, polarToEuclidean, WithLp.ofLp_toLp, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.sin_add]
    ring

/-- Rotating `polarToEuclidean (r, θ)` counterclockwise by $\Delta\theta = 2\pi / n$ adds
$\Delta\theta$ to the polar angle. -/
theorem rotate2D_deltaTheta_polarToEuclidean (n : ℕ) (r θ : ℝ) :
    rotate2D (deltaTheta n) (polarToEuclidean (r, θ)) =
      polarToEuclidean (r, θ + deltaTheta n) :=
  rotate2D_polarToEuclidean (deltaTheta n) r θ

private theorem polarToEuclidean_add_two_pi (r θ : ℝ) :
    polarToEuclidean (r, θ + 2 * Real.pi) = polarToEuclidean (r, θ) := by
  ext i
  fin_cases i <;>
    simp [polarToEuclidean, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem succ_mod_eq_mod_add_one (i n : ℕ) : (i + 1) % n = (i % n + 1) % n := by
  calc
    (i + 1) % n = (n * (i / n) + (i % n + 1)) % n := by
      congr 1
      have hdiv := Nat.div_add_mod i n
      omega
    _ = (i % n + 1) % n := Nat.mul_add_mod n (i / n) (i % n + 1)

/-- Euclidean $n$-fold rotational step: rotating `polarToEuclidean (polarStep m n i)`
counterclockwise by $\Delta\theta = 2\pi / n$ moves the point to arm $(i + 1) \bmod n$ at the
same radius. -/
theorem rotate2D_deltaTheta_polarStep (m n i : ℕ) :
    rotate2D (deltaTheta n) (polarToEuclidean (polarStep m n i)) =
      polarToEuclidean ((modularSeq m n (i % m) : ℝ),
        (((i + 1) % n : ℕ) : ℝ) * deltaTheta n) := by
  unfold polarStep
  rw [rotate2D_deltaTheta_polarToEuclidean]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [deltaTheta]
  · have hlt : i % n < n := Nat.mod_lt i hn
    by_cases hwrap : i % n + 1 < n
    · have hmod : (i + 1) % n = i % n + 1 := by
        rw [succ_mod_eq_mod_add_one, Nat.mod_eq_of_lt hwrap]
      rw [hmod]
      push_cast
      ring_nf
    · have heq : i % n + 1 = n := by omega
      have hmod : (i + 1) % n = 0 := by
        rw [succ_mod_eq_mod_add_one, heq, Nat.mod_self]
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      have hangle : ((i % n : ℕ) : ℝ) * deltaTheta n + deltaTheta n = 0 + 2 * Real.pi := by
        have hcast : ((i % n : ℕ) : ℝ) + 1 = (n : ℝ) := by
          exact_mod_cast heq
        unfold deltaTheta
        calc
          ((i % n : ℕ) : ℝ) * (2 * Real.pi / (n : ℝ)) + 2 * Real.pi / (n : ℝ)
              = (((i % n : ℕ) : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) := by ring
          _ = (n : ℝ) * (2 * Real.pi / (n : ℝ)) := by rw [hcast]
          _ = 0 + 2 * Real.pi := by field_simp [hn']; ring
      rw [hmod, hangle, polarToEuclidean_add_two_pi]
      simp

/-- Rotating $n$ times by $\Delta\theta = 2\pi / n$ fixes every point in the Euclidean plane
when $n > 0$. -/
theorem rotate2D_full_turn {n : ℕ} (hn : 0 < n) (v : EuclideanSpace ℝ (Fin 2)) :
    rotate2D ((n : ℝ) * deltaTheta n) v = v := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hangle : (n : ℝ) * deltaTheta n = 2 * Real.pi := by
    unfold deltaTheta
    field_simp [hn']
  rw [hangle]
  ext i
  fin_cases i <;> simp [rotate2D, Real.cos_two_pi, Real.sin_two_pi]

/-! ### Subsections 3.4 and 3.5: Table 1 and Extended Arm Counts with $m = 20$ -/

/-- Verification that every even-ordered dot-pattern pair $(m, n)$ in Table 1 and Subsection 3.4
satisfies `Even m`, `0 < m`, `0 < n`, and `Nat.Coprime m n`. -/
theorem table1_even_coprime_pairs :
    ∀ p ∈ ([(2, 3), (2, 5), (2, 7), (2, 9), (2, 11), (2, 13),
            (4, 3), (4, 5), (4, 7), (4, 9), (4, 11), (4, 13),
            (6, 5), (6, 7), (6, 11), (6, 13),
            (8, 3), (8, 5), (8, 7), (8, 9), (8, 11), (8, 13),
            (10, 3), (10, 7), (10, 9), (10, 11), (10, 13),
            (12, 5), (12, 7), (12, 11), (12, 13)] : List (ℕ × ℕ)),
      Even p.1 ∧ 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 := by
  decide

/-- Verification that $m = 20$ is even and positive, and every arm count
$n \in \{7, 13, 19, 23, 27, 91\}$ satisfies $n > 0$ and $\gcd(20, n) = 1$. -/
theorem extended_arm_counts_m20 :
    Even 20 ∧ 0 < 20 ∧
    ∀ n ∈ ([7, 13, 19, 23, 27, 91] : List ℕ), 0 < n ∧ Nat.Coprime 20 n := by
  decide

/-! ### Subsection 3.6: Outward, Straight-Line, and Inward Circular Arcs -/

/-- Right-hand (clockwise-rotated) normal to a planar vector $v = (v_0, v_1)$, given by
$(v_1, -v_0)$. Along counterclockwise steps around the origin, `rightNormal (q - p)` points
outward away from the origin. -/
noncomputable def rightNormal (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![v 1, -(v 0)]

/-- First coordinate of `rightNormal v`. -/
@[simp]
theorem rightNormal_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : rightNormal v 0 = v 1 := by
  simp [rightNormal]

/-- Second coordinate of `rightNormal v`. -/
@[simp]
theorem rightNormal_apply_one (v : EuclideanSpace ℝ (Fin 2)) : rightNormal v 1 = -(v 0) := by
  simp [rightNormal]

private theorem rightNormal_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rightNormal (c • v) = c • rightNormal v := by
  ext i
  fin_cases i <;> simp

private theorem inner_self_rightNormal (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v (rightNormal v) = 0 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, rightNormal_apply_zero, rightNormal_apply_one,
    RCLike.inner_apply, conj_trivial]
  ring

private theorem norm_sq_rightNormal (v : EuclideanSpace ℝ (Fin 2)) :
    ‖rightNormal v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, rightNormal_apply_zero, rightNormal_apply_one,
    Real.norm_eq_abs, sq_abs]
  ring

private theorem norm_sq_linComb_rightNormal (u : EuclideanSpace ℝ (Fin 2)) (α β : ℝ) :
    ‖α • u + β • rightNormal u‖ ^ 2 = (α ^ 2 + β ^ 2) * ‖u‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
    inner_self_rightNormal, mul_pow, mul_pow, norm_sq_rightNormal]
  simp only [RCLike.conj_to_real, Real.norm_eq_abs, sq_abs]
  ring

/-- Exact rational circular-arc parameterization between planar points $p$ and $q$ with signed
bulge parameter $b$ ($b > 0$ outward along `rightNormal (q - p)`, $b = 0$ straight segment,
$b < 0$ inward) at parameter $t \in [0, 1]$. -/
noncomputable def circularArcPoint (p q : EuclideanSpace ℝ (Fin 2)) (b t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let m := (1 / 2 : ℝ) • (p + q)
  let u := (1 / 2 : ℝ) • (q - p)
  let v := rightNormal u
  let s := 2 * t - 1
  let denom := 1 + b ^ 2 * s ^ 2
  m + ((1 + b ^ 2) * s / denom) • u + (b * (1 - s ^ 2) / denom) • v

/-- Center of the supporting circle of `circularArcPoint p q b` for nonzero bulge $b \ne 0$. -/
noncomputable def circularArcCenter (p q : EuclideanSpace ℝ (Fin 2)) (b : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • (p + q) + ((b ^ 2 - 1) / (2 * b)) • rightNormal ((1 / 2 : ℝ) • (q - p))

/-- Radius of the supporting circle of `circularArcPoint p q b` for nonzero bulge $b \ne 0$. -/
noncomputable def circularArcRadius (p q : EuclideanSpace ℝ (Fin 2)) (b : ℝ) : ℝ :=
  (1 + b ^ 2) / (2 * |b|) * ((1 / 2 : ℝ) * ‖q - p‖)

/-- At $t = 0$, `circularArcPoint p q b 0 = p`. -/
@[simp]
theorem circularArcPoint_zero (p q : EuclideanSpace ℝ (Fin 2)) (b : ℝ) :
    circularArcPoint p q b 0 = p := by
  have hden : 1 + b ^ 2 ≠ 0 := by positivity
  dsimp only [circularArcPoint]
  have h1 : (1 + b ^ 2) * (2 * (0 : ℝ) - 1) / (1 + b ^ 2 * (2 * (0 : ℝ) - 1) ^ 2) = -1 := by
    field_simp [hden]
    ring
  have h2 : b * (1 - (2 * (0 : ℝ) - 1) ^ 2) / (1 + b ^ 2 * (2 * (0 : ℝ) - 1) ^ 2) = 0 := by
    ring
  rw [h1, h2, zero_smul, add_zero]
  module

/-- At $t = 1$, `circularArcPoint p q b 1 = q`. -/
@[simp]
theorem circularArcPoint_one (p q : EuclideanSpace ℝ (Fin 2)) (b : ℝ) :
    circularArcPoint p q b 1 = q := by
  have hden : 1 + b ^ 2 ≠ 0 := by positivity
  dsimp only [circularArcPoint]
  have h1 : (1 + b ^ 2) * (2 * (1 : ℝ) - 1) / (1 + b ^ 2 * (2 * (1 : ℝ) - 1) ^ 2) = 1 := by
    field_simp [hden]
    ring
  have h2 : b * (1 - (2 * (1 : ℝ) - 1) ^ 2) / (1 + b ^ 2 * (2 * (1 : ℝ) - 1) ^ 2) = 0 := by
    ring
  rw [h1, h2, zero_smul, add_zero]
  module

/-- When $b = 0$, `circularArcPoint p q 0 t` reduces to the straight line segment
$(1 - t) p + t q$. -/
theorem circularArcPoint_straight (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    circularArcPoint p q 0 t = (1 - t) • p + t • q := by
  dsimp only [circularArcPoint]
  have h1 : (1 + (0 : ℝ) ^ 2) * (2 * t - 1) / (1 + (0 : ℝ) ^ 2 * (2 * t - 1) ^ 2) = 2 * t - 1 := by
    ring
  have h2 : (0 : ℝ) * (1 - (2 * t - 1) ^ 2) / (1 + (0 : ℝ) ^ 2 * (2 * t - 1) ^ 2) = 0 := by
    ring
  rw [h1, h2, zero_smul, add_zero]
  module

/-- At $t = 1/2$, `circularArcPoint p q b (1 / 2)` displaces the chord midpoint
$\frac{1}{2}(p + q)$ by $\frac{b}{2}$ along `rightNormal (q - p)`. -/
theorem circularArcPoint_midpoint (p q : EuclideanSpace ℝ (Fin 2)) (b : ℝ) :
    circularArcPoint p q b (1 / 2) =
      (1 / 2 : ℝ) • (p + q) + (b / 2) • rightNormal (q - p) := by
  dsimp only [circularArcPoint]
  have h1 : (1 + b ^ 2) * (2 * (1 / 2 : ℝ) - 1) /
      (1 + b ^ 2 * (2 * (1 / 2 : ℝ) - 1) ^ 2) = 0 := by
    ring
  have h2 : b * (1 - (2 * (1 / 2 : ℝ) - 1) ^ 2) /
      (1 + b ^ 2 * (2 * (1 / 2 : ℝ) - 1) ^ 2) = b := by
    ring
  rw [h1, h2, zero_smul, add_zero, rightNormal_smul]
  module

/-- Every point `circularArcPoint p q b t` with $b \ne 0$ lies on the circle centered at
`circularArcCenter p q b` of radius `circularArcRadius p q b`. -/
theorem norm_circularArcPoint_sub_center (p q : EuclideanSpace ℝ (Fin 2)) {b : ℝ}
    (hb : b ≠ 0) (t : ℝ) :
    ‖circularArcPoint p q b t - circularArcCenter p q b‖ = circularArcRadius p q b := by
  let u : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (q - p)
  let s : ℝ := 2 * t - 1
  let denom : ℝ := 1 + b ^ 2 * s ^ 2
  have hden : denom ≠ 0 := by positivity
  have hdiff : circularArcPoint p q b t - circularArcCenter p q b =
      ((1 + b ^ 2) * s / denom) • u +
        (b * (1 - s ^ 2) / denom - (b ^ 2 - 1) / (2 * b)) • rightNormal u := by
    dsimp only [circularArcPoint, circularArcCenter, u, s, denom]
    module
  have hcoeff :
      ((1 + b ^ 2) * s / denom) ^ 2 +
        (b * (1 - s ^ 2) / denom - (b ^ 2 - 1) / (2 * b)) ^ 2 =
        ((1 + b ^ 2) / (2 * |b|)) ^ 2 := by
    have hrhs : ((1 + b ^ 2) / (2 * |b|)) ^ 2 = (1 + b ^ 2) ^ 2 / (4 * b ^ 2) := by
      rw [div_pow, mul_pow, sq_abs]
      ring
    rw [hrhs]
    field_simp [hb, hden]
    dsimp only [denom]
    ring
  have hu_norm : ‖u‖ = (1 / 2 : ℝ) * ‖q - p‖ := by
    simp [u, norm_smul]
  have hrad_nonneg : 0 ≤ circularArcRadius p q b := by
    unfold circularArcRadius
    positivity
  have hsq : ‖circularArcPoint p q b t - circularArcCenter p q b‖ ^ 2 =
      (circularArcRadius p q b) ^ 2 := by
    rw [hdiff, norm_sq_linComb_rightNormal, hcoeff, hu_norm, ← mul_pow]
    rfl
  nlinarith [norm_nonneg (circularArcPoint p q b t - circularArcCenter p q b)]

/-- The starting endpoint $p$ lies on the supporting circle of `circularArcPoint p q b` for
$b \ne 0$. -/
theorem norm_start_sub_circularArcCenter (p q : EuclideanSpace ℝ (Fin 2)) {b : ℝ}
    (hb : b ≠ 0) :
    ‖p - circularArcCenter p q b‖ = circularArcRadius p q b := by
  simpa [circularArcPoint_zero] using norm_circularArcPoint_sub_center p q hb 0

/-- The terminal endpoint $q$ lies on the supporting circle of `circularArcPoint p q b` for
$b \ne 0$. -/
theorem norm_end_sub_circularArcCenter (p q : EuclideanSpace ℝ (Fin 2)) {b : ℝ}
    (hb : b ≠ 0) :
    ‖q - circularArcCenter p q b‖ = circularArcRadius p q b := by
  simpa [circularArcPoint_one] using norm_circularArcPoint_sub_center p q hb 1

/-- The inner product of the arc displacement `circularArcPoint p q b t - ((1 - t) • p + t • q)`
with `rightNormal (q - p)` has the exact sign of $b$ for $t \in (0, 1)$ and $p \ne q$. -/
theorem inner_circularArcPoint_sub_chord (p q : EuclideanSpace ℝ (Fin 2)) (b t : ℝ) :
    inner ℝ (circularArcPoint p q b t - ((1 - t) • p + t • q)) (rightNormal (q - p)) =
      (b * (4 * t * (1 - t)) / (1 + b ^ 2 * (2 * t - 1) ^ 2)) *
        ((1 / 2 : ℝ) * ‖q - p‖ ^ 2) := by
  let u : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (q - p)
  let s : ℝ := 2 * t - 1
  let denom : ℝ := 1 + b ^ 2 * s ^ 2
  have hdecomp : circularArcPoint p q b t - ((1 - t) • p + t • q) =
      ((1 + b ^ 2) * s / denom - s) • u + (b * (1 - s ^ 2) / denom) • rightNormal u := by
    dsimp only [circularArcPoint, u, s, denom]
    module
  have hrn : rightNormal (q - p) = (2 : ℝ) • rightNormal u := by
    dsimp only [u]
    rw [rightNormal_smul, ← mul_smul]
    norm_num
  rw [hdecomp, hrn, inner_add_left, inner_smul_left, inner_smul_right,
    inner_self_rightNormal, mul_zero, mul_zero, zero_add,
    inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_sq_rightNormal]
  have hu_norm : ‖u‖ ^ 2 = (1 / 4 : ℝ) * ‖q - p‖ ^ 2 := by
    simp only [u, norm_smul, Real.norm_eq_abs]
    ring
  rw [hu_norm]
  simp only [RCLike.conj_to_real, s, denom]
  ring

private theorem inner_midpoint_rightNormal_eq_det (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ ((1 / 2 : ℝ) • (p + q)) (rightNormal (q - p)) = p 0 * q 1 - p 1 * q 0 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
    rightNormal_apply_zero, rightNormal_apply_one, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  ring

private theorem det_polarToEuclidean (r₁ θ₁ r₂ θ₂ : ℝ) :
    polarToEuclidean (r₁, θ₁) 0 * polarToEuclidean (r₂, θ₂) 1 -
      polarToEuclidean (r₁, θ₁) 1 * polarToEuclidean (r₂, θ₂) 0 =
      r₁ * r₂ * Real.sin (θ₂ - θ₁) := by
  simp only [polarToEuclidean, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.sin_sub]
  ring

private theorem sin_polarStep_angle_diff {n : ℕ} (hn : 0 < n) (i : ℕ) :
    Real.sin ((((i + 1) % n : ℕ) : ℝ) * deltaTheta n - ((i % n : ℕ) : ℝ) * deltaTheta n) =
      Real.sin (deltaTheta n) := by
  have hlt : i % n < n := Nat.mod_lt i hn
  by_cases hwrap : i % n + 1 < n
  · have hmod : (i + 1) % n = i % n + 1 := by
      rw [succ_mod_eq_mod_add_one, Nat.mod_eq_of_lt hwrap]
    rw [hmod]
    push_cast
    congr 1
    ring
  · have heq : i % n + 1 = n := by omega
    have hmod : (i + 1) % n = 0 := by
      rw [succ_mod_eq_mod_add_one, heq, Nat.mod_self]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hcast : ((i % n : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have h1 : ((i % n : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast heq
      linarith
    have hdiff : (((i + 1) % n : ℕ) : ℝ) * deltaTheta n - ((i % n : ℕ) : ℝ) * deltaTheta n =
        deltaTheta n - 2 * Real.pi := by
      rw [hmod, hcast]
      unfold deltaTheta
      field_simp [hn']
      ring
    rw [hdiff, Real.sin_sub_two_pi]

/-- For every consecutive Kolam step with $m > 0$, $n \ge 3$, and $\gcd(m, n) = 1$, the right
normal `rightNormal (q - p)` has strictly positive inner product with the chord midpoint
$\frac{1}{2}(p + q)$, confirming that it points outward away from the origin. -/
theorem inner_midpoint_rightNormal_kolamStep_pos {m n : ℕ} (hm : 0 < m) (hn : 3 ≤ n)
    (hcop : Nat.Coprime m n) (i : ℕ) :
    let p := polarToEuclidean (polarStep m n i)
    let q := polarToEuclidean (polarStep m n (i + 1))
    0 < inner ℝ ((1 / 2 : ℝ) • (p + q)) (rightNormal (q - p)) := by
  intro p q
  rw [inner_midpoint_rightNormal_eq_det]
  dsimp only [p, q, polarStep]
  rw [det_polarToEuclidean, sin_polarStep_angle_diff (by omega : 0 < n) i]
  have hr₁ : (0 : ℝ) < (modularSeq m n (i % m) : ℝ) := by
    have h1 := (Finset.mem_Icc.mp (modularSeq_mem_Icc hm hcop (Nat.mod_lt i hm))).1
    exact Nat.cast_pos.mpr (by omega)
  have hr₂ : (0 : ℝ) < (modularSeq m n ((i + 1) % m) : ℝ) := by
    have h2 := (Finset.mem_Icc.mp (modularSeq_mem_Icc hm hcop (Nat.mod_lt (i + 1) hm))).1
    exact Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hδ_pos : 0 < deltaTheta n := by
    unfold deltaTheta
    positivity
  have hδ_lt_pi : deltaTheta n < Real.pi := by
    unfold deltaTheta
    rw [div_lt_iff₀ hn_pos]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (deltaTheta n) := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
  positivity

/-- For any consecutive Kolam step with $m > 0$, $n \ge 3$, and $\gcd(m, n) = 1$, a positive
bulge $b > 0$ moves the arc midpoint strictly farther from the origin than the chord midpoint. -/
theorem circularArcPoint_outward_norm_gt {m n : ℕ} (hm : 0 < m) (hn : 3 ≤ n)
    (hcop : Nat.Coprime m n) (i : ℕ) {b : ℝ} (hb : 0 < b) :
    let p := polarToEuclidean (polarStep m n i)
    let q := polarToEuclidean (polarStep m n (i + 1))
    ‖(1 / 2 : ℝ) • (p + q)‖ < ‖circularArcPoint p q b (1 / 2)‖ := by
  intro p q
  have hpos : 0 < inner ℝ ((1 / 2 : ℝ) • (p + q)) (rightNormal (q - p)) :=
    inner_midpoint_rightNormal_kolamStep_pos hm hn hcop i
  rw [circularArcPoint_midpoint]
  have hsq : ‖(1 / 2 : ℝ) • (p + q)‖ ^ 2 <
      ‖(1 / 2 : ℝ) • (p + q) + (b / 2) • rightNormal (q - p)‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right]
    have hnorm_nonneg : 0 ≤ ‖(b / 2) • rightNormal (q - p)‖ ^ 2 := sq_nonneg _
    nlinarith
  nlinarith [norm_nonneg ((1 / 2 : ℝ) • (p + q)),
    norm_nonneg ((1 / 2 : ℝ) • (p + q) + (b / 2) • rightNormal (q - p))]

/-- For any consecutive Kolam step with $m > 0$, $n \ge 3$, and $\gcd(m, n) = 1$, a negative
bulge $b < 0$ displaces the arc midpoint strictly toward the origin (negative inner product with
the chord midpoint). -/
theorem circularArcPoint_inward_inner_neg {m n : ℕ} (hm : 0 < m) (hn : 3 ≤ n)
    (hcop : Nat.Coprime m n) (i : ℕ) {b : ℝ} (hb : b < 0) :
    let p := polarToEuclidean (polarStep m n i)
    let q := polarToEuclidean (polarStep m n (i + 1))
    inner ℝ (circularArcPoint p q b (1 / 2) - (1 / 2 : ℝ) • (p + q))
      ((1 / 2 : ℝ) • (p + q)) < 0 := by
  intro p q
  have hpos : 0 < inner ℝ ((1 / 2 : ℝ) • (p + q)) (rightNormal (q - p)) :=
    inner_midpoint_rightNormal_kolamStep_pos hm hn hcop i
  rw [circularArcPoint_midpoint, add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_comm]
  nlinarith

/-- Concrete instantiation of outward, straight-line, and inward circular-arc geometry for the
first step of the $(m, n) = (4, 5)$ Kolam pattern. -/
theorem figure12_m4_n5_arcs_witness :
    let p := polarToEuclidean (polarStep 4 5 0)
    let q := polarToEuclidean (polarStep 4 5 1)
    0 < inner ℝ ((1 / 2 : ℝ) • (p + q)) (rightNormal (q - p)) ∧
    ‖circularArcPoint p q (1 / 2) (1 / 2) - circularArcCenter p q (1 / 2)‖ =
      circularArcRadius p q (1 / 2) ∧
    ‖(1 / 2 : ℝ) • (p + q)‖ < ‖circularArcPoint p q (1 / 2) (1 / 2)‖ ∧
    circularArcPoint p q 0 (1 / 2) = (1 / 2 : ℝ) • (p + q) ∧
    ‖circularArcPoint p q (-(1 / 2)) (1 / 2) - circularArcCenter p q (-(1 / 2))‖ =
      circularArcRadius p q (-(1 / 2)) ∧
    inner ℝ (circularArcPoint p q (-(1 / 2)) (1 / 2) - (1 / 2 : ℝ) • (p + q))
      ((1 / 2 : ℝ) • (p + q)) < 0 := by
  intro p q
  have hcop : Nat.Coprime 4 5 := by decide
  refine ⟨inner_midpoint_rightNormal_kolamStep_pos (by decide) (by decide) hcop 0,
    norm_circularArcPoint_sub_center p q (by norm_num) (1 / 2),
    circularArcPoint_outward_norm_gt (by decide) (by decide) hcop 0 (by norm_num), ?_,
    norm_circularArcPoint_sub_center p q (by norm_num) (1 / 2),
    circularArcPoint_inward_inner_neg (by decide) (by decide) hcop 0 (by norm_num)⟩
  rw [circularArcPoint_straight]
  module

end Papers.arxiv_2507_02874
