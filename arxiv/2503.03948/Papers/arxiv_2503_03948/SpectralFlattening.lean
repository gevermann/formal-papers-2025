module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ki Young Lee, Stephan Wong, Sachin Vaidya,
   Terry A. Loring, Alexander Cerjan, "Classification of Fragile Topology Enabled by Matrix
   Homotopy", arXiv:2503.03948 (v1), https://arxiv.org/abs/2503.03948, DOI:
   https://doi.org/10.1103/5rqd-bp11. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03948.FlatteningResolventBounds
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Rpow

/-!
# Spectral Flattening Commutator Bounds and Local Clifford Gap Preservation

This module formalizes the dimension-independent commutator bounds, quadratic-operator flattening
estimates, and local Clifford gap preservation along $t \in [0, 1]$ from Supplementary Section SI.F
(Eqs. L1125–L1145) of Lee, Wong, Vaidya, Loring, and Cerjan, *Classification of Fragile Topology
Enabled by Matrix Homotopy* (`arXiv:2503.03948v1`).

## Source correspondence

* Eqs. (L1125–L1145): `l2_opNorm_spectralFlatten_commutator_H_X_le`,
  `l2_opNorm_spectralFlatten_commutator_H_Y_le`, `l2_opNorm_spectralFlatten_commutator_X_Y_le`,
  `l2_opNorm_spectralFlatten_commutator_uniform_le`,
  `quadraticOperator_spectralFlatten_sub_rpow_eq`,
  `l2_opNorm_quadraticOperator_spectralFlatten_sub_rpow_le`,
  `l2_opNorm_quadraticOperator_spectralFlatten_one_sub_one_le`,
  `l2_opNorm_spectralLocalizerOrigin_spectralFlatten_sq_sub_le`,
  `spectralLocalizerOrigin_spectralFlatten_sq_loewner_bound`,
  `isUnit_spectralLocalizerOrigin_spectralFlatten`, `localCliffordGap_spectralFlatten_pos`,
  `localCliffordGap_spectralFlatten_pos_of_origin_sq_bound`.
-/

namespace Papers.arxiv_2503_03948

open scoped Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

public section

/-! ### Dimension-independent commutator and gap bounds along $t \in [0, 1]$ (L1125–L1145) -/

private lemma flatten_commutator_expand {n : Type*} [Fintype n] (P P₂ A B : Matrix n n ℂ)
    (hP₂ : P * P = P₂) :
    (P * A * P) * (P * B * P) - (P * B * P) * (P * A * P) =
      P * (A * (P₂ * B - B * P₂)) * P +
        P * (A * B - B * A) * (P₂ * P) -
        P * (B * (P₂ * A - A * P₂)) * P := by
  have h1 : (P * A * P) * (P * B * P) = P * A * P₂ * B * P := by
    calc
      (P * A * P) * (P * B * P) = P * A * (P * P) * B * P := by
        simp only [Matrix.mul_assoc]
      _ = P * A * P₂ * B * P := by rw [hP₂]
  have h2 : (P * B * P) * (P * A * P) = P * B * P₂ * A * P := by
    calc
      (P * B * P) * (P * A * P) = P * B * (P * P) * A * P := by
        simp only [Matrix.mul_assoc]
      _ = P * B * P₂ * A * P := by rw [hP₂]
  rw [h1, h2]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

private lemma flatten_setup {n : Type*} [Fintype n] [DecidableEq n]
    {X Y H : Matrix n n ℂ} {c t : ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hH : H.IsHermitian) (hc : 0 < c) (hlow : ((c : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let Q := quadraticOperator X Y H
    let P := Q ^ (-t / 4)
    let P₂ := Q ^ (-t / 2)
    Q.PosDef ∧ P * P = P₂ ∧ Q ^ (-(t / 2)) = P₂ ∧
      ‖P‖ ≤ c ^ (-t / 4) ∧ ‖P₂ * P‖ ≤ c ^ (-3 * t / 4) ∧ 0 ≤ t / 2 ∧ t / 2 < 1 := by
  intro Q P P₂
  have hQ := quadraticOperator_posDef_of_loewner_bound hX hY hH hc hlow
  have hP₂_eq : P * P = P₂ := by
    dsimp only [P, P₂]
    rw [← CFC.rpow_add hQ.isUnit]
    exact congrArg (fun r : ℝ ↦ Q ^ r) (by ring)
  have hP₂_alt : Q ^ (-(t / 2)) = P₂ :=
    congrArg (fun r : ℝ ↦ Q ^ r) (by ring : -(t / 2) = -t / 2)
  have hP_norm : ‖P‖ ≤ c ^ (-t / 4) :=
    l2_opNorm_rpow_le_of_smul_one_le hQ hc hlow (by linarith [ht.1])
  have hP₃_norm : ‖P₂ * P‖ ≤ c ^ (-3 * t / 4) := by
    have hP₃_eq : P₂ * P = Q ^ (-3 * t / 4) := by
      dsimp only [P, P₂]
      rw [← CFC.rpow_add hQ.isUnit]
      exact congrArg (fun r : ℝ ↦ Q ^ r) (by ring)
    rw [hP₃_eq]
    exact l2_opNorm_rpow_le_of_smul_one_le hQ hc hlow (by linarith [ht.1])
  exact ⟨hQ, hP₂_eq, hP₂_alt, hP_norm, hP₃_norm, by linarith [ht.1], by linarith [ht.2]⟩

private lemma l2_opNorm_conj_rpow_quarter_le {n : Type*} [Fintype n] [DecidableEq n]
    {P M : Matrix n n ℂ} {c t k ε : ℝ} (hc : 0 < c)
    (hP : ‖P‖ ≤ c ^ (-t / 4))
    (hM : ‖M‖ ≤ k * c ^ (-(t / 2)) * ε) (hk : 0 ≤ k) (hε : 0 ≤ ε) :
    ‖P * M * P‖ ≤ k * c ^ (-t) * ε := by
  have hpow : c ^ (-t / 4) * (k * c ^ (-(t / 2)) * ε) * c ^ (-t / 4) = k * c ^ (-t) * ε := by
    have h1 : c ^ (-t / 4) * c ^ (-(t / 2)) * c ^ (-t / 4) = c ^ (-t) := by
      rw [← Real.rpow_add hc, ← Real.rpow_add hc]
      exact congrArg (fun r : ℝ ↦ c ^ r) (by ring)
    calc
      c ^ (-t / 4) * (k * c ^ (-(t / 2)) * ε) * c ^ (-t / 4)
          = k * (c ^ (-t / 4) * c ^ (-(t / 2)) * c ^ (-t / 4)) * ε := by ring
      _ = k * c ^ (-t) * ε := by rw [h1]
  calc
    ‖P * M * P‖ ≤ ‖P‖ * ‖M‖ * ‖P‖ := by
      have ha := Matrix.l2_opNorm_mul (P * M) P
      have hb := Matrix.l2_opNorm_mul P M
      exact ha.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    _ ≤ c ^ (-t / 4) * (k * c ^ (-(t / 2)) * ε) * c ^ (-t / 4) := by
      refine mul_le_mul
        (mul_le_mul hP hM (norm_nonneg _) (Real.rpow_nonneg hc.le _))
        hP (norm_nonneg _) (by positivity)
    _ = k * c ^ (-t) * ε := hpow

private lemma l2_opNorm_rpow_quarter_mul_three_quarters_le {n : Type*} [Fintype n] [DecidableEq n]
    {P P₃ M : Matrix n n ℂ} {c t ε : ℝ} (hc : 0 < c)
    (hP : ‖P‖ ≤ c ^ (-t / 4)) (hP₃ : ‖P₃‖ ≤ c ^ (-3 * t / 4))
    (hM : ‖M‖ ≤ ε) (hε : 0 ≤ ε) :
    ‖P * M * P₃‖ ≤ c ^ (-t) * ε := by
  have hpow : c ^ (-t / 4) * ε * c ^ (-3 * t / 4) = c ^ (-t) * ε := by
    have h1 : c ^ (-t / 4) * c ^ (-3 * t / 4) = c ^ (-t) := by
      rw [← Real.rpow_add hc]
      exact congrArg (fun r : ℝ ↦ c ^ r) (by ring)
    calc
      c ^ (-t / 4) * ε * c ^ (-3 * t / 4)
          = (c ^ (-t / 4) * c ^ (-3 * t / 4)) * ε := by ring
      _ = c ^ (-t) * ε := by rw [h1]
  calc
    ‖P * M * P₃‖ ≤ ‖P‖ * ‖M‖ * ‖P₃‖ := by
      have ha := Matrix.l2_opNorm_mul (P * M) P₃
      have hb := Matrix.l2_opNorm_mul P M
      exact ha.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    _ ≤ c ^ (-t / 4) * ε * c ^ (-3 * t / 4) := by
      refine mul_le_mul (mul_le_mul hP hM (norm_nonneg _) (Real.rpow_nonneg hc.le _))
        hP₃ (norm_nonneg _) (by positivity)
    _ = c ^ (-t) * ε := hpow

/-- Dimension-independent commutator bound for $\lVert [H_t, X_t] \rVert$ along $t \in [0, 1]$:
$\lVert [H_t, X_t] \rVert \le 7 c^{-t} \epsilon$. -/
theorem l2_opNorm_spectralFlatten_commutator_H_X_le {n : Type*} [Fintype n] [DecidableEq n]
    {X Y H : Matrix n n ℂ} {c ε t : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hXY : Commute X Y) (hHX : ‖H * X - X * H‖ ≤ ε) (hHY : ‖H * Y - Y * H‖ ≤ ε)
    (hc : 0 < c) (hlow : ((c : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let Xt := (spectralFlattenTriple X Y H t).1
    let Ht := (spectralFlattenTriple X Y H t).2.2
    ‖Ht * Xt - Xt * Ht‖ ≤ 7 * c ^ (-t) * ε := by
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) hHX
  obtain ⟨_, hP₂_eq, hP₂_alt, hP_norm, hP₃_norm, hs0, hs1⟩ := flatten_setup hX hY hH hc hlow ht
  obtain ⟨hXXQ, _, hHHQ⟩ := component_sq_le_quadraticOperator hX hY hH
  let P := (quadraticOperator X Y H) ^ (-t / 4)
  let P₂ := (quadraticOperator X Y H) ^ (-t / 2)
  have hterm1 : ‖P * (H * (P₂ * X - X * P₂)) * P‖ ≤ 2 * c ^ (-t) * ε := by
    have hHX_comm := l2_opNorm_mul_rpow_neg_commutator_X_le hX hY hH hXY hHX hc hlow hH hHHQ
      hs0 hs1
    rw [hP₂_alt] at hHX_comm
    exact l2_opNorm_conj_rpow_quarter_le hc hP_norm hHX_comm (by norm_num) hε
  have hterm2 : ‖P * (H * X - X * H) * (P₂ * P)‖ ≤ c ^ (-t) * ε :=
    l2_opNorm_rpow_quarter_mul_three_quarters_le hc hP_norm hP₃_norm hHX hε
  have hterm3 : ‖P * (X * (P₂ * H - H * P₂)) * P‖ ≤ 4 * c ^ (-t) * ε := by
    have hXH_comm := l2_opNorm_mul_rpow_neg_commutator_H_le hX hY hH hHX hHY hc hlow hX hXXQ
      hs0 hs1
    rw [hP₂_alt] at hXH_comm
    exact l2_opNorm_conj_rpow_quarter_le hc hP_norm hXH_comm (by norm_num) hε
  dsimp only
  rw [spectralFlattenTriple_def]
  change ‖(P * H * P) * (P * X * P) - (P * X * P) * (P * H * P)‖ ≤ 7 * c ^ (-t) * ε
  rw [flatten_commutator_expand P P₂ H X hP₂_eq]
  calc
    ‖P * (H * (P₂ * X - X * P₂)) * P + P * (H * X - X * H) * (P₂ * P) -
        P * (X * (P₂ * H - H * P₂)) * P‖
        ≤ ‖P * (H * (P₂ * X - X * P₂)) * P + P * (H * X - X * H) * (P₂ * P)‖ +
            ‖P * (X * (P₂ * H - H * P₂)) * P‖ := norm_sub_le _ _
    _ ≤ (‖P * (H * (P₂ * X - X * P₂)) * P‖ + ‖P * (H * X - X * H) * (P₂ * P)‖) +
            ‖P * (X * (P₂ * H - H * P₂)) * P‖ :=
          add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (2 * c ^ (-t) * ε + c ^ (-t) * ε) + 4 * c ^ (-t) * ε :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = 7 * c ^ (-t) * ε := by ring

/-- Dimension-independent commutator bound for $\lVert [H_t, Y_t] \rVert$ along $t \in [0, 1]$:
$\lVert [H_t, Y_t] \rVert \le 7 c^{-t} \epsilon$. -/
theorem l2_opNorm_spectralFlatten_commutator_H_Y_le {n : Type*} [Fintype n] [DecidableEq n]
    {X Y H : Matrix n n ℂ} {c ε t : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hXY : Commute X Y) (hHX : ‖H * X - X * H‖ ≤ ε) (hHY : ‖H * Y - Y * H‖ ≤ ε)
    (hc : 0 < c) (hlow : ((c : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let Yt := (spectralFlattenTriple X Y H t).2.1
    let Ht := (spectralFlattenTriple X Y H t).2.2
    ‖Ht * Yt - Yt * Ht‖ ≤ 7 * c ^ (-t) * ε := by
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) hHX
  obtain ⟨_, hP₂_eq, hP₂_alt, hP_norm, hP₃_norm, hs0, hs1⟩ := flatten_setup hX hY hH hc hlow ht
  obtain ⟨_, hYYQ, hHHQ⟩ := component_sq_le_quadraticOperator hX hY hH
  let P := (quadraticOperator X Y H) ^ (-t / 4)
  let P₂ := (quadraticOperator X Y H) ^ (-t / 2)
  have hterm1 : ‖P * (H * (P₂ * Y - Y * P₂)) * P‖ ≤ 2 * c ^ (-t) * ε := by
    have hHY_comm := l2_opNorm_mul_rpow_neg_commutator_Y_le hX hY hH hXY hHY hc hlow hH hHHQ
      hs0 hs1
    rw [hP₂_alt] at hHY_comm
    exact l2_opNorm_conj_rpow_quarter_le hc hP_norm hHY_comm (by norm_num) hε
  have hterm2 : ‖P * (H * Y - Y * H) * (P₂ * P)‖ ≤ c ^ (-t) * ε :=
    l2_opNorm_rpow_quarter_mul_three_quarters_le hc hP_norm hP₃_norm hHY hε
  have hterm3 : ‖P * (Y * (P₂ * H - H * P₂)) * P‖ ≤ 4 * c ^ (-t) * ε := by
    have hYH_comm := l2_opNorm_mul_rpow_neg_commutator_H_le hX hY hH hHX hHY hc hlow hY hYYQ
      hs0 hs1
    rw [hP₂_alt] at hYH_comm
    exact l2_opNorm_conj_rpow_quarter_le hc hP_norm hYH_comm (by norm_num) hε
  dsimp only
  rw [spectralFlattenTriple_def]
  change ‖(P * H * P) * (P * Y * P) - (P * Y * P) * (P * H * P)‖ ≤ 7 * c ^ (-t) * ε
  rw [flatten_commutator_expand P P₂ H Y hP₂_eq]
  calc
    ‖P * (H * (P₂ * Y - Y * P₂)) * P + P * (H * Y - Y * H) * (P₂ * P) -
        P * (Y * (P₂ * H - H * P₂)) * P‖
        ≤ ‖P * (H * (P₂ * Y - Y * P₂)) * P + P * (H * Y - Y * H) * (P₂ * P)‖ +
            ‖P * (Y * (P₂ * H - H * P₂)) * P‖ := norm_sub_le _ _
    _ ≤ (‖P * (H * (P₂ * Y - Y * P₂)) * P‖ + ‖P * (H * Y - Y * H) * (P₂ * P)‖) +
            ‖P * (Y * (P₂ * H - H * P₂)) * P‖ :=
          add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (2 * c ^ (-t) * ε + c ^ (-t) * ε) + 4 * c ^ (-t) * ε :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = 7 * c ^ (-t) * ε := by ring

/-- Dimension-independent commutator bound for $\lVert [X_t, Y_t] \rVert$ along $t \in [0, 1]$:
$\lVert [X_t, Y_t] \rVert \le 4 c^{-t} \epsilon$. -/
theorem l2_opNorm_spectralFlatten_commutator_X_Y_le {n : Type*} [Fintype n] [DecidableEq n]
    {X Y H : Matrix n n ℂ} {c ε t : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hXY : Commute X Y) (hHX : ‖H * X - X * H‖ ≤ ε) (hHY : ‖H * Y - Y * H‖ ≤ ε)
    (hc : 0 < c) (hlow : ((c : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let Xt := (spectralFlattenTriple X Y H t).1
    let Yt := (spectralFlattenTriple X Y H t).2.1
    ‖Xt * Yt - Yt * Xt‖ ≤ 4 * c ^ (-t) * ε := by
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) hHX
  obtain ⟨_, hP₂_eq, hP₂_alt, hP_norm, _, hs0, hs1⟩ := flatten_setup hX hY hH hc hlow ht
  obtain ⟨hXXQ, hYYQ, _⟩ := component_sq_le_quadraticOperator hX hY hH
  let P := (quadraticOperator X Y H) ^ (-t / 4)
  let P₂ := (quadraticOperator X Y H) ^ (-t / 2)
  have hterm1 : ‖P * (X * (P₂ * Y - Y * P₂)) * P‖ ≤ 2 * c ^ (-t) * ε := by
    have hXY_comm := l2_opNorm_mul_rpow_neg_commutator_Y_le hX hY hH hXY hHY hc hlow hX hXXQ
      hs0 hs1
    rw [hP₂_alt] at hXY_comm
    exact l2_opNorm_conj_rpow_quarter_le hc hP_norm hXY_comm (by norm_num) hε
  have hterm3 : ‖P * (Y * (P₂ * X - X * P₂)) * P‖ ≤ 2 * c ^ (-t) * ε := by
    have hYX_comm := l2_opNorm_mul_rpow_neg_commutator_X_le hX hY hH hXY hHX hc hlow hY hYYQ
      hs0 hs1
    rw [hP₂_alt] at hYX_comm
    exact l2_opNorm_conj_rpow_quarter_le hc hP_norm hYX_comm (by norm_num) hε
  dsimp only
  rw [spectralFlattenTriple_def]
  change ‖(P * X * P) * (P * Y * P) - (P * Y * P) * (P * X * P)‖ ≤ 4 * c ^ (-t) * ε
  rw [flatten_commutator_expand P P₂ X Y hP₂_eq, sub_eq_zero.mpr hXY.eq, Matrix.mul_zero,
    Matrix.zero_mul, add_zero]
  calc
    ‖P * (X * (P₂ * Y - Y * P₂)) * P - P * (Y * (P₂ * X - X * P₂)) * P‖
        ≤ ‖P * (X * (P₂ * Y - Y * P₂)) * P‖ + ‖P * (Y * (P₂ * X - X * P₂)) * P‖ :=
          norm_sub_le _ _
    _ ≤ 2 * c ^ (-t) * ε + 2 * c ^ (-t) * ε := add_le_add hterm1 hterm3
    _ = 4 * c ^ (-t) * ε := by ring

private lemma rpow_neg_le_max_one_inv {c t : ℝ} (hc : 0 < c) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    c ^ (-t) ≤ max 1 c⁻¹ := by
  by_cases hc1 : 1 ≤ c
  · have hle : c ^ (-t) ≤ c ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc1 (by linarith [ht.1])
    rw [Real.rpow_zero] at hle
    exact hle.trans (le_max_left 1 c⁻¹)
  · have hc_lt : c ≤ 1 := (not_le.mp hc1).le
    have hle : c ^ (-t) ≤ c ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hc hc_lt (by linarith [ht.2])
    rw [Real.rpow_neg_one] at hle
    exact hle.trans (le_max_right 1 c⁻¹)

/-- Eq. (L1125–L1129): uniform dimension-independent commutator bounds
$\lVert [H_t, X_t] \rVert, \lVert [H_t, Y_t] \rVert \le \delta := 7 \max(1, c^{-1}) \epsilon$
for all $t \in [0, 1]$, with $\epsilon \le \delta$ (and $\epsilon < \delta$ when $\epsilon > 0$).
-/
theorem l2_opNorm_spectralFlatten_commutator_uniform_le {n : Type*} [Fintype n] [DecidableEq n]
    {X Y H : Matrix n n ℂ} {c ε t : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hXY : Commute X Y) (hHX : ‖H * X - X * H‖ ≤ ε) (hHY : ‖H * Y - Y * H‖ ≤ ε)
    (hc : 0 < c) (hlow : ((c : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let δ := 7 * max 1 c⁻¹ * ε
    let Xt := (spectralFlattenTriple X Y H t).1
    let Yt := (spectralFlattenTriple X Y H t).2.1
    let Ht := (spectralFlattenTriple X Y H t).2.2
    ε ≤ δ ∧ ‖Ht * Xt - Xt * Ht‖ ≤ δ ∧ ‖Ht * Yt - Yt * Ht‖ ≤ δ := by
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) hHX
  have hmax : 1 ≤ max 1 c⁻¹ := le_max_left 1 c⁻¹
  have hc_le : c ^ (-t) ≤ max 1 c⁻¹ := rpow_neg_le_max_one_inv hc ht
  have h1 := l2_opNorm_spectralFlatten_commutator_H_X_le hX hY hH hXY hHX hHY hc hlow ht
  have h2 := l2_opNorm_spectralFlatten_commutator_H_Y_le hX hY hH hXY hHX hHY hc hlow ht
  refine ⟨by nlinarith, ?_, ?_⟩
  · exact h1.trans (by nlinarith)
  · exact h2.trans (by nlinarith)

/-- Exact algebraic remainder identity for $Q(X_t, Y_t, H_t) - Q^{1 - t}$ (Eqs. L1132–L1144). -/
theorem quadraticOperator_spectralFlatten_sub_rpow_eq {n : Type*} [Fintype n] [DecidableEq n]
    {X Y H : Matrix n n ℂ} (hQ : (quadraticOperator X Y H).PosDef) (t : ℝ) :
    let Q := quadraticOperator X Y H
    let P := Q ^ (-t / 4)
    let P₂ := Q ^ (-t / 2)
    let Xt := (spectralFlattenTriple X Y H t).1
    let Yt := (spectralFlattenTriple X Y H t).2.1
    let Ht := (spectralFlattenTriple X Y H t).2.2
    quadraticOperator Xt Yt Ht - Q ^ (1 - t) =
      P * (X * (P₂ * X - X * P₂) + Y * (P₂ * Y - Y * P₂) + H * (P₂ * H - H * P₂)) * P := by
  intro Q P P₂ Xt Yt Ht
  have hP₂ : P * P = P₂ := by
    dsimp only [P, P₂, Q]
    rw [← CFC.rpow_add hQ.isUnit]
    exact congrArg (fun r : ℝ ↦ quadraticOperator X Y H ^ r) (by ring)
  have hQ_rpow : P * Q * (P₂ * P) = Q ^ (1 - t) := by
    dsimp only [P, P₂, Q]
    calc
      (quadraticOperator X Y H ^ (-t / 4)) * quadraticOperator X Y H *
          (quadraticOperator X Y H ^ (-t / 2) * quadraticOperator X Y H ^ (-t / 4))
          = quadraticOperator X Y H ^ (-t / 4) *
              quadraticOperator X Y H ^ (1 : ℝ) *
              (quadraticOperator X Y H ^ (-t / 2) * quadraticOperator X Y H ^ (-t / 4)) := by
            rw [CFC.rpow_one _ hQ.posSemidef.nonneg]
      _ = quadraticOperator X Y H ^ (-t / 4 + 1 + (-t / 2 + -t / 4)) := by
            rw [← CFC.rpow_add hQ.isUnit, ← CFC.rpow_add hQ.isUnit, ← CFC.rpow_add hQ.isUnit]
      _ = quadraticOperator X Y H ^ (1 - t) :=
            congrArg (fun r : ℝ ↦ quadraticOperator X Y H ^ r) (by ring)
  have hsq : ∀ A : Matrix n n ℂ,
      (P * A * P) * (P * A * P) = P * (A * (P₂ * A - A * P₂)) * P + P * (A * A) * (P₂ * P) := by
    intro A
    calc
      (P * A * P) * (P * A * P) = P * A * (P * P) * A * P := by simp only [Matrix.mul_assoc]
      _ = P * A * P₂ * A * P := by rw [hP₂]
      _ = P * (A * (P₂ * A - A * P₂)) * P + P * (A * A) * (P₂ * P) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          abel
  dsimp only [Xt, Yt, Ht]
  rw [spectralFlattenTriple_def, quadraticOperator_def]
  change (P * X * P) * (P * X * P) + (P * Y * P) * (P * Y * P) + (P * H * P) * (P * H * P) -
      Q ^ (1 - t) = _
  rw [hsq X, hsq Y, hsq H]
  have hsum : P * (X * X) * (P₂ * P) + P * (Y * Y) * (P₂ * P) + P * (H * H) * (P₂ * P) =
      P * Q * (P₂ * P) := by
    dsimp only [Q]
    rw [quadraticOperator_def]
    simp only [Matrix.mul_add, Matrix.add_mul]
  calc
    (P * (X * (P₂ * X - X * P₂)) * P + P * (X * X) * (P₂ * P)) +
        (P * (Y * (P₂ * Y - Y * P₂)) * P + P * (Y * Y) * (P₂ * P)) +
        (P * (H * (P₂ * H - H * P₂)) * P + P * (H * H) * (P₂ * P)) - Q ^ (1 - t)
        = (P * (X * (P₂ * X - X * P₂)) * P + P * (Y * (P₂ * Y - Y * P₂)) * P +
            P * (H * (P₂ * H - H * P₂)) * P) +
            (P * (X * X) * (P₂ * P) + P * (Y * Y) * (P₂ * P) + P * (H * H) * (P₂ * P) -
              Q ^ (1 - t)) := by abel
    _ = P * (X * (P₂ * X - X * P₂) + Y * (P₂ * Y - Y * P₂) + H * (P₂ * H - H * P₂)) * P := by
          rw [hsum, hQ_rpow, sub_self, add_zero]
          simp only [Matrix.mul_add, Matrix.add_mul]

/-- Dimension-independent bound $\lVert Q(X_t, Y_t, H_t) - Q^{1 - t} \rVert \le 8 c^{-t} \epsilon$
for all $t \in [0, 1]$. -/
theorem l2_opNorm_quadraticOperator_spectralFlatten_sub_rpow_le {n : Type*} [Fintype n]
    [DecidableEq n] {X Y H : Matrix n n ℂ} {c ε t : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hXY : Commute X Y) (hHX : ‖H * X - X * H‖ ≤ ε) (hHY : ‖H * Y - Y * H‖ ≤ ε)
    (hc : 0 < c) (hlow : ((c : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let Xt := (spectralFlattenTriple X Y H t).1
    let Yt := (spectralFlattenTriple X Y H t).2.1
    let Ht := (spectralFlattenTriple X Y H t).2.2
    ‖quadraticOperator Xt Yt Ht - (quadraticOperator X Y H) ^ (1 - t)‖ ≤ 8 * c ^ (-t) * ε := by
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) hHX
  obtain ⟨hQ, _, hP₂_alt, hP_norm, _, hs0, hs1⟩ := flatten_setup hX hY hH hc hlow ht
  obtain ⟨hXXQ, hYYQ, hHHQ⟩ := component_sq_le_quadraticOperator hX hY hH
  let P := (quadraticOperator X Y H) ^ (-t / 4)
  let P₂ := (quadraticOperator X Y H) ^ (-t / 2)
  have hX_comm := l2_opNorm_mul_rpow_neg_commutator_X_le hX hY hH hXY hHX hc hlow hX hXXQ hs0 hs1
  have hY_comm := l2_opNorm_mul_rpow_neg_commutator_Y_le hX hY hH hXY hHY hc hlow hY hYYQ hs0 hs1
  have hH_comm := l2_opNorm_mul_rpow_neg_commutator_H_le hX hY hH hHX hHY hc hlow hH hHHQ hs0 hs1
  rw [hP₂_alt] at hX_comm hY_comm hH_comm
  have hsum_comm :
      ‖X * (P₂ * X - X * P₂) + Y * (P₂ * Y - Y * P₂) + H * (P₂ * H - H * P₂)‖ ≤
        8 * c ^ (-(t / 2)) * ε := by
    calc
      ‖X * (P₂ * X - X * P₂) + Y * (P₂ * Y - Y * P₂) + H * (P₂ * H - H * P₂)‖
          ≤ ‖X * (P₂ * X - X * P₂) + Y * (P₂ * Y - Y * P₂)‖ + ‖H * (P₂ * H - H * P₂)‖ :=
            norm_add_le _ _
      _ ≤ (‖X * (P₂ * X - X * P₂)‖ + ‖Y * (P₂ * Y - Y * P₂)‖) + ‖H * (P₂ * H - H * P₂)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (2 * c ^ (-(t / 2)) * ε + 2 * c ^ (-(t / 2)) * ε) + 4 * c ^ (-(t / 2)) * ε :=
            add_le_add (add_le_add hX_comm hY_comm) hH_comm
      _ = 8 * c ^ (-(t / 2)) * ε := by ring
  dsimp only
  rw [quadraticOperator_spectralFlatten_sub_rpow_eq hQ t]
  exact l2_opNorm_conj_rpow_quarter_le hc hP_norm hsum_comm (by norm_num) hε

/-- Eq. (L1144): at $t = 1$, $X_1^2 + Y_1^2 + H_1^2$ is within $8 c^{-1} \epsilon$ of $I$. -/
theorem l2_opNorm_quadraticOperator_spectralFlatten_one_sub_one_le {n : Type*} [Fintype n]
    [DecidableEq n] {X Y H : Matrix n n ℂ} {c ε : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hXY : Commute X Y) (hHX : ‖H * X - X * H‖ ≤ ε) (hHY : ‖H * Y - Y * H‖ ≤ ε)
    (hc : 0 < c) (hlow : ((c : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H) :
    let X₁ := (spectralFlattenTriple X Y H 1).1
    let Y₁ := (spectralFlattenTriple X Y H 1).2.1
    let H₁ := (spectralFlattenTriple X Y H 1).2.2
    ‖quadraticOperator X₁ Y₁ H₁ - 1‖ ≤ 8 * c⁻¹ * ε := by
  have hQ_psd := quadraticOperator_posSemidef hX hY hH
  have h1 := l2_opNorm_quadraticOperator_spectralFlatten_sub_rpow_le hX hY hH hXY hHX hHY hc hlow
    ⟨zero_le_one, le_rfl⟩
  dsimp only at h1 ⊢
  rw [sub_self, CFC.rpow_zero _ hQ_psd.nonneg, Real.rpow_neg_one] at h1
  exact h1

/-- Eq. (L1136): along $t \in [0, 1]$, $L_{(0,0,0)}(X_t, Y_t, H_t)^2$ stays within
$26 c^{-t} \epsilon$ of $Q^{1 - t} \otimes I_2$. -/
theorem l2_opNorm_spectralLocalizerOrigin_spectralFlatten_sq_sub_le {n : Type*} [Fintype n]
    [DecidableEq n] {X Y H : Matrix n n ℂ} {c ε t : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hXY : Commute X Y) (hHX : ‖H * X - X * H‖ ≤ ε) (hHY : ‖H * Y - Y * H‖ ≤ ε)
    (hc : 0 < c) (hlow : ((c : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let Xt := (spectralFlattenTriple X Y H t).1
    let Yt := (spectralFlattenTriple X Y H t).2.1
    let Ht := (spectralFlattenTriple X Y H t).2.2
    ‖(spectralLocalizerOrigin Xt Yt Ht) ^ 2 -
        ((quadraticOperator X Y H) ^ (1 - t)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
      26 * c ^ (-t) * ε := by
  dsimp only
  let Xt := (spectralFlattenTriple X Y H t).1
  let Yt := (spectralFlattenTriple X Y H t).2.1
  let Ht := (spectralFlattenTriple X Y H t).2.2
  have hsigXZ : (sigmaX * sigmaZ)ᴴ * (sigmaX * sigmaZ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigmaX_eq, sigmaZ_eq, Matrix.mul_apply, Fin.sum_univ_two]
  have hsigXY : (sigmaX * sigmaY)ᴴ * (sigmaX * sigmaY) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigmaX_eq, sigmaY_eq, Matrix.mul_apply, Fin.sum_univ_two]
  have hsigZY : (sigmaZ * sigmaY)ᴴ * (sigmaZ * sigmaY) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigmaZ_eq, sigmaY_eq, Matrix.mul_apply, Fin.sum_univ_two]
  have hsplit : (spectralLocalizerOrigin Xt Yt Ht) ^ 2 -
      ((quadraticOperator X Y H) ^ (1 - t)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ((quadraticOperator Xt Yt Ht - (quadraticOperator X Y H) ^ (1 - t)) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
        ((Xt * Yt - Yt * Xt) ⊗ₖ (sigmaX * sigmaZ)) +
        ((Xt * Ht - Ht * Xt) ⊗ₖ (sigmaX * sigmaY)) +
        ((Yt * Ht - Ht * Yt) ⊗ₖ (sigmaZ * sigmaY)) := by
    rw [spectralLocalizerOrigin_sq_eq,
      sub_kronecker_right (quadraticOperator Xt Yt Ht) ((quadraticOperator X Y H) ^ (1 - t))]
    abel
  have h1 :=
    l2_opNorm_quadraticOperator_spectralFlatten_sub_rpow_le hX hY hH hXY hHX hHY hc hlow ht
  have h2 := l2_opNorm_spectralFlatten_commutator_X_Y_le hX hY hH hXY hHX hHY hc hlow ht
  have h3 := l2_opNorm_spectralFlatten_commutator_H_X_le hX hY hH hXY hHX hHY hc hlow ht
  have h4 := l2_opNorm_spectralFlatten_commutator_H_Y_le hX hY hH hXY hHX hHY hc hlow ht
  have h3' : ‖Xt * Ht - Ht * Xt‖ ≤ 7 * c ^ (-t) * ε := by rw [norm_sub_rev]; exact h3
  have h4' : ‖Yt * Ht - Ht * Yt‖ ≤ 7 * c ^ (-t) * ε := by rw [norm_sub_rev]; exact h4
  have hk1 : ‖(quadraticOperator Xt Yt Ht - (quadraticOperator X Y H) ^ (1 - t)) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 8 * c ^ (-t) * ε := by
    refine le_trans ?_ h1
    have h1u : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 1 = 1 := by simp
    exact l2_opNorm_kronecker_le_left h1u _
  have hk2 : ‖(Xt * Yt - Yt * Xt) ⊗ₖ (sigmaX * sigmaZ)‖ ≤ 4 * c ^ (-t) * ε :=
    (l2_opNorm_kronecker_le_left hsigXZ _).trans h2
  have hk3 : ‖(Xt * Ht - Ht * Xt) ⊗ₖ (sigmaX * sigmaY)‖ ≤ 7 * c ^ (-t) * ε :=
    (l2_opNorm_kronecker_le_left hsigXY _).trans h3'
  have hk4 : ‖(Yt * Ht - Ht * Yt) ⊗ₖ (sigmaZ * sigmaY)‖ ≤ 7 * c ^ (-t) * ε :=
    (l2_opNorm_kronecker_le_left hsigZY _).trans h4'
  rw [hsplit]
  calc
    ‖(quadraticOperator Xt Yt Ht - (quadraticOperator X Y H) ^ (1 - t)) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Xt * Yt - Yt * Xt) ⊗ₖ (sigmaX * sigmaZ) +
        (Xt * Ht - Ht * Xt) ⊗ₖ (sigmaX * sigmaY) +
        (Yt * Ht - Ht * Yt) ⊗ₖ (sigmaZ * sigmaY)‖
        ≤ ‖(quadraticOperator Xt Yt Ht - (quadraticOperator X Y H) ^ (1 - t)) ⊗ₖ
              (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            (Xt * Yt - Yt * Xt) ⊗ₖ (sigmaX * sigmaZ) +
            (Xt * Ht - Ht * Xt) ⊗ₖ (sigmaX * sigmaY)‖ +
            ‖(Yt * Ht - Ht * Yt) ⊗ₖ (sigmaZ * sigmaY)‖ := norm_add_le _ _
    _ ≤ (‖(quadraticOperator Xt Yt Ht - (quadraticOperator X Y H) ^ (1 - t)) ⊗ₖ
              (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            (Xt * Yt - Yt * Xt) ⊗ₖ (sigmaX * sigmaZ)‖ +
            ‖(Xt * Ht - Ht * Xt) ⊗ₖ (sigmaX * sigmaY)‖) +
            ‖(Yt * Ht - Ht * Yt) ⊗ₖ (sigmaZ * sigmaY)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((‖(quadraticOperator Xt Yt Ht - (quadraticOperator X Y H) ^ (1 - t)) ⊗ₖ
              (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ +
            ‖(Xt * Yt - Yt * Xt) ⊗ₖ (sigmaX * sigmaZ)‖) +
            ‖(Xt * Ht - Ht * Xt) ⊗ₖ (sigmaX * sigmaY)‖) +
            ‖(Yt * Ht - Ht * Yt) ⊗ₖ (sigmaZ * sigmaY)‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ ((8 * c ^ (-t) * ε + 4 * c ^ (-t) * ε) + 7 * c ^ (-t) * ε) + 7 * c ^ (-t) * ε := by
          linarith
    _ = 26 * c ^ (-t) * ε := by ring

private lemma isHermitian_spectralFlattenTriple {n : Type*} [Fintype n] [DecidableEq n]
    {X Y H : Matrix n n ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (t : ℝ) :
    (spectralFlattenTriple X Y H t).1.IsHermitian ∧
      (spectralFlattenTriple X Y H t).2.1.IsHermitian ∧
      (spectralFlattenTriple X Y H t).2.2.IsHermitian := by
  let P := (quadraticOperator X Y H) ^ (-t / 4)
  have hP_herm : P.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp
      (CFC.rpow_nonneg : 0 ≤ (quadraticOperator X Y H) ^ (-t / 4))).isHermitian
  have hconj : ∀ {A : Matrix n n ℂ}, A.IsHermitian → (P * A * P).IsHermitian := by
    intro A hA
    have heq : P * A * P = P * A * Pᴴ := by rw [hP_herm.eq]
    rw [heq]
    simpa [Matrix.mul_assoc] using Matrix.isHermitian_mul_mul_conjTranspose P hA
  rw [spectralFlattenTriple_def]
  exact ⟨hconj hX, hconj hY, hconj hH⟩

/-- Explicit Loewner lower bound on $L_{(0,0,0)}(X_t, Y_t, H_t)^2$ along $t \in [0, 1]$:
$c^{-t}(c - 26\epsilon) I \le L_{(0,0,0)}(X_t, Y_t, H_t)^2$. -/
theorem spectralLocalizerOrigin_spectralFlatten_sq_loewner_bound {n : Type*} [Fintype n]
    [DecidableEq n] {X Y H : Matrix n n ℂ} {c ε t : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hXY : Commute X Y) (hHX : ‖H * X - X * H‖ ≤ ε) (hHY : ‖H * Y - Y * H‖ ≤ ε)
    (hc : 0 < c) (hlow : ((c : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let Xt := (spectralFlattenTriple X Y H t).1
    let Yt := (spectralFlattenTriple X Y H t).2.1
    let Ht := (spectralFlattenTriple X Y H t).2.2
    ((c ^ (-t) * (c - 26 * ε) : ℝ) : ℂ) • 1 ≤ (spectralLocalizerOrigin Xt Yt Ht) ^ 2 := by
  dsimp only
  let Xt := (spectralFlattenTriple X Y H t).1
  let Yt := (spectralFlattenTriple X Y H t).2.1
  let Ht := (spectralFlattenTriple X Y H t).2.2
  have hQ := quadraticOperator_posDef_of_loewner_bound hX hY hH hc hlow
  obtain ⟨hXt, hYt, hHt⟩ := isHermitian_spectralFlattenTriple hX hY hH t
  have hLt : (spectralLocalizerOrigin Xt Yt Ht).IsHermitian := by
    rw [spectralLocalizerOrigin_eq_localizer]
    exact spectralLocalizer_isHermitian 0 0 0 hXt hYt hHt
  have hQrpow_herm : ((quadraticOperator X Y H) ^ (1 - t)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp
      (CFC.rpow_nonneg : 0 ≤ (quadraticOperator X Y H) ^ (1 - t))).isHermitian
  have hQrpow_low : ((c ^ (1 - t) : ℝ) : ℂ) • 1 ≤ (quadraticOperator X Y H) ^ (1 - t) := by
    have hconst : ((c ^ (1 - t) : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
        cfc (fun _ : ℝ ↦ c ^ (1 - t)) (quadraticOperator X Y H) := by
      rw [cfc_const (c ^ (1 - t)) (quadraticOperator X Y H) hQ.isHermitian.isSelfAdjoint]
      ext i j
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hconst, CFC.rpow_eq_cfc_real hQ.posSemidef.nonneg]
    refine cfc_mono (fun x hx ↦ ?_) continuousOn_const
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith [ht.2]))
    rw [hQ.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have heig := (isHermitian_smul_one_le_iff hQ.isHermitian c).mp hlow i
    exact Real.rpow_le_rpow hc.le heig (by linarith [ht.2])
  have hkron_low : ((c ^ (1 - t) : ℝ) : ℂ) • (1 : Matrix (n × Fin 2) (n × Fin 2) ℂ) ≤
      ((quadraticOperator X Y H) ^ (1 - t)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    (kronecker_one_smul_one_le_iff _ _).mpr hQrpow_low
  let E := ((quadraticOperator X Y H) ^ (1 - t)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (spectralLocalizerOrigin Xt Yt Ht) ^ 2
  have hE_herm : E.IsHermitian := (isHermitian_kronecker_one hQrpow_herm).sub (hLt.pow 2)
  have hE_norm : ‖E‖ ≤ 26 * c ^ (-t) * ε := by
    rw [norm_sub_rev]
    exact l2_opNorm_spectralLocalizerOrigin_spectralFlatten_sq_sub_le hX hY hH hXY hHX hHY hc hlow
      ht
  have hE_le : E ≤ ((26 * c ^ (-t) * ε : ℝ) : ℂ) • 1 :=
    (isHermitian_le_l2_opNorm_smul_one hE_herm).trans (real_smul_one_le_real_smul_one hE_norm)
  have hpow_eq : c ^ (-t) * (c - 26 * ε) = c ^ (1 - t) - 26 * c ^ (-t) * ε := by
    have h1 : c ^ (1 - t) = c ^ (-t) * c := by
      rw [sub_eq_add_neg, add_comm, Real.rpow_add hc, Real.rpow_one]
    rw [h1]
    ring
  rw [hpow_eq, Matrix.le_iff]
  have hpos1 : (((quadraticOperator X Y H) ^ (1 - t)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ((c ^ (1 - t) : ℝ) : ℂ) • 1).PosSemidef := Matrix.le_iff.mp hkron_low
  have hpos2 : (((26 * c ^ (-t) * ε : ℝ) : ℂ) • 1 - E).PosSemidef := Matrix.le_iff.mp hE_le
  have heq : (spectralLocalizerOrigin Xt Yt Ht) ^ 2 -
      ((c ^ (1 - t) - 26 * c ^ (-t) * ε : ℝ) : ℂ) • 1 =
      (((quadraticOperator X Y H) ^ (1 - t)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        ((c ^ (1 - t) : ℝ) : ℂ) • 1) +
        (((26 * c ^ (-t) * ε : ℝ) : ℂ) • 1 - E) := by
    simp only [E, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, sub_smul]
    abel
  rw [heq]
  exact hpos1.add hpos2

/-- Eq. (L1138–L1139): if $26\epsilon < c$ where $c I \le Q(X, Y, H)$ ($c > 0$), then the
spectrally flattened localizer $L_{(0,0,0)}(X_t, Y_t, H_t)$ remains invertible for every
$t \in [0, 1]$. -/
theorem isUnit_spectralLocalizerOrigin_spectralFlatten {n : Type*} [Fintype n] [DecidableEq n]
    {X Y H : Matrix n n ℂ} {c ε t : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hXY : Commute X Y) (hHX : ‖H * X - X * H‖ ≤ ε) (hHY : ‖H * Y - Y * H‖ ≤ ε)
    (hc : 0 < c) (hlow : ((c : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H)
    (hgap : 26 * ε < c) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let Xt := (spectralFlattenTriple X Y H t).1
    let Yt := (spectralFlattenTriple X Y H t).2.1
    let Ht := (spectralFlattenTriple X Y H t).2.2
    IsUnit (spectralLocalizerOrigin Xt Yt Ht) := by
  dsimp only
  let Xt := (spectralFlattenTriple X Y H t).1
  let Yt := (spectralFlattenTriple X Y H t).2.1
  let Ht := (spectralFlattenTriple X Y H t).2.2
  obtain ⟨hXt, hYt, hHt⟩ := isHermitian_spectralFlattenTriple hX hY hH t
  have hLt : (spectralLocalizerOrigin Xt Yt Ht).IsHermitian := by
    rw [spectralLocalizerOrigin_eq_localizer]
    exact spectralLocalizer_isHermitian 0 0 0 hXt hYt hHt
  have hsq_pos : 0 < c ^ (-t) * (c - 26 * ε) :=
    mul_pos (Real.rpow_pos_of_pos hc (-t)) (sub_pos.mpr hgap)
  have hL2_pd : ((spectralLocalizerOrigin Xt Yt Ht) ^ 2).PosDef :=
    isHermitian_posDef_of_smul_one_le (hLt.pow 2) hsq_pos
      (spectralLocalizerOrigin_spectralFlatten_sq_loewner_bound hX hY hH hXY hHX hHY hc hlow ht)
  have hL2_unit : IsUnit ((spectralLocalizerOrigin Xt Yt Ht) ^ 2) := hL2_pd.isUnit
  rw [sq] at hL2_unit
  exact (IsUnit.mul_iff.mp hL2_unit).1

/-- Explicit lower bound and positivity of the local Clifford gap $\mu_{(0,0,0)}(X_t, Y_t, H_t)$
along $t \in [0, 1]$ whenever $26\epsilon < c$. -/
theorem localCliffordGap_spectralFlatten_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {X Y H : Matrix n n ℂ} {c ε t : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hXY : Commute X Y) (hHX : ‖H * X - X * H‖ ≤ ε) (hHY : ‖H * Y - Y * H‖ ≤ ε)
    (hc : 0 < c) (hlow : ((c : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H)
    (hgap : 26 * ε < c) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let Xt := (spectralFlattenTriple X Y H t).1
    let Yt := (spectralFlattenTriple X Y H t).2.1
    let Ht := (spectralFlattenTriple X Y H t).2.2
    have hHerm : (spectralLocalizer 0 0 0 Xt Yt Ht).IsHermitian := by
      obtain ⟨hXt, hYt, hHt⟩ := isHermitian_spectralFlattenTriple hX hY hH t
      exact spectralLocalizer_isHermitian 0 0 0 hXt hYt hHt
    Real.sqrt (c ^ (-t) * (c - 26 * ε)) ≤ localCliffordGap 0 0 0 hHerm ∧
      0 < localCliffordGap 0 0 0 hHerm := by
  dsimp only
  have hHerm : (spectralLocalizer 0 0 0 (spectralFlattenTriple X Y H t).1
      (spectralFlattenTriple X Y H t).2.1 (spectralFlattenTriple X Y H t).2.2).IsHermitian := by
    obtain ⟨hXt, hYt, hHt⟩ := isHermitian_spectralFlattenTriple hX hY hH t
    exact spectralLocalizer_isHermitian 0 0 0 hXt hYt hHt
  have hsq_pos : 0 < c ^ (-t) * (c - 26 * ε) :=
    mul_pos (Real.rpow_pos_of_pos hc (-t)) (sub_pos.mpr hgap)
  have hloew := spectralLocalizerOrigin_spectralFlatten_sq_loewner_bound
    hX hY hH hXY hHX hHY hc hlow ht
  have hsq_eq : (Real.sqrt (c ^ (-t) * (c - 26 * ε))) ^ 2 = c ^ (-t) * (c - 26 * ε) :=
    Real.sq_sqrt hsq_pos.le
  rw [← hsq_eq] at hloew
  have hle := le_localCliffordGap_of_sq_smul_one_le (Real.sqrt_nonneg _) hHerm hloew
  exact ⟨hle, lt_of_lt_of_le (Real.sqrt_pos.mpr hsq_pos) hle⟩

/-- Combined spectral flattening gap theorem starting directly from
$g^2 I \le L_{(0,0,0)}(X,Y,H)^2$ with $28\epsilon < g^2$: the flattened path $(X_t, Y_t, H_t)$
remains invertible and positively gapped for every $t \in [0, 1]$. -/
theorem localCliffordGap_spectralFlatten_pos_of_origin_sq_bound {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] {X Y H : Matrix n n ℂ} {g ε t : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hXY : Commute X Y) (hHX : ‖H * X - X * H‖ ≤ ε) (hHY : ‖H * Y - Y * H‖ ≤ ε)
    (hg : ((g ^ 2 : ℝ) : ℂ) • 1 ≤ (spectralLocalizerOrigin X Y H) ^ 2)
    (hgap : 28 * ε < g ^ 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let Xt := (spectralFlattenTriple X Y H t).1
    let Yt := (spectralFlattenTriple X Y H t).2.1
    let Ht := (spectralFlattenTriple X Y H t).2.2
    have hHerm : (spectralLocalizer 0 0 0 Xt Yt Ht).IsHermitian := by
      obtain ⟨hXt, hYt, hHt⟩ := isHermitian_spectralFlattenTriple hX hY hH t
      exact spectralLocalizer_isHermitian 0 0 0 hXt hYt hHt
    0 < localCliffordGap 0 0 0 hHerm ∧
      IsUnit (spectralLocalizerOrigin Xt Yt Ht) := by
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) hHX
  have hc : 0 < g ^ 2 - 2 * ε := by linarith
  have hgap' : 26 * ε < g ^ 2 - 2 * ε := by linarith
  have hlow := le_quadraticOperator_of_le_spectralLocalizerOrigin_sq hX hY hH hXY hHX hHY hg
  have hpos := (localCliffordGap_spectralFlatten_pos hX hY hH hXY hHX hHY hc hlow hgap' ht).2
  have hunit :=
    isUnit_spectralLocalizerOrigin_spectralFlatten hX hY hH hXY hHX hHY hc hlow hgap' ht
  exact ⟨hpos, hunit⟩

end

end Papers.arxiv_2503_03948
