/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnny Lim, "Closed Walks Of Low Dimension
   And Twisted Moments On Self-Loop Graphs", arXiv:2509.17035, https://arxiv.org/abs/2509.17035.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17035.TwistedMoments

/-!
# Twisted-Moment Inequalities, Positivity, and Ratio Monotonicity

This module formalizes Section 3 (Theorems 3.4, 3.5, and 3.6) of `arXiv:2509.17035`
(`v9-FINAL_21Sept_.tex`, dated `2025-09-21`, *Closed Walks Of Low Dimension And Twisted Moments On
Self-Loop Graphs* by Johnny Lim): repaired Cauchy–Schwarz inequalities for $\mathcal{M}_q(G_S)$
with explicit domain hypotheses and the `pathGraph 3` counterexample, McClelland-type and
higher-moment lower bounds, strict positivity of all twisted moments for graphs with at least one
edge, and monotonicity of consecutive moment ratios.

## Main declarations

- **Repaired Cauchy–Schwarz and energy/moment bounds**:
  `selfLoopTwistedMoment_sq_le_mul_of_nonneg`, `selfLoopTwistedMoment_sq_le_mul_of_ne`,
  `exists_counterexample_mainInq_pathGraph_three`, `selfLoopEnergy_le_sqrt`,
  `selfLoopTwistedMoment_sq_div_card_le`, `selfLoopTwistedMoment_pow_four_div_card_cube_le`.
- **Strict positivity**: `two_le_selfLoopTwistedMoment_two`, `selfLoopTwistedMoment_two_pos`,
  `selfLoopTwistedMoment_pos_real`, `selfLoopEnergy_pos`, `selfLoopTwistedMoment_pos`,
  `selfLoopTwistedMoment_pos_of_connected`.
- **Ratio monotonicity**: `selfLoopTwistedMoment_ratio_mono_step`,
  `selfLoopTwistedMoment_ratio_mono`, `selfLoopTwistedMoment_ratio_mono_of_connected`.

## Source correspondence

Corresponds to `v9-FINAL_21Sept_.tex` (`arXiv:2509.17035`,
`v9-FINAL_21Sept_.tex`, dated `2025-09-21`):
- `\label{mainInq}` (Theorem 3.4, lines 1282–1309): `selfLoopTwistedMoment_sq_le_mul_of_nonneg`,
  `selfLoopTwistedMoment_sq_le_mul_of_ne`, `exists_counterexample_mainInq_pathGraph_three`.
- McClelland-type bound and `\eqref{eq:IneqMk1}`, `\eqref{eq:IneqMk2}` (lines 1311–1325):
  `selfLoopEnergy_le_sqrt`, `selfLoopTwistedMoment_sq_div_card_le`,
  `selfLoopTwistedMoment_pow_four_div_card_cube_le`.
- `\label{M2}` (Theorem 3.5, lines 1339–1355): `two_le_selfLoopTwistedMoment_two`,
  `selfLoopTwistedMoment_two_pos`, `selfLoopTwistedMoment_pos_real`, `selfLoopEnergy_pos`,
  `selfLoopTwistedMoment_pos`, `selfLoopTwistedMoment_pos_of_connected`.
- `\label{mainInq2}`, `\label{eq:ratio}` (Theorem 3.6, lines 1362–1371):
  `selfLoopTwistedMoment_ratio_mono_step`, `selfLoopTwistedMoment_ratio_mono`,
  `selfLoopTwistedMoment_ratio_mono_of_connected`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2509_17035

open SimpleGraph

/-! ### 1. Repaired Twisted-Moment Cauchy–Schwarz Inequalities and Energy Bounds -/

section MainInequalityAndBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Repaired Cauchy–Schwarz inequality for `selfLoopTwistedMoment` (Variant A): for any finite
self-loop graph `G_S` and any `0 ≤ p ≤ q`, `M_q(G_S) ^ 2 ≤ M_{2q - 2p}(G_S) * M_{2p}(G_S)`. -/
theorem selfLoopTwistedMoment_sq_le_mul_of_nonneg (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    selfLoopTwistedMoment G S q ^ 2 ≤
      selfLoopTwistedMoment G S (2 * q - 2 * p) * selfLoopTwistedMoment G S (2 * p) := by
  rw [selfLoopTwistedMoment_def, selfLoopTwistedMoment_def, selfLoopTwistedMoment_def]
  exact twistedMoment_sq_le_mul_of_nonneg (isHermitian_selfLoopAdjMatrix_real G S) 1 hp hpq

/-- Repaired Cauchy–Schwarz inequality for `selfLoopTwistedMoment` (Variant B): if no
eigenvalue of `G_S` equals `σ / n`, then `M_q(G_S) ^ 2 ≤ M_{2q - 2p}(G_S) * M_{2p}(G_S)` holds
for all `p, q : ℝ`. -/
theorem selfLoopTwistedMoment_sq_le_mul_of_ne (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj]
    (hne : ∀ i : Fin (Fintype.card V),
      selfLoopAdjEigenvalues G S i ≠ (S.card : ℝ) / Fintype.card V)
    (p q : ℝ) :
    selfLoopTwistedMoment G S q ^ 2 ≤
      selfLoopTwistedMoment G S (2 * q - 2 * p) * selfLoopTwistedMoment G S (2 * p) := by
  rw [selfLoopTwistedMoment_def, selfLoopTwistedMoment_def, selfLoopTwistedMoment_def]
  refine twistedMoment_sq_le_mul_of_ne (isHermitian_selfLoopAdjMatrix_real G S) 1 ?_ p q
  simpa only [pow_one, trace_selfLoopAdjMatrix G S ℝ, selfLoopAdjEigenvalues_def G S] using hne

/-- **Counterexample to unguarded negative-exponent Cauchy–Schwarz**: on the connected graph
`pathGraph 3` with `S = Finset.univ` (`σ = 3 ≥ 1`), `p = -1`, and `q = 0`, we have `p ≤ q` and
`λ_1 = 1 = σ / 3`, yet under totalized `0 ^ r` (`0 ^ (-2) = 0`, `0 ^ 0 = 1`)
`M_2 * M_{-2} = 4 < 9 = M_0 ^ 2` (and in standard real analysis `0 ^ (-2)` is undefined). -/
theorem exists_counterexample_mainInq_pathGraph_three :
    ∃ (S : Finset (Fin 3)) (p q : ℝ),
      (pathGraph 3).Connected ∧ 1 ≤ S.card ∧ p ≤ q ∧
        (∃ i : Fin (Fintype.card (Fin 3)),
          selfLoopAdjEigenvalues (pathGraph 3) S i = (S.card : ℝ) / Fintype.card (Fin 3)) ∧
        selfLoopTwistedMoment (pathGraph 3) S (2 * q - 2 * p) *
            selfLoopTwistedMoment (pathGraph 3) S (2 * p) = 4 ∧
        selfLoopTwistedMoment (pathGraph 3) S q ^ 2 = 9 ∧
        selfLoopTwistedMoment (pathGraph 3) S (2 * q - 2 * p) *
            selfLoopTwistedMoment (pathGraph 3) S (2 * p) <
          selfLoopTwistedMoment (pathGraph 3) S q ^ 2 := by
  have heig0 : selfLoopAdjEigenvalues (pathGraph 3) Finset.univ 0 = √2 + 1 := by
    rw [selfLoopAdjEigenvalues_univ]
    have h0 := adjEigenvalues_pathGraph_eq_pathAdjEigenvalue 3 0
    change (pathGraph 3).adjEigenvalues 0 = _ at h0
    simp only [pathAdjEigenvalue_apply, Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat] at h0
    dsimp only
    rw [h0, show ((0 : ℝ) + 1) * Real.pi / (3 + 1) = Real.pi / 4 by ring, Real.cos_pi_div_four]
    ring
  have heig1 : selfLoopAdjEigenvalues (pathGraph 3) Finset.univ 1 = 1 := by
    rw [selfLoopAdjEigenvalues_univ]
    have h1 := adjEigenvalues_pathGraph_eq_pathAdjEigenvalue 3 1
    change (pathGraph 3).adjEigenvalues 1 = _ at h1
    simp only [pathAdjEigenvalue_apply, Fin.val_one, Nat.cast_one, Nat.cast_ofNat] at h1
    dsimp only
    rw [h1, show ((1 : ℝ) + 1) * Real.pi / (3 + 1) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    ring
  have heig2 : selfLoopAdjEigenvalues (pathGraph 3) Finset.univ 2 = -√2 + 1 := by
    rw [selfLoopAdjEigenvalues_univ]
    have h2 := adjEigenvalues_pathGraph_eq_pathAdjEigenvalue 3 2
    change (pathGraph 3).adjEigenvalues 2 = _ at h2
    simp only [pathAdjEigenvalue_apply, Fin.val_two, Nat.cast_ofNat] at h2
    dsimp only
    rw [h2, show ((2 : ℝ) + 1) * Real.pi / (3 + 1) = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
    ring
  have hM2 : selfLoopTwistedMoment (pathGraph 3) Finset.univ 2 = 4 := by
    rw [selfLoopTwistedMoment_two]
    have he : #(pathGraph 3).edgeFinset = 2 := by decide
    rw [he, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hMm2 : selfLoopTwistedMoment (pathGraph 3) Finset.univ (-2) = 1 := by
    let f : Fin (Fintype.card (Fin 3)) → ℝ := fun i ↦
      |selfLoopAdjEigenvalues (pathGraph 3) Finset.univ i -
        ((Finset.univ : Finset (Fin 3)).card : ℝ) / Fintype.card (Fin 3)| ^ (-2 : ℝ)
    rw [selfLoopTwistedMoment_eq_sum]
    change ∑ i, f i = 1
    rw [Fintype.sum_equiv (finCongr (Fintype.card_fin 3)) f
      (fun j : Fin 3 ↦ f (j.cast (Fintype.card_fin 3).symm)) fun _ ↦ rfl, Fin.sum_univ_three]
    have hcard : ((Finset.univ : Finset (Fin 3)).card : ℝ) / Fintype.card (Fin 3) = 1 := by simp
    have hsqrt : |√2| = √2 := abs_of_nonneg (Real.sqrt_nonneg 2)
    change f 0 + f 1 + f 2 = 1
    simp only [f, hcard, heig0, heig1, heig2, add_sub_cancel_right, sub_self, abs_zero,
      Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0), abs_neg, hsqrt]
    rw [Real.rpow_neg (Real.sqrt_nonneg 2), Real.rpow_two, Real.sq_sqrt (by norm_num)]
    norm_num
  have hM0 : selfLoopTwistedMoment (pathGraph 3) Finset.univ 0 ^ 2 = 9 := by
    rw [selfLoopTwistedMoment_zero, Fintype.card_fin]
    norm_num
  refine ⟨Finset.univ, -1, 0, connected_pathGraph_add_one 2, by decide, by norm_num, ⟨1, ?_⟩, ?_,
    hM0, ?_⟩
  · rw [heig1, Finset.card_univ, Fintype.card_fin]
    norm_num
  · rw [show 2 * (0 : ℝ) - 2 * (-1 : ℝ) = 2 by norm_num,
      show 2 * (-1 : ℝ) = -2 by norm_num, hM2, hMm2]
    norm_num
  · rw [show 2 * (0 : ℝ) - 2 * (-1 : ℝ) = 2 by norm_num,
      show 2 * (-1 : ℝ) = -2 by norm_num, hM2, hMm2, hM0]
    norm_num

/-- McClelland-type upper bound on the self-loop graph energy of a nonempty finite graph:
`E(G_S) ≤ √(n * (2m + σ - σ^2 / n))`. -/
theorem selfLoopEnergy_le_sqrt [Nonempty V] (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] :
    selfLoopEnergy G S ≤
      Real.sqrt
        (Fintype.card V * (2 * #G.edgeFinset + S.card - (S.card : ℝ) ^ 2 / Fintype.card V)) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h := selfLoopTwistedMoment_sq_le_mul_of_nonneg G S (p := 1) (q := 1) zero_le_one le_rfl
  rw [show 2 * (1 : ℝ) - 2 * 1 = 0 by norm_num, show 2 * (1 : ℝ) = 2 by norm_num,
    selfLoopTwistedMoment_one, selfLoopTwistedMoment_zero, selfLoopTwistedMoment_two] at h
  exact h

/-- Quadratic moment lower bound on a nonempty finite graph for `0 ≤ q`:
`M_q(G_S) ^ 2 / n ≤ M_{2q}(G_S)`. -/
theorem selfLoopTwistedMoment_sq_div_card_le [Nonempty V] (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] {q : ℝ} (hq : 0 ≤ q) :
    selfLoopTwistedMoment G S q ^ 2 / Fintype.card V ≤ selfLoopTwistedMoment G S (2 * q) := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h := selfLoopTwistedMoment_sq_le_mul_of_nonneg G S (p := 0) (q := q) le_rfl hq
  rw [show 2 * q - 2 * 0 = 2 * q by ring, show 2 * (0 : ℝ) = 0 by ring,
    selfLoopTwistedMoment_zero] at h
  exact (div_le_iff₀ hn_pos).mpr h

/-- Quartic moment lower bound on a nonempty finite graph for `0 ≤ q`:
`M_q(G_S) ^ 4 / n^3 ≤ M_{4q}(G_S)`. -/
theorem selfLoopTwistedMoment_pow_four_div_card_cube_le [Nonempty V] (G : SimpleGraph V)
    (S : Finset V) [DecidableRel G.Adj] {q : ℝ} (hq : 0 ≤ q) :
    selfLoopTwistedMoment G S q ^ 4 / (Fintype.card V : ℝ) ^ 3 ≤
      selfLoopTwistedMoment G S (4 * q) := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h1 := selfLoopTwistedMoment_sq_le_mul_of_nonneg G S (p := 0) (q := q) le_rfl hq
  rw [show 2 * q - 2 * 0 = 2 * q by ring, show 2 * (0 : ℝ) = 0 by ring,
    selfLoopTwistedMoment_zero] at h1
  have h2 := selfLoopTwistedMoment_sq_le_mul_of_nonneg G S (p := 0) (q := 2 * q) le_rfl
    (mul_nonneg zero_le_two hq)
  rw [show 2 * (2 * q) - 2 * 0 = 4 * q by ring, show 2 * (0 : ℝ) = 0 by ring,
    selfLoopTwistedMoment_zero] at h2
  have h4 :
      selfLoopTwistedMoment G S q ^ 4 ≤
        selfLoopTwistedMoment G S (4 * q) * (Fintype.card V : ℝ) ^ 3 := by
    calc
      selfLoopTwistedMoment G S q ^ 4
          = (selfLoopTwistedMoment G S q ^ 2) ^ 2 := by ring
      _ ≤ (selfLoopTwistedMoment G S (2 * q) * Fintype.card V) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = selfLoopTwistedMoment G S (2 * q) ^ 2 * (Fintype.card V : ℝ) ^ 2 := by ring
      _ ≤ (selfLoopTwistedMoment G S (4 * q) * Fintype.card V) * (Fintype.card V : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = selfLoopTwistedMoment G S (4 * q) * (Fintype.card V : ℝ) ^ 3 := by ring
  exact (div_le_iff₀ (pow_pos hn_pos 3)).mpr h4

end MainInequalityAndBounds

/-! ### 2. Positivity of Twisted Moments and Ratio Monotonicity -/

section PositivityAndRatioMonotonicity

private lemma one_le_card_edgeFinset_of_connected {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    1 ≤ #G.edgeFinset := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨w⟩ := hconn u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ x _ hadj _ =>
      exact Finset.card_pos.mpr ⟨s(u, x), G.mem_edgeFinset.mpr hadj⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Whenever `G` has at least one edge, `2 ≤ M_2(G_S)`. -/
theorem two_le_selfLoopTwistedMoment_two (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj]
    (he : 1 ≤ #G.edgeFinset) :
    2 ≤ selfLoopTwistedMoment G S 2 := by
  obtain ⟨e, he_mem⟩ := Finset.card_pos.mp he
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he_mem)
  have hnt : Nontrivial V := ⟨⟨u, v, huv⟩⟩
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hS_le : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ S
  have hm_ge : (1 : ℝ) ≤ #G.edgeFinset := by exact_mod_cast he
  have hnonneg : 0 ≤ (S.card : ℝ) * ((Fintype.card V : ℝ) - S.card) / Fintype.card V :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hS_le)) hn_pos.le
  rw [selfLoopTwistedMoment_two]
  have hid :
      2 * (#G.edgeFinset : ℝ) + (S.card : ℝ) - (S.card : ℝ) ^ 2 / Fintype.card V =
        2 * (#G.edgeFinset : ℝ) +
          (S.card : ℝ) * ((Fintype.card V : ℝ) - S.card) / Fintype.card V := by
    field_simp
    ring
  rw [hid]
  linarith

/-- Whenever `G` has at least one edge, `0 < M_2(G_S)`. -/
theorem selfLoopTwistedMoment_two_pos (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj]
    (he : 1 ≤ #G.edgeFinset) :
    0 < selfLoopTwistedMoment G S 2 :=
  lt_of_lt_of_le (by norm_num) (two_le_selfLoopTwistedMoment_two G S he)

/-- Whenever `G` has at least one edge, every real twisted moment `M_q(G_S)` is strictly
positive. -/
theorem selfLoopTwistedMoment_pos_real (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj]
    (he : 1 ≤ #G.edgeFinset) (q : ℝ) :
    0 < selfLoopTwistedMoment G S q := by
  have h2 := selfLoopTwistedMoment_two_pos G S he
  have hex :
      ∃ i : Fin (Fintype.card V),
        selfLoopAdjEigenvalues G S i ≠ (S.card : ℝ) / Fintype.card V := by
    by_contra hall
    push Not at hall
    rw [selfLoopTwistedMoment_eq_sum] at h2
    have hzero :
        ∑ i : Fin (Fintype.card V),
            |selfLoopAdjEigenvalues G S i - (S.card : ℝ) / Fintype.card V| ^ (2 : ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hpos_i₀ :
      0 < |selfLoopAdjEigenvalues G S i₀ - (S.card : ℝ) / Fintype.card V| ^ q :=
    Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hi₀)) q
  have hle :
      |selfLoopAdjEigenvalues G S i₀ - (S.card : ℝ) / Fintype.card V| ^ q ≤
        ∑ i : Fin (Fintype.card V),
          |selfLoopAdjEigenvalues G S i - (S.card : ℝ) / Fintype.card V| ^ q :=
    Finset.single_le_sum (f := fun i ↦
      |selfLoopAdjEigenvalues G S i - (S.card : ℝ) / Fintype.card V| ^ q)
      (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) q) (Finset.mem_univ i₀)
  rw [selfLoopTwistedMoment_eq_sum]
  exact hpos_i₀.trans_le hle

/-- Whenever `G` has at least one edge, `0 < selfLoopEnergy G S`. -/
theorem selfLoopEnergy_pos (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj]
    (he : 1 ≤ #G.edgeFinset) : 0 < selfLoopEnergy G S := by
  rw [← selfLoopTwistedMoment_one]
  exact selfLoopTwistedMoment_pos_real G S he 1

/-- Whenever `G` has at least one edge, `0 < M_i(G_S)` for every `i : ℕ`. -/
theorem selfLoopTwistedMoment_pos (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj]
    (he : 1 ≤ #G.edgeFinset) (i : ℕ) : 0 < selfLoopTwistedMoment G S i :=
  selfLoopTwistedMoment_pos_real G S he i

/-- For any connected graph `G` with `2 ≤ Fintype.card V`, `0 < M_i(G_S)` for every `i : ℕ`. -/
theorem selfLoopTwistedMoment_pos_of_connected (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (i : ℕ) :
    0 < selfLoopTwistedMoment G S i :=
  selfLoopTwistedMoment_pos G S (one_le_card_edgeFinset_of_connected G hconn hn) i

/-- Single-step ratio monotonicity: whenever `1 ≤ #G.edgeFinset`,
`M_{k + 1}(G_S) / M_k(G_S) ≤ M_{k + 2}(G_S) / M_{k + 1}(G_S)` for all `k : ℕ`. -/
theorem selfLoopTwistedMoment_ratio_mono_step (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] (he : 1 ≤ #G.edgeFinset) (k : ℕ) :
    selfLoopTwistedMoment G S (k + 1) / selfLoopTwistedMoment G S k ≤
      selfLoopTwistedMoment G S (k + 2) / selfLoopTwistedMoment G S (k + 1) := by
  have hk0 : 0 < selfLoopTwistedMoment G S k := selfLoopTwistedMoment_pos G S he k
  have hk1 : 0 < selfLoopTwistedMoment G S (k + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using selfLoopTwistedMoment_pos G S he (k + 1)
  rw [div_le_div_iff₀ hk0 hk1]
  have hcs := selfLoopTwistedMoment_sq_le_mul_of_nonneg G S (p := (k : ℝ) / 2)
    (q := (k : ℝ) + 1) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [show 2 * ((k : ℝ) + 1) - 2 * ((k : ℝ) / 2) = (k : ℝ) + 2 by ring,
    show 2 * ((k : ℝ) / 2) = (k : ℝ) by ring, sq] at hcs
  exact hcs

/-- Full ratio monotonicity for twisted moments: whenever `1 ≤ #G.edgeFinset` and `a ≤ b`,
`M_{a + 1}(G_S) / M_a(G_S) ≤ M_{b + 1}(G_S) / M_b(G_S)`. -/
theorem selfLoopTwistedMoment_ratio_mono (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj]
    (he : 1 ≤ #G.edgeFinset) {a b : ℕ} (hab : a ≤ b) :
    selfLoopTwistedMoment G S (a + 1) / selfLoopTwistedMoment G S a ≤
      selfLoopTwistedMoment G S (b + 1) / selfLoopTwistedMoment G S b :=
  (monotone_nat_of_le_succ
    (f := fun k : ℕ ↦ selfLoopTwistedMoment G S (k + 1) / selfLoopTwistedMoment G S k) fun k ↦ by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        selfLoopTwistedMoment_ratio_mono_step G S he k) hab

/-- Full ratio monotonicity for twisted moments on connected graphs with `2 ≤ Fintype.card V`. -/
theorem selfLoopTwistedMoment_ratio_mono_of_connected (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) {a b : ℕ}
    (hab : a ≤ b) :
    selfLoopTwistedMoment G S (a + 1) / selfLoopTwistedMoment G S a ≤
      selfLoopTwistedMoment G S (b + 1) / selfLoopTwistedMoment G S b :=
  selfLoopTwistedMoment_ratio_mono G S (one_le_card_edgeFinset_of_connected G hconn hn) hab

end PositivityAndRatioMonotonicity

end Papers.arxiv_2509_17035
