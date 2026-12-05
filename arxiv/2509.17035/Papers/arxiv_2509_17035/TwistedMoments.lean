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

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2509_17035.SelfLoopGraphs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Self-Loop Graph Energy, Twisted Moments, and Low-Order Formulas

This module formalizes Section 3 (Definitions, Remark 3.2, and Proposition 3.3) of
`arXiv:2509.17035` (`v9-FINAL_21Sept_.tex`, dated `2025-09-21`, *Closed Walks Of Low Dimension And
Twisted Moments On Self-Loop Graphs* by Johnny Lim): general $\mathsf{M}_k(B)$-twisted moments
of real Hermitian matrices, the self-loop graph energy $\mathcal{E}(G_S)$ and
$\mathsf{M}_1$-twisted moments $\mathcal{M}_q(G_S)$, isomorphism invariance, and exact closed-form
expressions for $q = 0, 1, 2, 3, 4$, together with the `cycleGraph 6` counterexample and repaired
cutoff formula for $\mathcal{M}_3(G_S)$.

## Main declarations

- **Matrix twisted moments**: `twistedMoment`, `twistedMoment_def`, `twistedMoment_nonneg`,
  `twistedMoment_zero`, `twistedMoment_sq_le_mul_of_nonneg`, `twistedMoment_sq_le_mul_of_ne`.
- **Self-loop energy, twisted moments, and invariance**: `selfLoopEnergy`, `selfLoopEnergy_def`,
  `selfLoopEnergy_nonneg`, `selfLoopEnergy_empty`, `selfLoopEnergy_iso_eq`,
  `selfLoopTwistedMoment`, `selfLoopTwistedMoment_def`, `selfLoopTwistedMoment_eq_sum`,
  `selfLoopTwistedMoment_nonneg`, `selfLoopTwistedMoment_zero`, `selfLoopTwistedMoment_one`,
  `selfLoopTwistedMoment_natCast`, `selfLoopTwistedMoment_iso_eq`.
- **Low-order moment formulas**: `selfLoopTwistedMoment_two_eq_selfLoopClosedWalkCount_sub`,
  `selfLoopTwistedMoment_two`, `selfLoopTwistedMoment_four`, `selfLoopTwistedMoment_three`,
  `selfLoopTwistedMoment_three_cutoff`, `exists_counterexample_M3eq_cycleGraph_six`.

## Source correspondence

Corresponds to `v9-FINAL_21Sept_.tex` (`arXiv:2509.17035`,
`v9-FINAL_21Sept_.tex`, dated `2025-09-21`):
- `\label{eq:energy}` (line 320): `selfLoopEnergy`, `selfLoopEnergy_def`,
  `selfLoopEnergy_nonneg`, `selfLoopEnergy_empty`, `selfLoopEnergy_iso_eq`.
- `\label{def3.1}` (Definition 3.1, lines 1194–1200): `twistedMoment`, `twistedMoment_def`,
  `twistedMoment_nonneg`.
- `\label{eq:MqGS}`, `\label{eq:M0eq}`, `\label{eq:M1eq}`, `\label{eq:M2eq}` (Remark 3.2 and
  equations (15)–(18), lines 1202–1221): `selfLoopTwistedMoment`,
  `selfLoopTwistedMoment_eq_sum`, `selfLoopTwistedMoment_iso_eq`, `selfLoopTwistedMoment_zero`,
  `selfLoopTwistedMoment_one`, `selfLoopTwistedMoment_two`,
  `selfLoopTwistedMoment_two_eq_selfLoopClosedWalkCount_sub`.
- `\label{M34formula}`, `\label{eq:M3eq}`, `\label{eq:M4eq}` (Proposition 3.3, lines 1223–1277):
  `selfLoopTwistedMoment_four`, `selfLoopTwistedMoment_three`,
  `selfLoopTwistedMoment_three_cutoff`, `exists_counterexample_M3eq_cycleGraph_six`.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2509_17035

open SimpleGraph Matrix

/-! ### 1. Matrix Twisted Moments -/

section TwistedMoment

private lemma sum_rpow_sq_le_mul {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) {p q : ℝ}
    (hsplit : ∀ i ∈ s, x i ^ q = x i ^ (q - p) * x i ^ p) :
    (∑ i ∈ s, x i ^ q) ^ 2 ≤
      (∑ i ∈ s, x i ^ (2 * q - 2 * p)) * (∑ i ∈ s, x i ^ (2 * p)) := by
  calc
    (∑ i ∈ s, x i ^ q) ^ 2
        = (∑ i ∈ s, x i ^ (q - p) * x i ^ p) ^ 2 := by rw [Finset.sum_congr rfl hsplit]
    _ ≤ (∑ i ∈ s, (x i ^ (q - p)) ^ 2) * (∑ i ∈ s, (x i ^ p) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ = (∑ i ∈ s, x i ^ (2 * q - 2 * p)) * (∑ i ∈ s, x i ^ (2 * p)) := by
          congr 1 <;> refine Finset.sum_congr rfl fun i hi ↦ ?_
          · rw [← Real.rpow_two, ← Real.rpow_mul (hx i hi)]
            ring_nf
          · rw [← Real.rpow_two, ← Real.rpow_mul (hx i hi)]
            ring_nf

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The `M_k(B)`-twisted moment of exponent `q` of a real Hermitian matrix `B`:
`∑ i, |λ_i(B) - Tr(B^k) / n| ^ q`. -/
noncomputable def twistedMoment {B : Matrix n n ℝ} (hB : B.IsHermitian) (k : ℕ) (q : ℝ) : ℝ :=
  ∑ i : Fin (Fintype.card n), |hB.eigenvalues₀ i - (B ^ k).trace / Fintype.card n| ^ q

/-- Definitional expansion of `twistedMoment`. -/
theorem twistedMoment_def {B : Matrix n n ℝ} (hB : B.IsHermitian) (k : ℕ) (q : ℝ) :
    twistedMoment hB k q =
      ∑ i : Fin (Fintype.card n), |hB.eigenvalues₀ i - (B ^ k).trace / Fintype.card n| ^ q := by
  rfl

/-- Every twisted moment of a real Hermitian matrix is nonnegative. -/
theorem twistedMoment_nonneg {B : Matrix n n ℝ} (hB : B.IsHermitian) (k : ℕ) (q : ℝ) :
    0 ≤ twistedMoment hB k q := by
  rw [twistedMoment_def]
  exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- The `0`-th twisted moment of an `n × n` real Hermitian matrix equals `Fintype.card n`. -/
@[simp]
theorem twistedMoment_zero {B : Matrix n n ℝ} (hB : B.IsHermitian) (k : ℕ) :
    twistedMoment hB k 0 = (Fintype.card n : ℝ) := by
  simp [twistedMoment_def]

/-- Cauchy–Schwarz inequality for `twistedMoment` when `0 ≤ p ≤ q`. -/
theorem twistedMoment_sq_le_mul_of_nonneg {B : Matrix n n ℝ} (hB : B.IsHermitian) (k : ℕ)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    twistedMoment hB k q ^ 2 ≤
      twistedMoment hB k (2 * q - 2 * p) * twistedMoment hB k (2 * p) := by
  rw [twistedMoment_def, twistedMoment_def, twistedMoment_def]
  refine sum_rpow_sq_le_mul Finset.univ _ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (sub_nonneg.mpr hpq) hp, sub_add_cancel]

/-- Cauchy–Schwarz inequality for `twistedMoment` for arbitrary `p, q : ℝ` when no eigenvalue
equals `Tr(B^k) / n`. -/
theorem twistedMoment_sq_le_mul_of_ne {B : Matrix n n ℝ} (hB : B.IsHermitian) (k : ℕ)
    (hne : ∀ i : Fin (Fintype.card n), hB.eigenvalues₀ i ≠ (B ^ k).trace / Fintype.card n)
    (p q : ℝ) :
    twistedMoment hB k q ^ 2 ≤
      twistedMoment hB k (2 * q - 2 * p) * twistedMoment hB k (2 * p) := by
  rw [twistedMoment_def, twistedMoment_def, twistedMoment_def]
  refine sum_rpow_sq_le_mul Finset.univ _ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  have hx : 0 < |hB.eigenvalues₀ i - (B ^ k).trace / Fintype.card n| :=
    abs_pos.mpr (sub_ne_zero.mpr (hne i))
  rw [← Real.rpow_add hx, sub_add_cancel]

end TwistedMoment

/-! ### 2. Self-Loop Graph Energy, Twisted Moments, and Isomorphism Invariance -/

section SelfLoopEnergyAndMoments

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The self-loop graph energy `E(G_S) = ∑ i, |λ_i(G_S) - σ / n|` of a finite self-loop graph
`G_S`. -/
noncomputable def selfLoopEnergy (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] : ℝ :=
  ∑ i : Fin (Fintype.card V), |selfLoopAdjEigenvalues G S i - (S.card : ℝ) / Fintype.card V|

/-- Definitional expansion of `selfLoopEnergy`. -/
theorem selfLoopEnergy_def (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    selfLoopEnergy G S =
      ∑ i : Fin (Fintype.card V),
        |selfLoopAdjEigenvalues G S i - (S.card : ℝ) / Fintype.card V| := by
  rfl

/-- The self-loop graph energy of any finite self-loop graph is nonnegative. -/
theorem selfLoopEnergy_nonneg (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    0 ≤ selfLoopEnergy G S := by
  rw [selfLoopEnergy_def]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- With no loops (`S = ∅`), `selfLoopEnergy G ∅` agrees with `G.energy`. -/
@[simp]
theorem selfLoopEnergy_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    selfLoopEnergy G ∅ = G.energy := by
  rw [selfLoopEnergy_def, energy_def]
  simp [selfLoopAdjEigenvalues_empty]

/-- The `M_1(G_S)`-twisted moment `M_q(G_S) = ∑ i, |λ_i(G_S) - σ / n| ^ q` of a finite
self-loop graph `G_S`. -/
noncomputable def selfLoopTwistedMoment (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj]
    (q : ℝ) : ℝ :=
  twistedMoment (isHermitian_selfLoopAdjMatrix_real G S) 1 q

/-- Definitional expansion of `selfLoopTwistedMoment`. -/
theorem selfLoopTwistedMoment_def (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj]
    (q : ℝ) :
    selfLoopTwistedMoment G S q =
      twistedMoment (isHermitian_selfLoopAdjMatrix_real G S) 1 q := by
  rfl

/-- Explicit eigenvalue-sum formula for `selfLoopTwistedMoment`. -/
theorem selfLoopTwistedMoment_eq_sum (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj]
    (q : ℝ) :
    selfLoopTwistedMoment G S q =
      ∑ i : Fin (Fintype.card V),
        |selfLoopAdjEigenvalues G S i - (S.card : ℝ) / Fintype.card V| ^ q := by
  rw [selfLoopTwistedMoment_def, twistedMoment_def]
  simp only [pow_one, trace_selfLoopAdjMatrix G S ℝ, selfLoopAdjEigenvalues_def G S]

/-- Every twisted moment of any finite self-loop graph is nonnegative. -/
theorem selfLoopTwistedMoment_nonneg (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj]
    (q : ℝ) : 0 ≤ selfLoopTwistedMoment G S q := by
  rw [selfLoopTwistedMoment_def]
  exact twistedMoment_nonneg _ 1 q

/-- The `0`-th twisted moment of a finite self-loop graph `G_S` equals `Fintype.card V`. -/
@[simp]
theorem selfLoopTwistedMoment_zero (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    selfLoopTwistedMoment G S 0 = (Fintype.card V : ℝ) := by
  rw [selfLoopTwistedMoment_def, twistedMoment_zero]

/-- The first twisted moment of `G_S` equals the self-loop graph energy `selfLoopEnergy G S`. -/
@[simp]
theorem selfLoopTwistedMoment_one (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    selfLoopTwistedMoment G S 1 = selfLoopEnergy G S := by
  rw [selfLoopTwistedMoment_eq_sum, selfLoopEnergy_def]
  simp only [Real.rpow_one]

/-- Natural-exponent expansion of `selfLoopTwistedMoment`. -/
theorem selfLoopTwistedMoment_natCast (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj]
    (k : ℕ) :
    selfLoopTwistedMoment G S k =
      ∑ i : Fin (Fintype.card V),
        |selfLoopAdjEigenvalues G S i - (S.card : ℝ) / Fintype.card V| ^ k := by
  rw [selfLoopTwistedMoment_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Real.rpow_natCast _ k

end SelfLoopEnergyAndMoments

section IsoInvariance

/-- Graph isomorphisms preserve `selfLoopTwistedMoment`. -/
theorem selfLoopTwistedMoment_iso_eq {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (S : Finset V) (q : ℝ) :
    selfLoopTwistedMoment G S q =
      selfLoopTwistedMoment H (S.map e.toEquiv.toEmbedding) q := by
  rw [selfLoopTwistedMoment_eq_sum, selfLoopTwistedMoment_eq_sum,
    selfLoopAdjEigenvalues_iso_eq e S, Finset.card_map]
  have hcard : (Fintype.card V : ℝ) = Fintype.card W := by rw [Fintype.card_congr e.toEquiv]
  refine Fintype.sum_equiv (finCongr (Fintype.card_congr e.toEquiv)) _ _ fun i ↦ ?_
  simp only [Function.comp_apply, hcard]

/-- Graph isomorphisms preserve `selfLoopEnergy`. -/
theorem selfLoopEnergy_iso_eq {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (S : Finset V) :
    selfLoopEnergy G S = selfLoopEnergy H (S.map e.toEquiv.toEmbedding) := by
  simpa only [← selfLoopTwistedMoment_one] using selfLoopTwistedMoment_iso_eq e S 1

end IsoInvariance

/-! ### 3. Low-Order Formulas (`q = 2, 3, 4`) and `C₆` Counterexample -/

section LowOrderMoments

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_selfLoopAdjEigenvalues_pow_eq_walkCount (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] (k : ℕ) :
    ∑ i : Fin (Fintype.card V), selfLoopAdjEigenvalues G S i ^ k =
      (selfLoopClosedWalkCount G S k : ℝ) := by
  rw [← selfLoopSpectralMoment_def G S k, selfLoopSpectralMoment_eq_selfLoopClosedWalkCount G S k]

/-- The second twisted moment of a nonempty finite self-loop graph `G_S` equals
`w_2^{cl}(G_S) - σ ^ 2 / n`. -/
theorem selfLoopTwistedMoment_two_eq_selfLoopClosedWalkCount_sub [Nonempty V] (G : SimpleGraph V)
    (S : Finset V) [DecidableRel G.Adj] :
    selfLoopTwistedMoment G S 2 =
      (selfLoopClosedWalkCount G S 2 : ℝ) - (S.card : ℝ) ^ 2 / Fintype.card V := by
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set c : ℝ := (S.card : ℝ) / Fintype.card V
  have hsq :
      selfLoopTwistedMoment G S 2 =
        ∑ i : Fin (Fintype.card V), (selfLoopAdjEigenvalues G S i - c) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, selfLoopTwistedMoment_natCast]
    refine Finset.sum_congr rfl fun i _ ↦ sq_abs _
  rw [hsq]
  have hexp :
      ∑ i : Fin (Fintype.card V), (selfLoopAdjEigenvalues G S i - c) ^ 2 =
        (∑ i : Fin (Fintype.card V), selfLoopAdjEigenvalues G S i ^ 2) -
          2 * c * (∑ i : Fin (Fintype.card V), selfLoopAdjEigenvalues G S i) +
          (Fintype.card V : ℝ) * c ^ 2 := by
    have hterm : ∀ i : Fin (Fintype.card V),
        (selfLoopAdjEigenvalues G S i - c) ^ 2 =
          selfLoopAdjEigenvalues G S i ^ 2 - 2 * c * selfLoopAdjEigenvalues G S i + c ^ 2 :=
      fun _ ↦ by ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    simp_rw [← Finset.mul_sum]
  rw [hexp, sum_selfLoopAdjEigenvalues_pow_eq_walkCount, sum_selfLoopAdjEigenvalues_eq_card G S]
  dsimp only [c]
  field_simp
  ring

/-- The second twisted moment of a nonempty finite self-loop graph `G_S` equals
`2 * #G.edgeFinset + σ - σ ^ 2 / n`. -/
theorem selfLoopTwistedMoment_two [Nonempty V] (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] :
    selfLoopTwistedMoment G S 2 =
      2 * (#G.edgeFinset : ℝ) + (S.card : ℝ) - (S.card : ℝ) ^ 2 / Fintype.card V := by
  rw [selfLoopTwistedMoment_two_eq_selfLoopClosedWalkCount_sub, selfLoopClosedWalkCount_two G S]
  push_cast
  ring

/-- The fourth twisted moment of a nonempty finite self-loop graph `G_S` equals
`w_4^{cl}(G_S) - 4 σ / n * w_3^{cl}(G_S) + 6 σ^2 / n^2 * w_2^{cl}(G_S) - 3 σ^4 / n^3`. -/
theorem selfLoopTwistedMoment_four [Nonempty V] (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] :
    selfLoopTwistedMoment G S 4 =
      (selfLoopClosedWalkCount G S 4 : ℝ) -
        4 * (S.card : ℝ) / Fintype.card V * (selfLoopClosedWalkCount G S 3 : ℝ) +
        6 * (S.card : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2 * (selfLoopClosedWalkCount G S 2 : ℝ) -
        3 * (S.card : ℝ) ^ 4 / (Fintype.card V : ℝ) ^ 3 := by
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set c : ℝ := (S.card : ℝ) / Fintype.card V
  have h4 :
      selfLoopTwistedMoment G S 4 =
        ∑ i : Fin (Fintype.card V), (selfLoopAdjEigenvalues G S i - c) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, selfLoopTwistedMoment_natCast]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  rw [h4]
  have hexp :
      ∑ i : Fin (Fintype.card V), (selfLoopAdjEigenvalues G S i - c) ^ 4 =
        (∑ i : Fin (Fintype.card V), selfLoopAdjEigenvalues G S i ^ 4) -
          4 * c * (∑ i : Fin (Fintype.card V), selfLoopAdjEigenvalues G S i ^ 3) +
          6 * c ^ 2 * (∑ i : Fin (Fintype.card V), selfLoopAdjEigenvalues G S i ^ 2) -
          4 * c ^ 3 * (∑ i : Fin (Fintype.card V), selfLoopAdjEigenvalues G S i) +
          (Fintype.card V : ℝ) * c ^ 4 := by
    have hterm : ∀ i : Fin (Fintype.card V),
        (selfLoopAdjEigenvalues G S i - c) ^ 4 =
          selfLoopAdjEigenvalues G S i ^ 4 - 4 * c * selfLoopAdjEigenvalues G S i ^ 3 +
            6 * c ^ 2 * selfLoopAdjEigenvalues G S i ^ 2 -
            4 * c ^ 3 * selfLoopAdjEigenvalues G S i + c ^ 4 := fun _ ↦ by ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    simp_rw [← Finset.mul_sum]
  rw [hexp, sum_selfLoopAdjEigenvalues_pow_eq_walkCount,
    sum_selfLoopAdjEigenvalues_pow_eq_walkCount, sum_selfLoopAdjEigenvalues_pow_eq_walkCount,
    sum_selfLoopAdjEigenvalues_eq_card G S]
  dsimp only [c]
  field_simp
  ring

private lemma sum_filter_lt_eq_sum_fin {n j : ℕ} (hj : j ≤ n) (f : Fin n → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < j), f i =
      ∑ i : Fin j, f (Fin.castLE hj i) := by
  symm
  refine Finset.sum_bij (fun (i : Fin j) _ ↦ Fin.castLE hj i) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro k hk
    exact ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma sum_mul_abs_sub_eq {n : ℕ} (lam : Fin n → ℝ) (c : ℝ) (j : ℕ)
    (hlo : ∀ i : Fin n, i.1 < j → c ≤ lam i) (hhi : ∀ i : Fin n, j ≤ i.1 → lam i ≤ c)
    (h : Fin n → ℝ) :
    ∑ i : Fin n, h i * |lam i - c| =
      2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < j), h i * (lam i - c)) -
        ∑ i : Fin n, h i * (lam i - c) := by
  let s₁ := Finset.univ.filter (fun i : Fin n ↦ i.1 < j)
  let s₂ := Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < j)
  have hpart :
      ∑ i : Fin n, h i * |lam i - c| =
        ∑ i ∈ s₁, h i * |lam i - c| + ∑ i ∈ s₂, h i * |lam i - c| :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < j)
      fun i ↦ h i * |lam i - c|).symm
  have hs1 : ∑ i ∈ s₁, h i * |lam i - c| = ∑ i ∈ s₁, h i * (lam i - c) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (hlo i (Finset.mem_filter.mp hi).2))]
  have hs2 : ∑ i ∈ s₂, h i * |lam i - c| = -(∑ i ∈ s₂, h i * (lam i - c)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : j ≤ i.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
    rw [abs_of_nonpos (sub_nonpos.mpr (hhi i hle)), mul_neg]
  have hsum :
      ∑ i : Fin n, h i * (lam i - c) =
        ∑ i ∈ s₁, h i * (lam i - c) + ∑ i ∈ s₂, h i * (lam i - c) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < j)
      fun i ↦ h i * (lam i - c)).symm
  rw [hpart, hs1, hs2, hsum]
  ring

/-- Repaired formula for the third twisted moment `M_3(G_S)` of a nonempty finite self-loop graph:
assuming `j ≤ Fintype.card V`, the lower cutoff `σ / n ≤ λ_i(G_S)` for `i < j`, and the upper
cutoff `λ_i(G_S) ≤ σ / n` for `j ≤ i`, `M_3(G_S)` satisfies the exact prefix-sum decomposition. -/
theorem selfLoopTwistedMoment_three [Nonempty V] (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] {j : ℕ} (hj : j ≤ Fintype.card V)
    (hlo : ∀ i : Fin (Fintype.card V), i.1 < j →
      (S.card : ℝ) / Fintype.card V ≤ selfLoopAdjEigenvalues G S i)
    (hhi : ∀ i : Fin (Fintype.card V), j ≤ i.1 →
      selfLoopAdjEigenvalues G S i ≤ (S.card : ℝ) / Fintype.card V) :
    selfLoopTwistedMoment G S 3 =
      2 * (∑ i : Fin j, selfLoopAdjEigenvalues G S (Fin.castLE hj i) ^ 3) -
        6 * (S.card : ℝ) / Fintype.card V *
          (∑ i : Fin j, selfLoopAdjEigenvalues G S (Fin.castLE hj i) ^ 2) +
        4 * (S.card : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2 *
          (∑ i : Fin j, selfLoopAdjEigenvalues G S (Fin.castLE hj i)) -
        (selfLoopClosedWalkCount G S 3 : ℝ) +
        3 * (S.card : ℝ) / Fintype.card V * (selfLoopClosedWalkCount G S 2 : ℝ) -
        2 * (S.card : ℝ) ^ 3 / (Fintype.card V : ℝ) ^ 2 +
        (S.card : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2 * selfLoopEnergy G S := by
  set lam := selfLoopAdjEigenvalues G S
  set c : ℝ := (S.card : ℝ) / Fintype.card V
  set s₁ := Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.1 < j)
  have h3 :
      selfLoopTwistedMoment G S 3 =
        (∑ i : Fin (Fintype.card V), lam i ^ 2 * |lam i - c|) -
          2 * c * (∑ i : Fin (Fintype.card V), lam i * |lam i - c|) +
          c ^ 2 * selfLoopEnergy G S := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, selfLoopTwistedMoment_natCast,
      selfLoopEnergy_def]
    change (∑ i : Fin (Fintype.card V), |lam i - c| ^ 3) =
      (∑ i : Fin (Fintype.card V), lam i ^ 2 * |lam i - c|) -
        2 * c * (∑ i : Fin (Fintype.card V), lam i * |lam i - c|) +
        c ^ 2 * ∑ i : Fin (Fintype.card V), |lam i - c|
    have hterm : ∀ i : Fin (Fintype.card V),
        |lam i - c| ^ 3 =
          lam i ^ 2 * |lam i - c| - 2 * c * (lam i * |lam i - c|) + c ^ 2 * |lam i - c| := by
      intro i
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, sq_abs]
      ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [← Finset.mul_sum]
  have hpart2 :
      ∑ i : Fin (Fintype.card V), lam i ^ 2 * |lam i - c| =
        2 * (∑ i ∈ s₁, lam i ^ 3) - 2 * c * (∑ i ∈ s₁, lam i ^ 2) -
          (selfLoopClosedWalkCount G S 3 : ℝ) + c * (selfLoopClosedWalkCount G S 2 : ℝ) := by
    have hterm2 :
        ∀ i : Fin (Fintype.card V), lam i ^ 2 * (lam i - c) = lam i ^ 3 - c * lam i ^ 2 :=
      fun _ ↦ by ring
    have h1 :
        ∑ i ∈ s₁, lam i ^ 2 * (lam i - c) =
          (∑ i ∈ s₁, lam i ^ 3) - c * (∑ i ∈ s₁, lam i ^ 2) := by
      simp only [hterm2, Finset.sum_sub_distrib]
      simp_rw [← Finset.mul_sum]
    have h2 :
        ∑ i : Fin (Fintype.card V), lam i ^ 2 * (lam i - c) =
          (selfLoopClosedWalkCount G S 3 : ℝ) - c * (selfLoopClosedWalkCount G S 2 : ℝ) := by
      simp only [hterm2, Finset.sum_sub_distrib]
      simp_rw [← Finset.mul_sum]
      dsimp only [lam]
      rw [sum_selfLoopAdjEigenvalues_pow_eq_walkCount,
        sum_selfLoopAdjEigenvalues_pow_eq_walkCount]
    rw [sum_mul_abs_sub_eq lam c j hlo hhi (fun i ↦ lam i ^ 2), h1, h2]
    ring
  have hpart1 :
      ∑ i : Fin (Fintype.card V), lam i * |lam i - c| =
        2 * (∑ i ∈ s₁, lam i ^ 2) - 2 * c * (∑ i ∈ s₁, lam i) -
          (selfLoopClosedWalkCount G S 2 : ℝ) + c * (S.card : ℝ) := by
    have hterm1 : ∀ i : Fin (Fintype.card V), lam i * (lam i - c) = lam i ^ 2 - c * lam i :=
      fun _ ↦ by ring
    have h1 :
        ∑ i ∈ s₁, lam i * (lam i - c) = (∑ i ∈ s₁, lam i ^ 2) - c * (∑ i ∈ s₁, lam i) := by
      simp only [hterm1, Finset.sum_sub_distrib]
      simp_rw [← Finset.mul_sum]
    have h2 :
        ∑ i : Fin (Fintype.card V), lam i * (lam i - c) =
          (selfLoopClosedWalkCount G S 2 : ℝ) - c * (S.card : ℝ) := by
      simp only [hterm1, Finset.sum_sub_distrib]
      simp_rw [← Finset.mul_sum]
      dsimp only [lam]
      rw [sum_selfLoopAdjEigenvalues_pow_eq_walkCount, sum_selfLoopAdjEigenvalues_eq_card G S]
    rw [sum_mul_abs_sub_eq lam c j hlo hhi lam, h1, h2]
    ring
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [h3, hpart2, hpart1, sum_filter_lt_eq_sum_fin hj (fun i ↦ lam i ^ 3),
    sum_filter_lt_eq_sum_fin hj (fun i ↦ lam i ^ 2), sum_filter_lt_eq_sum_fin hj lam]
  dsimp only [c]
  field_simp
  ring

/-- Canonical cutoff version of `selfLoopTwistedMoment_three`, setting
`j = #{i | σ / n ≤ λ_i(G_S)}`. -/
theorem selfLoopTwistedMoment_three_cutoff [Nonempty V] (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] :
    let j := #(Finset.univ.filter fun i : Fin (Fintype.card V) ↦
      (S.card : ℝ) / Fintype.card V ≤ selfLoopAdjEigenvalues G S i)
    have hj : j ≤ Fintype.card V := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
    selfLoopTwistedMoment G S 3 =
      2 * (∑ i : Fin j, selfLoopAdjEigenvalues G S (Fin.castLE hj i) ^ 3) -
        6 * (S.card : ℝ) / Fintype.card V *
          (∑ i : Fin j, selfLoopAdjEigenvalues G S (Fin.castLE hj i) ^ 2) +
        4 * (S.card : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2 *
          (∑ i : Fin j, selfLoopAdjEigenvalues G S (Fin.castLE hj i)) -
        (selfLoopClosedWalkCount G S 3 : ℝ) +
        3 * (S.card : ℝ) / Fintype.card V * (selfLoopClosedWalkCount G S 2 : ℝ) -
        2 * (S.card : ℝ) ^ 3 / (Fintype.card V : ℝ) ^ 2 +
        (S.card : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2 * selfLoopEnergy G S := by
  intro j hj
  set s := Finset.univ.filter fun i : Fin (Fintype.card V) ↦
    (S.card : ℝ) / Fintype.card V ≤ selfLoopAdjEigenvalues G S i
  have hanti : Antitone (selfLoopAdjEigenvalues G S) := selfLoopAdjEigenvalues_antitone G S
  refine selfLoopTwistedMoment_three G S hj (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · by_contra hnot
    have hlt : selfLoopAdjEigenvalues G S i < (S.card : ℝ) / Fintype.card V := lt_of_not_ge hnot
    have hsub : s ⊆ Finset.Iio i := fun k hk ↦ by
      rw [Finset.mem_Iio]
      have hk_ge : (S.card : ℝ) / Fintype.card V ≤ selfLoopAdjEigenvalues G S k :=
        (Finset.mem_filter.mp hk).2
      exact lt_of_not_ge fun hik ↦ not_lt_of_ge hk_ge ((hanti hik).trans_lt hlt)
    have hcard : j ≤ i.1 := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i)
    exact not_le_of_gt hi hcard
  · by_contra hnot
    have hgt : (S.card : ℝ) / Fintype.card V < selfLoopAdjEigenvalues G S i := lt_of_not_ge hnot
    have hsub : Finset.Iic i ⊆ s := fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      exact hgt.le.trans (hanti (Finset.mem_Iic.mp hk))⟩
    have hcard : i.1 + 1 ≤ j := (Fin.card_Iic i).symm.trans_le (Finset.card_le_card hsub)
    exact not_le_of_gt hcard hi

end LowOrderMoments

section M3Counterexample

private def c6BasisMat : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦
    match j with
    | 0 => (![1, 1, 1, 1, 1, 1] : Fin 6 → ℤ) i
    | 1 => (![1, 0, -1, -1, 0, 1] : Fin 6 → ℤ) i
    | 2 => (![1, 2, 1, -1, -2, -1] : Fin 6 → ℤ) i
    | 3 => (![1, 0, -1, 1, 0, -1] : Fin 6 → ℤ) i
    | 4 => (![-1, 2, -1, -1, 2, -1] : Fin 6 → ℤ) i
    | 5 => (![1, -1, 1, -1, 1, -1] : Fin 6 → ℤ) i

private def c6AdjMatInt : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦ if (cycleGraph 6).Adj i j then 1 else 0

private lemma c6BasisMat_transpose_mul_self :
    c6BasisMatᵀ * c6BasisMat = Matrix.diagonal ![6, 4, 12, 4, 12, 6] := by decide

private lemma c6AdjMatInt_mul_c6BasisMat :
    c6AdjMatInt * c6BasisMat = c6BasisMat * Matrix.diagonal ![2, 1, 1, -1, -1, -2] := by decide

private lemma adjEigenvalues_cycleGraph_six (j : Fin 6) :
    (cycleGraph 6).adjEigenvalues (j.cast (Fintype.card_fin 6).symm) =
      (![2, 1, 1, -1, -1, -2] : Fin 6 → ℝ) j := by
  let d : Fin 6 → ℝ := ![2, 1, 1, -1, -1, -2]
  set P : Matrix (Fin 6) (Fin 6) ℝ := c6BasisMat.map (Int.castRingHom ℝ)
  set Dinv : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.diagonal ![1 / 6, 1 / 4, 1 / 12, 1 / 4, 1 / 12, 1 / 6]
  set D : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal d
  set Q : Matrix (Fin 6) (Fin 6) ℝ := Dinv * Pᵀ
  have hA : (cycleGraph 6).adjMatrix ℝ = c6AdjMatInt.map (Int.castRingHom ℝ) := by
    ext a b
    simp [c6AdjMatInt, adjMatrix_apply]
  have hPtP : Pᵀ * P = Matrix.diagonal ![6, 4, 12, 4, 12, 6] := by
    ext a b
    have hij := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℤ ↦ ((M a b : ℤ) : ℝ))
      c6BasisMat_transpose_mul_self
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul,
      Matrix.diagonal_apply] at hij
    by_cases hab : a = b
    · subst hab
      fin_cases a <;> simpa [P, Matrix.mul_apply] using hij
    · simpa [P, Matrix.mul_apply, hab] using hij
  have hQP : Q * P = 1 := by
    rw [show Q = Dinv * Pᵀ from rfl, Matrix.mul_assoc, hPtP, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      fin_cases a <;> norm_num [Dinv]
    · simp [hab]
  have hAP : (cycleGraph 6).adjMatrix ℝ * P = P * D := by
    ext a b
    have hij := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℤ ↦ ((M a b : ℤ) : ℝ))
      c6AdjMatInt_mul_c6BasisMat
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Matrix.diagonal_apply] at hij
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    fin_cases b <;> simpa [P, D, d, c6AdjMatInt, adjMatrix_apply] using hij
  have hconj : (cycleGraph 6).adjMatrix ℝ = P * (D * Q) := by
    calc
      (cycleGraph 6).adjMatrix ℝ = (cycleGraph 6).adjMatrix ℝ * 1 := (Matrix.mul_one _).symm
      _ = (cycleGraph 6).adjMatrix ℝ * (P * Q) := by rw [mul_eq_one_comm.mp hQP]
      _ = ((cycleGraph 6).adjMatrix ℝ * P) * Q := (Matrix.mul_assoc _ _ _).symm
      _ = P * (D * Q) := by rw [hAP, Matrix.mul_assoc]
  have hchar :
      ((cycleGraph 6).adjMatrix ℝ).charpoly =
        ∏ k : Fin 6, (Polynomial.X - Polynomial.C (d k)) := by
    rw [hconj, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hQP, Matrix.mul_one,
      Matrix.charpoly_diagonal]
  have hanti : Antitone d := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num [d]
  have hroots :
      (((cycleGraph 6).adjMatrix ℝ).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
        List.ofFn d := by
    have hne : (∏ k : Fin 6, (Polynomial.X - Polynomial.C (d k))) ≠ 0 :=
      (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
    rw [hchar, Polynomial.roots_prod (fun k : Fin 6 ↦ Polynomial.X - Polynomial.C (d k))
      Finset.univ hne]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Fin.univ_val_map,
      Multiset.map_coe, List.map_ofFn, RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti.sortedGE_ofFn
  have hlist : List.ofFn (cycleGraph 6).adjEigenvalues = List.ofFn d := by
    rw [adjEigenvalues_def,
      ← (cycleGraph 6).isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀, hroots]
  have hget := congrArg (fun l : List ℝ ↦ l[j.val]?) hlist
  have hj_card : j.val < Fintype.card (Fin 6) := by simp
  simp only [List.getElem?_ofFn, j.isLt, hj_card, ↓reduceDIte, Option.some.injEq] at hget
  exact hget

private lemma sum_fin_card_six (f : Fin (Fintype.card (Fin 6)) → ℝ) :
    ∑ i, f i = ∑ j : Fin 6, f (j.cast (Fintype.card_fin 6).symm) :=
  Fintype.sum_equiv (finCongr (Fintype.card_fin 6)) f
    (fun j : Fin 6 ↦ f (j.cast (Fintype.card_fin 6).symm)) fun _ ↦ rfl

/-- **Counterexample to the unguarded third-twisted-moment prefix formula**: on the connected graph
`cycleGraph 6` with `S = ∅` and `j = 1`, `λ_0 = 2 ≥ 0 = σ / 6`, yet `M_3(C_6) = 20 ≠ 16` because
the omitted upper cutoff `λ_i ≤ σ / 6` for `1 ≤ i` fails (`λ_1 = λ_2 = 1 > 0`). -/
theorem exists_counterexample_M3eq_cycleGraph_six :
    ∃ (S : Finset (Fin 6)) (j : ℕ) (hj : j ≤ Fintype.card (Fin 6)),
      (cycleGraph 6).Connected ∧ Fintype.card (Fin 6) = 6 ∧
        (∀ i : Fin (Fintype.card (Fin 6)), i.1 < j →
          (S.card : ℝ) / Fintype.card (Fin 6) ≤ selfLoopAdjEigenvalues (cycleGraph 6) S i) ∧
        selfLoopTwistedMoment (cycleGraph 6) S 3 = 20 ∧
        2 * (∑ i : Fin j, selfLoopAdjEigenvalues (cycleGraph 6) S (Fin.castLE hj i) ^ 3) -
            6 * (S.card : ℝ) / Fintype.card (Fin 6) *
              (∑ i : Fin j, selfLoopAdjEigenvalues (cycleGraph 6) S (Fin.castLE hj i) ^ 2) +
            4 * (S.card : ℝ) ^ 2 / (Fintype.card (Fin 6) : ℝ) ^ 2 *
              (∑ i : Fin j, selfLoopAdjEigenvalues (cycleGraph 6) S (Fin.castLE hj i)) -
            (selfLoopClosedWalkCount (cycleGraph 6) S 3 : ℝ) +
            3 * (S.card : ℝ) / Fintype.card (Fin 6) *
              (selfLoopClosedWalkCount (cycleGraph 6) S 2 : ℝ) -
            2 * (S.card : ℝ) ^ 3 / (Fintype.card (Fin 6) : ℝ) ^ 2 +
            (S.card : ℝ) ^ 2 / (Fintype.card (Fin 6) : ℝ) ^ 2 *
              selfLoopEnergy (cycleGraph 6) S = 16 ∧
        selfLoopTwistedMoment (cycleGraph 6) S 3 ≠
          2 * (∑ i : Fin j, selfLoopAdjEigenvalues (cycleGraph 6) S (Fin.castLE hj i) ^ 3) -
            6 * (S.card : ℝ) / Fintype.card (Fin 6) *
              (∑ i : Fin j, selfLoopAdjEigenvalues (cycleGraph 6) S (Fin.castLE hj i) ^ 2) +
            4 * (S.card : ℝ) ^ 2 / (Fintype.card (Fin 6) : ℝ) ^ 2 *
              (∑ i : Fin j, selfLoopAdjEigenvalues (cycleGraph 6) S (Fin.castLE hj i)) -
            (selfLoopClosedWalkCount (cycleGraph 6) S 3 : ℝ) +
            3 * (S.card : ℝ) / Fintype.card (Fin 6) *
              (selfLoopClosedWalkCount (cycleGraph 6) S 2 : ℝ) -
            2 * (S.card : ℝ) ^ 3 / (Fintype.card (Fin 6) : ℝ) ^ 2 +
            (S.card : ℝ) ^ 2 / (Fintype.card (Fin 6) : ℝ) ^ 2 *
              selfLoopEnergy (cycleGraph 6) S := by
  have hw3 : (selfLoopClosedWalkCount (cycleGraph 6) ∅ 3 : ℝ) = 0 := by
    rw [← sum_selfLoopAdjEigenvalues_pow_eq_walkCount (cycleGraph 6) ∅ 3, sum_fin_card_six,
      Fin.sum_univ_six]
    simp only [selfLoopAdjEigenvalues_empty, adjEigenvalues_cycleGraph_six]
    norm_num
  have hM3 : selfLoopTwistedMoment (cycleGraph 6) ∅ 3 = 20 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, selfLoopTwistedMoment_natCast, sum_fin_card_six,
      Fin.sum_univ_six]
    simp only [selfLoopAdjEigenvalues_empty, adjEigenvalues_cycleGraph_six, Finset.card_empty,
      Nat.cast_zero, zero_div, sub_zero]
    norm_num
  have hcast0 :
      Fin.castLE (by decide : 1 ≤ Fintype.card (Fin 6)) 0 =
        ((0 : Fin 6).cast (Fintype.card_fin 6).symm) :=
    Fin.ext rfl
  have hRHS :
      2 * (∑ i : Fin 1,
          selfLoopAdjEigenvalues (cycleGraph 6) ∅ (Fin.castLE (by decide) i) ^ 3) -
          6 * ((∅ : Finset (Fin 6)).card : ℝ) / Fintype.card (Fin 6) *
            (∑ i : Fin 1,
              selfLoopAdjEigenvalues (cycleGraph 6) ∅ (Fin.castLE (by decide) i) ^ 2) +
          4 * ((∅ : Finset (Fin 6)).card : ℝ) ^ 2 / (Fintype.card (Fin 6) : ℝ) ^ 2 *
            (∑ i : Fin 1,
              selfLoopAdjEigenvalues (cycleGraph 6) ∅ (Fin.castLE (by decide) i)) -
          (selfLoopClosedWalkCount (cycleGraph 6) ∅ 3 : ℝ) +
          3 * ((∅ : Finset (Fin 6)).card : ℝ) / Fintype.card (Fin 6) *
            (selfLoopClosedWalkCount (cycleGraph 6) ∅ 2 : ℝ) -
          2 * ((∅ : Finset (Fin 6)).card : ℝ) ^ 3 / (Fintype.card (Fin 6) : ℝ) ^ 2 +
          ((∅ : Finset (Fin 6)).card : ℝ) ^ 2 / (Fintype.card (Fin 6) : ℝ) ^ 2 *
            selfLoopEnergy (cycleGraph 6) ∅ = 16 := by
    simp only [Finset.card_empty, Nat.cast_zero, sub_zero, hw3, Fin.sum_univ_one, hcast0,
      selfLoopAdjEigenvalues_empty, adjEigenvalues_cycleGraph_six]
    norm_num
  refine ⟨∅, 1, by decide, connected_cycleGraph_add_one, rfl, ?_, hM3, hRHS, ?_⟩
  · intro i hi
    have hi0 : i = ((0 : Fin 6).cast (Fintype.card_fin 6).symm) :=
      Fin.ext (by simp only [Fin.val_cast, Fin.val_zero]; omega)
    subst hi0
    simp only [selfLoopAdjEigenvalues_empty, adjEigenvalues_cycleGraph_six, Finset.card_empty,
      Nat.cast_zero, zero_div]
    norm_num
  · rw [hM3, hRHS]
    norm_num

end M3Counterexample

end Papers.arxiv_2509_17035
