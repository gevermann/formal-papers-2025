module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Linh Nguyen, Tuan K. Do,
   Tzu-Chieh Wei, Trung V. Phan, "Quantum Algorithm for Estimating Ollivier-Ricci Curvature",
   arXiv:2512.09822, https://arxiv.org/abs/2512.09822. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2512_09822.BlockEncoding
public import Papers.arxiv_2512_09822.ChebyshevLifting
public import Papers.arxiv_2512_09822.OptimalTransport
public import Papers.arxiv_2512_09822.QSVT

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geodesic Distance Block Encoding and Tree Quantum Algorithm

This module formalizes Lemma 3.1 (carrier & exact dilation), Repaired Lemma 3.3 (`lemma: key`),
and Section 3.1 / Theorem 2.1 Part 1 (tree quantum algorithm for Ollivier–Ricci curvature) of
`arXiv:2512.09822`, together with compiling counterexamples for the Eq. (3.1) singularity and
Eq. (3.10) normalization discrepancies.

## Main definitions

* `geodesicFourthPowerMatrix`, `geodesicDistMatrix`, `geodesicFourthPowerBlockEncoding`:
  geodesic distance operators (Eqs. (3.1), (3.3)) and unconditional exact diagonal dilation
  (Lemma 3.1 carrier witness).
* `offDiagProj`, `offDiagProjBlockEncoding`, `geodesicDistBlockEncoding`: off-diagonal projector
  and repaired Lemma 3.3 (`lemma: key`) circuit for `(2 α^(1/4))⁻¹ • geodesicDistMatrix W`.
* `rawTreeState`, `treeNeighborState`: Section 3.1 literal Eq. (3.10) state vs. sharp unit
  neighbor superposition state.

## Main results

* `isExactBlockEncoding_geodesicFourthPower`: unconditional exact dilation of Eq. (3.1).
* `geodesicFourthPowerMatrix_singular`: counterexample proving Eq. (3.1) is singular on every
  nonempty graph (refuting `I / κ_M ≤ M` in Lemma 3.2 applied literally to Lemma 3.1).
* `isApproxBlockEncoding_geodesicDist`: **Repaired Lemma 3.3** (`lemma: key`, `main.tex:254-265`).
* `rawTreeState_norm_sq_ne_one`: counterexample proving Eq. (3.10) has squared norm `p / (p + 1)`.
* `tree_quantum_wasserstein_estimate`, `tree_quantum_orc_estimate`, and
  `tree_quantum_wasserstein_end_to_end`: **Section 3.1 & Theorem 2.1 (Tree case)**.
-/

public section

namespace Papers.arxiv_2512_09822

open scoped Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder
open SimpleGraph Cslib.Quantum

/-! ### Part 1: Geodesic Distance Operators, Lemma 3.1, and Repaired Lemma 3.3 -/

/-- Fourth-power geodesic distance operator of Eq. (3.1) (`main.tex:237`):
`α⁻¹ ∑_{u, v} d_G(u, v)^4 |u⟩⟨u| ⊗ |v⟩⟨v|`. -/
@[expose] noncomputable def geodesicFourthPowerMatrix {V : Type*} [DecidableEq V]
    (W : WeightedGraph V) (α : ℝ) : Matrix (V × V) (V × V) ℂ :=
  Matrix.diagonal fun p ↦ ((vertexDist W.graph W.weight p.1 p.2 ^ 4 / α : ℝ) : ℂ)

/-- Geodesic distance operator of Eq. (3.3) (`main.tex:258`):
`∑_{u, v} d_G(u, v) |u⟩⟨u| ⊗ |v⟩⟨v|`. -/
noncomputable def geodesicDistMatrix {V : Type*} [DecidableEq V]
    (W : WeightedGraph V) : Matrix (V × V) (V × V) ℂ :=
  Matrix.diagonal fun p ↦ (vertexDist W.graph W.weight p.1 p.2 : ℂ)

theorem geodesicDistMatrix_apply_diag {V : Type*} [DecidableEq V]
    (W : WeightedGraph V) (p : V × V) :
    geodesicDistMatrix W p p = (vertexDist W.graph W.weight p.1 p.2 : ℂ) := by
  simp [geodesicDistMatrix]

/-- Unconditional exact diagonal unitary block encoding of `geodesicFourthPowerMatrix W α`
(Lemma 3.1 carrier witness). -/
noncomputable def geodesicFourthPowerBlockEncoding {V : Type*} [DecidableEq V]
    (W : WeightedGraph V) (α : ℝ) : Matrix (Fin 2 × (V × V)) (Fin 2 × (V × V)) ℂ :=
  diagBlockEncoding fun p : V × V ↦ vertexDist W.graph W.weight p.1 p.2 ^ 4 / α

theorem isExactBlockEncoding_geodesicFourthPower {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraph V) {α : ℝ} (hα : 0 < α)
    (hbound : ∀ u v : V, vertexDist W.graph W.weight u v ^ 4 ≤ α) :
    IsExactBlockEncoding (0 : Fin 2) (geodesicFourthPowerBlockEncoding W α)
      (geodesicFourthPowerMatrix W α) := by
  refine isExactBlockEncoding_diagBlockEncoding _ fun ⟨u, v⟩ ↦ ?_
  have hdnn : 0 ≤ vertexDist W.graph W.weight u v ^ 4 / α := by positivity
  rw [abs_of_nonneg hdnn, div_le_one hα]
  exact hbound u v

/-- **Counterexample #1 (Singularity of Eq. (3.1), `main.tex:237, 250-254`)**:
For every nonempty weighted graph `W`, every `α : ℝ`, and every vertex `v`, the diagonal basis
state `|v, v⟩` lies in the kernel of `geodesicFourthPowerMatrix W α`. Consequently, the strict
positivity hypothesis `I / κ_M ≤ M` of Lemma 3.2 fails for EVERY `κ_M > 0`. -/
theorem geodesicFourthPowerMatrix_singular {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraph V) (α : ℝ) (v : V) :
    matCLM (geodesicFourthPowerMatrix W α) (ket (v, v)) = 0 ∧
      ∀ κ_M : ℝ, 0 < κ_M →
        ¬((1 : ℝ) / κ_M ≤ Complex.re
          (inner ℂ (ket (v, v)) (matCLM (geodesicFourthPowerMatrix W α) (ket (v, v))))) := by
  have hzero : matCLM (geodesicFourthPowerMatrix W α) (ket (v, v)) = 0 := by
    ext ⟨a, b⟩
    simp only [Matrix.ofLp_toEuclideanCLM, geodesicFourthPowerMatrix, Matrix.mulVec_diagonal,
      ket_apply, PiLp.zero_apply]
    by_cases h : (a, b) = (v, v)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp [vertexDist_self (fun _ _ h ↦ W.weight_nonneg h) b]
    · simp [h]
  refine ⟨hzero, fun κ_M hκ hle ↦ ?_⟩
  rw [hzero, inner_zero_right, Complex.zero_re] at hle
  linarith [div_pos one_pos hκ]

/-- Off-diagonal projector `P_≠ = ∑_{u ≠ v} |u⟩⟨u| ⊗ |v⟩⟨v|` annihilating the singular diagonal
subspace `{(v, v)}`. -/
def offDiagProj (V : Type*) [DecidableEq V] : Matrix (V × V) (V × V) ℂ :=
  Matrix.diagonal fun p : V × V ↦ if p.1 ≠ p.2 then 1 else 0

/-- Exact unitary block encoding of `offDiagProj V` on `Fin 2 × (V × V)`. -/
noncomputable def offDiagProjBlockEncoding (V : Type*) [DecidableEq V] :
    Matrix (Fin 2 × (V × V)) (Fin 2 × (V × V)) ℂ :=
  diagBlockEncoding fun p : V × V ↦ if p.1 ≠ p.2 then 1 else 0

theorem isExactBlockEncoding_offDiagProj {V : Type*} [Fintype V] [DecidableEq V] :
    IsExactBlockEncoding (0 : Fin 2) (offDiagProjBlockEncoding V) (offDiagProj V) := by
  have h := isExactBlockEncoding_diagBlockEncoding
    (fun p : V × V ↦ if p.1 ≠ p.2 then (1 : ℝ) else 0)
    (fun p ↦ by by_cases hp : p.1 ≠ p.2 <;> simp [hp])
  have hdiag : (Matrix.diagonal fun p : V × V ↦
      ((if p.1 ≠ p.2 then (1 : ℝ) else 0 : ℝ) : ℂ)) = offDiagProj V := by
    ext p q
    by_cases hpq : p = q
    · subst hpq
      by_cases hne : p.1 ≠ p.2
      · simp [offDiagProj, hne]
      · have heq : p.1 = p.2 := not_ne_iff.mp hne
        simp [offDiagProj, heq]
    · simp [offDiagProj, hpq]
  rwa [hdiag] at h

/-- **Repaired Lemma 3.3 circuit (`lemma: key`, `main.tex:254-265`)**: composes `offDiagProj`
with `posPowerBlockEncoding` (`c = 1 / 4`) on any block encoding `U₄` of Eq. (3.1), using
`2 * posPowerM κ₄ ε = O(κ₄ log(1/ε))` calls to `U₄` / `U₄ᴴ`. -/
noncomputable def geodesicDistBlockEncoding {α V : Type*} [Fintype α] [Fintype V]
    [DecidableEq α] [DecidableEq V] (a₀ : α) (κ₄ ε : ℝ)
    (U₄ : Matrix (α × (V × V)) (α × (V × V)) ℂ) :
    Matrix ((Fin 2 × (Fin 2 × (Fin (2 * posPowerM κ₄ ε + 1) × (Fin 2 × α)))) × (V × V))
           ((Fin 2 × (Fin 2 × (Fin (2 * posPowerM κ₄ ε + 1) × (Fin 2 × α)))) × (V × V)) ℂ :=
  prodBlockEncoding (offDiagProjBlockEncoding V)
    (posPowerBlockEncoding a₀ (1 / 4 : ℝ) (posPowerD κ₄ ε) (posPowerM κ₄ ε) U₄)

/-- **Repaired Lemma 3.3 (`lemma: key`, `main.tex:254-265`)**: Given ANY `ε₀`-approximate unitary
block encoding `U₄` of `geodesicFourthPowerMatrix W α` with true off-diagonal condition number
`κ₄ ≥ 1` (`∀ u ≠ v, κ₄⁻¹ ≤ d_G(u,v)^4 / α ≤ 1`), `geodesicDistBlockEncoding` is an
`ε`-approximate unitary block encoding of `((2 * α^(1/4))⁻¹) • geodesicDistMatrix W` using
`2 * posPowerM κ₄ ε = O(κ₄ log(1/ε))` calls to `U₄` / `U₄ᴴ`, whenever
`6 * posPowerM κ₄ ε * √ε₀ ≤ ε / 2`. -/
theorem isApproxBlockEncoding_geodesicDist {α V : Type*} [Fintype α] [Fintype V]
    [DecidableEq α] [DecidableEq V] (W : WeightedGraph V)
    {a₀ : α} {α_s κ₄ ε ε₀ : ℝ}
    (hα : 0 < α_s) (hκ₄ : 1 ≤ κ₄) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hbound_hi : ∀ u v : V, vertexDist W.graph W.weight u v ^ 4 ≤ α_s)
    (hbound_lo : ∀ u v : V, u ≠ v → κ₄⁻¹ ≤ vertexDist W.graph W.weight u v ^ 4 / α_s)
    {U₄ : Matrix (α × (V × V)) (α × (V × V)) ℂ}
    (hU₄ : IsApproxBlockEncoding a₀ ε₀ U₄ (geodesicFourthPowerMatrix W α_s))
    (hε₀ : 6 * (posPowerM κ₄ ε : ℝ) * Real.sqrt ε₀ ≤ ε / 2) :
    IsApproxBlockEncoding
      ((0 : Fin 2), ((0 : Fin 2), ((0 : Fin (2 * posPowerM κ₄ ε + 1)), ((0 : Fin 2), a₀)))) ε
      (geodesicDistBlockEncoding a₀ κ₄ ε U₄)
      ((((2 * α_s ^ (1 / 4 : ℝ))⁻¹ : ℝ) : ℂ) • geodesicDistMatrix W) where
  unitary :=
    prodBlockEncoding_mem_unitaryGroup isExactBlockEncoding_offDiagProj.unitary
      (posPowerBlockEncoding_mem_unitaryGroup a₀ (by norm_num) (by norm_num)
        (one_le_posPowerD κ₄ ε) _ hU₄.unitary)
  error_nonneg := hε0.le
  norm_sub_le := by
    have hblk : topLeftBlock
        ((0 : Fin 2), ((0 : Fin 2), ((0 : Fin (2 * posPowerM κ₄ ε + 1)), ((0 : Fin 2), a₀))))
        (geodesicDistBlockEncoding a₀ κ₄ ε U₄) =
        offDiagProj V *
          topLeftBlock ((0 : Fin 2), ((0 : Fin (2 * posPowerM κ₄ ε + 1)), ((0 : Fin 2), a₀)))
            (posPowerBlockEncoding a₀ (1 / 4 : ℝ) (posPowerD κ₄ ε) (posPowerM κ₄ ε) U₄) := by
      rw [geodesicDistBlockEncoding, topLeftBlock_prodBlockEncoding,
        isExactBlockEncoding_offDiagProj.block_eq]
    rw [hblk]
    have htarget : ((((2 * α_s ^ (1 / 4 : ℝ))⁻¹ : ℝ) : ℂ) • geodesicDistMatrix W) =
        (2⁻¹ : ℂ) • Matrix.diagonal (fun p : V × V ↦
          if p.1 ≠ p.2 then
            (((vertexDist W.graph W.weight p.1 p.2 ^ 4 / α_s) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
          else 0) := by
      ext p q
      by_cases hpq : p = q
      · subst hpq
        simp only [Matrix.smul_apply, geodesicDistMatrix, Matrix.diagonal_apply_eq, smul_eq_mul]
        by_cases hne : p.1 ≠ p.2
        · simp only [one_div, mul_inv_rev, Complex.ofReal_mul, Complex.ofReal_inv,
            Complex.ofReal_ofNat, ne_eq, hne, not_false_eq_true, ↓reduceIte]
          have hdnn : 0 ≤ vertexDist W.graph W.weight p.1 p.2 :=
            vertexDist_nonneg (fun _ _ h ↦ W.weight_nonneg h) p.1 p.2
          have hrpow : (vertexDist W.graph W.weight p.1 p.2 ^ 4 / α_s) ^ (4⁻¹ : ℝ) =
              vertexDist W.graph W.weight p.1 p.2 / α_s ^ (4⁻¹ : ℝ) := by
            rw [Real.div_rpow (pow_nonneg hdnn 4) hα.le, ← Real.rpow_natCast _ 4,
              ← Real.rpow_mul hdnn]
            norm_num
          rw [hrpow, Complex.ofReal_div]
          ring
        · have heq : p.1 = p.2 := not_ne_iff.mp hne
          simp [heq, vertexDist_self (fun _ _ h ↦ W.weight_nonneg h) p.2]
      · simp [geodesicDistMatrix, hpq]
    rw [htarget]
    exact l2_opNorm_diagProj_mul_posPower hκ₄ (by norm_num) (by norm_num) hε0 hε1
      (fun p : V × V ↦ vertexDist W.graph W.weight p.1 p.2 ^ 4 / α_s)
      (fun p ↦ div_nonneg (pow_nonneg (vertexDist_nonneg (fun _ _ h ↦ W.weight_nonneg h) _ _) 4)
        hα.le)
      (fun p ↦ (div_le_one hα).mpr (hbound_hi p.1 p.2))
      (fun p : V × V ↦ p.1 ≠ p.2)
      (fun p hne ↦ hbound_lo p.1 p.2 hne)
      hU₄ hε₀

/-! ### Part 2: Section 3.1 (Tree Quantum Algorithm) & Theorem 2.1 Part 1 -/

/-- Literal unnormalized state of Eq. (3.10) (`main.tex:297`):
`|φ_raw⟩ = (1 / √(p + 1)) |x⟩ ⊗ ∑_{u ∈ N_x \ {y}} |u⟩`. -/
noncomputable def rawTreeState {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : EuclideanSpace ℂ (V × V) :=
  WithLp.toLp 2 fun q : V × V ↦
    if q.1 = x ∧ G.Adj x q.2 ∧ q.2 ≠ y then
      (((Real.sqrt ((Fintype.card (exclNeighbors G x y) : ℝ) + 1))⁻¹ : ℝ) : ℂ)
    else 0

/-- **Counterexample #3 (Eq. (3.10) Normalization, `main.tex:297`)**:
Whenever `p = |N_x \ {y}| ≥ 1`, the literal state `rawTreeState` has squared norm `p / (p + 1) ≠ 1`
and hence cannot be prepared by a unitary quantum circuit. -/
theorem rawTreeState_norm_sq_ne_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    [Nonempty (exclNeighbors G x y)] :
    ‖rawTreeState G x y‖ ^ 2 =
      (Fintype.card (exclNeighbors G x y) : ℝ) /
        ((Fintype.card (exclNeighbors G x y) : ℝ) + 1) ∧
    ‖rawTreeState G x y‖ ^ 2 ≠ 1 := by
  set p := Fintype.card (exclNeighbors G x y)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm_sq : ‖rawTreeState G x y‖ ^ 2 = (p : ℝ) / ((p : ℝ) + 1) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · have hcard : (Finset.univ.filter fun u : V ↦ G.Adj x u ∧ u ≠ y).card = p :=
        card_filter_exclNeighbors G x y
      have hterm : ∑ u : V, ‖(rawTreeState G x y).ofLp (x, u)‖ ^ 2 =
          ∑ _u ∈ Finset.univ.filter (fun u : V ↦ G.Adj x u ∧ u ≠ y),
            ((Real.sqrt ((p : ℝ) + 1))⁻¹) ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun u : V ↦ G.Adj x u ∧ u ≠ y)]
        have h0 : ∑ u ∈ Finset.univ.filter (fun u : V ↦ ¬(G.Adj x u ∧ u ≠ y)),
            ‖(rawTreeState G x y).ofLp (x, u)‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun u hu ↦ by
            simp [rawTreeState, (Finset.mem_filter.mp hu).2]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hmem := (Finset.mem_filter.mp hu).2
        have hval : (rawTreeState G x y).ofLp (x, u) =
            (((Real.sqrt ((p : ℝ) + 1))⁻¹ : ℝ) : ℂ) := by
          simp [rawTreeState, hmem.1, hmem.2, p]
        rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hterm, Finset.sum_const, hcard, nsmul_eq_mul, inv_pow,
        Real.sq_sqrt (by linarith), div_eq_mul_inv]
    · intro a _ ha
      exact Finset.sum_eq_zero fun u _ ↦ by simp [rawTreeState, ha]
    · intro h; exact absurd (Finset.mem_univ x) h
  refine ⟨hnorm_sq, ?_⟩
  rw [hnorm_sq, ne_eq, div_eq_one_iff_eq (by linarith)]
  linarith

/-- Sharp unit-normalized neighbor superposition state
`|φ_x⟩ = (1 / √p) |x⟩ ⊗ ∑_{u ∈ N_x \ {y}} |u⟩` repairing Eq. (3.10) (`main.tex:297`). -/
noncomputable def treeNeighborState {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : EuclideanSpace ℂ (V × V) :=
  WithLp.toLp 2 fun q : V × V ↦
    if q.1 = x ∧ G.Adj x q.2 ∧ q.2 ≠ y then
      (((Real.sqrt (Fintype.card (exclNeighbors G x y) : ℝ))⁻¹ : ℝ) : ℂ)
    else 0

theorem norm_treeNeighborState_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    [Nonempty (exclNeighbors G x y)] :
    ‖treeNeighborState G x y‖ = 1 := by
  set p := Fintype.card (exclNeighbors G x y)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖treeNeighborState G x y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · have hcard : (Finset.univ.filter fun u : V ↦ G.Adj x u ∧ u ≠ y).card = p :=
        card_filter_exclNeighbors G x y
      have hterm : ∑ u : V, ‖(treeNeighborState G x y).ofLp (x, u)‖ ^ 2 =
          ∑ _u ∈ Finset.univ.filter (fun u : V ↦ G.Adj x u ∧ u ≠ y),
            ((Real.sqrt (p : ℝ))⁻¹) ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun u : V ↦ G.Adj x u ∧ u ≠ y)]
        have h0 : ∑ u ∈ Finset.univ.filter (fun u : V ↦ ¬(G.Adj x u ∧ u ≠ y)),
            ‖(treeNeighborState G x y).ofLp (x, u)‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun u hu ↦ by
            simp [treeNeighborState, (Finset.mem_filter.mp hu).2]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hmem := (Finset.mem_filter.mp hu).2
        have hval : (treeNeighborState G x y).ofLp (x, u) =
            (((Real.sqrt (p : ℝ))⁻¹ : ℝ) : ℂ) := by
          simp [treeNeighborState, hmem.1, hmem.2, p]
        rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hterm, Finset.sum_const, hcard, nsmul_eq_mul, inv_pow,
        Real.sq_sqrt hp_pos.le, mul_inv_cancel₀ hp_pos.ne']
    · intro a _ ha
      exact Finset.sum_eq_zero fun u _ ↦ by simp [treeNeighborState, ha]
    · intro h; exact absurd (Finset.mem_univ x) h
  nlinarith [norm_nonneg (treeNeighborState G x y)]

/-- Exact overlap identity for `treeNeighborState` (`main.tex:316`, repaired normalization):
`Re ⟨φ_x | β⁻¹ D | φ_x⟩ = (β p)⁻¹ ∑_{u ∈ N_x \ {y}} d_G(u, x)`. -/
theorem treeNeighborOverlap_eq {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraph V) [DecidableRel W.graph.Adj] (x y : V)
    [Nonempty (exclNeighbors W.graph x y)] (β : ℝ) :
    Complex.re (inner ℂ (treeNeighborState W.graph x y)
        (matCLM (((β⁻¹ : ℝ) : ℂ) • geodesicDistMatrix W) (treeNeighborState W.graph x y))) =
      β⁻¹ * ((Fintype.card (exclNeighbors W.graph x y) : ℝ)⁻¹ *
        ∑ u : exclNeighbors W.graph x y, vertexDist W.graph W.weight u.1 x) := by
  set p := Fintype.card (exclNeighbors W.graph x y)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinner : inner ℂ (treeNeighborState W.graph x y)
      (matCLM (((β⁻¹ : ℝ) : ℂ) • geodesicDistMatrix W) (treeNeighborState W.graph x y)) =
      ∑ u ∈ Finset.univ.filter (fun u : V ↦ W.graph.Adj x u ∧ u ≠ y),
        ((β⁻¹ * (p : ℝ)⁻¹ * vertexDist W.graph W.weight x u : ℝ) : ℂ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM,
      Matrix.smul_mulVec, geodesicDistMatrix, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun u : V ↦ W.graph.Adj x u ∧ u ≠ y)]
      have h0 : ∑ u ∈ Finset.univ.filter (fun u : V ↦ ¬(W.graph.Adj x u ∧ u ≠ y)),
          (((β⁻¹ : ℝ) : ℂ) * ((vertexDist W.graph W.weight x u : ℂ) *
            (treeNeighborState W.graph x y).ofLp (x, u))) *
          starRingEnd ℂ ((treeNeighborState W.graph x y).ofLp (x, u)) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          simp [treeNeighborState, (Finset.mem_filter.mp hu).2]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hmem := (Finset.mem_filter.mp hu).2
      have hval : (treeNeighborState W.graph x y).ofLp (x, u) =
          (((Real.sqrt (p : ℝ))⁻¹ : ℝ) : ℂ) := by
        simp [treeNeighborState, hmem.1, hmem.2, p]
      rw [hval, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul]
      congr 1
      have hsq : (Real.sqrt (p : ℝ))⁻¹ * (Real.sqrt (p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hp_pos.le]
      calc β⁻¹ * (vertexDist W.graph W.weight x u * (Real.sqrt (p : ℝ))⁻¹) *
              (Real.sqrt (p : ℝ))⁻¹
          = β⁻¹ * ((Real.sqrt (p : ℝ))⁻¹ * (Real.sqrt (p : ℝ))⁻¹) *
              vertexDist W.graph W.weight x u := by ring
        _ = β⁻¹ * (p : ℝ)⁻¹ * vertexDist W.graph W.weight x u := by rw [hsq]
    · intro a _ ha
      exact Finset.sum_eq_zero fun u _ ↦ by simp [treeNeighborState, ha]
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [hinner, Complex.re_sum]
  simp only [Complex.ofReal_re]
  have hsub : ∑ u ∈ Finset.univ.filter (fun u : V ↦ W.graph.Adj x u ∧ u ≠ y),
      β⁻¹ * (p : ℝ)⁻¹ * vertexDist W.graph W.weight x u =
      ∑ u : exclNeighbors W.graph x y,
        β⁻¹ * (p : ℝ)⁻¹ * vertexDist W.graph W.weight u.1 x := by
    rw [Finset.sum_subtype (Finset.univ.filter fun u : V ↦ W.graph.Adj x u ∧ u ≠ y)
      (p := fun u ↦ W.graph.Adj x u ∧ u ≠ y) (fun u ↦ by simp)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [vertexDist_comm x u.1]
  rw [hsub, ← Finset.mul_sum]
  ring

/-- Exact overlap identity for a single vertex pair `|x, y⟩` (`main.tex:325`):
`Re ⟨x, y | β⁻¹ D | x, y⟩ = β⁻¹ d_G(x, y)`. -/
theorem edgePairOverlap_eq {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraph V) (x y : V) (β : ℝ) :
    Complex.re (inner ℂ (ket (x, y))
        (matCLM (((β⁻¹ : ℝ) : ℂ) • geodesicDistMatrix W) (ket (x, y)))) =
      β⁻¹ * vertexDist W.graph W.weight x y := by
  have hinner : inner ℂ (ket (x, y))
      (matCLM (((β⁻¹ : ℝ) : ℂ) • geodesicDistMatrix W) (ket (x, y))) =
      ((β⁻¹ * vertexDist W.graph W.weight x y : ℝ) : ℂ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM,
      Matrix.smul_mulVec, geodesicDistMatrix, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
      ket_apply]
    rw [Finset.sum_eq_single (x, y)]
    · simp
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (Finset.mem_univ (x, y)) h
  rw [hinner, Complex.ofReal_re]

/-- **Section 3.1 Tree Quantum Wasserstein Estimator (`main.tex:270-356`)**:
Given an `ε_d`-approximate block encoding `U_d` of `β⁻¹ D` and overlap estimates `r_x, r_y, r_xy`
approximating the Hadamard-test expectations of `U_d` on `|a₀⟩|φ_x⟩`, `|a₀⟩|φ_y⟩`, and
`|a₀⟩|x, y⟩` to additive error `δ`, `W_hat = β (r_x + r_y + r_xy)` estimates
`edgeEarthMoverDist W x y` to additive error `3 β (ε_d + δ)`. -/
theorem tree_quantum_wasserstein_estimate {α V : Type*} [Fintype α] [Fintype V]
    [DecidableEq α] [DecidableEq V] (W : WeightedGraph V) [DecidableRel W.graph.Adj]
    (hT : W.graph.IsTree) {x y : V} (hxy : W.graph.Adj x y)
    [Nonempty (exclNeighbors W.graph x y)] [Nonempty (exclNeighbors W.graph y x)]
    {a₀ : α} {β ε_d δ r_x r_y r_xy : ℝ} (hβ : 0 < β)
    {U_d : Matrix (α × (V × V)) (α × (V × V)) ℂ}
    (hUd : IsApproxBlockEncoding a₀ ε_d U_d (((β⁻¹ : ℝ) : ℂ) • geodesicDistMatrix W))
    (hr_x : |r_x - Complex.re (inner ℂ (tensorState (ket a₀) (treeNeighborState W.graph x y))
        (matCLM U_d (tensorState (ket a₀) (treeNeighborState W.graph x y))))| ≤ δ)
    (hr_y : |r_y - Complex.re (inner ℂ (tensorState (ket a₀) (treeNeighborState W.graph y x))
        (matCLM U_d (tensorState (ket a₀) (treeNeighborState W.graph y x))))| ≤ δ)
    (hr_xy : |r_xy - Complex.re (inner ℂ (tensorState (ket a₀) (ket (x, y)))
        (matCLM U_d (tensorState (ket a₀) (ket (x, y)))))| ≤ δ) :
    |β * (r_x + r_y + r_xy) - edgeEarthMoverDist W x y| ≤ 3 * β * (ε_d + δ) := by
  have h1 := approxBlockEncoding_overlap_error hUd
    (treeNeighborState W.graph x y) (treeNeighborState W.graph x y)
  rw [norm_treeNeighborState_eq_one, mul_one, mul_one] at h1
  have h2 := approxBlockEncoding_overlap_error hUd
    (treeNeighborState W.graph y x) (treeNeighborState W.graph y x)
  rw [norm_treeNeighborState_eq_one, mul_one, mul_one] at h2
  have h3 := approxBlockEncoding_overlap_error hUd (ket (x, y)) (ket (x, y))
  rw [norm_ket, mul_one, mul_one] at h3
  have hre1 : |Complex.re (inner ℂ (tensorState (ket a₀) (treeNeighborState W.graph x y))
      (matCLM U_d (tensorState (ket a₀) (treeNeighborState W.graph x y)))) -
      Complex.re (inner ℂ (treeNeighborState W.graph x y)
        (matCLM (((β⁻¹ : ℝ) : ℂ) • geodesicDistMatrix W)
          (treeNeighborState W.graph x y)))| ≤ ε_d := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h1
  have hre2 : |Complex.re (inner ℂ (tensorState (ket a₀) (treeNeighborState W.graph y x))
      (matCLM U_d (tensorState (ket a₀) (treeNeighborState W.graph y x)))) -
      Complex.re (inner ℂ (treeNeighborState W.graph y x)
        (matCLM (((β⁻¹ : ℝ) : ℂ) • geodesicDistMatrix W)
          (treeNeighborState W.graph y x)))| ≤ ε_d := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h2
  have hre3 : |Complex.re (inner ℂ (tensorState (ket a₀) (ket (x, y)))
      (matCLM U_d (tensorState (ket a₀) (ket (x, y))))) -
      Complex.re (inner ℂ (ket (x, y))
        (matCLM (((β⁻¹ : ℝ) : ℂ) • geodesicDistMatrix W) (ket (x, y))))| ≤ ε_d := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h3
  set sx := β⁻¹ * ((Fintype.card (exclNeighbors W.graph x y) : ℝ)⁻¹ *
      ∑ u : exclNeighbors W.graph x y, vertexDist W.graph W.weight u.1 x)
  set sy := β⁻¹ * ((Fintype.card (exclNeighbors W.graph y x) : ℝ)⁻¹ *
      ∑ v : exclNeighbors W.graph y x, vertexDist W.graph W.weight y v.1)
  set sxy := β⁻¹ * vertexDist W.graph W.weight x y
  have htot_x : |r_x - sx| ≤ ε_d + δ := by
    rw [show sx = Complex.re (inner ℂ (treeNeighborState W.graph x y)
        (matCLM (((β⁻¹ : ℝ) : ℂ) • geodesicDistMatrix W) (treeNeighborState W.graph x y)))
      from (treeNeighborOverlap_eq W x y β).symm]
    calc |r_x - _| = |(r_x - _) + (_ - _)| := by ring_nf
      _ ≤ |r_x - _| + |_ - _| := abs_add_le _ _
      _ ≤ δ + ε_d := add_le_add hr_x hre1
      _ = ε_d + δ := add_comm _ _
  have htot_y : |r_y - sy| ≤ ε_d + δ := by
    have hcomm : ∑ v : exclNeighbors W.graph y x, vertexDist W.graph W.weight y v.1 =
        ∑ v : exclNeighbors W.graph y x, vertexDist W.graph W.weight v.1 y :=
      Finset.sum_congr rfl fun v _ ↦ vertexDist_comm y v.1
    rw [show sy = Complex.re (inner ℂ (treeNeighborState W.graph y x)
        (matCLM (((β⁻¹ : ℝ) : ℂ) • geodesicDistMatrix W) (treeNeighborState W.graph y x)))
      by simp only [sy, hcomm]; exact (treeNeighborOverlap_eq W y x β).symm]
    calc |r_y - _| = |(r_y - _) + (_ - _)| := by ring_nf
      _ ≤ |r_y - _| + |_ - _| := abs_add_le _ _
      _ ≤ δ + ε_d := add_le_add hr_y hre2
      _ = ε_d + δ := add_comm _ _
  have htot_xy : |r_xy - sxy| ≤ ε_d + δ := by
    rw [show sxy = Complex.re (inner ℂ (ket (x, y))
        (matCLM (((β⁻¹ : ℝ) : ℂ) • geodesicDistMatrix W) (ket (x, y))))
      from (edgePairOverlap_eq W x y β).symm]
    calc |r_xy - _| = |(r_xy - _) + (_ - _)| := by ring_nf
      _ ≤ |r_xy - _| + |_ - _| := abs_add_le _ _
      _ ≤ δ + ε_d := add_le_add hr_xy hre3
      _ = ε_d + δ := add_comm _ _
  rw [edgeEarthMoverDist_isTree W hT hxy]
  have hfact : β * (r_x + r_y + r_xy) -
      ((Fintype.card (exclNeighbors W.graph x y) : ℝ)⁻¹ *
          ∑ u : exclNeighbors W.graph x y, vertexDist W.graph W.weight u.1 x +
        vertexDist W.graph W.weight x y +
        (Fintype.card (exclNeighbors W.graph y x) : ℝ)⁻¹ *
          ∑ v : exclNeighbors W.graph y x, vertexDist W.graph W.weight y v.1) =
      β * ((r_x - sx) + (r_y - sy) + (r_xy - sxy)) := by
    simp only [sx, sy, sxy]; field_simp [hβ.ne']; ring
  rw [hfact, abs_mul, abs_of_pos hβ]
  have htri : |(r_x - sx) + (r_y - sy) + (r_xy - sxy)| ≤ 3 * (ε_d + δ) := by
    have h12 : |(r_x - sx) + (r_y - sy)| ≤ |r_x - sx| + |r_y - sy| := abs_add_le _ _
    have h123 : |((r_x - sx) + (r_y - sy)) + (r_xy - sxy)| ≤
        |(r_x - sx) + (r_y - sy)| + |r_xy - sxy| := abs_add_le _ _
    linarith
  nlinarith

/-- **Section 3.1 Tree Quantum Ollivier–Ricci Curvature Estimate (`main.tex:325`)**:
From estimates `W_hat = β (r_x + r_y + r_xy)` of `W₁(x, y)` and `d_hat = β r_xy` of `d_G(x, y)`,
the scale-invariant ratio `1 - (r_x + r_y + r_xy) / r_xy` estimates `ollivierRicci W x y` to
explicit additive accuracy `2 β (W₁(x, y) + 3 d_G(x, y)) (ε_d + δ) / d_G(x, y)^2`. -/
theorem tree_quantum_orc_estimate {α V : Type*} [Fintype α] [Fintype V]
    [DecidableEq α] [DecidableEq V] (W : WeightedGraph V) [DecidableRel W.graph.Adj]
    (hT : W.graph.IsTree) {x y : V} (hxy : W.graph.Adj x y)
    [Nonempty (exclNeighbors W.graph x y)] [Nonempty (exclNeighbors W.graph y x)]
    {a₀ : α} {β ε_d δ r_x r_y r_xy : ℝ} (hβ : 0 < β)
    {U_d : Matrix (α × (V × V)) (α × (V × V)) ℂ}
    (hUd : IsApproxBlockEncoding a₀ ε_d U_d (((β⁻¹ : ℝ) : ℂ) • geodesicDistMatrix W))
    (hr_x : |r_x - Complex.re (inner ℂ (tensorState (ket a₀) (treeNeighborState W.graph x y))
        (matCLM U_d (tensorState (ket a₀) (treeNeighborState W.graph x y))))| ≤ δ)
    (hr_y : |r_y - Complex.re (inner ℂ (tensorState (ket a₀) (treeNeighborState W.graph y x))
        (matCLM U_d (tensorState (ket a₀) (treeNeighborState W.graph y x))))| ≤ δ)
    (hr_xy : |r_xy - Complex.re (inner ℂ (tensorState (ket a₀) (ket (x, y)))
        (matCLM U_d (tensorState (ket a₀) (ket (x, y)))))| ≤ δ)
    (hsmall : β * (ε_d + δ) ≤ vertexDist W.graph W.weight x y / 2) :
    |(1 - (r_x + r_y + r_xy) / r_xy) - ollivierRicci W x y| ≤
      2 * β * (edgeEarthMoverDist W x y + 3 * vertexDist W.graph W.weight x y) * (ε_d + δ) /
        vertexDist W.graph W.weight x y ^ 2 := by
  set d := vertexDist W.graph W.weight x y
  set W₁ := edgeEarthMoverDist W x y
  have hd_pos : 0 < d :=
    vertexDist_pos_of_ne (fun _ _ h ↦ W.weight_pos h) (W.connected x y) hxy.ne
  have hW_err : |β * (r_x + r_y + r_xy) - W₁| ≤ 3 * β * (ε_d + δ) :=
    tree_quantum_wasserstein_estimate W hT hxy hβ hUd hr_x hr_y hr_xy
  have h3 := approxBlockEncoding_overlap_error hUd (ket (x, y)) (ket (x, y))
  rw [norm_ket, mul_one, mul_one] at h3
  have hre3 : |Complex.re (inner ℂ (tensorState (ket a₀) (ket (x, y)))
      (matCLM U_d (tensorState (ket a₀) (ket (x, y))))) -
      β⁻¹ * d| ≤ ε_d := by
    rw [← edgePairOverlap_eq W x y β, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h3
  have hd_err : |β * r_xy - d| ≤ β * (ε_d + δ) := by
    have hr : |r_xy - β⁻¹ * d| ≤ ε_d + δ := by
      calc |r_xy - β⁻¹ * d|
          = |(r_xy - _) + (_ - β⁻¹ * d)| := by ring_nf
        _ ≤ |r_xy - _| + |_ - β⁻¹ * d| := abs_add_le _ _
        _ ≤ δ + ε_d := add_le_add hr_xy hre3
        _ = ε_d + δ := add_comm _ _
    have hfact : β * r_xy - d = β * (r_xy - β⁻¹ * d) := by field_simp [hβ.ne']
    rw [hfact, abs_mul, abs_of_pos hβ]
    nlinarith
  have hdhat_lb : d / 2 ≤ β * r_xy := by linarith [(abs_le.mp hd_err).1]
  have hdhat_pos : 0 < β * r_xy := by linarith
  have hrxy_pos : 0 < r_xy := by nlinarith
  have hW_nn : 0 ≤ W₁ := by
    rw [show W₁ = _ from edgeEarthMoverDist_isTree W hT hxy]
    have h1 : 0 ≤ ∑ u : exclNeighbors W.graph x y, vertexDist W.graph W.weight u.1 x :=
      Finset.sum_nonneg fun u _ ↦ vertexDist_nonneg (fun _ _ h ↦ W.weight_nonneg h) _ _
    have h2 : 0 ≤ ∑ v : exclNeighbors W.graph y x, vertexDist W.graph W.weight y v.1 :=
      Finset.sum_nonneg fun v _ ↦ vertexDist_nonneg (fun _ _ h ↦ W.weight_nonneg h) _ _
    positivity
  have hdiff : (1 - (r_x + r_y + r_xy) / r_xy) - ollivierRicci W x y =
      (W₁ * (β * r_xy - d) - d * (β * (r_x + r_y + r_xy) - W₁)) / (d * (β * r_xy)) := by
    rw [ollivierRicci_eq_one_sub_div]
    change (1 - (r_x + r_y + r_xy) / r_xy) - (1 - W₁ / d) = _
    field_simp [hd_pos.ne', hrxy_pos.ne', hβ.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hd_pos hdhat_pos)]
  have hnum : |W₁ * (β * r_xy - d) - d * (β * (r_x + r_y + r_xy) - W₁)| ≤
      β * (W₁ + 3 * d) * (ε_d + δ) := by
    calc |W₁ * (β * r_xy - d) - d * (β * (r_x + r_y + r_xy) - W₁)|
        ≤ |W₁ * (β * r_xy - d)| + |d * (β * (r_x + r_y + r_xy) - W₁)| := abs_sub _ _
      _ = W₁ * |β * r_xy - d| + d * |β * (r_x + r_y + r_xy) - W₁| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hW_nn, abs_of_pos hd_pos]
      _ ≤ W₁ * (β * (ε_d + δ)) + d * (3 * β * (ε_d + δ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hd_err hW_nn)
            (mul_le_mul_of_nonneg_left hW_err hd_pos.le)
      _ = β * (W₁ + 3 * d) * (ε_d + δ) := by ring
  have hden : d * (d / 2) ≤ d * (β * r_xy) := mul_le_mul_of_nonneg_left hdhat_lb hd_pos.le
  have hεδ : 0 ≤ ε_d + δ := add_nonneg hUd.error_nonneg ((abs_nonneg _).trans hr_x)
  calc |W₁ * (β * r_xy - d) - d * (β * (r_x + r_y + r_xy) - W₁)| / (d * (β * r_xy))
      ≤ (β * (W₁ + 3 * d) * (ε_d + δ)) / (d * (d / 2)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 2 * β * (W₁ + 3 * d) * (ε_d + δ) / d ^ 2 := by field_simp [hd_pos.ne']

/-- **Theorem 2.1 Part 1 (End-to-End Tree Quantum Algorithm, `main.tex:206-207, 328-356`)**:
Starting from ANY `ε₀`-approximate unitary block encoding `U₄` of Eq. (3.1)
(`geodesicFourthPowerMatrix W α_s`), composing `geodesicDistBlockEncoding` (Repaired Lemma 3.3,
`2 * posPowerM κ₄ ε_d = O(κ₄ log(β / ε))` calls to `U₄` / `U₄ᴴ`) with `δ`-accurate overlap
estimation recovers `edgeEarthMoverDist W x y` to target additive accuracy `ε > 0`. -/
theorem tree_quantum_wasserstein_end_to_end {α V : Type*} [Fintype α] [Fintype V]
    [DecidableEq α] [DecidableEq V] (W : WeightedGraph V) [DecidableRel W.graph.Adj]
    (hT : W.graph.IsTree) {x y : V} (hxy : W.graph.Adj x y)
    [Nonempty (exclNeighbors W.graph x y)] [Nonempty (exclNeighbors W.graph y x)]
    {a₀ : α} {α_s κ₄ ε ε₀ r_x r_y r_xy : ℝ}
    (hα : 0 < α_s) (hκ₄ : 1 ≤ κ₄) (hε0 : 0 < ε)
    (hbound_hi : ∀ u v : V, vertexDist W.graph W.weight u v ^ 4 ≤ α_s)
    (hbound_lo : ∀ u v : V, u ≠ v → κ₄⁻¹ ≤ vertexDist W.graph W.weight u v ^ 4 / α_s)
    {U₄ : Matrix (α × (V × V)) (α × (V × V)) ℂ}
    (hU₄ : IsApproxBlockEncoding a₀ ε₀ U₄ (geodesicFourthPowerMatrix W α_s))
    (hε_small : ε / (6 * (2 * α_s ^ (1 / 4 : ℝ))) ≤ 1)
    (hε₀ : 6 * (posPowerM κ₄ (ε / (6 * (2 * α_s ^ (1 / 4 : ℝ)))) : ℝ) * Real.sqrt ε₀ ≤
      (ε / (6 * (2 * α_s ^ (1 / 4 : ℝ)))) / 2)
    (hr_x : |r_x - Complex.re (inner ℂ
        (tensorState
          (ket ((0 : Fin 2), ((0 : Fin 2),
            ((0 : Fin (2 * posPowerM κ₄ (ε / (6 * (2 * α_s ^ (1 / 4 : ℝ)))) + 1)),
              ((0 : Fin 2), a₀)))))
          (treeNeighborState W.graph x y))
        (matCLM (geodesicDistBlockEncoding a₀ κ₄ (ε / (6 * (2 * α_s ^ (1 / 4 : ℝ)))) U₄)
          (tensorState
            (ket ((0 : Fin 2), ((0 : Fin 2),
              ((0 : Fin (2 * posPowerM κ₄ (ε / (6 * (2 * α_s ^ (1 / 4 : ℝ)))) + 1)),
                ((0 : Fin 2), a₀)))))
            (treeNeighborState W.graph x y))))| ≤ ε / (6 * (2 * α_s ^ (1 / 4 : ℝ))))
    (hr_y : |r_y - Complex.re (inner ℂ
        (tensorState
          (ket ((0 : Fin 2), ((0 : Fin 2),
            ((0 : Fin (2 * posPowerM κ₄ (ε / (6 * (2 * α_s ^ (1 / 4 : ℝ)))) + 1)),
              ((0 : Fin 2), a₀)))))
          (treeNeighborState W.graph y x))
        (matCLM (geodesicDistBlockEncoding a₀ κ₄ (ε / (6 * (2 * α_s ^ (1 / 4 : ℝ)))) U₄)
          (tensorState
            (ket ((0 : Fin 2), ((0 : Fin 2),
              ((0 : Fin (2 * posPowerM κ₄ (ε / (6 * (2 * α_s ^ (1 / 4 : ℝ)))) + 1)),
                ((0 : Fin 2), a₀)))))
            (treeNeighborState W.graph y x))))| ≤ ε / (6 * (2 * α_s ^ (1 / 4 : ℝ))))
    (hr_xy : |r_xy - Complex.re (inner ℂ
        (tensorState
          (ket ((0 : Fin 2), ((0 : Fin 2),
            ((0 : Fin (2 * posPowerM κ₄ (ε / (6 * (2 * α_s ^ (1 / 4 : ℝ)))) + 1)),
              ((0 : Fin 2), a₀)))))
          (ket (x, y)))
        (matCLM (geodesicDistBlockEncoding a₀ κ₄ (ε / (6 * (2 * α_s ^ (1 / 4 : ℝ)))) U₄)
          (tensorState
            (ket ((0 : Fin 2), ((0 : Fin 2),
              ((0 : Fin (2 * posPowerM κ₄ (ε / (6 * (2 * α_s ^ (1 / 4 : ℝ)))) + 1)),
                ((0 : Fin 2), a₀)))))
            (ket (x, y)))))| ≤ ε / (6 * (2 * α_s ^ (1 / 4 : ℝ)))) :
    |(2 * α_s ^ (1 / 4 : ℝ)) * (r_x + r_y + r_xy) - edgeEarthMoverDist W x y| ≤ ε := by
  set β := 2 * α_s ^ (1 / 4 : ℝ)
  have hβ : 0 < β := by positivity
  set ε_d := ε / (6 * β)
  have hεd_pos : 0 < ε_d := by positivity
  have hUd := isApproxBlockEncoding_geodesicDist W hα hκ₄ hεd_pos hε_small
    hbound_hi hbound_lo hU₄ hε₀
  have hest := tree_quantum_wasserstein_estimate W hT hxy hβ hUd hr_x hr_y hr_xy
  have hsimp : 3 * β * (ε_d + ε_d) = ε := by
    simp only [ε_d]; field_simp [hβ.ne']; ring
  linarith

end Papers.arxiv_2512_09822
