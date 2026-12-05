module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal O. Vontobel, "Understanding the
   ratio of the partition sum to its Bethe approximation via double covers", arXiv:2509.19910
   (v1), https://arxiv.org/abs/2509.19910. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19910.DoubleCoverTransform

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $(8, 12)$ Regular Log-Supermodular Benchmark Model (Section V-E & Appendix D)

This module formalizes the concrete $(2,3)$-regular normal factor graph $\mathcal{N}_{\mathbf{H}}$
with $m = 8$ function nodes and $n = 12$ full edges studied in Section V-E
(`sec:numerical:results:1`) and specified by the $8 \times 12$ binary parity-check / incidence
matrix $\mathbf{H}$ in Appendix D (`app:incidence:matrix:1`) of Pascal O. Vontobel,
*Understanding the Ratio of the Partition Sum to its Bethe Approximation via Double Covers*
(`arXiv:2509.19910v1`):

- `benchmarkIncidenceMatrix`: the exact $8 \times 12$ matrix
  $\mathbf{H} \in \mathbb{F}_2^{8 \times 12}$ from Appendix D, together with proofs that every
  row has Hamming weight $3$ and every column has Hamming weight $2$.
- `benchmarkNFG`: the concrete $(2,3)$-regular closed normal factor graph $\mathcal{N}_{\mathbf{H}}$
  realizing $\mathbf{H}$ with ternary log-supermodular potential
  `ternaryLogSupermodularPotential θ`.
- `benchmarkNFG_isRegularTernaryLogSupermodular`: proof that `benchmarkNFG θ` satisfies
  `IsRegularTernaryLogSupermodularNFG (benchmarkNFG θ) θ` for every $\theta > 0$ (establishing joint
  non-vacuity of all hypotheses in Sections V-A through V-D).
- `benchmarkNFG_spaBethePartitionSum`, `benchmarkNFG_cycleCode_card`,
  `benchmarkNFG_exists_nonzero_cycleCode`, `benchmarkNFG_partitionSum_formula`,
  `benchmarkNFG_betheRatio_le_one`, and `benchmarkNFG_betheRatio_pos_and_le_one`: exact analytical
  Bethe partition sum $Z_{\mathrm{B}}(\mathcal{N}_{\mathbf{H}}) = ((2 + 6\theta)/\sqrt{8})^8 =
  (2 + 6\theta)^8 / 4096$, exact cycle-code cardinality $|\mathcal{C}_{\mathrm{LCT}}| = 32$,
  non-triviality witness of Hamming weight $5$, weight enumerator
  $1 + r^3 + 3r^4 + 6r^5 + 6r^6 + 9r^7 + 6r^8$, closed-form partition sum
  $Z(\mathcal{N}_{\mathbf{H}})$, and the strict positivity and ratio bound
  $0 < \rho(\mathcal{N}_{\mathbf{H}}) \le 1$ for $1/5 \le \theta \le 1$.
-/

open scoped BigOperators

namespace Papers.arxiv_2509_19910

@[expose] public section

section IncidenceMatrix

/-! ### Appendix D: The $8 \times 12$ Binary Incidence Matrix $\mathbf{H}$ -/

/-- Exact $8 \times 12$ binary incidence matrix $\mathbf{H} \in \mathbb{F}_2^{8 \times 12}$
from Appendix D (`app:incidence:matrix:1`). -/
def benchmarkIncidenceMatrix : Matrix (Fin 8) (Fin 12) (ZMod 2) :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1;
     0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0;
     0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0;
     1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1;
     0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0;
     0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0]

/-- Every function node (row of $\mathbf{H}$) is incident to exactly $3$ edges. -/
theorem benchmarkIncidenceMatrix_row_weight (f : Fin 8) :
    (Finset.univ.filter fun e : Fin 12 ↦ benchmarkIncidenceMatrix f e = 1).card = 3 := by
  fin_cases f <;> decide

/-- Every edge (column of $\mathbf{H}$) is incident to exactly $2$ function nodes. -/
theorem benchmarkIncidenceMatrix_col_weight (e : Fin 12) :
    (Finset.univ.filter fun f : Fin 8 ↦ benchmarkIncidenceMatrix f e = 1).card = 2 := by
  fin_cases e <;> decide

end IncidenceMatrix

section BenchmarkNFG

/-! ### Section V-E: Concrete $(2,3)$-Regular Normal Factor Graph $\mathcal{N}_{\mathbf{H}}$ -/

/-- Endpoint attachment map `Fin 12 → Bool → Σ _ : Fin 8, Fin 3` realizing the $12$ edges of
`benchmarkIncidenceMatrix` with distinct port indices at every degree-$3$ node. -/
def benchmarkFullAttach : Fin 12 → Bool → Σ _ : Fin 8, Fin 3
  | 0, false => ⟨4, 0⟩
  | 0, true => ⟨5, 0⟩
  | 1, false => ⟨4, 1⟩
  | 1, true => ⟨7, 0⟩
  | 2, false => ⟨1, 0⟩
  | 2, true => ⟨2, 0⟩
  | 3, false => ⟨6, 0⟩
  | 3, true => ⟨7, 1⟩
  | 4, false => ⟨3, 0⟩
  | 4, true => ⟨4, 2⟩
  | 5, false => ⟨2, 1⟩
  | 5, true => ⟨3, 1⟩
  | 6, false => ⟨3, 2⟩
  | 6, true => ⟨7, 2⟩
  | 7, false => ⟨1, 1⟩
  | 7, true => ⟨6, 1⟩
  | 8, false => ⟨0, 0⟩
  | 8, true => ⟨2, 2⟩
  | 9, false => ⟨0, 1⟩
  | 9, true => ⟨6, 2⟩
  | 10, false => ⟨1, 2⟩
  | 10, true => ⟨5, 1⟩
  | 11, false => ⟨0, 2⟩
  | 11, true => ⟨5, 2⟩

/-- Inverse port-to-edge map `(Σ _ : Fin 8, Fin 3) → Empty ⊕ (Fin 12 × Bool)` for
$\mathcal{N}_{\mathbf{H}}$. -/
def benchmarkPortToEdge : (Σ _ : Fin 8, Fin 3) → Empty ⊕ (Fin 12 × Bool)
  | ⟨0, 0⟩ => Sum.inr (8, false)
  | ⟨0, 1⟩ => Sum.inr (9, false)
  | ⟨0, 2⟩ => Sum.inr (11, false)
  | ⟨1, 0⟩ => Sum.inr (2, false)
  | ⟨1, 1⟩ => Sum.inr (7, false)
  | ⟨1, 2⟩ => Sum.inr (10, false)
  | ⟨2, 0⟩ => Sum.inr (2, true)
  | ⟨2, 1⟩ => Sum.inr (5, false)
  | ⟨2, 2⟩ => Sum.inr (8, true)
  | ⟨3, 0⟩ => Sum.inr (4, false)
  | ⟨3, 1⟩ => Sum.inr (5, true)
  | ⟨3, 2⟩ => Sum.inr (6, false)
  | ⟨4, 0⟩ => Sum.inr (0, false)
  | ⟨4, 1⟩ => Sum.inr (1, false)
  | ⟨4, 2⟩ => Sum.inr (4, true)
  | ⟨5, 0⟩ => Sum.inr (0, true)
  | ⟨5, 1⟩ => Sum.inr (10, true)
  | ⟨5, 2⟩ => Sum.inr (11, true)
  | ⟨6, 0⟩ => Sum.inr (3, false)
  | ⟨6, 1⟩ => Sum.inr (7, true)
  | ⟨6, 2⟩ => Sum.inr (9, true)
  | ⟨7, 0⟩ => Sum.inr (1, true)
  | ⟨7, 1⟩ => Sum.inr (3, true)
  | ⟨7, 2⟩ => Sum.inr (6, true)

/-- Port bijection `(Σ _ : Fin 8, Fin 3) ≃ Empty ⊕ (Fin 12 × Bool)` for
$\mathcal{N}_{\mathbf{H}}$. -/
def benchmarkPortEquiv : (Σ _ : Fin 8, Fin 3) ≃ Empty ⊕ (Fin 12 × Bool) where
  toFun := benchmarkPortToEdge
  invFun
    | Sum.inl h => Empty.elim h
    | Sum.inr (e, b) => benchmarkFullAttach e b
  left_inv := by
    rintro ⟨f, i⟩
    fin_cases f <;> fin_cases i <;> rfl
  right_inv := by
    rintro (h | ⟨e, b⟩)
    · exact Empty.elim h
    · fin_cases e <;> cases b <;> rfl

/-- The $(8, 12)$ closed $(2,3)$-regular ternary log-supermodular normal factor graph
$\mathcal{N}_{\mathbf{H}}$ from Section V-E (`sec:numerical:results:1`). -/
def benchmarkNFG (θ : ℝ) : NormalFactorGraph (Fin 8) Empty (Fin 12) Bool where
  arity _ := 3
  potential _ x := ternaryLogSupermodularPotential θ x
  halfAttach h := Empty.elim h
  fullAttach := benchmarkFullAttach
  portEquiv := benchmarkPortEquiv
  portEquiv_halfAttach h := Empty.elim h
  portEquiv_fullAttach e b := by
    fin_cases e <;> cases b <;> rfl

/-- The modulo-$2$ incidence matrix of `benchmarkNFG θ` equals `benchmarkIncidenceMatrix`. -/
theorem benchmarkNFG_incidenceMatrix (θ : ℝ) :
    incidenceMatrix (benchmarkNFG θ) = benchmarkIncidenceMatrix := by
  ext f e
  fin_cases f <;> fin_cases e <;> rfl

/-- Joint non-vacuity witness: for every $\theta \in \mathbb{R}$, `benchmarkNFG θ` satisfies
`IsRegularTernaryLogSupermodularNFG (benchmarkNFG θ) θ`. -/
theorem benchmarkNFG_isRegularTernaryLogSupermodular (θ : ℝ) :
    IsRegularTernaryLogSupermodularNFG (benchmarkNFG θ) θ where
  arity_eq_three _ := rfl
  potential_eq _ _ := rfl

/-- Exact analytical Bethe partition sum of $\mathcal{N}_{\mathbf{H}}$ for $1/5 \le \theta \le 1$:
$$Z_{\mathrm{B}}(\mathcal{N}_{\mathbf{H}})
= \left(\frac{2 + 6\theta}{\sqrt{8}}\right)^8
= \frac{(2 + 6\theta)^8}{4096}.$$ -/
theorem benchmarkNFG_spaBethePartitionSum {θ : ℝ} (hθ0 : 1 / 5 ≤ θ) (hθ1 : θ ≤ 1) :
    (benchmarkNFG θ).spaBethePartitionSum (uniformSPAMessage 1) =
      ((2 + 6 * θ) / Real.sqrt 8) ^ 8 ∧
    (benchmarkNFG θ).spaBethePartitionSum (uniformSPAMessage 1) =
      (2 + 6 * θ) ^ 8 / 4096 := by
  have hN := benchmarkNFG_isRegularTernaryLogSupermodular θ
  have h := regularTernary_spaBethePartitionSum hN hθ0 hθ1
  refine ⟨?_, ?_⟩
  · simpa using h.2.2
  · have h2 : (benchmarkNFG θ).spaBethePartitionSum (uniformSPAMessage 1) =
        (2 + 6 * θ) ^ 8 / (2 : ℝ) ^ 12 := by
      simpa using h.2.1
    rw [h2]
    norm_num

/-- Explicit $5 \times 12$ generator matrix $\mathbf{G} \in \mathbb{F}_2^{5 \times 12}$ for the
cycle code $\mathcal{C}_{\mathrm{LCT}}(\mathbf{H}) = \ker_{\mathbb{F}_2}(\mathbf{H})$ on the
information coordinates $(c_0, c_1, c_2, c_3, c_9)$. -/
def benchmarkGenMatrix : Matrix (Fin 5) (Fin 12) (ZMod 2) :=
  !![1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1;
     0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1;
     0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1]

/-- Information-bit projection `(Fin 12 → ZMod 2) → (Fin 5 → ZMod 2)` onto coordinates
`(0, 1, 2, 3, 9)`. -/
def benchmarkProj5 (c : Fin 12 → ZMod 2) : Fin 5 → ZMod 2 :=
  ![c 0, c 1, c 2, c 3, c 9]

private theorem benchmarkProj5_vecMul (u : Fin 5 → ZMod 2) :
    benchmarkProj5 (benchmarkGenMatrix.vecMul u) = u := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 =>
    simp [benchmarkProj5, benchmarkGenMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_five]

private theorem benchmarkIncidence_mul_genTranspose :
    benchmarkIncidenceMatrix * benchmarkGenMatrix.transpose = 0 := by
  decide

private theorem benchmarkGenMatrix_mulVec_eq_zero (u : Fin 5 → ZMod 2) :
    benchmarkIncidenceMatrix.mulVec (benchmarkGenMatrix.vecMul u) = 0 := by
  have h0 := benchmarkIncidence_mul_genTranspose
  ext f
  simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Pi.zero_apply]
  calc
    ∑ e, benchmarkIncidenceMatrix f e * ∑ i, u i * benchmarkGenMatrix i e
      = ∑ e, ∑ i, u i * (benchmarkIncidenceMatrix f e * benchmarkGenMatrix.transpose e i) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.transpose_apply]
          ring
    _ = ∑ i, u i * (benchmarkIncidenceMatrix * benchmarkGenMatrix.transpose) f i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum, Matrix.mul_apply]
    _ = 0 := by simp [h0]

private theorem benchmarkGenMatrix_col (e : Fin 12) :
    (fun i ↦ benchmarkGenMatrix i e) =
      match e with
      | 0 => ![1, 0, 0, 0, 0]
      | 1 => ![0, 1, 0, 0, 0]
      | 2 => ![0, 0, 1, 0, 0]
      | 3 => ![0, 0, 0, 1, 0]
      | 4 => ![1, 1, 0, 0, 0]
      | 5 => ![1, 0, 0, 1, 0]
      | 6 => ![0, 1, 0, 1, 0]
      | 7 => ![0, 0, 0, 1, 1]
      | 8 => ![1, 0, 1, 1, 0]
      | 9 => ![0, 0, 0, 0, 1]
      | 10 => ![0, 0, 1, 1, 1]
      | 11 => ![1, 0, 1, 1, 1] := by
  fin_cases e <;> ext i <;> fin_cases i <;> rfl

private theorem benchmarkCycleCode_eq_vecMul (c : Fin 12 → ZMod 2)
    (hc : benchmarkIncidenceMatrix.mulVec c = 0) :
    benchmarkGenMatrix.vecMul (benchmarkProj5 c) = c := by
  have h0 := congr_fun hc 0
  have h1 := congr_fun hc 1
  have h2 := congr_fun hc 2
  have h3 := congr_fun hc 3
  have h4 := congr_fun hc 4
  have h6 : dotProduct (benchmarkIncidenceMatrix 6) c = 0 := congr_fun hc 6
  have h7 : dotProduct (benchmarkIncidenceMatrix 7) c = 0 := congr_fun hc 7
  have hrow6 : benchmarkIncidenceMatrix 6 = ![0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0] := rfl
  have hrow7 : benchmarkIncidenceMatrix 7 = ![0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0] := rfl
  rw [hrow6] at h6
  rw [hrow7] at h7
  simp only [benchmarkIncidenceMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ, Pi.zero_apply] at h0 h1 h2 h3 h4 h6 h7
  have hc1' : c 1 = c (Fin.succ 0) := rfl
  have hc2' : c 2 = c (Fin.succ 0).succ := rfl
  have hc3' : c 3 = c (Fin.succ 0).succ.succ := rfl
  have hc9' : c 9 = c (Fin.succ 0).succ.succ.succ.succ.succ.succ.succ.succ := rfl
  have h2z : (2 : ZMod 2) = 0 := rfl
  ext e
  have hcol : Matrix.vecMul (benchmarkProj5 c) benchmarkGenMatrix e =
      dotProduct (benchmarkProj5 c) (fun i ↦ benchmarkGenMatrix i e) := rfl
  rw [hcol, benchmarkGenMatrix_col e]
  fin_cases e <;>
    simp only [benchmarkProj5, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
  · have hc0 : c ⟨0, by omega⟩ = c 0 := rfl
    rw [hc0]
    ring
  · have hc1 : c ⟨1, by omega⟩ = c 1 := rfl
    rw [hc1]
    ring
  · have hc2 : c ⟨2, by omega⟩ = c 2 := rfl
    rw [hc2]
    ring
  · have hc3 : c ⟨3, by omega⟩ = c (Fin.succ 0).succ.succ := rfl
    rw [hc3, hc3']
    ring
  · have hc4 : c ⟨4, by omega⟩ = c (Fin.succ 0).succ.succ.succ := rfl
    rw [hc4, hc1']
    linear_combination (norm := (ring_nf; simp only [h2z, mul_zero, add_zero])) -h4
  · have hc5 : c ⟨5, by omega⟩ = c (Fin.succ 0).succ.succ.succ.succ := rfl
    rw [hc5, hc3']
    linear_combination (norm := (ring_nf; simp only [h2z, mul_zero, add_zero])) -h3 - h4 - h7
  · have hc6 : c ⟨6, by omega⟩ = c (Fin.succ 0).succ.succ.succ.succ.succ := rfl
    rw [hc6, hc1', hc3']
    linear_combination (norm := (ring_nf; simp only [h2z, mul_zero, add_zero])) -h7
  · have hc7 : c ⟨7, by omega⟩ = c (Fin.succ 0).succ.succ.succ.succ.succ.succ := rfl
    rw [hc7, hc3', hc9']
    linear_combination (norm := (ring_nf; simp only [h2z, mul_zero, add_zero])) -h6
  · have hc8 : c ⟨8, by omega⟩ = c (Fin.succ 0).succ.succ.succ.succ.succ.succ.succ := rfl
    rw [hc8, hc2', hc3']
    linear_combination (norm := (ring_nf; simp only [h2z, mul_zero, add_zero])) -h2 - h3 - h4 - h7
  · have hc9 : c ⟨9, by omega⟩ = c (Fin.succ 0).succ.succ.succ.succ.succ.succ.succ.succ := rfl
    rw [hc9, hc9']
    ring
  · have hc10 : c ⟨10, by omega⟩ =
        c (Fin.succ 0).succ.succ.succ.succ.succ.succ.succ.succ.succ := rfl
    rw [hc10, hc9', hc2', hc3']
    linear_combination (norm := (ring_nf; simp only [h2z, mul_zero, add_zero])) -h1 - h6
  · have hc11 : c ⟨11, by omega⟩ =
        c (Fin.succ 0).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ := rfl
    rw [hc11, hc9', hc2', hc3']
    linear_combination (norm := (ring_nf; simp only [h2z, mul_zero, add_zero]))
      -h0 - h2 - h3 - h4 - h7

/-- The binary cycle code $\mathcal{C}_{\mathrm{LCT}}(\mathbf{H}) = \ker_{\mathbb{F}_2}(\mathbf{H})$
of the $(8, 12)$ benchmark graph has cardinality $32$ (dimension $5$ over $\mathbb{F}_2$), with
exact weight distribution $A_0 = 1, A_3 = 1, A_4 = 3, A_5 = 6, A_6 = 6, A_7 = 9, A_8 = 6$. -/
theorem benchmarkNFG_cycleCode_card (θ : ℝ) :
    (@Finset.filter (Fin 12 → ZMod 2) (fun c ↦ c ∈ lctCycleCode (benchmarkNFG θ))
      (Classical.decPred _) Finset.univ).card = 32 := by
  classical
  have hset : @Finset.filter (Fin 12 → ZMod 2) (fun c ↦ c ∈ lctCycleCode (benchmarkNFG θ))
      (Classical.decPred _) Finset.univ =
      Finset.univ.image benchmarkGenMatrix.vecMul := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      mem_lctCycleCode_iff, benchmarkNFG_incidenceMatrix]
    exact ⟨fun hc ↦ ⟨benchmarkProj5 c, benchmarkCycleCode_eq_vecMul c hc⟩,
      fun ⟨u, hu⟩ ↦ hu ▸ benchmarkGenMatrix_mulVec_eq_zero u⟩
  rw [hset, Finset.card_image_of_injective _ (Function.LeftInverse.injective benchmarkProj5_vecMul),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  norm_num

/-- Non-triviality of the cycle code $\mathcal{C}_{\mathrm{LCT}}(\mathbf{H})$: there exists a
nonzero codeword in `lctCycleCode (benchmarkNFG θ)` of Hamming weight $5$. -/
theorem benchmarkNFG_exists_nonzero_cycleCode (θ : ℝ) :
    ∃ c ∈ lctCycleCode (benchmarkNFG θ), c ≠ 0 ∧ hammingNorm c = 5 := by
  refine ⟨benchmarkGenMatrix.vecMul ![1, 0, 0, 0, 0], ?_, ?_, ?_⟩
  · rw [mem_lctCycleCode_iff, benchmarkNFG_incidenceMatrix]
    exact benchmarkGenMatrix_mulVec_eq_zero ![1, 0, 0, 0, 0]
  · intro h
    have h0 := congr_fun h 0
    revert h0
    decide
  · decide

/-- Exact closed-form partition sum of the $(8, 12)$ benchmark NFG $\mathcal{N}_{\mathbf{H}}$
for $1/5 \le \theta \le 1$ (plotted in Section V-E, Fig. 5): with
$r = \frac{2 - 2\theta}{2 + 6\theta}$,
$$Z(\mathcal{N}_{\mathbf{H}})
= \frac{(2 + 6\theta)^8}{4096} \cdot
\bigl(1 + r^3 + 3 r^4 + 6 r^5 + 6 r^6 + 9 r^7 + 6 r^8\bigr).$$ -/
theorem benchmarkNFG_partitionSum_formula {θ : ℝ} (hθ0 : 1 / 5 ≤ θ) (hθ1 : θ ≤ 1) :
    let r := (2 - 2 * θ) / (2 + 6 * θ)
    (benchmarkNFG θ).partitionSum =
      ((2 + 6 * θ) ^ 8 / 4096) *
        (1 + r ^ 3 + 3 * r ^ 4 + 6 * r ^ 5 + 6 * r ^ 6 + 9 * r ^ 7 + 6 * r ^ 8) := by
  classical
  intro r
  have hN := benchmarkNFG_isRegularTernaryLogSupermodular θ
  rw [partitionSum_eq_bethe_mul_cycleCodeSum hN hθ0 hθ1,
    (benchmarkNFG_spaBethePartitionSum hθ0 hθ1).2]
  congr 1
  have hset : @Finset.filter (Fin 12 → ZMod 2)
      (fun c ↦ c ∈ lctCycleCode (benchmarkNFG θ) ∧ c ≠ 0) (Classical.decPred _) Finset.univ =
      (Finset.univ.filter fun u : Fin 5 → ZMod 2 ↦ u ≠ 0).image benchmarkGenMatrix.vecMul := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      mem_lctCycleCode_iff, benchmarkNFG_incidenceMatrix]
    constructor
    · rintro ⟨hc, hc0⟩
      refine ⟨benchmarkProj5 c, fun hu0 ↦ hc0 ?_, benchmarkCycleCode_eq_vecMul c hc⟩
      rw [← benchmarkCycleCode_eq_vecMul c hc, hu0, Matrix.zero_vecMul]
    · rintro ⟨u, hu0, rfl⟩
      refine ⟨benchmarkGenMatrix_mulVec_eq_zero u, fun h0 ↦ hu0 ?_⟩
      rw [← benchmarkProj5_vecMul u, h0]
      ext i
      fin_cases i <;> rfl
  have hsum : ∀ x : ℝ,
      (∑ c ∈ @Finset.filter (Fin 12 → ZMod 2)
          (fun c ↦ c ∈ lctCycleCode (benchmarkNFG θ) ∧ c ≠ 0) (Classical.decPred _) Finset.univ,
        x ^ hammingNorm c) =
      x ^ 3 + 3 * x ^ 4 + 6 * x ^ 5 + 6 * x ^ 6 + 9 * x ^ 7 + 6 * x ^ 8 := by
    intro x
    rw [hset, Finset.sum_image
      (fun _ _ _ _ h ↦ Function.LeftInverse.injective benchmarkProj5_vecMul h)]
    have hw : ∀ k : ℕ,
        ((Finset.univ.filter fun u : Fin 5 → ZMod 2 ↦ u ≠ 0).filter
          fun u ↦ hammingNorm (benchmarkGenMatrix.vecMul u) = k).card =
        match k with
        | 3 => 1
        | 4 => 3
        | 5 => 6
        | 6 => 6
        | 7 => 9
        | 8 => 6
        | _ => 0 := by
      clear θ hθ0 hθ1 r hN hset x
      intro k
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      all_goals try decide
      split
      all_goals try omega
      have hle8 : ∀ u : Fin 5 → ZMod 2,
          hammingNorm (benchmarkGenMatrix.vecMul u) ≤ 8 := by decide
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ hu
      have h1 := hle8 u
      omega
    have h13 : (∑ u ∈ Finset.univ.filter (fun u : Fin 5 → ZMod 2 ↦ u ≠ 0),
          x ^ hammingNorm (benchmarkGenMatrix.vecMul u)) =
        ∑ k ∈ Finset.range 13,
          (((Finset.univ.filter fun u : Fin 5 → ZMod 2 ↦ u ≠ 0).filter
            fun u ↦ hammingNorm (benchmarkGenMatrix.vecMul u) = k).card : ℝ) * x ^ k := by
      have hle : ∀ u : Fin 5 → ZMod 2,
          hammingNorm (benchmarkGenMatrix.vecMul u) ∈ Finset.range 13 := by
        intro u
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (le_trans hammingNorm_le_card_fintype (by simp))
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun u ↦ hammingNorm (benchmarkGenMatrix.vecMul u))
        (fun u _ ↦ hle u)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hconst : (∑ u ∈ (Finset.univ.filter fun u : Fin 5 → ZMod 2 ↦ u ≠ 0).filter
            (fun u ↦ hammingNorm (benchmarkGenMatrix.vecMul u) = k),
            x ^ hammingNorm (benchmarkGenMatrix.vecMul u)) =
          ∑ _u ∈ (Finset.univ.filter fun u : Fin 5 → ZMod 2 ↦ u ≠ 0).filter
            (fun u ↦ hammingNorm (benchmarkGenMatrix.vecMul u) = k),
            x ^ k := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [Finset.mem_filter] at hu
        rw [hu.2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [h13]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hw, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]
    ring
  rw [hsum r]
  ring

/-- Ratio bound $\rho(\mathcal{N}_{\mathbf{H}}) \le 1$ on the $(8, 12)$ benchmark NFG for
$1/5 \le \theta \le 1$ (Section V-E, Fig. 6). -/
theorem benchmarkNFG_betheRatio_le_one {θ : ℝ} (hθ0 : 1 / 5 ≤ θ) (hθ1 : θ ≤ 1) :
    (benchmarkNFG θ).betheRatio
      ((benchmarkNFG θ).spaBethePartitionSum (uniformSPAMessage 1)) ≤ 1 := by
  have hN := benchmarkNFG_isRegularTernaryLogSupermodular θ
  exact (betheRatio_le_one hN hθ0 hθ1).2

/-- Strict positivity and upper bound $0 < \rho(\mathcal{N}_{\mathbf{H}}) \le 1$ on the
$(8, 12)$ benchmark NFG for $1/5 \le \theta \le 1$ (Section V-E, Fig. 6). -/
theorem benchmarkNFG_betheRatio_pos_and_le_one {θ : ℝ} (hθ0 : 1 / 5 ≤ θ) (hθ1 : θ ≤ 1) :
    0 < (benchmarkNFG θ).betheRatio
      ((benchmarkNFG θ).spaBethePartitionSum (uniformSPAMessage 1)) ∧
    (benchmarkNFG θ).betheRatio
      ((benchmarkNFG θ).spaBethePartitionSum (uniformSPAMessage 1)) ≤ 1 := by
  have hN := benchmarkNFG_isRegularTernaryLogSupermodular θ
  exact ⟨(betheRatio_pos_and_eq_one hN hθ0 hθ1).1, benchmarkNFG_betheRatio_le_one hθ0 hθ1⟩

end BenchmarkNFG

end

end Papers.arxiv_2509_19910
