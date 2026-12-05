module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Deplano, Sergio Grammatico, Mauro
   Franceschelli, "Non-Euclidean Enriched Contraction Theory for Monotone Operators and Monotone
   Dynamical Systems", arXiv:2506.17990 (v1), https://arxiv.org/abs/2506.17990v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17990.KrasnoselskijIteration
public import Papers.arxiv_2506_17990.MonotoneOperatorsAndSystems
public import Papers.arxiv_2506_17990.NormsAndMajorants
public import Papers.arxiv_2506_17990.RademacherJacobian

import Mathlib.Topology.Sequences

/-!
# Weighted $\ell_\infty$ Linear Operators: Counterexamples, Spectral Bounds, and Monotonicity

This module formalizes the weighted $\ell_\infty$ linear comparison results in Section 3.B
(Example 1, the converse counterexample to Theorem 4, and Proposition 6) and Section 3.C
(Example 2) of Deplano, Grammatico, and Franceschelli, *Non-Euclidean Enriched Contraction Theory
for Monotone Operators and Monotone Dynamical Systems* (`arXiv:2506.17990v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing `krasnoselskiiAvg`,
`Function.fixedPoints`, `Matrix.weightedInfNorm`, `IsPositiveVec`, `diagL`,
`IsWeightedInfWeaklyContractive`, `IsWeightedInfEnrichedWeaklyContractive`, and
`IsWeightedInfMonotone`.

## Main declarations

- **Example 1 and converse counterexample to Theorem 4**:
  `exmp_counter`, `thm_nonlin_bene_converse_counterexample`.
- **Proposition 6**:
  `prop_suff_eigenvalues`, `prop_suff_converse_counterexample`.
- **Example 2**:
  `exmp_largerss`.

## Source correspondence

- Section 3.B:
  - Example 1: `exmp_counter`, `thm_nonlin_bene_converse_counterexample`
  - Proposition 6: `prop_suff_eigenvalues`,
    `prop_suff_converse_counterexample`
- Section 3.C:
  - Example 2: `exmp_largerss`
-/

public section

noncomputable section

open Complementarity Filter Matrix MeasureTheory Metric Set
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2506_17990

/-! ### 1. Matrix Power and Diagonal Jacobian Helpers -/

private theorem matrix_pow_mulVec_of_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (M : Matrix n n R) {v : n → R} {μ : R}
    (hv : M *ᵥ v = μ • v) (k : ℕ) : (M ^ k) *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

private theorem matrix_pow_mulVec_of_genEigenvector_two {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (M : Matrix n n R) {v : n → R} {μ : R}
    (hv : ((M - μ • (1 : Matrix n n R)) ^ 2) *ᵥ v = 0) (k : ℕ) :
    (M ^ (k + 1)) *ᵥ v =
      μ ^ (k + 1) • v + ((k + 1 : ℕ) : R) • (μ ^ k • ((M - μ • (1 : Matrix n n R)) *ᵥ v)) := by
  let w : n → R := (M - μ • (1 : Matrix n n R)) *ᵥ v
  have hMv : M *ᵥ v = μ • v + w := by
    have : w = M *ᵥ v - μ • v := by
      simp [w, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [this]; abel
  have hMw : M *ᵥ w = μ • w := by
    have h0 : (M - μ • (1 : Matrix n n R)) *ᵥ w = 0 := by
      simpa [w, sq, Matrix.mulVec_mulVec] using hv
    have hsub : M *ᵥ w - μ • w = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using h0
    exact sub_eq_zero.mp hsub
  dsimp only [w] at hMv hMw
  induction k with
  | zero => simp [hMv]
  | succ k ih =>
    have h1 : μ ^ (k + 1) • (M *ᵥ v) =
        μ ^ (k + 1 + 1) • v + μ ^ (k + 1) • ((M - μ • (1 : Matrix n n R)) *ᵥ v) := by
      rw [hMv, smul_add, smul_smul, ← pow_succ]
    have hpow : μ ^ k • (μ • ((M - μ • (1 : Matrix n n R)) *ᵥ v)) =
        μ ^ (k + 1) • ((M - μ • (1 : Matrix n n R)) *ᵥ v) := by
      rw [smul_smul, ← pow_succ]
    have h2 : ((k + 1 : ℕ) : R) • (μ ^ k • (M *ᵥ ((M - μ • (1 : Matrix n n R)) *ᵥ v))) =
        ((k + 1 : ℕ) : R) • (μ ^ (k + 1) • ((M - μ • (1 : Matrix n n R)) *ᵥ v)) := by
      rw [hMw, hpow]
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, h1, h2]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

private theorem diagL_mulVec_const {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) :
    diagL (fun x ↦ M *ᵥ x) = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ M i i) := by
  let m : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ M i i)
  rw [diagL_def]
  simp only [jacobianMatrix_mulVec_const]
  have hm_mem : ∀ᵐ _x : Fin n → ℝ ∂volume, ∀ i : Fin n, M i i ≤ m :=
    Eventually.of_forall fun _ i ↦ Finset.le_sup' (fun j ↦ M j j) (Finset.mem_univ i)
  have hm_lb : ∀ L ∈ {L : ℝ | ∀ᵐ _x : Fin n → ℝ ∂volume, ∀ i : Fin n, M i i ≤ L}, m ≤ L := by
    intro L hL
    change ∀ᵐ _x : Fin n → ℝ ∂volume, ∀ i : Fin n, M i i ≤ L at hL
    obtain ⟨_, hx⟩ := hL.exists
    exact Finset.sup'_le _ _ fun i _ ↦ hx i
  exact le_antisymm (csInf_le ⟨m, hm_lb⟩ hm_mem) (le_csInf ⟨m, hm_mem⟩ hm_lb)

/-! ### 2. Section 3.B: Example 1, Theorem 4 Converse Counterexample, and Proposition 6 -/

/-- **Example 1**: for $a \in (0, 1)$ and $A = \bigl[\begin{smallmatrix}1
& 1 \\ 0 & a\end{smallmatrix}\bigr]$, the linear iteration $\boldsymbol{x}(k + 1) =
A\boldsymbol{x}(k)$ converges for every initial state $\boldsymbol{x}(0) \in \mathbb{R}^2$ to
$[x_1(0) + x_2(0)/(1 - a), 0]^\top \in \mathrm{fix}(\mathsf{A})$, yet $\boldsymbol{x} \mapsto
A\boldsymbol{x}$ is not weakly contractive with respect to any diagonally weighted $\ell_\infty$
norm $\|\cdot\|_{\infty, [\boldsymbol{\eta}]^{-1}}$ ($\boldsymbol{\eta} \in \mathbb{R}^2_+$). -/
theorem exmp_counter {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, a]]
    (∀ x₀ : Fin 2 → ℝ,
      ![x₀ 0 + x₀ 1 / (1 - a), 0] ∈ Function.fixedPoints (fun x ↦ A *ᵥ x) ∧
      Tendsto (fun k ↦ (A ^ k) *ᵥ x₀) atTop (nhds ![x₀ 0 + x₀ 1 / (1 - a), 0])) ∧
    ¬ ∃ η : Fin 2 → ℝ, IsPositiveVec η ∧ IsWeightedInfWeaklyContractive η (fun x ↦ A *ᵥ x) := by
  intro A
  have h1a : 0 < 1 - a := sub_pos.mpr ha.2
  refine ⟨fun x₀ ↦ ⟨?_, ?_⟩, fun ⟨η, hη, hA⟩ ↦ ?_⟩
  · rw [Function.mem_fixedPoints_iff]
    ext i; fin_cases i
    · simp [A, mulVec, dotProduct, Fin.sum_univ_two]
    · simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  · have hA_pow : ∀ k : ℕ, (A ^ k) *ᵥ x₀ =
        ![x₀ 0 + ((1 - a ^ k) / (1 - a)) * x₀ 1, a ^ k * x₀ 1] := by
      intro k
      induction k with
      | zero => ext i; fin_cases i <;> simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
        ext i; fin_cases i <;> dsimp
        · have hrow0 : (A *ᵥ ![x₀ 0 + ((1 - a ^ k) / (1 - a)) * x₀ 1, a ^ k * x₀ 1]) 0 =
              1 * (x₀ 0 + ((1 - a ^ k) / (1 - a)) * x₀ 1) + 1 * (a ^ k * x₀ 1) := by
            simp [A, mulVec, dotProduct, Fin.sum_univ_two]
          rw [hrow0]
          change 1 * (x₀ 0 + ((1 - a ^ k) / (1 - a)) * x₀ 1) + 1 * (a ^ k * x₀ 1) =
            x₀ 0 + ((1 - a ^ (k + 1)) / (1 - a)) * x₀ 1
          rw [pow_succ']; field_simp [h1a.ne']; ring
        · have hrow1 : (A *ᵥ ![x₀ 0 + ((1 - a ^ k) / (1 - a)) * x₀ 1, a ^ k * x₀ 1]) 1 =
              0 * (x₀ 0 + ((1 - a ^ k) / (1 - a)) * x₀ 1) + a * (a ^ k * x₀ 1) := by
            simp [A, mulVec, dotProduct, Fin.sum_univ_two]
          rw [hrow1]
          change 0 * (x₀ 0 + ((1 - a ^ k) / (1 - a)) * x₀ 1) + a * (a ^ k * x₀ 1) =
            a ^ (k + 1) * x₀ 1
          rw [pow_succ']; ring
    have ha_pow : Tendsto (fun k : ℕ ↦ a ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one ha.1.le ha.2
    simp_rw [hA_pow]
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · have h1 : Tendsto (fun k : ℕ ↦ x₀ 0 + ((1 - a ^ k) / (1 - a)) * x₀ 1) atTop
          (nhds (x₀ 0 + ((1 - 0) / (1 - a)) * x₀ 1)) :=
        tendsto_const_nhds.add (((tendsto_const_nhds.sub ha_pow).div_const (1 - a)).mul_const _)
      have h_eq : x₀ 0 + ((1 - (0 : ℝ)) / (1 - a)) * x₀ 1 = x₀ 0 + x₀ 1 / (1 - a) := by ring
      rwa [h_eq] at h1
    · simpa using ha_pow.mul_const (x₀ 1)
  · have h1 := ((isWeightedInfLipschitz_def η 1 _).mp
      ((isWeightedInfWeaklyContractive_def η _).mp hA)).2 η 0
    simp only [sub_zero, Matrix.mulVec_zero, one_mul] at h1
    have h2 : Matrix.weightedInfNorm η η ≤ 1 := (weightedInfNorm_eta hη).le
    have h3 : |(A *ᵥ η) 0| ≤ 1 * η 0 := (Matrix.abs_le_weightedInfNorm_mul hη.pos _ 0).trans
      (mul_le_mul_of_nonneg_right (h1.trans h2) (hη.nonneg 0))
    have hA0 : (A *ᵥ η) 0 = η 0 + η 1 := by
      simp [A, mulVec, dotProduct, Fin.sum_univ_two]
    rw [hA0, abs_of_pos (add_pos (hη.pos 0) (hη.pos 1)), one_mul] at h3
    linarith [hη.pos 1]

/-- **Converse counterexample for Theorem 4**: for $a \in (0, 1)$, $b \ge 0$, and $A =
\bigl[\begin{smallmatrix}1 & b + 1 \\ 0 & a(b + 1) - b\end{smallmatrix}\bigr]$, the Krasnoselskij
iteration converges for every $\theta \in (0, 1/(b + 1))$ and every initial state $\boldsymbol{x}(0)
\in \mathbb{R}^2$, yet $\boldsymbol{x} \mapsto A\boldsymbol{x}$ is not $(b, 0)$-enriched weakly
contractive with respect to any diagonally weighted $\ell_\infty$ norm. -/
theorem thm_nonlin_bene_converse_counterexample {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : 0 ≤ b) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, b + 1], ![0, a * (b + 1) - b]]
    (∀ θ ∈ Set.Ioo (0 : ℝ) (1 / (b + 1)), ∀ x₀ : Fin 2 → ℝ,
      ∃ xBar ∈ Function.fixedPoints (fun x ↦ A *ᵥ x),
        Tendsto (fun k ↦ (krasnoselskiiAvg θ (fun x ↦ A *ᵥ x))^[k] x₀) atTop (nhds xBar)) ∧
    ¬ ∃ η : Fin 2 → ℝ, IsPositiveVec η ∧
      IsWeightedInfEnrichedWeaklyContractive η b 0 (fun x ↦ A *ᵥ x) := by
  intro A
  have hb1 : 0 < b + 1 := by linarith
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, a]]
  have h_div : krasnoselskiiAvg (1 / (b + 1)) (fun x ↦ A *ᵥ x) = fun x ↦ A₀ *ᵥ x := by
    ext x i; fin_cases i <;> dsimp
    · have hA0 : (A *ᵥ x) 0 = 1 * x 0 + (b + 1) * x 1 := by
        simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      have hA0' : (A₀ *ᵥ x) 0 = 1 * x 0 + 1 * x 1 := by
        simp [A₀, mulVec, dotProduct, Fin.sum_univ_two]
      rw [hA0, hA0']; field_simp [hb1.ne']; ring
    · have hA1 : (A *ᵥ x) 1 = 0 * x 0 + (a * (b + 1) - b) * x 1 := by
        simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      have hA1' : (A₀ *ᵥ x) 1 = 0 * x 0 + a * x 1 := by
        simp [A₀, mulVec, dotProduct, Fin.sum_univ_two]
      rw [hA1, hA1']; field_simp [hb1.ne']; ring
  refine ⟨fun θ hθ x₀ ↦ ?_, fun ⟨η, hη, hA⟩ ↦ ?_⟩
  · set α : ℝ := θ * (b + 1)
    have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨mul_pos hθ.1 hb1, (lt_div_iff₀ hb1).mp hθ.2⟩
    have h_step : ∀ x : Fin 2 → ℝ,
        krasnoselskiiAvg θ (fun y ↦ A *ᵥ y) x =
          (Matrix.of ![![1, α], ![0, 1 - α * (1 - a)]]) *ᵥ x := by
      intro x
      rw [krasnoselskiiAvg_eq_krasnoselskiiAvg_div hb1.ne' (fun y ↦ A *ᵥ y), h_div]
      ext i; fin_cases i
      · simp [krasnoselskiiAvg_apply, A₀, mulVec, dotProduct, Fin.sum_univ_two, α]; ring
      · simp [krasnoselskiiAvg_apply, A₀, mulVec, dotProduct, Fin.sum_univ_two, α]; ring
    set q : ℝ := 1 - α * (1 - a)
    have hq : q ∈ Set.Ioo (0 : ℝ) 1 := by
      have h1a : 0 < 1 - a := sub_pos.mpr ha.2
      have h1a_lt : 1 - a < 1 := by linarith [ha.1]
      refine ⟨?_, ?_⟩
      · dsimp [q]; nlinarith [hα.1, hα.2]
      · dsimp [q]; nlinarith [hα.1]
    have h1q : 0 < 1 - q := sub_pos.mpr hq.2
    have h_iter : ∀ k : ℕ, (krasnoselskiiAvg θ (fun y ↦ A *ᵥ y))^[k] x₀ =
        ![x₀ 0 + α * ((1 - q ^ k) / (1 - q)) * x₀ 1, q ^ k * x₀ 1] := by
      intro k
      induction k with
      | zero => ext i; fin_cases i <;> simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, h_step]
        ext i; fin_cases i <;> dsimp
        · have hrow0 : (Matrix.of ![![1, α], ![0, q]] *ᵥ
              ![x₀ 0 + α * ((1 - q ^ k) / (1 - q)) * x₀ 1, q ^ k * x₀ 1]) 0 =
              1 * (x₀ 0 + α * ((1 - q ^ k) / (1 - q)) * x₀ 1) + α * (q ^ k * x₀ 1) := by
            simp [mulVec, dotProduct, Fin.sum_univ_two]
          change (Matrix.of ![![1, α], ![0, q]] *ᵥ
              ![x₀ 0 + α * ((1 - q ^ k) / (1 - q)) * x₀ 1, q ^ k * x₀ 1]) 0 =
            x₀ 0 + α * ((1 - q ^ (k + 1)) / (1 - q)) * x₀ 1
          rw [hrow0, pow_succ']; field_simp [h1q.ne']; ring
        · have hrow1 : (Matrix.of ![![1, α], ![0, q]] *ᵥ
              ![x₀ 0 + α * ((1 - q ^ k) / (1 - q)) * x₀ 1, q ^ k * x₀ 1]) 1 =
              0 * (x₀ 0 + α * ((1 - q ^ k) / (1 - q)) * x₀ 1) + q * (q ^ k * x₀ 1) := by
            simp [mulVec, dotProduct, Fin.sum_univ_two]
          change (Matrix.of ![![1, α], ![0, q]] *ᵥ
              ![x₀ 0 + α * ((1 - q ^ k) / (1 - q)) * x₀ 1, q ^ k * x₀ 1]) 1 = q ^ (k + 1) * x₀ 1
          rw [hrow1, pow_succ']; ring
    let xBar : Fin 2 → ℝ := ![x₀ 0 + α * (1 / (1 - q)) * x₀ 1, 0]
    refine ⟨xBar, ?_, ?_⟩
    · rw [← fixedPoints_krasnoselskiiAvg (one_div_pos.mpr hb1).ne', Function.mem_fixedPoints_iff,
        h_div]
      ext i; fin_cases i
      · have hα_1q : α / (1 - q) = 1 / (1 - a) := by
          dsimp [q]; field_simp [hα.1.ne', (sub_pos.mpr ha.2).ne']; ring
        simp only [A₀, xBar, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        calc
          1 * (x₀ 0 + α * (1 / (1 - q)) * x₀ 1) + 1 * 0 = x₀ 0 + (α / (1 - q)) * x₀ 1 := by ring
          _ = x₀ 0 + 1 / (1 - a) * x₀ 1 := by rw [hα_1q]
          _ = x₀ 0 + α * (1 / (1 - q)) * x₀ 1 := by rw [← hα_1q]; ring
      · simp [A₀, xBar, mulVec, dotProduct, Fin.sum_univ_two]
    · have hq_pow : Tendsto (fun k : ℕ ↦ q ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2
      simp_rw [h_iter]
      rw [tendsto_pi_nhds]
      intro i; fin_cases i
      · have h1 : Tendsto (fun k ↦ x₀ 0 + α * ((1 - q ^ k) / (1 - q)) * x₀ 1) atTop
            (nhds (x₀ 0 + α * ((1 - 0) / (1 - q)) * x₀ 1)) :=
          tendsto_const_nhds.add
            ((tendsto_const_nhds.mul
              ((tendsto_const_nhds.sub hq_pow).div_const (1 - q))).mul_const _)
        simpa [xBar] using h1
      · simpa [xBar] using hq_pow.mul_const (x₀ 1)
  · have hA₀ : IsWeightedInfWeaklyContractive η (fun x ↦ A₀ *ᵥ x) := by
      have h1 :=
        (isWeightedInfEnrichedWeaklyContractive_iff_isWeightedInfLipschitz_krasnoselskiiAvg
          η hb ⟨le_refl 0, hb1.le⟩ (fun x ↦ A *ᵥ x)).mp hA
      rw [h_div] at h1
      have hsub : 1 - 0 / (b + 1) = (1 : ℝ) := by ring
      rw [hsub] at h1
      exact (isWeightedInfWeaklyContractive_def η _).mpr h1
    exact (exmp_counter ha).2 ⟨η, hη, hA₀⟩

/-- **Proposition 6**: if a linear operator $\boldsymbol{x} \mapsto
A\boldsymbol{x}$ on $\mathbb{R}^n$ is weakly contractive with respect to $\|\cdot\|_{\infty,
[\boldsymbol{\eta}]^{-1}}$ for some $\boldsymbol{\eta} \in \mathbb{R}^n_+$, then:
1. $A$ is power-bounded ($\exists C > 0,\, \forall k \in \mathbb{N},\, \forall \boldsymbol{x} \in
   \mathbb{R}^n,\, \|A^k \boldsymbol{x}\|_\infty \le C \|\boldsymbol{x}\|_\infty$),
2. every complex eigenvalue $\mu \in \mathbb{C}$ of $A$ satisfies $|\mu| \le 1$, and
3. every eigenvalue $\mu \in \mathbb{C}$ of $A$ on the unit circle $|\mu| = 1$ is semi-simple
   ($\ker(A - \mu I)^2 = \ker(A - \mu I)$). -/
theorem prop_suff_eigenvalues {n : ℕ} {η : Fin n → ℝ} (hη : IsPositiveVec η)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWeightedInfWeaklyContractive η (fun x ↦ A *ᵥ x)) :
    (∃ C > 0, ∀ (k : ℕ) (x : Fin n → ℝ), ‖(A ^ k) *ᵥ x‖ ≤ C * ‖x‖) ∧
    (∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → A.map Complex.ofReal *ᵥ v = μ • v → ‖μ‖ ≤ 1) ∧
    (∀ (μ : ℂ) (v : Fin n → ℂ), ‖μ‖ = 1 →
      ((A.map Complex.ofReal - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ 2) *ᵥ v = 0 →
        (A.map Complex.ofReal - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v = 0) := by
  have h_step_w : ∀ x : Fin n → ℝ,
      Matrix.weightedInfNorm η (A *ᵥ x) ≤ Matrix.weightedInfNorm η x := by
    intro x
    have h1 := ((isWeightedInfLipschitz_def η 1 _).mp
      ((isWeightedInfWeaklyContractive_def η _).mp hA)).2 x 0
    simpa only [sub_zero, Matrix.mulVec_zero, one_mul] using h1
  have h_pow_w : ∀ (k : ℕ) (x : Fin n → ℝ),
      Matrix.weightedInfNorm η ((A ^ k) *ᵥ x) ≤ Matrix.weightedInfNorm η x := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (h_step_w _).trans ih
  have h_pb : ∃ C > 0, ∀ (k : ℕ) (x : Fin n → ℝ), ‖(A ^ k) *ᵥ x‖ ≤ C * ‖x‖ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1, zero_lt_one, fun k x ↦ ?_⟩
      have hx0 : x = 0 := Subsingleton.elim x 0
      simp [hx0]
    · have : NeZero n := ⟨hn.ne'⟩
      let η_min : ℝ := Finset.univ.inf' Finset.univ_nonempty η
      let η_max : ℝ := Finset.univ.sup' Finset.univ_nonempty η
      have hη_min_pos : 0 < η_min := by
        rw [Finset.lt_inf'_iff]; intro i _; exact hη.pos i
      have hη_max_pos : 0 < η_max :=
        (hη.pos 0).trans_le (Finset.le_sup' η (Finset.mem_univ 0))
      refine ⟨η_max / η_min, div_pos hη_max_pos hη_min_pos, fun k x ↦ ?_⟩
      have hw_le : Matrix.weightedInfNorm η x ≤ η_min⁻¹ * ‖x‖ := by
        rw [weightedInfNorm_le_iff_mul hη (by positivity)]
        intro i
        have h1 : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
        have h2 : η_min ≤ η i := Finset.inf'_le η (Finset.mem_univ i)
        calc
          |x i| ≤ ‖x‖ * 1 := by linarith
          _ = ‖x‖ * (η_min⁻¹ * η_min) := by rw [inv_mul_cancel₀ hη_min_pos.ne']
          _ ≤ ‖x‖ * (η_min⁻¹ * η i) := by gcongr
          _ = η_min⁻¹ * ‖x‖ * η i := by ring
      have h_norm_le :
          ‖(A ^ k) *ᵥ x‖ ≤ η_max * Matrix.weightedInfNorm η ((A ^ k) *ᵥ x) := by
        rw [pi_norm_le_iff_of_nonneg
          (mul_nonneg hη_max_pos.le (Matrix.weightedInfNorm_nonneg η _))]
        intro i
        rw [Real.norm_eq_abs]
        have h1 := Matrix.abs_le_weightedInfNorm_mul hη.pos ((A ^ k) *ᵥ x) i
        have h2 : η i ≤ η_max := Finset.le_sup' η (Finset.mem_univ i)
        calc
          |((A ^ k) *ᵥ x) i| ≤ Matrix.weightedInfNorm η ((A ^ k) *ᵥ x) * η i := h1
          _ ≤ Matrix.weightedInfNorm η ((A ^ k) *ᵥ x) * η_max :=
              mul_le_mul_of_nonneg_left h2 (Matrix.weightedInfNorm_nonneg η _)
          _ = η_max * Matrix.weightedInfNorm η ((A ^ k) *ᵥ x) := mul_comm _ _
      calc
        ‖(A ^ k) *ᵥ x‖ ≤ η_max * Matrix.weightedInfNorm η ((A ^ k) *ᵥ x) := h_norm_le
        _ ≤ η_max * Matrix.weightedInfNorm η x := mul_le_mul_of_nonneg_left (h_pow_w k x)
            hη_max_pos.le
        _ ≤ η_max * (η_min⁻¹ * ‖x‖) := mul_le_mul_of_nonneg_left hw_le hη_max_pos.le
        _ = (η_max / η_min) * ‖x‖ := by rw [div_eq_mul_inv, mul_assoc]
  obtain ⟨C, hC_pos, hC_le⟩ := h_pb
  let A_ℂ : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
  have hA_ℂ_pow : ∀ k : ℕ, A_ℂ ^ k = (A ^ k).map Complex.ofReal := by
    intro k
    induction k with
    | zero => ext i j; by_cases hij : i = j <;> simp [A_ℂ, hij]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext i j
      simp [A_ℂ, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have h_pb_ℂ : ∀ (k : ℕ) (v : Fin n → ℂ), ‖(A_ℂ ^ k) *ᵥ v‖ ≤ (2 * C) * ‖v‖ := by
    intro k v
    let v_re : Fin n → ℝ := fun i ↦ (v i).re
    let v_im : Fin n → ℝ := fun i ↦ (v i).im
    have hv_re : ‖v_re‖ ≤ ‖v‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
      intro i
      exact (Complex.abs_re_le_norm (v i)).trans (norm_le_pi_norm v i)
    have hv_im : ‖v_im‖ ≤ ‖v‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
      intro i
      exact (Complex.abs_im_le_norm (v i)).trans (norm_le_pi_norm v i)
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hsplit : ((A_ℂ ^ k) *ᵥ v) i =
        (((A ^ k) *ᵥ v_re) i : ℂ) + Complex.I * (((A ^ k) *ᵥ v_im) i : ℂ) := by
      rw [hA_ℂ_pow k]
      simp only [Matrix.map_apply, mulVec, dotProduct, v_re, v_im, Complex.ofReal_sum,
        Complex.ofReal_mul]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hreim : ((v j).re : ℂ) + ((v j).im : ℂ) * Complex.I = v j := Complex.re_add_im (v j)
      calc
        ((A ^ k) i j : ℂ) * v j
          = ((A ^ k) i j : ℂ) * (((v j).re : ℂ) + ((v j).im : ℂ) * Complex.I) := by rw [hreim]
        _ = ((A ^ k) i j : ℂ) * ((v j).re : ℂ) +
              Complex.I * (((A ^ k) i j : ℂ) * ((v j).im : ℂ)) := by ring
    rw [hsplit]
    calc
      ‖(((A ^ k) *ᵥ v_re) i : ℂ) + Complex.I * (((A ^ k) *ᵥ v_im) i : ℂ)‖
        ≤ ‖(((A ^ k) *ᵥ v_re) i : ℂ)‖ + ‖Complex.I * (((A ^ k) *ᵥ v_im) i : ℂ)‖ :=
          norm_add_le _ _
      _ = |((A ^ k) *ᵥ v_re) i| + |((A ^ k) *ᵥ v_im) i| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖(A ^ k) *ᵥ v_re‖ + ‖(A ^ k) *ᵥ v_im‖ :=
          add_le_add (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ((A ^ k) *ᵥ v_re) i)
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ((A ^ k) *ᵥ v_im) i)
      _ ≤ C * ‖v_re‖ + C * ‖v_im‖ := add_le_add (hC_le k v_re) (hC_le k v_im)
      _ ≤ C * ‖v‖ + C * ‖v‖ := by gcongr
      _ = (2 * C) * ‖v‖ := by ring
  refine ⟨⟨C, hC_pos, hC_le⟩, fun μ v hv0 hAv ↦ ?_, fun μ v hμ1 hAv2 ↦ ?_⟩
  · by_contra hgt; push Not at hgt
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have ht_top : Tendsto (fun k : ℕ ↦ ‖μ‖ ^ k * ‖v‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const hv_pos
    obtain ⟨k, hk⟩ := (tendsto_atTop.mp ht_top ((2 * C) * ‖v‖ + 1)).exists
    have hpow : ‖μ‖ ^ k * ‖v‖ ≤ (2 * C) * ‖v‖ := by
      have h1 := h_pb_ℂ k v
      rwa [matrix_pow_mulVec_of_eigenvector A_ℂ hAv k, norm_smul, norm_pow] at h1
    linarith
  · set w : Fin n → ℂ := (A_ℂ - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v
    by_contra hw0
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    obtain ⟨k, hk⟩ := exists_nat_gt (((2 * C + 1) * ‖v‖) / ‖w‖)
    have hk_bound : (2 * C + 1) * ‖v‖ < ((k + 1 : ℕ) : ℝ) * ‖w‖ := by
      have h1 : (2 * C + 1) * ‖v‖ < (k : ℝ) * ‖w‖ := (div_lt_iff₀ hw_pos).mp hk
      push_cast; linarith
    have h_exp := matrix_pow_mulVec_of_genEigenvector_two A_ℂ hAv2 k
    have h_term : ((k + 1 : ℕ) : ℂ) • (μ ^ k • w) =
        (A_ℂ ^ (k + 1)) *ᵥ v - μ ^ (k + 1) • v := by
      rw [h_exp]; abel
    have h_upper : ((k + 1 : ℕ) : ℝ) * ‖w‖ ≤ (2 * C + 1) * ‖v‖ := by
      calc
        ((k + 1 : ℕ) : ℝ) * ‖w‖
          = ‖((k + 1 : ℕ) : ℂ) • (μ ^ k • w)‖ := by
              rw [norm_smul, norm_smul, RCLike.norm_natCast, norm_pow, hμ1, one_pow, one_mul]
        _ = ‖(A_ℂ ^ (k + 1)) *ᵥ v - μ ^ (k + 1) • v‖ := by rw [h_term]
        _ ≤ ‖(A_ℂ ^ (k + 1)) *ᵥ v‖ + ‖μ ^ (k + 1) • v‖ := norm_sub_le _ _
        _ ≤ (2 * C) * ‖v‖ + 1 * ‖v‖ := by
              rw [norm_smul, norm_pow, hμ1, one_pow]
              exact add_le_add (h_pb_ℂ (k + 1) v) le_rfl
        _ = (2 * C + 1) * ‖v‖ := by ring
    linarith

/-- **Proposition 6 (failure of the converse)**: having all eigenvalues in
the closed unit disk with unit-circle eigenvalues semi-simple does not imply weak contractivity with
respect to any diagonally weighted $\ell_\infty$ norm, as witnessed by `exmp_counter` for any
$a \in (0, 1)$. -/
theorem prop_suff_converse_counterexample {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, a]]
    (∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → A.map Complex.ofReal *ᵥ v = μ • v → ‖μ‖ ≤ 1) ∧
    (∀ (μ : ℂ) (v : Fin 2 → ℂ), ‖μ‖ = 1 →
      ((A.map Complex.ofReal - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2) *ᵥ v = 0 →
        (A.map Complex.ofReal - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v = 0) ∧
    ¬ ∃ η : Fin 2 → ℝ, IsPositiveVec η ∧ IsWeightedInfWeaklyContractive η (fun x ↦ A *ᵥ x) := by
  intro A
  refine ⟨fun μ v hv0 hAv ↦ ?_, fun μ v hμ1 hAv2 ↦ ?_, (exmp_counter ha).2⟩
  · have h0 : v 0 + v 1 = μ * v 0 := by
      simpa [A, mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hAv 0
    have h1 : (a : ℂ) * v 1 = μ * v 1 := by
      simpa [A, mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hAv 1
    by_cases hv1 : v 1 = 0
    · have hv0' : v 0 ≠ 0 := by
        intro h; apply hv0; ext i; fin_cases i <;> assumption
      have hμ : μ = 1 := mul_right_cancel₀ hv0' (by linear_combination -h0 + hv1)
      simp [hμ]
    · have hμ : μ = (a : ℂ) := mul_right_cancel₀ hv1 (by linear_combination -h1)
      rw [hμ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha.1]
      exact ha.2.le
  · set M : Matrix (Fin 2) (Fin 2) ℂ :=
      A.map Complex.ofReal - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have hM_row0 : ∀ w : Fin 2 → ℂ, (M *ᵥ w) 0 = (1 - μ) * w 0 + w 1 := fun w ↦ by
      simp [M, A, mulVec, dotProduct, Fin.sum_univ_two]
    have hM_row1 : ∀ w : Fin 2 → ℂ, (M *ᵥ w) 1 = ((a : ℂ) - μ) * w 1 := fun w ↦ by
      simp [M, A, mulVec, dotProduct, Fin.sum_univ_two]
    have ha_ne : (a : ℂ) - μ ≠ 0 := by
      intro h0
      have hnorm : ‖(a : ℂ)‖ = ‖μ‖ := congrArg norm (sub_eq_zero.mp h0)
      rw [hμ1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha.1] at hnorm
      linarith [ha.2]
    have hM2_1 : ((M ^ 2) *ᵥ v) 1 = 0 := congr_fun hAv2 1
    rw [sq, ← Matrix.mulVec_mulVec, hM_row1, hM_row1, ← mul_assoc, ← sq] at hM2_1
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hM2_1).resolve_left (pow_ne_zero 2 ha_ne)
    have hM2_0 : ((M ^ 2) *ᵥ v) 0 = 0 := congr_fun hAv2 0
    rw [sq, ← Matrix.mulVec_mulVec, hM_row0, hM_row0, hM_row1, hv1, mul_zero, add_zero, add_zero,
      ← mul_assoc, ← sq] at hM2_0
    have h1μ : (1 - μ) * v 0 = 0 := by
      rw [sq, mul_assoc] at hM2_0
      rcases mul_eq_zero.mp hM2_0 with h1 | h1
      · rw [h1, zero_mul]
      · exact h1
    ext i; fin_cases i <;> dsimp
    · rw [hM_row0, hv1, add_zero, h1μ]
    · rw [hM_row1, hv1, mul_zero]

/-! ### 3. Section 3.C: Example 2 -/

/-- **Example 2**: for the $4 \times 4$ matrix
$A = \frac{1}{2}\bigl[\begin{smallmatrix}-3 & 0 & 1 & -3 \\ 3 & -15 & -12 & -1 \\ 2 & -1 & -5 & -5
\\ -2 & 0 & -1 & -6\end{smallmatrix}\bigr]$ and weight vector $\boldsymbol{\eta} = [9/100, 1,
22/100, 7/100]^\top \in \mathbb{R}^4_+$, we have $\mathrm{diagL}(-\mathsf{A}) = 15/2$,
$\mathrm{diagL}(\mathsf{I} - \mathsf{A}) = 17/2$, $\boldsymbol{x} \mapsto A\boldsymbol{x}$ is
$(4, 0)$-enriched weakly contractive, and $\boldsymbol{x} \mapsto \boldsymbol{x} - A\boldsymbol{x}$
is monotone with respect to $\|\cdot\|_{\infty, [\boldsymbol{\eta}]^{-1}}$. Furthermore,
$\mathsf{A}$ has unique fixed point $\boldsymbol{0}$, and the Krasnoselskij iteration converges to
$\boldsymbol{0}$ for every $\theta \in (0, 1/5)$, strictly extending the monotonicity range
$(0, 2/17)$. -/
theorem exmp_largerss :
    let A : Matrix (Fin 4) (Fin 4) ℝ :=
      (1 / 2 : ℝ) • Matrix.of
        ![![-3, 0, 1, -3],
          ![3, -15, -12, -1],
          ![2, -1, -5, -5],
          ![-2, 0, -1, -6]]
    let η : Fin 4 → ℝ := ![9 / 100, 1, 22 / 100, 7 / 100]
    IsPositiveVec η ∧
      diagL (fun x ↦ -(A *ᵥ x)) = 15 / 2 ∧
      diagL (fun x ↦ x - A *ᵥ x) = 17 / 2 ∧
      IsWeightedInfEnrichedWeaklyContractive η 4 0 (fun x ↦ A *ᵥ x) ∧
      IsWeightedInfMonotone η (fun x ↦ x - A *ᵥ x) ∧
      Function.fixedPoints (fun x ↦ A *ᵥ x) = {0} ∧
      (2 / 17 : ℝ) < 1 / 5 ∧
      (∀ θ ∈ Set.Ioo (0 : ℝ) (1 / 5), ∀ x₀ : Fin 4 → ℝ,
        Tendsto (fun k ↦ (krasnoselskiiAvg θ (fun x ↦ A *ᵥ x))^[k] x₀) atTop (nhds 0)) ∧
      (∀ θ ∈ Set.Ioo (0 : ℝ) (2 / 17), ∀ x₀ : Fin 4 → ℝ,
        Tendsto (fun k ↦ (krasnoselskiiAvg θ (fun x ↦ A *ᵥ x))^[k] x₀) atTop (nhds 0)) := by
  intro A η
  have hη : IsPositiveVec η :=
    isPositiveVec_iff.mpr fun i ↦ by fin_cases i <;> dsimp [η] <;> norm_num
  let L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hLip : ∃ K, LipschitzWith K (fun x ↦ A *ᵥ x) := ⟨‖L‖₊, L.lipschitzWith⟩
  have hDiff : Differentiable ℝ (fun x ↦ A *ᵥ x) := L.differentiable
  have h_diagL_neg : diagL (fun x ↦ -(A *ᵥ x)) = 15 / 2 := by
    have h_eq : (fun x : Fin 4 → ℝ ↦ -(A *ᵥ x)) = (fun x ↦ (-A) *ᵥ x) := by
      ext x; simp [Matrix.neg_mulVec]
    rw [h_eq, diagL_mulVec_const]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> dsimp [A] <;> norm_num
    · have h1 : (-A) 1 1 = 15 / 2 := by dsimp [A]; norm_num
      exact h1 ▸ Finset.le_sup' (fun i : Fin 4 ↦ (-A) i i) (Finset.mem_univ (1 : Fin 4))
  have h_diagL_sub : diagL (fun x ↦ x - A *ᵥ x) = 17 / 2 := by
    have h_eq : (fun x : Fin 4 → ℝ ↦ x - A *ᵥ x) =
        (fun x ↦ ((1 : Matrix (Fin 4) (Fin 4) ℝ) - A) *ᵥ x) := by
      ext x; simp [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [h_eq, diagL_mulVec_const]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> dsimp [A] <;> norm_num
    · have h1 : ((1 : Matrix (Fin 4) (Fin 4) ℝ) - A) 1 1 = 17 / 2 := by dsimp [A]; norm_num
      exact h1 ▸ Finset.le_sup'
        (fun i : Fin 4 ↦ ((1 : Matrix (Fin 4) (Fin 4) ℝ) - A) i i) (Finset.mem_univ (1 : Fin 4))
  have hEWC : IsWeightedInfEnrichedWeaklyContractive η 4 0 (fun x ↦ A *ᵥ x) := by
    rw [thm_inf_coenex_of_differentiable hη (by norm_num) ⟨le_refl 0, by norm_num⟩ hLip hDiff]
    intro x i
    rw [jacobianMatrix_mulVec_const]
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_four, absMajorant_apply, Matrix.add_apply,
        Matrix.smul_apply, A, η] <;>
      norm_num
  have hMono : IsWeightedInfMonotone η (fun x ↦ x - A *ᵥ x) :=
    (isWeightedInfMonotone_def η _).mpr (thm_mono_ene_mp hη hLip hEWC)
  have hF_strong : IsWeightedInfStronglyMonotone η (1 / 100) (fun x ↦ x - A *ᵥ x) := by
    have hLip_F : ∃ K, LipschitzWith K (fun x : Fin 4 → ℝ ↦ x - A *ᵥ x) :=
      ⟨1 + ‖L‖₊, LipschitzWith.id.sub L.lipschitzWith⟩
    rw [isWeightedInfStronglyMonotone_iff_ae_metzlerMajorant hη (by norm_num) hLip_F]
    refine Eventually.of_forall fun x i ↦ ?_
    have h_eq : (fun y : Fin 4 → ℝ ↦ y - A *ᵥ y) =
        (fun y ↦ ((1 : Matrix (Fin 4) (Fin 4) ℝ) - A) *ᵥ y) := by
      ext y; simp [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [h_eq, jacobianMatrix_mulVec_const]
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_four, metzlerMajorant_apply, Matrix.sub_apply,
        A, η] <;>
      norm_num
  have hEWC_strong :
      IsWeightedInfEnrichedWeaklyContractive η (15 / 2) (1 / 100) (fun x ↦ A *ᵥ x) :=
    thm_mono_ene_mpr_of_neZero hη hLip hF_strong (max_le (by norm_num) h_diagL_neg.le)
  have huniq := (thm_nonlin_bene_part_b hη hEWC_strong (by norm_num)
    (θ := 1 / (15 / 2 + 1)) ⟨by norm_num, le_rfl⟩).1
  have h0_fix : (0 : Fin 4 → ℝ) ∈ Function.fixedPoints (fun x ↦ A *ᵥ x) := by
    simp [Function.IsFixedPt]
  have hfix : Function.fixedPoints (fun x ↦ A *ᵥ x) = {0} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨h0_fix, fun x hx ↦ huniq.unique hx h0_fix⟩
  have h_ne_fix : (Function.fixedPoints (fun x ↦ A *ᵥ x)).Nonempty := ⟨0, h0_fix⟩
  have hconv_ewc : ∀ θ ∈ Set.Ioo (0 : ℝ) (1 / 5), ∀ x₀ : Fin 4 → ℝ,
      Tendsto (fun k ↦ (krasnoselskiiAvg θ (fun x ↦ A *ᵥ x))^[k] x₀) atTop (nhds 0) := by
    intro θ hθ x₀
    have hθ' : θ ∈ Set.Ioo (0 : ℝ) (1 / ((4 : ℝ) + 1)) := by norm_num; exact hθ
    obtain ⟨xBar, hxBar, hlim⟩ := thm_nonlin_bene_part_a hη hEWC h_ne_fix hθ' x₀
    rw [hfix, Set.mem_singleton_iff] at hxBar
    rwa [hxBar] at hlim
  have hEWC_mono :
      IsWeightedInfEnrichedWeaklyContractive η (15 / 2) 0 (fun x ↦ A *ᵥ x) :=
    thm_mono_ene_mpr_of_neZero hη hLip ((isWeightedInfMonotone_def η _).mp hMono)
      (max_le (by norm_num) h_diagL_neg.le)
  have hconv_mono : ∀ θ ∈ Set.Ioo (0 : ℝ) (2 / 17), ∀ x₀ : Fin 4 → ℝ,
      Tendsto (fun k ↦ (krasnoselskiiAvg θ (fun x ↦ A *ᵥ x))^[k] x₀) atTop (nhds 0) := by
    intro θ hθ x₀
    have hθ' : θ ∈ Set.Ioo (0 : ℝ) (1 / ((15 / 2 : ℝ) + 1)) := by norm_num; exact hθ
    obtain ⟨xBar, hxBar, hlim⟩ := thm_nonlin_bene_part_a hη hEWC_mono h_ne_fix hθ' x₀
    rw [hfix, Set.mem_singleton_iff] at hxBar
    rwa [hxBar] at hlim
  exact ⟨hη, h_diagL_neg, h_diagL_sub, hEWC, hMono, hfix, by norm_num, hconv_ewc, hconv_mono⟩

end Papers.arxiv_2506_17990
