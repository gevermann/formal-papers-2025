module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Alcala, Yat Tin Chow, Mahesh Sunkula,
   "Stochastic Moving Anchor Algorithms and a Popov's Scheme with Moving Anchor",
   arXiv:2506.07290, https://arxiv.org/abs/2506.07290. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07290.StepSizeAnalysis
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Stochastic Oracle Model, Variance Bounds, and Filtration for Stochastic EAG-V

This module formalizes the finite-sum stochastic oracle model (Conditions 1–3), the a priori
variance upper bound, the stochastic moving-anchor extra-anchored gradient (EAG-V) trajectory,
the natural filtration `ℱ^k` of i.i.d. uniform index triples, and conditional expectation
evaluation along `ℱ^k` from Section 4 of Alcala, Chow, and Sunkula, *Stochastic Moving Anchor
Algorithms and a Popov's Scheme with Moving Anchor* (`arXiv:2506.07290v1`), using standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2506_07290.StochasticOracle`: unbiased `N`-component stochastic oracle family
  `G_i : H → H` (`i : Fin N`) with local and uniform condition bounds `C_G : H → ℝ`,
  `C_G_bar : ℝ`, `K_G_bar = N * C_G_bar`, and component Lipschitz constants `R_i` satisfying
  Conditions 1–3 of Section 4 (`R = √(∑ i, R_i)`).
- `Papers.arxiv_2506_07290.StochasticOracle.norm_comp_sub_sq_le`: squared componentwise
  Lipschitz bound `‖G_i z₁ - G_i z₂‖^2 ≤ R_i^2 * ‖z₁ - z₂‖^2`.
- `Papers.arxiv_2506_07290.oracleVar`, `Papers.arxiv_2506_07290.oracleVar_le`: componentwise
  variance `(1 / N) ∑ i, ‖G_i z - G z‖^2` and the variance upper bound
  `oracleVar O z ≤ (O.C_G z - 1) * ‖O.G z‖^2`.
- `Papers.arxiv_2506_07290.stochEagvHalf`, `Papers.arxiv_2506_07290.stochEagvNext`,
  `Papers.arxiv_2506_07290.stochEagvAnchorNext`, `Papers.arxiv_2506_07290.stochEagvIter`,
  `Papers.arxiv_2506_07290.stochEagvIterHalf`: stochastic moving-anchor EAG-V half-step,
  full iterate, moving anchor update, and trajectory `(z^k, z̄^k)`.
- `Papers.arxiv_2506_07290.stochEagvFiltration`, `Papers.arxiv_2506_07290.IsIIDUniformTriples`,
  `Papers.arxiv_2506_07290.condExp_comp_stochEagvIter_idx`: Definition 4.5 natural filtration
  `ℱ^k = σ(idx 0, ..., idx (k - 1))`, i.i.d. uniform random triples `(i_k^1, i_k^2, i_k^3)` on
  `Fin N`, and conditional expectation evaluation along `ℱ^k`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2506_07290

/-! ### Stochastic oracle model (Conditions 1–3 and variance bound) -/

section StochasticOracle

/-- Unbiased `N`-component stochastic oracle family on a real inner product space `H`, modeling
Conditions 1–3 of Section 4:
- `G` is monotone on `Set.univ` and `R`-Lipschitz with `0 < R`;
- `(1 / N) ∑ i, comp i z = G z` (Condition 1);
- `(1 / N) ∑ i, ‖comp i z‖^2 ≤ C_G z * ‖G z‖^2` with `1 ≤ C_G z ≤ C_G_bar ≤ N`, and uniform
  condition constant `K_G_bar = N * C_G_bar` (Condition 2);
- each component `comp i` is `R_i`-Lipschitz with `R = √(∑ i, R_i)` (Condition 3). -/
structure StochasticOracle (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) where
  /-- Exact operator `G : H → H`. -/
  G : H → H
  /-- Component stochastic operators `G_i : H → H` for `i : Fin N`. -/
  comp : Fin N → H → H
  /-- Uniform Lipschitz constant `R` of `G`. -/
  R : ℝ
  /-- Component Lipschitz bounds `R_i`. -/
  compLip : Fin N → ℝ
  /-- Local condition function `C_G(z)`. -/
  C_G : H → ℝ
  /-- Uniform upper bound `C_G_bar` on `C_G(z)`. -/
  C_G_bar : ℝ
  /-- Positivity `0 < N` of the component count. -/
  hN_pos : 0 < N
  /-- Positivity `0 < R` of the Lipschitz constant. -/
  hR_pos : 0 < R
  /-- Monotonicity of `G` on the entire space. -/
  hmono : GameTheory.IsMonotoneOperatorOn Set.univ G
  /-- `R`-Lipschitz continuity of `G`. -/
  hlip : ∀ z₁ z₂ : H, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖
  /-- Unbiasedness: empirical average of components equals `G` (Condition 1). -/
  hunbiased : ∀ z : H, ((N : ℝ)⁻¹ • ∑ i : Fin N, comp i z) = G z
  /-- Nonnegativity of local condition numbers `1 ≤ C_G z`. -/
  hCG_ge_one : ∀ z : H, 1 ≤ C_G z
  /-- Upper bound `C_G z ≤ C_G_bar`. -/
  hCG_le_bar : ∀ z : H, C_G z ≤ C_G_bar
  /-- Uniform dimension cap `C_G_bar ≤ N`. -/
  hCG_bar_le_N : C_G_bar ≤ (N : ℝ)
  /-- Second-moment condition bound `(1 / N) ∑ i, ‖G_i z‖^2 ≤ C_G z * ‖G z‖^2` (Condition 2). -/
  hsecond_moment : ∀ z : H, ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖comp i z‖ ^ 2) ≤ C_G z * ‖G z‖ ^ 2
  /-- Nonnegativity of component Lipschitz constants `R_i`. -/
  hcompLip_nonneg : ∀ i : Fin N, 0 ≤ compLip i
  /-- Component `R_i`-Lipschitz continuity (Condition 3). -/
  hcomp_lip : ∀ (i : Fin N) (z₁ z₂ : H), ‖comp i z₁ - comp i z₂‖ ≤ compLip i * ‖z₁ - z₂‖
  /-- Relation `R = √(∑ i, R_i)` (Condition 3). -/
  hR_eq_sqrt : R = Real.sqrt (∑ i : Fin N, compLip i)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-- Uniform condition constant `K_G_bar = N * C_G_bar` (Section 4). -/
def StochasticOracle.K_G_bar (O : StochasticOracle H N) : ℝ :=
  (N : ℝ) * O.C_G_bar

/-- Definitional unfolding of `StochasticOracle.K_G_bar`. -/
@[simp, grind =]
theorem StochasticOracle.K_G_bar_def (O : StochasticOracle H N) :
    O.K_G_bar = (N : ℝ) * O.C_G_bar := by
  rfl

/-- Lower bound `1 ≤ C_G_bar` for any `StochasticOracle` (from `1 ≤ C_G 0 ≤ C_G_bar`). -/
theorem StochasticOracle.one_le_C_G_bar (O : StochasticOracle H N) : 1 ≤ O.C_G_bar :=
  (O.hCG_ge_one 0).trans (O.hCG_le_bar 0)

/-- Bounds `1 ≤ K_G_bar ≤ N^2` for any `StochasticOracle`. -/
theorem StochasticOracle.one_le_K_G_bar (O : StochasticOracle H N) : 1 ≤ O.K_G_bar := by
  rw [O.K_G_bar_def]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast O.hN_pos
  nlinarith [O.one_le_C_G_bar]

/-- Upper bound `K_G_bar ≤ N^2` for any `StochasticOracle`. -/
theorem StochasticOracle.K_G_bar_le_sq (O : StochasticOracle H N) :
    O.K_G_bar ≤ (N : ℝ) ^ 2 := by
  rw [O.K_G_bar_def]
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith [O.hCG_bar_le_N]

/-- Pointwise sum form `∑ i, comp i z = N • G z` of unbiasedness. -/
theorem StochasticOracle.sum_comp_eq (O : StochasticOracle H N) (z : H) :
    (∑ i : Fin N, O.comp i z) = (N : ℝ) • O.G z := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr O.hN_pos.ne'
  have h := congrArg ((N : ℝ) • ·) (O.hunbiased z)
  rwa [smul_smul, mul_inv_cancel₀ hN, one_smul] at h

/-- Pointwise variance `Var(z) = (1 / N) ∑ i, ‖G_i(z) - G(z)‖^2`. -/
def oracleVar (O : StochasticOracle H N) (z : H) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ‖O.comp i z - O.G z‖ ^ 2

/-- Definitional unfolding of `oracleVar`. -/
@[simp, grind =]
theorem oracleVar_def (O : StochasticOracle H N) (z : H) :
    oracleVar O z = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖O.comp i z - O.G z‖ ^ 2 := by
  rfl

/-- Nonnegativity `0 ≤ oracleVar O z` for every `z`. -/
theorem oracleVar_nonneg (O : StochasticOracle H N) (z : H) : 0 ≤ oracleVar O z := by
  rw [oracleVar_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Variance expansion `Var(z) = (1 / N) ∑ i, ‖G_i z‖^2 - ‖G z‖^2`. -/
theorem oracleVar_eq_avg_sq_sub (O : StochasticOracle H N) (z : H) :
    oracleVar O z = ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖O.comp i z‖ ^ 2) - ‖O.G z‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr O.hN_pos.ne'
  have hsum :
      (∑ i : Fin N, ‖O.comp i z - O.G z‖ ^ 2) =
        (∑ i : Fin N, ‖O.comp i z‖ ^ 2) - (N : ℝ) * ‖O.G z‖ ^ 2 := by
    have hexp :
        (∑ i : Fin N, ‖O.comp i z - O.G z‖ ^ 2) =
          ∑ i : Fin N, (‖O.comp i z‖ ^ 2 - 2 * inner ℝ (O.comp i z) (O.G z) + ‖O.G z‖ ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact norm_sub_sq_real (O.comp i z) (O.G z)
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hinner :
        (∑ i : Fin N, 2 * inner ℝ (O.comp i z) (O.G z)) = 2 * ((N : ℝ) * ‖O.G z‖ ^ 2) := by
      rw [← Finset.mul_sum, ← sum_inner, O.sum_comp_eq, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    rw [hinner]
    ring
  rw [oracleVar_def, hsum, mul_sub]
  field_simp

/-- Average squared norm identity `(1 / N) ∑ i, ‖G_i z‖^2 = ‖G z‖^2 + Var(z)`. -/
theorem StochasticOracle.avg_comp_sq_eq (O : StochasticOracle H N) (z : H) :
    ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖O.comp i z‖ ^ 2) = ‖O.G z‖ ^ 2 + oracleVar O z := by
  linarith [oracleVar_eq_avg_sq_sub O z]

/-- **A priori variance bound**: `Var(z) ≤ (C_G z - 1) * ‖G z‖^2`. -/
theorem oracleVar_le (O : StochasticOracle H N) (z : H) :
    oracleVar O z ≤ (O.C_G z - 1) * ‖O.G z‖ ^ 2 := by
  rw [oracleVar_eq_avg_sq_sub]
  linarith [O.hsecond_moment z]

/-- Uniform variance bound `Var(z) ≤ (C_G_bar - 1) * ‖G z‖^2`. -/
theorem oracleVar_le_bar (O : StochasticOracle H N) (z : H) :
    oracleVar O z ≤ (O.C_G_bar - 1) * ‖O.G z‖ ^ 2 := by
  refine (oracleVar_le O z).trans ?_
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right (O.hCG_le_bar z) 1) (sq_nonneg _)

/-- Boundedness of each component `G_i` relative to `‖G‖` when `C_G ≤ N`:
`‖G_i z‖^2 ≤ N * C_G z * ‖G z‖^2`. -/
theorem StochasticOracle.norm_comp_sq_le (O : StochasticOracle H N) (i : Fin N) (z : H) :
    ‖O.comp i z‖ ^ 2 ≤ (N : ℝ) * O.C_G z * ‖O.G z‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr O.hN_pos
  have hterm :
      ‖O.comp i z‖ ^ 2 ≤ ∑ j : Fin N, ‖O.comp j z‖ ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin N ↦ ‖O.comp j z‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hsum : ∑ j : Fin N, ‖O.comp j z‖ ^ 2 ≤ (N : ℝ) * (O.C_G z * ‖O.G z‖ ^ 2) := by
    have hsm := O.hsecond_moment z
    rwa [inv_mul_le_iff₀ hN_pos] at hsm
  linarith

/-- Squared componentwise Lipschitz bound `‖G_i z₁ - G_i z₂‖^2 ≤ R_i^2 * ‖z₁ - z₂‖^2`
(Condition 3). -/
theorem StochasticOracle.norm_comp_sub_sq_le (O : StochasticOracle H N) (i : Fin N)
    (z₁ z₂ : H) :
    ‖O.comp i z₁ - O.comp i z₂‖ ^ 2 ≤ O.compLip i ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
  have h1 := O.hcomp_lip i z₁ z₂
  have h2 := O.hcompLip_nonneg i
  have h3 := norm_nonneg (O.comp i z₁ - O.comp i z₂)
  have h4 := norm_nonneg (z₁ - z₂)
  nlinarith [mul_nonneg h2 h4]

end StochasticOracle

/-! ### Stochastic moving-anchor EAG-V algorithm and natural filtration -/

section Algorithm

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-- Single stochastic EAG-V half-step `z^{k+1/2} = z + β (z̄ - z) - α * G_{i₁}(z)`. -/
def stochEagvHalf (Gcomp : Fin N → H → H) (α β : ℝ) (z zBar : H) (i₁ : Fin N) : H :=
  z + β • (zBar - z) - α • Gcomp i₁ z

/-- Definitional unfolding of `stochEagvHalf`. -/
@[simp, grind =]
theorem stochEagvHalf_def (Gcomp : Fin N → H → H) (α β : ℝ) (z zBar : H) (i₁ : Fin N) :
    stochEagvHalf Gcomp α β z zBar i₁ = z + β • (zBar - z) - α • Gcomp i₁ z := by
  rfl

/-- Single stochastic EAG-V full iterate `z^{k+1} = z + β (z̄ - z) - α * G_{i₂}(z^{k+1/2})`. -/
def stochEagvNext (Gcomp : Fin N → H → H) (α β : ℝ) (z zBar : H) (i₁ i₂ : Fin N) : H :=
  z + β • (zBar - z) - α • Gcomp i₂ (stochEagvHalf Gcomp α β z zBar i₁)

/-- Definitional unfolding of `stochEagvNext`. -/
@[simp, grind =]
theorem stochEagvNext_def (Gcomp : Fin N → H → H) (α β : ℝ) (z zBar : H) (i₁ i₂ : Fin N) :
    stochEagvNext Gcomp α β z zBar i₁ i₂ =
      z + β • (zBar - z) - α • Gcomp i₂ (stochEagvHalf Gcomp α β z zBar i₁) := by
  rfl

/-- Single stochastic moving-anchor update `z̄^{k+1} = z̄ + γ * G_{i₃}(z^{k+1})`. -/
def stochEagvAnchorNext (Gcomp : Fin N → H → H) (γ : ℝ) (zBar zNext : H) (i₃ : Fin N) : H :=
  zBar + γ • Gcomp i₃ zNext

/-- Definitional unfolding of `stochEagvAnchorNext`. -/
@[simp, grind =]
theorem stochEagvAnchorNext_def (Gcomp : Fin N → H → H) (γ : ℝ) (zBar zNext : H) (i₃ : Fin N) :
    stochEagvAnchorNext Gcomp γ zBar zNext i₃ = zBar + γ • Gcomp i₃ zNext := by
  rfl

/-- Full stochastic moving-anchor EAG-V trajectory `(z^k(ω), z̄^k(ω))` driven by an index-triple
process `idx : ℕ → Ω → Fin N × Fin N × Fin N`. -/
def stochEagvIter (Gcomp : Fin N → H → H) (α β γ : ℕ → ℝ) (z₀ zBar₀ : H)
    (idx : ℕ → Ω → Fin N × Fin N × Fin N) : ℕ → Ω → H × H
  | 0, _ => (z₀, zBar₀)
  | k + 1, ω =>
      let st := stochEagvIter Gcomp α β γ z₀ zBar₀ idx k ω
      let t := idx k ω
      let zNext := stochEagvNext Gcomp (α k) (β k) st.1 st.2 t.1 t.2.1
      let zBarNext := stochEagvAnchorNext Gcomp (γ k) st.2 zNext t.2.2
      (zNext, zBarNext)

/-- Zero-step unfolding of `stochEagvIter`. -/
@[simp, grind =]
theorem stochEagvIter_zero (Gcomp : Fin N → H → H) (α β γ : ℕ → ℝ) (z₀ zBar₀ : H)
    (idx : ℕ → Ω → Fin N × Fin N × Fin N) (ω : Ω) :
    stochEagvIter Gcomp α β γ z₀ zBar₀ idx 0 ω = (z₀, zBar₀) := by
  rfl

/-- Successor unfolding of `stochEagvIter`. -/
@[simp, grind =]
theorem stochEagvIter_succ (Gcomp : Fin N → H → H) (α β γ : ℕ → ℝ) (z₀ zBar₀ : H)
    (idx : ℕ → Ω → Fin N × Fin N × Fin N) (k : ℕ) (ω : Ω) :
    stochEagvIter Gcomp α β γ z₀ zBar₀ idx (k + 1) ω =
      let st := stochEagvIter Gcomp α β γ z₀ zBar₀ idx k ω
      let t := idx k ω
      let zNext := stochEagvNext Gcomp (α k) (β k) st.1 st.2 t.1 t.2.1
      (zNext, stochEagvAnchorNext Gcomp (γ k) st.2 zNext t.2.2) := by
  rfl

/-- Extrapolated half-iterate `z^{k+1/2}(ω)` along `stochEagvIter`. -/
def stochEagvIterHalf (Gcomp : Fin N → H → H) (α β γ : ℕ → ℝ) (z₀ zBar₀ : H)
    (idx : ℕ → Ω → Fin N × Fin N × Fin N) (k : ℕ) (ω : Ω) : H :=
  let st := stochEagvIter Gcomp α β γ z₀ zBar₀ idx k ω
  stochEagvHalf Gcomp (α k) (β k) st.1 st.2 (idx k ω).1

/-- Definitional unfolding of `stochEagvIterHalf`. -/
@[simp, grind =]
theorem stochEagvIterHalf_def (Gcomp : Fin N → H → H) (α β γ : ℕ → ℝ) (z₀ zBar₀ : H)
    (idx : ℕ → Ω → Fin N × Fin N × Fin N) (k : ℕ) (ω : Ω) :
    stochEagvIterHalf Gcomp α β γ z₀ zBar₀ idx k ω =
      stochEagvHalf Gcomp (α k) (β k)
        (stochEagvIter Gcomp α β γ z₀ zBar₀ idx k ω).1
        (stochEagvIter Gcomp α β γ z₀ zBar₀ idx k ω).2
        (idx k ω).1 := by
  rfl

/-- Natural filtration `ℱ^k = σ(idx 0, ..., idx (k - 1))` (shifted so `ℱ^0 = ⊥` captures
deterministic initialization `(z^0, z̄^0)` and `(z^k, z̄^k)` is `ℱ^k`-measurable while
`idx k` is independent of `ℱ^k`). -/
def stochEagvFiltration (idx : ℕ → Ω → Fin N × Fin N × Fin N)
    (hmeas : ∀ k, Measurable (idx k)) : Filtration ℕ mΩ where
  seq k := ⨆ j < k, MeasurableSpace.comap (idx j) inferInstance
  mono' _ _ hmn := biSup_mono fun _ hj ↦ lt_of_lt_of_le hj hmn
  le' _ := iSup₂_le fun j _ ↦ (hmeas j).comap_le

/-- Definitional unfolding of `stochEagvFiltration`. -/
@[simp, grind =]
theorem stochEagvFiltration_apply (idx : ℕ → Ω → Fin N × Fin N × Fin N)
    (hmeas : ∀ k, Measurable (idx k)) (k : ℕ) :
    (stochEagvFiltration idx hmeas) k = ⨆ j < k, MeasurableSpace.comap (idx j) inferInstance := by
  rfl

/-- Unfolding of `(stochEagvFiltration idx hmeas) 0 = ⊥`. -/
theorem stochEagvFiltration_zero (idx : ℕ → Ω → Fin N × Fin N × Fin N)
    (hmeas : ∀ k, Measurable (idx k)) :
    (stochEagvFiltration idx hmeas) 0 = ⊥ := by
  simp [stochEagvFiltration]

/-- When `idx` is an independent sequence of random triples, `idx k` is independent of `ℱ^k`. -/
theorem indep_idx_stochEagvFiltration {μ : Measure Ω}
    (idx : ℕ → Ω → Fin N × Fin N × Fin N) (hmeas : ∀ k, Measurable (idx k))
    (hindep : iIndepFun idx μ) (k : ℕ) :
    Indep (MeasurableSpace.comap (idx k) inferInstance) (stochEagvFiltration idx hmeas k) μ := by
  have hsub :
      (MeasurableSpace.comap (idx k) inferInstance) =
        ⨆ j ∈ ({k} : Set ℕ), MeasurableSpace.comap (idx j) inferInstance := by
    rw [_root_.iSup_singleton]
  have hfilt :
      stochEagvFiltration idx hmeas k =
        ⨆ j ∈ {j : ℕ | j < k}, MeasurableSpace.comap (idx j) inferInstance := by
    rfl
  rw [hsub, hfilt]
  exact indep_iSup_of_disjoint (fun j ↦ (hmeas j).comap_le) hindep (by simp)

/-- Preimages of any set under `ω ↦ φ (fun j ↦ idx j.1 ω)` are measurable with respect to
`(stochEagvFiltration idx hmeas) k`. -/
private lemma measurableSet_preimage_comp_pi_lt {β : Type*}
    (idx : ℕ → Ω → Fin N × Fin N × Fin N) (hmeas : ∀ k, Measurable (idx k)) (k : ℕ)
    (φ : (Fin k → Fin N × Fin N × Fin N) → β) (s : Set β) :
    MeasurableSet[(stochEagvFiltration idx hmeas) k]
      ((fun ω ↦ φ (fun j ↦ idx j.1 ω)) ⁻¹' s) := by
  have hpre :
      (fun ω ↦ φ (fun j ↦ idx j.1 ω)) ⁻¹' s =
        ⋃ t ∈ {t : Fin k → Fin N × Fin N × Fin N | φ t ∈ s},
          ⋂ j : Fin k, (idx j.1) ⁻¹' {t j} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_iInter,
      Set.mem_singleton_iff]
    constructor
    · intro hω
      exact ⟨fun j ↦ idx j.1 ω, hω, fun _ ↦ rfl⟩
    · rintro ⟨t, ht, hω⟩
      have heq : (fun j : Fin k ↦ idx j.1 ω) = t := funext hω
      rwa [heq]
  rw [hpre]
  refine MeasurableSet.biUnion (Set.to_countable _) fun t _ ↦ ?_
  refine MeasurableSet.iInter fun j ↦ ?_
  have hle : MeasurableSpace.comap (idx j.1) inferInstance ≤
      stochEagvFiltration idx hmeas k :=
    le_iSup₂_of_le j.1 j.2 le_rfl
  exact hle _ ⟨{t j}, MeasurableSet.singleton _, rfl⟩

/-- Any function factoring through `(idx 0 ω, ..., idx (k - 1) ω)` is strongly measurable w.r.t.
`(stochEagvFiltration idx hmeas) k` (for any topological target, without requiring second
countability or Borel measurability on `H`) and takes values in a finite set. -/
private lemma stronglyMeasurable_comp_pi_lt {β : Type*} [TopologicalSpace β]
    (idx : ℕ → Ω → Fin N × Fin N × Fin N) (hmeas : ∀ k, Measurable (idx k)) (k : ℕ)
    (φ : (Fin k → Fin N × Fin N × Fin N) → β) :
    StronglyMeasurable[(stochEagvFiltration idx hmeas) k] (fun ω ↦ φ (fun j ↦ idx j.1 ω)) := by
  let f_sf : @SimpleFunc Ω ((stochEagvFiltration idx hmeas) k) β :=
    @SimpleFunc.mk Ω ((stochEagvFiltration idx hmeas) k) β
      (fun ω ↦ φ (fun j ↦ idx j.1 ω))
      (fun x ↦ measurableSet_preimage_comp_pi_lt idx hmeas k φ {x})
      ((Set.finite_range φ).subset (by rintro _ ⟨ω, rfl⟩; exact ⟨fun j ↦ idx j.1 ω, rfl⟩))
  exact @SimpleFunc.stronglyMeasurable Ω β ((stochEagvFiltration idx hmeas) k) _ f_sf

/-- Deterministic evaluation of `stochEagvIter` from a finite history `t : Fin k → ...`. -/
private def stochEagvHist (Gcomp : Fin N → H → H) (α β γ : ℕ → ℝ) (z₀ zBar₀ : H) :
    ∀ k : ℕ, (Fin k → Fin N × Fin N × Fin N) → H × H
  | 0, _ => (z₀, zBar₀)
  | k + 1, t =>
      let st := stochEagvHist Gcomp α β γ z₀ zBar₀ k (fun j ↦ t j.castSucc)
      let tk := t (Fin.last k)
      let zNext := stochEagvNext Gcomp (α k) (β k) st.1 st.2 tk.1 tk.2.1
      (zNext, stochEagvAnchorNext Gcomp (γ k) st.2 zNext tk.2.2)

private lemma stochEagvIter_eq_hist (Gcomp : Fin N → H → H) (α β γ : ℕ → ℝ) (z₀ zBar₀ : H)
    (idx : ℕ → Ω → Fin N × Fin N × Fin N) (k : ℕ) (ω : Ω) :
    stochEagvIter Gcomp α β γ z₀ zBar₀ idx k ω =
      stochEagvHist Gcomp α β γ z₀ zBar₀ k (fun j ↦ idx j.1 ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [stochEagvIter_succ, stochEagvHist, Fin.val_castSucc, Fin.val_last]
    rw [ih]

/-- Any observable `f : H × H → β` applied to `stochEagvIter ... k ω` factors through the finite
history `Fin k → Fin N × Fin N × Fin N`, hence is strongly measurable w.r.t. `ℱ^k` and bounded. -/
theorem stronglyMeasurable_comp_stochEagvIter {β : Type*} [TopologicalSpace β]
    (Gcomp : Fin N → H → H) (α β_seq γ : ℕ → ℝ) (z₀ zBar₀ : H)
    (idx : ℕ → Ω → Fin N × Fin N × Fin N) (hmeas : ∀ k, Measurable (idx k))
    (k : ℕ) (f : H × H → β) :
    StronglyMeasurable[(stochEagvFiltration idx hmeas) k]
      (fun ω ↦ f (stochEagvIter Gcomp α β_seq γ z₀ zBar₀ idx k ω)) := by
  have heq :
      (fun ω ↦ f (stochEagvIter Gcomp α β_seq γ z₀ zBar₀ idx k ω)) =
        fun ω ↦ f (stochEagvHist Gcomp α β_seq γ z₀ zBar₀ k (fun j ↦ idx j.1 ω)) := by
    ext ω
    rw [stochEagvIter_eq_hist]
  rw [heq]
  exact stronglyMeasurable_comp_pi_lt idx hmeas k
    (fun t ↦ f (stochEagvHist Gcomp α β_seq γ z₀ zBar₀ k t))

/-- Any real-valued observable `f : H × H → ℝ` applied to `stochEagvIter ... k ω` is integrable
on any finite measure space (since it is strongly measurable and takes finitely many values). -/
theorem integrable_comp_stochEagvIter {μ : Measure Ω} [IsFiniteMeasure μ]
    (Gcomp : Fin N → H → H) (α β γ : ℕ → ℝ) (z₀ zBar₀ : H)
    (idx : ℕ → Ω → Fin N × Fin N × Fin N) (hmeas : ∀ k, Measurable (idx k))
    (k : ℕ) (f : H × H → ℝ) :
    Integrable (fun ω ↦ f (stochEagvIter Gcomp α β γ z₀ zBar₀ idx k ω)) μ := by
  let φ : (Fin k → Fin N × Fin N × Fin N) → ℝ := fun t ↦
    f (stochEagvHist Gcomp α β γ z₀ zBar₀ k t)
  have hsm : StronglyMeasurable (fun ω ↦ f (stochEagvIter Gcomp α β γ z₀ zBar₀ idx k ω)) :=
    (stronglyMeasurable_comp_stochEagvIter Gcomp α β γ z₀ zBar₀ idx hmeas k f).mono
      ((stochEagvFiltration idx hmeas).le k)
  let C : ℝ := ∑ t : Fin k → Fin N × Fin N × Fin N, |φ t|
  refine Integrable.of_bound hsm.aestronglyMeasurable C (ae_of_all μ fun ω ↦ ?_)
  rw [stochEagvIter_eq_hist]
  change |φ (fun j ↦ idx j.1 ω)| ≤ ∑ t : Fin k → Fin N × Fin N × Fin N, |φ t|
  exact Finset.single_le_sum (f := fun t ↦ |φ t|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)

/-- Any observable `f : (H × H) → (Fin N × Fin N × Fin N) → ℝ` applied to `(stochEagvIter k, idx k)`
is integrable on any finite measure space. -/
theorem integrable_comp_stochEagvIter_idx {μ : Measure Ω} [IsFiniteMeasure μ]
    (Gcomp : Fin N → H → H) (α β γ : ℕ → ℝ) (z₀ zBar₀ : H)
    (idx : ℕ → Ω → Fin N × Fin N × Fin N) (hmeas : ∀ k, Measurable (idx k))
    (k : ℕ) (f : H × H → (Fin N × Fin N × Fin N) → ℝ) :
    Integrable (fun ω ↦ f (stochEagvIter Gcomp α β γ z₀ zBar₀ idx k ω) (idx k ω)) μ := by
  let φ : (Fin (k + 1) → Fin N × Fin N × Fin N) → ℝ := fun t ↦
    f (stochEagvHist Gcomp α β γ z₀ zBar₀ k (fun j ↦ t j.castSucc)) (t (Fin.last k))
  have heq :
      (fun ω ↦ f (stochEagvIter Gcomp α β γ z₀ zBar₀ idx k ω) (idx k ω)) =
        fun ω ↦ φ (fun j ↦ idx j.1 ω) := by
    ext ω
    dsimp only [φ]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [stochEagvIter_eq_hist]
  rw [heq]
  have hsm : StronglyMeasurable (fun ω ↦ φ (fun j ↦ idx j.1 ω)) :=
    (stronglyMeasurable_comp_pi_lt idx hmeas (k + 1) φ).mono
      ((stochEagvFiltration idx hmeas).le (k + 1))
  let C : ℝ := ∑ t : Fin (k + 1) → Fin N × Fin N × Fin N, |φ t|
  refine Integrable.of_bound hsm.aestronglyMeasurable C (ae_of_all μ fun ω ↦ ?_)
  change |φ (fun j ↦ idx j.1 ω)| ≤ ∑ t : Fin (k + 1) → Fin N × Fin N × Fin N, |φ t|
  exact Finset.single_le_sum (f := fun t ↦ |φ t|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ (fun j : Fin (k + 1) ↦ idx j.1 ω))

/-- Predicate expressing that `idx : ℕ → Ω → Fin N × Fin N × Fin N` is an i.i.d. sequence of
uniform triples on `Fin N × Fin N × Fin N` (each marginal `idx k` pushes `μ` to
`uniformOn Set.univ`, and `iIndepFun idx μ`). -/
structure IsIIDUniformTriples (idx : ℕ → Ω → Fin N × Fin N × Fin N) (μ : Measure Ω) : Prop where
  /-- Measurability of every triple `idx k`. -/
  measurable : ∀ k, Measurable (idx k)
  /-- Mutual independence of the sequence of triples `(idx k)_{k ∈ ℕ}`. -/
  iIndep : iIndepFun idx μ
  /-- Uniform distribution on `Fin N × Fin N × Fin N` for every `k`. -/
  map_eq_uniformOn : ∀ k, μ.map (idx k) = uniformOn (Set.univ : Set (Fin N × Fin N × Fin N))

/-- Integration against `uniformOn Set.univ` on `Fin N × Fin N × Fin N` equals the uniform average
over all `N^3` triples. -/
private lemma integral_uniformOn_triples (hN : 0 < N)
    (g : Fin N × Fin N × Fin N → ℝ) :
    ∫ t, g t ∂(uniformOn (Set.univ : Set (Fin N × Fin N × Fin N))) =
      ((N : ℝ) ^ 3)⁻¹ * ∑ t : Fin N × Fin N × Fin N, g t := by
  have : Nonempty (Fin N × Fin N × Fin N) := ⟨⟨0, hN⟩, ⟨0, hN⟩, ⟨0, hN⟩⟩
  rw [integral_fintype Integrable.of_finite]
  have hsmul :
      (∑ x : Fin N × Fin N × Fin N,
        (uniformOn (Set.univ : Set (Fin N × Fin N × Fin N))).real {x} • g x) =
        ∑ x : Fin N × Fin N × Fin N, ((N : ℝ) ^ 3)⁻¹ * g x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Measure.real_def, uniformOn_univ, Measure.count_singleton' (MeasurableSet.singleton x),
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    have hpow : (((N * (N * N) : ℕ) : ℝ)) = (N : ℝ) ^ 3 := by push_cast; ring
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, hpow,
      one_div, smul_eq_mul]
  rw [hsmul, Finset.mul_sum]

/-- Key conditional expectation identity for any observable `f : (H × H) → (Fin N × Fin N × Fin N)
→ ℝ` along `stochEagvIter` under `IsIIDUniformTriples`:
`μ[fun ω ↦ f (st k ω) (idx k ω) | ℱ k] =ᵐ[μ] fun ω ↦ (N^3)⁻¹ ∑ t, f (st k ω) t`. -/
theorem condExp_comp_stochEagvIter_idx {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hN : 0 < N) (Gcomp : Fin N → H → H) (α β γ : ℕ → ℝ) (z₀ zBar₀ : H)
    {idx : ℕ → Ω → Fin N × Fin N × Fin N} (hidx : IsIIDUniformTriples idx μ) (k : ℕ)
    (f : H × H → (Fin N × Fin N × Fin N) → ℝ) :
    μ[(fun ω ↦ f (stochEagvIter Gcomp α β γ z₀ zBar₀ idx k ω) (idx k ω)) |
        stochEagvFiltration idx hidx.measurable k] =ᵐ[μ]
      fun ω ↦ ((N : ℝ) ^ 3)⁻¹ *
        ∑ t : Fin N × Fin N × Fin N, f (stochEagvIter Gcomp α β γ z₀ zBar₀ idx k ω) t := by
  let mF := stochEagvFiltration idx hidx.measurable
  let st : Ω → H × H := stochEagvIter Gcomp α β γ z₀ zBar₀ idx k
  have hdecomp :
      (fun ω ↦ f (st ω) (idx k ω)) =
        ∑ t : Fin N × Fin N × Fin N,
          fun ω ↦ (Set.indicator {ω' | idx k ω' = t} (fun _ ↦ (1 : ℝ)) ω) * f (st ω) t := by
    ext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (idx k ω)]
    · simp
    · intro t _ hne
      simp [Set.indicator_of_notMem, hne.symm]
    · simp
  have hint_term : ∀ t : Fin N × Fin N × Fin N,
      Integrable (fun ω ↦
        (Set.indicator {ω' | idx k ω' = t} (fun _ ↦ (1 : ℝ)) ω) * f (st ω) t) μ := by
    intro t
    have hind : (fun ω ↦
        (Set.indicator {ω' | idx k ω' = t} (fun _ ↦ (1 : ℝ)) ω) * f (st ω) t) =
        {ω' | idx k ω' = t}.indicator (fun ω ↦ f (st ω) t) := by
      ext ω
      by_cases hω : idx k ω = t <;> simp [hω]
    rw [hind]
    exact (integrable_comp_stochEagvIter Gcomp α β γ z₀ zBar₀ idx hidx.measurable k
      (fun p ↦ f p t)).indicator ((hidx.measurable k) (measurableSet_singleton t))
  have hcond_sum :
      μ[(fun ω ↦ f (st ω) (idx k ω)) | mF k] =ᵐ[μ]
        ∑ t : Fin N × Fin N × Fin N,
          μ[(fun ω ↦ (Set.indicator {ω' | idx k ω' = t} (fun _ ↦ (1 : ℝ)) ω) * f (st ω) t) |
            mF k] := by
    rw [hdecomp]
    exact condExp_finsetSum (fun t _ ↦ hint_term t) (mF k)
  have hcond_term : ∀ t : Fin N × Fin N × Fin N,
      μ[(fun ω ↦ (Set.indicator {ω' | idx k ω' = t} (fun _ ↦ (1 : ℝ)) ω) * f (st ω) t) | mF k]
        =ᵐ[μ] fun ω ↦ ((N : ℝ) ^ 3)⁻¹ * f (st ω) t := by
    intro t
    have hsm_f : StronglyMeasurable[mF k] (fun ω ↦ f (st ω) t) :=
      stronglyMeasurable_comp_stochEagvIter Gcomp α β γ z₀ zBar₀ idx hidx.measurable k
        (fun p ↦ f p t)
    have hsm_ind :
        StronglyMeasurable[MeasurableSpace.comap (idx k) inferInstance]
          (fun ω ↦ Set.indicator {ω' | idx k ω' = t} (fun _ ↦ (1 : ℝ)) ω) := by
      refine stronglyMeasurable_const.indicator ?_
      exact ⟨{t}, MeasurableSet.singleton t, rfl⟩
    have hind_ind :
        Indep (MeasurableSpace.comap (idx k) inferInstance) (mF k) μ :=
      indep_idx_stochEagvFiltration idx hidx.measurable hidx.iIndep k
    have hpull :
        μ[(fun ω ↦ (Set.indicator {ω' | idx k ω' = t} (fun _ ↦ (1 : ℝ)) ω) * f (st ω) t) | mF k]
          =ᵐ[μ]
        (μ[fun ω ↦ Set.indicator {ω' | idx k ω' = t} (fun _ ↦ (1 : ℝ)) ω | mF k]) *
          (fun ω ↦ f (st ω) t) :=
      condExp_mul_of_stronglyMeasurable_right hsm_f (hint_term t)
        ((integrable_const (1 : ℝ)).indicator ((hidx.measurable k) (measurableSet_singleton t)))
    have hind_const :
        μ[fun ω ↦ Set.indicator {ω' | idx k ω' = t} (fun _ ↦ (1 : ℝ)) ω | mF k] =ᵐ[μ]
          fun _ ↦ ∫ ω, Set.indicator {ω' | idx k ω' = t} (fun _ ↦ (1 : ℝ)) ω ∂μ :=
      condExp_indep_eq (hidx.measurable k).comap_le (mF.le k) hsm_ind hind_ind
    have hint_val :
        (∫ ω, Set.indicator {ω' | idx k ω' = t} (fun _ ↦ (1 : ℝ)) ω ∂μ) = ((N : ℝ) ^ 3)⁻¹ := by
      have hmeas_t : MeasurableSet {ω' | idx k ω' = t} :=
        (hidx.measurable k) (measurableSet_singleton t)
      have hset :
          (∫ ω, Set.indicator {ω' | idx k ω' = t} (fun _ ↦ (1 : ℝ)) ω ∂μ) =
            μ.real {ω' | idx k ω' = t} := by
        rw [integral_indicator hmeas_t, setIntegral_const, smul_eq_mul, mul_one]
      have hmap :
          μ.real {ω' | idx k ω' = t} = (μ.map (idx k)).real {t} := by
        have hpre : {ω' | idx k ω' = t} = idx k ⁻¹' {t} := rfl
        rw [Measure.real_def, Measure.real_def, hpre,
          Measure.map_apply (hidx.measurable k) (MeasurableSet.singleton t)]
      rw [hset, hmap, hidx.map_eq_uniformOn]
      have hsing := integral_uniformOn_triples hN (fun s : Fin N × Fin N × Fin N ↦
        if s = t then (1 : ℝ) else 0)
      have h1 :
          ∫ s, (if s = t then (1 : ℝ) else 0)
              ∂(uniformOn (Set.univ : Set (Fin N × Fin N × Fin N))) =
            (uniformOn (Set.univ : Set (Fin N × Fin N × Fin N))).real {t} := by
        have hfn : (fun s : Fin N × Fin N × Fin N ↦ if s = t then (1 : ℝ) else 0) =
            Set.indicator {t} (fun _ ↦ (1 : ℝ)) := by
          ext s; by_cases hs : s = t <;> simp [hs]
        rw [hfn, integral_indicator (MeasurableSet.singleton t), setIntegral_const,
          smul_eq_mul, mul_one]
      rw [← h1, hsing]
      simp [Finset.sum_ite_eq']
    filter_upwards [hpull, hind_const] with ω hω₁ hω₂
    simp only [Pi.mul_apply] at hω₁
    rw [hω₁, hω₂, hint_val]
  have hall : ∀ᵐ ω ∂μ, ∀ t : Fin N × Fin N × Fin N,
      μ[(fun ω ↦ (Set.indicator {ω' | idx k ω' = t} (fun _ ↦ (1 : ℝ)) ω) * f (st ω) t) | mF k] ω =
        ((N : ℝ) ^ 3)⁻¹ * f (st ω) t :=
    ae_all_iff.mpr hcond_term
  filter_upwards [hcond_sum, hall] with ω hω_sum hω_all
  rw [hω_sum]
  simp only [Finset.sum_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ hω_all t

end Algorithm

end Papers.arxiv_2506_07290
