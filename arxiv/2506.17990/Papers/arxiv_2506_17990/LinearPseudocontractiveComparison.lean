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

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2506_17990.KrasnoselskijIteration
public import Papers.arxiv_2506_17990.LinearSpectralStability
public import Papers.arxiv_2506_17990.NormsAndMajorants

import Mathlib.Topology.Sequences

/-!
# Linear Operators: Comparison with Strict Pseudocontractivity in Weighted $\ell_2$ Norms

This module formalizes Proposition 5 in Section 3.B (The special case of
linear operators: A comparison with strict pseudocontractivity) of Deplano, Grammatico, and
Franceschelli, *Non-Euclidean Enriched Contraction Theory for Monotone Operators and Monotone
Dynamical Systems* (`arXiv:2506.17990v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), reusing `krasnoselskiiAvg`, `Function.fixedPoints`, and
`Matrix.weightedNorm (Pᵀ * P)`.

## Main declarations

- **Proposition 5**:
  `prop_belgio_forward`, `prop_belgio_iff`, `prop_belgio_converse_counterexample`,
  `prop_belgio_nonvacuous_fin_two`.

## Source correspondence

- Section 3.B:
  - Proposition 5: `prop_belgio_forward`, `prop_belgio_iff`,
    `prop_belgio_converse_counterexample`, `prop_belgio_nonvacuous_fin_two`

## Formalization Notes

- In Proposition 5, existence of $P \succ 0$ making
  $\boldsymbol{x} \mapsto A\boldsymbol{x}$ $(b, 0)$-enriched weakly contractive with respect to
  $\|\cdot\|_{2, P}$ unconditionally implies convergence of the Krasnoselskij iteration for all
  $\theta \in (0, 1/(b + 1))$ (`prop_belgio_forward`), and the converse holds whenever every
  eigenvalue $\mu \in \mathbb{C}$ of $B = (bI + A)/(b + 1)$ on the unit circle $|\mu| = 1$ is
  semi-simple (`prop_belgio_iff`). Without unit-circle semi-simplicity at $\mu \ne 1$, the
  converse fails on $\mathbb{R}^2$ for $b = 0$ and $A = \bigl[\begin{smallmatrix}-1 & 1 \\ 0 &
  -1\end{smallmatrix}\bigr]$ (`prop_belgio_converse_counterexample`), where $(1 - \theta)I +
  \theta A$ has spectral radius $|1 - 2\theta| < 1$ for every $\theta \in (0, 1)$ so every
  trajectory converges to $\boldsymbol{0}$, yet $\|A^k \boldsymbol{e}_2\|_2 \to \infty$ rules out
  any weighted $\ell_2$ norm $\|\cdot\|_{2, P}$.
-/

public section

noncomputable section

open Filter Matrix Metric Set
open scoped Matrix Topology RealInnerProductSpace

namespace Papers.arxiv_2506_17990

/-! ### 1. Section 3.B: Linear Operators in Weighted $\ell_2$ Norms -/

/-- Helper lemma: for any matrix $A$ and $b \ge 0$, setting $B = \frac{1}{b + 1}(b I + A)$
identifies the Krasnoselskij operator $\mathsf{A}_{1/(b+1)}$ with $\boldsymbol{x} \mapsto
B \boldsymbol{x}$. -/
private theorem krasnoselskiiAvg_mulVec_div {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {b : ℝ} (hb : 0 ≤ b) (x : n → ℝ) :
    krasnoselskiiAvg (1 / (b + 1)) (fun y ↦ A *ᵥ y) x =
      ((1 / (b + 1)) • (b • (1 : Matrix n n ℝ) + A)) *ᵥ x := by
  have hb1 : b + 1 ≠ 0 := by linarith
  simp only [krasnoselskiiAvg_apply, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    smul_add, smul_smul]
  congr 1
  congr 1
  field_simp [hb1]; ring

/-- Helper lemma: for $P \in \mathbb{R}^{n \times n}$ and $b \ge 0$, $\boldsymbol{x} \mapsto A
\boldsymbol{x}$ is $(b, 0)$-enriched weakly contractive with respect to $\|\cdot\|_{2, P}$ if and
only if $\|\boldsymbol{P} B \boldsymbol{x}\|_2 \le \|\boldsymbol{P} \boldsymbol{x}\|_2$ for all
$\boldsymbol{x} \in \mathbb{R}^n$, where $B = \frac{1}{b + 1}(b I + A)$. -/
private theorem isWeightedL2EnrichedWeaklyContractive_mulVec_iff {n : Type*} [Fintype n]
    [DecidableEq n] (P A : Matrix n n ℝ) {b : ℝ} (hb : 0 ≤ b) :
    IsWeightedL2EnrichedWeaklyContractive P b 0 (fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)) ↔
      ∀ x : n → ℝ,
        Matrix.weightedNorm (Pᵀ * P)
            (WithLp.toLp 2 (((1 / (b + 1)) • (b • (1 : Matrix n n ℝ) + A)) *ᵥ x)) ≤
          Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 x) := by
  have hb1 : 0 < b + 1 := by linarith
  have hc0 : (0 : ℝ) ∈ Set.Icc 0 (b + 1) := ⟨le_refl 0, hb1.le⟩
  simp only [isWeightedL2EnrichedWeaklyContractive_def, hb, hc0, sub_zero, true_and]
  constructor
  · intro h x
    have h1 := h (WithLp.toLp 2 x) 0
    simp only [sub_zero, WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero] at h1
    have hsmul : Matrix.weightedNorm (Pᵀ * P)
        (WithLp.toLp 2 (((1 / (b + 1)) • (b • (1 : Matrix n n ℝ) + A)) *ᵥ x)) =
        (1 / (b + 1)) * Matrix.weightedNorm (Pᵀ * P)
          (b • WithLp.toLp 2 x + WithLp.toLp 2 (A *ᵥ x)) := by
      have heq : WithLp.toLp 2 (((1 / (b + 1)) • (b • (1 : Matrix n n ℝ) + A)) *ᵥ x) =
          (1 / (b + 1)) • (b • WithLp.toLp 2 x + WithLp.toLp 2 (A *ᵥ x)) := by
        ext i; simp [Matrix.smul_mulVec, Matrix.add_mulVec]
      rw [heq, Matrix.weightedNorm_smul, abs_of_pos (one_div_pos.mpr hb1)]
    rw [hsmul]
    calc
      (1 / (b + 1)) * Matrix.weightedNorm (Pᵀ * P)
          (b • WithLp.toLp 2 x + WithLp.toLp 2 (A *ᵥ x))
        ≤ (1 / (b + 1)) * ((b + 1) * Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 x)) :=
          mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hb1.le)
      _ = Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 x) := by
          rw [← mul_assoc, one_div_mul_cancel hb1.ne', one_mul]
  · intro h x y
    have hxy := h (x.ofLp - y.ofLp)
    have hsub : b • (x - y) + (WithLp.toLp 2 (A *ᵥ x.ofLp) - WithLp.toLp 2 (A *ᵥ y.ofLp)) =
        (b + 1) • WithLp.toLp 2 (((1 / (b + 1)) • (b • (1 : Matrix n n ℝ) + A)) *ᵥ
          (x.ofLp - y.ofLp)) := by
      ext i
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_sub]
      field_simp [hb1.ne']; ring
    rw [hsub, Matrix.weightedNorm_smul, abs_of_pos hb1]
    exact mul_le_mul_of_nonneg_left hxy hb1.le

/-- **Proposition 5 (forward direction)**: if $P \in \mathbb{R}^{n \times
n}$ is positive definite and $\boldsymbol{x} \mapsto A\boldsymbol{x}$ is $(b, 0)$-enriched weakly
contractive with respect to $\|\cdot\|_{2, P}$ ($b \ge 0$), then for every $\theta \in (0, 1/(b +
1))$ and every $\boldsymbol{x}(0) \in \mathbb{R}^n$, the Krasnoselskij iteration converges to a
fixed point $\bar{\boldsymbol{x}} \in \mathrm{fix}(\mathsf{A})$. -/
theorem prop_belgio_forward {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {b : ℝ} (hb : 0 ≤ b)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (hA : IsWeightedL2EnrichedWeaklyContractive P b 0 (fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / (b + 1))) (x₀ : Fin n → ℝ) :
    ∃ xBar ∈ Function.fixedPoints (fun x ↦ A *ᵥ x),
      Tendsto (fun k ↦ (krasnoselskiiAvg θ (fun x ↦ A *ᵥ x))^[k] x₀) atTop (nhds xBar) := by
  have hb1 : 0 < b + 1 := by linarith
  let B : Matrix (Fin n) (Fin n) ℝ := (1 / (b + 1)) • (b • (1 : Matrix (Fin n) (Fin n) ℝ) + A)
  have hB_bound := (isWeightedL2EnrichedWeaklyContractive_mulVec_iff P A hb).mp hA
  have hP_unit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have h_wn : ∀ v : Fin n → ℝ,
      ‖WithLp.toLp 2 (P *ᵥ v)‖ = Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 v) := by
    intro v
    rw [Matrix.weightedNorm_eq_norm_toEuclideanLin rfl]
    rfl
  let S_E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ WithLp.toLp 2 (P *ᵥ (B *ᵥ (P⁻¹ *ᵥ z.ofLp)))
  have hS_E_lip : IsOpWeaklyContractive S_E := by
    refine (isOpWeaklyContractive_def S_E).mpr
      ((isOpLipschitz_def 1 S_E).mpr ⟨zero_le_one, fun z₁ z₂ ↦ ?_⟩)
    rw [one_mul]
    let x : Fin n → ℝ := P⁻¹ *ᵥ (z₁ - z₂).ofLp
    have hPx : P *ᵥ x = (z₁ - z₂).ofLp := by
      dsimp [x]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP_unit, Matrix.one_mulVec]
    have hS_diff : S_E z₁ - S_E z₂ = WithLp.toLp 2 (P *ᵥ (B *ᵥ x)) := by
      ext i
      simp [S_E, x, Matrix.mulVec_sub]
    have hz_eq : z₁ - z₂ = WithLp.toLp 2 (P *ᵥ x) := by
      ext i
      exact (congr_fun hPx i).symm
    rw [hS_diff, hz_eq, h_wn (B *ᵥ x), h_wn x]
    exact hB_bound x
  have hS_E_fix : (Function.fixedPoints S_E).Nonempty := by
    refine ⟨0, ?_⟩
    rw [Function.mem_fixedPoints_iff]
    simp [S_E]
  set α : ℝ := θ * (b + 1)
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨mul_pos hθ.1 hb1, (lt_div_iff₀ hb1).mp hθ.2⟩
  let z₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (P *ᵥ x₀)
  obtain ⟨zBar, hzBar, h_tendsto_z⟩ :=
    tendsto_krasnoselskiiAvg_iterate_of_isOpWeaklyContractive hS_E_lip hS_E_fix hα z₀
  let xBar : Fin n → ℝ := P⁻¹ *ᵥ zBar.ofLp
  have hxBar_fix : xBar ∈ Function.fixedPoints (fun x ↦ A *ᵥ x) := by
    rw [Function.mem_fixedPoints_iff]
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ P⁻¹ *ᵥ z.ofLp)
      (Function.mem_fixedPoints_iff.mp hzBar)
    dsimp only [S_E, WithLp.ofLp_toLp] at h1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP_unit, Matrix.one_mulVec] at h1
    change B *ᵥ xBar = xBar at h1
    have h2 : krasnoselskiiAvg (1 / (b + 1)) (fun x ↦ A *ᵥ x) xBar = xBar := by
      rw [krasnoselskiiAvg_mulVec_div A hb]; exact h1
    have hmem : xBar ∈ Function.fixedPoints (krasnoselskiiAvg (1 / (b + 1)) (fun x ↦ A *ᵥ x)) :=
      h2
    rwa [fixedPoints_krasnoselskiiAvg (one_div_pos.mpr hb1).ne'] at hmem
  refine ⟨xBar, hxBar_fix, ?_⟩
  have h_step : ∀ y : Fin n → ℝ,
      krasnoselskiiAvg α S_E (WithLp.toLp 2 (P *ᵥ y)) =
        WithLp.toLp 2 (P *ᵥ krasnoselskiiAvg θ (fun x ↦ A *ᵥ x) y) := by
    intro y
    rw [krasnoselskiiAvg_eq_krasnoselskiiAvg_div hb1.ne' (fun x ↦ A *ᵥ x)]
    have hPy_inv : P⁻¹ *ᵥ (P *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP_unit, Matrix.one_mulVec]
    have hB_y : B *ᵥ y = krasnoselskiiAvg (1 / (b + 1)) (fun x ↦ A *ᵥ x) y :=
      (krasnoselskiiAvg_mulVec_div A hb y).symm
    have hP_comm : P *ᵥ krasnoselskiiAvg (θ * (b + 1))
        (krasnoselskiiAvg (1 / (b + 1)) (fun x ↦ A *ᵥ x)) y =
        krasnoselskiiAvg α (fun _ ↦ P *ᵥ (B *ᵥ y)) (P *ᵥ y) := by
      simp only [krasnoselskiiAvg_apply, hB_y, Matrix.mulVec_add, Matrix.mulVec_smul, α]
    ext i
    have h1 : (krasnoselskiiAvg α S_E (WithLp.toLp 2 (P *ᵥ y))).ofLp =
        krasnoselskiiAvg α (fun _ ↦ P *ᵥ (B *ᵥ y)) (P *ᵥ y) := by
      simp only [S_E, krasnoselskiiAvg_apply, WithLp.ofLp_add, WithLp.ofLp_smul, hPy_inv]
    rw [WithLp.ofLp_toLp]
    simp only [h1, hP_comm]
  have h_iter : ∀ k : ℕ,
      (krasnoselskiiAvg α S_E)^[k] z₀ =
        WithLp.toLp 2 (P *ᵥ (krasnoselskiiAvg θ (fun x ↦ A *ᵥ x))^[k] x₀) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h_step]
  simp_rw [h_iter] at h_tendsto_z
  let L_inv : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ P⁻¹ *ᵥ z.ofLp
        map_add' := fun z₁ z₂ ↦ by simp [Matrix.mulVec_add]
        map_smul' := fun c z ↦ by simp [Matrix.mulVec_smul] }
  have h_comp := L_inv.continuous.continuousAt.tendsto.comp h_tendsto_z
  have h_simp : ∀ k : ℕ,
      L_inv (WithLp.toLp 2 (P *ᵥ (krasnoselskiiAvg θ (fun x ↦ A *ᵥ x))^[k] x₀)) =
        (krasnoselskiiAvg θ (fun x ↦ A *ᵥ x))^[k] x₀ := by
    intro k
    change P⁻¹ *ᵥ (P *ᵥ (krasnoselskiiAvg θ (fun x ↦ A *ᵥ x))^[k] x₀) = _
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP_unit, Matrix.one_mulVec]
  have h_lim_eq : L_inv zBar = xBar := rfl
  rw [h_lim_eq] at h_comp
  exact h_comp.congr fun k ↦ h_simp k

/-- Helper: power-vector identity for an eigenvector $M \boldsymbol{v} = \mu \boldsymbol{v}$. -/
private theorem matrix_pow_mulVec_of_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (M : Matrix n n R) {v : n → R} {μ : R}
    (hv : M *ᵥ v = μ • v) (k : ℕ) : (M ^ k) *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

/-- **Proposition 5 (equivalence under unit-circle semi-simplicity)**:
for $A \in \mathbb{R}^{n \times n}$ and $b \ge 0$, let $B = \frac{1}{b + 1}(b I + A)$. Whenever
every eigenvalue $\mu \in \mathbb{C}$ of $B$ on the unit circle $|\mu| = 1$ is semi-simple,
existence of $P \succ 0$ making $\boldsymbol{x} \mapsto A\boldsymbol{x}$ $(b, 0)$-enriched weakly
contractive with respect to $\|\cdot\|_{2, P}$ is equivalent to convergence of the Krasnoselskij
iteration for every $\theta \in (0, 1/(b + 1))$ and every initial state $\boldsymbol{x}(0) \in
\mathbb{R}^n$. -/
theorem prop_belgio_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hss : let B := (1 / (b + 1)) • (b • (1 : Matrix (Fin n) (Fin n) ℝ) + A)
      ∀ (μ : ℂ) (v : Fin n → ℂ), ‖μ‖ = 1 →
        ((B.map Complex.ofReal - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ 2) *ᵥ v = 0 →
          (B.map Complex.ofReal - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v = 0) :
    (∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧
      IsWeightedL2EnrichedWeaklyContractive P b 0 (fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp))) ↔
    (∀ θ ∈ Set.Ioo (0 : ℝ) (1 / (b + 1)), ∀ x₀ : Fin n → ℝ,
      ∃ xBar ∈ Function.fixedPoints (fun x ↦ A *ᵥ x),
        Tendsto (fun k ↦ (krasnoselskiiAvg θ (fun x ↦ A *ᵥ x))^[k] x₀) atTop (nhds xBar)) := by
  refine ⟨fun ⟨P, hP, hA⟩ θ hθ x₀ ↦ prop_belgio_forward A hb P hP hA hθ x₀, fun hconv ↦ ?_⟩
  have hb1 : 0 < b + 1 := by linarith
  let B : Matrix (Fin n) (Fin n) ℝ := (1 / (b + 1)) • (b • (1 : Matrix (Fin n) (Fin n) ℝ) + A)
  let B_ℂ : Matrix (Fin n) (Fin n) ℂ := B.map Complex.ofReal
  have heig : ∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → B_ℂ *ᵥ v = μ • v → ‖μ‖ ≤ 1 := by
    intro μ v hv0 hBv
    have h_alpha : ∀ α : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 → ‖(1 - α : ℂ) + (α : ℂ) * μ‖ ≤ 1 := by
      intro α hα
      set θ : ℝ := α / (b + 1)
      have hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / (b + 1)) :=
        ⟨div_pos hα.1 hb1, (div_lt_div_iff_of_pos_right hb1).mpr hα.2⟩
      let M_α : Matrix (Fin n) (Fin n) ℝ := (1 - α) • (1 : Matrix (Fin n) (Fin n) ℝ) + α • B
      have hM_step : ∀ x : Fin n → ℝ, krasnoselskiiAvg θ (fun y ↦ A *ᵥ y) x = M_α *ᵥ x := by
        intro x
        rw [krasnoselskiiAvg_eq_krasnoselskiiAvg_div hb1.ne' (fun y ↦ A *ᵥ y),
          krasnoselskiiAvg_apply, krasnoselskiiAvg_mulVec_div A hb]
        have hα_eq : θ * (b + 1) = α := div_mul_cancel₀ α hb1.ne'
        rw [hα_eq]
        dsimp only [M_α, B]
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hM_iter : ∀ (k : ℕ) (x : Fin n → ℝ),
          (krasnoselskiiAvg θ (fun y ↦ A *ᵥ y))^[k] x = (M_α ^ k) *ᵥ x := by
        intro k x
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih, hM_step, Matrix.mulVec_mulVec, ← pow_succ']
      let M_ℂ : Matrix (Fin n) (Fin n) ℂ := M_α.map Complex.ofReal
      have hM_ℂ_pow : ∀ k : ℕ, M_ℂ ^ k = (M_α ^ k).map Complex.ofReal := by
        intro k
        induction k with
        | zero => ext i j; by_cases hij : i = j <;> simp [M_ℂ, hij]
        | succ k ih =>
          rw [pow_succ, pow_succ, ih]
          ext i j
          simp [M_ℂ, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      let v_re : Fin n → ℝ := fun i ↦ (v i).re
      let v_im : Fin n → ℝ := fun i ↦ (v i).im
      obtain ⟨x_re, _, hx_re⟩ := hconv θ hθ v_re
      obtain ⟨x_im, _, hx_im⟩ := hconv θ hθ v_im
      simp_rw [hM_iter] at hx_re hx_im
      have h_split : ∀ (k : ℕ) (i : Fin n),
          ((M_ℂ ^ k) *ᵥ v) i =
            (((M_α ^ k) *ᵥ v_re) i : ℂ) + Complex.I * (((M_α ^ k) *ᵥ v_im) i : ℂ) := by
        intro k i
        rw [hM_ℂ_pow k]
        simp only [Matrix.map_apply, mulVec, dotProduct, v_re, v_im, Complex.ofReal_sum,
          Complex.ofReal_mul]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hreim : ((v j).re : ℂ) + ((v j).im : ℂ) * Complex.I = v j := Complex.re_add_im (v j)
        calc
          ((M_α ^ k) i j : ℂ) * v j
            = ((M_α ^ k) i j : ℂ) * (((v j).re : ℂ) + ((v j).im : ℂ) * Complex.I) := by
                rw [hreim]
          _ = ((M_α ^ k) i j : ℂ) * ((v j).re : ℂ) +
                Complex.I * (((M_α ^ k) i j : ℂ) * ((v j).im : ℂ)) := by ring
      have hv_conv : Tendsto (fun k : ℕ ↦ (M_ℂ ^ k) *ᵥ v) atTop
          (nhds (fun i ↦ (x_re i : ℂ) + Complex.I * (x_im i : ℂ))) := by
        rw [tendsto_pi_nhds]
        intro i
        simp_rw [h_split]
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_pi_nhds.mp hx_re i)).add
          (tendsto_const_nhds.mul
            (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hx_im i)))
      have hM_eig : M_ℂ *ᵥ v = ((1 - α : ℂ) + (α : ℂ) * μ) • v := by
        have hM_eq : M_ℂ = (1 - α : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (α : ℂ) • B_ℂ := by
          ext i j; by_cases hij : i = j <;> simp [M_ℂ, M_α, B_ℂ, hij]
        rw [hM_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          hBv, smul_smul, ← add_smul]
      have h_pow_conv : Tendsto (fun k : ℕ ↦ ((1 - α : ℂ) + (α : ℂ) * μ) ^ k • v) atTop
          (nhds (fun i ↦ (x_re i : ℂ) + Complex.I * (x_im i : ℂ))) := by
        simpa only [matrix_pow_mulVec_of_eigenvector M_ℂ hM_eig] using hv_conv
      have h_norm_conv := h_pow_conv.norm
      simp only [norm_smul, norm_pow] at h_norm_conv
      have hbnd : BddAbove (Set.range (fun k : ℕ ↦ ‖(1 - α : ℂ) + (α : ℂ) * μ‖ ^ k * ‖v‖)) :=
        h_norm_conv.bddAbove_range
      obtain ⟨C0, hC0⟩ := hbnd
      by_contra hgt; push Not at hgt
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have ht_top : Tendsto (fun k : ℕ ↦ ‖(1 - α : ℂ) + (α : ℂ) * μ‖ ^ k * ‖v‖) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const hv_pos
      obtain ⟨k, hk⟩ := (tendsto_atTop.mp ht_top (C0 + 1)).exists
      have hle : ‖(1 - α : ℂ) + (α : ℂ) * μ‖ ^ k * ‖v‖ ≤ C0 := hC0 ⟨k, rfl⟩
      linarith
    let α_seq : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
    have hα_mem : ∀ m : ℕ, α_seq m ∈ Set.Ioo (0 : ℝ) 1 := by
      intro m
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      refine ⟨?_, ?_⟩
      · dsimp [α_seq]; rw [sub_pos, div_lt_one hm2]; linarith
      · dsimp [α_seq]; linarith [one_div_pos.mpr hm2]
    have h_lim :
        Tendsto (fun m : ℕ ↦ ‖(1 - α_seq m : ℂ) + (α_seq m : ℂ) * μ‖) atTop (nhds ‖μ‖) := by
      have hα_t : Tendsto α_seq atTop (nhds 1) := by
        have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (nhds 0) := by
          have hbase : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hcomp := hbase.comp (tendsto_add_atTop_nat 1)
          refine hcomp.congr fun m ↦ ?_
          change (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) = (1 : ℝ) / ((m : ℝ) + 2)
          push_cast; ring
        simpa [α_seq] using tendsto_const_nhds.sub h0
      have h1 : Tendsto (fun m : ℕ ↦ (1 - α_seq m : ℂ) + (α_seq m : ℂ) * μ) atTop (nhds μ) := by
        have h2 : Tendsto (fun m : ℕ ↦ ((1 - α_seq m : ℝ) : ℂ) + ((α_seq m : ℝ) : ℂ) * μ)
            atTop (nhds (((1 - 1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * μ)) :=
          (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.sub hα_t)).add
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp hα_t).mul_const μ)
        simpa using h2
      exact h1.norm
    exact le_of_tendsto h_lim (Eventually.of_forall fun m ↦ h_alpha (α_seq m) (hα_mem m))
  obtain ⟨G, hG_posDef, hG_dec⟩ := exists_posDef_gram_of_real_matrix B heig hss
  obtain ⟨P, hP_posDef, hP_sq⟩ := exists_posDef_sq_eq hG_posDef
  have hP_symm : P.IsSymm := hP_posDef.1
  refine ⟨P, hP_posDef, (isWeightedL2EnrichedWeaklyContractive_mulVec_iff P A hb).mpr fun x ↦ ?_⟩
  have h1 : Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 (B *ᵥ x)) ^ 2 ≤
      Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 x) ^ 2 := by
    rw [weightedNorm_transpose_mul_self_sq_eq_dotProduct hP_symm,
      weightedNorm_transpose_mul_self_sq_eq_dotProduct hP_symm,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp, hP_sq]
    exact hG_dec x
  have h_abs : |Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 (B *ᵥ x))| ≤
      |Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 x)| := sq_le_sq.mp h1
  rwa [abs_of_nonneg (Matrix.weightedNorm_nonneg _ _),
    abs_of_nonneg (Matrix.weightedNorm_nonneg _ _)] at h_abs

/-- **Counterexample to the unrestricted converse of Proposition 5**: on $\mathbb{R}^2$ with $b =
0$ and $A = \bigl[\begin{smallmatrix}-1 & 1 \\ 0 & -1\end{smallmatrix}\bigr]$, the eigenvalue
$\mu = -1$ has $|\mu| = 1$ and is defective (not semi-simple). For every $\theta \in (0, 1)$,
$(1 - \theta)I + \theta A$ has spectral radius $|1 - 2\theta| < 1$ so every Krasnoselskij
trajectory converges to $\boldsymbol{0} \in \mathrm{fix}(\mathsf{A})$, yet
$\|A^k \boldsymbol{e}_2\|_2 \to \infty$ precludes any positive definite $P$ making
$\boldsymbol{x} \mapsto A\boldsymbol{x}$ $(0, 0)$-enriched weakly contractive with respect to
$\|\cdot\|_{2, P}$. -/
theorem prop_belgio_converse_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![0, -1]]
    (∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ x₀ : Fin 2 → ℝ,
      ∃ xBar ∈ Function.fixedPoints (fun x ↦ A *ᵥ x),
        Tendsto (fun k ↦ (krasnoselskiiAvg θ (fun x ↦ A *ᵥ x))^[k] x₀) atTop (nhds xBar)) ∧
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧
      IsWeightedL2EnrichedWeaklyContractive P 0 0 (fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)) := by
  intro A
  refine ⟨fun θ hθ x₀ ↦ ?_, fun ⟨P, hP, hA⟩ ↦ ?_⟩
  · -- Part 1: `(krasnoselskiiAvg θ (A *ᵥ ·))^[k] x₀ → 0 ∈ Function.fixedPoints (A *ᵥ ·)`.
    refine ⟨0, by rw [Function.mem_fixedPoints_iff]; exact Matrix.mulVec_zero A, ?_⟩
    set r : ℝ := 1 - 2 * θ
    have hr_abs : |r| < 1 := by
      rw [abs_lt]; dsimp [r]; constructor <;> linarith [hθ.1, hθ.2]
    have hr_pow : Tendsto (fun k : ℕ ↦ r ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr_abs
    have h_iter : ∀ k : ℕ, (krasnoselskiiAvg θ (fun x ↦ A *ᵥ x))^[k] x₀ =
        ![r ^ k * x₀ 0 + (k : ℝ) * θ * r ^ (k - 1) * x₀ 1, r ^ k * x₀ 1] := by
      intro k
      induction k with
      | zero => ext i; fin_cases i <;> simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        ext i; fin_cases i <;> dsimp
        · have hA_row0 :
              (A *ᵥ ![r ^ k * x₀ 0 + (k : ℝ) * θ * r ^ (k - 1) * x₀ 1, r ^ k * x₀ 1]) 0 =
                (-1) * (r ^ k * x₀ 0 + (k : ℝ) * θ * r ^ (k - 1) * x₀ 1) +
                  1 * (r ^ k * x₀ 1) := by
            simp [A, mulVec, dotProduct, Fin.sum_univ_two]
          rw [hA_row0]
          cases k with
          | zero => dsimp [r]; ring
          | succ k =>
            have hpow : r ^ (k + 1) = r * r ^ k := pow_succ' r k
            rw [Nat.add_sub_cancel, hpow]
            dsimp [r]; push_cast; ring
        · have hA_row1 :
              (A *ᵥ ![r ^ k * x₀ 0 + (k : ℝ) * θ * r ^ (k - 1) * x₀ 1, r ^ k * x₀ 1]) 1 =
                (-1) * (r ^ k * x₀ 1) := by
            simp [A, mulVec, dotProduct, Fin.sum_univ_two]
          rw [hA_row1, pow_succ']; dsimp [r]; ring
    have h_off : Tendsto (fun k : ℕ ↦ (k : ℝ) * θ * r ^ (k - 1) * x₀ 1) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 1 * |r| ^ k) atTop (nhds 0) :=
        tendsto_pow_const_mul_const_pow_of_lt_one 1 (abs_nonneg r) hr_abs
      have h1_shift : Tendsto (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) ^ 1 * |r| ^ (k - 1)) atTop
          (nhds 0) := h1.comp (tendsto_sub_atTop_nat 1)
      have h0_shift : Tendsto (fun k : ℕ ↦ |r| ^ (k - 1)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) hr_abs).comp
          (tendsto_sub_atTop_nat 1)
      have h2 : Tendsto (fun k : ℕ ↦ (k : ℝ) * |r| ^ (k - 1)) atTop (nhds 0) := by
        have hsum : Tendsto
            (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) ^ 1 * |r| ^ (k - 1) + |r| ^ (k - 1))
            atTop (nhds (0 + 0)) := h1_shift.add h0_shift
        rw [add_zero] at hsum
        refine hsum.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hk
        calc
          ((k - 1 : ℕ) : ℝ) ^ 1 * |r| ^ (k - 1) + |r| ^ (k - 1)
            = (((k - 1 : ℕ) : ℝ) + 1) * |r| ^ (k - 1) := by ring
          _ = (k : ℝ) * |r| ^ (k - 1) := by rw [hcast]
      have h3 : Tendsto (fun k : ℕ ↦ (k : ℝ) * r ^ (k - 1)) atTop (nhds 0) := by
        refine squeeze_zero_norm (fun k ↦ ?_) h2
        rw [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
      have h4 : Tendsto (fun k : ℕ ↦ ((k : ℝ) * r ^ (k - 1)) * (θ * x₀ 1)) atTop
          (nhds (0 * (θ * x₀ 1))) := h3.mul_const (θ * x₀ 1)
      rw [zero_mul] at h4
      exact h4.congr fun k ↦ by ring
    simp_rw [h_iter]
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · simpa using (hr_pow.mul_const (x₀ 0)).add h_off
    · simpa using hr_pow.mul_const (x₀ 1)
  · -- Part 2: `‖P *ᵥ (A^k *ᵥ e₂)‖₂ ≤ ‖P *ᵥ e₂‖₂` contradicts `A^k *ᵥ e₂`.
    have hA_step : ∀ x : Fin 2 → ℝ,
        Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 (A *ᵥ x)) ≤
          Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 x) := by
      have h := (isWeightedL2EnrichedWeaklyContractive_mulVec_iff P A (le_refl 0)).mp hA
      intro x; simpa using h x
    let e₂ : Fin 2 → ℝ := ![0, 1]
    have hA_pow_e₂ : ∀ k : ℕ, (A ^ (k + 1)) *ᵥ e₂ =
        ![(-1 : ℝ) ^ k * ((k : ℝ) + 1), (-1 : ℝ) ^ (k + 1)] := by
      intro k
      induction k with
      | zero =>
        ext i; fin_cases i <;> simp [A, e₂, mulVec, dotProduct, Fin.sum_univ_two]
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
        ext i; fin_cases i <;> dsimp
        · have hrow0 : (A *ᵥ ![(-1 : ℝ) ^ k * ((k : ℝ) + 1), (-1 : ℝ) ^ (k + 1)]) 0 =
              (-1) * ((-1 : ℝ) ^ k * ((k : ℝ) + 1)) + 1 * (-1 : ℝ) ^ (k + 1) := by
            simp [A, mulVec, dotProduct, Fin.sum_univ_two]
          rw [hrow0]
          change (-1) * ((-1 : ℝ) ^ k * ((k : ℝ) + 1)) + 1 * (-1 : ℝ) ^ (k + 1) =
            (-1 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) + 1)
          rw [pow_succ']; push_cast; ring
        · have hrow1 : (A *ᵥ ![(-1 : ℝ) ^ k * ((k : ℝ) + 1), (-1 : ℝ) ^ (k + 1)]) 1 =
              0 * ((-1 : ℝ) ^ k * ((k : ℝ) + 1)) + (-1) * (-1 : ℝ) ^ (k + 1) := by
            simp [A, mulVec, dotProduct, Fin.sum_univ_two]
          rw [hrow1]
          change 0 * ((-1 : ℝ) ^ k * ((k : ℝ) + 1)) + (-1) * (-1 : ℝ) ^ (k + 1) =
            (-1 : ℝ) ^ (k + 1 + 1)
          rw [pow_succ']; ring
    have h_bdd : ∀ k : ℕ, Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 ((A ^ (k + 1)) *ᵥ e₂)) ≤
        Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 e₂) := by
      intro k
      have hpow : ∀ m : ℕ, Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 ((A ^ m) *ᵥ e₂)) ≤
          Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 e₂) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', ← Matrix.mulVec_mulVec]
          exact (hA_step _).trans ihm
      exact hpow (k + 1)
    have h_wn : ∀ v : Fin 2 → ℝ,
        ‖WithLp.toLp 2 (P *ᵥ v)‖ = Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 v) := by
      intro v
      rw [Matrix.weightedNorm_eq_norm_toEuclideanLin rfl]
      rfl
    let P_inv_CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun z ↦ P⁻¹ *ᵥ z.ofLp
          map_add' := fun z₁ z₂ ↦ by simp [Matrix.mulVec_add]
          map_smul' := fun c z ↦ by simp [Matrix.mulVec_smul] }
    have hP_unit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
    have h_norm_e₂ : ∀ k : ℕ, ‖(A ^ (k + 1)) *ᵥ e₂‖ ≤
        ‖P_inv_CLM‖ * Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 e₂) := by
      intro k
      have h1 : P_inv_CLM (WithLp.toLp 2 (P *ᵥ ((A ^ (k + 1)) *ᵥ e₂))) = (A ^ (k + 1)) *ᵥ e₂ := by
        change P⁻¹ *ᵥ (P *ᵥ ((A ^ (k + 1)) *ᵥ e₂)) = _
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP_unit, Matrix.one_mulVec]
      calc
        ‖(A ^ (k + 1)) *ᵥ e₂‖
          = ‖P_inv_CLM (WithLp.toLp 2 (P *ᵥ ((A ^ (k + 1)) *ᵥ e₂)))‖ := by rw [h1]
        _ ≤ ‖P_inv_CLM‖ * ‖WithLp.toLp 2 (P *ᵥ ((A ^ (k + 1)) *ᵥ e₂))‖ :=
            P_inv_CLM.le_opNorm _
        _ = ‖P_inv_CLM‖ * Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 ((A ^ (k + 1)) *ᵥ e₂)) := by
            rw [h_wn]
        _ ≤ ‖P_inv_CLM‖ * Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 e₂) :=
            mul_le_mul_of_nonneg_left (h_bdd k) (norm_nonneg _)
    obtain ⟨k, hk⟩ :=
      exists_nat_gt (‖P_inv_CLM‖ * Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 e₂))
    have h_ge : (k : ℝ) + 1 ≤ ‖(A ^ (k + 1)) *ᵥ e₂‖ := by
      have h0 : |((A ^ (k + 1)) *ᵥ e₂) 0| ≤ ‖(A ^ (k + 1)) *ᵥ e₂‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm ((A ^ (k + 1)) *ᵥ e₂) 0
      have h_val : |((A ^ (k + 1)) *ᵥ e₂) 0| = (k : ℝ) + 1 := by
        rw [hA_pow_e₂ k]
        simp [abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      linarith
    linarith [h_norm_e₂ k]

/-- Joint `Fin 2` non-vacuity check for `prop_belgio_forward` and `prop_belgio_iff` with $b = 0$,
$A = \bigl[\begin{smallmatrix}1 & 1 \\ 0 & 1/2\end{smallmatrix}\bigr]$, and $G =
\bigl[\begin{smallmatrix}1 & 2 \\ 2 & 5\end{smallmatrix}\bigr]$: $G \succ 0$ induces a positive
definite square root $P \succ 0$ ($P^2 = G$) making $\boldsymbol{x} \mapsto A\boldsymbol{x}$
$(0, 0)$-enriched weakly contractive with respect to $\|\cdot\|_{2, P}$, every eigenvalue of
$B = A$ on the unit circle is semi-simple, and every Krasnoselskij trajectory converges to a
fixed point of $A$ for all $\theta \in (0, 1)$, realizing both `prop_belgio_forward` and
`prop_belgio_iff`. -/
theorem prop_belgio_nonvacuous_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1 / 2]]
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 5]]
    G.PosDef ∧
    (∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧ P ^ 2 = G ∧
      IsWeightedL2EnrichedWeaklyContractive P 0 0 (fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp))) ∧
    (∀ (μ : ℂ) (v : Fin 2 → ℂ), ‖μ‖ = 1 →
      ((A.map Complex.ofReal - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2) *ᵥ v = 0 →
        (A.map Complex.ofReal - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v = 0) ∧
    (∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ x₀ : Fin 2 → ℝ,
      ∃ xBar ∈ Function.fixedPoints (fun x ↦ A *ᵥ x),
        Tendsto (fun k ↦ (krasnoselskiiAvg θ (fun x ↦ A *ᵥ x))^[k] x₀) atTop (nhds xBar)) ∧
    ((∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧
      IsWeightedL2EnrichedWeaklyContractive P 0 0 (fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp))) ↔
      (∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ x₀ : Fin 2 → ℝ,
        ∃ xBar ∈ Function.fixedPoints (fun x ↦ A *ᵥ x),
          Tendsto (fun k ↦ (krasnoselskiiAvg θ (fun x ↦ A *ᵥ x))^[k] x₀) atTop (nhds xBar))) := by
  intro A G
  have hG_herm : G.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G]
  have hG_posDef : G.PosDef := by
    refine ⟨hG_herm, fun x hx ↦ ?_⟩
    have hx_fn : (x : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ hx (Finsupp.ext fun i ↦ congr_fun h0 i)
    have h_sum1 : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * G i j * xj) =
        ∑ i : Fin 2, ∑ j : Fin 2, star (x i) * G i j * x j := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have h_sum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * G i j * xj) =
        (x 0 + 2 * x 1) ^ 2 + (x 1) ^ 2 := by
      rw [h_sum1]
      simp only [Fin.sum_univ_two, star_trivial, G, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [h_sum]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro h0; apply hx_fn
        ext i; fin_cases i <;> simp [h0, hx1]
      rw [hx1]
      norm_num
      exact sq_pos_of_ne_zero hx0
    · positivity
  obtain ⟨P, hP_posDef, hP_sq⟩ := exists_posDef_sq_eq hG_posDef
  have hP_symm : P.IsSymm := hP_posDef.1
  have hP_ewc :
      IsWeightedL2EnrichedWeaklyContractive P 0 0 (fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)) := by
    refine (isWeightedL2EnrichedWeaklyContractive_mulVec_iff P A (le_refl 0)).mpr fun x ↦ ?_
    have h_mat : ((1 / ((0 : ℝ) + 1)) • ((0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + A)) = A := by
      simp
    rw [h_mat]
    have h_sq : Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 (A *ᵥ x)) ^ 2 ≤
        Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 x) ^ 2 := by
      rw [weightedNorm_transpose_mul_self_sq_eq_dotProduct hP_symm,
        weightedNorm_transpose_mul_self_sq_eq_dotProduct hP_symm,
        WithLp.ofLp_toLp, WithLp.ofLp_toLp, hP_sq]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, A, G, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (x 1)]
    have h_abs : |Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 (A *ᵥ x))| ≤
        |Matrix.weightedNorm (Pᵀ * P) (WithLp.toLp 2 x)| := sq_le_sq.mp h_sq
    rwa [abs_of_nonneg (Matrix.weightedNorm_nonneg _ _),
      abs_of_nonneg (Matrix.weightedNorm_nonneg _ _)] at h_abs
  have hss_A : ∀ (μ : ℂ) (v : Fin 2 → ℂ), ‖μ‖ = 1 →
      ((A.map Complex.ofReal - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2) *ᵥ v = 0 →
        (A.map Complex.ofReal - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v = 0 := by
    intro μ v hμ hv2
    let M : Matrix (Fin 2) (Fin 2) ℂ := A.map Complex.ofReal - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let w : Fin 2 → ℂ := M *ᵥ v
    change (M ^ 2) *ᵥ v = 0 at hv2
    have hMw : M *ᵥ w = 0 := by simpa [w, sq, Matrix.mulVec_mulVec] using hv2
    have h_half_ne : (1 / 2 : ℂ) - μ ≠ 0 := by
      intro hzero
      have hμ_eq : μ = (1 / 2 : ℂ) := (sub_eq_zero.mp hzero).symm
      rw [hμ_eq] at hμ
      norm_num at hμ
    have hw1 : w 1 = 0 := by
      have hrow1 := congr_fun hMw 1
      have hM1 : (M *ᵥ w) 1 = ((1 / 2 : ℂ) - μ) * w 1 := by
        simp [M, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hM1, Pi.zero_apply] at hrow1
      exact (mul_eq_zero.mp hrow1).resolve_left h_half_ne
    have hv1 : v 1 = 0 := by
      have hrow1 : w 1 = (M *ᵥ v) 1 := rfl
      have hM1 : (M *ᵥ v) 1 = ((1 / 2 : ℂ) - μ) * v 1 := by
        simp [M, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hM1, hw1] at hrow1
      exact (mul_eq_zero.mp hrow1.symm).resolve_left h_half_ne
    have hw0 : w 0 = 0 := by
      by_cases hμ1 : μ = 1
      · have hrow0 : w 0 = (M *ᵥ v) 0 := rfl
        have hM0 : (M *ᵥ v) 0 = (1 - μ) * v 0 + v 1 := by
          simp [M, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hM0, hv1, hμ1, sub_self, zero_mul, add_zero] at hrow0
        exact hrow0
      · have h1_ne : (1 : ℂ) - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ1)
        have hrow0 := congr_fun hMw 0
        have hM0 : (M *ᵥ w) 0 = (1 - μ) * w 0 + w 1 := by
          simp [M, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hM0, hw1, add_zero, Pi.zero_apply] at hrow0
        exact (mul_eq_zero.mp hrow0).resolve_left h1_ne
    ext i; fin_cases i
    · exact hw0
    · exact hw1
  have hB_eq : ((1 / ((0 : ℝ) + 1)) • ((0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + A)) = A := by
    simp
  have hss_B :
      let B := (1 / ((0 : ℝ) + 1)) • ((0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + A)
      ∀ (μ : ℂ) (v : Fin 2 → ℂ), ‖μ‖ = 1 →
        ((B.map Complex.ofReal - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2) *ᵥ v = 0 →
          (B.map Complex.ofReal - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v = 0 := by
    dsimp only
    rw [hB_eq]
    exact hss_A
  refine ⟨hG_posDef, ⟨P, hP_posDef, hP_sq, hP_ewc⟩, hss_A,
    fun θ hθ x₀ ↦ prop_belgio_forward A (le_refl 0) P hP_posDef hP_ewc (by simpa using hθ) x₀,
    by simpa using prop_belgio_iff A (le_refl 0) hss_B⟩

end Papers.arxiv_2506_17990
