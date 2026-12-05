module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Jesse Chan, Akil Narayan,
   "Efficient and Robust Carathéodory-Steinitz Pruning of Positive Discrete Measures",
   arXiv:2510.14916 (v3), https://arxiv.org/abs/2510.14916v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic
public import Papers.arxiv_2510_14916.StreamingPruning

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Compactness.Compact

/-!
# Setup, Assumptions, Perturbations, and Cokernel Bounds for SCSP Stability

Analytical setup for total-variation stability of streaming Carathéodory–Steinitz pruning
(`SCSP`) from Section 4 and Appendix A of `arXiv:2510.14916`, proved under standard Lean axioms.

## Main declarations

* `xTau`, `exists_tau_pos_xTau_eq_univ`: bounded-ratio locus $X_\tau(V)$ (`\eqref{eq:Xtau}`).
* `scspMeasure`, `scspAlgorithm_comp_perm_of_unique`, `scspMeasure_comp_perm_of_unique`,
  `scspAlgorithm_comp_perm`, `scspMeasure_comp_perm`: measure-level `SCSP` and invariance.
* `SCSPAssumptions`: Assumption 1 for `SCSP` stability.
* `IsAdmissibleScspPerturbation`, `scspPaddedWeight`, `scspTailSupportWeight`,
  `admissible_perturbation_weights_bound`: $P_\tau(\mu_M, \Sigma)$ and `\eqref{eq:wtilde-1}`
  bounds.
* `basisL1Diag`, `normalizedBasisSubmatrix`, `invNormalizedNorm`,
  `euclideanSpace_norm_transpose_mulVec_le`, `phase2_cokernel_entry_ratio_le`: $\mathbf{U}$
  normalization (`\eqref{eq:UD-def}`) and Phase 2 cokernel ratio bound.

## Source correspondence

* `contents.tex` (`arXiv:2510.14916`, lines 346–375): `SCSPAssumptions`,
  `IsAdmissibleScspPerturbation`, `xTau`, `exists_tau_pos_xTau_eq_univ`.
* `appendix.tex` (`arXiv:2510.14916`, lines 38–63, 108–120): `basisL1Diag`,
  `normalizedBasisSubmatrix`, `invNormalizedNorm`, `admissible_perturbation_weights_bound`,
  `phase2_cokernel_entry_ratio_le`.
-/

public section

open MeasureTheory InnerProductSpace
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2510_14916

/-! ### 1. Bounded-Ratio Locus `xTau` -/

section BoundedRatioLocus

/-- Bounded-ratio locus $X_\tau(V) = \{x \in X \mid \forall f \in \mathrm{span}(v),\,
\|f\|_{L^1(\mu_X)} > 0 \implies |f(x)| / \|f\|_{L^1(\mu_X)} \leq 1 / \tau\}$
(`\eqref{eq:Xtau}`, `contents.tex:370-373`). -/
def xTau {X : Type*} [MeasurableSpace X] (μX : Measure X) {N : ℕ}
    (v : Fin N → X → ℝ) (τ : ℝ) : Set X :=
  {x : X | ∀ f ∈ Submodule.span ℝ (Set.range v),
    0 < (∫ z, |f z| ∂μX) → |f x| / (∫ z, |f z| ∂μX) ≤ 1 / τ}

/-- Definitional unfolding of `xTau`. -/
theorem xTau_def {X : Type*} [MeasurableSpace X] (μX : Measure X) {N : ℕ}
    (v : Fin N → X → ℝ) (τ : ℝ) : xTau μX v τ =
      {x : X | ∀ f ∈ Submodule.span ℝ (Set.range v),
        0 < (∫ z, |f z| ∂μX) → |f x| / (∫ z, |f z| ∂μX) ≤ 1 / τ} := by rfl

/-- Membership characterization for `xTau`. -/
@[simp, grind =]
theorem mem_xTau_iff {X : Type*} [MeasurableSpace X] {μX : Measure X} {N : ℕ}
    {v : Fin N → X → ℝ} {τ : ℝ} {x : X} : x ∈ xTau μX v τ ↔
      ∀ f ∈ Submodule.span ℝ (Set.range v),
        0 < (∫ z, |f z| ∂μX) → |f x| / (∫ z, |f z| ∂μX) ≤ 1 / τ := by rfl

/-- Antitonicity of `xTau` in `τ`: smaller positive `τ` yields a larger locus
(`contents.tex:374-375`). -/
theorem xTau_mono {X : Type*} [MeasurableSpace X] (μX : Measure X) {N : ℕ}
    (v : Fin N → X → ℝ) {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hle : τ₁ ≤ τ₂) :
    xTau μX v τ₂ ⊆ xTau μX v τ₁ := fun _ hx f hf hp ↦
  (hx f hf hp).trans (one_div_le_one_div_of_le hτ₁ hle)

/-- Basis-function pointwise ratio bound at any point of `xTau μX v τ`. -/
theorem xTau_basis_le {X : Type*} [MeasurableSpace X] {μX : Measure X} {N : ℕ}
    {v : Fin N → X → ℝ} {τ : ℝ} {x : X} (hx : x ∈ xTau μX v τ) (q : Fin N)
    (hq : 0 < ∫ z, |v q z| ∂μX) : |v q x| / (∫ z, |v q z| ∂μX) ≤ 1 / τ :=
  (mem_xTau_iff.mp hx) (v q) (Submodule.subset_span ⟨q, rfl⟩) hq

private lemma integrable_finset_sum_fun {X ι : Type*} [MeasurableSpace X] {μX : Measure X}
    (S : Finset ι) {f : ι → X → ℝ} (hf : ∀ j ∈ S, Integrable (f j) μX) :
    Integrable (fun z ↦ ∑ j ∈ S, f j z) μX := by
  classical
  induction S using Finset.induction_on with
  | empty => exact integrable_zero X ℝ μX
  | @insert a s has ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr
      (Filter.Eventually.of_forall fun z ↦ by simp [Finset.sum_insert has])

private lemma span_eval_integrable {X : Type*} [MeasurableSpace X] {μX : Measure X} {N : ℕ}
    {v : Fin N → X → ℝ} (hv_int : ∀ j : Fin N, Integrable (v j) μX) (c : Fin N → ℝ) :
    Integrable (fun z ↦ |∑ j : Fin N, c j * v j z|) μX := by
  simpa only [Real.norm_eq_abs] using
    (integrable_finset_sum_fun Finset.univ fun j _ ↦ (hv_int j).const_mul (c j)).norm

/-- If all basis elements are `μX`-integrable, uniformly bounded on `X`, and have strictly
positive $L^1(\mu_X)$ norm on every nontrivial linear combination, then there exists $\tau_0 > 0$
such that $X_\tau(V) = X$ for all $\tau \in (0, \tau_0]$ (`contents.tex:375`). -/
theorem exists_tau_pos_xTau_eq_univ {X : Type*} [MeasurableSpace X] (μX : Measure X)
    {N : ℕ} (v : Fin N → X → ℝ) (hv_int : ∀ j : Fin N, Integrable (v j) μX)
    (hv_bdd : ∀ j : Fin N, ∃ B : ℝ, ∀ x : X, |v j x| ≤ B)
    (hv_pos : ∀ c : Fin N → ℝ, c ≠ 0 → 0 < ∫ z, |∑ j, c j * v j z| ∂μX) :
    ∃ τ₀ > 0, ∀ τ ∈ Set.Ioc 0 τ₀, xTau μX v τ = Set.univ := by
  by_cases hN : N = 0
  · subst hN; refine ⟨1, one_pos, fun τ _ ↦ Set.eq_univ_iff_forall.mpr fun x f hf hpos ↦ ?_⟩
    rw [Set.range_eq_empty_iff.mpr inferInstance, Submodule.span_empty, Submodule.mem_bot] at hf
    subst hf; simp at hpos
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    let E := EuclideanSpace ℝ (Fin N)
    let L1Norm : E → ℝ := fun u ↦ ∫ z, |∑ j : Fin N, u.ofLp j * v j z| ∂μX
    let K : ℝ := ∫ z, (∑ j : Fin N, |v j z|) ∂μX
    have hsum_int : Integrable (fun z ↦ ∑ j : Fin N, |v j z|) μX :=
      integrable_finset_sum_fun Finset.univ fun j _ ↦ (hv_int j).abs
    have hK_nn : 0 ≤ K := integral_nonneg fun z ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    have hL1_lip (u₁ u₂ : E) : |L1Norm u₁ - L1Norm u₂| ≤ K * ‖u₁ - u₂‖ := by
      have h₁ := span_eval_integrable hv_int u₁.ofLp
      have h₂ := span_eval_integrable hv_int u₂.ofLp
      rw [← integral_sub h₁ h₂]
      refine abs_integral_le_integral_abs.trans ((integral_mono (h₁.sub h₂).abs
        (hsum_int.const_mul _) fun z ↦ (abs_abs_sub_abs_le_abs_sub _ _).trans ?_).trans_eq
          (by rw [integral_const_mul, mul_comm]))
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [← sub_mul, abs_mul]
      have hj := PiLp.norm_apply_le (u₁ - u₂) j; rw [Real.norm_eq_abs] at hj
      exact mul_le_mul_of_nonneg_right hj (abs_nonneg _)
    have hL1_cont : Continuous L1Norm := Metric.continuous_iff.mpr fun u₀ ε hε ↦
      ⟨ε / (K + 1), div_pos hε (by linarith), fun u hu ↦ by
        have h1 := hL1_lip u u₀
        have h2 : K * ‖u - u₀‖ ≤ K * (ε / (K + 1)) :=
          mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hu.le) hK_nn
        rw [Real.dist_eq]; nlinarith [div_mul_cancel₀ ε (by linarith : K + 1 ≠ 0)]⟩
    let S : Set E := Metric.sphere (0 : E) 1
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
      ⟨PiLp.single 2 ⟨0, hN_pos⟩ (1 : ℝ),
        Metric.mem_sphere.mpr (by rw [dist_zero_right, PiLp.norm_single, norm_one])⟩
      hL1_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hu₀S
    have hm_pos : 0 < L1Norm u₀ := hv_pos u₀.ofLp fun h ↦ by
      have h0 : u₀ = 0 := WithLp.ofLp_injective 2 h; rw [h0, norm_zero] at hu₀_norm; linarith
    let B : ℝ := 1 + ∑ j : Fin N, max (hv_bdd j).choose 0
    have hB_pos : 0 < B := by
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ le_max_right (hv_bdd j).choose 0]
    have hB_bound : ∀ j : Fin N, ∀ x : X, |v j x| ≤ B := fun j x ↦ by
      linarith [((hv_bdd j).choose_spec x).trans (le_max_left _ 0),
        Finset.single_le_sum (fun i _ ↦ le_max_right (hv_bdd i).choose 0) (Finset.mem_univ j)]
    let τ₀ : ℝ := L1Norm u₀ / ((N : ℝ) * B)
    refine ⟨τ₀, div_pos hm_pos (mul_pos (Nat.cast_pos.mpr hN_pos) hB_pos),
      fun τ hτ ↦ Set.eq_univ_iff_forall.mpr fun x f hf hf_pos ↦ ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
    have hc_ne : c ≠ 0 := fun h0 ↦ by subst h0; simp at hf_pos
    let rVec : E := WithLp.toLp 2 c
    have hr_pos : 0 < ‖rVec‖ := norm_pos_iff.mpr fun h0 ↦
      hc_ne (by ext j; exact congrArg (fun u : E ↦ u.ofLp j) h0)
    let u : E := (‖rVec‖⁻¹) • rVec
    have hu1 : ‖u‖ = 1 := by simpa [u, norm_smul] using inv_mul_cancel₀ hr_pos.ne'
    have hu_mem : u ∈ S := Metric.mem_sphere.mpr (by simpa [dist_zero_right] using hu1)
    have hscale (z) : (∑ j : Fin N, c j • v j) z = ‖rVec‖ * ∑ j : Fin N, u.ofLp j * v j z := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show u.ofLp j = ‖rVec‖⁻¹ * c j from rfl, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ hr_pos.ne', one_mul]
    have hnum : |(∑ j : Fin N, c j • v j) x| ≤ ‖rVec‖ * ((N : ℝ) * B) := by
      rw [hscale x, abs_mul, abs_of_pos hr_pos]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hr_pos.le
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ) * B) fun j _ ↦ ?_).trans_eq
        (by simp [nsmul_eq_mul])
      rw [abs_mul]; exact mul_le_mul
        (by simpa [Real.norm_eq_abs, hu1] using PiLp.norm_apply_le u j)
        (hB_bound j x) (abs_nonneg _) zero_le_one
    have hden : ‖rVec‖ * L1Norm u₀ ≤ ∫ z, |(∑ j : Fin N, c j • v j) z| ∂μX := by
      rw [show (fun z ↦ |(∑ j : Fin N, c j • v j) z|) =
          fun z ↦ ‖rVec‖ * |∑ j : Fin N, u.ofLp j * v j z| from funext fun z ↦ by
            rw [hscale z, abs_mul, abs_of_pos hr_pos], integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hu₀_min hu_mem) hr_pos.le
    exact (div_le_div₀ (by positivity) hnum (mul_pos hr_pos hm_pos) hden).trans
      (by rw [mul_div_mul_left _ _ hr_pos.ne', show ((N : ℝ) * B) / L1Norm u₀ = 1 / τ₀ by
        simp [τ₀]]; exact one_div_le_one_div_of_le hτ.1 hτ.2)

end BoundedRatioLocus

/-! ### 2. Measure-Level SCSP Operator and Permutation Invariance -/

section MeasureOperatorAndPermutation

/-- Measure-level streaming Carathéodory–Steinitz pruning operator $\mathrm{SCSP}(\mu, V, \Sigma)$
using `k = 1` and `minNormSigSelect` (`contents.tex:378-386`). -/
noncomputable def scspMeasure {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) : Measure X :=
  discreteMeasure x
    (scspAlgorithm (vandermondeMatrix v x) minNormSigSelect (le_refl 1) perm w).2

/-- Definitional unfolding of `scspMeasure`. -/
theorem scspMeasure_def {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    scspMeasure v x perm w = discreteMeasure x
      (scspAlgorithm (vandermondeMatrix v x) minNormSigSelect (le_refl 1) perm w).2 := by rfl

/-- Every measure produced by `scspMeasure` is finite. -/
instance isFiniteMeasure_scspMeasure {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    IsFiniteMeasure (scspMeasure v x perm w) := by rw [scspMeasure_def]; infer_instance

/-- Every measure produced by `scspMeasure` on positive weights is finitely supported with
nonnegative weights. -/
theorem isFinitelySupportedMeasure_scspMeasure {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (perm : Equiv.Perm (Fin M))
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    IsFinitelySupportedMeasure (scspMeasure v x perm w) := by
  rw [scspMeasure_def]; classical
  have hspec := scspAlgorithm_spec (vandermondeMatrix v x) minNormSigSelect (le_refl 1) perm hw
  refine isFinitelySupportedMeasure_discreteMeasure x fun m ↦ ?_
  by_cases hm : m ∈ (scspAlgorithm (vandermondeMatrix v x) minNormSigSelect (le_refl 1) perm w).1
  · exact (hspec.2.1 m hm).le
  · rw [hspec.2.2.1 m hm]

private lemma list_get_map_cast {α β : Type*} (f : α → β) {l₁ : List α} {l₂ : List β}
    (hl : l₂ = l₁.map f) {n : ℕ} (h₁ : l₁.length = n) (h₂ : l₂.length = n) (i : Fin n) :
    l₂.get (i.cast h₂.symm) = f (l₁.get (i.cast h₁.symm)) := by subst hl; simp

/-- Stepwise state, support, and output-weight permutation equivariance for `scspStateAt` and
`scspAlgorithm` under step-wise rank-`N` active submatrices and unique minimizers. -/
theorem scspAlgorithm_comp_perm_of_unique {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ) (perm : Equiv.Perm (Fin M))
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (hunique : ∀ j : ℕ, j < M - N →
      let st := scspStateAt V minNormSigSelect 1 perm w j
      ∀ hlen : st.active.length = N + 1,
        let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast hlen.symm
        (V.submatrix idx id).rank = N ∧
          ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
            (V.submatrix idx id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
            ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
              st.wCurr (idx m₀) / |n₀ m₀| < st.wCurr (idx i) / |n₀ i|) :
    (∀ j : ℕ, j ≤ M - N →
      let st₁ := scspStateAt (V.submatrix perm id) minNormSigSelect 1 (Equiv.refl (Fin M))
        (w ∘ perm) j
      let st₂ := scspStateAt V minNormSigSelect 1 perm w j
      st₂.active = st₁.active.map perm ∧ (∀ m : Fin M, st₁.wCurr m = st₂.wCurr (perm m)) ∧
        st₂.stream = st₁.stream.map perm) ∧
    (∀ m : Fin M,
      m ∈ (scspAlgorithm (V.submatrix perm id) minNormSigSelect (le_refl 1)
        (Equiv.refl (Fin M)) (w ∘ perm)).1 ↔
        perm m ∈ (scspAlgorithm V minNormSigSelect (le_refl 1) perm w).1) ∧
    (∀ m : Fin M,
      (scspAlgorithm (V.submatrix perm id) minNormSigSelect (le_refl 1)
        (Equiv.refl (Fin M)) (w ∘ perm)).2 m =
        (scspAlgorithm V minNormSigSelect (le_refl 1) perm w).2 (perm m)) := by
  have hexact := scspAlgorithm_exact_steps_of_unique V perm hw hunique
  let V₁ := V.submatrix perm id; let e₁ := Equiv.refl (Fin M); let w₁ := w ∘ perm
  have hw₁ : ∀ m, 0 < w₁ m := fun m ↦ hw (perm m)
  have hperm : ∀ j : ℕ, j ≤ M - N →
      let st₁ := scspStateAt V₁ minNormSigSelect 1 e₁ w₁ j
      let st₂ := scspStateAt V minNormSigSelect 1 perm w j
      st₂.active = st₁.active.map perm ∧ (∀ m : Fin M, st₁.wCurr m = st₂.wCurr (perm m)) ∧
        st₂.stream = st₁.stream.map perm := by
    intro j hj
    induction j with
    | zero =>
      exact ⟨by simp [scspStateAt_zero, scspInit_active, List.map_take, e₁],
        fun m ↦ by simp [scspStateAt_zero, scspInit_wCurr, w₁],
        by simp [scspStateAt_zero, scspInit_stream, List.map_drop, e₁]⟩
    | succ j ih =>
      have hj_lt : j < M - N := by omega
      obtain ⟨hact_j, hw_j, hstr_j⟩ := ih hj_lt.le
      let st₁ := scspStateAt V₁ minNormSigSelect 1 e₁ w₁ j
      let st₂ := scspStateAt V minNormSigSelect 1 perm w j
      obtain ⟨hlen₂, _⟩ := hexact.2.2.1 j hj_lt
      have hlen₁ : st₁.active.length = N + 1 := by rw [← List.length_map perm, ← hact_j, hlen₂]
      obtain ⟨hrank₂, n₀, m₀, hn₀_ne, hn₀_ker, hm₀_ne, hlt₂⟩ := hunique j hj_lt hlen₂
      have hinv₁ := scspInvariant_iff.mp
        (scspLoop_invariant V₁ minNormSigSelect (le_refl 1) e₁ hw₁ j)
      have hinv₂ := scspInvariant_iff.mp
        (scspLoop_invariant V minNormSigSelect (le_refl 1) perm hw j)
      let idx₁ : Fin (N + 1) → Fin M := st₁.active.get ∘ Fin.cast hlen₁.symm
      let idx₂ : Fin (N + 1) → Fin M := st₂.active.get ∘ Fin.cast hlen₂.symm
      have hidx : ∀ i, idx₂ i = perm (idx₁ i) := list_get_map_cast perm hact_j hlen₁ hlen₂
      have hsub : V₁.submatrix idx₁ id = V.submatrix idx₂ id := by ext i q; simp [V₁, hidx i]
      have hlt₁ : ∀ i, i ≠ m₀ → n₀ i ≠ 0 →
          st₁.wCurr (idx₁ m₀) / |n₀ m₀| < st₁.wCurr (idx₁ i) / |n₀ i| := fun i hi hni ↦ by
        rw [hw_j (idx₁ m₀), hw_j (idx₁ i), ← hidx m₀, ← hidx i]; exact hlt₂ i hi hni
      have hs₁ := scspStep_eq_of_unique V₁ hinv₁.1 hlen₁ (hsub ▸ hrank₂)
        (fun i ↦ hinv₁.2.2.2.2.1 _ (List.get_mem _ _)) hn₀_ne (hsub ▸ hn₀_ker) hm₀_ne hlt₁
      have hs₂ := scspStep_eq_of_unique V hinv₂.1 hlen₂ hrank₂
        (fun i ↦ hinv₂.2.2.2.2.1 _ (List.get_mem _ _)) hn₀_ne hn₀_ker hm₀_ne hlt₂
      have h1 : scspStateAt V₁ minNormSigSelect 1 e₁ w₁ (j + 1) =
          scspStep V₁ minNormSigSelect st₁ :=
        scspStateAt_succ_of_step _ _ _ _ _ (Or.inr (by dsimp only [st₁] at hlen₁; omega))
      have h2 : scspStateAt V minNormSigSelect 1 perm w (j + 1) =
          scspStep V minNormSigSelect st₂ :=
        scspStateAt_succ_of_step _ _ _ _ _ (Or.inr (by omega))
      refine ⟨?_, fun m ↦ ?_, ?_⟩
      · rw [h2, h1, hs₂.2.2.1, hs₁.2.2.1, hact_j, hstr_j, List.length_map, List.eraseIdx_map,
          List.map_append, List.map_take]
      · have hzero : zeroExtendSubvec idx₂ n₀ (perm m) = zeroExtendSubvec idx₁ n₀ m := by
          simp only [zeroExtendSubvec_apply]
          exact Finset.sum_congr rfl fun s _ ↦ by simp only [hidx s, perm.injective.eq_iff]
        rw [h1, h2, hs₁.1, hs₂.1]; dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [hw_j m, hzero, hw_j (idx₁ m₀), ← hidx m₀]
      · rw [h2, h1, hs₂.2.2.2.1, hs₁.2.2.2.1, hstr_j, List.length_map, List.map_drop]
  obtain ⟨hact_T, hw_T, hstr_T⟩ := hperm (M - N) le_rfl
  obtain ⟨halg₁, _⟩ := scspAlgorithm_eq_scspStateAt V₁ minNormSigSelect (le_refl 1) e₁ hw₁
  rw [scspAlgorithmSteps_eq_of_done _ _ (le_refl 1) _ hw₁
    (fun t ht ↦ Or.inr (by rw [← List.length_map perm, ← (hperm t ht.le).1,
      (hexact.2.2.1 t ht).1]; exact Nat.lt_succ_self N))
    (by rw [← List.map_eq_nil_iff (f := perm), ← hstr_T, hexact.2.2.2.1])
    (by rw [← List.length_map perm, ← hact_T, hexact.2.2.2.2]; exact min_le_left N M)] at halg₁
  have hmem (m : Fin M) : m ∈ (scspStateAt V₁ minNormSigSelect 1 e₁ w₁ (M - N)).active ↔
      perm m ∈ (scspStateAt V minNormSigSelect 1 perm w (M - N)).active := by
    rw [hact_T, List.mem_map_of_injective perm.injective]
  refine ⟨hperm, fun m ↦ by rw [halg₁, hexact.2.1]; simpa only [List.mem_toFinset] using hmem m,
    fun m ↦ ?_⟩
  rw [halg₁, hexact.2.1]; dsimp only
  by_cases hm : m ∈ (scspStateAt V₁ minNormSigSelect 1 e₁ w₁ (M - N)).active
  · simp only [hm, (hmem m).mp hm, ↓reduceIte, hw_T m]
  · simp [hm, (hmem m).not.mp hm]

/-- Measure-level permutation invariance of `scspMeasure` under step-wise rank-`N` active
submatrices and unique minimizers (`contents.tex:378-386`). -/
theorem scspMeasure_comp_perm_of_unique {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (perm : Equiv.Perm (Fin M))
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (hunique : ∀ j : ℕ, j < M - N → let V := vandermondeMatrix v x
      let st := scspStateAt V minNormSigSelect 1 perm w j
      ∀ hlen : st.active.length = N + 1,
        let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast hlen.symm
        (V.submatrix idx id).rank = N ∧ ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
          (V.submatrix idx id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
          ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
            st.wCurr (idx m₀) / |n₀ m₀| < st.wCurr (idx i) / |n₀ i|) :
    scspMeasure v (x ∘ perm) (Equiv.refl (Fin M)) (w ∘ perm) = scspMeasure v x perm w := by
  have hw_eq := (scspAlgorithm_comp_perm_of_unique (vandermondeMatrix v x) perm hw hunique).2.2
  rw [scspMeasure_def, scspMeasure_def, discreteMeasure_def, discreteMeasure_def,
    show vandermondeMatrix v (x ∘ perm) = (vandermondeMatrix v x).submatrix perm id from by
      ext m q; simp]
  exact (Finset.sum_congr rfl fun m _ ↦ by rw [hw_eq m]; rfl).trans (Equiv.sum_comp perm _)

end MeasureOperatorAndPermutation

/-! ### 3. Assumption 1 (`assum:scsp`) -/

section Assumptions

/-- Assumption 1 (`\label{assum:scsp}`, `contents.tex:346-355`): standing nondegeneracy,
Chebyshev-system, $L^1(\mu_X)$-nonvanishing, and unique-minimizer hypotheses on
`(μX, v, x, perm, w)` for `SCSP` stability. -/
structure SCSPAssumptions {X : Type*} [MeasurableSpace X] (μX : Measure X)
    {M N : ℕ} (v : Fin N → X → ℝ) (x : Fin M → X) (perm : Equiv.Perm (Fin M))
    (w : Fin M → ℝ) : Prop where
  /-- Ambient subspace dimension $N \ge 1$ (`[N]` nonempty in `contents.tex:18`, `eq:nu-def`). -/
  dim_pos : 1 ≤ N
  /-- Initial support size $M \ge N$ (`contents.tex:310`). -/
  dim_le : N ≤ M
  /-- Distinctness of initial support points `x`. -/
  nodes_injective : Function.Injective x
  /-- Strict positivity of initial weights `w`. -/
  weights_pos : ∀ m : Fin M, 0 < w m
  /-- Chebyshev system property of $\mathbf{V}$ (`contents.tex:349`). -/
  chebyshev : IsChebyshevSystem (vandermondeMatrix v x)
  /-- Positive $L^1(\mu_X)$ norms for all basis functions (`eq:UD-def`). -/
  basis_l1_pos : ∀ n : Fin N, 0 < ∫ z, |v n z| ∂μX
  /-- Uniqueness of minimum-ratio pruning target at each step (`\eqref{eq:sigselect-example}`). -/
  unique_minimizer : ∀ j : ℕ, j < M - N →
    let V := vandermondeMatrix v x
    let st := scspStateAt V minNormSigSelect 1 perm w j
    ∀ hlen : st.active.length = N + 1,
      let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast hlen.symm
      ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
        (V.submatrix idx id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
        ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
          st.wCurr (idx m₀) / |n₀ m₀| < st.wCurr (idx i) / |n₀ i|

private lemma scspAssumptions_rank_and_unique {X : Type*} [MeasurableSpace X]
    {μX : Measure X} {M N : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X}
    {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ} (hA : SCSPAssumptions μX v x perm w) :
    ∀ j : ℕ, j < M - N → let V := vandermondeMatrix v x
      let st := scspStateAt V minNormSigSelect 1 perm w j
      ∀ hlen : st.active.length = N + 1,
        let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast hlen.symm
        (V.submatrix idx id).rank = N ∧ ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
          (V.submatrix idx id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
          ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
            st.wCurr (idx m₀) / |n₀ m₀| < st.wCurr (idx i) / |n₀ i| := fun j hj hlen ↦
  ⟨(hA.chebyshev.rank_submatrix_eq ((List.nodup_iff_injective_get.mp
    (scspInvariant_iff.mp (scspLoop_invariant (vandermondeMatrix v x) minNormSigSelect (le_refl 1)
      perm hA.weights_pos j)).1).comp (Fin.cast_injective _)) (Nat.le_succ N)).1,
    hA.unique_minimizer j hj hlen⟩

/-- Exact `M - N` step count and final state invariants under `SCSPAssumptions`
(`appendix.tex:1-13`). -/
theorem SCSPAssumptions.exact_steps {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) :
    scspAlgorithmSteps (vandermondeMatrix v x) minNormSigSelect (le_refl 1) perm w = M - N ∧
      scspAlgorithm (vandermondeMatrix v x) minNormSigSelect (le_refl 1) perm w =
        (let st := scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w (M - N)
        (st.active.toFinset, fun m ↦ if m ∈ st.active then st.wCurr m else 0)) ∧
      (∀ j : ℕ, j < M - N →
        (scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w j).active.length = N + 1 ∧
        (scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w j).stream =
          (List.ofFn perm).drop (N + 1 + j)) ∧
      (scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w (M - N)).stream = [] ∧
      (scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w (M - N)).active.length = N :=
  have h := scspAlgorithm_exact_steps_of_unique (vandermondeMatrix v x) perm hA.weights_pos
    (scspAssumptions_rank_and_unique hA)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by simpa [min_eq_left hA.dim_le] using h.2.2.2.2⟩

/-- Total mass of $\mu_M$ is strictly positive under `SCSPAssumptions`. -/
theorem SCSPAssumptions.tvNorm_pos {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) : 0 < tvNorm (discreteMeasure x w) := by
  rw [tvNorm_discreteMeasure x (fun m ↦ (hA.weights_pos m).le)]
  exact Finset.sum_pos (fun m _ ↦ hA.weights_pos m)
    ⟨⟨0, lt_of_lt_of_le hA.dim_pos hA.dim_le⟩, Finset.mem_univ _⟩

/-- Total mass of $\nu = \mathrm{SCSP}(\mu_M, V, \Sigma)$ is strictly positive under
`SCSPAssumptions` (`\eqref{eq:nu-def}`). -/
theorem SCSPAssumptions.tvNorm_scspMeasure_pos {X : Type*} [MeasurableSpace X] {μX : Measure X}
    {M N : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) : 0 < tvNorm (scspMeasure v x perm w) := by
  let alg := scspAlgorithm (vandermondeMatrix v x) minNormSigSelect (le_refl 1) perm w
  have hspec := scspAlgorithm_spec (vandermondeMatrix v x) minNormSigSelect (le_refl 1) perm
    hA.weights_pos
  have hcard : alg.1.card = N := by
    rw [show alg = _ from hA.exact_steps.2.1]; dsimp only
    rw [List.toFinset_card_of_nodup (scspInvariant_iff.mp (scspLoop_invariant
      (vandermondeMatrix v x) minNormSigSelect (le_refl 1) perm hA.weights_pos (M - N))).1,
      hA.exact_steps.2.2.2.2]
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le hA.dim_pos hcard.ge)
  have hw_nn (m : Fin M) : 0 ≤ alg.2 m := by
    by_cases hm : m ∈ alg.1 <;> [exact (hspec.2.1 m hm).le; rw [hspec.2.2.1 m hm]]
  rw [scspMeasure_def, tvNorm_discreteMeasure x hw_nn]
  exact lt_of_lt_of_le (hspec.2.1 m₀ hm₀) (Finset.single_le_sum (fun m _ ↦ hw_nn m)
    (Finset.mem_univ m₀))

/-- Output weight equivariance of `scspAlgorithm` under `SCSPAssumptions`
(`contents.tex:378-386`). -/
theorem scspAlgorithm_comp_perm {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) (m : Fin M) :
    (scspAlgorithm (vandermondeMatrix v (x ∘ perm)) minNormSigSelect (le_refl 1)
      (Equiv.refl (Fin M)) (w ∘ perm)).2 m =
      (scspAlgorithm (vandermondeMatrix v x) minNormSigSelect (le_refl 1) perm w).2 (perm m) := by
  rw [show vandermondeMatrix v (x ∘ perm) = (vandermondeMatrix v x).submatrix perm id from by
    ext a b; simp]
  exact (scspAlgorithm_comp_perm_of_unique (vandermondeMatrix v x) perm hA.weights_pos
    (scspAssumptions_rank_and_unique hA)).2.2 m

/-- Measure-level permutation invariance of `scspMeasure` under `SCSPAssumptions`
(`contents.tex:378-386`). -/
theorem scspMeasure_comp_perm {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) :
    scspMeasure v (x ∘ perm) (Equiv.refl (Fin M)) (w ∘ perm) = scspMeasure v x perm w :=
  scspMeasure_comp_perm_of_unique v x perm hA.weights_pos (scspAssumptions_rank_and_unique hA)

/-- `SCSPAssumptions` transports along `perm` to `(x ∘ perm, Equiv.refl (Fin M), w ∘ perm)`. -/
theorem SCSPAssumptions.comp_perm {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) :
    SCSPAssumptions μX v (x ∘ perm) (Equiv.refl (Fin M)) (w ∘ perm) := by
  refine ⟨hA.dim_pos, hA.dim_le, hA.nodes_injective.comp perm.injective,
    fun m ↦ hA.weights_pos (perm m), ?_, hA.basis_l1_pos, ?_⟩
  · rw [isChebyshevSystem_iff]; intro S hS
    rw [show (vandermondeMatrix v (x ∘ perm)).submatrix (S.orderEmbOfFin hS) id =
      (vandermondeMatrix v x).submatrix (perm ∘ S.orderEmbOfFin hS) id from by ext i j; simp]
    exact hA.chebyshev.det_ne_zero (perm.injective.comp (S.orderEmbOfFin hS).injective)
  · intro j hj V₁ st₁ hlen₁
    have hV : vandermondeMatrix v (x ∘ perm) = (vandermondeMatrix v x).submatrix perm id := by
      ext a b; simp
    let st₂ := scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w j
    obtain ⟨hact_j, hw_j, -⟩ : st₂.active = st₁.active.map perm ∧
        (∀ m, st₁.wCurr m = st₂.wCurr (perm m)) ∧ st₂.stream = st₁.stream.map perm := by
      simpa only [st₁, V₁, hV] using (scspAlgorithm_comp_perm_of_unique (vandermondeMatrix v x)
        perm hA.weights_pos (scspAssumptions_rank_and_unique hA)).1 j hj.le
    have hlen₂ : st₂.active.length = N + 1 := by rw [hact_j, List.length_map]; exact hlen₁
    obtain ⟨n₀, m₀, hn₀_ne, hn₀_ker, hm₀_ne, hlt⟩ := hA.unique_minimizer j hj hlen₂
    let idx₁ : Fin (N + 1) → Fin M := st₁.active.get ∘ Fin.cast hlen₁.symm
    let idx₂ : Fin (N + 1) → Fin M := st₂.active.get ∘ Fin.cast hlen₂.symm
    have hidx : ∀ i, idx₂ i = perm (idx₁ i) := list_get_map_cast perm hact_j hlen₁ hlen₂
    have hsub : V₁.submatrix idx₁ id = (vandermondeMatrix v x).submatrix idx₂ id := by
      ext a b; simp [V₁, hidx a]
    refine ⟨n₀, m₀, hn₀_ne, hsub ▸ hn₀_ker, hm₀_ne, fun i hi hni ↦ ?_⟩
    rw [hw_j (idx₁ m₀), hw_j (idx₁ i), ← hidx m₀, ← hidx i]; exact hlt i hi hni

end Assumptions

/-! ### 4. Admissible Perturbations `P_\tau(\mu_M, \Sigma)` and Eq. (17) -/

section AdmissiblePerturbations

/-- Admissible perturbation $(\widetilde{\mu}, \widetilde{\Sigma}) \in P_\tau(\mu_M, \Sigma)$
(`\label{def:muM-perturbations}`, `\eqref{eq:muM-perturbations}`, `contents.tex:365-374`), where
`seqTilde : Fin Mtilde → X` lists $\mathrm{supp}(\widetilde{\mu})$ in order $\widetilde{\Sigma}$
extending $x \circ \Sigma$ on the first $M$ positions and placing newly added support points
in $X_\tau(V)$. -/
def IsAdmissibleScspPerturbation {X : Type*} [MeasurableSpace X] (μX : Measure X)
    {M N Mtilde : ℕ} (v : Fin N → X → ℝ) (x : Fin M → X) (perm : Equiv.Perm (Fin M))
    (τ : ℝ) (μtilde : Measure X) (seqTilde : Fin Mtilde → X) : Prop :=
  IsFinitelySupportedMeasure μtilde ∧ Function.Injective seqTilde ∧
  Set.range seqTilde = ↑(discreteSupport μtilde) ∧
  ∃ hMM : M ≤ Mtilde, (∀ i : Fin M, seqTilde (Fin.castLE hMM i) = x (perm i)) ∧
    ∀ z ∈ discreteSupport μtilde, z ∉ Set.range x → z ∈ xTau μX v τ

/-- Definitional unfolding of `IsAdmissibleScspPerturbation`. -/
theorem isAdmissibleScspPerturbation_def {X : Type*} [MeasurableSpace X] (μX : Measure X)
    {M N Mtilde : ℕ} (v : Fin N → X → ℝ) (x : Fin M → X) (perm : Equiv.Perm (Fin M))
    (τ : ℝ) (μtilde : Measure X) (seqTilde : Fin Mtilde → X) :
    IsAdmissibleScspPerturbation μX v x perm τ μtilde seqTilde ↔
      IsFinitelySupportedMeasure μtilde ∧ Function.Injective seqTilde ∧
      Set.range seqTilde = ↑(discreteSupport μtilde) ∧
      ∃ hMM : M ≤ Mtilde, (∀ i : Fin M, seqTilde (Fin.castLE hMM i) = x (perm i)) ∧
        ∀ z ∈ discreteSupport μtilde, z ∉ Set.range x → z ∈ xTau μX v τ := by rfl

/-- Characterization of `IsAdmissibleScspPerturbation`. -/
@[simp, grind =]
theorem isAdmissibleScspPerturbation_iff {X : Type*} [MeasurableSpace X] {μX : Measure X}
    {M N Mtilde : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)}
    {τ : ℝ} {μtilde : Measure X} {seqTilde : Fin Mtilde → X} :
    IsAdmissibleScspPerturbation μX v x perm τ μtilde seqTilde ↔
      IsFinitelySupportedMeasure μtilde ∧ Function.Injective seqTilde ∧
      Set.range seqTilde = ↑(discreteSupport μtilde) ∧
      ∃ hMM : M ≤ Mtilde, (∀ i : Fin M, seqTilde (Fin.castLE hMM i) = x (perm i)) ∧
        ∀ z ∈ discreteSupport μtilde, z ∉ Set.range x → z ∈ xTau μX v τ := by rfl

/-- Zero-padded weight vector $\mathbf{w}_{\mathrm{pad}} \in \mathbb{R}^{\widetilde{M}}$ matching
$w_{\Sigma(m)}$ on $m < M$ and `0` on $M \leq m < \widetilde{M}$ (`appendix.tex:50-53`). -/
def scspPaddedWeight {M Mtilde : ℕ} (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ)
    (m : Fin Mtilde) : ℝ :=
  if hm : m.1 < M then w (perm ⟨m.1, hm⟩) else 0

/-- Definitional unfolding of `scspPaddedWeight`. -/
theorem scspPaddedWeight_def {M Mtilde : ℕ} (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ)
    (m : Fin Mtilde) :
    scspPaddedWeight perm w m = if hm : m.1 < M then w (perm ⟨m.1, hm⟩) else 0 := by rfl

/-- Value of `scspPaddedWeight` on the first `M` positions `Fin.castLE hMM i`. -/
@[simp, grind =]
theorem scspPaddedWeight_castLE {M Mtilde : ℕ} (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ)
    (hMM : M ≤ Mtilde) (i : Fin M) : scspPaddedWeight perm w (Fin.castLE hMM i) = w (perm i) := by
  simp [scspPaddedWeight, i.isLt]

/-- Value of `scspPaddedWeight` on newly added tail positions `M ≤ m.1`. -/
@[simp, grind =]
theorem scspPaddedWeight_of_le {M Mtilde : ℕ} (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ)
    {m : Fin Mtilde} (hm : M ≤ m.1) : scspPaddedWeight perm w m = 0 := by
  simp [scspPaddedWeight, not_lt.mpr hm]

/-- Total weight $\sum_{q = M + 1}^{\widetilde{M}} \widetilde{w}_q$ placed on newly added nodes
in an admissible perturbation (`\eqref{eq:wtilde-1}`, `appendix.tex:61`). -/
noncomputable def scspTailSupportWeight {X : Type*} [MeasurableSpace X] (M : ℕ)
    {Mtilde : ℕ} (μtilde : Measure X) (seqTilde : Fin Mtilde → X) : ℝ :=
  ∑ m : Fin Mtilde, if M ≤ m.1 then μtilde.real {seqTilde m} else 0

/-- Definitional unfolding of `scspTailSupportWeight`. -/
theorem scspTailSupportWeight_def {X : Type*} [MeasurableSpace X] (M : ℕ) {Mtilde : ℕ}
    (μtilde : Measure X) (seqTilde : Fin Mtilde → X) : scspTailSupportWeight M μtilde seqTilde =
      ∑ m : Fin Mtilde, if M ≤ m.1 then μtilde.real {seqTilde m} else 0 := by rfl

private lemma ne_of_castLE_eq_and_le {X : Type*} {M Mtilde : ℕ} {x : Fin M → X}
    {perm : Equiv.Perm (Fin M)} {seqTilde : Fin Mtilde → X} (hinj : Function.Injective seqTilde)
    {hMM : M ≤ Mtilde} (hfirst : ∀ i : Fin M, seqTilde (Fin.castLE hMM i) = x (perm i))
    {m : Fin Mtilde} (hm : M ≤ m.1) (k : Fin M) : seqTilde m ≠ x k := fun hkx ↦ by
  have h1 : seqTilde m = seqTilde (Fin.castLE hMM (perm.symm k)) := by
    rw [hfirst (perm.symm k), perm.apply_symm_apply, hkx]
  have hlt : m.1 < M := (hinj h1) ▸ (perm.symm k).isLt; omega

/-- Every tail node ($M \leq q < \widetilde{M}$) of an admissible perturbation lies outside
$\mathrm{supp}(\mu_M)$ and hence inside $X_\tau(V)$. -/
theorem mem_xTau_of_le_of_isAdmissibleScspPerturbation {X : Type*} [MeasurableSpace X]
    {μX : Measure X} {M N Mtilde : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X}
    {perm : Equiv.Perm (Fin M)} {τ : ℝ} {μtilde : Measure X} {seqTilde : Fin Mtilde → X}
    (hAdm : IsAdmissibleScspPerturbation μX v x perm τ μtilde seqTilde)
    {q : Fin Mtilde} (hq : M ≤ q.1) : seqTilde q ∈ xTau μX v τ :=
  let ⟨_, hinj, hrange, _, hfirst, htail⟩ := hAdm
  htail (seqTilde q) (Finset.mem_coe.mp (hrange ▸ ⟨q, rfl⟩)) fun ⟨j, hj⟩ ↦
    ne_of_castLE_eq_and_le hinj hfirst hq j hj.symm

/-- Weight representation, tail-node $X_\tau(V)$ membership, and total-variation weight bounds
(`\eqref{eq:wtilde-1}`, `appendix.tex:55-63`) for an admissible perturbation
$\widetilde{\mu} \in P_\tau(\mu_M, \Sigma)$ satisfying $d_{\mathrm{TV}}(\mu_M, \widetilde{\mu})
< 1 / 3$. -/
theorem admissible_perturbation_weights_bound {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {μX : Measure X} {M N Mtilde : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} (hx : Function.Injective x)
    {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m)
    {τ : ℝ} {μtilde : Measure X} [IsFiniteMeasure μtilde] {seqTilde : Fin Mtilde → X}
    (hAdm : IsAdmissibleScspPerturbation μX v x perm τ μtilde seqTilde)
    (hdTV : dTV (discreteMeasure x w) μtilde < 1 / 3) :
    let wTilde : Fin Mtilde → ℝ := fun m ↦ μtilde.real {seqTilde m}
    let wPad : Fin Mtilde → ℝ := scspPaddedWeight perm w
    (∀ m : Fin Mtilde, 0 < wTilde m) ∧ μtilde = discreteMeasure seqTilde wTilde ∧
    (∑ m : Fin Mtilde, |wPad m - wTilde m| ≤
      3 * tvNorm (discreteMeasure x w) * dTV (discreteMeasure x w) μtilde) ∧
    (∀ q : Fin Mtilde, M ≤ q.1 → seqTilde q ∈ xTau μX v τ) ∧
    ∃ hMM : M ≤ Mtilde, (∀ i : Fin M, seqTilde (Fin.castLE hMM i) = x (perm i)) ∧
      (∑ i : Fin M, |w (perm i) - wTilde (Fin.castLE hMM i)| +
        scspTailSupportWeight M μtilde seqTilde ≤
          3 * tvNorm (discreteMeasure x w) * dTV (discreteMeasure x w) μtilde) := by
  classical
  have hAdm' := hAdm; rcases hAdm with ⟨hfs, hinj, hrange, hMM, hfirst, _⟩
  have hw_pos : ∀ m : Fin Mtilde, 0 < μtilde.real {seqTilde m} := fun m ↦
    discreteSupport_pos hfs (Finset.mem_coe.mp (hrange ▸ ⟨m, rfl⟩))
  have hμ_eq : μtilde = discreteMeasure seqTilde (fun m ↦ μtilde.real {seqTilde m}) := by
    have hsupp : discreteSupport μtilde = Finset.univ.image seqTilde := by
      ext z; rw [← Finset.mem_coe, ← hrange]; simp [Set.mem_range]
    conv_lhs => rw [eq_discreteFinsetMeasure_discreteSupport hfs, hsupp,
      discreteFinsetMeasure_def, Finset.sum_image (fun _ _ _ _ hab ↦ hinj hab)]
    rw [discreteMeasure_def]
  have hpad (m : Fin Mtilde) :
      scspPaddedWeight perm w m = (discreteMeasure x w).real {seqTilde m} := by
    by_cases hm : m.1 < M
    · rw [show m = Fin.castLE hMM ⟨m.1, hm⟩ from rfl, scspPaddedWeight_castLE,
        hfirst ⟨m.1, hm⟩, discreteMeasure_real_singleton_of_injective hx hw (perm ⟨m.1, hm⟩)]
    · rw [scspPaddedWeight_of_le perm w (not_lt.mp hm), discreteMeasure_real_singleton]
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      simp [(ne_of_castLE_eq_and_le hinj hfirst (not_lt.mp hm) k).symm]
  have hsum_bound : ∑ m : Fin Mtilde, |scspPaddedWeight perm w m - μtilde.real {seqTilde m}| ≤
      3 * tvNorm (discreteMeasure x w) * dTV (discreteMeasure x w) μtilde := by
    rw [Finset.sum_congr rfl fun m _ ↦ by rw [hpad m],
      ← Finset.sum_image (f := fun z ↦ |(discreteMeasure x w).real {z} - μtilde.real {z}|)
        (fun _ _ _ _ hab ↦ hinj hab)]
    exact sum_abs_sub_le_three_mul (isFinitelySupportedMeasure_discreteMeasure x hw) hfs hdTV _
  have hsplit : ∑ m : Fin Mtilde, |scspPaddedWeight perm w m - μtilde.real {seqTilde m}| =
      (∑ i : Fin M, |w (perm i) - μtilde.real {seqTilde (Fin.castLE hMM i)}|) +
        scspTailSupportWeight M μtilde seqTilde := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin Mtilde)) (·.1 < M),
      scspTailSupportWeight_def, ← Finset.sum_filter]
    congr 1
    · refine Finset.sum_bij (fun m hm ↦ ⟨m.1, (Finset.mem_filter.mp hm).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.injEq .. |>.mp hab))
        (fun i _ ↦ ⟨Fin.castLE hMM i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
        fun m hm ↦ by simp [scspPaddedWeight_def, (Finset.mem_filter.mp hm).2]
    · refine Finset.sum_congr (by ext m; simp [not_lt]) fun m hm ↦ ?_
      rw [scspPaddedWeight_of_le perm w (Finset.mem_filter.mp hm).2, zero_sub, abs_neg,
        abs_of_pos (hw_pos m)]
  exact ⟨hw_pos, hμ_eq, hsum_bound, fun _ ↦ mem_xTau_of_le_of_isAdmissibleScspPerturbation hAdm',
    hMM, hfirst, hsplit ▸ hsum_bound⟩

end AdmissiblePerturbations

/-! ### 5. Matrix Normalization and Phase 2 Cokernel Bound -/

section MatrixNormalizationAndCokernel

/-- Diagonal $L^1(\mu_X)$-norm scaling matrix $\mathbf{D} = \mathrm{diag}(\|v_1\|_{L^1(\mu_X)},
\dots, \|v_N\|_{L^1(\mu_X)})$ (`\eqref{eq:UD-def}`, `appendix.tex:38-39`). -/
noncomputable def basisL1Diag {X : Type*} [MeasurableSpace X] (μX : Measure X) {N : ℕ}
    (v : Fin N → X → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun q ↦ ∫ z, |v q z| ∂μX)

/-- Definitional unfolding of `basisL1Diag`. -/
theorem basisL1Diag_def {X : Type*} [MeasurableSpace X] (μX : Measure X) {N : ℕ}
    (v : Fin N → X → ℝ) : basisL1Diag μX v = Matrix.diagonal (fun q ↦ ∫ z, |v q z| ∂μX) := by rfl

/-- Invertibility of `basisL1Diag μX v` when all basis functions have strictly positive
$L^1(\mu_X)$ norm. -/
theorem isUnit_basisL1Diag {X : Type*} [MeasurableSpace X] (μX : Measure X) {N : ℕ}
    (v : Fin N → X → ℝ) (hl1 : ∀ q : Fin N, 0 < ∫ z, |v q z| ∂μX) :
    IsUnit (basisL1Diag μX v) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, basisL1Diag_def, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun q _ ↦ (hl1 q).ne'

/-- Column-normalized $N \times N$ basis submatrix $\mathbf{U} = \mathbf{V}_{S_0*}\mathbf{D}^{-1}$
(`\eqref{eq:UD-def}`, `appendix.tex:38-39`). -/
noncomputable def normalizedBasisSubmatrix {X : Type*} [MeasurableSpace X] (μX : Measure X)
    {N : ℕ} (v : Fin N → X → ℝ) (z : Fin N → X) : Matrix (Fin N) (Fin N) ℝ :=
  vandermondeMatrix v z * (basisL1Diag μX v)⁻¹

/-- Definitional unfolding of `normalizedBasisSubmatrix`. -/
theorem normalizedBasisSubmatrix_def {X : Type*} [MeasurableSpace X] (μX : Measure X)
    {N : ℕ} (v : Fin N → X → ℝ) (z : Fin N → X) :
    normalizedBasisSubmatrix μX v z = vandermondeMatrix v z * (basisL1Diag μX v)⁻¹ := by rfl

/-- Invertibility of `normalizedBasisSubmatrix μX v z` when `vandermondeMatrix v z` is nonsingular
and all basis functions have strictly positive $L^1(\mu_X)$ norm (`appendix.tex:40-41`). -/
theorem isUnit_normalizedBasisSubmatrix {X : Type*} [MeasurableSpace X] (μX : Measure X)
    {N : ℕ} (v : Fin N → X → ℝ) (z : Fin N → X)
    (hdet : (vandermondeMatrix v z).det ≠ 0) (hl1 : ∀ q : Fin N, 0 < ∫ t, |v q t| ∂μX) :
    IsUnit (normalizedBasisSubmatrix μX v z) :=
  normalizedBasisSubmatrix_def μX v z ▸
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)).mul
      (Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_basisL1Diag μX v hl1))

/-- Operator 2-norm $\|\mathbf{U}^{-1}\|_2$ of the inverse normalized basis submatrix
(`appendix.tex:46-48, 118`). -/
noncomputable def invNormalizedNorm {X : Type*} [MeasurableSpace X] (μX : Measure X)
    {N : ℕ} (v : Fin N → X → ℝ) (z : Fin N → X) : ℝ :=
  ‖((normalizedBasisSubmatrix μX v z)⁻¹).toEuclideanLin.toContinuousLinearMap‖

/-- Definitional unfolding of `invNormalizedNorm`. -/
theorem invNormalizedNorm_def {X : Type*} [MeasurableSpace X] (μX : Measure X)
    {N : ℕ} (v : Fin N → X → ℝ) (z : Fin N → X) : invNormalizedNorm μX v z =
      ‖((normalizedBasisSubmatrix μX v z)⁻¹).toEuclideanLin.toContinuousLinearMap‖ := by rfl

/-- Transpose operator-norm inequality in Euclidean space:
$\|\mathbf{A}^T \mathbf{y}\|_2 \leq \|\mathbf{A}\|_2 \|\mathbf{y}\|_2$
(`appendix.tex:118`). -/
theorem euclideanSpace_norm_transpose_mulVec_le {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) (y : Fin M → ℝ) :
    ‖WithLp.toLp 2 (Aᵀ *ᵥ y)‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖WithLp.toLp 2 y‖ := by
  let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Aᵀ *ᵥ y)
  let w : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 y
  by_cases hu : ‖u‖ = 0
  · rw [hu]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · have hinner : ‖u‖ ^ 2 = inner ℝ (A.toEuclideanLin u) w := by
      rw [← real_inner_self_eq_norm_sq u, PiLp.inner_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      calc ∑ j : Fin N, u.ofLp j * u.ofLp j
          = ∑ j : Fin N, u.ofLp j * ∑ i : Fin M, A i j * w.ofLp i :=
            Finset.sum_congr rfl fun j _ ↦ by simp [u, w, Matrix.mulVec, dotProduct]
        _ = ∑ i : Fin M, w.ofLp i * (A.toEuclideanLin u).ofLp i := by
            simp only [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change _ = w.ofLp i * (A *ᵥ u.ofLp) i
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hcs : ‖u‖ ^ 2 ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖u‖ * ‖w‖ :=
      hinner ▸ (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (A.toEuclideanLin.toContinuousLinearMap.le_opNorm u) (norm_nonneg w))
    exact le_of_mul_le_mul_right (by nlinarith) (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu))

/-- Phase 2 cokernel ratio bound (`appendix.tex:108-119`): if $\mathbf{V}_z$ is nonsingular,
$x_{\mathrm{new}} \in X_\tau(V)$ with $\tau > 0$, all basis $L^1(\mu_X)$ norms are positive,
and $\mathbf{n} \in \ker(\mathbf{V}_{\mathrm{snoc}(z, x_{\mathrm{new}})\ast}^T) \setminus \{0\}$,
then $n_{N+1} \neq 0$ and
$|n_\ell / n_{N+1}| \leq \sqrt{N} \|\mathbf{U}^{-1}\|_2 / \tau$ for every $\ell \in [N]$. -/
theorem phase2_cokernel_entry_ratio_le {X : Type*} [MeasurableSpace X] {μX : Measure X}
    {N : ℕ} {v : Fin N → X → ℝ} {z : Fin N → X} {xNew : X} {τ : ℝ}
    (hdet : (vandermondeMatrix v z).det ≠ 0) (hτ : 0 < τ) (hxNew : xNew ∈ xTau μX v τ)
    (hl1 : ∀ q : Fin N, 0 < ∫ t, |v q t| ∂μX)
    {n : Fin (N + 1) → ℝ} (hn_ne : n ≠ 0)
    (hn_ker : (vandermondeMatrix v (Fin.snoc z xNew))ᵀ *ᵥ n = 0) :
    n (Fin.last N) ≠ 0 ∧ ∀ l : Fin N,
      |n l.castSucc / n (Fin.last N)| ≤ Real.sqrt N * invNormalizedNorm μX v z / τ := by
  have hlast : n (Fin.last N) ≠ 0 := ker_transpose_entry_ne_zero_of_submatrix_det_ne_zero hn_ne
    hn_ker ((by ext i q; simp [Fin.succAbove_last] :
      (vandermondeMatrix v (Fin.snoc z xNew)).submatrix (Fin.last N).succAbove id =
        vandermondeMatrix v z) ▸ hdet)
  refine ⟨hlast, fun l ↦ ?_⟩
  let D := basisL1Diag μX v; let U := normalizedBasisSubmatrix μX v z
  let y : Fin N → ℝ := fun i ↦ n i.castSucc / n (Fin.last N)
  let dVec : Fin N → ℝ := fun q ↦ -(v q xNew / ∫ t, |v q t| ∂μX)
  have hD_inv : D⁻¹ = Matrix.diagonal (fun q ↦ (∫ t, |v q t| ∂μX)⁻¹) := Matrix.inv_eq_right_inv
    (by dsimp only [D]; rw [basisL1Diag_def, Matrix.diagonal_mul_diagonal]
        ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab, (hl1 _).ne'])
  have hV_eq : (vandermondeMatrix v z)ᵀ *ᵥ y = fun q ↦ -v q xNew := by
    ext q; have hq0 := congrFun hn_ker q
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_castSucc] at hq0
    have h1 : (∑ i : Fin N, v q (z i) * n i.castSucc) / n (Fin.last N) = -v q xNew := by
      rw [div_eq_iff hlast]; linarith [by simpa [vandermondeMatrix_apply] using hq0]
    rw [← h1, Finset.sum_div]; simp [Matrix.mulVec, dotProduct, y, mul_div_assoc]
  have hU_eq : Uᵀ *ᵥ y = dVec := by
    rw [show Uᵀ = D⁻¹ * (vandermondeMatrix v z)ᵀ from by dsimp only [U]; rw
      [normalizedBasisSubmatrix_def, Matrix.transpose_mul, hD_inv, Matrix.diagonal_transpose],
      ← Matrix.mulVec_mulVec, hV_eq, hD_inv]
    ext q; simp [dVec, Matrix.mulVec_diagonal, div_eq_mul_inv, mul_comm]
  have hy_eq : y = (U⁻¹)ᵀ *ᵥ dVec := by
    rw [← hU_eq, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv U
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_normalizedBasisSubmatrix μX v z hdet hl1)),
      Matrix.transpose_one, Matrix.one_mulVec]
  have hcoord : |y l| ≤ invNormalizedNorm μX v z * ‖WithLp.toLp 2 dVec‖ := by
    refine (?_ : |y l| ≤ ‖WithLp.toLp 2 ((U⁻¹)ᵀ *ᵥ dVec)‖).trans
      (by simpa [invNormalizedNorm_def] using euclideanSpace_norm_transpose_mulVec_le (U⁻¹) dVec)
    rw [← hy_eq]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 y) l
  have hd_norm : ‖WithLp.toLp 2 dVec‖ ≤ Real.sqrt N / τ := by
    rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_sqrt ((Finset.sum_le_sum (g := fun _ ↦ (1 / τ) ^ 2) fun q _ ↦ by
      rw [Real.norm_eq_abs]; simp only [dVec, abs_neg, abs_div, abs_of_pos (hl1 q)]
      exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (hl1 q).le)
        (xTau_basis_le hxNew q (hl1 q)) 2).trans_eq
          (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))).trans_eq <| by
      rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (one_div_nonneg.mpr hτ.le)]; ring
  exact (hcoord.trans (mul_le_mul_of_nonneg_left hd_norm (norm_nonneg _))).trans_eq (by ring)

end MatrixNormalizationAndCokernel

end Papers.arxiv_2510_14916
