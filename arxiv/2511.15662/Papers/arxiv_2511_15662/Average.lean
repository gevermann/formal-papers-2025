module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Zhi Fu, Vadim Kaloshin,
   Zhiqiang Li, Carlangelo Liverani, "Normal distribution of Lyapunov exponents of periodic
   orbits for expanding circle maps", arXiv:2511.15662, https://arxiv.org/abs/2511.15662.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15662.Defs
public import Papers.arxiv_2511_15662.Partition
public import PaperLib.Dynamics.Circle.ExpandingTransferOperator
public import PaperLib.Dynamics.Circle.SmoothExpandingMap

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Periodic-Point Expectation Asymptotics via the Transfer Operator

Section 3 of `Normal_distribution_final.tex` (`arXiv:2511.15662`): orbit-permutation invariance
on $\mathrm{Fix}(f^n)$, transfer-operator approximation of $\mathbb{E}(\chi_n)$, spectral
decomposition of the Ruelle transfer operator $\mathcal{L}$, and exponential convergence
$\mathbb{E}(\chi_n) = \overline{\chi} + \mathcal{O}(K^{-n})$ and
$\mathbb{E}(\hat{\chi}_n) = \mathcal{O}(K^{-n})$.

## Main declarations

- `Papers.arxiv_2511_15662.sum_periodicFixPts_comp_iterate`,
  `Papers.arxiv_2511_15662.sum_partitionFixPt_eq_sum_periodicFixPts`,
  `Papers.arxiv_2511_15662.sum_partitionFixPt_comp_iterate`,
  `Papers.arxiv_2511_15662.sum_partitionFixPt_birkhoffLogDerivAvg_eq_sum_lyapunovObservable`:
  orbit-permutation invariance on $\mathrm{Fix}(f^n)$ and reduction of the Birkhoff-average sum
  $\sum_{\mathfrak{p} \in \mathbb{P}_n} g_n(x_{\mathfrak{p}})$ to
  $\sum_{\mathfrak{p} \in \mathbb{P}_n} h(x_{\mathfrak{p}})$.
- `Papers.arxiv_2511_15662.abs_expandingTransferOp_iterate_toCircle_sub_partitionFixPt_sum_le`,
  `Papers.arxiv_2511_15662.inv_expandingDeg_pow_sub_one_le`,
  `Papers.arxiv_2511_15662.lem_E_chi_n`: uniform $C^1$-norm branch-difference bound between
  $\mathcal{L}^n \varphi(z)$ and $\sum_{\mathfrak{p} \in \mathbb{P}_n} \varphi(x_{\mathfrak{p}})$
  and the transfer-operator expectation formula
  $\mathbb{E}(\chi_n) = (K^n - 1)^{-1} \mathcal{L}^n(h)(z) + \mathcal{O}(K^{-n})$.
- `Papers.arxiv_2511_15662.expandingTransferOp_eq_mme_add_rem`,
  `Papers.arxiv_2511_15662.expandingTransferOp_iterate_eq_mme_add_rem`,
  `Papers.arxiv_2511_15662.lem_spectral_decomposition`: spectral decomposition
  $\mathcal{L}(\varphi) = K \cdot \mu(\varphi) + Q(\varphi)$ and its $n$-th iterate with
  uniform $C^1$ remainder bound $\|Q^n(\varphi)\|_{C^1} \le C \|\varphi\|_{C^1}$.
- `Papers.arxiv_2511_15662.abs_periodicExpectation_sub_chiBar_le`,
  `Papers.arxiv_2511_15662.periodicExpectation_centered_eq`,
  `Papers.arxiv_2511_15662.abs_periodicExpectation_centered_le`,
  `Papers.arxiv_2511_15662.tendsto_periodicExpectation`,
  `Papers.arxiv_2511_15662.tendsto_periodicExpectation_centered`,
  `Papers.arxiv_2511_15662.cor_centered_expectation`: exponential convergence rates and
  asymptotic limits for $\mathbb{E}(\chi_n)$ and $\mathbb{E}(\hat{\chi}_n)$.

## Source correspondence

- `Normal_distribution_final.tex` (`arXiv:2511.15662`):
  - `\label{eq:transfer_operator}`: `Dynamics.expandingTransferOp` (used via
    `PaperLib.Dynamics.Circle.ExpandingTransferOperator`).
  - `\label{lem:E(chi_n)}` (including `\label{eq:sum_of_g_n_equal_to_sum_of_h}`):
    `sum_partitionFixPt_birkhoffLogDerivAvg_eq_sum_lyapunovObservable`,
    `abs_expandingTransferOp_iterate_toCircle_sub_partitionFixPt_sum_le`, `lem_E_chi_n`.
  - `\label{lem:spectral_decomposition}`: `expandingTransferOp_eq_mme_add_rem`,
    `expandingTransferOp_iterate_eq_mme_add_rem`, `lem_spectral_decomposition`.
  - `\label{Cor:1}` and `\label{eq:expression_of_expectation}`:
    `abs_periodicExpectation_sub_chiBar_le`, `periodicExpectation_centered_eq`,
    `abs_periodicExpectation_centered_le`, `tendsto_periodicExpectation`,
    `tendsto_periodicExpectation_centered`, `cor_centered_expectation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15662

open Dynamics Filter Function MeasureTheory Set

section OrbitPermutationAndTransferBridge

private lemma sum_periodicFixPts_comp_one {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n)
    {E : Type*} [AddCommMonoid E] (φ : UnitAddCircle → E) :
    ∑ p ∈ (periodicFixPts_finite hf hn).toFinset, φ (f p) =
      ∑ p ∈ (periodicFixPts_finite hf hn).toFinset, φ p := by
  refine Finset.sum_bij' (fun p _ ↦ f p) (fun p _ ↦ f^[n - 1] p)
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Set.Finite.mem_toFinset] at hp ⊢
    exact map_mem_periodicFixPts hp
  · rw [Set.Finite.mem_toFinset] at hp ⊢
    exact iterate_mem_periodicFixPts hp (n - 1)
  · rw [Set.Finite.mem_toFinset, mem_periodicFixPts_iff] at hp
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hn, hp]
  · rw [Set.Finite.mem_toFinset, mem_periodicFixPts_iff] at hp
    rw [← Function.iterate_succ_apply' f, Nat.succ_eq_add_one, Nat.sub_add_cancel hn, hp]

/-- Orbit-permutation invariance on $\mathrm{Fix}(f^n)$: for any $C^2$ expanding circle map
$f$, any $n \ge 1$, and any $k \in \mathbb{N}$, summing $\varphi \circ f^k$ over
`periodicFixPts f n` equals summing $\varphi$ over `periodicFixPts f n`. -/
theorem sum_periodicFixPts_comp_iterate {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {E : Type*} [AddCommMonoid E] (φ : UnitAddCircle → E) :
    ∑ p ∈ (periodicFixPts_finite hf hn).toFinset, φ (f^[k] p) =
      ∑ p ∈ (periodicFixPts_finite hf hn).toFinset, φ p := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp_rw [Function.iterate_succ_apply]
    calc ∑ p ∈ (periodicFixPts_finite hf hn).toFinset, φ (f^[k] (f p))
        = ∑ p ∈ (periodicFixPts_finite hf hn).toFinset, φ (f^[k] p) :=
          sum_periodicFixPts_comp_one hf hn (fun q ↦ φ (f^[k] q))
      _ = ∑ p ∈ (periodicFixPts_finite hf hn).toFinset, φ p := ih

/-- Reindexing identity between sums over `partitionFixPt f n j.1` ($j < K^n - 1$) and sums over
`(periodicFixPts_finite hf hn).toFinset`. -/
theorem sum_partitionFixPt_eq_sum_periodicFixPts {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n)
    {E : Type*} [AddCommMonoid E] (φ : UnitAddCircle → E) :
    ∑ j : Fin (expandingDeg f ^ n - 1), φ (partitionFixPt f n j.1) =
      ∑ p ∈ (periodicFixPts_finite hf hn).toFinset, φ p := by
  classical
  have hset : (periodicFixPts_finite hf hn).toFinset =
      Finset.image (fun j : Fin (expandingDeg f ^ n - 1) ↦ partitionFixPt f n j.1)
        Finset.univ := by
    rw [← Finset.coe_inj, Set.Finite.coe_toFinset]
    exact periodicFixPts_eq_image_fin hf hn
  rw [hset, Finset.sum_image (fun _ _ _ _ heq ↦ injective_partitionFixPt hf hn heq)]

/-- Orbit-permutation invariance over the Markov partition fixed points `partitionFixPt f n j.1`
for $n \ge 1$ and $k \in \mathbb{N}$. -/
theorem sum_partitionFixPt_comp_iterate {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {E : Type*} [AddCommMonoid E] (φ : UnitAddCircle → E) :
    ∑ j : Fin (expandingDeg f ^ n - 1), φ (f^[k] (partitionFixPt f n j.1)) =
      ∑ j : Fin (expandingDeg f ^ n - 1), φ (partitionFixPt f n j.1) := by
  rw [sum_partitionFixPt_eq_sum_periodicFixPts hf hn (fun p ↦ φ (f^[k] p)),
    sum_periodicFixPts_comp_iterate hf hn k φ,
    ← sum_partitionFixPt_eq_sum_periodicFixPts hf hn φ]

/-- Reduction of the Birkhoff-average sum $\sum_{\mathfrak{p} \in \mathbb{P}_n}
g_n(x_{\mathfrak{p}})$ to $\sum_{\mathfrak{p} \in \mathbb{P}_n} h(x_{\mathfrak{p}})$ for
$n \ge 1$. -/
theorem sum_partitionFixPt_birkhoffLogDerivAvg_eq_sum_lyapunovObservable
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ j : Fin (expandingDeg f ^ n - 1), birkhoffLogDerivAvg f n (partitionFixPt f n j.1) =
      ∑ j : Fin (expandingDeg f ^ n - 1),
        (lyapunovObservable f).toCircle (partitionFixPt f n j.1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [birkhoffLogDerivAvg_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hterm : ∀ k ∈ Finset.range n,
      ∑ j : Fin (expandingDeg f ^ n - 1),
          (lyapunovObservable f).toCircle (f^[k] (partitionFixPt f n j.1)) =
        ∑ j : Fin (expandingDeg f ^ n - 1),
          (lyapunovObservable f).toCircle (partitionFixPt f n j.1) := fun k _ ↦
    sum_partitionFixPt_comp_iterate hf hn k (lyapunovObservable f).toCircle
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]

/-- Uniform $C^1$ branch-difference bound: for any $\varphi \in C^1(\mathbb{S}^1)$, $n \ge 1$,
and $z \in \mathbb{T}$,
$|\mathcal{L}^n(\varphi)(z) - \sum_{\mathfrak{p} \in \mathbb{P}_n} \varphi(x_{\mathfrak{p}})| \le
\|\varphi\|_{C^1}$. -/
theorem abs_expandingTransferOp_iterate_toCircle_sub_partitionFixPt_sum_le
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f)
    {n : ℕ} (hn : 1 ≤ n) (φ : CircleC1VectorField) (z : UnitAddCircle) :
    |((expandingTransferOp f)^[n] φ).toCircle z -
        ∑ j : Fin (expandingDeg f ^ n - 1), φ.toCircle (partitionFixPt f n j.1)| ≤ ‖φ‖ := by
  let C₀ : ℝ := sSup ((fun x : ℝ ↦ |φ x|) '' Icc 0 1)
  let C₁ : ℝ := sSup ((fun x : ℝ ↦ |deriv φ x|) '' Icc 0 1)
  have hC₀_bdd : BddAbove ((fun x : ℝ ↦ |φ x|) '' Icc 0 1) :=
    (isCompact_Icc.image φ.continuous_coe.abs).bddAbove
  have hC₁_bdd : BddAbove ((fun x : ℝ ↦ |deriv φ x|) '' Icc 0 1) :=
    (isCompact_Icc.image φ.continuous_deriv.abs).bddAbove
  have hval : ∀ p : UnitAddCircle, |φ.toCircle p| ≤ C₀ := fun p ↦ by
    induction p using QuotientAddGroup.induction_on with | H x =>
    rw [CircleC1VectorField.toCircle_coe, ← φ.map_fract x]
    exact le_csSup hC₀_bdd ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, rfl⟩
  have hder : ∀ u : ℝ, |deriv φ u| ≤ C₁ := fun u ↦ by
    rw [← φ.deriv_fract u]
    exact le_csSup hC₁_bdd ⟨Int.fract u, ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, rfl⟩
  have hC₁_nonneg : 0 ≤ C₁ := (abs_nonneg (deriv φ 0)).trans (hder 0)
  have hbranch : ∀ j : Fin (expandingDeg f ^ n - 1),
      |φ.toCircle ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle) -
          φ.toCircle (partitionFixPt f n j.1)| ≤
        C₁ * |partitionFixPtLift f n j.1 - partitionInvBranch f n j.1 z| := fun j ↦ by
    rw [partitionFixPt_apply, CircleC1VectorField.toCircle_coe, CircleC1VectorField.toCircle_coe,
      abs_sub_comm (partitionFixPtLift f n j.1)]
    have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := ⇑φ)
      (fun t _ ↦ φ.differentiable_coe t)
      (fun t _ ↦ by simpa only [Real.norm_eq_abs] using hder t)
      (mem_univ (partitionFixPtLift f n j.1)) (mem_univ (partitionInvBranch f n j.1 z))
    simpa only [Real.norm_eq_abs] using hmvt
  have hsum_le :
      ∑ j : Fin (expandingDeg f ^ n - 1),
          |φ.toCircle ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle) -
            φ.toCircle (partitionFixPt f n j.1)| ≤ C₁ := by
    calc ∑ j : Fin (expandingDeg f ^ n - 1),
            |φ.toCircle ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle) -
              φ.toCircle (partitionFixPt f n j.1)|
        ≤ ∑ j : Fin (expandingDeg f ^ n - 1),
            C₁ * |partitionFixPtLift f n j.1 - partitionInvBranch f n j.1 z| :=
          Finset.sum_le_sum fun j _ ↦ hbranch j
      _ = C₁ * ∑ j : Fin (expandingDeg f ^ n - 1),
            |partitionFixPtLift f n j.1 - partitionInvBranch f n j.1 z| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C₁ * 1 := mul_le_mul_of_nonneg_left
          (sum_abs_partitionFixPtLift_sub_partitionInvBranch_le_one hf hn z) hC₁_nonneg
      _ = C₁ := mul_one C₁
  rw [expandingTransferOp_iterate_toCircle hf n φ z,
    sum_preimage_iterate_eq_partition hf n z φ.toCircle, add_sub_assoc,
    ← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans ?_
  calc |φ.toCircle ((partitionInvBranch f n (expandingDeg f ^ n - 1) z : ℝ) : UnitAddCircle)| +
          |∑ j : Fin (expandingDeg f ^ n - 1),
            (φ.toCircle ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle) -
              φ.toCircle (partitionFixPt f n j.1))|
      ≤ C₀ + ∑ j : Fin (expandingDeg f ^ n - 1),
          |φ.toCircle ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle) -
            φ.toCircle (partitionFixPt f n j.1)| :=
        add_le_add (hval _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ C₀ + C₁ := add_le_add le_rfl hsum_le
    _ = ‖φ‖ := φ.norm_def.symm

private lemma two_le_expandingDeg_pow {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ≤ (expandingDeg f : ℝ) ^ n := by
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
    _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    _ ≤ (expandingDeg f : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) hK2 n

/-- Elementary degree bound $(K^n - 1)^{-1} \le 2 K^{-n}$ for $K = \mathrm{expandingDeg}(f) \ge 2$
and $n \ge 1$. -/
theorem inv_expandingDeg_pow_sub_one_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) :
    ((expandingDeg f : ℝ) ^ n - 1)⁻¹ ≤ 2 * (expandingDeg f : ℝ)⁻¹ ^ n := by
  have hpow2 : (2 : ℝ) ≤ (expandingDeg f : ℝ) ^ n := two_le_expandingDeg_pow hf hn
  have hsub_pos : (0 : ℝ) < (expandingDeg f : ℝ) ^ n - 1 := by linarith
  have hpow_pos : (0 : ℝ) < (expandingDeg f : ℝ) ^ n := by linarith
  rw [inv_pow, inv_le_iff_one_le_mul₀ hsub_pos]
  calc (1 : ℝ) ≤ ((expandingDeg f : ℝ) ^ n - 1) / (expandingDeg f : ℝ) ^ n * 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpow_pos]
        linarith
    _ = 2 * ((expandingDeg f : ℝ) ^ n)⁻¹ * ((expandingDeg f : ℝ) ^ n - 1) := by ring

end OrbitPermutationAndTransferBridge

section AverageAndSpectralDecomposition

/-- Transfer-operator expectation estimate (`lem:E(chi_n)`): there exists $C > 0$ such that for
all $n \ge 1$ and $z \in \mathbb{T}$,
$|\mathbb{E}(\chi_n) - (K^n - 1)^{-1} \mathcal{L}^n(h)(z)| \le C K^{-n}$. -/
theorem lem_E_chi_n {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ z : UnitAddCircle,
      |periodicExpectation f n id -
        (((expandingDeg f : ℝ) ^ n - 1)⁻¹) *
          ((expandingTransferOp f)^[n] (lyapunovObservable f)).toCircle z| ≤
        C * (expandingDeg f : ℝ)⁻¹ ^ n := by
  refine ⟨2 * ‖lyapunovObservable f‖ + 1, by positivity, fun {n} hn z ↦ ?_⟩
  have hpow2 : (2 : ℝ) ≤ (expandingDeg f : ℝ) ^ n := two_le_expandingDeg_pow hf hn
  have hinv_nonneg : 0 ≤ ((expandingDeg f : ℝ) ^ n - 1)⁻¹ :=
    inv_nonneg.mpr (by linarith)
  have hexp :
      periodicExpectation f n id =
        (((expandingDeg f : ℝ) ^ n - 1)⁻¹) *
          ∑ j : Fin (expandingDeg f ^ n - 1),
            (lyapunovObservable f).toCircle (partitionFixPt f n j.1) := by
    rw [periodicExpectation_eq_partition_sum hf hn id]
    simp only [id_eq]
    rw [sum_partitionFixPt_birkhoffLogDerivAvg_eq_sum_lyapunovObservable hf hn]
  rw [hexp, ← mul_sub, abs_mul, abs_of_nonneg hinv_nonneg, abs_sub_comm]
  have hbd := mul_le_mul (inv_expandingDeg_pow_sub_one_le hf hn)
    (abs_expandingTransferOp_iterate_toCircle_sub_partitionFixPt_sum_le hf hn
      (lyapunovObservable f) z)
    (abs_nonneg _) (by positivity)
  have hpow_nonneg : 0 ≤ (expandingDeg f : ℝ)⁻¹ ^ n := by positivity
  calc (((expandingDeg f : ℝ) ^ n - 1)⁻¹) *
          |((expandingTransferOp f)^[n] (lyapunovObservable f)).toCircle z -
            ∑ j : Fin (expandingDeg f ^ n - 1),
              (lyapunovObservable f).toCircle (partitionFixPt f n j.1)|
      ≤ 2 * (expandingDeg f : ℝ)⁻¹ ^ n * ‖lyapunovObservable f‖ := hbd
    _ = 2 * ‖lyapunovObservable f‖ * (expandingDeg f : ℝ)⁻¹ ^ n := by ring
    _ ≤ (2 * ‖lyapunovObservable f‖ + 1) * (expandingDeg f : ℝ)⁻¹ ^ n := by
        nlinarith [hpow_nonneg]

/-- One-step spectral decomposition of `expandingTransferOp f` in terms of the MME integral and
`expandingSpectralRem f`. -/
theorem expandingTransferOp_eq_mme_add_rem {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1VectorField) :
    expandingTransferOp f φ =
      CircleC1VectorField.const
        ((expandingDeg f : ℝ) *
          ∫ p : UnitAddCircle, φ.toCircle p ∂(expandingCircleMME f)) +
        expandingSpectralRem f φ := by
  rw [expandingTransferOp_eq_proj_add_rem f φ, expandingSpectralProj_apply hf φ]
  congr 1

/-- Iterated spectral decomposition $\mathcal{L}^n(\varphi) = K^n \cdot \mu(\varphi) +
Q^n(\varphi)$ for all $n \ge 1$. -/
theorem expandingTransferOp_iterate_eq_mme_add_rem {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) (φ : CircleC1VectorField) :
    (expandingTransferOp f)^[n] φ =
      CircleC1VectorField.const
        ((expandingDeg f : ℝ) ^ n *
          ∫ p : UnitAddCircle, φ.toCircle p ∂(expandingCircleMME f)) +
        (expandingSpectralRem f)^[n] φ := by
  rw [expandingTransferOp_iterate_eq f hn φ, expandingSpectralProj_apply hf φ]
  congr 1

/-- Spectral decomposition of the Ruelle transfer operator (`lem:spectral_decomposition`):
$\mathcal{L}(\varphi) = K \cdot \mu(\varphi) + Q(\varphi)$ with $Q(\mathbbm{1}) = 0$,
$\mu(Q(\varphi)) = 0$, and uniform $C^1$ bound $\|Q^n(\varphi)\|_{C^1} \le C \|\varphi\|_{C^1}$
for all $n \ge 1$. -/
theorem lem_spectral_decomposition {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) :
    (∀ φ : CircleC1VectorField,
      expandingTransferOp f φ =
        CircleC1VectorField.const
          ((expandingDeg f : ℝ) *
            ∫ p : UnitAddCircle, φ.toCircle p ∂(expandingCircleMME f)) +
          expandingSpectralRem f φ) ∧
    expandingSpectralRem f (CircleC1VectorField.const 1) = 0 ∧
    (∀ φ : CircleC1VectorField,
      ∫ p : UnitAddCircle,
        (expandingSpectralRem f φ).toCircle p ∂(expandingCircleMME f) = 0) ∧
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ φ : CircleC1VectorField,
      ‖(expandingSpectralRem f)^[n] φ‖ ≤ C * ‖φ‖ :=
  ⟨expandingTransferOp_eq_mme_add_rem hf,
   expandingSpectralRem_one f,
   integral_expandingSpectralRem f,
   ⟨2 * Real.exp (expandingDistortionConst f), by positivity,
     fun {n} _ φ ↦ norm_expandingSpectralRem_iterate_le f n φ⟩⟩

/-- Exponential convergence bound $|\mathbb{E}(\chi_n) - \overline{\chi}| \le C K^{-n}$ for
all $n \ge 1$. -/
theorem abs_periodicExpectation_sub_chiBar_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      |periodicExpectation f n id - chiBar f| ≤ C * (expandingDeg f : ℝ)⁻¹ ^ n := by
  obtain ⟨C₁, hC₁_pos, hE⟩ := lem_E_chi_n hf
  obtain ⟨_, _, _, C₂, hC₂_pos, hQ⟩ := lem_spectral_decomposition hf
  refine ⟨C₁ + 2 * |chiBar f| + 2 * (C₂ * ‖lyapunovObservable f‖), by positivity, fun {n} hn ↦ ?_⟩
  have hpow2 : (2 : ℝ) ≤ (expandingDeg f : ℝ) ^ n := two_le_expandingDeg_pow hf hn
  have hsub_ne : (expandingDeg f : ℝ) ^ n - 1 ≠ 0 := by linarith
  have hinv_nonneg : 0 ≤ ((expandingDeg f : ℝ) ^ n - 1)⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv_le := inv_expandingDeg_pow_sub_one_le hf hn
  have hL :
      ((expandingTransferOp f)^[n] (lyapunovObservable f)).toCircle 0 =
        (expandingDeg f : ℝ) ^ n * chiBar f +
          ((expandingSpectralRem f)^[n] (lyapunovObservable f)).toCircle 0 := by
    have heq := congrArg (fun ψ : CircleC1VectorField ↦ ψ 0)
      (expandingTransferOp_iterate_eq_mme_add_rem hf hn (lyapunovObservable f))
    rw [← AddCircle.coe_zero (1 : ℝ), CircleC1VectorField.toCircle_coe,
      CircleC1VectorField.toCircle_coe, heq, CircleC1VectorField.add_apply,
      CircleC1VectorField.const_apply, ← chiBar_def f]
  set q₀ : ℝ := ((expandingSpectralRem f)^[n] (lyapunovObservable f)).toCircle 0
  have hq₀_le : |q₀| ≤ C₂ * ‖lyapunovObservable f‖ :=
    ((expandingSpectralRem f)^[n] (lyapunovObservable f)).abs_toCircle_le_norm 0 |>.trans
      (hQ hn (lyapunovObservable f))
  have h1 := hE hn 0
  rw [hL] at h1
  have hsplit :
      ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * ((expandingDeg f : ℝ) ^ n * chiBar f + q₀) - chiBar f =
        ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * chiBar f +
          ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * q₀ := by
    field_simp [hsub_ne]
    ring
  have h2 :
      |((expandingDeg f : ℝ) ^ n - 1)⁻¹ * ((expandingDeg f : ℝ) ^ n * chiBar f + q₀) -
          chiBar f| ≤
        (2 * |chiBar f| + 2 * (C₂ * ‖lyapunovObservable f‖)) * (expandingDeg f : ℝ)⁻¹ ^ n := by
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hinv_nonneg]
    have ht1 : ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * |chiBar f| ≤
        2 * |chiBar f| * (expandingDeg f : ℝ)⁻¹ ^ n :=
      (mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)).trans_eq (by ring)
    have ht2 : ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * |q₀| ≤
        2 * (C₂ * ‖lyapunovObservable f‖) * (expandingDeg f : ℝ)⁻¹ ^ n :=
      (mul_le_mul hinv_le hq₀_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    linarith
  have htri := abs_add_le
    (periodicExpectation f n id -
      ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * ((expandingDeg f : ℝ) ^ n * chiBar f + q₀))
    (((expandingDeg f : ℝ) ^ n - 1)⁻¹ * ((expandingDeg f : ℝ) ^ n * chiBar f + q₀) - chiBar f)
  rw [sub_add_sub_cancel] at htri
  linarith

/-- Centered expectation shift identity $\mathbb{E}(\hat{\chi}_n) = \mathbb{E}(\chi_n) -
\overline{\chi}$ for $n \ge 1$. -/
theorem periodicExpectation_centered_eq {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) :
    periodicExpectation f n (fun x ↦ x - chiBar f) =
      periodicExpectation f n id - chiBar f := by
  have hprob : IsProbabilityMeasure (periodicMeasure f n) :=
    isProbabilityMeasure_periodicMeasure (periodicFixPts_finite hf hn)
      (periodicFixPts_nonempty hf)
  rw [periodicExpectation_apply, periodicExpectation_apply]
  change ∫ x : ℝ, (id x - chiBar f) ∂periodicMeasure f n =
    (∫ x : ℝ, id x ∂periodicMeasure f n) - chiBar f
  rw [integral_sub (f := id) (g := fun _ ↦ chiBar f)
      (integrable_periodicMeasure f n id) (integrable_const _),
    integral_const, probReal_univ, one_smul]

/-- Exponential decay bound $|\mathbb{E}(\hat{\chi}_n)| \le C K^{-n}$ for all $n \ge 1$. -/
theorem abs_periodicExpectation_centered_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      |periodicExpectation f n (fun x ↦ x - chiBar f)| ≤ C * (expandingDeg f : ℝ)⁻¹ ^ n := by
  obtain ⟨C, hC_pos, hC⟩ := abs_periodicExpectation_sub_chiBar_le hf
  refine ⟨C, hC_pos, fun {n} hn ↦ ?_⟩
  rw [periodicExpectation_centered_eq hf hn]
  exact hC hn

/-- Asymptotic convergence $\lim_{n \to \infty} \mathbb{E}(\chi_n) = \overline{\chi}$. -/
theorem tendsto_periodicExpectation {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) :
    Filter.Tendsto (fun n ↦ periodicExpectation f n id) Filter.atTop (nhds (chiBar f)) := by
  obtain ⟨C, -, hC⟩ := abs_periodicExpectation_sub_chiBar_le hf
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hpow : Tendsto (fun n : ℕ ↦ C * (expandingDeg f : ℝ)⁻¹ ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ (by linarith))).const_mul C
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ hpow)
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [Real.norm_eq_abs] using hC hn

/-- Asymptotic convergence $\lim_{n \to \infty} \mathbb{E}(\hat{\chi}_n) = 0$. -/
theorem tendsto_periodicExpectation_centered {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) :
    Filter.Tendsto (fun n ↦ periodicExpectation f n (fun x ↦ x - chiBar f))
      Filter.atTop (nhds 0) := by
  have hev : (fun n ↦ periodicExpectation f n (fun x ↦ x - chiBar f)) =ᶠ[atTop]
      fun n ↦ periodicExpectation f n id - chiBar f :=
    eventually_atTop.mpr ⟨1, fun _ hn ↦ periodicExpectation_centered_eq hf hn⟩
  simpa only [sub_self] using
    ((tendsto_periodicExpectation hf).sub_const (chiBar f)).congr' hev.symm

/-- Centered expectation estimate (`Cor:1`, `eq:expression_of_expectation`): exponential
convergence $\mathbb{E}(\chi_n) = \overline{\chi} + \mathcal{O}(K^{-n})$ and
$\mathbb{E}(\hat{\chi}_n) = \mathcal{O}(K^{-n})$, together with the corresponding limits as
$n \to \infty$. -/
theorem cor_centered_expectation {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) :
    (∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      |periodicExpectation f n id - chiBar f| ≤ C * (expandingDeg f : ℝ)⁻¹ ^ n) ∧
    (∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      |periodicExpectation f n (fun x ↦ x - chiBar f)| ≤ C * (expandingDeg f : ℝ)⁻¹ ^ n) ∧
    Filter.Tendsto (fun n ↦ periodicExpectation f n id) Filter.atTop (nhds (chiBar f)) ∧
    Filter.Tendsto (fun n ↦ periodicExpectation f n (fun x ↦ x - chiBar f))
      Filter.atTop (nhds 0) :=
  ⟨abs_periodicExpectation_sub_chiBar_le hf,
   abs_periodicExpectation_centered_le hf,
   tendsto_periodicExpectation hf,
   tendsto_periodicExpectation_centered hf⟩

end AverageAndSpectralDecomposition

end Papers.arxiv_2511_15662

end
