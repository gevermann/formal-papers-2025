module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Shtendel, Ayush Bhandari, "Unlimited
   Sampling of Multiband Signals: Single-Channel Acquisition and Recovery", arXiv:2510.27110
   (v1), https://arxiv.org/abs/2510.27110. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27110.FilterBound

/-!
# Multiband Recovery Algorithm (Algorithm 1) and Theorem 1

This module formalizes Section II-B (§II-B, lines 218–295, Equations (13)–(17), Theorem 1,
Algorithm 1) of Gal Shtendel and Ayush Bhandari, *"Unlimited Sampling of Multiband Signals:
Single-Channel Acquisition and Recovery"*, IEEE Signal Processing Letters (2025),
`arXiv:2510.27110v1`:

1. **Filtered modulo decomposition** (Equation (13), `\label{eq:filt_decomp}`):
   `moduloSampleSeq`, `residualSampleSeq`, `seqConv_moduloSampleSeq_eq_sub`.
2. **Shifted filter $\widetilde{\Psi}^N$, residual isolation at the first fold $k_0$, and
   single-step modulo residual recovery** (Equations (16)–(17), `\label{eq:deconvR}`):
   `shiftedMultibandFilter`, `seqConv_shiftedMultibandFilter_eq_at_first_fold`,
   `seqConv_filterPow_fullMultibandFilter_eq_at_first_fold`,
   `centeredModComplex_seqConv_shiftedMultibandFilter_at_first_fold`,
   `residualSampleSeq_eq_at_first_fold`.
3. **Sampling rate and filter order shrinkage bounds** (Equations (14)–(15),
   `\label{eq:th_rate}`, `\label{eq:deconvG}`):
   `multiband_filter_bound_le_of_log_order`, `multiband_filter_bound_lt_of_log_order`,
   `multiband_filter_bound_le_of_printed_log_order`,
   `multiband_filter_bound_lt_of_printed_log_order`,
   `norm_seqConv_fullMultibandFilter_lt_lam_of_log_order`,
   `norm_seqConv_fullMultibandFilter_lt_lam_of_printed_log_order`.
4. **Algorithm 1 (`\label{alg:1}`) and Theorem 1 (`\label{th:1}`, Multiband Unfolding from
   Uniform Samples)**:
   recursive unfolding operators `correctedModuloSeq`, `recoveredStepResidual`,
   `multibandRecoverFrom`, the blind Theorem 1 decoder `multibandRecoverSeq` (starting at
   $N P + 1$ with no oracle knowledge of $k_0$), the verbatim Algorithm 1 decoder
   `multibandUnfoldAlg` (starting at $2 N P + 1$, lines 285–291), state-update identity
   `seqConv_correctedModuloSeq_succ`, general unfolding correctness
   `multibandRecoverFrom_eq_sampleSeq`, `theorem1_multiband_unfolding` (repaired denominator on
   $T_{\mathsf{S}} < \frac{1}{2^{P-1} \Omega_{\mathsf{B}} e}$ under exact $M \le \beta$ and
   $\beta \in 2\lambda\mathbb{Z}$), `theorem1_multiband_unfolding_printed_rate` (printed
   denominator on $T_{\mathsf{S}} < \frac{1}{P 2^{P-1} \Omega_{\mathsf{B}} e}$), and
   `algorithm1_multiband_unfolding`.

Concrete counterexamples (`README.md#formalization-notes`) and joint intended-domain non-vacuity
witnesses live in
`Papers.«arxiv-2510.27110».Examples`.
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Finset

namespace Papers.arxiv_2510_27110

/-! ## Section 1: Filtered Modulo Decomposition (Equation (13)) -/

/-- Discrete modulo sample sequence $y[k] = \mathscr{M}_\lambda(x(k T_{\mathsf{S}}))$ produced by
the modulo ADC with threshold $\lambda > 0$ and sampling period $T_{\mathsf{S}}$
(Equation (2), `\label{eq:fwd}`). -/
def moduloSampleSeq (lam T_S : ℝ) (x : ℝ → ℂ) (k : ℤ) : ℂ :=
  centeredModComplex lam (sampleSeq T_S x k)

theorem moduloSampleSeq_def (lam T_S : ℝ) (x : ℝ → ℂ) (k : ℤ) :
    moduloSampleSeq lam T_S x k = centeredModComplex lam (sampleSeq T_S x k) := by
  unfold moduloSampleSeq; rfl

@[simp]
theorem moduloSampleSeq_apply (lam T_S : ℝ) (x : ℝ → ℂ) (k : ℤ) :
    moduloSampleSeq lam T_S x k = centeredModComplex lam (sampleSeq T_S x k) := by
  unfold moduloSampleSeq; rfl

/-- Discrete modulo residual sequence
$r[k] = x[k] - y[k] \in 2\lambda(\mathbb{Z} + \jmath\mathbb{Z})$
(Equation (3), `\label{eq:decomp}`). -/
def residualSampleSeq (lam T_S : ℝ) (x : ℝ → ℂ) (k : ℤ) : ℂ :=
  modResidualComplex lam (sampleSeq T_S x k)

theorem residualSampleSeq_def (lam T_S : ℝ) (x : ℝ → ℂ) (k : ℤ) :
    residualSampleSeq lam T_S x k = modResidualComplex lam (sampleSeq T_S x k) := by
  unfold residualSampleSeq; rfl

@[simp]
theorem residualSampleSeq_apply (lam T_S : ℝ) (x : ℝ → ℂ) (k : ℤ) :
    residualSampleSeq lam T_S x k = modResidualComplex lam (sampleSeq T_S x k) := by
  unfold residualSampleSeq; rfl

/-- Pointwise modulo decomposition (Equation (3), `\label{eq:decomp}`):
$y[k] = x[k] - r[k]$. -/
theorem moduloSampleSeq_eq_sub_residualSampleSeq (lam T_S : ℝ) (x : ℝ → ℂ) (k : ℤ) :
    moduloSampleSeq lam T_S x k = sampleSeq T_S x k - residualSampleSeq lam T_S x k :=
  centeredModComplex_eq_sub_modResidualComplex lam (sampleSeq T_S x k)

/-- Pointwise signal reconstruction from modulo and residual samples:
$x[k] = y[k] + r[k]$. -/
theorem moduloSampleSeq_add_residualSampleSeq (lam T_S : ℝ) (x : ℝ → ℂ) (k : ℤ) :
    moduloSampleSeq lam T_S x k + residualSampleSeq lam T_S x k = sampleSeq T_S x k :=
  centeredModComplex_add_modResidualComplex lam (sampleSeq T_S x k)

theorem sampleSeq_eq_moduloSampleSeq_add_residualSampleSeq (lam T_S : ℝ) (x : ℝ → ℂ) (k : ℤ) :
    sampleSeq T_S x k = moduloSampleSeq lam T_S x k + residualSampleSeq lam T_S x k :=
  (moduloSampleSeq_add_residualSampleSeq lam T_S x k).symm

/-- For $\lambda > 0$, every residual sample $r[k]$ lies in the $2\lambda$-Gaussian integer lattice
$2\lambda(\mathbb{Z} + \jmath\mathbb{Z})$ (Equation (3), `\label{eq:decomp}`). -/
theorem isTwoLambdaGaussianInt_residualSampleSeq {lam : ℝ} (hlam : 0 < lam)
    (T_S : ℝ) (x : ℝ → ℂ) (k : ℤ) :
    IsTwoLambdaGaussianInt lam (residualSampleSeq lam T_S x k) :=
  isTwoLambdaGaussianInt_modResidualComplex hlam (sampleSeq T_S x k)

/-- If $\|x[k]\| < \lambda$, then no modulo folding occurs at sample $k$: $r[k] = 0$ and
$y[k] = x[k]$. -/
theorem residualSampleSeq_eq_zero_of_norm_lt {lam T_S : ℝ} {x : ℝ → ℂ} {k : ℤ}
    (hk : ‖sampleSeq T_S x k‖ < lam) :
    residualSampleSeq lam T_S x k = 0 := by
  rw [residualSampleSeq_apply, modResidualComplex_eq_sub_centeredModComplex,
    centeredModComplex_eq_self_of_norm_lt hk, sub_self]

theorem moduloSampleSeq_eq_sampleSeq_of_residual_eq_zero {lam T_S : ℝ} {x : ℝ → ℂ} {k : ℤ}
    (hr : residualSampleSeq lam T_S x k = 0) :
    moduloSampleSeq lam T_S x k = sampleSeq T_S x k := by
  rw [moduloSampleSeq_eq_sub_residualSampleSeq, hr, sub_zero]

/-- **Equation (13)** (`\label{eq:filt_decomp}`, §II-B, line 223):
Convolving both sides of the modulo decomposition $y = x - r$ with any FIR filter
$h : \mathbb{Z} \to_0 \mathbb{C}$ yields
$$(h \ast y)[k] = (h \ast x)[k] - (h \ast r)[k].$$ -/
theorem seqConv_moduloSampleSeq_eq_sub (h : ℤ →₀ ℂ) (lam T_S : ℝ) (x : ℝ → ℂ) (k : ℤ) :
    seqConv h (moduloSampleSeq lam T_S x) k =
      seqConv h (sampleSeq T_S x) k - seqConv h (residualSampleSeq lam T_S x) k := by
  have hfun : moduloSampleSeq lam T_S x =
      sampleSeq T_S x - residualSampleSeq lam T_S x :=
    funext (moduloSampleSeq_eq_sub_residualSampleSeq lam T_S x)
  rw [hfun, seqConv_sub]

/-! ## Section 2: Shifted Filter and Residual Isolation (Equations (16)–(17)) -/

/-- Shifted $N$-th order multiband filter $\widetilde{\Psi}^N$ supported on $\{-NP, \dots, 0\}$
with $\widetilde{\Psi}^N[p] = \Psi_{\Omega_{\mathsf{C}}}^N[p + NP]$ (§II-B, Equations (16)–(17),
lines 255–267; Algorithm 1, lines 283–291). Since $\Psi_{\Omega_{\mathsf{C}}}^N[0] = 1$,
$\widetilde{\Psi}^N[-NP] = 1$ automatically satisfies the normalization
$\widetilde{\Psi}^N[-NP] = 1$ on line 262. -/
def shiftedMultibandFilter {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ) (N : ℕ) : ℤ →₀ ℂ :=
  Finsupp.onFinset
    ((filterPow (fullMultibandFilter T_S ω) N).support.image fun n : ℤ ↦ n - (N * P : ℤ))
    (fun p : ℤ ↦ filterPow (fullMultibandFilter T_S ω) N (p + (N * P : ℤ)))
    (fun p hp ↦ Finset.mem_image.mpr
      ⟨p + (N * P : ℤ), Finsupp.mem_support_iff.mpr hp, by omega⟩)

@[simp]
theorem shiftedMultibandFilter_apply {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ) (N : ℕ) (p : ℤ) :
    shiftedMultibandFilter T_S ω N p =
      filterPow (fullMultibandFilter T_S ω) N (p + (N * P : ℤ)) := by
  unfold shiftedMultibandFilter; rfl

@[simp]
theorem shiftedMultibandFilter_support {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ) (N : ℕ) :
    (shiftedMultibandFilter T_S ω N).support =
      (filterPow (fullMultibandFilter T_S ω) N).support.image fun n : ℤ ↦ n - (N * P : ℤ) := by
  ext p
  simp only [Finsupp.mem_support_iff, shiftedMultibandFilter_apply, Finset.mem_image]
  constructor
  · intro hp
    exact ⟨p + (N * P : ℤ), hp, by omega⟩
  · rintro ⟨n, hn, rfl⟩
    have h : n - (N * P : ℤ) + (N * P : ℤ) = n := by omega
    rwa [h]

/-- Normalization condition $\widetilde{\Psi}^N[-NP] = 1$ (§II-B, line 262). -/
theorem shiftedMultibandFilter_neg_top {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ) (N : ℕ) :
    shiftedMultibandFilter T_S ω N (-(N * P : ℤ)) = 1 := by
  rw [shiftedMultibandFilter_apply, neg_add_cancel, fullMultibandFilter_def,
    filterPow_multibandFilter_zero]

theorem shiftedMultibandFilter_of_lt_neg_top {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ) (N : ℕ)
    {p : ℤ} (hp : p < -(N * P : ℤ)) :
    shiftedMultibandFilter T_S ω N p = 0 := by
  rw [shiftedMultibandFilter_apply, fullMultibandFilter_def]
  exact filterPow_multibandFilter_of_neg T_S Finset.univ ω N (by omega)

theorem shiftedMultibandFilter_of_pos {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ) (N : ℕ)
    {p : ℤ} (hp : 0 < p) :
    shiftedMultibandFilter T_S ω N p = 0 := by
  rw [shiftedMultibandFilter_apply, fullMultibandFilter_def]
  refine filterPow_multibandFilter_of_gt T_S Finset.univ ω N ?_
  rw [Finset.card_univ, Fintype.card_fin]
  omega

/-- Index-shift relation between `shiftedMultibandFilter` and
`filterPow (fullMultibandFilter T_S ω) N`:
$$(\widetilde{\Psi}^N \ast x)[k] = (\Psi_{\Omega_{\mathsf{C}}}^N \ast x)[k + NP].$$ -/
theorem seqConv_shiftedMultibandFilter_apply {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ) (N : ℕ)
    (x : ℤ → ℂ) (k : ℤ) :
    seqConv (shiftedMultibandFilter T_S ω N) x k =
      seqConv (filterPow (fullMultibandFilter T_S ω) N) x (k + (N * P : ℤ)) := by
  rw [seqConv_apply, shiftedMultibandFilter_support,
    Finset.sum_image (fun a _ b _ h ↦ by omega), seqConv_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [shiftedMultibandFilter_apply]
  have h1 : n - (N * P : ℤ) + (N * P : ℤ) = n := by omega
  have h2 : k - (n - (N * P : ℤ)) = k + (N * P : ℤ) - n := by omega
  rw [h1, h2]

/-- Lemma 1 shrinkage bound for the shifted filter $\widetilde{\Psi}^N$. -/
theorem norm_seqConv_shiftedMultibandFilter_le
    {P : ℕ} {Ω_B T_S M : ℝ} (hΩ : 0 ≤ Ω_B) (hT : 0 ≤ T_S)
    (ω : Fin P → ℝ) {φ : Fin P → ℝ → ℂ} (hφ : IsMultibandBaseband Ω_B M φ)
    (N : ℕ) (k : ℤ) :
    ‖seqConv (shiftedMultibandFilter T_S ω N)
      (sampleSeq T_S (multibandSignal ω φ)) k‖ ≤
      (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * M := by
  rw [seqConv_shiftedMultibandFilter_apply]
  exact lemma1_multiband_filter_bound hΩ hT ω hφ N (k + (N * P : ℤ))

/-- Strict Lemma 1 shrinkage bound for the shifted filter $\widetilde{\Psi}^N$ when
$P > 0$, $\Omega_{\mathsf{B}} > 0$, $T_{\mathsf{S}} > 0$, $M > 0$, and $N > 0$. -/
theorem norm_seqConv_shiftedMultibandFilter_lt
    {P : ℕ} (hP : 0 < P) {Ω_B T_S M : ℝ} (hΩ : 0 < Ω_B) (hT : 0 < T_S) (hM_pos : 0 < M)
    (ω : Fin P → ℝ) {φ : Fin P → ℝ → ℂ} (hφ : IsMultibandBaseband Ω_B M φ)
    {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ‖seqConv (shiftedMultibandFilter T_S ω N)
      (sampleSeq T_S (multibandSignal ω φ)) k‖ <
      (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * M := by
  rw [seqConv_shiftedMultibandFilter_apply]
  exact lemma1_multiband_filter_bound_lt hP hΩ hT hM_pos ω hφ hN (k + (N * P : ℤ))

/-- Causal residual isolation at a fold index $k_0$: if $r[j] = 0$ for all
$j \in [k_0 - NP, k_0)$, then $(\Psi_{\Omega_{\mathsf{C}}}^N \ast r)[k_0] = r[k_0]$. -/
theorem seqConv_filterPow_fullMultibandFilter_eq_at_first_fold
    {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ) (N : ℕ) (r : ℤ → ℂ) (k₀ : ℤ)
    (hr : ∀ j : ℤ, k₀ - (N * P : ℤ) ≤ j → j < k₀ → r j = 0) :
    seqConv (filterPow (fullMultibandFilter T_S ω) N) r k₀ = r k₀ := by
  have hsub := filterPow_multibandFilter_support_subset T_S Finset.univ ω N
  rw [Finset.card_univ, Fintype.card_fin] at hsub
  rw [fullMultibandFilter_def, seqConv_apply_of_subset _ r hsub, Finset.sum_map]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro n hn hne
    have hn_le : n ≤ N * P := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hne
    have h1 : k₀ - (N * P : ℤ) ≤ k₀ - (n : ℤ) := by
      have : (n : ℤ) ≤ (N * P : ℤ) := by exact_mod_cast hn_le
      omega
    have h2 : k₀ - (n : ℤ) < k₀ := by omega
    rw [Function.Embedding.coeFn_mk, hr (k₀ - (n : ℤ)) h1 h2, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ _)))

/-- **Equation (16)** (`\label{eq:deconvR}`, §II-B, lines 257–260):
For $\widetilde{k} = k_0 - NP$, if $r[j] = 0$ for all $j \in [k_0 - NP, k_0)$ (in particular when
$r[j] = 0$ for all $j \in [k_0 - 2NP, k_0)$ or for all $j < k_0$), then
$$(\widetilde{\Psi}^N \ast r)[k_0 - NP] =
  r[k_0]\, \widetilde{\Psi}^N[-NP] = r[k_0].$$ -/
theorem seqConv_shiftedMultibandFilter_eq_at_first_fold
    {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ) (N : ℕ) (r : ℤ → ℂ) (k₀ : ℤ)
    (hr : ∀ j : ℤ, k₀ - (N * P : ℤ) ≤ j → j < k₀ → r j = 0) :
    seqConv (shiftedMultibandFilter T_S ω N) r (k₀ - (N * P : ℤ)) = r k₀ := by
  rw [seqConv_shiftedMultibandFilter_apply, sub_add_cancel]
  exact seqConv_filterPow_fullMultibandFilter_eq_at_first_fold T_S ω N r k₀ hr

/-- **Equation (17) Part 1** (§II-B, line 263):
At $\widetilde{k} = k_0 - NP$, if $\|(\widetilde{\Psi}^N \ast x)[\widetilde{k}]\| < \lambda$ and
$r[j] = 0$ for all $j < k_0$ (with $r[k_0] \in 2\lambda(\mathbb{Z} + \jmath\mathbb{Z})$), then
$$\mathscr{M}_\lambda\big((\widetilde{\Psi}^N \ast y)[k_0 - NP]\big) =
  (\widetilde{\Psi}^N \ast x)[k_0 - NP].$$ -/
theorem centeredModComplex_seqConv_shiftedMultibandFilter_at_first_fold
    {P : ℕ} {lam T_S : ℝ} (ω : Fin P → ℝ) (N : ℕ) (x : ℝ → ℂ) (k₀ : ℤ)
    (hr : ∀ j < k₀, residualSampleSeq lam T_S x j = 0)
    (hshrink : ‖seqConv (shiftedMultibandFilter T_S ω N) (sampleSeq T_S x)
      (k₀ - (N * P : ℤ))‖ < lam) :
    centeredModComplex lam
      (seqConv (shiftedMultibandFilter T_S ω N) (moduloSampleSeq lam T_S x)
        (k₀ - (N * P : ℤ))) =
      seqConv (shiftedMultibandFilter T_S ω N) (sampleSeq T_S x) (k₀ - (N * P : ℤ)) := by
  have hlam : 0 < lam := lt_of_le_of_lt (norm_nonneg _) hshrink
  rw [seqConv_moduloSampleSeq_eq_sub,
    seqConv_shiftedMultibandFilter_eq_at_first_fold T_S ω N
      (residualSampleSeq lam T_S x) k₀ (fun j _ hj ↦ hr j hj)]
  exact centeredModComplex_sub_eq_left_of_norm_lt hshrink
    (isTwoLambdaGaussianInt_residualSampleSeq hlam T_S x k₀)

/-- **Equation (17) Part 2** (§II-B, line 265):
At $\widetilde{k} = k_0 - NP$, under the hypotheses of Theorem 1 Step 2, the first non-zero
residual $r[k_0]$ is recovered from the filtered modulo samples via
$$r[k_0] = \mathscr{M}_\lambda\big((\widetilde{\Psi}^N \ast y)[k_0 - NP]\big) -
  (\widetilde{\Psi}^N \ast y)[k_0 - NP].$$ -/
theorem residualSampleSeq_eq_at_first_fold
    {P : ℕ} {lam T_S : ℝ} (ω : Fin P → ℝ) (N : ℕ) (x : ℝ → ℂ) (k₀ : ℤ)
    (hr : ∀ j < k₀, residualSampleSeq lam T_S x j = 0)
    (hshrink : ‖seqConv (shiftedMultibandFilter T_S ω N) (sampleSeq T_S x)
      (k₀ - (N * P : ℤ))‖ < lam) :
    residualSampleSeq lam T_S x k₀ =
      centeredModComplex lam
        (seqConv (shiftedMultibandFilter T_S ω N) (moduloSampleSeq lam T_S x)
          (k₀ - (N * P : ℤ))) -
      seqConv (shiftedMultibandFilter T_S ω N) (moduloSampleSeq lam T_S x)
        (k₀ - (N * P : ℤ)) := by
  have hlam : 0 < lam := lt_of_le_of_lt (norm_nonneg _) hshrink
  rw [seqConv_moduloSampleSeq_eq_sub,
    seqConv_shiftedMultibandFilter_eq_at_first_fold T_S ω N
      (residualSampleSeq lam T_S x) k₀ (fun j _ hj ↦ hr j hj),
    centeredModComplex_sub_self_eq_residual_of_norm_lt hshrink
      (isTwoLambdaGaussianInt_residualSampleSeq hlam T_S x k₀)]

/-! ## Section 3: Sampling Rate & Filter Order Shrinkage Bounds (Equations (14)–(15)) -/

/-- General logarithmic filter-order shrinkage lemma: if $0 < \rho < 1$, $0 < \lambda$, $0 < A$,
and $N \ge \lceil \frac{\log(\lambda) - \log(A)}{\log(\rho)} \rceil_+$, then
$A \rho^N \le \lambda$. -/
theorem mul_pow_le_of_nat_ceil_div_log
    {ρ lam A : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (hlam : 0 < lam) (hA : 0 < A)
    {N : ℕ} (hN : ⌈(Real.log lam - Real.log A) / Real.log ρ⌉₊ ≤ N) :
    A * ρ ^ N ≤ lam := by
  have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt
  have hle_cast : (Real.log lam - Real.log A) / Real.log ρ ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hmul : (N : ℝ) * Real.log ρ ≤ Real.log lam - Real.log A :=
    (div_le_iff_of_neg hlog_neg).mp hle_cast
  have hlog_le : Real.log (A * ρ ^ N) ≤ Real.log lam := by
    rw [Real.log_mul (ne_of_gt hA) (ne_of_gt (pow_pos hρ_pos N)), Real.log_pow]
    linarith
  exact (Real.log_le_log_iff (mul_pos hA (pow_pos hρ_pos N)) hlam).mp hlog_le

/-- **Equation (15) non-strict bound** (`\label{eq:deconvG}`, §II-B, lines 235–237, 253) under the
repaired denominator $\log(T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e)$ on the full rate regime
$0 < T_{\mathsf{S}} < \frac{1}{2^{P-1} \Omega_{\mathsf{B}} e}$:
$$P \left(T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e\right)^N \beta \le \lambda.$$ -/
theorem multiband_filter_bound_le_of_log_order
    {P : ℕ} (hP : 0 < P) {Ω_B T_S lam beta : ℝ}
    (hΩ : 0 < Ω_B) (hT : 0 < T_S)
    (hrate : T_S < 1 / ((2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1))
    (hlam : 0 < lam) (hbeta : 0 < beta)
    {N : ℕ}
    (hN : ⌈(Real.log lam - Real.log ((P : ℝ) * beta)) /
      Real.log (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1)⌉₊ ≤ N) :
    (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * beta ≤ lam := by
  let ρ : ℝ := T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1
  have hdenom_pos : 0 < (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1 := by positivity
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt : ρ < 1 := by
    have h1 := (lt_div_iff₀ hdenom_pos).mp hrate
    linarith
  have hP_pos : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have h := mul_pow_le_of_nat_ceil_div_log hρ_pos hρ_lt hlam (mul_pos hP_pos hbeta) hN
  calc
    (P : ℝ) * ρ ^ N * beta = ((P : ℝ) * beta) * ρ ^ N := by ring
    _ ≤ lam := h

/-- **Equation (15) strict bound** (`\label{eq:deconvG}`) when $M < \beta$:
$$P \left(T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e\right)^N M < \lambda.$$ -/
theorem multiband_filter_bound_lt_of_log_order
    {P : ℕ} (hP : 0 < P) {Ω_B T_S lam M beta : ℝ}
    (hΩ : 0 < Ω_B) (hT : 0 < T_S)
    (hrate : T_S < 1 / ((2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1))
    (hlam : 0 < lam) (hM_lt : M < beta)
    {N : ℕ}
    (hN : ⌈(Real.log lam - Real.log ((P : ℝ) * beta)) /
      Real.log (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1)⌉₊ ≤ N)
    (hbeta : 0 < beta) :
    (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * M < lam := by
  have hP_pos : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hfac_pos : 0 < (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N := by
    positivity
  calc
    (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * M
      < (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * beta :=
      mul_lt_mul_of_pos_left hM_lt hfac_pos
    _ ≤ lam := multiband_filter_bound_le_of_log_order hP hΩ hT hrate hlam hbeta hN

/-- **Equation (15) non-strict bound under the printed denominator**
$\log(T_{\mathsf{S}} P 2^{P-1} \Omega_{\mathsf{B}} e)$ in the sub-regime
$0 < T_{\mathsf{S}} < \frac{1}{P 2^{P-1} \Omega_{\mathsf{B}} e}$:
$$P \left(T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e\right)^N \beta \le
  P \left(T_{\mathsf{S}} P 2^{P-1} \Omega_{\mathsf{B}} e\right)^N \beta \le \lambda.$$ -/
theorem multiband_filter_bound_le_of_printed_log_order
    {P : ℕ} (hP : 0 < P) {Ω_B T_S lam beta : ℝ}
    (hΩ : 0 < Ω_B) (hT : 0 < T_S)
    (hrate : T_S < 1 / ((P : ℝ) * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1))
    (hlam : 0 < lam) (hbeta : 0 < beta)
    {N : ℕ}
    (hN : ⌈(Real.log lam - Real.log ((P : ℝ) * beta)) /
      Real.log (T_S * (P : ℝ) * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1)⌉₊ ≤ N) :
    (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * beta ≤ lam := by
  let ρ : ℝ := T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1
  let ρ_P : ℝ := T_S * (P : ℝ) * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1
  have hP_pos : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hP_ge_one : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hdenom_pos : 0 < (P : ℝ) * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1 := by positivity
  have hρ_pos : 0 < ρ := by positivity
  have hρP_pos : 0 < ρ_P := by positivity
  have hρP_lt : ρ_P < 1 := by
    have h1 := (lt_div_iff₀ hdenom_pos).mp hrate
    dsimp only [ρ_P]
    linarith
  have hρ_le_ρP : ρ ≤ ρ_P := by
    have h1 : 1 * ρ ≤ (P : ℝ) * ρ :=
      mul_le_mul_of_nonneg_right hP_ge_one (le_of_lt hρ_pos)
    dsimp only [ρ, ρ_P] at h1 ⊢
    linarith
  have hpow : ρ ^ N ≤ ρ_P ^ N := pow_le_pow_left₀ (le_of_lt hρ_pos) hρ_le_ρP N
  have h := mul_pow_le_of_nat_ceil_div_log hρP_pos hρP_lt hlam (mul_pos hP_pos hbeta) hN
  calc
    (P : ℝ) * ρ ^ N * beta ≤ (P : ℝ) * ρ_P ^ N * beta := by
      have : (P : ℝ) * ρ ^ N ≤ (P : ℝ) * ρ_P ^ N :=
        mul_le_mul_of_nonneg_left hpow (le_of_lt hP_pos)
      exact mul_le_mul_of_nonneg_right this (le_of_lt hbeta)
    _ = ((P : ℝ) * beta) * ρ_P ^ N := by ring
    _ ≤ lam := h

/-- **Equation (15) strict bound under the printed denominator** when $M < \beta$ and
$0 < T_{\mathsf{S}} < \frac{1}{P 2^{P-1} \Omega_{\mathsf{B}} e}$. -/
theorem multiband_filter_bound_lt_of_printed_log_order
    {P : ℕ} (hP : 0 < P) {Ω_B T_S lam M beta : ℝ}
    (hΩ : 0 < Ω_B) (hT : 0 < T_S)
    (hrate : T_S < 1 / ((P : ℝ) * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1))
    (hlam : 0 < lam) (hM_lt : M < beta)
    {N : ℕ}
    (hN : ⌈(Real.log lam - Real.log ((P : ℝ) * beta)) /
      Real.log (T_S * (P : ℝ) * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1)⌉₊ ≤ N)
    (hbeta : 0 < beta) :
    (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * M < lam := by
  have hP_pos : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hfac_pos : 0 < (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N := by
    positivity
  calc
    (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * M
      < (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * beta :=
      mul_lt_mul_of_pos_left hM_lt hfac_pos
    _ ≤ lam := multiband_filter_bound_le_of_printed_log_order hP hΩ hT hrate hlam hbeta hN

/-- Positivity of the logarithmic filter-order ceiling when
$0 < M \le \beta \in 2\lambda\mathbb{Z}$, $P \ge 1$, $\lambda > 0$, and $0 < \rho < 1$: since
$0 < M \le 2\lambda m$ forces $m \ge 1$, we have $P \beta \ge 2\lambda > \lambda$, so
$\frac{\log(\lambda) - \log(P\beta)}{\log(\rho)} > 0$ and the ceiling is at least $1$. -/
theorem nat_ceil_div_log_pos_of_two_mul_lam_int
    {P : ℕ} (hP : 0 < P) {ρ lam M beta : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (hlam : 0 < lam) (hM_pos : 0 < M)
    (hbeta_int : ∃ m : ℤ, beta = 2 * lam * (m : ℝ)) (hM_le : M ≤ beta) :
    0 < ⌈(Real.log lam - Real.log ((P : ℝ) * beta)) / Real.log ρ⌉₊ := by
  rcases hbeta_int with ⟨m, rfl⟩
  have hm_real_pos : 0 < (m : ℝ) := by
    by_contra hle
    push Not at hle
    have : 2 * lam * (m : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
    linarith
  have hm_int_ge : (1 : ℤ) ≤ m := by
    have : (0 : ℤ) < m := Int.cast_pos.mp hm_real_pos
    omega
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_int_ge
  have hP_ge : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hbeta_ge : 2 * lam ≤ 2 * lam * (m : ℝ) := by nlinarith
  have hPbeta_gt : lam < (P : ℝ) * (2 * lam * (m : ℝ)) := by nlinarith
  have hnum_neg : Real.log lam - Real.log ((P : ℝ) * (2 * lam * (m : ℝ))) < 0 :=
    sub_neg.mpr (Real.log_lt_log hlam hPbeta_gt)
  have hden_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt
  exact Nat.ceil_pos.mpr (div_pos_of_neg_of_neg hnum_neg hden_neg)

/-- Strict amplitude shrinkage $\|(\Psi_{\Omega_{\mathsf{C}}}^N \ast x)[k]\| < \lambda$
(Equation (15), `\label{eq:deconvG}`) under the repaired denominator
$\log(T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e)$ on the full rate regime
$0 < T_{\mathsf{S}} < \frac{1}{2^{P-1} \Omega_{\mathsf{B}} e}$ and exact paper hypotheses
$M \le \beta \in 2\lambda\mathbb{Z}$. -/
theorem norm_seqConv_fullMultibandFilter_lt_lam_of_log_order
    {P : ℕ} (hP : 0 < P) {Ω_B T_S lam M beta : ℝ}
    (hΩ : 0 < Ω_B) (hT : 0 < T_S) (hlam : 0 < lam)
    (ω : Fin P → ℝ) {φ : Fin P → ℝ → ℂ} (hφ : IsMultibandBaseband Ω_B M φ)
    (hbeta_int : ∃ m : ℤ, beta = 2 * lam * (m : ℝ)) (hM_le : M ≤ beta)
    (hrate : T_S < 1 / ((2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1))
    {N : ℕ}
    (hN : ⌈(Real.log lam - Real.log ((P : ℝ) * beta)) /
      Real.log (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1)⌉₊ ≤ N)
    (k : ℤ) :
    ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
      (sampleSeq T_S (multibandSignal ω φ)) k‖ < lam := by
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (hφ.norm_le ⟨0, hP⟩ 0)
  rcases eq_or_lt_of_le hM_nonneg with hM_zero | hM_pos
  · have hzero : sampleSeq T_S (multibandSignal ω φ) = 0 := by
      funext m
      rw [Pi.zero_apply, sampleSeq_apply, multibandSignal_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hφp : φ p ((m : ℝ) * T_S) = 0 :=
        norm_le_zero_iff.mp (hM_zero ▸ hφ.norm_le p ((m : ℝ) * T_S))
      simp [hφp]
    rw [hzero, seqConv_apply]
    simpa using hlam
  · let ρ : ℝ := T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1
    have hdenom_pos : 0 < (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1 := by positivity
    have hρ_pos : 0 < ρ := by positivity
    have hρ_lt : ρ < 1 := by
      have h1 := (lt_div_iff₀ hdenom_pos).mp hrate
      dsimp only [ρ]; linarith
    have hN_pos : 0 < N :=
      lt_of_lt_of_le
        (nat_ceil_div_log_pos_of_two_mul_lam_int hP hρ_pos hρ_lt hlam hM_pos hbeta_int hM_le) hN
    have hbeta_pos : 0 < beta := lt_of_lt_of_le hM_pos hM_le
    have hfac_nonneg : 0 ≤ (P : ℝ) * ρ ^ N := by positivity
    calc
      ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
          (sampleSeq T_S (multibandSignal ω φ)) k‖
        < (P : ℝ) * ρ ^ N * M :=
          lemma1_multiband_filter_bound_lt hP hΩ hT hM_pos ω hφ hN_pos k
      _ ≤ (P : ℝ) * ρ ^ N * beta := mul_le_mul_of_nonneg_left hM_le hfac_nonneg
      _ ≤ lam := multiband_filter_bound_le_of_log_order hP hΩ hT hrate hlam hbeta_pos hN

/-- Strict amplitude shrinkage $\|(\Psi_{\Omega_{\mathsf{C}}}^N \ast x)[k]\| < \lambda$
(Equation (15), `\label{eq:deconvG}`) under the verbatim printed denominator
$\log(T_{\mathsf{S}} P 2^{P-1} \Omega_{\mathsf{B}} e)$ in the sub-regime
$0 < T_{\mathsf{S}} < \frac{1}{P 2^{P-1} \Omega_{\mathsf{B}} e}$ and exact paper hypotheses
$M \le \beta \in 2\lambda\mathbb{Z}$. -/
theorem norm_seqConv_fullMultibandFilter_lt_lam_of_printed_log_order
    {P : ℕ} (hP : 0 < P) {Ω_B T_S lam M beta : ℝ}
    (hΩ : 0 < Ω_B) (hT : 0 < T_S) (hlam : 0 < lam)
    (ω : Fin P → ℝ) {φ : Fin P → ℝ → ℂ} (hφ : IsMultibandBaseband Ω_B M φ)
    (hbeta_int : ∃ m : ℤ, beta = 2 * lam * (m : ℝ)) (hM_le : M ≤ beta)
    (hrate : T_S < 1 / ((P : ℝ) * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1))
    {N : ℕ}
    (hN : ⌈(Real.log lam - Real.log ((P : ℝ) * beta)) /
      Real.log (T_S * (P : ℝ) * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1)⌉₊ ≤ N)
    (k : ℤ) :
    ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
      (sampleSeq T_S (multibandSignal ω φ)) k‖ < lam := by
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (hφ.norm_le ⟨0, hP⟩ 0)
  rcases eq_or_lt_of_le hM_nonneg with hM_zero | hM_pos
  · have hzero : sampleSeq T_S (multibandSignal ω φ) = 0 := by
      funext m
      rw [Pi.zero_apply, sampleSeq_apply, multibandSignal_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hφp : φ p ((m : ℝ) * T_S) = 0 :=
        norm_le_zero_iff.mp (hM_zero ▸ hφ.norm_le p ((m : ℝ) * T_S))
      simp [hφp]
    rw [hzero, seqConv_apply]
    simpa using hlam
  · let ρ_P : ℝ := T_S * (P : ℝ) * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1
    have hP_pos : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
    have hdenom_pos : 0 < (P : ℝ) * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1 := by positivity
    have hρP_pos : 0 < ρ_P := by positivity
    have hρP_lt : ρ_P < 1 := by
      have h1 := (lt_div_iff₀ hdenom_pos).mp hrate
      dsimp only [ρ_P]; linarith
    have hN_pos : 0 < N :=
      lt_of_lt_of_le
        (nat_ceil_div_log_pos_of_two_mul_lam_int hP hρP_pos hρP_lt hlam hM_pos hbeta_int hM_le) hN
    have hbeta_pos : 0 < beta := lt_of_lt_of_le hM_pos hM_le
    have hfac_nonneg : 0 ≤ (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N := by
      positivity
    calc
      ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
          (sampleSeq T_S (multibandSignal ω φ)) k‖
        < (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * M :=
          lemma1_multiband_filter_bound_lt hP hΩ hT hM_pos ω hφ hN_pos k
      _ ≤ (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * beta :=
          mul_le_mul_of_nonneg_left hM_le hfac_nonneg
      _ ≤ lam := multiband_filter_bound_le_of_printed_log_order hP hΩ hT hrate hlam hbeta_pos hN

/-! ## Section 4: Algorithm 1 (`\label{alg:1}`) & Theorem 1 (`\label{th:1}`) -/

/-- Recursive unfolding state of Theorem 1 Step 3 (§II-B, line 269) and Algorithm 1
(`\label{alg:1}`, lines 277–295): starting from the raw modulo samples $y^{(0)} = y$ and start
index $k_{\mathrm{start}} \in \mathbb{Z}$, at step $n \in \mathbb{N}$ (recovering index
$k_{\mathrm{start}} + n$) we compute the residual
$$r[k_{\mathrm{start}} + n] =
  \mathscr{M}_\lambda\big((\widetilde{\Psi}^N \ast y^{(n)})[k_{\mathrm{start}} + n - NP]\big) -
  (\widetilde{\Psi}^N \ast y^{(n)})[k_{\mathrm{start}} + n - NP]$$
and update the corrected signal
$$y^{(n+1)}[m] = y^{(n)}[m] + r[k_{\mathrm{start}} + n]\, \delta[m - (k_{\mathrm{start}} + n)].$$ -/
def correctedModuloSeq (lam : ℝ) (Ψ : ℤ →₀ ℂ) (N P : ℕ) (k_start : ℤ) (y : ℤ → ℂ) :
    ℕ → (ℤ → ℂ)
  | 0 => y
  | n + 1 =>
    let y_n := correctedModuloSeq lam Ψ N P k_start y n
    let k_tilde : ℤ := k_start + (n : ℤ) - (N * P : ℤ)
    let r_n : ℂ := centeredModComplex lam (seqConv Ψ y_n k_tilde) - seqConv Ψ y_n k_tilde
    fun m : ℤ ↦ y_n m + if m = k_start + (n : ℤ) then r_n else 0

/-- The residual $r[k_{\mathrm{start}} + n]$ recovered at step $n$ of Algorithm 1 (line 289). -/
def recoveredStepResidual (lam : ℝ) (Ψ : ℤ →₀ ℂ) (N P : ℕ) (k_start : ℤ) (y : ℤ → ℂ)
    (n : ℕ) : ℂ :=
  let y_n := correctedModuloSeq lam Ψ N P k_start y n
  let k_tilde : ℤ := k_start + (n : ℤ) - (N * P : ℤ)
  centeredModComplex lam (seqConv Ψ y_n k_tilde) - seqConv Ψ y_n k_tilde

theorem recoveredStepResidual_def (lam : ℝ) (Ψ : ℤ →₀ ℂ) (N P : ℕ) (k_start : ℤ) (y : ℤ → ℂ)
    (n : ℕ) :
    recoveredStepResidual lam Ψ N P k_start y n =
      centeredModComplex lam
          (seqConv Ψ (correctedModuloSeq lam Ψ N P k_start y n)
            (k_start + (n : ℤ) - (N * P : ℤ))) -
        seqConv Ψ (correctedModuloSeq lam Ψ N P k_start y n)
          (k_start + (n : ℤ) - (N * P : ℤ)) := by
  rfl

@[simp]
theorem correctedModuloSeq_zero (lam : ℝ) (Ψ : ℤ →₀ ℂ) (N P : ℕ) (k_start : ℤ) (y : ℤ → ℂ) :
    correctedModuloSeq lam Ψ N P k_start y 0 = y := by
  rfl

theorem correctedModuloSeq_succ (lam : ℝ) (Ψ : ℤ →₀ ℂ) (N P : ℕ) (k_start : ℤ) (y : ℤ → ℂ)
    (n : ℕ) (m : ℤ) :
    correctedModuloSeq lam Ψ N P k_start y (n + 1) m =
      correctedModuloSeq lam Ψ N P k_start y n m +
        if m = k_start + (n : ℤ) then recoveredStepResidual lam Ψ N P k_start y n else 0 := by
  rfl

/-- Equivalence between the signal-domain update
$y^{(n+1)} = y^{(n)} + r[k_{\mathrm{start}} + n]\,\delta[\cdot - (k_{\mathrm{start}} + n)]$
(Theorem 1 Step 3, line 269) and Algorithm 1's filtered-domain update
$y_\Psi^{(n+1)} = y_\Psi^{(n)} + (x[k_{\mathrm{start}} + n] - y[k_{\mathrm{start}} + n])
  (\widetilde{\Psi}^N \ast \delta[\cdot - (k_{\mathrm{start}} + n)])$
(Algorithm 1 Step 5, line 291). -/
theorem seqConv_correctedModuloSeq_succ (lam : ℝ) (Ψ : ℤ →₀ ℂ) (N P : ℕ) (k_start : ℤ)
    (y : ℤ → ℂ) (n : ℕ) (m : ℤ) :
    seqConv Ψ (correctedModuloSeq lam Ψ N P k_start y (n + 1)) m =
      seqConv Ψ (correctedModuloSeq lam Ψ N P k_start y n) m +
        seqConv Ψ (fun l : ℤ ↦
          if l = k_start + (n : ℤ) then recoveredStepResidual lam Ψ N P k_start y n else 0) m := by
  have hadd : correctedModuloSeq lam Ψ N P k_start y (n + 1) =
      correctedModuloSeq lam Ψ N P k_start y n +
        fun l : ℤ ↦ if l = k_start + (n : ℤ) then
          recoveredStepResidual lam Ψ N P k_start y n else 0 :=
    funext (correctedModuloSeq_succ lam Ψ N P k_start y n)
  rw [hadd, seqConv_add]

/-- Parameterized sequential multiband unfolding operator starting at index $k_{\mathrm{start}}$:
- For $k < k_{\mathrm{start}}$: returns $y[k]$.
- For $k \ge k_{\mathrm{start}}$: returns
  $y[k] + \mathrm{recoveredStepResidual}\;(k - k_{\mathrm{start}})$. -/
def multibandRecoverFrom {P : ℕ} (lam T_S : ℝ) (ω : Fin P → ℝ) (N : ℕ) (k_start : ℤ)
    (y : ℤ → ℂ) (k : ℤ) : ℂ :=
  if k < k_start then y k
  else y k +
    recoveredStepResidual lam (shiftedMultibandFilter T_S ω N) N P k_start y (k - k_start).toNat

@[simp]
theorem multibandRecoverFrom_of_lt {P : ℕ} (lam T_S : ℝ) (ω : Fin P → ℝ) (N : ℕ)
    (k_start : ℤ) (y : ℤ → ℂ) {k : ℤ} (hk : k < k_start) :
    multibandRecoverFrom lam T_S ω N k_start y k = y k := by
  unfold multibandRecoverFrom
  simp [hk]

theorem multibandRecoverFrom_of_ge {P : ℕ} (lam T_S : ℝ) (ω : Fin P → ℝ) (N : ℕ)
    (k_start : ℤ) (y : ℤ → ℂ) {k : ℤ} (hk : k_start ≤ k) :
    multibandRecoverFrom lam T_S ω N k_start y k =
      y k + recoveredStepResidual lam (shiftedMultibandFilter T_S ω N) N P k_start y
        (k - k_start).toNat := by
  unfold multibandRecoverFrom
  have hnot : ¬ k < k_start := not_lt.mpr hk
  simp [hnot]

/-- **Blind Theorem 1 unfolding decoder** (`\label{th:1}`, §II-B, lines 228–270): takes only the
modulo samples $y$, threshold $\lambda$, sampling period $T_{\mathsf{S}}$, carrier frequencies
$\omega$, and filter order $N$ (with NO oracle knowledge of the first fold index $k_0$) and begins
sequential unfolding at $k_{\mathrm{start}} = N P + 1$ (guaranteed fold-free by $k_0 > N P + 1$). -/
def multibandRecoverSeq {P : ℕ} (lam T_S : ℝ) (ω : Fin P → ℝ) (N : ℕ)
    (y : ℤ → ℂ) (k : ℤ) : ℂ :=
  multibandRecoverFrom lam T_S ω N ((N * P : ℤ) + 1) y k

theorem multibandRecoverSeq_def {P : ℕ} (lam T_S : ℝ) (ω : Fin P → ℝ) (N : ℕ)
    (y : ℤ → ℂ) (k : ℤ) :
    multibandRecoverSeq lam T_S ω N y k =
      multibandRecoverFrom lam T_S ω N ((N * P : ℤ) + 1) y k := by
  unfold multibandRecoverSeq; rfl

/-- **Algorithm 1: Multiband Recovery via Unlimited Sampling** (`\label{alg:1}`, lines 277–295):
takes only `{y, ω, λ, N}` (with sampling period $T_{\mathsf{S}}$), outputs $y[k]$ for
$k \le 2 N P$ (Step 4, line 285), and runs the sequential filtered-modulo update for $k > 2 N P$
(Step 5, lines 287–291), i.e., starting at $k_{\mathrm{start}} = 2 N P + 1$. -/
def multibandUnfoldAlg {P : ℕ} (lam T_S : ℝ) (ω : Fin P → ℝ) (N : ℕ)
    (y : ℤ → ℂ) (k : ℤ) : ℂ :=
  multibandRecoverFrom lam T_S ω N (2 * (N * P : ℤ) + 1) y k

theorem multibandUnfoldAlg_def {P : ℕ} (lam T_S : ℝ) (ω : Fin P → ℝ) (N : ℕ)
    (y : ℤ → ℂ) (k : ℤ) :
    multibandUnfoldAlg lam T_S ω N y k =
      multibandRecoverFrom lam T_S ω N (2 * (N * P : ℤ) + 1) y k := by
  unfold multibandUnfoldAlg; rfl

/-- Single-step residual recovery lemma: if the $n$-th corrected sequence $y^{(n)}$ agrees with
$x[m]$ for all $m < k_{\mathrm{start}} + n$ and with $y[m]$ for all $m \ge k_{\mathrm{start}} + n$,
and $\|(\Psi_{\Omega_{\mathsf{C}}}^N \ast x)[k_{\mathrm{start}} + n]\| < \lambda$, then step $n$
of sequential unfolding recovers $r[k_{\mathrm{start}} + n]$ exactly. -/
theorem recoveredStepResidual_eq_of_correctedModuloSeq_eq_ite
    {P : ℕ} {lam T_S : ℝ} (ω : Fin P → ℝ) (N : ℕ) (x : ℝ → ℂ) (k_start : ℤ) (n : ℕ)
    (hy_n : ∀ m : ℤ,
      correctedModuloSeq lam (shiftedMultibandFilter T_S ω N) N P k_start
        (moduloSampleSeq lam T_S x) n m =
        if m < k_start + (n : ℤ) then sampleSeq T_S x m else moduloSampleSeq lam T_S x m)
    (hshrink : ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
      (sampleSeq T_S x) (k_start + (n : ℤ))‖ < lam) :
    recoveredStepResidual lam (shiftedMultibandFilter T_S ω N) N P k_start
      (moduloSampleSeq lam T_S x) n =
      residualSampleSeq lam T_S x (k_start + (n : ℤ)) := by
  let y_n := correctedModuloSeq lam (shiftedMultibandFilter T_S ω N) N P k_start
    (moduloSampleSeq lam T_S x) n
  let r_n : ℤ → ℂ := fun m ↦
    if m < k_start + (n : ℤ) then 0 else residualSampleSeq lam T_S x m
  have hdecomp : y_n = sampleSeq T_S x - r_n := by
    funext m
    rw [Pi.sub_apply]
    dsimp only [y_n, r_n]
    rw [hy_n m]
    split_ifs with hm
    · rw [sub_zero]
    · exact moduloSampleSeq_eq_sub_residualSampleSeq lam T_S x m
  have hr_n_zero : ∀ j : ℤ,
      k_start + (n : ℤ) - (N * P : ℤ) ≤ j → j < k_start + (n : ℤ) → r_n j = 0 := by
    intro j _ hj
    dsimp only [r_n]
    simp [hj]
  have hconv_r :
      seqConv (shiftedMultibandFilter T_S ω N) r_n (k_start + (n : ℤ) - (N * P : ℤ)) =
        residualSampleSeq lam T_S x (k_start + (n : ℤ)) := by
    rw [seqConv_shiftedMultibandFilter_eq_at_first_fold T_S ω N r_n (k_start + (n : ℤ)) hr_n_zero]
    dsimp only [r_n]
    simp
  have hconv_y :
      seqConv (shiftedMultibandFilter T_S ω N) y_n (k_start + (n : ℤ) - (N * P : ℤ)) =
        seqConv (shiftedMultibandFilter T_S ω N) (sampleSeq T_S x)
          (k_start + (n : ℤ) - (N * P : ℤ)) -
        residualSampleSeq lam T_S x (k_start + (n : ℤ)) := by
    rw [hdecomp, seqConv_sub, hconv_r]
  have hshrink' :
      ‖seqConv (shiftedMultibandFilter T_S ω N) (sampleSeq T_S x)
        (k_start + (n : ℤ) - (N * P : ℤ))‖ < lam := by
    rw [seqConv_shiftedMultibandFilter_apply, sub_add_cancel]
    exact hshrink
  have hlam : 0 < lam := lt_of_le_of_lt (norm_nonneg _) hshrink'
  unfold recoveredStepResidual
  change centeredModComplex lam
      (seqConv (shiftedMultibandFilter T_S ω N) y_n (k_start + (n : ℤ) - (N * P : ℤ))) -
    seqConv (shiftedMultibandFilter T_S ω N) y_n (k_start + (n : ℤ) - (N * P : ℤ)) = _
  rw [hconv_y,
    centeredModComplex_sub_self_eq_residual_of_norm_lt hshrink'
      (isTwoLambdaGaussianInt_residualSampleSeq hlam T_S x (k_start + (n : ℤ)))]

/-- Inductive invariant of Theorem 1 Step 3 and Algorithm 1: at every step $n \in \mathbb{N}$,
the corrected sequence $y^{(n)}$ equals the true signal $x[m]$ for all $m < k_{\mathrm{start}} + n$
and the raw modulo samples $y[m]$ for all $m \ge k_{\mathrm{start}} + n$. -/
theorem correctedModuloSeq_eq_ite
    {P : ℕ} {lam T_S : ℝ} (ω : Fin P → ℝ) (N : ℕ) (x : ℝ → ℂ) (k_start : ℤ)
    (hfold : ∀ k < k_start, residualSampleSeq lam T_S x k = 0)
    (hshrink : ∀ k : ℤ,
      ‖seqConv (filterPow (fullMultibandFilter T_S ω) N) (sampleSeq T_S x) k‖ < lam)
    (n : ℕ) (m : ℤ) :
    correctedModuloSeq lam (shiftedMultibandFilter T_S ω N) N P k_start
      (moduloSampleSeq lam T_S x) n m =
      if m < k_start + (n : ℤ) then sampleSeq T_S x m else moduloSampleSeq lam T_S x m := by
  induction n generalizing m with
  | zero =>
    simp only [correctedModuloSeq_zero, Nat.cast_zero, add_zero]
    split_ifs with hm
    · exact moduloSampleSeq_eq_sampleSeq_of_residual_eq_zero (hfold m hm)
    · rfl
  | succ n ih =>
    have hrec := recoveredStepResidual_eq_of_correctedModuloSeq_eq_ite ω N x k_start n ih
      (hshrink (k_start + (n : ℤ)))
    rw [correctedModuloSeq_succ, ih m, hrec, Nat.cast_add, Nat.cast_one]
    by_cases hlt : m < k_start + (n : ℤ)
    · have hne : ¬ m = k_start + (n : ℤ) := by omega
      have hlt' : m < k_start + ((n : ℤ) + 1) := by omega
      simp only [hlt, hne, hlt', ↓reduceIte, add_zero]
    · by_cases heq : m = k_start + (n : ℤ)
      · subst heq
        simp
      · have hgt : ¬ m < k_start + ((n : ℤ) + 1) := by omega
        simp only [hlt, heq, hgt, ↓reduceIte, add_zero]

/-- Every residual sample $r[k_{\mathrm{start}} + n]$ ($n \in \mathbb{N}$) is recovered by
sequential unfolding. -/
theorem recoveredStepResidual_eq_residualSampleSeq
    {P : ℕ} {lam T_S : ℝ} (ω : Fin P → ℝ) (N : ℕ) (x : ℝ → ℂ) (k_start : ℤ)
    (hfold : ∀ k < k_start, residualSampleSeq lam T_S x k = 0)
    (hshrink : ∀ k : ℤ,
      ‖seqConv (filterPow (fullMultibandFilter T_S ω) N) (sampleSeq T_S x) k‖ < lam)
    (n : ℕ) :
    recoveredStepResidual lam (shiftedMultibandFilter T_S ω N) N P k_start
      (moduloSampleSeq lam T_S x) n =
      residualSampleSeq lam T_S x (k_start + (n : ℤ)) :=
  recoveredStepResidual_eq_of_correctedModuloSeq_eq_ite ω N x k_start n
    (correctedModuloSeq_eq_ite ω N x k_start hfold hshrink n) (hshrink (k_start + (n : ℤ)))

/-- General unfolding theorem: whenever $r[k] = 0$ for all $k < k_{\mathrm{start}}$ and
$\|(\Psi_{\Omega_{\mathsf{C}}}^N \ast x)[k]\| < \lambda$ for all $k \in \mathbb{Z}$,
`multibandRecoverFrom` starting at $k_{\mathrm{start}}$ reconstructs every sample
$x[k] = x(k T_{\mathsf{S}})$ ($k \in \mathbb{Z}$) from the modulo samples
$y[k] = \mathscr{M}_\lambda(x(k T_{\mathsf{S}}))$. -/
theorem multibandRecoverFrom_eq_sampleSeq
    {P : ℕ} {lam T_S : ℝ} (ω : Fin P → ℝ) (N : ℕ) (x : ℝ → ℂ) (k_start : ℤ)
    (hfold : ∀ k < k_start, residualSampleSeq lam T_S x k = 0)
    (hshrink : ∀ k : ℤ,
      ‖seqConv (filterPow (fullMultibandFilter T_S ω) N) (sampleSeq T_S x) k‖ < lam)
    (k : ℤ) :
    multibandRecoverFrom lam T_S ω N k_start (moduloSampleSeq lam T_S x) k =
      sampleSeq T_S x k := by
  by_cases hk : k < k_start
  · rw [multibandRecoverFrom_of_lt lam T_S ω N k_start _ hk]
    exact moduloSampleSeq_eq_sampleSeq_of_residual_eq_zero (hfold k hk)
  · have hge : k_start ≤ k := not_lt.mp hk
    rw [multibandRecoverFrom_of_ge lam T_S ω N k_start _ hge,
      recoveredStepResidual_eq_residualSampleSeq ω N x k_start hfold hshrink (k - k_start).toNat]
    have hidx : k_start + ((k - k_start).toNat : ℤ) = k := by
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ k - k_start)]
      omega
    rw [hidx, moduloSampleSeq_add_residualSampleSeq]

/-- **Theorem 1: Multiband Unfolding from Uniform Samples** (`\label{th:1}`, §II-B, lines 228–270,
with the denominator $\log(T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e)$ matching Equation (15)
over the full rate regime $0 < T_{\mathsf{S}} < \frac{1}{2^{P-1} \Omega_{\mathsf{B}} e}$):
Let $x$ be a $P$-band multiband signal (`IsMultibandSignal Ω_B M ω φ x`, Equation (1)) with
carrier frequencies $\Omega_{\mathsf{C}} = \{\omega_p\}_{p=0}^{P-1}$ and baseband components
$\varphi_p \in \mathcal{B}_{\Omega_{\mathsf{B}}}$ bounded by $M$. Let
$y[k] = \mathscr{M}_\lambda(x(k T_{\mathsf{S}}))$ denote its modulo samples with period
$T_{\mathsf{S}}$ and threshold $\lambda > 0$, let $k_0 \in \mathbb{Z}$ be the first fold index
($\forall k < k_0,\; r[k] = 0$) with $k_0 > N P + 1$, and let
$\beta = 2\lambda m \in 2\lambda\mathbb{Z}$ satisfy $M \le \beta$. If
$$0 < T_{\mathsf{S}} < \frac{1}{2^{P-1} \Omega_{\mathsf{B}} e}, \qquad
  N \ge \left\lceil \frac{\log(\lambda) - \log(P \beta)}
    {\log(T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e)} \right\rceil_{\!+},$$
then the blind unfolding decoder (`multibandRecoverSeq`, which receives no knowledge of $k_0$)
recovers $x(k T_{\mathsf{S}})$ from $y[k]$ for all $k \in \mathbb{Z}$. -/
theorem theorem1_multiband_unfolding
    {P : ℕ} (hP : 0 < P) {Ω_B T_S lam M beta : ℝ}
    (hΩ : 0 < Ω_B) (hT : 0 < T_S) (hlam : 0 < lam)
    {ω : Fin P → ℝ} {φ : Fin P → ℝ → ℂ} {x : ℝ → ℂ}
    (hx : IsMultibandSignal Ω_B M ω φ x)
    (hbeta_int : ∃ m : ℤ, beta = 2 * lam * (m : ℝ)) (hM_le : M ≤ beta)
    {N : ℕ} {k₀ : ℤ} (hk₀ : (N * P : ℤ) + 1 < k₀)
    (hfold : ∀ k < k₀, residualSampleSeq lam T_S x k = 0)
    (hrate : T_S < 1 / ((2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1))
    (hN : ⌈(Real.log lam - Real.log ((P : ℝ) * beta)) /
      Real.log (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1)⌉₊ ≤ N) :
    ∀ k : ℤ,
      multibandRecoverSeq lam T_S ω N (moduloSampleSeq lam T_S x) k =
        sampleSeq T_S x k := by
  have hfold_start : ∀ k < (N * P : ℤ) + 1, residualSampleSeq lam T_S x k = 0 :=
    fun k hk ↦ hfold k (lt_trans hk hk₀)
  have hshrink : ∀ k : ℤ,
      ‖seqConv (filterPow (fullMultibandFilter T_S ω) N) (sampleSeq T_S x) k‖ < lam := by
    intro k
    rw [hx.eq_multibandSignal]
    exact norm_seqConv_fullMultibandFilter_lt_lam_of_log_order hP hΩ hT hlam ω hx.baseband
      hbeta_int hM_le hrate hN k
  intro k
  rw [multibandRecoverSeq_def]
  exact multibandRecoverFrom_eq_sampleSeq ω N x ((N * P : ℤ) + 1) hfold_start hshrink k

/-- **Theorem 1 under the verbatim printed denominator**
$\log(T_{\mathsf{S}} P 2^{P-1} \Omega_{\mathsf{B}} e)$ in the sub-regime
$0 < T_{\mathsf{S}} < \frac{1}{P 2^{P-1} \Omega_{\mathsf{B}} e}$ (`\label{th:1}`, Equation (14),
`\label{eq:th_rate}`):
For any sampling period $0 < T_{\mathsf{S}} < \frac{1}{P 2^{P-1} \Omega_{\mathsf{B}} e}$ where the
printed denominator $\log(T_{\mathsf{S}} P 2^{P-1} \Omega_{\mathsf{B}} e)$ is negative, choosing
$$N \ge \left\lceil \frac{\log(\lambda) - \log(P \beta)}
  {\log(T_{\mathsf{S}} P 2^{P-1} \Omega_{\mathsf{B}} e)} \right\rceil_{\!+}$$
guarantees exact recovery of $x(k T_{\mathsf{S}})$ from $y[k]$ for all $k \in \mathbb{Z}$ by the
blind unfolding decoder `multibandRecoverSeq`. -/
theorem theorem1_multiband_unfolding_printed_rate
    {P : ℕ} (hP : 0 < P) {Ω_B T_S lam M beta : ℝ}
    (hΩ : 0 < Ω_B) (hT : 0 < T_S) (hlam : 0 < lam)
    {ω : Fin P → ℝ} {φ : Fin P → ℝ → ℂ} {x : ℝ → ℂ}
    (hx : IsMultibandSignal Ω_B M ω φ x)
    (hbeta_int : ∃ m : ℤ, beta = 2 * lam * (m : ℝ)) (hM_le : M ≤ beta)
    {N : ℕ} {k₀ : ℤ} (hk₀ : (N * P : ℤ) + 1 < k₀)
    (hfold : ∀ k < k₀, residualSampleSeq lam T_S x k = 0)
    (hrate : T_S < 1 / ((P : ℝ) * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1))
    (hN : ⌈(Real.log lam - Real.log ((P : ℝ) * beta)) /
      Real.log (T_S * (P : ℝ) * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1)⌉₊ ≤ N) :
    ∀ k : ℤ,
      multibandRecoverSeq lam T_S ω N (moduloSampleSeq lam T_S x) k =
        sampleSeq T_S x k := by
  have hfold_start : ∀ k < (N * P : ℤ) + 1, residualSampleSeq lam T_S x k = 0 :=
    fun k hk ↦ hfold k (lt_trans hk hk₀)
  have hshrink : ∀ k : ℤ,
      ‖seqConv (filterPow (fullMultibandFilter T_S ω) N) (sampleSeq T_S x) k‖ < lam := by
    intro k
    rw [hx.eq_multibandSignal]
    exact norm_seqConv_fullMultibandFilter_lt_lam_of_printed_log_order hP hΩ hT hlam ω hx.baseband
      hbeta_int hM_le hrate hN k
  intro k
  rw [multibandRecoverSeq_def]
  exact multibandRecoverFrom_eq_sampleSeq ω N x ((N * P : ℤ) + 1) hfold_start hshrink k

/-- **Correctness of Algorithm 1** (`\label{alg:1}`, lines 277–295):
When no modulo fold occurs for $k \le 2 N P$ (i.e., $k_0 \ge 2 N P + 1$), Algorithm 1
(`multibandUnfoldAlg`, which sets $x[k] = y[k]$ for $k \le 2 N P$ and applies the recursive
filtered-modulo update for $k > 2 N P$) recovers $x(k T_{\mathsf{S}})$ for every
$k \in \mathbb{Z}$. -/
theorem algorithm1_multiband_unfolding
    {P : ℕ} (hP : 0 < P) {Ω_B T_S lam M beta : ℝ}
    (hΩ : 0 < Ω_B) (hT : 0 < T_S) (hlam : 0 < lam)
    {ω : Fin P → ℝ} {φ : Fin P → ℝ → ℂ} {x : ℝ → ℂ}
    (hx : IsMultibandSignal Ω_B M ω φ x)
    (hbeta_int : ∃ m : ℤ, beta = 2 * lam * (m : ℝ)) (hM_le : M ≤ beta)
    {N : ℕ} {k₀ : ℤ} (hk₀ : 2 * (N * P : ℤ) + 1 ≤ k₀)
    (hfold : ∀ k < k₀, residualSampleSeq lam T_S x k = 0)
    (hrate : T_S < 1 / ((2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1))
    (hN : ⌈(Real.log lam - Real.log ((P : ℝ) * beta)) /
      Real.log (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1)⌉₊ ≤ N) :
    ∀ k : ℤ,
      multibandUnfoldAlg lam T_S ω N (moduloSampleSeq lam T_S x) k =
        sampleSeq T_S x k := by
  have hfold_start : ∀ k < 2 * (N * P : ℤ) + 1, residualSampleSeq lam T_S x k = 0 :=
    fun k hk ↦ hfold k (lt_of_lt_of_le hk hk₀)
  have hshrink : ∀ k : ℤ,
      ‖seqConv (filterPow (fullMultibandFilter T_S ω) N) (sampleSeq T_S x) k‖ < lam := by
    intro k
    rw [hx.eq_multibandSignal]
    exact norm_seqConv_fullMultibandFilter_lt_lam_of_log_order hP hΩ hT hlam ω hx.baseband
      hbeta_int hM_le hrate hN k
  intro k
  rw [multibandUnfoldAlg_def]
  exact multibandRecoverFrom_eq_sampleSeq ω N x (2 * (N * P : ℤ) + 1) hfold_start hshrink k

end Papers.arxiv_2510_27110

end
