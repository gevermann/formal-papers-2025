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

public import Papers.arxiv_2510_27110.Recovery

/-!
# Errata Counterexample and Intended-Domain Non-Vacuity Witnesses

This module accompanies `Papers.«arxiv-2510.27110».Recovery` with:

1. **Source discrepancy counterexample**
(`errata_theorem1_eq14_printed_denominator_counterexample`):
   concrete 2-band shifted-`Real.sinc` multiband signal with
   $T_{\mathsf{S}} = \frac{3}{8 e} \in (\frac{1}{4 e}, \frac{1}{2 e})$ satisfying all standing
   and local hypotheses of printed Theorem 1 (including $N > 0$, $k_0 > N P + 1$, and
   $\beta \in 2\lambda\mathbb{Z}$) where the printed denominator
   $\log(T_{\mathsf{S}} P 2^{P-1} \Omega_{\mathsf{B}} e) = \log(3/2) > 0$ allows $N = 1$,
   causing Equation (15), the actual filtered-signal norm bound
   $\|\Psi^N \ast x\|_\infty \le \lambda$, and blind unfolding recovery to fail.
2. **Intended-domain joint non-vacuity witness**
   (`exists_multiband_signal_with_genuine_fold_and_exact_recovery`):
   explicit 2-band complex multiband signal constructed from shifted `Real.sinc` with disjoint
   bands, tight amplitude bound $M = \beta = 2\lambda$, genuine non-zero modulo folding
   ($r[k_0] \ne 0$, $y[k_0] \ne x[k_0]$) at first fold index $k_0 > 2 N P + 1$, satisfying all
   hypotheses of Lemma 1, Theorem 1, and Algorithm 1, and recovered at every sample
   $k \in \mathbb{Z}$ by both `multibandRecoverSeq` and `multibandUnfoldAlg`.
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Finset

namespace Papers.arxiv_2510_27110

/-! ## Section 1: Source Discrepancy Counterexample for Eq. (14) Denominator Factor $P$ -/

/-- Time translation preserves `MeasureTheory.IsBandLimited` for continuous signals. -/
theorem isBandLimited_comp_sub_right {σ : ℝ} (hσ : 0 ≤ σ) {f : ℝ → ℂ}
    (hf_bl : MeasureTheory.IsBandLimited σ f) (hf_cont : Continuous f) (t₀ : ℝ) :
    MeasureTheory.IsBandLimited σ (fun t : ℝ ↦ f (t - t₀)) := by
  have hcont' : Continuous (fun t : ℝ ↦ f (t - t₀)) :=
    hf_cont.comp (continuous_id.sub continuous_const)
  rw [MeasureTheory.isBandLimited_continuous_iff_exists_entire_exp_bound hσ hf_cont] at hf_bl
  rcases hf_bl with ⟨hf_mem, F, hF_diff, hF_eq, C, hC, hbd⟩
  rw [MeasureTheory.isBandLimited_continuous_iff_exists_entire_exp_bound hσ hcont']
  refine ⟨hf_mem.comp_measurePreserving (measurePreserving_sub_right volume t₀),
    fun z : ℂ ↦ F (z - (t₀ : ℂ)),
    hF_diff.comp (differentiable_id.sub (differentiable_const _)),
    fun x : ℝ ↦ by simpa [Complex.ofReal_sub] using hF_eq (x - t₀),
    C, hC, fun z : ℂ ↦ ?_⟩
  simpa [Complex.sub_im] using hbd (z - (t₀ : ℂ))

/-- Elementary lower bound $u / 2 \le \sin u$ for $u \in [0, 1]$. -/
private theorem half_mul_le_sin {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : u / 2 ≤ Real.sin u := by
  rcases eq_or_lt_of_le hu0 with rfl | hpos
  · simp
  · have h := Real.sin_gt_sub_cube hpos
    have hcube : u ^ 3 ≤ u := by nlinarith [sq_nonneg u]
    linarith

/-- Evenness of `Real.sinc`: $\mathrm{sinc}(-u) = \mathrm{sinc}(u)$. -/
private theorem real_sinc_neg (u : ℝ) : Real.sinc (-u) = Real.sinc u := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [Real.sinc_of_ne_zero (neg_ne_zero.mpr hu), Real.sinc_of_ne_zero hu, Real.sin_neg,
      neg_div_neg_eq]

/-- Exact trigonometric factorization
$\mathrm{sinc}(u) - \mathrm{sinc}(2u) = \frac{2 \sin u \, \sin^2(u/2)}{u}$ for $u > 0$. -/
private theorem real_sinc_sub_two_mul {u : ℝ} (hu : 0 < u) :
    Real.sinc u - Real.sinc (2 * u) = 2 * (Real.sin u / u) * Real.sin (u / 2) ^ 2 := by
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have h2u_ne : 2 * u ≠ 0 := by positivity
  rw [Real.sinc_of_ne_zero hu_ne, Real.sinc_of_ne_zero h2u_ne, Real.sin_two_mul]
  have hcos : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have h1 : Real.cos u = 2 * Real.cos (u / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (u / 2)
      rwa [show 2 * (u / 2) = u by ring] at this
    have h2 : Real.sin (u / 2) ^ 2 + Real.cos (u / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (u / 2)
    linarith
  field_simp [hu_ne]
  rw [hcos]
  ring

/-- Pointwise decay bound $|A \cdot \mathrm{sinc}(u)| < 1$ whenever $A > 0$ and $u < -A$. -/
private theorem abs_mul_sinc_lt_one_of_lt_neg {A u : ℝ} (hA : 0 < A) (hu : u < -A) :
    |A * Real.sinc u| < 1 := by
  have hu_ne : u ≠ 0 := by linarith
  have habs_gt : A < |u| := by
    rw [abs_of_neg (by linarith)]
    linarith
  rw [Real.sinc_of_ne_zero hu_ne, abs_mul, abs_of_pos hA, abs_div]
  have h1 : |Real.sin u| / |u| ≤ 1 / |u| :=
    div_le_div_of_nonneg_right (Real.abs_sin_le_one u) (le_of_lt (by linarith))
  have h2 : A * (1 / |u|) < 1 := by
    rw [mul_one_div, div_lt_one (by linarith)]
    exact habs_gt
  have h3 : A * (|Real.sin u| / |u|) ≤ A * (1 / |u|) :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt hA)
  linarith

/-- If `multibandRecoverFrom` agrees with the true samples `sampleSeq T_S x` on every index
$k < k_{\mathrm{start}} + n$, then the $n$-th recursive state `correctedModuloSeq ... n` agrees
with `sampleSeq T_S x` below $k_{\mathrm{start}} + n$ and with `moduloSampleSeq` from
$k_{\mathrm{start}} + n$ onward. -/
private theorem correctedModuloSeq_eq_ite_of_recover_eq
    {P : ℕ} {lam T_S : ℝ} (ω : Fin P → ℝ) (N : ℕ) (x : ℝ → ℂ) (k_start : ℤ) (n : ℕ)
    (hrec : ∀ k < k_start + (n : ℤ),
      multibandRecoverFrom lam T_S ω N k_start (moduloSampleSeq lam T_S x) k =
        sampleSeq T_S x k)
    (m : ℤ) :
    correctedModuloSeq lam (shiftedMultibandFilter T_S ω N) N P k_start
      (moduloSampleSeq lam T_S x) n m =
      if m < k_start + (n : ℤ) then sampleSeq T_S x m else moduloSampleSeq lam T_S x m := by
  induction n generalizing m with
  | zero =>
    simp only [correctedModuloSeq_zero, Nat.cast_zero, add_zero]
    split_ifs with hm
    · have h := hrec m (by simpa using hm)
      rwa [multibandRecoverFrom_of_lt lam T_S ω N k_start _ hm] at h
    · rfl
  | succ n ih =>
    have hrec_prev : ∀ k < k_start + (n : ℤ),
        multibandRecoverFrom lam T_S ω N k_start (moduloSampleSeq lam T_S x) k =
          sampleSeq T_S x k :=
      fun k hk ↦ hrec k (by omega)
    have hstep_eq : recoveredStepResidual lam (shiftedMultibandFilter T_S ω N) N P k_start
        (moduloSampleSeq lam T_S x) n =
        residualSampleSeq lam T_S x (k_start + (n : ℤ)) := by
      have h := hrec (k_start + (n : ℤ)) (by omega)
      rw [multibandRecoverFrom_of_ge lam T_S ω N k_start _ (by omega)] at h
      have htoNat : (k_start + (n : ℤ) - k_start).toNat = n := by omega
      rw [htoNat] at h
      have hsub := congrArg (· - moduloSampleSeq lam T_S x (k_start + (n : ℤ))) h
      rw [add_sub_cancel_left] at hsub
      rw [hsub, moduloSampleSeq_eq_sub_residualSampleSeq]
      ring
    rw [correctedModuloSeq_succ, ih hrec_prev m, hstep_eq, Nat.cast_add, Nat.cast_one]
    by_cases hlt : m < k_start + (n : ℤ)
    · have hne : ¬ m = k_start + (n : ℤ) := by omega
      have hlt' : m < k_start + ((n : ℤ) + 1) := by omega
      simp only [hlt, hne, hlt', ↓reduceIte, add_zero]
    · by_cases heq : m = k_start + (n : ℤ)
      · subst heq
        simp
      · have hgt : ¬ m < k_start + ((n : ℤ) + 1) := by omega
        simp only [hlt, heq, hgt, ↓reduceIte, add_zero]

/-- **Errata Counterexample for Theorem 1, Equation (14)** (`README.md#formalization-notes`,
`arXiv:2510.27110v1`,
§II-B, lines 235–237 and 253):
There exists a concrete 2-band complex multiband signal ($P = 2$, $\Omega_{\mathsf{B}} = 1$,
$\omega = (0, 2)$, $\varphi_0(t) = 20000\,\mathrm{sinc}(t - m_0 T_{\mathsf{S}}) \in \mathcal{B}_1$,
$\varphi_1 = 0$, $M = \beta = 20000 \in 2\lambda\mathbb{Z}$, $\lambda = 1$,
$T_{\mathsf{S}} = \frac{3}{8 e}$, $N = 1 > 0$) with first modulo fold $k_0 > N P + 1 = 3$ and
strictly nonzero printed log denominator ($T_{\mathsf{S}} P 2^{P-1} \Omega_{\mathsf{B}} e =
3/2 > 1$) satisfying every standing and local hypothesis of literal Theorem 1 (Equation (14) as
printed), yet:
1. the Equation (15) bound fails:
   $P (T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e)^N M > \lambda$,
2. the actual filtered signal norm violates $\|(\Psi^N \ast x)[k]\| \le \lambda$ at $k = m_0$:
   $\|(\Psi^N \ast x)[m_0]\| > \lambda$, and
3. the blind unfolding algorithm (`multibandRecoverSeq`) fails to recover $x$:
   $\exists k \in \mathbb{Z},\; \mathrm{multibandRecoverSeq}(y)[k] \ne x[k]$. -/
theorem errata_theorem1_eq14_printed_denominator_counterexample :
    ∃ (ω : Fin 2 → ℝ) (φ : Fin 2 → ℝ → ℂ) (Ω_B M lam beta T_S : ℝ) (N : ℕ) (k₀ : ℤ),
      0 < Ω_B ∧ 0 < T_S ∧ 0 < lam ∧ 0 < M ∧ 0 < N ∧
      IsMultibandSignal Ω_B M ω φ (multibandSignal ω φ) ∧
      (∃ m : ℤ, beta = 2 * lam * (m : ℝ)) ∧ M ≤ beta ∧
      (N * 2 : ℤ) + 1 < k₀ ∧
      (∀ k < k₀, residualSampleSeq lam T_S (multibandSignal ω φ) k = 0) ∧
      residualSampleSeq lam T_S (multibandSignal ω φ) k₀ ≠ 0 ∧
      T_S < 1 / ((2 : ℝ) ^ (2 - 1) * Ω_B * Real.exp 1) ∧
      1 < T_S * (2 : ℝ) * (2 : ℝ) ^ (2 - 1) * Ω_B * Real.exp 1 ∧
      ⌈(Real.log lam - Real.log ((2 : ℝ) * beta)) /
        Real.log (T_S * (2 : ℝ) * (2 : ℝ) ^ (2 - 1) * Ω_B * Real.exp 1)⌉₊ ≤ N ∧
      lam < (2 : ℝ) * (T_S * (2 : ℝ) ^ (2 - 1) * Ω_B * Real.exp 1) ^ N * M ∧
      (∃ k : ℤ, lam <
        ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
          (sampleSeq T_S (multibandSignal ω φ)) k‖) ∧
      (∃ k : ℤ,
        multibandRecoverSeq lam T_S ω N
          (moduloSampleSeq lam T_S (multibandSignal ω φ)) k ≠
          sampleSeq T_S (multibandSignal ω φ) k) := by
  let A : ℝ := 20000
  have hA_pos : 0 < A := by norm_num
  let T_S : ℝ := 3 / (8 * Real.exp 1)
  have hT_pos : 0 < T_S := by positivity
  let m₀ : ℤ := 5 + ⌈A / T_S⌉
  let t₀ : ℝ := (m₀ : ℝ) * T_S
  let ω : Fin 2 → ℝ := ![0, 2]
  let φ : Fin 2 → ℝ → ℂ := fun p t ↦
    if p = 0 then ((A * Real.sinc (t - t₀) : ℝ) : ℂ) else 0
  have hsig_eval : ∀ t : ℝ,
      multibandSignal ω φ t = ((A * Real.sinc (t - t₀) : ℝ) : ℂ) := by
    intro t
    rw [multibandSignal_apply, Fin.sum_univ_two]
    have h1 : (1 : Fin 2) ≠ 0 := by decide
    simp [ω, φ, h1]
  have hsig : IsMultibandSignal 1 A ω φ (multibandSignal ω φ) := by
    rw [isMultibandSignal_iff]
    refine ⟨isMultibandBaseband_iff.mpr fun p ↦ ?_, hasDisjointBands_iff.mpr fun p q hpq ↦ ?_, rfl⟩
    · have hsinc_cont : Continuous (fun t : ℝ ↦ (Real.sinc t : ℂ)) :=
        Complex.continuous_ofReal.comp Real.continuous_sinc
      have hsinc_shift_bl :
          MeasureTheory.IsBandLimited 1 (fun t : ℝ ↦ (Real.sinc (t - t₀) : ℂ)) :=
        isBandLimited_comp_sub_right zero_le_one MeasureTheory.isBandLimited_sinc hsinc_cont t₀
      fin_cases p
      · dsimp [φ]
        have hsmul : (fun t : ℝ ↦ ((A * Real.sinc (t - t₀) : ℝ) : ℂ)) =
            ((A : ℂ) • fun t : ℝ ↦ (Real.sinc (t - t₀) : ℂ)) := by
          funext t; simp
        refine ⟨hsmul ▸ hsinc_shift_bl.smul (A : ℂ),
          Complex.continuous_ofReal.comp
            (continuous_const.mul (Real.continuous_sinc.comp
              (continuous_id.sub continuous_const))),
          fun t ↦ ?_⟩
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hA_pos]
        nlinarith [Real.abs_sinc_le_one (t - t₀)]
      · dsimp [φ]
        exact ⟨MeasureTheory.isBandLimited_zero 1, continuous_const,
          fun _ ↦ by simp; linarith⟩
    · fin_cases p <;> fin_cases q
      · exact False.elim (hpq rfl)
      · dsimp [ω]; norm_num
      · dsimp [ω]; norm_num
      · exact False.elim (hpq rfl)
  have hres_m₀ : residualSampleSeq 1 T_S (multibandSignal ω φ) m₀ ≠ 0 := by
    rw [residualSampleSeq_apply, sampleSeq_apply, hsig_eval]
    dsimp only [t₀]
    rw [sub_self, Real.sinc_zero, mul_one]
    intro hzero
    have hre := congrArg Complex.re hzero
    simp only [modResidualComplex_re, Complex.ofReal_re, Complex.zero_re] at hre
    rw [Real.moduloResidue_eq_two_mul_floor zero_lt_one] at hre
    have hfl : ⌊A / (2 * 1) + 1 / 2⌋ = 10000 := by
      rw [Int.floor_eq_iff]
      dsimp only [A]
      norm_num
    rw [hfl] at hre
    norm_num at hre
  have hres_zero_of_le_four : ∀ k : ℤ, k ≤ 4 →
      residualSampleSeq 1 T_S (multibandSignal ω φ) k = 0 := by
    intro k hk
    refine residualSampleSeq_eq_zero_of_norm_lt ?_
    rw [sampleSeq_apply, hsig_eval, Complex.norm_real, Real.norm_eq_abs]
    have hu_lt : (k : ℝ) * T_S - t₀ < -A := by
      dsimp only [t₀, m₀]
      have hceil_ge : A / T_S ≤ (⌈A / T_S⌉ : ℝ) := Int.le_ceil _
      have hk_le : (k : ℝ) ≤ 4 := by exact_mod_cast hk
      have hdiff : (k : ℝ) - ((5 + ⌈A / T_S⌉ : ℤ) : ℝ) ≤ -1 - A / T_S := by
        push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_right hdiff (le_of_lt hT_pos)
      have hcancel : (-1 - A / T_S) * T_S = -T_S - A := by
        rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hT_pos)]; ring
      have hrew : (k : ℝ) * T_S - ((5 + ⌈A / T_S⌉ : ℤ) : ℝ) * T_S =
          ((k : ℝ) - ((5 + ⌈A / T_S⌉ : ℤ) : ℝ)) * T_S := by ring
      linarith
    exact abs_mul_sinc_lt_one_of_lt_neg hA_pos hu_lt
  have hbdd : ∃ b : ℤ, ∀ k ∈ {k : ℤ |
      residualSampleSeq 1 T_S (multibandSignal ω φ) k ≠ 0}, b ≤ k := by
    refine ⟨5, fun k hk ↦ ?_⟩
    by_contra hlt
    exact hk (hres_zero_of_le_four k (by omega))
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Int.exists_least_of_bdd hbdd ⟨m₀, hres_m₀⟩
  have hk₀_gt : (1 * 2 : ℤ) + 1 < k₀ := by
    by_contra hle
    exact hk₀_mem (hres_zero_of_le_four k₀ (by omega))
  have hfold : ∀ k < k₀, residualSampleSeq 1 T_S (multibandSignal ω φ) k = 0 := by
    intro k hk
    by_contra hne
    have := hk₀_min k hne
    omega
  have hm₀_ge_three : (3 : ℤ) ≤ m₀ := by
    have : (0 : ℤ) ≤ ⌈A / T_S⌉ := Int.ceil_nonneg (by positivity)
    dsimp only [m₀]; omega
  -- Evaluate the imaginary part of `(Ψ^1 * x)[m₀]` and prove it exceeds `1 = lam`.
  have him_gt : 1 < (seqConv (filterPow (fullMultibandFilter T_S ω) 1)
      (sampleSeq T_S (multibandSignal ω φ)) m₀).im := by
    have hfilt : filterPow (fullMultibandFilter T_S ω) 1 =
        filterConv (singleBandFilter 2 T_S) (singleBandFilter 0 T_S) := by
      rw [filterPow_one, fullMultibandFilter_def]
      have huniv : (Finset.univ : Finset (Fin 2)) = insert 1 {0} := by decide
      rw [huniv, multibandFilter_insert T_S {0} ω (by decide), multibandFilter_singleton]
      simp [ω]
    rw [hfilt, seqConv_filterConv, seqConv_singleBandFilter_apply]
    have hd_eval : ∀ k : ℤ,
        seqConv (singleBandFilter 0 T_S) (sampleSeq T_S (multibandSignal ω φ)) k =
          ((A * Real.sinc ((k : ℝ) * T_S - t₀) -
            A * Real.sinc (((k - 1 : ℤ) : ℝ) * T_S - t₀) : ℝ) : ℂ) := by
      intro k
      rw [seqConv_singleBandFilter_apply, sampleSeq_apply, sampleSeq_apply, hsig_eval, hsig_eval]
      simp
    rw [hd_eval m₀, hd_eval (m₀ - 1)]
    have harg1 : (((m₀ - 1 : ℤ) : ℝ) * T_S - t₀) = -T_S := by
      dsimp only [t₀]; push_cast; ring
    have harg2 : (((m₀ - 1 - 1 : ℤ) : ℝ) * T_S - t₀) = -(2 * T_S) := by
      dsimp only [t₀]; push_cast; ring
    rw [harg1, harg2, real_sinc_neg T_S, real_sinc_neg (2 * T_S)]
    have hexp_im :
        (Complex.exp (-Complex.I * ((2 : ℝ) : ℂ) * (T_S : ℂ))).im = -Real.sin (2 * T_S) := by
      have hcast :
          (-Complex.I * ((2 : ℝ) : ℂ) * (T_S : ℂ)) = ((-(2 * T_S) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hcast, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_im, Complex.ofReal_re,
      hexp_im]
    have hsimp_im :
        0 - ((Complex.exp (-Complex.I * ((2 : ℝ) : ℂ) * (T_S : ℂ))).re * 0 +
          -Real.sin (2 * T_S) * (A * Real.sinc T_S - A * Real.sinc (2 * T_S))) =
          Real.sin (2 * T_S) * (A * (Real.sinc T_S - Real.sinc (2 * T_S))) := by ring
    rw [hsimp_im, real_sinc_sub_two_mul hT_pos]
    have hexp_gt2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hexp_le4 : Real.exp 1 ≤ 4 := by
      have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        rw [Real.exp_neg] at h1
        have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
        have := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
        rw [inv_mul_cancel₀ hpos.ne'] at this
        linarith
      have h3 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hT_ge : (3 : ℝ) / 32 ≤ T_S := by
      dsimp only [T_S]
      have h1 : (3 : ℝ) / (8 * 4) ≤ 3 / (8 * Real.exp 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      linarith
    have h2T_le1 : 2 * T_S ≤ 1 := by
      dsimp only [T_S]
      have h1 : 2 * (3 / (8 * Real.exp 1)) = 6 / (8 * Real.exp 1) := by ring
      rw [h1, div_le_one (by positivity)]
      linarith
    have hsin2T : T_S ≤ Real.sin (2 * T_S) := by
      have := half_mul_le_sin (u := 2 * T_S) (by linarith) h2T_le1
      linarith
    have hsinT : T_S / 2 ≤ Real.sin T_S :=
      half_mul_le_sin (u := T_S) (le_of_lt hT_pos) (by linarith)
    have hsinT2 : T_S / 4 ≤ Real.sin (T_S / 2) := by
      have := half_mul_le_sin (u := T_S / 2) (by linarith) (by linarith)
      linarith
    have hsinT_div : (1 : ℝ) / 2 ≤ Real.sin T_S / T_S := by
      rw [le_div_iff₀ hT_pos]; linarith
    have hsinT2_sq : (T_S / 4) ^ 2 ≤ Real.sin (T_S / 2) ^ 2 := by
      nlinarith [hsinT2]
    have hprod_ge : A * T_S ^ 3 / 16 ≤
        Real.sin (2 * T_S) * (A * (2 * (Real.sin T_S / T_S) * Real.sin (T_S / 2) ^ 2)) := by
      have hinner : T_S ^ 2 / 16 ≤ 2 * (Real.sin T_S / T_S) * Real.sin (T_S / 2) ^ 2 := by
        nlinarith [hsinT_div, hsinT2_sq]
      nlinarith [hsin2T, hinner]
    have hcube : (27 : ℝ) / 32768 ≤ T_S ^ 3 := by
      have : ((3 : ℝ) / 32) ^ 3 ≤ T_S ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hT_ge 3
      linarith
    dsimp only [A] at hprod_ge ⊢
    linarith
  have hnorm_gt : 1 < ‖seqConv (filterPow (fullMultibandFilter T_S ω) 1)
      (sampleSeq T_S (multibandSignal ω φ)) m₀‖ := by
    have habs : |(seqConv (filterPow (fullMultibandFilter T_S ω) 1)
        (sampleSeq T_S (multibandSignal ω φ)) m₀).im| ≤
        ‖seqConv (filterPow (fullMultibandFilter T_S ω) 1)
          (sampleSeq T_S (multibandSignal ω φ)) m₀‖ :=
      Complex.abs_im_le_norm _
    have : 1 < |(seqConv (filterPow (fullMultibandFilter T_S ω) 1)
        (sampleSeq T_S (multibandSignal ω φ)) m₀).im| :=
      lt_of_lt_of_le him_gt (le_abs_self _)
    linarith
  -- Deduce that the blind unfolding decoder fails on at least one sample index.
  have hdec_fail : ∃ k : ℤ,
      multibandRecoverSeq 1 T_S ω 1
        (moduloSampleSeq 1 T_S (multibandSignal ω φ)) k ≠
        sampleSeq T_S (multibandSignal ω φ) k := by
    by_contra hall
    push Not at hall
    let n : ℕ := (m₀ - 3).toNat
    have hn_eq : (3 : ℤ) + (n : ℤ) = m₀ := by
      dsimp only [n]
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have hall_from : ∀ k : ℤ,
        multibandRecoverFrom 1 T_S ω 1 3
          (moduloSampleSeq 1 T_S (multibandSignal ω φ)) k =
          sampleSeq T_S (multibandSignal ω φ) k := by
      intro k
      simpa [multibandRecoverSeq_def] using hall k
    have hy_n := correctedModuloSeq_eq_ite_of_recover_eq ω 1 (multibandSignal ω φ) 3 n
      (fun k _ ↦ hall_from k)
    let y_n := correctedModuloSeq 1 (shiftedMultibandFilter T_S ω 1) 1 2 3
      (moduloSampleSeq 1 T_S (multibandSignal ω φ)) n
    let r_n : ℤ → ℂ := fun m ↦
      if m < m₀ then 0 else residualSampleSeq 1 T_S (multibandSignal ω φ) m
    have hdecomp : y_n = sampleSeq T_S (multibandSignal ω φ) - r_n := by
      funext m
      rw [Pi.sub_apply]
      dsimp only [y_n, r_n]
      rw [hy_n m, hn_eq]
      split_ifs with hm
      · rw [sub_zero]
      · exact moduloSampleSeq_eq_sub_residualSampleSeq 1 T_S (multibandSignal ω φ) m
    have hconv_r : seqConv (shiftedMultibandFilter T_S ω 1) r_n
        (m₀ - ((1 : ℕ) : ℤ) * ((2 : ℕ) : ℤ)) =
        residualSampleSeq 1 T_S (multibandSignal ω φ) m₀ := by
      rw [seqConv_shiftedMultibandFilter_eq_at_first_fold T_S ω 1 r_n m₀
        (fun j _ hj ↦ by dsimp only [r_n]; simp [hj])]
      dsimp only [r_n]; simp
    have hconv_y : seqConv (shiftedMultibandFilter T_S ω 1) y_n
        (m₀ - ((1 : ℕ) : ℤ) * ((2 : ℕ) : ℤ)) =
        seqConv (filterPow (fullMultibandFilter T_S ω) 1)
          (sampleSeq T_S (multibandSignal ω φ)) m₀ -
        residualSampleSeq 1 T_S (multibandSignal ω φ) m₀ := by
      rw [hdecomp, seqConv_sub, hconv_r, seqConv_shiftedMultibandFilter_apply, sub_add_cancel]
    have hstep_m₀ : recoveredStepResidual 1 (shiftedMultibandFilter T_S ω 1) 1 2 3
        (moduloSampleSeq 1 T_S (multibandSignal ω φ)) n =
        residualSampleSeq 1 T_S (multibandSignal ω φ) m₀ := by
      have h := hall_from m₀
      rw [multibandRecoverFrom_of_ge 1 T_S ω 1 3 _ hm₀_ge_three] at h
      have hsub := congrArg (· - moduloSampleSeq 1 T_S (multibandSignal ω φ) m₀) h
      rw [add_sub_cancel_left] at hsub
      rw [hsub, moduloSampleSeq_eq_sub_residualSampleSeq]
      ring
    have hmod_eq : centeredModComplex 1
        (seqConv (shiftedMultibandFilter T_S ω 1) y_n (m₀ - ((1 : ℕ) : ℤ) * ((2 : ℕ) : ℤ))) =
        seqConv (filterPow (fullMultibandFilter T_S ω) 1)
          (sampleSeq T_S (multibandSignal ω φ)) m₀ := by
      rw [recoveredStepResidual_def] at hstep_m₀
      change centeredModComplex 1
          (seqConv (shiftedMultibandFilter T_S ω 1) y_n
            ((3 : ℤ) + (n : ℤ) - ((1 : ℕ) : ℤ) * ((2 : ℕ) : ℤ))) -
        seqConv (shiftedMultibandFilter T_S ω 1) y_n
          ((3 : ℤ) + (n : ℤ) - ((1 : ℕ) : ℤ) * ((2 : ℕ) : ℤ)) =
        residualSampleSeq 1 T_S (multibandSignal ω φ) m₀ at hstep_m₀
      rw [hn_eq, hconv_y] at hstep_m₀
      rw [hconv_y]
      linear_combination hstep_m₀
    have him_eq' := congrArg Complex.im hmod_eq
    rw [centeredModComplex_im] at him_eq'
    have him_lt : (seqConv (filterPow (fullMultibandFilter T_S ω) 1)
        (sampleSeq T_S (multibandSignal ω φ)) m₀).im < 1 := by
      rw [← him_eq']
      exact Real.centeredModulo_lt zero_lt_one _
    linarith
  have harg : T_S * (2 : ℝ) * (2 : ℝ) ^ (2 - 1) * 1 * Real.exp 1 = 3 / 2 := by
    have hexp_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    dsimp only [T_S]; field_simp; norm_num
  refine ⟨ω, φ, 1, A, 1, A, T_S, 1, k₀,
    by norm_num, hT_pos, by norm_num, hA_pos, Nat.zero_lt_one, hsig,
    ⟨10000, by dsimp only [A]; norm_num⟩, le_rfl,
    hk₀_gt, hfold, hk₀_mem, ?_, ?_, ?_, ?_, ⟨m₀, hnorm_gt⟩, hdec_fail⟩
  · have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    have h1 : (3 : ℝ) / (8 * Real.exp 1) < 4 / (8 * Real.exp 1) :=
      div_lt_div_of_pos_right (by norm_num) (by positivity)
    have h2 : (4 : ℝ) / (8 * Real.exp 1) = 1 / ((2 : ℝ) ^ (2 - 1) * 1 * Real.exp 1) := by
      have : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
      field_simp; norm_num
    dsimp only [T_S]; linarith
  · rw [harg]; norm_num
  · rw [harg]
    have hnum : Real.log 1 - Real.log ((2 : ℝ) * A) ≤ 0 := by
      rw [Real.log_one, zero_sub, neg_nonpos]
      exact Real.log_nonneg (by dsimp only [A]; norm_num)
    have hden : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    have hdiv : (Real.log 1 - Real.log ((2 : ℝ) * A)) / Real.log (3 / 2 : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden)
    rw [Nat.ceil_eq_zero.mpr hdiv]
    exact Nat.zero_le 1
  · have hexp_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    have hval :
        (2 : ℝ) * (T_S * (2 : ℝ) ^ (2 - 1) * 1 * Real.exp 1) ^ 1 * A = 30000 := by
      dsimp only [T_S, A]; field_simp; norm_num
    rw [hval]; norm_num

/-! ## Section 2: Intended-Domain Joint Non-Vacuity Theorem -/

/-- **Intended-Domain Joint Non-Vacuity Theorem**:
There exists a concrete 2-band complex multiband signal ($P = 2$, $\Omega_{\mathsf{B}} = 1$,
$\lambda = 1$, $M = \beta = 2 \in 2\lambda\mathbb{Z}$, $T_{\mathsf{S}} = \frac{1}{8 e}$, $N = 2$)
built from shifted `Real.sinc` baseband signals such that:
1. `IsMultibandSignal Ω_B M ω φ (multibandSignal ω φ)` holds (genuine bandlimited continuous
   basebands in $\mathcal{B}_1$ and disjoint carrier frequencies $\omega = (0, 2)$) at the tight
   boundary $M = \beta$,
2. Both the repaired and the printed sampling rate and filter order conditions of Theorem 1
   (Equation (14)) hold,
3. There exists a first modulo fold index $k_0 > 2 N P + 1$ (hence also $k_0 > N P + 1$) such that
   $r[k] = 0$ for all $k < k_0$ and $r[k_0] \ne 0$ (so genuine non-trivial modulo folding
   $y[k_0] \ne x[k_0]$ occurs), and
4. Both the blind Theorem 1 decoder (`multibandRecoverSeq`) and Algorithm 1 (`multibandUnfoldAlg`)
   recover $x(k T_{\mathsf{S}})$ from the modulo samples
   $y[k] = \mathscr{M}_\lambda(x(k T_{\mathsf{S}}))$ at every $k \in \mathbb{Z}$. -/
theorem exists_multiband_signal_with_genuine_fold_and_exact_recovery :
    ∃ (ω : Fin 2 → ℝ) (φ : Fin 2 → ℝ → ℂ) (Ω_B M lam beta T_S : ℝ) (N : ℕ) (k₀ : ℤ),
      0 < Ω_B ∧ 0 < T_S ∧ 0 < lam ∧ 0 < M ∧ M ≤ beta ∧
      IsMultibandSignal Ω_B M ω φ (multibandSignal ω φ) ∧
      (∃ m : ℤ, beta = 2 * lam * (m : ℝ)) ∧
      2 * (N * 2 : ℤ) + 1 ≤ k₀ ∧
      (N * 2 : ℤ) + 1 < k₀ ∧
      (∀ k < k₀, residualSampleSeq lam T_S (multibandSignal ω φ) k = 0) ∧
      residualSampleSeq lam T_S (multibandSignal ω φ) k₀ ≠ 0 ∧
      moduloSampleSeq lam T_S (multibandSignal ω φ) k₀ ≠
        sampleSeq T_S (multibandSignal ω φ) k₀ ∧
      T_S < 1 / ((2 : ℝ) * (2 : ℝ) ^ (2 - 1) * Ω_B * Real.exp 1) ∧
      ⌈(Real.log lam - Real.log ((2 : ℝ) * beta)) /
        Real.log (T_S * (2 : ℝ) ^ (2 - 1) * Ω_B * Real.exp 1)⌉₊ ≤ N ∧
      ⌈(Real.log lam - Real.log ((2 : ℝ) * beta)) /
        Real.log (T_S * (2 : ℝ) * (2 : ℝ) ^ (2 - 1) * Ω_B * Real.exp 1)⌉₊ ≤ N ∧
      (∀ k : ℤ,
        multibandRecoverSeq lam T_S ω N
          (moduloSampleSeq lam T_S (multibandSignal ω φ)) k =
          sampleSeq T_S (multibandSignal ω φ) k) ∧
      (∀ k : ℤ,
        multibandUnfoldAlg lam T_S ω N
          (moduloSampleSeq lam T_S (multibandSignal ω φ)) k =
          sampleSeq T_S (multibandSignal ω φ) k) := by
  let T_S : ℝ := 1 / (8 * Real.exp 1)
  have hT_pos : 0 < T_S := by positivity
  let m₀ : ℤ := 11 + ⌈(2 : ℝ) / T_S⌉
  let t₀ : ℝ := (m₀ : ℝ) * T_S
  let ω : Fin 2 → ℝ := ![0, 2]
  let φ : Fin 2 → ℝ → ℂ := fun p t ↦
    if p = 0 then (((2 : ℝ) * Real.sinc (t - t₀) : ℝ) : ℂ) else 0
  have hφ_baseband : IsMultibandBaseband 1 2 φ := by
    rw [isMultibandBaseband_iff]
    intro p
    have hsinc_cont : Continuous (fun t : ℝ ↦ (Real.sinc t : ℂ)) :=
      Complex.continuous_ofReal.comp Real.continuous_sinc
    have hsinc_shift_bl :
        MeasureTheory.IsBandLimited 1 (fun t : ℝ ↦ (Real.sinc (t - t₀) : ℂ)) :=
      isBandLimited_comp_sub_right zero_le_one MeasureTheory.isBandLimited_sinc hsinc_cont t₀
    fin_cases p
    · dsimp [φ]
      have hsmul : (fun t : ℝ ↦ (((2 : ℝ) * Real.sinc (t - t₀) : ℝ) : ℂ)) =
          ((2 : ℂ) • fun t : ℝ ↦ (Real.sinc (t - t₀) : ℂ)) := by
        funext t; simp
      refine ⟨hsmul ▸ hsinc_shift_bl.smul (2 : ℂ),
        Complex.continuous_ofReal.comp
          (continuous_const.mul (Real.continuous_sinc.comp
            (continuous_id.sub continuous_const))),
        fun t ↦ ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.abs_sinc_le_one (t - t₀)]
    · dsimp [φ]
      exact ⟨MeasureTheory.isBandLimited_zero 1, continuous_const,
        fun _ ↦ by simp⟩
  have hdisj : HasDisjointBands 1 ω := by
    rw [hasDisjointBands_iff]
    intro p q hpq
    fin_cases p <;> fin_cases q
    · exact False.elim (hpq rfl)
    · dsimp [ω]; norm_num
    · dsimp [ω]; norm_num
    · exact False.elim (hpq rfl)
  have hx_sig : IsMultibandSignal 1 2 ω φ (multibandSignal ω φ) :=
    isMultibandSignal_iff.mpr ⟨hφ_baseband, hdisj, rfl⟩
  have hsig_eval : ∀ t : ℝ,
      multibandSignal ω φ t = (((2 : ℝ) * Real.sinc (t - t₀) : ℝ) : ℂ) := by
    intro t
    rw [multibandSignal_apply, Fin.sum_univ_two]
    have h1 : (1 : Fin 2) ≠ 0 := by decide
    simp [ω, φ, h1]
  have hsample_m₀ : sampleSeq T_S (multibandSignal ω φ) m₀ = (2 : ℂ) := by
    rw [sampleSeq_apply, hsig_eval]
    dsimp only [t₀]
    simp [Real.sinc_zero]
  have hres_m₀ : residualSampleSeq 1 T_S (multibandSignal ω φ) m₀ ≠ 0 := by
    rw [residualSampleSeq_apply, hsample_m₀]
    intro hzero
    have hre := congrArg Complex.re hzero
    simp only [modResidualComplex_re, Complex.zero_re] at hre
    rw [Real.moduloResidue_eq_two_mul_floor zero_lt_one] at hre
    have hfl : ⌊(2 : ℂ).re / (2 * 1) + 1 / 2⌋ = 1 := by
      have : (2 : ℂ).re / (2 * 1) + 1 / 2 = (3 / 2 : ℝ) := by norm_num
      rw [this]
      exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hfl] at hre
    norm_num at hre
  have hres_zero_of_le_nine : ∀ k : ℤ, k ≤ 9 →
      residualSampleSeq 1 T_S (multibandSignal ω φ) k = 0 := by
    intro k hk
    refine residualSampleSeq_eq_zero_of_norm_lt ?_
    rw [sampleSeq_apply, hsig_eval, Complex.norm_real, Real.norm_eq_abs]
    have hu_lt : (k : ℝ) * T_S - t₀ < -2 := by
      dsimp only [t₀, m₀]
      have hceil_ge : (2 : ℝ) / T_S ≤ (⌈(2 : ℝ) / T_S⌉ : ℝ) := Int.le_ceil _
      have hk_le : (k : ℝ) ≤ 9 := by exact_mod_cast hk
      have hdiff : (k : ℝ) - ((11 + ⌈(2 : ℝ) / T_S⌉ : ℤ) : ℝ) ≤ -2 - (2 : ℝ) / T_S := by
        push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_right hdiff (le_of_lt hT_pos)
      have hcancel : (-2 - (2 : ℝ) / T_S) * T_S = -2 * T_S - 2 := by
        rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hT_pos)]
      have hrew : (k : ℝ) * T_S - ((11 + ⌈(2 : ℝ) / T_S⌉ : ℤ) : ℝ) * T_S =
          ((k : ℝ) - ((11 + ⌈(2 : ℝ) / T_S⌉ : ℤ) : ℝ)) * T_S := by ring
      linarith
    exact abs_mul_sinc_lt_one_of_lt_neg (by norm_num : (0 : ℝ) < 2) hu_lt
  have hbdd : ∃ b : ℤ, ∀ k ∈ {k : ℤ |
      residualSampleSeq 1 T_S (multibandSignal ω φ) k ≠ 0}, b ≤ k := by
    refine ⟨10, fun k hk ↦ ?_⟩
    by_contra hlt
    exact hk (hres_zero_of_le_nine k (by omega))
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Int.exists_least_of_bdd hbdd ⟨m₀, hres_m₀⟩
  have hk₀_alg : 2 * (2 * 2 : ℤ) + 1 ≤ k₀ := by
    by_contra hlt
    exact hk₀_mem (hres_zero_of_le_nine k₀ (by omega))
  have hk₀_gt : (2 * 2 : ℤ) + 1 < k₀ := by omega
  have hfold : ∀ k < k₀, residualSampleSeq 1 T_S (multibandSignal ω φ) k = 0 := by
    intro k hk
    by_contra hne
    have := hk₀_min k hne
    omega
  have hmod_ne :
      moduloSampleSeq 1 T_S (multibandSignal ω φ) k₀ ≠
        sampleSeq T_S (multibandSignal ω φ) k₀ := by
    intro hEq
    rw [moduloSampleSeq_eq_sub_residualSampleSeq, sub_eq_self] at hEq
    exact hk₀_mem hEq
  have hrate_printed :
      T_S < 1 / ((2 : ℝ) * (2 : ℝ) ^ (2 - 1) * 1 * Real.exp 1) := by
    dsimp only [T_S]
    have h1 : (1 : ℝ) / (8 * Real.exp 1) < 2 / (8 * Real.exp 1) :=
      div_lt_div_of_pos_right (by norm_num) (by positivity)
    have h2 : (2 : ℝ) / (8 * Real.exp 1) =
        1 / ((2 : ℝ) * (2 : ℝ) ^ (2 - 1) * 1 * Real.exp 1) := by
      have : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
      field_simp; norm_num
    linarith
  have hrate_full : T_S < 1 / ((2 : ℝ) ^ (2 - 1) * 1 * Real.exp 1) := by
    dsimp only [T_S]
    have h1 : (1 : ℝ) / (8 * Real.exp 1) < 4 / (8 * Real.exp 1) :=
      div_lt_div_of_pos_right (by norm_num) (by positivity)
    have h2 : (4 : ℝ) / (8 * Real.exp 1) = 1 / ((2 : ℝ) ^ (2 - 1) * 1 * Real.exp 1) := by
      have : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
      field_simp; norm_num
    linarith
  have hN_repaired :
      ⌈(Real.log 1 - Real.log ((2 : ℝ) * 2)) /
        Real.log (T_S * (2 : ℝ) ^ (2 - 1) * 1 * Real.exp 1)⌉₊ ≤ 2 := by
    have hexp_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    have harg : T_S * (2 : ℝ) ^ (2 - 1) * 1 * Real.exp 1 = (4 : ℝ)⁻¹ := by
      dsimp only [T_S]; field_simp; norm_num
    have hnum : (2 : ℝ) * 2 = 4 := by norm_num
    have hlog4 : Real.log 4 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [harg, hnum, Real.log_one, zero_sub, Real.log_inv, neg_div_neg_eq, div_self hlog4]
    norm_num
  have hN_printed :
      ⌈(Real.log 1 - Real.log ((2 : ℝ) * 2)) /
        Real.log (T_S * (2 : ℝ) * (2 : ℝ) ^ (2 - 1) * 1 * Real.exp 1)⌉₊ ≤ 2 := by
    have hexp_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    have harg : T_S * (2 : ℝ) * (2 : ℝ) ^ (2 - 1) * 1 * Real.exp 1 = (2 : ℝ)⁻¹ := by
      dsimp only [T_S]; field_simp; norm_num
    have hnum : (2 : ℝ) * 2 = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [harg, hnum, Real.log_one, zero_sub, Real.log_inv, Real.log_pow,
      neg_div_neg_eq, Nat.cast_ofNat, mul_div_cancel_right₀ 2 hlog2]
    norm_num
  refine ⟨ω, φ, 1, 2, 1, 2, T_S, 2, k₀,
    by norm_num, hT_pos, by norm_num, by norm_num, le_rfl,
    hx_sig, ⟨1, by norm_num⟩, hk₀_alg, hk₀_gt, hfold, hk₀_mem, hmod_ne,
    hrate_printed, hN_repaired, hN_printed, ?_, ?_⟩
  · exact theorem1_multiband_unfolding_printed_rate (by decide) (by norm_num) hT_pos
      (by norm_num) hx_sig ⟨1, by norm_num⟩ le_rfl hk₀_gt hfold hrate_printed hN_printed
  · exact algorithm1_multiband_unfolding (by decide) (by norm_num) hT_pos
      (by norm_num) hx_sig ⟨1, by norm_num⟩ le_rfl hk₀_alg hfold hrate_full hN_repaired

end Papers.arxiv_2510_27110

end
