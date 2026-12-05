module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Claudio A. Gallegos,
   Néstor Jara, "Discrete $\mu$-dichotomy spectrum: beyond uniformity and new insights",
   arXiv:2501.04676v1, https://arxiv.org/abs/2501.04676. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04676.SpectralTheorem

/-!
# Optimal Dichotomy Constants and Spectral-Gap Asymptotics

Formalizes Section 4 of `arXiv:2501.04676v1`:

- Monotonicity and parameter-perturbation stability of `sNμD` and `NμD` dichotomy constants
  (`Newintroresumida.tex:939–940`).
- Regions of stable and unstable dichotomy constants $\mathrm{St}_P$ and $\mathrm{Un}_P$
  (`stableRegion`, `unstableRegion`) together with their $\mu\mathrm{D}$ and
  $\mathrm{sN}\mu\mathrm{D}$ counterparts (`Remark 4.4`).
- **Proposition 4.3**: sharp box inclusions and boundedness of
  $\mathrm{St}_P$ ($P \ne 0$) and $\mathrm{Un}_P$ ($P \ne \mathrm{Id}$) under
  $(\mathrm{N}\mu, \varepsilon)$-bounded growth.
- Optimal stable and unstable ratios $\mathfrak{st}_P = \inf\{\alpha + \theta : (\alpha, \theta) \in
  \mathrm{St}_P\}$ and $\mathfrak{un}_P = \sup\{\beta - \nu : (\beta, \nu) \in \mathrm{Un}_P\}$.
- **Lemma 4.6**: $(\mathrm{N}\mu, \varepsilon)$-bounded growth of the $\gamma$-weighted system with
  constants $\widehat{K}$ and $a + \lvert\gamma\rvert$, together with uniform boundedness of
  $\mathrm{St}_{P_i}^\gamma$ and $\mathrm{Un}_{P_i}^\gamma$ on bounded spectral gaps (`Remark 4.7`).
- **Proposition 4.9**: antitonicity, $1$-Lipschitz regularity, and continuity of
  $\gamma \mapsto \mathfrak{un}_{P}^\gamma$ and $\gamma \mapsto \mathfrak{st}_{P}^\gamma$ on every
  spectral gap (`Claims 1 & 2`).
- **Theorem 4.10**: vanishing one-sided limits at finite spectral-gap endpoints
  ($\lim_{\gamma \to b_i^+} \mathfrak{st}_{P_i}^\gamma = \lim_{\gamma \to a_{i+1}^-}
  \mathfrak{un}_{P_i}^\gamma = 0$, including $\mathfrak{st}_{\mathrm{Id}}$ at $b_m^+$ and
  $\mathfrak{un}_0$ at $a_1^-$) and divergence on unbounded spectral gaps
  ($\lim_{\gamma \to +\infty} -\mathfrak{st}_{\mathrm{Id}}^\gamma =
  \lim_{\gamma \to -\infty} \mathfrak{un}_0^\gamma = +\infty$).
- **Remark 4.11**: characterization of left and right interval endpoints
  $a_i, b_i$ of $\Sigma_{\mathrm{N}\mu\mathrm{D}}(A)$ via vanishing one-sided limits of
  $\mathfrak{un}_P^\gamma$ and $\mathfrak{st}_P^\gamma$.

## Main declarations

- `Papers.arxiv_2501_04676.AdmitsSNMuDWith.mono_params`,
  `Papers.arxiv_2501_04676.AdmitsNMuDWith.mono_params`
- `Papers.arxiv_2501_04676.stableRegion`, `Papers.arxiv_2501_04676.unstableRegion`,
  `Papers.arxiv_2501_04676.stableRegion_subset_of_boundedGrowth`,
  `Papers.arxiv_2501_04676.unstableRegion_subset_of_boundedGrowth`
- `Papers.arxiv_2501_04676.optimalStableRatio`, `Papers.arxiv_2501_04676.optimalUnstableRatio`,
  `Papers.arxiv_2501_04676.weightedOptimalStableRatio`,
  `Papers.arxiv_2501_04676.weightedOptimalUnstableRatio`
- `Papers.arxiv_2501_04676.hasBoundedGrowthWith_weightedSystem`
- `Papers.arxiv_2501_04676.antitoneOn_and_continuousOn_weightedOptimalUnstableRatio`,
  `Papers.arxiv_2501_04676.antitoneOn_and_continuousOn_weightedOptimalStableRatio`
- `Papers.arxiv_2501_04676.tendsto_weightedOptimalUnstableRatio_left_zero`,
  `Papers.arxiv_2501_04676.tendsto_weightedOptimalStableRatio_right_zero`,
  `Papers.arxiv_2501_04676.tendsto_neg_weightedOptimalStableRatio_one_atTop`,
  `Papers.arxiv_2501_04676.tendsto_weightedOptimalUnstableRatio_zero_atBot`
- `Papers.arxiv_2501_04676.eq_left_endpoint_of_tendsto_unstable_zero`,
  `Papers.arxiv_2501_04676.eq_right_endpoint_of_tendsto_stable_zero`

## Source correspondence

Corresponds to `Newintroresumida.tex` (`arXiv:2501.04676v1`),
Section 4 (`\label{optdichconst}`, and `\label{boundarypoints}`).
-/

public section

namespace Papers.arxiv_2501_04676

open Filter
open scoped Matrix.Norms.L2Operator Topology

/-! ### Parameter perturbations (`Newintroresumida.tex:939–940`) -/

/-- Monotonicity of `HasDichotomyBounds` under relaxing `(α, β, θ, ν)` to `(α', β', θ', ν')` with
`α ≤ α'`, `β' ≤ β`, `θ ≤ θ'`, and `ν ≤ ν'`. -/
lemma HasDichotomyBounds.mono_params {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {K α β θ ν α' β' θ' ν' : ℝ}
    (hB : HasDichotomyBounds μ A P K α β θ ν)
    (hα : α ≤ α') (hβ : β' ≤ β) (hθ : θ ≤ θ') (hν : ν ≤ ν') :
    HasDichotomyBounds μ A P K α' β' θ' ν' := by
  rw [hasDichotomyBounds_iff] at hB ⊢
  rcases hB with ⟨hP, hK, hfwd, hbwd⟩
  refine ⟨hP, hK, fun k n hnk ↦ ?_, fun k n hkn ↦ ?_⟩
  · have hr1 : (μ k / μ n) ^ α ≤ (μ k / μ n) ^ α' :=
      Real.rpow_le_rpow_of_exponent_le (μ.one_le_div_of_le hnk) hα
    have hr2 : (μ n) ^ (intSign n * θ) ≤ (μ n) ^ (intSign n * θ') :=
      μ.rpow_intSign_mono n hθ
    calc ‖fwdEvol A k n * P n‖
        ≤ K * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ) := hfwd k n hnk
      _ ≤ K * (μ k / μ n) ^ α' * (μ n) ^ (intSign n * θ') :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr1 (by linarith)) hr2
            (Real.rpow_nonneg (μ.nonneg n) _)
            (mul_nonneg (by linarith) (Real.rpow_nonneg (μ.div_nonneg k n) _))
  · have hr1 : (μ k / μ n) ^ β ≤ (μ k / μ n) ^ β' :=
      Real.rpow_le_rpow_of_exponent_ge (μ.div_pos k n) (μ.div_le_one_of_ge hkn) hβ
    have hr2 : (μ n) ^ (intSign n * ν) ≤ (μ n) ^ (intSign n * ν') :=
      μ.rpow_intSign_mono n hν
    calc ‖bwdComplEvol A P k n‖
        ≤ K * (μ k / μ n) ^ β * (μ n) ^ (intSign n * ν) := hbwd k n hkn
      _ ≤ K * (μ k / μ n) ^ β' * (μ n) ^ (intSign n * ν') :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr1 (by linarith)) hr2
            (Real.rpow_nonneg (μ.nonneg n) _)
            (mul_nonneg (by linarith) (Real.rpow_nonneg (μ.div_nonneg k n) _))

/-- Perturbation stability of `sNμD` parameters (`Newintroresumida.tex:939`): if `A` admits `sNμD`
with `(P; α, β, θ, ν)`, then it admits `sNμD` with `(P; α', β', θ', ν')` for all `α ≤ α' < 0`,
`0 < β' ≤ β`, `θ ≤ θ'`, and `ν ≤ ν'`. -/
theorem AdmitsSNMuDWith.mono_params {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {α β θ ν α' β' θ' ν' : ℝ}
    (h : AdmitsSNMuDWith μ A P α β θ ν)
    (hα : α ≤ α') (hα' : α' < 0) (hβ' : 0 < β') (hβ : β' ≤ β)
    (hθ : θ ≤ θ') (hν : ν ≤ ν') :
    AdmitsSNMuDWith μ A P α' β' θ' ν' := by
  rw [admitsSNMuDWith_iff] at h ⊢
  rcases h with ⟨_, _, hθ0, hν0, K, hB⟩
  exact ⟨hα', hβ', le_trans hθ0 hθ, le_trans hν0 hν, K, hB.mono_params hα hβ hθ hν⟩

/-- Perturbation stability of `NμD` parameters (`Newintroresumida.tex:940`): if `A` admits `NμD`
with `(P; α, β, θ, ν)`, then it admits `NμD` with `(P; α', β', θ', ν')` whenever `α ≤ α'`,
`β' ≤ β`, `θ ≤ θ' < -α'`, and `ν ≤ ν' < β'`. -/
theorem AdmitsNMuDWith.mono_params {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {α β θ ν α' β' θ' ν' : ℝ}
    (h : AdmitsNMuDWith μ A P α β θ ν)
    (hα : α ≤ α') (hβ : β' ≤ β) (hθ : θ ≤ θ') (hαθ' : θ' < -α')
    (hν : ν ≤ ν') (hβν' : ν' < β') :
    AdmitsNMuDWith μ A P α' β' θ' ν' := by
  rw [admitsNMuDWith_iff] at h ⊢
  rcases h with ⟨_, _, hθ0, hν0, _, _, K, hB⟩
  have hθ'0 : 0 ≤ θ' := le_trans hθ0 hθ
  have hν'0 : 0 ≤ ν' := le_trans hν0 hν
  exact ⟨by linarith, by linarith, hθ'0, hν'0, by linarith, by linarith, K,
    hB.mono_params hα hβ hθ hν⟩

/-! ### Regions of stable and unstable dichotomy constants (`Definition 4.1`, `Prop. 4.3`) -/

/-- Region of stable `NμD` constants `St_P = {(α, θ) ∈ ℝ² : ∃ β ν, AdmitsNMuDWith μ A P α β θ ν}`
(`Definition 4.1`, `Newintroresumida.tex:947`). -/
def stableRegion {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ β ν : ℝ, AdmitsNMuDWith μ A P p.1 β p.2 ν}

/-- Region of unstable `NμD` constants `Un_P = {(β, ν) ∈ ℝ² : ∃ α θ, AdmitsNMuDWith μ A P α β θ ν}`
(`Definition 4.1`, `Newintroresumida.tex:950`). -/
def unstableRegion {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ α θ : ℝ, AdmitsNMuDWith μ A P α p.1 θ p.2}

/-- Slow-dichotomy region of stable constants (`Remark 4.4`, `Newintroresumida.tex:954, 992`). -/
def sNmuStableRegion {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ β ν : ℝ, AdmitsSNMuDWith μ A P p.1 β p.2 ν}

/-- Slow-dichotomy region of unstable constants (`Remark 4.4`, `Newintroresumida.tex:954, 992`). -/
def sNmuUnstableRegion {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ α θ : ℝ, AdmitsSNMuDWith μ A P α p.1 θ p.2}

@[grind =]
lemma mem_stableRegion_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {p : ℝ × ℝ} :
    p ∈ stableRegion μ A P ↔ ∃ β ν : ℝ, AdmitsNMuDWith μ A P p.1 β p.2 ν := by rfl

@[grind =]
lemma mem_unstableRegion_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {p : ℝ × ℝ} :
    p ∈ unstableRegion μ A P ↔ ∃ α θ : ℝ, AdmitsNMuDWith μ A P α p.1 θ p.2 := by rfl

@[grind =]
lemma mem_sNmuStableRegion_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {p : ℝ × ℝ} :
    p ∈ sNmuStableRegion μ A P ↔ ∃ β ν : ℝ, AdmitsSNMuDWith μ A P p.1 β p.2 ν := by rfl

@[grind =]
lemma mem_sNmuUnstableRegion_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {p : ℝ × ℝ} :
    p ∈ sNmuUnstableRegion μ A P ↔ ∃ α θ : ℝ, AdmitsSNMuDWith μ A P α p.1 θ p.2 := by rfl

/-- General lower bound `-(a + ε) ≤ α` on any forward dichotomy exponent `α` when `P ≠ 0` and `A`
satisfies `HasBoundedGrowthWith μ ε K_hat a A` (`Prop. 4.3(i)` and `Remark 4.4`). -/
theorem alpha_ge_of_dichotomyBounds_of_boundedGrowth {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε K_hat a K α β θ ν : ℝ}
    (hG : HasBoundedGrowthWith μ ε K_hat a A)
    (hB : HasDichotomyBounds μ A P K α β θ ν)
    (hP_ne : P ≠ fun _ ↦ 0) :
    -(a + ε) ≤ α := by
  rcases hasBoundedGrowthWith_iff.mp hG with ⟨hA, _, hK_hat, _, hbound⟩
  rcases hasDichotomyBounds_iff.mp hB with ⟨_, hK, hfwd, _⟩
  have hex_n : ∃ n : ℤ, P n ≠ 0 := by
    by_contra! hall
    exact hP_ne (funext hall)
  rcases hex_n with ⟨n, hPn_ne⟩
  have hPn_pos : 0 < ‖P n‖ := norm_pos_iff.mpr hPn_ne
  by_contra! hlt
  have hc_pos : 0 < -(a + α + ε) := by linarith
  have hPn_zero : ‖P n‖ = 0 := by
    refine μ.eq_zero_of_le_mul_rpow_neg_atTop
      (C := K_hat * K * (μ n) ^ (-a - α + intSign n * θ))
      (norm_nonneg _) hc_pos (max 1 (n + 1)) fun k hk ↦ ?_
    have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 (n + 1)) hk)
    have hnk_lt : n < k := by omega
    have hnk : n ≤ k := hnk_lt.le
    have hid : P n = evolOp A n k * (fwdEvol A k n * P n) := by
      rw [← mul_assoc, ← evolOp_of_le A hnk, evolOp_comp hA, evolOp_self, one_mul]
    have h1 : ‖P n‖ ≤ ‖evolOp A n k‖ * ‖fwdEvol A k n * P n‖ :=
      calc ‖P n‖ = ‖evolOp A n k * (fwdEvol A k n * P n)‖ := congrArg norm hid
        _ ≤ ‖evolOp A n k‖ * ‖fwdEvol A k n * P n‖ := norm_mul_le _ _
    have hg := hbound n k
    rw [intSign_of_neg (sub_neg.mpr hnk_lt), neg_one_mul, intSign_of_pos hk_pos, one_mul] at hg
    have hf := hfwd k n hnk
    have hexp_eq :
        (K_hat * (μ n / μ k) ^ (-a) * (μ k) ^ ε) *
          (K * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ)) =
          (K_hat * K * (μ n) ^ (-a - α + intSign n * θ)) * (μ k) ^ (-(-(a + α + ε))) := by
      rw [Real.div_rpow (μ.nonneg n) (μ.nonneg k), Real.div_rpow (μ.nonneg k) (μ.nonneg n),
        div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg (μ.nonneg k),
        ← Real.rpow_neg (μ.nonneg n)]
      have hμn : (μ n) ^ (-a) * ((μ n) ^ (-α) * (μ n) ^ (intSign n * θ)) =
          (μ n) ^ (-a - α + intSign n * θ) := by
        rw [← Real.rpow_add (μ.pos n), ← Real.rpow_add (μ.pos n)]
        congr 1
        ring
      have hμk : (μ k) ^ (- -a) * ((μ k) ^ ε * (μ k) ^ α) = (μ k) ^ (-(-(a + α + ε))) := by
        rw [← Real.rpow_add (μ.pos k), ← Real.rpow_add (μ.pos k)]
        congr 1
        ring
      calc (K_hat * ((μ n) ^ (-a) * (μ k) ^ (- -a)) * (μ k) ^ ε) *
            (K * ((μ k) ^ α * (μ n) ^ (-α)) * (μ n) ^ (intSign n * θ))
          = K_hat * K * ((μ n) ^ (-a) * ((μ n) ^ (-α) * (μ n) ^ (intSign n * θ))) *
              ((μ k) ^ (- -a) * ((μ k) ^ ε * (μ k) ^ α)) := by ring
        _ = (K_hat * K * (μ n) ^ (-a - α + intSign n * θ)) * (μ k) ^ (-(-(a + α + ε))) := by
              rw [hμn, hμk]
    calc ‖P n‖ ≤ ‖evolOp A n k‖ * ‖fwdEvol A k n * P n‖ := h1
      _ ≤ (K_hat * (μ n / μ k) ^ (-a) * (μ k) ^ ε) *
            (K * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ)) :=
          mul_le_mul hg hf (norm_nonneg _)
            (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (μ.div_nonneg n k) _))
              (Real.rpow_nonneg (μ.nonneg k) _))
      _ = (K_hat * K * (μ n) ^ (-a - α + intSign n * θ)) * (μ k) ^ (-(-(a + α + ε))) := hexp_eq
  linarith

/-- General upper bound `β ≤ a + ε` on any backward dichotomy exponent `β` when `P ≠ 1` and `A`
satisfies `HasBoundedGrowthWith μ ε K_hat a A` (`\label{719}`, `Prop. 4.3(ii)`, and `Remark 4.4`).
-/
theorem beta_le_of_dichotomyBounds_of_boundedGrowth {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε K_hat a K α β θ ν : ℝ}
    (hG : HasBoundedGrowthWith μ ε K_hat a A)
    (hB : HasDichotomyBounds μ A P K α β θ ν)
    (hP_ne : P ≠ fun _ ↦ 1) :
    β ≤ a + ε := by
  rcases hasBoundedGrowthWith_iff.mp hG with ⟨_, _, hK_hat, _, hbound⟩
  rcases hasDichotomyBounds_iff.mp hB with ⟨hP, hK, _, hbwd⟩
  have hex_n : ∃ n : ℤ, P n ≠ 1 := by
    by_contra! hall
    exact hP_ne (funext hall)
  rcases hex_n with ⟨n, hPn_ne1⟩
  have hsub_pos : 0 < ‖1 - P n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hPn_ne1.symm)
  by_contra! hgt
  have hc_pos : 0 < β - a - ε := by linarith
  have hsub_zero : ‖1 - P n‖ = 0 := by
    refine μ.eq_zero_of_le_mul_rpow_pos_atBot
      (C := K_hat * K * (μ n) ^ (a - β + intSign n * ν))
      (norm_nonneg _) hc_pos (min (-1) (n - 1)) fun k hk ↦ ?_
    have hk_neg : k < 0 := by omega
    have hkn_lt : k < n := by omega
    have hkn : k ≤ n := hkn_lt.le
    have hid : 1 - P n = evolOp A n k * bwdComplEvol A P k n := by
      rw [evolOp_of_le A hkn, hP.fwdEvol_mul_bwdComplEvol hkn]
    have h1 : ‖1 - P n‖ ≤ ‖evolOp A n k‖ * ‖bwdComplEvol A P k n‖ := by
      rw [hid]
      exact norm_mul_le _ _
    have hg := hbound n k
    rw [intSign_of_pos (sub_pos.mpr hkn_lt), one_mul, intSign_of_neg hk_neg, neg_one_mul] at hg
    have hb := hbwd k n hkn
    have hexp_eq :
        (K_hat * (μ n / μ k) ^ a * (μ k) ^ (-ε)) *
          (K * (μ k / μ n) ^ β * (μ n) ^ (intSign n * ν)) =
          (K_hat * K * (μ n) ^ (a - β + intSign n * ν)) * (μ k) ^ (β - a - ε) := by
      rw [Real.div_rpow (μ.nonneg n) (μ.nonneg k), Real.div_rpow (μ.nonneg k) (μ.nonneg n),
        div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg (μ.nonneg k),
        ← Real.rpow_neg (μ.nonneg n)]
      have hμn : (μ n) ^ a * ((μ n) ^ (-β) * (μ n) ^ (intSign n * ν)) =
          (μ n) ^ (a - β + intSign n * ν) := by
        rw [← Real.rpow_add (μ.pos n), ← Real.rpow_add (μ.pos n)]
        congr 1
        ring
      have hμk : (μ k) ^ (-a) * ((μ k) ^ (-ε) * (μ k) ^ β) = (μ k) ^ (β - a - ε) := by
        rw [← Real.rpow_add (μ.pos k), ← Real.rpow_add (μ.pos k)]
        congr 1
        ring
      calc (K_hat * ((μ n) ^ a * (μ k) ^ (-a)) * (μ k) ^ (-ε)) *
            (K * ((μ k) ^ β * (μ n) ^ (-β)) * (μ n) ^ (intSign n * ν))
          = K_hat * K * ((μ n) ^ a * ((μ n) ^ (-β) * (μ n) ^ (intSign n * ν))) *
              ((μ k) ^ (-a) * ((μ k) ^ (-ε) * (μ k) ^ β)) := by ring
        _ = (K_hat * K * (μ n) ^ (a - β + intSign n * ν)) * (μ k) ^ (β - a - ε) := by
              rw [hμn, hμk]
    calc ‖1 - P n‖ ≤ ‖evolOp A n k‖ * ‖bwdComplEvol A P k n‖ := h1
      _ ≤ (K_hat * (μ n / μ k) ^ a * (μ k) ^ (-ε)) *
            (K * (μ k / μ n) ^ β * (μ n) ^ (intSign n * ν)) :=
          mul_le_mul hg hb (norm_nonneg _)
            (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (μ.div_nonneg n k) _))
              (Real.rpow_nonneg (μ.nonneg k) _))
      _ = (K_hat * K * (μ n) ^ (a - β + intSign n * ν)) * (μ k) ^ (β - a - ε) := hexp_eq
  linarith

/-- **Proposition 4.3(i)**: under `HasBoundedGrowthWith μ ε K_hat a A`
and `P ≠ 0`, `St_P ⊆ { (α, θ) : α < 0 ∧ 0 ≤ θ ∧ -(a + ε) ≤ α ∧ α < θ ∧ θ < a + ε }`, and `St_P` is
bounded. -/
theorem stableRegion_subset_of_boundedGrowth {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε K_hat a : ℝ}
    (hG : HasBoundedGrowthWith μ ε K_hat a A) (hP_ne : P ≠ fun _ ↦ 0) :
    stableRegion μ A P ⊆
        {p : ℝ × ℝ | p.1 < 0 ∧ 0 ≤ p.2 ∧ -(a + ε) ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < a + ε} ∧
      Bornology.IsBounded (stableRegion μ A P) := by
  have hsub : stableRegion μ A P ⊆
      {p : ℝ × ℝ | p.1 < 0 ∧ 0 ≤ p.2 ∧ -(a + ε) ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < a + ε} := by
    rintro ⟨α, θ⟩ ⟨β, ν, hD⟩
    rcases admitsNMuDWith_iff.mp hD with ⟨hα, _, hθ, _, hαθ, _, K, hB⟩
    have hge := alpha_ge_of_dichotomyBounds_of_boundedGrowth hG hB hP_ne
    exact ⟨hα, hθ, hge, lt_of_lt_of_le hα hθ, by linarith⟩
  refine ⟨hsub, ?_⟩
  have hbox : stableRegion μ A P ⊆ Set.Icc (-(a + ε)) 0 ×ˢ Set.Icc 0 (a + ε) := fun p hp ↦ by
    rcases hsub hp with ⟨h1, h2, h3, _, h5⟩
    exact ⟨⟨h3, h1.le⟩, ⟨h2, h5.le⟩⟩
  exact ((Metric.isBounded_Icc (-(a + ε)) 0).prod (Metric.isBounded_Icc 0 (a + ε))).subset hbox

/-- **Proposition 4.3(ii)**: under `HasBoundedGrowthWith μ ε K_hat a A`
and `P ≠ 1`, `Un_P ⊆ { (β, ν) : 0 < β ∧ 0 ≤ ν ∧ 0 ≤ ν ∧ ν < β ∧ β ≤ a + ε }`, and `Un_P` is
bounded. -/
theorem unstableRegion_subset_of_boundedGrowth {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε K_hat a : ℝ}
    (hG : HasBoundedGrowthWith μ ε K_hat a A) (hP_ne : P ≠ fun _ ↦ 1) :
    unstableRegion μ A P ⊆
        {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ a + ε} ∧
      Bornology.IsBounded (unstableRegion μ A P) := by
  have hsub : unstableRegion μ A P ⊆
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ a + ε} := by
    rintro ⟨β, ν⟩ ⟨α, θ, hD⟩
    rcases admitsNMuDWith_iff.mp hD with ⟨_, hβ, _, hν, _, hβν, K, hB⟩
    have hle := beta_le_of_dichotomyBounds_of_boundedGrowth hG hB hP_ne
    exact ⟨hβ, hν, by linarith, hle⟩
  refine ⟨hsub, ?_⟩
  have hbox : unstableRegion μ A P ⊆ Set.Icc 0 (a + ε) ×ˢ Set.Icc 0 (a + ε) := fun p hp ↦ by
    rcases hsub hp with ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1.le, h4⟩, ⟨h2, le_trans h3.le h4⟩⟩
  exact ((Metric.isBounded_Icc 0 (a + ε)).prod (Metric.isBounded_Icc 0 (a + ε))).subset hbox

/-- **Remark 4.4 (`Newintroresumida.tex:990–994`)**: for `sNμD` under `(Nμ, ε)`-bounded growth,
`α ∈ [-(a + ε), 0)` ($P \ne 0$) and `β ∈ (0, a + ε]` ($P \ne 1$), whereas `θ` and `ν` can be
arbitrarily large on `ℝ≥0`. -/
theorem sNmuRegions_bounds_and_unbounded {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε K_hat a : ℝ}
    (hG : HasBoundedGrowthWith μ ε K_hat a A) :
    (P ≠ (fun _ ↦ 0) →
      sNmuStableRegion μ A P ⊆ {p : ℝ × ℝ | -(a + ε) ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2}) ∧
    (P ≠ (fun _ ↦ 1) →
      sNmuUnstableRegion μ A P ⊆ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ a + ε ∧ 0 ≤ p.2}) ∧
    (∀ p ∈ sNmuStableRegion μ A P, ∀ θ' : ℝ, p.2 ≤ θ' → (p.1, θ') ∈ sNmuStableRegion μ A P) ∧
    (∀ p ∈ sNmuUnstableRegion μ A P, ∀ ν' : ℝ, p.2 ≤ ν' →
      (p.1, ν') ∈ sNmuUnstableRegion μ A P) := by
  refine ⟨fun hP0 ⟨α, θ⟩ ⟨β, ν, hD⟩ ↦ ?_, fun hP1 ⟨β, ν⟩ ⟨α, θ, hD⟩ ↦ ?_,
    fun ⟨α, θ⟩ ⟨β, ν, hD⟩ θ' hθ' ↦ ?_, fun ⟨β, ν⟩ ⟨α, θ, hD⟩ ν' hν' ↦ ?_⟩
  · rcases admitsSNMuDWith_iff.mp hD with ⟨hα, _, hθ, _, K, hB⟩
    exact ⟨alpha_ge_of_dichotomyBounds_of_boundedGrowth hG hB hP0, hα, hθ⟩
  · rcases admitsSNMuDWith_iff.mp hD with ⟨_, hβ, _, hν, K, hB⟩
    exact ⟨hβ, beta_le_of_dichotomyBounds_of_boundedGrowth hG hB hP1, hν⟩
  · rcases admitsSNMuDWith_iff.mp hD with ⟨hα, hβ, _, _, _, _⟩
    exact ⟨β, ν, hD.mono_params le_rfl hα hβ le_rfl hθ' le_rfl⟩
  · rcases admitsSNMuDWith_iff.mp hD with ⟨hα, hβ, _, _, _, _⟩
    exact ⟨α, θ, hD.mono_params le_rfl hα hβ le_rfl le_rfl hν'⟩

/-! ### Optimal stable and unstable ratios (`Def. 4.5`, `Lemma 4.6`, `Def. 4.8`) -/

/-- Optimal stable ratio `st_P = inf { α + θ : (α, θ) ∈ St_P }` (`Definition 4.5(i)`,
`Newintroresumida.tex:1005`). -/
noncomputable def optimalStableRatio {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf ((fun p : ℝ × ℝ ↦ p.1 + p.2) '' stableRegion μ A P)

/-- Optimal unstable ratio `un_P = sup { β - ν : (β, ν) ∈ Un_P }` (`Definition 4.5(ii)`,
`Newintroresumida.tex:1009`). -/
noncomputable def optimalUnstableRatio {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ p.1 - p.2) '' unstableRegion μ A P)

/-- Weighted optimal stable ratio map `γ ↦ st_P^γ` (`Definition 4.8`,
`Newintroresumida.tex:1063`). -/
noncomputable def weightedOptimalStableRatio {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) (γ : ℝ) : ℝ :=
  optimalStableRatio μ (weightedSystem μ γ A) P

/-- Weighted optimal unstable ratio map `γ ↦ un_P^γ` (`Definition 4.8`,
`Newintroresumida.tex:1067`). -/
noncomputable def weightedOptimalUnstableRatio {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) (γ : ℝ) : ℝ :=
  optimalUnstableRatio μ (weightedSystem μ γ A) P

@[grind =]
lemma optimalStableRatio_eq {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    optimalStableRatio μ A P =
      sInf ((fun p : ℝ × ℝ ↦ p.1 + p.2) '' stableRegion μ A P) := by rfl

@[grind =]
lemma optimalUnstableRatio_eq {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    optimalUnstableRatio μ A P =
      sSup ((fun p : ℝ × ℝ ↦ p.1 - p.2) '' unstableRegion μ A P) := by rfl

@[grind =]
lemma weightedOptimalStableRatio_eq {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) (γ : ℝ) :
    weightedOptimalStableRatio μ A P γ =
      optimalStableRatio μ (weightedSystem μ γ A) P := by rfl

@[grind =]
lemma weightedOptimalUnstableRatio_eq {d : ℕ} (μ : DiscreteGrowthRate)
    (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) (γ : ℝ) :
    weightedOptimalUnstableRatio μ A P γ =
      optimalUnstableRatio μ (weightedSystem μ γ A) P := by rfl

/-- **Lemma 4.6 (`Newintroresumida.tex:1016–1028`)**: if `A` has `(Nμ, ε)`-bounded growth with
constants `K_hat` and `a`, then `weightedSystem μ γ A` has `(Nμ, ε)`-bounded growth with constants
`K_hat` and `a + |γ|`. -/
theorem hasBoundedGrowthWith_weightedSystem {d : ℕ} {μ : DiscreteGrowthRate}
    {ε K_hat a : ℝ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hG : HasBoundedGrowthWith μ ε K_hat a A) (γ : ℝ) :
    HasBoundedGrowthWith μ ε K_hat (a + |γ|) (weightedSystem μ γ A) := by
  rcases hasBoundedGrowthWith_iff.mp hG with ⟨hA, hε, hK, ha, hbound⟩
  rw [hasBoundedGrowthWith_iff]
  refine ⟨fun i ↦ isUnit_weightedSystem_iff.mpr (hA i), hε, hK, add_nonneg ha (abs_nonneg γ),
    fun k n ↦ ?_⟩
  rw [evolOp_weightedSystem μ γ hA k n, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (μ.div_pos k n) _)]
  have h1 := mul_le_mul_of_nonneg_left (hbound k n) (Real.rpow_nonneg (μ.div_nonneg k n) (-γ))
  have hrpow : (μ k / μ n) ^ (-γ) * (μ k / μ n) ^ (intSign (k - n) * a) ≤
      (μ k / μ n) ^ (intSign (k - n) * (a + |γ|)) := by
    rw [← Real.rpow_add (μ.div_pos k n)]
    rcases lt_trichotomy (k - n) 0 with hlt | heq | hgt
    · have hkn : k ≤ n := (sub_neg.mp hlt).le
      rw [intSign_of_neg hlt]
      exact Real.rpow_le_rpow_of_exponent_ge (μ.div_pos k n) (μ.div_le_one_of_ge hkn)
        (by linarith [le_abs_self γ])
    · rw [heq, sub_eq_zero.mp heq, μ.div_self_eq_one, Real.one_rpow, Real.one_rpow]
    · have hnk : n ≤ k := (sub_pos.mp hgt).le
      rw [intSign_of_pos hgt]
      exact Real.rpow_le_rpow_of_exponent_le (μ.one_le_div_of_le hnk)
        (by linarith [neg_le_abs γ])
  calc (μ k / μ n) ^ (-γ) * ‖evolOp A k n‖
      ≤ (μ k / μ n) ^ (-γ) *
          (K_hat * (μ k / μ n) ^ (intSign (k - n) * a) * (μ n) ^ (intSign n * ε)) := h1
    _ = K_hat * ((μ k / μ n) ^ (-γ) * (μ k / μ n) ^ (intSign (k - n) * a)) *
          (μ n) ^ (intSign n * ε) := by ring
    _ ≤ K_hat * (μ k / μ n) ^ (intSign (k - n) * (a + |γ|)) * (μ n) ^ (intSign n * ε) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by linarith))
          (Real.rpow_nonneg (μ.nonneg n) _)

/-- **Remark 4.7 (`Newintroresumida.tex:1043–1054`)**: uniform boundedness of weighted stable and
unstable regions across any bounded interval `(b, c)` with `τ = max |b| |c|`. -/
theorem weighted_regions_uniform_subset_on_Ioo {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε K_hat a b c γ : ℝ}
    (hG : HasBoundedGrowthWith μ ε K_hat a A) (hγ : γ ∈ Set.Ioo b c) :
    let τ := max |b| |c|
    (P ≠ (fun _ ↦ 0) →
      stableRegion μ (weightedSystem μ γ A) P ⊆
        {p : ℝ × ℝ | p.1 < 0 ∧ 0 ≤ p.2 ∧ -(a + ε + τ) ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < a + τ + ε}) ∧
    (P ≠ (fun _ ↦ 1) →
      unstableRegion μ (weightedSystem μ γ A) P ⊆
        {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ a + τ + ε}) := by
  intro τ
  have habs_le : |γ| ≤ τ := by
    rcases hγ with ⟨hlo, hhi⟩
    rw [abs_le]
    have hb_le : -τ ≤ b := by linarith [neg_le_abs b, le_max_left |b| |c|]
    have hc_le : c ≤ τ := le_trans (le_abs_self c) (le_max_right |b| |c|)
    exact ⟨by linarith, by linarith⟩
  have hGγ := hasBoundedGrowthWith_weightedSystem hG γ
  refine ⟨fun hP0 p hp ↦ ?_, fun hP1 p hp ↦ ?_⟩
  · rcases (stableRegion_subset_of_boundedGrowth hGγ hP0).1 hp with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, by linarith, h4, by linarith⟩
  · rcases (unstableRegion_subset_of_boundedGrowth hGγ hP1).1 hp with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by linarith⟩

private lemma bddBelow_and_nonempty_stableRatios {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε K_hat a : ℝ}
    (hG : HasBoundedGrowthWith μ ε K_hat a A) (hP_ne : P ≠ fun _ ↦ 0)
    (hD : AdmitsNMuDProj μ A P) :
    BddBelow ((fun p : ℝ × ℝ ↦ p.1 + p.2) '' stableRegion μ A P) ∧
      ((fun p : ℝ × ℝ ↦ p.1 + p.2) '' stableRegion μ A P).Nonempty ∧
      -(a + ε) ≤ optimalStableRatio μ A P ∧
      optimalStableRatio μ A P < 0 := by
  have hbdd : BddBelow ((fun p : ℝ × ℝ ↦ p.1 + p.2) '' stableRegion μ A P) := by
    refine ⟨-(a + ε), ?_⟩
    rintro _ ⟨⟨α, θ⟩, hp, rfl⟩
    rcases (stableRegion_subset_of_boundedGrowth hG hP_ne).1 hp with ⟨_, hθ, hge, _, _⟩
    linarith
  rcases admitsNMuDProj_iff.mp hD with ⟨α₀, β₀, θ₀, ν₀, hD₀⟩
  have hmem₀ : α₀ + θ₀ ∈ (fun p : ℝ × ℝ ↦ p.1 + p.2) '' stableRegion μ A P :=
    ⟨(α₀, θ₀), ⟨β₀, ν₀, hD₀⟩, rfl⟩
  have hne : ((fun p : ℝ × ℝ ↦ p.1 + p.2) '' stableRegion μ A P).Nonempty := ⟨_, hmem₀⟩
  have hαθ₀ : α₀ + θ₀ < 0 := (admitsNMuDWith_iff.mp hD₀).2.2.2.2.1
  have hlo : -(a + ε) ≤ optimalStableRatio μ A P := by
    dsimp only [optimalStableRatio]
    refine le_csInf hne ?_
    rintro _ ⟨⟨α, θ⟩, hp, rfl⟩
    rcases (stableRegion_subset_of_boundedGrowth hG hP_ne).1 hp with ⟨_, hθ, hge, _, _⟩
    linarith
  have hlt0 : optimalStableRatio μ A P < 0 :=
    lt_of_le_of_lt (csInf_le hbdd hmem₀) hαθ₀
  exact ⟨hbdd, hne, hlo, hlt0⟩

private lemma bddAbove_and_nonempty_unstableRatios {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε K_hat a : ℝ}
    (hG : HasBoundedGrowthWith μ ε K_hat a A) (hP_ne : P ≠ fun _ ↦ 1)
    (hD : AdmitsNMuDProj μ A P) :
    BddAbove ((fun p : ℝ × ℝ ↦ p.1 - p.2) '' unstableRegion μ A P) ∧
      ((fun p : ℝ × ℝ ↦ p.1 - p.2) '' unstableRegion μ A P).Nonempty ∧
      0 < optimalUnstableRatio μ A P ∧
      optimalUnstableRatio μ A P ≤ a + ε := by
  have hbdd : BddAbove ((fun p : ℝ × ℝ ↦ p.1 - p.2) '' unstableRegion μ A P) := by
    refine ⟨a + ε, ?_⟩
    rintro _ ⟨⟨β, ν⟩, hp, rfl⟩
    rcases (unstableRegion_subset_of_boundedGrowth hG hP_ne).1 hp with ⟨_, hν, _, hle⟩
    linarith
  rcases admitsNMuDProj_iff.mp hD with ⟨α₀, β₀, θ₀, ν₀, hD₀⟩
  have hmem₀ : β₀ - ν₀ ∈ (fun p : ℝ × ℝ ↦ p.1 - p.2) '' unstableRegion μ A P :=
    ⟨(β₀, ν₀), ⟨α₀, θ₀, hD₀⟩, rfl⟩
  have hne : ((fun p : ℝ × ℝ ↦ p.1 - p.2) '' unstableRegion μ A P).Nonempty := ⟨_, hmem₀⟩
  have hβν₀ : 0 < β₀ - ν₀ := (admitsNMuDWith_iff.mp hD₀).2.2.2.2.2.1
  have hpos : 0 < optimalUnstableRatio μ A P :=
    lt_of_lt_of_le hβν₀ (le_csSup hbdd hmem₀)
  have hhi : optimalUnstableRatio μ A P ≤ a + ε := by
    dsimp only [optimalUnstableRatio]
    refine csSup_le hne ?_
    rintro _ ⟨⟨β, ν⟩, hp, rfl⟩
    rcases (unstableRegion_subset_of_boundedGrowth hG hP_ne).1 hp with ⟨_, hν, _, hle⟩
    linarith
  exact ⟨hbdd, hne, hpos, hhi⟩

/-! ### Proposition 4.9: monotonicity and continuity of optimal ratio maps -/

/-- Sandwich inequality for `weightedOptimalUnstableRatio`: for `γ ≤ ζ` admitting `NμD` (`P ≠ 1`),
`un_P^γ - (ζ - γ) ≤ un_P^ζ ≤ un_P^γ` (and `Un_P^ζ ⊆ Un_P^γ`). -/
theorem weightedOptimalUnstableRatio_bounds {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε K_hat a γ ζ : ℝ}
    (hG : HasBoundedGrowthWith μ ε K_hat a A) (hP_ne : P ≠ fun _ ↦ 1)
    (hγ : AdmitsNMuDProj μ (weightedSystem μ γ A) P)
    (hζ : AdmitsNMuDProj μ (weightedSystem μ ζ A) P) (hle : γ ≤ ζ) :
    unstableRegion μ (weightedSystem μ ζ A) P ⊆
        unstableRegion μ (weightedSystem μ γ A) P ∧
      weightedOptimalUnstableRatio μ A P γ - (ζ - γ) ≤
        weightedOptimalUnstableRatio μ A P ζ ∧
      weightedOptimalUnstableRatio μ A P ζ ≤
        weightedOptimalUnstableRatio μ A P γ := by
  have hGγ := hasBoundedGrowthWith_weightedSystem hG γ
  have hGζ := hasBoundedGrowthWith_weightedSystem hG ζ
  obtain ⟨hbdd_γ, hne_γ, hpos_γ, _⟩ := bddAbove_and_nonempty_unstableRatios hGγ hP_ne hγ
  obtain ⟨hbdd_ζ, hne_ζ, hpos_ζ, _⟩ := bddAbove_and_nonempty_unstableRatios hGζ hP_ne hζ
  have hsub : unstableRegion μ (weightedSystem μ ζ A) P ⊆
      unstableRegion μ (weightedSystem μ γ A) P := by
    rintro ⟨β, ν⟩ ⟨αζ, θζ, hDζ⟩
    rcases admitsNMuDProj_iff.mp hγ with ⟨αγ, βγ, θγ, νγ, hDγ⟩
    rcases admitsNMuDWith_iff.mp hDγ with ⟨hαγ, _, hθγ, _, hαθγ, _, K₁, hB₁⟩
    rcases admitsNMuDWith_iff.mp hDζ with ⟨_, hβ, _, hν, _, hβν, K₂, hB₂⟩
    exact ⟨αγ, θγ, admitsNMuDWith_iff.mpr ⟨hαγ, hβ, hθγ, hν, hαθγ, hβν, max K₁ K₂,
      hasDichotomyBounds_weightedSystem_interp le_rfl hle hB₁ hB₂⟩⟩
  have h_upper : weightedOptimalUnstableRatio μ A P ζ ≤
      weightedOptimalUnstableRatio μ A P γ :=
    csSup_le_csSup hbdd_γ hne_ζ (Set.image_mono hsub)
  have h_lower : weightedOptimalUnstableRatio μ A P γ - (ζ - γ) ≤
      weightedOptimalUnstableRatio μ A P ζ := by
    by_cases hgap : weightedOptimalUnstableRatio μ A P γ ≤ ζ - γ
    · dsimp only [weightedOptimalUnstableRatio] at hgap ⊢
      linarith
    · push Not at hgap
      refine le_of_forall_lt fun r hr ↦ ?_
      let r' : ℝ := max r 0 + (ζ - γ)
      have hr'_lt : r' < optimalUnstableRatio μ (weightedSystem μ γ A) P := by
        dsimp only [r']
        rcases le_total r 0 with hr0 | hr0
        · rw [max_eq_right hr0, zero_add]
          exact hgap
        · rw [max_eq_left hr0]
          dsimp only [weightedOptimalUnstableRatio] at hr
          linarith
      obtain ⟨_, ⟨⟨β, ν⟩, ⟨αγ, θγ, hDγ⟩, rfl⟩, hr'_bn⟩ :=
        (lt_csSup_iff hbdd_γ hne_γ).mp hr'_lt
      rcases admitsNMuDProj_iff.mp hζ with ⟨αζ, βζ, θζ, νζ, hDζ⟩
      rcases admitsNMuDWith_iff.mp hDγ with ⟨_, _, _, hν, _, _, K₁, hB₁⟩
      rcases admitsNMuDWith_iff.mp hDζ with ⟨hαζ, _, hθζ, _, hαθζ, _, K₂, hB₂⟩
      have hB₁_shift :=
        (hasDichotomyBounds_weightedSystem_shift μ γ ζ A P K₁ αγ β θγ ν).mp hB₁
      have hB_comb :=
        hasDichotomyBounds_weightedSystem_interp le_rfl le_rfl hB₂ hB₁_shift
      have hbn_pos : 0 < (β + (γ - ζ)) - ν := by
        dsimp only [r'] at hr'_bn
        linarith [le_max_right r 0]
      have hmem_ζ : (β + (γ - ζ)) - ν ∈
          (fun p : ℝ × ℝ ↦ p.1 - p.2) '' unstableRegion μ (weightedSystem μ ζ A) P := by
        refine ⟨(β + (γ - ζ), ν), ⟨αζ, θζ, admitsNMuDWith_iff.mpr
          ⟨hαζ, by linarith, hθζ, hν, hαθζ, hbn_pos, max K₂ K₁, hB_comb⟩⟩, rfl⟩
      have hle_sup := le_csSup hbdd_ζ hmem_ζ
      dsimp only [weightedOptimalUnstableRatio, optimalUnstableRatio]
      dsimp only [r'] at hr'_bn
      linarith [le_max_left r 0]
  exact ⟨hsub, h_lower, h_upper⟩

/-- Sandwich inequality for `weightedOptimalStableRatio`: for `γ ≤ ζ` admitting `NμD` with `P ≠ 0`,
`st_P^γ - (ζ - γ) ≤ st_P^ζ ≤ st_P^γ` (and `St_P^γ ⊆ St_P^ζ`). -/
theorem weightedOptimalStableRatio_bounds {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε K_hat a γ ζ : ℝ}
    (hG : HasBoundedGrowthWith μ ε K_hat a A) (hP_ne : P ≠ fun _ ↦ 0)
    (hγ : AdmitsNMuDProj μ (weightedSystem μ γ A) P)
    (hζ : AdmitsNMuDProj μ (weightedSystem μ ζ A) P) (hle : γ ≤ ζ) :
    stableRegion μ (weightedSystem μ γ A) P ⊆
        stableRegion μ (weightedSystem μ ζ A) P ∧
      weightedOptimalStableRatio μ A P γ - (ζ - γ) ≤
        weightedOptimalStableRatio μ A P ζ ∧
      weightedOptimalStableRatio μ A P ζ ≤
        weightedOptimalStableRatio μ A P γ := by
  have hGγ := hasBoundedGrowthWith_weightedSystem hG γ
  have hGζ := hasBoundedGrowthWith_weightedSystem hG ζ
  obtain ⟨hbdd_γ, hne_γ, _, hneg_γ⟩ := bddBelow_and_nonempty_stableRatios hGγ hP_ne hγ
  obtain ⟨hbdd_ζ, hne_ζ, _, _⟩ := bddBelow_and_nonempty_stableRatios hGζ hP_ne hζ
  have hsub : stableRegion μ (weightedSystem μ γ A) P ⊆
      stableRegion μ (weightedSystem μ ζ A) P := by
    rintro ⟨α, θ⟩ ⟨βγ, νγ, hDγ⟩
    rcases admitsNMuDProj_iff.mp hζ with ⟨αζ, βζ, θζ, νζ, hDζ⟩
    rcases admitsNMuDWith_iff.mp hDγ with ⟨hα, _, hθ, _, hαθ, _, K₁, hB₁⟩
    rcases admitsNMuDWith_iff.mp hDζ with ⟨_, hβζ, _, hνζ, _, hβνζ, K₂, hB₂⟩
    exact ⟨βζ, νζ, admitsNMuDWith_iff.mpr ⟨hα, hβζ, hθ, hνζ, hαθ, hβνζ, max K₁ K₂,
      hasDichotomyBounds_weightedSystem_interp hle le_rfl hB₁ hB₂⟩⟩
  have h_upper : weightedOptimalStableRatio μ A P ζ ≤
      weightedOptimalStableRatio μ A P γ :=
    csInf_le_csInf hbdd_ζ hne_γ (Set.image_mono hsub)
  have h_lower : weightedOptimalStableRatio μ A P γ - (ζ - γ) ≤
      weightedOptimalStableRatio μ A P ζ := by
    by_cases hgap : -(ζ - γ) ≤ weightedOptimalStableRatio μ A P ζ
    · dsimp only [weightedOptimalStableRatio] at hgap ⊢
      linarith
    · push Not at hgap
      refine le_of_forall_gt fun r hr ↦ ?_
      let r' : ℝ := min r (-(ζ - γ))
      have hr'_gt : optimalStableRatio μ (weightedSystem μ ζ A) P < r' :=
        lt_min hr hgap
      obtain ⟨_, ⟨⟨α, θ⟩, ⟨βζ, νζ, hDζ⟩, rfl⟩, hr'_at⟩ :=
        (csInf_lt_iff hbdd_ζ hne_ζ).mp hr'_gt
      rcases admitsNMuDProj_iff.mp hγ with ⟨αγ, βγ, θγ, νγ, hDγ⟩
      rcases admitsNMuDWith_iff.mp hDζ with ⟨_, _, hθ, _, _, _, K₁, hB₁⟩
      rcases admitsNMuDWith_iff.mp hDγ with ⟨_, hβγ, _, hνγ, _, hβνγ, K₂, hB₂⟩
      have hB₁_shift :=
        (hasDichotomyBounds_weightedSystem_shift μ ζ γ A P K₁ α βζ θ νζ).mp hB₁
      have hB_comb :=
        hasDichotomyBounds_weightedSystem_interp le_rfl le_rfl hB₁_shift hB₂
      have hat_neg : (α + (ζ - γ)) + θ < 0 := by
        dsimp only [r'] at hr'_at
        linarith [min_le_right r (-(ζ - γ))]
      have hmem_γ : (α + (ζ - γ)) + θ ∈
          (fun p : ℝ × ℝ ↦ p.1 + p.2) '' stableRegion μ (weightedSystem μ γ A) P := by
        refine ⟨(α + (ζ - γ), θ), ⟨βγ, νγ, admitsNMuDWith_iff.mpr
          ⟨by linarith, hβγ, hθ, hνγ, hat_neg, hβνγ, max K₁ K₂, hB_comb⟩⟩, rfl⟩
      have hle_inf := csInf_le hbdd_γ hmem_γ
      dsimp only [weightedOptimalStableRatio, optimalStableRatio]
      dsimp only [r'] at hr'_at
      linarith [min_le_left r (-(ζ - γ))]
  exact ⟨hsub, h_lower, h_upper⟩

/-- **Proposition 4.9 for `un_P`**: on any set `G ⊆ ℝ` where `weightedSystem μ γ A`
admits `NμD` with projector `P ≠ 1` (in particular, every spectral gap with `P ≠ 1`),
`weightedOptimalUnstableRatio μ A P` is decreasing (`AntitoneOn`) and continuous (`ContinuousOn`).
-/
theorem antitoneOn_and_continuousOn_weightedOptimalUnstableRatio {d : ℕ}
    {μ : DiscreteGrowthRate} {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} {G : Set ℝ}
    (hBG : HasNMuBoundedGrowth μ ε A) (hP_ne : P ≠ fun _ ↦ 1)
    (hG_proj : ∀ γ ∈ G, AdmitsNMuDProj μ (weightedSystem μ γ A) P) :
    AntitoneOn (weightedOptimalUnstableRatio μ A P) G ∧
      ContinuousOn (weightedOptimalUnstableRatio μ A P) G := by
  rcases hasNMuBoundedGrowth_iff.mp hBG with ⟨_, K_hat, a, hG⟩
  refine ⟨fun γ hγ ζ hζ hle ↦
    (weightedOptimalUnstableRatio_bounds hG hP_ne (hG_proj γ hγ) (hG_proj ζ hζ) hle).2.2, ?_⟩
  rw [Metric.continuousOn_iff]
  intro γ hγ δ hδ
  refine ⟨δ, hδ, fun ζ hζ hd ↦ ?_⟩
  rw [Real.dist_eq] at hd ⊢
  rcases le_total γ ζ with hle | hge
  · obtain ⟨_, hlo, hhi⟩ :=
      weightedOptimalUnstableRatio_bounds hG hP_ne (hG_proj γ hγ) (hG_proj ζ hζ) hle
    have habs : |weightedOptimalUnstableRatio μ A P ζ -
        weightedOptimalUnstableRatio μ A P γ| ≤ ζ - γ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hd' : ζ - γ < δ := by linarith [le_abs_self (ζ - γ)]
    linarith
  · obtain ⟨_, hlo, hhi⟩ :=
      weightedOptimalUnstableRatio_bounds hG hP_ne (hG_proj ζ hζ) (hG_proj γ hγ) hge
    have habs : |weightedOptimalUnstableRatio μ A P ζ -
        weightedOptimalUnstableRatio μ A P γ| ≤ γ - ζ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hd' : γ - ζ < δ := by linarith [neg_le_abs (ζ - γ)]
    linarith

/-- **Proposition 4.9 for `st_P`**: on any set `G ⊆ ℝ` where `weightedSystem μ γ A`
admits `NμD` with projector `P ≠ 0` (in particular, every spectral gap with `P ≠ 0`),
`weightedOptimalStableRatio μ A P` is decreasing (`AntitoneOn`) and continuous (`ContinuousOn`). -/
theorem antitoneOn_and_continuousOn_weightedOptimalStableRatio {d : ℕ}
    {μ : DiscreteGrowthRate} {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} {G : Set ℝ}
    (hBG : HasNMuBoundedGrowth μ ε A) (hP_ne : P ≠ fun _ ↦ 0)
    (hG_proj : ∀ γ ∈ G, AdmitsNMuDProj μ (weightedSystem μ γ A) P) :
    AntitoneOn (weightedOptimalStableRatio μ A P) G ∧
      ContinuousOn (weightedOptimalStableRatio μ A P) G := by
  rcases hasNMuBoundedGrowth_iff.mp hBG with ⟨_, K_hat, a, hG⟩
  refine ⟨fun γ hγ ζ hζ hle ↦
    (weightedOptimalStableRatio_bounds hG hP_ne (hG_proj γ hγ) (hG_proj ζ hζ) hle).2.2, ?_⟩
  rw [Metric.continuousOn_iff]
  intro γ hγ δ hδ
  refine ⟨δ, hδ, fun ζ hζ hd ↦ ?_⟩
  rw [Real.dist_eq] at hd ⊢
  rcases le_total γ ζ with hle | hge
  · obtain ⟨_, hlo, hhi⟩ :=
      weightedOptimalStableRatio_bounds hG hP_ne (hG_proj γ hγ) (hG_proj ζ hζ) hle
    have habs : |weightedOptimalStableRatio μ A P ζ -
        weightedOptimalStableRatio μ A P γ| ≤ ζ - γ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hd' : ζ - γ < δ := by linarith [le_abs_self (ζ - γ)]
    linarith
  · obtain ⟨_, hlo, hhi⟩ :=
      weightedOptimalStableRatio_bounds hG hP_ne (hG_proj ζ hζ) (hG_proj γ hγ) hge
    have habs : |weightedOptimalStableRatio μ A P ζ -
        weightedOptimalStableRatio μ A P γ| ≤ γ - ζ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hd' : γ - ζ < δ := by linarith [neg_le_abs (ζ - γ)]
    linarith

/-! ### Theorem 4.10 and Remark 4.11 -/

/-- Distance-to-spectrum bound `0 < un_P^γ ≤ a_end - γ` for `γ < a_end` when `a_end ∈ Σ_NμD(A)` and
`γ` admits `NμD` with `P ≠ 1`. -/
lemma weightedOptimalUnstableRatio_le_dist_spectrum {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε K_hat a γ a_end : ℝ}
    (hG : HasBoundedGrowthWith μ ε K_hat a A) (hP_ne : P ≠ fun _ ↦ 1)
    (hγ : AdmitsNMuDProj μ (weightedSystem μ γ A) P)
    (ha_spec : a_end ∈ nmuSpectrum μ A) (hlt : γ < a_end) :
    0 < weightedOptimalUnstableRatio μ A P γ ∧
      weightedOptimalUnstableRatio μ A P γ ≤ a_end - γ := by
  have hGγ := hasBoundedGrowthWith_weightedSystem hG γ
  obtain ⟨hbdd, hne, hpos, _⟩ := bddAbove_and_nonempty_unstableRatios hGγ hP_ne hγ
  refine ⟨hpos, ?_⟩
  by_contra! hgt
  obtain ⟨_, ⟨⟨β, ν⟩, ⟨αγ, θγ, hDγ⟩, rfl⟩, hbn_gt⟩ := (lt_csSup_iff hbdd hne).mp hgt
  rcases admitsNMuDWith_iff.mp hDγ with ⟨hαγ, _, hθγ, hν, hαθγ, _, K, hB⟩
  have hB_end :=
    (hasDichotomyBounds_weightedSystem_shift μ γ a_end A P K αγ β θγ ν).mp hB
  have hD_end : AdmitsNMuDWith μ (weightedSystem μ a_end A) P
      (αγ + (γ - a_end)) (β + (γ - a_end)) θγ ν :=
    admitsNMuDWith_iff.mpr ⟨by linarith, by linarith, hθγ, hν, by linarith, by linarith, K, hB_end⟩
  exact (mem_nmuSpectrum_iff.mp ha_spec) (admitsNMuD_iff.mpr
    ⟨P, admitsNMuDProj_iff.mpr ⟨_, _, _, _, hD_end⟩⟩)

/-- Distance-to-spectrum bound `-(γ - b_end) ≤ st_P^γ < 0` for `b_end < γ` when `b_end ∈ Σ_NμD(A)`
and `γ` admits `NμD` with `P ≠ 0`. -/
lemma weightedOptimalStableRatio_ge_neg_dist_spectrum {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε K_hat a γ b_end : ℝ}
    (hG : HasBoundedGrowthWith μ ε K_hat a A) (hP_ne : P ≠ fun _ ↦ 0)
    (hγ : AdmitsNMuDProj μ (weightedSystem μ γ A) P)
    (hb_spec : b_end ∈ nmuSpectrum μ A) (hlt : b_end < γ) :
    -(γ - b_end) ≤ weightedOptimalStableRatio μ A P γ ∧
      weightedOptimalStableRatio μ A P γ < 0 := by
  have hGγ := hasBoundedGrowthWith_weightedSystem hG γ
  obtain ⟨hbdd, hne, _, hneg⟩ := bddBelow_and_nonempty_stableRatios hGγ hP_ne hγ
  refine ⟨?_, hneg⟩
  by_contra! hlt_inf
  obtain ⟨_, ⟨⟨α, θ⟩, ⟨βγ, νγ, hDγ⟩, rfl⟩, hat_lt⟩ := (csInf_lt_iff hbdd hne).mp hlt_inf
  rcases admitsNMuDWith_iff.mp hDγ with ⟨_, hβγ, hθ, hνγ, _, hβνγ, K, hB⟩
  have hB_end :=
    (hasDichotomyBounds_weightedSystem_shift μ γ b_end A P K α βγ θ νγ).mp hB
  have hD_end : AdmitsNMuDWith μ (weightedSystem μ b_end A) P
      (α + (γ - b_end)) (βγ + (γ - b_end)) θ νγ :=
    admitsNMuDWith_iff.mpr ⟨by linarith, by linarith, hθ, hνγ, by linarith, by linarith, K, hB_end⟩
  exact (mem_nmuSpectrum_iff.mp hb_spec) (admitsNMuD_iff.mpr
    ⟨P, admitsNMuDProj_iff.mpr ⟨_, _, _, _, hD_end⟩⟩)

/-- **Theorem 4.10 (`\label{limits}`, left-limit part & item (i))**: at any finite right endpoint
`a_end ∈ Σ_NμD(A)` of a spectral gap `(u, a_end)` carrying projector `P ≠ 1` (covering both bounded
spectral gaps `(b_i, a_{i+1})` and `(-∞, a_1)` with `P = 0`),
`lim_{γ → a_end⁻} un_P^γ = 0`. -/
theorem tendsto_weightedOptimalUnstableRatio_left_zero {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε u a_end : ℝ}
    (hBG : HasNMuBoundedGrowth μ ε A) (hP_ne : P ≠ fun _ ↦ 1) (hu : u < a_end)
    (hG_proj : ∀ γ ∈ Set.Ioo u a_end, AdmitsNMuDProj μ (weightedSystem μ γ A) P)
    (ha_spec : a_end ∈ nmuSpectrum μ A) :
    Tendsto (weightedOptimalUnstableRatio μ A P) (𝓝[Set.Iio a_end] a_end) (𝓝 0) := by
  rcases hasNMuBoundedGrowth_iff.mp hBG with ⟨_, K_hat, a, hG⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  refine ⟨min δ (a_end - u), lt_min hδ (sub_pos.mpr hu), fun γ hγ_lt hd ↦ ?_⟩
  rw [Set.mem_Iio] at hγ_lt
  rw [Real.dist_eq] at hd ⊢
  have hγ_u : u < γ := by
    have h1 : a_end - γ < min δ (a_end - u) := by linarith [neg_le_abs (γ - a_end)]
    linarith [min_le_right δ (a_end - u)]
  obtain ⟨hpos, hle⟩ := weightedOptimalUnstableRatio_le_dist_spectrum hG hP_ne
    (hG_proj γ ⟨hγ_u, hγ_lt⟩) ha_spec hγ_lt
  rw [sub_zero, abs_of_pos hpos]
  have hlt_δ : a_end - γ < δ :=
    lt_of_lt_of_le (by linarith [neg_le_abs (γ - a_end)]) (min_le_left δ (a_end - u))
  linarith

/-- **Theorem 4.10 (`\label{limits}`, right-limit part & item (i))**: at any finite left endpoint
`b_end ∈ Σ_NμD(A)` of a spectral gap `(b_end, v)` carrying projector `P ≠ 0` (covering both bounded
spectral gaps `(b_i, a_{i+1})` and `(b_m, +∞)` with `P = 1`),
`lim_{γ → b_end⁺} st_P^γ = 0`. -/
theorem tendsto_weightedOptimalStableRatio_right_zero {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε b_end v : ℝ}
    (hBG : HasNMuBoundedGrowth μ ε A) (hP_ne : P ≠ fun _ ↦ 0) (hv : b_end < v)
    (hG_proj : ∀ γ ∈ Set.Ioo b_end v, AdmitsNMuDProj μ (weightedSystem μ γ A) P)
    (hb_spec : b_end ∈ nmuSpectrum μ A) :
    Tendsto (weightedOptimalStableRatio μ A P) (𝓝[Set.Ioi b_end] b_end) (𝓝 0) := by
  rcases hasNMuBoundedGrowth_iff.mp hBG with ⟨_, K_hat, a, hG⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  refine ⟨min δ (v - b_end), lt_min hδ (sub_pos.mpr hv), fun γ hγ_gt hd ↦ ?_⟩
  rw [Set.mem_Ioi] at hγ_gt
  rw [Real.dist_eq] at hd ⊢
  have hγ_v : γ < v := by
    have h1 : γ - b_end < min δ (v - b_end) := by linarith [le_abs_self (γ - b_end)]
    linarith [min_le_right δ (v - b_end)]
  obtain ⟨hge, hneg⟩ := weightedOptimalStableRatio_ge_neg_dist_spectrum hG hP_ne
    (hG_proj γ ⟨hγ_gt, hγ_v⟩) hb_spec hγ_gt
  rw [sub_zero, abs_of_neg hneg]
  have hlt_δ : γ - b_end < δ :=
    lt_of_lt_of_le (by linarith [le_abs_self (γ - b_end)]) (min_le_left δ (v - b_end))
  linarith

/-- **Theorem 4.10(ii)**: under `(Nμ, ε)`-bounded growth (`d ≥ 1`),
`lim_{γ → +∞} (-st_Id^γ) = +∞`. -/
theorem tendsto_neg_weightedOptimalStableRatio_one_atTop {d : ℕ} [NeZero d]
    {μ : DiscreteGrowthRate} {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ}
    (hBG : HasNMuBoundedGrowth μ ε A) :
    Tendsto (fun γ : ℝ ↦ -weightedOptimalStableRatio μ A (fun _ ↦ 1) γ) atTop atTop := by
  rcases hasNMuBoundedGrowth_iff.mp hBG with ⟨_, K_hat, a, hG⟩
  have h1_ne_0 : (fun _ : ℤ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) ≠ fun _ ↦ 0 := by
    intro heq
    have hrk := congrArg Matrix.rank (congrFun heq 0)
    simp only [Matrix.rank_one, Matrix.rank_zero, Fintype.card_fin] at hrk
    exact (NeZero.ne d) hrk
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨max M 0 + a + ε + 1, fun γ hγ ↦ ?_⟩
  have hgt : a + ε < γ := by linarith [le_max_right M 0]
  have hD₁ := admitsNMuDWith_one_of_boundedGrowth hG hgt
  have hProj : AdmitsNMuDProj μ (weightedSystem μ γ A) (fun _ ↦ 1) :=
    admitsNMuDProj_iff.mpr ⟨a - γ, 1, ε, 0, hD₁⟩
  have hGγ := hasBoundedGrowthWith_weightedSystem hG γ
  obtain ⟨hbdd, _, _, _⟩ := bddBelow_and_nonempty_stableRatios hGγ h1_ne_0 hProj
  have hmem : (a - γ) + ε ∈
      (fun p : ℝ × ℝ ↦ p.1 + p.2) '' stableRegion μ (weightedSystem μ γ A) (fun _ ↦ 1) :=
    ⟨(a - γ, ε), ⟨1, 0, hD₁⟩, rfl⟩
  have hle_inf : weightedOptimalStableRatio μ A (fun _ ↦ 1) γ ≤ (a - γ) + ε :=
    csInf_le hbdd hmem
  linarith [le_max_left M 0]

/-- **Theorem 4.10(ii)**: under `(Nμ, ε)`-bounded growth (`d ≥ 1`),
`lim_{γ → -∞} un_0^γ = +∞`. -/
theorem tendsto_weightedOptimalUnstableRatio_zero_atBot {d : ℕ} [NeZero d]
    {μ : DiscreteGrowthRate} {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ}
    (hBG : HasNMuBoundedGrowth μ ε A) :
    Tendsto (weightedOptimalUnstableRatio μ A (fun _ ↦ 0)) atBot atTop := by
  rcases hasNMuBoundedGrowth_iff.mp hBG with ⟨_, K_hat, a, hG⟩
  have h0_ne_1 : (fun _ : ℤ ↦ (0 : Matrix (Fin d) (Fin d) ℝ)) ≠ fun _ ↦ 1 := by
    intro heq
    have hrk := congrArg Matrix.rank (congrFun heq 0)
    simp only [Matrix.rank_zero, Matrix.rank_one, Fintype.card_fin] at hrk
    exact (NeZero.ne d) hrk.symm
  rw [Filter.tendsto_atBot_atTop]
  intro M
  refine ⟨-(max M 0 + a + ε + 1), fun γ hγ ↦ ?_⟩
  have hlt : γ < -(a + ε) := by linarith [le_max_right M 0]
  have hD₀ := admitsNMuDWith_zero_of_boundedGrowth hG hlt
  have hProj : AdmitsNMuDProj μ (weightedSystem μ γ A) (fun _ ↦ 0) :=
    admitsNMuDProj_iff.mpr ⟨-1, -γ - a, 0, ε, hD₀⟩
  have hGγ := hasBoundedGrowthWith_weightedSystem hG γ
  obtain ⟨hbdd, _, _, _⟩ := bddAbove_and_nonempty_unstableRatios hGγ h0_ne_1 hProj
  have hmem : (-γ - a) - ε ∈
      (fun p : ℝ × ℝ ↦ p.1 - p.2) '' unstableRegion μ (weightedSystem μ γ A) (fun _ ↦ 0) :=
    ⟨(-γ - a, ε), ⟨-1, 0, hD₀⟩, rfl⟩
  have hge_sup : (-γ - a) - ε ≤ weightedOptimalUnstableRatio μ A (fun _ ↦ 0) γ :=
    le_csSup hbdd hmem
  linarith [le_max_left M 0]

/-- **Remark 4.11 (`\label{boundarypoints}`, left-endpoint characterization)**: if `(u, a_pt)` lies
in `ρ_NμD(A)` with projector `P ≠ 1` and `lim_{γ → a_pt⁻} un_P^γ = 0`, then `a_pt` is a boundary
point of `Σ_NμD(A)` and equals a left endpoint `a_i` of any disjoint closed-interval decomposition
`Σ_NμD(A) = ⋃ i, [a_i, b_i]` (`a_i ≤ b_i < a_{i+1}`). -/
theorem eq_left_endpoint_of_tendsto_unstable_zero {d m : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε u a_pt : ℝ} {a_iv b_iv : Fin m → ℝ}
    (hBG : HasNMuBoundedGrowth μ ε A) (hP_ne : P ≠ fun _ ↦ 1) (hu : u < a_pt)
    (hG_proj : ∀ γ ∈ Set.Ioo u a_pt, AdmitsNMuDProj μ (weightedSystem μ γ A) P)
    (hlim : Tendsto (weightedOptimalUnstableRatio μ A P) (𝓝[Set.Iio a_pt] a_pt) (𝓝 0))
    (hdecomp : nmuSpectrum μ A = ⋃ i : Fin m, Set.Icc (a_iv i) (b_iv i)) :
    a_pt ∈ frontier (nmuSpectrum μ A) ∧ ∃ i : Fin m, a_pt = a_iv i := by
  rcases hasNMuBoundedGrowth_iff.mp hBG with ⟨hε_pos, K_hat, a, hG⟩
  have ha_spec : a_pt ∈ nmuSpectrum μ A := by
    by_contra ha_not
    rw [mem_nmuSpectrum_iff, not_not, admitsNMuD_iff] at ha_not
    rcases ha_not with ⟨Q, hQ⟩
    obtain ⟨δ, hδ, hnhd⟩ := exists_nhds_admitsNMuDProj_weightedSystem hQ
    let w : ℝ := (max u (a_pt - δ) + a_pt) / 2
    have hw_Ioo : w ∈ Set.Ioo u a_pt := by
      refine ⟨?_, ?_⟩
      · dsimp only [w]; linarith [le_max_left u (a_pt - δ)]
      · dsimp only [w]
        have hm : max u (a_pt - δ) < a_pt := max_lt hu (by linarith)
        linarith
    have hw_nhd : w ∈ Set.Ioo (a_pt - δ) (a_pt + δ) := by
      have hm : max u (a_pt - δ) < a_pt := max_lt hu (by linarith)
      refine ⟨?_, ?_⟩
      · dsimp only [w]; linarith [le_max_right u (a_pt - δ)]
      · dsimp only [w]; linarith
    have hPw : AdmitsNMuDProj μ (weightedSystem μ w A) P := hG_proj w hw_Ioo
    have hQw : AdmitsNMuDProj μ (weightedSystem μ w A) Q := hnhd w hw_nhd
    have hUPP_w := (splitting_and_usp_upp_of_nmuD hPw).2.2.2.2.2
    have hPQ : P = Q := hasUPP_iff.mp hUPP_w P Q hPw.to_admitsSNMuDProj hQw.to_admitsSNMuDProj
    subst hPQ
    have hcont := (antitoneOn_and_continuousOn_weightedOptimalUnstableRatio
      (hasNMuBoundedGrowth_iff.mpr ⟨hε_pos, K_hat, a, hG⟩) hP_ne
      (G := Set.Ioo (a_pt - δ) (a_pt + δ)) hnhd).2
    have hmem_nhds : Set.Ioo (a_pt - δ) (a_pt + δ) ∈ 𝓝 a_pt :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have hcont_at : ContinuousAt (weightedOptimalUnstableRatio μ A P) a_pt :=
      hcont.continuousAt hmem_nhds
    have hlim2 : Tendsto (weightedOptimalUnstableRatio μ A P) (𝓝[Set.Iio a_pt] a_pt)
        (𝓝 (weightedOptimalUnstableRatio μ A P a_pt)) :=
      hcont_at.tendsto.mono_left nhdsWithin_le_nhds
    have hne_bot : (𝓝[Set.Iio a_pt] a_pt).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Iio]
      exact le_rfl)
    have heq0 : weightedOptimalUnstableRatio μ A P a_pt = 0 :=
      tendsto_nhds_unique hlim2 hlim
    have hpos_a := (bddAbove_and_nonempty_unstableRatios
      (hasBoundedGrowthWith_weightedSystem hG a_pt) hP_ne hQ).2.2.1
    dsimp only [weightedOptimalUnstableRatio] at heq0
    linarith
  have ha_fr : a_pt ∈ frontier (nmuSpectrum μ A) := by
    rw [frontier, Set.mem_sdiff, (isClosed_spectra μ A).2.1.closure_eq]
    refine ⟨ha_spec, fun hint ↦ ?_⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    let z : ℝ := max (u + a_pt) (2 * a_pt - r) / 2
    have hz_Ioo : z ∈ Set.Ioo u a_pt := by
      have hm : max (u + a_pt) (2 * a_pt - r) < 2 * a_pt := max_lt (by linarith) (by linarith)
      exact ⟨by dsimp only [z]; linarith [le_max_left (u + a_pt) (2 * a_pt - r)],
        by dsimp only [z]; linarith⟩
    have hz_ball : z ∈ Metric.ball a_pt r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hz_Ioo.2])]
      dsimp only [z]
      linarith [le_max_right (u + a_pt) (2 * a_pt - r)]
    exact (mem_nmuSpectrum_iff.mp (hr_sub hz_ball))
      (admitsNMuD_iff.mpr ⟨P, hG_proj z hz_Ioo⟩)
  refine ⟨ha_fr, ?_⟩
  have ha_mem : a_pt ∈ ⋃ i : Fin m, Set.Icc (a_iv i) (b_iv i) := hdecomp ▸ ha_spec
  rw [Set.mem_iUnion] at ha_mem
  rcases ha_mem with ⟨i, hai, hbi⟩
  refine ⟨i, le_antisymm ?_ hai⟩
  by_contra! hgt
  let z : ℝ := (max u (a_iv i) + a_pt) / 2
  have hz_Ioo : z ∈ Set.Ioo u a_pt :=
    ⟨by dsimp only [z]; linarith [le_max_left u (a_iv i)],
     by dsimp only [z]; linarith [max_lt hu hgt]⟩
  have hz_spec : z ∈ nmuSpectrum μ A := by
    rw [hdecomp, Set.mem_iUnion]
    exact ⟨i, by dsimp only [z]; linarith [le_max_right u (a_iv i)],
      le_trans hz_Ioo.2.le hbi⟩
  exact (mem_nmuSpectrum_iff.mp hz_spec) (admitsNMuD_iff.mpr ⟨P, hG_proj z hz_Ioo⟩)

/-- **Remark 4.11 (`\label{boundarypoints}`, right-endpoint characterization)**: if `(b_pt, v)` lies
in `ρ_NμD(A)` with projector `P ≠ 0` and `lim_{γ → b_pt⁺} st_P^γ = 0`, then `b_pt` is a boundary
point of `Σ_NμD(A)` and equals a right endpoint `b_i` of any closed-interval decomposition
`Σ_NμD(A) = ⋃ i, [a_i, b_i]`. -/
theorem eq_right_endpoint_of_tendsto_stable_zero {d m : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε b_pt v : ℝ} {a_iv b_iv : Fin m → ℝ}
    (hBG : HasNMuBoundedGrowth μ ε A) (hP_ne : P ≠ fun _ ↦ 0) (hv : b_pt < v)
    (hG_proj : ∀ γ ∈ Set.Ioo b_pt v, AdmitsNMuDProj μ (weightedSystem μ γ A) P)
    (hlim : Tendsto (weightedOptimalStableRatio μ A P) (𝓝[Set.Ioi b_pt] b_pt) (𝓝 0))
    (hdecomp : nmuSpectrum μ A = ⋃ i : Fin m, Set.Icc (a_iv i) (b_iv i)) :
    b_pt ∈ frontier (nmuSpectrum μ A) ∧ ∃ i : Fin m, b_pt = b_iv i := by
  rcases hasNMuBoundedGrowth_iff.mp hBG with ⟨hε_pos, K_hat, a, hG⟩
  have hb_spec : b_pt ∈ nmuSpectrum μ A := by
    by_contra hb_not
    rw [mem_nmuSpectrum_iff, not_not, admitsNMuD_iff] at hb_not
    rcases hb_not with ⟨Q, hQ⟩
    obtain ⟨δ, hδ, hnhd⟩ := exists_nhds_admitsNMuDProj_weightedSystem hQ
    let w : ℝ := (b_pt + min v (b_pt + δ)) / 2
    have hw_Ioo : w ∈ Set.Ioo b_pt v :=
      ⟨by dsimp only [w]; linarith [lt_min hv (by linarith : b_pt < b_pt + δ)],
       by dsimp only [w]; linarith [min_le_left v (b_pt + δ)]⟩
    have hw_nhd : w ∈ Set.Ioo (b_pt - δ) (b_pt + δ) :=
      ⟨by dsimp only [w]; linarith [lt_min hv (by linarith : b_pt < b_pt + δ)],
       by dsimp only [w]; linarith [min_le_right v (b_pt + δ)]⟩
    have hPw : AdmitsNMuDProj μ (weightedSystem μ w A) P := hG_proj w hw_Ioo
    have hQw : AdmitsNMuDProj μ (weightedSystem μ w A) Q := hnhd w hw_nhd
    have hUPP_w := (splitting_and_usp_upp_of_nmuD hPw).2.2.2.2.2
    have hPQ : P = Q := hasUPP_iff.mp hUPP_w P Q hPw.to_admitsSNMuDProj hQw.to_admitsSNMuDProj
    subst hPQ
    have hcont := (antitoneOn_and_continuousOn_weightedOptimalStableRatio
      (hasNMuBoundedGrowth_iff.mpr ⟨hε_pos, K_hat, a, hG⟩) hP_ne
      (G := Set.Ioo (b_pt - δ) (b_pt + δ)) hnhd).2
    have hcont_at : ContinuousAt (weightedOptimalStableRatio μ A P) b_pt :=
      hcont.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
    have hlim2 : Tendsto (weightedOptimalStableRatio μ A P) (𝓝[Set.Ioi b_pt] b_pt)
        (𝓝 (weightedOptimalStableRatio μ A P b_pt)) :=
      hcont_at.tendsto.mono_left nhdsWithin_le_nhds
    have hne_bot : (𝓝[Set.Ioi b_pt] b_pt).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioi]
      exact le_rfl)
    have heq0 : weightedOptimalStableRatio μ A P b_pt = 0 :=
      tendsto_nhds_unique hlim2 hlim
    have hneg_b := (bddBelow_and_nonempty_stableRatios
      (hasBoundedGrowthWith_weightedSystem hG b_pt) hP_ne hQ).2.2.2
    dsimp only [weightedOptimalStableRatio] at heq0
    linarith
  have hb_fr : b_pt ∈ frontier (nmuSpectrum μ A) := by
    rw [frontier, Set.mem_sdiff, (isClosed_spectra μ A).2.1.closure_eq]
    refine ⟨hb_spec, fun hint ↦ ?_⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    let z : ℝ := min (b_pt + v) (2 * b_pt + r) / 2
    have hz_Ioo : z ∈ Set.Ioo b_pt v := by
      have hm : 2 * b_pt < min (b_pt + v) (2 * b_pt + r) := lt_min (by linarith) (by linarith)
      exact ⟨by dsimp only [z]; linarith,
        by dsimp only [z]; linarith [min_le_left (b_pt + v) (2 * b_pt + r)]⟩
    have hz_ball : z ∈ Metric.ball b_pt r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hz_Ioo.1])]
      dsimp only [z]
      linarith [min_le_right (b_pt + v) (2 * b_pt + r)]
    exact (mem_nmuSpectrum_iff.mp (hr_sub hz_ball))
      (admitsNMuD_iff.mpr ⟨P, hG_proj z hz_Ioo⟩)
  refine ⟨hb_fr, ?_⟩
  have hb_mem : b_pt ∈ ⋃ i : Fin m, Set.Icc (a_iv i) (b_iv i) := hdecomp ▸ hb_spec
  rw [Set.mem_iUnion] at hb_mem
  rcases hb_mem with ⟨i, hai, hbi⟩
  refine ⟨i, le_antisymm hbi ?_⟩
  by_contra! hlt
  let z : ℝ := (b_pt + min v (b_iv i)) / 2
  have hz_Ioo : z ∈ Set.Ioo b_pt v :=
    ⟨by dsimp only [z]; linarith [lt_min hv hlt],
     by dsimp only [z]; linarith [min_le_left v (b_iv i)]⟩
  have hz_spec : z ∈ nmuSpectrum μ A := by
    rw [hdecomp, Set.mem_iUnion]
    exact ⟨i, le_trans hai hz_Ioo.1.le,
      by dsimp only [z]; linarith [min_le_right v (b_iv i)]⟩
  exact (mem_nmuSpectrum_iff.mp hz_spec) (admitsNMuD_iff.mpr ⟨P, hG_proj z hz_Ioo⟩)

end Papers.arxiv_2501_04676
