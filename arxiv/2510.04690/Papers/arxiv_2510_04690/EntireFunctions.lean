module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, Ryszard Szwarc,
   "Indeterminate Jacobi operators II", arXiv:2510.04690, https://arxiv.org/abs/2510.04690v2, DOI:
   https://doi.org/10.1007/s43036-026-00537-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04690.Solutions
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Entire Functions $F_c, G_c$ and Parseval's Identity

This module formalizes the entire functions $F_c, G_c$ associated with $\ell^2$ sequences from
Section 1 of `arXiv:2510.04690` (`besz10.tex:124-136`):

1. Entire functions `entireF` and `entireG` (`eq:FGc`), linearity, conjugation symmetry, and
   holomorphicity (`Differentiable`, `AnalyticOnNhd`).
2. Locally uniform convergence of partial sums $\sum_{k=0}^{N-1} c_k p_k(z) \to F_c(z)$ and
   $\sum_{k=0}^{N-1} c_k q_k(z) \to G_c(z)$.
3. Identification of $F_c$ with `polyIsometry` in $L^2(\mu)$ for every $\mu \in V$, $L^2(\mu)$
   convergence of partial sums, Parseval's identity `eq:Pars`, and vanishing from support zeros.

## Main declarations

* `Papers.arxiv_2510_04690.entireF`, `Papers.arxiv_2510_04690.entireG`: $F_c$ and $G_c$
  (`eq:FGc`).
* `Papers.arxiv_2510_04690.tendstoUniformlyOn_sum_entireF`,
  `Papers.arxiv_2510_04690.tendstoUniformlyOn_sum_entireG`: locally uniform convergence.
* `Papers.arxiv_2510_04690.polyIsometry_eq_ae_entireF`,
  `Papers.arxiv_2510_04690.tendsto_toLp_sum_orthoPoly`,
  `Papers.arxiv_2510_04690.integral_norm_sq_entireF_eq_norm_sq` (`eq:Pars`).

## Source correspondence

Corresponds to `besz10.tex` (`arXiv:2510.04690`):
* Section 1 (`besz10.tex:124-136`): `entireF`, `entireG`, `eq:FGc`, locally uniform and $L^2(\mu)$
  convergence, and `eq:Pars`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04690

open MeasureTheory Polynomial JacobiOperator Filter Metric
open scoped ENNReal InnerProductSpace LinearPMap Topology

local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2

/-- Entire function $F_c(z) = \sum_{n=0}^\infty c_n p_n(z)$ (`eq:FGc`, `besz10.tex:126`). -/
def entireF (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (c : ℓ²) (z : ℂ) :
    ℂ :=
  ⟪conjVec c, vecP a b ha hind z⟫_ℂ

/-- Entire function $G_c(z) = \sum_{n=0}^\infty c_n q_n(z)$ (`eq:FGc`, `besz10.tex:126`). -/
def entireG (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (c : ℓ²) (z : ℂ) :
    ℂ :=
  ⟪conjVec c, vecQ a b ha hind z⟫_ℂ

lemma entireF_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (c : ℓ²)
    (z : ℂ) : entireF a b ha hind c z = ⟪conjVec c, vecP a b ha hind z⟫_ℂ := by rfl

lemma entireG_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (c : ℓ²)
    (z : ℂ) : entireG a b ha hind c z = ⟪conjVec c, vecQ a b ha hind z⟫_ℂ := by rfl

lemma entireF_eq_tsum (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (c : ℓ²)
    (z : ℂ) :
    entireF a b ha hind c z = ∑' n : ℕ, c n * aeval z (orthoPoly a b n) := by
  rw [entireF_def, inner_conjVec_left]
  exact tsum_congr fun n ↦ by simp

lemma entireG_eq_tsum (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (c : ℓ²)
    (z : ℂ) :
    entireG a b ha hind c z = ∑' n : ℕ, c n * aeval z (secondKindPoly a b n) := by
  rw [entireG_def, inner_conjVec_left]
  exact tsum_congr fun n ↦ by simp

lemma summable_mul_of_memℓp {u v : ℕ → ℂ} (hu : Memℓp u 2) (hv : Memℓp v 2) :
    Summable (fun n : ℕ ↦ u n * v n) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hu hv
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hu hv
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (‖u n‖ ^ 2 + ‖v n‖ ^ 2) / 2)
    ((hu.add hv).div_const 2) fun n ↦ ?_
  rw [norm_mul]
  linarith [two_mul_le_add_sq ‖u n‖ ‖v n‖]

lemma summable_mul_orthoPoly (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (c : ℓ²) (z : ℂ) : Summable (fun n : ℕ ↦ c n * aeval z (orthoPoly a b n)) :=
  summable_mul_of_memℓp c.2 (memℓp_orthoPoly_of_isIndeterminate ha hind z)

lemma summable_mul_secondKindPoly (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (c : ℓ²) (z : ℂ) : Summable (fun n : ℕ ↦ c n * aeval z (secondKindPoly a b n)) :=
  summable_mul_of_memℓp c.2 (memℓp_secondKindPoly_of_isIndeterminate ha hind z)

@[simp]
lemma entireF_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (z : ℂ) :
    entireF a b ha hind 0 z = 0 := by
  rw [entireF_def, show conjVec (0 : ℓ²) = 0 by ext n; simp, inner_zero_left]

@[simp]
lemma entireG_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (z : ℂ) :
    entireG a b ha hind 0 z = 0 := by
  rw [entireG_def, show conjVec (0 : ℓ²) = 0 by ext n; simp, inner_zero_left]

@[simp]
lemma entireF_add (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (c d : ℓ²)
    (z : ℂ) :
    entireF a b ha hind (c + d) z = entireF a b ha hind c z + entireF a b ha hind d z := by
  simp only [entireF_def, conjVec_add, inner_add_left]

@[simp]
lemma entireG_add (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (c d : ℓ²)
    (z : ℂ) :
    entireG a b ha hind (c + d) z = entireG a b ha hind c z + entireG a b ha hind d z := by
  simp only [entireG_def, conjVec_add, inner_add_left]

@[simp]
lemma entireF_smul (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (α : ℂ)
    (c : ℓ²) (z : ℂ) :
    entireF a b ha hind (α • c) z = α * entireF a b ha hind c z := by
  simp only [entireF_def, conjVec_smul, inner_smul_left, RCLike.star_def, starRingEnd_self_apply]

@[simp]
lemma entireG_smul (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (α : ℂ)
    (c : ℓ²) (z : ℂ) :
    entireG a b ha hind (α • c) z = α * entireG a b ha hind c z := by
  simp only [entireG_def, conjVec_smul, inner_smul_left, RCLike.star_def, starRingEnd_self_apply]

@[simp]
lemma entireF_single (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (k : ℕ)
    (z : ℂ) :
    entireF a b ha hind (lp.single 2 k (1 : ℂ)) z = aeval z (orthoPoly a b k) := by
  rw [entireF_eq_tsum, tsum_eq_single k]
  · simp
  · intro n hn; simp [hn]

@[simp]
lemma entireG_single (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (k : ℕ)
    (z : ℂ) :
    entireG a b ha hind (lp.single 2 k (1 : ℂ)) z = aeval z (secondKindPoly a b k) := by
  rw [entireG_eq_tsum, tsum_eq_single k]
  · simp
  · intro n hn; simp [hn]

lemma star_entireF (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (c : ℓ²)
    (z : ℂ) :
    star (entireF a b ha hind c z) = entireF a b ha hind (conjVec c) (star z) := by
  rw [entireF_def, ← inner_conjVec_conjVec, conjVec_vecP]
  rfl

lemma star_entireG (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (c : ℓ²)
    (z : ℂ) :
    star (entireG a b ha hind c z) = entireG a b ha hind (conjVec c) (star z) := by
  rw [entireG_def, ← inner_conjVec_conjVec, conjVec_vecQ]
  rfl

theorem differentiable_entireF (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (c : ℓ²) : Differentiable ℂ (entireF a b ha hind c) :=
  ((innerSL ℂ (conjVec c)).differentiable).comp (differentiable_vecP ha hind)

theorem differentiable_entireG (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (c : ℓ²) : Differentiable ℂ (entireG a b ha hind c) :=
  ((innerSL ℂ (conjVec c)).differentiable).comp (differentiable_vecQ ha hind)

theorem analyticOnNhd_entireF (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (c : ℓ²) : AnalyticOnNhd ℂ (entireF a b ha hind c) Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_entireF a b ha hind c)

theorem analyticOnNhd_entireG (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (c : ℓ²) : AnalyticOnNhd ℂ (entireG a b ha hind c) Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_entireG a b ha hind c)

private lemma inner_conjVec_vecP_partial (a b : ℕ → ℝ) (c : ℓ²) (N : ℕ) (z : ℂ) :
    ⟪conjVec c, vecP_partial a b N z⟫_ℂ =
      ∑ k ∈ Finset.range N, c k * aeval z (orthoPoly a b k) := by
  rw [vecP_partial_def, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [inner_smul_right, lp.inner_single_right, conjVec_apply, RCLike.inner_apply, one_mul,
    RCLike.star_def, starRingEnd_self_apply]
  ring

private lemma inner_conjVec_vecQ_partial (a b : ℕ → ℝ) (c : ℓ²) (N : ℕ) (z : ℂ) :
    ⟪conjVec c, vecQ_partial a b N z⟫_ℂ =
      ∑ k ∈ Finset.range N, c k * aeval z (secondKindPoly a b k) := by
  rw [vecQ_partial_def, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [inner_smul_right, lp.inner_single_right, conjVec_apply, RCLike.inner_apply, one_mul,
    RCLike.star_def, starRingEnd_self_apply]
  ring

/-- Locally uniform convergence $\sum_{k=0}^{N-1} c_k p_k(z) \to F_c(z)$ (`besz10.tex:130-133`).
-/
theorem tendstoUniformlyOn_sum_entireF (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (c : ℓ²) (R : ℝ) :
    TendstoUniformlyOn (fun N z ↦ ∑ k ∈ Finset.range N, c k * aeval z (orthoPoly a b k))
      (entireF a b ha hind c) atTop (ball (0 : ℂ) R) := by
  have hdiff : ∀ N z, dist (entireF a b ha hind c z)
        (∑ k ∈ Finset.range N, c k * aeval z (orthoPoly a b k)) ≤
      ‖c‖ * dist (vecP a b ha hind z) (vecP_partial a b N z) := fun N z ↦ by
    rw [dist_eq_norm, dist_eq_norm, entireF_def, ← inner_conjVec_vecP_partial, ← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_conjVec])
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hc0 : ‖c‖ = 0
  · refine Eventually.of_forall fun N z hz ↦ ?_
    have hd := hdiff N z
    rw [hc0, zero_mul] at hd
    exact hd.trans_lt hε
  · have hcpos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc0)
    have ht := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_vecP_partial ha hind R) (ε / ‖c‖) (div_pos hε hcpos)
    refine ht.mono fun N hN z hz ↦ ?_
    calc dist (entireF a b ha hind c z) (∑ k ∈ Finset.range N, c k * aeval z (orthoPoly a b k))
        ≤ ‖c‖ * dist (vecP a b ha hind z) (vecP_partial a b N z) := hdiff N z
      _ < ‖c‖ * (ε / ‖c‖) := mul_lt_mul_of_pos_left (hN z hz) hcpos
      _ = ε := mul_div_cancel₀ ε hc0

/-- Locally uniform convergence $\sum_{k=0}^{N-1} c_k q_k(z) \to G_c(z)$. -/
theorem tendstoUniformlyOn_sum_entireG (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (c : ℓ²) (R : ℝ) :
    TendstoUniformlyOn (fun N z ↦ ∑ k ∈ Finset.range N, c k * aeval z (secondKindPoly a b k))
      (entireG a b ha hind c) atTop (ball (0 : ℂ) R) := by
  have hdiff : ∀ N z, dist (entireG a b ha hind c z)
        (∑ k ∈ Finset.range N, c k * aeval z (secondKindPoly a b k)) ≤
      ‖c‖ * dist (vecQ a b ha hind z) (vecQ_partial a b N z) := fun N z ↦ by
    rw [dist_eq_norm, dist_eq_norm, entireG_def, ← inner_conjVec_vecQ_partial, ← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_conjVec])
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hc0 : ‖c‖ = 0
  · refine Eventually.of_forall fun N z hz ↦ ?_
    have hd := hdiff N z
    rw [hc0, zero_mul] at hd
    exact hd.trans_lt hε
  · have hcpos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc0)
    have ht := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_vecQ_partial ha hind R) (ε / ‖c‖) (div_pos hε hcpos)
    refine ht.mono fun N hN z hz ↦ ?_
    calc dist (entireG a b ha hind c z)
          (∑ k ∈ Finset.range N, c k * aeval z (secondKindPoly a b k))
        ≤ ‖c‖ * dist (vecQ a b ha hind z) (vecQ_partial a b N z) := hdiff N z
      _ < ‖c‖ * (ε / ‖c‖) := mul_lt_mul_of_pos_left (hN z hz) hcpos
      _ = ε := mul_div_cancel₀ ε hc0

private lemma tendsto_partial_lp (c : ℓ²) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ))
      atTop (𝓝 c) := by
  have hsum : HasSum (fun k : ℕ ↦ c k • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) c := by
    refine (lp.hasSum_single (hp := by norm_num) c).congr_fun fun k ↦ ?_
    ext n
    simp [lp.single_apply, Pi.single_apply, smul_eq_mul]
  exact hsum.tendsto_sum_nat

private lemma polyIsometry_partial_ae {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) {μ : Measure ℝ}
    (hμ : μ ∈ momentSet a b) (c : ℓ²) (N : ℕ) :
    (polyIsometry ha hμ
        (∑ k ∈ Finset.range N, c k • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) : ℝ → ℂ) =ᵐ[μ]
      fun x : ℝ ↦ ∑ k ∈ Finset.range N, c k * aeval (x : ℂ) (orthoPoly a b k) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, map_zero]
    exact Lp.coeFn_zero ℂ 2 μ
  | succ N ih =>
    rw [Finset.sum_range_succ, map_add, map_smul]
    filter_upwards [ih, polyIsometry_single_ae ha hμ N,
      Lp.coeFn_add (polyIsometry ha hμ
        (∑ k ∈ Finset.range N, c k • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)))
        (c N • polyIsometry ha hμ (lp.single 2 N (1 : ℂ))),
      Lp.coeFn_smul (c N) (polyIsometry ha hμ (lp.single 2 N (1 : ℂ)))]
      with x hx_sum hx_single hadd hsmul
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hx_sum, hx_single, Finset.sum_range_succ,
      smul_eq_mul]
    have hco : (((orthoPoly a b N).eval x : ℝ) : ℂ) = aeval (x : ℂ) (orthoPoly a b N) := by
      simp only [Polynomial.aeval_def]
      exact ((orthoPoly a b N).eval₂_hom (algebraMap ℝ ℂ) x).symm
    rw [hco]

/-- The image of $c \in \ell^2$ under `polyIsometry ha hμ` agrees $\mu$-a.e. with
$x \mapsto F_c(x)$. -/
theorem polyIsometry_eq_ae_entireF {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) (c : ℓ²) :
    (polyIsometry ha hμ c : ℝ → ℂ) =ᵐ[μ] fun x : ℝ ↦ entireF a b ha hind c (x : ℂ) := by
  let g : ℕ → Lp ℂ 2 μ := fun N ↦ polyIsometry ha hμ
    (∑ k ∈ Finset.range N, c k • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ))
  have hg_tend : Tendsto g atTop (𝓝 (polyIsometry ha hμ c)) :=
    (polyIsometry ha hμ).continuous.continuousAt.tendsto.comp (tendsto_partial_lp c)
  have hg_meas : TendstoInMeasure μ (fun N ↦ (g N : ℝ → ℂ)) atTop
      (polyIsometry ha hμ c : ℝ → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp hg_tend
  obtain ⟨ns, hns_mono, hns_ae⟩ := hg_meas.exists_seq_tendsto_ae
  have hpart_ae : ∀ i : ℕ, (g (ns i) : ℝ → ℂ) =ᵐ[μ]
      fun x : ℝ ↦ ∑ k ∈ Finset.range (ns i), c k * aeval (x : ℂ) (orthoPoly a b k) :=
    fun i ↦ polyIsometry_partial_ae ha hμ c (ns i)
  filter_upwards [hns_ae, ae_all_iff.mpr hpart_ae] with x hlim hxpart
  have hpt : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c k * aeval (x : ℂ) (orthoPoly a b k))
      atTop (𝓝 (entireF a b ha hind c (x : ℂ))) := by
    rw [entireF_eq_tsum]
    exact (summable_mul_orthoPoly a b ha hind c (x : ℂ)).hasSum.tendsto_sum_nat
  have hsub : Tendsto (fun i : ℕ ↦ (g (ns i) : ℝ → ℂ) x) atTop
      (𝓝 (entireF a b ha hind c (x : ℂ))) := by
    refine (hpt.comp hns_mono.tendsto_atTop).congr' (Eventually.of_forall fun i ↦ ?_)
    exact (hxpart i).symm
  exact tendsto_nhds_unique hlim hsub

/-- For any $\mu \in V$, $x \mapsto F_c(x)$ lies in $L^2(\mu)$ (`besz10.tex:129`). -/
theorem memLp_entireF_of_mem_momentSet {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) (c : ℓ²) :
    MemLp (fun x : ℝ ↦ entireF a b ha hind c (x : ℂ)) 2 μ :=
  (Lp.memLp (polyIsometry ha hμ c)).ae_eq (polyIsometry_eq_ae_entireF ha hind hμ c)

/-- Convergence $\sum_{k=0}^{N-1} c_k p_k \to F_c$ in $L^2(\mu)$ for every $\mu \in V$
(`besz10.tex:130-133`). -/
theorem tendsto_toLp_sum_orthoPoly {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) (c : ℓ²) :
    ∀ hpart : ∀ N : ℕ,
        MemLp (fun x : ℝ ↦ ∑ k ∈ Finset.range N, c k * aeval (x : ℂ) (orthoPoly a b k)) 2 μ,
      Tendsto (fun N : ℕ ↦ (hpart N).toLp _) atTop
        (𝓝 ((memLp_entireF_of_mem_momentSet ha hind hμ c).toLp _)) := by
  intro hpart
  have hlim_eq : (memLp_entireF_of_mem_momentSet ha hind hμ c).toLp _ = polyIsometry ha hμ c := by
    ext1
    filter_upwards [(memLp_entireF_of_mem_momentSet ha hind hμ c).coeFn_toLp,
      polyIsometry_eq_ae_entireF ha hind hμ c] with x hx1 hx2
    exact hx1.trans hx2.symm
  have hseq_eq : ∀ N : ℕ, (hpart N).toLp _ = polyIsometry ha hμ
      (∑ k ∈ Finset.range N, c k • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) := fun N ↦ by
    ext1
    filter_upwards [(hpart N).coeFn_toLp, polyIsometry_partial_ae ha hμ c N] with x hx1 hx2
    exact hx1.trans hx2.symm
  simp_rw [hseq_eq, hlim_eq]
  exact (polyIsometry ha hμ).continuous.continuousAt.tendsto.comp (tendsto_partial_lp c)

/-- **Parseval's equation** `eq:Pars` (`besz10.tex:134-136`):
$\int_{\mathbb{R}} |F_c(x)|^2\,d\mu(x) = \|c\|^2$ for every $c \in \ell^2$ and $\mu \in V$. -/
theorem integral_norm_sq_entireF_eq_norm_sq {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) (c : ℓ²) :
    ∫ x : ℝ, ‖entireF a b ha hind c (x : ℂ)‖ ^ 2 ∂μ = ‖c‖ ^ 2 := by
  have hL2 : ∫ x : ℝ, ‖(polyIsometry ha hμ c : ℝ → ℂ) x‖ ^ 2 ∂μ = ‖polyIsometry ha hμ c‖ ^ 2 := by
    have hnorm : (‖polyIsometry ha hμ c‖ ^ 2 : ℝ) =
        (⟪polyIsometry ha hμ c, polyIsometry ha hμ c⟫_ℂ).re := by
      simpa using (@norm_sq_eq_re_inner ℂ (Lp ℂ 2 μ) _ _ _ (polyIsometry ha hμ c))
    rw [hnorm, L2.inner_def]
    have hae : (fun x : ℝ ↦ ⟪(polyIsometry ha hμ c : ℝ → ℂ) x,
          (polyIsometry ha hμ c : ℝ → ℂ) x⟫_ℂ) =
        fun x : ℝ ↦ Complex.ofRealCLM (‖(polyIsometry ha hμ c : ℝ → ℂ) x‖ ^ 2) := by
      ext x
      rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofRealCLM_apply]
    have hint : Integrable (fun x : ℝ ↦ ‖(polyIsometry ha hμ c : ℝ → ℂ) x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    rw [hae, Complex.ofRealCLM.integral_comp_comm hint, Complex.ofRealCLM_apply, Complex.ofReal_re]
  rw [← (polyIsometry ha hμ).norm_map c, ← hL2]
  refine integral_congr_ae ?_
  filter_upwards [polyIsometry_eq_ae_entireF ha hind hμ c] with x hx
  rw [hx]

/-- If $F_c(x) = 0$ for all $x \in \mathrm{supp}(\mu)$ with $\mu \in V$, then $c = 0$. -/
theorem eq_zero_of_entireF_eq_zero_on_support {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) {c : ℓ²}
    (hzero : ∀ x ∈ μ.support, entireF a b ha hind c (x : ℂ) = 0) : c = 0 := by
  have hint : ∫ x : ℝ, ‖entireF a b ha hind c (x : ℂ)‖ ^ 2 ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Measure.support_mem_ae] with x hx
    simp [hzero x hx]
  have hnorm : ‖c‖ ^ 2 = 0 := by
    rw [← integral_norm_sq_entireF_eq_norm_sq ha hind hμ c, hint]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

end Papers.arxiv_2510_04690

end
