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

public import Papers.arxiv_2510_04690.ExtremalZeroSets
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Domain Density for $P(v_0), P, M(v_0), M$, Optimality for $P(v_0)$, and Lemma `thm:Hilbert`

This module formalizes Proposition `thm:1-2`, Proposition `thm:ONB` (for $\mu[v_0]$), the
$\xi = x_1$ case of Lemma `thm:Hilbert`, Theorem `thm:concrete` (for $P(v_0)$ and $M(v_0)$),
and Remark `thm:optimal1` (for $P(v_0)$) of `arXiv:2510.04690v2`
(`besz10v2.tex:221-230, 321-380, 403-482`):

1. **Proposition `thm:1-2`** (`besz10v2.tex:354-380`): $L^1(\mu)$ orthogonality of $p(u) B(u, v)$
   and $p(u) D(u, v)$ for all polynomials $p$, $v \in \mathbb{C}$, and $\mu \in V$;
   non-$L^2(\mu_t)$ membership of $B(\cdot, v_0)$ for $\mu_t \ne \mu_s$ and vanishing of
   $B(\cdot, v_0)$ as the zero element in $L^2(\mu_s)$; non-$L^2(\mu_t)$ membership of
   $D(\cdot, v_0)$ for $\mu_t \ne \mu[v_0]$ and vanishing of $D(\cdot, v_0)$ as the zero element
   in $L^2(\mu[v_0])$.
2. **Theorem `thm:concrete`** (`besz10v2.tex:221, 450-482`): density of $P(v_0), P, M(v_0), M$
   in $\ell^2$.
3. **Remark `thm:optimal1` for $P(v_0)$** (`besz10v2.tex:224-230, 463`): orthogonality of
   $(\mathfrak{p}_u)_{u \in \mathrm{supp}(\mu[v_0])}$ and non-density when any vector is removed.
4. **Proposition `thm:ONB`** (`besz10v2.tex:321-348`) for $\mu[v_0]$ (`hilbertBasisVecP`), the
   $\xi = x_1$ special case of **Lemma `thm:Hilbert`** (`besz10v2.tex:403-448`; the general $\xi$
   and $n \ge 3$ statements live in `HilbertOptimality.lean`), and the proof of density of
   $P(v_0)$ via `hilbertBasisVecP` and `Proposition thm:1-2` (ii) (`besz10v2.tex:452-461`).

## Main declarations

* `Papers.arxiv_2510_04690.integrable_poly_mul_nevB`,
  `Papers.arxiv_2510_04690.integrable_poly_mul_nevD`,
  `Papers.arxiv_2510_04690.integral_poly_mul_nevB_eq_zero`,
  `Papers.arxiv_2510_04690.integral_poly_mul_nevD_eq_zero`,
  `Papers.arxiv_2510_04690.paramAt_ne_paramBAt`,
  `Papers.arxiv_2510_04690.not_memLp_nevB_nExtremalMeasure`,
  `Papers.arxiv_2510_04690.not_memLp_nevB_muAt`,
  `Papers.arxiv_2510_04690.nevB_ae_zero_paramBAt`,
  `Papers.arxiv_2510_04690.memLp_nevB_paramBAt`,
  `Papers.arxiv_2510_04690.toLp_nevB_paramBAt_eq_zero`,
  `Papers.arxiv_2510_04690.not_memLp_nevD_nExtremalMeasure`,
  `Papers.arxiv_2510_04690.nevD_ae_zero_muAt`,
  `Papers.arxiv_2510_04690.memLp_nevD_muAt`,
  `Papers.arxiv_2510_04690.toLp_nevD_muAt_eq_zero`: Proposition `thm:1-2`.
* `Papers.arxiv_2510_04690.dense_subspaceP_at`, `Papers.arxiv_2510_04690.dense_subspaceP`,
  `Papers.arxiv_2510_04690.dense_subspaceM_at`, `Papers.arxiv_2510_04690.dense_subspaceM`:
  Theorem `thm:concrete` for $P(v_0), P, M(v_0), M$.
* `Papers.arxiv_2510_04690.inner_vecP_vecP_eq_zero_of_mem_support_muAt`,
  `Papers.arxiv_2510_04690.not_dense_subspaceP_at_drop`: Remark `thm:optimal1` for $P(v_0)$.
* `Papers.arxiv_2510_04690.hilbertBasisVecP`,
  `Papers.arxiv_2510_04690.dense_span_hilbertBasis_add_smul_iff`,
  `Papers.arxiv_2510_04690.dense_span_hilbertBasis_nat_add_smul_iff`,
  `Papers.arxiv_2510_04690.dense_subspaceP_at_of_lemma`: Proposition `thm:ONB` (for
  $\mu[v_0]$), the $\xi = x_1$ special case of Lemma `thm:Hilbert`, and the orthonormal-basis
  proof of $P(v_0)$ density.

## Source correspondence

Corresponds to `besz10v2.tex` (`arXiv:2510.04690v2`):
* Section 1 (`besz10v2.tex:221-230`): Theorem `thm:concrete` (for $P(v_0)$, $M(v_0)$) and Remark
  `thm:optimal1` (for $P(v_0)$).
* Section 2 (`besz10v2.tex:321-348`): Proposition `thm:ONB` (for $\mu[v_0]$).
* Section 3 (`besz10v2.tex:354-380, 403-482`): Proposition `thm:1-2`, Lemma `thm:Hilbert`
  ($\xi = x_1$ special case), and proofs of Theorem `thm:concrete` for $P(v_0)$ and $M(v_0)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04690

open MeasureTheory Polynomial JacobiOperator Filter
open scoped ENNReal InnerProductSpace LinearPMap Topology

local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2

/-! ### Hilbert-Space Density and Orthogonality Helpers -/

private lemma dense_iff_orthogonal_eq_bot {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Submodule ℂ H) :
    Dense (K : Set H) ↔ Kᗮ = ⊥ := by
  have hcl : K.topologicalClosureᗮ = Kᗮ := by
    ext y
    simp only [Submodule.mem_orthogonal]
    refine ⟨fun hy x hx ↦ hy x (K.le_topologicalClosure hx), fun hy x hx ↦ ?_⟩
    change x ∈ _root_.closure (K : Set H) at hx
    obtain ⟨seq, hseq, htend⟩ := mem_closure_iff_seq_limit.mp hx
    have h0 : (fun n : ℕ ↦ ⟪seq n, y⟫_ℂ) = fun _ ↦ (0 : ℂ) := funext fun n ↦ hy _ (hseq n)
    have hlim : Tendsto (fun n : ℕ ↦ ⟪seq n, y⟫_ℂ) atTop (𝓝 ⟪x, y⟫_ℂ) :=
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).tendsto x |>.comp htend
    rw [h0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have _ : K.topologicalClosure.HasOrthogonalProjection :=
    Submodule.hasOrthogonalProjection_iff_isClosed.mpr K.isClosed_topologicalClosure
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff, hcl]

private lemma memLp_poly_eval_of_mem_momentSet {a b : ℕ → ℝ} {μ : Measure ℝ}
    (hμ : μ ∈ momentSet a b) (Q : Polynomial ℂ) :
    MemLp (fun u : ℝ ↦ Q.eval (u : ℂ)) 2 μ := by
  have hμ' := mem_momentSet_iff.mp hμ
  have _ := hμ'.isFiniteMeasure
  induction Q using Polynomial.induction_on' with
  | add P R ihP ihR =>
    simpa only [eval_add, Pi.add_def] using ihP.add ihR
  | monomial n c =>
    have hf : Continuous (fun u : ℝ ↦ (monomial n c).eval (u : ℂ)) :=
      (Complex.continuous_ofReal.pow n).const_smul c |>.congr fun u ↦ by
        simp [eval_monomial, smul_eq_mul]
    rw [memLp_two_iff_integrable_sq_norm hf.measurable.aestronglyMeasurable]
    have hpow : (fun u : ℝ ↦ ‖(monomial n c).eval (u : ℂ)‖ ^ 2) =
        fun u : ℝ ↦ ‖c‖ ^ 2 * u ^ (2 * n) := by
      ext u
      rw [eval_monomial, norm_mul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        ← pow_mul, mul_comm n 2, pow_mul, sq_abs, ← pow_mul]
    rw [hpow]
    exact (hμ'.integrable_pow (2 * n)).const_mul _

/-! ### Proposition `thm:1-2` (`besz10v2.tex:354-380`) -/

private lemma nevB_eq_sub_one_add_mul_entireF (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (u v : ℂ) :
    nevB a b ha hind u v = -1 + (u - v) * entireF a b ha hind (vecQ a b ha hind v) u := by
  rw [nevB_eq_tsum, entireF_eq_tsum]
  congr 2
  exact tsum_congr fun k ↦ by simp [vecQ_apply, mul_comm]

private lemma nevD_eq_mul_entireF (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (u v : ℂ) :
    nevD a b ha hind u v = (u - v) * entireF a b ha hind (vecP a b ha hind v) u := by
  rw [nevD_eq_tsum, entireF_eq_tsum]
  congr 1
  exact tsum_congr fun k ↦ by simp [vecP_apply, mul_comm]

private lemma integral_pow_mul_orthoPoly_eq_zero {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) {m n : ℕ} (hmn : m < n) :
    ∫ u : ℝ, (u : ℂ) ^ m * aeval (u : ℂ) (orthoPoly a b n) ∂μ = 0 := by
  have ha0 : ∀ k, a k ≠ 0 := fun k ↦ (ha k).ne'
  obtain ⟨c, hc⟩ := exists_eq_sum_orthoPoly b ha0 (X ^ m : ℝ[X])
  have hdeg : (X ^ m : ℝ[X]).natDegree = m := natDegree_X_pow m
  have hint_real : Integrable (fun u : ℝ ↦ u ^ m * (orthoPoly a b n).eval u) μ := by
    have h := (integral_eval_eq_favardFunctional_of_mem_momentSet hμ
      (X ^ m * orthoPoly a b n)).1
    simpa only [eval_mul, eval_pow, eval_X] using h
  have hint_eq : ∫ u : ℝ, u ^ m * (orthoPoly a b n).eval u ∂μ = 0 := by
    have hfn : (fun u : ℝ ↦ u ^ m * (orthoPoly a b n).eval u) =
        fun u : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
          c k * ((orthoPoly a b k).eval u * (orthoPoly a b n).eval u) := by
      ext u
      have hu := congrArg (eval u) hc
      simp only [eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, hdeg] at hu
      rw [hu, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfn, integral_finsetSum _ fun k _ ↦ ?_]
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [integral_const_mul, integral_orthoPoly_mul_orthoPoly ha hμ k n]
      have hkn : k ≠ n := by rw [Finset.mem_range] at hk; omega
      simp [hkn]
    · have hpq := (integral_eval_eq_favardFunctional_of_mem_momentSet hμ
        (orthoPoly a b k * orthoPoly a b n)).1
      simpa only [eval_mul] using hpq.const_mul (c k)
  have hcoe : (fun u : ℝ ↦ (u : ℂ) ^ m * aeval (u : ℂ) (orthoPoly a b n)) =
      fun u : ℝ ↦ Complex.ofRealCLM (u ^ m * (orthoPoly a b n).eval u) := by
    ext u
    have hu : (u : ℂ) = algebraMap ℝ ℂ u := rfl
    rw [Polynomial.aeval_def, hu, eval₂_hom, Complex.coe_algebraMap, Complex.ofRealCLM_apply,
      Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hcoe, Complex.ofRealCLM.integral_comp_comm hint_real, hint_eq, map_zero]

private lemma integral_poly_mul_orthoPoly_eq_zero {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) (p : Polynomial ℂ) {n : ℕ}
    (hpn : p.natDegree < n) :
    ∫ u : ℝ, p.eval (u : ℂ) * aeval (u : ℂ) (orthoPoly a b n) ∂μ = 0 := by
  have hfn : (fun u : ℝ ↦ p.eval (u : ℂ) * aeval (u : ℂ) (orthoPoly a b n)) =
      fun u : ℝ ↦ ∑ m ∈ Finset.range (p.natDegree + 1),
        p.coeff m * ((u : ℂ) ^ m * aeval (u : ℂ) (orthoPoly a b n)) := by
    ext u
    conv_lhs => rw [p.as_sum_range, eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [eval_monomial]
    ring
  have hint_m : ∀ m ∈ Finset.range (p.natDegree + 1),
      Integrable (fun u : ℝ ↦ p.coeff m * ((u : ℂ) ^ m * aeval (u : ℂ) (orthoPoly a b n))) μ :=
    fun m _ ↦ by
      have hm := (memLp_poly_eval_of_mem_momentSet hμ (X ^ m : ℂ[X])).integrable_mul
        (memLp_poly_eval_of_mem_momentSet hμ ((orthoPoly a b n).map (algebraMap ℝ ℂ)))
      have hsim : (fun u : ℝ ↦ (u : ℂ) ^ m * aeval (u : ℂ) (orthoPoly a b n)) =
          (fun u : ℝ ↦ (X ^ m : ℂ[X]).eval (u : ℂ)) *
            (fun u : ℝ ↦ ((orthoPoly a b n).map (algebraMap ℝ ℂ)).eval (u : ℂ)) := by
        ext u; simp [Polynomial.aeval_def, Polynomial.eval_map]
      have hm' : Integrable (fun u : ℝ ↦ (u : ℂ) ^ m * aeval (u : ℂ) (orthoPoly a b n)) μ := by
        simpa only [← hsim] using hm
      exact hm'.const_mul (p.coeff m)
  rw [hfn, integral_finsetSum _ hint_m]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmn : m < n := by rw [Finset.mem_range] at hm; omega
  rw [integral_const_mul, integral_pow_mul_orthoPoly_eq_zero ha hμ hmn, mul_zero]

private lemma integrable_poly_mul_entireF {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {μ : Measure ℝ} (hμ : μ ∈ momentSet a b)
    (Q : Polynomial ℂ) (c : ℓ²) :
    Integrable (fun u : ℝ ↦ Q.eval (u : ℂ) * entireF a b ha hind c (u : ℂ)) μ :=
  (memLp_poly_eval_of_mem_momentSet hμ Q).integrable_mul
    (memLp_entireF_of_mem_momentSet ha hind hμ c)

private lemma tendsto_integral_poly_mul_sum_orthoPoly {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {μ : Measure ℝ} (hμ : μ ∈ momentSet a b)
    (Q : Polynomial ℂ) (c : ℓ²) :
    Tendsto (fun N : ℕ ↦ ∫ u : ℝ, Q.eval (u : ℂ) *
        (∑ k ∈ Finset.range N, c k * aeval (u : ℂ) (orthoPoly a b k)) ∂μ)
      atTop (𝓝 (∫ u : ℝ, Q.eval (u : ℂ) * entireF a b ha hind c (u : ℂ) ∂μ)) := by
  let Qbar : Polynomial ℂ := Q.map (starRingEnd ℂ)
  have hQbar_eq : ∀ u : ℝ, star (Qbar.eval (u : ℂ)) = Q.eval (u : ℂ) := fun u ↦ by
    dsimp only [Qbar]
    rw [eval_map]
    induction Q using Polynomial.induction_on' with
    | add P R ihP ihR => simp only [eval₂_add, eval_add, star_add, ihP, ihR]
    | monomial n d =>
      simp only [eval₂_monomial, eval_monomial, star_mul, star_pow, Complex.star_def,
        Complex.conj_ofReal, starRingEnd_self_apply]
      ring
  have hG_mem : MemLp (fun u : ℝ ↦ Qbar.eval (u : ℂ)) 2 μ :=
    memLp_poly_eval_of_mem_momentSet hμ Qbar
  let G : Lp ℂ 2 μ := hG_mem.toLp _
  have hpart_mem : ∀ N : ℕ, MemLp (fun u : ℝ ↦
      ∑ k ∈ Finset.range N, c k * aeval (u : ℂ) (orthoPoly a b k)) 2 μ := fun N ↦ by
    have hP : (fun u : ℝ ↦ ∑ k ∈ Finset.range N, c k * aeval (u : ℂ) (orthoPoly a b k)) =
        fun u : ℝ ↦ (∑ k ∈ Finset.range N,
          C (c k) * (orthoPoly a b k).map (algebraMap ℝ ℂ)).eval (u : ℂ) := by
      ext u; simp [eval_finsetSum, Polynomial.aeval_def, Polynomial.eval_map]
    rw [hP]
    exact memLp_poly_eval_of_mem_momentSet hμ _
  have hF_mem := memLp_entireF_of_mem_momentSet ha hind hμ c
  have htend := tendsto_toLp_sum_orthoPoly ha hind hμ c hpart_mem
  have hcont : Tendsto (fun N : ℕ ↦ ⟪G, (hpart_mem N).toLp _⟫_ℂ) atTop
      (𝓝 ⟪G, hF_mem.toLp _⟫_ℂ) :=
    ((innerSL ℂ G).continuous.tendsto _).comp htend
  have hleft : ∀ N : ℕ, ⟪G, (hpart_mem N).toLp _⟫_ℂ =
      ∫ u : ℝ, Q.eval (u : ℂ) *
        (∑ k ∈ Finset.range N, c k * aeval (u : ℂ) (orthoPoly a b k)) ∂μ := fun N ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG_mem.coeFn_toLp, (hpart_mem N).coeFn_toLp] with u hu1 hu2
    rw [hu1, hu2, RCLike.inner_apply, ← RCLike.star_def, hQbar_eq u, mul_comm]
  have hright : ⟪G, hF_mem.toLp _⟫_ℂ =
      ∫ u : ℝ, Q.eval (u : ℂ) * entireF a b ha hind c (u : ℂ) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG_mem.coeFn_toLp, hF_mem.coeFn_toLp] with u hu1 hu2
    rw [hu1, hu2, RCLike.inner_apply, ← RCLike.star_def, hQbar_eq u, mul_comm]
  simpa only [hleft, hright] using hcont

/-- **Proposition `thm:1-2` (i), $B$ integrability** (`besz10v2.tex:354-357`):
$p(u) B(u, v) \in L^1(\mu)$ for every $\mu \in V$, $v \in \mathbb{C}$, and polynomial $p$. -/
theorem integrable_poly_mul_nevB {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) (v : ℂ) (p : Polynomial ℂ) :
    Integrable (fun u : ℝ ↦ p.eval (u : ℂ) * nevB a b ha hind (u : ℂ) v) μ := by
  have _ := (mem_momentSet_iff.mp hμ).isFiniteMeasure
  have hp1 : Integrable (fun u : ℝ ↦ (-p).eval (u : ℂ)) μ :=
    (memLp_poly_eval_of_mem_momentSet hμ (-p)).integrable one_le_two
  have hp2 : Integrable (fun u : ℝ ↦
      (p * (X - C v)).eval (u : ℂ) * entireF a b ha hind (vecQ a b ha hind v) (u : ℂ)) μ :=
    integrable_poly_mul_entireF ha hind hμ (p * (X - C v)) (vecQ a b ha hind v)
  have heq : (fun u : ℝ ↦ p.eval (u : ℂ) * nevB a b ha hind (u : ℂ) v) =
      fun u : ℝ ↦ (-p).eval (u : ℂ) +
        (p * (X - C v)).eval (u : ℂ) * entireF a b ha hind (vecQ a b ha hind v) (u : ℂ) := by
    ext u
    rw [nevB_eq_sub_one_add_mul_entireF, eval_neg, eval_mul, eval_sub, eval_X, eval_C]
    ring
  rw [heq]
  exact hp1.add hp2

/-- **Proposition `thm:1-2` (i), $D$ integrability** (`besz10v2.tex:354-357`):
$p(u) D(u, v) \in L^1(\mu)$ for every $\mu \in V$, $v \in \mathbb{C}$, and polynomial $p$. -/
theorem integrable_poly_mul_nevD {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) (v : ℂ) (p : Polynomial ℂ) :
    Integrable (fun u : ℝ ↦ p.eval (u : ℂ) * nevD a b ha hind (u : ℂ) v) μ := by
  have heq : (fun u : ℝ ↦ p.eval (u : ℂ) * nevD a b ha hind (u : ℂ) v) =
      fun u : ℝ ↦
        (p * (X - C v)).eval (u : ℂ) * entireF a b ha hind (vecP a b ha hind v) (u : ℂ) := by
    ext u
    rw [nevD_eq_mul_entireF, eval_mul, eval_sub, eval_X, eval_C]
    ring
  rw [heq]
  exact integrable_poly_mul_entireF ha hind hμ (p * (X - C v)) (vecP a b ha hind v)

/-- **Proposition `thm:1-2` (i), $B$ integral** (`besz10v2.tex:354-357`):
$\int_{\mathbb{R}} p(u) B(u, v)\,d\mu(u) = 0$. -/
theorem integral_poly_mul_nevB_eq_zero {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) (v : ℂ)
    (p : Polynomial ℂ) :
    ∫ u : ℝ, p.eval (u : ℂ) * nevB a b ha hind (u : ℂ) v ∂μ = 0 := by
  have _ := (mem_momentSet_iff.mp hμ).isFiniteMeasure
  have ha0 : ∀ k, a k ≠ 0 := fun k ↦ (ha k).ne'
  have hp1 : Integrable (fun u : ℝ ↦ (-p).eval (u : ℂ)) μ :=
    (memLp_poly_eval_of_mem_momentSet hμ (-p)).integrable one_le_two
  have hint_fn : ∀ n : ℕ,
      Integrable (fun u : ℝ ↦ p.eval (u : ℂ) * nevBn a b n (u : ℂ) v) μ := fun n ↦ by
    have hP : (fun u : ℝ ↦ p.eval (u : ℂ) * nevBn a b n (u : ℂ) v) =
        fun u : ℝ ↦ (p * (-1 + (X - C v) * ∑ k ∈ Finset.range (n + 1),
          C (aeval v (secondKindPoly a b k)) *
            (orthoPoly a b k).map (algebraMap ℝ ℂ))).eval (u : ℂ) := by
      ext u
      simp only [nevBn_def, eval_mul, eval_add, eval_neg, eval_one, eval_sub, eval_X, eval_C,
        eval_finsetSum, eval_map, ← Polynomial.aeval_def]
      congr 1; congr 1; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hP]
    exact (memLp_poly_eval_of_mem_momentSet hμ _).integrable one_le_two
  have hzero_n : ∀ n : ℕ, p.natDegree < n →
      ∫ u : ℝ, p.eval (u : ℂ) * nevBn a b n (u : ℂ) v ∂μ = 0 := fun n hpn ↦ by
    have hsplit : (fun u : ℝ ↦ p.eval (u : ℂ) * nevBn a b n (u : ℂ) v) =
        fun u : ℝ ↦ ((a n : ℂ) * aeval v (secondKindPoly a b n)) *
            (p.eval (u : ℂ) * aeval (u : ℂ) (orthoPoly a b (n + 1))) -
          ((a n : ℂ) * aeval v (secondKindPoly a b (n + 1))) *
            (p.eval (u : ℂ) * aeval (u : ℂ) (orthoPoly a b n)) := by
      ext u; rw [nevBn_eq_det b ha0 n]; ring
    have h1 := integral_poly_mul_orthoPoly_eq_zero ha hμ p (Nat.lt_succ_of_lt hpn)
    have h2 := integral_poly_mul_orthoPoly_eq_zero ha hμ p hpn
    have hint1 : Integrable (fun u : ℝ ↦
        p.eval (u : ℂ) * aeval (u : ℂ) (orthoPoly a b (n + 1))) μ :=
      (memLp_poly_eval_of_mem_momentSet hμ p).integrable_mul
        (memLp_poly_eval_of_mem_momentSet hμ ((orthoPoly a b (n + 1)).map (algebraMap ℝ ℂ)))
        |>.congr (ae_of_all μ fun u ↦ by simp [Polynomial.aeval_def, Polynomial.eval_map])
    have hint2 : Integrable (fun u : ℝ ↦
        p.eval (u : ℂ) * aeval (u : ℂ) (orthoPoly a b n)) μ :=
      (memLp_poly_eval_of_mem_momentSet hμ p).integrable_mul
        (memLp_poly_eval_of_mem_momentSet hμ ((orthoPoly a b n).map (algebraMap ℝ ℂ)))
        |>.congr (ae_of_all μ fun u ↦ by simp [Polynomial.aeval_def, Polynomial.eval_map])
    rw [hsplit, integral_sub (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul, h1, h2, mul_zero, mul_zero, sub_zero]
  have htend := tendsto_integral_poly_mul_sum_orthoPoly ha hind hμ (p * (X - C v))
    (vecQ a b ha hind v)
  have htend' : Tendsto (fun n : ℕ ↦
      ∫ u : ℝ, (-p).eval (u : ℂ) ∂μ +
        ∫ u : ℝ, (p * (X - C v)).eval (u : ℂ) *
          (∑ k ∈ Finset.range (n + 1),
            vecQ a b ha hind v k * aeval (u : ℂ) (orthoPoly a b k)) ∂μ) atTop
      (𝓝 (∫ u : ℝ, (-p).eval (u : ℂ) ∂μ +
        ∫ u : ℝ, (p * (X - C v)).eval (u : ℂ) *
          entireF a b ha hind (vecQ a b ha hind v) (u : ℂ) ∂μ)) :=
    tendsto_const_nhds.add (htend.comp (tendsto_add_atTop_nat 1))
  have hlhs_eq : ∀ n : ℕ,
      ∫ u : ℝ, (-p).eval (u : ℂ) ∂μ +
        ∫ u : ℝ, (p * (X - C v)).eval (u : ℂ) *
          (∑ k ∈ Finset.range (n + 1),
            vecQ a b ha hind v k * aeval (u : ℂ) (orthoPoly a b k)) ∂μ =
      ∫ u : ℝ, p.eval (u : ℂ) * nevBn a b n (u : ℂ) v ∂μ := fun n ↦ by
    have hintQ : Integrable (fun u : ℝ ↦ (p * (X - C v)).eval (u : ℂ) *
        (∑ k ∈ Finset.range (n + 1),
          vecQ a b ha hind v k * aeval (u : ℂ) (orthoPoly a b k))) μ := by
      have hP : (fun u : ℝ ↦ (p * (X - C v)).eval (u : ℂ) *
          (∑ k ∈ Finset.range (n + 1),
            vecQ a b ha hind v k * aeval (u : ℂ) (orthoPoly a b k))) =
          fun u : ℝ ↦ ((p * (X - C v)) * ∑ k ∈ Finset.range (n + 1),
            C (vecQ a b ha hind v k) * (orthoPoly a b k).map (algebraMap ℝ ℂ)).eval (u : ℂ) := by
        ext u; simp [eval_finsetSum, Polynomial.aeval_def, Polynomial.eval_map]
      rw [hP]
      exact (memLp_poly_eval_of_mem_momentSet hμ _).integrable one_le_two
    rw [← integral_add hp1 hintQ]
    refine integral_congr_ae (ae_of_all μ fun u ↦ ?_)
    simp only [nevBn_def, eval_neg, eval_mul, eval_sub, eval_X, eval_C, vecQ_apply]
    have hsum : (∑ k ∈ Finset.range (n + 1),
          aeval v (secondKindPoly a b k) * aeval (u : ℂ) (orthoPoly a b k)) =
        ∑ k ∈ Finset.range (n + 1),
          aeval (u : ℂ) (orthoPoly a b k) * aeval v (secondKindPoly a b k) :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hsum]
    ring
  have hrhs_eq :
      ∫ u : ℝ, (-p).eval (u : ℂ) ∂μ +
        ∫ u : ℝ, (p * (X - C v)).eval (u : ℂ) *
          entireF a b ha hind (vecQ a b ha hind v) (u : ℂ) ∂μ =
      ∫ u : ℝ, p.eval (u : ℂ) * nevB a b ha hind (u : ℂ) v ∂μ := by
    rw [← integral_add hp1 (integrable_poly_mul_entireF ha hind hμ (p * (X - C v))
      (vecQ a b ha hind v))]
    refine integral_congr_ae (ae_of_all μ fun u ↦ ?_)
    dsimp only
    rw [nevB_eq_sub_one_add_mul_entireF, eval_neg, eval_mul, eval_sub, eval_X, eval_C]
    ring
  simp_rw [hlhs_eq] at htend'
  rw [hrhs_eq] at htend'
  have hconst : ∀ᶠ n : ℕ in atTop, ∫ u : ℝ, p.eval (u : ℂ) * nevBn a b n (u : ℂ) v ∂μ = 0 :=
    eventually_atTop.mpr ⟨p.natDegree + 1, fun n hn ↦ hzero_n n hn⟩
  exact tendsto_nhds_unique htend' (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))

/-- **Proposition `thm:1-2` (i), $D$ integral** (`besz10v2.tex:354-357`):
$\int_{\mathbb{R}} p(u) D(u, v)\,d\mu(u) = 0$. -/
theorem integral_poly_mul_nevD_eq_zero {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) (v : ℂ)
    (p : Polynomial ℂ) :
    ∫ u : ℝ, p.eval (u : ℂ) * nevD a b ha hind (u : ℂ) v ∂μ = 0 := by
  have ha0 : ∀ k, a k ≠ 0 := fun k ↦ (ha k).ne'
  have hzero_n : ∀ n : ℕ, p.natDegree < n →
      ∫ u : ℝ, p.eval (u : ℂ) * nevDn a b n (u : ℂ) v ∂μ = 0 := fun n hpn ↦ by
    have hsplit : (fun u : ℝ ↦ p.eval (u : ℂ) * nevDn a b n (u : ℂ) v) =
        fun u : ℝ ↦ ((a n : ℂ) * aeval v (orthoPoly a b n)) *
            (p.eval (u : ℂ) * aeval (u : ℂ) (orthoPoly a b (n + 1))) -
          ((a n : ℂ) * aeval v (orthoPoly a b (n + 1))) *
            (p.eval (u : ℂ) * aeval (u : ℂ) (orthoPoly a b n)) := by
      ext u; rw [nevDn_eq_det b ha0 n]; ring
    have h1 := integral_poly_mul_orthoPoly_eq_zero ha hμ p (Nat.lt_succ_of_lt hpn)
    have h2 := integral_poly_mul_orthoPoly_eq_zero ha hμ p hpn
    have hint1 : Integrable (fun u : ℝ ↦
        p.eval (u : ℂ) * aeval (u : ℂ) (orthoPoly a b (n + 1))) μ :=
      (memLp_poly_eval_of_mem_momentSet hμ p).integrable_mul
        (memLp_poly_eval_of_mem_momentSet hμ ((orthoPoly a b (n + 1)).map (algebraMap ℝ ℂ)))
        |>.congr (ae_of_all μ fun u ↦ by simp [Polynomial.aeval_def, Polynomial.eval_map])
    have hint2 : Integrable (fun u : ℝ ↦
        p.eval (u : ℂ) * aeval (u : ℂ) (orthoPoly a b n)) μ :=
      (memLp_poly_eval_of_mem_momentSet hμ p).integrable_mul
        (memLp_poly_eval_of_mem_momentSet hμ ((orthoPoly a b n).map (algebraMap ℝ ℂ)))
        |>.congr (ae_of_all μ fun u ↦ by simp [Polynomial.aeval_def, Polynomial.eval_map])
    rw [hsplit, integral_sub (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul, h1, h2, mul_zero, mul_zero, sub_zero]
  have htend := (tendsto_integral_poly_mul_sum_orthoPoly ha hind hμ (p * (X - C v))
    (vecP a b ha hind v)).comp (tendsto_add_atTop_nat 1)
  have hlhs_eq : ∀ n : ℕ,
      ∫ u : ℝ, (p * (X - C v)).eval (u : ℂ) *
          (∑ k ∈ Finset.range (n + 1),
            vecP a b ha hind v k * aeval (u : ℂ) (orthoPoly a b k)) ∂μ =
      ∫ u : ℝ, p.eval (u : ℂ) * nevDn a b n (u : ℂ) v ∂μ := fun n ↦ by
    refine integral_congr_ae (ae_of_all μ fun u ↦ ?_)
    simp only [nevDn_def, eval_mul, eval_sub, eval_X, eval_C, vecP_apply]
    have hsum : (∑ k ∈ Finset.range (n + 1),
          aeval v (orthoPoly a b k) * aeval (u : ℂ) (orthoPoly a b k)) =
        ∑ k ∈ Finset.range (n + 1),
          aeval (u : ℂ) (orthoPoly a b k) * aeval v (orthoPoly a b k) :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hsum]
    ring
  have hrhs_eq :
      ∫ u : ℝ, (p * (X - C v)).eval (u : ℂ) *
          entireF a b ha hind (vecP a b ha hind v) (u : ℂ) ∂μ =
      ∫ u : ℝ, p.eval (u : ℂ) * nevD a b ha hind (u : ℂ) v ∂μ := by
    refine integral_congr_ae (ae_of_all μ fun u ↦ ?_)
    dsimp only
    rw [nevD_eq_mul_entireF, eval_mul, eval_sub, eval_X, eval_C]
    ring
  change Tendsto (fun n : ℕ ↦ ∫ u : ℝ, (p * (X - C v)).eval (u : ℂ) *
      (∑ k ∈ Finset.range (n + 1),
        vecP a b ha hind v k * aeval (u : ℂ) (orthoPoly a b k)) ∂μ)
    atTop (𝓝 _) at htend
  simp_rw [hlhs_eq] at htend
  rw [hrhs_eq] at htend
  have hconst : ∀ᶠ n : ℕ in atTop, ∫ u : ℝ, p.eval (u : ℂ) * nevDn a b n (u : ℂ) v ∂μ = 0 :=
    eventually_atTop.mpr ⟨p.natDegree + 1, fun n hn ↦ hzero_n n hn⟩
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))

private lemma ae_zero_of_memLp_of_integral_poly_eq_zero {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) {f : ℝ → ℂ}
    (hf : MemLp f 2 (nExtremalMeasure a b ha hind t))
    (horth : ∀ k : ℕ,
      ∫ u : ℝ, (((orthoPoly a b k).eval u : ℝ) : ℂ) * f u
        ∂(nExtremalMeasure a b ha hind t) = 0) :
    f =ᵐ[nExtremalMeasure a b ha hind t] 0 := by
  let μ := nExtremalMeasure a b ha hind t
  have hμ := nExtremalMeasure_mem_momentSet a b ha hind t
  let φ : Lp ℂ 2 μ := hf.toLp f
  have hsingle : ∀ k : ℕ,
      ⟪polyIsometry ha hμ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)), φ⟫_ℂ = 0 := fun k ↦ by
    rw [L2.inner_def]
    have hae : (fun u : ℝ ↦
        ⟪(polyIsometry ha hμ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) : ℝ → ℂ) u,
          (φ : ℝ → ℂ) u⟫_ℂ) =ᵐ[μ]
        fun u : ℝ ↦ (((orthoPoly a b k).eval u : ℝ) : ℂ) * f u := by
      filter_upwards [polyIsometry_single_ae ha hμ k, hf.coeFn_toLp] with u hu1 hu2
      rw [hu1, hu2, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    rw [integral_congr_ae hae]
    exact horth k
  let S := Submodule.span ℂ (Set.range fun k : ℕ ↦
    polyIsometry ha hμ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)))
  have hS_orth : φ ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    refine Submodule.span_induction ?_ (inner_zero_left φ)
      (fun u v _ _ ihu ihv ↦ by rw [inner_add_left, ihu, ihv, add_zero])
      (fun c u _ ihu ↦ by rw [inner_smul_left, ihu, mul_zero]) hx
    rintro _ ⟨k, rfl⟩
    exact hsingle k
  have hS_dense : Dense (S : Set (Lp ℂ 2 μ)) :=
    dense_span_orthoPoly_Lp_nExtremalMeasure a b ha hind t
  have hbot : Sᗮ = ⊥ := (dense_iff_orthogonal_eq_bot S).mp hS_dense
  have hφ0 : φ = 0 := by rw [hbot] at hS_orth; exact hS_orth
  have hzero : (φ : ℝ → ℂ) =ᵐ[μ] 0 := hφ0 ▸ Lp.coeFn_zero ℂ 2 μ
  filter_upwards [hf.coeFn_toLp, hzero] with u hu1 hu2
  rw [← hu1, hu2, Pi.zero_apply]

private lemma eq_zero_at_atom_of_ae_zero {μ : Measure ℝ} {f : ℝ → ℂ} (hf : f =ᵐ[μ] 0) {u : ℝ}
    (hu : μ {u} ≠ 0) : f u = 0 := by
  by_contra hfu
  have hnull : μ {x : ℝ | f x ≠ 0} = 0 := ae_iff.mp hf
  have hsub : {u} ⊆ {x : ℝ | f x ≠ 0} := Set.singleton_subset_iff.mpr hfu
  exact hu (measure_mono_null hsub hnull)

/-- **Distinctness of $\mu[v_0]$ and $\mu_s$** (`besz10v2.tex:359, 478`): for every
$v_0 \in \mathbb{R}$, the N-extremal measure $\mu[v_0]$ (where $D(v_0, v_0) = 0$) differs from
the N-extremal measure $\mu_s$ supported by $\{u \in \mathbb{R} \mid B(u, v_0) = 0\}$, because
$B(v_0, v_0) = -1 \ne 0$. -/
theorem paramAt_ne_paramBAt (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) : paramAt a b ha hind v₀ ≠ paramBAt a b ha hind v₀ := by
  intro heq
  have hself : v₀ ∈ (muAt a b ha hind v₀).support := mem_support_muAt_self a b ha hind v₀
  rw [muAt_def, heq, support_nExtremalMeasure_paramBAt_eq] at hself
  dsimp only [Set.mem_ofPred_eq] at hself
  rw [nevB_self] at hself
  exact neg_ne_zero.mpr one_ne_zero hself

/-- **Proposition `thm:1-2` (ii), non-$L^2$ part** (`besz10v2.tex:359, 376`): for every
$v_0 \in \mathbb{R}$ and every N-extremal measure $\mu_t \ne \mu_s$ (where $\mu_s$ is supported
by $\{u \in \mathbb{R} \mid B(u, v_0) = 0\}$), $B(\cdot, v_0) \notin L^2(\mu_t)$. -/
theorem not_memLp_nevB_nExtremalMeasure (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {v₀ : ℝ} {t : Option ℝ} (hne : t ≠ paramBAt a b ha hind v₀) :
    ¬ MemLp (fun u : ℝ ↦ nevB a b ha hind (u : ℂ) (v₀ : ℂ)) 2
      (nExtremalMeasure a b ha hind t) := by
  intro hmem
  have hae : (fun u : ℝ ↦ nevB a b ha hind (u : ℂ) (v₀ : ℂ)) =ᵐ[nExtremalMeasure a b ha hind t]
      0 := by
    refine ae_zero_of_memLp_of_integral_poly_eq_zero ha hind _ hmem fun k ↦ ?_
    have h1 := integral_poly_mul_nevB_eq_zero ha hind (nExtremalMeasure_mem_momentSet a b ha hind t)
      (v₀ : ℂ) ((orthoPoly a b k).map (algebraMap ℝ ℂ))
    have hev : ∀ u : ℝ, ((orthoPoly a b k).map (algebraMap ℝ ℂ)).eval (u : ℂ) =
        (((orthoPoly a b k).eval u : ℝ) : ℂ) := fun u ↦ by
      have hu : (u : ℂ) = algebraMap ℝ ℂ u := rfl
      rw [eval_map, hu, eval₂_hom, Complex.coe_algebraMap]
    simpa only [hev] using h1
  obtain ⟨u, hu⟩ := (infinite_support_nExtremalMeasure a b ha hind t).nonempty
  have hne0 : nExtremalMeasure a b ha hind t {u} ≠ 0 := by
    rw [nExtremalMeasure_singleton a b ha hind t hu]
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact inv_pos.mpr (pow_pos (by linarith [one_le_norm_vecP a b ha hind (u : ℂ)]) 2)
  have hu0 := eq_zero_at_atom_of_ae_zero hae hne0
  have hu_paramB : u ∈ (nExtremalMeasure a b ha hind (paramBAt a b ha hind v₀)).support := by
    rw [support_nExtremalMeasure_paramBAt_eq]; exact hu0
  have hdisj := disjoint_support_nExtremalMeasure (ha := ha) (hind := hind) hne
  exact Set.disjoint_left.mp hdisj hu hu_paramB

/-- **Proposition `thm:1-2` (ii), specialization to $\mu[v_0]$** (`besz10v2.tex:359, 461`): for
every $v_0 \in \mathbb{R}$, $B(\cdot, v_0) \notin L^2(\mu[v_0])$. -/
theorem not_memLp_nevB_muAt (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) :
    ¬ MemLp (fun u : ℝ ↦ nevB a b ha hind (u : ℂ) (v₀ : ℂ)) 2 (muAt a b ha hind v₀) := by
  rw [muAt_def]
  exact not_memLp_nevB_nExtremalMeasure a b ha hind (paramAt_ne_paramBAt a b ha hind v₀)

/-- **Proposition `thm:1-2` (ii), a.e.-zero part** (`besz10v2.tex:359, 376`): $B(\cdot, v_0) = 0$
$\mu_s$-a.e., where $\mu_s$ is the N-extremal measure supported by
$\{u \in \mathbb{R} \mid B(u, v_0) = 0\}$. -/
theorem nevB_ae_zero_paramBAt (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) :
    (fun u : ℝ ↦ nevB a b ha hind (u : ℂ) (v₀ : ℂ)) =ᵐ[
      nExtremalMeasure a b ha hind (paramBAt a b ha hind v₀)] 0 := by
  filter_upwards [Measure.support_mem_ae] with u hu
  rw [support_nExtremalMeasure_paramBAt_eq] at hu
  exact hu

/-- **Proposition `thm:1-2` (ii), $L^2(\mu_s)$ membership** (`besz10v2.tex:359`):
$B(\cdot, v_0) \in L^2(\mu_s)$. -/
theorem memLp_nevB_paramBAt (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) :
    MemLp (fun u : ℝ ↦ nevB a b ha hind (u : ℂ) (v₀ : ℂ)) 2
      (nExtremalMeasure a b ha hind (paramBAt a b ha hind v₀)) :=
  (MemLp.zero (p := 2)
    (μ := nExtremalMeasure a b ha hind (paramBAt a b ha hind v₀))).ae_eq
    (nevB_ae_zero_paramBAt a b ha hind v₀).symm

/-- **Proposition `thm:1-2` (ii), zero-element part** (`besz10v2.tex:359`): $B(\cdot, v_0)$ is
the zero element of $L^2(\mu_s)$. -/
theorem toLp_nevB_paramBAt_eq_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) :
    (memLp_nevB_paramBAt a b ha hind v₀).toLp
      (fun u : ℝ ↦ nevB a b ha hind (u : ℂ) (v₀ : ℂ)) = 0 := by
  apply Lp.ext
  filter_upwards [(memLp_nevB_paramBAt a b ha hind v₀).coeFn_toLp,
    Lp.coeFn_zero ℂ 2 (nExtremalMeasure a b ha hind (paramBAt a b ha hind v₀)),
    nevB_ae_zero_paramBAt a b ha hind v₀] with u h1 h2 h3
  rw [h1, h2]
  exact h3

/-- **Proposition `thm:1-2` (iii), non-$L^2$ part** (`besz10v2.tex:361, 378-379`): for any
N-extremal measure $\mu_t \ne \mu[v_0]$, $D(\cdot, v_0) \notin L^2(\mu_t)$. -/
theorem not_memLp_nevD_nExtremalMeasure (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {v₀ : ℝ} {t : Option ℝ} (hne : t ≠ paramAt a b ha hind v₀) :
    ¬ MemLp (fun u : ℝ ↦ nevD a b ha hind (u : ℂ) (v₀ : ℂ)) 2
      (nExtremalMeasure a b ha hind t) := by
  intro hmem
  have hae : (fun u : ℝ ↦ nevD a b ha hind (u : ℂ) (v₀ : ℂ)) =ᵐ[nExtremalMeasure a b ha hind t]
      0 := by
    refine ae_zero_of_memLp_of_integral_poly_eq_zero ha hind _ hmem fun k ↦ ?_
    have h1 := integral_poly_mul_nevD_eq_zero ha hind (nExtremalMeasure_mem_momentSet a b ha hind t)
      (v₀ : ℂ) ((orthoPoly a b k).map (algebraMap ℝ ℂ))
    have hev : ∀ u : ℝ, ((orthoPoly a b k).map (algebraMap ℝ ℂ)).eval (u : ℂ) =
        (((orthoPoly a b k).eval u : ℝ) : ℂ) := fun u ↦ by
      have hu : (u : ℂ) = algebraMap ℝ ℂ u := rfl
      rw [eval_map, hu, eval₂_hom, Complex.coe_algebraMap]
    simpa only [hev] using h1
  obtain ⟨u, hu⟩ := (infinite_support_nExtremalMeasure a b ha hind t).nonempty
  have hne0 : nExtremalMeasure a b ha hind t {u} ≠ 0 := by
    rw [nExtremalMeasure_singleton a b ha hind t hu]
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact inv_pos.mpr (pow_pos (by linarith [one_le_norm_vecP a b ha hind (u : ℂ)]) 2)
  have hu0 := eq_zero_at_atom_of_ae_zero hae hne0
  have hu_muAt : u ∈ (muAt a b ha hind v₀).support := by
    rw [support_muAt_eq]; exact hu0
  rw [muAt_def] at hu_muAt
  have hdisj := disjoint_support_nExtremalMeasure (ha := ha) (hind := hind) hne
  exact Set.disjoint_left.mp hdisj hu hu_muAt

/-- **Proposition `thm:1-2` (iii), a.e.-zero part** (`besz10v2.tex:361, 379`): $D(\cdot, v_0) = 0$
$\mu[v_0]$-a.e. -/
theorem nevD_ae_zero_muAt (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) :
    (fun u : ℝ ↦ nevD a b ha hind (u : ℂ) (v₀ : ℂ)) =ᵐ[muAt a b ha hind v₀] 0 := by
  filter_upwards [Measure.support_mem_ae] with u hu
  rw [support_muAt_eq] at hu
  exact hu

/-- **Proposition `thm:1-2` (iii), $L^2(\mu[v_0])$ membership** (`besz10v2.tex:361, 379`):
$D(\cdot, v_0) \in L^2(\mu[v_0])$. -/
theorem memLp_nevD_muAt (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) :
    MemLp (fun u : ℝ ↦ nevD a b ha hind (u : ℂ) (v₀ : ℂ)) 2 (muAt a b ha hind v₀) :=
  (MemLp.zero (p := 2) (μ := muAt a b ha hind v₀)).ae_eq (nevD_ae_zero_muAt a b ha hind v₀).symm

/-- **Proposition `thm:1-2` (iii), zero-element part** (`besz10v2.tex:361, 379`): $D(\cdot, v_0)$
is the zero element of $L^2(\mu[v_0])$. -/
theorem toLp_nevD_muAt_eq_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) :
    (memLp_nevD_muAt a b ha hind v₀).toLp
      (fun u : ℝ ↦ nevD a b ha hind (u : ℂ) (v₀ : ℂ)) = 0 := by
  apply Lp.ext
  filter_upwards [(memLp_nevD_muAt a b ha hind v₀).coeFn_toLp,
    Lp.coeFn_zero ℂ 2 (muAt a b ha hind v₀), nevD_ae_zero_muAt a b ha hind v₀] with u h1 h2 h3
  rw [h1, h2]
  exact h3

/-! ### Inner-Product Helpers and Theorem `thm:concrete` (i), (iii) (`besz10v2.tex:221, 450-482`) -/

private lemma inner_vecP_real (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (u : ℝ) (c : ℓ²) :
    ⟪vecP a b ha hind (u : ℂ), c⟫_ℂ = entireF a b ha hind c (u : ℂ) := by
  have hc : conjVec (vecP a b ha hind (u : ℂ)) = vecP a b ha hind (u : ℂ) := by
    rw [conjVec_vecP, Complex.star_def, Complex.conj_ofReal]
  rw [entireF_def]
  conv_rhs => rw [← hc, inner_conjVec_conjVec, RCLike.star_def, inner_conj_symm]

private lemma inner_vecQ_real (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (u : ℝ) (c : ℓ²) :
    ⟪vecQ a b ha hind (u : ℂ), c⟫_ℂ = entireG a b ha hind c (u : ℂ) := by
  have hc : conjVec (vecQ a b ha hind (u : ℂ)) = vecQ a b ha hind (u : ℂ) := by
    rw [conjVec_vecQ, Complex.star_def, Complex.conj_ofReal]
  rw [entireG_def]
  conv_rhs => rw [← hc, inner_conjVec_conjVec, RCLike.star_def, inner_conj_symm]

private lemma star_nevB_real (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (u v : ℝ) : star (nevB a b ha hind (u : ℂ) (v : ℂ)) = nevB a b ha hind (u : ℂ) (v : ℂ) := by
  rw [Complex.star_def, Complex.conj_eq_iff_im]
  exact nevB_real_im a b ha hind u v

private lemma star_nevD_real (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (u v : ℝ) : star (nevD a b ha hind (u : ℂ) (v : ℂ)) = nevD a b ha hind (u : ℂ) (v : ℂ) := by
  rw [Complex.star_def, Complex.conj_eq_iff_im]
  exact nevD_real_im a b ha hind u v

/-- **Theorem `thm:concrete` (i)** (`besz10v2.tex:221, 452-461`): for every $v_0 \in \mathbb{R}$,
$P(v_0)$ is dense in $\ell^2$. -/
theorem dense_subspaceP_at (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) : Dense (subspaceP_at a b ha hind v₀ : Set ℓ²) := by
  rw [dense_iff_orthogonal_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [Submodule.mem_orthogonal] at hc
  have hFc : ∀ u ∈ (muAt a b ha hind v₀).support,
      entireF a b ha hind c (u : ℂ) +
        nevB a b ha hind (u : ℂ) (v₀ : ℂ) * entireF a b ha hind c (v₀ : ℂ) = 0 := fun u hu ↦ by
    by_cases huv : u = v₀
    · subst huv; simp
    · rw [support_muAt_eq] at hu
      dsimp only [Set.mem_ofPred_eq] at hu
      have hmem : vecP a b ha hind (u : ℂ) +
          nevB a b ha hind (u : ℂ) (v₀ : ℂ) • vecP a b ha hind (v₀ : ℂ) ∈
          subspaceP_at a b ha hind v₀ := by
        rw [subspaceP_at_def]
        exact Submodule.subset_span ⟨u, hu, huv, rfl⟩
      have h0 := hc _ hmem
      rwa [inner_add_left, inner_smul_left, inner_vecP_real, inner_vecP_real,
        ← RCLike.star_def, star_nevB_real] at h0
  have hFv₀ : entireF a b ha hind c (v₀ : ℂ) = 0 := by
    by_contra hne0
    have hB_ae : (fun u : ℝ ↦ nevB a b ha hind (u : ℂ) (v₀ : ℂ)) =ᵐ[muAt a b ha hind v₀]
        fun u : ℝ ↦ -(entireF a b ha hind c (u : ℂ) / entireF a b ha hind c (v₀ : ℂ)) := by
      filter_upwards [Measure.support_mem_ae] with u hu
      have h := hFc u hu
      rw [← neg_div]
      exact (eq_div_iff hne0).mpr (eq_neg_of_add_eq_zero_right h)
    have hL2 : MemLp
        (fun u : ℝ ↦ -(entireF a b ha hind c (u : ℂ) / entireF a b ha hind c (v₀ : ℂ)))
        2 (muAt a b ha hind v₀) := by
      have hF := memLp_entireF_of_mem_momentSet ha hind (muAt_mem_momentSet a b ha hind v₀) c
      exact (hF.const_mul (-(entireF a b ha hind c (v₀ : ℂ))⁻¹)).ae_eq
        (EventuallyEq.of_eq (by ext u; ring))
    exact not_memLp_nevB_muAt a b ha hind v₀ (hL2.ae_eq hB_ae.symm)
  have hzero : ∀ u ∈ (muAt a b ha hind v₀).support, entireF a b ha hind c (u : ℂ) = 0 :=
    fun u hu ↦ by simpa [hFv₀] using hFc u hu
  exact eq_zero_of_entireF_eq_zero_on_support ha hind (muAt_mem_momentSet a b ha hind v₀) hzero

/-- **Theorem `thm:concrete` (i), ambient subspace**: $P$ is dense in $\ell^2$. -/
theorem dense_subspaceP (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Dense (subspaceP a b ha hind : Set ℓ²) :=
  (dense_subspaceP_at a b ha hind 0).mono (subspaceP_at_le_subspaceP a b ha hind 0)

private lemma muAt_zero_eq (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    muAt a b ha hind 0 = nExtremalMeasure a b ha hind none := by
  rw [muAt_def, paramAt_of_nevD1_eq_zero (by simp)]

/-- **Theorem `thm:concrete` (iii)** (`besz10v2.tex:221, 468-478`): for every $v_0 \in \mathbb{R}$,
$M(v_0)$ is dense in $\ell^2$. -/
theorem dense_subspaceM_at (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) : Dense (subspaceM_at a b ha hind v₀ : Set ℓ²) := by
  rw [dense_iff_orthogonal_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [Submodule.mem_orthogonal] at hc
  let t₀ := paramBAt a b ha hind v₀
  let μ := nExtremalMeasure a b ha hind t₀
  have hμ_mem : μ ∈ momentSet a b := nExtremalMeasure_mem_momentSet a b ha hind t₀
  have hFc : ∀ u ∈ μ.support,
      entireF a b ha hind c (u : ℂ) -
        nevD a b ha hind (u : ℂ) (v₀ : ℂ) * entireG a b ha hind c (v₀ : ℂ) = 0 := fun u hu ↦ by
    have hB : nevB a b ha hind (u : ℂ) (v₀ : ℂ) = 0 := by
      have hsupp := support_nExtremalMeasure_paramBAt_eq a b ha hind v₀
      change u ∈ (nExtremalMeasure a b ha hind (paramBAt a b ha hind v₀)).support at hu
      rw [hsupp] at hu
      exact hu
    have hmem : vecP a b ha hind (u : ℂ) -
        nevD a b ha hind (u : ℂ) (v₀ : ℂ) • vecQ a b ha hind (v₀ : ℂ) ∈
        subspaceM_at a b ha hind v₀ := by
      rw [subspaceM_at_def]
      exact Submodule.subset_span ⟨u, hB, rfl⟩
    have h0 := hc _ hmem
    rwa [inner_sub_left, inner_smul_left, inner_vecP_real, inner_vecQ_real,
      ← RCLike.star_def, star_nevD_real] at h0
  have hGv₀ : entireG a b ha hind c (v₀ : ℂ) = 0 := by
    by_contra hne0
    by_cases hC : nevC1 a b ha hind (v₀ : ℂ) = 0
    · have ht₀ : t₀ = none := paramBAt_of_nevC1_eq_zero hC
      have hDv₀ : nevD1 a b ha hind (v₀ : ℂ) ≠ 0 := by
        intro h0
        have hdet := nevA1_mul_nevD1_sub_nevB1_mul_nevC1 a b ha hind (v₀ : ℂ)
        rw [hC, h0, mul_zero, mul_zero, sub_zero] at hdet
        exact zero_ne_one hdet
      have hμ_eq : μ = muAt a b ha hind 0 := by
        dsimp only [μ]; rw [ht₀, ← muAt_zero_eq]
      have hB_ae : (fun u : ℝ ↦ nevB a b ha hind (u : ℂ) (0 : ℂ)) =ᵐ[muAt a b ha hind 0]
          fun u : ℝ ↦
            entireF a b ha hind c (u : ℂ) /
              (nevD1 a b ha hind (v₀ : ℂ) * entireG a b ha hind c (v₀ : ℂ)) := by
        filter_upwards [Measure.support_mem_ae] with u hu
        have hu' : u ∈ μ.support := hμ_eq ▸ hu
        have hDu : nevD1 a b ha hind (u : ℂ) = 0 := by
          have hs := hu
          rw [muAt_zero_eq, support_nExtremalMeasure_eq_zeroSet] at hs
          simpa only [Set.mem_ofPred_eq, extCharFn_none] using hs
        have hDuv : nevD a b ha hind (u : ℂ) (v₀ : ℂ) =
            nevB1 a b ha hind (u : ℂ) * nevD1 a b ha hind (v₀ : ℂ) := by
          rw [nevD_eq_nevB1_mul_nevD1_sub, hDu, zero_mul, sub_zero]
        have hF := hFc u hu'
        rw [hDuv] at hF
        have hden : nevD1 a b ha hind (v₀ : ℂ) * entireG a b ha hind c (v₀ : ℂ) ≠ 0 :=
          mul_ne_zero hDv₀ hne0
        rw [← nevB1_def]
        exact eq_div_of_mul_eq hden (by linear_combination -hF)
      have hL2 : MemLp (fun u : ℝ ↦ entireF a b ha hind c (u : ℂ) /
          (nevD1 a b ha hind (v₀ : ℂ) * entireG a b ha hind c (v₀ : ℂ)))
          2 (muAt a b ha hind 0) :=
        ((memLp_entireF_of_mem_momentSet ha hind (muAt_mem_momentSet a b ha hind 0) c).const_mul
          (nevD1 a b ha hind (v₀ : ℂ) * entireG a b ha hind c (v₀ : ℂ))⁻¹).ae_eq
          (EventuallyEq.of_eq (by ext u; ring))
      exact not_memLp_nevB_muAt a b ha hind 0 (hL2.ae_eq hB_ae.symm)
    · let r : ℝ := -((nevA1 a b ha hind (v₀ : ℂ) / nevC1 a b ha hind (v₀ : ℂ)).re)
      have ht₀ : t₀ = some r := paramBAt_of_nevC1_ne_zero hC
      have hA_im : (nevA1 a b ha hind (v₀ : ℂ)).im = 0 := nevA1_real_im a b ha hind v₀
      have hC_im : (nevC1 a b ha hind (v₀ : ℂ)).im = 0 := nevC1_real_im a b ha hind v₀
      have hdiv_im : (nevA1 a b ha hind (v₀ : ℂ) / nevC1 a b ha hind (v₀ : ℂ)).im = 0 := by
        rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.inv_re, hA_im, hC_im]
        ring
      have hr_eq : (r : ℂ) = -(nevA1 a b ha hind (v₀ : ℂ) / nevC1 a b ha hind (v₀ : ℂ)) := by
        dsimp only [r]; rw [Complex.ofReal_neg]
        exact congrArg Neg.neg (Complex.ext rfl hdiv_im.symm)
      have hD_ae : (fun u : ℝ ↦ nevD a b ha hind (u : ℂ) (0 : ℂ)) =ᵐ[μ]
          fun u : ℝ ↦
            (nevC1 a b ha hind (v₀ : ℂ) / entireG a b ha hind c (v₀ : ℂ)) *
              entireF a b ha hind c (u : ℂ) := by
        filter_upwards [Measure.support_mem_ae] with u hu
        have hs := hu
        dsimp only [μ] at hs
        rw [ht₀, support_nExtremalMeasure_eq_zeroSet] at hs
        dsimp only [Set.mem_ofPred_eq] at hs
        rw [extCharFn_some] at hs
        have hBu : nevB1 a b ha hind (u : ℂ) =
            (nevA1 a b ha hind (v₀ : ℂ) / nevC1 a b ha hind (v₀ : ℂ)) *
              nevD1 a b ha hind (u : ℂ) := by
          rw [hr_eq] at hs
          linear_combination hs
        have hdet := nevA1_mul_nevD1_sub_nevB1_mul_nevC1 a b ha hind (v₀ : ℂ)
        have hDuv : nevD a b ha hind (u : ℂ) (v₀ : ℂ) =
            nevD1 a b ha hind (u : ℂ) / nevC1 a b ha hind (v₀ : ℂ) := by
          rw [nevD_eq_nevB1_mul_nevD1_sub, hBu]
          field_simp [hC]
          linear_combination (norm := ring) nevD1 a b ha hind (u : ℂ) * hdet
        have hF := hFc u hu
        rw [hDuv] at hF
        have hD1G : nevD1 a b ha hind (u : ℂ) * entireG a b ha hind c (v₀ : ℂ) =
            nevC1 a b ha hind (v₀ : ℂ) * entireF a b ha hind c (u : ℂ) := by
          field_simp [hC] at hF
          linear_combination -hF
        rw [← nevD1_def]
        field_simp [hne0]
        linear_combination hD1G
      have hL2 : MemLp (fun u : ℝ ↦
          (nevC1 a b ha hind (v₀ : ℂ) / entireG a b ha hind c (v₀ : ℂ)) *
            entireF a b ha hind c (u : ℂ)) 2 μ :=
        (memLp_entireF_of_mem_momentSet ha hind hμ_mem c).const_mul _
      have hne_p : t₀ ≠ paramAt a b ha hind 0 := by
        rw [ht₀, paramAt_of_nevD1_eq_zero (by simp)]
        exact Option.some_ne_none r
      exact not_memLp_nevD_nExtremalMeasure a b ha hind hne_p (hL2.ae_eq hD_ae.symm)
  have hzero : ∀ u ∈ μ.support, entireF a b ha hind c (u : ℂ) = 0 := fun u hu ↦ by
    simpa [hGv₀] using hFc u hu
  exact eq_zero_of_entireF_eq_zero_on_support ha hind hμ_mem hzero

/-- **Theorem `thm:concrete` (iii), ambient subspace**: $M$ is dense in $\ell^2$. -/
theorem dense_subspaceM (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Dense (subspaceM a b ha hind : Set ℓ²) :=
  (dense_subspaceM_at a b ha hind 0).mono (subspaceM_at_le_subspaceM a b ha hind 0)

/-! ### Remark `thm:optimal1` for $P(v_0)$ (`besz10v2.tex:224-230, 463`) -/

/-- **Proposition `thm:ONB` (orthogonality for $\mu[v_0]$)**: distinct points $u_1 \ne u_2$ in
$\mathrm{supp}(\mu[v_0])$ yield orthogonal vectors $\mathfrak{p}_{u_1} \perp \mathfrak{p}_{u_2}$ in
$\ell^2$ (`besz10v2.tex:321-334`). -/
theorem inner_vecP_vecP_eq_zero_of_mem_support_muAt {a b : ℕ → ℝ} {ha : ∀ n, 0 < a n}
    {hind : IsIndeterminate a b} {v₀ u₁ u₂ : ℝ} (hu₁ : u₁ ∈ (muAt a b ha hind v₀).support)
    (hu₂ : u₂ ∈ (muAt a b ha hind v₀).support) (hne : u₁ ≠ u₂) :
    ⟪vecP a b ha hind (u₁ : ℂ), vecP a b ha hind (u₂ : ℂ)⟫_ℂ = 0 := by
  rw [support_muAt_eq] at hu₁ hu₂
  dsimp only [Set.mem_ofPred_eq] at hu₁ hu₂
  rw [inner_vecP_vecP_of_real_ne a b ha hind hne, nevD_comp a b ha hind (u₁ : ℂ) (v₀ : ℂ) (u₂ : ℂ)]
  have hu₂' : nevD a b ha hind (v₀ : ℂ) (u₂ : ℂ) = 0 := by rw [nevD_swap, hu₂, neg_zero]
  rw [hu₁, hu₂']
  simp

/-- **Remark `thm:optimal1` for $P(v_0)$** (`besz10v2.tex:224-230, 463`): removing any vector
corresponding to $u_1 \in \mathrm{supp}(\mu[v_0]) \setminus \{v_0\}$ destroys density in $\ell^2$
(because $\mathfrak{p}_{u_1}$ is nonzero and orthogonal to the remaining span). -/
theorem not_dense_subspaceP_at_drop (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) {u₁ : ℝ} (hu₁ : u₁ ∈ (muAt a b ha hind v₀).support) (hne : u₁ ≠ v₀) :
    ¬ Dense ((Submodule.span ℂ {w : ℓ² | ∃ u : ℝ,
        nevD a b ha hind (u : ℂ) (v₀ : ℂ) = 0 ∧ u ≠ u₁ ∧
        w = vecP a b ha hind (u : ℂ) +
          nevB a b ha hind (u : ℂ) (v₀ : ℂ) • vecP a b ha hind (v₀ : ℂ)} : Submodule ℂ ℓ²) :
        Set ℓ²) := by
  let S := Submodule.span ℂ {w : ℓ² | ∃ u : ℝ,
    nevD a b ha hind (u : ℂ) (v₀ : ℂ) = 0 ∧ u ≠ u₁ ∧
    w = vecP a b ha hind (u : ℂ) +
      nevB a b ha hind (u : ℂ) (v₀ : ℂ) • vecP a b ha hind (v₀ : ℂ)}
  have hv₀ : v₀ ∈ (muAt a b ha hind v₀).support := mem_support_muAt_self a b ha hind v₀
  have horth : vecP a b ha hind (u₁ : ℂ) ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro w hw
    refine Submodule.span_induction ?_ (inner_zero_left _)
      (fun x y _ _ ihx ihy ↦ by rw [inner_add_left, ihx, ihy, add_zero])
      (fun c x _ ihx ↦ by rw [inner_smul_left, ihx, mul_zero]) hw
    rintro _ ⟨u, huD, hu_ne, rfl⟩
    have hu_supp : u ∈ (muAt a b ha hind v₀).support := by rw [support_muAt_eq]; exact huD
    have h1 : ⟪vecP a b ha hind (u : ℂ), vecP a b ha hind (u₁ : ℂ)⟫_ℂ = 0 :=
      inner_vecP_vecP_eq_zero_of_mem_support_muAt hu_supp hu₁ hu_ne
    have h2 : ⟪vecP a b ha hind (v₀ : ℂ), vecP a b ha hind (u₁ : ℂ)⟫_ℂ = 0 :=
      inner_vecP_vecP_eq_zero_of_mem_support_muAt hv₀ hu₁ hne.symm
    rw [inner_add_left, inner_smul_left, h1, h2, mul_zero, add_zero]
  intro hdense
  have hbot : Sᗮ = ⊥ := (dense_iff_orthogonal_eq_bot S).mp hdense
  rw [hbot] at horth
  exact vecP_ne_zero a b ha hind (u₁ : ℂ) horth

/-! ### Proposition `thm:ONB` and Lemma `thm:Hilbert` (`besz10v2.tex:321-348, 403-461`) -/

/-- **Proposition `thm:ONB`** (for $\mu[v_0]$, `besz10v2.tex:321-348`): normalized orthonormal
basis $\tilde{\mathfrak{p}}_u = \mathfrak{p}_u / \|\mathfrak{p}_u\|$ indexed by
$u \in \mathrm{supp}(\mu[v_0])$. -/
def hilbertBasisVecP (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (v₀ : ℝ) :
    HilbertBasis (muAt a b ha hind v₀).support ℂ ℓ² :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun u : (muAt a b ha hind v₀).support ↦
      ((‖vecP a b ha hind (u : ℂ)‖⁻¹ : ℝ) : ℂ) • vecP a b ha hind (u : ℂ))
    (orthonormal_iff_ite.mpr fun u₁ u₂ ↦ by
      by_cases h : u₁ = u₂
      · subst h
        have hpos : 0 < ‖vecP a b ha hind (u₁ : ℂ)‖ := by
          linarith [one_le_norm_vecP a b ha hind (u₁ : ℂ)]
        rw [ite_eq_left rfl, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
          Complex.conj_ofReal]
        have hne : (‖vecP a b ha hind (u₁ : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        simp only [Complex.coe_algebraMap, Complex.ofReal_inv]
        field_simp [hne]
      · have hne : (u₁ : ℝ) ≠ u₂ := Subtype.coe_ne_coe.mpr h
        have h0 := inner_vecP_vecP_eq_zero_of_mem_support_muAt u₁.2 u₂.2 hne
        simp [h, inner_smul_left, inner_smul_right, h0])
    (by
      rw [Submodule.eq_bot_iff]
      intro c hc
      rw [Submodule.mem_orthogonal] at hc
      have hzero : ∀ u ∈ (muAt a b ha hind v₀).support,
          entireF a b ha hind c (u : ℂ) = 0 := fun u hu ↦ by
        let us : (muAt a b ha hind v₀).support := ⟨u, hu⟩
        have hmem := hc _ (Submodule.subset_span ⟨us, rfl⟩)
        rw [inner_smul_left, Complex.conj_ofReal, inner_vecP_real] at hmem
        have hpos : ((‖vecP a b ha hind (us.1 : ℂ)‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr
            (inv_ne_zero (by linarith [one_le_norm_vecP a b ha hind (us.1 : ℂ)]))
        exact (mul_eq_zero.mp hmem).resolve_left hpos
      exact eq_zero_of_entireF_eq_zero_on_support ha hind (muAt_mem_momentSet a b ha hind v₀) hzero)

lemma hilbertBasisVecP_apply (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) (u : (muAt a b ha hind v₀).support) :
    hilbertBasisVecP a b ha hind v₀ u =
      ((‖vecP a b ha hind (u : ℂ)‖⁻¹ : ℝ) : ℂ) • vecP a b ha hind (u : ℂ) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) u

private lemma summable_iff_summable_ne {ι : Type*} (i₀ : ι) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    Summable f ↔ Summable (fun i : {i : ι // i ≠ i₀} ↦ f i.1) := by
  classical
  constructor
  · exact fun h ↦ h.comp_injective Subtype.val_injective
  · intro h
    refine summable_of_sum_le hf (c := f i₀ + ∑' i : {i : ι // i ≠ i₀}, f i.1) fun s ↦ ?_
    let emb : {i : ι // i ∈ s.erase i₀} ↪ {i : ι // i ≠ i₀} :=
      ⟨fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩,
        fun _ _ hxy ↦ Subtype.ext (congrArg (Subtype.val : {i : ι // i ≠ i₀} → ι) hxy)⟩
    let s' : Finset {i : ι // i ≠ i₀} := (s.erase i₀).attach.map emb
    have hsplit : ∑ i ∈ s, f i ≤ f i₀ + ∑ i ∈ s.erase i₀, f i := by
      by_cases hi₀ : i₀ ∈ s
      · rw [Finset.add_sum_erase s f hi₀]
      · rw [Finset.erase_eq_of_notMem hi₀]; linarith [hf i₀]
    have hs'_eq : ∑ i ∈ s.erase i₀, f i = ∑ x ∈ s', f x.1 := by
      dsimp only [s']
      rw [Finset.sum_map]
      exact (Finset.sum_attach (s.erase i₀) f).symm
    calc ∑ i ∈ s, f i ≤ f i₀ + ∑ x ∈ s', f x.1 := by linarith [hsplit, hs'_eq]
      _ ≤ f i₀ + ∑' i : {i : ι // i ≠ i₀}, f i.1 :=
          add_le_add le_rfl (h.sum_le_tsum s' fun i _ ↦ hf i.1)

/-- **Lemma `thm:Hilbert` ($\xi = x_1$ special case)** (`besz10v2.tex:403-448`): if
$(b_i)_{i \in \iota}$ is an orthonormal basis of a complex Hilbert space $\mathcal{H}$ with
distinguished index $i_0 \in \iota$, then $\mathrm{span}\{b_i + c_i b_{i_0} \mid i \ne i_0\}$ is
dense in $\mathcal{H}$ if and only if $\sum_{i \ne i_0} \|c_i\|^2 = \infty$ (i.e., `¬ Summable`).
The general $\xi$ and $n \ge 3$ statements of Lemma `thm:Hilbert` live in
`HilbertOptimality.lean`. -/
theorem dense_span_hilbertBasis_add_smul_iff {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) (i₀ : ι) (c : ι → ℂ) :
    Dense ((Submodule.span ℂ
        {w : H | ∃ i : ι, i ≠ i₀ ∧ w = b i + c i • b i₀} : Submodule ℂ H) : Set H) ↔
      ¬ Summable (fun i : {i : ι // i ≠ i₀} ↦ ‖c i.1‖ ^ 2) := by
  classical
  let S := Submodule.span ℂ {w : H | ∃ i : ι, i ≠ i₀ ∧ w = b i + c i • b i₀}
  rw [dense_iff_orthogonal_eq_bot S]
  constructor
  · intro hbot hsum
    let α : ι → ℂ := fun i ↦ if i = i₀ then (-1 : ℂ) else star (c i)
    have hα_sum : Summable (fun i : ι ↦ ‖α i‖ ^ 2) := by
      rw [summable_iff_summable_ne i₀ fun _ ↦ sq_nonneg _]
      refine hsum.congr fun i ↦ ?_
      simp [α, i.2]
    have hα_mem : Memℓp α 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hα_sum
    let y : H := b.repr.symm ⟨α, hα_mem⟩
    have hy_orth : y ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      refine Submodule.span_induction ?_ (inner_zero_left y)
        (fun u v _ _ ihu ihv ↦ by rw [inner_add_left, ihu, ihv, add_zero])
        (fun γ u _ ihu ↦ by rw [inner_smul_left, ihu, mul_zero]) hw
      rintro _ ⟨i, hi, rfl⟩
      have hrep : ∀ j : ι, ⟪b j, y⟫_ℂ = α j := fun j ↦ by
        rw [← b.repr_apply_apply]
        exact congrArg (fun g : lp (fun _ : ι ↦ ℂ) 2 ↦ g j) (b.repr.apply_symm_apply ⟨α, hα_mem⟩)
      rw [inner_add_left, inner_smul_left, hrep i, hrep i₀]
      simp [α, hi, RCLike.star_def]
    rw [hbot, Submodule.mem_bot] at hy_orth
    have hyi₀ : ⟪b i₀, y⟫_ℂ = 0 := by rw [hy_orth, inner_zero_right]
    have hrep0 : ⟪b i₀, y⟫_ℂ = α i₀ := by
      rw [← b.repr_apply_apply]
      exact congrArg (fun g : lp (fun _ : ι ↦ ℂ) 2 ↦ g i₀) (b.repr.apply_symm_apply ⟨α, hα_mem⟩)
    rw [hrep0] at hyi₀
    simp [α] at hyi₀
  · intro hnsum
    rw [Submodule.eq_bot_iff]
    intro y hy
    rw [Submodule.mem_orthogonal] at hy
    by_contra hy0
    have hy_i₀ : b.repr y i₀ ≠ 0 := by
      intro h0
      apply hy0
      apply b.repr.injective
      ext i
      rw [map_zero, lp.coeFn_zero, Pi.zero_apply]
      by_cases hi : i = i₀
      · subst hi; exact h0
      · have hmem := hy _ (Submodule.subset_span ⟨i, hi, rfl⟩)
        rw [inner_add_left, inner_smul_left, ← b.repr_apply_apply, ← b.repr_apply_apply, h0,
          mul_zero, add_zero] at hmem
        exact hmem
    have hrel : ∀ i : ι, i ≠ i₀ →
        ‖b.repr y i‖ ^ 2 = ‖c i‖ ^ 2 * ‖b.repr y i₀‖ ^ 2 := fun i hi ↦ by
      have hmem := hy _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      rw [inner_add_left, inner_smul_left, ← b.repr_apply_apply, ← b.repr_apply_apply] at hmem
      have hbi : b.repr y i = -(star (c i) * b.repr y i₀) :=
        eq_neg_of_add_eq_zero_left hmem
      rw [hbi, norm_neg, norm_mul, norm_star, mul_pow]
    have hby_sum : Summable (fun i : {i : ι // i ≠ i₀} ↦ ‖b.repr y i.1‖ ^ 2) := by
      have h2 : Memℓp (b.repr y) 2 := lp.memℓp (b.repr y)
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at h2
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
      exact h2.comp_injective Subtype.val_injective
    have hc_sum : Summable (fun i : {i : ι // i ≠ i₀} ↦ ‖c i.1‖ ^ 2) := by
      have hnorm0 : ‖b.repr y i₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy_i₀)
      have hcongr : (fun i : {i : ι // i ≠ i₀} ↦ ‖c i.1‖ ^ 2) =
          fun i ↦ (‖b.repr y i₀‖ ^ 2)⁻¹ * ‖b.repr y i.1‖ ^ 2 := by
        ext i; rw [hrel i.1 i.2]; field_simp [hnorm0]
      rw [hcongr]
      exact hby_sum.mul_left _
    exact hnsum hc_sum

/-- **Lemma `thm:Hilbert` ($\xi = x_1$ special case, sequence version)**
(`besz10v2.tex:403-448`): for an orthonormal basis $(x_n)_{n \ge 0}$ and complex numbers
$(c_n)_{n \ge 1}$, $\mathrm{span}\{x_n + c_n x_0 \mid n \ge 1\}$ is dense in $\mathcal{H}$ iff
$\sum_{n=1}^\infty \|c_n\|^2$ diverges. -/
theorem dense_span_hilbertBasis_nat_add_smul_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (x : HilbertBasis ℕ ℂ H) (c : ℕ → ℂ) :
    Dense ((Submodule.span ℂ
        {w : H | ∃ n : ℕ, 1 ≤ n ∧ w = x n + c n • x 0} : Submodule ℂ H) : Set H) ↔
      ¬ Summable (fun n : ℕ ↦ ‖c (n + 1)‖ ^ 2) := by
  have hS : {w : H | ∃ n : ℕ, 1 ≤ n ∧ w = x n + c n • x 0} =
      {w : H | ∃ n : ℕ, n ≠ 0 ∧ w = x n + c n • x 0} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨n, hn, rfl⟩ <;> exact ⟨n, by omega, rfl⟩
  rw [hS, dense_span_hilbertBasis_add_smul_iff x 0 c]
  let e : ℕ ≃ {n : ℕ // n ≠ 0} :=
    { toFun := fun n ↦ ⟨n + 1, Nat.succ_ne_zero n⟩
      invFun := fun n ↦ n.1 - 1
      left_inv := fun n ↦ Nat.succ_sub_one n
      right_inv := fun ⟨n, hn⟩ ↦ Subtype.ext (Nat.succ_pred_eq_of_ne_zero hn) }
  rw [not_congr]
  exact e.summable_iff.symm

/-- **Proof of Theorem `thm:concrete` (i)** via `hilbertBasisVecP` (Proposition `thm:ONB`),
Lemma `thm:Hilbert`, and Proposition `thm:1-2` (ii) (`besz10v2.tex:452-461`). -/
theorem dense_subspaceP_at_of_lemma (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) : Dense (subspaceP_at a b ha hind v₀ : Set ℓ²) := by
  let S := (muAt a b ha hind v₀).support
  let i₀ : S := ⟨v₀, mem_support_muAt_self a b ha hind v₀⟩
  let c : S → ℂ := fun u ↦
    nevB a b ha hind (u.1 : ℂ) (v₀ : ℂ) *
      ((‖vecP a b ha hind (v₀ : ℂ)‖ / ‖vecP a b ha hind (u.1 : ℂ)‖ : ℝ) : ℂ)
  have hspan_eq : Submodule.span ℂ
      {w : ℓ² | ∃ u : S, u ≠ i₀ ∧
        w = hilbertBasisVecP a b ha hind v₀ u + c u • hilbertBasisVecP a b ha hind v₀ i₀} =
      subspaceP_at a b ha hind v₀ := by
    rw [subspaceP_at_def]
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [hilbertBasisVecP_apply, hilbertBasisVecP_apply]
      have hnorm_u : (‖vecP a b ha hind (u.1 : ℂ)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by linarith [one_le_norm_vecP a b ha hind (u.1 : ℂ)])
      have hnorm_v : (‖vecP a b ha hind (v₀ : ℂ)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by linarith [one_le_norm_vecP a b ha hind (v₀ : ℂ)])
      have hvec : ((‖vecP a b ha hind (u.1 : ℂ)‖⁻¹ : ℝ) : ℂ) • vecP a b ha hind (u.1 : ℂ) +
          c u • (((‖vecP a b ha hind (v₀ : ℂ)‖⁻¹ : ℝ) : ℂ) • vecP a b ha hind (v₀ : ℂ)) =
          ((‖vecP a b ha hind (u.1 : ℂ)‖⁻¹ : ℝ) : ℂ) •
            (vecP a b ha hind (u.1 : ℂ) +
              nevB a b ha hind (u.1 : ℂ) (v₀ : ℂ) • vecP a b ha hind (v₀ : ℂ)) := by
        dsimp only [c, i₀]
        rw [smul_add, smul_smul, smul_smul]
        congr 2
        push_cast
        field_simp [hnorm_u, hnorm_v]
      rw [hvec]
      have huD : nevD a b ha hind (u.1 : ℂ) (v₀ : ℂ) = 0 := by
        have hu' : u.1 ∈ (muAt a b ha hind v₀).support := u.2
        rw [support_muAt_eq] at hu'
        exact hu'
      have hune : u.1 ≠ v₀ := fun h ↦ hu (Subtype.ext h)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u.1, huD, hune, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, huD, hune, rfl⟩
      have hu_supp : u ∈ S := by dsimp only [S]; rw [support_muAt_eq]; exact huD
      let us : S := ⟨u, hu_supp⟩
      have hus : us ≠ i₀ := fun h ↦ hune (congrArg Subtype.val h)
      have hmem : hilbertBasisVecP a b ha hind v₀ us +
          c us • hilbertBasisVecP a b ha hind v₀ i₀ ∈ Submodule.span ℂ
          {w : ℓ² | ∃ u : S, u ≠ i₀ ∧
            w = hilbertBasisVecP a b ha hind v₀ u + c u • hilbertBasisVecP a b ha hind v₀ i₀} :=
        Submodule.subset_span ⟨us, hus, rfl⟩
      have hnorm_u : (‖vecP a b ha hind (u : ℂ)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by linarith [one_le_norm_vecP a b ha hind (u : ℂ)])
      have hnorm_v : (‖vecP a b ha hind (v₀ : ℂ)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by linarith [one_le_norm_vecP a b ha hind (v₀ : ℂ)])
      have hvec : (‖vecP a b ha hind (u : ℂ)‖ : ℂ) •
          (hilbertBasisVecP a b ha hind v₀ us + c us • hilbertBasisVecP a b ha hind v₀ i₀) =
          vecP a b ha hind (u : ℂ) +
            nevB a b ha hind (u : ℂ) (v₀ : ℂ) • vecP a b ha hind (v₀ : ℂ) := by
        rw [hilbertBasisVecP_apply, hilbertBasisVecP_apply, smul_add, smul_smul, smul_smul,
          smul_smul]
        dsimp only [c, us, i₀]
        push_cast
        rw [mul_inv_cancel₀ hnorm_u, one_smul]
        congr 2
        field_simp [hnorm_u, hnorm_v]
      rw [← hvec]
      exact Submodule.smul_mem _ _ hmem
  rw [← hspan_eq, dense_span_hilbertBasis_add_smul_iff (hilbertBasisVecP a b ha hind v₀) i₀ c]
  intro hsum
  have hnorm_v_pos : 0 < ‖vecP a b ha hind (v₀ : ℂ)‖ := by
    linarith [one_le_norm_vecP a b ha hind (v₀ : ℂ)]
  have hsumm_S : Summable (fun u : S ↦
      (muAt a b ha hind v₀).real {u.1} * ‖nevB a b ha hind (u.1 : ℂ) (v₀ : ℂ)‖ ^ 2) := by
    have hsub : Summable (fun u : {u : S // u ≠ i₀} ↦
        (muAt a b ha hind v₀).real {u.1.1} * ‖nevB a b ha hind (u.1.1 : ℂ) (v₀ : ℂ)‖ ^ 2) := by
      have heq : (fun u : {u : S // u ≠ i₀} ↦
          (muAt a b ha hind v₀).real {u.1.1} * ‖nevB a b ha hind (u.1.1 : ℂ) (v₀ : ℂ)‖ ^ 2) =
          fun u ↦ (‖vecP a b ha hind (v₀ : ℂ)‖ ^ 2)⁻¹ * ‖c u.1‖ ^ 2 := by
        ext u
        rw [muAt_real_singleton a b ha hind v₀ u.1.2]
        dsimp only [c]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (norm_nonneg _)
          (norm_nonneg _)), mul_pow, div_pow]
        have hu0 : ‖vecP a b ha hind (u.1.1 : ℂ)‖ ≠ 0 := by
          linarith [one_le_norm_vecP a b ha hind (u.1.1 : ℂ)]
        field_simp [hnorm_v_pos.ne', hu0]
      rw [heq]
      exact hsum.mul_left _
    exact (summable_iff_summable_ne i₀ fun _ ↦
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).mpr hsub
  have hμ_eq : muAt a b ha hind v₀ = Measure.sum fun u : S ↦
      ENNReal.ofReal ((‖vecP a b ha hind (u.1 : ℂ)‖ ^ 2)⁻¹) • Measure.dirac u.1 := by
    dsimp only [S]
    rw [muAt_def]
    exact nExtremalMeasure_eq_measure_sum_support a b ha hind _
  have _ : Countable S := by
    dsimp only [S]
    rw [muAt_def]
    exact (countable_support_nExtremalMeasure a b ha hind _).to_subtype
  have hB_meas : AEStronglyMeasurable
      (fun u : ℝ ↦ ‖nevB a b ha hind (u : ℂ) (v₀ : ℂ)‖ ^ 2) (muAt a b ha hind v₀) :=
    (((differentiable_nevB_fst a b ha hind (v₀ : ℂ)).continuous.comp
      Complex.continuous_ofReal).norm.pow 2).measurable.aestronglyMeasurable
  have hB_int : Integrable (fun u : ℝ ↦ ‖nevB a b ha hind (u : ℂ) (v₀ : ℂ)‖ ^ 2)
      (muAt a b ha hind v₀) := by
    rw [hμ_eq, integrable_sum_measure_iff]
    refine ⟨fun u ↦ ?_, ?_⟩
    · refine Integrable.smul_measure ?_ ENNReal.ofReal_lt_top.ne
      exact integrable_dirac (by simp)
    · refine hsumm_S.congr fun u ↦ ?_
      rw [integral_smul_measure, integral_dirac _ u.1, smul_eq_mul,
        Real.norm_of_nonneg (sq_nonneg _), muAt_real_singleton a b ha hind v₀ u.2,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _))]
  have hB_memLp : MemLp (fun u : ℝ ↦ nevB a b ha hind (u : ℂ) (v₀ : ℂ)) 2 (muAt a b ha hind v₀) :=
    (memLp_two_iff_integrable_sq_norm
      (((differentiable_nevB_fst a b ha hind (v₀ : ℂ)).continuous.comp
        Complex.continuous_ofReal).measurable.aestronglyMeasurable)).mpr hB_int
  exact not_memLp_nevB_muAt a b ha hind v₀ hB_memLp

end Papers.arxiv_2510_04690

end
