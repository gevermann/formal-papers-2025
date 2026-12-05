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

public import Papers.arxiv_2510_04690.DensityConcrete

/-!
# Growth Limits for Orthonormal and Second-Kind Polynomials

This module formalizes Corollary `thm:limit` from Section 3 of `arXiv:2510.04690v2`
(`besz10v2.tex:382-399`) together with the exact $L^2(\mu)$ Parseval identities for the
finite-rank Nevanlinna approximants $D_n(\cdot, v_0)$ and $B_n(\cdot, v_0)$:

1. **Exact $L^2(\mu)$ norm identities**: for every $\mu \in V(a, b)$, $n \in \mathbb{N}$, and
   $v_0 \in \mathbb{R}$,
   $\int_{\mathbb{R}} |D_n(u, v_0)|^2\,d\mu(u) = a_n^2 (p_n(v_0)^2 + p_{n+1}(v_0)^2)$ and
   $\int_{\mathbb{R}} |B_n(u, v_0)|^2\,d\mu(u) = a_n^2 (q_n(v_0)^2 + q_{n+1}(v_0)^2)$,
   via Proposition `thm:An-Dn` and orthonormality of $(p_n)$ in $L^2(\mu)$.
2. **Corollary `thm:limit`** (`besz10v2.tex:382-399`): in the indeterminate case, for every
   $v_0 \in \mathbb{R}$,
   $\lim_{n \to \infty} a_n^2 (p_n(v_0)^2 + p_{n+1}(v_0)^2) = \infty$ and
   $\lim_{n \to \infty} a_n^2 (q_n(v_0)^2 + q_{n+1}(v_0)^2) = \infty$,
   proved via Fatou's lemma against $\mu_s$ (`paramBAt`) and $\mu[v_0]$ (`muAt`) combined with
   Proposition `thm:1-2` (ii)–(iii).
3. **Non-vacuity witness**: explicit instantiation on $a_n = 2^n, b_n = 0$ via
   `isIndeterminate_twoPow` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_04690.integral_norm_sq_nevDn_eq`,
  `Papers.arxiv_2510_04690.integral_norm_sq_nevBn_eq`: exact $L^2(\mu)$ norms of
  $D_n(\cdot, v_0)$ and $B_n(\cdot, v_0)$.
* `Papers.arxiv_2510_04690.tendsto_sq_mul_orthoPoly_sq_add_atTop`,
  `Papers.arxiv_2510_04690.tendsto_sq_mul_secondKindPoly_sq_add_atTop`: Corollary `thm:limit`
  (`besz10v2.tex:382-399`).
* `Papers.arxiv_2510_04690.exists_tendsto_sq_mul_orthoPoly_and_secondKindPoly_atTop`:
  non-vacuity witness.

## Source correspondence

Corresponds to `besz10v2.tex` (`arXiv:2510.04690v2`):
* Section 3 (`besz10v2.tex:382-399`): Corollary `thm:limit` and its proof.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04690

open MeasureTheory Polynomial Filter
open scoped ENNReal Topology

/-! ### Exact $L^2(\mu)$ Norm Identities for $D_n(\cdot, v_0)$ and $B_n(\cdot, v_0)$ -/

private lemma aeval_ofReal_eq_coe_eval (P : ℝ[X]) (x : ℝ) :
    aeval (x : ℂ) P = ((P.eval x : ℝ) : ℂ) := by
  rw [Polynomial.aeval_def, show (x : ℂ) = algebraMap ℝ ℂ x from rfl, Polynomial.eval₂_hom,
    Complex.coe_algebraMap]

private lemma integrable_and_integral_sq_sub_orthoPoly {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) (n : ℕ) (r c₀ c₁ : ℝ) :
    Integrable (fun u : ℝ ↦
      (r * (c₀ * (orthoPoly a b (n + 1)).eval u - c₁ * (orthoPoly a b n).eval u)) ^ 2) μ ∧
      ∫ u : ℝ,
        (r * (c₀ * (orthoPoly a b (n + 1)).eval u - c₁ * (orthoPoly a b n).eval u)) ^ 2 ∂μ =
          r ^ 2 * (c₀ ^ 2 + c₁ ^ 2) := by
  let P : ℝ[X] := (C r * (C c₀ * orthoPoly a b (n + 1) - C c₁ * orthoPoly a b n)) ^ 2
  have hP_int : Integrable (fun u : ℝ ↦ P.eval u) μ :=
    (integral_eval_eq_favardFunctional_of_mem_momentSet hμ P).1
  have hP_eval : (fun u : ℝ ↦ P.eval u) = fun u : ℝ ↦
      (r * (c₀ * (orthoPoly a b (n + 1)).eval u - c₁ * (orthoPoly a b n).eval u)) ^ 2 := by
    ext u
    simp only [P, eval_pow, eval_mul, eval_sub, eval_C]
  refine ⟨hP_eval ▸ hP_int, ?_⟩
  have hint_prod : ∀ i j : ℕ,
      Integrable (fun u : ℝ ↦ (orthoPoly a b i).eval u * (orthoPoly a b j).eval u) μ :=
    fun i j ↦ by
      simpa only [eval_mul] using
        (integral_eval_eq_favardFunctional_of_mem_momentSet hμ
          (orthoPoly a b i * orthoPoly a b j)).1
  let t1 : ℝ → ℝ := fun u ↦
    (r ^ 2 * c₀ ^ 2) * ((orthoPoly a b (n + 1)).eval u * (orthoPoly a b (n + 1)).eval u)
  let t2 : ℝ → ℝ := fun u ↦
    (2 * r ^ 2 * c₀ * c₁) * ((orthoPoly a b (n + 1)).eval u * (orthoPoly a b n).eval u)
  let t3 : ℝ → ℝ := fun u ↦
    (r ^ 2 * c₁ ^ 2) * ((orthoPoly a b n).eval u * (orthoPoly a b n).eval u)
  have ht1 : Integrable t1 μ := (hint_prod (n + 1) (n + 1)).const_mul _
  have ht2 : Integrable t2 μ := (hint_prod (n + 1) n).const_mul _
  have ht3 : Integrable t3 μ := (hint_prod n n).const_mul _
  have ht12 : Integrable (fun u : ℝ ↦ t1 u - t2 u) μ := ht1.sub ht2
  have hexpand : (fun u : ℝ ↦
      (r * (c₀ * (orthoPoly a b (n + 1)).eval u - c₁ * (orthoPoly a b n).eval u)) ^ 2) =
      fun u : ℝ ↦ (t1 u - t2 u) + t3 u := by
    ext u; dsimp only [t1, t2, t3]; ring
  rw [hexpand, integral_add ht12 ht3, integral_sub ht1 ht2]
  dsimp only [t1, t2, t3]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_orthoPoly_mul_orthoPoly ha hμ (n + 1) (n + 1),
    integral_orthoPoly_mul_orthoPoly ha hμ (n + 1) n,
    integral_orthoPoly_mul_orthoPoly ha hμ n n]
  simp only [↓reduceIte, Nat.succ_ne_self]
  ring

private lemma norm_sq_nevDn_eq {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (n : ℕ) (v₀ u : ℝ) :
    ‖nevDn a b n (u : ℂ) (v₀ : ℂ)‖ ^ 2 =
      (a n * ((orthoPoly a b n).eval v₀ * (orthoPoly a b (n + 1)).eval u -
        (orthoPoly a b (n + 1)).eval v₀ * (orthoPoly a b n).eval u)) ^ 2 := by
  have ha0 : ∀ k, a k ≠ 0 := fun k ↦ (ha k).ne'
  rw [nevDn_eq_det b ha0 n (u : ℂ) (v₀ : ℂ), aeval_ofReal_eq_coe_eval,
    aeval_ofReal_eq_coe_eval, aeval_ofReal_eq_coe_eval, aeval_ofReal_eq_coe_eval]
  have hcoe : (a n : ℂ) *
        (((orthoPoly a b (n + 1)).eval u : ℝ) * ((orthoPoly a b n).eval v₀ : ℝ) -
          ((orthoPoly a b n).eval u : ℝ) * ((orthoPoly a b (n + 1)).eval v₀ : ℝ)) =
      ((a n * ((orthoPoly a b n).eval v₀ * (orthoPoly a b (n + 1)).eval u -
        (orthoPoly a b (n + 1)).eval v₀ * (orthoPoly a b n).eval u) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcoe, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_nevBn_eq {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (n : ℕ) (v₀ u : ℝ) :
    ‖nevBn a b n (u : ℂ) (v₀ : ℂ)‖ ^ 2 =
      (a n * ((secondKindPoly a b n).eval v₀ * (orthoPoly a b (n + 1)).eval u -
        (secondKindPoly a b (n + 1)).eval v₀ * (orthoPoly a b n).eval u)) ^ 2 := by
  have ha0 : ∀ k, a k ≠ 0 := fun k ↦ (ha k).ne'
  rw [nevBn_eq_det b ha0 n (u : ℂ) (v₀ : ℂ), aeval_ofReal_eq_coe_eval,
    aeval_ofReal_eq_coe_eval, aeval_ofReal_eq_coe_eval, aeval_ofReal_eq_coe_eval]
  have hcoe : (a n : ℂ) *
        (((orthoPoly a b (n + 1)).eval u : ℝ) * ((secondKindPoly a b n).eval v₀ : ℝ) -
          ((orthoPoly a b n).eval u : ℝ) * ((secondKindPoly a b (n + 1)).eval v₀ : ℝ)) =
      ((a n * ((secondKindPoly a b n).eval v₀ * (orthoPoly a b (n + 1)).eval u -
        (secondKindPoly a b (n + 1)).eval v₀ * (orthoPoly a b n).eval u) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcoe, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma integrable_norm_sq_nevDn {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) (n : ℕ) (v₀ : ℝ) :
    Integrable (fun u : ℝ ↦ ‖nevDn a b n (u : ℂ) (v₀ : ℂ)‖ ^ 2) μ := by
  simp_rw [norm_sq_nevDn_eq ha n v₀]
  exact (integrable_and_integral_sq_sub_orthoPoly ha hμ n (a n)
    ((orthoPoly a b n).eval v₀) ((orthoPoly a b (n + 1)).eval v₀)).1

private lemma integrable_norm_sq_nevBn {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) (n : ℕ) (v₀ : ℝ) :
    Integrable (fun u : ℝ ↦ ‖nevBn a b n (u : ℂ) (v₀ : ℂ)‖ ^ 2) μ := by
  simp_rw [norm_sq_nevBn_eq ha n v₀]
  exact (integrable_and_integral_sq_sub_orthoPoly ha hμ n (a n)
    ((secondKindPoly a b n).eval v₀) ((secondKindPoly a b (n + 1)).eval v₀)).1

/-- Exact $L^2(\mu)$ Parseval identity for the finite-rank Nevanlinna approximant
$D_n(\cdot, v_0)$ (`besz10v2.tex:393-394`):
$\int_{\mathbb{R}} |D_n(u, v_0)|^2\,d\mu(u) = a_n^2 (p_n(v_0)^2 + p_{n+1}(v_0)^2)$. -/
theorem integral_norm_sq_nevDn_eq (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) {μ : Measure ℝ}
    (hμ : μ ∈ momentSet a b) (n : ℕ) (v₀ : ℝ) :
    ∫ u : ℝ, ‖nevDn a b n (u : ℂ) (v₀ : ℂ)‖ ^ 2 ∂μ =
      a n ^ 2 * ((orthoPoly a b n).eval v₀ ^ 2 + (orthoPoly a b (n + 1)).eval v₀ ^ 2) := by
  simp_rw [norm_sq_nevDn_eq ha n v₀]
  exact (integrable_and_integral_sq_sub_orthoPoly ha hμ n (a n)
    ((orthoPoly a b n).eval v₀) ((orthoPoly a b (n + 1)).eval v₀)).2

/-- Exact $L^2(\mu)$ Parseval identity for the finite-rank Nevanlinna approximant
$B_n(\cdot, v_0)$ (`besz10v2.tex:398`):
$\int_{\mathbb{R}} |B_n(u, v_0)|^2\,d\mu(u) = a_n^2 (q_n(v_0)^2 + q_{n+1}(v_0)^2)$. -/
theorem integral_norm_sq_nevBn_eq (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) {μ : Measure ℝ}
    (hμ : μ ∈ momentSet a b) (n : ℕ) (v₀ : ℝ) :
    ∫ u : ℝ, ‖nevBn a b n (u : ℂ) (v₀ : ℂ)‖ ^ 2 ∂μ =
      a n ^ 2 *
        ((secondKindPoly a b n).eval v₀ ^ 2 + (secondKindPoly a b (n + 1)).eval v₀ ^ 2) := by
  simp_rw [norm_sq_nevBn_eq ha n v₀]
  exact (integrable_and_integral_sq_sub_orthoPoly ha hμ n (a n)
    ((secondKindPoly a b n).eval v₀) ((secondKindPoly a b (n + 1)).eval v₀)).2

/-! ### Corollary `thm:limit`: Growth Limits (`besz10v2.tex:382-399`) -/

private lemma continuous_nevDn_ofReal (a b : ℕ → ℝ) (n : ℕ) (v₀ : ℂ) :
    Continuous (fun u : ℝ ↦ nevDn a b n (u : ℂ) v₀) := by
  have heq : (fun u : ℝ ↦ nevDn a b n (u : ℂ) v₀) = fun u : ℝ ↦
      ((u : ℂ) - v₀) * ∑ k ∈ Finset.range (n + 1),
        ((orthoPoly a b k).map (algebraMap ℝ ℂ)).eval (u : ℂ) *
          aeval v₀ (orthoPoly a b k) := by
    ext u
    rw [nevDn_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.aeval_def, Polynomial.eval_map]
  rw [heq]
  have hterm : ∀ k ∈ Finset.range (n + 1), Continuous (fun u : ℝ ↦
      ((orthoPoly a b k).map (algebraMap ℝ ℂ)).eval (u : ℂ) * aeval v₀ (orthoPoly a b k)) :=
    fun k _ ↦ (((orthoPoly a b k).map (algebraMap ℝ ℂ)).continuous.comp
      Complex.continuous_ofReal).mul continuous_const
  fun_prop

private lemma continuous_nevBn_ofReal (a b : ℕ → ℝ) (n : ℕ) (v₀ : ℂ) :
    Continuous (fun u : ℝ ↦ nevBn a b n (u : ℂ) v₀) := by
  have heq : (fun u : ℝ ↦ nevBn a b n (u : ℂ) v₀) = fun u : ℝ ↦
      -1 + ((u : ℂ) - v₀) * ∑ k ∈ Finset.range (n + 1),
        ((orthoPoly a b k).map (algebraMap ℝ ℂ)).eval (u : ℂ) *
          aeval v₀ (secondKindPoly a b k) := by
    ext u
    rw [nevBn_def]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.aeval_def, Polynomial.eval_map]
  rw [heq]
  have hterm : ∀ k ∈ Finset.range (n + 1), Continuous (fun u : ℝ ↦
      ((orthoPoly a b k).map (algebraMap ℝ ℂ)).eval (u : ℂ) *
        aeval v₀ (secondKindPoly a b k)) :=
    fun k _ ↦ (((orthoPoly a b k).map (algebraMap ℝ ℂ)).continuous.comp
      Complex.continuous_ofReal).mul continuous_const
  fun_prop

private lemma tendsto_atTop_of_tendsto_not_memLp {μ : Measure ℝ}
    {g : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {c : ℕ → ℝ}
    (hg_meas : ∀ n : ℕ, Measurable (g n))
    (hf_meas : AEStronglyMeasurable f μ)
    (hlim : ∀ u : ℝ, Tendsto (fun n : ℕ ↦ g n u) atTop (𝓝 (f u)))
    (hg_int : ∀ n : ℕ, Integrable (fun u : ℝ ↦ ‖g n u‖ ^ 2) μ)
    (hint : ∀ n : ℕ, ∫ u : ℝ, ‖g n u‖ ^ 2 ∂μ = c n)
    (hnot : ¬ MemLp f 2 μ) :
    Tendsto c atTop atTop := by
  by_contra hnt
  rw [tendsto_atTop_atTop] at hnt
  push Not at hnt
  obtain ⟨M, hM⟩ := hnt
  let F : ℕ → ℝ → ℝ≥0∞ := fun n u ↦ ENNReal.ofReal (‖g n u‖ ^ 2)
  let F₀ : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (‖f u‖ ^ 2)
  have hF_meas : ∀ n : ℕ, AEMeasurable (F n) μ := fun n ↦
    (ENNReal.continuous_ofReal.measurable.comp ((hg_meas n).norm.pow_const 2)).aemeasurable
  have hF_lim : ∀ u : ℝ, Filter.liminf (fun n ↦ F n u) atTop = F₀ u := fun u ↦
    ((ENNReal.continuous_ofReal.tendsto (‖f u‖ ^ 2)).comp ((hlim u).norm.pow 2)).liminf_eq
  have hlint : ∀ n : ℕ, ∫⁻ u : ℝ, F n u ∂μ = ENNReal.ofReal (c n) := fun n ↦ by
    rw [← hint n]
    exact (ofReal_integral_eq_lintegral_ofReal (hg_int n)
      (ae_of_all μ fun _ ↦ sq_nonneg _)).symm
  have hfreq : ∃ᶠ n : ℕ in atTop, ∫⁻ u : ℝ, F n u ∂μ ≤ ENNReal.ofReal M := by
    rw [Filter.frequently_atTop]
    intro i
    obtain ⟨n, hin, hcn⟩ := hM i
    exact ⟨n, hin, by rw [hlint n]; exact ENNReal.ofReal_le_ofReal hcn.le⟩
  have hliminf_le : Filter.liminf (fun n : ℕ ↦ ∫⁻ u : ℝ, F n u ∂μ) atTop ≤ ENNReal.ofReal M :=
    Filter.liminf_le_of_frequently_le hfreq
  have hfatou : ∫⁻ u : ℝ, F₀ u ∂μ < ⊤ := by
    have hle := lintegral_liminf_le' (u := atTop) hF_meas
    simp_rw [hF_lim] at hle
    exact (hle.trans hliminf_le).trans_lt ENNReal.ofReal_lt_top
  refine hnot
    ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hf_meas).mpr ?_)
  have hfn : (fun u : ℝ ↦ ‖f u‖ₑ ^ (2 : ℝ≥0∞).toReal) = F₀ := by
    ext u
    dsimp only [F₀]
    rw [ENNReal.toReal_ofNat, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f u)) (by norm_num), Real.rpow_two]
  rwa [hfn]

/-- **Corollary `thm:limit` (part 1)** (`besz10v2.tex:382-396`): in the indeterminate case, for
every $v_0 \in \mathbb{R}$, $\lim_{n \to \infty} a_n^2 (p_n(v_0)^2 + p_{n+1}(v_0)^2) = \infty$. -/
theorem tendsto_sq_mul_orthoPoly_sq_add_atTop (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    Tendsto
      (fun n : ℕ ↦ a n ^ 2 * ((orthoPoly a b n).eval v₀ ^ 2 + (orthoPoly a b (n + 1)).eval v₀ ^ 2))
      atTop atTop := by
  let μ := nExtremalMeasure a b ha hind (paramBAt a b ha hind v₀)
  have hμ : μ ∈ momentSet a b := nExtremalMeasure_mem_momentSet a b ha hind _
  have hf_cont : Continuous (fun u : ℝ ↦ nevD a b ha hind (u : ℂ) (v₀ : ℂ)) :=
    (continuous_nevD a b ha hind).comp (Complex.continuous_ofReal.prodMk continuous_const)
  exact tendsto_atTop_of_tendsto_not_memLp
    (fun n ↦ (continuous_nevDn_ofReal a b n (v₀ : ℂ)).measurable)
    hf_cont.aestronglyMeasurable
    (fun u ↦ tendsto_nevDn a b ha hind (u : ℂ) (v₀ : ℂ))
    (fun n ↦ integrable_norm_sq_nevDn ha hμ n v₀)
    (fun n ↦ integral_norm_sq_nevDn_eq a b ha hμ n v₀)
    (not_memLp_nevD_nExtremalMeasure a b ha hind (paramAt_ne_paramBAt a b ha hind v₀).symm)

/-- **Corollary `thm:limit` (part 2)** (`besz10v2.tex:382-398`): in the indeterminate case, for
every $v_0 \in \mathbb{R}$, $\lim_{n \to \infty} a_n^2 (q_n(v_0)^2 + q_{n+1}(v_0)^2) = \infty$. -/
theorem tendsto_sq_mul_secondKindPoly_sq_add_atTop (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    Tendsto
      (fun n : ℕ ↦ a n ^ 2 *
        ((secondKindPoly a b n).eval v₀ ^ 2 + (secondKindPoly a b (n + 1)).eval v₀ ^ 2))
      atTop atTop := by
  let μ := muAt a b ha hind v₀
  have hμ : μ ∈ momentSet a b := muAt_mem_momentSet a b ha hind v₀
  have hf_cont : Continuous (fun u : ℝ ↦ nevB a b ha hind (u : ℂ) (v₀ : ℂ)) :=
    (continuous_nevB a b ha hind).comp (Complex.continuous_ofReal.prodMk continuous_const)
  exact tendsto_atTop_of_tendsto_not_memLp
    (fun n ↦ (continuous_nevBn_ofReal a b n (v₀ : ℂ)).measurable)
    hf_cont.aestronglyMeasurable
    (fun u ↦ tendsto_nevBn a b ha hind (u : ℂ) (v₀ : ℂ))
    (fun n ↦ integrable_norm_sq_nevBn ha hμ n v₀)
    (fun n ↦ integral_norm_sq_nevBn_eq a b ha hμ n v₀)
    (not_memLp_nevB_muAt a b ha hind v₀)

/-! ### Non-Vacuity Witness (`isIndeterminate_twoPow`) -/

/-- Non-vacuity witness for Corollary `thm:limit` (`besz10v2.tex:382-399`): the indeterminate
Jacobi sequence $a_n = 2^n, b_n = 0$ satisfies both growth limits for every $v_0 \in \mathbb{R}$.
-/
theorem exists_tendsto_sq_mul_orthoPoly_and_secondKindPoly_atTop :
    ∃ (a b : ℕ → ℝ), (∀ n, 0 < a n) ∧ IsIndeterminate a b ∧
      ∀ v₀ : ℝ,
        Tendsto
          (fun n : ℕ ↦
            a n ^ 2 * ((orthoPoly a b n).eval v₀ ^ 2 + (orthoPoly a b (n + 1)).eval v₀ ^ 2))
          atTop atTop ∧
        Tendsto
          (fun n : ℕ ↦
            a n ^ 2 *
              ((secondKindPoly a b n).eval v₀ ^ 2 + (secondKindPoly a b (n + 1)).eval v₀ ^ 2))
          atTop atTop :=
  have ha : ∀ n : ℕ, 0 < (2 : ℝ) ^ n := fun _ ↦ by positivity
  ⟨fun n ↦ (2 : ℝ) ^ n, fun _ ↦ 0, ha, isIndeterminate_twoPow, fun v₀ ↦
    ⟨tendsto_sq_mul_orthoPoly_sq_add_atTop _ _ ha isIndeterminate_twoPow v₀,
     tendsto_sq_mul_secondKindPoly_sq_add_atTop _ _ ha isIndeterminate_twoPow v₀⟩⟩

end Papers.arxiv_2510_04690

end
