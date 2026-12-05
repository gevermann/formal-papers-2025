module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter A. Perry, "The modified
   Novikov-Veslov Equation and the Inverse Scattering Transform", arXiv:2511.20579,
   https://arxiv.org/abs/2511.20579. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.Liouville
public import Papers.arxiv_2511_20579.ScatteringMaps


/-!
# Large-$|k|$ Asymptotic Expansions of Scattering Solutions

This file formalizes the asymptotic expansion algebra and recursive coefficient formulas
from Section 4.1 (`\eqref{I1.expand}`–`\eqref{I2.expand}`) and Appendix A
(`\eqref{nu12.z}`–`\eqref{nus.23}`) of Peter A. Perry,
*"The Modified Novikov-Veselov Equation and the Inverse Scattering Transform"*,
`arXiv:2511.20579v1`.
-/

namespace Papers.arxiv_2511_20579

open scoped ComplexConjugate SchwartzMap
open Asymptotics Bornology Filter MeasureTheory Topology

public section

/-! ### Large-$|k|$ Asymptotic Expansion Algebra (`\eqref{g.asy}`, `\eqref{I1.expand}`) -/

/-- A function $g : \mathbb{C} \to \mathbb{C}$ admits the large-$|k|$ asymptotic expansion
$g(k) \underset{|k|\to\infty}{\sim} a_0 + \sum_{\ell \ge 0} \frac{c_\ell}{k^{\ell+1}}$
(`\eqref{g.asy}` in Section 4 of `arXiv:2511.20579v1`): for every truncation order
$N \in \mathbb{N}$,
$$g(k) - a_0 - \sum_{j < N} \frac{c_j}{k^{j+1}} = O(|k|^{-(N+1)}) \qquad (|k| \to \infty).$$ -/
@[expose] def HasAsymptoticExpansion (g : ℂ → ℂ) (a₀ : ℂ) (c : ℕ → ℂ) : Prop :=
  ∀ N : ℕ, (fun k : ℂ ↦ g k - a₀ - ∑ j ∈ Finset.range N, c j / k ^ (j + 1)) =O[cobounded ℂ]
    fun k : ℂ ↦ (k ^ (N + 1))⁻¹

/-- Characterization lemma for `HasAsymptoticExpansion`. -/
theorem hasAsymptoticExpansion_iff (g : ℂ → ℂ) (a₀ : ℂ) (c : ℕ → ℂ) :
    HasAsymptoticExpansion g a₀ c ↔
      ∀ N : ℕ, (fun k : ℂ ↦ g k - a₀ - ∑ j ∈ Finset.range N, c j / k ^ (j + 1)) =O[cobounded ℂ]
        fun k : ℂ ↦ (k ^ (N + 1))⁻¹ :=
  Iff.rfl

/-- Pointwise sum of two asymptotic expansions. -/
theorem HasAsymptoticExpansion.add {f g : ℂ → ℂ} {a₀ b₀ : ℂ} {c d : ℕ → ℂ}
    (hf : HasAsymptoticExpansion f a₀ c) (hg : HasAsymptoticExpansion g b₀ d) :
    HasAsymptoticExpansion (fun k ↦ f k + g k) (a₀ + b₀) (fun j ↦ c j + d j) := by
  intro N
  have hrew : (fun k : ℂ ↦ f k + g k - (a₀ + b₀) -
      ∑ j ∈ Finset.range N, (c j + d j) / k ^ (j + 1)) =
      (fun k : ℂ ↦ (f k - a₀ - ∑ j ∈ Finset.range N, c j / k ^ (j + 1)) +
        (g k - b₀ - ∑ j ∈ Finset.range N, d j / k ^ (j + 1))) := by
    funext k
    simp only [add_div, Finset.sum_add_distrib]
    ring
  rw [hrew]
  exact (hf N).add (hg N)

/-- Scalar multiple of an asymptotic expansion. -/
theorem HasAsymptoticExpansion.const_mul (α : ℂ) {f : ℂ → ℂ} {a₀ : ℂ} {c : ℕ → ℂ}
    (hf : HasAsymptoticExpansion f a₀ c) :
    HasAsymptoticExpansion (fun k ↦ α * f k) (α * a₀) (fun j ↦ α * c j) := by
  intro N
  have hrew : (fun k : ℂ ↦ α * f k - α * a₀ -
      ∑ j ∈ Finset.range N, (α * c j) / k ^ (j + 1)) =
      fun k : ℂ ↦ α * (f k - a₀ - ∑ j ∈ Finset.range N, c j / k ^ (j + 1)) := by
    funext k
    simp only [mul_div_assoc, ← Finset.mul_sum]
    ring
  rw [hrew]
  exact (hf N).const_mul_left α

/-- The $\ell$-th asymptotic coefficient (coefficient of $k^{-(\ell+1)}$) of the product of two
large-$|k|$ asymptotic expansions $a_0 + \sum_{j \ge 0} f_j k^{-(j+1)}$ and
$b_0 + \sum_{j \ge 0} g_j k^{-(j+1)}$ (`\eqref{I1.expand}`, `\eqref{I2.expand}`):
$$[f g]_\ell = a_0 g_\ell + b_0 f_\ell + \sum_{s < \ell} f_s g_{\ell - 1 - s}.$$ -/
@[expose] def asympProdCoeff (a₀ : ℂ) (f : ℕ → ℂ) (b₀ : ℂ) (g : ℕ → ℂ) (ℓ : ℕ) : ℂ :=
  a₀ * g ℓ + b₀ * f ℓ + ∑ s ∈ Finset.range ℓ, f s * g (ℓ - 1 - s)

/-- Defining formula for `asympProdCoeff`. -/
theorem asympProdCoeff_apply (a₀ : ℂ) (f : ℕ → ℂ) (b₀ : ℂ) (g : ℕ → ℂ) (ℓ : ℕ) :
    asympProdCoeff a₀ f b₀ g ℓ =
      a₀ * g ℓ + b₀ * f ℓ + ∑ s ∈ Finset.range ℓ, f s * g (ℓ - 1 - s) :=
  rfl

/-- Specialization of `asympProdCoeff` at $\ell = 3$ for $a_0 = 1, b_0 = 0$
(`\eqref{I1.expand}`): $[\nu_1(z,\cdot)\nu_2^\sharp(-z,\cdot)]_3 =
\nu_{2,3}^\sharp + \nu_{2,2}^\sharp \nu_{1,0} + \nu_{2,1}^\sharp \nu_{1,1} +
\nu_{2,0}^\sharp \nu_{1,2}$. -/
theorem asympProdCoeff_three_one_zero (f g : ℕ → ℂ) :
    asympProdCoeff 1 f 0 g 3 = g 3 + g 2 * f 0 + g 1 * f 1 + g 0 * f 2 := by
  simp only [asympProdCoeff, one_mul, zero_mul, add_zero, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

/-- Specialization of `asympProdCoeff` at $\ell = 3$ for $a_0 = 0, b_0 = 1$
(`\eqref{I2.expand}`): $[\nu_2(z,\cdot)\nu_1^\sharp(-z,\cdot)]_3 =
\nu_{2,3} + \nu_{2,2} \nu_{1,0}^\sharp + \nu_{2,1} \nu_{1,1}^\sharp +
\nu_{2,0} \nu_{1,2}^\sharp$. -/
theorem asympProdCoeff_three_zero_one (f g : ℕ → ℂ) :
    asympProdCoeff 0 f 1 g 3 = f 3 + f 2 * g 0 + f 1 * g 1 + f 0 * g 2 := by
  simp only [asympProdCoeff, zero_mul, one_mul, zero_add, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

end

private lemma inv_pow_isBigO_inv_pow {m n : ℕ} (hmn : n ≤ m) :
    (fun k : ℂ ↦ (k ^ m)⁻¹) =O[cobounded ℂ] fun k : ℂ ↦ (k ^ n)⁻¹ := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)] with k hk
  rw [one_mul, norm_inv, norm_pow, norm_inv, norm_pow]
  have hpos : 0 < ‖k‖ ^ n := pow_pos (zero_lt_one.trans_le hk) n
  have hle : ‖k‖ ^ n ≤ ‖k‖ ^ m := pow_le_pow_right₀ hk hmn
  exact inv_anti₀ hpos hle

private lemma partial_sum_isBigO_one (a₀ : ℂ) (c : ℕ → ℂ) (N : ℕ) :
    (fun k : ℂ ↦ a₀ + ∑ j ∈ Finset.range N, c j / k ^ (j + 1)) =O[cobounded ℂ]
      fun _ : ℂ ↦ (1 : ℝ) := by
  rw [isBigO_iff]
  refine ⟨‖a₀‖ + ∑ j ∈ Finset.range N, ‖c j‖, ?_⟩
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)] with k hk
  rw [Real.norm_of_nonneg zero_le_one, mul_one]
  calc ‖a₀ + ∑ j ∈ Finset.range N, c j / k ^ (j + 1)‖
      ≤ ‖a₀‖ + ‖∑ j ∈ Finset.range N, c j / k ^ (j + 1)‖ := norm_add_le _ _
    _ ≤ ‖a₀‖ + ∑ j ∈ Finset.range N, ‖c j / k ^ (j + 1)‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ ‖a₀‖ + ∑ j ∈ Finset.range N, ‖c j‖ := by
        gcongr with j _
        rw [norm_div, norm_pow]
        exact div_le_self (norm_nonneg _) (one_le_pow₀ hk)

/-- The pointwise product of two functions admitting large-$|k|$ asymptotic expansions admits
the Cauchy-product asymptotic expansion with coefficients `asympProdCoeff`. -/
public theorem HasAsymptoticExpansion.mul {f g : ℂ → ℂ} {a₀ b₀ : ℂ} {c d : ℕ → ℂ}
    (hf : HasAsymptoticExpansion f a₀ c) (hg : HasAsymptoticExpansion g b₀ d) :
    HasAsymptoticExpansion (fun k ↦ f k * g k) (a₀ * b₀) (asympProdCoeff a₀ c b₀ d) := by
  intro N
  let P : ℂ → ℂ := fun k ↦ a₀ + ∑ j ∈ Finset.range N, c j / k ^ (j + 1)
  let Q : ℂ → ℂ := fun k ↦ b₀ + ∑ j ∈ Finset.range N, d j / k ^ (j + 1)
  let R : ℂ → ℂ := fun k ↦ f k - P k
  let S : ℂ → ℂ := fun k ↦ g k - Q k
  let M : ℂ → ℂ := fun k ↦ a₀ * b₀ + ∑ ℓ ∈ Finset.range N, asympProdCoeff a₀ c b₀ d ℓ / k ^ (ℓ + 1)
  have hR : R =O[cobounded ℂ] fun k : ℂ ↦ (k ^ (N + 1))⁻¹ :=
    (hf N).congr' (Eventually.of_forall fun k ↦ by dsimp only [R, P]; ring) EventuallyEq.rfl
  have hS : S =O[cobounded ℂ] fun k : ℂ ↦ (k ^ (N + 1))⁻¹ :=
    (hg N).congr' (Eventually.of_forall fun k ↦ by dsimp only [S, Q]; ring) EventuallyEq.rfl
  have hP : P =O[cobounded ℂ] fun _ : ℂ ↦ (1 : ℝ) := partial_sum_isBigO_one a₀ c N
  have hQ : Q =O[cobounded ℂ] fun _ : ℂ ↦ (1 : ℝ) := partial_sum_isBigO_one b₀ d N
  have hPS : (fun k ↦ P k * S k) =O[cobounded ℂ] fun k : ℂ ↦ (k ^ (N + 1))⁻¹ := by
    have h : (fun k ↦ P k * S k) =O[cobounded ℂ] fun k : ℂ ↦ ‖(k ^ (N + 1))⁻¹‖ := by
      simpa only [one_mul] using hP.mul hS.norm_right
    exact h.of_norm_right
  have hRQ : (fun k ↦ R k * Q k) =O[cobounded ℂ] fun k : ℂ ↦ (k ^ (N + 1))⁻¹ := by
    have h : (fun k ↦ R k * Q k) =O[cobounded ℂ] fun k : ℂ ↦ ‖(k ^ (N + 1))⁻¹‖ := by
      simpa only [mul_one] using hR.norm_right.mul hQ
    exact h.of_norm_right
  have hRS : (fun k ↦ R k * S k) =O[cobounded ℂ] fun k : ℂ ↦ (k ^ (N + 1))⁻¹ := by
    have h : (fun k ↦ R k * S k) =O[cobounded ℂ] fun k : ℂ ↦ (k ^ (N + 1))⁻¹ * (k ^ (N + 1))⁻¹ :=
      hR.mul hS
    refine h.trans (by
      have hsq : (fun k : ℂ ↦ (k ^ (N + 1))⁻¹ * (k ^ (N + 1))⁻¹) =
          fun k : ℂ ↦ (k ^ (2 * (N + 1)))⁻¹ := by
        funext k
        rw [← mul_inv, ← pow_add, two_mul]
      rw [hsq]
      exact inv_pow_isBigO_inv_pow (by omega))
  have hPQ : (fun k ↦ P k * Q k - M k) =O[cobounded ℂ] fun k : ℂ ↦ (k ^ (N + 1))⁻¹ := by
    let S_all := Finset.range N ×ˢ Finset.range N
    let S_low := S_all.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 + 1 < N)
    let S_high := S_all.filter (fun p : ℕ × ℕ ↦ ¬(p.1 + p.2 + 1 < N))
    have hlow_eq : ∀ k : ℂ, k ≠ 0 →
        (∑ p ∈ S_low, (c p.1 * d p.2) / k ^ (p.1 + p.2 + 2)) =
          ∑ ℓ ∈ Finset.range N,
            (∑ s ∈ Finset.range ℓ, c s * d (ℓ - 1 - s)) / k ^ (ℓ + 1) := by
      intro k hk
      have hbi : ∑ ℓ ∈ Finset.range N,
          (∑ s ∈ Finset.range ℓ, (c s * d (ℓ - 1 - s)) / k ^ (ℓ + 1)) =
          ∑ p ∈ S_low, (c p.1 * d p.2) / k ^ (p.1 + p.2 + 2) := by
        rw [Finset.sum_sigma']
        refine (Finset.sum_bij'
          (fun p (_ : p ∈ S_low) ↦ (⟨p.1 + p.2 + 1, p.1⟩ : Σ _ : ℕ, ℕ))
          (fun b (_ : b ∈ (Finset.range N).sigma (fun ℓ ↦ Finset.range ℓ)) ↦ (b.2, b.1 - 1 - b.2))
          ?_ ?_ ?_ ?_ ?_).symm
        · intro p hp
          simp only [S_low, S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          simp only [Finset.mem_sigma, Finset.mem_range]
          omega
        · intro b hb
          simp only [Finset.mem_sigma, Finset.mem_range] at hb
          simp only [S_low, S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
        · intro p _
          ext
          · dsimp only
          · dsimp only; omega
        · intro b hb
          simp only [Finset.mem_sigma, Finset.mem_range] at hb
          ext
          · dsimp only; omega
          · rfl
        · intro p _
          have hexp : p.1 + p.2 + 1 + 1 = p.1 + p.2 + 2 := by omega
          have hsub : p.1 + p.2 + 1 - 1 - p.1 = p.2 := by omega
          dsimp only
          rw [hexp, hsub]
      simp_rw [← Finset.sum_div] at hbi
      exact hbi.symm
    have hhigh_bigO :
        (fun k : ℂ ↦ ∑ p ∈ S_high, (c p.1 * d p.2) / k ^ (p.1 + p.2 + 2)) =O[cobounded ℂ]
          fun k : ℂ ↦ (k ^ (N + 1))⁻¹ := by
      have hfn : (fun k : ℂ ↦ ∑ p ∈ S_high, (c p.1 * d p.2) / k ^ (p.1 + p.2 + 2)) =
          ∑ p ∈ S_high, fun k : ℂ ↦ (c p.1 * d p.2) / k ^ (p.1 + p.2 + 2) := by
        funext k
        simp only [Finset.sum_apply]
      rw [hfn]
      refine IsBigO.sum fun p hp ↦ ?_
      simp only [S_high, Finset.mem_filter] at hp
      have hle : N + 1 ≤ p.1 + p.2 + 2 := by omega
      have hdiv : (fun k : ℂ ↦ (c p.1 * d p.2) / k ^ (p.1 + p.2 + 2)) =
          fun k : ℂ ↦ (c p.1 * d p.2) * (k ^ (p.1 + p.2 + 2))⁻¹ := by
        funext k; rw [div_eq_mul_inv]
      rw [hdiv]
      exact (inv_pow_isBigO_inv_pow hle).const_mul_left (c p.1 * d p.2)
    refine hhigh_bigO.congr' ?_ EventuallyEq.rfl
    filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop (0 : ℝ)).mono
      fun _ hk ↦ norm_ne_zero_iff.mp hk.ne'] with k hk
    have hsplit : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (c i * d j) / k ^ (i + j + 2)) =
        (∑ p ∈ S_low, (c p.1 * d p.2) / k ^ (p.1 + p.2 + 2)) +
        (∑ p ∈ S_high, (c p.1 * d p.2) / k ^ (p.1 + p.2 + 2)) := by
      rw [← Finset.sum_product']
      exact (Finset.sum_filter_add_sum_filter_not S_all
        (fun p : ℕ × ℕ ↦ p.1 + p.2 + 1 < N) _).symm
    have hmul_expand : P k * Q k =
        a₀ * b₀ + (∑ ℓ ∈ Finset.range N, (a₀ * d ℓ) / k ^ (ℓ + 1)) +
          (∑ ℓ ∈ Finset.range N, (b₀ * c ℓ) / k ^ (ℓ + 1)) +
          (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (c i * d j) / k ^ (i + j + 2)) := by
      dsimp only [P, Q]
      rw [add_mul, mul_add, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul_sum]
      have h1 : (∑ x ∈ Finset.range N, a₀ * (d x / k ^ (x + 1))) =
          ∑ ℓ ∈ Finset.range N, (a₀ * d ℓ) / k ^ (ℓ + 1) := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
      have h2 : (∑ x ∈ Finset.range N, (c x / k ^ (x + 1)) * b₀) =
          ∑ ℓ ∈ Finset.range N, (b₀ * c ℓ) / k ^ (ℓ + 1) := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
      have h3 : (∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N,
          (c x / k ^ (x + 1)) * (d y / k ^ (y + 1))) =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (c i * d j) / k ^ (i + j + 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [div_mul_div_comm, ← pow_add]
        congr 2
        omega
      rw [h1, h2, h3]
      ring
    have hM_expand : M k =
        a₀ * b₀ + (∑ ℓ ∈ Finset.range N, (a₀ * d ℓ) / k ^ (ℓ + 1)) +
          (∑ ℓ ∈ Finset.range N, (b₀ * c ℓ) / k ^ (ℓ + 1)) +
          (∑ ℓ ∈ Finset.range N, (∑ s ∈ Finset.range ℓ, c s * d (ℓ - 1 - s)) / k ^ (ℓ + 1)) := by
      dsimp only [M, asympProdCoeff]
      simp_rw [add_div, Finset.sum_add_distrib]
      ring
    rw [hmul_expand, hM_expand, hsplit, hlow_eq k hk]
    ring
  have htotal : (fun k : ℂ ↦ f k * g k - M k) =
      fun k : ℂ ↦ (P k * Q k - M k) + P k * S k + R k * Q k + R k * S k := by
    funext k
    dsimp only [R, S]
    ring
  have hsum_bigO : (fun k : ℂ ↦ f k * g k - M k) =O[cobounded ℂ] fun k : ℂ ↦ (k ^ (N + 1))⁻¹ := by
    rw [htotal]
    exact ((hPQ.add hPS).add hRQ).add hRS
  exact hsum_bigO.congr' (Eventually.of_forall fun k ↦ by dsimp only [M]; ring) EventuallyEq.rfl

/-- Bridge from `HasAsymptoticExpansion` to the residue decay hypothesis of
`Complex.integral_pow_mul_conjWirtingerDeriv_eq_of_asymptotic` (Lemma 4.1). -/
public theorem HasAsymptoticExpansion.tendsto_pow_mul_sub {g : ℂ → ℂ} {a₀ : ℂ} {c : ℕ → ℂ}
    (hg : HasAsymptoticExpansion g a₀ c) (n : ℕ) :
    Tendsto (fun k : ℂ ↦ k ^ n * (g k - a₀ - ∑ j : Fin (n + 1), c j / k ^ ((j : ℕ) + 1)))
      (cobounded ℂ) (𝓝 0) := by
  have hsum : ∀ k : ℂ, (∑ j : Fin (n + 1), c j / k ^ ((j : ℕ) + 1)) =
      ∑ j ∈ Finset.range (n + 1), c j / k ^ (j + 1) :=
    fun k ↦ Fin.sum_univ_eq_sum_range (fun j ↦ c j / k ^ (j + 1)) (n + 1)
  simp_rw [hsum]
  obtain ⟨C, hC⟩ := (hg (n + 1)).bound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k : ℂ ↦ |C| * (‖k‖ ^ 2)⁻¹) (cobounded ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun k : ℂ ↦ (‖k‖ ^ 2)⁻¹) (cobounded ℂ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_norm_cobounded_atTop)
    simpa only [mul_zero] using (tendsto_const_nhds (x := |C|)).mul h1
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hC, tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)] with k hkC hk1
  have hkpos : 0 < ‖k‖ := zero_lt_one.trans_le hk1
  rw [sub_zero, norm_mul, norm_pow]
  calc ‖k‖ ^ n * ‖g k - a₀ - ∑ j ∈ Finset.range (n + 1), c j / k ^ (j + 1)‖
      ≤ ‖k‖ ^ n * (C * ‖(k ^ (n + 1 + 1))⁻¹‖) :=
        mul_le_mul_of_nonneg_left hkC (pow_nonneg (norm_nonneg _) n)
    _ ≤ |C| * (‖k‖ ^ 2)⁻¹ := by
        rw [norm_inv, norm_pow]
        have hpow_eq : ‖k‖ ^ (n + 1 + 1) = ‖k‖ ^ n * ‖k‖ ^ 2 := by
          rw [← pow_add]
        calc ‖k‖ ^ n * (C * (‖k‖ ^ (n + 1 + 1))⁻¹)
            = C * ((‖k‖ ^ n * (‖k‖ ^ n)⁻¹) * (‖k‖ ^ 2)⁻¹) := by
                rw [hpow_eq, mul_inv]; ring
          _ = C * (‖k‖ ^ 2)⁻¹ := by
                rw [mul_inv_cancel₀ (pow_ne_zero n hkpos.ne'), one_mul]
          _ ≤ |C| * (‖k‖ ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_right (le_abs_self C) (inv_nonneg.mpr (sq_nonneg _))

public section

/-! ### Spatial $\overline{\partial}_z / \partial_z$ Equations (`\eqref{nu12.z}`) -/

/-- The spatial differential equations `\eqref{nu12.z}` satisfied in $z \in \mathbb{C}$ by the
inverse scattering solutions $(\nu_1(\cdot, k), \nu_2(\cdot, k))$:
$$\overline{\partial}_z \nu_1 = \frac{1}{2} u \nu_2, \qquad
(\partial_z + k) \nu_2 = \frac{1}{2} \overline{u} \nu_1.$$ -/
@[expose] def InverseSpatialEquation (u : 𝓢(ℂ, ℂ)) (k : ℂ) (ν₁ ν₂ : ℂ → ℂ) : Prop :=
  ContDiff ℝ 1 ν₁ ∧ ContDiff ℝ 1 ν₂ ∧
    (∀ z : ℂ, TauCeti.conjWirtingerDeriv ν₁ z 1 = (2 : ℂ)⁻¹ * u z * ν₂ z) ∧
    (∀ z : ℂ, TauCeti.wirtingerDeriv ν₂ z 1 + k * ν₂ z =
      (2 : ℂ)⁻¹ * starRingEnd ℂ (u z) * ν₁ z)

/-- Characterization lemma for `InverseSpatialEquation`. -/
theorem inverseSpatialEquation_iff (u : 𝓢(ℂ, ℂ)) (k : ℂ) (ν₁ ν₂ : ℂ → ℂ) :
    InverseSpatialEquation u k ν₁ ν₂ ↔
      ContDiff ℝ 1 ν₁ ∧ ContDiff ℝ 1 ν₂ ∧
        (∀ z : ℂ, TauCeti.conjWirtingerDeriv ν₁ z 1 = (2 : ℂ)⁻¹ * u z * ν₂ z) ∧
        (∀ z : ℂ, TauCeti.wirtingerDeriv ν₂ z 1 + k * ν₂ z =
          (2 : ℂ)⁻¹ * starRingEnd ℂ (u z) * ν₁ z) :=
  Iff.rfl

/-- At $u = 0$, the constant pair $(1, 0)$ satisfies `\eqref{nu12.z}` for every $k$. -/
theorem inverseSpatialEquation_zero (k : ℂ) :
    InverseSpatialEquation 0 k (fun _ ↦ 1) (fun _ ↦ 0) := by
  refine ⟨contDiff_const, contDiff_const, fun z ↦ ?_, fun z ↦ ?_⟩
  · simp [differentiableAt_const, DifferentiableAt.conjWirtingerDeriv_eq_zero]
  · simp

/-! ### Recursive Large-$|k|$ Coefficients for $\nu_1, \nu_2$
(`\eqref{nu.start}`–`\eqref{nu.23}`) -/

/-- The Schwartz function $z \mapsto |u(z)|^2 = u(z)\overline{u(z)}$. -/
@[expose] noncomputable def modSqSchwartz (u : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ) (SchwartzMap.conjSchwartz u)

/-- Defining formula for `modSqSchwartz`. -/
public theorem modSqSchwartz_def (u : 𝓢(ℂ, ℂ)) :
    modSqSchwartz u = SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ) (SchwartzMap.conjSchwartz u) :=
  rfl

/-- Pointwise evaluation of `modSqSchwartz`. -/
public theorem modSqSchwartz_apply (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    modSqSchwartz u z = u z * starRingEnd ℂ (u z) := by
  simp [modSqSchwartz_def, SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth,
    SchwartzMap.conjSchwartz_apply]

private lemma dbarInv_hasTemperateGrowth (f : 𝓢(ℂ, ℂ)) :
    (dbarInv f).HasTemperateGrowth :=
  SchwartzMap.hasTemperateGrowth_cauchyTransform f

private lemma dbarInv_add (f g : 𝓢(ℂ, ℂ)) (z : ℂ) :
    dbarInv ((f + g : 𝓢(ℂ, ℂ))) z = dbarInv f z + dbarInv g z :=
  SchwartzMap.cauchyTransform_add f g z

private lemma dbarInv_sub (f g : 𝓢(ℂ, ℂ)) (z : ℂ) :
    dbarInv ((f - g : 𝓢(ℂ, ℂ))) z = dbarInv f z - dbarInv g z :=
  SchwartzMap.cauchyTransform_sub f g z

private lemma dbarInv_const_mul (c : ℂ) (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    dbarInv ((c • f : 𝓢(ℂ, ℂ))) z = c * dbarInv f z := by
  simp only [dbarInv_apply, TauCeti.cauchyTransform_apply, smul_apply, smul_eq_mul]
  have hrew : (fun ζ : ℂ ↦ (z - ζ)⁻¹ * (c * f ζ)) =
      fun ζ : ℂ ↦ c * ((z - ζ)⁻¹ * f ζ) := by
    funext ζ; ring
  rw [hrew, integral_const_mul]
  ring

private lemma d_add (f g : 𝓢(ℂ, ℂ)) (z : ℂ) :
    SchwartzMap.wirtingerDerivCLM ℂ (f + g) z =
      SchwartzMap.wirtingerDerivCLM ℂ f z + SchwartzMap.wirtingerDerivCLM ℂ g z := by
  simp

private lemma d_sub (f g : 𝓢(ℂ, ℂ)) (z : ℂ) :
    SchwartzMap.wirtingerDerivCLM ℂ (f - g) z =
      SchwartzMap.wirtingerDerivCLM ℂ f z - SchwartzMap.wirtingerDerivCLM ℂ g z := by
  simp

private lemma d_const_mul (c : ℂ) (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    SchwartzMap.wirtingerDerivCLM ℂ (c • f) z =
      c * SchwartzMap.wirtingerDerivCLM ℂ f z := by
  simp [smul_eq_mul]

/-- The Schwartz function $\nu_{2,\ell} \in \mathcal{S}(\mathbb{C})$ defined recursively by
`\eqref{nu.start}`, `\eqref{nu2.recur}`, and `\eqref{nu1.recur}`:
$$\nu_{2,0} = \frac{1}{2}\overline{u}, \qquad
\nu_{2,\ell+1} =
\frac{1}{4}\overline{u}\,\overline{\partial}^{-1}(u \nu_{2,\ell}) - \partial \nu_{2,\ell}.$$ -/
@[expose] noncomputable def nu2Schwartz (u : 𝓢(ℂ, ℂ)) : ℕ → 𝓢(ℂ, ℂ)
  | 0 => (2 : ℂ)⁻¹ • SchwartzMap.conjSchwartz u
  | ℓ + 1 =>
      (4 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ) (nu2Schwartz u ℓ)))
        (SchwartzMap.conjSchwartz u) -
      SchwartzMap.wirtingerDerivCLM ℂ (nu2Schwartz u ℓ)

/-- Base case `ℓ = 0` for `nu2Schwartz`. -/
theorem nu2Schwartz_zero (u : 𝓢(ℂ, ℂ)) :
    nu2Schwartz u 0 = (2 : ℂ)⁻¹ • SchwartzMap.conjSchwartz u :=
  rfl

/-- Recursive step `ℓ + 1` for `nu2Schwartz`. -/
theorem nu2Schwartz_succ (u : 𝓢(ℂ, ℂ)) (ℓ : ℕ) :
    nu2Schwartz u (ℓ + 1) =
      (4 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ) (nu2Schwartz u ℓ)))
        (SchwartzMap.conjSchwartz u) -
      SchwartzMap.wirtingerDerivCLM ℂ (nu2Schwartz u ℓ) :=
  rfl

/-- The large-$|k|$ asymptotic expansion coefficient $\nu_{1,\ell}(z)$ of $\nu_1(z,k)$
(`\eqref{nu1.recur}`): $\nu_{1,\ell} = \frac{1}{2} \overline{\partial}^{-1}(u \nu_{2,\ell})$. -/
@[expose] noncomputable def nu1Coeff (u : 𝓢(ℂ, ℂ)) (ℓ : ℕ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ) (nu2Schwartz u ℓ)) z

/-- Defining formula for `nu1Coeff`. -/
theorem nu1Coeff_apply (u : 𝓢(ℂ, ℂ)) (ℓ : ℕ) (z : ℂ) :
    nu1Coeff u ℓ z =
      (2 : ℂ)⁻¹ * dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ) (nu2Schwartz u ℓ)) z :=
  rfl

/-- The large-$|k|$ asymptotic expansion coefficient $\nu_{2,\ell}(z)$ of $\nu_2(z,k)$
(`\eqref{nu.start}`, `\eqref{nu2.recur}`). -/
@[expose] noncomputable def nu2Coeff (u : 𝓢(ℂ, ℂ)) (ℓ : ℕ) (z : ℂ) : ℂ :=
  nu2Schwartz u ℓ z

/-- Defining formula for `nu2Coeff`. -/
theorem nu2Coeff_apply (u : 𝓢(ℂ, ℂ)) (ℓ : ℕ) (z : ℂ) :
    nu2Coeff u ℓ z = nu2Schwartz u ℓ z :=
  rfl

/-- Initial data `\eqref{nu.start}`: $\nu_{1,0} = \frac{1}{4} \overline{\partial}^{-1}(|u|^2)$. -/
theorem nu1_zero_eq (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    nu1Coeff u 0 z = (4 : ℂ)⁻¹ * dbarInv (modSqSchwartz u) z := by
  have h : SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ) (nu2Schwartz u 0) =
      (2 : ℂ)⁻¹ • modSqSchwartz u := by
    ext w
    simp [nu2Schwartz, modSqSchwartz_apply,
      SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth,
      SchwartzMap.conjSchwartz_apply, smul_eq_mul]
  rw [nu1Coeff_apply, h, dbarInv_const_mul]
  ring

/-- Initial data `\eqref{nu.start}`: $\nu_{2,0} = \frac{1}{2} \overline{u}$. -/
theorem nu2_zero_eq (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    nu2Coeff u 0 z = (2 : ℂ)⁻¹ * starRingEnd ℂ (u z) := by
  simp [nu2Coeff, nu2Schwartz, SchwartzMap.conjSchwartz_apply, smul_eq_mul]

/-- Recurrence `\eqref{nu2.recur}`:
$\nu_{2,\ell+1} = \frac{1}{2}\overline{u}\nu_{1,\ell} - \partial\nu_{2,\ell}$. -/
theorem nu2_succ_eq (u : 𝓢(ℂ, ℂ)) (ℓ : ℕ) (z : ℂ) :
    nu2Coeff u (ℓ + 1) z =
      (2 : ℂ)⁻¹ * starRingEnd ℂ (u z) * nu1Coeff u ℓ z -
        SchwartzMap.wirtingerDerivCLM ℂ (nu2Schwartz u ℓ) z := by
  rw [nu2Coeff_apply, nu2Schwartz_succ, nu1Coeff_apply]
  simp only [sub_apply, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply
      (dbarInv_hasTemperateGrowth (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ) (nu2Schwartz u ℓ))),
    SchwartzMap.conjSchwartz_apply, smul_eq_mul]
  ring

/-- Closed form `\eqref{nu.21}`: $\nu_{2,1} =
\frac{1}{8}\overline{u}\,\overline{\partial}^{-1}(|u|^2) - \frac{1}{2}\partial\overline{u}$. -/
theorem nu2_one_eq (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    nu2Coeff u 1 z =
      (8 : ℂ)⁻¹ * starRingEnd ℂ (u z) * dbarInv (modSqSchwartz u) z -
        (2 : ℂ)⁻¹ * SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u) z := by
  rw [nu2_succ_eq u 0 z, nu1_zero_eq u z]
  simp only [nu2Schwartz, d_const_mul]
  ring

/-- Closed form `\eqref{nu.11}`:
$\nu_{1,1} = \frac{1}{16}\overline{\partial}^{-1}(|u|^2 \overline{\partial}^{-1}(|u|^2))
- \frac{1}{4}\overline{\partial}^{-1}(u \partial\overline{u})$. -/
theorem nu1_one_eq (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    nu1Coeff u 1 z =
      (16 : ℂ)⁻¹ * dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u))
        (modSqSchwartz u)) z -
      (4 : ℂ)⁻¹ * dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) z := by
  have h : SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ) (nu2Schwartz u 1) =
      (8 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (modSqSchwartz u) -
      (2 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) := by
    ext w
    have h1 := nu2_one_eq u w
    dsimp only [nu2Coeff] at h1
    simp only [sub_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (dbarInv_hasTemperateGrowth _),
      modSqSchwartz_apply, smul_eq_mul, h1]
    ring
  rw [nu1Coeff, h, dbarInv_sub, dbarInv_const_mul, dbarInv_const_mul]
  ring

/-- Closed form `\eqref{nu.22}`:
$\nu_{2,2} =
\frac{1}{32}\overline{u}\,\overline{\partial}^{-1}(|u|^2 \overline{\partial}^{-1}(|u|^2))
- \frac{1}{8}\{\partial(\overline{u}\,\overline{\partial}^{-1}(|u|^2)) +
  \overline{u}\,\overline{\partial}^{-1}(u\partial\overline{u})\}
+ \frac{1}{2}\partial^2\overline{u}$. -/
theorem nu2_two_eq (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    nu2Coeff u 2 z =
      (32 : ℂ)⁻¹ * starRingEnd ℂ (u z) *
        dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (modSqSchwartz u)) z -
      (8 : ℂ)⁻¹ * (SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (SchwartzMap.conjSchwartz u)) z +
        starRingEnd ℂ (u z) * dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) z) +
      (2 : ℂ)⁻¹ * SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) z := by
  rw [nu2_succ_eq u 1 z, nu1_one_eq u z]
  have h1 : nu2Schwartz u 1 =
      (8 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u))
        (SchwartzMap.conjSchwartz u) -
      (2 : ℂ)⁻¹ • SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u) := by
    ext w
    have hw := nu2_one_eq u w
    dsimp only [nu2Coeff] at hw
    simp only [sub_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (dbarInv_hasTemperateGrowth _),
      SchwartzMap.conjSchwartz_apply, smul_eq_mul, hw]
    ring
  rw [h1, d_sub, d_const_mul, d_const_mul]
  ring

/-- Closed form `\eqref{nu.12}`:
$\nu_{1,2} = \frac{1}{64}\overline{\partial}^{-1}
(|u|^2\overline{\partial}^{-1}(|u|^2\overline{\partial}^{-1}(|u|^2)))
- \frac{1}{16}\{\overline{\partial}^{-1}(u\partial(\overline{u}\overline{\partial}^{-1}(|u|^2))) +
  \overline{\partial}^{-1}(|u|^2\overline{\partial}^{-1}(u\partial\overline{u}))\}
+ \frac{1}{4}\overline{\partial}^{-1}(u\partial^2\overline{u})$. -/
theorem nu1_two_eq (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    nu1Coeff u 2 z =
      (64 : ℂ)⁻¹ * dbarInv (SchwartzMap.smulLeftCLM ℂ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (modSqSchwartz u)))
        (modSqSchwartz u)) z -
      (16 : ℂ)⁻¹ * (dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (SchwartzMap.conjSchwartz u)))) z +
        dbarInv (SchwartzMap.smulLeftCLM ℂ
          (dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
            (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))))
          (modSqSchwartz u)) z) +
      (4 : ℂ)⁻¹ * dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)))) z := by
  have h : SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ) (nu2Schwartz u 2) =
      (32 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (modSqSchwartz u)))
        (modSqSchwartz u) -
      (8 : ℂ)⁻¹ • (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (SchwartzMap.conjSchwartz u))) +
        SchwartzMap.smulLeftCLM ℂ
          (dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
            (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))))
          (modSqSchwartz u)) +
      (2 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) := by
    ext w
    have hw := nu2_two_eq u w
    dsimp only [nu2Coeff] at hw
    simp only [add_apply, sub_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (dbarInv_hasTemperateGrowth _),
      modSqSchwartz_apply, smul_eq_mul, hw]
    ring
  rw [nu1Coeff, h, dbarInv_add, dbarInv_sub, dbarInv_const_mul, dbarInv_const_mul, dbarInv_add,
    dbarInv_const_mul]
  ring

/-- Closed form for $\nu_{2,3}$ from `\eqref{nu2.recur}` and `\eqref{nu1.recur}` (correcting the
three $u$ vs.\ $\overline{u}$ typos in `\eqref{nu.23}`, cf.\ `\eqref{I2.expand.1}`). -/
theorem nu2_three_eq (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    nu2Coeff u 3 z =
      (128 : ℂ)⁻¹ * starRingEnd ℂ (u z) * dbarInv (SchwartzMap.smulLeftCLM ℂ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (modSqSchwartz u)))
        (modSqSchwartz u)) z -
      (32 : ℂ)⁻¹ * (starRingEnd ℂ (u z) * dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (SchwartzMap.conjSchwartz u)))) z +
        starRingEnd ℂ (u z) * dbarInv (SchwartzMap.smulLeftCLM ℂ
          (dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
            (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))))
          (modSqSchwartz u)) z +
        SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.smulLeftCLM ℂ
          (dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (modSqSchwartz u)))
          (SchwartzMap.conjSchwartz u)) z) +
      (8 : ℂ)⁻¹ * (starRingEnd ℂ (u z) * dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)))) z +
        SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (SchwartzMap.conjSchwartz u))) z +
        SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.smulLeftCLM ℂ
          (dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
            (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))))
          (SchwartzMap.conjSchwartz u)) z) -
      (2 : ℂ)⁻¹ * SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) z := by
  rw [nu2_succ_eq u 2 z, nu1_two_eq u z]
  have h2 : nu2Schwartz u 2 =
      (32 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (modSqSchwartz u)))
        (SchwartzMap.conjSchwartz u) -
      (8 : ℂ)⁻¹ • (SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (SchwartzMap.conjSchwartz u)) +
        SchwartzMap.smulLeftCLM ℂ
          (dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
            (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))))
          (SchwartzMap.conjSchwartz u)) +
      (2 : ℂ)⁻¹ • SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) := by
    ext w
    have hw := nu2_two_eq u w
    dsimp only [nu2Coeff] at hw
    simp only [add_apply, sub_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (dbarInv_hasTemperateGrowth _),
      SchwartzMap.conjSchwartz_apply, smul_eq_mul, hw]
    ring
  rw [h2, d_add, d_sub, d_const_mul, d_const_mul, d_add, d_const_mul]
  ring

/-! ### Recursive Large-$|k|$ Coefficients for $\nu_1^\sharp, \nu_2^\sharp$
(`\eqref{nusharp.start}`–`\eqref{nus.23}`) -/

/-- The Schwartz function $\nu_{2,\ell}^\sharp \in \mathcal{S}(\mathbb{C})$ obtained by replacing
$u \mapsto \overline{u}$, $\overline{\partial}^{-1} \mapsto -\overline{\partial}^{-1}$, and
$\partial \mapsto -\partial$ (Appendix A.2 of `arXiv:2511.20579v1`):
$$\nu_{2,0}^\sharp = \frac{1}{2} u, \qquad
\nu_{2,\ell+1}^\sharp = -\frac{1}{4} u\,\overline{\partial}^{-1}(\overline{u}\nu_{2,\ell}^\sharp) +
\partial\nu_{2,\ell}^\sharp.$$ -/
@[expose] noncomputable def nu2SharpSchwartz (u : 𝓢(ℂ, ℂ)) : ℕ → 𝓢(ℂ, ℂ)
  | 0 => (2 : ℂ)⁻¹ • u
  | ℓ + 1 =>
      -(4 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
          (nu2SharpSchwartz u ℓ)))
        u +
      SchwartzMap.wirtingerDerivCLM ℂ (nu2SharpSchwartz u ℓ)

/-- Base case `ℓ = 0` for `nu2SharpSchwartz`. -/
theorem nu2SharpSchwartz_zero (u : 𝓢(ℂ, ℂ)) :
    nu2SharpSchwartz u 0 = (2 : ℂ)⁻¹ • u :=
  rfl

/-- Recursive step `ℓ + 1` for `nu2SharpSchwartz`. -/
theorem nu2SharpSchwartz_succ (u : 𝓢(ℂ, ℂ)) (ℓ : ℕ) :
    nu2SharpSchwartz u (ℓ + 1) =
      -(4 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
          (nu2SharpSchwartz u ℓ)))
        u +
      SchwartzMap.wirtingerDerivCLM ℂ (nu2SharpSchwartz u ℓ) :=
  rfl

/-- The large-$|k|$ asymptotic coefficient $\nu_{1,\ell}^\sharp(z)$ of $\nu_1^\sharp(-z, k)$:
$\nu_{1,\ell}^\sharp = -\frac{1}{2}\overline{\partial}^{-1}(\overline{u}\nu_{2,\ell}^\sharp)$. -/
@[expose] noncomputable def nu1SharpCoeff (u : 𝓢(ℂ, ℂ)) (ℓ : ℕ) (z : ℂ) : ℂ :=
  -(2 : ℂ)⁻¹ * dbarInv (SchwartzMap.smulLeftCLM ℂ
    (SchwartzMap.conjSchwartz u : ℂ → ℂ) (nu2SharpSchwartz u ℓ)) z

/-- Defining formula for `nu1SharpCoeff`. -/
theorem nu1SharpCoeff_apply (u : 𝓢(ℂ, ℂ)) (ℓ : ℕ) (z : ℂ) :
    nu1SharpCoeff u ℓ z =
      -(2 : ℂ)⁻¹ * dbarInv (SchwartzMap.smulLeftCLM ℂ
        (SchwartzMap.conjSchwartz u : ℂ → ℂ) (nu2SharpSchwartz u ℓ)) z :=
  rfl

/-- The large-$|k|$ asymptotic coefficient $\nu_{2,\ell}^\sharp(z)$ of $\nu_2^\sharp(-z, k)$. -/
@[expose] noncomputable def nu2SharpCoeff (u : 𝓢(ℂ, ℂ)) (ℓ : ℕ) (z : ℂ) : ℂ :=
  nu2SharpSchwartz u ℓ z

/-- Defining formula for `nu2SharpCoeff`. -/
theorem nu2SharpCoeff_apply (u : 𝓢(ℂ, ℂ)) (ℓ : ℕ) (z : ℂ) :
    nu2SharpCoeff u ℓ z = nu2SharpSchwartz u ℓ z :=
  rfl

/-- Initial data `\eqref{nusharp.start}`:
$\nu_{1,0}^\sharp = -\frac{1}{4}\overline{\partial}^{-1}(|u|^2)$. -/
theorem nu1Sharp_zero_eq (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    nu1SharpCoeff u 0 z = -(4 : ℂ)⁻¹ * dbarInv (modSqSchwartz u) z := by
  have h : SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ) (nu2SharpSchwartz u 0) =
      (2 : ℂ)⁻¹ • modSqSchwartz u := by
    ext w
    simp [nu2SharpSchwartz, modSqSchwartz_apply,
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
      SchwartzMap.conjSchwartz_apply, smul_eq_mul]
    ring
  rw [nu1SharpCoeff, h, dbarInv_const_mul]
  ring

/-- Initial data `\eqref{nusharp.start}`: $\nu_{2,0}^\sharp = \frac{1}{2} u$. -/
theorem nu2Sharp_zero_eq (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    nu2SharpCoeff u 0 z = (2 : ℂ)⁻¹ * u z := by
  simp [nu2SharpCoeff, nu2SharpSchwartz, smul_eq_mul]

/-- Dual recurrence relation:
$\nu_{2,\ell+1}^\sharp = \frac{1}{2} u \nu_{1,\ell}^\sharp + \partial \nu_{2,\ell}^\sharp$. -/
theorem nu2Sharp_succ_eq (u : 𝓢(ℂ, ℂ)) (ℓ : ℕ) (z : ℂ) :
    nu2SharpCoeff u (ℓ + 1) z =
      (2 : ℂ)⁻¹ * u z * nu1SharpCoeff u ℓ z +
        SchwartzMap.wirtingerDerivCLM ℂ (nu2SharpSchwartz u ℓ) z := by
  simp only [nu2SharpCoeff, nu2SharpSchwartz, nu1SharpCoeff, add_apply,
    smul_apply, SchwartzMap.smulLeftCLM_apply_apply (dbarInv_hasTemperateGrowth _),
    smul_eq_mul]
  ring

/-- Closed form `\eqref{nus12.1}`:
$\nu_{2,1}^\sharp = -\frac{1}{8} u \overline{\partial}^{-1}(|u|^2) + \frac{1}{2}\partial u$. -/
theorem nu2Sharp_one_eq (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    nu2SharpCoeff u 1 z =
      -(8 : ℂ)⁻¹ * u z * dbarInv (modSqSchwartz u) z +
        (2 : ℂ)⁻¹ * SchwartzMap.wirtingerDerivCLM ℂ u z := by
  rw [nu2Sharp_succ_eq u 0 z, nu1Sharp_zero_eq u z]
  simp only [nu2SharpSchwartz, d_const_mul]
  ring

/-- Closed form `\eqref{nus12.1}`:
$\nu_{1,1}^\sharp = \frac{1}{16}\overline{\partial}^{-1}(|u|^2\overline{\partial}^{-1}(|u|^2))
- \frac{1}{4}\overline{\partial}^{-1}(\overline{u}\partial u)$. -/
theorem nu1Sharp_one_eq (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    nu1SharpCoeff u 1 z =
      (16 : ℂ)⁻¹ * dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u))
        (modSqSchwartz u)) z -
      (4 : ℂ)⁻¹ * dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ u)) z := by
  have h : SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ) (nu2SharpSchwartz u 1) =
      -(8 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (modSqSchwartz u) +
      (2 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ u) := by
    ext w
    have hw := nu2Sharp_one_eq u w
    dsimp only [nu2SharpCoeff] at hw
    simp only [add_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (dbarInv_hasTemperateGrowth _),
      modSqSchwartz_apply, SchwartzMap.conjSchwartz_apply, smul_eq_mul, hw]
    ring
  rw [nu1SharpCoeff, h, dbarInv_add, dbarInv_const_mul, dbarInv_const_mul]
  ring

/-- Closed form `\eqref{nus2.2}`:
$\nu_{2,2}^\sharp = \frac{1}{32}u\overline{\partial}^{-1}(|u|^2\overline{\partial}^{-1}(|u|^2))
- \frac{1}{8}\partial(u\overline{\partial}^{-1}(|u|^2))
- \frac{1}{8}u\overline{\partial}^{-1}(\overline{u}\partial u) + \frac{1}{2}\partial^2 u$. -/
theorem nu2Sharp_two_eq (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    nu2SharpCoeff u 2 z =
      (32 : ℂ)⁻¹ * u z *
        dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (modSqSchwartz u)) z -
      (8 : ℂ)⁻¹ * SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) u) z -
      (8 : ℂ)⁻¹ * u z * dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ u)) z +
      (2 : ℂ)⁻¹ * SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.wirtingerDerivCLM ℂ u) z := by
  rw [nu2Sharp_succ_eq u 1 z, nu1Sharp_one_eq u z]
  have h1 : nu2SharpSchwartz u 1 =
      -(8 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) u +
      (2 : ℂ)⁻¹ • SchwartzMap.wirtingerDerivCLM ℂ u := by
    ext w
    have hw := nu2Sharp_one_eq u w
    dsimp only [nu2SharpCoeff] at hw
    simp only [add_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (dbarInv_hasTemperateGrowth _),
      smul_eq_mul, hw]
    ring
  rw [h1, d_add, d_const_mul, d_const_mul]
  ring

/-- Closed form `\eqref{nus1.2}`:
$\nu_{1,2}^\sharp = -\frac{1}{64}\overline{\partial}^{-1}
(|u|^2\overline{\partial}^{-1}(|u|^2\overline{\partial}^{-1}(|u|^2)))
+ \frac{1}{16}\{\overline{\partial}^{-1}(\overline{u}\partial(u\overline{\partial}^{-1}(|u|^2))) +
  \overline{\partial}^{-1}(|u|^2\overline{\partial}^{-1}(\overline{u}\partial u))\}
- \frac{1}{4}\overline{\partial}^{-1}(\overline{u}\partial^2 u)$. -/
theorem nu1Sharp_two_eq (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    nu1SharpCoeff u 2 z =
      -(64 : ℂ)⁻¹ * dbarInv (SchwartzMap.smulLeftCLM ℂ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (modSqSchwartz u)))
        (modSqSchwartz u)) z +
      (16 : ℂ)⁻¹ * (dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) u))) z +
        dbarInv (SchwartzMap.smulLeftCLM ℂ
          (dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
            (SchwartzMap.wirtingerDerivCLM ℂ u)))
          (modSqSchwartz u)) z) -
      (4 : ℂ)⁻¹ * dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ u))) z := by
  have h : SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ) (nu2SharpSchwartz u 2) =
      (32 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (modSqSchwartz u)))
        (modSqSchwartz u) -
      (8 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) u)) -
      (8 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
          (SchwartzMap.wirtingerDerivCLM ℂ u)))
        (modSqSchwartz u) +
      (2 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ u)) := by
    ext w
    have hw := nu2Sharp_two_eq u w
    dsimp only [nu2SharpCoeff] at hw
    simp only [add_apply, sub_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (dbarInv_hasTemperateGrowth _),
      modSqSchwartz_apply, SchwartzMap.conjSchwartz_apply, smul_eq_mul, hw]
    ring
  rw [nu1SharpCoeff, h, dbarInv_add, dbarInv_sub, dbarInv_sub, dbarInv_const_mul,
    dbarInv_const_mul, dbarInv_const_mul, dbarInv_const_mul]
  ring

/-- Closed form `\eqref{nus.23}`:
$\nu_{2,3}^\sharp = -\frac{1}{128}u\overline{\partial}^{-1}
(|u|^2\overline{\partial}^{-1}(|u|^2\overline{\partial}^{-1}(|u|^2)))
+ \frac{1}{32}\{
  u\overline{\partial}^{-1}(\overline{u}\partial(u\overline{\partial}^{-1}(|u|^2))) +
  u\overline{\partial}^{-1}(|u|^2\overline{\partial}^{-1}(\overline{u}\partial u)) +
  \partial(u\overline{\partial}^{-1}(|u|^2\overline{\partial}^{-1}(|u|^2)))\}
- \frac{1}{8}\{u\overline{\partial}^{-1}(\overline{u}\partial^2 u) +
  \partial^2(u\overline{\partial}^{-1}(|u|^2)) +
  \partial(u\overline{\partial}^{-1}(\overline{u}\partial u))\}
+ \frac{1}{2}\partial^3 u$. -/
theorem nu2Sharp_three_eq (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    nu2SharpCoeff u 3 z =
      -(128 : ℂ)⁻¹ * u z * dbarInv (SchwartzMap.smulLeftCLM ℂ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (modSqSchwartz u)))
        (modSqSchwartz u)) z +
      (32 : ℂ)⁻¹ * (u z * dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) u))) z +
        u z * dbarInv (SchwartzMap.smulLeftCLM ℂ
          (dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
            (SchwartzMap.wirtingerDerivCLM ℂ u)))
          (modSqSchwartz u)) z +
        SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.smulLeftCLM ℂ
          (dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (modSqSchwartz u)))
          u) z) -
      (8 : ℂ)⁻¹ * (u z * dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ u))) z +
        SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) u)) z +
        SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.smulLeftCLM ℂ
          (dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
            (SchwartzMap.wirtingerDerivCLM ℂ u)))
          u) z) +
      (2 : ℂ)⁻¹ * SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ u)) z := by
  rw [nu2Sharp_succ_eq u 2 z, nu1Sharp_two_eq u z]
  have h2 : nu2SharpSchwartz u 2 =
      (32 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (modSqSchwartz u))) u -
      (8 : ℂ)⁻¹ • SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) u) -
      (8 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
          (SchwartzMap.wirtingerDerivCLM ℂ u))) u +
      (2 : ℂ)⁻¹ • SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.wirtingerDerivCLM ℂ u) := by
    ext w
    have hw := nu2Sharp_two_eq u w
    dsimp only [nu2SharpCoeff] at hw
    simp only [add_apply, sub_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (dbarInv_hasTemperateGrowth _),
      smul_eq_mul, hw]
    ring
  rw [h2, d_add, d_sub, d_sub, d_const_mul, d_const_mul, d_const_mul, d_const_mul]
  ring

/-! ### Linking `\eqref{nu12.z}` (`InverseSpatialEquation`) to the Recursive Coefficients -/

/-- Uniqueness of the constant term and all $k^{-(\ell+1)}$ coefficients in a large-$|k|$
asymptotic expansion `HasAsymptoticExpansion`. -/
theorem HasAsymptoticExpansion.coeff_unique {g : ℂ → ℂ} {a₀ a₀' : ℂ} {c c' : ℕ → ℂ}
    (hf : HasAsymptoticExpansion g a₀ c) (hg : HasAsymptoticExpansion g a₀' c') :
    a₀ = a₀' ∧ ∀ m : ℕ, c m = c' m := by
  have ha0 : a₀ = a₀' := by
    have hinv_lim : ∀ M : ℝ, Tendsto (fun k : ℂ ↦ M * ‖k‖⁻¹) (cobounded ℂ) (𝓝 0) := by
      intro M
      have h0 : Tendsto (fun k : ℂ ↦ M * ‖k‖⁻¹) (cobounded ℂ) (𝓝 (M * 0)) :=
        (tendsto_norm_cobounded_atTop.inv_tendsto_atTop).const_mul M
      rwa [mul_zero] at h0
    have h0f : Tendsto (fun k : ℂ ↦ g k - a₀) (cobounded ℂ) (𝓝 0) := by
      have ho := hf 0
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add, pow_one] at ho
      rw [tendsto_zero_iff_norm_tendsto_zero]
      obtain ⟨C, hC⟩ := ho.bound
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hinv_lim (max C 0))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [hC, tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with k hk hkpos
      rw [norm_inv] at hk
      exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (inv_nonneg.mpr hkpos.le))
    have h0g : Tendsto (fun k : ℂ ↦ g k - a₀') (cobounded ℂ) (𝓝 0) := by
      have ho := hg 0
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add, pow_one] at ho
      rw [tendsto_zero_iff_norm_tendsto_zero]
      obtain ⟨C, hC⟩ := ho.bound
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hinv_lim (max C 0))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [hC, tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with k hk hkpos
      rw [norm_inv] at hk
      exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (inv_nonneg.mpr hkpos.le))
    have hlimf : Tendsto g (cobounded ℂ) (𝓝 a₀) := by
      simpa only [sub_add_cancel, zero_add] using h0f.add (tendsto_const_nhds (x := a₀))
    have hlimg : Tendsto g (cobounded ℂ) (𝓝 a₀') := by
      simpa only [sub_add_cancel, zero_add] using h0g.add (tendsto_const_nhds (x := a₀'))
    exact tendsto_nhds_unique hlimf hlimg
  refine ⟨ha0, fun m ↦ ?_⟩
  refine Nat.strongRecOn m fun m ih ↦ ?_
  have hdiff : (fun k : ℂ ↦ (c m - c' m) / k ^ (m + 1)) =O[cobounded ℂ]
      fun k : ℂ ↦ (k ^ (m + 1 + 1))⁻¹ := by
    have hsub := (hg (m + 1)).sub (hf (m + 1))
    have hrew : (fun k : ℂ ↦
        (g k - a₀' - ∑ j ∈ Finset.range (m + 1), c' j / k ^ (j + 1)) -
        (g k - a₀ - ∑ j ∈ Finset.range (m + 1), c j / k ^ (j + 1))) =
        fun k : ℂ ↦ (c m - c' m) / k ^ (m + 1) := by
      funext k
      rw [ha0, Finset.sum_range_succ, Finset.sum_range_succ]
      have hprev : ∑ j ∈ Finset.range m, c' j / k ^ (j + 1) =
          ∑ j ∈ Finset.range m, c j / k ^ (j + 1) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ih j (Finset.mem_range.mp hj)]
      rw [hprev]
      ring
    rw [hrew] at hsub
    exact hsub
  obtain ⟨C, hC⟩ := hdiff.bound
  have hconst_tendsto : Tendsto (fun _ : ℂ ↦ c m - c' m) (cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hinv_lim : Tendsto (fun k : ℂ ↦ max C 0 * ‖k‖⁻¹) (cobounded ℂ) (𝓝 0) := by
      have h0 : Tendsto (fun k : ℂ ↦ max C 0 * ‖k‖⁻¹) (cobounded ℂ) (𝓝 (max C 0 * 0)) :=
        (tendsto_norm_cobounded_atTop.inv_tendsto_atTop).const_mul (max C 0)
      rwa [mul_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hC, tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with k hk hkpos
    rw [norm_div, norm_pow, norm_inv, norm_pow] at hk
    have hpow_eq : ‖k‖ ^ (m + 1 + 1) = ‖k‖ ^ (m + 1) * ‖k‖ := by rw [pow_succ]
    rw [hpow_eq, mul_inv] at hk
    have hmul := mul_le_mul_of_nonneg_left hk (pow_nonneg hkpos.le (m + 1))
    rw [mul_div_cancel₀ _ (pow_ne_zero (m + 1) hkpos.ne')] at hmul
    calc ‖c m - c' m‖
        ≤ ‖k‖ ^ (m + 1) * (C * ((‖k‖ ^ (m + 1))⁻¹ * ‖k‖⁻¹)) := hmul
      _ = C * ((‖k‖ ^ (m + 1) * (‖k‖ ^ (m + 1))⁻¹) * ‖k‖⁻¹) := by ring
      _ = C * ‖k‖⁻¹ := by
          rw [mul_inv_cancel₀ (pow_ne_zero (m + 1) hkpos.ne'), one_mul]
      _ ≤ max C 0 * ‖k‖⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (inv_nonneg.mpr hkpos.le)
  exact sub_eq_zero.mp (tendsto_nhds_unique (a := c m - c' m) (b := 0)
    (tendsto_const_nhds (x := c m - c' m)) hconst_tendsto)

/-- The recursive asymptotic coefficients `nu1Coeff` and `nu2Coeff` satisfy the spatial
$\overline{\partial}_z$ / $\partial_z$ recurrence system derived from `\eqref{nu12.z}`
(`\eqref{nu.start}`–`\eqref{nu1.recur}`). -/
theorem nuCoeff_satisfies_recurrence_pde (u : 𝓢(ℂ, ℂ)) (ℓ : ℕ) (z : ℂ) :
    TauCeti.conjWirtingerDeriv (nu1Coeff u ℓ) z 1 = (2 : ℂ)⁻¹ * u z * nu2Coeff u ℓ z ∧
      nu2Coeff u 0 z = (2 : ℂ)⁻¹ * starRingEnd ℂ (u z) ∧
      TauCeti.wirtingerDeriv (nu2Coeff u ℓ) z 1 + nu2Coeff u (ℓ + 1) z =
        (2 : ℂ)⁻¹ * starRingEnd ℂ (u z) * nu1Coeff u ℓ z := by
  refine ⟨?_, nu2_zero_eq u z, ?_⟩
  · have hrew : nu1Coeff u ℓ =
        fun w : ℂ ↦ (2 : ℂ)⁻¹ * dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
          (nu2Schwartz u ℓ)) w := funext (nu1Coeff_apply u ℓ)
    rw [hrew]
    have hc : DifferentiableAt ℝ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ) (nu2Schwartz u ℓ))) z :=
      ((SchwartzMap.contDiff_cauchyTransform _).differentiable (by simp)).differentiableAt
    rw [TauCeti.conjWirtingerDeriv_apply]
    have hfd : HasFDerivAt
        (fun w : ℂ ↦ (2 : ℂ)⁻¹ * dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
          (nu2Schwartz u ℓ)) w)
        ((2 : ℂ)⁻¹ • fderiv ℝ (dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
          (nu2Schwartz u ℓ))) z) z :=
      hc.hasFDerivAt.const_mul (2 : ℂ)⁻¹
    rw [hfd.fderiv]
    simp only [smul_apply, smul_eq_mul]
    have hdbar := dbar_dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ) (nu2Schwartz u ℓ)) z
    rw [TauCeti.conjWirtingerDeriv_apply] at hdbar
    calc (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * (fderiv ℝ (dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
            (nu2Schwartz u ℓ))) z 1) +
          Complex.I * ((2 : ℂ)⁻¹ * (fderiv ℝ (dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
            (nu2Schwartz u ℓ))) z (Complex.I * 1))))
        = (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ • ((fderiv ℝ (dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
            (nu2Schwartz u ℓ))) z) 1 +
          Complex.I • (fderiv ℝ (dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
            (nu2Schwartz u ℓ))) z) (Complex.I • 1))) := by
          simp only [smul_eq_mul, mul_one]; ring
      _ = (2 : ℂ)⁻¹ * (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ) (nu2Schwartz u ℓ)) z := by
          rw [hdbar]
      _ = (2 : ℂ)⁻¹ * u z * nu2Coeff u ℓ z := by
          rw [SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth, smul_eq_mul,
            nu2Coeff_apply]
          ring
  · rw [nu2_succ_eq u ℓ z]
    have hd_eq : TauCeti.wirtingerDeriv (nu2Coeff u ℓ) z 1 =
        SchwartzMap.wirtingerDerivCLM ℂ (nu2Schwartz u ℓ) z := by
      have hrew : nu2Coeff u ℓ = (nu2Schwartz u ℓ : ℂ → ℂ) := funext (nu2Coeff_apply u ℓ)
      rw [hrew, SchwartzMap.wirtingerDerivCLM_apply]
    rw [hd_eq]
    ring

/-- **Derivation of `\eqref{nu.start}`–`\eqref{nu1.recur}` from `\eqref{nu12.z}`**:
if $(\nu_1(\cdot, k), \nu_2(\cdot, k))$ solves `InverseSpatialEquation u k` (`\eqref{nu12.z}`)
and admits Schwartz large-$|k|$ asymptotic expansions $\nu_1(z, k) \sim 1 + \sum_{\ell \ge 0}
c_{1,\ell}(z) k^{-(\ell+1)}$ and $\nu_2(z, k) \sim \sum_{\ell \ge 0} c_{2,\ell}(z) k^{-(\ell+1)}$
commuting with $\overline{\partial}_z$ and $\partial_z$, then $c_{1,\ell} = \nu_{1,\ell}$ and
$c_{2,\ell} = \nu_{2,\ell}$ for all $\ell \in \mathbb{N}$. -/
theorem inverseSpatialEquation_uniqueness_of_asymptotic_coeffs {u : 𝓢(ℂ, ℂ)}
    {ν₁ ν₂ : ℂ → ℂ → ℂ}
    (hspatial : ∀ k : ℂ, InverseSpatialEquation u k (fun z ↦ ν₁ z k) (fun z ↦ ν₂ z k))
    {c₁ c₂ : ℕ → 𝓢(ℂ, ℂ)}
    (hasy1 : ∀ z : ℂ, HasAsymptoticExpansion (ν₁ z) 1 (fun ℓ ↦ c₁ ℓ z))
    (hasy2 : ∀ z : ℂ, HasAsymptoticExpansion (ν₂ z) 0 (fun ℓ ↦ c₂ ℓ z))
    (hasy_dbar1 : ∀ z : ℂ, HasAsymptoticExpansion
      (fun k : ℂ ↦ TauCeti.conjWirtingerDeriv (fun w ↦ ν₁ w k) z 1) 0
      (fun ℓ ↦ TauCeti.conjWirtingerDeriv (c₁ ℓ) z 1))
    (hasy_d2 : ∀ z : ℂ, HasAsymptoticExpansion
      (fun k : ℂ ↦ TauCeti.wirtingerDeriv (fun w ↦ ν₂ w k) z 1) 0
      (fun ℓ ↦ TauCeti.wirtingerDeriv (c₂ ℓ) z 1)) :
    ∀ (ℓ : ℕ) (z : ℂ), c₁ ℓ z = nu1Coeff u ℓ z ∧ c₂ ℓ z = nu2Coeff u ℓ z := by
  have hdbar_rel : ∀ (ℓ : ℕ) (z : ℂ),
      TauCeti.conjWirtingerDeriv (c₁ ℓ) z 1 = (2 : ℂ)⁻¹ * u z * c₂ ℓ z := by
    intro ℓ z
    have hrhs : HasAsymptoticExpansion (fun k : ℂ ↦ (2 : ℂ)⁻¹ * u z * ν₂ z k) 0
        (fun j ↦ (2 : ℂ)⁻¹ * u z * c₂ j z) := by
      simpa using (hasy2 z).const_mul ((2 : ℂ)⁻¹ * u z)
    have heq_fn : (fun k : ℂ ↦ TauCeti.conjWirtingerDeriv (fun w ↦ ν₁ w k) z 1) =
        fun k : ℂ ↦ (2 : ℂ)⁻¹ * u z * ν₂ z k := by
      funext k
      exact (hspatial k).2.2.1 z
    have hlhs := hasy_dbar1 z
    rw [heq_fn] at hlhs
    exact (hlhs.coeff_unique hrhs).2 ℓ
  have hc1_from_c2 : ∀ (ℓ : ℕ) (z : ℂ),
      c₁ ℓ z = (2 : ℂ)⁻¹ * dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ) (c₂ ℓ)) z := by
    intro ℓ z
    have hinv := SchwartzMap.cauchyTransform_conjWirtingerDeriv (c₁ ℓ) z
    have hd_eq : SchwartzMap.conjWirtingerDerivCLM ℂ (c₁ ℓ) =
        (2 : ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ) (c₂ ℓ) := by
      ext w
      rw [SchwartzMap.conjWirtingerDerivCLM_apply, smul_apply,
        SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth, smul_eq_mul, hdbar_rel ℓ w]
      ring
    rw [hd_eq, ← dbarInv_apply, dbarInv_const_mul] at hinv
    exact hinv.symm
  have hk_nu2 : ∀ z : ℂ, HasAsymptoticExpansion (fun k : ℂ ↦ k * ν₂ z k) (c₂ 0 z)
      (fun ℓ ↦ c₂ (ℓ + 1) z) := by
    intro z N
    have hN1 := hasy2 z (N + 1)
    obtain ⟨C, hC⟩ := hN1.bound
    rw [isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [hC, tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with k hk hkpos
    have hk_ne : k ≠ 0 := norm_pos_iff.mp hkpos
    have hrew : k * ν₂ z k - c₂ 0 z - ∑ j ∈ Finset.range N, c₂ (j + 1) z / k ^ (j + 1) =
        k * (ν₂ z k - 0 - ∑ j ∈ Finset.range (N + 1), c₂ j z / k ^ (j + 1)) := by
      have h0 : k * (c₂ 0 z * k⁻¹) = c₂ 0 z := by
        rw [mul_comm (c₂ 0 z) k⁻¹, ← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]
      have hsum : k * ∑ j ∈ Finset.range N, c₂ (j + 1) z / k ^ (j + 1 + 1) =
          ∑ j ∈ Finset.range N, c₂ (j + 1) z / k ^ (j + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ']
        field_simp [hk_ne]
      rw [Finset.sum_range_succ', zero_add, pow_one, div_eq_mul_inv]
      calc k * ν₂ z k - c₂ 0 z - ∑ j ∈ Finset.range N, c₂ (j + 1) z / k ^ (j + 1)
          = k * ν₂ z k - k * (c₂ 0 z * k⁻¹) -
              k * ∑ j ∈ Finset.range N, c₂ (j + 1) z / k ^ (j + 1 + 1) := by rw [h0, hsum]
        _ = k * (ν₂ z k - 0 - (∑ j ∈ Finset.range N, c₂ (j + 1) z / k ^ (j + 1 + 1) +
              c₂ 0 z * k⁻¹)) := by ring
    rw [norm_inv, norm_pow] at hk
    rw [hrew, norm_mul, norm_inv, norm_pow]
    rw [pow_succ'] at hk
    rw [mul_inv] at hk
    calc ‖k‖ * ‖ν₂ z k - 0 - ∑ j ∈ Finset.range (N + 1), c₂ j z / k ^ (j + 1)‖
        ≤ ‖k‖ * (C * (‖k‖⁻¹ * (‖k‖ ^ (N + 1))⁻¹)) :=
          mul_le_mul_of_nonneg_left hk hkpos.le
      _ = C * ((‖k‖ * ‖k‖⁻¹) * (‖k‖ ^ (N + 1))⁻¹) := by ring
      _ = C * (‖k‖ ^ (N + 1))⁻¹ := by rw [mul_inv_cancel₀ hkpos.ne', one_mul]
  have hd_rel : ∀ z : ℂ,
      c₂ 0 z = (2 : ℂ)⁻¹ * starRingEnd ℂ (u z) ∧
      ∀ ℓ : ℕ, TauCeti.wirtingerDeriv (c₂ ℓ) z 1 + c₂ (ℓ + 1) z =
        (2 : ℂ)⁻¹ * starRingEnd ℂ (u z) * c₁ ℓ z := by
    intro z
    have hlhs := (hasy_d2 z).add (hk_nu2 z)
    have hrhs : HasAsymptoticExpansion
        (fun k : ℂ ↦ (2 : ℂ)⁻¹ * starRingEnd ℂ (u z) * ν₁ z k)
        ((2 : ℂ)⁻¹ * starRingEnd ℂ (u z))
        (fun ℓ ↦ (2 : ℂ)⁻¹ * starRingEnd ℂ (u z) * c₁ ℓ z) := by
      simpa using (hasy1 z).const_mul ((2 : ℂ)⁻¹ * starRingEnd ℂ (u z))
    have heq_fn : (fun k : ℂ ↦
        TauCeti.wirtingerDeriv (fun w ↦ ν₂ w k) z 1 + k * ν₂ z k) =
        fun k : ℂ ↦ (2 : ℂ)⁻¹ * starRingEnd ℂ (u z) * ν₁ z k := by
      funext k
      exact (hspatial k).2.2.2 z
    rw [heq_fn, zero_add] at hlhs
    exact hlhs.coeff_unique hrhs
  have hc2_schwartz : ∀ ℓ : ℕ, c₂ ℓ = nu2Schwartz u ℓ := by
    intro ℓ
    induction ℓ with
    | zero =>
      ext z
      rw [(hd_rel z).1, nu2Schwartz_zero, smul_apply, SchwartzMap.conjSchwartz_apply, smul_eq_mul]
    | succ ℓ ih =>
      ext z
      have hstep := (hd_rel z).2 ℓ
      have hc1_eq : c₁ ℓ z = nu1Coeff u ℓ z := by
        rw [hc1_from_c2 ℓ z, ih, nu1Coeff_apply]
      have hd_eq : TauCeti.wirtingerDeriv (c₂ ℓ) z 1 =
          SchwartzMap.wirtingerDerivCLM ℂ (nu2Schwartz u ℓ) z := by
        rw [ih, SchwartzMap.wirtingerDerivCLM_apply]
      rw [hd_eq, hc1_eq] at hstep
      have hsucc := nu2_succ_eq u ℓ z
      rw [nu2Coeff_apply] at hsucc
      linear_combination hstep - hsucc
  intro ℓ z
  refine ⟨?_, ?_⟩
  · rw [hc1_from_c2 ℓ z, hc2_schwartz ℓ, nu1Coeff_apply]
  · rw [hc2_schwartz ℓ, nu2Coeff_apply]

end

end Papers.arxiv_2511_20579
