module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Alcala, Yat Tin Chow, Mahesh Sunkula,
   "Stochastic Moving Anchor Algorithms and a Popov's Scheme with Moving Anchor",
   arXiv:2506.07290, https://arxiv.org/abs/2506.07290. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07290.DeterministicEAGV
public import Papers.arxiv_2506_07290.StochasticOracle

/-!
# Stochastic Moving-Anchor Extra-Anchored Gradient (EAG-V): Conditional Lyapunov Descent

This module formalizes the conditional Lyapunov descent inequality for the stochastic moving-anchor
extra-anchored gradient (EAG-V) method from Section 4 of Alcala, Chow, and Sunkula, *Stochastic
Moving Anchor Algorithms and a Popov's Scheme with Moving Anchor* (`arXiv:2506.07290v1`), using
standard Lean axioms, building on `StochasticOracle` and `DeterministicEAGV`.

## Main declarations

- `Papers.arxiv_2506_07290.expectedLyapunovDiffStep`,
  `Papers.arxiv_2506_07290.stochEagvTrajectory`,
  `Papers.arxiv_2506_07290.stochEagvLyapunovProc`,
  `Papers.arxiv_2506_07290.stochEagvHalfCondVar`: single-step discrete Lyapunov expectation,
  canonical trajectory `(z^k, z̄^k)`, stochastic Lyapunov process `V_k`, and half-step conditional
  variance.
- `Papers.arxiv_2506_07290.expectedLyapunovDiffStep_ge_repaired`,
  `Papers.arxiv_2506_07290.stochastic_descent_lemma_repaired`: conditional Lyapunov descent
  inequality for Lemma 4.4 retaining the explicit `-A_k * (Var(z^k) + 𝔼[Var(z^{k+1/2}) | ℱ^k])`
  variance terms.

## Source correspondence

Anchored to `main.tex` (`arXiv:2506.07290v1`):

- `\label{stoch_fxnal}`, `\label{stochastic_descent_lemma}` (lines 330–551):
  `stochEagvTrajectory`, `stochEagvLyapunovProc`, `stochEagvHalfCondVar`,
  `expectedLyapunovDiffStep_ge_repaired`, `stochastic_descent_lemma_repaired`.

## Formalization notes

In the proof of Lemma 4.4 (`\label{stochastic_descent_lemma}`, `main.tex` lines 330–551),
expanding `A_k ‖G(z^k)‖^2 - A_k ‖G_{i_k^1}(z^k)‖^2` in conditional expectation yields
`-A_k * Var(z^k)`, and bounding the half-step variance term yields
`-A_k * 𝔼[Var(z^{k+1/2}) | ℱ^k]`. The explicit conditional descent inequality proved in
`stochastic_descent_lemma_repaired` retains both terms: `-A_k * (1 + 2 * α_k * R) * Var(z^k)`
and `-A_k * (1 + 2 * α_k * R / (1 - β_k)) * 𝔼[Var(z^{k+1/2}) | ℱ^k]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2506_07290

/-! ### Conditional Lyapunov descent (Lemma 4.4) -/

section ConditionalDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-- Exact single-step discrete expectation over all `N^3` triples `(i₁, i₂, i₃) ∈ (Fin N)^3`
of the difference `V_k(z, z̄) - V_{k+1}(z^{k+1}, z̄^{k+1})`. -/
def expectedLyapunovDiffStep (O : StochasticOracle H N) (zStar : H) (α c δ : ℕ → ℝ) (k : ℕ)
    (z zBar : H) : ℝ :=
  let A := eagvA α stdBeta
  let B := eagvB stdBeta
  let γk := stochEagvGamma O.K_G_bar B c δ k
  eagvLyapunov O.G zStar A B c k z zBar -
    ((N : ℝ) ^ 3)⁻¹ * ∑ t : Fin N × Fin N × Fin N,
      let zn := stochEagvNext O.comp (α k) (stdBeta k) z zBar t.1 t.2.1
      let zbn := stochEagvAnchorNext O.comp γk zBar zn t.2.2
      eagvLyapunov O.G zStar A B c (k + 1) zn zbn

/-- Definitional unfolding of `expectedLyapunovDiffStep`. -/
@[simp, grind =]
theorem expectedLyapunovDiffStep_def (O : StochasticOracle H N) (zStar : H) (α c δ : ℕ → ℝ)
    (k : ℕ) (z zBar : H) :
    expectedLyapunovDiffStep O zStar α c δ k z zBar =
      eagvLyapunov O.G zStar (eagvA α stdBeta) (eagvB stdBeta) c k z zBar -
        ((N : ℝ) ^ 3)⁻¹ * ∑ t : Fin N × Fin N × Fin N,
          let zn := stochEagvNext O.comp (α k) (stdBeta k) z zBar t.1 t.2.1
          let zbn := stochEagvAnchorNext O.comp
            (stochEagvGamma O.K_G_bar (eagvB stdBeta) c δ k) zBar zn t.2.2
          eagvLyapunov O.G zStar (eagvA α stdBeta) (eagvB stdBeta) c (k + 1) zn zbn := by
  rfl

/-- Helper identity for the discrete average over `(Fin N)^3`:
`((N : ℝ) ^ 3)⁻¹ * ∑ (i₁, i₂, i₃), g i₁ i₂ i₃ = (N⁻¹) ∑ i₁, (N⁻¹) ∑ i₂, (N⁻¹) ∑ i₃, g i₁ i₂ i₃`. -/
private lemma avg_triples_eq (g : Fin N → Fin N → Fin N → ℝ) :
    ((N : ℝ) ^ 3)⁻¹ * ∑ t : Fin N × Fin N × Fin N, g t.1 t.2.1 t.2.2 =
      (N : ℝ)⁻¹ * ∑ i₁ : Fin N, (N : ℝ)⁻¹ * ∑ i₂ : Fin N, (N : ℝ)⁻¹ * ∑ i₃ : Fin N, g i₁ i₂ i₃ := by
  have h1 :
      (∑ t : Fin N × Fin N × Fin N, g t.1 t.2.1 t.2.2) =
        ∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ i₃ : Fin N, g i₁ i₂ i₃ := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Fintype.sum_prod_type]
  rw [h1]
  have hinv : ((N : ℝ) ^ 3)⁻¹ = (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) := by
    rw [pow_three, mul_inv, mul_inv]
  rw [hinv, Finset.mul_sum]
  simp_rw [Finset.mul_sum, mul_assoc]

/-- Anchor-part nonnegativity for a fixed `zn`: averaging `c_k ‖z* - z̄‖^2 - c_{k+1} ‖z* - z̄'‖^2 +
B_{k+1} γ̃_{k} ⟨G_{i₃}(zn), G(zn)⟩` over `i₃ : Fin N` is nonnegative whenever
`γ̃_{k} = B_{k+1} / (c_{k+1} K_G_bar (1 + 1 / δ_k))`. -/
private lemma stoch_anchor_part_nonneg (O : StochasticOracle H N) {c₀ : ℝ} {B δ : ℕ → ℝ} {k : ℕ}
    (hc₀ : 0 < c₀) (hδ : ∀ j, 0 < δ j) (zStar zBar zn : H) :
    let c := eagvC c₀ δ
    let γk := stochEagvGamma O.K_G_bar B c δ k
    0 ≤ (N : ℝ)⁻¹ * ∑ i₃ : Fin N,
      (c k * ‖zStar - zBar‖ ^ 2 -
          c (k + 1) * ‖zStar - stochEagvAnchorNext O.comp γk zBar zn i₃‖ ^ 2 +
        B (k + 1) * γk * inner ℝ (O.comp i₃ zn) (O.G zn)) := by
  intro c γk
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr O.hN_pos
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hKG_pos : 0 < O.K_G_bar := lt_of_lt_of_le one_pos O.one_le_K_G_bar
  have hck1_pos : 0 < c (k + 1) := eagvC_pos hc₀ (fun j ↦ (hδ j).le) (k + 1)
  have hδk : 0 < δ k := hδ k
  have h1δ_pos : 0 < 1 + δ k := by linarith
  have hinv_pos : 0 < 1 + 1 / δ k := by positivity
  have hck_eq : c k = c (k + 1) * (1 + δ k) := by
    change eagvC c₀ δ k = eagvC c₀ δ (k + 1) * (1 + δ k)
    rw [eagvC_succ]
    field_simp
  have hyoung : ∀ i₃ : Fin N,
      ‖zStar - stochEagvAnchorNext O.comp γk zBar zn i₃‖ ^ 2 ≤
        (1 + δ k) * ‖zStar - zBar‖ ^ 2 + (1 + 1 / δ k) * ‖γk • O.comp i₃ zn‖ ^ 2 := by
    intro i₃
    have hsplit : zStar - stochEagvAnchorNext O.comp γk zBar zn i₃ =
        (zStar - zBar) - γk • O.comp i₃ zn := by
      rw [stochEagvAnchorNext_def]
      abel
    rw [hsplit, norm_sub_sq_real]
    have hcs : -inner ℝ (zStar - zBar) (γk • O.comp i₃ zn) ≤
        ‖zStar - zBar‖ * ‖γk • O.comp i₃ zn‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hsq_nonneg :
        0 ≤ (Real.sqrt (δ k) * ‖zStar - zBar‖ -
            (1 / Real.sqrt (δ k)) * ‖γk • O.comp i₃ zn‖) ^ 2 := sq_nonneg _
    have hsq_id :
        (Real.sqrt (δ k) * ‖zStar - zBar‖ -
            (1 / Real.sqrt (δ k)) * ‖γk • O.comp i₃ zn‖) ^ 2 =
          δ k * ‖zStar - zBar‖ ^ 2 - 2 * (‖zStar - zBar‖ * ‖γk • O.comp i₃ zn‖) +
            (1 / δ k) * ‖γk • O.comp i₃ zn‖ ^ 2 := by
      have hsqrt_ne : Real.sqrt (δ k) ≠ 0 := (Real.sqrt_pos.mpr hδk).ne'
      have hsqrt_sq : Real.sqrt (δ k) ^ 2 = δ k := Real.sq_sqrt hδk.le
      calc (Real.sqrt (δ k) * ‖zStar - zBar‖ -
              (1 / Real.sqrt (δ k)) * ‖γk • O.comp i₃ zn‖) ^ 2
          = (Real.sqrt (δ k) ^ 2) * ‖zStar - zBar‖ ^ 2 -
              2 * (Real.sqrt (δ k) * (1 / Real.sqrt (δ k))) *
                (‖zStar - zBar‖ * ‖γk • O.comp i₃ zn‖) +
              (1 / (Real.sqrt (δ k) ^ 2)) * ‖γk • O.comp i₃ zn‖ ^ 2 := by ring
        _ = δ k * ‖zStar - zBar‖ ^ 2 - 2 * (‖zStar - zBar‖ * ‖γk • O.comp i₃ zn‖) +
              (1 / δ k) * ‖γk • O.comp i₃ zn‖ ^ 2 := by
            rw [hsqrt_sq, mul_one_div_cancel hsqrt_ne, mul_one]
    linarith
  have hterm_ge : ∀ i₃ : Fin N,
      B (k + 1) * γk * inner ℝ (O.comp i₃ zn) (O.G zn) -
          c (k + 1) * (1 + 1 / δ k) * γk ^ 2 * ‖O.comp i₃ zn‖ ^ 2 ≤
        c k * ‖zStar - zBar‖ ^ 2 -
          c (k + 1) * ‖zStar - stochEagvAnchorNext O.comp γk zBar zn i₃‖ ^ 2 +
          B (k + 1) * γk * inner ℝ (O.comp i₃ zn) (O.G zn) := by
    intro i₃
    have hnorm : ‖γk • O.comp i₃ zn‖ ^ 2 = γk ^ 2 * ‖O.comp i₃ zn‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hyi := hyoung i₃
    rw [hnorm] at hyi
    have hmul : c (k + 1) * ‖zStar - stochEagvAnchorNext O.comp γk zBar zn i₃‖ ^ 2 ≤
        c k * ‖zStar - zBar‖ ^ 2 + c (k + 1) * (1 + 1 / δ k) * γk ^ 2 * ‖O.comp i₃ zn‖ ^ 2 := by
      rw [hck_eq]
      nlinarith [hyi, hck1_pos.le]
    linarith
  have hsum_ge :
      (N : ℝ)⁻¹ * ∑ i₃ : Fin N,
          (B (k + 1) * γk * inner ℝ (O.comp i₃ zn) (O.G zn) -
            c (k + 1) * (1 + 1 / δ k) * γk ^ 2 * ‖O.comp i₃ zn‖ ^ 2) ≤
        (N : ℝ)⁻¹ * ∑ i₃ : Fin N,
          (c k * ‖zStar - zBar‖ ^ 2 -
            c (k + 1) * ‖zStar - stochEagvAnchorNext O.comp γk zBar zn i₃‖ ^ 2 +
            B (k + 1) * γk * inner ℝ (O.comp i₃ zn) (O.G zn)) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i₃ _ ↦ hterm_ge i₃) (by positivity)
  refine le_trans ?_ hsum_ge
  rw [Finset.sum_sub_distrib, mul_sub, sub_nonneg]
  have hinner_avg :
      (N : ℝ)⁻¹ * ∑ i₃ : Fin N, B (k + 1) * γk * inner ℝ (O.comp i₃ zn) (O.G zn) =
        B (k + 1) * γk * ‖O.G zn‖ ^ 2 := by
    rw [← Finset.mul_sum, ← sum_inner, O.sum_comp_eq, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    field_simp
  have hsq_avg :
      (N : ℝ)⁻¹ * ∑ i₃ : Fin N, c (k + 1) * (1 + 1 / δ k) * γk ^ 2 * ‖O.comp i₃ zn‖ ^ 2 ≤
        c (k + 1) * (1 + 1 / δ k) * γk ^ 2 * O.K_G_bar * ‖O.G zn‖ ^ 2 := by
    have havg := O.hsecond_moment zn
    have hCG_le : O.C_G zn ≤ O.K_G_bar := by
      rw [O.K_G_bar_def]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast O.hN_pos
      have hCG0 : 0 ≤ O.C_G zn := by linarith [O.hCG_ge_one zn]
      exact (O.hCG_le_bar zn).trans (le_mul_of_one_le_left (le_trans hCG0 (O.hCG_le_bar zn)) hN1)
    have hsm2 : (N : ℝ)⁻¹ * ∑ i₃ : Fin N, ‖O.comp i₃ zn‖ ^ 2 ≤ O.K_G_bar * ‖O.G zn‖ ^ 2 :=
      havg.trans (mul_le_mul_of_nonneg_right hCG_le (sq_nonneg _))
    rw [← Finset.mul_sum]
    have hcoeff_nonneg : 0 ≤ c (k + 1) * (1 + 1 / δ k) * γk ^ 2 := by positivity
    calc (N : ℝ)⁻¹ * (c (k + 1) * (1 + 1 / δ k) * γk ^ 2 * ∑ i₃ : Fin N, ‖O.comp i₃ zn‖ ^ 2)
        = (c (k + 1) * (1 + 1 / δ k) * γk ^ 2) *
            ((N : ℝ)⁻¹ * ∑ i₃ : Fin N, ‖O.comp i₃ zn‖ ^ 2) := by ring
      _ ≤ (c (k + 1) * (1 + 1 / δ k) * γk ^ 2) * (O.K_G_bar * ‖O.G zn‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsm2 hcoeff_nonneg
      _ = c (k + 1) * (1 + 1 / δ k) * γk ^ 2 * O.K_G_bar * ‖O.G zn‖ ^ 2 := by ring
  have hmatch :
      c (k + 1) * (1 + 1 / δ k) * γk ^ 2 * O.K_G_bar = B (k + 1) * γk := by
    dsimp only [γk]
    rw [stochEagvGamma_def]
    have hKG_ne : O.K_G_bar ≠ 0 := hKG_pos.ne'
    have hck1_ne : c (k + 1) ≠ 0 := hck1_pos.ne'
    have hinv_ne : 1 + 1 / δ k ≠ 0 := hinv_pos.ne'
    field_simp
  rw [hinner_avg]
  calc (N : ℝ)⁻¹ * ∑ i₃ : Fin N, c (k + 1) * (1 + 1 / δ k) * γk ^ 2 * ‖O.comp i₃ zn‖ ^ 2
      ≤ c (k + 1) * (1 + 1 / δ k) * γk ^ 2 * O.K_G_bar * ‖O.G zn‖ ^ 2 := hsq_avg
    _ = B (k + 1) * γk * ‖O.G zn‖ ^ 2 := by rw [hmatch]

/-- Pointwise algebraic identity for the `I`-part of `V_k(z, z̄) - V_{k+1}(zn, zbn)` for a
single sample `(i₁, i₂)` (before taking expectation or dropping the nonnegative monotonicity and
squared terms). -/
private lemma stoch_I_part_identity (O : StochasticOracle H N) {R α₀ : ℝ} {β : ℕ → ℝ} {k : ℕ}
    (hR : 0 < R) (hβ : ∀ j, β j ∈ Set.Ioo 0 1)
    (hα : eagvGenAlpha R α₀ β k ∈ Set.Ioo 0 (1 / R))
    (z zBar : H) (i₁ i₂ : Fin N) :
    let α := eagvGenAlpha R α₀ β
    let A := eagvA α β
    let B := eagvB β
    let zh := stochEagvHalf O.comp (α k) (β k) z zBar i₁
    let zn := stochEagvNext O.comp (α k) (β k) z zBar i₁ i₂
    let g0 := O.G z
    let gh := O.G zh
    let g1 := O.G zn
    let g2c := O.comp i₂ zh
    let x := α k ^ 2 * R ^ 2
    let t := (1 - x - β k) / (1 - β k)
    A k * ‖g0‖ ^ 2 + B k * inner ℝ g0 (z - zBar) -
        A (k + 1) * ‖g1‖ ^ 2 - B (k + 1) * inner ℝ g1 (zn - zBar) =
      (B k / β k) * inner ℝ (g0 - g1) (z - zn) +
        (A k * ‖gh - g0‖ ^ 2 - (A k / x) * ‖gh - g1‖ ^ 2) +
        (A k / (x * (1 - x))) * ‖(1 - x) • gh - t • g1‖ ^ 2 +
        2 * A k * inner ℝ (gh - g2c) g0 +
        (2 * A k / (1 - β k)) * inner ℝ (g2c - gh) g1 := by
  intro α A B zh zn g0 gh g1 g2c x t
  have hβk_pos : 0 < β k := (hβ k).1
  have hβk_lt : β k < 1 := (hβ k).2
  have h1_sub_βk : 0 < 1 - β k := sub_pos.mpr hβk_lt
  have hβk1_pos : 0 < β (k + 1) := (hβ (k + 1)).1
  have hαk_pos : 0 < α k := hα.1
  have hαk_lt : α k < 1 / R := hα.2
  have hαR_lt : α k * R < 1 := (lt_div_iff₀ hR).mp hαk_lt
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hx_lt : x < 1 := by
    have h0 : 0 ≤ α k * R := mul_nonneg hαk_pos.le hR.le
    dsimp only [x]
    nlinarith
  have h1_sub_x : 0 < 1 - x := sub_pos.mpr hx_lt
  set w := z - zBar
  have hz_sub_zn : z - zn = β k • w + α k • g2c := by
    dsimp only [zn, w, g2c]
    rw [stochEagvNext_def]
    module
  have hzn_sub_zBar : zn - zBar = (1 - β k) • w - α k • g2c := by
    dsimp only [zn, w, g2c]
    rw [stochEagvNext_def]
    module
  have hmono_expand :
      (B k / β k) * inner ℝ (g0 - g1) (z - zn) =
        B k * inner ℝ g0 w - B k * inner ℝ g1 w +
          2 * A k * inner ℝ g0 g2c - 2 * A k * inner ℝ g1 g2c := by
    have hAk_eq : A k = α k / (2 * β k) * B k := by
      dsimp only [A]
      rw [eagvA_def]
    rw [hz_sub_zn, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_sub_left, inner_sub_left, hAk_eq]
    have hβ_ne : β k ≠ 0 := hβk_pos.ne'
    field_simp
    ring
  have hB_next_expand :
      B (k + 1) * inner ℝ g1 (zn - zBar) =
        B k * inner ℝ g1 w - (2 * A k * β k / (1 - β k)) * inner ℝ g1 g2c := by
    have hBk1_eq : B (k + 1) = B k / (1 - β k) := by
      dsimp only [B]
      rw [eagvB_succ]
    have hAk_eq : A k = α k / (2 * β k) * B k := by
      dsimp only [A]
      rw [eagvA_def]
    rw [hzn_sub_zBar, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hBk1_eq, hAk_eq]
    have hβ_ne : β k ≠ 0 := hβk_pos.ne'
    have h1β_ne : 1 - β k ≠ 0 := h1_sub_βk.ne'
    field_simp
  have hAk1_eq :
      A (k + 1) = A k * (1 - x - β k ^ 2) / ((1 - β k) ^ 2 * (1 - x)) := by
    change eagvA α β (k + 1) = eagvA α β k * (1 - x - β k ^ 2) / ((1 - β k) ^ 2 * (1 - x))
    rw [eagvA_def, eagvA_def, eagvB_succ]
    have hα_succ :
        α (k + 1) = α k * β (k + 1) * (1 - x - β k ^ 2) / (β k * (1 - β k) * (1 - x)) := by
      dsimp only [α, x]
      rw [eagvGenAlpha_succ]
    rw [hα_succ]
    have hβ_ne : β k ≠ 0 := hβk_pos.ne'
    have hβ1_ne : β (k + 1) ≠ 0 := hβk1_pos.ne'
    have h1β_ne : 1 - β k ≠ 0 := h1_sub_βk.ne'
    have h1x_ne : 1 - x ≠ 0 := h1_sub_x.ne'
    field_simp
  have hsq_expand :
      ‖(1 - x) • gh - t • g1‖ ^ 2 =
        (1 - x) ^ 2 * ‖gh‖ ^ 2 - 2 * (1 - x) * t * inner ℝ gh g1 + t ^ 2 * ‖g1‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg h1_sub_x.le,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have hgh_g0 : ‖gh - g0‖ ^ 2 = ‖gh‖ ^ 2 - 2 * inner ℝ g0 gh + ‖g0‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hgh_g1 : ‖gh - g1‖ ^ 2 = ‖gh‖ ^ 2 - 2 * inner ℝ gh g1 + ‖g1‖ ^ 2 :=
    norm_sub_sq_real gh g1
  have hi_gh_g2c_g0 : inner ℝ (gh - g2c) g0 = inner ℝ g0 gh - inner ℝ g0 g2c := by
    rw [inner_sub_left, real_inner_comm gh g0, real_inner_comm g2c g0]
  have hi_g2c_gh_g1 : inner ℝ (g2c - gh) g1 = inner ℝ g1 g2c - inner ℝ gh g1 := by
    rw [inner_sub_left, real_inner_comm g2c g1]
  rw [hmono_expand, hB_next_expand, hsq_expand, hgh_g0, hgh_g1, hi_gh_g2c_g0, hi_g2c_gh_g1, hAk1_eq]
  dsimp only [t]
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have h1x_ne : 1 - x ≠ 0 := h1_sub_x.ne'
  have h1β_ne : 1 - β k ≠ 0 := h1_sub_βk.ne'
  field_simp
  ring

/-- Core deterministic conditional expectation inequality (over the `N^3` triples `(i₁, i₂, i₃)`):
`E[V_k - V_{k+1} | z, z̄] ≥ -A_k (1 + 2 α_k R) Var(z)`
`- A_k (1 + 2 α_k R / (1 - β_k)) E[Var(z^{k+1/2}) | z, z̄]`. -/
theorem expectedLyapunovDiffStep_ge_repaired (O : StochasticOracle H N)
    {α₀ c₀ : ℝ} {δ : ℕ → ℝ} {k : ℕ}
    (hα₀ : α₀ ∈ Set.Ioo 0 (eagvEta O.R O.K_G_bar))
    (hc₀ : 0 < c₀) (hδ : ∀ j, 0 < δ j) (zStar z zBar : H) :
    let α := eagvAlpha O.R α₀;
    let A := eagvA α stdBeta;
    let c := eagvC c₀ δ;
    let EVarHalf := (N : ℝ)⁻¹ * ∑ i₁ : Fin N,
      oracleVar O (stochEagvHalf O.comp (α k) (stdBeta k) z zBar i₁);
    -A k * (1 + 2 * α k * O.R) * oracleVar O z -
        A k * (1 + 2 * α k * O.R / (1 - stdBeta k)) * EVarHalf ≤
      expectedLyapunovDiffStep O zStar α c δ k z zBar := by
  intro α A c EVarHalf
  set B := eagvB stdBeta
  set γk := stochEagvGamma O.K_G_bar B c δ k
  have hR_pos : 0 < O.R := O.hR_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr O.hN_pos
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hα₀_wide : α₀ ∈ Set.Ioo 0 (3 / (4 * O.R)) :=
    ⟨hα₀.1, lt_of_lt_of_le hα₀.2 (eagvEta_le_three_div_four_mul hR_pos O.one_le_K_G_bar)⟩
  have hα_gen : ∀ j, eagvGenAlpha O.R α₀ stdBeta j = α j :=
    eagvGenAlpha_stdBeta_eq_eagvAlpha hR_pos hα₀_wide
  have hαk_mem : α k ∈ Set.Ioo 0 (1 / O.R) := eagvAlpha_mem_Ioo_inv hR_pos hα₀_wide k
  have hαk_pos : 0 < α k := hαk_mem.1
  have hβk_mem : stdBeta k ∈ Set.Ioo 0 1 := stdBeta_mem_Ioo k
  have h1_sub_βk : 0 < 1 - stdBeta k := sub_pos.mpr hβk_mem.2
  have hAk_pos : 0 < A k := eagvA_pos hαk_pos stdBeta_mem_Ioo
  have hBk_pos : 0 < B k := eagvB_pos (fun j ↦ (stdBeta_mem_Ioo j).2) k
  set x := α k ^ 2 * O.R ^ 2
  have hx_pos : 0 < x := by positivity
  have hαR_lt : α k * O.R < 1 := (lt_div_iff₀ hR_pos).mp hαk_mem.2
  have hx_lt : x < 1 := by
    have h0 : 0 ≤ α k * O.R := mul_nonneg hαk_pos.le hR_pos.le
    dsimp only [x]
    nlinarith
  have h1_sub_x : 0 < 1 - x := sub_pos.mpr hx_lt
  let I_fn : Fin N → Fin N → ℝ := fun i₁ i₂ ↦
    let zn := stochEagvNext O.comp (α k) (stdBeta k) z zBar i₁ i₂
    A k * ‖O.G z‖ ^ 2 + B k * inner ℝ (O.G z) (z - zBar) -
      A (k + 1) * ‖O.G zn‖ ^ 2 - B (k + 1) * inner ℝ (O.G zn) (zn - zBar)
  let II_fn : Fin N → Fin N → Fin N → ℝ := fun i₁ i₂ i₃ ↦
    let zn := stochEagvNext O.comp (α k) (stdBeta k) z zBar i₁ i₂
    let zbn := stochEagvAnchorNext O.comp γk zBar zn i₃
    c k * ‖zStar - zBar‖ ^ 2 - c (k + 1) * ‖zStar - zbn‖ ^ 2 +
      B (k + 1) * γk * inner ℝ (O.comp i₃ zn) (O.G zn)
  have hsplit_triple : ∀ i₁ i₂ i₃ : Fin N,
      eagvLyapunov O.G zStar A B c k z zBar -
          eagvLyapunov O.G zStar A B c (k + 1)
            (stochEagvNext O.comp (α k) (stdBeta k) z zBar i₁ i₂)
            (stochEagvAnchorNext O.comp γk zBar
              (stochEagvNext O.comp (α k) (stdBeta k) z zBar i₁ i₂) i₃) =
        I_fn i₁ i₂ + II_fn i₁ i₂ i₃ := by
    intro i₁ i₂ i₃
    set zn := stochEagvNext O.comp (α k) (stdBeta k) z zBar i₁ i₂
    set zbn := stochEagvAnchorNext O.comp γk zBar zn i₃
    have hzbn : zn - zbn = (zn - zBar) - γk • O.comp i₃ zn := by
      dsimp only [zbn]
      rw [stochEagvAnchorNext_def]
      abel
    have hinn : inner ℝ (O.G zn) (zn - zbn) =
        inner ℝ (O.G zn) (zn - zBar) - γk * inner ℝ (O.G zn) (O.comp i₃ zn) := by
      rw [hzbn, inner_sub_right, real_inner_smul_right]
    dsimp only [I_fn, II_fn]
    rw [eagvLyapunov_def, eagvLyapunov_def, hinn, real_inner_comm (O.G zn) (O.comp i₃ zn)]
    ring
  have hdiff_split :
      expectedLyapunovDiffStep O zStar α c δ k z zBar =
        ((N : ℝ)⁻¹ * ∑ i₁ : Fin N, (N : ℝ)⁻¹ * ∑ i₂ : Fin N, I_fn i₁ i₂) +
          ((N : ℝ)⁻¹ * ∑ i₁ : Fin N, (N : ℝ)⁻¹ * ∑ i₂ : Fin N,
            (N : ℝ)⁻¹ * ∑ i₃ : Fin N, II_fn i₁ i₂ i₃) := by
    have hconst :
        eagvLyapunov O.G zStar A B c k z zBar =
          (N : ℝ)⁻¹ * ∑ i₁ : Fin N, (N : ℝ)⁻¹ * ∑ i₂ : Fin N, (N : ℝ)⁻¹ * ∑ _i₃ : Fin N,
            eagvLyapunov O.G zStar A B c k z zBar := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    dsimp only [expectedLyapunovDiffStep]
    change eagvLyapunov O.G zStar A B c k z zBar -
        ((N : ℝ) ^ 3)⁻¹ * ∑ t : Fin N × Fin N × Fin N,
          eagvLyapunov O.G zStar A B c (k + 1)
            (stochEagvNext O.comp (α k) (stdBeta k) z zBar t.1 t.2.1)
            (stochEagvAnchorNext O.comp γk zBar
              (stochEagvNext O.comp (α k) (stdBeta k) z zBar t.1 t.2.1) t.2.2) = _
    rw [avg_triples_eq (fun i₁ i₂ i₃ ↦
      eagvLyapunov O.G zStar A B c (k + 1)
        (stochEagvNext O.comp (α k) (stdBeta k) z zBar i₁ i₂)
        (stochEagvAnchorNext O.comp γk zBar
          (stochEagvNext O.comp (α k) (stdBeta k) z zBar i₁ i₂) i₃))]
    nth_rw 1 [hconst]
    have hsub1 :
        ∀ i₁ i₂, ((N : ℝ)⁻¹ * ∑ _i₃ : Fin N, eagvLyapunov O.G zStar A B c k z zBar) -
            ((N : ℝ)⁻¹ * ∑ i₃ : Fin N, eagvLyapunov O.G zStar A B c (k + 1)
              (stochEagvNext O.comp (α k) (stdBeta k) z zBar i₁ i₂)
              (stochEagvAnchorNext O.comp γk zBar
                (stochEagvNext O.comp (α k) (stdBeta k) z zBar i₁ i₂) i₃)) =
          I_fn i₁ i₂ + ((N : ℝ)⁻¹ * ∑ i₃ : Fin N, II_fn i₁ i₂ i₃) := by
      intro i₁ i₂
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hsum_split :
          (∑ i₃ : Fin N, (eagvLyapunov O.G zStar A B c k z zBar -
              eagvLyapunov O.G zStar A B c (k + 1)
                (stochEagvNext O.comp (α k) (stdBeta k) z zBar i₁ i₂)
                (stochEagvAnchorNext O.comp γk zBar
                  (stochEagvNext O.comp (α k) (stdBeta k) z zBar i₁ i₂) i₃))) =
            ∑ i₃ : Fin N, (I_fn i₁ i₂ + II_fn i₁ i₂ i₃) :=
        Finset.sum_congr rfl fun i₃ _ ↦ hsplit_triple i₁ i₂ i₃
      rw [hsum_split, Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      congr 1
      field_simp
    have hstep1 :
        ((N : ℝ)⁻¹ * ∑ i₁ : Fin N, (N : ℝ)⁻¹ * ∑ i₂ : Fin N, (N : ℝ)⁻¹ * ∑ _i₃ : Fin N,
            eagvLyapunov O.G zStar A B c k z zBar) -
          ((N : ℝ)⁻¹ * ∑ i₁ : Fin N, (N : ℝ)⁻¹ * ∑ i₂ : Fin N, (N : ℝ)⁻¹ * ∑ i₃ : Fin N,
            eagvLyapunov O.G zStar A B c (k + 1)
              (stochEagvNext O.comp (α k) (stdBeta k) z zBar i₁ i₂)
              (stochEagvAnchorNext O.comp γk zBar
                (stochEagvNext O.comp (α k) (stdBeta k) z zBar i₁ i₂) i₃)) =
          (N : ℝ)⁻¹ * ∑ i₁ : Fin N, (N : ℝ)⁻¹ * ∑ i₂ : Fin N,
            (I_fn i₁ i₂ + (N : ℝ)⁻¹ * ∑ i₃ : Fin N, II_fn i₁ i₂ i₃) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i₂ _ ↦ hsub1 i₁ i₂
    rw [hstep1]
    simp only [Finset.sum_add_distrib, mul_add]
  have hII_nonneg :
      0 ≤ (N : ℝ)⁻¹ * ∑ i₁ : Fin N, (N : ℝ)⁻¹ * ∑ i₂ : Fin N,
        (N : ℝ)⁻¹ * ∑ i₃ : Fin N, II_fn i₁ i₂ i₃ := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i₁ _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i₂ _ ↦ ?_))
    simpa only [II_fn] using
      stoch_anchor_part_nonneg O hc₀ hδ zStar zBar
        (stochEagvNext O.comp (α k) (stdBeta k) z zBar i₁ i₂)
  have hI_avg_ge :
      -A k * (1 + 2 * α k * O.R) * oracleVar O z -
          A k * (1 + 2 * α k * O.R / (1 - stdBeta k)) * EVarHalf ≤
        (N : ℝ)⁻¹ * ∑ i₁ : Fin N, (N : ℝ)⁻¹ * ∑ i₂ : Fin N, I_fn i₁ i₂ := by
    have hI_pw : ∀ i₁ i₂ : Fin N,
        let zh := stochEagvHalf O.comp (α k) (stdBeta k) z zBar i₁
        let g0 := O.G z
        let gh := O.G zh
        let g1c := O.comp i₁ z
        let g2c := O.comp i₂ zh
        A k * ‖gh - g0‖ ^ 2 - A k * ‖g2c - g1c‖ ^ 2 +
            2 * A k * inner ℝ (gh - g2c) g0 +
            (2 * A k / (1 - stdBeta k)) * inner ℝ (g2c - gh)
              (O.G (z + stdBeta k • (zBar - z) - α k • gh)) -
            (2 * A k / (1 - stdBeta k)) * (α k * O.R) * ‖g2c - gh‖ ^ 2 ≤
          I_fn i₁ i₂ := by
      intro i₁ i₂
      dsimp only []
      set zh := stochEagvHalf O.comp (α k) (stdBeta k) z zBar i₁
      set zn := stochEagvNext O.comp (α k) (stdBeta k) z zBar i₁ i₂
      set g0 := O.G z
      set gh := O.G zh
      set g1 := O.G zn
      set g1c := O.comp i₁ z
      set g2c := O.comp i₂ zh
      set zn_det := z + stdBeta k • (zBar - z) - α k • gh
      set g1_det := O.G zn_det
      have hid := stoch_I_part_identity O hR_pos stdBeta_mem_Ioo
        (by rw [hα_gen]; exact hαk_mem) z zBar i₁ i₂
      dsimp only at hid
      have hα_seq : eagvGenAlpha O.R α₀ stdBeta = α := funext hα_gen
      rw [hα_seq] at hid
      have hI_eq :
          I_fn i₁ i₂ =
            (B k / stdBeta k) * inner ℝ (g0 - g1) (z - zn) +
              (A k * ‖gh - g0‖ ^ 2 - (A k / x) * ‖gh - g1‖ ^ 2) +
              (A k / (x * (1 - x))) *
                ‖(1 - x) • gh - ((1 - x - stdBeta k) / (1 - stdBeta k)) • g1‖ ^ 2 +
              2 * A k * inner ℝ (gh - g2c) g0 +
              (2 * A k / (1 - stdBeta k)) * inner ℝ (g2c - gh) g1 := hid
      have hmono_nonneg : 0 ≤ (B k / stdBeta k) * inner ℝ (g0 - g1) (z - zn) :=
        mul_nonneg (div_nonneg hBk_pos.le hβk_mem.1.le) (O.hmono z trivial zn trivial)
      have hsq_nonneg :
          0 ≤ (A k / (x * (1 - x))) *
            ‖(1 - x) • gh - ((1 - x - stdBeta k) / (1 - stdBeta k)) • g1‖ ^ 2 :=
        mul_nonneg (div_nonneg hAk_pos.le (mul_pos hx_pos h1_sub_x).le) (sq_nonneg _)
      have hzh_sub_zn : zh - zn = α k • (g2c - g1c) := by
        change (z + stdBeta k • (zBar - z) - α k • g1c) -
            (z + stdBeta k • (zBar - z) - α k • g2c) = α k • (g2c - g1c)
        module
      have hlip_gh_g1 : (A k / x) * ‖gh - g1‖ ^ 2 ≤ A k * ‖g2c - g1c‖ ^ 2 := by
        have h1 : ‖gh - g1‖ ≤ O.R * ‖zh - zn‖ := O.hlip zh zn
        rw [hzh_sub_zn, norm_smul, Real.norm_of_nonneg hαk_pos.le] at h1
        have hsq1 : ‖gh - g1‖ ^ 2 ≤ x * ‖g2c - g1c‖ ^ 2 := by
          have h0 : 0 ≤ ‖gh - g1‖ := norm_nonneg _
          dsimp only [x]
          nlinarith
        rw [div_mul_eq_mul_div, div_le_iff₀ hx_pos]
        linarith [mul_le_mul_of_nonneg_left hsq1 hAk_pos.le]
      have hzn_det_sub : zn_det - zn = α k • (g2c - gh) := by
        dsimp only [zn_det, zn, g2c, gh]
        rw [stochEagvNext_def]
        module
      have hnoise2_bound :
          inner ℝ (g2c - gh) g1_det - α k * O.R * ‖g2c - gh‖ ^ 2 ≤ inner ℝ (g2c - gh) g1 := by
        have hsplit_in :
            inner ℝ (g2c - gh) g1 =
              inner ℝ (g2c - gh) g1_det + inner ℝ (g2c - gh) (g1 - g1_det) := by
          have hsub : g1 = g1_det + (g1 - g1_det) := by abel
          nth_rw 1 [hsub]
          rw [inner_add_right]
        have hcs :
            -inner ℝ (g2c - gh) (g1 - g1_det) ≤ ‖g2c - gh‖ * ‖g1 - g1_det‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        have hlip_det : ‖g1 - g1_det‖ ≤ α k * O.R * ‖g2c - gh‖ := by
          have h1 : ‖g1 - g1_det‖ ≤ O.R * ‖zn - zn_det‖ := O.hlip zn zn_det
          have hnorm_rev : ‖zn - zn_det‖ = ‖zn_det - zn‖ := norm_sub_rev zn zn_det
          rw [hnorm_rev, hzn_det_sub, norm_smul, Real.norm_of_nonneg hαk_pos.le] at h1
          linarith
        have hprod : ‖g2c - gh‖ * ‖g1 - g1_det‖ ≤ α k * O.R * ‖g2c - gh‖ ^ 2 := by
          calc ‖g2c - gh‖ * ‖g1 - g1_det‖
              ≤ ‖g2c - gh‖ * (α k * O.R * ‖g2c - gh‖) :=
                mul_le_mul_of_nonneg_left hlip_det (norm_nonneg _)
            _ = α k * O.R * ‖g2c - gh‖ ^ 2 := by ring
        linarith
      have hnoise2_scaled :
          (2 * A k / (1 - stdBeta k)) * inner ℝ (g2c - gh) g1_det -
              (2 * A k / (1 - stdBeta k)) * (α k * O.R) * ‖g2c - gh‖ ^ 2 ≤
            (2 * A k / (1 - stdBeta k)) * inner ℝ (g2c - gh) g1 := by
        have hc_nonneg : 0 ≤ 2 * A k / (1 - stdBeta k) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hnoise2_bound hc_nonneg
        linarith
      rw [hI_eq]
      have hstep :
          A k * ‖gh - g0‖ ^ 2 - A k * ‖g2c - g1c‖ ^ 2 ≤
            A k * ‖gh - g0‖ ^ 2 - (A k / x) * ‖gh - g1‖ ^ 2 :=
        sub_le_sub_left hlip_gh_g1 _
      linarith [hmono_nonneg, hsq_nonneg, hstep, hnoise2_scaled]
    let zh_fn : Fin N → H := stochEagvHalf O.comp (α k) (stdBeta k) z zBar
    have hI_sum_ge :
        (N : ℝ)⁻¹ * ∑ i₁ : Fin N, (N : ℝ)⁻¹ * ∑ i₂ : Fin N,
            (A k * ‖O.G (zh_fn i₁) - O.G z‖ ^ 2 - A k * ‖O.comp i₂ (zh_fn i₁) - O.comp i₁ z‖ ^ 2 +
              2 * A k * inner ℝ (O.G (zh_fn i₁) - O.comp i₂ (zh_fn i₁)) (O.G z) +
              (2 * A k / (1 - stdBeta k)) * inner ℝ (O.comp i₂ (zh_fn i₁) - O.G (zh_fn i₁))
                (O.G (z + stdBeta k • (zBar - z) - α k • O.G (zh_fn i₁))) -
              (2 * A k / (1 - stdBeta k)) * (α k * O.R) *
                ‖O.comp i₂ (zh_fn i₁) - O.G (zh_fn i₁)‖ ^ 2) ≤
          (N : ℝ)⁻¹ * ∑ i₁ : Fin N, (N : ℝ)⁻¹ * ∑ i₂ : Fin N, I_fn i₁ i₂ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i₁ _ ↦
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i₂ _ ↦ hI_pw i₁ i₂) (by positivity))
        (by positivity)
    have hzero1 : ∀ i₁ : Fin N,
        (∑ i₂ : Fin N, 2 * A k * inner ℝ (O.G (zh_fn i₁) - O.comp i₂ (zh_fn i₁)) (O.G z)) = 0 := by
      intro i₁
      rw [← Finset.mul_sum, ← sum_inner, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, O.sum_comp_eq, Nat.cast_smul_eq_nsmul, sub_self,
        inner_zero_left, mul_zero]
    have hzero2 : ∀ i₁ : Fin N,
        (∑ i₂ : Fin N, (2 * A k / (1 - stdBeta k)) * inner ℝ (O.comp i₂ (zh_fn i₁) - O.G (zh_fn i₁))
          (O.G (z + stdBeta k • (zBar - z) - α k • O.G (zh_fn i₁)))) = 0 := by
      intro i₁
      rw [← Finset.mul_sum, ← sum_inner, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, O.sum_comp_eq, Nat.cast_smul_eq_nsmul, sub_self,
        inner_zero_left, mul_zero]
    have hvar_sum :
        ((N : ℝ)⁻¹ * ∑ i₁ : Fin N, (N : ℝ)⁻¹ * ∑ i₂ : Fin N,
            ‖O.comp i₂ (zh_fn i₁) - O.comp i₁ z‖ ^ 2) ≤
          ((N : ℝ)⁻¹ * ∑ i₁ : Fin N, ‖O.G (zh_fn i₁) - O.G z‖ ^ 2) +
          (1 + 2 * α k * O.R) * oracleVar O z + EVarHalf := by
      have hinner_i2 : ∀ i₁ : Fin N,
          ((N : ℝ)⁻¹ * ∑ i₂ : Fin N, ‖O.comp i₂ (zh_fn i₁) - O.comp i₁ z‖ ^ 2) =
            oracleVar O (zh_fn i₁) + ‖O.G (zh_fn i₁) - O.comp i₁ z‖ ^ 2 := by
        intro i₁
        have hexp : ∀ i₂ : Fin N,
            ‖O.comp i₂ (zh_fn i₁) - O.comp i₁ z‖ ^ 2 =
              ‖O.comp i₂ (zh_fn i₁) - O.G (zh_fn i₁)‖ ^ 2 +
                2 * inner ℝ (O.comp i₂ (zh_fn i₁) - O.G (zh_fn i₁)) (O.G (zh_fn i₁) - O.comp i₁ z) +
                ‖O.G (zh_fn i₁) - O.comp i₁ z‖ ^ 2 := by
          intro i₂
          have hsub : O.comp i₂ (zh_fn i₁) - O.comp i₁ z =
              (O.comp i₂ (zh_fn i₁) - O.G (zh_fn i₁)) + (O.G (zh_fn i₁) - O.comp i₁ z) := by abel
          rw [hsub, norm_add_sq_real]
        simp_rw [hexp, Finset.sum_add_distrib]
        have hcross0 :
            (∑ i₂ : Fin N,
              2 * inner ℝ (O.comp i₂ (zh_fn i₁) - O.G (zh_fn i₁)) (O.G (zh_fn i₁) - O.comp i₁ z)) =
              0 := by
          rw [← Finset.mul_sum, ← sum_inner, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, O.sum_comp_eq, Nat.cast_smul_eq_nsmul, sub_self,
            inner_zero_left, mul_zero]
        rw [hcross0, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_add, ← oracleVar_def]
        congr 1; field_simp
      simp_rw [hinner_i2, Finset.sum_add_distrib, mul_add]
      set zhDet := z + stdBeta k • (zBar - z) - α k • O.G z
      set ghDet := O.G zhDet
      have hcross_det :
          (∑ i₁ : Fin N, 2 * inner ℝ (ghDet - O.G z) (O.G z - O.comp i₁ z)) = 0 := by
        rw [← Finset.mul_sum, ← inner_sum]
        have hsum_zero : (∑ i₁ : Fin N, (O.G z - O.comp i₁ z)) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            O.sum_comp_eq, Nat.cast_smul_eq_nsmul, sub_self]
        rw [hsum_zero, inner_zero_right, mul_zero]
      have hcross_lip : ∀ i₁ : Fin N,
          2 * inner ℝ (O.G (zh_fn i₁) - ghDet) (O.G z - O.comp i₁ z) ≤
            (2 * α k * O.R) * ‖O.comp i₁ z - O.G z‖ ^ 2 := by
        intro i₁
        have hzh_sub : zh_fn i₁ - zhDet = α k • (O.G z - O.comp i₁ z) := by
          dsimp only [zh_fn, zhDet]
          rw [stochEagvHalf_def]
          module
        have hnorm_gh : ‖O.G (zh_fn i₁) - ghDet‖ ≤ α k * O.R * ‖O.comp i₁ z - O.G z‖ := by
          have h1 := O.hlip (zh_fn i₁) zhDet
          rw [hzh_sub, norm_smul, Real.norm_of_nonneg hαk_pos.le, norm_sub_rev (O.G z)] at h1
          linarith
        have hcs :
            inner ℝ (O.G (zh_fn i₁) - ghDet) (O.G z - O.comp i₁ z) ≤
              ‖O.G (zh_fn i₁) - ghDet‖ * ‖O.comp i₁ z - O.G z‖ := by
          rw [norm_sub_rev (O.comp i₁ z) (O.G z)]
          exact le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
        calc 2 * inner ℝ (O.G (zh_fn i₁) - ghDet) (O.G z - O.comp i₁ z)
            ≤ 2 * (‖O.G (zh_fn i₁) - ghDet‖ * ‖O.comp i₁ z - O.G z‖) :=
              mul_le_mul_of_nonneg_left hcs (by norm_num)
          _ ≤ 2 * ((α k * O.R * ‖O.comp i₁ z - O.G z‖) * ‖O.comp i₁ z - O.G z‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm_gh (norm_nonneg _))
                (by norm_num)
          _ = (2 * α k * O.R) * ‖O.comp i₁ z - O.G z‖ ^ 2 := by ring
      have hsum_gh_g1c :
          ((N : ℝ)⁻¹ * ∑ i₁ : Fin N, ‖O.G (zh_fn i₁) - O.comp i₁ z‖ ^ 2) ≤
            ((N : ℝ)⁻¹ * ∑ i₁ : Fin N, ‖O.G (zh_fn i₁) - O.G z‖ ^ 2) +
            (1 + 2 * α k * O.R) * oracleVar O z := by
        have hexp1 : ∀ i₁ : Fin N,
            ‖O.G (zh_fn i₁) - O.comp i₁ z‖ ^ 2 =
              ‖O.G (zh_fn i₁) - O.G z‖ ^ 2 +
                2 * inner ℝ (O.G (zh_fn i₁) - ghDet) (O.G z - O.comp i₁ z) +
                2 * inner ℝ (ghDet - O.G z) (O.G z - O.comp i₁ z) +
                ‖O.comp i₁ z - O.G z‖ ^ 2 := by
          intro i₁
          have hsub1 : O.G (zh_fn i₁) - O.comp i₁ z =
              (O.G (zh_fn i₁) - O.G z) + (O.G z - O.comp i₁ z) := by abel
          have hsub2 : O.G (zh_fn i₁) - O.G z = (O.G (zh_fn i₁) - ghDet) + (ghDet - O.G z) := by
            abel
          rw [hsub1, norm_add_sq_real, norm_sub_rev (O.G z) (O.comp i₁ z)]
          nth_rw 2 [hsub2]
          rw [inner_add_left]; ring
        simp_rw [hexp1, Finset.sum_add_distrib]
        rw [hcross_det, add_zero]
        have hle_sum :
            (∑ i₁ : Fin N, 2 * inner ℝ (O.G (zh_fn i₁) - ghDet) (O.G z - O.comp i₁ z)) ≤
              (2 * α k * O.R) * ∑ i₁ : Fin N, ‖O.comp i₁ z - O.G z‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i₁ _ ↦ hcross_lip i₁
        rw [mul_add, mul_add, ← oracleVar_def]
        have hinv_le : (N : ℝ)⁻¹ * (∑ i₁ : Fin N,
              2 * inner ℝ (O.G (zh_fn i₁) - ghDet) (O.G z - O.comp i₁ z)) ≤
            (2 * α k * O.R) * oracleVar O z := by
          rw [oracleVar_def]
          calc (N : ℝ)⁻¹ * _
              ≤ (N : ℝ)⁻¹ * ((2 * α k * O.R) * ∑ i₁ : Fin N, ‖O.comp i₁ z - O.G z‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hle_sum (by positivity)
            _ = (2 * α k * O.R) * ((N : ℝ)⁻¹ * ∑ i₁ : Fin N, ‖O.comp i₁ z - O.G z‖ ^ 2) := by ring
        linarith
      dsimp only [EVarHalf, zh_fn] at hsum_gh_g1c ⊢
      linarith
    have havg_eval :
        ((N : ℝ)⁻¹ * ∑ i₁ : Fin N, (N : ℝ)⁻¹ * ∑ i₂ : Fin N,
          (A k * ‖O.G (zh_fn i₁) - O.G z‖ ^ 2 - A k * ‖O.comp i₂ (zh_fn i₁) - O.comp i₁ z‖ ^ 2 +
            2 * A k * inner ℝ (O.G (zh_fn i₁) - O.comp i₂ (zh_fn i₁)) (O.G z) +
            (2 * A k / (1 - stdBeta k)) * inner ℝ (O.comp i₂ (zh_fn i₁) - O.G (zh_fn i₁))
              (O.G (z + stdBeta k • (zBar - z) - α k • O.G (zh_fn i₁))) -
            (2 * A k / (1 - stdBeta k)) * (α k * O.R) *
              ‖O.comp i₂ (zh_fn i₁) - O.G (zh_fn i₁)‖ ^ 2)) =
          A k * ((N : ℝ)⁻¹ * ∑ i₁ : Fin N, ‖O.G (zh_fn i₁) - O.G z‖ ^ 2) -
            A k * ((N : ℝ)⁻¹ * ∑ i₁ : Fin N, (N : ℝ)⁻¹ * ∑ i₂ : Fin N,
              ‖O.comp i₂ (zh_fn i₁) - O.comp i₁ z‖ ^ 2) -
            (2 * A k / (1 - stdBeta k)) * (α k * O.R) * EVarHalf := by
      have hinner_i1 : ∀ i₁ : Fin N,
          ((N : ℝ)⁻¹ * ∑ i₂ : Fin N,
            (A k * ‖O.G (zh_fn i₁) - O.G z‖ ^ 2 - A k * ‖O.comp i₂ (zh_fn i₁) - O.comp i₁ z‖ ^ 2 +
              2 * A k * inner ℝ (O.G (zh_fn i₁) - O.comp i₂ (zh_fn i₁)) (O.G z) +
              (2 * A k / (1 - stdBeta k)) * inner ℝ (O.comp i₂ (zh_fn i₁) - O.G (zh_fn i₁))
                (O.G (z + stdBeta k • (zBar - z) - α k • O.G (zh_fn i₁))) -
              (2 * A k / (1 - stdBeta k)) * (α k * O.R) *
                ‖O.comp i₂ (zh_fn i₁) - O.G (zh_fn i₁)‖ ^ 2)) =
            A k * ‖O.G (zh_fn i₁) - O.G z‖ ^ 2 -
              A k * ((N : ℝ)⁻¹ * ∑ i₂ : Fin N, ‖O.comp i₂ (zh_fn i₁) - O.comp i₁ z‖ ^ 2) -
              (2 * A k / (1 - stdBeta k)) * (α k * O.R) * oracleVar O (zh_fn i₁) := by
        intro i₁
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [hzero1 i₁, hzero2 i₁, add_zero, add_zero]
        have h1 : (∑ _i₂ : Fin N, A k * ‖O.G (zh_fn i₁) - O.G z‖ ^ 2) =
            (N : ℝ) * (A k * ‖O.G (zh_fn i₁) - O.G z‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h2 : (∑ i₂ : Fin N, A k * ‖O.comp i₂ (zh_fn i₁) - O.comp i₁ z‖ ^ 2) =
            A k * ∑ i₂ : Fin N, ‖O.comp i₂ (zh_fn i₁) - O.comp i₁ z‖ ^ 2 := by
          rw [← Finset.mul_sum]
        have h3 : (∑ i₂ : Fin N, (2 * A k / (1 - stdBeta k)) * (α k * O.R) *
              ‖O.comp i₂ (zh_fn i₁) - O.G (zh_fn i₁)‖ ^ 2) =
            (2 * A k / (1 - stdBeta k)) * (α k * O.R) *
              ∑ i₂ : Fin N, ‖O.comp i₂ (zh_fn i₁) - O.G (zh_fn i₁)‖ ^ 2 := by
          rw [← Finset.mul_sum]
        rw [h1, h2, h3, oracleVar_def]; field_simp
      simp_rw [hinner_i1, Finset.sum_sub_distrib, mul_sub]
      have hs1 : (N : ℝ)⁻¹ * ∑ i₁ : Fin N, A k * ‖O.G (zh_fn i₁) - O.G z‖ ^ 2 =
          A k * ((N : ℝ)⁻¹ * ∑ i₁ : Fin N, ‖O.G (zh_fn i₁) - O.G z‖ ^ 2) := by
        rw [← Finset.mul_sum]; ring
      have hs2 : (N : ℝ)⁻¹ * ∑ i₁ : Fin N,
            A k * ((N : ℝ)⁻¹ * ∑ i₂ : Fin N, ‖O.comp i₂ (zh_fn i₁) - O.comp i₁ z‖ ^ 2) =
          A k * ((N : ℝ)⁻¹ * ∑ i₁ : Fin N, (N : ℝ)⁻¹ * ∑ i₂ : Fin N,
            ‖O.comp i₂ (zh_fn i₁) - O.comp i₁ z‖ ^ 2) := by
        rw [← Finset.mul_sum]; ring
      have hs3 : (N : ℝ)⁻¹ * ∑ i₁ : Fin N,
            (2 * A k / (1 - stdBeta k)) * (α k * O.R) * oracleVar O (zh_fn i₁) =
          (2 * A k / (1 - stdBeta k)) * (α k * O.R) * EVarHalf := by
        dsimp only [EVarHalf, zh_fn]; rw [← Finset.mul_sum]; ring
      rw [hs1, hs2, hs3]
    have hvar_scaled :
        A k * ((N : ℝ)⁻¹ * ∑ i₁ : Fin N, (N : ℝ)⁻¹ * ∑ i₂ : Fin N,
            ‖O.comp i₂ (zh_fn i₁) - O.comp i₁ z‖ ^ 2) ≤
          A k * (((N : ℝ)⁻¹ * ∑ i₁ : Fin N, ‖O.G (zh_fn i₁) - O.G z‖ ^ 2) +
            (1 + 2 * α k * O.R) * oracleVar O z + EVarHalf) :=
      mul_le_mul_of_nonneg_left hvar_sum hAk_pos.le
    have hcoeff_comb :
        -A k * (1 + 2 * α k * O.R) * oracleVar O z -
            A k * (1 + 2 * α k * O.R / (1 - stdBeta k)) * EVarHalf =
          A k * ((N : ℝ)⁻¹ * ∑ i₁ : Fin N, ‖O.G (zh_fn i₁) - O.G z‖ ^ 2) -
            A k * (((N : ℝ)⁻¹ * ∑ i₁ : Fin N, ‖O.G (zh_fn i₁) - O.G z‖ ^ 2) +
              (1 + 2 * α k * O.R) * oracleVar O z + EVarHalf) -
            (2 * A k / (1 - stdBeta k)) * (α k * O.R) * EVarHalf := by ring
    rw [havg_eval] at hI_sum_ge
    linarith [hvar_scaled, hI_sum_ge, hcoeff_comb]
  linarith [hdiff_split, hII_nonneg, hI_avg_ge]

/-- Canonical stochastic moving-anchor EAG-V trajectory `(z^k(ω), z̄^k(ω))` associated to `O`. -/
def stochEagvTrajectory {Ω : Type*} (O : StochasticOracle H N) (α₀ c₀ : ℝ) (δ : ℕ → ℝ)
    (z₀ zBar₀ : H) (idx : ℕ → Ω → Fin N × Fin N × Fin N) : ℕ → Ω → H × H :=
  stochEagvIter O.comp (eagvAlpha O.R α₀) stdBeta
    (stochEagvGamma O.K_G_bar (eagvB stdBeta) (eagvC c₀ δ) δ) z₀ zBar₀ idx

/-- Definitional unfolding of `stochEagvTrajectory`. -/
@[simp, grind =]
theorem stochEagvTrajectory_def {Ω : Type*} (O : StochasticOracle H N) (α₀ c₀ : ℝ) (δ : ℕ → ℝ)
    (z₀ zBar₀ : H) (idx : ℕ → Ω → Fin N × Fin N × Fin N) :
    stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx =
      stochEagvIter O.comp (eagvAlpha O.R α₀) stdBeta
        (stochEagvGamma O.K_G_bar (eagvB stdBeta) (eagvC c₀ δ) δ) z₀ zBar₀ idx := by rfl

/-- Stochastic Lyapunov functional process `V_k(ω)` along `stochEagvTrajectory`. -/
def stochEagvLyapunovProc {Ω : Type*} (O : StochasticOracle H N) (zStar : H) (α₀ c₀ : ℝ)
    (δ : ℕ → ℝ) (z₀ zBar₀ : H) (idx : ℕ → Ω → Fin N × Fin N × Fin N) (k : ℕ) (ω : Ω) : ℝ :=
  let st := stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω
  eagvLyapunov O.G zStar (eagvA (eagvAlpha O.R α₀) stdBeta) (eagvB stdBeta) (eagvC c₀ δ) k st.1 st.2

/-- Definitional unfolding of `stochEagvLyapunovProc`. -/
@[simp, grind =]
theorem stochEagvLyapunovProc_def {Ω : Type*} (O : StochasticOracle H N) (zStar : H) (α₀ c₀ : ℝ)
    (δ : ℕ → ℝ) (z₀ zBar₀ : H) (idx : ℕ → Ω → Fin N × Fin N × Fin N) (k : ℕ) (ω : Ω) :
    stochEagvLyapunovProc O zStar α₀ c₀ δ z₀ zBar₀ idx k ω =
      eagvLyapunov O.G zStar (eagvA (eagvAlpha O.R α₀) stdBeta) (eagvB stdBeta) (eagvC c₀ δ) k
        (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω).1
        (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω).2 := by rfl

/-- Conditional expectation `(1 / N) ∑ i₁, Var(z^{k+1/2}(i₁))` of the half-step variance given
`(z^k(ω), z̄^k(ω))`. -/
def stochEagvHalfCondVar {Ω : Type*} (O : StochasticOracle H N) (α₀ c₀ : ℝ) (δ : ℕ → ℝ)
    (z₀ zBar₀ : H) (idx : ℕ → Ω → Fin N × Fin N × Fin N) (k : ℕ) (ω : Ω) : ℝ :=
  let st := stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω
  (N : ℝ)⁻¹ * ∑ i₁ : Fin N,
    oracleVar O (stochEagvHalf O.comp (eagvAlpha O.R α₀ k) (stdBeta k) st.1 st.2 i₁)

/-- Definitional unfolding of `stochEagvHalfCondVar`. -/
@[simp, grind =]
theorem stochEagvHalfCondVar_def {Ω : Type*} (O : StochasticOracle H N) (α₀ c₀ : ℝ) (δ : ℕ → ℝ)
    (z₀ zBar₀ : H) (idx : ℕ → Ω → Fin N × Fin N × Fin N) (k : ℕ) (ω : Ω) :
    stochEagvHalfCondVar O α₀ c₀ δ z₀ zBar₀ idx k ω =
      (N : ℝ)⁻¹ * ∑ i₁ : Fin N,
        oracleVar O (stochEagvHalf O.comp (eagvAlpha O.R α₀ k) (stdBeta k)
          (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω).1
          (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω).2 i₁) := by rfl

/-- Filtered conditional Lyapunov descent inequality on `(Ω, mΩ, μ)` under `IsIIDUniformTriples`:
`μ[V_k - V_{k+1} | ℱ^k] ≥ᵐ[μ] -A_k (1 + 2 α_k R) Var(z^k)`
`- A_k (1 + 2 α_k R / (1 - β_k)) E[Var(z^{k+1/2}) | ℱ^k]`. -/
theorem stochastic_descent_lemma_repaired {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (O : StochasticOracle H N) {α₀ c₀ : ℝ} {δ : ℕ → ℝ}
    (hα₀ : α₀ ∈ Set.Ioo 0 (eagvEta O.R O.K_G_bar)) (hc₀ : 0 < c₀) (hδ : ∀ j, 0 < δ j)
    (zStar z₀ zBar₀ : H) {idx : ℕ → Ω → Fin N × Fin N × Fin N}
    (hidx : IsIIDUniformTriples idx μ) (k : ℕ) :
    let α := eagvAlpha O.R α₀
    let A := eagvA α stdBeta
    let V := stochEagvLyapunovProc O zStar α₀ c₀ δ z₀ zBar₀ idx
    let st := stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx
    let mF := stochEagvFiltration idx hidx.measurable
    (fun ω ↦
      -A k * (1 + 2 * α k * O.R) * oracleVar O (st k ω).1 -
        A k * (1 + 2 * α k * O.R / (1 - stdBeta k)) *
          stochEagvHalfCondVar O α₀ c₀ δ z₀ zBar₀ idx k ω) ≤ᵐ[μ]
      μ[(fun ω ↦ V k ω - V (k + 1) ω) | mF k] := by
  intro α A V st mF
  set B := eagvB stdBeta
  set c := eagvC c₀ δ
  set γ := stochEagvGamma O.K_G_bar B c δ
  let f : H × H → (Fin N × Fin N × Fin N) → ℝ := fun p t ↦
    let zn := stochEagvNext O.comp (α k) (stdBeta k) p.1 p.2 t.1 t.2.1
    let zbn := stochEagvAnchorNext O.comp (γ k) p.2 zn t.2.2
    eagvLyapunov O.G zStar A B c k p.1 p.2 - eagvLyapunov O.G zStar A B c (k + 1) zn zbn
  have hcond := condExp_comp_stochEagvIter_idx O.hN_pos O.comp α stdBeta γ z₀ zBar₀ hidx k f
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr O.hN_pos.ne'
  filter_upwards [hcond] with ω hω
  have hsum_eq :
      ((N : ℝ) ^ 3)⁻¹ * ∑ t : Fin N × Fin N × Fin N, f (st k ω) t =
        expectedLyapunovDiffStep O zStar α c δ k (st k ω).1 (st k ω).2 := by
    dsimp only [f, A, B, γ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_sub, expectedLyapunovDiffStep_def]
    congr 1
    have hpow : (((N * (N * N) : ℕ) : ℝ)) = (N : ℝ) ^ 3 := by push_cast; ring
    rw [hpow]
    field_simp
  have hfn_eq :
      (fun ω' ↦ V k ω' - V (k + 1) ω') =
        fun ω' ↦ f (stochEagvIter O.comp α stdBeta γ z₀ zBar₀ idx k ω') (idx k ω') := by
    ext ω'
    dsimp only [V, f, st]
    rw [stochEagvLyapunovProc_def, stochEagvLyapunovProc_def, stochEagvTrajectory_def,
      stochEagvIter_succ]
  rw [hfn_eq]
  have hω' : μ[fun ω' ↦ f (stochEagvIter O.comp α stdBeta γ z₀ zBar₀ idx k ω') (idx k ω') |
      mF k] ω = expectedLyapunovDiffStep O zStar α c δ k (st k ω).1 (st k ω).2 := by
    dsimp only [mF, st] at hω ⊢
    exact hω.trans hsum_eq
  rw [hω']
  exact expectedLyapunovDiffStep_ge_repaired O hα₀ hc₀ hδ zStar (st k ω).1 (st k ω).2

end ConditionalDescent

end Papers.arxiv_2506_07290
