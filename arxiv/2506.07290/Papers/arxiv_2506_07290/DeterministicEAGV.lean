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

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Papers.arxiv_2506_07290.StepSizeAnalysis
public import Papers.arxiv_2506_07290.SaddleOperator

/-!
# Deterministic Moving-Anchor Extra-Anchored Gradient (EAG-V)

This module formalizes the deterministic moving-anchor extra-anchored gradient (EAG-V) algorithm,
its Lyapunov descent analysis, and the accelerated `O(1 / k^2)` squared operator-norm convergence
rate in Lean with standard axioms, building on the scalar step-size sequences in `StepSizeAnalysis`
and the convex-concave saddle-operator calculus in `SaddleOperator`.

## Main declarations

- `Papers.arxiv_2506_07290.detEagvHalf`, `Papers.arxiv_2506_07290.detEagvNext`,
  `Papers.arxiv_2506_07290.detEagvAnchorNext`, `Papers.arxiv_2506_07290.detEagvIter`,
  `Papers.arxiv_2506_07290.eagvLyapunov`: deterministic moving-anchor EAG-V trajectory and
  Lyapunov functional on a real inner product space.
- `Papers.arxiv_2506_07290.LpnvLm_1`, `Papers.arxiv_2506_07290.LpnvLm_1_fixedAnchor`,
  `Papers.arxiv_2506_07290.LpnvLm_1_saddle`: Lyapunov monotonicity for monotone `R`-Lipschitz
  operators, fixed-anchor specialization (`γ = 0`), and direct convex-concave `R`-smooth
  saddle-function specialization.
- `Papers.arxiv_2506_07290.eagvLyapunov_ge_grad_norm_sq`,
  `Papers.arxiv_2506_07290.conv_conc_convergence_thm`,
  `Papers.arxiv_2506_07290.conv_conc_convergence_thm_saddle`,
  `Papers.arxiv_2506_07290.exists_c0_eagvCInf_mul_eagvAlphaInf_ge_one`,
  `Papers.arxiv_2506_07290.planarSkew_movingAnchor_convergence`: quadratic operator-norm lower
  bound on `V_k`, the `4 (α_0 R^2 + c_0) ‖z^0 - z^*‖^2 / (α_∞ (k + 1) (k + 2))` convergence rate
  (both for general monotone `R`-Lipschitz operators and directly for convex-concave `R`-smooth
  saddle functions), existence of a valid initial anchor weight `c_0`, and a concrete
  non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` via `GameTheory.planarSkew`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2506.07290v1`), Section 3.2:

- Equations `(3.2)`–`(3.4)`: `detEagvHalf`, `detEagvNext`, `detEagvAnchorNext`, `detEagvIter`,
  `detEagvIter_zero_gamma_snd`.
- Lemma 3.2 and Remark 3.3: `eagvLyapunov`,
  `eagvLyapunov_succ_le_of_gamma_mem_Icc`, `LpnvLm_1`, `LpnvLm_1_fixedAnchor`, `LpnvLm_1_saddle`.
- Theorem 3.4: `eagvLyapunov_ge_grad_norm_sq`,
  `eagvLyapunov_zero_le`, `conv_conc_convergence_thm`, `conv_conc_convergence_thm_saddle`,
  `exists_c0_eagvCInf_mul_eagvAlphaInf_ge_one`, `planarSkew_movingAnchor_convergence`.

## Formalization notes

None for the deterministic EAG-V formulas in Section 3.2 (see `StepSizeAnalysis` and
`Papers/arxiv_2506_07290/README.md` for the typographical `+` sign omission in Lemma 4.2).
-/

public section

open scoped Topology BigOperators

namespace Papers.arxiv_2506_07290

/-! ### Deterministic moving-anchor EAG-V iterations and Lyapunov analysis -/

section DeterministicEAGV

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Extrapolated half-step `z^{k+1/2} = z^k + β_k • (z̄^k - z^k) - α_k • G(z^k)` of deterministic
moving-anchor EAG-V. -/
def detEagvHalf (G : H → H) (α β : ℕ → ℝ) (k : ℕ) (z zBar : H) : H :=
  z + β k • (zBar - z) - α k • G z

/-- Definitional unfolding of `detEagvHalf`. -/
@[simp, grind =]
theorem detEagvHalf_def (G : H → H) (α β : ℕ → ℝ) (k : ℕ) (z zBar : H) :
    detEagvHalf G α β k z zBar = z + β k • (zBar - z) - α k • G z := by
  rfl

/-- Primary iterate update `z^{k+1} = z^k + β_k • (z̄^k - z^k) - α_k • G(z^{k+1/2})` of
deterministic moving-anchor EAG-V. -/
def detEagvNext (G : H → H) (α β : ℕ → ℝ) (k : ℕ) (z zBar : H) : H :=
  z + β k • (zBar - z) - α k • G (detEagvHalf G α β k z zBar)

/-- Definitional unfolding of `detEagvNext`. -/
@[simp, grind =]
theorem detEagvNext_def (G : H → H) (α β : ℕ → ℝ) (k : ℕ) (z zBar : H) :
    detEagvNext G α β k z zBar = z + β k • (zBar - z) - α k • G (detEagvHalf G α β k z zBar) := by
  rfl

/-- Moving-anchor update `z̄^{k+1} = z̄^k + γ_{k+1} • G(z^{k+1})` of deterministic EAG-V. -/
def detEagvAnchorNext (G : H → H) (γ : ℕ → ℝ) (k : ℕ) (zNext zBar : H) : H :=
  zBar + γ k • G zNext

/-- Definitional unfolding of `detEagvAnchorNext`. -/
@[simp, grind =]
theorem detEagvAnchorNext_def (G : H → H) (γ : ℕ → ℝ) (k : ℕ) (zNext zBar : H) :
    detEagvAnchorNext G γ k zNext zBar = zBar + γ k • G zNext := by
  rfl

/-- Full iterate-anchor trajectory `(z^k, z̄^k)` of deterministic moving-anchor EAG-V starting from
`(z₀, zBar₀)`. -/
def detEagvIter (G : H → H) (α β γ : ℕ → ℝ) (z₀ zBar₀ : H) : ℕ → H × H
  | 0 => (z₀, zBar₀)
  | k + 1 =>
    let cur := detEagvIter G α β γ z₀ zBar₀ k
    let zNext := detEagvNext G α β k cur.1 cur.2
    (zNext, detEagvAnchorNext G γ k zNext cur.2)

/-- Initial state `(z₀, zBar₀)` of `detEagvIter`. -/
@[simp, grind =]
theorem detEagvIter_zero (G : H → H) (α β γ : ℕ → ℝ) (z₀ zBar₀ : H) :
    detEagvIter G α β γ z₀ zBar₀ 0 = (z₀, zBar₀) := by
  rfl

/-- One-step recurrence for `detEagvIter`. -/
@[simp, grind =]
theorem detEagvIter_succ (G : H → H) (α β γ : ℕ → ℝ) (z₀ zBar₀ : H) (k : ℕ) :
    detEagvIter G α β γ z₀ zBar₀ (k + 1) =
      (detEagvNext G α β k (detEagvIter G α β γ z₀ zBar₀ k).1 (detEagvIter G α β γ z₀ zBar₀ k).2,
        detEagvAnchorNext G γ k
          (detEagvNext G α β k (detEagvIter G α β γ z₀ zBar₀ k).1
            (detEagvIter G α β γ z₀ zBar₀ k).2)
          (detEagvIter G α β γ z₀ zBar₀ k).2) := by
  rfl

/-- Setting `γ = 0` keeps the anchor fixed at `zBar₀` for every iteration `k`, recovering the
fixed-anchor EAG-V method when `zBar₀ = z₀`. -/
@[simp]
theorem detEagvIter_zero_gamma_snd (G : H → H) (α β : ℕ → ℝ) (z₀ zBar₀ : H) (k : ℕ) :
    (detEagvIter G α β 0 z₀ zBar₀ k).2 = zBar₀ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [detEagvIter_succ, detEagvAnchorNext_def, ih]

/-- Moving-anchor EAG-V Lyapunov functional
`V_k(z, z̄) = A_k * ‖G(z)‖^2 + B_k * ⟪G(z), z - z̄⟫ + c_k * ‖z^* - z̄‖^2`. -/
noncomputable def eagvLyapunov (G : H → H) (zStar : H) (A B c : ℕ → ℝ) (k : ℕ) (z zBar : H) : ℝ :=
  A k * ‖G z‖ ^ 2 + B k * inner ℝ (G z) (z - zBar) + c k * ‖zStar - zBar‖ ^ 2

/-- Definitional unfolding of `eagvLyapunov`. -/
@[simp, grind =]
theorem eagvLyapunov_def (G : H → H) (zStar : H) (A B c : ℕ → ℝ) (k : ℕ) (z zBar : H) :
    eagvLyapunov G zStar A B c k z zBar =
      A k * ‖G z‖ ^ 2 + B k * inner ℝ (G z) (z - zBar) + c k * ‖zStar - zBar‖ ^ 2 := by
  rfl

private lemma extragradient_part_nonneg {G : H → H} {R α₀ : ℝ} {β : ℕ → ℝ} {k : ℕ}
    (hR : 0 < R) (hβ : ∀ j, β j ∈ Set.Ioo 0 1)
    (hα : eagvGenAlpha R α₀ β k ∈ Set.Ioo 0 (1 / R))
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ G)
    (hlip : ∀ z₁ z₂, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖) (z zBar : H) :
    let α := eagvGenAlpha R α₀ β
    let A := eagvA α β
    let B := eagvB β
    let zNext := detEagvNext G α β k z zBar
    0 ≤ A k * ‖G z‖ ^ 2 + B k * inner ℝ (G z) (z - zBar) -
      A (k + 1) * ‖G zNext‖ ^ 2 - B (k + 1) * inner ℝ (G zNext) (zNext - zBar) := by
  intro α A B zNext
  set zHalf := detEagvHalf G α β k z zBar
  set g0 := G z
  set gh := G zHalf
  set g1 := G zNext
  set w := z - zBar
  have hβk_pos : 0 < β k := (hβ k).1
  have hβk_lt : β k < 1 := (hβ k).2
  have h1_sub_βk : 0 < 1 - β k := sub_pos.mpr hβk_lt
  have hβk1_pos : 0 < β (k + 1) := (hβ (k + 1)).1
  have hαk_pos : 0 < α k := hα.1
  have hαk_lt : α k < 1 / R := hα.2
  have hBk_pos : 0 < B k := eagvB_pos (fun j ↦ (hβ j).2) k
  have hAk_pos : 0 < A k := eagvA_pos hαk_pos hβ
  set x := α k ^ 2 * R ^ 2
  have hx_pos : 0 < x := by positivity
  have hαR_lt : α k * R < 1 := (lt_div_iff₀ hR).mp hαk_lt
  have hx_lt : x < 1 := by
    have h0 : 0 ≤ α k * R := mul_nonneg hαk_pos.le hR.le
    dsimp only [x]
    nlinarith
  have h1_sub_x : 0 < 1 - x := sub_pos.mpr hx_lt
  have hz_sub_zNext : z - zNext = β k • w + α k • gh := by
    dsimp only [zNext, zHalf, w]
    rw [detEagvNext_def]
    module
  have hzHalf_sub_zNext : zHalf - zNext = α k • (gh - g0) := by
    dsimp only [zNext, zHalf, gh, g0]
    rw [detEagvNext_def, detEagvHalf_def]
    module
  have hzNext_sub_zBar : zNext - zBar = (1 - β k) • w - α k • gh := by
    dsimp only [zNext, zHalf, w, gh]
    rw [detEagvNext_def]
    module
  have hmono_step : 0 ≤ (B k / β k) * inner ℝ (g0 - g1) (z - zNext) :=
    mul_nonneg (div_nonneg hBk_pos.le hβk_pos.le) (hmono z trivial zNext trivial)
  have hmono_expand :
      (B k / β k) * inner ℝ (g0 - g1) (z - zNext) =
        B k * inner ℝ g0 w - B k * inner ℝ g1 w +
          2 * A k * inner ℝ g0 gh - 2 * A k * inner ℝ g1 gh := by
    have hAk_eq : A k = α k / (2 * β k) * B k := rfl
    rw [hz_sub_zNext, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_sub_left, inner_sub_left, hAk_eq]
    have hβ_ne : β k ≠ 0 := hβk_pos.ne'
    field_simp
    ring
  have hB_next_expand :
      B (k + 1) * inner ℝ g1 (zNext - zBar) =
        B k * inner ℝ g1 w - (2 * A k * β k / (1 - β k)) * inner ℝ g1 gh := by
    have hBk1_eq : B (k + 1) = B k / (1 - β k) := rfl
    have hAk_eq : A k = α k / (2 * β k) * B k := rfl
    rw [hzNext_sub_zBar, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hBk1_eq, hAk_eq]
    have hβ_ne : β k ≠ 0 := hβk_pos.ne'
    have h1β_ne : 1 - β k ≠ 0 := h1_sub_βk.ne'
    field_simp
  have hlip_sq : ‖gh - g1‖ ^ 2 ≤ x * ‖gh - g0‖ ^ 2 := by
    have h1 : ‖gh - g1‖ ≤ R * ‖zHalf - zNext‖ := hlip zHalf zNext
    rw [hzHalf_sub_zNext, norm_smul, Real.norm_of_nonneg hαk_pos.le] at h1
    have h0 : 0 ≤ ‖gh - g1‖ := norm_nonneg _
    dsimp only [x]
    nlinarith
  have hlip_scaled : (A k / x) * ‖gh - g1‖ ^ 2 ≤ A k * ‖gh - g0‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hx_pos]
    nlinarith
  have hAk1_eq :
      A (k + 1) = A k * (1 - x - β k ^ 2) / ((1 - β k) ^ 2 * (1 - x)) := by
    change eagvA α β (k + 1) = eagvA α β k * (1 - x - β k ^ 2) / ((1 - β k) ^ 2 * (1 - x))
    rw [eagvA_def, eagvA_def, eagvB_succ]
    have hα_succ :
        α (k + 1) = α k * β (k + 1) * (1 - x - β k ^ 2) / (β k * (1 - β k) * (1 - x)) := rfl
    rw [hα_succ]
    have hβ_ne : β k ≠ 0 := hβk_pos.ne'
    have hβ1_ne : β (k + 1) ≠ 0 := hβk1_pos.ne'
    have h1β_ne : 1 - β k ≠ 0 := h1_sub_βk.ne'
    have h1x_ne : 1 - x ≠ 0 := h1_sub_x.ne'
    field_simp
  set t := (1 - x - β k) / (1 - β k)
  have hsq_nonneg :
      0 ≤ (A k / (x * (1 - x))) * ‖(1 - x) • gh - t • g1‖ ^ 2 :=
    mul_nonneg (div_nonneg hAk_pos.le (mul_pos hx_pos h1_sub_x).le) (sq_nonneg _)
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
  have hcomm_1h : inner ℝ g1 gh = inner ℝ gh g1 := real_inner_comm gh g1
  have halg :
      A k * ‖g0‖ ^ 2 + B k * inner ℝ g0 w - A (k + 1) * ‖g1‖ ^ 2 -
          B (k + 1) * inner ℝ g1 (zNext - zBar) =
        (B k / β k) * inner ℝ (g0 - g1) (z - zNext) +
          (A k * ‖gh - g0‖ ^ 2 - (A k / x) * ‖gh - g1‖ ^ 2) +
          (A k / (x * (1 - x))) * ‖(1 - x) • gh - t • g1‖ ^ 2 := by
    rw [hmono_expand, hB_next_expand, hsq_expand, hgh_g0, hgh_g1, hcomm_1h, hAk1_eq]
    dsimp only [t]
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have h1x_ne : 1 - x ≠ 0 := h1_sub_x.ne'
    have h1β_ne : 1 - β k ≠ 0 := h1_sub_βk.ne'
    field_simp
    ring
  linarith

private lemma anchor_part_nonneg {c₀ : ℝ} {B δ γ : ℕ → ℝ} {k : ℕ}
    (hc₀ : 0 < c₀) (hδ : ∀ j, 0 < δ j)
    (hγ : γ k ∈ Set.Icc 0 (eagvGamma B (eagvC c₀ δ) δ k))
    (zStar zBar g1 : H) :
    let c := eagvC c₀ δ
    0 ≤ c k * ‖zStar - zBar‖ ^ 2 - c (k + 1) * ‖zStar - (zBar + γ k • g1)‖ ^ 2 +
      B (k + 1) * γ k * ‖g1‖ ^ 2 := by
  intro c
  set u := zStar - zBar
  set v := γ k • g1
  have hδk : 0 < δ k := hδ k
  have hck1_pos : 0 < c (k + 1) := eagvC_pos hc₀ (fun j ↦ (hδ j).le) (k + 1)
  have hck_eq : c k = c (k + 1) * (1 + δ k) := by
    have h : c (k + 1) = c k / (1 + δ k) := rfl
    rw [h, div_mul_cancel₀ _ (by linarith)]
  have hsub_uv : zStar - (zBar + γ k • g1) = u - v := by
    dsimp only [u, v]
    abel
  have hyoung :
      0 ≤ (c (k + 1) / δ k) * ‖δ k • u + v‖ ^ 2 :=
    mul_nonneg (div_nonneg hck1_pos.le hδk.le) (sq_nonneg _)
  have hyoung_expand :
      (c (k + 1) / δ k) * ‖δ k • u + v‖ ^ 2 =
        c k * ‖u‖ ^ 2 - c (k + 1) * ‖u - v‖ ^ 2 +
          c (k + 1) * (1 + 1 / δ k) * ‖v‖ ^ 2 := by
    have hδ_ne : δ k ≠ 0 := hδk.ne'
    have h1d : (1 + 1 / δ k) * δ k = δ k + 1 := by
      rw [add_mul, one_mul, one_div_mul_cancel hδ_ne]
    apply mul_right_cancel₀ hδ_ne
    calc (c (k + 1) / δ k) * ‖δ k • u + v‖ ^ 2 * δ k
        = c (k + 1) * ‖δ k • u + v‖ ^ 2 := by
            rw [mul_right_comm, div_mul_cancel₀ _ hδ_ne]
      _ = c (k + 1) * (δ k ^ 2 * ‖u‖ ^ 2 + 2 * (δ k * inner ℝ u v) + ‖v‖ ^ 2) := by
            rw [norm_add_sq_real (δ k • u) v, norm_smul, Real.norm_of_nonneg hδk.le, mul_pow,
              real_inner_smul_left]
      _ = (c k * ‖u‖ ^ 2 - c (k + 1) * (‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2)) * δ k +
            c (k + 1) * ((1 + 1 / δ k) * δ k) * ‖v‖ ^ 2 := by
            rw [hck_eq, h1d]
            ring
      _ = (c k * ‖u‖ ^ 2 - c (k + 1) * ‖u - v‖ ^ 2 +
            c (k + 1) * (1 + 1 / δ k) * ‖v‖ ^ 2) * δ k := by
            rw [← norm_sub_sq_real u v]
            ring
  have hv_sq : ‖v‖ ^ 2 = γ k ^ 2 * ‖g1‖ ^ 2 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg hγ.1, mul_pow]
  have hγ_quad_nonneg :
      0 ≤ (B (k + 1) * γ k - c (k + 1) * (1 + 1 / δ k) * γ k ^ 2) * ‖g1‖ ^ 2 := by
    have hfac_pos : 0 < c (k + 1) * (1 + 1 / δ k) := mul_pos hck1_pos (by positivity)
    have hγ_hi : c (k + 1) * (1 + 1 / δ k) * γ k ≤ B (k + 1) := by
      have hle := hγ.2
      rw [eagvGamma_def] at hle
      have h := mul_le_mul_of_nonneg_left hle hfac_pos.le
      rwa [mul_div_cancel₀ _ hfac_pos.ne'] at h
    have hsub_nonneg : 0 ≤ γ k * (B (k + 1) - c (k + 1) * (1 + 1 / δ k) * γ k) :=
      mul_nonneg hγ.1 (sub_nonneg.mpr hγ_hi)
    have heq :
        B (k + 1) * γ k - c (k + 1) * (1 + 1 / δ k) * γ k ^ 2 =
          γ k * (B (k + 1) - c (k + 1) * (1 + 1 / δ k) * γ k) := by
      ring
    rw [heq]
    exact mul_nonneg hsub_nonneg (sq_nonneg _)
  rw [hv_sq, ← mul_assoc] at hyoung_expand
  rw [hsub_uv]
  linarith

/-- One-step Lyapunov descent inequality covering any moving-anchor step size
`γ k ∈ [0, eagvGamma (eagvB β) (eagvC c₀ δ) δ k]` (including both full moving-anchor EAG-V and
fixed-anchor EAG-V at `γ k = 0`). -/
theorem eagvLyapunov_succ_le_of_gamma_mem_Icc {G : H → H} {R α₀ c₀ : ℝ} {β δ γ : ℕ → ℝ} {k : ℕ}
    (hR : 0 < R) (hβ : ∀ j, β j ∈ Set.Ioo 0 1)
    (hα : eagvGenAlpha R α₀ β k ∈ Set.Ioo 0 (1 / R))
    (hc₀ : 0 < c₀) (hδ : ∀ j, 0 < δ j)
    (hγ : γ k ∈ Set.Icc 0 (eagvGamma (eagvB β) (eagvC c₀ δ) δ k))
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ G)
    (hlip : ∀ z₁ z₂, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖)
    (zStar z zBar : H) :
    let α := eagvGenAlpha R α₀ β
    let A := eagvA α β
    let B := eagvB β
    let c := eagvC c₀ δ
    let zNext := detEagvNext G α β k z zBar
    let zBarNext := detEagvAnchorNext G γ k zNext zBar
    eagvLyapunov G zStar A B c (k + 1) zNext zBarNext ≤ eagvLyapunov G zStar A B c k z zBar := by
  intro α A B c zNext zBarNext
  have hpartI := extragradient_part_nonneg hR hβ hα hmono hlip z zBar
  have hpartII := anchor_part_nonneg hc₀ hδ hγ zStar zBar (G zNext)
  dsimp only at hpartI hpartII
  have hsplit :
      eagvLyapunov G zStar A B c k z zBar -
          eagvLyapunov G zStar A B c (k + 1) zNext zBarNext =
        (A k * ‖G z‖ ^ 2 + B k * inner ℝ (G z) (z - zBar) -
            A (k + 1) * ‖G zNext‖ ^ 2 - B (k + 1) * inner ℝ (G zNext) (zNext - zBar)) +
          (c k * ‖zStar - zBar‖ ^ 2 - c (k + 1) * ‖zStar - (zBar + γ k • G zNext)‖ ^ 2 +
            B (k + 1) * γ k * ‖G zNext‖ ^ 2) := by
    have hzbn : zNext - zBarNext = (zNext - zBar) - γ k • G zNext := by
      dsimp only [zBarNext]
      rw [detEagvAnchorNext_def]
      abel
    have hinn :
        inner ℝ (G zNext) (zNext - zBarNext) =
          inner ℝ (G zNext) (zNext - zBar) - γ k * ‖G zNext‖ ^ 2 := by
      rw [hzbn, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [eagvLyapunov_def, eagvLyapunov_def, hinn]
    dsimp only [zBarNext]
    rw [detEagvAnchorNext_def]
    ring
  linarith

/-- **Deterministic Moving-Anchor Lyapunov Descent Lemma (`LpnvLm_1`)**: for any monotone and
`R`-Lipschitz operator `G : H → H`, parameters `β_k ∈ (0, 1)`, step sizes
`α_k = eagvGenAlpha R α₀ β k ∈ (0, 1 / R)`, positive `c₀ > 0` and `δ_k > 0`, and moving-anchor step
size `γ = eagvGamma (eagvB β) (eagvC c₀ δ) δ`, the Lyapunov functional `V_k` along
`detEagvIter G α β γ z₀ zBar₀` is nonincreasing (`Antitone`). -/
theorem LpnvLm_1 {G : H → H} {R α₀ c₀ : ℝ} {β δ : ℕ → ℝ}
    (hR : 0 < R) (hβ : ∀ k, β k ∈ Set.Ioo 0 1)
    (hα : ∀ k, eagvGenAlpha R α₀ β k ∈ Set.Ioo 0 (1 / R))
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ G)
    (hlip : ∀ z₁ z₂, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖)
    (zStar z₀ zBar₀ : H) :
    let α := eagvGenAlpha R α₀ β
    let A := eagvA α β
    let B := eagvB β
    let c := eagvC c₀ δ
    let γ := eagvGamma B c δ
    Antitone (fun k ↦
      eagvLyapunov G zStar A B c k
        (detEagvIter G α β γ z₀ zBar₀ k).1 (detEagvIter G α β γ z₀ zBar₀ k).2) := by
  intro α A B c γ
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hBk1 : 0 < B (k + 1) := eagvB_pos (fun j ↦ (hβ j).2) (k + 1)
  have hck1 : 0 < c (k + 1) := eagvC_pos hc₀ (fun j ↦ (hδ j).le) (k + 1)
  have hδk : 0 < δ k := hδ k
  have hγ_nonneg : 0 ≤ γ k := by
    dsimp only [γ]
    rw [eagvGamma_def]
    positivity
  simpa only [detEagvIter_succ] using
    eagvLyapunov_succ_le_of_gamma_mem_Icc hR hβ (hα k) hc₀ hδ ⟨hγ_nonneg, le_rfl⟩ hmono hlip zStar
      (detEagvIter G α β γ z₀ zBar₀ k).1 (detEagvIter G α β γ z₀ zBar₀ k).2

/-- Fixed-anchor specialization (`γ = 0`) of `LpnvLm_1`: the Lyapunov functional along fixed-anchor
EAG-V iterations is also nonincreasing. -/
theorem LpnvLm_1_fixedAnchor {G : H → H} {R α₀ c₀ : ℝ} {β δ : ℕ → ℝ}
    (hR : 0 < R) (hβ : ∀ k, β k ∈ Set.Ioo 0 1)
    (hα : ∀ k, eagvGenAlpha R α₀ β k ∈ Set.Ioo 0 (1 / R))
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ G)
    (hlip : ∀ z₁ z₂, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖)
    (zStar z₀ zBar₀ : H) :
    let α := eagvGenAlpha R α₀ β
    let A := eagvA α β
    let B := eagvB β
    let c := eagvC c₀ δ
    Antitone (fun k ↦
      eagvLyapunov G zStar A B c k
        (detEagvIter G α β 0 z₀ zBar₀ k).1 (detEagvIter G α β 0 z₀ zBar₀ k).2) := by
  intro α A B c
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hBk1 : 0 < B (k + 1) := eagvB_pos (fun j ↦ (hβ j).2) (k + 1)
  have hck1 : 0 < c (k + 1) := eagvC_pos hc₀ (fun j ↦ (hδ j).le) (k + 1)
  have hδk : 0 < δ k := hδ k
  have hγ_pos : 0 ≤ eagvGamma B c δ k := by
    rw [eagvGamma_def]
    positivity
  simpa only [detEagvIter_succ] using
    eagvLyapunov_succ_le_of_gamma_mem_Icc (γ := 0) hR hβ (hα k) hc₀ hδ ⟨le_rfl, hγ_pos⟩ hmono hlip
      zStar (detEagvIter G α β 0 z₀ zBar₀ k).1 (detEagvIter G α β 0 z₀ zBar₀ k).2

private lemma eagvLyapunov_ge_grad_norm_sq_of_bounds {G : H → H} {zStar : H} {α c : ℕ → ℝ}
    {α_inf c_inf : ℝ} {k : ℕ}
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ G) (hzStar : G zStar = 0)
    (hα_inf_pos : 0 < α_inf) (hα_ge : α_inf ≤ α k) (hc_ge : c_inf ≤ c k)
    (hcα : 1 ≤ c_inf * α_inf) (z zBar : H) :
    α_inf / 4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ‖G z‖ ^ 2 ≤
      eagvLyapunov G zStar (eagvA α stdBeta) (eagvB stdBeta) c k z zBar := by
  set A_k := eagvA α stdBeta k
  set B_k := eagvB stdBeta k
  have hαk_pos : 0 < α k := lt_of_lt_of_le hα_inf_pos hα_ge
  have hBk_eq : B_k = (k : ℝ) + 1 := eagvB_stdBeta k
  have hAk_eq : A_k = α k * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 := eagvA_stdBeta α k
  have hBk_pos : 0 < B_k := by rw [hBk_eq]; positivity
  have hAk_pos : 0 < A_k := by rw [hAk_eq]; positivity
  have hmono_z : 0 ≤ inner ℝ (G z) (z - zStar) := by
    have hm := hmono z trivial zStar trivial
    simpa [hzStar] using hm
  have hsplit_inner :
      inner ℝ (G z) (z - zBar) = inner ℝ (G z) (z - zStar) + inner ℝ (G z) (zStar - zBar) := by
    have hsub : z - zBar = (z - zStar) + (zStar - zBar) := by abel
    rw [hsub, inner_add_right]
  have hinner_ge :
      B_k * inner ℝ (G z) (zStar - zBar) ≤ B_k * inner ℝ (G z) (z - zBar) := by
    rw [hsplit_inner, mul_add]
    linarith [mul_nonneg hBk_pos.le hmono_z]
  have hyoung :
      0 ≤ (1 / (2 * A_k)) * ‖A_k • G z + B_k • (zStar - zBar)‖ ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hyoung_expand :
      (1 / (2 * A_k)) * ‖A_k • G z + B_k • (zStar - zBar)‖ ^ 2 =
        (A_k / 2) * ‖G z‖ ^ 2 + B_k * inner ℝ (G z) (zStar - zBar) +
          (B_k ^ 2 / (2 * A_k)) * ‖zStar - zBar‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hAk_pos.le,
      Real.norm_of_nonneg hBk_pos.le, mul_pow, mul_pow, real_inner_smul_left,
      real_inner_smul_right]
    have hAk_ne : A_k ≠ 0 := hAk_pos.ne'
    field_simp
  have hratio_le : B_k ^ 2 / (2 * A_k) ≤ c k := by
    have h1 : B_k ^ 2 / (2 * A_k) = ((k : ℝ) + 1) / (α k * ((k : ℝ) + 2)) := by
      rw [hBk_eq, hAk_eq]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hα_ne : α k ≠ 0 := hαk_pos.ne'
      field_simp
    have h2 : ((k : ℝ) + 1) / (α k * ((k : ℝ) + 2)) ≤ 1 / α k := by
      rw [div_le_div_iff₀ (by positivity) hαk_pos]
      linarith
    have h3 : 1 / α k ≤ 1 / α_inf := one_div_le_one_div_of_le hα_inf_pos hα_ge
    have h4 : 1 / α_inf ≤ c_inf := (div_le_iff₀ hα_inf_pos).mpr hcα
    linarith
  have hanchor_nonneg : 0 ≤ (c k - B_k ^ 2 / (2 * A_k)) * ‖zStar - zBar‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hratio_le) (sq_nonneg _)
  have hgrad_mono :
      α_inf / 4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ‖G z‖ ^ 2 ≤ (A_k / 2) * ‖G z‖ ^ 2 := by
    rw [hAk_eq]
    have hcoef :
        α_inf / 4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤
          α k * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 / 2 := by
      have hk12 : 0 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  rw [eagvLyapunov_def]
  change _ ≤ A_k * ‖G z‖ ^ 2 + B_k * inner ℝ (G z) (z - zBar) + c k * ‖zStar - zBar‖ ^ 2
  linarith

/-- Reusable quadratic operator-norm lower bound on `eagvLyapunov` for any state `(z, zBar)`
(applicable pointwise in both deterministic and stochastic analyses): if `G` is monotone with
`G zStar = 0`, `0 < R`, `α₀ ∈ (0, 3 / (4 * R))`, `eagvAlphaInf R α₀ ≤ α j`,
`eagvCInf c₀ δ ≤ c j`, and `1 ≤ eagvCInf c₀ δ * eagvAlphaInf R α₀`, then
`(eagvAlphaInf R α₀ / 4) * (k + 1) * (k + 2) * ‖G z‖^2 ≤
eagvLyapunov G zStar (eagvA α stdBeta) (eagvB stdBeta) c k z zBar`. -/
theorem eagvLyapunov_ge_grad_norm_sq {G : H → H} {zStar : H} {R α₀ c₀ : ℝ} {α c δ : ℕ → ℝ}
    {k : ℕ} (hR : 0 < R) (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R)))
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ G) (hzStar : G zStar = 0)
    (hα_ge : ∀ j, eagvAlphaInf R α₀ ≤ α j) (hc_ge : ∀ j, eagvCInf c₀ δ ≤ c j)
    (hcα : 1 ≤ eagvCInf c₀ δ * eagvAlphaInf R α₀) (z zBar : H) :
    eagvAlphaInf R α₀ / 4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ‖G z‖ ^ 2 ≤
      eagvLyapunov G zStar (eagvA α stdBeta) (eagvB stdBeta) c k z zBar :=
  eagvLyapunov_ge_grad_norm_sq_of_bounds hmono hzStar (normal_alpha_lemma hR hα₀).2.2.1 (hα_ge k)
    (hc_ge k) hcα z zBar

/-- Initial Lyapunov upper bound at `k = 0` when `z̄^0 = z^0`:
`eagvLyapunov G zStar (eagvA α stdBeta) (eagvB stdBeta) c 0 z₀ z₀ ≤
(α 0 * R^2 + c 0) * ‖z₀ - zStar‖^2`. -/
theorem eagvLyapunov_zero_le {G : H → H} {zStar : H} {R : ℝ} {α c : ℕ → ℝ}
    (hR : 0 ≤ R) (hα₀ : 0 ≤ α 0) (hzStar : G zStar = 0)
    (hlip : ∀ z₁ z₂, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖) (z₀ : H) :
    eagvLyapunov G zStar (eagvA α stdBeta) (eagvB stdBeta) c 0 z₀ z₀ ≤
      (α 0 * R ^ 2 + c 0) * ‖z₀ - zStar‖ ^ 2 := by
  have hG0 : ‖G z₀‖ ≤ R * ‖z₀ - zStar‖ := by
    simpa [hzStar] using hlip z₀ zStar
  have hG0_sq : ‖G z₀‖ ^ 2 ≤ R ^ 2 * ‖z₀ - zStar‖ ^ 2 := by
    have h0 : 0 ≤ ‖G z₀‖ := norm_nonneg _
    have h1 : 0 ≤ R * ‖z₀ - zStar‖ := mul_nonneg hR (norm_nonneg _)
    nlinarith
  have hA0 : eagvA α stdBeta 0 = α 0 := by
    rw [eagvA_stdBeta]
    norm_num
  rw [eagvLyapunov_def, hA0, sub_self, inner_zero_right, mul_zero, add_zero,
    norm_sub_rev zStar z₀]
  nlinarith

/-- **Deterministic Moving-Anchor EAG-V Convergence (`conv_conc_convergence_thm`)**: for a monotone
`R`-Lipschitz operator `G : H → H` with `G zStar = 0`, initial step size
`α₀ ∈ (0, 3 / (4 * R))`, positive anchor parameters `0 < c₀` and `0 < δ_k` satisfying
`1 ≤ eagvCInf c₀ δ * eagvAlphaInf R α₀`, and `z̄^0 = z₀`, the moving-anchor EAG-V iterates satisfy
`‖G(z^k)‖^2 ≤ 4 * (α₀ * R^2 + c₀) * ‖z₀ - zStar‖^2 / (eagvAlphaInf R α₀ * (k + 1) * (k + 2))`
for every `k : ℕ`. -/
theorem conv_conc_convergence_thm {G : H → H} {zStar : H} {R α₀ c₀ : ℝ} {δ : ℕ → ℝ}
    (hR : 0 < R) (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R)))
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hcα : 1 ≤ eagvCInf c₀ δ * eagvAlphaInf R α₀)
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ G)
    (hlip : ∀ z₁ z₂, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖)
    (hzStar : G zStar = 0) (z₀ : H) (k : ℕ) :
    ‖G (detEagvIter G (eagvAlpha R α₀) stdBeta
        (eagvGamma (eagvB stdBeta) (eagvC c₀ δ) δ) z₀ z₀ k).1‖ ^ 2 ≤
      4 * (α₀ * R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 /
        (eagvAlphaInf R α₀ * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  set α := eagvAlpha R α₀
  set A := eagvA α stdBeta
  set B := eagvB stdBeta
  set c := eagvC c₀ δ
  set γ := eagvGamma B c δ
  set zk := (detEagvIter G α stdBeta γ z₀ z₀ k).1
  set zBark := (detEagvIter G α stdBeta γ z₀ z₀ k).2
  have hα_eq : eagvGenAlpha R α₀ stdBeta = α := funext (eagvGenAlpha_stdBeta_eq_eagvAlpha hR hα₀)
  have hα_mem : ∀ j, eagvGenAlpha R α₀ stdBeta j ∈ Set.Ioo 0 (1 / R) := by
    intro j
    rw [hα_eq]
    exact eagvAlpha_mem_Ioo_inv hR hα₀ j
  have hantitone := LpnvLm_1 hR stdBeta_mem_Ioo hα_mem hc₀ hδ hmono hlip zStar z₀ z₀
  dsimp only at hantitone
  rw [hα_eq] at hantitone
  have hVk_le_V0 : eagvLyapunov G zStar A B c k zk zBark ≤ eagvLyapunov G zStar A B c 0 z₀ z₀ :=
    hantitone (Nat.zero_le k)
  have hV0_le : eagvLyapunov G zStar A B c 0 z₀ z₀ ≤ (α₀ * R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 :=
    eagvLyapunov_zero_le hR.le hα₀.1.le hzStar hlip z₀
  have hVk_ge :
      eagvAlphaInf R α₀ / 4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ‖G zk‖ ^ 2 ≤
        eagvLyapunov G zStar A B c k zk zBark :=
    eagvLyapunov_ge_grad_norm_sq hR hα₀ hmono hzStar
      (fun j ↦ (eagvAlpha_mem_Icc hR hα₀ j).1)
      (eagvCInf_le_eagvC hc₀.le fun j ↦ (hδ j).le) hcα zk zBark
  have hα_inf_pos : 0 < eagvAlphaInf R α₀ := (normal_alpha_lemma hR hα₀).2.2.1
  have hden_pos : 0 < eagvAlphaInf R α₀ * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  rw [le_div_iff₀ hden_pos]
  linarith

/-- Existence of an explicit initial anchor weight `c₀ > 0` satisfying
`1 ≤ eagvCInf c₀ δ * eagvAlphaInf R α₀` whenever `0 < R`, `α₀ ∈ (0, 3 / (4 * R))`, `0 < δ k`, and
`∑ log(1 + δ k) < ∞`. -/
theorem exists_c0_eagvCInf_mul_eagvAlphaInf_ge_one {R α₀ : ℝ} {δ : ℕ → ℝ}
    (hR : 0 < R) (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) (hδ : ∀ k, 0 < δ k)
    (hsum : Summable fun k ↦ Real.log (1 + δ k)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ 1 ≤ eagvCInf c₀ δ * eagvAlphaInf R α₀ := by
  have hα_inf_pos : 0 < eagvAlphaInf R α₀ := (normal_alpha_lemma hR hα₀).2.2.1
  refine ⟨Real.exp (∑' k, Real.log (1 + δ k)) / eagvAlphaInf R α₀, by positivity, ?_⟩
  rw [eagvCInf_eq_mul_exp (by positivity) (fun k ↦ (hδ k).le) hsum]
  have hexp :
      Real.exp (∑' k, Real.log (1 + δ k)) * Real.exp (-∑' k, Real.log (1 + δ k)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hα_ne : eagvAlphaInf R α₀ ≠ 0 := hα_inf_pos.ne'
  have heq :
      Real.exp (∑' k, Real.log (1 + δ k)) / eagvAlphaInf R α₀ *
          Real.exp (-∑' k, Real.log (1 + δ k)) * eagvAlphaInf R α₀ = 1 := by
    calc Real.exp (∑' k, Real.log (1 + δ k)) / eagvAlphaInf R α₀ *
            Real.exp (-∑' k, Real.log (1 + δ k)) * eagvAlphaInf R α₀
        = Real.exp (∑' k, Real.log (1 + δ k)) * Real.exp (-∑' k, Real.log (1 + δ k)) *
            (eagvAlphaInf R α₀ / eagvAlphaInf R α₀) := by ring
      _ = 1 := by rw [hexp, div_self hα_ne, mul_one]
  linarith

end DeterministicEAGV

/-! ### Convex-concave `R`-smooth saddle-function specialization -/

section SaddleFunction

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Direct convex-concave `R`-smooth saddle-function specialization of `LpnvLm_1`: for
`f : H₁ → H₂ → ℝ` convex-concave and `R`-smooth (`0 < R`), `β_k ∈ (0, 1)`,
`α_k = eagvGenAlpha R α₀ β k ∈ (0, 1 / R)`, `0 < c₀`, and `0 < δ_k`, the Lyapunov functional along
`detEagvIter (saddleOperator f) α β γ z₀ zBar₀` is nonincreasing (`Antitone`). -/
theorem LpnvLm_1_saddle {f : H₁ → H₂ → ℝ} {R α₀ c₀ : ℝ} {β δ : ℕ → ℝ}
    (hR : 0 < R) (hcc : IsConvexConcave f) (hsmooth : IsSmoothSaddleFunction R f)
    (hβ : ∀ k, β k ∈ Set.Ioo 0 1)
    (hα : ∀ k, eagvGenAlpha R α₀ β k ∈ Set.Ioo 0 (1 / R))
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (zStar z₀ zBar₀ : WithLp 2 (H₁ × H₂)) :
    let α := eagvGenAlpha R α₀ β
    let A := eagvA α β
    let B := eagvB β
    let c := eagvC c₀ δ
    let γ := eagvGamma B c δ
    Antitone (fun k ↦
      eagvLyapunov (saddleOperator f) zStar A B c k
        (detEagvIter (saddleOperator f) α β γ z₀ zBar₀ k).1
        (detEagvIter (saddleOperator f) α β γ z₀ zBar₀ k).2) :=
  LpnvLm_1 hR hβ hα hc₀ hδ (hsmooth.isMonotoneOperatorOn_univ_saddleOperator hcc)
    hsmooth.norm_saddleOperator_sub_le zStar z₀ zBar₀

/-- Direct convex-concave `R`-smooth saddle-function specialization of
`conv_conc_convergence_thm`: at any global saddle point `(xStar, yStar)` of `f : H₁ → H₂ → ℝ`,
under `0 < R`, `α₀ ∈ (0, 3 / (4 * R))`, `0 < c₀`, `0 < δ_k`, and
`1 ≤ eagvCInf c₀ δ * eagvAlphaInf R α₀`, the deterministic moving-anchor EAG-V iterates satisfy
`‖G_f(z^k)‖^2 ≤ 4 * (α₀ * R^2 + c₀) * ‖z₀ - (xStar, yStar)‖^2 /`
`(eagvAlphaInf R α₀ * (k + 1) * (k + 2))` for every `k : ℕ`. -/
theorem conv_conc_convergence_thm_saddle {f : H₁ → H₂ → ℝ} {xStar : H₁} {yStar : H₂}
    {R α₀ c₀ : ℝ} {δ : ℕ → ℝ}
    (hR : 0 < R) (hcc : IsConvexConcave f) (hsmooth : IsSmoothSaddleFunction R f)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R)))
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hcα : 1 ≤ eagvCInf c₀ δ * eagvAlphaInf R α₀)
    (hzStar : IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    (z₀ : WithLp 2 (H₁ × H₂)) (k : ℕ) :
    ‖saddleOperator f (detEagvIter (saddleOperator f) (eagvAlpha R α₀) stdBeta
        (eagvGamma (eagvB stdBeta) (eagvC c₀ δ) δ) z₀ z₀ k).1‖ ^ 2 ≤
      4 * (α₀ * R ^ 2 + c₀) * ‖z₀ - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 /
        (eagvAlphaInf R α₀ * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  have hz0 : saddleOperator f (WithLp.toLp 2 (xStar, yStar)) = 0 :=
    (hsmooth.isSaddlePointOn_univ_iff_saddleOperator_eq_zero
      (z := WithLp.toLp 2 (xStar, yStar)) hcc).mp hzStar
  exact conv_conc_convergence_thm hR hα₀ hc₀ hδ hcα
    (hsmooth.isMonotoneOperatorOn_univ_saddleOperator hcc)
    hsmooth.norm_saddleOperator_sub_le hz0 z₀ k

end SaddleFunction

/-! ### Intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

/-- Telescoping anchor-decay parameter `δ_k = 1 / ((k + 1) * (k + 3)) = 1 / ((k + 2)^2 - 1)` used
in our concrete moving-anchor EAG-V benchmark witness. -/
noncomputable def benchmarkDelta (k : ℕ) : ℝ :=
  1 / (((k : ℝ) + 1) * ((k : ℝ) + 3))

/-- Definitional unfolding of `benchmarkDelta`. -/
@[simp, grind =]
theorem benchmarkDelta_def (k : ℕ) :
    benchmarkDelta k = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3)) := by
  rfl

/-- Strict positivity `0 < benchmarkDelta k` for every `k : ℕ`. -/
theorem benchmarkDelta_pos (k : ℕ) : 0 < benchmarkDelta k := by
  rw [benchmarkDelta_def]
  positivity

private lemma prod_one_add_benchmarkDelta (k : ℕ) :
    ∏ j ∈ Finset.range k, (1 + benchmarkDelta j) = 2 * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
    rw [Finset.prod_range_succ, ih, benchmarkDelta_def]
    push_cast
    field_simp
    ring

/-- Log-summability `∑ log(1 + benchmarkDelta k) < ∞` of `benchmarkDelta`. -/
theorem summable_log_one_add_benchmarkDelta :
    Summable fun k ↦ Real.log (1 + benchmarkDelta k) := by
  refine summable_of_sum_range_le (fun k ↦ Real.log_nonneg (by linarith [benchmarkDelta_pos k]))
    (c := Real.log 2) fun k ↦ ?_
  have hpos : ∀ j ∈ Finset.range k, 1 + benchmarkDelta j ≠ 0 :=
    fun j _ ↦ by linarith [benchmarkDelta_pos j]
  rw [← Real.log_prod hpos, prod_one_add_benchmarkDelta]
  refine Real.log_le_log (by positivity) ?_
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Lower bound `c₀ / 2 ≤ eagvCInf c₀ benchmarkDelta` for every `0 ≤ c₀`. -/
theorem half_mul_le_eagvCInf_benchmarkDelta {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    c₀ / 2 ≤ eagvCInf c₀ benchmarkDelta := by
  refine le_ciInf fun k ↦ ?_
  rw [eagvC_eq_div_prod, prod_one_add_benchmarkDelta]
  have hprod_pos : 0 < 2 * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by positivity
  have hprod_le : 2 * ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact div_le_div_of_nonneg_left hc₀ hprod_pos hprod_le

/-- Joint non-vacuity and concrete `O(1 / k^2)` convergence witness on `EuclideanSpace ℝ (Fin 2)`
for the non-symmetric monotone `1`-Lipschitz bilinear saddle operator `GameTheory.planarSkew`
(`G(x₀, x₁) = (-x₁, x₀)`, `R = 1`, `z^* = 0`, `z^0 = (1, 0) ≠ 0`, `α_0 = 1 / 2 ∈ (0, 3 / 4)`,
`δ = benchmarkDelta`, and `c_0 = 6`): all hypotheses of `conv_conc_convergence_thm` hold
simultaneously and yield the explicit rational `208 / (3 * (k + 1) * (k + 2))` bound on
`‖G(z^k)‖^2`. -/
theorem planarSkew_movingAnchor_convergence (k : ℕ) :
    let z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let γ := eagvGamma (eagvB stdBeta) (eagvC 6 benchmarkDelta) benchmarkDelta
    z₀ ≠ 0 ∧
      Summable (fun j ↦ Real.log (1 + benchmarkDelta j)) ∧
      1 ≤ eagvCInf 6 benchmarkDelta * eagvAlphaInf 1 (1 / 2) ∧
      ‖GameTheory.planarSkew
          (detEagvIter GameTheory.planarSkew (eagvAlpha 1 (1 / 2)) stdBeta γ z₀ z₀ k).1‖ ^ 2 ≤
        208 / (3 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  intro z₀ γ
  have hz₀_norm : ‖z₀ - (0 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp [z₀]
  have hz₀_ne : z₀ ≠ 0 := by
    intro h
    have h0 : ‖z₀ - (0 : EuclideanSpace ℝ (Fin 2))‖ = 0 := by simp [h]
    linarith
  have hα₀_mem : (1 / 2 : ℝ) ∈ Set.Ioo 0 (3 / (4 * (1 : ℝ))) := by norm_num
  have hα_lb : 3 / 8 ≤ eagvAlphaInf 1 (1 / 2) := by
    have h := (normal_alpha_lemma (R := 1) (α₀ := 1 / 2) one_pos hα₀_mem).2.1
    norm_num at h
    exact h
  have hc_lb : (3 : ℝ) ≤ eagvCInf 6 benchmarkDelta := by
    have h := half_mul_le_eagvCInf_benchmarkDelta (c₀ := 6) (by norm_num)
    linarith
  have hcα : 1 ≤ eagvCInf 6 benchmarkDelta * eagvAlphaInf 1 (1 / 2) := by nlinarith
  have hlip : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin 2),
      ‖GameTheory.planarSkew z₁ - GameTheory.planarSkew z₂‖ ≤ 1 * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    simpa [dist_eq_norm] using GameTheory.lipschitzWith_one_planarSkew.dist_le_mul z₁ z₂
  have hp0 : GameTheory.planarSkew 0 = 0 := by
    ext i
    fin_cases i
    · simp
    · simp
  have hconv := conv_conc_convergence_thm (G := GameTheory.planarSkew) (zStar := 0)
    (R := 1) (α₀ := 1 / 2) (c₀ := 6) (δ := benchmarkDelta)
    one_pos hα₀_mem (by norm_num) benchmarkDelta_pos hcα
    (GameTheory.isMonotoneOperatorOn_planarSkew Set.univ) hlip hp0 z₀ k
  refine ⟨hz₀_ne, summable_log_one_add_benchmarkDelta, hcα, ?_⟩
  rw [hz₀_norm] at hconv
  have hk12_pos : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  have hα_pos : 0 < eagvAlphaInf 1 (1 / 2) := by linarith
  have h26 : 26 / eagvAlphaInf 1 (1 / 2) ≤ 208 / 3 := by
    rw [div_le_div_iff₀ hα_pos (by norm_num)]
    linarith
  have hbound :
      4 * ((1 / 2 : ℝ) * 1 ^ 2 + 6) * 1 ^ 2 /
          (eagvAlphaInf 1 (1 / 2) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤
        208 / (3 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    calc 4 * ((1 / 2 : ℝ) * 1 ^ 2 + 6) * 1 ^ 2 /
            (eagvAlphaInf 1 (1 / 2) * ((k : ℝ) + 1) * ((k : ℝ) + 2))
        = (26 / eagvAlphaInf 1 (1 / 2)) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
            have hnum : 4 * ((1 / 2 : ℝ) * 1 ^ 2 + 6) * 1 ^ 2 = 26 := by norm_num
            rw [hnum, mul_assoc (eagvAlphaInf 1 (1 / 2)), div_div]
      _ ≤ (208 / 3) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) :=
            div_le_div_of_nonneg_right h26 hk12_pos.le
      _ = 208 / (3 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
            rw [div_div, ← mul_assoc]
  exact le_trans hconv hbound

end Papers.arxiv_2506_07290
