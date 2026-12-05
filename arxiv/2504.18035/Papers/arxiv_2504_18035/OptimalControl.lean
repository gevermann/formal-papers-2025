module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: D
Bhanu Prakash and D K K Vamsi, "Dynamics and Control of Additional Food Provided Prey-Predator
Systems exhibiting Holling Type-III Functional Response and Intra-specific Competition among
Predators", arXiv:2504.18035 (v1), https://arxiv.org/abs/2504.18035. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_18035.DilatedPMP

/-!
# Time-Optimal Control Applications: Bang-Bang Strategies and Singular Arcs

Formalization of Subsections 9.1 and 9.2 of Section 9 (`sec:3iscdtimecontrol`) of D Bhanu Prakash
and D K K Vamsi, *Dynamics and Control of Additional Food Provided Prey-Predator Systems exhibiting
Holling Type-III Functional Response and Intra-specific Competition among Predators*
(`arXiv:2504.18035v1`):

- Pontryagin Maximum Principle for additional-food quality control `α(s) ∈ [α_min, α_max]`
  (`pontryagin_maximum_principle_alphaControl`) and quantity control `ξ(s) ∈ [ξ_min, ξ_max]`
  (`pontryagin_maximum_principle_xiControl`) on the time-dilated systems `\eqref{3iscdalpha}` and
  `\eqref{3iscdxi}`;
- Bang-bang switching characterizations (`optimalControl_alpha_bangBang`,
  `optimalControl_xi_bangBang`);
- Exact time derivatives of the switching functions (`hasDerivAt_alphaSwitchFn`,
  `hasDerivAt_xiSwitchFn`) and singular-arc costate ratios (`singularArc_alpha_first_eq`,
  `singularArc_alpha_second_eq_repaired`, `singularArc_xi_first_eq`, `singularArc_xi_second_eq`).

## Main declarations

- `Papers.arxiv_2504_18035.pontryagin_maximum_principle_alphaControl`,
  `Papers.arxiv_2504_18035.optimalControl_alpha_bangBang`,
  `Papers.arxiv_2504_18035.singularArc_alpha_first_eq`,
  `Papers.arxiv_2504_18035.hasDerivAt_alphaSwitchFn`,
  `Papers.arxiv_2504_18035.singularArc_alpha_second_eq_repaired`: Subsection 9.1 (`α`-control).
- `Papers.arxiv_2504_18035.pontryagin_maximum_principle_xiControl`,
  `Papers.arxiv_2504_18035.optimalControl_xi_bangBang`,
  `Papers.arxiv_2504_18035.singularArc_xi_first_eq`,
  `Papers.arxiv_2504_18035.hasDerivAt_xiSwitchFn`,
  `Papers.arxiv_2504_18035.singularArc_xi_second_eq`: Subsection 9.2 (`ξ`-control).

## Source correspondence (`arXiv:2504.18035v1`)

- Section 9 (`sec:3iscdtimecontrol`), Subsection 9.1 (`\eqref{3iscdalpha}`,
  `\eqref{3iscdapbyq1}`, repaired `\eqref{3iscdapbyq2}`):
  `pontryagin_maximum_principle_alphaControl`, `optimalControl_alpha_bangBang`,
  `singularArc_alpha_first_eq`, `hasDerivAt_alphaSwitchFn`,
  `singularArc_alpha_second_eq_repaired`.
- Subsection 9.2 (`\eqref{3iscdxi}`, `\eqref{3iscdxpbyq1}`, `\eqref{3iscdxpbyq2}`):
  `pontryagin_maximum_principle_xiControl`, `optimalControl_xi_bangBang`,
  `singularArc_xi_first_eq`, `hasDerivAt_xiSwitchFn`, `singularArc_xi_second_eq`.

## Formalization Notes

In Subsection 9.1, equation `\eqref{3iscdapbyq2}` for `d/ds (∂ℍ/∂α) = 0` retains `(1 + αξ)`
terms in the denominator that cancel identically and writes `-2ε` instead of `-ε y` inside
`(δ - m - ε y)` in the numerator (see `Errata.lean`). Here we prove the exact derivative identity
`hasDerivAt_alphaSwitchFn` and the repaired singular-arc ratio
`singularArc_alpha_second_eq_repaired`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2504_18035

/-! ### 1. Quality of Additional Food (`α`) as Control Parameter (Subsection 9.1) -/

section AlphaControl

/-- **Pontryagin Maximum Principle for `α`-control (`\eqref{3iscdalpha}`)**:
when `α(s) ∈ [α_min, α_max]` (`0 ≤ α_min ≤ α_max`) is the control and `ξ ≥ 0` is fixed, any
time-optimal pair `(S_bar, α_bar)` joining `z₀ ∈ posQuad` to `z_target` admits a cost multiplier
`lam ≥ 0` and absolutely continuous costates `p, q` satisfying the adjoint ODEs and Hamiltonian
minimization over `[α_min, α_max]`. -/
theorem pontryagin_maximum_principle_alphaControl
    {γ δ m ε ξ α_min α_max S_bar : ℝ} {z₀ z_target : ℝ × ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε) (hξ : 0 ≤ ξ)
    (hα_min : 0 ≤ α_min) (hα_le : α_min ≤ α_max) (hS_bar : 0 < S_bar)
    (hz₀ : z₀ ∈ posQuad)
    (α_bar : Dynamics.EkelandControl 0 S_bar (Icc α_min α_max))
    (z_bar : ℝ → ℝ × ℝ)
    (hz_bar_cont : ContinuousOn z_bar (Icc 0 S_bar))
    (hz_bar_0 : z_bar 0 = z₀) (hz_bar_S : z_bar S_bar = z_target)
    (hz_bar_sol : ∀ s ∈ Icc 0 S_bar,
      z_bar s = z₀ + ∫ r in (0 : ℝ)..s,
        dilatedField γ δ m ε (α_bar.rep r : ℝ) ξ (z_bar r))
    (h_opt : ∀ (S : ℝ), 0 < S → ∀ (α : Dynamics.EkelandControl 0 S (Icc α_min α_max))
      (z : ℝ → ℝ × ℝ),
      ContinuousOn z (Icc 0 S) → z 0 = z₀ → z S = z_target →
      (∀ s ∈ Icc 0 S, z s = z₀ + ∫ r in (0 : ℝ)..s,
        dilatedField γ δ m ε (α.rep r : ℝ) ξ (z r)) →
      S_bar ≤ S) :
    ∃ (lam : ℝ) (p q : ℝ → ℝ),
      0 ≤ lam ∧ lam + |p S_bar| + |q S_bar| ≠ 0 ∧
      AbsolutelyContinuousOnInterval p 0 S_bar ∧
      AbsolutelyContinuousOnInterval q 0 S_bar ∧
      (∀ s ∈ Icc 0 S_bar,
        p s = p S_bar - ∫ r in s..S_bar,
          costateRhsFst γ δ m ε (α_bar.rep r : ℝ) ξ (z_bar r).1 (z_bar r).2 (p r) (q r)) ∧
      (∀ s ∈ Icc 0 S_bar,
        q s = q S_bar - ∫ r in s..S_bar,
          costateRhsSnd δ m ε (α_bar.rep r : ℝ) ξ (z_bar r).1 (z_bar r).2 (p r) (q r)) ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 S_bar),
        HasDerivAt p
          (costateRhsFst γ δ m ε (α_bar.rep s : ℝ) ξ (z_bar s).1 (z_bar s).2 (p s) (q s)) s ∧
        HasDerivAt q
          (costateRhsSnd δ m ε (α_bar.rep s : ℝ) ξ (z_bar s).1 (z_bar s).2 (p s) (q s)) s) ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 S_bar),
        dilatedHamiltonian γ δ m ε (α_bar.rep s : ℝ) ξ (z_bar s).1 (z_bar s).2 (p s) (q s) =
          -lam) ∧
      (∀ s ∈ Icc 0 S_bar, ∀ v ∈ Icc α_min α_max,
        -lam ≤ dilatedHamiltonian γ δ m ε v ξ (z_bar s).1 (z_bar s).2 (p s) (q s)) ∧
      (∀ s ∈ Icc 0 S_bar, ∃ v ∈ Icc α_min α_max,
        dilatedHamiltonian γ δ m ε v ξ (z_bar s).1 (z_bar s).2 (p s) (q s) = -lam) := by
  have : Nonempty (Icc α_min α_max) := ⟨⟨α_min, left_mem_Icc.mpr hα_le⟩⟩
  obtain ⟨lam, p, q, hlam, hnt, hpac, hqac, hpsol, hqsol, hpqd, hHae, hHle, hHatt⟩ :=
    pontryagin_maximum_principle_dilated (U := Icc α_min α_max) (ξ_max := ξ)
      hγ hδ hε hS_bar hz₀ (fun u ↦ (u : ℝ)) (fun _ ↦ ξ) continuous_subtype_val continuous_const
      (fun u ↦ hα_min.trans u.2.1) (fun _ ↦ hξ) (fun _ ↦ le_rfl)
      α_bar z_bar hz_bar_cont hz_bar_0 hz_bar_S hz_bar_sol h_opt
  refine ⟨lam, p, q, hlam, hnt, hpac, hqac, hpsol, hqsol, hpqd, hHae, ?_, ?_⟩
  · exact fun s hs v hv ↦ hHle s hs ⟨v, hv⟩
  · intro s hs
    obtain ⟨v, hv⟩ := hHatt s hs
    exact ⟨(v : ℝ), v.2, hv⟩

/-- **Bang-bang control law for `α`**: any admissible control value `α ∈ [α_min, α_max]`
minimizing `dilatedHamiltonian` over `[α_min, α_max]` equals `α_max` when `alphaSwitchFn < 0` and
equals `α_min` when `alphaSwitchFn > 0`. -/
theorem optimalControl_alpha_bangBang {γ δ m ε ξ x y p q α_min α_max α : ℝ}
    (hα_mem : α ∈ Icc α_min α_max)
    (hmin : ∀ v ∈ Icc α_min α_max,
      dilatedHamiltonian γ δ m ε α ξ x y p q ≤ dilatedHamiltonian γ δ m ε v ξ x y p q) :
    (alphaSwitchFn γ m ε ξ x y p q < 0 → α = α_max) ∧
    (0 < alphaSwitchFn γ m ε ξ x y p q → α = α_min) := by
  have hα_le : α_min ≤ α_max := hα_mem.1.trans hα_mem.2
  constructor
  · intro hneg
    have h1 := hmin α_max (right_mem_Icc.mpr hα_le)
    rw [dilatedHamiltonian_alpha_linear, dilatedHamiltonian_alpha_linear] at h1
    have h2 : alphaSwitchFn γ m ε ξ x y p q * (α - α_max) ≤ 0 := by linarith
    have h3 : 0 ≤ α - α_max := nonneg_of_mul_nonpos_right h2 hneg
    linarith [hα_mem.2]
  · intro hpos
    have h1 := hmin α_min (left_mem_Icc.mpr hα_le)
    rw [dilatedHamiltonian_alpha_linear, dilatedHamiltonian_alpha_linear] at h1
    have h2 : alphaSwitchFn γ m ε ξ x y p q * (α - α_min) ≤ 0 := by linarith
    have h3 : α - α_min ≤ 0 := nonpos_of_mul_nonpos_right h2 hpos
    linarith [hα_mem.1]

/-- **First singular-arc equation for `α`-control (`\eqref{3iscdapbyq1}`)**:
whenever `alphaSwitchFn = 0`, `p * x * ξ * (1 - x / γ) = q * ξ * (m * y + ε * y ^ 2)`, and under
the nondegeneracy conditions `q ≠ 0`, `ξ ≠ 0`, `x ≠ 0`, `x ≠ γ`,
`p / q = (m * y + ε * y ^ 2) / (x * (1 - x / γ))`. -/
theorem singularArc_alpha_first_eq {γ m ε ξ x y p q : ℝ}
    (hsw : alphaSwitchFn γ m ε ξ x y p q = 0) :
    p * x * ξ * (1 - x / γ) = q * ξ * (m * y + ε * y ^ 2) ∧
    (q ≠ 0 → ξ ≠ 0 → x ≠ 0 → x ≠ γ →
      p / q = (m * y + ε * y ^ 2) / (x * (1 - x / γ))) := by
  rw [alphaSwitchFn_def] at hsw
  have heq : p * x * ξ * (1 - x / γ) = q * ξ * (m * y + ε * y ^ 2) := by linarith
  refine ⟨heq, fun hq hξ hx hxγ ↦ ?_⟩
  have h1g : 1 - x / γ ≠ 0 := by
    intro h0
    have : x = γ := by
      have : x / γ = 1 := by linarith
      exact (div_eq_one_iff_eq (fun hγ0 ↦ by simp [hγ0] at this)).mp this
    exact hxγ this
  have hden : x * (1 - x / γ) ≠ 0 := mul_ne_zero hx h1g
  rw [div_eq_div_iff hq hden]
  refine mul_right_cancel₀ hξ ?_
  calc p * (x * (1 - x / γ)) * ξ = p * x * ξ * (1 - x / γ) := by ring
    _ = q * ξ * (m * y + ε * y ^ 2) := heq
    _ = (m * y + ε * y ^ 2) * q * ξ := by ring

/-- **Exact time derivative of `alphaSwitchFn` along state-costate trajectories**:
along any differentiable trajectory `(x, y, p, q)` solving the dilated state and adjoint
equations at `s`, `d/ds (∂ℍ/∂α)` equals the exact polynomial expression in `(x, y, p, q)`. -/
theorem hasDerivAt_alphaSwitchFn {γ δ m ε ξ s : ℝ} {α x y p q : ℝ → ℝ}
    (hx : HasDerivAt x (dilatedFst γ (α s) ξ (x s) (y s)) s)
    (hy : HasDerivAt y (dilatedSnd δ m ε (α s) ξ (x s) (y s)) s)
    (hp : HasDerivAt p (costateRhsFst γ δ m ε (α s) ξ (x s) (y s) (p s) (q s)) s)
    (hq : HasDerivAt q (costateRhsSnd δ m ε (α s) ξ (x s) (y s) (p s) (q s)) s) :
    HasDerivAt (fun t ↦ alphaSwitchFn γ m ε ξ (x t) (y t) (p t) (q t))
      (p s * ξ * x s *
          (x s * y s - 2 * x s ^ 2 +
            4 / γ * x s ^ 3 - 2 / γ ^ 2 * x s ^ 4 - x s * y s * (m + ε * y s)) -
        q s * ξ * y s *
          (2 * x s ^ 2 * (1 - x s / γ) * (δ - m - ε * y s) +
            δ * ε * y s * (x s ^ 2 + ξ))) s := by
  have h1x : HasDerivAt (fun t ↦ 1 - x t / γ) (-(dilatedFst γ (α s) ξ (x s) (y s) / γ)) s := by
    simpa only [zero_sub] using (hasDerivAt_const s (1 : ℝ)).fun_sub (hx.div_const γ)
  have hterm1 : HasDerivAt (fun t ↦ p t * x t * ξ * (1 - x t / γ))
      (((costateRhsFst γ δ m ε (α s) ξ (x s) (y s) (p s) (q s) * x s +
        p s * dilatedFst γ (α s) ξ (x s) (y s)) * ξ) * (1 - x s / γ) +
        p s * x s * ξ * (-(dilatedFst γ (α s) ξ (x s) (y s) / γ))) s :=
    (((hp.mul hx).mul_const ξ).mul h1x)
  have hy2 : HasDerivAt (fun t ↦ y t ^ 2) (2 * y s * dilatedSnd δ m ε (α s) ξ (x s) (y s)) s := by
    simpa [mul_comm] using hy.fun_pow 2
  have hmy : HasDerivAt (fun t ↦ m * y t + ε * y t ^ 2)
      (m * dilatedSnd δ m ε (α s) ξ (x s) (y s) +
        ε * (2 * y s * dilatedSnd δ m ε (α s) ξ (x s) (y s))) s :=
    (hy.const_mul m).fun_add (hy2.const_mul ε)
  have hterm2 : HasDerivAt (fun t ↦ q t * ξ * (m * y t + ε * y t ^ 2))
      ((costateRhsSnd δ m ε (α s) ξ (x s) (y s) (p s) (q s) * ξ) * (m * y s + ε * y s ^ 2) +
        q s * ξ * (m * dilatedSnd δ m ε (α s) ξ (x s) (y s) +
          ε * (2 * y s * dilatedSnd δ m ε (α s) ξ (x s) (y s)))) s :=
    ((hq.mul_const ξ).mul hmy)
  have heq_fn : (fun t ↦ alphaSwitchFn γ m ε ξ (x t) (y t) (p t) (q t)) =
      fun t ↦ p t * x t * ξ * (1 - x t / γ) - q t * ξ * (m * y t + ε * y t ^ 2) := by
    ext t; exact alphaSwitchFn_def γ m ε ξ (x t) (y t) (p t) (q t)
  rw [heq_fn]
  refine (hterm1.sub hterm2).congr_deriv ?_
  rw [dilatedFst_def, dilatedSnd_def, costateRhsFst_def, costateRhsSnd_def]
  ring

/-- **Repaired second singular-arc equation for `α`-control (`\eqref{3iscdapbyq2}`)**:
if `alphaSwitchFn` vanishes identically on `(s₁, s₂)` (`s₁ < s₂`) along a differentiable trajectory
`(x, y, p, q)` solving the dilated state and costate equations at `s ∈ Ioo s₁ s₂`, then
`p s * ξ * x s * D = q s * ξ * y s * N`, and when `q s ≠ 0`, `ξ ≠ 0`, `x s ≠ 0`, and `D ≠ 0`,
`p s / q s = (y s / x s) * (N / D)` where
`N = 2 * x^2 * (1 - x/γ) * (δ - m - ε * y) + δ * ε * y * (x^2 + ξ)` and
`D = x * y - 2 * x^2 + 4/γ * x^3 - 2/γ^2 * x^4 - x * y * (m + ε * y)`. -/
theorem singularArc_alpha_second_eq_repaired {γ δ m ε ξ s₁ s₂ s : ℝ} {α x y p q : ℝ → ℝ}
    (hs : s ∈ Ioo s₁ s₂)
    (hsing : ∀ t ∈ Ioo s₁ s₂, alphaSwitchFn γ m ε ξ (x t) (y t) (p t) (q t) = 0)
    (hx : HasDerivAt x (dilatedFst γ (α s) ξ (x s) (y s)) s)
    (hy : HasDerivAt y (dilatedSnd δ m ε (α s) ξ (x s) (y s)) s)
    (hp : HasDerivAt p (costateRhsFst γ δ m ε (α s) ξ (x s) (y s) (p s) (q s)) s)
    (hq : HasDerivAt q (costateRhsSnd δ m ε (α s) ξ (x s) (y s) (p s) (q s)) s) :
    let num : ℝ := 2 * x s ^ 2 * (1 - x s / γ) * (δ - m - ε * y s) +
      δ * ε * y s * (x s ^ 2 + ξ)
    let den : ℝ := x s * y s - 2 * x s ^ 2 +
      4 / γ * x s ^ 3 - 2 / γ ^ 2 * x s ^ 4 - x s * y s * (m + ε * y s)
    p s * ξ * x s * den = q s * ξ * y s * num ∧
    (q s ≠ 0 → ξ ≠ 0 → x s ≠ 0 → den ≠ 0 → p s / q s = (y s / x s) * (num / den)) := by
  intro num den
  have hd := hasDerivAt_alphaSwitchFn hx hy hp hq
  have hd0 : deriv (fun t ↦ alphaSwitchFn γ m ε ξ (x t) (y t) (p t) (q t)) s = 0 := by
    have hev : (fun t ↦ alphaSwitchFn γ m ε ξ (x t) (y t) (p t) (q t)) =ᶠ[𝓝 s] 0 := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact hsing t ht
    rw [hev.deriv_eq]
    exact deriv_const s (0 : ℝ)
  rw [hd.deriv] at hd0
  have heq : p s * ξ * x s * den = q s * ξ * y s * num := by
    dsimp only [num, den]; linarith
  refine ⟨heq, fun hq0 hξ0 hx0 hden0 ↦ ?_⟩
  rw [div_eq_iff hq0, div_mul_div_comm, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hx0 hden0)]
  have h1 : p s * (x s * den) * ξ = y s * num * q s * ξ := by
    calc p s * (x s * den) * ξ = p s * ξ * x s * den := by ring
      _ = q s * ξ * y s * num := heq
      _ = y s * num * q s * ξ := by ring
  exact mul_right_cancel₀ hξ0 h1

end AlphaControl

/-! ### 2. Quantity of Additional Food (`ξ`) as Control Parameter (Subsection 9.2) -/

section XiControl

/-- **Pontryagin Maximum Principle for `ξ`-control (`\eqref{3iscdxi}`)**:
when `ξ(s) ∈ [ξ_min, ξ_max]` (`0 ≤ ξ_min ≤ ξ_max`) is the control and `α ≥ 0` is fixed, any
time-optimal pair `(S_bar, ξ_bar)` joining `z₀ ∈ posQuad` to `z_target` admits a cost multiplier
`lam ≥ 0` and absolutely continuous costates `p, q` satisfying the adjoint ODEs and Hamiltonian
minimization over `[ξ_min, ξ_max]`. -/
theorem pontryagin_maximum_principle_xiControl
    {γ δ m ε α ξ_min ξ_max S_bar : ℝ} {z₀ z_target : ℝ × ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε) (hα : 0 ≤ α)
    (hξ_min : 0 ≤ ξ_min) (hξ_le : ξ_min ≤ ξ_max) (hS_bar : 0 < S_bar)
    (hz₀ : z₀ ∈ posQuad)
    (ξ_bar : Dynamics.EkelandControl 0 S_bar (Icc ξ_min ξ_max))
    (z_bar : ℝ → ℝ × ℝ)
    (hz_bar_cont : ContinuousOn z_bar (Icc 0 S_bar))
    (hz_bar_0 : z_bar 0 = z₀) (hz_bar_S : z_bar S_bar = z_target)
    (hz_bar_sol : ∀ s ∈ Icc 0 S_bar,
      z_bar s = z₀ + ∫ r in (0 : ℝ)..s,
        dilatedField γ δ m ε α (ξ_bar.rep r : ℝ) (z_bar r))
    (h_opt : ∀ (S : ℝ), 0 < S → ∀ (ξ : Dynamics.EkelandControl 0 S (Icc ξ_min ξ_max))
      (z : ℝ → ℝ × ℝ),
      ContinuousOn z (Icc 0 S) → z 0 = z₀ → z S = z_target →
      (∀ s ∈ Icc 0 S, z s = z₀ + ∫ r in (0 : ℝ)..s,
        dilatedField γ δ m ε α (ξ.rep r : ℝ) (z r)) →
      S_bar ≤ S) :
    ∃ (lam : ℝ) (p q : ℝ → ℝ),
      0 ≤ lam ∧ lam + |p S_bar| + |q S_bar| ≠ 0 ∧
      AbsolutelyContinuousOnInterval p 0 S_bar ∧
      AbsolutelyContinuousOnInterval q 0 S_bar ∧
      (∀ s ∈ Icc 0 S_bar,
        p s = p S_bar - ∫ r in s..S_bar,
          costateRhsFst γ δ m ε α (ξ_bar.rep r : ℝ) (z_bar r).1 (z_bar r).2 (p r) (q r)) ∧
      (∀ s ∈ Icc 0 S_bar,
        q s = q S_bar - ∫ r in s..S_bar,
          costateRhsSnd δ m ε α (ξ_bar.rep r : ℝ) (z_bar r).1 (z_bar r).2 (p r) (q r)) ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 S_bar),
        HasDerivAt p
          (costateRhsFst γ δ m ε α (ξ_bar.rep s : ℝ) (z_bar s).1 (z_bar s).2 (p s) (q s)) s ∧
        HasDerivAt q
          (costateRhsSnd δ m ε α (ξ_bar.rep s : ℝ) (z_bar s).1 (z_bar s).2 (p s) (q s)) s) ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 S_bar),
        dilatedHamiltonian γ δ m ε α (ξ_bar.rep s : ℝ) (z_bar s).1 (z_bar s).2 (p s) (q s) =
          -lam) ∧
      (∀ s ∈ Icc 0 S_bar, ∀ v ∈ Icc ξ_min ξ_max,
        -lam ≤ dilatedHamiltonian γ δ m ε α v (z_bar s).1 (z_bar s).2 (p s) (q s)) ∧
      (∀ s ∈ Icc 0 S_bar, ∃ v ∈ Icc ξ_min ξ_max,
        dilatedHamiltonian γ δ m ε α v (z_bar s).1 (z_bar s).2 (p s) (q s) = -lam) := by
  have : Nonempty (Icc ξ_min ξ_max) := ⟨⟨ξ_min, left_mem_Icc.mpr hξ_le⟩⟩
  obtain ⟨lam, p, q, hlam, hnt, hpac, hqac, hpsol, hqsol, hpqd, hHae, hHle, hHatt⟩ :=
    pontryagin_maximum_principle_dilated (U := Icc ξ_min ξ_max) (ξ_max := ξ_max)
      hγ hδ hε hS_bar hz₀ (fun _ ↦ α) (fun u ↦ (u : ℝ)) continuous_const continuous_subtype_val
      (fun _ ↦ hα) (fun u ↦ hξ_min.trans u.2.1) (fun u ↦ u.2.2)
      ξ_bar z_bar hz_bar_cont hz_bar_0 hz_bar_S hz_bar_sol h_opt
  refine ⟨lam, p, q, hlam, hnt, hpac, hqac, hpsol, hqsol, hpqd, hHae, ?_, ?_⟩
  · exact fun s hs v hv ↦ hHle s hs ⟨v, hv⟩
  · intro s hs
    obtain ⟨v, hv⟩ := hHatt s hs
    exact ⟨(v : ℝ), v.2, hv⟩

/-- **Bang-bang control law for `ξ`**: any admissible control value `ξ ∈ [ξ_min, ξ_max]`
minimizing `dilatedHamiltonian` over `[ξ_min, ξ_max]` equals `ξ_max` when `xiSwitchFn < 0` and
equals `ξ_min` when `xiSwitchFn > 0`. -/
theorem optimalControl_xi_bangBang {γ δ m ε α x y p q ξ_min ξ_max ξ : ℝ}
    (hξ_mem : ξ ∈ Icc ξ_min ξ_max)
    (hmin : ∀ v ∈ Icc ξ_min ξ_max,
      dilatedHamiltonian γ δ m ε α ξ x y p q ≤ dilatedHamiltonian γ δ m ε α v x y p q) :
    (xiSwitchFn γ δ m ε α x y p q < 0 → ξ = ξ_max) ∧
    (0 < xiSwitchFn γ δ m ε α x y p q → ξ = ξ_min) := by
  have hξ_le : ξ_min ≤ ξ_max := hξ_mem.1.trans hξ_mem.2
  constructor
  · intro hneg
    have h1 := hmin ξ_max (right_mem_Icc.mpr hξ_le)
    rw [dilatedHamiltonian_xi_linear, dilatedHamiltonian_xi_linear] at h1
    have h2 : xiSwitchFn γ δ m ε α x y p q * (ξ - ξ_max) ≤ 0 := by linarith
    have h3 : 0 ≤ ξ - ξ_max := nonneg_of_mul_nonpos_right h2 hneg
    linarith [hξ_mem.2]
  · intro hpos
    have h1 := hmin ξ_min (left_mem_Icc.mpr hξ_le)
    rw [dilatedHamiltonian_xi_linear, dilatedHamiltonian_xi_linear] at h1
    have h2 : xiSwitchFn γ δ m ε α x y p q * (ξ - ξ_min) ≤ 0 := by linarith
    have h3 : ξ - ξ_min ≤ 0 := nonpos_of_mul_nonpos_right h2 hpos
    linarith [hξ_mem.1]

/-- **First singular-arc equation for `ξ`-control (`\eqref{3iscdxpbyq1}`)**:
whenever `xiSwitchFn = 0`, `p * x * (1 - x / γ) * α + δ * q * y = q * α * y * (m + ε * y)`, and
under the nondegeneracy conditions `q ≠ 0`, `α ≠ 0`, `x ≠ 0`, `x ≠ γ`,
`p / q = y * (α * (m + ε * y) - δ) / (α * x * (1 - x / γ))`. -/
theorem singularArc_xi_first_eq {γ δ m ε α x y p q : ℝ}
    (hsw : xiSwitchFn γ δ m ε α x y p q = 0) :
    p * x * (1 - x / γ) * α + δ * q * y = q * α * y * (m + ε * y) ∧
    (q ≠ 0 → α ≠ 0 → x ≠ 0 → x ≠ γ →
      p / q = y * (α * (m + ε * y) - δ) / (α * x * (1 - x / γ))) := by
  rw [xiSwitchFn_def] at hsw
  have heq : p * x * (1 - x / γ) * α + δ * q * y = q * α * y * (m + ε * y) := by linarith
  refine ⟨heq, fun hq hα hx hxγ ↦ ?_⟩
  have h1g : 1 - x / γ ≠ 0 := by
    intro h0
    have : x = γ := by
      have : x / γ = 1 := by linarith
      exact (div_eq_one_iff_eq (fun hγ0 ↦ by simp [hγ0] at this)).mp this
    exact hxγ this
  have hden : α * x * (1 - x / γ) ≠ 0 := mul_ne_zero (mul_ne_zero hα hx) h1g
  rw [div_eq_div_iff hq hden]
  calc p * (α * x * (1 - x / γ)) = p * x * (1 - x / γ) * α := by ring
    _ = q * α * y * (m + ε * y) - δ * q * y := by linarith
    _ = y * (α * (m + ε * y) - δ) * q := by ring

/-- **Exact time derivative of `xiSwitchFn` along state-costate trajectories**:
along any differentiable trajectory `(x, y, p, q)` solving the dilated state and adjoint
equations at `s`, `d/ds (∂ℍ/∂ξ)` equals the exact polynomial expression in `(x, y, p, q)`. -/
theorem hasDerivAt_xiSwitchFn {γ δ m ε α s : ℝ} {ξ x y p q : ℝ → ℝ}
    (hx : HasDerivAt x (dilatedFst γ α (ξ s) (x s) (y s)) s)
    (hy : HasDerivAt y (dilatedSnd δ m ε α (ξ s) (x s) (y s)) s)
    (hp : HasDerivAt p (costateRhsFst γ δ m ε α (ξ s) (x s) (y s) (p s) (q s)) s)
    (hq : HasDerivAt q (costateRhsSnd δ m ε α (ξ s) (x s) (y s) (p s) (q s)) s) :
    HasDerivAt (fun t ↦ xiSwitchFn γ δ m ε α (x t) (y t) (p t) (q t))
      (p s * x s ^ 2 *
          (-2 * α * x s * (1 - x s / γ) ^ 2 +
            (α + δ - α * (m + ε * y s)) * y s) +
        q s * y s *
          (δ * ε * y s * (1 + x s ^ 2 - α * x s ^ 2) -
            2 * α * x s ^ 2 * (δ - m - ε * y s) * (1 - x s / γ))) s := by
  have h1x : HasDerivAt (fun t ↦ 1 - x t / γ) (-(dilatedFst γ α (ξ s) (x s) (y s) / γ)) s := by
    simpa only [zero_sub] using (hasDerivAt_const s (1 : ℝ)).fun_sub (hx.div_const γ)
  have hterm1 : HasDerivAt (fun t ↦ p t * x t * (1 - x t / γ) * α)
      (((costateRhsFst γ δ m ε α (ξ s) (x s) (y s) (p s) (q s) * x s +
        p s * dilatedFst γ α (ξ s) (x s) (y s)) * (1 - x s / γ) +
        p s * x s * (-(dilatedFst γ α (ξ s) (x s) (y s) / γ))) * α) s :=
    (((hp.mul hx).mul h1x).mul_const α)
  have hterm2 : HasDerivAt (fun t ↦ δ * q t * y t)
      (δ * costateRhsSnd δ m ε α (ξ s) (x s) (y s) (p s) (q s) * y s +
        δ * q s * dilatedSnd δ m ε α (ξ s) (x s) (y s)) s :=
    ((hq.const_mul δ).mul hy)
  have hmy : HasDerivAt (fun t ↦ m + ε * y t)
      (ε * dilatedSnd δ m ε α (ξ s) (x s) (y s)) s := by
    simpa only [zero_add] using (hasDerivAt_const s m).fun_add (hy.const_mul ε)
  have hterm3 : HasDerivAt (fun t ↦ q t * α * y t * (m + ε * y t))
      (((costateRhsSnd δ m ε α (ξ s) (x s) (y s) (p s) (q s) * α) * y s +
        q s * α * dilatedSnd δ m ε α (ξ s) (x s) (y s)) * (m + ε * y s) +
        q s * α * y s * (ε * dilatedSnd δ m ε α (ξ s) (x s) (y s))) s :=
    (((hq.mul_const α).mul hy).mul hmy)
  have heq_fn : (fun t ↦ xiSwitchFn γ δ m ε α (x t) (y t) (p t) (q t)) =
      fun t ↦ p t * x t * (1 - x t / γ) * α + δ * q t * y t -
        q t * α * y t * (m + ε * y t) := by
    ext t; exact xiSwitchFn_def γ δ m ε α (x t) (y t) (p t) (q t)
  rw [heq_fn]
  refine ((hterm1.add hterm2).sub hterm3).congr_deriv ?_
  rw [dilatedFst_def, dilatedSnd_def, costateRhsFst_def, costateRhsSnd_def]
  ring

/-- **Second singular-arc equation for `ξ`-control (`\eqref{3iscdxpbyq2}`)**:
if `xiSwitchFn` vanishes identically on `(s₁, s₂)` (`s₁ < s₂`) along a differentiable trajectory
`(x, y, p, q)` solving the dilated state and costate equations at `s ∈ Ioo s₁ s₂`, then
`p s * x s ^ 2 * D = q s * y s * N`, and when `q s ≠ 0`, `x s ≠ 0`, and `D ≠ 0`,
`p s / q s = (y s / x s ^ 2) * (N / D)` where
`N = δ * ε * y * (1 + x^2 - α * x^2) - 2 * α * x^2 * (δ - m - ε * y) * (1 - x/γ)` and
`D = 2 * α * x * (1 - x/γ)^2 - (α + δ - α * (m + ε * y)) * y`. -/
theorem singularArc_xi_second_eq {γ δ m ε α s₁ s₂ s : ℝ} {ξ x y p q : ℝ → ℝ}
    (hs : s ∈ Ioo s₁ s₂)
    (hsing : ∀ t ∈ Ioo s₁ s₂, xiSwitchFn γ δ m ε α (x t) (y t) (p t) (q t) = 0)
    (hx : HasDerivAt x (dilatedFst γ α (ξ s) (x s) (y s)) s)
    (hy : HasDerivAt y (dilatedSnd δ m ε α (ξ s) (x s) (y s)) s)
    (hp : HasDerivAt p (costateRhsFst γ δ m ε α (ξ s) (x s) (y s) (p s) (q s)) s)
    (hq : HasDerivAt q (costateRhsSnd δ m ε α (ξ s) (x s) (y s) (p s) (q s)) s) :
    let num : ℝ := δ * ε * y s * (1 + x s ^ 2 - α * x s ^ 2) -
      2 * α * x s ^ 2 * (δ - m - ε * y s) * (1 - x s / γ)
    let den : ℝ := 2 * α * x s * (1 - x s / γ) ^ 2 -
      (α + δ - α * (m + ε * y s)) * y s
    p s * x s ^ 2 * den = q s * y s * num ∧
    (q s ≠ 0 → x s ≠ 0 → den ≠ 0 → p s / q s = (y s / x s ^ 2) * (num / den)) := by
  intro num den
  have hd := hasDerivAt_xiSwitchFn hx hy hp hq
  have hd0 : deriv (fun t ↦ xiSwitchFn γ δ m ε α (x t) (y t) (p t) (q t)) s = 0 := by
    have hev : (fun t ↦ xiSwitchFn γ δ m ε α (x t) (y t) (p t) (q t)) =ᶠ[𝓝 s] 0 := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact hsing t ht
    rw [hev.deriv_eq]
    exact deriv_const s (0 : ℝ)
  rw [hd.deriv] at hd0
  have heq : p s * x s ^ 2 * den = q s * y s * num := by
    dsimp only [num, den]; linarith
  refine ⟨heq, fun hq0 hx0 hden0 ↦ ?_⟩
  rw [div_eq_iff hq0, div_mul_div_comm, div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero (pow_ne_zero 2 hx0) hden0)]
  calc p s * (x s ^ 2 * den) = p s * x s ^ 2 * den := by ring
    _ = q s * y s * num := heq
    _ = y s * num * q s := by ring

end XiControl

end Papers.arxiv_2504_18035

end
