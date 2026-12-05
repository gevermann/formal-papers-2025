module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang and Matthias Ehrhardt,
"A Generalized Second-Order Positivity-Preserving Numerical Method for Non-Autonomous Dynamical
Systems with Applications", arXiv:2510.03420 (v1), https://arxiv.org/abs/2510.03420.
Original paper copyright (c) 2025 Manh Tuan Hoang and Matthias Ehrhardt, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_03420.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Well-Known Second-Order Positivity-Preserving NSFD Schemes

This module formalizes Section 2 of Manh Tuan Hoang and Matthias Ehrhardt, *A Generalized
Second-Order Positivity-Preserving Numerical Method for Non-Autonomous Dynamical Systems with
Applications* (`arXiv:2510.03420v1`), covering three existing families of second-order
positivity-preserving nonstandard finite difference (NSFD) methods and the structural nullcline
obstruction that motivates Section 3:

1. **Alalhareth production–destruction NSFD scheme**: implicit step relation
   `Papers.arxiv_2510_03420.IsProdDestNSFDStep`, explicit rational update
   `Papers.arxiv_2510_03420.prodDestNSFDStep`, their equivalence, unconditional positivity
   preservation on `interior (ODE.nonnegOrthant (Fin n))`, the third-order local truncation error
   bound `Papers.arxiv_2510_03420.prodDestNSFDStep_local_error_isBigO`, and the scalar
   counterexample
   `Papers.arxiv_2510_03420.not_prodDestNSFDStep_local_error_of_printed_plus_rhs`.
2. **Alalhareth weight-switching NSFD scheme**: state-dependent weight
   `Papers.arxiv_2510_03420.switchingNSFDWeight`, implicit step relation
   `Papers.arxiv_2510_03420.IsSwitchingNSFDStep`, explicit piecewise update
   `Papers.arxiv_2510_03420.switchingNSFDStep`, their equivalence, unconditional positivity
   preservation, the third-order local truncation error bound
   `Papers.arxiv_2510_03420.switchingNSFDStep_local_error_isBigO`, and the scalar counterexample
   `Papers.arxiv_2510_03420.not_switchingNSFDStep_local_error_of_printed_neg_branch`.
3. **Conte $\alpha$-NSFD scheme**: implicit step relation
   `Papers.arxiv_2510_03420.IsAlphaNSFDStep`, explicit update
   `Papers.arxiv_2510_03420.alphaNSFDStep`, reduction to `prodDestNSFDStep` when `∀ i, α i = 1`,
   equivalence with the implicit step relation for `∀ i, 0 ≤ α i`, positivity preservation under
   `0 ≤ S.rhs t y i + α i * y i * S.g i t y` (and unconditionally when `∀ i, 1 ≤ α i`) together
   with the positivity counterexample
   `Papers.arxiv_2510_03420.not_isPositivityPreserving_alphaNSFDStep_of_printed_bound`, the
   third-order local truncation error bound
   `Papers.arxiv_2510_03420.alphaNSFDStep_local_error_isBigO`, and the first-derivative
   counterexample `Papers.arxiv_2510_03420.not_alphaNSFDStep_local_error_of_printed_first_deriv`.
4. **Nullcline nonvanishing obstruction & joint positive witness**: the two-dimensional
   non-autonomous system `Papers.arxiv_2510_03420.nullclineExampleRHS`, its boundary-inward
   property, the interior points `(a, b)` and `(c, d)` where individual components vanish (violating
   the nonvanishing denominator requirement shared by all three Section 2 second-order conditions),
   and the joint non-degenerate positive witness
   `Papers.arxiv_2510_03420.existingSchemes_positive_witness`.

## Main declarations

- `Papers.arxiv_2510_03420.IsProdDestNSFDStep`, `Papers.arxiv_2510_03420.prodDestNSFDStep`,
  `Papers.arxiv_2510_03420.isProdDestNSFDStep_iff_eq`,
  `Papers.arxiv_2510_03420.prodDestNSFDStep_mem_interior_nonnegOrthant`,
  `Papers.arxiv_2510_03420.isPositivityPreserving_prodDestNSFDStep`,
  `Papers.arxiv_2510_03420.prodDestNSFDStep_local_error_isBigO`,
  `Papers.arxiv_2510_03420.not_prodDestNSFDStep_local_error_of_printed_plus_rhs`.
- `Papers.arxiv_2510_03420.switchingNSFDWeight`,
  `Papers.arxiv_2510_03420.IsSwitchingNSFDStep`, `Papers.arxiv_2510_03420.switchingNSFDStep`,
  `Papers.arxiv_2510_03420.isSwitchingNSFDStep_iff_eq`,
  `Papers.arxiv_2510_03420.switchingNSFDStep_mem_interior_nonnegOrthant`,
  `Papers.arxiv_2510_03420.isPositivityPreserving_switchingNSFDStep`,
  `Papers.arxiv_2510_03420.switchingNSFDStep_local_error_isBigO`,
  `Papers.arxiv_2510_03420.not_switchingNSFDStep_local_error_of_printed_neg_branch`.
- `Papers.arxiv_2510_03420.IsAlphaNSFDStep`, `Papers.arxiv_2510_03420.alphaNSFDStep`,
  `Papers.arxiv_2510_03420.isAlphaNSFDStep_iff_isProdDestNSFDStep`,
  `Papers.arxiv_2510_03420.alphaNSFDStep_eq_prodDestNSFDStep`,
  `Papers.arxiv_2510_03420.isAlphaNSFDStep_iff_eq`,
  `Papers.arxiv_2510_03420.alphaNSFDStep_mem_interior_nonnegOrthant`,
  `Papers.arxiv_2510_03420.isPositivityPreserving_alphaNSFDStep`,
  `Papers.arxiv_2510_03420.isPositivityPreserving_alphaNSFDStep_of_one_le`,
  `Papers.arxiv_2510_03420.not_isPositivityPreserving_alphaNSFDStep_of_printed_bound`,
  `Papers.arxiv_2510_03420.alphaNSFDStep_local_error_isBigO`,
  `Papers.arxiv_2510_03420.not_alphaNSFDStep_local_error_of_printed_first_deriv`.
- `Papers.arxiv_2510_03420.nullclineExampleRHS`,
  `Papers.arxiv_2510_03420.isBoundaryInward_nullclineExampleRHS`,
  `Papers.arxiv_2510_03420.nullclineExampleRHS_fst_at_ab`,
  `Papers.arxiv_2510_03420.nullclineExampleRHS_snd_at_cd`,
  `Papers.arxiv_2510_03420.nullclineExampleRHS_violates_nonvanishing`,
  `Papers.arxiv_2510_03420.existingSchemes_positive_witness`.

## Source correspondence

- Source preprint: `arXiv:2510.03420v1`, Section 2:
  - `\eqref{eq:NSFD1}`, `\eqref{eq:NSFD1aR}`, `\eqref{eq:NSFD1a}`:
    `IsProdDestNSFDStep`, `prodDestNSFDStep`, `isProdDestNSFDStep_iff_eq`,
    `prodDestNSFDStep_mem_interior_nonnegOrthant`, `isPositivityPreserving_prodDestNSFDStep`,
    `prodDestNSFDStep_local_error_isBigO`, `existingSchemes_positive_witness`.
  - `\eqref{eq:NSFD2}`, `\eqref{eq:NSFD2a}`:
    `switchingNSFDWeight`, `IsSwitchingNSFDStep`, `switchingNSFDStep`,
    `isSwitchingNSFDStep_iff_eq`, `switchingNSFDStep_mem_interior_nonnegOrthant`,
    `isPositivityPreserving_switchingNSFDStep`, `switchingNSFDStep_local_error_isBigO`,
    `existingSchemes_positive_witness`.
  - `\eqref{eq:NSFD3}`, `\eqref{eq:NSFD3aR}`, `\eqref{eq:NSFD3a}`:
    `IsAlphaNSFDStep`, `alphaNSFDStep`, `alphaNSFDStep_eq_prodDestNSFDStep`,
    `isAlphaNSFDStep_iff_eq`, `isPositivityPreserving_alphaNSFDStep`,
    `isPositivityPreserving_alphaNSFDStep_of_one_le`, `alphaNSFDStep_local_error_isBigO`,
    `existingSchemes_positive_witness`.
  - `\eqref{eq:7}`, `\eqref{eq:8}` (Section 2 nullcline remark):
    `nullclineExampleRHS`, `isBoundaryInward_nullclineExampleRHS`,
    `nullclineExampleRHS_violates_nonvanishing`.

## Formalization notes

Four statement discrepancies in Section 2 of `arXiv:2510.03420v1` are repaired and accompanied by
counterexamples on one-dimensional compartmental systems satisfying all standing assumptions:

1. In `\label{Lemma1}` (`arXiv:2510.03420v1`, p. 4, line 277), the right-hand side of
   `\eqref{eq:5}` is written as $F_i(t, y) = f_i(t, y) + y_i g(t, y)$ rather than
   $F_i(t, y) = f_i(t, y) - y_i g_i(t, y)$. `prodDestNSFDStep_local_error_isBigO` uses
   `S.rhs t y i = S.f i t y - y i * S.g i t y`, and
   `not_prodDestNSFDStep_local_error_of_printed_plus_rhs` shows that substituting
   $f_i + y_i g_i$ fails to achieve $\mathcal{O}(\Delta t^3)$ local error.
2. In `\label{Lemma2}` (`arXiv:2510.03420v1`, p. 4, lines 299–305), the statement refers to
   `\eqref{eq:NSFD1}` instead of `\eqref{eq:NSFD2}`, and the negative branch ($F_i(t, y) < 0$) of
   `\eqref{eq:NSFD2a}` is printed as
   $2 F_i / y_i^2 - (F_i y_i^2)^{-1} \sum_j (\partial_t F_i + \sum_j \partial_{y_j} F_i F_j)$
   rather than $-2 F_i / y_i + F_i^{-1} (\partial_t F_i + \sum_{j=1}^n \partial_{y_j} F_i F_j)$.
   `switchingNSFDStep_local_error_isBigO` proves the repaired formula, while
   `not_switchingNSFDStep_local_error_of_printed_neg_branch` refutes the printed negative branch
   even for $n = 1$.
3. In the positivity discussion preceding `\label{Lemma3}` (`arXiv:2510.03420v1`, p. 5, line 322),
   the positivity threshold for `\eqref{eq:NSFD3aR}` is written as
   $\alpha^i \geq F_i / (y_i g_i)$ rather than $\alpha^i \geq -F_i / (y_i g_i)$ (equivalently
   $0 \leq F_i + \alpha^i y_i g_i$). `isPositivityPreserving_alphaNSFDStep` proves positivity under
   $0 \leq F_i + \alpha^i y_i g_i$, and
   `not_isPositivityPreserving_alphaNSFDStep_of_printed_bound` refutes the printed inequality.
4. In `\label{Lemma3}` (`arXiv:2510.03420v1`, p. 5, lines 326–329), the statement refers to
   `\eqref{eq:NSFD1}` instead of `\eqref{eq:NSFD3aR}` and `\eqref{eq:NSFD3a}` equates the first
   step-size derivative $(\partial \phi_i / \partial \Delta t)(0, t, y)$ (which equals $1$ by
   `\eqref{eq:6}`) rather than the second derivative
   $(\partial^2 \phi_i / \partial \Delta t^2)(0, t, y)$ to $2 \alpha^i g_i + v_i / F_i$.
   `alphaNSFDStep_local_error_isBigO` proves the second-derivative condition, and
   `not_alphaNSFDStep_local_error_of_printed_first_deriv` shows that even when the printed
   first-derivative identity is consistent with `\eqref{eq:6}`, the local error need not be
   $\mathcal{O}(\Delta t^3)$.
-/

@[expose] public section

open Filter Function Metric Real Set
open scoped Asymptotics ContDiff Nat NNReal Topology

namespace Papers.arxiv_2510_03420

/-! ## Private Taylor, Rational-Step, and One-Dimensional Counterexample Infrastructure -/

section PrivateHelpers

/-- Any `C^3` function `δ` at `0` satisfying `δ(h) = O(h^3)` as `h → 0⁺` has vanishing value, first
derivative, and second derivative at `0`. -/
private theorem eq_zero_of_contDiffAt_three_isBigO_pow_three {δ : ℝ → ℝ}
    (hδ : ContDiffAt ℝ 3 δ 0) (hO : δ =O[𝓝[>] 0] (fun h ↦ h ^ 3)) :
    δ 0 = 0 ∧ deriv δ 0 = 0 ∧ iteratedDeriv 2 δ 0 = 0 := by
  have hcub0 : Tendsto (fun h : ℝ ↦ h ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun h : ℝ ↦ h ^ 3) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : δ 0 = 0 := tendsto_nhds_unique
    (hδ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hO.trans_tendsto hcub0)
  have ht1 : Tendsto (fun h ↦ δ h / h) (𝓝[>] 0) (𝓝 (deriv δ 0)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp (hδ.differentiableAt (by norm_num)).hasDerivAt
    have hm : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
    refine (hs.mono_left hm).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (_ : 0 < h); simp [slope_def_field, h0]
  obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp hO
  have ht1_zero : Tendsto (fun h ↦ δ h / h) (𝓝[>] 0) (𝓝 0) := by
    have hc1 : ContinuousAt (fun h : ℝ ↦ |C₁| * h ^ 2) 0 := by fun_prop
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |C₁| * h ^ 2) ?_
      (by simpa using hc1.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [hC₁, self_mem_nhdsWithin] with h hh (hh_pos : 0 < h)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hh_pos] at hh
    exact (hh.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (pow_nonneg hh_pos.le 3))).trans_eq (by ring)
  have h1 : deriv δ 0 = 0 := tendsto_nhds_unique ht1 ht1_zero
  have hquad : (fun h ↦ (iteratedDeriv 2 δ 0 / 2) * h ^ 2) =O[𝓝[>] 0] (fun h ↦ h ^ 3) :=
    (hO.sub (isBigO_pow_three_sub_taylor_two_nhdsGT hδ)).congr'
      (Eventually.of_forall fun h ↦ by rw [h0, h1]; ring) EventuallyEq.rfl
  obtain ⟨C₂, hC₂⟩ := Asymptotics.isBigO_iff.mp hquad
  have ht2_zero : Tendsto (fun _ : ℝ ↦ |iteratedDeriv 2 δ 0 / 2|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc2 : ContinuousAt (fun h : ℝ ↦ |C₂| * h) 0 := by fun_prop
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |C₂| * h) ?_
      (by simpa using hc2.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [hC₂, self_mem_nhdsWithin] with h hh (hh_pos : 0 < h)
    rw [Real.norm_eq_abs, abs_abs]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_pos hh_pos] at hh
    have hle : |iteratedDeriv 2 δ 0 / 2| * h ^ 2 ≤ (|C₂| * h) * h ^ 2 :=
      (hh.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (pow_nonneg hh_pos.le 3))).trans_eq (by ring)
    exact le_of_mul_le_mul_right hle (pow_pos hh_pos 2)
  have h2 : iteratedDeriv 2 δ 0 = 0 := by
    linarith [abs_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht2_zero)]
  exact ⟨h0, h1, h2⟩

/-- Second derivative at `0` of the difference of two `C^3` functions at `0`. -/
private theorem iteratedDeriv_two_sub {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (hg : ContDiffAt ℝ 3 g 0) :
    iteratedDeriv 2 (fun h ↦ f h - g h) 0 = iteratedDeriv 2 f 0 - iteratedDeriv 2 g 0 := by
  have hd_ev : deriv (fun h ↦ f h - g h) =ᶠ[𝓝 0] fun h ↦ deriv f h - deriv g h := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with h h1 h2
    exact ((h1.differentiableAt (by norm_num)).hasDerivAt.sub
      (h2.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd_ev.deriv_eq]
  have hdf := ((hf.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hdg := ((hg.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hd_sub : HasDerivAt (fun h ↦ deriv f h - deriv g h)
      (deriv (deriv f) 0 - deriv (deriv g) 0) 0 := hdf.sub hdg
  rw [hd_sub.deriv]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]

/-- Second-order jet at `h = 0` of the canonical rational NSFD step
`ψ(h) = a + θ(h) * b / (1 + c * θ(h))` when `θ` is `C^3` at `0` with `θ(0) = 0` and `θ'(0) = 1`. -/
private theorem rationalStep_jet {θ : ℝ → ℝ} (a b c : ℝ)
    (hθ_cd : ContDiffAt ℝ 3 θ 0) (hθ0 : θ 0 = 0) (hθ1 : deriv θ 0 = 1) :
    ContDiffAt ℝ 3 (fun h ↦ a + θ h * b / (1 + c * θ h)) 0 ∧
      (fun h ↦ a + θ h * b / (1 + c * θ h)) 0 = a ∧
      deriv (fun h ↦ a + θ h * b / (1 + c * θ h)) 0 = b ∧
      iteratedDeriv 2 (fun h ↦ a + θ h * b / (1 + c * θ h)) 0 =
        b * (iteratedDeriv 2 θ 0 - 2 * c) := by
  let ψ : ℝ → ℝ := fun h ↦ a + θ h * b / (1 + c * θ h)
  have hden_cd : ContDiffAt ℝ 3 (fun h ↦ 1 + c * θ h) 0 :=
    contDiffAt_const.add (contDiffAt_const.mul hθ_cd)
  have hden0 : 1 + c * θ 0 ≠ 0 := by simp [hθ0]
  have hψ_cd : ContDiffAt ℝ 3 ψ 0 :=
    contDiffAt_const.add ((hθ_cd.mul contDiffAt_const).div hden_cd hden0)
  have hden_ne_ev : ∀ᶠ h in 𝓝 0, 1 + c * θ h ≠ 0 :=
    hden_cd.continuousAt.eventually_ne hden0
  have hθ_diff_ev : ∀ᶠ h in 𝓝 0, DifferentiableAt ℝ θ h :=
    (hθ_cd.eventually (by simp)).mono fun _ hh ↦ hh.differentiableAt (by norm_num)
  have hψ_deriv_ev : ∀ᶠ h in 𝓝 0, HasDerivAt ψ (b * deriv θ h / (1 + c * θ h) ^ 2) h := by
    filter_upwards [hden_ne_ev, hθ_diff_ev] with h hne hdiff
    have hnum : HasDerivAt (fun s ↦ θ s * b) (deriv θ h * b) h := hdiff.hasDerivAt.mul_const b
    have hden : HasDerivAt (fun s ↦ 1 + c * θ s) (c * deriv θ h) h := by
      simpa only [zero_add] using (hdiff.hasDerivAt.const_mul c).const_add 1
    have hdiv : HasDerivAt (fun s ↦ θ s * b / (1 + c * θ s))
        ((deriv θ h * b * (1 + c * θ h) - θ h * b * (c * deriv θ h)) /
          (1 + c * θ h) ^ 2) h := hnum.div hden hne
    exact ((hasDerivAt_const h a).add hdiv).congr_deriv (by ring)
  have hd1 : deriv ψ 0 = b := by
    have hd0 := hψ_deriv_ev.self_of_nhds.deriv
    rw [hd0, hθ0, hθ1]
    ring
  have hd_eq : deriv ψ =ᶠ[𝓝 0] fun h ↦ b * deriv θ h / (1 + c * θ h) ^ 2 :=
    hψ_deriv_ev.mono fun _ hh ↦ hh.deriv
  have hd2 : iteratedDeriv 2 ψ 0 = b * (iteratedDeriv 2 θ 0 - 2 * c) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd_eq.deriv_eq]
    have hdθ_has : HasDerivAt (deriv θ) (iteratedDeriv 2 θ 0) 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hθ_cd.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
    have hlin0 : HasDerivAt (fun h ↦ 1 + c * θ h) c 0 := by
      have hθ_has0 : HasDerivAt θ 1 0 := hθ1 ▸ (hθ_cd.differentiableAt (by norm_num)).hasDerivAt
      simpa only [mul_one, zero_add] using (hθ_has0.const_mul c).const_add 1
    have hsq0 : HasDerivAt (fun h ↦ (1 + c * θ h) ^ 2) (2 * c) 0 := by
      convert hlin0.mul hlin0 using 1
      · ext s; simp [sq]
      · simp [hθ0]; ring
    have hquot0 : HasDerivAt (fun h ↦ b * deriv θ h / (1 + c * θ h) ^ 2)
        ((b * iteratedDeriv 2 θ 0 * (1 + c * θ 0) ^ 2 - b * deriv θ 0 * (2 * c)) /
          ((1 + c * θ 0) ^ 2) ^ 2) 0 := (hdθ_has.const_mul b).div hsq0 (by simp [hθ0])
    rw [hquot0.deriv, hθ0, hθ1]
    ring
  exact ⟨hψ_cd, by simp [hθ0], hd1, hd2⟩

/-- Eventual algebraic identity `1 / (1 + θ(h)) = 1 + θ(h) * (-1) / (1 + 1 * θ(h))` along
`𝓝[>] 0` whenever `θ` is continuous at `0` with `θ(0) = 0`. -/
private theorem inv_one_add_eventuallyEq {θ : ℝ → ℝ}
    (hθ_cont : ContinuousAt θ 0) (hθ0 : θ 0 = 0) :
    (fun h ↦ 1 / (1 + θ h)) =ᶠ[𝓝[>] 0] fun h ↦ 1 + θ h * (-1) / (1 + 1 * θ h) := by
  have hne : ∀ᶠ h in 𝓝[>] 0, 1 + θ h ≠ 0 :=
    ((continuousAt_const.add hθ_cont).eventually_ne (by simp [hθ0])).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hne] with h hh
  have hh1 : 1 + 1 * θ h ≠ 0 := by simpa only [one_mul] using hh
  field_simp [hh, hh1]
  ring

/-- Unified second-order local truncation error lemma for any one-step coordinate update locally
equivalent along `𝓝[>] 0` to the rational surrogate `y_i + ϕ F_i / (1 + c ϕ)`. -/
private theorem rational_step_local_error {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ϕ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} {i : Fin n} {c : ℝ} {stepCoord : ℝ → ℝ}
    (hϕ : IsDenominatorFun ϕ) (ht : 0 ≤ t) (hy_pos : y t ∈ interior (ODE.nonnegOrthant (Fin n)))
    (hϕ_cd : ContDiffAt ℝ 3 (fun h ↦ ϕ h t (y t)) 0) (hy_cd : ContDiffAt ℝ 3 (fun s ↦ y s i) t)
    (hy_sol : ∀ᶠ s in 𝓝 t, HasDerivAt y (F s (y s)) s)
    (hF_diff : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ F p.1 p.2 i) (t, y t))
    (hF_ne : F t (y t) i ≠ 0)
    (h_ev : stepCoord =ᶠ[𝓝[>] 0] fun h ↦ y t i + ϕ h t (y t) * F t (y t) i / (1 + c * ϕ h t (y t)))
    (hϕ_d2 : iteratedDeriv 2 (fun h ↦ ϕ h t (y t)) 0 =
      2 * c + trajectoryJet F i t (y t) / F t (y t) i) :
    (fun h ↦ stepCoord h - y (t + h) i) =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  have hϕ_cd2 : ContDiffAt ℝ 2 (fun h ↦ ϕ h t (y t)) 0 := hϕ_cd.of_le (by norm_num)
  obtain ⟨hψ_cd, hψ0, hψ1, hψ2⟩ := rationalStep_jet (y t i) (F t (y t) i) c hϕ_cd
    (hϕ.apply_zero ht hy_pos hϕ_cd2) (hϕ.deriv_zero ht hy_pos hϕ_cd2)
  have h1 := isBigO_pow_three_sub_taylor_two_nhdsGT hψ_cd
  dsimp only at hψ0
  rw [hψ0, hψ1, hψ2, hϕ_d2, add_sub_cancel_left, mul_div_cancel₀ _ hF_ne] at h1
  refine (h1.sub (ode_coord_taylor_order_three_nhdsGT hy_cd hy_sol hF_diff)).congr' ?_
    EventuallyEq.rfl
  filter_upwards [h_ev] with h hh
  rw [hh]
  ring

/-- Exponential Mickens denominator function `(exp (τ * h) - 1) / τ` (with value `h` at `τ = 0`),
whose second derivative at `h = 0` equals `τ`. -/
private noncomputable def expDenom (τ h : ℝ) : ℝ :=
  if τ = 0 then h else (Real.exp (τ * h) - 1) / τ

private theorem expDenom_pos (τ : ℝ) {h : ℝ} (hh : 0 < h) : 0 < expDenom τ h := by
  dsimp only [expDenom]
  split_ifs with hτ
  · exact hh
  · rcases lt_or_gt_of_ne hτ with hneg | hpos
    · have hexp : Real.exp (τ * h) - 1 < 0 := by
        linarith [Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hneg hh)]
      exact div_pos_of_neg_of_neg hexp hneg
    · have hexp : 0 < Real.exp (τ * h) - 1 := by
        linarith [Real.one_lt_exp_iff.mpr (mul_pos hpos hh)]
      exact div_pos hexp hpos

private theorem contDiff_expDenom (τ : ℝ) : ContDiff ℝ 3 (expDenom τ) := by
  unfold expDenom
  split_ifs with hτ
  · exact contDiff_id
  · exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const).div_const τ

private theorem expDenom_jet (τ : ℝ) :
    expDenom τ 0 = 0 ∧ deriv (expDenom τ) 0 = 1 ∧ iteratedDeriv 2 (expDenom τ) 0 = τ := by
  unfold expDenom
  split_ifs with hτ
  · subst hτ
    refine ⟨rfl, by simp, ?_⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun h : ℝ ↦ h) = fun _ ↦ (1 : ℝ) from funext deriv_id]
    simp
  · have hderiv_all : ∀ h : ℝ,
        HasDerivAt (fun s ↦ (Real.exp (τ * s) - 1) / τ) (Real.exp (τ * h)) h := fun h ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ τ * s) τ h := by
        simpa only [mul_one] using (hasDerivAt_id' h).const_mul τ
      exact ((hlin.exp.sub_const 1).div_const τ).congr_deriv (mul_div_cancel_right₀ _ hτ)
    have hd_eq : deriv (fun s ↦ (Real.exp (τ * s) - 1) / τ) = fun h ↦ Real.exp (τ * h) :=
      funext fun h ↦ (hderiv_all h).deriv
    refine ⟨by simp, by simpa using (hderiv_all 0).deriv, ?_⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd_eq]
    have hlin0 : HasDerivAt (fun h : ℝ ↦ τ * h) τ 0 := by
      simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul τ
    exact (by simpa using hlin0.exp : HasDerivAt (fun h : ℝ ↦ Real.exp (τ * h)) τ 0).deriv

private theorem isDenominatorFun_expDenom {n : ℕ}
    (τ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsDenominatorFun (fun h t y ↦ expDenom (τ t y) h) := by
  rw [isDenominatorFun_iff]
  refine ⟨fun h hh t _ y _ ↦ expDenom_pos (τ t y) hh, fun t _ y _ ↦ ?_⟩
  have hcd : ContDiffAt ℝ 2 (expDenom (τ t y)) 0 :=
    ((contDiff_expDenom (τ t y)).contDiffAt).of_le (by norm_num)
  obtain ⟨h0, h1, -⟩ := expDenom_jet (τ t y)
  exact (sub_id_isBigO_sq_nhdsWithin_iff hcd).mpr ⟨h0, h1⟩

/-- Linear one-dimensional vector field `(t, y) ↦ μ • y` on `EuclideanSpace ℝ (Fin 1)`. -/
private def linearScalarRHS (μ : ℝ) : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ y ↦ μ • y

/-- Exact exponential trajectory `s ↦ exp (μ * s)` for `linearScalarRHS μ` starting at `1`. -/
private noncomputable def expScalarSol (μ : ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ Real.exp (μ * s))

private theorem expScalarSol_zero_mem (μ : ℝ) :
    expScalarSol μ 0 ∈ interior (ODE.nonnegOrthant (Fin 1)) :=
  mem_interior_nonnegOrthant_iff.mpr fun _ ↦ by simp [expScalarSol]

private theorem contDiffAt_expScalarSol_coord (μ : ℝ) (i : Fin 1) :
    ContDiffAt ℝ 3 (fun s ↦ expScalarSol μ s i) 0 := by
  change ContDiffAt ℝ 3 (fun s : ℝ ↦ Real.exp (μ * s)) 0
  exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt

private theorem expScalarSol_coord_jet (μ : ℝ) :
    expScalarSol μ 0 0 = 1 ∧
      deriv (fun s ↦ expScalarSol μ s 0) 0 = μ ∧
      iteratedDeriv 2 (fun s ↦ expScalarSol μ s 0) 0 = μ ^ 2 := by
  have hd_all : ∀ s : ℝ, HasDerivAt (fun r ↦ Real.exp (μ * r)) (Real.exp (μ * s) * μ) s :=
    fun s ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ μ * r) μ s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul μ
      exact hlin.exp
  have hd_eq : deriv (fun r ↦ Real.exp (μ * r)) = fun s ↦ Real.exp (μ * s) * μ :=
    funext fun s ↦ (hd_all s).deriv
  refine ⟨by simp [expScalarSol], by simpa [expScalarSol] using (hd_all 0).deriv, ?_⟩
  change iteratedDeriv 2 (fun r ↦ Real.exp (μ * r)) 0 = μ ^ 2
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd_eq]
  simpa [sq] using ((hd_all 0).mul_const μ).deriv

private theorem hasDerivAt_expScalarSol (μ s : ℝ) :
    HasDerivAt (expScalarSol μ) (linearScalarRHS μ s (expScalarSol μ s)) s := by
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (μ * r)) (μ * Real.exp (μ * s)) s := by
    simpa only [mul_comm (Real.exp (μ * s)) μ, mul_one] using
      ((hasDerivAt_id' s).const_mul μ).exp
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_pi.mpr fun _ ↦ hexp)

private theorem differentiableAt_linearScalarRHS (μ : ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ linearScalarRHS μ p.1 p.2 i) (t, y) :=
  (differentiableAt_const μ).mul
    (((EuclideanSpace.proj i).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1)))).differentiableAt)

private theorem trajectoryJet_linearScalarRHS (μ : ℝ) (i : Fin 1) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) :
    trajectoryJet (linearScalarRHS μ) i t y = μ ^ 2 * y i := by
  rw [trajectoryJet_apply]
  have ht_zero : deriv (fun s ↦ linearScalarRHS μ s y i) t = 0 := by
    change deriv (fun _ : ℝ ↦ μ * y i) t = 0
    exact deriv_const t (μ * y i)
  have hi0 : i = 0 := Subsingleton.elim i 0
  subst hi0
  have hcp : coordPartial (fun z : EuclideanSpace ℝ (Fin 1) ↦ linearScalarRHS μ t z 0) 0 y = μ := by
    apply HasDerivAt.coordPartial_eq
    change HasDerivAt (fun s : ℝ ↦ μ * (y + s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) μ 0
    have hcoord : (fun s : ℝ ↦ μ * (y + s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) =
        fun s : ℝ ↦ μ * (y 0 + s) := by
      ext s; simp
    rw [hcoord]
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_add (y 0)).const_mul μ
  rw [ht_zero, zero_add, Fin.sum_univ_one, hcp]
  change μ * (μ * y 0) = μ ^ 2 * y 0
  ring

private theorem not_rational_exp_neg_one_isBigO {f : ℝ → ℝ} {τ : ℝ} (hτ : τ ≠ 1)
    (hf : f =ᶠ[𝓝[>] 0] fun h ↦ 1 + expDenom τ h * (-1) / (1 + 1 * expDenom τ h)) :
    ¬ ((fun h ↦ f h - expScalarSol (-1) h 0) =O[𝓝[>] 0] (fun h ↦ h ^ 3)) := by
  intro hO
  obtain ⟨hθ0, hθ1, hθ2⟩ := expDenom_jet τ
  obtain ⟨hψ_cd, -, -, hψ2⟩ := rationalStep_jet 1 (-1) 1 (contDiff_expDenom τ).contDiffAt hθ0 hθ1
  have hO' :
      (fun h ↦ (1 + expDenom τ h * (-1) / (1 + 1 * expDenom τ h)) - expScalarSol (-1) h 0)
        =O[𝓝[>] 0] (fun h ↦ h ^ 3) :=
    hO.congr' (hf.sub EventuallyEq.rfl) EventuallyEq.rfl
  have hy_cd : ContDiffAt ℝ 3 (fun h ↦ expScalarSol (-1) h 0) 0 :=
    contDiffAt_expScalarSol_coord (-1) 0
  have hd2_zero := (eq_zero_of_contDiffAt_three_isBigO_pow_three (hψ_cd.sub hy_cd) hO').2.2
  obtain ⟨-, -, hy2⟩ := expScalarSol_coord_jet (-1)
  have hd2_sub := iteratedDeriv_two_sub hψ_cd hy_cd
  rw [hψ2, hθ2, hy2] at hd2_sub
  exact hτ (by linarith)

end PrivateHelpers

/-! ## 1. Alalhareth Production–Destruction NSFD Scheme -/

section ProdDestNSFD

/-- Implicit one-step relation
`(y^{k+1}_i - y^k_i) / ϕ_i(h, t^k, y^k) = f_i(t^k, y^k) - y^{k+1}_i g_i(t^k, y^k)`
of the Alalhareth production–destruction NSFD scheme. -/
def IsProdDestNSFDStep {n : ℕ} (S : ProductionDestructionSystem n)
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y yNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i, (yNext i - y i) / ϕ i h t y = S.f i t y - yNext i * S.g i t y

/-- Defining equality for `Papers.arxiv_2510_03420.IsProdDestNSFDStep`. -/
theorem isProdDestNSFDStep_def {n : ℕ} (S : ProductionDestructionSystem n)
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y yNext : EuclideanSpace ℝ (Fin n)) :
    IsProdDestNSFDStep S ϕ h t y yNext =
      (∀ i, (yNext i - y i) / ϕ i h t y = S.f i t y - yNext i * S.g i t y) := rfl

@[simp, grind =]
theorem isProdDestNSFDStep_iff {n : ℕ} {S : ProductionDestructionSystem n}
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {h t : ℝ} {y yNext : EuclideanSpace ℝ (Fin n)} :
    IsProdDestNSFDStep S ϕ h t y yNext ↔
      ∀ i, (yNext i - y i) / ϕ i h t y = S.f i t y - yNext i * S.g i t y := Iff.rfl

/-- Explicit update `y^{k+1}_i = (y^k_i + ϕ_i f_i(t^k, y^k)) / (1 + ϕ_i g_i(t^k, y^k))` of the
Alalhareth production–destruction NSFD scheme. -/
noncomputable def prodDestNSFDStep {n : ℕ} (S : ProductionDestructionSystem n)
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (y i + ϕ i h t y * S.f i t y) / (1 + ϕ i h t y * S.g i t y))

/-- Defining equality for `Papers.arxiv_2510_03420.prodDestNSFDStep`. -/
theorem prodDestNSFDStep_def {n : ℕ} (S : ProductionDestructionSystem n)
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    prodDestNSFDStep S ϕ h t y =
      WithLp.toLp 2 (fun i ↦ (y i + ϕ i h t y * S.f i t y) / (1 + ϕ i h t y * S.g i t y)) := rfl

@[simp, grind =]
theorem prodDestNSFDStep_apply {n : ℕ} (S : ProductionDestructionSystem n)
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    prodDestNSFDStep S ϕ h t y i =
      (y i + ϕ i h t y * S.f i t y) / (1 + ϕ i h t y * S.g i t y) := rfl

/-- For `h > 0`, `t ≥ 0`, and `y ∈ interior (ODE.nonnegOrthant (Fin n))`, the implicit production–
destruction NSFD relation `IsProdDestNSFDStep` is uniquely solved by `prodDestNSFDStep`. -/
theorem isProdDestNSFDStep_iff_eq {n : ℕ} {S : ProductionDestructionSystem n}
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : ∀ i, IsDenominatorFun (ϕ i))
    {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    {y yNext : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    IsProdDestNSFDStep S ϕ h t y yNext ↔ yNext = prodDestNSFDStep S ϕ h t y := by
  rw [isProdDestNSFDStep_iff, PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  have hϕi : 0 < ϕ i h t y := (hϕ i).pos hh ht hy
  have hgi : 0 ≤ S.g i t y := S.g_nonneg i t ht y hy
  have hden : 0 < 1 + ϕ i h t y * S.g i t y := by positivity
  rw [prodDestNSFDStep_apply, div_eq_iff hϕi.ne', eq_div_iff hden.ne']
  exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩

/-- Single-step forward invariance of `interior (ODE.nonnegOrthant (Fin n))` under
`prodDestNSFDStep` for every step size `h > 0` and time `t ≥ 0`. -/
theorem prodDestNSFDStep_mem_interior_nonnegOrthant {n : ℕ} {S : ProductionDestructionSystem n}
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : ∀ i, IsDenominatorFun (ϕ i))
    {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    prodDestNSFDStep S ϕ h t y ∈ interior (ODE.nonnegOrthant (Fin n)) := by
  rw [mem_interior_nonnegOrthant_iff]
  intro i
  rw [prodDestNSFDStep_apply]
  have hyi : 0 < y i := mem_interior_nonnegOrthant_iff.mp hy i
  have hϕi : 0 < ϕ i h t y := (hϕ i).pos hh ht hy
  have hfi : 0 ≤ S.f i t y := S.f_nonneg i t ht y hy
  have hgi : 0 ≤ S.g i t y := S.g_nonneg i t ht y hy
  exact div_pos (by positivity) (by positivity)

/-- Unconditional positivity preservation of the Alalhareth production–destruction NSFD scheme
`prodDestNSFDStep` on `interior (ODE.nonnegOrthant (Fin n))`. -/
theorem isPositivityPreserving_prodDestNSFDStep {n : ℕ} (S : ProductionDestructionSystem n)
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : ∀ i, IsDenominatorFun (ϕ i)) :
    IsPositivityPreserving (prodDestNSFDStep S ϕ) :=
  isPositivityPreserving_of_step_mem fun _ hh _ ht _ hy ↦
    prodDestNSFDStep_mem_interior_nonnegOrthant hϕ hh ht hy

/-- **Second-order local truncation error of the production–destruction NSFD scheme**: if `ϕ i` is a
`C^3` denominator function with second step-size derivative
`2 * S.g i t (y t) + trajectoryJet S.rhs i t (y t) / S.rhs t (y t) i` at `h = 0` at a state where
`S.rhs t (y t) i ≠ 0`, then the one-step error in coordinate `i` is `O(h^3)` as `h → 0⁺`. -/
theorem prodDestNSFDStep_local_error_isBigO {n : ℕ} {S : ProductionDestructionSystem n}
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} {i : Fin n}
    (hϕ : IsDenominatorFun (ϕ i))
    (ht : 0 ≤ t)
    (hy_pos : y t ∈ interior (ODE.nonnegOrthant (Fin n)))
    (hϕ_cd : ContDiffAt ℝ 3 (fun h ↦ ϕ i h t (y t)) 0)
    (hy_cd : ContDiffAt ℝ 3 (fun s ↦ y s i) t)
    (hy_sol : ∀ᶠ s in 𝓝 t, HasDerivAt y (S.rhs s (y s)) s)
    (hF_diff : DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.rhs p.1 p.2 i) (t, y t))
    (hF_ne : S.rhs t (y t) i ≠ 0)
    (hϕ_d2 : iteratedDeriv 2 (fun h ↦ ϕ i h t (y t)) 0 =
      2 * S.g i t (y t) + trajectoryJet S.rhs i t (y t) / S.rhs t (y t) i) :
    (fun h ↦ prodDestNSFDStep S ϕ h t (y t) i - y (t + h) i)
      =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  have hϕ0 : ϕ i 0 t (y t) = 0 := hϕ.apply_zero ht hy_pos (hϕ_cd.of_le (by norm_num))
  have hden_ne : ∀ᶠ h in 𝓝[>] 0, 1 + S.g i t (y t) * ϕ i h t (y t) ≠ 0 :=
    ((contDiffAt_const.add (contDiffAt_const.mul hϕ_cd)).continuousAt.eventually_ne
      (by simp [hϕ0])).filter_mono nhdsWithin_le_nhds
  refine rational_step_local_error hϕ ht hy_pos hϕ_cd hy_cd hy_sol hF_diff hF_ne ?_ hϕ_d2
  filter_upwards [hden_ne] with h hne
  rw [prodDestNSFDStep_apply, S.rhs_apply]
  have hne' : 1 + ϕ i h t (y t) * S.g i t (y t) ≠ 0 := by rwa [mul_comm (ϕ i h t (y t))]
  field_simp
  ring

/-- **Counterexample to the `+`-sign typo in the production–destruction second-order condition**:
on the one-dimensional system with `f = 0` and `g = 1`, defining `F_plus = f + y * g = y` and
`ϕ(h) = (exp (3 * h) - 1) / 3` satisfies `IsDenominatorFun` and the second-derivative equation with
`F_plus` everywhere on `[0, ∞) × interior (ODE.nonnegOrthant (Fin 1))`, yet `prodDestNSFDStep` fails
to achieve `O(h^3)` local truncation error both against the exact trajectory `exp s` of `F_plus` and
against the exact trajectory `exp (-s)` of `S.rhs = f - y * g`. -/
theorem not_prodDestNSFDStep_local_error_of_printed_plus_rhs :
    ∃ (S : ProductionDestructionSystem 1)
      (ϕ : Fin 1 → ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (y_plus y_minus : ℝ → EuclideanSpace ℝ (Fin 1)),
      let F_plus : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
        fun t y ↦ WithLp.toLp 2 (fun i ↦ S.f i t y + y i * S.g i t y)
      IsBoundaryInward S.rhs ∧
      IsBoundaryInward F_plus ∧
      (∀ i, IsDenominatorFun (ϕ i)) ∧
      y_plus 0 ∈ interior (ODE.nonnegOrthant (Fin 1)) ∧
      y_minus 0 ∈ interior (ODE.nonnegOrthant (Fin 1)) ∧
      (∀ i, ContDiffAt ℝ 3 (fun h ↦ ϕ i h 0 (y_plus 0)) 0) ∧
      (∀ i, ContDiffAt ℝ 3 (fun h ↦ ϕ i h 0 (y_minus 0)) 0) ∧
      (∀ i, ContDiffAt ℝ 3 (fun s ↦ y_plus s i) 0) ∧
      (∀ i, ContDiffAt ℝ 3 (fun s ↦ y_minus s i) 0) ∧
      (∀ s, HasDerivAt y_plus (F_plus s (y_plus s)) s) ∧
      (∀ s, HasDerivAt y_minus (S.rhs s (y_minus s)) s) ∧
      (∀ i, DifferentiableAt ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ F_plus p.1 p.2 i) (0, y_plus 0)) ∧
      (∀ i, DifferentiableAt ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ S.rhs p.1 p.2 i) (0, y_minus 0)) ∧
      (∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin 1)),
        F_plus t y i ≠ 0 ∧ S.rhs t y i ≠ 0 ∧
        iteratedDeriv 2 (fun h ↦ ϕ i h t y) 0 =
          2 * S.g i t y + trajectoryJet F_plus i t y / F_plus t y i) ∧
      ¬ ((fun h ↦ prodDestNSFDStep S ϕ h 0 (y_plus 0) 0 - y_plus h 0)
          =O[𝓝[>] 0] (fun h ↦ h ^ 3)) ∧
      ¬ ((fun h ↦ prodDestNSFDStep S ϕ h 0 (y_minus 0) 0 - y_minus h 0)
          =O[𝓝[>] 0] (fun h ↦ h ^ 3)) := by
  let S : ProductionDestructionSystem 1 :=
    { f := fun _ _ _ ↦ 0
      g := fun _ _ _ ↦ 1
      f_nonneg := fun _ _ _ _ _ ↦ le_rfl
      g_nonneg := fun _ _ _ _ _ ↦ zero_le_one }
  let ϕ : Fin 1 → ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ h _ _ ↦ expDenom 3 h
  let y_plus := expScalarSol 1
  let y_minus := expScalarSol (-1)
  have hS_rhs : S.rhs = linearScalarRHS (-1) := by
    ext t y i
    simp [S, ProductionDestructionSystem.rhs_apply, linearScalarRHS]
  have hF_plus : (fun t y ↦ WithLp.toLp 2 (fun i ↦ S.f i t y + y i * S.g i t y)) =
      linearScalarRHS 1 := by
    ext t y i
    simp [S, linearScalarRHS]
  obtain ⟨hθ0, hθ1, hθ2⟩ := expDenom_jet 3
  have hθ_cd : ContDiffAt ℝ 3 (expDenom 3) 0 := (contDiff_expDenom 3).contDiffAt
  refine ⟨S, ϕ, y_plus, y_minus, ?_, ?_, fun _ ↦ isDenominatorFun_expDenom (fun _ _ ↦ 3),
    expScalarSol_zero_mem 1, expScalarSol_zero_mem (-1), fun _ ↦ hθ_cd, fun _ ↦ hθ_cd,
    fun i ↦ contDiffAt_expScalarSol_coord 1 i, fun i ↦ contDiffAt_expScalarSol_coord (-1) i,
    fun s ↦ hF_plus.symm ▸ hasDerivAt_expScalarSol 1 s,
    fun s ↦ hS_rhs.symm ▸ hasDerivAt_expScalarSol (-1) s,
    fun i ↦ hF_plus.symm ▸ differentiableAt_linearScalarRHS 1 0 (y_plus 0) i,
    fun i ↦ hS_rhs.symm ▸ differentiableAt_linearScalarRHS (-1) 0 (y_minus 0) i,
    ?_, ?_, ?_⟩
  · rw [isBoundaryInward_iff]
    intro t _ y _ i hyi
    simp [S, ProductionDestructionSystem.rhs_apply, hyi]
  · rw [isBoundaryInward_iff]
    intro t _ y _ i hyi
    simp [S, hyi]
  · intro i t _ y hy
    have hyi : 0 < y i := mem_interior_nonnegOrthant_iff.mp hy i
    refine ⟨?_, ?_, ?_⟩
    · simp only [S, zero_add, mul_one]; exact hyi.ne'
    · rw [S.rhs_apply]; simp only [S, zero_sub, mul_one, neg_ne_zero]; exact hyi.ne'
    · rw [hF_plus, trajectoryJet_linearScalarRHS]
      change iteratedDeriv 2 (expDenom 3) 0 = 2 * 1 + 1 ^ 2 * y i / (1 * y i)
      rw [hθ2, one_pow, one_mul, div_self hyi.ne']
      norm_num
  · intro hO
    obtain ⟨hψ_cd, -, hψ1, -⟩ := rationalStep_jet 1 (-1) 1 hθ_cd hθ0 hθ1
    have hstep_ev : (fun h ↦ prodDestNSFDStep S ϕ h 0 (y_plus 0) 0) =ᶠ[𝓝[>] 0]
        fun h ↦ 1 + expDenom 3 h * (-1) / (1 + 1 * expDenom 3 h) := by
      refine EventuallyEq.trans (Eventually.of_forall fun h ↦ ?_)
        (inv_one_add_eventuallyEq hθ_cd.continuousAt hθ0)
      dsimp only
      rw [prodDestNSFDStep_apply]
      simp [S, ϕ, y_plus, expScalarSol]
    have hO' :
        (fun h ↦ (1 + expDenom 3 h * (-1) / (1 + 1 * expDenom 3 h)) - y_plus h 0)
          =O[𝓝[>] 0] (fun h ↦ h ^ 3) :=
      hO.congr' (hstep_ev.sub EventuallyEq.rfl) EventuallyEq.rfl
    have hd0 := (eq_zero_of_contDiffAt_three_isBigO_pow_three
      (hψ_cd.sub (contDiffAt_expScalarSol_coord 1 0)) hO').2.1
    obtain ⟨-, hy1, -⟩ := expScalarSol_coord_jet 1
    have hd_sub := ((hψ_cd.differentiableAt (by norm_num)).hasDerivAt.sub
      ((contDiffAt_expScalarSol_coord 1 0).differentiableAt (by norm_num)).hasDerivAt).deriv
    change deriv (fun h ↦ (1 + expDenom 3 h * (-1) / (1 + 1 * expDenom 3 h)) -
      y_plus h 0) 0 = _ at hd_sub
    rw [hψ1, hy1] at hd_sub
    linarith
  · refine not_rational_exp_neg_one_isBigO (τ := 3) (by norm_num) ?_
    refine EventuallyEq.trans (Eventually.of_forall fun h ↦ ?_)
      (inv_one_add_eventuallyEq hθ_cd.continuousAt hθ0)
    dsimp only
    rw [prodDestNSFDStep_apply]
    simp [S, ϕ, y_minus, expScalarSol]

end ProdDestNSFD

/-! ## 2. Alalhareth Weight-Switching NSFD Scheme -/

section SwitchingNSFD

/-- State-dependent nonlocal weight `w_i^k` of the weight-switching NSFD scheme: `1` when
`0 ≤ F t y i` and `yNext i / y i` when `F t y i < 0`. -/
noncomputable def switchingNSFDWeight {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (t : ℝ) (y yNext : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 0 ≤ F t y i then 1 else yNext i / y i

/-- Defining equality for `Papers.arxiv_2510_03420.switchingNSFDWeight`. -/
theorem switchingNSFDWeight_def {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (t : ℝ) (y yNext : EuclideanSpace ℝ (Fin n)) :
    switchingNSFDWeight F i t y yNext = if 0 ≤ F t y i then 1 else yNext i / y i := rfl

@[simp, grind =]
theorem switchingNSFDWeight_of_nonneg {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {i : Fin n} {t : ℝ} {y yNext : EuclideanSpace ℝ (Fin n)} (hF : 0 ≤ F t y i) :
    switchingNSFDWeight F i t y yNext = 1 := by
  simp [switchingNSFDWeight_def, hF]

@[simp, grind =]
theorem switchingNSFDWeight_of_neg {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {i : Fin n} {t : ℝ} {y yNext : EuclideanSpace ℝ (Fin n)} (hF : F t y i < 0) :
    switchingNSFDWeight F i t y yNext = yNext i / y i := by
  simp [switchingNSFDWeight_def, not_le.mpr hF]

/-- Implicit one-step relation `(y^{k+1}_i - y^k_i) / ϕ_i(h, t^k, y^k) = w_i^k F_i(t^k, y^k)` of
the weight-switching NSFD scheme. -/
def IsSwitchingNSFDStep {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y yNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i, (yNext i - y i) / ϕ i h t y = switchingNSFDWeight F i t y yNext * F t y i

/-- Defining equality for `Papers.arxiv_2510_03420.IsSwitchingNSFDStep`. -/
theorem isSwitchingNSFDStep_def {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y yNext : EuclideanSpace ℝ (Fin n)) :
    IsSwitchingNSFDStep F ϕ h t y yNext =
      (∀ i, (yNext i - y i) / ϕ i h t y = switchingNSFDWeight F i t y yNext * F t y i) := rfl

@[simp, grind =]
theorem isSwitchingNSFDStep_iff {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {h t : ℝ} {y yNext : EuclideanSpace ℝ (Fin n)} :
    IsSwitchingNSFDStep F ϕ h t y yNext ↔
      ∀ i, (yNext i - y i) / ϕ i h t y = switchingNSFDWeight F i t y yNext * F t y i := Iff.rfl

/-- Explicit piecewise update of the weight-switching NSFD scheme:
`y_i + ϕ_i F_i` if `0 ≤ F_i(t, y)` and `y_i / (1 - ϕ_i F_i / y_i)` if `F_i(t, y) < 0`. -/
noncomputable def switchingNSFDStep {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦
    if 0 ≤ F t y i then y i + ϕ i h t y * F t y i
    else y i / (1 - ϕ i h t y * F t y i / y i))

/-- Defining equality for `Papers.arxiv_2510_03420.switchingNSFDStep`. -/
theorem switchingNSFDStep_def {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    switchingNSFDStep F ϕ h t y =
      WithLp.toLp 2 (fun i ↦
        if 0 ≤ F t y i then y i + ϕ i h t y * F t y i
        else y i / (1 - ϕ i h t y * F t y i / y i)) := rfl

@[simp, grind =]
theorem switchingNSFDStep_apply {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    switchingNSFDStep F ϕ h t y i =
      if 0 ≤ F t y i then y i + ϕ i h t y * F t y i
      else y i / (1 - ϕ i h t y * F t y i / y i) := rfl

/-- For `h > 0`, `t ≥ 0`, and `y ∈ interior (ODE.nonnegOrthant (Fin n))`, the implicit
weight-switching NSFD relation `IsSwitchingNSFDStep` is uniquely solved by `switchingNSFDStep`. -/
theorem isSwitchingNSFDStep_iff_eq {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : ∀ i, IsDenominatorFun (ϕ i))
    {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    {y yNext : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    IsSwitchingNSFDStep F ϕ h t y yNext ↔ yNext = switchingNSFDStep F ϕ h t y := by
  rw [isSwitchingNSFDStep_iff, PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  have hyi : 0 < y i := mem_interior_nonnegOrthant_iff.mp hy i
  have hϕi : 0 < ϕ i h t y := (hϕ i).pos hh ht hy
  rw [switchingNSFDStep_apply]
  by_cases hFi : 0 ≤ F t y i
  · simp only [hFi, ↓reduceIte, switchingNSFDWeight_of_nonneg hFi, one_mul, div_eq_iff hϕi.ne']
    exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩
  · have hden : 0 < 1 - ϕ i h t y * F t y i / y i :=
      sub_pos.mpr ((div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hϕi (not_le.mp hFi)) hyi).trans
        zero_lt_one)
    simp only [hFi, ↓reduceIte, switchingNSFDWeight_of_neg (not_le.mp hFi), div_eq_iff hϕi.ne',
      eq_div_iff hden.ne']
    constructor <;> intro h1
    · calc yNext i * (1 - ϕ i h t y * F t y i / y i)
        _ = yNext i - yNext i / y i * F t y i * ϕ i h t y := by ring
        _ = y i := by linarith
    · have : yNext i - yNext i / y i * F t y i * ϕ i h t y =
          yNext i * (1 - ϕ i h t y * F t y i / y i) := by ring
      linarith

/-- Single-step forward invariance of `interior (ODE.nonnegOrthant (Fin n))` under
`switchingNSFDStep` for every vector field `F`, step size `h > 0`, and time `t ≥ 0`. -/
theorem switchingNSFDStep_mem_interior_nonnegOrthant {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : ∀ i, IsDenominatorFun (ϕ i))
    {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    switchingNSFDStep F ϕ h t y ∈ interior (ODE.nonnegOrthant (Fin n)) := by
  rw [mem_interior_nonnegOrthant_iff]
  intro i
  have hyi : 0 < y i := mem_interior_nonnegOrthant_iff.mp hy i
  have hϕi : 0 < ϕ i h t y := (hϕ i).pos hh ht hy
  rw [switchingNSFDStep_apply]
  split_ifs with hFi
  · exact add_pos_of_pos_of_nonneg hyi (mul_nonneg hϕi.le hFi)
  · have hFi_neg : F t y i < 0 := not_le.mp hFi
    have hquot_neg : ϕ i h t y * F t y i / y i < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hϕi hFi_neg) hyi
    exact div_pos hyi (by linarith)

/-- Unconditional positivity preservation of the weight-switching NSFD scheme `switchingNSFDStep`
on `interior (ODE.nonnegOrthant (Fin n))`. -/
theorem isPositivityPreserving_switchingNSFDStep {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : ∀ i, IsDenominatorFun (ϕ i)) :
    IsPositivityPreserving (switchingNSFDStep F ϕ) :=
  isPositivityPreserving_of_step_mem fun _ hh _ ht _ hy ↦
    switchingNSFDStep_mem_interior_nonnegOrthant hϕ hh ht hy

/-- **Second-order local truncation error of the weight-switching NSFD scheme**: if `ϕ i` is a
`C^3` denominator function satisfying
`iteratedDeriv 2 (fun h ↦ ϕ i h t (y t)) 0 = trajectoryJet F i t (y t) / F t (y t) i` when
`0 ≤ F t (y t) i` and `-2 * F t (y t) i / y t i + trajectoryJet F i t (y t) / F t (y t) i` when
`F t (y t) i < 0` at a point where `F t (y t) i ≠ 0`, then the one-step error in coordinate `i` is
`O(h^3)` as `h → 0⁺`. -/
theorem switchingNSFDStep_local_error_isBigO {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} {i : Fin n}
    (hϕ : IsDenominatorFun (ϕ i))
    (ht : 0 ≤ t)
    (hy_pos : y t ∈ interior (ODE.nonnegOrthant (Fin n)))
    (hϕ_cd : ContDiffAt ℝ 3 (fun h ↦ ϕ i h t (y t)) 0)
    (hy_cd : ContDiffAt ℝ 3 (fun s ↦ y s i) t)
    (hy_sol : ∀ᶠ s in 𝓝 t, HasDerivAt y (F s (y s)) s)
    (hF_diff : DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ F p.1 p.2 i) (t, y t))
    (hF_ne : F t (y t) i ≠ 0)
    (hϕ_d2 : iteratedDeriv 2 (fun h ↦ ϕ i h t (y t)) 0 =
      if 0 ≤ F t (y t) i then trajectoryJet F i t (y t) / F t (y t) i
      else -2 * F t (y t) i / y t i + trajectoryJet F i t (y t) / F t (y t) i) :
    (fun h ↦ switchingNSFDStep F ϕ h t (y t) i - y (t + h) i)
      =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  by_cases hFi : 0 ≤ F t (y t) i
  · refine rational_step_local_error (c := 0) hϕ ht hy_pos hϕ_cd hy_cd hy_sol hF_diff hF_ne
      (Eventually.of_forall fun h ↦ by simp [switchingNSFDStep_apply, hFi])
      (by simpa [hFi] using hϕ_d2)
  · have hyi : 0 < y t i := mem_interior_nonnegOrthant_iff.mp hy_pos i
    have hϕ0 : ϕ i 0 t (y t) = 0 := hϕ.apply_zero ht hy_pos (hϕ_cd.of_le (by norm_num))
    let c : ℝ := -F t (y t) i / y t i
    have hden_ne : ∀ᶠ h in 𝓝[>] 0, 1 + c * ϕ i h t (y t) ≠ 0 :=
      ((contDiffAt_const.add (contDiffAt_const.mul hϕ_cd)).continuousAt.eventually_ne
        (by simp [hϕ0])).filter_mono nhdsWithin_le_nhds
    refine rational_step_local_error (c := c) hϕ ht hy_pos hϕ_cd hy_cd hy_sol hF_diff hF_ne ?_ ?_
    · filter_upwards [hden_ne] with h hne
      simp only [switchingNSFDStep_apply, hFi, ↓reduceIte]
      have hden_eq : 1 - ϕ i h t (y t) * F t (y t) i / y t i = 1 + c * ϕ i h t (y t) := by
        dsimp [c]; ring
      rw [hden_eq, div_eq_iff hne, add_mul, div_mul_cancel₀ _ hne, ← hden_eq, mul_sub, mul_one,
        mul_div_cancel₀ _ hyi.ne', sub_add_cancel]
    · simp only [hϕ_d2, hFi, ↓reduceIte, c]; ring

/-- **Counterexample to the printed negative branch of the weight-switching second-order
condition**: on the one-dimensional decay ODE `y' = -y` (with `IsBoundaryInward F` and `F t z 0 < 0`
on `interior (ODE.nonnegOrthant (Fin 1))`), choosing `ϕ` via `c(z) = -2 / z_0 + 1 / z_0^2` satisfies
`IsDenominatorFun ϕ` and the printed negative-branch second-derivative formula everywhere on
`[0, ∞) × interior (ODE.nonnegOrthant (Fin 1))`, yet `switchingNSFDStep` fails to achieve `O(h^3)`
local error along the exact solution `exp (-s)` from `y(0) = 1`. -/
theorem not_switchingNSFDStep_local_error_of_printed_neg_branch :
    ∃ (F : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (ϕ : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (y : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsBoundaryInward F ∧
      IsDenominatorFun ϕ ∧
      (∀ t ≥ 0, ∀ z ∈ interior (ODE.nonnegOrthant (Fin 1)), F t z 0 < 0) ∧
      y 0 ∈ interior (ODE.nonnegOrthant (Fin 1)) ∧
      ContDiffAt ℝ 3 (fun h ↦ ϕ h 0 (y 0)) 0 ∧
      ContDiffAt ℝ 3 (fun s ↦ y s 0) 0 ∧
      (∀ s, HasDerivAt y (F s (y s)) s) ∧
      DifferentiableAt ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ F p.1 p.2 0) (0, y 0) ∧
      (∀ t ≥ 0, ∀ z ∈ interior (ODE.nonnegOrthant (Fin 1)),
        iteratedDeriv 2 (fun h ↦ ϕ h t z) 0 =
          2 * F t z 0 / (z 0) ^ 2 -
            1 / (F t z 0 * (z 0) ^ 2) * ∑ _ : Fin 1, trajectoryJet F 0 t z) ∧
      ¬ ((fun h ↦ switchingNSFDStep F (fun _ ↦ ϕ) h 0 (y 0) 0 - y h 0)
          =O[𝓝[>] 0] (fun h ↦ h ^ 3)) := by
  let F := linearScalarRHS (-1)
  let c : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ -2 / z 0 + 1 / (z 0) ^ 2
  let ϕ : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun h _ z ↦ expDenom (c z) h
  let y := expScalarSol (-1)
  have hc_y0 : c (y 0) = -1 := by
    simp [c, y, expScalarSol]
    norm_num
  have hϕ_y0 : (fun h ↦ ϕ h 0 (y 0)) = expDenom (-1) := by
    ext h; simp [ϕ, hc_y0]
  obtain ⟨hθ0, -, -⟩ := expDenom_jet (-1)
  have hθ_cd : ContDiffAt ℝ 3 (expDenom (-1)) 0 := (contDiff_expDenom (-1)).contDiffAt
  refine ⟨F, ϕ, y, ?_, isDenominatorFun_expDenom (fun _ z ↦ c z), ?_,
    expScalarSol_zero_mem (-1), hϕ_y0.symm ▸ hθ_cd, contDiffAt_expScalarSol_coord (-1) 0,
    hasDerivAt_expScalarSol (-1), differentiableAt_linearScalarRHS (-1) 0 (y 0) 0, ?_, ?_⟩
  · rw [isBoundaryInward_iff]
    intro t _ z _ i hzi
    simp [F, linearScalarRHS, hzi]
  · intro t _ z hz
    have hz0 : 0 < z 0 := mem_interior_nonnegOrthant_iff.mp hz 0
    change -1 * z 0 < 0
    linarith
  · intro t _ z hz
    have hz0 : 0 < z 0 := mem_interior_nonnegOrthant_iff.mp hz 0
    have hz_ne : z 0 ≠ 0 := hz0.ne'
    obtain ⟨-, -, hd2⟩ := expDenom_jet (c z)
    change iteratedDeriv 2 (expDenom (c z)) 0 =
      2 * (-1 * z 0) / (z 0) ^ 2 -
        1 / ((-1 * z 0) * (z 0) ^ 2) * ∑ _ : Fin 1, trajectoryJet (linearScalarRHS (-1)) 0 t z
    rw [hd2, Fin.sum_univ_one, trajectoryJet_linearScalarRHS]
    dsimp [c]
    field_simp [hz_ne]
    ring
  · refine not_rational_exp_neg_one_isBigO (τ := -1) (by norm_num) ?_
    have hFy0 : ¬ (0 ≤ F 0 (y 0) 0) := by
      simp [F, linearScalarRHS, y, expScalarSol]
    refine EventuallyEq.trans (Eventually.of_forall fun h ↦ ?_)
      (inv_one_add_eventuallyEq hθ_cd.continuousAt hθ0)
    dsimp only
    simp only [switchingNSFDStep_apply, hFy0, ↓reduceIte]
    have hy0_eq : y 0 0 = 1 := by simp [y, expScalarSol]
    have hFy0_eq : F 0 (y 0) 0 = -1 := by simp [F, linearScalarRHS, y, expScalarSol]
    have hϕ_eq : ϕ h 0 (y 0) = expDenom (-1) h := congrFun hϕ_y0 h
    rw [hy0_eq, hFy0_eq, hϕ_eq]
    ring

end SwitchingNSFD

/-! ## 3. Conte $\alpha$-NSFD Scheme -/

section AlphaNSFD

/-- Implicit one-step relation
`(y^{k+1}_i - y^k_i) / ϕ_i(h, t^k, y^k) = F_i(t^k, y^k) - α_i (y^{k+1}_i - y^k_i) g_i(t^k, y^k)`
of the Conte $\alpha$-NSFD scheme applied to a production–destruction system `S`. -/
def IsAlphaNSFDStep {n : ℕ} (S : ProductionDestructionSystem n) (α : Fin n → ℝ)
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y yNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i, (yNext i - y i) / ϕ i h t y = S.rhs t y i - α i * (yNext i - y i) * S.g i t y

/-- Defining equality for `Papers.arxiv_2510_03420.IsAlphaNSFDStep`. -/
theorem isAlphaNSFDStep_def {n : ℕ} (S : ProductionDestructionSystem n) (α : Fin n → ℝ)
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y yNext : EuclideanSpace ℝ (Fin n)) :
    IsAlphaNSFDStep S α ϕ h t y yNext =
      (∀ i, (yNext i - y i) / ϕ i h t y = S.rhs t y i - α i * (yNext i - y i) * S.g i t y) := rfl

@[simp, grind =]
theorem isAlphaNSFDStep_iff {n : ℕ} {S : ProductionDestructionSystem n} {α : Fin n → ℝ}
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {h t : ℝ} {y yNext : EuclideanSpace ℝ (Fin n)} :
    IsAlphaNSFDStep S α ϕ h t y yNext ↔
      ∀ i, (yNext i - y i) / ϕ i h t y = S.rhs t y i - α i * (yNext i - y i) * S.g i t y := Iff.rfl

/-- Explicit update `y^{k+1}_i = y^k_i + ϕ_i F_i(t^k, y^k) / (1 + α_i ϕ_i g_i(t^k, y^k))` of the
Conte $\alpha$-NSFD scheme. -/
noncomputable def alphaNSFDStep {n : ℕ} (S : ProductionDestructionSystem n) (α : Fin n → ℝ)
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦
    y i + ϕ i h t y * S.rhs t y i / (1 + α i * ϕ i h t y * S.g i t y))

/-- Defining equality for `Papers.arxiv_2510_03420.alphaNSFDStep`. -/
theorem alphaNSFDStep_def {n : ℕ} (S : ProductionDestructionSystem n) (α : Fin n → ℝ)
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    alphaNSFDStep S α ϕ h t y =
      WithLp.toLp 2 (fun i ↦
        y i + ϕ i h t y * S.rhs t y i / (1 + α i * ϕ i h t y * S.g i t y)) := rfl

@[simp, grind =]
theorem alphaNSFDStep_apply {n : ℕ} (S : ProductionDestructionSystem n) (α : Fin n → ℝ)
    (ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h t : ℝ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    alphaNSFDStep S α ϕ h t y i =
      y i + ϕ i h t y * S.rhs t y i / (1 + α i * ϕ i h t y * S.g i t y) := rfl

/-- When `∀ i, α i = 1`, the implicit $\alpha$-NSFD relation `IsAlphaNSFDStep` is equivalent to the
implicit production–destruction NSFD relation `IsProdDestNSFDStep`. -/
theorem isAlphaNSFDStep_iff_isProdDestNSFDStep {n : ℕ} {S : ProductionDestructionSystem n}
    {α : Fin n → ℝ} (hα : ∀ i, α i = 1)
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {h t : ℝ} {y yNext : EuclideanSpace ℝ (Fin n)} :
    IsAlphaNSFDStep S α ϕ h t y yNext ↔ IsProdDestNSFDStep S ϕ h t y yNext := by
  rw [isAlphaNSFDStep_iff, isProdDestNSFDStep_iff]
  refine forall_congr' fun i ↦ ?_
  rw [hα i, S.rhs_apply]
  exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩

/-- When `∀ i, α i = 1`, the explicit $\alpha$-NSFD update `alphaNSFDStep` coincides with
`prodDestNSFDStep` for `h > 0`, `t ≥ 0`, and `y ∈ interior (ODE.nonnegOrthant (Fin n))`. -/
theorem alphaNSFDStep_eq_prodDestNSFDStep {n : ℕ} {S : ProductionDestructionSystem n}
    {α : Fin n → ℝ} (hα : ∀ i, α i = 1)
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : ∀ i, IsDenominatorFun (ϕ i))
    {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    alphaNSFDStep S α ϕ h t y = prodDestNSFDStep S ϕ h t y := by
  ext i
  have hϕi : 0 < ϕ i h t y := (hϕ i).pos hh ht hy
  have hgi : 0 ≤ S.g i t y := S.g_nonneg i t ht y hy
  have hden : 1 + ϕ i h t y * S.g i t y ≠ 0 := by positivity
  rw [alphaNSFDStep_apply, prodDestNSFDStep_apply, hα i, one_mul, S.rhs_apply]
  field_simp [hden]
  ring

/-- For `∀ i, 0 ≤ α i`, `h > 0`, `t ≥ 0`, and `y ∈ interior (ODE.nonnegOrthant (Fin n))`, the
implicit $\alpha$-NSFD relation `IsAlphaNSFDStep` is uniquely solved by `alphaNSFDStep`. -/
theorem isAlphaNSFDStep_iff_eq {n : ℕ} {S : ProductionDestructionSystem n}
    {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : ∀ i, IsDenominatorFun (ϕ i))
    {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    {y yNext : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    IsAlphaNSFDStep S α ϕ h t y yNext ↔ yNext = alphaNSFDStep S α ϕ h t y := by
  rw [isAlphaNSFDStep_iff, PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  have hden : 0 < 1 + α i * ϕ i h t y * S.g i t y :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg (hα i)
      ((hϕ i).pos hh ht hy).le) (S.g_nonneg i t ht y hy))
  rw [alphaNSFDStep_apply, div_eq_iff ((hϕ i).pos hh ht hy).ne']
  constructor <;> intro h1
  · have hdiv := (eq_div_iff hden.ne').mpr (by linarith : (yNext i - y i) *
      (1 + α i * ϕ i h t y * S.g i t y) = ϕ i h t y * S.rhs t y i)
    linarith
  · have hprod := (eq_div_iff hden.ne').mp (by linarith : yNext i - y i =
      ϕ i h t y * S.rhs t y i / (1 + α i * ϕ i h t y * S.g i t y))
    linarith

/-- Single-step forward invariance of `interior (ODE.nonnegOrthant (Fin n))` under `alphaNSFDStep`
when `0 ≤ α i` and `0 ≤ S.rhs t y i + α i * y i * S.g i t y`. -/
theorem alphaNSFDStep_mem_interior_nonnegOrthant {n : ℕ} {S : ProductionDestructionSystem n}
    {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : ∀ i, IsDenominatorFun (ϕ i))
    (hbound : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)),
      0 ≤ S.rhs t y i + α i * y i * S.g i t y)
    {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    alphaNSFDStep S α ϕ h t y ∈ interior (ODE.nonnegOrthant (Fin n)) := by
  rw [mem_interior_nonnegOrthant_iff]
  intro i
  have hyi : 0 < y i := mem_interior_nonnegOrthant_iff.mp hy i
  have hϕi : 0 < ϕ i h t y := (hϕ i).pos hh ht hy
  have hbi : 0 ≤ S.rhs t y i + α i * y i * S.g i t y := hbound i t ht y hy
  have hden : 0 < 1 + α i * ϕ i h t y * S.g i t y :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg (hα i) hϕi.le)
      (S.g_nonneg i t ht y hy))
  have hden' : 1 + ϕ i h t y * α i * S.g i t y ≠ 0 := by linarith
  rw [alphaNSFDStep_apply, show y i + ϕ i h t y * S.rhs t y i /
      (1 + α i * ϕ i h t y * S.g i t y) = (y i + ϕ i h t y * (S.rhs t y i +
        α i * y i * S.g i t y)) / (1 + α i * ϕ i h t y * S.g i t y) by
      field_simp [hden.ne', hden']; ring]
  exact div_pos (add_pos_of_pos_of_nonneg hyi (mul_nonneg hϕi.le hbi)) hden

/-- Positivity preservation of the Conte $\alpha$-NSFD scheme under `∀ i, 0 ≤ α i` and
`0 ≤ S.rhs t y i + α i * y i * S.g i t y` on `[0, ∞) × interior (ODE.nonnegOrthant (Fin n))`. -/
theorem isPositivityPreserving_alphaNSFDStep {n : ℕ} {S : ProductionDestructionSystem n}
    {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : ∀ i, IsDenominatorFun (ϕ i))
    (hbound : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)),
      0 ≤ S.rhs t y i + α i * y i * S.g i t y) :
    IsPositivityPreserving (alphaNSFDStep S α ϕ) :=
  isPositivityPreserving_of_step_mem fun _ hh _ ht _ hy ↦
    alphaNSFDStep_mem_interior_nonnegOrthant hα hϕ hbound hh ht hy

/-- Unconditional positivity preservation of `alphaNSFDStep` whenever `∀ i, 1 ≤ α i`, since
`S.rhs t y i + α i * y i * S.g i t y = S.f i t y + (α i - 1) * y i * S.g i t y ≥ 0`. -/
theorem isPositivityPreserving_alphaNSFDStep_of_one_le {n : ℕ} (S : ProductionDestructionSystem n)
    {α : Fin n → ℝ} (hα : ∀ i, 1 ≤ α i)
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : ∀ i, IsDenominatorFun (ϕ i)) :
    IsPositivityPreserving (alphaNSFDStep S α ϕ) := by
  refine isPositivityPreserving_alphaNSFDStep (fun i ↦ zero_le_one.trans (hα i)) hϕ ?_
  intro i t ht y hy
  have hyi : 0 < y i := mem_interior_nonnegOrthant_iff.mp hy i
  have hfi : 0 ≤ S.f i t y := S.f_nonneg i t ht y hy
  have hgi : 0 ≤ S.g i t y := S.g_nonneg i t ht y hy
  have hαi : 0 ≤ α i - 1 := sub_nonneg.mpr (hα i)
  rw [S.rhs_apply, show S.f i t y - y i * S.g i t y + α i * y i * S.g i t y =
    S.f i t y + (α i - 1) * y i * S.g i t y by ring]
  positivity

/-- **Counterexample to the sign-omitted positivity condition for the $\alpha$-NSFD scheme**:
for `n = 1`, `f = 0`, `g = 2` (`F = -2 y`), `α = 0`, and `ϕ(h) = h`, the unnegated bound
`F_i(t, y) / (y_i g_i(t, y)) ≤ α_i` (`-1 ≤ 0`) holds with strictly positive denominator everywhere
on `[0, ∞) × interior (ODE.nonnegOrthant (Fin 1))`, yet a single step of size `h = 1` from `y₀ = 1`
produces `-1 ∉ interior (ODE.nonnegOrthant (Fin 1))`. -/
theorem not_isPositivityPreserving_alphaNSFDStep_of_printed_bound :
    ∃ (S : ProductionDestructionSystem 1) (α : Fin 1 → ℝ)
      (ϕ : Fin 1 → ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
      IsBoundaryInward S.rhs ∧
      (∀ i, 0 ≤ α i) ∧
      (∀ i, IsDenominatorFun (ϕ i)) ∧
      (∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin 1)),
        0 < y i * S.g i t y ∧ S.rhs t y i / (y i * S.g i t y) ≤ α i) ∧
      ¬ IsPositivityPreserving (alphaNSFDStep S α ϕ) := by
  let S : ProductionDestructionSystem 1 :=
    { f := fun _ _ _ ↦ 0, g := fun _ _ _ ↦ 2
      f_nonneg := fun _ _ _ _ _ ↦ le_rfl, g_nonneg := fun _ _ _ _ _ ↦ by norm_num }
  let α : Fin 1 → ℝ := fun _ ↦ 0
  let ϕ : Fin 1 → ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ h _ _ ↦ expDenom 0 h
  refine ⟨S, α, ϕ, ?_, fun _ ↦ le_rfl, fun _ ↦ isDenominatorFun_expDenom (fun _ _ ↦ 0), ?_, ?_⟩
  · rw [isBoundaryInward_iff]; intro t _ y _ i hyi; simp [S, ProductionDestructionSystem.rhs_apply,
    hyi]
  · intro i t _ y hy
    have hyi : 0 < y i := mem_interior_nonnegOrthant_iff.mp hy i
    refine ⟨by simp [S]; linarith, ?_⟩
    rw [S.rhs_apply]; simp only [S, α, zero_sub]
    have hquot : -(y i * 2) / (y i * 2) = -1 := by field_simp [hyi.ne']
    linarith
  · rw [isPositivityPreserving_iff]; intro hpos
    let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    have hcoord := mem_interior_nonnegOrthant_iff.mp
      (hpos y₀ (mem_interior_nonnegOrthant_iff.mpr fun _ ↦ zero_lt_one) 1 zero_lt_one 1 le_rfl) 0
    rw [nsfdTrajectory_succ, nsfdTrajectory_zero, alphaNSFDStep_apply, S.rhs_apply] at hcoord
    simp only [S, α, ϕ, expDenom, ↓reduceIte, y₀] at hcoord
    norm_num at hcoord

/-- **Second-order local truncation error of the Conte $\alpha$-NSFD scheme**: if `ϕ i` is a `C^3`
denominator function with second step-size derivative
`2 * α i * S.g i t (y t) + trajectoryJet S.rhs i t (y t) / S.rhs t (y t) i` at `h = 0` at a state
with `S.rhs t (y t) i ≠ 0`, then the one-step error in coordinate `i` is `O(h^3)` as `h → 0⁺`. -/
theorem alphaNSFDStep_local_error_isBigO {n : ℕ} {S : ProductionDestructionSystem n}
    {α : Fin n → ℝ}
    {ϕ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} {i : Fin n}
    (hϕ : IsDenominatorFun (ϕ i))
    (ht : 0 ≤ t)
    (hy_pos : y t ∈ interior (ODE.nonnegOrthant (Fin n)))
    (hϕ_cd : ContDiffAt ℝ 3 (fun h ↦ ϕ i h t (y t)) 0)
    (hy_cd : ContDiffAt ℝ 3 (fun s ↦ y s i) t)
    (hy_sol : ∀ᶠ s in 𝓝 t, HasDerivAt y (S.rhs s (y s)) s)
    (hF_diff : DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.rhs p.1 p.2 i) (t, y t))
    (hF_ne : S.rhs t (y t) i ≠ 0)
    (hϕ_d2 : iteratedDeriv 2 (fun h ↦ ϕ i h t (y t)) 0 =
      2 * α i * S.g i t (y t) + trajectoryJet S.rhs i t (y t) / S.rhs t (y t) i) :
    (fun h ↦ alphaNSFDStep S α ϕ h t (y t) i - y (t + h) i)
      =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  refine rational_step_local_error (c := α i * S.g i t (y t)) hϕ ht hy_pos hϕ_cd hy_cd hy_sol
    hF_diff hF_ne ?_ (by rw [hϕ_d2]; ring)
  exact Eventually.of_forall fun h ↦ by
    dsimp only; rw [alphaNSFDStep_apply]; congr 2; ring

/-- **Counterexample to the first-derivative typo in the $\alpha$-NSFD second-order condition**:
on `n = 1` with `f = 0`, `g = 1` (`y' = -y`), `α = 1`, and `ϕ(h) = h`, both `IsDenominatorFun ϕ` and
the printed first-derivative identity `deriv (fun h ↦ ϕ i h t z) 0 = 2 * α_i * g_i + v_i / F_i` hold
identically on `[0, ∞) × interior (ODE.nonnegOrthant (Fin 1))` (with both sides equal to `1`), yet
`alphaNSFDStep` fails to achieve `O(h^3)` local truncation error along `exp (-s)`. -/
theorem not_alphaNSFDStep_local_error_of_printed_first_deriv :
    ∃ (S : ProductionDestructionSystem 1) (α : Fin 1 → ℝ)
      (ϕ : Fin 1 → ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (y : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsBoundaryInward S.rhs ∧
      (∀ i, 0 ≤ α i) ∧
      (∀ i, IsDenominatorFun (ϕ i)) ∧
      IsPositivityPreserving (alphaNSFDStep S α ϕ) ∧
      y 0 ∈ interior (ODE.nonnegOrthant (Fin 1)) ∧
      (∀ i, ContDiffAt ℝ 3 (fun h ↦ ϕ i h 0 (y 0)) 0) ∧
      (∀ i, ContDiffAt ℝ 3 (fun s ↦ y s i) 0) ∧
      (∀ s, HasDerivAt y (S.rhs s (y s)) s) ∧
      (∀ i, DifferentiableAt ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ S.rhs p.1 p.2 i) (0, y 0)) ∧
      (∀ i, ∀ t ≥ 0, ∀ z ∈ interior (ODE.nonnegOrthant (Fin 1)),
        S.rhs t z i ≠ 0 ∧
        deriv (fun h ↦ ϕ i h t z) 0 =
          2 * α i * S.g i t z + trajectoryJet S.rhs i t z / S.rhs t z i) ∧
      ¬ ((fun h ↦ alphaNSFDStep S α ϕ h 0 (y 0) 0 - y h 0)
          =O[𝓝[>] 0] (fun h ↦ h ^ 3)) := by
  let S : ProductionDestructionSystem 1 :=
    { f := fun _ _ _ ↦ 0
      g := fun _ _ _ ↦ 1
      f_nonneg := fun _ _ _ _ _ ↦ le_rfl
      g_nonneg := fun _ _ _ _ _ ↦ zero_le_one }
  let α : Fin 1 → ℝ := fun _ ↦ 1
  let ϕ : Fin 1 → ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ h _ _ ↦ expDenom 0 h
  let y := expScalarSol (-1)
  have hS_rhs : S.rhs = linearScalarRHS (-1) := by
    ext t z i
    simp [S, ProductionDestructionSystem.rhs_apply, linearScalarRHS]
  have hϕ_denom : ∀ i, IsDenominatorFun (ϕ i) := fun _ ↦ isDenominatorFun_expDenom (fun _ _ ↦ 0)
  obtain ⟨-, hθ1, -⟩ := expDenom_jet 0
  have hθ_cd : ContDiffAt ℝ 3 (expDenom 0) 0 := (contDiff_expDenom 0).contDiffAt
  refine ⟨S, α, ϕ, y, ?_, fun _ ↦ zero_le_one, hϕ_denom,
    isPositivityPreserving_alphaNSFDStep_of_one_le S (fun _ ↦ le_rfl) hϕ_denom,
    expScalarSol_zero_mem (-1), fun _ ↦ hθ_cd, fun i ↦ contDiffAt_expScalarSol_coord (-1) i,
    fun s ↦ hS_rhs.symm ▸ hasDerivAt_expScalarSol (-1) s,
    fun i ↦ hS_rhs.symm ▸ differentiableAt_linearScalarRHS (-1) 0 (y 0) i, ?_, ?_⟩
  · rw [isBoundaryInward_iff]
    intro t _ z _ i hzi
    simp [S, ProductionDestructionSystem.rhs_apply, hzi]
  · intro i t _ z hz
    have hzi : 0 < z i := mem_interior_nonnegOrthant_iff.mp hz i
    refine ⟨?_, ?_⟩
    · rw [S.rhs_apply]; simp only [S, zero_sub, mul_one, neg_ne_zero]; exact hzi.ne'
    · rw [hS_rhs, trajectoryJet_linearScalarRHS]
      change deriv (expDenom 0) 0 = 2 * 1 * 1 + (-1) ^ 2 * z i / (-1 * z i)
      rw [hθ1]
      field_simp [hzi.ne']
      ring
  · refine not_rational_exp_neg_one_isBigO (τ := 0) (by norm_num) ?_
    refine Eventually.of_forall fun h ↦ ?_
    dsimp only
    rw [alphaNSFDStep_apply, S.rhs_apply]
    simp [S, α, ϕ, y, expScalarSol]

end AlphaNSFD

/-! ## 4. Nullcline Nonvanishing Obstruction -/

section NullclineObstruction

/-- Two-dimensional non-autonomous right-hand side
`F_0(t, y) = t^2 (y_0 - a)^2 + t^4 (y_1 - b)^4`,
`F_1(t, y) = t^4 (y_0 - c)^2 + t^2 (y_1 - d)^2`
illustrating that positive interior trajectories or iterates can hit coordinate nullclines where
`F_i(t, y) = 0`. -/
def nullclineExampleRHS (a b c d : ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![t ^ 2 * (y 0 - a) ^ 2 + t ^ 4 * (y 1 - b) ^ 4,
      t ^ 4 * (y 0 - c) ^ 2 + t ^ 2 * (y 1 - d) ^ 2]

/-- Defining equality for `Papers.arxiv_2510_03420.nullclineExampleRHS`. -/
theorem nullclineExampleRHS_def (a b c d : ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    nullclineExampleRHS a b c d t y =
      WithLp.toLp 2
        ![t ^ 2 * (y 0 - a) ^ 2 + t ^ 4 * (y 1 - b) ^ 4,
          t ^ 4 * (y 0 - c) ^ 2 + t ^ 2 * (y 1 - d) ^ 2] := rfl

@[simp, grind =]
theorem nullclineExampleRHS_apply_zero (a b c d : ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    nullclineExampleRHS a b c d t y 0 = t ^ 2 * (y 0 - a) ^ 2 + t ^ 4 * (y 1 - b) ^ 4 := rfl

@[simp, grind =]
theorem nullclineExampleRHS_apply_one (a b c d : ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    nullclineExampleRHS a b c d t y 1 = t ^ 4 * (y 0 - c) ^ 2 + t ^ 2 * (y 1 - d) ^ 2 := rfl

/-- Every coordinate of `nullclineExampleRHS a b c d t y` is nonnegative for all `(t, y)`. -/
theorem nullclineExampleRHS_nonneg (a b c d : ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) :
    0 ≤ nullclineExampleRHS a b c d t y i := by
  fin_cases i <;> (dsimp [nullclineExampleRHS]; positivity)

/-- `nullclineExampleRHS a b c d` satisfies the boundary-inward condition `IsBoundaryInward` on
`ODE.nonnegOrthant (Fin 2)` for all real parameters `a, b, c, d`. -/
theorem isBoundaryInward_nullclineExampleRHS (a b c d : ℝ) :
    IsBoundaryInward (nullclineExampleRHS a b c d) := by
  rw [isBoundaryInward_iff]
  intro t _ y _ i _
  exact nullclineExampleRHS_nonneg a b c d t y i

/-- First coordinate of `nullclineExampleRHS a b c d t` vanishes at `(a, b)` for all `t`. -/
@[grind =]
theorem nullclineExampleRHS_fst_at_ab (a b c d t : ℝ) :
    nullclineExampleRHS a b c d t (WithLp.toLp 2 ![a, b]) 0 = 0 := by
  rw [nullclineExampleRHS_apply_zero]
  simp

/-- Second coordinate of `nullclineExampleRHS a b c d t` vanishes at `(c, d)` for all `t`. -/
@[grind =]
theorem nullclineExampleRHS_snd_at_cd (a b c d t : ℝ) :
    nullclineExampleRHS a b c d t (WithLp.toLp 2 ![c, d]) 1 = 0 := by
  rw [nullclineExampleRHS_apply_one]
  simp

/-- For positive parameters `a, b, c, d > 0`, the points `(a, b)` and `(c, d)` lie in
`interior (ODE.nonnegOrthant (Fin 2))`, `nullclineExampleRHS a b c d` is boundary-inward, and
component `0` vanishes at `(a, b)` while component `1` vanishes at `(c, d)` for every time `t`,
refuting uniform componentwise nonvanishing on `interior (ODE.nonnegOrthant (Fin 2))`. -/
theorem nullclineExampleRHS_violates_nonvanishing {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    IsBoundaryInward (nullclineExampleRHS a b c d) ∧
      WithLp.toLp 2 ![a, b] ∈ interior (ODE.nonnegOrthant (Fin 2)) ∧
      WithLp.toLp 2 ![c, d] ∈ interior (ODE.nonnegOrthant (Fin 2)) ∧
      (∀ t : ℝ, nullclineExampleRHS a b c d t (WithLp.toLp 2 ![a, b]) 0 = 0) ∧
      (∀ t : ℝ, nullclineExampleRHS a b c d t (WithLp.toLp 2 ![c, d]) 1 = 0) ∧
      ¬ (∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin 2)), ∀ i : Fin 2,
          nullclineExampleRHS a b c d t y i ≠ 0) := by
  have hab : WithLp.toLp 2 ![a, b] ∈ interior (ODE.nonnegOrthant (Fin 2)) := by
    rw [mem_interior_nonnegOrthant_iff]
    intro i; fin_cases i <;> [exact ha; exact hb]
  have hcd : WithLp.toLp 2 ![c, d] ∈ interior (ODE.nonnegOrthant (Fin 2)) := by
    rw [mem_interior_nonnegOrthant_iff]
    intro i; fin_cases i <;> [exact hc; exact hd]
  refine ⟨isBoundaryInward_nullclineExampleRHS a b c d, hab, hcd,
    nullclineExampleRHS_fst_at_ab a b c d, nullclineExampleRHS_snd_at_cd a b c d, ?_⟩
  intro hall
  exact hall 0 le_rfl (WithLp.toLp 2 ![a, b]) hab 0
    (nullclineExampleRHS_fst_at_ab a b c d 0)

end NullclineObstruction

/-! ## 5. Non-Degenerate Positive Joint-Hypothesis Witness -/

section PositiveWitness

/-- **Non-degenerate positive joint-hypothesis witness**: on the coupled non-autonomous
two-compartment system `f₀(t, y) = 2 e^{-2t}`, `f₁(t, y) = y₀ + 3`, `g₀ = 3`, `g₁ = 1` with exact
positive trajectory `y(s) = (2 e^{-2s}, 3 - 2 e^{-2s})` (`F₀ < 0`, `F₁ > 0`), parameter
`α = (2, 3/2)`, and exponential denominators `ϕ_pd`, `ϕ_sw`, `ϕ_alpha`, all hypotheses and
`O(h^3)` local error conclusions of `prodDestNSFDStep_local_error_isBigO`,
`switchingNSFDStep_local_error_isBigO`, and `alphaNSFDStep_local_error_isBigO` hold jointly for
all `t ≥ 0` and `i : Fin 2`, together with unconditional positivity preservation. -/
theorem existingSchemes_positive_witness :
    ∃ (S : ProductionDestructionSystem 2) (α : Fin 2 → ℝ)
      (ϕ_pd ϕ_sw ϕ_alpha : Fin 2 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (y : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsBoundaryInward S.rhs ∧ (∀ i, 1 < α i) ∧
      (∀ i, IsDenominatorFun (ϕ_pd i) ∧ IsDenominatorFun (ϕ_sw i) ∧
        IsDenominatorFun (ϕ_alpha i)) ∧
      IsPositivityPreserving (prodDestNSFDStep S ϕ_pd) ∧
      IsPositivityPreserving (switchingNSFDStep S.rhs ϕ_sw) ∧
      IsPositivityPreserving (alphaNSFDStep S α ϕ_alpha) ∧
      (∀ i, ∀ t ≥ 0, ∀ z ∈ interior (ODE.nonnegOrthant (Fin 2)),
        0 < S.f i t z ∧ 0 < S.g i t z) ∧
      (∀ t ≥ 0, y t ∈ interior (ODE.nonnegOrthant (Fin 2)) ∧
        S.rhs t (y t) 0 < 0 ∧ 0 < S.rhs t (y t) 1) ∧
      (∀ s, HasDerivAt y (S.rhs s (y s)) s) ∧
      (∀ t ≥ 0, ∀ i : Fin 2,
        ContDiffAt ℝ 3 (fun h ↦ ϕ_pd i h t (y t)) 0 ∧
        ContDiffAt ℝ 3 (fun h ↦ ϕ_sw i h t (y t)) 0 ∧
        ContDiffAt ℝ 3 (fun h ↦ ϕ_alpha i h t (y t)) 0 ∧
        ContDiffAt ℝ 3 (fun s ↦ y s i) t ∧
        DifferentiableAt ℝ
          (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ S.rhs p.1 p.2 i) (t, y t) ∧
        S.rhs t (y t) i ≠ 0 ∧
        iteratedDeriv 2 (fun h ↦ ϕ_pd i h t (y t)) 0 =
          2 * S.g i t (y t) + trajectoryJet S.rhs i t (y t) / S.rhs t (y t) i ∧
        iteratedDeriv 2 (fun h ↦ ϕ_sw i h t (y t)) 0 =
          (if 0 ≤ S.rhs t (y t) i then trajectoryJet S.rhs i t (y t) / S.rhs t (y t) i
          else -2 * S.rhs t (y t) i / y t i +
            trajectoryJet S.rhs i t (y t) / S.rhs t (y t) i) ∧
        iteratedDeriv 2 (fun h ↦ ϕ_alpha i h t (y t)) 0 =
          2 * α i * S.g i t (y t) + trajectoryJet S.rhs i t (y t) / S.rhs t (y t) i ∧
        (fun h ↦ prodDestNSFDStep S ϕ_pd h t (y t) i - y (t + h) i) =O[𝓝[>] 0] (fun h ↦ h ^ 3) ∧
        (fun h ↦ switchingNSFDStep S.rhs ϕ_sw h t (y t) i - y (t + h) i)
          =O[𝓝[>] 0] (fun h ↦ h ^ 3) ∧
        (fun h ↦ alphaNSFDStep S α ϕ_alpha h t (y t) i - y (t + h) i)
          =O[𝓝[>] 0] (fun h ↦ h ^ 3)) := by
  let S : ProductionDestructionSystem 2 :=
    { f := fun i t z ↦ if i = 0 then 2 * Real.exp (-2 * t) else z 0 + 3
      g := fun i _ _ ↦ if i = 0 then 3 else 1
      f_nonneg := fun i _ _ z hz ↦ by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp
        · positivity
        · linarith [mem_interior_nonnegOrthant_iff.mp hz 0]
      g_nonneg := fun i _ _ _ _ ↦ by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> norm_num }
  let α : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 3 / 2
  let ϕ_pd : Fin 2 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i h _ _ ↦ expDenom (if i = 0 then 4 else 0) h
  let ϕ_sw : Fin 2 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i h _ _ ↦ expDenom (if i = 0 then 2 else -2) h
  let ϕ_alpha : Fin 2 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i h _ _ ↦ expDenom (if i = 0 then 10 else 1) h
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    WithLp.toLp 2 (fun i ↦ if i = 0 then 2 * Real.exp (-2 * s) else 3 - 2 * Real.exp (-2 * s))
  have hS_rhs_val : ∀ s : ℝ, ∀ i : Fin 2,
      S.rhs s (y s) i = if i = 0 then -4 * Real.exp (-2 * s) else 4 * Real.exp (-2 * s) :=
    fun s i ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp [S, y, ProductionDestructionSystem.rhs_apply] <;> ring
  have hexp_d : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * r)) (-2 * Real.exp (-2 * s)) s := fun s ↦ by
    simpa only [mul_comm (Real.exp (-2 * s)) (-2), mul_one] using
      ((hasDerivAt_id' s).const_mul (-2)).exp
  have hy_sol : ∀ s : ℝ, HasDerivAt y (S.rhs s (y s)) s := fun s ↦ by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.mpr fun i ↦ ?_)
    change HasDerivAt _ (S.rhs s (y s) i) s
    rw [hS_rhs_val]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp
    · convert (hexp_d s).const_mul 2 using 1; ring
    · convert (hasDerivAt_const s (3 : ℝ)).sub ((hexp_d s).const_mul 2) using 1; ring
  have hp2 : ∀ j : Fin 2, Differentiable ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 j) :=
    fun j ↦ ((EuclideanSpace.proj j).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).differentiable
  have hF_diff : ∀ t : ℝ, ∀ i : Fin 2,
      DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ S.rhs p.1 p.2 i) (t, y t) :=
    fun t i ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · change DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          2 * Real.exp (-2 * p.1) - p.2 0 * 3) (t, y t)
        exact (((differentiable_fst.const_mul (-2)).exp.const_mul 2).sub
          ((hp2 0).mul_const 3)).differentiableAt
      · change DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          p.2 0 + 3 - p.2 1 * 1) (t, y t)
        exact (((hp2 0).add_const 3).sub ((hp2 1).mul_const 1)).differentiableAt
  have hjet : ∀ t : ℝ, ∀ i : Fin 2, trajectoryJet S.rhs i t (y t) =
      if i = 0 then 8 * Real.exp (-2 * t) else -8 * Real.exp (-2 * t) := fun t i ↦ by
    have h1 := hasDerivAt_rhs_coord_along_sol (hF_diff t i) (hy_sol t)
    have hfn : (fun s ↦ S.rhs s (y s) i) = fun s ↦
        if i = 0 then -4 * Real.exp (-2 * s) else 4 * Real.exp (-2 * s) :=
      funext fun s ↦ hS_rhs_val s i
    rw [hfn] at h1
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp at h1 ⊢
    · exact h1.unique (by convert (hexp_d t).const_mul (-4) using 1; ring)
    · exact h1.unique (by convert (hexp_d t).const_mul 4 using 1; ring)
  have hy_pos : ∀ t ≥ 0, y t ∈ interior (ODE.nonnegOrthant (Fin 2)) := fun t ht ↦
    mem_interior_nonnegOrthant_iff.mpr fun i ↦ by
      have hle : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp [y]
      · positivity
      · linarith
  have hϕ_pd : ∀ i, IsDenominatorFun (ϕ_pd i) := fun _ ↦ isDenominatorFun_expDenom (fun _ _ ↦ _)
  have hϕ_sw : ∀ i, IsDenominatorFun (ϕ_sw i) := fun _ ↦ isDenominatorFun_expDenom (fun _ _ ↦ _)
  have hϕ_al : ∀ i, IsDenominatorFun (ϕ_alpha i) :=
    fun _ ↦ isDenominatorFun_expDenom (fun _ _ ↦ _)
  have hα : ∀ i, 1 < α i :=
    fun i ↦ by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> norm_num [α]
  refine ⟨S, α, ϕ_pd, ϕ_sw, ϕ_alpha, y, ?_, hα, fun i ↦ ⟨hϕ_pd i, hϕ_sw i, hϕ_al i⟩,
    isPositivityPreserving_prodDestNSFDStep S hϕ_pd,
    isPositivityPreserving_switchingNSFDStep S.rhs hϕ_sw,
    isPositivityPreserving_alphaNSFDStep_of_one_le S (fun i ↦ (hα i).le) hϕ_al,
    ?_, ?_, hy_sol, ?_⟩
  · rw [isBoundaryInward_iff]
    intro t _ z hz i hzi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      dsimp [S, ProductionDestructionSystem.rhs_apply] <;> rw [hzi, zero_mul, sub_zero]
    · positivity
    · linarith [ODE.mem_nonnegOrthant_iff.mp hz 0]
  · intro i t _ z hz
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp [S]
    · exact ⟨by positivity, by norm_num⟩
    · exact ⟨by linarith [mem_interior_nonnegOrthant_iff.mp hz 0], by norm_num⟩
  · intro t ht
    refine ⟨hy_pos t ht, ?_, ?_⟩ <;> rw [hS_rhs_val] <;> dsimp
    · exact mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)
    · positivity
  · intro t ht i
    have hcd_pd : ContDiffAt ℝ 3 (fun h ↦ ϕ_pd i h t (y t)) 0 := (contDiff_expDenom _).contDiffAt
    have hcd_sw : ContDiffAt ℝ 3 (fun h ↦ ϕ_sw i h t (y t)) 0 := (contDiff_expDenom _).contDiffAt
    have hcd_al : ContDiffAt ℝ 3 (fun h ↦ ϕ_alpha i h t (y t)) 0 := (contDiff_expDenom _).contDiffAt
    have hce : ContDiff ℝ 3 (fun s : ℝ ↦ 2 * Real.exp (-2 * s)) :=
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    have hy_cd : ContDiffAt ℝ 3 (fun s ↦ y s i) t := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp [y]
      · exact hce.contDiffAt
      · exact (contDiff_const.sub hce).contDiffAt
    have hF_ne : S.rhs t (y t) i ≠ 0 := by
      rw [hS_rhs_val]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        exact mul_ne_zero (by norm_num) (Real.exp_ne_zero _)
    have hd2_pd : iteratedDeriv 2 (fun h ↦ ϕ_pd i h t (y t)) 0 =
        2 * S.g i t (y t) + trajectoryJet S.rhs i t (y t) / S.rhs t (y t) i := by
      change iteratedDeriv 2 (expDenom (if i = 0 then 4 else 0)) 0 = _
      rw [(expDenom_jet _).2.2, hjet, hS_rhs_val]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp [S] <;> field_simp <;> ring
    have hd2_sw : iteratedDeriv 2 (fun h ↦ ϕ_sw i h t (y t)) 0 =
        if 0 ≤ S.rhs t (y t) i then trajectoryJet S.rhs i t (y t) / S.rhs t (y t) i
        else -2 * S.rhs t (y t) i / y t i + trajectoryJet S.rhs i t (y t) / S.rhs t (y t) i := by
      change iteratedDeriv 2 (expDenom (if i = 0 then 2 else -2)) 0 = _
      rw [(expDenom_jet _).2.2, hjet, hS_rhs_val]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp [y]
      · rw [ite_eq_right_iff.mpr fun h ↦ by linarith [Real.exp_pos (-2 * t)]]; field_simp; ring
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by positivity) h]; field_simp; ring
    have hd2_al : iteratedDeriv 2 (fun h ↦ ϕ_alpha i h t (y t)) 0 =
        2 * α i * S.g i t (y t) + trajectoryJet S.rhs i t (y t) / S.rhs t (y t) i := by
      change iteratedDeriv 2 (expDenom (if i = 0 then 10 else 1)) 0 = _
      rw [(expDenom_jet _).2.2, hjet, hS_rhs_val]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp [S, α] <;> field_simp <;> ring
    exact ⟨hcd_pd, hcd_sw, hcd_al, hy_cd, hF_diff t i, hF_ne, hd2_pd, hd2_sw, hd2_al,
      prodDestNSFDStep_local_error_isBigO (hϕ_pd i) ht (hy_pos t ht) hcd_pd hy_cd
        (Eventually.of_forall hy_sol) (hF_diff t i) hF_ne hd2_pd,
      switchingNSFDStep_local_error_isBigO (hϕ_sw i) ht (hy_pos t ht) hcd_sw hy_cd
        (Eventually.of_forall hy_sol) (hF_diff t i) hF_ne hd2_sw,
      alphaNSFDStep_local_error_isBigO (hϕ_al i) ht (hy_pos t ht) hcd_al hy_cd
        (Eventually.of_forall hy_sol) (hF_diff t i) hF_ne hd2_al⟩

end PositiveWitness

end Papers.arxiv_2510_03420
