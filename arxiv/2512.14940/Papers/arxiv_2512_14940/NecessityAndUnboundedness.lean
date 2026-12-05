module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Korman, Yi Li, "Nonlinear
   oscillators at resonance with periodic forcing", arXiv:2512.14940,
   https://arxiv.org/abs/2512.14940v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ResonantOscillator.Basic
public import PaperLib.Analysis.ODE.ResonantOscillator.PoincareDivergence

/-!
# Necessary Conditions and Unboundedness for Forced Resonant Oscillators

This module formalizes the standing assumptions, trigonometric sign-locus lemmas, necessary
conditions for `2π`-periodic solutions, discrete Alonso–Ortega Lyapunov divergence criterion,
a priori energy bounds, and global phase-space unboundedness results from Philip Korman and
Yi Li, *"Nonlinear oscillators at resonance with periodic forcing"* (`arXiv:2512.14940`,
*Quarterly of Applied Mathematics* 2025, Vol. 83, No. 3, 573–579).

## Main declarations

- `Papers.arxiv_2512_14940.HasFiniteLimitsBetween`: standing asymptotic limit condition
  `h(-∞) < h(x) < h(+∞)` for all `x ∈ ℝ` (`\lbl{2}`, `\lbl{2.1}`).
- `Papers.arxiv_2512_14940.lemma_cos_sign_integrals`,
  `Papers.arxiv_2512_14940.lemma_sin_sign_integrals`: exact integrals of `cos(nt - φ)` and
  `sin(nt - φ)` over their positive and negative loci in `(0, 2π)` (Lemmas 2.1–2.2, `\lbl{lma:1}`,
  `\lbl{lma:2}`).
- `Papers.arxiv_2512_14940.prop_necessary_condition`: necessary bound
  `√(A_n^2 + B_n^2) < 2n(F(+∞) - F(-∞)) + 2(g(+∞) - g(-∞))` for `2π`-periodic solvability
  (Proposition 1, `\lbl{prop:30}`).
- `Papers.arxiv_2512_14940.prop_necessary_condition_bdd`: generalization using `sup` and `inf`
  over `ℝ` (Proposition 4, `\lbl{prop:2}`).
- `Papers.arxiv_2512_14940.prop_alonso_ortega_discrete`: discrete Lyapunov divergence on `ℝ²`
  (Proposition 5, `\lbl{prop:o}`).
- `Papers.arxiv_2512_14940.lemma_interval_energy_bound`: a priori bound on `x(t)^2 + n^2 x'(t)^2`
  over `[0, 2π]` under lower-bounded damping `f(x) ≥ α` (Lemma 2.3, `\lbl{lma:*}`).
- `Papers.arxiv_2512_14940.prop_unbounded_solutions_sup_inf`,
  `Papers.arxiv_2512_14940.prop_unbounded_solutions_limits`,
  `Papers.arxiv_2512_14940.prop_poincare_map_divergence_of_lipschitz`: global divergence
  `lim_{t → ±∞} (x(t)^2 + x'(t)^2) = ∞` above the resonance threshold (Propositions 3 and 6,
  `\lbl{prop:1}`, `\lbl{prop:4}`).

## Source correspondence

- Source file: `harmonic-new9.tex` (`arXiv:2512.14940v1`).
- Section 1 & Section 2:
  - Eqs. `(1.1)`–`(1.3)` (`\lbl{1}`, `\lbl{2}`, `\lbl{2.1}`): `HasFiniteLimitsBetween`,
    `ODE.lienardPrimitive`, `ODE.fourierCosCoeff`, `ODE.fourierSinCoeff`, `ODE.fourierAmp`,
    `ODE.IsPeriodicResonantSol`, `ODE.IsResonantOscillatorSol`.
  - Lemma 2.1 (`\lbl{lma:1}`): `lemma_cos_sign_integrals`.
  - Lemma 2.2 (`\lbl{lma:2}`): `lemma_sin_sign_integrals`.
  - Proposition 1 (`\lbl{prop:30}`): `prop_necessary_condition`, `prop_necessary_condition_exists`.
  - Proposition 4 (`\lbl{prop:2}`): `prop_necessary_condition_bdd`.
  - Proposition 5 (`\lbl{prop:o}`): `prop_alonso_ortega_discrete`.
  - Lemma 2.3 (`\lbl{lma:*}`): `lemma_interval_energy_bound`.
  - Proposition 6 (`\lbl{prop:4}`): `prop_unbounded_solutions_sup_inf`,
    `prop_poincare_map_divergence_of_lipschitz`.
  - Proposition 3 (`\lbl{prop:1}`): `prop_unbounded_solutions_limits`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory PaperLib Set Topology

namespace Papers.arxiv_2512_14940

/-! ### 1. Standing Asymptotic Assumptions (`\lbl{2}`, `\lbl{2.1}`) -/

/-- A function `h : ℝ → ℝ` has finite limits `h_neg` at `-∞` and `h_pos` at `+∞` and satisfies
`h_neg < h(x) < h_pos` for every `x ∈ ℝ` (`\lbl{2}`, `\lbl{2.1}`). -/
@[expose] def HasFiniteLimitsBetween (h : ℝ → ℝ) (h_neg h_pos : ℝ) : Prop :=
  Tendsto h atBot (𝓝 h_neg) ∧ Tendsto h atTop (𝓝 h_pos) ∧ ∀ x : ℝ, h_neg < h x ∧ h x < h_pos

/-- Unfolding characterization of `HasFiniteLimitsBetween`. -/
@[simp]
theorem hasFiniteLimitsBetween_iff (h : ℝ → ℝ) (h_neg h_pos : ℝ) :
    HasFiniteLimitsBetween h h_neg h_pos ↔
      Tendsto h atBot (𝓝 h_neg) ∧ Tendsto h atTop (𝓝 h_pos) ∧ ∀ x : ℝ, h_neg < h x ∧ h x < h_pos :=
  Iff.rfl

/-- Strict ordering `h_neg < h_pos` follows from `HasFiniteLimitsBetween h h_neg h_pos` by
evaluating at `x = 0`. -/
theorem HasFiniteLimitsBetween.lt_limits {h : ℝ → ℝ} {h_neg h_pos : ℝ}
    (hh : HasFiniteLimitsBetween h h_neg h_pos) : h_neg < h_pos :=
  lt_trans (hh.2.2 0).1 (hh.2.2 0).2

/-- Any function satisfying `HasFiniteLimitsBetween h h_neg h_pos` is globally bounded on `ℝ`. -/
theorem HasFiniteLimitsBetween.exists_abs_le {h : ℝ → ℝ} {h_neg h_pos : ℝ}
    (hh : HasFiniteLimitsBetween h h_neg h_pos) : ∃ M : ℝ, ∀ x : ℝ, |h x| ≤ M := by
  refine ⟨max |h_neg| |h_pos|, fun x ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hh.2.2 x
  rw [abs_le]
  constructor
  · have : -max |h_neg| |h_pos| ≤ -|h_neg| := neg_le_neg (le_max_left _ _)
    linarith [neg_abs_le h_neg]
  · have : |h_pos| ≤ max |h_neg| |h_pos| := le_max_right _ _
    linarith [le_abs_self h_pos]

/-! ### 2. Elementary Trigonometric Sign-Locus Integrals (`\lbl{lma:1}`, `\lbl{lma:2}`) -/

/-- **Lemma 2.1 (`\lbl{lma:1}`)**: For a nonzero integer `n` and any real `φ`, the integrals of
`cos(nt - φ)` over its positive and negative sets in `(0, 2π)` equal `2` and `-2`. -/
theorem lemma_cos_sign_integrals {n : ℤ} (hn : n ≠ 0) (φ : ℝ) :
    (∫ t in ODE.posCosSet n φ, Real.cos ((n : ℝ) * t - φ)) = 2 ∧
      (∫ t in ODE.negCosSet n φ, Real.cos ((n : ℝ) * t - φ)) = -2 :=
  ⟨ODE.integral_posCosSet_eq_two hn φ, ODE.integral_negCosSet_eq_neg_two hn φ⟩

/-- **Lemma 2.2 (`\lbl{lma:2}`)**: For a nonzero integer `n` and any real `φ`, the integrals of
`sin(nt - φ)` over its positive and negative sets in `(0, 2π)` equal `2` and `-2`. -/
theorem lemma_sin_sign_integrals {n : ℤ} (hn : n ≠ 0) (φ : ℝ) :
    (∫ t in ODE.posSinSet n φ, Real.sin ((n : ℝ) * t - φ)) = 2 ∧
      (∫ t in ODE.negSinSet n φ, Real.sin ((n : ℝ) * t - φ)) = -2 :=
  ⟨ODE.integral_posSinSet_eq_two hn φ, ODE.integral_negSinSet_eq_neg_two hn φ⟩

/-! ### 3. Necessary Conditions for `2π`-Periodic Solutions (`\lbl{prop:30}`, `\lbl{prop:2}`) -/

private lemma exists_phase_fourierAmp_eq (e : ℝ → ℝ) (n : ℕ) :
    ∃ δ : ℝ, ∀ θ : ℝ,
      ODE.fourierCosCoeff e n * Real.cos θ + ODE.fourierSinCoeff e n * Real.sin θ =
        ODE.fourierAmp e n * Real.cos (θ - δ) := by
  obtain ⟨δ, -, hδ⟩ := ODE.exists_phase_cos_eq (ODE.fourierCosCoeff e n) (ODE.fourierSinCoeff e n)
  exact ⟨δ, fun θ ↦ by rw [ODE.fourierAmp_apply]; exact hδ θ⟩

/-- **Proposition 1 (`\lbl{prop:30}`)**: Under the standing asymptotic assumptions (`\lbl{2}`) and
(`\lbl{2.1}`), if `x` is a `2π`-periodic classical solution of `x'' + f(x)x' + g(x) + n^2 x = e(t)`
with `n ≥ 1`, then `√(A_n^2 + B_n^2) < 2n(F(+∞) - F(-∞)) + 2(g(+∞) - g(-∞))`. -/
theorem prop_necessary_condition {f g e x : ℝ → ℝ} {n : ℕ}
    {F_neg F_pos g_neg g_pos : ℝ} (hn : 1 ≤ n)
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (hF : HasFiniteLimitsBetween (ODE.lienardPrimitive f) F_neg F_pos)
    (hg_lim : HasFiniteLimitsBetween g g_neg g_pos)
    (hx : ODE.IsPeriodicResonantSol f g n e x) :
    ODE.fourierAmp e n < 2 * (n : ℝ) * (F_pos - F_neg) + 2 * (g_pos - g_neg) := by
  obtain ⟨hx_sol, hx_per⟩ := (ODE.isPeriodicResonantSol_iff f g n e x).mp hx
  -- Step 1 (`\lbl{*}`): phase-amplitude representation for `(A_n, B_n)`.
  obtain ⟨δ, hδ'⟩ := exists_phase_fourierAmp_eq e n
  -- Step 2 (`\lbl{4}`): resonant integration-by-parts identity over `[0, 2π]`.
  have hibp := ODE.resonant_ibp_identity_periodic δ hf hg he
    (fun t _ ↦ (hx_sol.hasDerivAt t).hasDerivWithinAt)
    (fun t _ ↦ (hx_sol.hasDerivAt_deriv t).hasDerivWithinAt)
    (by simpa using hx_per 0)
    (by simpa using hx.periodic_deriv 0)
  rw [ODE.integral_mul_cos_sub_eq_fourierAmp he hδ'] at hibp
  -- Step 3: strict integral-splitting bounds via `\lbl{lma:2}` and `\lbl{lma:1}`.
  have hnZ : (n : ℤ) ≠ 0 := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcast : ((n : ℤ) : ℝ) = (n : ℝ) := by norm_cast
  have hFx_cont : ContinuousOn (fun t ↦ ODE.lienardPrimitive f (x t))
      (Icc (0 : ℝ) (2 * Real.pi)) :=
    ((ODE.continuous_lienardPrimitive hf).comp hx_sol.continuous).continuousOn
  have hgx_cont : ContinuousOn (fun t ↦ g (x t)) (Icc (0 : ℝ) (2 * Real.pi)) :=
    (hg.comp hx_sol.continuous).continuousOn
  have h1 := ODE.integral_mul_sin_lt_two_mul_sub_of_continuous_lt hnZ δ hFx_cont hF.lt_limits
    (fun t _ ↦ ⟨le_of_lt (hF.2.2 (x t)).1, le_of_lt (hF.2.2 (x t)).2⟩)
  have h2 := ODE.integral_mul_cos_lt_two_mul_sub_of_continuous_lt hnZ δ hgx_cont hg_lim.lt_limits
    (fun t _ ↦ ⟨le_of_lt (hg_lim.2.2 (x t)).1, le_of_lt (hg_lim.2.2 (x t)).2⟩)
  rw [hcast] at h1 h2
  have h1' : (n : ℝ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
      ODE.lienardPrimitive f (x t) * Real.sin ((n : ℝ) * t - δ)) <
      (n : ℝ) * (2 * (F_pos - F_neg)) :=
    mul_lt_mul_of_pos_left h1 hnR
  linarith

/-- Existence-quantified form of **Proposition 1 (`\lbl{prop:30}`)**: if (`\lbl{1}`) admits a
`2π`-periodic solution, then `√(A_n^2 + B_n^2) < 2n(F(+∞) - F(-∞)) + 2(g(+∞) - g(-∞))`. -/
theorem prop_necessary_condition_exists {f g e : ℝ → ℝ} {n : ℕ}
    {F_neg F_pos g_neg g_pos : ℝ} (hn : 1 ≤ n)
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (hF : HasFiniteLimitsBetween (ODE.lienardPrimitive f) F_neg F_pos)
    (hg_lim : HasFiniteLimitsBetween g g_neg g_pos)
    (hex : ∃ x : ℝ → ℝ, ODE.IsPeriodicResonantSol f g n e x) :
    ODE.fourierAmp e n < 2 * (n : ℝ) * (F_pos - F_neg) + 2 * (g_pos - g_neg) := by
  obtain ⟨x, hx⟩ := hex
  exact prop_necessary_condition hn hf hg he hF hg_lim hx

/-- **Proposition 4 (`\lbl{prop:2}`)**: If `F(x)` and `g(x)` have finite infimums and supremums
on `(-∞, ∞)` (and are not both constant, matching the non-constancy condition noted in Section 2),
then `√(A_n^2 + B_n^2) < 2n(sup F - inf F) + 2(sup g - inf g)` is necessary for the existence of a
`2π`-periodic solution of (`\lbl{1}`). -/
theorem prop_necessary_condition_bdd {f g e x : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (hF_bdd_lo : BddBelow (Set.range (ODE.lienardPrimitive f)))
    (hF_bdd_hi : BddAbove (Set.range (ODE.lienardPrimitive f)))
    (hg_bdd_lo : BddBelow (Set.range g))
    (hg_bdd_hi : BddAbove (Set.range g))
    (hnonconst : sInf (Set.range (ODE.lienardPrimitive f)) <
        sSup (Set.range (ODE.lienardPrimitive f)) ∨
      sInf (Set.range g) < sSup (Set.range g))
    (hx : ODE.IsPeriodicResonantSol f g n e x) :
    ODE.fourierAmp e n <
      2 * (n : ℝ) * (sSup (Set.range (ODE.lienardPrimitive f)) -
        sInf (Set.range (ODE.lienardPrimitive f))) +
      2 * (sSup (Set.range g) - sInf (Set.range g)) := by
  obtain ⟨hx_sol, hx_per⟩ := (ODE.isPeriodicResonantSol_iff f g n e x).mp hx
  obtain ⟨δ, hδ'⟩ := exists_phase_fourierAmp_eq e n
  have hibp := ODE.resonant_ibp_identity_periodic δ hf hg he
    (fun t _ ↦ (hx_sol.hasDerivAt t).hasDerivWithinAt)
    (fun t _ ↦ (hx_sol.hasDerivAt_deriv t).hasDerivWithinAt)
    (by simpa using hx_per 0)
    (by simpa using hx.periodic_deriv 0)
  rw [ODE.integral_mul_cos_sub_eq_fourierAmp he hδ'] at hibp
  have hnZ : (n : ℤ) ≠ 0 := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcast : ((n : ℤ) : ℝ) = (n : ℝ) := by norm_cast
  have hFx_cont : ContinuousOn (fun t ↦ ODE.lienardPrimitive f (x t))
      (Icc (0 : ℝ) (2 * Real.pi)) :=
    ((ODE.continuous_lienardPrimitive hf).comp hx_sol.continuous).continuousOn
  have hgx_cont : ContinuousOn (fun t ↦ g (x t)) (Icc (0 : ℝ) (2 * Real.pi)) :=
    (hg.comp hx_sol.continuous).continuousOn
  have hFbnd : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      sInf (Set.range (ODE.lienardPrimitive f)) ≤ ODE.lienardPrimitive f (x t) ∧
        ODE.lienardPrimitive f (x t) ≤ sSup (Set.range (ODE.lienardPrimitive f)) := fun t _ ↦
    ⟨csInf_le hF_bdd_lo ⟨x t, rfl⟩, le_csSup hF_bdd_hi ⟨x t, rfl⟩⟩
  have hgbnd : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      sInf (Set.range g) ≤ g (x t) ∧ g (x t) ≤ sSup (Set.range g) := fun t _ ↦
    ⟨csInf_le hg_bdd_lo ⟨x t, rfl⟩, le_csSup hg_bdd_hi ⟨x t, rfl⟩⟩
  rcases hnonconst with hF_lt | hg_lt
  · have h1 := ODE.integral_mul_sin_lt_two_mul_sub_of_continuous_lt hnZ δ hFx_cont hF_lt hFbnd
    have h2 := ODE.integral_mul_sin_le_two_mul_sub hnZ (δ - Real.pi / 2) hgx_cont hgbnd
    have hsin_cos : (fun t : ℝ ↦ g (x t) * Real.sin ((n : ℤ) * t - (δ - Real.pi / 2))) =
        fun t : ℝ ↦ g (x t) * Real.cos ((n : ℤ) * t - δ) := by
      ext t
      have harg : (n : ℤ) * t - (δ - Real.pi / 2) = ((n : ℤ) * t - δ) + Real.pi / 2 := by ring
      rw [harg, Real.sin_add_pi_div_two]
    rw [hsin_cos, hcast] at h2
    rw [hcast] at h1
    have h1' : (n : ℝ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
        ODE.lienardPrimitive f (x t) * Real.sin ((n : ℝ) * t - δ)) <
        (n : ℝ) * (2 * (sSup (Set.range (ODE.lienardPrimitive f)) -
          sInf (Set.range (ODE.lienardPrimitive f)))) :=
      mul_lt_mul_of_pos_left h1 hnR
    linarith
  · have h1 := ODE.integral_mul_sin_le_two_mul_sub hnZ δ hFx_cont hFbnd
    have h2 := ODE.integral_mul_cos_lt_two_mul_sub_of_continuous_lt hnZ δ hgx_cont hg_lt hgbnd
    rw [hcast] at h1 h2
    have h1' : (n : ℝ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
        ODE.lienardPrimitive f (x t) * Real.sin ((n : ℝ) * t - δ)) ≤
        (n : ℝ) * (2 * (sSup (Set.range (ODE.lienardPrimitive f)) -
          sInf (Set.range (ODE.lienardPrimitive f)))) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hnR)
    linarith

/-! ### 4. Alonso–Ortega Discrete Lemma and Interval Energy Bound (`\lbl{prop:o}`, `\lbl{lma:*}`) -/

/-- **Proposition 5 (`\lbl{prop:o}`, Alonso–Ortega)**: Let `G : ℝ × ℝ → ℝ × ℝ` and
`V : ℝ × ℝ → ℝ` be continuous such that `V(G(ξ)) > V(ξ)` for all `ξ ∈ ℝ^2`. Then for any
initial vector `ξ_0 ∈ ℝ^2`, the iterates `ξ_k = G^[k](ξ_0)` satisfy
`lim_{k → ∞} √(ζ_k^2 + η_k^2) = ∞`. -/
theorem prop_alonso_ortega_discrete {G : ℝ × ℝ → ℝ × ℝ} {V : ℝ × ℝ → ℝ}
    (hG : Continuous G) (hV : Continuous V) (hinc : ∀ ξ : ℝ × ℝ, V ξ < V (G ξ))
    (ξ₀ : ℝ × ℝ) :
    Tendsto (fun k : ℕ ↦ Real.sqrt ((G^[k] ξ₀).1 ^ 2 + (G^[k] ξ₀).2 ^ 2)) atTop atTop := by
  have hnorm := ODE.tendsto_norm_iterate_atTop_of_lyapunov hG hV hinc ξ₀
  have hle : ∀ ξ : ℝ × ℝ, ‖ξ‖ ≤ Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2) := by
    intro ξ
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · calc |ξ.1| = Real.sqrt (ξ.1 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    · calc |ξ.2| = Real.sqrt (ξ.2 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  exact tendsto_atTop_mono (fun k ↦ hle (G^[k] ξ₀)) hnorm

/-- **Lemma 2.3 (`\lbl{lma:*}`)**: Assume `n ≥ 1`, `e ∈ C(ℝ)` is `2π`-periodic, `g` satisfies
(`\lbl{2.1}`), and `f(x) ≥ α` for some `α ∈ ℝ` and all `x ∈ ℝ`. Then for any `c_0 ∈ ℝ`, there
exists `c ∈ ℝ` such that every global solution `x` of (`\lbl{1}`) with
`x(0)^2 + n^2 x'(0)^2 ≤ c_0` satisfies `x(t)^2 + n^2 x'(t)^2 ≤ c` for all `t ∈ [0, 2π]`. -/
theorem lemma_interval_energy_bound {f g e : ℝ → ℝ} {n : ℕ} {α g_neg g_pos : ℝ}
    (hn : 1 ≤ n) (he : Continuous e)
    (hg_lim : HasFiniteLimitsBetween g g_neg g_pos)
    (hf_lower : ∀ z : ℝ, α ≤ f z) (c₀ : ℝ) :
    ∃ c : ℝ, ∀ x : ℝ → ℝ,
      ODE.IsResonantOscillatorSol f g n e x →
      x 0 ^ 2 + (n : ℝ) ^ 2 * deriv x 0 ^ 2 ≤ c₀ →
      ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), x t ^ 2 + (n : ℝ) ^ 2 * deriv x t ^ 2 ≤ c := by
  obtain ⟨M_g, hMg⟩ := hg_lim.exists_abs_le
  obtain ⟨c, hc⟩ := ODE.energy_bound_Icc_of_lower_bound hn hf_lower hMg he c₀
  refine ⟨c, fun x hx hinit t ht ↦ ?_⟩
  exact hc x (deriv x) (fun s _ ↦ (hx.hasDerivAt s).hasDerivWithinAt)
    (fun s _ ↦ (hx.hasDerivAt_deriv s).hasDerivWithinAt) hinit t ht

/-! ### 5. Unboundedness of All Solutions Above the Threshold (`\lbl{prop:4}`, `\lbl{prop:1}`) -/

/-- **Proposition 6 (`\lbl{prop:4}`)**: Assume `F(x)` and `g(x)` have finite infimums and
supremums on `(-∞, ∞)` (with `inf F < sup F` or `inf g < sup g`). If
`√(A_n^2 + B_n^2) ≥ 2n(sup F - inf F) + 2(sup g - inf g)`, then every global solution `x` of
(`\lbl{1}`) satisfies `lim_{t → ±∞} (x(t)^2 + x'(t)^2) = ∞` (strengthening Proposition 6 by
omitting the redundant lower bound `f(x) ≥ α`). -/
theorem prop_unbounded_solutions_sup_inf {f g e x : ℝ → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (he_per : Function.Periodic e (2 * Real.pi))
    (hF_bdd_lo : BddBelow (Set.range (ODE.lienardPrimitive f)))
    (hF_bdd_hi : BddAbove (Set.range (ODE.lienardPrimitive f)))
    (hg_bdd_lo : BddBelow (Set.range g))
    (hg_bdd_hi : BddAbove (Set.range g))
    (hnonconst : sInf (Set.range (ODE.lienardPrimitive f)) <
        sSup (Set.range (ODE.lienardPrimitive f)) ∨
      sInf (Set.range g) < sSup (Set.range g))
    (hamp : 2 * (n : ℝ) * (sSup (Set.range (ODE.lienardPrimitive f)) -
        sInf (Set.range (ODE.lienardPrimitive f))) +
      2 * (sSup (Set.range g) - sInf (Set.range g)) ≤ ODE.fourierAmp e n)
    (hx : ODE.IsResonantOscillatorSol f g n e x) :
    Tendsto (fun t : ℝ ↦ x t ^ 2 + deriv x t ^ 2) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ x t ^ 2 + deriv x t ^ 2) atBot atTop :=
  ODE.tendsto_sq_add_deriv_sq_atTop_and_atBot_of_resonant hn hf hg he he_per hx
    (fun z ↦ ⟨csInf_le hF_bdd_lo ⟨z, rfl⟩, le_csSup hF_bdd_hi ⟨z, rfl⟩⟩)
    (fun z ↦ ⟨csInf_le hg_bdd_lo ⟨z, rfl⟩, le_csSup hg_bdd_hi ⟨z, rfl⟩⟩)
    hnonconst hamp

/-- **Proposition 3 (`\lbl{prop:1}`)**: Under the standing asymptotic assumptions (`\lbl{2}`) and
(`\lbl{2.1}`), if `√(A_n^2 + B_n^2) ≥ 2n(F(+∞) - F(-∞)) + 2(g(+∞) - g(-∞))`,
then every global solution `x` of (`\lbl{1}`) satisfies `lim_{t → ±∞} (x(t)^2 + x'(t)^2) = ∞`
(strengthening Proposition 3 by omitting the redundant lower bound `f(x) ≥ α`). -/
theorem prop_unbounded_solutions_limits {f g e x : ℝ → ℝ} {n : ℕ}
    {F_neg F_pos g_neg g_pos : ℝ} (hn : 1 ≤ n)
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (he_per : Function.Periodic e (2 * Real.pi))
    (hF : HasFiniteLimitsBetween (ODE.lienardPrimitive f) F_neg F_pos)
    (hg_lim : HasFiniteLimitsBetween g g_neg g_pos)
    (hamp : 2 * (n : ℝ) * (F_pos - F_neg) + 2 * (g_pos - g_neg) ≤ ODE.fourierAmp e n)
    (hx : ODE.IsResonantOscillatorSol f g n e x) :
    Tendsto (fun t : ℝ ↦ x t ^ 2 + deriv x t ^ 2) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ x t ^ 2 + deriv x t ^ 2) atBot atTop :=
  ODE.tendsto_sq_add_deriv_sq_atTop_and_atBot_of_resonant hn hf hg he he_per hx
    (fun z ↦ ⟨le_of_lt (hF.2.2 z).1, le_of_lt (hF.2.2 z).2⟩)
    (fun z ↦ ⟨le_of_lt (hg_lim.2.2 z).1, le_of_lt (hg_lim.2.2 z).2⟩)
    (Or.inl hF.lt_limits) hamp

/-- **Poincaré return map realization of Proposition 6 (`\lbl{prop:4}`)**: When `F` and `g` are
globally Lipschitz, the period-`2π` Poincaré map `G = ODE.resonantPoincareMap f g n e` is
continuous and strictly increases the resonant Lyapunov functional `ODE.resonantLyapunov f n δ` at
every point of `ℝ^2`, so `prop_alonso_ortega_discrete` directly implies unboundedness of the
stroboscopic iterates `(x(2πk), x'(2πk))` as `k → ∞`. -/
theorem prop_poincare_map_divergence_of_lipschitz {f g e : ℝ → ℝ} {n : ℕ}
    {F_neg F_pos g_neg g_pos K_F K_g : ℝ} (hn : 1 ≤ n)
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (hK_F : 0 ≤ K_F) (hK_g : 0 ≤ K_g)
    (hF_lip : ∀ x₁ x₂ : ℝ,
      |ODE.lienardPrimitive f x₁ - ODE.lienardPrimitive f x₂| ≤ K_F * |x₁ - x₂|)
    (hg_lip : ∀ x₁ x₂ : ℝ, |g x₁ - g x₂| ≤ K_g * |x₁ - x₂|)
    (hF : HasFiniteLimitsBetween (ODE.lienardPrimitive f) F_neg F_pos)
    (hg_lim : HasFiniteLimitsBetween g g_neg g_pos)
    (hamp : 2 * (n : ℝ) * (F_pos - F_neg) + 2 * (g_pos - g_neg) ≤ ODE.fourierAmp e n)
    (ξ₀ : ℝ × ℝ) :
    Tendsto (fun k : ℕ ↦
      Real.sqrt (((ODE.resonantPoincareMap f g n e)^[k] ξ₀).1 ^ 2 +
        ((ODE.resonantPoincareMap f g n e)^[k] ξ₀).2 ^ 2)) atTop atTop := by
  obtain ⟨δ, hδ'⟩ := exists_phase_fourierAmp_eq e n
  refine prop_alonso_ortega_discrete
    (ODE.continuous_resonantPoincareMap hf hg he hK_F hK_g hF_lip hg_lip)
    (ODE.continuous_resonantLyapunov hf n δ) (fun ξ ↦ ?_) ξ₀
  obtain ⟨x, ⟨hx_sol, hx0, hv0⟩, -⟩ :=
    ODE.exists_unique_isResonantOscillatorSol_of_lipschitz hf hg he hK_F hK_g hF_lip hg_lip ξ.1 ξ.2
  have hspec := ODE.resonantPoincareMap_spec hf hg he hK_F hK_g hF_lip hg_lip hx_sol
  have hξ_eq : (x 0, deriv x 0) = ξ := Prod.ext hx0 hv0
  rw [← hξ_eq, hspec]
  exact ODE.resonantLyapunov_strict_inc_Icc hn hf hg he
    (fun z ↦ ⟨le_of_lt (hF.2.2 z).1, le_of_lt (hF.2.2 z).2⟩)
    (fun z ↦ ⟨le_of_lt (hg_lim.2.2 z).1, le_of_lt (hg_lim.2.2 z).2⟩)
    (Or.inl hF.lt_limits) hamp hδ'
    (fun t _ ↦ (hx_sol.hasDerivAt t).hasDerivWithinAt)
    (fun t _ ↦ (hx_sol.hasDerivAt_deriv t).hasDerivWithinAt)

end Papers.arxiv_2512_14940
