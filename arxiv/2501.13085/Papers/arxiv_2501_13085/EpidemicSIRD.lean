module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Cacace, Alessio Oliviero, Mario
   Pezzella, "Modified Patankar Semi-Lagrangian Scheme for the Optimal Control of
   Production-Destruction Systems", arXiv:2501.13085v1, https://arxiv.org/abs/2501.13085v1, DOI:
   https://doi.org/10.1007/s10915-025-03167-7. Original paper copyright (c) 2025-2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.BellmanHJB.Verification
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2501_13085.PositivityConservativity

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Infectious Diseases Spreading CPDS (Psychological SIRD + NPI Optimal Control)

Formalizes Section 4.2 (lines 723–908) of S. Cacace, A. Oliviero, and M. Pezzella, *"Modified
Patankar Semi-Lagrangian Scheme for the Optimal Control of Production-Destruction Systems"*
(`arXiv:2501.13085v1`) in `namespace Papers.arxiv_2501_13085` under standard Lean axioms.

## Main declarations

- Psychological force of infection, peak threshold & regularity: `sirdIncidence`,
  `sirdIncidence_massAction`, `monotoneOn_and_antitoneOn_sirdIncidence`,
  `sirdIncidence_le_at_threshold`, `lipschitzWith_sirdIncidence`,
  `lipschitzWith_sirdIncidence_clamped`, `holderWith_half_sirdIncidence_sqrt`,
  `erratum_sec4_sird_sqrt_not_lipschitz_at_one`.
- Four-compartment SIRD PDS, NPI control modulation & prose erratum: `sirdRawP`, `sirdRawD`,
  `isPDSRateSystem_sirdRawP`, `pdsField_sirdRaw_eq`, `npiControlSet`, `sirdPc`, `sirdDc`,
  `cpdsField_sirdRaw_eq`, `sirdLiteralZeroPc`,
  `erratum_sec4_sird_literal_zero_Pc_drops_recovery_death`.
- Clamped globally Lipschitz SIRD CPDS, deceased monotonicity & trajectory exactness: `sirdP`,
  `sirdD`, `sirdP_eq_raw`, `isPDSRateSystem_sirdP`, `lipschitzWith_sirdP_of_dMin_pos`,
  `lipschitzWith_sirdP_of_smooth_exp`, `sird_deceased_ge_and_solves_raw`.
- Optimal control problem, Table 3 concrete benchmark & Section 4.2.1 Euler-vs-MPE contrast:
  `sirdRunningCost`, `sirdTerminalCost`, `sirdBolzaObjective_eq_unclamped`, `table3SirdInitial`,
  `table3SirdP`, `table3SirdD`, `table3SirdRunningCost`, `table3SirdTerminalCost`,
  `table3_sird_joint_satisfaction`, `sird_mpeStep_mem_omegaZeroBox`,
  `sird_boundary_exit_euler_vs_mpe`.

## Source correspondence

`Pezzella_Cacace_Oliviero.tex` (`arXiv:2501.13085v1`), Section 4.2 (lines 723–908):
- Eqs. (4.27)–(4.28) (lines 774–795): `sirdIncidence`,
  `sirdIncidence_massAction`, `monotoneOn_and_antitoneOn_sirdIncidence`,
  `sirdIncidence_le_at_threshold`, `sirdRawP`, `sirdRawD`, `isPDSRateSystem_sirdRawP`,
  `pdsField_sirdRaw_eq`.
- Eq. (4.29) (lines 798–809): `npiControlSet`, `sirdPc`, `sirdDc`,
  `cpdsField_sirdRaw_eq`, `sirdLiteralZeroPc`,
  `erratum_sec4_sird_literal_zero_Pc_drops_recovery_death`.
- Eq. (4.30), Table 3 (lines 810–845): `sirdP`, `sirdD`,
  `sirdRunningCost`, `sirdTerminalCost`, `sirdBolzaObjective_eq_unclamped`,
  `sird_deceased_ge_and_solves_raw`, `table3_sird_joint_satisfaction`.
- Section 4.2.1 & Figure 10 (lines 894–908): `sird_mpeStep_mem_omegaZeroBox`,
  `sird_boundary_exit_euler_vs_mpe`.

## Formalization notes

Documented in `README.md#formalization-notes`:
1. Lines 806–809 vs Eq. (4.29): the prose states that
   $\mathcal{P}(u) = \mathcal{D}^T(u)$ has all zero components except
   $\mathcal{P}_{21}(u) = 1 - u = \mathcal{D}_{12}(u)$; literally
   setting the unaffected entries $(1,3), (3,2), (4,2)$ to $0$ annihilates the immunity-loss,
   recovery, and mortality terms $\varepsilon r, \gamma i, \delta i$ in Eq. (4.29)
   (`erratum_sec4_sird_literal_zero_Pc_drops_recovery_death`). Setting $\mathcal{P}_{13} =
   \mathcal{P}_{32} = \mathcal{P}_{42} = 1$ (`sirdPc`) reproduces Eq. (4.29)
   identically (`cpdsField_sirdRaw_eq`).
2. Table 3 ($\sigma = 0.5$) vs global Lipschitz hypotheses of Sections 2–3 (and Remark 3.1,
   line 432): for $\sigma = 1/2$, $g(i) = \kappa i^\varrho (1 - i)^{1/2}$ is $1/2$-Hölder
   (`holderWith_half_sirdIncidence_sqrt`) and fails to be Lipschitz at $i = 1$
   (`erratum_sec4_sird_sqrt_not_lipschitz_at_one`), whereas along every trajectory starting from
   $d_0 > 0$ (such as Table 3's $d_0 = 0.002$) $d'(t) = \delta i(t) \ge 0$ enforces
   $i(t) \le 1 - d_0 < 1$, where $g$ is smooth and Lipschitz (`sird_deceased_ge_and_solves_raw`).
3. Eq. (4.30): `sirdRunningCost` and `sirdTerminalCost` clamp $i$ and $d$ to $[0, 1]$ so the costs
   are globally bounded and globally Lipschitz on $\mathbb{R}^4$, while agreeing with the unclamped
   objective Eq. (4.30) along every physical trajectory (`sirdBolzaObjective_eq_unclamped`).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Matrix Matrix.Norms.Elementwise NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2501_13085

/-! ### 1. Clamping helpers -/

section Helpers

private lemma clamp_nonneg (u r : ℝ) : 0 ≤ max 0 (min r u) := le_max_left 0 (min r u)
private lemma clamp_le {u : ℝ} (hu : 0 ≤ u) (r : ℝ) : max 0 (min r u) ≤ u :=
  max_le hu (min_le_right r u)
private lemma clamp_zero (u : ℝ) : max 0 (min (0 : ℝ) u) = 0 := by
  simp only [max_def, min_def]; split_ifs <;> linarith
private lemma clamp_of_mem {u r : ℝ} (hr0 : 0 ≤ r) (hru : r ≤ u) : max 0 (min r u) = r := by
  rw [min_eq_left hru, max_eq_right hr0]
private lemma clamp_of_nonpos {u r : ℝ} (hr : r ≤ 0) : max 0 (min r u) = 0 := by
  simp only [max_def, min_def]; split_ifs <;> linarith
private lemma clamp_of_ge {u r : ℝ} (hu : 0 ≤ u) (hur : u ≤ r) : max 0 (min r u) = u := by
  rw [min_eq_right hur, max_eq_right hu]
private lemma abs_clamp_sub_le (u a b : ℝ) :
    |max 0 (min a u) - max 0 (min b u)| ≤ |a - b| := by
  simpa [Real.dist_eq] using ((LipschitzWith.const (0 : ℝ)).max
    (LipschitzWith.id.min (LipschitzWith.const u))).dist_le_mul a b

private lemma ac_coord_sird {N : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ}
    (hy : AbsolutelyContinuousOnInterval y a b) (i : Fin N) :
    AbsolutelyContinuousOnInterval (fun s ↦ y s i) a b :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith.comp_absolutelyContinuousOnInterval hy

private lemma hasDerivAt_coord_sird {N : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin N)}
    {v : EuclideanSpace ℝ (Fin N)} {s : ℝ} (hy : HasDerivAt y v s) (i : Fin N) :
    HasDerivAt (fun r ↦ y r i) (v i) s :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hy

end Helpers

/-! ### 2. Psychological incidence `g(i) = κ i^ϱ (1 - i)^σ`, threshold & regularity -/

section PsychologicalIncidence

/-- Guarded psychological force of infection `g(i) = κ * c^ϱ * (1 - c)^σ` where
`c = max 0 (min i 1) ∈ [0, 1]` avoids negative-base real power junk values. -/
noncomputable def sirdIncidence (κ ϱ σ i : ℝ) : ℝ :=
  let c := max 0 (min i 1); κ * c ^ ϱ * (1 - c) ^ σ
theorem sirdIncidence_def (κ ϱ σ i : ℝ) :
    sirdIncidence κ ϱ σ i = κ * (max 0 (min i 1)) ^ ϱ * (1 - max 0 (min i 1)) ^ σ := rfl

/-- On `[0, 1]`, `sirdIncidence κ ϱ σ i = κ * i ^ ϱ * (1 - i) ^ σ`. -/
theorem sirdIncidence_of_mem_Icc (κ ϱ σ : ℝ) {i : ℝ} (hi : i ∈ Icc 0 1) :
    sirdIncidence κ ϱ σ i = κ * i ^ ϱ * (1 - i) ^ σ := by
  rw [sirdIncidence_def, clamp_of_mem hi.1 hi.2]

/-- Entrywise nonnegativity: for `0 ≤ κ`, `0 ≤ sirdIncidence κ ϱ σ i` for all `i : ℝ`. -/
theorem sirdIncidence_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (ϱ σ i : ℝ) :
    0 ≤ sirdIncidence κ ϱ σ i := by
  rw [sirdIncidence_def]
  exact mul_nonneg (mul_nonneg hκ (Real.rpow_nonneg (clamp_nonneg 1 i) ϱ))
    (Real.rpow_nonneg (sub_nonneg.mpr (clamp_le zero_le_one i)) σ)

/-- Upper bound on `sirdIncidence`: for `0 ≤ ϱ` and `0 ≤ σ`, `|sirdIncidence κ ϱ σ i| ≤ |κ|`. -/
theorem abs_sirdIncidence_le (κ : ℝ) {ϱ σ : ℝ} (hϱ : 0 ≤ ϱ) (hσ : 0 ≤ σ) (i : ℝ) :
    |sirdIncidence κ ϱ σ i| ≤ |κ| := by
  rw [sirdIncidence_def, abs_mul, abs_mul]
  set c := max 0 (min i 1)
  have hc0 : 0 ≤ c := clamp_nonneg 1 i; have hc1 : c ≤ 1 := clamp_le zero_le_one i
  have h1 : |c ^ ϱ| ≤ 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg hc0 ϱ)]; exact Real.rpow_le_one hc0 hc1 hϱ
  have h2 : |(1 - c) ^ σ| ≤ 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hc1) σ)]
    exact Real.rpow_le_one (sub_nonneg.mpr hc1) (by linarith) hσ
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg κ)) h2
    (abs_nonneg _) (mul_nonneg (abs_nonneg κ) zero_le_one)).trans_eq (by ring)

/-- Vanishing for `i ≤ 0` when `0 < ϱ`. -/
theorem sirdIncidence_eq_zero_of_nonpos (κ : ℝ) {ϱ : ℝ} (hϱ : 0 < ϱ) (σ : ℝ) {i : ℝ}
    (hi : i ≤ 0) : sirdIncidence κ ϱ σ i = 0 := by
  rw [sirdIncidence_def, clamp_of_nonpos hi, Real.zero_rpow hϱ.ne', mul_zero, zero_mul]

/-- Vanishing for `1 ≤ i` when `0 < σ`. -/
theorem sirdIncidence_eq_zero_of_one_le (κ ϱ : ℝ) {σ : ℝ} (hσ : 0 < σ) {i : ℝ}
    (hi : 1 ≤ i) : sirdIncidence κ ϱ σ i = 0 := by
  rw [sirdIncidence_def, clamp_of_ge zero_le_one hi, sub_self, Real.zero_rpow hσ.ne', mul_zero]

/-- **Mass-action reduction**: when `ϱ = 1` and `σ = 0`, `sirdIncidence κ 1 0 i = κ * i` on
`i ∈ [0, 1]`. -/
theorem sirdIncidence_massAction (κ : ℝ) {i : ℝ} (hi : i ∈ Icc 0 1) :
    sirdIncidence κ 1 0 i = κ * i := by
  rw [sirdIncidence_of_mem_Icc κ 1 0 hi, Real.rpow_one, Real.rpow_zero, mul_one]

/-- Global continuity of `sirdIncidence κ ϱ σ` when `0 ≤ ϱ` and `0 ≤ σ`. -/
theorem continuous_sirdIncidence (κ : ℝ) {ϱ σ : ℝ} (hϱ : 0 ≤ ϱ) (hσ : 0 ≤ σ) :
    Continuous (sirdIncidence κ ϱ σ) := by
  have hc : Continuous (fun i : ℝ ↦ max 0 (min i 1)) :=
    continuous_const.max (continuous_id.min continuous_const)
  exact (continuous_const.mul (hc.rpow_const fun _ ↦ Or.inr hϱ)).mul
    ((continuous_const.sub hc).rpow_const fun _ ↦ Or.inr hσ)

private lemma hasDerivAt_sirdIncidence_Ioo (κ ϱ σ : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (sirdIncidence κ ϱ σ)
      (κ * (ϱ * x ^ (ϱ - 1) * (1 - x) ^ σ - σ * x ^ ϱ * (1 - x) ^ (σ - 1))) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hd1 : HasDerivAt (fun r : ℝ ↦ κ * r ^ ϱ) (κ * (ϱ * x ^ (ϱ - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).const_mul κ
  have hd2 : HasDerivAt (fun r : ℝ ↦ (1 - r) ^ σ) (-σ * (1 - x) ^ (σ - 1)) x := by
    have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    exact ((Real.hasDerivAt_rpow_const (p := σ) (Or.inl h1x.ne')).comp x hsub).congr_deriv (by ring)
  have hprod := (hd1.mul hd2).congr_deriv
    (show κ * (ϱ * x ^ (ϱ - 1)) * (1 - x) ^ σ + κ * x ^ ϱ * (-σ * (1 - x) ^ (σ - 1)) =
      κ * (ϱ * x ^ (ϱ - 1) * (1 - x) ^ σ - σ * x ^ ϱ * (1 - x) ^ (σ - 1)) by ring)
  have hev : sirdIncidence κ ϱ σ =ᶠ[𝓝 x] fun r ↦ (κ * r ^ ϱ) * (1 - r) ^ σ := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with r hr
    exact sirdIncidence_of_mem_Icc κ ϱ σ ⟨hr.1.le, hr.2.le⟩
  exact hprod.congr_of_eventuallyEq hev

/-- **Psychological threshold monotonicity**: for `0 < κ`, `1 ≤ ϱ`, and `0 < σ`, `sirdIncidence`
is monotone nondecreasing on `[0, ϱ / (ϱ + σ)]` and monotone nonincreasing on
`[ϱ / (ϱ + σ), 1]`. -/
theorem monotoneOn_and_antitoneOn_sirdIncidence {κ ϱ σ : ℝ}
    (hκ : 0 < κ) (hϱ : 1 ≤ ϱ) (hσ : 0 < σ) :
    MonotoneOn (sirdIncidence κ ϱ σ) (Icc 0 (ϱ / (ϱ + σ))) ∧
      AntitoneOn (sirdIncidence κ ϱ σ) (Icc (ϱ / (ϱ + σ)) 1) := by
  have hϱ0 : 0 < ϱ := lt_of_lt_of_le zero_lt_one hϱ
  have hsum : 0 < ϱ + σ := add_pos hϱ0 hσ
  set iStar := ϱ / (ϱ + σ)
  have hiStar_pos : 0 < iStar := div_pos hϱ0 hsum
  have hiStar_lt : iStar < 1 := (div_lt_one hsum).mpr (by linarith)
  have hcont : ContinuousOn (sirdIncidence κ ϱ σ) (Icc 0 1) :=
    (continuous_sirdIncidence κ hϱ0.le hσ.le).continuousOn
  let g' : ℝ → ℝ := fun x ↦ κ * (ϱ * x ^ (ϱ - 1) * (1 - x) ^ σ - σ * x ^ ϱ * (1 - x) ^ (σ - 1))
  have hderiv_fac : ∀ x ∈ Ioo 0 1,
      g' x = κ * x ^ (ϱ - 1) * (1 - x) ^ (σ - 1) * (ϱ - (ϱ + σ) * x) := fun x hx ↦ by
    have hx_pow : x ^ ϱ = x ^ (ϱ - 1) * x := by
      have h1 := Real.rpow_add hx.1 (ϱ - 1) 1; rwa [sub_add_cancel, Real.rpow_one] at h1
    have h1x_pow : (1 - x) ^ σ = (1 - x) ^ (σ - 1) * (1 - x) := by
      have h1 := Real.rpow_add (sub_pos.mpr hx.2) (σ - 1) 1
      rwa [sub_add_cancel, Real.rpow_one] at h1
    dsimp only [g']; rw [hx_pow, h1x_pow]; ring
  refine ⟨?_, ?_⟩
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc 0 iStar)
      (hcont.mono (Icc_subset_Icc_right hiStar_lt.le)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      exact (hasDerivAt_sirdIncidence_Ioo κ ϱ σ ⟨hx.1, hx.2.trans hiStar_lt⟩).hasDerivWithinAt
    · rw [interior_Icc] at hx
      have hxIoo : x ∈ Ioo 0 1 := ⟨hx.1, hx.2.trans hiStar_lt⟩
      rw [hderiv_fac x hxIoo]
      have hlt : x * (ϱ + σ) < ϱ := (lt_div_iff₀ hsum).mp hx.2
      exact mul_nonneg (mul_nonneg (mul_nonneg hκ.le (Real.rpow_nonneg hxIoo.1.le _))
        (Real.rpow_nonneg (sub_pos.mpr hxIoo.2).le _)) (by linarith)
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Icc iStar 1)
      (hcont.mono (Icc_subset_Icc_left hiStar_pos.le)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      exact (hasDerivAt_sirdIncidence_Ioo κ ϱ σ ⟨hiStar_pos.trans hx.1, hx.2⟩).hasDerivWithinAt
    · rw [interior_Icc] at hx
      have hxIoo : x ∈ Ioo 0 1 := ⟨hiStar_pos.trans hx.1, hx.2⟩
      rw [hderiv_fac x hxIoo]
      have hgt : ϱ < x * (ϱ + σ) := (div_lt_iff₀ hsum).mp hx.1
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hκ.le
        (Real.rpow_nonneg hxIoo.1.le _)) (Real.rpow_nonneg (sub_pos.mpr hxIoo.2).le _))
        (by linarith)

/-- **Peak incidence at `i* = ϱ / (ϱ + σ)`**: for `0 < κ`, `1 ≤ ϱ`, and `0 < σ`, `sirdIncidence`
attains its maximum over `[0, 1]` at the psychological threshold `ϱ / (ϱ + σ)`. -/
theorem sirdIncidence_le_at_threshold {κ ϱ σ : ℝ} (hκ : 0 < κ) (hϱ : 1 ≤ ϱ) (hσ : 0 < σ)
    {i : ℝ} (hi : i ∈ Icc 0 1) :
    sirdIncidence κ ϱ σ i ≤ sirdIncidence κ ϱ σ (ϱ / (ϱ + σ)) := by
  obtain ⟨hmono, hanti⟩ := monotoneOn_and_antitoneOn_sirdIncidence hκ hϱ hσ
  have hsum : 0 < ϱ + σ := by linarith
  have hiStar0 : 0 ≤ ϱ / (ϱ + σ) := div_nonneg (by linarith) hsum.le
  have hiStar1 : ϱ / (ϱ + σ) ≤ 1 := (div_le_one hsum).mpr (by linarith)
  rcases le_total i (ϱ / (ϱ + σ)) with hle | hge
  · exact hmono ⟨hi.1, hle⟩ ⟨hiStar0, le_rfl⟩ hle
  · exact hanti ⟨le_rfl, hiStar1⟩ ⟨hge, hi.2⟩ hge

private lemma abs_sub_le_of_abs_deriv_le_Ioo {g g' : ℝ → ℝ} {a b C : ℝ}
    (hg_cont : ContinuousOn g (Icc a b))
    (hg_d : ∀ r ∈ Ioo a b, HasDerivAt g (g' r) r)
    (hg_bdd : ∀ r ∈ Ioo a b, |g' r| ≤ C) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ C * |x - y| := by
  have hm_sub : MonotoneOn (fun r ↦ C * r - g r) (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun r ↦ C - g' r) (convex_Icc a b)
      ((continuous_const.mul continuous_id).continuousOn.sub hg_cont)
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        exact (((hasDerivAt_id r).const_mul C).congr_deriv (mul_one C) |>.sub
          (hg_d r hr)).hasDerivWithinAt)
      (fun r hr ↦ by rw [interior_Icc] at hr; linarith [(abs_le.mp (hg_bdd r hr)).2])
  have hm_add : MonotoneOn (fun r ↦ C * r + g r) (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun r ↦ C + g' r) (convex_Icc a b)
      ((continuous_const.mul continuous_id).continuousOn.add hg_cont)
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        exact (((hasDerivAt_id r).const_mul C).congr_deriv (mul_one C) |>.add
          (hg_d r hr)).hasDerivWithinAt)
      (fun r hr ↦ by rw [interior_Icc] at hr; linarith [(abs_le.mp (hg_bdd r hr)).1])
  have hord : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → |g v - g u| ≤ C * (v - u) :=
    fun u hu v hv huv ↦ abs_le.mpr
      ⟨by have h2 := hm_add hu hv huv; dsimp only at h2; linarith,
       by have h1 := hm_sub hu hv huv; dsimp only at h1; linarith⟩
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hord x hx y hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hord y hy x hx hyx

/-- **Global Lipschitz regularity when `σ = 0` or `1 ≤ σ`**: for `1 ≤ ϱ` and `(σ = 0 ∨ 1 ≤ σ)`,
`sirdIncidence κ ϱ σ` is globally Lipschitz on `ℝ` with constant `|κ| * (ϱ + σ)`. -/
theorem lipschitzWith_sirdIncidence (κ : ℝ) {ϱ σ : ℝ} (hϱ : 1 ≤ ϱ) (hσ : σ = 0 ∨ 1 ≤ σ) :
    LipschitzWith (|κ| * (ϱ + σ)).toNNReal (sirdIncidence κ ϱ σ) := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | h1 <;> linarith
  set C : ℝ := |κ| * (ϱ + σ)
  have hC0 : 0 ≤ C := mul_nonneg (abs_nonneg κ) (by linarith)
  have hIcc := abs_sub_le_of_abs_deriv_le_Ioo (a := 0) (b := 1) (C := C)
    (continuous_sirdIncidence κ (zero_le_one.trans hϱ) hσ0).continuousOn
    (fun r hr ↦ hasDerivAt_sirdIncidence_Ioo κ ϱ σ hr)
    fun r hr ↦ by
      rw [abs_mul]
      have hr1 : |r ^ (ϱ - 1)| ≤ 1 := by
        rw [abs_of_nonneg (Real.rpow_nonneg hr.1.le _)]
        exact Real.rpow_le_one hr.1.le hr.2.le (by linarith)
      have h1rσ : |(1 - r) ^ σ| ≤ 1 := by
        rw [abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)]
        exact Real.rpow_le_one (sub_pos.mpr hr.2).le (by linarith [hr.1]) hσ0
      have ht1 : |ϱ * r ^ (ϱ - 1) * (1 - r) ^ σ| ≤ ϱ := by
        have hϱ0 := zero_le_one.trans hϱ
        rw [abs_mul, abs_mul, abs_of_nonneg hϱ0]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hr1 hϱ0) h1rσ
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have ht2 : |σ * r ^ ϱ * (1 - r) ^ (σ - 1)| ≤ σ := by
        rcases hσ with rfl | hσ1
        · simp
        · rw [abs_mul, abs_mul, abs_of_nonneg hσ0]
          have hrϱ : |r ^ ϱ| ≤ 1 := by
            rw [abs_of_nonneg (Real.rpow_nonneg hr.1.le _)]
            exact Real.rpow_le_one hr.1.le hr.2.le (zero_le_one.trans hϱ)
          have h1r1 : |(1 - r) ^ (σ - 1)| ≤ 1 := by
            rw [abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)]
            exact Real.rpow_le_one (sub_pos.mpr hr.2).le (by linarith [hr.1]) (by linarith)
          exact (mul_le_mul (mul_le_mul_of_nonneg_left hrϱ hσ0) h1r1 (abs_nonneg _)
            (by positivity)).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ht1 ht2)) (abs_nonneg κ)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal C hC0, Real.dist_eq, Real.dist_eq]
  set cx := max 0 (min x 1); set cy := max 0 (min y 1)
  have hcx : cx ∈ Icc 0 1 := ⟨clamp_nonneg 1 x, clamp_le zero_le_one x⟩
  have hcy : cy ∈ Icc 0 1 := ⟨clamp_nonneg 1 y, clamp_le zero_le_one y⟩
  rw [show sirdIncidence κ ϱ σ x = sirdIncidence κ ϱ σ cx by
      rw [sirdIncidence_def, sirdIncidence_of_mem_Icc κ ϱ σ hcx],
    show sirdIncidence κ ϱ σ y = sirdIncidence κ ϱ σ cy by
      rw [sirdIncidence_def, sirdIncidence_of_mem_Icc κ ϱ σ hcy]]
  exact (hIcc cx hcx cy hcy).trans (mul_le_mul_of_nonneg_left (abs_clamp_sub_le 1 x y) hC0)

/-- **Lipschitz regularity away from `i = 1` for arbitrary `σ ≥ 0`**: for any `dMin ∈ (0, 1)`,
`1 ≤ ϱ`, and `0 ≤ σ` (including Table 3's `σ = 1/2`),
`i ↦ sirdIncidence κ ϱ σ (clamp_{[0, 1 - dMin]}(i))` is globally Lipschitz on `ℝ`. -/
theorem lipschitzWith_sirdIncidence_clamped (κ : ℝ) {ϱ σ dMin : ℝ}
    (hϱ : 1 ≤ ϱ) (hσ : 0 ≤ σ) (hd0 : 0 < dMin) (hd1 : dMin < 1) :
    LipschitzWith (|κ| * (ϱ + σ * max 1 (dMin ^ (σ - 1)))).toNNReal
      (fun i ↦ sirdIncidence κ ϱ σ (max 0 (min i (1 - dMin)))) := by
  set Mexp : ℝ := max 1 (dMin ^ (σ - 1))
  set C : ℝ := |κ| * (ϱ + σ * Mexp)
  have hMexp : 0 ≤ Mexp := le_max_of_le_left zero_le_one
  have hC0 : 0 ≤ C := mul_nonneg (abs_nonneg κ) (by positivity)
  have hu0 : 0 ≤ 1 - dMin := by linarith
  have hIcc := abs_sub_le_of_abs_deriv_le_Ioo (a := 0) (b := 1 - dMin) (C := C)
    (continuous_sirdIncidence κ (zero_le_one.trans hϱ) hσ).continuousOn
    (fun r hr ↦ hasDerivAt_sirdIncidence_Ioo κ ϱ σ ⟨hr.1, by linarith [hr.2]⟩)
    fun r hr ↦ by
      have hr1_lt : r < 1 := by linarith [hr.2]
      rw [abs_mul]
      have hr1 : |r ^ (ϱ - 1)| ≤ 1 := by
        rw [abs_of_nonneg (Real.rpow_nonneg hr.1.le _)]
        exact Real.rpow_le_one hr.1.le hr1_lt.le (by linarith)
      have h1rσ : |(1 - r) ^ σ| ≤ 1 := by
        rw [abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hr1_lt).le _)]
        exact Real.rpow_le_one (sub_pos.mpr hr1_lt).le (by linarith [hr.1]) hσ
      have ht1 : |ϱ * r ^ (ϱ - 1) * (1 - r) ^ σ| ≤ ϱ := by
        have hϱ0 := zero_le_one.trans hϱ
        rw [abs_mul, abs_mul, abs_of_nonneg hϱ0]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hr1 hϱ0) h1rσ
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hrϱ : |r ^ ϱ| ≤ 1 := by
        rw [abs_of_nonneg (Real.rpow_nonneg hr.1.le _)]
        exact Real.rpow_le_one hr.1.le hr1_lt.le (zero_le_one.trans hϱ)
      have h1r_m1 : |(1 - r) ^ (σ - 1)| ≤ Mexp := by
        rw [abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hr1_lt).le _)]
        rcases le_or_gt 1 σ with hge1 | hlt1
        · exact (Real.rpow_le_one (sub_pos.mpr hr1_lt).le (by linarith [hr.1])
            (by linarith)).trans (le_max_left _ _)
        · have hinv : (1 - r) ^ (σ - 1) ≤ dMin ^ (σ - 1) := by
            rw [show σ - 1 = -(1 - σ) by ring, Real.rpow_neg (sub_pos.mpr hr1_lt).le,
              Real.rpow_neg hd0.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hd0 _)
              (Real.rpow_le_rpow hd0.le (by linarith [hr.2]) (by linarith))
          exact hinv.trans (le_max_right _ _)
      have ht2 : |σ * r ^ ϱ * (1 - r) ^ (σ - 1)| ≤ σ * Mexp := by
        rw [abs_mul, abs_mul, abs_of_nonneg hσ]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hrϱ hσ) h1r_m1 (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ht1 ht2)) (abs_nonneg κ)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal C hC0, Real.dist_eq, Real.dist_eq]
  exact (hIcc _ ⟨clamp_nonneg _ x, clamp_le hu0 x⟩ _ ⟨clamp_nonneg _ y, clamp_le hu0 y⟩).trans
    (mul_le_mul_of_nonneg_left (abs_clamp_sub_le (1 - dMin) x y) hC0)

private lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have hwlog : ∀ u v : ℝ, 0 ≤ v → v ≤ u → Real.sqrt u - Real.sqrt v ≤ Real.sqrt (u - v) := by
    intro u v hv hvu
    have hsub : 0 ≤ Real.sqrt u - Real.sqrt v := sub_nonneg.mpr (Real.sqrt_le_sqrt hvu)
    rw [← sq_le_sq₀ hsub (Real.sqrt_nonneg _), Real.sq_sqrt (sub_nonneg.mpr hvu)]
    nlinarith [mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hvu) (Real.sqrt_nonneg v),
      Real.mul_self_sqrt (hv.trans hvu), Real.mul_self_sqrt hv]
  rcases le_total b a with hba | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hwlog a b hb hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hab)),
      abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hwlog b a ha hab

/-- **`1/2`-Hölder regularity for `σ = 1/2`** (Remark 3.1, line 432): for `1 ≤ ϱ`,
`sirdIncidence κ ϱ (1 / 2)` is globally `1/2`-Hölder continuous on `ℝ`. -/
theorem holderWith_half_sirdIncidence_sqrt (κ : ℝ) {ϱ : ℝ} (hϱ : 1 ≤ ϱ) :
    HolderWith (|κ| * (ϱ + 1)).toNNReal (1 / 2 : ℝ≥0) (sirdIncidence κ ϱ (1 / 2)) := by
  set C : ℝ := |κ| * (ϱ + 1)
  have hC0 : 0 ≤ C := mul_nonneg (abs_nonneg κ) (by linarith)
  have hlip0 := lipschitzWith_sirdIncidence 1 hϱ (Or.inl rfl)
  intro x y
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ (1 / 2 : ℝ≥0).coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul,
    NNReal.coe_rpow, coe_nndist, coe_nndist, Real.coe_toNNReal C hC0, Real.dist_eq,
    Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ← Real.sqrt_eq_rpow]
  set cx := max 0 (min x 1); set cy := max 0 (min y 1)
  have hcx0 := clamp_nonneg 1 x; have hcx1 := clamp_le zero_le_one x
  have hcy0 := clamp_nonneg 1 y; have hcy1 := clamp_le zero_le_one y
  have h1cx : 0 ≤ 1 - cx := sub_nonneg.mpr hcx1; have h1cy : 0 ≤ 1 - cy := sub_nonneg.mpr hcy1
  have hdiff_le1 : |cx - cy| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hdiff_xy : |cx - cy| ≤ |x - y| := abs_clamp_sub_le 1 x y
  have hpow_lip : |cx ^ ϱ - cy ^ ϱ| ≤ ϱ * |cx - cy| := by
    have h1 := hlip0.dist_le_mul cx cy
    rw [Real.dist_eq, Real.dist_eq, sirdIncidence_of_mem_Icc 1 ϱ 0 ⟨hcx0, hcx1⟩,
      sirdIncidence_of_mem_Icc 1 ϱ 0 ⟨hcy0, hcy1⟩] at h1
    simpa [Real.coe_toNNReal ϱ (zero_le_one.trans hϱ)] using h1
  have hle_sqrt : |cx - cy| ≤ Real.sqrt |cx - cy| := by
    have ha0 := abs_nonneg (cx - cy)
    rw [← sq_le_sq₀ ha0 (Real.sqrt_nonneg _), Real.sq_sqrt ha0]; nlinarith
  have hsqrt_diff : |(1 - cx) ^ (1 / 2 : ℝ) - (1 - cy) ^ (1 / 2 : ℝ)| ≤ Real.sqrt |cx - cy| := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    simpa only [show (1 - cx) - (1 - cy) = -(cx - cy) by ring, abs_neg] using
      abs_sqrt_sub_sqrt_le h1cx h1cy
  rw [sirdIncidence_def, sirdIncidence_def,
    show κ * cx ^ ϱ * (1 - cx) ^ (1 / 2 : ℝ) - κ * cy ^ ϱ * (1 - cy) ^ (1 / 2 : ℝ) =
      κ * ((cx ^ ϱ - cy ^ ϱ) * (1 - cx) ^ (1 / 2 : ℝ) +
        cy ^ ϱ * ((1 - cx) ^ (1 / 2 : ℝ) - (1 - cy) ^ (1 / 2 : ℝ))) by ring, abs_mul]
  have hb1 : |(1 - cx) ^ (1 / 2 : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg h1cx _)]
    exact Real.rpow_le_one h1cx (by linarith) (by norm_num)
  have hb2 : |cy ^ ϱ| ≤ 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg hcy0 _)]
    exact Real.rpow_le_one hcy0 hcy1 (zero_le_one.trans hϱ)
  have ht1 : |(cx ^ ϱ - cy ^ ϱ) * (1 - cx) ^ (1 / 2 : ℝ)| ≤ ϱ * Real.sqrt |cx - cy| := by
    rw [abs_mul]
    calc |cx ^ ϱ - cy ^ ϱ| * |(1 - cx) ^ (1 / 2 : ℝ)|
        ≤ (ϱ * |cx - cy|) * 1 := mul_le_mul hpow_lip hb1 (abs_nonneg _) (by positivity)
      _ ≤ ϱ * Real.sqrt |cx - cy| := by
          have hm := mul_le_mul_of_nonneg_left hle_sqrt (zero_le_one.trans hϱ); linarith
  have ht2 : |cy ^ ϱ * ((1 - cx) ^ (1 / 2 : ℝ) - (1 - cy) ^ (1 / 2 : ℝ))| ≤
      Real.sqrt |cx - cy| := by
    rw [abs_mul]; exact (mul_le_mul hb2 hsqrt_diff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hsum_le : |(cx ^ ϱ - cy ^ ϱ) * (1 - cx) ^ (1 / 2 : ℝ) +
      cy ^ ϱ * ((1 - cx) ^ (1 / 2 : ℝ) - (1 - cy) ^ (1 / 2 : ℝ))| ≤
      (ϱ + 1) * Real.sqrt |x - y| := by
    have htri := (abs_add_le _ _).trans (add_le_add ht1 ht2)
    have hmon := Real.sqrt_le_sqrt hdiff_xy; nlinarith
  exact (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg κ)).trans_eq (by ring)

/-- **Non-Lipschitz sharpness at `i = 1` for `σ = 1/2`**: for any `κ ≠ 0` and `1 ≤ ϱ` (including
Table 3's `κ = 32 / 100, ϱ = 1`), `sirdIncidence κ ϱ (1 / 2)` is not Lipschitz on `[0, 1]` (and
therefore not globally Lipschitz on `ℝ`). -/
theorem erratum_sec4_sird_sqrt_not_lipschitz_at_one {κ ϱ : ℝ} (hκ : κ ≠ 0) (hϱ : 1 ≤ ϱ) :
    (¬ ∃ L : ℝ≥0, LipschitzOnWith L (sirdIncidence κ ϱ (1 / 2)) (Icc 0 1)) ∧
      (¬ ∃ L : ℝ≥0, LipschitzWith L (sirdIncidence κ ϱ (1 / 2))) := by
  have hnot_on : ¬ ∃ L : ℝ≥0, LipschitzOnWith L (sirdIncidence κ ϱ (1 / 2)) (Icc 0 1) := by
    rintro ⟨L, hL⟩
    set c₀ : ℝ := |κ| * (1 / 2 : ℝ) ^ ϱ
    have hc₀_pos : 0 < c₀ := mul_pos (abs_pos.mpr hκ) (Real.rpow_pos_of_pos (by norm_num) ϱ)
    set s : ℝ := min (1 / 2) (c₀ / (2 * ((L : ℝ) + 1)))
    have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hc₀_pos (by positivity))
    have hs_le : s ≤ 1 / 2 := min_le_left _ _
    set δ : ℝ := s ^ 2
    have hδ_pos : 0 < δ := sq_pos_of_pos hs_pos
    have hδ_le : δ ≤ 1 / 4 := by nlinarith
    have hx_mem : 1 - δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hdist := hL.dist_le_mul (1 - δ) hx_mem 1 h1_mem
    rw [Real.dist_eq, Real.dist_eq, sirdIncidence_eq_zero_of_one_le κ ϱ (by norm_num) le_rfl,
      sub_zero, sirdIncidence_of_mem_Icc κ ϱ (1 / 2) hx_mem,
      show 1 - (1 - δ) = δ by ring, show (1 - δ) - 1 = -δ by ring, abs_neg,
      abs_of_pos hδ_pos, ← Real.sqrt_eq_rpow] at hdist
    have hsqrt_δ : Real.sqrt δ = s := Real.sqrt_sq hs_pos.le
    rw [hsqrt_δ, abs_mul, abs_mul, abs_of_pos hs_pos,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) ϱ)] at hdist
    have hpow_ge : (1 / 2 : ℝ) ^ ϱ ≤ (1 - δ) ^ ϱ :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)
    have hlow : c₀ * s ≤ |κ| * (1 - δ) ^ ϱ * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ge (abs_nonneg κ)) hs_pos.le
    have hcancel : c₀ ≤ (L : ℝ) * s := by
      have h1 : c₀ * s ≤ ((L : ℝ) * s) * s := by
        calc c₀ * s ≤ |κ| * (1 - δ) ^ ϱ * s := hlow
          _ ≤ (L : ℝ) * δ := hdist
          _ = ((L : ℝ) * s) * s := by dsimp [δ]; ring
      exact le_of_mul_le_mul_right h1 hs_pos
    have hs_lt : (L : ℝ) * s < c₀ := by
      have hs2 : s ≤ c₀ / (2 * ((L : ℝ) + 1)) := min_le_right _ _
      calc (L : ℝ) * s
          ≤ ((L : ℝ) + 1) * (c₀ / (2 * ((L : ℝ) + 1))) :=
            mul_le_mul (by linarith) hs2 hs_pos.le (by positivity)
        _ = c₀ / 2 := by field_simp
        _ < c₀ := half_lt_self hc₀_pos
    linarith
  exact ⟨hnot_on, fun ⟨L, hL⟩ ↦ hnot_on ⟨L, hL.lipschitzOnWith⟩⟩

end PsychologicalIncidence

/-! ### 3. Four-compartment SIRD PDS, NPI control modulation & prose erratum -/

section SIRDSystemAndModulation

/-- Four-compartment SIRD production matrix on `EuclideanSpace ℝ (Fin 4)` for state
`y = (s, i, r, d)`: `P_{0,2}(y) = ε * r`, `P_{1,0}(y) = g(i) * s`, `P_{2,1}(y) = γ * i`, and
`P_{3,1}(y) = δ * i`. -/
noncomputable def sirdRawP (κ ϱ σ γ δ ε : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun j k ↦
    if j = 0 ∧ k = 2 then ε * y 2
    else if j = 1 ∧ k = 0 then sirdIncidence κ ϱ σ (y 1) * y 0
    else if j = 2 ∧ k = 1 then γ * y 1
    else if j = 3 ∧ k = 1 then δ * y 1 else 0
theorem sirdRawP_def (κ ϱ σ γ δ ε : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    sirdRawP κ ϱ σ γ δ ε y = Matrix.of fun j k ↦
      if j = 0 ∧ k = 2 then ε * y 2
      else if j = 1 ∧ k = 0 then sirdIncidence κ ϱ σ (y 1) * y 0
      else if j = 2 ∧ k = 1 then γ * y 1
      else if j = 3 ∧ k = 1 then δ * y 1 else 0 := rfl

/-- Four-compartment SIRD destruction matrix `D(y) = P(y)ᵀ`. -/
noncomputable def sirdRawD (κ ϱ σ γ δ ε : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ := (sirdRawP κ ϱ σ γ δ ε y)ᵀ
theorem sirdRawD_def (κ ϱ σ γ δ ε : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    sirdRawD κ ϱ σ γ δ ε y = (sirdRawP κ ϱ σ γ δ ε y)ᵀ := rfl

/-- `sirdRawP` and `sirdRawD` satisfy `IsPDSRateSystem` on all of `ODE.nonnegOrthant (Fin 4)`. -/
theorem isPDSRateSystem_sirdRawP {κ ϱ σ γ δ ε : ℝ}
    (hκ : 0 ≤ κ) (hϱ : 0 ≤ ϱ) (hσ : 0 ≤ σ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    IsPDSRateSystem (sirdRawP κ ϱ σ γ δ ε) (sirdRawD κ ϱ σ γ δ ε) := by
  have hP_cont : Continuous (sirdRawP κ ϱ σ γ δ ε) := by
    refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
    have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
    have hg := (continuous_sirdIncidence κ hϱ hσ).comp hp1
    simp only [sirdRawP, Matrix.of_apply]; split_ifs <;> fun_prop
  have hD_cont : Continuous (sirdRawD κ ϱ σ γ δ ε) :=
    continuous_pi fun j ↦ continuous_pi fun k ↦
      (continuous_apply j).comp ((continuous_apply k).comp hP_cont)
  have hP_nn : ∀ y ∈ ODE.nonnegOrthant (Fin 4), (sirdRawP κ ϱ σ γ δ ε y).IsEntrywiseNonneg := by
    intro y hy; rw [Matrix.isEntrywiseNonneg_iff]; intro j k
    have hy0 := ODE.mem_nonnegOrthant_iff.mp hy 0; have hy1 := ODE.mem_nonnegOrthant_iff.mp hy 1
    have hy2 := ODE.mem_nonnegOrthant_iff.mp hy 2
    simp only [sirdRawP, Matrix.of_apply]
    split_ifs <;> [exact mul_nonneg hε hy2;
      exact mul_nonneg (sirdIncidence_nonneg hκ ϱ σ (y 1)) hy0;
      exact mul_nonneg hγ hy1; exact mul_nonneg hδ hy1; exact le_rfl]
  rw [isPDSRateSystem_iff]
  refine ⟨⟨fun y hy ↦ ⟨hP_nn y hy, (hP_nn y hy).transpose⟩,
      hP_cont.continuousOn, hD_cont.continuousOn⟩,
    fun _ _ ↦ by simp [sirdRawD],
    fun _ _ j ↦ by fin_cases j <;> simp [sirdRawP, sirdRawD], fun y _ j k hyk ↦ ?_⟩
  simp only [sirdRawP, Matrix.of_apply]; split_ifs with h1 h2 h3 h4
  · rw [h1.2] at hyk; simp [hyk]
  · rw [h2.2] at hyk; simp [hyk]
  · rw [h3.2] at hyk; simp [hyk]
  · rw [h4.2] at hyk; simp [hyk]
  · rfl

/-- Componentwise match between `pdsField (sirdRawP ...) (sirdRawD ...)` and the uncontrolled SIRD
differential system. -/
theorem pdsField_sirdRaw_eq (κ ϱ σ γ δ ε : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    let F := pdsField (sirdRawP κ ϱ σ γ δ ε) (sirdRawD κ ϱ σ γ δ ε) y
    F 0 = -sirdIncidence κ ϱ σ (y 1) * y 0 + ε * y 2 ∧
      F 1 = sirdIncidence κ ϱ σ (y 1) * y 0 - (γ + δ) * y 1 ∧
      F 2 = γ * y 1 - ε * y 2 ∧ F 3 = δ * y 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [pdsField_apply, Fin.sum_univ_four, sirdRawP, sirdRawD] <;> ring

/-- Compact NPI intervention control interval `A = {u ∈ ℝ¹ | 0 ≤ u 0 ∧ u 0 ≤ 1}`. -/
def npiControlSet : Set (EuclideanSpace ℝ (Fin 1)) := {u | 0 ≤ u 0 ∧ u 0 ≤ 1}
theorem npiControlSet_def : npiControlSet = {u | 0 ≤ u 0 ∧ u 0 ≤ 1} := rfl
@[simp, grind =] theorem mem_npiControlSet_iff {u : EuclideanSpace ℝ (Fin 1)} :
    u ∈ npiControlSet ↔ 0 ≤ u 0 ∧ u 0 ≤ 1 := Iff.rfl

/-- `npiControlSet` coincides with `ODE.boxCube (Fin 1) 0 1`. -/
theorem npiControlSet_eq_boxCube : npiControlSet = ODE.boxCube (Fin 1) 0 1 := by
  ext u; simp only [mem_npiControlSet_iff, ODE.mem_boxCube_iff]
  exact ⟨fun hu i ↦ by fin_cases i; exact hu, fun hu ↦ hu 0⟩

/-- Compactness of `npiControlSet`. -/
theorem isCompact_npiControlSet : IsCompact npiControlSet := by
  rw [npiControlSet_eq_boxCube]
  refine isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin 1) 0 1)
    (isBounded_iff_forall_norm_le.mpr ⟨1, fun u hu ↦ ?_⟩)
  rw [← sq_le_sq₀ (norm_nonneg u) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have hu0 := ODE.mem_boxCube_iff.mp hu 0; nlinarith

/-- Nonemptiness of `npiControlSet`. -/
theorem nonempty_npiControlSet : npiControlSet.Nonempty := ⟨0, le_rfl, zero_le_one⟩

/-- NPI production control modulation matrix `sirdPc u`, scaling transmission `(1, 0)` by `1 - u 0`
and preserving immunity loss `(0, 2)`, recovery `(2, 1)`, and mortality `(3, 1)` with weight `1`. -/
noncomputable def sirdPc (u : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun j k ↦
    if j = 1 ∧ k = 0 then 1 - u 0
    else if (j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 1) ∨ (j = 3 ∧ k = 1) then 1 else 0

theorem sirdPc_def (u : EuclideanSpace ℝ (Fin 1)) :
    sirdPc u = Matrix.of fun j k ↦
      if j = 1 ∧ k = 0 then 1 - u 0
      else if (j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 1) ∨ (j = 3 ∧ k = 1) then 1 else 0 := rfl

/-- NPI destruction control modulation matrix `sirdDc u = (sirdPc u)ᵀ`. -/
noncomputable def sirdDc (u : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 4) (Fin 4) ℝ := (sirdPc u)ᵀ

theorem sirdDc_def (u : EuclideanSpace ℝ (Fin 1)) : sirdDc u = (sirdPc u)ᵀ := rfl

/-- Continuity of `sirdPc` and `sirdDc`. -/
theorem continuous_sirdPc_and_sirdDc : Continuous sirdPc ∧ Continuous sirdDc := by
  have hPc : Continuous sirdPc := by
    refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    simp only [sirdPc, Matrix.of_apply]; split_ifs <;> fun_prop
  exact ⟨hPc, continuous_pi fun j ↦ continuous_pi fun k ↦
    (continuous_apply j).comp ((continuous_apply k).comp hPc)⟩

/-- Entrywise nonnegativity of `sirdPc u` for `u ∈ npiControlSet`. -/
theorem sirdPc_isEntrywiseNonneg {u : EuclideanSpace ℝ (Fin 1)} (hu : u ∈ npiControlSet) :
    (sirdPc u).IsEntrywiseNonneg := by
  rw [Matrix.isEntrywiseNonneg_iff]; intro j k; simp only [sirdPc, Matrix.of_apply]
  split_ifs <;> [linarith [hu.2]; exact zero_le_one; exact le_rfl]

/-- Exact componentwise match between `cpdsField (sirdRawP ...) (sirdRawD ...) sirdPc sirdDc` and
the NPI-controlled SIRD ODE system. -/
theorem cpdsField_sirdRaw_eq (κ ϱ σ γ δ ε : ℝ)
    (y : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 1)) :
    let F := cpdsField (sirdRawP κ ϱ σ γ δ ε) (sirdRawD κ ϱ σ γ δ ε) sirdPc sirdDc y u
    F 0 = (u 0 - 1) * sirdIncidence κ ϱ σ (y 1) * y 0 + ε * y 2 ∧
      F 1 = (1 - u 0) * sirdIncidence κ ϱ σ (y 1) * y 0 - (γ + δ) * y 1 ∧
      F 2 = γ * y 1 - ε * y 2 ∧ F 3 = δ * y 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [cpdsField_apply, Fin.sum_univ_four, sirdRawP, sirdRawD, sirdPc, sirdDc] <;> ring

/-- Literal single-entry modulation matrix from lines 806–809 (`Pc 1 0 = 1 - u 0` and `0`
elsewhere), used in `erratum_sec4_sird_literal_zero_Pc_drops_recovery_death`. -/
noncomputable def sirdLiteralZeroPc (u : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun j k ↦ if j = 1 ∧ k = 0 then 1 - u 0 else 0

theorem sirdLiteralZeroPc_def (u : EuclideanSpace ℝ (Fin 1)) :
    sirdLiteralZeroPc u = Matrix.of fun j k ↦ if j = 1 ∧ k = 0 then 1 - u 0 else 0 := rfl

/-- **Prose clarification (lines 806–809 vs Eq. (4.29))**: if `Pc` has all zero components except
`Pc 1 0 = 1 - u 0` (`sirdLiteralZeroPc`), then `(P ⊙ Pc - D ⊙ Dc) 𝟏` drops the immunity-loss,
recovery, and mortality transitions (`r' = 0` and `d' = 0`), contradicting `d' = δ * i` whenever
`δ * y 1 ≠ 0`. -/
theorem erratum_sec4_sird_literal_zero_Pc_drops_recovery_death
    (κ ϱ σ γ δ ε : ℝ) (y : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 1)) :
    let Flit := cpdsField (sirdRawP κ ϱ σ γ δ ε) (sirdRawD κ ϱ σ γ δ ε)
      sirdLiteralZeroPc (fun a ↦ (sirdLiteralZeroPc a)ᵀ) y u
    let Ftrue := cpdsField (sirdRawP κ ϱ σ γ δ ε) (sirdRawD κ ϱ σ γ δ ε) sirdPc sirdDc y u
    Flit 0 = (u 0 - 1) * sirdIncidence κ ϱ σ (y 1) * y 0 ∧
      Flit 1 = (1 - u 0) * sirdIncidence κ ϱ σ (y 1) * y 0 ∧
      Flit 2 = 0 ∧ Flit 3 = 0 ∧ (δ * y 1 ≠ 0 → Flit ≠ Ftrue) := by
  intro Flit Ftrue
  have h0 : Flit 0 = (u 0 - 1) * sirdIncidence κ ϱ σ (y 1) * y 0 := by
    simp [Flit, cpdsField_apply, sirdRawP, sirdRawD, sirdLiteralZeroPc, Function.swap]; ring
  have h1 : Flit 1 = (1 - u 0) * sirdIncidence κ ϱ σ (y 1) * y 0 := by
    simp [Flit, cpdsField_apply, sirdRawP, sirdRawD, sirdLiteralZeroPc, Function.swap]; ring
  have h2 : Flit 2 = 0 := by
    simp [Flit, cpdsField_apply, sirdRawP, sirdRawD, sirdLiteralZeroPc, Function.swap]
  have h3 : Flit 3 = 0 := by
    simp [Flit, cpdsField_apply, sirdRawP, sirdRawD, sirdLiteralZeroPc, Function.swap]
  refine ⟨h0, h1, h2, h3, fun hne heq ↦ hne ?_⟩
  have ht3 := (cpdsField_sirdRaw_eq κ ϱ σ γ δ ε y u).2.2.2
  have hcon := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) heq
  dsimp only [Ftrue] at hcon; rw [h3, ht3] at hcon; exact hcon.symm

end SIRDSystemAndModulation

/-! ### 4. Clamped globally Lipschitz SIRD CPDS and deceased-fraction lower bound -/

section ClampedSIRD

/-- Physically clamped SIRD production matrix on `EuclideanSpace ℝ (Fin 4)`, clamping compartment
linear factors to `[0, M]` and clamping `i` inside `sirdIncidence` to `[0, 1 - dMin]`. -/
noncomputable def sirdP (κ ϱ σ γ δ ε M dMin : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let sCl := max 0 (min (y 0) M); let iCl := max 0 (min (y 1) M)
  let rCl := max 0 (min (y 2) M); let iInc := max 0 (min (y 1) (1 - dMin))
  Matrix.of fun j k ↦
    if j = 0 ∧ k = 2 then ε * rCl
    else if j = 1 ∧ k = 0 then sirdIncidence κ ϱ σ iInc * sCl
    else if j = 2 ∧ k = 1 then γ * iCl
    else if j = 3 ∧ k = 1 then δ * iCl else 0

theorem sirdP_def (κ ϱ σ γ δ ε M dMin : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    sirdP κ ϱ σ γ δ ε M dMin y = Matrix.of fun j k ↦
      if j = 0 ∧ k = 2 then ε * max 0 (min (y 2) M)
      else if j = 1 ∧ k = 0 then
        sirdIncidence κ ϱ σ (max 0 (min (y 1) (1 - dMin))) * max 0 (min (y 0) M)
      else if j = 2 ∧ k = 1 then γ * max 0 (min (y 1) M)
      else if j = 3 ∧ k = 1 then δ * max 0 (min (y 1) M) else 0 := rfl

/-- Physically clamped SIRD destruction matrix `D(y) = P(y)ᵀ`. -/
noncomputable def sirdD (κ ϱ σ γ δ ε M dMin : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ := (sirdP κ ϱ σ γ δ ε M dMin y)ᵀ

theorem sirdD_def (κ ϱ σ γ δ ε M dMin : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    sirdD κ ϱ σ γ δ ε M dMin y = (sirdP κ ϱ σ γ δ ε M dMin y)ᵀ := rfl

/-- On `{y ∈ ODE.boxCube (Fin 4) 0 M | y 1 ≤ 1 - dMin}`, `sirdP` and `sirdD` coincide identically
with `sirdRawP` and `sirdRawD`. -/
theorem sirdP_eq_raw {κ ϱ σ γ δ ε M dMin : ℝ} {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ ODE.boxCube (Fin 4) 0 M) (hi_le : y 1 ≤ 1 - dMin) :
    sirdP κ ϱ σ γ δ ε M dMin y = sirdRawP κ ϱ σ γ δ ε y ∧
      sirdD κ ϱ σ γ δ ε M dMin y = sirdRawD κ ϱ σ γ δ ε y := by
  have hy0 := ODE.mem_boxCube_iff.mp hy 0; have hy1 := ODE.mem_boxCube_iff.mp hy 1
  have hy2 := ODE.mem_boxCube_iff.mp hy 2
  have hs := clamp_of_mem hy0.1 hy0.2; have hi := clamp_of_mem hy1.1 hy1.2
  have hr := clamp_of_mem hy2.1 hy2.2; have hinc := clamp_of_mem hy1.1 hi_le
  have hP : sirdP κ ϱ σ γ δ ε M dMin y = sirdRawP κ ϱ σ γ δ ε y := by
    ext j k; simp [sirdP, sirdRawP, hs, hi, hr, hinc]
  exact ⟨hP, by rw [sirdD_def, sirdRawD_def, hP]⟩

/-- `sirdP` and `sirdD` satisfy `IsPDSRateSystem` on `ODE.nonnegOrthant (Fin 4)`. -/
theorem isPDSRateSystem_sirdP {κ ϱ σ γ δ ε : ℝ} (M dMin : ℝ)
    (hκ : 0 ≤ κ) (hϱ : 0 ≤ ϱ) (hσ : 0 ≤ σ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    IsPDSRateSystem (sirdP κ ϱ σ γ δ ε M dMin) (sirdD κ ϱ σ γ δ ε M dMin) := by
  have hP_cont : Continuous (sirdP κ ϱ σ γ δ ε M dMin) := by
    refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
    have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
    have hc1 : Continuous (fun y : EuclideanSpace ℝ (Fin 4) ↦ max 0 (min (y 1) (1 - dMin))) :=
      continuous_const.max (hp1.min continuous_const)
    have hg := (continuous_sirdIncidence κ hϱ hσ).comp hc1
    simp only [sirdP, Matrix.of_apply]; split_ifs <;> fun_prop
  have hD_cont : Continuous (sirdD κ ϱ σ γ δ ε M dMin) :=
    continuous_pi fun j ↦ continuous_pi fun k ↦
      (continuous_apply j).comp ((continuous_apply k).comp hP_cont)
  have hP_nn : ∀ y : EuclideanSpace ℝ (Fin 4), (sirdP κ ϱ σ γ δ ε M dMin y).IsEntrywiseNonneg := by
    intro y; rw [Matrix.isEntrywiseNonneg_iff]; intro j k; simp only [sirdP, Matrix.of_apply]
    split_ifs <;> [exact mul_nonneg hε (clamp_nonneg M (y 2));
      exact mul_nonneg (sirdIncidence_nonneg hκ ϱ σ _) (clamp_nonneg M (y 0));
      exact mul_nonneg hγ (clamp_nonneg M (y 1));
      exact mul_nonneg hδ (clamp_nonneg M (y 1)); exact le_rfl]
  rw [isPDSRateSystem_iff]
  refine ⟨⟨fun y _ ↦ ⟨hP_nn y, (hP_nn y).transpose⟩,
      hP_cont.continuousOn, hD_cont.continuousOn⟩,
    fun _ _ ↦ by simp [sirdD],
    fun _ _ j ↦ by fin_cases j <;> simp [sirdP, sirdD],
    fun y _ j k hyk ↦ ?_⟩
  simp only [sirdP, Matrix.of_apply]; split_ifs with h1 h2 h3 h4
  · rw [h1.2] at hyk; rw [hyk, clamp_zero, mul_zero]
  · rw [h2.2] at hyk; rw [hyk, clamp_zero, mul_zero]
  · rw [h3.2] at hyk; rw [hyk, clamp_zero, mul_zero]
  · rw [h4.2] at hyk; rw [hyk, clamp_zero, mul_zero]
  · rfl

private lemma lipschitzWith_sirdP_of_lip_inc {κ ϱ σ γ δ ε M dMin : ℝ} {Lg : ℝ≥0}
    (hκ : 0 ≤ κ) (hϱ : 0 ≤ ϱ) (hσ : 0 ≤ σ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hLg : LipschitzWith Lg (fun i ↦ sirdIncidence κ ϱ σ (max 0 (min i (1 - dMin))))) :
    ∃ LP : ℝ≥0, LipschitzWith LP (sirdP κ ϱ σ γ δ ε M dMin) ∧
      LipschitzWith LP (sirdD κ ϱ σ γ δ ε M dMin) := by
  set L : ℝ := max ε (max ((Lg : ℝ) * M + κ) (max γ δ))
  have hL0 : 0 ≤ L := le_max_of_le_left hε
  have hLP : LipschitzWith L.toNNReal (sirdP κ ϱ σ γ δ ε M dMin) := by
    refine LipschitzWith.of_dist_le_mul fun x z ↦ ?_
    rw [Real.coe_toNNReal L hL0, dist_eq_norm, dist_eq_norm,
      Matrix.norm_le_iff (mul_nonneg hL0 (norm_nonneg _))]
    intro j k
    have hx (m : Fin 4) : |x m - z m| ≤ ‖x - z‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - z) m
    simp only [sirdP, Matrix.sub_apply, Matrix.of_apply]; split_ifs
    · rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hε]
      exact (mul_le_mul_of_nonneg_left ((abs_clamp_sub_le M (x 2) (z 2)).trans (hx 2)) hε).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · rw [Real.norm_eq_abs]
      set gx := sirdIncidence κ ϱ σ (max 0 (min (x 1) (1 - dMin)))
      set gz := sirdIncidence κ ϱ σ (max 0 (min (z 1) (1 - dMin)))
      set sx := max 0 (min (x 0) M); set sz := max 0 (min (z 0) M)
      have hg_diff : |gx - gz| ≤ (Lg : ℝ) * ‖x - z‖ := by
        have h1 := hLg.dist_le_mul (x 1) (z 1); rw [Real.dist_eq, Real.dist_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (hx 1) Lg.2)
      have hs_diff : |sx - sz| ≤ ‖x - z‖ := (abs_clamp_sub_le M (x 0) (z 0)).trans (hx 0)
      have hgz : |gz| ≤ κ := by simpa only [abs_of_nonneg hκ] using abs_sirdIncidence_le κ hϱ hσ _
      have hsx : |sx| ≤ M := by rw [abs_of_nonneg (clamp_nonneg M (x 0))]; exact clamp_le hM (x 0)
      have hsplit : gx * sx - gz * sz = (gx - gz) * sx + gz * (sx - sz) := by ring
      have ht1 : |(gx - gz) * sx| ≤ (Lg : ℝ) * M * ‖x - z‖ := by
        rw [abs_mul]
        calc |gx - gz| * |sx| ≤ ((Lg : ℝ) * ‖x - z‖) * M :=
              mul_le_mul hg_diff hsx (abs_nonneg _) (by positivity)
          _ = (Lg : ℝ) * M * ‖x - z‖ := by ring
      have ht2 : |gz * (sx - sz)| ≤ κ * ‖x - z‖ := by
        rw [abs_mul]; exact mul_le_mul hgz hs_diff (abs_nonneg _) hκ
      have hsum : |gx * sx - gz * sz| ≤ ((Lg : ℝ) * M + κ) * ‖x - z‖ := by
        rw [hsplit]; linarith [abs_add_le ((gx - gz) * sx) (gz * (sx - sz))]
      exact hsum.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
    · rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hγ]
      exact (mul_le_mul_of_nonneg_left ((abs_clamp_sub_le M (x 1) (z 1)).trans (hx 1)) hγ).trans
        (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (norm_nonneg _))
    · rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hδ]
      exact (mul_le_mul_of_nonneg_left ((abs_clamp_sub_le M (x 1) (z 1)).trans (hx 1)) hδ).trans
        (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (norm_nonneg _))
    · simp only [sub_zero, norm_zero]; exact mul_nonneg hL0 (norm_nonneg _)
  refine ⟨L.toNNReal, hLP, LipschitzWith.of_dist_le_mul fun x z ↦ ?_⟩
  rw [dist_eq_norm, show sirdD κ ϱ σ γ δ ε M dMin x - sirdD κ ϱ σ γ δ ε M dMin z =
    (sirdP κ ϱ σ γ δ ε M dMin x - sirdP κ ϱ σ γ δ ε M dMin z)ᵀ by ext; simp [sirdD],
    Matrix.norm_transpose, ← dist_eq_norm]
  exact hLP.dist_le_mul x z

/-- Global Lipschitz continuity of `sirdP` and `sirdD` for any `σ ≥ 0` and `dMin ∈ (0, 1)`. -/
theorem lipschitzWith_sirdP_of_dMin_pos {κ ϱ σ γ δ ε M dMin : ℝ}
    (hκ : 0 ≤ κ) (hϱ : 1 ≤ ϱ) (hσ : 0 ≤ σ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hM : 0 ≤ M) (hd0 : 0 < dMin) (hd1 : dMin < 1) :
    ∃ LP : ℝ≥0, LipschitzWith LP (sirdP κ ϱ σ γ δ ε M dMin) ∧
      LipschitzWith LP (sirdD κ ϱ σ γ δ ε M dMin) :=
  lipschitzWith_sirdP_of_lip_inc hκ (zero_le_one.trans hϱ) hσ hγ hδ hε hM
    (lipschitzWith_sirdIncidence_clamped κ hϱ hσ hd0 hd1)

/-- Global Lipschitz continuity of `sirdP` and `sirdD` at `dMin = 0` when `1 ≤ ϱ` and
`(σ = 0 ∨ 1 ≤ σ)`. -/
theorem lipschitzWith_sirdP_of_smooth_exp {κ ϱ σ γ δ ε M : ℝ}
    (hκ : 0 ≤ κ) (hϱ : 1 ≤ ϱ) (hσ : σ = 0 ∨ 1 ≤ σ)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hM : 0 ≤ M) :
    ∃ LP : ℝ≥0, LipschitzWith LP (sirdP κ ϱ σ γ δ ε M 0) ∧
      LipschitzWith LP (sirdD κ ϱ σ γ δ ε M 0) := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | h1 <;> linarith
  have hlip := lipschitzWith_sirdIncidence κ hϱ hσ
  have hcomp : LipschitzWith (|κ| * (ϱ + σ)).toNNReal
      (fun i ↦ sirdIncidence κ ϱ σ (max 0 (min i (1 - 0)))) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ (hlip.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using abs_clamp_sub_le (1 - 0) a b)
        (NNReal.coe_nonneg _))
  exact lipschitzWith_sirdP_of_lip_inc hκ (zero_le_one.trans hϱ) hσ0 hγ hδ hε hM hcomp

/-- **Deceased-compartment monotonicity and exact unclamped trajectory equivalence**: for any
`y₀ ∈ ODE.massSimplex (Fin 4) 1` with `0 < dMin ≤ y₀ 3` (`dMin < 1`) and any admissible NPI
control `α ∈ Dynamics.admissibleControls npiControlSet`, every solution `y` of `sirdP` with `M = 1`
preserves `y t ∈ ODE.massSimplex (Fin 4) 1`, satisfies `dMin ≤ y₀ 3 ≤ y t 3` and
`y t 1 ≤ 1 - dMin` for all `t ≥ t₀`, and solves the exact unclamped SIRD CPDS `sirdRawP`. -/
theorem sird_deceased_ge_and_solves_raw {κ ϱ σ γ δ ε dMin t₀ : ℝ}
    (hκ : 0 ≤ κ) (hϱ : 1 ≤ ϱ) (hσ : 0 ≤ σ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hd0 : 0 < dMin) (hd1 : dMin < 1) (ht₀ : 0 ≤ t₀)
    {y₀ : EuclideanSpace ℝ (Fin 4)} (hy₀ : y₀ ∈ ODE.massSimplex (Fin 4) 1)
    (hy₀_d : dMin ≤ y₀ 3)
    {α : ℝ → EuclideanSpace ℝ (Fin 1)} (hα : α ∈ Dynamics.admissibleControls npiControlSet)
    {y : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hy : IsCPDSSolutionOn (sirdP κ ϱ σ γ δ ε 1 dMin) (sirdD κ ϱ σ γ δ ε 1 dMin)
      sirdPc sirdDc α t₀ y₀ y) :
    (∀ t ≥ t₀, y t ∈ ODE.massSimplex (Fin 4) 1 ∧ y₀ 3 ≤ y t 3 ∧ dMin ≤ y t 3 ∧
      y t 1 ≤ 1 - dMin ∧
      sirdP κ ϱ σ γ δ ε 1 dMin (y t) = sirdRawP κ ϱ σ γ δ ε (y t)) ∧
    IsCPDSSolutionOn (sirdRawP κ ϱ σ γ δ ε) (sirdRawD κ ϱ σ γ δ ε) sirdPc sirdDc α t₀ y₀ y := by
  let P := sirdP κ ϱ σ γ δ ε 1 dMin; let D := sirdD κ ϱ σ γ δ ε 1 dMin
  have hPDS := isPDSRateSystem_sirdP 1 dMin hκ (zero_le_one.trans hϱ) hσ hγ hδ hε
  obtain ⟨LP, hLP, hLD⟩ := lipschitzWith_sirdP_of_dMin_pos hκ hϱ hσ hγ hδ hε zero_le_one hd0 hd1
  have hA := isCompact_npiControlSet
  obtain ⟨hPc_c, hDc_c⟩ := continuous_sirdPc_and_sirdDc
  have hPc_nn : ∀ a ∈ npiControlSet, ∀ j k : Fin 4, j ≠ k → 0 ≤ sirdPc a j k :=
    fun _ ha j k _ ↦ (sirdPc_isEntrywiseNonneg ha).apply j k
  have htr : ∀ x ∈ ODE.nonnegOrthant (Fin 4), ∀ a ∈ npiControlSet,
      (P x * ((sirdPc a)ᵀ - sirdDc a)).trace = 0 := fun _ _ _ _ ↦ by simp [sirdDc]
  have hd_mono : ∀ t ≥ t₀, y₀ 3 ≤ y t 3 := fun t ht ↦ by
    have hd_ac := ac_coord_sird (hy.absolutelyContinuousOnInterval ht) 3
    have hd_nn : ∀ᵐ s ∂volume.restrict (Icc t₀ t), 0 ≤ deriv (fun r ↦ y r 3) s := by
      filter_upwards [hy.ae_hasDerivAt ht] with s hys
      rw [(hasDerivAt_coord_sird hys 3).deriv]
      have hval : cpdsField P D sirdPc sirdDc (y s) (α s) 3 = δ * max 0 (min (y s 1) 1) := by
        simp [P, D, cpdsField_apply, sirdP, sirdD, sirdPc, sirdDc]
      rw [hval]; exact mul_nonneg hδ (clamp_nonneg 1 (y s 1))
    have hdiff : 0 ≤ y t 3 - y t₀ 3 := by
      rw [← hd_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := t₀) (b := t)]
      exact intervalIntegral.integral_mono_ae_restrict ht intervalIntegrable_const
        hd_ac.intervalIntegrable_deriv hd_nn
    rw [hy.initial] at hdiff; linarith
  have hmain : ∀ t ≥ t₀, y t ∈ ODE.massSimplex (Fin 4) 1 ∧ y₀ 3 ≤ y t 3 ∧ dMin ≤ y t 3 ∧
      y t 1 ≤ 1 - dMin ∧ P (y t) = sirdRawP κ ϱ σ γ δ ε (y t) := fun t ht ↦ by
    have hsim := cpds_mem_massSimplex_of_trace_eq_zero hPDS hLP hLD hA
      hPc_c.continuousOn hDc_c.continuousOn hPc_nn htr ht₀ hy₀ hα hy ht
    have hd_ge := hd_mono t ht; have hdm : dMin ≤ y t 3 := hy₀_d.trans hd_ge
    obtain ⟨hnn, hsum1⟩ := ODE.mem_massSimplex_iff.mp hsim
    rw [Fin.sum_univ_four] at hsum1
    have hi_le : y t 1 ≤ 1 - dMin := by linarith [hnn 0, hnn 2]
    exact ⟨hsim, hd_ge, hdm, hi_le,
      (sirdP_eq_raw (ODE.massSimplex_subset_boxCube (Fin 4) 1 hsim) hi_le).1⟩
  refine ⟨hmain, isCPDSSolutionOn_iff.mpr ⟨hy.initial, fun T hT ↦
    ⟨hy.absolutelyContinuousOnInterval hT, ?_⟩⟩⟩
  filter_upwards [hy.ae_hasDerivAt hT, ae_restrict_mem measurableSet_Icc] with s hys hs
  obtain ⟨hsim, -, -, hi_le, _⟩ := hmain s hs.1
  obtain ⟨hP_eq, hD_eq⟩ := sirdP_eq_raw (κ := κ) (ϱ := ϱ) (σ := σ) (γ := γ) (δ := δ) (ε := ε)
    (ODE.massSimplex_subset_boxCube (Fin 4) 1 hsim) hi_le
  have hcf : cpdsField P D sirdPc sirdDc (y s) (α s) =
      cpdsField (sirdRawP κ ϱ σ γ δ ε) (sirdRawD κ ϱ σ γ δ ε) sirdPc sirdDc (y s) (α s) := by
    ext j; simp only [cpdsField_apply, P, D, hP_eq, hD_eq]
  rwa [hcf] at hys

end ClampedSIRD

/-! ### 5. Optimal control problem, Table 3 benchmark & Section 4.2.1 Euler-vs-MPE contrast -/

section OptimalControlAndTable3

/-- Clamped bounded SIRD running cost `ℓ(x, u, t) = w₁ * (u 0) ^ 2 + w₂ * clamp_{[0,1]}(x 1)`,
coinciding identically with `w₁ * (u 0) ^ 2 + w₂ * x 1` on `omegaZeroBox y₀` when
`totalMass y₀ ≤ 1`. -/
noncomputable def sirdRunningCost (w₁ w₂ : ℝ) :
    EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
  fun x u _ ↦ w₁ * (u 0) ^ 2 + w₂ * max 0 (min (x 1) 1)

theorem sirdRunningCost_def (w₁ w₂ : ℝ) :
    sirdRunningCost w₁ w₂ = fun x u _ ↦ w₁ * (u 0) ^ 2 + w₂ * max 0 (min (x 1) 1) := rfl

@[simp, grind =]
theorem sirdRunningCost_apply (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    sirdRunningCost w₁ w₂ x u t = w₁ * (u 0) ^ 2 + w₂ * max 0 (min (x 1) 1) := rfl

/-- On `[0, 1]`, `sirdRunningCost w₁ w₂ x u t = w₁ * (u 0) ^ 2 + w₂ * x 1`. -/
theorem sirdRunningCost_of_mem_Icc (w₁ w₂ : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx0 : 0 ≤ x 1) (hx1 : x 1 ≤ 1) (u : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    sirdRunningCost w₁ w₂ x u t = w₁ * (u 0) ^ 2 + w₂ * x 1 := by
  rw [sirdRunningCost_apply, clamp_of_mem hx0 hx1]

/-- Clamped bounded SIRD terminal cost `φ(x) = w₃ * clamp_{[0,1]}(x 3)`, coinciding identically
with `w₃ * x 3` whenever `x 3 ∈ [0, 1]`. -/
noncomputable def sirdTerminalCost (w₃ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  w₃ * max 0 (min (x 3) 1)

theorem sirdTerminalCost_def (w₃ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    sirdTerminalCost w₃ x = w₃ * max 0 (min (x 3) 1) := rfl

@[simp, grind =]
theorem sirdTerminalCost_apply (w₃ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    sirdTerminalCost w₃ x = w₃ * max 0 (min (x 3) 1) := rfl

/-- On `[0, 1]`, `sirdTerminalCost w₃ x = w₃ * x 3`. -/
theorem sirdTerminalCost_of_mem_Icc (w₃ : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx0 : 0 ≤ x 3) (hx1 : x 3 ≤ 1) :
    sirdTerminalCost w₃ x = w₃ * x 3 := by
  rw [sirdTerminalCost_apply, clamp_of_mem hx0 hx1]

private lemma uniformContinuousOn_and_bdd_sirdRunningCost (w₁ w₂ tf : ℝ) :
    UniformContinuousOn
        (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
          sirdRunningCost w₁ w₂ p.1 p.2.1 p.2.2)
        (univ ×ˢ npiControlSet ×ˢ Icc 0 tf) ∧
      ∃ Mℓ ≥ 0, ∀ z : EuclideanSpace ℝ (Fin 4),
        ∀ u ∈ npiControlSet, ∀ s ∈ Icc 0 tf, |sirdRunningCost w₁ w₂ z u s| ≤ Mℓ := by
  have hlip : LipschitzOnWith (2 * |w₁| + |w₂|).toNNReal
      (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
        sirdRunningCost w₁ w₂ p.1 p.2.1 p.2.2)
      (univ ×ˢ npiControlSet ×ˢ Icc 0 tf) := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, sirdRunningCost_apply,
      sirdRunningCost_apply]
    have hp1 : |p.1 1 - q.1 1| ≤ dist p q := by
      have h1 : |p.1 1 - q.1 1| ≤ ‖p.1 - q.1‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p.1 - q.1) 1
      exact h1.trans (dist_eq_norm p.1 q.1 ▸ le_max_left (dist p.1 q.1) (dist p.2 q.2))
    have hpu : |p.2.1 0 - q.2.1 0| ≤ dist p q := by
      have h1 : |p.2.1 0 - q.2.1 0| ≤ ‖p.2.1 - q.2.1‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p.2.1 - q.2.1) 0
      exact h1.trans ((dist_eq_norm p.2.1 q.2.1 ▸ le_max_left (dist p.2.1 q.2.1) (dist p.2.2 q.2.2))
        |>.trans (le_max_right (dist p.1 q.1) (dist p.2 q.2)))
    have hsum_u : |p.2.1 0 + q.2.1 0| ≤ 2 :=
      abs_le.mpr ⟨by linarith [hp.2.1.1, hq.2.1.1], by linarith [hp.2.1.2, hq.2.1.2]⟩
    have hsq_diff : |(p.2.1 0) ^ 2 - (q.2.1 0) ^ 2| ≤ 2 * dist p q := by
      rw [show (p.2.1 0) ^ 2 - (q.2.1 0) ^ 2 = (p.2.1 0 - q.2.1 0) * (p.2.1 0 + q.2.1 0) by ring,
        abs_mul]
      exact (mul_le_mul hpu hsum_u (abs_nonneg _) dist_nonneg).trans_eq (mul_comm _ _)
    have hcl_diff : |max 0 (min (p.1 1) 1) - max 0 (min (q.1 1) 1)| ≤ dist p q :=
      (abs_clamp_sub_le 1 (p.1 1) (q.1 1)).trans hp1
    rw [show w₁ * (p.2.1 0) ^ 2 + w₂ * max 0 (min (p.1 1) 1) -
        (w₁ * (q.2.1 0) ^ 2 + w₂ * max 0 (min (q.1 1) 1)) =
        w₁ * ((p.2.1 0) ^ 2 - (q.2.1 0) ^ 2) +
          w₂ * (max 0 (min (p.1 1) 1) - max 0 (min (q.1 1) 1)) by ring]
    have ht1 := mul_le_mul_of_nonneg_left hsq_diff (abs_nonneg w₁)
    have ht2 := mul_le_mul_of_nonneg_left hcl_diff (abs_nonneg w₂)
    have htri := abs_add_le (w₁ * ((p.2.1 0) ^ 2 - (q.2.1 0) ^ 2))
      (w₂ * (max 0 (min (p.1 1) 1) - max 0 (min (q.1 1) 1)))
    rw [abs_mul, abs_mul] at htri; linarith
  refine ⟨hlip.uniformContinuousOn, |w₁| + |w₂|, by positivity, fun z u hu _ _ ↦ ?_⟩
  rw [sirdRunningCost_apply]
  have hu_sq : |(u 0) ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hu.1, hu.2]
  have hz_cl : |max 0 (min (z 1) 1)| ≤ 1 := by
    rw [abs_of_nonneg (clamp_nonneg 1 (z 1))]; exact clamp_le zero_le_one (z 1)
  have htri := abs_add_le (w₁ * (u 0) ^ 2) (w₂ * max 0 (min (z 1) 1))
  rw [abs_mul, abs_mul] at htri
  linarith [mul_le_mul_of_nonneg_left hu_sq (abs_nonneg w₁),
    mul_le_mul_of_nonneg_left hz_cl (abs_nonneg w₂)]

private lemma lipschitz_and_bdd_sirdTerminalCost (w₃ : ℝ) :
    LipschitzWith (|w₃|).toNNReal (sirdTerminalCost w₃) ∧
      UniformContinuous (sirdTerminalCost w₃) ∧
      ∀ x : EuclideanSpace ℝ (Fin 4), |sirdTerminalCost w₃ x| ≤ |w₃| := by
  have hlip : LipschitzWith (|w₃|).toNNReal (sirdTerminalCost w₃) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal _ (abs_nonneg w₃), Real.dist_eq, dist_eq_norm,
      sirdTerminalCost_apply, sirdTerminalCost_apply, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_clamp_sub_le 1 (x 3) (y 3)).trans
      (by simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 3))
      (abs_nonneg w₃)
  refine ⟨hlip, hlip.uniformContinuous, fun x ↦ ?_⟩
  rw [sirdTerminalCost_apply, abs_mul, abs_of_nonneg (clamp_nonneg 1 (x 3))]
  exact (mul_le_mul_of_nonneg_left (clamp_le zero_le_one (x 3)) (abs_nonneg w₃)).trans_eq
    (mul_one _)

/-- Unclamped Bolza cost representation for the SIRD optimal control problem: along every
admissible NPI control `α ∈ Dynamics.admissibleControls npiControlSet` starting at
`y₀ ∈ ODE.massSimplex (Fin 4) 1` with `0 < dMin ≤ y₀ 3` (`dMin < 1`), `Dynamics.bolzaObjective`
coincides identically with `(∫ s in t₀..tf, (w₁ * (α s 0) ^ 2 + w₂ * y s 1)) + w₃ * y tf 3` where
`y` solves the exact unclamped SIRD CPDS. -/
theorem sirdBolzaObjective_eq_unclamped
    {κ ϱ σ γ δ ε dMin w₁ w₂ w₃ t₀ tf : ℝ}
    (hκ : 0 ≤ κ) (hϱ : 1 ≤ ϱ) (hσ : 0 ≤ σ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hd0 : 0 < dMin) (hd1 : dMin < 1) (ht₀ : 0 ≤ t₀) (htf : t₀ ≤ tf)
    {y₀ : EuclideanSpace ℝ (Fin 4)} (hy₀ : y₀ ∈ ODE.massSimplex (Fin 4) 1)
    (hy₀_d : dMin ≤ y₀ 3)
    {α : ℝ → EuclideanSpace ℝ (Fin 1)} (hα : α ∈ Dynamics.admissibleControls npiControlSet) :
    let F := cpdsField (sirdP κ ϱ σ γ δ ε 1 dMin) (sirdD κ ϱ σ γ δ ε 1 dMin) sirdPc sirdDc
    let y := Dynamics.controlledSol F α t₀ y₀
    IsCPDSSolutionOn (sirdRawP κ ϱ σ γ δ ε) (sirdRawD κ ϱ σ γ δ ε) sirdPc sirdDc α t₀ y₀ y ∧
      Dynamics.bolzaObjective F (sirdRunningCost w₁ w₂) (sirdTerminalCost w₃) tf y₀ t₀ α =
        (∫ s in t₀..tf, (w₁ * (α s 0) ^ 2 + w₂ * y s 1)) + w₃ * y tf 3 := by
  intro F y
  obtain ⟨LP, hLP, hLD⟩ := lipschitzWith_sirdP_of_dMin_pos hκ hϱ hσ hγ hδ hε zero_le_one hd0 hd1
  obtain ⟨hPc_c, hDc_c⟩ := continuous_sirdPc_and_sirdDc
  have hy_sol := isCPDSSolutionOn_controlledSol hLP hLD isCompact_npiControlSet
    hPc_c.continuousOn hDc_c.continuousOn ht₀ hα y₀
  obtain ⟨hinv, hraw⟩ := sird_deceased_ge_and_solves_raw hκ hϱ hσ hγ hδ hε hd0 hd1
    ht₀ hy₀ hy₀_d hα hy_sol
  refine ⟨hraw, ?_⟩
  rw [Dynamics.bolzaObjective_def]
  have hint_eq : (∫ s in t₀..tf, sirdRunningCost w₁ w₂ (y s) (α s) s) =
      ∫ s in t₀..tf, (w₁ * (α s 0) ^ 2 + w₂ * y s 1) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le htf] at hs; have hsim := (hinv s hs.1).1
    exact sirdRunningCost_of_mem_Icc w₁ w₂ ((ODE.mem_massSimplex_iff.mp hsim).1 1)
      (ODE.coord_le_of_mem_massSimplex hsim 1) (α s) s
  have hsim_tf := (hinv tf htf).1
  rw [hint_eq, sirdTerminalCost_of_mem_Icc w₃ ((ODE.mem_massSimplex_iff.mp hsim_tf).1 3)
    (ODE.coord_le_of_mem_massSimplex hsim_tf 3)]

/-- Table 3 initial population fractions `y₀ = (0.985, 0.007, 0.006, 0.002)`. -/
noncomputable def table3SirdInitial : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![985 / 1000, 7 / 1000, 6 / 1000, 2 / 1000]
theorem table3SirdInitial_def :
    table3SirdInitial = WithLp.toLp 2 ![985 / 1000, 7 / 1000, 6 / 1000, 2 / 1000] := rfl

@[simp, grind =] theorem totalMass_table3SirdInitial : totalMass table3SirdInitial = 1 := by
  simp [table3SirdInitial, totalMass_toLp, Fin.sum_univ_four]; norm_num

/-- `table3SirdInitial` belongs to `ODE.massSimplex (Fin 4) 1` with strictly positive
compartments. -/
theorem table3SirdInitial_mem_massSimplex :
    (∀ k : Fin 4, 0 < table3SirdInitial k) ∧
      table3SirdInitial ∈ ODE.massSimplex (Fin 4) 1 := by
  have hpos : ∀ k : Fin 4, 0 < table3SirdInitial k := fun k ↦ by
    fin_cases k <;> (change (0 : ℝ) < _; norm_num [table3SirdInitial])
  exact ⟨hpos, ODE.mem_massSimplex_iff.mpr ⟨fun k ↦ (hpos k).le, totalMass_table3SirdInitial⟩⟩

/-- Table 3 clamped SIRD production matrix (`κ = 0.32, ϱ = 1, σ = 0.5, γ = 0.12, δ = 0.0294,
ε = 0.0094, M = 1, dMin = 0.002`). -/
noncomputable def table3SirdP : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ :=
  sirdP (32 / 100) 1 (1 / 2) (12 / 100) (294 / 10000) (94 / 10000) 1 (2 / 1000)
theorem table3SirdP_def :
    table3SirdP = sirdP (32 / 100) 1 (1 / 2) (12 / 100) (294 / 10000) (94 / 10000) 1 (2 / 1000) :=
  rfl

/-- Table 3 clamped SIRD destruction matrix `D = Pᵀ`. -/
noncomputable def table3SirdD : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ :=
  sirdD (32 / 100) 1 (1 / 2) (12 / 100) (294 / 10000) (94 / 10000) 1 (2 / 1000)
theorem table3SirdD_def :
    table3SirdD = sirdD (32 / 100) 1 (1 / 2) (12 / 100) (294 / 10000) (94 / 10000) 1 (2 / 1000) :=
  rfl

/-- Table 3 running cost `ℓ(x, u) = 10⁻³ * u² + clamp_{[0,1]}(i)`. -/
noncomputable def table3SirdRunningCost :
    EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := sirdRunningCost (1 / 1000) 1
theorem table3SirdRunningCost_def : table3SirdRunningCost = sirdRunningCost (1 / 1000) 1 := rfl

/-- Table 3 terminal cost `φ(x) = 10⁴ * clamp_{[0,1]}(d)`. -/
noncomputable def table3SirdTerminalCost : EuclideanSpace ℝ (Fin 4) → ℝ := sirdTerminalCost 10000
theorem table3SirdTerminalCost_def : table3SirdTerminalCost = sirdTerminalCost 10000 := rfl

/-- **Joint intended-domain satisfaction for the Table 3 SIRD CPDS**: the Table 3 epidemic model
satisfies `totalMass table3SirdInitial = 1`, `IsPDSRateSystem`, global Lipschitz continuity,
strict CPDS positivity, population conservation (`totalMass (y t) = 1`), deceased lower bound
`d(t) ≥ 2 / 1000` and infected upper bound `i(t) ≤ 998 / 1000` along all admissible controls (so
every trajectory solves the exact unclamped `σ = 1/2` SIRD CPDS), Bellman's Dynamic Programming
Principle, and global HJB viscosity existence and uniqueness on `[0, 90] × ℝ⁴`. -/
theorem table3_sird_joint_satisfaction :
    let F := cpdsField table3SirdP table3SirdD sirdPc sirdDc
    let V := Dynamics.valueFunction F npiControlSet
      table3SirdRunningCost table3SirdTerminalCost 90
    totalMass table3SirdInitial = 1 ∧
      IsPDSRateSystem table3SirdP table3SirdD ∧
      (∃ LP : ℝ≥0, LipschitzWith LP table3SirdP ∧ LipschitzWith LP table3SirdD) ∧
      IsCompact npiControlSet ∧ npiControlSet.Nonempty ∧
      IsPositiveCPDS table3SirdP table3SirdD sirdPc sirdDc npiControlSet ∧
      IsConservativeCPDS table3SirdP table3SirdD sirdPc sirdDc npiControlSet ∧
      (∀ α ∈ Dynamics.admissibleControls npiControlSet,
        ∃ y : ℝ → EuclideanSpace ℝ (Fin 4),
          IsCPDSSolutionOn table3SirdP table3SirdD sirdPc sirdDc α 0 table3SirdInitial y ∧
          (∀ z, IsCPDSSolutionOn table3SirdP table3SirdD sirdPc sirdDc α 0 table3SirdInitial z →
            EqOn z y (Ici 0)) ∧
          IsCPDSSolutionOn
            (sirdRawP (32 / 100) 1 (1 / 2) (12 / 100) (294 / 10000) (94 / 10000))
            (sirdRawD (32 / 100) 1 (1 / 2) (12 / 100) (294 / 10000) (94 / 10000))
            sirdPc sirdDc α 0 table3SirdInitial y ∧
          (∀ t ≥ 0, (∀ k : Fin 4, 0 < y t k ∧ y t k < 1) ∧ totalMass (y t) = 1 ∧
            2 / 1000 ≤ y t 3 ∧ y t 1 ≤ 998 / 1000 ∧ y t ∈ omegaZeroBox table3SirdInitial)) ∧
      (∀ t τ, 0 ≤ t → t ≤ τ → τ ≤ 90 → ∀ x : EuclideanSpace ℝ (Fin 4),
        V x t = sInf ((fun α ↦
          (∫ s in t..τ, table3SirdRunningCost (Dynamics.controlledSol F α t x s) (α s) s) +
            V (Dynamics.controlledSol F α t x τ) τ) ''
          Dynamics.admissibleControls npiControlSet)) ∧
      Dynamics.IsBackwardHJSolutionOn
        (Dynamics.bellmanHamiltonian F npiControlSet table3SirdRunningCost)
        (Ioo 0 90) univ (fun t x ↦ V x t) ∧
      (∀ u : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ,
        ContinuousOn (Function.uncurry u) (Icc 0 90 ×ˢ univ) →
        (∃ Mu, ∀ t ∈ Icc 0 90, ∀ x, |u t x| ≤ Mu) →
        Dynamics.IsBackwardHJSolutionOn
          (Dynamics.bellmanHamiltonian F npiControlSet table3SirdRunningCost)
          (Ioo 0 90) univ u →
        (∀ x, u 90 x = table3SirdTerminalCost x) →
        ∀ t ∈ Icc 0 90, ∀ x, u t x = V x t) := by
  intro F V
  have hPDS := isPDSRateSystem_sirdP 1 (2 / 1000) (by norm_num : (0 : ℝ) ≤ 32 / 100)
    (zero_le_one : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 12 / 100)
    (by norm_num : (0 : ℝ) ≤ 294 / 10000) (by norm_num : (0 : ℝ) ≤ 94 / 10000)
  obtain ⟨LP, hLP, hLD⟩ := lipschitzWith_sirdP_of_dMin_pos
    (by norm_num : (0 : ℝ) ≤ 32 / 100) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 12 / 100) (by norm_num : (0 : ℝ) ≤ 294 / 10000)
    (by norm_num : (0 : ℝ) ≤ 94 / 10000) zero_le_one (by norm_num : (0 : ℝ) < 2 / 1000)
    (by norm_num)
  have hA := isCompact_npiControlSet; have hA_ne := nonempty_npiControlSet
  obtain ⟨hPc_c, hDc_c⟩ := continuous_sirdPc_and_sirdDc
  have hPc_on : ContinuousOn sirdPc npiControlSet := hPc_c.continuousOn
  have hDc_on : ContinuousOn sirdDc npiControlSet := hDc_c.continuousOn
  have hPc_nn : ∀ a ∈ npiControlSet, ∀ j k : Fin 4, j ≠ k → 0 ≤ sirdPc a j k :=
    fun _ ha j k _ ↦ (sirdPc_isEntrywiseNonneg ha).apply j k
  have hPcDc : ∀ a ∈ npiControlSet, sirdPc a = (sirdDc a)ᵀ := fun _ _ ↦ by simp [sirdDc]
  have htr : ∀ x ∈ ODE.nonnegOrthant (Fin 4), ∀ a ∈ npiControlSet,
      (table3SirdP x * ((sirdPc a)ᵀ - sirdDc a)).trace = 0 := fun _ _ _ _ ↦ by simp [sirdDc]
  have hpos_sys := isPositiveCPDS_of_nonneg_modulation hPDS hLP hLD hA hPc_on hDc_on hPc_nn
  have hcons_sys := isConservativeCPDS_of_transpose hPDS hLP hLD hA hPc_on hDc_on hPc_nn hPcDc
  have hF_cont := continuousOn_uncurry_cpdsField hLP.continuous hLD.continuous hPc_on hDc_on
  obtain ⟨K, hF_lip⟩ := exists_lipschitzWith_cpdsField hLP hLD hA hPc_on hDc_on
  obtain ⟨hℓ_uc, hℓ_bdd⟩ := uniformContinuousOn_and_bdd_sirdRunningCost (1 / 1000) 1 90
  obtain ⟨-, hφ_uc, hφ_abs⟩ := lipschitz_and_bdd_sirdTerminalCost 10000
  have hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |table3SirdTerminalCost z| ≤ Mφ := ⟨|10000|, abs_nonneg _, hφ_abs⟩
  obtain ⟨hy₀_pos, hy₀_sim⟩ := table3SirdInitial_mem_massSimplex
  refine ⟨totalMass_table3SirdInitial, hPDS, ⟨LP, hLP, hLD⟩, hA, hA_ne, hpos_sys, hcons_sys,
    fun α hα ↦ ?_,
    fun t τ ht htτ hτtf x ↦
      Dynamics.valueFunction_dpp hA_ne hA hF_cont hF_lip hℓ_uc.continuousOn hℓ_bdd hφ_bdd
        ht htτ hτtf x,
    Dynamics.isBackwardHJSolutionOn_valueFunction hA_ne hA hF_cont hF_lip hℓ_uc hℓ_bdd hφ_bdd,
    fun u hu_cont hu_bdd hu_sol hu_term ↦
      Dynamics.eq_valueFunction_of_isBackwardHJSolutionOn (by norm_num) hA_ne hA hF_cont hF_lip
        hℓ_uc hℓ_bdd hφ_uc hφ_bdd hu_cont hu_bdd hu_sol hu_term⟩
  obtain ⟨y, hy, huniq⟩ := cpds_existsUnique_solution hLP hLD hA
    hPc_c.continuousOn hDc_c.continuousOn le_rfl hα table3SirdInitial
  obtain ⟨hinv, hraw⟩ := sird_deceased_ge_and_solves_raw
    (by norm_num : (0 : ℝ) ≤ 32 / 100) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 12 / 100) (by norm_num : (0 : ℝ) ≤ 294 / 10000)
    (by norm_num : (0 : ℝ) ≤ 94 / 10000) (by norm_num : (0 : ℝ) < 2 / 1000) (by norm_num)
    le_rfl hy₀_sim (by change (2 / 1000 : ℝ) ≤ 2 / 1000; exact le_rfl) hα hy
  refine ⟨y, hy, huniq, hraw, fun t ht ↦ ?_⟩
  obtain ⟨hsim, -, hd_ge, hi_le, -⟩ := hinv t ht
  have hbox := cpds_pos_and_lt_totalMass_of_trace_eq_zero (by decide) hPDS hLP hLD hA
    hPc_c.continuousOn hDc_c.continuousOn hPc_nn htr le_rfl hy₀_pos hα hy ht
  rw [totalMass_table3SirdInitial] at hbox
  have hsub := massSimplex_subset_invariantSubsimplex table3SirdInitial
    (totalMass_table3SirdInitial.symm ▸ hsim)
  exact ⟨hbox, (ODE.mem_massSimplex_iff.mp hsim).2, hd_ge, by linarith,
    invariantSubsimplex_subset_omegaZeroBox table3SirdInitial hsub⟩

/-- **Unconditional MPE characteristic foot invariance for SIRD**: for EVERY step size `Δt ≥ 0`,
every NPI control `a ∈ npiControlSet`, and every state `x ∈ invariantSubsimplex y₀`, the Modified
Patankar–Euler characteristic foot remains nonnegative, conserves `totalMass`, and stays inside
`omegaZeroBox y₀` (and preserves strict positivity whenever `x > 0`). -/
theorem sird_mpeStep_mem_omegaZeroBox {κ ϱ σ γ δ ε Δt : ℝ}
    (hκ : 0 ≤ κ) (hϱ : 0 ≤ ϱ) (hσ : 0 ≤ σ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hΔt : 0 ≤ Δt) {y₀ x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ invariantSubsimplex y₀) {a : EuclideanSpace ℝ (Fin 1)} (ha : a ∈ npiControlSet) :
    let xFoot : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2
      (NumericalAnalysis.mpeStep Δt (sirdRawP κ ϱ σ γ δ ε x ⊙ sirdPc a)
        (sirdRawD κ ϱ σ γ δ ε x ⊙ sirdDc a) (fun k ↦ x k))
    xFoot ∈ ODE.nonnegOrthant (Fin 4) ∧
      totalMass xFoot = totalMass x ∧
      xFoot ∈ invariantSubsimplex y₀ ∧
      xFoot ∈ omegaZeroBox y₀ ∧
      ((∀ k : Fin 4, 0 < x k) → ∀ k : Fin 4, 0 < xFoot k) := by
  intro xFoot
  have hPDS := isPDSRateSystem_sirdRawP hκ hϱ hσ hγ hδ hε
  have hx_nn := invariantSubsimplex_subset_nonnegOrthant y₀ hx
  have hx_coord : ∀ k : Fin 4, 0 ≤ x k := ODE.mem_nonnegOrthant_iff.mp hx_nn
  have hP_had : (sirdRawP κ ϱ σ γ δ ε x ⊙ sirdPc a).IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]; intro j k
    exact mul_nonneg (hPDS.apply_nonneg_P hx_nn j k) ((sirdPc_isEntrywiseNonneg ha).apply j k)
  have hbal : ∀ k : Fin 4, (∑ j : Fin 4, (sirdRawP κ ϱ σ γ δ ε x ⊙ sirdPc a) j k) =
      ((sirdRawD κ ϱ σ γ δ ε x ⊙ sirdDc a) *ᵥ 1) k :=
    NumericalAnalysis.colBalance_hadamard_of_transpose (hPDS.transpose_eq hx_nn) (by simp [sirdDc])
  have hfoot_nn : ∀ k : Fin 4, 0 ≤ xFoot k :=
    NumericalAnalysis.mpeStep_nonneg hΔt hP_had hbal hx_coord
  have hmass_eq : totalMass xFoot = totalMass x := by
    rw [totalMass_def, totalMass_def]
    exact NumericalAnalysis.sum_mpeStep hΔt hP_had hbal hx_coord
  have hfoot_sub : xFoot ∈ invariantSubsimplex y₀ :=
    mem_invariantSubsimplex_iff.mpr
      ⟨hfoot_nn, hmass_eq.le.trans (mem_invariantSubsimplex_iff.mp hx).2⟩
  exact ⟨ODE.mem_nonnegOrthant_iff.mpr hfoot_nn, hmass_eq, hfoot_sub,
    invariantSubsimplex_subset_omegaZeroBox y₀ hfoot_sub,
    fun hpos k ↦ NumericalAnalysis.mpeStep_pos hΔt hP_had hbal hpos k⟩

/-- **Section 4.2.1 / Figure 10 boundary-exit contrast (Forward Euler vs MPE)**: on the Table 3
SIRD CPDS (`y₀ = table3SirdInitial`, `Ω₀ = [0, 1]⁴`, mesh size `Δx = 1 / 100`), there exists a
strictly positive grid node `x ∈ ODE.massSimplex (Fin 4) 1 ⊆ omegaZeroBox table3SirdInitial`
within distance `1 / 100 ≤ 10 * Δx` of `∂Ω₀` (`ω_{Δx}`) such that:
1. For EVERY step size `Δt ≥ 7` and EVERY NPI control `a ∈ npiControlSet`, the explicit forward
   Euler characteristic foot `x + Δt • cpdsField ... x a` produces a strictly negative infected
   fraction `< 0` and exits `omegaZeroBox table3SirdInitial`.
2. For EVERY step size `Δt ≥ 0` and EVERY NPI control `a ∈ npiControlSet`, the Modified
   Patankar–Euler characteristic foot `mpeStep Δt ...` remains strictly positive (`> 0`),
   population-conserving (`totalMass = 1`), and inside `omegaZeroBox table3SirdInitial`. -/
theorem sird_boundary_exit_euler_vs_mpe :
    let P := sirdRawP (32 / 100) 1 (1 / 2) (12 / 100) (294 / 10000) (94 / 10000)
    let D := sirdRawD (32 / 100) 1 (1 / 2) (12 / 100) (294 / 10000) (94 / 10000)
    ∃ x z : EuclideanSpace ℝ (Fin 4),
      (∀ k : Fin 4, 0 < x k) ∧
      x ∈ ODE.massSimplex (Fin 4) 1 ∧
      x ∈ omegaZeroBox table3SirdInitial ∧
      table3SirdP x = P x ∧
      z ∈ omegaZeroBox table3SirdInitial ∧ z 0 = 0 ∧ ‖x - z‖ ≤ 10 * (1 / 100) ∧
      (∀ Δt : ℝ, 7 ≤ Δt → ∀ a ∈ npiControlSet,
        (x + Δt • cpdsField P D sirdPc sirdDc x a) 1 < 0 ∧
          x + Δt • cpdsField P D sirdPc sirdDc x a ∉ omegaZeroBox table3SirdInitial) ∧
      (∀ Δt : ℝ, 0 ≤ Δt → ∀ a ∈ npiControlSet,
        let xFoot : EuclideanSpace ℝ (Fin 4) :=
          WithLp.toLp 2 (NumericalAnalysis.mpeStep Δt (P x ⊙ sirdPc a) (D x ⊙ sirdDc a)
            (fun k ↦ x k))
        (∀ k : Fin 4, 0 < xFoot k) ∧ totalMass xFoot = 1 ∧
          xFoot ∈ omegaZeroBox table3SirdInitial) := by
  intro P D
  let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 100, 19 / 100, 79 / 100, 1 / 100]
  let z : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 19 / 100, 79 / 100, 1 / 100]
  have hx_pos : ∀ k : Fin 4, 0 < x k := fun k ↦ by
    fin_cases k <;> (change (0 : ℝ) < _; norm_num [x])
  have hx_sum : ∑ k : Fin 4, x k = 1 := by simp [x, Fin.sum_univ_four]; norm_num
  have hx_sim : x ∈ ODE.massSimplex (Fin 4) 1 :=
    ODE.mem_massSimplex_iff.mpr ⟨fun k ↦ (hx_pos k).le, hx_sum⟩
  have hx_sub : x ∈ invariantSubsimplex table3SirdInitial :=
    massSimplex_subset_invariantSubsimplex table3SirdInitial
      (totalMass_table3SirdInitial.symm ▸ hx_sim)
  have hx_box : x ∈ omegaZeroBox table3SirdInitial :=
    invariantSubsimplex_subset_omegaZeroBox table3SirdInitial hx_sub
  have hP_eq : table3SirdP x = P x :=
    (sirdP_eq_raw (ODE.massSimplex_subset_boxCube (Fin 4) 1 hx_sim)
      (by change (19 / 100 : ℝ) ≤ 1 - 2 / 1000; norm_num)).1
  have hz_box : z ∈ omegaZeroBox table3SirdInitial := by
    rw [mem_omegaZeroBox_iff, totalMass_table3SirdInitial]
    intro k; fin_cases k <;> (change (0 : ℝ) ≤ _ ∧ _ ≤ 1; norm_num [z])
  have hdist : ‖x - z‖ ≤ 10 * (1 / 100) := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_four]
    simp [x, z]; norm_num
  have hg19 : sirdIncidence (32 / 100) 1 (1 / 2) (19 / 100) = 5472 / 100000 := by
    rw [sirdIncidence_of_mem_Icc _ _ _ ⟨by norm_num, by norm_num⟩, Real.rpow_one,
      ← Real.sqrt_eq_rpow, show (1 : ℝ) - 19 / 100 = (9 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    norm_num
  refine ⟨x, z, hx_pos, hx_sim, hx_box, hP_eq, hz_box, rfl, hdist,
    fun Δt hΔt a ha ↦ ?_, fun Δt hΔt a ha ↦ ?_⟩
  · have hF1 := (cpdsField_sirdRaw_eq (32 / 100) 1 (1 / 2) (12 / 100) (294 / 10000)
      (94 / 10000) x a).2.1
    dsimp only at hF1
    have hx0 : x 0 = 1 / 100 := rfl; have hx1 : x 1 = 19 / 100 := rfl
    rw [hx0, hx1, hg19] at hF1
    have hF1_hi : cpdsField P D sirdPc sirdDc x a 1 ≤ -278388 / 10000000 := by
      have hu0 := ha.1; have hu1 := ha.2; dsimp only [P, D]; linarith
    have heul_neg : (x + Δt • cpdsField P D sirdPc sirdDc x a) 1 < 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx1]; nlinarith
    exact ⟨heul_neg, fun hmem ↦ by linarith [(mem_omegaZeroBox_iff.mp hmem 1).1]⟩
  · obtain ⟨-, hmass, -, hbox, hpos_f⟩ := sird_mpeStep_mem_omegaZeroBox
      (κ := 32 / 100) (ϱ := 1) (σ := 1 / 2) (γ := 12 / 100) (δ := 294 / 10000) (ε := 94 / 10000)
      (by norm_num) zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hΔt hx_sub ha
    exact ⟨hpos_f hx_pos, hmass.trans hx_sum, hbox⟩

end OptimalControlAndTable3

end Papers.arxiv_2501_13085
