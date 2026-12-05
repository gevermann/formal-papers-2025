module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying-ying Sun, Da-jun Zhang, Frank Nijhoff,
   "Elliptic solutions of the lattice CKP equation and its elliptic direct linearisation
   scheme", arXiv:2511.18300 (v1), https://arxiv.org/abs/2511.18300v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Papers.arxiv_2511_18300.EllipticSolitonWitness

/-!
# Semi-Continuous CKP Equations via Straight and Skew Continuum Limits

This module formalizes Section 5 of `arXiv:2511.18300v1`
(`Ell-CKP.tex`),
deriving both semi-discrete (differential-difference) CKP equations from the elliptically
parametrized lattice CKP equation (`\eqref{eq:CKP-tau-f}`), together with concrete non-constant
witnesses on `PeriodPair.lemniscatic`.

## Main definitions

* `Papers.arxiv_2511_18300.semiDiscreteCKP1Residual`,
  `Papers.arxiv_2511_18300.IsSemiDiscreteCKP1`: the first semi-discrete CKP equation
  (`\eqref{eq:semi-CKP-f-1}`) arising from the straight continuum limit $\nu \to 0$,
  $l \to \infty$, $l\nu \to x$.
* `Papers.arxiv_2511_18300.semiDiscreteCKP2Residual`,
  `Papers.arxiv_2511_18300.IsSemiDiscreteCKP2`: the second semi-discrete CKP equation
  (`\eqref{eq:semi-CKP-f-2}`) arising from the skew continuum limit $N = n + l$,
  $q = \nu - \delta \to 0$, $l \to \infty$, $ql \to x$.

## Main results

* `Papers.arxiv_2511_18300.tendsto_straight_pwf_limit`: straight continuum limit
  $\lim_{l \to \infty} (\Phi_{x/l}(\kappa)/\Phi_{x/l}(-\kappa))^l = \exp(2\zeta(\kappa)x)$
  (Section 5, line 911).
* `Papers.arxiv_2511_18300.semiDiscreteCKP1_of_ellipticLatticeCKP`: extraction of
  `\eqref{eq:semi-CKP-f-1}` from the asymptotic $\mathcal{O}(\nu^2)$ vanishing of
  `\eqref{eq:CKP-tau-f}` at $\nu \to 0$.
* `Papers.arxiv_2511_18300.tendsto_skew_pwf_limit`: skew continuum limit
  $\lim_{l \to \infty} (\Phi_{\delta + x/l}(\kappa)\Phi_\delta(-\kappa)/
  (\Phi_{\delta + x/l}(-\kappa)\Phi_\delta(\kappa)))^l =
  \exp((\zeta(\kappa+\delta)+\zeta(\kappa-\delta))x)$ (Section 5, line 928).
* `Papers.arxiv_2511_18300.semiDiscreteCKP2_of_ellipticLatticeCKP`: extraction of
  `\eqref{eq:semi-CKP-f-2}` from the asymptotic $\mathcal{O}(q^2)$ vanishing of
  `\eqref{eq:CKP-tau-f}` at $q = \nu - \delta \to 0$.
* `Papers.arxiv_2511_18300.isSemiDiscreteCKP1_lemniscatic_witness`,
  `Papers.arxiv_2511_18300.isSemiDiscreteCKP2_lemniscatic_witness`: non-vacuity witnesses on
  `PeriodPair.lemniscatic` showing non-constant analytic solutions of both semi-discrete CKP
  equations that satisfy the asymptotic $\mathcal{O}(\nu^2)$ and $\mathcal{O}(q^2)$ continuum-limit
  hypotheses.

## Source correspondence

* `Ell-CKP.tex`:
  - Section 5, Straight continuum limit, `\eqref{eq:semi-CKP-f-1}` (lines 909–922):
    `tendsto_straight_pwf_limit`, `semiDiscreteCKP1Residual`, `IsSemiDiscreteCKP1`,
    `semiDiscreteCKP1_of_ellipticLatticeCKP`.
  - Section 5, Skew continuum limit, `\eqref{eq:semi-CKP-f-2}` (lines 924–939):
    `tendsto_skew_pwf_limit`, `semiDiscreteCKP2Residual`, `IsSemiDiscreteCKP2`,
    `semiDiscreteCKP2_of_ellipticLatticeCKP`.

## Formalization Notes

None (for Section 5).
-/

public section

noncomputable section

open Complex Filter PeriodPair
open scoped Topology

namespace Papers.arxiv_2511_18300

/-! ### Helper for exponential limits and second-order Taylor extraction via `dslope` -/

private lemma second_deriv_eq_zero_of_tendsto_div_sq {R : ℂ → ℂ} (hR_an : AnalyticAt ℂ R 0)
    (hR0 : R 0 = 0) (hdR0 : deriv R 0 = 0)
    (htend : Tendsto (fun t : ℂ ↦ R t / t ^ 2) (𝓝[≠] 0) (𝓝 0)) :
    deriv (deriv R) 0 = 0 := by
  let S : ℂ → ℂ := dslope R 0
  let T : ℂ → ℂ := dslope S 0
  have hS_an : AnalyticAt ℂ S 0 := hR_an.dslope 0
  have hT_an : AnalyticAt ℂ T 0 := hS_an.dslope 0
  have hS0 : S 0 = 0 := by simp [S, dslope_same, hdR0]
  have hT_eq : ∀ᶠ t in 𝓝[≠] (0 : ℂ), T t = R t / t ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t ≠ 0 := ht
    have hsub : t - 0 = t := sub_zero t
    calc T t = t⁻¹ • (S t - S 0) := by
          simp [T, dslope_of_ne _ hne, slope, hsub]
      _ = t⁻¹ * (t⁻¹ * (R t - R 0)) := by
          simp [S, dslope_of_ne _ hne, slope, hsub, smul_eq_mul, hdR0]
      _ = R t / t ^ 2 := by
          rw [hR0, sub_zero]
          field_simp [hne]
  have hT_tend : Tendsto T (𝓝[≠] 0) (𝓝 (T 0)) :=
    hT_an.continuousAt.continuousWithinAt.tendsto
  have hT_tend0 : Tendsto T (𝓝[≠] 0) (𝓝 0) :=
    htend.congr' (hT_eq.mono fun _ h ↦ h.symm)
  have hT0 : T 0 = 0 := tendsto_nhds_unique hT_tend hT_tend0
  have hdS0 : deriv S 0 = 0 := by
    have hT0' : T 0 = deriv S 0 := by simp [T, dslope_same]
    exact hT0'.symm.trans hT0
  have hR_eq : ∀ t : ℂ, R t = t * S t := fun t ↦ by
    have hs := sub_smul_dslope R 0 t
    simpa [S, hR0, sub_zero, smul_eq_mul] using hs.symm
  have hd1 : deriv R =ᶠ[𝓝 (0 : ℂ)] fun t ↦ S t + t * deriv S t := by
    filter_upwards [hS_an.eventually_analyticAt] with t ht
    have h1 := (hasDerivAt_id t).mul ht.differentiableAt.hasDerivAt
    have hR' : R = fun w ↦ id w * S w := funext hR_eq
    rw [hR']
    convert h1.deriv using 1
    simp only [id_eq]
    ring
  rw [hd1.deriv.self_of_nhds]
  have hmul : HasDerivAt (fun t : ℂ ↦ t * deriv S t)
      (1 * deriv S 0 + 0 * deriv (deriv S) 0) 0 :=
    (hasDerivAt_id (0 : ℂ)).mul hS_an.deriv.differentiableAt.hasDerivAt
  have htot := hS_an.differentiableAt.hasDerivAt.add hmul
  change deriv (fun t ↦ S t + t * deriv S t) 0 = 0
  have htot' : HasDerivAt (fun t ↦ S t + t * deriv S t)
      (deriv S 0 + (1 * deriv S 0 + 0 * deriv (deriv S) 0)) 0 := htot
  rw [htot'.deriv, hdS0]
  ring

private lemma tendsto_div_natCast_atTop (x : ℂ) :
    Tendsto (fun n : ℕ ↦ x / (n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      tendsto_natCast_atTop_atTop.inv_tendsto_atTop |>.congr (by simp)
  simpa [div_eq_mul_inv] using h1.const_mul x

private lemma tendsto_pow_exp_of_hasDerivAt {g : ℂ → ℂ} {c x : ℂ}
    (hg0 : g 0 = 1) (hgd : HasDerivAt g c 0) :
    Tendsto (fun n : ℕ ↦ g (x / (n : ℂ)) ^ n) atTop (𝓝 (cexp (c * x))) := by
  by_cases hx : x = 0
  · subst hx
    simp [hg0]
  have hlog : HasDerivAt (fun z : ℂ ↦ Complex.log (g z)) c 0 := by
    have h1 : HasDerivAt Complex.log 1 (g 0) := by
      rw [hg0]
      simpa using Complex.hasDerivAt_log
        (by simp [Complex.mem_slitPlane_iff] : (1 : ℂ) ∈ Complex.slitPlane)
    simpa [Function.comp_def, one_mul] using h1.comp (0 : ℂ) hgd
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℂ) * Complex.log (g (x / (n : ℂ)))) atTop (𝓝 (c * x)) := by
    have hslope := hlog.tendsto_slope_zero
    have hdiv : Tendsto (fun n : ℕ ↦ x / (n : ℂ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_div_natCast_atTop x, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact div_ne_zero hx (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
    have hcomp := (hslope.comp hdiv).const_mul x
    have hlim' : Tendsto (fun n : ℕ ↦ x * ((x / (n : ℂ))⁻¹ •
        (Complex.log (g (x / (n : ℂ))) - Complex.log (g 0)))) atTop (𝓝 (x * c)) :=
      hcomp.congr (fun n ↦ by simp [Function.comp_apply])
    rw [mul_comm x c] at hlim'
    refine hlim'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    simp only [hg0, Complex.log_one, sub_zero, smul_eq_mul, inv_div]
    field_simp [hx, hn0]
  have hexp := (Complex.continuous_exp.tendsto (c * x)).comp hlim
  have h1_nhds : ∀ᶠ n : ℕ in atTop, g (x / (n : ℂ)) ≠ 0 := by
    have hcont : Tendsto (fun n : ℕ ↦ g (x / (n : ℂ))) atTop (𝓝 1) := by
      rw [← hg0]
      exact hgd.continuousAt.tendsto.comp (tendsto_div_natCast_atTop x)
    exact hcont.eventually_ne one_ne_zero
  refine hexp.congr' ?_
  filter_upwards [h1_nhds] with n hn
  simp only [Function.comp_apply, Complex.exp_nat_mul, Complex.exp_log hn]

/-! ### Straight continuum limit (`\eqref{eq:semi-CKP-f-1}`) -/

/-- Straight continuum limit of the discrete elliptic plane-wave factor
(Section 5, line 911): for $x \neq 0$, as $l \to \infty$ with $\nu = x / l \to 0$,
$\big(\Phi_{x/l}(\kappa) / \Phi_{x/l}(-\kappa)\big)^l \to e^{2\zeta(\kappa)x}$. -/
theorem tendsto_straight_pwf_limit (L : PeriodPair) {κ x : ℂ}
    (hκ : κ ∉ L.lattice) (hx : x ≠ 0) :
    Tendsto
      (fun l : ℕ ↦ (lamePhi L (x / (l : ℂ)) κ / lamePhi L (x / (l : ℂ)) (-κ)) ^ l)
      atTop (𝓝 (cexp (2 * L.weierstrassZeta κ * x))) := by
  have hσκ : L.weierstrassSigma κ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hκ
  let g : ℂ → ℂ := fun ν ↦ L.weierstrassSigma (κ + ν) / L.weierstrassSigma (κ - ν)
  have hg0 : g 0 = 1 := by simp [g, div_self hσκ]
  have hderiv_σ := L.hasDerivAt_weierstrassSigma_of_notMem_lattice hκ
  have hd_num : HasDerivAt (fun ν : ℂ ↦ L.weierstrassSigma (κ + ν))
      (L.weierstrassZeta κ * L.weierstrassSigma κ) 0 := by
    have h1 : HasDerivAt (fun ν : ℂ ↦ κ + ν) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add κ
    have h2 : HasDerivAt L.weierstrassSigma
        (L.weierstrassZeta (κ + 0) * L.weierstrassSigma (κ + 0)) (κ + 0) := by
      simpa using hderiv_σ
    simpa [Function.comp_def, mul_one] using h2.comp (0 : ℂ) h1
  have hd_den : HasDerivAt (fun ν : ℂ ↦ L.weierstrassSigma (κ - ν))
      (-(L.weierstrassZeta κ * L.weierstrassSigma κ)) 0 := by
    have h1 : HasDerivAt (fun ν : ℂ ↦ κ - ν) (-1) 0 := (hasDerivAt_id (0 : ℂ)).const_sub κ
    have h2 : HasDerivAt L.weierstrassSigma
        (L.weierstrassZeta (κ - 0) * L.weierstrassSigma (κ - 0)) (κ - 0) := by
      simpa using hderiv_σ
    simpa [Function.comp_def, mul_neg, mul_one] using h2.comp (0 : ℂ) h1
  have hgd : HasDerivAt g (2 * L.weierstrassZeta κ) 0 := by
    have hq := hd_num.div hd_den (by simpa using hσκ)
    have hval : ((L.weierstrassZeta κ * L.weierstrassSigma κ) * L.weierstrassSigma (κ - 0) -
        L.weierstrassSigma (κ + 0) * (-(L.weierstrassZeta κ * L.weierstrassSigma κ))) /
          L.weierstrassSigma (κ - 0) ^ 2 = 2 * L.weierstrassZeta κ := by
      simp only [add_zero, sub_zero]
      field_simp [hσκ]
      ring
    rwa [hval] at hq
  have hlim := tendsto_pow_exp_of_hasDerivAt (x := x) hg0 hgd
  have hν_nhds : ∀ᶠ l : ℕ in atTop, x / (l : ℂ) ∉ L.lattice := by
    have htend : Tendsto (fun l : ℕ ↦ x / (l : ℂ)) atTop (𝓝 0) := tendsto_div_natCast_atTop x
    filter_upwards [htend.eventually (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      eventually_gt_atTop 0] with l hl hl0
    have hne : x / (l : ℂ) ≠ 0 := div_ne_zero hx (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl0))
    exact fun hm ↦ hl ⟨hm, hne⟩
  refine hlim.congr' ?_
  filter_upwards [hν_nhds, eventually_gt_atTop 0] with l hνL _hl0
  have hσν : L.weierstrassSigma (x / (l : ℂ)) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hνL
  congr 1
  simp only [g, lamePhi_def, show x / (l : ℂ) + κ = κ + x / (l : ℂ) by ring,
    show x / (l : ℂ) + -κ = -(κ - x / (l : ℂ)) by ring, L.weierstrassSigma_neg]
  field_simp [hσκ, hσν]

/-- Residual of the first semi-discrete CKP equation (`\eqref{eq:semi-CKP-f-1}`) obtained in
the straight continuum limit ($\nu \to 0$, $l \to \infty$, $l\nu \to x$). -/
def semiDiscreteCKP1Residual (L : PeriodPair) (δ ε : ℂ)
    (f : ℤ → ℤ → ℂ → ℂ) (n m : ℤ) (x : ℂ) : ℂ :=
  let s_ed_m := L.weierstrassSigma (ε - δ) ^ 2
  let s_ed_p := L.weierstrassSigma (ε + δ) ^ 2
  let z_d := L.weierstrassZeta δ
  let z_e := L.weierstrassZeta ε
  let f00 := f n m x
  let f10 := f (n + 1) m x
  let f01 := f n (m + 1) x
  let f11 := f (n + 1) (m + 1) x
  let df00 := deriv (f n m) x
  let df10 := deriv (f (n + 1) m) x
  let df01 := deriv (f n (m + 1)) x
  let df11 := deriv (f (n + 1) (m + 1)) x
  (-s_ed_m * f00 * df11 + s_ed_m * (4 * (z_d + z_e) * f00 + df00) * f11 +
    s_ed_p * (f01 * df10 - (4 * (z_d - z_e) * f01 + df01) * f10)) ^ 2 -
    4 * s_ed_m * s_ed_p *
      ((4 * f00 * z_e + df00) * f01 - f00 * df01) *
      ((4 * f10 * z_e + df10) * f11 - f10 * df11)

/-- Predicate asserting that `f : ℤ → ℤ → ℂ → ℂ` satisfies the first semi-discrete CKP equation
(`\eqref{eq:semi-CKP-f-1}`). -/
def IsSemiDiscreteCKP1 (L : PeriodPair) (δ ε : ℂ) (f : ℤ → ℤ → ℂ → ℂ) : Prop :=
  ∀ (n m : ℤ) (x : ℂ), semiDiscreteCKP1Residual L δ ε f n m x = 0

/-- Straight continuum limit derivation of `\eqref{eq:semi-CKP-f-1}` from `\eqref{eq:CKP-tau-f}`
(Section 5, lines 914–921): assuming the lattice residual evaluated on
$f_\nu(n', m', l') = f(n', m', x + l'\nu)$ at $l' = 0$ is $o(\nu^2)$ as $\nu \to 0$, its
$\mathcal{O}(\nu^2)$ leading Taylor coefficient vanishes. -/
theorem semiDiscreteCKP1_of_ellipticLatticeCKP (L : PeriodPair) {δ ε : ℂ}
    (hδ : δ ∉ L.lattice) (hε : ε ∉ L.lattice)
    (f : ℤ → ℤ → ℂ → ℂ) (n m : ℤ) (x : ℂ)
    (hf_an : ∀ (n' m' : ℤ), AnalyticAt ℂ (f n' m') x)
    (hlat : Tendsto (fun ν : ℂ ↦
      ellipticLatticeCKPResidual L δ ε ν (fun n' m' l' ↦ f n' m' (x + (l' : ℂ) * ν)) n m 0 /
        ν ^ 2) (𝓝[≠] 0) (𝓝 0)) :
    semiDiscreteCKP1Residual L δ ε f n m x = 0 := by
  have hσδ : L.weierstrassSigma δ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hδ
  have hσε : L.weierstrassSigma ε ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hε
  let R : ℂ → ℂ := fun ν ↦
    ellipticLatticeCKPResidual L δ ε ν (fun n' m' l' ↦ f n' m' (x + (l' : ℂ) * ν)) n m 0
  have hd_σ_ne : HasDerivAt (fun ν ↦ L.weierstrassSigma (ν - ε))
      (L.weierstrassZeta ε * L.weierstrassSigma ε) 0 := by
    have h1 : HasDerivAt (fun ν : ℂ ↦ ν - ε) 1 0 := (hasDerivAt_id (0 : ℂ)).sub_const ε
    have h2 := (L.hasDerivAt_weierstrassSigma_of_notMem_lattice
      (mt L.lattice.neg_mem_iff.mp hε)).comp_of_eq (0 : ℂ) h1 (by simp)
    simpa [Function.comp_def, L.weierstrassZeta_neg, L.weierstrassSigma_neg] using h2
  have hd_σ_en : HasDerivAt (fun ν ↦ L.weierstrassSigma (ε + ν))
      (L.weierstrassZeta ε * L.weierstrassSigma ε) 0 := by
    have h1 : HasDerivAt (fun ν : ℂ ↦ ε + ν) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add ε
    have h2 := (L.hasDerivAt_weierstrassSigma_of_notMem_lattice hε).comp_of_eq (0 : ℂ) h1 (by simp)
    simpa [Function.comp_def] using h2
  have hd_σ_dn : HasDerivAt (fun ν ↦ L.weierstrassSigma (δ - ν))
      (-(L.weierstrassZeta δ * L.weierstrassSigma δ)) 0 := by
    have h1 : HasDerivAt (fun ν : ℂ ↦ δ - ν) (-1) 0 := (hasDerivAt_id (0 : ℂ)).const_sub δ
    have h2 := (L.hasDerivAt_weierstrassSigma_of_notMem_lattice hδ).comp_of_eq (0 : ℂ) h1 (by simp)
    simpa [Function.comp_def] using h2
  have hd_σ_dp : HasDerivAt (fun ν ↦ L.weierstrassSigma (δ + ν))
      (L.weierstrassZeta δ * L.weierstrassSigma δ) 0 := by
    have h1 : HasDerivAt (fun ν : ℂ ↦ δ + ν) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add δ
    have h2 := (L.hasDerivAt_weierstrassSigma_of_notMem_lattice hδ).comp_of_eq (0 : ℂ) h1 (by simp)
    simpa [Function.comp_def] using h2
  have hd_f (n' m' : ℤ) : HasDerivAt (fun ν : ℂ ↦ f n' m' (x + ν)) (deriv (f n' m') x) 0 := by
    have h1 : HasDerivAt (fun ν : ℂ ↦ x + ν) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add x
    have h2 := (hf_an n' m').differentiableAt.hasDerivAt.comp_of_eq (0 : ℂ) h1 (by simp)
    simpa [Function.comp_def] using h2
  let A : ℂ → ℂ := fun ν ↦
    L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ν - ε) ^ 2 *
        L.weierstrassSigma (δ - ν) ^ 2 * (f n m x * f (n + 1) (m + 1) (x + ν)) +
      L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ν - ε) ^ 2 *
        L.weierstrassSigma (δ + ν) ^ 2 * (f (n + 1) m x * f n (m + 1) (x + ν)) -
      L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ε + ν) ^ 2 *
        L.weierstrassSigma (δ - ν) ^ 2 * (f n (m + 1) x * f (n + 1) m (x + ν)) -
      L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ε + ν) ^ 2 *
        L.weierstrassSigma (δ + ν) ^ 2 * (f n m (x + ν) * f (n + 1) (m + 1) x)
  let B : ℂ → ℂ := fun ν ↦
    L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ε + δ) ^ 2 *
      L.weierstrassSigma (δ - ν) ^ 2 * L.weierstrassSigma (δ + ν) ^ 2
  let C : ℂ → ℂ := fun ν ↦
    L.weierstrassSigma (ε + ν) ^ 2 * (f (n + 1) m (x + ν) * f (n + 1) (m + 1) x) -
      L.weierstrassSigma (ν - ε) ^ 2 * (f (n + 1) (m + 1) (x + ν) * f (n + 1) m x)
  let D : ℂ → ℂ := fun ν ↦
    L.weierstrassSigma (ε + ν) ^ 2 * (f n m (x + ν) * f n (m + 1) x) -
      L.weierstrassSigma (ν - ε) ^ 2 * (f n (m + 1) (x + ν) * f n m x)
  have hR_eq : R = fun ν ↦ A ν ^ 2 - 4 * B ν * C ν * D ν := by
    ext ν
    simp only [R, A, B, C, D, ellipticLatticeCKPResidual_def, shiftN_apply, shiftM_apply,
      shiftL_apply, Int.cast_zero, zero_mul, add_zero, zero_add, Int.cast_one, one_mul]
  have hA0 : A 0 = 0 := by
    dsimp only [A]
    simp only [zero_sub, add_zero, sub_zero, L.weierstrassSigma_neg]
    ring
  have hC0 : C 0 = 0 := by
    dsimp only [C]
    simp only [zero_sub, add_zero, L.weierstrassSigma_neg]
    ring
  have hD0 : D 0 = 0 := by
    dsimp only [D]
    simp only [zero_sub, add_zero, L.weierstrassSigma_neg]
    ring
  have hB0 : B 0 = L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ε + δ) ^ 2 *
      L.weierstrassSigma δ ^ 4 := by
    simp only [B, sub_zero, add_zero]
    ring
  have hσ_ne : AnalyticAt ℂ (fun ν ↦ L.weierstrassSigma (ν - ε)) 0 :=
    (L.analyticAt_weierstrassSigma (-ε)).comp_of_eq
      (analyticAt_id.sub analyticAt_const) (by simp)
  have hσ_en : AnalyticAt ℂ (fun ν ↦ L.weierstrassSigma (ε + ν)) 0 :=
    (L.analyticAt_weierstrassSigma ε).comp_of_eq
      (analyticAt_const.add analyticAt_id) (by simp)
  have hσ_dn : AnalyticAt ℂ (fun ν ↦ L.weierstrassSigma (δ - ν)) 0 :=
    (L.analyticAt_weierstrassSigma δ).comp_of_eq
      (analyticAt_const.sub analyticAt_id) (by simp)
  have hσ_dp : AnalyticAt ℂ (fun ν ↦ L.weierstrassSigma (δ + ν)) 0 :=
    (L.analyticAt_weierstrassSigma δ).comp_of_eq
      (analyticAt_const.add analyticAt_id) (by simp)
  have hf_shift (n' m' : ℤ) : AnalyticAt ℂ (fun ν ↦ f n' m' (x + ν)) 0 :=
    (hf_an n' m').comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  have hA_an : AnalyticAt ℂ A 0 :=
    (((((analyticAt_const.mul (hσ_ne.pow 2)).mul (hσ_dn.pow 2)).mul
        (analyticAt_const.mul (hf_shift (n + 1) (m + 1)))).add
      (((analyticAt_const.mul (hσ_ne.pow 2)).mul (hσ_dp.pow 2)).mul
        (analyticAt_const.mul (hf_shift n (m + 1))))).sub
      (((analyticAt_const.mul (hσ_en.pow 2)).mul (hσ_dn.pow 2)).mul
        (analyticAt_const.mul (hf_shift (n + 1) m)))).sub
      (((analyticAt_const.mul (hσ_en.pow 2)).mul (hσ_dp.pow 2)).mul
        ((hf_shift n m).mul analyticAt_const))
  have hB_an : AnalyticAt ℂ B 0 :=
    (analyticAt_const.mul (hσ_dn.pow 2)).mul (hσ_dp.pow 2)
  have hC_an : AnalyticAt ℂ C 0 :=
    ((hσ_en.pow 2).mul ((hf_shift (n + 1) m).mul analyticAt_const)).sub
      ((hσ_ne.pow 2).mul ((hf_shift (n + 1) (m + 1)).mul analyticAt_const))
  have hD_an : AnalyticAt ℂ D 0 :=
    ((hσ_en.pow 2).mul ((hf_shift n m).mul analyticAt_const)).sub
      ((hσ_ne.pow 2).mul ((hf_shift n (m + 1)).mul analyticAt_const))
  have hR_deriv : deriv R =ᶠ[𝓝 (0 : ℂ)] fun ν ↦
      2 * A ν * deriv A ν - 4 * deriv B ν * C ν * D ν -
        4 * B ν * deriv C ν * D ν - 4 * B ν * C ν * deriv D ν := by
    filter_upwards [hA_an.eventually_analyticAt, hB_an.eventually_analyticAt,
      hC_an.eventually_analyticAt, hD_an.eventually_analyticAt] with ν hAν hBν hCν hDν
    have hdA := hAν.differentiableAt.hasDerivAt
    have hdB := hBν.differentiableAt.hasDerivAt
    have hdC := hCν.differentiableAt.hasDerivAt
    have hdD := hDν.differentiableAt.hasDerivAt
    have hdR : HasDerivAt R
        (2 * A ν * deriv A ν - 4 * deriv B ν * C ν * D ν -
          4 * B ν * deriv C ν * D ν - 4 * B ν * C ν * deriv D ν) ν := by
      rw [hR_eq]
      have hsq : HasDerivAt (fun w ↦ A w ^ 2) (2 * A ν * deriv A ν) ν := by
        convert hdA.pow 2 using 1
        ring
      have hprod : HasDerivAt (fun w ↦ 4 * B w * C w * D w)
          (4 * deriv B ν * C ν * D ν + 4 * B ν * deriv C ν * D ν +
            4 * B ν * C ν * deriv D ν) ν := by
        convert (((hdB.const_mul 4).mul hdC).mul hdD) using 1
        simp only [Pi.mul_apply]
        ring
      convert hsq.sub hprod using 1
      ring
    exact hdR.deriv
  have hd2_val : deriv (deriv R) 0 =
      2 * deriv A 0 ^ 2 - 8 * B 0 * deriv C 0 * deriv D 0 := by
    rw [hR_deriv.deriv.self_of_nhds]
    have hdA1 : DifferentiableAt ℂ A 0 := hA_an.differentiableAt
    have hdA2 : DifferentiableAt ℂ (deriv A) 0 := hA_an.deriv.differentiableAt
    have hdB1 : DifferentiableAt ℂ B 0 := hB_an.differentiableAt
    have hdB2 : DifferentiableAt ℂ (deriv B) 0 := hB_an.deriv.differentiableAt
    have hdC1 : DifferentiableAt ℂ C 0 := hC_an.differentiableAt
    have hdC2 : DifferentiableAt ℂ (deriv C) 0 := hC_an.deriv.differentiableAt
    have hdD1 : DifferentiableAt ℂ D 0 := hD_an.differentiableAt
    have hdD2 : DifferentiableAt ℂ (deriv D) 0 := hD_an.deriv.differentiableAt
    have h1 : HasDerivAt (fun ν ↦ 2 * A ν * deriv A ν)
        (2 * deriv A 0 * deriv A 0 + 2 * A 0 * deriv (deriv A) 0) 0 := by
      convert ((hdA1.hasDerivAt.const_mul 2).mul hdA2.hasDerivAt) using 1
    have h2 : HasDerivAt (fun ν ↦ 4 * deriv B ν * C ν * D ν) 0 0 := by
      have h := (((hdB2.hasDerivAt.const_mul 4).mul hdC1.hasDerivAt).mul hdD1.hasDerivAt)
      convert h using 1
      simp [hC0, hD0]
    have h3 : HasDerivAt (fun ν ↦ 4 * B ν * deriv C ν * D ν)
        (4 * B 0 * deriv C 0 * deriv D 0) 0 := by
      have h := (((hdB1.hasDerivAt.const_mul 4).mul hdC2.hasDerivAt).mul hdD1.hasDerivAt)
      convert h using 1
      simp [hD0]
    have h4 : HasDerivAt (fun ν ↦ 4 * B ν * C ν * deriv D ν)
        (4 * B 0 * deriv C 0 * deriv D 0) 0 := by
      have h := (((hdB1.hasDerivAt.const_mul 4).mul hdC1.hasDerivAt).mul hdD2.hasDerivAt)
      convert h using 1
      simp [hC0]
    have htot : HasDerivAt (fun ν ↦ 2 * A ν * deriv A ν - 4 * deriv B ν * C ν * D ν -
        4 * B ν * deriv C ν * D ν - 4 * B ν * C ν * deriv D ν)
        (2 * deriv A 0 * deriv A 0 + 2 * A 0 * deriv (deriv A) 0 - 0 -
          4 * B 0 * deriv C 0 * deriv D 0 - 4 * B 0 * deriv C 0 * deriv D 0) 0 := by
      convert ((h1.sub h2).sub h3).sub h4 using 1
    rw [htot.deriv, hA0]
    ring
  have hd_ne_sq : HasDerivAt (fun ν ↦ L.weierstrassSigma (ν - ε) ^ 2)
      (-2 * L.weierstrassSigma ε ^ 2 * L.weierstrassZeta ε) 0 := by
    convert hd_σ_ne.pow 2 using 1
    simp only [zero_sub, L.weierstrassSigma_neg]
    ring
  have hd_en_sq : HasDerivAt (fun ν ↦ L.weierstrassSigma (ε + ν) ^ 2)
      (2 * L.weierstrassSigma ε ^ 2 * L.weierstrassZeta ε) 0 := by
    convert hd_σ_en.pow 2 using 1
    simp only [add_zero]
    ring
  have hd_dn_sq : HasDerivAt (fun ν ↦ L.weierstrassSigma (δ - ν) ^ 2)
      (-2 * L.weierstrassSigma δ ^ 2 * L.weierstrassZeta δ) 0 := by
    convert hd_σ_dn.pow 2 using 1
    simp only [sub_zero]
    ring
  have hd_dp_sq : HasDerivAt (fun ν ↦ L.weierstrassSigma (δ + ν) ^ 2)
      (2 * L.weierstrassSigma δ ^ 2 * L.weierstrassZeta δ) 0 := by
    convert hd_σ_dp.pow 2 using 1
    simp only [add_zero]
    ring
  have hdA0 : deriv A 0 = -(L.weierstrassSigma ε ^ 2 * L.weierstrassSigma δ ^ 2 *
      (-L.weierstrassSigma (ε - δ) ^ 2 * f n m x * deriv (f (n + 1) (m + 1)) x +
        L.weierstrassSigma (ε - δ) ^ 2 *
          (4 * (L.weierstrassZeta δ + L.weierstrassZeta ε) * f n m x + deriv (f n m) x) *
          f (n + 1) (m + 1) x +
        L.weierstrassSigma (ε + δ) ^ 2 *
          (f n (m + 1) x * deriv (f (n + 1) m) x -
            (4 * (L.weierstrassZeta δ - L.weierstrassZeta ε) * f n (m + 1) x +
              deriv (f n (m + 1)) x) * f (n + 1) m x))) := by
    have ht1 : HasDerivAt
        (fun ν ↦ L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ν - ε) ^ 2 *
          L.weierstrassSigma (δ - ν) ^ 2 * (f n m x * f (n + 1) (m + 1) (x + ν)))
        (L.weierstrassSigma (ε - δ) ^ 2 *
          ((-2 * L.weierstrassSigma ε ^ 2 * L.weierstrassZeta ε) * L.weierstrassSigma δ ^ 2 *
              (f n m x * f (n + 1) (m + 1) x) +
            L.weierstrassSigma ε ^ 2 * (-2 * L.weierstrassSigma δ ^ 2 * L.weierstrassZeta δ) *
              (f n m x * f (n + 1) (m + 1) x) +
            L.weierstrassSigma ε ^ 2 * L.weierstrassSigma δ ^ 2 *
              (f n m x * deriv (f (n + 1) (m + 1)) x))) 0 := by
      have h := ((hd_ne_sq.const_mul (L.weierstrassSigma (ε - δ) ^ 2)).mul hd_dn_sq).mul
        ((hd_f (n + 1) (m + 1)).const_mul (f n m x))
      convert h using 1
      simp only [Pi.mul_apply, zero_sub, sub_zero, add_zero, L.weierstrassSigma_neg]
      ring
    have ht2 : HasDerivAt
        (fun ν ↦ L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ν - ε) ^ 2 *
          L.weierstrassSigma (δ + ν) ^ 2 * (f (n + 1) m x * f n (m + 1) (x + ν)))
        (L.weierstrassSigma (ε + δ) ^ 2 *
          ((-2 * L.weierstrassSigma ε ^ 2 * L.weierstrassZeta ε) * L.weierstrassSigma δ ^ 2 *
              (f (n + 1) m x * f n (m + 1) x) +
            L.weierstrassSigma ε ^ 2 * (2 * L.weierstrassSigma δ ^ 2 * L.weierstrassZeta δ) *
              (f (n + 1) m x * f n (m + 1) x) +
            L.weierstrassSigma ε ^ 2 * L.weierstrassSigma δ ^ 2 *
              (f (n + 1) m x * deriv (f n (m + 1)) x))) 0 := by
      have h := ((hd_ne_sq.const_mul (L.weierstrassSigma (ε + δ) ^ 2)).mul hd_dp_sq).mul
        ((hd_f n (m + 1)).const_mul (f (n + 1) m x))
      convert h using 1
      simp only [Pi.mul_apply, zero_sub, add_zero, L.weierstrassSigma_neg]
      ring
    have ht3 : HasDerivAt
        (fun ν ↦ L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ε + ν) ^ 2 *
          L.weierstrassSigma (δ - ν) ^ 2 * (f n (m + 1) x * f (n + 1) m (x + ν)))
        (L.weierstrassSigma (ε + δ) ^ 2 *
          ((2 * L.weierstrassSigma ε ^ 2 * L.weierstrassZeta ε) * L.weierstrassSigma δ ^ 2 *
              (f n (m + 1) x * f (n + 1) m x) +
            L.weierstrassSigma ε ^ 2 * (-2 * L.weierstrassSigma δ ^ 2 * L.weierstrassZeta δ) *
              (f n (m + 1) x * f (n + 1) m x) +
            L.weierstrassSigma ε ^ 2 * L.weierstrassSigma δ ^ 2 *
              (f n (m + 1) x * deriv (f (n + 1) m) x))) 0 := by
      have h := ((hd_en_sq.const_mul (L.weierstrassSigma (ε + δ) ^ 2)).mul hd_dn_sq).mul
        ((hd_f (n + 1) m).const_mul (f n (m + 1) x))
      convert h using 1
      simp only [Pi.mul_apply, sub_zero, add_zero]
      ring
    have ht4 : HasDerivAt
        (fun ν ↦ L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ε + ν) ^ 2 *
          L.weierstrassSigma (δ + ν) ^ 2 * (f n m (x + ν) * f (n + 1) (m + 1) x))
        (L.weierstrassSigma (ε - δ) ^ 2 *
          ((2 * L.weierstrassSigma ε ^ 2 * L.weierstrassZeta ε) * L.weierstrassSigma δ ^ 2 *
              (f n m x * f (n + 1) (m + 1) x) +
            L.weierstrassSigma ε ^ 2 * (2 * L.weierstrassSigma δ ^ 2 * L.weierstrassZeta δ) *
              (f n m x * f (n + 1) (m + 1) x) +
            L.weierstrassSigma ε ^ 2 * L.weierstrassSigma δ ^ 2 *
              (deriv (f n m) x * f (n + 1) (m + 1) x))) 0 := by
      have h := ((hd_en_sq.const_mul (L.weierstrassSigma (ε - δ) ^ 2)).mul hd_dp_sq).mul
        ((hd_f n m).mul_const (f (n + 1) (m + 1) x))
      convert h using 1
      simp only [Pi.mul_apply, add_zero]
      ring
    have hA_deriv : HasDerivAt A
        ((L.weierstrassSigma (ε - δ) ^ 2 *
            ((-2 * L.weierstrassSigma ε ^ 2 * L.weierstrassZeta ε) * L.weierstrassSigma δ ^ 2 *
                (f n m x * f (n + 1) (m + 1) x) +
              L.weierstrassSigma ε ^ 2 * (-2 * L.weierstrassSigma δ ^ 2 * L.weierstrassZeta δ) *
                (f n m x * f (n + 1) (m + 1) x) +
              L.weierstrassSigma ε ^ 2 * L.weierstrassSigma δ ^ 2 *
                (f n m x * deriv (f (n + 1) (m + 1)) x)) +
          L.weierstrassSigma (ε + δ) ^ 2 *
            ((-2 * L.weierstrassSigma ε ^ 2 * L.weierstrassZeta ε) * L.weierstrassSigma δ ^ 2 *
                (f (n + 1) m x * f n (m + 1) x) +
              L.weierstrassSigma ε ^ 2 * (2 * L.weierstrassSigma δ ^ 2 * L.weierstrassZeta δ) *
                (f (n + 1) m x * f n (m + 1) x) +
              L.weierstrassSigma ε ^ 2 * L.weierstrassSigma δ ^ 2 *
                (f (n + 1) m x * deriv (f n (m + 1)) x))) -
          L.weierstrassSigma (ε + δ) ^ 2 *
            ((2 * L.weierstrassSigma ε ^ 2 * L.weierstrassZeta ε) * L.weierstrassSigma δ ^ 2 *
                (f n (m + 1) x * f (n + 1) m x) +
              L.weierstrassSigma ε ^ 2 * (-2 * L.weierstrassSigma δ ^ 2 * L.weierstrassZeta δ) *
                (f n (m + 1) x * f (n + 1) m x) +
              L.weierstrassSigma ε ^ 2 * L.weierstrassSigma δ ^ 2 *
                (f n (m + 1) x * deriv (f (n + 1) m) x)) -
          L.weierstrassSigma (ε - δ) ^ 2 *
            ((2 * L.weierstrassSigma ε ^ 2 * L.weierstrassZeta ε) * L.weierstrassSigma δ ^ 2 *
                (f n m x * f (n + 1) (m + 1) x) +
              L.weierstrassSigma ε ^ 2 * (2 * L.weierstrassSigma δ ^ 2 * L.weierstrassZeta δ) *
                (f n m x * f (n + 1) (m + 1) x) +
              L.weierstrassSigma ε ^ 2 * L.weierstrassSigma δ ^ 2 *
                (deriv (f n m) x * f (n + 1) (m + 1) x))) 0 := by
      convert ((ht1.add ht2).sub ht3).sub ht4 using 1
    rw [hA_deriv.deriv]
    ring
  have hdC0 : deriv C 0 = L.weierstrassSigma ε ^ 2 *
      ((4 * f (n + 1) m x * L.weierstrassZeta ε + deriv (f (n + 1) m) x) *
          f (n + 1) (m + 1) x -
        f (n + 1) m x * deriv (f (n + 1) (m + 1)) x) := by
    have h1 := hd_en_sq.mul ((hd_f (n + 1) m).mul_const (f (n + 1) (m + 1) x))
    have h2 := hd_ne_sq.mul ((hd_f (n + 1) (m + 1)).mul_const (f (n + 1) m x))
    have hC_deriv : HasDerivAt C
        ((2 * L.weierstrassSigma ε ^ 2 * L.weierstrassZeta ε) *
              (f (n + 1) m (x + 0) * f (n + 1) (m + 1) x) +
            L.weierstrassSigma (ε + 0) ^ 2 * (deriv (f (n + 1) m) x * f (n + 1) (m + 1) x) -
          ((-2 * L.weierstrassSigma ε ^ 2 * L.weierstrassZeta ε) *
              (f (n + 1) (m + 1) (x + 0) * f (n + 1) m x) +
            L.weierstrassSigma (0 - ε) ^ 2 * (deriv (f (n + 1) (m + 1)) x * f (n + 1) m x))) 0 := by
      convert h1.sub h2 using 1
    rw [hC_deriv.deriv]
    simp only [zero_sub, add_zero, L.weierstrassSigma_neg]
    ring
  have hdD0 : deriv D 0 = L.weierstrassSigma ε ^ 2 *
      ((4 * f n m x * L.weierstrassZeta ε + deriv (f n m) x) * f n (m + 1) x -
        f n m x * deriv (f n (m + 1)) x) := by
    have h1 := hd_en_sq.mul ((hd_f n m).mul_const (f n (m + 1) x))
    have h2 := hd_ne_sq.mul ((hd_f n (m + 1)).mul_const (f n m x))
    have hD_deriv : HasDerivAt D
        ((2 * L.weierstrassSigma ε ^ 2 * L.weierstrassZeta ε) *
              (f n m (x + 0) * f n (m + 1) x) +
            L.weierstrassSigma (ε + 0) ^ 2 * (deriv (f n m) x * f n (m + 1) x) -
          ((-2 * L.weierstrassSigma ε ^ 2 * L.weierstrassZeta ε) *
              (f n (m + 1) (x + 0) * f n m x) +
            L.weierstrassSigma (0 - ε) ^ 2 * (deriv (f n (m + 1)) x * f n m x))) 0 := by
      convert h1.sub h2 using 1
    rw [hD_deriv.deriv]
    simp only [zero_sub, add_zero, L.weierstrassSigma_neg]
    ring
  have hR_an : AnalyticAt ℂ R 0 := by
    rw [hR_eq]
    exact (hA_an.pow 2).sub (((analyticAt_const.mul hB_an).mul hC_an).mul hD_an)
  have hR0 : R 0 = 0 := by
    rw [hR_eq]
    simp only [hA0, hC0, hD0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_self]
  have hdR0 : deriv R 0 = 0 := by
    rw [hR_deriv.self_of_nhds]
    change 2 * A 0 * deriv A 0 - 4 * deriv B 0 * C 0 * D 0 -
        4 * B 0 * deriv C 0 * D 0 - 4 * B 0 * C 0 * deriv D 0 = 0
    rw [hA0, hC0, hD0]
    ring
  have hd2 : deriv (deriv R) 0 = 0 :=
    second_deriv_eq_zero_of_tendsto_div_sq hR_an hR0 hdR0 hlat
  rw [hd2_val, hdA0, hdC0, hdD0, hB0] at hd2
  have hfac : 2 * L.weierstrassSigma ε ^ 4 * L.weierstrassSigma δ ^ 4 *
      semiDiscreteCKP1Residual L δ ε f n m x = 0 := by
    calc 2 * L.weierstrassSigma ε ^ 4 * L.weierstrassSigma δ ^ 4 *
          semiDiscreteCKP1Residual L δ ε f n m x
        = _ := by
          dsimp only [semiDiscreteCKP1Residual]
          ring
      _ = 0 := hd2
  have hpre : 2 * L.weierstrassSigma ε ^ 4 * L.weierstrassSigma δ ^ 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 4 hσε)) (pow_ne_zero 4 hσδ)
  exact (mul_eq_zero.mp hfac).resolve_left hpre

/-! ### Skew continuum limit (`\eqref{eq:semi-CKP-f-2}`) -/

/-- Skew continuum limit of the discrete elliptic plane-wave factor
(Section 5, line 928): as $l \to \infty$ with $\nu = \delta + x / l$,
$\big(\Phi_{\delta + x/l}(\kappa)\Phi_\delta(-\kappa) /
(\Phi_{\delta + x/l}(-\kappa)\Phi_\delta(\kappa))\big)^l \to
e^{(\zeta(\kappa+\delta)+\zeta(\kappa-\delta))x}$. -/
theorem tendsto_skew_pwf_limit (L : PeriodPair) {δ κ : ℂ}
    (hδ : δ ∉ L.lattice) (hκ : κ ∉ L.lattice)
    (hκp : κ + δ ∉ L.lattice) (hκm : κ - δ ∉ L.lattice) (x : ℂ) :
    Tendsto
      (fun l : ℕ ↦
        (lamePhi L (δ + x / (l : ℂ)) κ * lamePhi L δ (-κ) /
          (lamePhi L (δ + x / (l : ℂ)) (-κ) * lamePhi L δ κ)) ^ l)
      atTop (𝓝 (cexp ((L.weierstrassZeta (κ + δ) + L.weierstrassZeta (κ - δ)) * x))) := by
  have hσδ : L.weierstrassSigma δ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hδ
  have hσκ : L.weierstrassSigma κ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hκ
  have hσp : L.weierstrassSigma (κ + δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hκp
  have hσm : L.weierstrassSigma (κ - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hκm
  let g : ℂ → ℂ := fun q ↦
    (L.weierstrassSigma (κ + δ + q) / L.weierstrassSigma (κ + δ)) *
      (L.weierstrassSigma (κ - δ) / L.weierstrassSigma (κ - δ - q))
  have hg0 : g 0 = 1 := by
    simp [g, div_self hσp, div_self hσm]
  have hd_p : HasDerivAt (fun q : ℂ ↦ L.weierstrassSigma (κ + δ + q))
      (L.weierstrassZeta (κ + δ) * L.weierstrassSigma (κ + δ)) 0 := by
    have h1 : HasDerivAt (fun q : ℂ ↦ κ + δ + q) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add (κ + δ)
    have h2 := (L.hasDerivAt_weierstrassSigma_of_notMem_lattice hκp).comp_of_eq (0 : ℂ) h1 (by simp)
    simpa [Function.comp_def, mul_one] using h2
  have hd_m : HasDerivAt (fun q : ℂ ↦ L.weierstrassSigma (κ - δ - q))
      (-(L.weierstrassZeta (κ - δ) * L.weierstrassSigma (κ - δ))) 0 := by
    have h1 : HasDerivAt (fun q : ℂ ↦ κ - δ - q) (-1) 0 :=
      (hasDerivAt_id (0 : ℂ)).const_sub (κ - δ)
    have h2 := (L.hasDerivAt_weierstrassSigma_of_notMem_lattice hκm).comp_of_eq (0 : ℂ) h1 (by simp)
    simpa [Function.comp_def, mul_neg, mul_one] using h2
  have hgd : HasDerivAt g (L.weierstrassZeta (κ + δ) + L.weierstrassZeta (κ - δ)) 0 := by
    have hq1 : HasDerivAt (fun q : ℂ ↦ L.weierstrassSigma (κ + δ + q) / L.weierstrassSigma (κ + δ))
        (L.weierstrassZeta (κ + δ)) 0 := by
      convert hd_p.div_const (L.weierstrassSigma (κ + δ)) using 1
      field_simp [hσp]
    have hq2 : HasDerivAt (fun q : ℂ ↦ L.weierstrassSigma (κ - δ) / L.weierstrassSigma (κ - δ - q))
        (L.weierstrassZeta (κ - δ)) 0 := by
      have hinv := (hd_m.inv (by simpa using hσm)).const_mul (L.weierstrassSigma (κ - δ))
      have heq : (fun q : ℂ ↦ L.weierstrassSigma (κ - δ) / L.weierstrassSigma (κ - δ - q)) =
          fun q : ℂ ↦ L.weierstrassSigma (κ - δ) * (L.weierstrassSigma (κ - δ - q))⁻¹ := by
        ext q; rw [div_eq_mul_inv]
      rw [heq]
      convert hinv using 1
      simp only [sub_zero]
      field_simp [hσm]
    convert hq1.mul hq2 using 1
    simp only [add_zero, sub_zero, div_self hσp, div_self hσm, one_mul, mul_one]
  have hlim := tendsto_pow_exp_of_hasDerivAt (x := x) hg0 hgd
  have hq_nhds : ∀ᶠ l : ℕ in atTop, δ + x / (l : ℂ) ∉ L.lattice := by
    have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
    have htend : Tendsto (fun l : ℕ ↦ δ + x / (l : ℂ)) atTop (𝓝 δ) := by
      simpa using tendsto_const_nhds.add (tendsto_div_natCast_atTop x)
    exact htend.eventually (hopen.mem_nhds hδ)
  refine hlim.congr' ?_
  filter_upwards [hq_nhds] with l hνL
  have hσν : L.weierstrassSigma (δ + x / (l : ℂ)) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hνL
  congr 1
  simp only [g, lamePhi_def,
    show δ + x / (l : ℂ) + κ = κ + δ + x / (l : ℂ) by ring,
    show δ + x / (l : ℂ) + -κ = -(κ - δ - x / (l : ℂ)) by ring,
    show δ + -κ = -(κ - δ) by ring,
    show δ + κ = κ + δ by ring,
    L.weierstrassSigma_neg]
  field_simp [hσδ, hσκ, hσν, hσp, hσm]

/-- Residual of the second semi-discrete CKP equation (`\eqref{eq:semi-CKP-f-2}`) obtained in
the skew continuum limit ($N = n + l$, $q = \nu - \delta \to 0$, $l \to \infty$, $ql \to x$). -/
def semiDiscreteCKP2Residual (L : PeriodPair) (δ ε : ℂ)
    (f : ℤ → ℤ → ℂ → ℂ) (N m : ℤ) (x : ℂ) : ℂ :=
  let s_2d := L.weierstrassSigma (2 * δ) ^ 2
  let s_de_m := L.weierstrassSigma (δ - ε) ^ 2
  let s_de_p := L.weierstrassSigma (δ + ε) ^ 2
  let z_de_p := L.weierstrassZeta (δ + ε)
  let z_de_m := L.weierstrassZeta (δ - ε)
  s_2d * s_de_m * s_de_p *
      (f (N + 1) (m + 1) x *
          (2 * f (N + 1) m x * (z_de_p - z_de_m) + deriv (f (N + 1) m) x) -
        f (N + 1) m x * deriv (f (N + 1) (m + 1)) x) ^ 2 -
    4 * (f (N + 1) m x * f (N + 2) (m + 1) x * s_de_m -
          f (N + 1) (m + 1) x * f (N + 2) m x * s_de_p) *
      (f N m x * f (N + 1) (m + 1) x * s_de_m -
        f N (m + 1) x * f (N + 1) m x * s_de_p)

/-- Predicate asserting that `f : ℤ → ℤ → ℂ → ℂ` satisfies the second semi-discrete CKP equation
(`\eqref{eq:semi-CKP-f-2}`). -/
def IsSemiDiscreteCKP2 (L : PeriodPair) (δ ε : ℂ) (f : ℤ → ℤ → ℂ → ℂ) : Prop :=
  ∀ (N m : ℤ) (x : ℂ), semiDiscreteCKP2Residual L δ ε f N m x = 0

/-- Skew continuum limit derivation of `\eqref{eq:semi-CKP-f-2}` from `\eqref{eq:CKP-tau-f}`
(Section 5, lines 925–939): setting $\nu = \delta + q$ and assuming the lattice residual evaluated
on $f_q(n', m', l') = f(n' + l', m', x + l' q)$ at $(N, m, 0)$ is $o(q^2)$ as $q \to 0$, its
$\mathcal{O}(q^2)$ leading Taylor coefficient vanishes. -/
theorem semiDiscreteCKP2_of_ellipticLatticeCKP (L : PeriodPair) {δ ε : ℂ}
    (h2δ : 2 * δ ∉ L.lattice) (hdep : δ + ε ∉ L.lattice) (hdem : δ - ε ∉ L.lattice)
    (f : ℤ → ℤ → ℂ → ℂ) (N m : ℤ) (x : ℂ)
    (hf_an : ∀ (N' m' : ℤ), AnalyticAt ℂ (f N' m') x)
    (hlat : Tendsto (fun q : ℂ ↦
      ellipticLatticeCKPResidual L δ ε (δ + q)
        (fun n' m' l' ↦ f (n' + l') m' (x + (l' : ℂ) * q)) N m 0 / q ^ 2) (𝓝[≠] 0) (𝓝 0)) :
    semiDiscreteCKP2Residual L δ ε f N m x = 0 := by
  have hσ2δ : L.weierstrassSigma (2 * δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2δ
  have hσdep : L.weierstrassSigma (δ + ε) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hdep
  have hσdem : L.weierstrassSigma (δ - ε) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hdem
  let R : ℂ → ℂ := fun q ↦
    ellipticLatticeCKPResidual L δ ε (δ + q)
      (fun n' m' l' ↦ f (n' + l') m' (x + (l' : ℂ) * q)) N m 0
  have ha_dem : AnalyticAt ℂ (fun q ↦ L.weierstrassSigma (δ + q - ε)) 0 :=
    (L.analyticAt_weierstrassSigma (δ - ε)).comp_of_eq
      ((analyticAt_const.add analyticAt_id).sub analyticAt_const) (by simp)
  have ha_dep : AnalyticAt ℂ (fun q ↦ L.weierstrassSigma (ε + (δ + q))) 0 :=
    (L.analyticAt_weierstrassSigma (δ + ε)).comp_of_eq
      (analyticAt_const.add (analyticAt_const.add analyticAt_id)) (by ring)
  have ha_0 : AnalyticAt ℂ (fun q ↦ L.weierstrassSigma (δ - (δ + q))) 0 :=
    (L.analyticAt_weierstrassSigma 0).comp_of_eq
      (analyticAt_const.sub (analyticAt_const.add analyticAt_id)) (by simp)
  have ha_2d : AnalyticAt ℂ (fun q ↦ L.weierstrassSigma (δ + (δ + q))) 0 :=
    (L.analyticAt_weierstrassSigma (2 * δ)).comp_of_eq
      (analyticAt_const.add (analyticAt_const.add analyticAt_id)) (by ring)
  have ha_f (N' m' : ℤ) : AnalyticAt ℂ (fun q ↦ f N' m' (x + q)) 0 :=
    (hf_an N' m').comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  have hd_σ_dep : HasDerivAt (fun q ↦ L.weierstrassSigma (ε + (δ + q)))
      (L.weierstrassZeta (δ + ε) * L.weierstrassSigma (δ + ε)) 0 := by
    have h1 : HasDerivAt (fun q : ℂ ↦ ε + (δ + q)) 1 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_add δ).const_add ε
    have h2 := (L.hasDerivAt_weierstrassSigma_of_notMem_lattice hdep).comp_of_eq
      (0 : ℂ) h1 (by ring)
    simpa [Function.comp_def, mul_one] using h2
  have hd_σ_dem : HasDerivAt (fun q ↦ L.weierstrassSigma (δ + q - ε))
      (L.weierstrassZeta (δ - ε) * L.weierstrassSigma (δ - ε)) 0 := by
    have h1 : HasDerivAt (fun q : ℂ ↦ δ + q - ε) 1 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_add δ).sub_const ε
    have h2 := (L.hasDerivAt_weierstrassSigma_of_notMem_lattice hdem).comp_of_eq
      (0 : ℂ) h1 (by ring)
    simpa [Function.comp_def, mul_one] using h2
  have hd_σ_2d : HasDerivAt (fun q ↦ L.weierstrassSigma (δ + (δ + q)))
      (L.weierstrassZeta (2 * δ) * L.weierstrassSigma (2 * δ)) 0 := by
    have h1 : HasDerivAt (fun q : ℂ ↦ δ + (δ + q)) 1 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_add δ).const_add δ
    have h2 := (L.hasDerivAt_weierstrassSigma_of_notMem_lattice h2δ).comp_of_eq
      (0 : ℂ) h1 (by ring)
    simpa [Function.comp_def, mul_one] using h2
  have hd_σ_0 : HasDerivAt (fun q ↦ L.weierstrassSigma (δ - (δ + q))) (-1) 0 := by
    have h1 : HasDerivAt (fun q : ℂ ↦ δ - (δ + q)) (-1) 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_add δ).const_sub δ
    have h2 := L.hasDerivAt_weierstrassSigma_zero.comp_of_eq (0 : ℂ) h1 (by simp)
    simpa [Function.comp_def, one_mul] using h2
  have hd_dep_sq : HasDerivAt (fun q ↦ L.weierstrassSigma (ε + (δ + q)) ^ 2)
      (2 * L.weierstrassSigma (δ + ε) ^ 2 * L.weierstrassZeta (δ + ε)) 0 := by
    convert hd_σ_dep.pow 2 using 1
    rw [show ε + (δ + (0 : ℂ)) = δ + ε by ring]
    ring
  have hd_dem_sq : HasDerivAt (fun q ↦ L.weierstrassSigma (δ + q - ε) ^ 2)
      (2 * L.weierstrassSigma (δ - ε) ^ 2 * L.weierstrassZeta (δ - ε)) 0 := by
    convert hd_σ_dem.pow 2 using 1
    rw [show δ + (0 : ℂ) - ε = δ - ε by ring]
    ring
  have hd_2d_sq : HasDerivAt (fun q ↦ L.weierstrassSigma (δ + (δ + q)) ^ 2)
      (2 * L.weierstrassSigma (2 * δ) ^ 2 * L.weierstrassZeta (2 * δ)) 0 := by
    convert hd_σ_2d.pow 2 using 1
    rw [show δ + (δ + (0 : ℂ)) = 2 * δ by ring]
    ring
  have hd_f (N' m' : ℤ) : HasDerivAt (fun q : ℂ ↦ f N' m' (x + q)) (deriv (f N' m') x) 0 := by
    have h1 : HasDerivAt (fun q : ℂ ↦ x + q) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add x
    have h2 := (hf_an N' m').differentiableAt.hasDerivAt.comp_of_eq (0 : ℂ) h1 (by simp)
    simpa [Function.comp_def, mul_one] using h2
  let A : ℂ → ℂ := fun q ↦
    L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (δ + q - ε) ^ 2 *
        L.weierstrassSigma (δ - (δ + q)) ^ 2 * (f N m x * f (N + 2) (m + 1) (x + q)) +
      L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (δ + q - ε) ^ 2 *
        L.weierstrassSigma (δ + (δ + q)) ^ 2 * (f (N + 1) m x * f (N + 1) (m + 1) (x + q)) -
      L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ε + (δ + q)) ^ 2 *
        L.weierstrassSigma (δ - (δ + q)) ^ 2 * (f N (m + 1) x * f (N + 2) m (x + q)) -
      L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ε + (δ + q)) ^ 2 *
        L.weierstrassSigma (δ + (δ + q)) ^ 2 * (f (N + 1) m (x + q) * f (N + 1) (m + 1) x)
  let B : ℂ → ℂ := fun q ↦
    L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ε + δ) ^ 2 *
      L.weierstrassSigma (δ - (δ + q)) ^ 2 * L.weierstrassSigma (δ + (δ + q)) ^ 2
  let C : ℂ → ℂ := fun q ↦
    L.weierstrassSigma (ε + (δ + q)) ^ 2 * (f (N + 2) m (x + q) * f (N + 1) (m + 1) x) -
      L.weierstrassSigma (δ + q - ε) ^ 2 * (f (N + 2) (m + 1) (x + q) * f (N + 1) m x)
  let D : ℂ → ℂ := fun q ↦
    L.weierstrassSigma (ε + (δ + q)) ^ 2 * (f (N + 1) m (x + q) * f N (m + 1) x) -
      L.weierstrassSigma (δ + q - ε) ^ 2 * (f (N + 1) (m + 1) (x + q) * f N m x)
  have hR_eq : R = fun q ↦ A q ^ 2 - 4 * B q * C q * D q := by
    ext q
    simp only [R, A, B, C, D, ellipticLatticeCKPResidual_def, shiftN_apply, shiftM_apply,
      shiftL_apply, Int.cast_zero, zero_mul, add_zero, zero_add, Int.cast_one, one_mul,
      show N + 1 + 1 = N + 2 by ring]
  have hA0 : A 0 = 0 := by
    simp only [A, add_zero, sub_self, L.weierstrassSigma_zero,
      show ε - δ = -(δ - ε) by ring, show ε + δ = δ + ε by ring,
      show δ + δ = 2 * δ by ring, L.weierstrassSigma_neg]
    ring
  have hB0 : B 0 = 0 := by
    simp only [B, add_zero, sub_self, L.weierstrassSigma_zero]
    ring
  have hC0 : C 0 = -(f (N + 1) m x * f (N + 2) (m + 1) x * L.weierstrassSigma (δ - ε) ^ 2 -
      f (N + 1) (m + 1) x * f (N + 2) m x * L.weierstrassSigma (δ + ε) ^ 2) := by
    simp only [C, add_zero, show ε + δ = δ + ε by ring]
    ring
  have hD0 : D 0 = -(f N m x * f (N + 1) (m + 1) x * L.weierstrassSigma (δ - ε) ^ 2 -
      f N (m + 1) x * f (N + 1) m x * L.weierstrassSigma (δ + ε) ^ 2) := by
    simp only [D, add_zero, show ε + δ = δ + ε by ring]
    ring
  have hA_an : AnalyticAt ℂ A 0 :=
    (((((analyticAt_const.mul (ha_dem.pow 2)).mul (ha_0.pow 2)).mul
        (analyticAt_const.mul (ha_f (N + 2) (m + 1)))).add
      (((analyticAt_const.mul (ha_dem.pow 2)).mul (ha_2d.pow 2)).mul
        (analyticAt_const.mul (ha_f (N + 1) (m + 1))))).sub
      (((analyticAt_const.mul (ha_dep.pow 2)).mul (ha_0.pow 2)).mul
        (analyticAt_const.mul (ha_f (N + 2) m)))).sub
      (((analyticAt_const.mul (ha_dep.pow 2)).mul (ha_2d.pow 2)).mul
        ((ha_f (N + 1) m).mul analyticAt_const))
  have hB_an : AnalyticAt ℂ B 0 :=
    ((analyticAt_const.mul (ha_0.pow 2)).mul (ha_2d.pow 2) : AnalyticAt ℂ B 0)
  have hC_an : AnalyticAt ℂ C 0 :=
    ((ha_dep.pow 2).mul ((ha_f (N + 2) m).mul analyticAt_const)).sub
      ((ha_dem.pow 2).mul ((ha_f (N + 2) (m + 1)).mul analyticAt_const))
  have hD_an : AnalyticAt ℂ D 0 :=
    ((ha_dep.pow 2).mul ((ha_f (N + 1) m).mul analyticAt_const)).sub
      ((ha_dem.pow 2).mul ((ha_f (N + 1) (m + 1)).mul analyticAt_const))
  have hd_0_sq1 : HasDerivAt (fun q ↦ L.weierstrassSigma (δ - (δ + q)) ^ 2) 0 0 := by
    convert hd_σ_0.pow 2 using 1
    simp [L.weierstrassSigma_zero]
  have hdB0 : deriv B 0 = 0 := by
    have h := (hd_0_sq1.const_mul
      (L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ε + δ) ^ 2)).mul hd_2d_sq
    have h' : HasDerivAt B
        (L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ε + δ) ^ 2 * 0 *
            L.weierstrassSigma (δ + (δ + 0)) ^ 2 +
          L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ε + δ) ^ 2 *
            L.weierstrassSigma (δ - (δ + 0)) ^ 2 *
            (2 * L.weierstrassSigma (2 * δ) ^ 2 * L.weierstrassZeta (2 * δ))) 0 := by
      convert h using 1
    rw [h'.deriv]
    simp [L.weierstrassSigma_zero]
  have hd_0_sq_deriv : deriv (fun q ↦ L.weierstrassSigma (δ - (δ + q)) ^ 2) =ᶠ[𝓝 (0 : ℂ)]
      fun q ↦ 2 * L.weierstrassSigma (δ - (δ + q)) *
        deriv (fun w ↦ L.weierstrassSigma (δ - (δ + w))) q := by
    filter_upwards [ha_0.eventually_analyticAt] with q hq
    have hdq := hq.differentiableAt.hasDerivAt
    have hpow : HasDerivAt (fun w ↦ L.weierstrassSigma (δ - (δ + w)) ^ 2)
        (2 * L.weierstrassSigma (δ - (δ + q)) *
          deriv (fun w ↦ L.weierstrassSigma (δ - (δ + w))) q) q := by
      convert hdq.pow 2 using 1
      ring
    exact hpow.deriv
  have hd2_0_sq : deriv (deriv (fun q ↦ L.weierstrassSigma (δ - (δ + q)) ^ 2)) 0 = 2 := by
    rw [hd_0_sq_deriv.deriv.self_of_nhds]
    have h1 := ha_0.differentiableAt.hasDerivAt.const_mul 2
    have h2 := ha_0.deriv.differentiableAt.hasDerivAt
    have hd : deriv (fun q ↦ 2 * L.weierstrassSigma (δ - (δ + q)) *
        deriv (fun w ↦ L.weierstrassSigma (δ - (δ + w))) q) 0 =
        2 * deriv (fun w ↦ L.weierstrassSigma (δ - (δ + w))) 0 *
          deriv (fun w ↦ L.weierstrassSigma (δ - (δ + w))) 0 +
        2 * L.weierstrassSigma (δ - (δ + 0)) *
          deriv (deriv (fun w ↦ L.weierstrassSigma (δ - (δ + w)))) 0 :=
      (h1.mul h2).deriv
    rw [hd, hd_σ_0.deriv]
    simp [L.weierstrassSigma_zero]
  have hdB_deriv : deriv B =ᶠ[𝓝 (0 : ℂ)] fun q ↦
      L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ε + δ) ^ 2 *
        (deriv (fun w ↦ L.weierstrassSigma (δ - (δ + w)) ^ 2) q *
            L.weierstrassSigma (δ + (δ + q)) ^ 2 +
          L.weierstrassSigma (δ - (δ + q)) ^ 2 *
            deriv (fun w ↦ L.weierstrassSigma (δ + (δ + w)) ^ 2) q) := by
    have h3 : AnalyticAt ℂ (fun q ↦ L.weierstrassSigma (δ - (δ + q)) ^ 2) 0 := ha_0.pow 2
    have h4 : AnalyticAt ℂ (fun q ↦ L.weierstrassSigma (δ + (δ + q)) ^ 2) 0 := ha_2d.pow 2
    filter_upwards [h3.eventually_analyticAt, h4.eventually_analyticAt] with q hq3 hq4
    have h := (hq3.differentiableAt.hasDerivAt.mul hq4.differentiableAt.hasDerivAt).const_mul
      (L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ε + δ) ^ 2)
    have hB_eq : B = fun y ↦
        L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ε + δ) ^ 2 *
          ((fun w ↦ L.weierstrassSigma (δ - (δ + w)) ^ 2) *
            (fun w ↦ L.weierstrassSigma (δ + (δ + w)) ^ 2)) y := by
      ext y
      simp only [B, Pi.mul_apply, mul_assoc]
    rw [hB_eq]
    exact h.deriv
  have hd2B0 : deriv (deriv B) 0 =
      2 * L.weierstrassSigma (δ - ε) ^ 2 * L.weierstrassSigma (δ + ε) ^ 2 *
        L.weierstrassSigma (2 * δ) ^ 2 := by
    rw [hdB_deriv.deriv.self_of_nhds]
    have h3 : AnalyticAt ℂ (fun q ↦ L.weierstrassSigma (δ - (δ + q)) ^ 2) 0 := ha_0.pow 2
    have h4 : AnalyticAt ℂ (fun q ↦ L.weierstrassSigma (δ + (δ + q)) ^ 2) 0 := ha_2d.pow 2
    have ht1 := h3.deriv.differentiableAt.hasDerivAt.mul h4.differentiableAt.hasDerivAt
    have ht2 := h3.differentiableAt.hasDerivAt.mul h4.deriv.differentiableAt.hasDerivAt
    have hd : deriv (fun q ↦ L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ε + δ) ^ 2 *
        (deriv (fun w ↦ L.weierstrassSigma (δ - (δ + w)) ^ 2) q *
            L.weierstrassSigma (δ + (δ + q)) ^ 2 +
          L.weierstrassSigma (δ - (δ + q)) ^ 2 *
            deriv (fun w ↦ L.weierstrassSigma (δ + (δ + w)) ^ 2) q)) 0 = _ :=
      ((ht1.add ht2).const_mul _).deriv
    rw [hd, hd2_0_sq, hd_0_sq1.deriv]
    simp only [add_zero, sub_self, L.weierstrassSigma_zero,
      show ε - δ = -(δ - ε) by ring, show ε + δ = δ + ε by ring,
      show δ + δ = 2 * δ by ring, L.weierstrassSigma_neg]
    ring
  have hR_deriv : deriv R =ᶠ[𝓝 (0 : ℂ)] fun q ↦
      2 * A q * deriv A q - 4 * deriv B q * C q * D q -
        4 * B q * deriv C q * D q - 4 * B q * C q * deriv D q := by
    filter_upwards [hA_an.eventually_analyticAt, hB_an.eventually_analyticAt,
      hC_an.eventually_analyticAt, hD_an.eventually_analyticAt] with q hAq hBq hCq hDq
    have hdR : HasDerivAt R
        (2 * A q * deriv A q - 4 * deriv B q * C q * D q -
          4 * B q * deriv C q * D q - 4 * B q * C q * deriv D q) q := by
      rw [hR_eq]
      have hsq : HasDerivAt (fun w ↦ A w ^ 2) (2 * A q * deriv A q) q := by
        convert hAq.differentiableAt.hasDerivAt.pow 2 using 1
        ring
      have hprod : HasDerivAt (fun w ↦ 4 * B w * C w * D w)
          (4 * deriv B q * C q * D q + 4 * B q * deriv C q * D q +
            4 * B q * C q * deriv D q) q := by
        convert (((hBq.differentiableAt.hasDerivAt.const_mul 4).mul
          hCq.differentiableAt.hasDerivAt).mul hDq.differentiableAt.hasDerivAt) using 1
        simp only [Pi.mul_apply]
        ring
      convert hsq.sub hprod using 1
      ring
    exact hdR.deriv
  have hd2_val : deriv (deriv R) 0 =
      2 * deriv A 0 ^ 2 - 4 * deriv (deriv B) 0 * C 0 * D 0 := by
    rw [hR_deriv.deriv.self_of_nhds]
    have h1 : HasDerivAt (fun q ↦ 2 * A q * deriv A q)
        (2 * deriv A 0 * deriv A 0 + 2 * A 0 * deriv (deriv A) 0) 0 := by
      convert ((hA_an.differentiableAt.hasDerivAt.const_mul 2).mul
        hA_an.deriv.differentiableAt.hasDerivAt) using 1
    have h2 : HasDerivAt (fun q ↦ 4 * deriv B q * C q * D q)
        (4 * deriv (deriv B) 0 * C 0 * D 0) 0 := by
      have h := (((hB_an.deriv.differentiableAt.hasDerivAt.const_mul 4).mul
        hC_an.differentiableAt.hasDerivAt).mul hD_an.differentiableAt.hasDerivAt)
      convert h using 1
      simp [hdB0]
    have h3 : HasDerivAt (fun q ↦ 4 * B q * deriv C q * D q) 0 0 := by
      have h := (((hB_an.differentiableAt.hasDerivAt.const_mul 4).mul
        hC_an.deriv.differentiableAt.hasDerivAt).mul hD_an.differentiableAt.hasDerivAt)
      convert h using 1
      simp [hB0, hdB0]
    have h4 : HasDerivAt (fun q ↦ 4 * B q * C q * deriv D q) 0 0 := by
      have h := (((hB_an.differentiableAt.hasDerivAt.const_mul 4).mul
        hC_an.differentiableAt.hasDerivAt).mul hD_an.deriv.differentiableAt.hasDerivAt)
      convert h using 1
      simp [hB0, hdB0]
    have hd2_eq : deriv (fun q ↦ 2 * A q * deriv A q - 4 * deriv B q * C q * D q -
        4 * B q * deriv C q * D q - 4 * B q * C q * deriv D q) 0 =
        (2 * deriv A 0 * deriv A 0 + 2 * A 0 * deriv (deriv A) 0) -
          4 * deriv (deriv B) 0 * C 0 * D 0 - 0 - 0 :=
      (((h1.sub h2).sub h3).sub h4).deriv
    rw [hd2_eq, hA0]
    ring
  have hdA0 : deriv A 0 =
      -(L.weierstrassSigma (2 * δ) ^ 2 * L.weierstrassSigma (δ - ε) ^ 2 *
          L.weierstrassSigma (δ + ε) ^ 2 *
        (f (N + 1) (m + 1) x *
            (2 * f (N + 1) m x * (L.weierstrassZeta (δ + ε) - L.weierstrassZeta (δ - ε)) +
              deriv (f (N + 1) m) x) -
          f (N + 1) m x * deriv (f (N + 1) (m + 1)) x)) := by
    have ht1 : HasDerivAt
        (fun q ↦ L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (δ + q - ε) ^ 2 *
          L.weierstrassSigma (δ - (δ + q)) ^ 2 * (f N m x * f (N + 2) (m + 1) (x + q)))
        0 0 := by
      have h := ((hd_dem_sq.const_mul (L.weierstrassSigma (ε - δ) ^ 2)).mul hd_0_sq1).mul
        ((hd_f (N + 2) (m + 1)).const_mul (f N m x))
      convert h using 1
      simp [L.weierstrassSigma_zero]
    have ht2 : HasDerivAt
        (fun q ↦ L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (δ + q - ε) ^ 2 *
          L.weierstrassSigma (δ + (δ + q)) ^ 2 * (f (N + 1) m x * f (N + 1) (m + 1) (x + q)))
        (L.weierstrassSigma (ε + δ) ^ 2 *
          ((2 * L.weierstrassSigma (δ - ε) ^ 2 * L.weierstrassZeta (δ - ε)) *
              L.weierstrassSigma (2 * δ) ^ 2 * (f (N + 1) m x * f (N + 1) (m + 1) x) +
            L.weierstrassSigma (δ - ε) ^ 2 *
              (2 * L.weierstrassSigma (2 * δ) ^ 2 * L.weierstrassZeta (2 * δ)) *
              (f (N + 1) m x * f (N + 1) (m + 1) x) +
            L.weierstrassSigma (δ - ε) ^ 2 * L.weierstrassSigma (2 * δ) ^ 2 *
              (f (N + 1) m x * deriv (f (N + 1) (m + 1)) x))) 0 := by
      have h := ((hd_dem_sq.const_mul (L.weierstrassSigma (ε + δ) ^ 2)).mul hd_2d_sq).mul
        ((hd_f (N + 1) (m + 1)).const_mul (f (N + 1) m x))
      convert h using 1
      simp only [Pi.mul_apply, add_zero, show δ + δ = 2 * δ by ring]
      ring
    have ht3 : HasDerivAt
        (fun q ↦ L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ε + (δ + q)) ^ 2 *
          L.weierstrassSigma (δ - (δ + q)) ^ 2 * (f N (m + 1) x * f (N + 2) m (x + q)))
        0 0 := by
      have h := ((hd_dep_sq.const_mul (L.weierstrassSigma (ε + δ) ^ 2)).mul hd_0_sq1).mul
        ((hd_f (N + 2) m).const_mul (f N (m + 1) x))
      convert h using 1
      simp [L.weierstrassSigma_zero]
    have ht4 : HasDerivAt
        (fun q ↦ L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ε + (δ + q)) ^ 2 *
          L.weierstrassSigma (δ + (δ + q)) ^ 2 * (f (N + 1) m (x + q) * f (N + 1) (m + 1) x))
        (L.weierstrassSigma (ε - δ) ^ 2 *
          ((2 * L.weierstrassSigma (δ + ε) ^ 2 * L.weierstrassZeta (δ + ε)) *
              L.weierstrassSigma (2 * δ) ^ 2 * (f (N + 1) m x * f (N + 1) (m + 1) x) +
            L.weierstrassSigma (δ + ε) ^ 2 *
              (2 * L.weierstrassSigma (2 * δ) ^ 2 * L.weierstrassZeta (2 * δ)) *
              (f (N + 1) m x * f (N + 1) (m + 1) x) +
            L.weierstrassSigma (δ + ε) ^ 2 * L.weierstrassSigma (2 * δ) ^ 2 *
              (deriv (f (N + 1) m) x * f (N + 1) (m + 1) x))) 0 := by
      have h := ((hd_dep_sq.const_mul (L.weierstrassSigma (ε - δ) ^ 2)).mul hd_2d_sq).mul
        ((hd_f (N + 1) m).mul_const (f (N + 1) (m + 1) x))
      convert h using 1
      simp only [Pi.mul_apply, add_zero, show ε + δ = δ + ε by ring, show δ + δ = 2 * δ by ring]
      ring
    have hA_deriv : deriv A 0 = 0 +
        (L.weierstrassSigma (ε + δ) ^ 2 *
          ((2 * L.weierstrassSigma (δ - ε) ^ 2 * L.weierstrassZeta (δ - ε)) *
              L.weierstrassSigma (2 * δ) ^ 2 * (f (N + 1) m x * f (N + 1) (m + 1) x) +
            L.weierstrassSigma (δ - ε) ^ 2 *
              (2 * L.weierstrassSigma (2 * δ) ^ 2 * L.weierstrassZeta (2 * δ)) *
              (f (N + 1) m x * f (N + 1) (m + 1) x) +
            L.weierstrassSigma (δ - ε) ^ 2 * L.weierstrassSigma (2 * δ) ^ 2 *
              (f (N + 1) m x * deriv (f (N + 1) (m + 1)) x))) - 0 -
        (L.weierstrassSigma (ε - δ) ^ 2 *
          ((2 * L.weierstrassSigma (δ + ε) ^ 2 * L.weierstrassZeta (δ + ε)) *
              L.weierstrassSigma (2 * δ) ^ 2 * (f (N + 1) m x * f (N + 1) (m + 1) x) +
            L.weierstrassSigma (δ + ε) ^ 2 *
              (2 * L.weierstrassSigma (2 * δ) ^ 2 * L.weierstrassZeta (2 * δ)) *
              (f (N + 1) m x * f (N + 1) (m + 1) x) +
            L.weierstrassSigma (δ + ε) ^ 2 * L.weierstrassSigma (2 * δ) ^ 2 *
              (deriv (f (N + 1) m) x * f (N + 1) (m + 1) x))) :=
      (((ht1.add ht2).sub ht3).sub ht4).deriv
    rw [hA_deriv]
    simp only [show ε - δ = -(δ - ε) by ring, show ε + δ = δ + ε by ring,
      L.weierstrassSigma_neg]
    ring
  have hR_an : AnalyticAt ℂ R 0 := by
    rw [hR_eq]
    exact (hA_an.pow 2).sub (((analyticAt_const.mul hB_an).mul hC_an).mul hD_an)
  have hR0 : R 0 = 0 := by
    rw [hR_eq]
    dsimp only
    rw [hA0, hB0]
    ring
  have hdR0 : deriv R 0 = 0 := by
    rw [hR_deriv.self_of_nhds]
    dsimp only
    rw [hA0, hB0, hdB0]
    ring
  have hd2 : deriv (deriv R) 0 = 0 :=
    second_deriv_eq_zero_of_tendsto_div_sq hR_an hR0 hdR0 hlat
  rw [hd2_val, hdA0, hd2B0, hC0, hD0] at hd2
  have hfac : 2 * L.weierstrassSigma (2 * δ) ^ 2 * L.weierstrassSigma (δ - ε) ^ 2 *
      L.weierstrassSigma (δ + ε) ^ 2 * semiDiscreteCKP2Residual L δ ε f N m x = 0 := by
    calc 2 * L.weierstrassSigma (2 * δ) ^ 2 * L.weierstrassSigma (δ - ε) ^ 2 *
          L.weierstrassSigma (δ + ε) ^ 2 * semiDiscreteCKP2Residual L δ ε f N m x
        = _ := by
          dsimp only [semiDiscreteCKP2Residual]
          ring
      _ = 0 := hd2
  have hpre : 2 * L.weierstrassSigma (2 * δ) ^ 2 * L.weierstrassSigma (δ - ε) ^ 2 *
      L.weierstrassSigma (δ + ε) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hσ2δ))
      (pow_ne_zero 2 hσdem)) (pow_ne_zero 2 hσdep)
  exact (mul_eq_zero.mp hfac).resolve_left hpre

private lemma lemniscatic_real_notMem (q : ℚ) (hq : q.den ≠ 1) :
    (q : ℂ) ∉ PeriodPair.lemniscatic.lattice := by
  have h := (PeriodPair.lemniscatic.mul_ω₁_add_mul_ω₂_mem_lattice (α := q) (β := 0)).not.mpr
    (by simp [hq])
  simpa [PeriodPair.lemniscatic_ω₁] using h

private lemma lemniscatic_im_band_notMem (x y : ℝ) (hy : ∀ k : ℤ, y ≠ k) :
    ((x : ℂ) + (y : ℂ) * Complex.I) ∉ PeriodPair.lemniscatic.lattice := by
  intro hmem
  rw [PeriodPair.mem_lattice] at hmem
  rcases hmem with ⟨k₁, k₂, hk⟩
  have him := congrArg Complex.im hk
  simp [PeriodPair.lemniscatic_ω₁, PeriodPair.lemniscatic_ω₂] at him
  exact hy k₂ him.symm

private lemma lemniscatic_small_real_notMem (a : ℝ) (ha0 : a ≠ 0) (ha1 : |a| < 1) :
    (a : ℂ) ∉ PeriodPair.lemniscatic.lattice := by
  intro hmem
  rw [PeriodPair.mem_lattice] at hmem
  rcases hmem with ⟨k₁, k₂, hk⟩
  have hre := congrArg Complex.re hk
  have him := congrArg Complex.im hk
  simp only [PeriodPair.lemniscatic_ω₁, PeriodPair.lemniscatic_ω₂, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, sub_zero, add_zero, zero_add] at hre him
  have hk2 : k₂ = 0 := by exact_mod_cast him
  subst hk2
  have hlt1 : (-1 : ℝ) < (k₁ : ℝ) := by linarith [(abs_lt.mp ha1).1]
  have hlt2 : (k₁ : ℝ) < 1 := by linarith [(abs_lt.mp ha1).2]
  have hi1 : (-1 : ℤ) < k₁ := by exact_mod_cast hlt1
  have hi2 : k₁ < (1 : ℤ) := by exact_mod_cast hlt2
  have hk0 : k₁ = 0 := by omega
  subst hk0
  simp only [Int.cast_zero] at hre
  exact ha0 hre.symm

private lemma ellipticLatticeCKPResidual_analytic_of (L : PeriodPair) (δ ε : ℂ)
    {νFn : ℂ → ℂ} {fFn : ℤ → ℤ → ℤ → ℂ → ℂ} {w : ℂ}
    (hν : AnalyticAt ℂ νFn w) (hf : ∀ a b c : ℤ, AnalyticAt ℂ (fFn a b c) w) :
    AnalyticAt ℂ (fun t ↦
      ellipticLatticeCKPResidual L δ ε (νFn t) (fun n' m' l' ↦ fFn n' m' l' t) 0 0 0) w := by
  have hs1 : AnalyticAt ℂ (fun _ : ℂ ↦ L.weierstrassSigma (ε - δ)) w := analyticAt_const
  have hs2 : AnalyticAt ℂ (fun _ : ℂ ↦ L.weierstrassSigma (ε + δ)) w := analyticAt_const
  have hs3 : AnalyticAt ℂ (fun t ↦ L.weierstrassSigma (νFn t - ε)) w :=
    (L.analyticAt_weierstrassSigma _).comp (hν.sub analyticAt_const)
  have hs4 : AnalyticAt ℂ (fun t ↦ L.weierstrassSigma (ε + νFn t)) w :=
    (L.analyticAt_weierstrassSigma _).comp (analyticAt_const.add hν)
  have hs5 : AnalyticAt ℂ (fun t ↦ L.weierstrassSigma (δ - νFn t)) w :=
    (L.analyticAt_weierstrassSigma _).comp (analyticAt_const.sub hν)
  have hs6 : AnalyticAt ℂ (fun t ↦ L.weierstrassSigma (δ + νFn t)) w :=
    (L.analyticAt_weierstrassSigma _).comp (analyticAt_const.add hν)
  simp only [ellipticLatticeCKPResidual_def, shiftN_apply, shiftM_apply, shiftL_apply, zero_add]
  refine ((((hs1.pow 2 |>.mul (hs3.pow 2)).mul (hs5.pow 2)).mul
      ((hf 0 0 0).mul (hf 1 1 1))).add
    (((hs2.pow 2 |>.mul (hs3.pow 2)).mul (hs6.pow 2)).mul
      ((hf 1 0 0).mul (hf 0 1 1)))).sub
    (((hs2.pow 2 |>.mul (hs4.pow 2)).mul (hs5.pow 2)).mul
      ((hf 0 1 0).mul (hf 1 0 1))) |>.sub
    (((hs1.pow 2 |>.mul (hs4.pow 2)).mul (hs6.pow 2)).mul
      ((hf 0 0 1).mul (hf 1 1 0))) |>.pow 2 |>.sub
    ((((analyticAt_const.mul
        (((hs1.pow 2 |>.mul (hs2.pow 2)).mul (hs5.pow 2)).mul (hs6.pow 2))).mul
      (((hs4.pow 2).mul ((hf 1 0 1).mul (hf 1 1 0))).sub
        ((hs3.pow 2).mul ((hf 1 1 1).mul (hf 1 0 0))))).mul
      (((hs4.pow 2).mul ((hf 0 0 1).mul (hf 0 1 0))).sub
        ((hs3.pow 2).mul ((hf 0 1 1).mul (hf 0 0 0))))))

private lemma ellipticLatticeCKPResidual_shift_grid (L : PeriodPair) (δ ε ν : ℂ)
    (g : ℤ → ℤ → ℤ → ℂ) (n m l n' m' l' : ℤ) :
    ellipticLatticeCKPResidual L δ ε ν
      (fun a b c ↦ g (n' + a) (m' + b) (l' + c)) n m l =
      ellipticLatticeCKPResidual L δ ε ν g (n' + n) (m' + m) (l' + l) := by
  simp only [ellipticLatticeCKPResidual_def, shiftN_apply, shiftM_apply, shiftL_apply]
  simp only [add_assoc]

private noncomputable def zeroSolitonF_lemniscatic (n m : ℤ) (x : ℂ) : ℂ :=
  PeriodPair.lemniscatic.weierstrassSigma
    (Complex.I / 3 - 2 * (n : ℂ) * (1 / 8) - 2 * (m : ℂ) * (1 / 4) - 2 * x)

private lemma lemniscatic_delta_eps_notMem :
    ((1 / 8 : ℂ) ∉ PeriodPair.lemniscatic.lattice) ∧
    ((1 / 4 : ℂ) ∉ PeriodPair.lemniscatic.lattice) ∧
    ((2 * (1 / 8 : ℂ)) ∉ PeriodPair.lemniscatic.lattice) ∧
    (((1 / 8 : ℂ) + 1 / 4) ∉ PeriodPair.lemniscatic.lattice) ∧
    (((1 / 8 : ℂ) - 1 / 4) ∉ PeriodPair.lemniscatic.lattice) := by
  have h1 : (1 / 8 : ℂ) ∉ PeriodPair.lemniscatic.lattice := by
    convert lemniscatic_real_notMem (1 / 8) (by norm_num) using 1; push_cast; ring_nf
  have h2 : (1 / 4 : ℂ) ∉ PeriodPair.lemniscatic.lattice := by
    convert lemniscatic_real_notMem (1 / 4) (by norm_num) using 1; push_cast; ring_nf
  have h3 : (2 * (1 / 8 : ℂ)) ∉ PeriodPair.lemniscatic.lattice := by
    convert lemniscatic_real_notMem (1 / 4) (by norm_num) using 1; push_cast; ring_nf
  have h4 : ((1 / 8 : ℂ) + 1 / 4) ∉ PeriodPair.lemniscatic.lattice := by
    convert lemniscatic_real_notMem (3 / 8) (by norm_num) using 1; push_cast; ring_nf
  have h5 : ((1 / 8 : ℂ) - 1 / 4) ∉ PeriodPair.lemniscatic.lattice := by
    convert lemniscatic_real_notMem (-1 / 8) (by norm_num) using 1; push_cast; ring_nf
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma zero_soliton_f_lemniscatic_res_zero_band
    (n m : ℤ) (x : ℝ) (ν : ℂ) :
    ellipticLatticeCKPResidual PeriodPair.lemniscatic (1 / 8) (1 / 4) ν
      (fun n' m' l' ↦ zeroSolitonF_lemniscatic n' m' ((x : ℂ) + (l' : ℂ) * ν)) n m 0 = 0 := by
  let L := PeriodPair.lemniscatic
  let δ : ℂ := 1 / 8
  let ε : ℂ := 1 / 4
  let g : ℂ → ℤ → ℤ → ℤ → ℂ := fun ν' n' m' l' ↦
    zeroSolitonF_lemniscatic (n + n') (m + m') ((x : ℂ) + (l' : ℂ) * ν')
  let R : ℂ → ℂ := fun ν' ↦ ellipticLatticeCKPResidual L δ ε ν' (g ν') 0 0 0
  have hR_eq : ∀ ν' : ℂ, ellipticLatticeCKPResidual L δ ε ν'
      (fun n' m' l' ↦ zeroSolitonF_lemniscatic n' m' ((x : ℂ) + (l' : ℂ) * ν')) n m 0 =
      R ν' := fun ν' ↦ by
    have hs := ellipticLatticeCKPResidual_shift_grid L δ ε ν'
      (fun n' m' l' ↦ zeroSolitonF_lemniscatic n' m' ((x : ℂ) + (l' : ℂ) * ν')) 0 0 0 n m 0
    simpa [R, g, zeroSolitonF_lemniscatic] using hs.symm
  have hR_an : AnalyticOnNhd ℂ R Set.univ := fun w _ ↦
    ellipticLatticeCKPResidual_analytic_of L δ ε analyticAt_id fun a b c ↦
      (L.analyticAt_weierstrassSigma _).comp
        (analyticAt_const.sub
          (analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul analyticAt_id))))
  have hvan : ∀ q : ℝ, 0 < q → q < 1 / 16 → R (q : ℂ) = 0 := by
    intro q hq0 hq1
    rw [← hR_eq (q : ℂ)]
    rcases lemniscatic_delta_eps_notMem with ⟨hδL, hεL, h2δL, hδεL, hδnεL⟩
    have hνL : (q : ℂ) ∉ L.lattice :=
      lemniscatic_small_real_notMem q hq0.ne' (by rw [abs_of_pos hq0]; linarith)
    have h2εL : 2 * ε ∉ L.lattice := by
      convert lemniscatic_real_notMem (1 / 2) (by norm_num) using 1
      dsimp [L, ε]; push_cast; ring_nf
    have h2νL : 2 * (q : ℂ) ∉ L.lattice := by
      rw [show (2 : ℂ) * (q : ℂ) = ((2 * q : ℝ) : ℂ) by push_cast; ring]
      exact lemniscatic_small_real_notMem (2 * q) (by linarith)
        (by rw [abs_of_pos (by linarith)]; linarith)
    have hεδL : ε + δ ∉ L.lattice := by rwa [add_comm] at hδεL
    have hενδL : ε - δ ∉ L.lattice := by
      have : ε - δ = -(δ - ε) := by ring
      rw [this, L.lattice.neg_mem_iff]; exact hδnεL
    have hνδL : (q : ℂ) + δ ∉ L.lattice := by
      rw [show (q : ℂ) + δ = ((q + 1 / 8 : ℝ) : ℂ) by dsimp [δ]; push_cast; ring]
      exact lemniscatic_small_real_notMem (q + 1 / 8) (by linarith)
        (by rw [abs_of_pos (by linarith)]; linarith)
    have hνnδL : (q : ℂ) - δ ∉ L.lattice := by
      rw [show (q : ℂ) - δ = ((q - 1 / 8 : ℝ) : ℂ) by dsimp [δ]; push_cast; ring]
      exact lemniscatic_small_real_notMem (q - 1 / 8) (by linarith)
        (by rw [abs_lt]; constructor <;> linarith)
    have hενL : ε + (q : ℂ) ∉ L.lattice := by
      rw [show ε + (q : ℂ) = ((1 / 4 + q : ℝ) : ℂ) by dsimp [ε]; push_cast; ring]
      exact lemniscatic_small_real_notMem (1 / 4 + q) (by linarith)
        (by rw [abs_lt]; constructor <;> linarith)
    have hνεL : (q : ℂ) - ε ∉ L.lattice := by
      rw [show (q : ℂ) - ε = ((q - 1 / 4 : ℝ) : ℂ) by dsimp [ε]; push_cast; ring]
      exact lemniscatic_small_real_notMem (q - 1 / 4) (by linarith)
        (by rw [abs_lt]; constructor <;> linarith)
    let ξ₀ : ℂ := Complex.I / 3 - 2 * (x : ℂ)
    have hnot_ckp : ∀ (s : ℂ), s.im = 0 → ∀ n' m' l' : ℤ,
        ckpParam ξ₀ δ ε (q : ℂ) n' m' l' + s ∉ L.lattice := by
      intro s hs n' m' l'
      have heq : ckpParam ξ₀ δ ε (q : ℂ) n' m' l' + s =
          (((-2 * x - 2 * (n' : ℝ) * (1 / 8) - 2 * (m' : ℝ) * (1 / 4) -
              2 * (l' : ℝ) * q + s.re : ℝ) : ℂ)) +
            (((1 / 3 : ℝ) : ℂ)) * Complex.I := by
        simp only [ckpParam_def, ξ₀, δ, ε]
        apply Complex.ext
        · simp
        · simp [hs]
      rw [heq]
      exact lemniscatic_im_band_notMem _ (1 / 3) (fun k hk ↦ by
        have h1 : (3 : ℤ) * k = 1 := by exact_mod_cast (by linarith : (3 : ℝ) * (k : ℝ) = 1)
        omega)
    let A0 : Matrix (Fin 0) (Fin 0) ℂ := Matrix.of fun i _ ↦ Fin.elim0 i
    have h0sol := isEllipticLatticeCKP_solitonF (N := 0) L ξ₀ δ ε (q : ℂ)
      Fin.elim0 Fin.elim0 A0 (by ext i; exact Fin.elim0 i)
      hδL hεL hνL h2δL h2εL h2νL hεδL hενδL hνδL hνnδL hενL hνεL
      (fun n' m' l' ↦ by simpa using hnot_ckp 0 (by simp) n' m' l')
      (fun n' m' l' ↦ by
        simpa [sub_eq_add_neg] using hnot_ckp (-δ) (by simp [δ]) n' m' l')
      (fun n' m' l' ↦ by
        simpa [sub_eq_add_neg] using hnot_ckp (-ε) (by simp [ε]) n' m' l')
      (fun n' m' l' ↦ by
        simpa [sub_eq_add_neg] using hnot_ckp (-(q : ℂ)) (by simp) n' m' l')
      (fun n' m' l' ↦ by
        simpa [sub_eq_add_neg, add_assoc] using hnot_ckp (-δ + ε) (by simp [δ, ε]) n' m' l')
      (fun n' m' l' ↦ by
        simpa [sub_eq_add_neg, add_assoc] using hnot_ckp (-δ + q) (by simp [δ]) n' m' l')
      (fun n' m' l' ↦ by
        simpa [add_assoc] using hnot_ckp (ε + q) (by simp [ε]) n' m' l')
      (fun n' m' l' ↦ hnot_ckp ε (by simp [ε]) n' m' l')
      (fun n' m' l' ↦ hnot_ckp q (by simp) n' m' l')
      (fun n' m' l' ↦ by
        simpa [sub_eq_add_neg, add_assoc] using hnot_ckp (-ε + q) (by simp [ε]) n' m' l')
      (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
      (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
      (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
      (fun _ _ _ i ↦ Fin.elim0 i) (fun _ _ _ i ↦ Fin.elim0 i) (fun _ _ _ i ↦ Fin.elim0 i)
      (fun _ _ _ i ↦ Fin.elim0 i) (fun _ _ _ i ↦ Fin.elim0 i) (fun _ _ _ i ↦ Fin.elim0 i)
      (fun _ _ _ ↦ by simp [Matrix.det_isEmpty])
    have heq_f : solitonF L ξ₀ δ ε (q : ℂ) Fin.elim0 Fin.elim0 A0 =
        fun n' m' l' : ℤ ↦ zeroSolitonF_lemniscatic n' m' ((x : ℂ) + (l' : ℂ) * (q : ℂ)) := by
      ext n' m' l'
      rw [solitonF_def, solitonTau_def, Matrix.det_isEmpty, mul_one]
      dsimp only [zeroSolitonF_lemniscatic, ξ₀]
      rw [ckpParam_def]
      congr 1
      ring
    rw [heq_f] at h0sol
    exact h0sol n m 0
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), R w = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let t : ℝ := min (r / 2) (1 / 32)
    have ht_pos : 0 < t := lt_min (by positivity) (by norm_num)
    have ht_lt_r : t < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ht_lt_16 : t < 1 / 16 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨(t : ℂ), hr_sub ⟨?_, ?_⟩, hvan t ht_pos ht_lt_16⟩
    · simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le]
      exact ht_lt_r
    · simp [ht_pos.ne']
  have hzero : R = (0 : ℂ → ℂ) := hR_an.eq_of_frequently_eq analyticOnNhd_const hfreq
  rw [hR_eq]
  exact congrFun hzero ν

private lemma zero_soliton_f_lemniscatic_res_zero :
    (∀ n m : ℤ, ∀ x : ℂ, AnalyticAt ℂ (zeroSolitonF_lemniscatic n m) x) ∧
    (∀ n m : ℤ, ∀ x ν : ℂ,
      ellipticLatticeCKPResidual PeriodPair.lemniscatic (1 / 8) (1 / 4) ν
        (fun n' m' l' ↦ zeroSolitonF_lemniscatic n' m' (x + (l' : ℂ) * ν)) n m 0 = 0) ∧
    (∀ N m : ℤ, ∀ x q : ℂ,
      ellipticLatticeCKPResidual PeriodPair.lemniscatic (1 / 8) (1 / 4) (1 / 8 + q)
        (fun n' m' l' ↦ zeroSolitonF_lemniscatic (n' + l') m' (x + (l' : ℂ) * q)) N m 0 = 0) := by
  let L := PeriodPair.lemniscatic
  let δ : ℂ := 1 / 8
  let ε : ℂ := 1 / 4
  have hf_an : ∀ n m : ℤ, ∀ x : ℂ, AnalyticAt ℂ (zeroSolitonF_lemniscatic n m) x := fun n m x ↦
    (L.analyticAt_weierstrassSigma _).comp
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
  have hzero_gen : ∀ n m : ℤ, ∀ x ν : ℂ,
      ellipticLatticeCKPResidual L δ ε ν
        (fun n' m' l' ↦ zeroSolitonF_lemniscatic n' m' (x + (l' : ℂ) * ν)) n m 0 = 0 := by
    intro n m x ν
    let G : ℂ → ℂ := fun z ↦
      ellipticLatticeCKPResidual L δ ε ν
        (fun n' m' l' ↦ zeroSolitonF_lemniscatic (n + n') (m + m') (z + (l' : ℂ) * ν)) 0 0 0
    have hG_eq : ∀ z : ℂ, ellipticLatticeCKPResidual L δ ε ν
        (fun n' m' l' ↦ zeroSolitonF_lemniscatic n' m' (z + (l' : ℂ) * ν)) n m 0 = G z :=
      fun z ↦ by
        have hs := ellipticLatticeCKPResidual_shift_grid L δ ε ν
          (fun n' m' l' ↦ zeroSolitonF_lemniscatic n' m' (z + (l' : ℂ) * ν)) 0 0 0 n m 0
        simpa [G, zeroSolitonF_lemniscatic] using hs.symm
    have hG_an : AnalyticOnNhd ℂ G Set.univ := fun w _ ↦
      ellipticLatticeCKPResidual_analytic_of L δ ε analyticAt_const fun a b c ↦
        (L.analyticAt_weierstrassSigma _).comp
          (analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.add analyticAt_const)))
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G z = 0 := by
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp hU
      let t : ℝ := min (r / 2) (1 / 24)
      have ht_pos : 0 < t := lt_min (by positivity) (by norm_num)
      have ht_lt_r : t < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have ht_lt_12 : |t| < 1 / 12 := by
        rw [abs_of_pos ht_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      refine ⟨(t : ℂ), hr_sub ⟨?_, ?_⟩, ?_⟩
      · simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg ht_pos.le]
        exact ht_lt_r
      · simp [ht_pos.ne']
      · rw [← hG_eq (t : ℂ)]
        exact zero_soliton_f_lemniscatic_res_zero_band n m t ν
    have hzero : G = (0 : ℂ → ℂ) := hG_an.eq_of_frequently_eq analyticOnNhd_const hfreq
    rw [hG_eq]
    exact congrFun hzero x
  refine ⟨hf_an, hzero_gen, ?_⟩
  intro N m x q
  have h1 := hzero_gen N m x (δ + q)
  have heq : (fun n' m' l' : ℤ ↦ zeroSolitonF_lemniscatic (n' + l') m' (x + (l' : ℂ) * q)) =
      fun n' m' l' : ℤ ↦ zeroSolitonF_lemniscatic n' m' (x + (l' : ℂ) * (δ + q)) := by
    ext n' m' l'
    simp only [zeroSolitonF_lemniscatic]
    congr 1
    push_cast
    ring
  rw [heq]
  exact h1

/-- Non-vacuity witness on `PeriodPair.lemniscatic` for the first semi-discrete CKP equation
(`\eqref{eq:semi-CKP-f-1}`): the $0$-soliton $\sigma$-function
$f_{n,m}(x) = \sigma_{\mathrm{lemniscatic}}(i/3 - 2n\delta - 2m\varepsilon - 2x)$
at $(\delta, \varepsilon) = (1/8, 1/4)$ is entire, everywhere nonzero at $x = 0$, non-constant
in $x$ (`f 0 0 0 ≠ f 0 0 (Complex.I / 6)`), satisfies the $o(\nu^2)$ continuum-limit hypothesis
of `semiDiscreteCKP1_of_ellipticLatticeCKP`, and solves `IsSemiDiscreteCKP1`. -/
theorem isSemiDiscreteCKP1_lemniscatic_witness :
    let L := PeriodPair.lemniscatic
    let δ : ℂ := 1 / 8
    let ε : ℂ := 1 / 4
    let f : ℤ → ℤ → ℂ → ℂ :=
      fun n m x ↦ L.weierstrassSigma (Complex.I / 3 - 2 * n * δ - 2 * m * ε - 2 * x)
    IsSemiDiscreteCKP1 L δ ε f ∧
    (∀ n m : ℤ, f n m 0 ≠ 0) ∧
    f 0 0 0 ≠ f 0 0 (Complex.I / 6) ∧
    (∀ (n m : ℤ) (x : ℂ),
      (∀ n' m' : ℤ, AnalyticAt ℂ (f n' m') x) ∧
      Tendsto (fun ν : ℂ ↦
        ellipticLatticeCKPResidual L δ ε ν
          (fun n' m' l' ↦ f n' m' (x + (l' : ℂ) * ν)) n m 0 / ν ^ 2)
        (𝓝[≠] 0) (𝓝 0)) := by
  rcases lemniscatic_delta_eps_notMem with ⟨hδ, hε, _, _, _⟩
  rcases zero_soliton_f_lemniscatic_res_zero with ⟨hf_an, hres1, _⟩
  have hhyp : ∀ (n m : ℤ) (x : ℂ),
      (∀ n' m' : ℤ, AnalyticAt ℂ (zeroSolitonF_lemniscatic n' m') x) ∧
      Tendsto (fun ν : ℂ ↦
        ellipticLatticeCKPResidual PeriodPair.lemniscatic (1 / 8) (1 / 4) ν
          (fun n' m' l' ↦ zeroSolitonF_lemniscatic n' m' (x + (l' : ℂ) * ν)) n m 0 / ν ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
    intro n m x
    refine ⟨fun n' m' ↦ hf_an n' m' x, ?_⟩
    have hzero : (fun ν : ℂ ↦
        ellipticLatticeCKPResidual PeriodPair.lemniscatic (1 / 8) (1 / 4) ν
          (fun n' m' l' ↦ zeroSolitonF_lemniscatic n' m' (x + (l' : ℂ) * ν)) n m 0 / ν ^ 2) =
        0 := by
      ext ν
      change ellipticLatticeCKPResidual PeriodPair.lemniscatic (1 / 8) (1 / 4) ν
          (fun n' m' l' ↦ zeroSolitonF_lemniscatic n' m' (x + (l' : ℂ) * ν)) n m 0 / ν ^ 2 = 0
      rw [hres1 n m x ν, zero_div]
    rw [hzero]
    exact tendsto_const_nhds
  have hsol : IsSemiDiscreteCKP1 PeriodPair.lemniscatic (1 / 8) (1 / 4)
      zeroSolitonF_lemniscatic := fun n m x ↦ by
    obtain ⟨han, hlat⟩ := hhyp n m x
    exact semiDiscreteCKP1_of_ellipticLatticeCKP PeriodPair.lemniscatic hδ hε
      zeroSolitonF_lemniscatic n m x han hlat
  have hne : ∀ n m : ℤ, zeroSolitonF_lemniscatic n m 0 ≠ 0 := fun n m ↦ by
    apply mt (PeriodPair.lemniscatic.weierstrassSigma_eq_zero_iff _).mp
    have heq : Complex.I / 3 - 2 * (n : ℂ) * (1 / 8) - 2 * (m : ℂ) * (1 / 4) - 2 * 0 =
        (((-2 * (n : ℝ) * (1 / 8) - 2 * (m : ℝ) * (1 / 4) : ℝ) : ℂ)) +
          (((1 / 3 : ℝ) : ℂ)) * Complex.I := by
      apply Complex.ext
      · simp
      · simp
    rw [heq]
    exact lemniscatic_im_band_notMem _ (1 / 3) (fun k hk ↦ by
      have h1 : (3 : ℤ) * k = 1 := by exact_mod_cast (by linarith : (3 : ℝ) * (k : ℝ) = 1)
      omega)
  have hnonconst : zeroSolitonF_lemniscatic 0 0 0 ≠
      zeroSolitonF_lemniscatic 0 0 (Complex.I / 6) := by
    have h0ne := hne 0 0
    have hz : zeroSolitonF_lemniscatic 0 0 (Complex.I / 6) = 0 := by
      have harg : Complex.I / 3 - 2 * ((0 : ℤ) : ℂ) * (1 / 8) -
          2 * ((0 : ℤ) : ℂ) * (1 / 4) - 2 * (Complex.I / 6) = 0 := by ring
      dsimp only [zeroSolitonF_lemniscatic]
      rw [harg, PeriodPair.lemniscatic.weierstrassSigma_zero]
    rw [hz]
    exact h0ne
  exact ⟨hsol, hne, hnonconst, hhyp⟩

/-- Non-vacuity witness on `PeriodPair.lemniscatic` for the second semi-discrete CKP equation
(`\eqref{eq:semi-CKP-f-2}`): the same $0$-soliton $\sigma$-function
$f_{N,m}(x) = \sigma_{\mathrm{lemniscatic}}(i/3 - 2N\delta - 2m\varepsilon - 2x)$
at $(\delta, \varepsilon) = (1/8, 1/4)$ is entire, everywhere nonzero at $x = 0$, non-constant
in $x$ (`f 0 0 0 ≠ f 0 0 (Complex.I / 6)`), satisfies the $o(q^2)$ skew continuum-limit
hypothesis of `semiDiscreteCKP2_of_ellipticLatticeCKP`, and solves `IsSemiDiscreteCKP2`. -/
theorem isSemiDiscreteCKP2_lemniscatic_witness :
    let L := PeriodPair.lemniscatic
    let δ : ℂ := 1 / 8
    let ε : ℂ := 1 / 4
    let f : ℤ → ℤ → ℂ → ℂ :=
      fun N m x ↦ L.weierstrassSigma (Complex.I / 3 - 2 * N * δ - 2 * m * ε - 2 * x)
    IsSemiDiscreteCKP2 L δ ε f ∧
    (∀ N m : ℤ, f N m 0 ≠ 0) ∧
    f 0 0 0 ≠ f 0 0 (Complex.I / 6) ∧
    (∀ (N m : ℤ) (x : ℂ),
      (∀ N' m' : ℤ, AnalyticAt ℂ (f N' m') x) ∧
      Tendsto (fun q : ℂ ↦
        ellipticLatticeCKPResidual L δ ε (δ + q)
          (fun n' m' l' ↦ f (n' + l') m' (x + (l' : ℂ) * q)) N m 0 / q ^ 2)
        (𝓝[≠] 0) (𝓝 0)) := by
  rcases lemniscatic_delta_eps_notMem with ⟨_, _, h2δ, hdep, hdem⟩
  rcases zero_soliton_f_lemniscatic_res_zero with ⟨hf_an, _, hres2⟩
  rcases isSemiDiscreteCKP1_lemniscatic_witness with ⟨_, hne, hnonconst, _⟩
  have hhyp : ∀ (N m : ℤ) (x : ℂ),
      (∀ N' m' : ℤ, AnalyticAt ℂ (zeroSolitonF_lemniscatic N' m') x) ∧
      Tendsto (fun q : ℂ ↦
        ellipticLatticeCKPResidual PeriodPair.lemniscatic (1 / 8) (1 / 4) (1 / 8 + q)
          (fun n' m' l' ↦ zeroSolitonF_lemniscatic (n' + l') m' (x + (l' : ℂ) * q)) N m 0 /
            q ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
    intro N m x
    refine ⟨fun N' m' ↦ hf_an N' m' x, ?_⟩
    have hzero : (fun q : ℂ ↦
        ellipticLatticeCKPResidual PeriodPair.lemniscatic (1 / 8) (1 / 4) (1 / 8 + q)
          (fun n' m' l' ↦ zeroSolitonF_lemniscatic (n' + l') m' (x + (l' : ℂ) * q)) N m 0 /
            q ^ 2) = 0 := by
      ext q
      change ellipticLatticeCKPResidual PeriodPair.lemniscatic (1 / 8) (1 / 4) (1 / 8 + q)
          (fun n' m' l' ↦ zeroSolitonF_lemniscatic (n' + l') m' (x + (l' : ℂ) * q)) N m 0 /
            q ^ 2 = 0
      rw [hres2 N m x q, zero_div]
    rw [hzero]
    exact tendsto_const_nhds
  have hsol : IsSemiDiscreteCKP2 PeriodPair.lemniscatic (1 / 8) (1 / 4)
      zeroSolitonF_lemniscatic := fun N m x ↦ by
    obtain ⟨han, hlat⟩ := hhyp N m x
    exact semiDiscreteCKP2_of_ellipticLatticeCKP PeriodPair.lemniscatic h2δ hdep hdem
      zeroSolitonF_lemniscatic N m x han hlat
  exact ⟨hsol, hne, hnonconst, hhyp⟩

end Papers.arxiv_2511_18300

end
