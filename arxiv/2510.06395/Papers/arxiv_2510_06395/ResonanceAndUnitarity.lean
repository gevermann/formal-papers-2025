module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Lawrie, Oliver M. Brown, "A
   Flux-Tunable Discrete Angular Filter", arXiv:2510.06395 (v2),
   https://arxiv.org/abs/2510.06395, DOI: https://doi.org/10.12693/APhysPolA.148.S25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06395.ScatteringMatrix
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy Conservation, Unitarity, Resonance Filter Profile, and Flux-Tunable Steering

This module formalizes Section 3 and the unitarity/pass-band analysis of Lawrie and Brown
(`arXiv:2510.06395v2`, `apssamp.tex`):

1. **Energy conservation & unitarity ($S_\mu \in U(2)$)**: For real parameters
   $k, \ell_\mu, \kappa_y, \ell, \Phi, \lambda \in \mathbb{R}$ ($k \ne 0$, $D_\mu \ne 0$),
   $$|r_\mu|^2 + |t_\mu|^2 = 1, \qquad r_\mu \overline{t_\mu} + t_\mu \overline{r_\mu} = 0,$$
   and hence the filter scattering matrix $S_\mu$ lies in `Matrix.unitaryGroup (Fin 2) ℂ`.
2. **Resonance limit ($k\ell_\mu \to p\pi$) & Kronecker-delta angular filter (Eq.
   (`\ref{Binary Transmission}`))**:
   - Away from the discrete wave-vector lattice $\kappa_y^{(q)} = \frac{\Phi + q\pi}{\mu \ell}$
     (more precisely when $\cos(\kappa_y\mu\ell - \Phi) \ne (-1)^p$),
     $\lim_{k\ell_\mu \to p\pi} t_\mu = 0$ (complete reflection / stop-band).
   - At the discrete pass-band $\kappa_y = \frac{\Phi + q\pi}{\mu \ell}$ with $p \equiv q \pmod 2$,
     $\cos(\kappa_y\mu\ell - \Phi) = (-1)^q = (-1)^p$, and taking $k\ell_\mu \to p\pi$ yields
     $$\lim_{k\ell_\mu \to p\pi} t_\mu = \frac{2ik}{2ik - \lambda},$$
     matching the transmission coefficient of a single 2-valent $\delta$-vertex.
   - **Errata / counterexample**: when $p \not\equiv q \pmod 2$ (for example $p = 0$, $q = 1$,
     so $k\ell_\mu \to 0$ and $\kappa_y \mu \ell - \Phi = \pi$), $\cos(\kappa_y\mu\ell - \Phi) -
     \cos(p\pi) = -2 \ne 0$, so the resonance limit vanishes rather than equaling
     $2ik / (2ik - \lambda)$ (`resonance_parity_mismatch_counterexample`).
3. **Recovery of the non-magnetic filter ($\lambda = \Phi = 0$) & arbitrary tunability**:
   - When $\lambda = 0$ and $\Phi = 0$, the resonant pass-band $\kappa_y^{(q)} = q\pi/(\mu\ell)$
     gives symmetric pairs $\pm\kappa_y^{(q)}$ with unit transmittance $|t_\mu|^2 = 1$.
   - For arbitrary $\theta_{\mathrm{target}}$ (with $k \sin\theta_{\mathrm{target}} = \kappa_y$)
     and target amplitude $\alpha \in [0, 1)$, choosing
     $\Phi = k \sin\theta_{\mathrm{target}}\,\mu\ell - q\pi$ steers the resonant pass-band to
     $\kappa_y$, while choosing $\lambda \in \mathbb{R}$ achieves any resonant transmittance
     $|t_{\mathrm{res}}|^2 = \frac{4k^2}{4k^2 + \lambda^2} \in (0, 1]$
     (including $\frac{1}{2}$ at $\lambda = 2k$ as in Fig. 2(d)).

## Main declarations

- `filterTrans_normSq_add_refl_normSq`, `filterRefl_mul_conj_filterTrans_eq_zero`,
  `schurLeadScattering_mem_unitaryGroup`
- `filterTrans_tendsto_zero_off_passband`, `filterTrans_tendsto_passband`,
  `valencyTwoVertexTau`, `resonance_parity_mismatch_counterexample`
- `nonmagnetic_symmetric_unit_transmission`, `flux_tuning_steers_to_wavevector`,
  `valencyTwoVertexTau_normSq`, `delta_tuning_achieves_transmittance`

## Source correspondence

- `apssamp.tex`:
  - Section 2 (`\ref{eq: Transmission Definition}`, lines 333–346): $r_\mu = t_\mu - 1$, unitarity
    and energy conservation.
  - Section 3 (`\label{Binary Transmission}`, lines 349–366): resonance limit $k\ell_\mu \to p\pi$,
    $\kappa_y^{(q)} = (\Phi + q\pi)/(\mu\ell)$, valency-$2$ amplitude scaling $2ik/(2ik - \lambda)$,
    recovery of the non-magnetic filter at $\lambda = \Phi = 0$, and arbitrary steering/amplitude
    tunability (illustrated in Fig. 2(a)–(d)).
-/

public section

namespace Papers.arxiv_2510_06395

open Complex Matrix Filter Topology

/-! ### 1. Energy Conservation and Unitarity of $S_\mu$ -/

private lemma filterDenom_eq_re_add_im_mul_I (k ℓ_μ κ_y ℓ Φ lam : ℝ) (μ : ℕ) (hk : k ≠ 0) :
    let d := Real.cos (κ_y * (μ : ℝ) * ℓ - Φ) - Real.cos (k * ℓ_μ) -
      Real.sin (k * ℓ_μ) * (lam / (2 * k))
    let s := Real.sin (k * ℓ_μ)
    filterDenom k ℓ_μ κ_y ℓ Φ μ (lam : ℂ) = (d : ℂ) + (s : ℂ) * I := by
  intro d s
  rw [filterDenom_def]
  have hkC : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hterm : I * ((Real.sin (k * ℓ_μ) : ℝ) : ℂ) * (1 - (lam : ℂ) / (2 * I * (k : ℂ))) =
      -((Real.sin (k * ℓ_μ) * (lam / (2 * k)) : ℝ) : ℂ) +
        ((Real.sin (k * ℓ_μ) : ℝ) : ℂ) * I := by
    simp only [ofReal_mul, ofReal_div, ofReal_ofNat]
    field_simp [hkC, I_ne_zero]
    ring
  rw [hterm]
  simp only [d, s, ofReal_sub]
  ring

/-- Energy conservation (lossless unitarity relation) for real $\lambda \in \mathbb{R}$:
$$|r_\mu|^2 + |t_\mu|^2 = 1$$
whenever $k \ne 0$ and $D_\mu \ne 0$. -/
theorem filterTrans_normSq_add_refl_normSq {k ℓ_μ κ_y ℓ Φ lam : ℝ} {μ : ℕ}
    (hk : k ≠ 0) (hD : filterDenom k ℓ_μ κ_y ℓ Φ μ (lam : ℂ) ≠ 0) :
    Complex.normSq (filterRefl k ℓ_μ κ_y ℓ Φ μ (lam : ℂ)) +
      Complex.normSq (filterTrans k ℓ_μ κ_y ℓ Φ μ (lam : ℂ)) = 1 := by
  set D := filterDenom k ℓ_μ κ_y ℓ Φ μ (lam : ℂ)
  set s := Real.sin (k * ℓ_μ)
  set d := Real.cos (κ_y * (μ : ℝ) * ℓ - Φ) - Real.cos (k * ℓ_μ) - s * (lam / (2 * k))
  have hD_eq : D = (d : ℂ) + (s : ℂ) * I :=
    filterDenom_eq_re_add_im_mul_I k ℓ_μ κ_y ℓ Φ lam μ hk
  have hD_normSq : Complex.normSq D = d ^ 2 + s ^ 2 := by
    rw [hD_eq]
    simp [Complex.normSq_add_mul_I, sq]
  have hD_ns_ne : Complex.normSq D ≠ 0 := by
    rw [ne_eq, Complex.normSq_eq_zero]
    exact hD
  have ht : filterTrans k ℓ_μ κ_y ℓ Φ μ (lam : ℂ) = ((s : ℂ) * I) / D := by
    rw [filterTrans_def, mul_comm I (s : ℂ)]
  have hr : filterRefl k ℓ_μ κ_y ℓ Φ μ (lam : ℂ) = (-(d : ℂ)) / D := by
    rw [filterRefl_def, ht]
    calc
      ((s : ℂ) * I) / D - 1 = (((s : ℂ) * I) - D) / D := by field_simp [hD]
      _ = (-(d : ℂ)) / D := by rw [hD_eq]; ring
  rw [ht, hr, Complex.normSq_div, Complex.normSq_div]
  have hns_sI : Complex.normSq ((s : ℂ) * I) = s ^ 2 := by
    simpa [zero_add, zero_pow] using (Complex.normSq_add_mul_I 0 s)
  have hns_negd : Complex.normSq (-(d : ℂ)) = d ^ 2 := by
    rw [Complex.normSq_neg, Complex.normSq_ofReal, sq]
  rw [hns_sI, hns_negd, hD_normSq]
  rw [← add_div, div_self]
  rw [← hD_normSq]
  exact hD_ns_ne

/-- Orthogonality of reflection and transmission channels for real $\lambda \in \mathbb{R}$:
$$r_\mu \overline{t_\mu} + t_\mu \overline{r_\mu} = 0$$
whenever $k \ne 0$ and $D_\mu \ne 0$. -/
theorem filterRefl_mul_conj_filterTrans_eq_zero {k ℓ_μ κ_y ℓ Φ lam : ℝ} {μ : ℕ}
    (hk : k ≠ 0) (hD : filterDenom k ℓ_μ κ_y ℓ Φ μ (lam : ℂ) ≠ 0) :
    filterRefl k ℓ_μ κ_y ℓ Φ μ (lam : ℂ) *
        star (filterTrans k ℓ_μ κ_y ℓ Φ μ (lam : ℂ)) +
      filterTrans k ℓ_μ κ_y ℓ Φ μ (lam : ℂ) *
        star (filterRefl k ℓ_μ κ_y ℓ Φ μ (lam : ℂ)) = 0 := by
  set D := filterDenom k ℓ_μ κ_y ℓ Φ μ (lam : ℂ)
  set s := Real.sin (k * ℓ_μ)
  set d := Real.cos (κ_y * (μ : ℝ) * ℓ - Φ) - Real.cos (k * ℓ_μ) - s * (lam / (2 * k))
  have hD_eq : D = (d : ℂ) + (s : ℂ) * I :=
    filterDenom_eq_re_add_im_mul_I k ℓ_μ κ_y ℓ Φ lam μ hk
  have ht : filterTrans k ℓ_μ κ_y ℓ Φ μ (lam : ℂ) = ((s : ℂ) * I) / D := by
    rw [filterTrans_def, mul_comm I (s : ℂ)]
  have hr : filterRefl k ℓ_μ κ_y ℓ Φ μ (lam : ℂ) = (-(d : ℂ)) / D := by
    rw [filterRefl_def, ht]
    calc
      ((s : ℂ) * I) / D - 1 = (((s : ℂ) * I) - D) / D := by field_simp [hD]
      _ = (-(d : ℂ)) / D := by rw [hD_eq]; ring
  have hstar_sI : star ((s : ℂ) * I) = -((s : ℂ) * I) := by
    simp [star_mul]
    ring
  have hstar_negd : star (-(d : ℂ)) = -(d : ℂ) := by simp
  rw [ht, hr]
  simp only [star_div₀, hstar_sI, hstar_negd]
  have hD_star : star D ≠ 0 := by simp [hD]
  field_simp [hD, hD_star]
  ring

/-- Unitarity of the filter lead scattering matrix: for all real parameters with $k \ne 0$ and
$D_\mu \ne 0$, `schurLeadScattering (vertexTau k lam) (bondPhaseMat k ℓ_μ κ_y ℓ Φ μ)` belongs
to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem schurLeadScattering_mem_unitaryGroup {k ℓ_μ κ_y ℓ Φ lam : ℝ} {μ : ℕ}
    (hk : k ≠ 0) (hD : filterDenom k ℓ_μ κ_y ℓ Φ μ (lam : ℂ) ≠ 0) :
    schurLeadScattering (vertexTau k (lam : ℂ)) (bondPhaseMat k ℓ_μ κ_y ℓ Φ μ) ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
  have h4k := four_I_mul_k_sub_ofReal_ne_zero hk lam
  rw [schurLeadScattering_eq_matrix hk h4k hD, Matrix.mem_unitaryGroup_iff]
  set t := filterTrans k ℓ_μ κ_y ℓ Φ μ (lam : ℂ)
  set r := filterRefl k ℓ_μ κ_y ℓ Φ μ (lam : ℂ)
  have hnorm : ((Complex.normSq r + Complex.normSq t : ℝ) : ℂ) = 1 := by
    rw [filterTrans_normSq_add_refl_normSq hk hD, ofReal_one]
  have hnorm_eq : r * star r + t * star t = 1 := by
    have h1 : r * star r = (Complex.normSq r : ℂ) := Complex.mul_conj r
    have h2 : t * star t = (Complex.normSq t : ℂ) := Complex.mul_conj t
    rw [h1, h2, ← ofReal_add, hnorm]
  have horth : r * star t + t * star r = 0 :=
    filterRefl_mul_conj_filterTrans_eq_zero hk hD
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_two, ↓reduceIte]
  · exact hnorm_eq
  · exact horth
  · rw [add_comm]
    exact horth
  · rw [add_comm]
    exact hnorm_eq

/-! ### 2. Resonance Limit ($k\ell_\mu \to p\pi$) and Kronecker-Delta Angular Filter -/

/-- Exact transmission coefficient of a $2$-valent $\delta$-vertex
(Eq. (`\ref{Binary Transmission}`)): $\tau_2(k; \lambda) = \frac{2ik}{2ik - \lambda}$. -/
@[expose] noncomputable def valencyTwoVertexTau (k : ℝ) (lam : ℂ) : ℂ :=
  (2 * I * (k : ℂ)) / (2 * I * (k : ℂ) - lam)

lemma valencyTwoVertexTau_def (k : ℝ) (lam : ℂ) :
    valencyTwoVertexTau k lam = (2 * I * (k : ℂ)) / (2 * I * (k : ℂ) - lam) := rfl

lemma two_I_mul_k_sub_ofReal_ne_zero {k : ℝ} (hk : k ≠ 0) (lam : ℝ) :
    2 * I * (k : ℂ) - (lam : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [sub_im, mul_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat, mul_zero, add_zero,
    I_re, I_im, mul_one, sub_zero, zero_im] at him
  exact hk (by linarith)

/-- Off the discrete pass-band (whenever $\cos(\kappa_y\mu\ell - \Phi) \ne (-1)^p$),
$\lim_{\ell_\mu \to p\pi/k} t_\mu(k, \ell_\mu, \kappa_y, \ell, \Phi, \mu, \lambda) = 0$
(stop-band case of Eq. (`\ref{Binary Transmission}`)). Here we vary $\ell_\mu \to p\pi/k$ with
fixed $k \ne 0$ so $k\ell_\mu \to p\pi$. -/
theorem filterTrans_tendsto_zero_off_passband {k κ_y ℓ Φ : ℝ} {μ : ℕ} {lam : ℂ} {p : ℤ}
    (hk : k ≠ 0) (hcos : Real.cos (κ_y * (μ : ℝ) * ℓ - Φ) ≠ (-1 : ℝ) ^ p) :
    Filter.Tendsto
      (fun ℓ_μ : ℝ ↦ filterTrans k ℓ_μ κ_y ℓ Φ μ lam)
      (𝓝 ((p : ℝ) * Real.pi / k))
      (𝓝 0) := by
  have hcont_arg : Continuous (fun ℓ_μ : ℝ ↦ k * ℓ_μ) := continuous_const.mul continuous_id
  have hlim_arg : Filter.Tendsto (fun ℓ_μ : ℝ ↦ k * ℓ_μ)
      (𝓝 ((p : ℝ) * Real.pi / k)) (𝓝 ((p : ℝ) * Real.pi)) := by
    have hmul : k * ((p : ℝ) * Real.pi / k) = (p : ℝ) * Real.pi :=
      mul_div_cancel₀ _ hk
    conv_rhs => rw [← hmul]
    exact hcont_arg.continuousAt.tendsto
  have hsin_lim : Filter.Tendsto (fun ℓ_μ : ℝ ↦ Real.sin (k * ℓ_μ))
      (𝓝 ((p : ℝ) * Real.pi / k)) (𝓝 0) := by
    have hsin_p : Real.sin ((p : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi p
    rw [← hsin_p]
    exact (Real.continuous_sin.continuousAt.tendsto.comp hlim_arg : _)
  have hcos_lim : Filter.Tendsto (fun ℓ_μ : ℝ ↦ Real.cos (k * ℓ_μ))
      (𝓝 ((p : ℝ) * Real.pi / k)) (𝓝 ((-1 : ℝ) ^ p)) := by
    have hcos_p : Real.cos ((p : ℝ) * Real.pi) = (-1 : ℝ) ^ p := Real.cos_int_mul_pi p
    rw [← hcos_p]
    exact (Real.continuous_cos.continuousAt.tendsto.comp hlim_arg : _)
  have hnum_lim : Filter.Tendsto
      (fun ℓ_μ : ℝ ↦ I * ((Real.sin (k * ℓ_μ) : ℝ) : ℂ))
      (𝓝 ((p : ℝ) * Real.pi / k)) (𝓝 0) := by
    have h1 := Filter.Tendsto.ofReal hsin_lim
    simpa [mul_zero] using (tendsto_const_nhds (x := I)).mul h1
  have hden_lim : Filter.Tendsto
      (fun ℓ_μ : ℝ ↦ filterDenom k ℓ_μ κ_y ℓ Φ μ lam)
      (𝓝 ((p : ℝ) * Real.pi / k))
      (𝓝 (((Real.cos (κ_y * (μ : ℝ) * ℓ - Φ) - (-1 : ℝ) ^ p : ℝ) : ℂ))) := by
    have hdiff : Filter.Tendsto
        (fun ℓ_μ : ℝ ↦ ((Real.cos (κ_y * (μ : ℝ) * ℓ - Φ) - Real.cos (k * ℓ_μ) : ℝ) : ℂ))
        (𝓝 ((p : ℝ) * Real.pi / k))
        (𝓝 (((Real.cos (κ_y * (μ : ℝ) * ℓ - Φ) - (-1 : ℝ) ^ p : ℝ) : ℂ))) :=
      Filter.Tendsto.ofReal ((tendsto_const_nhds).sub hcos_lim)
    have him : Filter.Tendsto
        (fun ℓ_μ : ℝ ↦ I * ((Real.sin (k * ℓ_μ) : ℝ) : ℂ) * (1 - lam / (2 * I * (k : ℂ))))
        (𝓝 ((p : ℝ) * Real.pi / k)) (𝓝 0) := by
      simpa [zero_mul] using hnum_lim.mul (tendsto_const_nhds)
    simpa [filterDenom_def, add_zero] using hdiff.add him
  have hden_ne : ((Real.cos (κ_y * (μ : ℝ) * ℓ - Φ) - (-1 : ℝ) ^ p : ℝ) : ℂ) ≠ 0 := by
    rw [ne_eq, ofReal_eq_zero, sub_eq_zero]
    exact hcos
  have hdiv : Filter.Tendsto
      (fun ℓ_μ : ℝ ↦
        (I * ((Real.sin (k * ℓ_μ) : ℝ) : ℂ)) / filterDenom k ℓ_μ κ_y ℓ Φ μ lam)
      (𝓝 ((p : ℝ) * Real.pi / k)) (𝓝 0) := by
    have h0 := hnum_lim.div hden_lim hden_ne
    rw [zero_div] at h0
    exact h0
  simpa only [filterTrans_def] using hdiv

private lemma cos_passband_sub_cos {κ_y ℓ Φ : ℝ} {μ : ℕ} {p q : ℤ}
    (hκ : κ_y * (μ : ℝ) * ℓ - Φ = (q : ℝ) * Real.pi)
    (hpq : (p - q) % 2 = 0) (k ℓ_μ : ℝ) :
    Real.cos (κ_y * (μ : ℝ) * ℓ - Φ) - Real.cos (k * ℓ_μ) =
      (-1 : ℝ) ^ p * (1 - Real.cos (k * ℓ_μ - (p : ℝ) * Real.pi)) := by
  rw [hκ]
  have hdiff_cos : Real.cos ((q : ℝ) * Real.pi) = (-1 : ℝ) ^ p := by
    rw [Real.cos_int_mul_pi]
    obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero hpq
    have hpeq : p = q + 2 * m := by linarith
    rw [hpeq, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), _root_.zpow_mul (-1 : ℝ) 2 m]
    norm_num
  have hshift : Real.cos (k * ℓ_μ) =
      (-1 : ℝ) ^ p * Real.cos (k * ℓ_μ - (p : ℝ) * Real.pi) := by
    have heq : k * ℓ_μ = (k * ℓ_μ - (p : ℝ) * Real.pi) + (p : ℝ) * Real.pi := by ring
    conv_lhs => rw [heq, Real.cos_add_int_mul_pi]
  rw [hdiff_cos, hshift]
  ring

private lemma sin_shift_int_mul_pi (p : ℤ) (x : ℝ) :
    Real.sin x = (-1 : ℝ) ^ p * Real.sin (x - (p : ℝ) * Real.pi) := by
  have heq : x = (x - (p : ℝ) * Real.pi) + (p : ℝ) * Real.pi := by ring
  conv_lhs => rw [heq, Real.sin_add_int_mul_pi]

/-- Resonant pass-band limit (Eq. (`\ref{Binary Transmission}`)): when
$\kappa_y = \kappa_y^{(q)} = \frac{\Phi + q\pi}{\mu\ell}$ ($\mu \ge 1$, $\ell \ne 0$) and the
resonance parity condition $p \equiv q \pmod 2$ holds, taking the punctured limit
$\ell_\mu \to p\pi/k$ ($\ell_\mu \ne p\pi/k$) gives
$$\lim_{\ell_\mu \to p\pi/k} t_\mu = \frac{2ik}{2ik - \lambda} = \tau_2(k;\lambda).$$ -/
theorem filterTrans_tendsto_passband {k κ_y ℓ Φ : ℝ} {μ : ℕ} {lam : ℂ} {p q : ℤ}
    (hk : k ≠ 0) (h2k : 2 * I * (k : ℂ) - lam ≠ 0)
    (hκ : κ_y * (μ : ℝ) * ℓ - Φ = (q : ℝ) * Real.pi)
    (hpq : (p - q) % 2 = 0) :
    Filter.Tendsto
      (fun ℓ_μ : ℝ ↦ filterTrans k ℓ_μ κ_y ℓ Φ μ lam)
      (𝓝[≠] ((p : ℝ) * Real.pi / k))
      (𝓝 (valencyTwoVertexTau k lam)) := by
  set α : ℝ → ℝ := fun ℓ_μ ↦ k * ℓ_μ - (p : ℝ) * Real.pi
  have hα_lim : Filter.Tendsto α (𝓝[≠] ((p : ℝ) * Real.pi / k)) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous α := (continuous_const.mul continuous_id).sub continuous_const
      have h0 : α ((p : ℝ) * Real.pi / k) = 0 := by
        simp only [α]
        field_simp [hk]
        ring
      conv_rhs => rw [← h0]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ℓ_μ hℓ
      intro hα0
      apply hℓ
      change ℓ_μ = (p : ℝ) * Real.pi / k
      have hsub : k * ℓ_μ = (p : ℝ) * Real.pi := sub_eq_zero.mp hα0
      rw [← hsub, mul_div_cancel_left₀ _ hk]
  have hratio_sin : Filter.Tendsto (fun u : ℝ ↦ (1 - Real.cos u) / Real.sin u) (𝓝[≠] 0) (𝓝 0) := by
    have h1 := Real.tendsto_one_sub_cos_div_nhdsNE_zero
    have h2 := Real.tendsto_sin_div_nhdsNE_zero
    have hdiv : Filter.Tendsto (fun u : ℝ ↦ ((1 - Real.cos u) / u) / (Real.sin u / u))
        (𝓝[≠] 0) (𝓝 0) := by
      have h0 := h1.div h2 one_ne_zero
      rw [zero_div] at h0
      exact h0
    have heq : (fun u : ℝ ↦ (1 - Real.cos u) / Real.sin u) =ᶠ[𝓝[≠] 0]
        (fun u : ℝ ↦ ((1 - Real.cos u) / u) / (Real.sin u / u)) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (div_div_div_cancel_right₀ hu (1 - Real.cos u) (Real.sin u)).symm
    exact hdiv.congr' heq.symm
  have hquot_lim : Filter.Tendsto (fun ℓ_μ : ℝ ↦ (1 - Real.cos (α ℓ_μ)) / Real.sin (α ℓ_μ))
      (𝓝[≠] ((p : ℝ) * Real.pi / k)) (𝓝 0) :=
    hratio_sin.comp hα_lim
  have hrew' : (fun ℓ_μ : ℝ ↦ filterTrans k ℓ_μ κ_y ℓ Φ μ lam) =ᶠ[𝓝[≠] ((p : ℝ) * Real.pi / k)]
      (fun ℓ_μ : ℝ ↦
        I / ((((1 - Real.cos (α ℓ_μ)) / Real.sin (α ℓ_μ) : ℝ) : ℂ) +
          I * (1 - lam / (2 * I * (k : ℂ))))) := by
    have hsin_nz : ∀ᶠ ℓ_μ in 𝓝[≠] ((p : ℝ) * Real.pi / k), Real.sin (α ℓ_μ) ≠ 0 := by
      have hball : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 (0 : ℝ) :=
        Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
      have hmem : ∀ᶠ u in 𝓝[≠] (0 : ℝ), u ∈ Set.Ioo (-Real.pi) Real.pi ∧ u ≠ 0 := by
        filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with u hu hne
        exact ⟨hu, hne⟩
      filter_upwards [hα_lim hmem] with ℓ_μ ⟨⟨hlo, hhi⟩, hne⟩
      rw [ne_eq, Real.sin_eq_zero_iff]
      rintro ⟨n, hn⟩
      rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
      · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn_neg
        have hmul : (n : ℝ) * Real.pi ≤ -Real.pi := by nlinarith [Real.pi_pos]
        linarith
      · simp at hn; exact hne hn.symm
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have hmul : Real.pi ≤ (n : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
        linarith
    filter_upwards [hsin_nz] with ℓ_μ hsin_α
    have hcos_eq := cos_passband_sub_cos hκ hpq k ℓ_μ
    have hsin_eq := sin_shift_int_mul_pi p (k * ℓ_μ)
    have hpow_ne : (-1 : ℝ) ^ p ≠ 0 := zpow_ne_zero p (by norm_num)
    have hpowC : (((-1 : ℝ) ^ p : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpow_ne
    have hsinαC : ((Real.sin (k * ℓ_μ - ↑p * Real.pi) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr hsin_α
    rw [filterTrans_def, filterDenom_def, hcos_eq, hsin_eq]
    simp only [α, ofReal_div, ofReal_mul, ofReal_sub, ofReal_one]
    field_simp [hpowC, hsinαC]
  have hkC : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hlim_den : Filter.Tendsto
      (fun ℓ_μ : ℝ ↦
        (((1 - Real.cos (α ℓ_μ)) / Real.sin (α ℓ_μ) : ℝ) : ℂ) +
          I * (1 - lam / (2 * I * (k : ℂ))))
      (𝓝[≠] ((p : ℝ) * Real.pi / k))
      (𝓝 (I * (1 - lam / (2 * I * (k : ℂ))))) := by
    have h0 := Filter.Tendsto.ofReal hquot_lim
    simpa [zero_add] using h0.add tendsto_const_nhds
  have hlim_ne : I * (1 - lam / (2 * I * (k : ℂ))) ≠ 0 := by
    have heq : I * (1 - lam / (2 * I * (k : ℂ))) =
        I * (2 * I * (k : ℂ) - lam) / (2 * I * (k : ℂ)) := by
      field_simp [hkC, I_ne_zero]
    rw [heq]
    exact div_ne_zero (mul_ne_zero I_ne_zero h2k)
      (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hkC)
  have hval : I / (I * (1 - lam / (2 * I * (k : ℂ)))) = valencyTwoVertexTau k lam := by
    rw [valencyTwoVertexTau_def]
    field_simp [hkC, I_ne_zero, h2k]
  rw [← hval]
  exact (tendsto_const_nhds.div hlim_den hlim_ne).congr' hrew'.symm

/-- Errata counterexample for Eq. (`\ref{Binary Transmission}`): for parity-mismatched
integers $p = 0$ and $q = 1$, $\kappa_y^{(1)} \mu \ell - \Phi = \pi$ gives
$\cos(\kappa_y^{(1)} \mu \ell - \Phi) = -1 \ne 1 = (-1)^0$, so as $\ell_\mu \to 0$
the transmission coefficient $t_\mu$ tends to $0$, whereas
$\frac{2ik}{2ik - \lambda} \ne 0$ for all $k \ne 0$ and $\lambda \in \mathbb{R}$. -/
theorem resonance_parity_mismatch_counterexample {k ℓ Φ lam : ℝ} {μ : ℕ}
    (hk : k ≠ 0) (κ_y_val : ℝ) (hκ_eq : κ_y_val * (μ : ℝ) * ℓ - Φ = Real.pi) :
    Filter.Tendsto
      (fun ℓ_μ : ℝ ↦ filterTrans k ℓ_μ κ_y_val ℓ Φ μ (lam : ℂ))
      (𝓝 ((0 : ℤ) * Real.pi / k))
      (𝓝 0) ∧
      valencyTwoVertexTau k (lam : ℂ) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · refine filterTrans_tendsto_zero_off_passband hk (p := (0 : ℤ)) ?_
    rw [hκ_eq, Real.cos_pi]
    norm_num
  · rw [valencyTwoVertexTau_def]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (ofReal_ne_zero.mpr hk))
      (two_I_mul_k_sub_ofReal_ne_zero hk lam)

/-! ### 3. Non-Magnetic Recovery and Flux/$\delta$-Tunable Steering -/

/-- Recovery of the non-magnetic resonant filter ($\lambda = 0$, $\Phi = 0$): at the symmetric
discrete pass-band pair $\pm \kappa_y^{(q)}$ satisfying $\kappa_y^{(q)} \mu \ell = q\pi$ with
$p \equiv q \pmod 2$, the resonant limit equals $1$ (unit transmission for both $+\kappa_y^{(q)}$
and $-\kappa_y^{(q)}$). -/
theorem nonmagnetic_symmetric_unit_transmission {k ℓ : ℝ} {μ : ℕ} {p q : ℤ}
    (hk : k ≠ 0) {κ_y : ℝ} (hκ : κ_y * (μ : ℝ) * ℓ = (q : ℝ) * Real.pi)
    (hpq : (p - q) % 2 = 0) :
    Filter.Tendsto
        (fun ℓ_μ : ℝ ↦ filterTrans k ℓ_μ κ_y ℓ 0 μ 0)
        (𝓝[≠] ((p : ℝ) * Real.pi / k)) (𝓝 1) ∧
      Filter.Tendsto
        (fun ℓ_μ : ℝ ↦ filterTrans k ℓ_μ (-κ_y) ℓ 0 μ 0)
        (𝓝[≠] ((p : ℝ) * Real.pi / k)) (𝓝 1) := by
  have hkC : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have h2k : 2 * I * (k : ℂ) - 0 ≠ 0 := by
    simpa using mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hkC
  have hval : valencyTwoVertexTau k 0 = 1 := by
    rw [valencyTwoVertexTau_def, sub_zero]
    exact div_self (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hkC)
  have hplus := filterTrans_tendsto_passband (k := k) (κ_y := κ_y) (ℓ := ℓ) (Φ := 0) (μ := μ)
    (lam := 0) (p := p) (q := q) hk h2k (by simpa [sub_zero] using hκ) hpq
  have hpq_neg : (p - (-q)) % 2 = 0 := by omega
  have hminus := filterTrans_tendsto_passband (k := k) (κ_y := -κ_y) (ℓ := ℓ) (Φ := 0) (μ := μ)
    (lam := 0) (p := p) (q := -q) hk h2k
    (by
      rw [sub_zero]
      calc
        (-κ_y) * (μ : ℝ) * ℓ = -(κ_y * (μ : ℝ) * ℓ) := by ring
        _ = -((q : ℝ) * Real.pi) := by rw [hκ]
        _ = ((-q : ℤ) : ℝ) * Real.pi := by push_cast; ring)
    hpq_neg
  rw [hval] at hplus hminus
  exact ⟨hplus, hminus⟩

/-- Arbitrary angle steering via magnetic flux: for any target tangential wave number
$\kappa_y = k \sin\theta$ and any integer $p$, choosing $\Phi = \kappa_y \mu \ell - p\pi$ places
$\kappa_y$ in the $q = p$ pass-band $\kappa_y^{(p)} = \frac{\Phi + p\pi}{\mu\ell}$ so that
$\lim_{\ell_\mu \to p\pi/k} t_\mu = \frac{2ik}{2ik - \lambda}$ (and unit transmission at
$\lambda = 0$). -/
theorem flux_tuning_steers_to_wavevector {k ℓ θ : ℝ} {μ : ℕ} {p : ℤ} {lam : ℝ}
    (hk : k ≠ 0) :
    let κ_y := k * Real.sin θ
    let Φ := κ_y * (μ : ℝ) * ℓ - (p : ℝ) * Real.pi
    Filter.Tendsto
      (fun ℓ_μ : ℝ ↦ filterTrans k ℓ_μ κ_y ℓ Φ μ (lam : ℂ))
      (𝓝[≠] ((p : ℝ) * Real.pi / k))
      (𝓝 (valencyTwoVertexTau k (lam : ℂ))) := by
  intro κ_y Φ
  refine filterTrans_tendsto_passband (p := p) (q := p) hk
    (two_I_mul_k_sub_ofReal_ne_zero hk lam) ?_ ?_
  · simp only [Φ]
    ring
  · simp

/-- Exact amplitude formula and $\delta$-parameter tuning: for real $\lambda \in \mathbb{R}$ and
$k \in \mathbb{R}$, the resonant pass-band transmittance equals
$$\left|\tau_2(k;\lambda)\right|^2 = \frac{4k^2}{4k^2 + \lambda^2},$$
and for any target transmittance $T \in (0, 1]$ (including $T = 1/2$ as in Fig. 2(d) when
$\lambda = 2k$), choosing $\lambda = 2|k|\sqrt{1/T - 1}$ achieves $|\tau_2(k;\lambda)|^2 = T$. -/
theorem valencyTwoVertexTau_normSq (k lam : ℝ) :
    Complex.normSq (valencyTwoVertexTau k (lam : ℂ)) =
      (4 * k ^ 2) / (4 * k ^ 2 + lam ^ 2) := by
  rw [valencyTwoVertexTau_def, Complex.normSq_div]
  have hnum : Complex.normSq (2 * I * (k : ℂ)) = 4 * k ^ 2 := by
    have h0 : 2 * I * (k : ℂ) = ((0 : ℝ) : ℂ) + ((2 * k : ℝ) : ℂ) * I := by
      simp only [ofReal_zero, zero_add, ofReal_mul, ofReal_ofNat]
      ring
    rw [h0, Complex.normSq_add_mul_I]
    ring
  have hden : Complex.normSq (2 * I * (k : ℂ) - (lam : ℂ)) = 4 * k ^ 2 + lam ^ 2 := by
    have h0 : 2 * I * (k : ℂ) - (lam : ℂ) = ((-lam : ℝ) : ℂ) + ((2 * k : ℝ) : ℂ) * I := by
      simp only [ofReal_neg, ofReal_mul, ofReal_ofNat]
      ring
    rw [h0, Complex.normSq_add_mul_I]
    ring
  rw [hnum, hden]

/-- Achieving any target resonant transmittance $T \in (0, 1]$ via $\delta$-strength
$\lambda = 2 |k| \sqrt{1/T - 1}$. -/
theorem delta_tuning_achieves_transmittance {k T : ℝ} (hk : k ≠ 0) (hT0 : 0 < T) (hT1 : T ≤ 1) :
    let lam := 2 * |k| * Real.sqrt (1 / T - 1)
    Complex.normSq (valencyTwoVertexTau k (lam : ℂ)) = T := by
  intro lam
  rw [valencyTwoVertexTau_normSq k lam]
  have hnonneg : 0 ≤ 1 / T - 1 := by
    rw [sub_nonneg]
    exact one_le_one_div hT0 hT1
  have hlam_sq : lam ^ 2 = 4 * k ^ 2 * (1 / T - 1) := by
    simp only [lam]
    calc
      (2 * |k| * Real.sqrt (1 / T - 1)) ^ 2
        = 4 * (|k| ^ 2) * (Real.sqrt (1 / T - 1)) ^ 2 := by ring
      _ = 4 * k ^ 2 * (1 / T - 1) := by rw [sq_abs, Real.sq_sqrt hnonneg]
  rw [hlam_sq]
  have hk2_ne : 4 * k ^ 2 ≠ 0 := by positivity
  have hT_ne : T ≠ 0 := ne_of_gt hT0
  field_simp [hk2_ne, hT_ne]
  ring

end Papers.arxiv_2510_06395
