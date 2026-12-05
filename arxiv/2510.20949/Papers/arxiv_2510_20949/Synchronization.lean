module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuncheng You, "Robust Synchronization of
   Time-Fractional Memristive Hopfield Neural Networks", arXiv:2510.20949v2,
   https://arxiv.org/abs/2510.20949v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20949.GlobalDissipativity

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Pairwise Gap Dynamics and Robust Synchronization of fmHHNNs

Formalizes Section 4 (Main Result on Robust Synchronization) of Yuncheng You, *Robust
Synchronization of Time-Fractional Memristive Hopfield Neural Networks* (`arXiv:2510.20949`):

1. **Gap differencing equations** (`\eqref{deq}`, lines 516–528): Caputo evolution equations for
   the pairwise interneuron potential gaps $U_{ij}(t) = u_i(t) - u_j(t)$.
2. **Gap energy inequalities** (`\eqref{Gb}`–`\eqref{UG}`, lines 551–590): Alikhanov quadratic
   Caputo bounds for $U_{ij}^2(t)$ incorporating the ultimate absorbing radius $M(\alpha)$ and
   decaying synaptic weight envelope $W_0 \sqrt{G_\alpha(t)}$.
3. **Theorem 4.1** (`\label{TM}`, `\eqref{Ph}`, `\eqref{asd}`, lines 536–609): explicit
   synchronization coupling threshold $P_\alpha^*(\varepsilon)$, asymptotic bound
   $\limsup_{t \to \infty} |u_i(t) - u_j(t)| < \varepsilon$ for all $P > P_\alpha^*(\varepsilon)$,
   synchronous degree bound $\mathrm{deg}_s(\mathcal{NW}) < \varepsilon$, robust synchronizability,
   and strict antitonicity of $P_\alpha^*(\varepsilon)$ with respect to $\alpha \in (0, 1)$.

## Main declarations

- `Papers.«arxiv-2510.20949».caputoDeriv_gap_eq`: Caputo fractional differencing equation
  `\eqref{deq}` for $U_{ij}(t) = u_i(t) - u_j(t)$.
- `Papers.«arxiv-2510.20949».gap_sq_caputo_bound_of_volterra`: quadratic Caputo energy
  inequality `\eqref{Gb}`–`\eqref{UG}` for $U_{ij}^2(t)$.
- `Papers.«arxiv-2510.20949».FmHHNNParams.syncThreshold`: explicit synchronization coupling
  threshold $P_\alpha^*(\varepsilon)$ (`\eqref{Ph}`).
- `Papers.«arxiv-2510.20949».syncThreshold_antitoneOn_alpha`,
  `Papers.«arxiv-2510.20949».syncThreshold_strictAntiOn_alpha`: monotone and strictly decreasing
  dependence of $P_\alpha^*(\varepsilon)$ on $\alpha \in (0, 1)$.
- `Papers.«arxiv-2510.20949».limsup_gap_lt_of_gt_syncThreshold`,
  `Papers.«arxiv-2510.20949».synchronousDegree_lt_of_gt_syncThreshold`,
  `Papers.«arxiv-2510.20949».robustSynchronizable_fmHHNN`: **Theorem 4.1** (`\label{TM}`).

## Source correspondence

* `arXiv:2510.20949`
  (`arXiv:2510.20949`, compiled lines 512–610):
  - `\eqref{deq}` (lines 516–528): `coupling_diff_sum_eq`, `caputoDeriv_gap_eq`.
  - `\eqref{Gb}`–`\eqref{UG}` (lines 551–590): `memristor_gap_term_le`,
    `gap_sq_caputo_bound_of_volterra`.
  - `\label{TM}` (`\eqref{Ph}`, `\eqref{asd}`, lines 536–609):
    `FmHHNNParams.syncThreshold`, `syncThreshold_antitoneOn_alpha`,
    `syncThreshold_strictAntiOn_alpha`, `limsup_gap_lt_of_gt_syncThreshold`,
    `synchronousDegree_lt_of_gt_syncThreshold`, `robustSynchronizable_fmHHNN`.

## Formalization notes

1. In Theorem 4.1 (`\label{TM}`, line 539, `\eqref{Ph}`), the factor $\sqrt{\Gamma(\alpha)}$
   present in `\eqref{Vsp}` (line 603) was dropped when passing to line 604; since
   $\Gamma(\alpha) > 1$ for all $\alpha \in (0, 1)$, `FmHHNNParams.syncThreshold` includes the
   required prefactor $\sqrt{\Gamma(\alpha)}$.
2. Applying Cauchy–Schwarz to $\sum_{\ell=1}^m (w_{i\ell} - w_{j\ell}) f_\ell(u_\ell)$ in
   `\eqref{Gb}` (line 556) supplies a factor $\sqrt{m}$ on $2\beta$, matching `\eqref{ut}` and
   `\eqref{M}`.
3. Strict positivity and strict antitonicity of $P_\alpha^*(\varepsilon)$ on $\alpha \in (0, 1)$
   require non-degeneracy $0 < a^* + k\eta^* + \beta + J^*$ (otherwise $P_\alpha^*(\varepsilon)$
   vanishes identically). See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory ODE Set
open scoped ENNReal Topology

namespace Papers.arxiv_2510_20949

/-! ### Pairwise Mismatch Bounds and Caputo Gap Equations (`\eqref{deq}`) -/

section GapEquations

variable {m : ℕ} [NeZero m] {p : FmHHNNParams m}

lemma StandingAssumptions.aDiffMax_nonneg (hp : StandingAssumptions p) : 0 ≤ p.aDiffMax := by
  let _ := hp
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  have hmem : (i₀, i₀) ∈ (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i₀, Finset.mem_univ i₀⟩
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.decay ij.1 - p.decay ij.2|) hmem)

lemma StandingAssumptions.abs_decay_sub_le (hp : StandingAssumptions p) (i j : Fin m) :
    |p.decay i - p.decay j| ≤ p.aDiffMax := by
  let _ := hp
  have hmem : (i, j) ∈ (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩
  exact Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.decay ij.1 - p.decay ij.2|) hmem

lemma StandingAssumptions.etaDiffMax_nonneg (hp : StandingAssumptions p) : 0 ≤ p.etaDiffMax := by
  let _ := hp
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  have hmem : (i₀, i₀) ∈ (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i₀, Finset.mem_univ i₀⟩
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.windowCap ij.1 - p.windowCap ij.2|) hmem)

lemma StandingAssumptions.abs_windowCap_sub_le (hp : StandingAssumptions p) (i j : Fin m) :
    |p.windowCap i - p.windowCap j| ≤ p.etaDiffMax := by
  let _ := hp
  have hmem : (i, j) ∈ (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩
  exact Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.windowCap ij.1 - p.windowCap ij.2|) hmem

lemma StandingAssumptions.jDiffMax_nonneg (hp : StandingAssumptions p) : 0 ≤ p.jDiffMax := by
  let _ := hp
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  have hmem : (i₀, i₀) ∈ (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i₀, Finset.mem_univ i₀⟩
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.bias ij.1 - p.bias ij.2|) hmem)

lemma StandingAssumptions.abs_bias_sub_le (hp : StandingAssumptions p) (i j : Fin m) :
    |p.bias i - p.bias j| ≤ p.jDiffMax := by
  let _ := hp
  have hmem : (i, j) ∈ (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩
  exact Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.bias ij.1 - p.bias ij.2|) hmem

/-- Interneuron coupling differencing identity (line 527):
$$P \sum_{\ell=1}^m (u_i - u_\ell) - P \sum_{\ell=1}^m (u_j - u_\ell) = m P (u_i - u_j).$$ -/
lemma coupling_diff_sum_eq {n : ℕ} (P : ℝ) (u : Fin n → ℝ) (i j : Fin n) :
    P * ∑ ℓ : Fin n, (u i - u ℓ) - P * ∑ ℓ : Fin n, (u j - u ℓ) =
      (n : ℝ) * P * (u i - u j) := by
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hterm : ∑ ℓ : Fin n, ((u i - u ℓ) - (u j - u ℓ)) = (n : ℝ) * (u i - u j) := by
    simp only [sub_sub_sub_cancel_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hterm]
  ring

/-- **Caputo fractional differencing equation for pairwise gaps** (`\eqref{deq}`, lines 521–526):
for any Caputo solution $g$ of `\eqref{pb}` on $I$ and any $t \in I$ with $t > 0$, the gap
$U_{ij}(t) = u_i(t) - u_j(t)$ satisfies
$$D_c^\alpha U_{ij}(t) = -\bigl(a_i U_{ij}(t) + (a_i - a_j) u_j(t)\bigr)
  + \sum_{\ell=1}^m (w_{i\ell}(t) - w_{j\ell}(t)) f_\ell(u_\ell(t))
  + k\bigl(\psi_i(\rho(t)) u_i(t) - \psi_j(\rho(t)) u_j(t)\bigr)
  + (J_i - J_j) - m P U_{ij}(t).$$ -/
theorem caputoDeriv_gap_eq {n : ℕ} {q : FmHHNNParams n} {P : ℝ}
    {I : Set ℝ} {g₀ : NetworkState n} {g : ℝ → NetworkState n}
    (hg : IsNetworkSolutionOn q P I g₀ g) {t : ℝ} (ht : t ∈ I) (ht0 : 0 < t)
    (i j : Fin n) :
    caputoDeriv q.alpha 0 (fun s ↦ (g s).1 i - (g s).1 j) t =
      -(q.decay i * ((g t).1 i - (g t).1 j) + (q.decay i - q.decay j) * (g t).1 j) +
        ∑ ℓ : Fin n, ((g t).2.1 i ℓ - (g t).2.1 j ℓ) * q.activation ℓ ((g t).1 ℓ) +
        q.memGain * (memristorWindow (q.windowCap i) (g t).2.2 * (g t).1 i -
          memristorWindow (q.windowCap j) (g t).2.2 * (g t).1 j) +
        (q.bias i - q.bias j) -
        (n : ℝ) * P * ((g t).1 i - (g t).1 j) := by
  have hac := hg.ac_on t ht ht0.le
  have hint := hg.rlIntegrable_deriv t ht ht0
  have hproj_sub :=
    (caputoDeriv_comp_continuousLinearMap (uProj i - uProj j) hac ⟨ht0, le_rfl⟩ hint).2
  have hproj_i := (caputoDeriv_comp_continuousLinearMap (uProj i) hac ⟨ht0, le_rfl⟩ hint).2
  have hproj_j := (caputoDeriv_comp_continuousLinearMap (uProj j) hac ⟨ht0, le_rfl⟩ hint).2
  have hsub_eq : caputoDeriv q.alpha 0 (fun s ↦ (g s).1 i - (g s).1 j) t =
      caputoDeriv q.alpha 0 (fun s ↦ (g s).1 i) t -
        caputoDeriv q.alpha 0 (fun s ↦ (g s).1 j) t := by
    have h1 : (uProj i - uProj j) ∘ g = fun s ↦ (g s).1 i - (g s).1 j := by
      ext s; simp
    have h2 : (uProj i) ∘ g = fun s ↦ (g s).1 i := by ext s; simp
    have h3 : (uProj j) ∘ g = fun s ↦ (g s).1 j := by ext s; simp
    rw [← h1, ← h2, ← h3, hproj_sub, hproj_i, hproj_j, sub_apply]
  rw [hsub_eq, (hg.component_caputoDeriv ht ht0).1 i, (hg.component_caputoDeriv ht ht0).1 j]
  have hsum_w :
      (∑ ℓ : Fin n, (g t).2.1 i ℓ * q.activation ℓ ((g t).1 ℓ)) -
      (∑ ℓ : Fin n, (g t).2.1 j ℓ * q.activation ℓ ((g t).1 ℓ)) =
      ∑ ℓ : Fin n, ((g t).2.1 i ℓ - (g t).2.1 j ℓ) * q.activation ℓ ((g t).1 ℓ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hcoup := coupling_diff_sum_eq P (g t).1 i j
  linarith [hsum_w, hcoup]

end GapEquations

/-! ### Quadratic Caputo Energy Estimates for Pairwise Gaps (`\eqref{Gb}`–`\eqref{UG}`) -/

section GapEnergy

/-- Memristive gap inequality (lines 555–559): for $k \ge 0$, $0 \le \eta_j \le \eta$, and
$|\eta_i - \eta_j| \le \eta^*$, with $U = u_i - u_j$,
$$k\bigl(\psi_i(\rho) u_i - \psi_j(\rho) u_j\bigr) U
  \le \frac{1}{2} k \eta^2 U^2 + k \eta^* |\rho| |u_i| |U|.$$ -/
lemma memristor_gap_term_le {k ηᵢ ηⱼ η η_star ρ uᵢ uⱼ : ℝ}
    (hk : 0 ≤ k) (hηⱼ0 : 0 ≤ ηⱼ) (hηⱼ : ηⱼ ≤ η) (hη_diff : |ηᵢ - ηⱼ| ≤ η_star) :
    k * (memristorWindow ηᵢ ρ * uᵢ - memristorWindow ηⱼ ρ * uⱼ) * (uᵢ - uⱼ) ≤
      (1 / 2 : ℝ) * k * η ^ 2 * (uᵢ - uⱼ) ^ 2 + k * η_star * |ρ| * |uᵢ| * |uᵢ - uⱼ| := by
  have hsplit :
      k * (memristorWindow ηᵢ ρ * uᵢ - memristorWindow ηⱼ ρ * uⱼ) * (uᵢ - uⱼ) =
      k * (ηᵢ - ηⱼ) * ρ * uᵢ * (uᵢ - uⱼ) +
        k * memristorWindow ηⱼ ρ * (uᵢ - uⱼ) ^ 2 := by
    simp only [memristorWindow_def]
    ring
  have h1 : k * (ηᵢ - ηⱼ) * ρ * uᵢ * (uᵢ - uⱼ) ≤
      k * η_star * |ρ| * |uᵢ| * |uᵢ - uⱼ| := by
    calc k * (ηᵢ - ηⱼ) * ρ * uᵢ * (uᵢ - uⱼ)
        ≤ |k * (ηᵢ - ηⱼ) * ρ * uᵢ * (uᵢ - uⱼ)| := le_abs_self _
      _ = |k| * |ηᵢ - ηⱼ| * |ρ| * |uᵢ| * |uᵢ - uⱼ| := by
          simp only [abs_mul]
      _ = k * |ηᵢ - ηⱼ| * |ρ| * |uᵢ| * |uᵢ - uⱼ| := by rw [abs_of_nonneg hk]
      _ ≤ k * η_star * |ρ| * |uᵢ| * |uᵢ - uⱼ| := by
          have h0 : 0 ≤ k * |ρ| * |uᵢ| * |uᵢ - uⱼ| := by positivity
          calc k * |ηᵢ - ηⱼ| * |ρ| * |uᵢ| * |uᵢ - uⱼ|
              = |ηᵢ - ηⱼ| * (k * |ρ| * |uᵢ| * |uᵢ - uⱼ|) := by ring
            _ ≤ η_star * (k * |ρ| * |uᵢ| * |uᵢ - uⱼ|) :=
                mul_le_mul_of_nonneg_right hη_diff h0
            _ = k * η_star * |ρ| * |uᵢ| * |uᵢ - uⱼ| := by ring
  have h2 := memristor_term_le (ρ := ρ) (uᵢ := uᵢ - uⱼ) hk hηⱼ0 hηⱼ
  linarith

section DerivedGapDefs

variable {m : ℕ} [NeZero m] (p : FmHHNNParams m)

/-- Gap energy decay rate $\mu = a - \frac{1}{2} k \eta^2 + m P$ (`\eqref{aph}`, line 585). -/
noncomputable def FmHHNNParams.gapDecayRate (P : ℝ) : ℝ :=
  p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2 + (m : ℝ) * P

theorem FmHHNNParams.gapDecayRate_def (P : ℝ) :
    p.gapDecayRate P = p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2 + (m : ℝ) * P := rfl

/-- Time-dependent gap forcing envelope bounded by state norm `u_bound` and initial weight
norm `W₀`. -/
noncomputable def FmHHNNParams.gapForcingAt (W₀ u_bound t : ℝ) : ℝ :=
  p.aDiffMax * u_bound + p.memGain * p.etaDiffMax * u_bound ^ 2 +
    2 * Real.sqrt (m : ℝ) * p.actBound *
      (W₀ * Real.sqrt (p.decayProfile t) +
        (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2) +
    p.jDiffMax

theorem FmHHNNParams.gapForcingAt_def (W₀ u_bound t : ℝ) :
    p.gapForcingAt W₀ u_bound t =
      p.aDiffMax * u_bound + p.memGain * p.etaDiffMax * u_bound ^ 2 +
        2 * Real.sqrt (m : ℝ) * p.actBound *
          (W₀ * Real.sqrt (p.decayProfile t) +
            (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2) +
        p.jDiffMax := rfl

end DerivedGapDefs

lemma StandingAssumptions.gapDecayRate_pos {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) {P : ℝ} (hP : 0 ≤ P) :
    0 < p.gapDecayRate P := by
  rw [FmHHNNParams.gapDecayRate_def]
  have hm := hp.m_pos
  have hd := hp.dissipGap_pos
  positivity

lemma StandingAssumptions.gapForcingAt_nonneg {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) {W₀ u_bound t : ℝ}
    (hW₀ : 0 ≤ W₀) (hu : 0 ≤ u_bound) (ht : 0 ≤ t) :
    0 ≤ p.gapForcingAt W₀ u_bound t := by
  rw [FmHHNNParams.gapForcingAt_def]
  have := hp.aDiffMax_nonneg; have := hp.memGain_nonneg; have := hp.etaDiffMax_nonneg
  have := hp.actBound_nonneg; have := hp.cMin_pos; have := hp.lamMax_nonneg
  have := hp.jDiffMax_nonneg; have := (hp.decayProfile_pos ht).le
  have := (Real.Gamma_pos_of_pos hp.alpha_pos).le
  positivity

/-- **Quadratic Caputo differential inequality for pairwise gaps** (`\eqref{Gb}`–`\eqref{UG}`,
lines 551–590): for any Volterra solution $g$ on $[0, S]$ ($S > 0$), $P \ge 0$, and $t \in (0, S)$,
whenever $\sum_{\ell=1}^m u_\ell(t)^2 + \rho(t)^2 \le u_{\mathrm{bound}}^2$,
$$D_c^\alpha \bigl(U_{ij}^2\bigr)(t) + \mu U_{ij}^2(t)
  \le \frac{1}{\mu}\,\bigl(\mathrm{gapForcingAt}(W_0, u_{\mathrm{bound}}, t)\bigr)^2.$$ -/
theorem gap_sq_caputo_bound_of_volterra {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) {P S u_bound : ℝ} (hP : 0 ≤ P) (hS : 0 < S)
    (hu_nn : 0 ≤ u_bound)
    {g₀ : NetworkState m} {g : ℝ → NetworkState m}
    (hv : IsVolterraCaputoSolutionOn p.alpha 0 (Icc 0 S) univ (networkVectorField p P) g₀ g)
    {t : ℝ} (ht : t ∈ Ioo 0 S)
    (hstate_bd : ∑ ℓ : Fin m, (g t).1 ℓ ^ 2 + (g t).2.2 ^ 2 ≤ u_bound ^ 2)
    (i j : Fin m) :
    caputoDeriv p.alpha 0 (fun s ↦ ((g s).1 i - (g s).1 j) ^ 2) t +
        p.gapDecayRate P * ((g t).1 i - (g t).1 j) ^ 2 ≤
      (p.gapForcingAt (initialWeightNorm g₀.2.1) u_bound t) ^ 2 / p.gapDecayRate P := by
  have hLip := locallyLipschitz_networkVectorField hp P
  have hg : IsNetworkSolutionOn p P (Icc 0 S) g₀ g :=
    hv.isCaputoSolutionOn_Icc hp.alpha_pos hp.alpha_lt_one hS.le hLip
  have hac_g := hg.ac_on S (right_mem_Icc.mpr hS.le) hS.le
  have hac_gap : AbsolutelyContinuousOnInterval (fun s ↦ (g s).1 i - (g s).1 j) 0 S :=
    (uProj i - uProj j).lipschitzWith.comp_absolutelyContinuousOnInterval hac_g
  have hint_gap : RiemannLiouvilleIntegrable (1 - p.alpha) 0
      (deriv (fun s ↦ (g s).1 i - (g s).1 j)) t := by
    have h1 := (caputoDeriv_comp_continuousLinearMap (uProj i - uProj j)
      (hg.ac_on t ⟨ht.1.le, ht.2.le⟩ ht.1.le) ⟨ht.1, le_rfl⟩
      (hg.rlIntegrable_deriv t ⟨ht.1.le, ht.2.le⟩ ht.1)).1
    have h2 : (uProj i - uProj j) ∘ g = fun s ↦ (g s).1 i - (g s).1 j := by ext s; simp
    rwa [h2] at h1
  have hali := alikhanov_quadratic_le hp.alpha_pos hp.alpha_lt_one hac_gap ht hint_gap
  rw [caputoDeriv_gap_eq hg ⟨ht.1.le, ht.2.le⟩ ht.1 i j] at hali
  set U : ℝ := (g t).1 i - (g t).1 j
  set B : ℝ := p.gapForcingAt (initialWeightNorm g₀.2.1) u_bound t
  set μ : ℝ := p.gapDecayRate P
  have hμ_pos : 0 < μ := hp.gapDecayRate_pos hP
  have hB_nn : 0 ≤ B := hp.gapForcingAt_nonneg (initialWeightNorm_nonneg _) hu_nn ht.1.le
  have hu_comp_le : ∀ ℓ : Fin m, |(g t).1 ℓ| ≤ u_bound := by
    intro ℓ
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hu_nn]
    exact Real.sqrt_le_sqrt
      (((Finset.single_le_sum (fun r _ ↦ sq_nonneg ((g t).1 r)) (Finset.mem_univ ℓ)).trans
        (le_add_of_nonneg_right (sq_nonneg _))).trans hstate_bd)
  have hrho_le : |(g t).2.2| ≤ u_bound := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hu_nn]
    exact Real.sqrt_le_sqrt
      ((le_add_of_nonneg_left (Finset.sum_nonneg fun r _ ↦ sq_nonneg ((g t).1 r))).trans hstate_bd)
  have hw_row := (weight_sq_bound_of_volterra hp hS hv).2
  let W₀ : ℝ := initialWeightNorm g₀.2.1
  have hw_sqrt : ∀ r : Fin m, Real.sqrt (∑ ℓ : Fin m, (g t).2.1 r ℓ ^ 2) ≤
      W₀ * Real.sqrt (p.decayProfile t) +
        (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2 := by
    intro r
    have hrow_t := hw_row r t ⟨ht.1.le, ht.2.le⟩
    have h1 : Real.sqrt (∑ ℓ : Fin m, (g t).2.1 r ℓ ^ 2) ≤
        Real.sqrt (W₀ ^ 2 * p.decayProfile t +
          ((m : ℝ) * p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) * Real.Gamma p.alpha) :=
      Real.sqrt_le_sqrt hrow_t
    have h2 : Real.sqrt (W₀ ^ 2 * p.decayProfile t +
          ((m : ℝ) * p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) * Real.Gamma p.alpha) ≤
        Real.sqrt (W₀ ^ 2 * p.decayProfile t) +
          Real.sqrt (((m : ℝ) * p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) *
            Real.Gamma p.alpha) := by
      have hx_nn : 0 ≤ W₀ ^ 2 * p.decayProfile t :=
        mul_nonneg (sq_nonneg _) (hp.decayProfile_pos ht.1.le).le
      have hy_nn : 0 ≤ ((m : ℝ) * p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) *
          Real.Gamma p.alpha := by
        have := hp.m_pos; have := hp.lamMax_nonneg; have := hp.actBound_nonneg
        have := hp.cMin_pos; have := Real.Gamma_pos_of_pos hp.alpha_pos; positivity
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      exact Real.sqrt_le_sqrt (by
        nlinarith [Real.sq_sqrt hx_nn, Real.sq_sqrt hy_nn,
          Real.sqrt_nonneg (W₀ ^ 2 * p.decayProfile t),
          Real.sqrt_nonneg (((m : ℝ) * p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) *
            Real.Gamma p.alpha)])
    have h3 : Real.sqrt (W₀ ^ 2 * p.decayProfile t) = W₀ * Real.sqrt (p.decayProfile t) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (initialWeightNorm_nonneg g₀.2.1)]
    have h4 : Real.sqrt (((m : ℝ) * p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) *
          Real.Gamma p.alpha) =
        (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2 := by
      have hrew : ((m : ℝ) * p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) * Real.Gamma p.alpha =
          ((1 / p.cMin) * p.lamMax * p.actBound ^ 2) ^ 2 * ((m : ℝ) * Real.Gamma p.alpha) := by
        ring
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by
        have := hp.cMin_pos; have := hp.lamMax_nonneg; have := hp.actBound_nonneg; positivity)]
      ring
    linarith
  have hact_sum : ∑ ℓ : Fin m, p.activation ℓ ((g t).1 ℓ) ^ 2 ≤ (m : ℝ) * p.actBound ^ 2 := by
    calc ∑ ℓ : Fin m, p.activation ℓ ((g t).1 ℓ) ^ 2
        ≤ ∑ _ℓ : Fin m, p.actBound ^ 2 := Finset.sum_le_sum fun ℓ _ ↦ by
          rw [← sq_abs]
          exact sq_le_sq.mpr (by
            rw [abs_abs, abs_of_nonneg hp.actBound_nonneg]
            exact hp.activation_bounded ℓ _)
      _ = (m : ℝ) * p.actBound ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrow_syn : ∀ r : Fin m,
      |∑ ℓ : Fin m, (g t).2.1 r ℓ * p.activation ℓ ((g t).1 ℓ)| ≤
        Real.sqrt (m : ℝ) * p.actBound * (W₀ * Real.sqrt (p.decayProfile t) +
          (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2) := by
    intro r
    have hcs_sq : (∑ ℓ : Fin m, (g t).2.1 r ℓ * p.activation ℓ ((g t).1 ℓ)) ^ 2 ≤
        (∑ ℓ : Fin m, (g t).2.1 r ℓ ^ 2) * (∑ ℓ : Fin m, p.activation ℓ ((g t).1 ℓ) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hsqrt_le : |∑ ℓ : Fin m, (g t).2.1 r ℓ * p.activation ℓ ((g t).1 ℓ)| ≤
        Real.sqrt (∑ ℓ : Fin m, (g t).2.1 r ℓ ^ 2) * Real.sqrt ((m : ℝ) * p.actBound ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Real.sqrt_le_sqrt (hcs_sq.trans (mul_le_mul_of_nonneg_left hact_sum
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    have hact_rt : Real.sqrt ((m : ℝ) * p.actBound ^ 2) = Real.sqrt (m : ℝ) * p.actBound := by
      rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hp.actBound_nonneg]
    rw [hact_rt] at hsqrt_le
    calc |∑ ℓ : Fin m, (g t).2.1 r ℓ * p.activation ℓ ((g t).1 ℓ)|
        ≤ Real.sqrt (∑ ℓ : Fin m, (g t).2.1 r ℓ ^ 2) * (Real.sqrt (m : ℝ) * p.actBound) :=
          hsqrt_le
      _ ≤ (W₀ * Real.sqrt (p.decayProfile t) +
            (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) *
              p.lamMax * p.actBound ^ 2) *
            (Real.sqrt (m : ℝ) * p.actBound) :=
          mul_le_mul_of_nonneg_right (hw_sqrt r)
            (mul_nonneg (Real.sqrt_nonneg _) hp.actBound_nonneg)
      _ = Real.sqrt (m : ℝ) * p.actBound * (W₀ * Real.sqrt (p.decayProfile t) +
            (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) *
              p.lamMax * p.actBound ^ 2) := by
          ring
  have hsyn_diff :
      (∑ ℓ : Fin m, ((g t).2.1 i ℓ - (g t).2.1 j ℓ) * p.activation ℓ ((g t).1 ℓ)) * U ≤
        2 * Real.sqrt (m : ℝ) * p.actBound * (W₀ * Real.sqrt (p.decayProfile t) +
          (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2) *
          |U| := by
    have hdecomp :
        ∑ ℓ : Fin m, ((g t).2.1 i ℓ - (g t).2.1 j ℓ) * p.activation ℓ ((g t).1 ℓ) =
        (∑ ℓ : Fin m, (g t).2.1 i ℓ * p.activation ℓ ((g t).1 ℓ)) -
          (∑ ℓ : Fin m, (g t).2.1 j ℓ * p.activation ℓ ((g t).1 ℓ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
    have habs :
        |∑ ℓ : Fin m, ((g t).2.1 i ℓ - (g t).2.1 j ℓ) * p.activation ℓ ((g t).1 ℓ)| ≤
        2 * Real.sqrt (m : ℝ) * p.actBound * (W₀ * Real.sqrt (p.decayProfile t) +
          (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2) := by
      rw [hdecomp]
      calc |(∑ ℓ : Fin m, (g t).2.1 i ℓ * p.activation ℓ ((g t).1 ℓ)) -
              (∑ ℓ : Fin m, (g t).2.1 j ℓ * p.activation ℓ ((g t).1 ℓ))|
          ≤ |∑ ℓ : Fin m, (g t).2.1 i ℓ * p.activation ℓ ((g t).1 ℓ)| +
              |∑ ℓ : Fin m, (g t).2.1 j ℓ * p.activation ℓ ((g t).1 ℓ)| := abs_sub _ _
        _ ≤ _ := by linarith [hrow_syn i, hrow_syn j]
    calc (∑ ℓ : Fin m, ((g t).2.1 i ℓ - (g t).2.1 j ℓ) * p.activation ℓ ((g t).1 ℓ)) * U
        ≤ |(∑ ℓ : Fin m, ((g t).2.1 i ℓ - (g t).2.1 j ℓ) * p.activation ℓ ((g t).1 ℓ)) * U| :=
          le_abs_self _
      _ = |∑ ℓ : Fin m, ((g t).2.1 i ℓ - (g t).2.1 j ℓ) * p.activation ℓ ((g t).1 ℓ)| * |U| :=
          abs_mul _ _
      _ ≤ 2 * Real.sqrt (m : ℝ) * p.actBound * (W₀ * Real.sqrt (p.decayProfile t) +
            (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2) *
            |U| := mul_le_mul_of_nonneg_right habs (abs_nonneg U)
  have h1 : (-(p.decay i * U + (p.decay i - p.decay j) * (g t).1 j)) * U ≤
      -p.aMin * U ^ 2 + p.aDiffMax * u_bound * |U| := by
    have hsplit : (-(p.decay i * U + (p.decay i - p.decay j) * (g t).1 j)) * U =
        -p.decay i * U ^ 2 + (-(p.decay i - p.decay j) * (g t).1 j * U) := by ring
    have ha : -p.decay i * U ^ 2 ≤ -p.aMin * U ^ 2 :=
      mul_le_mul_of_nonneg_right (neg_le_neg (hp.aMin_le i)) (sq_nonneg U)
    have hb : -(p.decay i - p.decay j) * (g t).1 j * U ≤ p.aDiffMax * u_bound * |U| := by
      calc -(p.decay i - p.decay j) * (g t).1 j * U
          ≤ |-(p.decay i - p.decay j) * (g t).1 j * U| := le_abs_self _
        _ = |p.decay i - p.decay j| * |(g t).1 j| * |U| := by
            rw [abs_mul, abs_mul, abs_neg]
        _ ≤ p.aDiffMax * u_bound * |U| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hp.abs_decay_sub_le i j) (hu_comp_le j) (abs_nonneg _)
                hp.aDiffMax_nonneg) (abs_nonneg U)
    linarith
  have hmem := memristor_gap_term_le (ρ := (g t).2.2) (uᵢ := (g t).1 i) (uⱼ := (g t).1 j)
    hp.memGain_nonneg (hp.windowCap_pos j).le (hp.le_etaMax j) (hp.abs_windowCap_sub_le i j)
  have hmem_bd : p.memGain * p.etaDiffMax * |(g t).2.2| * |(g t).1 i| * |U| ≤
      p.memGain * p.etaDiffMax * u_bound ^ 2 * |U| := by
    have hprod : |(g t).2.2| * |(g t).1 i| ≤ u_bound ^ 2 := by
      calc |(g t).2.2| * |(g t).1 i| ≤ u_bound * u_bound :=
            mul_le_mul hrho_le (hu_comp_le i) (abs_nonneg _) hu_nn
        _ = u_bound ^ 2 := by ring
    have hcoeff : 0 ≤ p.memGain * p.etaDiffMax :=
      mul_nonneg hp.memGain_nonneg hp.etaDiffMax_nonneg
    calc p.memGain * p.etaDiffMax * |(g t).2.2| * |(g t).1 i| * |U|
        = (p.memGain * p.etaDiffMax) * (|(g t).2.2| * |(g t).1 i|) * |U| := by ring
      _ ≤ (p.memGain * p.etaDiffMax) * u_bound ^ 2 * |U| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hcoeff) (abs_nonneg U)
      _ = p.memGain * p.etaDiffMax * u_bound ^ 2 * |U| := by ring
  have hbias : (p.bias i - p.bias j) * U ≤ p.jDiffMax * |U| := by
    calc (p.bias i - p.bias j) * U ≤ |(p.bias i - p.bias j) * U| := le_abs_self _
      _ = |p.bias i - p.bias j| * |U| := abs_mul _ _
      _ ≤ p.jDiffMax * |U| := mul_le_mul_of_nonneg_right (hp.abs_bias_sub_le i j) (abs_nonneg U)
  have hquad : (1 / 2 : ℝ) * caputoDeriv p.alpha 0 (fun s ↦ ((g s).1 i - (g s).1 j) ^ 2) t ≤
      -μ * U ^ 2 + B * |U| := by
    have h_alg :
        (-(p.decay i * U + (p.decay i - p.decay j) * (g t).1 j) +
          ∑ ℓ : Fin m, ((g t).2.1 i ℓ - (g t).2.1 j ℓ) * p.activation ℓ ((g t).1 ℓ) +
          p.memGain * (memristorWindow (p.windowCap i) (g t).2.2 * (g t).1 i -
            memristorWindow (p.windowCap j) (g t).2.2 * (g t).1 j) +
          (p.bias i - p.bias j) - (m : ℝ) * P * U) * U =
        (-(p.decay i * U + (p.decay i - p.decay j) * (g t).1 j)) * U +
          (∑ ℓ : Fin m, ((g t).2.1 i ℓ - (g t).2.1 j ℓ) * p.activation ℓ ((g t).1 ℓ)) * U +
          p.memGain * (memristorWindow (p.windowCap i) (g t).2.2 * (g t).1 i -
            memristorWindow (p.windowCap j) (g t).2.2 * (g t).1 j) * U +
          (p.bias i - p.bias j) * U - (m : ℝ) * P * U ^ 2 := by ring
    have hμ_eq : -p.aMin * U ^ 2 + (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2 * U ^ 2 -
        (m : ℝ) * P * U ^ 2 = -μ * U ^ 2 := by
      dsimp [μ]; rw [FmHHNNParams.gapDecayRate_def]; ring
    have hB_eq : p.aDiffMax * u_bound * |U| +
        2 * Real.sqrt (m : ℝ) * p.actBound * (W₀ * Real.sqrt (p.decayProfile t) +
          (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2) *
          |U| + p.memGain * p.etaDiffMax * u_bound ^ 2 * |U| + p.jDiffMax * |U| =
        B * |U| := by
      dsimp [B, W₀]; rw [FmHHNNParams.gapForcingAt_def]; ring
    change (1 / 2 : ℝ) * caputoDeriv p.alpha 0 (fun s ↦ ((g s).1 i - (g s).1 j) ^ 2) t ≤ _ at hali
    linarith
  have hcomp_sq : -μ * U ^ 2 + B * |U| ≤ -(1 / 2 : ℝ) * μ * U ^ 2 + B ^ 2 / (2 * μ) := by
    have hsq : 0 ≤ (μ * |U| - B) ^ 2 := sq_nonneg _
    have hdiv : 0 ≤ (μ * |U| - B) ^ 2 / (2 * μ) := div_nonneg hsq (by positivity)
    have habs_sq : |U| ^ 2 = U ^ 2 := sq_abs U
    have hid : (μ * |U| - B) ^ 2 / (2 * μ) =
        (1 / 2 : ℝ) * μ * U ^ 2 + B ^ 2 / (2 * μ) - B * |U| := by
      field_simp [hμ_pos.ne']
      rw [← habs_sq]
      ring
    linarith
  have hdouble : (2 : ℝ) * (-(1 / 2 : ℝ) * μ * U ^ 2 + B ^ 2 / (2 * μ)) =
      B ^ 2 / μ - μ * U ^ 2 := by
    field_simp [hμ_pos.ne']
    ring
  linarith

end GapEnergy

/-! ### Synchronization Threshold $P_\alpha^*(\varepsilon)$ and Monotonicity (`\eqref{Ph}`) -/

section SyncThreshold

variable {m : ℕ} [NeZero m] {p : FmHHNNParams m}

/-- Numerator $B_\alpha = a^* M^{1/2}(\alpha) + k\eta^* M^{3/2}(\alpha) +
2\sqrt{m}\beta\bigl(1 + \frac{1}{c}\sqrt{m\Gamma(\alpha)}\lambda\beta^2\bigr) + J^*$ in the
synchronization threshold `\eqref{Ph}`. -/
noncomputable def FmHHNNParams.syncNumerator (q : FmHHNNParams m) : ℝ :=
  q.aDiffMax * Real.sqrt q.absorbingRadiusSq +
    q.memGain * q.etaDiffMax * q.absorbingRadiusSq * Real.sqrt q.absorbingRadiusSq +
    2 * Real.sqrt (m : ℝ) * q.actBound *
      (1 + (1 / q.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma q.alpha) * q.lamMax * q.actBound ^ 2) +
    q.jDiffMax

theorem FmHHNNParams.syncNumerator_def (q : FmHHNNParams m) :
    q.syncNumerator =
      q.aDiffMax * Real.sqrt q.absorbingRadiusSq +
        q.memGain * q.etaDiffMax * q.absorbingRadiusSq * Real.sqrt q.absorbingRadiusSq +
        2 * Real.sqrt (m : ℝ) * q.actBound *
          (1 + (1 / q.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma q.alpha) *
            q.lamMax * q.actBound ^ 2) +
        q.jDiffMax := rfl

/-- **Synchronization coupling threshold** $P_\alpha^*(\varepsilon)$ (`\eqref{Ph}`, line 539,
with the $\sqrt{\Gamma(\alpha)}$ factor from `\eqref{Vsp}`):
$$P_\alpha^*(\varepsilon) = \frac{\sqrt{\Gamma(\alpha)}}{m\,\varepsilon}\, B_\alpha.$$ -/
noncomputable def FmHHNNParams.syncThreshold (q : FmHHNNParams m) (ε : ℝ) : ℝ :=
  (Real.sqrt (Real.Gamma q.alpha) / ((m : ℝ) * ε)) * q.syncNumerator

theorem FmHHNNParams.syncThreshold_def (q : FmHHNNParams m) (ε : ℝ) :
    q.syncThreshold ε = (Real.sqrt (Real.Gamma q.alpha) / ((m : ℝ) * ε)) * q.syncNumerator := rfl

/-- Replace the fractional order $\alpha$ in `FmHHNNParams m` while keeping all other network
parameters fixed. -/
def FmHHNNParams.withAlpha (q : FmHHNNParams m) (α : ℝ) : FmHHNNParams m :=
  { q with alpha := α }

omit [NeZero m] in
@[simp] lemma FmHHNNParams.withAlpha_alpha (q : FmHHNNParams m) (α : ℝ) :
    (q.withAlpha α).alpha = α := rfl

@[simp] lemma FmHHNNParams.withAlpha_aMin (q : FmHHNNParams m) (α : ℝ) :
    (q.withAlpha α).aMin = q.aMin := rfl

@[simp] lemma FmHHNNParams.withAlpha_jMax (q : FmHHNNParams m) (α : ℝ) :
    (q.withAlpha α).jMax = q.jMax := rfl

@[simp] lemma FmHHNNParams.withAlpha_etaMax (q : FmHHNNParams m) (α : ℝ) :
    (q.withAlpha α).etaMax = q.etaMax := rfl

@[simp] lemma FmHHNNParams.withAlpha_gammaMax (q : FmHHNNParams m) (α : ℝ) :
    (q.withAlpha α).gammaMax = q.gammaMax := rfl

@[simp] lemma FmHHNNParams.withAlpha_etaDiffMax (q : FmHHNNParams m) (α : ℝ) :
    (q.withAlpha α).etaDiffMax = q.etaDiffMax := rfl

@[simp] lemma FmHHNNParams.withAlpha_lyapunovWeight (q : FmHHNNParams m) (α : ℝ) :
    (q.withAlpha α).lyapunovWeight = q.lyapunovWeight := rfl

@[simp] lemma FmHHNNParams.withAlpha_lyapunovDecay (q : FmHHNNParams m) (α : ℝ) :
    (q.withAlpha α).lyapunovDecay = q.lyapunovDecay := rfl

omit [NeZero m] in
@[simp] lemma FmHHNNParams.withAlpha_memGain (q : FmHHNNParams m) (α : ℝ) :
    (q.withAlpha α).memGain = q.memGain := rfl

omit [NeZero m] in
@[simp] lemma FmHHNNParams.withAlpha_memDecay (q : FmHHNNParams m) (α : ℝ) :
    (q.withAlpha α).memDecay = q.memDecay := rfl

omit [NeZero m] in
@[simp] lemma FmHHNNParams.withAlpha_actBound (q : FmHHNNParams m) (α : ℝ) :
    (q.withAlpha α).actBound = q.actBound := rfl

lemma StandingAssumptions.withAlpha {α : ℝ} (hp : StandingAssumptions p)
    (hα0 : 0 < α) (hα1 : α < 1) :
    StandingAssumptions (p.withAlpha α) where
  alpha_pos := hα0
  alpha_lt_one := hα1
  decay_pos := hp.decay_pos
  memDecay_pos := hp.memDecay_pos
  memGain_nonneg := hp.memGain_nonneg
  windowCap_pos := hp.windowCap_pos
  weightDecay_pos := hp.weightDecay_pos
  actBound_nonneg := hp.actBound_nonneg
  activation_locallyLipschitz := hp.activation_locallyLipschitz
  activation_bounded := hp.activation_bounded
  dissipativity_cond := hp.dissipativity_cond

lemma StandingAssumptions.syncNumerator_nonneg (hp : StandingAssumptions p) :
    0 ≤ p.syncNumerator := by
  rw [FmHHNNParams.syncNumerator_def]
  have hM_nn : 0 ≤ p.absorbingRadiusSq := zero_le_one.trans hp.absorbingRadiusSq_ge_one
  have := hp.aDiffMax_nonneg; have := hp.memGain_nonneg; have := hp.etaDiffMax_nonneg
  have := hp.actBound_nonneg; have := hp.cMin_pos; have := hp.lamMax_nonneg
  have := hp.jDiffMax_nonneg; have := (Real.Gamma_pos_of_pos hp.alpha_pos).le
  positivity

lemma StandingAssumptions.syncThreshold_nonneg (hp : StandingAssumptions p)
    {ε : ℝ} (hε : 0 < ε) :
    0 ≤ p.syncThreshold ε := by
  rw [FmHHNNParams.syncThreshold_def]
  have hm := hp.m_pos
  have hnum := hp.syncNumerator_nonneg
  positivity

lemma StandingAssumptions.syncNumerator_pos (hp : StandingAssumptions p)
    (hnondeg : 0 < p.aDiffMax + p.memGain * p.etaDiffMax + p.actBound + p.jDiffMax) :
    0 < p.syncNumerator := by
  rw [FmHHNNParams.syncNumerator_def]
  have hM_ge : 1 ≤ p.absorbingRadiusSq := hp.absorbingRadiusSq_ge_one
  have hM_pos : 0 < p.absorbingRadiusSq := zero_lt_one.trans_le hM_ge
  have hm := hp.m_pos
  have hG_pos : 0 < Real.Gamma p.alpha := Real.Gamma_pos_of_pos hp.alpha_pos
  have hc := hp.cMin_pos
  have hl := hp.lamMax_nonneg
  have hb := hp.actBound_nonneg
  have ha := hp.aDiffMax_nonneg
  have hk := hp.memGain_nonneg
  have hη := hp.etaDiffMax_nonneg
  have hj := hp.jDiffMax_nonneg
  have ht1_nn : 0 ≤ p.aDiffMax * Real.sqrt p.absorbingRadiusSq := by positivity
  have ht2_nn : 0 ≤ p.memGain * p.etaDiffMax * p.absorbingRadiusSq *
      Real.sqrt p.absorbingRadiusSq := by positivity
  have ht3_nn : 0 ≤ 2 * Real.sqrt (m : ℝ) * p.actBound *
      (1 + (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) *
        p.lamMax * p.actBound ^ 2) := by
    positivity
  by_contra hle
  push Not at hle
  have hz1 : p.aDiffMax * Real.sqrt p.absorbingRadiusSq = 0 := by linarith
  have hz2 : p.memGain * p.etaDiffMax * p.absorbingRadiusSq *
      Real.sqrt p.absorbingRadiusSq = 0 := by linarith
  have hz3 : 2 * Real.sqrt (m : ℝ) * p.actBound *
      (1 + (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) *
        p.lamMax * p.actBound ^ 2) = 0 := by linarith
  have hz4 : p.jDiffMax = 0 := by linarith
  have ha0 : p.aDiffMax = 0 :=
    (mul_eq_zero.mp hz1).resolve_right (Real.sqrt_pos.mpr hM_pos).ne'
  have hkη0 : p.memGain * p.etaDiffMax = 0 := by
    have h1 := (mul_eq_zero.mp hz2).resolve_right (Real.sqrt_pos.mpr hM_pos).ne'
    exact (mul_eq_zero.mp h1).resolve_right hM_pos.ne'
  have hb0 : p.actBound = 0 := by
    have hbr_pos : 0 < 1 + (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) *
        p.lamMax * p.actBound ^ 2 := by positivity
    have h1 := (mul_eq_zero.mp hz3).resolve_right hbr_pos.ne'
    exact (mul_eq_zero.mp h1).resolve_left (by positivity)
  linarith

lemma StandingAssumptions.syncThreshold_pos (hp : StandingAssumptions p)
    {ε : ℝ} (hε : 0 < ε)
    (hnondeg : 0 < p.aDiffMax + p.memGain * p.etaDiffMax + p.actBound + p.jDiffMax) :
    0 < p.syncThreshold ε := by
  rw [FmHHNNParams.syncThreshold_def]
  have hm := hp.m_pos
  have hG := Real.Gamma_pos_of_pos hp.alpha_pos
  have hnum := hp.syncNumerator_pos hnondeg
  positivity

/-- Antitonicity of the synchronization numerator $B_\alpha$ in $\alpha \in (0, 1)$. -/
theorem syncNumerator_antitoneOn_alpha (hp : StandingAssumptions p) :
    AntitoneOn (fun α : ℝ ↦ (p.withAlpha α).syncNumerator) (Ioo 0 1) := by
  intro α₁ hα₁ α₂ hα₂ h12
  change (p.withAlpha α₂).syncNumerator ≤ (p.withAlpha α₁).syncNumerator
  have hp₁ := hp.withAlpha hα₁.1 hα₁.2
  have hp₂ := hp.withAlpha hα₂.1 hα₂.2
  have hG_le : Real.Gamma α₂ ≤ Real.Gamma α₁ :=
    Real.Gamma_strictAntiOn_Ioc.antitoneOn ⟨hα₁.1, hα₁.2.le⟩ ⟨hα₂.1, hα₂.2.le⟩ h12
  have hG₁_pos : 0 < Real.Gamma α₁ := Real.Gamma_pos_of_pos hα₁.1
  have hG₂_pos : 0 < Real.Gamma α₂ := Real.Gamma_pos_of_pos hα₂.1
  have hM_le : (p.withAlpha α₂).absorbingRadiusSq ≤ (p.withAlpha α₁).absorbingRadiusSq := by
    rw [FmHHNNParams.absorbingRadiusSq_def, FmHHNNParams.absorbingRadiusSq_def]
    dsimp [FmHHNNParams.withAlpha]
    have hm := hp.m_pos
    have hgc := hp.gammaQuadCoeff_pos
    have hdg := hp.dissipGap_pos
    have hld := hp.lyapunovDecay_pos
    have hj := hp.jMax_nonneg
    have hb := hp.actBound_nonneg
    have hc := hp.cMin_pos
    have hl := hp.lamMax_nonneg
    have hmin_pos : 0 < min ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay)
        (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) := lt_min hgc hdg
    have hden_pos : 0 < p.lyapunovDecay *
        min ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay)
          (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) *
        (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) := by positivity
    refine add_le_add_right (div_le_div_of_nonneg_right ?_ hden_pos.le) 1
    have hbr₂_nn : 0 ≤ p.jMax + Real.sqrt (m : ℝ) * p.actBound * (1 + (1 / p.cMin) *
        Real.sqrt ((m : ℝ) * Real.Gamma α₂) * p.lamMax * p.actBound ^ 2) := by positivity
    have hbr_le : p.jMax + Real.sqrt (m : ℝ) * p.actBound * (1 + (1 / p.cMin) *
        Real.sqrt ((m : ℝ) * Real.Gamma α₂) * p.lamMax * p.actBound ^ 2) ≤
        p.jMax + Real.sqrt (m : ℝ) * p.actBound * (1 + (1 / p.cMin) *
          Real.sqrt ((m : ℝ) * Real.Gamma α₁) * p.lamMax * p.actBound ^ 2) := by
      gcongr
    have hsq_le : (p.jMax + Real.sqrt (m : ℝ) * p.actBound * (1 + (1 / p.cMin) *
        Real.sqrt ((m : ℝ) * Real.Gamma α₂) * p.lamMax * p.actBound ^ 2)) ^ 2 ≤
        (p.jMax + Real.sqrt (m : ℝ) * p.actBound * (1 + (1 / p.cMin) *
          Real.sqrt ((m : ℝ) * Real.Gamma α₁) * p.lamMax * p.actBound ^ 2)) ^ 2 := by
      nlinarith
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG_le hm.le) hgc.le)
      hsq_le (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le hG₁_pos.le) hgc.le)
  rw [FmHHNNParams.syncNumerator_def, FmHHNNParams.syncNumerator_def]
  have hM₂_nn : 0 ≤ (p.withAlpha α₂).absorbingRadiusSq :=
    zero_le_one.trans hp₂.absorbingRadiusSq_ge_one
  have hM₁_nn : 0 ≤ (p.withAlpha α₁).absorbingRadiusSq :=
    zero_le_one.trans hp₁.absorbingRadiusSq_ge_one
  have hrtM : Real.sqrt (p.withAlpha α₂).absorbingRadiusSq ≤
      Real.sqrt (p.withAlpha α₁).absorbingRadiusSq := Real.sqrt_le_sqrt hM_le
  have ha := hp.aDiffMax_nonneg; have hk := hp.memGain_nonneg; have hη := hp.etaDiffMax_nonneg
  have hb := hp.actBound_nonneg; have hc := hp.cMin_pos; have hl := hp.lamMax_nonneg
  have hm := hp.m_pos
  have hrtG : Real.sqrt ((m : ℝ) * Real.Gamma α₂) ≤ Real.sqrt ((m : ℝ) * Real.Gamma α₁) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hG_le hm.le)
  have h1 : (p.withAlpha α₂).aDiffMax * Real.sqrt (p.withAlpha α₂).absorbingRadiusSq ≤
      (p.withAlpha α₁).aDiffMax * Real.sqrt (p.withAlpha α₁).absorbingRadiusSq :=
    mul_le_mul_of_nonneg_left hrtM ha
  have h2 : (p.withAlpha α₂).memGain * (p.withAlpha α₂).etaDiffMax *
      (p.withAlpha α₂).absorbingRadiusSq * Real.sqrt (p.withAlpha α₂).absorbingRadiusSq ≤
      (p.withAlpha α₁).memGain * (p.withAlpha α₁).etaDiffMax *
        (p.withAlpha α₁).absorbingRadiusSq * Real.sqrt (p.withAlpha α₁).absorbingRadiusSq := by
    have hhk : 0 ≤ p.memGain * p.etaDiffMax := mul_nonneg hk hη
    calc p.memGain * p.etaDiffMax *
            (p.withAlpha α₂).absorbingRadiusSq * Real.sqrt (p.withAlpha α₂).absorbingRadiusSq
        = (p.memGain * p.etaDiffMax) * ((p.withAlpha α₂).absorbingRadiusSq *
            Real.sqrt (p.withAlpha α₂).absorbingRadiusSq) := by
          ring
      _ ≤ (p.memGain * p.etaDiffMax) * ((p.withAlpha α₁).absorbingRadiusSq *
            Real.sqrt (p.withAlpha α₁).absorbingRadiusSq) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hM_le hrtM (Real.sqrt_nonneg _) hM₁_nn) hhk
      _ = p.memGain * p.etaDiffMax * (p.withAlpha α₁).absorbingRadiusSq *
            Real.sqrt (p.withAlpha α₁).absorbingRadiusSq := by
          ring
  have h3 : 2 * Real.sqrt (m : ℝ) * (p.withAlpha α₂).actBound *
        (1 + (1 / (p.withAlpha α₂).cMin) *
          Real.sqrt ((m : ℝ) * Real.Gamma (p.withAlpha α₂).alpha) *
          (p.withAlpha α₂).lamMax * (p.withAlpha α₂).actBound ^ 2) ≤
      2 * Real.sqrt (m : ℝ) * (p.withAlpha α₁).actBound *
        (1 + (1 / (p.withAlpha α₁).cMin) *
          Real.sqrt ((m : ℝ) * Real.Gamma (p.withAlpha α₁).alpha) *
          (p.withAlpha α₁).lamMax * (p.withAlpha α₁).actBound ^ 2) := by
    change 2 * Real.sqrt (m : ℝ) * p.actBound *
        (1 + (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma α₂) * p.lamMax * p.actBound ^ 2) ≤
      2 * Real.sqrt (m : ℝ) * p.actBound *
        (1 + (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma α₁) * p.lamMax * p.actBound ^ 2)
    gcongr
  have h4 : (p.withAlpha α₂).jDiffMax = (p.withAlpha α₁).jDiffMax := rfl
  have ha_eq : (p.withAlpha α₂).aDiffMax = (p.withAlpha α₁).aDiffMax := rfl
  have hk_eq : (p.withAlpha α₂).memGain = (p.withAlpha α₁).memGain := rfl
  have hη_eq : (p.withAlpha α₂).etaDiffMax = (p.withAlpha α₁).etaDiffMax := rfl
  linarith

/-- Monotone (antitone) dependence of $P_\alpha^*(\varepsilon)$ on $\alpha \in (0, 1)$ for every
network satisfying `StandingAssumptions`. -/
theorem syncThreshold_antitoneOn_alpha (hp : StandingAssumptions p)
    {ε : ℝ} (hε : 0 < ε) :
    AntitoneOn (fun α : ℝ ↦ (p.withAlpha α).syncThreshold ε) (Ioo 0 1) := by
  intro α₁ hα₁ α₂ hα₂ h12
  change (p.withAlpha α₂).syncThreshold ε ≤ (p.withAlpha α₁).syncThreshold ε
  have hp₂ := hp.withAlpha hα₂.1 hα₂.2
  have hG_le : Real.Gamma α₂ ≤ Real.Gamma α₁ :=
    Real.Gamma_strictAntiOn_Ioc.antitoneOn ⟨hα₁.1, hα₁.2.le⟩ ⟨hα₂.1, hα₂.2.le⟩ h12
  have hnum_le := syncNumerator_antitoneOn_alpha hp hα₁ hα₂ h12
  rw [FmHHNNParams.syncThreshold_def, FmHHNNParams.syncThreshold_def]
  have hm := hp.m_pos
  have hpre : Real.sqrt (Real.Gamma (p.withAlpha α₂).alpha) / ((m : ℝ) * ε) ≤
      Real.sqrt (Real.Gamma (p.withAlpha α₁).alpha) / ((m : ℝ) * ε) := by
    dsimp [FmHHNNParams.withAlpha]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hG_le) (by positivity)
  exact mul_le_mul hpre hnum_le hp₂.syncNumerator_nonneg (by positivity)

/-- **Strict antitonicity of $P_\alpha^*(\varepsilon)$ in $\alpha \in (0, 1)$** (`\label{TM}`,
line 545 & line 608): for every non-degenerate network (`0 < a^* + k\eta^* + \beta + J^*`),
$\alpha \mapsto P_\alpha^*(\varepsilon)$ is strictly decreasing on $(0, 1)$. -/
theorem syncThreshold_strictAntiOn_alpha (hp : StandingAssumptions p)
    {ε : ℝ} (hε : 0 < ε)
    (hnondeg : 0 < p.aDiffMax + p.memGain * p.etaDiffMax + p.actBound + p.jDiffMax) :
    StrictAntiOn (fun α : ℝ ↦ (p.withAlpha α).syncThreshold ε) (Ioo 0 1) := by
  intro α₁ hα₁ α₂ hα₂ h12
  change (p.withAlpha α₂).syncThreshold ε < (p.withAlpha α₁).syncThreshold ε
  have hp₂ := hp.withAlpha hα₂.1 hα₂.2
  have hG_lt : Real.Gamma α₂ < Real.Gamma α₁ :=
    Real.Gamma_strictAntiOn_Ioc ⟨hα₁.1, hα₁.2.le⟩ ⟨hα₂.1, hα₂.2.le⟩ h12
  have hG₂_pos : 0 < Real.Gamma α₂ := Real.Gamma_pos_of_pos hα₂.1
  have hnum₂_pos : 0 < (p.withAlpha α₂).syncNumerator := hp₂.syncNumerator_pos hnondeg
  have hnum_le : (p.withAlpha α₂).syncNumerator ≤ (p.withAlpha α₁).syncNumerator :=
    syncNumerator_antitoneOn_alpha hp hα₁ hα₂ h12.le
  rw [FmHHNNParams.syncThreshold_def, FmHHNNParams.syncThreshold_def]
  have hm := hp.m_pos
  have hpre_lt : Real.sqrt (Real.Gamma (p.withAlpha α₂).alpha) / ((m : ℝ) * ε) <
      Real.sqrt (Real.Gamma (p.withAlpha α₁).alpha) / ((m : ℝ) * ε) := by
    dsimp [FmHHNNParams.withAlpha]
    exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt hG₂_pos.le hG_lt) (by positivity)
  calc (Real.sqrt (Real.Gamma (p.withAlpha α₂).alpha) / ((m : ℝ) * ε)) *
          (p.withAlpha α₂).syncNumerator
      ≤ (Real.sqrt (Real.Gamma (p.withAlpha α₂).alpha) / ((m : ℝ) * ε)) *
          (p.withAlpha α₁).syncNumerator :=
        mul_le_mul_of_nonneg_left hnum_le (by dsimp [FmHHNNParams.withAlpha]; positivity)
    _ < (Real.sqrt (Real.Gamma (p.withAlpha α₁).alpha) / ((m : ℝ) * ε)) *
          (p.withAlpha α₁).syncNumerator :=
        mul_lt_mul_of_pos_right hpre_lt (lt_of_lt_of_le hnum₂_pos hnum_le)

end SyncThreshold

/-! ### Theorem 4.1: Asymptotic Gap Bound and Robust Synchronizability (`\label{TM}`) -/

section MainSynchronization

/-- **Asymptotic pairwise gap bound** (`\eqref{Vb}`, `\eqref{Vsp}`, lines 591–607):
under `StandingAssumptions` and $P \ge 0$, for every initial state $g^0 \in X$ and every pair
of neurons $i, j \in \{1, \dots, m\}$,
$$\limsup_{t \to \infty} |u_i(t; g^0) - u_j(t; g^0)|
  \le \frac{\sqrt{\Gamma(\alpha)}}{a - \frac{1}{2} k \eta^2 + m P}\, B_\alpha.$$ -/
theorem limsup_gap_le_of_nonneg {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) {P : ℝ} (hP : 0 ≤ P)
    (g₀ : NetworkState m) (i j : Fin m) :
    limsup (fun t : ℝ ↦ |(globalNetworkSolution hp hP g₀ t).1 i -
      (globalNetworkSolution hp hP g₀ t).1 j|) atTop ≤
      (Real.sqrt (Real.Gamma p.alpha) / p.gapDecayRate P) * p.syncNumerator := by
  let g := globalNetworkSolution hp hP g₀
  have hg_glob : IsGlobalNetworkSolution p P g₀ g := globalNetworkSolution_spec hp hP g₀
  set μ : ℝ := p.gapDecayRate P
  set B_sync : ℝ := p.syncNumerator
  have hμ_pos : 0 < μ := hp.gapDecayRate_pos hP
  have hB_nn : 0 ≤ B_sync := hp.syncNumerator_nonneg
  have hGα_pos : 0 < Real.Gamma p.alpha := Real.Gamma_pos_of_pos hp.alpha_pos
  have hGα1_pos : 0 < Real.Gamma (1 + p.alpha) :=
    Real.Gamma_pos_of_pos (by linarith [hp.alpha_pos] : 0 < 1 + p.alpha)
  obtain ⟨T₁_raw, _, hT₁_raw⟩ := eventually_in_absorbingBall hp hP g₀
  let T₁ : ℝ := max T₁_raw 1
  have hT₁_pos : 0 < T₁ := zero_lt_one.trans_le (le_max_right _ _)
  have hT₁_abs : ∀ τ : ℝ, T₁ < τ →
      ∑ ℓ : Fin m, (g τ).1 ℓ ^ 2 + (g τ).2.2 ^ 2 < p.absorbingRadiusSq ∧
      initialWeightNorm g₀.2.1 * Real.sqrt (p.decayProfile τ) < 1 :=
    fun τ hτ ↦ hT₁_raw τ (lt_of_le_of_lt (le_max_left _ _) hτ)
  let V₀ : ℝ := ∑ ℓ : Fin m, p.lyapunovWeight * g₀.1 ℓ ^ 2 + g₀.2.2 ^ 2
  let minC : ℝ := min p.lyapunovWeight 1
  have hminC_pos : 0 < minC := lt_min hp.lyapunovWeight_pos zero_lt_one
  let W₀ : ℝ := initialWeightNorm g₀.2.1
  have hW₀_nn : 0 ≤ W₀ := initialWeightNorm_nonneg g₀.2.1
  let Q_ur : ℝ := (V₀ + (p.lyapunovRhs W₀ / p.lyapunovDecay) * Real.Gamma p.alpha) / minC
  have hQ_nn : 0 ≤ Q_ur := by
    have hV0_nn : 0 ≤ V₀ :=
      add_nonneg (Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg hp.lyapunovWeight_pos.le (sq_nonneg _))
        (sq_nonneg _)
    have := hp.lyapunovRhs_nonneg hW₀_nn; have := hp.lyapunovDecay_pos; positivity
  let U_hist : ℝ := Real.sqrt Q_ur
  have hU_hist_nn : 0 ≤ U_hist := Real.sqrt_nonneg _
  let K_hist : ℝ := (p.gapForcingAt W₀ U_hist 0) ^ 2 / μ
  have hK_hist_nn : 0 ≤ K_hist := div_nonneg (sq_nonneg _) hμ_pos.le
  let A_hist : ℝ := ((K_hist + 1) / Real.Gamma p.alpha) * T₁
  have hA_hist_nn : 0 ≤ A_hist := by positivity
  let Y : ℝ → ℝ := fun s ↦ ((g s).1 i - (g s).1 j) ^ 2
  let L_lim : ℝ := (Real.sqrt (Real.Gamma p.alpha) / μ) * B_sync
  have hL_nn : 0 ≤ L_lim := by positivity
  have hev_lt : ∀ ε_gap : ℝ, 0 < ε_gap →
      ∀ᶠ t : ℝ in atTop, |(g t).1 i - (g t).1 j| < L_lim + ε_gap := by
    intro ε_gap hε_gap
    let η_sq : ℝ := ε_gap ^ 2 + 2 * L_lim * ε_gap
    have hη_sq_pos : 0 < η_sq := by positivity
    let A_init : ℝ := Y 0 * Real.Gamma (1 + p.alpha) / μ
    have hA_init_nn : 0 ≤ A_init := div_nonneg (mul_nonneg (sq_nonneg _) hGα1_pos.le) hμ_pos.le
    let T_init : ℝ := ((A_init + 1) / (η_sq / 2)) ^ (1 / p.alpha) + 1
    let T_hist : ℝ := ((A_hist + 1) / (η_sq / 2)) ^ (1 / (1 - p.alpha)) + T₁ + 1
    let T_end : ℝ := max (T₁ + 1) (max T_init T_hist)
    rw [eventually_atTop]
    refine ⟨T_end, fun t ht ↦ ?_⟩
    have ht_gt_T₁ : T₁ < t := by
      have : T₁ + 1 ≤ t := (le_max_left _ _).trans ht
      linarith
    have ht_pos : 0 < t := hT₁_pos.trans ht_gt_T₁
    have hLip := locallyLipschitz_networkVectorField hp P
    have hg_Icc : IsNetworkSolutionOn p P (Icc 0 t) g₀ g := hg_glob.mono Icc_subset_Ici_self
    have hv_Icc :
        IsVolterraCaputoSolutionOn p.alpha 0 (Icc 0 t) univ (networkVectorField p P) g₀ g :=
      hg_Icc.isVolterraCaputoSolutionOn hp.alpha_pos hp.alpha_lt_one
        (left_mem_Icc.mpr ht_pos.le) Icc_subset_Ici_self
    have hac_g := hg_Icc.ac_on t (right_mem_Icc.mpr ht_pos.le) ht_pos.le
    have hac_gap : AbsolutelyContinuousOnInterval (fun s ↦ (g s).1 i - (g s).1 j) 0 t :=
      (uProj i - uProj j).lipschitzWith.comp_absolutelyContinuousOnInterval hac_g
    have hac_Y : AbsolutelyContinuousOnInterval Y 0 t := absolutelyContinuousOnInterval_sq hac_gap
    have hvoc := sub_mittagLefflerOne_eq_integral_caputoDeriv_add hp.alpha_pos hp.alpha_lt_one
      hμ_pos.le hac_Y (right_mem_Icc.mpr ht_pos.le)
    simp only [sub_zero] at hvoc
    have hint_full := integrableOn_mittagLeffler_mul_caputoDeriv_add hp.alpha_pos hp.alpha_lt_one
      hμ_pos.le hac_Y (right_mem_Icc.mpr ht_pos.le)
    have hae_split : Ioo (0 : ℝ) t =ᵐ[volume] Ioo 0 T₁ ∪ Ioo T₁ t := by
      have hdiff : (Ioo (0 : ℝ) t \ (Ioo 0 T₁ ∪ Ioo T₁ t)) ⊆ ({T₁} : Set ℝ) := by
        intro s ⟨hs, hnot⟩
        simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact hnot.1.elim (not_lt_of_ge · hs.1) (not_lt_of_ge · h)
        · exact hnot.2.elim (not_lt_of_ge · h) (not_lt_of_ge · hs.2)
      have hsub : Ioo 0 T₁ ∪ Ioo T₁ t ⊆ Ioo 0 t :=
        union_subset (Ioo_subset_Ioo_right ht_gt_T₁.le) (Ioo_subset_Ioo_left hT₁_pos.le)
      rw [ae_eq_set]
      exact ⟨measure_mono_null hdiff (measure_singleton T₁), by simp [sdiff_eq_empty.mpr hsub]⟩
    have hsplit : (∫ τ in Ioo 0 t, (t - τ) ^ (p.alpha - 1) *
          Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) *
          (caputoDeriv p.alpha 0 Y τ + μ * Y τ)) =
        (∫ τ in Ioo 0 T₁, (t - τ) ^ (p.alpha - 1) *
          Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) *
          (caputoDeriv p.alpha 0 Y τ + μ * Y τ)) +
        (∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
          Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) *
          (caputoDeriv p.alpha 0 Y τ + μ * Y τ)) := by
      rw [setIntegral_congr_set hae_split]
      exact setIntegral_union (disjoint_left.mpr fun _ h₁ h₂ ↦ (h₁.2.trans h₂.1).false)
        measurableSet_Ioo (hint_full.mono_set (Ioo_subset_Ioo_right ht_gt_T₁.le))
        (hint_full.mono_set (Ioo_subset_Ioo_left hT₁_pos.le))
    have hI1 : (∫ τ in Ioo 0 T₁, (t - τ) ^ (p.alpha - 1) *
          Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) *
          (caputoDeriv p.alpha 0 Y τ + μ * Y τ)) ≤
        A_hist * (t - T₁) ^ (p.alpha - 1) := by
      have hconst_int : IntegrableOn (fun _ : ℝ ↦
          ((K_hist + 1) / Real.Gamma p.alpha) * (t - T₁) ^ (p.alpha - 1)) (Ioo 0 T₁) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      refine (integral_mono_ae (hint_full.mono_set (Ioo_subset_Ioo_right ht_gt_T₁.le))
        hconst_int ?_).trans ?_
      · change ∀ᵐ τ ∂volume.restrict (Ioo 0 T₁), _
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine ae_of_all _ fun τ hτ ↦ ?_
        have htτ : 0 < t - τ := by linarith [hτ.2, ht_gt_T₁]
        have hml_pos : 0 < Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) := by
          rw [neg_mul]
          exact Real.mittagLeffler_neg_pos hp.alpha_pos hp.alpha_lt_one.le le_rfl
            (mul_nonneg hμ_pos.le (Real.rpow_nonneg htτ.le _))
        have hml_le : Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) ≤
            1 / Real.Gamma p.alpha := by
          rw [neg_mul, one_div]
          exact Real.mittagLeffler_neg_le_inv_Gamma hp.alpha_pos hp.alpha_lt_one.le le_rfl
            (mul_nonneg hμ_pos.le (Real.rpow_nonneg htτ.le _))
        have hrpow_le : (t - τ) ^ (p.alpha - 1) ≤ (t - T₁) ^ (p.alpha - 1) :=
          Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht_gt_T₁) (by linarith [hτ.2])
            (by linarith [hp.alpha_lt_one])
        have hstate_τ : ∑ ℓ : Fin m, (g τ).1 ℓ ^ 2 + (g τ).2.2 ^ 2 ≤ U_hist ^ 2 := by
          rw [Real.sq_sqrt hQ_nn]
          have hgron := neuron_memristor_gronwall_bound hp hP ht_pos hv_Icc
            ⟨hτ.1.le, (hτ.2.trans ht_gt_T₁).le⟩
          rw [le_div_iff₀' hminC_pos]
          have hV0_nn : 0 ≤ V₀ :=
            add_nonneg
              (Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg hp.lyapunovWeight_pos.le (sq_nonneg _))
              (sq_nonneg _)
          have hrat_le : Real.Gamma (1 + p.alpha) /
              (Real.Gamma (1 + p.alpha) + p.lyapunovDecay * τ ^ p.alpha) ≤ 1 := by
            have := hp.lyapunovDecay_pos; have := Real.rpow_nonneg hτ.1.le p.alpha
            rw [div_le_one (by positivity)]
            linarith [mul_nonneg hp.lyapunovDecay_pos.le (Real.rpow_nonneg hτ.1.le p.alpha)]
          have h1 : V₀ * (Real.Gamma (1 + p.alpha) /
              (Real.Gamma (1 + p.alpha) + p.lyapunovDecay * τ ^ p.alpha)) ≤ V₀ :=
            mul_le_of_le_one_right hV0_nn hrat_le
          dsimp [V₀, minC, W₀] at h1 ⊢
          linarith
        have hgap_τ := gap_sq_caputo_bound_of_volterra hp hP ht_pos hU_hist_nn hv_Icc
          ⟨hτ.1, hτ.2.trans ht_gt_T₁⟩ hstate_τ i j
        have hforcing_le : p.gapForcingAt W₀ U_hist τ ≤ p.gapForcingAt W₀ U_hist 0 := by
          rw [FmHHNNParams.gapForcingAt_def, FmHHNNParams.gapForcingAt_def]
          have hanti : p.decayProfile τ ≤ p.decayProfile 0 :=
            hp.decayProfile_antitone le_rfl hτ.1.le hτ.1.le
          have hb := hp.actBound_nonneg; have hm := hp.m_pos
          gcongr
        have hcap_le : caputoDeriv p.alpha 0 Y τ + μ * Y τ ≤ K_hist + 1 := by
          have hsq_le : (p.gapForcingAt W₀ U_hist τ) ^ 2 ≤ (p.gapForcingAt W₀ U_hist 0) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (hp.gapForcingAt_nonneg hW₀_nn hU_hist_nn hτ.1.le),
                abs_of_nonneg (hp.gapForcingAt_nonneg hW₀_nn hU_hist_nn le_rfl)]
              exact hforcing_le)
          have hdiv_le : (p.gapForcingAt W₀ U_hist τ) ^ 2 / μ ≤ K_hist :=
            div_le_div_of_nonneg_right hsq_le hμ_pos.le
          dsimp [Y, μ, W₀] at hgap_τ ⊢
          linarith
        calc (t - τ) ^ (p.alpha - 1) *
                Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) *
                (caputoDeriv p.alpha 0 Y τ + μ * Y τ)
            ≤ (t - τ) ^ (p.alpha - 1) *
                Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) *
                (K_hist + 1) :=
              mul_le_mul_of_nonneg_left hcap_le
                (mul_nonneg (Real.rpow_nonneg htτ.le _) hml_pos.le)
          _ ≤ (t - T₁) ^ (p.alpha - 1) * (1 / Real.Gamma p.alpha) * (K_hist + 1) := by
              have h1 : (t - τ) ^ (p.alpha - 1) *
                  Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) ≤
                  (t - T₁) ^ (p.alpha - 1) * (1 / Real.Gamma p.alpha) :=
                mul_le_mul hrpow_le hml_le hml_pos.le
                  (Real.rpow_nonneg (sub_nonneg.mpr ht_gt_T₁.le) _)
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = ((K_hist + 1) / Real.Gamma p.alpha) * (t - T₁) ^ (p.alpha - 1) := by ring
      · rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith [hT₁_pos]), sub_zero, smul_eq_mul]
        dsimp [A_hist]; ring_nf; exact le_rfl
    have hconst_id := sub_mittagLefflerOne_eq_integral_caputoDeriv_add hp.alpha_pos hp.alpha_lt_one
      hμ_pos.le
      (contDiffOn_const.absolutelyContinuousOnInterval :
        AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) 0 t)
      (right_mem_Icc.mpr ht_pos.le)
    simp only [one_mul, caputoDeriv_const, zero_add, mul_one, sub_zero, integral_mul_const]
      at hconst_id
    have hkern_int_full : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (p.alpha - 1) *
        Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha)) (Ioo 0 t) := by
      have h1 := integrableOn_mittagLeffler_mul_caputoDeriv_add hp.alpha_pos hp.alpha_lt_one
        hμ_pos.le
        (contDiffOn_const.absolutelyContinuousOnInterval :
          AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) 0 t)
        (right_mem_Icc.mpr ht_pos.le)
      simp only [caputoDeriv_const, zero_add, mul_one] at h1
      exact IntegrableOn.congr_fun (h1.div_const μ)
        (fun τ _ ↦ by rw [mul_div_cancel_right₀ _ hμ_pos.ne']) measurableSet_Ioo
    have hM_nn : 0 ≤ p.absorbingRadiusSq := zero_le_one.trans hp.absorbingRadiusSq_ge_one
    have hI2 : (∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
          Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) *
          (caputoDeriv p.alpha 0 Y τ + μ * Y τ)) ≤
        (B_sync ^ 2 / μ ^ 2) * Real.Gamma p.alpha := by
      have hmono : (∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
            Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) *
            (caputoDeriv p.alpha 0 Y τ + μ * Y τ)) ≤
          ∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
            Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) * (B_sync ^ 2 / μ) := by
        refine integral_mono_ae (hint_full.mono_set (Ioo_subset_Ioo_left hT₁_pos.le))
          ((hkern_int_full.mono_set (Ioo_subset_Ioo_left hT₁_pos.le)).mul_const (B_sync ^ 2 / μ)) ?_
        change ∀ᵐ τ ∂volume.restrict (Ioo T₁ t), _
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine ae_of_all _ fun τ hτ ↦ ?_
        have htτ : 0 < t - τ := sub_pos.mpr hτ.2
        have hml_pos : 0 < Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) := by
          rw [neg_mul]
          exact Real.mittagLeffler_neg_pos hp.alpha_pos hp.alpha_lt_one.le le_rfl
            (mul_nonneg hμ_pos.le (Real.rpow_nonneg htτ.le _))
        obtain ⟨hstate_lt, hw_lt⟩ := hT₁_abs τ hτ.1
        have hstate_sq : ∑ ℓ : Fin m, (g τ).1 ℓ ^ 2 + (g τ).2.2 ^ 2 ≤
            (Real.sqrt p.absorbingRadiusSq) ^ 2 := by
          rw [Real.sq_sqrt hM_nn]
          exact hstate_lt.le
        have hgap_τ := gap_sq_caputo_bound_of_volterra hp hP ht_pos (Real.sqrt_nonneg _) hv_Icc
          ⟨hT₁_pos.trans hτ.1, hτ.2⟩ hstate_sq i j
        have hforcing_le : p.gapForcingAt W₀ (Real.sqrt p.absorbingRadiusSq) τ ≤ B_sync := by
          dsimp [B_sync, W₀]
          rw [FmHHNNParams.gapForcingAt_def, FmHHNNParams.syncNumerator_def]
          have hb := hp.actBound_nonneg; have hm := hp.m_pos
          have hcub_le : p.memGain * p.etaDiffMax * (Real.sqrt p.absorbingRadiusSq) ^ 2 ≤
              p.memGain * p.etaDiffMax * p.absorbingRadiusSq *
                Real.sqrt p.absorbingRadiusSq := by
            rw [Real.sq_sqrt hM_nn]
            have hrt1 : 1 ≤ Real.sqrt p.absorbingRadiusSq := by
              rw [← Real.sqrt_one]
              exact Real.sqrt_le_sqrt hp.absorbingRadiusSq_ge_one
            have hcoeff : 0 ≤ p.memGain * p.etaDiffMax * p.absorbingRadiusSq :=
              mul_nonneg (mul_nonneg hp.memGain_nonneg hp.etaDiffMax_nonneg) hM_nn
            exact le_mul_of_one_le_right hcoeff hrt1
          have h3 : 2 * Real.sqrt (m : ℝ) * p.actBound *
                (initialWeightNorm g₀.2.1 * Real.sqrt (p.decayProfile τ) +
                  (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) *
                    p.lamMax * p.actBound ^ 2) ≤
              2 * Real.sqrt (m : ℝ) * p.actBound *
                (1 + (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) *
                  p.lamMax * p.actBound ^ 2) := by
            gcongr
          linarith
        have hcap_le : caputoDeriv p.alpha 0 Y τ + μ * Y τ ≤ B_sync ^ 2 / μ := by
          have hsq_le : (p.gapForcingAt W₀ (Real.sqrt p.absorbingRadiusSq) τ) ^ 2 ≤ B_sync ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (hp.gapForcingAt_nonneg hW₀_nn (Real.sqrt_nonneg _)
                (hT₁_pos.trans hτ.1).le), abs_of_nonneg hB_nn]
              exact hforcing_le)
          have hdiv_le : (p.gapForcingAt W₀ (Real.sqrt p.absorbingRadiusSq) τ) ^ 2 / μ ≤
              B_sync ^ 2 / μ := div_le_div_of_nonneg_right hsq_le hμ_pos.le
          dsimp [Y, μ, W₀] at hgap_τ ⊢
          linarith
        exact mul_le_mul_of_nonneg_left hcap_le (mul_nonneg (Real.rpow_nonneg htτ.le _) hml_pos.le)
      have hsub_int : (∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
            Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha)) ≤
          ∫ τ in Ioo 0 t, (t - τ) ^ (p.alpha - 1) *
            Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) := by
        refine setIntegral_mono_set hkern_int_full ?_
          (ae_subset.mpr (by simp [sdiff_eq_empty.mpr (Ioo_subset_Ioo_left hT₁_pos.le)]))
        change ∀ᵐ τ ∂volume.restrict (Ioo 0 t), _
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine ae_of_all _ fun τ hτ ↦ ?_
        have htτ : 0 < t - τ := sub_pos.mpr hτ.2
        have hml_pos : 0 < Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) := by
          rw [neg_mul]
          exact Real.mittagLeffler_neg_pos hp.alpha_pos hp.alpha_lt_one.le le_rfl
            (mul_nonneg hμ_pos.le (Real.rpow_nonneg htτ.le _))
        exact mul_nonneg (Real.rpow_nonneg htτ.le _) hml_pos.le
      have hkern_eq : (∫ τ in Ioo 0 t, (t - τ) ^ (p.alpha - 1) *
            Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha)) =
          (1 - Real.mittagLefflerOne p.alpha (-μ * t ^ p.alpha)) / μ :=
        eq_div_of_mul_eq hμ_pos.ne' hconst_id.symm
      have hml_pos : 0 < Real.mittagLefflerOne p.alpha (-μ * t ^ p.alpha) := by
        rw [Real.mittagLefflerOne_def, neg_mul]
        exact Real.mittagLeffler_neg_pos hp.alpha_pos hp.alpha_lt_one.le hp.alpha_lt_one.le
          (mul_nonneg hμ_pos.le (Real.rpow_nonneg ht_pos.le _))
      have hG_gt_one : 1 < Real.Gamma p.alpha :=
        Real.one_lt_Gamma_of_mem_Ioo ⟨hp.alpha_pos, hp.alpha_lt_one⟩
      calc (∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
              Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) *
              (caputoDeriv p.alpha 0 Y τ + μ * Y τ))
          ≤ ∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
              Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) * (B_sync ^ 2 / μ) :=
            hmono
        _ = (∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
              Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha)) * (B_sync ^ 2 / μ) :=
            integral_mul_const _ _
        _ ≤ (∫ τ in Ioo 0 t, (t - τ) ^ (p.alpha - 1) *
              Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha)) * (B_sync ^ 2 / μ) :=
            mul_le_mul_of_nonneg_right hsub_int (by positivity)
        _ = ((1 - Real.mittagLefflerOne p.alpha (-μ * t ^ p.alpha)) / μ) * (B_sync ^ 2 / μ) := by
            rw [hkern_eq]
        _ ≤ (1 / μ) * (B_sync ^ 2 / μ) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by linarith) hμ_pos.le) (by positivity)
        _ ≤ (B_sync ^ 2 / μ ^ 2) * Real.Gamma p.alpha := by
            have heq : (1 / μ) * (B_sync ^ 2 / μ) = B_sync ^ 2 / μ ^ 2 := by ring
            rw [heq]
            exact le_mul_of_one_le_right (by positivity) hG_gt_one.le
    have hml_rat : Real.mittagLefflerOne p.alpha (-μ * t ^ p.alpha) ≤
        Real.Gamma (1 + p.alpha) / (Real.Gamma (1 + p.alpha) + μ * t ^ p.alpha) := by
      rw [neg_mul]
      exact Real.mittagLefflerOne_neg_le_Gamma_add_one_div hp.alpha_pos hp.alpha_lt_one
        (mul_nonneg hμ_pos.le (Real.rpow_nonneg ht_pos.le _))
    have hml_pos : 0 < Real.mittagLefflerOne p.alpha (-μ * t ^ p.alpha) := by
      rw [Real.mittagLefflerOne_def, neg_mul]
      exact Real.mittagLeffler_neg_pos hp.alpha_pos hp.alpha_lt_one.le hp.alpha_lt_one.le
        (mul_nonneg hμ_pos.le (Real.rpow_nonneg ht_pos.le _))
    have hinit_lt : Y 0 * Real.mittagLefflerOne p.alpha (-μ * t ^ p.alpha) < η_sq / 2 := by
      have hle_init : T_init ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
      have hpow_gt : (A_init + 1) / (η_sq / 2) < t ^ p.alpha := by
        have hbase : ((A_init + 1) / (η_sq / 2)) ^ (1 / p.alpha) < t := by
          dsimp [T_init] at hle_init; linarith
        calc (A_init + 1) / (η_sq / 2)
            = (((A_init + 1) / (η_sq / 2)) ^ (1 / p.alpha)) ^ p.alpha := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.alpha_pos.ne',
                Real.rpow_one]
          _ < t ^ p.alpha := Real.rpow_lt_rpow (by positivity) hbase hp.alpha_pos
      have hrat_bound : Real.Gamma (1 + p.alpha) /
          (Real.Gamma (1 + p.alpha) + μ * t ^ p.alpha) ≤
          Real.Gamma (1 + p.alpha) / (μ * t ^ p.alpha) :=
        div_le_div_of_nonneg_left hGα1_pos.le (by positivity) (by linarith)
      calc Y 0 * Real.mittagLefflerOne p.alpha (-μ * t ^ p.alpha)
          ≤ Y 0 * (Real.Gamma (1 + p.alpha) / (μ * t ^ p.alpha)) :=
            mul_le_mul_of_nonneg_left (hml_rat.trans hrat_bound) (sq_nonneg _)
        _ = A_init / t ^ p.alpha := by dsimp [A_init]; ring
        _ ≤ (A_init + 1) / t ^ p.alpha :=
            div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg ht_pos.le _)
        _ < (A_init + 1) / ((A_init + 1) / (η_sq / 2)) :=
            div_lt_div_of_pos_left (by positivity) (by positivity) hpow_gt
        _ = η_sq / 2 := by field_simp [(half_pos hη_sq_pos).ne']
    have hhist_lt : A_hist * (t - T₁) ^ (p.alpha - 1) < η_sq / 2 := by
      have hle_hist : T_hist ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
      have h1a : 0 < 1 - p.alpha := sub_pos.mpr hp.alpha_lt_one
      have hpow_gt : (A_hist + 1) / (η_sq / 2) < (t - T₁) ^ (1 - p.alpha) := by
        have hbase : ((A_hist + 1) / (η_sq / 2)) ^ (1 / (1 - p.alpha)) < t - T₁ := by
          dsimp [T_hist] at hle_hist; linarith
        calc (A_hist + 1) / (η_sq / 2)
            = (((A_hist + 1) / (η_sq / 2)) ^ (1 / (1 - p.alpha))) ^ (1 - p.alpha) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1a.ne', Real.rpow_one]
          _ < (t - T₁) ^ (1 - p.alpha) := Real.rpow_lt_rpow (by positivity) hbase h1a
      have hneg_rpow : (t - T₁) ^ (p.alpha - 1) = ((t - T₁) ^ (1 - p.alpha))⁻¹ := by
        rw [show p.alpha - 1 = -(1 - p.alpha) by ring, Real.rpow_neg (sub_nonneg.mpr ht_gt_T₁.le)]
      rw [hneg_rpow, ← div_eq_mul_inv]
      calc A_hist / (t - T₁) ^ (1 - p.alpha)
          ≤ (A_hist + 1) / (t - T₁) ^ (1 - p.alpha) :=
            div_le_div_of_nonneg_right (by linarith)
              (Real.rpow_nonneg (sub_nonneg.mpr ht_gt_T₁.le) _)
        _ < (A_hist + 1) / ((A_hist + 1) / (η_sq / 2)) :=
            div_lt_div_of_pos_left (by positivity) (by positivity) hpow_gt
        _ = η_sq / 2 := by field_simp [(half_pos hη_sq_pos).ne']
    have hYt_lt : Y t < (L_lim + ε_gap) ^ 2 := by
      have hL_sq : L_lim ^ 2 = (B_sync ^ 2 / μ ^ 2) * Real.Gamma p.alpha := by
        dsimp [L_lim]
        rw [mul_pow, div_pow, Real.sq_sqrt hGα_pos.le]
        ring
      have hexp : (L_lim + ε_gap) ^ 2 = (B_sync ^ 2 / μ ^ 2) * Real.Gamma p.alpha + η_sq := by
        dsimp [η_sq]; linarith [hL_sq]
      linarith
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ L_lim + ε_gap)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hYt_lt
  refine le_of_forall_pos_le_add fun ε_gap hε_gap ↦ ?_
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ |(g t).1 i - (g t).1 j|) :=
    isCoboundedUnder_le_of_eventually_le atTop (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
  exact limsup_le_of_le hcob ((hev_lt ε_gap hε_gap).mono fun _ h ↦ h.le)

/-- **Theorem 4.1 (pairwise asymptotic gap condition)** (`\label{TM}`, `\eqref{Vsp}`,
lines 599–607): if $P > P_\alpha^*(\varepsilon)$, then for every initial state $g^0 \in X$ and
every $i, j$,
$$\limsup_{t \to \infty} |u_i(t; g^0) - u_j(t; g^0)| < \varepsilon.$$ -/
theorem limsup_gap_lt_of_gt_syncThreshold {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) {ε P : ℝ} (hε : 0 < ε) (hP_gt : p.syncThreshold ε < P)
    (g₀ : NetworkState m) (i j : Fin m) :
    limsup (fun t : ℝ ↦
      |(globalNetworkSolution hp (le_of_lt (lt_of_le_of_lt (hp.syncThreshold_nonneg hε) hP_gt))
          g₀ t).1 i -
       (globalNetworkSolution hp (le_of_lt (lt_of_le_of_lt (hp.syncThreshold_nonneg hε) hP_gt))
          g₀ t).1 j|) atTop < ε := by
  have hP : 0 ≤ P := le_of_lt (lt_of_le_of_lt (hp.syncThreshold_nonneg hε) hP_gt)
  refine (limsup_gap_le_of_nonneg hp hP g₀ i j).trans_lt ?_
  have hm := hp.m_pos
  have hd := hp.dissipGap_pos
  have hnum := hp.syncNumerator_nonneg
  have hmP_pos : 0 < (m : ℝ) * P := mul_pos hm (lt_of_le_of_lt (hp.syncThreshold_nonneg hε) hP_gt)
  have hdiv_le : Real.sqrt (Real.Gamma p.alpha) / p.gapDecayRate P ≤
      Real.sqrt (Real.Gamma p.alpha) / ((m : ℝ) * P) := by
    refine div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hmP_pos ?_
    rw [FmHHNNParams.gapDecayRate_def]
    linarith
  calc (Real.sqrt (Real.Gamma p.alpha) / p.gapDecayRate P) * p.syncNumerator
      ≤ (Real.sqrt (Real.Gamma p.alpha) / ((m : ℝ) * P)) * p.syncNumerator :=
        mul_le_mul_of_nonneg_right hdiv_le hnum
    _ < ε := by
        rw [FmHHNNParams.syncThreshold_def] at hP_gt
        have hmul : (Real.sqrt (Real.Gamma p.alpha) / ((m : ℝ) * ε)) * p.syncNumerator *
            ((m : ℝ) * ε) < P * ((m : ℝ) * ε) :=
          mul_lt_mul_of_pos_right hP_gt (by positivity)
        have hsimp : (Real.sqrt (Real.Gamma p.alpha) / ((m : ℝ) * ε)) * p.syncNumerator *
            ((m : ℝ) * ε) = Real.sqrt (Real.Gamma p.alpha) * p.syncNumerator := by
          field_simp [hm.ne', hε.ne']
        rw [hsimp] at hmul
        rw [div_mul_eq_mul_div, div_lt_iff₀ hmP_pos]
        linarith [show P * ((m : ℝ) * ε) = ε * ((m : ℝ) * P) by ring]

/-- **Theorem 4.1 (synchronous degree bound)** (`\label{TM}`, `\eqref{asd}`, lines 541–544):
whenever $P > P_\alpha^*(\varepsilon)$, the synchronous degree over any nonempty initial-state
domain $\Omega \subseteq X$ (including $\Omega = X$) satisfies
$\mathrm{deg}_s(\mathcal{NW}) < \varepsilon$. -/
theorem synchronousDegree_lt_of_gt_syncThreshold {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) {ε P : ℝ} (hε : 0 < ε) (hP_gt : p.syncThreshold ε < P)
    (Ω : Set (NetworkState m)) (hΩ : Ω.Nonempty) :
    synchronousDegree
      (fun Q g₀ t ↦
        if hQ : 0 ≤ Q then (globalNetworkSolution hp hQ g₀ t).1 else fun _ ↦ 0)
      Ω P < ENNReal.ofReal ε := by
  have _ := hΩ
  have hP : 0 ≤ P := le_of_lt (lt_of_le_of_lt (hp.syncThreshold_nonneg hε) hP_gt)
  have hunif : ∀ g₀ ∈ Ω, ∀ i j : Fin m,
      ENNReal.ofReal (limsup (fun t : ℝ ↦
        |(if hQ : 0 ≤ P then (globalNetworkSolution hp hQ g₀ t).1 else fun _ ↦ 0) i -
         (if hQ : 0 ≤ P then (globalNetworkSolution hp hQ g₀ t).1 else fun _ ↦ 0) j|) atTop) ≤
        ENNReal.ofReal ((Real.sqrt (Real.Gamma p.alpha) / p.gapDecayRate P) * p.syncNumerator) := by
    intro g₀ _ i j
    have hfun : (fun t : ℝ ↦
        |(if hQ : 0 ≤ P then (globalNetworkSolution hp hQ g₀ t).1 else fun _ ↦ 0) i -
         (if hQ : 0 ≤ P then (globalNetworkSolution hp hQ g₀ t).1 else fun _ ↦ 0) j|) =
        fun t : ℝ ↦
          |(globalNetworkSolution hp hP g₀ t).1 i - (globalNetworkSolution hp hP g₀ t).1 j| := by
      ext t
      simp only [hP, ↓reduceDIte]
    rw [hfun]
    exact ENNReal.ofReal_le_ofReal (limsup_gap_le_of_nonneg hp hP g₀ i j)
  have hsup_le :
      synchronousDegree
        (fun Q g₀ t ↦
          if hQ : 0 ≤ Q then (globalNetworkSolution hp hQ g₀ t).1 else fun _ ↦ 0)
        Ω P ≤
      ENNReal.ofReal ((Real.sqrt (Real.Gamma p.alpha) / p.gapDecayRate P) * p.syncNumerator) := by
    exact iSup₂_le fun g₀ hg₀ ↦ iSup_le fun i ↦ iSup_le fun j ↦ hunif g₀ hg₀ i j
  refine hsup_le.trans_lt ?_
  rw [ENNReal.ofReal_lt_ofReal_iff hε]
  have hm := hp.m_pos
  have hnum := hp.syncNumerator_nonneg
  have hmP_pos : 0 < (m : ℝ) * P := mul_pos hm (lt_of_le_of_lt (hp.syncThreshold_nonneg hε) hP_gt)
  have hdiv_le : Real.sqrt (Real.Gamma p.alpha) / p.gapDecayRate P ≤
      Real.sqrt (Real.Gamma p.alpha) / ((m : ℝ) * P) := by
    refine div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hmP_pos ?_
    rw [FmHHNNParams.gapDecayRate_def]
    linarith [hp.dissipGap_pos]
  calc (Real.sqrt (Real.Gamma p.alpha) / p.gapDecayRate P) * p.syncNumerator
      ≤ (Real.sqrt (Real.Gamma p.alpha) / ((m : ℝ) * P)) * p.syncNumerator :=
        mul_le_mul_of_nonneg_right hdiv_le hnum
    _ < ε := by
        rw [FmHHNNParams.syncThreshold_def] at hP_gt
        have hmul : (Real.sqrt (Real.Gamma p.alpha) / ((m : ℝ) * ε)) * p.syncNumerator *
            ((m : ℝ) * ε) < P * ((m : ℝ) * ε) :=
          mul_lt_mul_of_pos_right hP_gt (by positivity)
        have hsimp : (Real.sqrt (Real.Gamma p.alpha) / ((m : ℝ) * ε)) * p.syncNumerator *
            ((m : ℝ) * ε) = Real.sqrt (Real.Gamma p.alpha) * p.syncNumerator := by
          field_simp [hm.ne', hε.ne']
        rw [hsimp] at hmul
        rw [div_mul_eq_mul_div, div_lt_iff₀ hmP_pos]
        linarith [show P * ((m : ℝ) * ε) = ε * ((m : ℝ) * P) by ring]

/-- **Theorem 4.1 (robust synchronizability of fmHHNNs)** (`\label{TM}`, line 537):
under `StandingAssumptions`, the Caputo time-fractional memristive Hopfield–Hebbian neural
network is robustly synchronizable on every nonempty initial-state domain $\Omega \subseteq X$
(including $\Omega = X$). -/
theorem robustSynchronizable_fmHHNN {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) (Ω : Set (NetworkState m)) (hΩ : Ω.Nonempty) :
    IsRobustSynchronizable
      (fun Q g₀ t ↦
        if hQ : 0 ≤ Q then (globalNetworkSolution hp hQ g₀ t).1 else fun _ ↦ 0)
      Ω := by
  intro ε hε
  refine ⟨p.syncThreshold ε + 1, by linarith [hp.syncThreshold_nonneg hε], fun P hP ↦ ?_⟩
  exact synchronousDegree_lt_of_gt_syncThreshold hp hε (by linarith) Ω hΩ

/-- Concrete witness documenting the missing $\sqrt{\Gamma(\alpha)}$ factor in `\eqref{Ph}`
(line 539): for every $\alpha \in (0, 1)$ and any non-degenerate network, the un-repaired
threshold $P_\alpha^*(\varepsilon) / \sqrt{\Gamma(\alpha)}$ is strictly smaller than the
rigorous threshold $P_\alpha^*(\varepsilon)$ because $\Gamma(\alpha) > 1$. -/
theorem erratum_syncThreshold_missing_sqrt_gamma {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) {ε : ℝ} (hε : 0 < ε)
    (hnondeg : 0 < p.aDiffMax + p.memGain * p.etaDiffMax + p.actBound + p.jDiffMax) :
    p.syncThreshold ε / Real.sqrt (Real.Gamma p.alpha) < p.syncThreshold ε := by
  have hP_pos := hp.syncThreshold_pos hε hnondeg
  have hG_gt_one : 1 < Real.Gamma p.alpha :=
    Real.one_lt_Gamma_of_mem_Ioo ⟨hp.alpha_pos, hp.alpha_lt_one⟩
  have hrt_gt_one : 1 < Real.sqrt (Real.Gamma p.alpha) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hG_gt_one
  exact div_lt_self hP_pos hrt_gt_one

end MainSynchronization

end Papers.arxiv_2510_20949
