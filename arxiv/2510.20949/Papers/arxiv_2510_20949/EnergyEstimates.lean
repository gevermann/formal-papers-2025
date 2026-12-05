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

public import Papers.arxiv_2510_20949.Model

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay

/-!
# Local Lipschitz Continuity and Caputo Energy Estimates for fmHHNNs

Formalizes Section 3 of Yuncheng You, *Robust Synchronization of Time-Fractional Memristive
Hopfield Neural Networks* (`arXiv:2510.20949`), establishing:

1. Local Lipschitz continuity of the fmHHNN vector field $F(g)$ (`\eqref{opf}`).
2. Componentwise synaptic weight energy estimates (`\eqref{wd}`, `\eqref{wij}`, `\eqref{wb}`),
   scaled neuron potential energy estimates (`\eqref{ut}`), memristor energy estimates
   (`\eqref{rt}`), and combined Lyapunov fractional differential inequalities (`\eqref{cur}`,
   `\eqref{UR}`, `\eqref{urb}`, `\eqref{Gur}`).
3. **Theorem 3.1** (`\label{T1}`): global existence and uniqueness of solutions
   $g(t; g^0)$, $t \in [0, \infty)$, for every initial state $g^0 \in X$.
4. **Theorem 3.2** (`\label{T2}`, `\eqref{Br}`, `\eqref{M}`, `\eqref{Mb}`, `\eqref{sb}`):
   global dissipativity and explicit absorbing ball $B_\alpha^*$ in the $(u_1, \dots, u_m, \rho)$
   state space (as well as full-space absorption in $X$).

## Main declarations

- `Papers.«arxiv-2510.20949».locallyLipschitz_networkVectorField`: local Lipschitz continuity of
  `networkVectorField p P`.
- `Papers.«arxiv-2510.20949».weight_sq_bound_of_volterra`,
  `Papers.«arxiv-2510.20949».lyapunov_caputo_bound_of_volterra`,
  `Papers.«arxiv-2510.20949».neuron_memristor_gronwall_bound`: quantitative weight and
  neuron-memristor Gronwall bounds (`\eqref{wij}`, `\eqref{wb}`, `\eqref{Gur}`, `\eqref{Mb}`).
- `Papers.«arxiv-2510.20949».existsUnique_global_network_solution`,
  `Papers.«arxiv-2510.20949».globalNetworkSolution`: **Theorem 3.1** (`\label{T1}`), unique
  global solution on $[0, \infty)$ for every initial state $g^0$.
- `Papers.«arxiv-2510.20949».absorbingBall`,
  `Papers.«arxiv-2510.20949».fullStateAbsorbingSet`,
  `Papers.«arxiv-2510.20949».exists_absorbing_set_network`,
  `Papers.«arxiv-2510.20949».exists_full_absorbing_set_network`,
  `Papers.«arxiv-2510.20949».globallyDissipative_network`: **Theorem 3.2** (`\label{T2}`),
  explicit absorbing set $B_\alpha^*$ and global dissipativity.

## Source correspondence

* `arXiv:2510.20949`
  (`arXiv:2510.20949`, compiled lines 351–510):
  - `\eqref{opf}` (lines 364–371): `locallyLipschitz_networkVectorField`.
  - `\label{T1}` (`\eqref{wd}`–`\eqref{Gur}`, lines 385–477):
    `weight_sq_bound_of_volterra`, `lyapunov_caputo_bound_of_volterra`,
    `neuron_memristor_gronwall_bound`, `existsUnique_global_network_solution`,
    `globalNetworkSolution`.
  - `\label{T2}` (`\eqref{Br}`, `\eqref{M}`, `\eqref{Mb}`, `\eqref{sb}`, lines 481–510):
    `absorbingBall`, `fullStateAbsorbingSet`, `exists_absorbing_set_network`,
    `exists_full_absorbing_set_network`, `globallyDissipative_network`.

## Formalization notes

Theorem 3.2 (`\label{T2}`, lines 481–510) establishes uniform ultimate absorption into $B_\alpha^*$
across every bounded set $B \subset X = \mathbb{R}^{m(1+m)+1}$ of full initial states $(u^0, w^0,
\rho^0)$ (so that $W_0(w^0)$ is bounded on $B$); if $w^0$ is allowed to be unbounded while only
$(u^0, \rho^0)$ lies in a bounded subset of $\mathbb{R}^{m+1}$, the entry time into $B_\alpha^*$
cannot be chosen uniformly in $w^0$. Moreover, Cauchy–Schwarz on $\sum_{j=1}^m f_j(u_j)^2 \le
m\beta^2$ supplies a factor $\sqrt{m}$ on $\beta$ in `\eqref{C2}` and `\eqref{M}`. See
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory ODE Set
open scoped Topology

namespace Papers.arxiv_2510_20949

/-! ### Positivity and Monotonicity Properties of Derived Network Constants -/

section ParameterBounds

variable {m : ℕ} [NeZero m] {p : FmHHNNParams m}

lemma StandingAssumptions.m_pos (hp : StandingAssumptions p) : 0 < (m : ℝ) :=
  let _ := hp; Nat.cast_pos.mpr (NeZero.pos m)

lemma StandingAssumptions.aMin_pos (hp : StandingAssumptions p) : 0 < p.aMin := by
  rw [FmHHNNParams.aMin_def, Finset.lt_inf'_iff]
  exact fun i _ ↦ hp.decay_pos i

lemma StandingAssumptions.aMin_le (hp : StandingAssumptions p) (i : Fin m) :
    p.aMin ≤ p.decay i :=
  let _ := hp; Finset.inf'_le p.decay (Finset.mem_univ i)

lemma StandingAssumptions.cMin_pos (hp : StandingAssumptions p) : 0 < p.cMin := by
  rw [FmHHNNParams.cMin_def]
  exact (Finset.lt_inf'_iff _).mpr fun ij _ ↦ hp.weightDecay_pos ij.1 ij.2

lemma StandingAssumptions.cMin_le (hp : StandingAssumptions p) (i j : Fin m) :
    p.cMin ≤ p.weightDecay i j :=
  let _ := hp
  have hmem : (i, j) ∈ (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩
  Finset.inf'_le (f := fun ij : Fin m × Fin m ↦ p.weightDecay ij.1 ij.2) hmem

lemma StandingAssumptions.etaMax_pos (hp : StandingAssumptions p) : 0 < p.etaMax := by
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  exact (hp.windowCap_pos i₀).trans_le
    (Finset.le_sup' p.windowCap (Finset.mem_univ i₀))

lemma StandingAssumptions.le_etaMax (hp : StandingAssumptions p) (i : Fin m) :
    p.windowCap i ≤ p.etaMax :=
  let _ := hp; Finset.le_sup' p.windowCap (Finset.mem_univ i)

lemma StandingAssumptions.jMax_nonneg (hp : StandingAssumptions p) : 0 ≤ p.jMax := by
  let _ := hp
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun i ↦ |p.bias i|) (Finset.mem_univ i₀))

lemma StandingAssumptions.abs_bias_le (hp : StandingAssumptions p) (i : Fin m) :
    |p.bias i| ≤ p.jMax :=
  let _ := hp; Finset.le_sup' (fun i ↦ |p.bias i|) (Finset.mem_univ i)

lemma StandingAssumptions.gammaMax_nonneg (hp : StandingAssumptions p) : 0 ≤ p.gammaMax := by
  let _ := hp
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun i ↦ |p.memCoupling i|) (Finset.mem_univ i₀))

lemma StandingAssumptions.abs_memCoupling_le (hp : StandingAssumptions p) (i : Fin m) :
    |p.memCoupling i| ≤ p.gammaMax :=
  let _ := hp; Finset.le_sup' (fun i ↦ |p.memCoupling i|) (Finset.mem_univ i)

lemma StandingAssumptions.lamMax_nonneg (hp : StandingAssumptions p) : 0 ≤ p.lamMax := by
  let _ := hp
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  have hmem : (i₀, i₀) ∈ (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i₀, Finset.mem_univ i₀⟩
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.hebbian ij.1 ij.2|) hmem)

lemma StandingAssumptions.abs_hebbian_le (hp : StandingAssumptions p) (i j : Fin m) :
    |p.hebbian i j| ≤ p.lamMax :=
  let _ := hp
  have hmem : (i, j) ∈ (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩
  Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.hebbian ij.1 ij.2|) hmem

lemma StandingAssumptions.dissipGap_pos (hp : StandingAssumptions p) :
    0 < p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2 :=
  sub_pos.mpr hp.dissipativity_cond

lemma StandingAssumptions.gammaQuadCoeff_pos (hp : StandingAssumptions p) :
    0 < (m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay := by
  have hm := hp.m_pos
  have hb := hp.memDecay_pos
  have hg := hp.gammaMax_nonneg
  positivity

lemma StandingAssumptions.lyapunovWeight_pos (hp : StandingAssumptions p) :
    0 < p.lyapunovWeight :=
  div_pos hp.gammaQuadCoeff_pos hp.dissipGap_pos

lemma StandingAssumptions.lyapunovDecay_pos (hp : StandingAssumptions p) :
    0 < p.lyapunovDecay := by
  rw [FmHHNNParams.lyapunovDecay_def]
  exact mul_pos hp.memDecay_pos (lt_min (one_div_pos.mpr hp.lyapunovWeight_pos) zero_lt_one)

lemma StandingAssumptions.lyapunovDecay_le_memDecay (hp : StandingAssumptions p) :
    p.lyapunovDecay ≤ p.memDecay := by
  rw [FmHHNNParams.lyapunovDecay_def]
  exact mul_le_of_le_one_right hp.memDecay_pos.le (min_le_right _ _)

lemma StandingAssumptions.lyapunovDecay_le_div_lyapunovWeight (hp : StandingAssumptions p) :
    p.lyapunovDecay ≤ p.memDecay / p.lyapunovWeight := by
  rw [FmHHNNParams.lyapunovDecay_def]
  calc p.memDecay * min (1 / p.lyapunovWeight) 1
      ≤ p.memDecay * (1 / p.lyapunovWeight) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hp.memDecay_pos.le
    _ = p.memDecay / p.lyapunovWeight := by ring

lemma StandingAssumptions.lyapunovRhs_nonneg (hp : StandingAssumptions p) {W₀ : ℝ}
    (hW₀ : 0 ≤ W₀) : 0 ≤ p.lyapunovRhs W₀ := by
  let _ := hW₀
  rw [FmHHNNParams.lyapunovRhs_def]
  have hm := hp.m_pos
  have hgc := hp.gammaQuadCoeff_pos
  have hdg := hp.dissipGap_pos
  have hj := hp.jMax_nonneg
  have hb := hp.actBound_nonneg
  have hc := hp.cMin_pos
  have hG := Real.Gamma_pos_of_pos hp.alpha_pos
  have hl := hp.lamMax_nonneg
  positivity

lemma StandingAssumptions.lyapunovRhs_mono (hp : StandingAssumptions p) {W₁ W₂ : ℝ}
    (hW₁ : 0 ≤ W₁) (h12 : W₁ ≤ W₂) :
    p.lyapunovRhs W₁ ≤ p.lyapunovRhs W₂ := by
  rw [FmHHNNParams.lyapunovRhs_def, FmHHNNParams.lyapunovRhs_def]
  have hm := hp.m_pos
  have hgc := hp.gammaQuadCoeff_pos
  have hdg := hp.dissipGap_pos
  have hj := hp.jMax_nonneg
  have hb := hp.actBound_nonneg
  have hc := hp.cMin_pos
  have hG := Real.Gamma_pos_of_pos hp.alpha_pos
  have hl := hp.lamMax_nonneg
  have hbase1 : 0 ≤ p.jMax + Real.sqrt (m : ℝ) * p.actBound * (W₁ + (1 / p.cMin) *
      Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2) := by positivity
  have hbase_le : p.jMax + Real.sqrt (m : ℝ) * p.actBound * (W₁ + (1 / p.cMin) *
      Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2) ≤
      p.jMax + Real.sqrt (m : ℝ) * p.actBound * (W₂ + (1 / p.cMin) *
        Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2) := by
    gcongr
  have hsq_le : (p.jMax + Real.sqrt (m : ℝ) * p.actBound * (W₁ + (1 / p.cMin) *
      Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2)) ^ 2 ≤
      (p.jMax + Real.sqrt (m : ℝ) * p.actBound * (W₂ + (1 / p.cMin) *
        Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2)) ^ 2 := by
    nlinarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hm.le hgc.le))
    (Real.rpow_nonneg hdg.le _)

lemma StandingAssumptions.absorbingRadiusSq_ge_one (hp : StandingAssumptions p) :
    1 ≤ p.absorbingRadiusSq := by
  rw [FmHHNNParams.absorbingRadiusSq_def]
  have hm := hp.m_pos
  have hG := Real.Gamma_pos_of_pos hp.alpha_pos
  have hgc := hp.gammaQuadCoeff_pos
  have hdg := hp.dissipGap_pos
  have hld := hp.lyapunovDecay_pos
  have hj := hp.jMax_nonneg
  have hb := hp.actBound_nonneg
  have hc := hp.cMin_pos
  have hl := hp.lamMax_nonneg
  have hnum : 0 ≤ (m : ℝ) * Real.Gamma p.alpha *
      ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay) *
      (p.jMax + Real.sqrt (m : ℝ) * p.actBound * (1 + (1 / p.cMin) *
        Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2)) ^ 2 := by
    positivity
  have hden : 0 < p.lyapunovDecay *
      min ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay)
        (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) *
      (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) := by
    have hmin : 0 < min ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay)
        (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) := lt_min hgc hdg
    positivity
  exact le_add_of_nonneg_right (div_nonneg hnum hden.le)

lemma StandingAssumptions.absorbingRadiusSq_eq_one_add (hp : StandingAssumptions p) :
    p.absorbingRadiusSq =
      1 + (p.lyapunovRhs 1 / p.lyapunovDecay) * Real.Gamma p.alpha /
        min p.lyapunovWeight 1 := by
  rw [FmHHNNParams.absorbingRadiusSq_def, FmHHNNParams.lyapunovRhs_def,
    FmHHNNParams.lyapunovWeight_def]
  have hdg := hp.dissipGap_pos
  have hgc := hp.gammaQuadCoeff_pos
  have hld := hp.lyapunovDecay_pos
  have hmin_pos : 0 < min ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay)
      (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) := lt_min hgc hdg
  have hrpow : (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) ^ (-(2 : ℝ)) =
      ((p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) ^ 2)⁻¹ := by
    rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hdg.le, Real.rpow_natCast]
  have hmin_eq : min (((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay) /
      (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2)) 1 =
      min ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay)
        (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) /
      (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) := by
    calc min (((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay) /
          (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2)) 1
        = min (((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay) /
            (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2))
            ((p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) /
              (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2)) := by
          rw [div_self hdg.ne']
      _ = min ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay)
            (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) /
          (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) :=
          min_div_div_right hdg.le _ _
  rw [hrpow, hmin_eq]
  field_simp [hdg.ne', hld.ne', hmin_pos.ne']

lemma StandingAssumptions.decayProfile_pos (hp : StandingAssumptions p) {t : ℝ} (ht : 0 ≤ t) :
    0 < p.decayProfile t := by
  rw [FmHHNNParams.decayProfile_def]
  have hG := Real.Gamma_pos_of_pos (by linarith [hp.alpha_pos] : 0 < 1 + p.alpha)
  have hc := hp.cMin_pos
  have hrp := Real.rpow_nonneg ht p.alpha
  positivity

lemma StandingAssumptions.decayProfile_le_one (hp : StandingAssumptions p) {t : ℝ} (ht : 0 ≤ t) :
    p.decayProfile t ≤ 1 := by
  rw [FmHHNNParams.decayProfile_def]
  have hG := Real.Gamma_pos_of_pos (by linarith [hp.alpha_pos] : 0 < 1 + p.alpha)
  have hc := hp.cMin_pos
  have hrp := Real.rpow_nonneg ht p.alpha
  rw [div_le_one (by positivity)]
  linarith [mul_nonneg hc.le hrp]

lemma StandingAssumptions.decayProfile_antitone (hp : StandingAssumptions p) :
    AntitoneOn p.decayProfile (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ h12
  rw [FmHHNNParams.decayProfile_def, FmHHNNParams.decayProfile_def]
  have hG := Real.Gamma_pos_of_pos (by linarith [hp.alpha_pos] : 0 < 1 + p.alpha)
  have hc := hp.cMin_pos
  have hrp1 : 0 ≤ t₁ ^ p.alpha := Real.rpow_nonneg ht₁ p.alpha
  have hrp_le : t₁ ^ p.alpha ≤ t₂ ^ p.alpha := Real.rpow_le_rpow ht₁ h12 hp.alpha_pos.le
  exact div_le_div_of_nonneg_left hG.le (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_left hrp_le hc.le) _)

lemma StandingAssumptions.tendsto_decayProfile_atTop (hp : StandingAssumptions p) :
    Tendsto p.decayProfile atTop (𝓝 0) := by
  have hdef : p.decayProfile = fun t : ℝ ↦
      Real.Gamma (1 + p.alpha) / (Real.Gamma (1 + p.alpha) + p.cMin * t ^ p.alpha) :=
    funext fun t ↦ p.decayProfile_def t
  rw [hdef]
  have hc := hp.cMin_pos
  have hrp : Tendsto (fun t : ℝ ↦ t ^ p.alpha) atTop atTop :=
    tendsto_rpow_atTop hp.alpha_pos
  have hden : Tendsto (fun t : ℝ ↦ Real.Gamma (1 + p.alpha) + p.cMin * t ^ p.alpha) atTop atTop :=
    tendsto_atTop_add_const_left atTop _ (hrp.const_mul_atTop hc)
  exact tendsto_const_nhds.div_atTop hden

end ParameterBounds

section InitialWeight

variable {m : ℕ} [NeZero m]

lemma initialWeightNorm_nonneg (w₀ : Fin m → Fin m → ℝ) : 0 ≤ initialWeightNorm w₀ :=
  Real.sqrt_nonneg _

lemma sum_row_sq_le_initialWeightNorm_sq (w₀ : Fin m → Fin m → ℝ) (i : Fin m) :
    ∑ j : Fin m, w₀ i j ^ 2 ≤ initialWeightNorm w₀ ^ 2 := by
  rw [initialWeightNorm_def]
  have hnonneg :
      0 ≤ (Finset.univ : Finset (Fin m)).sup' Finset.univ_nonempty
        fun k ↦ ∑ j : Fin m, w₀ k j ^ 2 :=
    (Finset.sum_nonneg fun j _ ↦ sq_nonneg _).trans
      (Finset.le_sup' (f := fun k ↦ ∑ j : Fin m, w₀ k j ^ 2) (Finset.mem_univ i))
  rw [Real.sq_sqrt hnonneg]
  exact Finset.le_sup' (f := fun k ↦ ∑ j : Fin m, w₀ k j ^ 2) (Finset.mem_univ i)

end InitialWeight

/-! ### Local Lipschitz Continuity of the Network Vector Field -/

section LocalLipschitz

private lemma locallyLipschitz_const_real {X : Type*} [PseudoMetricSpace X] (c : ℝ) :
    LocallyLipschitz (fun _ : X ↦ c) :=
  fun _ ↦ ⟨0, univ, Filter.univ_mem, by simp [lipschitzOnWith_iff_dist_le_mul]⟩

private lemma locallyLipschitz_add_real {X : Type*} [PseudoMetricSpace X]
    {f g : X → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x + g x) := by
  intro x₀
  obtain ⟨Kf, Rf, hRf, hLf⟩ := hf x₀
  obtain ⟨Kg, Rg, hRg, hLg⟩ := hg x₀
  exact ⟨Kf + Kg, Rf ∩ Rg, Filter.inter_mem hRf hRg,
    (hLf.mono inter_subset_left).add (hLg.mono inter_subset_right)⟩

private lemma locallyLipschitz_sub_real {X : Type*} [PseudoMetricSpace X]
    {f g : X → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x - g x) := by
  intro x₀
  obtain ⟨Kf, Rf, hRf, hLf⟩ := hf x₀
  obtain ⟨Kg, Rg, hRg, hLg⟩ := hg x₀
  exact ⟨Kf + Kg, Rf ∩ Rg, Filter.inter_mem hRf hRg,
    (hLf.mono inter_subset_left).sub (hLg.mono inter_subset_right)⟩

private lemma locallyLipschitz_const_mul_real {X : Type*} [PseudoMetricSpace X]
    (c : ℝ) {f : X → ℝ} (hf : LocallyLipschitz f) :
    LocallyLipschitz (fun x ↦ c * f x) := by
  intro x₀
  obtain ⟨Kf, Rf, hRf, hLf⟩ := hf x₀
  refine ⟨Real.toNNReal |c| * Kf, Rf, hRf, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul] at hLf ⊢
  intro x hx y hy
  simp only [Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg c)]
  calc |c * f x - c * f y| = |c| * |f x - f y| := by rw [← mul_sub, abs_mul]
    _ ≤ |c| * ((Kf : ℝ) * dist x y) := mul_le_mul_of_nonneg_left (hLf x hx y hy) (abs_nonneg c)
    _ = |c| * (Kf : ℝ) * dist x y := by ring

private lemma locallyLipschitz_mul_real {X : Type*} [PseudoMetricSpace X]
    {f g : X → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x * g x) := by
  intro x₀
  obtain ⟨Kf, Rf, hRf, hLf⟩ := hf x₀
  obtain ⟨Kg, Rg, hRg, hLg⟩ := hg x₀
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp (Filter.inter_mem hRf hRg)
  have hx₀_mem : x₀ ∈ Metric.ball x₀ R := Metric.mem_ball_self hR_pos
  have hLf' : LipschitzOnWith Kf f (Metric.ball x₀ R) :=
    hLf.mono (hR_sub.trans inter_subset_left)
  have hLg' : LipschitzOnWith Kg g (Metric.ball x₀ R) :=
    hLg.mono (hR_sub.trans inter_subset_right)
  let Mf : ℝ := |f x₀| + (Kf : ℝ) * R
  let Mg : ℝ := |g x₀| + (Kg : ℝ) * R
  have hMf_nn : 0 ≤ Mf := by positivity
  have hMg_nn : 0 ≤ Mg := by positivity
  refine ⟨Real.toNNReal (Mf * (Kg : ℝ) + Mg * (Kf : ℝ)), Metric.ball x₀ R,
    Metric.ball_mem_nhds x₀ hR_pos, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hfx_bd : |f x| ≤ Mf := by
    have hd := (lipschitzOnWith_iff_dist_le_mul.mp hLf') x hx x₀ hx₀_mem
    rw [Real.dist_eq] at hd
    have hdist : dist x x₀ ≤ R := (Metric.mem_ball.mp hx).le
    have h1 : |f x| - |f x₀| ≤ |f x - f x₀| := abs_sub_abs_le_abs_sub _ _
    nlinarith [Kf.coe_nonneg]
  have hgy_bd : |g y| ≤ Mg := by
    have hd := (lipschitzOnWith_iff_dist_le_mul.mp hLg') y hy x₀ hx₀_mem
    rw [Real.dist_eq] at hd
    have hdist : dist y x₀ ≤ R := (Metric.mem_ball.mp hy).le
    have h1 : |g y| - |g x₀| ≤ |g y - g x₀| := abs_sub_abs_le_abs_sub _ _
    nlinarith [Kg.coe_nonneg]
  have hfx_lip : |f x - f y| ≤ (Kf : ℝ) * dist x y := by
    simpa only [Real.dist_eq] using (lipschitzOnWith_iff_dist_le_mul.mp hLf') x hx y hy
  have hgy_lip : |g x - g y| ≤ (Kg : ℝ) * dist x y := by
    simpa only [Real.dist_eq] using (lipschitzOnWith_iff_dist_le_mul.mp hLg') x hx y hy
  simp only [Real.dist_eq, Real.coe_toNNReal _ (add_nonneg (mul_nonneg hMf_nn Kg.coe_nonneg)
    (mul_nonneg hMg_nn Kf.coe_nonneg))]
  calc |f x * g x - f y * g y|
      = |f x * (g x - g y) + (f x - f y) * g y| := by ring_nf
    _ ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
    _ ≤ Mf * ((Kg : ℝ) * dist x y) + ((Kf : ℝ) * dist x y) * Mg :=
        add_le_add (mul_le_mul hfx_bd hgy_lip (abs_nonneg _) hMf_nn)
          (mul_le_mul hfx_lip hgy_bd (abs_nonneg _) (mul_nonneg Kf.coe_nonneg dist_nonneg))
    _ = (Mf * (Kg : ℝ) + Mg * (Kf : ℝ)) * dist x y := by ring

private lemma locallyLipschitz_sum_fin {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    {f : Fin n → X → ℝ} (hf : ∀ i, LocallyLipschitz (f i)) :
    LocallyLipschitz (fun x ↦ ∑ i : Fin n, f i x) := by
  induction n with
  | zero => simp [locallyLipschitz_const_real]
  | succ n ih =>
    simp only [Fin.sum_univ_succ]
    exact locallyLipschitz_add_real (hf 0) (ih fun i ↦ hf i.succ)

private lemma locallyLipschitz_pi {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ι : Type*} [Fintype ι] {f : X → ι → Y} (hf : ∀ i, LocallyLipschitz (fun x ↦ f x i)) :
    LocallyLipschitz f := by
  intro x₀
  choose K R hR hL using fun i ↦ hf i x₀
  rcases isEmpty_or_nonempty ι with hemp | hne
  · refine ⟨0, univ, Filter.univ_mem, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    have hxy : f x = f y := funext fun i ↦ hemp.elim i
    simp [hxy]
  · have : Nonempty ι := hne
    let K₀ : NNReal := Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ K i)
    refine ⟨K₀, Set.iInter R, Filter.iInter_mem.mpr hR, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [dist_pi_le_iff (mul_nonneg K₀.coe_nonneg dist_nonneg)]
    intro i
    have hx_i : x ∈ R i := mem_iInter.mp hx i
    have hy_i : y ∈ R i := mem_iInter.mp hy i
    have hLi := (lipschitzOnWith_iff_dist_le_mul.mp (hL i)) x hx_i y hy_i
    have hKi : (K i : ℝ) ≤ K₀ :=
      NNReal.coe_le_coe.mpr (Finset.le_sup' K (Finset.mem_univ i))
    exact hLi.trans (mul_le_mul_of_nonneg_right hKi dist_nonneg)

private lemma locallyLipschitz_prod {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {f : X → Y} {g : X → Z}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ (f x, g x)) := by
  intro x₀
  obtain ⟨Kf, Rf, hRf, hLf⟩ := hf x₀
  obtain ⟨Kg, Rg, hRg, hLg⟩ := hg x₀
  refine ⟨max Kf Kg, Rf ∩ Rg, Filter.inter_mem hRf hRg, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Prod.dist_eq, max_le_iff]
  have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hLf) x hx.1 y hy.1
  have h2 := (lipschitzOnWith_iff_dist_le_mul.mp hLg) x hx.2 y hy.2
  exact ⟨h1.trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg),
    h2.trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right _ _)) dist_nonneg)⟩

/-- **Local Lipschitz continuity of the fmHHNN vector field** (`\eqref{opf}`, line 371):
under `StandingAssumptions`, `networkVectorField p P` is locally Lipschitz on `NetworkState m`. -/
theorem locallyLipschitz_networkVectorField {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) (P : ℝ) :
    LocallyLipschitzOn univ (networkVectorField p P) := by
  rw [locallyLipschitzOn_univ]
  have hu : ∀ i : Fin m, LocallyLipschitz (fun g : NetworkState m ↦ g.1 i) :=
    fun i ↦ (uProj i).lipschitzWith.locallyLipschitz
  have hw : ∀ i j : Fin m, LocallyLipschitz (fun g : NetworkState m ↦ g.2.1 i j) :=
    fun i j ↦ (wProj i j).lipschitzWith.locallyLipschitz
  have hrho : LocallyLipschitz (fun g : NetworkState m ↦ g.2.2) :=
    (rhoProj m).lipschitzWith.locallyLipschitz
  have hact : ∀ j : Fin m,
      LocallyLipschitz (fun g : NetworkState m ↦ p.activation j (g.1 j)) :=
    fun j ↦ (hp.activation_locallyLipschitz j).comp (hu j)
  have hfield_u :
      LocallyLipschitz (fun g : NetworkState m ↦ (networkVectorField p P g).1) := by
    refine locallyLipschitz_pi (X := NetworkState m) (ι := Fin m) fun i ↦ ?_
    simp_rw [networkVectorField_def, memristorWindow_def]
    have ht1 := locallyLipschitz_const_mul_real (-p.decay i) (hu i)
    have ht2 := locallyLipschitz_sum_fin fun j ↦ locallyLipschitz_mul_real (hw i j) (hact j)
    have hwin := locallyLipschitz_mul_real hrho
      (locallyLipschitz_sub_real
        (locallyLipschitz_const_real (X := NetworkState m) (p.windowCap i)) hrho)
    have ht3 := locallyLipschitz_mul_real
      (locallyLipschitz_const_mul_real p.memGain hwin) (hu i)
    have ht4 := locallyLipschitz_const_real (X := NetworkState m) (p.bias i)
    have ht5 := locallyLipschitz_const_mul_real P
      (locallyLipschitz_sum_fin fun j ↦ locallyLipschitz_sub_real (hu i) (hu j))
    exact locallyLipschitz_sub_real
      (locallyLipschitz_add_real (locallyLipschitz_add_real (locallyLipschitz_add_real ht1 ht2) ht3)
        ht4) ht5
  have hfield_w :
      LocallyLipschitz (fun g : NetworkState m ↦ (networkVectorField p P g).2.1) := by
    refine locallyLipschitz_pi (X := NetworkState m) (ι := Fin m) fun i ↦ ?_
    refine locallyLipschitz_pi (X := NetworkState m) (ι := Fin m) fun j ↦ ?_
    simp_rw [networkVectorField_def]
    have ht1 := locallyLipschitz_const_mul_real (-p.weightDecay i j) (hw i j)
    have ht2 := locallyLipschitz_mul_real
      (locallyLipschitz_const_mul_real (p.hebbian i j) (hact i)) (hact j)
    exact locallyLipschitz_add_real ht1 ht2
  have hfield_rho : LocallyLipschitz (fun g : NetworkState m ↦ (networkVectorField p P g).2.2) := by
    simp_rw [networkVectorField_def]
    have ht1 := locallyLipschitz_sum_fin fun i ↦
      locallyLipschitz_const_mul_real (p.memCoupling i) (hu i)
    have ht2 := locallyLipschitz_const_mul_real p.memDecay hrho
    exact locallyLipschitz_sub_real ht1 ht2
  exact locallyLipschitz_prod hfield_u (locallyLipschitz_prod hfield_w hfield_rho)

end LocalLipschitz

/-! ### Componentwise Caputo Energy Inequalities (`\eqref{wd}`–`\eqref{Gur}`) -/

section EnergyEstimates

lemma caputoDeriv_const_mul_of_differentiableAt {α T t c : ℝ} {f : ℝ → ℝ}
    (hf_diff : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ f s)
    (ht : t ∈ Ioo 0 T) :
    caputoDeriv α 0 (fun s ↦ c * f s) t = c * caputoDeriv α 0 f t := by
  rw [caputoDeriv_def, caputoDeriv_def, ← smul_eq_mul, ← riemannLiouvilleIntegral_const_smul]
  refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
  have hs' : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  change deriv (c • f) s = c • deriv f s
  rw [deriv_const_smul _ (hf_diff s hs')]

lemma caputoDeriv_add_of_differentiableAt {α T t : ℝ} {f g : ℝ → ℝ}
    (hf_diff : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ f s)
    (hg_diff : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ g s)
    (hf_int : RiemannLiouvilleIntegrable (1 - α) 0 (deriv f) t)
    (hg_int : RiemannLiouvilleIntegrable (1 - α) 0 (deriv g) t)
    (ht : t ∈ Ioo 0 T) :
    caputoDeriv α 0 (fun s ↦ f s + g s) t = caputoDeriv α 0 f t + caputoDeriv α 0 g t := by
  rw [caputoDeriv_def, caputoDeriv_def, caputoDeriv_def,
    ← riemannLiouvilleIntegral_add hf_int hg_int]
  refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
  have hs' : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  change deriv (f + g) s = deriv f s + deriv g s
  rw [deriv_add (hf_diff s hs') (hg_diff s hs')]

lemma riemannLiouvilleIntegrable_sum_fin {α a t : ℝ} {n : ℕ} {g : Fin n → ℝ → ℝ}
    (hg : ∀ i, RiemannLiouvilleIntegrable α a (g i) t) :
    RiemannLiouvilleIntegrable α a (fun r ↦ ∑ i : Fin n, g i r) t := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [Fin.sum_univ_succ]
    exact (hg 0).add (ih fun i ↦ hg i.succ)

lemma caputoDeriv_sum_fin_of_differentiableAt {α T t : ℝ} {n : ℕ}
    {f : Fin n → ℝ → ℝ}
    (hf_diff : ∀ i (s : ℝ), s ∈ Ioo 0 T → DifferentiableAt ℝ (f i) s)
    (hf_int : ∀ i, RiemannLiouvilleIntegrable (1 - α) 0 (deriv (f i)) t)
    (ht : t ∈ Ioo 0 T) :
    caputoDeriv α 0 (fun s ↦ ∑ i : Fin n, f i s) t =
      ∑ i : Fin n, caputoDeriv α 0 (f i) t := by
  induction n with
  | zero => simp [caputoDeriv_const]
  | succ n ih =>
    simp only [Fin.sum_univ_succ]
    have hsum_diff : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ (fun r ↦ ∑ i : Fin n, f i.succ r) s :=
      fun s hs ↦ DifferentiableAt.fun_sum fun i _ ↦ hf_diff i.succ s hs
    have hsum_int : RiemannLiouvilleIntegrable (1 - α) 0
        (deriv (fun r ↦ ∑ i : Fin n, f i.succ r)) t := by
      have heq : EqOn (deriv (fun r ↦ ∑ i : Fin n, f i.succ r))
          (fun r ↦ ∑ i : Fin n, deriv (f i.succ) r) (Ioo 0 t) := by
        intro s hs
        have hs' : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        rw [deriv_fun_sum fun i _ ↦ hf_diff i.succ s hs']
      have hint_sum := riemannLiouvilleIntegrable_sum_fin fun i ↦ hf_int i.succ
      rw [riemannLiouvilleIntegrable_iff] at hint_sum ⊢
      exact hint_sum.congr_fun (fun s hs ↦ by simp [heq hs]) measurableSet_Ioo
    rw [caputoDeriv_add_of_differentiableAt (hf_diff 0) hsum_diff (hf_int 0) hsum_int ht,
      ih (fun i s hs ↦ hf_diff i.succ s hs) (fun i ↦ hf_int i.succ)]

lemma ac_const_mul {a T c : ℝ} {φ : ℝ → ℝ}
    (hφ : AbsolutelyContinuousOnInterval φ a T) :
    AbsolutelyContinuousOnInterval (fun s ↦ c * φ s) a T :=
  (ContinuousLinearMap.mul ℝ ℝ c).lipschitzWith.comp_absolutelyContinuousOnInterval hφ

lemma ac_sum_fin {a T : ℝ} {n : ℕ} {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, AbsolutelyContinuousOnInterval (φ i) a T) :
    AbsolutelyContinuousOnInterval (fun s ↦ ∑ i : Fin n, φ i s) a T := by
  induction n with
  | zero =>
    simpa using (contDiffOn_const (c := (0 : ℝ))).absolutelyContinuousOnInterval (a := a) (b := T)
  | succ k ih =>
    simp only [Fin.sum_univ_succ]
    exact (hφ 0).add (ih fun i ↦ hφ i.succ)

/-- Coupling quadratic form identity (line 421):
$$\sum_{i, j} (u_i - u_j) u_i = \frac{1}{2} \sum_{i, j} (u_i - u_j)^2 \ge 0.$$ -/
lemma coupling_sum_eq_half_sq {m : ℕ} (u : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, (u i - u j) * u i =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, (u i - u j) ^ 2 := by
  have hswap : ∑ i : Fin m, ∑ j : Fin m, (u i - u j) * u i =
      ∑ i : Fin m, ∑ j : Fin m, (u j - u i) * u j := by
    rw [Finset.sum_comm]
  have hdouble : (2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, (u i - u j) * u i =
      ∑ i : Fin m, ∑ j : Fin m, (u i - u j) ^ 2 := by
    calc (2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, (u i - u j) * u i
        = (∑ i : Fin m, ∑ j : Fin m, (u i - u j) * u i) +
            (∑ i : Fin m, ∑ j : Fin m, (u j - u i) * u j) := by linarith [hswap]
      _ = ∑ i : Fin m, ∑ j : Fin m, ((u i - u j) * u i + (u j - u i) * u j) := by
          simp only [← Finset.sum_add_distrib]
      _ = ∑ i : Fin m, ∑ j : Fin m, (u i - u j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  linarith

/-- Memristor window upper bound (line 429): for $k \ge 0$ and $0 \le \eta_i \le \eta$,
$$k \rho (\eta_i - \rho) u_i^2 \le \frac{1}{2} k \eta^2 u_i^2.$$ -/
lemma memristor_term_le {k ηᵢ η ρ uᵢ : ℝ} (hk : 0 ≤ k) (hη₀ : 0 ≤ ηᵢ) (hη : ηᵢ ≤ η) :
    k * memristorWindow ηᵢ ρ * uᵢ ^ 2 ≤ (1 / 2 : ℝ) * k * η ^ 2 * uᵢ ^ 2 := by
  rw [memristorWindow_def]
  have h1 : ρ * (ηᵢ - ρ) ≤ (1 / 2 : ℝ) * η ^ 2 := by
    have hη_sq : ηᵢ ^ 2 ≤ η ^ 2 := by nlinarith
    have h2 : ρ * (ηᵢ - ρ) ≤ (1 / 2 : ℝ) * ηᵢ ^ 2 := by nlinarith [sq_nonneg (ρ - ηᵢ / 2)]
    linarith
  have h2 : k * (ρ * (ηᵢ - ρ)) ≤ (1 / 2 : ℝ) * k * η ^ 2 := by
    calc k * (ρ * (ηᵢ - ρ)) ≤ k * ((1 / 2 : ℝ) * η ^ 2) := mul_le_mul_of_nonneg_left h1 hk
      _ = (1 / 2 : ℝ) * k * η ^ 2 := by ring
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg uᵢ)

/-- **Synaptic weight energy estimate** (`\eqref{wd}`, `\eqref{wij}`, `\eqref{wb}`, lines 393–406):
for any Volterra network solution $g$ on $[0, S]$ ($S > 0$),
$$w_{ij}^2(t) \le w_{ij}^2(0)\,G_\alpha(t) + \frac{\lambda^2 \beta^4}{c^2}\,\Gamma(\alpha)$$
and
$$\sum_{j=1}^m w_{ij}^2(t) \le W_0^2\,G_\alpha(t) +
  \frac{m \lambda^2 \beta^4}{c^2}\,\Gamma(\alpha)$$
for all $t \in [0, S]$. -/
theorem weight_sq_bound_of_volterra {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) {P S : ℝ} (hS : 0 < S)
    {g₀ : NetworkState m} {g : ℝ → NetworkState m}
    (hv : IsVolterraCaputoSolutionOn p.alpha 0 (Icc 0 S) univ (networkVectorField p P) g₀ g) :
    (∀ (i j : Fin m) (t : ℝ), t ∈ Icc 0 S →
      (g t).2.1 i j ^ 2 ≤ g₀.2.1 i j ^ 2 * p.decayProfile t +
        (p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) * Real.Gamma p.alpha) ∧
    (∀ (i : Fin m) (t : ℝ), t ∈ Icc 0 S →
      ∑ j : Fin m, (g t).2.1 i j ^ 2 ≤
        initialWeightNorm g₀.2.1 ^ 2 * p.decayProfile t +
          ((m : ℝ) * p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) * Real.Gamma p.alpha) := by
  have hLip := locallyLipschitz_networkVectorField hp P
  have hg : IsNetworkSolutionOn p P (Icc 0 S) g₀ g :=
    hv.isCaputoSolutionOn_Icc hp.alpha_pos hp.alpha_lt_one hS.le hLip
  have hac_g := hg.ac_on S (right_mem_Icc.mpr hS.le) hS.le
  have hinit_w : ∀ i j : Fin m, (g 0).2.1 i j = g₀.2.1 i j := fun i j ↦
    congrArg (fun z : NetworkState m ↦ z.2.1 i j) hg.init
  have hw_bound : ∀ (i j : Fin m) (t : ℝ), t ∈ Icc 0 S →
      (g t).2.1 i j ^ 2 ≤ g₀.2.1 i j ^ 2 * p.decayProfile t +
        (p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) * Real.Gamma p.alpha := by
    intro i j t ht
    have hac_w : AbsolutelyContinuousOnInterval (fun s ↦ (g s).2.1 i j) 0 S :=
      (wProj i j).lipschitzWith.comp_absolutelyContinuousOnInterval hac_g
    have hac_wsq : AbsolutelyContinuousOnInterval (fun s ↦ (g s).2.1 i j ^ 2) 0 S :=
      absolutelyContinuousOnInterval_sq hac_w
    have hcap_w : ∀ s ∈ Ioo 0 S,
        caputoDeriv p.alpha 0 (fun r ↦ (g r).2.1 i j ^ 2) s ≤
          (p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin) - p.cMin * ((g s).2.1 i j ^ 2) := by
      intro s hs
      have hint_s : RiemannLiouvilleIntegrable (1 - p.alpha) 0
          (deriv (fun r ↦ (g r).2.1 i j)) s :=
        (caputoDeriv_comp_continuousLinearMap (wProj i j)
          (hg.ac_on s ⟨hs.1.le, hs.2.le⟩ hs.1.le) ⟨hs.1, le_rfl⟩
          (hg.rlIntegrable_deriv s ⟨hs.1.le, hs.2.le⟩ hs.1)).1
      have hali := alikhanov_quadratic_le hp.alpha_pos hp.alpha_lt_one hac_w hs hint_s
      have heq := (hg.component_caputoDeriv ⟨hs.1.le, hs.2.le⟩ hs.1).2.1 i j
      rw [heq] at hali
      have hc := hp.cMin_pos
      have hc_le := hp.cMin_le i j
      have hlam_le := hp.abs_hebbian_le i j
      have hfi := hp.activation_bounded i ((g s).1 i)
      have hfj := hp.activation_bounded j ((g s).1 j)
      have hprod_le : |p.hebbian i j * p.activation i ((g s).1 i) * p.activation j ((g s).1 j)| ≤
          p.lamMax * p.actBound ^ 2 := by
        rw [abs_mul, abs_mul]
        calc |p.hebbian i j| * |p.activation i ((g s).1 i)| * |p.activation j ((g s).1 j)|
            ≤ p.lamMax * p.actBound * p.actBound :=
              mul_le_mul (mul_le_mul hlam_le hfi (abs_nonneg _) hp.lamMax_nonneg)
                hfj (abs_nonneg _) (mul_nonneg hp.lamMax_nonneg hp.actBound_nonneg)
          _ = p.lamMax * p.actBound ^ 2 := by ring
      have hlin_le : (g s).2.1 i j *
          (-p.weightDecay i j * (g s).2.1 i j +
            p.hebbian i j * p.activation i ((g s).1 i) * p.activation j ((g s).1 j)) ≤
          -(1 / 2 : ℝ) * p.cMin * (g s).2.1 i j ^ 2 +
            p.lamMax ^ 2 * p.actBound ^ 4 / (2 * p.cMin) := by
        have h1 : (g s).2.1 i j * (-p.weightDecay i j * (g s).2.1 i j) ≤
            -p.cMin * (g s).2.1 i j ^ 2 := by
          nlinarith [sq_nonneg ((g s).2.1 i j)]
        have h2 : (g s).2.1 i j *
            (p.hebbian i j * p.activation i ((g s).1 i) * p.activation j ((g s).1 j)) ≤
            |(g s).2.1 i j| * (p.lamMax * p.actBound ^ 2) := by
          calc (g s).2.1 i j *
                (p.hebbian i j * p.activation i ((g s).1 i) * p.activation j ((g s).1 j))
              ≤ |(g s).2.1 i j *
                (p.hebbian i j * p.activation i ((g s).1 i) * p.activation j ((g s).1 j))| :=
                le_abs_self _
            _ = |(g s).2.1 i j| *
                |p.hebbian i j * p.activation i ((g s).1 i) * p.activation j ((g s).1 j)| :=
                abs_mul _ _
            _ ≤ |(g s).2.1 i j| * (p.lamMax * p.actBound ^ 2) :=
                mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
        have h3 : |(g s).2.1 i j| * (p.lamMax * p.actBound ^ 2) ≤
            (1 / 2 : ℝ) * p.cMin * (g s).2.1 i j ^ 2 +
              p.lamMax ^ 2 * p.actBound ^ 4 / (2 * p.cMin) := by
          have hsq : 0 ≤ (p.cMin * |(g s).2.1 i j| - p.lamMax * p.actBound ^ 2) ^ 2 := sq_nonneg _
          have hdiv : 0 ≤ (p.cMin * |(g s).2.1 i j| - p.lamMax * p.actBound ^ 2) ^ 2 /
              (2 * p.cMin) := div_nonneg hsq (by positivity)
          have habs_sq : |(g s).2.1 i j| ^ 2 = (g s).2.1 i j ^ 2 := sq_abs _
          have hid : (p.cMin * |(g s).2.1 i j| - p.lamMax * p.actBound ^ 2) ^ 2 / (2 * p.cMin) =
              (1 / 2 : ℝ) * p.cMin * (g s).2.1 i j ^ 2 +
                p.lamMax ^ 2 * p.actBound ^ 4 / (2 * p.cMin) -
                |(g s).2.1 i j| * (p.lamMax * p.actBound ^ 2) := by
            field_simp [hc.ne']
            nlinarith [habs_sq]
          linarith
        linarith
      have hdouble :
          (2 : ℝ) * (-(1 / 2 : ℝ) * p.cMin * (g s).2.1 i j ^ 2 +
            p.lamMax ^ 2 * p.actBound ^ 4 / (2 * p.cMin)) =
          p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin - p.cMin * ((g s).2.1 i j ^ 2) := by
        ring
      linarith
    have hp_nn : 0 ≤ p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin := by
      have := hp.lamMax_nonneg; have := hp.actBound_nonneg; have := hp.cMin_pos; positivity
    have hgron := caputo_gronwall_gamma_le hp.alpha_pos hp.alpha_lt_one hp.cMin_pos hp_nn
      hac_wsq (ae_restrict_of_forall_mem measurableSet_Ioo hcap_w) ht
    simp only [sub_zero] at hgron
    have hml_rat : Real.mittagLefflerOne p.alpha (-p.cMin * t ^ p.alpha) ≤ p.decayProfile t := by
      rw [neg_mul]
      exact Real.mittagLefflerOne_neg_le_Gamma_add_one_div hp.alpha_pos hp.alpha_lt_one
        (mul_nonneg hp.cMin_pos.le (Real.rpow_nonneg ht.1 _))
    have hml_pos : 0 < Real.mittagLefflerOne p.alpha (-p.cMin * t ^ p.alpha) := by
      rw [Real.mittagLefflerOne_def, neg_mul]
      exact Real.mittagLeffler_neg_pos hp.alpha_pos hp.alpha_lt_one.le hp.alpha_lt_one.le
        (mul_nonneg hp.cMin_pos.le (Real.rpow_nonneg ht.1 _))
    rw [hinit_w] at hgron
    have ht1 : g₀.2.1 i j ^ 2 * Real.mittagLefflerOne p.alpha (-p.cMin * t ^ p.alpha) ≤
        g₀.2.1 i j ^ 2 * p.decayProfile t :=
      mul_le_mul_of_nonneg_left hml_rat (sq_nonneg _)
    have hcoeff_nn : 0 ≤ (p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) * Real.Gamma p.alpha := by
      have := hp.lamMax_nonneg; have := hp.actBound_nonneg; have := hp.cMin_pos
      have := (Real.Gamma_pos_of_pos hp.alpha_pos).le; positivity
    have ht2 : (p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin / p.cMin) * Real.Gamma p.alpha *
        (1 - Real.mittagLefflerOne p.alpha (-p.cMin * t ^ p.alpha)) ≤
        (p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) * Real.Gamma p.alpha := by
      have hdiv_eq : p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin / p.cMin =
          p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2 := by ring
      rw [hdiv_eq]
      exact mul_le_of_le_one_right hcoeff_nn (by linarith)
    linarith
  refine ⟨hw_bound, fun i t ht ↦ ?_⟩
  calc ∑ j : Fin m, (g t).2.1 i j ^ 2
      ≤ ∑ j : Fin m, (g₀.2.1 i j ^ 2 * p.decayProfile t +
          (p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) * Real.Gamma p.alpha) :=
        Finset.sum_le_sum fun j _ ↦ hw_bound i j t ht
    _ = (∑ j : Fin m, g₀.2.1 i j ^ 2) * p.decayProfile t +
          ((m : ℝ) * p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) * Real.Gamma p.alpha := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ initialWeightNorm g₀.2.1 ^ 2 * p.decayProfile t +
          ((m : ℝ) * p.lamMax ^ 2 * p.actBound ^ 4 / p.cMin ^ 2) * Real.Gamma p.alpha := by
        gcongr
        · exact (hp.decayProfile_pos ht.1).le
        · exact sum_row_sq_le_initialWeightNorm_sq g₀.2.1 i

/-- **Combined Lyapunov Caputo differential inequality** (`\eqref{ut}`, `\eqref{rt}`,
`\eqref{cur}`, `\eqref{UR}`, `\eqref{urb}`, lines 408–467):
for $P \ge 0$ and any Volterra solution $g$ on $[0, S]$ ($S > 0$), the Lyapunov function
$V(t) = \sum_{i=1}^m C_1 u_i^2(t) + \rho^2(t)$ satisfies
$$D_c^\alpha V(t) + \delta V(t) \le C_2\bigl(W_0 \sqrt{G_\alpha(t)}\bigr) \le C_2(W_0)$$
for all $t \in (0, S)$. -/
theorem lyapunov_caputo_bound_of_volterra {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) {P S : ℝ} (hP : 0 ≤ P) (hS : 0 < S)
    {g₀ : NetworkState m} {g : ℝ → NetworkState m}
    (hv : IsVolterraCaputoSolutionOn p.alpha 0 (Icc 0 S) univ (networkVectorField p P) g₀ g) :
    let V : ℝ → ℝ := fun s ↦ ∑ i : Fin m, p.lyapunovWeight * (g s).1 i ^ 2 + (g s).2.2 ^ 2
    AbsolutelyContinuousOnInterval V 0 S ∧
      ∀ t ∈ Ioo 0 S,
        caputoDeriv p.alpha 0 V t + p.lyapunovDecay * V t ≤
          p.lyapunovRhs (initialWeightNorm g₀.2.1 * Real.sqrt (p.decayProfile t)) := by
  intro V
  have hLip := locallyLipschitz_networkVectorField hp P
  have hg : IsNetworkSolutionOn p P (Icc 0 S) g₀ g :=
    hv.isCaputoSolutionOn_Icc hp.alpha_pos hp.alpha_lt_one hS.le hLip
  have hac_g := hg.ac_on S (right_mem_Icc.mpr hS.le) hS.le
  have hdiff_g : ContDiffOn ℝ 1 g (Ioc 0 S) :=
    (hv.contDiffOn_Ioc_and_norm_deriv_le hp.alpha_pos hp.alpha_lt_one hS hLip).1
  have hdiff_pt : ∀ s ∈ Ioo 0 S, DifferentiableAt ℝ g s := fun s hs ↦
    (hdiff_g.differentiableOn one_ne_zero s ⟨hs.1, hs.2.le⟩).differentiableAt
      (Ioc_mem_nhds hs.1 hs.2)
  have hac_u : ∀ i : Fin m, AbsolutelyContinuousOnInterval (fun s ↦ (g s).1 i) 0 S :=
    fun i ↦ (uProj i).lipschitzWith.comp_absolutelyContinuousOnInterval hac_g
  have hac_usq : ∀ i : Fin m, AbsolutelyContinuousOnInterval (fun s ↦ (g s).1 i ^ 2) 0 S :=
    fun i ↦ absolutelyContinuousOnInterval_sq (hac_u i)
  have hac_rho : AbsolutelyContinuousOnInterval (fun s ↦ (g s).2.2) 0 S :=
    (rhoProj m).lipschitzWith.comp_absolutelyContinuousOnInterval hac_g
  have hac_rhosq : AbsolutelyContinuousOnInterval (fun s ↦ (g s).2.2 ^ 2) 0 S :=
    absolutelyContinuousOnInterval_sq hac_rho
  have hac_V : AbsolutelyContinuousOnInterval V 0 S :=
    (ac_sum_fin fun i ↦ ac_const_mul (hac_usq i)).add hac_rhosq
  refine ⟨hac_V, fun t ht ↦ ?_⟩
  have hdiff_usq : ∀ i : Fin m, ∀ s ∈ Ioo 0 S, DifferentiableAt ℝ (fun r ↦ (g r).1 i ^ 2) s :=
    fun i s hs ↦ ((uProj i).differentiableAt.comp s (hdiff_pt s hs)).pow 2
  have hdiff_rhosq : ∀ s ∈ Ioo 0 S, DifferentiableAt ℝ (fun r ↦ (g r).2.2 ^ 2) s :=
    fun s hs ↦ ((rhoProj m).differentiableAt.comp s (hdiff_pt s hs)).pow 2
  have hint_u : ∀ i : Fin m, RiemannLiouvilleIntegrable (1 - p.alpha) 0
      (deriv (fun r ↦ (g r).1 i)) t := fun i ↦
    (caputoDeriv_comp_continuousLinearMap (uProj i)
      (hg.ac_on t ⟨ht.1.le, ht.2.le⟩ ht.1.le) ⟨ht.1, le_rfl⟩
      (hg.rlIntegrable_deriv t ⟨ht.1.le, ht.2.le⟩ ht.1)).1
  have hint_usq : ∀ i : Fin m, RiemannLiouvilleIntegrable (1 - p.alpha) 0
      (deriv (fun r ↦ (g r).1 i ^ 2)) t := fun i ↦
    riemannLiouvilleIntegrable_deriv_sq hp.alpha_lt_one (hac_u i) ⟨ht.1, ht.2.le⟩ (hint_u i)
  have hint_rho : RiemannLiouvilleIntegrable (1 - p.alpha) 0
      (deriv (fun r ↦ (g r).2.2)) t :=
    (caputoDeriv_comp_continuousLinearMap (rhoProj m)
      (hg.ac_on t ⟨ht.1.le, ht.2.le⟩ ht.1.le) ⟨ht.1, le_rfl⟩
      (hg.rlIntegrable_deriv t ⟨ht.1.le, ht.2.le⟩ ht.1)).1
  have hint_rhosq : RiemannLiouvilleIntegrable (1 - p.alpha) 0
      (deriv (fun r ↦ (g r).2.2 ^ 2)) t :=
    riemannLiouvilleIntegrable_deriv_sq hp.alpha_lt_one hac_rho ⟨ht.1, ht.2.le⟩ hint_rho
  have hint_cusq : ∀ i : Fin m, RiemannLiouvilleIntegrable (1 - p.alpha) 0
      (deriv (fun r ↦ p.lyapunovWeight * (g r).1 i ^ 2)) t := by
    intro i
    have heq : EqOn (deriv (fun r ↦ p.lyapunovWeight * (g r).1 i ^ 2))
        (fun r ↦ p.lyapunovWeight * deriv (fun s ↦ (g s).1 i ^ 2) r) (Ioo 0 t) := by
      intro s hs
      have hs' : s ∈ Ioo 0 S := ⟨hs.1, hs.2.trans ht.2⟩
      rw [deriv_const_mul _ (hdiff_usq i s hs')]
    have hi := hint_usq i
    have hmul : RiemannLiouvilleIntegrable (1 - p.alpha) 0
        (fun r ↦ p.lyapunovWeight * deriv (fun s ↦ (g s).1 i ^ 2) r) t := by
      rw [riemannLiouvilleIntegrable_iff] at hi ⊢
      refine (hi.norm.const_mul |p.lyapunovWeight|).mono'
        ((((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).div_const
          _).aestronglyMeasurable measurableSet_Ioo).smul
          ((aestronglyMeasurable_deriv _ _).const_mul p.lyapunovWeight)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_smul, norm_smul, norm_mul, Real.norm_eq_abs p.lyapunovWeight]
      exact le_of_eq (by ring)
    rw [riemannLiouvilleIntegrable_iff] at hmul ⊢
    exact hmul.congr_fun (fun s hs ↦ by dsimp only; congr 1; exact (heq hs).symm) measurableSet_Ioo
  have hcap_V : caputoDeriv p.alpha 0 V t =
      (∑ i : Fin m, p.lyapunovWeight * caputoDeriv p.alpha 0 (fun r ↦ (g r).1 i ^ 2) t) +
        caputoDeriv p.alpha 0 (fun r ↦ (g r).2.2 ^ 2) t := by
    have hsum_diff : ∀ s ∈ Ioo 0 S,
        DifferentiableAt ℝ (fun r ↦ ∑ i : Fin m, p.lyapunovWeight * (g r).1 i ^ 2) s :=
      fun s hs ↦ DifferentiableAt.fun_sum fun i _ ↦ (hdiff_usq i s hs).const_mul _
    have hsum_int : RiemannLiouvilleIntegrable (1 - p.alpha) 0
        (deriv (fun r ↦ ∑ i : Fin m, p.lyapunovWeight * (g r).1 i ^ 2)) t := by
      have heq : EqOn (deriv (fun r ↦ ∑ i : Fin m, p.lyapunovWeight * (g r).1 i ^ 2))
          (fun r ↦ ∑ i : Fin m, deriv (fun s ↦ p.lyapunovWeight * (g s).1 i ^ 2) r) (Ioo 0 t) := by
        intro s hs
        have hs' : s ∈ Ioo 0 S := ⟨hs.1, hs.2.trans ht.2⟩
        exact deriv_fun_sum fun i _ ↦ (hdiff_usq i s hs').const_mul _
      have hsum := riemannLiouvilleIntegrable_sum_fin hint_cusq
      rw [riemannLiouvilleIntegrable_iff] at hsum ⊢
      exact hsum.congr_fun (fun s hs ↦ by dsimp only; congr 1; exact (heq hs).symm)
        measurableSet_Ioo
    rw [caputoDeriv_add_of_differentiableAt hsum_diff hdiff_rhosq hsum_int hint_rhosq ht]
    congr 1
    rw [caputoDeriv_sum_fin_of_differentiableAt
      (fun i s hs ↦ (hdiff_usq i s hs).const_mul _) hint_cusq ht]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact caputoDeriv_const_mul_of_differentiableAt (hdiff_usq i) ht
  have hw_row := (weight_sq_bound_of_volterra hp hS hv).2
  let W₀ : ℝ := initialWeightNorm g₀.2.1
  let d : ℝ := p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2
  have hd_pos : 0 < d := hp.dissipGap_pos
  let K : ℝ := p.jMax + Real.sqrt (m : ℝ) * p.actBound * (W₀ * Real.sqrt (p.decayProfile t) +
    (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2)
  have hK_nn : 0 ≤ K := by
    have := hp.jMax_nonneg; have := hp.actBound_nonneg; have := hp.cMin_pos
    have := hp.lamMax_nonneg; have := initialWeightNorm_nonneg g₀.2.1
    have := (hp.decayProfile_pos ht.1.le).le; have := (Real.Gamma_pos_of_pos hp.alpha_pos).le
    positivity
  have hu_node : ∀ i : Fin m,
      (1 / 2 : ℝ) * caputoDeriv p.alpha 0 (fun r ↦ (g r).1 i ^ 2) t ≤
        -(1 / 2 : ℝ) * d * (g t).1 i ^ 2 + K ^ 2 / (2 * d) -
          P * ∑ j : Fin m, ((g t).1 i - (g t).1 j) * (g t).1 i := by
    intro i
    have hali := alikhanov_quadratic_le hp.alpha_pos hp.alpha_lt_one (hac_u i) ht (hint_u i)
    have heq := (hg.component_caputoDeriv ⟨ht.1.le, ht.2.le⟩ ht.1).1 i
    rw [heq] at hali
    have ha_le := hp.aMin_le i
    have hmem_le := memristor_term_le (ρ := (g t).2.2) (uᵢ := (g t).1 i)
      hp.memGain_nonneg (hp.windowCap_pos i).le (hp.le_etaMax i)
    have hbias_le := hp.abs_bias_le i
    have hcs_sq : (∑ j : Fin m, (g t).2.1 i j * p.activation j ((g t).1 j)) ^ 2 ≤
        (∑ j : Fin m, (g t).2.1 i j ^ 2) * (∑ j : Fin m, p.activation j ((g t).1 j) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hact_sum : ∑ j : Fin m, p.activation j ((g t).1 j) ^ 2 ≤ (m : ℝ) * p.actBound ^ 2 := by
      calc ∑ j : Fin m, p.activation j ((g t).1 j) ^ 2
          ≤ ∑ _j : Fin m, p.actBound ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs]
            exact sq_le_sq.mpr (by
              rw [abs_abs, abs_of_nonneg hp.actBound_nonneg]
              exact hp.activation_bounded j _)
        _ = (m : ℝ) * p.actBound ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hrow_t := hw_row i t ⟨ht.1.le, ht.2.le⟩
    have hw_sqrt : Real.sqrt (∑ j : Fin m, (g t).2.1 i j ^ 2) ≤
        W₀ * Real.sqrt (p.decayProfile t) +
          (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2 := by
      have h1 : Real.sqrt (∑ j : Fin m, (g t).2.1 i j ^ 2) ≤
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
    have hsyn_abs : |∑ j : Fin m, (g t).2.1 i j * p.activation j ((g t).1 j)| ≤
        Real.sqrt (m : ℝ) * p.actBound * (W₀ * Real.sqrt (p.decayProfile t) +
          (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2) := by
      have hsqrt_le : |∑ j : Fin m, (g t).2.1 i j * p.activation j ((g t).1 j)| ≤
          Real.sqrt (∑ j : Fin m, (g t).2.1 i j ^ 2) * Real.sqrt ((m : ℝ) * p.actBound ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Real.sqrt_le_sqrt (hcs_sq.trans (mul_le_mul_of_nonneg_left hact_sum
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      have hact_rt : Real.sqrt ((m : ℝ) * p.actBound ^ 2) = Real.sqrt (m : ℝ) * p.actBound := by
        rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hp.actBound_nonneg]
      rw [hact_rt] at hsqrt_le
      calc |∑ j : Fin m, (g t).2.1 i j * p.activation j ((g t).1 j)|
          ≤ Real.sqrt (∑ j : Fin m, (g t).2.1 i j ^ 2) * (Real.sqrt (m : ℝ) * p.actBound) :=
            hsqrt_le
        _ ≤ (W₀ * Real.sqrt (p.decayProfile t) +
              (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2) *
              (Real.sqrt (m : ℝ) * p.actBound) :=
            mul_le_mul_of_nonneg_right hw_sqrt (mul_nonneg (Real.sqrt_nonneg _) hp.actBound_nonneg)
        _ = Real.sqrt (m : ℝ) * p.actBound *
              (W₀ * Real.sqrt (p.decayProfile t) +
                (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) *
                  p.lamMax * p.actBound ^ 2) := by
            ring
    have hlin_abs : |(∑ j : Fin m, (g t).2.1 i j * p.activation j ((g t).1 j) + p.bias i) *
        (g t).1 i| ≤ K * |(g t).1 i| := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |∑ j : Fin m, (g t).2.1 i j * p.activation j ((g t).1 j) + p.bias i|
          ≤ |∑ j : Fin m, (g t).2.1 i j * p.activation j ((g t).1 j)| + |p.bias i| :=
            abs_add_le _ _
        _ ≤ Real.sqrt (m : ℝ) * p.actBound * (W₀ * Real.sqrt (p.decayProfile t) +
              (1 / p.cMin) * Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2) +
              p.jMax := add_le_add hsyn_abs hbias_le
        _ = K := by dsimp [K]; ring
    have hcomp_sq : -d * (g t).1 i ^ 2 + K * |(g t).1 i| ≤
        -(1 / 2 : ℝ) * d * (g t).1 i ^ 2 + K ^ 2 / (2 * d) := by
      have hsq : 0 ≤ (d * |(g t).1 i| - K) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ (d * |(g t).1 i| - K) ^ 2 / (2 * d) := div_nonneg hsq (by positivity)
      have habs_sq : |(g t).1 i| ^ 2 = (g t).1 i ^ 2 := sq_abs _
      have hid : (d * |(g t).1 i| - K) ^ 2 / (2 * d) =
          (1 / 2 : ℝ) * d * (g t).1 i ^ 2 + K ^ 2 / (2 * d) - K * |(g t).1 i| := by
        field_simp [hd_pos.ne']
        rw [← habs_sq]
        ring
      linarith
    have h1 : (g t).1 i * (-p.decay i * (g t).1 i) ≤ -p.aMin * (g t).1 i ^ 2 := by
      have h1_eq : (g t).1 i * (-p.decay i * (g t).1 i) = -p.decay i * (g t).1 i ^ 2 := by ring
      rw [h1_eq]
      exact mul_le_mul_of_nonneg_right (neg_le_neg ha_le) (sq_nonneg _)
    have h2 : (g t).1 i * (p.memGain * memristorWindow (p.windowCap i) (g t).2.2 * (g t).1 i) ≤
        (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2 * (g t).1 i ^ 2 := by
      have h2_eq : (g t).1 i * (p.memGain * memristorWindow (p.windowCap i) (g t).2.2 * (g t).1 i) =
          p.memGain * memristorWindow (p.windowCap i) (g t).2.2 * (g t).1 i ^ 2 := by ring
      rw [h2_eq]
      exact hmem_le
    have h3 : (g t).1 i * (∑ j : Fin m, (g t).2.1 i j * p.activation j ((g t).1 j) + p.bias i) ≤
        K * |(g t).1 i| :=
      (le_abs_self _).trans (by rw [mul_comm]; exact hlin_abs)
    have hcoup_eq :
        (g t).1 i * (P * ∑ j : Fin m, ((g t).1 i - (g t).1 j)) =
          P * ∑ j : Fin m, ((g t).1 i - (g t).1 j) * (g t).1 i := by
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h_alg : (g t).1 i *
        (-p.decay i * (g t).1 i + ∑ j : Fin m, (g t).2.1 i j * p.activation j ((g t).1 j) +
          p.memGain * memristorWindow (p.windowCap i) (g t).2.2 * (g t).1 i + p.bias i -
          P * ∑ j : Fin m, ((g t).1 i - (g t).1 j)) =
        (g t).1 i * (-p.decay i * (g t).1 i) +
          (g t).1 i * (p.memGain * memristorWindow (p.windowCap i) (g t).2.2 * (g t).1 i) +
          (g t).1 i * (∑ j : Fin m, (g t).2.1 i j * p.activation j ((g t).1 j) + p.bias i) -
          P * ∑ j : Fin m, ((g t).1 i - (g t).1 j) * (g t).1 i := by
      rw [← hcoup_eq]
      ring
    linarith [show -p.aMin * (g t).1 i ^ 2 +
        (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2 * (g t).1 i ^ 2 = -d * (g t).1 i ^ 2 by
      dsimp [d]; ring]
  -- Estimate memristor term via Alikhanov and Young's inequality
  have hrho_node :
      (1 / 2 : ℝ) * caputoDeriv p.alpha 0 (fun r ↦ (g r).2.2 ^ 2) t ≤
        (∑ i : Fin m, (m : ℝ) * p.gammaMax ^ 2 / (2 * p.memDecay) * (g t).1 i ^ 2) -
          (p.memDecay / 2) * (g t).2.2 ^ 2 := by
    have hali := alikhanov_quadratic_le hp.alpha_pos hp.alpha_lt_one hac_rho ht hint_rho
    have heq := (hg.component_caputoDeriv ⟨ht.1.le, ht.2.le⟩ ht.1).2.2
    rw [heq] at hali
    have hsum_le : ∑ i : Fin m, p.memCoupling i * (g t).1 i * (g t).2.2 ≤
        ∑ i : Fin m, ((m : ℝ) * p.gammaMax ^ 2 / (2 * p.memDecay) * (g t).1 i ^ 2 +
          p.memDecay / (2 * (m : ℝ)) * (g t).2.2 ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hy := young_inequality_quad (u := (g t).1 i) (ρ := (g t).2.2)
        (γ := p.memCoupling i) hp.memDecay_pos (NeZero.one_le (n := m))
      have hgam_sq : p.memCoupling i ^ 2 ≤ p.gammaMax ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq.mpr (by
          rw [abs_abs, abs_of_nonneg hp.gammaMax_nonneg]
          exact hp.abs_memCoupling_le i)
      have hm_pos := hp.m_pos
      have hb_pos := hp.memDecay_pos
      have hterm : (m : ℝ) * p.memCoupling i ^ 2 / (2 * p.memDecay) * (g t).1 i ^ 2 ≤
          (m : ℝ) * p.gammaMax ^ 2 / (2 * p.memDecay) * (g t).1 i ^ 2 := by
        gcongr
      linarith
    have hsum_eval : ∑ i : Fin m, ((m : ℝ) * p.gammaMax ^ 2 / (2 * p.memDecay) * (g t).1 i ^ 2 +
        p.memDecay / (2 * (m : ℝ)) * (g t).2.2 ^ 2) =
        (∑ i : Fin m, (m : ℝ) * p.gammaMax ^ 2 / (2 * p.memDecay) * (g t).1 i ^ 2) +
          (p.memDecay / 2) * (g t).2.2 ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hm_ne : (m : ℝ) ≠ 0 := hp.m_pos.ne'
      field_simp [hm_ne]
    have hmul_sub :
        (g t).2.2 * (∑ i : Fin m, p.memCoupling i * (g t).1 i - p.memDecay * (g t).2.2) =
        (∑ i : Fin m, p.memCoupling i * (g t).1 i * (g t).2.2) - p.memDecay * (g t).2.2 ^ 2 := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
      · ring
    linarith
  -- Combine scaled neuron energy and memristor energy
  have hC1_pos : 0 < p.lyapunovWeight := hp.lyapunovWeight_pos
  have hcoup_nonneg : 0 ≤ P * ∑ i : Fin m, ∑ j : Fin m, ((g t).1 i - (g t).1 j) * (g t).1 i := by
    rw [coupling_sum_eq_half_sq]
    exact mul_nonneg hP (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
  have hsum_u : (1 / 2 : ℝ) *
      (∑ i : Fin m, p.lyapunovWeight * caputoDeriv p.alpha 0 (fun r ↦ (g r).1 i ^ 2) t) ≤
      -(1 / 2 : ℝ) * p.lyapunovWeight * d * (∑ i : Fin m, (g t).1 i ^ 2) +
        (m : ℝ) * p.lyapunovWeight * K ^ 2 / (2 * d) := by
    calc (1 / 2 : ℝ) *
          (∑ i : Fin m, p.lyapunovWeight * caputoDeriv p.alpha 0 (fun r ↦ (g r).1 i ^ 2) t)
        = ∑ i : Fin m, p.lyapunovWeight *
            ((1 / 2 : ℝ) * caputoDeriv p.alpha 0 (fun r ↦ (g r).1 i ^ 2) t) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : Fin m, p.lyapunovWeight *
            (-(1 / 2 : ℝ) * d * (g t).1 i ^ 2 + K ^ 2 / (2 * d) -
              P * ∑ j : Fin m, ((g t).1 i - (g t).1 j) * (g t).1 i) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hu_node i) hC1_pos.le
      _ = -(1 / 2 : ℝ) * p.lyapunovWeight * d * (∑ i : Fin m, (g t).1 i ^ 2) +
            (m : ℝ) * p.lyapunovWeight * K ^ 2 / (2 * d) -
            p.lyapunovWeight *
              (P * ∑ i : Fin m, ∑ j : Fin m, ((g t).1 i - (g t).1 j) * (g t).1 i) := by
          simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ -(1 / 2 : ℝ) * p.lyapunovWeight * d * (∑ i : Fin m, (g t).1 i ^ 2) +
            (m : ℝ) * p.lyapunovWeight * K ^ 2 / (2 * d) := by
          linarith [mul_nonneg hC1_pos.le hcoup_nonneg]
  have hC1_id : p.lyapunovWeight * d - (m : ℝ) * p.gammaMax ^ 2 / p.memDecay = p.memDecay := by
    rw [FmHHNNParams.lyapunovWeight_def]
    dsimp [d]
    rw [div_mul_cancel₀ _ hd_pos.ne']
    ring
  have hC2_id : (m : ℝ) * p.lyapunovWeight * K ^ 2 / d =
      p.lyapunovRhs (W₀ * Real.sqrt (p.decayProfile t)) := by
    rw [FmHHNNParams.lyapunovRhs_def, FmHHNNParams.lyapunovWeight_def]
    dsimp [K, W₀, d]
    have hrpow : (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) ^ (-(2 : ℝ)) =
        ((p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) ^ 2)⁻¹ := by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd_pos.le, Real.rpow_natCast]
    rw [hrpow]
    field_simp [hd_pos.ne']
  have hδ_le_b : p.lyapunovDecay ≤ p.memDecay := hp.lyapunovDecay_le_memDecay
  have hδ_le_bC1 : p.lyapunovDecay * p.lyapunovWeight ≤ p.memDecay :=
    (mul_le_mul_of_nonneg_right hp.lyapunovDecay_le_div_lyapunovWeight hC1_pos.le).trans
      (by rw [div_mul_cancel₀ _ hC1_pos.ne'])
  have hδV_le : p.lyapunovDecay * V t ≤
      p.memDecay * (∑ i : Fin m, (g t).1 i ^ 2) + p.memDecay * (g t).2.2 ^ 2 := by
    dsimp [V]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_)
      (mul_le_mul_of_nonneg_right hδ_le_b (sq_nonneg _))
    calc p.lyapunovDecay * (p.lyapunovWeight * (g t).1 i ^ 2)
        = (p.lyapunovDecay * p.lyapunovWeight) * (g t).1 i ^ 2 := by ring
      _ ≤ p.memDecay * (g t).1 i ^ 2 := mul_le_mul_of_nonneg_right hδ_le_bC1 (sq_nonneg _)
  have hsum_gamma : (∑ i : Fin m, (m : ℝ) * p.gammaMax ^ 2 / (2 * p.memDecay) * (g t).1 i ^ 2) =
      (1 / 2 : ℝ) * ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay) * (∑ i : Fin m, (g t).1 i ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  dsimp [W₀] at hC2_id
  have hhalf_cap : (1 / 2 : ℝ) * caputoDeriv p.alpha 0 V t ≤
      -(1 / 2 : ℝ) * p.memDecay * (∑ i : Fin m, (g t).1 i ^ 2) -
        (1 / 2 : ℝ) * p.memDecay * (g t).2.2 ^ 2 +
        (1 / 2 : ℝ) * p.lyapunovRhs (initialWeightNorm g₀.2.1 * Real.sqrt (p.decayProfile t)) := by
    have h1 : -(1 / 2 : ℝ) * p.lyapunovWeight * d * (∑ i : Fin m, (g t).1 i ^ 2) +
          (1 / 2 : ℝ) * ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay) * (∑ i : Fin m, (g t).1 i ^ 2) =
        -(1 / 2 : ℝ) * p.memDecay * (∑ i : Fin m, (g t).1 i ^ 2) := by
      linear_combination -(1 / 2 : ℝ) * (∑ i : Fin m, (g t).1 i ^ 2) * hC1_id
    have h2 : (m : ℝ) * p.lyapunovWeight * K ^ 2 / (2 * d) =
        (1 / 2 : ℝ) * p.lyapunovRhs (initialWeightNorm g₀.2.1 * Real.sqrt (p.decayProfile t)) := by
      rw [← hC2_id]
      field_simp
    linarith
  linarith

/-- **Gronwall bound for the combined neuron–memristor energy** (`\eqref{Gur}`, lines 469–475):
for $P \ge 0$ and any Volterra solution $g$ on $[0, S]$ ($S > 0$), for every $t \in [0, S]$,
$$\min\{C_1, 1\}\Bigl(\sum_{i=1}^m u_i^2(t) + \rho^2(t)\Bigr)
  \le \Bigl(\sum_{i=1}^m C_1 (u_i^0)^2 + (\rho^0)^2\Bigr)
    \frac{\Gamma(1 + \alpha)}{\Gamma(1 + \alpha) + \delta t^\alpha}
  + \frac{C_2(W_0)}{\delta}\,\Gamma(\alpha).$$ -/
theorem neuron_memristor_gronwall_bound {m : ℕ} [NeZero m] {p : FmHHNNParams m}
    (hp : StandingAssumptions p) {P S : ℝ} (hP : 0 ≤ P) (hS : 0 < S)
    {g₀ : NetworkState m} {g : ℝ → NetworkState m}
    (hv : IsVolterraCaputoSolutionOn p.alpha 0 (Icc 0 S) univ (networkVectorField p P) g₀ g)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    min p.lyapunovWeight 1 * (∑ i : Fin m, (g t).1 i ^ 2 + (g t).2.2 ^ 2) ≤
      (∑ i : Fin m, p.lyapunovWeight * g₀.1 i ^ 2 + g₀.2.2 ^ 2) *
        (Real.Gamma (1 + p.alpha) / (Real.Gamma (1 + p.alpha) + p.lyapunovDecay * t ^ p.alpha)) +
        (p.lyapunovRhs (initialWeightNorm g₀.2.1) / p.lyapunovDecay) * Real.Gamma p.alpha := by
  obtain ⟨hac_V, hcap_V⟩ := lyapunov_caputo_bound_of_volterra hp hP hS hv
  let V : ℝ → ℝ := fun s ↦ ∑ i : Fin m, p.lyapunovWeight * (g s).1 i ^ 2 + (g s).2.2 ^ 2
  have hW₀_nn := initialWeightNorm_nonneg g₀.2.1
  have hcap_unif : ∀ s ∈ Ioo 0 S,
      caputoDeriv p.alpha 0 V s ≤
        p.lyapunovRhs (initialWeightNorm g₀.2.1) - p.lyapunovDecay * V s := by
    intro s hs
    have h1 := hcap_V s hs
    have h2 : p.lyapunovRhs (initialWeightNorm g₀.2.1 * Real.sqrt (p.decayProfile s)) ≤
        p.lyapunovRhs (initialWeightNorm g₀.2.1) := by
      refine hp.lyapunovRhs_mono (mul_nonneg hW₀_nn (Real.sqrt_nonneg _)) ?_
      have hrt : Real.sqrt (p.decayProfile s) ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (hp.decayProfile_le_one hs.1.le)
      exact mul_le_of_le_one_right hW₀_nn hrt
    linarith
  have hV0_nn : 0 ≤ V 0 :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg hp.lyapunovWeight_pos.le (sq_nonneg _))
      (sq_nonneg _)
  have hgron := caputo_gronwall_gamma_le hp.alpha_pos hp.alpha_lt_one hp.lyapunovDecay_pos
    (hp.lyapunovRhs_nonneg hW₀_nn) hac_V
    (ae_restrict_of_forall_mem measurableSet_Ioo hcap_unif) ht
  simp only [sub_zero] at hgron
  have hml_rat : Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha) ≤
      Real.Gamma (1 + p.alpha) / (Real.Gamma (1 + p.alpha) + p.lyapunovDecay * t ^ p.alpha) := by
    rw [neg_mul]
    exact Real.mittagLefflerOne_neg_le_Gamma_add_one_div hp.alpha_pos hp.alpha_lt_one
      (mul_nonneg hp.lyapunovDecay_pos.le (Real.rpow_nonneg ht.1 _))
  have hml_pos : 0 < Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha) := by
    rw [Real.mittagLefflerOne_def, neg_mul]
    exact Real.mittagLeffler_neg_pos hp.alpha_pos hp.alpha_lt_one.le hp.alpha_lt_one.le
      (mul_nonneg hp.lyapunovDecay_pos.le (Real.rpow_nonneg ht.1 _))
  have hV0_eq : V 0 = ∑ i : Fin m, p.lyapunovWeight * g₀.1 i ^ 2 + g₀.2.2 ^ 2 := by
    have hinit := hv.init
    dsimp [V]
    rw [hinit]
  have hlow : min p.lyapunovWeight 1 * (∑ i : Fin m, (g t).1 i ^ 2 + (g t).2.2 ^ 2) ≤ V t := by
    dsimp [V]
    rw [mul_add, Finset.mul_sum]
    refine add_le_add
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) ?_
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (min_le_right p.lyapunovWeight 1) (sq_nonneg ((g t).2.2))
  have ht1 : V 0 * Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha) ≤
      (∑ i : Fin m, p.lyapunovWeight * g₀.1 i ^ 2 + g₀.2.2 ^ 2) *
        (Real.Gamma (1 + p.alpha) /
          (Real.Gamma (1 + p.alpha) + p.lyapunovDecay * t ^ p.alpha)) := by
    rw [← hV0_eq]
    exact mul_le_mul_of_nonneg_left hml_rat hV0_nn
  have hrhs_nn : 0 ≤ (p.lyapunovRhs (initialWeightNorm g₀.2.1) / p.lyapunovDecay) *
      Real.Gamma p.alpha :=
    mul_nonneg (div_nonneg (hp.lyapunovRhs_nonneg hW₀_nn) hp.lyapunovDecay_pos.le)
      (Real.Gamma_pos_of_pos hp.alpha_pos).le
  have ht2 : (p.lyapunovRhs (initialWeightNorm g₀.2.1) / p.lyapunovDecay) * Real.Gamma p.alpha *
      (1 - Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha)) ≤
      (p.lyapunovRhs (initialWeightNorm g₀.2.1) / p.lyapunovDecay) * Real.Gamma p.alpha :=
    mul_le_of_le_one_right hrhs_nn (by linarith)
  linarith

end EnergyEstimates


end Papers.arxiv_2510_20949
