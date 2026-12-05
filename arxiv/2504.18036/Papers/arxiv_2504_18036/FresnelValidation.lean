module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Won-Kwang Park, "Direct sampling method to
   retrieve small objects from two-dimensional limited-aperture scattered field data",
   arXiv:2504.18036 (v1), https://arxiv.org/abs/2504.18036, DOI:
   https://doi.org/10.3390/math13182923. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18036.MultiSourceProperties

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fresnel Experimental Geometry, Non-Vacuity Witnesses, and Errata Counterexamples

This module formalizes the 2D Fresnel experimental benchmark geometry of Section 5 (`DSM.tex`
lines 525–927 and Figure `\ref{SimulationSetting}`), provides joint non-vacuity witnesses for
**Theorems 3.1 and 4.1**, and establishes compiling counterexamples for the four algebraic/sign
discrepancies documented in `README.md#formalization-notes`.

## Main declarations

* **Fresnel experimental parameters & geometry**:
  - `fresnelM`, `fresnelN`, `fresnelP`, `fresnelQ`, `fresnelFreq`: $M = 36$ transmitters on
    radius $P = 0.72\text{ m}$, $N = 72$ receivers on radius $Q = 0.76\text{ m}$, frequency
    $f = 4\text{ GHz}$.
  - `fresnelCenter1`, `fresnelCenter2`, `fresnelRadius`, `fresnelDisk1`, `fresnelDisk2`,
    `fresnelRegionOmega`: two circular dielectric inclusions $D_1 = B((-0.045, 0), 0.015)$ and
    $D_2 = B((0.045, 0.010), 0.015)$ inside $\Omega = [-0.1, 0.1]^2$, proved disjoint
    (`disjoint_fresnelDisks`).
  - `fresnel_card_activeRxSet_pi_div_three`, `fresnel_card_activeRxSet_two_pi_div_three`,
    `fresnel_card_activeRxSet_five_pi_div_six`, `fresnel_card_activeRxSet_pi`: exact active
    receiver counts $49, 25, 13, 1$ (and blocked counts $23, 47, 59, 71$) across all $36$
    transmitters for $\alpha \in \{60^\circ, 120^\circ, 150^\circ, 180^\circ\}$ (`Examples 5.1–5.5`
    and Figure `\ref{SimulationSetting}`).
* **Joint non-vacuity witness**:
  - `exists_joint_nonvacuous_fresnel_farField`: constructive verification that all hypotheses of
    **Theorem 3.1** and **Theorem 4.1** are jointly satisfied on a genuine non-degenerate
    dielectric scattering configuration.
* **Compiling counterexamples (`README.md#formalization-notes`)**:
  - `erratum_singleSourcePsi_phase`: $\Psi_{\mathrm{exact}} \neq \Psi$ (`DSM.tex` lines 275, 333).
  - `erratum_disturbFactor1_sign`: $\mathcal{E}_{1,\mathrm{exact}} \neq \mathcal{E}_1$ (`DSM.tex`
    lines 279, 321).
  - `erratum_multiSourceGamma_phase`: $\Gamma_{\mathrm{exact}} \neq \Gamma$ (`DSM.tex` lines 429,
    464).
  - `erratum_general_arc_sinc_half`: missing factor $1/2$ in $\mathrm{sinc}(p(\theta_N - \theta_1))$
    (`DSM.tex` line 312).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace Real RealInnerProductSpace Topology

namespace Papers.arxiv_2504_18036

/-! ### Fresnel experimental geometry -/

/-- Number of transmitters $M = 36$ (evenly spaced by $10^\circ$) in Section 5 (`DSM.tex`
line 526). -/
def fresnelM : ℕ := 36

/-- Number of receivers $N = 72$ (evenly spaced by $5^\circ$) in Section 5 (`DSM.tex`
line 526). -/
def fresnelN : ℕ := 72

/-- Transmitter circle radius $P = 0.72\text{ m}$ (`DSM.tex` line 526). -/
def fresnelP : ℝ := 72 / 100

/-- Receiver circle radius $Q = 0.76\text{ m}$ (`DSM.tex` line 526). -/
def fresnelQ : ℝ := 76 / 100

/-- Operating frequency $f = 4\text{ GHz} = 4 \times 10^9\text{ Hz}$ (`DSM.tex` line 526). -/
def fresnelFreq : ℝ := 4 * 10 ^ 9

/-- Center $\mathbf{r}_1 = (-0.045, 0)$ of the first circular inclusion $D_1$ (`DSM.tex`
line 526). -/
def fresnelCenter1 : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-45 / 1000, 0]

/-- Center $\mathbf{r}_2 = (0.045, 0.010)$ of the second circular inclusion $D_2$ (`DSM.tex`
line 526). -/
def fresnelCenter2 : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![45 / 1000, 10 / 1000]

/-- Common radius $a_s = 0.015\text{ m}$ of $D_1$ and $D_2$ (`DSM.tex` line 526). -/
def fresnelRadius : ℝ := 15 / 1000

/-- First circular inclusion $D_1 = B(\mathbf{r}_1, 0.015)$. -/
def fresnelDisk1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball fresnelCenter1 fresnelRadius

/-- Second circular inclusion $D_2 = B(\mathbf{r}_2, 0.015)$. -/
def fresnelDisk2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball fresnelCenter2 fresnelRadius

/-- Imaging search region $\Omega = [-0.1, 0.1] \times [-0.1, 0.1]$ (`DSM.tex` line 526). -/
def fresnelRegionOmega : Set (EuclideanSpace ℝ (Fin 2)) :=
  {r | r 0 ∈ Icc (-1 / 10 : ℝ) (1 / 10) ∧ r 1 ∈ Icc (-1 / 10 : ℝ) (1 / 10)}

/-- The two Fresnel circular inclusions $D_1$ and $D_2$ are disjoint (center distance
$\sqrt{0.09^2 + 0.01^2} = \sqrt{0.0082} > 0.03 = 2 a_s$). -/
theorem disjoint_fresnelDisks : Disjoint fresnelDisk1 fresnelDisk2 := by
  rw [Set.disjoint_left]
  intro r hr1 hr2
  dsimp only [fresnelDisk1, fresnelDisk2] at hr1 hr2
  rw [Metric.mem_ball] at hr1 hr2
  have htri : dist fresnelCenter1 fresnelCenter2 < fresnelRadius + fresnelRadius := by
    calc dist fresnelCenter1 fresnelCenter2
        ≤ dist fresnelCenter1 r + dist r fresnelCenter2 := dist_triangle _ _ _
      _ = dist r fresnelCenter1 + dist r fresnelCenter2 := by rw [dist_comm fresnelCenter1 r]
      _ < fresnelRadius + fresnelRadius := add_lt_add hr1 hr2
  have hsq : dist fresnelCenter1 fresnelCenter2 ^ 2 = 82 / 10000 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    dsimp [fresnelCenter1, fresnelCenter2]
    norm_num
  have hlt : (fresnelRadius + fresnelRadius) ^ 2 < dist fresnelCenter1 fresnelCenter2 ^ 2 := by
    rw [hsq]
    dsimp [fresnelRadius]
    norm_num
  nlinarith [dist_nonneg (x := fresnelCenter1) (y := fresnelCenter2)]

/-- Both $D_1$ and $D_2$ lie strictly inside the ball $\overline{B(\mathbf{0}, 0.15)}$. -/
theorem fresnelDisks_subset_closedBall :
    fresnelDisk1 ∪ fresnelDisk2 ⊆ Metric.closedBall 0 (15 / 100 : ℝ) := by
  rintro r (hr1 | hr2)
  · dsimp only [fresnelDisk1] at hr1
    rw [Metric.mem_ball, dist_eq_norm] at hr1
    rw [Metric.mem_closedBall, dist_zero_right]
    have hc1 : ‖fresnelCenter1‖ ≤ 45 / 1000 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      dsimp [fresnelCenter1]
      norm_num
      rw [show (81 : ℝ) = 9 ^ 2 by norm_num, show (40000 : ℝ) = 200 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    have htri : ‖r‖ ≤ ‖r - fresnelCenter1‖ + ‖fresnelCenter1‖ := by
      simpa using norm_add_le (r - fresnelCenter1) fresnelCenter1
    dsimp [fresnelRadius] at hr1
    linarith
  · dsimp only [fresnelDisk2] at hr2
    rw [Metric.mem_ball, dist_eq_norm] at hr2
    rw [Metric.mem_closedBall, dist_zero_right]
    have hc2 : ‖fresnelCenter2‖ ^ 2 ≤ (50 / 1000 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      dsimp [fresnelCenter2]
      norm_num
    have hc2' : ‖fresnelCenter2‖ ≤ 50 / 1000 := by
      nlinarith [norm_nonneg fresnelCenter2]
    have htri : ‖r‖ ≤ ‖r - fresnelCenter2‖ + ‖fresnelCenter2‖ := by
      simpa using norm_add_le (r - fresnelCenter2) fresnelCenter2
    dsimp [fresnelRadius] at hr2
    linarith

/-- Every Fresnel transmitter $m \in \mathrm{Fin}\,36$ has the exact same active and missing
receiver counts as $m = 0$ (since $36 \mid 72$). -/
theorem fresnel_card_activeRxSet_uniform (α : ℝ) (m : Fin fresnelM) :
    (activeRxSet fresnelM fresnelN α m).card =
      (activeRxSet fresnelM fresnelN α ⟨0, by decide⟩).card :=
  card_activeRxSet_eq_of_dvd (⟨2, rfl⟩ : 36 ∣ 72) α m

private lemma activeRxSet_fresnel_zero_eq_Icc {α : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi)
    {a b : ℕ} (ha : α ≤ 2 * Real.pi * (a : ℝ) / 72)
    (ha' : ∀ n : ℕ, n < a → 2 * Real.pi * (n : ℝ) / 72 < α)
    (hb : 2 * Real.pi * (b : ℝ) / 72 ≤ 2 * Real.pi - α)
    (hb' : ∀ n : ℕ, b < n → n < 72 → 2 * Real.pi - α < 2 * Real.pi * (n : ℝ) / 72) :
    activeRxSet fresnelM fresnelN α ⟨0, by decide⟩ =
      Finset.univ.filter fun n : Fin 72 ↦ a ≤ (n : ℕ) ∧ (n : ℕ) ≤ b := by
  have hcast : activeRxSet fresnelM fresnelN α ⟨0, by decide⟩ = activeRxSet 36 72 α 0 := rfl
  rw [hcast]
  ext n
  rw [mem_activeRxSet_zero_iff hα0 hαπ, Finset.mem_filter, rxAngle_def]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      linarith [ha' n hlt]
    · by_contra hgt
      push Not at hgt
      linarith [hb' n hgt n.isLt]
  · rintro ⟨h1, h2⟩
    have h1' : (a : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h1
    have h2' : (n : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr h2
    refine ⟨?_, ?_⟩
    · calc α ≤ 2 * Real.pi * (a : ℝ) / 72 := ha
        _ ≤ 2 * Real.pi * (n : ℝ) / 72 := by gcongr
    · calc 2 * Real.pi * (n : ℝ) / 72 ≤ 2 * Real.pi * (b : ℝ) / 72 := by gcongr
        _ ≤ 2 * Real.pi - α := hb

/-- At bistatic angle $\alpha = 60^\circ = \pi / 3$ (Figure `\ref{SimulationSetting}`, top row,
and Examples 5.1–5.2), every transmitter has $\#[\mathcal{I}(m)] = 49$ active receivers and
$\#[\mathcal{J}(m)] = 23$ blocked receivers. -/
theorem fresnel_card_activeRxSet_pi_div_three (m : Fin fresnelM) :
    (activeRxSet fresnelM fresnelN (Real.pi / 3) m).card = 49 ∧
      (missingRxSet fresnelM fresnelN (Real.pi / 3) m).card = 23 := by
  have heq : activeRxSet fresnelM fresnelN (Real.pi / 3) ⟨0, by decide⟩ =
      Finset.univ.filter fun n : Fin 72 ↦ 12 ≤ (n : ℕ) ∧ (n : ℕ) ≤ 60 := by
    refine activeRxSet_fresnel_zero_eq_Icc (by positivity [Real.pi_pos])
      (by linarith [Real.pi_pos]) ?_ ?_ ?_ ?_
    · norm_num; linarith [Real.pi_pos]
    · intro n hn
      have hn' : (n : ℝ) ≤ 11 := by exact_mod_cast (by omega : n ≤ 11)
      nlinarith [Real.pi_pos]
    · norm_num; linarith [Real.pi_pos]
    · intro n hn _
      have hn' : (61 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 61 ≤ n)
      nlinarith [Real.pi_pos]
  have hcard0 : (activeRxSet fresnelM fresnelN (Real.pi / 3) ⟨0, by decide⟩).card = 49 := by
    rw [heq]
    decide
  have hcardm : (activeRxSet fresnelM fresnelN (Real.pi / 3) m).card = 49 := by
    rw [fresnel_card_activeRxSet_uniform, hcard0]
  refine ⟨hcardm, ?_⟩
  have htot := card_activeRxSet_add_card_missingRxSet fresnelM fresnelN (Real.pi / 3) m
  have hN : fresnelN = 72 := rfl
  omega

/-- At bistatic angle $\alpha = 120^\circ = 2\pi / 3$ (Figure `\ref{SimulationSetting}`, middle
row, and Examples 5.3–5.5), every transmitter has $\#[\mathcal{I}(m)] = 25$ active receivers and
$\#[\mathcal{J}(m)] = 47$ blocked receivers. -/
theorem fresnel_card_activeRxSet_two_pi_div_three (m : Fin fresnelM) :
    (activeRxSet fresnelM fresnelN (2 * Real.pi / 3) m).card = 25 ∧
      (missingRxSet fresnelM fresnelN (2 * Real.pi / 3) m).card = 47 := by
  have heq : activeRxSet fresnelM fresnelN (2 * Real.pi / 3) ⟨0, by decide⟩ =
      Finset.univ.filter fun n : Fin 72 ↦ 24 ≤ (n : ℕ) ∧ (n : ℕ) ≤ 48 := by
    refine activeRxSet_fresnel_zero_eq_Icc (by positivity [Real.pi_pos])
      (by linarith [Real.pi_pos]) ?_ ?_ ?_ ?_
    · norm_num; linarith [Real.pi_pos]
    · intro n hn
      have hn' : (n : ℝ) ≤ 23 := by exact_mod_cast (by omega : n ≤ 23)
      nlinarith [Real.pi_pos]
    · norm_num; linarith [Real.pi_pos]
    · intro n hn _
      have hn' : (49 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 49 ≤ n)
      nlinarith [Real.pi_pos]
  have hcard0 : (activeRxSet fresnelM fresnelN (2 * Real.pi / 3) ⟨0, by decide⟩).card = 25 := by
    rw [heq]
    decide
  have hcardm : (activeRxSet fresnelM fresnelN (2 * Real.pi / 3) m).card = 25 := by
    rw [fresnel_card_activeRxSet_uniform, hcard0]
  refine ⟨hcardm, ?_⟩
  have htot := card_activeRxSet_add_card_missingRxSet fresnelM fresnelN (2 * Real.pi / 3) m
  have hN : fresnelN = 72 := rfl
  omega

/-- At bistatic angle $\alpha = 150^\circ = 5\pi / 6$ (Figure `\ref{SimulationSetting}`, bottom
row, and Examples 5.3–5.4), every transmitter has $\#[\mathcal{I}(m)] = 13$ active receivers and
$\#[\mathcal{J}(m)] = 59$ blocked receivers. -/
theorem fresnel_card_activeRxSet_five_pi_div_six (m : Fin fresnelM) :
    (activeRxSet fresnelM fresnelN (5 * Real.pi / 6) m).card = 13 ∧
      (missingRxSet fresnelM fresnelN (5 * Real.pi / 6) m).card = 59 := by
  have heq : activeRxSet fresnelM fresnelN (5 * Real.pi / 6) ⟨0, by decide⟩ =
      Finset.univ.filter fun n : Fin 72 ↦ 30 ≤ (n : ℕ) ∧ (n : ℕ) ≤ 42 := by
    refine activeRxSet_fresnel_zero_eq_Icc (by positivity [Real.pi_pos])
      (by linarith [Real.pi_pos]) ?_ ?_ ?_ ?_
    · norm_num; linarith [Real.pi_pos]
    · intro n hn
      have hn' : (n : ℝ) ≤ 29 := by exact_mod_cast (by omega : n ≤ 29)
      nlinarith [Real.pi_pos]
    · norm_num; linarith [Real.pi_pos]
    · intro n hn _
      have hn' : (43 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 43 ≤ n)
      nlinarith [Real.pi_pos]
  have hcard0 : (activeRxSet fresnelM fresnelN (5 * Real.pi / 6) ⟨0, by decide⟩).card = 13 := by
    rw [heq]
    decide
  have hcardm : (activeRxSet fresnelM fresnelN (5 * Real.pi / 6) m).card = 13 := by
    rw [fresnel_card_activeRxSet_uniform, hcard0]
  refine ⟨hcardm, ?_⟩
  have htot := card_activeRxSet_add_card_missingRxSet fresnelM fresnelN (5 * Real.pi / 6) m
  have hN : fresnelN = 72 := rfl
  omega

/-- At bistatic angle $\alpha = 180^\circ = \pi$ (Examples 5.3–5.4), only the single antipodal
receiver ($\theta_n = \vartheta_m + \pi$) satisfies $\cos(\theta_n - \vartheta_m) \le -1$, so
$\#[\mathcal{I}(m)] = 1$ and $\#[\mathcal{J}(m)] = 71$. -/
theorem fresnel_card_activeRxSet_pi (m : Fin fresnelM) :
    (activeRxSet fresnelM fresnelN Real.pi m).card = 1 ∧
      (missingRxSet fresnelM fresnelN Real.pi m).card = 71 := by
  have heq : activeRxSet fresnelM fresnelN Real.pi ⟨0, by decide⟩ = {⟨36, by decide⟩} := by
    ext n
    rw [mem_activeRxSet_iff, rxAngle_def, txAngle_def, Finset.mem_singleton, Fin.ext_iff]
    dsimp only [fresnelM, fresnelN]
    simp only [CharP.cast_eq_zero, mul_zero, zero_div, sub_zero, Real.cos_pi]
    constructor
    · intro hcos
      have hge : -1 ≤ Real.cos (2 * Real.pi * (n : ℝ) / 72) := Real.neg_one_le_cos _
      have heq1 : Real.cos (2 * Real.pi * (n : ℝ) / 72) = -1 := le_antisymm hcos hge
      rw [Real.cos_eq_neg_one_iff] at heq1
      obtain ⟨k, hk⟩ := heq1
      have hmul : (n : ℝ) = 36 + 72 * (k : ℝ) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi] at hk
        linarith
      have hk0 : k = 0 := by
        have hlt : (n : ℝ) < 72 := Nat.cast_lt.mpr n.isLt
        have hnonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
        have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
        have hk_lt : (k : ℝ) < 1 := by linarith
        have : (-1 : ℤ) < k := by exact_mod_cast hk_gt
        have : k < (1 : ℤ) := by exact_mod_cast hk_lt
        omega
      subst hk0
      norm_num at hmul
      exact_mod_cast hmul
    · intro hn
      rw [hn]
      push_cast
      rw [show 2 * Real.pi * 36 / 72 = Real.pi by ring, Real.cos_pi]
  have hcard0 : (activeRxSet fresnelM fresnelN Real.pi ⟨0, by decide⟩).card = 1 := by
    rw [heq, Finset.card_singleton]
  have hcardm : (activeRxSet fresnelM fresnelN Real.pi m).card = 1 := by
    rw [fresnel_card_activeRxSet_uniform, hcard0]
  refine ⟨hcardm, ?_⟩
  have htot := card_activeRxSet_add_card_missingRxSet fresnelM fresnelN Real.pi m
  have hN : fresnelN = 72 := rfl
  omega

/-! ### Joint intended-domain non-vacuity witnesses -/

/-- **Joint non-vacuity witness for Theorems 3.1 and 4.1**: on the Fresnel antenna geometry
($M = 36, N = 72, \alpha = 60^\circ$), a genuine dielectric inclusion $D = \overline{B(\mathbf{0},
0.015)}$ with positive contrast $\mathcal{O} = 2$ and wavenumber
$k = \text{wavenumber}(2\pi \cdot 4\text{ GHz}, 1, 1) > 0$, there exist concrete far-field radii
$P, Q \ge 1$ and explicit positive constants $(M_{\mathcal{O}}, \mathrm{vol}_D, C_{\mathrm{ff}},
G_{\mathrm{bound}}, G_{p,\mathrm{bound}})$ satisfying every geometric, regularity, and far-field
hypothesis of `norm_l2Inner_zero_C_sub_phi_le` and `norm_l2Inner_multiSource_sub_asymp_le`
simultaneously. -/
theorem exists_joint_nonvacuous_fresnel_farField :
    let k := wavenumber (2 * Real.pi * fresnelFreq) 1 1
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (15 / 1000 : ℝ)
    let O : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ objectContrast 3 1 1
    let α := Real.pi / 3
    ∃ P Q : ℝ, 1 ≤ P ∧ 1 ≤ Q ∧
      ∃ M_O volD C_ff G_bound Gp_bound : ℝ,
        0 < k ∧ 0 < M_O ∧ 0 ≤ volD ∧ 0 ≤ C_ff ∧ 0 ≤ G_bound ∧ 0 ≤ Gp_bound ∧
        MeasurableSet D ∧ volume D ≠ ⊤ ∧ (∀ r' ∈ D, ‖r'‖ ≤ (15 / 100 : ℝ)) ∧
        volume.real D ≤ volD ∧ (∀ r' ∈ D, |O r'| ≤ M_O) ∧
        (∀ m : Fin fresnelM, (activeRxSet fresnelM fresnelN α m).card = 49) ∧
        (∀ m : Fin fresnelM, ∀ r' ∈ D, ‖helmholtzGreen2D k (txPos P fresnelM m) r'‖ ≤ Gp_bound) ∧
        (∀ m : Fin fresnelM, ‖star (helmholtzGreen2D k (txPos P fresnelM m) fresnelCenter1)‖ ≤
          Gp_bound) ∧
        (∀ n : Fin fresnelN,
          ‖star (helmholtzGreen2D k (rxPos Q fresnelN n) fresnelCenter1) -
              (-(1 - I) * Complex.exp (-I * ((k * Q : ℝ) : ℂ)) /
                  (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
                Complex.exp
                  (I * ((k * ⟪unitVec2D (rxAngle fresnelN n), fresnelCenter1⟫_ℝ : ℝ) : ℂ))‖ ≤
            C_ff * Q ^ (-(3 / 2 : ℝ))) ∧
        (∀ n : Fin fresnelN, ∀ r' ∈ D,
          ‖helmholtzGreen2D k (rxPos Q fresnelN n) r' -
              (-(1 + I) * Complex.exp (I * ((k * Q : ℝ) : ℂ)) /
                  (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
                Complex.exp (-I * ((k * ⟪unitVec2D (rxAngle fresnelN n), r'⟫_ℝ : ℝ) : ℂ))‖ ≤
            C_ff * Q ^ (-(3 / 2 : ℝ))) ∧
        (∀ m : Fin fresnelM,
          ‖star (helmholtzGreen2D k (txPos P fresnelM m) fresnelCenter1) -
              (-(1 - I) * Complex.exp (-I * ((k * P : ℝ) : ℂ)) /
                  (4 * (Real.sqrt (k * P * Real.pi) : ℂ))) *
                Complex.exp
                  (I * ((k * ⟪unitVec2D (txAngle fresnelM m), fresnelCenter1⟫_ℝ : ℝ) : ℂ))‖ ≤
            C_ff * P ^ (-(3 / 2 : ℝ))) ∧
        (∀ m : Fin fresnelM, ∀ r' ∈ D,
          ‖helmholtzGreen2D k (txPos P fresnelM m) r' -
              (-(1 + I) * Complex.exp (I * ((k * P : ℝ) : ℂ)) /
                  (4 * (Real.sqrt (k * P * Real.pi) : ℂ))) *
                Complex.exp (-I * ((k * ⟪unitVec2D (txAngle fresnelM m), r'⟫_ℝ : ℝ) : ℂ))‖ ≤
            C_ff * P ^ (-(3 / 2 : ℝ))) := by
  intro k D O α
  have hk : 0 < k :=
    wavenumber_pos (by dsimp [fresnelFreq]; positivity [Real.pi_pos]) zero_lt_one zero_lt_one
  obtain ⟨R₀, hR₀, C_p, hC_p, hff_p⟩ :=
    exists_norm_helmholtzGreen2D_farField_sub_le hk (show (0 : ℝ) ≤ 15 / 100 by norm_num)
  obtain ⟨R₁, hR₁, C_q, hC_q, hff_q⟩ :=
    exists_norm_star_helmholtzGreen2D_farField_sub_le hk (show (0 : ℝ) ≤ 15 / 100 by norm_num)
  let R := max R₀ R₁
  let C_ff := max C_p C_q
  let Gp_bound := Real.sqrt 2 / (4 * Real.sqrt (k * R * Real.pi)) + C_ff * R ^ (-(3 / 2 : ℝ))
  have hR1 : 1 ≤ R := hR₀.trans (le_max_left _ _)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hC_ff : 0 ≤ C_ff := hC_p.trans (le_max_left _ _)
  have hD_meas : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  have hD_fin : volume D ≠ ⊤ := measure_closedBall_lt_top.ne
  have hD_sub : ∀ r' ∈ D, ‖r'‖ ≤ (15 / 100 : ℝ) := by
    intro r' hr'
    rw [Metric.mem_closedBall, dist_zero_right] at hr'
    linarith
  have hc1 : ‖fresnelCenter1‖ ≤ 15 / 100 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    dsimp [fresnelCenter1]
    norm_num
    rw [show (81 : ℝ) = 9 ^ 2 by norm_num, show (40000 : ℝ) = 200 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  have h1pI : ‖(1 + I : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; norm_num
  have h1mI : ‖(1 - I : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; norm_num
  have hsqrt_pos : 0 < Real.sqrt (k * R * Real.pi) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos hk hR_pos) Real.pi_pos)
  refine ⟨R, R, hR1, hR1, 2, volume.real D, C_ff, Gp_bound, Gp_bound, hk,
    by norm_num, ENNReal.toReal_nonneg, hC_ff, by positivity, by positivity,
    hD_meas, hD_fin, hD_sub, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r' _
    dsimp only [O]
    rw [objectContrast_def]
    norm_num
  · intro m
    exact (fresnel_card_activeRxSet_pi_div_three m).1
  · intro m r' hr'
    have hbd := hff_p R (le_max_left _ _) (txAngle fresnelM m) r' (hD_sub r' hr')
    have htx : txPos R fresnelM m = R • unitVec2D (txAngle fresnelM m) := rfl
    have hexp1 : ‖Complex.exp (I * ((k * R : ℝ) : ℂ))‖ = 1 := by
      rw [show I * ((k * R : ℝ) : ℂ) = ((k * R : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hexp2 :
        ‖Complex.exp (-I * ((k * ⟪unitVec2D (txAngle fresnelM m), r'⟫_ℝ : ℝ) : ℂ))‖ = 1 := by
      rw [show -I * ((k * ⟪unitVec2D (txAngle fresnelM m), r'⟫_ℝ : ℝ) : ℂ) =
        ((-(k * ⟪unitVec2D (txAngle fresnelM m), r'⟫_ℝ) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hlead :
        ‖(-(1 + I) * Complex.exp (I * ((k * R : ℝ) : ℂ)) /
            (4 * (Real.sqrt (k * R * Real.pi) : ℂ))) *
          Complex.exp (-I * ((k * ⟪unitVec2D (txAngle fresnelM m), r'⟫_ℝ : ℝ) : ℂ))‖ =
        Real.sqrt 2 / (4 * Real.sqrt (k * R * Real.pi)) := by
      rw [norm_mul, norm_div, norm_mul, norm_neg, h1pI, hexp1, mul_one,
        norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
        hexp2, mul_one]
    calc ‖helmholtzGreen2D k (txPos R fresnelM m) r'‖
        ≤ ‖helmholtzGreen2D k (txPos R fresnelM m) r' -
            (-(1 + I) * Complex.exp (I * ((k * R : ℝ) : ℂ)) /
                (4 * (Real.sqrt (k * R * Real.pi) : ℂ))) *
              Complex.exp (-I * ((k * ⟪unitVec2D (txAngle fresnelM m), r'⟫_ℝ : ℝ) : ℂ))‖ +
            ‖(-(1 + I) * Complex.exp (I * ((k * R : ℝ) : ℂ)) /
                (4 * (Real.sqrt (k * R * Real.pi) : ℂ))) *
              Complex.exp (-I * ((k * ⟪unitVec2D (txAngle fresnelM m), r'⟫_ℝ : ℝ) : ℂ))‖ := by
          simpa using norm_add_le
            (helmholtzGreen2D k (txPos R fresnelM m) r' -
              (-(1 + I) * Complex.exp (I * ((k * R : ℝ) : ℂ)) /
                  (4 * (Real.sqrt (k * R * Real.pi) : ℂ))) *
                Complex.exp (-I * ((k * ⟪unitVec2D (txAngle fresnelM m), r'⟫_ℝ : ℝ) : ℂ)))
            ((-(1 + I) * Complex.exp (I * ((k * R : ℝ) : ℂ)) /
                (4 * (Real.sqrt (k * R * Real.pi) : ℂ))) *
              Complex.exp (-I * ((k * ⟪unitVec2D (txAngle fresnelM m), r'⟫_ℝ : ℝ) : ℂ)))
      _ ≤ C_p * R ^ (-(3 / 2 : ℝ)) + Real.sqrt 2 / (4 * Real.sqrt (k * R * Real.pi)) := by
          rw [hlead, htx]
          gcongr
      _ ≤ Gp_bound := by
          dsimp [Gp_bound, C_ff]
          have hle : C_p ≤ max C_p C_q := le_max_left _ _
          have hpow : 0 ≤ R ^ (-(3 / 2 : ℝ)) := by positivity
          nlinarith
  · intro m
    have hbd := hff_q R (le_max_right _ _) (txAngle fresnelM m) fresnelCenter1 hc1
    have htx : txPos R fresnelM m = R • unitVec2D (txAngle fresnelM m) := rfl
    have hexp1 : ‖Complex.exp (-I * ((k * R : ℝ) : ℂ))‖ = 1 := by
      rw [show -I * ((k * R : ℝ) : ℂ) = ((-(k * R) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hexp2 :
        ‖Complex.exp
            (I * ((k * ⟪unitVec2D (txAngle fresnelM m), fresnelCenter1⟫_ℝ : ℝ) : ℂ))‖ = 1 := by
      rw [show I * ((k * ⟪unitVec2D (txAngle fresnelM m), fresnelCenter1⟫_ℝ : ℝ) : ℂ) =
        ((k * ⟪unitVec2D (txAngle fresnelM m), fresnelCenter1⟫_ℝ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hlead :
        ‖(-(1 - I) * Complex.exp (-I * ((k * R : ℝ) : ℂ)) /
            (4 * (Real.sqrt (k * R * Real.pi) : ℂ))) *
          Complex.exp (I * ((k * ⟪unitVec2D (txAngle fresnelM m), fresnelCenter1⟫_ℝ : ℝ) : ℂ))‖ =
        Real.sqrt 2 / (4 * Real.sqrt (k * R * Real.pi)) := by
      rw [norm_mul, norm_div, norm_mul, norm_neg, h1mI, hexp1, mul_one,
        norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
        hexp2, mul_one]
    calc ‖star (helmholtzGreen2D k (txPos R fresnelM m) fresnelCenter1)‖
        ≤ ‖star (helmholtzGreen2D k (txPos R fresnelM m) fresnelCenter1) -
            (-(1 - I) * Complex.exp (-I * ((k * R : ℝ) : ℂ)) /
                (4 * (Real.sqrt (k * R * Real.pi) : ℂ))) *
              Complex.exp
                (I * ((k * ⟪unitVec2D (txAngle fresnelM m), fresnelCenter1⟫_ℝ : ℝ) : ℂ))‖ +
            ‖(-(1 - I) * Complex.exp (-I * ((k * R : ℝ) : ℂ)) /
                (4 * (Real.sqrt (k * R * Real.pi) : ℂ))) *
              Complex.exp
                (I * ((k * ⟪unitVec2D (txAngle fresnelM m), fresnelCenter1⟫_ℝ : ℝ) : ℂ))‖ := by
          simpa using norm_add_le
            (star (helmholtzGreen2D k (txPos R fresnelM m) fresnelCenter1) -
              (-(1 - I) * Complex.exp (-I * ((k * R : ℝ) : ℂ)) /
                  (4 * (Real.sqrt (k * R * Real.pi) : ℂ))) *
                Complex.exp
                  (I * ((k * ⟪unitVec2D (txAngle fresnelM m), fresnelCenter1⟫_ℝ : ℝ) : ℂ)))
            ((-(1 - I) * Complex.exp (-I * ((k * R : ℝ) : ℂ)) /
                (4 * (Real.sqrt (k * R * Real.pi) : ℂ))) *
              Complex.exp (I * ((k * ⟪unitVec2D (txAngle fresnelM m), fresnelCenter1⟫_ℝ : ℝ) : ℂ)))
      _ ≤ C_q * R ^ (-(3 / 2 : ℝ)) + Real.sqrt 2 / (4 * Real.sqrt (k * R * Real.pi)) := by
          rw [hlead, htx]
          gcongr
      _ ≤ Gp_bound := by
          dsimp [Gp_bound, C_ff]
          have hle : C_q ≤ max C_p C_q := le_max_right _ _
          have hpow : 0 ≤ R ^ (-(3 / 2 : ℝ)) := by positivity
          nlinarith
  · intro n
    refine (hff_q R (le_max_right _ _) (rxAngle fresnelN n) fresnelCenter1 hc1).trans ?_
    gcongr
    exact le_max_right _ _
  · intro n r' hr'
    refine (hff_p R (le_max_left _ _) (rxAngle fresnelN n) r' (hD_sub r' hr')).trans ?_
    gcongr
    exact le_max_left _ _
  · intro m
    refine (hff_q R (le_max_right _ _) (txAngle fresnelM m) fresnelCenter1 hc1).trans ?_
    gcongr
    exact le_max_right _ _
  · intro m r' hr'
    refine (hff_p R (le_max_left _ _) (txAngle fresnelM m) r' (hD_sub r' hr')).trans ?_
    gcongr
    exact le_max_left _ _

/-! ### Compiling counterexamples for `README.md#formalization-notes` -/

/-- **Erratum 1 counterexample (`DSM.tex` lines 275 & 333)**: the exact converted-constant term
$\Psi_{\mathrm{exact}}(\mathbf{r})$ carries the unit-modulus factor $(1 - i) e^{-i k Q}$, whereas
line 275 of `DSM.tex` writes $(1 + i)$ without $e^{-i k Q}$. At $k = 1, Q = \pi$,
$\#[\mathcal{J}(m)] = 1, C = 1, \vartheta = 0, \alpha = \pi/2, \mathbf{r} = \mathbf{0}$,
$\Psi_{\mathrm{exact}}(\mathbf{0}) = 1 - i \neq -(1 + i) = \Psi(\mathbf{0})$. -/
theorem erratum_singleSourcePsi_phase :
    singleSourcePsi 1 Real.pi 1 1 0 (Real.pi / 2) 0 ≠
      singleSourcePsiPaper 1 1 1 0 (Real.pi / 2) 0 := by
  have hexp : Complex.exp (-I * ((1 * Real.pi : ℝ) : ℂ)) = -1 := by
    rw [show -I * ((1 * Real.pi : ℝ) : ℂ) = -((Real.pi : ℂ) * I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have h1 : singleSourcePsi 1 Real.pi 1 1 0 (Real.pi / 2) 0 = 1 - I := by
    rw [singleSourcePsi_at_zero, hexp]
    ring
  have h2 : singleSourcePsiPaper 1 1 1 0 (Real.pi / 2) 0 = -(1 + I) := by
    rw [singleSourcePsiPaper_def]
    simp [disturbFactor2_zero, Real.besselJ_zero]
  rw [h1, h2]
  intro h
  have hre := congr_arg Complex.re h
  simp at hre
  norm_num at hre

/-- **Erratum 2 counterexample (`DSM.tex` lines 279 & 321)**: integrating over
$[\vartheta_m + \alpha, \vartheta_m + 2\pi - \alpha]$ produces $(-i)^p$ in
$\mathcal{E}_{1,\mathrm{exact}}$, whereas line 279 of `DSM.tex` writes $i^p$. At $k = 1,
\vartheta = 0, \alpha = \pi/2, \mathbf{r} = (1, 0), \mathbf{r}' = \mathbf{0}$,
$\mathcal{E}_{1,\mathrm{exact}} \neq \mathcal{E}_1$. -/
theorem erratum_disturbFactor1_sign :
    disturbFactor1 1 (unitVec2D 0) 0 0 (Real.pi / 2) ≠
      disturbFactor1Paper 1 (unitVec2D 0) 0 0 (Real.pi / 2) := by
  have hconj : disturbFactor1Paper 1 (unitVec2D 0) 0 0 (Real.pi / 2) =
      star (disturbFactor1 1 (unitVec2D 0) 0 0 (Real.pi / 2)) := by
    rw [disturbFactor1Paper_def, disturbFactor1_def, Complex.star_def, Complex.conj_tsum]
    refine tsum_congr fun p ↦ ?_
    simp only [map_mul, map_pow, map_neg, Complex.conj_I, neg_neg,
      Complex.conj_ofNat, Complex.conj_ofReal]
  rw [hconj]
  intro h
  have him := congr_arg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  have him0 : (disturbFactor1 1 (unitVec2D 0) 0 0 (Real.pi / 2)).im = 0 := by linarith
  have hint_eq := integral_activeArc_cexp_eq 1 (unitVec2D 0) 0 0
    (α := Real.pi / 2) (by linarith [Real.pi_pos])
  have hnorm : ‖unitVec2D 0 - 0‖ = 1 := by simp
  have hinner : ∀ θ : ℝ, ⟪unitVec2D θ, unitVec2D 0 - 0⟫_ℝ = Real.cos θ := fun θ ↦ by
    rw [sub_zero, inner_unitVec2D, sub_zero]
  rw [hnorm] at hint_eq
  simp_rw [hinner] at hint_eq
  have him_int : (disturbFactor1 1 (unitVec2D 0) 0 0 (Real.pi / 2)).im =
      Real.pi⁻¹ * ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), Real.sin (Real.cos θ) := by
    have h1 := congr_arg Complex.im hint_eq
    have hbounds : 2 * Real.pi - 2 * (Real.pi / 2) = Real.pi := by ring
    have hlo : 0 + Real.pi / 2 = Real.pi / 2 := by ring
    have hhi : 0 + 2 * Real.pi - Real.pi / 2 = 3 * Real.pi / 2 := by ring
    rw [hbounds, hlo, hhi] at h1
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, ← Complex.ofReal_inv, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_one, zero_mul, add_zero] at h1
    have him_cexp :
        (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
          Complex.exp (I * (1 : ℂ) * (Real.cos θ : ℂ))).im =
        ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), Real.sin (Real.cos θ) := by
      have hfun : (fun θ : ℝ ↦ Complex.exp (I * (1 : ℂ) * (Real.cos θ : ℂ))) =
          fun θ : ℝ ↦ Complex.exp ((Real.cos θ : ℂ) * I) := by
        ext θ; congr 1; ring
      rw [hfun]
      have hcont : Continuous fun θ : ℝ ↦ Complex.exp ((Real.cos θ : ℂ) * I) := by fun_prop
      have hcomm := Complex.imCLM.intervalIntegral_comp_comm (μ := volume)
        (hcont.intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2))
      change Complex.imCLM
        (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), Complex.exp ((Real.cos θ : ℂ) * I)) = _
      rw [← hcomm]
      exact intervalIntegral.integral_congr fun θ _ ↦ Complex.exp_ofReal_mul_I_im (Real.cos θ)
    rw [← h1, him_cexp]
  have hneg : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), Real.sin (Real.cos θ) < 0 := by
    have hzero : (∫ _ in (Real.pi / 2)..(3 * Real.pi / 2), (0 : ℝ)) = 0 := by simp
    rw [← hzero]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith [Real.pi_pos]) (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) ?_
      ⟨Real.pi, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    · intro θ hθ
      have hcos_nonpos : Real.cos θ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1.le (by linarith [hθ.2])
      rw [← neg_nonneg, ← Real.sin_neg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [Real.neg_one_le_cos θ, Real.two_le_pi])
    · simp only [Real.cos_pi, Real.sin_neg, Left.neg_neg_iff]
      exact Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hpi_inv : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
  linarith [mul_neg_of_pos_of_neg hpi_inv hneg]

/-- **Erratum 3 counterexample (`DSM.tex` lines 429 & 464)**: dividing `\eqref{Term}` by
$\frac{M}{8\pi\sqrt{PQ}}$ yields $\Gamma_{\mathrm{exact}}(\mathbf{r})$ with the unit-modulus
factor $-i e^{-i k (P + Q)}$, whereas line 429 of `DSM.tex` drops this factor. At $k = 1,
P = Q = \pi, \#[\mathcal{J}(m)] = 1, C = 1, \alpha = \pi/2, \mathbf{r} = \mathbf{0}$,
$\Gamma_{\mathrm{exact}}(\mathbf{0}) = -i \neq 1 = \Gamma(\mathbf{0})$. -/
theorem erratum_multiSourceGamma_phase :
    multiSourceGamma 1 Real.pi Real.pi 1 1 (Real.pi / 2) 0 ≠
      multiSourceGammaPaper 1 1 1 (Real.pi / 2) 0 := by
  have hexp : Complex.exp (-I * ((1 * (Real.pi + Real.pi) : ℝ) : ℂ)) = 1 := by
    rw [show -I * ((1 * (Real.pi + Real.pi) : ℝ) : ℂ) =
      -((2 * Real.pi : ℂ) * I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have h1 : multiSourceGamma 1 Real.pi Real.pi 1 1 (Real.pi / 2) 0 = -I := by
    rw [multiSourceGamma_at_zero, hexp]
    norm_num
  have h2 : multiSourceGammaPaper 1 1 1 (Real.pi / 2) 0 = 1 := by
    rw [multiSourceGammaPaper_def]
    simp [Real.besselJ_zero, Nat.cast_add_one_ne_zero]
  rw [h1, h2]
  intro h
  have him := congr_arg Complex.im h
  simp at him

/-- **Erratum 4 counterexample (`DSM.tex` line 312)**: the general finite-aperture integral
formula `\eqref{Jacobi--Anger}` writes $\mathrm{sinc}(p(\theta_N - \theta_1))$ instead of
$\mathrm{sinc}(p(\theta_N - \theta_1)/2)$. For $p = 1, \theta_1 = 0, \theta_N = \pi/2, \phi = 0$,
the exact normalized integral equals $2/\pi$, whereas omitting the factor $1/2$ yields
$\sqrt{2}/\pi \neq 2/\pi$. -/
theorem erratum_general_arc_sinc_half :
    ((Real.pi / 2 - 0 : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (1 * (θ - 0))) ≠
      Real.cos (1 * (Real.pi / 2 + 0 - 2 * 0) / 2) * Real.sinc (1 * (Real.pi / 2 - 0)) := by
  have hlhs : ((Real.pi / 2 - 0 : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (1 * (θ - 0))) =
      2 / Real.pi := by
    have hfun : (fun θ : ℝ ↦ Real.cos (1 * (θ - 0))) = Real.cos := by ext θ; ring_nf
    rw [hfun, integral_cos, Real.sin_pi_div_two, Real.sin_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  have hrhs : Real.cos (1 * (Real.pi / 2 + 0 - 2 * 0) / 2) * Real.sinc (1 * (Real.pi / 2 - 0)) =
      Real.sqrt 2 / Real.pi := by
    have h1 : 1 * (Real.pi / 2 + 0 - 2 * 0) / 2 = Real.pi / 4 := by ring
    have h2 : 1 * (Real.pi / 2 - 0) = Real.pi / 2 := by ring
    rw [h1, h2, Real.cos_pi_div_four, Real.sinc_of_ne_zero (by positivity [Real.pi_pos]),
      Real.sin_pi_div_two]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  rw [hlhs, hrhs]
  intro h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq : Real.sqrt 2 = 2 := by
    field_simp [hpi] at h
    linarith
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end Papers.arxiv_2504_18036
