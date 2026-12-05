module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keevash, Peleg Michaeli, "A
   generalised Ramsey--Turán problem for matchings", arXiv:2509.10679 (v1),
   https://arxiv.org/abs/2509.10679. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10679.Distilling

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Theorems: Generalised Ramsey–Turán Formula, Corollaries, and Inverse Problem

Formalizes Theorem 1.2 (`thm:grt`), all Subsection 1.2 specialisations and historical theorems
(Erdős–Gallai, Wang et al. generalised Turán, Cockayne–Lorimer multicolor Ramsey number for
matchings, and Omidi–Raeisi Ramsey–Turán), Section 5's inverse problem (`thm:l=2:asymp` in both
finite quantitative and `o(n)` asymptotic forms), and concrete joint non-vacuity witnesses from
Peter Keevash and Peleg Michaeli, *"A generalised Ramsey–Turán problem for matchings"*
(`arXiv:2509.10679v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.10679».thm_grt_of_lt`, `Papers.«arxiv-2509.10679».thm_grt_of_le`,
  `Papers.«arxiv-2509.10679».thm_grt_main`, `Papers.«arxiv-2509.10679».thm_grt`: Theorem 1.2
  determining $\mathbf{GRT}_\ell(n \to \mathbf{t} K_2)$ across all three regimes.
* `Papers.«arxiv-2509.10679».erdos_gallai`, `Papers.«arxiv-2509.10679».erdos_gallai_of_le`:
  the Erdős–Gallai theorem for $\mathrm{ex}(n, t K_2)$.
* `Papers.«arxiv-2509.10679».wang_et_al_generalized_turan`: the generalised Turán formula
  $\mathrm{ex}(n, K_\ell, t K_2)$.
* `Papers.«arxiv-2509.10679».isEdgeRamsey_top_matchingTargetFam_iff`,
  `Papers.«arxiv-2509.10679».cockayne_lorimer_ramsey`: the Cockayne–Lorimer theorem
  $R(t_1 K_2, \dots, t_q K_2) = \|\mathbf{t}\|_\infty + \Lambda_{\mathbf{t}} + 1$.
* `Papers.«arxiv-2509.10679».omidi_raeisi_ramsey_turan`: the Omidi–Raeisi Ramsey–Turán formula
  $\mathbf{RT}(n; \mathbf{t} K_2, n + 1)$.
* `Papers.«arxiv-2509.10679».thm_l2_finite`, `Papers.«arxiv-2509.10679».thm_l2_finite_fin`,
  `Papers.«arxiv-2509.10679».thm_l2_asymp`: Theorem 5.1 solving the asymptotic inverse problem for
  $\ell = 2$.
* `Papers.«arxiv-2509.10679».witness_grt_two_three_dense_and_sparse`: concrete joint non-vacuity
  witness showing both dense and sparse regimes achieve strict maxima.

## Source correspondence

* `monomatch.tex:462-473, 2535-2625` (`\label{thm:grt}`) — Theorem 1.2 across all three regimes.
* `monomatch.tex:555-634` (`\label{eq:h:T}`, `\label{eq:h:GT}`, `\label{eq:h:RT}`) —
  Subsection 1.2 specialisations to Erdős–Gallai, Wang et al., Cockayne–Lorimer, and
  Omidi–Raeisi.
* `monomatch.tex:2628-2664` (`\label{thm:l=2:asymp}`) — Section 5 inverse problem.
-/

public section

namespace Papers.arxiv_2509_10679

open SimpleGraph

/-! ### 1. Theorem 1.2 (`thm:grt`) -/

/-- Degenerate below-clique regime of Theorem 1.2: for $n < \ell$,
$\mathbf{GRT}_\ell(n \to \mathbf{t} K_2) = 0$. -/
theorem thm_grt_of_lt {ℓ q n : ℕ} (hq : 1 ≤ q) {t : Fin q → ℕ} (ht : ∀ i, 1 ≤ t i)
    (hn : n < ℓ) :
    cliqueGeneralizedRamseyTuranNumber ℓ n (matchingTargetFam t) = 0 := by
  have hex : ∃ G : SimpleGraph (Fin n), ¬ G.IsEdgeRamsey (matchingTargetFam t) :=
    ⟨⊥, not_isEdgeRamsey_bot_matchingTargetFam hq ht⟩
  rw [← Nat.le_zero, cliqueGeneralizedRamseyTuranNumber_def,
    generalizedRamseyTuranNumber_le_iff hex]
  intro G _
  have hle : G.copyCount (⊤ : SimpleGraph (Fin ℓ)) ≤
      (⊤ : SimpleGraph (Fin n)).copyCount (⊤ : SimpleGraph (Fin ℓ)) :=
    copyCount_top_mono le_top ℓ
  rw [copyCount_top_completeGraph, Fintype.card_fin, Nat.choose_eq_zero_of_lt hn] at hle
  exact hle

/-- Sub-Ramsey regime of Theorem 1.2: for $n \le \|\mathbf{t}\|_\infty + \Lambda_{\mathbf{t}}$,
$\mathbf{GRT}_\ell(n \to \mathbf{t} K_2) = \binom{n}{\ell}$. -/
theorem thm_grt_of_le {ℓ q n : ℕ} (hq : 1 ≤ q) {t : Fin q → ℕ} (ht : ∀ i, 1 ≤ t i)
    (hn : n ≤ matchingTargetMax t + matchingTargetExcess t) :
    cliqueGeneralizedRamseyTuranNumber ℓ n (matchingTargetFam t) = n.choose ℓ := by
  have hnotR : ¬ (⊤ : SimpleGraph (Fin n)).IsEdgeRamsey (matchingTargetFam t) :=
    not_isEdgeRamsey_top_of_le hq ht hn
  have hle : n.choose ℓ ≤ cliqueGeneralizedRamseyTuranNumber ℓ n (matchingTargetFam t) := by
    have h := copyCount_le_generalizedRamseyTuranNumber
      (T := (⊤ : SimpleGraph (Fin ℓ))) (Fintype.card_fin n) hnotR
    rwa [copyCount_top_completeGraph, Fintype.card_fin,
      ← cliqueGeneralizedRamseyTuranNumber_def] at h
  have hge : cliqueGeneralizedRamseyTuranNumber ℓ n (matchingTargetFam t) ≤ n.choose ℓ := by
    rw [cliqueGeneralizedRamseyTuranNumber_def,
      generalizedRamseyTuranNumber_le_iff ⟨⊤, hnotR⟩]
    intro G _
    have h := copyCount_top_mono (le_top : G ≤ ⊤) ℓ
    rwa [copyCount_top_completeGraph, Fintype.card_fin] at h
  exact le_antisymm hge hle

/-- Non-trivial regime of Theorem 1.2 (`\label{thm:grt}`): for $\ell \ge 2$, $q \ge 1$,
$\mathbf{t} \in \mathbb{N}_+^q$, and $n \ge \|\mathbf{t}\|_\infty + \Lambda_{\mathbf{t}}$,
$\mathbf{GRT}_\ell(n \to \mathbf{t} K_2) =
\max\{\varphi_{\ell,n}(1, \Lambda_{\mathbf{t}}), \varphi_{\ell,n}(2\|\mathbf{t}\|_\infty - 1,
\Lambda_{\mathbf{t}} - \|\mathbf{t}\|_\infty + 1)\}$. -/
theorem thm_grt_main {ℓ q n : ℕ} (hℓ : 2 ≤ ℓ) (hq : 1 ≤ q) {t : Fin q → ℕ}
    (ht : ∀ i, 1 ≤ t i) (hn : matchingTargetMax t + matchingTargetExcess t ≤ n) :
    cliqueGeneralizedRamseyTuranNumber ℓ n (matchingTargetFam t) =
      max (cliqueConePhi ℓ n 1 (matchingTargetExcess t))
        (cliqueConePhi ℓ n (2 * matchingTargetMax t - 1)
          (matchingTargetExcess t + 1 - matchingTargetMax t)) := by
  set M := matchingTargetMax t
  set Λ := matchingTargetExcess t
  have hM1 : 1 ≤ M := one_le_matchingTargetMax hq ht
  have hMΛ : M - 1 ≤ Λ := matchingTargetMax_sub_one_le_matchingTargetExcess hq t
  rcases eq_or_lt_of_le hn with rfl | hn_lt
  · rw [thm_grt_of_le hq ht le_rfl]
    have hd_eq : cliqueConePhi ℓ (M + Λ) (2 * M - 1) (Λ + 1 - M) = (M + Λ).choose ℓ := by
      rw [cliqueConePhi_def, show 2 * M - 1 + (Λ + 1 - M) = M + Λ by omega,
        show M + Λ - (2 * M - 1) - (Λ + 1 - M) = 0 by omega, mul_zero, add_zero]
    have hs_le : cliqueConePhi ℓ (M + Λ) 1 Λ ≤ (M + Λ).choose ℓ := by
      rw [← copyCount_cliqueConeGraph_eq_cliqueConePhi (by omega : 1 ≤ ℓ)
        (by omega : 1 + Λ ≤ M + Λ)]
      have h := copyCount_top_mono (le_top : cliqueConeGraph (M + Λ) 1 Λ ≤ ⊤) ℓ
      rwa [copyCount_top_completeGraph, Fintype.card_fin] at h
    rw [hd_eq, max_eq_right hs_le]
  · obtain ⟨x, y, hx1, hx2, _, hupper, _, _, hgrt_eq⟩ :=
      thm_max_above_threshold (by omega : 1 ≤ ℓ) hq ht hn_lt
    have hub : cliqueGeneralizedRamseyTuranNumber ℓ n (matchingTargetFam t) ≤
        max (cliqueConePhi ℓ n 1 Λ) (cliqueConePhi ℓ n (2 * M - 1) (Λ + 1 - M)) := by
      rw [hgrt_eq]
      exact cliqueConePhi_le_max_of_mem_admissibleUpperRegion hℓ hq ht hn hx1 hx2 hupper
    have hs_mem := mem_admissibleRegion.mp (sparse_mem_admissibleRegion hq ht hn)
    have hd_mem := mem_admissibleRegion.mp (dense_mem_admissibleRegion hq ht hn)
    have hlb_s : cliqueConePhi ℓ n 1 Λ ≤
        cliqueGeneralizedRamseyTuranNumber ℓ n (matchingTargetFam t) := by
      rw [← copyCount_cliqueConeGraph_eq_cliqueConePhi (by omega : 1 ≤ ℓ) hs_mem.1,
        cliqueGeneralizedRamseyTuranNumber_def]
      exact copyCount_le_generalizedRamseyTuranNumber (Fintype.card_fin n) hs_mem.2.2.2
    have hlb_d : cliqueConePhi ℓ n (2 * M - 1) (Λ + 1 - M) ≤
        cliqueGeneralizedRamseyTuranNumber ℓ n (matchingTargetFam t) := by
      rw [← copyCount_cliqueConeGraph_eq_cliqueConePhi (by omega : 1 ≤ ℓ) hd_mem.1,
        cliqueGeneralizedRamseyTuranNumber_def]
      exact copyCount_le_generalizedRamseyTuranNumber (Fintype.card_fin n) hd_mem.2.2.2
    exact le_antisymm hub (max_le hlb_s hlb_d)

/-- **Theorem 1.2 (`\label{thm:grt}`)**: Complete formula for
$\mathbf{GRT}_\ell(n \to \mathbf{t} K_2)$ across all three regimes of $n$. -/
theorem thm_grt {ℓ q n : ℕ} (hℓ : 2 ≤ ℓ) (hq : 1 ≤ q) {t : Fin q → ℕ}
    (ht : ∀ i, 1 ≤ t i) :
    (max ℓ (matchingTargetMax t + matchingTargetExcess t) ≤ n →
      cliqueGeneralizedRamseyTuranNumber ℓ n (matchingTargetFam t) =
        max (cliqueConePhi ℓ n 1 (matchingTargetExcess t))
          (cliqueConePhi ℓ n (2 * matchingTargetMax t - 1)
            (matchingTargetExcess t + 1 - matchingTargetMax t))) ∧
    (n < ℓ → cliqueGeneralizedRamseyTuranNumber ℓ n (matchingTargetFam t) = 0) ∧
    (ℓ ≤ n → n ≤ matchingTargetMax t + matchingTargetExcess t →
      cliqueGeneralizedRamseyTuranNumber ℓ n (matchingTargetFam t) = n.choose ℓ) :=
  ⟨fun hn ↦ thm_grt_main hℓ hq ht (le_trans (le_max_right _ _) hn),
    thm_grt_of_lt hq ht, fun _ hn ↦ thm_grt_of_le hq ht hn⟩

/-! ### 2. Subsection 1.2 Specialisations and Historical Theorems -/

/-- **Erdős–Gallai theorem (`\label{eq:h:T}`)**: for $t \ge 1$ and $n \ge \max\{2, 2t - 1\}$,
$\mathrm{ex}(n, t K_2) = \max\{\varphi_{2,n}(1, t - 1), \varphi_{2,n}(2t - 1, 0)\}$. -/
theorem erdos_gallai {n t : ℕ} (ht : 1 ≤ t) (hn : max 2 (2 * t - 1) ≤ n) :
    extremalNumber n (matchingGraph t) =
      max (cliqueConePhi 2 n 1 (t - 1)) (cliqueConePhi 2 n (2 * t - 1) 0) := by
  let tv : Fin 1 → ℕ := fun _ ↦ t
  rw [← cliqueGeneralizedRamseyTuranNumber_two_fin_one_eq_extremalNumber,
    ← matchingTargetFam_def tv]
  have hmax : matchingTargetMax tv = t := matchingTargetMax_fin_one t
  have hexc : matchingTargetExcess tv = t - 1 := matchingTargetExcess_fin_one t
  have hmain := thm_grt_main (ℓ := 2) (q := 1) (n := n) le_rfl le_rfl (fun _ ↦ ht)
    (by rw [hmax, hexc]; have := le_trans (le_max_right _ _) hn; omega)
  rwa [hmax, hexc, show t - 1 + 1 - t = 0 by omega] at hmain

/-- Sub-threshold Erdős–Gallai regime: for $t \ge 1$ and $n \le 2t - 1$,
$\mathrm{ex}(n, t K_2) = \binom{n}{2}$. -/
theorem erdos_gallai_of_le {n t : ℕ} (ht : 1 ≤ t) (hn : n ≤ 2 * t - 1) :
    extremalNumber n (matchingGraph t) = n.choose 2 := by
  let tv : Fin 1 → ℕ := fun _ ↦ t
  rw [← cliqueGeneralizedRamseyTuranNumber_two_fin_one_eq_extremalNumber,
    ← matchingTargetFam_def tv]
  exact thm_grt_of_le (ℓ := 2) (q := 1) le_rfl (fun _ ↦ ht)
    (by rw [matchingTargetMax_fin_one, matchingTargetExcess_fin_one]; omega)

/-- **Wang et al. generalised Turán theorem (`\label{eq:h:GT}`)**: for $\ell \ge 2$, $t \ge 1$,
and $n \ge 2t - 1$, $\mathrm{ex}(n, K_\ell, t K_2) =
\max\{\varphi_{\ell,n}(2t - 1, 0), \varphi_{\ell,n}(1, t - 1)\}$. -/
theorem wang_et_al_generalized_turan {ℓ n t : ℕ} (hℓ : 2 ≤ ℓ) (ht : 1 ≤ t)
    (hn : 2 * t - 1 ≤ n) :
    generalizedExtremalNumber n (⊤ : SimpleGraph (Fin ℓ)) (matchingGraph t) =
      max (cliqueConePhi ℓ n (2 * t - 1) 0) (cliqueConePhi ℓ n 1 (t - 1)) := by
  let tv : Fin 1 → ℕ := fun _ ↦ t
  rw [← generalizedRamseyTuranNumber_fin_one_eq_generalizedExtremalNumber,
    ← cliqueGeneralizedRamseyTuranNumber_def, ← matchingTargetFam_def tv]
  have hmax : matchingTargetMax tv = t := matchingTargetMax_fin_one t
  have hexc : matchingTargetExcess tv = t - 1 := matchingTargetExcess_fin_one t
  have hmain := thm_grt_main (ℓ := ℓ) (q := 1) (n := n) hℓ le_rfl (fun _ ↦ ht)
    (by rw [hmax, hexc]; omega)
  rw [hmax, hexc, show t - 1 + 1 - t = 0 by omega, max_comm] at hmain
  exact hmain

/-- Exact Ramsey threshold for matchings: for $q \ge 1$ and $\mathbf{t} \in \mathbb{N}_+^q$,
$K_n \to \mathbf{t} K_2$ if and only if
$n \ge \|\mathbf{t}\|_\infty + \Lambda_{\mathbf{t}} + 1$. -/
theorem isEdgeRamsey_top_matchingTargetFam_iff {q n : ℕ} (hq : 1 ≤ q) {t : Fin q → ℕ}
    (ht : ∀ i, 1 ≤ t i) :
    (⊤ : SimpleGraph (Fin n)).IsEdgeRamsey (matchingTargetFam t) ↔
      matchingTargetMax t + matchingTargetExcess t + 1 ≤ n := by
  set M := matchingTargetMax t
  set Λ := matchingTargetExcess t
  constructor
  · intro hR
    by_contra hlt
    exact not_isEdgeRamsey_top_of_le hq ht (by omega) hR
  · intro hn
    have hM1 : 1 ≤ M := one_le_matchingTargetMax hq ht
    have hMΛ : M - 1 ≤ Λ := matchingTargetMax_sub_one_le_matchingTargetExcess hq t
    have hgrt := thm_grt_main (ℓ := 2) (n := M + Λ + 1) le_rfl hq ht (by omega)
    have hsparse : cliqueConePhi 2 (M + Λ + 1) 1 Λ < (M + Λ + 1).choose 2 := by
      have hphi2 : 2 * cliqueConePhi 2 (M + Λ + 1) 1 Λ = (1 + Λ) * Λ + 2 * Λ * M := by
        rw [cliqueConePhi_def, show (2 : ℕ) - 1 = 1 from rfl, Nat.choose_one_right,
          show M + Λ + 1 - 1 - Λ = M by omega, mul_add, Nat.choose_two_right,
          Nat.mul_div_cancel' (Nat.even_mul_pred_self (1 + Λ)).two_dvd,
          show 1 + Λ - 1 = Λ by omega, mul_assoc]
      have htop2 : 2 * (M + Λ + 1).choose 2 = (M + Λ + 1) * (M + Λ) := by
        rw [Nat.choose_two_right,
          Nat.mul_div_cancel' (Nat.even_mul_pred_self (M + Λ + 1)).two_dvd,
          Nat.add_sub_cancel]
      have hlt2 : 2 * cliqueConePhi 2 (M + Λ + 1) 1 Λ < 2 * (M + Λ + 1).choose 2 := by
        rw [hphi2, htop2]
        nlinarith
      omega
    have hd_eq : cliqueConePhi 2 (M + Λ + 1) (2 * M - 1) (Λ + 1 - M) =
        (M + Λ).choose 2 + (Λ + 1 - M) := by
      rw [cliqueConePhi_def, show (2 : ℕ) - 1 = 1 from rfl, Nat.choose_one_right,
        show 2 * M - 1 + (Λ + 1 - M) = M + Λ by omega,
        show M + Λ + 1 - (2 * M - 1) - (Λ + 1 - M) = 1 by omega, mul_one]
    have hdense : cliqueConePhi 2 (M + Λ + 1) (2 * M - 1) (Λ + 1 - M) <
        (M + Λ + 1).choose 2 := by
      rw [hd_eq, Nat.choose_succ_succ (M + Λ) 1, Nat.choose_one_right]
      change (M + Λ).choose 2 + (Λ + 1 - M) < M + Λ + (M + Λ).choose 2
      omega
    have hR0 : (⊤ : SimpleGraph (Fin (M + Λ + 1))).IsEdgeRamsey (matchingTargetFam t) := by
      rw [← cliqueGeneralizedRamseyTuranNumber_two_lt_choose_iff_isEdgeRamsey_top
        (not_isEdgeRamsey_bot_matchingTargetFam hq ht), hgrt]
      exact max_lt hsparse hdense
    exact (isContained_top_iff.mpr ⟨Fin.castLEEmb hn⟩).isEdgeRamsey hR0

/-- **Cockayne–Lorimer theorem**: for $q \ge 1$ and $\mathbf{t} \in \mathbb{N}_+^q$,
$R(t_1 K_2, \dots, t_q K_2) = \|\mathbf{t}\|_\infty + \Lambda_{\mathbf{t}} + 1$. -/
theorem cockayne_lorimer_ramsey {q : ℕ} (hq : 1 ≤ q) {t : Fin q → ℕ} (ht : ∀ i, 1 ≤ t i) :
    SimpleGraph.edgeRamseyNumber (matchingTargetFam t) =
      matchingTargetMax t + matchingTargetExcess t + 1 := by
  refine le_antisymm ?_ ?_
  · exact edgeRamseyNumber_le_iff.mpr ((isEdgeRamsey_top_matchingTargetFam_iff hq ht).mpr le_rfl)
  · exact (isEdgeRamsey_top_matchingTargetFam_iff hq ht).mp
      (isEdgeRamsey_top_edgeRamseyNumber (matchingTargetFam t))

/-- **Omidi–Raeisi Ramsey–Turán theorem (`\label{eq:h:RT}`)**: for $q \ge 1$,
$\mathbf{t} \in \mathbb{N}_+^q$, and $n \ge \|\mathbf{t}\|_\infty + \Lambda_{\mathbf{t}}$,
$\mathbf{RT}(n; \mathbf{t} K_2, n + 1) =
\max\{\varphi_{2,n}(1, \Lambda_{\mathbf{t}}),
\varphi_{2,n}(2\|\mathbf{t}\|_\infty - 1, \Lambda_{\mathbf{t}} - \|\mathbf{t}\|_\infty + 1)\}$. -/
theorem omidi_raeisi_ramsey_turan {q n : ℕ} (hq : 1 ≤ q) {t : Fin q → ℕ}
    (ht : ∀ i, 1 ≤ t i) (hn : matchingTargetMax t + matchingTargetExcess t ≤ n) :
    ramseyTuranNumber n (matchingTargetFam t) (n + 1) =
      max (cliqueConePhi 2 n 1 (matchingTargetExcess t))
        (cliqueConePhi 2 n (2 * matchingTargetMax t - 1)
          (matchingTargetExcess t + 1 - matchingTargetMax t)) := by
  rw [← cliqueGeneralizedRamseyTuranNumber_two_eq_ramseyTuranNumber]
  exact thm_grt_main le_rfl hq ht hn

/-! ### 3. Section 5: Inverse Problem (`thm:l=2:asymp`) -/

/-- Finite quantitative form of Theorem 5.1: every finite graph $G$ on $n$ vertices with at least
$\alpha \binom{n}{2}$ edges ($\alpha \in [0, 1]$) satisfies
$\nu_q(G) \ge \min\{\mathfrak{s}_q(\alpha), \mathfrak{d}_q(\alpha)\} n - (\sqrt{n} + 1)$. -/
theorem thm_l2_finite {q : ℕ} (hq : 1 ≤ q) {V : Type*} [Fintype V] (G : SimpleGraph V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hedge : α * ((Fintype.card V).choose 2 : ℝ) ≤
      (G.copyCount (⊤ : SimpleGraph (Fin 2)) : ℝ)) :
    min (sparseAsymp q α) (denseAsymp q α) * (Fintype.card V : ℝ) -
      (Real.sqrt (Fintype.card V : ℝ) + 1) ≤ (guaranteedMonoMatching q G : ℝ) := by
  set n := Fintype.card V
  set k := guaranteedMonoMatching q G
  let t : Fin q → ℕ := fun _ ↦ k + 1
  have ht : ∀ i : Fin q, 1 ≤ t i := fun _ ↦ Nat.le_add_left 1 k
  have hmax : matchingTargetMax t = k + 1 := matchingTargetMax_const hq (k + 1)
  have hexc : matchingTargetExcess t = q * k := by
    simp [t, matchingTargetExcess_const]
  refine asymp_lower_bound_of_phi_two_bound hq hα0 hα1 ?_
  by_cases hcond : (q + 1) * (k + 1) ≤ n + q
  · right
    by_cases h2n : 2 ≤ n
    · have hqk_eq : (q + 1) * (k + 1) = q * k + k + q + 1 := by ring
      have hmul_le : matchingTargetMax t + matchingTargetExcess t ≤ n := by
        rw [hmax, hexc]
        omega
      have hG_notR : ¬ G.IsEdgeRamsey (matchingTargetFam t) := by
        simpa only [matchingTargetFam_def] using
          not_isEdgeRamsey_guaranteedMonoMatching_add_one hq G
      have hcnt : G.copyCount (⊤ : SimpleGraph (Fin 2)) ≤
          cliqueGeneralizedRamseyTuranNumber 2 n (matchingTargetFam t) := by
        rw [cliqueGeneralizedRamseyTuranNumber_def]
        exact copyCount_le_generalizedRamseyTuranNumber rfl hG_notR
      have hqk_sub : (q - 1) * k + k = q * k := by
        rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hq)]
      have hgrt := thm_grt_main (ℓ := 2) (n := n) le_rfl hq ht hmul_le
      rw [hmax, hexc, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
        show q * k + 1 - (k + 1) = (q - 1) * k by omega] at hgrt
      exact hedge.trans (by exact_mod_cast hcnt.trans_eq hgrt)
    · have hn_lt : n < 2 := by omega
      rw [Nat.choose_eq_zero_of_lt hn_lt, Nat.cast_zero, mul_zero]
      exact_mod_cast Nat.zero_le _
  · exact Or.inl hcond

/-- `SimpleGraph (Fin n)` edge-cardinality variant of `thm_l2_finite`. -/
theorem thm_l2_finite_fin {q n : ℕ} (hq : 1 ≤ q) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hedge : α * (n.choose 2 : ℝ) ≤ (G.edgeFinset.card : ℝ)) :
    min (sparseAsymp q α) (denseAsymp q α) * (n : ℝ) - (Real.sqrt (n : ℝ) + 1) ≤
      (guaranteedMonoMatching q G : ℝ) := by
  rw [← copyCount_top_fin_two G] at hedge
  simpa only [Fintype.card_fin] using
    thm_l2_finite hq G hα0 hα1 (by simpa only [Fintype.card_fin] using hedge)

/-- **Theorem 5.1 (`\label{thm:l=2:asymp}`)**: asymptotic inverse theorem for $\ell = 2$.
For $q \ge 1$ and $\alpha \in [0, 1]$, there is an $o(n)$ error function such that every
$n$-vertex graph $G$ with at least $\alpha \binom{n}{2}$ edges satisfies
$\nu_q(G) \ge \min\{\mathfrak{s}_q(\alpha), \mathfrak{d}_q(\alpha)\} n - \mathrm{err}(n)$. -/
theorem thm_l2_asymp {q : ℕ} (hq : 1 ≤ q) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ err : ℕ → ℝ, err =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {n : ℕ} {V : Type*} [Fintype V] (G : SimpleGraph V),
        Fintype.card V = n →
        α * (n.choose 2 : ℝ) ≤ (G.copyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) →
        min (sparseAsymp q α) (denseAsymp q α) * (n : ℝ) - err n ≤
          (guaranteedMonoMatching q G : ℝ) := by
  refine ⟨fun n : ℕ ↦ Real.sqrt (n : ℝ) + 1, isLittleO_sqrt_add_one_natCast, ?_⟩
  intro n V _ G hcard hedge
  subst hcard
  exact thm_l2_finite hq G hα0 hα1 hedge

/-! ### 4. Concrete Joint Non-Vacuity Witness -/

/-- Concrete joint non-vacuity witness for Theorem 1.2 and Cockayne–Lorimer at $q = 2$,
$\mathbf{t} = (2, 3)$, $\ell = 3$: $R(2 K_2, 3 K_2) = 7$, the dense construction strictly wins at
$n = 8$ ($\mathbf{GRT}_3 = 20 > 16$), and the sparse construction strictly wins at $n = 10$
($\mathbf{GRT}_3 = 22 > 20$). -/
theorem witness_grt_two_three_dense_and_sparse :
    let t : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 3
    matchingTargetMax t = 3 ∧
      matchingTargetExcess t = 3 ∧
      SimpleGraph.edgeRamseyNumber (matchingTargetFam t) = 7 ∧
      cliqueConePhi 3 8 1 3 < cliqueConePhi 3 8 5 1 ∧
      cliqueGeneralizedRamseyTuranNumber 3 8 (matchingTargetFam t) = 20 ∧
      cliqueConePhi 3 10 5 1 < cliqueConePhi 3 10 1 3 ∧
      cliqueGeneralizedRamseyTuranNumber 3 10 (matchingTargetFam t) = 22 := by
  dsimp only
  set t : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 3
  have ht : ∀ i : Fin 2, 1 ≤ t i := fun i ↦ by fin_cases i <;> decide
  have hmax : matchingTargetMax t = 3 := by
    rw [matchingTargetMax_def, Fin.univ_succ]
    decide
  have hexc : matchingTargetExcess t = 3 := by
    rw [matchingTargetExcess_def, Fin.sum_univ_two]
    decide
  have hram : SimpleGraph.edgeRamseyNumber (matchingTargetFam t) = 7 := by
    rw [cockayne_lorimer_ramsey (by decide) ht, hmax, hexc]
  have hphi_8_s : cliqueConePhi 3 8 1 3 = 16 := by
    rw [cliqueConePhi_def]; decide
  have hphi_8_d : cliqueConePhi 3 8 5 1 = 20 := by
    rw [cliqueConePhi_def]; decide
  have hphi_10_s : cliqueConePhi 3 10 1 3 = 22 := by
    rw [cliqueConePhi_def]; decide
  have hphi_10_d : cliqueConePhi 3 10 5 1 = 20 := by
    rw [cliqueConePhi_def]; decide
  have hgrt_8 : cliqueGeneralizedRamseyTuranNumber 3 8 (matchingTargetFam t) = 20 := by
    rw [thm_grt_main (by decide) (by decide) ht (by omega),
      hmax, hexc, show 2 * 3 - 1 = 5 by omega, show 3 + 1 - 3 = 1 by omega,
      hphi_8_s, hphi_8_d]
    decide
  have hgrt_10 : cliqueGeneralizedRamseyTuranNumber 3 10 (matchingTargetFam t) = 22 := by
    rw [thm_grt_main (by decide) (by decide) ht (by omega),
      hmax, hexc, show 2 * 3 - 1 = 5 by omega, show 3 + 1 - 3 = 1 by omega,
      hphi_10_s, hphi_10_d]
    decide
  exact ⟨hmax, hexc, hram, by omega, hgrt_8, by omega, hgrt_10⟩

end Papers.arxiv_2509_10679
