module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Samanta, Deepshikha, "Spectral
   properties of distance Laplacian matrices of complex unit gain graphs", arXiv:2507.21345 (v1),
   https://arxiv.org/abs/2507.21345. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.WienerIndex
public import PaperLib.LinearAlgebra.Matrix.Wielandt
public import Papers.arxiv_2507_21345.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectral Bounds and Switching Co-Spectrality for Gain Distance Laplacians (`arXiv:2507.21345v1`)

This module formalizes the spectral-radius bounds, switching cospectrality, equality rigidity
characterizations, and signed-graph specializations from Section 4 of `arXiv:2507.21345v1`
(*"Spectral properties of distance Laplacian matrices of complex unit gain graphs"* by Aniruddha
Samanta and Deepshikha):

1. **Wiener ("Winner") index lower bound**: ordered-pair and unordered-pair formulas connecting
   `SimpleGraph.wienerIndex` ($W(G)$) to $\sum_{i > j} d(v_i, v_j)$, the lower bounds
   $\rho(\mathcal{DL}^{\max}_<(\Phi)) \ge \frac{2W(G)}{n - 1}$ and
   $\rho(\mathcal{DL}^{\min}_<(\Phi)) \ge \frac{2W(G)}{n - 1}$ for connected graphs with at least
   one edge, exact evaluation $\rho(\mathcal{DL}(K_n, 1)) = n$ for $n \ge 2$, and sharpness of the
   lower bound at $(K_n, 1)$ (together with explicit $n \ge 2$ disproof of the printed $n - 1$
   expression).
2. **Co-spectrality under distance compatibility**: if $\Phi$ is connected and distance compatible
   and $\Phi \sim \Psi$, then $\Psi$ is distance compatible and $\mathcal{DL}(\Phi)$ and
   $\mathcal{DL}(\Psi)$ have identical characteristic polynomial, spectrum, and spectral radius
   (along with the corresponding cospectrality for $\mathcal{DQ}(\Phi)$ and $\mathcal{DQ}(\Psi)$).
3. **Upper bounds and rigidity characterizations**: completeness of connected distance-compatible
   gain graphs whose associated complete gain graph $K^{\mathcal{D}}(\Phi)$ is anti-balanced
   (`IsDistanceCompatible.eq_top_of_isAntiBalanced_maxCompleteUnitGain`), together with
   $\rho(\mathcal{DL}(\Phi)) \le \rho(\mathcal{DQ}(G))$ and
   $\rho(\mathcal{DL}(\Phi)) \le 2 \max_{v \in V(G)} \mathrm{Tr}(v)$, each with equality if and
   only if $\Phi \sim (K_n, -1)$ (`G = ⊤ ∧ φ.IsSwitchingEquiv (-1)` / `G = ⊤ ∧ φ.IsAntiBalanced`).
4. **Signed graph specializations**: explicit specializations of the Wiener lower bound, the
   distance signless Laplacian upper bound and equality characterization, and the maximum
   transmission upper bound and equality characterization to `ℤˣ`-valued signed graphs via
   `SimpleGraph.UnitGain.ofEdgeLabeling`.

## Main declarations

* `Papers.arxiv_2507_21345.wienerIndex_eq_sum_gt`, `wienerIndex_eq_sum_sym2`,
  `two_mul_wienerIndex_top`,
  `toReal_spectralRadius_gainDistLapMax_ge_wiener`,
  `toReal_spectralRadius_gainDistLapMin_ge_wiener`,
  `toReal_spectralRadius_gainDistLapMax_one_top`,
  `toReal_spectralRadius_gainDistLapMin_one_top`,
  `wiener_lower_bound_sharp_max`, `wiener_lower_bound_sharp_min`,
  `toReal_spectralRadius_gainDistLapMax_one_top_ne_card_sub_one`,
  `errata_th5_1_sharpness_val_fin_three`.
* `Papers.arxiv_2507_21345.IsDistanceCompatible.spectral_eq_of_isSwitchingEquiv_max`,
  `IsDistanceCompatible.spectral_eq_of_isSwitchingEquiv_min`,
  `IsDistanceCompatible.signlessLap_spectral_eq_of_isSwitchingEquiv_max`.
* `Papers.arxiv_2507_21345.IsDistanceCompatible.eq_top_of_isAntiBalanced_maxCompleteUnitGain`,
  `toReal_spectralRadius_gainDistLapMax_le_distSignlessLapSpectralRadius`,
  `toReal_spectralRadius_gainDistLapMin_le_distSignlessLapSpectralRadius`,
  `toReal_spectralRadius_gainDistLapMax_eq_distSignlessLapSpectralRadius_iff`,
  `toReal_spectralRadius_gainDistLapMax_eq_distSignlessLapSpectralRadius_iff_isSwitchingEquiv`,
  `distSignlessLapSpectralRadius_le_two_mul_maxTransmission`,
  `toReal_spectralRadius_gainDistLapMax_le_two_mul_maxTransmission`,
  `toReal_spectralRadius_gainDistLapMin_le_two_mul_maxTransmission`,
  `toReal_spectralRadius_gainDistLapMax_eq_two_mul_maxTransmission_iff`,
  `toReal_spectralRadius_gainDistLapMax_eq_two_mul_maxTransmission_iff_isSwitchingEquiv`.
* `Papers.arxiv_2507_21345.isAntiBalanced_ofEdgeLabeling_iff_exists_units_potential`,
  `signed_wiener_lower_bound_max`, `signed_wiener_lower_bound_min`,
  `signed_distSignlessLap_upper_bound_max`, `signed_distSignlessLap_upper_bound_min`,
  `signed_distSignlessLap_upper_bound_eq_iff_max`,
  `signed_maxTransmission_upper_bound_max`, `signed_maxTransmission_upper_bound_min`,
  `signed_maxTransmission_upper_bound_eq_iff_max`.

## Source correspondence

Corresponds to `Gain_Distance_Laplacian__21-06-2022_.tex`
(`arXiv:2507.21345v1`), Section 4 (lines 261–293 and 328–386; `\label{ex4.1}` on lines 295–326 is
formalized in `Papers.arxiv_2507_21345.Example41`):
* `\label{th5.1}`: `toReal_spectralRadius_gainDistLapMax_ge_wiener`,
  `toReal_spectralRadius_gainDistLapMin_ge_wiener`, `wiener_lower_bound_sharp_max`,
  `wiener_lower_bound_sharp_min`.
* `\label{th4.8}`: `IsDistanceCompatible.spectral_eq_of_isSwitchingEquiv_max`,
  `IsDistanceCompatible.spectral_eq_of_isSwitchingEquiv_min`.
* `\label{th4.9}`:
  `toReal_spectralRadius_gainDistLapMax_le_distSignlessLapSpectralRadius`,
  `toReal_spectralRadius_gainDistLapMin_le_distSignlessLapSpectralRadius`,
  `toReal_spectralRadius_gainDistLapMax_eq_distSignlessLapSpectralRadius_iff`,
  `toReal_spectralRadius_gainDistLapMax_eq_distSignlessLapSpectralRadius_iff_isSwitchingEquiv`.
* `Claim` (lines 364–365): `IsDistanceCompatible.eq_top_of_isAntiBalanced_maxCompleteUnitGain`.
* `\label{th5.4}`:
  `toReal_spectralRadius_gainDistLapMax_le_two_mul_maxTransmission`,
  `toReal_spectralRadius_gainDistLapMin_le_two_mul_maxTransmission`,
  `toReal_spectralRadius_gainDistLapMax_eq_two_mul_maxTransmission_iff`,
  `toReal_spectralRadius_gainDistLapMax_eq_two_mul_maxTransmission_iff_isSwitchingEquiv`.
* Unlabelled remark (lines 384–386): `signed_wiener_lower_bound_max`,
  `signed_wiener_lower_bound_min`, `signed_distSignlessLap_upper_bound_max`,
  `signed_distSignlessLap_upper_bound_min`, `signed_distSignlessLap_upper_bound_eq_iff_max`,
  `signed_maxTransmission_upper_bound_max`, `signed_maxTransmission_upper_bound_min`,
  `signed_maxTransmission_upper_bound_eq_iff_max`.

## Formalization Notes

* In the sharpness calculation for `\label{th5.1}` (line 291), the source writes
  $\rho(\mathcal{DL}^{\max}_{<}(K_n, 1)) = n - 1 = \frac{2W(n)}{n - 1}$, whereas
  $\mathcal{DL}^{\max}_{<}(K_n, 1) = n I - J_n$ has nonzero eigenvalue $n$ (of multiplicity
  $n - 1$) and zero eigenvalue $0$ (of multiplicity $1$), while $2 W(K_n) = n(n - 1)$, so both the
  spectral radius and the lower bound equal $n$ rather than $n - 1$ for every $n \ge 2$
  (`toReal_spectralRadius_gainDistLapMax_one_top`, `wiener_lower_bound_sharp_max`,
  `toReal_spectralRadius_gainDistLapMax_one_top_ne_card_sub_one`,
  `errata_th5_1_sharpness_val_fin_three`).
-/

@[expose] public section

open Finset Function
open scoped ComplexConjugate ComplexOrder Matrix NNReal ENNReal

namespace Papers.arxiv_2507_21345

/-! ### 1. Wiener ("Winner") Index Identities and Lower Bound -/

section WienerFormulas

variable {V : Type*} [Fintype V]

private lemma two_mul_sum_gt_eq_sum_transmission [LinearOrder V] (G : SimpleGraph V) :
    2 * (∑ j : V, ∑ i : V, if j < i then G.dist i j else 0) = ∑ v : V, G.transmission v := by
  have hsplit : ∀ u v : V,
      G.dist u v = (if u < v then G.dist v u else 0) + (if v < u then G.dist u v else 0) := by
    intro u v
    rcases lt_trichotomy u v with huv | rfl | hvu
    · simp [huv, huv.not_gt, G.dist_comm]
    · simp
    · simp [hvu, hvu.not_gt]
  have hsum : ∑ v : V, G.transmission v = ∑ u : V, ∑ v : V, G.dist u v :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsum]
  calc 2 * ∑ j : V, ∑ i : V, (if j < i then G.dist i j else 0)
      = (∑ j : V, ∑ i : V, if j < i then G.dist i j else 0) +
          (∑ u : V, ∑ v : V, if u < v then G.dist v u else 0) := two_mul _
    _ = (∑ u : V, ∑ v : V, if v < u then G.dist u v else 0) +
          (∑ u : V, ∑ v : V, if u < v then G.dist v u else 0) := by
        congr 1; rw [Finset.sum_comm]
    _ = ∑ u : V, ∑ v : V,
          ((if u < v then G.dist v u else 0) + (if v < u then G.dist u v else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ add_comm _ _
    _ = ∑ u : V, ∑ v : V, G.dist u v :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ (hsplit u v).symm

/-- Ordered-pair formula `G.wienerIndex = ∑ j, ∑ i, if j < i then d(i, j) else 0` matching the
definition $W(G) := \sum_{i > j} d(v_i, v_j)$ in the source paper. -/
theorem wienerIndex_eq_sum_gt [LinearOrder V] (G : SimpleGraph V) :
    G.wienerIndex = ∑ j : V, ∑ i : V, if j < i then G.dist i j else 0 := by
  have h := two_mul_sum_gt_eq_sum_transmission G
  rw [← G.two_mul_wienerIndex] at h
  omega

/-- Unordered-pair formula `G.wienerIndex = ∑ e : Sym2 V, e.lift ⟨G.dist, ...⟩`. -/
theorem wienerIndex_eq_sum_sym2 (G : SimpleGraph V) :
    G.wienerIndex = ∑ e : Sym2 V, e.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ := by
  classical
  let f : Sym2 V → ℕ := Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩
  have hdiag : ∀ e : Sym2 V, e.IsDiag → f e = 0 := fun e he ↦ by
    induction e using Sym2.ind with
    | _ u v => obtain rfl := Sym2.mk_isDiag_iff.mp he; simp [f]
  have h2sum : 2 * ∑ e : Sym2 V, f e = ∑ u : V, ∑ v : V, G.dist u v := by
    have hfilt : ∑ e : Sym2 V, f e =
        ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag), f e :=
      (Finset.sum_filter_of_ne (s := Finset.univ) (p := fun e : Sym2 V ↦ ¬ e.IsDiag)
        fun e _ hne h ↦ hne (hdiag e h)).symm
    rw [hfilt, Finset.mul_sum, ← Fintype.sum_prod_type', ← Finset.univ_product_univ,
      ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _)]
    have hdiag0 : ∑ p ∈ (Finset.univ : Finset V).diag, G.dist p.1 p.2 = 0 :=
      Finset.sum_eq_zero fun p h ↦ by simp [(Finset.mem_diag.mp h).2]
    rw [hdiag0, zero_add]
    have hmaps : ∀ p ∈ (Finset.univ : Finset V).offDiag,
        s(p.1, p.2) ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag) := fun p hp ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_isDiag_mk_of_mem_offDiag hp⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      have hne : a ≠ b := Sym2.mk_isDiag_iff.not.mp (Finset.mem_filter.mp he).2
      have hfib : (Finset.univ : Finset V).offDiag.filter (fun p ↦ s(p.1, p.2) = s(a, b)) =
          {(a, b), (b, a)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        exact ⟨And.right, fun h ↦
          ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hne, hne.symm], h⟩⟩
      rw [hfib, Finset.sum_pair (by simp [hne])]
      simp [f, two_mul, G.dist_comm]
  have h2 : 2 * G.wienerIndex = ∑ u : V, ∑ v : V, G.dist u v :=
    G.two_mul_wienerIndex.trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
  exact Nat.mul_left_cancel Nat.two_pos (h2.trans h2sum.symm)

/-- Twice the Wiener index of the complete graph `K_n` equals `n * (n - 1)`. -/
theorem two_mul_wienerIndex_top :
    2 * (⊤ : SimpleGraph V).wienerIndex = Fintype.card V * (Fintype.card V - 1) := by
  rw [SimpleGraph.two_mul_wienerIndex]
  simp [SimpleGraph.transmission_top]

end WienerFormulas

section WienerLowerBound

private lemma nontrivial_of_ne_bot {V : Type*} {G : SimpleGraph V} (hne : G ≠ ⊥) :
    Nontrivial V := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  apply hne; ext u v; simp [Subsingleton.elim u v]

private lemma spectralRadius_ge_wiener_of_posSemidef {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hne : G ≠ ⊥) (H : Matrix V V ℂ) (hH : H.PosSemidef)
    (hdiag : ∀ v : V, (H v v).re = (G.transmission v : ℝ))
    (hcol : ∀ u v : V, u ≠ v → ‖H u v‖ = (G.dist u v : ℝ)) :
    (2 * (G.wienerIndex : ℝ)) / ((Fintype.card V : ℝ) - 1) ≤ (spectralRadius ℂ H).toReal := by
  classical
  have : Nonempty V := hG.nonempty
  have : Nontrivial V := nontrivial_of_ne_bot hne
  have hcard_gt : 1 < Fintype.card V := Fintype.one_lt_card
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard_gt
    linarith
  obtain ⟨v₀, hv₀⟩ := G.exists_transmission_eq_maxTransmission
  have hT_pos : (0 : ℝ) < (G.transmission v₀ : ℝ) :=
    Nat.cast_pos.mpr (hG.transmission_pos v₀)
  have hW_le : 2 * (G.wienerIndex : ℝ) ≤ (Fintype.card V : ℝ) * (G.transmission v₀ : ℝ) := by
    have hnat : 2 * G.wienerIndex ≤ Fintype.card V * G.transmission v₀ := by
      rw [G.two_mul_wienerIndex, hv₀]
      calc ∑ v : V, G.transmission v
          ≤ ∑ _v : V, G.maxTransmission :=
            Finset.sum_le_sum fun v _ ↦ G.transmission_le_maxTransmission v
        _ = Fintype.card V * G.maxTransmission := by simp
    exact_mod_cast hnat
  have hpsd := hH.sum_sq_norm_le_spectralRadius_mul_re_diag v₀
  rw [hdiag v₀] at hpsd
  have hsplit : ∑ u : V, ‖H u v₀‖ ^ 2 =
      ‖H v₀ v₀‖ ^ 2 + ∑ u ∈ Finset.univ.erase v₀, ‖H u v₀‖ ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun u ↦ ‖H u v₀‖ ^ 2) (Finset.mem_univ v₀)).symm
  have hdiag_sq : (G.transmission v₀ : ℝ) ^ 2 ≤ ‖H v₀ v₀‖ ^ 2 := by
    have hre : (G.transmission v₀ : ℝ) ≤ ‖H v₀ v₀‖ := by
      rw [← hdiag v₀]; exact Complex.re_le_norm (H v₀ v₀)
    nlinarith [hT_pos]
  have hcs :
      (G.transmission v₀ : ℝ) ^ 2 ≤
        ((Fintype.card V : ℝ) - 1) * ∑ u ∈ Finset.univ.erase v₀, ‖H u v₀‖ ^ 2 := by
    have hsum_er : ∑ u ∈ Finset.univ.erase v₀, ‖H u v₀‖ = (G.transmission v₀ : ℝ) := by
      calc ∑ u ∈ Finset.univ.erase v₀, ‖H u v₀‖
          = ∑ u ∈ Finset.univ.erase v₀, (G.dist v₀ u : ℝ) :=
            Finset.sum_congr rfl fun u hu ↦ by
              rw [hcol u v₀ (Finset.mem_erase.mp hu).1, G.dist_comm]
        _ = ∑ u : V, (G.dist v₀ u : ℝ) :=
            Finset.sum_subset (Finset.erase_subset _ _) fun u _ hu ↦ by
              have huv : u = v₀ := by
                by_contra hne_u; exact hu (Finset.mem_erase.mpr ⟨hne_u, Finset.mem_univ u⟩)
              subst huv; simp
        _ = (G.transmission v₀ : ℝ) := by rw [SimpleGraph.transmission_def, Nat.cast_sum]
    have hcard_er : ((Finset.univ.erase v₀).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase v₀) (f := fun u ↦ ‖H u v₀‖)
    rwa [hsum_er, hcard_er] at hsq
  have hcomb :
      (Fintype.card V : ℝ) * (G.transmission v₀ : ℝ) ^ 2 ≤
        ((Fintype.card V : ℝ) - 1) *
          ((spectralRadius ℂ H).toReal * (G.transmission v₀ : ℝ)) := by
    have h2 :
        ((Fintype.card V : ℝ) - 1) * (G.transmission v₀ : ℝ) ^ 2 +
            (G.transmission v₀ : ℝ) ^ 2 ≤
          ((Fintype.card V : ℝ) - 1) *
            (‖H v₀ v₀‖ ^ 2 + ∑ u ∈ Finset.univ.erase v₀, ‖H u v₀‖ ^ 2) := by
      rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_left hdiag_sq hn1_pos.le) hcs
    have h3 :
        ((Fintype.card V : ℝ) - 1) *
            (‖H v₀ v₀‖ ^ 2 + ∑ u ∈ Finset.univ.erase v₀, ‖H u v₀‖ ^ 2) ≤
          ((Fintype.card V : ℝ) - 1) *
            ((spectralRadius ℂ H).toReal * (G.transmission v₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left (hsplit ▸ hpsd) hn1_pos.le
    linarith
  have hstep :
      (Fintype.card V : ℝ) * (G.transmission v₀ : ℝ) ≤
        ((Fintype.card V : ℝ) - 1) * (spectralRadius ℂ H).toReal :=
    le_of_mul_le_mul_right (by linarith) hT_pos
  exact (div_le_iff₀ hn1_pos).mpr (by linarith)

/-- **Wiener lower bound for `gainDistLapMax`**: for any connected complex unit gain graph `(G, φ)`
with at least one edge and any vertex ordering `<`,
`2 * G.wienerIndex / (n - 1) ≤ (spectralRadius ℂ (gainDistLapMax φ)).toReal`. -/
theorem toReal_spectralRadius_gainDistLapMax_ge_wiener {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] {G : SimpleGraph V} (hG : G.Connected) (hne : G ≠ ⊥) (φ : G.UnitGain) :
    (2 * (G.wienerIndex : ℝ)) / ((Fintype.card V : ℝ) - 1) ≤
      (spectralRadius ℂ (gainDistLapMax φ)).toReal := by
  have hpsd : (gainDistLapMax φ).PosSemidef := by
    rw [gainDistLapMax_eq_weightedLapMatrix]
    exact (maxCompleteUnitGain φ).posSemidef_weightedLapMatrix fun e he ↦
      (distWeight_pos_of_connected hG e he).le
  refine spectralRadius_ge_wiener_of_posSemidef hG hne (gainDistLapMax φ) hpsd
    (fun v ↦ by simp) (fun u v huv ↦ (norm_gainDistLapMax_eq_distSignlessLapMatrix φ u v).trans
      (by simp [SimpleGraph.distSignlessLapMatrix_apply_ne G ℝ huv]))

/-- **Wiener lower bound for `gainDistLapMin`**: for any connected complex unit gain graph `(G, φ)`
with at least one edge and any vertex ordering `<`,
`2 * G.wienerIndex / (n - 1) ≤ (spectralRadius ℂ (gainDistLapMin φ)).toReal`. -/
theorem toReal_spectralRadius_gainDistLapMin_ge_wiener {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] {G : SimpleGraph V} (hG : G.Connected) (hne : G ≠ ⊥) (φ : G.UnitGain) :
    (2 * (G.wienerIndex : ℝ)) / ((Fintype.card V : ℝ) - 1) ≤
      (spectralRadius ℂ (gainDistLapMin φ)).toReal := by
  have hpsd : (gainDistLapMin φ).PosSemidef := by
    rw [gainDistLapMin_eq_weightedLapMatrix]
    exact (minCompleteUnitGain φ).posSemidef_weightedLapMatrix fun e he ↦
      (distWeight_pos_of_connected hG e he).le
  refine spectralRadius_ge_wiener_of_posSemidef hG hne (gainDistLapMin φ) hpsd
    (fun v ↦ by simp) (fun u v huv ↦ (norm_gainDistLapMin_eq_distSignlessLapMatrix φ u v).trans
      (by simp [SimpleGraph.distSignlessLapMatrix_apply_ne G ℝ huv]))

/-- The distance Laplacian matrix of the complete graph `K_n` on `[Nontrivial V]` has spectral
radius `n = Fintype.card V`. -/
theorem toReal_spectralRadius_distLapMatrix_top {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] :
    (spectralRadius ℂ ((⊤ : SimpleGraph V).distLapMatrix ℂ)).toReal = (Fintype.card V : ℝ) := by
  let L : Matrix V V ℂ := (⊤ : SimpleGraph V).distLapMatrix ℂ
  have hmulVec : ∀ x : V → ℂ, ∀ v : V,
      (L *ᵥ x) v = (Fintype.card V : ℂ) * x v - ∑ u : V, x u := fun x v ↦ by
    rw [SimpleGraph.distLapMatrix_mulVec_apply]
    have hsum : ∑ u : V, ((⊤ : SimpleGraph V).dist u v : ℂ) * (x v - x u) =
        ∑ u : V, (x v - x u) := Finset.sum_congr rfl fun u _ ↦ by
      by_cases huv : u = v
      · subst huv; simp
      · simp [SimpleGraph.dist_top_of_ne huv]
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  let x₀ : V → ℂ := Pi.single v₀ (1 : ℂ) - Pi.single v₁ (1 : ℂ)
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by have hv := congrFun h0 v₀; simp [x₀, hne] at hv
  have hx₀_sum : ∑ u : V, x₀ u = 0 := by simp [x₀, Finset.sum_sub_distrib]
  have hx₀_eig : L *ᵥ x₀ = (Fintype.card V : ℂ) • x₀ := by
    ext v; rw [hmulVec, hx₀_sum, sub_zero, Pi.smul_apply, smul_eq_mul]
  have hmem : (Fintype.card V : ℂ) ∈ spectrum ℂ L :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨x₀, hx₀_ne, hx₀_eig⟩
  have hsub_spec : ∀ μ ∈ spectrum ℂ L, μ = 0 ∨ μ = (Fintype.card V : ℂ) := by
    intro μ hμ
    obtain ⟨x, hx_ne, hLx⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    have hcoord : ∀ v : V, ((Fintype.card V : ℂ) - μ) * x v = ∑ u : V, x u := fun v ↦ by
      have hv := congrFun hLx v; rw [hmulVec, Pi.smul_apply, smul_eq_mul] at hv
      linear_combination hv
    by_cases hsum0 : ∑ u : V, x u = 0
    · right; obtain ⟨v, hv⟩ := Function.ne_iff.mp hx_ne
      have h0 : ((Fintype.card V : ℂ) - μ) * x v = 0 := by rw [hcoord v, hsum0]
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hv)).symm
    · left
      have htot' : ((Fintype.card V : ℂ) - μ) * ∑ v : V, x v =
          (Fintype.card V : ℂ) * ∑ u : V, x u := by
        calc ((Fintype.card V : ℂ) - μ) * ∑ v : V, x v
            = ∑ v : V, ((Fintype.card V : ℂ) - μ) * x v := Finset.mul_sum _ _ _
          _ = ∑ _v : V, ∑ u : V, x u := Finset.sum_congr rfl fun v _ ↦ hcoord v
          _ = (Fintype.card V : ℂ) * ∑ u : V, x u := by simp
      have heq : (Fintype.card V : ℂ) - μ = (Fintype.card V : ℂ) :=
        mul_right_cancel₀ hsum0 htot'
      linear_combination -heq
  have hle : spectralRadius ℂ L ≤ ENNReal.ofReal (Fintype.card V : ℝ) := by
    rw [spectralRadius_eq_of_unital]; refine iSup₂_le fun μ hμ ↦ ?_
    rcases hsub_spec μ hμ with rfl | rfl
    · simp
    · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_natCast]
  have hge : ENNReal.ofReal (Fintype.card V : ℝ) ≤ spectralRadius ℂ L := by
    rw [spectralRadius_eq_of_unital]; refine le_iSup₂_of_le (Fintype.card V : ℂ) hmem ?_
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_natCast]
  rw [show ((⊤ : SimpleGraph V).distLapMatrix ℂ) = L from rfl, le_antisymm hle hge,
    ENNReal.toReal_ofReal (Nat.cast_nonneg _)]

/-- Exact spectral radius of `gainDistLapMax` for `(K_n, 1)` on `[Nontrivial V]`: equals `n`. -/
theorem toReal_spectralRadius_gainDistLapMax_one_top {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] [Nontrivial V] :
    (spectralRadius ℂ (gainDistLapMax (1 : (⊤ : SimpleGraph V).UnitGain))).toReal =
      (Fintype.card V : ℝ) := by
  rw [gainDistLapMax_one_eq_distLapMatrix SimpleGraph.connected_top]
  exact toReal_spectralRadius_distLapMatrix_top

/-- Exact spectral radius of `gainDistLapMin` for `(K_n, 1)` on `[Nontrivial V]`: equals `n`. -/
theorem toReal_spectralRadius_gainDistLapMin_one_top {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] [Nontrivial V] :
    (spectralRadius ℂ (gainDistLapMin (1 : (⊤ : SimpleGraph V).UnitGain))).toReal =
      (Fintype.card V : ℝ) := by
  rw [gainDistLapMin_one_eq_distLapMatrix SimpleGraph.connected_top]
  exact toReal_spectralRadius_distLapMatrix_top

/-- **Sharpness of the Wiener lower bound (`gainDistLapMax`)** at `(K_n, 1)` on `[Nontrivial V]`:
equality holds with common value `n = Fintype.card V`. -/
theorem wiener_lower_bound_sharp_max {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    [Nontrivial V] :
    (spectralRadius ℂ (gainDistLapMax (1 : (⊤ : SimpleGraph V).UnitGain))).toReal =
      (2 * ((⊤ : SimpleGraph V).wienerIndex : ℝ)) / ((Fintype.card V : ℝ) - 1) := by
  have hn1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.one_lt_card
    linarith
  have h2W : (2 * ((⊤ : SimpleGraph V).wienerIndex : ℝ)) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have hcast := congrArg (Nat.cast (R := ℝ)) (two_mul_wienerIndex_top (V := V))
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub Fintype.card_pos,
      Nat.cast_one] at hcast
    exact hcast
  rw [toReal_spectralRadius_gainDistLapMax_one_top, h2W, mul_div_cancel_right₀ _ hn1]

/-- **Sharpness of the Wiener lower bound (`gainDistLapMin`)** at `(K_n, 1)` on `[Nontrivial V]`. -/
theorem wiener_lower_bound_sharp_min {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    [Nontrivial V] :
    (spectralRadius ℂ (gainDistLapMin (1 : (⊤ : SimpleGraph V).UnitGain))).toReal =
      (2 * ((⊤ : SimpleGraph V).wienerIndex : ℝ)) / ((Fintype.card V : ℝ) - 1) := by
  rw [gainDistLapMin_one_eq_distLapMatrix SimpleGraph.connected_top,
    ← gainDistLapMax_one_eq_distLapMatrix SimpleGraph.connected_top]
  exact wiener_lower_bound_sharp_max

/-- Disproof of the printed value `n - 1` on line 291 of the source: for every `[Nontrivial V]`,
`(spectralRadius ℂ (gainDistLapMax (1 : (⊤ : SimpleGraph V).UnitGain))).toReal` equals `n` and is
strictly distinct from `n - 1`. -/
theorem toReal_spectralRadius_gainDistLapMax_one_top_ne_card_sub_one {V : Type*} [Fintype V]
    [DecidableEq V] [LinearOrder V] [Nontrivial V] :
    (spectralRadius ℂ (gainDistLapMax (1 : (⊤ : SimpleGraph V).UnitGain))).toReal ≠
      (Fintype.card V : ℝ) - 1 := by
  rw [toReal_spectralRadius_gainDistLapMax_one_top]
  linarith

/-- Concrete `Fin 3` instance for the sharpness value of `\label{th5.1}`: on the connected 3-vertex
complete graph `K_3` (with `K_3 ≠ ⊥`), both the spectral radius and `2 * W(K_3) / (3 - 1)` equal `3`
and differ from `3 - 1 = 2`. -/
theorem errata_th5_1_sharpness_val_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    G.Connected ∧ G ≠ ⊥ ∧
      (spectralRadius ℂ (gainDistLapMax (1 : G.UnitGain))).toReal = 3 ∧
      (2 * (G.wienerIndex : ℝ)) / ((Fintype.card (Fin 3) : ℝ) - 1) = 3 ∧
      (spectralRadius ℂ (gainDistLapMax (1 : G.UnitGain))).toReal ≠
        (Fintype.card (Fin 3) : ℝ) - 1 := by
  let G : SimpleGraph (Fin 3) := ⊤
  have hne : G ≠ ⊥ := fun h ↦ by
    have hadj : G.Adj 0 1 := by decide
    rw [h] at hadj; exact hadj
  have hrad : (spectralRadius ℂ (gainDistLapMax (1 : G.UnitGain))).toReal = 3 := by
    simpa using toReal_spectralRadius_gainDistLapMax_one_top (V := Fin 3)
  have hsharp : (2 * (G.wienerIndex : ℝ)) / ((Fintype.card (Fin 3) : ℝ) - 1) = 3 := by
    rw [← wiener_lower_bound_sharp_max (V := Fin 3), hrad]
  exact ⟨SimpleGraph.connected_top, hne, hrad, hsharp,
    toReal_spectralRadius_gainDistLapMax_one_top_ne_card_sub_one⟩

end WienerLowerBound

/-! ### 2. Switching Co-Spectrality Under Distance Compatibility -/

section SwitchingCospectrality

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] {G : SimpleGraph V}

/-- Under distance compatibility, `gainDistLapMax φ` and `gainDistLapMin φ` coincide. -/
theorem IsDistanceCompatible.gainDistLapMax_eq_min {φ : G.UnitGain} (hdc : IsDistanceCompatible φ) :
    gainDistLapMax φ = gainDistLapMin φ := by
  have hmat : maxGainDistMatrix φ = minGainDistMatrix φ := hdc
  rw [gainDistLapMax_def, gainDistLapMin_def, hmat]

/-- Under distance compatibility, `gainDistSignlessLapMax φ` and `gainDistSignlessLapMin φ`
coincide. -/
theorem IsDistanceCompatible.gainDistSignlessLapMax_eq_min {φ : G.UnitGain}
    (hdc : IsDistanceCompatible φ) :
    gainDistSignlessLapMax φ = gainDistSignlessLapMin φ := by
  have hmat : maxGainDistMatrix φ = minGainDistMatrix φ := hdc
  rw [gainDistSignlessLapMax_def, gainDistSignlessLapMin_def, hmat]

/-- Under distance compatibility, switching by `ζ` conjugates `gainDistLapMin φ` by
`Matrix.diagonal (fun v ↦ (ζ v : ℂ))`. -/
theorem IsDistanceCompatible.gainDistLapMin_switch (hG : G.Connected) {φ : G.UnitGain}
    (hdc : IsDistanceCompatible φ) (ζ : V → Circle) :
    gainDistLapMin (φ.switch ζ) =
      (Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ * gainDistLapMin φ *
        Matrix.diagonal fun v ↦ (ζ v : ℂ) := by
  have hsw : IsDistanceCompatible (φ.switch ζ) := hdc.switch hG ζ
  rw [← hsw.gainDistLapMax_eq_min, ← hdc.gainDistLapMax_eq_min]
  exact hdc.gainDistLapMax_switch hG ζ

/-- Under distance compatibility, switching by `ζ` conjugates `gainDistSignlessLapMax φ` by
`Matrix.diagonal (fun v ↦ (ζ v : ℂ))`. -/
theorem IsDistanceCompatible.gainDistSignlessLapMax_switch (hG : G.Connected) {φ : G.UnitGain}
    (hdc : IsDistanceCompatible φ) (ζ : V → Circle) :
    gainDistSignlessLapMax (φ.switch ζ) =
      (Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ * gainDistSignlessLapMax φ *
        Matrix.diagonal fun v ↦ (ζ v : ℂ) := by
  have htr :
      (Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ * G.transmissionMatrix ℂ *
          (Matrix.diagonal fun v ↦ (ζ v : ℂ)) = G.transmissionMatrix ℂ := by
    ext u v
    simp only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Pi.star_apply, Complex.star_def, ← Circle.coe_inv_eq_conj]
    by_cases huv : u = v
    · subst huv
      simp only [SimpleGraph.transmissionMatrix_apply_eq, Circle.coe_inv]
      rw [mul_right_comm, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]
    · simp [SimpleGraph.transmissionMatrix_apply_ne G ℂ huv]
  rw [gainDistSignlessLapMax_def, gainDistSignlessLapMax_def, hdc.maxGainDistMatrix_switch hG ζ,
    Matrix.mul_add, Matrix.add_mul, htr]

omit [Fintype V] [DecidableEq V] in
/-- Under distance compatibility on a connected graph, `auxMaxCircle φ s t` equals the gain of
any shortest walk from `s` to `t`. -/
theorem IsDistanceCompatible.auxMaxCircle_eq_gain [Finite V] (hG : G.Connected) {φ : G.UnitGain}
    (hdc : IsDistanceCompatible φ) {s t : V} (hne : s ≠ t) {p : G.Walk s t}
    (hp : p ∈ shortestWalkFinset G s t) :
    auxMaxCircle φ s t = p.gain φ := by
  have hall := (isDistanceCompatible_iff_shortest_walk_gain_eq hG φ).mp hdc
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · obtain ⟨q, hq, hq_eq, _⟩ := auxMaxCircle_spec_of_lt hG φ hlt
    exact hq_eq.symm.trans (hall q p hq.1 hp)
  · exact absurd rfl hne
  · obtain ⟨q, hq, hq_eq, _⟩ := auxMaxCircle_spec_of_lt hG φ hgt
    have hpq := hall q p.reverse hq.1 ((reverse_mem_shortestWalkFinset_iff p).mpr hp)
    rw [auxMaxCircle_symm, ← hq_eq, hpq, SimpleGraph.Walk.gain_reverse, inv_inv]

/-- **Switching cospectrality (`gainDistLapMax` form)**: if `(G, φ)` is connected and distance
compatible and `φ.IsSwitchingEquiv ψ`, then `ψ` is distance compatible and `gainDistLapMax ψ` and
`gainDistLapMax φ` have identical characteristic polynomial, spectrum, and spectral radius. -/
theorem IsDistanceCompatible.spectral_eq_of_isSwitchingEquiv_max (hG : G.Connected)
    {φ ψ : G.UnitGain} (hdc : IsDistanceCompatible φ) (hsw : φ.IsSwitchingEquiv ψ) :
    IsDistanceCompatible ψ ∧
      (gainDistLapMax ψ).charpoly = (gainDistLapMax φ).charpoly ∧
      spectrum ℂ (gainDistLapMax ψ) = spectrum ℂ (gainDistLapMax φ) ∧
      spectralRadius ℂ (gainDistLapMax ψ) = spectralRadius ℂ (gainDistLapMax φ) := by
  obtain ⟨ζ, rfl⟩ := hsw
  have hpsi : IsDistanceCompatible (φ.switch ζ) := hdc.switch hG ζ
  let Uinv : Matrix V V ℂ := Matrix.diagonal fun v ↦ (((ζ v)⁻¹ : Circle) : ℂ)
  have hUinv : Uinv ∈ Matrix.unitaryGroup V ℂ :=
    Matrix.diagonal_circle_mem_unitaryGroup fun v ↦ (ζ v)⁻¹
  have hconj_eq : gainDistLapMax (φ.switch ζ) = Uinv * gainDistLapMax φ * Uinvᴴ := by
    rw [hdc.gainDistLapMax_switch hG ζ]
    congr 1
    · congr 1
      rw [Matrix.diagonal_conjTranspose]
      ext u v
      by_cases huv : u = v
      · subst huv
        simp [Uinv, ← Circle.coe_inv_eq_conj]
      · simp [Uinv, huv]
    · rw [Matrix.diagonal_conjTranspose]
      ext u v
      by_cases huv : u = v
      · subst huv
        simp [← Circle.coe_inv_eq_conj, Circle.coe_inv]
      · simp [huv]
  refine ⟨hpsi, ?_, ?_, ?_⟩
  · rw [hconj_eq]; exact Matrix.charpoly_conj_unitary hUinv
  · rw [hconj_eq]; exact Matrix.spectrum_conj_unitary hUinv
  · rw [hconj_eq]; exact Matrix.spectralRadius_conj_unitary hUinv

/-- **Switching cospectrality (`gainDistLapMin` form)**: if `(G, φ)` is connected and distance
compatible and `φ.IsSwitchingEquiv ψ`, then `ψ` is distance compatible and `gainDistLapMin ψ` and
`gainDistLapMin φ` have identical characteristic polynomial, spectrum, and spectral radius. -/
theorem IsDistanceCompatible.spectral_eq_of_isSwitchingEquiv_min (hG : G.Connected)
    {φ ψ : G.UnitGain} (hdc : IsDistanceCompatible φ) (hsw : φ.IsSwitchingEquiv ψ) :
    IsDistanceCompatible ψ ∧
      (gainDistLapMin ψ).charpoly = (gainDistLapMin φ).charpoly ∧
      spectrum ℂ (gainDistLapMin ψ) = spectrum ℂ (gainDistLapMin φ) ∧
      spectralRadius ℂ (gainDistLapMin ψ) = spectralRadius ℂ (gainDistLapMin φ) := by
  have hmax := hdc.spectral_eq_of_isSwitchingEquiv_max hG hsw
  rw [← hmax.1.gainDistLapMax_eq_min, ← hdc.gainDistLapMax_eq_min]
  exact hmax

/-- **Switching cospectrality for `gainDistSignlessLapMax`** under distance compatibility. -/
theorem IsDistanceCompatible.signlessLap_spectral_eq_of_isSwitchingEquiv_max (hG : G.Connected)
    {φ ψ : G.UnitGain} (hdc : IsDistanceCompatible φ) (hsw : φ.IsSwitchingEquiv ψ) :
    IsDistanceCompatible ψ ∧
      (gainDistSignlessLapMax ψ).charpoly = (gainDistSignlessLapMax φ).charpoly ∧
      spectrum ℂ (gainDistSignlessLapMax ψ) = spectrum ℂ (gainDistSignlessLapMax φ) ∧
      spectralRadius ℂ (gainDistSignlessLapMax ψ) =
        spectralRadius ℂ (gainDistSignlessLapMax φ) := by
  obtain ⟨ζ, rfl⟩ := hsw
  have hpsi : IsDistanceCompatible (φ.switch ζ) := hdc.switch hG ζ
  let Uinv : Matrix V V ℂ := Matrix.diagonal fun v ↦ (((ζ v)⁻¹ : Circle) : ℂ)
  have hUinv : Uinv ∈ Matrix.unitaryGroup V ℂ :=
    Matrix.diagonal_circle_mem_unitaryGroup fun v ↦ (ζ v)⁻¹
  have hconj_eq : gainDistSignlessLapMax (φ.switch ζ) =
      Uinv * gainDistSignlessLapMax φ * Uinvᴴ := by
    rw [hdc.gainDistSignlessLapMax_switch hG ζ]
    congr 1
    · congr 1
      rw [Matrix.diagonal_conjTranspose]
      ext u v
      by_cases huv : u = v
      · subst huv; simp [Uinv, ← Circle.coe_inv_eq_conj]
      · simp [Uinv, huv]
    · rw [Matrix.diagonal_conjTranspose]
      ext u v
      by_cases huv : u = v
      · subst huv; simp [← Circle.coe_inv_eq_conj, Circle.coe_inv]
      · simp [huv]
  refine ⟨hpsi, ?_, ?_, ?_⟩
  · rw [hconj_eq]; exact Matrix.charpoly_conj_unitary hUinv
  · rw [hconj_eq]; exact Matrix.spectrum_conj_unitary hUinv
  · rw [hconj_eq]; exact Matrix.spectralRadius_conj_unitary hUinv

end SwitchingCospectrality

/-! ### 3. Distance Signless Laplacian Upper Bound and Rigidity -/

section SignlessLapUpperBound

private lemma distSignlessLapSpectralRadius_eq_perronRoot {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    G.distSignlessLapSpectralRadius = Matrix.perronRoot (G.distSignlessLapMatrix ℝ) := by
  rw [SimpleGraph.distSignlessLapSpectralRadius_def, Matrix.realSpectralRadius_def,
    Matrix.perronRoot_def]
  rfl

/-- **Distance signless Laplacian upper bound (`gainDistLapMax`)**:
`(spectralRadius ℂ (gainDistLapMax φ)).toReal ≤ G.distSignlessLapSpectralRadius` (holds for any
finite simple graph and any vertex ordering `<`, without requiring connectivity or distance
compatibility). -/
theorem toReal_spectralRadius_gainDistLapMax_le_distSignlessLapSpectralRadius {V : Type*}
    [Fintype V] [DecidableEq V] [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain) :
    (spectralRadius ℂ (gainDistLapMax φ)).toReal ≤ G.distSignlessLapSpectralRadius := by
  rw [distSignlessLapSpectralRadius_eq_perronRoot]
  exact Matrix.toReal_spectralRadius_le_perronRoot_of_norm_le fun i j ↦
    (norm_gainDistLapMax_eq_distSignlessLapMatrix φ i j).le

/-- **Distance signless Laplacian upper bound in `ℝ≥0∞` (`gainDistLapMax`)**:
`spectralRadius ℂ (gainDistLapMax φ) ≤ ENNReal.ofReal G.distSignlessLapSpectralRadius`. -/
theorem spectralRadius_gainDistLapMax_le_ofReal_distSignlessLapSpectralRadius {V : Type*}
    [Fintype V] [DecidableEq V] [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain) :
    spectralRadius ℂ (gainDistLapMax φ) ≤ ENNReal.ofReal G.distSignlessLapSpectralRadius := by
  rw [distSignlessLapSpectralRadius_eq_perronRoot]
  exact Matrix.spectralRadius_le_of_norm_le fun i j ↦
    (norm_gainDistLapMax_eq_distSignlessLapMatrix φ i j).le

/-- **Distance signless Laplacian upper bound (`gainDistLapMin`)**:
`(spectralRadius ℂ (gainDistLapMin φ)).toReal ≤ G.distSignlessLapSpectralRadius`. -/
theorem toReal_spectralRadius_gainDistLapMin_le_distSignlessLapSpectralRadius {V : Type*}
    [Fintype V] [DecidableEq V] [LinearOrder V] {G : SimpleGraph V} (φ : G.UnitGain) :
    (spectralRadius ℂ (gainDistLapMin φ)).toReal ≤ G.distSignlessLapSpectralRadius := by
  rw [distSignlessLapSpectralRadius_eq_perronRoot]
  exact Matrix.toReal_spectralRadius_le_perronRoot_of_norm_le fun i j ↦
    (norm_gainDistLapMin_eq_distSignlessLapMatrix φ i j).le

private lemma gainDistLapMax_neg_one_top_eq {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] :
    gainDistLapMax (-1 : (⊤ : SimpleGraph V).UnitGain) =
      ((⊤ : SimpleGraph V).distSignlessLapMatrix ℝ).map Complex.ofReal := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [gainDistLapMax_apply_self, SimpleGraph.distSignlessLapMatrix_apply_eq]
  · have hadj : (⊤ : SimpleGraph V).Adj u v := huv
    have haux : auxMaxCircle (-1 : (⊤ : SimpleGraph V).UnitGain) u v = -1 := by
      simpa using congrArg (fun g : (⊤ : SimpleGraph V).UnitGain ↦ g.toFun u v hadj)
        (pullback_maxCompleteUnitGain_eq (-1 : (⊤ : SimpleGraph V).UnitGain))
    rw [gainDistLapMax_apply_of_ne (-1 : (⊤ : SimpleGraph V).UnitGain) huv, haux, Circle.coe_neg,
      Circle.coe_one, mul_neg_one, neg_neg, Matrix.map_apply,
      SimpleGraph.distSignlessLapMatrix_apply_ne _ ℝ huv, Complex.ofReal_natCast]

private lemma exists_dist_eq_two_of_connected_ne_top {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hne_top : G ≠ ⊤) :
    ∃ s r w : V, G.Adj s r ∧ G.Adj r w ∧ G.dist s w = 2 := by
  have hnot : ∃ s t : V, s ≠ t ∧ ¬ G.Adj s t := by
    by_contra! hall; apply hne_top; ext u v; exact ⟨fun h ↦ G.ne_of_adj h, fun huv ↦ hall u v huv⟩
  obtain ⟨s, t, hst_ne, hst_nadj⟩ := hnot
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist s t
  cases p with
  | nil => exact absurd rfl hst_ne
  | @cons _ r _ h₁ q =>
    cases q with
    | nil => exact absurd h₁ hst_nadj
    | @cons _ w _ h₂ q' =>
      refine ⟨s, r, w, h₁, h₂, ?_⟩
      let p₂ : G.Walk s w := .cons h₁ (.cons h₂ .nil)
      have hle : G.dist s w ≤ p₂.length := G.dist_le p₂
      have hp₂_len : p₂.length = 2 := rfl
      have hge : 2 ≤ G.dist s w := by
        by_contra! hlt
        obtain ⟨sw, hsw⟩ := hG.exists_walk_length_eq_dist s w
        have hcomb : G.dist s t ≤ (sw.append q').length := G.dist_le (sw.append q')
        rw [SimpleGraph.Walk.length_append, hsw] at hcomb
        have hp_len : G.dist s t = q'.length + 2 := by
          rw [← hp, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
        omega
      omega

/-- **Completeness under anti-balanced auxiliary complete gain graph**: if `(G, φ)` is connected
and distance compatible and `maxCompleteUnitGain φ` is anti-balanced, then `G = ⊤`. -/
theorem IsDistanceCompatible.eq_top_of_isAntiBalanced_maxCompleteUnitGain {V : Type*} [Finite V]
    [LinearOrder V] {G : SimpleGraph V} (hG : G.Connected) {φ : G.UnitGain}
    (hdc : IsDistanceCompatible φ) (hanti : (maxCompleteUnitGain φ).IsAntiBalanced) : G = ⊤ := by
  obtain ⟨d, hd⟩ := (SimpleGraph.UnitGain.isAntiBalanced_iff_exists_potential _).mp hanti
  have hpot : ∀ u v : V, u ≠ v → auxMaxCircle φ u v = -(d u * (d v)⁻¹) :=
    fun u v huv ↦ hd u v huv
  by_contra hne_top
  obtain ⟨s, r, w, h₁, h₂, hdist2⟩ := exists_dist_eq_two_of_connected_ne_top hG hne_top
  have hsr : s ≠ r := h₁.ne
  have hrw : r ≠ w := h₂.ne
  have hsw : s ≠ w := fun h ↦ by subst h; simp at hdist2
  let p₂ : G.Walk s w := .cons h₁ (.cons h₂ .nil)
  have hgain_sw : auxMaxCircle φ s w = p₂.gain φ :=
    hdc.auxMaxCircle_eq_gain hG hsw ((mem_shortestWalkFinset_iff _ _).mpr (by simp [p₂, hdist2]))
  have hgain_sr : auxMaxCircle φ s r = φ.toFun s r h₁ := by
    simpa using congrArg (fun g : G.UnitGain ↦ g.toFun s r h₁) (pullback_maxCompleteUnitGain_eq φ)
  have hgain_rw : auxMaxCircle φ r w = φ.toFun r w h₂ := by
    simpa using congrArg (fun g : G.UnitGain ↦ g.toFun r w h₂) (pullback_maxCompleteUnitGain_eq φ)
  have hmul_circ : auxMaxCircle φ s w = auxMaxCircle φ s r * auxMaxCircle φ r w := by
    rw [hgain_sw, hgain_sr, hgain_rw]; simp [p₂]
  rw [hpot s w hsw, hpot s r hsr, hpot r w hrw] at hmul_circ
  have hcoe := congrArg (fun c : Circle ↦ (c : ℂ)) hmul_circ
  simp only [Circle.coe_neg, Circle.coe_mul, Circle.coe_inv] at hcoe
  have hinv_cancel : ((d r : ℂ)⁻¹) * (d r : ℂ) = 1 := inv_mul_cancel₀ (Circle.coe_ne_zero _)
  have hzero : (d s : ℂ) * (d w : ℂ)⁻¹ = 0 := by
    have hstep : -((d s : ℂ) * (d w : ℂ)⁻¹) = (d s : ℂ) * (d w : ℂ)⁻¹ := by
      calc -((d s : ℂ) * (d w : ℂ)⁻¹)
          = -((d s : ℂ) * (d r : ℂ)⁻¹) * -((d r : ℂ) * (d w : ℂ)⁻¹) := hcoe
        _ = (d s : ℂ) * ((d r : ℂ)⁻¹ * (d r : ℂ)) * (d w : ℂ)⁻¹ := by ring
        _ = (d s : ℂ) * (d w : ℂ)⁻¹ := by rw [hinv_cancel, mul_one]
    linear_combination -hstep / 2
  rcases mul_eq_zero.mp hzero with hs0 | hw0
  · exact Circle.coe_ne_zero (d s) hs0
  · exact inv_ne_zero (Circle.coe_ne_zero (d w)) hw0

/-- **Equality characterization for the distance signless Laplacian upper bound (`IsAntiBalanced`
form)**: for a connected distance-compatible complex unit gain graph `(G, φ)`,
`(spectralRadius ℂ (gainDistLapMax φ)).toReal = G.distSignlessLapSpectralRadius` if and only if
`G = ⊤ ∧ φ.IsAntiBalanced`. -/
theorem toReal_spectralRadius_gainDistLapMax_eq_distSignlessLapSpectralRadius_iff {V : Type*}
    [Fintype V] [DecidableEq V] [LinearOrder V] {G : SimpleGraph V}
    (hG : G.Connected) {φ : G.UnitGain} (hdc : IsDistanceCompatible φ) :
    (spectralRadius ℂ (gainDistLapMax φ)).toReal = G.distSignlessLapSpectralRadius ↔
      G = ⊤ ∧ φ.IsAntiBalanced := by
  constructor
  · intro heq
    rcases subsingleton_or_nontrivial V with hsub | hnt
    · refine ⟨by ext u v; simp [Subsingleton.elim u v], ?_⟩
      rw [SimpleGraph.UnitGain.isAntiBalanced_iff_isSwitchingEquiv_neg_one]
      exact ⟨1, by ext u v h; exact absurd (Subsingleton.elim u v) (G.ne_of_adj h)⟩
    · have : Nonempty V := hG.nonempty
      have hpsd : (gainDistLapMax φ).PosSemidef := by
        rw [gainDistLapMax_eq_weightedLapMatrix]
        exact (maxCompleteUnitGain φ).posSemidef_weightedLapMatrix fun e he ↦
          (distWeight_pos_of_connected hG e he).le
      have hmem_spec := hpsd.toReal_spectralRadius_mem_spectrum
      rw [heq, distSignlessLapSpectralRadius_eq_perronRoot] at hmem_spec
      let Q : Matrix V V ℝ := G.distSignlessLapMatrix ℝ
      have hQ_irr : Q.IsIrreducible := by
        let _ : Quiver V := Q.toQuiver
        refine ⟨G.distSignlessLapMatrix_nonneg, fun i j ↦ ?_⟩
        exact ⟨@Quiver.Hom.toPath V _ i j (PLift.up (hG.distSignlessLapMatrix_pos i j)), by
          rw [Quiver.Path.length_toPath]; exact Nat.zero_lt_one⟩
      have hr_pos : 0 < Matrix.perronRoot Q := Matrix.perronRoot_pos_of_isIrreducible hQ_irr
      have hnorm_eq : ‖(Matrix.perronRoot Q : ℂ)‖ = Matrix.perronRoot Q := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      obtain ⟨d, hd⟩ := hQ_irr.exists_diagonal_circle_eq_of_mem_spectrum_of_norm_eq
        (fun i j ↦ (norm_gainDistLapMax_eq_distSignlessLapMatrix φ i j).le) hmem_spec hnorm_eq
      have hphase : (Matrix.perronRoot Q : ℂ) / (Matrix.perronRoot Q : ℂ) = 1 :=
        div_self (Complex.ofReal_ne_zero.mpr hr_pos.ne')
      have hd' : gainDistLapMax φ =
          (Matrix.diagonal fun i ↦ (d i : ℂ)) * (G.distSignlessLapMatrix ℝ).map Complex.ofReal *
            (Matrix.diagonal fun i ↦ (d i : ℂ))ᴴ := by
        simpa only [Q, hphase, one_smul] using hd
      have hpot : ∀ u v : V, u ≠ v → auxMaxCircle φ u v = -(d u * (d v)⁻¹) := by
        intro u v huv
        have hent := congr_fun₂ hd' u v
        rw [gainDistLapMax_apply_of_ne φ huv, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
          Matrix.diagonal_mul, Matrix.map_apply,
          SimpleGraph.distSignlessLapMatrix_apply_ne G ℝ huv, Complex.ofReal_natCast] at hent
        have hd_ne : (G.dist u v : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (hG.pos_dist_of_ne huv).ne'
        have hent' : -(auxMaxCircle φ u v : ℂ) * (G.dist u v : ℂ) =
            ((d u : ℂ) * (((d v)⁻¹ : Circle) : ℂ)) * (G.dist u v : ℂ) := by
          have hstar : star (d v : ℂ) = (((d v)⁻¹ : Circle) : ℂ) := by
            rw [Complex.star_def, ← Circle.coe_inv_eq_conj]
          rw [Pi.star_apply, hstar] at hent
          linear_combination hent
        have hcancel := mul_right_cancel₀ hd_ne hent'
        apply Circle.coe_inj.mp
        simp only [Circle.coe_neg, Circle.coe_mul]
        linear_combination -hcancel
      have hmax_anti : (maxCompleteUnitGain φ).IsAntiBalanced :=
        (SimpleGraph.UnitGain.isAntiBalanced_iff_exists_potential _).mpr
          ⟨d, fun u v huv ↦ hpot u v huv⟩
      refine ⟨hdc.eq_top_of_isAntiBalanced_maxCompleteUnitGain hG hmax_anti, ?_⟩
      have hpull_neg : (-maxCompleteUnitGain φ).pullback (SimpleGraph.Hom.ofLE le_top) = -φ := by
        rw [SimpleGraph.UnitGain.pullback_neg, pullback_maxCompleteUnitGain_eq φ]
      rw [SimpleGraph.UnitGain.isAntiBalanced_iff, ← hpull_neg]
      exact hmax_anti.pullback (SimpleGraph.Hom.ofLE le_top)
  · rintro ⟨htop, hanti⟩
    subst htop
    have hsw := (SimpleGraph.UnitGain.isAntiBalanced_iff_isSwitchingEquiv_neg_one φ).mp hanti
    have hspec := (hdc.spectral_eq_of_isSwitchingEquiv_max hG hsw).2.2.2
    rw [← hspec, gainDistLapMax_neg_one_top_eq, distSignlessLapSpectralRadius_eq_perronRoot,
      Matrix.perronRoot_def]

/-- **Equality characterization for the distance signless Laplacian upper bound (switching
equivalence form)**:
`(spectralRadius ℂ (gainDistLapMax φ)).toReal = G.distSignlessLapSpectralRadius ↔
  G = ⊤ ∧ φ.IsSwitchingEquiv (-1)`. -/
theorem toReal_spectralRadius_gainDistLapMax_eq_distSignlessLapSpectralRadius_iff_isSwitchingEquiv
    {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] {G : SimpleGraph V}
    (hG : G.Connected) {φ : G.UnitGain} (hdc : IsDistanceCompatible φ) :
    (spectralRadius ℂ (gainDistLapMax φ)).toReal = G.distSignlessLapSpectralRadius ↔
      G = ⊤ ∧ φ.IsSwitchingEquiv (-1) := by
  rw [toReal_spectralRadius_gainDistLapMax_eq_distSignlessLapSpectralRadius_iff hG hdc,
    SimpleGraph.UnitGain.isAntiBalanced_iff_isSwitchingEquiv_neg_one]

/-- **Equality characterization for the distance signless Laplacian upper bound
(`gainDistLapMin`)**:
`(spectralRadius ℂ (gainDistLapMin φ)).toReal = G.distSignlessLapSpectralRadius ↔
  G = ⊤ ∧ φ.IsAntiBalanced`. -/
theorem toReal_spectralRadius_gainDistLapMin_eq_distSignlessLapSpectralRadius_iff {V : Type*}
    [Fintype V] [DecidableEq V] [LinearOrder V] {G : SimpleGraph V}
    (hG : G.Connected) {φ : G.UnitGain} (hdc : IsDistanceCompatible φ) :
    (spectralRadius ℂ (gainDistLapMin φ)).toReal = G.distSignlessLapSpectralRadius ↔
      G = ⊤ ∧ φ.IsAntiBalanced := by
  rw [← hdc.gainDistLapMax_eq_min]
  exact toReal_spectralRadius_gainDistLapMax_eq_distSignlessLapSpectralRadius_iff hG hdc

end SignlessLapUpperBound

/-! ### 4. Maximum Transmission Upper Bound and Rigidity -/

section MaxTransmissionUpperBound

/-- Ellingham–Zha upper bound for the distance signless Laplacian of any connected finite simple
graph: `G.distSignlessLapSpectralRadius ≤ 2 * (G.maxTransmission : ℝ)`. -/
theorem distSignlessLapSpectralRadius_le_two_mul_maxTransmission {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius ≤ 2 * (G.maxTransmission : ℝ) := by
  classical
  have : Nonempty V := hG.nonempty
  have hle := (G.isSymm_distSignlessLapMatrix ℝ).le_sup'_rowSum_of_mulVec_eq_smul_of_nonneg
    (fun v ↦ (hG.distSignlessLapPerronVec_pos v).le)
    (fun h0 ↦ (hG.distSignlessLapPerronVec_pos hG.nonempty.some).ne' (congrFun h0 _))
    hG.distSignlessLapMatrix_mulVec_perronVec
  refine hle.trans (Finset.sup'_le _ _ fun v _ ↦ ?_)
  have hrow : ∑ u : V, G.distSignlessLapMatrix ℝ v u = 2 * (G.transmission v : ℝ) := by
    calc ∑ u : V, G.distSignlessLapMatrix ℝ v u
        = ∑ u : V, G.transmissionMatrix ℝ v u + ∑ u : V, G.distanceMatrix ℝ v u :=
          Finset.sum_add_distrib
      _ = (G.transmission v : ℝ) + ∑ u : V, (G.dist v u : ℝ) := by
          congr 1; rw [Finset.sum_eq_single v]
          · simp
          · intro u _ huv; simp [huv.symm]
          · intro h; exact absurd (Finset.mem_univ v) h
      _ = 2 * (G.transmission v : ℝ) := by rw [SimpleGraph.transmission_def, Nat.cast_sum]; ring
  rw [hrow]; gcongr; exact G.transmission_le_maxTransmission v

/-- **Maximum-transmission upper bound (`gainDistLapMax`)**:
`(spectralRadius ℂ (gainDistLapMax φ)).toReal ≤ 2 * (G.maxTransmission : ℝ)` for any connected
finite simple graph (without requiring distance compatibility for the inequality itself). -/
theorem toReal_spectralRadius_gainDistLapMax_le_two_mul_maxTransmission {V : Type*} [Fintype V]
    [DecidableEq V] [LinearOrder V] {G : SimpleGraph V} (hG : G.Connected) (φ : G.UnitGain) :
    (spectralRadius ℂ (gainDistLapMax φ)).toReal ≤ 2 * (G.maxTransmission : ℝ) :=
  (toReal_spectralRadius_gainDistLapMax_le_distSignlessLapSpectralRadius φ).trans
    (distSignlessLapSpectralRadius_le_two_mul_maxTransmission hG)

/-- **Maximum-transmission upper bound (`gainDistLapMin`)**:
`(spectralRadius ℂ (gainDistLapMin φ)).toReal ≤ 2 * (G.maxTransmission : ℝ)`. -/
theorem toReal_spectralRadius_gainDistLapMin_le_two_mul_maxTransmission {V : Type*} [Fintype V]
    [DecidableEq V] [LinearOrder V] {G : SimpleGraph V} (hG : G.Connected) (φ : G.UnitGain) :
    (spectralRadius ℂ (gainDistLapMin φ)).toReal ≤ 2 * (G.maxTransmission : ℝ) :=
  (toReal_spectralRadius_gainDistLapMin_le_distSignlessLapSpectralRadius φ).trans
    (distSignlessLapSpectralRadius_le_two_mul_maxTransmission hG)

/-- **Equality characterization for the maximum-transmission upper bound (`IsAntiBalanced` form)**:
for a connected distance-compatible complex unit gain graph `(G, φ)`,
`(spectralRadius ℂ (gainDistLapMax φ)).toReal = 2 * (G.maxTransmission : ℝ)` if and only if
`G = ⊤ ∧ φ.IsAntiBalanced`. -/
theorem toReal_spectralRadius_gainDistLapMax_eq_two_mul_maxTransmission_iff {V : Type*} [Fintype V]
    [DecidableEq V] [LinearOrder V] {G : SimpleGraph V}
    (hG : G.Connected) {φ : G.UnitGain} (hdc : IsDistanceCompatible φ) :
    (spectralRadius ℂ (gainDistLapMax φ)).toReal = 2 * (G.maxTransmission : ℝ) ↔
      G = ⊤ ∧ φ.IsAntiBalanced := by
  constructor
  · intro heq
    have h1 := toReal_spectralRadius_gainDistLapMax_le_distSignlessLapSpectralRadius φ
    have h2 := distSignlessLapSpectralRadius_le_two_mul_maxTransmission hG
    exact (toReal_spectralRadius_gainDistLapMax_eq_distSignlessLapSpectralRadius_iff hG hdc).mp
      (by linarith)
  · rintro ⟨htop, hanti⟩
    have hq :=
      (toReal_spectralRadius_gainDistLapMax_eq_distSignlessLapSpectralRadius_iff hG hdc).mpr
        ⟨htop, hanti⟩
    have : Nonempty V := hG.nonempty
    rw [hq, htop, SimpleGraph.distSignlessLapSpectralRadius_top, SimpleGraph.maxTransmission_top,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- **Equality characterization for the maximum-transmission upper bound (switching equivalence
form)**:
`(spectralRadius ℂ (gainDistLapMax φ)).toReal = 2 * (G.maxTransmission : ℝ) ↔
  G = ⊤ ∧ φ.IsSwitchingEquiv (-1)`. -/
theorem toReal_spectralRadius_gainDistLapMax_eq_two_mul_maxTransmission_iff_isSwitchingEquiv
    {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] {G : SimpleGraph V}
    (hG : G.Connected) {φ : G.UnitGain} (hdc : IsDistanceCompatible φ) :
    (spectralRadius ℂ (gainDistLapMax φ)).toReal = 2 * (G.maxTransmission : ℝ) ↔
      G = ⊤ ∧ φ.IsSwitchingEquiv (-1) := by
  rw [toReal_spectralRadius_gainDistLapMax_eq_two_mul_maxTransmission_iff hG hdc,
    SimpleGraph.UnitGain.isAntiBalanced_iff_isSwitchingEquiv_neg_one]

/-- **Equality characterization for the maximum-transmission upper bound (`gainDistLapMin`)**:
`(spectralRadius ℂ (gainDistLapMin φ)).toReal = 2 * (G.maxTransmission : ℝ) ↔
  G = ⊤ ∧ φ.IsAntiBalanced`. -/
theorem toReal_spectralRadius_gainDistLapMin_eq_two_mul_maxTransmission_iff {V : Type*} [Fintype V]
    [DecidableEq V] [LinearOrder V] {G : SimpleGraph V}
    (hG : G.Connected) {φ : G.UnitGain} (hdc : IsDistanceCompatible φ) :
    (spectralRadius ℂ (gainDistLapMin φ)).toReal = 2 * (G.maxTransmission : ℝ) ↔
      G = ⊤ ∧ φ.IsAntiBalanced := by
  rw [← hdc.gainDistLapMax_eq_min]
  exact toReal_spectralRadius_gainDistLapMax_eq_two_mul_maxTransmission_iff hG hdc

end MaxTransmissionUpperBound

/-! ### 5. Signed Graph Specializations and Non-Vacuity Witnesses -/

section SignedGraphRemark

private lemma walk_gain_neg_ofEdgeLabeling_eq_one_or_neg_one {V : Type*} {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) :
    ∀ {u v : V} (p : G.Walk u v),
      p.gain (-(SimpleGraph.UnitGain.ofEdgeLabeling σ)) = 1 ∨
        p.gain (-(SimpleGraph.UnitGain.ofEdgeLabeling σ)) = -1 := by
  intro u v p
  induction p with
  | nil => left; simp
  | @cons a b c hadj q ih =>
    rw [SimpleGraph.Walk.gain_cons, SimpleGraph.UnitGain.neg_apply,
      SimpleGraph.UnitGain.ofEdgeLabeling_apply]
    rcases ih with hq | hq <;> split_ifs <;> simp [hq]

/-- On a connected graph, anti-balance of the embedded signed graph `ofEdgeLabeling σ` is
equivalent to signed vertex-switching equivalence to `-1` via a `ℤˣ`-valued potential. -/
theorem isAntiBalanced_ofEdgeLabeling_iff_exists_units_potential {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (σ : G.EdgeLabeling ℤˣ) :
    (SimpleGraph.UnitGain.ofEdgeLabeling σ).IsAntiBalanced ↔
      ∃ ζ : V → ℤˣ, ∀ u v (h : G.Adj u v), σ.get u v h = -(ζ u * ζ v) := by
  classical
  let φ := SimpleGraph.UnitGain.ofEdgeLabeling σ
  constructor
  · intro hanti
    have hbal : (-φ).IsBalanced := hanti
    have hwalk := (SimpleGraph.UnitGain.isBalanced_iff_walk_gain_eq (-φ)).mp hbal
    let v₀ : V := hG.nonempty.some
    let w : ∀ v : V, G.Walk v₀ v := fun v ↦ Classical.choice (hG v₀ v)
    let ζ : V → ℤˣ := fun v ↦ if (w v).gain (-φ) = 1 then 1 else -1
    have hζ_coe : ∀ v : V, ((ζ v : ℤ) : ℂ) = ((w v).gain (-φ) : ℂ) := fun v ↦ by
      dsimp only [ζ]
      split_ifs with h
      · rw [h]; norm_num
      · rcases walk_gain_neg_ofEdgeLabeling_eq_one_or_neg_one σ (w v) with h1 | h1
        · exact absurd h1 h
        · rw [h1]; norm_num
    refine ⟨ζ, fun u v hadj ↦ ?_⟩
    have hstep := hwalk ((w u).concat hadj) (w v)
    rw [SimpleGraph.Walk.gain_concat] at hstep
    have hcoe := congrArg (fun c : Circle ↦ (c : ℂ)) hstep
    rw [Circle.coe_mul, SimpleGraph.UnitGain.coe_neg_apply,
      SimpleGraph.UnitGain.coe_ofEdgeLabeling_apply, ← hζ_coe u, ← hζ_coe v] at hcoe
    have hsq : ((ζ u : ℤ) : ℂ) * ((ζ u : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (ζ u) with h | h <;> simp [h]
    have hsig : ((σ.get u v hadj : ℤ) : ℂ) = -(((ζ u : ℤ) : ℂ) * ((ζ v : ℤ) : ℂ)) := by
      calc ((σ.get u v hadj : ℤ) : ℂ)
          = ((ζ u : ℤ) : ℂ) * (((ζ u : ℤ) : ℂ) * ((σ.get u v hadj : ℤ) : ℂ)) := by
            rw [← mul_assoc, hsq, one_mul]
        _ = ((ζ u : ℤ) : ℂ) * (-((ζ v : ℤ) : ℂ)) := by congr 1; linear_combination -hcoe
        _ = -(((ζ u : ℤ) : ℂ) * ((ζ v : ℤ) : ℂ)) := by ring
    exact Units.ext (Int.cast_injective (α := ℂ) (by simpa using hsig))
  · rintro ⟨ζ, hζ⟩
    rw [SimpleGraph.UnitGain.isAntiBalanced_iff_exists_potential]
    let ζc : V → Circle := fun v ↦ if ζ v = 1 then 1 else -1
    have hζc : ∀ v : V, (ζc v : ℂ) = ((ζ v : ℤ) : ℂ) := fun v ↦ by
      rcases Int.units_eq_one_or (ζ v) with hv | hv <;> simp [ζc, hv]
    refine ⟨ζc, fun u v hadj ↦ ?_⟩
    apply Circle.ext
    rw [SimpleGraph.UnitGain.coe_ofEdgeLabeling_apply, Circle.coe_neg, Circle.coe_mul,
      Circle.coe_inv_eq_conj, hζ u v hadj]
    have hconj : starRingEnd ℂ (ζc v : ℂ) = (ζc v : ℂ) := by
      rcases Int.units_eq_one_or (ζ v) with hv | hv <;> simp [ζc, hv]
    rw [hconj, hζc u, hζc v]; push_cast; rfl

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] {G : SimpleGraph V}

/-- **Signed-graph Wiener lower bound (`gainDistLapMax`)**. -/
theorem signed_wiener_lower_bound_max (hG : G.Connected) (hne : G ≠ ⊥) (σ : G.EdgeLabeling ℤˣ) :
    (2 * (G.wienerIndex : ℝ)) / ((Fintype.card V : ℝ) - 1) ≤
      (spectralRadius ℂ (gainDistLapMax (SimpleGraph.UnitGain.ofEdgeLabeling σ))).toReal :=
  toReal_spectralRadius_gainDistLapMax_ge_wiener hG hne (SimpleGraph.UnitGain.ofEdgeLabeling σ)

/-- **Signed-graph Wiener lower bound (`gainDistLapMin`)**. -/
theorem signed_wiener_lower_bound_min (hG : G.Connected) (hne : G ≠ ⊥) (σ : G.EdgeLabeling ℤˣ) :
    (2 * (G.wienerIndex : ℝ)) / ((Fintype.card V : ℝ) - 1) ≤
      (spectralRadius ℂ (gainDistLapMin (SimpleGraph.UnitGain.ofEdgeLabeling σ))).toReal :=
  toReal_spectralRadius_gainDistLapMin_ge_wiener hG hne (SimpleGraph.UnitGain.ofEdgeLabeling σ)

/-- **Signed-graph distance signless Laplacian upper bound (`gainDistLapMax`)**. -/
theorem signed_distSignlessLap_upper_bound_max (σ : G.EdgeLabeling ℤˣ) :
    (spectralRadius ℂ (gainDistLapMax (SimpleGraph.UnitGain.ofEdgeLabeling σ))).toReal ≤
      G.distSignlessLapSpectralRadius :=
  toReal_spectralRadius_gainDistLapMax_le_distSignlessLapSpectralRadius
    (SimpleGraph.UnitGain.ofEdgeLabeling σ)

/-- **Signed-graph distance signless Laplacian upper bound (`gainDistLapMin`)**. -/
theorem signed_distSignlessLap_upper_bound_min (σ : G.EdgeLabeling ℤˣ) :
    (spectralRadius ℂ (gainDistLapMin (SimpleGraph.UnitGain.ofEdgeLabeling σ))).toReal ≤
      G.distSignlessLapSpectralRadius :=
  toReal_spectralRadius_gainDistLapMin_le_distSignlessLapSpectralRadius
    (SimpleGraph.UnitGain.ofEdgeLabeling σ)

/-- **Signed-graph distance signless Laplacian equality characterization (`gainDistLapMax`)**:
equality holds iff `G = ⊤` and `σ` is signed-switching equivalent to `-1`. -/
theorem signed_distSignlessLap_upper_bound_eq_iff_max (hG : G.Connected) {σ : G.EdgeLabeling ℤˣ}
    (hdc : IsDistanceCompatible (SimpleGraph.UnitGain.ofEdgeLabeling σ)) :
    (spectralRadius ℂ (gainDistLapMax (SimpleGraph.UnitGain.ofEdgeLabeling σ))).toReal =
        G.distSignlessLapSpectralRadius ↔
      G = ⊤ ∧ ∃ ζ : V → ℤˣ, ∀ u v (h : G.Adj u v), σ.get u v h = -(ζ u * ζ v) := by
  rw [toReal_spectralRadius_gainDistLapMax_eq_distSignlessLapSpectralRadius_iff hG hdc,
    isAntiBalanced_ofEdgeLabeling_iff_exists_units_potential hG σ]

/-- **Signed-graph distance signless Laplacian equality characterization (`gainDistLapMin`)**. -/
theorem signed_distSignlessLap_upper_bound_eq_iff_min (hG : G.Connected) {σ : G.EdgeLabeling ℤˣ}
    (hdc : IsDistanceCompatible (SimpleGraph.UnitGain.ofEdgeLabeling σ)) :
    (spectralRadius ℂ (gainDistLapMin (SimpleGraph.UnitGain.ofEdgeLabeling σ))).toReal =
        G.distSignlessLapSpectralRadius ↔
      G = ⊤ ∧ ∃ ζ : V → ℤˣ, ∀ u v (h : G.Adj u v), σ.get u v h = -(ζ u * ζ v) := by
  rw [toReal_spectralRadius_gainDistLapMin_eq_distSignlessLapSpectralRadius_iff hG hdc,
    isAntiBalanced_ofEdgeLabeling_iff_exists_units_potential hG σ]

/-- **Signed-graph maximum-transmission upper bound (`gainDistLapMax`)**. -/
theorem signed_maxTransmission_upper_bound_max (hG : G.Connected) (σ : G.EdgeLabeling ℤˣ) :
    (spectralRadius ℂ (gainDistLapMax (SimpleGraph.UnitGain.ofEdgeLabeling σ))).toReal ≤
      2 * (G.maxTransmission : ℝ) :=
  toReal_spectralRadius_gainDistLapMax_le_two_mul_maxTransmission hG
    (SimpleGraph.UnitGain.ofEdgeLabeling σ)

/-- **Signed-graph maximum-transmission upper bound (`gainDistLapMin`)**. -/
theorem signed_maxTransmission_upper_bound_min (hG : G.Connected) (σ : G.EdgeLabeling ℤˣ) :
    (spectralRadius ℂ (gainDistLapMin (SimpleGraph.UnitGain.ofEdgeLabeling σ))).toReal ≤
      2 * (G.maxTransmission : ℝ) :=
  toReal_spectralRadius_gainDistLapMin_le_two_mul_maxTransmission hG
    (SimpleGraph.UnitGain.ofEdgeLabeling σ)

/-- **Signed-graph maximum-transmission equality characterization (`gainDistLapMax`)**:
equality holds iff `G = ⊤` and `σ` is signed-switching equivalent to `-1`. -/
theorem signed_maxTransmission_upper_bound_eq_iff_max (hG : G.Connected) {σ : G.EdgeLabeling ℤˣ}
    (hdc : IsDistanceCompatible (SimpleGraph.UnitGain.ofEdgeLabeling σ)) :
    (spectralRadius ℂ (gainDistLapMax (SimpleGraph.UnitGain.ofEdgeLabeling σ))).toReal =
        2 * (G.maxTransmission : ℝ) ↔
      G = ⊤ ∧ ∃ ζ : V → ℤˣ, ∀ u v (h : G.Adj u v), σ.get u v h = -(ζ u * ζ v) := by
  rw [toReal_spectralRadius_gainDistLapMax_eq_two_mul_maxTransmission_iff hG hdc,
    isAntiBalanced_ofEdgeLabeling_iff_exists_units_potential hG σ]

/-- **Signed-graph maximum-transmission equality characterization (`gainDistLapMin`)**. -/
theorem signed_maxTransmission_upper_bound_eq_iff_min (hG : G.Connected) {σ : G.EdgeLabeling ℤˣ}
    (hdc : IsDistanceCompatible (SimpleGraph.UnitGain.ofEdgeLabeling σ)) :
    (spectralRadius ℂ (gainDistLapMin (SimpleGraph.UnitGain.ofEdgeLabeling σ))).toReal =
        2 * (G.maxTransmission : ℝ) ↔
      G = ⊤ ∧ ∃ ζ : V → ℤˣ, ∀ u v (h : G.Adj u v), σ.get u v h = -(ζ u * ζ v) := by
  rw [toReal_spectralRadius_gainDistLapMin_eq_two_mul_maxTransmission_iff hG hdc,
    isAntiBalanced_ofEdgeLabeling_iff_exists_units_potential hG σ]

/-- **Concrete `[Nontrivial]` anti-balanced equality witness on `K_3`**: on
`G = (⊤ : SimpleGraph (Fin 3))` with `φ = (-1).switch ![1, i, -1]`, `(G, φ)` is connected,
nontrivial, distance compatible, anti-balanced, and unbalanced, and attains equality in both
upper bounds (`ρ(DL(φ)) = ρ(DQ(K_3)) = 2 * Tr_max(K_3) = 4`). -/
theorem witness_antiBalanced_upper_bounds_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    let φ : G.UnitGain := (-1 : G.UnitGain).switch ![1, Circle.exp (Real.pi / 2), -1]
    G.Connected ∧ Nontrivial (Fin 3) ∧ IsDistanceCompatible φ ∧ φ.IsAntiBalanced ∧
      ¬ φ.IsBalanced ∧
      (spectralRadius ℂ (gainDistLapMax φ)).toReal = G.distSignlessLapSpectralRadius ∧
      (spectralRadius ℂ (gainDistLapMax φ)).toReal = 2 * (G.maxTransmission : ℝ) ∧
      (spectralRadius ℂ (gainDistLapMax φ)).toReal = 4 := by
  let G : SimpleGraph (Fin 3) := ⊤
  let φ : G.UnitGain := (-1 : G.UnitGain).switch ![1, Circle.exp (Real.pi / 2), -1]
  have hG : G.Connected := SimpleGraph.connected_top
  have hdc_neg : IsDistanceCompatible (-1 : G.UnitGain) := by
    rw [isDistanceCompatible_iff_shortest_walk_gain_eq hG]
    intro s t p q hp hq
    rw [mem_shortestWalkFinset_iff] at hp hq
    rw [SimpleGraph.Walk.gain_neg, SimpleGraph.Walk.gain_neg, SimpleGraph.Walk.gain_one,
      SimpleGraph.Walk.gain_one, hp, hq]
  have hdc : IsDistanceCompatible φ := hdc_neg.switch hG ![1, Circle.exp (Real.pi / 2), -1]
  have hsw : (-1 : G.UnitGain).IsSwitchingEquiv φ :=
    ⟨![1, Circle.exp (Real.pi / 2), -1], rfl⟩
  have hanti : φ.IsAntiBalanced :=
    hsw.isAntiBalanced_iff.mp SimpleGraph.isAntiBalanced_neg_one_top_fin_three
  have hunb : ¬ φ.IsBalanced := fun hbal ↦
    SimpleGraph.not_isBalanced_neg_one_top_fin_three (hsw.isBalanced_iff.mpr hbal)
  have heq1 : (spectralRadius ℂ (gainDistLapMax φ)).toReal = G.distSignlessLapSpectralRadius :=
    (toReal_spectralRadius_gainDistLapMax_eq_distSignlessLapSpectralRadius_iff hG hdc).mpr
      ⟨rfl, hanti⟩
  have heq2 : (spectralRadius ℂ (gainDistLapMax φ)).toReal = 2 * (G.maxTransmission : ℝ) :=
    (toReal_spectralRadius_gainDistLapMax_eq_two_mul_maxTransmission_iff hG hdc).mpr ⟨rfl, hanti⟩
  have hval : (spectralRadius ℂ (gainDistLapMax φ)).toReal = 4 := by
    rw [heq2, SimpleGraph.maxTransmission_top]
    norm_num
  exact ⟨hG, inferInstance, hdc, hanti, hunb, heq1, heq2, hval⟩

end SignedGraphRemark

end Papers.arxiv_2507_21345
