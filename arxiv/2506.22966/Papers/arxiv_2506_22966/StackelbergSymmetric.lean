module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Jamróz and Rafał Kucharski,
   "Detection of coordinated fleet vehicles in route choice urban games. Part I. Inverse fleet
   assignment theory", arXiv:2506.22966 (v1), https://arxiv.org/abs/2506.22966. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Order.SaddlePoint
public import PaperLib.Optimization.GameTheory.ZeroSum
public import Papers.arxiv_2506_22966.BPRConvexity
public import Papers.arxiv_2506_22966.Stackelberg

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Symmetric Stackelberg Routing, Delay Oscillations, and Saddle-Point Coincidence

Symmetric two-route malicious Stackelberg vs. myopic and simultaneous Wardrop–Nash routing,
Corollary 50 delay-oscillation vs. myopic efficiency comparison, affine strict-convexity
sharpness counterexamples, mixed-fleet Nash equilibrium existence, and zero-sum group-HDV
saddle-point coincidence via `Mathlib.Order.SaddlePoint` and
`PaperLib.Optimization.GameTheory.ZeroSum`.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2506.22966»`:

* `Papers.«arxiv-2506.22966».routeFleetAssign_malicious_of_gt`,
  `Papers.«arxiv-2506.22966».routeFleetAssign_malicious_of_lt`,
  `Papers.«arxiv-2506.22966».not_exists_isPureWardropNashEq_malicious`,
  `Papers.«arxiv-2506.22966».isWardropUE_sub_symm_iff`,
  `Papers.«arxiv-2506.22966».expectedHDVTravelTime_pure_lt_corner_half`,
  `Papers.«arxiv-2506.22966».expectedHDVTravelTime_pure_sub_lt_corner_half`,
  `Papers.«arxiv-2506.22966».isMaliciousStackelbergEq_symm_exists_prob_Ioo`,
  `Papers.«arxiv-2506.22966».isMaliciousStackelbergEq_quadBPR_iff`: symmetric two-route
  malicious routing, pure-Nash non-existence, strict mixing, and `quadBPR` specialization.
* `Papers.«arxiv-2506.22966».route_delay_oscillation_stackelberg_vs_myopic`,
  `Papers.«arxiv-2506.22966».route_delay_oscillation_stackelberg_vs_myopic_quadBPR`: Corollary 50
  route-delay oscillation under optimal Stackelberg mixing vs. strict superiority of unbalanced
  myopic malicious routing, together with the `quadBPR` specialization.
* `Papers.«arxiv-2506.22966».isMixedWardropUE_affineBPR_iff`,
  `Papers.«arxiv-2506.22966».expectedHDVTravelTime_affineBPR_eq`,
  `Papers.«arxiv-2506.22966».isMaliciousStackelbergEq_affineBPR_dirac_half`,
  `Papers.«arxiv-2506.22966».isPureWardropNashEq_affineBPR_half`,
  `Papers.«arxiv-2506.22966».isMixedFleetPureHDVNashEq_symm`: affine strict-convexity sharpness
  counterexamples and mixed-fleet, pure-HDV Nash existence.
* `Papers.«arxiv-2506.22966».stackelberg_nash_coincidence`,
  `Papers.«arxiv-2506.22966».isSaddlePointOn_expectedHDVTravelTime_symm`: zero-sum saddle-point
  Stackelberg–Nash coincidence and minimax equality using `_root_.IsSaddlePointOn`,
  `GameTheory.maximinValue`, and `GameTheory.minimaxValue`.

## Source correspondence

Formalizes Example 47 (`\label{Ex_MixedStackelberg}`, `\label{eq_stackrouting}`), Remark 49
(`\label{Rem_context}`(i)–(iii)), and Corollary 50 of Appendix A (`\label{Sec_Stackelberg}`) of
`arXiv:2506.22966v1` under standard Lean axioms (see `Papers.«arxiv-2506.22966».Stackelberg` for
Section A.1 and Proposition 48):

* Example 47 (`\label{Ex_MixedStackelberg}`, `\label{eq_stackrouting}`):
  `expectedHDVTravelTime_pure_lt_corner_half`, `isMaliciousStackelbergEq_symm_exists_prob_Ioo`,
  `isMaliciousStackelbergEq_quadBPR_iff`, `not_exists_isPureWardropNashEq_malicious`.
* Remark 49 (`\label{Rem_context}`): `isWardropUE_sub_symm_iff`,
  `expectedHDVTravelTime_pure_sub_lt_corner_half` (i); `routeFleetAssign_malicious_of_gt`,
  `routeFleetAssign_malicious_of_lt` (ii); `stackelberg_nash_coincidence`,
  `isSaddlePointOn_expectedHDVTravelTime_symm` (iii).
* Corollary 50: `route_delay_oscillation_stackelberg_vs_myopic`,
  `route_delay_oscillation_stackelberg_vs_myopic_quadBPR`.

## Formalization notes

* **Strict-convexity requirement in `\label{Ex_MixedStackelberg}` and `\label{Rem_context}`(i)**:
  `\label{Ex_MixedStackelberg}` and `\label{Rem_context}`(i) assume only convexity of `t₁ = t₂`.
  For `affineBPR` (`x ↦ 1 + x`) with `0 < Q`, every mixture `p` with mean `m` induces equilibrium
  `vec2 ((1 - m) * Q) (m * Q)` and constant expected HDV travel time `Q * (1 + Q)`
  (`isMixedWardropUE_affineBPR_iff`, `expectedHDVTravelTime_affineBPR_eq`); hence pure interior
  `Measure.dirac (1 / 2)` and pure corners `Measure.dirac 0`, `Measure.dirac 1` are all optimal
  Stackelberg strategies (`isMaliciousStackelbergEq_affineBPR_dirac_half`), and
  `(vec2 (Q / 2) (Q / 2), vec2 (Q / 2) (Q / 2))` satisfies `IsPureWardropNashEq`
  (`isPureWardropNashEq_affineBPR_half`). Under `StrictConvexOn ℝ (Set.Ici 0)`, all claims hold.
* **Mixed-fleet, pure-HDV Nash equilibrium in `\label{Ex_MixedStackelberg}` (Section A.1)**:
  Section A.1 states that under pure HDV strategies, Nash equilibrium "(even for mixed fleet
  strategies) may not exist, see Example `\ref{Ex_MixedStackelberg}`", whereas
  `\label{Ex_MixedStackelberg}` rules out only pure fleet best responses. On two symmetric routes
  with continuous convex `t`, `(cornerMixMeasure (1 / 2), vec2 (qHDV / 2) (qHDV / 2))` satisfies
  `IsMixedFleetPureHDVNashEq` (`isMixedFleetPureHDVNashEq_symm`).
-/

@[expose] public section

namespace Papers.arxiv_2506_22966

open Filter Function MeasureTheory Set WithLp
open scoped Topology ENNReal

/-! ### 4. Symmetric two-route malicious routing, quadratic specialization, and Corollary 50 -/
section SymmetricMalicious

private lemma convex_combo_endpoints_ineq_gen {t : ℝ → ℝ} (hconv : StrictConvexOn ℝ (Set.Ici 0) t)
    {qCRV a b : ℝ} (hq : 0 < qCRV) (hb : 0 ≤ b) (hba : b < a) :
    t a + t (b + qCRV) < t b + t (a + qCRV) := by
  set L := a + qCRV - b
  have hL : 0 < L := by dsimp [L]; linarith
  have hne : a + qCRV - b ≠ 0 := by linarith
  have hsum : qCRV / L + (a - b) / L = 1 := by
    rw [← add_div, div_eq_one_iff_eq hL.ne']; dsimp [L]; ring
  have hc1 := hconv.2 (mem_Ici.mpr hb) (mem_Ici.mpr (by linarith)) (by linarith : b ≠ a + qCRV)
    (div_pos hq hL) (div_pos (sub_pos.mpr hba) hL) hsum
  have hc2 := hconv.2 (mem_Ici.mpr hb) (mem_Ici.mpr (by linarith)) (by linarith : b ≠ a + qCRV)
    (div_pos (sub_pos.mpr hba) hL) (div_pos hq hL) (by linarith)
  simp only [smul_eq_mul] at hc1 hc2
  rw [show qCRV / L * b + (a - b) / L * (a + qCRV) = a by dsimp [L]; field_simp [hne]; ring] at hc1
  rw [show (a - b) / L * b + qCRV / L * (a + qCRV) = b + qCRV by
    dsimp [L]; field_simp [hne]; ring] at hc2
  have hadd : t a + t (b + qCRV) <
      (qCRV / L + (a - b) / L) * t b + ((a - b) / L + qCRV / L) * t (a + qCRV) := by linarith
  rwa [hsum, show (a - b) / L + qCRV / L = 1 by linarith, one_mul, one_mul] at hadd

private lemma malicious_obj_strict_interior_gen {t : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Set.Ici 0) t) {qCRV a b x : ℝ} (hq : 0 < qCRV)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) (hx0 : 0 < x) (hxq : x < qCRV) :
    min (fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 a b) (vec2 qCRV 0))
        (fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 a b) (vec2 0 qCRV)) <
      fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 a b) (vec2 x (qCRV - x)) := by
  let g : ℝ → ℝ := fun u ↦ a * t (a + u) + b * t (b + (qCRV - u))
  have hg_eq : ∀ u : ℝ,
      fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 a b) (vec2 u (qCRV - u)) =
        -g u := fun u ↦ by
    simp [g, fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_two, singleLinkObj_def]
  have g_sc : StrictConvexOn ℝ (Set.Icc 0 qCRV) g := by
    refine ⟨convex_Icc 0 qCRV, fun u hu v hv huv α β hα hβ hαβ ↦ ?_⟩
    simp only [smul_eq_mul, g]
    have ht1 : t (a + (α * u + β * v)) < α * t (a + u) + β * t (a + v) := by
      rw [show a + (α * u + β * v) = α * (a + u) + β * (a + v) by linear_combination a * hαβ.symm]
      simpa [smul_eq_mul] using hconv.2 (mem_Ici.mpr (add_nonneg ha hu.1))
        (mem_Ici.mpr (add_nonneg ha hv.1)) (fun h ↦ huv (add_left_cancel h)) hα hβ hαβ
    have ht2 : t (b + (qCRV - (α * u + β * v))) <
        α * t (b + (qCRV - u)) + β * t (b + (qCRV - v)) := by
      rw [show b + (qCRV - (α * u + β * v)) = α * (b + (qCRV - u)) + β * (b + (qCRV - v)) by
        linear_combination (b + qCRV) * hαβ.symm]
      simpa [smul_eq_mul] using hconv.2 (mem_Ici.mpr (by linarith [hb, hu.2]))
        (mem_Ici.mpr (by linarith [hb, hv.2])) (fun h ↦ huv (by linarith)) hα hβ hαβ
    rcases lt_or_eq_of_le ha with ha_pos | rfl
    · linarith [mul_lt_mul_of_pos_left ht1 ha_pos, mul_le_mul_of_nonneg_left ht2.le hb]
    · linarith [mul_lt_mul_of_pos_left ht2 (by linarith : 0 < b)]
  have hw1 : 0 < 1 - x / qCRV := sub_pos.mpr ((div_lt_one hq).mpr hxq)
  have hw2 : 0 < x / qCRV := div_pos hx0 hq
  have hlt := g_sc.2 ⟨le_rfl, hq.le⟩ ⟨hq.le, le_rfl⟩ hq.ne hw1 hw2
    (sub_add_cancel (1 : ℝ) (x / qCRV))
  simp only [smul_eq_mul] at hlt
  rw [show (1 - x / qCRV) * 0 + x / qCRV * qCRV = x by field_simp [hq.ne']; ring] at hlt
  have hg_lt : g x < max (g 0) (g qCRV) := hlt.trans_le <| by
    nlinarith [le_max_left (g 0) (g qCRV), le_max_right (g 0) (g qCRV)]
  have hgq := hg_eq qCRV; have hg0 := hg_eq 0; have hgx := hg_eq x
  simp only [sub_self, sub_zero] at hgq hg0; rw [hgq, hg0, hgx]
  rcases le_total (g 0) (g qCRV) with h0q | hq0
  · rw [max_eq_right h0q] at hg_lt; rw [min_eq_left (neg_le_neg h0q)]; linarith
  · rw [max_eq_left hq0] at hg_lt; rw [min_eq_right (neg_le_neg hq0)]; linarith

/-- On two symmetric independent routes with strictly increasing, strictly convex delay `t` and
`0 < qCRV`, when `0 ≤ h₂ < h₁`, myopic malicious routing uniquely selects `{vec2 qCRV 0}`. -/
theorem routeFleetAssign_malicious_of_gt {qCRV h₁ h₂ : ℝ} (hq : 0 < qCRV)
    {t : ℝ → ℝ} (hmono : StrictMonoOn t (Set.Ici 0)) (hconv : StrictConvexOn ℝ (Set.Ici 0) t)
    (hh₂ : 0 ≤ h₂) (hlt : h₂ < h₁) :
    routeFleetAssign (-1) 0 qCRV (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 h₁ h₂) =
      {vec2 qCRV 0} := by
  have hh₁ : 0 ≤ h₁ := hh₂.trans hlt.le
  have hends : fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 h₁ h₂) (vec2 qCRV 0) <
      fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 h₁ h₂) (vec2 0 qCRV) := by
    simp only [fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_two, singleLinkObj_def,
      vec2_ofLp_zero, vec2_ofLp_one, mul_zero, add_zero, neg_mul, one_mul]
    have hdiff := convex_combo_endpoints_ineq_gen hconv hq hh₂ hlt
    have hmono_b : 0 < t (h₂ + qCRV) - t h₂ :=
      sub_pos.mpr (hmono (mem_Ici.mpr hh₂) (mem_Ici.mpr (by linarith)) (by linarith))
    linarith [mul_lt_mul_of_pos_right hlt hmono_b,
      mul_lt_mul_of_pos_left (by linarith : t (h₂ + qCRV) - t h₂ < t (h₁ + qCRV) - t h₁)
        (lt_of_le_of_lt hh₂ hlt)]
  rw [← restrictedRouteFleetAssign_feasibleFlows]
  refine restrictedRouteFleetAssign_eq_singleton_of_strict
    (by rw [mem_feasibleFlows_vec2_iff]; exact ⟨⟨hq.le, le_rfl⟩, add_zero qCRV⟩) fun f hf hne ↦ ?_
  obtain ⟨⟨fx0, fx1⟩, fsum, feq⟩ := feasible_fin2_eq hf
  have fx_lt : f.ofLp 0 < qCRV := lt_of_le_of_ne (by linarith)
    fun hxq ↦ hne (by rw [feq, hxq, sub_self])
  rcases eq_or_lt_of_le fx0 with fx0_eq | fx0_pos
  · rw [show f = vec2 0 qCRV by rw [feq, ← fx0_eq, sub_zero]]; exact hends
  · have hint := malicious_obj_strict_interior_gen hconv hq hh₁ hh₂ (by linarith) fx0_pos fx_lt
    rwa [min_eq_left hends.le, ← feq] at hint

/-- On two symmetric independent routes with strictly increasing, strictly convex delay `t` and
`0 < qCRV`, when `0 ≤ h₁ < h₂`, myopic malicious routing uniquely selects `{vec2 0 qCRV}`. -/
theorem routeFleetAssign_malicious_of_lt {qCRV h₁ h₂ : ℝ} (hq : 0 < qCRV)
    {t : ℝ → ℝ} (hmono : StrictMonoOn t (Set.Ici 0)) (hconv : StrictConvexOn ℝ (Set.Ici 0) t)
    (hh₁ : 0 ≤ h₁) (hlt : h₁ < h₂) :
    routeFleetAssign (-1) 0 qCRV (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 h₁ h₂) =
      {vec2 0 qCRV} := by
  have hobj : ∀ a b : ℝ, ∀ g : EuclideanSpace ℝ (Fin 2),
      fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t)
          (vec2 b a) (vec2 (g.ofLp 1) (g.ofLp 0)) =
        fleetObj (-1) 0 (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 a b) g := fun a b g ↦ by
    simp only [fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_two, singleLinkObj_def,
      vec2_ofLp_zero, vec2_ofLp_one]; ring
  have hfeas : ∀ g : EuclideanSpace ℝ (Fin 2),
      vec2 (g.ofLp 1) (g.ofLp 0) ∈ feasibleFlows (Fin 2) qCRV ↔ g ∈ feasibleFlows (Fin 2) qCRV := by
    intro g; rw [mem_feasibleFlows_vec2_iff, mem_feasibleFlows_iff, isNonnegFlow_iff,
      Fin.forall_fin_two, flowSum_def, Fin.sum_univ_two, and_comm (a := 0 ≤ g.ofLp 1),
      add_comm (g.ofLp 1)]
  have hswap : ∀ f,
      f ∈ routeFleetAssign (-1) 0 qCRV (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 h₁ h₂) ↔
        vec2 (f.ofLp 1) (f.ofLp 0) ∈
          routeFleetAssign (-1) 0 qCRV (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 h₂ h₁) := by
    intro f; simp only [mem_routeFleetAssign_iff_forall, hfeas, hobj]
    refine and_congr_right fun _ ↦ ⟨fun h f' hf' ↦ ?_, fun h f' hf' ↦ ?_⟩
    · have := h (vec2 (f'.ofLp 1) (f'.ofLp 0)) ((hfeas f').mpr hf'); rwa [hobj] at this
    · simpa [hobj] using h (vec2 (f'.ofLp 1) (f'.ofLp 0)) ((hfeas f').mpr hf')
  ext f; rw [hswap, routeFleetAssign_malicious_of_gt hq hmono hconv hh₁ hlt,
    Set.mem_singleton_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ by ext i; fin_cases i <;> [exact (vec2_eq_iff.mp h).2; exact (vec2_eq_iff.mp h).1],
    by rintro rfl; simp⟩

/-- Non-existence of pure-strategy simultaneous Wardrop–Nash equilibria on two symmetric
independent routes for any `0 < qHDV` and `0 < qCRV` under malicious fleet weights `(-1, 0)` and
strictly increasing, strictly convex route delay `t`. -/
theorem not_exists_isPureWardropNashEq_malicious {qHDV qCRV : ℝ}
    (hqHDV : 0 < qHDV) (hqCRV : 0 < qCRV) {t : ℝ → ℝ}
    (ht_mono : StrictMonoOn t (Set.Ici 0)) (ht_conv : StrictConvexOn ℝ (Set.Ici 0) t) :
    ¬ ∃ h f, IsPureWardropNashEq (-1) 0 qHDV qCRV (indepLinkDelayVec fun _ : Fin 2 ↦ t) h f := by
  rintro ⟨h, f, hf_br, hh_ue⟩
  obtain ⟨⟨hh0, hh1⟩, hsum, _⟩ := feasible_fin2_eq hh_ue.1
  obtain ⟨⟨hf0, hf1⟩, fsum, f_eq⟩ := feasible_fin2_eq hf_br.1
  have hh_vec : h = vec2 (h.ofLp 0) (h.ofLp 1) := by ext i; fin_cases i <;> simp
  have hf_corner : f = vec2 qCRV 0 ∨ f = vec2 0 qCRV := by
    rcases eq_or_lt_of_le hf0 with hf0_eq | hf0_pos
    · exact Or.inr (by rw [f_eq, ← hf0_eq, sub_zero])
    · rcases eq_or_lt_of_le (show f.ofLp 0 ≤ qCRV by linarith) with hfq_eq | hfq_lt
      · exact Or.inl (by rw [f_eq, hfq_eq, sub_self])
      · exfalso
        have hint := malicious_obj_strict_interior_gen ht_conv hqCRV hh0 hh1
          (by linarith) hf0_pos hfq_lt
        rw [← hh_vec, ← f_eq] at hint
        exact hint.not_ge (le_min
          (isMinOn_iff.mp hf_br.2 (vec2 qCRV 0)
            (by rw [mem_feasibleFlows_vec2_iff]; exact ⟨⟨hqCRV.le, le_rfl⟩, add_zero qCRV⟩))
          (isMinOn_iff.mp hf_br.2 (vec2 0 qCRV)
            (by rw [mem_feasibleFlows_vec2_iff]; exact ⟨⟨le_rfl, hqCRV.le⟩, zero_add qCRV⟩)))
  rcases hf_corner with rfl | rfl
  · have hh_ge : h.ofLp 1 ≤ h.ofLp 0 := by
      by_contra! hlt
      have hmem := (hh_vec ▸ routeFleetAssign_malicious_of_lt hqCRV ht_mono ht_conv hh0 hlt) ▸ hf_br
      linarith [(vec2_eq_iff.mp (Set.mem_singleton_iff.mp hmem)).1]
    have hue_le := hh_ue.2 0 1 (by linarith : 0 < h.ofLp 0)
    simp only [indepLinkDelayVec_ofLp_apply, PiLp.add_apply, vec2_ofLp_zero, vec2_ofLp_one,
      add_zero] at hue_le
    exact (ht_mono (mem_Ici.mpr hh1) (mem_Ici.mpr (by linarith)) (by linarith)).not_ge hue_le
  · have hh_ge : h.ofLp 0 ≤ h.ofLp 1 := by
      by_contra! hlt
      have hmem := (hh_vec ▸ routeFleetAssign_malicious_of_gt hqCRV ht_mono ht_conv hh1 hlt) ▸ hf_br
      linarith [(vec2_eq_iff.mp (Set.mem_singleton_iff.mp hmem)).1]
    have hue_le := hh_ue.2 1 0 (by linarith : 0 < h.ofLp 1)
    simp only [indepLinkDelayVec_ofLp_apply, PiLp.add_apply, vec2_ofLp_zero, vec2_ofLp_one,
      add_zero] at hue_le
    exact (ht_mono (mem_Ici.mpr hh0) (mem_Ici.mpr (by linarith)) (by linarith)).not_ge hue_le

/-- On two symmetric independent routes with strictly increasing delay `t` on `Set.Ici 0` and any
pure fleet strategy `f ∈ feasibleFlows (Fin 2) Q`, the unique induced pure Wardrop user equilibrium
is `vec2 Q Q - f`. -/
theorem isWardropUE_sub_symm_iff {Q : ℝ} {t : ℝ → ℝ} (ht_mono : StrictMonoOn t (Set.Ici 0))
    {f h : EuclideanSpace ℝ (Fin 2)} (hf : f ∈ feasibleFlows (Fin 2) Q) :
    IsWardropUE Q (indepLinkDelayVec fun _ : Fin 2 ↦ t) f h ↔ h = vec2 Q Q - f := by
  obtain ⟨⟨hf0, hf1⟩, fsum, _⟩ := feasible_fin2_eq hf
  have hsub_ue : IsWardropUE Q (indepLinkDelayVec fun _ : Fin 2 ↦ t) f (vec2 Q Q - f) := by
    refine ⟨⟨isNonnegFlow_iff.mpr ?_, by rw [flowSum_sub, flowSum_vec2, hf.2]; ring⟩,
      fun r s _ ↦ by rw [sub_add_cancel]; fin_cases r <;> fin_cases s <;> simp⟩
    rw [Fin.forall_fin_two]; simp; constructor <;> linarith
  refine ⟨fun hue ↦ ?_, fun heq ↦ heq ▸ hsub_ue⟩
  obtain ⟨⟨hh0, hh1⟩, hsum, _⟩ := feasible_fin2_eq hue.1; ext i
  suffices h0 : h.ofLp 0 = Q - f.ofLp 0 by fin_cases i <;> [simpa using h0; (simp; linarith)]
  rcases lt_trichotomy (h.ofLp 0) (Q - f.ofLp 0) with hlt | heq | hgt
  · have hle := hue.2 1 0 (by linarith : 0 < h.ofLp 1)
    simp only [indepLinkDelayVec_ofLp_apply, PiLp.add_apply] at hle
    exact ((ht_mono (mem_Ici.mpr (add_nonneg hh0 hf0))
      (mem_Ici.mpr (add_nonneg hh1 hf1)) (by linarith)).not_ge hle).elim
  · exact heq
  · have hle := hue.2 0 1 (by linarith : 0 < h.ofLp 0)
    simp only [indepLinkDelayVec_ofLp_apply, PiLp.add_apply] at hle
    exact ((ht_mono (mem_Ici.mpr (add_nonneg hh1 hf1))
      (mem_Ici.mpr (add_nonneg hh0 hf0)) (by linarith)).not_ge hle).elim

/-- Pure corner fleet strategies yield expected HDV travel time `Q * t Q`, strictly smaller than
`Q * ((t (Q / 2) + t (3 * Q / 2)) / 2)` under `cornerMixMeasure (1 / 2)` when `0 < Q` and `t` is
strictly convex on `Set.Ici 0`. -/
theorem expectedHDVTravelTime_pure_lt_corner_half {Q : ℝ} (hQ : 0 < Q) {t : ℝ → ℝ}
    (ht_conv : StrictConvexOn ℝ (Set.Ici 0) t) :
    expectedHDVTravelTime Q t t (cornerMixMeasure 0) (vec2 0 Q) = Q * t Q ∧
      expectedHDVTravelTime Q t t (cornerMixMeasure 1) (vec2 Q 0) = Q * t Q ∧
      expectedHDVTravelTime Q t t (cornerMixMeasure (1 / 2)) (vec2 (Q / 2) (Q / 2)) =
        Q * ((t (Q / 2) + t (3 * Q / 2)) / 2) ∧
      Q * t Q < expectedHDVTravelTime Q t t (cornerMixMeasure (1 / 2)) (vec2 (Q / 2) (Q / 2)) := by
  have hhalf : expectedHDVTravelTime Q t t (cornerMixMeasure (1 / 2)) (vec2 (Q / 2) (Q / 2)) =
      Q * ((t (Q / 2) + t (3 * Q / 2)) / 2) := by
    rw [expectedHDVTravelTime_cornerMixMeasure (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1),
      vec2_ofLp_zero, vec2_ofLp_one, show Q / 2 + Q = 3 * Q / 2 by ring]; ring
  refine ⟨by rw [expectedHDVTravelTime_cornerMixMeasure ⟨le_rfl, zero_le_one⟩]; simp,
    by rw [expectedHDVTravelTime_cornerMixMeasure ⟨zero_le_one, le_rfl⟩]; simp, hhalf, hhalf ▸ ?_⟩
  have hlt := ht_conv.2 (mem_Ici.mpr (by positivity : 0 ≤ Q / 2))
    (mem_Ici.mpr (by positivity : 0 ≤ 3 * Q / 2)) (by linarith : Q / 2 ≠ 3 * Q / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  rw [show 1 / 2 * (Q / 2) + 1 / 2 * (3 * Q / 2) = Q by ring] at hlt
  exact mul_lt_mul_of_pos_left (by linarith) hQ

/-- Every pure fleet strategy `f ∈ feasibleFlows (Fin 2) Q` (`0 < Q`) induces equilibrium HDV
travel time `Q * t Q`, strictly dominated by `cornerMixMeasure (1 / 2)` when `t` is strictly convex
on `Set.Ici 0`. -/
theorem expectedHDVTravelTime_pure_sub_lt_corner_half {Q : ℝ} (hQ : 0 < Q) {t : ℝ → ℝ}
    (ht_conv : StrictConvexOn ℝ (Set.Ici 0) t) {f : EuclideanSpace ℝ (Fin 2)}
    (hf : f ∈ feasibleFlows (Fin 2) Q) :
    totalTravelTime (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 Q Q - f) (vec2 Q Q - f + f) =
        Q * t Q ∧
      totalTravelTime (indepLinkDelayVec fun _ : Fin 2 ↦ t) (vec2 Q Q - f) (vec2 Q Q - f + f) <
        expectedHDVTravelTime Q t t (cornerMixMeasure (1 / 2)) (vec2 (Q / 2) (Q / 2)) := by
  obtain ⟨_, fsum, _⟩ := feasible_fin2_eq hf
  have htot : totalTravelTime (indepLinkDelayVec fun _ : Fin 2 ↦ t)
      (vec2 Q Q - f) (vec2 Q Q - f + f) = Q * t Q := by
    rw [sub_add_cancel, totalTravelTime_eq_sum, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, indepLinkDelayVec_ofLp_apply, vec2_ofLp_zero, vec2_ofLp_one]
    linear_combination -t Q * fsum
  exact ⟨htot, htot ▸ (expectedHDVTravelTime_pure_lt_corner_half hQ ht_conv).2.2.2⟩

/-- On two symmetric independent routes with `qHDV = qCRV = Q > 0` and continuous, strictly
increasing, strictly convex delay `t`, every optimal malicious Stackelberg equilibrium `(μ, h)` has
`μ = cornerMixMeasure (1 - p)` for a strictly mixed probability `p ∈ Set.Ioo 0 1`, with unique
induced equilibrium `h` carrying positive HDV flow on both routes. -/
theorem isMaliciousStackelbergEq_symm_exists_prob_Ioo {Q : ℝ} (hQ : 0 < Q) {t : ℝ → ℝ}
    (ht_cont : ContinuousOn t (Set.Ici 0)) (ht_mono : StrictMonoOn t (Set.Ici 0))
    (ht_conv : StrictConvexOn ℝ (Set.Ici 0) t)
    {μ : Measure ℝ} {h : EuclideanSpace ℝ (Fin 2)} (heq : IsMaliciousStackelbergEq Q Q t t μ h) :
    ∃ p ∈ Set.Ioo (0 : ℝ) 1, μ = cornerMixMeasure (1 - p) ∧
      (∃! h', IsMixedWardropUE Q Q t t μ h') ∧ 0 < h.ofLp 0 ∧ 0 < h.ofLp 1 := by
  obtain ⟨_, k, hk_Icc, rfl⟩ := isMaliciousStackelbergEq_supported_on_corners
    hQ hQ ht_cont ht_cont ht_mono ht_mono ht_conv ht_conv heq
  obtain ⟨h0_val, h1_val, _, hstrict_half⟩ := expectedHDVTravelTime_pure_lt_corner_half hQ ht_conv
  have hk_half : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hue_half : IsMixedWardropUE Q Q t t (cornerMixMeasure (1 / 2)) (vec2 (Q / 2) (Q / 2)) := by
    refine ⟨by rw [mem_feasibleFlows_vec2_iff]; exact ⟨⟨by positivity, by positivity⟩, by ring⟩,
      fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      { rw [vec2_ofLp_zero, vec2_ofLp_one, expectedRoute1Delay_cornerMixMeasure hk_half,
          expectedRoute2Delay_cornerMixMeasure hk_half]; linarith }
  have hle_opt := heq.2.2 (cornerMixMeasure (1 / 2)) (vec2 (Q / 2) (Q / 2))
    (isFleetMixMeasure_cornerMixMeasure hk_half) hue_half
  have hk_ne0 : k ≠ 0 := by
    rintro rfl
    have hh_eq := (isMixedWardropUE_iff_eq_of_mem hQ.le hQ.le ht_cont ht_cont ht_mono ht_mono
      (isFleetMixMeasure_cornerMixMeasure ⟨le_rfl, zero_le_one⟩)
      ⟨by rw [mem_feasibleFlows_vec2_iff]; exact ⟨⟨le_rfl, hQ.le⟩, zero_add Q⟩,
        by simp, fun _ ↦ by simp⟩).mp heq.2.1
    rw [hh_eq, h0_val] at hle_opt; exact hstrict_half.not_ge hle_opt
  have hk_ne1 : k ≠ 1 := by
    rintro rfl
    have hh_eq := (isMixedWardropUE_iff_eq_of_mem hQ.le hQ.le ht_cont ht_cont ht_mono ht_mono
      (isFleetMixMeasure_cornerMixMeasure ⟨zero_le_one, le_rfl⟩)
      ⟨by rw [mem_feasibleFlows_vec2_iff]; exact ⟨⟨hQ.le, le_rfl⟩, add_zero Q⟩,
        fun _ ↦ by simp, by simp⟩).mp heq.2.1
    rw [hh_eq, h1_val] at hle_opt; exact hstrict_half.not_ge hle_opt
  have hk_Ioo : k ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hk_Icc.1 (Ne.symm hk_ne0), lt_of_le_of_ne hk_Icc.2 hk_ne1⟩
  obtain ⟨⟨hh0, hh1⟩, hsum, _⟩ := feasible_fin2_eq heq.2.1.1
  have ht0_lt : t 0 < t (2 * Q) :=
    ht_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by positivity)) (by positivity)
  have hh0_pos : 0 < h.ofLp 0 := lt_of_le_of_ne hh0 fun hh0_eq ↦ by
    have hle := heq.2.1.2.2 (by linarith : 0 < h.ofLp 1)
    rw [expectedRoute1Delay_cornerMixMeasure hk_Icc, expectedRoute2Delay_cornerMixMeasure hk_Icc,
      ← hh0_eq, show h.ofLp 1 = Q by linarith, zero_add, show Q + Q = 2 * Q by ring] at hle
    nlinarith [hk_Ioo.1]
  have hh1_pos : 0 < h.ofLp 1 := lt_of_le_of_ne hh1 fun hh1_eq ↦ by
    have hle := heq.2.1.2.1 hh0_pos
    rw [expectedRoute1Delay_cornerMixMeasure hk_Icc, expectedRoute2Delay_cornerMixMeasure hk_Icc,
      ← hh1_eq, show h.ofLp 0 = Q by linarith, zero_add, show Q + Q = 2 * Q by ring] at hle
    nlinarith [sub_pos.mpr hk_Ioo.2]
  exact ⟨1 - k, ⟨sub_pos.mpr hk_Ioo.2, by linarith [hk_Ioo.1]⟩, by rw [sub_sub_cancel],
    existsUnique_isMixedWardropUE hQ.le hQ.le ht_cont ht_cont ht_mono ht_mono heq.1,
    hh0_pos, hh1_pos⟩

private lemma quadBPR_strict_props :
    ContinuousOn quadBPR (Set.Ici 0) ∧
      StrictMonoOn quadBPR (Set.Ici 0) ∧
      StrictConvexOn ℝ (Set.Ici 0) quadBPR := by
  refine ⟨(by fun_prop : Continuous fun x : ℝ ↦ 1 + x ^ 2).continuousOn.congr fun x _ ↦
      quadBPR_apply x,
    fun x hx y _ hxy ↦ by simp only [quadBPR_apply]; nlinarith [mem_Ici.mp hx],
    ⟨convex_Ici 0, fun x _ y _ hne a b ha hb hab ↦ by
      simp only [smul_eq_mul, quadBPR_apply]
      have hdiff : a * (1 + x ^ 2) + b * (1 + y ^ 2) - (1 + (a * x + b * y) ^ 2) =
          a * b * (x - y) ^ 2 := by linear_combination (1 - a * x ^ 2 - b * y ^ 2) * hab
      linarith [mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]⟩⟩

/-- Under quadratic BPR delays `quadBPR x = 1 + x ^ 2` with `qHDV = qCRV = Q > 0`, `(p, h)` is an
optimal malicious Stackelberg equilibrium if and only if `p = cornerMixMeasure (1 / 2)` and
`h = vec2 (Q / 2) (Q / 2)`. -/
theorem isMaliciousStackelbergEq_quadBPR_iff {Q : ℝ} (hQ : 0 < Q)
    {p : Measure ℝ} {h : EuclideanSpace ℝ (Fin 2)} :
    IsMaliciousStackelbergEq Q Q quadBPR quadBPR p h ↔
      p = cornerMixMeasure (1 / 2) ∧ h = vec2 (Q / 2) (Q / 2) := by
  obtain ⟨ht_cont, ht_mono, ht_conv⟩ := quadBPR_strict_props
  have hcorner_ue : ∀ k ∈ Set.Icc (0 : ℝ) 1, ∀ h',
      IsMixedWardropUE Q Q quadBPR quadBPR (cornerMixMeasure k) h' ↔
        h' = vec2 (k * Q) ((1 - k) * Q) := fun k hk h' ↦ by
    refine isMixedWardropUE_iff_eq_of_mem hQ.le hQ.le ht_cont ht_cont ht_mono ht_mono
      (isFleetMixMeasure_cornerMixMeasure hk)
      ⟨by rw [mem_feasibleFlows_vec2_iff]
          exact ⟨⟨mul_nonneg hk.1 hQ.le, mul_nonneg (sub_nonneg.mpr hk.2) hQ.le⟩, by ring⟩,
        fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      { rw [vec2_ofLp_zero, vec2_ofLp_one, expectedRoute1Delay_cornerMixMeasure hk,
          expectedRoute2Delay_cornerMixMeasure hk]; simp only [quadBPR_apply]; linarith }
  have hcorner_val : ∀ k ∈ Set.Icc (0 : ℝ) 1,
      expectedHDVTravelTime Q quadBPR quadBPR (cornerMixMeasure k) (vec2 (k * Q) ((1 - k) * Q)) =
        Q * (1 + (5 / 4 : ℝ) * Q ^ 2) - Q ^ 3 * (k - 1 / 2) ^ 2 := fun k hk ↦ by
    rw [expectedHDVTravelTime_cornerMixMeasure hk, vec2_ofLp_zero, vec2_ofLp_one,
      quadBPR_apply, quadBPR_apply, quadBPR_apply, quadBPR_apply]; ring
  have hk_half : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hhalf_vec : vec2 ((1 / 2 : ℝ) * Q) ((1 - (1 / 2 : ℝ)) * Q) = vec2 (Q / 2) (Q / 2) := by
    rw [vec2_eq_iff]; constructor <;> ring
  have hhalf_eq : IsMaliciousStackelbergEq Q Q quadBPR quadBPR
      (cornerMixMeasure (1 / 2)) (vec2 (Q / 2) (Q / 2)) := by
    refine ⟨isFleetMixMeasure_cornerMixMeasure hk_half,
      hhalf_vec ▸ (hcorner_ue (1 / 2) hk_half _).mpr rfl, fun p' h' hp' hh' ↦ ?_⟩
    by_cases hp'_int : p' (Set.Ioo 0 1) = 0
    · obtain ⟨hk', hp'_eq⟩ := hp'.eq_cornerMixMeasure_of_measure_Ioo_eq_zero hp'_int
      rw [hp'_eq] at hh' ⊢
      rw [(hcorner_ue _ hk' h').mp hh', hcorner_val _ hk', ← hhalf_vec, hcorner_val _ hk_half]
      linarith [show 0 ≤ Q ^ 3 * ((p' {0}).toReal - 1 / 2) ^ 2 by positivity]
    · obtain ⟨k', hk'_Ioo, hue_k', hlt⟩ := exists_cornerMixMeasure_strict_dominates
        hQ hQ ht_cont ht_cont ht_mono ht_mono ht_conv ht_conv hp' hp'_int hh'
      have hk'_Icc := Ioo_subset_Icc_self hk'_Ioo
      rw [(hcorner_ue _ hk'_Icc h').mp hue_k', hcorner_val _ hk'_Icc] at hlt
      rw [(hcorner_ue _ hk'_Icc h').mp hue_k', ← hhalf_vec, hcorner_val _ hk_half]
      linarith [show 0 ≤ Q ^ 3 * (k' - 1 / 2) ^ 2 by positivity]
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; exact hhalf_eq⟩
  obtain ⟨_, k, hk_Icc, rfl⟩ := isMaliciousStackelbergEq_supported_on_corners
    hQ hQ ht_cont ht_cont ht_mono ht_mono ht_conv ht_conv heq
  have hh_eq := (hcorner_ue k hk_Icc h).mp heq.2.1
  have hle := heq.2.2 (cornerMixMeasure (1 / 2)) (vec2 (Q / 2) (Q / 2)) hhalf_eq.1 hhalf_eq.2.1
  rw [hh_eq, hcorner_val k hk_Icc, ← hhalf_vec, hcorner_val (1 / 2) hk_half] at hle
  have hk_eq : k = 1 / 2 := by
    have hsq : (k - 1 / 2) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) (by positivity : 0 < Q ^ 3)
    linarith [sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))]
  subst hk_eq; exact ⟨rfl, hh_eq.trans hhalf_vec⟩

private lemma cornerMixMeasure_singleton_zero_one (k : ℝ) :
    (cornerMixMeasure k) {0} = ENNReal.ofReal k ∧
      (cornerMixMeasure k) {1} = ENNReal.ofReal (1 - k) := by
  have hne01 : (0 : ℝ) ∉ ({1} : Set ℝ) := by norm_num
  have hne10 : (1 : ℝ) ∉ ({0} : Set ℝ) := by norm_num
  constructor
  · rw [cornerMixMeasure_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [Set.mem_singleton_iff, hne10]
  · rw [cornerMixMeasure_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [Set.mem_singleton_iff, hne01]

private lemma malicious_unbalanced_totalTravelTime_gt_symm {Q a b : ℝ} (hQ : 0 < Q)
    {t : ℝ → ℝ} (ht_mono : StrictMonoOn t (Set.Ici 0)) (ht_conv : ConvexOn ℝ (Set.Ici 0) t)
    (hb : 0 ≤ b) (hab : a + b = Q) (hba : b < a) :
    (Q / 2) * (t (Q / 2) + t (3 * Q / 2)) < a * t (a + Q) + b * t b := by
  set δ : ℝ := (a - b) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have ha_eq : a = Q / 2 + δ := by dsimp [δ]; linarith
  have hb_eq : b = Q / 2 - δ := by dsimp [δ]; linarith
  have haQ_eq : a + Q = 3 * Q / 2 + δ := by linarith
  set x₁ : ℝ := Q / 2 - δ
  set x₂ : ℝ := Q / 2
  set x₃ : ℝ := 3 * Q / 2
  set x₄ : ℝ := 3 * Q / 2 + δ
  have hx₁ : x₁ ∈ Set.Ici (0 : ℝ) := mem_Ici.mpr (by linarith)
  have hx₄ : x₄ ∈ Set.Ici (0 : ℝ) := mem_Ici.mpr (by positivity)
  set L : ℝ := Q + 2 * δ
  have hL : 0 < L := by dsimp [L]; positivity
  have hw1 : 0 ≤ (Q + δ) / L := div_nonneg (by positivity) hL.le
  have hw2 : 0 ≤ δ / L := div_nonneg hδ.le hL.le
  have hwsum : (Q + δ) / L + δ / L = 1 := by
    rw [← add_div, div_eq_one_iff_eq hL.ne']; dsimp [L]; ring
  have hc2 := ht_conv.2 hx₁ hx₄ hw1 hw2 hwsum
  have hc3 := ht_conv.2 hx₁ hx₄ hw2 hw1 (by linarith)
  simp only [smul_eq_mul] at hc2 hc3
  rw [show (Q + δ) / L * x₁ + δ / L * x₄ = x₂ by
    dsimp [L, x₁, x₂, x₄]; field_simp; ring] at hc2
  rw [show δ / L * x₁ + (Q + δ) / L * x₄ = x₃ by
    dsimp [L, x₁, x₃, x₄]; field_simp; ring] at hc3
  have hadd : t x₂ + t x₃ ≤ ((Q + δ) / L + δ / L) * t x₁ + (δ / L + (Q + δ) / L) * t x₄ := by
    linarith
  rw [hwsum, show δ / L + (Q + δ) / L = 1 by linarith, one_mul, one_mul] at hadd
  have hslope : t x₂ - t x₁ ≤ t x₄ - t x₃ := by linarith
  have hjump : t x₁ < t x₄ := ht_mono hx₁ hx₄ (by dsimp [x₁, x₄]; linarith)
  have hid : a * t (a + Q) + b * t b - (Q / 2) * (t (Q / 2) + t (3 * Q / 2)) =
      (Q / 2) * ((t x₄ - t x₃) - (t x₂ - t x₁)) + δ * (t x₄ - t x₁) := by
    rw [haQ_eq, ha_eq, hb_eq]; dsimp only [x₁, x₂, x₃, x₄]; ring
  have ht1 : 0 ≤ (Q / 2) * ((t x₄ - t x₃) - (t x₂ - t x₁)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hslope)
  have ht2 : 0 < δ * (t x₄ - t x₁) := mul_pos hδ (sub_pos.mpr hjump)
  dsimp only [x₂, x₃] at hid ht1 ⊢
  linarith

/-- **Corollary 50**: On two symmetric independent routes with `qHDV = qCRV = Q > 0` and
continuous, strictly increasing, strictly convex route delay `t` on `Set.Ici 0`:
(a) any optimal malicious Stackelberg equilibrium `(μ, h)` mixes over both corner splits
`cornerMixMeasure (1 - p)` (`p ∈ Set.Ioo 0 1`) with strictly positive mass on both endpoints and
causes strict route-delay jumps `t (h.ofLp r) < t (h.ofLp r + Q)` on every route `r : Fin 2`;
(b) conversely, at any unbalanced HDV state `h ∈ feasibleFlows (Fin 2) Q` (`h.ofLp 0 ≠ h.ofLp 1`),
myopic malicious routing uniquely selects a pure corner `{f₀}` whose realized total HDV travel
time strictly exceeds the symmetric balanced Stackelberg benchmark
`(Q / 2) * (t (Q / 2) + t (3 * Q / 2))`. -/
theorem route_delay_oscillation_stackelberg_vs_myopic {Q : ℝ} (hQ : 0 < Q)
    {t : ℝ → ℝ} (ht_cont : ContinuousOn t (Set.Ici 0)) (ht_mono : StrictMonoOn t (Set.Ici 0))
    (ht_conv : StrictConvexOn ℝ (Set.Ici 0) t) :
    (∀ {μ : Measure ℝ} {h : EuclideanSpace ℝ (Fin 2)},
      IsMaliciousStackelbergEq Q Q t t μ h →
        ∃ p ∈ Set.Ioo (0 : ℝ) 1, μ = cornerMixMeasure (1 - p) ∧
          0 < h.ofLp 0 ∧ 0 < h.ofLp 1 ∧
          μ {1} = ENNReal.ofReal p ∧ μ {1} ≠ 0 ∧
          μ {0} = ENNReal.ofReal (1 - p) ∧ μ {0} ≠ 0 ∧
          ∀ r : Fin 2, t (h.ofLp r) < t (h.ofLp r + Q)) ∧
    (∀ {h : EuclideanSpace ℝ (Fin 2)},
      h ∈ feasibleFlows (Fin 2) Q → h.ofLp 0 ≠ h.ofLp 1 →
        ∃ f₀, (f₀ = vec2 Q 0 ∨ f₀ = vec2 0 Q) ∧
          routeFleetAssign (-1) 0 Q (indepLinkDelayVec fun _ : Fin 2 ↦ t) h = {f₀} ∧
          (Q / 2) * (t (Q / 2) + t (3 * Q / 2)) <
            totalTravelTime (indepLinkDelayVec fun _ : Fin 2 ↦ t) h (h + f₀)) := by
  constructor
  · intro μ h heq
    obtain ⟨p, hp, rfl, _, hh0, hh1⟩ :=
      isMaliciousStackelbergEq_symm_exists_prob_Ioo hQ ht_cont ht_mono ht_conv heq
    obtain ⟨h0_mass, h1_mass⟩ := cornerMixMeasure_singleton_zero_one (1 - p)
    rw [sub_sub_cancel] at h1_mass
    refine ⟨p, hp, rfl, hh0, hh1, h1_mass, ?_, h0_mass, ?_, fun r ↦ ?_⟩
    · rw [h1_mass]; exact (ENNReal.ofReal_pos.mpr hp.1).ne'
    · rw [h0_mass]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp.2)).ne'
    · have hhr : 0 ≤ h.ofLp r := by fin_cases r <;> [exact hh0.le; exact hh1.le]
      exact ht_mono (mem_Ici.mpr hhr) (mem_Ici.mpr (add_nonneg hhr hQ.le))
        (lt_add_of_pos_right _ hQ)
  · intro h hh hne
    obtain ⟨⟨hh0, hh1⟩, hsum, _⟩ := feasible_fin2_eq hh
    have hh_vec : h = vec2 (h.ofLp 0) (h.ofLp 1) := by ext i; fin_cases i <;> simp
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨vec2 0 Q, Or.inr rfl, ?_, ?_⟩
      · rw [hh_vec]; exact routeFleetAssign_malicious_of_lt hQ ht_mono ht_conv hh0 hlt
      · have htot : totalTravelTime (indepLinkDelayVec fun _ : Fin 2 ↦ t) h (h + vec2 0 Q) =
            h.ofLp 1 * t (h.ofLp 1 + Q) + h.ofLp 0 * t (h.ofLp 0) := by
          rw [totalTravelTime_eq_sum, Fin.sum_univ_two]
          simp only [PiLp.add_apply, indepLinkDelayVec_ofLp_apply, vec2_ofLp_zero, vec2_ofLp_one,
            add_zero]
          ring
        rw [htot]
        exact malicious_unbalanced_totalTravelTime_gt_symm hQ ht_mono ht_conv.convexOn hh0
          (by linarith) hlt
    · refine ⟨vec2 Q 0, Or.inl rfl, ?_, ?_⟩
      · rw [hh_vec]; exact routeFleetAssign_malicious_of_gt hQ ht_mono ht_conv hh1 hgt
      · have htot : totalTravelTime (indepLinkDelayVec fun _ : Fin 2 ↦ t) h (h + vec2 Q 0) =
            h.ofLp 0 * t (h.ofLp 0 + Q) + h.ofLp 1 * t (h.ofLp 1) := by
          rw [totalTravelTime_eq_sum, Fin.sum_univ_two]
          simp only [PiLp.add_apply, indepLinkDelayVec_ofLp_apply, vec2_ofLp_zero, vec2_ofLp_one,
            add_zero]
        rw [htot]
        exact malicious_unbalanced_totalTravelTime_gt_symm hQ ht_mono ht_conv.convexOn hh1
          hsum hgt

/-- Quadratic BPR specialization of Corollary 50: for `0 < Q` and `quadBPR x = 1 + x ^ 2`,
`(cornerMixMeasure (1 / 2), vec2 (Q / 2) (Q / 2))` is the unique optimal malicious Stackelberg
equilibrium (mixing equally across both corners and causing strict route-delay jumps), whereas for
every unbalanced HDV state `h ∈ feasibleFlows (Fin 2) Q` with `h.ofLp 0 ≠ h.ofLp 1`, myopic
malicious routing uniquely selects a pure corner `{f₀}` whose realized total HDV travel time
strictly exceeds the Stackelberg optimum. -/
theorem route_delay_oscillation_stackelberg_vs_myopic_quadBPR {Q : ℝ} (hQ : 0 < Q)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ∈ feasibleFlows (Fin 2) Q) (hne : h.ofLp 0 ≠ h.ofLp 1) :
    IsMaliciousStackelbergEq Q Q quadBPR quadBPR
        (cornerMixMeasure (1 / 2)) (vec2 (Q / 2) (Q / 2)) ∧
      (∀ μ' h', IsMaliciousStackelbergEq Q Q quadBPR quadBPR μ' h' →
        μ' = cornerMixMeasure (1 / 2) ∧ h' = vec2 (Q / 2) (Q / 2)) ∧
      (∀ r : Fin 2, quadBPR ((vec2 (Q / 2) (Q / 2)).ofLp r) <
        quadBPR ((vec2 (Q / 2) (Q / 2)).ofLp r + Q)) ∧
      ∃ f₀, (f₀ = vec2 Q 0 ∨ f₀ = vec2 0 Q) ∧
        routeFleetAssign (-1) 0 Q (indepLinkDelayVec fun _ : Fin 2 ↦ quadBPR) h = {f₀} ∧
        expectedHDVTravelTime Q quadBPR quadBPR
            (cornerMixMeasure (1 / 2)) (vec2 (Q / 2) (Q / 2)) <
          totalTravelTime (indepLinkDelayVec fun _ : Fin 2 ↦ quadBPR) h (h + f₀) := by
  obtain ⟨ht_cont, ht_mono, ht_conv⟩ := quadBPR_strict_props
  have hst : IsMaliciousStackelbergEq Q Q quadBPR quadBPR
      (cornerMixMeasure (1 / 2)) (vec2 (Q / 2) (Q / 2)) :=
    (isMaliciousStackelbergEq_quadBPR_iff hQ).mpr ⟨rfl, rfl⟩
  have huniq : ∀ μ' h', IsMaliciousStackelbergEq Q Q quadBPR quadBPR μ' h' →
      μ' = cornerMixMeasure (1 / 2) ∧ h' = vec2 (Q / 2) (Q / 2) :=
    fun _ _ h' ↦ (isMaliciousStackelbergEq_quadBPR_iff hQ).mp h'
  have hval : expectedHDVTravelTime Q quadBPR quadBPR
      (cornerMixMeasure (1 / 2)) (vec2 (Q / 2) (Q / 2)) =
      (Q / 2) * (quadBPR (Q / 2) + quadBPR (3 * Q / 2)) := by
    rw [(expectedHDVTravelTime_pure_lt_corner_half hQ ht_conv).2.2.1]; ring
  obtain ⟨_, _, _, _, _, _, _, _, _, hjump⟩ :=
    (route_delay_oscillation_stackelberg_vs_myopic hQ ht_cont ht_mono ht_conv).1 hst
  obtain ⟨f₀, hf₀_or, hassign, hgt⟩ :=
    (route_delay_oscillation_stackelberg_vs_myopic hQ ht_cont ht_mono ht_conv).2 hh hne
  exact ⟨hst, huniq, hjump, f₀, hf₀_or, hassign, hval ▸ hgt⟩
end SymmetricMalicious

/-! ### 5. Affine convexity sharpness and mixed-fleet Nash existence -/
section SharpnessAndCounterexamples

private lemma affineBPR_props :
    ContDiff ℝ (⊤ : ℕ∞) affineBPR ∧ StrictMono affineBPR ∧ ConvexOn ℝ (Set.Ici 0) affineBPR := by
  refine ⟨by change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ 1 + x); exact contDiff_const.add contDiff_id,
    fun x y hxy ↦ by simp only [affineBPR_apply]; linarith,
    ⟨convex_Ici 0, fun x _ y _ a b _ _ hab ↦ by simp only [smul_eq_mul, affineBPR_apply]; linarith⟩⟩

private lemma expectedRouteDelays_affineBPR {Q h₁ h₂ : ℝ} {p : Measure ℝ}
    (hp : IsFleetMixMeasure p) :
    expectedRoute1Delay affineBPR Q p h₁ = 1 + h₁ + (∫ α in Set.Icc 0 1, α ∂p) * Q ∧
      expectedRoute2Delay affineBPR Q p h₂ = 1 + h₂ + (1 - ∫ α in Set.Icc 0 1, α ∂p) * Q := by
  have hprob := hp.1
  have hi_id : IntegrableOn (fun α : ℝ ↦ α) (Set.Icc 0 1) p := continuous_id.integrableOn_Icc
  have hi_1id : IntegrableOn (fun α : ℝ ↦ 1 - α) (Set.Icc 0 1) p :=
    (by fun_prop : Continuous fun α : ℝ ↦ 1 - α).integrableOn_Icc
  exact ⟨by rw [expectedRoute1Delay_def, show (fun α ↦ affineBPR (h₁ + α * Q)) =
      fun α ↦ (1 + h₁) + α * Q from funext fun α ↦ by simp [affineBPR_apply]; ring,
      integral_add continuousOn_const.integrableOn_Icc (hi_id.mul_const Q),
      setIntegral_const, hp.measureReal_Icc, one_smul, integral_mul_const],
    by rw [expectedRoute2Delay_def, show (fun α ↦ affineBPR (h₂ + (1 - α) * Q)) =
      fun α ↦ (1 + h₂) + (1 - α) * Q from funext fun α ↦ by simp [affineBPR_apply]; ring,
      integral_add continuousOn_const.integrableOn_Icc (hi_1id.mul_const Q),
      setIntegral_const, hp.measureReal_Icc, one_smul, integral_mul_const,
      integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun α : ℝ ↦ α)
        continuousOn_const.integrableOn_Icc hi_id, setIntegral_const, hp.measureReal_Icc, one_smul]⟩

/-- Under affine delays `affineBPR x = 1 + x` with `0 ≤ Q` and any `IsFleetMixMeasure p`, the
unique induced Wardrop user equilibrium is `vec2 ((1 - m) * Q) (m * Q)`, where
`m = ∫ α in Set.Icc 0 1, α ∂p`. -/
theorem isMixedWardropUE_affineBPR_iff {Q : ℝ} (hQ : 0 ≤ Q) {p : Measure ℝ}
    (hp : IsFleetMixMeasure p) {h : EuclideanSpace ℝ (Fin 2)} :
    IsMixedWardropUE Q Q affineBPR affineBPR p h ↔
      h = vec2 ((1 - ∫ α in Set.Icc 0 1, α ∂p) * Q) ((∫ α in Set.Icc 0 1, α ∂p) * Q) := by
  have hprob := hp.1
  obtain ⟨hm0, hm1⟩ := setIntegral_mem_Icc_of_mapsTo hp continuous_id.integrableOn_Icc fun _ hα ↦ hα
  obtain ⟨hcont, hmono, _⟩ := affineBPR_props
  obtain ⟨hd1, hd2⟩ := expectedRouteDelays_affineBPR (Q := Q)
    (h₁ := (1 - ∫ α in Set.Icc 0 1, α ∂p) * Q) (h₂ := (∫ α in Set.Icc 0 1, α ∂p) * Q) hp
  refine isMixedWardropUE_iff_eq_of_mem hQ hQ hcont.continuous.continuousOn
    hcont.continuous.continuousOn (hmono.strictMonoOn _) (hmono.strictMonoOn _) hp
    ⟨by rw [mem_feasibleFlows_vec2_iff]
        exact ⟨⟨mul_nonneg (sub_nonneg.mpr hm1) hQ, mul_nonneg hm0 hQ⟩, by ring⟩,
      fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    { rw [vec2_ofLp_zero, vec2_ofLp_one, hd1, hd2]; linarith }

/-- Under `affineBPR x = 1 + x`, every `IsFleetMixMeasure p` induces constant expected HDV total
travel time `Q * (1 + Q)` at `vec2 ((1 - m) * Q) (m * Q)`. -/
theorem expectedHDVTravelTime_affineBPR_eq (Q : ℝ) {p : Measure ℝ} (hp : IsFleetMixMeasure p) :
    expectedHDVTravelTime Q affineBPR affineBPR p
      (vec2 ((1 - ∫ α in Set.Icc 0 1, α ∂p) * Q) ((∫ α in Set.Icc 0 1, α ∂p) * Q)) =
      Q * (1 + Q) := by
  obtain ⟨hd1, hd2⟩ := expectedRouteDelays_affineBPR (Q := Q)
    (h₁ := (1 - ∫ α in Set.Icc 0 1, α ∂p) * Q) (h₂ := (∫ α in Set.Icc 0 1, α ∂p) * Q) hp
  rw [expectedHDVTravelTime_def, vec2_ofLp_zero, vec2_ofLp_one, hd1, hd2]; ring

/-- Sharpness counterexample under smooth, strictly increasing, convex (non-strictly convex) delay
`affineBPR`: for `0 < Q`, the pure interior strategy `Measure.dirac (1 / 2)` (assigning mass `1` to
`Set.Ioo 0 1`) and the pure corner strategies `Measure.dirac 0`, `Measure.dirac 1` are all optimal
malicious Stackelberg strategies. -/
theorem isMaliciousStackelbergEq_affineBPR_dirac_half {Q : ℝ} (hQ : 0 < Q) :
    ContDiff ℝ (⊤ : ℕ∞) affineBPR ∧ StrictMono affineBPR ∧ ConvexOn ℝ (Set.Ici 0) affineBPR ∧
      (Measure.dirac (1 / 2 : ℝ)) (Set.Ioo 0 1) = 1 ∧
      IsMaliciousStackelbergEq Q Q affineBPR affineBPR
        (Measure.dirac (1 / 2)) (vec2 (Q / 2) (Q / 2)) ∧
      IsMaliciousStackelbergEq Q Q affineBPR affineBPR (Measure.dirac 0) (vec2 Q 0) ∧
      IsMaliciousStackelbergEq Q Q affineBPR affineBPR (Measure.dirac 1) (vec2 0 Q) ∧
      vec2 (Q / 2) (Q / 2) ≠ vec2 Q 0 := by
  obtain ⟨hcd, hmono, hconv⟩ := affineBPR_props
  have hall_opt : ∀ p, IsFleetMixMeasure p → IsMaliciousStackelbergEq Q Q affineBPR affineBPR p
      (vec2 ((1 - ∫ α in Set.Icc 0 1, α ∂p) * Q) ((∫ α in Set.Icc 0 1, α ∂p) * Q)) :=
    fun p hp ↦ ⟨hp, (isMixedWardropUE_affineBPR_iff hQ.le hp).mpr rfl, fun p' h' hp' hh' ↦ by
      rw [(isMixedWardropUE_affineBPR_iff hQ.le hp').mp hh',
        expectedHDVTravelTime_affineBPR_eq Q hp', expectedHDVTravelTime_affineBPR_eq Q hp]⟩
  have hIoo_half : (Measure.dirac (1 / 2 : ℝ)) (Set.Ioo 0 1) = 1 := by
    rw [Measure.dirac_apply' _ isOpen_Ioo.measurableSet]; norm_num
  have hdm : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∫ α in Set.Icc 0 1, α ∂Measure.dirac a = a :=
    fun a ha ↦ by classical simp [setIntegral_dirac, ha]
  have hopt_half := hall_opt _ (isFleetMixMeasure_dirac (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1))
  rw [hdm _ (by norm_num), show (1 - (1 / 2 : ℝ)) * Q = Q / 2 by ring,
    show (1 / 2 : ℝ) * Q = Q / 2 by ring] at hopt_half
  have hopt_0 := hall_opt _ (isFleetMixMeasure_dirac (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1))
  rw [hdm _ (by norm_num), sub_zero, one_mul, zero_mul] at hopt_0
  have hopt_1 := hall_opt _ (isFleetMixMeasure_dirac (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1))
  rw [hdm _ (by norm_num), sub_self, zero_mul, one_mul] at hopt_1
  exact ⟨hcd, hmono, hconv, hIoo_half, hopt_half, hopt_0, hopt_1,
    fun heq ↦ by linarith [(vec2_eq_iff.mp heq).1]⟩

/-- Under `affineBPR x = 1 + x` with `0 ≤ Q`, `(vec2 (Q / 2) (Q / 2), vec2 (Q / 2) (Q / 2))` is a
pure simultaneous Wardrop–Nash equilibrium for malicious fleet weights `(-1, 0)`. -/
theorem isPureWardropNashEq_affineBPR_half {Q : ℝ} (hQ : 0 ≤ Q) :
    IsPureWardropNashEq (-1) 0 Q Q (indepLinkDelayVec fun _ : Fin 2 ↦ affineBPR)
      (vec2 (Q / 2) (Q / 2)) (vec2 (Q / 2) (Q / 2)) := by
  have hfeas : vec2 (Q / 2) (Q / 2) ∈ feasibleFlows (Fin 2) Q :=
    mem_feasibleFlows_vec2_iff.mpr ⟨⟨by positivity, by positivity⟩, by ring⟩
  refine ⟨mem_routeFleetAssign_iff_forall.mpr ⟨hfeas, fun f hf ↦ ?_⟩,
    ⟨hfeas, fun r s _ ↦ by fin_cases r <;> fin_cases s <;> simp⟩⟩
  obtain ⟨_, fsum, _⟩ := feasible_fin2_eq hf
  simp only [fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_two, singleLinkObj_def,
    vec2_ofLp_zero, vec2_ofLp_one, affineBPR_apply]
  linarith [show -(Q / 2) * (1 + (Q / 2 + f.ofLp 0)) + -(Q / 2) * (1 + (Q / 2 + f.ofLp 1)) =
    -Q * (1 + Q) by linear_combination -(Q / 2) * fsum]

/-- In the symmetric two-route network with `0 ≤ qHDV`, `0 ≤ qCRV`, and any continuous convex route
delay `t` on `Set.Ici 0`, `(cornerMixMeasure (1 / 2), vec2 (qHDV / 2) (qHDV / 2))` is a
mixed-fleet, pure-HDV simultaneous Wardrop–Nash equilibrium. -/
theorem isMixedFleetPureHDVNashEq_symm {qHDV qCRV : ℝ} (hqHDV : 0 ≤ qHDV) (hqCRV : 0 ≤ qCRV)
    {t : ℝ → ℝ} (ht_cont : ContinuousOn t (Set.Ici 0)) (ht_conv : ConvexOn ℝ (Set.Ici 0) t) :
    IsMixedFleetPureHDVNashEq qHDV qCRV t t
      (cornerMixMeasure (1 / 2)) (vec2 (qHDV / 2) (qHDV / 2)) := by
  have hk : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hfeas : vec2 (qHDV / 2) (qHDV / 2) ∈ feasibleFlows (Fin 2) qHDV := by
    rw [mem_feasibleFlows_vec2_iff]; exact ⟨⟨by positivity, by positivity⟩, by ring⟩
  refine ⟨isFleetMixMeasure_cornerMixMeasure hk, ⟨hfeas, fun _ ↦ ?_, fun _ ↦ ?_⟩, fun p' hp' ↦ ?_⟩
  · rw [vec2_ofLp_zero, vec2_ofLp_one, expectedRoute1Delay_cornerMixMeasure hk,
      expectedRoute2Delay_cornerMixMeasure hk]; linarith
  · rw [vec2_ofLp_zero, vec2_ofLp_one, expectedRoute1Delay_cornerMixMeasure hk,
      expectedRoute2Delay_cornerMixMeasure hk]; linarith
  · have hprob' := hp'.1
    have hi1 := integrableOn_route1Delay ht_cont (by positivity : 0 ≤ qHDV / 2) hqCRV p'
    have hi2 := integrableOn_route2Delay ht_cont (by positivity : 0 ≤ qHDV / 2) hqCRV p'
    have h12 : IntegrableOn (fun α ↦ t (qHDV / 2 + α * qCRV) + t (qHDV / 2 + (1 - α) * qCRV))
        (Set.Icc 0 1) p' := hi1.add hi2
    have hint_le : ∫ α in Set.Icc 0 1,
        (t (qHDV / 2 + α * qCRV) + t (qHDV / 2 + (1 - α) * qCRV)) ∂p' ≤
        ∫ _ in Set.Icc 0 1, (t (qHDV / 2) + t (qHDV / 2 + qCRV)) ∂p' :=
      setIntegral_mono_on h12 continuousOn_const.integrableOn_Icc isClosed_Icc.measurableSet
        fun α hα ↦ by
          have hc1 := ht_conv.2 (mem_Ici.mpr (by positivity : 0 ≤ qHDV / 2))
            (mem_Ici.mpr (by positivity : 0 ≤ qHDV / 2 + qCRV))
            (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 α)
          have hc2 := ht_conv.2 (mem_Ici.mpr (by positivity : 0 ≤ qHDV / 2))
            (mem_Ici.mpr (by positivity : 0 ≤ qHDV / 2 + qCRV))
            hα.1 (sub_nonneg.mpr hα.2) (add_sub_cancel α 1)
          simp only [smul_eq_mul] at hc1 hc2
          rw [show (1 - α) * (qHDV / 2) + α * (qHDV / 2 + qCRV) =
            qHDV / 2 + α * qCRV by ring] at hc1
          rw [show α * (qHDV / 2) + (1 - α) * (qHDV / 2 + qCRV) =
            qHDV / 2 + (1 - α) * qCRV by ring] at hc2; linarith
    rw [integral_add hi1 hi2, setIntegral_const, hp'.measureReal_Icc, one_smul] at hint_le
    rw [expectedHDVTravelTime_def, vec2_ofLp_zero, vec2_ofLp_one, ← mul_add,
      expectedRoute1Delay_def, expectedRoute2Delay_def,
      expectedHDVTravelTime_cornerMixMeasure hk, vec2_ofLp_zero, vec2_ofLp_one]
    linarith [mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ qHDV / 2)]
end SharpnessAndCounterexamples

/-! ### 6. Zero-sum group-HDV saddle point and Stackelberg–Nash coincidence -/
section ZeroSumSaddlePoint

universe u

/-- Stackelberg–Nash coincidence and minimax equality at a feasible saddle point `(x₀, y₀)`
(`hx₀ : x₀ ∈ X`, `hy₀ : y₀ ∈ Y`, `hs : IsSaddlePointOn X Y K x₀ y₀`): `(x₀, y₀)` forms a
constrained zero-sum Nash equilibrium (`GameTheory.IsNashEquilibriumOn`), optimizes sequential
Stackelberg play under either move order, and achieves
`GameTheory.maximinValue X Y K = K x₀ y₀ = GameTheory.minimaxValue X Y K` whenever row/column
slices are bounded. -/
theorem stackelberg_nash_coincidence {α β : Type u}
    {K : α → β → ℝ} {X : Set α} {Y : Set β} {x₀ : α} {y₀ : β}
    (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∈ Y) (hs : IsSaddlePointOn X Y K x₀ y₀) :
    GameTheory.IsNashEquilibriumOn (GameTheory.twoPlayerSet X Y)
        (GameTheory.zeroSumPayoff K) (GameTheory.twoPlayerProfile x₀ y₀) ∧
      (IsMinOn (fun x ↦ K x y₀) X x₀ ∧ IsMaxOn (fun y ↦ K x₀ y) Y y₀) ∧
      (∀ y ∈ Y, ∀ x, IsMinOn (fun x' ↦ K x' y) X x → K x y ≤ K x₀ y₀) ∧
      (∀ x ∈ X, ∀ y, IsMaxOn (fun y' ↦ K x y') Y y → K x₀ y₀ ≤ K x y) ∧
      ((∀ y ∈ Y, BddBelow ((fun x ↦ K x y) '' X)) →
        IsGreatest ((fun y ↦ sInf ((fun x ↦ K x y) '' X)) '' Y) (K x₀ y₀) ∧
          GameTheory.maximinValue X Y K = K x₀ y₀) ∧
      ((∀ x ∈ X, BddAbove ((fun y ↦ K x y) '' Y)) →
        IsLeast ((fun x ↦ sSup ((fun y ↦ K x y) '' Y)) '' X) (K x₀ y₀) ∧
          GameTheory.minimaxValue X Y K = K x₀ y₀) := by
  have hmax : ∀ y ∈ Y, K x₀ y ≤ K x₀ y₀ := fun y hy ↦ hs x₀ hx₀ y hy
  have hmin : ∀ x ∈ X, K x₀ y₀ ≤ K x y₀ := fun x hx ↦ hs x hx y₀ hy₀
  refine ⟨GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn.mpr ⟨hx₀, hy₀, hs⟩,
    ⟨isMinOn_iff.mpr hmin, isMaxOn_iff.mpr hmax⟩,
    fun y hy x hxmin ↦ (isMinOn_iff.mp hxmin x₀ hx₀).trans (hmax y hy),
    fun x hx y hymax ↦ (hmin x hx).trans (isMaxOn_iff.mp hymax y₀ hy₀),
    fun hbdd_inf ↦ ?_, fun hbdd_sup ↦ ?_⟩
  · have hy₀_inf : sInf ((fun x ↦ K x y₀) '' X) = K x₀ y₀ :=
      IsLeast.csInf_eq ⟨⟨x₀, hx₀, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx⟩
    have hgreat : IsGreatest ((fun y ↦ sInf ((fun x ↦ K x y) '' X)) '' Y) (K x₀ y₀) :=
      ⟨⟨y₀, hy₀, hy₀_inf⟩, by
        rintro _ ⟨y, hy, rfl⟩; exact (csInf_le (hbdd_inf y hy) ⟨x₀, hx₀, rfl⟩).trans (hmax y hy)⟩
    exact ⟨hgreat, GameTheory.maximinValue_eq_of_isSaddlePointOn hx₀ hy₀ hs hbdd_inf⟩
  · have hx₀_sup : sSup ((fun y ↦ K x₀ y) '' Y) = K x₀ y₀ :=
      IsGreatest.csSup_eq ⟨⟨y₀, hy₀, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax y hy⟩
    have hleast : IsLeast ((fun x ↦ sSup ((fun y ↦ K x y) '' Y)) '' X) (K x₀ y₀) :=
      ⟨⟨x₀, hx₀, hx₀_sup⟩, by
        rintro _ ⟨x, hx, rfl⟩; exact (hmin x hx).trans (le_csSup (hbdd_sup x hx) ⟨y₀, hy₀, rfl⟩)⟩
    exact ⟨hleast, GameTheory.minimaxValue_eq_of_isSaddlePointOn hx₀ hy₀ hs hbdd_sup⟩

/-- In the symmetric two-route system with `0 ≤ qHDV`, `0 ≤ qCRV`, and continuous, monotone, convex
delay `t` on `Set.Ici 0`, `(vec2 (qHDV / 2) (qHDV / 2), cornerMixMeasure (1 / 2))` is a feasible
saddle point of `expectedHDVTravelTime qCRV t t` over
`feasibleFlows (Fin 2) qHDV × {p | IsFleetMixMeasure p}`, and both `GameTheory.maximinValue` and
`GameTheory.minimaxValue` equal `(qHDV / 2) * (t (qHDV / 2) + t (qHDV / 2 + qCRV))`. -/
theorem isSaddlePointOn_expectedHDVTravelTime_symm {qHDV qCRV : ℝ}
    (hqHDV : 0 ≤ qHDV) (hqCRV : 0 ≤ qCRV) {t : ℝ → ℝ}
    (ht_cont : ContinuousOn t (Set.Ici 0)) (ht_mono : MonotoneOn t (Set.Ici 0))
    (ht_conv : ConvexOn ℝ (Set.Ici 0) t) :
    let X := feasibleFlows (Fin 2) qHDV
    let Y := {p : Measure ℝ | IsFleetMixMeasure p}
    let V := (qHDV / 2) * (t (qHDV / 2) + t (qHDV / 2 + qCRV))
    vec2 (qHDV / 2) (qHDV / 2) ∈ X ∧ cornerMixMeasure (1 / 2) ∈ Y ∧
      IsSaddlePointOn X Y (fun h p ↦ expectedHDVTravelTime qCRV t t p h)
        (vec2 (qHDV / 2) (qHDV / 2)) (cornerMixMeasure (1 / 2)) ∧
      expectedHDVTravelTime qCRV t t (cornerMixMeasure (1 / 2)) (vec2 (qHDV / 2) (qHDV / 2)) = V ∧
      GameTheory.maximinValue X Y (fun h p ↦ expectedHDVTravelTime qCRV t t p h) = V ∧
      GameTheory.minimaxValue X Y (fun h p ↦ expectedHDVTravelTime qCRV t t p h) = V := by
  intro X Y V
  have hnash := isMixedFleetPureHDVNashEq_symm hqHDV hqCRV ht_cont ht_conv
  have hk : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hval : expectedHDVTravelTime qCRV t t (cornerMixMeasure (1 / 2))
      (vec2 (qHDV / 2) (qHDV / 2)) = V := by
    rw [expectedHDVTravelTime_cornerMixMeasure hk, vec2_ofLp_zero, vec2_ofLp_one]; dsimp [V]; ring
  have hsad : IsSaddlePointOn X Y (fun h p ↦ expectedHDVTravelTime qCRV t t p h)
      (vec2 (qHDV / 2) (qHDV / 2)) (cornerMixMeasure (1 / 2)) := by
    intro h hh p hp
    refine (hnash.2.2 p hp).trans ?_
    obtain ⟨⟨hh0, hh1⟩, hsum, _⟩ := feasible_fin2_eq hh
    have hc0 := (convexOn_mul_comp_add_left ht_mono ht_conv (le_rfl : (0 : ℝ) ≤ 0)).2
      (mem_Ici.mpr hh0) (mem_Ici.mpr hh1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hcq := (convexOn_mul_comp_add_left ht_mono ht_conv hqCRV).2
      (mem_Ici.mpr hh0) (mem_Ici.mpr hh1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, zero_add] at hc0 hcq
    rw [show 1 / 2 * h.ofLp 0 + 1 / 2 * h.ofLp 1 = qHDV / 2 by linarith] at hc0 hcq
    rw [show qCRV + qHDV / 2 = qHDV / 2 + qCRV by ring,
      show qCRV + h.ofLp 0 = h.ofLp 0 + qCRV by ring,
      show qCRV + h.ofLp 1 = h.ofLp 1 + qCRV by ring] at hcq
    dsimp only; rw [hval, expectedHDVTravelTime_cornerMixMeasure hk]; dsimp [V]; linarith
  have hcoinc := stackelberg_nash_coincidence hnash.2.1.1 hnash.1 hsad
  have hbounds : ∀ h ∈ X, ∀ p ∈ Y,
      qHDV * t 0 ≤ expectedHDVTravelTime qCRV t t p h ∧
        expectedHDVTravelTime qCRV t t p h ≤ qHDV * t (qHDV + qCRV) := by
    intro h hh p hp; have hprob := hp.1
    obtain ⟨⟨hh0, hh1⟩, hsum, _⟩ := feasible_fin2_eq hh
    obtain ⟨h1_ge, h1_le⟩ := setIntegral_mem_Icc_of_mapsTo hp
      (integrableOn_route1Delay ht_cont hh0 hqCRV p) fun α hα ↦
        ⟨ht_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (add_nonneg hh0 (mul_nonneg hα.1 hqCRV)))
          (add_nonneg hh0 (mul_nonneg hα.1 hqCRV)),
         ht_mono (mem_Ici.mpr (add_nonneg hh0 (mul_nonneg hα.1 hqCRV)))
          (mem_Ici.mpr (add_nonneg hqHDV hqCRV)) (by nlinarith [hα.2])⟩
    obtain ⟨h2_ge, h2_le⟩ := setIntegral_mem_Icc_of_mapsTo hp
      (integrableOn_route2Delay ht_cont hh1 hqCRV p) fun α hα ↦
        ⟨ht_mono (mem_Ici.mpr le_rfl)
          (mem_Ici.mpr (add_nonneg hh1 (mul_nonneg (sub_nonneg.mpr hα.2) hqCRV)))
          (add_nonneg hh1 (mul_nonneg (sub_nonneg.mpr hα.2) hqCRV)),
         ht_mono (mem_Ici.mpr (add_nonneg hh1 (mul_nonneg (sub_nonneg.mpr hα.2) hqCRV)))
          (mem_Ici.mpr (add_nonneg hqHDV hqCRV)) (by nlinarith [hα.1])⟩
    rw [← expectedRoute1Delay_def] at h1_ge h1_le; rw [← expectedRoute2Delay_def] at h2_ge h2_le
    rw [expectedHDVTravelTime_def]
    exact ⟨(by rw [← hsum, add_mul] : qHDV * t 0 = h.ofLp 0 * t 0 + h.ofLp 1 * t 0).trans_le
        (add_le_add (mul_le_mul_of_nonneg_left h1_ge hh0) (mul_le_mul_of_nonneg_left h2_ge hh1)),
      (add_le_add (mul_le_mul_of_nonneg_left h1_le hh0)
        (mul_le_mul_of_nonneg_left h2_le hh1)).trans_eq (by rw [← add_mul, hsum])⟩
  refine ⟨hnash.2.1.1, hnash.1, hsad, hval, ?_⟩; rw [← hval]
  exact ⟨(hcoinc.2.2.2.2.1 fun p hp ↦
      ⟨qHDV * t 0, by rintro _ ⟨h, hh, rfl⟩; exact (hbounds h hh p hp).1⟩).2,
    (hcoinc.2.2.2.2.2 fun h hh ↦
      ⟨qHDV * t (qHDV + qCRV), by rintro _ ⟨p, hp, rfl⟩; exact (hbounds h hh p hp).2⟩).2⟩
end ZeroSumSaddlePoint

end Papers.arxiv_2506_22966
