module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Joachim Böckenhauer, Melvin Jahn,
   Dennis Komm, Moritz Stocker, "Forbidden Subgraph Problems with Predictions",
   arXiv:2501.14537, https://arxiv.org/abs/2501.14537. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Papers.arxiv_2501_14537.Algorithm
public import Papers.arxiv_2501_14537.CrossGadget
public import Papers.arxiv_2501_14537.GadgetChain
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lower Bounds Without and With Predictions, Graph Families, and Pareto Optimality

This module formalizes Sections 4 and 5 of Hans-Joachim Böckenhauer, Melvin Jahn, Dennis Komm,
and Moritz Stocker, *"Forbidden Subgraph Problems with Predictions"* (`arXiv:2501.14537`),
combining the adaptive gadget-chain adversary (`GadgetChain.lean`), the cross-gadget exclusion
theorems and Lemma 5 (`CrossGadget.lean`), and the upper bounds for `Alg_p` and `Alg_1`
(`Algorithm.lean`).

## Main results

* `no_competitive_lt_card_of_no_false_twins` (Lemma 3): no deterministic
  advice-free algorithm achieves competitive ratio `< |H|` for connected `H` without false twins.
* `no_competitive_lt_card_of_no_true_twins` (Lemma 4): no deterministic
  advice-free algorithm achieves competitive ratio `< |H|` for connected `H` without true twins.
* `remark_gadget_properties` (Remark 1): structural single-gadget and
  `m`-gadget properties of the adaptive adversary.
* `not_isTrueTwin_of_connected_cliqueFree_three`, graph-family corollaries for cliques, cycles,
  paths, stars, and the 5-vertex `windmillGraph` of Figure 1.
* `lower_bound_predictions` (Theorem 2): general consistency-robustness
  lower bound for connected twin-free `H`.
* `lower_bound_predictions_two_connected` (Theorem 3): tight
  consistency-robustness lower bound for `2`-vertex-connected twin-free `H`.
* `lower_bound_predictions_path_two` (`H = P_2`, `main.tex:1076-1080`) and
  `lower_bound_predictions_paths` (Lemma 6, `H = P_k` for `5 ≤ k`).
* `algP_isParetoOptimal_two_connected`, `algP_isParetoOptimal_path_two`, and
  `algP_isParetoOptimal_paths`: exact `(consistency, robustness)` characterization and full
  Pareto-optimality of `{Alg_p | p ∈ [0, 1)} ∪ {Alg_1}`.
-/

public section

namespace Papers.arxiv_2501_14537

open SimpleGraph

/-! ### Graph-isomorphism transport and finite-index reduction -/

section IsoTransport

private theorem isHittingSet_congr {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} :
    IsHittingSet H₁ G S ↔ IsHittingSet H₂ G S := by
  rw [isHittingSet_iff_forall_embedding, isHittingSet_iff_forall_embedding]
  constructor
  · intro h f
    obtain ⟨w, hw⟩ := h (f.comp e.toEmbedding)
    exact ⟨e w, hw⟩
  · intro h f
    obtain ⟨w, hw⟩ := h (f.comp e.symm.toEmbedding)
    exact ⟨e.symm w, hw⟩

private theorem optCost_congr {W₁ W₂ : Type*} [Nonempty W₁] {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) {n : ℕ} (G : SimpleGraph (Fin n)) :
    optCost H₁ G = optCost H₂ G := by
  have : Nonempty W₂ := ⟨e (Classical.arbitrary W₁)⟩
  obtain ⟨S₁, hS₁⟩ := exists_isOptimalSolution H₁ G
  obtain ⟨S₂, hS₂⟩ := exists_isOptimalSolution H₂ G
  obtain ⟨hh1, hc1⟩ := (isOptimalSolution_iff H₁ G S₁).mp hS₁
  obtain ⟨hh2, hc2⟩ := (isOptimalSolution_iff H₂ G S₂).mp hS₂
  have h12 : optCost H₁ G ≤ optCost H₂ G := by
    rw [← hc2]
    exact optCost_le_of_isHittingSet ((isHittingSet_congr e).mpr hh2)
  have h21 : optCost H₂ G ≤ optCost H₁ G := by
    rw [← hc1]
    exact optCost_le_of_isHittingSet ((isHittingSet_congr e).mp hh1)
  omega

private theorem isCorrectAdvice_congr {W₁ W₂ : Type*} [Nonempty W₁] {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n → Bool) :
    IsCorrectAdvice H₁ G u ↔ IsCorrectAdvice H₂ G u := by
  rw [isCorrectAdvice_iff, isCorrectAdvice_iff, isOptimalSolution_iff, isOptimalSolution_iff,
    isHittingSet_congr e, optCost_congr e G]

private def onlineAlgCongr {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) (alg : OnlineAlg H₁) : OnlineAlg H₂ where
  run G := alg.run G
  isHittingSet G := (isHittingSet_congr e).mp (alg.isHittingSet G)
  mono h G v hv := alg.mono h G v hv

private def onlinePredictionAlgCongr {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) (alg : OnlinePredictionAlg H₁) : OnlinePredictionAlg H₂ where
  run G u := alg.run G u
  isHittingSet G u := (isHittingSet_congr e).mp (alg.isHittingSet G u)
  mono h G u v hv := alg.mono h G u v hv

private theorem isCompetitive_congr {W₁ W₂ : Type*} [Nonempty W₁] {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) {alg : OnlineAlg H₁} {c : ℝ} :
    IsCompetitive H₁ alg c ↔ IsCompetitive H₂ (onlineAlgCongr e alg) c := by
  simp only [isCompetitive_iff, OnlineAlg.cost_eq, onlineAlgCongr, optCost_congr e]

private theorem isConsistent_congr {W₁ W₂ : Type*} [Nonempty W₁] {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) {alg : OnlinePredictionAlg H₁} {r : ℝ} :
    IsConsistent H₁ alg r ↔ IsConsistent H₂ (onlinePredictionAlgCongr e alg) r := by
  simp only [isConsistent_iff, OnlinePredictionAlg.cost_eq, onlinePredictionAlgCongr,
    isCorrectAdvice_congr e, optCost_congr e]

private theorem isRobust_congr {W₁ W₂ : Type*} [Nonempty W₁] {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) {alg : OnlinePredictionAlg H₁} {w : ℝ} :
    IsRobust H₁ alg w ↔ IsRobust H₂ (onlinePredictionAlgCongr e alg) w := by
  simp only [isRobust_iff, OnlinePredictionAlg.cost_eq, onlinePredictionAlgCongr, optCost_congr e]

private theorem connected_of_iso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) (hconn : H₁.Connected) : H₂.Connected := by
  have : Nonempty W₁ := hconn.nonempty
  have : Nonempty W₂ := ⟨e (Classical.arbitrary W₁)⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := hconn (e.symm u) (e.symm v)
  exact ⟨by simpa using p.map e.toHom⟩

private theorem twinFreeFor_of_iso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) {trueTwinMode : Bool} (htf : TwinFreeFor H₁ trueTwinMode) :
    TwinFreeFor H₂ trueTwinMode := by
  rw [twinFreeFor_iff] at htf ⊢
  cases trueTwinMode
  · simp only [Bool.false_eq_true, ↓reduceIte] at htf ⊢
    intro u v h
    exact htf (e.symm u) (e.symm v) ((e.isFalseTwin_iff).mp (by simpa using h))
  · simp only [↓reduceIte] at htf ⊢
    intro u v h
    exact htf (e.symm u) (e.symm v) ((e.isTrueTwin_iff).mp (by simpa using h))

private noncomputable def finGraphOf {W : Type*} [Fintype W] (H : SimpleGraph W) :
    SimpleGraph (Fin (Fintype.card W)) :=
  H.comap (Fintype.equivFin W).symm

private noncomputable def finGraphOfIso {W : Type*} [Fintype W] (H : SimpleGraph W) :
    H ≃g finGraphOf H where
  toEquiv := Fintype.equivFin W
  map_rel_iff' := by
    intro a b
    simp [finGraphOf]

end IsoTransport

/-! ### Core quantitative lower-bound inequalities on `Fin k` -/

section CoreTradeoffs

private theorem card_le_of_isRobust_fin {k : ℕ} (hk : 1 < k) {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} {mode : CombineMode} (htf : TwinFreeFor H trueTwinMode)
    (hnoCross : HasNoCrossGadgetCopy H trueTwinMode mode)
    {alg : OnlinePredictionAlg H} {w : ℝ} (hrob : IsRobust H alg w) :
    (k : ℝ) ≤ w := by
  by_contra hlt
  push Not at hlt
  obtain ⟨α, hα, hbound⟩ := (isRobust_iff H alg w).mp hrob
  have hpos : 0 < (k : ℝ) - w := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (α / ((k : ℝ) - w))
  obtain ⟨n, G, u, hopt, _, hcost, _, _⟩ :=
    exists_completed_chain_of_isRobust hk htf hnoCross hrob m
  have hb := hbound G u
  rw [hopt] at hb
  have hcost_real : (m : ℝ) * (k : ℝ) ≤ (alg.cost G u : ℝ) := by exact_mod_cast hcost
  have hm_mul : α < (m : ℝ) * ((k : ℝ) - w) := by
    have := (div_lt_iff₀ hpos).mp hm
    linarith
  linarith

private theorem tradeoff_step_fin {k : ℕ} (hk : 1 < k) {H : SimpleGraph (Fin k)}
    (hconn : H.Connected) {trueTwinMode : Bool} {mode : CombineMode}
    (htf : TwinFreeFor H trueTwinMode) (hnoCross : HasNoCrossGadgetCopy H trueTwinMode mode)
    {alg : OnlinePredictionAlg H} {r w : ℝ} (hr1 : 1 ≤ r)
    (hcon : IsConsistent H alg r) (hrob : IsRobust H alg w) :
    ∃ α_r α_w : ℝ, 0 ≤ α_r ∧ 0 ≤ α_w ∧
      ∀ m : ℕ, ∃ a : ℕ, a ≤ (if mode = .disjoint then m else 1) ∧
        r * ((m : ℝ) * ((k : ℝ) - 1)) ≤
          (r - 1) * (w * (m : ℝ) + α_w + (a : ℝ)) + α_r := by
  obtain ⟨α_r, hαr, hcon_b⟩ := (isConsistent_iff H alg r).mp hcon
  obtain ⟨α_w, hαw, hrob_b⟩ := (isRobust_iff H alg w).mp hrob
  refine ⟨α_r, α_w, hαr, hαw, fun m ↦ ?_⟩
  obtain ⟨n, G, u, hopt, hhit, _, hzero_del, ha_le⟩ :=
    exists_completed_chain_of_isRobust hk htf hnoCross hrob m
  obtain ⟨n', hn, G', u', _, hprefix, hu_eq, _, _, huniq, hopt', hS'_bd⟩ :=
    exists_expansion_unique_correct_advice hconn (by simpa using hk) G u hhit
  obtain ⟨u'', hu''_corr, hcon_G'⟩ := hcon_b G'
  have hu''_eq : u'' = u' := huniq u'' hu''_corr
  rw [hu''_eq, hopt'] at hcon_G'
  have hcost' := alg_cost_ge_of_expansion alg hprefix hu_eq hS'_bd
  let x : ℕ := alg.cost G u
  let a : ℕ := (adviceSet u \ alg.run G u).card
  have hxb : (x : ℝ) ≤ w * (m : ℝ) + α_w := by
    have := hrob_b G u
    rwa [hopt] at this
  have hsum_nat : (adviceSet u).card + m * (k - 1) ≤ x + a := by
    have h1 := Finset.card_sdiff_add_card_inter (alg.run G u) (adviceSet u)
    have h2 := Finset.card_sdiff_add_card_inter (adviceSet u) (alg.run G u)
    rw [Finset.inter_comm] at h1
    have hxeq : x = (alg.run G u).card := OnlinePredictionAlg.cost_eq alg G u
    omega
  have hcard_real : ((adviceSet u).card : ℝ) + (m : ℝ) * ((k : ℝ) - 1) ≤ (x : ℝ) + (a : ℝ) := by
    have hk1 : 1 ≤ k := by omega
    have hcast : (((adviceSet u).card + m * (k - 1) : ℕ) : ℝ) ≤ ((x + a : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    push_cast [Nat.cast_sub hk1] at hcast
    exact hcast
  have hcost'_real : (x : ℝ) + (a : ℝ) ≤ r * ((adviceSet u).card : ℝ) + α_r := by
    have h1 : ((x + a : ℕ) : ℝ) ≤ (alg.cost G' u' : ℝ) := by exact_mod_cast hcost'
    push_cast at h1
    linarith
  have hr_nonneg : 0 ≤ r := by linarith
  have hrm1_nonneg : 0 ≤ r - 1 := by linarith
  have h1 : r * ((adviceSet u).card : ℝ) ≤ r * ((x : ℝ) + (a : ℝ) - (m : ℝ) * ((k : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hr_nonneg
  have h2 : (r - 1) * ((x : ℝ) + (a : ℝ)) ≤ (r - 1) * (w * (m : ℝ) + α_w + (a : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hrm1_nonneg
  refine ⟨a, ha_le, by linarith⟩

private theorem disjoint_tradeoff_fin {k : ℕ} (hk : 1 < k) {H : SimpleGraph (Fin k)}
    (hconn : H.Connected) {trueTwinMode : Bool} (htf : TwinFreeFor H trueTwinMode)
    {alg : OnlinePredictionAlg H} {r w : ℝ} (hr1 : 1 ≤ r)
    (hcon : IsConsistent H alg r) (hrob : IsRobust H alg w) :
    (k : ℝ) - 1 ≤ (r - 1) * (w - (k : ℝ) + 2) := by
  have hk0 : 0 < k := by omega
  have hnoCross := noCrossGadgetCopy_disjoint hk0 hconn trueTwinMode
  obtain ⟨α_r, α_w, hαr, hαw, hstep⟩ :=
    tradeoff_step_fin hk hconn htf hnoCross hr1 hcon hrob
  by_contra hlt
  push Not at hlt
  have hgap : 0 < r * ((k : ℝ) - 1) - (r - 1) * (w + 1) := by linarith
  let C : ℝ := (r - 1) * α_w + α_r
  obtain ⟨m, hm⟩ := exists_nat_gt (C / (r * ((k : ℝ) - 1) - (r - 1) * (w + 1)))
  obtain ⟨a, ha_le, hineq⟩ := hstep m
  simp only [↓reduceIte] at ha_le
  have ha_real : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast ha_le
  have hrm1 : 0 ≤ r - 1 := by linarith
  have hmul : (r - 1) * (w * (m : ℝ) + α_w + (a : ℝ)) ≤
      (r - 1) * (w * (m : ℝ) + α_w + (m : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hrm1
  have hm_mul : C < (m : ℝ) * (r * ((k : ℝ) - 1) - (r - 1) * (w + 1)) := by
    have := (div_lt_iff₀ hgap).mp hm
    linarith
  linarith

private theorem tight_tradeoff_fin {k : ℕ} (hk : 1 < k) {H : SimpleGraph (Fin k)}
    (hconn : H.Connected) {trueTwinMode : Bool} {mode : CombineMode}
    (hmode : mode ≠ .disjoint) (htf : TwinFreeFor H trueTwinMode)
    (hnoCross : HasNoCrossGadgetCopy H trueTwinMode mode)
    {alg : OnlinePredictionAlg H} {r w : ℝ} (hr1 : 1 ≤ r)
    (hcon : IsConsistent H alg r) (hrob : IsRobust H alg w) :
    (k : ℝ) - 1 ≤ (r - 1) * (w - (k : ℝ) + 1) := by
  obtain ⟨α_r, α_w, hαr, hαw, hstep⟩ :=
    tradeoff_step_fin hk hconn htf hnoCross hr1 hcon hrob
  by_contra hlt
  push Not at hlt
  have hgap : 0 < r * ((k : ℝ) - 1) - (r - 1) * w := by linarith
  let C : ℝ := (r - 1) * (α_w + 1) + α_r
  obtain ⟨m, hm⟩ := exists_nat_gt (C / (r * ((k : ℝ) - 1) - (r - 1) * w))
  obtain ⟨a, ha_le, hineq⟩ := hstep m
  simp only [hmode, ↓reduceIte] at ha_le
  have ha_real : (a : ℝ) ≤ 1 := by exact_mod_cast ha_le
  have hrm1 : 0 ≤ r - 1 := by linarith
  have hmul : (r - 1) * (w * (m : ℝ) + α_w + (a : ℝ)) ≤
      (r - 1) * (w * (m : ℝ) + α_w + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hrm1
  have hm_mul : C < (m : ℝ) * (r * ((k : ℝ) - 1) - (r - 1) * w) := by
    have := (div_lt_iff₀ hgap).mp hm
    linarith
  linarith

end CoreTradeoffs

/-! ### Section 4: Lower bounds without predictions (Lemmas 3–4, Remark 1, graph families) -/

section WithoutPredictions

private theorem not_isCompetitive_lt_card_of_twinFree {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) (hcard : 1 < Fintype.card W) {trueTwinMode : Bool}
    (htf : TwinFreeFor H trueTwinMode) (alg : OnlineAlg H) {c : ℝ}
    (hc : c < (Fintype.card W : ℝ)) : ¬ IsCompetitive H alg c := by
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  intro hcomp
  let e := finGraphOfIso H
  have hcomp' : IsCompetitive (finGraphOf H) (onlineAlgCongr e alg) c :=
    (isCompetitive_congr e).mp hcomp
  have hconn' := connected_of_iso e hconn
  have htf' := twinFreeFor_of_iso e htf
  have hnoCross := noCrossGadgetCopy_disjoint (by omega) hconn' trueTwinMode
  have hle := card_le_of_isRobust_fin hcard htf' hnoCross hcomp'.toPredictionAlg_isRobust
  linarith

/-- **Lemma 3, competitiveness form:** For any connected graph `H` with
`1 < |H|` and no false twins, no deterministic advice-free online algorithm is `c`-competitive
for `c < |H|`. -/
theorem not_isCompetitive_lt_card_of_no_false_twins {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) (hcard : 1 < Fintype.card W)
    (hnt : ∀ u v : W, ¬ H.IsFalseTwin u v) (alg : OnlineAlg H) {c : ℝ}
    (hc : c < (Fintype.card W : ℝ)) : ¬ IsCompetitive H alg c :=
  not_isCompetitive_lt_card_of_twinFree hconn hcard (trueTwinMode := false)
    ((twinFreeFor_iff H false).mpr hnt) alg hc

/-- **Lemma 3, competitive-ratio form:** Every deterministic advice-free
online algorithm for a connected graph `H` (`1 < |H|`) without false twins has competitive ratio
at least `|H|`. -/
theorem card_le_competitiveRatio_of_no_false_twins {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) (hcard : 1 < Fintype.card W)
    (hnt : ∀ u v : W, ¬ H.IsFalseTwin u v) (alg : OnlineAlg H) :
    ENNReal.ofReal (Fintype.card W : ℝ) ≤ competitiveRatio H alg := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, _, hc, hcomp⟩ := (competitiveRatio_lt_iff (H := H) (alg := alg)).mp hlt
  exact not_isCompetitive_lt_card_of_no_false_twins hconn hcard hnt alg hc hcomp

/-- **Lemma 3:** There does not exist any deterministic online algorithm
solving the Delayed Connected `H`-Node-Deletion Problem with competitive ratio strictly less than
`|H|` when `H` is connected (`1 < |H|`) and has no false twins. -/
theorem no_competitive_lt_card_of_no_false_twins {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) (hcard : 1 < Fintype.card W)
    (hnt : ∀ u v : W, ¬ H.IsFalseTwin u v) :
    ¬ ∃ alg : OnlineAlg H, competitiveRatio H alg < ENNReal.ofReal (Fintype.card W : ℝ) := by
  rintro ⟨alg, hlt⟩
  exact not_lt_of_ge (card_le_competitiveRatio_of_no_false_twins hconn hcard hnt alg) hlt

/-- **Lemma 4, competitiveness form:** For any connected graph `H` with
`1 < |H|` and no true twins, no deterministic advice-free online algorithm is `c`-competitive
for `c < |H|`. -/
theorem not_isCompetitive_lt_card_of_no_true_twins {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) (hcard : 1 < Fintype.card W)
    (hnt : ∀ u v : W, ¬ H.IsTrueTwin u v) (alg : OnlineAlg H) {c : ℝ}
    (hc : c < (Fintype.card W : ℝ)) : ¬ IsCompetitive H alg c :=
  not_isCompetitive_lt_card_of_twinFree hconn hcard (trueTwinMode := true)
    ((twinFreeFor_iff H true).mpr hnt) alg hc

/-- **Lemma 4, competitive-ratio form:** Every deterministic advice-free
online algorithm for a connected graph `H` (`1 < |H|`) without true twins has competitive ratio
at least `|H|`. -/
theorem card_le_competitiveRatio_of_no_true_twins {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) (hcard : 1 < Fintype.card W)
    (hnt : ∀ u v : W, ¬ H.IsTrueTwin u v) (alg : OnlineAlg H) :
    ENNReal.ofReal (Fintype.card W : ℝ) ≤ competitiveRatio H alg := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, _, hc, hcomp⟩ := (competitiveRatio_lt_iff (H := H) (alg := alg)).mp hlt
  exact not_isCompetitive_lt_card_of_no_true_twins hconn hcard hnt alg hc hcomp

/-- **Lemma 4:** There does not exist any deterministic online algorithm
solving the Delayed Connected `H`-Node-Deletion Problem with competitive ratio strictly less than
`|H|` when `H` is connected (`1 < |H|`) and has no true twins. -/
theorem no_competitive_lt_card_of_no_true_twins {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) (hcard : 1 < Fintype.card W)
    (hnt : ∀ u v : W, ¬ H.IsTrueTwin u v) :
    ¬ ∃ alg : OnlineAlg H, competitiveRatio H alg < ENNReal.ofReal (Fintype.card W : ℝ) := by
  rintro ⟨alg, hlt⟩
  exact not_lt_of_ge (card_le_competitiveRatio_of_no_true_twins hconn hcard hnt alg) hlt

/-- **Remark 1:** For any connected graph `H` (`1 < |H|`) without two
true twins or without two false twins, and any `c`-competitive deterministic online algorithm
`alg`, there exists a single blow-up gadget on `Fin n` with class partition `cls : Fin n → W`
such that `optCost H G = 1`, every induced copy of `H` in `G` picks one vertex per class, `alg`
deletes all `|H|` original vertices, at most one vertex per class remains undeleted, and for every
`m : ℕ` combining `m` disjoint gadgets forces at least `m * |H|` deletions where `m` suffice. -/
theorem remark_gadget_properties {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) (hcard : 1 < Fintype.card W)
    (htwin : (∀ u v : W, ¬ H.IsTrueTwin u v) ∨ (∀ u v : W, ¬ H.IsFalseTwin u v))
    {alg : OnlineAlg H} {c : ℝ} (hcomp : IsCompetitive H alg c) :
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)) (cls : Fin n → W) (orig : W → Fin n),
      optCost H G = 1 ∧
      (∀ f : H ↪g G, Function.Bijective (cls ∘ f)) ∧
      (∀ w : W, orig w ∈ alg.run G ∧ cls (orig w) = w) ∧
      (∀ v₁ v₂ : Fin n, v₁ ∉ alg.run G → v₂ ∉ alg.run G → cls v₁ = cls v₂ → v₁ = v₂)) ∧
    (∀ m : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      optCost H G = m ∧ m * Fintype.card W ≤ alg.cost G) := by
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  let e := finGraphOfIso H
  have hconn' := connected_of_iso e hconn
  have hcomp' : IsCompetitive (finGraphOf H) (onlineAlgCongr e alg) c :=
    (isCompetitive_congr e).mp hcomp
  have hex_mode : ∃ b : Bool, TwinFreeFor (finGraphOf H) b := by
    rcases htwin with ht | hf
    · exact ⟨true, twinFreeFor_of_iso e ((twinFreeFor_iff H true).mpr ht)⟩
    · exact ⟨false, twinFreeFor_of_iso e ((twinFreeFor_iff H false).mpr hf)⟩
  obtain ⟨b, htf'⟩ := hex_mode
  have hnoCross := noCrossGadgetCopy_disjoint (by omega) hconn' b
  obtain ⟨⟨n, G, cls', orig', hopt', hbij', hdel', halive'⟩, hm_all⟩ :=
    exists_gadget_remark_properties hcard htf' hnoCross hcomp'
  constructor
  · refine ⟨n, G, e.symm ∘ cls', orig' ∘ e, (optCost_congr e G).trans hopt', ?_, ?_, ?_⟩
    · intro f
      have hb := hbij' (f.comp e.symm.toEmbedding)
      have hcomp_eq :
          (e.symm ∘ cls') ∘ f = (e.symm ∘ (cls' ∘ (f.comp e.symm.toEmbedding))) ∘ e := by
        ext w
        simp
      rw [hcomp_eq]
      exact (e.symm.bijective.comp hb).comp e.bijective
    · intro w
      obtain ⟨hd, hc⟩ := hdel' (e w)
      exact ⟨hd, by simp [hc]⟩
    · intro v₁ v₂ ha₁ ha₂ hcls
      exact halive' v₁ v₂ ha₁ ha₂ (e.symm.injective hcls)
  · intro m
    obtain ⟨n, G, hopt, hcost⟩ := hm_all m
    rw [OnlineAlg.cost_eq] at hcost
    exact ⟨n, G, (optCost_congr e G).trans hopt, by rw [OnlineAlg.cost_eq]; exact hcost⟩

/-! ### Graph families and the 5-vertex windmill graph (`main.tex:699-766`) -/

/-- Any triangle-free connected graph with at least `3` vertices has no true twins
(`main.tex:703-706`). -/
theorem not_isTrueTwin_of_connected_cliqueFree_three {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) (hcard : 3 ≤ Fintype.card W) (htf : H.CliqueFree 3) :
    ∀ u v : W, ¬ H.IsTrueTwin u v := by
  classical
  intro u v huv
  obtain ⟨hadj, hnbr⟩ := (SimpleGraph.isTrueTwin_iff (G := H)).mp huv
  have hne : u ≠ v := H.ne_of_adj hadj
  have hpair_lt : ({u, v} : Finset W).card < (Finset.univ : Finset W).card := by
    have hle : ({u, v} : Finset W).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ]
    omega
  obtain ⟨z, _, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair_lt
  obtain ⟨p⟩ := hconn z u
  have hstep : ∀ {a b : W} (q : H.Walk a b), a ∉ ({u, v} : Finset W) → b ∈ ({u, v} : Finset W) →
      ∃ w : W, w ∉ ({u, v} : Finset W) ∧ (H.Adj w u ∨ H.Adj w v) := by
    intro a b q ha hb
    induction q with
    | nil => exact (ha hb).elim
    | @cons x y _ hxy q' ih =>
      by_cases hy : y ∈ ({u, v} : Finset W)
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact ⟨x, ha, Or.inl hxy⟩
        · rw [Finset.mem_singleton] at hy'
          subst hy'
          exact ⟨x, ha, Or.inr hxy⟩
      · exact ih hy hb
  obtain ⟨w, hw_not, hw_adj⟩ := hstep p hz_not (Finset.mem_insert_self u {v})
  have hwu_ne : w ≠ u := fun h ↦ hw_not (h.symm ▸ Finset.mem_insert_self u {v})
  have hwv_ne : w ≠ v :=
    fun h ↦ hw_not (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have hadj_uw : H.Adj u w := by
    rcases hw_adj with h1 | h2
    · exact h1.symm
    · exact (hnbr w hwu_ne hwv_ne).mpr h2.symm
  have hadj_vw : H.Adj v w := (hnbr w hwu_ne hwv_ne).mp hadj_uw
  exact htf {u, v, w} ((SimpleGraph.is3Clique_triple_iff (G := H)).mpr ⟨hadj, hadj_uw, hadj_vw⟩)

/-- Complete graphs `K_k` (`3 ≤ k`) are `2`-vertex-connected. -/
theorem isVertexConnected_two_top {k : ℕ} (hk : 3 ≤ k) :
    (⊤ : SimpleGraph (Fin k)).IsVertexConnected 2 := by
  rw [SimpleGraph.isVertexConnected_def]
  refine ⟨?_, fun u v ↦ ?_⟩
  · simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast hk
  · by_cases huv : u = v
    · subst huv; exact SimpleGraph.IsVertexReachable.rfl
    · exact SimpleGraph.Adj.isVertexReachable (by simpa using huv)

/-- Cycles `C_k` (`3 ≤ k`) are `2`-vertex-connected. -/
theorem isVertexConnected_two_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k).IsVertexConnected 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have hsub := (cycleGraph.isCycle_cycle (n := m)).isVertexConnected_two_toSubgraph
  rw [SimpleGraph.isVertexConnected_def]
  refine ⟨?_, fun u v ↦ ?_⟩
  · simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast (by omega : 3 ≤ m + 3)
  · have hu : u ∈ (cycleGraph.cycle m).toSubgraph.verts :=
      (SimpleGraph.Walk.mem_verts_toSubgraph ..).mpr (cycleGraph.mem_support_cycle u)
    have hv : v ∈ (cycleGraph.cycle m).toSubgraph.verts :=
      (SimpleGraph.Walk.mem_verts_toSubgraph ..).mpr (cycleGraph.mem_support_cycle v)
    exact (hsub.isVertexReachable ⟨u, hu⟩ ⟨v, hv⟩).map
      (cycleGraph.cycle m).toSubgraph.hom Subtype.val_injective

/-- Cycles `C_k` with `4 ≤ k` are triangle-free and hence contain no true twins. -/
theorem not_isTrueTwin_cycleGraph {k : ℕ} (hk : 4 ≤ k) :
    ∀ u v : Fin k, ¬ (cycleGraph k).IsTrueTwin u v := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  have htf : (cycleGraph (m + 4)).CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp hs.2
    obtain ⟨hab, hac, hbc⟩ := (SimpleGraph.is3Clique_triple_iff (G := cycleGraph (m + 4))).mp hs
    rw [cycleGraph_adj'] at hab hac hbc
    have hstep : ∀ x y : Fin (m + 4), (x - y).1 = 1 ∨ (y - x).1 = 1 →
        (x.1 + 1 = y.1 ∨ (x.1 = m + 3 ∧ y.1 = 0)) ∨
          (y.1 + 1 = x.1 ∨ (y.1 = m + 3 ∧ x.1 = 0)) := by
      intro x y h
      have hsucc : ∀ u v : Fin (m + 4), (v - u).1 = 1 →
          u.1 + 1 = v.1 ∨ (u.1 = m + 3 ∧ v.1 = 0) := by
        intro u v hvu
        have heq : v - u = ⟨1, by omega⟩ := Fin.ext hvu
        have hv : v = u + ⟨1, by omega⟩ := by
          have := congrArg (· + u) heq
          simpa [add_comm] using this
        have hval : v.1 = (u.1 + 1) % (m + 4) := by
          simpa [Fin.val_add] using congrArg Fin.val hv
        by_cases hlt : u.1 + 1 < m + 4
        · left
          rw [Nat.mod_eq_of_lt hlt] at hval
          omega
        · right
          have hu : u.1 = m + 3 := by omega
          rw [hu] at hval
          have hmod : (m + 3 + 1) % (m + 4) = 0 := Nat.mod_self (m + 4)
          omega
      rcases h with h1 | h2
      · exact Or.inr (hsucc y x h1)
      · exact Or.inl (hsucc x y h2)
    rcases hstep a b hab with (h1 | ⟨h1a, h1b⟩) | (h1 | ⟨h1a, h1b⟩) <;>
      rcases hstep a c hac with (h2 | ⟨h2a, h2b⟩) | (h2 | ⟨h2a, h2b⟩) <;>
      rcases hstep b c hbc with (h3 | ⟨h3a, h3b⟩) | (h3 | ⟨h3a, h3b⟩) <;> omega
  exact not_isTrueTwin_of_connected_cliqueFree_three (connected_cycleGraph_add_one (n := m + 3))
    (by simp) htf

/-- `C_3 = K_3` has no false twins. -/
theorem not_isFalseTwin_cycleGraph_three :
    ∀ u v : Fin 3, ¬ (cycleGraph 3).IsFalseTwin u v := by
  rw [cycleGraph_three_eq_top]
  exact fun _ _ ↦ SimpleGraph.not_isFalseTwin_top

/-- Paths `P_k` with `3 ≤ k` are triangle-free and hence contain no true twins. -/
theorem not_isTrueTwin_pathGraph {k : ℕ} (hk : 3 ≤ k) :
    ∀ u v : Fin k, ¬ (pathGraph k).IsTrueTwin u v := by
  have hconn : (pathGraph k).Connected := connected_pathGraph.mpr (by omega)
  exact not_isTrueTwin_of_connected_cliqueFree_three hconn (by simp; omega)
    (by simpa [pathGraph] using SimpleGraph.cliqueFree_hasse_three (α := Fin k))

/-- `P_2 = K_2` has no false twins. -/
theorem not_isFalseTwin_pathGraph_two :
    ∀ u v : Fin 2, ¬ (pathGraph 2).IsFalseTwin u v := by
  rw [pathGraph_two_eq_top]
  exact fun _ _ ↦ SimpleGraph.not_isFalseTwin_top

/-- Stars `S_k` with `3 ≤ k` are triangle-free and hence contain no true twins. -/
theorem not_isTrueTwin_starGraph {k : ℕ} (hk : 3 ≤ k) :
    ∀ u v : Fin k, ¬ (starGraph (⟨0, by omega⟩ : Fin k)).IsTrueTwin u v :=
  not_isTrueTwin_of_connected_cliqueFree_three (connected_starGraph _) (by simp; omega)
    (cliqueFree_starGraph_three _)

/-- The 5-vertex graph of Figure 1 (`\label{fig:windmill}`, `main.tex:729-766`): a triangle
`{0, 1, 2}` (`v_1, v_2, v_3`) together with two degree-1 leaves `3, 4` (`v_4, v_5`) adjacent to
`0` (`v_1`). -/
def windmillGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Adjacency characterization of `windmillGraph`. -/
theorem windmillGraph_adj_iff (u v : Fin 5) :
    windmillGraph.Adj u v ↔
      (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
  rfl

/-- `windmillGraph` is connected. -/
theorem windmillGraph_connected : windmillGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h0 : ∀ x : Fin 5, windmillGraph.Reachable 0 x := by
    intro x
    fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable ((windmillGraph_adj_iff 0 1).mpr (by decide))
    · exact SimpleGraph.Adj.reachable ((windmillGraph_adj_iff 0 2).mpr (by decide))
    · exact SimpleGraph.Adj.reachable ((windmillGraph_adj_iff 0 3).mpr (by decide))
    · exact SimpleGraph.Adj.reachable ((windmillGraph_adj_iff 0 4).mpr (by decide))
  exact (h0 u).symm.trans (h0 v)

/-- `windmillGraph` has a pair of true twins (`v_2 = 1` and `v_3 = 2`). -/
theorem windmillGraph_isTrueTwin : windmillGraph.IsTrueTwin 1 2 := by
  rw [SimpleGraph.isTrueTwin_iff]
  simp only [windmillGraph_adj_iff]
  decide

/-- `windmillGraph` has a pair of false twins (`v_4 = 3` and `v_5 = 4`). -/
theorem windmillGraph_isFalseTwin : windmillGraph.IsFalseTwin 3 4 := by
  rw [SimpleGraph.isFalseTwin_iff]
  simp only [windmillGraph_adj_iff]
  decide

/-- Structural obstruction for `windmillGraph` (`main.tex:753-762`): extending `windmillGraph` on
`Fin 5` by a single vertex `5` (`v_4'`) adjacent to `0` (`v_1`) and non-adjacent to `{1, 2, 4}`
(`v_2, v_3, v_5`) ALWAYS creates a new induced copy of `windmillGraph` that avoids `2` (`v_3`)
when `5` is adjacent to `3` (`v_4`), or avoids `4` (`v_5`) when `5` is non-adjacent to `3`. -/
theorem windmillGraph_reinsert_breaks_single_opt (G : SimpleGraph (Fin 6))
    (hprefix : prefixGraph G (by omega : 5 ≤ 6) = windmillGraph)
    (h05 : G.Adj 0 5) (h15 : ¬ G.Adj 1 5) (h25 : ¬ G.Adj 2 5) (h45 : ¬ G.Adj 4 5) :
    (∃ f : windmillGraph ↪g G, ∀ x : Fin 5, f x ≠ 2) ∨
      (∃ f : windmillGraph ↪g G, ∀ x : Fin 5, f x ≠ 4) := by
  have h50 : G.Adj 5 0 := h05.symm
  have h51 : ¬ G.Adj 5 1 := fun h ↦ h15 h.symm
  have h52 : ¬ G.Adj 5 2 := fun h ↦ h25 h.symm
  have h54 : ¬ G.Adj 5 4 := fun h ↦ h45 h.symm
  have hpre : ∀ a b : Fin 5, G.Adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ ↔ windmillGraph.Adj a b :=
    fun a b ↦ by
      have h := prefixGraph_adj G (by omega : 5 ≤ 6) a b
      rw [hprefix] at h
      exact h.symm
  have hG01 : G.Adj 0 1 := (hpre 0 1).mpr ((windmillGraph_adj_iff 0 1).mpr (by decide))
  have hG02 : G.Adj 0 2 := (hpre 0 2).mpr ((windmillGraph_adj_iff 0 2).mpr (by decide))
  have hG03 : G.Adj 0 3 := (hpre 0 3).mpr ((windmillGraph_adj_iff 0 3).mpr (by decide))
  have hG04 : G.Adj 0 4 := (hpre 0 4).mpr ((windmillGraph_adj_iff 0 4).mpr (by decide))
  have hG12 : G.Adj 1 2 := (hpre 1 2).mpr ((windmillGraph_adj_iff 1 2).mpr (by decide))
  have hG13 : ¬ G.Adj 1 3 := fun h ↦ by
    have := (windmillGraph_adj_iff 1 3).mp ((hpre 1 3).mp h); revert this; decide
  have hG14 : ¬ G.Adj 1 4 := fun h ↦ by
    have := (windmillGraph_adj_iff 1 4).mp ((hpre 1 4).mp h); revert this; decide
  have hG23 : ¬ G.Adj 2 3 := fun h ↦ by
    have := (windmillGraph_adj_iff 2 3).mp ((hpre 2 3).mp h); revert this; decide
  have hG24 : ¬ G.Adj 2 4 := fun h ↦ by
    have := (windmillGraph_adj_iff 2 4).mp ((hpre 2 4).mp h); revert this; decide
  have hG34 : ¬ G.Adj 3 4 := fun h ↦ by
    have := (windmillGraph_adj_iff 3 4).mp ((hpre 3 4).mp h); revert this; decide
  have hG10 := hG01.symm; have hG20 := hG02.symm; have hG30 := hG03.symm
  have hG40 := hG04.symm; have hG21 := hG12.symm
  have hG31 : ¬ G.Adj 3 1 := fun h ↦ hG13 h.symm
  have hG41 : ¬ G.Adj 4 1 := fun h ↦ hG14 h.symm
  have hG32 : ¬ G.Adj 3 2 := fun h ↦ hG23 h.symm
  have hG42 : ¬ G.Adj 4 2 := fun h ↦ hG24 h.symm
  have hG43 : ¬ G.Adj 4 3 := fun h ↦ hG34 h.symm
  by_cases h35 : G.Adj 3 5
  · -- Copy on `{0, 3, 5, 1, 4}` avoiding `2` (`v_3`).
    have h53 : G.Adj 5 3 := h35.symm
    let toF : Fin 5 → Fin 6 := ![0, 3, 5, 1, 4]
    let emb : windmillGraph ↪g G :=
      { toFun := toF
        inj' := by decide
        map_rel_iff' := by
          intro a b
          fin_cases a <;> fin_cases b <;>
            simp [toF, windmillGraph_adj_iff, h05, h50, h15, h51, h35, h53, h45, h54,
              hG01, hG10, hG03, hG30, hG04, hG40, hG13, hG31, hG14, hG41, hG34, hG43] }
    exact Or.inl ⟨emb, by intro x; fin_cases x <;> simp [emb, toF]⟩
  · -- Copy on `{0, 1, 2, 3, 5}` avoiding `4` (`v_5`).
    have h53 : ¬ G.Adj 5 3 := fun h ↦ h35 h.symm
    let toF : Fin 5 → Fin 6 := ![0, 1, 2, 3, 5]
    let emb : windmillGraph ↪g G :=
      { toFun := toF
        inj' := by decide
        map_rel_iff' := by
          intro a b
          fin_cases a <;> fin_cases b <;>
            simp [toF, windmillGraph_adj_iff, h05, h50, h15, h51, h25, h52, h35, h53,
              hG01, hG10, hG02, hG20, hG03, hG30, hG12, hG21, hG13, hG31, hG23, hG32] }
    exact Or.inr ⟨emb, by intro x; fin_cases x <;> simp [emb, toF]⟩

end WithoutPredictions

/-! ### Section 5: Lower bounds with predictions (Theorems 2–3, `P_2`, Lemma 6) -/

section WithPredictions

/-- **Theorem 2:** Let `H` be a connected graph with `k = |H| > 1` that
contains no two true twins or contains no two false twins. For every `p < 1` (in particular
`p ∈ [0, 1)`), no deterministic prediction algorithm achieves both consistency
`< k - 1 / (2 - p) * (k - 1)` and robustness `< k + p / (1 - p)`. -/
theorem lower_bound_predictions {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) (hcard : 1 < Fintype.card W)
    (htwin : (∀ u v : W, ¬ H.IsTrueTwin u v) ∨ (∀ u v : W, ¬ H.IsFalseTwin u v))
    {p : ℝ} (hp1 : p < 1) :
    ¬ ∃ alg : OnlinePredictionAlg H,
      consistency H alg <
          ENNReal.ofReal ((Fintype.card W : ℝ) - 1 / (2 - p) * ((Fintype.card W : ℝ) - 1)) ∧
        robustness H alg < ENNReal.ofReal ((Fintype.card W : ℝ) + p / (1 - p)) := by
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  rintro ⟨alg, hcon_lt, hrob_lt⟩
  obtain ⟨r, hr1, hr_lt, hcon⟩ := (consistency_lt_iff (H := H) (alg := alg)).mp hcon_lt
  obtain ⟨w, hw1, hw_lt, hrob⟩ := (robustness_lt_iff (H := H) (alg := alg)).mp hrob_lt
  let e := finGraphOfIso H
  have hconn' := connected_of_iso e hconn
  have hcon' := (isConsistent_congr e).mp hcon
  have hrob' := (isRobust_congr e).mp hrob
  have htrade : (Fintype.card W : ℝ) - 1 ≤ (r - 1) * (w - (Fintype.card W : ℝ) + 2) ∧
      (Fintype.card W : ℝ) ≤ w := by
    rcases htwin with ht | hf
    · have htf' := twinFreeFor_of_iso e ((twinFreeFor_iff H true).mpr ht)
      exact ⟨disjoint_tradeoff_fin hcard hconn' htf' hr1 hcon' hrob',
        card_le_of_isRobust_fin hcard htf'
          (noCrossGadgetCopy_disjoint (by omega) hconn' true) hrob'⟩
    · have htf' := twinFreeFor_of_iso e ((twinFreeFor_iff H false).mpr hf)
      exact ⟨disjoint_tradeoff_fin hcard hconn' htf' hr1 hcon' hrob',
        card_le_of_isRobust_fin hcard htf'
          (noCrossGadgetCopy_disjoint (by omega) hconn' false) hrob'⟩
  obtain ⟨hrel, hkw⟩ := htrade
  have h1mp : 0 < 1 - p := by linarith
  have h2mp : 0 < 2 - p := by linarith
  have hk1 : (0 : ℝ) < (Fintype.card W : ℝ) - 1 := by
    have : (1 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast hcard
    linarith
  have hw_bd : w - (Fintype.card W : ℝ) + 2 < (2 - p) / (1 - p) := by
    have h1 : w - (Fintype.card W : ℝ) < p / (1 - p) := by linarith
    have h2 : p / (1 - p) + 2 = (2 - p) / (1 - p) := by field_simp; ring
    linarith
  have hr_bd : r - 1 < (1 - p) * ((Fintype.card W : ℝ) - 1) / (2 - p) := by
    have h2 : (Fintype.card W : ℝ) - 1 / (2 - p) * ((Fintype.card W : ℝ) - 1) - 1 =
        (1 - p) * ((Fintype.card W : ℝ) - 1) / (2 - p) := by field_simp; ring
    linarith
  have hprod : (r - 1) * (w - (Fintype.card W : ℝ) + 2) <
      ((1 - p) * ((Fintype.card W : ℝ) - 1) / (2 - p)) * ((2 - p) / (1 - p)) := by
    have hrm1 : 0 ≤ r - 1 := by linarith
    have hw_pos : 0 < w - (Fintype.card W : ℝ) + 2 := by linarith
    have hr_pos : 0 < (1 - p) * ((Fintype.card W : ℝ) - 1) / (2 - p) := by positivity
    calc (r - 1) * (w - (Fintype.card W : ℝ) + 2)
        < ((1 - p) * ((Fintype.card W : ℝ) - 1) / (2 - p)) * (w - (Fintype.card W : ℝ) + 2) :=
          mul_lt_mul_of_pos_right hr_bd hw_pos
      _ < ((1 - p) * ((Fintype.card W : ℝ) - 1) / (2 - p)) * ((2 - p) / (1 - p)) :=
          mul_lt_mul_of_pos_left hw_bd hr_pos
  have hcancel : ((1 - p) * ((Fintype.card W : ℝ) - 1) / (2 - p)) * ((2 - p) / (1 - p)) =
      (Fintype.card W : ℝ) - 1 := by
    field_simp
  linarith

/-- Reusable predicate stating that `H` obeys the tight `(r, w)` lower-bound hyperbola
`(k - 1) ≤ (r - 1) * (w - k + 1)` and `k ≤ w`. -/
private def ObeysTightTradeoff {W : Type*} [Fintype W] (H : SimpleGraph W) : Prop :=
  ∀ (alg : OnlinePredictionAlg H) (r w : ℝ), 1 ≤ r → 1 ≤ w →
    IsConsistent H alg r → IsRobust H alg w →
    (Fintype.card W : ℝ) ≤ w ∧
      (Fintype.card W : ℝ) - 1 ≤ (r - 1) * (w - (Fintype.card W : ℝ) + 1)

private theorem obeysTightTradeoff_of_two_connected {W : Type*} [Fintype W] {H : SimpleGraph W}
    (h2 : H.IsVertexConnected 2)
    (htwin : (∀ u v : W, ¬ H.IsTrueTwin u v) ∨ (∀ u v : W, ¬ H.IsFalseTwin u v)) :
    ObeysTightTradeoff H := by
  have hcard3 : 3 ≤ Fintype.card W := by
    have := h2.add_one_le_natCard
    simpa using this
  have hcard : 1 < Fintype.card W := by omega
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hconn : H.Connected := (SimpleGraph.isVertexConnected_two_iff.mp h2).2.1
  intro alg r w hr1 _ hcon hrob
  let e := finGraphOfIso H
  have hconn' := connected_of_iso e hconn
  have h2' : (finGraphOf H).IsVertexConnected 2 := e.isVertexConnected_iff.mpr h2
  have hcon' := (isConsistent_congr e).mp hcon
  have hrob' := (isRobust_congr e).mp hrob
  rcases htwin with ht | hf
  · have htf' := twinFreeFor_of_iso e ((twinFreeFor_iff H true).mpr ht)
    have hnc := noCrossGadgetCopy_shareNoEdges_of_isVertexConnected_two h2' true
    exact ⟨card_le_of_isRobust_fin hcard htf' hnc hrob',
      tight_tradeoff_fin hcard hconn' (by decide) htf' hnc hr1 hcon' hrob'⟩
  · have htf' := twinFreeFor_of_iso e ((twinFreeFor_iff H false).mpr hf)
    have hnc := noCrossGadgetCopy_shareNoEdges_of_isVertexConnected_two h2' false
    exact ⟨card_le_of_isRobust_fin hcard htf' hnc hrob',
      tight_tradeoff_fin hcard hconn' (by decide) htf' hnc hr1 hcon' hrob'⟩

private theorem obeysTightTradeoff_path_two : ObeysTightTradeoff (pathGraph 2) := by
  intro alg r w hr1 _ hcon hrob
  have hconn : (pathGraph 2).Connected := connected_pathGraph.mpr (by decide)
  have htf : TwinFreeFor (pathGraph 2) false :=
    (twinFreeFor_iff (pathGraph 2) false).mpr not_isFalseTwin_pathGraph_two
  have hnc := noCrossGadgetCopy_shareNoEdges_of_card_eq_two hconn false
  simpa using And.intro (card_le_of_isRobust_fin (by decide) htf hnc hrob)
    (tight_tradeoff_fin (by decide) hconn (by decide) htf hnc hr1 hcon hrob)

private theorem obeysTightTradeoff_paths {k : ℕ} (hk : 5 ≤ k) :
    ObeysTightTradeoff (pathGraph k) := by
  intro alg r w hr1 _ hcon hrob
  have hconn : (pathGraph k).Connected := connected_pathGraph.mpr (by omega)
  have htf : TwinFreeFor (pathGraph k) true :=
    (twinFreeFor_iff (pathGraph k) true).mpr (not_isTrueTwin_pathGraph (by omega))
  have hnc := noCrossGadgetCopy_shareComplete_pathGraph hk
  simpa using And.intro (card_le_of_isRobust_fin (by omega) htf hnc hrob)
    (tight_tradeoff_fin (by omega) hconn (by decide) htf hnc hr1 hcon hrob)

private theorem lower_bound_of_obeysTightTradeoff {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hcard : 1 < Fintype.card W) (htight : ObeysTightTradeoff H)
    {p : ℝ} (hp1 : p < 1) :
    ¬ ∃ alg : OnlinePredictionAlg H,
      consistency H alg <
          ENNReal.ofReal ((Fintype.card W : ℝ) - p * ((Fintype.card W : ℝ) - 1)) ∧
        robustness H alg < ENNReal.ofReal ((Fintype.card W : ℝ) + p / (1 - p)) := by
  rintro ⟨alg, hcon_lt, hrob_lt⟩
  obtain ⟨r, hr1, hr_lt, hcon⟩ := (consistency_lt_iff (H := H) (alg := alg)).mp hcon_lt
  obtain ⟨w, hw1, hw_lt, hrob⟩ := (robustness_lt_iff (H := H) (alg := alg)).mp hrob_lt
  obtain ⟨hkw, hrel⟩ := htight alg r w hr1 hw1 hcon hrob
  have h1mp : 0 < 1 - p := by linarith
  have hk1 : (0 : ℝ) < (Fintype.card W : ℝ) - 1 := by
    have : (1 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast hcard
    linarith
  have hw_bd : w - (Fintype.card W : ℝ) + 1 < 1 / (1 - p) := by
    have h1 : p / (1 - p) + 1 = 1 / (1 - p) := by field_simp; ring
    linarith
  have hr_bd : r - 1 < (1 - p) * ((Fintype.card W : ℝ) - 1) := by linarith
  have hw_pos : 0 < w - (Fintype.card W : ℝ) + 1 := by linarith
  have hr_pos : 0 < (1 - p) * ((Fintype.card W : ℝ) - 1) := by positivity
  have hprod : (r - 1) * (w - (Fintype.card W : ℝ) + 1) <
      ((1 - p) * ((Fintype.card W : ℝ) - 1)) * (1 / (1 - p)) :=
    calc (r - 1) * (w - (Fintype.card W : ℝ) + 1)
        < ((1 - p) * ((Fintype.card W : ℝ) - 1)) * (w - (Fintype.card W : ℝ) + 1) :=
          mul_lt_mul_of_pos_right hr_bd hw_pos
      _ < ((1 - p) * ((Fintype.card W : ℝ) - 1)) * (1 / (1 - p)) :=
          mul_lt_mul_of_pos_left hw_bd hr_pos
  have hcancel : ((1 - p) * ((Fintype.card W : ℝ) - 1)) * (1 / (1 - p)) =
      (Fintype.card W : ℝ) - 1 := by field_simp
  linarith

/-- **Theorem 3:** Let `H` be a `2`-vertex-connected graph that
contains no two true twins or contains no two false twins. For every `p < 1` (in particular
`p ∈ [0, 1)`), no deterministic prediction algorithm achieves both consistency `< k - p * (k - 1)`
and robustness `< k + p / (1 - p)` (where `k = |H|`). -/
theorem lower_bound_predictions_two_connected {W : Type*} [Fintype W] {H : SimpleGraph W}
    (h2 : H.IsVertexConnected 2)
    (htwin : (∀ u v : W, ¬ H.IsTrueTwin u v) ∨ (∀ u v : W, ¬ H.IsFalseTwin u v))
    {p : ℝ} (hp1 : p < 1) :
    ¬ ∃ alg : OnlinePredictionAlg H,
      consistency H alg <
          ENNReal.ofReal ((Fintype.card W : ℝ) - p * ((Fintype.card W : ℝ) - 1)) ∧
        robustness H alg < ENNReal.ofReal ((Fintype.card W : ℝ) + p / (1 - p)) := by
  have hcard3 : 3 ≤ Fintype.card W := by
    have := h2.add_one_le_natCard
    simpa using this
  exact lower_bound_of_obeysTightTradeoff (by omega)
    (obeysTightTradeoff_of_two_connected h2 htwin) hp1

/-- **Tight lower bound for `H = P_2` (`main.tex:1076-1080`):** For `H = pathGraph 2` (the Delayed
Online Vertex Cover Problem), no deterministic prediction algorithm achieves both consistency
`< 2 - p` and robustness `< 2 + p / (1 - p)` for `p < 1` (in particular `p ∈ [0, 1)`). -/
theorem lower_bound_predictions_path_two {p : ℝ} (hp1 : p < 1) :
    ¬ ∃ alg : OnlinePredictionAlg (pathGraph 2),
      consistency (pathGraph 2) alg < ENNReal.ofReal ((2 : ℝ) - p * ((2 : ℝ) - 1)) ∧
        robustness (pathGraph 2) alg < ENNReal.ofReal ((2 : ℝ) + p / (1 - p)) := by
  simpa using lower_bound_of_obeysTightTradeoff (H := pathGraph 2) (by decide)
    obeysTightTradeoff_path_two hp1

/-- **Lemma 6:** For `H = pathGraph k` with `5 ≤ k`, no deterministic
prediction algorithm achieves both consistency `< k - p * (k - 1)` and robustness
`< k + p / (1 - p)` for any `p < 1` (in particular `p ∈ [0, 1)`). -/
theorem lower_bound_predictions_paths {k : ℕ} (hk : 5 ≤ k) {p : ℝ} (hp1 : p < 1) :
    ¬ ∃ alg : OnlinePredictionAlg (pathGraph k),
      consistency (pathGraph k) alg < ENNReal.ofReal ((k : ℝ) - p * ((k : ℝ) - 1)) ∧
        robustness (pathGraph k) alg < ENNReal.ofReal ((k : ℝ) + p / (1 - p)) := by
  simpa using lower_bound_of_obeysTightTradeoff (H := pathGraph k) (by simp; omega)
    (obeysTightTradeoff_paths hk) hp1

end WithPredictions

/-! ### Exact ratios of `Alg_p` and Pareto optimality -/

section ParetoOptimality

private theorem algP_consistency_eq_of_tight {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} (hcard : 1 < Fintype.card W) (htight : ObeysTightTradeoff H)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    consistency H (algP H p) =
      ENNReal.ofReal ((Fintype.card W : ℝ) - p * ((Fintype.card W : ℝ) - 1)) := by
  apply le_antisymm (algP_consistency_le H hp0 hp1)
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr1, hr_lt, hcon⟩ := (consistency_lt_iff (H := H) (alg := algP H p)).mp hlt
  have h1mp : 0 < 1 - p := by linarith
  have hk1 : (1 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast hcard
  have hw1 : 1 ≤ (Fintype.card W : ℝ) + p / (1 - p) := by
    have : 0 ≤ p / (1 - p) := div_nonneg hp0 h1mp.le
    linarith
  have hrob := ((isRWCompetitive_iff ..).mp (algP_isRWCompetitive H hp0 hp1)).2
  obtain ⟨_, hrel⟩ := htight (algP H p) r ((Fintype.card W : ℝ) + p / (1 - p)) hr1 hw1 hcon hrob
  have hsimp : (Fintype.card W : ℝ) + p / (1 - p) - (Fintype.card W : ℝ) + 1 = 1 / (1 - p) := by
    field_simp; ring
  rw [hsimp] at hrel
  have hr_bd : r - 1 < (1 - p) * ((Fintype.card W : ℝ) - 1) := by linarith
  have hprod : (r - 1) * (1 / (1 - p)) < ((1 - p) * ((Fintype.card W : ℝ) - 1)) * (1 / (1 - p)) :=
    mul_lt_mul_of_pos_right hr_bd (by positivity)
  have hcancel : ((1 - p) * ((Fintype.card W : ℝ) - 1)) * (1 / (1 - p)) =
      (Fintype.card W : ℝ) - 1 := by field_simp
  linarith

private theorem algP_robustness_eq_of_tight {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} (hcard : 1 < Fintype.card W) (htight : ObeysTightTradeoff H)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    robustness H (algP H p) = ENNReal.ofReal ((Fintype.card W : ℝ) + p / (1 - p)) := by
  apply le_antisymm (algP_robustness_le H hp0 hp1)
  by_contra hlt
  push Not at hlt
  obtain ⟨w, hw1, hw_lt, hrob⟩ := (robustness_lt_iff (H := H) (alg := algP H p)).mp hlt
  have h1mp : 0 < 1 - p := by linarith
  have hk1 : (1 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast hcard
  have hr1 : 1 ≤ (Fintype.card W : ℝ) - p * ((Fintype.card W : ℝ) - 1) := by nlinarith
  have hcon := ((isRWCompetitive_iff ..).mp (algP_isRWCompetitive H hp0 hp1)).1
  obtain ⟨_, hrel⟩ := htight (algP H p)
    ((Fintype.card W : ℝ) - p * ((Fintype.card W : ℝ) - 1)) w hr1 hw1 hcon hrob
  have hw_bd : w - (Fintype.card W : ℝ) + 1 < 1 / (1 - p) := by
    have : p / (1 - p) + 1 = 1 / (1 - p) := by field_simp; ring
    linarith
  have hrm1 : (Fintype.card W : ℝ) - p * ((Fintype.card W : ℝ) - 1) - 1 =
      (1 - p) * ((Fintype.card W : ℝ) - 1) := by ring
  rw [hrm1] at hrel
  have hr_pos : 0 < (1 - p) * ((Fintype.card W : ℝ) - 1) := by positivity
  have hprod : ((1 - p) * ((Fintype.card W : ℝ) - 1)) * (w - (Fintype.card W : ℝ) + 1) <
      ((1 - p) * ((Fintype.card W : ℝ) - 1)) * (1 / (1 - p)) :=
    mul_lt_mul_of_pos_left hw_bd hr_pos
  have hcancel : ((1 - p) * ((Fintype.card W : ℝ) - 1)) * (1 / (1 - p)) =
      (Fintype.card W : ℝ) - 1 := by field_simp
  linarith

private theorem algOne_robustness_eq_top {W : Type*} [Fintype W] [Nonempty W] {H : SimpleGraph W}
    (hconn : H.Connected) (hcard : 1 < Fintype.card W) :
    robustness H (algOne H) = ⊤ := by
  by_contra hne
  let w₀ : ℝ := (robustness H (algOne H)).toReal
  have hw₀_nn : 0 ≤ w₀ := ENNReal.toReal_nonneg
  have hlt : robustness H (algOne H) < ENNReal.ofReal (w₀ + 1) := by
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨w, _, _, hrob⟩ := (robustness_lt_iff (H := H) (alg := algOne H)).mp hlt
  exact algOne_not_isRobust H hconn hcard w hrob

private theorem algP_dominates_finite_of_tight {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} (hcard : 1 < Fintype.card W) (htight : ObeysTightTradeoff H)
    (alg' : OnlinePredictionAlg H) (hfin : robustness H alg' ≠ ⊤) :
    ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ Dominates H (algP H p) alg' := by
  let k : ℝ := (Fintype.card W : ℝ)
  have hk1 : (1 : ℝ) < k := by dsimp only [k]; exact_mod_cast hcard
  let w₀ : ℝ := (robustness H alg').toReal
  have hw₀_eq : robustness H alg' = ENNReal.ofReal w₀ := (ENNReal.ofReal_toReal hfin).symm
  have hw₀_nn : 0 ≤ w₀ := ENNReal.toReal_nonneg
  have hkw₀ : k ≤ w₀ := by
    by_contra hlt
    push Not at hlt
    have hlt' : robustness H alg' < ENNReal.ofReal k := by
      rw [hw₀_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt
    obtain ⟨w, hw1, hw_lt, hrob⟩ := (robustness_lt_iff (H := H) (alg := alg')).mp hlt'
    -- Any finite robustness implies `alg'` is `(w, w)`-competitive (`IsConsistent H alg' w`).
    have hcon : IsConsistent H alg' w := by
      rw [isConsistent_iff]
      obtain ⟨α, hα, hb⟩ := (isRobust_iff H alg' w).mp hrob
      refine ⟨α, hα, fun G ↦ ?_⟩
      obtain ⟨u, hu⟩ := exists_isCorrectAdvice H G
      exact ⟨u, hu, hb G u⟩
    have hle := (htight alg' w w hw1 hw1 hcon hrob).1
    linarith
  let p : ℝ := (w₀ - k) / (w₀ - k + 1)
  have hden : 0 < w₀ - k + 1 := by linarith
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hden.le
  have hp1 : p < 1 := by
    rw [div_lt_one hden]
    linarith
  have h1mp : 1 - p = 1 / (w₀ - k + 1) := by
    dsimp only [p]
    field_simp
    ring
  have hw_match : k + p / (1 - p) = w₀ := by
    rw [h1mp]
    dsimp only [p]
    field_simp
    ring
  refine ⟨p, hp0, hp1, (dominates_iff H (algP H p) alg').mpr ⟨?_, ?_⟩⟩
  · -- `consistency H (algP H p) ≤ consistency H alg'`
    rw [algP_consistency_eq_of_tight hcard htight hp0 hp1]
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr1, hr_lt, hcon⟩ := (consistency_lt_iff (H := H) (alg := alg')).mp hlt
    have hr_bd : r - 1 < (1 - p) * (k - 1) := by linarith
    have hgap : (r - 1) * (w₀ - k + 1) < k - 1 := by
      have h1 : (r - 1) * (w₀ - k + 1) < ((1 - p) * (k - 1)) * (w₀ - k + 1) :=
        mul_lt_mul_of_pos_right hr_bd hden
      have h2 : ((1 - p) * (k - 1)) * (w₀ - k + 1) = k - 1 := by
        rw [h1mp]; field_simp
      linarith
    -- Pick `ε > 0` small enough that `(r - 1) * (w₀ + ε - k + 1) < k - 1`.
    let δ : ℝ := (k - 1) - (r - 1) * (w₀ - k + 1)
    have hδ : 0 < δ := by linarith
    let ε : ℝ := δ / (r + 1)
    have hε : 0 < ε := by positivity
    have hrob_lt : robustness H alg' < ENNReal.ofReal (w₀ + ε) := by
      rw [hw₀_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    obtain ⟨w, hw1, hw_lt, hrob⟩ := (robustness_lt_iff (H := H) (alg := alg')).mp hrob_lt
    obtain ⟨_, hrel⟩ := htight alg' r w hr1 hw1 hcon hrob
    have hrm1 : 0 ≤ r - 1 := by linarith
    have hstep1 : (r - 1) * (w - k + 1) ≤ (r - 1) * (w₀ + ε - k + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hrm1
    have hstep2 : (r - 1) * ε < δ := by
      have hdiv : (r - 1) * (δ / (r + 1)) < (r + 1) * (δ / (r + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      have hcancel : (r + 1) * (δ / (r + 1)) = δ := by field_simp
      linarith
    have hexpand : (r - 1) * (w₀ + ε - k + 1) = (r - 1) * (w₀ - k + 1) + (r - 1) * ε := by ring
    linarith
  · -- `robustness H (algP H p) ≤ robustness H alg'`
    rw [algP_robustness_eq_of_tight hcard htight hp0 hp1, hw_match, hw₀_eq]

private theorem isParetoOptimal_of_tight {W : Type*} [Fintype W] [Nonempty W] {H : SimpleGraph W}
    (hconn : H.Connected) (hcard : 1 < Fintype.card W) (htight : ObeysTightTradeoff H) :
    IsParetoOptimal H
      ({alg | ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ alg = algP H p} ∪ {algOne H}) := by
  let k : ℝ := (Fintype.card W : ℝ)
  have hk1 : (1 : ℝ) < k := by dsimp only [k]; exact_mod_cast hcard
  rw [isParetoOptimal_iff]
  constructor
  · intro alg₁ h1 alg₂ h2 hne hdom
    obtain ⟨hdom_c, hdom_r⟩ := (dominates_iff H alg₁ alg₂).mp hdom
    rcases h1 with ⟨p₁, hp10, hp11, rfl⟩ | h1eq <;> rcases h2 with ⟨p₂, hp20, hp21, rfl⟩ | h2eq
    · have hp_ne : p₁ ≠ p₂ := fun heq ↦ hne (heq ▸ rfl)
      rw [algP_consistency_eq_of_tight hcard htight hp10 hp11,
        algP_consistency_eq_of_tight hcard htight hp20 hp21] at hdom_c
      rw [algP_robustness_eq_of_tight hcard htight hp10 hp11,
        algP_robustness_eq_of_tight hcard htight hp20 hp21] at hdom_r
      have h1m1 : 0 < 1 - p₁ := by linarith
      have h1m2 : 0 < 1 - p₂ := by linarith
      have hc_pos : 0 < k - p₂ * (k - 1) := by nlinarith
      have hr_pos : 0 < k + p₂ / (1 - p₂) := by
        have hdiv : 0 ≤ p₂ / (1 - p₂) := div_nonneg hp20 h1m2.le
        linarith
      have hc_le : k - p₁ * (k - 1) ≤ k - p₂ * (k - 1) :=
        (ENNReal.ofReal_le_ofReal_iff hc_pos.le).mp hdom_c
      have hr_le : k + p₁ / (1 - p₁) ≤ k + p₂ / (1 - p₂) :=
        (ENNReal.ofReal_le_ofReal_iff hr_pos.le).mp hdom_r
      have hp_ge : p₂ ≤ p₁ := by nlinarith
      have hfrac_le : p₁ / (1 - p₁) ≤ p₂ / (1 - p₂) := by linarith
      have hp_le : p₁ ≤ p₂ := by
        have hmul : p₁ * (1 - p₂) ≤ p₂ * (1 - p₁) :=
          (div_le_div_iff₀ h1m1 h1m2).mp hfrac_le
        linarith
      exact hp_ne (le_antisymm hp_le hp_ge)
    · rw [Set.mem_singleton_iff] at h2eq
      subst h2eq
      rw [algP_consistency_eq_of_tight hcard htight hp10 hp11,
        algOne_consistency_eq_one H] at hdom_c
      have hlt : (1 : ℝ) < k - p₁ * (k - 1) := by nlinarith
      have hlt' : (1 : ENNReal) < ENNReal.ofReal (k - p₁ * (k - 1)) := by
        simpa using (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt
      exact not_lt_of_ge hdom_c hlt'
    · rw [Set.mem_singleton_iff] at h1eq
      subst h1eq
      rw [algOne_robustness_eq_top hconn hcard,
        algP_robustness_eq_of_tight hcard htight hp20 hp21] at hdom_r
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hdom_r)
    · rw [Set.mem_singleton_iff] at h1eq h2eq
      exact hne (h1eq.trans h2eq.symm)
  · intro alg'
    by_cases hfin : robustness H alg' = ⊤
    · refine ⟨algOne H, Or.inr rfl, (dominates_iff H (algOne H) alg').mpr ⟨?_, ?_⟩⟩
      · rw [algOne_consistency_eq_one H]
        exact one_le_consistency alg'
      · rw [hfin]
        exact le_top
    · obtain ⟨p, hp0, hp1, hdom⟩ := algP_dominates_finite_of_tight hcard htight alg' hfin
      exact ⟨algP H p, Or.inl ⟨p, hp0, hp1, rfl⟩, hdom⟩

/-- Exact consistency of `Alg_p` on any `2`-vertex-connected twin-free graph `H`. -/
theorem algP_consistency_eq_two_connected {W : Type*} [Fintype W] [Nonempty W] {H : SimpleGraph W}
    (h2 : H.IsVertexConnected 2)
    (htwin : (∀ u v : W, ¬ H.IsTrueTwin u v) ∨ (∀ u v : W, ¬ H.IsFalseTwin u v))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    consistency H (algP H p) =
      ENNReal.ofReal ((Fintype.card W : ℝ) - p * ((Fintype.card W : ℝ) - 1)) := by
  have hcard3 : 3 ≤ Fintype.card W := by simpa using h2.add_one_le_natCard
  exact algP_consistency_eq_of_tight (by omega) (obeysTightTradeoff_of_two_connected h2 htwin)
    hp0 hp1

/-- Exact robustness of `Alg_p` on any `2`-vertex-connected twin-free graph `H`. -/
theorem algP_robustness_eq_two_connected {W : Type*} [Fintype W] [Nonempty W] {H : SimpleGraph W}
    (h2 : H.IsVertexConnected 2)
    (htwin : (∀ u v : W, ¬ H.IsTrueTwin u v) ∨ (∀ u v : W, ¬ H.IsFalseTwin u v))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    robustness H (algP H p) = ENNReal.ofReal ((Fintype.card W : ℝ) + p / (1 - p)) := by
  have hcard3 : 3 ≤ Fintype.card W := by simpa using h2.add_one_le_natCard
  exact algP_robustness_eq_of_tight (by omega) (obeysTightTradeoff_of_two_connected h2 htwin)
    hp0 hp1

/-- **Pareto optimality for `2`-vertex-connected twin-free `H` (Corollary of Theorems 1 & 3):**
the family `{Alg_p | p ∈ [0, 1)} ∪ {Alg_1}` is Pareto-optimal for the Delayed Connected
`H`-Node-Deletion Problem with predictions. -/
theorem algP_isParetoOptimal_two_connected {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} (h2 : H.IsVertexConnected 2)
    (htwin : (∀ u v : W, ¬ H.IsTrueTwin u v) ∨ (∀ u v : W, ¬ H.IsFalseTwin u v)) :
    IsParetoOptimal H
      ({alg | ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ alg = algP H p} ∪ {algOne H}) := by
  have hcard3 : 3 ≤ Fintype.card W := by simpa using h2.add_one_le_natCard
  exact isParetoOptimal_of_tight (SimpleGraph.isVertexConnected_two_iff.mp h2).2.1 (by omega)
    (obeysTightTradeoff_of_two_connected h2 htwin)

/-- Every algorithm with finite robustness on a `2`-vertex-connected twin-free graph `H` is
dominated by some `Alg_p` with `p ∈ [0, 1)`. -/
theorem algP_dominates_finite_robustness_two_connected {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} (h2 : H.IsVertexConnected 2)
    (htwin : (∀ u v : W, ¬ H.IsTrueTwin u v) ∨ (∀ u v : W, ¬ H.IsFalseTwin u v))
    (alg' : OnlinePredictionAlg H) (hfin : robustness H alg' ≠ ⊤) :
    ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ Dominates H (algP H p) alg' := by
  have hcard3 : 3 ≤ Fintype.card W := by simpa using h2.add_one_le_natCard
  exact algP_dominates_finite_of_tight (by omega) (obeysTightTradeoff_of_two_connected h2 htwin)
    alg' hfin

/-- **Pareto optimality for `H = P_2` (`main.tex:1076-1080`):** `{Alg_p | p ∈ [0, 1)} ∪ {Alg_1}` is
Pareto-optimal for `pathGraph 2`. -/
theorem algP_isParetoOptimal_path_two :
    IsParetoOptimal (pathGraph 2)
      ({alg | ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ alg = algP (pathGraph 2) p} ∪ {algOne (pathGraph 2)}) :=
  isParetoOptimal_of_tight (connected_pathGraph.mpr (by decide)) (by decide)
    obeysTightTradeoff_path_two

/-- **Pareto optimality for `H = P_k`, `5 ≤ k` (Corollary of Theorem 1 & Lemma 6):**
`{Alg_p | p ∈ [0, 1)} ∪ {Alg_1}` is Pareto-optimal for `pathGraph k`. -/
theorem algP_isParetoOptimal_paths {k : ℕ} [NeZero k] (hk : 5 ≤ k) :
    IsParetoOptimal (pathGraph k)
      ({alg | ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ alg = algP (pathGraph k) p} ∪ {algOne (pathGraph k)}) :=
  isParetoOptimal_of_tight (connected_pathGraph.mpr (by omega)) (by simp; omega)
    (obeysTightTradeoff_paths hk)

end ParetoOptimality

/-! ### Concrete intended-domain non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete intended-domain witness for Theorems 1–3, Lemmas 3–4, Remark 1, and Pareto
optimality: `cycleGraph 5` is connected, `2`-vertex-connected, has `5 > 1` vertices, and contains
neither true twins nor false twins. -/
theorem witness_cycleGraph_five_hypotheses :
    1 < Fintype.card (Fin 5) ∧
      (cycleGraph 5).Connected ∧
      (cycleGraph 5).IsVertexConnected 2 ∧
      (∀ u v : Fin 5, ¬ (cycleGraph 5).IsTrueTwin u v) ∧
      (∀ u v : Fin 5, ¬ (cycleGraph 5).IsFalseTwin u v) := by
  have hnt := SimpleGraph.not_hasTwinPair_cycleGraph_five
  refine ⟨by decide, connected_cycleGraph_add_one (n := 4),
    isVertexConnected_two_cycleGraph (by decide),
    fun u v h ↦ hnt ⟨u, v, h.areTwins⟩, fun u v h ↦ hnt ⟨u, v, h.areTwins⟩⟩

/-- Concrete evaluation witness: on `cycleGraph 5`, `Alg_{1/2}` achieves exact consistency `3` and
exact robustness `6`. -/
theorem witness_algP_cycleGraph_five :
    consistency (cycleGraph 5) (algP (cycleGraph 5) (1 / 2)) = ENNReal.ofReal 3 ∧
      robustness (cycleGraph 5) (algP (cycleGraph 5) (1 / 2)) = ENNReal.ofReal 6 := by
  obtain ⟨_, _, h2, ht, _⟩ := witness_cycleGraph_five_hypotheses
  have hc := algP_consistency_eq_two_connected h2 (Or.inl ht) (p := 1 / 2) (by norm_num)
    (by norm_num)
  have hr := algP_robustness_eq_two_connected h2 (Or.inl ht) (p := 1 / 2) (by norm_num)
    (by norm_num)
  constructor
  · rw [hc, Fintype.card_fin]
    congr 1
    norm_num
  · rw [hr, Fintype.card_fin]
    congr 1
    norm_num

/-- Concrete witness instantiating Lemma 6 and Pareto optimality on `pathGraph 5`. -/
theorem witness_pathGraph_five_pareto :
    IsParetoOptimal (pathGraph 5)
      ({alg | ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ alg = algP (pathGraph 5) p} ∪ {algOne (pathGraph 5)}) :=
  algP_isParetoOptimal_paths (k := 5) (by decide)

end NonVacuityWitnesses

end Papers.arxiv_2501_14537
