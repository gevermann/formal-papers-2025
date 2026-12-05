module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer M. Albalahi, Shibsankar Das, Akbar
   Ali, Jayjit Barman, Amjad E. Hamza, "On the Hyperbolic Sombor Index and Its Counterpart",
   arXiv:2510.24809, https://arxiv.org/abs/2510.24809v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.HyperbolicSombor
public import PaperLib.Combinatorics.TopologicalIndex.BondIncidentDegree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.TopologicalIndex.Parametric
import Mathlib.Tactic.Positivity

/-!
# Complementary Diminished Sombor Index (Section 3 of Albalahi et al.)

Formalization (under standard Lean axioms) of Section 3 of Albalahi, Das, Ali, Barman, and Hamza,
*On the Hyperbolic Sombor Index and Its Counterpart* (`arXiv:2510.24809v1`):

- `obs_3_1`, `obs_3_1_connected`, `obs_3_1_disconnected_counterexample`: $CDSO(G) \le HSO(G)$ and
  regularity equality characterizations.
- `prop_3_1`, `cor_3_1`: sharp size and order bounds for connected graphs.
- `prop_3_2_i`, `prop_3_2_ii`, `prop_3_2`: relations between $CDSO(G)$, $SO(G)$, and $M_1(G)$.
- `prop_3_3`, `prop_3_3_nonvacuity`: edge-addition decrease $CDSO(G + uv) < CDSO(G)$ on
  $K_{13} \sqcup K_4$.
- `prop_3_4_printed_counterexample`, `prop_3_4_repaired`, `prop_3_4_nonvacuity`: $P_5$
  counterexample to the printed $HSO$ conclusion of Proposition 3.4 plus the sharp `CDSO` repair.
- `prop_3_5`, `prop_3_6`, `prop_3_6_nonvacuity`: BID bound for connected graphs ($n \ge 4$) and
  sharp star/path bounds for trees ($n \ge 4$).
-/

public section

open scoped Finset

namespace Papers.arxiv_2510_24809

open SimpleGraph

/-! ### Helper Lemmas -/

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 ≤ b ^ 2) : a ≤ b := (sq_le_sq₀ ha hb).mp h

private lemma lt_of_sq_lt_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b :=
  lt_of_le_of_lt (le_abs_self a) ((sq_lt_sq.mp h).trans_eq (abs_of_nonneg hb))

private lemma adj_degree_pos {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u ∧ 1 ≤ G.degree v :=
  ⟨(G.degree_pos_iff_exists_adj u).mpr ⟨v, h⟩, (G.degree_pos_iff_exists_adj v).mpr ⟨u, h.symm⟩⟩

private lemma maxDegree_pos_of_one_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) : 1 ≤ G.maxDegree := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp hm
  induction e using Sym2.ind with | _ u v =>
    exact (adj_degree_pos (G.mem_edgeFinset.mp he)).1.trans (G.degree_le_maxDegree u)

private lemma connected_adj_degree_eq_iff_isRegular {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hc : G.Connected) :
    (∀ u v, G.Adj u v → G.degree u = G.degree v) ↔ G.IsRegular := by
  refine ⟨fun h ↦ ?_, fun ⟨d, hd⟩ u v _ ↦ by rw [hd u, hd v]⟩
  obtain ⟨v₀⟩ := hc.nonempty
  exact ⟨G.degree v₀, fun v ↦ (G.isComponentRegular_iff_reachable_degree_eq).mp
    ((G.isComponentRegular_iff_adj_degree_eq).mpr h) (hc v v₀)⟩

private lemma edgeDegreeSum_eq_iff_of_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w₁ w₂ : ℕ → ℕ → ℝ}
    (hw₁ : ∀ x y, w₁ x y = w₁ y x) (hw₂ : ∀ x y, w₂ x y = w₂ y x)
    (hle : ∀ u v, G.Adj u v → w₁ (G.degree u) (G.degree v) ≤ w₂ (G.degree u) (G.degree v)) :
    G.edgeDegreeSum w₁ hw₁ = G.edgeDegreeSum w₂ hw₂ ↔
      ∀ u v, G.Adj u v → w₁ (G.degree u) (G.degree v) = w₂ (G.degree u) (G.degree v) := by
  rw [edgeDegreeSum_def, edgeWeightSum_def, edgeDegreeSum_def, edgeWeightSum_def,
    Finset.sum_eq_sum_iff_of_le fun e he ↦ by
      induction e using Sym2.ind with | _ u v => exact hle u v (G.mem_edgeFinset.mp he)]
  refine ⟨fun h u v huv ↦ h s(u, v) (G.mem_edgeFinset.mpr huv), fun h e he ↦ ?_⟩
  induction e using Sym2.ind with | _ u v => exact h u v (G.mem_edgeFinset.mp he)

private lemma sqrt_sq_add_one_div_le_cdso_aux {x y Δ : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hyΔ : y ≤ Δ) :
    Real.sqrt (Δ ^ 2 + 1) / Δ ≤ complementaryDiminishedSomborWeight x y ∧
      (complementaryDiminishedSomborWeight x y = Real.sqrt (Δ ^ 2 + 1) / Δ ↔ x = 1 ∧ y = Δ) := by
  have hy0 : 0 < y := by linarith
  have hΔ0 : 0 < Δ := by linarith
  rw [complementaryDiminishedSomborWeight_def, max_eq_right hxy]
  refine ⟨?_, ⟨fun heq ↦ ?_, fun ⟨hx1, hyΔ'⟩ ↦ by rw [hx1, hyΔ', one_pow, add_comm]⟩⟩
  · rw [div_le_div_iff₀ hΔ0 hy0, mul_comm _ y, mul_comm _ Δ]
    refine le_of_sq_le_sq_nonneg (by positivity) (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (Δ * x - y), show y ≤ Δ * x by nlinarith]
  · have hsq := congrArg (· ^ 2) (show y * Real.sqrt (Δ ^ 2 + 1) =
        Δ * Real.sqrt (x ^ 2 + y ^ 2) by
      rw [mul_comm y, mul_comm Δ]; exact (div_eq_div_iff hΔ0.ne' hy0.ne').mp heq.symm)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have hprod : y = Δ * x := (sq_eq_sq₀ hy0.le (by positivity)).mp (by rw [mul_pow]; linarith)
    have hx1 : x = 1 := le_antisymm (le_of_mul_le_mul_left (by linarith : Δ * x ≤ Δ * 1) hΔ0) hx
    rw [hx1, mul_one] at hprod; exact ⟨hx1, hprod⟩

private lemma sqrt_sq_add_one_div_le_cdso {x y Δ : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxΔ : x ≤ Δ) (hyΔ : y ≤ Δ) :
    Real.sqrt (Δ ^ 2 + 1) / Δ ≤ complementaryDiminishedSomborWeight x y ∧
      (complementaryDiminishedSomborWeight x y = Real.sqrt (Δ ^ 2 + 1) / Δ ↔
        (x = 1 ∧ y = Δ) ∨ (x = Δ ∧ y = 1)) := by
  rcases le_total x y with hxy | hyx
  · obtain ⟨hle, heq⟩ := sqrt_sq_add_one_div_le_cdso_aux hx hxy hyΔ
    exact ⟨hle, heq.trans ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩⟩
  · rw [complementaryDiminishedSomborWeight_comm]
    obtain ⟨hle, heq⟩ := sqrt_sq_add_one_div_le_cdso_aux hy hyx hxΔ
    exact ⟨hle, heq.trans ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩,
      fun h ↦ h.elim (fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩) fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩⟩

private lemma sqrt_sq_add_one_div_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.sqrt (b ^ 2 + 1) / b ≤ Real.sqrt (a ^ 2 + 1) / a := by
  rw [div_le_div_iff₀ (lt_of_lt_of_le ha hab) ha, mul_comm _ a, mul_comm _ b]
  refine le_of_sq_le_sq_nonneg (by positivity)
    (mul_nonneg (lt_of_lt_of_le ha hab).le (Real.sqrt_nonneg _)) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (b - a)]

/-! ### 1. Observation (`L350–351`) -/

/-- Global comparison $CDSO(G) \le HSO(G)$ with component-regular equality characterization. -/
theorem obs_3_1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.complementaryDiminishedSomborIndex ≤ G.hyperbolicSomborIndex ∧
      (G.complementaryDiminishedSomborIndex = G.hyperbolicSomborIndex ↔ G.IsComponentRegular) :=
  ⟨G.complementaryDiminishedSomborIndex_le_hyperbolicSomborIndex,
    G.complementaryDiminishedSomborIndex_eq_hyperbolicSomborIndex_iff⟩

/-- Connected form of `obs_3_1`: $CDSO(G) \le HSO(G)$ with equality iff `G.IsRegular`. -/
theorem obs_3_1_connected {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) :
    G.complementaryDiminishedSomborIndex ≤ G.hyperbolicSomborIndex ∧
      (G.complementaryDiminishedSomborIndex = G.hyperbolicSomborIndex ↔ G.IsRegular) :=
  ⟨G.complementaryDiminishedSomborIndex_le_hyperbolicSomborIndex,
    hconn.complementaryDiminishedSomborIndex_eq_hyperbolicSomborIndex_iff⟩

/-- Disconnected counterexample to global regularity in `obs_3_1`: $K_2 \sqcup K_3$ attains
$CDSO = HSO$ without being globally regular. -/
theorem obs_3_1_disconnected_counterexample :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).complementaryDiminishedSomborIndex =
        ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).hyperbolicSomborIndex ∧
      ¬ ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).IsRegular :=
  ⟨top_fin_two_sum_top_fin_three_hso_cdso_witness.1,
    top_fin_two_sum_top_fin_three_hso_cdso_witness.2.2⟩

/-! ### 2. Proposition 3.1 and Corollary 3.1 (`prop-size-bound`, `cor-cnctd-graphs`) -/

/-- **Proposition 3.1**: On a connected graph of size `m ≥ 1`,
`m * √(Δ² + 1) / Δ ≤ CDSO(G) ≤ m * √2`, with equality iff `G` is a star `S_{m+1}` on the
left and regular on the right. -/
theorem prop_3_1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hm : 1 ≤ #G.edgeFinset) :
    (G.complementaryDiminishedSomborIndex ≤ (#G.edgeFinset : ℝ) * Real.sqrt 2 ∧
      (G.complementaryDiminishedSomborIndex = (#G.edgeFinset : ℝ) * Real.sqrt 2 ↔ G.IsRegular)) ∧
    ((#G.edgeFinset : ℝ) * Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / (G.maxDegree : ℝ) ≤
      G.complementaryDiminishedSomborIndex ∧
      (G.complementaryDiminishedSomborIndex =
        (#G.edgeFinset : ℝ) * Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / (G.maxDegree : ℝ) ↔
        Nonempty (G ≃g starGraph (0 : Fin (#G.edgeFinset + 1))))) := by
  refine ⟨⟨G.complementaryDiminishedSomborIndex_le_card_edgeFinset_mul_sqrt_two,
    hconn.complementaryDiminishedSomborIndex_eq_card_edgeFinset_mul_sqrt_two_iff⟩, ?_⟩
  have hpt : ∀ u v, G.Adj u v →
      Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / (G.maxDegree : ℝ) ≤
        complementaryDiminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) ∧
      (complementaryDiminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) =
        Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / (G.maxDegree : ℝ) ↔
        (G.degree u = 1 ∧ G.degree v = G.maxDegree) ∨
          (G.degree u = G.maxDegree ∧ G.degree v = 1)) := fun u v huv ↦ by
    obtain ⟨hle, heq⟩ := sqrt_sq_add_one_div_le_cdso
      (by exact_mod_cast (adj_degree_pos huv).1) (by exact_mod_cast (adj_degree_pos huv).2)
      (Nat.cast_le.mpr (G.degree_le_maxDegree u)) (Nat.cast_le.mpr (G.degree_le_maxDegree v))
    exact ⟨hle, heq.trans ⟨fun h ↦ by norm_cast at h, fun h ↦ by norm_cast⟩⟩
  refine ⟨(by rw [mul_div_assoc, complementaryDiminishedSomborIndex_def]
              exact G.card_mul_le_edgeDegreeSum _ fun u v huv ↦ (hpt u v huv).1),
    ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩⟩
  · rw [mul_div_assoc, complementaryDiminishedSomborIndex_def, eq_comm, ← G.edgeDegreeSum_const _,
      edgeDegreeSum_eq_iff_of_le _ _ fun u v huv ↦ (hpt u v huv).1] at heq
    exact hconn.nonempty_iso_starGraph_of_forall_adj_degree_one_max
      (Finset.card_pos.mp hm) fun u v huv ↦ (hpt u v huv).2.mp (heq u v huv).symm
  · have : Nontrivial (Fin (#G.edgeFinset + 1)) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
    have hmax : G.maxDegree = #G.edgeFinset := by
      rw [e.maxDegree_eq]
      refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun w ↦ ?_) ?_
      · by_cases hw : w = 0
        · rw [hw, degree_starGraph_center, Fintype.card_fin]; omega
        · rw [degree_starGraph_of_ne_center hw]; exact hm
      · have h0 := degree_le_maxDegree (G := starGraph (0 : Fin (#G.edgeFinset + 1))) 0
        rw [degree_starGraph_center, Fintype.card_fin] at h0; omega
    rw [e.complementaryDiminishedSomborIndex_eq, complementaryDiminishedSomborIndex_starGraph,
      Fintype.card_fin, Nat.add_sub_cancel, hmax,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- **Corollary 3.1**: For a connected graph of order `n ≥ 3`,
`√((n - 1)² + 1) ≤ CDSO(G) ≤ n(n - 1) / √2`, with left equality iff `G ≃g S_n` and right
equality iff `G = ⊤`. -/
theorem cor_3_1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    (Real.sqrt (((Fintype.card V : ℝ) - 1) ^ 2 + 1) ≤ G.complementaryDiminishedSomborIndex ∧
      G.complementaryDiminishedSomborIndex ≤
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / Real.sqrt 2) ∧
    (G.complementaryDiminishedSomborIndex = Real.sqrt (((Fintype.card V : ℝ) - 1) ^ 2 + 1) ↔
      Nonempty (G ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V)))) ∧
    (G.complementaryDiminishedSomborIndex =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / Real.sqrt 2 ↔ G = ⊤) := by
  have hm_ge : Fintype.card V - 1 ≤ #G.edgeFinset := hconn.card_sub_one_le_card_edgeFinset
  have hm : 1 ≤ #G.edgeFinset := by omega
  obtain ⟨⟨hub, _⟩, ⟨hlb, hstar_iff⟩⟩ := prop_3_1 hconn hm
  have hΔ_pos : 1 ≤ G.maxDegree := maxDegree_pos_of_one_le_card hm
  have hΔ_le : G.maxDegree ≤ Fintype.card V - 1 :=
    G.maxDegree_le_of_forall_degree_le _ fun v ↦ Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  have hcast_n1 : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast (by omega : 1 < Fintype.card V))
  have hm_real : (Fintype.card V : ℝ) - 1 ≤ (#G.edgeFinset : ℝ) :=
    hcast_n1 ▸ Nat.cast_le.mpr hm_ge
  have hanti := sqrt_sq_add_one_div_anti (Nat.cast_pos.mpr hΔ_pos) (by
    rw [← hcast_n1]; exact Nat.cast_le.mpr hΔ_le : (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1)
  have hstep1 : Real.sqrt (((Fintype.card V : ℝ) - 1) ^ 2 + 1) ≤
      (#G.edgeFinset : ℝ) * (Real.sqrt (((Fintype.card V : ℝ) - 1) ^ 2 + 1) /
        ((Fintype.card V : ℝ) - 1)) :=
    (mul_div_cancel₀ _ hn1_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right hm_real (div_nonneg (Real.sqrt_nonneg _) hn1_pos.le))
  have hstep2 : (#G.edgeFinset : ℝ) * (Real.sqrt (((Fintype.card V : ℝ) - 1) ^ 2 + 1) /
        ((Fintype.card V : ℝ) - 1)) ≤
      (#G.edgeFinset : ℝ) * Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / (G.maxDegree : ℝ) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hanti (Nat.cast_nonneg _)
  have hchoose_eq : ((Fintype.card V).choose 2 : ℝ) * Real.sqrt 2 =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / Real.sqrt 2 := by
    have h2r : (2 : ℝ) * ((Fintype.card V).choose 2 : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      rw [← hcast_n1]; exact_mod_cast (by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd :
        2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1))
    rw [eq_div_iff (Real.sqrt_pos.mpr (by norm_num)).ne', mul_assoc, ← sq,
      Real.sq_sqrt (by norm_num), mul_comm _ 2, h2r]
  have hright_edge : (#G.edgeFinset : ℝ) * Real.sqrt 2 ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / Real.sqrt 2 :=
    hchoose_eq ▸ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr G.card_edgeFinset_le_card_choose_two) (Real.sqrt_nonneg 2)
  refine ⟨⟨hstep1.trans (hstep2.trans hlb), hub.trans hright_edge⟩,
    ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩, ⟨fun heq ↦ ?_, fun htop ↦ ?_⟩⟩
  · have hm_eq' : (Fintype.card V : ℝ) - 1 = (#G.edgeFinset : ℝ) :=
      mul_right_cancel₀ (div_pos (Real.sqrt_pos.mpr
        (by positivity : (0 : ℝ) < ((Fintype.card V : ℝ) - 1) ^ 2 + 1)) hn1_pos).ne'
        (by rw [mul_div_cancel₀ _ hn1_pos.ne']; linarith)
    have hm_card : #G.edgeFinset = Fintype.card V - 1 := by
      rw [← hcast_n1] at hm_eq'; exact (Nat.cast_inj.mp hm_eq').symm
    obtain ⟨e⟩ := hstar_iff.mp (by linarith : G.complementaryDiminishedSomborIndex =
      (#G.edgeFinset : ℝ) * Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / (G.maxDegree : ℝ))
    exact ⟨e.trans {
      toEquiv := (Fin.castOrderIso (by omega : #G.edgeFinset + 1 = Fintype.card V)).toEquiv
      map_rel_iff' := @fun a b ↦ by
        simp only [starGraph_adj, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, ne_eq,
          Fin.ext_iff, Fin.val_cast, Fin.val_zero] }⟩
  · have : Nontrivial (Fin (Fintype.card V)) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
    rw [e.complementaryDiminishedSomborIndex_eq, complementaryDiminishedSomborIndex_starGraph,
      Fintype.card_fin, hcast_n1]
  · classical
    have hcard_eq : #G.edgeFinset = (Fintype.card V).choose 2 :=
      Nat.cast_inj.mp (mul_right_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
        (by linarith : (#G.edgeFinset : ℝ) * Real.sqrt 2 =
          ((Fintype.card V).choose 2 : ℝ) * Real.sqrt 2))
    by_contra hne
    obtain ⟨u, v, huv_top, huv_not⟩ : ∃ u v : V, (⊤ : SimpleGraph V).Adj u v ∧ ¬ G.Adj u v := by
      by_contra hnone; push Not at hnone; exact hne (le_antisymm le_top fun u v h ↦ hnone u v h)
    have hcard_lt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset
      (SimpleGraph.edgeFinset_mono le_top)).mpr ⟨s(u, v), (⊤ : SimpleGraph V).mem_edgeFinset.mpr
        huv_top, by simpa [SimpleGraph.mem_edgeFinset] using huv_not⟩)
    rw [card_edgeFinset_top_eq_card_choose_two] at hcard_lt; omega
  · classical
    let e : G ≃g (⊤ : SimpleGraph V) :=
      { toEquiv := Equiv.refl V, map_rel_iff' := @fun a b ↦ by simp [htop] }
    rw [e.complementaryDiminishedSomborIndex_eq,
      complementaryDiminishedSomborIndex_top, hchoose_eq]

/-! ### 3. Proposition 3.2 (`prop-1-CDSO`) -/

/-- **Proposition 3.2 (i)**: On a connected graph of order at least `2`,
`SO(G) / Δ ≤ CDSO(G) ≤ SO(G) / δ`, with right equality iff `G` is regular and left equality
iff every edge has an endpoint of maximum degree `Δ`. -/
theorem prop_3_2_i {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (G.somborIndex / (G.maxDegree : ℝ) ≤ G.complementaryDiminishedSomborIndex ∧
      G.complementaryDiminishedSomborIndex ≤ G.somborIndex / (G.minDegree : ℝ)) ∧
    (G.complementaryDiminishedSomborIndex = G.somborIndex / (G.minDegree : ℝ) ↔ G.IsRegular) ∧
    (G.complementaryDiminishedSomborIndex = G.somborIndex / (G.maxDegree : ℝ) ↔
      ∀ u v, G.Adj u v → G.degree u = G.maxDegree ∨ G.degree v = G.maxDegree) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
  have hδ_rpos : (0 : ℝ) < (G.minDegree : ℝ) :=
    Nat.cast_pos.mpr (hv₀ ▸ hconn.one_le_degree_of_nontrivial v₀)
  have hdiv_eq : ∀ d : ℝ, G.somborIndex / d =
      G.edgeDegreeSum (fun x y ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) / d)
        (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) := fun d ↦ by
    rw [div_eq_inv_mul, somborIndex_def, ← G.edgeDegreeSum_mul_left d⁻¹]
    exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ by rw [div_eq_inv_mul]
  have hpt_left : ∀ u v, G.Adj u v →
      Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) / (G.maxDegree : ℝ) ≤
        complementaryDiminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) := fun u v huv ↦ by
    rw [complementaryDiminishedSomborWeight_def]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (lt_max_of_lt_left
      (Nat.cast_pos.mpr (adj_degree_pos huv).1)) (max_le (Nat.cast_le.mpr
        (G.degree_le_maxDegree u)) (Nat.cast_le.mpr (G.degree_le_maxDegree v)))
  have hpt_right : ∀ u v, G.Adj u v →
      complementaryDiminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) ≤
        Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) / (G.minDegree : ℝ) := fun u v _ ↦
    (complementaryDiminishedSomborWeight_def _ _).symm ▸ div_le_div_of_nonneg_left
      (Real.sqrt_nonneg _) hδ_rpos (le_max_of_le_left (Nat.cast_le.mpr (G.minDegree_le_degree u)))
  have hmax_of : ∀ {u v} {d : ℝ}, G.Adj u v →
      complementaryDiminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) =
        Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) / d →
      max (G.degree u : ℝ) (G.degree v : ℝ) = d := fun {u v d} huv hweq ↦ by
    have hu : (1 : ℝ) ≤ G.degree u := by exact_mod_cast (adj_degree_pos huv).1
    have hsqrt : 0 < Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    rw [complementaryDiminishedSomborWeight_def, div_eq_mul_inv, div_eq_mul_inv] at hweq
    exact inv_injective (mul_left_cancel₀ hsqrt.ne' hweq)
  refine ⟨⟨(by rw [hdiv_eq _, complementaryDiminishedSomborIndex_def]
               exact G.edgeDegreeSum_le_edgeDegreeSum _ _ hpt_left),
           (by rw [complementaryDiminishedSomborIndex_def, hdiv_eq _]
               exact G.edgeDegreeSum_le_edgeDegreeSum _ _ hpt_right)⟩,
    ⟨fun heq ↦ ?_, fun hreg ↦ ?_⟩, ?_⟩
  · rw [complementaryDiminishedSomborIndex_def, hdiv_eq _,
      edgeDegreeSum_eq_iff_of_le _ _ hpt_right] at heq
    rw [← connected_adj_degree_eq_iff_isRegular hconn]
    intro u v huv
    have hmax := hmax_of huv (heq u v huv)
    rw [le_antisymm (Nat.cast_le.mp (hmax ▸ le_max_left _ _)) (G.minDegree_le_degree u),
      le_antisymm (Nat.cast_le.mp (hmax ▸ le_max_right _ _)) (G.minDegree_le_degree v)]
  · rw [hreg.complementaryDiminishedSomborIndex_eq, hreg.somborIndex_eq_minDegree,
      mul_div_assoc, mul_div_cancel_right₀ _ hδ_rpos.ne']
  · rw [eq_comm, hdiv_eq _, complementaryDiminishedSomborIndex_def,
      edgeDegreeSum_eq_iff_of_le _ _ hpt_left]
    refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
    · have hmax := hmax_of huv (h u v huv).symm
      rcases max_choice (G.degree u : ℝ) (G.degree v : ℝ) with h1 | h2
      · exact Or.inl (Nat.cast_inj.mp (h1.symm.trans hmax))
      · exact Or.inr (Nat.cast_inj.mp (h2.symm.trans hmax))
    · rw [complementaryDiminishedSomborWeight_def]
      rcases h u v huv with hu | hv
      · rw [max_eq_left (hu ▸ Nat.cast_le.mpr (G.degree_le_maxDegree v)), hu]
      · rw [max_eq_right (hv ▸ Nat.cast_le.mpr (G.degree_le_maxDegree u)), hv]

/-- **Proposition 3.2 (ii)**: On a connected graph of order at least `2`,
`M_1(G) / (√2 * Δ) ≤ CDSO(G)`, with equality iff `G` is regular. -/
theorem prop_3_2_ii {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    G.firstZagrebIndex / (Real.sqrt 2 * (G.maxDegree : ℝ)) ≤
        G.complementaryDiminishedSomborIndex ∧
      (G.complementaryDiminishedSomborIndex =
        G.firstZagrebIndex / (Real.sqrt 2 * (G.maxDegree : ℝ)) ↔ G.IsRegular) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
  have hΔ_rpos : (0 : ℝ) < (G.maxDegree : ℝ) :=
    Nat.cast_pos.mpr ((hv₀ ▸ hconn.one_le_degree_of_nontrivial v₀).trans G.minDegree_le_maxDegree)
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hden_ne : (Real.sqrt 2 * (G.maxDegree : ℝ)) ≠ 0 := (mul_pos hsq2_pos hΔ_rpos).ne'
  obtain ⟨⟨hSO_le, _⟩, _, _⟩ := prop_3_2_i hconn hn
  have hM1_le : G.firstZagrebIndex / (Real.sqrt 2 * (G.maxDegree : ℝ)) ≤
      G.somborIndex / (G.maxDegree : ℝ) :=
    (div_le_div_of_nonneg_right G.firstZagrebIndex_le_sqrt_two_mul_somborIndex
      (mul_pos hsq2_pos hΔ_rpos).le).trans_eq (mul_div_mul_left _ _ hsq2_pos.ne')
  refine ⟨hM1_le.trans hSO_le, ⟨fun heq ↦ ?_, fun hreg ↦ ?_⟩⟩
  · have hM1_eq : G.firstZagrebIndex = Real.sqrt 2 * G.somborIndex := by
      have h := congrArg (· * (Real.sqrt 2 * (G.maxDegree : ℝ)))
        ((le_antisymm hM1_le (heq ▸ hSO_le)).trans (mul_div_mul_left _ _ hsq2_pos.ne').symm)
      rwa [div_mul_cancel₀ _ hden_ne, div_mul_cancel₀ _ hden_ne] at h
    have hpt : ∀ u v, G.Adj u v → (G.degree u : ℝ) + (G.degree v : ℝ) ≤
        Real.sqrt 2 * Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) := fun u v _ ↦ by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ((G.degree u : ℝ) - (G.degree v : ℝ))])
    have hsum_eq : G.edgeDegreeSum (fun x y ↦ (x : ℝ) + (y : ℝ)) (fun _ _ ↦ add_comm _ _) =
        G.edgeDegreeSum (fun x y ↦ Real.sqrt 2 * Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
          (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) := by
      rw [← firstZagrebIndex_def, hM1_eq, somborIndex_def,
        ← G.edgeDegreeSum_mul_left (Real.sqrt 2)]
    rw [edgeDegreeSum_eq_iff_of_le _ _ hpt] at hsum_eq
    rw [← connected_adj_degree_eq_iff_isRegular hconn]
    intro u v huv
    have hsq := congrArg (· ^ 2) (hsum_eq u v huv)
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)] at hsq
    exact Nat.cast_inj.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith : ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 = 0)))
  · rw [hreg.complementaryDiminishedSomborIndex_eq, hreg.firstZagrebIndex_eq_minDegree,
      (isRegular_iff_minDegree_eq_maxDegree G).mp hreg]
    field_simp [hsq2_pos.ne', hΔ_rpos.ne']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Proposition 3.2**: Combined bounds and equality characterizations relating $CDSO(G)$ to
$SO(G)$ and $M_1(G)$. -/
theorem prop_3_2 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.somborIndex / (G.maxDegree : ℝ) ≤ G.complementaryDiminishedSomborIndex ∧
        G.complementaryDiminishedSomborIndex ≤ G.somborIndex / (G.minDegree : ℝ)) ∧
      (G.complementaryDiminishedSomborIndex = G.somborIndex / (G.minDegree : ℝ) ↔ G.IsRegular) ∧
      (G.complementaryDiminishedSomborIndex = G.somborIndex / (G.maxDegree : ℝ) ↔
        ∀ u v, G.Adj u v → G.degree u = G.maxDegree ∨ G.degree v = G.maxDegree)) ∧
    (G.firstZagrebIndex / (Real.sqrt 2 * (G.maxDegree : ℝ)) ≤
        G.complementaryDiminishedSomborIndex ∧
      (G.complementaryDiminishedSomborIndex =
        G.firstZagrebIndex / (Real.sqrt 2 * (G.maxDegree : ℝ)) ↔ G.IsRegular)) :=
  ⟨prop_3_2_i hconn hn, prop_3_2_ii hconn hn⟩

/-! ### 4. Proposition 3.3 (`prop-G+uv<G-CDSO`) -/

private lemma cdso_self_sub_succ_gt {k : ℝ} (hk : 1 ≤ k) :
    k * (Real.sqrt 2 - complementaryDiminishedSomborWeight (k + 1) k) >
      k * (2 * k + 1) / (2 * Real.sqrt 2 * (k + 1) ^ 2) := by
  have hk1 : 0 < k + 1 := by linarith
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr_lt : Real.sqrt ((k + 1) ^ 2 + k ^ 2) < Real.sqrt 2 * (k + 1) :=
    (Real.sqrt_lt' (by positivity)).mpr (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith)
  have hdiff_eq : Real.sqrt 2 - complementaryDiminishedSomborWeight (k + 1) k =
      (2 * k + 1) /
        ((k + 1) * (Real.sqrt 2 * (k + 1) + Real.sqrt ((k + 1) ^ 2 + k ^ 2))) := by
    rw [complementaryDiminishedSomborWeight_def, max_eq_left (by linarith),
      eq_div_iff (by positivity)]
    calc (Real.sqrt 2 - Real.sqrt ((k + 1) ^ 2 + k ^ 2) / (k + 1)) *
          ((k + 1) * (Real.sqrt 2 * (k + 1) + Real.sqrt ((k + 1) ^ 2 + k ^ 2)))
        = (Real.sqrt 2 * (k + 1)) ^ 2 - (Real.sqrt ((k + 1) ^ 2 + k ^ 2)) ^ 2 := by
          field_simp [hk1.ne']; ring
      _ = 2 * k + 1 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]; ring
  rw [hdiff_eq, mul_div_assoc']
  refine div_lt_div_of_pos_left (by positivity) (by positivity) ?_
  calc (k + 1) * (Real.sqrt 2 * (k + 1) + Real.sqrt ((k + 1) ^ 2 + k ^ 2))
      < (k + 1) * (2 * Real.sqrt 2 * (k + 1)) := mul_lt_mul_of_pos_left (by linarith) hk1
    _ = 2 * Real.sqrt 2 * (k + 1) ^ 2 := by ring

private lemma sum_cdso_sub_succ_eq {V : Type*} (s : Finset V) (deg : V → ℕ) {k : ℕ}
    (hk : 1 ≤ k) (hs : #s = k) (hdeg : ∀ w ∈ s, deg w = k) :
    (∑ w ∈ s, (complementaryDiminishedSomborWeight (k : ℝ) (deg w : ℝ) -
      complementaryDiminishedSomborWeight ((k + 1 : ℕ) : ℝ) (deg w : ℝ))) =
      (k : ℝ) * (Real.sqrt 2 - complementaryDiminishedSomborWeight ((k : ℝ) + 1) (k : ℝ)) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hc : ∀ w ∈ s, complementaryDiminishedSomborWeight (k : ℝ) (deg w : ℝ) -
      complementaryDiminishedSomborWeight ((k + 1 : ℕ) : ℝ) (deg w : ℝ) =
      Real.sqrt 2 - complementaryDiminishedSomborWeight ((k : ℝ) + 1) (k : ℝ) := fun w hw ↦ by
    rw [hdeg w hw]; push_cast; rw [complementaryDiminishedSomborWeight_self hk0]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, hs, nsmul_eq_mul]

/-- **Proposition 3.3**: If `u ≠ v` are non-adjacent with `12 ≤ d_u = 4 d_v` and all neighbors
of `u` (resp. `v`) have degree `d_u` (resp. `d_v`), then `CDSO(G + uv) < CDSO(G)`. -/
theorem prop_3_3 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (h12 : 12 ≤ G.degree u)
    (hduv : G.degree u = 4 * G.degree v)
    (hNu : ∀ u' ∈ G.neighborFinset u, G.degree u' = G.degree u)
    (hNv : ∀ v' ∈ G.neighborFinset v, G.degree v' = G.degree v) :
    (G ⊔ SimpleGraph.edge u v).complementaryDiminishedSomborIndex <
      G.complementaryDiminishedSomborIndex := by
  have hd3 : 3 ≤ G.degree v := by omega
  have hsub := G.edgeDegreeSum_sup_edge_sub hne hnadj
    (fun x y ↦ complementaryDiminishedSomborWeight (x : ℝ) (y : ℝ))
    (fun _ _ ↦ complementaryDiminishedSomborWeight_comm _ _)
  rw [← complementaryDiminishedSomborIndex_def, ← complementaryDiminishedSomborIndex_def] at hsub
  have hsum_u : (∑ u' ∈ G.neighborFinset u,
      (complementaryDiminishedSomborWeight (G.degree u : ℝ) (G.degree u' : ℝ) -
        complementaryDiminishedSomborWeight ((G.degree u + 1 : ℕ) : ℝ) (G.degree u' : ℝ))) =
      4 * (G.degree v : ℝ) * (Real.sqrt 2 - complementaryDiminishedSomborWeight
        (4 * (G.degree v : ℝ) + 1) (4 * (G.degree v : ℝ))) := by
    rw [hduv, sum_cdso_sub_succ_eq (G.neighborFinset u) (fun w ↦ G.degree w) (by omega)
      (by rw [G.card_neighborFinset_eq_degree, hduv]) fun u' hu' ↦ (hNu u' hu').trans hduv]
    push_cast; ring
  have hsum_v : (∑ v' ∈ G.neighborFinset v,
      (complementaryDiminishedSomborWeight (G.degree v : ℝ) (G.degree v' : ℝ) -
        complementaryDiminishedSomborWeight ((G.degree v + 1 : ℕ) : ℝ) (G.degree v' : ℝ))) =
      (G.degree v : ℝ) * (Real.sqrt 2 -
        complementaryDiminishedSomborWeight ((G.degree v : ℝ) + 1) (G.degree v : ℝ)) :=
    sum_cdso_sub_succ_eq (G.neighborFinset v) (fun w ↦ G.degree w) (by omega)
      (G.card_neighborFinset_eq_degree v) hNv
  let d : ℝ := (G.degree v : ℝ)
  have hd_ge : 3 ≤ d := by dsimp [d]; exact_mod_cast hd3
  have h1 := cdso_self_sub_succ_gt (k := 4 * d) (by linarith)
  have h2 := cdso_self_sub_succ_gt (k := d) (by linarith)
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hmono1 : 150 / (169 * Real.sqrt 2) ≤
      4 * d * (2 * (4 * d) + 1) / (2 * Real.sqrt 2 * (4 * d + 1) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hsq2.le (sub_nonneg.mpr (by
      nlinarith [show 0 ≤ (4 * d - 12) * (38 * (4 * d) + 25) by nlinarith] :
      (300 : ℝ) * (4 * d + 1) ^ 2 ≤ 169 * (4 * d * (2 * (4 * d) + 1))))]
  have hmono2 : 21 / (32 * Real.sqrt 2) ≤ d * (2 * d + 1) / (2 * Real.sqrt 2 * (d + 1) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hsq2.le (sub_nonneg.mpr (by
      nlinarith [show 0 ≤ (d - 3) * (11 * d + 7) by nlinarith] :
      (42 : ℝ) * (d + 1) ^ 2 ≤ 32 * (d * (2 * d + 1))))]
  have hlast : complementaryDiminishedSomborWeight (4 * d + 1) (d + 1) ≤ Real.sqrt 185 / 13 := by
    rw [complementaryDiminishedSomborWeight_def, max_eq_left (by linarith),
      div_le_div_iff₀ (by linarith) (by norm_num)]
    refine le_of_sq_le_sq_nonneg (by positivity) (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg (4 * (4 * d + 1) - 13 * (d + 1))]
  have hnum_gap : Real.sqrt 185 / 13 < 150 / (169 * Real.sqrt 2) + 21 / (32 * Real.sqrt 2) := by
    rw [show 150 / (169 * Real.sqrt 2) + 21 / (32 * Real.sqrt 2) =
      8349 / (5408 * Real.sqrt 2) by ring, div_lt_div_iff₀ (by norm_num) (by positivity)]
    refine lt_of_sq_lt_sq_nonneg (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  rw [hsum_u, hsum_v, show ((G.degree u + 1 : ℕ) : ℝ) = 4 * d + 1 by
    rw [Nat.cast_add, Nat.cast_one, hduv]; push_cast; rfl, Nat.cast_add, Nat.cast_one] at hsub
  linarith

/-- Non-vacuity witness for `prop_3_3`: `K₁₃ ⊔ K₄` with `u = .inl 0`, `v = .inr 0`. -/
theorem prop_3_3_nonvacuity :
    let G : SimpleGraph (Fin 13 ⊕ Fin 4) :=
      (⊤ : SimpleGraph (Fin 13)) ⊕g (⊤ : SimpleGraph (Fin 4))
    let u : Fin 13 ⊕ Fin 4 := .inl 0
    let v : Fin 13 ⊕ Fin 4 := .inr 0
    u ≠ v ∧ ¬ G.Adj u v ∧ 12 ≤ G.degree u ∧ G.degree u = 4 * G.degree v ∧
      (∀ u' ∈ G.neighborFinset u, G.degree u' = G.degree u) ∧
      (∀ v' ∈ G.neighborFinset v, G.degree v' = G.degree v) ∧
      (G ⊔ SimpleGraph.edge u v).complementaryDiminishedSomborIndex <
        G.complementaryDiminishedSomborIndex := by
  dsimp only
  let G : SimpleGraph (Fin 13 ⊕ Fin 4) := (⊤ : SimpleGraph (Fin 13)) ⊕g (⊤ : SimpleGraph (Fin 4))
  have hdeg_inl : ∀ (x : Fin 13) [Fintype ↑(G.neighborSet (.inl x))], G.degree (.inl x) = 12 :=
    fun x _ ↦ by
      have hnb : G.neighborFinset (.inl x) =
          (Finset.univ.erase x).map Function.Embedding.inl := by
        ext z; rcases z with y | y <;> simp [G, SimpleGraph.mem_neighborFinset, ne_comm]
      rw [← G.card_neighborFinset_eq_degree, hnb, Finset.card_map,
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin]
  have hdeg_inr : ∀ (y : Fin 4) [Fintype ↑(G.neighborSet (.inr y))], G.degree (.inr y) = 3 :=
    fun y _ ↦ by
      have hnb : G.neighborFinset (.inr y) =
          (Finset.univ.erase y).map Function.Embedding.inr := by
        ext z; rcases z with x | x <;> simp [G, SimpleGraph.mem_neighborFinset, ne_comm]
      rw [← G.card_neighborFinset_eq_degree, hnb, Finset.card_map,
        Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_fin]
  have hNu : ∀ (u' : Fin 13 ⊕ Fin 4) {inst1 : Fintype ↑(G.neighborSet (.inl 0))}
      {inst2 : Fintype ↑(G.neighborSet u')},
      u' ∈ G.neighborFinset (.inl 0) → G.degree u' = G.degree (.inl 0) := fun u' _ _ hu' ↦ by
    rcases u' with x | y
    · rw [hdeg_inl, hdeg_inl]
    · simp [G, SimpleGraph.mem_neighborFinset] at hu'
  have hNv : ∀ (v' : Fin 13 ⊕ Fin 4) {inst1 : Fintype ↑(G.neighborSet (.inr 0))}
      {inst2 : Fintype ↑(G.neighborSet v')},
      v' ∈ G.neighborFinset (.inr 0) → G.degree v' = G.degree (.inr 0) := fun v' _ _ hv' ↦ by
    rcases v' with x | y
    · simp [G, SimpleGraph.mem_neighborFinset] at hv'
    · rw [hdeg_inr, hdeg_inr]
  exact ⟨by decide, by decide, by rw [hdeg_inl], by rw [hdeg_inl, hdeg_inr],
    fun u' hu' ↦ hNu u' hu', fun v' hv' ↦ hNv v' hv',
    prop_3_3 (V := Fin 13 ⊕ Fin 4) (G := G) (by decide) (by decide)
      (by rw [hdeg_inl]) (by rw [hdeg_inl, hdeg_inr])
      (fun u' hu' ↦ hNu u' hu') (fun v' hv' ↦ hNv v' hv')⟩

/-! ### 5. Proposition 3.4: Counterexample to Printed HSO Statement & Sharp CDSO Repair -/

/-- Counterexample on `pathGraph 5` (`u = 0`, `v = 4`) refuting the printed `HSO` conclusion of
Proposition 3.4 in `arXiv:2510.24809v1`: adding `{0, 4}` turns `P₅` into `C₅`, decreasing
`HSO` from `2√5 + 2√2` to `5√2`. -/
theorem prop_3_4_printed_counterexample :
    1 ≤ (pathGraph 5).minDegree ∧ (0 : Fin 5) ≠ 4 ∧ ¬ (pathGraph 5).Adj 0 4 ∧
      (∀ u' ∈ (pathGraph 5).neighborFinset 0,
        (pathGraph 5).degree 0 + 1 ≤ (pathGraph 5).degree u') ∧
      (∀ v' ∈ (pathGraph 5).neighborFinset 4,
        (pathGraph 5).degree 4 + 1 ≤ (pathGraph 5).degree v') ∧
      ¬ ((pathGraph 5).hyperbolicSomborIndex <
        (pathGraph 5 ⊔ SimpleGraph.edge (0 : Fin 5) 4).hyperbolicSomborIndex) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  let e : (pathGraph 5 ⊔ SimpleGraph.edge (0 : Fin 5) 4) ≃g cycleGraph 5 :=
    { toEquiv := Equiv.refl (Fin 5)
      map_rel_iff' := @fun a b ↦ by
        fin_cases a <;> fin_cases b <;>
          simp only [Equiv.refl_apply, sup_adj, pathGraph_adj, cycleGraph_adj, edge_adj] <;>
          decide }
  rw [e.hyperbolicSomborIndex_eq, hyperbolicSomborIndex_cycleGraph (by decide),
    hyperbolicSomborIndex_pathGraph (by decide)]
  norm_num
  linarith [show 3 * Real.sqrt 2 < 2 * Real.sqrt 5 from lt_of_sq_lt_sq_nonneg (by positivity) (by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)]

/-- **Proposition 3.4 (sharp CDSO repair)**: If `u ≠ v` are non-adjacent and every neighbor of
`u` (resp. `v`) has degree at least `d_u + 1` (resp. `d_v + 1`), then `CDSO(G) < CDSO(G + uv)`. -/
theorem prop_3_4_repaired {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hNu : ∀ u' ∈ G.neighborFinset u, G.degree u + 1 ≤ G.degree u')
    (hNv : ∀ v' ∈ G.neighborFinset v, G.degree v + 1 ≤ G.degree v') :
    G.complementaryDiminishedSomborIndex <
      (G ⊔ SimpleGraph.edge u v).complementaryDiminishedSomborIndex := by
  have hsub := G.edgeDegreeSum_sup_edge_sub hne hnadj
    (fun x y ↦ complementaryDiminishedSomborWeight (x : ℝ) (y : ℝ))
    (fun _ _ ↦ complementaryDiminishedSomborWeight_comm _ _)
  rw [← complementaryDiminishedSomborIndex_def, ← complementaryDiminishedSomborIndex_def] at hsub
  have hterm : ∀ x y : ℕ, x + 1 ≤ y →
      complementaryDiminishedSomborWeight (x : ℝ) (y : ℝ) -
        complementaryDiminishedSomborWeight ((x + 1 : ℕ) : ℝ) (y : ℝ) ≤ 0 := fun x y hxy ↦ by
    have hxy_r : (x : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast hxy
    rw [complementaryDiminishedSomborWeight_def, complementaryDiminishedSomborWeight_def,
      Nat.cast_add, Nat.cast_one, max_eq_right (by linarith : (x : ℝ) ≤ (y : ℝ)),
      max_eq_right hxy_r]
    exact sub_nonpos.mpr
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith))
        (by positivity : (0 : ℝ) ≤ (y : ℝ)))
  linarith [Finset.sum_nonpos fun u' hu' ↦ hterm (G.degree u) (G.degree u') (hNu u' hu'),
    Finset.sum_nonpos fun v' hv' ↦ hterm (G.degree v) (G.degree v') (hNv v' hv'),
    complementaryDiminishedSomborWeight_pos (by positivity : 0 < ((G.degree u + 1 : ℕ) : ℝ))
      (by positivity : 0 < ((G.degree v + 1 : ℕ) : ℝ))]

/-- Non-vacuity witness for `prop_3_4_repaired` on `pathGraph 5` with `u = 0`, `v = 4`
(including `1 ≤ (pathGraph 5).minDegree`). -/
theorem prop_3_4_nonvacuity :
    1 ≤ (pathGraph 5).minDegree ∧ (0 : Fin 5) ≠ 4 ∧ ¬ (pathGraph 5).Adj 0 4 ∧
      (∀ u' ∈ (pathGraph 5).neighborFinset 0,
        (pathGraph 5).degree 0 + 1 ≤ (pathGraph 5).degree u') ∧
      (∀ v' ∈ (pathGraph 5).neighborFinset 4,
        (pathGraph 5).degree 4 + 1 ≤ (pathGraph 5).degree v') ∧
      (pathGraph 5).complementaryDiminishedSomborIndex <
        (pathGraph 5 ⊔ SimpleGraph.edge (0 : Fin 5) 4).complementaryDiminishedSomborIndex :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    prop_3_4_repaired (by decide) (by decide) (by decide) (by decide)⟩

/-! ### 6. Proposition 3.5 and Proposition 3.6 (`prop-path-cycle-maximal`, `prop:trees-CDSO`) -/

private lemma bidLinearPhi_cdso_neg {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (h11 : (i, j) ≠ (1, 1)) (h12 : (i, j) ≠ (1, 2)) (h22 : (i, j) ≠ (2, 2)) :
    bidLinearPhi (fun x y ↦ complementaryDiminishedSomborWeight (x : ℝ) (y : ℝ)) i j < 0 := by
  have hj3 : 3 ≤ j := by simp only [ne_eq, Prod.mk.injEq, not_and] at h11 h12 h22; omega
  rw [bidLinearPhi_def]
  have hw12 : complementaryDiminishedSomborWeight (1 : ℝ) (2 : ℝ) = Real.sqrt 5 / 2 := by
    rw [complementaryDiminishedSomborWeight_def, max_eq_right (by norm_num)]; norm_num
  have hw22 : complementaryDiminishedSomborWeight (2 : ℝ) (2 : ℝ) = Real.sqrt 2 :=
    complementaryDiminishedSomborWeight_self (by norm_num)
  push_cast; rw [hw12, hw22]
  have hc_pos : 0 < 2 * Real.sqrt 2 - Real.sqrt 5 := sub_pos.mpr
    (lt_of_sq_lt_sq_nonneg (by positivity) (by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num))
  have hdecomp :
      complementaryDiminishedSomborWeight (i : ℝ) (j : ℝ) +
          2 * (Real.sqrt 5 / 2) * ((i : ℝ) * (j : ℝ) - (i : ℝ) - (j : ℝ)) / ((i : ℝ) * (j : ℝ)) +
          Real.sqrt 2 * (2 * (i : ℝ) + 2 * (j : ℝ) - 3 * ((i : ℝ) * (j : ℝ))) /
            ((i : ℝ) * (j : ℝ)) =
        (complementaryDiminishedSomborWeight (i : ℝ) (j : ℝ) - Real.sqrt 2) -
          (2 * Real.sqrt 2 - Real.sqrt 5) *
            (((i : ℝ) * (j : ℝ) - (i : ℝ) - (j : ℝ)) / ((i : ℝ) * (j : ℝ))) := by
    field_simp [(by positivity : (i : ℝ) ≠ 0), (by positivity : (j : ℝ) ≠ 0)]; ring
  rw [hdecomp]
  rcases eq_or_lt_of_le hi with rfl | hi2
  · have hw1j : complementaryDiminishedSomborWeight (1 : ℝ) (j : ℝ) ≤ Real.sqrt 10 / 3 := by
      rw [complementaryDiminishedSomborWeight_def, max_eq_right (by exact_mod_cast hij),
        div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by norm_num)]
      refine le_of_sq_le_sq_nonneg (by positivity) (by positivity) ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
      nlinarith [show (9 : ℝ) ≤ (j : ℝ) ^ 2 by
        nlinarith [show (3 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj3]]
    have hlt : Real.sqrt 10 < Real.sqrt 2 + Real.sqrt 5 := lt_of_sq_lt_sq_nonneg (by positivity)
      (by
        have h10 : (3 : ℝ) < 2 * Real.sqrt 2 * Real.sqrt 5 :=
          lt_of_sq_lt_sq_nonneg (by positivity) (by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
            norm_num)
        rw [Real.sq_sqrt (by norm_num), add_sq, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (by norm_num)]; nlinarith)
    push_cast at *
    rw [show (2 * Real.sqrt 2 - Real.sqrt 5) * ((1 * (j : ℝ) - 1 - (j : ℝ)) / (1 * (j : ℝ))) =
        -((2 * Real.sqrt 2 - Real.sqrt 5) / (j : ℝ)) by
      field_simp [(Nat.cast_pos.mpr (by omega : 0 < j)).ne']; ring]
    linarith [div_le_div_of_nonneg_left hc_pos.le (by norm_num)
      (by exact_mod_cast hj3 : (3 : ℝ) ≤ j)]
  · have hw_le := complementaryDiminishedSomborWeight_le_sqrt_two
      (Nat.cast_pos.mpr (by omega : 0 < i)) (Nat.cast_pos.mpr (by omega : 0 < j))
    have hnum_pos : 0 < (i : ℝ) * (j : ℝ) - (i : ℝ) - (j : ℝ) := by
      have hi2r : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
      have hj3r : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
      nlinarith
    linarith [mul_pos hc_pos (div_pos hnum_pos (by positivity : (0 : ℝ) < (i : ℝ) * (j : ℝ)))]

/-- **Proposition 3.5**: On a connected graph of order `n ≥ 4` and size `m`,
`CDSO(G) ≤ (√5 - 2√2) n + (3√2 - √5) m`, with equality iff `G ≃g P_n` or `G ≃g C_n`. -/
theorem prop_3_5 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 4 ≤ Fintype.card V) :
    G.complementaryDiminishedSomborIndex ≤
        (Real.sqrt 5 - 2 * Real.sqrt 2) * (Fintype.card V : ℝ) +
          (3 * Real.sqrt 2 - Real.sqrt 5) * (#G.edgeFinset : ℝ) ∧
      (G.complementaryDiminishedSomborIndex =
          (Real.sqrt 5 - 2 * Real.sqrt 2) * (Fintype.card V : ℝ) +
            (3 * Real.sqrt 2 - Real.sqrt 5) * (#G.edgeFinset : ℝ) ↔
        Nonempty (G ≃g pathGraph (Fintype.card V)) ∨
          Nonempty (G ≃g cycleGraph (Fintype.card V))) := by
  let w : ℕ → ℕ → ℝ := fun x y ↦ complementaryDiminishedSomborWeight (x : ℝ) (y : ℝ)
  have hw : ∀ x y, w x y = w y x := fun _ _ ↦ complementaryDiminishedSomborWeight_comm _ _
  have hw12 : w 1 2 = Real.sqrt 5 / 2 := by
    simp only [w, complementaryDiminishedSomborWeight_def]
    rw [Nat.cast_one, Nat.cast_ofNat, max_eq_right (by norm_num)]; norm_num
  have hw22 : w 2 2 = Real.sqrt 2 := by
    simp only [w, Nat.cast_ofNat]; exact complementaryDiminishedSomborWeight_self (by norm_num)
  have hneg : ∀ i j, 1 ≤ i → i ≤ j → j ≤ Fintype.card V - 1 →
      (i, j) ≠ (1, 1) → (i, j) ≠ (1, 2) → (i, j) ≠ (2, 2) → bidLinearPhi w i j < 0 :=
    fun i j hi hij _ h11 h12 h22 ↦ bidLinearPhi_cdso_neg hi hij h11 h12 h22
  have hle := hconn.edgeDegreeSum_le_of_bidLinearPhi_neg (by omega : 3 ≤ Fintype.card V) w hw hneg
  have heq := hconn.edgeDegreeSum_eq_of_bidLinearPhi_neg_iff (by omega : 3 ≤ Fintype.card V)
    w hw hneg
  rw [← complementaryDiminishedSomborIndex_def,
    show 2 * (w 1 2 - w 2 2) = Real.sqrt 5 - 2 * Real.sqrt 2 by rw [hw12, hw22]; ring,
    show 3 * w 2 2 - 2 * w 1 2 = 3 * Real.sqrt 2 - Real.sqrt 5 by rw [hw12, hw22]; ring]
    at hle heq
  exact ⟨hle, heq⟩

/-- **Proposition 3.6**: On a tree `T` of order `n ≥ 4`,
`√((n - 1)² + 1) ≤ CDSO(T) ≤ √5 + (n - 3) √2`, with left equality iff `T ≃g S_n` and right
equality iff `T ≃g P_n`. -/
theorem prop_3_6 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 4 ≤ Fintype.card V) :
    (Real.sqrt (((Fintype.card V : ℝ) - 1) ^ 2 + 1) ≤ G.complementaryDiminishedSomborIndex ∧
      G.complementaryDiminishedSomborIndex ≤
        Real.sqrt 5 + ((Fintype.card V : ℝ) - 3) * Real.sqrt 2) ∧
    (G.complementaryDiminishedSomborIndex = Real.sqrt (((Fintype.card V : ℝ) - 1) ^ 2 + 1) ↔
      Nonempty (G ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V)))) ∧
    (G.complementaryDiminishedSomborIndex =
        Real.sqrt 5 + ((Fintype.card V : ℝ) - 3) * Real.sqrt 2 ↔
      Nonempty (G ≃g pathGraph (Fintype.card V))) := by
  obtain ⟨⟨hlb, _⟩, hstar, _⟩ := cor_3_1 hT.connected (by omega : 3 ≤ Fintype.card V)
  obtain ⟨hub, hpc⟩ := prop_3_5 hT.connected hn
  have hcastE : (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have hnc := hT.ncard_edgeSet_add_one
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hnc
    have : (#G.edgeFinset : ℝ) + 1 = (Fintype.card V : ℝ) := by exact_mod_cast hnc
    linarith
  rw [show (Real.sqrt 5 - 2 * Real.sqrt 2) * (Fintype.card V : ℝ) +
      (3 * Real.sqrt 2 - Real.sqrt 5) * (#G.edgeFinset : ℝ) =
      Real.sqrt 5 + ((Fintype.card V : ℝ) - 3) * Real.sqrt 2 by rw [hcastE]; ring] at hub hpc
  have hno_cyc : ¬ Nonempty (G ≃g cycleGraph (Fintype.card V)) := fun ⟨e⟩ ↦
    not_isAcyclic_cycleGraph (by omega : 3 ≤ Fintype.card V) (e.isAcyclic_iff.mp hT.isAcyclic)
  refine ⟨⟨hlb, hub⟩, hstar, hpc.trans ⟨fun h ↦ h.elim id (absurd · hno_cyc), Or.inl⟩⟩

/-- Non-vacuity witness for `prop_3_6`: on `Fin 4`, `starGraph 0` attains the lower bound and
`pathGraph 4` attains the upper bound. -/
theorem prop_3_6_nonvacuity :
    (starGraph (0 : Fin 4)).IsTree ∧
      (starGraph (0 : Fin 4)).complementaryDiminishedSomborIndex =
        Real.sqrt (((Fintype.card (Fin 4) : ℝ) - 1) ^ 2 + 1) ∧
    (pathGraph 4).IsTree ∧
      (pathGraph 4).complementaryDiminishedSomborIndex =
        Real.sqrt 5 + ((Fintype.card (Fin 4) : ℝ) - 3) * Real.sqrt 2 := by
  have hs := isTree_starGraph (0 : Fin 4)
  have hp := isTree_pathGraph_add_one 3
  exact ⟨hs, (prop_3_6 hs (by decide)).2.1.mpr ⟨Iso.refl⟩,
    hp, (prop_3_6 hp (by decide)).2.2.mpr ⟨Iso.refl⟩⟩

end Papers.arxiv_2510_24809
