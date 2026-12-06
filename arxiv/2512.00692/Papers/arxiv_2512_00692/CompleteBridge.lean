module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerry Seekamp, "Orbits of toric promotion
   on bridge sums", arXiv:2512.00692, https://arxiv.org/abs/2512.00692v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ToricPromotion.Basic
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
import Papers.arxiv_2512_00692.Basics
import Papers.arxiv_2512_00692.CompleteSumReturn
import Papers.arxiv_2512_00692.CompleteSumLaps
import Papers.arxiv_2512_00692.CompleteSumOrder

/-!
# Complete Graphs Bridged with Simple Graphs

This module formalizes the stone-diagram monotonicity, bridge-excursion return time, cyclic
rotation formula, cross-pair uniqueness, cumulative replica displacements, and concrete five-lap
example for toric promotion on a bridge sum `bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀` of a finite
simple graph `S` and a complete graph `⊤` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_00692.complete_bridge_cw_ccw_step`,
  `Papers.arxiv_2512_00692.complete_bridge_cw_ccw_interval`: clockwise / stationary movement of
  `V_K`-replicas and counterclockwise / stationary movement of `V_S`-replicas while the coin stays
  on the complete-graph side.
- `Papers.arxiv_2512_00692.complete_bridge_return`,
  `Papers.arxiv_2512_00692.complete_bridge_return_cyc_card`: first return across the bridge at
  time `t + n * (N - 1)` and exact `ToricState.cyc^[ν]` state formula at `t + n * (N - 1) + 1`.
- `Papers.arxiv_2512_00692.complete_bridge_cross_pair_unique`,
  `Papers.arxiv_2512_00692.complete_bridge_cumDisp_excursion`: unique encounter of every pair
  `(.inr u, .inl s)` and exact replica displacements during `[t, t + n * (N - 1) + 1]`.
- `Papers.arxiv_2512_00692.exLapsState`,
  `Papers.arxiv_2512_00692.ex_laps_complete_bridge_witness`: concrete 11-vertex (`ν = 6`,
  `n = 5`, `50`-step) verification of the five-lap excursion.

## Source correspondence

Corresponds to Section 2.3 of `OrbitsOfToricPromotionOnBridgeSums.tex`:
- Lemma 13 (`OrbitsOfToricPromotionOnBridgeSums.tex:363-378`): `complete_bridge_cw_ccw_step`,
  `complete_bridge_cw_ccw_interval`.
- Lemma 14 (`OrbitsOfToricPromotionOnBridgeSums.tex:382-450`): `complete_bridge_return`,
  `complete_bridge_return_cyc_card`, `complete_bridge_cross_pair_unique`,
  `complete_bridge_cumDisp_excursion`.
- Example 15 (`OrbitsOfToricPromotionOnBridgeSums.tex:452-463`): `exLapsState`,
  `ex_laps_complete_bridge_witness`.

## Formalization Notes

- In Lemma 13 (`OrbitsOfToricPromotionOnBridgeSums.tex:365,371,373,375`), the source writes `V_T`
  where the simple-graph vertex set `V_S` is intended (and cited as `V_S` at
  `OrbitsOfToricPromotionOnBridgeSums.tex:400`).
-/

public section

namespace Papers.arxiv_2512_00692

open SimpleGraph

/-! ### 1. Clockwise vs. Counterclockwise Replica Movement -/

section CWvsCCW

/-- Single-step replica displacement formula on `bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀`
whenever the coin lies at `.inr u` on the complete-graph side. -/
private lemma complete_bridge_stepDelta_of_coin_inr {V_S V_K : Type*}
    [Fintype V_S] [DecidableEq V_S] [Fintype V_K] [DecidableEq V_K]
    (S : SimpleGraph V_S) (s₀ : V_S) (k₀ : V_K)
    [DecidableRel (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).Adj]
    (cur : ToricState (V_S ⊕ V_K)) {u : V_K} (hu : cur.coin = .inr u) :
    let G := bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀
    (∀ k : V_K, cur.stepDelta G (.inr k) =
      if ¬ G.Adj cur.coin cur.nextCoin ∧ k = u then 1 else 0) ∧
    (∀ s : V_S, cur.stepDelta G (.inl s) =
      if ¬ G.Adj cur.coin cur.nextCoin ∧ cur.nextCoin = .inl s then -1 else 0) := by
  let G := bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀
  have hS : 1 ≤ Fintype.card V_S := Fintype.card_pos_iff.mpr ⟨s₀⟩
  have hK : 1 ≤ Fintype.card V_K := Fintype.card_pos_iff.mpr ⟨k₀⟩
  have hN2 : 2 ≤ Fintype.card (V_S ⊕ V_K) := by rw [Fintype.card_sum]; omega
  have hnc_inl : ¬ G.Adj cur.coin cur.nextCoin → ∃ s' : V_S, cur.nextCoin = .inl s' := by
    intro hnadj
    rcases hnc : cur.nextCoin with s' | u'
    · exact ⟨s', rfl⟩
    · have hne : u ≠ u' := by
        intro heq
        subst heq
        exact cur.coin_ne_nextCoin hN2 (hu.trans hnc.symm)
      have hadjK : (⊤ : SimpleGraph V_K).Adj u u' := (top_adj u u').mpr hne
      have hadjG : G.Adj cur.coin cur.nextCoin := by
        rw [hu, hnc]
        exact (bridgeJoin_adj_inr_inr S (⊤ : SimpleGraph V_K) s₀ k₀ u u').mpr hadjK
      exact absurd hadjG hnadj
  refine ⟨fun k ↦ ?_, fun s ↦ ?_⟩
  · rw [ToricState.stepDelta_def]
    by_cases hadj : G.Adj cur.coin cur.nextCoin
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h,
        ite_eq_right_iff.mpr fun h ↦ absurd hadj h.1]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj]
      obtain ⟨s', hs'⟩ := hnc_inl hadj
      have hne_nc : (Sum.inr k : V_S ⊕ V_K) ≠ cur.nextCoin := by rw [hs']; simp
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_nc, sub_zero]
      by_cases hk : k = u
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hu ▸ congrArg Sum.inr hk) h,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hadj, hk⟩ h]
      · have hne_c : (Sum.inr k : V_S ⊕ V_K) ≠ cur.coin := by rw [hu]; simp [hk]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_c,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 hk]
  · rw [ToricState.stepDelta_def]
    by_cases hadj : G.Adj cur.coin cur.nextCoin
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h,
        ite_eq_right_iff.mpr fun h ↦ absurd hadj h.1]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj]
      have hne_c : (Sum.inl s : V_S ⊕ V_K) ≠ cur.coin := by rw [hu]; simp
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_c, zero_sub]
      by_cases hnc : cur.nextCoin = .inl s
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnc.symm h,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hadj, hnc⟩ h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hnc,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 hnc, neg_zero]

/-- Single-step monotonicity on `bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀`: when the coin at step
`t` sits in `Sum.inr`, every replica in `V_K` moves clockwise or stays in place, and every replica
in `V_S` moves counterclockwise or stays in place. -/
theorem complete_bridge_cw_ccw_step {V_S V_K : Type*}
    [Fintype V_S] [DecidableEq V_S] [Fintype V_K] [DecidableEq V_K]
    (S : SimpleGraph V_S) (s₀ : V_S) (k₀ : V_K)
    [DecidableRel (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).Adj]
    (x : ToricState (V_S ⊕ V_K)) (t : ℕ)
    (hcoin : ∃ u : V_K,
      ((bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).toricPromotion^[t] x).coin = .inr u) :
    (∀ k : V_K, cumDisp (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀) x t (.inr k) ≤
      cumDisp (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀) x (t + 1) (.inr k)) ∧
    (∀ s : V_S, cumDisp (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀) x (t + 1) (.inl s) ≤
      cumDisp (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀) x t (.inl s)) := by
  rcases hcoin with ⟨u, hu⟩
  obtain ⟨hK, hS⟩ := complete_bridge_stepDelta_of_coin_inr S s₀ k₀
    ((bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).toricPromotion^[t] x) hu
  refine ⟨fun k ↦ ?_, fun s ↦ ?_⟩
  · rw [cumDisp_succ, hK k]
    split_ifs <;> omega
  · rw [cumDisp_succ, hS s]
    split_ifs <;> omega

/-- Interval monotonicity on `bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀`: over any interval
`[t, t']` (`t ≤ t'`) during which the coin remains in `Sum.inr` at every step `t ≤ r < t'`,
replicas of `V_K` move only clockwise or remain stationary, while replicas of `V_S` move only
counterclockwise or remain stationary. -/
theorem complete_bridge_cw_ccw_interval {V_S V_K : Type*}
    [Fintype V_S] [DecidableEq V_S] [Fintype V_K] [DecidableEq V_K]
    (S : SimpleGraph V_S) (s₀ : V_S) (k₀ : V_K)
    [DecidableRel (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).Adj]
    (x : ToricState (V_S ⊕ V_K)) {t t' : ℕ} (htt' : t ≤ t')
    (hcoin : ∀ r, t ≤ r → r < t' →
      ∃ u : V_K, ((bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).toricPromotion^[r] x).coin = .inr u) :
    (∀ k : V_K, cumDisp (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀) x t (.inr k) ≤
      cumDisp (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀) x t' (.inr k)) ∧
    (∀ s : V_S, cumDisp (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀) x t' (.inl s) ≤
      cumDisp (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀) x t (.inl s)) := by
  induction t' with
  | zero =>
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero htt'
    subst ht0
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  | succ m ih =>
    rcases eq_or_lt_of_le htt' with rfl | hlt
    · exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · have hle : t ≤ m := Nat.lt_succ_iff.mp hlt
      obtain ⟨ihK, ihS⟩ := ih hle (fun r htr hrm ↦ hcoin r htr (Nat.lt_succ_of_lt hrm))
      obtain ⟨stK, stS⟩ := complete_bridge_cw_ccw_step S s₀ k₀ x m
        (hcoin m hle (Nat.lt_succ_self m))
      exact ⟨fun k ↦ (ihK k).trans (stK k), fun s ↦ (stS s).trans (ihS s)⟩

end CWvsCCW

/-! ### 2. Equivariant Promotion and Commutation Helpers -/

section EquivarianceHelpers

private lemma swapVertices_nextLabel {X : Type*} [Fintype X] (s : ToricState X) (u v : X) :
    (s.swapVertices u v).nextLabel = s.nextLabel := by
  rw [← (s.swapVertices u v).finRotate_label, ToricState.swapVertices_label, s.finRotate_label]

private lemma swapVertices_advanceLabel {X : Type*} [Fintype X] (s : ToricState X) (u v : X) :
    (s.swapVertices u v).advanceLabel = s.advanceLabel.swapVertices u v := by
  apply ToricState.ext
  · rw [ToricState.advanceLabel_labeling, ToricState.swapVertices_def,
      ToricState.swapVertices_def, ToricState.advanceLabel_labeling]
  · rw [ToricState.advanceLabel_label, swapVertices_nextLabel,
      ToricState.swapVertices_label, ToricState.advanceLabel_label]

private lemma swapVertices_cyc {X : Type*} [Fintype X] (s : ToricState X) (u v : X) :
    (s.swapVertices u v).cyc = s.cyc.swapVertices u v := by
  classical
  apply ToricState.ext
  · ext w
    by_cases hwu : w = u
    · subst hwu
      rw [ToricState.cyc_labeling_apply, ToricState.swapVertices_labeling_apply_left,
        ToricState.swapVertices_labeling_apply_left, ToricState.cyc_labeling_apply]
    · by_cases hwv : w = v
      · subst hwv
        rw [ToricState.cyc_labeling_apply, ToricState.swapVertices_labeling_apply_right,
          ToricState.swapVertices_labeling_apply_right, ToricState.cyc_labeling_apply]
      · rw [ToricState.cyc_labeling_apply, ToricState.swapVertices_labeling_apply_of_ne s hwu hwv,
          ToricState.swapVertices_labeling_apply_of_ne s.cyc hwu hwv,
          ToricState.cyc_labeling_apply]
  · rw [ToricState.cyc_label, swapVertices_nextLabel,
      ToricState.swapVertices_label, ToricState.cyc_label]

private lemma swapVertices_cyc_iterate {X : Type*} [Fintype X] (d : ℕ) (s : ToricState X)
    (u v : X) :
    (ToricState.cyc^[d] s).swapVertices u v = ToricState.cyc^[d] (s.swapVertices u v) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih s.cyc, ← swapVertices_cyc]

private lemma mapEquiv_advanceLabel {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (s : ToricState X) :
    s.advanceLabel.mapEquiv e = (s.mapEquiv e).advanceLabel := by
  apply ToricState.ext
  · ext w
    rw [ToricState.mapEquiv_labeling, ToricState.advanceLabel_labeling,
      ToricState.advanceLabel_labeling, ToricState.mapEquiv_labeling]
  · rw [ToricState.mapEquiv_label, ToricState.advanceLabel_label,
      ToricState.advanceLabel_label, ← s.labeling_nextCoin,
      ← (s.mapEquiv e).labeling_nextCoin, ToricState.mapEquiv_nextCoin,
      ToricState.mapEquiv_labeling, Equiv.symm_apply_apply]

private lemma mapEquiv_cyc_iterate {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (d : ℕ) (s : ToricState X) :
    (ToricState.cyc^[d] s).mapEquiv e = ToricState.cyc^[d] (s.mapEquiv e) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, ToricState.mapEquiv_cyc]

private lemma mapEquiv_symm_mapEquiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (s : ToricState X) :
    (s.mapEquiv e).mapEquiv e.symm = s := by
  rw [ToricState.mapEquiv_trans, Equiv.self_trans_symm, ToricState.mapEquiv_refl]

/-- Whenever `G₁` and `G₂` agree on the adjacency of `(z.coin, z.nextCoin)` across `e : X ≃ Y`,
one step of `G₂.toricPromotion` on `z.mapEquiv e` equals `(G₁.toricPromotion z).mapEquiv e`. -/
private lemma toricPromotion_mapEquiv_of_adj_iff {X Y : Type*} [Fintype X] [Fintype Y]
    (G₁ : SimpleGraph X) (G₂ : SimpleGraph Y) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : X ≃ Y) (z : ToricState X)
    (hadj_iff : G₁.Adj z.coin z.nextCoin ↔ G₂.Adj (e z.coin) (e z.nextCoin)) :
    G₂.toricPromotion (z.mapEquiv e) = (G₁.toricPromotion z).mapEquiv e := by
  have hcoin : (z.mapEquiv e).coin = e z.coin := ToricState.mapEquiv_coin e z
  have hnc : (z.mapEquiv e).nextCoin = e z.nextCoin := ToricState.mapEquiv_nextCoin e z
  by_cases hadj₁ : G₁.Adj z.coin z.nextCoin
  · have hadj₂ : G₂.Adj (z.mapEquiv e).coin (z.mapEquiv e).nextCoin := by
      rw [hcoin, hnc]
      exact hadj_iff.mp hadj₁
    rw [toricPromotion_eq_of_adj G₂ (z.mapEquiv e) hadj₂,
      toricPromotion_eq_of_adj G₁ z hadj₁, mapEquiv_advanceLabel]
  · have hnadj₂ : ¬ G₂.Adj (z.mapEquiv e).coin (z.mapEquiv e).nextCoin := by
      rw [hcoin, hnc]
      exact fun h ↦ hadj₁ (hadj_iff.mpr h)
    rw [tpro_eq_swapVertices_of_not_adj G₂ (z.mapEquiv e) hnadj₂,
      tpro_eq_swapVertices_of_not_adj G₁ z hadj₁, hcoin, hnc,
      ← ToricState.mapEquiv_swapVertices, mapEquiv_advanceLabel]

end EquivarianceHelpers

/-! ### 3. Complete-Bridge First Return and Cyclic Rotation -/

section CompleteBridgeReturn

/-- Coupling of the complete-graph excursion on `bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀` with
`(⊤ : SimpleGraph V_K) ⊕g (⊥ : SimpleGraph V_S)` across `[t + 1, t + n * (N - 1)]`. -/
private lemma complete_bridge_excursion_coupling {V_S V_K : Type*} [Fintype V_S] [Fintype V_K]
    (S : SimpleGraph V_S) (s₀ : V_S) (k₀ : V_K)
    [DecidableRel (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).Adj]
    [DecidableRel ((⊤ : SimpleGraph V_K) ⊕g (⊥ : SimpleGraph V_S)).Adj]
    (x : ToricState (V_S ⊕ V_K)) (t : ℕ)
    (hmove : ((bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).toricPromotion^[t] x).MovesTo
      (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀) (.inl s₀) (.inr k₀)) :
    let G := bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀
    let G₀ := (⊤ : SimpleGraph V_K) ⊕g (⊥ : SimpleGraph V_S)
    let e := Equiv.sumComm V_S V_K
    let y := G.toricPromotion^[t + 1] x
    let y₀ := y.mapEquiv e
    let T := Fintype.card V_K * (Fintype.card (V_S ⊕ V_K) - 1)
    let T₀ := Fintype.card V_K * (Fintype.card (V_K ⊕ V_S) - 1)
    1 ≤ T ∧
    T₀ = T ∧
    y₀.coin = .inl k₀ ∧
    (G₀.toricPromotion^[T₀ - 1] y₀).coin = .inl k₀ ∧
    (G₀.toricPromotion^[T₀ - 1] y₀).nextCoin = .inr s₀ ∧
    (∀ r < T₀ - 1, ¬ ((G₀.toricPromotion^[r] y₀).coin = .inl k₀ ∧
      (G₀.toricPromotion^[r] y₀).nextCoin = .inr s₀)) ∧
    (∀ k, t + 1 ≤ k → k ≤ t + T →
      G.toricPromotion^[k] x = (G₀.toricPromotion^[k - (t + 1)] y₀).mapEquiv e.symm) := by
  let G := bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀
  let G₀ := (⊤ : SimpleGraph V_K) ⊕g (⊥ : SimpleGraph V_S)
  let e := Equiv.sumComm V_S V_K
  let x_t := G.toricPromotion^[t] x
  let y := G.toricPromotion^[t + 1] x
  let y₀ := y.mapEquiv e
  let T := Fintype.card V_K * (Fintype.card (V_S ⊕ V_K) - 1)
  let T₀ := Fintype.card V_K * (Fintype.card (V_K ⊕ V_S) - 1)
  have : Nonempty V_K := ⟨k₀⟩
  have : Nonempty V_S := ⟨s₀⟩
  have hn : 1 ≤ Fintype.card V_K := Fintype.card_pos
  have hν : 1 ≤ Fintype.card V_S := Fintype.card_pos
  have hN2 : 2 ≤ Fintype.card (V_S ⊕ V_K) := by rw [Fintype.card_sum]; omega
  have hT_pos : 1 ≤ T := Nat.mul_pos hn (by omega)
  have hT_eq : T₀ = T := by
    dsimp only [T₀, T]
    rw [Fintype.card_sum, Fintype.card_sum, add_comm]
  have hy_eq : y = x_t.advanceLabel := by
    dsimp only [y, x_t]
    rw [Function.iterate_succ_apply']
    exact hmove.toricPromotion_eq
  have hy_coin : y.coin = .inr k₀ := by
    dsimp only [y, x_t]
    rw [Function.iterate_succ_apply']
    exact hmove.toricPromotion_coin
  have hy₀_coin : y₀.coin = .inl k₀ := by
    dsimp only [y₀]
    rw [ToricState.mapEquiv_coin, hy_coin]
    rfl
  have hy₀_prev : y₀.labeling (.inr s₀) = y₀.prevLabel := by
    let x₀ := x_t.mapEquiv e
    have hy₀_adv : y₀ = x₀.advanceLabel := by
      dsimp only [y₀, x₀]
      rw [hy_eq, mapEquiv_advanceLabel]
    have hx₀_coin : x₀.coin = .inr s₀ := by
      dsimp only [x₀]
      have hx_c := ((ToricState.movesTo_iff G x_t (.inl s₀) (.inr k₀)).mp hmove).1
      rw [ToricState.mapEquiv_coin, hx_c]
      rfl
    rw [hy₀_adv, ToricState.advanceLabel_labeling, ← hx₀_coin, x₀.labeling_coin,
      ToricState.advanceLabel_def, x₀.prevLabel_nextLabel]
  have hlast : (G₀.toricPromotion^[T₀ - 1] y₀).coin = .inl k₀ ∧
      (G₀.toricPromotion^[T₀ - 1] y₀).nextCoin = .inr s₀ :=
    top_sum_bot_last_step_eq y₀ hy₀_coin hy₀_prev
  have hnot_bridge : ∀ r < T₀ - 1, ¬ ((G₀.toricPromotion^[r] y₀).coin = .inl k₀ ∧
      (G₀.toricPromotion^[r] y₀).nextCoin = .inr s₀) := by
    intro r hr hhit
    obtain ⟨r₀, _, huniq⟩ := top_sum_bot_swap_unique y₀ hy₀_coin k₀ s₀
    have heq1 : r = r₀ := huniq r ⟨by omega, hhit⟩
    have heq2 : T₀ - 1 = r₀ := huniq (T₀ - 1) ⟨by omega, hlast⟩
    omega
  have hcoup : ∀ r ≤ T₀ - 1,
      G.toricPromotion^[r] y = (G₀.toricPromotion^[r] y₀).mapEquiv e.symm := by
    intro r hr
    induction r with
    | zero =>
      dsimp only [y₀]
      exact (mapEquiv_symm_mapEquiv e y).symm
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      set z₀ := G₀.toricPromotion^[r] y₀
      obtain ⟨u, hu⟩ := top_sum_bot_coin_inl y₀ hy₀_coin r
      have hnb : ¬ (z₀.coin = .inl k₀ ∧ z₀.nextCoin = .inr s₀) := hnot_bridge r (by omega)
      refine toricPromotion_mapEquiv_of_adj_iff G₀ G e.symm z₀ ?_
      rcases hnc : z₀.nextCoin with u' | s'
      · rw [hu]
        change ((⊤ : SimpleGraph V_K) ⊕g (⊥ : SimpleGraph V_S)).Adj (.inl u) (.inl u') ↔
          (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).Adj (.inr u) (.inr u')
        rw [bridgeJoin_adj_inr_inr]
        simp
      · rw [hu]
        change ((⊤ : SimpleGraph V_K) ⊕g (⊥ : SimpleGraph V_S)).Adj (.inl u) (.inr s') ↔
          (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).Adj (.inr u) (.inl s')
        rw [bridgeJoin_adj_inr_inl]
        constructor
        · intro h; simp at h
        · rintro ⟨rfl, rfl⟩
          exact absurd ⟨hu, hnc⟩ hnb
  refine ⟨hT_pos, hT_eq, hy₀_coin, hlast.1, hlast.2, hnot_bridge, fun k htk hkT ↦ ?_⟩
  have hk_eq : k = k - (t + 1) + (t + 1) := by omega
  conv_lhs => rw [hk_eq, Function.iterate_add_apply]
  exact hcoup (k - (t + 1)) (by omega)

/-- **Complete-bridge return lemma**: on `bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀` with
`n = Fintype.card V_K`, `ν = Fintype.card V_S`, and `N = Fintype.card (V_S ⊕ V_K)`, if at time `t`
the coin moves across the bridge from `.inl s₀` to `.inr k₀`, then the first time after `t` at
which the coin moves back from `.inr k₀` to `.inl s₀` is `t + n * (N - 1)`, the coin remains in
`Sum.inr` throughout `[t + 1, t + n * (N - 1)]`, and the state at time `t + n * (N - 1) + 1` is
`ToricState.cyc^[ν]` applied to the swapped-and-advanced time-`t` state. -/
theorem complete_bridge_return {V_S V_K : Type*} [Fintype V_S] [Fintype V_K]
    (S : SimpleGraph V_S) (s₀ : V_S) (k₀ : V_K)
    [DecidableRel (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).Adj]
    (x : ToricState (V_S ⊕ V_K)) (t : ℕ)
    (hmove : ((bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).toricPromotion^[t] x).MovesTo
      (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀) (.inl s₀) (.inr k₀)) :
    ((bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).toricPromotion^[t + Fintype.card V_K *
        (Fintype.card (V_S ⊕ V_K) - 1)] x).MovesTo
      (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀) (.inr k₀) (.inl s₀) ∧
    (∀ k, t < k → k < t + Fintype.card V_K * (Fintype.card (V_S ⊕ V_K) - 1) →
      ¬ ((bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).toricPromotion^[k] x).MovesTo
        (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀) (.inr k₀) (.inl s₀)) ∧
    (∀ k, t + 1 ≤ k → k ≤ t + Fintype.card V_K * (Fintype.card (V_S ⊕ V_K) - 1) →
      ∃ u : V_K, ((bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).toricPromotion^[k] x).coin = .inr u) ∧
    (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).toricPromotion^[t + Fintype.card V_K *
        (Fintype.card (V_S ⊕ V_K) - 1) + 1] x =
      ToricState.cyc^[Fintype.card V_S]
        ((((bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).toricPromotion^[t] x).swapVertices
          (.inl s₀) (.inr k₀)).advanceLabel) := by
  let G := bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀
  classical
  obtain ⟨hT_pos, hT_eq, hy₀_coin, hlast_c, hlast_nc, hnot_bridge, hcoup_k⟩ :=
    complete_bridge_excursion_coupling S s₀ k₀ x t hmove
  let G₀ := (⊤ : SimpleGraph V_K) ⊕g (⊥ : SimpleGraph V_S)
  let e := Equiv.sumComm V_S V_K
  let y := G.toricPromotion^[t + 1] x
  let y₀ := y.mapEquiv e
  let T := Fintype.card V_K * (Fintype.card (V_S ⊕ V_K) - 1)
  let T₀ := Fintype.card V_K * (Fintype.card (V_K ⊕ V_S) - 1)
  have hz_eq : G.toricPromotion^[t + T] x =
      (G₀.toricPromotion^[T₀ - 1] y₀).mapEquiv e.symm := by
    rw [hcoup_k (t + T) (by omega) le_rfl, show t + T - (t + 1) = T₀ - 1 by omega]
  have hmove_ret : (G.toricPromotion^[t + T] x).MovesTo G (.inr k₀) (.inl s₀) := by
    rw [ToricState.movesTo_iff, hz_eq, ToricState.mapEquiv_coin, ToricState.mapEquiv_nextCoin,
      hlast_c, hlast_nc]
    exact ⟨rfl, rfl, (bridgeJoin_adj_inr_inl S (⊤ : SimpleGraph V_K) s₀ k₀ k₀ s₀).mpr ⟨rfl, rfl⟩⟩
  refine ⟨hmove_ret, ?_, ?_, ?_⟩
  · intro k htk hkT hmk
    rw [ToricState.movesTo_iff, hcoup_k k (by omega) (by omega), ToricState.mapEquiv_coin,
      ToricState.mapEquiv_nextCoin] at hmk
    exact hnot_bridge (k - (t + 1)) (by omega)
      ⟨by simpa [e] using congrArg e hmk.1, by simpa [e] using congrArg e hmk.2.1⟩
  · intro k htk hkT
    have : Nonempty V_K := ⟨k₀⟩
    have : Nonempty V_S := ⟨s₀⟩
    obtain ⟨u, hu⟩ := top_sum_bot_coin_inl y₀ hy₀_coin (k - (t + 1))
    refine ⟨u, ?_⟩
    rw [hcoup_k k htk hkT, ToricState.mapEquiv_coin, hu]
    rfl
  · have : Nonempty V_K := ⟨k₀⟩
    have : Nonempty V_S := ⟨s₀⟩
    set z₀ := G₀.toricPromotion^[T₀ - 1] y₀
    have hstepG : G.toricPromotion^[t + T + 1] x = z₀.advanceLabel.mapEquiv e.symm := by
      rw [Function.iterate_succ_apply', hmove_ret.toricPromotion_eq, hz_eq,
        ← mapEquiv_advanceLabel]
    have hnadj₀ : ¬ G₀.Adj z₀.coin z₀.nextCoin := by rw [hlast_c, hlast_nc]; simp [G₀]
    have hstepG₀ : z₀.advanceLabel.swapVertices (.inl k₀) (.inr s₀) =
        ToricState.cyc^[Fintype.card V_S] y₀ := by
      rw [← swapVertices_advanceLabel, ← hlast_c, ← hlast_nc,
        ← tpro_eq_swapVertices_of_not_adj G₀ z₀ hnadj₀]
      dsimp only [z₀]
      rw [← Function.iterate_succ_apply' G₀.toricPromotion (T₀ - 1) y₀,
        show (T₀ - 1).succ = T₀ by omega]
      exact top_sum_bot_return_cyc y₀ hy₀_coin
    have hz₀_adv : z₀.advanceLabel =
        ToricState.cyc^[Fintype.card V_S] (y₀.swapVertices (.inl k₀) (.inr s₀)) := by
      have hinv := congrArg (fun w ↦ w.swapVertices (.inl k₀) (.inr s₀)) hstepG₀
      rw [ToricState.swapVertices_swapVertices, swapVertices_cyc_iterate] at hinv
      exact hinv
    have hy_eq : y = (G.toricPromotion^[t] x).advanceLabel := by
      dsimp only [y]
      rw [Function.iterate_succ_apply']
      exact hmove.toricPromotion_eq
    rw [hstepG, hz₀_adv, mapEquiv_cyc_iterate, ToricState.mapEquiv_swapVertices]
    dsimp only [y₀]
    rw [mapEquiv_symm_mapEquiv]
    change ToricState.cyc^[Fintype.card V_S] (y.swapVertices (.inr k₀) (.inl s₀)) =
      ToricState.cyc^[Fintype.card V_S]
        (((G.toricPromotion^[t] x).swapVertices (.inl s₀) (.inr k₀)).advanceLabel)
    rw [ToricState.swapVertices_symm, hy_eq, swapVertices_advanceLabel]

/-- Inverse `ToricState.cyc^[Fintype.card V_K]` form of `complete_bridge_return`. -/
theorem complete_bridge_return_cyc_card {V_S V_K : Type*} [Fintype V_S] [Fintype V_K]
    (S : SimpleGraph V_S) (s₀ : V_S) (k₀ : V_K)
    [DecidableRel (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).Adj]
    (x : ToricState (V_S ⊕ V_K)) (t : ℕ)
    (hmove : ((bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).toricPromotion^[t] x).MovesTo
      (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀) (.inl s₀) (.inr k₀)) :
    ToricState.cyc^[Fintype.card V_K]
        ((bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).toricPromotion^[t + Fintype.card V_K *
          (Fintype.card (V_S ⊕ V_K) - 1) + 1] x) =
      (((bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).toricPromotion^[t] x).swapVertices
        (.inl s₀) (.inr k₀)).advanceLabel := by
  rw [(complete_bridge_return S s₀ k₀ x t hmove).2.2.2, ← Function.iterate_add_apply,
    show Fintype.card V_K + Fintype.card V_S = Fintype.card (V_S ⊕ V_K) by
      rw [Fintype.card_sum, add_comm],
    ToricState.cyc_iterate_card]

/-- During the excursion `[t + 1, t + n * (N - 1)]` on `bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀`,
every cross-bridge vertex pair `(.inr u, .inl s)` (`u : V_K`, `s : V_S`) appears as `(coin,
nextCoin)` at a unique time step `k`. -/
theorem complete_bridge_cross_pair_unique {V_S V_K : Type*} [Fintype V_S] [Fintype V_K]
    (S : SimpleGraph V_S) (s₀ : V_S) (k₀ : V_K)
    [DecidableRel (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).Adj]
    (x : ToricState (V_S ⊕ V_K)) (t : ℕ)
    (hmove : ((bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).toricPromotion^[t] x).MovesTo
      (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀) (.inl s₀) (.inr k₀))
    (u : V_K) (s : V_S) :
    ∃! k : ℕ, t + 1 ≤ k ∧
      k ≤ t + Fintype.card V_K * (Fintype.card (V_S ⊕ V_K) - 1) ∧
      ((bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).toricPromotion^[k] x).coin = .inr u ∧
      ((bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).toricPromotion^[k] x).nextCoin = .inl s := by
  classical
  have : Nonempty V_K := ⟨k₀⟩
  have : Nonempty V_S := ⟨s₀⟩
  obtain ⟨hT_pos, hT_eq, hy₀_coin, _, _, _, hcoup_k⟩ :=
    complete_bridge_excursion_coupling S s₀ k₀ x t hmove
  obtain ⟨r₀, ⟨hr₀_lt, hrc, hrnc⟩, huniq⟩ := top_sum_bot_swap_unique _ hy₀_coin u s
  refine ⟨t + 1 + r₀, ?_, ?_⟩
  · have hst := hcoup_k (t + 1 + r₀) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at hst
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [hst, ToricState.mapEquiv_coin, hrc]; rfl
    · rw [hst, ToricState.mapEquiv_nextCoin, hrnc]; rfl
  · rintro k ⟨htk, hkT, hkc, hknc⟩
    have hst := hcoup_k k htk hkT
    rw [hst, ToricState.mapEquiv_coin] at hkc
    rw [hst, ToricState.mapEquiv_nextCoin] at hknc
    have hrc' := congrArg (Equiv.sumComm V_S V_K) hkc
    have hrnc' := congrArg (Equiv.sumComm V_S V_K) hknc
    have hr_eq : k - (t + 1) = r₀ :=
      huniq (k - (t + 1)) ⟨by omega, by simpa using hrc', by simpa using hrnc'⟩
    omega

/-- Exact cumulative replica displacements across the complete-graph excursion
`[t, t + n * (N - 1) + 1]`: every `k ≠ k₀` in `V_K` moves `ν` spaces clockwise, `k₀` moves `ν - 1`
spaces clockwise, every `s ≠ s₀` in `V_S` moves `n` spaces counterclockwise, and `s₀` moves `n - 1`
spaces counterclockwise. -/
theorem complete_bridge_cumDisp_excursion {V_S V_K : Type*}
    [Fintype V_S] [DecidableEq V_S] [Fintype V_K] [DecidableEq V_K]
    (S : SimpleGraph V_S) (s₀ : V_S) (k₀ : V_K)
    [DecidableRel (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).Adj]
    (x : ToricState (V_S ⊕ V_K)) (t : ℕ)
    (hmove : ((bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).toricPromotion^[t] x).MovesTo
      (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀) (.inl s₀) (.inr k₀)) :
    let G := bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀
    let T := Fintype.card V_K * (Fintype.card (V_S ⊕ V_K) - 1)
    (∀ k : V_K, k ≠ k₀ →
      cumDisp G x (t + T + 1) (.inr k) - cumDisp G x t (.inr k) = Fintype.card V_S) ∧
    cumDisp G x (t + T + 1) (.inr k₀) - cumDisp G x t (.inr k₀) = Fintype.card V_S - 1 ∧
    (∀ s : V_S, s ≠ s₀ →
      cumDisp G x (t + T + 1) (.inl s) - cumDisp G x t (.inl s) = -(Fintype.card V_K : ℤ)) ∧
    cumDisp G x (t + T + 1) (.inl s₀) - cumDisp G x t (.inl s₀) =
      -((Fintype.card V_K : ℤ) - 1) := by
  let G := bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀
  let T := Fintype.card V_K * (Fintype.card (V_S ⊕ V_K) - 1)
  have hn : 1 ≤ Fintype.card V_K := Fintype.card_pos_iff.mpr ⟨k₀⟩
  have hν : 1 ≤ Fintype.card V_S := Fintype.card_pos_iff.mpr ⟨s₀⟩
  have hN2 : 2 ≤ Fintype.card (V_S ⊕ V_K) := by rw [Fintype.card_sum]; omega
  have hT_pos : 1 ≤ T := Nat.mul_pos hn (by omega)
  obtain ⟨hmove_ret, hno_early, hcoin_inr, _⟩ := complete_bridge_return S s₀ k₀ x t hmove
  have hstep_t : ∀ v, cumDisp G x (t + 1) v = cumDisp G x t v := by
    intro v
    rw [cumDisp_succ, ToricState.stepDelta_def]
    rcases (ToricState.movesTo_iff G (G.toricPromotion^[t] x) (.inl s₀) (.inr k₀)).mp hmove with
      ⟨hc, hnc, hadj⟩
    rw [hc, hnc, ite_eq_left_iff.mpr fun h ↦ absurd hadj h, add_zero]
  have hstep_end : ∀ v, cumDisp G x (t + T + 1) v = cumDisp G x (t + T) v := by
    intro v
    rw [cumDisp_succ, ToricState.stepDelta_def]
    rcases (ToricState.movesTo_iff G (G.toricPromotion^[t + T] x) (.inr k₀) (.inl s₀)).mp
      hmove_ret with ⟨hc, hnc, hadj⟩
    rw [hc, hnc, ite_eq_left_iff.mpr fun h ↦ absurd hadj h, add_zero]
  have hnadj_iff : ∀ m, m < T - 1 →
      (¬ G.Adj (G.toricPromotion^[t + 1 + m] x).coin
        (G.toricPromotion^[t + 1 + m] x).nextCoin ↔
        ∃ s : V_S, (G.toricPromotion^[t + 1 + m] x).nextCoin = .inl s) := by
    intro m hm
    obtain ⟨u, hu⟩ := hcoin_inr (t + 1 + m) (by omega) (by omega)
    constructor
    · intro hnadj
      rcases hnc : (G.toricPromotion^[t + 1 + m] x).nextCoin with s | u'
      · exact ⟨s, rfl⟩
      · have hne : u ≠ u' := fun heq ↦
          (G.toricPromotion^[t + 1 + m] x).coin_ne_nextCoin hN2 (hu.trans (heq ▸ hnc.symm))
        exact absurd (hu ▸ hnc ▸
          (bridgeJoin_adj_inr_inr S (⊤ : SimpleGraph V_K) s₀ k₀ u u').mpr ((top_adj u u').mpr hne))
          hnadj
    · rintro ⟨s, hs⟩ hadj
      rw [hu, hs, bridgeJoin_adj_inr_inl] at hadj
      rcases hadj with ⟨hs_eq, hu_eq⟩
      subst s u
      exact hno_early (t + 1 + m) (by omega) (by omega)
        ((ToricState.movesTo_iff G _ (.inr k₀) (.inl s₀)).mpr
          ⟨hu, hs, (bridgeJoin_adj_inr_inl S (⊤ : SimpleGraph V_K) s₀ k₀ k₀ s₀).mpr ⟨rfl, rfl⟩⟩)
  have hsum_K : ∀ (u : V_K) (m : ℕ), m ≤ T - 1 →
      cumDisp G x (t + 1 + m) (.inr u) - cumDisp G x (t + 1) (.inr u) =
        (((Finset.range m).filter fun j ↦
          (G.toricPromotion^[t + 1 + j] x).coin = .inr u ∧
            ∃ s : V_S, (G.toricPromotion^[t + 1 + j] x).nextCoin = .inl s).card : ℤ) := by
    intro u m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show t + 1 + (m + 1) = (t + 1 + m) + 1 by omega, cumDisp_succ,
        Finset.range_add_one, Finset.filter_insert]
      obtain ⟨u', hu'⟩ := hcoin_inr (t + 1 + m) (by omega) (by omega)
      have hsd := (complete_bridge_stepDelta_of_coin_inr S s₀ k₀
        (G.toricPromotion^[t + 1 + m] x) hu').1 u
      have hiff : (¬ G.Adj (G.toricPromotion^[t + 1 + m] x).coin
          (G.toricPromotion^[t + 1 + m] x).nextCoin ∧ u = u') ↔
          ((G.toricPromotion^[t + 1 + m] x).coin = .inr u ∧
            ∃ s : V_S, (G.toricPromotion^[t + 1 + m] x).nextCoin = .inl s) := by
        rw [hnadj_iff m (by omega), hu']
        simp only [Sum.inr.injEq, eq_comm]
        exact and_comm
      have hprev := ih (by omega)
      rw [hsd]
      by_cases hcond : (G.toricPromotion^[t + 1 + m] x).coin = .inr u ∧
          ∃ s : V_S, (G.toricPromotion^[t + 1 + m] x).nextCoin = .inl s
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hcond) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
          Finset.card_insert_of_notMem (by simp), Nat.cast_add, Nat.cast_one]
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hcond,
          ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
        omega
  have hsum_S : ∀ (s : V_S) (m : ℕ), m ≤ T - 1 →
      cumDisp G x (t + 1 + m) (.inl s) - cumDisp G x (t + 1) (.inl s) =
        -(((Finset.range m).filter fun j ↦
          (G.toricPromotion^[t + 1 + j] x).nextCoin = .inl s).card : ℤ) := by
    intro s m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show t + 1 + (m + 1) = (t + 1 + m) + 1 by omega, cumDisp_succ,
        Finset.range_add_one, Finset.filter_insert]
      obtain ⟨u', hu'⟩ := hcoin_inr (t + 1 + m) (by omega) (by omega)
      have hsd := (complete_bridge_stepDelta_of_coin_inr S s₀ k₀
        (G.toricPromotion^[t + 1 + m] x) hu').2 s
      have hiff : (¬ G.Adj (G.toricPromotion^[t + 1 + m] x).coin
          (G.toricPromotion^[t + 1 + m] x).nextCoin ∧
          (G.toricPromotion^[t + 1 + m] x).nextCoin = .inl s) ↔
          (G.toricPromotion^[t + 1 + m] x).nextCoin = .inl s := by
        rw [hnadj_iff m (by omega)]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨s, h⟩, h⟩⟩
      have hprev := ih (by omega)
      rw [hsd]
      by_cases hcond : (G.toricPromotion^[t + 1 + m] x).nextCoin = .inl s
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hcond) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
          Finset.card_insert_of_notMem (by simp), Nat.cast_add, Nat.cast_one]
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hcond,
          ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
        omega
  have hpair_idx : ∀ (u : V_K) (s : V_S),
      (u, s) ≠ (k₀, s₀) →
      ∃! j : ℕ, j < T - 1 ∧ (G.toricPromotion^[t + 1 + j] x).coin = .inr u ∧
        (G.toricPromotion^[t + 1 + j] x).nextCoin = .inl s := by
    intro u s hne
    obtain ⟨k, ⟨htk, hkT, hkc, hknc⟩, huniq⟩ := complete_bridge_cross_pair_unique S s₀ k₀ x t
      hmove u s
    have hk_ne : k ≠ t + T := by
      intro heq
      subst heq
      rcases (ToricState.movesTo_iff G _ (.inr k₀) (.inl s₀)).mp hmove_ret with ⟨hc₀, hnc₀, _⟩
      exact hne (Prod.ext (Sum.inr.inj (hkc.symm.trans hc₀)) (Sum.inl.inj (hknc.symm.trans hnc₀)))
    refine ⟨k - (t + 1), ⟨by omega, ?_, ?_⟩, ?_⟩
    · rw [show t + 1 + (k - (t + 1)) = k by omega]; exact hkc
    · rw [show t + 1 + (k - (t + 1)) = k by omega]; exact hknc
    · rintro j ⟨hj, hjc, hjnc⟩
      have heq := huniq (t + 1 + j) ⟨by omega, by omega, hjc, hjnc⟩
      omega
  have hpair_bridge : ∀ j < T - 1,
      ¬ ((G.toricPromotion^[t + 1 + j] x).coin = .inr k₀ ∧
        (G.toricPromotion^[t + 1 + j] x).nextCoin = .inl s₀) := by
    intro j hj ⟨hjc, hjnc⟩
    exact hno_early (t + 1 + j) (by omega) (by omega)
      ((ToricState.movesTo_iff G _ (.inr k₀) (.inl s₀)).mpr
        ⟨hjc, hjnc, (bridgeJoin_adj_inr_inl S (⊤ : SimpleGraph V_K) s₀ k₀ k₀ s₀).mpr ⟨rfl, rfl⟩⟩)
  have hcard_K : ∀ (u : V_K) (S_set : Finset V_S),
      (∀ s : V_S, s ∈ S_set ↔ (u, s) ≠ (k₀, s₀)) →
      ((Finset.range (T - 1)).filter fun j ↦
        (G.toricPromotion^[t + 1 + j] x).coin = .inr u ∧
          ∃ s : V_S, (G.toricPromotion^[t + 1 + j] x).nextCoin = .inl s).card = S_set.card := by
    intro u S_set hS_set
    let f : V_S → Finset ℕ := fun s ↦ (Finset.range (T - 1)).filter fun j ↦
      (G.toricPromotion^[t + 1 + j] x).coin = .inr u ∧
        (G.toricPromotion^[t + 1 + j] x).nextCoin = .inl s
    have hdisj : Set.PairwiseDisjoint (S_set : Set V_S) f := by
      intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [f, Finset.mem_filter] at hj1 hj2
      exact hne (Sum.inl.inj (hj1.2.2.symm.trans hj2.2.2))
    have hbij : S_set.biUnion f = (Finset.range (T - 1)).filter fun j ↦
        (G.toricPromotion^[t + 1 + j] x).coin = .inr u ∧
          ∃ s : V_S, (G.toricPromotion^[t + 1 + j] x).nextCoin = .inl s := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, f]
      constructor
      · rintro ⟨s, _, hj, hc, hnc⟩
        exact ⟨hj, hc, s, hnc⟩
      · rintro ⟨hj, hc, s, hnc⟩
        have hne : (u, s) ≠ (k₀, s₀) := by
          rintro heq
          injection heq with hu_eq hs_eq
          subst hu_eq hs_eq
          exact hpair_bridge j hj ⟨hc, hnc⟩
        exact ⟨s, (hS_set s).mpr hne, hj, hc, hnc⟩
    rw [← hbij, Finset.card_biUnion hdisj]
    have hone : ∀ s ∈ S_set, (f s).card = 1 := by
      intro s hs
      obtain ⟨j₀, ⟨hj₀, hc₀, hnc₀⟩, huniq⟩ := hpair_idx u s ((hS_set s).mp hs)
      rw [Finset.card_eq_one]
      refine ⟨j₀, ?_⟩
      ext j
      simp only [f, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun h ↦ huniq j h, fun h ↦ h ▸ ⟨hj₀, hc₀, hnc₀⟩⟩
    rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard_S : ∀ (s : V_S) (K_set : Finset V_K),
      (∀ u : V_K, u ∈ K_set ↔ (u, s) ≠ (k₀, s₀)) →
      ((Finset.range (T - 1)).filter fun j ↦
        (G.toricPromotion^[t + 1 + j] x).nextCoin = .inl s).card = K_set.card := by
    intro s K_set hK_set
    let f : V_K → Finset ℕ := fun u ↦ (Finset.range (T - 1)).filter fun j ↦
      (G.toricPromotion^[t + 1 + j] x).coin = .inr u ∧
        (G.toricPromotion^[t + 1 + j] x).nextCoin = .inl s
    have hdisj : Set.PairwiseDisjoint (K_set : Set V_K) f := by
      intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [f, Finset.mem_filter] at hj1 hj2
      exact hne (Sum.inr.inj (hj1.2.1.symm.trans hj2.2.1))
    have hbij : K_set.biUnion f = (Finset.range (T - 1)).filter fun j ↦
        (G.toricPromotion^[t + 1 + j] x).nextCoin = .inl s := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, f]
      constructor
      · rintro ⟨u, _, hj, _, hnc⟩
        exact ⟨hj, hnc⟩
      · rintro ⟨hj, hnc⟩
        obtain ⟨u, hu⟩ := hcoin_inr (t + 1 + j) (by omega) (by omega)
        have hne : (u, s) ≠ (k₀, s₀) := by
          rintro heq
          injection heq with hu_eq hs_eq
          subst hu_eq hs_eq
          exact hpair_bridge j hj ⟨hu, hnc⟩
        exact ⟨u, (hK_set u).mpr hne, hj, hu, hnc⟩
    rw [← hbij, Finset.card_biUnion hdisj]
    have hone : ∀ u ∈ K_set, (f u).card = 1 := by
      intro u hu
      obtain ⟨j₀, ⟨hj₀, hc₀, hnc₀⟩, huniq⟩ := hpair_idx u s ((hK_set u).mp hu)
      rw [Finset.card_eq_one]
      refine ⟨j₀, ?_⟩
      ext j
      simp only [f, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun h ↦ huniq j h, fun h ↦ h ▸ ⟨hj₀, hc₀, hnc₀⟩⟩
    rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]
  have htT_eq : t + T = t + 1 + (T - 1) := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [hstep_end, ← hstep_t (.inr k), htT_eq, hsum_K k (T - 1) le_rfl,
      hcard_K k Finset.univ (fun s ↦ by simp [hk]), Finset.card_univ]
  · rw [hstep_end, ← hstep_t (.inr k₀), htT_eq, hsum_K k₀ (T - 1) le_rfl,
      hcard_K k₀ (Finset.univ.erase s₀) (fun s ↦ by simp),
      Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ]
    omega
  · intro s hs
    rw [hstep_end, ← hstep_t (.inl s), htT_eq, hsum_S s (T - 1) le_rfl,
      hcard_S s Finset.univ (fun u ↦ by simp [hs]), Finset.card_univ]
  · rw [hstep_end, ← hstep_t (.inl s₀), htT_eq, hsum_S s₀ (T - 1) le_rfl,
      hcard_S s₀ (Finset.univ.erase k₀) (fun u ↦ by simp),
      Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ]
    omega

end CompleteBridgeReturn

/-! ### 4. Concrete Five-Lap Excursion Witness -/

section ExampleLaps

private def exLapsToFin : Fin 6 ⊕ Fin 5 → Fin 11
  | .inl 0 => 10
  | .inl 1 => 8
  | .inl 2 => 4
  | .inl 3 => 6
  | .inl 4 => 2
  | .inl 5 => 0
  | .inr 0 => 1
  | .inr 1 => 3
  | .inr 2 => 5
  | .inr 3 => 7
  | .inr 4 => 9

private def exLapsFromFin : Fin 11 → Fin 6 ⊕ Fin 5
  | 0 => .inl 5
  | 1 => .inr 0
  | 2 => .inl 4
  | 3 => .inr 1
  | 4 => .inl 2
  | 5 => .inr 2
  | 6 => .inl 3
  | 7 => .inr 3
  | 8 => .inl 1
  | 9 => .inr 4
  | 10 => .inl 0

private def exLapsEquiv11 : (Fin 6 ⊕ Fin 5) ≃ Fin 11 where
  toFun := exLapsToFin
  invFun := exLapsFromFin
  left_inv := by decide
  right_inv := by decide

private lemma card_fin6_sum_fin5 : 11 = Fintype.card (Fin 6 ⊕ Fin 5) := by decide

/-- Concrete initial stone-diagram state on `Fin 6 ⊕ Fin 5` realizing the five-lap excursion
example (`ν = 6`, `n = 5`, bridge between `.inl 5` and `.inr 0`, and singleton blocks `A₀ = {4}`,
`A₁ = {2}`, `A₂ = {3}`, `A₃ = {1}`, `A₄ = {0}`). -/
def exLapsState : ToricState (Fin 6 ⊕ Fin 5) where
  labeling := exLapsEquiv11.trans (finCongr card_fin6_sum_fin5)
  label := finCongr card_fin6_sum_fin5 0

/-- Active label value of `exLapsState`. -/
@[simp] theorem exLapsState_label_val : exLapsState.label.1 = 0 := by rfl

/-- Coin position of `exLapsState`. -/
@[simp] theorem exLapsState_coin : exLapsState.coin = .inl 5 := by
  apply exLapsState.labeling.injective
  rw [exLapsState.labeling_coin]
  decide

/-- Next-coin position of `exLapsState`. -/
@[simp] theorem exLapsState_nextCoin : exLapsState.nextCoin = .inr 0 := by
  apply exLapsState.labeling.injective
  rw [exLapsState.labeling_nextCoin]
  decide

/-- Concrete verification on `bridgeJoin (pathGraph 6) (⊤ : SimpleGraph (Fin 5)) 5 0` showing that
`exLapsState` crosses `.inl 5 → .inr 0` at `t = 0`, begins its excursion at `.inr 0` at `t = 1`,
stays in `Sum.inr` throughout `[1, 50]`, first returns `.inr 0 → .inl 5` after `5 * (11 - 1) = 50`
steps, reaches `ToricState.cyc^[6]` of the swapped-and-advanced initial state at step `51`, and
realizes replica displacements `+6`, `+5`, `-5`, and `-4`. -/
theorem ex_laps_complete_bridge_witness :
    let G := bridgeJoin (pathGraph 6) (⊤ : SimpleGraph (Fin 5)) 5 0
    exLapsState.MovesTo G (.inl 5) (.inr 0) ∧
    (G.toricPromotion^[1] exLapsState).coin = .inr 0 ∧
    (G.toricPromotion^[50] exLapsState).MovesTo G (.inr 0) (.inl 5) ∧
    (∀ k, 0 < k → k < 50 → ¬ (G.toricPromotion^[k] exLapsState).MovesTo G (.inr 0) (.inl 5)) ∧
    (∀ k, 1 ≤ k → k ≤ 50 → ∃ u : Fin 5, (G.toricPromotion^[k] exLapsState).coin = .inr u) ∧
    G.toricPromotion^[51] exLapsState =
      ToricState.cyc^[6] ((exLapsState.swapVertices (.inl 5) (.inr 0)).advanceLabel) ∧
    cumDisp G exLapsState 51 (.inr 1) - cumDisp G exLapsState 0 (.inr 1) = 6 ∧
    cumDisp G exLapsState 51 (.inr 0) - cumDisp G exLapsState 0 (.inr 0) = 5 ∧
    cumDisp G exLapsState 51 (.inl 4) - cumDisp G exLapsState 0 (.inl 4) = -5 ∧
    cumDisp G exLapsState 51 (.inl 5) - cumDisp G exLapsState 0 (.inl 5) = -4 := by
  let G := bridgeJoin (pathGraph 6) (⊤ : SimpleGraph (Fin 5)) 5 0
  have hmove : exLapsState.MovesTo G (.inl 5) (.inr 0) := by
    rw [ToricState.movesTo_iff]
    exact ⟨exLapsState_coin, exLapsState_nextCoin,
      (bridgeJoin_adj_inl_inr (pathGraph 6) (⊤ : SimpleGraph (Fin 5)) 5 0 5 0).mpr ⟨rfl, rfl⟩⟩
  have hcardK : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  have hcardS : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
  have hcardSum : Fintype.card (Fin 6 ⊕ Fin 5) = 11 := card_fin6_sum_fin5.symm
  have h50 : 0 + Fintype.card (Fin 5) * (Fintype.card (Fin 6 ⊕ Fin 5) - 1) = 50 := by
    rw [hcardK, hcardSum]
  have h51 : 0 + Fintype.card (Fin 5) * (Fintype.card (Fin 6 ⊕ Fin 5) - 1) + 1 = 51 := by
    rw [h50]
  have hret := complete_bridge_return (pathGraph 6) 5 0 exLapsState 0 hmove
  rw [h51, h50, zero_add, hcardS] at hret
  have hdisp := complete_bridge_cumDisp_excursion (pathGraph 6) 5 0 exLapsState 0 hmove
  dsimp only at hdisp
  rw [h51, hcardS, hcardK] at hdisp
  refine ⟨hmove, hmove.toricPromotion_coin, hret.1, hret.2.1, hret.2.2.1, hret.2.2.2,
    hdisp.1 1 (by decide), ?_, hdisp.2.2.1 4 (by decide), ?_⟩
  · simpa using hdisp.2.1
  · simpa using hdisp.2.2.2

end ExampleLaps

end Papers.arxiv_2512_00692
