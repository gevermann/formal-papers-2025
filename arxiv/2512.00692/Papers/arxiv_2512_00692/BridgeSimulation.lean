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
public import Papers.arxiv_2512_00692.CompleteSumOrder
import Papers.arxiv_2512_00692.CompleteBridge
import Papers.arxiv_2512_00692.Basics
import Papers.arxiv_2512_00692.CompleteSumLaps
import Papers.arxiv_2512_00692.CompleteSumReturn

/-!
# Bridge Excursion Simulation, Forced Exit, and Masked Stone-Diagram Rotation

This module develops the unified excursion-simulation infrastructure for toric promotion on bridge
sums `bridgeJoin S H s₀ h₀` (`arXiv:2512.00692`) under standard Lean axioms:
1. Common bridge-excursion return specification `HasBridgeExcursion` unifying finite trees
   (`tree_bridge_return`) and finite complete graphs (`complete_bridge_return`).
2. Forced bridge exit `bridge_forced_exit`: from any initial state with coin in a connected
   right-hand graph `H`, the coin eventually crosses `.inr h₀ → .inl s₀` (even when `S` is
   disconnected).
3. Disconnected-sum trajectory simulation `bridge_simulation` coupling `bridgeJoin S H s₀ p` with
   `S ⊕g (⊥ : SimpleGraph V_H)` via `hitCount` and `bridgeTime`, together with the right-summand
   state-matching equivalence `exists_sumCongr_mapEquiv_eq`.

## Main declarations

- `Papers.arxiv_2512_00692.toricPromotion_congr_decidable`,
  `Papers.arxiv_2512_00692.toricOrbitLength_congr_decidable`: `DecidableRel` congruence lemmas
  for `SimpleGraph.toricPromotion` and `SimpleGraph.toricOrbitLength`.
- `Papers.arxiv_2512_00692.HasBridgeExcursion`,
  `Papers.arxiv_2512_00692.hasBridgeExcursion_of_isTree`,
  `Papers.arxiv_2512_00692.hasBridgeExcursion_top`
- `Papers.arxiv_2512_00692.bridge_forced_exit`
- `Papers.arxiv_2512_00692.exists_sumCongr_mapEquiv_eq`
- `Papers.arxiv_2512_00692.hitCount`, `Papers.arxiv_2512_00692.bridgeTime`,
  `Papers.arxiv_2512_00692.bridge_simulation`

## Source correspondence

Corresponds to the stone-diagram simulation and bridge-return arguments in Sections 2.2, 2.3, and
3.1 of `OrbitsOfToricPromotionOnBridgeSums.tex` (L279-350,
L382-471, L486-520).
-/

public section

namespace Papers.arxiv_2512_00692

open SimpleGraph

/-! ### 1. Transport Helpers and Unified Excursion Interface -/

section TransportAndExcursion

/-- `SimpleGraph.toricPromotion` is independent of the `DecidableRel` instance on `G.Adj`. -/
theorem toricPromotion_congr_decidable {X : Type*} [Fintype X] (G : SimpleGraph X)
    (inst₁ inst₂ : DecidableRel G.Adj) :
    @SimpleGraph.toricPromotion X _ G inst₁ = @SimpleGraph.toricPromotion X _ G inst₂ := by
  rw [Subsingleton.elim inst₁ inst₂]

/-- `SimpleGraph.toricOrbitLength` is independent of the `DecidableRel` instance on `G.Adj`. -/
theorem toricOrbitLength_congr_decidable {X : Type*} [Fintype X] (G : SimpleGraph X)
    (inst₁ inst₂ : DecidableRel G.Adj) (s : ToricState X) :
    @SimpleGraph.toricOrbitLength X _ G inst₁ s =
      @SimpleGraph.toricOrbitLength X _ G inst₂ s := by
  rw [Subsingleton.elim inst₁ inst₂]

/-- Iterating `ToricState.cyc` preserves `coin`. -/
@[simp] theorem cyc_iterate_coin {X : Type*} [Fintype X] (s : ToricState X) (d : ℕ) :
    (ToricState.cyc^[d] s).coin = s.coin := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply, ih, ToricState.cyc_coin]

/-- Iterating `ToricState.cyc` preserves `nextCoin`. -/
@[simp] theorem cyc_iterate_nextCoin {X : Type*} [Fintype X] (s : ToricState X) (d : ℕ) :
    (ToricState.cyc^[d] s).nextCoin = s.nextCoin := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply, ih, ToricState.cyc_nextCoin]

/-- Iterating `ToricState.cyc` preserves `toricOrbitLength`. -/
@[simp] theorem toricOrbitLength_cyc_iterate {X : Type*} [Fintype X] (G : SimpleGraph X)
    [DecidableRel G.Adj] (s : ToricState X) (d : ℕ) :
    G.toricOrbitLength (ToricState.cyc^[d] s) = G.toricOrbitLength s := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply, ih, G.toricOrbitLength_cyc]

/-- Single-step `toricPromotion` commutes with `ToricState.cyc^[d]`. -/
theorem toricPromotion_comm_cyc_iterate {X : Type*} [Fintype X] (G : SimpleGraph X)
    [DecidableRel G.Adj] (s : ToricState X) (d : ℕ) :
    G.toricPromotion (ToricState.cyc^[d] s) = ToricState.cyc^[d] (G.toricPromotion s) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, toricPromotion_cyc]

private lemma swapVertices_nextLabel {X : Type*} [Fintype X] (s : ToricState X) (u v : X) :
    (s.swapVertices u v).nextLabel = s.nextLabel := by
  rw [← (s.swapVertices u v).finRotate_label, ToricState.swapVertices_label, s.finRotate_label]

/-- `ToricState.swapVertices` commutes with `ToricState.advanceLabel`. -/
theorem swapVertices_advanceLabel {X : Type*} [Fintype X] (s : ToricState X) (u v : X) :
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

/-- `ToricState.swapVertices` commutes with `ToricState.cyc^[d]`. -/
theorem swapVertices_cyc_iterate {X : Type*} [Fintype X] (d : ℕ) (s : ToricState X)
    (u v : X) :
    (ToricState.cyc^[d] s).swapVertices u v = ToricState.cyc^[d] (s.swapVertices u v) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih s.cyc, ← swapVertices_cyc]

/-- Applying `mapEquiv e` followed by `mapEquiv e.symm` is the identity. -/
@[simp] theorem mapEquiv_symm_cancel {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (s : ToricState X) :
    (s.mapEquiv e).mapEquiv e.symm = s := by
  rw [ToricState.mapEquiv_trans, Equiv.self_trans_symm, ToricState.mapEquiv_refl]

/-- `ToricState.advanceLabel` commutes with `ToricState.mapEquiv`. -/
theorem mapEquiv_advanceLabel {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (s : ToricState X) :
    s.advanceLabel.mapEquiv e = (s.mapEquiv e).advanceLabel := by
  apply ToricState.ext
  · ext y
    rw [ToricState.mapEquiv_labeling, ToricState.advanceLabel_labeling,
      ToricState.advanceLabel_labeling, ToricState.mapEquiv_labeling]
  · rw [ToricState.mapEquiv_label, ToricState.advanceLabel_label,
      ToricState.advanceLabel_label, ← s.labeling_nextCoin,
      ← (s.mapEquiv e).labeling_nextCoin, ToricState.mapEquiv_nextCoin,
      ToricState.mapEquiv_labeling, Equiv.symm_apply_apply]

/-- `ToricState.cyc^[d]` commutes with `ToricState.mapEquiv`. -/
theorem mapEquiv_cyc_iterate {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (d : ℕ)
    (s : ToricState X) :
    (ToricState.cyc^[d] s).mapEquiv e = ToricState.cyc^[d] (s.mapEquiv e) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, ToricState.mapEquiv_cyc]

/-- Graph isomorphisms intertwine `t`-fold iterates of `toricPromotion`. -/
theorem iso_toricPromotion_iterate_mapEquiv {X Y : Type*} [Fintype X] [Fintype Y]
    {G₁ : SimpleGraph X} {G₂ : SimpleGraph Y} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (s : ToricState X) (t : ℕ) :
    G₂.toricPromotion^[t] (s.mapEquiv e.toEquiv) =
      (G₁.toricPromotion^[t] s).mapEquiv e.toEquiv := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, e.toricPromotion_mapEquiv]

/-- Graph isomorphisms preserve `ToricState.MovesTo`. -/
theorem iso_movesTo_mapEquiv {X Y : Type*} [Fintype X] [Fintype Y]
    {G₁ : SimpleGraph X} {G₂ : SimpleGraph Y} (e : G₁ ≃g G₂) (s : ToricState X) (u v : X) :
    (s.mapEquiv e.toEquiv).MovesTo G₂ (e u) (e v) ↔ s.MovesTo G₁ u v := by
  rw [ToricState.movesTo_iff, ToricState.movesTo_iff, ToricState.mapEquiv_coin,
    ToricState.mapEquiv_nextCoin]
  change e s.coin = e u ∧ e s.nextCoin = e v ∧ G₂.Adj (e u) (e v) ↔ _
  rw [e.injective.eq_iff, e.injective.eq_iff, e.map_adj_iff]

/-- Common bridge-excursion return specification satisfied by both finite trees
(`tree_bridge_return`) and finite complete graphs (`complete_bridge_return`). -/
def HasBridgeExcursion {V_S V_H : Type*} [Fintype V_S] [Fintype V_H]
    (S : SimpleGraph V_S) (H : SimpleGraph V_H) (s₀ : V_S) (h₀ : V_H)
    [DecidableRel (bridgeJoin S H s₀ h₀).Adj] : Prop :=
  ∀ (x : ToricState (V_S ⊕ V_H)) (t : ℕ),
    ((bridgeJoin S H s₀ h₀).toricPromotion^[t] x).MovesTo
      (bridgeJoin S H s₀ h₀) (.inl s₀) (.inr h₀) →
    let G := bridgeJoin S H s₀ h₀
    let T := Fintype.card V_H * (Fintype.card (V_S ⊕ V_H) - 1)
    (G.toricPromotion^[t + T] x).MovesTo G (.inr h₀) (.inl s₀) ∧
    (∀ k, t < k → k < t + T → ¬ (G.toricPromotion^[k] x).MovesTo G (.inr h₀) (.inl s₀)) ∧
    (∀ k, t + 1 ≤ k → k ≤ t + T → ∃ u : V_H, (G.toricPromotion^[k] x).coin = .inr u) ∧
    G.toricPromotion^[t + T + 1] x =
      ToricState.cyc^[Fintype.card V_S]
        ((((G.toricPromotion^[t] x).swapVertices (.inl s₀) (.inr h₀)).advanceLabel))

/-- Elimination rule unpacking `HasBridgeExcursion` at a bridge crossing `(x, t)`. -/
theorem HasBridgeExcursion.apply {V_S V_H : Type*} [Fintype V_S] [Fintype V_H]
    {S : SimpleGraph V_S} {H : SimpleGraph V_H} {s₀ : V_S} {h₀ : V_H}
    [DecidableRel (bridgeJoin S H s₀ h₀).Adj]
    (hexc : HasBridgeExcursion S H s₀ h₀) (x : ToricState (V_S ⊕ V_H)) (t : ℕ)
    (hmove : ((bridgeJoin S H s₀ h₀).toricPromotion^[t] x).MovesTo
      (bridgeJoin S H s₀ h₀) (.inl s₀) (.inr h₀)) :
    let G := bridgeJoin S H s₀ h₀
    let T := Fintype.card V_H * (Fintype.card (V_S ⊕ V_H) - 1)
    (G.toricPromotion^[t + T] x).MovesTo G (.inr h₀) (.inl s₀) ∧
    (∀ k, t < k → k < t + T → ¬ (G.toricPromotion^[k] x).MovesTo G (.inr h₀) (.inl s₀)) ∧
    (∀ k, t + 1 ≤ k → k ≤ t + T → ∃ u : V_H, (G.toricPromotion^[k] x).coin = .inr u) ∧
    G.toricPromotion^[t + T + 1] x =
      ToricState.cyc^[Fintype.card V_S]
        ((((G.toricPromotion^[t] x).swapVertices (.inl s₀) (.inr h₀)).advanceLabel)) :=
  hexc x t hmove

/-- Every finite tree `T` satisfies `HasBridgeExcursion`. -/
theorem hasBridgeExcursion_of_isTree {V_S V_T : Type*} [Fintype V_S] [Fintype V_T]
    (S : SimpleGraph V_S) (T : SimpleGraph V_T) (s₀ : V_S) (p₀ : V_T)
    [DecidableRel (bridgeJoin S T s₀ p₀).Adj] (hT : T.IsTree) :
    HasBridgeExcursion S T s₀ p₀ := by
  intro x t hmove
  obtain ⟨h1, h2, h3, _, h5⟩ := tree_bridge_return S T s₀ p₀ hT x t hmove
  exact ⟨h1, h2, h3, h5⟩

/-- Every finite complete graph `⊤` satisfies `HasBridgeExcursion`. -/
theorem hasBridgeExcursion_top {V_S V_K : Type*} [Fintype V_S] [Fintype V_K]
    (S : SimpleGraph V_S) (s₀ : V_S) (k₀ : V_K)
    [DecidableRel (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).Adj] :
    HasBridgeExcursion S (⊤ : SimpleGraph V_K) s₀ k₀ :=
  fun x t hmove ↦ complete_bridge_return S s₀ k₀ x t hmove

/-- Connectedness of `(⊤ : SimpleGraph V)` given an inhabitant `v₀ : V`. -/
theorem connected_top_of_elem {V : Type*} (v₀ : V) : (⊤ : SimpleGraph V).Connected where
  preconnected u v := by
    by_cases huv : u = v
    · subst huv; exact Reachable.refl u
    · exact ((top_adj u v).mpr huv).reachable
  nonempty := ⟨v₀⟩

end TransportAndExcursion

/-! ### 2. Forced Bridge Exit from Any Connected Right-Hand Graph -/

section ForcedExit

private lemma bridge_forced_exit_aux {V_S V_H : Type*} [Fintype V_S] [Fintype V_H]
    (S : SimpleGraph V_S) (H : SimpleGraph V_H) (s₀ : V_S) (h₀ : V_H)
    (G : SimpleGraph (V_S ⊕ V_H)) [DecidableRel G.Adj] (hG : G = bridgeJoin S H s₀ h₀)
    (hH : H.Connected) (x : ToricState (V_S ⊕ V_H)) {u₀ : V_H} (hx : x.coin = .inr u₀) :
    ∃ t : ℕ, (G.toricPromotion^[t] x).MovesTo G (.inr h₀) (.inl s₀) ∧
      ∀ r ≤ t, ∃ u : V_H, (G.toricPromotion^[r] x).coin = .inr u := by
  classical
  let N := Fintype.card (V_S ⊕ V_H)
  have hS_pos : 1 ≤ Fintype.card V_S := Fintype.card_pos_iff.mpr ⟨s₀⟩
  have hH_pos : 1 ≤ Fintype.card V_H := Fintype.card_pos_iff.mpr ⟨h₀⟩
  have hN2 : 2 ≤ N := by dsimp only [N]; rw [Fintype.card_sum]; omega
  have hadj_bridge : G.Adj (.inr h₀) (.inl s₀) := by
    rw [hG, bridgeJoin_adj_inr_inl]
    exact ⟨rfl, rfl⟩
  have hex : ∃ k : ℕ, ¬ ∃ u : V_H, (G.toricPromotion^[k] x).coin = .inr u := by
    by_contra hstay_not
    push Not at hstay_not
    let L := G.toricOrbitLength x
    have hL_pos : 0 < L := G.toricOrbitLength_pos x
    have hret : G.toricPromotion^[L] x = x := G.iterate_toricOrbitLength x
    have hNL : N ≤ L := by
      have hlbl := congrArg (fun z : ToricState (V_S ⊕ V_H) ↦ z.label.1) hret
      rw [toricPromotion_iterate_label_val] at hlbl
      have hcong : x.label.1 + L ≡ x.label.1 + 0 [MOD N] := by
        rw [Nat.ModEq, add_zero, Nat.mod_eq_of_lt x.label.isLt]
        exact hlbl
      exact Nat.le_of_dvd hL_pos (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ hcong))
    have hdvd : ∀ v : V_S ⊕ V_H, (N : ℤ) ∣ (cumDisp G x L v - cumDisp G x 0 v) := fun v ↦ by
      have h1 := cumDisp_mod_card_eq_labeling G x L v
      have h0 := cumDisp_mod_card_eq_labeling G x 0 v
      rw [hret] at h1
      change cumDisp G x L v % (N : ℤ) = ((x.labeling v).1 : ℤ) at h1
      change cumDisp G x 0 v % (N : ℤ) = ((x.labeling v).1 : ℤ) at h0
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h1, h0, sub_self, Int.zero_emod])
    let q : V_S ⊕ V_H → ℤ := fun v ↦ (cumDisp G x L v - cumDisp G x 0 v) / (N : ℤ)
    have hq_eq : ∀ v : V_S ⊕ V_H, cumDisp G x L v - cumDisp G x 0 v = (N : ℤ) * q v := fun v ↦
      (Int.mul_ediv_cancel' (hdvd v)).symm
    have hq_adj : ∀ {u w : V_S ⊕ V_H}, G.Adj u w → q u = q w := by
      intro u w hadj
      have hconst := div_sub_cumDisp_const_of_adj G x L hadj
      change (cumDisp G x L u - cumDisp G x L w) / (N : ℤ) =
        (cumDisp G x 0 u - cumDisp G x 0 w) / (N : ℤ) at hconst
      have hdiff : cumDisp G x L u - cumDisp G x L w =
          (cumDisp G x 0 u - cumDisp G x 0 w) + (N : ℤ) * (q u - q w) := by
        have hu := hq_eq u
        have hw := hq_eq w
        rw [mul_sub]
        omega
      rw [hdiff, Int.add_mul_ediv_left _ _ (by omega)] at hconst
      omega
    have hq_s0_le : q (.inl s₀) ≤ 0 := by
      have hnever : ∀ k < L, (G.toricPromotion^[k] x).coin ≠ .inl s₀ := by
        intro k _ hc
        obtain ⟨u, hu⟩ := hstay_not k
        exact nomatch (hu.symm.trans hc)
      have hanti := cumDisp_anti_of_never_coin G x hnever
      have hmul := hq_eq (.inl s₀)
      have hle : (N : ℤ) * q (.inl s₀) ≤ 0 := by omega
      exact nonpos_of_mul_nonpos_right hle (by omega)
    have hq_walk : ∀ {a b : V_H}, H.Reachable a b → q (.inr a) = q (.inr b) := by
      rintro a b ⟨p⟩
      induction p with
      | nil => rfl
      | @cons v₁ v₂ v₃ hv₁₂ _ ih =>
        have hadjG : G.Adj (.inr v₁) (.inr v₂) := by
          rw [hG, bridgeJoin_adj_inr_inr]
          exact hv₁₂
        exact (hq_adj hadjG).trans ih
    have hq_inr : ∀ u : V_H, q (.inr u) = q (.inl s₀) := fun u ↦
      (hq_walk (hH u h₀)).trans (hq_adj hadj_bridge)
    have hsum_nonpos : ∑ u : V_H, (cumDisp G x L (.inr u) - cumDisp G x 0 (.inr u)) ≤ 0 := by
      refine Finset.sum_nonpos fun u _ ↦ ?_
      rw [hq_eq (.inr u), hq_inr u]
      exact mul_nonpos_of_nonneg_of_nonpos (by omega) hq_s0_le
    have hstep_sum : ∀ k : ℕ,
        ∑ u : V_H, (G.toricPromotion^[k] x).stepDelta G (.inr u) =
          if ¬ G.Adj (G.toricPromotion^[k] x).coin (G.toricPromotion^[k] x).nextCoin ∧
            ∃ s : V_S, (G.toricPromotion^[k] x).nextCoin = .inl s then 1 else 0 := by
      intro k
      obtain ⟨u_k, hu_k⟩ := hstay_not k
      set cur := G.toricPromotion^[k] x
      have hu_c : cur.coin = .inr u_k := hu_k
      have hfun : (fun u : V_H ↦ cur.stepDelta G (.inr u)) = fun u : V_H ↦
          if G.Adj cur.coin cur.nextCoin then 0
          else (if (Sum.inr u : V_S ⊕ V_H) = cur.coin then (1 : ℤ) else 0) -
            (if (Sum.inr u : V_S ⊕ V_H) = cur.nextCoin then 1 else 0) :=
        funext fun u ↦ cur.stepDelta_def G (.inr u)
      rw [hfun]
      by_cases hadj : G.Adj cur.coin cur.nextCoin
      · simp [hadj]
      · rcases hnc : cur.nextCoin with s | w_k
        · have hex_s : ∃ s' : V_S, (Sum.inl s : V_S ⊕ V_H) = .inl s' := ⟨s, rfl⟩
          simp only [↓reduceIte, hex_s, hu_c, Sum.inr.injEq, reduceCtorEq, sub_zero]
          simp
        · have hex_f : ¬ ∃ s' : V_S, (Sum.inr w_k : V_S ⊕ V_H) = .inl s' := by simp
          simp only [↓reduceIte, hex_f, and_false, hu_c, Sum.inr.injEq]
          simp
    have hcum_sum : ∀ m : ℕ,
        ∑ u : V_H, (cumDisp G x m (.inr u) - cumDisp G x 0 (.inr u)) =
          ∑ k ∈ Finset.range m, ∑ u : V_H, (G.toricPromotion^[k] x).stepDelta G (.inr u) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [cumDisp_succ]
        omega
    by_cases hex_nc : ∃ k₀ < L, (G.toricPromotion^[k₀] x).nextCoin = .inl s₀
    · obtain ⟨k₀, hk₀, hnc⟩ := hex_nc
      have hnadj : ¬ G.Adj (G.toricPromotion^[k₀] x).coin (G.toricPromotion^[k₀] x).nextCoin := by
        intro hadj
        have hc1 : (G.toricPromotion^[k₀ + 1] x).coin = .inl s₀ := by
          rw [Function.iterate_succ_apply', toricPromotion_coin_of_adj G _ hadj, hnc]
        obtain ⟨u, hu⟩ := hstay_not (k₀ + 1)
        exact nomatch (hu.symm.trans hc1)
      have hterm_pos : ∑ u : V_H, (G.toricPromotion^[k₀] x).stepDelta G (.inr u) = 1 := by
        rw [hstep_sum k₀]
        exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hnadj, s₀, hnc⟩ h
      have hterm_nonneg : ∀ k ∈ Finset.range L,
          0 ≤ ∑ u : V_H, (G.toricPromotion^[k] x).stepDelta G (.inr u) := by
        intro k _
        rw [hstep_sum k]
        split_ifs <;> omega
      have hle := Finset.single_le_sum hterm_nonneg (Finset.mem_range.mpr hk₀)
      rw [hterm_pos, ← hcum_sum L] at hle
      omega
    · push Not at hex_nc
      have hlbl_const : ∀ k ≤ L,
          (G.toricPromotion^[k] x).labeling (.inl s₀) = x.labeling (.inl s₀) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          set cur := G.toricPromotion^[k] x
          have hc_ne : cur.labeling (.inl s₀) ≠ cur.label := by
            intro h
            obtain ⟨u, hu⟩ := hstay_not k
            have heq : (Sum.inl s₀ : V_S ⊕ V_H) = cur.coin :=
              cur.labeling.injective (h.trans cur.labeling_coin.symm)
            exact nomatch (heq.trans hu)
          have hnc_ne : cur.labeling (.inl s₀) ≠ cur.nextLabel := fun h ↦
            hex_nc k (by omega)
              (cur.labeling.injective (cur.labeling_nextCoin.trans h.symm))
          by_cases hadj : G.Adj cur.coin cur.nextCoin
          · rw [toricPromotion_labeling_of_adj G cur hadj, ih (by omega)]
          · rw [toricPromotion_labeling_of_not_adj G cur hadj, Equiv.trans_apply,
              Equiv.swap_apply_of_ne_of_ne hc_ne hnc_ne, ih (by omega)]
      obtain ⟨k₀, hk₀, hmod⟩ := exists_rotAdd_eq x.label.pos (x.label.1 + 1)
        (x.labeling (.inl s₀)).1 (x.labeling (.inl s₀)).isLt
      have hk₀L : k₀ < L := lt_of_lt_of_le hk₀ hNL
      set cur := G.toricPromotion^[k₀] x
      have hnz : NeZero N := x.neZeroCard
      have hnc_eq : cur.nextCoin = .inl s₀ := by
        apply cur.labeling.injective
        rw [cur.labeling_nextCoin, hlbl_const k₀ (by omega)]
        apply Fin.ext
        rw [cur.nextLabel_eq_add_one, Fin.val_add, show ((1 : Fin N) : ℕ) = 1 from
          Nat.mod_eq_of_lt hN2, toricPromotion_iterate_label_val]
        change ((x.label.1 + k₀) % N + 1) % N = (x.labeling (.inl s₀)).1
        rw [Nat.mod_add_mod, show x.label.1 + k₀ + 1 = (x.label.1 + 1) + k₀ by omega, hmod]
      exact hex_nc k₀ hk₀L hnc_eq
  let k₁ := Nat.find hex
  have hk₁_spec : ¬ ∃ u : V_H, (G.toricPromotion^[k₁] x).coin = .inr u := Nat.find_spec hex
  have hk₁_pos : 0 < k₁ := by
    by_contra h0
    have hk0 : k₁ = 0 := by omega
    exact hk₁_spec ⟨u₀, by rw [hk0]; exact hx⟩
  let t := k₁ - 1
  have hk₁_eq : k₁ = t + 1 := by omega
  have hstay : ∀ r ≤ t, ∃ u : V_H, (G.toricPromotion^[r] x).coin = .inr u := by
    intro r hr
    by_contra hnot
    exact Nat.find_min hex (by omega : r < k₁) hnot
  obtain ⟨u_t, hu_t⟩ := hstay t le_rfl
  have hinl_next : ∃ s_t : V_S, (G.toricPromotion^[t + 1] x).coin = .inl s_t := by
    rcases hc : (G.toricPromotion^[t + 1] x).coin with s_t | u'
    · exact ⟨s_t, rfl⟩
    · exact absurd ⟨u', by rw [hk₁_eq]; exact hc⟩ hk₁_spec
  obtain ⟨s_t, hs_t⟩ := hinl_next
  have hmove_raw : (G.toricPromotion^[t] x).MovesTo G (.inr u_t) (.inl s_t) := by
    rw [movesTo_coin_iff G _ (by simp)]
    rw [← Function.iterate_succ_apply' G.toricPromotion t x]
    exact ⟨hu_t, hs_t⟩
  obtain ⟨_, _, hadj⟩ := (ToricState.movesTo_iff G _ _ _).mp hmove_raw
  rw [hG, bridgeJoin_adj_inr_inl] at hadj
  obtain ⟨rfl, rfl⟩ := hadj
  exact ⟨t, hmove_raw, hstay⟩

/-- If `H` is connected and the coin starts in `Sum.inr` on `bridgeJoin S H s₀ h₀` (for an
arbitrary finite simple graph `S`, even disconnected), the coin must eventually exit `Sum.inr` by
crossing the bridge from `.inr h₀` to `.inl s₀`. -/
theorem bridge_forced_exit {V_S V_H : Type*} [Fintype V_S] [Fintype V_H]
    (S : SimpleGraph V_S) (H : SimpleGraph V_H) (s₀ : V_S) (h₀ : V_H)
    [DecidableRel (bridgeJoin S H s₀ h₀).Adj] (hH : H.Connected)
    (x : ToricState (V_S ⊕ V_H)) {u₀ : V_H} (hx : x.coin = .inr u₀) :
    ∃ t : ℕ, ((bridgeJoin S H s₀ h₀).toricPromotion^[t] x).MovesTo
      (bridgeJoin S H s₀ h₀) (.inr h₀) (.inl s₀) ∧
      ∀ r ≤ t, ∃ u : V_H, ((bridgeJoin S H s₀ h₀).toricPromotion^[r] x).coin = .inr u :=
  bridge_forced_exit_aux S H s₀ h₀ (bridgeJoin S H s₀ h₀) rfl hH x hx

end ForcedExit

/-! ### 3. Disconnected-Sum Simulation for Left-Starting Orbits -/

section DisconnectedSimulation

/-- Number of steps `r < j` of `S ⊕g ⊥` (under `Classical.decRel`) at which `(coin, nextCoin)`
equals `(.inl s₀, .inr p)`. -/
noncomputable def hitCount {V_S V_H : Type*} [Fintype V_S] [Fintype V_H]
    (S : SimpleGraph V_S) (s₀ : V_S) (p : V_H) (y : ToricState (V_S ⊕ V_H)) (j : ℕ) : ℕ := by
  classical
  let inst := Classical.decRel (S ⊕g (⊥ : SimpleGraph V_H)).Adj
  exact ((Finset.range j).filter fun r ↦
    (((@SimpleGraph.toricPromotion _ _ (S ⊕g (⊥ : SimpleGraph V_H)) inst)^[r] y).coin = .inl s₀ ∧
      ((@SimpleGraph.toricPromotion _ _ (S ⊕g (⊥ : SimpleGraph V_H)) inst)^[r] y).nextCoin =
        .inr p)).card

/-- Explicit `Finset.card` formula for `hitCount` under any `DecidableRel` instance on `S ⊕g ⊥`. -/
theorem hitCount_eq_card_filter {V_S V_H : Type*} [Fintype V_S] [Fintype V_H]
    [DecidableEq V_S] [DecidableEq V_H]
    (S : SimpleGraph V_S) [DecidableRel (S ⊕g (⊥ : SimpleGraph V_H)).Adj]
    (s₀ : V_S) (p : V_H) (y : ToricState (V_S ⊕ V_H)) (j : ℕ) :
    hitCount S s₀ p y j =
      ((Finset.range j).filter fun r ↦
        (((S ⊕g (⊥ : SimpleGraph V_H)).toricPromotion^[r] y).coin = .inl s₀ ∧
          ((S ⊕g (⊥ : SimpleGraph V_H)).toricPromotion^[r] y).nextCoin = .inr p)).card := by
  let G₀ := S ⊕g (⊥ : SimpleGraph V_H)
  let inst₀ : DecidableRel G₀.Adj := inferInstance
  have hfn : (@SimpleGraph.toricPromotion _ _ G₀ (Classical.decRel _)) =
      @SimpleGraph.toricPromotion _ _ G₀ inst₀ :=
    toricPromotion_congr_decidable G₀ (Classical.decRel _) inst₀
  dsimp only [hitCount]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun _ ↦ ?_
  change (((@SimpleGraph.toricPromotion _ _ G₀ (Classical.decRel _))^[r] y).coin = .inl s₀ ∧
    ((@SimpleGraph.toricPromotion _ _ G₀ (Classical.decRel _))^[r] y).nextCoin = .inr p) ↔
    (((@SimpleGraph.toricPromotion _ _ G₀ inst₀)^[r] y).coin = .inl s₀ ∧
    ((@SimpleGraph.toricPromotion _ _ G₀ inst₀)^[r] y).nextCoin = .inr p)
  rw [hfn]

/-- Total elapsed steps on `bridgeJoin S H s₀ p` corresponding to `j` steps on `S ⊕g ⊥`. -/
noncomputable def bridgeTime {V_S V_H : Type*} [Fintype V_S] [Fintype V_H]
    (S : SimpleGraph V_S) (s₀ : V_S) (p : V_H) (y : ToricState (V_S ⊕ V_H)) (j : ℕ) : ℕ :=
  j + hitCount S s₀ p y j * (Fintype.card V_H * (Fintype.card (V_S ⊕ V_H) - 1))

/-- Equality of `bridgeTime` from equal `hitCount` and equal right-hand vertex cardinality. -/
theorem bridgeTime_eq_of_hitCount_eq {V_S V₁ V₂ : Type*} [Fintype V_S] [Fintype V₁] [Fintype V₂]
    (S : SimpleGraph V_S) (s₀ : V_S) (p₁ : V₁) (p₂ : V₂)
    (z₁ : ToricState (V_S ⊕ V₁)) (z₂ : ToricState (V_S ⊕ V₂)) (j : ℕ)
    (hhit : hitCount S s₀ p₁ z₁ j = hitCount S s₀ p₂ z₂ j)
    (hcard : Fintype.card V₁ = Fintype.card V₂) :
    bridgeTime S s₀ p₁ z₁ j = bridgeTime S s₀ p₂ z₂ j := by
  dsimp only [bridgeTime]
  rw [hhit, hcard, Fintype.card_sum, Fintype.card_sum, hcard]

private lemma hitCount_zero {V_S V_H : Type*} [Fintype V_S] [Fintype V_H]
    (S : SimpleGraph V_S) (s₀ : V_S) (p : V_H) (y : ToricState (V_S ⊕ V_H)) :
    hitCount S s₀ p y 0 = 0 := by
  classical
  simp [hitCount]

private lemma hitCount_succ_of_hit {V_S V_H : Type*} [Fintype V_S] [Fintype V_H]
    (S : SimpleGraph V_S) [DecidableRel (S ⊕g (⊥ : SimpleGraph V_H)).Adj]
    (s₀ : V_S) (p : V_H) (y : ToricState (V_S ⊕ V_H)) (j : ℕ)
    (hhit : (((S ⊕g (⊥ : SimpleGraph V_H)).toricPromotion^[j] y).coin = .inl s₀ ∧
      ((S ⊕g (⊥ : SimpleGraph V_H)).toricPromotion^[j] y).nextCoin = .inr p)) :
    hitCount S s₀ p y (j + 1) = hitCount S s₀ p y j + 1 := by
  let G₀ := S ⊕g (⊥ : SimpleGraph V_H)
  let inst₀ : DecidableRel G₀.Adj := inferInstance
  have hfn : (@SimpleGraph.toricPromotion _ _ G₀ (Classical.decRel _))^[j] y =
      (@SimpleGraph.toricPromotion _ _ G₀ inst₀)^[j] y := by
    rw [toricPromotion_congr_decidable G₀ (Classical.decRel _) inst₀]
  classical
  dsimp only [hitCount]
  rw [Finset.range_add_one, Finset.filter_insert]
  have hcond' : ((@SimpleGraph.toricPromotion _ _ G₀ (Classical.decRel _))^[j] y).coin = .inl s₀ ∧
      ((@SimpleGraph.toricPromotion _ _ G₀ (Classical.decRel _))^[j] y).nextCoin = .inr p := by
    rwa [hfn]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond' h, Finset.card_insert_of_notMem (by simp)]

private lemma hitCount_succ_of_not_hit {V_S V_H : Type*} [Fintype V_S] [Fintype V_H]
    (S : SimpleGraph V_S) [DecidableRel (S ⊕g (⊥ : SimpleGraph V_H)).Adj]
    (s₀ : V_S) (p : V_H) (y : ToricState (V_S ⊕ V_H)) (j : ℕ)
    (hhit : ¬ (((S ⊕g (⊥ : SimpleGraph V_H)).toricPromotion^[j] y).coin = .inl s₀ ∧
      ((S ⊕g (⊥ : SimpleGraph V_H)).toricPromotion^[j] y).nextCoin = .inr p)) :
    hitCount S s₀ p y (j + 1) = hitCount S s₀ p y j := by
  let G₀ := S ⊕g (⊥ : SimpleGraph V_H)
  let inst₀ : DecidableRel G₀.Adj := inferInstance
  have hfn : (@SimpleGraph.toricPromotion _ _ G₀ (Classical.decRel _))^[j] y =
      (@SimpleGraph.toricPromotion _ _ G₀ inst₀)^[j] y := by
    rw [toricPromotion_congr_decidable G₀ (Classical.decRel _) inst₀]
  classical
  dsimp only [hitCount]
  rw [Finset.range_add_one, Finset.filter_insert]
  have hcond' : ¬ (((@SimpleGraph.toricPromotion _ _ G₀ (Classical.decRel _))^[j] y).coin =
      .inl s₀ ∧
      ((@SimpleGraph.toricPromotion _ _ G₀ (Classical.decRel _))^[j] y).nextCoin = .inr p) := by
    rwa [hfn]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond']

/-- Exact trajectory simulation between `bridgeJoin S H s₀ p` and `S ⊕g ⊥` when the coin starts
in `Sum.inl`. -/
theorem bridge_simulation {V_S V_H : Type*} [Fintype V_S] [Fintype V_H]
    (S : SimpleGraph V_S) (H : SimpleGraph V_H) (s₀ : V_S) (p : V_H)
    (G : SimpleGraph (V_S ⊕ V_H)) [DecidableRel G.Adj] (hG : G = bridgeJoin S H s₀ p)
    [DecidableRel (S ⊕g (⊥ : SimpleGraph V_H)).Adj]
    (hexc : ∀ [DecidableRel (bridgeJoin S H s₀ p).Adj], HasBridgeExcursion S H s₀ p)
    (y : ToricState (V_S ⊕ V_H)) {u₀ : V_S} (hy : y.coin = .inl u₀) (j : ℕ) :
    let G₀ := S ⊕g (⊥ : SimpleGraph V_H)
    G.toricPromotion^[bridgeTime S s₀ p y j] y =
      ToricState.cyc^[hitCount S s₀ p y j * Fintype.card V_S] (G₀.toricPromotion^[j] y) ∧
    ∀ j' < j, ∀ k, bridgeTime S s₀ p y j' < k → k < bridgeTime S s₀ p y (j' + 1) →
      ∃ w : V_H, (G.toricPromotion^[k] y).coin = .inr w := by
  subst hG
  let instG : DecidableRel (bridgeJoin S H s₀ p).Adj := inferInstance
  let G₀ := S ⊕g (⊥ : SimpleGraph V_H)
  let inst₀ : DecidableRel G₀.Adj := inferInstance
  let T := Fintype.card V_H * (Fintype.card (V_S ⊕ V_H) - 1)
  classical
  induction j with
  | zero =>
    refine ⟨?_, fun _ hj' ↦ absurd hj' (Nat.not_lt_zero _)⟩
    simp [bridgeTime, hitCount_zero]
  | succ j ih =>
    obtain ⟨ih_eq, ih_mid⟩ := ih
    set z₀ := (@SimpleGraph.toricPromotion _ _ G₀ inst₀)^[j] y
    obtain ⟨u, hu⟩ := @toricPromotion_sum_coin_inl _ _ _ _ S (⊥ : SimpleGraph V_H) inst₀ y u₀ hy j
    by_cases hhit : z₀.coin = .inl s₀ ∧ z₀.nextCoin = .inr p
    · have hc_succ : hitCount S s₀ p y (j + 1) = hitCount S s₀ p y j + 1 :=
        @hitCount_succ_of_hit _ _ _ _ S inst₀ s₀ p y j hhit
      have ht_succ : bridgeTime S s₀ p y (j + 1) = bridgeTime S s₀ p y j + T + 1 := by
        dsimp only [bridgeTime, T]
        rw [hc_succ, Nat.succ_mul]
        omega
      have hmove : ((@SimpleGraph.toricPromotion _ _ _ instG)^[bridgeTime S s₀ p y j] y).MovesTo
          (bridgeJoin S H s₀ p) (.inl s₀) (.inr p) := by
        rw [ToricState.movesTo_iff, ih_eq, cyc_iterate_coin, cyc_iterate_nextCoin]
        exact ⟨hhit.1, hhit.2, (bridgeJoin_adj_inl_inr S H s₀ p s₀ p).mpr ⟨rfl, rfl⟩⟩
      obtain ⟨_, _, hcoin_inr, hcyc_ret⟩ := (@hexc instG).apply y (bridgeTime S s₀ p y j) hmove
      refine ⟨?_, ?_⟩
      · rw [ht_succ, hc_succ, hcyc_ret, ih_eq]
        set c := hitCount S s₀ p y j
        have hnadj₀ : ¬ G₀.Adj (ToricState.cyc^[c * Fintype.card V_S] z₀).coin
            (ToricState.cyc^[c * Fintype.card V_S] z₀).nextCoin := by
          rw [cyc_iterate_coin, cyc_iterate_nextCoin, hhit.1, hhit.2]
          simp [G₀]
        have hstep₀ : @SimpleGraph.toricPromotion _ _ G₀ inst₀
            (ToricState.cyc^[c * Fintype.card V_S] z₀) =
            ((ToricState.cyc^[c * Fintype.card V_S] z₀).swapVertices
              (.inl s₀) (.inr p)).advanceLabel := by
          have h1 := @tpro_eq_swapVertices_of_not_adj _ _ G₀ inst₀
            (ToricState.cyc^[c * Fintype.card V_S] z₀) hnadj₀
          rwa [cyc_iterate_coin, cyc_iterate_nextCoin, hhit.1, hhit.2] at h1
        rw [← hstep₀, @toricPromotion_comm_cyc_iterate _ _ G₀ inst₀, ← Function.iterate_add_apply,
          ← Function.iterate_succ_apply' (@SimpleGraph.toricPromotion _ _ G₀ inst₀) j y,
          show Fintype.card V_S + c * Fintype.card V_S = (c + 1) * Fintype.card V_S by ring]
      · intro j' hj' k hk1 hk2
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj') with rfl | hlt
        · rw [ht_succ] at hk2
          exact hcoin_inr k (by omega) (by omega)
        · exact ih_mid j' hlt k hk1 hk2
    · have hc_succ : hitCount S s₀ p y (j + 1) = hitCount S s₀ p y j :=
        @hitCount_succ_of_not_hit _ _ _ _ S inst₀ s₀ p y j hhit
      have ht_succ : bridgeTime S s₀ p y (j + 1) = bridgeTime S s₀ p y j + 1 := by
        dsimp only [bridgeTime]
        rw [hc_succ]
        omega
      have hadj_iff : (bridgeJoin S H s₀ p).Adj z₀.coin z₀.nextCoin ↔
          G₀.Adj z₀.coin z₀.nextCoin := by
        rcases hnc : z₀.nextCoin with u' | w'
        · rw [hu]
          change (bridgeJoin S H s₀ p).Adj (.inl u) (.inl u') ↔
            (S ⊕g (⊥ : SimpleGraph V_H)).Adj (.inl u) (.inl u')
          rw [bridgeJoin_adj_inl_inl]
          simp
        · rw [hu]
          change (bridgeJoin S H s₀ p).Adj (.inl u) (.inr w') ↔
            (S ⊕g (⊥ : SimpleGraph V_H)).Adj (.inl u) (.inr w')
          rw [bridgeJoin_adj_inl_inr]
          constructor
          · rintro ⟨rfl, rfl⟩
            exact absurd ⟨hu, hnc⟩ hhit
          · intro h; simp at h
      have hstep_eq : @SimpleGraph.toricPromotion _ _ _ instG z₀ =
          @SimpleGraph.toricPromotion _ _ G₀ inst₀ z₀ := by
        rw [@SimpleGraph.toricPromotion_def _ _ _ instG,
          @SimpleGraph.toricPromotion_def _ _ G₀ inst₀]
        by_cases hadj : G₀.Adj z₀.coin z₀.nextCoin
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hadj_iff.mpr hadj) h,
            ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hadj_iff.mp h) hadj,
            ite_eq_right_iff.mpr fun h ↦ absurd h hadj]
      refine ⟨?_, ?_⟩
      · rw [ht_succ, hc_succ,
          Function.iterate_succ_apply' (@SimpleGraph.toricPromotion _ _ _ instG) _ y, ih_eq,
          @toricPromotion_comm_cyc_iterate _ _ _ instG, hstep_eq,
          ← Function.iterate_succ_apply' (@SimpleGraph.toricPromotion _ _ G₀ inst₀) j y]
      · intro j' hj' k hk1 hk2
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj') with rfl | hlt
        · rw [ht_succ] at hk2; omega
        · exact ih_mid j' hlt k hk1 hk2

private lemma bridgeTime_strictMono {V_S V_H : Type*} [Fintype V_S] [Fintype V_H]
    (S : SimpleGraph V_S) (s₀ : V_S) (p : V_H) (y : ToricState (V_S ⊕ V_H)) {j : ℕ} :
    bridgeTime S s₀ p y j < bridgeTime S s₀ p y (j + 1) := by
  classical
  dsimp only [bridgeTime]
  by_cases hhit : (((S ⊕g (⊥ : SimpleGraph V_H)).toricPromotion^[j] y).coin = .inl s₀ ∧
      ((S ⊕g (⊥ : SimpleGraph V_H)).toricPromotion^[j] y).nextCoin = .inr p)
  · rw [hitCount_succ_of_hit S s₀ p y j hhit, Nat.succ_mul]; omega
  · rw [hitCount_succ_of_not_hit S s₀ p y j hhit]; omega

/-- Every elapsed step `k : ℕ` falls into a half-open interval
`[bridgeTime S s₀ p y j, bridgeTime S s₀ p y (j + 1))`. -/
theorem exists_bridgeTime_interval {V_S V_H : Type*} [Fintype V_S] [Fintype V_H]
    (S : SimpleGraph V_S) (s₀ : V_S) (p : V_H) (y : ToricState (V_S ⊕ V_H)) (k : ℕ) :
    ∃ j : ℕ, bridgeTime S s₀ p y j ≤ k ∧ k < bridgeTime S s₀ p y (j + 1) := by
  induction k with
  | zero =>
    refine ⟨0, by simp [bridgeTime, hitCount_zero], ?_⟩
    have hlt := bridgeTime_strictMono S s₀ p y (j := 0)
    simp [bridgeTime, hitCount_zero] at hlt ⊢
  | succ k ih =>
    obtain ⟨j, hle, _⟩ := ih
    by_cases hk : k + 1 < bridgeTime S s₀ p y (j + 1)
    · exact ⟨j, by omega, hk⟩
    · exact ⟨j + 1, by omega, lt_of_le_of_lt (by omega) (bridgeTime_strictMono S s₀ p y)⟩

end DisconnectedSimulation

/-! ### 4. Right-Summand State-Matching Equivalence -/

section StateMatching

/-- Two states `y₁ : ToricState (V_S ⊕ V₁)` and `y₂ : ToricState (V_S ⊕ V₂)` with equal right-hand
cardinality, equal `S`-restricted labelings, and equal active labels are related by
`Equiv.sumCongr (Equiv.refl V_S) e_R` for a bijection `e_R : V₁ ≃ V₂`. -/
theorem exists_sumCongr_mapEquiv_eq {V_S V₁ V₂ : Type*}
    [Fintype V_S] [Fintype V₁] [Fintype V₂]
    (y₁ : ToricState (V_S ⊕ V₁)) (y₂ : ToricState (V_S ⊕ V₂))
    (hcard : Fintype.card V₁ = Fintype.card V₂)
    (hphi : ∀ s : V_S, (y₁.labeling (.inl s)).val = (y₂.labeling (.inl s)).val)
    (hlbl : y₁.label.val = y₂.label.val) :
    ∃ e_R : V₁ ≃ V₂, y₁.mapEquiv (Equiv.sumCongr (Equiv.refl V_S) e_R) = y₂ := by
  have hN : Fintype.card (V_S ⊕ V₁) = Fintype.card (V_S ⊕ V₂) := by
    rw [Fintype.card_sum, Fintype.card_sum, hcard]
  let fc : Fin (Fintype.card (V_S ⊕ V₁)) ≃ Fin (Fintype.card (V_S ⊕ V₂)) := finCongr hN
  let E : (V_S ⊕ V₁) ≃ (V_S ⊕ V₂) := (y₁.labeling.trans fc).trans y₂.labeling.symm
  have hE_inl : ∀ s : V_S, E (.inl s) = .inl s := by
    intro s
    apply y₂.labeling.injective
    dsimp only [E]
    rw [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact Fin.ext (hphi s)
  have hEsymm_inl : ∀ s : V_S, E.symm (.inl s) = .inl s := fun s ↦
    E.injective (by rw [E.apply_symm_apply, hE_inl])
  have hE_inr : ∀ w₁ : V₁, ∃ w₂ : V₂, E (.inr w₁) = .inr w₂ := by
    intro w₁
    rcases hw : E (.inr w₁) with s | w₂
    · exact nomatch (E.injective (hw.trans (hE_inl s).symm))
    · exact ⟨w₂, rfl⟩
  have hEsymm_inr : ∀ w₂ : V₂, ∃ w₁ : V₁, E.symm (.inr w₂) = .inr w₁ := by
    intro w₂
    rcases hw : E.symm (.inr w₂) with s | w₁
    · exact nomatch (E.symm.injective (hw.trans (hEsymm_inl s).symm))
    · exact ⟨w₁, rfl⟩
  let toR : V₁ → V₂ := fun w₁ ↦ (hE_inr w₁).choose
  let invR : V₂ → V₁ := fun w₂ ↦ (hEsymm_inr w₂).choose
  let e_R : V₁ ≃ V₂ :=
    { toFun := toR
      invFun := invR
      left_inv := fun w₁ ↦ Sum.inr.inj <| by
        rw [← (hEsymm_inr (toR w₁)).choose_spec, ← (hE_inr w₁).choose_spec, E.symm_apply_apply]
      right_inv := fun w₂ ↦ Sum.inr.inj <| by
        rw [← (hE_inr (invR w₂)).choose_spec, ← (hEsymm_inr w₂).choose_spec, E.apply_symm_apply] }
  refine ⟨e_R, ?_⟩
  have he_eq : Equiv.sumCongr (Equiv.refl V_S) e_R = E := by
    ext z
    rcases z with s | w₁
    · exact (hE_inl s).symm
    · exact (hE_inr w₁).choose_spec.symm
  rw [he_eq]
  apply ToricState.ext
  · ext z
    rw [ToricState.mapEquiv_labeling]
    change (y₁.labeling (E.symm z)).val = (y₂.labeling z).val
    dsimp only [E]
    simp [fc]
  · apply Fin.ext
    rw [ToricState.mapEquiv_label]
    exact hlbl

/-- Entrywise equivariance of `orderList` under `ToricState.mapEquiv`. -/
theorem orderList_mapEquiv_getElem {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (s : ToricState X) (i : ℕ) (hi : i < Fintype.card X) :
    (orderList (s.mapEquiv e))[i]'(by rw [length_orderList, ← Fintype.card_congr e]; exact hi) =
      e ((orderList s)[i]'(by rw [length_orderList]; exact hi)) := by
  rw [getElem_orderList, getElem_orderList]
  apply (s.mapEquiv e).labeling.injective
  rw [Equiv.apply_symm_apply, ToricState.mapEquiv_labeling, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]
  apply Fin.ext
  rw [ToricState.mapEquiv_label]
  simp [Fintype.card_congr e]

end StateMatching

end Papers.arxiv_2512_00692
