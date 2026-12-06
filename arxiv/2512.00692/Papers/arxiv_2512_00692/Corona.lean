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

public import PaperLib.Combinatorics.SimpleGraph.RootedCorona
public import PaperLib.Combinatorics.SimpleGraph.ToricPromotion.Basic
import Papers.arxiv_2512_00692.Basics
import Papers.arxiv_2512_00692.CompleteSumReturn
import Papers.arxiv_2512_00692.CompleteSumLaps
import Papers.arxiv_2512_00692.CompleteSumOrder

/-!
# Orbit Lengths of Toric Promotion on Corona Products of Complete Graphs with Trees

This module proves Seekamp's corona product theorem (`arXiv:2512.00692`) under standard Lean
axioms: for every finite nonempty complete graph `(⊤ : SimpleGraph V_K)` on `n` vertices, every
finite nonempty tree `T : SimpleGraph V_T` on `m` vertices, and every root vertex `v' : V_T`,
every orbit of toric promotion on the rooted corona product
`(⊤ : SimpleGraph V_K).rootedCorona T v'` has length
`(n * m + n) * (n * m + n - 1) = N * (N - 1)`, independently of the initial labeling and active
label.

## Main declarations

- `Papers.arxiv_2512_00692.corona_complete_tree_orbitLength_card`: every toric promotion orbit
  on `(⊤ : SimpleGraph V_K).rootedCorona T v'` has length `N * (N - 1)` where
  `N = Fintype.card (V_K ⊕ (V_K × V_T))`.
- `Papers.arxiv_2512_00692.corona_complete_tree_orbitLength`: expanded `(n * m + n) *
  (n * m + n - 1)` form matching the paper statement.
- `Papers.arxiv_2512_00692.corona_k3_k1_orbitLength`: concrete computational witness on
  `K_3 ⊙ K_1` with orbit length `30`.
- `Papers.arxiv_2512_00692.corona_k1_k1_orbitLength`: concrete computational witness on
  `K_1 ⊙ K_1` with orbit length `2`.

## Source correspondence

Corresponds to `OrbitsOfToricPromotionOnBridgeSums.tex`:
- Theorem 10 (`OrbitsOfToricPromotionOnBridgeSums.tex:202-206`, proof in Section 3.2
  `OrbitsOfToricPromotionOnBridgeSums.tex:523-636`): `corona_complete_tree_orbitLength`,
  `corona_complete_tree_orbitLength_card`.
- Figure 9 (`OrbitsOfToricPromotionOnBridgeSums.tex:531-536`): `corona_k3_k1_orbitLength`.
-/

public section

namespace Papers.arxiv_2512_00692

open SimpleGraph

/-! ### 1. Isomorphism Transport and Cyclic Shift Helpers -/

section TransportHelpers

private lemma cyc_iterate_coin {X : Type*} [Fintype X] (s : ToricState X) (d : ℕ) :
    (ToricState.cyc^[d] s).coin = s.coin := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply, ih, ToricState.cyc_coin]

private lemma cyc_iterate_nextCoin {X : Type*} [Fintype X] (s : ToricState X) (d : ℕ) :
    (ToricState.cyc^[d] s).nextCoin = s.nextCoin := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply, ih, ToricState.cyc_nextCoin]

private lemma toricPromotion_comm_cyc_iterate {X : Type*} [Fintype X] (G : SimpleGraph X)
    [DecidableRel G.Adj] (s : ToricState X) (d : ℕ) :
    G.toricPromotion (ToricState.cyc^[d] s) = ToricState.cyc^[d] (G.toricPromotion s) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      toricPromotion_cyc]

private lemma toricPromotion_iterate_comm_cyc_iterate {X : Type*} [Fintype X]
    (G : SimpleGraph X) [DecidableRel G.Adj] (s : ToricState X) (t d : ℕ) :
    G.toricPromotion^[t] (ToricState.cyc^[d] s) =
      ToricState.cyc^[d] (G.toricPromotion^[t] s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      toricPromotion_comm_cyc_iterate]

private lemma mapEquiv_symm_cancel {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (s : ToricState X) :
    (s.mapEquiv e).mapEquiv e.symm = s := by
  rw [ToricState.mapEquiv_trans, Equiv.self_trans_symm, ToricState.mapEquiv_refl]

private lemma mapEquiv_advanceLabel {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (s : ToricState X) :
    s.advanceLabel.mapEquiv e = (s.mapEquiv e).advanceLabel := by
  have hnzX : NeZero (Fintype.card X) := s.neZeroCard
  have hnzY : NeZero (Fintype.card Y) := (s.mapEquiv e).neZeroCard
  apply ToricState.ext
  · ext y
    rw [ToricState.mapEquiv_labeling, ToricState.advanceLabel_labeling,
      ToricState.advanceLabel_labeling, ToricState.mapEquiv_labeling]
  · apply Fin.ext
    rw [ToricState.mapEquiv_label, ToricState.advanceLabel_label, ToricState.advanceLabel_label]
    let a : ℕ := s.label.1
    have h1 : s.nextLabel.1 = (a + 1) % Fintype.card X := by
      rw [← s.finRotate_label]
      simpa [a] using finRotate_iterate_val s.label 1
    have h2 : (s.mapEquiv e).nextLabel.1 = (a + 1) % Fintype.card Y := by
      have hlbl : (s.mapEquiv e).label.1 = a := by
        rw [ToricState.mapEquiv_label]
        rfl
      rw [← (s.mapEquiv e).finRotate_label]
      simpa [hlbl] using finRotate_iterate_val (s.mapEquiv e).label 1
    have hcard : Fintype.card X = Fintype.card Y := Fintype.card_congr e
    change s.nextLabel.1 = (s.mapEquiv e).nextLabel.1
    rw [h1, h2, hcard]

private lemma mapEquiv_cyc_iterate {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (s : ToricState X) (d : ℕ) :
    (ToricState.cyc^[d] s).mapEquiv e = ToricState.cyc^[d] (s.mapEquiv e) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, ToricState.mapEquiv_cyc]

private lemma iso_toricPromotion_iterate_mapEquiv {X Y : Type*} [Fintype X] [Fintype Y]
    {G₁ : SimpleGraph X} {G₂ : SimpleGraph Y} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (s : ToricState X) (t : ℕ) :
    G₂.toricPromotion^[t] (s.mapEquiv e.toEquiv) =
      (G₁.toricPromotion^[t] s).mapEquiv e.toEquiv := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, e.toricPromotion_mapEquiv]

private lemma iso_movesTo_mapEquiv {X Y : Type*} [Fintype X] [Fintype Y]
    {G₁ : SimpleGraph X} {G₂ : SimpleGraph Y} (e : G₁ ≃g G₂) (s : ToricState X) (u v : X) :
    (s.mapEquiv e.toEquiv).MovesTo G₂ (e u) (e v) ↔ s.MovesTo G₁ u v := by
  rw [ToricState.movesTo_iff, ToricState.movesTo_iff, ToricState.mapEquiv_coin,
    ToricState.mapEquiv_nextCoin]
  change e s.coin = e u ∧ e s.nextCoin = e v ∧ G₂.Adj (e u) (e v) ↔ _
  rw [e.injective.eq_iff, e.injective.eq_iff, e.map_adj_iff]

end TransportHelpers

/-! ### 2. Connected-Graph Coin Coverage and Bridge-Entry Reduction -/

section BridgeReduction

private lemma sum_stepDelta_eq_zero {X : Type*} [Fintype X] [DecidableEq X] (G : SimpleGraph X)
    [DecidableRel G.Adj] (s : ToricState X) :
    ∑ x : X, s.stepDelta G x = 0 := by
  have hfun : (fun x : X ↦ s.stepDelta G x) = fun x : X ↦
      if G.Adj s.coin s.nextCoin then 0
      else (if x = s.coin then (1 : ℤ) else 0) - (if x = s.nextCoin then 1 else 0) :=
    funext (s.stepDelta_def G)
  rw [hfun]
  by_cases hadj : G.Adj s.coin s.nextCoin
  · simp [hadj]
  · simp [hadj]

private lemma sum_cumDisp_eq_sum_zero {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) [DecidableRel G.Adj] (s : ToricState X) (t : ℕ) :
    ∑ x : X, cumDisp G s t x = ∑ x : X, cumDisp G s 0 x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hstep : ∑ x : X, cumDisp G s (t + 1) x =
        ∑ x : X, cumDisp G s t x + ∑ x : X, (G.toricPromotion^[t] s).stepDelta G x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ cumDisp_succ G s t x
    rw [hstep, sum_stepDelta_eq_zero G _, add_zero, ih]

private lemma cumDisp_eq_zero_of_connected_return {X : Type*} [Fintype X] [DecidableEq X]
    {G : SimpleGraph X} [DecidableRel G.Adj] (hconn : G.Connected) (s : ToricState X) {P : ℕ}
    (hret : G.toricPromotion^[P] s = s) (v : X) :
    cumDisp G s P v = cumDisp G s 0 v := by
  let N : ℤ := Fintype.card X
  have hN_pos : 0 < N := Nat.cast_pos.mpr s.label.pos
  have hdvd : ∀ x : X, N ∣ (cumDisp G s P x - cumDisp G s 0 x) := fun x ↦ by
    have h1 := cumDisp_mod_card_eq_labeling G s P x
    have h0 := cumDisp_mod_card_eq_labeling G s 0 x
    rw [hret] at h1
    change cumDisp G s P x % N = ((s.labeling x).1 : ℤ) at h1
    change cumDisp G s 0 x % N = ((s.labeling x).1 : ℤ) at h0
    exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h1, h0, sub_self, Int.zero_emod])
  let q : X → ℤ := fun x ↦ (cumDisp G s P x - cumDisp G s 0 x) / N
  have hq_eq : ∀ x : X, cumDisp G s P x - cumDisp G s 0 x = N * q x := fun x ↦
    (Int.mul_ediv_cancel' (hdvd x)).symm
  have hq_adj : ∀ {u w : X}, G.Adj u w → q u = q w := by
    intro u w hadj
    have hconst := div_sub_cumDisp_const_of_adj G s P hadj
    change (cumDisp G s P u - cumDisp G s P w) / N =
      (cumDisp G s 0 u - cumDisp G s 0 w) / N at hconst
    have hdiff : cumDisp G s P u - cumDisp G s P w =
        (cumDisp G s 0 u - cumDisp G s 0 w) + N * (q u - q w) := by
      have hu := hq_eq u
      have hw := hq_eq w
      rw [mul_sub]
      omega
    rw [hdiff, Int.add_mul_ediv_left _ _ (by omega)] at hconst
    omega
  have hq_const : ∀ x : X, q x = q v := by
    intro x
    obtain ⟨p⟩ := hconn v x
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih => exact ih.trans (hq_adj hab).symm
  have hsum_q : ∑ _x : X, N * q v = 0 := by
    have hsum_zero : ∑ x : X, (cumDisp G s P x - cumDisp G s 0 x) = 0 := by
      rw [Finset.sum_sub_distrib, sum_cumDisp_eq_sum_zero, sub_self]
    rw [← hsum_zero]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hq_eq x, hq_const x]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_q
  have hqv0 : q v = 0 := by
    rcases mul_eq_zero.mp hsum_q with h1 | h2
    · exact absurd h1 (by positivity)
    · exact (mul_eq_zero.mp h2).resolve_left (by omega)
  have hv := hq_eq v
  rw [hqv0, mul_zero] at hv
  omega

private lemma exists_coin_eq_of_connected {X : Type*} [Fintype X] {G : SimpleGraph X}
    [DecidableRel G.Adj] (hconn : G.Connected) (hN2 : 2 ≤ Fintype.card X)
    (s : ToricState X) (v : X) :
    ∃ t : ℕ, (G.toricPromotion^[t] s).coin = v := by
  classical
  by_contra hnever
  push Not at hnever
  let N := Fintype.card X
  let P := G.toricOrbitLength s
  have hP_pos : 0 < P := G.toricOrbitLength_pos s
  have hret : G.toricPromotion^[P] s = s := G.iterate_toricOrbitLength s
  have hNP : N ≤ P := by
    have hlbl := congrArg (fun x : ToricState X ↦ x.label.1) hret
    rw [toricPromotion_iterate_label_val] at hlbl
    have hcong : s.label.1 + P ≡ s.label.1 + 0 [MOD N] := by
      rw [Nat.ModEq, add_zero, Nat.mod_eq_of_lt s.label.isLt]
      exact hlbl
    exact Nat.le_of_dvd hP_pos (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ hcong))
  by_cases hex_nc : ∃ t₀ < P, (G.toricPromotion^[t₀] s).nextCoin = v
  · obtain ⟨t₀, ht₀, hnc⟩ := hex_nc
    set y := G.toricPromotion^[t₀] s
    by_cases hadj : G.Adj y.coin y.nextCoin
    · have hc1 : (G.toricPromotion^[t₀ + 1] s).coin = v := by
        rw [Function.iterate_succ_apply', toricPromotion_coin_of_adj G y hadj, hnc]
      exact hnever (t₀ + 1) hc1
    · have hle1 : ∀ a b : ℕ, a ≤ b → cumDisp G s b v ≤ cumDisp G s a v := by
        intro a b hab
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction k with
        | zero => simp
        | succ k ih =>
          exact (cumDisp_succ_le_of_coin_ne G s (hnever (a + k))).trans
            (ih (Nat.le_add_right a k))
      have hsd : y.stepDelta G v = -1 := by
        rw [y.stepDelta_def G, ite_eq_right_iff.mpr fun h ↦ absurd h hadj,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm (hnever t₀),
          ite_eq_left_iff.mpr fun h ↦ absurd hnc.symm h]
        omega
      have hlt : cumDisp G s P v < cumDisp G s 0 v := by
        have h1 : cumDisp G s P v ≤ cumDisp G s (t₀ + 1) v := hle1 (t₀ + 1) P (by omega)
        have h2 : cumDisp G s (t₀ + 1) v = cumDisp G s t₀ v - 1 := by
          rw [cumDisp_succ, hsd]; omega
        have h3 : cumDisp G s t₀ v ≤ cumDisp G s 0 v := hle1 0 t₀ (by omega)
        omega
      have heq := cumDisp_eq_zero_of_connected_return hconn s hret v
      omega
  · push Not at hex_nc
    have hlbl_const : ∀ t ≤ P, (G.toricPromotion^[t] s).labeling v = s.labeling v := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        set y := G.toricPromotion^[t] s
        have hc_ne : y.labeling v ≠ y.label := fun h ↦
          hnever t (y.labeling.injective (by rw [y.labeling_coin, h]))
        have hnc_ne : y.labeling v ≠ y.nextLabel := fun h ↦
          hex_nc t (by omega) (y.labeling.injective (by rw [y.labeling_nextCoin, h]))
        by_cases hadj : G.Adj y.coin y.nextCoin
        · rw [toricPromotion_labeling_of_adj G y hadj, ih (by omega)]
        · rw [toricPromotion_labeling_of_not_adj G y hadj, Equiv.trans_apply,
            Equiv.swap_apply_of_ne_of_ne hc_ne hnc_ne, ih (by omega)]
    obtain ⟨t₀, ht₀, hmod⟩ := exists_rotAdd_eq s.label.pos (s.label.1 + 1)
      (s.labeling v).1 (s.labeling v).isLt
    have ht₀P : t₀ < P := lt_of_lt_of_le ht₀ hNP
    set y := G.toricPromotion^[t₀] s
    have hnz : NeZero N := s.neZeroCard
    have hval_one : ((1 : Fin N) : ℕ) = 1 := Nat.mod_eq_of_lt hN2
    have hnc_eq : y.nextCoin = v := by
      apply y.labeling.injective
      rw [y.labeling_nextCoin, hlbl_const t₀ (by omega)]
      apply Fin.ext
      rw [y.nextLabel_eq_add_one, Fin.val_add, hval_one, toricPromotion_iterate_label_val]
      change ((s.label.1 + t₀) % N + 1) % N = (s.labeling v).1
      rw [Nat.mod_add_mod, add_assoc, add_comm t₀ 1, ← add_assoc]
      exact hmod
    exact hex_nc t₀ ht₀P hnc_eq

private lemma top_connected {V_K : Type*} [Nonempty V_K] : (⊤ : SimpleGraph V_K).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  by_cases h : u = v
  · subst h; exact Reachable.refl u
  · exact ((top_adj u v).mpr h).reachable

private lemma corona_step_eq_top_sum_bot {V_K V_T : Type*} [Fintype V_K] [Fintype V_T]
    (T : SimpleGraph V_T) (v' : V_T)
    [DecidableRel ((⊤ : SimpleGraph V_K).rootedCorona T v').Adj]
    [DecidableRel (((⊤ : SimpleGraph V_K) ⊕g (⊥ : SimpleGraph (V_K × V_T)))).Adj]
    {y : ToricState (V_K ⊕ (V_K × V_T))} {u : V_K}
    (hy_coin : y.coin = .inl u) (hy_nc : y.nextCoin ≠ .inr (u, v')) :
    ((⊤ : SimpleGraph V_K).rootedCorona T v').toricPromotion y =
      ((⊤ : SimpleGraph V_K) ⊕g (⊥ : SimpleGraph (V_K × V_T))).toricPromotion y := by
  let H := (⊤ : SimpleGraph V_K).rootedCorona T v'
  let G₀ := (⊤ : SimpleGraph V_K) ⊕g (⊥ : SimpleGraph (V_K × V_T))
  have hadj_iff : H.Adj y.coin y.nextCoin ↔ G₀.Adj y.coin y.nextCoin := by
    rw [hy_coin]
    rcases hnc : y.nextCoin with w | ⟨k', w'⟩
    · simp [H, G₀, rootedCorona_adj_inl_inl]
    · have hne : ¬ (u = k' ∧ w' = v') := by
        rintro ⟨rfl, rfl⟩
        exact hy_nc hnc
      simp [H, G₀, rootedCorona_adj_inl_inr, hne]
  by_cases hadj : H.Adj y.coin y.nextCoin
  · rw [toricPromotion_eq_of_adj H y hadj,
      toricPromotion_eq_of_adj G₀ y (hadj_iff.mp hadj)]
  · rw [toricPromotion_eq_of_not_adj H y hadj,
      toricPromotion_eq_of_not_adj G₀ y ( mt hadj_iff.mpr hadj)]

private lemma corona_exists_movesTo_of_coin_inl {V_K V_T : Type*} [Fintype V_K] [Fintype V_T]
    [Nonempty V_K] [Nonempty V_T] (T : SimpleGraph V_T) (v' : V_T)
    [DecidableRel ((⊤ : SimpleGraph V_K).rootedCorona T v').Adj]
    (s : ToricState (V_K ⊕ (V_K × V_T))) {k : V_K} (hs : s.coin = .inl k) :
    ∃ (t₀ : ℕ) (k₀ : V_K),
      (((⊤ : SimpleGraph V_K).rootedCorona T v').toricPromotion^[t₀] s).MovesTo
        ((⊤ : SimpleGraph V_K).rootedCorona T v') (.inl k₀) (.inr (k₀, v')) := by
  classical
  let H := (⊤ : SimpleGraph V_K).rootedCorona T v'
  let G₀ := (⊤ : SimpleGraph V_K) ⊕g (⊥ : SimpleGraph (V_K × V_T))
  let P : ℕ → Prop := fun r ↦ ∃ u : V_K,
    (G₀.toricPromotion^[r] s).coin = .inl u ∧
      (G₀.toricPromotion^[r] s).nextCoin = .inr (u, v')
  have hex : ∃ r, P r := by
    obtain ⟨r, ⟨_, hr_c, hr_nc⟩, _⟩ := top_sum_bot_swap_unique s hs k (k, v')
    exact ⟨r, k, hr_c, hr_nc⟩
  let r₀ := Nat.find hex
  obtain ⟨k₀, hk₀_c, hk₀_nc⟩ := Nat.find_spec hex
  have hmin : ∀ j < r₀, ¬ P j := fun j hj ↦ Nat.find_min hex hj
  have hiter_eq : ∀ j ≤ r₀, H.toricPromotion^[j] s = G₀.toricPromotion^[j] s := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      obtain ⟨u, hu⟩ := top_sum_bot_coin_inl s hs j
      have hnc : (G₀.toricPromotion^[j] s).nextCoin ≠ .inr (u, v') := fun h ↦
        hmin j (by omega) ⟨u, hu, h⟩
      exact corona_step_eq_top_sum_bot T v' hu hnc
  refine ⟨r₀, k₀, ?_⟩
  rw [hiter_eq r₀ le_rfl, ToricState.movesTo_iff]
  exact ⟨hk₀_c, hk₀_nc, rootedCorona_adj_inl_inr.mpr ⟨rfl, rfl⟩⟩

private lemma corona_exists_movesTo_bridge {V_K V_T : Type*} [Fintype V_K] [Fintype V_T]
    [Nonempty V_K] [Nonempty V_T] (T : SimpleGraph V_T) (v' : V_T)
    [DecidableRel ((⊤ : SimpleGraph V_K).rootedCorona T v').Adj]
    (hT : T.IsTree) (s : ToricState (V_K ⊕ (V_K × V_T))) :
    ∃ (t₀ : ℕ) (k₀ : V_K),
      (((⊤ : SimpleGraph V_K).rootedCorona T v').toricPromotion^[t₀] s).MovesTo
        ((⊤ : SimpleGraph V_K).rootedCorona T v') (.inl k₀) (.inr (k₀, v')) := by
  let H := (⊤ : SimpleGraph V_K).rootedCorona T v'
  have hconn : H.Connected := top_connected.rootedCorona hT.connected.preconnected v'
  have hN2 : 2 ≤ Fintype.card (V_K ⊕ (V_K × V_T)) := by
    have : 1 ≤ Fintype.card V_K := Fintype.card_pos
    have : 1 ≤ Fintype.card V_T := Fintype.card_pos
    rw [Fintype.card_sum, Fintype.card_prod]
    nlinarith
  obtain ⟨k₁⟩ := ‹Nonempty V_K›
  obtain ⟨t₁, ht₁⟩ := exists_coin_eq_of_connected hconn hN2 s (.inl k₁)
  obtain ⟨t₂, k₀, hmove⟩ := corona_exists_movesTo_of_coin_inl T v' (H.toricPromotion^[t₁] s) ht₁
  rw [← Function.iterate_add_apply] at hmove
  exact ⟨t₂ + t₁, k₀, hmove⟩

end BridgeReduction

/-! ### 3. Fiber Excursion, Lap Simulation, and First-Return Proof -/

section CoronaOrbitLength

private lemma corona_fiber_excursion {V_K V_T : Type*} [Fintype V_K] [Fintype V_T]
    (T : SimpleGraph V_T) (v' : V_T)
    [DecidableRel ((⊤ : SimpleGraph V_K).rootedCorona T v').Adj]
    (hT : T.IsTree) (x : ToricState (V_K ⊕ (V_K × V_T))) (k : V_K)
    (hmove : x.MovesTo ((⊤ : SimpleGraph V_K).rootedCorona T v') (.inl k) (.inr (k, v'))) :
    let H := (⊤ : SimpleGraph V_K).rootedCorona T v'
    let N := Fintype.card (V_K ⊕ (V_K × V_T))
    let m := Fintype.card V_T
    (∀ r, 1 ≤ r → r ≤ m * (N - 1) → ∃ w : V_T, (H.toricPromotion^[r] x).coin = .inr (k, w)) ∧
      H.toricPromotion^[m * (N - 1) + 1] x =
        ToricState.cyc^[N - m] ((x.swapVertices (.inl k) (.inr (k, v'))).advanceLabel) := by
  classical
  let H := (⊤ : SimpleGraph V_K).rootedCorona T v'
  let N := Fintype.card (V_K ⊕ (V_K × V_T))
  let m := Fintype.card V_T
  let S_k := (⊤ : SimpleGraph V_K).rootedCoronaRest T v' k
  let B_k := bridgeJoin S_k T (.inl k) v'
  let e_k : H ≃g B_k := (⊤ : SimpleGraph V_K).rootedCoronaBridgeJoinIso T v' k
  have he_inl : e_k (.inl k) = .inl (.inl k) :=
    rootedCoronaBridgeJoinIso_apply_inl (⊤ : SimpleGraph V_K) T v' k k
  have he_inr : e_k (.inr (k, v')) = .inr v' :=
    rootedCoronaBridgeJoinIso_apply_inr_self (⊤ : SimpleGraph V_K) T v' k v'
  let x' := x.mapEquiv e_k.toEquiv
  have hmove' : (B_k.toricPromotion^[0] x').MovesTo B_k (.inl (.inl k)) (.inr v') := by
    change x'.MovesTo B_k (.inl (.inl k)) (.inr v')
    rw [← he_inl, ← he_inr]
    exact (iso_movesTo_mapEquiv e_k x (.inl k) (.inr (k, v'))).mpr hmove
  have hcard_eq : Fintype.card ((V_K ⊕ ({v : V_K // v ≠ k} × V_T)) ⊕ V_T) = N :=
    Fintype.card_congr e_k.toEquiv.symm
  have hcard_S : Fintype.card (V_K ⊕ ({v : V_K // v ≠ k} × V_T)) = N - m := by
    have hsum := Fintype.card_sum (α := V_K ⊕ ({v : V_K // v ≠ k} × V_T)) (β := V_T)
    rw [hcard_eq] at hsum
    change N = Fintype.card (V_K ⊕ ({v : V_K // v ≠ k} × V_T)) + m at hsum
    omega
  obtain ⟨_, _, hstay, _, hret⟩ := tree_bridge_return S_k T (.inl k) v' hT x' 0 hmove'
  simp only [zero_add, Function.iterate_zero, id_eq] at hstay hret
  rw [hcard_eq] at hstay hret
  rw [hcard_S] at hret
  refine ⟨?_, ?_⟩
  · intro r hr1 hrM
    obtain ⟨w, hw⟩ := hstay r hr1 hrM
    refine ⟨w, ?_⟩
    have htr := iso_toricPromotion_iterate_mapEquiv e_k x r
    have hcoin := congrArg (fun y ↦ (y.mapEquiv e_k.toEquiv.symm).coin) htr
    rw [mapEquiv_symm_cancel, ToricState.mapEquiv_coin, hw] at hcoin
    exact hcoin.symm.trans
      (rootedCoronaBridgeJoinIso_symm_apply_inr (⊤ : SimpleGraph V_K) T v' k w)
  · have htr := iso_toricPromotion_iterate_mapEquiv e_k x (m * (N - 1) + 1)
    have hback := congrArg (fun y ↦ y.mapEquiv e_k.toEquiv.symm) (htr.symm.trans hret)
    rw [mapEquiv_symm_cancel, mapEquiv_cyc_iterate, mapEquiv_advanceLabel,
      ToricState.mapEquiv_swapVertices, mapEquiv_symm_cancel] at hback
    have hs1 : e_k.symm (.inl (.inl k)) = .inl k :=
      rootedCoronaBridgeJoinIso_symm_apply_inl_inl (⊤ : SimpleGraph V_K) T v' k k
    have hs2 : e_k.symm (.inr v') = .inr (k, v') :=
      rootedCoronaBridgeJoinIso_symm_apply_inr (⊤ : SimpleGraph V_K) T v' k v'
    rw [show e_k.toEquiv.symm (.inl (.inl k)) = .inl k from hs1,
      show e_k.toEquiv.symm (.inr v') = .inr (k, v') from hs2] at hback
    exact hback

private lemma exists_interval_of_le_lt {τ : ℕ → ℕ} {K r : ℕ} (h0 : τ 0 ≤ r) (hK : r < τ K) :
    ∃ j < K, τ j ≤ r ∧ r < τ (j + 1) := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hrK : r < τ K
    · obtain ⟨j, hj, h1, h2⟩ := ih hrK
      exact ⟨j, by omega, h1, h2⟩
    · exact ⟨K, Nat.lt_succ_self K, by omega, hK⟩

private lemma corona_orbitLength_of_movesTo {V_K V_T : Type*} [Fintype V_K] [Fintype V_T]
    [Nonempty V_K] [Nonempty V_T] (T : SimpleGraph V_T) (v' : V_T)
    [DecidableRel ((⊤ : SimpleGraph V_K).rootedCorona T v').Adj]
    (hT : T.IsTree) (s : ToricState (V_K ⊕ (V_K × V_T))) (k₀ : V_K)
    (hs_move : s.MovesTo ((⊤ : SimpleGraph V_K).rootedCorona T v') (.inl k₀) (.inr (k₀, v'))) :
    ((⊤ : SimpleGraph V_K).rootedCorona T v').toricOrbitLength s =
      Fintype.card (V_K ⊕ (V_K × V_T)) * (Fintype.card (V_K ⊕ (V_K × V_T)) - 1) := by
  classical
  let H := (⊤ : SimpleGraph V_K).rootedCorona T v'
  let G₀ := (⊤ : SimpleGraph V_K) ⊕g (⊥ : SimpleGraph (V_K × V_T))
  let n := Fintype.card V_K
  let m := Fintype.card V_T
  let N := Fintype.card (V_K ⊕ (V_K × V_T))
  let M := m * (N - 1)
  let t₁ := M + 1
  let T₀ := n * (N - 1)
  have hn : 1 ≤ n := Fintype.card_pos
  have hm : 1 ≤ m := Fintype.card_pos
  have hN_eq : N = n + n * m := by
    dsimp only [N, n, m]
    rw [Fintype.card_sum, Fintype.card_prod]
  have hm_le_N : m ≤ N := by nlinarith
  have hN2 : 2 ≤ N := by nlinarith
  have hT₀_pos : 1 ≤ T₀ := Nat.mul_pos hn (by omega)
  obtain ⟨hs_coin, hs_next, _⟩ := (ToricState.movesTo_iff H s _ _).mp hs_move
  -- Step 1: First fiber excursion on k₀ lands at cyc^[N - m] z where z = G₀.toricPromotion s
  obtain ⟨hstay₀, hex₀⟩ := corona_fiber_excursion T v' hT s k₀ hs_move
  let z := G₀.toricPromotion s
  have hnadj_s : ¬ G₀.Adj s.coin s.nextCoin := by
    rw [hs_coin, hs_next]; simp [G₀]
  have hz_swap : z = (s.swapVertices (.inl k₀) (.inr (k₀, v'))).advanceLabel := by
    dsimp only [z]
    rw [tpro_eq_swapVertices_of_not_adj G₀ s hnadj_s, hs_coin, hs_next]
  have ht₁_eq : H.toricPromotion^[t₁] s = ToricState.cyc^[N - m] z := by
    dsimp only [t₁, M, m, N]
    rw [hex₀, ← hz_swap]
  have hz_label : z.label = s.nextLabel := toricPromotion_label G₀ s
  have hz_prev : z.prevLabel = s.label := by
    have := z.neZeroCard
    rw [z.prevLabel_eq_sub_one, hz_label, s.nextLabel_eq_add_one, add_sub_cancel_right]
  have hz_coin : z.coin = .inl k₀ := by
    apply z.labeling.injective
    rw [z.labeling_coin, hz_label, hz_swap, ToricState.advanceLabel_labeling,
      ToricState.swapVertices_labeling_apply_left, ← hs_next, s.labeling_nextCoin]
  have hz_last : z.labeling (.inr (k₀, v')) = z.prevLabel := by
    rw [hz_prev, ← s.labeling_coin, hs_coin, hz_swap, ToricState.advanceLabel_labeling,
      ToricState.swapVertices_labeling_apply_right]
  -- Step 2: Coupled lap simulation of H against G₀ starting from z
  let isBridgeStep : ℕ → Prop := fun r ↦ ∃ k : V_K,
    (G₀.toricPromotion^[r] z).coin = .inl k ∧
      (G₀.toricPromotion^[r] z).nextCoin = .inr (k, v')
  let c : ℕ → ℕ := fun j ↦ ((Finset.range j).filter isBridgeStep).card
  let τ : ℕ → ℕ := fun j ↦ t₁ + j + c j * M
  have hc_succ : ∀ j, c (j + 1) = if isBridgeStep j then c j + 1 else c j := by
    intro j
    dsimp only [c]
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · exact Finset.card_insert_of_notMem (by simp)
    · rfl
  have hsim_state : ∀ j, H.toricPromotion^[τ j] s =
      ToricState.cyc^[(1 + c j) * (N - m)] (G₀.toricPromotion^[j] z) := by
    intro j
    induction j with
    | zero =>
      have hc0 : c 0 = 0 := by simp [c]
      have hτ0 : τ 0 = t₁ := by simp [τ, hc0]
      rw [hτ0, hc0, add_zero, one_mul, Function.iterate_zero, id_eq, ht₁_eq]
    | succ j ih =>
      set y := G₀.toricPromotion^[j] z
      set d := (1 + c j) * (N - m)
      by_cases hb : isBridgeStep j
      · have hcj1 : c (j + 1) = c j + 1 := by
          rw [hc_succ j, ite_eq_left_iff.mpr fun h ↦ absurd hb h]
        obtain ⟨k, hk_c, hk_nc⟩ := hb
        have hτj1 : τ (j + 1) = (M + 1) + τ j := by
          dsimp only [τ]
          rw [hcj1, Nat.add_mul, one_mul]
          omega
        have hmove_y : y.MovesTo H (.inl k) (.inr (k, v')) := by
          rw [ToricState.movesTo_iff]
          exact ⟨hk_c, hk_nc, rootedCorona_adj_inl_inr.mpr ⟨rfl, rfl⟩⟩
        obtain ⟨_, hex_y⟩ := corona_fiber_excursion T v' hT y k hmove_y
        have hnadj_y : ¬ G₀.Adj y.coin y.nextCoin := by
          rw [hk_c, hk_nc]; simp [G₀]
        have hy_next : G₀.toricPromotion y =
            (y.swapVertices (.inl k) (.inr (k, v'))).advanceLabel := by
          rw [tpro_eq_swapVertices_of_not_adj G₀ y hnadj_y, hk_c, hk_nc]
        rw [hτj1, Function.iterate_add_apply, ih, toricPromotion_iterate_comm_cyc_iterate]
        dsimp only [M, m, N]
        rw [hex_y, ← hy_next, ← Function.iterate_add_apply, hcj1,
          show (1 + (c j + 1)) * (N - m) = d + (N - m) by dsimp only [d]; ring,
          Function.iterate_succ_apply']
      · obtain ⟨k, hk_c⟩ := top_sum_bot_coin_inl z hz_coin j
        have hk_nc : y.nextCoin ≠ .inr (k, v') := fun h ↦ hb ⟨k, hk_c, h⟩
        have hcj1 : c (j + 1) = c j := by
          rw [hc_succ j, ite_eq_right_iff.mpr fun h ↦ absurd h hb]
        have hτj1 : τ (j + 1) = 1 + τ j := by
          dsimp only [τ]; rw [hcj1]; omega
        rw [hτj1, Function.iterate_add_apply, Function.iterate_one, ih,
          toricPromotion_comm_cyc_iterate, corona_step_eq_top_sum_bot T v' hk_c hk_nc, hcj1,
          Function.iterate_succ_apply']
  have hsim_inner : ∀ j r, τ j < r → r < τ (j + 1) →
      ∃ (k : V_K) (w : V_T), (H.toricPromotion^[r] s).coin = .inr (k, w) := by
    intro j r hr1 hr2
    set y := G₀.toricPromotion^[j] z
    by_cases hb : isBridgeStep j
    · have hcj1 : c (j + 1) = c j + 1 := by
        rw [hc_succ j, ite_eq_left_iff.mpr fun h ↦ absurd hb h]
      obtain ⟨k, hk_c, hk_nc⟩ := hb
      have hτj1 : τ (j + 1) = τ j + (M + 1) := by
        dsimp only [τ]
        rw [hcj1, Nat.add_mul, one_mul]
        omega
      rw [hτj1] at hr2
      let q := r - τ j
      have hq1 : 1 ≤ q := by omega
      have hqM : q ≤ m * (N - 1) := by change q ≤ M; omega
      have hr_eq : r = q + τ j := by omega
      have hmove_y : y.MovesTo H (.inl k) (.inr (k, v')) := by
        rw [ToricState.movesTo_iff]
        exact ⟨hk_c, hk_nc, rootedCorona_adj_inl_inr.mpr ⟨rfl, rfl⟩⟩
      obtain ⟨hstay_y, _⟩ := corona_fiber_excursion T v' hT y k hmove_y
      obtain ⟨w, hw⟩ := hstay_y q hq1 hqM
      refine ⟨k, w, ?_⟩
      rw [hr_eq, Function.iterate_add_apply, hsim_state j,
        toricPromotion_iterate_comm_cyc_iterate, cyc_iterate_coin, hw]
    · have hcj1 : c (j + 1) = c j := by
        rw [hc_succ j, ite_eq_right_iff.mpr fun h ↦ absurd h hb]
      have hτj1 : τ (j + 1) = τ j + 1 := by
        dsimp only [τ]; rw [hcj1]; omega
      omega
  -- Step 3: Count bridge crossings before T₀ - 1 and identify final return state
  have hlast_step : (G₀.toricPromotion^[T₀ - 1] z).coin = .inl k₀ ∧
      (G₀.toricPromotion^[T₀ - 1] z).nextCoin = .inr (k₀, v') :=
    top_sum_bot_last_step_eq z hz_coin hz_last
  have hc_end : c (T₀ - 1) = n - 1 := by
    let S_vert : Finset V_K := Finset.univ.erase k₀
    have hcard_vert : S_vert.card = n - 1 := Finset.card_erase_of_mem (Finset.mem_univ k₀)
    rw [← hcard_vert]
    dsimp only [c]
    let rOf : V_K → ℕ := fun k ↦ Classical.choose (top_sum_bot_swap_unique z hz_coin k (k, v'))
    have hrOf_spec : ∀ k : V_K,
        (rOf k < T₀ ∧
          (G₀.toricPromotion^[rOf k] z).coin = .inl k ∧
          (G₀.toricPromotion^[rOf k] z).nextCoin = .inr (k, v')) ∧
        ∀ r', r' < T₀ ∧ (G₀.toricPromotion^[r'] z).coin = .inl k ∧
          (G₀.toricPromotion^[r'] z).nextCoin = .inr (k, v') → r' = rOf k :=
      fun k ↦ Classical.choose_spec (top_sum_bot_swap_unique z hz_coin k (k, v'))
    symm
    refine Finset.card_bij (fun k _ ↦ rOf k) ?_ ?_ ?_
    · intro k hk
      have hkne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      obtain ⟨⟨hr_lt, hr_c, hr_nc⟩, _⟩ := hrOf_spec k
      have hr_ne : rOf k ≠ T₀ - 1 := by
        intro heq
        rw [heq, hlast_step.1] at hr_c
        exact hkne (Sum.inl.inj hr_c).symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), k, hr_c, hr_nc⟩
    · intro k₁ _ k₂ _ heq
      have hc1 := (hrOf_spec k₁).1.2.1
      have hc2 := (hrOf_spec k₂).1.2.1
      rw [heq, hc2] at hc1
      exact Sum.inl.inj hc1.symm
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      obtain ⟨hr_lt, k, hk_c, hk_nc⟩ := hr
      have hr_eq : r = rOf k := (hrOf_spec k).2 r ⟨by omega, hk_c, hk_nc⟩
      have hkne : k ≠ k₀ := by
        rintro rfl
        have hlast_eq : T₀ - 1 = rOf k :=
          (hrOf_spec k).2 (T₀ - 1) ⟨by omega, hlast_step.1, hlast_step.2⟩
        omega
      exact ⟨k, Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ k⟩, hr_eq.symm⟩
  have hτ_end : τ (T₀ - 1) = N * (N - 1) := by
    dsimp only [τ, t₁, T₀, M]
    rw [hc_end]
    have h1 : m * (N - 1) + 1 + (n * (N - 1) - 1) + (n - 1) * (m * (N - 1)) =
        n * (N - 1) + (1 + (n - 1)) * (m * (N - 1)) := by
      rw [Nat.add_mul, one_mul]
      omega
    rw [h1, show 1 + (n - 1) = n by omega,
      show n * (N - 1) + n * (m * (N - 1)) = (n + n * m) * (N - 1) by ring, ← hN_eq]
  have hG₀_penult : G₀.toricPromotion^[T₀ - 1] z = ToricState.cyc^[n * m] s := by
    apply G₀.toricPromotion_bijective.injective
    have h1 : G₀.toricPromotion (G₀.toricPromotion^[T₀ - 1] z) = ToricState.cyc^[n * m] z := by
      rw [← Function.iterate_succ_apply' G₀.toricPromotion (T₀ - 1) z,
        show (T₀ - 1).succ = T₀ by omega]
      have hret_z := top_sum_bot_return_cyc z hz_coin
      rw [Fintype.card_prod] at hret_z
      exact hret_z
    rw [h1, toricPromotion_comm_cyc_iterate]
  have hreturn : H.toricPromotion^[N * (N - 1)] s = s := by
    rw [← hτ_end, hsim_state (T₀ - 1), hc_end, show 1 + (n - 1) = n by omega, hG₀_penult,
      ← Function.iterate_add_apply,
      show n * (N - m) + n * m = n * (N - m + m) by ring,
      Nat.sub_add_cancel hm_le_N]
    exact (cyc_iterate_of_mod_eq s (b := 0) (Nat.mul_mod_left n N)).trans rfl
  -- Step 4: No early return for 0 < r < N * (N - 1)
  refine H.toricOrbitLength_eq_of_first_return (Nat.mul_pos (by omega) (by omega)) hreturn ?_
  intro r hr_pos hr_lt
  rw [← hτ_end] at hr_lt
  have hτ0_eq : τ 0 = M + 1 := by simp [τ, c, t₁]
  by_cases hr0 : r < τ 0
  · have hrM : r ≤ m * (N - 1) := by change r ≤ M; omega
    obtain ⟨w, hw⟩ := hstay₀ r (by omega) hrM
    intro heq
    have hc := congrArg ToricState.coin heq
    rw [hw, hs_coin] at hc
    exact absurd hc (by simp)
  · obtain ⟨j, hj_lt, hj_le, hj_lt1⟩ := exists_interval_of_le_lt (by omega) hr_lt
    rcases eq_or_lt_of_le hj_le with rfl | hj_strict
    · intro heq
      have hst := (hsim_state j).symm.trans heq
      have hc := congrArg ToricState.coin hst
      have hnc := congrArg ToricState.nextCoin hst
      rw [cyc_iterate_coin, hs_coin] at hc
      rw [cyc_iterate_nextCoin, hs_next] at hnc
      obtain ⟨_, _, huniq⟩ := top_sum_bot_swap_unique z hz_coin k₀ (k₀, v')
      have hj_eq := huniq j ⟨by change j < T₀; omega, hc, hnc⟩
      have hlast_eq := huniq (T₀ - 1) ⟨by change T₀ - 1 < T₀; omega, hlast_step.1, hlast_step.2⟩
      omega
    · obtain ⟨k, w, hkw⟩ := hsim_inner j r hj_strict hj_lt1
      intro heq
      have hc := congrArg ToricState.coin heq
      rw [hkw, hs_coin] at hc
      exact absurd hc (by simp)

/-- Every orbit of toric promotion on the rooted corona product
`(⊤ : SimpleGraph V_K).rootedCorona T v'` of a nonempty finite complete graph with a nonempty
finite tree `T` has length `N * (N - 1)`, where `N = Fintype.card (V_K ⊕ (V_K × V_T))`. -/
theorem corona_complete_tree_orbitLength_card {V_K V_T : Type*} [Fintype V_K] [Fintype V_T]
    [Nonempty V_K] [Nonempty V_T] (T : SimpleGraph V_T) (v' : V_T)
    [DecidableRel ((⊤ : SimpleGraph V_K).rootedCorona T v').Adj]
    (hT : T.IsTree) (s : ToricState (V_K ⊕ (V_K × V_T))) :
    ((⊤ : SimpleGraph V_K).rootedCorona T v').toricOrbitLength s =
      Fintype.card (V_K ⊕ (V_K × V_T)) * (Fintype.card (V_K ⊕ (V_K × V_T)) - 1) := by
  obtain ⟨t₀, k₀, hmove⟩ := corona_exists_movesTo_bridge T v' hT s
  rw [← ((⊤ : SimpleGraph V_K).rootedCorona T v').toricOrbitLength_iterate s t₀]
  exact corona_orbitLength_of_movesTo T v' hT _ k₀ hmove

/-- Every orbit of toric promotion on `(⊤ : SimpleGraph V_K).rootedCorona T v'`, where
`(⊤ : SimpleGraph V_K)` is the complete graph on `n` vertices and `T` is a tree on `m` vertices,
has length `(n * m + n) * (n * m + n - 1)`. -/
theorem corona_complete_tree_orbitLength {V_K V_T : Type*} [Fintype V_K] [Fintype V_T]
    [Nonempty V_K] [Nonempty V_T] (T : SimpleGraph V_T) (v' : V_T)
    [DecidableRel ((⊤ : SimpleGraph V_K).rootedCorona T v').Adj]
    (hT : T.IsTree) (s : ToricState (V_K ⊕ (V_K × V_T))) :
    ((⊤ : SimpleGraph V_K).rootedCorona T v').toricOrbitLength s =
      (Fintype.card V_K * Fintype.card V_T + Fintype.card V_K) *
        (Fintype.card V_K * Fintype.card V_T + Fintype.card V_K - 1) := by
  rw [corona_complete_tree_orbitLength_card T v' hT s, Fintype.card_sum, Fintype.card_prod,
    add_comm (Fintype.card V_K)]

end CoronaOrbitLength

/-! ### 4. Concrete Computational Witnesses -/

section Witnesses

private lemma isTree_top_unit : (⊤ : SimpleGraph Unit).IsTree :=
  ⟨top_connected, fun _ c hc ↦ absurd (c.adj_snd hc.not_nil) (by simp)⟩

/-- On the corona product `K_3 ⊙ K_1` (`6` vertices), the canonical initial state has toric
promotion orbit length `30 = 6 * 5`. -/
theorem corona_k3_k1_orbitLength :
    ((⊤ : SimpleGraph (Fin 3)).rootedCorona (⊤ : SimpleGraph Unit) ()).toricOrbitLength
      ⟨((Equiv.refl (Fin 3)).sumCongr (Equiv.prodPUnit (Fin 3))).trans
        finSumFinEquiv, 0⟩ = 30 := by
  rw [corona_complete_tree_orbitLength (⊤ : SimpleGraph Unit) () isTree_top_unit]
  simp

/-- On the corona product `K_1 ⊙ K_1` (`2` vertices), the canonical initial state has toric
promotion orbit length `2 = 2 * 1`. -/
theorem corona_k1_k1_orbitLength :
    ((⊤ : SimpleGraph Unit).rootedCorona (⊤ : SimpleGraph Unit) ()).toricOrbitLength
      ⟨((Equiv.equivPUnit (Fin 1)).symm.sumCongr
        ((Equiv.prodPUnit Unit).trans (Equiv.equivPUnit (Fin 1)).symm)).trans
          finSumFinEquiv, 0⟩ = 2 := by
  rw [corona_complete_tree_orbitLength (⊤ : SimpleGraph Unit) () isTree_top_unit]
  simp

end Witnesses

end Papers.arxiv_2512_00692
