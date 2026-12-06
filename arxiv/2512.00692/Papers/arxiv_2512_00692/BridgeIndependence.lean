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
import Papers.arxiv_2512_00692.CompleteBridge
import Papers.arxiv_2512_00692.BridgeSimulation
import Papers.arxiv_2512_00692.CompleteSumOrder
import Papers.arxiv_2512_00692.Basics

/-!
# Bridge-Sum Label Independence and Explicit Orbit Lengths

This module formalizes Seekamp's main bridge-sum theorems for toric promotion (`arXiv:2512.00692`)
under standard Lean axioms:
1. On a bridge sum `bridgeJoin S T s₀ p₀` of any finite simple graph `S` (at fixed attachment
   vertex `s₀`) with any `m`-vertex tree `T`, the orbit length of toric promotion from state `x`
   depends only on `m`, `S`, `s₀`, the restriction `x.labeling ∘ Sum.inl` of the initial labeling
   to `S`, and the initial active label `x.label` (in particular, it is independent of `T`, `p₀`,
   and `x.labeling ∘ Sum.inr`).
2. On a bridge sum `bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀` of any finite simple graph `S` (at
   fixed attachment vertex `s₀`) with the `n`-vertex complete graph, the orbit length of toric
   promotion from state `x` likewise depends only on `n`, `S`, `s₀`, `x.labeling ∘ Sum.inl`, and
   `x.label`.
3. Every orbit of toric promotion on a bridge sum of two complete graphs of orders `n₁` and `n₂`
   has length `(n₁ + n₂) * (n₂ + n₁ - 1)`.
4. Every orbit of toric promotion on a bridge sum of an `m`-vertex tree and an `n`-vertex complete
   graph has length `(m + n) * (m + n - 1)`.

## Main declarations

- `Papers.arxiv_2512_00692.simple_bridge_tree_orbitLength_eq`,
  `Papers.arxiv_2512_00692.simple_bridge_tree_orbitLength_dependsOnlyOn`
- `Papers.arxiv_2512_00692.simple_bridge_complete_orbitLength_eq`,
  `Papers.arxiv_2512_00692.simple_bridge_complete_orbitLength_dependsOnlyOn`
- `Papers.arxiv_2512_00692.complete_bridge_complete_orbitLength`
- `Papers.arxiv_2512_00692.tree_bridge_complete_orbitLength`

## Source correspondence

Corresponds to `OrbitsOfToricPromotionOnBridgeSums.tex`:
- Theorem 5 (`OrbitsOfToricPromotionOnBridgeSums.tex:158-161`, proof
  `OrbitsOfToricPromotionOnBridgeSums.tex:348-350`): `simple_bridge_tree_orbitLength_eq`,
  `simple_bridge_tree_orbitLength_dependsOnlyOn`.
- Theorem 6 (`OrbitsOfToricPromotionOnBridgeSums.tex:163-166`, proof
  `OrbitsOfToricPromotionOnBridgeSums.tex:468-471`): `simple_bridge_complete_orbitLength_eq`,
  `simple_bridge_complete_orbitLength_dependsOnlyOn`.
- Theorem 7 (`OrbitsOfToricPromotionOnBridgeSums.tex:172-176`, proof
  `OrbitsOfToricPromotionOnBridgeSums.tex:486-496`): `complete_bridge_complete_orbitLength`.
- Theorem 8 (`OrbitsOfToricPromotionOnBridgeSums.tex:178-181`, proof
  `OrbitsOfToricPromotionOnBridgeSums.tex:510-520`): `tree_bridge_complete_orbitLength`.

## Formalization Notes

- Theorem 5 (`OrbitsOfToricPromotionOnBridgeSums.tex:158-161`) and Theorem 6
  (`OrbitsOfToricPromotionOnBridgeSums.tex:163-166`) omit the bridge attachment vertex `s₀` on `S`
  (and `i` in prose, though `(σ, i)` is written) from the list of invariant parameters; even on a
  connected vertex-transitive graph `S` (such as `C_5`), once the restricted labeling `φ` is fixed,
  varying `s₀` changes the orbit length (for instance, `C_5` bridged with a `1`-vertex
  tree/complete graph at `s₀ = 0` versus `s₀ = 1` under `σ = (0, 2, 1, 3, 4, 5)` and `i = 5` yields
  orbit lengths `60` versus `90`). Fixing `s₀ : V_S` makes both theorems hold unconditionally for
  all finite simple graphs `S` (even disconnected) and all initial states `x` (even when the coin
  starts in `T` or `K`).
-/

public section

namespace Papers.arxiv_2512_00692

open SimpleGraph

/-! ### 1. Orbit Lengths of Two-Sided Bridge Sums (Complete/Complete and Tree/Complete) -/

section TwoSidedOrbitLength

private lemma two_sided_bridge_orbitLength_aux {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj] (hG : G = bridgeJoin H₁ H₂ v₁ v₂)
    (hconn₁ : H₁.Connected) (hconn₂ : H₂.Connected)
    (hexc₂ : ∀ [DecidableRel (bridgeJoin H₁ H₂ v₁ v₂).Adj], HasBridgeExcursion H₁ H₂ v₁ v₂)
    (hexc₁ : ∀ [DecidableRel (bridgeJoin H₂ H₁ v₂ v₁).Adj], HasBridgeExcursion H₂ H₁ v₂ v₁)
    (x : ToricState (V₁ ⊕ V₂)) :
    G.toricOrbitLength x =
      (Fintype.card V₁ + Fintype.card V₂) * (Fintype.card V₁ + Fintype.card V₂ - 1) := by
  subst hG
  let instG : DecidableRel (bridgeJoin H₁ H₂ v₁ v₂).Adj := inferInstance
  let instG' : DecidableRel (bridgeJoin H₂ H₁ v₂ v₁).Adj := Classical.decRel _
  let e : bridgeJoin H₁ H₂ v₁ v₂ ≃g bridgeJoin H₂ H₁ v₂ v₁ := bridgeJoinSymmIso H₁ H₂ v₁ v₂
  let n₁ := Fintype.card V₁
  let n₂ := Fintype.card V₂
  let N := Fintype.card (V₁ ⊕ V₂)
  have hn₁ : 1 ≤ n₁ := Fintype.card_pos_iff.mpr ⟨v₁⟩
  have hn₂ : 1 ≤ n₂ := Fintype.card_pos_iff.mpr ⟨v₂⟩
  have hN_eq : N = n₁ + n₂ := Fintype.card_sum
  have hN2 : 2 ≤ N := by omega
  have hN'_eq : Fintype.card (V₂ ⊕ V₁) = N := by rw [Fintype.card_sum, hN_eq, add_comm]
  have hleft_exit : ∀ (z : ToricState (V₁ ⊕ V₂)) {u₀ : V₁}, z.coin = .inl u₀ →
      ∃ t : ℕ, ((@SimpleGraph.toricPromotion _ _ _ instG)^[t] z).MovesTo
        (bridgeJoin H₁ H₂ v₁ v₂) (.inl v₁) (.inr v₂) := by
    intro z u₀ hz
    have hz' : (z.mapEquiv e.toEquiv).coin = .inr u₀ := by
      rw [ToricState.mapEquiv_coin, hz]
      exact bridgeJoinSymmIso_apply_inl H₁ H₂ v₁ v₂ u₀
    obtain ⟨t, hm', _⟩ := @bridge_forced_exit _ _ _ _ H₂ H₁ v₂ v₁ instG' hconn₁
      (z.mapEquiv e.toEquiv) u₀ hz'
    refine ⟨t, ?_⟩
    rw [@iso_toricPromotion_iterate_mapEquiv _ _ _ _ _ _ instG instG' e z t,
      ← bridgeJoinSymmIso_apply_inl H₁ H₂ v₁ v₂ v₁,
      ← bridgeJoinSymmIso_apply_inr H₁ H₂ v₁ v₂ v₂] at hm'
    exact (iso_movesTo_mapEquiv e _ (.inl v₁) (.inr v₂)).mp hm'
  have hex_cross : ∃ t₀ : ℕ, ((@SimpleGraph.toricPromotion _ _ _ instG)^[t₀] x).MovesTo
      (bridgeJoin H₁ H₂ v₁ v₂) (.inl v₁) (.inr v₂) := by
    rcases hc : x.coin with u₀ | w₀
    · exact hleft_exit x hc
    · obtain ⟨t₁, hm₁, _⟩ := @bridge_forced_exit _ _ _ _ H₁ H₂ v₁ v₂ instG hconn₂ x w₀ hc
      have hc₁ : ((@SimpleGraph.toricPromotion _ _ _ instG)^[t₁ + 1] x).coin = .inl v₁ := by
        rw [Function.iterate_succ_apply']
        exact hm₁.toricPromotion_coin
      obtain ⟨t₂, hm₂⟩ := hleft_exit _ hc₁
      refine ⟨t₂ + (t₁ + 1), ?_⟩
      rw [Function.iterate_add_apply]
      exact hm₂
  obtain ⟨t₀, hmove₀⟩ := hex_cross
  rw [← @SimpleGraph.toricOrbitLength_iterate _ _ _ instG x t₀, ← hN_eq]
  set y := (@SimpleGraph.toricPromotion _ _ _ instG)^[t₀] x
  let T₂ := n₂ * (N - 1)
  let T₁ := n₁ * (N - 1)
  have hT_sum : T₂ + T₁ = N * (N - 1) := by
    dsimp only [T₂, T₁]
    rw [← Nat.add_mul, hN_eq, add_comm]
  obtain ⟨hm_ret₂, _, hcoin_inr₂, hcyc₂⟩ := (@hexc₂ instG).apply y 0 hmove₀
  simp only [zero_add] at hm_ret₂ hcoin_inr₂ hcyc₂
  let y' := y.mapEquiv e.toEquiv
  have hm_ret₂' : ((@SimpleGraph.toricPromotion _ _ _ instG')^[T₂] y').MovesTo
      (bridgeJoin H₂ H₁ v₂ v₁) (.inl v₂) (.inr v₁) := by
    rw [@iso_toricPromotion_iterate_mapEquiv _ _ _ _ _ _ instG instG' e y T₂,
      ← bridgeJoinSymmIso_apply_inr H₁ H₂ v₁ v₂ v₂,
      ← bridgeJoinSymmIso_apply_inl H₁ H₂ v₁ v₂ v₁]
    exact (iso_movesTo_mapEquiv e _ (.inr v₂) (.inl v₁)).mpr hm_ret₂
  obtain ⟨_, hno_early₁', _, hcyc₁'⟩ := (@hexc₁ instG').apply y' T₂ hm_ret₂'
  rw [hN'_eq] at hno_early₁' hcyc₁'
  have hno_early₁ : ∀ k, T₂ < k → k < T₂ + T₁ →
      ¬ ((@SimpleGraph.toricPromotion _ _ _ instG)^[k] y).MovesTo
        (bridgeJoin H₁ H₂ v₁ v₂) (.inl v₁) (.inr v₂) := by
    intro k hk1 hk2 hmk
    refine hno_early₁' k hk1 hk2 ?_
    rw [@iso_toricPromotion_iterate_mapEquiv _ _ _ _ _ _ instG instG' e y k,
      ← bridgeJoinSymmIso_apply_inl H₁ H₂ v₁ v₂ v₁,
      ← bridgeJoinSymmIso_apply_inr H₁ H₂ v₁ v₂ v₂]
    exact (iso_movesTo_mapEquiv e _ (.inl v₁) (.inr v₂)).mpr hmk
  have hcyc₁ : (@SimpleGraph.toricPromotion _ _ _ instG)^[T₂ + T₁ + 1] y =
      ToricState.cyc^[n₂]
        (((((@SimpleGraph.toricPromotion _ _ _ instG)^[T₂] y).swapVertices
          (.inr v₂) (.inl v₁)).advanceLabel)) := by
    have hmap := congrArg (fun w ↦ w.mapEquiv e.toEquiv.symm) hcyc₁'
    rw [@iso_toricPromotion_iterate_mapEquiv _ _ _ _ _ _ instG instG' e y (T₂ + T₁ + 1),
      mapEquiv_symm_cancel, mapEquiv_cyc_iterate, mapEquiv_advanceLabel,
      ToricState.mapEquiv_swapVertices,
      @iso_toricPromotion_iterate_mapEquiv _ _ _ _ _ _ instG instG' e y T₂,
      mapEquiv_symm_cancel] at hmap
    have hs1 : e.symm (.inl v₂) = .inr v₂ := bridgeJoinSymmIso_symm_apply_inl H₁ H₂ v₁ v₂ v₂
    have hs2 : e.symm (.inr v₁) = .inl v₁ := bridgeJoinSymmIso_symm_apply_inr H₁ H₂ v₁ v₂ v₁
    change _ = ToricState.cyc^[n₂]
      (((((@SimpleGraph.toricPromotion _ _ _ instG)^[T₂] y).swapVertices
        (e.symm (.inl v₂)) (e.symm (.inr v₁))).advanceLabel)) at hmap
    rwa [hs1, hs2] at hmap
  have hret_full : (@SimpleGraph.toricPromotion _ _ _ instG)^[N * (N - 1)] y = y := by
    rw [← hT_sum]
    apply (@SimpleGraph.toricPromotion_bijective _ _ _ instG).injective
    rw [← Function.iterate_succ_apply' (@SimpleGraph.toricPromotion _ _ _ instG) (T₂ + T₁) y,
      hcyc₁,
      ToricState.swapVertices_symm
        ((@SimpleGraph.toricPromotion _ _ _ instG)^[T₂] y) (Sum.inr v₂) (Sum.inl v₁),
      swapVertices_advanceLabel,
      ← @ToricState.MovesTo.toricPromotion_eq _ _ _ instG _ _ _ hm_ret₂,
      ← Function.iterate_succ_apply' (@SimpleGraph.toricPromotion _ _ _ instG) T₂ y,
      hcyc₂, swapVertices_cyc_iterate, ← Function.iterate_add_apply,
      show n₂ + n₁ = N by omega, ToricState.cyc_iterate_card, ← swapVertices_advanceLabel,
      ToricState.swapVertices_swapVertices,
      @ToricState.MovesTo.toricPromotion_eq _ _ _ instG _ _ _ hmove₀]
    rfl
  refine @SimpleGraph.toricOrbitLength_eq_of_first_return _ _ _ instG y (N * (N - 1))
    (Nat.mul_pos (by omega) (by omega)) hret_full fun m hm_pos hm_lt hmy ↦ ?_
  rw [← hT_sum] at hm_lt
  by_cases hmT₂ : m ≤ T₂
  · obtain ⟨w, hw⟩ := hcoin_inr₂ m hm_pos hmT₂
    rw [hmy, hmove₀.1] at hw
    exact nomatch hw
  · have hm_m : ((@SimpleGraph.toricPromotion _ _ _ instG)^[m] y).MovesTo
        (bridgeJoin H₁ H₂ v₁ v₂) (.inl v₁) (.inr v₂) := by
      rw [hmy]
      exact hmove₀
    exact hno_early₁ m (by omega) hm_lt hm_m

/-- Every orbit of toric promotion on a bridge sum of two complete graphs on `n₁` and `n₂` vertices
has length `(n₁ + n₂) * (n₂ + n₁ - 1)`. -/
theorem complete_bridge_complete_orbitLength {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (v₁ : V₁) (v₂ : V₂)
    [DecidableRel (bridgeJoin (⊤ : SimpleGraph V₁) (⊤ : SimpleGraph V₂) v₁ v₂).Adj]
    (x : ToricState (V₁ ⊕ V₂)) :
    (bridgeJoin (⊤ : SimpleGraph V₁) (⊤ : SimpleGraph V₂) v₁ v₂).toricOrbitLength x =
      (Fintype.card V₁ + Fintype.card V₂) * (Fintype.card V₂ + Fintype.card V₁ - 1) := by
  rw [two_sided_bridge_orbitLength_aux (⊤ : SimpleGraph V₁) (⊤ : SimpleGraph V₂) v₁ v₂ _ rfl
    (connected_top_of_elem v₁) (connected_top_of_elem v₂)
    (fun {_} ↦ hasBridgeExcursion_top _ v₁ v₂) (fun {_} ↦ hasBridgeExcursion_top _ v₂ v₁) x,
    add_comm (Fintype.card V₂) (Fintype.card V₁)]

/-- Every orbit of toric promotion on a bridge sum of a finite tree `T` on `m` vertices and a
complete graph on `n` vertices has length `(m + n) * (m + n - 1)`. -/
theorem tree_bridge_complete_orbitLength {V_T V_K : Type*} [Fintype V_T] [Fintype V_K]
    (T : SimpleGraph V_T) (v₁ : V_T) (v₂ : V_K)
    [DecidableRel (bridgeJoin T (⊤ : SimpleGraph V_K) v₁ v₂).Adj]
    (hT : T.IsTree) (x : ToricState (V_T ⊕ V_K)) :
    (bridgeJoin T (⊤ : SimpleGraph V_K) v₁ v₂).toricOrbitLength x =
      (Fintype.card V_T + Fintype.card V_K) * (Fintype.card V_T + Fintype.card V_K - 1) :=
  two_sided_bridge_orbitLength_aux T (⊤ : SimpleGraph V_K) v₁ v₂ _ rfl hT.1
    (connected_top_of_elem v₂) (fun {_} ↦ hasBridgeExcursion_top T v₁ v₂)
    (fun {_} ↦ hasBridgeExcursion_of_isTree _ T v₂ v₁ hT) x

end TwoSidedOrbitLength

/-! ### 2. Label Independence on Simple Graphs Bridged with Trees or Complete Graphs -/

section SimpleBridgeIndependence

private lemma bridge_excursion_orbitLength_le_of_coin_inl {V_S V₁ V₂ : Type*}
    [Fintype V_S] [Fintype V₁] [Fintype V₂]
    (S : SimpleGraph V_S) (s₀ : V_S)
    (H₁ : SimpleGraph V₁) (p₁ : V₁) (H₂ : SimpleGraph V₂) (p₂ : V₂)
    [DecidableRel (bridgeJoin S H₁ s₀ p₁).Adj]
    [DecidableRel (bridgeJoin S H₂ s₀ p₂).Adj]
    (hexc₁ : ∀ [DecidableRel (bridgeJoin S H₁ s₀ p₁).Adj], HasBridgeExcursion S H₁ s₀ p₁)
    (hexc₂ : ∀ [DecidableRel (bridgeJoin S H₂ s₀ p₂).Adj], HasBridgeExcursion S H₂ s₀ p₂)
    (hcard : Fintype.card V₁ = Fintype.card V₂)
    (z₁ : ToricState (V_S ⊕ V₁)) (z₂ : ToricState (V_S ⊕ V₂))
    {u : V_S} (hz₁ : z₁.coin = .inl u)
    (hzphi : ∀ s : V_S, (z₁.labeling (.inl s)).val = (z₂.labeling (.inl s)).val)
    (hzlbl : z₁.label.val = z₂.label.val) :
    (bridgeJoin S H₂ s₀ p₂).toricOrbitLength z₂ ≤
      (bridgeJoin S H₁ s₀ p₁).toricOrbitLength z₁ := by
  let G₁ := bridgeJoin S H₁ s₀ p₁
  let G₂ := bridgeJoin S H₂ s₀ p₂
  let inst₁ : DecidableRel G₁.Adj := inferInstance
  let inst₂ : DecidableRel G₂.Adj := inferInstance
  classical
  let G₀₁ := S ⊕g (⊥ : SimpleGraph V₁)
  let G₀₂ := S ⊕g (⊥ : SimpleGraph V₂)
  obtain ⟨e_R, he_R⟩ := exists_sumCongr_mapEquiv_eq z₁ z₂ hcard hzphi hzlbl
  let e_iso : G₀₁ ≃g G₀₂ :=
    { toEquiv := Equiv.sumCongr (Equiv.refl V_S) e_R
      map_rel_iff' := by
        intro a b
        rcases a with s | w <;> rcases b with s' | w' <;> simp [G₀₁, G₀₂] }
  have hz₂ : z₂.coin = .inl u := by
    rw [← he_R, ToricState.mapEquiv_coin, hz₁]; rfl
  let L₁ := (@SimpleGraph.toricOrbitLength _ _ G₁ inst₁) z₁
  have hL₁_pos : 0 < L₁ := @SimpleGraph.toricOrbitLength_pos _ _ G₁ inst₁ z₁
  have hL₁_ret : (@SimpleGraph.toricPromotion _ _ G₁ inst₁)^[L₁] z₁ = z₁ :=
    @SimpleGraph.iterate_toricOrbitLength _ _ G₁ inst₁ z₁
  obtain ⟨j, hj_le, hj_lt⟩ := exists_bridgeTime_interval S s₀ p₁ z₁ L₁
  obtain ⟨_, hsim₁_mid⟩ := @bridge_simulation _ _ _ _ S H₁ s₀ p₁ G₁ inst₁ rfl _ hexc₁ z₁ _ hz₁
    (j + 1)
  have hL₁_eq : L₁ = bridgeTime S s₀ p₁ z₁ j := by
    by_contra hne
    obtain ⟨w, hw⟩ := hsim₁_mid j (Nat.lt_succ_self j) L₁ (by omega) hj_lt
    rw [hL₁_ret, hz₁] at hw
    exact nomatch hw
  obtain ⟨hsim₁_j, _⟩ := @bridge_simulation _ _ _ _ S H₁ s₀ p₁ G₁ inst₁ rfl _ hexc₁ z₁ _ hz₁ j
  have hcyc₁_ret :
      ToricState.cyc^[hitCount S s₀ p₁ z₁ j * Fintype.card V_S] (G₀₁.toricPromotion^[j] z₁) =
        z₁ := by
    rw [← hsim₁_j, ← hL₁_eq, hL₁_ret]
  have hord₁ : orderList (G₀₁.toricPromotion^[j] z₁) = orderList z₁ := by
    have h := congrArg orderList hcyc₁_ret
    rwa [orderList_cyc_iterate] at h
  have hG₀₁_cyc : G₀₁.toricPromotion^[j] z₁ = ToricState.cyc^[j] z₁ :=
    eq_cyc_of_iterate_orderList_eq G₀₁ hord₁
  have hswap_eq := sum_inr_swapCount_eq_of_cyc S z₁ hz₁ hG₀₁_cyc s₀ p₁ (e_R.symm p₂)
  have hhit_eq : hitCount S s₀ p₁ z₁ j = hitCount S s₀ p₂ z₂ j := by
    rw [hitCount_eq_card_filter, hitCount_eq_card_filter]
    have hswap_eq' :
        ((Finset.range j).filter fun r ↦
            ((S ⊕g (⊥ : SimpleGraph V₁)).toricPromotion^[r] z₁).coin = .inl s₀ ∧
              ((S ⊕g (⊥ : SimpleGraph V₁)).toricPromotion^[r] z₁).nextCoin = .inr p₁).card =
          ((Finset.range j).filter fun r ↦
            ((S ⊕g (⊥ : SimpleGraph V₁)).toricPromotion^[r] z₁).coin = .inl s₀ ∧
              ((S ⊕g (⊥ : SimpleGraph V₁)).toricPromotion^[r] z₁).nextCoin =
                .inr (e_R.symm p₂)).card := by
      convert hswap_eq
    rw [hswap_eq']
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun _ ↦ ?_
    have hstep := iso_toricPromotion_iterate_mapEquiv e_iso z₁ r
    change G₀₂.toricPromotion^[r] (z₁.mapEquiv (Equiv.sumCongr (Equiv.refl V_S) e_R)) = _ at hstep
    rw [he_R] at hstep
    constructor
    · rintro ⟨hc, hnc⟩
      rw [hstep, ToricState.mapEquiv_coin, ToricState.mapEquiv_nextCoin, hc, hnc]
      exact ⟨rfl, congrArg Sum.inr (e_R.apply_symm_apply p₂)⟩
    · rintro ⟨hc, hnc⟩
      rw [hstep, ToricState.mapEquiv_coin] at hc
      rw [hstep, ToricState.mapEquiv_nextCoin] at hnc
      refine ⟨?_, ?_⟩
      · rcases hcur : (G₀₁.toricPromotion^[r] z₁).coin with s' | w'
        · rw [hcur] at hc
          exact congrArg Sum.inl (Sum.inl.inj hc)
        · rw [hcur] at hc; exact nomatch hc
      · rcases hcur : (G₀₁.toricPromotion^[r] z₁).nextCoin with s' | w'
        · rw [hcur] at hnc; exact nomatch hnc
        · rw [hcur] at hnc
          have hw_eq : e_R w' = p₂ := Sum.inr.inj hnc
          exact congrArg Sum.inr (e_R.symm_apply_eq.mpr hw_eq.symm).symm
  have htime_eq : bridgeTime S s₀ p₁ z₁ j = bridgeTime S s₀ p₂ z₂ j :=
    bridgeTime_eq_of_hitCount_eq S s₀ p₁ p₂ z₁ z₂ j hhit_eq hcard
  obtain ⟨hsim₂_j, _⟩ := @bridge_simulation _ _ _ _ S H₂ s₀ p₂ G₂ inst₂ rfl _ hexc₂ z₂ _ hz₂ j
  have hL₂_ret : (@SimpleGraph.toricPromotion _ _ G₂ inst₂)^[L₁] z₂ = z₂ := by
    rw [hL₁_eq, htime_eq, hsim₂_j, ← hhit_eq]
    have hmap := congrArg (fun w ↦ w.mapEquiv e_iso.toEquiv) hcyc₁_ret
    rw [mapEquiv_cyc_iterate, ← iso_toricPromotion_iterate_mapEquiv e_iso z₁ j] at hmap
    simpa [e_iso, he_R] using hmap
  exact @SimpleGraph.toricOrbitLength_le_of_iterate_eq _ _ G₂ inst₂ z₂ L₁ hL₁_pos hL₂_ret

private lemma bridge_excursion_orbitLength_eq_of_coin_inl {V_S V₁ V₂ : Type*}
    [Fintype V_S] [Fintype V₁] [Fintype V₂]
    (S : SimpleGraph V_S) (s₀ : V_S)
    (H₁ : SimpleGraph V₁) (p₁ : V₁) (H₂ : SimpleGraph V₂) (p₂ : V₂)
    [DecidableRel (bridgeJoin S H₁ s₀ p₁).Adj]
    [DecidableRel (bridgeJoin S H₂ s₀ p₂).Adj]
    (hexc₁ : ∀ [DecidableRel (bridgeJoin S H₁ s₀ p₁).Adj], HasBridgeExcursion S H₁ s₀ p₁)
    (hexc₂ : ∀ [DecidableRel (bridgeJoin S H₂ s₀ p₂).Adj], HasBridgeExcursion S H₂ s₀ p₂)
    (hcard : Fintype.card V₁ = Fintype.card V₂)
    (y₁ : ToricState (V_S ⊕ V₁)) (y₂ : ToricState (V_S ⊕ V₂))
    {u₀ : V_S} (hy₁ : y₁.coin = .inl u₀)
    (hphi : ∀ s : V_S, (y₁.labeling (.inl s)).val = (y₂.labeling (.inl s)).val)
    (hlbl : y₁.label.val = y₂.label.val) :
    (bridgeJoin S H₁ s₀ p₁).toricOrbitLength y₁ =
      (bridgeJoin S H₂ s₀ p₂).toricOrbitLength y₂ := by
  obtain ⟨e_R, he_R⟩ := exists_sumCongr_mapEquiv_eq y₁ y₂ hcard hphi hlbl
  have hy₂ : y₂.coin = .inl u₀ := by
    rw [← he_R, ToricState.mapEquiv_coin, hy₁]; rfl
  exact le_antisymm
    (bridge_excursion_orbitLength_le_of_coin_inl S s₀ H₂ p₂ H₁ p₁ hexc₂ hexc₁ hcard.symm
      y₂ y₁ hy₂ (fun s ↦ (hphi s).symm) hlbl.symm)
    (bridge_excursion_orbitLength_le_of_coin_inl S s₀ H₁ p₁ H₂ p₂ hexc₁ hexc₂ hcard
      y₁ y₂ hy₁ hphi hlbl)

/-- Mask retaining `V_S`-vertices (`some s`) and erasing right-hand vertices (`none`), indexed
totally on `orderList s` so rewrite patterns carry zero dependent index proofs. -/
private def maskLeft {V W : Type*} : V ⊕ W → Option V
  | .inl s => some s
  | .inr _ => none

private def maskedAt {V W : Type*} [Fintype V] [Fintype W] (s : ToricState (V ⊕ W)) (j : ℕ) :
    Option V :=
  ((orderList s)[j]?).bind maskLeft

private lemma maskedAt_eq_of_lt {V W : Type*} [Fintype V] [Fintype W]
    (s : ToricState (V ⊕ W)) {j : ℕ} (hj : j < Fintype.card (V ⊕ W)) :
    maskedAt s j = maskLeft ((orderList s)[j]'(by rw [length_orderList]; exact hj)) := by
  dsimp only [maskedAt]
  rw [List.getElem?_eq_getElem (by rw [length_orderList]; exact hj)]
  rfl

/-- Deterministic rotation of `maskedAt` while the coin stays in `Sum.inr`. -/
private lemma maskedAt_before_exit {V_S V_H : Type*} [Fintype V_S] [Fintype V_H]
    (S : SimpleGraph V_S) (H : SimpleGraph V_H) (s₀ : V_S) (p : V_H)
    [DecidableRel (bridgeJoin S H s₀ p).Adj]
    (x : ToricState (V_S ⊕ V_H)) (t : ℕ)
    (hstay : ∀ r ≤ t, ∃ u : V_H, ((bridgeJoin S H s₀ p).toricPromotion^[r] x).coin = .inr u)
    (r : ℕ) (hr : r ≤ t) (k : ℕ) (hk : k < Fintype.card (V_S ⊕ V_H) - 1) :
    maskedAt ((bridgeJoin S H s₀ p).toricPromotion^[r] x) (k + 1) =
      maskedAt x ((k + r) % (Fintype.card (V_S ⊕ V_H) - 1) + 1) := by
  let G := bridgeJoin S H s₀ p
  let N := Fintype.card (V_S ⊕ V_H)
  let M := N - 1
  have hS_pos : 1 ≤ Fintype.card V_S := Fintype.card_pos_iff.mpr ⟨s₀⟩
  have hH_pos : 1 ≤ Fintype.card V_H := Fintype.card_pos_iff.mpr ⟨p⟩
  have hN2 : 2 ≤ N := by dsimp only [N]; rw [Fintype.card_sum]; omega
  have hM_pos : 0 < M := by omega
  change maskedAt (G.toricPromotion^[r] x) (k + 1) = maskedAt x ((k + r) % M + 1)
  induction r generalizing k with
  | zero =>
    rw [Function.iterate_zero_apply, add_zero, Nat.mod_eq_of_lt hk]
  | succ r ih =>
    set z := G.toricPromotion^[r] x
    obtain ⟨u_r, hu_r⟩ := hstay r (by omega)
    obtain ⟨u_next, hu_next⟩ := hstay (r + 1) hr
    have hlen_z : (orderList z).length = N := length_orderList z
    rcases hord_z : orderList z with _ | ⟨a, tail1⟩
    · rw [hord_z, List.length_nil] at hlen_z; omega
    rcases tail1 with _ | ⟨b, rest⟩
    · rw [hord_z, List.length_singleton] at hlen_z; omega
    have hrest_len : rest.length = M - 1 := by
      rw [hord_z, List.length_cons, List.length_cons] at hlen_z; omega
    have ha : a = .inr u_r := by
      have h0 := congrArg (fun l ↦ l[0]?) hord_z
      rw [List.getElem?_eq_getElem (by rw [length_orderList]; omega), orderList_get_zero,
        hu_r] at h0
      exact (Option.some.inj h0).symm
    have hstep_mask : maskedAt (G.toricPromotion z) (k + 1) = maskedAt z ((k + 1) % M + 1) := by
      rw [maskedAt_eq_of_lt _ (by omega),
        maskedAt_eq_of_lt _ (by have := Nat.mod_lt (k + 1) hM_pos; omega)]
      by_cases hadj : G.Adj z.coin z.nextCoin
      · have hb : b = .inr u_next := by
          have h1 := congrArg (fun l ↦ l[1]?) hord_z
          rw [List.getElem?_eq_getElem (by rw [length_orderList]; omega),
            orderList_get_one z hN2] at h1
          have hc1 : z.nextCoin = .inr u_next := by
            rw [← toricPromotion_coin_of_adj G z hadj,
              ← Function.iterate_succ_apply' G.toricPromotion r x, hu_next]
          rw [hc1] at h1
          exact (Option.some.inj h1).symm
        have hord_next := orderList_toricPromotion_of_adj G hN2 hadj hord_z
        by_cases hk_last : k + 1 < M
        · have hmod : (k + 1) % M = k + 1 := Nat.mod_eq_of_lt hk_last
          have hlhs : (orderList (G.toricPromotion z))[k + 1]'(by rw [length_orderList]; omega) =
              rest[k]'(by omega) := by
            simp only [hord_next]
            change (b :: (rest ++ [a]))[k + 1]'(by simp; omega) = _
            rw [List.getElem_cons_succ, List.getElem_append_left (by omega)]
          have hrhs : (orderList z)[(k + 1) % M + 1]'(by
              rw [length_orderList]; have := Nat.mod_lt (k + 1) hM_pos; omega) =
              rest[k]'(by omega) := by simp only [hmod, hord_z, List.getElem_cons_succ]
          rw [hlhs, hrhs]
        · have hmod : (k + 1) % M = 0 := by rw [show k + 1 = M by omega, Nat.mod_self]
          have hlhs : (orderList (G.toricPromotion z))[k + 1]'(by rw [length_orderList]; omega) =
              a := by
            have hk_idx : k = rest.length := by omega
            simp only [hord_next, hk_idx]
            change (b :: (rest ++ [a]))[rest.length + 1]'(by simp) = a
            rw [List.getElem_cons_succ, List.getElem_append_right (le_refl _)]; simp
          have hrhs : (orderList z)[(k + 1) % M + 1]'(by
              rw [length_orderList]; have := Nat.mod_lt (k + 1) hM_pos; omega) = b := by
            simp only [hmod, hord_z]; rfl
          rw [hlhs, hrhs, ha, hb]; rfl
      · have hord_next := orderList_toricPromotion_of_not_adj G hN2 hadj hord_z
        by_cases hk_last : k + 1 < M
        · have hmod : (k + 1) % M = k + 1 := Nat.mod_eq_of_lt hk_last
          have hlhs : (orderList (G.toricPromotion z))[k + 1]'(by rw [length_orderList]; omega) =
              rest[k]'(by omega) := by
            simp only [hord_next]
            change (a :: (rest ++ [b]))[k + 1]'(by simp; omega) = _
            rw [List.getElem_cons_succ, List.getElem_append_left (by omega)]
          have hrhs : (orderList z)[(k + 1) % M + 1]'(by
              rw [length_orderList]; have := Nat.mod_lt (k + 1) hM_pos; omega) =
              rest[k]'(by omega) := by simp only [hmod, hord_z, List.getElem_cons_succ]
          rw [hlhs, hrhs]
        · have hmod : (k + 1) % M = 0 := by rw [show k + 1 = M by omega, Nat.mod_self]
          have hlhs : (orderList (G.toricPromotion z))[k + 1]'(by rw [length_orderList]; omega) =
              b := by
            have hk_idx : k = rest.length := by omega
            simp only [hord_next, hk_idx]
            change (a :: (rest ++ [b]))[rest.length + 1]'(by simp) = b
            rw [List.getElem_cons_succ, List.getElem_append_right (le_refl _)]; simp
          have hrhs : (orderList z)[(k + 1) % M + 1]'(by
              rw [length_orderList]; have := Nat.mod_lt (k + 1) hM_pos; omega) = b := by
            simp only [hmod, hord_z]; rfl
          rw [hlhs, hrhs]
    rw [Function.iterate_succ_apply', hstep_mask,
      ih (by omega) ((k + 1) % M) (Nat.mod_lt _ hM_pos)]
    congr 2
    rw [Nat.mod_add_mod, add_assoc, add_comm 1 r]

private lemma maskedAt_after_exit {V_S V_H : Type*} [Fintype V_S] [Fintype V_H]
    (S : SimpleGraph V_S) (H : SimpleGraph V_H) (s₀ : V_S) (p : V_H)
    [DecidableRel (bridgeJoin S H s₀ p).Adj]
    (x : ToricState (V_S ⊕ V_H)) (t : ℕ)
    (hm : ((bridgeJoin S H s₀ p).toricPromotion^[t] x).MovesTo
      (bridgeJoin S H s₀ p) (.inr p) (.inl s₀))
    (hstay : ∀ r ≤ t, ∃ u : V_H, ((bridgeJoin S H s₀ p).toricPromotion^[r] x).coin = .inr u)
    {j : ℕ} (hj : j < Fintype.card (V_S ⊕ V_H)) :
    let M := Fintype.card (V_S ⊕ V_H) - 1
    maskedAt ((bridgeJoin S H s₀ p).toricPromotion^[t + 1] x) j =
      if j < M then maskedAt x ((j + t) % M + 1) else none := by
  let G := bridgeJoin S H s₀ p
  let N := Fintype.card (V_S ⊕ V_H)
  let M := N - 1
  have hS_pos : 1 ≤ Fintype.card V_S := Fintype.card_pos_iff.mpr ⟨s₀⟩
  have hH_pos : 1 ≤ Fintype.card V_H := Fintype.card_pos_iff.mpr ⟨p⟩
  have hN2 : 2 ≤ N := by dsimp only [N]; rw [Fintype.card_sum]; omega
  set z := G.toricPromotion^[t] x
  have hlen_z : (orderList z).length = N := length_orderList z
  rcases hord_z : orderList z with _ | ⟨a, tail1⟩
  · rw [hord_z, List.length_nil] at hlen_z; omega
  rcases tail1 with _ | ⟨b, rest⟩
  · rw [hord_z, List.length_singleton] at hlen_z; omega
  have hrest_len : rest.length + 2 = N := by
    rw [hord_z, List.length_cons, List.length_cons] at hlen_z; omega
  obtain ⟨hc, hnc, hadj⟩ := (ToricState.movesTo_iff G z (.inr p) (.inl s₀)).mp hm
  have ha : a = .inr p := by
    have h0 := congrArg (fun l ↦ l[0]?) hord_z
    rw [List.getElem?_eq_getElem (by rw [length_orderList]; omega), orderList_get_zero, hc] at h0
    exact (Option.some.inj h0).symm
  have hord_next : orderList (G.toricPromotion z) = b :: rest ++ [a] :=
    orderList_toricPromotion_of_adj G hN2 (by rw [hc, hnc]; exact hadj) hord_z
  change maskedAt (G.toricPromotion^[t + 1] x) j =
    if j < M then maskedAt x ((j + t) % M + 1) else none
  rw [Function.iterate_succ_apply']
  by_cases hlt : j < M
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
      ← maskedAt_before_exit S H s₀ p x t hstay t le_rfl j hlt,
      maskedAt_eq_of_lt _ hj, maskedAt_eq_of_lt _ (by omega)]
    have hlhs : (orderList (G.toricPromotion z))[j]'(by rw [length_orderList]; exact hj) =
        (orderList z)[j + 1]'(by rw [length_orderList]; omega) := by
      simp only [hord_next, hord_z]
      change (b :: (rest ++ [a]))[j]'(by simp; omega) = (a :: b :: rest)[j + 1]'(by simp; omega)
      rcases j with _ | j'
      · rfl
      · simp [List.getElem_append_left (by omega : j' < rest.length)]
    rw [hlhs]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, maskedAt_eq_of_lt _ hj]
    have hj_idx : j = rest.length + 1 := by omega
    have hlhs : (orderList (G.toricPromotion z))[j]'(by rw [length_orderList]; exact hj) = a := by
      simp only [hord_next, hj_idx]
      change (b :: (rest ++ [a]))[rest.length + 1]'(by simp) = a
      rw [List.getElem_cons_succ, List.getElem_append_right (le_refl _)]; simp
    rw [hlhs, ha]; rfl

/-- General orbit-length equality for arbitrary initial states (both `coin ∈ Sum.inl` and
`coin ∈ Sum.inr`). -/
private lemma bridge_excursion_orbitLength_eq {V_S V₁ V₂ : Type*}
    [Fintype V_S] [Fintype V₁] [Fintype V₂]
    (S : SimpleGraph V_S) (s₀ : V_S)
    (H₁ : SimpleGraph V₁) (p₁ : V₁) (H₂ : SimpleGraph V₂) (p₂ : V₂)
    [DecidableRel (bridgeJoin S H₁ s₀ p₁).Adj]
    [DecidableRel (bridgeJoin S H₂ s₀ p₂).Adj]
    (hconn₁ : H₁.Connected) (hconn₂ : H₂.Connected)
    (hexc₁ : ∀ [DecidableRel (bridgeJoin S H₁ s₀ p₁).Adj], HasBridgeExcursion S H₁ s₀ p₁)
    (hexc₂ : ∀ [DecidableRel (bridgeJoin S H₂ s₀ p₂).Adj], HasBridgeExcursion S H₂ s₀ p₂)
    (hcard : Fintype.card V₁ = Fintype.card V₂)
    (x₁ : ToricState (V_S ⊕ V₁)) (x₂ : ToricState (V_S ⊕ V₂))
    (hphi : ∀ s : V_S, (x₁.labeling (.inl s)).val = (x₂.labeling (.inl s)).val)
    (hlbl : x₁.label.val = x₂.label.val) :
    (bridgeJoin S H₁ s₀ p₁).toricOrbitLength x₁ =
      (bridgeJoin S H₂ s₀ p₂).toricOrbitLength x₂ := by
  rcases hcoin₁ : x₁.coin with u₀ | w₀
  · exact bridge_excursion_orbitLength_eq_of_coin_inl S s₀ H₁ p₁ H₂ p₂ hexc₁ hexc₂ hcard
      x₁ x₂ hcoin₁ hphi hlbl
  · let G₁ := bridgeJoin S H₁ s₀ p₁
    let G₂ := bridgeJoin S H₂ s₀ p₂
    let N := Fintype.card (V_S ⊕ V₁)
    let M := N - 1
    have hN_eq : Fintype.card (V_S ⊕ V₂) = N := by
      dsimp only [N]; rw [Fintype.card_sum, Fintype.card_sum, hcard]
    have hM_eq : Fintype.card (V_S ⊕ V₂) - 1 = M := by rw [hN_eq]
    have hS_pos : 1 ≤ Fintype.card V_S := Fintype.card_pos_iff.mpr ⟨s₀⟩
    have hV₁_pos : 1 ≤ Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨p₁⟩
    have hN2 : 2 ≤ N := by dsimp only [N]; rw [Fintype.card_sum]; omega
    have hM_pos : 0 < M := by omega
    obtain ⟨e_R, he_R⟩ := exists_sumCongr_mapEquiv_eq x₁ x₂ hcard hphi hlbl
    have hcoin₂ : x₂.coin = .inr (e_R w₀) := by
      rw [← he_R, ToricState.mapEquiv_coin, hcoin₁]; rfl
    obtain ⟨t₁, hm₁, hstay₁⟩ := bridge_forced_exit S H₁ s₀ p₁ hconn₁ x₁ hcoin₁
    obtain ⟨t₂, hm₂, hstay₂⟩ := bridge_forced_exit S H₂ s₀ p₂ hconn₂ x₂ hcoin₂
    have hx_mask : ∀ {j : ℕ}, j < N → maskedAt x₂ j = maskedAt x₁ j := by
      intro j hj
      rw [maskedAt_eq_of_lt x₂ (by rw [hN_eq]; exact hj), maskedAt_eq_of_lt x₁ hj]
      have hget := orderList_mapEquiv_getElem (Equiv.sumCongr (Equiv.refl V_S) e_R) x₁ j hj
      simp only [he_R] at hget; rw [hget]
      rcases (orderList x₁)[j]'(by rw [length_orderList]; exact hj) with s | w <;> rfl
    have hs₀_at_t₁ : maskedAt x₁ (t₁ % M + 1) = some s₀ := by
      have h0 := maskedAt_before_exit S H₁ s₀ p₁ x₁ t₁ hstay₁ t₁ le_rfl 0 hM_pos
      change maskedAt (G₁.toricPromotion^[t₁] x₁) 1 = maskedAt x₁ ((0 + t₁) % M + 1) at h0
      rw [zero_add] at h0
      rw [← h0, maskedAt_eq_of_lt _ hN2, orderList_get_one _ hN2,
        ((ToricState.movesTo_iff G₁ _ _ _).mp hm₁).2.1]; rfl
    have hs₀_at_t₂ : maskedAt x₁ (t₂ % M + 1) = some s₀ := by
      have h0 := maskedAt_before_exit S H₂ s₀ p₂ x₂ t₂ hstay₂ t₂ le_rfl 0
        (by rw [hM_eq]; exact hM_pos)
      change maskedAt (G₂.toricPromotion^[t₂] x₂) 1 =
        maskedAt x₂ ((0 + t₂) % (Fintype.card (V_S ⊕ V₂) - 1) + 1) at h0
      rw [zero_add, hM_eq] at h0
      rw [← hx_mask (by have := Nat.mod_lt t₂ hM_pos; omega), ← h0,
        maskedAt_eq_of_lt _ (by rw [hN_eq]; exact hN2),
        orderList_get_one _ (by rw [hN_eq]; exact hN2),
        ((ToricState.movesTo_iff G₂ _ _ _).mp hm₂).2.1]; rfl
    have hinl_of_maskedAt : ∀ {idx : ℕ} (hidx : idx < N),
        maskedAt x₁ idx = some s₀ →
        (orderList x₁)[idx]'(by rw [length_orderList]; exact hidx) = .inl s₀ := by
      intro idx hidx hm_idx
      rw [maskedAt_eq_of_lt x₁ hidx] at hm_idx
      rcases h : (orderList x₁)[idx]'(by rw [length_orderList]; exact hidx) with s | w
      · rw [h] at hm_idx; exact congrArg Sum.inl (Option.some.inj hm_idx)
      · rw [h] at hm_idx; exact nomatch hm_idx
    have ht_mod_eq : t₁ % M = t₂ % M := by
      have h1 := hinl_of_maskedAt (by have := Nat.mod_lt t₁ hM_pos; omega) hs₀_at_t₁
      have h2 := hinl_of_maskedAt (by have := Nat.mod_lt t₂ hM_pos; omega) hs₀_at_t₂
      have hinj := (nodup_orderList x₁).getElem_inj_iff.mp (h1.trans h2.symm)
      omega
    let y₁' := G₁.toricPromotion^[t₁ + 1] x₁
    let y₂ := G₂.toricPromotion^[t₂ + 1] x₂
    have hy_mask_eq : ∀ {j : ℕ}, j < N → maskedAt y₁' j = maskedAt y₂ j := by
      intro j hj
      dsimp only [y₁', y₂]
      rw [maskedAt_after_exit S H₁ s₀ p₁ x₁ t₁ hm₁ hstay₁ hj,
        maskedAt_after_exit S H₂ s₀ p₂ x₂ t₂ hm₂ hstay₂ (by rw [hN_eq]; exact hj)]
      change (if j < M then maskedAt x₁ ((j + t₁) % M + 1) else none) =
        (if j < Fintype.card (V_S ⊕ V₂) - 1 then
          maskedAt x₂ ((j + t₂) % (Fintype.card (V_S ⊕ V₂) - 1) + 1) else none)
      rw [hM_eq]
      split_ifs with hlt
      · have hmod : (j + t₁) % M = (j + t₂) % M := by rw [Nat.add_mod, ht_mod_eq, ← Nat.add_mod]
        rw [hx_mask (by have := Nat.mod_lt (j + t₂) hM_pos; omega), hmod]
      · rfl
    have hy₂_lt : y₂.label.1 < Fintype.card (V_S ⊕ V₁) := by have := y₂.label.isLt; omega
    obtain ⟨d, _, hd_mod⟩ := exists_rotAdd_eq y₁'.label.pos y₁'.label.1 y₂.label.1 hy₂_lt
    let y₁ := ToricState.cyc^[d] y₁'
    have hy₁_coin : y₁.coin = .inl s₀ := by
      dsimp only [y₁, y₁']; rw [cyc_iterate_coin, Function.iterate_succ_apply']
      exact hm₁.toricPromotion_coin
    have hy_lbl : y₁.label.val = y₂.label.val := by
      dsimp only [y₁]; rw [cyc_iterate_label_val]; exact hd_mod
    have hy_phi : ∀ s : V_S, (y₁.labeling (.inl s)).val = (y₂.labeling (.inl s)).val := by
      intro s
      obtain ⟨j, hj, hj_mod⟩ := exists_rotAdd_eq y₁.label.pos y₁.label.1
        (y₁.labeling (.inl s)).1 (y₁.labeling (.inl s)).isLt
      have hget₁ : (orderList y₁)[j]'(by rw [length_orderList]; exact hj) = .inl s := by
        rw [getElem_orderList]; exact y₁.labeling.symm_apply_eq.mpr (Fin.ext hj_mod)
      have hm_eq : maskedAt y₁ j = maskedAt y₂ j := by
        dsimp only [maskedAt, y₁]; rw [orderList_cyc_iterate]; exact hy_mask_eq hj
      rw [maskedAt_eq_of_lt y₁ hj, hget₁, maskedAt_eq_of_lt y₂ (by rw [hN_eq]; exact hj)] at hm_eq
      have hget₂ : (orderList y₂)[j]'(by rw [length_orderList, hN_eq]; exact hj) = .inl s := by
        rcases h : (orderList y₂)[j]'(by rw [length_orderList, hN_eq]; exact hj) with s' | w'
        · rw [h] at hm_eq; exact congrArg Sum.inl (Option.some.inj hm_eq).symm
        · rw [h] at hm_eq; exact nomatch hm_eq
      rw [getElem_orderList] at hget₂
      let a₂ : ℕ := (y₂.labeling (.inl s)).1
      let b₂ : ℕ := y₂.label.1
      have hval₂ : a₂ = (b₂ + j) % Fintype.card (V_S ⊕ V₂) :=
        congrArg Fin.val (y₂.labeling.symm_apply_eq.mp hget₂).symm
      have hb_eq : b₂ = y₁.label.1 := hy_lbl.symm
      rw [hN_eq, hb_eq, hj_mod] at hval₂
      exact hval₂.symm
    calc
      G₁.toricOrbitLength x₁ = G₁.toricOrbitLength y₁' :=
        (G₁.toricOrbitLength_iterate x₁ (t₁ + 1)).symm
      _ = G₁.toricOrbitLength y₁ := (toricOrbitLength_cyc_iterate G₁ y₁' d).symm
      _ = G₂.toricOrbitLength y₂ :=
        bridge_excursion_orbitLength_eq_of_coin_inl S s₀ H₁ p₁ H₂ p₂ hexc₁ hexc₂ hcard
          y₁ y₂ hy₁_coin hy_phi hy_lbl
      _ = G₂.toricOrbitLength x₂ := G₂.toricOrbitLength_iterate x₂ (t₂ + 1)

/-- On a bridge sum `bridgeJoin S T s₀ p` of a finite simple graph `S` (at fixed attachment vertex
`s₀`) with any `m`-vertex tree `T`, the toric promotion orbit length depends only on `m`, `S`, `s₀`,
the restriction `x.labeling ∘ Sum.inl` of the labeling to `S`, and the active label `x.label`
(relational form). -/
theorem simple_bridge_tree_orbitLength_eq {V_S V_T₁ V_T₂ : Type*}
    [Fintype V_S] [Fintype V_T₁] [Fintype V_T₂]
    (S : SimpleGraph V_S) (s₀ : V_S)
    (T₁ : SimpleGraph V_T₁) (p₁ : V_T₁) (T₂ : SimpleGraph V_T₂) (p₂ : V_T₂)
    [DecidableRel (bridgeJoin S T₁ s₀ p₁).Adj]
    [DecidableRel (bridgeJoin S T₂ s₀ p₂).Adj]
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hcard : Fintype.card V_T₁ = Fintype.card V_T₂)
    (x₁ : ToricState (V_S ⊕ V_T₁)) (x₂ : ToricState (V_S ⊕ V_T₂))
    (hphi : ∀ s : V_S, (x₁.labeling (.inl s)).val = (x₂.labeling (.inl s)).val)
    (hlbl : x₁.label.val = x₂.label.val) :
    (bridgeJoin S T₁ s₀ p₁).toricOrbitLength x₁ =
      (bridgeJoin S T₂ s₀ p₂).toricOrbitLength x₂ :=
  bridge_excursion_orbitLength_eq S s₀ T₁ p₁ T₂ p₂ hT₁.1 hT₂.1
    (fun {_} ↦ hasBridgeExcursion_of_isTree S T₁ s₀ p₁ hT₁)
    (fun {_} ↦ hasBridgeExcursion_of_isTree S T₂ s₀ p₂ hT₂) hcard x₁ x₂ hphi hlbl

/-- Functional-dependence form of `simple_bridge_tree_orbitLength_eq`: there exists a single
function `F` of `(x.labeling ∘ Sum.inl, x.label)` computing the orbit length across all `m`-vertex
trees `T`, attachment vertices `p₀`, and extensions of the labeling to `T`. -/
theorem simple_bridge_tree_orbitLength_dependsOnlyOn {V_S : Type*} [Fintype V_S]
    (S : SimpleGraph V_S) (s₀ : V_S) (m : ℕ) :
    ∃ F : (V_S → Fin (Fintype.card V_S + m)) → Fin (Fintype.card V_S + m) → ℕ,
      ∀ {V_T : Type*} [Fintype V_T] (T : SimpleGraph V_T) (p₀ : V_T)
        [DecidableRel (bridgeJoin S T s₀ p₀).Adj],
        T.IsTree → ∀ (hm : Fintype.card V_T = m) (x : ToricState (V_S ⊕ V_T)),
          (bridgeJoin S T s₀ p₀).toricOrbitLength x =
            F (fun s ↦ finCongr (by rw [Fintype.card_sum, hm]) (x.labeling (.inl s)))
              (finCongr (by rw [Fintype.card_sum, hm]) x.label) := by
  classical
  let Witness (φ : V_S → Fin (Fintype.card V_S + m)) (lbl : Fin (Fintype.card V_S + m)) : Prop :=
    ∃ (T₀ : SimpleGraph (Fin m)) (p₀ : Fin m) (x₀ : ToricState (V_S ⊕ Fin m)),
      T₀.IsTree ∧ (∀ s : V_S, (x₀.labeling (.inl s)).val = (φ s).val) ∧ x₀.label.val = lbl.val
  let F (φ : V_S → Fin (Fintype.card V_S + m)) (lbl : Fin (Fintype.card V_S + m)) : ℕ :=
    if h : Witness φ lbl then
      (bridgeJoin S h.choose s₀ h.choose_spec.choose).toricOrbitLength
        h.choose_spec.choose_spec.choose
    else 0
  refine ⟨F, ?_⟩
  intro V_T _ T p₀ _ hT hm x
  set φ : V_S → Fin (Fintype.card V_S + m) :=
    fun s ↦ finCongr (by rw [Fintype.card_sum, hm]) (x.labeling (.inl s))
  set lbl : Fin (Fintype.card V_S + m) :=
    finCongr (by rw [Fintype.card_sum, hm]) x.label
  let e_T : V_T ≃ Fin m := Fintype.equivFinOfCardEq hm
  let T' : SimpleGraph (Fin m) := T.comap e_T.symm
  let e_iso : T ≃g T' :=
    { toEquiv := e_T
      map_rel_iff' := by intro a b; simp [T'] }
  have hT' : T'.IsTree := e_iso.isTree_iff.mp hT
  let x' : ToricState (V_S ⊕ Fin m) := x.mapEquiv (Equiv.sumCongr (Equiv.refl V_S) e_T)
  have hwit : Witness φ lbl := by
    refine ⟨T', e_T p₀, x', hT', ?_, ?_⟩
    · intro s
      rw [ToricState.mapEquiv_labeling]
      rfl
    · rw [ToricState.mapEquiv_label]
      rfl
  dsimp only [F]
  simp only [hwit, ↓reduceDIte]
  obtain ⟨hT₀, hφ₀, hlbl₀⟩ := hwit.choose_spec.choose_spec.choose_spec
  exact simple_bridge_tree_orbitLength_eq S s₀ T p₀ hwit.choose hwit.choose_spec.choose
    hT hT₀ (by rw [hm, Fintype.card_fin]) x hwit.choose_spec.choose_spec.choose
    (fun s ↦ (hφ₀ s).symm) hlbl₀.symm

/-- On a bridge sum `bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k` of a finite simple graph `S` (at fixed
attachment vertex `s₀`) with an `n`-vertex complete graph, the toric promotion orbit length depends
only on `n`, `S`, `s₀`, the restriction `x.labeling ∘ Sum.inl` of the labeling to `S`, and the
active label `x.label` (relational form). -/
theorem simple_bridge_complete_orbitLength_eq {V_S V_K₁ V_K₂ : Type*}
    [Fintype V_S] [Fintype V_K₁] [Fintype V_K₂]
    (S : SimpleGraph V_S) (s₀ : V_S)
    (k₁ : V_K₁) (k₂ : V_K₂)
    [DecidableRel (bridgeJoin S (⊤ : SimpleGraph V_K₁) s₀ k₁).Adj]
    [DecidableRel (bridgeJoin S (⊤ : SimpleGraph V_K₂) s₀ k₂).Adj]
    (hcard : Fintype.card V_K₁ = Fintype.card V_K₂)
    (x₁ : ToricState (V_S ⊕ V_K₁)) (x₂ : ToricState (V_S ⊕ V_K₂))
    (hphi : ∀ s : V_S, (x₁.labeling (.inl s)).val = (x₂.labeling (.inl s)).val)
    (hlbl : x₁.label.val = x₂.label.val) :
    (bridgeJoin S (⊤ : SimpleGraph V_K₁) s₀ k₁).toricOrbitLength x₁ =
      (bridgeJoin S (⊤ : SimpleGraph V_K₂) s₀ k₂).toricOrbitLength x₂ :=
  bridge_excursion_orbitLength_eq S s₀ (⊤ : SimpleGraph V_K₁) k₁ (⊤ : SimpleGraph V_K₂) k₂
    (connected_top_of_elem k₁) (connected_top_of_elem k₂)
    (fun {_} ↦ hasBridgeExcursion_top S s₀ k₁)
    (fun {_} ↦ hasBridgeExcursion_top S s₀ k₂) hcard x₁ x₂ hphi hlbl

/-- Functional-dependence form of `simple_bridge_complete_orbitLength_eq`: there exists a single
function `F` of `(x.labeling ∘ Sum.inl, x.label)` computing the orbit length across all `n`-vertex
complete graphs, attachment vertices `k₀`, and extensions of the labeling to `V_K`. -/
theorem simple_bridge_complete_orbitLength_dependsOnlyOn {V_S : Type*} [Fintype V_S]
    (S : SimpleGraph V_S) (s₀ : V_S) (n : ℕ) :
    ∃ F : (V_S → Fin (Fintype.card V_S + n)) → Fin (Fintype.card V_S + n) → ℕ,
      ∀ {V_K : Type*} [Fintype V_K] (k₀ : V_K)
        [DecidableRel (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).Adj]
        (hn : Fintype.card V_K = n) (x : ToricState (V_S ⊕ V_K)),
          (bridgeJoin S (⊤ : SimpleGraph V_K) s₀ k₀).toricOrbitLength x =
            F (fun s ↦ finCongr (by rw [Fintype.card_sum, hn]) (x.labeling (.inl s)))
              (finCongr (by rw [Fintype.card_sum, hn]) x.label) := by
  classical
  let Witness (φ : V_S → Fin (Fintype.card V_S + n)) (lbl : Fin (Fintype.card V_S + n)) : Prop :=
    ∃ (k₀ : Fin n) (x₀ : ToricState (V_S ⊕ Fin n)),
      (∀ s : V_S, (x₀.labeling (.inl s)).val = (φ s).val) ∧ x₀.label.val = lbl.val
  let F (φ : V_S → Fin (Fintype.card V_S + n)) (lbl : Fin (Fintype.card V_S + n)) : ℕ :=
    if h : Witness φ lbl then
      (bridgeJoin S (⊤ : SimpleGraph (Fin n)) s₀ h.choose).toricOrbitLength h.choose_spec.choose
    else 0
  refine ⟨F, ?_⟩
  intro V_K _ k₀ _ hn x
  set φ : V_S → Fin (Fintype.card V_S + n) :=
    fun s ↦ finCongr (by rw [Fintype.card_sum, hn]) (x.labeling (.inl s))
  set lbl : Fin (Fintype.card V_S + n) :=
    finCongr (by rw [Fintype.card_sum, hn]) x.label
  let e_K : V_K ≃ Fin n := Fintype.equivFinOfCardEq hn
  let x' : ToricState (V_S ⊕ Fin n) := x.mapEquiv (Equiv.sumCongr (Equiv.refl V_S) e_K)
  have hwit : Witness φ lbl := by
    refine ⟨e_K k₀, x', ?_, ?_⟩
    · intro s
      rw [ToricState.mapEquiv_labeling]
      rfl
    · rw [ToricState.mapEquiv_label]
      rfl
  dsimp only [F]
  simp only [hwit, ↓reduceDIte]
  obtain ⟨hφ₀, hlbl₀⟩ := hwit.choose_spec.choose_spec
  exact simple_bridge_complete_orbitLength_eq S s₀ k₀ hwit.choose
    (by rw [hn, Fintype.card_fin]) x hwit.choose_spec.choose
    (fun s ↦ (hφ₀ s).symm) hlbl₀.symm

end SimpleBridgeIndependence

end Papers.arxiv_2512_00692
