module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.SearchApplicationsArbEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Minimum-Weight Spanning Arborescence Search in `CLP` and `CL`

Proves semantic correctness of the logspace-uniform `TC¹` circuits `arbCircuitUniform cW` and
`arbOutCircuitUniform cW` (`arbWeightedDecision_mem_UniformTC1`,
`arbOutWeightedDecision_mem_UniformTC1`), and combines `UniformTC1_subset_CLP` with
`minWeightSearch_CLPSearch_of_fixedCard` to establish Corollary `cor:srchalgos` (Part 3) of
`search.tex`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity Polynomial Matrix

section ArbCircuitEval

private theorem encWeightedDigraph_length (cW : ℕ) (inst : WeightedDigraphInst cW) :
    (encWeightedDigraph cW inst).length = arbInstLen cW inst.V :=
  length_encWeightedDigraphFun cW inst

private theorem encWeightedQuery_arb_length (cW : ℕ)
    (q : WeightedQuery (WeightedDigraphInst cW) (encWeightedDigraph cW)
      (arbMFn cW) (arbBFn cW) (arbBFn cW)) :
    (encWeightedQuery (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
      (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) q).length =
    arbQueryLen cW q.inst.V := by
  change (encWeightedQueryFun _ _ _ _ q).length = _
  rw [length_encWeightedQueryFun]
  dsimp only [arbQueryLen_eq, arbBFn_eq, arbMFn_eq, arbBInFn_eq]
  rw [arbVFn_enc_eq, encWeightedDigraph_length]

private theorem arbL5_eval_eq (cW L : ℕ) (x : Fin (arbWtot cW L) → Bool)
    (r : Fin (arbWtot cW L)) (hr : r.val < arbPBWL cW L) :
    ((arbL5Uniform cW).block L).eval x r =
      (parBerkBlock (arbBL cW L + 1) (arbPmaxL cW L) (arbSL cW L) (arbDL cW L)).eval
        (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt (arbPBWL_le_arbWtot cW L)⟩) ⟨r.val, hr⟩ := by
  have h1 := LayeredBlock.eval_padRight
    ((parBerkUniform (fun L => arbBL cW L + 1) (arbPmaxL cW) (arbSL cW) (arbDL cW)
      (budget_natSucc (budget_arbBL cW)) (budget_arbPmaxL cW) (budget_arbSL cW) (budget_arbDL cW)
      (arbBerkLog_inO_encNat cW)).block L) (arbPBWL_le_arbWtot cW L) x r
  change ((parBerkUniform (fun L => arbBL cW L + 1) (arbPmaxL cW) (arbSL cW) (arbDL cW)
      (budget_natSucc (budget_arbBL cW)) (budget_arbPmaxL cW) (budget_arbSL cW) (budget_arbDL cW)
      (arbBerkLog_inO_encNat cW)).block L |>.padRight (arbPBWL_le_arbWtot cW L)).eval x r = _
  have hr' : r.val < parBerkWidth (arbBL cW L + 1) (arbPmaxL cW L) (arbSL cW L) (arbDL cW L) := hr
  rw [h1, dite_eq_left hr', parBerkUniform_eval]

private theorem arbPolyMat_det_congr {p V₁ V₂ : ℕ} (hV : V₁ = V₂)
    (adj₁ : Fin V₁ → Fin V₁ → Bool) (adj₂ : Fin V₂ → Fin V₂ → Bool)
    (w₁ : Fin (V₁ * V₁) → ℕ) (w₂ : Fin (V₂ * V₂) → ℕ) (r₁ : Fin V₁) (r₂ : Fin V₂)
    (hadj : ∀ u v : Fin V₁, adj₁ u v = adj₂ ⟨u.val, by omega⟩ ⟨v.val, by omega⟩)
    (hw : ∀ e : Fin (V₁ * V₁), w₁ e = w₂ ⟨e.val, by subst hV; exact e.isLt⟩)
    (hr : r₁.val = r₂.val) :
    (arbPolyMat (ZMod p) adj₁ w₁ r₁).det = (arbPolyMat (ZMod p) adj₂ w₂ r₂).det := by
  subst hV
  have h1 : adj₁ = adj₂ := funext fun u => funext fun v => hadj u v
  have h2 : w₁ = w₂ := funext fun e => hw e
  have h3 : r₁ = r₂ := Fin.ext hr
  subst h1; subst h2; subst h3; rfl

theorem arbCircuitUniform_eval (cW : ℕ) (w : List Bool) :
    let L := w.length
    let A := WeightedDecisionOracle (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
      (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) (ArbRel cW)
    (((arbCircuitUniform cW).block L).toCircuit L ⟨0, arbWtot_pos cW L⟩).eval
        (fun i => w[i.val]'i.isLt) = true ↔ w ∈ A := by
  classical
  intro L A
  rw [LayeredBlock.eval_toCircuit]
  let W := arbWtot cW w.length
  let V := arbVL cW w.length
  let s := arbSL cW w.length
  let bW := arbBWL cW w.length
  let B := arbBL cW w.length
  let D := arbDL cW w.length
  let Pmax := arbPmaxL cW w.length
  let P2 := arbP2L cW w.length
  let copyW := arbCopyWL cW w.length
  set x0 : Fin W → Bool := fun r => if h : r.val < w.length then w[r.val]'h else false
  set xLit := ((litExpandUniform (arbWtot cW) (budget_arbWtot cW)).block w.length).eval x0
  set x1 := ((arbL1Uniform cW).block w.length).eval xLit
  set x2 := ((arbL2Uniform cW).block w.length).eval x1
  set x3 := ((arbL3Uniform cW).block w.length).eval x2
  set x4 := ((arbL4Uniform cW).block w.length).eval x3
  set x5 := ((arbL5Uniform cW).block w.length).eval x4
  set x6 := ((arbL6Uniform cW).block w.length).eval x5
  have hchain : ((arbCircuitUniform cW).block w.length).eval x0 ⟨0, arbWtot_pos cW w.length⟩ =
      ((arbL7Uniform cW).block w.length).eval x6 ⟨0, arbWtot_pos cW w.length⟩ := by
    rw [arbCircuitUniform_block]
    simp only [LayeredBlock.eval_seq]; rfl
  change ((arbCircuitUniform cW).block w.length).eval x0 ⟨0, arbWtot_pos cW w.length⟩ = true ↔ w ∈ A
  rw [hchain]
  -- Evaluate Layer 7 wire 0.
  change xor false (decide (1 ≤
    ∑ src : Fin W, arbL7WW cW w.length 0 src.val * (x6 src).toNat)) = true ↔ w ∈ A
  rw [Bool.false_xor, decide_eq_true_eq]
  have hmem_iff : w ∈ A ↔
      ∃ q : WeightedQuery (WeightedDigraphInst cW) (encWeightedDigraph cW)
        (arbMFn cW) (arbBFn cW) (arbBFn cW),
      encWeightedQuery (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
        (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) q = w ∧
      q ∈ WeightedDecisionLang (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
        (ArbRel cW) := by
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, rfl, hq⟩
    · rintro ⟨q, rfl, hq⟩; exact ⟨q, hq, rfl⟩
  by_cases hL : w.length = arbQueryLen cW V
  · by_cases hV : 1 ≤ V
    · have hqV_of : ∀ q : WeightedQuery (WeightedDigraphInst cW) (encWeightedDigraph cW)
          (arbMFn cW) (arbBFn cW) (arbBFn cW),
          encWeightedQuery (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
            (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) q = w →
          q.inst.V = V := fun q hq => by
        have hlen := congrArg List.length hq
        rw [encWeightedQuery_arb_length, hL, ← arbQLen0_of_pos cW q.inst.hV,
          ← arbQLen0_of_pos cW hV] at hlen
        exact (arbQLen0_strictMono cW).injective hlen
      obtain ⟨hL2_thr, hL2_root, _, _, _, _⟩ := arbL2_eval cW w hV hL
      obtain ⟨hL4_carry, hL4_mat⟩ := arbL4_eval cW w hV hL
      have hW6 : arbL6End cW w.length ≤ W := (arbWtot_bounds cW w.length).2.2.2.2.2
      have hPB : arbPBWL cW w.length ≤ W := (arbWtot_bounds cW w.length).2.2.2.2.1
      have hBpos : 0 < B := arbBL_pos cW w.length
      have hD1 : D + 1 = B := arbDL_add_one cW w.length
      have hP2pos : 0 < P2 := by dsimp only [P2]; dsimp only [arbP2L_eq]; omega
      have huv_lt : ∀ u v : Fin V, V + (u.val * V + v.val) < w.length := fun u v => by
        have h1 := Nat.mul_le_mul_right V u.isLt; rw [Nat.succ_mul] at h1
        have hv : v.val < V := v.isLt
        rw [hL]; dsimp only [V] at h1 hv ⊢; dsimp only [arbQueryLen_eq, arbInstLen_eq]; omega
      -- Layer 5 preserves carry `[0, B + 1)`.
      have hx5_carry : ∀ (i : Fin (B + 1)) (hi : i.val < W),
          x5 ⟨i.val, hi⟩ = x2 ⟨i.val, hi⟩ := fun i hi => by
        have hi_pb : i.val < arbPBWL cW w.length := by
          dsimp only [B]; dsimp only [arbPBWL_eq, parBerkWidth_eq]; omega
        rw [show x5 = ((arbL5Uniform cW).block w.length).eval x4 from rfl,
          arbL5_eval_eq cW w.length x4 ⟨i.val, hi⟩ hi_pb, parBerkBlock_eval_carry _ i]
        exact hL4_carry i hi
      have hB_lt_W : B < W := by
        have hB_pb : B < arbPBWL cW w.length := by
          dsimp only [B]; dsimp only [arbPBWL_eq, parBerkWidth_eq]; omega
        exact lt_of_lt_of_le hB_pb hPB
      let rSum := ∑ r : Fin V,
        (w[r.val]'(by rw [hL]; dsimp only [arbQueryLen_eq, arbInstLen_eq]; omega)).toNat
      have hx5_B : x5 ⟨B, hB_lt_W⟩ = decide (rSum = 1) :=
        (hx5_carry ⟨B, Nat.lt_succ_self B⟩ hB_lt_W).trans (hL2_root hB_lt_W)
      have hx6_0 : x6 ⟨0, arbWtot_pos cW w.length⟩ = decide (rSum = 1) := by
        change xor false (decide (arbL6Th cW w.length 0 ≤
          ∑ src : Fin W, arbL6WW cW w.length 0 src.val * (x5 src).toNat)) = _
        have hth : arbL6Th cW w.length 0 = 1 := by dsimp only [arbL6Th_eq]; simp
        have hww : ∀ src : Fin W, arbL6WW cW w.length 0 src.val = if src.val = B then 1 else 0 :=
          fun src => by dsimp only [arbL6WW_eq]; simp [B]
        rw [Bool.false_xor, hth]; simp_rw [hww]
        rw [sum_eq_single_nat ⟨B, hB_lt_W⟩ x5, hx5_B]
        cases decide (rSum = 1) <;> rfl
      by_cases hV1 : V = 1
      · -- Case `V = 1`.
        have hww7 : ∀ src : Fin W, arbL7WW cW w.length 0 src.val =
            if src.val = 0 then 1 else 0 := fun src => by
          dsimp only [arbL7WW_eq]
          rw [ite_eq_left ⟨rfl, hL⟩, ite_eq_left hV1]
        simp_rw [hww7]
        rw [sum_eq_single_nat ⟨0, arbWtot_pos cW w.length⟩ x6, hx6_0]
        have hdec_iff : (1 ≤ (decide (rSum = 1)).toNat) ↔ rSum = 1 := by
          by_cases h : rSum = 1 <;> simp [h]
        rw [hdec_iff, hmem_iff]
        constructor
        · intro hr1
          obtain ⟨q, hq⟩ := (decodeWeightedDigraphQuery cW w).mpr ⟨hV, hL, hr1⟩
          refine ⟨q, hq, ?_⟩
          have hqV : q.inst.V = 1 := (hqV_of q hq).trans hV1
          have hdet1 := arbPolyMat_det_coeff_eq_count q.inst.hV ℤ q.inst.adj
            (fun e => q.weights ⟨e.val, by
              dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq]; exact e.isLt⟩) q.inst.root 0
          have hcard1 : (Finset.univ.filter fun y : Fin (q.inst.V * q.inst.V) → Bool =>
              digraphOfArcMask q.inst.V y ≤ q.inst.digraph ∧
              (digraphOfArcMask q.inst.V y).IsInArborescence q.inst.root ∧
              subsetWeight (fun e => q.weights ⟨e.val, by
                dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq]; exact e.isLt⟩) y = 0).card = 1 := by
            have hd0 : ((arbPolyMat ℤ q.inst.adj (fun e => q.weights ⟨e.val, by
                dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq]
                exact e.isLt⟩) q.inst.root).det).coeff 0 =
                  1 := by
              have hsub0 : q.inst.V - 1 = 0 := by omega
              have hdet_eq : (arbPolyMat ℤ q.inst.adj (fun e => q.weights ⟨e.val, by
                  dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq]; exact e.isLt⟩) q.inst.root).det =
                    1 := by
                let _ : IsEmpty (Fin (q.inst.V - 1)) := by rw [hsub0]; exact inferInstance
                exact Matrix.det_isEmpty
              rw [hdet_eq]; simp
            rw [hd0] at hdet1
            have hfc : (Finset.univ.filter fun y : Fin (q.inst.V * q.inst.V) → Bool =>
                digraphOfArcMask q.inst.V y ≤ q.inst.digraph ∧
                (digraphOfArcMask q.inst.V y).IsInArborescence q.inst.root ∧
                subsetWeight (fun e => q.weights ⟨e.val, by
                  dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq]; exact e.isLt⟩) y = 0) =
                (@Finset.filter _ (fun y : Fin (q.inst.V * q.inst.V) → Bool =>
                  digraphOfArcMask q.inst.V y ≤ ({ Adj := fun u v => q.inst.adj u v = true } :
                    Digraph (Fin q.inst.V)) ∧
                  (digraphOfArcMask q.inst.V y).IsInArborescence q.inst.root ∧
                  subsetWeight (fun e => q.weights ⟨e.val, by
                    dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq]; exact e.isLt⟩) y = 0)
                  (fun _ => Classical.propDecidable _) Finset.univ) :=
              @Finset.filter_congr_decidable _ Finset.univ _ _ (fun _ => Classical.propDecidable _)
            rw [hfc]
            exact Int.ofNat.inj hdet1.symm
          obtain ⟨y, hy⟩ := Finset.card_pos.mp (hcard1 ▸ Nat.zero_lt_one)
          obtain ⟨_, hle, harb, hw0⟩ := Finset.mem_filter.mp hy
          have hM : arbMFn cW (encWeightedDigraph cW q.inst).length = q.inst.V * q.inst.V := by
            dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq]
          let y' : Fin (arbMFn cW (encWeightedDigraph cW q.inst).length) → Bool :=
            fun e => y ⟨e.val, by omega⟩
          refine ⟨y', ⟨y, ?_, hle, harb⟩, ?_⟩
          · refine List.ext_getElem (by simp [hM]) fun i hi _ => by simp [y']
          · have hweq : subsetWeight q.weights y' =
                subsetWeight (fun e => q.weights ⟨e.val, by omega⟩) y := by
              dsimp only [subsetWeight_eq]
              refine Finset.sum_nbij (fun e => ⟨e.val, by omega⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                (fun _ _ => rfl)
            rw [hweq, hw0]; exact Nat.zero_le _
        · rintro ⟨q, hq, _⟩
          exact ((decodeWeightedDigraphQuery cW w).mp ⟨q, hq⟩).2.2
      · -- Case `2 ≤ V`.
        have hV2 : 2 ≤ V := by omega
        have hspos : 0 < s := by dsimp only [s]; dsimp only [arbSL_eq]; omega
        have hww7 : ∀ src : Fin W, arbL7WW cW w.length 0 src.val =
            if 1 ≤ src.val ∧ src.val < arbL6End cW w.length then 1 else 0 := fun src => by
          dsimp only [arbL7WW_eq]
          rw [ite_eq_left ⟨rfl, hL⟩, ite_eq_right hV1, ite_eq_left hV2]
        simp_rw [hww7]
        rw [sum_ite_one_eq_card, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
        have hout_lt_PB : ∀ p d c, p ≤ Pmax → d < B → c < p →
            B + 1 + p * copyW + berkDetOutWire p s D d c < arbPBWL cW w.length :=
          fun p d c hp_le hd_lt hcp => by
            have hw_lt := berkDetOutWire_lt_width (p := p) (s := s) (D := D)
              (d := d) (c := c) (hD1.symm ▸ hd_lt) hcp
            have hle := berkDetWidth_mono_p (s := s) (D := D)
              (hp_le.trans (le_max_left Pmax 2))
            have hmul := LayeredBlock.mul_add_lt_mul (K := Pmax + 1) (W := copyW)
              (Nat.lt_succ_of_le hp_le) (lt_of_lt_of_le hw_lt hle)
            dsimp only [B, Pmax, copyW] at hmul ⊢
            dsimp only [arbPBWL_eq, parBerkWidth_eq]; dsimp only [arbCopyWL_eq] at hmul ⊢; omega
        -- Evaluate `x6 src` cleanly for any `src` with `1 ≤ src.val < L6End`.
        have hx6_eval : ∀ (src : Fin W) (h1 : 1 ≤ src.val) (hhi : src.val < arbL6End cW w.length),
            let rel := src.val - 1
            let c := rel % P2
            let d := (rel / P2) % B
            let p := (rel / P2) / B
            x6 src = true ↔
              ∃ (hp_le : p ≤ Pmax) (hp : p.Prime) (hc0 : 0 < c) (hcp : c < p),
                rSum = 1 ∧ d ≤ readWordNat w (arbOffTL cW w.length) bW ∧
                x5 ⟨B + 1 + p * copyW + berkDetOutWire p s D d c,
                  lt_of_lt_of_le (hout_lt_PB p d c hp_le (Nat.mod_lt _ hBpos) hcp) hPB⟩ =
                  true := by
          intro src h1 hhi rel c d p
          have hne0 : src.val ≠ 0 := by omega
          have hp_le : p ≤ Pmax := by
            have hrel_lt : rel < (Pmax + 1) * B * P2 := by
              dsimp only [rel, Pmax, B, P2]; dsimp only [arbL6End_eq] at hhi; omega
            have hq1_lt : rel / P2 < (Pmax + 1) * B :=
              Nat.div_lt_of_lt_mul (mul_comm _ P2 ▸ hrel_lt)
            have hp_lt : (rel / P2) / B < Pmax + 1 :=
              Nat.div_lt_of_lt_mul (mul_comm _ B ▸ hq1_lt)
            omega
          change xor false (decide (arbL6Th cW w.length src.val ≤
            ∑ s' : Fin W, arbL6WW cW w.length src.val s'.val * (x5 s').toNat)) = true ↔ _
          rw [Bool.false_xor, decide_eq_true_eq]
          by_cases hcond : p.Prime ∧ 0 < c ∧ c < p
          · obtain ⟨hp, hc0, hcp⟩ := hcond
            have hth : arbL6Th cW w.length src.val = 3 := by
              dsimp only [arbL6Th_eq]; dsimp only [V, B, P2, rel, c, p] at hV2 hp hc0 hcp ⊢
              simp [hne0, hhi, hV2, hp, hc0, hcp]
            let outW := B + 1 + p * copyW + berkDetOutWire p s D d c
            have hd_lt_B : d < B := Nat.mod_lt _ hBpos
            have hout_W : outW < W :=
              lt_of_lt_of_le (hout_lt_PB p d c hp_le hd_lt_B hcp) hPB
            have hww : ∀ s' : Fin W, arbL6WW cW w.length src.val s'.val =
                if s'.val = B ∨ s'.val = d ∨ s'.val = outW then 1 else 0 := fun s' => by
              dsimp only [arbL6WW_eq]
              dsimp only [V, s, B, D, P2, copyW, rel, c, d, p, outW] at hV2 hp hc0 hcp ⊢
              simp [hne0, hhi, hV2, hp, hc0, hcp]
            rw [hth]; simp_rw [hww]
            have hx2_d : x2 ⟨d, lt_trans hd_lt_B hB_lt_W⟩ =
                decide (d ≤ readWordNat w (arbOffTL cW w.length) bW) :=
              hL2_thr ⟨d, hd_lt_B⟩ (lt_trans hd_lt_B hB_lt_W)
            rw [sum_three_distinct_nat (s1 := ⟨B, hB_lt_W⟩) (s2 := ⟨d, lt_trans hd_lt_B hB_lt_W⟩)
              (s3 := ⟨outW, hout_W⟩) (by dsimp only; omega)
              (by dsimp only [outW]; omega) (by dsimp only [outW]; omega) x5,
              hx5_B, hx5_carry ⟨d, Nat.lt_succ_of_lt hd_lt_B⟩ (lt_trans hd_lt_B hB_lt_W), hx2_d]
            constructor
            · intro h3
              have hle1 : ∀ b : Bool, b.toNat ≤ 1 := fun b => by cases b <;> decide
              have h1' : (decide (rSum = 1)).toNat = 1 := by
                have := hle1 (decide (rSum = 1))
                have := hle1 (decide (d ≤ readWordNat w (arbOffTL cW w.length) bW))
                have := hle1 (x5 ⟨outW, hout_W⟩); omega
              have h2' : (decide (d ≤ readWordNat w (arbOffTL cW w.length) bW)).toNat = 1 := by
                have := hle1 (decide (rSum = 1))
                have := hle1 (decide (d ≤ readWordNat w (arbOffTL cW w.length) bW))
                have := hle1 (x5 ⟨outW, hout_W⟩); omega
              have h3' : (x5 ⟨outW, hout_W⟩).toNat = 1 := by
                have := hle1 (decide (rSum = 1))
                have := hle1 (decide (d ≤ readWordNat w (arbOffTL cW w.length) bW))
                have := hle1 (x5 ⟨outW, hout_W⟩); omega
              exact ⟨hp_le, hp, hc0, hcp, of_decide_eq_true (Bool.toNat_eq_one.mp h1'),
                of_decide_eq_true (Bool.toNat_eq_one.mp h2'), Bool.toNat_eq_one.mp h3'⟩
            · rintro ⟨_, _, _, _, hr1, hdle, hx5t⟩
              rw [hx5t]; simp only [hr1, hdle, decide_true, Bool.toNat_true]; omega
          · have hth : arbL6Th cW w.length src.val = 1 := by
              dsimp only [arbL6Th_eq]; dsimp only [V, B, P2, rel, c, p] at hV2 hcond ⊢
              simp [hne0, hhi, hV2, hcond]
            have hww : ∀ s' : Fin W, arbL6WW cW w.length src.val s'.val = 0 := fun s' => by
              dsimp only [arbL6WW_eq]; dsimp only [V, B, P2, rel, c, p] at hV2 hcond ⊢
              simp [hne0, hhi, hV2, hcond]
            rw [hth]; simp_rw [hww]; simp only [zero_mul, Finset.sum_const_zero]
            have h01 : ¬ (1 : ℕ) ≤ 0 := by omega
            simp only [h01, false_iff, not_exists]
            intro _ hp hc0 hcp _; exact hcond ⟨hp, hc0, hcp⟩
        -- Bridge `∃ src` to `w ∈ A`.
        have hbridge : (∃ src : Fin W,
              (1 ≤ src.val ∧ src.val < arbL6End cW w.length) ∧ x6 src = true) ↔
            ∃ (hr1 : rSum = 1),
              let q := ((decodeWeightedDigraphQuery cW w).mpr ⟨hV, hL, hr1⟩).choose
              ∃ p ≤ Pmax, p.Prime ∧ ∃ d ≤ q.threshold,
                (((-1 : (ZMod p)[X]) ^ (V - 1) * (arbPolyMat (ZMod p) q.inst.adj
                  (fun e => q.weights ⟨e.val, by
                    have hqV := hqV_of q ((decodeWeightedDigraphQuery cW w).mpr
                      ⟨hV, hL, hr1⟩).choose_spec
                    dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq]; exact e.isLt⟩)
                  q.inst.root).det).coeff d).val ≠ 0 := by
          have hq_rel : ∀ (hr1 : rSum = 1),
              let q := ((decodeWeightedDigraphQuery cW w).mpr ⟨hV, hL, hr1⟩).choose
              ∃ (hqV : q.inst.V = V),
                (∀ r : Fin V,
                  w[r.val]'(by
                    have hr := r.isLt; rw [hL]; dsimp only [arbQueryLen_eq, arbInstLen_eq]; omega)
                    = true ↔
                  r = ⟨q.inst.root.val, lt_of_lt_of_eq q.inst.root.isLt hqV⟩) ∧
                (∀ u v : Fin V,
                  w[V + (u.val * V + v.val)]'(by
                    have h1 := Nat.mul_le_mul_right V u.isLt; rw [Nat.succ_mul] at h1
                    have hv := v.isLt
                    rw [hL]; dsimp only [arbQueryLen_eq, arbInstLen_eq]; omega) =
                  q.inst.adj ⟨u.val, lt_of_lt_of_eq u.isLt hqV.symm⟩
                    ⟨v.val, lt_of_lt_of_eq v.isLt hqV.symm⟩) ∧
                (∀ e : Fin (V * V), readWordNat w (arbNInstL cW w.length + e.val * bW) bW =
                  q.weights ⟨e.val, by
                    have hM : arbMFn cW (encWeightedDigraph cW q.inst).length = V * V := by
                      dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq, hqV_of q
                        ((decodeWeightedDigraphQuery cW w).mpr ⟨hV, hL, hr1⟩).choose_spec]
                    omega⟩) ∧
                readWordNat w (arbOffTL cW w.length) bW = q.threshold := by
            intro hr1 q
            have hq : encWeightedQuery (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
                (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) q = w :=
              ((decodeWeightedDigraphQuery cW w).mpr ⟨hV, hL, hr1⟩).choose_spec
            have hqV : q.inst.V = V := hqV_of q hq
            have hinstL : (encWeightedDigraph cW q.inst).length = arbNInstL cW w.length := by
              rw [encWeightedDigraph_length, hqV]; rfl
            have hM : arbMFn cW (encWeightedDigraph cW q.inst).length = V * V := by
              dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq, hqV]
            have hBq : arbBFn cW (encWeightedDigraph cW q.inst).length = bW := by
              dsimp only [arbBFn_eq, arbMFn_eq, arbBInFn_eq]; rw [arbVFn_enc_eq, hqV]; rfl
            refine ⟨hqV, ?_, ?_, ?_, ?_⟩
            · intro r
              have hlt : r.val < w.length := by
                have hr := r.isLt; rw [hL]; dsimp only [arbQueryLen_eq, arbInstLen_eq]; omega
              have hg := congrArg (fun l : List Bool => l[r.val]?) hq
              rw [List.getElem?_eq_getElem hlt] at hg
              change (encWeightedQueryFun _ _ _ _ q)[r.val]? = _ at hg
              rw [getElem?_encWeightedQueryFun] at hg
              have hltI' : r.val < (encWeightedDigraph cW q.inst).length := by
                rw [hinstL]; dsimp only [V] at r; dsimp only [arbNInstL_eq, arbInstLen_eq]; omega
              simp only [hltI', ↓reduceDIte] at hg
              have hg2 := List.getElem?_eq_getElem hltI'
              change (encWeightedDigraphFun cW q.inst)[r.val]? = _ at hg2
              rw [getElem?_encWeightedDigraphFun] at hg2
              have hrq : r.val < q.inst.V := by omega
              simp only [hrq, ↓reduceDIte, Option.some.injEq] at hg2
              rw [Option.some.injEq] at hg
              rw [← hg, ← hg2]
              simp [Fin.ext_iff]
            · intro u v
              set pos := V + (u.val * V + v.val)
              have he_lt : u.val * V + v.val < V * V := by
                have h1 := Nat.mul_le_mul_right V u.isLt; rw [Nat.succ_mul] at h1; omega
              have hltI : pos < arbNInstL cW w.length := by
                dsimp only [pos, V] at he_lt ⊢; dsimp only [arbNInstL_eq, arbInstLen_eq]; omega
              have hltW : pos < w.length := by
                rw [hL]; dsimp only [pos, V] at he_lt ⊢
                dsimp only [arbQueryLen_eq, arbInstLen_eq]; omega
              have hg := congrArg (fun l : List Bool => l[pos]?) hq
              rw [List.getElem?_eq_getElem hltW] at hg
              change (encWeightedQueryFun _ _ _ _ q)[pos]? = _ at hg
              rw [getElem?_encWeightedQueryFun] at hg
              have hltI' : pos < (encWeightedDigraph cW q.inst).length := by rwa [hinstL]
              simp only [hltI', ↓reduceDIte] at hg
              have hg2 := List.getElem?_eq_getElem hltI'
              change (encWeightedDigraphFun cW q.inst)[pos]? = _ at hg2
              rw [getElem?_encWeightedDigraphFun] at hg2
              have hge1 : ¬ pos < q.inst.V := by omega
              have hlt2 : pos < q.inst.V + q.inst.V * q.inst.V := by rw [hqV]; omega
              simp only [hge1, hlt2, ↓reduceDIte, Option.some.injEq] at hg2
              rw [Option.some.injEq] at hg
              rw [← hg, ← hg2]
              have hsub : pos - q.inst.V = u.val * V + v.val := by rw [hqV]; omega
              have hd : (u.val * V + v.val) / q.inst.V = u.val := by
                rw [hqV, mul_comm u.val V, Nat.mul_add_div hV, Nat.div_eq_of_lt v.isLt, add_zero]
              have hm : (u.val * V + v.val) % q.inst.V = v.val := by
                rw [hqV, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]
              congr 1 <;> exact Fin.ext (by simp [hsub, hd, hm])
            · intro e
              have hqlt : q.weights ⟨e.val, by omega⟩ < 2 ^ bW := by
                rw [← hBq]; exact q.weights_lt _
              refine (nat_eq_iff_testBit_lt (readWordNat_lt w _ bW) hqlt).mpr fun bit hbit => ?_
              have hoff_le : arbNInstL cW w.length + e.val * bW + bW ≤ w.length := by
                have h1 := Nat.mul_le_mul_right bW e.isLt; rw [Nat.succ_mul] at h1
                have hL' : w.length = arbNInstL cW w.length + V * V * bW + bW := hL
                omega
              rw [testBit_readWordNat w _ bW bit hbit hoff_le]
              set pos := arbNInstL cW w.length + e.val * bW + bit
              have hltW : pos < w.length := by omega
              have hg := congrArg (fun l : List Bool => l[pos]?) hq
              rw [List.getElem?_eq_getElem hltW] at hg
              change (encWeightedQueryFun _ _ _ _ q)[pos]? = _ at hg
              rw [getElem?_encWeightedQueryFun] at hg
              have hge1 : ¬ pos < (encWeightedDigraph cW q.inst).length := by rw [hinstL]; omega
              have hlt2 : pos < (encWeightedDigraph cW q.inst).length +
                  arbMFn cW (encWeightedDigraph cW q.inst).length *
                  arbBFn cW (encWeightedDigraph cW q.inst).length := by
                rw [hM, hBq, hinstL]
                have h1 := Nat.mul_le_mul_right bW e.isLt; rw [Nat.succ_mul] at h1; omega
              have hb0 : 0 < arbBFn cW (encWeightedDigraph cW q.inst).length := by
                rw [hBq]; have := arbBWL_ge_three cW w.length; omega
              simp only [hge1, hlt2, hb0, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hg
              rw [← hg]
              have hsub : pos - (encWeightedDigraph cW q.inst).length = e.val * bW + bit := by
                rw [hinstL]; omega
              have hb0' : 0 < bW := hBq ▸ hb0
              have hd : (e.val * bW + bit) / bW = e.val := by
                rw [mul_comm e.val bW, Nat.mul_add_div hb0', Nat.div_eq_of_lt hbit, add_zero]
              have hm : (e.val * bW + bit) % bW = bit := by
                rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hbit]
              simp only [hsub, hBq, hd, hm]
            · have hqlt : q.threshold < 2 ^ bW := by rw [← hBq]; exact q.threshold_lt
              refine (nat_eq_iff_testBit_lt (readWordNat_lt w _ bW) hqlt).mpr fun bit hbit => ?_
              have hoff_le : arbOffTL cW w.length + bW ≤ w.length := by
                have hL' : w.length = arbOffTL cW w.length + bW := hL
                omega
              rw [testBit_readWordNat w _ bW bit hbit hoff_le]
              set pos := arbOffTL cW w.length + bit
              have hltW : pos < w.length := by omega
              have hg := congrArg (fun l : List Bool => l[pos]?) hq
              rw [List.getElem?_eq_getElem hltW] at hg
              change (encWeightedQueryFun _ _ _ _ q)[pos]? = _ at hg
              rw [getElem?_encWeightedQueryFun] at hg
              have hge1 : ¬ pos < (encWeightedDigraph cW q.inst).length := by
                rw [hinstL]; unfold pos; dsimp only [arbOffTL_eq]; omega
              have hge2 : ¬ pos < (encWeightedDigraph cW q.inst).length +
                  arbMFn cW (encWeightedDigraph cW q.inst).length *
                  arbBFn cW (encWeightedDigraph cW q.inst).length := by
                rw [hM, hBq, hinstL]; unfold pos; dsimp only [arbOffTL_eq]; dsimp only [V,
                  bW]; omega
              have hlt3 : pos < (encWeightedDigraph cW q.inst).length +
                  arbMFn cW (encWeightedDigraph cW q.inst).length *
                  arbBFn cW (encWeightedDigraph cW q.inst).length +
                  arbBFn cW (encWeightedDigraph cW q.inst).length := by
                rw [hM, hBq, hinstL]; unfold pos; dsimp only [arbOffTL_eq]; dsimp only [V,
                  bW]; omega
              simp only [hge1, hge2, hlt3, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hg
              rw [← hg]
              have hsub : pos - (encWeightedDigraph cW q.inst).length -
                  arbMFn cW (encWeightedDigraph cW q.inst).length *
                  arbBFn cW (encWeightedDigraph cW q.inst).length = bit := by
                rw [hM, hBq, hinstL]; unfold pos; dsimp only [arbOffTL_eq]; dsimp only [V,
                  bW]; omega
              rw [hsub]
          constructor
          · rintro ⟨src, ⟨h1, hhi⟩, hx6⟩
            obtain ⟨hp_le, hp, hc0, hcp, hr1, hdle, hx5t⟩ := (hx6_eval src h1 hhi).mp hx6
            refine ⟨hr1, ?_⟩
            obtain ⟨hqV, hr0, hadj, hW, hthr⟩ := hq_rel hr1
            let q := ((decodeWeightedDigraphQuery cW w).mpr ⟨hV, hL, hr1⟩).choose
            let d := ((src.val - 1) / P2) % B
            let p := ((src.val - 1) / P2) / B
            let c := (src.val - 1) % P2
            have hd_lt : d < B := Nat.mod_lt _ hBpos
            have hmat := hL4_mat hV2 ⟨q.inst.root.val, lt_of_lt_of_eq q.inst.root.isLt hqV⟩ hr0 p
              hp_le hp
            have hout_pb : B + 1 + p * copyW + berkDetOutWire p s D d c < arbPBWL cW w.length :=
              hout_lt_PB p d c hp_le hd_lt hcp
            have hx5_ev : x5 ⟨B + 1 + p * copyW + berkDetOutWire p s D d c,
                lt_of_lt_of_le hout_pb hPB⟩ =
                decide ((((-1 : (ZMod p)[X]) ^ s *
                  (arbPolyMat (ZMod p) (fun u v => w[V + (u.val * V + v.val)]'(huv_lt u v))
                    (fun e => readWordNat w (arbNInstL cW w.length + e.val * bW) bW)
                    ⟨q.inst.root.val, lt_of_lt_of_eq q.inst.root.isLt hqV⟩).det).coeff d).val =
                    c) := by
              rw [show x5 = ((arbL5Uniform cW).block w.length).eval x4 from rfl,
                arbL5_eval_eq cW w.length x4 _ hout_pb]
              exact parBerkBlock_eval hp_le hp hspos _ _ hmat ⟨d, hD1.symm ▸ hd_lt⟩ ⟨c, hcp⟩
            rw [hx5_ev, decide_eq_true_eq] at hx5t
            refine ⟨p, hp_le, hp, d, hthr ▸ hdle, ?_⟩
            have hdet_eq := arbPolyMat_det_congr (p := p) hqV.symm
              (fun u v => w[V + (u.val * V + v.val)]'(huv_lt u v))
              q.inst.adj
              (fun e => readWordNat w (arbNInstL cW w.length + e.val * bW) bW)
              (fun e => q.weights ⟨e.val,
                by dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq]; exact e.isLt⟩)
              ⟨q.inst.root.val, lt_of_lt_of_eq q.inst.root.isLt hqV⟩ q.inst.root
              hadj (fun e => hW e) rfl
            rw [← hdet_eq]
            change ((((-1 : (ZMod p)[X]) ^ s * _).coeff d).val) ≠ 0
            omega
          · rintro ⟨hr1, p, hp_le, hp, d, hd_le, hnz⟩
            obtain ⟨hqV, hr0, hadj, hW, hthr⟩ := hq_rel hr1
            let q := ((decodeWeightedDigraphQuery cW w).mpr ⟨hV, hL, hr1⟩).choose
            have hd_lt : d < B := lt_of_le_of_lt hd_le (by
              have := q.threshold_lt
              have hBq : arbBFn cW (encWeightedDigraph cW q.inst).length = bW := by
                dsimp only [arbBFn_eq, arbMFn_eq, arbBInFn_eq]; rw [arbVFn_enc_eq, hqV]; rfl
              rwa [hBq] at this)
            have _ : Fact p.Prime := ⟨hp⟩
            let c := (((-1 : (ZMod p)[X]) ^ (V - 1) *
              (arbPolyMat (ZMod p) (fun u v => w[V + (u.val * V + v.val)]'(huv_lt u v))
                (fun e => readWordNat w (arbNInstL cW w.length + e.val * bW) bW)
                ⟨q.inst.root.val, lt_of_lt_of_eq q.inst.root.isLt hqV⟩).det).coeff d).val
            have hdet_eq := arbPolyMat_det_congr (p := p) hqV.symm
              (fun u v => w[V + (u.val * V + v.val)]'(huv_lt u v))
              q.inst.adj
              (fun e => readWordNat w (arbNInstL cW w.length + e.val * bW) bW)
              (fun e => q.weights ⟨e.val,
                by dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq]; exact e.isLt⟩)
              ⟨q.inst.root.val, lt_of_lt_of_eq q.inst.root.isLt hqV⟩ q.inst.root
              hadj (fun e => hW e) rfl
            have hc0 : 0 < c := by
              have hc_ne : c ≠ 0 := by dsimp only [c]; rwa [hdet_eq]
              omega
            have hcp : c < p := ZMod.val_lt _
            have hcP2 : c < P2 := lt_of_lt_of_le hcp (hp_le.trans (le_max_left Pmax 2))
            let srcVal := 1 + ((p * B + d) * P2 + c)
            have hsrc_lt : srcVal < arbL6End cW w.length := by
              dsimp only [srcVal]; dsimp only [arbL6End_eq]
              have h1 : p * B + d + 1 ≤ (Pmax + 1) * B :=
                calc p * B + d + 1 ≤ p * B + B := by omega
                  _ = (p + 1) * B := (Nat.succ_mul p B).symm
                  _ ≤ (Pmax + 1) * B := Nat.mul_le_mul_right B (Nat.succ_le_succ hp_le)
              have h2 := Nat.mul_le_mul_right P2 h1; rw [Nat.add_mul, one_mul] at h2
              dsimp only [Pmax, B, P2] at h2 hcP2 ⊢; omega
            have hsrc_W : srcVal < W := lt_of_lt_of_le hsrc_lt hW6
            refine ⟨⟨srcVal, hsrc_W⟩, ⟨by dsimp only [srcVal]; omega, hsrc_lt⟩, ?_⟩
            refine (hx6_eval ⟨srcVal, hsrc_W⟩ (by dsimp only [srcVal]; omega) hsrc_lt).mpr ?_
            have hsub : srcVal - 1 = (p * B + d) * P2 + c := by dsimp only [srcVal]; omega
            have hmodP2 : (srcVal - 1) % P2 = c := by
              rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcP2]
            have hdivP2 : (srcVal - 1) / P2 = p * B + d := by
              rw [hsub, mul_comm _ P2, Nat.mul_add_div hP2pos, Nat.div_eq_of_lt hcP2, add_zero]
            have hmodB' : ((srcVal - 1) / P2) % B = d := by
              rw [hdivP2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd_lt]
            have hdivB' : ((srcVal - 1) / P2) / B = p := by
              rw [hdivP2, mul_comm p B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hd_lt, add_zero]
            simp only [hmodP2, hmodB', hdivB']
            refine ⟨hp_le, hp, hc0, hcp, hr1, hthr.symm ▸ hd_le, ?_⟩
            have hmat := hL4_mat hV2 ⟨q.inst.root.val, lt_of_lt_of_eq q.inst.root.isLt hqV⟩ hr0 p
              hp_le hp
            have hout_pb : B + 1 + p * copyW + berkDetOutWire p s D d c < arbPBWL cW w.length :=
              hout_lt_PB p d c hp_le hd_lt hcp
            have hx5_ev : x5 ⟨B + 1 + p * copyW + berkDetOutWire p s D d c,
                lt_of_lt_of_le hout_pb hPB⟩ =
                decide ((((-1 : (ZMod p)[X]) ^ s *
                  (arbPolyMat (ZMod p) (fun u v => w[V + (u.val * V + v.val)]'(huv_lt u v))
                    (fun e => readWordNat w (arbNInstL cW w.length + e.val * bW) bW)
                    ⟨q.inst.root.val, lt_of_lt_of_eq q.inst.root.isLt hqV⟩).det).coeff d).val =
                    c) := by
              rw [show x5 = ((arbL5Uniform cW).block w.length).eval x4 from rfl,
                arbL5_eval_eq cW w.length x4 _ hout_pb]
              exact parBerkBlock_eval hp_le hp hspos _ _ hmat ⟨d, hD1.symm ▸ hd_lt⟩ ⟨c, hcp⟩
            rw [hx5_ev]; exact decide_eq_true rfl
        rw [Finset.Nonempty]
        have hflt : (∃ x : Fin W, x ∈ Finset.univ.filter fun s : Fin W =>
            (1 ≤ s.val ∧ s.val < arbL6End cW w.length) ∧ x6 s = true) ↔
            ∃ src : Fin W, (1 ≤ src.val ∧ src.val < arbL6End cW w.length) ∧ x6 src = true := by
          simp
        rw [hflt, hbridge, hmem_iff]
        constructor
        · rintro ⟨hr1, p, hp_le, hp, d, hd_le, hnz⟩
          let q := ((decodeWeightedDigraphQuery cW w).mpr ⟨hV, hL, hr1⟩).choose
          have hq := ((decodeWeightedDigraphQuery cW w).mpr ⟨hV, hL, hr1⟩).choose_spec
          have hqV : q.inst.V = V := hqV_of q hq
          refine ⟨q, hq, ?_⟩
          have hiff := arbWeightedDecision_iff_exists_prime q.inst.hV q.inst.adj
            (fun e => q.weights ⟨e.val,
              by dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq]; exact e.isLt⟩)
            q.inst.root q.threshold
          have hexp : ∃ p ≤ arbPrimeBound q.inst.V, p.Prime ∧ ∃ d ≤ q.threshold,
              (((-1 : (ZMod p)[X]) ^ (q.inst.V - 1) * (arbPolyMat (ZMod p) q.inst.adj
                (fun e => q.weights ⟨e.val,
                  by dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq]; exact e.isLt⟩)
                q.inst.root).det).coeff d).val ≠ 0 := by
            refine ⟨p, ?_, hp, d, hd_le, ?_⟩
            · dsimp only [Pmax, arbPmaxL_eq] at hp_le; rwa [hqV]
            · have hsign : (-1 : (ZMod p)[X]) ^ (q.inst.V - 1) = (-1) ^ (V - 1) := by rw [hqV]
              rw [hsign]; exact hnz
          obtain ⟨y, hle, harb, hw⟩ := hiff.mpr hexp
          have hM : arbMFn cW (encWeightedDigraph cW q.inst).length = q.inst.V * q.inst.V := by
            dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq]
          let y' : Fin (arbMFn cW (encWeightedDigraph cW q.inst).length) → Bool :=
            fun e => y ⟨e.val, by omega⟩
          refine ⟨y', ⟨y, List.ext_getElem (by simp [hM]) fun _ _ _ => by simp [y'], hle, harb⟩, ?_⟩
          have hweq : subsetWeight q.weights y' =
              subsetWeight (fun e => q.weights ⟨e.val, by omega⟩) y := by
            dsimp only [subsetWeight_eq]
            refine Finset.sum_nbij (fun e => ⟨e.val, by omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)
          rwa [hweq]
        · rintro ⟨q, hq, y', ⟨y, hyEq, hle, harb⟩, hw⟩
          have hr1 : rSum = 1 := ((decodeWeightedDigraphQuery cW w).mp ⟨q, hq⟩).2.2
          have hq_eq : ((decodeWeightedDigraphQuery cW w).mpr ⟨hV, hL, hr1⟩).choose = q :=
            (encWeightedQuery (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
              (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW)).injective
              (((decodeWeightedDigraphQuery cW w).mpr ⟨hV, hL, hr1⟩).choose_spec.trans hq.symm)
          refine ⟨hr1, ?_⟩
          have hqV : q.inst.V = V := hqV_of q hq
          have hM : arbMFn cW (encWeightedDigraph cW q.inst).length = q.inst.V * q.inst.V := by
            dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq]
          have hweq : subsetWeight (fun e : Fin (q.inst.V * q.inst.V) =>
                q.weights ⟨e.val, by omega⟩) y = subsetWeight q.weights y' := by
            dsimp only [subsetWeight_eq]
            refine Finset.sum_nbij (fun e => ⟨e.val, by omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun e _ => ?_)
            have hget := congrArg (fun l : List Bool => l[e.val]?) hyEq
            have heM : e.val < arbMFn cW (encWeightedDigraph cW q.inst).length := by omega
            simp only [List.getElem?_ofFn, e.isLt, heM, ↓reduceDIte, Option.some.injEq] at hget
            rw [hget]
          have hiff := arbWeightedDecision_iff_exists_prime q.inst.hV q.inst.adj
            (fun e => q.weights ⟨e.val, by omega⟩) q.inst.root q.threshold
          obtain ⟨p, hp_le, hp, d, hd_le, hnz⟩ := hiff.mp ⟨y, hle, harb, hweq.trans_le hw⟩
          have hgoal : ∀ q' : WeightedQuery (WeightedDigraphInst cW) (encWeightedDigraph cW)
              (arbMFn cW) (arbBFn cW) (arbBFn cW), q' = q →
              ∃ p ≤ Pmax, p.Prime ∧ ∃ d ≤ q'.threshold,
                (((-1 : (ZMod p)[X]) ^ (V - 1) * (arbPolyMat (ZMod p) q'.inst.adj
                  (fun e => q'.weights ⟨e.val,
                    by dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq]; exact e.isLt⟩)
                  q'.inst.root).det).coeff d).val ≠ 0 := by
            intro q' hqq'; subst hqq'
            refine ⟨p, ?_, hp, d, hd_le, ?_⟩
            · dsimp only [Pmax, arbPmaxL_eq]; dsimp only [V] at hqV; rwa [← hqV]
            · have hsign : (-1 : (ZMod p)[X]) ^ (V - 1) = (-1) ^ (q'.inst.V - 1) := by rw [hqV]
              rw [hsign]; exact hnz
          exact hgoal _ hq_eq
    · -- `V = 0`: both sides false.
      have hww7 : ∀ src : Fin W, arbL7WW cW w.length 0 src.val = 0 := fun src => by
        dsimp only [arbL7WW_eq]; dsimp only [V] at hV
        simp [show arbVL cW w.length ≠ 1 by omega, show ¬ 2 ≤ arbVL cW w.length by omega]
      simp_rw [hww7]
      simp only [zero_mul, Finset.sum_const_zero]
      have h01 : ¬ (1 : ℕ) ≤ 0 := by omega
      simp only [h01, false_iff]
      intro hwA
      obtain ⟨q, hq, _⟩ := hmem_iff.mp hwA
      exact hV ((decodeWeightedDigraphQuery cW w).mp ⟨q, hq⟩).1
  · -- `w.length ≠ arbQueryLen cW V`: both sides false.
    have hww7 : ∀ src : Fin W, arbL7WW cW w.length 0 src.val = 0 := fun src => by
      dsimp only [arbL7WW_eq]; dsimp only [V] at hL; simp [hL]
    simp_rw [hww7]
    simp only [zero_mul, Finset.sum_const_zero]
    have h01 : ¬ (1 : ℕ) ≤ 0 := by omega
    simp only [h01, false_iff]
    intro hwA
    obtain ⟨q, hq, _⟩ := hmem_iff.mp hwA
    exact hL ((decodeWeightedDigraphQuery cW w).mp ⟨q, hq⟩).2.1

/-- **Weighted Spanning In-Arborescence Decision lies in Logspace-Uniform `TC¹`**. -/
theorem arbWeightedDecision_mem_UniformTC1 (cW : ℕ) :
    WeightedDecisionOracle (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
      (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) (ArbRel cW) ∈ UniformTC1 encBits := by
  obtain ⟨pW, hpW⟩ := arbWtot_poly_bound cW
  obtain ⟨pF, hpF⟩ := arbFanIn_poly_bound cW
  refine ⟨(arbCircuitUniform cW).toUniformTC1Family (fun L => ⟨0, arbWtot_pos cW L⟩)
    (budget_const (encB := encNat) 0) 40 pW pF
    (arbCircuitUniform_depth_le cW) hpW
    (fun L => (arbCircuitUniform_fanIn_le cW L).trans (hpF L)), fun w => ?_⟩
  exact (arbCircuitUniform_eval cW w).symm

end ArbCircuitEval

/-! ### 2. Out-Arborescence Semantic Evaluation via 1-Layer Arc-Reversing Route -/

section ArbOutEval

private def arbRevList (cW : ℕ) (w : List Bool) : List Bool :=
  List.ofFn fun i : Fin w.length =>
    match arbRevSrc cW w.length i.val with
    | some s => if h : s < w.length then w[s]'h else false
    | none => false

private theorem length_arbRevList (cW : ℕ) (w : List Bool) :
    (arbRevList cW w).length = w.length := by simp [arbRevList]

private theorem arbRevSrc_lt_of_some {cW L dst s : ℕ} (h : arbRevSrc cW L dst = some s) :
    s < L := by
  dsimp only [arbRevSrc_eq] at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  · simp only [Option.some.injEq] at h; omega
  · simp only [Option.some.injEq] at h; subst h
    set V := arbVL cW L
    have he : dst - V < V * V := by omega
    have hq : (dst - V) / V < V := Nat.div_lt_of_lt_mul he
    have hr : (dst - V) % V < V := Nat.mod_lt _ h1.2.1
    have hmul := Nat.mul_le_mul_right V hr; rw [Nat.succ_mul] at hmul
    have hVL : V + V * V ≤ L := by
      rw [h1.1]; dsimp only [V]; dsimp only [arbQueryLen_eq, arbInstLen_eq]; omega
    omega
  · simp only [Option.some.injEq] at h; subst h
    set V := arbVL cW L; set bIn := arbBInL cW L
    have hrel : dst - (V + V * V) < V * V * bIn := by
      have : arbNInstL cW L = V + V * V + V * V * bIn := rfl; omega
    have he : (dst - (V + V * V)) / bIn < V * V :=
      Nat.div_lt_of_lt_mul (mul_comm (V * V) bIn ▸ hrel)
    have hq : ((dst - (V + V * V)) / bIn) / V < V := Nat.div_lt_of_lt_mul he
    have hr : ((dst - (V + V * V)) / bIn) % V < V := Nat.mod_lt _ h1.2.1
    have hmul := Nat.mul_le_mul_right V hr; rw [Nat.succ_mul] at hmul
    have he' : ((dst - (V + V * V)) / bIn) % V * V + ((dst - (V + V * V)) / bIn) / V < V * V := by
      omega
    have hmul2 := Nat.mul_le_mul_right bIn he'; rw [Nat.succ_mul] at hmul2
    have hmod : (dst - (V + V * V)) % bIn < bIn := Nat.mod_lt _ h5
    have hIL : V + V * V + V * V * bIn ≤ L := by
      rw [h1.1]; dsimp only [V, bIn]; dsimp only [arbQueryLen_eq, arbInstLen_eq, arbBInL_eq]; omega
    omega
  · simp only [Option.some.injEq] at h; subst h
    set V := arbVL cW L; set bW := arbBWL cW L; set nInst := arbNInstL cW L
    have hb0 : 0 < bW := by have := arbBWL_ge_three cW L; omega
    have hrel : dst - nInst < V * V * bW := by
      have : arbOffTL cW L = nInst + V * V * bW := rfl; omega
    have he : (dst - nInst) / bW < V * V := Nat.div_lt_of_lt_mul (mul_comm (V * V) bW ▸ hrel)
    have hq : ((dst - nInst) / bW) / V < V := Nat.div_lt_of_lt_mul he
    have hr : ((dst - nInst) / bW) % V < V := Nat.mod_lt _ h1.2.1
    have hmul := Nat.mul_le_mul_right V hr; rw [Nat.succ_mul] at hmul
    have he' : ((dst - nInst) / bW) % V * V + ((dst - nInst) / bW) / V < V * V := by omega
    have hmul2 := Nat.mul_le_mul_right bW he'; rw [Nat.succ_mul] at hmul2
    have hmod : (dst - nInst) % bW < bW := Nat.mod_lt _ hb0
    have hTL : nInst + V * V * bW ≤ L := by
      rw [h1.1]; dsimp only [nInst, V, bW]
      dsimp only [arbNInstL_eq, arbQueryLen_eq, arbBWL_eq, arbBInL_eq]; omega
    omega
  · simp only [Option.some.injEq] at h; omega

private def revArcEquiv (V : ℕ) (hV : 1 ≤ V) : Fin (V * V) ≃ Fin (V * V) where
  toFun e := ⟨(e.val % V) * V + e.val / V, by
    have hq : e.val / V < V := Nat.div_lt_of_lt_mul e.isLt
    have hr : e.val % V < V := Nat.mod_lt _ hV
    have h1 := Nat.mul_le_mul_right V hr; rw [Nat.succ_mul] at h1; omega⟩
  invFun e := ⟨(e.val % V) * V + e.val / V, by
    have hq : e.val / V < V := Nat.div_lt_of_lt_mul e.isLt
    have hr : e.val % V < V := Nat.mod_lt _ hV
    have h1 := Nat.mul_le_mul_right V hr; rw [Nat.succ_mul] at h1; omega⟩
  left_inv e := Fin.ext <| by
    have hq : e.val / V < V := Nat.div_lt_of_lt_mul e.isLt
    have hd : ((e.val % V) * V + e.val / V) / V = e.val % V := by
      rw [mul_comm _ V, Nat.mul_add_div hV, Nat.div_eq_of_lt hq, add_zero]
    have hm : ((e.val % V) * V + e.val / V) % V = e.val / V := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq]
    dsimp only; rw [hd, hm, mul_comm]; exact Nat.div_add_mod e.val V
  right_inv e := Fin.ext <| by
    have hq : e.val / V < V := Nat.div_lt_of_lt_mul e.isLt
    have hd : ((e.val % V) * V + e.val / V) / V = e.val % V := by
      rw [mul_comm _ V, Nat.mul_add_div hV, Nat.div_eq_of_lt hq, add_zero]
    have hm : ((e.val % V) * V + e.val / V) % V = e.val / V := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq]
    dsimp only; rw [hd, hm, mul_comm]; exact Nat.div_add_mod e.val V

private theorem arbRevList_encQuery (cW : ℕ)
    (q : WeightedQuery (WeightedDigraphInst cW) (encWeightedDigraph cW)
      (arbMFn cW) (arbBFn cW) (arbBFn cW)) :
    let hM1 : arbMFn cW (encWeightedDigraph cW q.inst).length = q.inst.V * q.inst.V := by
      dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq]
    let hM2 : arbMFn cW (encWeightedDigraph cW q.inst.reverse).length = q.inst.V * q.inst.V := by
      dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq]; rfl
    let hB1 : arbBFn cW (encWeightedDigraph cW q.inst).length =
        arbBFn cW (encWeightedDigraph cW q.inst.reverse).length := by
      dsimp only [arbBFn_eq, arbMFn_eq, arbBInFn_eq]; rw [arbVFn_enc_eq, arbVFn_enc_eq]; rfl
    let qRev : WeightedQuery (WeightedDigraphInst cW) (encWeightedDigraph cW)
        (arbMFn cW) (arbBFn cW) (arbBFn cW) :=
      { inst := q.inst.reverse
        weights := fun e =>
          q.weights ⟨(revArcEquiv q.inst.V q.inst.hV ⟨e.val, hM2 ▸ e.isLt⟩).val,
            hM1.symm ▸ (revArcEquiv q.inst.V q.inst.hV ⟨e.val, hM2 ▸ e.isLt⟩).isLt⟩
        threshold := q.threshold
        weights_lt := fun e => hB1 ▸ q.weights_lt _
        threshold_lt := hB1 ▸ q.threshold_lt }
    arbRevList cW (encWeightedQuery (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
      (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) q) =
    encWeightedQuery (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
      (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) qRev := by
  intro hM1 hM2 hB1 qRev
  set w := encWeightedQuery (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
    (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) q
  set wRev := encWeightedQuery (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
    (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) qRev
  set V := q.inst.V
  have hwL : w.length = arbQueryLen cW V := encWeightedQuery_arb_length cW q
  have hwRevL : wRev.length = arbQueryLen cW V := encWeightedQuery_arb_length cW qRev
  have hVL : arbVL cW w.length = V := by
    dsimp only [arbVL_eq]; rw [hwL, ← arbQLen0_of_pos cW q.inst.hV]
    exact strictMonoFloor_self (arbQLen0_strictMono cW) (arbQLen0_zero cW) V
  have hinstL : (encWeightedDigraph cW q.inst).length = arbInstLen cW V :=
    length_encWeightedDigraphFun cW q.inst
  have hinstRevL : (encWeightedDigraph cW q.inst.reverse).length = arbInstLen cW V :=
    length_encWeightedDigraphFun cW q.inst.reverse
  have hBq : arbBFn cW (encWeightedDigraph cW q.inst).length = arbBWL cW w.length := by
    dsimp only [arbBFn_eq, arbMFn_eq, arbBInFn_eq, arbBWL_eq, arbBInL_eq]; rw [arbVFn_enc_eq, hVL]
  have hBqRev : arbBFn cW (encWeightedDigraph cW q.inst.reverse).length = arbBWL cW w.length := by
    rw [← hB1, hBq]
  refine List.ext_getElem (by rw [length_arbRevList, hwL, hwRevL]) fun i h1 h2 => ?_
  rw [length_arbRevList] at h1
  have hget : (arbRevList cW w)[i] =
      match arbRevSrc cW w.length i with
      | some s => if h : s < w.length then w[s]'h else false
      | none => false := by simp [arbRevList]
  rw [hget]
  have h1cond : w.length = arbQueryLen cW (arbVL cW w.length) ∧ 1 ≤ arbVL cW w.length ∧
      i < w.length := ⟨by rw [hVL, hwL], hVL.symm ▸ q.inst.hV, h1⟩
  -- Helper reading `w[pos]` and `wRev[pos]` for any `pos < arbQueryLen cW V`.
  have hw_get : ∀ (q' : WeightedQuery (WeightedDigraphInst cW) (encWeightedDigraph cW)
        (arbMFn cW) (arbBFn cW) (arbBFn cW)) (hq'V : q'.inst.V = V) (pos : ℕ)
        (hpos : pos < (encWeightedQuery (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
          (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) q').length),
      (encWeightedQuery (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
        (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) q')[pos]'hpos =
      if hA : pos < V then decide (pos = q'.inst.root.val)
      else if hB : pos < V + V * V then
        q'.inst.adj ⟨(pos - V) / V, hq'V.symm ▸ Nat.div_lt_of_lt_mul (by omega)⟩
          ⟨(pos - V) % V, hq'V.symm ▸ Nat.mod_lt _ q.inst.hV⟩
      else if hC : pos < arbInstLen cW V then
        if hb : 0 < arbInBits cW V then
          Nat.testBit (q'.inst.arcWeight ⟨(pos - (V + V * V)) / arbInBits cW V, by
            rw [hq'V]
            exact Nat.div_lt_of_lt_mul (by
              have : pos - (V + V * V) < V * V * arbInBits cW V := by
                dsimp only [arbInstLen_eq] at hC; omega
              rwa [mul_comm (arbInBits cW V)])⟩) ((pos - (V + V * V)) % arbInBits cW V)
        else false
      else if hD : pos < arbInstLen cW V + V * V * arbBWL cW w.length then
        Nat.testBit (q'.weights ⟨(pos - arbInstLen cW V) / arbBWL cW w.length, by
          dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq, hq'V]
          exact Nat.div_lt_of_lt_mul (by
            have : pos - arbInstLen cW V < V * V * arbBWL cW w.length := by omega
            rwa [mul_comm (arbBWL cW w.length)])⟩) ((pos - arbInstLen cW V) % arbBWL cW w.length)
      else Nat.testBit q'.threshold (pos - arbInstLen cW V - V * V * arbBWL cW w.length) := by
    intro q' hq'V pos hpos
    have hg := List.getElem?_eq_getElem hpos
    change (encWeightedQueryFun _ _ _ _ q')[pos]? = _ at hg
    rw [getElem?_encWeightedQueryFun] at hg
    have hiL : (encWeightedDigraph cW q'.inst).length = arbInstLen cW V := by
      rw [encWeightedDigraph_length, hq'V]
    have hmL : arbMFn cW (encWeightedDigraph cW q'.inst).length = V * V := by
      dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq, hq'V]
    have hbL : arbBFn cW (encWeightedDigraph cW q'.inst).length = arbBWL cW w.length := by
      dsimp only [arbBFn_eq, arbMFn_eq, arbBInFn_eq, arbBWL_eq, arbBInL_eq]; rw [arbVFn_enc_eq,
        hq'V, hVL]
    by_cases hC : pos < arbInstLen cW V
    · have hposI : pos < (encWeightedDigraph cW q'.inst).length := by rwa [hiL]
      simp only [hposI, ↓reduceDIte] at hg
      have hg2 := List.getElem?_eq_getElem hposI
      change (encWeightedDigraphFun cW q'.inst)[pos]? = _ at hg2
      rw [getElem?_encWeightedDigraphFun] at hg2
      rw [Option.some.injEq] at hg
      rw [← hg]
      by_cases hA : pos < V
      · have hA' : pos < q'.inst.V := hq'V.symm ▸ hA
        simp only [hA, hA', ↓reduceDIte, Option.some.injEq] at hg2 ⊢; exact hg2.symm
      · have hA' : ¬ pos < q'.inst.V := by omega
        simp only [hA, hA', ↓reduceDIte] at hg2 ⊢
        by_cases hB : pos < V + V * V
        · have hB' : pos < q'.inst.V + q'.inst.V * q'.inst.V := by rw [hq'V]; exact hB
          simp only [hB, hB', ↓reduceDIte, Option.some.injEq] at hg2 ⊢
          rw [← hg2]; congr 1 <;> exact Fin.ext (by simp [hq'V])
        · have hB' : ¬ pos < q'.inst.V + q'.inst.V * q'.inst.V := by rw [hq'V]; exact hB
          have hC' : pos < q'.inst.V + q'.inst.V * q'.inst.V +
              q'.inst.V * q'.inst.V * arbInBits cW q'.inst.V := by
            rw [hq'V]; exact hC
          simp only [hB, hB', hC, hC', ↓reduceDIte] at hg2 ⊢
          by_cases hb : 0 < arbInBits cW V
          · have hb' : 0 < arbInBits cW q'.inst.V := hq'V.symm ▸ hb
            simp only [hb, hb', ↓reduceDIte, Option.some.injEq] at hg2 ⊢
            rw [← hg2]; congr 1 <;> simp [hq'V]
          · exfalso; have h0 : arbInBits cW V = 0 := by omega
            dsimp only [arbInstLen_eq] at hC; rw [h0, mul_zero, add_zero] at hC; omega
    · have hA : ¬ pos < V := by dsimp only [arbInstLen_eq] at hC; omega
      have hB : ¬ pos < V + V * V := by dsimp only [arbInstLen_eq] at hC; omega
      have hC' : ¬ pos < (encWeightedDigraph cW q'.inst).length := by rwa [hiL]
      simp only [hA, hB, hC, hC', ↓reduceDIte] at hg ⊢
      by_cases hD : pos < arbInstLen cW V + V * V * arbBWL cW w.length
      · have hD' : pos < (encWeightedDigraph cW q'.inst).length +
            arbMFn cW (encWeightedDigraph cW q'.inst).length *
            arbBFn cW (encWeightedDigraph cW q'.inst).length := by
          rw [hmL, hbL, hiL]; exact hD
        have hb0 : 0 < arbBFn cW (encWeightedDigraph cW q'.inst).length := by
          rw [hbL]; have := arbBWL_ge_three cW w.length; omega
        simp only [hD, hD', hb0, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hg ⊢
        rw [← hg]
        simp_rw [hbL, hiL]
      · have hD' : ¬ pos < (encWeightedDigraph cW q'.inst).length +
            arbMFn cW (encWeightedDigraph cW q'.inst).length *
            arbBFn cW (encWeightedDigraph cW q'.inst).length := by
          rw [hmL, hbL, hiL]; exact hD
        have hE' : pos < (encWeightedDigraph cW q'.inst).length +
            arbMFn cW (encWeightedDigraph cW q'.inst).length *
            arbBFn cW (encWeightedDigraph cW q'.inst).length +
            arbBFn cW (encWeightedDigraph cW q'.inst).length := by
          have hl : (encWeightedQuery (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
              (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) q').length = arbQueryLen cW V := by
            rw [encWeightedQuery_arb_length, hq'V]
          rw [hl] at hpos; rw [hmL, hbL, hiL]
          dsimp only [arbQueryLen_eq] at hpos; dsimp only [arbBWL_eq,
            arbBInL_eq]; rw [hVL]; exact hpos
        simp only [hD, hD', hE', ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hg ⊢
        rw [← hg, hmL, hbL, hiL]
  -- Now split `i` across the 5 regions of `arbRevSrc`!
  dsimp only [arbRevSrc_eq]
  rw [ite_eq_left h1cond]
  rw [hVL]
  have hnI : arbNInstL cW w.length = arbInstLen cW V := by dsimp only [arbNInstL_eq]; rw [hVL]
  have hoT : arbOffTL cW w.length = arbInstLen cW V + V * V * arbBWL cW w.length := by
    dsimp only [arbOffTL_eq, arbNInstL_eq]; rw [hVL]
  have hbIn_eq : arbBInL cW w.length = arbInBits cW V := by dsimp only [arbBInL_eq]; rw [hVL]
  by_cases hi1 : i < V
  · simp only [hi1, ↓reduceIte, h1, ↓reduceDIte]
    rw [hw_get q rfl i h1, hw_get qRev rfl i h2]
    simp only [hi1, ↓reduceDIte, qRev, WeightedDigraphInst.reverse_root]
  · simp only [hi1, ↓reduceIte]
    by_cases hi2 : i < V + V * V
    · simp only [hi2, ↓reduceIte]
      set e := i - V
      set s := V + e % V * V + e / V
      have he_lt : e < V * V := by omega
      have hq_lt : e / V < V := Nat.div_lt_of_lt_mul he_lt
      have hr_lt : e % V < V := Nat.mod_lt _ q.inst.hV
      have hs_lt2 : s < V + V * V := by
        have hmul := Nat.mul_le_mul_right V hr_lt; rw [Nat.succ_mul] at hmul; omega
      have hs_lt : s < w.length := by
        rw [hwL]; dsimp only [arbQueryLen_eq, arbInstLen_eq]
        dsimp only [V] at hs_lt2; omega
      rw [dite_eq_left hs_lt, hw_get q rfl s hs_lt, hw_get qRev rfl i h2]
      have hnsV : ¬ s < V := Nat.not_lt.mpr
        (by dsimp only [s]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      simp only [hi1, hi2, hnsV, hs_lt2, ↓reduceDIte]
      have hsub : s - V = e % V * V + e / V := by dsimp only [s]; omega
      have hdiv : (s - V) / V = e % V := by
        rw [hsub, mul_comm _ V, Nat.mul_add_div q.inst.hV, Nat.div_eq_of_lt hq_lt, add_zero]
      have hmod : (s - V) % V = e / V := by
        rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq_lt]
      dsimp only [qRev]
      change q.inst.adj _ _ = q.inst.adj _ _
      congr 1 <;> exact Fin.ext (by simp [hdiv, hmod, e])
    · simp only [hi2, ↓reduceIte]
      by_cases hi3 : i < arbNInstL cW w.length
      · have hi3' : i < arbInstLen cW V := hnI ▸ hi3
        have hb0 : 0 < arbInBits cW V := by
          by_contra h0; have heq : arbInBits cW V = 0 := by omega
          dsimp only [arbInstLen_eq] at hi3'; rw [heq, mul_zero, add_zero] at hi3'; omega
        simp only [hi3, hbIn_eq, hb0, ↓reduceIte]
        set bIn := arbInBits cW V
        set rel := i - (V + V * V)
        set e := rel / bIn
        set bit := rel % bIn
        set eRev := e % V * V + e / V
        set s := V + V * V + eRev * bIn + bit
        have hrel_lt : rel < V * V * bIn := by
          dsimp only [arbInstLen_eq] at hi3'; dsimp only [rel, bIn]; omega
        have he_lt : e < V * V := Nat.div_lt_of_lt_mul (mul_comm (V * V) bIn ▸ hrel_lt)
        have hq_lt : e / V < V := Nat.div_lt_of_lt_mul he_lt
        have hr_lt : e % V < V := Nat.mod_lt _ q.inst.hV
        have heRev_lt : eRev < V * V := by
          have hmul := Nat.mul_le_mul_right V hr_lt; rw [Nat.succ_mul] at hmul; omega
        have hbit_lt : bit < bIn := Nat.mod_lt _ hb0
        have hs_lt3 : s < arbInstLen cW V := by
          have hmul := Nat.mul_le_mul_right bIn heRev_lt; rw [Nat.succ_mul] at hmul
          dsimp only [arbInstLen_eq]; dsimp only [s, bIn] at hmul ⊢; omega
        have hs_lt : s < w.length := by rw [hwL]; dsimp only [arbQueryLen_eq]; omega
        rw [dite_eq_left hs_lt, hw_get q rfl s hs_lt, hw_get qRev rfl i h2]
        have hns1 : ¬ s < V := by dsimp only [s]; omega
        have hns2 : ¬ s < V + V * V := by dsimp only [s]; omega
        simp only [hi1, hi2, hi3', hns1, hns2, hs_lt3, ↓reduceDIte]
        rw [dite_eq_left hb0, dite_eq_left hb0]
        have hsub : s - (V + V * V) = eRev * bIn + bit := by dsimp only [s]; omega
        have hdiv : (s - (V + V * V)) / bIn = eRev := by
          rw [hsub, mul_comm eRev bIn, Nat.mul_add_div hb0, Nat.div_eq_of_lt hbit_lt, add_zero]
        have hmod : (s - (V + V * V)) % bIn = bit := by
          rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hbit_lt]
        have hd2 : eRev / V = e % V := by
          unfold eRev; rw [mul_comm _ V, Nat.mul_add_div q.inst.hV, Nat.div_eq_of_lt hq_lt,
            add_zero]
        have hm2 : eRev % V = e / V := by
          unfold eRev; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq_lt]
        dsimp only [qRev]
        change (q.inst.wIn _ _).testBit _ = (q.inst.wIn _ _).testBit _
        have hdiv' : (s - (V + V * V)) / arbInBits cW V = eRev := hdiv
        have hmod' : (s - (V + V * V)) % arbInBits cW V = bit := hmod
        rw [hmod']
        congr 2
        · exact Fin.ext (by dsimp only; rw [hdiv', hd2, WeightedDigraphInst.reverse_V])
        · exact Fin.ext (by dsimp only; rw [hdiv', hm2, WeightedDigraphInst.reverse_V])
      · have hi3' : ¬ i < arbInstLen cW V := hnI ▸ hi3
        simp only [hi3, ↓reduceIte]
        by_cases hi4 : i < arbOffTL cW w.length
        · have hi4' : i < arbInstLen cW V + V * V * arbBWL cW w.length := hoT ▸ hi4
          simp only [hi4, ↓reduceIte, hnI]
          let bW := arbBWL cW w.length
          have hb0 : 0 < bW := by have := arbBWL_ge_three cW w.length; omega
          let rel := i - arbInstLen cW V
          let e := rel / bW
          let bit := rel % bW
          let eRev := e % V * V + e / V
          let s := arbInstLen cW V + eRev * bW + bit
          have hrel_lt : rel < V * V * bW := by dsimp only [rel, bW]; omega
          have he_lt : e < V * V := Nat.div_lt_of_lt_mul (mul_comm (V * V) bW ▸ hrel_lt)
          have hq_lt : e / V < V := Nat.div_lt_of_lt_mul he_lt
          have hr_lt : e % V < V := Nat.mod_lt _ q.inst.hV
          have heRev_lt : eRev < V * V := by
            have hmul := Nat.mul_le_mul_right V hr_lt; rw [Nat.succ_mul] at hmul; omega
          have hbit_lt : bit < bW := Nat.mod_lt _ hb0
          have hs_lt4 : s < arbInstLen cW V + V * V * bW := by
            have hmul := Nat.mul_le_mul_right bW heRev_lt; rw [Nat.succ_mul] at hmul
            dsimp only [s]; omega
          have hs_lt : s < w.length := by
            have hbW_eq : bW = srchBFn (V * V) (arbInBits cW V) := by
              dsimp only [bW]; dsimp only [arbBWL_eq, arbBInL_eq]; rw [hVL]
            rw [hwL]; dsimp only [arbQueryLen_eq]; rw [← hbW_eq]; omega
          have hs_lt4' : s < arbInstLen cW V + V * V * arbBWL cW w.length := hs_lt4
          rw [dite_eq_left hs_lt, hw_get q rfl s hs_lt, hw_get qRev rfl i h2]
          simp only [hi1, hi2, hi3',
            show ¬ s < V by dsimp only [s]; dsimp only [arbInstLen_eq]; omega,
            show ¬ s < V + V * V by dsimp only [s]; dsimp only [arbInstLen_eq]; omega,
            show ¬ s < arbInstLen cW V by dsimp only [s]; omega, hi4', hs_lt4', ↓reduceDIte]
          have hsub : s - arbInstLen cW V = eRev * bW + bit := by dsimp only [s]; omega
          have hdiv : (s - arbInstLen cW V) / bW = eRev := by
            rw [hsub, mul_comm eRev bW, Nat.mul_add_div hb0, Nat.div_eq_of_lt hbit_lt, add_zero]
          have hmod : (s - arbInstLen cW V) % bW = bit := by
            rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hbit_lt]
          dsimp only [qRev, revArcEquiv]
          rw [hmod]
          exact congrArg (fun x => Nat.testBit (q.weights x) bit)
            (Fin.ext (by dsimp only; exact hdiv))
        · have hi4' : ¬ i < arbInstLen cW V + V * V * arbBWL cW w.length := hoT ▸ hi4
          simp only [hi4, ↓reduceIte, h1, ↓reduceDIte]
          rw [hw_get q rfl i h1, hw_get qRev rfl i h2]
          simp only [hi1, hi2, hi3', hi4', ↓reduceDIte, qRev]

/-- **Weighted Spanning Out-Arborescence Decision lies in Logspace-Uniform `TC¹`**. -/
theorem arbOutWeightedDecision_mem_UniformTC1 (cW : ℕ) :
    WeightedDecisionOracle (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
      (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) (ArbOutRel cW) ∈ UniformTC1 encBits := by
  obtain ⟨pW, hpW⟩ := arbWtot_poly_bound cW
  obtain ⟨pF, hpF⟩ := arbFanIn_poly_bound cW
  have hD : ∀ L, ((arbOutCircuitUniform cW).block L).depth ≤ 41 * (Nat.log2 L + 1) := fun L => by
    have h1 := arbCircuitUniform_depth_le cW L
    rw [arbOutCircuitUniform_block, arbRevRouteUniform_block]
    dsimp only [LayeredBlock.seq_depth, LayeredBlock.routeLayer_depth]
    omega
  have hF : ∀ L, ((arbOutCircuitUniform cW).block L).fanInBound ≤ (pF + Polynomial.C 1).eval L :=
    fun L => by
      have h1 := (arbCircuitUniform_fanIn_le cW L).trans (hpF L)
      rw [arbOutCircuitUniform_block, arbRevRouteUniform_block]
      dsimp only [LayeredBlock.seq_fanInBound, LayeredBlock.routeLayer_fanInBound]
      simp only [Polynomial.eval_add, Polynomial.eval_C]
      omega
  refine ⟨(arbOutCircuitUniform cW).toUniformTC1Family (fun L => ⟨0, arbWtot_pos cW L⟩)
    (budget_const (encB := encNat) 0) 41 pW (pF + Polynomial.C 1) hD hpW hF, fun w => ?_⟩
  symm
  change (((arbOutCircuitUniform cW).block w.length).toCircuit w.length
    ⟨0, arbWtot_pos cW w.length⟩).eval (fun i => w[i.val]'i.isLt) = true ↔ _
  rw [LayeredBlock.eval_toCircuit]
  rw [arbOutCircuitUniform_block]
  rw [LayeredBlock.eval_seq]
  set L := w.length
  set W := arbWtot cW L
  have hroute : ((arbRevRouteUniform cW).block L).eval
      (fun r : Fin W => if h : r.val < L then w[r.val]'h else false) =
      fun r : Fin W => if h : r.val < (arbRevList cW w).length then (arbRevList cW w)[r.val]'h
        else false := by
    funext r
    change (LayeredBlock.routeLayer W (arbRevSrc cW L) (fun _ => false)).eval _ r = _
    rw [LayeredBlock.eval_routeLayer]
    by_cases hr : r.val < L
    · have hr' : r.val < (arbRevList cW w).length := by rw [length_arbRevList]; exact hr
      rw [dite_eq_left hr']
      have hr'' : r.val < (List.ofFn fun i : Fin L =>
          match arbRevSrc cW L i.val with
          | some s => if h : s < L then w[s]'h else false
          | none => false).length := hr'
      change _ = (List.ofFn fun i : Fin L =>
        match arbRevSrc cW L i.val with
        | some s => if h : s < L then w[s]'h else false
        | none => false)[r.val]'hr''
      rw [List.getElem_ofFn]
      cases hs : arbRevSrc cW L r.val with
      | none => rfl
      | some s0 =>
        have hsL : s0 < L := arbRevSrc_lt_of_some hs
        have hsW : s0 < W := lt_of_lt_of_le hsL (by have := (arbWtot_bounds cW L).1; omega)
        simp [hsL, hsW]
    · have hr' : ¬ r.val < (arbRevList cW w).length := by rw [length_arbRevList]; exact hr
      have hnone : arbRevSrc cW L r.val = none := by dsimp only [arbRevSrc_eq]; simp [hr]
      simp [hr', hnone]
  rw [hroute]
  have hev := arbCircuitUniform_eval cW (arbRevList cW w)
  dsimp only at hev
  rw [LayeredBlock.eval_toCircuit] at hev
  have hLen : (arbRevList cW w).length = L := length_arbRevList cW w
  have hev' : ∀ (L' : ℕ) (hL' : (arbRevList cW w).length = L'),
      ((arbCircuitUniform cW).block L').eval
        (fun r : Fin (arbWtot cW L') => if h : r.val < (arbRevList cW w).length then
          (arbRevList cW w)[r.val]'h else false) ⟨0, arbWtot_pos cW L'⟩ = true ↔
      arbRevList cW w ∈ WeightedDecisionOracle (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW)
        (arbBFn cW) (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW) (ArbRel cW) := by
    rintro _ rfl; exact hev
  rw [hev' L hLen]
  -- Prove `arbRevList cW w ∈ WeightedDecisionOracle ... ArbRel ↔ w ∈ WeightedDecisionOracle ...
  -- ArbOutRel`.
  have hArb_iff : ∀ q : WeightedQuery (WeightedDigraphInst cW) (encWeightedDigraph cW)
      (arbMFn cW) (arbBFn cW) (arbBFn cW),
      let hM1 : arbMFn cW (encWeightedDigraph cW q.inst).length = q.inst.V * q.inst.V := by
        dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq]
      let hM2 : arbMFn cW (encWeightedDigraph cW q.inst.reverse).length = q.inst.V * q.inst.V := by
        dsimp only [arbMFn_eq]; rw [arbVFn_enc_eq]; rfl
      let hB1 : arbBFn cW (encWeightedDigraph cW q.inst).length =
          arbBFn cW (encWeightedDigraph cW q.inst.reverse).length := by
        dsimp only [arbBFn_eq, arbMFn_eq, arbBInFn_eq]; rw [arbVFn_enc_eq, arbVFn_enc_eq]; rfl
      let qRev : WeightedQuery (WeightedDigraphInst cW) (encWeightedDigraph cW)
          (arbMFn cW) (arbBFn cW) (arbBFn cW) :=
        { inst := q.inst.reverse
          weights := fun e =>
            q.weights ⟨(revArcEquiv q.inst.V q.inst.hV ⟨e.val, hM2 ▸ e.isLt⟩).val,
              hM1.symm ▸ (revArcEquiv q.inst.V q.inst.hV ⟨e.val, hM2 ▸ e.isLt⟩).isLt⟩
          threshold := q.threshold
          weights_lt := fun e => hB1 ▸ q.weights_lt _
          threshold_lt := hB1 ▸ q.threshold_lt }
      qRev ∈ WeightedDecisionLang (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
        (ArbRel cW) ↔
      q ∈ WeightedDecisionLang (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
        (ArbOutRel cW) := by
    intro q hM1 hM2 hB1 qRev
    let eR := revArcEquiv q.inst.V q.inst.hV
    have hrev_dg : ∀ (y : Fin (q.inst.V * q.inst.V) → Bool),
        digraphReverse (digraphOfArcMask q.inst.V y) =
          digraphOfArcMask q.inst.V (fun e => y (eR e)) := by
      intro y; ext u v
      rw [digraphReverse_Adj, digraphOfArcMask_Adj, digraphOfArcMask_Adj]
      dsimp only [eR, revArcEquiv]
      have h1 : (u.val * q.inst.V + v.val) % q.inst.V = v.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]
      have h2 : (u.val * q.inst.V + v.val) / q.inst.V = u.val := by
        rw [mul_comm u.val, Nat.mul_add_div q.inst.hV, Nat.div_eq_of_lt v.isLt, add_zero]
      simp [h1, h2]
    have hle_iff : ∀ (y : Fin (q.inst.V * q.inst.V) → Bool),
        digraphOfArcMask q.inst.V (fun e => y (eR e)) ≤ q.inst.reverse.digraph ↔
        digraphOfArcMask q.inst.V y ≤ q.inst.digraph := by
      intro y; rw [← hrev_dg y]
      have hrev_q : q.inst.reverse.digraph = digraphReverse q.inst.digraph := rfl
      rw [hrev_q]
      exact ⟨fun h _ _ huv => h huv, fun h _ _ huv => h huv⟩
    constructor
    · rintro ⟨yRev', ⟨yRev, hyRevEq, hleR, harbR⟩, hwR⟩
      let y : Fin (q.inst.V * q.inst.V) → Bool := fun e => yRev (eR e)
      let y' : Fin (arbMFn cW (encWeightedDigraph cW q.inst).length) → Bool :=
        fun e => y ⟨e.val, hM1 ▸ e.isLt⟩
      have hy_eq : (fun e => y (eR e)) = yRev := funext fun e => by
        dsimp only [y]; change yRev (eR (eR.symm e)) = yRev e; rw [eR.apply_symm_apply]
      refine ⟨y', ⟨y, List.ext_getElem (by simp [hM1]) fun _ _ _ => by simp [y'],
        (hle_iff y).mp (hy_eq ▸ hleR), by rw [hrev_dg y, hy_eq]; exact harbR⟩, ?_⟩
      have hweq : subsetWeight q.weights y' = subsetWeight qRev.weights yRev' := by
        dsimp only [subsetWeight_eq]
        refine Finset.sum_nbij
          (fun e => ⟨(eR ⟨e.val, hM1 ▸ e.isLt⟩).val, hM2.symm ▸ (eR ⟨e.val, hM1 ▸ e.isLt⟩).isLt⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext <| by
            have hv := congrArg Fin.val h; dsimp only at hv
            have he := eR.injective (Fin.ext hv)
            simpa using congrArg Fin.val he)
          (fun b _ => ⟨⟨(eR ⟨b.val, hM2 ▸ b.isLt⟩).val, hM1.symm ▸ (eR _).isLt⟩, Finset.mem_univ _,
            Fin.ext (by dsimp only; exact congrArg Fin.val (eR.apply_symm_apply ⟨b.val,
              hM2 ▸ b.isLt⟩))⟩)
          (fun e _ => ?_)
        have hget := congrArg (fun l : List Bool => l[(eR ⟨e.val, hM1 ▸ e.isLt⟩).val]?) hyRevEq
        have he_lt2 : (eR ⟨e.val, hM1 ▸ e.isLt⟩).val <
            arbMFn cW (encWeightedDigraph cW q.inst.reverse).length := by
          rw [hM2]; exact (eR _).isLt
        dsimp only [qRev] at hget
        rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left he_lt2,
          dite_eq_left (show (eR ⟨e.val, hM1 ▸ e.isLt⟩).val <
            q.inst.reverse.V * q.inst.reverse.V from (eR _).isLt)] at hget
        injection hget with hget
        have hinv : (eR (eR ⟨e.val, hM1 ▸ e.isLt⟩)).val = e.val :=
          congrArg Fin.val (eR.apply_symm_apply _)
        have hget' : yRev' ⟨(eR ⟨e.val, hM1 ▸ e.isLt⟩).val, he_lt2⟩ =
            yRev (eR ⟨e.val, hM1 ▸ e.isLt⟩) :=
          hget.trans (congrArg yRev (Fin.ext rfl))
        dsimp only [y', y, qRev]
        rw [hget']
        congr 2; exact Fin.ext hinv.symm
      rwa [hweq]
    · rintro ⟨y', ⟨y, hyEq, hle, harb⟩, hw⟩
      let yRev : Fin (q.inst.V * q.inst.V) → Bool := fun e => y (eR e)
      let yRev' : Fin (arbMFn cW (encWeightedDigraph cW q.inst.reverse).length) → Bool :=
        fun e => yRev ⟨e.val, hM2 ▸ e.isLt⟩
      refine ⟨yRev', ⟨yRev, ?_,
        (hle_iff y).mpr hle, (hrev_dg y) ▸ harb⟩, ?_⟩
      · change List.ofFn yRev' = List.ofFn yRev
        exact List.ext_getElem (by simp [hM2]) fun _ _ _ => by simp [yRev']
      · have hweq : subsetWeight qRev.weights yRev' = subsetWeight q.weights y' := by
          dsimp only [subsetWeight_eq]
          refine Finset.sum_nbij
            (fun e => ⟨(eR ⟨e.val, hM2 ▸ e.isLt⟩).val, hM1.symm ▸ (eR ⟨e.val, hM2 ▸ e.isLt⟩).isLt⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext <| by
              have hv := congrArg Fin.val h; dsimp only at hv
              simpa using congrArg Fin.val (eR.injective (Fin.ext hv)))
            (fun b _ => ⟨⟨(eR ⟨b.val, hM1 ▸ b.isLt⟩).val, hM2.symm ▸ (eR _).isLt⟩,
              Finset.mem_univ _,
              Fin.ext (by dsimp only; exact congrArg Fin.val (eR.apply_symm_apply ⟨b.val,
                hM1 ▸ b.isLt⟩))⟩)
            (fun e _ => ?_)
          have hget := congrArg (fun l : List Bool => l[(eR ⟨e.val, hM2 ▸ e.isLt⟩).val]?) hyEq
          have he_lt1 : (eR ⟨e.val, hM2 ▸ e.isLt⟩).val <
              arbMFn cW (encWeightedDigraph cW q.inst).length := by rw [hM1]; exact (eR _).isLt
          simp only [List.getElem?_ofFn, (eR _).isLt, he_lt1, ↓reduceDIte,
            Option.some.injEq] at hget
          dsimp only [yRev', yRev, qRev, eR]
          rw [hget]
        rwa [hweq]
  constructor
  · rintro ⟨qR, hqR_lang, hqR_eq⟩
    have hdecR := (decodeWeightedDigraphQuery cW (arbRevList cW w)).mp ⟨qR, hqR_eq⟩
    obtain ⟨hV', hQL', hrSum'⟩ := hdecR
    have hlenR : (arbRevList cW w).length = w.length := length_arbRevList cW w
    have hV : 1 ≤ strictMonoFloor (arbQLen0 cW) w.length := by rwa [hlenR] at hV'
    have hQL : w.length = arbQueryLen cW (strictMonoFloor (arbQLen0 cW) w.length) := by
      rwa [hlenR] at hQL'
    have hrLt : ∀ r : Fin (strictMonoFloor (arbQLen0 cW) w.length), r.val < w.length := fun r => by
      have hr := r.isLt; have h2 := hQL; dsimp only [arbQueryLen_eq, arbInstLen_eq] at h2; omega
    have hrLt' : ∀ r : Fin (strictMonoFloor (arbQLen0 cW) (arbRevList cW w).length),
        r.val < (arbRevList cW w).length := fun r => by
      have hr := r.isLt; have h2 := hQL'; dsimp only [arbQueryLen_eq, arbInstLen_eq] at h2; omega
    have hrSum_w : (∑ r : Fin (strictMonoFloor (arbQLen0 cW) w.length),
        (w[r.val]'(hrLt r)).toNat) = 1 := by
      have hsum_eq : (∑ r : Fin (strictMonoFloor (arbQLen0 cW) w.length),
          (w[r.val]'(hrLt r)).toNat) =
          (∑ r : Fin (strictMonoFloor (arbQLen0 cW) (arbRevList cW w).length),
            ((arbRevList cW w)[r.val]'(hrLt' r)).toNat) := by
        refine Finset.sum_nbij (fun r => ⟨r.val, by rw [hlenR]; exact r.isLt⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun b _ => ⟨⟨b.val, by rw [← hlenR]; exact b.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          fun r _ => ?_
        have hrL : r.val < w.length := hrLt r
        have hsrc : arbRevSrc cW w.length r.val = some r.val := by
          dsimp only [arbRevSrc_eq, arbVL_eq]
          rw [ite_eq_left ⟨hQL, hV, hrL⟩, ite_eq_left r.isLt]
        simp [arbRevList, hsrc, hrL]
      rw [hsum_eq, hrSum']
    obtain ⟨q, hq⟩ := (decodeWeightedDigraphQuery cW w).mpr ⟨hV, hQL, hrSum_w⟩
    have hrev := arbRevList_encQuery cW q
    rw [hq] at hrev
    have hqR_eq' : qR = _ :=
      (encWeightedQuery (encWeightedDigraph cW) (arbMFn cW) (arbBFn cW) (arbBFn cW)
        (arbMFn_mono cW) (arbBFn_mono cW) (arbBFn_mono cW)).injective (hqR_eq.trans hrev)
    rw [hqR_eq'] at hqR_lang
    exact ⟨q, (hArb_iff q).mp hqR_lang, hq⟩
  · rintro ⟨q, hq_lang, rfl⟩
    exact ⟨_, (hArb_iff q).mpr hq_lang, (arbRevList_encQuery cW q).symm⟩

end ArbOutEval

/-! ### 3. Corollary `cor:srchalgos` (Part 3): Minimum-Weight Arborescence Search in `CLP` & `CL` -/

section ArbHeadlines

private theorem arbOutRel_hammingWeight (cW : ℕ) (inst : WeightedDigraphInst cW)
    (y : Fin (arbMFn cW (encWeightedDigraph cW inst).length) → Bool)
    (hR : ArbOutRel cW (inst, List.ofFn y)) :
    hammingWeight y = arbKFn cW (encWeightedDigraph cW inst).length := by
  have hV := arbVFn_enc_eq cW inst
  have hK : arbKFn cW (encWeightedDigraph cW inst).length = inst.V - 1 := by
    dsimp only [arbKFn_eq]; rw [hV]
  rw [hK]
  obtain ⟨y', hyEq, _, harb⟩ := hR
  let eR := revArcEquiv inst.V inst.hV
  have hrev_dg : digraphReverse (digraphOfArcMask inst.V y') =
      digraphOfArcMask inst.V (fun e => y' (eR e)) := by
    ext u v
    rw [digraphReverse_Adj, digraphOfArcMask_Adj, digraphOfArcMask_Adj]
    dsimp only [eR, revArcEquiv]
    have h1 : (u.val * inst.V + v.val) % inst.V = v.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]
    have h2 : (u.val * inst.V + v.val) / inst.V = u.val := by
      rw [mul_comm u.val, Nat.mul_add_div inst.hV, Nat.div_eq_of_lt v.isLt, add_zero]
    simp [h1, h2]
  rw [hrev_dg] at harb
  have hhw1 : hammingWeight (fun e => y' (eR e)) = inst.V - 1 :=
    hammingWeight_of_isInArborescence inst.hV inst.root _ harb
  have hhw2 : hammingWeight y' = hammingWeight (fun e => y' (eR e)) := by
    dsimp only [hammingWeight_eq]; exact (Equiv.sum_comp eR _).symm
  have hhw3 : hammingWeight y = hammingWeight y' := by
    dsimp only [hammingWeight_eq]
    have h1 : ∀ {k : ℕ} (f : Fin k → Bool),
        (∑ e : Fin k, if f e = true then 1 else 0) = (List.ofFn f).count true := by
      intro k f
      rw [← Finset.card_filter, List.count_eq_length_filter]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ]
        cases h0 : f 0 <;> simp [ih (fun i => f i.succ)]
    dsimp only at hyEq
    rw [h1 y, h1 y', hyEq]
  omega

private theorem arb_param_bounds (cW : ℕ) :
    (∃ pM : Polynomial ℕ, ∀ n, arbMFn cW n ≤ pM.eval n) ∧
    (∃ cB : ℕ, ∀ n, arbBInFn cW n ≤ cB * (Nat.log2 n + 1)) ∧
    (∃ pK : Polynomial ℕ, ∀ n, arbKFn cW n ≤ pK.eval n) := by
  refine ⟨⟨Polynomial.X ^ 2, fun n => ?_⟩, ⟨2 * cW, fun n => ?_⟩, ⟨Polynomial.X, fun n => ?_⟩⟩
  · simp only [sq, Polynomial.eval_mul, Polynomial.eval_X]
    dsimp only [arbMFn_eq]; exact Nat.mul_le_mul (arbVFn_le cW n) (arbVFn_le cW n)
  · have hV : arbVFn cW n ≤ n := arbVFn_le cW n
    have hlog : Nat.log2 (arbVFn cW n + 1) ≤ Nat.log2 n + 1 := by
      have h1 : arbVFn cW n + 1 < 2 ^ (Nat.log2 n + 2) := by
        have hL1 : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := Nat.succ_le_of_lt Nat.lt_log2_self
        have h2 : 2 ^ (Nat.log2 n + 1) < 2 ^ (Nat.log2 n + 2) :=
          Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
        omega
      exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr h1)
    dsimp only [arbBInFn_eq, arbInBits_eq]
    have := Nat.mul_le_mul_left cW (show Nat.log2 (arbVFn cW n + 1) + 1 ≤
      2 * (Nat.log2 n + 1) by omega)
    nlinarith
  · simp only [Polynomial.eval_X]
    dsimp only [arbKFn_eq]; have := arbVFn_le cW n; omega

/-- Minimum-weight search relation induced by a feasible arborescence relation `Rel`. -/
abbrev arbMinWitnessRel (cW : ℕ) (Rel : WeightedDigraphInst cW × List Bool → Prop)
    (inst : WeightedDigraphInst cW) (yList : List Bool) : Prop :=
  ∃ y : Fin (arbMFn cW (encWeightedDigraph cW inst).length) → Bool,
    yList = List.ofFn y ∧
    IsMinWitness
      {z : Fin (arbMFn cW (encWeightedDigraph cW inst).length) → Bool | Rel (inst, List.ofFn z)}
      ((arbWeightSpec cW).wIn inst) y

/-- **Corollary `cor:srchalgos` (Part 3a — In-Arborescence in `CLP`)**:
computing a minimum-weight spanning in-arborescence of a polynomially weighted directed graph
lies in catalytic logspace with polynomial time (`CLPSearch`). -/
theorem minWeightArborescence_CLPSearch (cW : ℕ) :
    CLPSearch (arbMinWitnessRel cW (ArbRel cW)) (encWeightedDigraph cW) encBits := by
  obtain ⟨hm_poly, hb_log, hk_poly⟩ := arb_param_bounds cW
  exact minWeightSearch_CLPSearch_of_fixedCard (arbMFn_mono cW) (arbBInFn_mono cW)
    hm_poly hb_log hk_poly (budget_arbMFn cW) (budget_arbBInFn cW) (budget_arbKFn cW)
    (arbWeightSpec cW) (ArbRel cW) (arbRel_hammingWeight cW)
    (UniformTC1_subset_CLP (arbWeightedDecision_mem_UniformTC1 cW))

/-- **Corollary `cor:srchalgos` (Part 3a — In-Arborescence in `CL`)**:
computing a minimum-weight spanning in-arborescence of a polynomially weighted directed graph
lies in catalytic logspace (`CLSearch`). -/
theorem minWeightArborescence_CLSearch (cW : ℕ) :
    CLSearch (arbMinWitnessRel cW (ArbRel cW)) (encWeightedDigraph cW) encBits :=
  (minWeightArborescence_CLPSearch cW).toCLSearch

/-- **Corollary `cor:srchalgos` (Part 3b — Out-Arborescence in `CLP`)**:
computing a minimum-weight spanning out-arborescence of a polynomially weighted directed graph
lies in catalytic logspace with polynomial time (`CLPSearch`). -/
theorem minWeightOutArborescence_CLPSearch (cW : ℕ) :
    CLPSearch (arbMinWitnessRel cW (ArbOutRel cW)) (encWeightedDigraph cW) encBits := by
  obtain ⟨hm_poly, hb_log, hk_poly⟩ := arb_param_bounds cW
  exact minWeightSearch_CLPSearch_of_fixedCard (arbMFn_mono cW) (arbBInFn_mono cW)
    hm_poly hb_log hk_poly (budget_arbMFn cW) (budget_arbBInFn cW) (budget_arbKFn cW)
    (arbWeightSpec cW) (ArbOutRel cW) (arbOutRel_hammingWeight cW)
    (UniformTC1_subset_CLP (arbOutWeightedDecision_mem_UniformTC1 cW))

/-- **Corollary `cor:srchalgos` (Part 3b — Out-Arborescence in `CL`)**:
computing a minimum-weight spanning out-arborescence of a polynomially weighted directed graph
lies in catalytic logspace (`CLSearch`). -/
theorem minWeightOutArborescence_CLSearch (cW : ℕ) :
    CLSearch (arbMinWitnessRel cW (ArbOutRel cW)) (encWeightedDigraph cW) encBits :=
  (minWeightOutArborescence_CLPSearch cW).toCLSearch

end ArbHeadlines

end Papers.arxiv_2512_09374
