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

public import Papers.arxiv_2512_09374.SearchApplicationsPlanarEval2a
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Planar Matching `TC¹` Stages 5c–6 Semantic Evaluation

Proves `planar_stages56_eval`, evaluating the signed Kasteleyn entry assembly and parallel
Berkowitz-square-root input encoding stages (`plS5cUniform`, `plS6Uniform`) of
`planarCircuitUniform cW isRB`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity Cslib.Complexity.Graph Polynomial Matrix

section PlanarCircuitEval

private theorem plS5c_eval_apply (cW : ℕ) (isRB : Bool) (L : ℕ)
    (x : Fin (plWtot cW isRB L) → Bool) (dst : ℕ) (hdst : dst < plWtot cW isRB L) :
    ((plS5cUniform cW isRB).block L).eval x ⟨dst, hdst⟩ =
      xor false (decide (plS5cTh cW isRB L dst ≤
        ∑ src : Fin (plWtot cW isRB L), plS5cWW cW isRB L dst src.val * (x src).toNat)) := by
  rw [plS5cUniform_block]
  exact LayeredBlock.eval_oneLayer _ _ _ _ _ x ⟨dst, hdst⟩

private theorem plS6_eval_apply (cW : ℕ) (isRB : Bool) (L : ℕ)
    (x : Fin (plWtot cW isRB L) → Bool) (dst : ℕ) (hdst : dst < plWtot cW isRB L) :
    ((plS6Uniform cW isRB).block L).eval x ⟨dst, hdst⟩ =
      xor (plS6Neg cW isRB L dst) (decide (plS6Th cW isRB L dst ≤
        ∑ src : Fin (plWtot cW isRB L), plS6WW cW isRB L dst src.val * (x src).toNat)) := by
  rw [plS6Uniform_block]
  exact LayeredBlock.eval_oneLayer _ _ _ _ _ x ⟨dst, hdst⟩

/-- Wire vector after Stage 5c of the planar matching `TC^1` pipeline on query word `w`. -/
private abbrev plStage5cVec (cW : ℕ) (isRB : Bool) (w : List Bool) :
    Fin (plWtot cW isRB w.length) → Bool :=
  ((plS5cUniform cW isRB).block w.length).eval (plStage5bVec cW isRB w)

/-- Wire vector after Stage 6 of the planar matching `TC^1` pipeline on query word `w`. -/
private abbrev plStage6Vec (cW : ℕ) (isRB : Bool) (w : List Bool) :
    Fin (plWtot cW isRB w.length) → Bool :=
  ((plS6Uniform cW isRB).block w.length).eval (plStage5cVec cW isRB w)

private theorem pl_eval_stage5c_basic {cW : ℕ} {isRB : Bool} {m : ℕ}
    {P : SimplePlanarGraph m} {isRed : Fin P.graph.edges.length → Bool} {kRed : Fin (m + 1)}
    {W : Fin (planarEcap m) → ℕ} {thr : ℕ} {w : List Bool}
    (hw : ValidPlanarQueryWord cW isRB m P isRed kRed W thr w) :
    let L := w.length
    let Wtot := plWtot cW isRB L
    let B := plBL cW isRB L
    let mult := plMultL cW isRB L
    let x5c : Fin Wtot → Bool := plStage5cVec cW isRB w
    (∀ (t : Fin B) (ht : t.val < Wtot), x5c ⟨t.val, ht⟩ = decide (t.val ≤ thr)) ∧
    (∀ (r : Fin mult) (hr : B + r.val < Wtot), x5c ⟨B + r.val, hr⟩ = decide (r.val = kRed.val)) ∧
    (∀ (u : Fin (2 * m)) (hu : plOff5cEven cW isRB L + u.val < Wtot),
      x5c ⟨plOff5cEven cW isRB L + u.val, hu⟩ =
        decide (Even (P.graph.componentVertexSet u.val).card)) := by
  classical
  intro L Wtot B mult x5c
  let x5b : Fin Wtot → Bool := plStage5bVec cW isRB w
  obtain ⟨hmL', _, _, _⟩ := planar_stages14_eval hw
  obtain ⟨hx5b_thr', hx5b_kred', _, _, _, hx5b_sz'⟩ := pl_eval_stage5b_rest hw
  have hx5b_thr : ∀ (t : Fin B) (ht : plOff5bT cW isRB L + t.val < Wtot),
      x5b ⟨plOff5bT cW isRB L + t.val, ht⟩ = decide (thr = t.val) := hx5b_thr'
  have hx5b_kred : ∀ (r : Fin mult) (hr : plOff5bK cW isRB L + r.val < Wtot),
      x5b ⟨plOff5bK cW isRB L + r.val, hr⟩ = decide (r.val = kRed.val) := hx5b_kred'
  have hx5b_sz : ∀ (u : Fin (2 * m)) (c : Fin (m + 1))
      (hdst : plOff5bSz cW isRB L + (u.val * (m + 1) + c.val) < Wtot),
      x5b ⟨plOff5bSz cW isRB L + (u.val * (m + 1) + c.val), hdst⟩ =
        decide ((P.graph.componentVertexSet u.val).card = 2 * c.val) := hx5b_sz'
  have hmL : plML cW isRB L = m := hmL'
  let bW := plBWL cW isRB L
  have hVL : plVL cW isRB L = 2 * m := by dsimp only [plVL_eq, planarV_eq]; rw [hmL]
  have hEL : plEcapL cW isRB L = planarEcap m := by dsimp only [plEcapL_eq]; rw [hmL]
  have hBWL : bW = srchBFn (planarEcap m) (planarInBits cW m) := by
    unfold bW; dsimp only [plBWL_eq, plBInL_eq]; rw [hmL, hEL]
  have h5bW := (plWtot_all_bounds cW isRB L).2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    dsimp only [x5c, plStage5cVec]; rw [plS5c_eval_apply]
    have hltK : t.val < plOff5cK cW isRB L := t.isLt
    have hltP0 : t.val < plOff5cP0 cW isRB L := by
      dsimp only [plOff5cP0_eq, plOff5cEven_eq, plOff5cK_eq]; omega
    have hth : plS5cTh cW isRB L t.val = 1 := by dsimp only [plS5cTh_eq]; simp [hltP0]
    have hww : ∀ src : Fin (plWtot cW isRB L), plS5cWW cW isRB L t.val src.val =
        if plOff5bT cW isRB L + t.val ≤ src.val ∧ src.val < plOff5bT cW isRB L + B then 1 else 0 :=
      fun src => by dsimp only [plS5cWW_eq]; simp [hltK, B]
    rw [Bool.false_xor, hth, Finset.sum_congr rfl fun src _ => by rw [hww src],
      pl_sum_ite_one_eq_card]
    refine decide_eq_decide.mpr ?_
    rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
    constructor
    · rintro ⟨src, hsrc⟩
      obtain ⟨_, ⟨h1, h2⟩, hx⟩ := Finset.mem_filter.mp hsrc
      have hseq : src = ⟨plOff5bT cW isRB L + (src.val - plOff5bT cW isRB L), by
          have := src.isLt; dsimp only [L] at *; omega⟩ :=
        Fin.ext (by dsimp; omega)
      change x5b src = true at hx
      rw [hseq, hx5b_thr ⟨src.val - plOff5bT cW isRB L, by omega⟩] at hx
      have heq := of_decide_eq_true hx; dsimp at heq; omega
    · intro hle
      have hthr_lt : thr < B := by change thr < 2 ^ bW; rw [hBWL]; exact hw.hthr_lt
      have hsW : plOff5bT cW isRB L + thr < Wtot := by
        dsimp only [plS5bEnd_eq, plOff5bSz_eq, plOff5bOriN_eq, plOff5bOriP_eq, plOff5bE1_eq,
          plOff5bE0_eq, plOff5bK_eq] at h5bW
        omega
      refine ⟨⟨plOff5bT cW isRB L + thr, hsW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩⟩
      change x5b ⟨plOff5bT cW isRB L + thr, hsW⟩ = true
      rw [hx5b_thr ⟨thr, hthr_lt⟩ hsW]; simp
  · intro r hr
    set dst := B + r.val
    have hgeK : ¬ dst < plOff5cK cW isRB L := by unfold dst; dsimp only [plOff5cK_eq]; omega
    have hltEv : dst < plOff5cEven cW isRB L := by
      unfold dst; dsimp only [plOff5cEven_eq, plOff5cK_eq]; omega
    have hltP0 : dst < plOff5cP0 cW isRB L := by
      unfold dst; dsimp only [plOff5cP0_eq, plOff5cEven_eq, plOff5cK_eq]; omega
    dsimp only [x5c, plStage5cVec]; rw [plS5c_eval_apply]
    have hth : plS5cTh cW isRB L dst = 1 := by dsimp only [plS5cTh_eq]; simp [hltP0]
    have hww : ∀ src : Fin (plWtot cW isRB L), plS5cWW cW isRB L dst src.val =
        if src.val = plOff5bK cW isRB L + r.val then 1 else 0 := fun src => by
      dsimp only [plS5cWW_eq]; simp [hltEv, dst, plOff5cK_eq, B]
    have hsW : plOff5bK cW isRB L + r.val < Wtot := by
      dsimp only [plS5bEnd_eq, plOff5bSz_eq, plOff5bOriN_eq, plOff5bOriP_eq, plOff5bE1_eq,
        plOff5bE0_eq] at h5bW; omega
    rw [Bool.false_xor, hth]; rw [Finset.sum_congr rfl fun src _ => by rw [hww src]]
    rw [pl_sum_single ⟨plOff5bK cW isRB L + r.val, hsW⟩ x5b, hx5b_kred r hsW]
    cases decide (r.val = kRed.val) <;> rfl
  · intro u hu
    set dst := plOff5cEven cW isRB L + u.val
    have hgeK : ¬ dst < plOff5cK cW isRB L := by unfold dst; dsimp only [plOff5cEven_eq]; omega
    have hgeEv : ¬ dst < plOff5cEven cW isRB L := by omega
    have hltP0 : dst < plOff5cP0 cW isRB L := by
      unfold dst; dsimp only [plOff5cP0_eq]; rw [hVL]; omega
    dsimp only [x5c, plStage5cVec]; rw [plS5c_eval_apply]
    have hth : plS5cTh cW isRB L dst = 1 := by dsimp only [plS5cTh_eq]; simp [hltP0]
    have hww : ∀ src : Fin (plWtot cW isRB L), plS5cWW cW isRB L dst src.val =
        if plOff5bSz cW isRB L + u.val * (m + 1) ≤ src.val ∧
            src.val < plOff5bSz cW isRB L + (u.val + 1) * (m + 1) then 1 else 0 := fun src => by
      dsimp only [plS5cWW_eq]; simp [hgeK, hgeEv, hltP0, dst, hmL]
    rw [Bool.false_xor, hth, Finset.sum_congr rfl fun src _ => by rw [hww src],
      pl_sum_ite_one_eq_card]
    refine decide_eq_decide.mpr ?_
    rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
    constructor
    · rintro ⟨src, hsrc⟩
      obtain ⟨_, ⟨h1, h2⟩, hx⟩ := Finset.mem_filter.mp hsrc
      have hclt : src.val - (plOff5bSz cW isRB L + u.val * (m + 1)) < m + 1 := by
        rw [Nat.add_mul, one_mul] at h2; omega
      have hseq : src = ⟨plOff5bSz cW isRB L + (u.val * (m + 1) +
          (src.val - (plOff5bSz cW isRB L + u.val * (m + 1)))), by
            have := src.isLt; dsimp only [L] at *; omega⟩ :=
        Fin.ext (by dsimp; omega)
      change x5b src = true at hx
      rw [hseq, hx5b_sz u ⟨_, hclt⟩] at hx
      have heq := of_decide_eq_true hx; dsimp at heq
      exact ⟨src.val - (plOff5bSz cW isRB L + u.val * (m + 1)), by omega⟩
    · rintro ⟨c, hc⟩
      have hcard_le : (P.graph.componentVertexSet u.val).card ≤ 2 * m := by
        have hsub : P.graph.componentVertexSet u.val ⊆ P.graph.vertices.toFinset :=
          Finset.filter_subset _ _
        calc _ ≤ P.graph.vertices.toFinset.card := Finset.card_le_card hsub
          _ ≤ P.graph.vertices.length := List.toFinset_card_le _
          _ = 2 * m := by rw [P.vertices_eq, List.length_range]
      have hclt : c < m + 1 := by omega
      have hsW : plOff5bSz cW isRB L + (u.val * (m + 1) + c) < Wtot := by
        have h1 := Nat.mul_le_mul_right (m + 1) u.isLt; rw [Nat.succ_mul] at h1
        dsimp only [plS5bEnd_eq] at h5bW; rw [hVL, hmL] at h5bW; omega
      refine ⟨⟨plOff5bSz cW isRB L + (u.val * (m + 1) + c), hsW⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨by dsimp; omega, by dsimp; rw [Nat.add_mul, one_mul]; omega⟩, ?_⟩⟩
      change x5b ⟨plOff5bSz cW isRB L + (u.val * (m + 1) + c), hsW⟩ = true
      rw [hx5b_sz u ⟨c, hclt⟩ hsW]; exact decide_eq_true (by dsimp; omega)

private theorem pl_eval_stage5c_sgn {cW : ℕ} {isRB : Bool} {m : ℕ}
    {P : SimplePlanarGraph m} {isRed : Fin P.graph.edges.length → Bool} {kRed : Fin (m + 1)}
    {W : Fin (planarEcap m) → ℕ} {thr : ℕ} {w : List Bool}
    (hw : ValidPlanarQueryWord cW isRB m P isRed kRed W thr w) :
    let L := w.length
    let Wtot := plWtot cW isRB L
    let mult := plMultL cW isRB L
    let ori := kasteleynOriOfForest P (detBfsDualSpanningForest P)
    let wExp (e : Fin P.graph.edges.length) : ℕ :=
      mult * W ⟨e.val, lt_of_lt_of_le e.isLt P.edges_length_le_ecap⟩ +
        if isRed e = true then 1 else 0
    let x5c : Fin Wtot → Bool := plStage5cVec cW isRB w
    ∀ (kind : Fin 4) (e : Fin (planarEcap m)) (u v : Fin (2 * m)) (d : Fin (plMBL cW isRB L))
      (hdst : plOff5cP0 cW isRB L + (kind.val * plBlk5c cW isRB L +
        (((e.val * (2 * m) + u.val) * (2 * m) + v.val) * plMBL cW isRB L + d.val)) < Wtot),
      x5c ⟨plOff5cP0 cW isRB L + (kind.val * plBlk5c cW isRB L +
          (((e.val * (2 * m) + u.val) * (2 * m) + v.val) * plMBL cW isRB L + d.val)), hdst⟩ =
        decide (∃ he : e.val < P.graph.edges.length,
          wExp ⟨e.val, he⟩ = d.val ∧
          (if kind.val = 0 ∨ kind.val = 2 then
            (P.graph.edges[e.val]'he).1 = u.val ∧ (P.graph.edges[e.val]'he).2 = v.val
          else
            (P.graph.edges[e.val]'he).1 = v.val ∧ (P.graph.edges[e.val]'he).2 = u.val) ∧
          ori ⟨e.val, he⟩ = decide (kind.val = 0 ∨ kind.val = 3)) := by
  classical
  intro L Wtot mult ori wExp x5c kind e u v d hdst
  let x5b : Fin Wtot → Bool := plStage5bVec cW isRB w
  obtain ⟨hmL', _, _, _⟩ := planar_stages14_eval hw
  have hx5b_exp : ∀ (e : Fin (planarEcap m)) (d : Fin (plMBL cW isRB L))
      (hdst : e.val * plMBL cW isRB L + d.val < Wtot),
      x5b ⟨e.val * plMBL cW isRB L + d.val, hdst⟩ =
        decide (∃ he : e.val < P.graph.edges.length, wExp ⟨e.val, he⟩ = d.val) :=
    pl_eval_stage5b_exp hw
  obtain ⟨_, _, hx5b_e0', hx5b_e1', hx5b_ori', _⟩ := pl_eval_stage5b_rest hw
  have hx5b_e0 : ∀ (e : Fin (planarEcap m)) (u : Fin (2 * m))
      (hdst : plOff5bE0 cW isRB L + (e.val * (2 * m) + u.val) < Wtot),
      x5b ⟨plOff5bE0 cW isRB L + (e.val * (2 * m) + u.val), hdst⟩ =
        if he : e.val < P.graph.edges.length then decide ((P.graph.edges[e.val]'he).1 = u.val)
        else false := hx5b_e0'
  have hx5b_e1 : ∀ (e : Fin (planarEcap m)) (v : Fin (2 * m))
      (hdst : plOff5bE1 cW isRB L + (e.val * (2 * m) + v.val) < Wtot),
      x5b ⟨plOff5bE1 cW isRB L + (e.val * (2 * m) + v.val), hdst⟩ =
        if he : e.val < P.graph.edges.length then decide ((P.graph.edges[e.val]'he).2 = v.val)
        else false := hx5b_e1'
  have hx5b_ori : ∀ (e : Fin P.graph.edges.length),
      (∀ hp : plOff5bOriP cW isRB L + e.val < Wtot, x5b ⟨plOff5bOriP cW isRB L + e.val, hp⟩ =
        ori e) ∧
      (∀ hn : plOff5bOriN cW isRB L + e.val < Wtot, x5b ⟨plOff5bOriN cW isRB L + e.val, hn⟩ =
        !(ori e)) := hx5b_ori'
  have hmL : plML cW isRB L = m := hmL'
  have hVL : plVL cW isRB L = 2 * m := by dsimp only [plVL_eq, planarV_eq]; rw [hmL]
  have hEL : plEcapL cW isRB L = planarEcap m := by dsimp only [plEcapL_eq]; rw [hmL]
  have hMBpos : 0 < plMBL cW isRB L := plMBL_pos cW isRB L
  have hVpos : 0 < 2 * m := by have := hw.hm; omega
  have h5bW := (plWtot_all_bounds cW isRB L).2.2.2.2.1
  let MB := plMBL cW isRB L
  set blk := plBlk5c cW isRB L
  set idx := ((e.val * (2 * m) + u.val) * (2 * m) + v.val) * MB + d.val
  set rel := kind.val * blk + idx
  set dst := plOff5cP0 cW isRB L + rel
  have hidx_lt : idx < blk := by
    unfold idx blk; dsimp only [plBlk5c_eq]; rw [hEL, hVL]
    have h1 : e.val * (2 * m) + u.val + 1 ≤ planarEcap m * (2 * m) := by
      have := Nat.mul_le_mul_right (2 * m) e.isLt; rw [Nat.succ_mul] at this; omega
    have h2 : (e.val * (2 * m) + u.val) * (2 * m) + v.val + 1 ≤
        planarEcap m * (2 * m) * (2 * m) := by
      have := Nat.mul_le_mul_right (2 * m) h1; rw [Nat.add_mul, one_mul] at this; omega
    have h3 := Nat.mul_le_mul_right MB h2; rw [Nat.add_mul, one_mul] at h3
    dsimp only [MB] at h3 ⊢; omega
  have hblk_pos : 0 < blk := lt_of_le_of_lt (Nat.zero_le _) hidx_lt
  have hrel_lt : rel < 4 * blk := by
    have h1 := Nat.mul_le_mul_right blk kind.isLt; rw [Nat.succ_mul] at h1; omega
  have hgeK : ¬ dst < plOff5cK cW isRB L := by
    unfold dst; dsimp only [plOff5cP0_eq, plOff5cEven_eq]; omega
  have hgeEv : ¬ dst < plOff5cEven cW isRB L := by unfold dst; dsimp only [plOff5cP0_eq]; omega
  have hgeP0 : ¬ dst < plOff5cP0 cW isRB L := by omega
  have hltEnd : dst < plS5cEnd cW isRB L := by unfold dst; dsimp only [plS5cEnd_eq]; omega
  have hsub : dst - plOff5cP0 cW isRB L = rel := by omega
  have hdk : rel / blk = kind.val := by
    unfold rel; rw [mul_comm kind.val blk, Nat.mul_add_div hblk_pos, Nat.div_eq_of_lt hidx_lt,
      add_zero]
  have hmk : rel % blk = idx := by
    unfold rel; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hidx_lt]
  have hmd : idx % MB = d.val := by
    unfold idx; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d.isLt]
  have hdd : idx / MB = (e.val * (2 * m) + u.val) * (2 * m) + v.val := by
    unfold idx; rw [mul_comm _ MB, Nat.mul_add_div hMBpos, Nat.div_eq_of_lt d.isLt, add_zero]
  have hmv : ((e.val * (2 * m) + u.val) * (2 * m) + v.val) % (2 * m) = v.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]
  have hdv : ((e.val * (2 * m) + u.val) * (2 * m) + v.val) / (2 * m) = e.val * (2 * m) + u.val := by
    rw [mul_comm _ (2 * m), Nat.mul_add_div hVpos, Nat.div_eq_of_lt v.isLt, add_zero]
  have hmu : (e.val * (2 * m) + u.val) % (2 * m) = u.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
  have hdu : (e.val * (2 * m) + u.val) / (2 * m) = e.val := by
    rw [mul_comm e.val (2 * m), Nat.mul_add_div hVpos, Nat.div_eq_of_lt u.isLt, add_zero]
  dsimp only [x5c, plStage5cVec]
  rw [show (⟨plOff5cP0 cW isRB L + (kind.val * plBlk5c cW isRB L +
      (((e.val * (2 * m) + u.val) * (2 * m) + v.val) * plMBL cW isRB L + d.val)), hdst⟩ :
      Fin Wtot) = ⟨dst, hdst⟩ from rfl, plS5c_eval_apply]
  have hth : plS5cTh cW isRB L dst = 4 := by dsimp only [plS5cTh_eq]; simp [hgeP0, hltEnd]
  set u0 := if kind.val = 0 ∨ kind.val = 2 then u else v
  set v0 := if kind.val = 0 ∨ kind.val = 2 then v else u
  set s1 := plOff5bE0 cW isRB L + e.val * (2 * m) + u0.val
  set s2 := plOff5bE1 cW isRB L + e.val * (2 * m) + v0.val
  set s3 := (if kind.val = 0 ∨
    kind.val = 3 then plOff5bOriP cW isRB L else plOff5bOriN cW isRB L) + e.val
  set s4 := e.val * MB + d.val
  have hu0v : (if kind.val = 0 ∨ kind.val = 2 then u.val else v.val) = u0.val := by
    unfold u0; split_ifs <;> rfl
  have hv0v : (if kind.val = 0 ∨ kind.val = 2 then v.val else u.val) = v0.val := by
    unfold v0; split_ifs <;> rfl
  have hdk' : rel / plBlk5c cW isRB L = kind.val := hdk
  have hmk' : rel % plBlk5c cW isRB L = idx := hmk
  have hmd' : idx % plMBL cW isRB L = d.val := hmd
  have hdd' : idx / plMBL cW isRB L = (e.val * (2 * m) + u.val) * (2 * m) + v.val := hdd
  have hww : ∀ src : Fin (plWtot cW isRB L), plS5cWW cW isRB L dst src.val =
      if src.val = s1 ∨ src.val = s2 ∨ src.val = s3 ∨ src.val = s4 then 1 else 0 := fun src => by
    dsimp only [plS5cWW_eq]
    simp only [hgeK, hgeEv, hgeP0, hltEnd, ↓reduceIte, hsub, hdk', hmk', hmd', hdd', hVL, hmv, hdv,
      hmu, hdu, hu0v, hv0v, s1, s2, s3, s4, MB]
  have h4lt1 : s4 < plOff5bT cW isRB L := by
    unfold s4; dsimp only [plOff5bT_eq]; rw [hEL]
    have h1 := Nat.mul_le_mul_right MB e.isLt; rw [Nat.succ_mul] at h1
    dsimp only [MB] at h1 ⊢; omega
  have h1lt2 : s1 < plOff5bE1 cW isRB L := by
    unfold s1; dsimp only [plOff5bE1_eq]; rw [hEL, hVL]
    have h1 := Nat.mul_le_mul_right (2 * m) e.isLt; rw [Nat.succ_mul] at h1; omega
  have h2lt3 : s2 < plOff5bOriP cW isRB L := by
    unfold s2; dsimp only [plOff5bOriP_eq]; rw [hEL, hVL]
    have h1 := Nat.mul_le_mul_right (2 * m) e.isLt; rw [Nat.succ_mul] at h1; omega
  have h3ltSz : s3 < plOff5bSz cW isRB L := by
    unfold s3; dsimp only [plOff5bSz_eq, plOff5bOriN_eq]; rw [hEL]; split_ifs <;> omega
  have hs1_W : s1 < Wtot := by
    dsimp only [plS5bEnd_eq, plOff5bSz_eq, plOff5bOriN_eq, plOff5bOriP_eq] at h5bW; omega
  have hs2_W : s2 < Wtot := by dsimp only [plS5bEnd_eq, plOff5bSz_eq, plOff5bOriN_eq] at h5bW; omega
  have hs3_W : s3 < Wtot := by dsimp only [plS5bEnd_eq] at h5bW; omega
  have hs4_W : s4 < Wtot := by
    dsimp only [plS5bEnd_eq, plOff5bSz_eq, plOff5bOriN_eq, plOff5bOriP_eq, plOff5bE1_eq,
      plOff5bE0_eq, plOff5bK_eq] at h5bW; omega
  have hs4_lt_s1 : s4 < s1 := by unfold s1; dsimp only [plOff5bE0_eq, plOff5bK_eq]; omega
  have hs1_lt_s2 : s1 < s2 := by unfold s2; omega
  have hs2_lt_s3 : s2 < s3 := by unfold s3; dsimp only [plOff5bOriN_eq]; split_ifs <;> omega
  rw [Bool.false_xor, hth]; rw [Finset.sum_congr rfl fun src _ => by rw [hww src]]
  have hsum4 := pl_sum_four
    (s1 := ⟨s1, hs1_W⟩) (s2 := ⟨s2, hs2_W⟩) (s3 := ⟨s3, hs3_W⟩) (s4 := ⟨s4, hs4_W⟩)
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) x5b
  dsimp only at hsum4
  rw [hsum4]
  have hx4' : x5b ⟨s4, hs4_W⟩ =
      decide (∃ he : e.val < P.graph.edges.length, wExp ⟨e.val, he⟩ = d.val) :=
    hx5b_exp e d hs4_W
  have hx1' : x5b ⟨s1, hs1_W⟩ =
      if he : e.val < P.graph.edges.length then decide ((P.graph.edges[e.val]'he).1 = u0.val)
      else false := by
    have heq : (⟨s1, hs1_W⟩ : Fin Wtot) = ⟨plOff5bE0 cW isRB L + (e.val * (2 * m) + u0.val),
        by have := hs1_W; unfold s1 at this; omega⟩ := Fin.ext (by dsimp [s1]; omega)
    rw [heq]; exact hx5b_e0 e u0 _
  have hx2' : x5b ⟨s2, hs2_W⟩ =
      if he : e.val < P.graph.edges.length then decide ((P.graph.edges[e.val]'he).2 = v0.val)
      else false := by
    have heq : (⟨s2, hs2_W⟩ : Fin Wtot) = ⟨plOff5bE1 cW isRB L + (e.val * (2 * m) + v0.val),
        by have := hs2_W; unfold s2 at this; omega⟩ := Fin.ext (by dsimp [s2]; omega)
    rw [heq]; exact hx5b_e1 e v0 _
  rw [hx1', hx2', hx4']
  by_cases he : e.val < P.graph.edges.length
  · have hx3' : x5b ⟨s3, hs3_W⟩ =
        decide (ori ⟨e.val, he⟩ = decide (kind.val = 0 ∨ kind.val = 3)) := by
      by_cases hk03 : kind.val = 0 ∨ kind.val = 3
      · have hs3' : plOff5bOriP cW isRB L + e.val < Wtot := by
          have := hs3_W; dsimp only [s3] at this; simp only [hk03, ↓reduceIte] at this; exact this
        have h3eq : (⟨s3, hs3_W⟩ : Fin Wtot) = ⟨plOff5bOriP cW isRB L + e.val, hs3'⟩ :=
          Fin.ext (by dsimp only [s3]; rw [ite_eq_left hk03])
        rw [h3eq, (hx5b_ori ⟨e.val, he⟩).1 hs3', decide_eq_true hk03]
        cases ori ⟨e.val, he⟩ <;> rfl
      · have hs3' : plOff5bOriN cW isRB L + e.val < Wtot := by
          have := hs3_W; dsimp only [s3] at this; simp only [hk03, ↓reduceIte] at this; exact this
        have h3eq : (⟨s3, hs3_W⟩ : Fin Wtot) = ⟨plOff5bOriN cW isRB L + e.val, hs3'⟩ :=
          Fin.ext (by dsimp only [s3]; rw [ite_eq_right hk03])
        rw [h3eq, (hx5b_ori ⟨e.val, he⟩).2 hs3', decide_eq_false hk03]
        cases ori ⟨e.val, he⟩ <;> rfl
    rw [hx3']
    simp only [he, ↓reduceDIte, exists_true_left]
    have hpair_iff : ((P.graph.edges[e.val]'he).1 = u0.val ∧
      (P.graph.edges[e.val]'he).2 = v0.val) ↔
        (if kind.val = 0 ∨ kind.val = 2 then
          (P.graph.edges[e.val]'he).1 = u.val ∧ (P.graph.edges[e.val]'he).2 = v.val
        else
          (P.graph.edges[e.val]'he).1 = v.val ∧ (P.graph.edges[e.val]'he).2 = u.val) := by
      unfold u0 v0; split_ifs <;> rfl
    refine decide_eq_decide.mpr ?_
    rw [← hpair_iff]
    have hb : ∀ b : Bool, b.toNat ≤ 1 := fun b => by cases b <;> decide
    have h1 := hb (decide ((P.graph.edges[e.val]'he).1 = u0.val))
    have h2 := hb (decide ((P.graph.edges[e.val]'he).2 = v0.val))
    have h3 := hb (decide (ori ⟨e.val, he⟩ = decide (kind.val = 0 ∨ kind.val = 3)))
    have h4 := hb (decide (wExp ⟨e.val, he⟩ = d.val))
    constructor
    · intro hge
      exact ⟨of_decide_eq_true (Bool.toNat_eq_one.mp (by omega)),
        ⟨of_decide_eq_true (Bool.toNat_eq_one.mp (by omega)),
         of_decide_eq_true (Bool.toNat_eq_one.mp (by omega))⟩,
        of_decide_eq_true (Bool.toNat_eq_one.mp (by omega))⟩
    · rintro ⟨h4', ⟨h1', h2'⟩, h3'⟩
      simp [h1', h2', h3', h4']
  · have h4f : decide (∃ he' : e.val < P.graph.edges.length, wExp ⟨e.val, he'⟩ = d.val) = false :=
      decide_eq_false fun ⟨he', _⟩ => he he'
    have hrhs : decide (∃ he' : e.val < P.graph.edges.length, wExp ⟨e.val, he'⟩ = d.val ∧
        (if kind.val = 0 ∨ kind.val = 2 then
          (P.graph.edges[e.val]'he').1 = u.val ∧ (P.graph.edges[e.val]'he').2 = v.val
        else (P.graph.edges[e.val]'he').1 = v.val ∧ (P.graph.edges[e.val]'he').2 = u.val) ∧
        ori ⟨e.val, he'⟩ = decide (kind.val = 0 ∨ kind.val = 3)) = false :=
      decide_eq_false fun ⟨he', _⟩ => he he'
    rw [hrhs, h4f]
    simp only [he, ↓reduceDIte, Bool.toNat_false, zero_add, add_zero]
    have h3le : (x5b ⟨s3, hs3_W⟩).toNat ≤ 1 := by cases x5b ⟨s3, hs3_W⟩ <;> decide
    exact decide_eq_false (by omega)

private theorem pl_eval_stage6_carry {cW : ℕ} {isRB : Bool} {m : ℕ}
    {P : SimplePlanarGraph m} {isRed : Fin P.graph.edges.length → Bool} {kRed : Fin (m + 1)}
    {W : Fin (planarEcap m) → ℕ} {thr : ℕ} {w : List Bool}
    (hw : ValidPlanarQueryWord cW isRB m P isRed kRed W thr w) :
    let L := w.length
    let Wtot := plWtot cW isRB L
    let B := plBL cW isRB L
    let mult := plMultL cW isRB L
    let x6 : Fin Wtot → Bool := plStage6Vec cW isRB w
    (∀ (t : Fin B) (ht : t.val < Wtot), x6 ⟨t.val, ht⟩ = decide (t.val ≤ thr)) ∧
    (∀ (r : Fin mult) (hr : B + r.val < Wtot), x6 ⟨B + r.val, hr⟩ = decide (r.val = kRed.val)) ∧
    (∀ (he : B + mult < Wtot),
      x6 ⟨B + mult, he⟩ =
        let _ := Classical.propDecidable
        decide (∀ u : Fin (2 * m),
          Even (P.graph.componentVertexSet u.val).card)) := by
  classical
  intro L Wtot B mult x6
  let x5c : Fin Wtot → Bool := plStage5cVec cW isRB w
  obtain ⟨hmL', _, _, _⟩ := planar_stages14_eval hw
  obtain ⟨hx5c_thr', hx5c_kred', hx5c_even'⟩ := pl_eval_stage5c_basic hw
  have hx5c_thr : ∀ (t : Fin B) (ht : t.val < Wtot), x5c ⟨t.val, ht⟩ = decide (t.val ≤ thr) :=
    hx5c_thr'
  have hx5c_kred : ∀ (r : Fin mult) (hr : B + r.val < Wtot),
      x5c ⟨B + r.val, hr⟩ = decide (r.val = kRed.val) := hx5c_kred'
  have hx5c_even : ∀ (u : Fin (2 * m)) (hu : plOff5cEven cW isRB L + u.val < Wtot),
      x5c ⟨plOff5cEven cW isRB L + u.val, hu⟩ =
        decide (Even (P.graph.componentVertexSet u.val).card) := hx5c_even'
  have hmL : plML cW isRB L = m := hmL'
  have hVL : plVL cW isRB L = 2 * m := by dsimp only [plVL_eq, planarV_eq]; rw [hmL]
  have h5cW := (plWtot_all_bounds cW isRB L).2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hlt : t.val < B + mult := by omega
    dsimp only [x6, plStage6Vec]; rw [plS6_eval_apply]
    have hneg : plS6Neg cW isRB L t.val = false := by
      dsimp only [plS6Neg_eq, plCarry6L_eq]; simp [show ¬ B + mult + 1 ≤ t.val by omega, B, mult]
    have hth : plS6Th cW isRB L t.val = 1 := by dsimp only [plS6Th_eq]; simp [hlt, B, mult]
    have hww : ∀ src : Fin (plWtot cW isRB L),
        plS6WW cW isRB L t.val src.val = if src.val = t.val then 1 else 0 :=
      fun src => by dsimp only [plS6WW_eq]; simp [hlt, B, mult]
    rw [hneg, Bool.false_xor, hth]; rw [Finset.sum_congr rfl fun src _ => by rw [hww src]]
    rw [pl_sum_single ⟨t.val, ht⟩ x5c, hx5c_thr t ht]; cases decide (t.val ≤ thr) <;> rfl
  · intro r hr
    have hlt : B + r.val < B + mult := by omega
    dsimp only [x6, plStage6Vec]; rw [plS6_eval_apply]
    have hneg : plS6Neg cW isRB L (B + r.val) = false := by
      dsimp only [plS6Neg_eq, plCarry6L_eq]; simp [show ¬ B + mult + 1 ≤
        B + r.val by omega, B, mult]
    have hth : plS6Th cW isRB L (B + r.val) = 1 := by dsimp only [plS6Th_eq]; simp [hlt, B, mult]
    have hww : ∀ src : Fin (plWtot cW isRB L), plS6WW cW isRB L (B + r.val) src.val =
        if src.val = B + r.val then 1 else 0 :=
          fun src => by dsimp only [plS6WW_eq]; simp [hlt, B, mult]
    rw [hneg, Bool.false_xor, hth]; rw [Finset.sum_congr rfl fun src _ => by rw [hww src]]
    rw [pl_sum_single ⟨B + r.val, hr⟩ x5c, hx5c_kred r hr]; cases decide (r.val = kRed.val) <;> rfl
  · intro he
    dsimp only [x6, plStage6Vec]; rw [plS6_eval_apply]
    have hneg : plS6Neg cW isRB L (B + mult) = false := by
      dsimp only [plS6Neg_eq, plCarry6L_eq]; simp [show ¬ B + mult + 1 ≤ B + mult by omega, B, mult]
    have hth : plS6Th cW isRB L (B + mult) = 2 * m := by dsimp only [plS6Th_eq]; simp [hVL, B, mult]
    have hww : ∀ src : Fin (plWtot cW isRB L), plS6WW cW isRB L (B + mult) src.val =
        if plOff5cEven cW isRB L ≤ src.val ∧ src.val < plOff5cP0 cW isRB L then 1 else 0 :=
      fun src => by dsimp only [plS6WW_eq]; simp [B, mult]
    rw [hneg, Bool.false_xor, hth]; rw [Finset.sum_congr rfl fun src _ => by rw [hww src]]
    let g : Fin (2 * m) → Fin Wtot := fun u =>
      ⟨plOff5cEven cW isRB L +
        u.val, by dsimp only [plS5cEnd_eq, plOff5cP0_eq] at h5cW; rw [hVL] at h5cW; omega⟩
    have hginj : Function.Injective g := fun a b h => Fin.ext (by
      have hv := congrArg Fin.val h; dsimp only [g] at hv; omega)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g))]
    · rw [Finset.sum_image (fun a _ b _ h => hginj h)]
      have hterm : ∀ u : Fin (2 * m),
          (if plOff5cEven cW isRB L ≤ (g u).val ∧ (g u).val < plOff5cP0 cW isRB L then 1 else 0) *
            (plStage5cVec cW isRB w (g u)).toNat =
          if Even (P.graph.componentVertexSet u.val).card then 1 else 0 := fun u => by
        have hrg : plOff5cEven cW isRB L ≤ (g u).val ∧ (g u).val < plOff5cP0 cW isRB L := by
          dsimp only [g]; dsimp only [plOff5cP0_eq]; rw [hVL]; omega
        change (if plOff5cEven cW isRB L ≤ (g u).val ∧ (g u).val < plOff5cP0 cW isRB L
          then 1 else 0) * (x5c (g u)).toNat = _
        rw [ite_eq_left hrg, one_mul, hx5c_even u (g u).isLt]
        by_cases h : Even (P.graph.componentVertexSet u.val).card <;> simp [h]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range
        (fun k => if Even (P.graph.componentVertexSet k).card then 1 else 0) (2 * m)]
      refine decide_eq_decide.mpr ?_
      rw [pl_sum_range_eq_iff (2 * m)
        (fun k => Even (P.graph.componentVertexSet k).card)]
      exact ⟨fun h u => h u.val u.isLt, fun h k hk => h ⟨k, hk⟩⟩
    · intro src _ hnot
      by_cases hrg : plOff5cEven cW isRB L ≤ src.val ∧ src.val < plOff5cP0 cW isRB L
      · exfalso; apply hnot
        have hlt : src.val - plOff5cEven cW isRB L < 2 * m := by
          dsimp only [plOff5cP0_eq] at hrg; rw [hVL] at hrg; omega
        exact Finset.mem_image.mpr ⟨⟨src.val - plOff5cEven cW isRB L, hlt⟩, Finset.mem_univ _,
          Fin.ext (by dsimp only [g]; omega)⟩
      · simp [hrg]

private theorem pl_eval_stage6_mat {cW : ℕ} {isRB : Bool} {m : ℕ}
    {P : SimplePlanarGraph m} {isRed : Fin P.graph.edges.length → Bool} {kRed : Fin (m + 1)}
    {W : Fin (planarEcap m) → ℕ} {thr : ℕ} {w : List Bool}
    (hw : ValidPlanarQueryWord cW isRB m P isRed kRed W thr w) :
    let L := w.length
    let Wtot := plWtot cW isRB L
    let mult := plMultL cW isRB L
    let Ddeg := plDdegL cW isRB L
    let ori := kasteleynOriOfForest P (detBfsDualSpanningForest P)
    let wExp (e : Fin P.graph.edges.length) : ℕ :=
      mult * W ⟨e.val, lt_of_lt_of_le e.isLt P.edges_length_le_ecap⟩ +
        if isRed e = true then 1 else 0
    let x6 : Fin Wtot → Bool := plStage6Vec cW isRB w
    ∀ (p : ℕ) (hp_le : p ≤ plPmaxL cW isRB L) (_ : p.Prime) (_ : 2 * Ddeg < p),
      EncodesPolyMat (D := 3 * Ddeg)
        (kasteleynMatrix P ori (fun e => (X : (ZMod p)[X]) ^ wExp e))
        (fun wi : Fin (berkDetWidth p (2 * m) (3 * Ddeg)) =>
          x6 ⟨plCarry6L cW isRB L + p * plCopyWL cW isRB L + wi.val, by
            have hPS := (plWtot_all_bounds cW isRB L).2.2.2.2.2.2.1
            have hVL : plVL cW isRB L = 2 * m := by
              dsimp only [plVL_eq, planarV_eq]; rw [(planar_stages14_eval hw).1]
            have hle : berkDetWidth p (2 * m) (3 * Ddeg) ≤ plCopyWL cW isRB L := by
              dsimp only [plCopyWL_eq, parSqrtCopyW_eq]; rw [hVL]
              exact (berkDetWidth_mono_p (hp_le.trans (le_max_left _ 2))).trans (le_max_left _ _)
            have hmul := LayeredBlock.mul_add_lt_mul (K := plPmaxL cW isRB L + 1)
              (W := plCopyWL cW isRB L) (Nat.lt_succ_of_le hp_le) (lt_of_lt_of_le wi.isLt hle)
            dsimp only [plPSWL_eq, parSqrtWidth_eq] at hPS
            have hcw : plCopyWL cW isRB L =
                parSqrtCopyW (plPmaxL cW isRB L) (plVL cW isRB L) (plDdegL cW isRB L) := rfl
            rw [hcw] at hmul ⊢; omega⟩) := by
  classical
  intro L Wtot mult Ddeg ori wExp x6 p hp_le hp hpD
  let x5c : Fin Wtot → Bool := plStage5cVec cW isRB w
  obtain ⟨hmL', _, _, _⟩ := planar_stages14_eval hw
  have hx5c_sgn : ∀ (kind : Fin 4) (e : Fin (planarEcap m)) (u v : Fin (2 * m))
      (d : Fin (plMBL cW isRB L))
      (hdst : plOff5cP0 cW isRB L + (kind.val * plBlk5c cW isRB L +
        (((e.val * (2 * m) + u.val) * (2 * m) + v.val) * plMBL cW isRB L + d.val)) < Wtot),
      x5c ⟨plOff5cP0 cW isRB L + (kind.val * plBlk5c cW isRB L +
          (((e.val * (2 * m) + u.val) * (2 * m) + v.val) * plMBL cW isRB L + d.val)), hdst⟩ =
        decide (∃ he : e.val < P.graph.edges.length,
          wExp ⟨e.val, he⟩ = d.val ∧
          (if kind.val = 0 ∨ kind.val = 2 then
            (P.graph.edges[e.val]'he).1 = u.val ∧ (P.graph.edges[e.val]'he).2 = v.val
          else
            (P.graph.edges[e.val]'he).1 = v.val ∧ (P.graph.edges[e.val]'he).2 = u.val) ∧
          ori ⟨e.val, he⟩ = decide (kind.val = 0 ∨ kind.val = 3)) := pl_eval_stage5c_sgn hw
  have hmL : plML cW isRB L = m := hmL'
  let bW := plBWL cW isRB L
  let B := plBL cW isRB L
  have hVL : plVL cW isRB L = 2 * m := by dsimp only [plVL_eq, planarV_eq]; rw [hmL]
  have hEL : plEcapL cW isRB L = planarEcap m := by dsimp only [plEcapL_eq]; rw [hmL]
  have hBWL : bW = srchBFn (planarEcap m) (planarInBits cW m) := by
    unfold bW; dsimp only [plBWL_eq, plBInL_eq]; rw [hmL, hEL]
  have hMult_eq : mult = if isRB then m + 1 else 1 := by
    unfold mult; dsimp only [plMultL_eq]; rw [hmL]
  have hMpos : 0 < mult := plMultL_pos cW isRB L
  have hMBpos : 0 < plMBL cW isRB L := plMBL_pos cW isRB L
  have hVpos : 0 < 2 * m := by have := hw.hm; omega
  have hE_le : P.graph.edges.length ≤ planarEcap m := P.edges_length_le_ecap
  have hW_all := plWtot_all_bounds cW isRB L
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  classical
  have hDdeg_ge : 7 ≤ Ddeg := by
    have h3 := plBWL_ge_three cW isRB L
    have h8 : 8 ≤ B := calc 8 = 2 ^ 3 := rfl
      _ ≤ 2 ^ bW := Nat.pow_le_pow_right (by omega) h3
    have hm1 : 1 ≤ mult := hMpos
    have hmb8 : 8 ≤ plMBL cW isRB L := by
      dsimp only [plMBL_eq]; dsimp only [B, mult] at h8 hm1; nlinarith
    unfold Ddeg; dsimp only [plDdegL_eq]; omega
  have hp_gt2 : 2 < p := by omega
  intro i j d c hwi
  let D3 := 3 * Ddeg + 1
  set wi := polyMatWire (2 * m) (3 * Ddeg) p i.val j.val d.val c.val
  set dst := plCarry6L cW isRB L + p * plCopyWL cW isRB L + wi
  have hwi_eq : wi = ((i.val * (2 * m) + j.val) * D3 + d.val) * p + c.val := rfl
  have hwi_lt_copy : wi < plCopyWL cW isRB L := by
    have hle : berkDetWidth p (2 * m) (3 * Ddeg) ≤ plCopyWL cW isRB L := by
      dsimp only [plCopyWL_eq, parSqrtCopyW_eq]; rw [hVL]
      exact (berkDetWidth_mono_p (hp_le.trans (le_max_left _ 2))).trans (le_max_left _ _)
    exact lt_of_lt_of_le hwi hle
  have hwi_lt_lim : wi < 2 * m * (2 * m) * D3 * p := by
    rw [hwi_eq]
    have h1 : i.val * (2 * m) + j.val + 1 ≤ 2 * m * (2 * m) := by
      have := Nat.mul_le_mul_right (2 * m) i.isLt; rw [Nat.succ_mul] at this; omega
    have h2 : (i.val * (2 * m) + j.val) * D3 + d.val + 1 ≤ 2 * m * (2 * m) * D3 := by
      have := Nat.mul_le_mul_right D3 h1; rw [Nat.add_mul, one_mul] at this; omega
    have h3 := Nat.mul_le_mul_right p h2; rw [Nat.add_mul, one_mul] at h3; omega
  have hdst_lt_ps : dst < plPSWL cW isRB L := by
    unfold dst; dsimp only [plPSWL_eq, parSqrtWidth_eq]
    have hmul := LayeredBlock.mul_add_lt_mul (K := plPmaxL cW isRB L + 1)
      (W := plCopyWL cW isRB L) (Nat.lt_succ_of_le hp_le) hwi_lt_copy
    have hcw : plCopyWL cW isRB L =
        parSqrtCopyW (plPmaxL cW isRB L) (plVL cW isRB L) (plDdegL cW isRB L) := rfl
    rw [hcw] at hmul ⊢; omega
  have hgeBM : ¬ dst < B + mult := by unfold dst; dsimp only [plCarry6L_eq]; omega
  have hneBM : dst ≠ B + mult := by unfold dst; dsimp only [plCarry6L_eq]; omega
  have hgeCarry : plCarry6L cW isRB L ≤ dst := by omega
  have hsub : dst - plCarry6L cW isRB L = p * plCopyWL cW isRB L + wi := by omega
  have hdivCW : (dst - plCarry6L cW isRB L) / plCopyWL cW isRB L = p := by
    rw [hsub, mul_comm p, Nat.mul_add_div (plCopyWL_pos cW isRB L),
      Nat.div_eq_of_lt hwi_lt_copy, add_zero]
  have hmodCW : (dst - plCarry6L cW isRB L) % plCopyWL cW isRB L = wi := by
    rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hwi_lt_copy]
  have hep : effPrime p = p := effPrime_of_prime hp
  have hmodP : wi % p = c.val := by
    rw [hwi_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.isLt]
  have hdivP : wi / p = (i.val * (2 * m) + j.val) * D3 + d.val := by
    rw [hwi_eq, mul_comm _ p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt c.isLt, add_zero]
  have hmodD3 : ((i.val * (2 * m) + j.val) * D3 + d.val) % D3 = d.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d.isLt]
  have hdivD3 : ((i.val * (2 * m) + j.val) * D3 + d.val) / D3 = i.val * (2 * m) + j.val := by
    rw [mul_comm _ D3, Nat.mul_add_div (by unfold D3; omega), Nat.div_eq_of_lt d.isLt, add_zero]
  have hdivV : (i.val * (2 * m) + j.val) / (2 * m) = i.val := by
    rw [mul_comm i.val (2 * m), Nat.mul_add_div hVpos, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmodV : (i.val * (2 * m) + j.val) % (2 * m) = j.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  dsimp only [x6, plStage6Vec]
  rw [show (⟨plCarry6L cW isRB L + p * plCopyWL cW isRB L + wi, _⟩ : Fin Wtot) =
      ⟨dst, by
        have hPS := (plWtot_all_bounds cW isRB L).2.2.2.2.2.2.1
        exact lt_of_lt_of_le hdst_lt_ps hPS⟩ from rfl,
    plS6_eval_apply]
  have hmat_coeff : ∀ (dt : Dart P.graph), wExp dt.1 < plMBL cW isRB L := fun dt => by
    have h1 : W ⟨dt.1.val, lt_of_lt_of_le dt.1.isLt hE_le⟩ < B := by
      change _ < 2 ^ bW; rw [hBWL]; exact hw.hW_lt _
    have h2 : (if isRed dt.1 = true then 1 else 0) < mult := by
      cases isRB with
      | false => simp [hMult_eq, (hw.hred0 rfl).1 dt.1]
      | true => have := hw.hm; simp [hMult_eq]; split_ifs <;> omega
    have h3 := Nat.mul_le_mul_left mult h1
    rw [Nat.mul_succ] at h3
    unfold wExp; dsimp only [plMBL_eq]; dsimp only [B, mult] at h1 h2 h3 ⊢; omega
  have hD3 : 3 * plDdegL cW isRB L + 1 = D3 := rfl
  have hgeBM' : ¬ dst < plBL cW isRB L + plMultL cW isRB L := hgeBM
  have hneBM' : dst ≠ plBL cW isRB L + plMultL cW isRB L := hneBM
  by_cases hdMB : d.val < plMBL cW isRB L
  · have hneg_val : plS6Neg cW isRB L dst = decide (c.val = 0) := by
      dsimp only [plS6Neg_eq]
      simp only [hgeCarry, hdst_lt_ps, and_self, ↓reduceIte, hdivCW, hmodCW, hep, hVL, hD3,
        hwi_lt_lim, hmodP, hdivP, hmodD3, hdMB, true_and]
    have hth_val : plS6Th cW isRB L dst = 1 := by
      dsimp only [plS6Th_eq]
      simp only [hgeBM', hneBM', hdst_lt_ps, ↓reduceIte, hdivCW, hmodCW, hep, hVL, hD3,
        hwi_lt_lim, hmodP, hdivP, hmodD3, show ¬ plMBL cW isRB L ≤ d.val by omega, false_and]
    rw [hneg_val, hth_val]
    have hsrc_char : ∀ (predK : ℕ → Prop) [DecidablePred predK],
        (1 ≤ ∑ src : Fin Wtot,
          (if plOff5cP0 cW isRB L ≤ src.val ∧ src.val < plS5cEnd cW isRB L ∧
              let srel := src.val - plOff5cP0 cW isRB L
              let skind := srel / plBlk5c cW isRB L
              let sidx := srel % plBlk5c cW isRB L
              ((sidx / plMBL cW isRB L) / (2 * m)) % (2 * m) = i.val ∧
              (sidx / plMBL cW isRB L) % (2 * m) = j.val ∧
              sidx % plMBL cW isRB L = d.val ∧ predK skind
          then 1 else 0) * (x5c src).toNat) ↔
        ∃ (dt : Dart P.graph), dt.vertex = i.val ∧ dt.reverse.vertex = j.val ∧
          wExp dt.1 = d.val ∧
          ∃ k : Fin 4, predK k.val ∧
            (if k.val = 0 ∨ k.val = 2 then dt.2 = false else dt.2 = true) ∧
            ori dt.1 = decide (k.val = 0 ∨ k.val = 3) := by
      intro predK _
      rw [pl_sum_ite_one_eq_card, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
      set MB := plMBL cW isRB L; set blk := plBlk5c cW isRB L
      have hblk_pos : 0 < blk := by
        unfold blk; dsimp only [plBlk5c_eq]; rw [hEL, hVL]; dsimp only [planarEcap_eq]; have :=
          hw.hm; positivity
      constructor
      · rintro ⟨src, hsrc⟩
        obtain ⟨_, ⟨hlo, hhi, hsi, hsj, hsd, hpk⟩, hx⟩ := Finset.mem_filter.mp hsrc
        set srel := src.val - plOff5cP0 cW isRB L
        have hsrel_lt : srel < 4 * blk := by unfold srel; dsimp only [plS5cEnd_eq] at hhi; omega
        have hsk_lt : srel / blk < 4 := Nat.div_lt_of_lt_mul (mul_comm 4 blk ▸ hsrel_lt)
        set sk := srel / blk; set sidx := srel % blk
        have hsidx_lt : sidx < blk := Nat.mod_lt _ hblk_pos
        have hq1_lt : sidx / MB < planarEcap m * (2 * m) * (2 * m) := by
          unfold blk at hsidx_lt; dsimp only [plBlk5c_eq] at hsidx_lt; rw [hEL, hVL] at hsidx_lt
          exact Nat.div_lt_of_lt_mul (mul_comm _ MB ▸ hsidx_lt)
        have hq2_lt : (sidx / MB) / (2 * m) < planarEcap m * (2 * m) :=
          Nat.div_lt_of_lt_mul (mul_comm _ (2 * m) ▸ hq1_lt)
        have he_lt : ((sidx / MB) / (2 * m)) / (2 * m) < planarEcap m :=
          Nat.div_lt_of_lt_mul (mul_comm _ (2 * m) ▸ hq2_lt)
        let e : Fin (planarEcap m) := ⟨((sidx / MB) / (2 * m)) / (2 * m), he_lt⟩
        have hsidx_eq : sidx = ((e.val * (2 * m) + i.val) * (2 * m) + j.val) * MB + d.val := by
          have e1 := Nat.div_add_mod sidx MB
          have e2 := Nat.div_add_mod (sidx / MB) (2 * m)
          have e3 := Nat.div_add_mod ((sidx / MB) / (2 * m)) (2 * m)
          rw [hsi] at e3; rw [hsj] at e2; rw [hsd] at e1
          calc sidx = MB * (sidx / MB) + d.val := e1.symm
            _ = MB * (2 * m * ((sidx / MB) / (2 * m)) + j.val) + d.val := by rw [e2]
            _ = MB * (2 * m * (2 * m * e.val + i.val) + j.val) + d.val := by
                dsimp only [e]; rw [e3]
            _ = ((e.val * (2 * m) + i.val) * (2 * m) + j.val) * MB + d.val := by ring
        have hsrel_eq : srel = sk * blk + sidx := by
          rw [mul_comm]; exact (Nat.div_add_mod srel blk).symm
        have hsrc_val : src.val = plOff5cP0 cW isRB L + (sk * blk +
            (((e.val * (2 * m) + i.val) * (2 * m) + j.val) * MB + d.val)) := by
          rw [← hsidx_eq, ← hsrel_eq]; dsimp only [srel]; omega
        have hsrc_eq : src = ⟨plOff5cP0 cW isRB L + (sk * blk +
            (((e.val * (2 * m) + i.val) * (2 * m) + j.val) * MB + d.val)), by
              rw [← hsrc_val]; exact src.isLt⟩ := Fin.ext hsrc_val
        rw [hsrc_eq, hx5c_sgn ⟨sk, hsk_lt⟩ e i j ⟨d.val, hdMB⟩] at hx
        obtain ⟨he, hwE, hends, hori⟩ := of_decide_eq_true hx
        by_cases hk02 : sk = 0 ∨ sk = 2
        · simp only [hk02, ↓reduceIte] at hends
          refine ⟨(⟨e.val, he⟩, false), ?_, ?_, hwE, ⟨sk, hsk_lt⟩, hpk, by simp [hk02], hori⟩
          · have hv := Dart.edge_eq_vertices (G := P.graph) ⟨e.val, he⟩
            have := congrArg Prod.fst hv; exact this.symm.trans hends.1
          · have hv := Dart.edge_eq_vertices (G := P.graph) ⟨e.val, he⟩
            have := congrArg Prod.snd hv; exact this.symm.trans hends.2
        · simp only [hk02, ↓reduceIte] at hends
          refine ⟨(⟨e.val, he⟩, true), ?_, ?_, hwE, ⟨sk, hsk_lt⟩, hpk, by simp [hk02], hori⟩
          · have hv := Dart.edge_eq_vertices (G := P.graph) ⟨e.val, he⟩
            have := congrArg Prod.snd hv; exact this.symm.trans hends.2
          · have hv := Dart.edge_eq_vertices (G := P.graph) ⟨e.val, he⟩
            have := congrArg Prod.fst hv; exact this.symm.trans hends.1
      · rintro ⟨dt, hdtu, hdtv, hwE, k, hpk, hkb, hori⟩
        have he_ec : dt.1.val < planarEcap m := lt_of_lt_of_le dt.1.isLt hE_le
        set idx := ((dt.1.val * (2 * m) + i.val) * (2 * m) + j.val) * MB + d.val
        have hidx_lt : idx < blk := by
          unfold idx blk; dsimp only [plBlk5c_eq]; rw [hEL, hVL]
          have h1 : dt.1.val * (2 * m) + i.val + 1 ≤ planarEcap m * (2 * m) := by
            have := Nat.mul_le_mul_right (2 * m) he_ec; rw [Nat.succ_mul] at this; omega
          have h2 : (dt.1.val * (2 * m) + i.val) * (2 * m) + j.val + 1 ≤
              planarEcap m * (2 * m) * (2 * m) := by
            have := Nat.mul_le_mul_right (2 * m) h1; rw [Nat.add_mul, one_mul] at this; omega
          have h3 := Nat.mul_le_mul_right MB h2; rw [Nat.add_mul, one_mul] at h3
          dsimp only [MB] at h3 ⊢; omega
        set s0 := plOff5cP0 cW isRB L + (k.val * blk + idx)
        have hs0_lt : s0 < plS5cEnd cW isRB L := by
          unfold s0; dsimp only [plS5cEnd_eq]
          have h1 := Nat.mul_le_mul_right blk k.isLt; rw [Nat.succ_mul] at h1; omega
        have hs0_W : s0 < Wtot := lt_of_lt_of_le hs0_lt hW_all.2.2.2.2.2.1
        refine ⟨⟨s0, hs0_W⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
        · have hsub0 : s0 - plOff5cP0 cW isRB L = k.val * blk + idx := by omega
          have hd0 : (s0 - plOff5cP0 cW isRB L) / blk = k.val := by
            rw [hsub0, mul_comm k.val blk, Nat.mul_add_div hblk_pos, Nat.div_eq_of_lt hidx_lt,
              add_zero]
          have hm0 : (s0 - plOff5cP0 cW isRB L) % blk = idx := by
            rw [hsub0, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hidx_lt]
          have hmd0 : idx % MB = d.val := by
            unfold idx; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hdMB]
          have hdd0 : idx / MB = (dt.1.val * (2 * m) + i.val) * (2 * m) + j.val := by
            unfold idx; rw [mul_comm _ MB, Nat.mul_add_div hMBpos, Nat.div_eq_of_lt hdMB,
              add_zero]
          have hmj0 : (idx / MB) % (2 * m) = j.val := by
            rw [hdd0, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
          have hmi0 : ((idx / MB) / (2 * m)) % (2 * m) = i.val := by
            rw [hdd0, mul_comm _ (2 * m), Nat.mul_add_div hVpos, Nat.div_eq_of_lt j.isLt,
              add_zero, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
          exact ⟨Nat.le_add_right _ _, hs0_lt, by simp [hd0, hm0, hmd0, hmj0, hmi0, hpk]⟩
        · rw [hx5c_sgn k ⟨dt.1.val, he_ec⟩ i j ⟨d.val, hdMB⟩ hs0_W]
          refine decide_eq_true ⟨dt.1.isLt, hwE, ?_, hori⟩
          have hv := Dart.edge_eq_vertices (G := P.graph) dt.1
          rcases dt with ⟨ei, b⟩; dsimp only at hdtu hdtv hkb
          by_cases hk02 : k.val = 0 ∨ k.val = 2
          · simp only [hk02, ↓reduceIte] at hkb ⊢; subst hkb
            exact ⟨(congrArg Prod.fst hv).trans hdtu, (congrArg Prod.snd hv).trans hdtv⟩
          · simp only [hk02, ↓reduceIte] at hkb ⊢; subst hkb
            exact ⟨(congrArg Prod.fst hv).trans hdtv, (congrArg Prod.snd hv).trans hdtu⟩
    have hplus_iff : (∃ dt : Dart P.graph, dt.vertex = i.val ∧ dt.reverse.vertex = j.val ∧
          wExp dt.1 = d.val ∧ dartFwd ori dt = true) ↔
        ∃ dt : Dart P.graph, dt.vertex = i.val ∧ dt.reverse.vertex = j.val ∧ wExp dt.1 = d.val ∧
          ∃ k : Fin 4, k.val < 2 ∧
            (if k.val = 0 ∨ k.val = 2 then dt.2 = false else dt.2 = true) ∧
            ori dt.1 = decide (k.val = 0 ∨ k.val = 3) := by
      constructor
      · rintro ⟨dt, hu, hv, hwE, hf⟩
        refine ⟨dt, hu, hv, hwE, ?_⟩
        dsimp only [dartFwd_eq] at hf
        cases hb : dt.2
        · refine ⟨0, by decide, by simp, by cases h : ori dt.1 <;> simp [h, hb] at hf ⊢⟩
        · refine ⟨1, by decide, by simp, by cases h : ori dt.1 <;> simp [h, hb] at hf ⊢⟩
      · rintro ⟨dt, hu, hv, hwE, k, hk2, hkb, hori⟩
        refine ⟨dt, hu, hv, hwE, ?_⟩
        dsimp only [dartFwd_eq]
        fin_cases k
        · simp at hkb hori; simp [hkb, hori]
        · simp at hkb hori; simp [hkb, hori]
        · simp at hk2
        · simp at hk2
    have hminus_iff : (∃ dt : Dart P.graph, dt.vertex = i.val ∧ dt.reverse.vertex = j.val ∧
          wExp dt.1 = d.val ∧ dartFwd ori dt = false) ↔
        ∃ dt : Dart P.graph, dt.vertex = i.val ∧ dt.reverse.vertex = j.val ∧ wExp dt.1 = d.val ∧
          ∃ k : Fin 4, 2 ≤ k.val ∧
            (if k.val = 0 ∨ k.val = 2 then dt.2 = false else dt.2 = true) ∧
            ori dt.1 = decide (k.val = 0 ∨ k.val = 3) := by
      constructor
      · rintro ⟨dt, hu, hv, hwE, hf⟩
        refine ⟨dt, hu, hv, hwE, ?_⟩
        dsimp only [dartFwd_eq] at hf
        cases hb : dt.2
        · refine ⟨2, by decide, by simp, by cases h : ori dt.1 <;> simp [h, hb] at hf ⊢⟩
        · refine ⟨3, by decide, by simp, by cases h : ori dt.1 <;> simp [h, hb] at hf ⊢⟩
      · rintro ⟨dt, hu, hv, hwE, k, hk2, hkb, hori⟩
        refine ⟨dt, hu, hv, hwE, ?_⟩
        dsimp only [dartFwd_eq]
        fin_cases k
        · simp at hk2
        · simp at hk2
        · simp at hkb hori; simp [hkb, hori]
        · simp at hkb hori; simp [hkb, hori]
    have hany_iff : (∃ dt : Dart P.graph, dt.vertex = i.val ∧ dt.reverse.vertex = j.val ∧
          wExp dt.1 = d.val) ↔
        ∃ dt : Dart P.graph, dt.vertex = i.val ∧ dt.reverse.vertex = j.val ∧ wExp dt.1 = d.val ∧
          ∃ k : Fin 4, True ∧
            (if k.val = 0 ∨ k.val = 2 then dt.2 = false else dt.2 = true) ∧
            ori dt.1 = decide (k.val = 0 ∨ k.val = 3) := by
      constructor
      · rintro ⟨dt, hu, hv, hwE⟩
        cases hf : dartFwd ori dt
        · obtain ⟨dt', hu', hv', hw', k, _, hkb, ho⟩ := hminus_iff.mp ⟨dt, hu, hv, hwE, hf⟩
          exact ⟨dt', hu', hv', hw', k, trivial, hkb, ho⟩
        · obtain ⟨dt', hu', hv', hw', k, _, hkb, ho⟩ := hplus_iff.mp ⟨dt, hu, hv, hwE, hf⟩
          exact ⟨dt', hu', hv', hw', k, trivial, hkb, ho⟩
      · rintro ⟨dt, hu, hv, hwE, _⟩; exact ⟨dt, hu, hv, hwE⟩
    have hlhs_ww : ∀ (predK : ℕ → Prop) [DecidablePred predK],
        (∀ src : Fin (plWtot cW isRB L), plS6WW cW isRB L dst src.val =
          if plOff5cP0 cW isRB L ≤ src.val ∧ src.val < plS5cEnd cW isRB L ∧
              let srel := src.val - plOff5cP0 cW isRB L
              let skind := srel / plBlk5c cW isRB L
              let sidx := srel % plBlk5c cW isRB L
              ((sidx / plMBL cW isRB L) / (2 * m)) % (2 * m) = i.val ∧
              (sidx / plMBL cW isRB L) % (2 * m) = j.val ∧
              sidx % plMBL cW isRB L = d.val ∧ predK skind
          then 1 else 0) →
        ((1 ≤ ∑ src : Fin Wtot, plS6WW cW isRB L dst src.val * (x5c src).toNat) ↔
          ∃ (dt : Dart P.graph), dt.vertex = i.val ∧ dt.reverse.vertex = j.val ∧
            wExp dt.1 = d.val ∧
            ∃ k : Fin 4, predK k.val ∧
              (if k.val = 0 ∨ k.val = 2 then dt.2 = false else dt.2 = true) ∧
              ori dt.1 = decide (k.val = 0 ∨ k.val = 3)) := fun predK _ hww => by
      rw [Finset.sum_congr rfl fun src _ => by rw [hww src]]; exact hsrc_char predK
    by_cases hdart : ∃ dt : Dart P.graph, dt.vertex = i.val ∧ dt.reverse.vertex = j.val
    · obtain ⟨dt, hdtu, hdtv⟩ := hdart
      rw [kasteleynMatrix_apply_of_dart P ori _ hdtu hdtv]
      have hdt_uniq : ∀ dt' : Dart P.graph, dt'.vertex = i.val → dt'.reverse.vertex = j.val →
          dt' = dt := fun dt' h1 h2 => P.dart_unique (h1.trans hdtu.symm) (h2.trans hdtv.symm)
      have hcoef : (((if dartFwd ori dt then (1 : ℤ) else -1) •
          (X : (ZMod p)[X]) ^ wExp dt.1).coeff d.val) =
          if wExp dt.1 = d.val then (if dartFwd ori dt then (1 : ZMod p) else -1) else 0 := by
        rw [zsmul_eq_mul]
        cases dartFwd ori dt <;> simp [Polynomial.coeff_X_pow]
        · by_cases hw' : wExp dt.1 = d.val <;> simp [hw', Ne.symm]
        · by_cases hw' : wExp dt.1 = d.val <;> simp [hw', Ne.symm]
      rw [hcoef]
      have h1val : (1 : ZMod p).val = 1 := ZMod.val_one p
      have hm1val : (-1 : ZMod p).val = p - 1 := by
        have h1p : ((1 : ZMod p) + (-1 : ZMod p)).val = 0 := by simp
        rw [ZMod.val_add, h1val] at h1p
        have hlt := ZMod.val_lt (-1 : ZMod p)
        have hne0 : (-1 : ZMod p).val ≠ 0 := by
          intro h0; rw [h0, add_zero, Nat.mod_eq_of_lt (by omega)] at h1p; omega
        have hgep : p ≤ 1 + (-1 : ZMod p).val := by
          by_contra hltp; rw [Nat.mod_eq_of_lt (by omega)] at h1p; omega
        have hmod : (1 + (-1 : ZMod p).val) % p = 1 + (-1 : ZMod p).val - p := by
          rw [Nat.mod_eq_sub_mod hgep, Nat.mod_eq_of_lt (by omega)]
        omega
      have hpm1_ne1 : p - 1 ≠ 1 := by omega
      have h0_ne_pm1 : (0 : ℕ) ≠ p - 1 := by omega
      have hclose_ww : ∀ (src : Fin (plWtot cW isRB L)) (predK : ℕ → Prop) [DecidablePred predK],
          (if plOff5cP0 cW isRB L ≤ src.val ∧ src.val < plS5cEnd cW isRB L then
            let srel := src.val - plOff5cP0 cW isRB L
            let skind := srel / plBlk5c cW isRB L
            let sidx := srel % plBlk5c cW isRB L
            if ((sidx / plMBL cW isRB L) / (2 * m)) % (2 * m) = i.val ∧
                (sidx / plMBL cW isRB L) % (2 * m) = j.val ∧
                sidx % plMBL cW isRB L = d.val then
              if predK skind then 1 else 0
            else 0
          else 0) =
          if plOff5cP0 cW isRB L ≤ src.val ∧ src.val < plS5cEnd cW isRB L ∧
              let srel := src.val - plOff5cP0 cW isRB L
              let skind := srel / plBlk5c cW isRB L
              let sidx := srel % plBlk5c cW isRB L
              ((sidx / plMBL cW isRB L) / (2 * m)) % (2 * m) = i.val ∧
              (sidx / plMBL cW isRB L) % (2 * m) = j.val ∧
              sidx % plMBL cW isRB L = d.val ∧ predK skind
          then 1 else 0 := fun src predK _ => by
        by_cases h1 : plOff5cP0 cW isRB L ≤ src.val ∧ src.val < plS5cEnd cW isRB L
        · simp only [h1, true_and, ↓reduceIte]
          set srel := src.val - plOff5cP0 cW isRB L
          set sidx := srel % plBlk5c cW isRB L
          by_cases h2 : ((sidx / plMBL cW isRB L) / (2 * m)) % (2 * m) = i.val ∧
              (sidx / plMBL cW isRB L) % (2 * m) = j.val ∧
              sidx % plMBL cW isRB L = d.val
          · simp only [h2.1, h2.2.1, h2.2.2, true_and, ↓reduceIte]
          · simp only [h2, ↓reduceIte]
            symm; exact ite_eq_right fun h => h2 ⟨h.1, h.2.1, h.2.2.1⟩
        · simp only [h1, ↓reduceIte]
          symm; exact ite_eq_right fun h => h1 ⟨h.1, h.2.1⟩
      by_cases hc1 : c.val = 1
      · have hcne0 : c.val ≠ 0 := by omega
        simp only [hcne0, decide_false, Bool.false_xor]
        have hiff1 := hlhs_ww (fun k => k < 2) fun src => by
          dsimp only [plS6WW_eq]
          simp only [hgeBM', hneBM', hdst_lt_ps, ↓reduceIte, hdivCW, hmodCW, hep, hVL, hD3,
            hwi_lt_lim, hmodP, hdivP, hmodD3, hdivD3, hdivV, hmodV, hdMB, true_and, hc1]
          exact hclose_ww src (fun k => k < 2)
        refine decide_eq_decide.mpr ((hiff1.trans hplus_iff.symm).trans ?_)
        constructor
        · rintro ⟨dt', hu', hv', hw', hf'⟩
          have heq := hdt_uniq dt' hu' hv'; subst heq
          simp [hw', hf', h1val, hc1]
        · intro hval
          by_cases hw' : wExp dt.1 = d.val
          · cases hf' : dartFwd ori dt
            · simp [hw', hf', hm1val, hc1] at hval; omega
            · exact ⟨dt, hdtu, hdtv, hw', hf'⟩
          · simp [hw', hc1] at hval
      · by_cases hcm1 : c.val = p - 1
        · have hcne0 : c.val ≠ 0 := by omega
          simp only [hcne0, decide_false, Bool.false_xor]
          have hiff2 := hlhs_ww (fun k => 2 ≤ k) fun src => by
            dsimp only [plS6WW_eq]
            simp only [hgeBM', hneBM', hdst_lt_ps, ↓reduceIte, hdivCW, hmodCW, hep, hVL, hD3,
              hwi_lt_lim, hmodP, hdivP, hmodD3, hdivD3, hdivV, hmodV, hdMB, true_and, hcm1,
              hpm1_ne1]
            exact hclose_ww src (fun k => 2 ≤ k)
          refine decide_eq_decide.mpr ((hiff2.trans hminus_iff.symm).trans ?_)
          constructor
          · rintro ⟨dt', hu', hv', hw', hf'⟩
            have heq := hdt_uniq dt' hu' hv'; subst heq
            simp [hw', hf', hm1val, hcm1]
          · intro hval
            by_cases hw' : wExp dt.1 = d.val
            · cases hf' : dartFwd ori dt
              · exact ⟨dt, hdtu, hdtv, hw', hf'⟩
              · simp [hw', hf', h1val, hcm1] at hval; omega
            · simp only [hw', ↓reduceIte, hcm1, ZMod.val_zero] at hval; exact absurd hval h0_ne_pm1
        · by_cases hc0 : c.val = 0
          · simp only [hc0, decide_true, Bool.true_xor]
            have hiff0 := hlhs_ww (fun _ => True) fun src => by
              dsimp only [plS6WW_eq]
              simp only [hgeBM', hneBM', hdst_lt_ps, ↓reduceIte, hdivCW, hmodCW, hep, hVL, hD3,
                hwi_lt_lim, hmodP, hdivP, hmodD3, hdivD3, hdivV, hmodV, hdMB, true_and, hc0,
                show (0 : ℕ) ≠ 1 by decide, h0_ne_pm1]
              simpa only [↓reduceIte] using hclose_ww src (fun _ => True)
            by_cases hw' : wExp dt.1 = d.val
            · have hex : ∃ dt' : Dart P.graph, dt'.vertex = i.val ∧ dt'.reverse.vertex = j.val ∧
                  wExp dt'.1 = d.val := ⟨dt, hdtu, hdtv, hw'⟩
              rw [decide_eq_true ((hiff0.trans hany_iff.symm).mpr hex)]
              cases dartFwd ori dt <;> simp [hw', h1val, hm1val]; omega
            · have hno : ¬ ∃ dt' : Dart P.graph, dt'.vertex = i.val ∧ dt'.reverse.vertex = j.val ∧
                  wExp dt'.1 = d.val := by
                rintro ⟨dt', hu', hv', hw''⟩; rw [hdt_uniq dt' hu' hv'] at hw''; exact hw' hw''
              rw [decide_eq_false (mt (hiff0.trans hany_iff.symm).mp hno)]; simp [hw']
          · simp only [hc0, decide_false, Bool.false_xor]
            have hww0 : ∀ src : Fin (plWtot cW isRB L), plS6WW cW isRB L dst src.val = 0 :=
              fun src => by
                dsimp only [plS6WW_eq]
                simp only [hgeBM', hneBM', hdst_lt_ps, ↓reduceIte, hdivCW, hmodCW, hep, hVL, hD3,
                  hwi_lt_lim, hmodP, hdivP, hmodD3, hdMB, true_and, hc1, hcm1, hc0]
                split_ifs <;> rfl
            rw [Finset.sum_congr rfl fun src _ => by rw [hww0 src]]
            simp only [zero_mul, Finset.sum_const_zero]
            change decide (1 ≤ 0) = _
            rw [decide_eq_false (by omega)]
            symm; refine decide_eq_false ?_
            by_cases hw' : wExp dt.1 = d.val
            · cases dartFwd ori dt <;> simp [hw', h1val, hm1val] <;> omega
            · simp [hw']; omega
    · have hzero : kasteleynMatrix P ori (fun e => (X : (ZMod p)[X]) ^ wExp e) i j = 0 :=
        kasteleynMatrix_apply_of_not_dart P ori _ hdart
      rw [hzero, Polynomial.coeff_zero, ZMod.val_zero]
      have hpm1_ne1 : p - 1 ≠ 1 := by omega
      have h0_ne_pm1 : (0 : ℕ) ≠ p - 1 := by omega
      have hclose_ww : ∀ (src : Fin (plWtot cW isRB L)) (predK : ℕ → Prop) [DecidablePred predK],
          (if plOff5cP0 cW isRB L ≤ src.val ∧ src.val < plS5cEnd cW isRB L then
            let srel := src.val - plOff5cP0 cW isRB L
            let skind := srel / plBlk5c cW isRB L
            let sidx := srel % plBlk5c cW isRB L
            if ((sidx / plMBL cW isRB L) / (2 * m)) % (2 * m) = i.val ∧
                (sidx / plMBL cW isRB L) % (2 * m) = j.val ∧
                sidx % plMBL cW isRB L = d.val then
              if predK skind then 1 else 0
            else 0
          else 0) =
          if plOff5cP0 cW isRB L ≤ src.val ∧ src.val < plS5cEnd cW isRB L ∧
              let srel := src.val - plOff5cP0 cW isRB L
              let skind := srel / plBlk5c cW isRB L
              let sidx := srel % plBlk5c cW isRB L
              ((sidx / plMBL cW isRB L) / (2 * m)) % (2 * m) = i.val ∧
              (sidx / plMBL cW isRB L) % (2 * m) = j.val ∧
              sidx % plMBL cW isRB L = d.val ∧ predK skind
          then 1 else 0 := fun src predK _ => by
        by_cases h1 : plOff5cP0 cW isRB L ≤ src.val ∧ src.val < plS5cEnd cW isRB L
        · simp only [h1, true_and, ↓reduceIte]
          set srel := src.val - plOff5cP0 cW isRB L
          set sidx := srel % plBlk5c cW isRB L
          by_cases h2 : ((sidx / plMBL cW isRB L) / (2 * m)) % (2 * m) = i.val ∧
              (sidx / plMBL cW isRB L) % (2 * m) = j.val ∧
              sidx % plMBL cW isRB L = d.val
          · simp only [h2.1, h2.2.1, h2.2.2, true_and, ↓reduceIte]
          · simp only [h2, ↓reduceIte]
            symm; exact ite_eq_right fun h => h2 ⟨h.1, h.2.1, h.2.2.1⟩
        · simp only [h1, ↓reduceIte]
          symm; exact ite_eq_right fun h => h1 ⟨h.1, h.2.1⟩
      by_cases hc1 : c.val = 1
      · have hcne0 : c.val ≠ 0 := by omega
        simp only [hcne0, decide_false, Bool.false_xor]
        have hiff1 := hlhs_ww (fun k => k < 2) fun src => by
          dsimp only [plS6WW_eq]
          simp only [hgeBM', hneBM', hdst_lt_ps, ↓reduceIte, hdivCW, hmodCW, hep, hVL, hD3,
            hwi_lt_lim, hmodP, hdivP, hmodD3, hdivD3, hdivV, hmodV, hdMB, true_and, hc1]
          exact hclose_ww src (fun k => k < 2)
        have hno : ¬ ∃ dt : Dart P.graph, dt.vertex = i.val ∧ dt.reverse.vertex = j.val ∧
            wExp dt.1 = d.val ∧ dartFwd ori dt = true := by
          rintro ⟨dt, hu, hv, _⟩; exact hdart ⟨dt, hu, hv⟩
        refine decide_eq_decide.mpr ((hiff1.trans hplus_iff.symm).trans ?_)
        exact ⟨fun h => absurd h hno, fun h => by omega⟩
      · by_cases hcm1 : c.val = p - 1
        · have hcne0 : c.val ≠ 0 := by omega
          simp only [hcne0, decide_false, Bool.false_xor]
          have hiff2 := hlhs_ww (fun k => 2 ≤ k) fun src => by
            dsimp only [plS6WW_eq]
            simp only [hgeBM', hneBM', hdst_lt_ps, ↓reduceIte, hdivCW, hmodCW, hep, hVL, hD3,
              hwi_lt_lim, hmodP, hdivP, hmodD3, hdivD3, hdivV, hmodV, hdMB, true_and, hcm1,
              hpm1_ne1]
            exact hclose_ww src (fun k => 2 ≤ k)
          have hno : ¬ ∃ dt : Dart P.graph, dt.vertex = i.val ∧ dt.reverse.vertex = j.val ∧
              wExp dt.1 = d.val ∧ dartFwd ori dt = false := by
            rintro ⟨dt, hu, hv, _⟩; exact hdart ⟨dt, hu, hv⟩
          refine decide_eq_decide.mpr ((hiff2.trans hminus_iff.symm).trans ?_)
          exact ⟨fun h => absurd h hno, fun h => by omega⟩
        · by_cases hc0 : c.val = 0
          · simp only [hc0, decide_true, Bool.true_xor]
            have hiff0 := hlhs_ww (fun _ => True) fun src => by
              dsimp only [plS6WW_eq]
              simp only [hgeBM', hneBM', hdst_lt_ps, ↓reduceIte, hdivCW, hmodCW, hep, hVL, hD3,
                hwi_lt_lim, hmodP, hdivP, hmodD3, hdivD3, hdivV, hmodV, hdMB, true_and, hc0,
                show (0 : ℕ) ≠ 1 by decide, h0_ne_pm1]
              simpa only [↓reduceIte] using hclose_ww src (fun _ => True)
            have hno : ¬ ∃ dt : Dart P.graph, dt.vertex = i.val ∧ dt.reverse.vertex = j.val ∧
                wExp dt.1 = d.val := by rintro ⟨dt, hu, hv, _⟩; exact hdart ⟨dt, hu, hv⟩
            rw [decide_eq_false (mt (hiff0.trans hany_iff.symm).mp hno)]; simp
          · simp only [hc0, decide_false, Bool.false_xor]
            have hww0 : ∀ src : Fin (plWtot cW isRB L), plS6WW cW isRB L dst src.val = 0 :=
              fun src => by
                dsimp only [plS6WW_eq]
                simp only [hgeBM', hneBM', hdst_lt_ps, ↓reduceIte, hdivCW, hmodCW, hep, hVL, hD3,
                  hwi_lt_lim, hmodP, hdivP, hmodD3, hdMB, true_and, hc1, hcm1, hc0]
                split_ifs <;> rfl
            rw [Finset.sum_congr rfl fun src _ => by rw [hww0 src]]
            simp [show (0 : ℕ) ≠ c.val by omega]
  · have hgeMB : plMBL cW isRB L ≤ d.val := by omega
    have hneg0 : plS6Neg cW isRB L dst = false := by
      dsimp only [plS6Neg_eq]
      simp only [hgeCarry, hdst_lt_ps, and_self, ↓reduceIte, hdivCW, hmodCW, hep, hVL, hD3,
        hwi_lt_lim, hmodP, hdivP, hmodD3, hdMB, false_and, decide_false]
    have hww0 : ∀ src : Fin (plWtot cW isRB L), plS6WW cW isRB L dst src.val = 0 := fun src => by
      dsimp only [plS6WW_eq]
      simp only [hgeBM', hneBM', hdst_lt_ps, ↓reduceIte, hdivCW, hmodCW, hep, hVL, hD3, hwi_lt_lim,
        hdivP, hmodD3, hdMB, false_and]
    have hcoef0 :
        ((kasteleynMatrix P ori (fun e => (X : (ZMod p)[X]) ^ wExp e) i j).coeff d.val) = 0 := by
      by_cases hdart : ∃ dt : Dart P.graph, dt.vertex = i.val ∧ dt.reverse.vertex = j.val
      · obtain ⟨dt, hdtu, hdtv⟩ := hdart
        rw [kasteleynMatrix_apply_of_dart P ori _ hdtu hdtv, zsmul_eq_mul]
        have hne : wExp dt.1 ≠ d.val := by have := hmat_coeff dt; omega
        cases dartFwd ori dt <;> simp [Polynomial.coeff_X_pow, Ne.symm hne]
      · rw [kasteleynMatrix_apply_of_not_dart P ori _ hdart, Polynomial.coeff_zero]
    rw [hneg0, Bool.false_xor, hcoef0, ZMod.val_zero]
    rw [Finset.sum_congr rfl fun src _ => by rw [hww0 src]]
    simp only [zero_mul, Finset.sum_const_zero]
    by_cases hc0 : c.val = 0
    · have hth0 : plS6Th cW isRB L dst = 0 := by
        dsimp only [plS6Th_eq]
        simp only [hgeBM', hneBM', hdst_lt_ps, ↓reduceIte, hdivCW, hmodCW, hep, hVL, hD3,
          hwi_lt_lim, hmodP, hdivP, hmodD3, hgeMB, hc0, and_self]
      rw [hth0]; simp [hc0]
    · have hth1 : plS6Th cW isRB L dst = 1 := by
        dsimp only [plS6Th_eq]
        simp only [hgeBM', hneBM', hdst_lt_ps, ↓reduceIte, hdivCW, hmodCW, hep, hVL, hD3,
          hwi_lt_lim, hmodP, hdivP, hmodD3, hgeMB, hc0, and_false]
      rw [hth1]; simp [show (0 : ℕ) ≠ c.val by omega]

theorem planar_stages56_eval {cW : ℕ} {isRB : Bool} {m : ℕ}
    {P : SimplePlanarGraph m} {isRed : Fin P.graph.edges.length → Bool} {kRed : Fin (m + 1)}
    {W : Fin (planarEcap m) → ℕ} {thr : ℕ} {w : List Bool}
    (hw : ValidPlanarQueryWord cW isRB m P isRed kRed W thr w) :
    let L := w.length
    let Wtot := plWtot cW isRB L
    let B := plBL cW isRB L
    let mult := plMultL cW isRB L
    let Ddeg := plDdegL cW isRB L
    let ori := kasteleynOriOfForest P (detBfsDualSpanningForest P)
    let wExp (e : Fin P.graph.edges.length) : ℕ :=
      mult * W ⟨e.val, lt_of_lt_of_le e.isLt P.edges_length_le_ecap⟩ +
        if isRed e = true then 1 else 0
    let x6 := ((plS6Uniform cW isRB).block L).eval (((plS5cUniform cW isRB).block L).eval
      (plStage5bVec cW isRB w))
    (∀ (t : Fin B) (ht : t.val < Wtot), x6 ⟨t.val, ht⟩ = decide (t.val ≤ thr)) ∧
    (∀ (r : Fin mult) (hr : B + r.val < Wtot), x6 ⟨B + r.val, hr⟩ = decide (r.val = kRed.val)) ∧
    (∀ (he : B + mult < Wtot),
      x6 ⟨B + mult, he⟩ =
        let _ := Classical.propDecidable
        decide (∀ u : Fin (2 * m),
          Even (P.graph.componentVertexSet u.val).card)) ∧
    (∀ (p : ℕ) (hp_le : p ≤ plPmaxL cW isRB L) (_hp : p.Prime) (_hpD : 2 * Ddeg < p),
      EncodesPolyMat (D := 3 * Ddeg)
        (kasteleynMatrix P ori (fun e => (X : (ZMod p)[X]) ^ wExp e))
        (fun wi : Fin (berkDetWidth p (2 * m) (3 * Ddeg)) =>
          x6 ⟨plCarry6L cW isRB L + p * plCopyWL cW isRB L + wi.val, by
            have hPS := (plWtot_all_bounds cW isRB L).2.2.2.2.2.2.1
            have hVL : plVL cW isRB L = 2 * m := by
              dsimp only [plVL_eq, planarV_eq]; rw [(planar_stages14_eval hw).1]
            have hle : berkDetWidth p (2 * m) (3 * Ddeg) ≤ plCopyWL cW isRB L := by
              dsimp only [plCopyWL_eq, parSqrtCopyW_eq]; rw [hVL]
              exact (berkDetWidth_mono_p (hp_le.trans (le_max_left _ 2))).trans (le_max_left _ _)
            have hmul := LayeredBlock.mul_add_lt_mul (K := plPmaxL cW isRB L + 1)
              (W := plCopyWL cW isRB L) (Nat.lt_succ_of_le hp_le) (lt_of_lt_of_le wi.isLt hle)
            dsimp only [plPSWL_eq, parSqrtWidth_eq] at hPS
            have hcw : plCopyWL cW isRB L =
                parSqrtCopyW (plPmaxL cW isRB L) (plVL cW isRB L) (plDdegL cW isRB L) := rfl
            rw [hcw] at hmul ⊢; omega⟩)) :=
  let hCarry := pl_eval_stage6_carry hw
  ⟨hCarry.1, hCarry.2.1, hCarry.2.2, pl_eval_stage6_mat hw⟩

end PlanarCircuitEval

end Papers.arxiv_2512_09374
