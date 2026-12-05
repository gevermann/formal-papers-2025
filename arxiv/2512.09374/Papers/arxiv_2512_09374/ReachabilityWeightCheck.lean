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


public import Papers.arxiv_2512_09374.ReachabilityWeightCheckBackend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Weighted Layered Digraph `WeightCheck` and `WeightEval` (`lemma:wcheck`)

Instantiates `layeredDCQM` on `wlBackend` (`ReachabilityWeightCheckBackend.lean`) to prove
`lemma_wcheck_blocks` (`reach.tex:30-39`) and `lemma_wcheck` (`reach.tex:30-38`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity

/-! ### 3. `Lemma \ref{lemma:wcheck}` (`reach.tex:30-39`) -/

section LemmaWCheck

/-- If `G.depth ≤ 2 ^ b`, then block-system min-isolation for `B^b` is equivalent to full
min-isolation across all pairs `(a, b)` of `G` (`def:isor`). -/
theorem isMinIsolatingBlocks_of_depth_le {G : RectLayeredDigraph} {b : ℕ}
    (hd : G.depth ≤ 2 ^ b) (w : Fin (G.depth + 1) × Fin G.width → ℕ) :
    IsMinIsolatingBlocks G w b ↔
      ∀ x y : Fin (G.depth + 1) × Fin G.width, IsMinIsolatingPair G.toLayeredDigraph w x y := by
  constructor
  · intro h x y
    exact h 0 x y ⟨by simp, by have := x.1.isLt; omega⟩ ⟨by simp, by have := y.1.isLt; omega⟩
  · intro h _ x y _ _
    exact h x y

private theorem wcheck_fuel_le (width depth wBits hdrLen : ℕ) (hwidth : 1 ≤ width)
    (hhdr : hdrLen ≤ 200 * (wBits + Nat.log2 ((depth + 1) * width) + 1)) :
    let V := (depth + 1) * width
    let N := V + wBits
    hdrLen + 1 + dcBodyFuel width depth (2 ^ wBits) 1 wBits ≤ 1000 * (N + 4) ^ 8 := by
  intro V N
  have hD_le_V : depth + 1 ≤ V := Nat.le_mul_of_pos_right (depth + 1) hwidth
  have hW_le_V : width ≤ V := Nat.le_mul_of_pos_left width (Nat.succ_pos depth)
  have hN4 : 1 ≤ N + 4 := by omega
  have hlogW : Nat.log2 ((depth + 1) * 2 ^ wBits) ≤ N + 1 := by
    have h1 : (depth + 1) * 2 ^ wBits < 2 ^ (Nat.log2 V + 1 + wBits) := by
      have hVlt : V < 2 ^ (Nat.log2 V + 1) := Nat.lt_log2_self
      calc (depth + 1) * 2 ^ wBits ≤ V * 2 ^ wBits := Nat.mul_le_mul_right _ hD_le_V
        _ < 2 ^ (Nat.log2 V + 1) * 2 ^ wBits := Nat.mul_lt_mul_of_pos_right hVlt (by positivity)
        _ = 2 ^ (Nat.log2 V + 1 + wBits) := (pow_add ..).symm
    have hlg : Nat.log2 ((depth + 1) * 2 ^ wBits) ≤ Nat.log2 V + wBits := by
      rw [Nat.log2_eq_log_two]
      exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) (by
        have : Nat.log2 V + 1 + wBits = Nat.log2 V + wBits + 1 := by omega
        rwa [this] at h1))
    have := Nat.log2_le_self V; dsimp only [N]; omega
  have hfp : (depth + 1) * (width + 1 + wBits + 6) + 1 + 6 ≤ 10 * (N + 4) ^ 2 := by
    have h1 : depth + 1 ≤ N + 4 := by omega
    have h2 : width + 1 + wBits + 6 ≤ 2 * (N + 4) := by omega
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : (N + 4) * (2 * (N + 4)) = 2 * (N + 4) ^ 2 := by ring
    have h5 : 1 ≤ (N + 4) ^ 2 := Nat.one_le_pow _ _ hN4
    omega
  have hfu : (width + 1) * ((depth + 1) * (width + 1 + wBits + 6) + 1 + 6 + 3) + 4 ≤
      20 * (N + 4) ^ 3 := by
    have h1 : width + 1 ≤ N + 4 := by omega
    have h2 : (depth + 1) * (width + 1 + wBits + 6) + 1 + 6 + 3 ≤ 13 * (N + 4) ^ 2 := by
      have : 1 ≤ (N + 4) ^ 2 := Nat.one_le_pow _ _ hN4; omega
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : (N + 4) * (13 * (N + 4) ^ 2) = 13 * (N + 4) ^ 3 := by ring
    have h5 : 1 ≤ (N + 4) ^ 3 := Nat.one_le_pow _ _ hN4
    omega
  have hfv : (width + 1) *
      ((width + 1) * ((depth + 1) * (width + 1 + wBits + 6) + 1 + 6 + 3) + 4 +
        wBits + 6) + 4 ≤ 30 * (N + 4) ^ 4 := by
    have h1 : width + 1 ≤ N + 4 := by omega
    have h2 : (width + 1) * ((depth + 1) * (width + 1 + wBits + 6) + 1 + 6 + 3) + 4 +
        wBits + 6 ≤ 25 * (N + 4) ^ 3 := by
      have hN3 : N + 4 ≤ (N + 4) ^ 3 := by
        calc N + 4 = (N + 4) ^ 1 := (pow_one _).symm
          _ ≤ (N + 4) ^ 3 := Nat.pow_le_pow_right hN4 (by omega)
      have : 1 ≤ (N + 4) ^ 3 := Nat.one_le_pow _ _ hN4
      omega
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : (N + 4) * (25 * (N + 4) ^ 3) = 25 * (N + 4) ^ 4 := by ring
    have h5 : 1 ≤ (N + 4) ^ 4 := Nat.one_le_pow _ _ hN4
    omega
  have hfk : (depth + 1) *
      ((width + 1) * ((width + 1) *
        ((depth + 1) * (width + 1 + wBits + 6) + 1 + 6 + 3) + 4 + wBits + 6) + 4 + 4) +
        4 ≤ 40 * (N + 4) ^ 5 := by
    have h1 : depth + 1 ≤ N + 4 := by omega
    have h2 : (width + 1) * ((width + 1) *
        ((depth + 1) * (width + 1 + wBits + 6) + 1 + 6 + 3) + 4 + wBits + 6) + 4 + 4 ≤
        35 * (N + 4) ^ 4 := by
      have : 1 ≤ (N + 4) ^ 4 := Nat.one_le_pow _ _ hN4
      exact (Nat.add_le_add_right hfv 4).trans (by omega)
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : (N + 4) * (35 * (N + 4) ^ 4) = 35 * (N + 4) ^ 5 := by ring
    have h5 : 1 ≤ (N + 4) ^ 5 := Nat.one_le_pow _ _ hN4
    exact (Nat.add_le_add_right (h3.trans h4.le) 4).trans (by omega)
  have hbody : dcBodyFuel width depth (2 ^ wBits) 1 wBits ≤ 500 * (N + 4) ^ 8 := by
    rw [dcBodyFuel_eq]
    have h1 : (depth + 1) * (width + 1) ≤ (N + 4) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (depth + 1) *
        ((width + 1) * ((width + 1) *
          ((depth + 1) * (width + 1 + wBits + 6) + 1 + 6 + 3) + 4 + wBits + 6) + 4 + 4) +
          4 + 4 ≤ 45 * (N + 4) ^ 5 := by
      have h5 : 1 ≤ (N + 4) ^ 5 := Nat.one_le_pow _ _ hN4
      exact (Nat.add_le_add_right hfk 4).trans (by omega)
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : (N + 4) ^ 2 * (45 * (N + 4) ^ 5) = 45 * (N + 4) ^ 7 := by ring
    have h5 : (N + 4) ^ 7 ≤ (N + 4) ^ 8 := Nat.pow_le_pow_right hN4 (by omega)
    have h6 : N + 4 ≤ (N + 4) ^ 8 := by
      calc N + 4 = (N + 4) ^ 1 := (pow_one _).symm
        _ ≤ (N + 4) ^ 8 := Nat.pow_le_pow_right hN4 (by omega)
    have h8 : 1 ≤ (N + 4) ^ 8 := Nat.one_le_pow _ _ hN4
    have hwbN : wBits ≤ N := Nat.le_add_left wBits V
    have h34 := h3.trans h4.le
    exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h34 (le_refl wBits)) hlogW)
      25).trans (by omega)
  have hhdr' : hdrLen + 1 ≤ 300 * (N + 4) ^ 8 := by
    have hlogV : Nat.log2 ((depth + 1) * width) ≤ V := Nat.log2_le_self V
    have hVN : V + wBits = N := rfl
    have h6 : N + 4 ≤ (N + 4) ^ 8 := by
      calc N + 4 = (N + 4) ^ 1 := (pow_one _).symm
        _ ≤ (N + 4) ^ 8 := Nat.pow_le_pow_right hN4 (by omega)
    omega
  omega

/-- **Block-system `WeightCheck` and `WeightEval` (`reach.tex:30-39`)**:
There is a single fixed finite-state binary `MultiTapeCTM` (compiled from `layeredDCQM wlBackend`)
together with a polynomial `pTime` and space constant `cSpace` such that on every explicit
`WeightedLayeredInst I` with `2 ^ I.blockExp ≤ 2 * (I.depth + 1)`, `I.evalMode ≤ 3`,
`I.startL, I.targetL ≤ I.depth`, `I.startV, I.targetV ≤ I.width`, and
`I.targetW ≤ (I.depth + 1) * 2 ^ I.wBits`:
- It runs in work space `≤ cSpace * (I.wBits + Nat.log2 I.toGraph.numVertices + 1)`
  (`O(log W + log |V|)`).
- It halts across all branches in time `≤ pTime.eval (I.toGraph.numVertices + I.wBits)`
  (`poly(log W, |V|)`).
- It is unconditionally unambiguous (`acceptCount ≤ 1`).
- It decides `IsMinIsolatingBlocks` (mode `0`), reachability (mode `1`), exact minimum weight
  equality (mode `2`), and every bit of `w(G, s, t)` (mode `3`). -/
theorem lemma_wcheck_blocks :
    ∃ (K : ℕ) (State : Type) (_ : Finite State) (M : MultiTapeCTM K Bool State)
      (pTime : Polynomial ℕ) (cSpace : ℕ),
      ∀ (I : WeightedLayeredInst),
        2 ^ I.blockExp ≤ 2 * (I.depth + 1) →
        I.evalMode ≤ 3 →
        ∀ (hSL : I.startL ≤ I.depth), I.startV ≤ I.width →
        ∀ (hTL : I.targetL ≤ I.depth), I.targetV ≤ I.width →
        I.targetW ≤ (I.depth + 1) * 2 ^ I.wBits →
        let V := I.toGraph.numVertices
        let T := pTime.eval (V + I.wBits)
        let S := cSpace * (I.wBits + Nat.log2 V + 1)
        let acc := M.acceptCount T (Cfg.init M.initial (encWeightedLayeredInst I))
        M.toNTM.RunsInSpace (encWeightedLayeredInst I) S ∧
        M.HaltsWithin T (Cfg.init M.initial (encWeightedLayeredInst I)) ∧
        acc ≤ 1 ∧
        (¬ IsMinIsolatingBlocks I.toGraph I.weightV I.blockExp → acc = 0) ∧
        (IsMinIsolatingBlocks I.toGraph I.weightV I.blockExp → I.evalMode = 0 → acc = 1) ∧
        (∀ (hSV : I.startV < I.width) (hTV : I.targetV < I.width),
          I.startL ≤ I.targetL →
          I.targetL ≤ (I.startL / 2 ^ I.blockExp + 1) * 2 ^ I.blockExp →
          let a : Fin (I.toGraph.depth + 1) × Fin I.toGraph.width :=
            (⟨I.startL, Nat.lt_succ_of_le hSL⟩, ⟨I.startV, hSV⟩)
          let b : Fin (I.toGraph.depth + 1) × Fin I.toGraph.width :=
            (⟨I.targetL, Nat.lt_succ_of_le hTL⟩, ⟨I.targetV, hTV⟩)
          IsMinIsolatingBlocks I.toGraph I.weightV I.blockExp →
            (I.evalMode = 1 → (acc = 1 ↔ Nonempty (I.toGraph.toLayeredDigraph.Path a b))) ∧
            (I.evalMode = 2 → (acc = 1 ↔ ∃ p : I.toGraph.toLayeredDigraph.Path a b,
              fullPathWeight I.weightV p = I.targetW ∧ ∀ q : I.toGraph.toLayeredDigraph.Path a b,
                fullPathWeight I.weightV p ≤ fullPathWeight I.weightV q)) ∧
            (I.evalMode = 3 → (acc = 1 ↔ ∃ p : I.toGraph.toLayeredDigraph.Path a b,
              (∀ q : I.toGraph.toLayeredDigraph.Path a b,
                fullPathWeight I.weightV p ≤ fullPathWeight I.weightV q) ∧
              (fullPathWeight I.weightV p).testBit I.targetW = true))) := by
  obtain ⟨dAct, hAct⟩ := layeredDCQM_action_ptls wlBackend_ptls
  obtain ⟨dNext, hNext0⟩ := layeredDCQM_next_ptls wlBackend_ptls
  let encS := encDCState encWLEnv encWLInitState encWLEdgeState encWordReadState
  have hPairLen : ∀ p : _ × Option Bool,
      (encPair encS (encOption encBool) p).length + 1 ≤ 4 * ((encS p.1).length + 1) := by
    intro p; simp only [length_encPair]
    cases p.2 <;> simp [encOption, encBool_apply] <;> omega
  have hNext : ComputableInO (layeredDCQM wlBackend).next (encPair encS (encOption encBool)) encS
      (fun p => ((encS p.1).length + 1) ^ dNext) (fun p => (encS p.1).length + 1) :=
    hNext0.mono (4 ^ dNext + 4)
      (fun p => by
        have h1 := Nat.pow_le_pow_left (hPairLen p) dNext
        rw [mul_pow] at h1
        have h2 : 4 ^ dNext * ((encS p.1).length + 1) ^ dNext ≤
            (4 ^ dNext + 4) * ((encS p.1).length + 1) ^ dNext :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ 4)
        exact h1.trans (h2.trans (Nat.le_add_right _ _)))
      (fun p => by
        have h1 := hPairLen p
        have h2 : 4 * ((encS p.1).length + 1) ≤ (4 ^ dNext + 4) * ((encS p.1).length + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_add_left 4 _)
        exact h1.trans (h2.trans (Nat.le_add_right _ _)))
  obtain ⟨K, State, hFin, P, C, hsf, hcore⟩ :=
    (layeredDCQM wlBackend).compile_core false dAct dNext hAct hNext
  have hSF := hsf rfl
  let D := max dAct dNext + 1
  -- Explicit poly time in `N = V + wBits` and linear space in `wBits + log2 V + 1`.
  let cSp := 40000
  let pSmax : Polynomial ℕ := Polynomial.C cSp * (Polynomial.X + Polynomial.C 2)
  let pPos : Polynomial ℕ :=
    Polynomial.C 300 * (Polynomial.X + Polynomial.C 1) +
      Polynomial.C 2 * (Polynomial.X + Polynomial.C 1) ^ 3
  let pBody : Polynomial ℕ := Polynomial.C 1000 * (Polynomial.X + Polynomial.C 4) ^ 8
  let pTime : Polynomial ℕ :=
    Polynomial.C C * (pBody + Polynomial.C 1) *
      ((pSmax + Polynomial.C 1) ^ D + (pPos + Polynomial.C 1) * (pSmax + Polynomial.C 1) +
        pPos + Polynomial.C 1)
  refine ⟨K, State, hFin, auxPDAToMultiTapeCTM P, pTime, C * (cSp + 1),
    fun I hBlkLe hMode hSL hSV hTL hTV hTW => ?_⟩
  set V := I.toGraph.numVertices
  set N := V + I.wBits
  set L := I.wBits + Nat.log2 V + 1
  have hV_eq : V = (I.depth + 1) * I.width := rfl
  have hV_pos : 1 ≤ V := by
    rw [hV_eq]; exact Nat.mul_pos (Nat.succ_pos _) I.hwidth
  have hW_le_V : I.width ≤ V := by
    rw [hV_eq]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hD_le_V : I.depth + 1 ≤ V := by
    rw [hV_eq]; exact Nat.le_mul_of_pos_right _ I.hwidth
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have hL_le_N : L ≤ N + 1 := by
    have := Nat.log2_le_self V; dsimp only [L, N]; omega
  have hLogTW : Nat.log2 I.targetW ≤ Nat.log2 V + I.wBits + 1 := by
    have h1 : I.targetW ≤ V * 2 ^ I.wBits := hTW.trans (Nat.mul_le_mul_right _ hD_le_V)
    have hVlt : V < 2 ^ (Nat.log2 V + 1) := Nat.lt_log2_self
    have h2 : I.targetW < 2 ^ (Nat.log2 V + I.wBits + 1) := by
      calc I.targetW ≤ V * 2 ^ I.wBits := h1
        _ < 2 ^ (Nat.log2 V + 1) * 2 ^ I.wBits := Nat.mul_lt_mul_of_pos_right hVlt (by positivity)
        _ = 2 ^ (Nat.log2 V + I.wBits + 1) := by rw [← pow_add]; congr 1; omega
    rw [Nat.log2_eq_log_two]
    by_cases h0 : I.targetW = 0
    · simp [h0]
    · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow h0 (by
        calc I.targetW < 2 ^ (Nat.log2 V + I.wBits + 1) := h2
          _ < 2 ^ (Nat.log2 V + I.wBits + 1 + 1) :=
              Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
  have hEncLe : ∀ x ≤ 2 * V + 4, (encNat x).length ≤ Nat.log2 V + 5 := by
    intro x hx
    refine length_encNat_le_of_lt_pow ?_
    have hVlt : V < 2 ^ (Nat.log2 V + 1) := Nat.lt_log2_self
    have h1 : 2 ^ (Nat.log2 V + 1) ≥ 2 := Nat.pow_le_pow_right two_pos (Nat.succ_pos _)
    have h5 : 2 ^ (Nat.log2 V + 5) = 16 * 2 ^ (Nat.log2 V + 1) := by
      rw [pow_add]; norm_num; ring
    omega
  have hHlenLe : I.headerBits.length ≤ 200 * L := by
    have h0 := hEncLe I.width (by omega)
    have h1 := hEncLe I.depth (by omega)
    have h2 := hEncLe (2 ^ I.blockExp) (by omega)
    have h3 := hEncLe I.evalMode (by omega)
    have h4 := hEncLe I.startL (by omega)
    have h5 := hEncLe I.startV (by omega)
    have h6 := hEncLe I.targetL (by omega)
    have h7 := hEncLe I.targetV (by omega)
    have h8 : (encNat I.targetW).length ≤ I.wBits + Nat.log2 V + 2 :=
      (length_encNat_le_log2_succ I.targetW).trans (by omega)
    have h9 : (encNat I.wBits).length ≤ I.wBits + 1 :=
      (length_encNat_le_log2_succ I.wBits).trans (by have := Nat.log2_le_self I.wBits; omega)
    have hsum : I.headerBits.length ≤ 25 * (I.wBits + Nat.log2 V + 8) := by
      simp only [WeightedLayeredInst.headerBits_eq, List.length_append, length_frame]; omega
    dsimp only [L] at hL_pos ⊢; omega
  have hInLenLe : I.encodeBits.length ≤ pPos.eval N := by
    have h1 : I.depth * I.width * I.width ≤ N ^ 3 := by
      have ha : I.depth ≤ N := by omega
      have hb : I.width ≤ N := by omega
      calc I.depth * I.width * I.width ≤ N * N * N :=
            Nat.mul_le_mul (Nat.mul_le_mul ha hb) hb
        _ = N ^ 3 := by ring
    have h2 : (I.depth + 1) * I.width * I.wBits ≤ N ^ 2 := by
      have ha : (I.depth + 1) * I.width ≤ N := by rw [← hV_eq]; omega
      have hb : I.wBits ≤ N := by omega
      calc (I.depth + 1) * I.width * I.wBits ≤ N * N := Nat.mul_le_mul ha hb
        _ = N ^ 2 := by ring
    have hN23 : N ^ 2 ≤ (N + 1) ^ 3 :=
      (Nat.pow_le_pow_left (Nat.le_succ N) 2).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    have hN33 : N ^ 3 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ N) 3
    have hp : pPos.eval N = 300 * (N + 1) + 2 * (N + 1) ^ 3 := by simp [pPos]
    have hlen : I.encodeBits.length =
        I.headerBits.length + I.depth * I.width * I.width + (I.depth + 1) * I.width * I.wBits := by
      simp only [WeightedLayeredInst.encodeBits_eq, List.length_append,
        WeightedLayeredInst.length_edgeBits, WeightedLayeredInst.length_weightBits]
    rw [hp, hlen]; omega
  -- Master value bound `B` for all numeric fields across every state.
  let B := 30 * V * V * (2 ^ I.wBits + 1) + 200 * L + 200
  have hB_log : Nat.log2 B + 1 ≤ 12 * L := by
    have hVlt : V < 2 ^ (Nat.log2 V + 1) := Nat.lt_log2_self
    have hVV : V * V < 2 ^ (2 * Nat.log2 V + 2) := by
      calc V * V < 2 ^ (Nat.log2 V + 1) * 2 ^ (Nat.log2 V + 1) :=
            Nat.mul_lt_mul'' hVlt hVlt
        _ = 2 ^ (2 * Nat.log2 V + 2) := by rw [← pow_add]; congr 1; omega
    have hW1 : 2 ^ I.wBits + 1 ≤ 2 ^ (I.wBits + 1) := by
      have : 1 ≤ 2 ^ I.wBits := Nat.one_le_pow _ _ two_pos
      rw [pow_succ']; omega
    have hterm1 : 30 * V * V * (2 ^ I.wBits + 1) < 2 ^ (2 * Nat.log2 V + I.wBits + 8) := by
      have h1 : 30 * V * V * (2 ^ I.wBits + 1) ≤
          30 * (V * V) * 2 ^ (I.wBits + 1) := by
        rw [Nat.mul_assoc 30 V V]
        exact Nat.mul_le_mul_left _ hW1
      have h2 : 30 * (V * V) * 2 ^ (I.wBits + 1) <
          32 * 2 ^ (2 * Nat.log2 V + 2) * 2 ^ (I.wBits + 1) := by
        have hlt1 : 30 * (V * V) < 32 * 2 ^ (2 * Nat.log2 V + 2) := by omega
        exact Nat.mul_lt_mul_of_pos_right hlt1 (by positivity)
      have h3 : 32 * 2 ^ (2 * Nat.log2 V + 2) * 2 ^ (I.wBits + 1) =
          2 ^ (2 * Nat.log2 V + I.wBits + 8) := by
        have : (32 : ℕ) = 2 ^ 5 := by decide
        rw [this, ← pow_add, ← pow_add]; congr 1; omega
      omega
    have hterm2 : 200 * L + 200 < 2 ^ (2 * Nat.log2 V + I.wBits + 11) := by
      have hwb : I.wBits < 2 ^ (I.wBits + 1) := Nat.lt_two_pow_self.trans_le
        (Nat.pow_le_pow_right two_pos (Nat.le_succ _))
      have hlv : Nat.log2 V < 2 ^ (Nat.log2 V + 1) := Nat.lt_two_pow_self.trans_le
        (Nat.pow_le_pow_right two_pos (Nat.le_succ _))
      have hLlt : L + 1 < 2 ^ (2 * Nat.log2 V + I.wBits + 3) := by
        have h1 : 2 ^ (I.wBits + 1) ≤ 2 ^ (2 * Nat.log2 V + I.wBits + 1) :=
          Nat.pow_le_pow_right two_pos (by omega)
        have h2 : 2 ^ (Nat.log2 V + 1) ≤ 2 ^ (2 * Nat.log2 V + I.wBits + 1) :=
          Nat.pow_le_pow_right two_pos (by omega)
        have h3 : 2 ≤ 2 ^ (2 * Nat.log2 V + I.wBits + 1) :=
          Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right two_pos (by omega))
        have h4 : 2 ^ (2 * Nat.log2 V + I.wBits + 3) =
            4 * 2 ^ (2 * Nat.log2 V + I.wBits + 1) := by rw [pow_add]; norm_num; ring
        dsimp only [L]; omega
      have h256 : 256 * 2 ^ (2 * Nat.log2 V + I.wBits + 3) =
          2 ^ (2 * Nat.log2 V + I.wBits + 11) := by
        have : (256 : ℕ) = 2 ^ 8 := by decide
        rw [this, ← pow_add]; congr 1; omega
      omega
    have hBlt : B < 2 ^ (2 * Nat.log2 V + I.wBits + 12) := by
      have h1 : 2 ^ (2 * Nat.log2 V + I.wBits + 8) ≤ 2 ^ (2 * Nat.log2 V + I.wBits + 11) :=
        Nat.pow_le_pow_right two_pos (by omega)
      have h2 : 2 ^ (2 * Nat.log2 V + I.wBits + 12) =
          2 * 2 ^ (2 * Nat.log2 V + I.wBits + 11) := by rw [pow_succ']
      dsimp only [B]; omega
    have hlg : Nat.log2 B ≤ 2 * Nat.log2 V + I.wBits + 11 := by
      rw [Nat.log2_eq_log_two]
      exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) hBlt)
    dsimp only [L]; omega
  set M := Nat.log2 B + 1
  have hM_le : M ≤ 12 * L := hB_log
  have hV_le_VV : V ≤ V * V := Nat.le_mul_of_pos_left V hV_pos
  have hEncB : ∀ x ≤ B, (encNat x).length ≤ M := fun x hx =>
    (length_encNat_le_of_le hx).trans (length_encNat_le_log2_succ B)
  have hB_hlen : I.headerBits.length ≤ B := by dsimp only [B]; omega
  have hV_le_B : V ≤ B := by
    have h3 : V ≤ V * V * (2 ^ I.wBits + 1) :=
      hV_le_VV.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have h4 : 30 * V * V * (2 ^ I.wBits + 1) = 30 * (V * V * (2 ^ I.wBits + 1)) := by ring
    dsimp only [B]; omega
  have hB_inLen : I.encodeBits.length ≤ B := by
    have hlen : I.encodeBits.length =
        I.headerBits.length + I.depth * I.width * I.width + V * I.wBits := by
      simp only [WeightedLayeredInst.encodeBits_eq, List.length_append,
        WeightedLayeredInst.length_edgeBits, WeightedLayeredInst.length_weightBits, hV_eq]
    have h1 : I.depth * I.width * I.width ≤ V * V := by
      have hdw : I.depth * I.width ≤ V := by
        rw [hV_eq]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
      exact Nat.mul_le_mul hdw hW_le_V
    have h2 : V * I.wBits ≤ V * V * (2 ^ I.wBits + 1) := by
      have hw : I.wBits ≤ 2 ^ I.wBits + 1 := Nat.lt_two_pow_self.le.trans (Nat.le_succ _)
      calc V * I.wBits ≤ V * (2 ^ I.wBits + 1) := Nat.mul_le_mul_left V hw
        _ ≤ V * V * (2 ^ I.wBits + 1) := Nat.mul_le_mul_right _ hV_le_VV
    have h3 : V * V ≤ V * V * (2 ^ I.wBits + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h4 : 30 * V * V * (2 ^ I.wBits + 1) = 30 * (V * V * (2 ^ I.wBits + 1)) := by ring
    dsimp only [B]; omega
  have hB_dc : (I.width + 1) * (I.depth + 1) * (2 ^ I.wBits + 1) + 20 ≤ B := by
    have h1 : (I.width + 1) * (I.depth + 1) ≤ 2 * V := by
      have : (I.width + 1) * (I.depth + 1) = (I.depth + 1) * I.width + (I.depth + 1) := by ring
      omega
    have h2 : (I.width + 1) * (I.depth + 1) * (2 ^ I.wBits + 1) ≤
        2 * V * V * (2 ^ I.wBits + 1) := by
      have h1' : (I.width + 1) * (I.depth + 1) ≤ 2 * V * V :=
        h1.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hV_le_VV)
      exact Nat.mul_le_mul_right _ h1'
    have h3 : 30 * V * V * (2 ^ I.wBits + 1) = 15 * (2 * V * V * (2 ^ I.wBits + 1)) := by ring
    dsimp only [B]; omega
  have hB_pow : 2 * (I.width + I.depth + 2 ^ I.blockExp + I.evalMode + I.startL + I.startV +
      I.targetL + I.targetV + I.targetW + I.wBits + 1) ≤ B := by
    have h1 : I.targetW ≤ V * 2 ^ I.wBits := hTW.trans (Nat.mul_le_mul_right _ hD_le_V)
    have h2 : V * 2 ^ I.wBits ≤ V * V * (2 ^ I.wBits + 1) :=
      (Nat.mul_le_mul_right _ hV_le_VV).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
    have h3 : V ≤ V * V * (2 ^ I.wBits + 1) :=
      hV_le_VV.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have h4 : 30 * V * V * (2 ^ I.wBits + 1) = 30 * (V * V * (2 ^ I.wBits + 1)) := by ring
    dsimp only [B, L]; omega
  let subIMax := 48 * M + 48
  let subEdMax := 4 * M + 8
  let subWMax := 16 * M + 16
  let Smax := cSp * L
  let PosMax := pPos.eval N
  obtain ⟨sI1, hInitRun, hInitOk, hInitParams⟩ :=
    wlInit_run_valid I subIMax PosMax B le_rfl (hInLenLe.trans' (by
      simp [WeightedLayeredInst.encodeBits_eq])) hB_hlen (by dsimp only [B]; omega) hB_pow
  have hEnvSz : (encWLEnv (I.headerBits.length, I.width, I.depth, I.wBits)).length ≤
      16 * M + 16 := by
    have h1 := hEncB I.headerBits.length hB_hlen
    have h2 := hEncB I.width (hW_le_V.trans hV_le_B)
    have h3 := hEncB I.depth ((Nat.le_succ _).trans (hD_le_V.trans hV_le_B))
    have h4 := hEncB I.wBits (by dsimp only [B, L]; omega)
    simp only [encWLEnv_apply, length_encPair]; omega
  have hDefEnvSz : (encWLEnv wlBackend.defaultEnv).length ≤ 16 * M + 16 := by
    have h0 := hEncB 0 (Nat.zero_le B)
    change (encWLEnv (0, 0, 0, 0)).length ≤ 16 * M + 16
    simp only [encWLEnv_apply, length_encPair]; omega
  have hDefISz : (encWLInitState wlBackend.initState).length ≤ subIMax := by
    have h0 := hEncB 0 (Nat.zero_le B)
    have h1 := hEncB 1 (by dsimp only [B]; omega)
    change (encWLInitState wlInitStart).length ≤ subIMax
    simp only [wlInitStart_eq, encWLInitState_apply, encWLFields_apply, length_encPair,
      encBool_apply, List.length_singleton, subIMax]
    omega
  have hDefEdSz : (encWLEdgeState wlBackend.defaultEdge).length ≤ subEdMax := by
    have h0 := hEncB 0 (Nat.zero_le B)
    change (encWLEdgeState (0, false, false)).length ≤ subEdMax
    simp only [encWLEdgeState_apply, length_encPair, encBool_apply, List.length_singleton]
    omega
  have hDefWSz : (encWordReadState wlBackend.defaultWeight).length ≤ subWMax :=
    length_encWordReadState_le (Nat.zero_le B) (Nat.zero_le B) (Nat.zero_le B) (Nat.zero_le B)
      (by dsimp only [B]; omega)
  have hDCBound : 2000 * (M + 1) + 16 * (16 * M + 16) + 8 * subIMax + 8 * subEdMax +
      8 * subWMax + 2000 ≤ Smax := by
    dsimp only [subIMax, subEdMax, subWMax, Smax, cSp]; omega
  have hSz0 : ∀ si : WLInitState, (encWLInitState si).length ≤ subIMax →
      (encDCState encWLEnv encWLInitState encWLEdgeState encWordReadState
        (defaultDCParams wlBackend.defaultEnv, (0, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, false, 0, 0), si, wlBackend.defaultEdge,
          wlBackend.defaultWeight)).length ≤ Smax := by
    intro si hsi
    have hN0 : ∀ x ∈ ([0, 0, 1, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ), (encNat x).length ≤ M := fun x hx => by
      have hle1 : x ≤ 1 := (by decide : ∀ y ∈ ([0, 0, 1, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ), y ≤ 1) x hx
      exact hEncB x (hle1.trans (by dsimp only [B]; omega))
    exact (length_encDCState_le encWLEnv encWLInitState encWLEdgeState encWordReadState
      (defaultDCParams wlBackend.defaultEnv, (0, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
        (false, 0, true, false, 0, 0), si, wlBackend.defaultEdge, wlBackend.defaultWeight)
      (M := M) (Emax := 16 * M + 16) (Imax := subIMax) (Edmax := subEdMax) (Wmax := subWMax)
      hN0 hDefEnvSz hsi hDefEdSz hDefWSz).trans hDCBound
  have hsum9 : ∀ a b c d e f g h i j k S : ℕ,
      2 * (a + b + c + d + e + f + g + h + i + j + k) ≤ S →
      a ≤ S ∧ b ≤ S ∧ c ≤ S ∧ d ≤ S ∧ e ≤ S ∧ f ≤ S ∧ g ≤ S ∧ h ≤ S ∧ i ≤ S :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by omega
  have hB9 := hsum9 I.width I.depth (2 ^ I.blockExp) I.evalMode I.startL I.startV I.targetL
    I.targetV I.targetW I.wBits 1 B hB_pow
  have hSbd : ∀ (ctrl : DCCtrl) (inn : DCInner) (flg : DCFlags)
      (se : WLEdgeState) (sw : WordReadState),
      (∀ x ∈ [ctrl.1, ctrl.2.1, ctrl.2.2.1, ctrl.2.2.2.1, ctrl.2.2.2.2.1, ctrl.2.2.2.2.2.1,
          ctrl.2.2.2.2.2.2.1, ctrl.2.2.2.2.2.2.2,
          inn.1, inn.2.1, inn.2.2.1, inn.2.2.2.1, inn.2.2.2.2.1, inn.2.2.2.2.2.1,
          inn.2.2.2.2.2.2.1, inn.2.2.2.2.2.2.2, flg.2.1, flg.2.2.2.2.1, flg.2.2.2.2.2],
        x ≤ (I.width + 1) * (I.depth + 1) * (2 ^ I.wBits + 1) + 20) →
      (encWLEdgeState se).length ≤ subEdMax → (encWordReadState sw).length ≤ subWMax →
      (encDCState encWLEnv encWLInitState encWLEdgeState encWordReadState
        (((I.width, I.depth, 2 ^ I.blockExp, I.evalMode, I.startL, I.startV, I.targetL,
          I.targetV, I.targetW), (I.headerBits.length, I.width, I.depth, I.wBits)),
          ctrl, inn, flg, wlBackend.initState, se, sw)).length ≤ Smax := by
    intro ctrl inn flg se sw hN hse hsw
    have hN' : ∀ x ∈ [I.width, I.depth, 2 ^ I.blockExp, I.evalMode, I.startL, I.startV, I.targetL,
        I.targetV, I.targetW,
        ctrl.1, ctrl.2.1, ctrl.2.2.1, ctrl.2.2.2.1, ctrl.2.2.2.2.1, ctrl.2.2.2.2.2.1,
        ctrl.2.2.2.2.2.2.1, ctrl.2.2.2.2.2.2.2,
        inn.1, inn.2.1, inn.2.2.1, inn.2.2.2.1, inn.2.2.2.2.1, inn.2.2.2.2.2.1,
        inn.2.2.2.2.2.2.1, inn.2.2.2.2.2.2.2, flg.2.1, flg.2.2.2.2.1, flg.2.2.2.2.2],
        (encNat x).length ≤ M := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
      · exact hEncB _ hB9.1
      · exact hEncB _ hB9.2.1
      · exact hEncB _ hB9.2.2.1
      · exact hEncB _ hB9.2.2.2.1
      · exact hEncB _ hB9.2.2.2.2.1
      · exact hEncB _ hB9.2.2.2.2.2.1
      · exact hEncB _ hB9.2.2.2.2.2.2.1
      · exact hEncB _ hB9.2.2.2.2.2.2.2.1
      · exact hEncB _ hB9.2.2.2.2.2.2.2.2
      · exact hEncB x ((hN x (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hrest)).trans hB_dc)
    exact (length_encDCState_le encWLEnv encWLInitState encWLEdgeState encWordReadState
      (((I.width, I.depth, 2 ^ I.blockExp, I.evalMode, I.startL, I.startV, I.targetL,
        I.targetV, I.targetW), (I.headerBits.length, I.width, I.depth, I.wBits)),
        ctrl, inn, flg, wlBackend.initState, se, sw)
      (M := M) (Emax := 16 * M + 16) (Imax := subIMax) (Edmax := subEdMax) (Wmax := subWMax)
      hN' hEnvSz hDefISz hse hsw).trans hDCBound
  have hEdRun : ∀ l < I.depth, ∀ u < I.width, ∀ v < I.width,
      ∃ se1, DetSubRun encWLEdgeState wlBackend.edgeDone wlBackend.actEdge wlBackend.nextEdge
        I.encodeBits subEdMax PosMax 1
        (wlBackend.startEdge ((I.headerBits.length, I.width, I.depth, I.wBits), l, u, v)) se1 ∧
        wlBackend.edgeAns se1 = I.toGraph.edge l u v := by
    intro l hl u hu v hv
    set pos := I.headerBits.length + (l * I.width + u) * I.width + v
    have hpos_lt : pos < I.encodeBits.length := by
      have hget := I.encodeBits_getElem?_edge hl hu hv
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hget
      cases hget
    have hpos_le_B : pos ≤ B := hpos_lt.le.trans hB_inLen
    have hsz : ∀ d a : Bool, (encWLEdgeState (pos, d, a)).length ≤ subEdMax := fun d a => by
      have h1 := hEncB pos hpos_le_B
      simp only [encWLEdgeState_apply, length_encPair, encBool_apply, List.length_singleton]; omega
    refine ⟨(pos, true, I.toGraph.edge l u v),
      DetSubRun.of_readInput (pos := pos) (hsz false false) rfl rfl (hpos_lt.le.trans hInLenLe) ?_,
      rfl⟩
    have hget := I.encodeBits_getElem?_edge hl hu hv
    rw [hget]
    have hbeq : (some (I.toGraph.edge l u v) == some true) = I.toGraph.edge l u v := by
      cases I.toGraph.edge l u v <;> rfl
    simp only [wlBackend_nextEdge, hbeq]
    exact DetSubRun.of_done rfl (hsz true _)
  have hWRun : ∀ l ≤ I.depth, ∀ u < I.width,
      ∃ sw1, DetSubRun encWordReadState wlBackend.weightDone wlBackend.actWeight
        wlBackend.nextWeight
        I.encodeBits subWMax PosMax I.wBits
        (wlBackend.startWeight ((I.headerBits.length, I.width, I.depth, I.wBits), l, u)) sw1 ∧
        wlBackend.weightAns sw1 = I.weightFn l u := by
    intro l hl u hu
    obtain ⟨rest, hdrop⟩ := I.encodeBits_drop_weight hl hu
    set off := I.headerBits.length + I.depth * I.width * I.width + (l * I.width + u) * I.wBits
    have hpos_le : off + I.wBits ≤ I.encodeBits.length := by
      have hlen : I.encodeBits.length =
          I.headerBits.length + I.depth * I.width * I.width +
            (I.depth + 1) * I.width * I.wBits := by
        simp only [WeightedLayeredInst.encodeBits_eq, List.length_append,
          WeightedLayeredInst.length_edgeBits, WeightedLayeredInst.length_weightBits]
      have hlu : l * I.width + u + 1 ≤ (I.depth + 1) * I.width := by
        have : (l + 1) * I.width = l * I.width + I.width := by ring
        have : (l + 1) * I.width ≤ (I.depth + 1) * I.width := Nat.mul_le_mul_right _ (by omega)
        omega
      have hm := Nat.mul_le_mul_right I.wBits hlu
      have hdist : (l * I.width + u + 1) * I.wBits = (l * I.width + u) * I.wBits + I.wBits := by
        ring
      dsimp only [off]; omega
    exact wordRead_run_encodeHashWord I.encodeBits rest off I.wBits (I.weightFn l u) subWMax PosMax
      hdrop (I.weightFn_lt l u) (hpos_le.trans hInLenLe) fun bit hbit val hval => by
        have hpow : 2 ^ bit ≤ 2 ^ I.wBits := Nat.pow_le_pow_right two_pos hbit
        have h2wB : 2 ^ I.wBits ≤ B := by
          have h1 : 1 ≤ V * V := Nat.mul_pos hV_pos hV_pos
          have h2 : 2 ^ I.wBits ≤ V * V * (2 ^ I.wBits + 1) :=
            (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ h1)
          have h3 : 30 * V * V * (2 ^ I.wBits + 1) = 30 * (V * V * (2 ^ I.wBits + 1)) := by ring
          dsimp only [B]; omega
        exact length_encWordReadState_le
          ((Nat.le_add_right off I.wBits).trans (hpos_le.trans hB_inLen))
          (hbit.trans (by omega)) (by omega) (hval.le.trans (hpow.trans h2wB)) (hpow.trans h2wB)
  have hspec := layeredDCQM_valid_spec (encE := encWLEnv) (encI := encWLInitState)
    (encEd := encWLEdgeState) (encW := encWordReadState) wlBackend (G := I.toGraph)
    (w := I.weightFn) (Wmax := 2 ^ I.wBits) (blockExp := I.blockExp)
    hInitRun hInitOk hInitParams I.hwidth (Nat.one_le_pow _ _ two_pos) rfl rfl rfl
    (fun l _ u _ => (I.weightFn_lt l u).le) hEdRun hWRun hSz0 hSbd hDefEdSz hDefWSz
  obtain ⟨hBExec, hAccLe1, hBad, hMode0, hModes⟩ := hspec
  set fuel := I.headerBits.length + 1 + dcBodyFuel I.width I.depth (2 ^ I.wBits) 1 I.wBits
  have hFuelLe : fuel ≤ pBody.eval N := by
    have hev : pBody.eval N = 1000 * (N + 4) ^ 8 := by simp [pBody]
    rw [hev]
    exact wcheck_fuel_le I.width I.depth I.wBits I.headerBits.length I.hwidth hHlenLe
  obtain ⟨hSp, hHW, hAccEq⟩ := hcore I.encodeBits fuel Smax PosMax hBExec
  have hS_le : Smax ≤ pSmax.eval N := by
    simp only [pSmax, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_X, Smax]
    exact Nat.mul_le_mul_left cSp (by omega)
  have hT_le : C * (fuel + 1) *
      ((Smax + 1) ^ D + (PosMax + 1) * (Smax + 1) + I.encodeBits.length + 1) ≤
      pTime.eval N := by
    simp only [pTime, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_pow]
    refine Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.add_le_add_right hFuelLe 1)) ?_
    have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right hS_le 1) D
    have h2 := Nat.mul_le_mul_left (PosMax + 1) (Nat.add_le_add_right hS_le 1)
    dsimp only [PosMax] at h1 h2 ⊢
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h1 h2) hInLenLe) 1
  have hSp' : (auxPDAToMultiTapeCTM P).toNTM.RunsInSpace I.encodeBits (C * (cSp + 1) * L) := by
    refine (auxPDAToMultiTapeCTM_runsInSpace hSF hSp).mono ?_
    have h1 : Smax + 1 ≤ (cSp + 1) * L := by
      dsimp only [Smax]
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_left hL_pos (cSp * L)
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C h1
  have hHW0 := auxPDAToMultiTapeCTM_haltsWithin hSF hHW
  have hHW' := hHW0.mono hT_le
  have hAcc' : (auxPDAToMultiTapeCTM P).acceptCount (pTime.eval N)
        (Cfg.init (auxPDAToMultiTapeCTM P).initial I.encodeBits) =
      (layeredDCQM wlBackend).acceptCount I.encodeBits fuel (layeredDCQM wlBackend).init [] := by
    rw [hAccEq, ← auxPDAToMultiTapeCTM_acceptCount hSF _ (P.toAuxPDA.initCfg I.encodeBits)]
    exact hHW0.branchCount_eq hT_le (· == [true])
  refine ⟨hSp', hHW', ?_, ?_, ?_, ?_⟩
  · change (auxPDAToMultiTapeCTM P).acceptCount (pTime.eval N)
        (Cfg.init (auxPDAToMultiTapeCTM P).initial I.encodeBits) ≤ 1
    rw [hAcc']; exact hAccLe1
  · intro hnot
    change (auxPDAToMultiTapeCTM P).acceptCount (pTime.eval N)
        (Cfg.init (auxPDAToMultiTapeCTM P).initial I.encodeBits) = 0
    rw [hAcc']; exact hBad hnot
  · intro hiso hm0
    change (auxPDAToMultiTapeCTM P).acceptCount (pTime.eval N)
        (Cfg.init (auxPDAToMultiTapeCTM P).initial I.encodeBits) = 1
    rw [hAcc']; exact hMode0 hiso hm0
  · intro hSVlt hTVlt hST hBlk a b hiso
    have hm := hModes hSL hSVlt hTL hTVlt hST hBlk hiso
    refine ⟨?_, ?_, ?_⟩
    · intro hm1
      change (auxPDAToMultiTapeCTM P).acceptCount (pTime.eval N)
          (Cfg.init (auxPDAToMultiTapeCTM P).initial I.encodeBits) = 1 ↔ _
      rw [hAcc']; exact hm.1 hm1
    · intro hm2
      change (auxPDAToMultiTapeCTM P).acceptCount (pTime.eval N)
          (Cfg.init (auxPDAToMultiTapeCTM P).initial I.encodeBits) = 1 ↔ _
      rw [hAcc']; exact hm.2.1 hm2
    · intro hm3
      change (auxPDAToMultiTapeCTM P).acceptCount (pTime.eval N)
          (Cfg.init (auxPDAToMultiTapeCTM P).initial I.encodeBits) = 1 ↔ _
      rw [hAcc']; exact hm.2.2 (by omega)

/-- Build a full-graph `WeightedLayeredInst` (`blockExp = Nat.log2 G.depth + 1`,
`wBits = Nat.log2 W + 1`) from any `G : RectLayeredDigraph` and vertex weights bounded by `W`. -/
@[expose] def mkFullWeightedInst (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ) (W : ℕ)
    (hw : ∀ l ≤ G.depth, ∀ u < G.width, w l u ≤ W)
    (evalMode startL startV targetL targetV targetW : ℕ) : WeightedLayeredInst where
  width := G.width
  depth := G.depth
  hwidth := G.hwidth
  edge l u v := G.edge l.val u.val v.val
  wBits := Nat.log2 W + 1
  weight l u := ⟨w l.val u.val,
    (hw l.val (Nat.lt_succ_iff.mp l.isLt) u.val u.isLt).trans_lt Nat.lt_log2_self⟩
  blockExp := Nat.log2 G.depth + 1
  evalMode := evalMode
  startL := startL
  startV := startV
  targetL := targetL
  targetV := targetV
  targetW := targetW

/-- **`Lemma \ref{lemma:wcheck}` (`reach.tex:30-38`)**:
There exist unambiguous nondeterministic machines `WeightCheck` and `WeightEval` (single fixed
finite-state binary `MultiTapeCTM`s) such that for every layered digraph `G` on `V` vertices,
vertex weight assignment `w : V → ℕ` with maximum weight `W`, and vertices `s, t ∈ V`:
- **(i)** `WeightCheck` decides whether `w` is min-isolating for `G` (`def:isor`);
- **(ii)** when `w` is min-isolating for `G`, `WeightEval` decides `s → t` reachability, decides
  whether the minimum-weight `s → t` path has weight `targetW`, and computes every bit of
  `w(G, s, t)`.
Both run in simultaneous time `poly(log W, |V|)` and work space `O(log W + log |V|)`. -/
theorem lemma_wcheck :
    ∃ (K : ℕ) (State : Type) (_ : Finite State) (M : MultiTapeCTM K Bool State)
      (pTime : Polynomial ℕ) (cSpace : ℕ),
      ∀ (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ) (W : ℕ)
        (hw : ∀ l ≤ G.depth, ∀ u < G.width, w l u ≤ W),
        let wV : Fin (G.depth + 1) × Fin G.width → ℕ := fun x => w x.1.val x.2.val
        let T := pTime.eval (G.numVertices + Nat.log2 W + 1)
        let S := cSpace * (Nat.log2 W + Nat.log2 G.numVertices + 2)
        -- (i) `WeightCheck(G, w)` (mode `0`):
        (let encWC := encWeightedLayeredInst (mkFullWeightedInst G w W hw 0 0 0 0 0 0)
         M.toNTM.RunsInSpace encWC S ∧
         M.HaltsWithin T (Cfg.init M.initial encWC) ∧
         M.acceptCount T (Cfg.init M.initial encWC) ≤ 1 ∧
         (M.acceptCount T (Cfg.init M.initial encWC) = 1 ↔
           ∀ a b : Fin (G.depth + 1) × Fin G.width, IsMinIsolatingPair G.toLayeredDigraph wV a b)) ∧
        -- (ii) `WeightEval(G, w, s, t)` (modes `1, 2, 3`):
        (∀ (a b : Fin (G.depth + 1) × Fin G.width),
          a.1.val ≤ b.1.val →
          (∀ x y : Fin (G.depth + 1) × Fin G.width, IsMinIsolatingPair G.toLayeredDigraph wV x y) →
          (let encR := encWeightedLayeredInst
            (mkFullWeightedInst G w W hw 1 a.1.val a.2.val b.1.val b.2.val 0)
           M.toNTM.RunsInSpace encR S ∧
           M.HaltsWithin T (Cfg.init M.initial encR) ∧
           M.acceptCount T (Cfg.init M.initial encR) ≤ 1 ∧
           (M.acceptCount T (Cfg.init M.initial encR) = 1 ↔
             Nonempty (G.toLayeredDigraph.Path a b))) ∧
          (∀ targetW ≤ (G.depth + 1) * W,
           let encEq := encWeightedLayeredInst
             (mkFullWeightedInst G w W hw 2 a.1.val a.2.val b.1.val b.2.val targetW)
           M.toNTM.RunsInSpace encEq S ∧
           M.HaltsWithin T (Cfg.init M.initial encEq) ∧
           M.acceptCount T (Cfg.init M.initial encEq) ≤ 1 ∧
           (M.acceptCount T (Cfg.init M.initial encEq) = 1 ↔
             ∃ p : G.toLayeredDigraph.Path a b, fullPathWeight wV p = targetW ∧
               ∀ q : G.toLayeredDigraph.Path a b, fullPathWeight wV p ≤ fullPathWeight wV q)) ∧
          (∀ bit ≤ (G.depth + 1) * W,
           let encBit := encWeightedLayeredInst
             (mkFullWeightedInst G w W hw 3 a.1.val a.2.val b.1.val b.2.val bit)
           M.toNTM.RunsInSpace encBit S ∧
           M.HaltsWithin T (Cfg.init M.initial encBit) ∧
           M.acceptCount T (Cfg.init M.initial encBit) ≤ 1 ∧
           (M.acceptCount T (Cfg.init M.initial encBit) = 1 ↔
             ∃ p : G.toLayeredDigraph.Path a b,
               (∀ q : G.toLayeredDigraph.Path a b, fullPathWeight wV p ≤ fullPathWeight wV q) ∧
               (fullPathWeight wV p).testBit bit = true))) := by
  obtain ⟨K, State, hFin, M, pTime, cSpace, hblk⟩ := lemma_wcheck_blocks
  refine ⟨K, State, hFin, M, pTime, cSpace, fun G w W hw => ?_⟩
  have h2b : 2 ^ (Nat.log2 G.depth + 1) ≤ 2 * (G.depth + 1) := by
    by_cases h0 : G.depth = 0
    · simp [h0]
    · have h1 := Nat.log2_self_le h0
      rw [pow_succ']; omega
  have hDlt : G.depth < 2 ^ (Nat.log2 G.depth + 1) := Nat.lt_log2_self
  have hWlt : W < 2 ^ (Nat.log2 W + 1) := Nat.lt_log2_self
  have hMkEq : ∀ mode sL sV tL tV tW,
      let I := mkFullWeightedInst G w W hw mode sL sV tL tV tW
      I.toGraph.width = G.width ∧ I.toGraph.depth = G.depth ∧
      (∀ l < G.depth, ∀ u < G.width, ∀ v < G.width, I.toGraph.edge l u v = G.edge l u v) ∧
      (∀ l ≤ G.depth, ∀ u < G.width, I.weightFn l u = w l u) := fun mode sL sV tL tV tW => by
    refine ⟨rfl, rfl, fun l hl u hu v hv => ?_, fun l hl u hu => ?_⟩
    · simp [mkFullWeightedInst, WeightedLayeredInst.toGraph_edge, hl, hu, hv]
    · simp [mkFullWeightedInst, WeightedLayeredInst.weightFn_eq, Nat.lt_succ_of_le hl, hu]
  have hIG_all : ∀ mode sL sV tL tV tW,
      (mkFullWeightedInst G w W hw mode sL sV tL tV tW).toGraph.toLayeredDigraph =
        G.toLayeredDigraph := by
    intro mode sL sV tL tV tW
    rw [RectLayeredDigraph.toLayeredDigraph_eq, RectLayeredDigraph.toLayeredDigraph_eq]
    congr 1; congr 1
    funext x y
    apply propext
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
    · have hy : y.1.val < G.depth + 1 := y.1.isLt
      have hl : x.1.val < G.depth := by omega
      have hx : x.2.val < G.width := x.2.isLt
      have hyw : y.2.val < G.width := y.2.isLt
      rwa [(hMkEq mode sL sV tL tV tW).2.2.1 x.1.val hl x.2.val hx y.2.val hyw] at h2
    · have hl : x.1.val < G.depth := by have := y.1.isLt; omega
      rwa [(hMkEq mode sL sV tL tV tW).2.2.1 x.1.val hl x.2.val x.2.isLt y.2.val y.2.isLt]
  have hIW_all : ∀ mode sL sV tL tV tW,
      (mkFullWeightedInst G w W hw mode sL sV tL tV tW).weightV =
        fun z => w z.1.val z.2.val := by
    intro mode sL sV tL tV tW
    funext z
    have hl : z.1.val ≤ G.depth := Nat.lt_succ_iff.mp z.1.isLt
    have hu : z.2.val < G.width := z.2.isLt
    exact (hMkEq mode sL sV tL tV tW).2.2.2 z.1.val hl z.2.val hu
  have hIsoEquiv : ∀ mode sL sV tL tV tW,
      IsMinIsolatingBlocks (mkFullWeightedInst G w W hw mode sL sV tL tV tW).toGraph
        (mkFullWeightedInst G w W hw mode sL sV tL tV tW).weightV
        (mkFullWeightedInst G w W hw mode sL sV tL tV tW).blockExp ↔
        ∀ x y : Fin (G.depth + 1) × Fin G.width,
          IsMinIsolatingPair G.toLayeredDigraph (fun z => w z.1.val z.2.val) x y := by
    intro mode sL sV tL tV tW
    change IsMinIsolatingBlocks _ _ (Nat.log2 G.depth + 1) ↔ _
    rw [isMinIsolatingBlocks_of_depth_le
      (G := (mkFullWeightedInst G w W hw mode sL sV tL tV tW).toGraph)
      (b := Nat.log2 G.depth + 1) hDlt.le,
      hIG_all mode sL sV tL tV tW, hIW_all mode sL sV tL tV tW]
    exact Iff.rfl
  have hSpEq : ∀ mode sL sV tL tV tW,
      cSpace * ((mkFullWeightedInst G w W hw mode sL sV tL tV tW).wBits +
        Nat.log2 (mkFullWeightedInst G w W hw mode sL sV tL tV tW).toGraph.numVertices + 1) =
      cSpace * (Nat.log2 W + Nat.log2 G.numVertices + 2) := fun _ _ _ _ _ _ => by
    simp only [mkFullWeightedInst, RectLayeredDigraph.numVertices_eq,
      WeightedLayeredInst.toGraph_depth, WeightedLayeredInst.toGraph_width]
    congr 1; omega
  have hTEq : ∀ mode sL sV tL tV tW,
      pTime.eval ((mkFullWeightedInst G w W hw mode sL sV tL tV tW).toGraph.numVertices +
        (mkFullWeightedInst G w W hw mode sL sV tL tV tW).wBits) =
      pTime.eval (G.numVertices + Nat.log2 W + 1) := fun _ _ _ _ _ _ => by
    simp only [mkFullWeightedInst, RectLayeredDigraph.numVertices_eq,
      WeightedLayeredInst.toGraph_depth, WeightedLayeredInst.toGraph_width, Nat.add_assoc]
  constructor
  · set I0 := mkFullWeightedInst G w W hw 0 0 0 0 0 0
    have h0 := hblk I0 h2b (Nat.zero_le 3) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _)
    dsimp only [I0] at h0
    rw [hSpEq, hTEq] at h0
    refine ⟨h0.1, h0.2.1, h0.2.2.1, ?_⟩
    rw [← hIsoEquiv 0 0 0 0 0 0]
    constructor
    · intro h1; by_contra hnot; have := h0.2.2.2.1 hnot; dsimp only [I0] at h1; omega
    · intro hiso; exact h0.2.2.2.2.1 hiso rfl
  · intro a b hab hiso
    have hBlk : b.1.val ≤ (a.1.val / 2 ^ (Nat.log2 G.depth + 1) + 1) *
        2 ^ (Nat.log2 G.depth + 1) := by
      have h1 : b.1.val ≤ G.depth := Nat.lt_succ_iff.mp b.1.isLt
      have h2 : 1 * 2 ^ (Nat.log2 G.depth + 1) ≤
          (a.1.val / 2 ^ (Nat.log2 G.depth + 1) + 1) * 2 ^ (Nat.log2 G.depth + 1) :=
        Nat.mul_le_mul_right _ (Nat.succ_pos _)
      omega
    refine ⟨?_, ?_, ?_⟩
    · set I1 := mkFullWeightedInst G w W hw 1 a.1.val a.2.val b.1.val b.2.val 0
      have h1 := hblk I1 h2b (by decide : 1 ≤ 3) (Nat.lt_succ_iff.mp a.1.isLt) a.2.isLt.le
        (Nat.lt_succ_iff.mp b.1.isLt) b.2.isLt.le (Nat.zero_le _)
      dsimp only [I1] at h1
      rw [hSpEq, hTEq] at h1
      have hI1 := (hIsoEquiv 1 a.1.val a.2.val b.1.val b.2.val 0).mpr hiso
      have hm1 := (h1.2.2.2.2.2 a.2.isLt b.2.isLt hab hBlk hI1).1 rfl
      rw [hIG_all 1 a.1.val a.2.val b.1.val b.2.val 0] at hm1
      refine ⟨h1.1, h1.2.1, h1.2.2.1, hm1⟩
    · intro targetW htw
      set I2 := mkFullWeightedInst G w W hw 2 a.1.val a.2.val b.1.val b.2.val targetW
      have htw' : targetW ≤ (G.depth + 1) * 2 ^ (Nat.log2 W + 1) :=
        htw.trans (Nat.mul_le_mul_left _ hWlt.le)
      have h2 := hblk I2 h2b (by decide : 2 ≤ 3) (Nat.lt_succ_iff.mp a.1.isLt) a.2.isLt.le
        (Nat.lt_succ_iff.mp b.1.isLt) b.2.isLt.le htw'
      dsimp only [I2] at h2
      rw [hSpEq, hTEq] at h2
      have hI2 := (hIsoEquiv 2 a.1.val a.2.val b.1.val b.2.val targetW).mpr hiso
      have hm2 := (h2.2.2.2.2.2 a.2.isLt b.2.isLt hab hBlk hI2).2.1 rfl
      rw [hIG_all 2 a.1.val a.2.val b.1.val b.2.val targetW,
        hIW_all 2 a.1.val a.2.val b.1.val b.2.val targetW] at hm2
      refine ⟨h2.1, h2.2.1, h2.2.2.1, hm2⟩
    · intro bit hbit
      set I3 := mkFullWeightedInst G w W hw 3 a.1.val a.2.val b.1.val b.2.val bit
      have hbit' : bit ≤ (G.depth + 1) * 2 ^ (Nat.log2 W + 1) :=
        hbit.trans (Nat.mul_le_mul_left _ hWlt.le)
      have h3 := hblk I3 h2b (by decide : 3 ≤ 3) (Nat.lt_succ_iff.mp a.1.isLt) a.2.isLt.le
        (Nat.lt_succ_iff.mp b.1.isLt) b.2.isLt.le hbit'
      dsimp only [I3] at h3
      rw [hSpEq, hTEq] at h3
      have hI3 := (hIsoEquiv 3 a.1.val a.2.val b.1.val b.2.val bit).mpr hiso
      have hm3 := (h3.2.2.2.2.2 a.2.isLt b.2.isLt hab hBlk hI3).2.2 rfl
      rw [hIG_all 3 a.1.val a.2.val b.1.val b.2.val bit,
        hIW_all 3 a.1.val a.2.val b.1.val b.2.val bit] at hm3
      refine ⟨h3.1, h3.2.1, h3.2.2.1, hm3⟩

end LemmaWCheck

end Papers.arxiv_2512_09374
