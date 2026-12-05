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

public import Papers.arxiv_2512_09374.SearchApplicationsPlanarEval2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Minimum-Weight Planar Perfect Matching & Red-Blue Exact Matching in `CLP` and `CL`

Completes the semantic correctness of `planarCircuitUniform cW isRB` (`planarCircuitUniform_eval`)
and applies `UniformTC1_subset_CLP` + `minWeightSearch_CLPSearch_of_fixedCard_agree` to establish
Corollary `cor:srchalgos` (Parts 1 & 2) of `search.tex`:

- `minWeightPlanarMatching_CLPSearch` / `minWeightPlanarMatching_CLSearch` (Part 1)
- `minWeightPlanarRedBlueMatching_CLPSearch` / `minWeightPlanarRedBlueMatching_CLSearch` (Part 2)
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity Cslib.Complexity.Graph Polynomial Matrix TauCeti

section PlanarCircuitEval

private theorem plS8_eval_apply (cW : ℕ) (isRB : Bool) (L : ℕ)
    (x : Fin (plWtot cW isRB L) → Bool) (dst : Fin (plWtot cW isRB L)) :
    ((plS8Uniform cW isRB).block L).eval x dst =
      xor false (decide (plS8Th cW isRB L dst.val ≤
        ∑ src : Fin (plWtot cW isRB L), plS8WW cW isRB L dst.val src.val * (x src).toNat)) := by
  rw [plS8Uniform_block]
  exact LayeredBlock.eval_oneLayer _ _ _ _ _ x dst

private theorem plS9_eval_apply (cW : ℕ) (isRB : Bool) (L : ℕ)
    (x : Fin (plWtot cW isRB L) → Bool) (dst : Fin (plWtot cW isRB L)) :
    ((plS9Uniform cW isRB).block L).eval x dst =
      xor false (decide (1 ≤
        ∑ src : Fin (plWtot cW isRB L), plS9WW cW isRB L dst.val src.val * (x src).toNat)) := by
  rw [plS9Uniform_block]
  exact LayeredBlock.eval_oneLayer _ _ _ _ _ x dst

private theorem plS7_eval_apply (cW : ℕ) (isRB : Bool) (L : ℕ)
    (x : Fin (plWtot cW isRB L) → Bool) (dst : Fin (plWtot cW isRB L)) :
    ((plS7Uniform cW isRB).block L).eval x dst =
      if h : dst.val < parSqrtWidth (plCarry6L cW isRB L) (plPmaxL cW isRB L)
          (plVL cW isRB L) (plDdegL cW isRB L) then
        (parBerkDetSqrtBlock (plCarry6L cW isRB L) (plPmaxL cW isRB L) (plVL cW isRB L)
          (plDdegL cW isRB L)).eval
          (fun j => x ⟨j.val, lt_of_lt_of_le j.isLt (by unfold plWtot plPSWL; omega)⟩) ⟨dst.val, h⟩
      else x dst := by
  rw [plS7Uniform_block]
  rw [LayeredBlock.eval_padRight]
  split_ifs with h
  · rw [parBerkDetSqrtUniform_eval]
  · rfl

private theorem planarCircuitUniform_eval_valid {cW : ℕ} {isRB : Bool} {m : ℕ}
    {P : SimplePlanarGraph m} {isRed : Fin P.graph.edges.length → Bool} {kRed : Fin (m + 1)}
    {W : Fin (planarEcap m) → ℕ} {thr : ℕ} {w : List Bool}
    (hw : ValidPlanarQueryWord cW isRB m P isRed kRed W thr w) :
    (((planarCircuitUniform cW isRB).block w.length).toCircuit w.length
        ⟨0, plWtot_pos cW isRB w.length⟩).eval (fun i => w[i.val]'i.isLt) = true ↔
      ∃ M : PerfectMatching (Fin (2 * m)),
        IsGraphMatching P M ∧
        (isRB = true → (matchingEdgeSet P M |>.filter fun e => isRed e = true).card = kRed.val) ∧
        subsetWeight W (matchingIndicator P M) ≤ thr := by
  classical
  set L := w.length
  set Wtot := plWtot cW isRB L
  set B := plBL cW isRB L
  set mult := plMultL cW isRB L
  set MB := plMBL cW isRB L
  set Ddeg := plDdegL cW isRB L
  set Pmax := plPmaxL cW isRB L
  set ori := kasteleynOriOfForest P (detBfsDualSpanningForest P)
  let wExp (e : Fin P.graph.edges.length) : ℕ :=
    mult * W ⟨e.val, lt_of_lt_of_le e.isLt P.edges_length_le_ecap⟩ +
      if isRed e = true then 1 else 0
  have hmL : plML cW isRB L = m := (planar_stages14_eval hw).1
  have hVL : plVL cW isRB L = 2 * m := by dsimp only [plVL_eq, planarV_eq]; rw [hmL]
  have hBWL : plBWL cW isRB L = srchBFn (planarEcap m) (planarInBits cW m) := by
    dsimp only [plBWL_eq, plBInL_eq, plEcapL_eq]; rw [hmL]
  have hMult_eq : mult = if isRB then m + 1 else 1 := by
    unfold mult; dsimp only [plMultL_eq]; rw [hmL]
  have hD1 : Ddeg + 1 = MB := plDdegL_add_one cW isRB L
  have hBpos : 0 < B := plBL_pos cW isRB L
  have hMpos : 0 < mult := plMultL_pos cW isRB L
  have hMBpos : 0 < MB := plMBL_pos cW isRB L
  have hVpos : 0 < 2 * m := by have := hw.hm; omega
  have hW_all := plWtot_all_bounds cW isRB L
  have hPS := hW_all.2.2.2.2.2.2.1
  have hS8 := hW_all.2.2.2.2.2.2.2
  rw [LayeredBlock.eval_toCircuit]
  set x0 : Fin Wtot → Bool := fun r => if h : r.val < L then w[r.val]'h else false
  set x4 := ((plS4Uniform cW isRB).block L).eval (((plS3bUniform cW isRB).block L).eval
    (((plS3aUniform cW isRB).block L).eval (((plS2Uniform cW isRB).block L).eval
      (((plS1Uniform cW isRB).block L).eval x0))))
  set x6 := ((plS6Uniform cW isRB).block L).eval (((plS5cUniform cW isRB).block L).eval
    (((plS5bUniform cW isRB).block L).eval (((plS5aUniform cW isRB).block L).eval x4)))
  set x7 := ((plS7Uniform cW isRB).block L).eval x6
  set x8 := ((plS8Uniform cW isRB).block L).eval x7
  have hchain : ((planarCircuitUniform cW isRB).block L).eval x0 ⟨0, plWtot_pos cW isRB L⟩ =
      ((plS9Uniform cW isRB).block L).eval x8 ⟨0, plWtot_pos cW isRB L⟩ := by
    rw [planarCircuitUniform_block]
    simp only [LayeredBlock.eval_seq]; rfl
  rw [hchain]
  obtain ⟨hx6_thr, hx6_kred, hx6_even, hx6_mat⟩ := planar_stages56_eval hw
  -- Stage 7 preserves carry `[0, B + mult + 1)` and outputs `decide (pfaffian.coeff d ≠ 0)`.
  have hx7_carry : ∀ (i : Fin (plCarry6L cW isRB L)) (hi : i.val < Wtot),
      x7 ⟨i.val, hi⟩ = x6 ⟨i.val, hi⟩ := fun i hi => by
    have hi_ps : i.val < parSqrtWidth (plCarry6L cW isRB L) (plPmaxL cW isRB L)
        (plVL cW isRB L) (plDdegL cW isRB L) := by dsimp only [parSqrtWidth_eq]; omega
    dsimp only [x7]
    rw [plS7_eval_apply, dite_eq_left hi_ps, parBerkDetSqrtBlock_eval_carry _ i]
  have hx7_pf : ∀ (p : ℕ) (hp_le : p ≤ Pmax) (hp : p.Prime) (hpD : 2 * Ddeg < p)
      (d : Fin (Ddeg + 1)) (hdst : plCarry6L cW isRB L + p * plCopyWL cW isRB L + d.val < Wtot),
      x7 ⟨plCarry6L cW isRB L + p * plCopyWL cW isRB L + d.val, hdst⟩ =
        decide ((pfaffian (kasteleynMatrix P ori (fun e => (X : (ZMod p)[X]) ^ wExp e))).coeff
          d.val ≠ 0) := by
    intro p hp_le hp hpD d hdst
    have : Fact p.Prime := ⟨hp⟩
    have hsq_le : binomSqrtWidth p Ddeg ≤ plCopyWL cW isRB L :=
      (binomSqrtWidth_mono_p (hp_le.trans (le_max_left Pmax 2))).trans (le_max_right _ _)
    have hd_copy : d.val < plCopyWL cW isRB L :=
      lt_of_lt_of_le (by dsimp only [binomSqrtWidth_eq]; omega) hsq_le
    have hmul := LayeredBlock.mul_add_lt_mul (K := Pmax + 1) (W := plCopyWL cW isRB L)
      (Nat.lt_succ_of_le hp_le) hd_copy
    have hdst_ps : plCarry6L cW isRB L + p * plCopyWL cW isRB L + d.val <
        parSqrtWidth (plCarry6L cW isRB L) (plPmaxL cW isRB L) (plVL cW isRB L)
          (plDdegL cW isRB L) := by
      dsimp only [parSqrtWidth_eq]; dsimp only [plCopyWL_eq, Pmax] at hmul ⊢; omega
    dsimp only [x7]
    rw [plS7_eval_apply, dite_eq_left hdst_ps]
    have hcast : ∀ (f6 : Fin Wtot → Bool) (V' : ℕ) (hVeq : V' = 2 * m)
        (hi : plCarry6L cW isRB L + p * parSqrtCopyW Pmax V' Ddeg + d.val <
          parSqrtWidth (plCarry6L cW isRB L) Pmax V' Ddeg)
        (hle : parSqrtWidth (plCarry6L cW isRB L) Pmax V' Ddeg ≤ Wtot),
        EncodesPolyMat (D := 3 * Ddeg)
          (kasteleynMatrix P ori (fun e => (X : (ZMod p)[X]) ^ wExp e))
          (fun wi : Fin (berkDetWidth p (2 * m) (3 * Ddeg)) =>
            f6 ⟨plCarry6L cW isRB L + p * parSqrtCopyW Pmax V' Ddeg + wi.val,
              lt_of_lt_of_le (by
                have hleW : berkDetWidth p (2 * m) (3 * Ddeg) ≤ parSqrtCopyW Pmax V' Ddeg := by
                  rw [hVeq]
                  exact (berkDetWidth_mono_p (hp_le.trans (le_max_left _ 2))).trans
                    (le_max_left _ _)
                have hmul := LayeredBlock.mul_add_lt_mul (K := Pmax + 1)
                  (W := parSqrtCopyW Pmax V' Ddeg) (Nat.lt_succ_of_le hp_le)
                  (lt_of_lt_of_le wi.isLt hleW)
                dsimp only [parSqrtWidth_eq]; omega) hle⟩) →
        (parBerkDetSqrtBlock (plCarry6L cW isRB L) Pmax V' Ddeg).eval
          (fun j => f6 ⟨j.val, lt_of_lt_of_le j.isLt hle⟩)
          ⟨plCarry6L cW isRB L + p * parSqrtCopyW Pmax V' Ddeg + d.val, hi⟩ =
        decide ((pfaffian (kasteleynMatrix P ori (fun e => (X : (ZMod p)[X]) ^ wExp e))).coeff
          d.val ≠ 0) := by
      rintro f6 _ rfl hi hle hmat
      exact parBerkDetSqrtBlock_eval (s := 2 * m) (D := Ddeg) hp_le hpD hVpos ⟨m, by omega⟩
        (kasteleynMatrix P ori (fun e => (X : (ZMod p)[X]) ^ wExp e))
        (pfaffian (kasteleynMatrix P ori (fun e => (X : (ZMod p)[X]) ^ wExp e)))
        (pfaffian_sq_eq_det (kasteleynMatrix_isSkewSymm P ori _)) _ hmat d
    exact hcast x6 (plVL cW isRB L) hVL hdst_ps hPS (hx6_mat p hp_le hp hpD)
  -- Stage 9 + Stage 8 evaluation.
  rw [plS9_eval_apply, Bool.false_xor, decide_eq_true_eq]
  have hL_eq : L = planarQueryLen cW isRB m := hw.hlen
  have hww9 : ∀ src : Fin Wtot, plS9WW cW isRB L 0 src.val =
      if src.val < plS8End cW isRB L then 1 else 0 := fun src => by
    dsimp only [plS9WW_eq]; rw [hmL, hL_eq]; simp [hw.hm]
  simp_rw [hww9]; rw [pl_sum_ite_one_eq_card, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  have hx6_thr' : ∀ (t : Fin B) (ht : t.val < Wtot), x6 ⟨t.val, ht⟩ = decide (t.val ≤ thr) :=
    hx6_thr
  have hx6_kred' : ∀ (r : Fin mult) (hr : B + r.val < Wtot),
      x6 ⟨B + r.val, hr⟩ = decide (r.val = kRed.val) := hx6_kred
  have hx6_even' : ∀ (he : B + mult < Wtot),
      x6 ⟨B + mult, he⟩ =
        decide (∀ u : Fin (2 * m), Even (P.graph.componentVertexSet u.val).card) :=
    fun he => (hx6_even he).trans (decide_eq_decide.mpr Iff.rfl)
  have hx8_iff : (Finset.univ.filter fun s : Fin Wtot => s.val < plS8End cW isRB L ∧
    x8 s = true).Nonempty ↔
      (∀ u : Fin (2 * m), Even (P.graph.componentVertexSet u.val).card) ∧
      ∃ p ≤ Pmax, p.Prime ∧ 2 * Ddeg < p ∧
        ∃ d ≤ Ddeg, d / mult ≤ thr ∧ d % mult = kRed.val ∧
          (pfaffian (kasteleynMatrix P ori (fun e => (X : (ZMod p)[X]) ^ wExp e))).coeff d ≠ 0 := by
    have hCarry_W : B + mult < Wtot := by
      dsimp only [plPSWL_eq, parSqrtWidth_eq, plCarry6L_eq] at hPS; omega
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨_, hs8, hx8t⟩ := Finset.mem_filter.mp hs
      set p := s.val / MB; set d := s.val % MB
      have hp_le : p ≤ Pmax := by
        have h1 : s.val < (Pmax + 1) * MB := hs8
        have h2 := Nat.div_lt_of_lt_mul (mul_comm (Pmax + 1) MB ▸ h1); omega
      have hd_lt : d < MB := Nat.mod_lt _ hMBpos
      dsimp only [x8] at hx8t
      rw [plS8_eval_apply, Bool.false_xor, decide_eq_true_eq] at hx8t
      by_cases hcond : p.Prime ∧ 2 * Ddeg < p
      · obtain ⟨hp, hpD⟩ := hcond
        have hth : plS8Th cW isRB L s.val = 4 := by
          dsimp only [plS8Th_eq]; change (if s.val < plS8End cW isRB L then
            if p.Prime ∧ 2 * Ddeg < p then 4 else 1 else 1) = 4
          simp [hs8, hp, hpD]
        set w4 := plCarry6L cW isRB L + p * plCopyWL cW isRB L + d
        have hw4_W : w4 < Wtot := by
          have hsq_le : binomSqrtWidth p Ddeg ≤ plCopyWL cW isRB L :=
            (binomSqrtWidth_mono_p (hp_le.trans (le_max_left Pmax 2))).trans (le_max_right _ _)
          have hd_c : d < plCopyWL cW isRB L :=
            lt_of_lt_of_le (by dsimp only [binomSqrtWidth_eq]; omega) hsq_le
          have hmul := LayeredBlock.mul_add_lt_mul (K := Pmax + 1) (W := plCopyWL cW isRB L)
            (Nat.lt_succ_of_le hp_le) hd_c
          unfold w4; dsimp only [plPSWL_eq, parSqrtWidth_eq] at hPS; dsimp only [plCopyWL_eq,
            Pmax] at hmul ⊢; omega
        have hww : ∀ src : Fin Wtot, plS8WW cW isRB L s.val src.val =
            if src.val = B + mult ∨ src.val = d / mult ∨ src.val = B + d % mult ∨ src.val = w4
            then 1 else 0 := fun src => by
          dsimp only [plS8WW_eq]
          change (if s.val < plS8End cW isRB L then if p.Prime ∧ 2 * Ddeg < p then
            if src.val = B + mult ∨ src.val = d / mult ∨ src.val = B + d % mult ∨ src.val = w4
            then 1 else 0 else 0 else 0) = _
          simp [hs8, hp, hpD]
        rw [hth] at hx8t; simp_rw [hww] at hx8t
        have hq_lt : d / mult < B := Nat.div_lt_of_lt_mul hd_lt
        have hr_lt : d % mult < mult := Nat.mod_lt _ hMpos
        have hw4_ge : B + mult + 1 ≤ w4 := by unfold w4; dsimp only [plCarry6L_eq]; omega
        rw [pl_sum_four (s1 := ⟨B + mult, hCarry_W⟩) (s2 := ⟨d / mult, by omega⟩)
          (s3 := ⟨B + d % mult, by omega⟩) (s4 := ⟨w4, hw4_W⟩)
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          (by dsimp; omega) (by dsimp; omega) x7] at hx8t
        rw [hx7_carry ⟨B + mult, by dsimp only [plCarry6L_eq]; omega⟩ hCarry_W, hx6_even' hCarry_W,
          hx7_carry ⟨d / mult, by dsimp only [plCarry6L_eq]; omega⟩ (by omega),
          hx6_thr' ⟨d / mult, hq_lt⟩ (by omega),
          hx7_carry ⟨B + d % mult, by dsimp only [plCarry6L_eq]; omega⟩ (by omega),
          hx6_kred' ⟨d % mult, hr_lt⟩ (by omega),
          hx7_pf p hp_le hp hpD ⟨d, hD1.symm ▸ hd_lt⟩ hw4_W] at hx8t
        dsimp only at hx8t
        have h1 : decide (∀ u : Fin (2 * m), Even (P.graph.componentVertexSet u.val).card) =
          true := by
          by_contra hf
          have a := Bool.toNat_le (decide (d / mult ≤ thr))
          have b := Bool.toNat_le (decide (d % mult = kRed.val))
          have c := Bool.toNat_le (!decide ((pfaffian (kasteleynMatrix P ori
            (fun e => (X : (ZMod p)[X]) ^ wExp e))).coeff d = 0))
          simp [Bool.eq_false_iff.mpr hf] at hx8t; omega
        have h2 : decide (d / mult ≤ thr) = true := by
          by_contra hf
          have a := Bool.toNat_le (decide (∀ u : Fin (2 * m),
            Even (P.graph.componentVertexSet u.val).card))
          have b := Bool.toNat_le (decide (d % mult = kRed.val))
          have c := Bool.toNat_le (!decide ((pfaffian (kasteleynMatrix P ori
            (fun e => (X : (ZMod p)[X]) ^ wExp e))).coeff d = 0))
          simp [Bool.eq_false_iff.mpr hf] at hx8t; omega
        have h3 : decide (d % mult = kRed.val) = true := by
          by_contra hf
          have a := Bool.toNat_le (decide (∀ u : Fin (2 * m),
            Even (P.graph.componentVertexSet u.val).card))
          have b := Bool.toNat_le (decide (d / mult ≤ thr))
          have c := Bool.toNat_le (!decide ((pfaffian (kasteleynMatrix P ori
            (fun e => (X : (ZMod p)[X]) ^ wExp e))).coeff d = 0))
          simp [Bool.eq_false_iff.mpr hf] at hx8t; omega
        have h4 : decide
            ((pfaffian (kasteleynMatrix P ori
              (fun e => (X : (ZMod p)[X]) ^ wExp e))).coeff d ≠ 0) = true := by
          by_contra hf
          have a := Bool.toNat_le (decide (∀ u : Fin (2 * m),
            Even (P.graph.componentVertexSet u.val).card))
          have b := Bool.toNat_le (decide (d / mult ≤ thr))
          have c := Bool.toNat_le (decide (d % mult = kRed.val))
          simp [Bool.eq_false_iff.mpr hf] at hx8t; omega
        exact ⟨of_decide_eq_true h1, p, hp_le, hp, hpD, d, by omega,
          of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true h4⟩
      · have hth : plS8Th cW isRB L s.val = 1 := by
          dsimp only [plS8Th_eq]; change (if s.val < plS8End cW isRB L then
            if p.Prime ∧ 2 * Ddeg < p then 4 else 1 else 1) = 1
          simp [hs8, hcond]
        have hww : ∀ src : Fin Wtot, plS8WW cW isRB L s.val src.val = 0 := fun src => by
          dsimp only [plS8WW_eq]; change (if s.val < plS8End cW isRB L then
            if p.Prime ∧ 2 * Ddeg < p then _ else 0 else 0) = 0
          simp [hs8, hcond]
        rw [hth] at hx8t; simp_rw [hww] at hx8t; simp at hx8t
    · rintro ⟨heven, p, hp_le, hp, hpD, d, hd_le, hd_div, hd_mod, hnz⟩
      have hd_lt : d < MB := by omega
      have hs8 : p * MB + d < plS8End cW isRB L := by
        dsimp only [plS8End_eq]
        have h1 := Nat.mul_le_mul_right MB (Nat.succ_le_of_lt (Nat.lt_succ_of_le hp_le))
        rw [Nat.succ_mul, Nat.succ_eq_add_one] at h1; dsimp only [Pmax, MB] at h1 hd_lt ⊢; omega
      have hsW : p * MB + d < Wtot := lt_of_lt_of_le hs8 hS8
      refine ⟨⟨p * MB + d, hsW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs8, ?_⟩⟩
      dsimp only [x8]
      rw [plS8_eval_apply]
      have hdiv : (p * MB + d) / MB = p := by
        rw [mul_comm p MB, Nat.mul_add_div hMBpos, Nat.div_eq_of_lt hd_lt, add_zero]
      have hmod : (p * MB + d) % MB = d := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd_lt]
      have hth : plS8Th cW isRB L (p * MB + d) = 4 := by
        dsimp only [plS8Th_eq]; change (if p * MB + d < plS8End cW isRB L then
          if ((p * MB + d) / MB).Prime ∧ 2 * Ddeg < (p * MB + d) / MB then 4 else 1 else 1) = 4
        simp [hs8, hdiv, hp, hpD]
      set w4 := plCarry6L cW isRB L + p * plCopyWL cW isRB L + d
      have hw4_W : w4 < Wtot := by
        have hsq_le : binomSqrtWidth p Ddeg ≤ plCopyWL cW isRB L :=
          (binomSqrtWidth_mono_p (hp_le.trans (le_max_left Pmax 2))).trans (le_max_right _ _)
        have hd_c : d < plCopyWL cW isRB L :=
          lt_of_lt_of_le (by dsimp only [binomSqrtWidth_eq]; omega) hsq_le
        have hmul := LayeredBlock.mul_add_lt_mul (K := Pmax + 1) (W := plCopyWL cW isRB L)
          (Nat.lt_succ_of_le hp_le) hd_c
        unfold w4; dsimp only [plPSWL_eq, parSqrtWidth_eq] at hPS; dsimp only [plCopyWL_eq,
          Pmax] at hmul ⊢; omega
      have hww : ∀ src : Fin Wtot, plS8WW cW isRB L (p * MB + d) src.val =
          if src.val = B + mult ∨ src.val = d / mult ∨ src.val = B + d % mult ∨ src.val = w4
          then 1 else 0 := fun src => by
        dsimp only [plS8WW_eq]
        change (if p * MB + d < plS8End cW isRB L then
          if ((p * MB + d) / MB).Prime ∧ 2 * Ddeg < (p * MB + d) / MB then
            if src.val = B + mult ∨ src.val = ((p * MB + d) % MB) / mult ∨
                src.val = B + ((p * MB + d) % MB) % mult ∨
                src.val = plCarry6L cW isRB L + ((p * MB + d) / MB) * plCopyWL cW isRB L +
                  (p * MB + d) % MB
            then 1 else 0 else 0 else 0) = _
        simp [hs8, hdiv, hmod, hp, hpD, w4]
      rw [Bool.false_xor, hth]; simp_rw [hww]
      have hq_lt : d / mult < B := Nat.div_lt_of_lt_mul hd_lt
      have hr_lt : d % mult < mult := Nat.mod_lt _ hMpos
      have hw4_ge : B + mult + 1 ≤ w4 := by unfold w4; dsimp only [plCarry6L_eq]; omega
      rw [pl_sum_four (s1 := ⟨B + mult, hCarry_W⟩) (s2 := ⟨d / mult, by omega⟩)
        (s3 := ⟨B + d % mult, by omega⟩) (s4 := ⟨w4, hw4_W⟩)
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega) x7,
        hx7_carry ⟨B + mult, by dsimp only [plCarry6L_eq]; omega⟩ hCarry_W, hx6_even' hCarry_W,
        hx7_carry ⟨d / mult, by dsimp only [plCarry6L_eq]; omega⟩ (by omega),
        hx6_thr' ⟨d / mult, hq_lt⟩ (by omega),
        hx7_carry ⟨B + d % mult, by dsimp only [plCarry6L_eq]; omega⟩ (by omega),
        hx6_kred' ⟨d % mult, hr_lt⟩ (by omega),
        hx7_pf p hp_le hp hpD ⟨d, hD1.symm ▸ hd_lt⟩ hw4_W]
      simp [heven, hd_div, hd_mod, hnz]
  rw [hx8_iff]
  -- Apply `planarWeightedDecision_iff_exists_prime`!
  have hmult_cases : (mult = 1 ∧ kRed.val = 0) ∨ (mult = m + 1 ∧ kRed.val ≤ m) := by
    cases isRB with
    | false => exact Or.inl ⟨by simp [hMult_eq], (hw.hred0 rfl).2⟩
    | true => exact Or.inr ⟨by simp [hMult_eq], by have := kRed.isLt; omega⟩
  have hred_zero : mult = 1 → ∀ e, isRed e = false := by
    intro hm1
    cases isRB with
    | false => exact (hw.hred0 rfl).1
    | true => have := hw.hm; simp [hMult_eq] at hm1; omega
  have hiff_pf := planarWeightedDecision_iff_exists_prime (m := m) (B := B) (mult := mult)
    (kRed := kRed.val) (thr := thr) hw.hm hBpos
    (by change thr < 2 ^ plBWL cW isRB L; rw [hBWL]; exact hw.hthr_lt) hmult_cases P W isRed
    hred_zero
  have hDdeg_eq : Ddeg = mult * B - 1 := by unfold Ddeg; dsimp only [plDdegL_eq, plMBL_eq]
  have hPmax_eq : Pmax = planarPrimeBound m (mult * B - 1) := by
    unfold Pmax; dsimp only [plPmaxL_eq]; rw [hmL]; exact congrArg (planarPrimeBound m) hDdeg_eq
  constructor
  · rintro ⟨heven_all, p, hp_le, hp, hpD, d, hd_le, hd_div, hd_mod, hnz⟩
    have heven_dart : ∀ dt : Dart P.graph, Even (P.graph.componentVertexSet dt.vertex).card :=
      fun dt => heven_all ⟨dt.vertex, P.dart_vertex_lt dt⟩
    obtain ⟨M, hM, hkR, hwM⟩ := hiff_pf.mpr ⟨heven_dart, p, hPmax_eq ▸ hp_le, hp,
      hDdeg_eq ▸ hpD, d, hDdeg_eq ▸ hd_le, hd_div, hd_mod, hnz⟩
    exact ⟨M, hM, fun hrb => hkR (by simp [hMult_eq, hrb]), hwM⟩
  · rintro ⟨M, hM, hkR, hwM⟩
    have heven_all : ∀ u : Fin (2 * m), Even (P.graph.componentVertexSet u.val).card := fun u => by
      obtain ⟨dt, hu, _⟩ := hM u
      rw [← hu]; exact even_componentVertexSet_of_isGraphMatching P hM dt
    have hkR' : mult = m + 1 →
      (matchingEdgeSet P M |>.filter fun e => isRed e = true).card = kRed.val := by
      intro hm1
      cases isRB with
      | false => have := hw.hm; simp [hMult_eq] at hm1; omega
      | true => exact hkR rfl
    obtain ⟨_, p, hp_le, hp, hpD, d, hd_le, hd_div, hd_mod, hnz⟩ :=
      hiff_pf.mp ⟨M, hM, hkR', hwM⟩
    exact ⟨heven_all, p, hPmax_eq.symm ▸ hp_le, hp, hDdeg_eq.symm ▸ hpD, d, hDdeg_eq.symm ▸ hd_le,
      hd_div, hd_mod, hnz⟩

end PlanarCircuitEval

/-! ### 3. Corollary `cor:srchalgos` (Parts 1 & 2): Planar Matching & Red-Blue Exact Matching -/

section PlanarHeadlines

/-- `UniformTC1Family` built from `planarCircuitUniform cW isRB`. -/
private noncomputable def planarTC1Family (cW : ℕ) (isRB : Bool) : UniformTC1Family :=
  (planarCircuitUniform cW isRB).toUniformTC1Family
    (fun L => ⟨0, plWtot_pos cW isRB L⟩) (budget_const (encB := encNat) 0)
    (planarCircuitUniform_depth_le cW isRB).choose
    (plWtot_poly_bound cW isRB).choose
    (plFanIn_poly_bound cW isRB).choose
    (planarCircuitUniform_depth_le cW isRB).choose_spec
    (plWtot_poly_bound cW isRB).choose_spec
    (fun L => (planarCircuitUniform_fanIn_le cW isRB L).trans
      ((plFanIn_poly_bound cW isRB).choose_spec L))

private theorem planarTC1Family_circ (cW : ℕ) (isRB : Bool) (n : ℕ) :
    (planarTC1Family cW isRB).circ n =
      ((planarCircuitUniform cW isRB).block n).toCircuit n ⟨0, plWtot_pos cW isRB n⟩ := rfl

/-- Language decided by `planarTC1Family cW isRB` (`∈ UniformTC1 encBits ⊆ CLP encBits`). -/
private def planarCircuitLang (cW : ℕ) (isRB : Bool) : Set (List Bool) :=
  {w | ((planarTC1Family cW isRB).circ w.length).eval (fun i => w[i.val]'i.isLt) = true}

private theorem planarCircuitLang_mem_CLP (cW : ℕ) (isRB : Bool) :
    planarCircuitLang cW isRB ∈ CLP encBits :=
  UniformTC1_subset_CLP ⟨planarTC1Family cW isRB, fun _ => Iff.rfl⟩

private theorem nil_not_mem_planarCircuitLang (cW : ℕ) (isRB : Bool) :
    [] ∉ planarCircuitLang cW isRB := by
  intro h
  change ((planarTC1Family cW isRB).circ 0).eval (fun i : Fin 0 => [][i.val]'i.isLt) = true at h
  rw [planarTC1Family_circ, LayeredBlock.eval_toCircuit] at h
  have hchain : ∀ (x0 : Fin (plWtot cW isRB 0) → Bool),
      ((planarCircuitUniform cW isRB).block 0).eval x0 ⟨0, plWtot_pos cW isRB 0⟩ =
      ((plS9Uniform cW isRB).block 0).eval
        (((plS8Uniform cW isRB).block 0).eval
          (((plS7Uniform cW isRB).block 0).eval
            (((plS6Uniform cW isRB).block 0).eval
              (((plS5cUniform cW isRB).block 0).eval
                (((plS5bUniform cW isRB).block 0).eval
                  (((plS5aUniform cW isRB).block 0).eval
                    (((plS4Uniform cW isRB).block 0).eval
                      (((plS3bUniform cW isRB).block 0).eval
                        (((plS3aUniform cW isRB).block 0).eval
                          (((plS2Uniform cW isRB).block 0).eval
                            (((plS1Uniform cW isRB).block 0).eval x0)))))))))))
        ⟨0, plWtot_pos cW isRB 0⟩ := fun x0 => by
    rw [planarCircuitUniform_block]
    simp only [LayeredBlock.eval_seq]
  rw [hchain, plS9_eval_apply] at h
  have hm0 : plML cW isRB 0 = 0 := by
    have := plML_le cW isRB 0; omega
  have hww0 : ∀ src : Fin (plWtot cW isRB 0), plS9WW cW isRB 0 0 src.val = 0 := fun src => by
    dsimp only [plS9WW_eq]; simp [hm0]
  simp_rw [hww0] at h; simp at h

private theorem planar_param_bounds (cW : ℕ) (isRB : Bool) :
    (∃ pM : Polynomial ℕ, ∀ n, planarMFn cW isRB n ≤ pM.eval n) ∧
    (∃ cB : ℕ, ∀ n, planarBInFn cW isRB n ≤ cB * (Nat.log2 n + 1)) ∧
    (∃ pK : Polynomial ℕ, ∀ n, planarKFn cW isRB n ≤ pK.eval n) := by
  refine ⟨⟨Polynomial.C 4 * Polynomial.X ^ 2, fun n => ?_⟩, ⟨2 * cW, fun n => ?_⟩,
    ⟨Polynomial.X, fun n => ?_⟩⟩
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sq]
    dsimp only [planarMFn_eq, planarEcap_eq]
    have := planarHalfVFn_le cW isRB n; nlinarith
  · have hm := planarHalfVFn_le cW isRB n
    have hlog : Nat.log2 (planarHalfVFn cW isRB n + 1) ≤ Nat.log2 n + 1 := by
      have h1 : planarHalfVFn cW isRB n + 1 < 2 ^ (Nat.log2 n + 2) := by
        have hL1 : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := Nat.succ_le_of_lt Nat.lt_log2_self
        have h2 : 2 ^ (Nat.log2 n + 1) < 2 ^ (Nat.log2 n + 2) :=
          Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
        omega
      exact Nat.lt_succ_iff.mp ((Nat.log2_lt (by omega)).mpr h1)
    dsimp only [planarBInFn_eq, planarInBits_eq]
    have := Nat.mul_le_mul_left cW (show Nat.log2 (planarHalfVFn cW isRB n + 1) + 1 ≤
      2 * (Nat.log2 n + 1) by omega)
    nlinarith
  · simp only [Polynomial.eval_X]; exact planarHalfVFn_le cW isRB n

private theorem validQueryWord_of_planar (cW : ℕ)
    (q : WeightedQuery (WeightedPlanarInst cW) (encWeightedPlanar cW)
      (planarMFn cW false) (planarBFn cW false) (planarBFn cW false)) :
    let m := q.inst.m
    let hM : planarMFn cW false (encWeightedPlanar cW q.inst).length = planarEcap m := by
      dsimp only [planarMFn_eq]; rw [planarHalfVFn_enc_eq]
    ValidPlanarQueryWord cW false m q.inst.P (fun _ => false) ⟨0, Nat.succ_pos m⟩
      (fun e => q.weights ⟨e.val, hM.symm ▸ e.isLt⟩) q.threshold
      (encWeightedQuery (encWeightedPlanar cW) (planarMFn cW false) (planarBFn cW false)
        (planarBFn cW false) (planarMFn_mono cW false) (planarBFn_mono cW false)
        (planarBFn_mono cW false) q) := by
  intro m hM
  have hB : planarBFn cW false (encWeightedPlanar cW q.inst).length =
      srchBFn (planarEcap m) (planarInBits cW m) := by
    dsimp only [planarBFn_eq, planarMFn_eq, planarBInFn_eq]; rw [planarHalfVFn_enc_eq]
  have hinstL : (encWeightedPlanar cW q.inst).length = planarInstLen cW m :=
    length_encWeightedPlanarFun cW q.inst
  set w := encWeightedQuery (encWeightedPlanar cW) (planarMFn cW false) (planarBFn cW false)
    (planarBFn cW false) (planarMFn_mono cW false) (planarBFn_mono cW false)
    (planarBFn_mono cW false) q
  have hlen : w.length = planarQueryLen cW false m := by
    change (encWeightedQueryFun _ _ _ _ q).length = _
    rw [length_encWeightedQueryFun, hM, hB, hinstL]; rfl
  have hget_inst : ∀ (pos : ℕ) (hp : pos < planarInstLen cW m) (hw : pos < w.length),
      some (w[pos]'hw) = (encWeightedPlanarFun cW q.inst)[pos]? := fun pos hp hw => by
    have hg := List.getElem?_eq_getElem hw
    change (encWeightedQueryFun _ _ _ _ q)[pos]? = _ at hg
    rw [getElem?_encWeightedQueryFun] at hg
    have hp' : pos < (encWeightedPlanar cW q.inst).length := by omega
    rw [dite_eq_left hp'] at hg
    exact hg.symm.trans (List.getElem?_eq_getElem hp').symm
  refine ⟨q.inst.hm, fun e => hB ▸ q.weights_lt _, hB ▸ q.threshold_lt, hlen, ?_, ?_, ?_, ?_,
    (fun h => by cases h), (fun h => by cases h), fun _ => ⟨fun _ => rfl, rfl⟩, ?_, ?_⟩
  · intro e h
    have hp : e.val < planarInstLen cW m := by dsimp only [planarInstLen_eq]; omega
    have hg := (hget_inst e.val hp h).trans (getElem?_encWeightedPlanarFun cW q.inst e.val)
    have he' : e.val < planarEcap q.inst.m := e.isLt
    simp only [he', ↓reduceIte, Option.some.injEq] at hg; exact hg
  · intro e u h
    set pos := planarEcap m + (e.val * planarV m + u.val)
    have h1 := Nat.mul_le_mul_right (planarV m) (Nat.succ_le_of_lt e.isLt)
    rw [Nat.succ_mul] at h1
    have hp : pos < planarInstLen cW m := by unfold pos; dsimp only [planarInstLen_eq]; omega
    have hg := (hget_inst pos hp h).trans (getElem?_encWeightedPlanarFun cW q.inst pos)
    dsimp only at hg
    have hVpos : 0 < planarV m := by dsimp only [planarV_eq]; have := q.inst.hm; omega
    have hsub : pos - planarEcap m = e.val * planarV m + u.val := by omega
    have hd : (pos - planarEcap q.inst.m) / planarV q.inst.m = e.val := by
      change (pos - planarEcap m) / planarV m = e.val
      rw [hsub, mul_comm e.val, Nat.mul_add_div hVpos, Nat.div_eq_of_lt u.isLt, add_zero]
    have hm' : (pos - planarEcap q.inst.m) % planarV q.inst.m = u.val := by
      change (pos - planarEcap m) % planarV m = u.val
      rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
    rw [ite_eq_right (show ¬ pos < planarEcap q.inst.m by change ¬ pos < planarEcap m; omega),
      ite_eq_left (show pos < planarEcap q.inst.m + planarEcap q.inst.m * planarV q.inst.m by
        change pos < planarEcap m + planarEcap m * planarV m; omega)] at hg
    rw [hd, hm'] at hg
    exact Option.some.inj hg
  · intro e v h
    set pos := planarEcap m + planarEcap m * planarV m + (e.val * planarV m + v.val)
    have h1 := Nat.mul_le_mul_right (planarV m) (Nat.succ_le_of_lt e.isLt)
    rw [Nat.succ_mul] at h1
    have hp : pos < planarInstLen cW m := by unfold pos; dsimp only [planarInstLen_eq]; omega
    have hg := (hget_inst pos hp h).trans (getElem?_encWeightedPlanarFun cW q.inst pos)
    dsimp only at hg
    have hVpos : 0 < planarV m := by dsimp only [planarV_eq]; have := q.inst.hm; omega
    have hsub : pos - (planarEcap m + planarEcap m * planarV m) = e.val * planarV m + v.val := by
      omega
    have hd : (pos - (planarEcap q.inst.m + planarEcap q.inst.m * planarV q.inst.m)) /
        planarV q.inst.m = e.val := by
      change (pos - (planarEcap m + planarEcap m * planarV m)) / planarV m = e.val
      rw [hsub, mul_comm e.val, Nat.mul_add_div hVpos, Nat.div_eq_of_lt v.isLt, add_zero]
    have hm' : (pos - (planarEcap q.inst.m + planarEcap q.inst.m * planarV q.inst.m)) %
        planarV q.inst.m = v.val := by
      change (pos - (planarEcap m + planarEcap m * planarV m)) % planarV m = v.val
      rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]
    rw [ite_eq_right (show ¬ pos < planarEcap q.inst.m by change ¬ pos < planarEcap m; omega),
      ite_eq_right (show ¬ pos < planarEcap q.inst.m + planarEcap q.inst.m * planarV q.inst.m by
        change ¬ pos < planarEcap m + planarEcap m * planarV m; omega),
      ite_eq_left (show pos < planarEcap q.inst.m + planarEcap q.inst.m * planarV q.inst.m +
        planarEcap q.inst.m * planarV q.inst.m by
        change pos < planarEcap m + planarEcap m * planarV m + planarEcap m * planarV m
        omega)] at hg
    rw [hd, hm'] at hg
    exact Option.some.inj hg
  · intro d d' h
    let D := kasD (planarEcap m)
    set pos := planarEcap m + planarEcap m * planarV m + planarEcap m * planarV m + (d.val * D +
      d'.val)
    have h1 := Nat.mul_le_mul_right D (Nat.succ_le_of_lt d.isLt)
    rw [Nat.succ_mul] at h1
    have hp : pos < planarInstLen cW m := by
      unfold pos; dsimp only [planarInstLen_eq]; dsimp only [D] at h1 ⊢; omega
    have hg := (hget_inst pos hp h).trans (getElem?_encWeightedPlanarFun cW q.inst pos)
    dsimp only at hg
    have hDpos : 0 < D := by
      unfold D; dsimp only [kasD_eq]; dsimp only [planarEcap_eq]; have := q.inst.hm; nlinarith
    have hsub : pos - (planarEcap m + planarEcap m * planarV m + planarEcap m * planarV m) =
        d.val * D + d'.val := by omega
    have hd : (pos - (planarEcap q.inst.m + planarEcap q.inst.m * planarV q.inst.m +
        planarEcap q.inst.m * planarV q.inst.m)) / kasD (planarEcap q.inst.m) = d.val := by
      change (pos - (planarEcap m + planarEcap m * planarV m + planarEcap m * planarV m)) / D =
        d.val
      rw [hsub, mul_comm d.val, Nat.mul_add_div hDpos, Nat.div_eq_of_lt d'.isLt, add_zero]
    have hm' : (pos - (planarEcap q.inst.m + planarEcap q.inst.m * planarV q.inst.m +
        planarEcap q.inst.m * planarV q.inst.m)) % kasD (planarEcap q.inst.m) = d'.val := by
      change (pos - (planarEcap m + planarEcap m * planarV m + planarEcap m * planarV m)) % D =
        d'.val
      rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d'.isLt]
    rw [ite_eq_right (show ¬ pos < planarEcap q.inst.m by change ¬ pos < planarEcap m; omega),
      ite_eq_right (show ¬ pos < planarEcap q.inst.m + planarEcap q.inst.m * planarV q.inst.m by
        change ¬ pos < planarEcap m + planarEcap m * planarV m; omega),
      ite_eq_right (show ¬ pos < planarEcap q.inst.m + planarEcap q.inst.m * planarV q.inst.m +
        planarEcap q.inst.m * planarV q.inst.m by
        change ¬ pos < planarEcap m + planarEcap m * planarV m + planarEcap m * planarV m; omega),
      dite_eq_left (show pos < planarEcap q.inst.m + planarEcap q.inst.m * planarV q.inst.m +
        planarEcap q.inst.m * planarV q.inst.m +
        kasD (planarEcap q.inst.m) * kasD (planarEcap q.inst.m) by
        change pos < planarEcap m + planarEcap m * planarV m + planarEcap m * planarV m + D * D
        dsimp only [pos, D] at h1 ⊢; omega)] at hg
    rw [hd, hm'] at hg
    exact Option.some.inj hg
  · intro e bit hb h
    set bW := srchBFn (planarEcap m) (planarInBits cW m)
    set pos := planarGenInstLen cW false m + e.val * bW + bit
    have hg := List.getElem?_eq_getElem h
    change (encWeightedQueryFun _ _ _ _ q)[pos]? = _ at hg
    rw [getElem?_encWeightedQueryFun] at hg
    have hge1 : ¬ pos < (encWeightedPlanar cW q.inst).length := by
      rw [hinstL]; unfold pos; dsimp only [planarGenInstLen_eq]; simp; omega
    have hlt2 : pos < (encWeightedPlanar cW q.inst).length +
        planarMFn cW false (encWeightedPlanar cW q.inst).length *
          planarBFn cW false (encWeightedPlanar cW q.inst).length := by
      have h1 := Nat.mul_le_mul_right bW (Nat.succ_le_of_lt e.isLt)
      rw [Nat.succ_mul] at h1
      rw [hM, hB, hinstL]; unfold pos; dsimp only [planarGenInstLen_eq]; simp; omega
    have hb0 : 0 < planarBFn cW false (encWeightedPlanar cW q.inst).length := by
      rw [hB]; unfold bW; dsimp only [srchBFn_eq]; omega
    rw [dite_eq_right hge1, dite_eq_left hlt2, ite_eq_left hb0] at hg
    simp only [Option.some.injEq] at hg
    have hsub : pos - (encWeightedPlanar cW q.inst).length = e.val * bW + bit := by
      rw [hinstL]; unfold pos; dsimp only [planarGenInstLen_eq]; simp; omega
    have hd : (e.val * bW + bit) / bW = e.val := by
      rw [mul_comm e.val bW, Nat.mul_add_div (hB ▸ hb0), Nat.div_eq_of_lt hb, add_zero]
    have hm' : (e.val * bW + bit) % bW = bit := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
    rw [← hg]
    have hdiv_eq : (pos - (encWeightedPlanar cW q.inst).length) /
        planarBFn cW false (encWeightedPlanar cW q.inst).length = e.val := by rw [hsub, hB, hd]
    have hmod_eq : (pos - (encWeightedPlanar cW q.inst).length) %
        planarBFn cW false (encWeightedPlanar cW q.inst).length = bit := by rw [hsub, hB, hm']
    simp only [hmod_eq]
    congr 2; exact Fin.ext hdiv_eq
  · intro bit hb h
    set bW := srchBFn (planarEcap m) (planarInBits cW m)
    set pos := planarGenInstLen cW false m + planarEcap m * bW + bit
    have hg := List.getElem?_eq_getElem h
    change (encWeightedQueryFun _ _ _ _ q)[pos]? = _ at hg
    rw [getElem?_encWeightedQueryFun] at hg
    have hge1 : ¬ pos < (encWeightedPlanar cW q.inst).length := by
      rw [hinstL]; unfold pos; dsimp only [planarGenInstLen_eq]; simp; omega
    have hge2 : ¬ pos < (encWeightedPlanar cW q.inst).length +
        planarMFn cW false (encWeightedPlanar cW q.inst).length *
          planarBFn cW false (encWeightedPlanar cW q.inst).length := by
      rw [hM, hB, hinstL]; unfold pos; dsimp only [planarGenInstLen_eq]; simp
    have hlt3 : pos < (encWeightedPlanar cW q.inst).length +
        planarMFn cW false (encWeightedPlanar cW q.inst).length *
          planarBFn cW false (encWeightedPlanar cW q.inst).length +
        planarBFn cW false (encWeightedPlanar cW q.inst).length := by
      rw [hM, hB, hinstL]; unfold pos; dsimp only [planarGenInstLen_eq]; simp; omega
    rw [dite_eq_right hge1, dite_eq_right hge2, ite_eq_left hlt3] at hg
    simp only [Option.some.injEq] at hg
    have hsub : pos - (encWeightedPlanar cW q.inst).length -
        planarMFn cW false (encWeightedPlanar cW q.inst).length *
          planarBFn cW false (encWeightedPlanar cW q.inst).length = bit := by
      rw [hM, hB, hinstL]; unfold pos; dsimp only [planarGenInstLen_eq]; simp; omega
    rw [← hg, hsub]

private theorem validQueryWord_of_planarRB (cW : ℕ)
    (q : WeightedQuery (WeightedPlanarRedBlueInst cW) (encWeightedPlanarRB cW)
      (planarMFn cW true) (planarBFn cW true) (planarBFn cW true)) :
    let m := q.inst.base.m
    let hM : planarMFn cW true (encWeightedPlanarRB cW q.inst).length = planarEcap m := by
      dsimp only [planarMFn_eq]; rw [planarHalfVFn_encRB_eq]
    ValidPlanarQueryWord cW true m q.inst.base.P q.inst.isRed q.inst.kRed
      (fun e => q.weights ⟨e.val, hM.symm ▸ e.isLt⟩) q.threshold
      (encWeightedQuery (encWeightedPlanarRB cW) (planarMFn cW true) (planarBFn cW true)
        (planarBFn cW true) (planarMFn_mono cW true) (planarBFn_mono cW true)
        (planarBFn_mono cW true) q) := by
  intro m hM
  have hB : planarBFn cW true (encWeightedPlanarRB cW q.inst).length =
      srchBFn (planarEcap m) (planarInBits cW m) := by
    dsimp only [planarBFn_eq, planarMFn_eq, planarBInFn_eq]; rw [planarHalfVFn_encRB_eq]
  have hinstL : (encWeightedPlanarRB cW q.inst).length = planarRBInstLen cW m :=
    length_encWeightedPlanarRBFun cW q.inst
  set w := encWeightedQuery (encWeightedPlanarRB cW) (planarMFn cW true) (planarBFn cW true)
    (planarBFn cW true) (planarMFn_mono cW true) (planarBFn_mono cW true)
    (planarBFn_mono cW true) q
  have hlen : w.length = planarQueryLen cW true m := by
    change (encWeightedQueryFun _ _ _ _ q).length = _
    rw [length_encWeightedQueryFun, hM, hB, hinstL]; rfl
  have hget_base : ∀ (pos : ℕ) (hp : pos < planarInstLen cW m) (hw : pos < w.length),
      some (w[pos]'hw) = (encWeightedPlanarFun cW q.inst.base)[pos]? := fun pos hp hw => by
    have hg := List.getElem?_eq_getElem hw
    change (encWeightedQueryFun _ _ _ _ q)[pos]? = _ at hg
    rw [getElem?_encWeightedQueryFun] at hg
    have hp' : pos < (encWeightedPlanarRB cW q.inst).length := by
      rw [hinstL]; dsimp only [planarRBInstLen_eq]; omega
    rw [dite_eq_left hp'] at hg
    have hrb := hg.symm.trans (List.getElem?_eq_getElem hp').symm
    change some (w[pos]'hw) = (encWeightedPlanarRBFun cW q.inst)[pos]? at hrb
    dsimp only [encWeightedPlanarRBFun_eq] at hrb
    rw [List.append_assoc,
      List.getElem?_append_left (by rw [length_encWeightedPlanarFun]; exact hp)] at hrb
    exact hrb
  refine ⟨q.inst.base.hm, fun e => hB ▸ q.weights_lt _, hB ▸ q.threshold_lt, hlen, ?_, ?_, ?_, ?_,
    ?_, ?_, (fun h => by cases h), ?_, ?_⟩
  · intro e h
    have hp : e.val < planarInstLen cW m := by dsimp only [planarInstLen_eq]; omega
    have hg := (hget_base e.val hp h).trans (getElem?_encWeightedPlanarFun cW q.inst.base e.val)
    have he' : e.val < planarEcap q.inst.base.m := e.isLt
    simp only [he', ↓reduceIte, Option.some.injEq] at hg; exact hg
  · intro e u h
    set pos := planarEcap m + (e.val * planarV m + u.val)
    have h1 := Nat.mul_le_mul_right (planarV m) (Nat.succ_le_of_lt e.isLt)
    rw [Nat.succ_mul] at h1
    have hp : pos < planarInstLen cW m := by unfold pos; dsimp only [planarInstLen_eq]; omega
    have hg := (hget_base pos hp h).trans (getElem?_encWeightedPlanarFun cW q.inst.base pos)
    dsimp only at hg
    have hVpos : 0 < planarV m := by dsimp only [planarV_eq]; have := q.inst.base.hm; omega
    have hsub : pos - planarEcap m = e.val * planarV m + u.val := by omega
    have hd : (pos - planarEcap q.inst.base.m) / planarV q.inst.base.m = e.val := by
      change (pos - planarEcap m) / planarV m = e.val
      rw [hsub, mul_comm e.val, Nat.mul_add_div hVpos, Nat.div_eq_of_lt u.isLt, add_zero]
    have hm' : (pos - planarEcap q.inst.base.m) % planarV q.inst.base.m = u.val := by
      change (pos - planarEcap m) % planarV m = u.val
      rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
    rw [ite_eq_right (show ¬ pos < planarEcap q.inst.base.m by change ¬ pos < planarEcap m; omega),
      ite_eq_left (show pos < planarEcap q.inst.base.m +
        planarEcap q.inst.base.m * planarV q.inst.base.m by
        change pos < planarEcap m + planarEcap m * planarV m; omega)] at hg
    rw [hd, hm'] at hg
    exact Option.some.inj hg
  · intro e v h
    set pos := planarEcap m + planarEcap m * planarV m + (e.val * planarV m + v.val)
    have h1 := Nat.mul_le_mul_right (planarV m) (Nat.succ_le_of_lt e.isLt)
    rw [Nat.succ_mul] at h1
    have hp : pos < planarInstLen cW m := by unfold pos; dsimp only [planarInstLen_eq]; omega
    have hg := (hget_base pos hp h).trans (getElem?_encWeightedPlanarFun cW q.inst.base pos)
    dsimp only at hg
    have hVpos : 0 < planarV m := by dsimp only [planarV_eq]; have := q.inst.base.hm; omega
    have hsub : pos - (planarEcap m + planarEcap m * planarV m) = e.val * planarV m + v.val := by
      omega
    have hd : (pos - (planarEcap q.inst.base.m +
        planarEcap q.inst.base.m * planarV q.inst.base.m)) / planarV q.inst.base.m = e.val := by
      change (pos - (planarEcap m + planarEcap m * planarV m)) / planarV m = e.val
      rw [hsub, mul_comm e.val, Nat.mul_add_div hVpos, Nat.div_eq_of_lt v.isLt, add_zero]
    have hm' : (pos - (planarEcap q.inst.base.m +
        planarEcap q.inst.base.m * planarV q.inst.base.m)) % planarV q.inst.base.m = v.val := by
      change (pos - (planarEcap m + planarEcap m * planarV m)) % planarV m = v.val
      rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]
    rw [ite_eq_right (show ¬ pos < planarEcap q.inst.base.m by change ¬ pos < planarEcap m; omega),
      ite_eq_right (show ¬ pos < planarEcap q.inst.base.m +
        planarEcap q.inst.base.m * planarV q.inst.base.m by
        change ¬ pos < planarEcap m + planarEcap m * planarV m; omega),
      ite_eq_left (show pos < planarEcap q.inst.base.m +
        planarEcap q.inst.base.m * planarV q.inst.base.m +
        planarEcap q.inst.base.m * planarV q.inst.base.m by
        change pos < planarEcap m + planarEcap m * planarV m + planarEcap m * planarV m
        omega)] at hg
    rw [hd, hm'] at hg
    exact Option.some.inj hg
  · intro d d' h
    let D := kasD (planarEcap m)
    set pos := planarEcap m + planarEcap m * planarV m + planarEcap m * planarV m + (d.val * D +
      d'.val)
    have h1 := Nat.mul_le_mul_right D (Nat.succ_le_of_lt d.isLt)
    rw [Nat.succ_mul] at h1
    have hp : pos < planarInstLen cW m := by
      unfold pos; dsimp only [planarInstLen_eq]; dsimp only [D] at h1 ⊢; omega
    have hg := (hget_base pos hp h).trans (getElem?_encWeightedPlanarFun cW q.inst.base pos)
    dsimp only at hg
    have hDpos : 0 < D := by
      unfold D; dsimp only [kasD_eq]; dsimp only [planarEcap_eq]; have := q.inst.base.hm; nlinarith
    have hsub : pos - (planarEcap m + planarEcap m * planarV m + planarEcap m * planarV m) =
        d.val * D + d'.val := by omega
    have hd : (pos - (planarEcap q.inst.base.m +
        planarEcap q.inst.base.m * planarV q.inst.base.m +
        planarEcap q.inst.base.m * planarV q.inst.base.m)) / kasD (planarEcap q.inst.base.m) =
        d.val := by
      change (pos - (planarEcap m + planarEcap m * planarV m + planarEcap m * planarV m)) / D =
        d.val
      rw [hsub, mul_comm d.val, Nat.mul_add_div hDpos, Nat.div_eq_of_lt d'.isLt, add_zero]
    have hm' : (pos - (planarEcap q.inst.base.m +
        planarEcap q.inst.base.m * planarV q.inst.base.m +
        planarEcap q.inst.base.m * planarV q.inst.base.m)) % kasD (planarEcap q.inst.base.m) =
        d'.val := by
      change (pos - (planarEcap m + planarEcap m * planarV m + planarEcap m * planarV m)) % D =
        d'.val
      rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d'.isLt]
    rw [ite_eq_right (show ¬ pos < planarEcap q.inst.base.m by change ¬ pos < planarEcap m; omega),
      ite_eq_right (show ¬ pos < planarEcap q.inst.base.m +
        planarEcap q.inst.base.m * planarV q.inst.base.m by
        change ¬ pos < planarEcap m + planarEcap m * planarV m; omega),
      ite_eq_right (show ¬ pos < planarEcap q.inst.base.m +
        planarEcap q.inst.base.m * planarV q.inst.base.m +
        planarEcap q.inst.base.m * planarV q.inst.base.m by
        change ¬ pos < planarEcap m + planarEcap m * planarV m + planarEcap m * planarV m; omega),
      dite_eq_left (show pos < planarEcap q.inst.base.m +
        planarEcap q.inst.base.m * planarV q.inst.base.m +
        planarEcap q.inst.base.m * planarV q.inst.base.m +
        kasD (planarEcap q.inst.base.m) * kasD (planarEcap q.inst.base.m) by
        change pos < planarEcap m + planarEcap m * planarV m + planarEcap m * planarV m + D * D
        dsimp only [pos, D] at h1 ⊢; omega)] at hg
    rw [hd, hm'] at hg
    exact Option.some.inj hg
  · intro _ e h
    set pos := planarInstLen cW m + e.val
    have hg := List.getElem?_eq_getElem h
    change (encWeightedQueryFun _ _ _ _ q)[pos]? = _ at hg
    rw [getElem?_encWeightedQueryFun] at hg
    have hp' : pos < (encWeightedPlanarRB cW q.inst).length := by
      rw [hinstL]; unfold pos; dsimp only [planarRBInstLen_eq]; omega
    rw [dite_eq_left hp'] at hg
    have hrb := hg.symm.trans (List.getElem?_eq_getElem hp').symm
    change some (w[pos]'h) = (encWeightedPlanarRBFun cW q.inst)[pos]? at hrb
    dsimp only [encWeightedPlanarRBFun_eq] at hrb
    have hlt1 : pos < (encWeightedPlanarFun cW q.inst.base ++
        List.ofFn fun e : Fin (planarEcap m) =>
        if he : e.val < q.inst.base.P.graph.edges.length then q.inst.isRed ⟨e.val, he⟩
        else false).length := by
      rw [List.length_append, length_encWeightedPlanarFun, List.length_ofFn]
      have heLt := e.isLt; dsimp only [pos, m] at heLt ⊢; omega
    have hge1 : (encWeightedPlanarFun cW q.inst.base).length ≤ pos := by
      rw [length_encWeightedPlanarFun]; dsimp only [pos, m]; omega
    rw [List.getElem?_append_left hlt1, List.getElem?_append_right hge1,
      length_encWeightedPlanarFun] at hrb
    have hsub : pos - planarInstLen cW q.inst.base.m = e.val := by dsimp only [pos, m]; omega
    have he' : e.val < planarEcap q.inst.base.m := e.isLt
    rw [hsub, List.getElem?_ofFn, dite_eq_left he'] at hrb
    exact Option.some.inj hrb
  · intro _ r h
    set pos := planarInstLen cW m + planarEcap m + r.val
    have hg := List.getElem?_eq_getElem h
    change (encWeightedQueryFun _ _ _ _ q)[pos]? = _ at hg
    rw [getElem?_encWeightedQueryFun] at hg
    have hp' : pos < (encWeightedPlanarRB cW q.inst).length := by
      rw [hinstL]; unfold pos; dsimp only [planarRBInstLen_eq]; omega
    rw [dite_eq_left hp'] at hg
    have hrb := hg.symm.trans (List.getElem?_eq_getElem hp').symm
    change some (w[pos]'h) = (encWeightedPlanarRBFun cW q.inst)[pos]? at hrb
    dsimp only [encWeightedPlanarRBFun_eq] at hrb
    have hge1 : (encWeightedPlanarFun cW q.inst.base ++ List.ofFn fun e : Fin (planarEcap m) =>
        if he : e.val < q.inst.base.P.graph.edges.length then q.inst.isRed ⟨e.val, he⟩
        else false).length ≤ pos := by
      rw [List.length_append, length_encWeightedPlanarFun, List.length_ofFn]
      dsimp only [pos, m]; omega
    rw [List.getElem?_append_right hge1, List.length_append, length_encWeightedPlanarFun,
      List.length_ofFn] at hrb
    have hsub : pos - (planarInstLen cW q.inst.base.m + planarEcap q.inst.base.m) = r.val := by
      dsimp only [pos, m]; omega
    have hr' : r.val < q.inst.base.m + 1 := r.isLt
    rw [hsub, List.getElem?_ofFn, dite_eq_left hr'] at hrb
    exact Option.some.inj hrb
  · intro e bit hb h
    set bW := srchBFn (planarEcap m) (planarInBits cW m)
    set pos := planarGenInstLen cW true m + e.val * bW + bit
    have hg := List.getElem?_eq_getElem h
    change (encWeightedQueryFun _ _ _ _ q)[pos]? = _ at hg
    rw [getElem?_encWeightedQueryFun] at hg
    have hge1 : ¬ pos < (encWeightedPlanarRB cW q.inst).length := by
      rw [hinstL]; unfold pos; dsimp only [planarGenInstLen_eq]; simp; omega
    have hlt2 : pos < (encWeightedPlanarRB cW q.inst).length +
        planarMFn cW true (encWeightedPlanarRB cW q.inst).length *
          planarBFn cW true (encWeightedPlanarRB cW q.inst).length := by
      have h1 := Nat.mul_le_mul_right bW (Nat.succ_le_of_lt e.isLt)
      rw [Nat.succ_mul] at h1
      rw [hM, hB, hinstL]; unfold pos; dsimp only [planarGenInstLen_eq]; simp; omega
    have hb0 : 0 < planarBFn cW true (encWeightedPlanarRB cW q.inst).length := by
      rw [hB]; unfold bW; dsimp only [srchBFn_eq]; omega
    rw [dite_eq_right hge1, dite_eq_left hlt2, ite_eq_left hb0] at hg
    simp only [Option.some.injEq] at hg
    have hsub : pos - (encWeightedPlanarRB cW q.inst).length = e.val * bW + bit := by
      rw [hinstL]; unfold pos; dsimp only [planarGenInstLen_eq]; simp; omega
    have hd : (e.val * bW + bit) / bW = e.val := by
      rw [mul_comm e.val bW, Nat.mul_add_div (hB ▸ hb0), Nat.div_eq_of_lt hb, add_zero]
    have hm' : (e.val * bW + bit) % bW = bit := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
    rw [← hg]
    have hdiv_eq : (pos - (encWeightedPlanarRB cW q.inst).length) /
        planarBFn cW true (encWeightedPlanarRB cW q.inst).length = e.val := by rw [hsub, hB, hd]
    have hmod_eq : (pos - (encWeightedPlanarRB cW q.inst).length) %
        planarBFn cW true (encWeightedPlanarRB cW q.inst).length = bit := by rw [hsub, hB, hm']
    simp only [hmod_eq]
    congr 2; exact Fin.ext hdiv_eq
  · intro bit hb h
    set bW := srchBFn (planarEcap m) (planarInBits cW m)
    set pos := planarGenInstLen cW true m + planarEcap m * bW + bit
    have hg := List.getElem?_eq_getElem h
    change (encWeightedQueryFun _ _ _ _ q)[pos]? = _ at hg
    rw [getElem?_encWeightedQueryFun] at hg
    have hge1 : ¬ pos < (encWeightedPlanarRB cW q.inst).length := by
      rw [hinstL]; unfold pos; dsimp only [planarGenInstLen_eq]; simp; omega
    have hge2 : ¬ pos < (encWeightedPlanarRB cW q.inst).length +
        planarMFn cW true (encWeightedPlanarRB cW q.inst).length *
          planarBFn cW true (encWeightedPlanarRB cW q.inst).length := by
      rw [hM, hB, hinstL]; unfold pos; dsimp only [planarGenInstLen_eq]; simp
    have hlt3 : pos < (encWeightedPlanarRB cW q.inst).length +
        planarMFn cW true (encWeightedPlanarRB cW q.inst).length *
          planarBFn cW true (encWeightedPlanarRB cW q.inst).length +
        planarBFn cW true (encWeightedPlanarRB cW q.inst).length := by
      rw [hM, hB, hinstL]; unfold pos; dsimp only [planarGenInstLen_eq]; simp; omega
    rw [dite_eq_right hge1, dite_eq_right hge2, ite_eq_left hlt3] at hg
    simp only [Option.some.injEq] at hg
    have hsub : pos - (encWeightedPlanarRB cW q.inst).length -
        planarMFn cW true (encWeightedPlanarRB cW q.inst).length *
          planarBFn cW true (encWeightedPlanarRB cW q.inst).length = bit := by
      rw [hM, hB, hinstL]; unfold pos; dsimp only [planarGenInstLen_eq]; simp; omega
    rw [← hg, hsub]

/-- **Corollary `cor:srchalgos` (Part 1 — Minimum-Weight Planar Perfect Matching in `CLP`)**:
computing a minimum-weight perfect matching in a polynomially weighted genus-zero planar graph
lies in catalytic logspace with polynomial time (`CLPSearch`). -/
theorem minWeightPlanarMatching_CLPSearch (cW : ℕ) :
    let Rmin : WeightedPlanarInst cW → List Bool → Prop := fun inst yList =>
      ∃ y : Fin (planarMFn cW false (encWeightedPlanar cW inst).length) → Bool,
        yList = List.ofFn y ∧
        IsMinWitness
          {z : Fin (planarMFn cW false (encWeightedPlanar cW inst).length) → Bool |
            PlanarMatchRel cW (inst, List.ofFn z)}
          ((planarWeightSpec cW).wIn inst) y
    CLPSearch Rmin (encWeightedPlanar cW) encBits := by
  obtain ⟨hm_poly, hb_log, hk_poly⟩ := planar_param_bounds cW false
  refine minWeightSearch_CLPSearch_of_fixedCard_agree (planarMFn_mono cW false)
    (planarBInFn_mono cW false) hm_poly hb_log hk_poly
    (budget_planarMFn cW false) (budget_planarBInFn cW false) (budget_planarKFn cW false)
    (planarWeightSpec cW) (PlanarMatchRel cW) (planarMatchRel_hammingWeight cW)
    (planarCircuitLang_mem_CLP cW false) (nil_not_mem_planarCircuitLang cW false) fun q => ?_
  have hvw := validQueryWord_of_planar cW q
  have hev := planarCircuitUniform_eval_valid hvw
  have hM : planarMFn cW false (encWeightedPlanar cW q.inst).length = planarEcap q.inst.m := by
    dsimp only [planarMFn_eq]; rw [planarHalfVFn_enc_eq]
  rw [planarCircuitLang, Set.mem_ofPred_eq, planarTC1Family_circ]
  refine Iff.trans hev ?_
  constructor
  · rintro ⟨M, hM_ok, _, hwM⟩
    let y : Fin (planarMFn cW false (encWeightedPlanar cW q.inst).length) → Bool :=
      fun e => matchingIndicator q.inst.P M ⟨e.val, hM ▸ e.isLt⟩
    refine ⟨y, ⟨M, hM_ok, List.ext_getElem (by simp [hM]) fun _ _ _ => by simp [y]⟩, ?_⟩
    have hweq : subsetWeight q.weights y =
        subsetWeight (fun e => q.weights ⟨e.val,
          hM.symm ▸ e.isLt⟩) (matchingIndicator q.inst.P M) := by
      dsimp only [subsetWeight_eq]
      refine Finset.sum_nbij (fun e => ⟨e.val, hM ▸ e.isLt⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ => ⟨⟨b.val, hM.symm ▸ b.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rwa [hweq]
  · rintro ⟨y, ⟨M, hM_ok, hyEq⟩, hwM⟩
    refine ⟨M, hM_ok, (fun h => by cases h), ?_⟩
    have hweq : subsetWeight (fun e => q.weights ⟨e.val, hM.symm ▸ e.isLt⟩)
        (matchingIndicator q.inst.P M) = subsetWeight q.weights y := by
      dsimp only [subsetWeight_eq]
      refine Finset.sum_nbij (fun e => ⟨e.val, hM.symm ▸ e.isLt⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ => ⟨⟨b.val, hM ▸ b.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun e _ => ?_)
      have hg := congrArg (fun l : List Bool => l[e.val]?) hyEq
      have heLt : e.val < planarMFn cW false (encWeightedPlanar cW q.inst).length :=
        hM.symm ▸ e.isLt
      simp only [List.getElem?_ofFn, e.isLt, heLt, ↓reduceDIte, Option.some.injEq] at hg
      rw [hg]
    rwa [hweq]

/-- **Corollary `cor:srchalgos` (Part 1 — Minimum-Weight Planar Perfect Matching in `CL`)**. -/
theorem minWeightPlanarMatching_CLSearch (cW : ℕ) :
    let Rmin : WeightedPlanarInst cW → List Bool → Prop := fun inst yList =>
      ∃ y : Fin (planarMFn cW false (encWeightedPlanar cW inst).length) → Bool,
        yList = List.ofFn y ∧
        IsMinWitness
          {z : Fin (planarMFn cW false (encWeightedPlanar cW inst).length) → Bool |
            PlanarMatchRel cW (inst, List.ofFn z)}
          ((planarWeightSpec cW).wIn inst) y
    CLSearch Rmin (encWeightedPlanar cW) encBits :=
  (minWeightPlanarMatching_CLPSearch cW).toCLSearch

/-- **Corollary `cor:srchalgos` (Part 2 — Minimum-Weight Planar Red-Blue Exact Matching in `CLP`)**:
computing a minimum-weight perfect matching with exactly `kRed` red edges in a polynomially
weighted red-blue colored genus-zero planar graph lies in `CLPSearch`. -/
theorem minWeightPlanarRedBlueMatching_CLPSearch (cW : ℕ) :
    let Rmin : WeightedPlanarRedBlueInst cW → List Bool → Prop := fun inst yList =>
      ∃ y : Fin (planarMFn cW true (encWeightedPlanarRB cW inst).length) → Bool,
        yList = List.ofFn y ∧
        IsMinWitness
          {z : Fin (planarMFn cW true (encWeightedPlanarRB cW inst).length) → Bool |
            PlanarRedBlueRel cW (inst, List.ofFn z)}
          ((planarRBWeightSpec cW).wIn inst) y
    CLPSearch Rmin (encWeightedPlanarRB cW) encBits := by
  obtain ⟨hm_poly, hb_log, hk_poly⟩ := planar_param_bounds cW true
  refine minWeightSearch_CLPSearch_of_fixedCard_agree (planarMFn_mono cW true)
    (planarBInFn_mono cW true) hm_poly hb_log hk_poly
    (budget_planarMFn cW true) (budget_planarBInFn cW true) (budget_planarKFn cW true)
    (planarRBWeightSpec cW) (PlanarRedBlueRel cW) (planarRedBlueRel_hammingWeight cW)
    (planarCircuitLang_mem_CLP cW true) (nil_not_mem_planarCircuitLang cW true) fun q => ?_
  have hvw := validQueryWord_of_planarRB cW q
  have hev := planarCircuitUniform_eval_valid hvw
  have hM : planarMFn cW true (encWeightedPlanarRB cW q.inst).length =
    planarEcap q.inst.base.m := by
    dsimp only [planarMFn_eq]; rw [planarHalfVFn_encRB_eq]
  rw [planarCircuitLang, Set.mem_ofPred_eq, planarTC1Family_circ]
  refine Iff.trans hev ?_
  constructor
  · rintro ⟨M, hM_ok, hkR, hwM⟩
    let y : Fin (planarMFn cW true (encWeightedPlanarRB cW q.inst).length) → Bool :=
      fun e => matchingIndicator q.inst.base.P M ⟨e.val, hM ▸ e.isLt⟩
    refine ⟨y, ⟨M, hM_ok, hkR rfl, List.ext_getElem (by simp [hM]) fun _ _ _ => by simp [y]⟩, ?_⟩
    have hweq : subsetWeight q.weights y =
        subsetWeight (fun e => q.weights ⟨e.val, hM.symm ▸ e.isLt⟩)
          (matchingIndicator q.inst.base.P M) := by
      dsimp only [subsetWeight_eq]
      refine Finset.sum_nbij (fun e => ⟨e.val, hM ▸ e.isLt⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ => ⟨⟨b.val, hM.symm ▸ b.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rwa [hweq]
  · rintro ⟨y, ⟨M, hM_ok, hkR, hyEq⟩, hwM⟩
    refine ⟨M, hM_ok, fun _ => hkR, ?_⟩
    have hweq : subsetWeight (fun e => q.weights ⟨e.val, hM.symm ▸ e.isLt⟩)
        (matchingIndicator q.inst.base.P M) = subsetWeight q.weights y := by
      dsimp only [subsetWeight_eq]
      refine Finset.sum_nbij (fun e => ⟨e.val, hM.symm ▸ e.isLt⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ => ⟨⟨b.val, hM ▸ b.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun e _ => ?_)
      have hg := congrArg (fun l : List Bool => l[e.val]?) hyEq
      have heLt : e.val < planarMFn cW true (encWeightedPlanarRB cW q.inst).length :=
        hM.symm ▸ e.isLt
      simp only [List.getElem?_ofFn, e.isLt, heLt, ↓reduceDIte, Option.some.injEq] at hg
      rw [hg]
    rwa [hweq]

/-- **Corollary `cor:srchalgos` (Part 2 — Minimum-Weight Planar Red-Blue Exact Matching in `CL`)**.
-/
theorem minWeightPlanarRedBlueMatching_CLSearch (cW : ℕ) :
    let Rmin : WeightedPlanarRedBlueInst cW → List Bool → Prop := fun inst yList =>
      ∃ y : Fin (planarMFn cW true (encWeightedPlanarRB cW inst).length) → Bool,
        yList = List.ofFn y ∧
        IsMinWitness
          {z : Fin (planarMFn cW true (encWeightedPlanarRB cW inst).length) → Bool |
            PlanarRedBlueRel cW (inst, List.ofFn z)}
          ((planarRBWeightSpec cW).wIn inst) y
    CLSearch Rmin (encWeightedPlanarRB cW) encBits :=
  (minWeightPlanarRedBlueMatching_CLPSearch cW).toCLSearch

end PlanarHeadlines

end Papers.arxiv_2512_09374
