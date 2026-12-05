module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soham Chatterjee, Prahladh Harsha, Mrinal
   Kumar, "Deterministic list decoding of Reed-Solomon codes", arXiv:2511.05176 (v2),
   https://arxiv.org/abs/2511.05176v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Papers.arxiv_2511_05176.GSRefinement
public import Papers.arxiv_2511_05176.SplitAlg

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Guruswami--Sudan Factorization and Reed--Solomon List Decoding

Assembles `detGSFactorProg` and `detGSDecodeProg` over any field `F` (`arXiv:2511.05176v2`,
Sections 1 & 5) under standard
Lean axioms, with exact correctness against `TauCeti.reedSolomonCode`, polynomial elementary
operation bounds (`cost_*`), and finite-field bit-complexity bounds (`bitCost_*`).

## Main declarations

* `Papers.arxiv_2511_05176.detGSFactorProg`,
  `Papers.arxiv_2511_05176.detGSFactorProg_spec`,
  `Papers.arxiv_2511_05176.cost_detGSFactorProg`,
  `Papers.arxiv_2511_05176.bitCost_detGSFactorProg`: deterministic Guruswami--Sudan bivariate
  root extraction, correctness, duplicate-freeness, and complexity bounds.
* `Papers.arxiv_2511_05176.detGSDecodeProg`,
  `Papers.arxiv_2511_05176.detGSDecodeProg_spec`,
  `Papers.arxiv_2511_05176.detGSDecodeProg_codewords`,
  `Papers.arxiv_2511_05176.cost_detGSDecodeProg`,
  `Papers.arxiv_2511_05176.bitCost_detGSDecodeProg`: full deterministic Guruswami--Sudan
  Reed--Solomon list decoder against `TauCeti.reedSolomonCode` and complexity bounds.

## Source correspondence

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, `arXiv:2511.05176v2` (`deterministicGS.tex`):
  Section 1 and Section 5 (`\label{thm:det-gs}`, Step 2 loop termination lemma).

## Formalization notes

* Uses strict agreement threshold `> √((k - 1) * n)` (matching `\label{thm:intro-main}`) rather
  than the non-strict threshold `≥ √((k - 1) * n)` stated in `\label{thm:det-gs}` and
  `\label{algo:det-gs-algo}`, which fails at exact equality `= √((k - 1) * n)`; see
  `Papers/arxiv_2511_05176/Errata.lean` and `Papers/arxiv_2511_05176/README.md`.
-/

public section

namespace Papers.arxiv_2511_05176

open Polynomial Polynomial.Bivariate
open scoped Polynomial Polynomial.Bivariate

universe u

private lemma nat_le_pow_ten {a k m : ℕ} (ha : a ≤ 10 ^ k) (hkm : k ≤ m) : a ≤ 10 ^ m :=
  ha.trans (Nat.pow_le_pow_right (by decide) hkm)

private lemma add_mul_coeff {a b U : ℕ} : a * U + b * U = (a + b) * U := (Nat.add_mul a b U).symm

private lemma add_le_ten45 {c x y a U : ℕ} (hx : x ≤ a * U) (hy : y ≤ 5 * 10 ^ 44 * U)
    (ha : a ≤ 5 * 10 ^ 44) (hc : c ≤ x + y) : c ≤ 10 ^ 45 * U := by
  have h1 := hc.trans (Nat.add_le_add (hx.trans (Nat.mul_le_mul_right U ha)) hy)
  rwa [mul_assoc 5 (10 ^ 44) U, ← Nat.add_mul 5 5 (10 ^ 44 * U),
    show (5 + 5 : ℕ) = 10 by decide, ← mul_assoc, ← pow_succ'] at h1

private lemma bitCost_ten45_le {F : Type u} [Field F] [Fintype F] [DecidableEq F] {α : Type*}
    (p : FieldProg F α) {M : ℕ} (hM1 : 1 ≤ M) (hc : p.cost ≤ 10 ^ 45 * M ^ 243) :
    p.bitCost ≤ 2 * 10 ^ 45 * M ^ 243 * (fieldBitLen F) ^ 2 := by
  have h1 := Nat.mul_pos (pow_pos (by decide : 0 < 10) 45) (Nat.one_le_pow 243 M hM1)
  calc p.bitCost ≤ (10 ^ 45 * M ^ 243 + 1) * (fieldBitLen F) ^ 2 :=
        FieldProg.bitCost_le_of_cost_le _ hc
    _ ≤ (2 * (10 ^ 45 * M ^ 243)) * (fieldBitLen F) ^ 2 :=
        Nat.mul_le_mul_right _ ((Nat.add_le_add_left h1 _).trans_eq (two_mul _).symm)
    _ = 2 * 10 ^ 45 * M ^ 243 * (fieldBitLen F) ^ 2 := by simp only [mul_assoc]

private lemma mul_two_ten44_le {a b M : ℕ} (ha : a ≤ 2 * M) (hb : b ≤ M) :
    a * (2 * 10 ^ 44 * b ^ 80) ≤ 4 * 10 ^ 44 * M ^ 81 := by
  refine (Nat.mul_le_mul ha (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 80))).trans_eq ?_
  rw [← mul_assoc (2 * M) (2 * 10 ^ 44) (M ^ 80), ← mul_assoc (2 * M) 2 (10 ^ 44),
    mul_right_comm 2 M 2, show (2 * 2 : ℕ) = 4 by decide, mul_assoc 4 M (10 ^ 44),
    mul_comm M (10 ^ 44), ← mul_assoc 4 (10 ^ 44) M, mul_assoc (4 * 10 ^ 44), ← pow_succ']

private lemma nz_cost_combine {c1 c2 c3 c4 c5 M : ℕ} (hM1 : 1 ≤ M) (h1 : c1 ≤ 490 * M ^ 4)
    (h2 : c2 ≤ 3 * M ^ 4) (h3 : c3 ≤ 4 * 10 ^ 44 * M ^ 81) (h4 : c4 ≤ 10 * M ^ 4)
    (h5 : c5 ≤ 6 * M ^ 4) : c1 + (c2 + (c3 + (c4 + c5))) ≤ 5 * 10 ^ 44 * M ^ 81 := by
  have h1245 : c1 + (c2 + (c4 + c5)) ≤ 10 ^ 44 * M ^ 81 :=
    (by linarith only [h1, h2, h4, h5] : _ ≤ 509 * M ^ 4).trans (Nat.mul_le_mul
      (nat_le_pow_ten (by decide : 509 ≤ 10 ^ 3) (by decide : 3 ≤ 44))
      (Nat.pow_le_pow_right hM1 (by decide : 4 ≤ 81)))
  calc c1 + (c2 + (c3 + (c4 + c5))) = (c1 + (c2 + (c4 + c5))) + c3 := by
        rw [add_comm c3 (c4 + c5), ← add_assoc c2 (c4 + c5) c3, ← add_assoc c1]
    _ ≤ 1 * (10 ^ 44 * M ^ 81) + 4 * (10 ^ 44 * M ^ 81) := by
        rw [Nat.one_mul, ← mul_assoc 4]; exact Nat.add_le_add h1245 h3
    _ = 5 * 10 ^ 44 * M ^ 81 := by rw [add_mul_coeff, mul_assoc]

private lemma natDegree_le_of_mem_degreeLT {F : Type*} [Semiring F] {f : F[X]} {k : ℕ}
    (hf : f ∈ Polynomial.degreeLT F k) : f.natDegree ≤ k := by
  by_cases hf0 : f = 0; · simp [hf0]
  · have := Polynomial.mem_degreeLT.mp hf; rw [Polynomial.degree_eq_natDegree hf0, Nat.cast_lt]
      at this; omega

private lemma set_mem_map_finRange {F : Type*} {n : ℕ} (w : Fin n → F × F) :
    {α | α ∈ (List.finRange n).map fun j ↦ (w j).1} = Set.range fun j ↦ (w j).1 := by
  ext α; simp [Set.mem_range, List.mem_map, List.mem_finRange]

private lemma cands_deg1_mem_gs {F : Type*} [Field F] {n : ℕ} (w : Fin n → F × F)
    {f : F[X]} (hf : f ∈ (List.finRange n).map fun j : Fin n ↦ C (w j).2) :
    f ∈ Polynomial.degreeLT F 1 := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
  by_cases hc0 : (w j).2 = 0; · simp [hc0]
  · exact Polynomial.mem_degreeLT.mpr (Polynomial.degree_C hc0 ▸ WithBot.coe_lt_coe.mpr one_pos)

/-! ### 1. Step 2 Refinement Worklist Loop (`gsRefineLoopProg`) -/

private noncomputable def refineBranchProg {F : Type u} [Field F] (gi : F[X][Y]) (αs : List F)
    (dX dY : ℕ) : FieldProg F (List F[X][Y]) :=
  (bivarFindDegYProg gi dX dY).bind fun
    | none => .pure []
    | some d => if 1 ≤ d then
          (bivarPrimPartProg gi dX dY).bind fun pr ↦
            (bivarIsUselessProg pr.2 αs dX dY).map fun use ↦ if use then [] else [pr.2]
        else .pure []

private theorem refineBranchProg_spec {F : Type u} [Field F] [DecidableEq F] (gi : F[X][Y])
    (αs : List F) (dX dY : ℕ) (hdX : degX gi ≤ dX) (hdY : gi.natDegree ≤ dY) :
    let gi' := (bivarPrimPartProg gi dX dY).eval.2
    (refineBranchProg gi αs dX dY).eval =
      (if @decide (1 ≤ gi.natDegree ∧ ¬ IsUseless gi' {α | α ∈ αs}) (Classical.propDecidable _)
        then [gi'] else []) ∧
      (refineBranchProg gi αs dX dY).cost ≤ 500 * (αs.length + dX + dY + 1) ^ 4 := by
  dsimp only
  have hev_deg := eval_bivarFindDegYProg gi dX dY hdX hdY
  have hc_deg := cost_bivarFindDegYProg gi dX dY
  set S := αs.length + dX + dY + 1
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hdx : dX + 1 ≤ S := by dsimp [S]; omega
  have hdy : dY + 1 ≤ S := by dsimp [S]; omega
  have hS_deg : (dX + 1) * (dY + 1) ≤ S ^ 4 :=
    (Nat.mul_le_mul hdx hdy).trans ((sq S).symm.trans_le (Nat.pow_le_pow_right hS1 (by decide)))
  by_cases h1 : 1 ≤ gi.natDegree
  · have hgi0 : gi ≠ 0 := fun h0 ↦ by simp [h0] at h1
    have hpp := bivarPrimPartProg_spec gi dX dY hdX hdY; simp only [hgi0, ↓reduceIte] at hpp
    obtain ⟨_, _, _, _, hdeg_eq, hdX_le⟩ := hpp
    set gi' := (bivarPrimPartProg gi dX dY).eval.2
    have huse_ev := eval_bivarIsUselessProg gi' αs dX dY (hdX_le.trans hdX) (hdeg_eq ▸ hdY)
    have hS_pp : 490 * (dY + 1) * (dX + 1) ^ 3 ≤ 490 * S ^ 4 := by
      rw [mul_assoc 490]; exact Nat.mul_le_mul_left 490
        ((Nat.mul_le_mul hdy (Nat.pow_le_pow_left hdx 3)).trans_eq (pow_succ' S 3).symm)
    have hS_use : αs.length * (2 * (dX + 1) * (dY + 1) + dY + 1) ≤ 3 * S ^ 4 := by
      have h1' : 2 * (dX + 1) * (dY + 1) + dY + 1 ≤ 3 * S ^ 2 := by nlinarith only [hdx, hdy, hS1]
      nlinarith only [Nat.mul_le_mul (by dsimp [S]; omega : αs.length ≤ S) h1',
        Nat.pow_le_pow_right hS1 (by decide : 3 ≤ 4)]
    refine ⟨?_, ?_⟩
    · rw [refineBranchProg, FieldProg.eval_bind, hev_deg]
      simp only [hgi0, ↓reduceIte, h1, FieldProg.eval_bind, FieldProg.eval_map]
      change (if (bivarIsUselessProg gi' αs dX dY).eval then [] else [gi']) = _; rw [huse_ev]
      by_cases hu : IsUseless gi' {α | α ∈ αs}
      · rw [@decide_eq_true _ (Classical.propDecidable _) hu,
          @decide_eq_false _ (Classical.propDecidable _) (fun h ↦ h.2 hu)]; simp
      · rw [@decide_eq_false _ (Classical.propDecidable _) hu,
          @decide_eq_true _ (Classical.propDecidable _) ⟨h1, hu⟩]; simp
    · rw [refineBranchProg, FieldProg.cost_bind, hev_deg]
      simp only [hgi0, ↓reduceIte, h1, FieldProg.cost_bind, FieldProg.cost_map]
      linarith only [hc_deg, hS_deg, cost_bivarPrimPartProg gi dX dY hdX, hS_pp,
        cost_bivarIsUselessProg gi' αs dX dY, hS_use]
  · rw [@decide_eq_false _ (Classical.propDecidable _) (fun h ↦ h1 h.1),
      refineBranchProg, FieldProg.eval_bind, FieldProg.cost_bind, hev_deg]
    by_cases hgi0 : gi = 0
    · subst hgi0; simp; linarith only [hc_deg, hS_deg]
    · simp [hgi0, h1]; linarith only [hc_deg, hS_deg]

private lemma refineBranchProg_eval_range {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (gi : F[X][Y]) (dX dY : ℕ) (hdX : degX gi ≤ dX)
    (hdY : gi.natDegree ≤ dY) :
    (refineBranchProg gi ((List.finRange n).map fun j ↦ (w j).1) dX dY).eval =
      if @decide (1 ≤ gi.natDegree ∧ ¬ IsUseless (bivarPrimPartProg gi dX dY).eval.2
        (Set.range fun j ↦ (w j).1)) (Classical.propDecidable _)
      then [(bivarPrimPartProg gi dX dY).eval.2] else [] := by
  rw [(refineBranchProg_spec gi _ dX dY hdX hdY).1, set_mem_map_finRange]

private noncomputable def gsRefineLoopProg {F : Type u} [Field F] {n : ℕ}
    (w : Fin n → F × F) (αs : List F) (dX dY : ℕ) :
    ℕ → List F[X][Y] → List F[X][Y] → FieldProg F (List F[X][Y])
  | 0, _, stable => .pure stable
  | _ + 1, [], stable => .pure stable
  | fuel + 1, g :: gs, stable =>
      (bivarFindDegYProg g dX dY).bind fun
        | some d => if 2 ≤ d then
              (findUnstablePointProg w g dX dY).bind fun
                | none => gsRefineLoopProg w αs dX dY fuel gs (g :: stable)
                | some j =>
                    (splitProg g (w j).1 (w j).2 dX dY).bind fun pr ↦
                      (refineBranchProg pr.1 αs dX dY).bind fun k1 ↦
                        (refineBranchProg pr.2 αs dX dY).bind fun k2 ↦
                          gsRefineLoopProg w αs dX dY fuel (k1 ++ k2 ++ gs) stable
            else gsRefineLoopProg w αs dX dY fuel gs (g :: stable)
        | none => gsRefineLoopProg w αs dX dY fuel gs (g :: stable)

private lemma gsRefine_step_cost {n dX dY cDeg cFind cSplit c1 c2 : ℕ}
    (hcDeg : cDeg ≤ (dX + 1) * (dY + 1)) (hcFind : cFind ≤ 25 * n * (dX + dY + 1) ^ 2)
    (hcSplit : cSplit ≤ 10 ^ 44 * (dX + dY + 1) ^ 80)
    (hc1 : c1 ≤ 500 * (n + dX + dY + 1) ^ 4) (hc2 : c2 ≤ 500 * (n + dX + dY + 1) ^ 4) :
    cDeg + (cFind + (cSplit + (c1 + c2))) ≤ 2 * 10 ^ 44 * (n + dX + dY + 1) ^ 80 := by
  set N := n + dX + dY + 1
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have h24 : (dX + 1) * (dY + 1) ≤ N ^ 4 :=
    (Nat.mul_le_mul (by dsimp [N]; omega) (by dsimp [N]; omega)).trans
      ((sq N).symm.trans_le (Nat.pow_le_pow_right hN1 (by decide : 2 ≤ 4)))
  have h34 : n * (dX + dY + 1) ^ 2 ≤ N ^ 4 :=
    (Nat.mul_le_mul (by dsimp [N]; omega) (Nat.pow_le_pow_left (by dsimp [N]; omega) 2)).trans
      ((by rw [← pow_succ'] : N * N ^ 2 = N ^ 3).trans_le
        (Nat.pow_le_pow_right hN1 (by decide : 3 ≤ 4)))
  have h1' : cDeg + cFind + c1 + c2 ≤ 10 ^ 44 * N ^ 80 :=
    (by linarith only [hcDeg, h24, hcFind, h34, hc1, hc2] : _ ≤ 1026 * N ^ 4).trans
      (Nat.mul_le_mul (nat_le_pow_ten (m := 44) (by decide : 1026 ≤ 10 ^ 4) (by decide : 4 ≤ 44))
        (Nat.pow_le_pow_right hN1 (by decide : 4 ≤ 80)))
  calc cDeg + (cFind + (cSplit + (c1 + c2))) = (cDeg + cFind + c1 + c2) + cSplit := by
        rw [add_comm cSplit, ← add_assoc cFind, ← add_assoc cDeg, ← add_assoc cDeg cFind,
          ← add_assoc (cDeg + cFind) c1 c2]
    _ ≤ 10 ^ 44 * N ^ 80 + 10 ^ 44 * N ^ 80 := Nat.add_le_add h1'
        (hcSplit.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [N]; omega) 80)))
    _ = 2 * 10 ^ 44 * N ^ 80 := by rw [← two_mul, ← mul_assoc]

private theorem gsRefineLoopProg_spec {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (αs : List F) (dX dY : ℕ) {Q₀ : F[X][Y]}
    (hαs : αs = (List.finRange n).map fun j ↦ (w j).1) :
    ∀ (fuel : ℕ) (pending stable : List F[X][Y]),
      IsValidGSState w Q₀ dX dY (pending ++ stable) → (∀ g ∈ stable, IsStableWord g w) →
      2 * gsPotential (pending ++ stable) + pending.length ≤ fuel →
      let S_out := (gsRefineLoopProg w αs dX dY fuel pending stable).eval
      IsValidGSState w Q₀ dX dY S_out ∧ (∀ g ∈ S_out, IsStableWord g w) ∧
        S_out.length ≤ (pending ++ stable).length + gsPotential (pending ++ stable) ∧
        (∀ f : F[X], (∃ h ∈ pending ++ stable, (Y - C f) ∣ h) → ∃ h' ∈ S_out, (Y - C f) ∣ h') ∧
        (gsRefineLoopProg w αs dX dY fuel pending stable).cost ≤
          fuel * (2 * 10 ^ 44 * (n + dX + dY + 1) ^ 80) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pending stable hvalid hstab hfuel
    obtain rfl : pending = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [gsRefineLoopProg, FieldProg.eval_pure, FieldProg.cost_pure,
      List.nil_append, zero_mul]
    exact ⟨hvalid, hstab, Nat.le_add_right _ _, fun _ h ↦ h, le_rfl⟩
  | succ fuel ih =>
    intro pending stable hvalid hstab hfuel
    cases pending with
    | nil =>
      simp only [gsRefineLoopProg, FieldProg.eval_pure, FieldProg.cost_pure, List.nil_append]
      exact ⟨hvalid, hstab, Nat.le_add_right _ _, fun _ h ↦ h, Nat.zero_le _⟩
    | cons g gs =>
      obtain ⟨hg_prim, _, hg_nu, _, hdXg, hdYg⟩ := isValidGSState_iff.mp hvalid g (by simp)
      have hg_ne : g ≠ 0 := hg_prim.ne_zero
      have hdeg_ev := eval_bivarFindDegYProg g dX dY hdXg hdYg
      have hdeg_c := cost_bivarFindDegYProg g dX dY
      have hperm : ((g :: gs) ++ stable).Perm (gs ++ g :: stable) := List.perm_middle.symm
      have hpot_move : gsPotential (gs ++ g :: stable) = gsPotential ((g :: gs) ++ stable) := by
        rw [gsPotential_def]; exact (hperm.map _).sum_eq.symm
      have hfuel_move : 2 * gsPotential (gs ++ g :: stable) + gs.length ≤ fuel := by
        rw [hpot_move]; simp only [List.length_cons] at hfuel; omega
      have hmove : ∀ (hg_stab : IsStableWord g w) (step : ℕ),
          step ≤ 2 * 10 ^ 44 * (n + dX + dY + 1) ^ 80 →
          (gsRefineLoopProg w αs dX dY (fuel + 1) (g :: gs) stable).eval =
            (gsRefineLoopProg w αs dX dY fuel gs (g :: stable)).eval →
          (gsRefineLoopProg w αs dX dY (fuel + 1) (g :: gs) stable).cost =
            step + (gsRefineLoopProg w αs dX dY fuel gs (g :: stable)).cost →
          let S_out := (gsRefineLoopProg w αs dX dY (fuel + 1) (g :: gs) stable).eval
          IsValidGSState w Q₀ dX dY S_out ∧ (∀ h ∈ S_out, IsStableWord h w) ∧
            S_out.length ≤ ((g :: gs) ++ stable).length + gsPotential ((g :: gs) ++ stable) ∧
            (∀ f : F[X], (∃ h ∈ (g :: gs) ++ stable, (Y - C f) ∣ h) →
              ∃ h' ∈ S_out, (Y - C f) ∣ h') ∧
            (gsRefineLoopProg w αs dX dY (fuel + 1) (g :: gs) stable).cost ≤
              (fuel + 1) * (2 * 10 ^ 44 * (n + dX + dY + 1) ^ 80) := by
        intro hg_stab step hstep hev_eq hc_eq
        have hih := ih gs (g :: stable)
          (isValidGSState_iff.mpr fun h hh ↦ isValidGSState_iff.mp hvalid h (hperm.mem_iff.mpr hh))
          (fun h hh ↦ (List.mem_cons.mp hh).elim (· ▸ hg_stab) (hstab h)) hfuel_move
        exact ⟨hev_eq ▸ hih.1, hev_eq ▸ hih.2.1,
          by rw [hev_eq, hperm.length_eq, ← hpot_move]; exact hih.2.2.1,
          fun f ⟨h, hh, hfh⟩ ↦ hev_eq ▸ hih.2.2.2.1 f ⟨h, hperm.mem_iff.mp hh, hfh⟩,
          by rw [hc_eq, Nat.succ_mul]
             exact (Nat.add_le_add hstep hih.2.2.2.2).trans_eq (add_comm _ _)⟩
      by_cases h2 : 2 ≤ g.natDegree
      · have hfind := findUnstablePointProg_spec w g dX dY hdXg hdYg
        have hfind_c := cost_findUnstablePointProg w g dX dY hdXg hdYg
        cases hres : (findUnstablePointProg w g dX dY).eval with
        | none =>
          rw [hres] at hfind
          refine hmove hfind _ (by simpa only [add_zero] using (gsRefine_step_cost (n := n)
              hdeg_c hfind_c (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)))
            (by rw [gsRefineLoopProg, FieldProg.eval_bind, hdeg_ev]
                simp only [hg_ne, ↓reduceIte, h2, FieldProg.eval_bind, hres])
            (by rw [gsRefineLoopProg, FieldProg.cost_bind, hdeg_ev]
                simp only [hg_ne, ↓reduceIte, h2, FieldProg.cost_bind, hres, add_assoc])
        | some j =>
          rw [hres] at hfind
          have hsp := splitProg_spec g (w j).1 (w j).2 dX dY hdXg hdYg
          have hsp_c := cost_splitProg g (w j).1 (w j).2 dX dY hdXg hdYg
          set pr := (splitProg g (w j).1 (w j).2 dX dY).eval
          obtain ⟨hdvd1, hdvd2⟩ := hsp.2.2.2.1 hg_ne
          have hdX1 := (degX_of_dvd hdvd1 hg_ne).trans hdXg
          have hdY1 := (Polynomial.natDegree_le_of_dvd hdvd1 hg_ne).trans hdYg
          have hdX2 := (degX_of_dvd hdvd2 hg_ne).trans hdXg
          have hdY2 := (Polynomial.natDegree_le_of_dvd hdvd2 hg_ne).trans hdYg
          obtain ⟨hb1_ev, hb1_c⟩ := refineBranchProg_spec pr.1 αs dX dY hdX1 hdY1
          obtain ⟨hb2_ev, hb2_c⟩ := refineBranchProg_spec pr.2 αs dX dY hdX2 hdY2
          have hb1_r := refineBranchProg_eval_range w pr.1 dX dY hdX1 hdY1
          have hb2_r := refineBranchProg_eval_range w pr.2 dX dY hdX2 hdY2
          rw [← hαs] at hb1_r hb2_r
          set k1 := (refineBranchProg pr.1 αs dX dY).eval
          set k2 := (refineBranchProg pr.2 αs dX dY).eval
          have hstep := isValidGSState_step hvalid
            (by simp : g ∈ (g :: gs) ++ stable) h2 hfind hsp.1
          have her : ((g :: gs) ++ stable).erase g = gs ++ stable := List.erase_cons_head g _
          dsimp only at hstep; rw [her, ← hb1_r, ← hb2_r, ← List.append_assoc] at hstep
          have hdrop' := hstep.2.2.2.1; have hlen' := hstep.2.2.2.2.1
          have hfuel' : 2 * gsPotential ((k1 ++ k2 ++ gs) ++ stable) + (k1 ++ k2 ++ gs).length ≤
              fuel := by simp only [List.length_append, List.length_cons] at hfuel hlen' ⊢; omega
          have hih := ih (k1 ++ k2 ++ gs) stable hstep.2.2.1 hstab hfuel'
          have hev_eq : (gsRefineLoopProg w αs dX dY (fuel + 1) (g :: gs) stable).eval =
              (gsRefineLoopProg w αs dX dY fuel (k1 ++ k2 ++ gs) stable).eval := by
            rw [gsRefineLoopProg, FieldProg.eval_bind, hdeg_ev]
            simp only [hg_ne, ↓reduceIte, h2, FieldProg.eval_bind, hres]; rfl
          have hc_eq : (gsRefineLoopProg w αs dX dY (fuel + 1) (g :: gs) stable).cost =
              ((bivarFindDegYProg g dX dY).cost + ((findUnstablePointProg w g dX dY).cost +
                ((splitProg g (w j).1 (w j).2 dX dY).cost + ((refineBranchProg pr.1 αs dX dY).cost
                  + (refineBranchProg pr.2 αs dX dY).cost)))) +
              (gsRefineLoopProg w αs dX dY fuel (k1 ++ k2 ++ gs) stable).cost := by
            rw [gsRefineLoopProg, FieldProg.cost_bind, hdeg_ev]
            simp only [hg_ne, ↓reduceIte, h2, FieldProg.cost_bind, hres, ← add_assoc]; rfl
          rw [show αs.length = n by rw [hαs, List.length_map, List.length_finRange]] at hb1_c hb2_c
          have hstep_c := gsRefine_step_cost hdeg_c hfind_c hsp_c hb1_c hb2_c
          refine ⟨hev_eq ▸ hih.1, hev_eq ▸ hih.2.1, (hev_eq ▸ hih.2.2.1).trans (by omega),
            fun f hhas ↦ hev_eq ▸ hih.2.2.2.1 f (hstep.2.2.2.2.2 f hhas), ?_⟩
          rw [hc_eq, Nat.succ_mul]
          exact (Nat.add_le_add hstep_c hih.2.2.2.2).trans_eq (add_comm _ _)
      · refine hmove (isStableWord_of_natDegree_eq_one hg_prim (by omega) hg_nu) _
          (by simpa only [add_zero] using (gsRefine_step_cost (n := n) hdeg_c
            (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)))
          (by rw [gsRefineLoopProg, FieldProg.eval_bind, hdeg_ev]; simp [hg_ne, h2])
          (by rw [gsRefineLoopProg, FieldProg.cost_bind, hdeg_ev]; simp [hg_ne, h2])

/-! ### 2. Full Deterministic GS Factorization (`detGSFactorProg`) -/

private noncomputable def detGSFactorNonzeroProg {F : Type u} [Field F] {n : ℕ}
    (w : Fin n → F × F) (k dX dY : ℕ) (Q : F[X][Y]) : FieldProg F (List F[X]) :=
  let αs := (List.finRange n).map fun j ↦ (w j).1
  (bivarPrimPartProg Q dX dY).bind fun pr ↦
    (bivarIsUselessProg pr.2 αs dX dY).bind fun use ↦
      if use then .pure []
      else
        (gsRefineLoopProg w αs dX dY (2 * dY + 1) [pr.2] []).bind fun S ↦
          (extractFromStableListProg w k dX dY S).bind fun raw ↦
            filterThreshCandidatesProg w k (Nat.sqrt ((k - 1) * n) + 1) raw

private lemma one_le_natDegree_primPart {F : Type*} [Field F] {n : ℕ} {w : Fin n → F × F}
    (hn : 1 ≤ n) {Q' : F[X][Y]} (hprim : Q'.IsPrimitive)
    (hnu : ¬ IsUseless Q' (Set.range fun j ↦ (w j).1)) : 1 ≤ Q'.natDegree := by
  by_contra hlt; let j0 : Fin n := ⟨0, hn⟩
  refine hnu (isUseless_iff.mpr ⟨(w j0).1, ⟨j0, rfl⟩, isUselessAt_iff.mpr ⟨?_,
    evalBivarXRingHom_ne_zero_of_isPrimitive hprim (w j0).1⟩⟩)
  rw [evalBivarXRingHom_apply]
  exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_map_le.trans (by omega))

private lemma k_le_agree_of_gt_gs_sqrt {n k a : ℕ} (hk2 : 2 ≤ k) (ha_le : a ≤ n)
    (hag : (((k : ℝ) - 1) * (n : ℝ)).sqrt < (a : ℝ)) :
    k ≤ a ∧ Nat.sqrt ((k - 1) * n) + 1 ≤ a := by
  have hag' := agree_gt_gs_sqrt_iff.mp hag
  have hkn : k ≤ n := by
    by_contra hlt
    have : n ≤ Nat.sqrt ((k - 1) * n) := Nat.le_sqrt.mpr (Nat.mul_le_mul_right n (by omega))
    omega
  have : k - 1 ≤ Nat.sqrt ((k - 1) * n) := Nat.le_sqrt.mpr (Nat.mul_le_mul_left _ (by omega))
  exact ⟨by omega, hag'⟩

private theorem detGSFactorNonzero_summary {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (k dX dY : ℕ) {Q : F[X][Y]} (hn : 1 ≤ n) (hQ0 : Q ≠ 0)
    (hdXQ : degX Q ≤ dX) (hdYQ : Q.natDegree ≤ dY) :
    (detGSFactorNonzeroProg w k dX dY Q).cost ≤ 5 * 10 ^ 44 * (n + k + dX + dY + 1) ^ 81 ∧
      ((detGSFactorNonzeroProg w k dX dY Q).eval).Nodup ∧
      (∀ f : F[X], f ∈ (detGSFactorNonzeroProg w k dX dY Q).eval →
        f ∈ Polynomial.degreeLT F k ∧
          (((k : ℝ) - 1) * (n : ℝ)).sqrt < (wordAgreement w f : ℝ)) ∧
      (Function.Injective (fun j ↦ (w j).1) → 2 ≤ k →
        ∀ f : F[X], f ∈ Polynomial.degreeLT F k →
          (((k : ℝ) - 1) * (n : ℝ)).sqrt < (wordAgreement w f : ℝ) → Q.eval f = 0 →
          f ∈ (detGSFactorNonzeroProg w k dX dY Q).eval) := by
  let αs := (List.finRange n).map fun j ↦ (w j).1
  set M := n + k + dX + dY + 1; have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hnM : n ≤ M := by dsimp [M]; omega
  have hE : {α | α ∈ αs} = Set.range fun j ↦ (w j).1 := set_mem_map_finRange w
  have hpp := bivarPrimPartProg_spec Q dX dY hdXQ hdYQ; simp only [hQ0, ↓reduceIte] at hpp
  obtain ⟨hc_mon, hmul, hQ'_prim, _, hdeg_eq, hdX_le⟩ := hpp
  set Q' := (bivarPrimPartProg Q dX dY).eval.2
  have hdXQ' : degX Q' ≤ dX := hdX_le.trans hdXQ
  have hdYQ' : Q'.natDegree ≤ dY := hdeg_eq ▸ hdYQ
  have huse_ev := eval_bivarIsUselessProg Q' αs dX dY hdXQ' hdYQ'
  have hpp4 : (bivarPrimPartProg Q dX dY).cost ≤ 490 * M ^ 4 :=
    (cost_bivarPrimPartProg Q dX dY hdXQ).trans (by
      rw [mul_assoc 490]; exact Nat.mul_le_mul_left 490 ((Nat.mul_le_mul (by dsimp [M]; omega)
        (Nat.pow_le_pow_left (by dsimp [M]; omega) 3)).trans_eq (pow_succ' M 3).symm))
  have huse4 : (bivarIsUselessProg Q' αs dX dY).cost ≤ 3 * M ^ 4 :=
    (cost_bivarIsUselessProg Q' αs dX dY).trans (by
      rw [show αs.length = n by simp [αs]]
      have h23 : 2 * (dX + 1) * (dY + 1) + dY + 1 ≤ 3 * M ^ 3 :=
        (by nlinarith only [show dX + 1 ≤ M by dsimp [M]; omega,
          show dY + 1 ≤ M by dsimp [M]; omega, hM1] : _ ≤ 3 * M ^ 2).trans
          (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right hM1 (by decide : 2 ≤ 3)))
      exact (Nat.mul_le_mul hnM h23).trans_eq (by ring : M * (3 * M ^ 3) = 3 * M ^ 4))
  have hQ'_eval0 : ∀ f : F[X], Q.eval f = 0 → Q'.eval f = 0 := fun f hQf ↦ by
    rw [← hmul, Polynomial.eval_mul, Polynomial.eval_C] at hQf
    exact (mul_eq_zero.mp hQf).resolve_left hc_mon.ne_zero
  by_cases huse : IsUseless Q' (Set.range fun j ↦ (w j).1)
  · have hdec := @decide_eq_true _ (Classical.propDecidable _) (hE ▸ huse)
    rw [detGSFactorNonzeroProg, FieldProg.cost_bind, FieldProg.cost_bind, FieldProg.eval_bind,
      FieldProg.eval_bind, huse_ev, hdec]
    simp only [↓reduceIte, FieldProg.cost_pure, FieldProg.eval_pure, add_zero]
    exact ⟨nz_cost_combine hM1 hpp4 huse4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _),
      List.nodup_nil, fun _ h ↦ by simp at h, fun _ _ f _ _ hQf ↦
      absurd (Polynomial.dvd_iff_isRoot.mpr (hQ'_eval0 f hQf))
        (not_Y_sub_C_dvd_of_isUseless huse f)⟩
  · have hQ'_1le := one_le_natDegree_primPart hn hQ'_prim huse
    have hinit := (isValidGSState_singleton_primPart w hmul hQ'_prim hQ'_1le huse hdXQ' hdYQ').1
    have hfuel : 2 * gsPotential ([Q'] ++ []) + ([Q'] : List F[X][Y]).length ≤ 2 * dY + 1 := by
      rw [List.append_nil, gsPotential_cons, gsPotential_nil, List.length_singleton]; omega
    obtain ⟨hS_val, hS_stab, hS_len, hS_surv, hloop_c⟩ :=
      gsRefineLoopProg_spec w αs dX dY (Q₀ := Q') rfl (2 * dY + 1) [Q'] []
        (by rw [List.append_nil]; exact hinit) (fun _ h ↦ by simp at h) hfuel
    set S := (gsRefineLoopProg w αs dX dY (2 * dY + 1) [Q'] []).eval
    have hS_len' : S.length ≤ M := by
      rw [List.cons_append, List.nil_append, List.length_singleton, gsPotential_cons,
        gsPotential_nil] at hS_len; dsimp [M]; omega
    obtain ⟨hraw_deg, hraw_len, hraw_comp, hext_c⟩ := extractFromStableListProg_spec w k dX dY S
      fun g hg ↦ ⟨(isValidGSState_iff.mp hS_val g hg).2.2.2.2.1,
        (isValidGSState_iff.mp hS_val g hg).2.2.2.2.2⟩
    set raw := (extractFromStableListProg w k dX dY S).eval
    obtain ⟨hnd, hmem, hfilt_c⟩ := filterThreshCandidatesProg_spec w k
      (Nat.sqrt ((k - 1) * n) + 1) raw (fun h hh ↦ natDegree_le_of_mem_degreeLT (hraw_deg h hh))
    have hdec := @decide_eq_false _ (Classical.propDecidable _) (hE ▸ huse)
    have hext4 : (extractFromStableListProg w k dX dY S).cost ≤ 10 * M ^ 4 :=
      hext_c.trans ((Nat.mul_le_mul hS_len' (by
        nlinarith only [hnM, Nat.pow_le_pow_left (by dsimp [M]; omega : max dX dY + 1 ≤ M) 2,
          Nat.pow_le_pow_left (by dsimp [M]; omega : n + k + 1 ≤ M) 3,
          Nat.one_le_pow 2 M hM1] : _ ≤ 10 * M ^ 3)).trans_eq (by ring))
    have hfilt4 : (filterThreshCandidatesProg w k (Nat.sqrt ((k - 1) * n) + 1) raw).cost ≤
        6 * M ^ 4 := by
      have hraw_M := hraw_len.trans hS_len'
      exact hfilt_c.trans ((Nat.add_le_add
        ((Nat.mul_le_mul hraw_M (Nat.mul_le_mul hnM (by dsimp [M]; omega :
          2 * k + 4 ≤ 4 * M))).trans_eq (by ring : _ = 4 * M ^ 3))
        ((Nat.mul_le_mul (Nat.pow_le_pow_left hraw_M 2) (by dsimp [M]; omega :
          2 * (k + 1) ≤ 2 * M)).trans_eq (by ring : _ = 2 * M ^ 3))).trans
        (add_mul_coeff.trans_le (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right hM1 (by decide)))))
    have hloop_le := hloop_c.trans (mul_two_ten44_le (show 2 * dY + 1 ≤ 2 * M by dsimp [M]; omega)
      (show n + dX + dY + 1 ≤ M by dsimp [M]; omega))
    rw [detGSFactorNonzeroProg, FieldProg.cost_bind, FieldProg.cost_bind, FieldProg.eval_bind,
      FieldProg.eval_bind, huse_ev, hdec]
    simp only [Bool.false_eq_true, ↓reduceIte, FieldProg.cost_bind, FieldProg.eval_bind]
    refine ⟨nz_cost_combine hM1 hpp4 huse4 hloop_le hext4 hfilt4, hnd, fun f hf ↦ ?_,
      fun hα hk2 f hf_deg hag hQf ↦ ?_⟩
    · obtain ⟨hf_raw, hag⟩ := (hmem f).mp hf
      exact ⟨hraw_deg f hf_raw, agree_gt_gs_sqrt_iff.mpr hag⟩
    · obtain ⟨hk_ag, hsqrt_ag⟩ := k_le_agree_of_gt_gs_sqrt hk2 (wordAgreement_le w f) hag
      obtain ⟨g, hgS, hdvd_g⟩ := hS_surv f ⟨Q', List.mem_singleton_self Q',
        Polynomial.dvd_iff_isRoot.mpr (hQ'_eval0 f hQf)⟩
      exact (hmem f).mpr ⟨hraw_comp hα f hf_deg hk_ag
        ⟨g, hgS, zeros_match_agreements_of_isValidGSState hS_val hS_stab hgS hdvd_g⟩, hsqrt_ag⟩

/-- Deterministic Guruswami--Sudan bivariate factorization. -/
noncomputable def detGSFactorProg {F : Type u} [Field F] {n : ℕ} (w : Fin n → F × F)
    (k dX dY : ℕ) (Q : F[X][Y]) : FieldProg F (List F[X]) :=
  if n = 0 then .pure []
  else if k = 0 then filterThreshCandidatesProg w 0 1 [0]
  else if k = 1 then
    filterThreshCandidatesProg w 1 1 ((List.finRange n).map fun j ↦ C (w j).2)
  else
    (bivarIsZeroProg Q dX dY).bind fun qZero ↦
      if !qZero then detGSFactorNonzeroProg w k dX dY Q
      else if k < n then
        (gsInterpolateProg w k).bind fun Q' ↦
          detGSFactorNonzeroProg w k (gsDeg n k) (n * (Nat.sqrt ((k - 1) * n) + 1)) Q'
      else if k = n then
        (interpolateSubwordProg ((List.finRange n).map w) k).bind fun
          | some f => filterThreshCandidatesProg w k (Nat.sqrt ((k - 1) * n) + 1) [f]
          | none => .pure []
      else .pure []

private lemma agree_all_of_gt_gs_sqrt_eq {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    {w : Fin k → F × F} {f : F[X]}
    (hag : (((k : ℝ) - 1) * (k : ℝ)).sqrt < (wordAgreement w f : ℝ)) :
    ∀ p ∈ (List.finRange k).map w, f.eval p.1 = p.2 := by
  have hag_n := agree_gt_gs_sqrt_iff.mp hag
  have hsqrt : k - 1 ≤ Nat.sqrt ((k - 1) * k) := Nat.le_sqrt.mpr (Nat.mul_le_mul_left _ (by omega))
  have hle := wordAgreement_le w f
  have huniv := Finset.eq_univ_of_card (wordAgreeSet w f)
    (by rw [Fintype.card_fin, ← wordAgreement_def]; omega)
  intro p hp; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  exact mem_wordAgreeSet.mp (huniv ▸ Finset.mem_univ j)

/-- Correctness and duplicate-freeness of `detGSFactorProg`. -/
theorem detGSFactorProg_spec {F : Type u} [Field F] [DecidableEq F] {n k dX dY : ℕ}
    {w : Fin n → F × F} (hα : Function.Injective fun j ↦ (w j).1) {Q : F[X][Y]}
    (hdXQ : degX Q ≤ dX) (hdYQ : Q.natDegree ≤ dY)
    (hQ_roots : ∀ f : F[X], f ∈ Polynomial.degreeLT F k →
      (((k : ℝ) - 1) * (n : ℝ)).sqrt < (wordAgreement w f : ℝ) → Q.eval f = 0) :
    ((detGSFactorProg w k dX dY Q).eval).Nodup ∧
      (∀ f : F[X], f ∈ (detGSFactorProg w k dX dY Q).eval ↔
        f ∈ Polynomial.degreeLT F k ∧
          (((k : ℝ) - 1) * (n : ℝ)).sqrt < (wordAgreement w f : ℝ)) := by
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨by simp [detGSFactorProg], fun f ↦ ⟨by simp [detGSFactorProg], fun ⟨_, hag⟩ ↦
      by have := wordAgreement_le w f; have := agree_gt_gs_sqrt_iff.mp hag; omega⟩⟩
  · have hn1 : 1 ≤ n := by omega
    by_cases hk0 : k = 0
    · subst hk0; obtain ⟨hnd, hmem, _⟩ := filterThreshCandidatesProg_spec w 0 1 [0]
        (fun f hf ↦ by rw [List.mem_singleton.mp hf]; simp)
      rw [detGSFactorProg]; simp only [hn0, ↓reduceIte]
      refine ⟨hnd, fun f ↦ (hmem f).trans ⟨fun ⟨hf0, hag⟩ ↦
        ⟨List.mem_singleton.mp hf0 ▸ (Polynomial.degreeLT F 0).zero_mem,
          agree_gt_gs_sqrt_iff.mpr (by simpa using hag)⟩, fun ⟨hf, hag⟩ ↦ ⟨?_,
          by simpa using agree_gt_gs_sqrt_iff.mp hag⟩⟩⟩
      simp only [List.mem_singleton]; by_contra hne; have hlt := Polynomial.mem_degreeLT.mp hf
      rw [Polynomial.degree_eq_natDegree hne] at hlt; simp at hlt
    · by_cases hk1 : k = 1
      · subst hk1; obtain ⟨hnd, hmem, _⟩ := filterThreshCandidatesProg_spec w 1 1 _
          (fun f hf ↦ natDegree_le_of_mem_degreeLT (cands_deg1_mem_gs w hf))
        rw [detGSFactorProg]; simp only [hn0, Nat.one_ne_zero, ↓reduceIte]
        refine ⟨hnd, fun f ↦ (hmem f).trans ⟨fun ⟨hfc, hag⟩ ↦ ⟨cands_deg1_mem_gs w hfc,
          agree_gt_gs_sqrt_iff.mpr (by simpa using hag)⟩, fun ⟨hf, hag⟩ ↦ ⟨?_,
          by simpa using agree_gt_gs_sqrt_iff.mp hag⟩⟩⟩
        have hag1 : 1 ≤ wordAgreement w f := by simpa using agree_gt_gs_sqrt_iff.mp hag
        obtain ⟨j, hj⟩ := Finset.card_pos.mp
          (by rw [← wordAgreement_def]; omega : 0 < (wordAgreeSet w f).card)
        have hf0 : f.natDegree = 0 := by
          by_cases h0 : f = 0; · simp [h0]
          · have hlt := Polynomial.mem_degreeLT.mp hf
            rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt] at hlt; omega
        have hev := mem_wordAgreeSet.mp hj
        rw [Polynomial.eq_C_of_natDegree_eq_zero hf0, Polynomial.eval_C] at hev
        rw [Polynomial.eq_C_of_natDegree_eq_zero hf0, hev]
        exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      · have hk2 : 2 ≤ k := by omega
        have hiz := eval_bivarIsZeroProg Q dX dY hdXQ hdYQ
        rw [detGSFactorProg]; simp only [hn0, hk0, hk1, ↓reduceIte, FieldProg.eval_bind, hiz]
        by_cases hQ0 : Q = 0
        · subst hQ0; simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hkn : k < n
          · simp only [hkn, ↓reduceIte, FieldProg.eval_bind]
            have hgs := gsInterpolateProg_spec w hkn
            have hsum := detGSFactorNonzero_summary w k (gsDeg n k)
              (n * (Nat.sqrt ((k - 1) * n) + 1)) hn1 hgs.1 hgs.2.2.2.1 hgs.2.2.1
            exact ⟨hsum.2.1, fun f ↦ ⟨hsum.2.2.1 f, fun ⟨hf, hag⟩ ↦ hsum.2.2.2 hα hk2 f hf hag
              (eval_eq_zero_and_Y_sub_C_dvd_of_gs hα hf hag hgs.2.1 hgs.2.2.2.2).1⟩⟩
          · by_cases hkeq : k = n
            · subst hkeq; simp only [lt_irrefl, ↓reduceIte, FieldProg.eval_bind]
              have hinterp := interpolateSubwordProg_spec ((List.finRange k).map w) k
              cases hres : (interpolateSubwordProg ((List.finRange k).map w) k).eval with
              | none =>
                rw [hres] at hinterp; simp only [FieldProg.eval_pure]
                exact ⟨List.nodup_nil, fun f ↦ ⟨fun h ↦ by simp at h,
                  fun ⟨hf, hag⟩ ↦ absurd ⟨f, hf, agree_all_of_gt_gs_sqrt_eq hag⟩ hinterp⟩⟩
              | some g =>
                rw [hres] at hinterp
                obtain ⟨hnd, hmem, _⟩ := filterThreshCandidatesProg_spec w k
                  (Nat.sqrt ((k - 1) * k) + 1) [g] (fun h hh ↦
                    natDegree_le_of_mem_degreeLT (List.mem_singleton.mp hh ▸ hinterp.1))
                refine ⟨hnd, fun f ↦ (hmem f).trans ⟨fun ⟨hfg, hag⟩ ↦
                  ⟨List.mem_singleton.mp hfg ▸ hinterp.1, agree_gt_gs_sqrt_iff.mpr hag⟩,
                  fun ⟨hf, hag⟩ ↦ ?_⟩⟩
                have hcard : k ≤ (((List.finRange k).map w).map Prod.fst).toFinset.card := by
                  rw [List.map_map, show Prod.fst ∘ w = fun j ↦ (w j).1 from rfl,
                    List.toFinset_card_of_nodup ((List.nodup_finRange k).map hα),
                    List.length_map, List.length_finRange]
                have huniq := interpolateSubwordProg_eq_some_of_unique ((List.finRange k).map w)
                  k f hf (agree_all_of_gt_gs_sqrt_eq hag) hcard; rw [hres] at huniq
                exact ⟨List.mem_singleton.mpr (Option.some.inj huniq).symm,
                  agree_gt_gs_sqrt_iff.mp hag⟩
            · simp only [hkn, hkeq, ↓reduceIte, FieldProg.eval_pure]
              exact ⟨List.nodup_nil, fun f ↦ ⟨fun h ↦ by simp at h, fun ⟨_, hag⟩ ↦ by
                have hle := wordAgreement_le w f
                have := (k_le_agree_of_gt_gs_sqrt hk2 hle hag).1; omega⟩⟩
        · simp only [hQ0, decide_false, Bool.not_false, ↓reduceIte]
          have hsum := detGSFactorNonzero_summary w k dX dY hn1 hQ0 hdXQ hdYQ
          exact ⟨hsum.2.1, fun f ↦ ⟨hsum.2.2.1 f,
            fun ⟨hf, hag⟩ ↦ hsum.2.2.2 hα hk2 f hf hag (hQ_roots f hf hag)⟩⟩

private lemma gsDeg_add_dY_le_cube {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    n + k + gsDeg n k + n * (Nat.sqrt ((k - 1) * n) + 1) + 1 ≤ (n + k + 1) ^ 3 := by
  have hs_le : Nat.sqrt ((k - 1) * n) + 1 ≤ n :=
    Nat.sqrt_lt'.mpr (by zify [show 1 ≤ k by omega, show 2 ≤ n by omega]; nlinarith)
  have hm_eq : gsMult n k = (k - 1) * n := by
    rw [gsMult_def]; exact max_eq_right (Nat.mul_pos (by omega) (by omega))
  have hdeg_le : gsDeg n k ≤ (n - 2) * n * n := by
    rw [gsDeg_def]; exact (Nat.sub_le _ 1).trans
      (Nat.mul_le_mul (hm_eq ▸ Nat.mul_le_mul_right n (by omega)) hs_le)
  have hdY_le : n * (Nat.sqrt ((k - 1) * n) + 1) ≤ n * n := Nat.mul_le_mul_left n hs_le
  have hnk_le : n + k + 1 ≤ n * n := by nlinarith
  have : (n - 2) * n * n + n * n + n * n = n ^ 3 := by zify [show 2 ≤ n by omega]; ring
  exact (by omega : _ ≤ n ^ 3).trans (Nat.pow_le_pow_left (by omega) 3)

private lemma cost_gsInterp_nz_le {F : Type u} [Field F] [DecidableEq F] {n k : ℕ}
    (w : Fin n → F × F) (hk2 : 2 ≤ k) (hkn : k < n) {N : ℕ} (hN : n + k + 1 ≤ N) :
    n + k + gsDeg n k + n * (Nat.sqrt ((k - 1) * n) + 1) + 1 ≤ N ^ 3 ∧
      (gsInterpolateProg w k).cost ≤ 1160 * N ^ 243 ∧
      (detGSFactorNonzeroProg w k (gsDeg n k) (n * (Nat.sqrt ((k - 1) * n) + 1))
        (gsInterpolateProg w k).eval).cost ≤ 5 * 10 ^ 44 * N ^ 243 := by
  have hN1 : 1 ≤ N := by omega
  have hgs := gsInterpolateProg_spec w hkn
  have hcube := (gsDeg_add_dY_le_cube hk2 hkn).trans (Nat.pow_le_pow_left hN 3)
  have hgs_le := (cost_gsInterpolateProg w hkn).trans (Nat.mul_le_mul_left 1160
    ((Nat.pow_le_pow_left (by omega : n + 1 ≤ N) 16).trans
      (Nat.pow_le_pow_right hN1 (by decide : 16 ≤ 243))))
  have hnz_le := (detGSFactorNonzero_summary w k (gsDeg n k) (n * (Nat.sqrt ((k - 1) * n) + 1))
    (by omega) hgs.1 hgs.2.2.2.1 hgs.2.2.1).1.trans
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hcube 81).trans_eq (by rw [← pow_mul])))
  exact ⟨hcube, hgs_le, hnz_le⟩

private lemma cost_detGSFactorProg_le_k1 {F : Type u} [Field F] [DecidableEq F] {n k dX dY : ℕ}
    (w : Fin n → F × F) (Q : F[X][Y]) (hn1 : 1 ≤ n) (hk1 : k ≤ 1) :
    (detGSFactorProg w k dX dY Q).cost ≤ 10 * (n + k + 1) ^ 2 := by
  set N := n + k + 1; have hn0 : n ≠ 0 := by omega
  by_cases hk0 : k = 0
  · subst hk0; have hfc := (filterThreshCandidatesProg_spec w 0 1 [0]
      (fun f hf ↦ by rw [List.mem_singleton.mp hf]; simp)).2.2
    rw [detGSFactorProg]; simp only [hn0, ↓reduceIte]
    simp only [List.length_singleton, Nat.zero_add, mul_zero, one_mul, one_pow, mul_one] at hfc
    nlinarith only [hfc, hn1, Nat.pow_le_pow_left (by dsimp [N]; omega : n ≤ N) 2]
  · obtain rfl : k = 1 := by omega
    have hfc := (filterThreshCandidatesProg_spec w 1 1 _
      (fun f hf ↦ natDegree_le_of_mem_degreeLT (cands_deg1_mem_gs w hf))).2.2
    rw [detGSFactorProg]; simp only [hn0, Nat.one_ne_zero, ↓reduceIte]
    simp only [List.length_map, List.length_finRange] at hfc
    nlinarith only [hfc, Nat.pow_le_pow_left (by dsimp [N]; omega : n ≤ N) 2]

private lemma cost_detGSFactorProg_nz {F : Type u} [Field F] [DecidableEq F] {n k dX dY : ℕ}
    (w : Fin n → F × F) {Q : F[X][Y]} (hn1 : 1 ≤ n) (hk2 : 2 ≤ k) (hQ0 : Q ≠ 0)
    (hdXQ : degX Q ≤ dX) (hdYQ : Q.natDegree ≤ dY) :
    (detGSFactorProg w k dX dY Q).cost =
      (bivarIsZeroProg Q dX dY).cost + (detGSFactorNonzeroProg w k dX dY Q).cost := by
  rw [detGSFactorProg]
  simp only [show n ≠ 0 by omega, show k ≠ 0 by omega, show k ≠ 1 by omega, ↓reduceIte,
    FieldProg.cost_bind, eval_bivarIsZeroProg Q dX dY hdXQ hdYQ, hQ0, decide_false, Bool.not_false]

/-- Polynomial elementary-operation bound for `detGSFactorProg`. -/
theorem cost_detGSFactorProg {F : Type u} [Field F] [DecidableEq F] {n k dX dY : ℕ}
    (w : Fin n → F × F) {Q : F[X][Y]} (hdXQ : degX Q ≤ dX) (hdYQ : Q.natDegree ≤ dY) :
    (detGSFactorProg w k dX dY Q).cost ≤ 10 ^ 45 * (n + k + dX + dY + 1) ^ 243 := by
  set N := n + k + dX + dY + 1; have hN1 : 1 ≤ N := by dsimp [N]; omega
  by_cases hn0 : n = 0
  · simp [detGSFactorProg, hn0]
  · have hn1 : 1 ≤ n := by omega
    by_cases hk1 : k ≤ 1
    · exact ((cost_detGSFactorProg_le_k1 w Q (dX := dX) (dY := dY) hn1 hk1).trans
        (Nat.mul_le_mul_left 10 ((Nat.pow_le_pow_left (by dsimp [N]; omega) 2).trans
          (Nat.pow_le_pow_right hN1 (by decide : 2 ≤ 243))))).trans (Nat.mul_le_mul_right _
        (nat_le_pow_ten (m := 45) (by decide : 10 ≤ 10 ^ 1) (by decide : 1 ≤ 45)))
    · have hk2 : 2 ≤ k := by omega
      have hiz := eval_bivarIsZeroProg Q dX dY hdXQ hdYQ
      have hiz_le : (bivarIsZeroProg Q dX dY).cost ≤ N ^ 243 :=
        (cost_bivarIsZeroProg Q dX dY).trans ((Nat.mul_le_mul (by dsimp [N]; omega)
          (by dsimp [N]; omega)).trans ((sq N).symm.trans_le
            (Nat.pow_le_pow_right hN1 (by decide : 2 ≤ 243))))
      by_cases hQ0 : Q = 0
      · subst hQ0; rw [detGSFactorProg]
        simp only [hn0, show k ≠ 0 by omega, show k ≠ 1 by omega, ↓reduceIte, FieldProg.cost_bind,
          hiz, decide_true, Bool.not_true, Bool.false_eq_true]
        by_cases hkn : k < n
        · simp only [hkn, ↓reduceIte, FieldProg.cost_bind]
          obtain ⟨_, hgs_le, hnz_le⟩ := cost_gsInterp_nz_le w hk2 hkn (N := N) (by dsimp [N]; omega)
          exact add_le_ten45 ((Nat.add_le_add hiz_le hgs_le).trans_eq
            ((Nat.add_comm _ _).trans (Nat.succ_mul 1160 (N ^ 243)).symm)) hnz_le
            ((nat_le_pow_ten (m := 44) (by decide : 1161 ≤ 10 ^ 4) (by decide : 4 ≤ 44)).trans
              (Nat.le_mul_of_pos_left _ (by decide))) (le_of_eq (add_assoc _ _ _).symm)
        · by_cases hkeq : k = n
          · subst hkeq; simp only [lt_irrefl, ↓reduceIte, FieldProg.cost_bind]
            have hinterp := interpolateSubwordProg_spec ((List.finRange k).map w) k
            have hc_int : (interpolateSubwordProg ((List.finRange k).map w) k).cost ≤
                5 * N ^ 243 := (cost_interpolateSubwordProg _ k).trans (Nat.mul_le_mul_left 5
              ((Nat.pow_le_pow_left (by simp; dsimp [N]; omega) 3).trans
                (Nat.pow_le_pow_right hN1 (by decide : 3 ≤ 243))))
            let tail := match (interpolateSubwordProg ((List.finRange k).map w) k).eval with
              | some f => filterThreshCandidatesProg w k (Nat.sqrt ((k - 1) * k) + 1) [f]
              | none => FieldProg.pure []
            have hc_tail : tail.cost ≤ 10 * N ^ 243 := by
              dsimp only [tail]
              cases hres : (interpolateSubwordProg ((List.finRange k).map w) k).eval with
              | none => simp
              | some f =>
                rw [hres] at hinterp
                have hfc := (filterThreshCandidatesProg_spec w k (Nat.sqrt ((k - 1) * k) + 1) [f]
                  (fun h hh ↦ natDegree_le_of_mem_degreeLT
                    (List.mem_singleton.mp hh ▸ hinterp.1))).2.2
                simp only [List.length_singleton] at hfc
                exact (hfc.trans (by nlinarith only [(show k ≤ N by dsimp [N]; omega),
                  (show N ≤ N ^ 2 by nlinarith only [hN1]), hN1] : _ ≤ 10 * N ^ 2)).trans
                  (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right hN1 (by decide : 2 ≤ 243)))
            exact (by linarith only [hiz_le, hc_int, hc_tail] : _ ≤ 16 * N ^ 243).trans
              (Nat.mul_le_mul_right _
                (nat_le_pow_ten (m := 45) (by decide : 16 ≤ 10 ^ 2) (by decide : 2 ≤ 45)))
          · simp only [hkn, hkeq, ↓reduceIte, FieldProg.cost_pure, add_zero]
            exact hiz_le.trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide) 45))
      · rw [cost_detGSFactorProg_nz w hn1 hk2 hQ0 hdXQ hdYQ]
        exact add_le_ten45 (by simpa using hiz_le)
          ((detGSFactorNonzero_summary w k dX dY hn1 hQ0 hdXQ hdYQ).1.trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by decide : 81 ≤ 243))))
          ((nat_le_pow_ten (m := 44) (by decide : 1 ≤ 10 ^ 0) (by decide : 0 ≤ 44)).trans
            (Nat.le_mul_of_pos_left _ (by decide))) le_rfl

/-- Finite-field bit-complexity bound for `detGSFactorProg`. -/
theorem bitCost_detGSFactorProg {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {n k dX dY : ℕ} (w : Fin n → F × F) {Q : F[X][Y]} (hdXQ : degX Q ≤ dX)
    (hdYQ : Q.natDegree ≤ dY) :
    (detGSFactorProg w k dX dY Q).bitCost ≤
      2 * 10 ^ 45 * (n + k + dX + dY + 1) ^ 243 * (fieldBitLen F) ^ 2 :=
  bitCost_ten45_le _ (Nat.succ_pos _) (cost_detGSFactorProg w hdXQ hdYQ)

/-! ### 3. Full Deterministic Guruswami--Sudan Reed--Solomon Decoder -/

/-- Deterministic Guruswami--Sudan Reed--Solomon list decoder over an
arbitrary field `F`. -/
noncomputable def detGSDecodeProg {F : Type u} [Field F] {n : ℕ} (α r : Fin n → F) (k : ℕ) :
    FieldProg F (List F[X]) :=
  let w : Fin n → F × F := fun j ↦ (α j, r j)
  if k < n then
    (gsInterpolateProg w k).bind fun Q ↦
      detGSFactorProg w k (gsDeg n k) (n * (Nat.sqrt ((k - 1) * n) + 1)) Q
  else detGSFactorProg w k 0 0 0

/-- Correctness and duplicate-freeness of `detGSDecodeProg`. -/
theorem detGSDecodeProg_spec {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (r : Fin n → F) (k : ℕ) :
    ((detGSDecodeProg α r k).eval).Nodup ∧
      ∀ f : F[X], f ∈ (detGSDecodeProg α r k).eval ↔
        f ∈ Polynomial.degreeLT F k ∧
          (((k : ℝ) - 1) * (n : ℝ)).sqrt <
            ((Finset.univ.filter fun j : Fin n ↦ f.eval (α j) = r j).card : ℝ) := by
  let w : Fin n → F × F := fun j ↦ (α j, r j)
  suffices h : ((detGSDecodeProg α r k).eval).Nodup ∧
      ∀ f : F[X], f ∈ (detGSDecodeProg α r k).eval ↔ f ∈ Polynomial.degreeLT F k ∧
        (((k : ℝ) - 1) * (n : ℝ)).sqrt < (wordAgreement w f : ℝ) by
    simpa only [wordAgreement_def, wordAgreeSet_def, w] using h
  by_cases hkn : k < n
  · have hgs := gsInterpolateProg_spec w hkn
    rw [detGSDecodeProg]; simp only [hkn, ↓reduceIte, FieldProg.eval_bind]
    exact detGSFactorProg_spec hα hgs.2.2.2.1 hgs.2.2.1
      (fun f hf hag ↦ (eval_eq_zero_and_Y_sub_C_dvd_of_gs hα hf hag hgs.2.1 hgs.2.2.2.2).1)
  · rw [detGSDecodeProg]; simp only [hkn, ↓reduceIte]
    exact detGSFactorProg_spec hα (by simp) (by simp) (fun f _ _ ↦ Polynomial.eval_zero)

/-- Codeword formulation of `detGSDecodeProg_spec` against
`TauCeti.reedSolomonCode α k`. -/
theorem detGSDecodeProg_codewords {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (r : Fin n → F) (k : ℕ) :
    ∀ c : Fin n → F,
      (∃ f ∈ (detGSDecodeProg α r k).eval, c = fun j ↦ f.eval (α j)) ↔
        c ∈ (TauCeti.reedSolomonCode α k : Set (Fin n → F)) ∧
          (((k : ℝ) - 1) * (n : ℝ)).sqrt <
            ((Finset.univ.filter fun j : Fin n ↦ c j = r j).card : ℝ) := by
  intro c; have hspec := detGSDecodeProg_spec hα r k; constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨TauCeti.mem_reedSolomonCode.mpr ⟨f, ((hspec.2 f).mp hf).1, fun _ ↦ rfl⟩,
      ((hspec.2 f).mp hf).2⟩
  · rintro ⟨hc, hag⟩; obtain ⟨f, hf, hfc⟩ := TauCeti.mem_reedSolomonCode.mp hc
    exact ⟨f, (hspec.2 f).mpr ⟨hf, by simpa only [funext fun j ↦ (hfc j).symm] using hag⟩,
      funext fun j ↦ (hfc j).symm⟩

/-- Polynomial field-operation cost bound for `detGSDecodeProg`. -/
theorem cost_detGSDecodeProg {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (α r : Fin n → F) (k : ℕ) :
    (detGSDecodeProg α r k).cost ≤ 10 ^ 45 * (n + k + 1) ^ 243 := by
  let w : Fin n → F × F := fun j ↦ (α j, r j)
  set N := n + k + 1; have hN1 : 1 ≤ N := by dsimp [N]; omega
  by_cases hkn : k < n
  · have hgs := gsInterpolateProg_spec w hkn
    rw [detGSDecodeProg]; simp only [hkn, ↓reduceIte, FieldProg.cost_bind]
    by_cases hk2 : 2 ≤ k
    · obtain ⟨hcube, hgs_le, hnz_le⟩ :=
        cost_gsInterp_nz_le w hk2 hkn (N := N) (by dsimp [N]; omega)
      have hiz_le : (bivarIsZeroProg (gsInterpolateProg w k).eval (gsDeg n k)
          (n * (Nat.sqrt ((k - 1) * n) + 1))).cost ≤ N ^ 243 :=
        (cost_bivarIsZeroProg _ _ _).trans (((Nat.mul_le_mul (by omega : gsDeg n k + 1 ≤ N ^ 3)
          (by omega : n * (Nat.sqrt ((k - 1) * n) + 1) + 1 ≤ N ^ 3)).trans_eq
            (by ring : N ^ 3 * N ^ 3 = N ^ 6)).trans
          (Nat.pow_le_pow_right hN1 (by decide : 6 ≤ 243)))
      rw [cost_detGSFactorProg_nz w (by omega) hk2 hgs.1 hgs.2.2.2.1 hgs.2.2.1]
      exact add_le_ten45 ((Nat.add_le_add hgs_le hiz_le).trans_eq
        (Nat.succ_mul 1160 (N ^ 243)).symm) hnz_le ((nat_le_pow_ten (m := 44)
          (by decide : 1161 ≤ 10 ^ 4) (by decide : 4 ≤ 44)).trans
          (Nat.le_mul_of_pos_left _ (by decide))) (le_of_eq (add_assoc _ _ _).symm)
    · have hgs_le := (cost_gsInterpolateProg w hkn).trans (Nat.mul_le_mul_left 1160
        ((Nat.pow_le_pow_left (by dsimp [N]; omega) 16).trans
          (Nat.pow_le_pow_right hN1 (by decide : 16 ≤ 243))))
      have hfact_1 := (cost_detGSFactorProg_le_k1 w (gsInterpolateProg w k).eval
        (dX := gsDeg n k) (dY := n * (Nat.sqrt ((k - 1) * n) + 1)) (by omega)
        (by omega)).trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right hN1
          (by decide : 2 ≤ 243)))
      exact ((Nat.add_le_add hgs_le hfact_1).trans_eq (by rw [add_mul_coeff])).trans
        (Nat.mul_le_mul_right _
          (nat_le_pow_ten (m := 45) (by decide : 1170 ≤ 10 ^ 4) (by decide : 4 ≤ 45)))
  · rw [detGSDecodeProg]; simp only [hkn, ↓reduceIte]
    exact cost_detGSFactorProg (n := n) (k := k) (dX := 0) (dY := 0) w (Q := 0) (by simp) (by simp)

/-- Finite-field bit-complexity bound for `detGSDecodeProg`. -/
theorem bitCost_detGSDecodeProg {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (α r : Fin n → F) (k : ℕ) :
    (detGSDecodeProg α r k).bitCost ≤
      2 * 10 ^ 45 * (n + k + 1) ^ 243 * (fieldBitLen F) ^ 2 :=
  bitCost_ten45_le _ (Nat.succ_pos _) (cost_detGSDecodeProg α r k)

end Papers.arxiv_2511_05176
