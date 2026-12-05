module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import Papers.arxiv_2509_24024.Defs
public import Papers.arxiv_2509_24024.UHATCircuits

import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.MachineLearning.PACLearning.GrowthFunction
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2509_24024.UHATSymbolic

/-!
# Strict Separation `UHAT_PE ⊊ AC0` (Theorem 1, Part 2)

This module proves the strict separation of **Theorem 1** of `arXiv:2509.24024` (`main.tex:472`):

- `uhat_PE_ssubset_AC0` and `theorem1_uhat_ssubset_AC0`: there exists a language in
  `Cslib.Circuits.Boolean.AC0` not recognized by any UHAT with arbitrary position embeddings.

The proof combines Radon's linear-dependence VC-dimension bound with Sauer–Shelah
(`ncard_linearSignPatterns_le`), the symbolic degree-`(O(1), 2)` polynomial bound
`sym_stack_bound` from `Papers.arxiv_2509_24024.UHATSymbolic`, and diagonalization against
the `2^(n.choose 3)` monotone 3-DNF Boolean functions of depth `2` and size `≤ n^3 + 1`.
-/

public section

namespace Papers.arxiv_2509_24024

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Radon's linear-dependence VC-dimension bound + Sauer–Shelah -/

private theorem ncard_linearSignPatterns_le (D M : ℕ) (coeffs : Fin M → Fin D → ℝ) :
    (Set.range (fun φ : Fin D → ℝ =>
      (fun j : Fin M => decide (0 < ∑ r : Fin D, coeffs j r * φ r)))).ncard ≤
      (M + 1) ^ D := by
  let C : MachineLearning.PACLearning.ConceptClass (Fin M) Bool :=
    Set.range (fun φ : Fin D → ℝ =>
      fun j : Fin M => decide (0 < ∑ r : Fin D, coeffs j r * φ r))
  have hVC : ∀ W : Finset (Fin M),
      MachineLearning.PACLearning.SetShatters C (W : Set (Fin M)) → W.card ≤ D := by
    intro W hshat
    by_contra hgt
    push Not at hgt
    have hnotLI : ¬ LinearIndependent ℝ (fun j : W => coeffs j.1) := by
      intro hLI
      have hle := hLI.fintype_card_le_finrank
      simp only [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] at hle
      omega
    rw [Fintype.linearIndependent_iff] at hnotLI
    push Not at hnotLI
    obtain ⟨a, ha_sum, j₀, hj₀_ne⟩ := hnotLI
    obtain ⟨b, hb_sum, j₁, hj₁_pos⟩ : ∃ b : W → ℝ,
        (∑ j : W, b j • coeffs j.1 = 0) ∧ ∃ j₁ : W, 0 < b j₁ := by
      rcases lt_or_gt_of_ne hj₀_ne with hlt | hgt'
      · refine ⟨fun j => -a j, ?_, j₀, neg_pos.mpr hlt⟩
        simp only [neg_smul, Finset.sum_neg_distrib, ha_sum, neg_zero]
      · exact ⟨a, ha_sum, j₀, hgt'⟩
    let W' : Set (Fin M) := { x | ∃ hx : x ∈ W, 0 < b ⟨x, hx⟩ }
    have hW'sub : W' ⊆ (W : Set (Fin M)) := fun _ ⟨hx, _⟩ => hx
    obtain ⟨c, ⟨φ, rfl⟩, hc_eq⟩ := hshat W' hW'sub
    have hterm_nonneg : ∀ j : W, 0 ≤ b j * (∑ r : Fin D, coeffs j.1 r * φ r) := by
      intro j
      have hmem : j.1 ∈ (fun k : Fin M => decide (0 < ∑ r : Fin D, coeffs k r * φ r)) ⁻¹' {true} ∩
          (W : Set (Fin M)) ↔ 0 < b j := by
        rw [hc_eq]
        exact ⟨fun ⟨_, hb⟩ => hb, fun hb => ⟨j.2, hb⟩⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        decide_eq_true_eq, Finset.mem_coe, j.2, and_true] at hmem
      by_cases hbj : 0 < b j
      · exact mul_nonneg (le_of_lt hbj) (le_of_lt (hmem.mpr hbj))
      · have hle : ∑ r : Fin D, coeffs j.1 r * φ r ≤ 0 := not_lt.mp (fun hp => hbj (hmem.mp hp))
        exact mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hbj) hle
    have hterm_pos : 0 < b j₁ * (∑ r : Fin D, coeffs j₁.1 r * φ r) := by
      have hmem : j₁.1 ∈ (fun k : Fin M => decide (0 < ∑ r : Fin D, coeffs k r * φ r)) ⁻¹' {true} ∩
          (W : Set (Fin M)) := by
        rw [hc_eq]; exact ⟨j₁.2, hj₁_pos⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        decide_eq_true_eq] at hmem
      exact mul_pos hj₁_pos hmem.1
    have hsum_pos : 0 < ∑ j : W, b j * (∑ r : Fin D, coeffs j.1 r * φ r) :=
      Finset.sum_pos' (fun j _ => hterm_nonneg j) ⟨j₁, Finset.mem_univ j₁, hterm_pos⟩
    have hsum_zero : (∑ j : W, b j * (∑ r : Fin D, coeffs j.1 r * φ r)) = 0 := by
      calc ∑ j : W, b j * (∑ r : Fin D, coeffs j.1 r * φ r)
          = ∑ j : W, ∑ r : Fin D, (b j * coeffs j.1 r) * φ r := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ r : Fin D, (∑ j : W, b j * coeffs j.1 r) * φ r := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
        _ = ∑ r : Fin D, 0 * φ r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have hr := congrFun hb_sum r
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
            rw [hr]
        _ = 0 := by simp
    linarith
  have hrest : C = MachineLearning.PACLearning.restriction C (id : Fin M → Fin M) := by
    ext v
    simp only [MachineLearning.PACLearning.mem_restriction, id_eq]
    exact ⟨fun hv => ⟨v, hv, fun _ => rfl⟩,
      fun ⟨c, hc, hcv⟩ => by convert hc; exact (funext hcv).symm⟩
  rw [show Set.range (fun φ : Fin D → ℝ =>
      (fun j : Fin M => decide (0 < ∑ r : Fin D, coeffs j r * φ r))) = C from rfl, hrest]
  exact le_trans (MachineLearning.PACLearning.ncard_restriction_le_growthFunction C id)
    (MachineLearning.PACLearning.growthFunction_le_add_one_pow hVC M)

/-! ### Counting Boolean functions realizable by a fixed UHAT skeleton -/

private def realizedBySkel (σ : TransSkel) (n : ℕ) : Set (BitString n → Bool) := by
  classical
  exact { f | ∃ (T : Transformer Bool σ.d σ.s), T.layers.skel = σ.stack ∧
      ∀ x : BitString n, f x = decide (List.ofFn x ∈ T.accepts uhaLeft) }

private theorem ncard_realizedBySkel_le (σ : TransSkel) :
    ∃ (C E D₀ : ℕ), ∀ n : ℕ,
      (realizedBySkel σ n).ncard ≤ (2 * C * (n + 1) ^ E + 1) ^ (D₀ * (n + 1) ^ 2) := by
  classical
  rcases σ with ⟨d, s, stack⟩
  let σ : TransSkel := ⟨d, s, stack⟩
  obtain ⟨D, C_br, E_br, C_tst, E_tst, hsym⟩ := sym_stack_bound stack
  let W := σ.weightCount
  let D_final := max (2 * D) (D + 1)
  let C_tot := C_tst + C_br
  let E_tot := max E_tst E_br
  let D₀ := (W + 1) ^ D_final * (σ.d + 1) ^ 2
  refine ⟨C_tot, E_tot, D₀, fun n => ?_⟩
  let P := (n + 1) * σ.d
  let off_tok : Option Bool → Fin d → Fin W := fun tok c =>
    match tok with
    | some true => Fin.castAdd (stack.weightCount + s) (Fin.castAdd (d + d) c)
    | some false =>
        Fin.castAdd (stack.weightCount + s) (Fin.natAdd d (Fin.castAdd d c))
    | none => Fin.castAdd (stack.weightCount + s) (Fin.natAdd d (Fin.natAdd d c))
  let off_st : Fin stack.weightCount → Fin W := fun k =>
    Fin.natAdd (d + (d + d)) (Fin.castAdd s k)
  let off_acc : Fin s → Fin W := fun c =>
    Fin.natAdd (d + (d + d)) (Fin.natAdd stack.weightCount c)
  obtain ⟨cands, tst, hbr, htst, hspec⟩ := hsym n W off_tok off_st
  let accTests : List (ScorePoly W P D_final) :=
    (cands (Fin.last n)).map fun u =>
      scorePolyLift (by omega : D + 1 ≤ D_final)
        (vecPolyToScore (∑ c : Fin σ.s, vecPolyMulWeight (off_acc c) (u c)))
  let allTests : List (ScorePoly W P D_final) :=
    tst.map (scorePolyLift (by omega : 2 * D ≤ D_final)) ++ accTests
  let pmTests : List (ScorePoly W P D_final) := allTests ++ allTests.map (fun q => -q)
  let M := pmTests.length
  have hM_le : M ≤ 2 * C_tot * (n + 1) ^ E_tot := by
    have hall : allTests.length ≤ C_tot * (n + 1) ^ E_tot := by
      simp only [allTests, accTests, List.length_append, List.length_map]
      have h1 : tst.length ≤ C_tst * (n + 1) ^ E_tot :=
        le_trans htst
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)))
      have h2 : (cands (Fin.last n)).length ≤ C_br * (n + 1) ^ E_tot :=
        le_trans (hbr (Fin.last n))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)))
      have h3 : C_tst * (n + 1) ^ E_tot + C_br * (n + 1) ^ E_tot = C_tot * (n + 1) ^ E_tot := by
        dsimp [C_tot]; ring
      omega
    have hM_eq : M = 2 * allTests.length := by
      simp only [M, pmTests, List.length_append, List.length_map]; omega
    calc M = 2 * allTests.length := hM_eq
      _ ≤ 2 * (C_tot * (n + 1) ^ E_tot) := Nat.mul_le_mul_left 2 hall
      _ = 2 * C_tot * (n + 1) ^ E_tot := by ring
  let Dim := Fintype.card (ScoreMonom W P D_final)
  have hDim_le : Dim ≤ D₀ * (n + 1) ^ 2 := by
    have hcard : Dim = (W + 1) ^ D_final * ((P + 1) * (P + 1)) := by
      simp [Dim, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    have hP : P + 1 ≤ (σ.d + 1) * (n + 1) := by dsimp [P]; nlinarith
    have hP2 : (P + 1) * (P + 1) ≤ (σ.d + 1) ^ 2 * (n + 1) ^ 2 := by
      calc (P + 1) * (P + 1) ≤ ((σ.d + 1) * (n + 1)) * ((σ.d + 1) * (n + 1)) :=
            Nat.mul_le_mul hP hP
        _ = (σ.d + 1) ^ 2 * (n + 1) ^ 2 := by ring
    calc Dim = (W + 1) ^ D_final * ((P + 1) * (P + 1)) := hcard
      _ ≤ (W + 1) ^ D_final * ((σ.d + 1) ^ 2 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ hP2
      _ = D₀ * (n + 1) ^ 2 := by dsimp [D₀]; ring
  let eMon : ScoreMonom W P D_final ≃ Fin Dim := Fintype.equivFin _
  let coeffs : Fin M → Fin Dim → ℝ := fun j r => pmTests[j] (eMon.symm r)
  let phiOf (w : Fin W → ℝ) (p : Fin P → ℝ) : Fin Dim → ℝ :=
    fun r => evalScoreMonom w p (eMon.symm r)
  let signVec (w : Fin W → ℝ) (p : Fin P → ℝ) : Fin M → Bool :=
    fun j => decide (0 < ∑ r : Fin Dim, coeffs j r * phiOf w p r)
  have hsign_eq : ∀ (w : Fin W → ℝ) (p : Fin P → ℝ) (j : Fin M),
      signVec w p j = decide (0 < evalScorePoly w p pmTests[j]) := by
    intro w p j
    simp only [signVec, coeffs, phiOf, evalScorePoly_eq_sum]
    congr 1
    rw [← Equiv.sum_comp eMon.symm]
  let castW {T : Transformer Bool d s} (hT : T.layers.skel = stack) :
      Fin W ≃ Fin T.skel.weightCount :=
    finCongr (by cases hT; rfl)
  have hread : ∀ (T : Transformer Bool d s) (hT : T.layers.skel = stack),
      let w : Fin W → ℝ := fun k => T.extractWeights (castW hT k)
      (∀ tok c, w (off_tok tok c) = T.tokenEm tok c) ∧
      (∀ k, w (off_st k) = T.layers.extractWeights (hT ▸ k)) ∧
      (∀ c, w (off_acc c) = T.acceptVec c) := by
    intro T hT
    cases hT
    have hcid : ∀ x : Fin W, castW (T := T) rfl x = x := fun x => Fin.ext rfl
    refine ⟨fun tok c => ?_, fun k => ?_, fun c => ?_⟩
    · dsimp only
      rw [hcid]
      cases tok with
      | none =>
        simp only [off_tok, Transformer.extractWeights_eq,
          PiecewiseLinear.appendVec_castAdd, PiecewiseLinear.appendVec_natAdd]
      | some b =>
        cases b
        · simp only [off_tok, Transformer.extractWeights_eq,
            PiecewiseLinear.appendVec_castAdd, PiecewiseLinear.appendVec_natAdd]
        · simp only [off_tok, Transformer.extractWeights_eq,
            PiecewiseLinear.appendVec_castAdd]
    · dsimp only
      rw [hcid]
      simp only [off_st, Transformer.extractWeights_eq,
        PiecewiseLinear.appendVec_castAdd, PiecewiseLinear.appendVec_natAdd]
    · dsimp only
      rw [hcid]
      simp only [off_acc, Transformer.extractWeights_eq,
        PiecewiseLinear.appendVec_natAdd]
  have hdet : ∀ (T₁ T₂ : Transformer Bool d s)
      (h₁ : T₁.layers.skel = stack) (h₂ : T₂.layers.skel = stack),
      let w₁ : Fin W → ℝ := fun k => T₁.extractWeights (castW h₁ k)
      let w₂ : Fin W → ℝ := fun k => T₂.extractWeights (castW h₂ k)
      signVec w₁ (T₁.extractPE n) = signVec w₂ (T₂.extractPE n) →
      (fun x : BitString n => decide (List.ofFn x ∈ T₁.accepts uhaLeft)) =
        (fun x : BitString n => decide (List.ofFn x ∈ T₂.accepts uhaLeft)) := by
    intro T₁ T₂ h₁ h₂ w₁ w₂ hsame
    have hss_all : SameSigns allTests w₁ w₂ (T₁.extractPE n) (T₂.extractPE n) := by
      intro q hq
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      have hpos_j : signVec w₁ (T₁.extractPE n) ⟨k, by simp [M, pmTests]; omega⟩ =
          signVec w₂ (T₂.extractPE n) ⟨k, by simp [M, pmTests]; omega⟩ := congrFun hsame _
      have hneg_j : signVec w₁ (T₁.extractPE n)
            ⟨allTests.length + k, by simp [M, pmTests]; omega⟩ =
          signVec w₂ (T₂.extractPE n)
            ⟨allTests.length + k, by simp [M, pmTests]; omega⟩ := congrFun hsame _
      rw [hsign_eq, hsign_eq] at hpos_j hneg_j
      have hget1 : pmTests[(⟨k, by simp [M, pmTests]; omega⟩ : Fin M)] = allTests[k]'hk := by
        simp [pmTests, List.getElem_append_left hk]
      have hget2 : pmTests[(⟨allTests.length + k, by simp [M, pmTests]; omega⟩ : Fin M)] =
          -allTests[k]'hk := by
        simp [pmTests, List.getElem_append_right (Nat.le_add_right _ _)]
      rw [hget1] at hpos_j
      rw [hget2] at hneg_j
      exact ⟨decide_eq_decide.mp hpos_j, decide_eq_decide.mp hneg_j⟩
    have hss_tst : SameSigns tst w₁ w₂ (T₁.extractPE n) (T₂.extractPE n) := by
      intro q hq
      have := hss_all (scorePolyLift (by omega) q)
        (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
      simpa [evalScorePoly_lift, evalScorePoly_neg] using this
    obtain ⟨htok₁, hws₁, hacc₁⟩ := hread T₁ h₁
    obtain ⟨htok₂, hws₂, hacc₂⟩ := hread T₂ h₂
    funext x
    obtain ⟨u, hu_mem, hu₁, hu₂⟩ := hspec T₁ T₂ h₁ h₂ w₁ w₂ htok₁ htok₂ hws₁ hws₂ hss_tst x
      (Fin.last n)
    have hq_acc : scorePolyLift (by omega : D + 1 ≤ D_final)
        (vecPolyToScore (∑ c : Fin σ.s, vecPolyMulWeight (off_acc c) (u c))) ∈ allTests :=
      List.mem_append_right _ (List.mem_map.mpr ⟨u, hu_mem, rfl⟩)
    have hacc_iff := (hss_all _ hq_acc).1
    simp only [evalScorePoly_lift, evalScorePoly_vecPolyToScore, evalVecPoly_sum,
      evalVecPoly_mulWeight] at hacc_iff
    simp only [w₁, w₂, hacc₁, hacc₂] at hacc_iff
    have hfin : Fin.cast (congrArg (· + 1) (List.length_ofFn (f := x)))
        (Fin.last (List.ofFn x).length) = Fin.last n := Fin.ext (by simp)
    have hev₁ : dot T₁.acceptVec (T₁.eval uhaLeft (List.ofFn x) (Fin.last (List.ofFn x).length)) =
        ∑ c : Fin σ.s, T₁.acceptVec c * evalVecPoly w₁ (T₁.extractPE n) (u c) := by
      simp only [dot_eq_sum, Transformer.eval_eq_layers,
        eval_stack_cast_eq (List.length_ofFn (f := x)) uhaLeft T₁.layers _ _
          (fun i => congrFun (inputSeq_ofFn_eq T₁ x) i) (Fin.last _), hfin, hu₁]
      rfl
    have hev₂ : dot T₂.acceptVec (T₂.eval uhaLeft (List.ofFn x) (Fin.last (List.ofFn x).length)) =
        ∑ c : Fin σ.s, T₂.acceptVec c * evalVecPoly w₂ (T₂.extractPE n) (u c) := by
      simp only [dot_eq_sum, Transformer.eval_eq_layers,
        eval_stack_cast_eq (List.length_ofFn (f := x)) uhaLeft T₂.layers _ _
          (fun i => congrFun (inputSeq_ofFn_eq T₂ x) i) (Fin.last _), hfin, hu₂]
      rfl
    apply decide_eq_decide.mpr
    change 0 < dot T₁.acceptVec (T₁.eval uhaLeft (List.ofFn x) (Fin.last (List.ofFn x).length)) ↔
      0 < dot T₂.acceptVec (T₂.eval uhaLeft (List.ofFn x) (Fin.last (List.ofFn x).length))
    rw [hev₁, hev₂]
    exact hacc_iff
  let S_sign : Set (Fin M → Bool) :=
    Set.range (fun φ : Fin Dim → ℝ => fun j : Fin M => decide (0 < ∑ r : Fin Dim, coeffs j r * φ r))
  have hS_fin : S_sign.Finite := Set.toFinite S_sign
  have hcard_le : (realizedBySkel σ n).ncard ≤ S_sign.ncard := by
    let pick : realizedBySkel σ n → S_sign := fun f =>
      let T := f.2.choose
      let hT : T.layers.skel = stack := f.2.choose_spec.1
      let w : Fin W → ℝ := fun k => T.extractWeights (castW hT k)
      ⟨signVec w (T.extractPE n), ⟨phiOf w (T.extractPE n), rfl⟩⟩
    have hpick_inj : Function.Injective pick := by
      intro f₁ f₂ hpeq
      have hsame : signVec
          (fun k => f₁.2.choose.extractWeights (castW f₁.2.choose_spec.1 k))
          (f₁.2.choose.extractPE n) =
          signVec
          (fun k => f₂.2.choose.extractWeights (castW f₂.2.choose_spec.1 k))
          (f₂.2.choose.extractPE n) := congrArg Subtype.val hpeq
      have heq := hdet f₁.2.choose f₂.2.choose f₁.2.choose_spec.1 f₂.2.choose_spec.1 hsame
      apply Subtype.ext
      funext x
      rw [f₁.2.choose_spec.2 x, f₂.2.choose_spec.2 x]
      exact congrFun heq x
    have hR_fin : (realizedBySkel σ n).Finite := Set.toFinite _
    have := hR_fin.fintype
    have := hS_fin.fintype
    have h1 := Fintype.card_le_of_injective pick hpick_inj
    rw [Set.ncard_eq_toFinset_card' (realizedBySkel σ n), Set.ncard_eq_toFinset_card' S_sign]
    simpa [Set.toFinset_card] using h1
  calc (realizedBySkel σ n).ncard
      ≤ S_sign.ncard := hcard_le
    _ ≤ (M + 1) ^ Dim := ncard_linearSignPatterns_le Dim M coeffs
    _ ≤ (2 * C_tot * (n + 1) ^ E_tot + 1) ^ Dim := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2 * C_tot * (n + 1) ^ E_tot + 1) ^ (D₀ * (n + 1) ^ 2) :=
        Nat.pow_le_pow_right (by omega) hDim_le

/-! ### Monotone 3-DNF diagonalization and strict containment `UHAT_PE ⊊ AC0` -/

private abbrev Triple (n : ℕ) := { s : Finset (Fin n) // s.card = 3 }

private def monotone3DNF {n : ℕ} (ℱ : Finset (Triple n)) (x : BitString n) : Bool :=
  decide (∃ s ∈ ℱ, ∀ i ∈ s.1, x i = true)

private theorem monotone3DNF_injective (n : ℕ) :
    Function.Injective (monotone3DNF (n := n)) := by
  intro ℱ₁ ℱ₂ h
  ext s
  let x_s : BitString n := fun i => decide (i ∈ s.1)
  have hx := congrFun h x_s
  simp only [monotone3DNF, decide_eq_decide] at hx
  have hiff : ∀ ℱ : Finset (Triple n), (∃ t ∈ ℱ, ∀ i ∈ t.1, x_s i = true) ↔ s ∈ ℱ := by
    intro ℱ
    constructor
    · rintro ⟨t, ht, hsub⟩
      have hts : t.1 ⊆ s.1 := fun i hi => of_decide_eq_true (hsub i hi)
      have heq : t.1 = s.1 := Finset.eq_of_subset_of_card_le hts (by rw [t.2, s.2])
      have : t = s := Subtype.ext heq
      rwa [← this]
    · intro hs
      exact ⟨s, hs, fun i hi => decide_eq_true hi⟩
  rwa [hiff ℱ₁, hiff ℱ₂] at hx

private noncomputable def monotone3DNFCircuit {n : ℕ} (ℱ : Finset (Triple n)) :
    Circuit Unbounded.signature n 1 :=
  let terms := ℱ.toList
  let termCircuits : Fin terms.length → Circuit Unbounded.signature n 1 := fun k =>
    let l := terms[k].1.toList
    Circuit.oneGate (σ := Unbounded.signature) (.and l.length) (fun a => l[a])
  (Circuit.oneGate (σ := Unbounded.signature) (.or terms.length) id).comp (Circuit.pi termCircuits)

private theorem eval_monotone3DNFCircuit {n : ℕ} (ℱ : Finset (Triple n)) (x : BitString n) :
    (monotone3DNFCircuit ℱ).eval Unbounded.interpretation x 0 = monotone3DNF ℱ x := by
  simp only [monotone3DNFCircuit, monotone3DNF, Circuit.eval_comp, Circuit.eval_oneGate,
    Unbounded.interpretation_or, id_eq, Circuit.eval_pi, Unbounded.interpretation_and,
    decide_eq_true_eq]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨ℱ.toList[k], Finset.mem_toList.mp (List.getElem_mem k.isLt), fun i hi => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hi)
    exact hk ⟨a, ha⟩
  · rintro ⟨s, hs, hall⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hs)
    exact ⟨⟨k, hk⟩, fun a => hall _ (Finset.mem_toList.mp (List.getElem_mem a.isLt))⟩

private theorem depth_monotone3DNFCircuit_le {n : ℕ} (ℱ : Finset (Triple n)) :
    (monotone3DNFCircuit ℱ).depth ≤ 2 := by
  have h1 := Circuit.depth_comp_le
    (Circuit.oneGate (σ := Unbounded.signature) (.or ℱ.toList.length) id)
    (Circuit.pi fun k : Fin ℱ.toList.length =>
      let l := ℱ.toList[k].1.toList
      Circuit.oneGate (σ := Unbounded.signature) (.and l.length) (fun a => l[a]))
  have h2 : (Circuit.pi fun k : Fin ℱ.toList.length =>
      let l := ℱ.toList[k].1.toList
      Circuit.oneGate (σ := Unbounded.signature) (.and l.length) (fun a => l[a])).depth ≤ 1 :=
    Circuit.depth_pi_le _ fun _ => by rw [Circuit.depth_oneGate]
  have h3 := Circuit.depth_oneGate (σ := Unbounded.signature) (.or ℱ.toList.length) id
  rw [h3] at h1
  exact le_trans h1 (by omega)

private theorem size_monotone3DNFCircuit_le {n : ℕ} (ℱ : Finset (Triple n)) :
    (monotone3DNFCircuit ℱ).size ≤ n ^ 3 + 1 := by
  simp only [monotone3DNFCircuit, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    Finset.length_toList, Unbounded.Op.arity]
  have hcard : ℱ.card ≤ n.choose 3 := by
    calc ℱ.card ≤ Fintype.card (Triple n) := Finset.card_le_univ ℱ
      _ = n.choose 3 := by simp [Triple, Fintype.card_finset_len]
  have hch : n.choose 3 ≤ n ^ 3 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    have h1 : n.descFactorial 3 ≤ n ^ 3 := Nat.descFactorial_le_pow n 3
    exact le_trans (Nat.div_le_self _ _) h1
  omega

private theorem exists_pow_lt_two_pow_choose3 (C E D₀ : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (2 * C * (n + 1) ^ E + 1) ^ (D₀ * (n + 1) ^ 2) < 2 ^ (n.choose 3) := by
  let g : ℕ → ℕ := fun m => (2 * C * (48 * m + 1) ^ E + 1) ^ D₀
  have hg : PolynomiallyBounded g :=
    ((((PolynomiallyBounded.const (2 * C)).mul
      ((((PolynomiallyBounded.const 48).mul PolynomiallyBounded.id).add
        (PolynomiallyBounded.const 1)).pow E)).add
      (PolynomiallyBounded.const 1)).pow D₀)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (PolynomiallyBounded.eventually_lt_two_pow hg)
  refine ⟨max 24 (24 * (M₀ + 1)), fun n hn => ?_⟩
  let m := n / 24
  have hm_ge : M₀ ≤ m := by omega
  have hm_pos : 1 ≤ m := by omega
  have hn_le : n + 1 ≤ 48 * m + 1 := by omega
  have hbase : (2 * C * (n + 1) ^ E + 1) ^ D₀ < 2 ^ m := by
    refine lt_of_le_of_lt ?_ (hM₀ m hm_ge)
    exact Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_le E)) 1) D₀
  have hpow : ((2 * C * (n + 1) ^ E + 1) ^ D₀) ^ ((n + 1) ^ 2) <
      (2 ^ m) ^ ((n + 1) ^ 2) :=
    Nat.pow_lt_pow_left hbase (by positivity)
  rw [← pow_mul, ← pow_mul] at hpow
  have hmul_le : m * (n + 1) ^ 2 ≤ n.choose 3 := by
    have hdesc : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose n 3
      have h2 : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
        simp [Nat.descFactorial_succ, Nat.mul_assoc, Nat.mul_comm]
      have h3 : Nat.factorial 3 = 6 := by decide
      rw [h2, h3] at h1
      omega
    have h24 : 24 * m ≤ n := Nat.mul_div_le n 24
    have hquad : (n + 1) ^ 2 ≤ 4 * ((n - 1) * (n - 2)) := by
      have hge4 : 4 ≤ n := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge4
      have h1 : k + 4 - 1 = k + 3 := by omega
      have h2 : k + 4 - 2 = k + 2 := by omega
      rw [h1, h2]
      nlinarith
    have h6 : 6 * (m * (n + 1) ^ 2) ≤ n * (n - 1) * (n - 2) := by
      calc 6 * (m * (n + 1) ^ 2)
          ≤ 6 * (m * (4 * ((n - 1) * (n - 2)))) :=
            Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left m hquad)
        _ = (24 * m) * ((n - 1) * (n - 2)) := by ring
        _ ≤ n * ((n - 1) * (n - 2)) := Nat.mul_le_mul_right _ h24
        _ = n * (n - 1) * (n - 2) := by ring
    omega
  exact lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by omega) hmul_le)

/-- **Theorem 1 (`main.tex:472`), strict containment**: there exists a language in `AC0` that is
not recognized by any unmasked UHAT with arbitrary position embeddings. -/
theorem uhat_PE_ssubset_AC0 :
    ∃ L : Language Bool, L ∈ AC0 ∧ ¬ InUHAT_PE L := by
  classical
  have : Nonempty TransSkel := ⟨⟨0, 0, .nil 0⟩⟩
  have : Countable TransSkel := countable_transSkel
  obtain ⟨enum, henum⟩ := exists_surjective_nat TransSkel
  have hthresh : ∀ σ : TransSkel, ∃ N : ℕ, ∀ n ≥ N,
      ∃ ℱ : Finset (Triple n), monotone3DNF ℱ ∉ realizedBySkel σ n := by
    intro σ
    obtain ⟨C, E, D₀, hcard⟩ := ncard_realizedBySkel_le σ
    obtain ⟨N, hN⟩ := exists_pow_lt_two_pow_choose3 C E D₀
    refine ⟨N, fun n hn => ?_⟩
    by_contra hall
    push Not at hall
    have hsub : Set.range (monotone3DNF (n := n)) ⊆ realizedBySkel σ n := by
      rintro _ ⟨ℱ, rfl⟩; exact hall ℱ
    have hfin : (realizedBySkel σ n).Finite := Set.toFinite _
    have hle := Set.ncard_le_ncard hsub hfin
    have h3dnf : (Set.range (monotone3DNF (n := n))).ncard = 2 ^ (n.choose 3) := by
      rw [Set.ncard_range_of_injective (monotone3DNF_injective n), Nat.card_eq_fintype_card,
        Fintype.card_finset, Fintype.card_finset_len, Fintype.card_fin]
    have hlt := hN n hn
    have hbd := hcard n
    omega
  let lenSeq : ℕ → ℕ := Nat.rec (hthresh (enum 0)).choose
    (fun m prev => max (prev + 1) (hthresh (enum (m + 1))).choose)
  have hlen_strict : StrictMono lenSeq := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hlen_ge : ∀ m : ℕ, (hthresh (enum m)).choose ≤ lenSeq m := by
    intro m
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  let slice : ∀ n : ℕ, BitString n → Bool := fun n =>
    @dite _ (∃ m : ℕ, lenSeq m = n) (Classical.propDecidable _)
      (fun h => monotone3DNF
        ((hthresh (enum h.choose)).choose_spec n
          (le_of_le_of_eq (hlen_ge h.choose) h.choose_spec)).choose)
      (fun _ => fun _ => false)
  let L : Language Bool := _root_.Language.ofSlices slice
  refine ⟨L, ?_, ?_⟩
  · rw [AC0, ConstDepth.mem_iff]
    refine ⟨2, fun n => n ^ 3 + 1,
      (PolynomiallyBounded.id.pow 3).add (PolynomiallyBounded.const 1), fun n => ?_⟩
    dsimp only [L]
    rw [_root_.Language.slice_ofSlices]
    dsimp only [slice]
    rcases Classical.em (∃ m : ℕ, lenSeq m = n) with h | h
    · simp only [h, ↓reduceDIte]
      let ℱ := ((hthresh (enum h.choose)).choose_spec n
        (le_of_le_of_eq (hlen_ge h.choose) h.choose_spec)).choose
      refine ⟨monotone3DNFCircuit ℱ, fun x => funext fun j => ?_,
        depth_monotone3DNFCircuit_le ℱ, size_monotone3DNFCircuit_le ℱ⟩
      fin_cases j
      exact eval_monotone3DNFCircuit ℱ x
    · simp only [h, ↓reduceDIte]
      refine ⟨Unbounded.constCircuit (Signature.Hom.id _) false, fun x => funext fun j => ?_,
        le_trans (Unbounded.depth_constCircuit_le (φ := Signature.Hom.id _) _) (by omega), by
          simp [Unbounded.size_constCircuit]⟩
      exact Unbounded.eval_constCircuit (φ := Signature.Hom.id _) _ _ _
  · rintro ⟨d, s, T, _, hacc⟩
    obtain ⟨m, hm⟩ := henum T.skel
    let n := lenSeq m
    have hex : ∃ k : ℕ, lenSeq k = n := ⟨m, rfl⟩
    have hchoose : hex.choose = m := hlen_strict.injective hex.choose_spec
    have hslice_n : slice n = monotone3DNF
        ((hthresh (enum hex.choose)).choose_spec n
          (le_of_le_of_eq (hlen_ge hex.choose) hex.choose_spec)).choose := by
      simp only [slice, hex, ↓reduceDIte]
    have hnotmem : slice n ∉ realizedBySkel (enum m) n := by
      rw [hslice_n, ← hchoose]
      exact ((hthresh (enum hex.choose)).choose_spec n
        (le_of_le_of_eq (hlen_ge hex.choose) hex.choose_spec)).choose_spec
    have hmem : slice n ∈ realizedBySkel (enum m) n := by
      rw [hm]
      refine ⟨T, rfl, fun x => ?_⟩
      have h1 : slice n x = true ↔ List.ofFn x ∈ L := by
        simp only [L, _root_.Language.ofFn_mem_ofSlices]
      rw [← hacc] at h1
      exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact h1)
    exact hnotmem hmem

/-- **Theorem 1 (`main.tex:472`)**: Strict inclusion `{L | InUHAT_PE L} ⊂ AC0`. -/
theorem theorem1_uhat_ssubset_AC0 :
    { L : Language Bool | InUHAT_PE L } ⊂ AC0 :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨fun _ h => uhat_PE_subset_AC0 h, fun heq => by
      obtain ⟨L, hAC0, hnot⟩ := uhat_PE_ssubset_AC0
      rw [← heq] at hAC0
      exact hnot hAC0⟩

end Papers.arxiv_2509_24024
