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

public import Mathlib.Computability.RE
public import Papers.arxiv_2509_24024.RatNoPE

import CslibFrontier.Computability.PostCorrespondence.Undecidable
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Computability.Reduce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2509_24024.MaskingAndSMAT
import Papers.arxiv_2509_24024.NoPEAHATForward
import Papers.arxiv_2509_24024.PCPDiophantine

/-!
# Corollary 5: Undecidability of Nonemptiness for NoPE-AHAT (`main.tex:701-703`)

This module proves Corollary 5 (`main.tex:701-703`) of Lin & Barcelo (`arXiv:2509.24024`)
unconditionally on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `compileSparsePolyToNoPE_accepts`: exact semantics of the primitive recursive compiler
  `compileSparsePolyToNoPE` (from `RatNoPE.lean`), proving that the compiled uniform unmasked
  `RatNoPE_AHAT` accepts `w : List (Fin K)` iff `evalSparse Q (parikh w) = 0`.
- `not_computablePred_ratNoPE_AHAT_nonempty`: **Corollary 5 (`main.tex:701-703`)** — checking
  whether a rational unmasked NoPE-AHAT recognizes a nonempty language is undecidable
  (`¬ ComputablePred`), obtained by many-one reduction from binary PCP
  (`Cslib.PostCorrespondence.not_computablePred_solvable_bool`) via `pcpToDioph`.
- `not_computablePred_ratNoPE_AHAT_empty` and `not_computablePred_ratNoPE_SMAT_nonempty`:
  immediate undecidability of emptiness for NoPE-AHAT and nonemptiness for uniform NoPE-SMAT.
-/

public section

namespace Papers.arxiv_2509_24024

open PiecewiseLinear Cslib.PostCorrespondence

/-! ### Exact semantics of `compileSparsePolyToNoPE` -/

private noncomputable def xTokIdx {K : ℕ} (w : List (Fin K)) (tokIdx : ℕ) : ℝ :=
  if tokIdx = 0 then
    (1 : ℝ) / ((w.length + 1 : ℕ) : ℝ)
  else if hlt : tokIdx - 1 < K then
    (parikhR w ⟨tokIdx - 1, hlt⟩) / ((w.length + 1 : ℕ) : ℝ)
  else 0

private lemma xTokIdx_nonneg {K : ℕ} (w : List (Fin K)) (tokIdx : ℕ) :
    0 ≤ xTokIdx w tokIdx := by
  unfold xTokIdx; split_ifs
  · positivity
  · exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  · exact le_rfl

private lemma xTokIdx_le_one {K : ℕ} (w : List (Fin K)) (tokIdx : ℕ) :
    xTokIdx w tokIdx ≤ 1 := by
  unfold xTokIdx; split_ifs with h0 hlt
  · rw [div_le_one (by positivity)]; norm_cast; omega
  · rw [div_le_one (by positivity), show parikhR w ⟨tokIdx - 1, hlt⟩ =
        tokMult (parikhR w) (some ⟨tokIdx - 1, hlt⟩) from rfl, ← card_filter_tokOf]
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans (by simp)
  · exact zero_le_one

private lemma eval_mkMulPLLayer {d c t n : ℕ} (hc : c < d) (ht : t < d) (hne : c ≠ t)
    (wt : WeightNormalizer) (x : Fin n → Fin d → ℝ) (i : Fin n) :
    let lay := (mkMulPLLayer d c t).toAttentionLayer d
    (∀ k : Fin d, lay.eval wt .unmasked x i ⟨k.val, (by change k.val < d + 1; omega)⟩ = x i k) ∧
    lay.eval wt .unmasked x i ⟨d, (by change d < d + 1; omega)⟩ =
      max 0 (x i ⟨c, hc⟩ + x i ⟨t, ht⟩ - 1) := by
  dsimp only
  have hout : (mkMulPLLayer d c t).outDim d = d + 1 := rfl
  have hev_aff : ∀ (v : Fin d → ℝ) (j : Fin (d + 1)),
      (PiecewiseLinear.ofAffine
        (fun j' (k : Fin (d + d)) =>
          ((((((List.range d).map fun j => (List.range d).map fun k =>
            if j = k then RatCoeff.one else RatCoeff.zero) ++
            [(List.range d).map fun k =>
              if k = c || k =
                t then RatCoeff.one else RatCoeff.zero])[j'.val]?).getD [])[k.val]?.getD
            RatCoeff.zero).toReal)
        (fun j' => ((((List.range d).map (fun _ => RatCoeff.zero) ++
          [RatCoeff.negOne])[j'.val]?).getD RatCoeff.zero).toReal)).eval
        (appendVec (x i) v) j =
      if hj : j.val < d then x i ⟨j.val, hj⟩ else x i ⟨c, hc⟩ + x i ⟨t, ht⟩ - 1 := by
    intro v j
    simp only [eval_ofAffine, Fin.sum_univ_add, appendVec_castAdd, appendVec_natAdd,
      Fin.val_castAdd,
      Fin.val_natAdd]
    by_cases hj : j.val < d
    · simp only [hj, ↓reduceDIte]
      have hrow : ((((List.range d).map fun j => (List.range d).map fun k =>
          if j = k then RatCoeff.one else RatCoeff.zero) ++
          [(List.range d).map fun k =>
            if k = c || k = t then RatCoeff.one else RatCoeff.zero])[j.val]?).getD [] =
          (List.range d).map fun k => if j.val = k then RatCoeff.one else RatCoeff.zero := by
        rw [List.getElem?_append_left (by simp [hj]), List.getElem?_eq_getElem (by simp [hj])]
        simp
      have hbias : ((((List.range d).map (fun _ => RatCoeff.zero) ++
          [RatCoeff.negOne])[j.val]?).getD RatCoeff.zero).toReal = 0 := by
        rw [List.getElem?_append_left (by simp [hj]), List.getElem?_eq_getElem (by simp [hj])]
        simp [RatCoeff.toReal_zero]
      rw [hrow, hbias, add_zero]
      have hright0 : (∑ k : Fin d,
          ((((List.range d).map fun k =>
            if j.val = k then RatCoeff.one else RatCoeff.zero)[d + k.val]?).getD
            RatCoeff.zero).toReal * v k) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          rw [List.getElem?_eq_none (by simp)]
          simp [RatCoeff.toReal_zero]
      rw [hright0, add_zero, Finset.sum_eq_single ⟨j.val, hj⟩]
      · rw [List.getElem?_eq_getElem (by simp [hj])]; simp [RatCoeff.toReal_one]
      · intro k _ hk
        have hne_k : j.val ≠ k.val := fun h => hk (Fin.ext h.symm)
        rw [List.getElem?_eq_getElem (by simp [k.isLt])]; simp [hne_k, RatCoeff.toReal_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hjd : j.val = d := by omega
      rw [dite_eq_right_of_eq_false (eq_false hj), hjd]
      have hrow : ((((List.range d).map fun j => (List.range d).map fun k =>
          if j = k then RatCoeff.one else RatCoeff.zero) ++
          [(List.range d).map fun k =>
            if k = c || k = t then RatCoeff.one else RatCoeff.zero])[d]?).getD [] =
          (List.range d).map fun k => if k = c || k = t then RatCoeff.one else RatCoeff.zero := by
        rw [List.getElem?_append_right (by simp)]
        simp
      have hbias : ((((List.range d).map (fun _ => RatCoeff.zero) ++
          [RatCoeff.negOne])[d]?).getD RatCoeff.zero).toReal = -1 := by
        rw [List.getElem?_append_right (by simp)]
        simp [RatCoeff.toReal_negOne]
      rw [hrow, hbias]
      have hright0 : (∑ k : Fin d,
          ((((List.range d).map fun k =>
            if k = c || k = t then RatCoeff.one else RatCoeff.zero)[d + k.val]?).getD
            RatCoeff.zero).toReal * v k) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          rw [List.getElem?_eq_none (by simp)]
          simp [RatCoeff.toReal_zero]
      rw [hright0, add_zero]
      have hpair : (∑ k : Fin d,
          ((((List.range d).map fun k =>
            if k = c || k = t then RatCoeff.one else RatCoeff.zero)[k.val]?).getD
            RatCoeff.zero).toReal * x i k) = x i ⟨c, hc⟩ + x i ⟨t, ht⟩ := by
        have hterm : ∀ k : Fin d,
            ((((List.range d).map fun k =>
              if k = c || k = t then RatCoeff.one else RatCoeff.zero)[k.val]?).getD
              RatCoeff.zero).toReal * x i k =
            (if k = ⟨c, hc⟩ then x i ⟨c, hc⟩ else 0) + (if k =
              ⟨t, ht⟩ then x i ⟨t, ht⟩ else 0) := by
          intro k
          rw [List.getElem?_eq_getElem (by simp [k.isLt])]
          simp only [List.getElem_map, List.getElem_range, Option.getD_some]
          by_cases hkc : k = ⟨c, hc⟩
          · subst hkc; simp [hne, RatCoeff.toReal_one]
          · by_cases hkt : k = ⟨t, ht⟩
            · subst hkt; simp [hne.symm, RatCoeff.toReal_one]
            · have h1 : k.val ≠ c := fun h => hkc (Fin.ext h)
              have h2 : k.val ≠ t := fun h => hkt (Fin.ext h)
              simp [h1, h2, hkc, hkt, RatCoeff.toReal_zero]
        simp_rw [hterm, Finset.sum_add_distrib]
        simp
      rw [hpair]; ring
  constructor
  · intro k
    have hklt : k.val < d + 1 := by omega
    have hne_d : (⟨k.val, hklt⟩ : Fin (d + 1)) ≠ ⟨d, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    change (ratPLToPL (d + d) (mkMulPLLayer d c t).C).eval (appendVec (x i) _) ⟨k.val, hklt⟩ = _
    refine (eval_ratPLToPL_mkMulPLLayer_C d c t _ ⟨k.val, hklt⟩).trans ?_
    simp only [eval_comp, eval_id, eval_relu, Function.update_of_ne hne_d]
    simpa [k.isLt] using hev_aff _ ⟨k.val, hklt⟩
  · change (ratPLToPL (d + d) (mkMulPLLayer d c t).C).eval (appendVec (x i) _)
      ⟨d, (by change d < d + 1; omega)⟩ = _
    refine (eval_ratPLToPL_mkMulPLLayer_C d c t _ ⟨d, Nat.lt_succ_self d⟩).trans ?_
    simp only [eval_comp, eval_id, eval_relu, Function.update_self]
    rw [hev_aff _ ⟨d, by omega⟩]
    simp only [lt_irrefl, ↓reduceDIte]

private lemma eval_mkAvgLayer {d c n : ℕ} (hc : c < d) (_hn : 0 < n)
    (x : Fin n → Fin d → ℝ) (i : Fin n) :
    let lay := (mkAvgLayer d c).toAttentionLayer d
    (∀ k : Fin d, lay.eval aha .unmasked x i ⟨k.val, (by change k.val < d + 1; omega)⟩ = x i k) ∧
    lay.eval aha .unmasked x i ⟨d, (by change d < d + 1; omega)⟩ =
      (∑ j : Fin n, x j ⟨c, hc⟩) / (n : ℝ) := by
  dsimp only
  have hsc : ∀ j : Fin n,
      ((mkAvgLayer d c).toAttentionLayer d).score (x i) (x j) = 0 :=
    fun j => mkAvgLayer_score_eq_zero d c (x i) (x j)
  have havg : (fun r : Fin d => ∑ j : Fin n,
        aha (fun j' => ((mkAvgLayer d c).toAttentionLayer d).score (x i) (x j')) j * x j r) =
      fun r : Fin d => (∑ j : Fin n, x j r) / (n : ℝ) := by
    funext r
    simp_rw [hsc]
    simp only [aha_const, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  let mat := ((List.range d).map fun j => (List.range d).map fun k =>
      if j = k then RatCoeff.one else RatCoeff.zero) ++
      [(List.range (d + d)).map fun k => if k = d + c then RatCoeff.one else RatCoeff.zero]
  have hstep : ∀ (j : Fin (d + 1)),
      ((mkAvgLayer d c).toAttentionLayer d).eval aha .unmasked x i
        ⟨j.val, (by change j.val < d + 1; exact j.isLt)⟩ =
        ∑ k' : Fin d, (((mat[j.val]?).getD [])[k'.val]?.getD RatCoeff.zero).toReal * x i k' +
        ∑ k' : Fin d, (((mat[j.val]?).getD [])[d + k'.val]?.getD RatCoeff.zero).toReal *
          ((∑ j' : Fin n, x j' k') / (n : ℝ)) := by
    intro j
    change (ratPLToPL (d + d) (mkAvgLayer d c).C).eval
      (appendVec (x i) fun r => ∑ j' : Fin n,
        aha (fun j'' => ((mkAvgLayer d c).toAttentionLayer d).score (x i) (x j'')) j' * x j' r)
      j = _
    rw [havg, eval_ratPLToPL_mkAvgLayer_C]
    simp only [eval_comp, eval_id, eval_ofAffine, Fin.sum_univ_add,
      appendVec_castAdd, appendVec_natAdd, Fin.val_castAdd, Fin.val_natAdd,
      RatCoeff.toReal_zero, add_zero, mat]
  constructor
  · intro k
    have hsk := hstep ⟨k.val, by omega⟩
    rw [hsk]
    have hrow : (mat[k.val]?).getD [] =
        (List.range d).map fun k' => if k.val = k' then RatCoeff.one else RatCoeff.zero := by
      simp only [mat]
      rw [List.getElem?_append_left (by simp [k.isLt]), List.getElem?_eq_getElem (by simp [k.isLt])]
      simp
    rw [hrow]
    have hright0 : (∑ k' : Fin d,
        ((((List.range d).map fun k' =>
          if k.val = k' then RatCoeff.one else RatCoeff.zero)[d + k'.val]?).getD
          RatCoeff.zero).toReal * ((∑ j' : Fin n, x j' k') / (n : ℝ))) = 0 :=
      Finset.sum_eq_zero fun k' _ => by
        rw [List.getElem?_eq_none (by simp)]; simp [RatCoeff.toReal_zero]
    rw [hright0, add_zero, Finset.sum_eq_single k]
    · rw [List.getElem?_eq_getElem (by simp [k.isLt])]; simp [RatCoeff.toReal_one]
    · intro k' _ hk'
      have hne : k.val ≠ k'.val := fun h => hk' (Fin.ext h.symm)
      rw [List.getElem?_eq_getElem (by simp [k'.isLt])]; simp [hne, RatCoeff.toReal_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hsd := hstep ⟨d, by omega⟩
    rw [hsd]
    have hrow : (mat[d]?).getD [] =
        (List.range (d + d)).map fun k => if k = d + c then RatCoeff.one else RatCoeff.zero := by
      simp only [mat]
      rw [List.getElem?_append_right (by simp)]
      simp
    rw [hrow]
    have hleft0 : (∑ k' : Fin d,
        ((((List.range (d + d)).map fun k =>
          if k = d + c then RatCoeff.one else RatCoeff.zero)[k'.val]?).getD
          RatCoeff.zero).toReal * x i k') = 0 :=
      Finset.sum_eq_zero fun k' _ => by
        rw [List.getElem?_eq_getElem (by simp; omega)]
        have hne : k'.val ≠ d + c := by omega
        simp [hne, RatCoeff.toReal_zero]
    rw [hleft0, zero_add, Finset.sum_eq_single ⟨c, hc⟩]
    · rw [List.getElem?_eq_getElem (by simp; omega)]; simp [RatCoeff.toReal_one]
    · intro k' _ hk'
      have hne : k'.val ≠ c := fun h => hk' (Fin.ext h)
      rw [List.getElem?_eq_getElem (by simp [k'.isLt])]; simp [hne, RatCoeff.toReal_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma compileMonomLayers_outDim (d : ℕ) (toks : List ℕ) :
    ratLayersOutDim d (compileMonomLayers d toks) = d + 2 * toks.length := by
  have hfold : ∀ (ts : List ℕ) (d₀ dCur cCur : ℕ) (acc : List RatUnmaskedLayer),
      ratLayersOutDim d₀ acc = dCur →
      ratLayersOutDim d₀ (ts.foldl (fun st tokIdx =>
        let dC := st.1.1; let cC := st.1.2
        ((dC + 2, dC + 1), st.2 ++ mkMulTokLayers dC cC tokIdx)) ((dCur, cCur), acc)).2 =
        dCur + 2 * ts.length := by
    intro ts
    induction ts with
    | nil => intro _ dCur _ acc hacc; simpa using hacc
    | cons tok rest ih =>
      intro d₀ dCur cCur acc hacc
      simp only [List.foldl_cons, List.length_cons]
      have hnext : ratLayersOutDim d₀ (acc ++ mkMulTokLayers dCur cCur tok) = dCur + 2 := by
        rw [ratLayersOutDim_append, hacc]
        rfl
      rw [ih d₀ (dCur + 2) (dCur + 1) (acc ++ mkMulTokLayers dCur cCur tok) hnext]
      omega
  exact hfold toks d d 0 [] rfl

private lemma compileMonomLayers_uniform (d : ℕ) (toks : List ℕ) :
    ∀ L ∈ compileMonomLayers d toks,
      L.A = zeroPLSteps ∧ L.B = zeroPLSteps := by
  have hfold : ∀ (ts : List ℕ) (dCur cCur : ℕ) (acc : List RatUnmaskedLayer),
      (∀ L ∈ acc, L.A = zeroPLSteps ∧ L.B = zeroPLSteps) →
      ∀ L ∈ (ts.foldl (fun st tokIdx =>
        let dC := st.1.1; let cC := st.1.2
        ((dC + 2, dC + 1), st.2 ++ mkMulTokLayers dC cC tokIdx)) ((dCur, cCur), acc)).2,
        L.A = zeroPLSteps ∧ L.B = zeroPLSteps := by
    intro ts
    induction ts with
    | nil => intro _ _ _ hacc; exact hacc
    | cons tok rest ih =>
      intro dCur cCur acc hacc
      refine ih (dCur + 2) (dCur + 1) (acc ++ mkMulTokLayers dCur cCur tok) fun L hL => ?_
      rcases List.mem_append.mp hL with h | h
      · exact hacc L h
      · simp only [mkMulTokLayers_eq, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩
  exact hfold toks d 0 [] fun _ h => absurd h List.not_mem_nil

private lemma compileMonomLayers_spec {K d : ℕ} (hd : K + 2 ≤ d)
    (toks : List ℕ) (htoks : ∀ t ∈ toks, t < K + 1) (htoks_ne : 0 < toks.length)
    (w : List (Fin K)) (x : Fin (w.length + 1) → Fin d → ℝ)
    (h0 : ∀ i, x i ⟨0, by omega⟩ = 1)
    (hTok : ∀ i (t : ℕ) (ht : t < K + 1),
      x i ⟨1 + t, by omega⟩ =
        if (match tokOf w i with | none => 0 | some a => a.val + 1) = t then 1 else 0) :
    let st := ratLayersToStackAux (LayerStack.nil d) (compileMonomLayers d toks)
    let out := st.eval aha x
    (∀ i (k : Fin d), out i ⟨k.val, by rw [compileMonomLayers_outDim]; omega⟩ = x i k) ∧
    (∀ i, out i ⟨d + 2 * toks.length - 1, by rw [compileMonomLayers_outDim]; omega⟩ =
      (toks.map (xTokIdx w)).prod) := by
  have hfold : ∀ (ts : List ℕ) (dCur cCur : ℕ) (acc : List RatUnmaskedLayer)
      (val : ℝ) (hd_eq : ratLayersOutDim d acc = dCur) (hd_ge : d ≤ dCur)
      (hc_lt : cCur < dCur) (hc_ne : cCur = 0 ∨ K + 2 ≤ cCur)
      (hts : ∀ t ∈ ts, t < K + 1)
      (hval01 : 0 ≤ val ∧ val ≤ 1)
      (hpres : ∀ i (k : Fin d),
        (ratLayersToStackAux (LayerStack.nil d) acc).eval aha x i
          ⟨k.val, by rw [hd_eq]; omega⟩ = x i k)
      (hval_eq : ∀ i,
        (ratLayersToStackAux (LayerStack.nil d) acc).eval aha x i
          ⟨cCur, by rw [hd_eq]; exact hc_lt⟩ = val),
      let acc' := (ts.foldl (fun st tokIdx =>
        let dC := st.1.1; let cC := st.1.2
        ((dC + 2, dC + 1), st.2 ++ mkMulTokLayers dC cC tokIdx)) ((dCur, cCur), acc)).2
      ∃ hd' : ratLayersOutDim d acc' = dCur + 2 * ts.length,
        (∀ i (k : Fin d),
          (ratLayersToStackAux (LayerStack.nil d) acc').eval aha x i
            ⟨k.val, by rw [hd']; omega⟩ = x i k) ∧
        (∀ i, (ts ≠ [] →
          (ratLayersToStackAux (LayerStack.nil d) acc').eval aha x i
            ⟨dCur + 2 * ts.length - 1, by rw [hd']; omega⟩ =
            val * (ts.map (xTokIdx w)).prod)) := by
    intro ts
    induction ts with
    | nil =>
      intro dCur cCur acc val hd_eq _ _ _ _ _ hpres _
      exact ⟨by simpa using hd_eq, fun i k => by simpa using hpres i k, fun _ hne => absurd rfl hne⟩
    | cons tok rest ih =>
      intro dCur cCur acc val hd_eq hd_ge hc_lt hc_ne hts hval01 hpres hval_eq
      have htok_lt : tok < K + 1 := hts tok List.mem_cons_self
      have htok_d : 1 + tok < dCur := by omega
      have hc_ne_tok : cCur ≠ 1 + tok := by rcases hc_ne with rfl | hge <;> omega
      let acc1 := acc ++ mkMulTokLayers dCur cCur tok
      have hd1 : ratLayersOutDim d acc1 = dCur + 2 := by
        simp only [acc1, ratLayersOutDim_append, hd_eq]; rfl
      -- Compute output after `mkMulTokLayers dCur cCur tok`.
      let y0 := (ratLayersToStackAux (LayerStack.nil d) acc).eval aha x
      let y0' : Fin (w.length + 1) → Fin dCur → ℝ :=
        fun i k => y0 i ⟨k.val, by rw [hd_eq]; exact k.isLt⟩
      have hstep_eq : ∀ i (j : Fin (dCur + 2)),
          (ratLayersToStackAux (LayerStack.nil d) acc1).eval aha x i
            ⟨j.val, by rw [hd1]; exact j.isLt⟩ =
          ((mkAvgLayer (dCur + 1) dCur).toAttentionLayer (dCur + 1)).eval aha .unmasked
            (((mkMulPLLayer dCur cCur (1 +
              tok)).toAttentionLayer dCur).eval aha .unmasked y0') i j := by
        intro i j
        dsimp only [acc1]
        rw [ratLayersToStackAux_eval_append_pt aha x acc (mkMulTokLayers dCur cCur tok)
          (LayerStack.nil d) i ⟨j.val, by rw [hd1]; exact j.isLt⟩]
        rw [ratLayersToStackAux_eval_cast hd_eq (mkMulTokLayers dCur cCur tok) aha y0 y0'
          (fun _ _ => rfl) i
          ⟨j.val, (ratLayersOutDim_append d acc (mkMulTokLayers dCur cCur tok)) ▸
            (by rw [hd1]; exact j.isLt)⟩]
        rfl
      let y1 : Fin (w.length + 1) → Fin (dCur + 1) → ℝ :=
        ((mkMulPLLayer dCur cCur (1 + tok)).toAttentionLayer dCur).eval aha .unmasked y0'
      have hpres1 : ∀ i (k : Fin d),
          (ratLayersToStackAux (LayerStack.nil d) acc1).eval aha x i
            ⟨k.val, by rw [hd1]; omega⟩ = x i k := by
        intro i k
        rw [hstep_eq i ⟨k.val, by omega⟩]
        have h2 := (eval_mkAvgLayer (d := dCur + 1) (c := dCur) (by omega) (Nat.succ_pos _) y1 i).1
          ⟨k.val, by omega⟩
        have h1 := (eval_mkMulPLLayer hc_lt htok_d hc_ne_tok aha y0' i).1 ⟨k.val, by omega⟩
        exact h2.trans (h1.trans (hpres i k))
      have hnew1 : ∀ i,
          (ratLayersToStackAux (LayerStack.nil d) acc1).eval aha x i
            ⟨dCur + 1, by rw [hd1]; omega⟩ = val * xTokIdx w tok := by
        intro i
        rw [hstep_eq i ⟨dCur + 1, by omega⟩]
        have h2 := (eval_mkAvgLayer (d := dCur + 1) (c := dCur) (by omega) (Nat.succ_pos _) y1 i).2
        refine h2.trans ?_
        have hterm : ∀ j : Fin (w.length + 1),
            y1 j ⟨dCur, by omega⟩ =
            if (match tokOf w j with | none => 0 | some a => a.val + 1) = tok then val else 0 := by
          intro j
          dsimp only [y1]
          refine (eval_mkMulPLLayer hc_lt htok_d hc_ne_tok aha y0' j).2.trans ?_
          have hyc : y0' j ⟨cCur, hc_lt⟩ = val := hval_eq j
          have hyt : y0' j ⟨1 + tok, htok_d⟩ =
              if (match tokOf w j with | none => 0 | some a => a.val + 1) = tok then 1 else 0 := by
            have := hpres j ⟨1 + tok, by omega⟩
            simpa [y0', hTok j tok htok_lt] using this
          rw [hyc, hyt]
          split_ifs
          · have : val + 1 - 1 = val := by ring
            rw [this, max_eq_right hval01.1]
          · exact max_eq_left (by linarith)
        simp_rw [hterm]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.univ.filter fun j : Fin (w.length + 1) =>
            (match tokOf w j with | none => 0 | some a => a.val + 1) = tok).card : ℝ) /
            ((w.length + 1 : ℕ) : ℝ) = xTokIdx w tok := by
          by_cases ht0 : tok = 0
          · subst ht0
            have hfilt : (Finset.univ.filter fun j : Fin (w.length + 1) =>
                (match tokOf w j with | none => 0 | some a => a.val + 1) = 0) =
                Finset.univ.filter fun j : Fin (w.length + 1) => tokOf w j = none := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              cases tokOf w j <;> simp
            rw [hfilt, card_filter_tokOf]
            simp [xTokIdx, tokMult_none]
          · have hltK : tok - 1 < K := by omega
            have hfilt : (Finset.univ.filter fun j : Fin (w.length + 1) =>
                (match tokOf w j with | none => 0 | some a => a.val + 1) = tok) =
                Finset.univ.filter fun j : Fin (w.length + 1) =>
                  tokOf w j = some ⟨tok - 1, hltK⟩ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              cases htj : tokOf w j with
              | none => simp [Ne.symm ht0]
              | some a =>
                simp only [Option.some.injEq, Fin.ext_iff]
                omega
            rw [hfilt, card_filter_tokOf]
            simp [xTokIdx, ht0, hltK, tokMult_some]
        rw [mul_div_right_comm, show ((w.length.succ : ℕ) : ℝ) = ((w.length + 1 : ℕ) : ℝ) from rfl,
          hcard, mul_comm]
      have hval1_01 : 0 ≤ val * xTokIdx w tok ∧ val * xTokIdx w tok ≤ 1 :=
        ⟨mul_nonneg hval01.1 (xTokIdx_nonneg w tok),
          (mul_le_mul_of_nonneg_right hval01.2 (xTokIdx_nonneg w tok)).trans
            (by linarith [xTokIdx_le_one w tok])⟩
      obtain ⟨hd', hpres', hnew'⟩ := ih (dCur + 2) (dCur + 1) acc1 (val * xTokIdx w tok) hd1
        (by omega) (by omega) (Or.inr (by omega))
        (fun t ht => hts t (List.mem_cons_of_mem tok ht)) hval1_01 hpres1 hnew1
      refine ⟨by simp only [List.foldl_cons, List.length_cons]; rw [hd']; omega,
        fun i k => by simpa [List.foldl_cons, acc1] using hpres' i k, fun i _ => ?_⟩
      cases rest with
      | nil =>
        simp only [List.foldl_cons, List.foldl_nil, List.length_singleton, List.map_singleton,
          List.prod_singleton]
        simpa [acc1] using hnew1 i
      | cons t₂ rest₂ =>
        have h := hnew' i (List.cons_ne_nil t₂ rest₂)
        simp only [List.foldl_cons, List.length_cons, List.map_cons, List.prod_cons] at h ⊢
        rw [← mul_assoc]
        convert h using 2
        apply Fin.ext; dsimp; omega
  have hpres0 : ∀ i (k : Fin d),
      (ratLayersToStackAux (LayerStack.nil d) []).eval aha x i k = x i k := fun _ _ => rfl
  obtain ⟨_, hpres, hnew⟩ := hfold toks d 0 [] 1 rfl le_rfl (by omega) (Or.inl rfl) htoks
    ⟨zero_le_one, le_refl 1⟩ hpres0 h0
  refine ⟨hpres, fun i => ?_⟩
  have hne : toks ≠ [] := List.ne_nil_of_length_pos htoks_ne
  simpa [compileMonomLayers_eq] using hnew i hne

private def termFoldStep (D : ℕ) (st : ℕ × List RatUnmaskedLayer)
    (t : IntCoeff × List ℕ) : ℕ × List RatUnmaskedLayer :=
  let dC := st.1
  let toks : List ℕ := t.2.map (· + 1) ++ (List.range (D - t.2.length)).map fun _ => 0
  (dC + 2 * D, st.2 ++ compileMonomLayers dC toks)

private lemma termFoldStep_append (D : ℕ) (ts : SparsePoly) (dCur : ℕ)
    (acc : List RatUnmaskedLayer) :
    (ts.foldl (termFoldStep D) (dCur, acc)).2 =
      acc ++ (ts.foldl (termFoldStep D) (dCur, [])).2 := by
  induction ts generalizing dCur acc with
  | nil => simp
  | cons t rest ih =>
    simp only [List.foldl_cons, termFoldStep, List.nil_append]
    rw [ih (dCur + 2 * D) (acc ++ _), ih (dCur + 2 * D) (compileMonomLayers _ _),
      List.append_assoc]

private lemma eval_termFold_preserve_coord {K D : ℕ} (hD_pos : 1 ≤ D) (w : List (Fin K))
    (x : Fin (w.length + 1) → Fin (K + 2) → ℝ)
    (hx0 : ∀ i, x i ⟨0, by omega⟩ = 1)
    (hxTok : ∀ i (t : ℕ) (ht : t < K + 1),
      x i ⟨1 + t, by omega⟩ =
        if (match tokOf w i with | none => 0 | some a => a.val + 1) = t then 1 else 0)
    (c : ℕ) (val : ℝ) (ts : SparsePoly) (dC : ℕ) (acc : List RatUnmaskedLayer)
    (hd_a : ratLayersOutDim (K + 2) acc = dC) (hc : c < dC) (hd_ge : K + 2 ≤ dC)
    (hts : ∀ t' ∈ ts, t'.2.length ≤ D ∧ ∀ v ∈ t'.2, v < K)
    (hkeep : ∀ i,
      (ratLayersToStackAux (LayerStack.nil (K + 2)) acc).eval aha x i
        ⟨c, by rw [hd_a]; exact hc⟩ = val)
    (hpr : ∀ i (k : Fin (K + 2)),
      (ratLayersToStackAux (LayerStack.nil (K + 2)) acc).eval aha x i
        ⟨k.val, by rw [hd_a]; omega⟩ = x i k) :
    ∃ hd_a' : ratLayersOutDim (K + 2) (ts.foldl (termFoldStep D) (dC, acc)).2 =
        dC + 2 * D * ts.length,
      ∀ i, (ratLayersToStackAux (LayerStack.nil (K + 2))
        (ts.foldl (termFoldStep D) (dC, acc)).2).eval aha x i ⟨c, by rw [hd_a']; omega⟩ = val := by
  induction ts generalizing dC acc with
  | nil =>
    exact ⟨by simpa using hd_a, fun i => by simpa using hkeep i⟩
  | cons r rs' ihr =>
    have hr_ok := hts r List.mem_cons_self
    let rToks := r.2.map (· + 1) ++ (List.range (D - r.2.length)).map fun _ => 0
    have hrLen : rToks.length = D := by simp [rToks]; omega
    have hrLt : ∀ tok ∈ rToks, tok < K + 1 := fun tok htok => by
      rcases List.mem_append.mp htok with h1 | h2
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h1
        exact Nat.succ_lt_succ (hr_ok.2 v hv)
      · simp at h2; omega
    let a1 := acc ++ compileMonomLayers dC rToks
    have hd_a1 : ratLayersOutDim (K + 2) a1 = dC + 2 * D := by
      rw [ratLayersOutDim_append, hd_a, compileMonomLayers_outDim, hrLen]
    let ya := (ratLayersToStackAux (LayerStack.nil (K + 2)) acc).eval aha x
    let ya' : Fin (w.length + 1) → Fin dC → ℝ :=
      fun i k => ya i ⟨k.val, by rw [hd_a]; exact k.isLt⟩
    have hst_a1 : ∀ i (k : Fin (dC + 2 * D)),
        (ratLayersToStackAux (LayerStack.nil (K + 2)) a1).eval aha x i
          ⟨k.val, by rw [hd_a1]; exact k.isLt⟩ =
        (ratLayersToStackAux (LayerStack.nil dC) (compileMonomLayers dC rToks)).eval aha ya' i
          ⟨k.val, by rw [compileMonomLayers_outDim, hrLen]; exact k.isLt⟩ := by
      intro i k
      dsimp only [a1]
      rw [ratLayersToStackAux_eval_append_pt aha x acc (compileMonomLayers dC rToks)
        (LayerStack.nil (K + 2)) i ⟨k.val, by rw [hd_a1]; exact k.isLt⟩]
      rw [ratLayersToStackAux_eval_cast hd_a (compileMonomLayers dC rToks) aha ya ya'
        (fun _ _ => rfl) i]
    have hrm := compileMonomLayers_spec (K := K) (d := dC) hd_ge rToks hrLt
      (by rw [hrLen]; omega) w ya'
      (fun i => by simpa [ya'] using (hpr i ⟨0, by omega⟩).trans (hx0 i))
      (fun i tok htok => by
        simpa [ya'] using (hpr i ⟨1 + tok, by omega⟩).trans (hxTok i tok htok))
    have hkeep1 : ∀ i,
        (ratLayersToStackAux (LayerStack.nil (K + 2)) a1).eval aha x i
          ⟨c, by rw [hd_a1]; omega⟩ = val := fun i => by
      rw [hst_a1 i ⟨c, by omega⟩]
      exact (hrm.1 i ⟨c, hc⟩).trans (hkeep i)
    have hpr1 : ∀ i (k : Fin (K + 2)),
        (ratLayersToStackAux (LayerStack.nil (K + 2)) a1).eval aha x i
          ⟨k.val, by rw [hd_a1]; omega⟩ = x i k := fun i k => by
      rw [hst_a1 i ⟨k.val, by omega⟩]
      exact (hrm.1 i ⟨k.val, by omega⟩).trans (hpr i k)
    obtain ⟨hd_r, hk_r⟩ := ihr (dC + 2 * D) a1 hd_a1 (by omega) (by omega)
      (fun t' ht' => hts t' (List.mem_cons_of_mem r ht')) hkeep1 hpr1
    refine ⟨?_, fun i => by simpa [List.foldl_cons, termFoldStep, a1] using hk_r i⟩
    simp only [List.foldl_cons, termFoldStep, List.length_cons]
    rw [show acc ++ compileMonomLayers dC rToks = a1 from rfl, hd_r]
    ring

private lemma eval_termFold {K D : ℕ} (hD_pos : 1 ≤ D) (w : List (Fin K))
    (x : Fin (w.length + 1) → Fin (K + 2) → ℝ)
    (hx0 : ∀ i, x i ⟨0, by omega⟩ = 1)
    (hxTok : ∀ i (t : ℕ) (ht : t < K + 1),
      x i ⟨1 + t, by omega⟩ =
        if (match tokOf w i with | none => 0 | some a => a.val + 1) = t then 1 else 0)
    (ts : SparsePoly) (dCur : ℕ) (acc : List RatUnmaskedLayer)
    (hd_eq : ratLayersOutDim (K + 2) acc = dCur)
    (hd_ge : K + 2 + 2 * D ≤ dCur)
    (hunif : ∀ L ∈ acc, L.A = zeroPLSteps ∧ L.B = zeroPLSteps)
    (hts : ∀ t ∈ ts, t.2.length ≤ D ∧ ∀ v ∈ t.2, v < K)
    (hpres : ∀ i (k : Fin (K + 2)),
      (ratLayersToStackAux (LayerStack.nil (K + 2)) acc).eval aha x i
        ⟨k.val, by rw [hd_eq]; omega⟩ = x i k)
    (hnone : ∀ i,
      (ratLayersToStackAux (LayerStack.nil (K + 2)) acc).eval aha x i
        ⟨K + 2 + 2 * D - 1, by rw [hd_eq]; omega⟩ = (1 : ℝ) / ((w.length + 1 : ℕ) : ℝ) ^ D) :
    let acc' := (ts.foldl (termFoldStep D) (dCur, acc)).2
    ∃ hd' : ratLayersOutDim (K + 2) acc' = dCur + 2 * D * ts.length,
      (∀ L ∈ acc', L.A = zeroPLSteps ∧ L.B = zeroPLSteps) ∧
      (let y' := (ratLayersToStackAux (LayerStack.nil (K + 2)) acc').eval aha x
       (∀ i, y' i ⟨K + 2 + 2 * D - 1, by rw [hd']; omega⟩ =
         (1 : ℝ) / ((w.length + 1 : ℕ) : ℝ) ^ D) ∧
       (∀ i (j : Fin ts.length),
         y' i ⟨dCur + 2 * D * (j.val + 1) - 1, by
           have : 2 * D * (j.val + 1) ≤ 2 * D * ts.length :=
             Nat.mul_le_mul_left (2 * D) (Nat.succ_le_of_lt j.isLt)
           rw [hd']; omega⟩ =
           ((evalMonom ts[j].2 (fun idx => if h : idx < K then parikh w ⟨idx, h⟩ else 0) : ℤ) : ℝ) /
             ((w.length + 1 : ℕ) : ℝ) ^ D)) := by
  induction ts generalizing dCur acc with
  | nil =>
    exact ⟨by simpa using hd_eq, hunif, fun i => by simpa using hnone i, fun _ j => Fin.elim0 j⟩
  | cons t rest ih =>
    have ht_ok := hts t List.mem_cons_self
    let toks : List ℕ := t.2.map (· + 1) ++ (List.range (D - t.2.length)).map fun _ => 0
    have htoks_len : toks.length = D := by simp [toks]; omega
    have htoks_lt : ∀ tok ∈ toks, tok < K + 1 := by
      intro tok htok
      rcases List.mem_append.mp htok with h1 | h2
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h1
        exact Nat.succ_lt_succ (ht_ok.2 v hv)
      · simp at h2; omega
    let acc1 := acc ++ compileMonomLayers dCur toks
    have hd1 : ratLayersOutDim (K + 2) acc1 = dCur + 2 * D := by
      rw [ratLayersOutDim_append, hd_eq, compileMonomLayers_outDim, htoks_len]
    have hunif1 : ∀ L ∈ acc1, L.A = zeroPLSteps ∧ L.B = zeroPLSteps := fun L hL => by
      rcases List.mem_append.mp hL with h | h
      · exact hunif L h
      · exact compileMonomLayers_uniform dCur toks L h
    let y0 := (ratLayersToStackAux (LayerStack.nil (K + 2)) acc).eval aha x
    let y0' : Fin (w.length + 1) → Fin dCur → ℝ :=
      fun i k => y0 i ⟨k.val, by rw [hd_eq]; exact k.isLt⟩
    have hstep_eq : ∀ i (k : Fin (dCur + 2 * D)),
        (ratLayersToStackAux (LayerStack.nil (K + 2)) acc1).eval aha x i
          ⟨k.val, by rw [hd1]; exact k.isLt⟩ =
        (ratLayersToStackAux (LayerStack.nil dCur) (compileMonomLayers dCur toks)).eval aha y0' i
          ⟨k.val, by rw [compileMonomLayers_outDim, htoks_len]; exact k.isLt⟩ := by
      intro i k
      dsimp only [acc1]
      rw [ratLayersToStackAux_eval_append_pt aha x acc (compileMonomLayers dCur toks)
        (LayerStack.nil (K + 2)) i ⟨k.val, by rw [hd1]; exact k.isLt⟩]
      rw [ratLayersToStackAux_eval_cast hd_eq (compileMonomLayers dCur toks) aha y0 y0'
        (fun _ _ => rfl) i]
    have hmon_spec := compileMonomLayers_spec (K := K) (d := dCur) (by omega) toks htoks_lt
      (by rw [htoks_len]; omega) w y0'
      (fun i => by simpa [y0'] using (hpres i ⟨0, by omega⟩).trans (hx0 i))
      (fun i tok htok => by
        simpa [y0'] using (hpres i ⟨1 + tok, by omega⟩).trans (hxTok i tok htok))
    have hpres1 : ∀ i (k : Fin (K + 2)),
        (ratLayersToStackAux (LayerStack.nil (K + 2)) acc1).eval aha x i
          ⟨k.val, by rw [hd1]; omega⟩ = x i k := by
      intro i k
      rw [hstep_eq i ⟨k.val, by omega⟩]
      exact (hmon_spec.1 i ⟨k.val, by omega⟩).trans (hpres i k)
    have hnone1 : ∀ i,
        (ratLayersToStackAux (LayerStack.nil (K + 2)) acc1).eval aha x i
          ⟨K + 2 + 2 * D - 1, by rw [hd1]; omega⟩ = (1 : ℝ) / ((w.length + 1 : ℕ) : ℝ) ^ D := by
      intro i
      rw [hstep_eq i ⟨K + 2 + 2 * D - 1, by omega⟩]
      exact (hmon_spec.1 i ⟨K + 2 + 2 * D - 1, by omega⟩).trans (hnone i)
    have hprod_toks : (toks.map (xTokIdx w)).prod =
        ((evalMonom t.2 (fun idx => if h : idx < K then parikh w ⟨idx, h⟩ else 0) : ℤ) : ℝ) /
          ((w.length + 1 : ℕ) : ℝ) ^ D := by
      have hm1 : ((t.2.map (· + 1)).map (xTokIdx w)).prod =
          ((evalMonom t.2 (fun idx => if h : idx < K then parikh w ⟨idx, h⟩ else 0) : ℤ) : ℝ) /
            ((w.length + 1 : ℕ) : ℝ) ^ t.2.length := by
        have hsub : ∀ m : List ℕ, (∀ v ∈ m, v < K) →
            ((m.map (· + 1)).map (xTokIdx w)).prod =
              ((evalMonom m (fun idx => if h : idx < K then parikh w ⟨idx, h⟩ else 0) : ℤ) : ℝ) /
                ((w.length + 1 : ℕ) : ℝ) ^ m.length := by
          intro m
          induction m with
          | nil => intro _; simp [evalMonom_nil]
          | cons v vs ihv =>
            intro hv
            have hvK : v < K := hv v List.mem_cons_self
            rw [List.map_cons, List.map_cons, List.prod_cons,
              ihv fun u hu => hv u (List.mem_cons_of_mem v hu)]
            have hx : xTokIdx w (v + 1) = (parikh w ⟨v, hvK⟩ : ℝ) / ((w.length + 1 : ℕ) : ℝ) := by
              simp [xTokIdx, hvK, parikhR_eq_cast]
            simp only [evalMonom_cons, List.length_cons, pow_succ,
              Int.cast_mul, hvK, ↓reduceDIte, Int.cast_natCast, hx]
            ring
        exact hsub t.2 ht_ok.2
      have hm2 : (((List.range (D - t.2.length)).map fun _ => 0).map (xTokIdx w)).prod =
          (1 : ℝ) / ((w.length + 1 : ℕ) : ℝ) ^ (D - t.2.length) := by
        have hrep : ∀ n : ℕ, (((List.range n).map fun _ => 0).map (xTokIdx w)).prod =
            (1 : ℝ) / ((w.length + 1 : ℕ) : ℝ) ^ n := by
          intro n; induction n with
          | zero => simp
          | succ n ihn =>
            rw [List.range_succ, List.map_append, List.map_append, List.prod_append, ihn]
            simp [xTokIdx, pow_succ]; ring
        exact hrep (D - t.2.length)
      simp only [toks, List.map_append, List.prod_append, hm1, hm2]
      rw [div_mul_div_comm, mul_one, ← pow_add, Nat.add_sub_of_le ht_ok.1]
    have hnew1 : ∀ i,
        (ratLayersToStackAux (LayerStack.nil (K + 2)) acc1).eval aha x i
          ⟨dCur + 2 * D - 1, by rw [hd1]; omega⟩ =
        ((evalMonom t.2 (fun idx => if h : idx < K then parikh w ⟨idx, h⟩ else 0) : ℤ) : ℝ) /
          ((w.length + 1 : ℕ) : ℝ) ^ D := by
      intro i
      rw [hstep_eq i ⟨dCur + 2 * D - 1, by omega⟩]
      have h := hmon_spec.2 i
      rw [hprod_toks] at h
      convert h using 2
      apply Fin.ext; dsimp; omega
    obtain ⟨hd', hunif', hnone', hterms'⟩ := ih (dCur + 2 * D) acc1 hd1 (by omega) hunif1
      (fun t' ht' => hts t' (List.mem_cons_of_mem t ht')) hpres1 hnone1
    obtain ⟨_, hkeep_t⟩ := eval_termFold_preserve_coord hD_pos w x hx0 hxTok
      (dCur + 2 * D - 1)
      (((evalMonom t.2 (fun idx => if h : idx < K then parikh w ⟨idx, h⟩ else 0) : ℤ) : ℝ) /
        ((w.length + 1 : ℕ) : ℝ) ^ D)
      rest (dCur + 2 * D) acc1 hd1 (by omega) (by omega)
      (fun t' ht' => hts t' (List.mem_cons_of_mem t ht')) hnew1 hpres1
    have hstep_fold :
        ((t :: rest).foldl (termFoldStep D) (dCur, acc)).2 =
          (rest.foldl (termFoldStep D) (dCur + 2 * D, acc1)).2 := rfl
    have hd_tot : ratLayersOutDim (K + 2)
        ((t :: rest).foldl (termFoldStep D) (dCur, acc)).2 = dCur + 2 * D * (t :: rest).length := by
      rw [hstep_fold, hd', List.length_cons]
      ring
    refine ⟨hd_tot, by rw [hstep_fold]; exact hunif',
      fun i => hnone' i, fun i j => ?_⟩
    cases j using Fin.cases with
    | zero =>
      refine Eq.trans ?_ (hkeep_t i)
      change (ratLayersToStackAux (LayerStack.nil (K + 2))
        (rest.foldl (termFoldStep D) (dCur + 2 * D, acc1)).2).eval aha x i _ = _
      congr 1
      apply Fin.ext; dsimp; omega
    | succ j' =>
      have h := hterms' i j'
      change (ratLayersToStackAux (LayerStack.nil (K + 2))
        (rest.foldl (termFoldStep D) (dCur + 2 * D, acc1)).2).eval aha x i _ = _
      refine Eq.trans ?_ h
      congr 1
      apply Fin.ext; dsimp
      have : dCur + 2 * D + 2 * D * (j'.val + 1) = dCur + 2 * D * (j'.val + 1 + 1) := by ring
      omega

private lemma eval_finalLayer_val {d0 D n : ℕ} (hD_pos : 1 ≤ D) (Q : SparsePoly)
    (vNat : ℕ → ℕ) (denR : ℝ) (hden_pos : 0 < denR)
    (dPre : ℕ) (hdPre : dPre = d0 + 2 * D + 2 * D * Q.length)
    (y : Fin n → Fin dPre → ℝ) (i : Fin n)
    (hz_none : y i ⟨d0 + 2 * D - 1, by rw [hdPre]; omega⟩ = 1 / denR)
    (hz_term : ∀ j : Fin Q.length,
      y i ⟨d0 + 2 * D + 2 * D * (j.val + 1) - 1, by
        have : 2 * D * (j.val + 1) ≤ 2 * D * Q.length :=
          Nat.mul_le_mul_left (2 * D) (Nat.succ_le_of_lt j.isLt)
        rw [hdPre]; omega⟩ = ((evalMonom Q[j].2 vNat : ℤ) : ℝ) / denR) :
    ((mkFinalLayer d0 D Q).toAttentionLayer dPre).eval aha .unmasked y i
      ⟨0, (by simp [RatUnmaskedLayer.outDim, mkFinalLayer, ratPLOutDim])⟩ =
      ((1 / 2 : ℝ) - |((evalSparse Q vNat : ℤ) : ℝ)|) / denR := by
  have hdiv_lt : ∀ {a b c : ℕ}, 0 < b → a < b * c → a / b < c := fun hb h =>
    (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [mul_comm])
  set z := y i
  have hdot_row : ∀ (fC : IntCoeff → IntCoeff),
      (∑ k : Fin dPre,
        ((((((List.range (d0 + 2 * D)).map fun _ => RatCoeff.zero) ++
          Q.flatMap fun t =>
            ((List.range (2 * D - 1)).map fun _ => RatCoeff.zero) ++
              [RatCoeff.ofIntCoeff (fC t.1)])[k.val]?).getD RatCoeff.zero).toReal) * z k) =
      (∑ j : Fin Q.length, ((fC Q[j].1).toInt : ℝ) *
        (((evalMonom Q[j].2 vNat : ℤ) : ℝ) / denR)) := by
    intro fC
    let row := ((List.range (d0 + 2 * D)).map fun _ => RatCoeff.zero) ++
      Q.flatMap fun t =>
        ((List.range (2 * D - 1)).map fun _ => RatCoeff.zero) ++
          [RatCoeff.ofIntCoeff (fC t.1)]
    have hrow_at : ∀ (k : ℕ) (hk : k < dPre),
        (row[k]?.getD RatCoeff.zero).toReal =
          if h1 : d0 + 2 * D ≤ k ∧ (k - (d0 + 2 * D)) % (2 * D) = 2 * D - 1 then
            ((fC (Q[(k - (d0 + 2 * D)) / (2 * D)]'(hdiv_lt (by omega)
              (by rw [hdPre] at hk; omega))).1).toInt : ℝ)
          else 0 := by
      intro k hk
      by_cases hlow : k < d0 + 2 * D
      · have hnot : ¬ (d0 + 2 * D ≤ k ∧ (k - (d0 + 2 * D)) % (2 * D) = 2 * D - 1) := by omega
        simp only [hnot, ↓reduceDIte, row]
        rw [List.getElem?_append_left (by simp [hlow]), List.getElem?_eq_getElem (by simp [hlow])]
        simp [RatCoeff.toReal_zero]
      · have hge : d0 + 2 * D ≤ k := not_lt.mp hlow
        simp only [row]
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_map, List.length_range]
        have hchunk : ∀ (ls : SparsePoly) (idx : ℕ) (hidx : idx < 2 * D * ls.length),
            ((ls.flatMap fun t =>
              ((List.range (2 * D - 1)).map fun _ => RatCoeff.zero) ++
                [RatCoeff.ofIntCoeff (fC t.1)])[idx]?.getD RatCoeff.zero).toReal =
            if idx % (2 * D) = 2 * D - 1 then
              ((fC (ls[idx / (2 * D)]'(hdiv_lt (by omega) hidx)).1).toInt : ℝ)
            else 0 := by
          intro ls
          induction ls with
          | nil => intro idx hidx; simp at hidx
          | cons a ts ihts =>
            intro idx hidx
            simp only [List.flatMap_cons]
            have hlen_a : (((List.range (2 * D - 1)).map fun _ => RatCoeff.zero) ++
                [RatCoeff.ofIntCoeff (fC a.1)]).length = 2 * D := by simp; omega
            by_cases hlt : idx < 2 * D
            · rw [List.getElem?_append_left (by omega)]
              have hq0 : idx / (2 * D) = 0 := Nat.div_eq_of_lt hlt
              have hmod : idx % (2 * D) = idx := Nat.mod_eq_of_lt hlt
              rw [hmod]
              by_cases hlast : idx = 2 * D - 1
              · subst hlast
                rw [List.getElem?_append_right (by simp)]
                simp [hq0, RatCoeff.toReal_ofIntCoeff]
              · rw [List.getElem?_append_left (by simp; omega),
                  List.getElem?_eq_getElem (by simp; omega)]
                simp [hlast, RatCoeff.toReal_zero]
            · have hge_a : 2 * D ≤ idx := not_lt.mp hlt
              rw [List.getElem?_append_right (by omega), hlen_a]
              have hsub_lt : idx - 2 * D < 2 * D * ts.length := by
                simp only [List.length_cons] at hidx
                have : 2 * D * (ts.length + 1) = 2 * D + 2 * D * ts.length := by ring
                omega
              rw [ihts (idx - 2 * D) hsub_lt]
              have hmod : (idx - 2 * D) % (2 * D) = idx % (2 * D) := (Nat.mod_eq_sub_mod hge_a).symm
              have hdiv : (idx - 2 * D) / (2 * D) + 1 = idx / (2 * D) := by
                have h := Nat.div_eq_sub_div (by omega) hge_a; omega
              rw [hmod]
              split_ifs with hm
              · congr 2
                have hget : ts[(idx - 2 * D) / (2 * D)]'(hdiv_lt (by omega) hsub_lt) =
                    (a :: ts)[idx / (2 * D)]'(hdiv_lt (by omega) hidx) := by
                  simp only [← hdiv, List.getElem_cons_succ]
                rw [hget]
              · rfl
        have hsub_lt : k - (d0 + 2 * D) < 2 * D * Q.length := by rw [hdPre] at hk; omega
        rw [hchunk Q (k - (d0 + 2 * D)) hsub_lt]
        simp only [hge, true_and]
        split_ifs <;> rfl
    let emb : Fin Q.length ↪ Fin dPre :=
      ⟨fun j => ⟨d0 + 2 * D + 2 * D * (j.val + 1) - 1, by
        have : 2 * D * (j.val + 1) ≤ 2 * D * Q.length :=
          Nat.mul_le_mul_left (2 * D) (Nat.succ_le_of_lt j.isLt)
        rw [hdPre]; omega⟩,
       fun j₁ j₂ h => Fin.ext (by
         have h1 : d0 + 2 * D + 2 * D * (j₁.val + 1) - 1 =
             d0 + 2 * D + 2 * D * (j₂.val + 1) - 1 := congrArg Fin.val h
         have h2 : 2 * D * (j₁.val + 1) = 2 * D * (j₂.val + 1) := by omega
         have h3 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * D) h2
         omega)⟩
    have hemb : ∀ j : Fin Q.length, (emb j).val = d0 + 2 * D + 2 * D * (j.val + 1) - 1 :=
      fun _ => rfl
    have hsum_filt :
        (∑ k : Fin dPre, (row[k.val]?.getD RatCoeff.zero).toReal * z k) =
        ∑ k ∈ Finset.univ.map emb, (row[k.val]?.getD RatCoeff.zero).toReal * z k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      rw [hrow_at k.val k.isLt]
      split_ifs with hcond
      · exfalso; apply hk
        rw [Finset.mem_map]
        have hq_lt : (k.val - (d0 + 2 * D)) / (2 * D) < Q.length :=
          hdiv_lt (by omega)
            (by have hlt : k.val < d0 + 2 * D + 2 * D * Q.length := hdPre ▸ k.isLt; omega)
        refine ⟨⟨(k.val - (d0 + 2 * D)) / (2 * D), hq_lt⟩, Finset.mem_univ _, Fin.ext ?_⟩
        have hdm := Nat.div_add_mod (k.val - (d0 + 2 * D)) (2 * D)
        have hmul : 2 * D * ((k.val - (d0 + 2 * D)) / (2 * D) + 1) =
            2 * D * ((k.val - (d0 + 2 * D)) / (2 * D)) + 2 * D := by ring
        rw [hemb]
        dsimp only
        omega
      · simp
    rw [hsum_filt, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hrow_at (emb j).val (emb j).isLt]
    have hge : d0 + 2 * D ≤ (emb j).val := by
      rw [hemb]
      have : 2 * D ≤ 2 * D * (j.val + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    have hsub : (emb j).val - (d0 + 2 * D) = 2 * D * j.val + (2 * D - 1) := by
      rw [hemb]
      have : 2 * D * (j.val + 1) = 2 * D * j.val + 2 * D := by ring
      omega
    have hmod : ((emb j).val - (d0 + 2 * D)) % (2 * D) = 2 * D - 1 := by
      rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hdiv : ((emb j).val - (d0 + 2 * D)) / (2 * D) = j.val := by
      rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    simp only [hge, hmod, and_self, ↓reduceDIte, hdiv]
    rw [show z (emb j) = ((evalMonom Q[j].2 vNat : ℤ) : ℝ) / denR from hz_term j]
    rfl
  have hsum_list : ∀ (fC : IntCoeff → IntCoeff),
      (∑ j : Fin Q.length, ((fC Q[j].1).toInt : ℝ) *
        (((evalMonom Q[j].2 vNat : ℤ) : ℝ) / denR)) =
      (((Q.map fun t => (fC t.1).toInt * evalMonom t.2 vNat).sum : ℤ) : ℝ) / denR := by
    intro fC
    have h1 : ∀ l : SparsePoly,
        (∑ j : Fin l.length, ((fC l[j].1).toInt : ℝ) * ((evalMonom l[j].2 vNat : ℤ) : ℝ)) =
        (((l.map fun t => (fC t.1).toInt * evalMonom t.2 vNat).sum : ℤ) : ℝ) := by
      intro l; induction l with
      | nil => simp
      | cons a ts ihl =>
        rw [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul]
        change (∑ j : Fin (ts.length + 1), _) = _
        rw [Fin.sum_univ_succ]
        change ((fC a.1).toInt : ℝ) * ((evalMonom a.2 vNat : ℤ) : ℝ) +
          (∑ j : Fin ts.length, ((fC ts[j].1).toInt : ℝ) * ((evalMonom ts[j].2 vNat : ℤ) : ℝ)) = _
        rw [ihl]
    rw [← h1 Q, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hRow0 :
      (∑ k : Fin dPre,
        ((((((List.range (d0 + 2 * D)).map fun _ => RatCoeff.zero) ++
          Q.flatMap fun t =>
            ((List.range (2 * D - 1)).map fun _ => RatCoeff.zero) ++
              [RatCoeff.ofIntCoeff t.1])[k.val]?).getD RatCoeff.zero).toReal) * z k) =
      ((evalSparse Q vNat : ℤ) : ℝ) / denR := by
    simpa [evalSparse] using (hdot_row id).trans (hsum_list id)
  have hRow1 :
      (∑ k : Fin dPre,
        ((((((List.range (d0 + 2 * D)).map fun _ => RatCoeff.zero) ++
          Q.flatMap fun t =>
            ((List.range (2 * D - 1)).map fun _ => RatCoeff.zero) ++
              [RatCoeff.ofIntCoeff t.1.neg])[k.val]?).getD RatCoeff.zero).toReal) * z k) =
      -(((evalSparse Q vNat : ℤ) : ℝ) / denR) := by
    have h := (hdot_row IntCoeff.neg).trans (hsum_list IntCoeff.neg)
    have hneg : (Q.map fun t => t.1.neg.toInt * evalMonom t.2 vNat).sum = -evalSparse Q vNat := by
      simpa [spNeg_eq_map, evalSparse_eq_sum, List.map_map, Function.comp_def] using
        evalSparse_spNeg Q vNat
    rw [h, hneg, Int.cast_neg, neg_div]
  have hRow2 :
      (∑ k : Fin dPre,
        (((((List.range (d0 + 2 * D - 1)).map fun _ => RatCoeff.zero) ++
          [RatCoeff.one])[k.val]?).getD RatCoeff.zero).toReal * z k) = 1 / denR := by
    rw [Finset.sum_eq_single ⟨d0 + 2 * D - 1, by rw [hdPre]; omega⟩]
    · rw [List.getElem?_append_right (by simp)]
      simp [RatCoeff.toReal_one, hz_none]
    · intro k _ hk
      by_cases hlt : k.val < d0 + 2 * D - 1
      · rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_eq_getElem (by simp [hlt])]
        simp [RatCoeff.toReal_zero]
      · have hgt : d0 + 2 * D ≤ k.val := by
          have hne : k.val ≠ d0 + 2 * D - 1 := fun h => hk (Fin.ext h)
          omega
        rw [List.getElem?_eq_none (by simp; omega)]
        simp [RatCoeff.toReal_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hSndZero : ∀ (r : List RatCoeff) (hr : r.length ≤ dPre) (u : Fin dPre → ℝ),
      (∑ k : Fin dPre, (r[dPre + k.val]?.getD RatCoeff.zero).toReal * u k) = 0 := by
    intro r hr u
    exact Finset.sum_eq_zero fun k _ => by
      rw [List.getElem?_eq_none (by omega)]; simp [RatCoeff.toReal_zero]
  have hfm_len : ∀ (fC : IntCoeff → IntCoeff) (l : SparsePoly),
      (l.flatMap fun t => ((List.range (2 * D - 1)).map fun _ => RatCoeff.zero) ++
        [RatCoeff.ofIntCoeff (fC t.1)]).length = 2 * D * l.length := by
    intro fC l; induction l with
    | nil => simp
    | cons a ts ihl =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
        List.length_singleton, ihl]
      simp only [List.length_cons]
      have : 2 * D * (ts.length + 1) = 2 * D + 2 * D * ts.length := by ring
      omega
  have hlen_pos : (((List.range (d0 + 2 * D)).map fun _ => RatCoeff.zero) ++
      Q.flatMap fun t => ((List.range (2 * D - 1)).map fun _ => RatCoeff.zero) ++
        [RatCoeff.ofIntCoeff t.1]).length ≤ dPre := by
    have h := hfm_len (fun c => c) Q
    rw [List.length_append, List.length_map, List.length_range, h, hdPre]
  have hlen_neg : (((List.range (d0 + 2 * D)).map fun _ => RatCoeff.zero) ++
      Q.flatMap fun t => ((List.range (2 * D - 1)).map fun _ => RatCoeff.zero) ++
        [RatCoeff.ofIntCoeff t.1.neg]).length ≤ dPre := by
    rw [List.length_append, List.length_map, List.length_range, hfm_len IntCoeff.neg Q, hdPre]
  have hlen_none : (((List.range (d0 + 2 * D - 1)).map fun _ => RatCoeff.zero) ++
      [RatCoeff.one]).length ≤ dPre := by
    rw [List.length_append, List.length_map, List.length_range, List.length_singleton, hdPre]
    omega
  change (ratPLToPL (dPre + dPre) (mkFinalLayer d0 D Q).C).eval (appendVec z _)
    ⟨0, (by change 0 < 1; omega)⟩ = _
  refine (eval_ratPLToPL_mkFinalLayer_C d0 D Q dPre _ ⟨0, Nat.zero_lt_one⟩).trans ?_
  simp only [eval_comp, eval_id, eval_ofAffine, eval_relu, Fin.sum_univ_three,
    Function.update_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (0 : ℕ) ≠ 1 by omega, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
    show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, RatCoeff.toReal_zero,
    RatCoeff.toReal_negOne, RatCoeff.toReal_half, add_zero, Fin.sum_univ_add,
    appendVec_castAdd, appendVec_natAdd, Fin.val_castAdd, Fin.val_natAdd,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [hSndZero _ hlen_pos, hSndZero _ hlen_neg, hSndZero _ hlen_none,
    add_zero, add_zero, add_zero, hRow0, hRow1, hRow2]
  set valR : ℝ := ((evalSparse Q vNat : ℤ) : ℝ)
  have habs : max 0 (valR / denR) + max 0 (-(valR / denR)) = |valR| / denR := by
    have hdiv : |valR| / denR = |valR / denR| := by rw [abs_div, abs_of_pos hden_pos]
    rw [hdiv]
    rcases le_total 0 (valR / denR) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonpos h]; ring
  calc
    -1 * max 0 (valR / denR) + -1 * max 0 (-(valR / denR)) + 1 / 2 * (1 / denR)
        = (1 / 2) / denR - (max 0 (valR / denR) + max 0 (-(valR / denR))) := by ring
    _ = (1 / 2) / denR - |valR| / denR := by rw [habs]
    _ = (1 / 2 - |valR|) / denR := by ring

private lemma ratLayersToStackAux_eval_list_eq {d n : ℕ} {ls₁ ls₂ : List RatUnmaskedLayer}
    (h : ls₁ = ls₂) (wt : WeightNormalizer) (x : Fin n → Fin d → ℝ)
    (i : Fin n) (k : ℕ) (hk₁ : k < ratLayersOutDim d ls₁) (hk₂ : k < ratLayersOutDim d ls₂) :
    (ratLayersToStackAux (LayerStack.nil d) ls₁).eval wt x i ⟨k, hk₁⟩ =
    (ratLayersToStackAux (LayerStack.nil d) ls₂).eval wt x i ⟨k, hk₂⟩ := by
  subst h; rfl

private lemma ratNoPE_inputSeq_eq (T : RatNoPE_AHAT) (w : List (Fin T.alphaSize))
    (i : Fin (w.length + 1)) (c : Fin T.inDim) :
    T.toTransformer.inputSeq w i c =
      ((((T.tokenEmList[match tokOf w i with | none => 0 | some a => a.val + 1]?).getD [])[c.val]?
        ).getD RatCoeff.zero).toReal := by
  by_cases h : i.val < w.length <;>
    simp [RatNoPE_AHAT.toTransformer_tokenEm, RatNoPE_AHAT.toTransformer_pe_noPE,
      Transformer.inputSeq_eq_add, noPE_eq_zero, tokOf_eq_ite, h]

private lemma compileSparsePolyToNoPE_inputSeq {K : ℕ} (Q : SparsePoly) (w : List (Fin K))
    (i : Fin (w.length + 1)) (c : Fin (K + 2)) :
    (compileSparsePolyToNoPE K Q).toTransformer.inputSeq w i c =
      if c.val = 0 || c.val = 1 + (match tokOf w i with | none => 0 | some a => a.val + 1)
      then 1 else 0 := by
  have htokEm : (compileSparsePolyToNoPE K Q).tokenEmList =
      (List.range (K + 1)).map fun rowIdx =>
        (List.range (K + 2)).map fun c' =>
          if c' = 0 || c' = 1 + rowIdx then RatCoeff.one else RatCoeff.zero := rfl
  have hc : c.val < K + 2 := c.isLt
  rw [ratNoPE_inputSeq_eq (compileSparsePolyToNoPE K Q) w i c, htokEm]
  cases h : tokOf (α := Fin (compileSparsePolyToNoPE K Q).alphaSize) w i with
  | none =>
    have h0 : (0 : ℕ) < K + 1 := Nat.succ_pos K
    have h' : tokOf w i = none := h
    rw [h', List.getElem?_map, List.getElem?_range h0, Option.map_some, Option.getD_some,
      List.getElem?_map, List.getElem?_range hc, Option.map_some, Option.getD_some]
    split_ifs <;> simp [RatCoeff.toReal_one, RatCoeff.toReal_zero]
  | some a =>
    have ha : a.val + 1 < K + 1 := Nat.succ_lt_succ a.isLt
    have h' : tokOf w i = some a := h
    rw [h', List.getElem?_map, List.getElem?_range ha, Option.map_some, Option.getD_some,
      List.getElem?_map, List.getElem?_range hc, Option.map_some, Option.getD_some]
    split_ifs <;> simp [RatCoeff.toReal_one, RatCoeff.toReal_zero]

/-- Main correctness theorem for `compileSparsePolyToNoPE`: the compiled uniform unmasked
`RatNoPE_AHAT` accepts `w : List (Fin K)` iff `evalSparse Q (parikh w) = 0`, under both `aha`
and `softmax`. -/
theorem compileSparsePolyToNoPE_accepts {K : ℕ} {Q : SparsePoly} (hQ : allVarsLt K Q)
    (w : List (Fin K)) :
    (w ∈ (compileSparsePolyToNoPE K Q).toTransformer.accepts aha ↔
      evalSparse Q (fun i => if h : i < K then parikh w ⟨i, h⟩ else 0) = 0) ∧
    (compileSparsePolyToNoPE K Q).toTransformer.layers.AllUniform := by
  let T := compileSparsePolyToNoPE K Q
  let d0 := K + 2
  let D := maxDegPlusOne Q
  have hD_pos : 1 ≤ D := by simp [D, maxDegPlusOne_eq]
  have hD_ge : ∀ t ∈ Q, t.2.length ≤ D := by
    have haux : ∀ (l : SparsePoly) (init : ℕ), ∀ t ∈ l,
        t.2.length ≤ l.foldl (fun acc t' => acc + (t'.2.length - acc)) init := by
      intro l
      induction l with
      | nil => intro _ _ ht; exact absurd ht List.not_mem_nil
      | cons a ts ih =>
        intro init t ht
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp ht with rfl | hts
        · have hmono : ∀ (l' : SparsePoly) (x : ℕ),
              x ≤ l'.foldl (fun acc t' => acc + (t'.2.length - acc)) x := by
            intro l'; induction l' with
            | nil => intro _; exact le_rfl
            | cons _ _ ih' => intro _; exact le_trans (Nat.le_add_right _ _) (ih' _)
          exact le_trans (by omega) (hmono ts _)
        · exact ih _ t hts
    intro t ht
    have := haux Q 0 t ht
    simp only [D, maxDegPlusOne_eq]; omega
  let noneToks : List ℕ := (List.range D).map fun _ => 0
  let noneLayers : List RatUnmaskedLayer := compileMonomLayers d0 noneToks
  let termLayers : List RatUnmaskedLayer := (Q.foldl (termFoldStep D) (d0 + 2 * D, [])).2
  let finalLayer := mkFinalLayer d0 D Q
  have hNone_dim : ratLayersOutDim d0 noneLayers = d0 + 2 * D := by
    simp [noneLayers, compileMonomLayers_outDim, noneToks]
  have hNone_unif : ∀ L ∈ noneLayers, L.A = zeroPLSteps ∧ L.B = zeroPLSteps :=
    compileMonomLayers_uniform d0 noneToks
  have hBase_in : ∀ i,
      (T.toTransformer.inputSeq w i ⟨0, by change 0 < K + 2; omega⟩ = 1) ∧
      (∀ (t : ℕ) (ht : t < K + 1),
        T.toTransformer.inputSeq w i ⟨1 + t, by change 1 + t < K + 2; omega⟩ =
          if (match tokOf w i with | none => 0 | some a => a.val + 1) = t then 1 else 0) := by
    intro i
    refine ⟨(compileSparsePolyToNoPE_inputSeq Q w i ⟨0, by omega⟩).trans (by simp),
      fun t ht => (compileSparsePolyToNoPE_inputSeq Q w i ⟨1 + t, by omega⟩).trans ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    split_ifs <;> first | rfl | omega
  have hNone_spec := compileMonomLayers_spec (K := K) (d := d0) le_rfl noneToks
    (fun t ht => by simp [noneToks] at ht; omega) (by simp [noneToks]; omega)
    w (T.toTransformer.inputSeq w) (fun i => (hBase_in i).1) (fun i t ht => (hBase_in i).2 t ht)
  have hNone_val : ∀ i,
      (ratLayersToStackAux (LayerStack.nil d0) noneLayers).eval aha (T.toTransformer.inputSeq w) i
        ⟨d0 + 2 * D - 1, by rw [hNone_dim]; omega⟩ = (1 : ℝ) / ((w.length + 1 : ℕ) : ℝ) ^ D := by
    intro i
    have h := hNone_spec.2 i
    have hlen : noneToks.length = D := by simp [noneToks]
    have hprod : (noneToks.map (xTokIdx w)).prod = (1 : ℝ) / ((w.length + 1 : ℕ) : ℝ) ^ D := by
      have hrep : ∀ n : ℕ, (((List.range n).map fun _ => 0).map (xTokIdx w)).prod =
          (1 : ℝ) / ((w.length + 1 : ℕ) : ℝ) ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ihn =>
          rw [List.range_succ, List.map_append, List.map_append, List.prod_append, ihn]
          simp [xTokIdx, pow_succ]; ring
      exact hrep D
    rw [hprod] at h
    dsimp only [noneLayers]
    refine Eq.trans ?_ h
    congr 1
    apply Fin.ext; dsimp; rw [hlen]
  obtain ⟨hdMid, hunifMid, hMidNone, hMidTerms⟩ := eval_termFold hD_pos w
    (T.toTransformer.inputSeq w) (fun i => (hBase_in i).1) (fun i t ht => (hBase_in i).2 t ht)
    Q (d0 + 2 * D) noneLayers hNone_dim le_rfl hNone_unif
    (fun t ht => ⟨hD_ge t ht, hQ t ht⟩) (fun i k => hNone_spec.1 i k) hNone_val
  have hpre_eq : noneLayers ++ termLayers = (Q.foldl (termFoldStep D) (d0 + 2 * D, noneLayers)).2 :=
    (termFoldStep_append D Q (d0 + 2 * D) noneLayers).symm
  have hAllUnif : T.toTransformer.layers.AllUniform := by
    refine ratLayersToStackAux_allUniform (LayerStack.nil d0)
      (by simp [LayerStack.allUniform_nil]) _ ?_
    intro L hL
    simp only [T, compileSparsePolyToNoPE_layers, List.mem_append, List.mem_singleton] at hL
    rcases hL with h | rfl
    · change L ∈ noneLayers ∨ L ∈ termLayers at h
      exact hunifMid L (hpre_eq ▸ List.mem_append.mpr h)
    · exact ⟨rfl, rfl⟩
  refine ⟨?_, hAllUnif⟩
  set preLayers := noneLayers ++ termLayers
  have hdPre : ratLayersOutDim d0 preLayers = d0 + 2 * D + 2 * D * Q.length := by
    rw [show preLayers = _ from hpre_eq]; exact hdMid
  let yPre :=
    (ratLayersToStackAux (LayerStack.nil d0) preLayers).eval aha (T.toTransformer.inputSeq w)
  have hT_outDim : T.outDim = 1 := compileSparsePolyToNoPE_outDim K Q
  have hden_pos : (0 : ℝ) < ((w.length + 1 : ℕ) : ℝ) ^ D := by positivity
  have hFinalVal :
      dot T.toTransformer.acceptVec (T.toTransformer.eval aha w (Fin.last w.length)) =
        ((1 / 2 : ℝ) -
          |((evalSparse Q (fun idx => if h : idx < K then parikh w ⟨idx, h⟩ else 0) : ℤ) : ℝ)|) /
          ((w.length + 1 : ℕ) : ℝ) ^ D := by
    have hstep_f :
        T.toTransformer.eval aha w (Fin.last w.length) ⟨0, by rw [hT_outDim]; omega⟩ =
        (finalLayer.toAttentionLayer (ratLayersOutDim d0 preLayers)).eval aha .unmasked yPre
          (Fin.last w.length) ⟨0, by rw [mkFinalLayer_outDim]; omega⟩ := by
      have h1 := ratLayersToStackAux_eval_append_pt aha (T.toTransformer.inputSeq w)
        preLayers [finalLayer] (LayerStack.nil d0) (Fin.last w.length)
        ⟨0, by rw [ratLayersOutDim_append]; change 0 < 1; omega⟩
      exact h1
    have hdot_eq : dot T.toTransformer.acceptVec (T.toTransformer.eval aha w (Fin.last w.length)) =
        T.toTransformer.eval aha w (Fin.last w.length) ⟨0, by rw [hT_outDim]; omega⟩ := by
      simp only [dot_eq_sum]
      have hcard : ∀ (f : Fin T.outDim → ℝ),
          (∑ k : Fin T.outDim, f k) = f ⟨0, by rw [hT_outDim]; omega⟩ := by
        intro f
        rw [Finset.sum_eq_single ⟨0, by rw [hT_outDim]; omega⟩]
        · intro k _ hk; exfalso; apply hk; apply Fin.ext; have := k.isLt; omega
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcard]
      simp [T, RatNoPE_AHAT.toTransformer_acceptVec, compileSparsePolyToNoPE_acceptVecList,
        RatCoeff.toReal_one]
    rw [hdot_eq, hstep_f]
    exact eval_finalLayer_val hD_pos Q
      (fun idx => if h : idx < K then parikh w ⟨idx, h⟩ else 0)
      (((w.length + 1 : ℕ) : ℝ) ^ D) hden_pos (ratLayersOutDim d0 preLayers) hdPre yPre
      (Fin.last w.length)
      ((ratLayersToStackAux_eval_list_eq (d := d0) hpre_eq aha (T.toTransformer.inputSeq w)
        (Fin.last w.length) (d0 + 2 * D - 1) (by rw [hdPre]; omega) (by rw [hdMid]; omega)).trans
        (hMidNone (Fin.last w.length)))
      (fun j =>
        (ratLayersToStackAux_eval_list_eq (d := d0) hpre_eq aha (T.toTransformer.inputSeq w)
          (Fin.last w.length) (d0 + 2 * D + 2 * D * (j.val + 1) - 1)
          (by have : 2 * D * (j.val + 1) ≤ 2 * D * Q.length :=
                Nat.mul_le_mul_left (2 * D) (Nat.succ_le_of_lt j.isLt)
              rw [hdPre]; omega)
          (by have : 2 * D * (j.val + 1) ≤ 2 * D * Q.length :=
                Nat.mul_le_mul_left (2 * D) (Nat.succ_le_of_lt j.isLt)
              rw [hdMid]; omega)).trans
        (hMidTerms (Fin.last w.length) j))
  change 0 < dot T.toTransformer.acceptVec (T.toTransformer.eval aha w (Fin.last w.length)) ↔ _
  rw [hFinalVal, div_pos_iff_of_pos_right hden_pos]
  set zVal : ℤ := evalSparse Q (fun i => if h : i < K then parikh w ⟨i, h⟩ else 0)
  constructor
  · intro hlt
    by_contra hne
    have h1 : (1 : ℤ) ≤ |zVal| := Int.one_le_abs hne
    have h1R : (1 : ℝ) ≤ |(zVal : ℝ)| := by exact_mod_cast h1
    linarith
  · intro h0
    rw [h0]
    norm_num

/-! ### Corollary 5 (`main.tex:701-703`): Undecidability of NoPE-AHAT nonemptiness -/

/-- **Corollary 5 (`main.tex:701-703`)**: Checking whether a rational-parameter unmasked NoPE-AHAT
recognizes a nonempty language is undecidable (`¬ ComputablePred`). -/
theorem not_computablePred_ratNoPE_AHAT_nonempty :
    ¬ ComputablePred (fun T : RatNoPE_AHAT => (T.toTransformer.accepts aha).Nonempty) := by
  intro hcomp
  apply not_computablePred_solvable_bool
  refine ComputablePred.computable_of_manyOneReducible ?_ hcomp
  let f : List (Domino Bool) → RatNoPE_AHAT :=
    fun P => compileSparsePolyToNoPE (pcpToDioph P).1 (pcpToDioph P).2
  refine ⟨f, (primrec_compileSparsePolyToNoPE.comp primrec_pcpToDioph).to_comp, fun P => ?_⟩
  rw [solvable_iff_pcpToDioph P]
  have hlt := allVarsLt_pcpToDioph P
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨w, hw⟩ := exists_word_parikh v
    refine ⟨w, (compileSparsePolyToNoPE_accepts hlt w).1.mpr ?_⟩
    simpa [hw] using hv
  · rintro ⟨w, hw⟩
    exact ⟨parikh w, (compileSparsePolyToNoPE_accepts hlt w).1.mp hw⟩

/-- Emptiness (`T.toTransformer.accepts aha = ⊥`) for rational unmasked NoPE-AHATs is also
undecidable. -/
theorem not_computablePred_ratNoPE_AHAT_empty :
    ¬ ComputablePred (fun T : RatNoPE_AHAT => T.toTransformer.accepts aha = ⊥) := by
  intro hemp
  apply not_computablePred_ratNoPE_AHAT_nonempty
  exact (ComputablePred.not hemp).of_eq fun T => Set.nonempty_iff_ne_empty.symm

/-- Nonemptiness for rational unmasked NoPE softmax transformers (`softmax`) is also undecidable
(because `compileSparsePolyToNoPE` produces uniform attention layers where `softmax = aha`). -/
theorem not_computablePred_ratNoPE_SMAT_nonempty :
    ¬ ComputablePred (fun T : RatNoPE_AHAT => (T.toTransformer.accepts softmax).Nonempty) := by
  intro hcomp
  apply not_computablePred_solvable_bool
  refine ComputablePred.computable_of_manyOneReducible ?_ hcomp
  let f : List (Domino Bool) → RatNoPE_AHAT :=
    fun P => compileSparsePolyToNoPE (pcpToDioph P).1 (pcpToDioph P).2
  refine ⟨f, (primrec_compileSparsePolyToNoPE.comp primrec_pcpToDioph).to_comp, fun P => ?_⟩
  rw [solvable_iff_pcpToDioph P]
  have hlt := allVarsLt_pcpToDioph P
  have hU : (f P).toTransformer.layers.AllUniform :=
    (compileSparsePolyToNoPE_accepts hlt []).2
  have hacc_eq : (f P).toTransformer.accepts softmax = (f P).toTransformer.accepts aha := by
    have hsm : ∀ w : List (Fin (f P).alphaSize),
        (f P).toTransformer.eval softmax w = (f P).toTransformer.eval aha w := by
      intro w
      simp only [Transformer.eval_eq_layers]
      have hst : ∀ {d s n : ℕ} (st : LayerStack d s), st.AllUniform →
          ∀ x : Fin n → Fin d → ℝ, st.eval softmax x = st.eval aha x := by
        intro d s n st hst x
        induction st with
        | nil => rfl
        | snoc prev lay mode ih =>
          simp only [LayerStack.allUniform_snoc] at hst
          simp only [LayerStack.eval_snoc, ih hst.1]
          obtain ⟨c, hc⟩ := hst.2
          set y := prev.eval aha x
          cases mode with
          | unmasked =>
            funext i; simp only [AttentionLayer.eval_unmasked]
            simp_rw [hc, softmax_eq_aha_of_const c]
          | futureMasked =>
            funext i; simp only [AttentionLayer.eval_futureMasked]
            simp_rw [hc, softmax_eq_aha_of_const c]
      exact hst (f P).toTransformer.layers hU ((f P).toTransformer.inputSeq w)
    ext w
    change 0 < dot (f P).toTransformer.acceptVec
        ((f P).toTransformer.eval softmax w (Fin.last w.length)) ↔
      0 < dot (f P).toTransformer.acceptVec ((f P).toTransformer.eval aha w (Fin.last w.length))
    rw [hsm w]
  change _ ↔ ((f P).toTransformer.accepts softmax).Nonempty
  rw [hacc_eq]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨w, hw⟩ := exists_word_parikh v
    refine ⟨w, (compileSparsePolyToNoPE_accepts hlt w).1.mpr ?_⟩
    simpa [hw] using hv
  · rintro ⟨w, hw⟩
    exact ⟨parikh w, (compileSparsePolyToNoPE_accepts hlt w).1.mp hw⟩

end Papers.arxiv_2509_24024
