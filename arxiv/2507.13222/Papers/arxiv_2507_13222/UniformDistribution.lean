module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Carmen Strassle,
   Li-Yang Tan, "Computational-Statistical Tradeoffs from NP-hardness", arXiv:2507.13222,
   https://arxiv.org/abs/2507.13222. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13222.NPHardness
public import Papers.arxiv_2507_13222.UniformConceptClass
public import Papers.arxiv_2507_13222.UniformLargeSample

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Foundations.Data.BitString.WordCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform-Distribution Tradeoffs (`extensions.tex:3-83`)

Formalizes the uniform-distribution Arthur–Merlin reduction and main theorem of `extensions.tex`
(`arXiv:2507.13222`):

* `amtime_amplify_two`: two-run OR amplification boosting a perfect-soundness Arthur–Merlin
  protocol with completeness `≥ 1 / 2` to completeness `≥ 3 / 4 ≥ 2 / 3` (`AMTIMEPerfectSoundness`)
  while doubling Merlin proof length and Arthur coins.
* **Claim `claim:uniform-dist-reduction`** (`claim_uniform_dist_reduction_am` and
  `claim_uniform_dist_reduction`): reduces any `L ∈ NTIME(t(n), p(n))` to uniform-distribution
  learning of `U_{L,V}` to error `eccErrorConst E / 100` (giving an exact-`m(n)` AM protocol at
  confidence `≥ 3/4` — including the paper's `0.99` — and a `2 * m(n)` amplified AM protocol and
  `RTIME(2^{O(m(n))} T(n) log T(n) poly(t(n)))` collapse even at standard confidence `2/3`).
* **Theorem `thm:uniform`** (`unifHardClass`, `thm_uniform`, `thm_uniform_collapse`): full
  three-part extension of `thm_NP_formal` to the uniform distribution.
-/

public section

namespace Papers.arxiv_2507_13222

open Cslib Cslib.BitString Cslib.Complexity Cslib.MachineLearning Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open scoped ENNReal NNReal

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Markov slice bound and uniform-distribution decoding bridge (`extensions.tex:63-71`) -/

private theorem length_encNat_le (m : ℕ) : (encNat m).length ≤ m := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  exact Nat.lt_two_pow_self

private theorem length_chunkPrefix_of_mul {k : ℕ} (hk : 0 < k) (z : List Bool) :
    ∀ (s' : ℕ) (u : List Bool), u.length = s' * k → (chunkPrefix k z u).length = s'
  | 0, u, hu => by
    obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by simpa using hu)
    simp [chunkPrefix_nil]
  | s' + 1, [], hu => by
    simp at hu; have := Nat.mul_pos (Nat.succ_pos s') hk; omega
  | s' + 1, a :: as, hu => by
    rw [chunkPrefix_cons_of_pos hk, List.length_cons]
    exact congrArg Nat.succ (length_chunkPrefix_of_mul hk z s' ((a :: as).drop k)
      (by rw [List.length_drop, hu, Nat.succ_mul]; omega))

private theorem mem_chunkPrefix_length {k : ℕ} (hk : 0 < k) (z : List Bool) :
    ∀ (L' : ℕ) (u : List Bool), u.length = L' → k ∣ L' →
      ∀ x ∈ chunkPrefix k z u, x.length = z.length + k := by
  intro L'; induction L' using Nat.strong_induction_on with
  | ind L' ih =>
    intro u hL' hdvd x hx; cases u with
    | nil => simp [chunkPrefix_nil] at hx
    | cons a as =>
      rw [chunkPrefix_cons_of_pos hk, List.mem_cons] at hx
      obtain ⟨q', hq'⟩ := hdvd
      have hqp : 0 < q' := Nat.pos_of_ne_zero fun h0 => by
        subst h0; rw [mul_zero] at hq'; rw [hq'] at hL'; simp at hL'
      have hge : k ≤ (a :: as).length := by have := Nat.mul_le_mul_left k hqp; omega
      rcases hx with rfl | hx
      · rw [List.length_append, List.length_take, min_eq_left hge]
      · exact ih (L' - k) (by omega) ((a :: as).drop k) (by rw [List.length_drop, hL'])
          ⟨q' - 1, by rw [Nat.mul_sub_left_distrib, mul_one]; omega⟩ x hx

private theorem dec_queryCodeword_unif_of_slice_error {E : EfficientBinaryECC}
    {V : List Bool × List Bool → Bool} {ℓ : ℕ → ℕ} {n : ℕ}
    (hℓ_pos : 0 < ℓ n) (z : List Bool) (hz : z.length = n) {w : List Bool}
    (hw_len : w.length = ℓ n) (hw_first : lexFirstWitness V ℓ z = some w)
    {evalHyp : (ℕ × List Bool) × List Bool → Bool} (h : List Bool) (x_rand : Fin n → Bool)
    (herr :
      let zFin : Fin n → Bool := BitString.ofList n z
      let kIdx := idxBits E ℓ n
      (#{idx : Fin kIdx → Bool |
          evalHyp ((n, h), List.ofFn (mkUnifInput E ℓ n idx x_rand)) ≠
            unifCertConcept E V ℓ n zFin (mkUnifInput E ℓ n idx x_rand)} : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ kIdx)⁻¹ ≤ ENNReal.ofReal (eccErrorConst E)) :
    E.dec (queryCodeword evalHyp n (E.rateConst * ℓ n) (idxBits E ℓ n) h [] (List.ofFn x_rand)) =
      w := by
  classical
  set zFin : Fin n → Bool := BitString.ofList n z
  set R := E.rateConst * ℓ n
  set kIdx := idxBits E ℓ n
  set y_cw := queryCodeword evalHyp n R kIdx h [] (List.ofFn x_rand)
  have hzFin : List.ofFn zFin = z := by
    rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length hz.ge,
      List.take_of_length_le hz.le]
  have hR_pos : 0 < R := Nat.mul_pos E.rateConst_pos hℓ_pos
  have h2k_le : 2 ^ kIdx ≤ 2 * R := by
    have hsz : 0 < kIdx := Nat.size_pos.mpr hR_pos
    have hlo : 2 ^ (kIdx - 1) ≤ R := Nat.lt_size.mp (by change kIdx - 1 < kIdx; omega)
    have hpow : 2 ^ kIdx = 2 * 2 ^ (kIdx - 1) := by rw [← pow_succ', Nat.sub_add_cancel hsz]
    omega
  have hlen_enc : (E.enc w).length = R := by rw [E.enc_length, hw_len]
  have hlen_y : y_cw.length = R := length_queryCodeword ..
  apply E.dec_correct w y_cw (by rw [hw_len]; exact hlen_y)
  have hham_le_cnt : hammingDistList (E.enc w) y_cw ≤
      #{idx : Fin kIdx → Bool |
        evalHyp ((n, h), List.ofFn (mkUnifInput E ℓ n idx x_rand)) ≠
          unifCertConcept E V ℓ n zFin (mkUnifInput E ℓ n idx x_rand)} := by
    rw [hammingDistList_eq_hammingDist hlen_enc hlen_y, hammingDist]
    let emb : Fin R ↪ (Fin kIdx → Bool) :=
      ⟨fun i => BitString.ofList kIdx (BitString.binaryWord kIdx i.val), fun i j hij => by
        have hi : i.val < 2 ^ kIdx := lt_trans i.isLt (lt_two_pow_idxBits E ℓ n)
        have hj : j.val < 2 ^ kIdx := lt_trans j.isLt (lt_two_pow_idxBits E ℓ n)
        have hof := congrArg List.ofFn hij
        rw [BitString.ofFn_ofList_eq_take, BitString.ofFn_ofList_eq_take,
          List.take_append_of_le_length (BitString.length_binaryWord hi).ge,
          List.take_of_length_le (BitString.length_binaryWord hi).le,
          List.take_append_of_le_length (BitString.length_binaryWord hj).ge,
          List.take_of_length_le (BitString.length_binaryWord hj).le] at hof
        have hval := congrArg BitString.binaryValue hof
        rw [BitString.binaryValue_binaryWord, BitString.binaryValue_binaryWord] at hval
        exact Fin.ext hval⟩
    refine Finset.card_le_card_of_injOn emb (fun i hi => ?_) (fun _ _ _ _ h => emb.injective h)
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hi ⊢
    have hi_lt : i.val < 2 ^ kIdx := lt_trans i.isLt (lt_two_pow_idxBits E ℓ n)
    have hof_emb : List.ofFn (emb i) = BitString.binaryWord kIdx i.val := by
      rw [show emb i = BitString.ofList kIdx (BitString.binaryWord kIdx i.val) from rfl,
        BitString.ofFn_ofList_eq_take,
        List.take_append_of_le_length (BitString.length_binaryWord hi_lt).ge,
        List.take_of_length_le (BitString.length_binaryWord hi_lt).le]
    have hval_emb : BitString.binaryValue (List.ofFn (emb i)) = i.val := by
      rw [hof_emb, BitString.binaryValue_binaryWord]
    have hmk : List.ofFn (mkUnifInput E ℓ n (emb i) x_rand) =
        [] ++ BitString.binaryWord kIdx i.val ++ List.ofFn x_rand := by
      rw [ofFn_mkUnifInput, hof_emb, List.nil_append]
    have hyi : evalHyp ((n, h), List.ofFn (mkUnifInput E ℓ n (emb i) x_rand)) =
        y_cw[i.val]'(by rw [hlen_y]; exact i.isLt) := by
      rw [hmk, getElem_queryCodeword _ _ _ _ _ _ _ i.isLt]
    have hfi : unifCertConcept E V ℓ n zFin (mkUnifInput E ℓ n (emb i) x_rand) =
        (E.enc w)[i.val]'(by rw [hlen_enc]; exact i.isLt) := by
      rw [unifCertConcept_mkUnifInput_of_some E V ℓ (hzFin.symm ▸ hw_first), hval_emb]
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hlen_enc]; exact i.isLt)]
    rw [hyi, hfi]
    exact Ne.symm hi
  have herr_real : ((#{idx : Fin kIdx → Bool |
        evalHyp ((n, h), List.ofFn (mkUnifInput E ℓ n idx x_rand)) ≠
          unifCertConcept E V ℓ n zFin (mkUnifInput E ℓ n idx x_rand)} : ℕ) : ℝ) ≤
      eccErrorConst E * (2 ^ kIdx : ℕ) := by
    have hmul := (ENNReal.mul_inv_le_iff (pow_ne_zero kIdx two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).mp herr
    have hcast : ENNReal.ofReal (eccErrorConst E) * (2 : ℝ≥0∞) ^ kIdx =
        ENNReal.ofReal (eccErrorConst E * (2 ^ kIdx : ℕ)) := by
      rw [ENNReal.ofReal_mul (eccErrorConst_pos E).le, ENNReal.ofReal_natCast, Nat.cast_pow,
        Nat.cast_ofNat]
    rw [hcast, ← ENNReal.ofReal_natCast] at hmul
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (eccErrorConst_pos E).le
      (Nat.cast_nonneg _))).mp hmul
  have hham_real : (hammingDistList (E.enc w) y_cw : ℝ) ≤ (E.errFrac : ℝ) * (R : ℝ) := by
    have h1 : (hammingDistList (E.enc w) y_cw : ℝ) ≤
        ((#{idx : Fin kIdx → Bool |
          evalHyp ((n, h), List.ofFn (mkUnifInput E ℓ n idx x_rand)) ≠
            unifCertConcept E V ℓ n zFin (mkUnifInput E ℓ n idx x_rand)} : ℕ) : ℝ) :=
      Nat.cast_le.mpr hham_le_cnt
    have h2 : ((2 ^ kIdx : ℕ) : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast h2k_le
    have h3 : eccErrorConst E * ((2 ^ kIdx : ℕ) : ℝ) ≤ (E.errFrac : ℝ) * (R : ℝ) := by
      rw [eccErrorConst_eq]
      have hpos : (0 : ℝ) ≤ (E.errFrac : ℝ) / 2 := by
        have := Rat.cast_pos (K := ℝ).mpr E.errFrac_pos; linarith
      calc (E.errFrac : ℝ) / 2 * ((2 ^ kIdx : ℕ) : ℝ)
          ≤ (E.errFrac : ℝ) / 2 * (2 * (R : ℝ)) := mul_le_mul_of_nonneg_left h2 hpos
        _ = (E.errFrac : ℝ) * (R : ℝ) := by ring
    exact h1.trans (herr_real.trans h3)
  have hrat : (hammingDistList (E.enc w) y_cw : ℚ) ≤ E.errFrac * (E.enc w).length := by
    rw [hlen_enc]
    exact_mod_cast hham_real
  rw [E.enc_length, Nat.cast_mul] at hrat
  exact hrat

/-- **Markov slice bound** (`extensions.tex:64-70`): if `hyp` has uniform error at most `ε* / 100`
against `f` over `{0, 1}^{unifDim E ℓ n}`, then at least a `99 / 100` fraction of slices
`x_rand ∈ {0, 1}^n` have index-slice error at most `ε*`. -/
private theorem unif_markov_slice_card (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ)
    (f hyp : (Fin (unifDim E ℓ n) → Bool) → Bool)
    (herr : conceptError (PMF.uniformOfFintype (Fin (unifDim E ℓ n) → Bool)) f hyp ≤
      ENNReal.ofReal (eccErrorConst E / 100)) :
    99 * 2 ^ n ≤ 100 * #{x_rand : Fin n → Bool |
      (#{idx : Fin (idxBits E ℓ n) → Bool |
          hyp (mkUnifInput E ℓ n idx x_rand) ≠ f (mkUnifInput E ℓ n idx x_rand)} : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ idxBits E ℓ n)⁻¹ ≤ ENNReal.ofReal (eccErrorConst E)} := by
  classical
  set kIdx := idxBits E ℓ n
  let e : (Fin (unifDim E ℓ n) → Bool) ≃ (Fin kIdx → Bool) × (Fin n → Bool) :=
    { toFun := fun y => (fun i => y ⟨i.val, by rw [unifDim_eq_add]; omega⟩,
        fun j => y ⟨kIdx + j.val, by rw [unifDim_eq_add]; omega⟩)
      invFun := fun p => mkUnifInput E ℓ n p.1 p.2
      left_inv := fun y => by
        have hof : List.ofFn (mkUnifInput E ℓ n (fun i : Fin kIdx => y ⟨i.val,
          by rw [unifDim_eq_add]; omega⟩)
            (fun j : Fin n => y ⟨kIdx + j.val, by rw [unifDim_eq_add]; omega⟩)) = List.ofFn y := by
          rw [ofFn_mkUnifInput]
          apply List.ext_getElem
          · rw [List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn,
              unifDim_eq_add]
            omega
          · intro t ht1 ht2
            rw [List.getElem_append]
            split_ifs with hlt
            · simp only [List.length_ofFn] at hlt; simp
            · simp only [List.length_ofFn] at hlt
              simp only [List.length_ofFn, List.getElem_ofFn]; congr 1; ext; dsimp; omega
        funext t
        have := congrArg (fun l => l[t.val]?) hof
        simpa using this
      right_inv := fun ⟨idx, x⟩ => by
        have hof := ofFn_mkUnifInput E ℓ n idx x
        ext t
        · dsimp only
          have h := congrArg (fun l => l[t.val]?) hof
          have ht0 : t.val < idxBits E ℓ n := t.isLt
          rw [List.getElem?_ofFn, List.getElem?_append_left (by rw [List.length_ofFn]; exact ht0),
            List.getElem?_ofFn] at h
          have ht1 : t.val < unifDim E ℓ n := by rw [unifDim_eq_add]; omega
          simp only [ht1, ht0, ↓reduceDIte, Option.some.injEq] at h
          exact h
        · dsimp only
          have h := congrArg (fun l => l[kIdx + t.val]?) hof
          rw [List.getElem?_ofFn, List.getElem?_append_right (by rw [List.length_ofFn]; omega),
            List.length_ofFn, Nat.add_sub_cancel_left, List.getElem?_ofFn] at h
          have ht2 : kIdx + t.val < unifDim E ℓ n := by rw [unifDim_eq_add]; omega
          simp only [ht2, t.isLt, ↓reduceDIte, Option.some.injEq] at h
          exact h }
  -- Express `conceptError Unif f hyp` as total disagreements / `2 ^ (kIdx + n)`
  have htot_dis : (#{y : Fin (unifDim E ℓ n) → Bool | hyp y ≠ f y} : ℝ) ≤
      (eccErrorConst E / 100) * (2 ^ (unifDim E ℓ n) : ℕ) := by
    have hce : conceptError (PMF.uniformOfFintype (Fin (unifDim E ℓ n) → Bool)) f hyp =
        (#{y : Fin (unifDim E ℓ n) → Bool | hyp y ≠ f y} : ℝ≥0∞) *
          ((2 : ℝ≥0∞) ^ (unifDim E ℓ n))⁻¹ := by
      rw [conceptError_eq_sum]
      simp_rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hce] at herr
    have hmul := (ENNReal.mul_inv_le_iff (pow_ne_zero _ two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).mp herr
    have hpos : (0 : ℝ) ≤ eccErrorConst E / 100 := by have := eccErrorConst_pos E; linarith
    have hcast : ENNReal.ofReal (eccErrorConst E / 100) * (2 : ℝ≥0∞) ^ (unifDim E ℓ n) =
        ENNReal.ofReal ((eccErrorConst E / 100) * (2 ^ (unifDim E ℓ n) : ℕ)) := by
      rw [ENNReal.ofReal_mul hpos, ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast, ← ENNReal.ofReal_natCast] at hmul
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hpos (Nat.cast_nonneg _))).mp hmul
  have hsum_eq : #{y : Fin (unifDim E ℓ n) → Bool | hyp y ≠ f y} =
      ∑ x_rand : Fin n → Bool,
        #{idx : Fin kIdx → Bool |
          hyp (mkUnifInput E ℓ n idx x_rand) ≠ f (mkUnifInput E ℓ n idx x_rand)} := by
    calc #{y : Fin (unifDim E ℓ n) → Bool | hyp y ≠ f y}
        = #{p : (Fin kIdx → Bool) × (Fin n → Bool) |
            hyp (mkUnifInput E ℓ n p.1 p.2) ≠ f (mkUnifInput E ℓ n p.1 p.2)} :=
          Finset.card_equiv e fun y => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change (hyp y ≠ f y) ↔ (hyp (e.symm (e y)) ≠ f (e.symm (e y)))
            rw [e.symm_apply_apply]
      _ = ∑ x_rand : Fin n → Bool,
            #{idx : Fin kIdx → Bool |
              hyp (mkUnifInput E ℓ n idx x_rand) ≠ f (mkUnifInput E ℓ n idx x_rand)} := by
          rw [Finset.card_filter, Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun x_rand _ => ?_
          rw [Finset.card_filter]
  set GoodX : (Fin n → Bool) → Prop := fun x_rand =>
    (#{idx : Fin kIdx → Bool |
        hyp (mkUnifInput E ℓ n idx x_rand) ≠ f (mkUnifInput E ℓ n idx x_rand)} : ℝ≥0∞) *
      ((2 : ℝ≥0∞) ^ kIdx)⁻¹ ≤ ENNReal.ofReal (eccErrorConst E)
  have hbad_le : 100 * #{x_rand : Fin n → Bool | ¬GoodX x_rand} ≤ 2 ^ n := by
    have hbad_real : ((#{x_rand : Fin n → Bool | ¬GoodX x_rand} : ℕ) : ℝ) *
        (eccErrorConst E * (2 ^ kIdx : ℕ)) ≤
        (eccErrorConst E / 100) * (2 ^ (unifDim E ℓ n) : ℕ) := by
      have hterm : ∀ x_rand ∈ Finset.univ.filter (fun x => ¬GoodX x),
          eccErrorConst E * (2 ^ kIdx : ℕ) ≤
            ((#{idx : Fin kIdx → Bool |
              hyp (mkUnifInput E ℓ n idx x_rand) ≠ f (mkUnifInput E ℓ n idx x_rand)} : ℕ) : ℝ) := by
        intro x_rand hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodX] at hx
        by_contra hlt
        push Not at hlt
        apply hx
        rw [ENNReal.mul_inv_le_iff (pow_ne_zero kIdx two_ne_zero)
          (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
        have hcast : ENNReal.ofReal (eccErrorConst E) * (2 : ℝ≥0∞) ^ kIdx =
            ENNReal.ofReal (eccErrorConst E * (2 ^ kIdx : ℕ)) := by
          rw [ENNReal.ofReal_mul (eccErrorConst_pos E).le, ENNReal.ofReal_natCast, Nat.cast_pow,
            Nat.cast_ofNat]
        rw [hcast, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hlt.le
      calc ((#{x_rand : Fin n → Bool | ¬GoodX x_rand} : ℕ) : ℝ) *
              (eccErrorConst E * (2 ^ kIdx : ℕ))
          = ∑ _x ∈ Finset.univ.filter (fun x => ¬GoodX x), (eccErrorConst E * (2 ^ kIdx : ℕ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x_rand ∈ Finset.univ.filter (fun x => ¬GoodX x),
              ((#{idx : Fin kIdx → Bool |
                hyp (mkUnifInput E ℓ n idx x_rand) ≠ f (mkUnifInput E ℓ n idx x_rand)} : ℕ) : ℝ) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ x_rand : Fin n → Bool,
              ((#{idx : Fin kIdx → Bool |
                hyp (mkUnifInput E ℓ n idx x_rand) ≠ f (mkUnifInput E ℓ n idx x_rand)} : ℕ) : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
        _ = ((#{y : Fin (unifDim E ℓ n) → Bool | hyp y ≠ f y} : ℕ) : ℝ) := by
            rw [hsum_eq, Nat.cast_sum]
        _ ≤ (eccErrorConst E / 100) * (2 ^ (unifDim E ℓ n) : ℕ) := htot_dis
    have hpow_split : ((2 ^ (unifDim E ℓ n) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) * ((2 ^ kIdx : ℕ) : ℝ) :=
      by rw [unifDim_eq_add, pow_add, Nat.cast_mul]
    rw [hpow_split] at hbad_real
    have hpos : (0 : ℝ) < eccErrorConst E * (2 ^ kIdx : ℕ) :=
      mul_pos (eccErrorConst_pos E) (by positivity)
    have hdiv : ((100 * #{x_rand : Fin n → Bool | ¬GoodX x_rand} : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
      have hmul : (100 * (#{x_rand : Fin n → Bool | ¬GoodX x_rand} : ℝ)) *
          (eccErrorConst E * (2 ^ kIdx : ℕ)) ≤
          ((2 ^ n : ℕ) : ℝ) * (eccErrorConst E * (2 ^ kIdx : ℕ)) := by linarith only [hbad_real]
      push_cast at hmul hpos ⊢
      exact le_of_mul_le_mul_right hmul hpos
    exact_mod_cast hdiv
  have hcompl := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun x_rand : Fin n → Bool => GoodX x_rand)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcompl
  change 99 * 2 ^ n ≤ 100 * #{x_rand : Fin n → Bool | GoodX x_rand}
  omega

/-- Completeness of the single-run uniform-distribution Arthur–Merlin verifier:
yields completeness `≥ 1 / 2` from standard failure probability `δ = 1 / 3` (and `≥ 2 / 3` directly
when `δ ≤ 1 / 4`, covering the paper's `δ = 1 / 100`). -/
private theorem unif_am_completeness {ℓ : ℕ → ℕ} {V : List Bool × List Bool → Bool}
    {L : Set (List Bool)} (E : EfficientBinaryECC)
    (hV_iff : ∀ a : List Bool, a ∈ L ↔ ∃ w, w.length = ℓ (encBits a).length ∧ V (a, w) = true)
    {alg : CompPACLearner (unifDim E ℓ)} {δ : ℝ}
    (hLearn : alg.LearnsUniform (unifCertConceptClass E V ℓ) (eccErrorConst E / 100) δ)
    {z : List Bool} (hzL : z ∈ L) :
    let n := z.length
    let d_u := unifDim E ℓ n
    let s := alg.samples n
    let r_u := s * d_u + alg.coins n + n
    let V_AM (pIn : (List Bool × List Bool) × List Bool) : Bool :=
      let nz := pIn.1.1.length
      if ℓ nz = 0 then V (pIn.1.1, [])
      else
        let R := E.rateConst * ℓ nz
        let kIdx := idxBits E ℓ nz
        let du := unifDim E ℓ nz
        let sd := alg.samples nz * du
        let sc := sd + alg.coins nz
        let ρidx := pIn.1.2.take sd
        let ρc := (pIn.1.2.drop sd).take (alg.coins nz)
        let x_r := pIn.1.2.drop sc
        let S := buildSample du [] ρidx pIn.2
        let h := alg.learn ((nz, S), ρc)
        let y_cw := queryCodeword alg.evalHyp nz R kIdx h [] x_r
        let w := E.dec y_cw
        if w.length = ℓ nz then V (pIn.1.1, w) else false
    (δ ≤ 1 / 3 → 2 ^ r_u ≤
      2 * #{ρ : Fin r_u → Bool | ∃ y : Fin s → Bool, V_AM ((z, List.ofFn ρ), List.ofFn y) = true}) ∧
    (δ ≤ 1 / 4 → 2 * 2 ^ r_u ≤
      3 * #{ρ : Fin r_u → Bool | ∃ y : Fin s →
        Bool, V_AM ((z, List.ofFn ρ), List.ofFn y) = true}) := by
  classical
  intro n d_u s r_u V_AM
  rcases Nat.eq_zero_or_pos (ℓ n) with hℓ0 | hℓpos
  · obtain ⟨w, hw_len, hw_acc⟩ := (hV_iff z).mp hzL
    have hw_nil : w = [] := List.eq_nil_of_length_eq_zero (by simpa [n, hℓ0] using hw_len)
    subst hw_nil
    have hall : ∀ ρ : Fin r_u → Bool,
        ∃ y : Fin s → Bool, V_AM ((z, List.ofFn ρ), List.ofFn y) = true := fun _ =>
      ⟨fun _ => false, by simp [V_AM, n, hℓ0, hw_acc]⟩
    rw [Finset.filter_true_of_mem fun ρ _ => hall ρ, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    exact ⟨fun _ => by omega, fun _ => by omega⟩
  · set R := E.rateConst * ℓ n
    set kIdx := idxBits E ℓ n
    have hd_pos : 0 < d_u := by
      have hk_pos : 0 < kIdx := Nat.size_pos.mpr (Nat.mul_pos E.rateConst_pos hℓpos)
      dsimp only [d_u]; rw [unifDim_eq_add]; omega
    have hex_w : ∃ w : List Bool, w.length = ℓ n ∧ V (z, w) = true := (hV_iff z).mp hzL
    obtain ⟨w, hw_first⟩ : ∃ w, lexFirstWitness V ℓ z = some w :=
      Option.isSome_iff_exists.mp (lexFirstWitness_isSome_iff.mpr hex_w)
    obtain ⟨hw_len, hw_acc, -⟩ := lexFirstWitness_eq_some_iff.mp hw_first
    set zFin : Fin n → Bool := BitString.ofList n z
    have hzFin : List.ofFn zFin = z := by
      rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length le_rfl,
        List.take_of_length_le le_rfl]
    set f := unifCertConcept E V ℓ n zFin
    set Unif := PMF.uniformOfFintype (Fin d_u → Bool)
    have hUnif_id : (PMF.uniformOfFintype (Fin d_u → Bool)).map id = Unif := PMF.map_id Unif
    have hfail : alg.failProb n Unif f (eccErrorConst E / 100) ≤ ENNReal.ofReal δ :=
      hLearn n f ⟨zFin, rfl⟩
    rw [← hUnif_id, failProb_of_uniform_map alg n id f (eccErrorConst E / 100)] at hfail
    rw [PMF.map_id] at hfail
    set GoodL : (Fin (s * d_u + alg.coins n) → Bool) → Prop := fun ρL =>
      conceptError Unif f
        (alg.hyp n f
          (fun j => BitString.block (fun i : Fin (s * d_u) => ρL ⟨i.val, by omega⟩) j)
          (fun i => ρL ⟨s * d_u + i.val, by omega⟩)) ≤ ENNReal.ofReal (eccErrorConst E / 100)
    -- Product equivalence `Fin r_u → Bool ≃ (Fin (s * d_u + alg.coins n) → Bool) × (Fin n → Bool)`
    let e : (Fin r_u → Bool) ≃ (Fin (s * d_u + alg.coins n) → Bool) × (Fin n → Bool) :=
      { toFun := fun ρ =>
          (fun i => ρ ⟨i.val, by dsimp only [r_u]; omega⟩,
           fun j => ρ ⟨s * d_u + alg.coins n + j.val, by dsimp only [r_u]; omega⟩)
        invFun := fun p i =>
          if h : i.val < s * d_u + alg.coins n then p.1 ⟨i.val, h⟩
          else p.2 ⟨i.val - (s * d_u + alg.coins n), by dsimp only [r_u] at i; omega⟩
        left_inv := fun ρ => by
          funext i; dsimp only; split_ifs with h
          · rfl
          · congr 1; ext; dsimp; omega
        right_inv := fun ⟨a, b⟩ => by
          ext i
          · dsimp only; simp [i.isLt]
          · dsimp only
            have hnot : ¬(s * d_u + alg.coins n + i.val < s * d_u + alg.coins n) := by omega
            simp only [hnot, ↓reduceDIte]; congr 1; ext; dsimp; omega }
    set GoodPair : (Fin (s * d_u + alg.coins n) → Bool) × (Fin n → Bool) → Prop := fun p =>
      GoodL p.1 ∧
        (#{idx : Fin kIdx → Bool |
            alg.hyp n f
              (fun j => BitString.block (fun i : Fin (s * d_u) => p.1 ⟨i.val, by omega⟩) j)
              (fun i => p.1 ⟨s * d_u + i.val, by omega⟩)
              (mkUnifInput E ℓ n idx p.2) ≠
              f (mkUnifInput E ℓ n idx p.2)} : ℝ≥0∞) *
          ((2 : ℝ≥0∞) ^ kIdx)⁻¹ ≤ ENNReal.ofReal (eccErrorConst E)
    have hgood_imp : ∀ ρ : Fin r_u → Bool, GoodPair (e ρ) →
        ∃ y : Fin s → Bool, V_AM ((z, List.ofFn ρ), List.ofFn y) = true := by
      intro ρ ⟨_, hslice⟩
      set ρL := (e ρ).1
      set x_r := (e ρ).2
      set blocks : Fin s → Fin d_u → Bool :=
        fun j => BitString.block (fun i : Fin (s * d_u) => ρL ⟨i.val, by omega⟩) j
      set rCoins : Fin (alg.coins n) → Bool := fun i => ρL ⟨s * d_u + i.val, by omega⟩
      refine ⟨fun j => f (blocks j), ?_⟩
      have hρidx_eq : (List.ofFn ρ).take (s * d_u) =
          List.flatten (List.ofFn fun j : Fin s => List.ofFn (blocks j)) := by
        have h1 : (List.ofFn ρ).take (s * d_u) =
            List.ofFn (fun i : Fin (s * d_u) => ρL ⟨i.val, by omega⟩) := by
          apply List.ext_getElem
          · rw [List.length_take, List.length_ofFn, List.length_ofFn]; dsimp only [r_u]; omega
          · intro i _ _; simp [ρL, e]
        rw [h1, ofFn_eq_flatten_block]
      have hρc_eq : ((List.ofFn ρ).drop (s * d_u)).take (alg.coins n) = List.ofFn rCoins := by
        apply List.ext_getElem
        · rw [List.length_take, List.length_drop, List.length_ofFn, List.length_ofFn]
          dsimp only [r_u]; omega
        · intro i _ _; simp [rCoins, ρL, e]
      have hxr_eq : (List.ofFn ρ).drop (s * d_u + alg.coins n) = List.ofFn x_r := by
        apply List.ext_getElem
        · rw [List.length_drop, List.length_ofFn, List.length_ofFn]; dsimp only [r_u]; omega
        · intro i _ _; simp [x_r, e]
      have hS_eq : buildSample d_u [] ((List.ofFn ρ).take (s * d_u))
            (List.ofFn fun j => f (blocks j)) = alg.sampleList n f blocks := by
        rw [hρidx_eq, buildSample_flatten_ofFn hd_pos, CompPACLearner.sampleList_eq_ofFn]
        rfl
      have hdec := dec_queryCodeword_unif_of_slice_error hℓpos z rfl hw_len hw_first
        (alg.learn ((n, alg.sampleList n f blocks), List.ofFn rCoins)) x_r hslice
      dsimp only [V_AM]
      rw [ite_eq_right (Nat.ne_of_gt hℓpos)]
      change (let w := E.dec (queryCodeword alg.evalHyp n R kIdx
        (alg.learn ((n, buildSample d_u [] ((List.ofFn ρ).take (s * d_u))
          (List.ofFn fun j => f (blocks j))),
          ((List.ofFn ρ).drop (s * d_u)).take (alg.coins n)))
        [] ((List.ofFn ρ).drop (s * d_u + alg.coins n)));
        if w.length = ℓ n then V (z, w) else false) = true
      rw [hS_eq, hρc_eq, hxr_eq, hdec, ite_eq_left hw_len]
      exact hw_acc
    have hcard_ge : 99 * 2 ^ n * #{ρL : Fin (s * d_u + alg.coins n) → Bool | GoodL ρL} ≤
        100 * #{ρ : Fin r_u → Bool |
          ∃ y : Fin s → Bool, V_AM ((z, List.ofFn ρ), List.ofFn y) = true} := by
      have h1 : #{ρ : Fin r_u → Bool | GoodPair (e ρ)} ≤
          #{ρ : Fin r_u → Bool |
            ∃ y : Fin s → Bool, V_AM ((z, List.ofFn ρ), List.ofFn y) = true} :=
        Finset.card_le_card fun ρ hρ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
          exact hgood_imp ρ hρ
      have h2 : #{ρ : Fin r_u → Bool | GoodPair (e ρ)} =
          ∑ ρL ∈ Finset.univ.filter (fun ρL => GoodL ρL),
            #{x_r : Fin n → Bool |
              (#{idx : Fin kIdx → Bool |
                alg.hyp n f
                  (fun j => BitString.block (fun i : Fin (s * d_u) => ρL ⟨i.val, by omega⟩) j)
                  (fun i => ρL ⟨s * d_u + i.val, by omega⟩)
                  (mkUnifInput E ℓ n idx x_r) ≠
                  f (mkUnifInput E ℓ n idx x_r)} : ℝ≥0∞) *
                ((2 : ℝ≥0∞) ^ kIdx)⁻¹ ≤ ENNReal.ofReal (eccErrorConst E)} := by
        have heq_e : #{ρ : Fin r_u → Bool | GoodPair (e ρ)} =
            #{p : (Fin (s * d_u + alg.coins n) → Bool) × (Fin n → Bool) | GoodPair p} :=
          Finset.card_equiv e (fun _ => by simp)
        rw [heq_e, Finset.card_filter, Fintype.sum_prod_type]
        have hsplit : ∀ ρL : Fin (s * d_u + alg.coins n) → Bool,
            (∑ x_r : Fin n → Bool, if GoodPair (ρL, x_r) then 1 else 0) =
              if GoodL ρL then
                #{x_r : Fin n → Bool |
                  (#{idx : Fin kIdx → Bool |
                    alg.hyp n f
                      (fun j => BitString.block (fun i : Fin (s * d_u) => ρL ⟨i.val, by omega⟩) j)
                      (fun i => ρL ⟨s * d_u + i.val, by omega⟩)
                      (mkUnifInput E ℓ n idx x_r) ≠
                      f (mkUnifInput E ℓ n idx x_r)} : ℝ≥0∞) *
                    ((2 : ℝ≥0∞) ^ kIdx)⁻¹ ≤ ENNReal.ofReal (eccErrorConst E)}
              else 0 := by
          intro ρL
          by_cases hG : GoodL ρL
          · rw [ite_eq_left hG, Finset.card_filter]
            refine Finset.sum_congr rfl fun x_r _ => by simp [GoodPair, hG]
          · rw [ite_eq_right hG]
            exact Finset.sum_eq_zero fun x_r _ => by simp [GoodPair, hG]
        simp_rw [hsplit, Finset.sum_filter]
      have h3 : ∑ _ρL ∈ Finset.univ.filter (fun ρL => GoodL ρL), (99 * 2 ^ n) ≤
          100 * #{ρ : Fin r_u → Bool | GoodPair (e ρ)} := by
        rw [h2, Finset.mul_sum]
        refine Finset.sum_le_sum fun ρL hρL => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρL
        exact unif_markov_slice_card E ℓ n f _ hρL
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at h3
      have h4 := Nat.mul_le_mul_left 100 h1
      exact h3.trans h4
    have hpow_r : 2 ^ r_u = 2 ^ n * 2 ^ (s * d_u + alg.coins n) := by
      dsimp only [r_u]; rw [pow_add, mul_comm]
    have hfail_notGood : (#{ρL : Fin (s * d_u + alg.coins n) → Bool | ¬GoodL ρL} : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ (s * d_u + alg.coins n))⁻¹ ≤ ENNReal.ofReal δ := by
      have hcard_eq : #{ρL : Fin (s * d_u + alg.coins n) → Bool | ¬GoodL ρL} =
          #{ρ : Fin (alg.samples n * d_u + alg.coins n) → Bool |
            ENNReal.ofReal (eccErrorConst E / 100) < conceptError Unif f
              (alg.hyp n f
                (fun j => id (BitString.block (fun i : Fin (alg.samples n * d_u) =>
                  ρ ⟨i.val, by omega⟩) j))
                (fun i => ρ ⟨alg.samples n * d_u + i.val, by omega⟩))} := by
        congr 1; ext ρ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodL, not_le, id_eq]
        rfl
      rw [hcard_eq]
      exact hfail
    have hbad_cnt : ∀ (num den : ℕ), 0 < den → δ ≤ (num : ℝ) / (den : ℝ) →
        den * #{ρL : Fin (s * d_u + alg.coins n) → Bool | ¬GoodL ρL} ≤
          num * 2 ^ (s * d_u + alg.coins n) := by
      intro num den hden hδ
      have hmul_e := (ENNReal.mul_inv_le_iff (pow_ne_zero _ two_ne_zero)
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).mp
        (hfail_notGood.trans (ENNReal.ofReal_le_ofReal hδ))
      have hden_pos : (0 : ℝ) < den := Nat.cast_pos.mpr hden
      have hcast : ENNReal.ofReal ((num : ℝ) / (den : ℝ)) * (2 : ℝ≥0∞) ^ (s * d_u + alg.coins n) =
          ENNReal.ofReal (((num : ℝ) / (den : ℝ)) * (2 ^ (s * d_u + alg.coins n) : ℕ)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, Nat.cast_pow,
          Nat.cast_ofNat]
      rw [hcast, ← ENNReal.ofReal_natCast] at hmul_e
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmul_e
      have hmul_den := mul_le_mul_of_nonneg_left hreal hden_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ hden_pos.ne'] at hmul_den
      have hreal2 : ((den * #{ρL : Fin (s * d_u + alg.coins n) → Bool | ¬GoodL ρL} : ℕ) : ℝ) ≤
          ((num * 2 ^ (s * d_u + alg.coins n) : ℕ) : ℝ) := by
        push_cast at hmul_den ⊢; exact hmul_den
      exact_mod_cast hreal2
    have hcomplL := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun ρL : Fin (s * d_u + alg.coins n) → Bool => GoodL ρL)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcomplL
    constructor
    · intro hδ
      have hbad := hbad_cnt 1 3 (by decide) (by simpa using hδ)
      have hgood : 2 * 2 ^ (s * d_u + alg.coins n) ≤
          3 * #{ρL : Fin (s * d_u + alg.coins n) → Bool | GoodL ρL} := by omega
      have hmul := Nat.mul_le_mul_left (99 * 2 ^ n) hgood
      have hmul3 := Nat.mul_le_mul_left 3 hcard_ge
      rw [hpow_r]
      nlinarith only [hmul, hmul3]
    · intro hδ
      have hbad := hbad_cnt 1 4 (by decide) (by simpa using hδ)
      have hgood : 3 * 2 ^ (s * d_u + alg.coins n) ≤
          4 * #{ρL : Fin (s * d_u + alg.coins n) → Bool | GoodL ρL} := by omega
      have hmul := Nat.mul_le_mul_left (99 * 2 ^ n) hgood
      have hmul4 := Nat.mul_le_mul_left 4 hcard_ge
      rw [hpow_r]
      nlinarith only [hmul, hmul4]

/-! ### 2. Uniform-distribution AM and `RTIME` reductions (`claim:uniform-dist-reduction`) -/

private theorem unif_am_dm_bound {s du cA M0 P Tn B Clog dm d : ℕ}
    (hsT : s ≤ cA * Tn + cA) (hdu_le : du ≤ (M0 + 1) * (P + 1))
    (hB_ge_T : Tn + 1 ≤ B) (hB_ge_Pd : (P + 1) ^ d ≤ B)
    (hClog : ∀ x, (Nat.log 2 (x + 1) + 2) ^ d ≤ Clog * (x + 1)) (hdm : dm ≤ d) :
    ((encNat s).length + (encNat du).length + 2) ^ dm ≤
      (2 ^ d * (Clog * (cA + 1) + (M0 + 3) ^ d) + 1) * B := by
  have h1 : (encNat s).length ≤ Nat.log 2 (s + 1) + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
    exact (Nat.lt_succ_self _).trans (Nat.lt_pow_succ_log_self (by decide) _)
  have h2 : (encNat du).length ≤ Nat.log 2 (du + 1) + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
    exact (Nat.lt_succ_self _).trans (Nat.lt_pow_succ_log_self (by decide) _)
  have hs_pow : (Nat.log 2 (s + 1) + 2) ^ d ≤ Clog * (cA + 1) * B := by
    have hB1 : s + 1 ≤ (cA + 1) * (Tn + 1) := by nlinarith only [hsT]
    calc (Nat.log 2 (s + 1) + 2) ^ d
        ≤ Clog * (s + 1) := hClog s
      _ ≤ Clog * ((cA + 1) * (Tn + 1)) := Nat.mul_le_mul_left Clog hB1
      _ = Clog * (cA + 1) * (Tn + 1) := by ring
      _ ≤ Clog * (cA + 1) * B := Nat.mul_le_mul_left _ hB_ge_T
  have hdu_pow : (Nat.log 2 (du + 1) + 2) ^ d ≤ (M0 + 3) ^ d * B := by
    have hlog : Nat.log 2 (du + 1) + 2 ≤ (M0 + 3) * (P + 1) := by
      have hl : Nat.log 2 (du + 1) ≤ du := by
        have := Nat.log_lt_self 2 (Nat.succ_ne_zero du)
        rw [Nat.succ_eq_add_one] at this; omega
      have hP1 : 1 ≤ P + 1 := Nat.succ_pos P
      nlinarith only [hl, hdu_le, hP1]
    calc (Nat.log 2 (du + 1) + 2) ^ d
        ≤ ((M0 + 3) * (P + 1)) ^ d := Nat.pow_le_pow_left hlog d
      _ = (M0 + 3) ^ d * (P + 1) ^ d := mul_pow ..
      _ ≤ (M0 + 3) ^ d * B := Nat.mul_le_mul_left _ hB_ge_Pd
  have hsplit : (encNat s).length + (encNat du).length + 2 ≤
      2 * max (Nat.log 2 (s + 1) + 2) (Nat.log 2 (du + 1) + 2) := by
    have hl := le_max_left (Nat.log 2 (s + 1) + 2) (Nat.log 2 (du + 1) + 2)
    have hr := le_max_right (Nat.log 2 (s + 1) + 2) (Nat.log 2 (du + 1) + 2)
    omega
  calc ((encNat s).length + (encNat du).length + 2) ^ dm
      ≤ ((encNat s).length + (encNat du).length + 2) ^ d := Nat.pow_le_pow_right (by omega) hdm
    _ ≤ (2 * max (Nat.log 2 (s + 1) + 2) (Nat.log 2 (du + 1) + 2)) ^ d :=
        Nat.pow_le_pow_left hsplit d
    _ = 2 ^ d * (max (Nat.log 2 (s + 1) + 2) (Nat.log 2 (du + 1) + 2)) ^ d := mul_pow ..
    _ ≤ 2 ^ d * (Clog * (cA + 1) * B + (M0 + 3) ^ d * B) := by
        refine Nat.mul_le_mul_left (2 ^ d) ?_
        rcases max_cases (Nat.log 2 (s + 1) + 2) (Nat.log 2 (du + 1) + 2) with
          ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he]
        · exact hs_pow.trans (Nat.le_add_right ..)
        · exact hdu_pow.trans (Nat.le_add_left ..)
    _ = 2 ^ d * (Clog * (cA + 1) + (M0 + 3) ^ d) * B := by ring
    _ ≤ (2 ^ d * (Clog * (cA + 1) + (M0 + 3) ^ d) + 1) * B := Nat.mul_le_mul_right B (Nat.le_succ _)

private theorem unif_am_query_dec_bounds
    {M0 cA ce_dec P Tn L B R kIdx dq ddec edec d encLen teSup : ℕ}
    (hL : 1 ≤ L) (hdq : dq ≤ d - 1) (hddec : ddec ≤ d) (hedec : edec ≤ d) (hd2 : 2 ≤ d)
    (hB_ge_PTL : (P + 1) * ((Tn + 1) * L) ≤ B) (hB_ge_Pd : (P + 1) ^ d ≤ B)
    (hR_le : R ≤ M0 * (P + 1)) (hkIdx_le : kIdx ≤ M0 * (P + 1))
    (hq_enc : encLen ≤ (4 * M0 + 8) * (P + 1) + 4 * cA * (Tn + 1) + 12)
    (hTeSup_le : teSup ≤ cA * ((Tn + 1) * L) + cA) :
    let C_q := (M0 + 1) * (2 * M0 + 2) ^ (d - 1) + (M0 + 1) * (8 * (M0 + 1) + 16) +
      (M0 + 1) * (6 * cA + 6) + 10
    let C_dec := (ce_dec + 1) * (M0 + 1) ^ d + 10
    (R + 1) * (encLen + R + (kIdx + (encNat R).length + 2) ^ dq + teSup) ≤ C_q * B + C_q ∧
    (R + 1) ^ ddec ≤ C_dec * B ∧
    ce_dec * (R + 1) ^ edec + ce_dec ≤ C_dec * B + C_dec := by
  intro C_q C_dec
  have hd1 : 1 ≤ d := by omega
  have hR1 : R + 1 ≤ (M0 + 1) * (P + 1) := by nlinarith only [hR_le]
  have hlenR : (encNat R).length ≤ M0 * (P + 1) := (length_encNat_le R).trans hR_le
  have hpow_dq : (kIdx + (encNat R).length + 2) ^ dq ≤
      (2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1) := by
    have hb : kIdx + (encNat R).length + 2 ≤ (2 * M0 + 2) * (P + 1) := by
      nlinarith only [hkIdx_le, hlenR]
    calc (kIdx + (encNat R).length + 2) ^ dq
        ≤ ((2 * M0 + 2) * (P + 1)) ^ dq := Nat.pow_le_pow_left hb dq
      _ ≤ ((2 * M0 + 2) * (P + 1)) ^ (d - 1) := Nat.pow_le_pow_right (by positivity) hdq
      _ = (2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1) := mul_pow ..
  have hinner : encLen + R + (kIdx + (encNat R).length + 2) ^ dq + teSup ≤
      (2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1) +
      (8 * (M0 + 1) + 16) * (P + 1) + (6 * cA + 6) * ((Tn + 1) * L) := by
    have hT1 : Tn + 1 ≤ (Tn + 1) * L := Nat.le_mul_of_pos_right _ hL
    have hTe2 : cA * ((Tn + 1) * L) + cA ≤ 2 * cA * ((Tn + 1) * L) := by
      have h1 : cA ≤ cA * ((Tn + 1) * L) :=
        Nat.le_mul_of_pos_right cA (Nat.mul_pos (Nat.succ_pos _) hL)
      have h2 : 2 * cA * ((Tn + 1) * L) = cA * ((Tn + 1) * L) + cA * ((Tn + 1) * L) := by ring
      omega
    nlinarith only [hq_enc, hR_le, hpow_dq, hTeSup_le, hT1, hTe2]
  have hq_res : (R + 1) * (encLen + R + (kIdx + (encNat R).length + 2) ^ dq + teSup) ≤
      C_q * B + C_q := by
    have hterm1 : (R + 1) * ((2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1)) ≤
        ((M0 + 1) * (2 * M0 + 2) ^ (d - 1)) * B := by
      calc _ ≤ ((M0 + 1) * (P + 1)) * ((2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1)) :=
            Nat.mul_le_mul_right _ hR1
        _ = ((M0 + 1) * (2 * M0 + 2) ^ (d - 1)) * ((P + 1) ^ (d - 1) * (P + 1)) := by ring
        _ = ((M0 + 1) * (2 * M0 + 2) ^ (d - 1)) * (P + 1) ^ d := by
            rw [← pow_succ, Nat.sub_add_cancel hd1]
        _ ≤ ((M0 + 1) * (2 * M0 + 2) ^ (d - 1)) * B := Nat.mul_le_mul_left _ hB_ge_Pd
    have hterm2 : (R + 1) * ((8 * (M0 + 1) + 16) * (P + 1)) ≤
        ((M0 + 1) * (8 * (M0 + 1) + 16)) * B := by
      have hP2 : (P + 1) ^ 2 ≤ (P + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos P) hd2
      calc _ ≤ ((M0 + 1) * (P + 1)) * ((8 * (M0 + 1) + 16) * (P + 1)) :=
            Nat.mul_le_mul_right _ hR1
        _ = ((M0 + 1) * (8 * (M0 + 1) + 16)) * (P + 1) ^ 2 := by ring
        _ ≤ ((M0 + 1) * (8 * (M0 + 1) + 16)) * B := Nat.mul_le_mul_left _ (hP2.trans hB_ge_Pd)
    have hterm3 : (R + 1) * ((6 * cA + 6) * ((Tn + 1) * L)) ≤ ((M0 + 1) * (6 * cA + 6)) * B := by
      calc _ ≤ ((M0 + 1) * (P + 1)) * ((6 * cA + 6) * ((Tn + 1) * L)) :=
            Nat.mul_le_mul_right _ hR1
        _ = ((M0 + 1) * (6 * cA + 6)) * ((P + 1) * ((Tn + 1) * L)) := by ring
        _ ≤ ((M0 + 1) * (6 * cA + 6)) * B := Nat.mul_le_mul_left _ hB_ge_PTL
    have hmul_in := Nat.mul_le_mul_left (R + 1) hinner
    have hdist : (R + 1) * ((2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1) +
        (8 * (M0 + 1) + 16) * (P + 1) + (6 * cA + 6) * ((Tn + 1) * L)) =
        (R + 1) * ((2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1)) +
        (R + 1) * ((8 * (M0 + 1) + 16) * (P + 1)) +
        (R + 1) * ((6 * cA + 6) * ((Tn + 1) * L)) := by ring
    have hQB_eq : C_q * B = ((M0 + 1) * (2 * M0 + 2) ^ (d - 1)) * B +
        ((M0 + 1) * (8 * (M0 + 1) + 16)) * B + ((M0 + 1) * (6 * cA + 6)) * B + 10 * B := by
      dsimp only [C_q]; ring
    linarith only [hmul_in, hdist, hterm1, hterm2, hterm3, hQB_eq]
  have hdec1 : (R + 1) ^ ddec ≤ C_dec * B := by
    have h1 : (R + 1) ^ ddec ≤ (M0 + 1) ^ d * (P + 1) ^ d := by
      calc (R + 1) ^ ddec ≤ ((M0 + 1) * (P + 1)) ^ ddec := Nat.pow_le_pow_left hR1 ddec
        _ ≤ ((M0 + 1) * (P + 1)) ^ d :=
            Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hddec
        _ = (M0 + 1) ^ d * (P + 1) ^ d := mul_pow ..
    have h2 : (M0 + 1) ^ d ≤ C_dec := by
      have := Nat.mul_le_mul_right ((M0 + 1) ^ d) (Nat.succ_pos ce_dec)
      dsimp only [C_dec]; linarith only [this]
    exact h1.trans ((Nat.mul_le_mul_right _ h2).trans (Nat.mul_le_mul_left _ hB_ge_Pd))
  have hdec2 : ce_dec * (R + 1) ^ edec + ce_dec ≤ C_dec * B + C_dec := by
    have hpow : (R + 1) ^ edec ≤ (M0 + 1) ^ d * B := by
      calc (R + 1) ^ edec ≤ ((M0 + 1) * (P + 1)) ^ edec := Nat.pow_le_pow_left hR1 edec
        _ ≤ ((M0 + 1) * (P + 1)) ^ d :=
            Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hedec
        _ = (M0 + 1) ^ d * (P + 1) ^ d := mul_pow ..
        _ ≤ (M0 + 1) ^ d * B := Nat.mul_le_mul_left _ hB_ge_Pd
    have hce_le : ce_dec * (M0 + 1) ^ d ≤ C_dec := by
      have := Nat.mul_le_mul_right ((M0 + 1) ^ d) (Nat.le_succ ce_dec)
      dsimp only [C_dec]; linarith only [this]
    have hce2 : ce_dec ≤ C_dec :=
      (Nat.le_mul_of_pos_right ce_dec (Nat.one_le_pow _ _ (Nat.succ_pos M0))).trans hce_le
    have hmul2 : ce_dec * (R + 1) ^ edec ≤ C_dec * B :=
      (Nat.mul_le_mul_left ce_dec hpow).trans
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right B hce_le)
    omega
  exact ⟨hq_res, hdec1, hdec2⟩

/-- **Uniform-distribution Arthur–Merlin reduction** (`extensions.tex:44-77`):
from any uniform-distribution learner `alg` for `U_{L,V}` with `alg.samples n ≤ m n`,
unary-computable `alg.samples`, runtime `O(T n)`, and error `eccErrorConst E / 100` at confidence
`2/3` (`δ = 1/3`), constructs a perfect-soundness `AMTIME` protocol for `L` with proof length
`O(m(n))` (and exact proof length `m(n)` whenever `δ ≤ 1/4`, including the paper's `δ = 1/100`). -/
theorem claim_uniform_dist_reduction_am {t p ℓ : ℕ → ℕ} {V : List Bool × List Bool → Bool}
    {L : Set (List Bool)} (E : EfficientBinaryECC)
    (hV : IsBoundedCertVerifier encBits t p ℓ V L) (hp_ge : ∀ n, n ≤ p n)
    {alg : CompPACLearner (unifDim E ℓ)} {m T : ℕ → ℕ}
    (hm_samp : ∀ n, alg.samples n ≤ m n)
    (hSamp : ∃ (Ts Ss : ℕ → ℕ) (cs : ℕ),
      ComputableInO alg.samples encUnary encUnary Ts Ss ∧ ∀ n, Ts n ≤ cs * T n + cs)
    (hTime : alg.RunsInTime T)
    (hLearn : alg.LearnsUniform (unifCertConceptClass E V ℓ) (eccErrorConst E / 100) (1 / 3)) :
    ∃ d : ℕ, L ∈ AMTIMEPerfectSoundness encBits
      (fun n => (p n + 1) * ((T n + 1) * (Nat.log 2 (T n + 1) + 1)) + (p n + 1) ^ d + t n) m := by
  classical
  obtain ⟨Tℓ, Sℓ, Tv, Sv, ct, cp, hℓ_inO, hV_inO, hℓ_le, hV_time, hV_iff⟩ := hV
  obtain ⟨Ts, Ss, cs, hsamp_inO, hTs_le⟩ := hSamp
  obtain ⟨cA, Tc, Sc, Tl, Sl, Te, Se, hcoins_inO, hlearn_inO, heval_inO,
    hsamp_T, hcoins_T, hTc_le, hTl_le, hTe_le⟩ := hTime
  have hℓ_inO' : ComputableInO (fun a => ℓ (encBits a).length) encBits encUnary Tℓ Tℓ :=
    computableInO_space_le_time hℓ_inO
  have hV_inO' : ComputableInO V (encPair encBits encBits) encBool Tv Tv :=
    computableInO_space_le_time hV_inO
  have hsamp_inO' : ComputableInO alg.samples encUnary encUnary Ts Ts :=
    computableInO_space_le_time hsamp_inO
  have hcoins_inO' : ComputableInO alg.coins encUnary encUnary Tc Tc :=
    computableInO_space_le_time hcoins_inO
  have hlearn_inO' : ComputableInO alg.learn encLearnIn encBits Tl Tl :=
    computableInO_space_le_time hlearn_inO
  obtain ⟨dm, hmul_fast⟩ := computableInO_unary_mul_fast
  obtain ⟨dq, hquery_inO⟩ := computableInO_queryCodeword heval_inO
  obtain ⟨ddec, edec, hdec_deg⟩ := E.dec_poly.exists_degree
  set dDec := max ddec edec
  let r : List Bool → ℕ := fun z => alg.samples z.length * unifDim E ℓ z.length +
    alg.coins z.length + z.length
  let q : List Bool → ℕ := fun z => alg.samples z.length
  let fR (pIn : (List Bool × List Bool) × List Bool) : ℕ := E.rateConst * ℓ pIn.1.1.length
  let fkIdx (pIn : (List Bool × List Bool) × List Bool) : ℕ := idxBits E ℓ pIn.1.1.length
  let fdu (pIn : (List Bool × List Bool) × List Bool) : ℕ := unifDim E ℓ pIn.1.1.length
  let fsd (pIn : (List Bool × List Bool) × List Bool) : ℕ := alg.samples pIn.1.1.length * fdu pIn
  let fsc (pIn : (List Bool × List Bool) × List Bool) : ℕ := fsd pIn + alg.coins pIn.1.1.length
  let fρidx (pIn : (List Bool × List Bool) × List Bool) : List Bool := pIn.1.2.take (fsd pIn)
  let fρc (pIn : (List Bool × List Bool) × List Bool) : List Bool :=
    (pIn.1.2.drop (fsd pIn)).take (alg.coins pIn.1.1.length)
  let fxr (pIn : (List Bool × List Bool) × List Bool) : List Bool := pIn.1.2.drop (fsc pIn)
  let fS (pIn : (List Bool × List Bool) × List Bool) : List (List Bool × Bool) :=
    buildSample (fdu pIn) [] (fρidx pIn) pIn.2
  let fh (pIn : (List Bool × List Bool) × List Bool) : List Bool :=
    alg.learn ((pIn.1.1.length, fS pIn), fρc pIn)
  let fycw (pIn : (List Bool × List Bool) × List Bool) : List Bool :=
    queryCodeword alg.evalHyp pIn.1.1.length (fR pIn) (fkIdx pIn) (fh pIn) [] (fxr pIn)
  let fw (pIn : (List Bool × List Bool) × List Bool) : List Bool := E.dec (fycw pIn)
  let V_AM (pIn : (List Bool × List Bool) × List Bool) : Bool :=
    if ℓ pIn.1.1.length = 0 then V (pIn.1.1, [])
    else if (fw pIn).length = ℓ pIn.1.1.length then V (pIn.1.1, fw pIn) else false
  -- `ComputableInO` certificates for `q`, `r`, and `V_AM`
  have hz_len : ComputableInO (fun z : List Bool => z.length) encBits encUnary
      (fun z => z.length) (fun z => z.length) :=
    ComputableInO.lengthUnary.mono 1 (fun _ => by simp) (fun _ => by simp)
  have hq_inO : ComputableInO q encBits encUnary
      (fun z => z.length + Ts z.length) (fun z => z.length + Ts z.length) :=
    hsamp_inO'.comp hz_len
  have hR_z := (computableInO_const_mul_unary E.rateConst).comp hℓ_inO'
  have hR_nat_z := ComputableInO.unaryToNat.comp hR_z
  have hkIdx_z : ComputableInO (fun z : List Bool => idxBits E ℓ z.length) encBits encUnary
      (fun z => Tℓ z + ℓ z.length + E.rateConst * ℓ z.length)
      (fun z => Tℓ z + ℓ z.length + E.rateConst * ℓ z.length) := by
    have h1 := (ComputableInO.lengthUnary.comp_linear
      (ComputableInO.of_eq (f := encNat) (encIn := encNat) (encMid := encBits) fun _ => rfl)).comp
      hR_nat_z
    refine (h1.mono 2 (fun z => ?_) (fun z => ?_)).of_enc_eq fun z => by
      simp only [Function.comp_apply, idxBits_eq_length_encNat, encBits_apply]
    all_goals
      have hlen : (encNat (E.rateConst * ℓ z.length)).length ≤ E.rateConst * ℓ z.length :=
        length_encNat_le _
      simp only [Function.comp_apply, encBits_apply]; omega
  have hdu_z : ComputableInO (fun z : List Bool => unifDim E ℓ z.length) encBits encUnary
      (fun z => z.length + Tℓ z + ℓ z.length + E.rateConst * ℓ z.length)
      (fun z => z.length + Tℓ z + ℓ z.length + E.rateConst * ℓ z.length) :=
    (hz_len.append hkIdx_z (encOut := encUnary) (g := fun z => unifDim E ℓ z.length) fun z => by
      simp only [unifDim_eq_add, encUnary_apply, List.replicate_add]).mono 2 (fun _ => by omega)
      (fun _ => by omega)
  have hsd_z := hmul_fast.comp (hq_inO.prod hdu_z)
  have hcoins_z := hcoins_inO'.comp hz_len
  have hsc_z := hsd_z.append hcoins_z (encOut := encUnary)
    (g := fun z => alg.samples z.length * unifDim E ℓ z.length + alg.coins z.length) fun z => by
      simp only [Function.comp_apply, q, encUnary_apply, List.replicate_add]
  obtain ⟨Tr_AM, Sr_AM, hTr_AM, hr_inO⟩ : ∃ Tr_AM Sr_AM,
      (∀ z, Tr_AM z =
        (z.length + Ts z.length + (z.length + Tℓ z + ℓ z.length + E.rateConst * ℓ z.length) +
        (alg.samples z.length + unifDim E ℓ z.length + alg.samples z.length * unifDim E ℓ z.length +
          ((encNat (alg.samples z.length)).length + (encNat (unifDim E ℓ z.length)).length +
            2) ^ dm) +
        (z.length + Tc z.length)) + z.length) ∧
      ComputableInO r encBits encUnary Tr_AM Sr_AM :=
    ⟨_, _, fun _ => rfl, hsc_z.append hz_len (encOut := encUnary) (g := r) fun z => by
      simp only [r, encUnary_apply, List.replicate_add]⟩
  let EAM := encPair (encPair encBits encBits) encBits
  have hAM_z : ComputableInO (fun pIn : (List Bool × List Bool) × List Bool => pIn.1.1) EAM encBits
      (fun pIn => (EAM pIn).length) (fun pIn => (EAM pIn).length) :=
    (ComputableInO.fst encBits encBits).comp_linear (ComputableInO.fst _ _)
  have hAM_ρ : ComputableInO (fun pIn : (List Bool × List Bool) × List Bool => pIn.1.2) EAM encBits
      (fun pIn => (EAM pIn).length) (fun pIn => (EAM pIn).length) :=
    (ComputableInO.snd encBits encBits).comp_linear (ComputableInO.fst _ _)
  have hAM_y : ComputableInO (fun pIn : (List Bool × List Bool) × List Bool => pIn.2) EAM encBits
      (fun pIn => (EAM pIn).length) (fun pIn => (EAM pIn).length) :=
    ComputableInO.snd (encPair encBits encBits) encBits
  have hAM_n : ComputableInO (fun pIn : (List Bool × List Bool) × List Bool => pIn.1.1.length)
      EAM encUnary (fun pIn => (EAM pIn).length) (fun pIn => (EAM pIn).length) :=
    (hz_len.comp_linear hAM_z).mono 1 (fun _ => by omega) (fun _ => by omega)
  have hAM_ℓ := hℓ_inO'.comp hAM_z
  have hAM_ℓnat := ComputableInO.unaryToNat.comp hAM_ℓ
  have hAM_isPos := (computableInO_headIsTrue.comp_linear
    (ComputableInO.of_eq (f := encUnary) (encIn := encUnary) (encMid := encBits) fun _ => rfl)).comp
    hAM_ℓ
  have hAM_Vnil := hV_inO'.comp
    (hAM_z.prod (ComputableInO.const (encIn := EAM) (encMid := encBits) ([] : List Bool)))
  have hAM_R := (computableInO_const_mul_unary E.rateConst).comp hAM_ℓ
  obtain ⟨T_Rnat, S_Rnat, hT_Rnat, hAM_Rnat⟩ : ∃ T_Rnat S_Rnat,
      (∀ x, T_Rnat x = (EAM x).length + Tℓ x.1.1 + ℓ x.1.1.length + E.rateConst * ℓ x.1.1.length) ∧
      ComputableInO fR EAM encNat T_Rnat S_Rnat :=
    ⟨_, _, fun _ => rfl, ComputableInO.unaryToNat.comp hAM_R⟩
  obtain ⟨T_kIdx, S_kIdx, hT_kIdx, hAM_kIdx⟩ : ∃ T_kIdx S_kIdx,
      (∀ x, T_kIdx x = T_Rnat x) ∧ ComputableInO fkIdx EAM encUnary T_kIdx S_kIdx := by
    refine ⟨T_Rnat, S_Rnat, fun _ => rfl,
      ((ComputableInO.lengthUnary.comp_linear (ComputableInO.of_eq (f := encNat) (encIn := encNat)
        (encMid := encBits) fun _ => rfl)).comp_linear hAM_Rnat).of_enc_eq fun x => by
        simp only [Function.comp_apply, fkIdx, fR, idxBits_eq_length_encNat]⟩
  obtain ⟨T_du, S_du, hT_du, hAM_du⟩ : ∃ T_du S_du,
      (∀ x, T_du x = (EAM x).length + T_kIdx x) ∧ ComputableInO fdu EAM encUnary T_du S_du :=
    ⟨_, _, fun _ => rfl, hAM_n.append hAM_kIdx (encOut := encUnary) (g := fdu) fun x => by
      simp only [fdu, unifDim_eq_add, fkIdx, encUnary_apply, List.replicate_add]⟩
  have hAM_s := hsamp_inO'.comp hAM_n
  have hAM_c := hcoins_inO'.comp hAM_n
  obtain ⟨T_sd, S_sd, hT_sd, hAM_sd⟩ : ∃ T_sd S_sd,
      (∀ x, T_sd x = (EAM x).length + Ts x.1.1.length + T_du x +
        (alg.samples x.1.1.length + fdu x + alg.samples x.1.1.length * fdu x +
          ((encNat (alg.samples x.1.1.length)).length + (encNat (fdu x)).length + 2) ^ dm)) ∧
      ComputableInO fsd EAM encUnary T_sd S_sd :=
    ⟨_, _, fun _ => rfl, hmul_fast.comp (hAM_s.prod hAM_du)⟩
  obtain ⟨T_sc, S_sc, hT_sc, hAM_sc⟩ : ∃ T_sc S_sc,
      (∀ x, T_sc x = T_sd x + ((EAM x).length + Tc x.1.1.length)) ∧
      ComputableInO fsc EAM encUnary T_sc S_sc :=
    ⟨_, _, fun _ => rfl, hAM_sd.append hAM_c (encOut := encUnary) (g := fsc) fun x => by
      simp only [fsc, encUnary_apply, List.replicate_add, Function.comp_apply]⟩
  obtain ⟨T_ρidx, S_ρidx, hT_ρidx, hAM_ρidx⟩ : ∃ T_ρidx S_ρidx,
      (∀ x, T_ρidx x = (EAM x).length + T_sd x + (encPair encBits encUnary (x.1.2, fsd x)).length) ∧
      ComputableInO fρidx EAM encBits T_ρidx S_ρidx :=
    ⟨_, _, fun _ => rfl, ComputableInDegree.bitsTake.inO_one.comp (hAM_ρ.prod hAM_sd)⟩
  obtain ⟨T_ρdrop, S_ρdrop, hT_ρdrop, hAM_ρdrop⟩ : ∃ T_ρdrop S_ρdrop,
      (∀ x, T_ρdrop x =
        (EAM x).length + T_sd x + (encPair encBits encUnary (x.1.2, fsd x)).length) ∧
      ComputableInO (fun x => x.1.2.drop (fsd x)) EAM encBits T_ρdrop S_ρdrop :=
    ⟨_, _, fun _ => rfl, ComputableInDegree.bitsDrop.inO_one.comp (hAM_ρ.prod hAM_sd)⟩
  obtain ⟨T_ρc, S_ρc, hT_ρc, hAM_ρc⟩ : ∃ T_ρc S_ρc,
      (∀ x, T_ρc x = T_ρdrop x + ((EAM x).length + Tc x.1.1.length) +
        (encPair encBits encUnary (x.1.2.drop (fsd x), alg.coins x.1.1.length)).length) ∧
      ComputableInO fρc EAM encBits T_ρc S_ρc :=
    ⟨_, _, fun _ => rfl, ComputableInDegree.bitsTake.inO_one.comp (hAM_ρdrop.prod hAM_c)⟩
  obtain ⟨T_xr, S_xr, hT_xr, hAM_xr⟩ : ∃ T_xr S_xr,
      (∀ x, T_xr x = (EAM x).length + T_sc x + (encPair encBits encUnary (x.1.2, fsc x)).length) ∧
      ComputableInO fxr EAM encBits T_xr S_xr :=
    ⟨_, _, fun _ => rfl, ComputableInDegree.bitsDrop.inO_one.comp (hAM_ρ.prod hAM_sc)⟩
  obtain ⟨T_S, S_S, hT_S, hAM_S⟩ : ∃ T_S S_S,
      (∀ x, T_S x = (EAM x).length + ((EAM x).length + (T_du x + T_ρidx x)) +
        ((encPair encBits (encPair encBits (encPair encUnary encBits))
            (x.2, ([], (fdu x, fρidx x)))).length +
          (encList encBits (chunkPrefix (fdu x) [] (fρidx x))).length)) ∧
      ComputableInO fS EAM encSample T_S S_S :=
    ⟨_, _, fun _ => rfl, computableInO_buildSample.comp
      (hAM_y.prod ((ComputableInO.const (encIn := EAM) (encMid := encBits) ([] : List Bool)).prod
        (hAM_du.prod hAM_ρidx)))⟩
  obtain ⟨T_h, S_h, hT_h, hAM_h⟩ : ∃ T_h S_h,
      (∀ x, T_h x = (EAM x).length + T_S x + T_ρc x + Tl ((x.1.1.length, fS x), fρc x)) ∧
      ComputableInO fh EAM encBits T_h S_h :=
    ⟨_, _, fun _ => rfl, hlearn_inO'.comp ((hAM_n.prod hAM_S).prod hAM_ρc)⟩
  obtain ⟨T_ycw, S_ycw, hT_ycw, hAM_ycw⟩ : ∃ T_ycw S_ycw,
      (∀ x, T_ycw x = T_Rnat x + ((EAM x).length + T_h x + (T_kIdx x + ((EAM x).length + T_xr x))) +
        (fR x + 1) *
          ((encPair encNat (encPair (encPair encUnary encBits)
            (encPair encUnary (encPair encBits encBits)))
            (fR x, ((x.1.1.length, fh x), (fkIdx x, ([], fxr x))))).length +
            fR x + (fkIdx x + (encNat (fR x)).length + 2) ^ dq +
            ((Finset.range (fR x + 1)).sup fun i =>
              Te ((x.1.1.length, fh x), [] ++ BitString.binaryWord (fkIdx x) i ++ fxr x)))) ∧
      ComputableInO fycw EAM encBits T_ycw S_ycw :=
    ⟨_, _, fun _ => rfl, hquery_inO.comp
      (hAM_Rnat.prod ((hAM_n.prod hAM_h).prod (hAM_kIdx.prod
        ((ComputableInO.const (encIn := EAM) (encMid := encBits) ([] : List Bool)).prod hAM_xr))))⟩
  obtain ⟨T_w, S_w, hT_w, hAM_w⟩ : ∃ T_w S_w,
      (∀ x, T_w x = T_ycw x + ((encBits (fycw x)).length + 1) ^ ddec) ∧
      ComputableInO fw EAM encBits T_w S_w :=
    ⟨_, _, fun _ => rfl, hdec_deg.inO.comp hAM_ycw⟩
  have hAM_wlen := ComputableInO.lengthNat.comp_linear hAM_w
  have hAM_lenEq := ComputableInDegree.natEq.inO_one.comp (hAM_wlen.prod hAM_ℓnat)
  have hAM_Vw := hV_inO'.comp (hAM_z.prod hAM_w)
  have hAM_checkW := hAM_lenEq.ite hAM_Vw
    (ComputableInO.const (encIn := EAM) (encMid := encBool) false)
  obtain ⟨T_full, S_full, hT_full, hAM_full⟩ : ∃ T_full S_full,
      (∀ x, T_full x = (EAM x).length + Tℓ x.1.1 + ℓ x.1.1.length +
        if ((headIsTrue ∘ encUnary) ∘ (fun a => ℓ (encBits a).length) ∘
          fun pIn : (List Bool × List Bool) × List Bool => pIn.1.1) x = true then
          T_w x + ((EAM x).length + Tℓ x.1.1 + ℓ x.1.1.length) +
            (encPair encNat encNat ((fw x).length, ℓ x.1.1.length)).length +
          if ((fun p : ℕ × ℕ => decide (p.1 = p.2)) ∘ fun a => ((fw a).length, ℓ a.1.1.length)) x
            = true then
            (EAM x).length + T_w x + Tv (x.1.1, fw x)
          else (EAM x).length
        else
          (EAM x).length + (EAM x).length + Tv (x.1.1, [])) ∧
      ComputableInO V_AM EAM encBool T_full S_full :=
    ⟨_, _, fun x => by
      simp only [Function.comp_apply, encBits_apply, encUnary_apply, List.length_replicate]; rfl,
      (hAM_isPos.ite hAM_checkW hAM_Vnil).of_enc_eq fun x => by
      simp only [V_AM, Function.comp_apply, encBits_apply]
      by_cases hℓx : ℓ x.1.1.length = 0
      · simp only [hℓx, ↓reduceIte, encUnary_apply, List.replicate_zero, headIsTrue_nil,
          Bool.false_eq_true]
      · have hpos : headIsTrue (encUnary (ℓ x.1.1.length)) = true := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hℓx
          simp [hk, encUnary_apply, List.replicate_succ, headIsTrue_cons]
        simp only [hℓx, hpos, ↓reduceIte, decide_eq_true_eq]⟩
  -- Uniform exponent `d` and runtime bound
  set d := max (max (max dm dq) dDec) 2 + 2
  have hd_bds : dm ≤ d ∧ dq ≤ d - 1 ∧ ddec ≤ d ∧ edec ≤ d ∧ 2 ≤ d ∧ 1 ≤ d := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [d, dDec] <;> omega
  obtain ⟨Clog, hClog⟩ := exists_pow_log_le_mul d
  let T_AM (n : ℕ) : ℕ := (p n + 1) * ((T n + 1) * (Nat.log 2 (T n + 1) + 1)) + (p n + 1) ^ d + t n
  set M0 := (E.rateConst + 1) * (cp + 1) + 4
  obtain ⟨ce_dec, hce_dec⟩ := hdec_deg.2
  set C_dm := 2 ^ d * (Clog * (cA + 1) + (M0 + 3) ^ d) + 1
  set C_base := (cA + 1) * (M0 + 6) + cs + ct + C_dm + 30
  set C_q := (M0 + 1) * (2 * M0 + 2) ^ (d - 1) + (M0 + 1) * (8 * (M0 + 1) + 16) +
    (M0 + 1) * (6 * cA + 6) + 10
  set C_dec := (ce_dec + 1) * (M0 + 1) ^ d + 10
  refine ⟨d, amtime_amplify_two (ct := 2000 * (C_q + C_dec + ct + C_base + 10)) (cp := 1)
    hr_inO hq_inO hAM_full (fun z => by dsimp only [q]; exact (hm_samp z.length).trans (by omega))
    ?_ (fun z hzL => (unif_am_completeness E hV_iff hLearn hzL).1 le_rfl) ?_⟩
  · intro z ρ y hρ hy
    set n := z.length
    set P := p n
    set Tn := T n
    set L := Nat.log 2 (Tn + 1) + 1
    set B := T_AM n
    have hnP : n ≤ P := hp_ge n
    have hℓP : ℓ n ≤ cp * P + cp := hℓ_le n
    have hR_le : E.rateConst * ℓ n ≤ M0 * (P + 1) := by
      have h1 : E.rateConst * ℓ n ≤ E.rateConst * (cp * P + cp) := Nat.mul_le_mul_left _ hℓP
      have h2 : E.rateConst * (cp * P + cp) = (E.rateConst * cp) * (P + 1) := by ring
      have h3 : E.rateConst * cp ≤ M0 := by dsimp only [M0]; nlinarith only []
      exact (h1.trans_eq h2).trans (Nat.mul_le_mul_right (P + 1) h3)
    have hkIdx_le : idxBits E ℓ n ≤ M0 * (P + 1) :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans hR_le
    have hdu_le : unifDim E ℓ n ≤ (M0 + 1) * (P + 1) := by
      rw [unifDim_eq_add]; nlinarith only [hnP, hkIdx_le]
    have hsT : alg.samples n ≤ cA * Tn + cA := hsamp_T n
    have hcT : alg.coins n ≤ cA * Tn + cA := hcoins_T n
    have hTsT : Ts n ≤ cs * Tn + cs := hTs_le n
    have hTcT : Tc n ≤ cA * Tn + cA := (hTc_le n).1
    have hTℓ_t : n + Tℓ z ≤ ct * t n + ct := by
      have h0 := hV_time z (List.replicate (ℓ n) false) (by simp [encBits_apply, n])
      simp only [encBits_apply] at h0
      change n + Tℓ z + Tv (z, List.replicate (ℓ n) false) ≤ ct * t n + ct at h0
      omega
    have hB_ge_PTL : (P + 1) * ((Tn + 1) * L) ≤ B := by dsimp only [B, T_AM, P, Tn, L]; omega
    have hB_ge_Pd : (P + 1) ^ d ≤ B := by dsimp only [B, T_AM, P]; omega
    have hB_ge_t : t n ≤ B := by dsimp only [B, T_AM]; omega
    have hB_ge_PT : (P + 1) * (Tn + 1) ≤ B :=
      (Nat.mul_le_mul_left (P + 1) (Nat.le_mul_of_pos_right (Tn + 1) (Nat.succ_pos _))).trans
        hB_ge_PTL
    have hB_ge_P : P + 1 ≤ B := (Nat.le_mul_of_pos_right (P + 1) (Nat.succ_pos Tn)).trans hB_ge_PT
    have hB_ge_T : Tn + 1 ≤ B := (Nat.le_mul_of_pos_left (Tn + 1) (Nat.succ_pos P)).trans hB_ge_PT
    have hsd_le : alg.samples n * unifDim E ℓ n ≤ (cA + 1) * (M0 + 1) * B := by
      have h1 : alg.samples n ≤ (cA + 1) * (Tn + 1) := by nlinarith only [hsT]
      calc alg.samples n * unifDim E ℓ n
          ≤ ((cA + 1) * (Tn + 1)) * ((M0 + 1) * (P + 1)) := Nat.mul_le_mul h1 hdu_le
        _ = (cA + 1) * (M0 + 1) * ((P + 1) * (Tn + 1)) := by ring
        _ ≤ (cA + 1) * (M0 + 1) * B := Nat.mul_le_mul_left _ hB_ge_PT
    have hρ_le : ρ.length ≤ (cA + 1) * (M0 + 3) * B := by
      have h1 : alg.coins n ≤ (cA + 1) * B :=
        (by nlinarith only [hcT] : alg.coins n ≤ (cA + 1) * (Tn + 1)).trans
          (Nat.mul_le_mul_left _ hB_ge_T)
      have h2 : n ≤ (cA + 1) * B :=
        (hnP.trans (Nat.le_succ P)).trans
          (hB_ge_P.trans (Nat.le_mul_of_pos_left B (Nat.succ_pos _)))
      rw [hρ]
      change alg.samples n * unifDim E ℓ n + alg.coins n + n ≤ (cA + 1) * (M0 + 3) * B
      have heq : (cA + 1) * (M0 + 3) * B =
          (cA + 1) * (M0 + 1) * B + (cA + 1) * B + (cA + 1) * B := by ring
      omega
    have hy_le : y.length ≤ (cA + 1) * B := by
      rw [hy]; dsimp only [q]
      exact (by nlinarith only [hsT] : alg.samples n ≤ (cA + 1) * (Tn + 1)).trans
        (Nat.mul_le_mul_left _ hB_ge_T)
    have hEAM_le : (EAM ((z, ρ), y)).length ≤ 4 * (cA + 1) * (M0 + 4) * B + 8 := by
      simp only [EAM, length_encPair, encBits_apply]
      have h1 : n ≤ (cA + 1) * B :=
        (hnP.trans (Nat.le_succ P)).trans
          (hB_ge_P.trans (Nat.le_mul_of_pos_left B (Nat.succ_pos _)))
      have heq : 4 * (cA + 1) * (M0 + 4) * B =
          4 * ((cA + 1) * B) + 2 * ((cA + 1) * (M0 + 3) * B) + (cA + 1) * B +
          (2 * M0 + 5) * ((cA + 1) * B) := by ring
      nlinarith only [h1, hρ_le, hy_le, heq]
    have hdm_B : ((encNat (alg.samples n)).length + (encNat (unifDim E ℓ n)).length + 2) ^ dm ≤
        C_dm * B :=
      unif_am_dm_bound hsT hdu_le hB_ge_T hB_ge_Pd hClog hd_bds.1
    have hC_bds : 10 ≤ C_base ∧ (cA + 1) * (M0 + 4) ≤ C_base ∧ cs ≤ C_base ∧ ct ≤ C_base ∧
        C_dm ≤ C_base ∧ M0 + 1 ≤ C_base ∧ cA + 1 ≤ C_base := by
      refine ⟨by dsimp only [C_base]; omega, ?_, by dsimp only [C_base]; omega,
        by dsimp only [C_base]; omega, by dsimp only [C_base]; omega, ?_, ?_⟩
      · have h1 : (cA + 1) * (M0 + 4) ≤ (cA + 1) * (M0 + 6) :=
          Nat.mul_le_mul_left _ (by omega)
        dsimp only [C_base]; omega
      · have h1 : M0 + 1 ≤ (cA + 1) * (M0 + 6) :=
          (by omega : M0 + 1 ≤ M0 + 6).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos cA))
        dsimp only [C_base]; omega
      · have h1 : cA + 1 ≤ (cA + 1) * (M0 + 6) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        dsimp only [C_base]; omega
    set CB := C_base * B
    set QB := C_q * B
    set DB := C_dec * B
    set CtB := ct * B
    have hEAM_B : (EAM ((z, ρ), y)).length ≤ 4 * CB + 8 := by
      have h1 := Nat.mul_le_mul_right B hC_bds.2.1
      have h4eq : 4 * (cA + 1) * (M0 + 4) * B = 4 * ((cA + 1) * (M0 + 4) * B) := by ring
      have h4CB : 4 * (C_base * B) = 4 * CB := rfl
      linarith only [hEAM_le, h1, h4eq, h4CB]
    have hTℓ_B : n + Tℓ z ≤ CB + C_base :=
      hTℓ_t.trans (Nat.add_le_add (Nat.mul_le_mul hC_bds.2.2.2.1 hB_ge_t) hC_bds.2.2.2.1)
    have hℓ_B : ℓ n ≤ CB := by
      have hℓM : ℓ n ≤ M0 * (P + 1) := by
        have h1 : cp * P + cp = cp * (P + 1) := by ring
        have h2 : cp ≤ M0 := by dsimp only [M0]; nlinarith only []
        exact (hℓP.trans_eq h1).trans (Nat.mul_le_mul_right (P + 1) h2)
      exact (hℓM.trans (Nat.mul_le_mul_left M0 hB_ge_P)).trans (Nat.mul_le_mul_right B (by omega))
    have hR_B : E.rateConst * ℓ n ≤ CB :=
      (hR_le.trans (Nat.mul_le_mul_left M0 hB_ge_P)).trans (Nat.mul_le_mul_right B (by omega))
    have hk_B : idxBits E ℓ n ≤ CB :=
      (hkIdx_le.trans (Nat.mul_le_mul_left M0 hB_ge_P)).trans (Nat.mul_le_mul_right B (by omega))
    have hdu_B : unifDim E ℓ n ≤ CB :=
      (hdu_le.trans (Nat.mul_le_mul_left (M0 + 1) hB_ge_P)).trans
        (Nat.mul_le_mul_right B hC_bds.2.2.2.2.2.1)
    have hsd_B : alg.samples n * unifDim E ℓ n ≤ CB :=
      hsd_le.trans (Nat.mul_le_mul_right B ((Nat.mul_le_mul_left _ (by omega)).trans hC_bds.2.1))
    have hρ_B : ρ.length ≤ CB :=
      hρ_le.trans (Nat.mul_le_mul_right B ((Nat.mul_le_mul_left _ (by omega)).trans hC_bds.2.1))
    have hy_B : y.length ≤ CB := hy_le.trans (Nat.mul_le_mul_right B hC_bds.2.2.2.2.2.2)
    have hdm_CB : ((encNat (alg.samples n)).length + (encNat (unifDim E ℓ n)).length + 2) ^ dm ≤
        CB := hdm_B.trans (Nat.mul_le_mul_right B hC_bds.2.2.2.2.1)
    have hs_B : alg.samples n ≤ CB :=
      (by nlinarith only [hsT] : alg.samples n ≤ (cA + 1) * (Tn + 1)).trans
        (Nat.mul_le_mul hC_bds.2.2.2.2.2.2 hB_ge_T)
    have hc_B : alg.coins n ≤ CB :=
      (by nlinarith only [hcT] : alg.coins n ≤ (cA + 1) * (Tn + 1)).trans
        (Nat.mul_le_mul hC_bds.2.2.2.2.2.2 hB_ge_T)
    have hTs_B : Ts n ≤ CB :=
      (by nlinarith only [hTsT] : Ts n ≤ cs * (Tn + 1)).trans
        (Nat.mul_le_mul hC_bds.2.2.1 hB_ge_T)
    have hTc_B : Tc n ≤ CB :=
      (by nlinarith only [hTcT] : Tc n ≤ (cA + 1) * (Tn + 1)).trans
        (Nat.mul_le_mul hC_bds.2.2.2.2.2.2 hB_ge_T)
    have hn_B : n ≤ CB :=
      (hnP.trans (Nat.le_succ P)).trans
        (hB_ge_P.trans (Nat.le_mul_of_pos_left B (by omega : 0 < C_base)))
    have hTr_bd : Tr_AM z ≤ 16 * CB + 16 * C_base := by
      rw [hTr_AM]
      change ((n + Ts n + (n + Tℓ z + ℓ n + E.rateConst * ℓ n) +
        (alg.samples n + unifDim E ℓ n + alg.samples n * unifDim E ℓ n +
          ((encNat (alg.samples n)).length + (encNat (unifDim E ℓ n)).length + 2) ^ dm) +
        (n + Tc n)) + n) ≤ _
      linarith only [hn_B, hTs_B, hTℓ_B, hℓ_B, hR_B, hs_B, hdu_B, hsd_B, hdm_CB, hTc_B]
    have hTq_bd : n + Ts n ≤ 2 * CB + 2 * C_base := by linarith only [hn_B, hTs_B]
    rw [hT_full]
    change n + Tr_AM z + (n + Ts n) + _ ≤
      2000 * (C_q + C_dec + ct + C_base + 10) * B + 2000 * (C_q + C_dec + ct + C_base + 10)
    have hRHS_eq : 2000 * (C_q + C_dec + ct + C_base + 10) * B +
        2000 * (C_q + C_dec + ct + C_base + 10) =
        2000 * QB + 2000 * DB + 2000 * CtB + 2000 * CB + 20000 * B +
        2000 * C_q + 2000 * C_dec + 2000 * ct + 2000 * C_base + 20000 := by
      dsimp only [QB, DB, CtB, CB]; ring
    rw [hRHS_eq]
    by_cases hℓz : ℓ n = 0
    · rw [ite_eq_right (by
        change ¬(headIsTrue (encUnary (ℓ n)) = true)
        rw [hℓz]; decide)]
      have hV0 : Tv (z, []) ≤ CB + C_base := by
        have h0 := hV_time z [] (by simp [n, hℓz])
        simp only [encBits_apply] at h0
        change n + Tℓ z + Tv (z, []) ≤ ct * t n + ct at h0
        have h1 : ct * t n + ct ≤ CB + C_base :=
          Nat.add_le_add (Nat.mul_le_mul hC_bds.2.2.2.1 hB_ge_t) hC_bds.2.2.2.1
        linarith only [h0, h1]
      change n + Tr_AM z + (n + Ts n) +
        (((EAM ((z, ρ), y)).length + Tℓ z + ℓ n) +
          (((EAM ((z, ρ), y)).length + (EAM ((z, ρ), y)).length) + Tv (z, []))) ≤ _
      linarith only [hn_B, hTr_bd, hTq_bd, hEAM_B, hTℓ_B, hℓ_B, hV0]
    · rw [ite_eq_left (by
        change headIsTrue (encUnary (ℓ n)) = true
        cases hℓk : ℓ n with
        | zero => exact absurd hℓk hℓz
        | succ k => simp [encUnary_apply, List.replicate_succ, headIsTrue_cons])]
      have hℓpos : 0 < ℓ n := Nat.pos_of_ne_zero hℓz
      set R := E.rateConst * ℓ n
      set kIdx := idxBits E ℓ n
      set du := unifDim E ℓ n
      set s := alg.samples n
      set sd := s * du
      set sc := sd + alg.coins n
      set ρidx := ρ.take sd
      set ρc := (ρ.drop sd).take (alg.coins n)
      set xr := ρ.drop sc
      set S := buildSample du [] ρidx y
      set h := alg.learn ((n, S), ρc)
      set y_cw := queryCodeword alg.evalHyp n R kIdx h [] xr
      set wT := E.dec y_cw
      have hkIdx_pos : 0 < kIdx := Nat.size_pos.mpr (Nat.mul_pos E.rateConst_pos hℓpos)
      have hdu_pos : 0 < du := by dsimp only [du]; rw [unifDim_eq_add]; omega
      have hρidx_len : ρidx.length = sd := by
        rw [List.length_take, hρ]; dsimp only [r, sd, s, du, n]; omega
      have hρc_len : ρc.length = alg.coins n := by
        rw [List.length_take, List.length_drop, hρ]; dsimp only [r, sd, s, du, n]; omega
      have hxr_len : xr.length = n := by
        rw [List.length_drop, hρ]; dsimp only [r, sc, sd, s, du, n]; omega
      have hchunk_len : (chunkPrefix du [] ρidx).length = s :=
        length_chunkPrefix_of_mul hdu_pos [] s ρidx hρidx_len
      have hS_len : S.length = s := by
        simp only [S, length_buildSample, hchunk_len, hy, q, s, n, min_self]
      have hS_dim : ∀ e ∈ S, e.1.length = unifDim E ℓ n := fun e he => by
        have := mem_chunkPrefix_length hdu_pos [] sd ρidx hρidx_len
          ⟨s, by dsimp only [sd]; ring⟩ e.1 (List.of_mem_zip he).1
        simpa [du] using this
      obtain ⟨hTl_bd, -, hh_len⟩ := hTl_le n S ρc hS_len hS_dim hρc_len
      have hchunk_enc_le : (encList encBits (chunkPrefix du [] ρidx)).length ≤ 8 * CB := by
        have hle := length_encList_chunkPrefix_le hdu_pos [] ρidx
        rw [hρidx_len, Nat.mul_div_cancel s hdu_pos, List.length_nil] at hle
        have hprod := Nat.mul_le_mul
          (by nlinarith only [hsT] : s + 1 ≤ 2 * (cA + 1) * (Tn + 1))
          (by nlinarith only [hdu_le] : 2 * 0 + 2 * du + 1 ≤ 2 * (M0 + 2) * (P + 1))
        have heq : (2 * (cA + 1) * (Tn + 1)) * (2 * (M0 + 2) * (P + 1)) =
            4 * ((cA + 1) * (M0 + 2)) * ((P + 1) * (Tn + 1)) := by ring
        have hfin := hle.trans (hprod.trans (heq ▸ Nat.mul_le_mul_left _ hB_ge_PT))
        have h2 := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 4
          ((Nat.mul_le_mul_left (cA + 1) (show M0 + 2 ≤ M0 + 4 by omega)).trans hC_bds.2.1))
        have h3 : 4 * C_base * B = 4 * CB := by dsimp only [CB]; ring
        linarith only [hfin, h2, h3]
      have hTeSup_le : ((Finset.range (R + 1)).sup fun i =>
            Te ((n, h), [] ++ BitString.binaryWord kIdx i ++ xr)) ≤
          cA * ((Tn + 1) * L) + cA := by
        refine Finset.sup_le fun i hi => ?_
        have hi_lt : i < 2 ^ kIdx := by
          have : i ≤ R := by simpa [Finset.mem_range] using hi
          exact lt_of_le_of_lt this (lt_two_pow_idxBits E ℓ n)
        have hq_len : ([] ++ BitString.binaryWord kIdx i ++ xr).length = unifDim E ℓ n := by
          rw [List.nil_append, List.length_append, BitString.length_binaryWord hi_lt, hxr_len,
            unifDim_eq_add, Nat.add_comm]
        exact (hTe_le n S ρc _ hS_len hS_dim hρc_len hq_len).1
      -- Linear chain of `T_*` bounds in `CB`, `QB`, `DB`
      have hT_Rnat_bd : T_Rnat ((z, ρ), y) ≤ 10 * CB + 10 * C_base := by
        rw [hT_Rnat]
        change (EAM ((z, ρ), y)).length + Tℓ z + ℓ n + R ≤ _
        linarith only [hEAM_B, hTℓ_B, hℓ_B, hR_B, hC_bds.1]
      have hT_kIdx_bd : T_kIdx ((z, ρ), y) ≤ 10 * CB + 10 * C_base := by
        rw [hT_kIdx]; exact hT_Rnat_bd
      have hT_du_bd : T_du ((z, ρ), y) ≤ 16 * CB + 16 * C_base := by
        rw [hT_du]; linarith only [hEAM_B, hT_kIdx_bd, hC_bds.1]
      have hT_sd_bd : T_sd ((z, ρ), y) ≤ 30 * CB + 30 * C_base := by
        rw [hT_sd]
        change (EAM ((z, ρ), y)).length + Ts n + T_du ((z, ρ), y) +
          (s + du + sd + ((encNat s).length + (encNat du).length + 2) ^ dm) ≤ _
        linarith only [hEAM_B, hTs_B, hT_du_bd, hs_B, hdu_B, hsd_B, hdm_CB, hC_bds.1]
      have hT_sc_bd : T_sc ((z, ρ), y) ≤ 38 * CB + 38 * C_base := by
        rw [hT_sc]; linarith only [hT_sd_bd, hEAM_B, hTc_B, hC_bds.1]
      have hpair_sd : (encPair encBits encUnary (ρ, sd)).length ≤ 3 * CB + 2 := by
        simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
        linarith only [hρ_B, hsd_B]
      have hT_ρidx_bd : T_ρidx ((z, ρ), y) ≤ 40 * CB + 40 * C_base := by
        rw [hT_ρidx]; linarith only [hEAM_B, hT_sd_bd, hpair_sd, hC_bds.1]
      have hT_ρdrop_bd : T_ρdrop ((z, ρ), y) ≤ 40 * CB + 40 * C_base := by
        rw [hT_ρdrop]; linarith only [hEAM_B, hT_sd_bd, hpair_sd, hC_bds.1]
      have hpair_c : (encPair encBits encUnary (ρ.drop sd, alg.coins n)).length ≤ 3 * CB + 2 := by
        simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
        have : (ρ.drop sd).length ≤ ρ.length := by rw [List.length_drop]; omega
        linarith only [this, hρ_B, hc_B]
      have hT_ρc_bd : T_ρc ((z, ρ), y) ≤ 52 * CB + 52 * C_base := by
        rw [hT_ρc]; linarith only [hT_ρdrop_bd, hEAM_B, hTc_B, hpair_c, hC_bds.1]
      have hpair_sc : (encPair encBits encUnary (ρ, sc)).length ≤ 5 * CB + 2 := by
        simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
        dsimp only [sc]; linarith only [hρ_B, hsd_B, hc_B]
      have hT_xr_bd : T_xr ((z, ρ), y) ≤ 50 * CB + 50 * C_base := by
        rw [hT_xr]; linarith only [hEAM_B, hT_sc_bd, hpair_sc, hC_bds.1]
      have hpair_S : (encPair encBits (encPair encBits (encPair encUnary encBits))
          (y, ([], (du, ρidx)))).length ≤ 7 * CB + 6 := by
        simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate,
          List.length_nil]
        linarith only [hy_B, hdu_B, hρidx_len, hsd_B]
      have hT_S_bd : T_S ((z, ρ), y) ≤ 84 * CB + 84 * C_base := by
        rw [hT_S]
        linarith only [hEAM_B, hT_du_bd, hT_ρidx_bd, hpair_S, hchunk_enc_le, hC_bds.1]
      have hTl_B : Tl ((n, S), ρc) ≤ CB :=
        (by nlinarith only [hTl_bd] : Tl ((n, S), ρc) ≤ (cA + 1) * (Tn + 1)).trans
          (Nat.mul_le_mul hC_bds.2.2.2.2.2.2 hB_ge_T)
      have hT_h_bd : T_h ((z, ρ), y) ≤ 150 * CB + 150 * C_base := by
        rw [hT_h]; linarith only [hEAM_B, hT_S_bd, hT_ρc_bd, hTl_B, hC_bds.1]
      have hq_enc : (encPair encNat (encPair (encPair encUnary encBits)
          (encPair encUnary (encPair encBits encBits)))
          (R, ((n, h), (kIdx, ([], xr))))).length ≤
          (4 * M0 + 8) * (P + 1) + 4 * cA * (Tn + 1) + 12 := by
        have hlenR : (encNat R).length ≤ M0 * (P + 1) := (length_encNat_le R).trans hR_le
        simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
          List.length_nil, hxr_len]
        nlinarith only [hlenR, hnP, hh_len, hkIdx_le]
      obtain ⟨hq_iter, hdec_pow_raw, hwT_len_raw⟩ := unif_am_query_dec_bounds
        (ce_dec := ce_dec) (Nat.succ_pos _) hd_bds.2.1 hd_bds.2.2.1 hd_bds.2.2.2.1
        hd_bds.2.2.2.2.1 hB_ge_PTL hB_ge_Pd hR_le hkIdx_le hq_enc hTeSup_le
      have hT_ycw_bd : T_ycw ((z, ρ), y) ≤ 260 * CB + QB + 260 * C_base + C_q := by
        rw [hT_ycw]
        change _ ≤ QB + C_q at hq_iter
        change T_Rnat ((z, ρ), y) +
          ((EAM ((z, ρ), y)).length + T_h ((z, ρ), y) +
            (T_kIdx ((z, ρ), y) + ((EAM ((z, ρ), y)).length + T_xr ((z, ρ), y)))) +
          (R + 1) *
            ((encPair encNat (encPair (encPair encUnary encBits)
              (encPair encUnary (encPair encBits encBits)))
              (R, ((n, h), (kIdx, ([], xr))))).length + R +
              (kIdx + (encNat R).length + 2) ^ dq +
              ((Finset.range (R + 1)).sup fun i =>
                Te ((n, h), [] ++ BitString.binaryWord kIdx i ++ xr))) ≤ _
        linarith only [hT_Rnat_bd, hEAM_B, hT_h_bd, hT_kIdx_bd, hT_xr_bd, hq_iter, hC_bds.1]
      have hdec_pow : (y_cw.length + 1) ^ ddec ≤ DB := by
        rw [length_queryCodeword]; exact hdec_pow_raw
      have hT_w_bd : T_w ((z, ρ), y) ≤ 260 * CB + QB + DB + 260 * C_base + C_q + C_dec := by
        rw [hT_w]; simp only [encBits_apply]
        change T_ycw ((z, ρ), y) + (y_cw.length + 1) ^ ddec ≤ _
        linarith only [hT_ycw_bd, hdec_pow]
      have hwT_len_le : wT.length ≤ DB + C_dec := by
        have h1 := hce_dec y_cw
        simp only [encBits_apply] at h1; rw [length_queryCodeword] at h1
        exact (h1.trans (Nat.le_add_right _ ce_dec)).trans hwT_len_raw
      have hpair_eq_le : (encPair encNat encNat (wT.length, ℓ n)).length ≤
          2 * DB + CB + 2 * C_dec + 2 := by
        rw [length_encPair]; dsimp only
        have h1 : (encNat wT.length).length ≤ wT.length := length_encNat_le _
        have h2 : (encNat (ℓ n)).length ≤ ℓ n := length_encNat_le _
        linarith only [h1, h2, hwT_len_le, hℓ_B]
      have hfw_eq : fw ((z, ρ), y) = wT := rfl
      rw [hfw_eq]
      split_ifs with hdec
      · have hwEq : wT.length = ℓ n :=
          of_decide_eq_true (by simpa only [Function.comp_apply] using hdec)
        have hVw : Tv (z, wT) ≤ CB + C_base := by
          have h0 := hV_time z wT (by simpa [n] using hwEq)
          simp only [encBits_apply] at h0
          change n + Tℓ z + Tv (z, wT) ≤ ct * t n + ct at h0
          have h1 : ct * t n + ct ≤ CB + C_base :=
            Nat.add_le_add (Nat.mul_le_mul hC_bds.2.2.2.1 hB_ge_t) hC_bds.2.2.2.1
          linarith only [h0, h1]
        change n + Tr_AM z + (n + Ts n) +
          (((EAM ((z, ρ), y)).length + Tℓ z + ℓ n) +
            ((T_w ((z, ρ), y) + ((EAM ((z, ρ), y)).length + Tℓ z + ℓ n) +
              (encPair encNat encNat (wT.length, ℓ n)).length) +
              (((EAM ((z, ρ), y)).length + T_w ((z, ρ), y)) + Tv (z, wT)))) ≤ _
        linarith only [hn_B, hTr_bd, hTq_bd, hEAM_B, hTℓ_B, hℓ_B, hT_w_bd, hpair_eq_le, hVw]
      · change n + Tr_AM z + (n + Ts n) +
          (((EAM ((z, ρ), y)).length + Tℓ z + ℓ n) +
            ((T_w ((z, ρ), y) + ((EAM ((z, ρ), y)).length + Tℓ z + ℓ n) +
              (encPair encNat encNat (wT.length, ℓ n)).length) +
              (EAM ((z, ρ), y)).length)) ≤ _
        linarith only [hn_B, hTr_bd, hTq_bd, hEAM_B, hTℓ_B, hℓ_B, hT_w_bd, hpair_eq_le]
  · intro z hzNotL ρ y
    have hno : ∀ w : List Bool, w.length = ℓ z.length → V (z, w) = false := fun w hw => by
      cases hVw : V (z, w) with
      | false => rfl
      | true => exact absurd ((hV_iff z).mpr ⟨w, hw, hVw⟩) hzNotL
    dsimp only [V_AM]; split_ifs with hℓ0 hwEq
    · exact hno [] (by simp [hℓ0])
    · exact hno _ hwEq
    · rfl

/-- **Claim `claim:uniform-dist-reduction`** (`extensions.tex:44-77`):
composes `claim_uniform_dist_reduction_am` with `prop_amtime_upper_bounds`. Any `m(n)`-sample,
`T(n)`-time uniform-distribution learner for `U_{L,V}` achieving error `eccErrorConst E / 100`
with confidence `2/3` places `L` in `RTIME(2^{O(m(n))} * T(n) * log(T(n)) * poly(t(n)))`. -/
theorem claim_uniform_dist_reduction {t p ℓ : ℕ → ℕ} {V : List Bool × List Bool → Bool}
    {L : Set (List Bool)} (E : EfficientBinaryECC)
    (hV : IsBoundedCertVerifier encBits t p ℓ V L)
    (hp_ge : ∀ n, n ≤ p n) (hpt : ∀ n, p n ≤ t n)
    {alg : CompPACLearner (unifDim E ℓ)} {m T : ℕ → ℕ}
    (hm_samp : ∀ n, alg.samples n ≤ m n)
    (hSamp : ∃ (Ts Ss : ℕ → ℕ) (cs : ℕ),
      ComputableInO alg.samples encUnary encUnary Ts Ss ∧ ∀ n, Ts n ≤ cs * T n + cs)
    (hTime : alg.RunsInTime T)
    (hLearn : alg.LearnsUniform (unifCertConceptClass E V ℓ) (eccErrorConst E / 100) (1 / 3)) :
    ∃ c d : ℕ, L ∈ RTIME encBits fun n =>
      2 ^ (c * m n) * ((T n + 1) * (Nat.log 2 (T n + 1) + 1) * (t n + 1) ^ d) := by
  obtain ⟨d, hAM⟩ := claim_uniform_dist_reduction_am E hV hp_ge hm_samp hSamp hTime hLearn
  obtain ⟨c, hRT⟩ := prop_amtime_upper_bounds hAM
  refine ⟨c, d + 1, RTIME_mono_of_le_mul_add (C := 4 * 2 ^ c) (fun n => ?_) hRT⟩
  have h1 : p n + 1 ≤ t n + 1 := Nat.add_le_add_right (hpt n) 1
  have h2 : (p n + 1) ^ d ≤ (t n + 1) ^ (d + 1) :=
    (Nat.pow_le_pow_left h1 d).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d))
  have h3 : (p n + 1) * ((T n + 1) * (Nat.log 2 (T n + 1) + 1)) ≤
      (T n + 1) * (Nat.log 2 (T n + 1) + 1) * (t n + 1) ^ (d + 1) := by
    have hpd : p n + 1 ≤ (t n + 1) ^ (d + 1) :=
      h1.trans (Nat.le_self_pow (Nat.succ_ne_zero d) (t n + 1))
    rw [mul_comm (p n + 1)]
    exact Nat.mul_le_mul_left _ hpd
  have h4 : (p n + 1) ^ d ≤ (T n + 1) * (Nat.log 2 (T n + 1) + 1) * (t n + 1) ^ (d + 1) :=
    h2.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
  have h5 : t n ≤ (T n + 1) * (Nat.log 2 (T n + 1) + 1) * (t n + 1) ^ (d + 1) :=
    ((Nat.le_succ (t n)).trans (Nat.le_self_pow (Nat.succ_ne_zero d) (t n + 1))).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
  have h6 : 1 ≤ (T n + 1) * (Nat.log 2 (T n + 1) + 1) * (t n + 1) ^ (d + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
  have hsum : (p n + 1) * ((T n + 1) * (Nat.log 2 (T n + 1) + 1)) + (p n + 1) ^ d + t n + 1 ≤
      4 * ((T n + 1) * (Nat.log 2 (T n + 1) + 1) * (t n + 1) ^ (d + 1)) := by omega
  have hpow_eq : 2 ^ (c * m n + c) = 2 ^ c * 2 ^ (c * m n) := by rw [pow_add, mul_comm]
  rw [hpow_eq]
  have hmul := Nat.mul_le_mul_left (2 ^ c * 2 ^ (c * m n)) hsum
  have heq : 2 ^ c * 2 ^ (c * m n) *
      (4 * ((T n + 1) * (Nat.log 2 (T n + 1) + 1) * (t n + 1) ^ (d + 1))) =
      4 * 2 ^ c * (2 ^ (c * m n) *
        ((T n + 1) * (Nat.log 2 (T n + 1) + 1) * (t n + 1) ^ (d + 1))) := by ring
  exact (hmul.trans_eq heq).trans (Nat.le_add_right ..)

/-! ### 4. Main Theorem `thm:uniform` (`extensions.tex:7-15`, `81-83`) -/

/-- The canonical uniform-distribution hard concept family `U*` for growth function `p`
(`extensions.tex:82`). -/
@[expose] def unifHardClass (p : ℕ → ℕ) : ConceptFamily (unifDim justesenECC p) :=
  unifCertConceptClass justesenECC (taggedUniversalVerifier p) p

/-- **Theorem `thm:uniform`** (`extensions.tex:7-15`, `81-83`):
For every time-constructible monotone growth function `p(n) ≥ n`, `unifHardClass p` satisfies:
1. `vcDim (U* n) ≤ n`, `NTIME(p log p, p)`-enumerability, and an `O(n / ε)`-sample
   `2^{O(p(n))}`-time learner for all `ε, δ > 0`.
2. Any `m(n)`-sample, `T(n)`-time learner achieving error `eccErrorConst justesenECC / 100`
   over the uniform distribution collapses `taggedUniversalNTIME p` into
   `RTIME(2^{O(m(n))} T(n) log T(n) poly(p(n)))`.
3. For every `ε, δ > 0`, an `O(p(n) / ε)`-sample learner running in strict linear time
   `O((unifDim + 1) * (p(n) / ε + 1))` over every distribution. -/
theorem thm_uniform {p : ℕ → ℕ} (hp : TimeConstructible p) (hge : ∀ n, n ≤ p n)
    (hp_mono : Monotone p) :
    let E := justesenECC
    let U := unifHardClass p
    let tU : ℕ → ℕ := fun n => (p n + 1) * (Nat.log 2 (p n + 1) + 1)
    -- (1) `vcDim ≤ n`, `NTIME(p log p, p)`-enumerability, and `O(n/ε)`-sample `2^{O(p)}` learner
    (∀ n, PACLearning.HasFiniteVCDim (U n) ∧ PACLearning.vcDim (U n) ≤ n) ∧
    IsNTIMEEnumerable tU p U ∧
    (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      ∃ (alg : CompPACLearner (unifDim E p)) (c : ℕ),
        (∀ n, alg.samples n = ⌈(n * Real.log 2 + Real.log δ⁻¹) / ε⌉₊) ∧
        alg.RunsInTime (fun n => (tU n + 1) * 2 ^ (c * p n + c)) ∧
        alg.LearnsPAC U ε δ) ∧
    -- (2) Uniform-distribution collapse for `taggedUniversalNTIME p`
    (∀ {alg : CompPACLearner (unifDim E p)} {m T : ℕ → ℕ},
      (∀ n, alg.samples n ≤ m n) →
      (∃ (Ts Ss : ℕ → ℕ) (cs : ℕ),
        ComputableInO alg.samples encUnary encUnary Ts Ss ∧ ∀ n, Ts n ≤ cs * T n + cs) →
      alg.RunsInTime T →
      alg.LearnsUniform U (eccErrorConst E / 100) (1 / 3) →
      ∃ c d : ℕ, taggedUniversalNTIME p ∈ RTIME encBits fun n =>
        2 ^ (c * m n) * ((T n + 1) * (Nat.log 2 (T n + 1) + 1) * (tU n + 1) ^ d)) ∧
    -- (3) `O(p(n)/ε)`-sample linear-time distribution-free learner
    (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      ∃ (alg : CompPACLearner (unifDim E p)) (c : ℕ),
        (∀ n, alg.samples n ≤ c * ⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + c) ∧
        alg.RunsInTime (fun n =>
          (unifDim E p n + 1) * (⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + 1)) ∧
        alg.LearnsPAC U ε δ) := by
  intro E U tU
  have hV := taggedUniversalNTIME_mem_NTIMEWithCert hp hge
  have htU_mono : Monotone tU := fun a b hab =>
    Nat.mul_le_mul (Nat.add_le_add_right (hp_mono hab) 1)
      (Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right (hp_mono hab) 1)) 1)
  have hptU : ∀ n, p n ≤ tU n := fun n =>
    (Nat.le_succ (p n)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun n => vcDim_unifCertConceptClass_le E (taggedUniversalVerifier p) p n
  · exact unifCertConceptClass_isNTIMEEnumerable E hV htU_mono hge hptU Prod.snd
      (ComputableInPolyTime.snd encUnary encUnary) fun _ => rfl
  · intro ε δ hε0 hδ0
    exact unifCertConceptClass_small_samples_learner E hV hge hptU hε0 hδ0
  · intro alg m T hm hSamp hTime hLearn
    exact claim_uniform_dist_reduction E hV hge hptU hm hSamp hTime hLearn
  · intro ε δ hε0 hδ0
    have hp_un : ComputableInO p encUnary encUnary (fun n => p n + p n) (fun n => p n + p n) := by
      have hp_nat : ComputableInO p encUnary encNat (fun n => n + p n) (fun n => n + p n) :=
        ((hp.computableInO.comp (ComputableInO.of_eq (f := fun n : ℕ => List.replicate n true)
          (encIn := encUnary) (encMid := encBits) fun _ => rfl)).of_enc_eq fun n => by
            simp [Function.comp_apply]).mono 2
          (fun n => by simp [encUnary_apply]; omega) (fun n => by simp [encUnary_apply]; omega)
      have h1 := ComputableInO.natToUnary.comp hp_nat
      exact h1.mono 2 (fun n => by have := hge n; omega) (fun n => by have := hge n; omega)
    exact unifCertConceptClass_large_samples_learner E hV hp_un
      (cℓ := 2) (fun n => by omega) hε0 hδ0

/-- Companion `NTIME(p)`-hardness pullback of `thm_uniform` (`extensions.tex:12`): under `hp_pad`,
any uniform-distribution learner for `unifHardClass p` collapses every `L ∈ NTIME encBits p` into
`RTIME`. -/
theorem thm_uniform_collapse {p : ℕ → ℕ} (hp : TimeConstructible p) (hge : ∀ n, n ≤ p n)
    (hp_mono : Monotone p) (hp_pad : ∀ k : ℕ, ∃ c : ℕ, ∀ n : ℕ, k * (p n + 1) ≤ p (c * n + c))
    {alg : CompPACLearner (unifDim justesenECC p)} {m T : ℕ → ℕ}
    (hm_samp : ∀ n, alg.samples n ≤ m n)
    (hSamp : ∃ (Ts Ss : ℕ → ℕ) (cs : ℕ),
      ComputableInO alg.samples encUnary encUnary Ts Ss ∧ ∀ n, Ts n ≤ cs * T n + cs)
    (hTime : alg.RunsInTime T)
    (hLearn : alg.LearnsUniform (unifHardClass p) (eccErrorConst justesenECC / 100) (1 / 3)) :
    ∀ L ∈ NTIME encBits p, ∃ c_red c d : ℕ, 1 ≤ c_red ∧
      L ∈ RTIME encBits fun n =>
        let N := c_red * n + c_red
        2 ^ (c * m N) *
          ((T N + 1) * (Nat.log 2 (T N + 1) + 1) *
            ((p N + 1) * (Nat.log 2 (p N + 1) + 1) + 1) ^ d) + n := by
  intro L hL
  obtain ⟨c_red, hc_red, hpull⟩ := mem_RTIME_of_taggedUniversalNTIME hge hp_mono hp_pad hL
  obtain ⟨c, d, hRT⟩ := (thm_uniform hp hge hp_mono).2.2.2.1 hm_samp hSamp hTime hLearn
  have hL_rt := hpull hRT
  exact ⟨c_red, c, d, hc_red, hL_rt⟩

end Papers.arxiv_2507_13222
