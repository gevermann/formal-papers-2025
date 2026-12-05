module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Bhanja, Asaf Petruschka,
   "Near-Optimal Vertex Fault-Tolerant Labels for Steiner Connectivity", arXiv:2506.23215,
   https://arxiv.org/abs/2506.23215. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2506_23215.BasicTools
public import Papers.arxiv_2506_23215.DuanPettieDecomp
public import Papers.arxiv_2506_23215.SubsetLabels

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main `f`-Fault-Tolerant Steiner Connectivity Labeling Scheme (`thm:main`)

This module formalizes Section 3 of `arXiv:2506.23215` (`main.tex:477-678`):
- Unconditional base cases for `|U| ≤ 1` (`0`-bit labels) and `f = 1` (`1`-bit labels,
  `main.tex:477`).
- The main labeling algorithm (`alg:label`, `main.tex:485-500`) and query algorithm (`alg:query`,
  `main.tex:545-576`), combining our unconditional Duan–Pettie decomposition (`duan_pettie_decomp`),
  unconditional subset labels (`lemma_explicit_labels`), and Corollary `cor:is-conn-to-U-labels`
  (`terminalReachSchemeOfST`) as a black-box reduction over any `f`-FT `s`-`t` connectivity
  labeling schemes (`STConnLabelingScheme`) for `G` and `auxTerminalGraph G U`.
- Claim `claim:label-legnth` (`main.tex:504-531`): exact bit-length analysis proving
  `O(|U|^{1 - 1/f} · (B_st + f log n))` bits per vertex label.
- Claim `claim:soudness` (`main.tex:583-594`) and Claim `claim:completness` (`main.tex:598-675`):
  exact soundness and completeness of `alg:query`.
- Theorem `thm:main` (`main.tex:265-274`) for both vertex faults and mixed vertex+edge faults,
  plus concrete unconditional non-vacuity witnesses on `cycleGraph 5`.

## Main results

- `steinerSchemeCardLeOne`, `steinerSchemeOneFault`: unconditional base schemes.
- `sum_choose_le_three_mul_rpow`: combinatorial binomial bound `∑_{k<f} C(b, k) ≤ 3 |U|^{1-1/f}`.
- `mainSteinerScheme`: concrete `SteinerConnLabelingScheme G U f` implementing `alg:label` and
  `alg:query`.
- `claim_label_length`, `claim_soundness`, `claim_completeness`: faithful formalizations of
  Claims `claim:label-legnth`, `claim:soudness`, and `claim:completness`.
- `thm_main_vertex_faults`, `thm_main_mixed_faults`: Theorem `thm:main` (`main.tex:265-274`).
-/

public section

namespace Papers.arxiv_2506_23215

open SimpleGraph

/-! ### Unconditional Base Cases (`|U| ≤ 1` and `f = 1`) -/

section BaseCases

variable {V : Type*}

/-- Unconditional `0`-bit Steiner connectivity labeling scheme when `|U| ≤ 1`: no fault set can
separate two terminals. -/
def steinerSchemeCardLeOne (G : SimpleGraph V) (U : Finset V) (f : ℕ) (hU : U.card ≤ 1) :
    SteinerConnLabelingScheme G U f where
  label _ := []
  query _ := false
  maxLen := 0
  label_length_le _ := le_rfl
  correct F _ _ := by
    simp only [Bool.false_eq_true, false_iff, isSteinerCut_iff, separates_iff]
    rintro ⟨u₁, hu₁, hu₁F, u₂, hu₂, _, hnr⟩
    have heq : u₁ = u₂ := Finset.card_le_one.mp hU u₁ hu₁ u₂ hu₂
    subst heq
    exact hnr (ReachableAvoid.refl hu₁F)

/-- Unconditional `1`-bit `1`-fault-tolerant Steiner connectivity labeling scheme (`main.tex:477`):
each vertex `x` simply stores the single bit indicating whether `{x}` is a `U`-Steiner cut. -/
noncomputable def steinerSchemeOneFault (G : SimpleGraph V) (U : Finset V) :
    SteinerConnLabelingScheme G U 1 where
  label x := by
    classical
    exact [decide (IsSteinerCut G U {x})]
  query mf := decide ([true] ∈ mf)
  maxLen := 1
  label_length_le _ := by classical simp
  correct F hne hF := by
    classical
    have hcard : F.card = 1 := le_antisymm hF (Finset.card_pos.mpr hne)
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    simp [decide_eq_true_eq]

end BaseCases

/-! ### Combinatorial Binomial Bound (`claim:label-legnth`, `main.tex:518-525`) -/

section CombinatorialBound

/-- Elementary factorial lower bound: `2 ^ (k - 1) ≤ k!` for all `k ≥ 1`. -/
private theorem two_pow_pred_le_factorial : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ k.factorial
  | 0, h => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := two_pow_pred_le_factorial (k + 1) (by omega)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have hfac : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
    have hstep : 2 * 2 ^ k ≤ (k + 2) * (k + 1).factorial :=
      Nat.mul_le_mul (by omega) ih
    simpa [hpow, hfac] using hstep

/-- Finite geometric series bound: `∑ i ∈ Finset.range m, ((2 : ℝ) ^ i)⁻¹ ≤ 2`. -/
private theorem sum_inv_two_pow_le_two (m : ℕ) :
    ∑ i ∈ Finset.range m, ((2 : ℝ) ^ i)⁻¹ ≤ 2 := by
  have hstrong : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((2 : ℝ) ^ i)⁻¹ = 2 - 2 * ((2 : ℝ) ^ m)⁻¹ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hne]
      ring
  rw [hstrong m]
  have hnonneg : (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ m)⁻¹ := by positivity
  linarith

/-- Binomial sum bound (`claim:label-legnth`, `main.tex:518-525`): if `f ≥ 2`, `k ≥ 1`, and
`b ≤ k ^ (1 / f)`, then `∑_{j=0}^{f-1} C(b, j) ≤ 3 * k ^ (1 - 1 / f)`. -/
theorem sum_choose_le_three_mul_rpow {f k b : ℕ} (hf : 2 ≤ f) (hk : 1 ≤ k)
    (hb : (b : ℝ) ≤ (k : ℝ) ^ (1 / (f : ℝ))) :
    (∑ j ∈ Finset.range f, (b.choose j : ℝ)) ≤ 3 * (k : ℝ) ^ (1 - 1 / (f : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
  have hexp_nonneg : (0 : ℝ) ≤ 1 - 1 / (f : ℝ) := by
    have : (1 : ℝ) / (f : ℝ) ≤ 1 := by
      rw [div_le_one hf_pos]
      exact_mod_cast (by omega : 1 ≤ f)
    linarith
  have hpow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (1 - 1 / (f : ℝ)) :=
    Real.one_le_rpow hk_ge1 hexp_nonneg
  by_cases hb0 : b = 0
  · subst hb0
    have hsum1 : ∑ j ∈ Finset.range f, ((Nat.choose 0 j : ℕ) : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        cases j with
        | zero => exact (hj0 rfl).elim
        | succ j => simp [Nat.choose_zero_succ]
      · intro h0
        exact (h0 (Finset.mem_range.mpr (by omega))).elim
    rw [hsum1]
    linarith
  · have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    have hbf : (b : ℝ) ^ (f - 1) ≤ (k : ℝ) ^ (1 - 1 / (f : ℝ)) := by
      have h1 : (b : ℝ) ^ (f - 1) ≤ ((k : ℝ) ^ (1 / (f : ℝ))) ^ (f - 1) :=
        pow_le_pow_left₀ (by positivity) hb (f - 1)
      have h2 : ((k : ℝ) ^ (1 / (f : ℝ))) ^ (f - 1) = (k : ℝ) ^ (1 - 1 / (f : ℝ)) := by
        rw [← Real.rpow_natCast ((k : ℝ) ^ (1 / (f : ℝ))) (f - 1),
          ← Real.rpow_mul (le_of_lt hk_pos)]
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ f), Nat.cast_one]
        field_simp [ne_of_gt hf_pos]
      linarith
    have hsplit : ∑ j ∈ Finset.range f, (b.choose j : ℝ) =
        1 + ∑ i ∈ Finset.range (f - 1), (b.choose (i + 1) : ℝ) := by
      have hf_eq : f = (f - 1) + 1 := by omega
      conv_lhs => rw [hf_eq, Finset.sum_range_succ']
      simp [add_comm]
    rw [hsplit]
    have hterm : ∀ i ∈ Finset.range (f - 1),
        (b.choose (i + 1) : ℝ) ≤ (b : ℝ) ^ (f - 1) * ((2 : ℝ) ^ i)⁻¹ := by
      intro i hi
      have hi_lt : i < f - 1 := Finset.mem_range.mp hi
      have hdesc : b.choose (i + 1) * (i + 1).factorial ≤ b ^ (i + 1) := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow b (i + 1)
      have hfac_ge : 2 ^ i ≤ (i + 1).factorial := by
        simpa using two_pow_pred_le_factorial (i + 1) (by omega)
      have hmul_nat : b.choose (i + 1) * 2 ^ i ≤ b ^ (i + 1) :=
        (Nat.mul_le_mul_left _ hfac_ge).trans hdesc
      have hmul_real : (b.choose (i + 1) : ℝ) * (2 : ℝ) ^ i ≤ (b : ℝ) ^ (i + 1) := by
        exact_mod_cast hmul_nat
      have hpow_le : (b : ℝ) ^ (i + 1) ≤ (b : ℝ) ^ (f - 1) :=
        pow_le_pow_right₀ hb_ge1 (by omega)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
      calc (b.choose (i + 1) : ℝ)
          = (b.choose (i + 1) : ℝ) * (2 : ℝ) ^ i * ((2 : ℝ) ^ i)⁻¹ := by
              field_simp [ne_of_gt h2pos]
        _ ≤ (b : ℝ) ^ (i + 1) * ((2 : ℝ) ^ i)⁻¹ :=
              mul_le_mul_of_nonneg_right hmul_real (by positivity)
        _ ≤ (b : ℝ) ^ (f - 1) * ((2 : ℝ) ^ i)⁻¹ :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
    have hsum_tail : ∑ i ∈ Finset.range (f - 1), (b.choose (i + 1) : ℝ) ≤
        2 * (b : ℝ) ^ (f - 1) := by
      calc ∑ i ∈ Finset.range (f - 1), (b.choose (i + 1) : ℝ)
          ≤ ∑ i ∈ Finset.range (f - 1), (b : ℝ) ^ (f - 1) * ((2 : ℝ) ^ i)⁻¹ :=
              Finset.sum_le_sum hterm
        _ = (b : ℝ) ^ (f - 1) * ∑ i ∈ Finset.range (f - 1), ((2 : ℝ) ^ i)⁻¹ := by
              rw [← Finset.mul_sum]
        _ ≤ (b : ℝ) ^ (f - 1) * 2 :=
              mul_le_mul_of_nonneg_left (sum_inv_two_pow_le_two (f - 1)) (by positivity)
        _ = 2 * (b : ℝ) ^ (f - 1) := mul_comm _ _
    linarith

end CombinatorialBound

/-! ### Labeling and Query Algorithms (`alg:label` and `alg:query`) -/

section MainAlgorithm

variable {n : ℕ}

/-- Combined vertex label `ℓ*(v) = (v, ℓ(v), bar_ell(v))` (`main.tex:482`). -/
def ellStar (n : ℕ) {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {f : ℕ}
    (st : STConnLabelingScheme G f) (tr : TerminalReachLabelingScheme G U f)
    (v : Fin n) : List Bool :=
  encodePair (encodeNatFixed (bitWidth n) v.val) (encodePair (st.label v) (tr.label v))

/-- Decoder for `ellStar`, recovering `(v.val, ℓ(v), bar_ell(v))`. -/
def decodeEllStar (bs : List Bool) : Option (ℕ × List Bool × List Bool) :=
  match decodePair bs with
  | some (vBits, rest) =>
    match decodePair rest with
    | some (lSt, lTr) => some (decodeNatFixed vBits, lSt, lTr)
    | none => none
  | none => none

/-- Exact round-trip decoding of `ellStar`. -/
theorem decodeEllStar_ellStar {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {f : ℕ}
    (st : STConnLabelingScheme G f) (tr : TerminalReachLabelingScheme G U f) (v : Fin n) :
    decodeEllStar (ellStar n st tr v) = some (v.val, st.label v, tr.label v) := by
  unfold decodeEllStar ellStar
  rw [decodePair_encodePair]
  dsimp only
  rw [decodePair_encodePair]
  dsimp only
  rw [decodeNatFixed_encodeNatFixed (lt_trans v.isLt (lt_two_pow_bitWidth n))]

/-- Upper bound on the bit length of `ellStar`. -/
def ellStarMaxLen (n Mst Mtr : ℕ) : ℕ :=
  bitWidth n + 2 * Nat.log 2 (bitWidth n) + 3 + (Mst + Mtr + 2 * Nat.log 2 Mst + 3)

/-- Explicit formula for `ellStarMaxLen`. -/
theorem ellStarMaxLen_eq (n Mst Mtr : ℕ) :
    ellStarMaxLen n Mst Mtr =
      bitWidth n + 2 * Nat.log 2 (bitWidth n) + 3 + (Mst + Mtr + 2 * Nat.log 2 Mst + 3) := by
  rfl

/-- Every `ellStar` bitstring has length at most `ellStarMaxLen n st.maxLen tr.maxLen`. -/
theorem length_ellStar_le {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {f : ℕ}
    (st : STConnLabelingScheme G f) (tr : TerminalReachLabelingScheme G U f) (v : Fin n) :
    (ellStar n st tr v).length ≤ ellStarMaxLen n st.maxLen tr.maxLen := by
  unfold ellStar ellStarMaxLen
  rw [length_encodePair, length_encodePair, length_encodeNatFixed]
  have h1 := st.label_length_le v
  have h2 := tr.label_length_le v
  have hlog : Nat.log 2 (st.label v).length ≤ Nat.log 2 st.maxLen := Nat.log_mono_right h1
  omega

/-- Encoding of a single `(K, ℓ̂(K))` table entry stored in line 9 of `alg:label`. -/
private noncomputable def encodeSubsetEntry (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U K : Finset (Fin n)) (f : ℕ) : List Bool :=
  encodePair (encodeNatListFixed (bitWidth n) (K.toList.map Fin.val)) (subsetLabel G U K f)

/-- Decoding of a single `(K, ℓ̂(K))` table entry. -/
private def decodeSubsetEntry (n : ℕ) (bs : List Bool) : Option (List ℕ × List Bool) :=
  match decodePair bs with
  | some (kBits, subLb) =>
    match decodeNatListFixed (bitWidth n) kBits with
    | some (ks, []) => some (ks, subLb)
    | _ => none
  | none => none

private theorem decodeSubsetEntry_encodeSubsetEntry (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U K : Finset (Fin n)) (f : ℕ) :
    decodeSubsetEntry n (encodeSubsetEntry G U K f) =
      some (K.toList.map Fin.val, subsetLabel G U K f) := by
  unfold decodeSubsetEntry encodeSubsetEntry
  rw [decodePair_encodePair]
  dsimp only
  have hlt : ∀ x ∈ K.toList.map Fin.val, x < 2 ^ bitWidth n := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨v, _, rfl⟩ := hx
    exact lt_trans v.isLt (lt_two_pow_bitWidth n)
  have hdec := decodeNatListFixed_encodeNatListFixed_append (bitWidth n)
    (K.toList.map Fin.val) hlt []
  rw [List.append_nil] at hdec
  rw [hdec]

/-- Upper bound on the bit length of each `(K, ℓ̂(K))` entry when `K.card ≤ f`. -/
private def subsetEntryMaxLen (n f : ℕ) : ℕ :=
  let kLen := 2 * Nat.log 2 f + 3 + f * bitWidth n
  let subLen := 5 + 2 * Nat.log 2 (3 * f) + 3 * f * (Nat.log 2 n + 6)
  kLen + subLen + 2 * Nat.log 2 kLen + 3

private theorem length_encodeSubsetEntry_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U K : Finset (Fin n)) (f : ℕ) (hK : K.card ≤ f) :
    (encodeSubsetEntry G U K f).length ≤ subsetEntryMaxLen n f := by
  unfold encodeSubsetEntry subsetEntryMaxLen
  dsimp only
  rw [length_encodePair, length_encodeNatListFixed]
  have hlen : (K.toList.map Fin.val).length = K.card := by simp
  have hlogK : Nat.log 2 (K.toList.map Fin.val).length ≤ Nat.log 2 f :=
    Nat.log_mono_right (by omega)
  have hmul : (K.toList.map Fin.val).length * bitWidth n ≤ f * bitWidth n :=
    Nat.mul_le_mul_right _ (by omega)
  have hk_le : 2 * Nat.log 2 (K.toList.map Fin.val).length + 3 +
      (K.toList.map Fin.val).length * bitWidth n ≤
      2 * Nat.log 2 f + 3 + f * bitWidth n := by omega
  have hlog_kLen : Nat.log 2 (2 * Nat.log 2 (K.toList.map Fin.val).length + 3 +
      (K.toList.map Fin.val).length * bitWidth n) ≤
      Nat.log 2 (2 * Nat.log 2 f + 3 + f * bitWidth n) :=
    Nat.log_mono_right hk_le
  have hsub := length_subsetLabel_le G U K f
  omega

/-- Auxiliary choice of `u_x` (`main.tex:481`): an arbitrary terminal `u ∈ U` connected to `x` in
`G - B`, or `none` if no such terminal exists. -/
private noncomputable def chooseTerminalAvoid (G : SimpleGraph (Fin n))
    (U B : Finset (Fin n)) (x : Fin n) : Option (Fin n) := by
  classical
  exact if h : ∃ u ∈ U, ReachableAvoid G B x u then some (Classical.choose h) else none

private theorem chooseTerminalAvoid_spec {G : SimpleGraph (Fin n)} {U B : Finset (Fin n)}
    {x u : Fin n} (h : chooseTerminalAvoid G U B x = some u) :
    u ∈ U ∧ ReachableAvoid G B x u := by
  classical
  unfold chooseTerminalAvoid at h
  by_cases hex : ∃ u ∈ U, ReachableAvoid G B x u
  · simp only [hex, ↓reduceDIte, Option.some.injEq] at h
    subst h
    exact Classical.choose_spec hex
  · simp only [hex, ↓reduceDIte] at h
    cases h

private theorem chooseTerminalAvoid_isSome {G : SimpleGraph (Fin n)} {U B : Finset (Fin n)}
    {x : Fin n} (hex : ∃ u ∈ U, ReachableAvoid G B x u) :
    ∃ u : Fin n, chooseTerminalAvoid G U B x = some u ∧ u ∈ U ∧ ReachableAvoid G B x u := by
  classical
  unfold chooseTerminalAvoid
  simp only [hex, ↓reduceDIte]
  exact ⟨Classical.choose hex, rfl, Classical.choose_spec hex⟩

/-- Algorithm `alg:label` (`main.tex:485-500`): constructs the vertex label `L(x)` given a
Duan–Pettie decomposition `(T, B)`, an `s`-`t` connectivity scheme `st`, and a terminal-reachability
scheme `tr`. -/
noncomputable def algLabel (G T : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel T.Adj]
    (U B : Finset (Fin n)) (f : ℕ)
    (st : STConnLabelingScheme G f) (tr : TerminalReachLabelingScheme G U f)
    (x : Fin n) : List Bool :=
  let p1 := ellStar n st tr x
  let p2 := encodeOption ((chooseTerminalAvoid G U B x).map (ellStar n st tr))
  let p3 := encodeBitList (B.toList.map (ellStar n st tr))
  let p4 := subsetLabel G U ∅ f
  let p5 :=
    if x ∈ B then
      let Ks := (B.powerset.filter fun K ↦ x ∈ K ∧ K.card ≤ f).toList
      true :: encodeBitList (Ks.map fun K ↦ encodeSubsetEntry G U K f)
    else
      false :: encodeBitList (((deleteVertsGraph T B).neighborFinset x).toList.map
        (ellStar n st tr))
  encodeBitList [p1, p2, p3, p4, p5]

/-- Decodes the 5 framed components `(p1, p2, p3, p4, p5)` of an `algLabel` bitstring. -/
private def unpackAlgLabel (lb : List Bool) :
    Option (List Bool × List Bool × List Bool × List Bool × List Bool) :=
  match decodeBitList lb with
  | some ([p1, p2, p3, p4, p5], []) => some (p1, p2, p3, p4, p5)
  | _ => none

private theorem unpackAlgLabel_algLabel (G T : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel T.Adj] (U B : Finset (Fin n)) (f : ℕ)
    (st : STConnLabelingScheme G f) (tr : TerminalReachLabelingScheme G U f) (x : Fin n) :
    unpackAlgLabel (algLabel G T U B f st tr x) =
      some (ellStar n st tr x,
        encodeOption ((chooseTerminalAvoid G U B x).map (ellStar n st tr)),
        encodeBitList (B.toList.map (ellStar n st tr)),
        subsetLabel G U ∅ f,
        if x ∈ B then
          true :: encodeBitList (((B.powerset.filter fun K ↦ x ∈ K ∧ K.card ≤ f).toList).map
            fun K ↦ encodeSubsetEntry G U K f)
        else
          false :: encodeBitList (((deleteVertsGraph T B).neighborFinset x).toList.map
            (ellStar n st tr))) := by
  unfold unpackAlgLabel algLabel
  have hdec := decodeBitList_encodeBitList_append
    [ellStar n st tr x,
      encodeOption ((chooseTerminalAvoid G U B x).map (ellStar n st tr)),
      encodeBitList (B.toList.map (ellStar n st tr)),
      subsetLabel G U ∅ f,
      if x ∈ B then
        true :: encodeBitList (((B.powerset.filter fun K ↦ x ∈ K ∧ K.card ≤ f).toList).map
          fun K ↦ encodeSubsetEntry G U K f)
      else
        false :: encodeBitList (((deleteVertsGraph T B).neighborFinset x).toList.map
          (ellStar n st tr))] []
  rw [List.append_nil] at hdec
  convert congrArg (fun o ↦ match o with
    | some ([p1, p2, p3, p4, p5], []) => some (p1, p2, p3, p4, p5)
    | _ => none) hdec

/-- Extracts all `ℓ*`-bitstrings stored inside a single label `lb` (Lines 1, 2, 3, and 6 of
`alg:label`). -/
private def storedEllStars (lb : List Bool) : List (List Bool) :=
  match unpackAlgLabel lb with
  | none => []
  | some (p1, p2, p3, _, p5) =>
    let fromP2 := match decodeOption p2 with
      | some (some bs) => [bs]
      | _ => []
    let fromP3 := match decodeBitList p3 with
      | some (xs, []) => xs
      | _ => []
    let fromP5 := match p5 with
      | false :: rest =>
        match decodeBitList rest with
        | some (xs, []) => xs
        | _ => []
      | _ => []
    p1 :: (fromP2 ++ fromP3 ++ fromP5)

/-- Algorithm `alg:query` (`main.tex:545-576`): decides whether the fault set `F` (presented only
as the multiset `mf` of its vertex labels `{L(x) | x ∈ F}`) is a Steiner cut, using only the
black-box query decoders `stQuery` (for `ℓ`) and `trQuery` (for `bar_ell`). -/
noncomputable def algQuery (n : ℕ)
    (stQuery : List Bool → List Bool → Multiset (List Bool) → Bool)
    (trQuery : List Bool → Multiset (List Bool) → Bool)
    (mf : Multiset (List Bool)) : Bool := by
  classical
  -- Recover vertex IDs of `F`, `s`-`t` labels, `bar_ell` labels, and `K = F ∩ B`.
  let Fids : Finset (Fin n) := Finset.univ.filter fun v ↦
    ∃ lb ∈ mf, ∃ p1 p2 p3 p4 p5, unpackAlgLabel lb = some (p1, p2, p3, p4, p5) ∧
      (decodeEllStar p1).map Prod.fst = some v.val
  let Kids : Finset (Fin n) := Finset.univ.filter fun v ↦
    ∃ lb ∈ mf, ∃ p1 p2 p3 p4 rest, unpackAlgLabel lb = some (p1, p2, p3, p4, true :: rest) ∧
      (decodeEllStar p1).map Prod.fst = some v.val
  let Fst : Multiset (List Bool) := mf.filterMap fun lb ↦
    match unpackAlgLabel lb with
    | some (p1, _, _, _, _) => (decodeEllStar p1).map fun t ↦ t.2.1
    | none => none
  let Ftr : Multiset (List Bool) := mf.filterMap fun lb ↦
    match unpackAlgLabel lb with
    | some (p1, _, _, _, _) => (decodeEllStar p1).map fun t ↦ t.2.2
    | none => none
  -- Line 2 (`line:explicit`): check whether `K = F ∩ B` separates `U - F` using `ℓ̂(K)`.
  let line2 : Bool :=
    if Kids = ∅ then
      decide (∃ lb ∈ mf, ∃ p1 p2 p3 p4 p5,
        unpackAlgLabel lb = some (p1, p2, p3, p4, p5) ∧ subsetQuery n p4 Fids = true)
    else
      decide (∃ lb ∈ mf, ∃ p1 p2 p3 p4 rest entries entry ks subLb,
        unpackAlgLabel lb = some (p1, p2, p3, p4, true :: rest) ∧
        decodeBitList rest = some (entries, []) ∧
        entry ∈ entries ∧
        decodeSubsetEntry n entry = some (ks, subLb) ∧
        ks.toFinset = Kids.image Fin.val ∧
        subsetQuery n subLb Fids = true)
  if line2 then
    exact true
  else
    -- Lines 5–11 (`line:S`, `line:W`, `line:st-queries`): collect `W ⊆ S` and test connectivity.
    let inW (lSt lTr : List Bool) : Prop :=
      ∃ lb ∈ mf, ∃ bs ∈ storedEllStars lb, ∃ v : Fin n,
        v ∉ Fids ∧ decodeEllStar bs = some (v.val, lSt, lTr) ∧ trQuery lTr Ftr = true
    exact decide (∃ lSt₁ lTr₁, inW lSt₁ lTr₁ ∧ ∃ lSt₂ lTr₂, inW lSt₂ lTr₂ ∧
      stQuery lSt₁ lSt₂ Fst = false)

/-! ### Exact Semantics of `algQuery` on `F.val.map (algLabel ...)` -/

/-- Exact characterization of the `F`-recovered sets and multisets inside `algQuery`. -/
private theorem algQuery_iff_spec (G T : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel T.Adj] (U B : Finset (Fin n)) (f : ℕ)
    (st : STConnLabelingScheme G f) (tr : TerminalReachLabelingScheme G U f)
    (F : Finset (Fin n)) (hFne : F.Nonempty) (hFcard : F.card ≤ f) :
    let S : Set (Fin n) := {v | v ∉ F ∧ (v ∈ B ∨ ∃ x ∈ F,
      chooseTerminalAvoid G U B x = some v ∨ (x ∉ B ∧ (deleteVertsGraph T B).Adj x v))}
    let W : Set (Fin n) := {w ∈ S | ∃ u ∈ U, ReachableAvoid G F w u}
    algQuery n st.query tr.query (F.val.map (algLabel G T U B f st tr)) = true ↔
      Separates G (F ∩ B) (U \ F) ∨ ∃ w₁ ∈ W, ∃ w₂ ∈ W, ¬ ReachableAvoid G F w₁ w₂ := by
  classical
  set mf := F.val.map (algLabel G T U B f st tr)
  have hunpack : ∀ x : Fin n, ∃ p2 p3 p5,
      unpackAlgLabel (algLabel G T U B f st tr x) =
        some (ellStar n st tr x, p2, p3, subsetLabel G U ∅ f, p5) ∧
      (x ∈ B ↔ ∃ rest, p5 = true :: rest) := by
    intro x
    refine ⟨_, _, _, unpackAlgLabel_algLabel G T U B f st tr x, ?_⟩
    by_cases hx : x ∈ B <;> simp [hx]
  -- Step 1: `Fids = F`.
  have hFids : (Finset.univ.filter fun v : Fin n ↦
      ∃ lb ∈ mf, ∃ p1 p2 p3 p4 p5, unpackAlgLabel lb = some (p1, p2, p3, p4, p5) ∧
        (decodeEllStar p1).map Prod.fst = some v.val) = F := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mf, Multiset.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hxF, rfl⟩, p1, p2, p3, p4, p5, hup, hdec⟩
      obtain ⟨p2', p3', p5', hup', _⟩ := hunpack x
      rw [hup'] at hup
      cases hup
      rw [decodeEllStar_ellStar] at hdec
      simp only [Option.map_some, Option.some.injEq] at hdec
      exact Fin.ext hdec ▸ hxF
    · intro hvF
      obtain ⟨p2', p3', p5', hup', _⟩ := hunpack v
      refine ⟨algLabel G T U B f st tr v, ⟨v, hvF, rfl⟩,
        ellStar n st tr v, p2', p3', subsetLabel G U ∅ f, p5', hup', ?_⟩
      rw [decodeEllStar_ellStar]
      rfl
  -- Step 2: `Kids = F ∩ B`.
  have hKids : (Finset.univ.filter fun v : Fin n ↦
      ∃ lb ∈ mf, ∃ p1 p2 p3 p4 rest, unpackAlgLabel lb = some (p1, p2, p3, p4, true :: rest) ∧
        (decodeEllStar p1).map Prod.fst = some v.val) = F ∩ B := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, mf, Multiset.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hxF, rfl⟩, p1, p2, p3, p4, rest, hup, hdec⟩
      obtain ⟨p2', p3', p5', hup', hxB⟩ := hunpack x
      rw [hup'] at hup
      cases hup
      rw [decodeEllStar_ellStar] at hdec
      simp only [Option.map_some, Option.some.injEq] at hdec
      have hxv : x = v := Fin.ext hdec
      subst hxv
      exact ⟨hxF, hxB.mpr ⟨rest, rfl⟩⟩
    · rintro ⟨hvF, hvB⟩
      obtain ⟨p2', p3', p5', hup', hxB⟩ := hunpack v
      obtain ⟨rest, rfl⟩ := hxB.mp hvB
      refine ⟨algLabel G T U B f st tr v, ⟨v, hvF, rfl⟩,
        ellStar n st tr v, p2', p3', subsetLabel G U ∅ f, rest, hup', ?_⟩
      rw [decodeEllStar_ellStar]
      rfl
  -- Step 3: `Fst = F.val.map st.label` and `Ftr = F.val.map tr.label`.
  have hFst : (mf.filterMap fun lb ↦
      match unpackAlgLabel lb with
      | some (p1, _, _, _, _) => (decodeEllStar p1).map fun t ↦ t.2.1
      | none => none) = F.val.map st.label := by
    simp only [mf, Multiset.filterMap_map, Function.comp_def]
    have hfn : (fun x : Fin n ↦
        match unpackAlgLabel (algLabel G T U B f st tr x) with
        | some (p1, _, _, _, _) => (decodeEllStar p1).map fun t ↦ t.2.1
        | none => none) = fun x ↦ some (st.label x) := by
      funext x
      obtain ⟨p2', p3', p5', hup', _⟩ := hunpack x
      rw [hup']
      dsimp only
      rw [decodeEllStar_ellStar]
      rfl
    rw [hfn]
    exact (Multiset.filterMap_map st.label some F.val).symm.trans (Multiset.filterMap_some _)
  have hFtr : (mf.filterMap fun lb ↦
      match unpackAlgLabel lb with
      | some (p1, _, _, _, _) => (decodeEllStar p1).map fun t ↦ t.2.2
      | none => none) = F.val.map tr.label := by
    simp only [mf, Multiset.filterMap_map, Function.comp_def]
    have hfn : (fun x : Fin n ↦
        match unpackAlgLabel (algLabel G T U B f st tr x) with
        | some (p1, _, _, _, _) => (decodeEllStar p1).map fun t ↦ t.2.2
        | none => none) = fun x ↦ some (tr.label x) := by
      funext x
      obtain ⟨p2', p3', p5', hup', _⟩ := hunpack x
      rw [hup']
      dsimp only
      rw [decodeEllStar_ellStar]
      rfl
    rw [hfn]
    exact (Multiset.filterMap_map tr.label some F.val).symm.trans (Multiset.filterMap_some _)
  -- Step 4: `line2 = true ↔ Separates G (F ∩ B) (U \ F)`.
  have hline2 : (if F ∩ B = ∅ then
      decide (∃ lb ∈ mf, ∃ p1 p2 p3 p4 p5,
        unpackAlgLabel lb = some (p1, p2, p3, p4, p5) ∧ subsetQuery n p4 F = true)
    else
      decide (∃ lb ∈ mf, ∃ p1 p2 p3 p4 rest entries entry ks subLb,
        unpackAlgLabel lb = some (p1, p2, p3, p4, true :: rest) ∧
        decodeBitList rest = some (entries, []) ∧
        entry ∈ entries ∧
        decodeSubsetEntry n entry = some (ks, subLb) ∧
        ks.toFinset = (F ∩ B).image Fin.val ∧
        subsetQuery n subLb F = true)) = true ↔ Separates G (F ∩ B) (U \ F) := by
    split_ifs with hKB
    · rw [hKB, decide_eq_true_eq]
      constructor
      · rintro ⟨_, hlb, p1, p2, p3, p4, p5, hup, hq⟩
        rw [Multiset.mem_map] at hlb
        obtain ⟨x, _, rfl⟩ := hlb
        obtain ⟨_, _, _, hup', _⟩ := hunpack x
        rw [hup'] at hup
        cases hup
        exact (subsetQuery_subsetLabel_iff G U ∅ f F hFcard).mp hq
      · intro hsep
        obtain ⟨x, hxF⟩ := hFne
        obtain ⟨p2', p3', p5', hup', _⟩ := hunpack x
        refine ⟨algLabel G T U B f st tr x, Multiset.mem_map_of_mem _ hxF,
          ellStar n st tr x, p2', p3', subsetLabel G U ∅ f, p5', hup', ?_⟩
        exact (subsetQuery_subsetLabel_iff G U ∅ f F hFcard).mpr hsep
    · rw [decide_eq_true_eq]
      have hK_ne : (F ∩ B).Nonempty := Finset.nonempty_iff_ne_empty.mpr hKB
      constructor
      · rintro ⟨_, hlb, p1, p2, p3, p4, rest, entries, entry, ks, subLb,
          hup, hdec_rest, hentry, hdec_e, hks, hq⟩
        rw [Multiset.mem_map] at hlb
        obtain ⟨x, _, rfl⟩ := hlb
        rw [unpackAlgLabel_algLabel] at hup
        by_cases hxB : x ∈ B
        · simp only [hxB, ↓reduceIte] at hup
          cases hup
          have hdec := decodeBitList_encodeBitList_append
            (((B.powerset.filter fun K ↦ x ∈ K ∧ K.card ≤ f).toList).map
              fun K ↦ encodeSubsetEntry G U K f) []
          rw [List.append_nil] at hdec
          rw [hdec] at hdec_rest
          cases hdec_rest
          rw [List.mem_map] at hentry
          obtain ⟨K, _, rfl⟩ := hentry
          rw [decodeSubsetEntry_encodeSubsetEntry] at hdec_e
          cases hdec_e
          have hKeq : K = F ∩ B := by
            ext v
            have h1 : v.val ∈ (K.toList.map Fin.val).toFinset ↔
                v.val ∈ (F ∩ B).image Fin.val := by
              rw [hks]
            simpa [List.mem_toFinset, List.mem_map, Finset.mem_image, Fin.val_inj] using h1
          subst K
          exact (subsetQuery_subsetLabel_iff G U (F ∩ B) f F hFcard).mp hq
        · simp only [hxB, ↓reduceIte] at hup
          cases hup
      · intro hsep
        obtain ⟨x, hxKB⟩ := hK_ne
        obtain ⟨hxF, hxB⟩ := Finset.mem_inter.mp hxKB
        let Ks := (B.powerset.filter fun K ↦ x ∈ K ∧ K.card ≤ f).toList
        have hFB_mem : F ∩ B ∈ Ks := by
          simp only [Ks, Finset.mem_toList, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.inter_subset_right, hxKB,
            (Finset.card_le_card Finset.inter_subset_left).trans hFcard⟩
        have hup := unpackAlgLabel_algLabel G T U B f st tr x
        simp only [hxB, ↓reduceIte] at hup
        have hdec := decodeBitList_encodeBitList_append
          (Ks.map fun K ↦ encodeSubsetEntry G U K f) []
        rw [List.append_nil] at hdec
        refine ⟨algLabel G T U B f st tr x, Multiset.mem_map_of_mem _ hxF, _, _, _, _, _,
          Ks.map fun K ↦ encodeSubsetEntry G U K f, encodeSubsetEntry G U (F ∩ B) f,
          (F ∩ B).toList.map Fin.val, subsetLabel G U (F ∩ B) f, hup, hdec,
          List.mem_map.mpr ⟨F ∩ B, hFB_mem, rfl⟩,
          decodeSubsetEntry_encodeSubsetEntry G U (F ∩ B) f, ?_,
          (subsetQuery_subsetLabel_iff G U (F ∩ B) f F hFcard).mpr hsep⟩
        ext a
        simp [List.mem_toFinset, List.mem_map, Finset.mem_image]
  -- Step 5: characterize `storedEllStars (algLabel ... x)`.
  have hstored : ∀ x : Fin n, ∀ bs ∈ storedEllStars (algLabel G T U B f st tr x),
      ∃ v : Fin n, bs = ellStar n st tr v ∧
        (v = x ∨ chooseTerminalAvoid G U B x = some v ∨ v ∈ B ∨
          (x ∉ B ∧ (deleteVertsGraph T B).Adj x v)) := by
    intro x bs hbs
    unfold storedEllStars at hbs
    rw [unpackAlgLabel_algLabel] at hbs
    dsimp only at hbs
    have hdec3 := decodeBitList_encodeBitList_append (B.toList.map (ellStar n st tr)) []
    rw [List.append_nil] at hdec3
    rw [decodeOption_encodeOption, hdec3] at hbs
    simp only [List.mem_cons, List.mem_append] at hbs
    rcases hbs with rfl | ((h2 | h3) | h5)
    · exact ⟨x, rfl, Or.inl rfl⟩
    · cases hu : chooseTerminalAvoid G U B x with
      | none => simp [hu] at h2
      | some u =>
        simp only [hu, Option.map_some, List.mem_singleton] at h2
        exact ⟨u, h2, Or.inr (Or.inl rfl)⟩
    · rw [List.mem_map] at h3
      obtain ⟨b, hb, rfl⟩ := h3
      exact ⟨b, rfl, Or.inr (Or.inr (Or.inl (Finset.mem_toList.mp hb)))⟩
    · split_ifs at h5 with hxB
      · simp at h5
      · have hdec5 := decodeBitList_encodeBitList_append
          (((deleteVertsGraph T B).neighborFinset x).toList.map (ellStar n st tr)) []
        rw [List.append_nil] at hdec5
        dsimp only at h5
        rw [hdec5] at h5
        dsimp only at h5
        rw [List.mem_map] at h5
        obtain ⟨y, hy, rfl⟩ := h5
        exact ⟨y, rfl, Or.inr (Or.inr (Or.inr
          ⟨hxB, ((deleteVertsGraph T B).mem_neighborFinset x y).mp (Finset.mem_toList.mp hy)⟩))⟩
  have hstored_mem : ∀ x : Fin n, ∀ v : Fin n,
      (chooseTerminalAvoid G U B x = some v ∨ v ∈ B ∨
        (x ∉ B ∧ (deleteVertsGraph T B).Adj x v)) →
      ellStar n st tr v ∈ storedEllStars (algLabel G T U B f st tr x) := by
    intro x v hv
    unfold storedEllStars
    rw [unpackAlgLabel_algLabel]
    dsimp only
    have hdec3 := decodeBitList_encodeBitList_append (B.toList.map (ellStar n st tr)) []
    rw [List.append_nil] at hdec3
    rw [decodeOption_encodeOption, hdec3]
    simp only [List.mem_cons, List.mem_append]
    right
    rcases hv with hu | hvB | ⟨hxB, hadj⟩
    · left; left
      simp [hu]
    · left; right
      exact List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hvB, rfl⟩
    · right
      simp only [hxB, ↓reduceIte]
      have hdec5 := decodeBitList_encodeBitList_append
        (((deleteVertsGraph T B).neighborFinset x).toList.map (ellStar n st tr)) []
      rw [List.append_nil] at hdec5
      rw [hdec5]
      exact List.mem_map.mpr ⟨v,
        Finset.mem_toList.mpr (((deleteVertsGraph T B).mem_neighborFinset x v).mpr hadj), rfl⟩
  -- Step 6: characterize `inW`.
  let S : Set (Fin n) := {v | v ∉ F ∧ (v ∈ B ∨ ∃ x ∈ F,
    chooseTerminalAvoid G U B x = some v ∨ (x ∉ B ∧ (deleteVertsGraph T B).Adj x v))}
  let W : Set (Fin n) := {w ∈ S | ∃ u ∈ U, ReachableAvoid G F w u}
  have hinW_iff : ∀ lSt lTr : List Bool,
      (∃ lb ∈ mf, ∃ bs ∈ storedEllStars lb, ∃ v : Fin n,
        v ∉ F ∧ decodeEllStar bs = some (v.val, lSt, lTr) ∧
          tr.query lTr (F.val.map tr.label) = true) ↔
      ∃ w ∈ W, lSt = st.label w ∧ lTr = tr.label w := by
    intro lSt lTr
    constructor
    · rintro ⟨_, hlb, bs, hbs, v, hvF, hdec, htrq⟩
      rw [Multiset.mem_map] at hlb
      obtain ⟨x, hxF, rfl⟩ := hlb
      obtain ⟨w, rfl, hw_src⟩ := hstored x bs hbs
      rw [decodeEllStar_ellStar] at hdec
      simp only [Option.some.injEq, Prod.mk.injEq] at hdec
      obtain ⟨hvw, rfl, rfl⟩ := hdec
      have hweq : w = v := Fin.ext hvw
      subst hweq
      have hwS : w ∈ S := by
        refine ⟨hvF, ?_⟩
        rcases hw_src with rfl | h1 | h2 | h3
        · exact (hvF hxF).elim
        · exact Or.inr ⟨x, hxF, Or.inl h1⟩
        · exact Or.inl h2
        · exact Or.inr ⟨x, hxF, Or.inr h3⟩
      have hwU : ∃ u ∈ U, ReachableAvoid G F w u :=
        (tr.correct F hFcard w hvF).mp htrq
      exact ⟨w, ⟨hwS, hwU⟩, rfl, rfl⟩
    · rintro ⟨w, ⟨⟨hwF, hwS⟩, hwU⟩, rfl, rfl⟩
      have htrq : tr.query (tr.label w) (F.val.map tr.label) = true :=
        (tr.correct F hFcard w hwF).mpr hwU
      rcases hwS with hwB | ⟨x, hxF, hsrc⟩
      · obtain ⟨x₀, hx₀F⟩ := hFne
        refine ⟨algLabel G T U B f st tr x₀, Multiset.mem_map_of_mem _ hx₀F,
          ellStar n st tr w, hstored_mem x₀ w (Or.inr (Or.inl hwB)), w, hwF,
          decodeEllStar_ellStar st tr w, htrq⟩
      · refine ⟨algLabel G T U B f st tr x, Multiset.mem_map_of_mem _ hxF,
          ellStar n st tr w, hstored_mem x w (hsrc.elim Or.inl (fun h ↦ Or.inr (Or.inr h))),
          w, hwF, decodeEllStar_ellStar st tr w, htrq⟩
  -- Combine line 2 and lines 5–11.
  unfold algQuery
  dsimp only
  change (if (if _ then _ else _) = true then true else decide _) = true ↔ _
  rw [hFids, hKids, hFst, hFtr]
  by_cases h2 : Separates G (F ∩ B) (U \ F)
  · have h2t := hline2.mpr h2
    rw [h2t]
    simp [h2]
  · have h2f : (if F ∩ B = ∅ then
        decide (∃ lb ∈ mf, ∃ p1 p2 p3 p4 p5,
          unpackAlgLabel lb = some (p1, p2, p3, p4, p5) ∧ subsetQuery n p4 F = true)
      else
        decide (∃ lb ∈ mf, ∃ p1 p2 p3 p4 rest entries entry ks subLb,
          unpackAlgLabel lb = some (p1, p2, p3, p4, true :: rest) ∧
          decodeBitList rest = some (entries, []) ∧
          entry ∈ entries ∧
          decodeSubsetEntry n entry = some (ks, subLb) ∧
          ks.toFinset = (F ∩ B).image Fin.val ∧
          subsetQuery n subLb F = true)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ h2 (hline2.mp ht)
    rw [h2f]
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, h2, false_or]
    constructor
    · rintro ⟨lSt₁, lTr₁, h1, lSt₂, lTr₂, h2', hstf⟩
      obtain ⟨w₁, hw₁, rfl, rfl⟩ := (hinW_iff lSt₁ lTr₁).mp h1
      obtain ⟨w₂, hw₂, rfl, rfl⟩ := (hinW_iff lSt₂ lTr₂).mp h2'
      refine ⟨w₁, hw₁, w₂, hw₂, ?_⟩
      intro hr
      have hst_t := (st.correct F hFcard w₁ w₂ hw₁.1.1 hw₂.1.1).mpr hr
      rw [hst_t] at hstf
      exact Bool.noConfusion hstf
    · rintro ⟨w₁, hw₁, w₂, hw₂, hnr⟩
      refine ⟨st.label w₁, tr.label w₁, (hinW_iff _ _).mpr ⟨w₁, hw₁, rfl, rfl⟩,
        st.label w₂, tr.label w₂, (hinW_iff _ _).mpr ⟨w₂, hw₂, rfl, rfl⟩, ?_⟩
      exact Bool.eq_false_iff.mpr fun ht ↦
        hnr ((st.correct F hFcard w₁ w₂ hw₁.1.1 hw₂.1.1).mp ht)

/-! ### Claims `claim:soudness`, `claim:completness`, and `claim:label-legnth` -/

/-- Claim `claim:soudness` (`main.tex:583-594`): if `algQuery` returns `true` (`YES`), then `F`
is a `U`-Steiner cut in `G`. -/
theorem claim_soundness (G T : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel T.Adj]
    (U B : Finset (Fin n)) (f : ℕ)
    (st : STConnLabelingScheme G f) (tr : TerminalReachLabelingScheme G U f)
    (F : Finset (Fin n)) (hFne : F.Nonempty) (hFcard : F.card ≤ f)
    (hyes : algQuery n st.query tr.query (F.val.map (algLabel G T U B f st tr)) = true) :
    IsSteinerCut G U F := by
  have hspec := (algQuery_iff_spec G T U B f st tr F hFne hFcard).mp hyes
  rw [isSteinerCut_iff, separates_iff]
  rcases hspec with hsep | ⟨w₁, hw₁, w₂, hw₂, hnr⟩
  · rw [separates_iff] at hsep
    obtain ⟨u₁, hu₁, _, u₂, hu₂, _, hnr⟩ := hsep
    obtain ⟨hu₁U, hu₁F⟩ := Finset.mem_sdiff.mp hu₁
    obtain ⟨hu₂U, hu₂F⟩ := Finset.mem_sdiff.mp hu₂
    refine ⟨u₁, hu₁U, hu₁F, u₂, hu₂U, hu₂F, fun hr ↦ ?_⟩
    exact hnr (hr.anti_faults Finset.inter_subset_left)
  · obtain ⟨u₁, hu₁U, hwu₁⟩ := hw₁.2
    obtain ⟨u₂, hu₂U, hwu₂⟩ := hw₂.2
    refine ⟨u₁, hu₁U, hwu₁.not_mem_right, u₂, hu₂U, hwu₂.not_mem_right, fun hr ↦ ?_⟩
    exact hnr ((hwu₁.trans hr).trans hwu₂.symm)

/-- Helper for `claim_completeness`: any walk starting inside a set `C` and ending outside `C`
contains an edge crossing from `C` to `V \ C`. -/
private theorem exists_crossing_edge {G : SimpleGraph (Fin n)} {C : Set (Fin n)} {u v : Fin n}
    (p : G.Walk u v) (hu : u ∈ C) (hv : v ∉ C) :
    ∃ a ∈ C, ∃ b ∉ C, G.Adj a b ∧ a ∈ p.support ∧ b ∈ p.support := by
  classical
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab rest ih =>
    by_cases hb : b ∈ C
    · obtain ⟨x, hxC, y, hyC, hxy, hx, hy⟩ := ih hb hv
      exact ⟨x, hxC, y, hyC, hxy, by simp [hx], by simp [hy]⟩
    · exact ⟨a, hu, b, hb, hab, by simp, by simp⟩

/-- Helper for `claim_completeness`: if a walk `p : T.Walk u v` avoids `B`, starts at `u ∉ F`,
and visits some vertex of `F`, then it contains an edge `w ~ x'` with `w ∉ B`, `x' ∈ F \ B`,
`T.Adj w x'`, and `ReachableAvoid T F u w`. -/
private theorem exists_first_fault_edge {T : SimpleGraph (Fin n)} {F B : Finset (Fin n)}
    {u v : Fin n} (p : T.Walk u v) (hu : u ∉ F) (hpB : ∀ z ∈ p.support, z ∉ B)
    (hhit : ∃ z ∈ p.support, z ∈ F) :
    ∃ w x' : Fin n, ReachableAvoid T F u w ∧ x' ∈ F ∧ x' ∉ B ∧ w ∉ B ∧ T.Adj w x' := by
  classical
  induction p with
  | @nil a =>
    obtain ⟨z, hz, hzF⟩ := hhit
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact (hu (hz ▸ hzF)).elim
  | @cons a b c hab rest ih =>
    have haB : a ∉ B := hpB a (by simp)
    have hbB : b ∉ B := hpB b (by simp)
    by_cases hbF : b ∈ F
    · exact ⟨a, b, ReachableAvoid.refl hu, hbF, hbB, haB, hab⟩
    · have hhit_rest : ∃ z ∈ rest.support, z ∈ F := by
        obtain ⟨z, hz, hzF⟩ := hhit
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hzr
        · exact (hu hzF).elim
        · exact ⟨z, hzr, hzF⟩
      obtain ⟨w, x', hbw, hx'F, hx'B, hwB, hwx'⟩ :=
        ih hbF (fun z hz ↦ hpB z (by simp [hz])) hhit_rest
      exact ⟨w, x', (ReachableAvoid.of_adj hab hu hbF).trans hbw, hx'F, hx'B, hwB, hwx'⟩

/-- Claim `claim:completness` (`main.tex:598-675`): if `(T, B)` is a Duan–Pettie decomposition
(`IsSteinerForestAvoid G U B T`) and `F` is a nonempty `U`-Steiner cut with `|F| ≤ f`, then
`algQuery` returns `true` (`YES`). -/
theorem claim_completeness (G T : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel T.Adj]
    (U B : Finset (Fin n)) (f : ℕ)
    (hsfB : IsSteinerForestAvoid G U B T)
    (st : STConnLabelingScheme G f) (tr : TerminalReachLabelingScheme G U f)
    (F : Finset (Fin n)) (hFne : F.Nonempty) (hFcard : F.card ≤ f)
    (hcut : IsSteinerCut G U F) :
    algQuery n st.query tr.query (F.val.map (algLabel G T U B f st tr)) = true := by
  classical
  have hiff := algQuery_iff_spec G T U B f st tr F hFne hFcard
  dsimp only at hiff
  rw [hiff]
  -- If `(F ∩ B)` already separates `U \ F`, line 2 returns YES.
  by_cases hP1 : Separates G (F ∩ B) (U \ F)
  · exact Or.inl hP1
  -- Otherwise Property (P1) holds: `F ∩ B` does not separate `U \ F`.
  right
  rw [isSteinerCut_iff, separates_iff] at hcut
  obtain ⟨u, huU, huF, u', hu'U, hu'F, hnr_uu'⟩ := hcut
  obtain ⟨hTG, _, hTavoid⟩ := isSteinerForestAvoid_iff.mp hsfB
  -- Core claim: for any terminal `u₀ ∈ U \ F` separated from some `u₁ ∈ U \ F` in `G - F`,
  -- there exists `w ∈ W` reachable from `u₀` in `G - F`.
  have hexists_w : ∀ u₀ ∈ U, u₀ ∉ F → (∃ u₁ ∈ U, u₁ ∉ F ∧ ¬ ReachableAvoid G F u₀ u₁) →
      ∃ w, (w ∉ F ∧ (w ∈ B ∨ ∃ x ∈ F,
        chooseTerminalAvoid G U B x = some w ∨ (x ∉ B ∧ (deleteVertsGraph T B).Adj x w))) ∧
        (∃ t ∈ U, ReachableAvoid G F w t) ∧ ReachableAvoid G F u₀ w := by
    intro u₀ hu₀U hu₀F ⟨u₁, hu₁U, hu₁F, hnr₀₁⟩
    let Cu : Set (Fin n) := {v | ReachableAvoid G F u₀ v}
    -- Case 1: `Cu ∩ B ≠ ∅`.
    by_cases hCB : ∃ b ∈ B, b ∈ Cu
    · obtain ⟨b, hbB, hbu₀⟩ := hCB
      exact ⟨b, ⟨hbu₀.not_mem_right, Or.inl hbB⟩, ⟨u₀, hu₀U, hbu₀.symm⟩, hbu₀⟩
    -- Otherwise Property (P2) holds: `Cu` is disjoint from `B`.
    push Not at hCB
    let NCu : Finset (Fin n) := Finset.univ.filter fun x ↦ x ∉ Cu ∧ ∃ v ∈ Cu, G.Adj v x
    have hNCu_sub_F : NCu ⊆ F := by
      intro x hx
      obtain ⟨hxnotC, v, hvC, hvx⟩ := (Finset.mem_filter.mp hx).2
      by_contra hxF
      exact hxnotC (hvC.trans (ReachableAvoid.of_adj hvx hvC.not_mem_right hxF))
    have hNCu_sep : Separates G NCu (U \ F) := by
      rw [separates_iff]
      have hu₀_not_N : u₀ ∉ NCu := fun h ↦ hFne.elim fun _ _ ↦ hu₀F (hNCu_sub_F h)
      have hu₁_not_N : u₁ ∉ NCu := fun h ↦ hu₁F (hNCu_sub_F h)
      refine ⟨u₀, Finset.mem_sdiff.mpr ⟨hu₀U, hu₀F⟩, hu₀_not_N,
        u₁, Finset.mem_sdiff.mpr ⟨hu₁U, hu₁F⟩, hu₁_not_N, fun hr ↦ ?_⟩
      obtain ⟨p, hpN⟩ := reachableAvoid_iff.mp hr
      have hu₀C : u₀ ∈ Cu := ReachableAvoid.refl hu₀F
      have hu₁C : u₁ ∉ Cu := hnr₀₁
      obtain ⟨a, haC, b, hbC, hab, _, hbp⟩ := exists_crossing_edge p hu₀C hu₁C
      have hbN : b ∈ NCu := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbC, a, haC, hab⟩
      exact hpN b hbp hbN
    -- By (P1), `NCu` cannot be a subset of `F ∩ B`, so pick `x ∈ NCu ∩ (F \ B)`.
    have hnot_sub : ¬ (NCu ⊆ F ∩ B) := by
      intro hsub
      apply hP1
      rw [separates_iff] at hNCu_sep ⊢
      obtain ⟨a, ha, _, b, hb, _, hnrab⟩ := hNCu_sep
      have haF : a ∉ F := (Finset.mem_sdiff.mp ha).2
      have hbF : b ∉ F := (Finset.mem_sdiff.mp hb).2
      refine ⟨a, ha, fun h ↦ haF (Finset.mem_inter.mp h).1,
        b, hb, fun h ↦ hbF (Finset.mem_inter.mp h).1, fun hr ↦ hnrab (hr.anti_faults hsub)⟩
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨x, hxN, hx_not_FB⟩ := hnot_sub
    have hxF : x ∈ F := hNCu_sub_F hxN
    have hxB : x ∉ B := fun h ↦ hx_not_FB (Finset.mem_inter.mpr ⟨hxF, h⟩)
    obtain ⟨_, v, hvC, hvx⟩ := (Finset.mem_filter.mp hxN).2
    -- Every vertex in `Cu` avoids `B`, so `u₀` reaches `v` and hence `x` avoiding `B`.
    have hu₀v_B : ReachableAvoid G B u₀ v := by
      obtain ⟨p, hpF⟩ := reachableAvoid_iff.mp hvC
      refine reachableAvoid_iff.mpr ⟨p, fun z hz hzB ↦ ?_⟩
      have hzC : z ∈ Cu := by
        let p₁ := p.takeUntil z hz
        exact reachableAvoid_iff.mpr ⟨p₁, fun y hy ↦
          hpF y (Walk.support_takeUntil_subset_support p hz hy)⟩
      exact hCB z hzB hzC
    have hu₀x_B : ReachableAvoid G B u₀ x :=
      hu₀v_B.trans (ReachableAvoid.of_adj hvx hu₀v_B.not_mem_right hxB)
    -- Therefore `chooseTerminalAvoid G U B x = some ux` for some `ux ∈ U` reachable in `G - B`.
    obtain ⟨ux, hux_eq, huxU, hxux_B⟩ := chooseTerminalAvoid_isSome ⟨u₀, hu₀U, hu₀x_B.symm⟩
    have hu₀ux_GB : ReachableAvoid G B u₀ ux := hu₀x_B.trans hxux_B
    have hu₀ux_TB : ReachableAvoid T B u₀ ux :=
      hTavoid u₀ hu₀U hu₀x_B.not_mem_left ux huxU hxux_B.not_mem_right hu₀ux_GB
    obtain ⟨p, hpB⟩ := reachableAvoid_iff.mp hu₀ux_TB
    by_cases hhit : ∃ z ∈ p.support, z ∈ F
    · -- Subcase B: the `(T - B)`-path from `u₀` to `ux` hits `F`; take the first edge `w ~ x'`.
      obtain ⟨w, x', hu₀w_TF, hx'F, hx'B, hwB, hwx'⟩ := exists_first_fault_edge p hu₀F hpB hhit
      have hu₀w_GF : ReachableAvoid G F u₀ w := hu₀w_TF.mono_graph hTG
      have hx'w_TB : (deleteVertsGraph T B).Adj x' w :=
        (deleteVertsGraph_adj T B x' w).mpr ⟨hx'B, hwB, hwx'.symm⟩
      exact ⟨w, ⟨hu₀w_GF.not_mem_right, Or.inr ⟨x', hx'F, Or.inr ⟨hx'B, hx'w_TB⟩⟩⟩,
        ⟨u₀, hu₀U, hu₀w_GF.symm⟩, hu₀w_GF⟩
    · -- Subcase A: the `(T - B)`-path avoids `F`, so `ux ∈ Cu ∩ S`.
      push Not at hhit
      have hu₀ux_GF : ReachableAvoid G F u₀ ux :=
        (reachableAvoid_iff.mpr ⟨p, hhit⟩).mono_graph hTG
      exact ⟨ux, ⟨hu₀ux_GF.not_mem_right, Or.inr ⟨x, hxF, Or.inl hux_eq⟩⟩,
        ⟨u₀, hu₀U, hu₀ux_GF.symm⟩, hu₀ux_GF⟩
  obtain ⟨w, hwS, hwU, huw⟩ := hexists_w u huU huF ⟨u', hu'U, hu'F, hnr_uu'⟩
  obtain ⟨w', hw'S, hw'U, hu'w'⟩ :=
    hexists_w u' hu'U hu'F ⟨u, huU, huF, fun hr ↦ hnr_uu' hr.symm⟩
  refine ⟨w, ⟨hwS, hwU⟩, w', ⟨hw'S, hw'U⟩, fun hr ↦ ?_⟩
  exact hnr_uu' ((huw.trans hr).trans hu'w'.symm)

/-! ### Exact Label Length Bound (`claim:label-legnth`) and Main Theorems (`thm:main`) -/

/-- Exact maximum bit length of `algLabel` for `r ≥ 3`, `B`, `f ≥ 2`. -/
def mainLabelBound (n r b f Mst Mtr : ℕ) : ℕ :=
  let Mstar := ellStarMaxLen n Mst Mtr
  let Msub := 5 + 2 * Nat.log 2 (3 * f) + 3 * f * (Nat.log 2 n + 6)
  let Mentry := subsetEntryMaxLen n f
  let kMax := ∑ j ∈ Finset.range f, b.choose j
  let p3Bound := 2 * Nat.log 2 b + 3 + b * (Mstar + 2 * Nat.log 2 Mstar + 3)
  let p5Low := 1 + 2 * Nat.log 2 r + 3 + r * (Mstar + 2 * Nat.log 2 Mstar + 3)
  let p5High := 1 + 2 * Nat.log 2 kMax + 3 + kMax * (Mentry + 2 * Nat.log 2 Mentry + 3)
  let Pmax := max (Mstar + 1) (max p3Bound (max Msub (max p5Low p5High)))
  2 * Nat.log 2 5 + 3 + 5 * (Pmax + 2 * Nat.log 2 Pmax + 3)

/-- Every label produced by `algLabel` has length at most `mainLabelBound`. -/
theorem length_algLabel_le (G T : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel T.Adj]
    (U B : Finset (Fin n)) (r f : ℕ)
    (hdeg : ∀ v, (deleteVertsGraph T B).degree v ≤ r)
    (st : STConnLabelingScheme G f) (tr : TerminalReachLabelingScheme G U f) (x : Fin n) :
    (algLabel G T U B f st tr x).length ≤
      mainLabelBound n r B.card f st.maxLen tr.maxLen := by
  classical
  set Mstar := ellStarMaxLen n st.maxLen tr.maxLen
  set Msub := 5 + 2 * Nat.log 2 (3 * f) + 3 * f * (Nat.log 2 n + 6)
  set Mentry := subsetEntryMaxLen n f
  set kMax := ∑ j ∈ Finset.range f, B.card.choose j
  set p3Bound := 2 * Nat.log 2 B.card + 3 + B.card * (Mstar + 2 * Nat.log 2 Mstar + 3)
  set p5Low := 1 + 2 * Nat.log 2 r + 3 + r * (Mstar + 2 * Nat.log 2 Mstar + 3)
  set p5High := 1 + 2 * Nat.log 2 kMax + 3 + kMax * (Mentry + 2 * Nat.log 2 Mentry + 3)
  set Pmax := max (Mstar + 1) (max p3Bound (max Msub (max p5Low p5High)))
  let p1 := ellStar n st tr x
  let p2 := encodeOption ((chooseTerminalAvoid G U B x).map (ellStar n st tr))
  let p3 := encodeBitList (B.toList.map (ellStar n st tr))
  let p4 := subsetLabel G U ∅ f
  let p5 :=
    if x ∈ B then
      let Ks := (B.powerset.filter fun K ↦ x ∈ K ∧ K.card ≤ f).toList
      true :: encodeBitList (Ks.map fun K ↦ encodeSubsetEntry G U K f)
    else
      false :: encodeBitList (((deleteVertsGraph T B).neighborFinset x).toList.map
        (ellStar n st tr))
  have hp1 : p1.length ≤ Pmax := by
    have h : p1.length ≤ Mstar := length_ellStar_le st tr x
    exact h.trans ((Nat.le_succ Mstar).trans (le_max_left _ _))
  have hp2 : p2.length ≤ Pmax := by
    have h : p2.length ≤ Mstar + 1 :=
      length_encodeOption_le ((chooseTerminalAvoid G U B x).map (ellStar n st tr)) Mstar
        (fun bs hbs ↦ by
          cases hopt : chooseTerminalAvoid G U B x with
          | none => simp [hopt] at hbs
          | some u =>
            simp only [hopt, Option.map_some, Option.some.injEq] at hbs
            subst hbs
            exact length_ellStar_le st tr u)
    exact h.trans (le_max_left _ _)
  have hp3 : p3.length ≤ Pmax := by
    have h := length_encodeBitList_le (B.toList.map (ellStar n st tr)) Mstar (fun bs hbs ↦ by
      rw [List.mem_map] at hbs
      obtain ⟨b, _, rfl⟩ := hbs
      exact length_ellStar_le st tr b)
    have hlen : (B.toList.map (ellStar n st tr)).length = B.card := by simp
    rw [hlen] at h
    exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hp4 : p4.length ≤ Pmax := by
    have h : p4.length ≤ Msub := length_subsetLabel_le G U ∅ f
    exact h.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hp5 : p5.length ≤ Pmax := by
    dsimp only [p5]
    split_ifs with hxB
    · -- High-degree case `x ∈ B`: count `{K ⊆ B | x ∈ K ∧ K.card ≤ f} ≤ ∑_{j < f} C(|B|, j)`.
      set KsFin := B.powerset.filter fun K ↦ x ∈ K ∧ K.card ≤ f
      have hKs_card : KsFin.card ≤ kMax := by
        have hsub_u : KsFin ⊆ (Finset.range f).biUnion fun j ↦
            (B.powersetCard j).image (insert x) := by
          intro K hK
          obtain ⟨hKB, hxK, hKcard⟩ := Finset.mem_filter.mp hK
          rw [Finset.mem_powerset] at hKB
          rw [Finset.mem_biUnion]
          refine ⟨(K.erase x).card, Finset.mem_range.mpr ?_, ?_⟩
          · have hpos : 0 < K.card := Finset.card_pos.mpr ⟨x, hxK⟩
            have her := Finset.card_erase_of_mem hxK
            omega
          · rw [Finset.mem_image]
            refine ⟨K.erase x, Finset.mem_powersetCard.mpr ⟨?_, rfl⟩, Finset.insert_erase hxK⟩
            exact (Finset.erase_subset x K).trans hKB
        calc KsFin.card
            ≤ ((Finset.range f).biUnion fun j ↦ (B.powersetCard j).image (insert x)).card :=
                Finset.card_le_card hsub_u
          _ ≤ ∑ j ∈ Finset.range f, ((B.powersetCard j).image (insert x)).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ j ∈ Finset.range f, (B.powersetCard j).card :=
                Finset.sum_le_sum fun j _ ↦ Finset.card_image_le
          _ = kMax := by
                simp [kMax, Finset.card_powersetCard]
      have hlen : (KsFin.toList.map fun K ↦ encodeSubsetEntry G U K f).length = KsFin.card := by
        simp
      have hbl := length_encodeBitList_le
        (KsFin.toList.map fun K ↦ encodeSubsetEntry G U K f) Mentry (fun bs hbs ↦ by
          rw [List.mem_map] at hbs
          obtain ⟨K, hK, rfl⟩ := hbs
          have hKf : K.card ≤ f := (Finset.mem_filter.mp (Finset.mem_toList.mp hK)).2.2
          exact length_encodeSubsetEntry_le G U K f hKf)
      rw [hlen] at hbl
      have hlogK : Nat.log 2 KsFin.card ≤ Nat.log 2 kMax := Nat.log_mono_right hKs_card
      have hmulK : KsFin.card * (Mentry + 2 * Nat.log 2 Mentry + 3) ≤
          kMax * (Mentry + 2 * Nat.log 2 Mentry + 3) :=
        Nat.mul_le_mul_right _ hKs_card
      simp only [List.length_cons]
      omega
    · -- Low-degree case `x ∉ B`: at most `r` neighbors in `T - B`.
      have hbl := length_encodeBitList_le
        (((deleteVertsGraph T B).neighborFinset x).toList.map (ellStar n st tr)) Mstar
        (fun bs hbs ↦ by
          rw [List.mem_map] at hbs
          obtain ⟨y, _, rfl⟩ := hbs
          exact length_ellStar_le st tr y)
      have hlen : (((deleteVertsGraph T B).neighborFinset x).toList.map
          (ellStar n st tr)).length = (deleteVertsGraph T B).degree x := by
        simp [SimpleGraph.card_neighborFinset_eq_degree]
      rw [hlen] at hbl
      have hdx : (deleteVertsGraph T B).degree x ≤ r := hdeg x
      have hlogd : Nat.log 2 ((deleteVertsGraph T B).degree x) ≤ Nat.log 2 r :=
        Nat.log_mono_right hdx
      have hmuld : (deleteVertsGraph T B).degree x * (Mstar + 2 * Nat.log 2 Mstar + 3) ≤
          r * (Mstar + 2 * Nat.log 2 Mstar + 3) :=
        Nat.mul_le_mul_right _ hdx
      simp only [List.length_cons]
      omega
  have houter := length_encodeBitList_le [p1, p2, p3, p4, p5] Pmax (fun bs hbs ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbs
    rcases hbs with rfl | rfl | rfl | rfl | rfl
    · exact hp1
    · exact hp2
    · exact hp3
    · exact hp4
    · exact hp5)
  change (encodeBitList [p1, p2, p3, p4, p5]).length ≤
    2 * Nat.log 2 5 + 3 + 5 * (Pmax + 2 * Nat.log 2 Pmax + 3)
  simpa using houter

/-- Claim `claim:label-legnth` (`main.tex:504-531`): for `f ≥ 2`, `|U| ≥ 1`, and threshold
`r = ⌈|U|^{1-1/f}⌉ + 2`, the Duan–Pettie decomposition `(T, B)` yields `mainLabelBound` bounded by
`O(|U|^{1 - 1/f} · (st.maxLen + stAux.maxLen + f log n))` bits. -/
theorem claim_label_length {n f uCard b : ℕ} (hf : 2 ≤ f) (hu : 1 ≤ uCard)
    (Mst Mtr : ℕ)
    (hb : (b : ℝ) < (uCard : ℝ) / ((Nat.ceil ((uCard : ℝ) ^ (1 - 1 / (f : ℝ))) : ℝ))) :
    let r := Nat.ceil ((uCard : ℝ) ^ (1 - 1 / (f : ℝ))) + 2
    let W := Mst + Mtr + f * (Nat.log 2 n + 1) + 1
    (mainLabelBound n r b f Mst Mtr : ℝ) ≤
      25000 * (uCard : ℝ) ^ (1 - 1 / (f : ℝ)) * (W : ℝ) := by
  intro r W
  have hu_pos : (0 : ℝ) < (uCard : ℝ) := by exact_mod_cast (by omega : 0 < uCard)
  have hu_ge1 : (1 : ℝ) ≤ (uCard : ℝ) := by exact_mod_cast hu
  have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
  have hexp_nonneg : (0 : ℝ) ≤ 1 - 1 / (f : ℝ) := by
    have : (1 : ℝ) / (f : ℝ) ≤ 1 := by
      rw [div_le_one hf_pos]
      exact_mod_cast (by omega : 1 ≤ f)
    linarith
  set E : ℝ := (uCard : ℝ) ^ (1 - 1 / (f : ℝ))
  have hE_ge1 : (1 : ℝ) ≤ E := Real.one_le_rpow hu_ge1 hexp_nonneg
  have hE_pos : (0 : ℝ) < E := by linarith
  have hceil_ge : E ≤ (Nat.ceil E : ℝ) := Nat.le_ceil E
  have hceil_lt : (Nat.ceil E : ℝ) < E + 1 := Nat.ceil_lt_add_one (le_of_lt hE_pos)
  have hr_le : (r : ℝ) ≤ 4 * E := by
    have : (r : ℝ) = (Nat.ceil E : ℝ) + 2 := by simp [r, E]
    linarith
  -- Show `(b : ℝ) ≤ uCard ^ (1 / f) ≤ E`.
  have hb_rpow : (b : ℝ) ≤ (uCard : ℝ) ^ (1 / (f : ℝ)) := by
    have h1 : (uCard : ℝ) / (Nat.ceil E : ℝ) ≤ (uCard : ℝ) / E :=
      div_le_div_of_nonneg_left (le_of_lt hu_pos) hE_pos hceil_ge
    have h2 : (uCard : ℝ) / E = (uCard : ℝ) ^ (1 / (f : ℝ)) := by
      simp only [E]
      rw [Real.rpow_sub hu_pos, Real.rpow_one, div_div_eq_mul_div,
        mul_div_cancel_left₀ _ (ne_of_gt hu_pos)]
    linarith
  have hb_le_E : (b : ℝ) ≤ E := by
    have hexp_le : (1 : ℝ) / (f : ℝ) ≤ 1 - 1 / (f : ℝ) := by
      have hf2 : (2 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
      have hdiv : (2 : ℝ) / (f : ℝ) ≤ 1 := (div_le_one hf_pos).mpr hf2
      have h2f : (2 : ℝ) / (f : ℝ) = 1 / (f : ℝ) + 1 / (f : ℝ) := by ring
      linarith
    exact hb_rpow.trans (Real.rpow_le_rpow_of_exponent_le hu_ge1 hexp_le)
  -- Combinatorial sum bound `kMax ≤ 3 * E`.
  set kMax := ∑ j ∈ Finset.range f, b.choose j
  have hkMax_le : (kMax : ℝ) ≤ 3 * E := by
    have h := sum_choose_le_three_mul_rpow hf hu hb_rpow
    simpa [kMax, E] using h
  -- Bound `Mstar`, `Msub`, `Mentry` by linear multiples of `W`.
  set Mstar := ellStarMaxLen n Mst Mtr
  set Msub := 5 + 2 * Nat.log 2 (3 * f) + 3 * f * (Nat.log 2 n + 6)
  set Mentry := subsetEntryMaxLen n f
  have hbw : bitWidth n = Nat.log 2 n + 1 := bitWidth_eq n
  have hMstar_le : Mstar ≤ 10 * W := by
    have h1 : Nat.log 2 (bitWidth n) ≤ bitWidth n := log_two_le_self _
    have h2 : Nat.log 2 Mst ≤ Mst := log_two_le_self _
    have h3 : bitWidth n ≤ f * (Nat.log 2 n + 1) := by
      rw [hbw]
      exact Nat.le_mul_of_pos_left _ (by omega)
    unfold Mstar ellStarMaxLen
    omega
  have hMsub_le : Msub ≤ 30 * W := by
    have h1 : Nat.log 2 (3 * f) ≤ 3 * f := log_two_le_self _
    have h2 : f ≤ f * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_right f (by omega)
    have h3 : 3 * f * (Nat.log 2 n + 6) = 3 * (f * (Nat.log 2 n + 1)) + 15 * f := by ring
    omega
  have hMentry_le : Mentry ≤ 120 * W := by
    have h1 : Nat.log 2 f ≤ f := log_two_le_self _
    have h2 : f ≤ f * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_right f (by omega)
    have hkLen : 2 * Nat.log 2 f + 3 + f * bitWidth n ≤ 6 * W := by
      rw [hbw]; omega
    have hlogk : Nat.log 2 (2 * Nat.log 2 f + 3 + f * bitWidth n) ≤
        2 * Nat.log 2 f + 3 + f * bitWidth n := log_two_le_self _
    unfold Mentry subsetEntryMaxLen
    dsimp only
    omega
  have hW_ge1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
  have hMstar_r : (Mstar : ℝ) ≤ 10 * (W : ℝ) := by exact_mod_cast hMstar_le
  have hMsub_r : (Msub : ℝ) ≤ 30 * (W : ℝ) := by exact_mod_cast hMsub_le
  have hMentry_r : (Mentry : ℝ) ≤ 120 * (W : ℝ) := by exact_mod_cast hMentry_le
  -- Bound each of the 5 parts by `1500 * E * W`.
  have hlog_self_r : ∀ m : ℕ, (Nat.log 2 m : ℝ) ≤ (m : ℝ) := fun m ↦ by
    exact_mod_cast log_two_le_self m
  have hp3_le : ((2 * Nat.log 2 b + 3 + b * (Mstar + 2 * Nat.log 2 Mstar + 3) : ℕ) : ℝ) ≤
      1500 * E * (W : ℝ) := by
    push_cast
    have hlb := hlog_self_r b
    have hlm := hlog_self_r Mstar
    have h1 : (Mstar : ℝ) + 2 * (Nat.log 2 Mstar : ℝ) + 3 ≤ 33 * (W : ℝ) := by linarith
    have h2 : (b : ℝ) * ((Mstar : ℝ) + 2 * (Nat.log 2 Mstar : ℝ) + 3) ≤ E * (33 * (W : ℝ)) :=
      mul_le_mul hb_le_E h1 (by positivity) (by positivity)
    nlinarith
  have hp5Low_le :
      ((1 + 2 * Nat.log 2 r + 3 + r * (Mstar + 2 * Nat.log 2 Mstar + 3) : ℕ) : ℝ) ≤
        1500 * E * (W : ℝ) := by
    push_cast
    have hlr := hlog_self_r r
    have hlm := hlog_self_r Mstar
    have h1 : (Mstar : ℝ) + 2 * (Nat.log 2 Mstar : ℝ) + 3 ≤ 33 * (W : ℝ) := by linarith
    have h2 : (r : ℝ) * ((Mstar : ℝ) + 2 * (Nat.log 2 Mstar : ℝ) + 3) ≤
        (4 * E) * (33 * (W : ℝ)) :=
      mul_le_mul hr_le h1 (by positivity) (by positivity)
    nlinarith
  have hp5High_le :
      ((1 + 2 * Nat.log 2 kMax + 3 + kMax * (Mentry + 2 * Nat.log 2 Mentry + 3) : ℕ) : ℝ) ≤
        1500 * E * (W : ℝ) := by
    push_cast
    have hlk := hlog_self_r kMax
    have hlm := hlog_self_r Mentry
    have h1 : (Mentry : ℝ) + 2 * (Nat.log 2 Mentry : ℝ) + 3 ≤ 363 * (W : ℝ) := by linarith
    have h2 : (kMax : ℝ) * ((Mentry : ℝ) + 2 * (Nat.log 2 Mentry : ℝ) + 3) ≤
        (3 * E) * (363 * (W : ℝ)) :=
      mul_le_mul hkMax_le h1 (by positivity) (by positivity)
    nlinarith
  set Pmax := max (Mstar + 1) (max (2 * Nat.log 2 b + 3 + b * (Mstar + 2 * Nat.log 2 Mstar + 3))
    (max Msub (max (1 + 2 * Nat.log 2 r + 3 + r * (Mstar + 2 * Nat.log 2 Mstar + 3))
      (1 + 2 * Nat.log 2 kMax + 3 + kMax * (Mentry + 2 * Nat.log 2 Mentry + 3)))))
  have hPmax_le : (Pmax : ℝ) ≤ 1500 * E * (W : ℝ) := by
    simp only [Pmax, Nat.cast_max]
    have hMstar1 : ((Mstar + 1 : ℕ) : ℝ) ≤ 1500 * E * (W : ℝ) := by
      push_cast
      nlinarith
    refine max_le hMstar1
      (max_le hp3_le (max_le (by nlinarith) (max_le hp5Low_le hp5High_le)))
  have houter : (mainLabelBound n r b f Mst Mtr : ℝ) ≤ 15 * (Pmax : ℝ) + 30 := by
    unfold mainLabelBound
    have hlP : Nat.log 2 Pmax ≤ Pmax := log_two_le_self Pmax
    have hl5 : Nat.log 2 5 ≤ 5 := log_two_le_self 5
    have hnat : 2 * Nat.log 2 5 + 3 + 5 * (Pmax + 2 * Nat.log 2 Pmax + 3) ≤ 15 * Pmax + 30 := by
      omega
    exact_mod_cast hnat
  nlinarith

/-- Theorem `thm:main` (`main.tex:265-269`, vertex faults): for every `n`-vertex graph `G`,
nonempty terminal set `U`, and fault tolerance `f ≥ 2`, given any `f`-FT `s`-`t` connectivity
labeling schemes `st` for `G` and `stAux` for `auxTerminalGraph G U`, there exists an `f`-FT
Steiner connectivity labeling scheme for `(G, U)` with maximum label length
`O(|U|^{1 - 1/f} · (st.maxLen + stAux.maxLen + f log n))` bits. -/
theorem thm_main_vertex_faults (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) (hU : U.Nonempty) {f : ℕ} (hf : 2 ≤ f)
    (st : STConnLabelingScheme G f)
    (stAux : STConnLabelingScheme (auxTerminalGraph G U) f) :
    ∃ scheme : SteinerConnLabelingScheme G U f,
      (scheme.maxLen : ℝ) ≤
        25000 * (U.card : ℝ) ^ (1 - 1 / (f : ℝ)) *
          ((st.maxLen + (2 * stAux.maxLen + 2 * Nat.log 2 stAux.maxLen + 3) +
            f * (Nat.log 2 n + 1) + 1 : ℕ) : ℝ) := by
  classical
  let tr := terminalReachSchemeOfST G U f stAux
  let r := Nat.ceil ((U.card : ℝ) ^ (1 - 1 / (f : ℝ))) + 2
  have hu1 : 1 ≤ U.card := Finset.card_pos.mpr hU
  have hE_ge1 : (1 : ℝ) ≤ (U.card : ℝ) ^ (1 - 1 / (f : ℝ)) := by
    have hu_r : (1 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hu1
    have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
    have hexp : (0 : ℝ) ≤ 1 - 1 / (f : ℝ) := by
      have : (1 : ℝ) / (f : ℝ) ≤ 1 :=
        (div_le_one hf_pos).mpr (by exact_mod_cast (by omega : 1 ≤ f))
      linarith
    exact Real.one_le_rpow hu_r hexp
  have hr3 : 3 ≤ r := by
    have hceil1 : 1 ≤ Nat.ceil ((U.card : ℝ) ^ (1 - 1 / (f : ℝ))) :=
      Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := Nat.le_ceil ((U.card : ℝ) ^ (1 - 1 / (f : ℝ)))
        rw [h0, Nat.cast_zero] at this
        linarith)
    omega
  obtain ⟨T, _, B, _, hsfB, _, hdeg, hBre, _⟩ := duan_pettie_decomp_real G U hU hr3
  let scheme : SteinerConnLabelingScheme G U f :=
    { label := algLabel G T U B f st tr
      query := algQuery n st.query tr.query
      maxLen := mainLabelBound n r B.card f st.maxLen tr.maxLen
      label_length_le := length_algLabel_le G T U B r f hdeg st tr
      correct := fun F hFne hFcard ↦
        ⟨claim_soundness G T U B f st tr F hFne hFcard,
         claim_completeness G T U B f hsfB st tr F hFne hFcard⟩ }
  refine ⟨scheme, ?_⟩
  have hBre' : (B.card : ℝ) <
      (U.card : ℝ) / ((Nat.ceil ((U.card : ℝ) ^ (1 - 1 / (f : ℝ))) : ℝ)) := by
    have hr_sub : ((r : ℝ) - 2) = (Nat.ceil ((U.card : ℝ) ^ (1 - 1 / (f : ℝ))) : ℝ) := by
      simp only [r, Nat.cast_add, Nat.cast_ofNat]
      ring
    rwa [hr_sub] at hBre
  have hlen := claim_label_length (n := n) hf hu1 st.maxLen tr.maxLen hBre'
  dsimp only [scheme, tr] at hlen ⊢
  rw [terminalReachSchemeOfST_maxLen] at hlen ⊢
  exact hlen

/-- Theorem `thm:main` (`main.tex:271-274`, mixed vertex and edge faults): combining
`thm_main_vertex_faults` with the edge-subdivision reduction `mixedFaultSchemeOfVertexScheme`
yields a mixed vertex+edge fault-tolerant Steiner connectivity labeling scheme for `(G, U)`. -/
theorem thm_main_mixed_faults (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (hU : U.Nonempty) {f : ℕ} (hf : 2 ≤ f)
    (e : (Fin n ⊕ G.edgeFinset) ≃ Fin (Fintype.card (Fin n ⊕ G.edgeFinset)))
    (stSub : STConnLabelingScheme ((subdivisionGraph G).map e.toEmbedding) f)
    (stSubAux : STConnLabelingScheme
      (auxTerminalGraph ((subdivisionGraph G).map e.toEmbedding)
        ((U.map ⟨Sum.inl, Sum.inl_injective⟩).map e.toEmbedding)) f) :
    ∃ scheme : MixedFaultSteinerLabelingScheme G U f,
      (scheme.maxLen : ℝ) ≤
        25000 * (U.card : ℝ) ^ (1 - 1 / (f : ℝ)) *
          ((stSub.maxLen + (2 * stSubAux.maxLen + 2 * Nat.log 2 stSubAux.maxLen + 3) +
            f * (Nat.log 2 (Fintype.card (Fin n ⊕ G.edgeFinset)) + 1) + 1 : ℕ) : ℝ) := by
  classical
  let N := Fintype.card (Fin n ⊕ G.edgeFinset)
  let G' : SimpleGraph (Fin N) := (subdivisionGraph G).map e.toEmbedding
  let U' : Finset (Fin N) := (U.map ⟨Sum.inl, Sum.inl_injective⟩).map e.toEmbedding
  have hU' : U'.Nonempty := hU.map.map
  have hU'_card : U'.card = U.card := by simp [U']
  obtain ⟨scheme', hlen'⟩ := thm_main_vertex_faults G' U' hU' hf stSub stSubAux
  let iso : subdivisionGraph G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp only [G', SimpleGraph.map_adj, Equiv.toEmbedding_apply, e.injective.eq_iff]
        exact ⟨fun ⟨_, _, h, h1, h2⟩ ↦ h1 ▸ h2 ▸ h, fun h ↦ ⟨a, b, h, rfl, rfl⟩⟩ }
  let vScheme : SteinerConnLabelingScheme (subdivisionGraph G)
      (U.map ⟨Sum.inl, Sum.inl_injective⟩) f :=
    scheme'.comapIso iso
  refine ⟨mixedFaultSchemeOfVertexScheme G U f vScheme, ?_⟩
  rw [mixedFaultSchemeOfVertexScheme_maxLen]
  dsimp only [vScheme]
  rw [SteinerConnLabelingScheme.comapIso_maxLen]
  rw [hU'_card] at hlen'
  exact hlen'

/-! ### Unconditional Non-Vacuity Witness on `cycleGraph 5` -/

/-- Unconditional non-vacuity witness instantiating `thm_main_vertex_faults` on the 5-cycle
`cycleGraph 5` with terminal set `U = {0, 2, 4}` and fault tolerance `f = 2`, exhibiting both
a true Steiner cut `{1, 3}` (disconnecting `2` from `{0, 4}`) and a non-cut `{1, 2}` (leaving
terminals `0` and `4` connected). -/
theorem witness_main_cycle5 :
    ∃ scheme : SteinerConnLabelingScheme (SimpleGraph.cycleGraph 5) ({0, 2, 4} : Finset (Fin 5)) 2,
      scheme.query (({1, 3} : Finset (Fin 5)).val.map scheme.label) = true ∧
      scheme.query (({1, 2} : Finset (Fin 5)).val.map scheme.label) = false := by
  classical
  let G := SimpleGraph.cycleGraph 5
  let U : Finset (Fin 5) := {0, 2, 4}
  have hU : U.Nonempty := ⟨0, by simp [U]⟩
  obtain ⟨scheme, _⟩ := thm_main_vertex_faults G U hU (by omega : 2 ≤ 2)
    (trivialSTConnScheme G 2) (trivialAuxSTConnScheme G U 2)
  refine ⟨scheme, ?_, ?_⟩
  · rw [scheme.correct {1, 3} ⟨1, by simp⟩ (by decide)]
    rw [isSteinerCut_iff, separates_iff]
    refine ⟨0, by simp [U], by decide, 2, by simp [U], by decide, fun hr ↦ ?_⟩
    obtain ⟨p, hp⟩ := reachableAvoid_iff.mp hr
    have hinv : ∀ {a d : Fin 5} (q : G.Walk a d),
        (∀ z ∈ q.support, z ∉ ({1, 3} : Finset (Fin 5))) →
        (a = 0 ∨ a = 4) → (d = 0 ∨ d = 4) := by
      intro a d q
      induction q with
      | nil => intro _ ha; exact ha
      | @cons x y z hxy _ ih =>
        intro hq hx
        have hy_not : y ∉ ({1, 3} : Finset (Fin 5)) := hq y (by simp)
        have hstep : y = 0 ∨ y = 4 := by
          have hxy' : (x - y : Fin 5) = 1 ∨ (y - x : Fin 5) = 1 :=
            SimpleGraph.cycleGraph_adj.mp hxy
          rcases hx with rfl | rfl <;> fin_cases y
          · left; rfl
          · exact (hy_not (by decide)).elim
          · exfalso; revert hxy'; decide
          · exact (hy_not (by decide)).elim
          · right; rfl
          · left; rfl
          · exact (hy_not (by decide)).elim
          · exfalso; revert hxy'; decide
          · exact (hy_not (by decide)).elim
          · right; rfl
        exact ih (fun z hz ↦ hq z (by simp [hz])) hstep
    have h2 := hinv p hp (Or.inl rfl)
    rcases h2 with h | h <;> exact absurd h (by decide)
  · rw [Bool.eq_false_iff]
    intro ht
    have hcut := (scheme.correct {1, 2} ⟨1, by simp⟩ (by decide)).mp ht
    rw [isSteinerCut_iff, separates_iff] at hcut
    obtain ⟨u₁, hu₁U, hu₁F, u₂, hu₂U, hu₂F, hnr⟩ := hcut
    have hu₁04 : u₁ = 0 ∨ u₁ = 4 := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu₁U
      rcases hu₁U with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hu₁F (by simp)).elim
      · exact Or.inr rfl
    have hu₂04 : u₂ = 0 ∨ u₂ = 4 := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu₂U
      rcases hu₂U with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hu₂F (by simp)).elim
      · exact Or.inr rfl
    have h04 : G.Adj 0 4 := SimpleGraph.cycleGraph_adj.mpr (by decide)
    have hreach : ReachableAvoid G {1, 2} u₁ u₂ := by
      rcases hu₁04 with rfl | rfl <;> rcases hu₂04 with rfl | rfl
      · exact ReachableAvoid.refl (by decide)
      · exact ReachableAvoid.of_adj h04 (by decide) (by decide)
      · exact ReachableAvoid.of_adj h04.symm (by decide) (by decide)
      · exact ReachableAvoid.refl (by decide)
    exact hnr hreach

end MainAlgorithm

end Papers.arxiv_2506_23215

end
