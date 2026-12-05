module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brani Vidakovic, "Adjusted Kolmogorov
   Complexity of Binary Words with Empirical Entropy Normalization", arXiv:2512.21193 (v1),
   (https://arxiv.org/abs/2512.21193v1). Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21193.Defs
public import Papers.arxiv_2512_21193.ConditionalMutual
public import PaperLib.Computability.AlgorithmicRandomness.MeasureRandomness
public import PaperLib.Computability.AlgorithmicRandomness.Schnorr
public import PaperLib.Computability.Primrec.Arithmetic
public import PaperLib.InformationTheory.Entropy.BinomialTypes
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Probability.Percolation.BernoulliProduct

import PaperLib.Computability.KolmogorovComplexity.Kraft
import PaperLib.Computability.KolmogorovComplexity.UpperBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Effective Surrogates, Lossless Coding Bounds, and Operational Randomness Testing

Formalization of Sections 5 (*Algorithmic Interpretation and Complexity-Theoretic Variants*),
6 (*Statistical, Applied, and Effective Uses of Adjusted Complexity*), and 8 (*Effective Versions
and Testing*) of Vidakovic (*Adjusted Kolmogorov Complexity of Binary Words with Empirical Entropy
Normalization*, `arXiv:2512.21193v1`), proved under standard Lean axioms:

- **Fixed-entropy order preservation & effective approximations**:
  `adjustedComplexity_le_add_of_empEntropy_eq`, computable monotone approximants
  `approxPrefixComplexity` converging pointwise to `prefixComplexity`, and genuine step-bounded
  `timeBoundedPrefixComplexity` / `boundedPrefixComplexity` with `boundedAdjustedComplexity` and
  `boundedNormalizedRatio`.
- **Lossless coding & literal-code erratum**: `prefixComplexity_le_of_isPrefixFreeCode`,
  `asymptoticLe_plainComplexity_literal`, `asymptoticLe_prefixComplexity_selfDelimLiteralLen`, and
  the disproof `not_asymptoticLe_prefixComplexity_length`.
- **Effective deficiency & rejection bounds**: `effDeficiency`, `rejectionRegion`,
  `mem_rejectionRegion_iff_effNormalizedRatio_le`, Kraft shell-counting and `Bernoulli(p)`
  rejection bounds, and conditional/mutual extensions.
- **Finite examples & alternating contrast**: `alternatingWord` logarithmic bounds, balanced vs.
  imbalanced shells (`n = 1000`), and bounds for Section 6's length-35 word `exampleWordX`.
-/

public section

namespace Papers.arxiv_2512_21193

open Computability InformationTheory MeasureTheory
open PaperLib PaperLib.InformationTheory
open scoped BigOperators ENNReal KolmogorovComplexity

section OrderPreservationAndApproximations

/-- For words sharing a positive empirical entropy `c`, adjusted complexity preserves complexity
inequalities up to `C / c`. -/
theorem adjustedComplexity_le_add_of_empEntropy_eq {x y : List Bool} {c C : ℝ}
    (hx : empEntropy x = c) (hy : empEntropy y = c) (hc : 0 < c)
    (hle : (prefixComplexity x : ℝ) ≤ (prefixComplexity y : ℝ) + C) :
    adjustedComplexity x ≤ adjustedComplexity y + C / c := by
  rw [adjustedComplexity_def, adjustedComplexity_def, hx, hy, ← add_div]
  exact div_le_div_of_nonneg_right hle hc.le

/-- Effective adjusted complexity `KA_eff(x) = K_eff(x) / H(ν_{ℓ(x)})`. -/
noncomputable def effAdjustedComplexity (K_eff : List Bool → ℕ) (x : List Bool) : ℝ :=
  (K_eff x : ℝ) / empEntropy x

/-- Definitional characterization of `effAdjustedComplexity`. -/
lemma effAdjustedComplexity_def (K_eff : List Bool → ℕ) (x : List Bool) :
    effAdjustedComplexity K_eff x = (K_eff x : ℝ) / empEntropy x := by rfl

/-- Effective adjusted complexity is nonnegative. -/
lemma effAdjustedComplexity_nonneg (K_eff : List Bool → ℕ) (x : List Bool) :
    0 ≤ effAdjustedComplexity K_eff x := div_nonneg (Nat.cast_nonneg _) (empEntropy_nonneg x)

/-- Effective adjusted complexity vanishes at the empty word `[]`. -/
@[simp] lemma effAdjustedComplexity_nil (K_eff : List Bool → ℕ) :
    effAdjustedComplexity K_eff [] = 0 := by simp [effAdjustedComplexity_def]

/-- Effective normalized ratio `R_eff(x) = K_eff(x) / (ℓ(x) * H(ν_{ℓ(x)}))`
(`eq:Reff_testing_clean`). -/
noncomputable def effNormalizedRatio (K_eff : List Bool → ℕ) (x : List Bool) : ℝ :=
  (K_eff x : ℝ) / ((x.length : ℝ) * empEntropy x)

/-- Definitional characterization of `effNormalizedRatio`. -/
lemma effNormalizedRatio_def (K_eff : List Bool → ℕ) (x : List Bool) :
    effNormalizedRatio K_eff x = (K_eff x : ℝ) / ((x.length : ℝ) * empEntropy x) := by rfl

/-- Effective normalized complexity ratio is nonnegative. -/
lemma effNormalizedRatio_nonneg (K_eff : List Bool → ℕ) (x : List Bool) :
    0 ≤ effNormalizedRatio K_eff x :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (empEntropy_nonneg x))

/-- Effective normalized complexity ratio vanishes at the empty word `[]`. -/
@[simp] lemma effNormalizedRatio_nil (K_eff : List Bool → ℕ) :
    effNormalizedRatio K_eff [] = 0 := by simp [effNormalizedRatio_def]

private lemma div_eq_mul_div_mul {a b c : ℝ} (h : b = 0 → c = 0) : a / c = b * (a / (b * c)) := by
  by_cases hb : b = 0
  · simp [hb, h hb]
  · by_cases hc : c = 0 <;> [simp [hc]; field_simp [hb, hc]]

/-- Exact scaling relation `KA_eff(x) = ℓ(x) * R_eff(x)` for every binary word `x`. -/
theorem effAdjustedComplexity_eq_length_mul_effNormalizedRatio (K_eff : List Bool → ℕ)
    (x : List Bool) :
    effAdjustedComplexity K_eff x = (x.length : ℝ) * effNormalizedRatio K_eff x := by
  rw [effAdjustedComplexity_def, effNormalizedRatio_def]
  exact div_eq_mul_div_mul fun hl ↦ by
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.cast_eq_zero.mp hl); simp

/-- `R_eff(x) = KA_eff(x) / ℓ(x)` for every binary word `x`. -/
theorem effNormalizedRatio_eq_effAdjustedComplexity_div_length (K_eff : List Bool → ℕ)
    (x : List Bool) :
    effNormalizedRatio K_eff x = effAdjustedComplexity K_eff x / x.length := by
  rw [effNormalizedRatio_def, effAdjustedComplexity_def, div_div, mul_comm (empEntropy x)]

/-- Computable decreasing upper approximation `K_t(x)` (`eq:Kt_defs_clean`) to `K(x)`,
initialized from the universal simulation of `selfDelimMachine`. -/
noncomputable def approxPrefixComplexity (t : ℕ) (x : List Bool) : ℕ :=
  Nat.rec ((selfDelim x).length + (Classical.choose
      (universal_univPrefixMachine isPrefixFreeMachine_selfDelimMachine)).length)
    (fun s acc ↦ if evalPrefixStage univPrefixCode (stageProg s) [] s = some x
      then min acc (stageProg s).length else acc) t

/-- Definitional characterization of `approxPrefixComplexity`. -/
lemma approxPrefixComplexity_def (t : ℕ) (x : List Bool) :
    approxPrefixComplexity t x =
      Nat.rec ((selfDelim x).length + (Classical.choose
          (universal_univPrefixMachine isPrefixFreeMachine_selfDelimMachine)).length)
        (fun s acc ↦ if evalPrefixStage univPrefixCode (stageProg s) [] s = some x
          then min acc (stageProg s).length else acc) t := by rfl

/-- Base step `t = 0` for `approxPrefixComplexity`. -/
@[simp] lemma approxPrefixComplexity_zero (x : List Bool) :
    approxPrefixComplexity 0 x = (selfDelim x).length + (Classical.choose
      (universal_univPrefixMachine isPrefixFreeMachine_selfDelimMachine)).length := by rfl

/-- Inductive step `t + 1` for `approxPrefixComplexity`. -/
lemma approxPrefixComplexity_succ (t : ℕ) (x : List Bool) :
    approxPrefixComplexity (t + 1) x =
      if evalPrefixStage univPrefixCode (stageProg t) [] t = some x then
        min (approxPrefixComplexity t x) (stageProg t).length
      else approxPrefixComplexity t x := by rfl

/-- `approxPrefixComplexity` is jointly computable in `(t, x)`. -/
theorem computable_approxPrefixComplexity : Computable₂ approxPrefixComplexity := by
  let off : ℕ := (Classical.choose
    (universal_univPrefixMachine isPrefixFreeMachine_selfDelimMachine)).length
  have hbase : Primrec (fun a : ℕ × List Bool ↦ (selfDelim a.2).length + off) :=
    Primrec.nat_add.comp (Primrec.list_length.comp (primrec_selfDelim.comp Primrec.snd))
      (Primrec.const off)
  have hcond : PrimrecPred (fun q : (ℕ × List Bool) × (ℕ × ℕ) ↦
      evalPrefixStage univPrefixCode (stageProg q.2.1) [] q.2.1 = some q.1.2) :=
    Primrec.eq.comp ((primrec_evalPrefixStage_stageProg univPrefixCode).comp
        ((Primrec.const []).pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.fst))
  have hacc : Primrec (fun q : (ℕ × List Bool) × (ℕ × ℕ) ↦ q.2.2) := Primrec.snd.comp Primrec.snd
  have hlen : Primrec (fun q : (ℕ × List Bool) × (ℕ × ℕ) ↦ (stageProg q.2.1).length) :=
    Primrec.list_length.comp (primrec_stageProg.comp (Primrec.fst.comp Primrec.snd))
  exact (Primrec.nat_rec' Primrec.fst hbase
    (Primrec.ite hcond (Primrec.ite (Primrec.nat_le.comp hacc hlen) hacc hlen) hacc).to₂).to_comp

/-- For every fixed `x`, `t ↦ approxPrefixComplexity t x` is antitone. -/
theorem antitone_approxPrefixComplexity (x : List Bool) :
    Antitone (fun t ↦ approxPrefixComplexity t x) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [approxPrefixComplexity_succ]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]

/-- Every finite-stage approximation `approxPrefixComplexity t x` upper-bounds `K(x)`. -/
theorem prefixComplexity_le_approxPrefixComplexity (t : ℕ) (x : List Bool) :
    Computability.prefixComplexity x ≤ approxPrefixComplexity t x := by
  induction t with
  | zero =>
    rw [approxPrefixComplexity_zero]
    let π := Classical.choose (universal_univPrefixMachine isPrefixFreeMachine_selfDelimMachine)
    have hπ := Classical.choose_spec
      (universal_univPrefixMachine isPrefixFreeMachine_selfDelimMachine)
    have hmem : x ∈ univPrefixMachine (π ++ selfDelim x) [] := by
      rw [hπ, selfDelimMachine_selfDelim]; exact Part.mem_some x
    exact (prefixComplexity_le hmem).trans_eq (by rw [List.length_append, Nat.add_comm])
  | succ s ih =>
    rw [approxPrefixComplexity_succ]; split_ifs with h
    · have hmem : x ∈ univPrefixMachine (stageProg s) [] := by
        rw [← evalPrefixCode_univPrefixCode, mem_evalPrefixCode_iff]; exact ⟨s, h⟩
      exact le_min ih (prefixComplexity_le hmem)
    · exact ih

/-- For every `x : List Bool`, `approxPrefixComplexity t x` stabilizes at `K(x)`. -/
theorem eventually_approxPrefixComplexity_eq (x : List Bool) :
    ∃ T : ℕ, ∀ t ≥ T, approxPrefixComplexity t x = Computability.prefixComplexity x := by
  obtain ⟨p, hplen, hp⟩ := exists_prog_prefixComplexity x
  rw [← evalPrefixCode_univPrefixCode, mem_evalPrefixCode_iff] at hp; obtain ⟨s, hs⟩ := hp
  have hsp : stageProg s = p := stageProg_eq_of_mem_evalPrefixStage hs
  have hstage : evalPrefixStage univPrefixCode (stageProg s) [] s = some x := hsp ▸ hs
  refine ⟨s + 1, fun t ht ↦ le_antisymm ?_ (prefixComplexity_le_approxPrefixComplexity t x)⟩
  have hle : approxPrefixComplexity t x ≤ approxPrefixComplexity (s + 1) x :=
    antitone_approxPrefixComplexity x ht
  refine hle.trans ?_
  rw [approxPrefixComplexity_succ, ite_eq_left_iff.mpr fun h ↦ absurd hstage h, ← hplen, ← hsp]
  exact min_le_right _ _

/-- Effective adjusted complexity `KA_t(x)` (`eq:Kt_defs_clean`) converges to `KA(x)`. -/
theorem tendsto_effAdjustedComplexity_approxPrefixComplexity (x : List Bool) :
    Filter.Tendsto (fun t ↦ effAdjustedComplexity (approxPrefixComplexity t) x)
      Filter.atTop (nhds (adjustedComplexity x)) := by
  obtain ⟨T, hT⟩ := eventually_approxPrefixComplexity_eq x
  exact Filter.Tendsto.congr' (Filter.eventually_atTop.mpr ⟨T, fun t ht ↦ by
    dsimp only; rw [adjustedComplexity_def, effAdjustedComplexity_def, hT t ht]⟩)
    tendsto_const_nhds

/-- Effective normalized ratio `R_t(x)` (`eq:Kt_defs_clean`) converges to `R(x)`. -/
theorem tendsto_effNormalizedRatio_approxPrefixComplexity (x : List Bool) :
    Filter.Tendsto (fun t ↦ effNormalizedRatio (approxPrefixComplexity t) x)
      Filter.atTop (nhds (normalizedRatio x)) := by
  obtain ⟨T, hT⟩ := eventually_approxPrefixComplexity_eq x
  exact Filter.Tendsto.congr' (Filter.eventually_atTop.mpr ⟨T, fun t ht ↦ by
    dsimp only; rw [normalizedRatio_def, effNormalizedRatio_def, hT t ht]⟩)
    tendsto_const_nhds

/-- Universal simulation baseline `(selfDelim x).length + π.length` for `selfDelimMachine`. -/
noncomputable def timeBoundBaseline (x : List Bool) : ℕ :=
  (selfDelim x).length +
    (Classical.choose (universal_univPrefixMachine isPrefixFreeMachine_selfDelimMachine)).length

/-- Definitional characterization of `timeBoundBaseline`. -/
lemma timeBoundBaseline_def (x : List Bool) :
    timeBoundBaseline x = (selfDelim x).length +
      (Classical.choose
        (universal_univPrefixMachine isPrefixFreeMachine_selfDelimMachine)).length := by
  rfl

private lemma prefixComplexity_le_timeBoundBaseline (x : List Bool) :
    Computability.prefixComplexity x ≤ timeBoundBaseline x := by
  let π := Classical.choose (universal_univPrefixMachine isPrefixFreeMachine_selfDelimMachine)
  have hπ := Classical.choose_spec
    (universal_univPrefixMachine isPrefixFreeMachine_selfDelimMachine)
  have hmem : x ∈ univPrefixMachine (π ++ selfDelim x) [] := by
    rw [hπ, selfDelimMachine_selfDelim]; exact Part.mem_some x
  exact (prefixComplexity_le hmem).trans_eq
    (by rw [timeBoundBaseline_def, List.length_append, Nat.add_comm])

private lemma primrec_timeBoundBaseline : Primrec timeBoundBaseline :=
  (Primrec.nat_add.comp (Primrec.list_length.comp primrec_selfDelim)
    (Primrec.const _)).of_eq fun _ ↦ rfl

/-- Genuine step-bounded prefix-free Kolmogorov complexity `K^T(x)` at step budget `T`: the
least length `l < timeBoundBaseline x` of a program `p ∈ wordsOfLength l` halting at
`evalPrefixStage univPrefixCode p [] (Nat.pair k (Encodable.encode p)) = some x` within step
count `k ≤ T`, falling back to `timeBoundBaseline x` if none halts in `T` steps. -/
noncomputable def timeBoundedPrefixComplexity (T : ℕ) (x : List Bool) : ℕ :=
  Nat.boundedMin (fun q : ℕ × List Bool ↦ timeBoundBaseline q.2)
    (fun q l ↦ ∃ p ∈ wordsOfLength l, ∃ k < q.1 + 1,
      evalPrefixStage univPrefixCode p [] (Nat.pair k (Encodable.encode p)) = some q.2)
    (T, x)

/-- Definitional characterization of `timeBoundedPrefixComplexity`. -/
lemma timeBoundedPrefixComplexity_def (T : ℕ) (x : List Bool) :
    timeBoundedPrefixComplexity T x =
      Nat.boundedMin (fun q : ℕ × List Bool ↦ timeBoundBaseline q.2)
        (fun q l ↦ ∃ p ∈ wordsOfLength l, ∃ k < q.1 + 1,
          evalPrefixStage univPrefixCode p [] (Nat.pair k (Encodable.encode p)) = some q.2)
        (T, x) := by
  rfl

private lemma primrecRel_timeBoundedStage :
    PrimrecRel (fun (q : ℕ × List Bool) (l : ℕ) ↦
      ∃ p ∈ wordsOfLength l, ∃ k < q.1 + 1,
        evalPrefixStage univPrefixCode p [] (Nat.pair k (Encodable.encode p)) = some q.2) := by
  have hR₁ : PrimrecRel (fun (a : (ℕ × List Bool) × List Bool) (k : ℕ) ↦
      evalPrefixStage univPrefixCode a.2 [] (Nat.pair k (Encodable.encode a.2)) =
        some a.1.2) := by
    have hp : Primrec (fun s : ((ℕ × List Bool) × List Bool) × ℕ ↦ s.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hx : Primrec (fun s : ((ℕ × List Bool) × List Bool) × ℕ ↦ s.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hs : Primrec (fun s : ((ℕ × List Bool) × List Bool) × ℕ ↦
        Nat.pair s.2 (Encodable.encode s.1.2)) :=
      Primrec₂.natPair.comp Primrec.snd (Primrec.encode.comp hp)
    exact Primrec.eq.comp
      (primrec_evalPrefixStage.comp
        (((Primrec.const univPrefixCode).pair (hp.pair (Primrec.const []))).pair hs))
      (Primrec.option_some.comp hx)
  have hP₁ : PrimrecPred (fun a : (ℕ × List Bool) × List Bool ↦
      ∃ k < a.1.1 + 1,
        evalPrefixStage univPrefixCode a.2 [] (Nat.pair k (Encodable.encode a.2)) =
          some a.1.2) :=
    hR₁.exists_lt_bound (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
  have hR₂ : PrimrecRel (fun (p : List Bool) (q : ℕ × List Bool) ↦
      ∃ k < q.1 + 1,
        evalPrefixStage univPrefixCode p [] (Nat.pair k (Encodable.encode p)) = some q.2) :=
    hP₁.comp (Primrec.snd.pair Primrec.fst)
  exact (hR₂.exists_mem_list.comp (primrec_wordsOfLength.comp Primrec.snd) Primrec.fst).of_eq
    fun _ ↦ Iff.rfl

/-- `timeBoundedPrefixComplexity` is jointly primitive recursive in `(T, x)`. -/
theorem primrec₂_timeBoundedPrefixComplexity : Primrec₂ timeBoundedPrefixComplexity :=
  (Primrec.nat_boundedMin (primrec_timeBoundBaseline.comp Primrec.snd)
    primrecRel_timeBoundedStage).to₂

/-- `timeBoundedPrefixComplexity` is jointly computable in `(T, x)`. -/
theorem computable₂_timeBoundedPrefixComplexity : Computable₂ timeBoundedPrefixComplexity :=
  primrec₂_timeBoundedPrefixComplexity.to_comp

/-- `timeBoundedPrefixComplexity T x` never exceeds `timeBoundBaseline x`. -/
lemma timeBoundedPrefixComplexity_le_baseline (T : ℕ) (x : List Bool) :
    timeBoundedPrefixComplexity T x ≤ timeBoundBaseline x :=
  Nat.boundedMin_le (fun q : ℕ × List Bool ↦ timeBoundBaseline q.2) _ (T, x)

/-- At step budget `T = 0`, no program halts and `timeBoundedPrefixComplexity 0 x` returns
`timeBoundBaseline x`. -/
@[simp] theorem timeBoundedPrefixComplexity_zero (x : List Bool) :
    timeBoundedPrefixComplexity 0 x = timeBoundBaseline x := by
  rw [timeBoundedPrefixComplexity_def, Nat.boundedMin_eq_bound_iff]
  rintro l _ ⟨p, _, k, hk, hstage⟩
  have hk0 : k = 0 := Nat.lt_one_iff.mp hk
  subst hk0
  have hev := (evalPrefixStage_eq_some_iff.mp hstage).2
  rw [Nat.unpair_pair, evalPlainStep_eq_some_iff] at hev
  obtain ⟨n, hn, _⟩ := hev
  exact (Nat.not_lt_zero _ (Nat.Partrec.Code.evaln_bound hn)).elim

/-- For every fixed `x`, `T ↦ timeBoundedPrefixComplexity T x` is antitone in step budget `T`. -/
theorem antitone_timeBoundedPrefixComplexity (x : List Bool) :
    Antitone (fun T ↦ timeBoundedPrefixComplexity T x) := by
  intro T₁ T₂ hT; dsimp only
  by_cases hlt : timeBoundedPrefixComplexity T₁ x < timeBoundBaseline x
  · rw [timeBoundedPrefixComplexity_def] at hlt ⊢
    have hex := (Nat.boundedMin_lt_iff _ _ (T₁, x)).mp hlt
    obtain ⟨p, hplen, k, hk, hstage⟩ := Nat.boundedMin_spec
      (b := fun q : ℕ × List Bool ↦ timeBoundBaseline q.2)
      (R := fun q l ↦ ∃ p ∈ wordsOfLength l, ∃ k < q.1 + 1,
        evalPrefixStage univPrefixCode p [] (Nat.pair k (Encodable.encode p)) = some q.2)
      (a := (T₁, x)) hex
    rw [mem_wordsOfLength] at hplen
    exact Nat.boundedMin_le_of_lt hlt ⟨p, mem_wordsOfLength.mpr hplen, k, by omega, hstage⟩
  · have heq : timeBoundedPrefixComplexity T₁ x = timeBoundBaseline x :=
      le_antisymm (timeBoundedPrefixComplexity_le_baseline T₁ x) (not_lt.mp hlt)
    exact (timeBoundedPrefixComplexity_le_baseline T₂ x).trans_eq heq.symm

/-- Every step-bounded complexity `timeBoundedPrefixComplexity T x` upper-bounds `K(x)`. -/
theorem prefixComplexity_le_timeBoundedPrefixComplexity (T : ℕ) (x : List Bool) :
    Computability.prefixComplexity x ≤ timeBoundedPrefixComplexity T x := by
  by_cases hlt : timeBoundedPrefixComplexity T x < timeBoundBaseline x
  · have hlt' : Nat.boundedMin (fun q : ℕ × List Bool ↦ timeBoundBaseline q.2)
        (fun q l ↦ ∃ p ∈ wordsOfLength l, ∃ k < q.1 + 1,
          evalPrefixStage univPrefixCode p [] (Nat.pair k (Encodable.encode p)) = some q.2)
        (T, x) < timeBoundBaseline x := by
      simpa [timeBoundedPrefixComplexity_def] using hlt
    obtain ⟨p, hplen, k, _, hstage⟩ := Nat.boundedMin_spec ((Nat.boundedMin_lt_iff _ _ _).mp hlt')
    rw [mem_wordsOfLength] at hplen
    have hmem : x ∈ univPrefixMachine p [] := by
      rw [← evalPrefixCode_univPrefixCode, mem_evalPrefixCode_iff]
      exact ⟨Nat.pair k (Encodable.encode p), Option.mem_def.mpr hstage⟩
    exact (prefixComplexity_le hmem).trans_eq
      (hplen.trans (timeBoundedPrefixComplexity_def T x).symm)
  · have heq : timeBoundedPrefixComplexity T x = timeBoundBaseline x :=
      le_antisymm (timeBoundedPrefixComplexity_le_baseline T x) (not_lt.mp hlt)
    exact (prefixComplexity_le_timeBoundBaseline x).trans_eq heq.symm

/-- Any prefix-free program `p` halting within `k ≤ T` steps upper-bounds
`timeBoundedPrefixComplexity T x`. -/
theorem timeBoundedPrefixComplexity_le_of_haltsWithin {T k : ℕ} {p x : List Bool} (hk : k ≤ T)
    (h : evalPrefixStage univPrefixCode p [] (Nat.pair k (Encodable.encode p)) = some x) :
    timeBoundedPrefixComplexity T x ≤ p.length := by
  by_cases hlt : p.length < timeBoundBaseline x
  · rw [timeBoundedPrefixComplexity_def]
    exact Nat.boundedMin_le_of_lt hlt ⟨p, mem_wordsOfLength.mpr rfl, k, Nat.lt_succ_of_le hk, h⟩
  · exact (timeBoundedPrefixComplexity_le_baseline T x).trans (not_lt.mp hlt)

private lemma encode_eq_of_decode_bool :
    ∀ {n : ℕ} {b : Bool}, Encodable.decode (α := Bool) n = some b → n = Encodable.encode b
  | 0, false, _ => rfl
  | 0, true, h => by simp at h
  | 1, true, _ => rfl
  | 1, false, h => by simp at h
  | n + 2, _, h => by simp [Encodable.decode_ge_two (n + 2) (by omega)] at h

private lemma encode_eq_of_decode_list_bool (n : ℕ) :
    ∀ {p : List Bool}, Encodable.decode (α := List Bool) n = some p → n = Encodable.encode p := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p h
    cases n with
    | zero =>
      rw [Encodable.decode_list_zero, Option.some.injEq] at h
      subst h; rfl
    | succ v =>
      rw [Encodable.decode_list_succ] at h
      have hv2 : v.unpair.2 < v + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le v)
      rcases hb : Encodable.decode (α := Bool) v.unpair.1 with _ | b
      · rw [hb] at h; simp [Seq.seq] at h
      rcases hl : Encodable.decode (α := List Bool) v.unpair.2 with _ | l
      · rw [hb, hl] at h; simp [Seq.seq] at h
      rw [hb, hl] at h
      have hcons : b :: l = p := by
        simpa [Seq.seq, Functor.map, Option.map, Option.bind] using h
      subst hcons
      rw [Encodable.encode_list_cons, ← encode_eq_of_decode_bool hb, ← ih v.unpair.2 hv2 hl,
        Nat.pair_unpair]

private lemma stage_eq_pair_encode_of_ne_nil {s : ℕ} {p : List Bool}
    (hp : p ≠ []) (hsp : stageProg s = p) :
    s = Nat.pair s.unpair.1 (Encodable.encode p) := by
  rw [stageProg_def] at hsp
  rcases hd : Encodable.decode (α := List Bool) s.unpair.2 with _ | q
  · rw [hd, Option.getD_none] at hsp; exact (hp hsp.symm).elim
  · simp only [hd, Option.getD_some] at hsp
    subst hsp
    rw [← encode_eq_of_decode_list_bool s.unpair.2 hd, Nat.pair_unpair]

/-- For every `x : List Bool`, `timeBoundedPrefixComplexity T x` stabilizes at `K(x)`. -/
theorem eventually_timeBoundedPrefixComplexity_eq (x : List Bool) :
    ∃ T : ℕ, ∀ t ≥ T, timeBoundedPrefixComplexity t x = Computability.prefixComplexity x := by
  obtain ⟨p, hplen, hp⟩ := exists_prog_prefixComplexity x
  have hpne : p ≠ [] := ne_nil_of_mem_univPrefixMachine hp
  rw [← evalPrefixCode_univPrefixCode, mem_evalPrefixCode_iff] at hp
  obtain ⟨s, hs⟩ := hp
  have hsp : stageProg s = p := stageProg_eq_of_mem_evalPrefixStage hs
  have hpair : s = Nat.pair s.unpair.1 (Encodable.encode p) :=
    stage_eq_pair_encode_of_ne_nil hpne hsp
  have hstage : evalPrefixStage univPrefixCode p [] (Nat.pair s.unpair.1 (Encodable.encode p)) =
      some x := hpair ▸ Option.mem_def.mp hs
  refine ⟨s.unpair.1, fun t ht ↦
    le_antisymm ?_ (prefixComplexity_le_timeBoundedPrefixComplexity t x)⟩
  exact (timeBoundedPrefixComplexity_le_of_haltsWithin ht hstage).trans_eq hplen

/-- Non-vacuity witness: there exist a step bound `T` and word `x` where
`timeBoundedPrefixComplexity T x` strictly improves upon `timeBoundBaseline x`. -/
theorem exists_timeBoundedPrefixComplexity_lt_baseline :
    ∃ T : ℕ, ∃ x : List Bool, timeBoundedPrefixComplexity T x < timeBoundBaseline x := by
  obtain ⟨c, hc⟩ := prefixComplexityNat_le_two_log
  have hpow : ∀ m : ℕ, 4 * (m + 1) ≤ 2 ^ (m + 3) := by
    intro m; induction m with
    | zero => decide
    | succ m ih => rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ']; omega
  let n : ℕ := 2 ^ (c + 3)
  let x : List Bool := natAsString n
  obtain ⟨T, hT⟩ := eventually_timeBoundedPrefixComplexity_eq x
  refine ⟨T, x, ?_⟩
  have hK : Computability.prefixComplexity x ≤ 2 * Nat.log2 n + c := hc n
  have hlog : Nat.log2 n = c + 3 := Nat.log2_two_pow
  have hxlen : x.length = n := length_natAsString n
  have hn : 4 * (c + 1) ≤ n := hpow c
  have hbase : timeBoundBaseline x = 2 * n + 1 + (Classical.choose
      (universal_univPrefixMachine isPrefixFreeMachine_selfDelimMachine)).length := by
    rw [timeBoundBaseline_def, length_selfDelim, hxlen]
  rw [hT T le_rfl]; omega

/-- Resource-bounded prefix-free complexity `K^t(x)` (`eq:time_bounded_adjusted`) at step budget
`t (x.length)`. -/
noncomputable def boundedPrefixComplexity (t : ℕ → ℕ) (x : List Bool) : ℕ :=
  timeBoundedPrefixComplexity (t x.length) x

/-- Definitional characterization of `boundedPrefixComplexity`. -/
lemma boundedPrefixComplexity_def (t : ℕ → ℕ) (x : List Bool) :
    boundedPrefixComplexity t x = timeBoundedPrefixComplexity (t x.length) x := by rfl

/-- For every computable budget `t : ℕ → ℕ`, `boundedPrefixComplexity t` is total computable. -/
theorem computable_boundedPrefixComplexity {t : ℕ → ℕ} (ht : Computable t) :
    Computable (boundedPrefixComplexity t) :=
  computable₂_timeBoundedPrefixComplexity.comp (ht.comp Computable.list_length) Computable.id

/-- Every resource-bounded approximation `boundedPrefixComplexity t x` upper-bounds `K(x)`. -/
theorem prefixComplexity_le_boundedPrefixComplexity (t : ℕ → ℕ) (x : List Bool) :
    Computability.prefixComplexity x ≤ boundedPrefixComplexity t x :=
  prefixComplexity_le_timeBoundedPrefixComplexity (t x.length) x

/-- Any prefix-free program `p` halting within `k ≤ t x.length` steps upper-bounds
`boundedPrefixComplexity t x`. -/
theorem boundedPrefixComplexity_le_of_haltsWithin {t : ℕ → ℕ} {k : ℕ} {p x : List Bool}
    (hk : k ≤ t x.length)
    (h : evalPrefixStage univPrefixCode p [] (Nat.pair k (Encodable.encode p)) = some x) :
    boundedPrefixComplexity t x ≤ p.length :=
  timeBoundedPrefixComplexity_le_of_haltsWithin hk h

/-- Resource-bounded adjusted complexity `KA^t(x) = K^t(x) / H(ν_{ℓ(x)})`
(`eq:time_bounded_adjusted`). -/
noncomputable def boundedAdjustedComplexity (t : ℕ → ℕ) (x : List Bool) : ℝ :=
  effAdjustedComplexity (boundedPrefixComplexity t) x

/-- Definitional characterization of `boundedAdjustedComplexity`. -/
lemma boundedAdjustedComplexity_def (t : ℕ → ℕ) (x : List Bool) :
    boundedAdjustedComplexity t x = effAdjustedComplexity (boundedPrefixComplexity t) x := by rfl

/-- Resource-bounded normalized complexity ratio `R^t(x) = K^t(x) / (ℓ(x) * H(ν_{ℓ(x)}))`
(`eq:time_bounded_adjusted`). -/
noncomputable def boundedNormalizedRatio (t : ℕ → ℕ) (x : List Bool) : ℝ :=
  effNormalizedRatio (boundedPrefixComplexity t) x

/-- Definitional characterization of `boundedNormalizedRatio`. -/
lemma boundedNormalizedRatio_def (t : ℕ → ℕ) (x : List Bool) :
    boundedNormalizedRatio t x = effNormalizedRatio (boundedPrefixComplexity t) x := by rfl

/-- Pointwise convergence `KA^{const T}(x) → KA(x)` as the step budget `T → ∞`. -/
theorem tendsto_boundedAdjustedComplexity_const (x : List Bool) :
    Filter.Tendsto (fun T : ℕ ↦ boundedAdjustedComplexity (fun _ ↦ T) x)
      Filter.atTop (nhds (adjustedComplexity x)) := by
  obtain ⟨T₀, hT₀⟩ := eventually_timeBoundedPrefixComplexity_eq x
  exact Filter.Tendsto.congr' (Filter.eventually_atTop.mpr ⟨T₀, fun T hT ↦ by
    dsimp only
    rw [adjustedComplexity_def, boundedAdjustedComplexity_def, effAdjustedComplexity_def,
      boundedPrefixComplexity_def, hT₀ T hT]⟩) tendsto_const_nhds

/-- Pointwise convergence `R^{const T}(x) → R(x)` as the step budget `T → ∞`. -/
theorem tendsto_boundedNormalizedRatio_const (x : List Bool) :
    Filter.Tendsto (fun T : ℕ ↦ boundedNormalizedRatio (fun _ ↦ T) x)
      Filter.atTop (nhds (normalizedRatio x)) := by
  obtain ⟨T₀, hT₀⟩ := eventually_timeBoundedPrefixComplexity_eq x
  exact Filter.Tendsto.congr' (Filter.eventually_atTop.mpr ⟨T₀, fun T hT ↦ by
    dsimp only
    rw [normalizedRatio_def, boundedNormalizedRatio_def, effNormalizedRatio_def,
      boundedPrefixComplexity_def, hT₀ T hT]⟩) tendsto_const_nhds

end OrderPreservationAndApproximations

section LosslessCodingAndLiteralCodes

private def codeDecodeStage (C : List Bool → List Bool) (p : List Bool) (n : ℕ) :
    Option (List Bool) :=
  (Encodable.decode (α := List Bool) n).bind fun x ↦ if C x = p then some x else none

private lemma computable₂_codeDecodeStage {C : List Bool → List Bool} (hC : Computable C) :
    Computable₂ (fun (py : List Bool × List Bool) (n : ℕ) ↦ codeDecodeStage C py.1 n) := by
  have hdec : Computable (fun q : (List Bool × List Bool) × ℕ ↦
      Encodable.decode (α := List Bool) q.2) := Computable.decode.comp Computable.snd
  have hget := Primrec.option_getD.to_comp.comp hdec (Computable.const ([] : List Bool))
  have hite : Primrec (fun a : (Option (List Bool) × List Bool) × List Bool ↦
      if a.1.1.isSome = true ∧ a.1.2 = a.2 then some (a.1.1.getD []) else none) :=
    Primrec.ite ((Primrec.eq.comp (Primrec.option_isSome.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.const true)).and (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
      (Primrec.option_some.comp
        (Primrec.option_getD.comp (Primrec.fst.comp Primrec.fst) (Primrec.const [])))
      (Primrec.const none)
  refine (hite.to_comp.comp ((hdec.pair (hC.comp hget)).pair
    (Computable.fst.comp Computable.fst))).of_eq fun ⟨⟨p, y⟩, n⟩ ↦ ?_
  cases hd : Encodable.decode (α := List Bool) n <;> simp [codeDecodeStage, hd]

private def codeDecodeMachine (C : List Bool → List Bool) (p _y : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (codeDecodeStage C p)

private lemma isPrefixFreeMachine_codeDecodeMachine {C : List Bool → List Bool}
    (hC : Computable C) (hpf : InformationTheory.IsPrefixFreeCode C) :
    IsPrefixFreeMachine (codeDecodeMachine C) := by
  refine isPrefixFreeMachine_iff.mpr
    ⟨Partrec.rfindOpt (computable₂_codeDecodeStage hC), fun _y p₁ hp₁ p₂ hp₂ hpref ↦ ?_⟩
  rcases Nat.rfindOpt_dom.mp hp₁ with ⟨n₁, x₁, hx₁⟩
  rcases Nat.rfindOpt_dom.mp hp₂ with ⟨n₂, x₂, hx₂⟩
  obtain ⟨z₁, _, hz₁⟩ := Option.bind_eq_some_iff.mp (by simpa [codeDecodeStage] using hx₁)
  obtain ⟨z₂, _, hz₂⟩ := Option.bind_eq_some_iff.mp (by simpa [codeDecodeStage] using hx₂)
  split_ifs at hz₁ with hc₁; split_ifs at hz₂ with hc₂
  rw [← hc₁, ← hc₂, isPrefixFreeCode_iff_forall_prefix.mp hpf z₁ z₂ (hc₁ ▸ hc₂ ▸ hpref)]

private lemma mem_codeDecodeMachine {C : List Bool → List Bool}
    (hpf : InformationTheory.IsPrefixFreeCode C) (x : List Bool) :
    x ∈ codeDecodeMachine C (C x) [] := by
  have hdom : (codeDecodeMachine C (C x) []).Dom :=
    Nat.rfindOpt_dom.mpr ⟨Encodable.encode x, x, by simp [codeDecodeStage, Encodable.encodek]⟩
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  obtain ⟨z, _, hz⟩ := Option.bind_eq_some_iff.mp (by simpa [codeDecodeStage] using hn)
  split_ifs at hz with hc
  simpa [show (codeDecodeMachine C (C x) []).get hdom = x by
    simpa [hpf.injective hc] using hz.symm] using Part.get_mem hdom

/-- Lossless prefix-free coding theorem (`AKC6.tex:1035, 1353`): every computable injective
prefix-free code `C` dominates `K(x)` up to an additive constant depending only on `C`. -/
theorem prefixComplexity_le_of_isPrefixFreeCode {C : List Bool → List Bool}
    (hC : Computable C) (hpf : InformationTheory.IsPrefixFreeCode C) :
    Computability.AsymptoticLe Computability.prefixComplexity (fun x ↦ (C x).length) := by
  obtain ⟨c, hc⟩ := prefixComplexity_le_of_isPrefixFreeMachine
    (isPrefixFreeMachine_codeDecodeMachine hC hpf)
  exact ⟨c, fun x ↦ hc (C x) x (mem_codeDecodeMachine hpf x)⟩

/-- Plain Kolmogorov complexity is dominated by the literal code length `List.length`
(`AKC6.tex:1043, 1335`). -/
theorem asymptoticLe_plainComplexity_literal :
    Computability.AsymptoticLe Computability.plainComplexity List.length :=
  asymptoticLe_plainComplexity_length

/-- Two-part self-delimiting literal code length `ℓ(x) + 2 * ⌊log₂(ℓ(x) + 1)⌋ + 2`. -/
def selfDelimLiteralLen (x : List Bool) : ℕ := x.length + 2 * Nat.log2 (x.length + 1) + 2

/-- Definitional characterization of `selfDelimLiteralLen`. -/
lemma selfDelimLiteralLen_def (x : List Bool) :
    selfDelimLiteralLen x = x.length + 2 * Nat.log2 (x.length + 1) + 2 := by rfl

/-- Evaluation of `selfDelimLiteralLen` at `[]`. -/
@[simp] lemma selfDelimLiteralLen_nil : selfDelimLiteralLen [] = 2 := by
  simp [selfDelimLiteralLen_def]

/-- Prefix-free Kolmogorov complexity is bounded above up to an additive constant by
`selfDelimLiteralLen`. -/
theorem asymptoticLe_prefixComplexity_selfDelimLiteralLen :
    Computability.AsymptoticLe Computability.prefixComplexity selfDelimLiteralLen := by
  obtain ⟨c, hc⟩ := prefixComplexity_le_length_add_two_log
  refine ⟨c, fun x ↦ ?_⟩
  have hlog : Nat.log2 x.length ≤ Nat.log2 (x.length + 1) := by
    by_cases hx : x.length = 0
    · simp [hx]
    · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le hx).trans (Nat.le_succ _))
  have h1 := hc x; rw [selfDelimLiteralLen_def]; omega

/-- Prefix-code literal length disproof (`AKC6.tex:1040-1044, 1333-1337`): unlike `C(x)`,
`K(x)` is NOT bounded by `x.length + c` for a uniform constant `c`. -/
theorem not_asymptoticLe_prefixComplexity_length :
    ¬ Computability.AsymptoticLe Computability.prefixComplexity List.length := by
  rintro ⟨c, hc⟩
  obtain ⟨X, hX⟩ := exists_isMartinLofRandom
  obtain ⟨N, hN⟩ :=
    isMartinLofRandom_iff_forall_exists_add_le_prefixComplexity_prefixWord.mp hX (c + 1)
  have hle := hc (prefixWord X N); have hge := hN N le_rfl
  rw [length_prefixWord] at hle; omega

end LosslessCodingAndLiteralCodes

section DeficiencyAndRejectionBounds

/-- Effective entropy deficiency `d_A^eff(x) = ℓ(x) * H(ν_{ℓ(x)}) - K_eff(x)`
(`eq:eff_deficiency_clean`). -/
noncomputable def effDeficiency (K_eff : List Bool → ℕ) (x : List Bool) : ℝ :=
  (x.length : ℝ) * empEntropy x - (K_eff x : ℝ)

/-- Definitional characterization of `effDeficiency`. -/
lemma effDeficiency_def (K_eff : List Bool → ℕ) (x : List Bool) :
    effDeficiency K_eff x = (x.length : ℝ) * empEntropy x - (K_eff x : ℝ) := by rfl

/-- Rejection region `R_m = {x : d_A^eff(x) ≥ m}` (`eq:reject_region_clean`). -/
def rejectionRegion (K_eff : List Bool → ℕ) (m : ℝ) : Set (List Bool) :=
  {x : List Bool | m ≤ effDeficiency K_eff x}

/-- Definitional characterization of `rejectionRegion`. -/
lemma rejectionRegion_def (K_eff : List Bool → ℕ) (m : ℝ) :
    rejectionRegion K_eff m = {x : List Bool | m ≤ effDeficiency K_eff x} := by rfl

/-- Membership characterization for `rejectionRegion K_eff m`. -/
@[simp] lemma mem_rejectionRegion_iff {K_eff : List Bool → ℕ} {m : ℝ} {x : List Bool} :
    x ∈ rejectionRegion K_eff m ↔ m ≤ effDeficiency K_eff x := by rfl

private lemma le_sub_iff_div_le_one_sub_div {k E m : ℝ} (hE : 0 < E) :
    m ≤ E - k ↔ k / E ≤ 1 - m / E := by
  rw [div_le_iff₀ hE, sub_mul, one_mul, div_mul_cancel₀ _ hE.ne']
  constructor <;> intro h <;> linarith

/-- Exact threshold equivalence (`eq:test_threshold_clean`): when `0 < x.length` and
`0 < empEntropy x`, `x ∈ rejectionRegion K_eff m` iff
`effNormalizedRatio K_eff x ≤ 1 - m / (ℓ(x) * H(ν_{ℓ(x)}))`. -/
theorem mem_rejectionRegion_iff_effNormalizedRatio_le {K_eff : List Bool → ℕ} {m : ℝ}
    {x : List Bool} (hx : 0 < x.length) (hent : 0 < empEntropy x) :
    x ∈ rejectionRegion K_eff m ↔
      effNormalizedRatio K_eff x ≤ 1 - m / ((x.length : ℝ) * empEntropy x) := by
  rw [mem_rejectionRegion_iff, effDeficiency_def, effNormalizedRatio_def]
  exact le_sub_iff_div_le_one_sub_div (mul_pos (Nat.cast_pos.mpr hx) hent)

private lemma two_rpow_neg_natCast (k : ℕ) : (2 : ℝ) ^ (-(k : ℝ)) = (2 : ℝ)⁻¹ ^ k := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]

private lemma card_filter_le_of_kraft {S : Finset (List Bool)} {f : List Bool → ℝ} {E : ℝ}
    (hpow : ∀ x ∈ S, (2 : ℝ) ^ (-E) ≤ f x) (hkraft : ∑ x ∈ S, f x ≤ 1) :
    (S.card : ℝ) ≤ (2 : ℝ) ^ E := by
  have hsum : (S.card : ℝ) * (2 : ℝ) ^ (-E) ≤ ∑ x ∈ S, f x := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hpow
  have hpos : (0 : ℝ) < (2 : ℝ) ^ E := Real.rpow_pos_of_pos (by norm_num) E
  have hmul := mul_le_mul_of_nonneg_right (hsum.trans hkraft) hpos.le
  rwa [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero,
    mul_one, one_mul] at hmul

private lemma sum_two_inv_pow_length_le_one (S : Finset (List Bool))
    {C : List Bool → List Bool} (hc : InformationTheory.IsPrefixFreeCode C) :
    ∑ x ∈ S, (2 : ℝ)⁻¹ ^ (C x).length ≤ 1 := by
  have hc_sub : InformationTheory.IsPrefixFreeCode (fun x : S ↦ C x.1) :=
    isPrefixFreeCode_iff_forall_prefix.mpr fun x₁ x₂ hpref ↦
      Subtype.ext (isPrefixFreeCode_iff_forall_prefix.mp hc x₁.1 x₂.1 hpref)
  have hk := hc_sub.sum_one_div_card_pow_length_le_one
  rw [Fintype.card_bool, Nat.cast_ofNat, one_div] at hk
  exact (Finset.sum_coe_sort S (fun x ↦ (2 : ℝ)⁻¹ ^ (C x).length)).symm.trans_le hk

private lemma sum_two_inv_pow_prefixComplexityCond_le_one (S : Finset (List Bool))
    (y : List Bool) :
    ∑ x ∈ S, (2 : ℝ)⁻¹ ^ Computability.prefixComplexityCond x y ≤ 1 :=
  ((summable_two_inv_pow_prefixComplexityCond y).sum_le_tsum S
    (fun _ _ ↦ pow_nonneg (by norm_num) _)).trans
    (tsum_real_two_inv_pow_prefixComplexityCond_le_one y)

private lemma card_filter_le_of_isPrefixFreeCode {S : Finset (List Bool)}
    {C : List Bool → List Bool} (hc : InformationTheory.IsPrefixFreeCode C) {E m : ℝ}
    (hE : ∀ x ∈ S, m ≤ E - ((C x).length : ℝ)) : (S.card : ℝ) ≤ (2 : ℝ) ^ (E - m) :=
  card_filter_le_of_kraft (fun x hx ↦
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hE x hx])).trans_eq
      (two_rpow_neg_natCast (C x).length))
    (sum_two_inv_pow_length_le_one S hc)

private lemma card_filter_le_of_dom_prefixCond {S : Finset (List Bool)} {K_eff : List Bool → ℕ}
    {c : ℕ} {E m : ℝ} {y : List Bool}
    (hdom : ∀ x ∈ S, Computability.prefixComplexityCond x y ≤ K_eff x + c)
    (hE : ∀ x ∈ S, m ≤ E - (K_eff x : ℝ)) :
    (S.card : ℝ) ≤ (2 : ℝ) ^ (c : ℝ) * (2 : ℝ) ^ (E - m) := by
  have hle := card_filter_le_of_kraft (E := (c : ℝ) + (E - m)) (fun x hx ↦ by
    have hK : (Computability.prefixComplexityCond x y : ℝ) ≤ (K_eff x : ℝ) + (c : ℝ) := by
      exact_mod_cast hdom x hx
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [hE x hx])).trans_eq
      (two_rpow_neg_natCast (Computability.prefixComplexityCond x y)))
    (sum_two_inv_pow_prefixComplexityCond_le_one S y)
  rwa [Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hle

private lemma mul_empEntropy_eq_of_mem_shellFinset {n k : ℕ} {x : List Bool}
    (hx : x ∈ shellFinset n k) :
    (x.length : ℝ) * empEntropy x =
      (n : ℝ) * InformationTheory.binEntropyBase2 ((k : ℝ) / n) := by
  obtain ⟨hlen, hw⟩ := mem_shellFinset_iff.mp hx
  rw [empEntropy_eq_binEntropyBase2, empProp_def, hlen, hw]

/-- Within any fixed shell `shellFinset n k`, at most `2^(n * h₂(k / n) - m)` words lie in the
rejection region of any prefix-free code `C` (`AKC6.tex:1396-1398`). -/
theorem card_shell_inter_rejectionRegion_le_of_isPrefixFreeCode
    {C : List Bool → List Bool} (hc : InformationTheory.IsPrefixFreeCode C) (n k : ℕ) (m : ℝ) :
    ((@Finset.filter (List Bool)
        (fun x ↦ x ∈ rejectionRegion (fun w ↦ (C w).length) m)
        (Classical.decPred _) (shellFinset n k)).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * InformationTheory.binEntropyBase2 ((k : ℝ) / n) - m) := by
  classical
  refine card_filter_le_of_isPrefixFreeCode hc fun x hx ↦ ?_
  obtain ⟨hsh, hdef⟩ := Finset.mem_filter.mp hx
  rwa [mem_rejectionRegion_iff, effDeficiency_def,
    mul_empEntropy_eq_of_mem_shellFinset hsh] at hdef

/-- Within any fixed shell `shellFinset n k`, at most `2^c * 2^(n * h₂(k / n) - m)` words lie in
the rejection region of any effective surrogate `K_eff` with `K(x) ≤ K_eff(x) + c`. -/
theorem card_shell_inter_rejectionRegion_le
    {K_eff : List Bool → ℕ} {c : ℕ} (hdom : ∀ x, Computability.prefixComplexity x ≤ K_eff x + c)
    (n k : ℕ) (m : ℝ) :
    ((@Finset.filter (List Bool) (fun x ↦ x ∈ rejectionRegion K_eff m)
        (Classical.decPred _) (shellFinset n k)).card : ℝ) ≤
      (2 : ℝ) ^ (c : ℝ) *
        (2 : ℝ) ^ ((n : ℝ) * InformationTheory.binEntropyBase2 ((k : ℝ) / n) - m) := by
  classical
  refine card_filter_le_of_dom_prefixCond (K_eff := K_eff) (y := [])
    (fun x _ ↦ ?_) fun x hx ↦ ?_
  · simpa [prefixComplexityCond_nil] using hdom x
  · obtain ⟨hsh, hdef⟩ := Finset.mem_filter.mp hx
    rwa [mem_rejectionRegion_iff, effDeficiency_def,
      mul_empEntropy_eq_of_mem_shellFinset hsh] at hdef

private lemma event_rejectionRegion_eq_biUnion (K_eff : List Bool → ℕ) (n : ℕ) (m : ℝ) :
    {ω : ℕ → Bool | Computability.prefixWord ω n ∈ rejectionRegion K_eff m} =
      ⋃ x ∈ @Finset.filter (List Bool) (fun x ↦ x ∈ rejectionRegion K_eff m)
          (Classical.decPred _) (stringsOfLength n), PiNat.wordCylinder x := by
  classical
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, mem_stringsOfLength,
    exists_prop]
  refine ⟨fun h ↦ ⟨prefixWord ω n, ⟨length_prefixWord ω n, h⟩,
    prefixWord_self_mem_wordCylinder ω n⟩, fun ⟨x, ⟨hlen, hx⟩, hmem⟩ ↦ ?_⟩
  have h' := mem_wordCylinder_iff_prefixWord.mp hmem; rw [hlen] at h'; rwa [h']

private lemma bernoulli_wordCylinder_toReal_le_two_rpow_neg_mul_empEntropy
    (p : unitInterval) {n : ℕ} (hn : 1 ≤ n) {x : List Bool} (hx : x.length = n) :
    (p : ℝ) ^ (x.count true) * (1 - (p : ℝ)) ^ (x.count false) ≤
      (2 : ℝ) ^ (-((x.length : ℝ) * empEntropy x)) := by
  have hprob := pow_mul_one_sub_pow_le_two_rpow_neg_binEntropyBase2
    (hx ▸ wordWeight_le_length x) hn p.2.1 p.2.2
  have hent : empEntropy x = InformationTheory.binEntropyBase2 ((wordWeight x : ℝ) / n) := by
    rw [empEntropy_eq_binEntropyBase2, empProp_def, hx]
  rw [(wordWeight_def x).symm, wordWeight_complement, hx, hent]; exact hprob

private lemma bernoulliHomMeasure_rejectionRegion_le_of_kraft {p : unitInterval}
    {K_eff : List Bool → ℕ} {n : ℕ} (hn : 1 ≤ n) {m B : ℝ} (hB : 0 ≤ B) {f : List Bool → ℝ}
    (hterm : ∀ x ∈ stringsOfLength n, x ∈ rejectionRegion K_eff m →
      (2 : ℝ) ^ (-((x.length : ℝ) * empEntropy x)) ≤ B * f x)
    (hkraft : ∀ S : Finset (List Bool), ∑ x ∈ S, f x ≤ 1) :
    ProbabilityTheory.bernoulliHomMeasure ℕ p
        {ω : ℕ → Bool | Computability.prefixWord ω n ∈ rejectionRegion K_eff m} ≤
      ENNReal.ofReal B := by
  classical
  let S := @Finset.filter (List Bool) (fun x ↦ x ∈ rejectionRegion K_eff m)
    (Classical.decPred _) (stringsOfLength n)
  rw [event_rejectionRegion_eq_biUnion]
  have hcyl : ∑ x ∈ S, ProbabilityTheory.bernoulliHomMeasure ℕ p (PiNat.wordCylinder x) =
      ENNReal.ofReal (∑ x ∈ S, (p : ℝ) ^ x.count true * (1 - (p : ℝ)) ^ x.count false) := by
    simp_rw [bernoulliHomMeasure_wordCylinder]; rw [← ENNReal.ofReal_sum_of_nonneg]
    exact fun x _ ↦ mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
  refine (measure_biUnion_finset_le S PiNat.wordCylinder).trans
    (hcyl ▸ ENNReal.ofReal_le_ofReal ?_)
  have hsum : ∑ x ∈ S, (p : ℝ) ^ x.count true * (1 - (p : ℝ)) ^ x.count false ≤
      ∑ x ∈ S, B * f x := Finset.sum_le_sum fun x hx ↦ by
    obtain ⟨hstr, hrej⟩ := Finset.mem_filter.mp hx
    exact (bernoulli_wordCylinder_toReal_le_two_rpow_neg_mul_empEntropy p hn
      (mem_stringsOfLength.mp hstr)).trans (hterm x hstr hrej)
  refine hsum.trans ?_; rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hkraft S) hB).trans_eq (mul_one B)

/-- Under any `Bernoulli(p)` measure (`1 ≤ n`), the rejection probability of any prefix-free code
`C` at threshold `m` is at most `2^(-m)` (`AKC6.tex:1398-1402`). -/
theorem bernoulliHomMeasure_rejectionRegion_le_of_isPrefixFreeCode
    (p : unitInterval) {C : List Bool → List Bool} (hc : InformationTheory.IsPrefixFreeCode C)
    {n : ℕ} (hn : 1 ≤ n) (m : ℝ) :
    ProbabilityTheory.bernoulliHomMeasure ℕ p
        {ω : ℕ → Bool |
          Computability.prefixWord ω n ∈ rejectionRegion (fun w ↦ (C w).length) m} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-m)) := by
  refine bernoulliHomMeasure_rejectionRegion_le_of_kraft hn (by positivity)
    (f := fun x ↦ (2 : ℝ)⁻¹ ^ (C x).length) (fun x _ hrej ↦ ?_)
    (fun S ↦ sum_two_inv_pow_length_le_one S hc)
  rw [mem_rejectionRegion_iff, effDeficiency_def] at hrej
  have hexp : -((x.length : ℝ) * empEntropy x) ≤ -m + -((C x).length : ℝ) := by linarith
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq
    (by rw [Real.rpow_add (by norm_num), two_rpow_neg_natCast])

/-- Under any `Bernoulli(p)` measure (`1 ≤ n`), any surrogate `K_eff` with `K(x) ≤ K_eff(x) + c`
has rejection probability at most `2^c * 2^(-m)` (`AKC6.tex:1398-1402`). -/
theorem bernoulliHomMeasure_rejectionRegion_le
    (p : unitInterval) {K_eff : List Bool → ℕ} {c : ℕ}
    (hdom : ∀ x, Computability.prefixComplexity x ≤ K_eff x + c)
    {n : ℕ} (hn : 1 ≤ n) (m : ℝ) :
    ProbabilityTheory.bernoulliHomMeasure ℕ p
        {ω : ℕ → Bool | Computability.prefixWord ω n ∈ rejectionRegion K_eff m} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (c : ℝ) * (2 : ℝ) ^ (-m)) := by
  refine bernoulliHomMeasure_rejectionRegion_le_of_kraft hn (by positivity)
    (f := fun x ↦ (2 : ℝ)⁻¹ ^ Computability.prefixComplexity x) (fun x _ hrej ↦ ?_)
    (fun S ↦ by
      simpa [prefixComplexityCond_nil] using sum_two_inv_pow_prefixComplexityCond_le_one S [])
  rw [mem_rejectionRegion_iff, effDeficiency_def] at hrej
  have hK : (Computability.prefixComplexity x : ℝ) ≤ (K_eff x : ℝ) + (c : ℝ) := by
    exact_mod_cast hdom x
  have hexp : -((x.length : ℝ) * empEntropy x) ≤
      ((c : ℝ) + (-m)) + -(Computability.prefixComplexity x : ℝ) := by linarith
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq
    (by rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), two_rpow_neg_natCast])

/-- Under any `Bernoulli(p)` measure (`1 ≤ n`), the rejection probability of the step-bounded
complexity `boundedPrefixComplexity t` at threshold `m` is at most `2^(-m)`. -/
theorem bernoulliHomMeasure_rejectionRegion_boundedPrefixComplexity_le
    (p : unitInterval) (t : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (m : ℝ) :
    ProbabilityTheory.bernoulliHomMeasure ℕ p
        {ω : ℕ → Bool | Computability.prefixWord ω n ∈
          rejectionRegion (boundedPrefixComplexity t) m} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-m)) := by
  simpa using bernoulliHomMeasure_rejectionRegion_le p (K_eff := boundedPrefixComplexity t)
    (c := 0) (fun x ↦ by simpa using prefixComplexity_le_boundedPrefixComplexity t x) hn m

/-- Effective conditional adjusted complexity `KA_eff(x | y) = K_eff(x | y) / H_emp(X | Y)`. -/
noncomputable def effAdjustedComplexityCond (K_eff : List Bool → List Bool → ℕ)
    (x y : List Bool) : ℝ := (K_eff x y : ℝ) / empCondEntropy x y

/-- Definitional characterization of `effAdjustedComplexityCond`. -/
lemma effAdjustedComplexityCond_def (K_eff : List Bool → List Bool → ℕ) (x y : List Bool) :
    effAdjustedComplexityCond K_eff x y = (K_eff x y : ℝ) / empCondEntropy x y := by rfl

/-- Effective conditional adjusted complexity is nonnegative. -/
lemma effAdjustedComplexityCond_nonneg (K_eff : List Bool → List Bool → ℕ) (x y : List Bool) :
    0 ≤ effAdjustedComplexityCond K_eff x y :=
  div_nonneg (Nat.cast_nonneg _) (empCondEntropy_nonneg x y)

/-- Effective conditional adjusted complexity vanishes when `x = []`. -/
@[simp] lemma effAdjustedComplexityCond_nil_left (K_eff : List Bool → List Bool → ℕ)
    (y : List Bool) : effAdjustedComplexityCond K_eff [] y = 0 := by
  simp [effAdjustedComplexityCond_def]

/-- Effective conditional adjusted complexity vanishes when `y = []`. -/
@[simp] lemma effAdjustedComplexityCond_nil_right (K_eff : List Bool → List Bool → ℕ)
    (x : List Bool) : effAdjustedComplexityCond K_eff x [] = 0 := by
  simp [effAdjustedComplexityCond_def]

/-- Effective conditional normalized ratio `R_eff(x | y) = K_eff(x | y) / (ℓ(x) * H_emp(X | Y))`
(`AKC6.tex:1291-1296, 1368-1371`). -/
noncomputable def effNormalizedRatioCond (K_eff : List Bool → List Bool → ℕ)
    (x y : List Bool) : ℝ := (K_eff x y : ℝ) / ((x.length : ℝ) * empCondEntropy x y)

/-- Definitional characterization of `effNormalizedRatioCond`. -/
lemma effNormalizedRatioCond_def (K_eff : List Bool → List Bool → ℕ) (x y : List Bool) :
    effNormalizedRatioCond K_eff x y =
      (K_eff x y : ℝ) / ((x.length : ℝ) * empCondEntropy x y) := by rfl

/-- Effective conditional normalized ratio is nonnegative. -/
lemma effNormalizedRatioCond_nonneg (K_eff : List Bool → List Bool → ℕ) (x y : List Bool) :
    0 ≤ effNormalizedRatioCond K_eff x y :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (empCondEntropy_nonneg x y))

/-- Effective conditional normalized ratio vanishes when `x = []`. -/
@[simp] lemma effNormalizedRatioCond_nil_left (K_eff : List Bool → List Bool → ℕ)
    (y : List Bool) : effNormalizedRatioCond K_eff [] y = 0 := by
  simp [effNormalizedRatioCond_def]

/-- Effective conditional normalized ratio vanishes when `y = []`. -/
@[simp] lemma effNormalizedRatioCond_nil_right (K_eff : List Bool → List Bool → ℕ)
    (x : List Bool) : effNormalizedRatioCond K_eff x [] = 0 := by
  simp [effNormalizedRatioCond_def]

/-- Exact scaling relation `KA_eff(x | y) = ℓ(x) * R_eff(x | y)`. -/
theorem effAdjustedComplexityCond_eq_length_mul_effNormalizedRatioCond
    (K_eff : List Bool → List Bool → ℕ) (x y : List Bool) :
    effAdjustedComplexityCond K_eff x y = (x.length : ℝ) * effNormalizedRatioCond K_eff x y := by
  rw [effAdjustedComplexityCond_def, effNormalizedRatioCond_def]
  exact div_eq_mul_div_mul fun hl ↦ by
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.cast_eq_zero.mp hl); simp

/-- `R_eff(x | y) = KA_eff(x | y) / ℓ(x)` for all binary words `x` and `y`. -/
theorem effNormalizedRatioCond_eq_effAdjustedComplexityCond_div_length
    (K_eff : List Bool → List Bool → ℕ) (x y : List Bool) :
    effNormalizedRatioCond K_eff x y = effAdjustedComplexityCond K_eff x y / x.length := by
  rw [effNormalizedRatioCond_def, effAdjustedComplexityCond_def, div_div,
    mul_comm (empCondEntropy x y)]

/-- Effective conditional entropy deficiency `d_A^eff(x | y) = ℓ(x) * H_emp(X | Y) - K_eff(x | y)`
(`AKC6.tex:1410-1414`). -/
noncomputable def effDeficiencyCond (K_eff : List Bool → List Bool → ℕ) (x y : List Bool) : ℝ :=
  (x.length : ℝ) * empCondEntropy x y - (K_eff x y : ℝ)

/-- Definitional characterization of `effDeficiencyCond`. -/
lemma effDeficiencyCond_def (K_eff : List Bool → List Bool → ℕ) (x y : List Bool) :
    effDeficiencyCond K_eff x y = (x.length : ℝ) * empCondEntropy x y - (K_eff x y : ℝ) := by rfl

/-- Conditional rejection region `{x : d_A^eff(x | y) ≥ m}` for fixed side information `y`. -/
def condRejectionRegion (K_eff : List Bool → List Bool → ℕ) (y : List Bool) (m : ℝ) :
    Set (List Bool) := {x : List Bool | m ≤ effDeficiencyCond K_eff x y}

/-- Definitional characterization of `condRejectionRegion`. -/
lemma condRejectionRegion_def (K_eff : List Bool → List Bool → ℕ) (y : List Bool) (m : ℝ) :
    condRejectionRegion K_eff y m = {x : List Bool | m ≤ effDeficiencyCond K_eff x y} := by rfl

/-- Membership characterization for `condRejectionRegion K_eff y m`. -/
@[simp] lemma mem_condRejectionRegion_iff {K_eff : List Bool → List Bool → ℕ} {y : List Bool}
    {m : ℝ} {x : List Bool} :
    x ∈ condRejectionRegion K_eff y m ↔ m ≤ effDeficiencyCond K_eff x y := by rfl

/-- Conditional threshold equivalence: when `0 < x.length` and `0 < empCondEntropy x y`,
`x ∈ condRejectionRegion K_eff y m` iff
`effNormalizedRatioCond K_eff x y ≤ 1 - m / (ℓ(x) * H_emp(X | Y))`. -/
theorem mem_condRejectionRegion_iff_effNormalizedRatioCond_le
    {K_eff : List Bool → List Bool → ℕ} {y : List Bool} {m : ℝ} {x : List Bool}
    (hx : 0 < x.length) (hent : 0 < empCondEntropy x y) :
    x ∈ condRejectionRegion K_eff y m ↔
      effNormalizedRatioCond K_eff x y ≤ 1 - m / ((x.length : ℝ) * empCondEntropy x y) := by
  rw [mem_condRejectionRegion_iff, effDeficiencyCond_def, effNormalizedRatioCond_def]
  exact le_sub_iff_div_le_one_sub_div (mul_pos (Nat.cast_pos.mpr hx) hent)

private lemma empCondEntropy_eq_of_mem_condShellFinset {x₀ y x : List Bool}
    (h : x₀.length = y.length) (hx : x ∈ condShellFinset x₀ y) :
    empCondEntropy x y = empCondEntropy x₀ y := by
  obtain ⟨hxlen, hcnt⟩ := mem_condShellFinset_iff.mp hx
  by_cases hpos : 0 < x₀.length
  · have hxf : ∀ a b : Bool, empJointFreq x y a b = empJointFreq x₀ y a b := fun a b ↦ by
      rw [empJointFreq_def, empJointFreq_def, hcnt a b, hxlen, h]
    have hmy : ∀ b : Bool, empMarginalY x y b = empMarginalY x₀ y b := fun b ↦ by
      simp_rw [empMarginalY_def, hxf]
    rw [empCondEntropy_eq_sum hxlen (by omega), empCondEntropy_eq_sum h hpos]
    simp_rw [empCondFreq_def, hmy, hxf]
  · obtain rfl := List.eq_nil_of_length_eq_zero (by omega : x.length = 0)
    obtain rfl := List.eq_nil_of_length_eq_zero (by omega : x₀.length = 0); rfl

/-- Within `condShellFinset x₀ y` (`x₀.length = y.length`), at most `2^(ℓ(x₀) * H_emp(X | Y) - m)`
words lie in the rejection region of a fiber-wise prefix-free code `C`. -/
theorem card_condShell_inter_rejectionRegion_le_of_isPrefixFreeCode
    {x₀ y : List Bool} (h : x₀.length = y.length) {C : List Bool → List Bool → List Bool}
    (hc : InformationTheory.IsPrefixFreeCode (fun w ↦ C w y)) (m : ℝ) :
    ((@Finset.filter (List Bool)
        (fun x ↦ x ∈ condRejectionRegion (fun w u ↦ (C w u).length) y m)
        (Classical.decPred _) (condShellFinset x₀ y)).card : ℝ) ≤
      (2 : ℝ) ^ ((x₀.length : ℝ) * empCondEntropy x₀ y - m) := by
  classical
  refine card_filter_le_of_isPrefixFreeCode hc fun x hx ↦ ?_
  obtain ⟨hsh, hdef⟩ := Finset.mem_filter.mp hx
  rwa [mem_condRejectionRegion_iff, effDeficiencyCond_def,
    (mem_condShellFinset_iff.mp hsh).1.trans h.symm,
    empCondEntropy_eq_of_mem_condShellFinset h hsh] at hdef

/-- Within `condShellFinset x₀ y` (`x₀.length = y.length`), at most
`2^c * 2^(ℓ(x₀) * H_emp(X | Y) - m)` words lie in the rejection region of `K_eff`. -/
theorem card_condShell_inter_rejectionRegion_le
    {x₀ y : List Bool} (h : x₀.length = y.length) {K_eff : List Bool → List Bool → ℕ} {c : ℕ}
    (hdom : ∀ x, Computability.prefixComplexityCond x y ≤ K_eff x y + c) (m : ℝ) :
    ((@Finset.filter (List Bool) (fun x ↦ x ∈ condRejectionRegion K_eff y m)
        (Classical.decPred _) (condShellFinset x₀ y)).card : ℝ) ≤
      (2 : ℝ) ^ (c : ℝ) * (2 : ℝ) ^ ((x₀.length : ℝ) * empCondEntropy x₀ y - m) := by
  classical
  refine card_filter_le_of_dom_prefixCond (K_eff := fun w ↦ K_eff w y) (y := y)
    (fun x _ ↦ hdom x) fun x hx ↦ ?_
  obtain ⟨hsh, hdef⟩ := Finset.mem_filter.mp hx
  rwa [mem_condRejectionRegion_iff, effDeficiencyCond_def,
    (mem_condShellFinset_iff.mp hsh).1.trans h.symm,
    empCondEntropy_eq_of_mem_condShellFinset h hsh] at hdef

/-- Effective mutual adjusted complexity `KA_eff(x : y) = I_eff(x : y) / I_emp(X; Y)`
(`AKC6.tex:1368-1371`). -/
noncomputable def effAdjustedMutualComplexity (I_eff : List Bool → List Bool → ℤ)
    (x y : List Bool) : ℝ := (I_eff x y : ℝ) / empMutualInfo x y

/-- Definitional characterization of `effAdjustedMutualComplexity`. -/
lemma effAdjustedMutualComplexity_def (I_eff : List Bool → List Bool → ℤ) (x y : List Bool) :
    effAdjustedMutualComplexity I_eff x y = (I_eff x y : ℝ) / empMutualInfo x y := by rfl

end DeficiencyAndRejectionBounds

section FiniteExamplesAndAlternatingContrast

/-- Periodic alternating binary word `0101...` of length `n`. -/
def alternatingWord (n : ℕ) : List Bool := (List.range n).map (fun i ↦ decide (i % 2 = 1))

/-- Definitional characterization of `alternatingWord`. -/
lemma alternatingWord_def (n : ℕ) :
    alternatingWord n = (List.range n).map (fun i ↦ decide (i % 2 = 1)) := by rfl

/-- The alternating word of length `0` is empty. -/
@[simp] lemma alternatingWord_nil : alternatingWord 0 = [] := by simp [alternatingWord_def]

/-- Length of `alternatingWord n` is `n`. -/
@[simp] lemma alternatingWord_length (n : ℕ) : (alternatingWord n).length = n := by
  simp [alternatingWord_def]

/-- Hamming weight of `alternatingWord (2 * m)` is `m`. -/
@[simp] lemma alternatingWord_weight_two_mul (m : ℕ) :
    wordWeight (alternatingWord (2 * m)) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : alternatingWord (2 * (m + 1)) = alternatingWord (2 * m) ++ [false, true] := by
      rw [alternatingWord_def, alternatingWord_def, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        List.range_succ, List.map_append, List.range_succ, List.map_append, List.map_singleton,
        List.map_singleton, List.append_assoc,
        show decide ((2 * m) % 2 = 1) = false by rw [Nat.mul_mod_right]; decide,
        show decide ((2 * m + 1) % 2 = 1) = true by rw [Nat.add_mod, Nat.mul_mod_right]; decide]
      rfl
    rw [hsplit, wordWeight_append, ih, wordWeight_cons, wordWeight_cons, wordWeight_nil]; simp

/-- Empirical proportion of `true` bits in `alternatingWord (2 * m)` (`0 < m`) is `1 / 2`. -/
lemma alternatingWord_empProp_two_mul {m : ℕ} (hm : 0 < m) :
    empProp (alternatingWord (2 * m)) = 1 / 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  rw [empProp_def, alternatingWord_weight_two_mul, alternatingWord_length]; push_cast
  field_simp [hm_ne]

/-- Empirical entropy of `alternatingWord (2 * m)` (`0 < m`) is `1` bit (`AKC6.tex:1006-1007`). -/
lemma alternatingWord_empEntropy_two_mul {m : ℕ} (hm : 0 < m) :
    empEntropy (alternatingWord (2 * m)) = 1 := by
  rw [empEntropy_eq_binEntropyBase2, alternatingWord_empProp_two_mul hm, binEntropyBase2_eq_logb]
  have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hlog]; ring

private lemma bodd_eq_decide_mod_two (i : ℕ) : Nat.bodd i = decide (i % 2 = 1) := by
  induction i with
  | zero => rfl
  | succ n ih =>
    rw [Nat.bodd_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, Nat.add_mod]

/-- Prefix-free Kolmogorov complexity of `alternatingWord n` is `O(log₂ n)`
(`AKC6.tex:1007-1008`). -/
theorem prefixComplexity_alternatingWord_le :
    ∃ c : ℕ, ∀ n : ℕ,
      Computability.prefixComplexity (alternatingWord n) ≤ 2 * Nat.log2 n + c := by
  have hcomp : Computable (fun u : List Bool ↦ alternatingWord u.length) :=
    ((Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
        (Primrec.nat_bodd.comp Primrec.snd).to₂).of_eq fun u ↦ by
      rw [alternatingWord_def]
      exact List.map_congr_left fun i _ ↦ bodd_eq_decide_mod_two i).to_comp
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_map_le hcomp
  obtain ⟨c₂, hc₂⟩ := prefixComplexityNat_le_two_log
  refine ⟨c₂ + c₁, fun n ↦ ?_⟩
  have h1 := hc₁ (natAsString n); rw [length_natAsString, ← prefixComplexityNat_def] at h1
  have h2 := hc₂ n; omega

/-- Adjusted complexity of `alternatingWord (2 * m)` (`0 < m`) is `O(log₂ (2 * m))`
(`AKC6.tex:1005-1011`). -/
theorem adjustedComplexity_alternatingWord_two_mul_le :
    ∃ c : ℕ, ∀ m : ℕ, 0 < m →
      adjustedComplexity (alternatingWord (2 * m)) ≤ 2 * (Nat.log2 (2 * m) : ℝ) + (c : ℝ) := by
  obtain ⟨c, hc⟩ := prefixComplexity_alternatingWord_le
  refine ⟨c, fun m hm ↦ ?_⟩
  rw [adjustedComplexity_def, alternatingWord_empEntropy_two_mul hm, div_one]
  exact_mod_cast hc (2 * m)

private lemma div_bounds_of_mem_Icc {z c l u : ℝ} (hl : 0 < l) (hlc : l ≤ c) (hcu : c ≤ u) :
    min (z / l) (z / u) ≤ z / c ∧ z / c ≤ max (z / l) (z / u) := by
  rcases le_total 0 z with hz | hz
  · exact ⟨(min_le_right _ _).trans (div_le_div_of_nonneg_left hz (hl.trans_le hlc) hcu),
      (div_le_div_of_nonneg_left hz hl hlc).trans (le_max_left _ _)⟩
  · have h1 := div_le_div_of_nonneg_left (neg_nonneg.mpr hz) (hl.trans_le hlc) hcu
    have h2 := div_le_div_of_nonneg_left (neg_nonneg.mpr hz) hl hlc
    simp_rw [neg_div] at h1 h2
    exact ⟨(min_le_left _ _).trans (by linarith),
      (by linarith : z / c ≤ z / u).trans (le_max_right _ _)⟩

private lemma logb2_bounds_of_pow {u : ℝ} (hu : 0 < u) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (k : ℝ) / m +
        min ((1 - (u ^ m / (2 : ℝ) ^ k)⁻¹) / ((m : ℝ) * 0.6931471803))
          ((1 - (u ^ m / (2 : ℝ) ^ k)⁻¹) / ((m : ℝ) * 0.6931471808)) ≤ Real.logb 2 u ∧
      Real.logb 2 u ≤ (k : ℝ) / m +
        max ((u ^ m / (2 : ℝ) ^ k - 1) / ((m : ℝ) * 0.6931471803))
          ((u ^ m / (2 : ℝ) ^ k - 1) / ((m : ℝ) * 0.6931471808)) := by
  let x := u ^ m / (2 : ℝ) ^ k
  have hxpos : 0 < x := div_pos (pow_pos hu m) (pow_pos (by norm_num) k)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : Real.logb 2 u = (k : ℝ) / m + Real.log x / ((m : ℝ) * Real.log 2) := by
    have hlogx : Real.log x = (m : ℝ) * Real.log u - (k : ℝ) * Real.log 2 := by
      rw [Real.log_div (pow_pos hu m).ne' (pow_pos (by norm_num) k).ne',
        Real.log_pow, Real.log_pow]
    rw [Real.logb, hlogx]; field_simp [hm_pos.ne', hl2_pos.ne']; ring
  have hhl := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hm_pos.le
  have hhu := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hm_pos.le
  have hb1 := (div_bounds_of_mem_Icc (z := 1 - x⁻¹) (by positivity) hhl hhu).1.trans
    (div_le_div_of_nonneg_right (Real.one_sub_inv_le_log_of_pos hxpos)
      (mul_pos hm_pos hl2_pos).le)
  have hb2 := (div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hxpos)
      (mul_pos hm_pos hl2_pos).le).trans
    (div_bounds_of_mem_Icc (z := x - 1) (by positivity) hhl hhu).2
  rw [hlogb]; exact ⟨by linarith, by linarith⟩

private lemma binEntropyBase2_eq_inv_logb (p : ℝ) :
    InformationTheory.binEntropyBase2 p =
      p * Real.logb 2 p⁻¹ + (1 - p) * Real.logb 2 (1 - p)⁻¹ := by
  rw [binEntropyBase2_eq_logb, Real.logb_inv, Real.logb_inv]; ring

/-- Section 6 balanced vs. imbalanced shell entropies at `n = 1000` (`AKC6.tex:979-988`):
`h₂(0.5) = 1` and `h₂(0.1) ∈ (0.468, 0.470)`. -/
theorem balanced_vs_imbalanced_entropy_bounds :
    InformationTheory.binEntropyBase2 (500 / 1000 : ℝ) = 1 ∧
      (0.468 < InformationTheory.binEntropyBase2 (100 / 1000 : ℝ) ∧
        InformationTheory.binEntropyBase2 (100 / 1000 : ℝ) < 0.470) := by
  have hbal : InformationTheory.binEntropyBase2 (500 / 1000 : ℝ) = 1 := by
    rw [show (500 / 1000 : ℝ) = 1 / 2 by norm_num, binEntropyBase2_eq_logb,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show Real.logb 2 (1 / 2 : ℝ) = -1 by
        rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]]; ring
  have h10 := logb2_bounds_of_pow (u := (10 : ℝ)) (by norm_num) (m := 3) (by norm_num) 10
  have h10_9 := logb2_bounds_of_pow (u := (10 / 9 : ℝ)) (by norm_num) (m := 6) (by norm_num) 1
  have himb : InformationTheory.binEntropyBase2 (100 / 1000 : ℝ) =
      (1 / 10 : ℝ) * Real.logb 2 (10 : ℝ) + (9 / 10 : ℝ) * Real.logb 2 (10 / 9 : ℝ) := by
    rw [binEntropyBase2_eq_inv_logb]; norm_num
  norm_num at h10 h10_9; refine ⟨hbal, ?_, ?_⟩ <;> rw [himb] <;> linarith

private lemma choose_35_9_eq : (35 : ℕ).choose 9 = 70607460 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose 35 9
  rw [show (35 : ℕ).descFactorial 9 = 25622035084800 by
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero],
    show Nat.factorial 9 = 362880 by decide] at h; omega

private lemma empEntropy_exampleWordX_bounds :
    0.821 < empEntropy exampleWordX ∧ empEntropy exampleWordX < 0.824 := by
  have h35_9 := logb2_bounds_of_pow (u := (35 / 9 : ℝ)) (by norm_num) (m := 1) (by norm_num) 2
  have h35_26 := logb2_bounds_of_pow (u := (35 / 26 : ℝ)) (by norm_num) (m := 5) (by norm_num) 2
  have hemp : empEntropy exampleWordX =
      (9 / 35 : ℝ) * Real.logb 2 (35 / 9 : ℝ) + (26 / 35 : ℝ) * Real.logb 2 (35 / 26 : ℝ) := by
    rw [empEntropy_eq_binEntropyBase2, empProp_def, exampleWordX_length, exampleWordX_weight,
      binEntropyBase2_eq_inv_logb]; norm_num
  norm_num at h35_9 h35_26; rw [hemp]; exact ⟨by linarith, by linarith⟩

/-- Section 6 combinatorial shell normalized rate for `exampleWordX` (`AKC6.tex:1091`):
`(log₂ C(35, 9) + log₂ 35) / (35 * H(ν_35)) ∈ (1.08, 1.10)`. -/
theorem combShell_exampleWordX_bounds :
    (Real.logb 2 (exampleWordX.length.choose (wordWeight exampleWordX) : ℝ) +
        Real.logb 2 (exampleWordX.length : ℝ)) /
      ((exampleWordX.length : ℝ) * empEntropy exampleWordX) ∈ Set.Ioo 1.08 1.10 := by
  obtain ⟨hH_lo, hH_hi⟩ := empEntropy_exampleWordX_bounds
  have h35 := logb2_bounds_of_pow (u := (35 : ℝ)) (by norm_num) (m := 1) (by norm_num) 5
  have hrem := logb2_bounds_of_pow
    (u := (70607460 / 67108864 : ℝ)) (by norm_num) (m := 1) (by norm_num) 0
  have hlogC : Real.logb 2 ((35 : ℕ).choose 9 : ℝ) =
      26 + Real.logb 2 (70607460 / 67108864 : ℝ) := by
    have hmul : ((35 : ℕ).choose 9 : ℝ) = (2 : ℝ) ^ (26 : ℕ) * (70607460 / 67108864 : ℝ) := by
      rw [choose_35_9_eq,
        show (2 : ℝ) ^ (26 : ℕ) = (2 : ℝ) ^ 10 * (2 : ℝ) ^ 10 * (2 : ℝ) ^ 6 by ring]; norm_num
    rw [hmul, Real.logb_mul (by positivity) (by norm_num), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
  norm_num at h35 hrem
  have hden_pos : 0 < (exampleWordX.length : ℝ) * empEntropy exampleWordX := by
    rw [exampleWordX_length, Nat.cast_ofNat]; linarith
  rw [Set.mem_Ioo, lt_div_iff₀ hden_pos, div_lt_iff₀ hden_pos,
    exampleWordX_length, exampleWordX_weight, hlogC, Nat.cast_ofNat]
  exact ⟨by linarith, by linarith⟩

/-- Section 6 unconditional finite-word verification for `exampleWordX` (`AKC6.tex:1080-1093`):
`H(ν_35) ∈ (0.82, 0.83)`, `35 * H(ν_35) ∈ (28.7, 28.85)`, `R_len(x) ∈ (1.21, 1.23)`,
`1 - 5 / (35 * H(ν_35)) ∈ (0.82, 0.83)`, and the combinatorial shell rate lies in
`(1.08, 1.10)`. -/
theorem exampleWordX_uncond_bounds :
    (0.82 < empEntropy exampleWordX ∧ empEntropy exampleWordX < 0.83) ∧
      (28.7 < 35 * empEntropy exampleWordX ∧ 35 * empEntropy exampleWordX < 28.85) ∧
      (1.21 < effNormalizedRatio List.length exampleWordX ∧
        effNormalizedRatio List.length exampleWordX < 1.23) ∧
      (0.82 < 1 - (5 : ℝ) / (35 * empEntropy exampleWordX) ∧
        1 - (5 : ℝ) / (35 * empEntropy exampleWordX) < 0.83) ∧
      (Real.logb 2 (exampleWordX.length.choose (wordWeight exampleWordX) : ℝ) +
          Real.logb 2 (exampleWordX.length : ℝ)) /
        ((exampleWordX.length : ℝ) * empEntropy exampleWordX) ∈ Set.Ioo 1.08 1.10 := by
  obtain ⟨hH_lo, hH_hi⟩ := empEntropy_exampleWordX_bounds
  have hden_pos : 0 < 35 * empEntropy exampleWordX := by linarith
  have h5_lo : 0.17 < (5 : ℝ) / (35 * empEntropy exampleWordX) :=
    (lt_div_iff₀ hden_pos).mpr (by linarith)
  have h5_hi : (5 : ℝ) / (35 * empEntropy exampleWordX) < 0.18 :=
    (div_lt_iff₀ hden_pos).mpr (by linarith)
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨?_, ?_⟩,
    ⟨by linarith, by linarith⟩, combShell_exampleWordX_bounds⟩ <;>
    rw [effNormalizedRatio_def, exampleWordX_length, Nat.cast_ofNat]
  · rw [lt_div_iff₀ hden_pos]; linarith
  · rw [div_lt_iff₀ hden_pos]; linarith

end FiniteExamplesAndAlternatingContrast

end Papers.arxiv_2512_21193

end
