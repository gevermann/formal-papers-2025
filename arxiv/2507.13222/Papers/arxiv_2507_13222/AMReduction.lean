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

public import Papers.arxiv_2507_13222.Complexity
public import Papers.arxiv_2507_13222.ConceptClass
public import Papers.arxiv_2507_13222.SampleBuilder
public import Papers.arxiv_2507_13222.Universal

import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arthur–Merlin Reductions from Few-Sample PAC Learning (`NP-hardness.tex`)

Formalizes the core algorithmic reduction of `NP-hardness.tex` (`arXiv:2507.13222`) together with
shared machinery reused by `NPHardness.lean` and `UniformDistribution.lean`:

* `eccErrorConst E = E.errFrac / 2`: error-tolerance constant handling arbitrary (not necessarily
  power-of-two) codeword lengths `E.rateConst * ℓ n`.
* `queryCodeword` and `computableInO_queryCodeword`: linear-in-codeword-length hypothesis querying
  via `ComputableInO.iterate`.
* `failProb_of_uniform_map` and `hammingDistList_enc_queryCodeword_le`: probability-to-counting and
  Hamming-decoding bridges shared with the uniform-distribution extension.
* **Lemma `claim:nondeterministic-reduction`** (`claim_nondeterministic_reduction`),
  **Lemma `lem:one curve lower bounds the other`** (`lem_one_curve_lower_bounds_the_other`), and
  **Corollary `cor:randomized reduction`** (`cor_randomized_reduction`): exact-`m(n)` AM protocols
  and one-sided randomized simulations for `L ∈ NTIME(t(n), p(n))`.
* `claim_nondeterministic_reduction_of_le` and `cor_randomized_reduction_of_le`: clocked universal
  variant eliminating any computability hypothesis on `alg.samples` whenever `alg.samples n ≤ m n`
  for unary-computable `m` and `T n ≤ B n` for binary-computable `B`.
-/

public section

namespace Papers.arxiv_2507_13222

open Cslib Cslib.BitString Cslib.Complexity Cslib.MachineLearning Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal Finset
open scoped ENNReal NNReal

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Error constant, arithmetic/encoding helpers, and `queryCodeword` -/

/-- Effective learning error constant `ε* = E.errFrac / 2`, accounting for index-space rounding
`E.rateConst * ℓ n < 2 ^ idxBits E ℓ n ≤ 2 * (E.rateConst * ℓ n)` when `ℓ n ≥ 1`. -/
@[expose] noncomputable def eccErrorConst (E : EfficientBinaryECC) : ℝ :=
  (E.errFrac : ℝ) / 2

theorem eccErrorConst_eq (E : EfficientBinaryECC) : eccErrorConst E = (E.errFrac : ℝ) / 2 := rfl

theorem eccErrorConst_pos (E : EfficientBinaryECC) : 0 < eccErrorConst E := by
  unfold eccErrorConst
  have h : (0 : ℝ) < (E.errFrac : ℝ) := Rat.cast_pos.mpr E.errFrac_pos
  linarith

/-- Any polynomial in `log₂ (x + 1) + 2` is linearly dominated by `x + 1`. -/
theorem exists_pow_log_le_mul (d : ℕ) :
    ∃ C : ℕ, ∀ x : ℕ, (Nat.log 2 (x + 1) + 2) ^ d ≤ C * (x + 1) := by
  obtain ⟨cA, hcA⟩ := PolynomiallyBounded.exists_le_mul_two_pow
    (p := fun u => (u + 2) ^ d) (by fun_prop)
  refine ⟨cA, fun x => (hcA (Nat.log 2 (x + 1))).trans ?_⟩
  exact Nat.mul_le_mul_left cA (Nat.pow_log_le_self 2 (Nat.succ_ne_zero x))

/-- Multiplication by a fixed constant `c : ℕ` on unary integers in strict linear time `O(n)`. -/
theorem computableInO_const_mul_unary (c : ℕ) :
    ComputableInO (fun n : ℕ => c * n) encUnary encUnary (fun n => n) (fun n => n) := by
  induction c with
  | zero =>
    simpa only [Nat.zero_mul, encUnary_apply, List.length_replicate] using
      ComputableInO.const (encIn := encUnary) (encMid := encUnary) 0
  | succ c ih =>
    have hid : ComputableInO (fun n : ℕ => n) encUnary encUnary (fun n => n) (fun n => n) :=
      (ComputableInO.of_eq (f := fun n : ℕ => n) (encIn := encUnary) (encMid := encUnary)
        fun _ => rfl).mono 1 (fun n => by simp) (fun n => by simp)
    refine (ih.append hid (encOut := encUnary) (g := fun n => (c + 1) * n) fun n => by
      simp only [encUnary_apply, Nat.succ_mul, List.replicate_add]).mono 2
      (fun n => by omega) (fun n => by omega)

/-- Fast multiplication of two unary integers `(s, k) ↦ s * k` via binary multiplication: runs in
`O(s + k + s * k + ((encNat s).length + (encNat k).length + 2) ^ d)`. -/
theorem computableInO_unary_mul_fast :
    ∃ d : ℕ,
      ComputableInO (fun p : ℕ × ℕ => p.1 * p.2) (encPair encUnary encUnary) encUnary
        (fun p => p.1 + p.2 + p.1 * p.2 + ((encNat p.1).length + (encNat p.2).length + 2) ^ d)
        (fun p => p.1 + p.2 + p.1 * p.2 + ((encNat p.1).length + (encNat p.2).length + 2) ^ d) := by
  obtain ⟨dm, em, hmul⟩ := ComputableInPolyTime.binary_mul.exists_degree
  set d := max dm em
  have h1 := ComputableInO.unaryToNat.comp (ComputableInO.fst encUnary encUnary)
  have h2 := ComputableInO.unaryToNat.comp (ComputableInO.snd encUnary encUnary)
  have hprod := (hmul.inO.comp (h1.prod h2))
  have hres := ComputableInO.natToUnary.comp hprod
  refine ⟨d, hres.mono (3 ^ d * 10 + 20) (fun ⟨s, k⟩ => ?_) (fun ⟨s, k⟩ => ?_)⟩
  all_goals
    simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate]
    have hpow_le : (2 * (encNat s).length + 1 + (encNat k).length + 1) ^ dm ≤
        3 ^ d * ((encNat s).length + (encNat k).length + 2) ^ d := by
      have hbase : 2 * (encNat s).length + 1 + (encNat k).length + 1 ≤
          3 * ((encNat s).length + (encNat k).length + 2) := by omega
      calc (2 * (encNat s).length + 1 + (encNat k).length + 1) ^ dm
          ≤ (3 * ((encNat s).length + (encNat k).length + 2)) ^ dm := Nat.pow_le_pow_left hbase dm
        _ ≤ (3 * ((encNat s).length + (encNat k).length + 2)) ^ d :=
            Nat.pow_le_pow_right (by omega) (le_max_left ..)
        _ = 3 ^ d * ((encNat s).length + (encNat k).length + 2) ^ d := Nat.mul_pow ..
    have hpow_le2 : (2 * (encNat s).length + 1 + (encNat k).length + 1) ^ em ≤
        3 ^ d * ((encNat s).length + (encNat k).length + 2) ^ d := by
      have hbase : 2 * (encNat s).length + 1 + (encNat k).length + 1 ≤
          3 * ((encNat s).length + (encNat k).length + 2) := by omega
      calc (2 * (encNat s).length + 1 + (encNat k).length + 1) ^ em
          ≤ (3 * ((encNat s).length + (encNat k).length + 2)) ^ em := Nat.pow_le_pow_left hbase em
        _ ≤ (3 * ((encNat s).length + (encNat k).length + 2)) ^ d :=
            Nat.pow_le_pow_right (by omega) (le_max_right ..)
        _ = 3 ^ d * ((encNat s).length + (encNat k).length + 2) ^ d := Nat.mul_pow ..
    have h3d : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by decide)
    have hmul_le : 3 ^ d * ((encNat s).length + (encNat k).length + 2) ^ d ≤
        (3 ^ d * 10 + 20) * ((encNat s).length + (encNat k).length + 2) ^ d :=
      Nat.mul_le_mul_right _ (by omega)
    have hlin_le : 10 * (s + k + s * k + 1) ≤ (3 ^ d * 10 + 20) * (s + k + s * k + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hsplit : (3 ^ d * 10 + 20) * (s + k + s * k +
        ((encNat s).length + (encNat k).length + 2) ^ d + 1) =
        (3 ^ d * 10 + 20) * (s + k + s * k + 1) +
        (3 ^ d * 10 + 20) * ((encNat s).length + (encNat k).length + 2) ^ d := by ring
    omega

/-- Evaluate `evalHyp` on the `R` indexed queries `pref ++ binaryWord kIdx i ++ suf` for
`i = 0, ..., R - 1`, returning the `R`-bit noisy codeword. -/
@[expose] def queryCodeword (evalHyp : (ℕ × List Bool) × List Bool → Bool)
    (n R kIdx : ℕ) (h pref suf : List Bool) : List Bool :=
  (List.range R).map fun i => evalHyp ((n, h), pref ++ BitString.binaryWord kIdx i ++ suf)

theorem length_queryCodeword (evalHyp : (ℕ × List Bool) × List Bool → Bool)
    (n R kIdx : ℕ) (h pref suf : List Bool) :
    (queryCodeword evalHyp n R kIdx h pref suf).length = R := by
  simp [queryCodeword]

theorem getElem_queryCodeword (evalHyp : (ℕ × List Bool) × List Bool → Bool)
    (n R kIdx : ℕ) (h pref suf : List Bool) {i : ℕ} (hi : i < R) :
    (queryCodeword evalHyp n R kIdx h pref suf)[i]'(by rw [length_queryCodeword]; exact hi) =
      evalHyp ((n, h), pref ++ BitString.binaryWord kIdx i ++ suf) := by
  simp [queryCodeword]

private theorem length_binaryWord_le (w a : ℕ) :
    (BitString.binaryWord w a).length ≤ w + (encNat a).length := by
  simp only [BitString.binaryWord, List.length_append, List.length_replicate, List.length_reverse,
    encNat_apply]
  omega

private theorem length_encNat_mono {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  simp only [encNat_apply]
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

/-- Linear-in-`R` `ComputableInO` certificate for `queryCodeword`: iterates `R` times via
`ComputableInO.iterate`, paying `O((R + 1) * (|input| + R + (kIdx + log R)^d + max_{i ≤ R} Te))`. -/
theorem computableInO_queryCodeword
    {evalHyp : (ℕ × List Bool) × List Bool → Bool}
    {Te Se : ((ℕ × List Bool) × List Bool) → ℕ}
    (hEval : ComputableInO evalHyp encEvalIn encBool Te Se) :
    ∃ d : ℕ,
      let encQ := encPair encNat (encPair (encPair encUnary encBits)
        (encPair encUnary (encPair encBits encBits)))
      let TeSup := fun q : ℕ × ((ℕ × List Bool) × (ℕ × (List Bool × List Bool))) =>
        (Finset.range (q.1 + 1)).sup fun i =>
          Te ((q.2.1.1, q.2.1.2), q.2.2.2.1 ++ BitString.binaryWord q.2.2.1 i ++ q.2.2.2.2)
      let T := fun q : ℕ × ((ℕ × List Bool) × (ℕ × (List Bool × List Bool))) =>
        (q.1 + 1) * ((encQ q).length + q.1 + (q.2.2.1 + (encNat q.1).length + 2) ^ d + TeSup q)
      ComputableInO
        (fun q : ℕ × ((ℕ × List Bool) × (ℕ × (List Bool × List Bool))) =>
          queryCodeword evalHyp q.2.1.1 q.1 q.2.2.1 q.2.1.2 q.2.2.2.1 q.2.2.2.2)
        encQ encBits T T := by
  have hEval' : ComputableInO evalHyp encEvalIn encBool Te Te := computableInO_space_le_time hEval
  let encCfg := encPair (encPair encUnary encBits) (encPair encUnary (encPair encBits encBits))
  let encQ := encPair encNat encCfg
  let encSt := encPair encCfg (encPair encNat encBits)
  let CfgTy := (ℕ × List Bool) × (ℕ × (List Bool × List Bool))
  let StTy := CfgTy × (ℕ × List Bool)
  let step : StTy → StTy := fun s =>
    let cfg := s.1
    let i := s.2.1
    let acc := s.2.2
    let x := cfg.2.2.1 ++ BitString.binaryWord cfg.2.1 i ++ cfg.2.2.2
    (cfg, (i + 1, acc ++ [evalHyp (cfg.1, x)]))
  have hiter_eq : ∀ (cfg : CfgTy) (j : ℕ),
      step^[j] (cfg, (0, [])) =
        (cfg, (j, queryCodeword evalHyp cfg.1.1 j cfg.2.1 cfg.1.2 cfg.2.2.1 cfg.2.2.2)) := by
    intro cfg j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [step, queryCodeword, List.range_succ, List.map_append, List.map_singleton]
  obtain ⟨dbw, ebw, hbw_deg⟩ :=
    (binaryWord_polyTime (ComputableInPolyTime.fst encUnary encNat)
      (ComputableInPolyTime.snd encUnary encNat)).exists_degree
  set d := max (max dbw ebw) 2
  have hst_cfg := ComputableInO.fst encCfg (encPair encNat encBits)
  have hst_ia := ComputableInO.snd encCfg (encPair encNat encBits)
  have hst_i := (ComputableInO.fst encNat encBits).comp_linear hst_ia
  have hst_acc := (ComputableInO.snd encNat encBits).comp_linear hst_ia
  have hst_nh := (ComputableInO.fst (encPair encUnary encBits)
    (encPair encUnary (encPair encBits encBits))).comp_linear hst_cfg
  have hst_kps := (ComputableInO.snd (encPair encUnary encBits)
    (encPair encUnary (encPair encBits encBits))).comp_linear hst_cfg
  have hst_k := (ComputableInO.fst encUnary (encPair encBits encBits)).comp_linear hst_kps
  have hst_ps := (ComputableInO.snd encUnary (encPair encBits encBits)).comp_linear hst_kps
  have hst_pref := (ComputableInO.fst encBits encBits).comp_linear hst_ps
  have hst_suf := (ComputableInO.snd encBits encBits).comp_linear hst_ps
  have hst_bw := hbw_deg.inO.comp (hst_k.prod hst_i)
  have hst_x := ComputableInO.bitsAppend' (ComputableInO.bitsAppend' hst_pref hst_bw) hst_suf
  have hst_bit := hEval'.comp (hst_nh.prod hst_x)
  have hst_bit1 : ComputableInO (fun s : StTy =>
      [evalHyp (s.1.1, s.1.2.2.1 ++ BitString.binaryWord s.1.2.1 s.2.1 ++ s.1.2.2.2)])
      encSt encBits _ _ :=
    (ComputableInO.of_eq (f := fun b : Bool => [b]) (encIn := encBool) (encMid := encBits)
      fun _ => rfl).comp_linear hst_bit
  have hst_nextAcc := ComputableInO.bitsAppend' hst_acc hst_bit1
  have hst_nextI := (ComputableInDegree.natSucc).inO_one.comp_linear hst_i
  have hstep_raw := hst_cfg.prod (hst_nextI.prod hst_nextAcc)
  let Ts : StTy → ℕ := fun s =>
    (encSt s).length + (s.1.2.1 + (encNat s.2.1).length + 2) ^ d +
      Te (s.1.1, s.1.2.2.1 ++ BitString.binaryWord s.1.2.1 s.2.1 ++ s.1.2.2.2)
  have hstep : ComputableInO step encSt encSt Ts Ts := by
    refine hstep_raw.mono (3 ^ d * 10 + 30) (fun s => ?_) (fun s => ?_)
    all_goals
      simp only [Function.comp_apply, encSt, encCfg, length_encPair, encUnary_apply,
        List.length_replicate, encBits_apply, Ts]
      have hbw1 : (2 * s.1.2.1 + 1 + (encNat s.2.1).length + 1) ^ dbw ≤
          3 ^ d * (s.1.2.1 + (encNat s.2.1).length + 2) ^ d := by
        have hb : 2 * s.1.2.1 + 1 + (encNat s.2.1).length + 1 ≤
            3 * (s.1.2.1 + (encNat s.2.1).length + 2) := by omega
        calc (2 * s.1.2.1 + 1 + (encNat s.2.1).length + 1) ^ dbw
            ≤ (3 * (s.1.2.1 + (encNat s.2.1).length + 2)) ^ dbw := Nat.pow_le_pow_left hb dbw
          _ ≤ (3 * (s.1.2.1 + (encNat s.2.1).length + 2)) ^ d :=
              Nat.pow_le_pow_right (by omega) ((le_max_left dbw ebw).trans (le_max_left ..))
          _ = 3 ^ d * (s.1.2.1 + (encNat s.2.1).length + 2) ^ d := Nat.mul_pow ..
      have hbw2 : (2 * s.1.2.1 + 1 + (encNat s.2.1).length + 1) ^ ebw ≤
          3 ^ d * (s.1.2.1 + (encNat s.2.1).length + 2) ^ d := by
        have hb : 2 * s.1.2.1 + 1 + (encNat s.2.1).length + 1 ≤
            3 * (s.1.2.1 + (encNat s.2.1).length + 2) := by omega
        calc (2 * s.1.2.1 + 1 + (encNat s.2.1).length + 1) ^ ebw
            ≤ (3 * (s.1.2.1 + (encNat s.2.1).length + 2)) ^ ebw := Nat.pow_le_pow_left hb ebw
          _ ≤ (3 * (s.1.2.1 + (encNat s.2.1).length + 2)) ^ d :=
              Nat.pow_le_pow_right (by omega) ((le_max_right dbw ebw).trans (le_max_left ..))
          _ = 3 ^ d * (s.1.2.1 + (encNat s.2.1).length + 2) ^ d := Nat.mul_pow ..
      have hbw_len := length_binaryWord_le s.1.2.1 s.2.1
      have h3d : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by decide)
      set X := (s.1.2.1 + (encNat s.2.1).length + 2) ^ d
      set L := 2 * (2 * (2 * s.1.1.1 + 1 + s.1.1.2.length) + 1 +
          (2 * s.1.2.1 + 1 + (2 * s.1.2.2.1.length + 1 + s.1.2.2.2.length))) + 1 +
        (2 * (encNat s.2.1).length + 1 + s.2.2.length)
      set T0 := Te (s.1.1, s.1.2.2.1 ++ BitString.binaryWord s.1.2.1 s.2.1 ++ s.1.2.2.2)
      have hmul_X : 3 ^ d * X ≤ (3 ^ d * 10 + 30) * X := Nat.mul_le_mul_right X (by omega)
      have hmul_LT : 24 * (L + T0 + 1) ≤ (3 ^ d * 10 + 30) * (L + T0 + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hsplit : (3 ^ d * 10 + 30) * (L + X + T0 + 1) =
          (3 ^ d * 10 + 30) * (L + T0 + 1) + (3 ^ d * 10 + 30) * X := by ring
      omega
  have hinit : ComputableInO (fun q : ℕ × CfgTy => (q.2, (0, ([] : List Bool)))) encQ encSt
      (fun q => (encQ q).length) (fun q => (encQ q).length) := by
    have h0 := (ComputableInO.snd encNat encCfg).prod
      ((ComputableInO.const (encIn := encQ) (encMid := encNat) 0).prod
        (ComputableInO.const (encIn := encQ) (encMid := encBits) ([] : List Bool)))
    exact h0.mono 4 (fun q => by dsimp only [encQ]; omega) (fun q => by dsimp only [encQ]; omega)
  let TeSup : ℕ × CfgTy → ℕ := fun q =>
    (Finset.range (q.1 + 1)).sup fun i =>
      Te ((q.2.1.1, q.2.1.2), q.2.2.2.1 ++ BitString.binaryWord q.2.2.1 i ++ q.2.2.2.2)
  let Bnd : ℕ × CfgTy → ℕ := fun q => 4 * (encQ q).length + 4 * q.1 + 8
  let Rnd : ℕ × CfgTy → ℕ := fun q =>
    Bnd q + (q.2.2.1 + (encNat q.1).length + 2) ^ d + TeSup q
  have hstate : ∀ q (k : ℕ), k ≤ q.1 →
      (encSt (step^[k] (q.2, (0, [])))).length ≤ Bnd q := by
    intro q k hk
    rw [hiter_eq]
    have hk_nat : (encNat k).length ≤ (encNat q.1).length := length_encNat_mono hk
    simp only [encSt, encQ, length_encPair, encBits_apply, length_queryCodeword, Bnd]
    omega
  have hround : ∀ q (k : ℕ), k ≤ q.1 → Ts (step^[k] (q.2, (0, []))) ≤ Rnd q := by
    intro q k hk
    have hst_le := hstate q k hk
    rw [hiter_eq] at hst_le ⊢
    have hk_nat : (encNat k).length ≤ (encNat q.1).length := length_encNat_mono hk
    have hpow : (q.2.2.1 + (encNat k).length + 2) ^ d ≤
        (q.2.2.1 + (encNat q.1).length + 2) ^ d := Nat.pow_le_pow_left (by omega) d
    have hte : Te (q.2.1,
        q.2.2.2.1 ++ BitString.binaryWord q.2.2.1 k ++ q.2.2.2.2) ≤ TeSup q :=
      Finset.le_sup (f := fun i => Te ((q.2.1.1, q.2.1.2),
        q.2.2.2.1 ++ BitString.binaryWord q.2.2.1 i ++ q.2.2.2.2))
        (Finset.mem_range.mpr (by omega))
    dsimp only [Ts, Rnd]
    exact Nat.add_le_add (Nat.add_le_add hst_le hpow) hte
  have hit := ComputableInO.iterate (ComputableInO.fst encNat encCfg) hinit hstep hround hround
    hstate
  have hout := ((ComputableInO.snd encNat encBits).comp_linear
    ((ComputableInO.snd encCfg (encPair encNat encBits)).comp_linear hit)).of_enc_eq
      (g := fun q : ℕ × CfgTy =>
        queryCodeword evalHyp q.2.1.1 q.1 q.2.2.1 q.2.1.2 q.2.2.2.1 q.2.2.2.2) fun q => by
        dsimp only [Function.comp_apply]
        rw [hiter_eq]
  refine ⟨d, hout.mono 32 (fun q => ?_) (fun q => ?_)⟩
  all_goals
    have hsq : ((encNat q.1).length + 1) ^ 2 ≤ (q.2.2.1 + (encNat q.1).length + 2) ^ d := by
      calc ((encNat q.1).length + 1) ^ 2
          ≤ (q.2.2.1 + (encNat q.1).length + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (q.2.2.1 + (encNat q.1).length + 2) ^ d :=
            Nat.pow_le_pow_right (by omega) (le_max_right ..)
    have h1 : (encNat q.1).length ≤ (encQ q).length := by
      simp only [encQ, length_encPair]; omega
    have h2 : 1 ≤ (q.2.2.1 + (encNat q.1).length + 2) ^ d := Nat.one_le_pow _ _ (by omega)
    dsimp only [Rnd, Bnd, TeSup]
    nlinarith

/-- Linear-time inverse of `List.map eBit` on `encList encUnary`: maps `0 ↦ false` and
`a + 1 ↦ true`. -/
@[expose] def unmapEBit (l : List ℕ) : List Bool :=
  l.map fun a => decide (a ≠ 0)

theorem length_unmapEBit (l : List ℕ) : (unmapEBit l).length = l.length := List.length_map _

theorem unmapEBit_singleton (a : ℕ) : unmapEBit [a] = [decide (a ≠ 0)] := rfl

theorem unmapEBit_map_eBit (w : List Bool) : unmapEBit (w.map eBit) = w := by
  rw [unmapEBit, List.map_map]
  exact List.map_id'' (fun b => by cases b <;> rfl) w

private def unmapEBitT : Transducer Bool (Fin 3) where
  q₀ := 0
  step q b :=
    match q.val, b with
    | 0, false => (0, [false])
    | 0, true => (1, [])
    | 1, _ => (2, [])
    | _, false => (0, [true])
    | _, true => (1, [])
  final _ := []
  length_step_le q b := by fin_cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem run_unmapEBitT_frame_nonzero (a : ℕ) (rest : List Bool) :
    unmapEBitT.run 2 (frame (List.replicate a true) ++ rest) = true :: unmapEBitT.run 0 rest := by
  induction a with
  | zero =>
    rw [List.replicate_zero, frame_nil, List.singleton_append, Transducer.run_cons]
    rfl
  | succ a ih =>
    rw [List.replicate_succ, frame_cons, List.cons_append, List.cons_append,
      Transducer.run_cons, Transducer.run_cons]
    exact ih

private theorem run_unmapEBitT (l : List ℕ) :
    unmapEBitT.run 0 (encList encUnary l) = unmapEBit l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [encList_cons, encUnary_apply, unmapEBit, List.map_cons]
    cases a with
    | zero =>
      rw [List.replicate_zero, frame_nil, List.singleton_append, Transducer.run_cons]
      exact congrArg (false :: ·) ih
    | succ a =>
      rw [List.replicate_succ, frame_cons, List.cons_append, List.cons_append,
        Transducer.run_cons, Transducer.run_cons]
      change unmapEBitT.run 2 (frame (List.replicate a true) ++ encList encUnary as) =
        decide (a + 1 ≠ 0) :: unmapEBit as
      rw [decide_eq_true (Nat.succ_ne_zero a)]
      exact (run_unmapEBitT_frame_nonzero a (encList encUnary as)).trans (congrArg (true :: ·) ih)

/-- `unmapEBit` is computable in strict linear time `O(|encList encUnary l|)` and zero space. -/
theorem computableInO_unmapEBit :
    ComputableInO unmapEBit (encList encUnary) encBits
      (fun l => (encList encUnary l).length) (fun l => (encList encUnary l).length) := by
  refine ComputableInO.of_bounds
    (unmapEBitT.computableInTimeAndSpace fun l => (run_unmapEBitT l).symm) 12
    (fun _ => by omega) (fun _ => Nat.zero_le _) fun l => ?_
  have hlen : (unmapEBit l).length ≤ (encList encUnary l).length := by
    rw [unmapEBit, List.length_map]
    exact length_le_length_encList encUnary l
  simp only [encBits_apply]
  omega

/-! ### 2. Shared probability-to-counting and Hamming-decoding bridges -/

theorem ofFn_eq_flatten_block {s k : ℕ} (v : Fin (s * k) → Bool) :
    List.ofFn v = List.flatten (List.ofFn fun j : Fin s => List.ofFn (BitString.block v j)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsplit : List.ofFn v = List.ofFn (BitString.block v 0) ++
        List.ofFn (fun t : Fin (s * k) => v ⟨k + t.val, by rw [Nat.succ_mul]; omega⟩) := by
      apply List.ext_getElem
      · simp [Nat.succ_mul, Nat.add_comm]
      · intro i hi1 hi2
        rw [List.getElem_ofFn, List.getElem_append]
        split_ifs with hlt
        · simp only [List.length_ofFn] at hlt
          rw [List.getElem_ofFn, BitString.block_apply]
          congr 1
        · simp only [List.length_ofFn] at hlt
          rw [List.getElem_ofFn]
          congr 1; ext; simp; omega
    rw [hsplit, List.ofFn_succ, List.flatten_cons]
    congr 1
    rw [ih]
    congr 1; apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_ofFn]
    apply List.ext_getElem (by simp)
    intro r hr1 hr2
    simp only [List.getElem_ofFn, BitString.block_apply, finProdFinEquiv]
    congr 1; ext
    simp [Nat.mul_succ]
    omega

/-- Exact counting identity for `CompPACLearner.failProb` on `D = Uniform({0,1}^k).map g`:
reusable by both `NPHardness.lean` (`g = mkCertInput`) and `UniformDistribution.lean` (`g = id`). -/
theorem failProb_of_uniform_map {dim : ℕ → ℕ} (L : CompPACLearner dim) (n : ℕ)
    {k : ℕ} (g : (Fin k → Bool) → Fin (dim n) → Bool)
    (f : (Fin (dim n) → Bool) → Bool) (ε : ℝ) :
    let D := (PMF.uniformOfFintype (Fin k → Bool)).map g
    L.failProb n D f ε =
      (#{ρ : Fin (L.samples n * k + L.coins n) → Bool |
          ENNReal.ofReal ε < conceptError D f
            (L.hyp n f
              (fun j => g (BitString.block (fun i : Fin (L.samples n * k) =>
                ρ ⟨i.val, by omega⟩) j))
              (fun i => ρ ⟨L.samples n * k + i.val, by omega⟩))} : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ (L.samples n * k + L.coins n))⁻¹ := by
  classical
  intro D
  set s := L.samples n
  set c := L.coins n
  rw [L.failProb_eq_sum]
  have hpi : PMF.pi (fun _ : Fin s => D) =
      (PMF.pi (fun _ : Fin s => PMF.uniformOfFintype (Fin k → Bool))).map
        (fun b j => g (b j)) :=
    PMF.pi_map (fun _ : Fin s => PMF.uniformOfFintype (Fin k → Bool)) (fun _ => g)
  have hterm : ∀ r : Fin c → Bool,
      (PMF.pi (fun _ : Fin s => D)).toOuterMeasure
        {xs | ENNReal.ofReal ε < conceptError D f (L.hyp n f xs r)} =
      (#{b : Fin s → Fin k → Bool |
          ENNReal.ofReal ε < conceptError D f (L.hyp n f (fun j => g (b j)) r)} : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ (s * k))⁻¹ := by
    intro r
    rw [hpi, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype]
    have hpi_val : ∀ b : Fin s → Fin k → Bool,
        PMF.pi (fun _ : Fin s => PMF.uniformOfFintype (Fin k → Bool)) b =
          ((2 : ℝ≥0∞) ^ (s * k))⁻¹ := by
      intro b
      simp only [PMF.pi_apply, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Finset.prod_const, Finset.card_univ,
        ← ENNReal.inv_pow, ← pow_mul, mul_comm k s]
    simp_rw [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq, hpi_val,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  change ∑ r : Fin c → Bool, ((2 : ℝ≥0∞) ^ c)⁻¹ *
      (PMF.pi (fun _ : Fin s => D)).toOuterMeasure
        {xs | ENNReal.ofReal ε < conceptError D f (L.hyp n f xs r)} = _
  simp_rw [hterm]
  have hinv : ∀ r : Fin c → Bool,
      ((2 : ℝ≥0∞) ^ c)⁻¹ *
        ((#{b : Fin s → Fin k → Bool |
            ENNReal.ofReal ε < conceptError D f (L.hyp n f (fun j => g (b j)) r)} : ℝ≥0∞) *
          ((2 : ℝ≥0∞) ^ (s * k))⁻¹) =
      (#{b : Fin s → Fin k → Bool |
          ENNReal.ofReal ε < conceptError D f (L.hyp n f (fun j => g (b j)) r)} : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ (s * k + c))⁻¹ := by
    intro r
    rw [pow_add, ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
    ring
  simp_rw [hinv, ← Finset.sum_mul]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  let e : (Fin (s * k + c) → Bool) ≃ (Fin s → Fin k → Bool) × (Fin c → Bool) :=
    { toFun := fun ρ =>
        (BitString.block (fun i : Fin (s * k) => ρ ⟨i.val, by omega⟩),
         fun i => ρ ⟨s * k + i.val, by omega⟩)
      invFun := fun p i =>
        if h : i.val < s * k then BitString.blocksEquiv.symm p.1 ⟨i.val, h⟩
        else p.2 ⟨i.val - s * k, by omega⟩
      left_inv := fun ρ => by
        funext i
        dsimp only
        split_ifs with h
        · have hbe := BitString.blocksEquiv_symm_block (fun j : Fin (s * k) => ρ ⟨j.val, by omega⟩)
          exact congrFun hbe ⟨i.val, h⟩
        · congr 1; ext; dsimp; omega
      right_inv := fun ⟨b, r⟩ => by
        ext j t
        · dsimp only
          have hfn : (fun i : Fin (s * k) =>
              if h : i.val < s * k then BitString.blocksEquiv.symm b ⟨i.val, h⟩
              else r ⟨i.val - s * k, by omega⟩) = BitString.blocksEquiv.symm b := by
            funext i; simp [i.isLt]
          rw [hfn, BitString.block_blocksEquiv_symm]
        · dsimp only
          have hnot : ¬(s * k + j.val < s * k) := by omega
          simp [hnot] }
  symm
  calc (#{ρ : Fin (s * k + c) → Bool |
          ENNReal.ofReal ε < conceptError D f
            (L.hyp n f
              (fun j => g (BitString.block (fun i : Fin (s * k) =>
                ρ ⟨i.val, by omega⟩) j))
              (fun i => ρ ⟨s * k + i.val, by omega⟩))})
      = (#{p : (Fin s → Fin k → Bool) × (Fin c → Bool) |
          ENNReal.ofReal ε < conceptError D f (L.hyp n f (fun j => g (p.1 j)) p.2)}) :=
        Finset.card_equiv e fun _ => by simp [e]; rfl
    _ = ∑ r : Fin c → Bool,
          #{b : Fin s → Fin k → Bool |
            ENNReal.ofReal ε < conceptError D f (L.hyp n f (fun j => g (b j)) r)} := by
        rw [Finset.card_filter, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.card_filter]

/-- If `hyp` has error at most `eccErrorConst E = E.errFrac / 2` against `certConcept E V ℓ n zFin`
under the uniform distribution over useful inputs `(zFin, i)`, then `E.dec` recovers `w*`. -/
theorem dec_queryCodeword_eq_of_conceptError_le {E : EfficientBinaryECC}
    {V : List Bool × List Bool → Bool} {ℓ : ℕ → ℕ} {n : ℕ}
    (hℓ_pos : 0 < ℓ n) (z : List Bool) (hz : z.length = n) {w : List Bool}
    (hw_len : w.length = ℓ n) (hw_first : lexFirstWitness V ℓ z = some w)
    {evalHyp : (ℕ × List Bool) × List Bool → Bool} (h : List Bool)
    (herr :
      let zFin : Fin n → Bool := BitString.ofList n z
      let D := (PMF.uniformOfFintype (Fin (idxBits E ℓ n) → Bool)).map
        fun idx => mkCertInput E ℓ n zFin (BitString.binaryValue (List.ofFn idx))
      conceptError D (certConcept E V ℓ n zFin)
        (fun x => evalHyp ((n, h), List.ofFn x)) ≤ ENNReal.ofReal (eccErrorConst E)) :
    E.dec (queryCodeword evalHyp n (E.rateConst * ℓ n) (idxBits E ℓ n) h z []) = w := by
  classical
  set zFin : Fin n → Bool := BitString.ofList n z
  set R := E.rateConst * ℓ n
  set kIdx := idxBits E ℓ n
  set D := (PMF.uniformOfFintype (Fin kIdx → Bool)).map
    fun idx => mkCertInput E ℓ n zFin (BitString.binaryValue (List.ofFn idx))
  set hyp : (Fin (certDim E ℓ n) → Bool) → Bool := fun x => evalHyp ((n, h), List.ofFn x)
  set y_cw := queryCodeword evalHyp n R kIdx h z []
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
  -- Bound `hammingDistList (E.enc w) y_cw` by the number of `idx : Fin kIdx → Bool` where `hyp ≠ f`
  have herr_cnt : (#{idx : Fin kIdx → Bool |
        hyp (mkCertInput E ℓ n zFin (BitString.binaryValue (List.ofFn idx))) ≠
          certConcept E V ℓ n zFin
            (mkCertInput E ℓ n zFin (BitString.binaryValue (List.ofFn idx)))} : ℝ≥0∞) *
      ((2 : ℝ≥0∞) ^ kIdx)⁻¹ ≤ ENNReal.ofReal (eccErrorConst E) := by
    refine le_trans ?_ herr
    rw [conceptError_eq_outerMeasure, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
      tsum_fintype]
    simp_rw [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq,
      PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact le_rfl
  have hham_le_cnt : hammingDistList (E.enc w) y_cw ≤
      #{idx : Fin kIdx → Bool |
        hyp (mkCertInput E ℓ n zFin (BitString.binaryValue (List.ofFn idx))) ≠
          certConcept E V ℓ n zFin
            (mkCertInput E ℓ n zFin (BitString.binaryValue (List.ofFn idx)))} := by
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
      change List.ofFn (BitString.ofList kIdx (BitString.binaryWord kIdx i.val)) = _
      rw [BitString.ofFn_ofList_eq_take,
        List.take_append_of_le_length (BitString.length_binaryWord hi_lt).ge,
        List.take_of_length_le (BitString.length_binaryWord hi_lt).le]
    have hval_emb : BitString.binaryValue (List.ofFn (emb i)) = i.val := by
      rw [hof_emb, BitString.binaryValue_binaryWord]
    rw [hval_emb]
    have hhyp_i : hyp (mkCertInput E ℓ n zFin i.val) =
        y_cw[i.val]'(by rw [hlen_y]; exact i.isLt) := by
      change evalHyp ((n, h), List.ofFn (mkCertInput E ℓ n zFin i.val)) =
        (queryCodeword evalHyp n R kIdx h z [])[i.val]'(by rw [hlen_y]; exact i.isLt)
      rw [ofFn_mkCertInput E ℓ n zFin hi_lt, hzFin, getElem_queryCodeword _ _ _ _ _ _ _ i.isLt,
        List.append_nil]
    have hcert_i : certConcept E V ℓ n zFin (mkCertInput E ℓ n zFin i.val) =
        (E.enc w)[i.val]'(by rw [hlen_enc]; exact i.isLt) := by
      rw [certConcept_of_some (by rw [hzFin]; exact hw_first),
        prefixBits_mkCertInput E ℓ n zFin hi_lt, hzFin, beq_self_eq_true, ite_eq_left rfl,
        suffixIdx_mkCertInput E ℓ n zFin hi_lt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hlen_enc]; exact i.isLt), Option.getD_some]
    rw [hhyp_i, hcert_i]
    exact Ne.symm hi
  have hham_en : (hammingDistList (E.enc w) y_cw : ℝ≥0∞) ≤
      ENNReal.ofReal (eccErrorConst E) * (2 : ℝ≥0∞) ^ kIdx := by
    have h1 : (hammingDistList (E.enc w) y_cw : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ kIdx)⁻¹ ≤
        ENNReal.ofReal (eccErrorConst E) :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hham_le_cnt) (by positivity)).trans herr_cnt
    exact (ENNReal.mul_inv_le_iff (pow_ne_zero _ two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).mp h1
  have hham_real : (hammingDistList (E.enc w) y_cw : ℝ) ≤ eccErrorConst E * (2 ^ kIdx : ℕ) := by
    have hcast : (hammingDistList (E.enc w) y_cw : ℝ≥0∞) ≤
        ENNReal.ofReal (eccErrorConst E * (2 ^ kIdx : ℕ)) := by
      rw [ENNReal.ofReal_mul (eccErrorConst_pos E).le, ENNReal.ofReal_natCast, Nat.cast_pow,
        Nat.cast_ofNat]
      exact hham_en
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (eccErrorConst_pos E).le (Nat.cast_nonneg _))).mp (by simpa using hcast)
  have hreal_bound : (hammingDistList (E.enc w) y_cw : ℝ) ≤ (E.errFrac : ℝ) * (R : ℝ) := by
    have h2k_real : ((2 ^ kIdx : ℕ) : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast h2k_le
    have hpos : (0 : ℝ) ≤ eccErrorConst E := (eccErrorConst_pos E).le
    have hmul := mul_le_mul_of_nonneg_left h2k_real hpos
    unfold eccErrorConst at hham_real hmul
    linarith
  exact_mod_cast (show ((hammingDistList (E.enc w) y_cw : ℚ) : ℝ) ≤
      ((E.errFrac * (E.rateConst * w.length : ℚ) : ℚ) : ℝ) by
    simpa only [Rat.cast_natCast, Rat.cast_mul, Nat.cast_mul, R, hw_len] using hreal_bound)

/-! ### 3. Direct AM reduction (`claim:nondeterministic-reduction`, `lem:one curve`) -/

/-- Hide both the computed function expression and the inferred time/space functions of a
`ComputableInO` composition behind named local definitions to prevent exponential DAG duplication
in shared subcomputations. -/
theorem abstract_inO {α β : Type} {f : α → β} (g : α → β) {e1 : α ↪ List Bool}
    {e2 : β ↪ List Bool} {T S : α → ℕ} (h : ComputableInO f e1 e2 T S) (hg : ∀ x, f x = g x) :
    ∃ T' S', (∀ x, T' x = T x) ∧ ComputableInO g e1 e2 T' S' :=
  ⟨T, S, fun _ => rfl, h.of_enc_eq fun x => congrArg e2 (hg x).symm⟩

/-- Completeness helper for `claim_nondeterministic_reduction`, extracted to keep theorem proof
complexity modular. -/
private theorem am_verifier_completeness {ℓ : ℕ → ℕ} {V : List Bool × List Bool → Bool}
    {L : Set (List Bool)} (E : EfficientBinaryECC)
    (hV_iff : ∀ a : List Bool, a ∈ L ↔ ∃ w : List Bool, w.length = ℓ a.length ∧ V (a, w) = true)
    {alg : CompPACLearner (certDim E ℓ)}
    (hLearn : alg.LearnsPAC (certConceptClass E V ℓ) (eccErrorConst E) (1 / 3))
    {z : List Bool} (hzL : z ∈ L) :
    let r (u : List Bool) := alg.samples u.length * idxBits E ℓ u.length + alg.coins u.length
    let q (u : List Bool) := alg.samples u.length
    let V_AM (pIn : (List Bool × List Bool) × List Bool) : Bool :=
      let kIdx := idxBits E ℓ pIn.1.1.length
      let sk := alg.samples pIn.1.1.length * kIdx
      let S := buildSample kIdx pIn.1.1 (pIn.1.2.take sk) pIn.2
      let h := alg.learn ((pIn.1.1.length, S), pIn.1.2.drop sk)
      let y_cw := queryCodeword alg.evalHyp pIn.1.1.length (E.rateConst * ℓ pIn.1.1.length)
        kIdx h pIn.1.1 []
      let w := E.dec y_cw
      if ℓ pIn.1.1.length = 0 then V (pIn.1.1, [])
      else if w.length = ℓ pIn.1.1.length then V (pIn.1.1, w) else false
    2 * 2 ^ r z ≤ 3 * #{ρ : Fin (r z) → Bool |
      ∃ y : Fin (q z) → Bool, V_AM ((z, List.ofFn ρ), List.ofFn y) = true} := by
  classical
  intro r q V_AM
  set n := z.length
  rcases Nat.eq_zero_or_pos (ℓ n) with hℓ0 | hℓpos
  · obtain ⟨w, hw_len, hw_acc⟩ := (hV_iff z).mp hzL
    have hw_nil : w = [] := List.eq_nil_of_length_eq_zero (by simpa [n, hℓ0] using hw_len)
    subst hw_nil
    have hall : ∀ ρ : Fin (r z) → Bool,
        ∃ y : Fin (q z) → Bool, V_AM ((z, List.ofFn ρ), List.ofFn y) = true := fun _ =>
      ⟨fun _ => false, by simp [V_AM, n, hℓ0, hw_acc]⟩
    rw [Finset.filter_true_of_mem fun ρ _ => hall ρ, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    omega
  · set R := E.rateConst * ℓ n
    set kIdx := idxBits E ℓ n
    set s := alg.samples n
    have hr_eq : r z = s * kIdx + alg.coins n := rfl
    have hkIdx_pos : 0 < kIdx := Nat.size_pos.mpr (Nat.mul_pos E.rateConst_pos hℓpos)
    have hex_w : ∃ w : List Bool, w.length = ℓ n ∧ V (z, w) = true := (hV_iff z).mp hzL
    obtain ⟨w, hw_first⟩ : ∃ w, lexFirstWitness V ℓ z = some w :=
      Option.isSome_iff_exists.mp (lexFirstWitness_isSome_iff.mpr hex_w)
    obtain ⟨hw_len, hw_acc, -⟩ := lexFirstWitness_eq_some_iff.mp hw_first
    set zFin : Fin n → Bool := BitString.ofList n z
    have hzFin : List.ofFn zFin = z := by
      rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length le_rfl,
        List.take_of_length_le le_rfl]
    set f := certConcept E V ℓ n zFin
    set D := (PMF.uniformOfFintype (Fin kIdx → Bool)).map
      fun idx => mkCertInput E ℓ n zFin (BitString.binaryValue (List.ofFn idx))
    have hfail := hLearn n D f ⟨zFin, rfl⟩
    rw [failProb_of_uniform_map alg n
      (fun idx : Fin kIdx → Bool =>
        mkCertInput E ℓ n zFin (BitString.binaryValue (List.ofFn idx))) f (eccErrorConst E)]
      at hfail
    have hthird : ENNReal.ofReal (1 / 3) = (3 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [hthird] at hfail
    set badCard := #{ρ : Fin (s * kIdx + alg.coins n) → Bool |
        ENNReal.ofReal (eccErrorConst E) < conceptError D f
          (alg.hyp n f
            (fun j => mkCertInput E ℓ n zFin
              (BitString.binaryValue (List.ofFn
                (BitString.block (fun i : Fin (s * kIdx) => ρ ⟨i.val, by omega⟩) j))))
            (fun i => ρ ⟨s * kIdx + i.val, by omega⟩))}
    have hbad_le : 3 * badCard ≤ 2 ^ (s * kIdx + alg.coins n) := by
      have hpow_ne0 : (2 : ℝ≥0∞) ^ (s * kIdx + alg.coins n) ≠ 0 := pow_ne_zero _ two_ne_zero
      have hpow_top : (2 : ℝ≥0∞) ^ (s * kIdx + alg.coins n) ≠ ⊤ :=
        ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      have h1 : (badCard : ℝ≥0∞) * 3 ≤ (2 : ℝ≥0∞) ^ (s * kIdx + alg.coins n) := by
        have h2 := (ENNReal.mul_inv_le_iff hpow_ne0 hpow_top).mp hfail
        rw [mul_comm (3 : ℝ≥0∞)⁻¹, ← div_eq_mul_inv,
          ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))] at h2
        exact h2
      exact Nat.cast_le.mp (show ((3 * badCard : ℕ) : ℝ≥0∞) ≤ _ by simpa [mul_comm] using h1)
    have hgood_sub :
        (Finset.univ.filter fun ρ : Fin (r z) → Bool =>
          ¬(ENNReal.ofReal (eccErrorConst E) < conceptError D f
            (alg.hyp n f
              (fun j => mkCertInput E ℓ n zFin
                (BitString.binaryValue (List.ofFn
                  (BitString.block (fun i : Fin (s * kIdx) => ρ ⟨i.val, by omega⟩) j))))
              (fun i => ρ ⟨s * kIdx + i.val, by omega⟩)))) ⊆
        (Finset.univ.filter fun ρ : Fin (r z) → Bool =>
          ∃ y : Fin (q z) → Bool, V_AM ((z, List.ofFn ρ), List.ofFn y) = true) := by
      intro ρ hρ_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hρ_mem ⊢
      set blocks : Fin s → Fin kIdx → Bool :=
        BitString.block (fun i : Fin (s * kIdx) => ρ ⟨i.val, by omega⟩)
      set xs : Fin s → Fin (certDim E ℓ n) → Bool :=
        fun j => mkCertInput E ℓ n zFin (BitString.binaryValue (List.ofFn (blocks j)))
      set rCoins : Fin (alg.coins n) → Bool := fun i => ρ ⟨s * kIdx + i.val, by omega⟩
      refine ⟨fun j => f (xs j), ?_⟩
      have htake_eq : (List.ofFn ρ).take (s * kIdx) =
          List.flatten (List.ofFn fun j : Fin s => List.ofFn (blocks j)) := by
        rw [← ofFn_eq_flatten_block]
        exact List.ext_getElem (by simp [hr_eq]) fun i _ _ => by simp
      have hdrop_eq : (List.ofFn ρ).drop (s * kIdx) = List.ofFn rCoins :=
        List.ext_getElem (by simp [hr_eq]) fun i _ _ => by simp [rCoins]
      have hS_eq : buildSample kIdx z ((List.ofFn ρ).take (s * kIdx))
            (List.ofFn fun j : Fin s => f (xs j)) = alg.sampleList n f xs := by
        rw [htake_eq, buildSample_flatten_ofFn hkIdx_pos, CompPACLearner.sampleList_eq_ofFn]
        refine List.ext_getElem (by simp [s]) fun j hj1 _ => ?_
        simp only [List.getElem_ofFn, Prod.mk.injEq, and_true]
        have hlt : BitString.binaryValue (List.ofFn (blocks ⟨j, by simpa using hj1⟩)) <
            2 ^ kIdx := by
          simpa using BitString.binaryValue_lt_two_pow (List.ofFn (blocks ⟨j, by simpa using hj1⟩))
        rw [ofFn_mkCertInput E ℓ n zFin hlt, hzFin]; congr 1
        simpa using (binaryWord_binaryValue_eq (List.ofFn (blocks ⟨j, by simpa using hj1⟩))).symm
      have hdec : E.dec (queryCodeword alg.evalHyp n R kIdx
          (alg.learn ((n, alg.sampleList n f xs), List.ofFn rCoins)) z []) = w :=
        dec_queryCodeword_eq_of_conceptError_le hℓpos z rfl hw_len hw_first _ hρ_mem
      dsimp only [V_AM, R, kIdx, q, s, n] at hℓpos hdrop_eq hS_eq hdec ⊢
      rw [ite_eq_right (Nat.ne_of_gt hℓpos), hdrop_eq, hS_eq, hdec, ite_eq_left hw_len, hw_acc]
    have hcard_compl :
        badCard + (Finset.univ.filter fun ρ : Fin (r z) → Bool =>
          ¬(ENNReal.ofReal (eccErrorConst E) < conceptError D f
            (alg.hyp n f
              (fun j => mkCertInput E ℓ n zFin
                (BitString.binaryValue (List.ofFn
                  (BitString.block (fun i : Fin (s * kIdx) => ρ ⟨i.val, by omega⟩) j))))
              (fun i => ρ ⟨s * kIdx + i.val, by omega⟩)))).card = 2 ^ r z := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun ρ : Fin (r z) → Bool =>
          ENNReal.ofReal (eccErrorConst E) < conceptError D f
            (alg.hyp n f
              (fun j => mkCertInput E ℓ n zFin
                (BitString.binaryValue (List.ofFn
                  (BitString.block (fun i : Fin (s * kIdx) => ρ ⟨i.val, by omega⟩) j))))
              (fun i => ρ ⟨s * kIdx + i.val, by omega⟩)))
      simpa [badCard, r, s, kIdx, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
    have hcard_le := Finset.card_le_card hgood_sub
    dsimp only [r, s, kIdx, n] at hbad_le hcard_compl hcard_le ⊢
    omega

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
      · refine ih _ (by rw [List.length_drop]; omega) _ rfl ⟨q' - 1, ?_⟩ x hx
        rw [List.length_drop, hL', hq', Nat.mul_sub_left_distrib, mul_one]

/-- **Lemma `claim:nondeterministic-reduction`** (`NP-hardness.tex:46-75`):
If `C_{L,V}` has a PAC learner `alg` using `alg.samples n ≤ m n` samples (with unary-computable
`alg.samples` within `O(T n)`), running in time `O(T n)`, and achieving error `eccErrorConst E`
with failure probability `≤ 1/3`, then
`L ∈ AMTIMEPerfectSoundness(p(n) T(n) log T(n) + poly(p(n)) + t(n), m(n))`. -/
theorem claim_nondeterministic_reduction {t p ℓ : ℕ → ℕ} {V : List Bool × List Bool → Bool}
    {L : Set (List Bool)} (E : EfficientBinaryECC)
    (hV : IsBoundedCertVerifier encBits t p ℓ V L) (hp_ge : ∀ n, n ≤ p n)
    {alg : CompPACLearner (certDim E ℓ)} {m T : ℕ → ℕ}
    (hm_samp : ∀ n, alg.samples n ≤ m n)
    (hSamp : ∃ (Ts Ss : ℕ → ℕ) (cs : ℕ),
      ComputableInO alg.samples encUnary encUnary Ts Ss ∧ ∀ n, Ts n ≤ cs * T n + cs)
    (hTime : alg.RunsInTime T)
    (hLearn : alg.LearnsPAC (certConceptClass E V ℓ) (eccErrorConst E) (1 / 3)) :
    ∃ d : ℕ, L ∈ AMTIMEPerfectSoundness encBits
      (fun n => (p n + 1) * ((T n + 1) * (Nat.log 2 (T n + 1) + 1)) + (p n + 1) ^ d + t n) m := by
  classical
  obtain ⟨Tℓ, Sℓ, Tv, Sv, ct, cp, hℓ_inO, hV_inO, hℓ_le, hV_time, hV_iff⟩ := hV
  obtain ⟨Ts, Ss, cs, hsamp_inO, hTs_le⟩ := hSamp
  obtain ⟨cA, Tc, Sc, Tl, Sl, Te, Se, hcoins_inO, hlearn_inO, heval_inO,
    hsamp_T, hcoins_T, hTc_le, hTl_le, hTe_le⟩ := hTime
  have hℓ_inO' := computableInO_space_le_time hℓ_inO
  have hV_inO' := computableInO_space_le_time hV_inO
  have hsamp_inO' := computableInO_space_le_time hsamp_inO
  have hcoins_inO' := computableInO_space_le_time hcoins_inO
  have hlearn_inO' := computableInO_space_le_time hlearn_inO
  obtain ⟨dm, hmul_fast⟩ := computableInO_unary_mul_fast
  obtain ⟨dq, hquery_inO⟩ := computableInO_queryCodeword heval_inO
  obtain ⟨ddec, edec, hdec_deg⟩ := E.dec_poly.exists_degree
  set dDec := max ddec edec
  -- Coin length `r z` and Merlin proof length `q z`
  let r : List Bool → ℕ := fun z =>
    alg.samples z.length * idxBits E ℓ z.length + alg.coins z.length
  let q : List Bool → ℕ := fun z => alg.samples z.length
  -- Named intermediate functions on `(z, ρ, y)` to prevent exponential DAG duplication
  let fR : (List Bool × List Bool) × List Bool → ℕ := fun pIn => E.rateConst * ℓ pIn.1.1.length
  let fkIdx : (List Bool × List Bool) × List Bool → ℕ := fun pIn => idxBits E ℓ pIn.1.1.length
  let fsk : (List Bool × List Bool) × List Bool → ℕ :=
    fun pIn => alg.samples pIn.1.1.length * fkIdx pIn
  let fρidx : (List Bool × List Bool) × List Bool → List Bool := fun pIn => pIn.1.2.take (fsk pIn)
  let fρc : (List Bool × List Bool) × List Bool → List Bool := fun pIn => pIn.1.2.drop (fsk pIn)
  let fS : (List Bool × List Bool) × List Bool → List (List Bool × Bool) :=
    fun pIn => buildSample (fkIdx pIn) pIn.1.1 (fρidx pIn) pIn.2
  let fh : (List Bool × List Bool) × List Bool → List Bool :=
    fun pIn => alg.learn ((pIn.1.1.length, fS pIn), fρc pIn)
  let fycw : (List Bool × List Bool) × List Bool → List Bool :=
    fun pIn => queryCodeword alg.evalHyp pIn.1.1.length (fR pIn) (fkIdx pIn) (fh pIn) pIn.1.1 []
  let fw : (List Bool × List Bool) × List Bool → List Bool := fun pIn => E.dec (fycw pIn)
  -- Arthur's deterministic verifier `V_AM ((z, ρ), y)`
  let V_AM : (List Bool × List Bool) × List Bool → Bool := fun pIn =>
    if ℓ pIn.1.1.length = 0 then V (pIn.1.1, [])
    else if (fw pIn).length = ℓ pIn.1.1.length then V (pIn.1.1, fw pIn) else false
  -- `ComputableInO` for `r` and `q`
  have hz_len : ComputableInO (fun z : List Bool => z.length) encBits encUnary
      (fun z => z.length) (fun z => z.length) := ComputableInO.lengthUnary
  have hq_inO : ComputableInO q encBits encUnary
      (fun z => z.length + Ts z.length) (fun z => z.length + Ts z.length) :=
    hsamp_inO'.comp hz_len
  have hR_z : ComputableInO (fun z : List Bool => E.rateConst * ℓ z.length) encBits encUnary
      (fun z => Tℓ z + ℓ z.length) (fun z => Tℓ z + ℓ z.length) :=
    (computableInO_const_mul_unary E.rateConst).comp hℓ_inO'
  have hR_nat_z : ComputableInO (fun z : List Bool => E.rateConst * ℓ z.length) encBits encNat
      (fun z => Tℓ z + ℓ z.length + E.rateConst * ℓ z.length)
      (fun z => Tℓ z + ℓ z.length + E.rateConst * ℓ z.length) :=
    ComputableInO.unaryToNat.comp hR_z
  have hkIdx_z : ComputableInO (fun z : List Bool => idxBits E ℓ z.length) encBits encUnary
      (fun z => Tℓ z + ℓ z.length + E.rateConst * ℓ z.length)
      (fun z => Tℓ z + ℓ z.length + E.rateConst * ℓ z.length) :=
    (ComputableInO.lengthUnary.comp_linear
      ((ComputableInO.of_eq (f := encNat) (encIn := encNat) (encMid := encBits)
        fun _ => rfl).comp_linear hR_nat_z)).of_enc_eq fun z => by
      simp only [Function.comp_apply, idxBits_eq_length_encNat]
  have hsk_z := hmul_fast.comp (hq_inO.prod hkIdx_z)
  have hcoins_z := hcoins_inO'.comp hz_len
  obtain ⟨Tr_AM, Sr_AM, hTr_AM, hr_inO⟩ := abstract_inO r
    (hsk_z.append hcoins_z (encOut := encUnary) (g := r) fun z => by
      simp only [r, q, Function.comp_apply, encUnary_apply, List.replicate_add])
    (fun _ => rfl)
  -- `ComputableInO` for `V_AM`, checkpointed via `abstract_inO` at every named node
  let EAM := encPair (encPair encBits encBits) encBits
  have hAM_z : ComputableInO (fun pIn : (List Bool × List Bool) × List Bool => pIn.1.1) EAM encBits
      (fun pIn => (EAM pIn).length) (fun pIn => (EAM pIn).length) :=
    (ComputableInO.fst encBits encBits).comp_linear
      (ComputableInO.fst (encPair encBits encBits) encBits)
  have hAM_ρ : ComputableInO (fun pIn : (List Bool × List Bool) × List Bool => pIn.1.2) EAM encBits
      (fun pIn => (EAM pIn).length) (fun pIn => (EAM pIn).length) :=
    (ComputableInO.snd encBits encBits).comp_linear
      (ComputableInO.fst (encPair encBits encBits) encBits)
  have hAM_y : ComputableInO (fun pIn : (List Bool × List Bool) × List Bool => pIn.2) EAM encBits
      (fun pIn => (EAM pIn).length) (fun pIn => (EAM pIn).length) :=
    ComputableInO.snd (encPair encBits encBits) encBits
  have hAM_n : ComputableInO (fun pIn : (List Bool × List Bool) × List Bool => pIn.1.1.length)
      EAM encUnary (fun pIn => (EAM pIn).length) (fun pIn => (EAM pIn).length) :=
    ComputableInO.lengthUnary.comp_linear hAM_z
  have hAM_ℓ := hℓ_inO'.comp hAM_z
  have hAM_ℓnat := ComputableInO.unaryToNat.comp hAM_ℓ
  have hAM_isZero := (ComputableInDegree.natIsZero).inO_one.comp_linear hAM_ℓnat
  have hAM_Vnil := hV_inO'.comp
    (hAM_z.prod (ComputableInO.const (encIn := EAM) (encMid := encBits) ([] : List Bool)))
  have hAM_R := (computableInO_const_mul_unary E.rateConst).comp hAM_ℓ
  obtain ⟨T_Rnat, S_Rnat, hT_Rnat, hAM_Rnat⟩ := abstract_inO fR
    (ComputableInO.unaryToNat.comp hAM_R) (fun _ => rfl)
  obtain ⟨T_kIdx, S_kIdx, hT_kIdx, hAM_kIdx⟩ := abstract_inO fkIdx
    (ComputableInO.lengthUnary.comp_linear
      ((ComputableInO.of_eq (f := encNat) (encIn := encNat) (encMid := encBits)
        fun _ => rfl).comp_linear hAM_Rnat))
    (fun pIn => by simp only [Function.comp_apply, fkIdx, fR, idxBits_eq_length_encNat])
  have hAM_s := hsamp_inO'.comp hAM_n
  obtain ⟨T_sk, S_sk, hT_sk, hAM_sk⟩ := abstract_inO fsk
    (hmul_fast.comp (hAM_s.prod hAM_kIdx)) (fun _ => rfl)
  obtain ⟨T_ρidx, S_ρidx, hT_ρidx, hAM_ρidx⟩ := abstract_inO fρidx
    ((ComputableInDegree.bitsTake).inO_one.comp (hAM_ρ.prod hAM_sk)) (fun _ => rfl)
  obtain ⟨T_ρc, S_ρc, hT_ρc, hAM_ρc⟩ := abstract_inO fρc
    ((ComputableInDegree.bitsDrop).inO_one.comp (hAM_ρ.prod hAM_sk)) (fun _ => rfl)
  obtain ⟨T_S, S_S, hT_S, hAM_S⟩ := abstract_inO fS
    (computableInO_buildSample.comp (hAM_y.prod (hAM_z.prod (hAM_kIdx.prod hAM_ρidx))))
    (fun _ => rfl)
  obtain ⟨T_h, S_h, hT_h, hAM_h⟩ := abstract_inO fh
    (hlearn_inO'.comp ((hAM_n.prod hAM_S).prod hAM_ρc)) (fun _ => rfl)
  obtain ⟨T_ycw, S_ycw, hT_ycw, hAM_ycw⟩ := abstract_inO fycw
    (hquery_inO.comp (hAM_Rnat.prod ((hAM_n.prod hAM_h).prod
      (hAM_kIdx.prod (hAM_z.prod
        (ComputableInO.const (encIn := EAM) (encMid := encBits) ([] : List Bool)))))))
    (fun _ => rfl)
  obtain ⟨T_w, S_w, hT_w, hAM_w⟩ := abstract_inO fw (hdec_deg.inO.comp hAM_ycw) (fun _ => rfl)
  have hAM_wlen := ComputableInO.lengthNat.comp_linear hAM_w
  have hAM_lenEq := (ComputableInDegree.natEq).inO_one.comp (hAM_wlen.prod hAM_ℓnat)
  have hAM_Vw := hV_inO'.comp (hAM_z.prod hAM_w)
  have hAM_checkW := hAM_lenEq.ite hAM_Vw
    (ComputableInO.const (encIn := EAM) (encMid := encBool) false)
  obtain ⟨T_full, S_full, hT_full, hAM_full⟩ := abstract_inO V_AM
    (hAM_isZero.ite hAM_Vnil hAM_checkW)
    (fun pIn => by simp only [Function.comp_apply, V_AM, decide_eq_true_eq, encBits_apply])
  -- Combine polynomial/logarithmic time bounds
  set d := max (max (max dm dq) dDec) 2 + 2
  have hdm_d : dm ≤ d := by omega
  have hdq_d1 : dq ≤ d - 1 := by omega
  have hddec_d : ddec ≤ d := by omega
  have hedec_d : edec ≤ d := by omega
  have hd_ge2 : 2 ≤ d := by omega
  have hd_pos : 1 ≤ d := by omega
  obtain ⟨Clog, hClog⟩ := exists_pow_log_le_mul d
  let T_AM : ℕ → ℕ := fun n =>
    (p n + 1) * ((T n + 1) * (Nat.log 2 (T n + 1) + 1)) + (p n + 1) ^ d + t n
  let M0 : ℕ := (E.rateConst + 1) * (cp + 1) + 4
  obtain ⟨ce_dec, hce_dec⟩ := hdec_deg.2
  let C_dm : ℕ := 2 ^ d * (Clog * (cA + 1) + (M0 + 2) ^ d) + 1
  let C_base : ℕ := (cA + 1) * (M0 + 4) + cs + ct + C_dm + 20
  let C_q : ℕ := (M0 + 1) * (2 * M0 + 2) ^ (d - 1) + (M0 + 1) * (8 * (M0 + 1) + 12) +
    (M0 + 1) * (6 * cA + 6) + 10
  let C_dec : ℕ := (ce_dec + 1) * (M0 + 1) ^ d + 10
  refine ⟨d, r, q, V_AM, Tr_AM, Sr_AM, _, _, T_full, S_full,
    1000 * (C_q + C_dec + ct + C_base + 10), 1,
    hr_inO, hq_inO, hAM_full,
    fun z => by
      simp only [q, encBits_apply, one_mul]
      exact (hm_samp z.length).trans (Nat.le_succ _),
    ?_, ?_, ?_⟩
  · -- Arthur runtime bound on valid `(z, ρ, y)` with `ρ.length = r z` and `y.length = q z`
    intro z ρ y hρ hy
    simp only [encBits_apply]
    set n := z.length
    set P := p n
    set Tn := T n
    set L := Nat.log 2 (Tn + 1) + 1
    set B := T_AM n
    have hB_def : B = (P + 1) * ((Tn + 1) * L) + (P + 1) ^ d + t n := rfl
    have hnP : n ≤ P := hp_ge n
    have hℓP : ℓ n ≤ cp * P + cp := hℓ_le n
    have hsT : alg.samples n ≤ cA * Tn + cA := hsamp_T n
    have hcT : alg.coins n ≤ cA * Tn + cA := hcoins_T n
    have hTsT : Ts n ≤ cs * Tn + cs := hTs_le n
    have hTcT : Tc n ≤ cA * Tn + cA := (hTc_le n).1
    have hTℓ_t : n + Tℓ z ≤ ct * t n + ct := by
      have h0 := hV_time z (List.replicate (ℓ n) false) (by simp [n])
      simp only [encBits_apply] at h0
      change n + Tℓ z + Tv (z, List.replicate (ℓ n) false) ≤ ct * t n + ct at h0
      omega
    have hB_ge_PTL : (P + 1) * ((Tn + 1) * L) ≤ B := by omega
    have hB_ge_Pd : (P + 1) ^ d ≤ B := by omega
    have hB_ge_t : t n ≤ B := by omega
    have hB_ge_PT : (P + 1) * (Tn + 1) ≤ B :=
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans hB_ge_PTL
    have hB_ge_P : P + 1 ≤ B :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hB_ge_PT
    have hB_ge_T : Tn + 1 ≤ B :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hB_ge_PT
    have hR_le : E.rateConst * ℓ n ≤ M0 * (P + 1) := by
      have h1 : E.rateConst * ℓ n ≤ E.rateConst * (cp * P + cp) := Nat.mul_le_mul_left _ hℓP
      have h2 : E.rateConst * (cp * P + cp) = E.rateConst * cp * (P + 1) := by ring
      have h3 : E.rateConst * cp ≤ M0 := by dsimp only [M0]; nlinarith only []
      exact h1.trans (h2 ▸ Nat.mul_le_mul_right _ h3)
    have hkIdx_le : idxBits E ℓ n ≤ M0 * (P + 1) :=
      (Nat.size_le_self _).trans hR_le
    have hsk_le : alg.samples n * idxBits E ℓ n ≤ (cA + 1) * M0 * B := by
      have h1 : alg.samples n ≤ (cA + 1) * (Tn + 1) := by nlinarith only [hsT]
      calc alg.samples n * idxBits E ℓ n
          ≤ ((cA + 1) * (Tn + 1)) * (M0 * (P + 1)) := Nat.mul_le_mul h1 hkIdx_le
        _ = (cA + 1) * M0 * ((P + 1) * (Tn + 1)) := by ring
        _ ≤ (cA + 1) * M0 * B := Nat.mul_le_mul_left _ hB_ge_PT
    have hρ_le : ρ.length ≤ (cA + 1) * (M0 + 1) * B := by
      have h1 : alg.coins n ≤ (cA + 1) * B := by nlinarith only [hcT, hB_ge_T]
      calc ρ.length = alg.samples n * idxBits E ℓ n + alg.coins n := hρ
        _ ≤ (cA + 1) * M0 * B + (cA + 1) * B := Nat.add_le_add hsk_le h1
        _ = (cA + 1) * (M0 + 1) * B := by ring
    have hy_le : y.length ≤ (cA + 1) * B := by
      have h1 : alg.samples n ≤ (cA + 1) * B := by nlinarith only [hsT, hB_ge_T]
      exact hy.le.trans h1
    have hEAM_le : (EAM ((z, ρ), y)).length ≤ 4 * (cA + 1) * (M0 + 2) * B + 8 := by
      simp only [EAM, length_encPair, encBits_apply]
      change 2 * (2 * n + 1 + ρ.length) + 1 + y.length ≤ _
      nlinarith only [hnP, hB_ge_P, hρ_le, hy_le]
    have hdm_B : ((encNat (alg.samples n)).length + (encNat (idxBits E ℓ n)).length + 2) ^ dm ≤
        C_dm * B := by
      have hlog_s : (encNat (alg.samples n)).length ≤ Nat.log 2 (cA * Tn + cA + 1) + 1 := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        have h1 : Nat.size (alg.samples n) ≤ Nat.size (cA * Tn + cA) := Nat.size_le_size hsT
        have h2 : Nat.size (cA * Tn + cA) ≤ Nat.log 2 (cA * Tn + cA + 1) + 1 := by
          rw [Nat.size_le]
          exact (Nat.lt_pow_succ_log_self (b := 2) (by decide) (cA * Tn + cA)).trans_le
            (Nat.pow_le_pow_right (by decide)
              (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_succ _))))
        omega
      have hk_nat : (encNat (idxBits E ℓ n)).length ≤ idxBits E ℓ n := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_self _
      have hsum2 : (encNat (alg.samples n)).length + (encNat (idxBits E ℓ n)).length + 2 ≤
          2 * max (Nat.log 2 (cA * Tn + cA + 1) + 2) (idxBits E ℓ n + 2) := by omega
      have hdm_le : dm ≤ d := by omega
      have h1 : ((encNat (alg.samples n)).length + (encNat (idxBits E ℓ n)).length + 2) ^ dm ≤
          2 ^ d * ((Nat.log 2 (cA * Tn + cA + 1) + 2) ^ d + (idxBits E ℓ n + 2) ^ d) := by
        calc ((encNat (alg.samples n)).length + (encNat (idxBits E ℓ n)).length + 2) ^ dm
            ≤ (2 * max (Nat.log 2 (cA * Tn + cA + 1) + 2) (idxBits E ℓ n + 2)) ^ dm :=
              Nat.pow_le_pow_left hsum2 dm
          _ ≤ (2 * max (Nat.log 2 (cA * Tn + cA + 1) + 2) (idxBits E ℓ n + 2)) ^ d :=
              Nat.pow_le_pow_right (by positivity) hdm_le
          _ = 2 ^ d * (max (Nat.log 2 (cA * Tn + cA + 1) + 2) (idxBits E ℓ n + 2)) ^ d :=
              mul_pow ..
          _ ≤ 2 ^ d * ((Nat.log 2 (cA * Tn + cA + 1) + 2) ^ d + (idxBits E ℓ n + 2) ^ d) := by
              refine Nat.mul_le_mul_left _ ?_
              rcases le_total (Nat.log 2 (cA * Tn + cA + 1) + 2) (idxBits E ℓ n + 2) with h | h
              · rw [max_eq_right h]; exact Nat.le_add_left ..
              · rw [max_eq_left h]; exact Nat.le_add_right ..
      have ht1 : (Nat.log 2 (cA * Tn + cA + 1) + 2) ^ d ≤ Clog * (cA + 1) * B := by
        have h0 := hClog (cA * Tn + cA)
        have h0' : Clog * (cA * Tn + cA + 1) ≤ Clog * ((cA + 1) * (Tn + 1)) :=
          Nat.mul_le_mul_left Clog (by nlinarith only [])
        calc (Nat.log 2 (cA * Tn + cA + 1) + 2) ^ d
            ≤ Clog * ((cA + 1) * (Tn + 1)) := h0.trans h0'
          _ = Clog * (cA + 1) * (Tn + 1) := (Nat.mul_assoc ..).symm
          _ ≤ Clog * (cA + 1) * B := Nat.mul_le_mul_left _ hB_ge_T
      have ht2 : (idxBits E ℓ n + 2) ^ d ≤ (M0 + 2) ^ d * B := by
        have hbase : idxBits E ℓ n + 2 ≤ (M0 + 2) * (P + 1) := by nlinarith only [hkIdx_le]
        calc (idxBits E ℓ n + 2) ^ d
            ≤ ((M0 + 2) * (P + 1)) ^ d := Nat.pow_le_pow_left hbase d
          _ = (M0 + 2) ^ d * (P + 1) ^ d := mul_pow ..
          _ ≤ (M0 + 2) ^ d * B := Nat.mul_le_mul_left _ hB_ge_Pd
      refine h1.trans ?_
      have h2 : 2 ^ d * ((Nat.log 2 (cA * Tn + cA + 1) + 2) ^ d + (idxBits E ℓ n + 2) ^ d) ≤
          2 ^ d * (Clog * (cA + 1) * B + (M0 + 2) ^ d * B) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add ht1 ht2)
      have h3 : 2 ^ d * (Clog * (cA + 1) * B + (M0 + 2) ^ d * B) =
          (2 ^ d * (Clog * (cA + 1) + (M0 + 2) ^ d)) * B := by ring
      have h4 : 2 ^ d * (Clog * (cA + 1) + (M0 + 2) ^ d) ≤ C_dm := by dsimp only [C_dm]; omega
      exact h2.trans (h3 ▸ Nat.mul_le_mul_right B h4)
    have hℓB : ℓ n ≤ M0 * B :=
      (Nat.le_mul_of_pos_left _ E.rateConst_pos).trans
        (hR_le.trans (Nat.mul_le_mul_left M0 hB_ge_P))
    have hRB : E.rateConst * ℓ n ≤ M0 * B := hR_le.trans (Nat.mul_le_mul_left M0 hB_ge_P)
    have hkB : idxBits E ℓ n ≤ M0 * B := hkIdx_le.trans (Nat.mul_le_mul_left M0 hB_ge_P)
    have hC_pos : 1 ≤ C_base := by dsimp only [C_base]; omega
    have hC1 : (cA + 1) * (M0 + 2) ≤ C_base := by dsimp only [C_base]; nlinarith only []
    have hC2 : cs ≤ C_base := by dsimp only [C_base]; omega
    have hC3 : ct ≤ C_base := by dsimp only [C_base]; omega
    have hC4 : C_dm ≤ C_base := by dsimp only [C_base]; omega
    have hC5 : M0 ≤ C_base := by dsimp only [C_base]; nlinarith only []
    have hC6 : cA + 1 ≤ C_base := by dsimp only [C_base]; nlinarith only []
    set CB := C_base * B
    set QB := C_q * B
    set DB := C_dec * B
    set CtB := ct * B
    have hEAM_B : (EAM ((z, ρ), y)).length ≤ 4 * CB + 8 := by
      have h1 : 4 * (cA + 1) * (M0 + 2) * B = 4 * ((cA + 1) * (M0 + 2)) * B := by ring
      have h2 := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 4 hC1)
      have h3 : 4 * C_base * B = 4 * CB := by dsimp only [CB]; ring
      omega
    have hTℓ_B : n + Tℓ z ≤ CB + C_base :=
      hTℓ_t.trans (Nat.add_le_add (Nat.mul_le_mul hC3 hB_ge_t) hC3)
    have hℓ_B : ℓ n ≤ CB := hℓB.trans (Nat.mul_le_mul_right B hC5)
    have hR_B : E.rateConst * ℓ n ≤ CB := hRB.trans (Nat.mul_le_mul_right B hC5)
    have hk_B : idxBits E ℓ n ≤ CB := hkB.trans (Nat.mul_le_mul_right B hC5)
    have hsk_B : alg.samples n * idxBits E ℓ n ≤ CB :=
      hsk_le.trans (Nat.mul_le_mul_right B ((Nat.mul_le_mul_left _ (by omega)).trans hC1))
    have hρ_B : ρ.length ≤ CB :=
      hρ_le.trans (Nat.mul_le_mul_right B ((Nat.mul_le_mul_left _ (by omega)).trans hC1))
    have hy_B : y.length ≤ CB := hy_le.trans (Nat.mul_le_mul_right B hC6)
    have hdm_CB : ((encNat (alg.samples n)).length + (encNat (idxBits E ℓ n)).length + 2) ^ dm ≤
        CB := hdm_B.trans (Nat.mul_le_mul_right B hC4)
    have hs_B : alg.samples n ≤ CB :=
      (by nlinarith only [hsT] : alg.samples n ≤ (cA + 1) * (Tn + 1)).trans
        (Nat.mul_le_mul hC6 hB_ge_T)
    have hTs_B : Ts n ≤ CB :=
      (by nlinarith only [hTsT] : Ts n ≤ cs * (Tn + 1)).trans (Nat.mul_le_mul hC2 hB_ge_T)
    have hTc_B : Tc n ≤ CB :=
      (by nlinarith only [hTcT] : Tc n ≤ (cA + 1) * (Tn + 1)).trans (Nat.mul_le_mul hC6 hB_ge_T)
    have hn_B : n ≤ CB :=
      (hnP.trans (Nat.le_succ P)).trans (hB_ge_P.trans (Nat.le_mul_of_pos_left B hC_pos))
    have hTr_bd : Tr_AM z ≤ 12 * CB + 12 * C_base := by
      rw [hTr_AM]; dsimp only [Function.comp_apply, q]
      change ((n + Ts n) + (Tℓ z + ℓ n + E.rateConst * ℓ n) +
        (alg.samples n + idxBits E ℓ n + alg.samples n * idxBits E ℓ n +
          ((encNat (alg.samples n)).length + (encNat (idxBits E ℓ n)).length + 2) ^ dm)) +
        (n + Tc n) ≤ _
      linarith only [hn_B, hTs_B, hTℓ_B, hℓ_B, hR_B, hs_B, hk_B, hsk_B, hdm_CB, hTc_B]
    have hTq_bd : n + Ts n ≤ 2 * CB + 2 * C_base := by linarith only [hn_B, hTs_B]
    rw [hT_full]
    change n + Tr_AM z + (n + Ts n) + _ ≤
      1000 * (C_q + C_dec + ct + C_base + 10) * B + 1000 * (C_q + C_dec + ct + C_base + 10)
    have hRHS_eq : 1000 * (C_q + C_dec + ct + C_base + 10) * B +
        1000 * (C_q + C_dec + ct + C_base + 10) =
        1000 * QB + 1000 * DB + 1000 * CtB + 1000 * CB + 10000 * B +
        1000 * C_q + 1000 * C_dec + 1000 * ct + 1000 * C_base + 10000 := by
      dsimp only [QB, DB, CtB, CB]; ring
    rw [hRHS_eq]
    by_cases hℓz : ℓ n = 0
    · rw [ite_eq_left (by change decide (ℓ n = 0) = true; exact decide_eq_true hℓz)]
      have hV0 : Tv (z, []) ≤ CB + C_base := by
        have h0 := hV_time z [] (by simp [n, hℓz])
        simp only [encBits_apply] at h0
        change n + Tℓ z + Tv (z, []) ≤ ct * t n + ct at h0
        have h1 : ct * t n + ct ≤ CB + C_base :=
          Nat.add_le_add (Nat.mul_le_mul hC3 hB_ge_t) hC3
        linarith only [h0, h1]
      change n + Tr_AM z + (n + Ts n) +
        (((EAM ((z, ρ), y)).length + Tℓ z + ℓ n) +
          (((EAM ((z, ρ), y)).length + (EAM ((z, ρ), y)).length) + Tv (z, []))) ≤ _
      linarith only [hn_B, hTr_bd, hTq_bd, hEAM_B, hTℓ_B, hℓ_B, hV0]
    · rw [ite_eq_right (by change ¬(decide (ℓ n = 0) = true); exact mt of_decide_eq_true hℓz)]
      have hℓpos : 0 < ℓ n := Nat.pos_of_ne_zero hℓz
      set R := E.rateConst * ℓ n
      set kIdx := idxBits E ℓ n
      set s := alg.samples n
      set sk := s * kIdx
      set ρidx := ρ.take sk
      set ρc := ρ.drop sk
      set S := buildSample kIdx z ρidx y
      set h := alg.learn ((n, S), ρc)
      set y_cw := queryCodeword alg.evalHyp n R kIdx h z []
      set wT := E.dec y_cw
      have hkIdx_pos : 0 < kIdx := Nat.size_pos.mpr (Nat.mul_pos E.rateConst_pos hℓpos)
      have hρidx_len : ρidx.length = sk := by
        rw [List.length_take, hρ]; exact Nat.min_eq_left (Nat.le_add_right ..)
      have hρc_len : ρc.length = alg.coins n := by
        rw [List.length_drop, hρ]; exact Nat.add_sub_cancel_left ..
      have hchunk_len : (chunkPrefix kIdx z ρidx).length = s :=
        length_chunkPrefix_of_mul hkIdx_pos z s ρidx hρidx_len
      have hS_len : S.length = s := by
        simp only [S, length_buildSample, hchunk_len, hy, q, s, n, min_self]
      have hS_dim : ∀ e ∈ S, e.1.length = certDim E ℓ n := fun e he =>
        mem_chunkPrefix_length hkIdx_pos z _ ρidx rfl ⟨s, by rw [hρidx_len, mul_comm]⟩ e.1
          (List.of_mem_zip he).1
      obtain ⟨hTl_bd, -, hh_len⟩ := hTl_le n S ρc hS_len hS_dim hρc_len
      have hchunk_enc_le : (encList encBits (chunkPrefix kIdx z ρidx)).length ≤ 8 * CB := by
        have hle := length_encList_chunkPrefix_le hkIdx_pos z ρidx
        rw [hρidx_len, Nat.mul_div_cancel s hkIdx_pos] at hle
        have hprod := Nat.mul_le_mul
          (by nlinarith only [hsT] : s + 1 ≤ 2 * (cA + 1) * (Tn + 1))
          (by nlinarith only [hnP, hkIdx_le] : 2 * n + 2 * kIdx + 1 ≤ 2 * (M0 + 2) * (P + 1))
        have heq : (2 * (cA + 1) * (Tn + 1)) * (2 * (M0 + 2) * (P + 1)) =
            4 * ((cA + 1) * (M0 + 2)) * ((P + 1) * (Tn + 1)) := by ring
        have hfin := hle.trans (hprod.trans (heq ▸ Nat.mul_le_mul_left _ hB_ge_PT))
        have h2 := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 4 hC1)
        have h3 : 4 * C_base * B = 4 * CB := by dsimp only [CB]; ring
        linarith only [hfin, h2, h3]
      have hTeSup_le : ((Finset.range (R + 1)).sup fun i =>
            Te ((n, h), z ++ BitString.binaryWord kIdx i ++ [])) ≤
          cA * ((Tn + 1) * L) + cA := by
        refine Finset.sup_le fun i hi => ?_
        have hi_lt : i < 2 ^ kIdx := lt_of_le_of_lt (by simpa [Finset.mem_range] using hi)
          (lt_two_pow_idxBits E ℓ n)
        have hx_len : (z ++ BitString.binaryWord kIdx i ++ []).length = certDim E ℓ n := by
          rw [List.append_nil, List.length_append, BitString.length_binaryWord hi_lt,
            certDim_eq_add]
        exact (hTe_le n S ρc _ hS_len hS_dim hρc_len hx_len).1
      have hT_Rnat_bd : T_Rnat ((z, ρ), y) ≤ 10 * CB + 10 * C_base := by
        rw [hT_Rnat]; dsimp only [Function.comp_apply]
        change (EAM ((z, ρ), y)).length + Tℓ z + ℓ n + R ≤ _
        linarith only [hEAM_B, hTℓ_B, hℓ_B, hR_B, hC_pos]
      have hT_kIdx_bd : T_kIdx ((z, ρ), y) ≤ 10 * CB + 10 * C_base := by
        rw [hT_kIdx]; exact hT_Rnat_bd
      have hT_sk_bd : T_sk ((z, ρ), y) ≤ 24 * CB + 24 * C_base := by
        rw [hT_sk]; dsimp only [Function.comp_apply, fkIdx]
        change ((EAM ((z, ρ), y)).length + Ts n) + T_kIdx ((z, ρ), y) +
          (s + kIdx + sk + ((encNat s).length + (encNat kIdx).length + 2) ^ dm) ≤ _
        linarith only [hEAM_B, hTs_B, hT_kIdx_bd, hs_B, hk_B, hsk_B, hdm_CB, hC_pos]
      have hpair1 : (encPair encBits encUnary (ρ, sk)).length ≤ 3 * CB + 2 := by
        rw [length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
        linarith only [hρ_B, hsk_B]
      have hT_ρidx_bd : T_ρidx ((z, ρ), y) ≤ 34 * CB + 34 * C_base := by
        rw [hT_ρidx]; dsimp only [Function.comp_apply, fsk, fkIdx]
        change (EAM ((z, ρ), y)).length + T_sk ((z, ρ), y) +
          (encPair encBits encUnary (ρ, sk)).length ≤ _
        linarith only [hEAM_B, hT_sk_bd, hpair1, hC_pos]
      have hT_ρc_bd : T_ρc ((z, ρ), y) ≤ 34 * CB + 34 * C_base := by
        rw [hT_ρc]; dsimp only [Function.comp_apply, fsk, fkIdx]
        change (EAM ((z, ρ), y)).length + T_sk ((z, ρ), y) +
          (encPair encBits encUnary (ρ, sk)).length ≤ _
        linarith only [hEAM_B, hT_sk_bd, hpair1, hC_pos]
      have hpair2 : (encPair encBits (encPair encBits (encPair encUnary encBits))
          (y, (z, (kIdx, ρidx)))).length ≤ 7 * CB + 6 := by
        rw [length_encPair, length_encPair, length_encPair, encBits_apply, encBits_apply,
          encUnary_apply, List.length_replicate, encBits_apply, hρidx_len]
        change 2 * y.length + 1 + (2 * n + 1 + (2 * kIdx + 1 + sk)) ≤ _
        linarith only [hy_B, hn_B, hk_B, hsk_B]
      have hT_S_bd : T_S ((z, ρ), y) ≤ 70 * CB + 70 * C_base := by
        rw [hT_S]; dsimp only [Function.comp_apply, fρidx, fsk, fkIdx]
        change ((EAM ((z, ρ), y)).length +
          ((EAM ((z, ρ), y)).length + (T_kIdx ((z, ρ), y) + T_ρidx ((z, ρ), y)))) +
          ((encPair encBits (encPair encBits (encPair encUnary encBits))
            (y, (z, (kIdx, ρidx)))).length +
            (encList encBits (chunkPrefix kIdx z ρidx)).length) ≤ _
        linarith only [hEAM_B, hT_kIdx_bd, hT_ρidx_bd, hpair2, hchunk_enc_le, hC_pos]
      have hTl_B : Tl ((n, S), ρc) ≤ CB :=
        (by nlinarith only [hTl_bd] : Tl ((n, S), ρc) ≤ (cA + 1) * (Tn + 1)).trans
          (Nat.mul_le_mul hC6 hB_ge_T)
      have hT_h_bd : T_h ((z, ρ), y) ≤ 120 * CB + 120 * C_base := by
        rw [hT_h]; dsimp only [Function.comp_apply, fS, fρc, fρidx, fsk, fkIdx]
        change ((EAM ((z, ρ), y)).length + T_S ((z, ρ), y) + T_ρc ((z, ρ), y)) +
          Tl ((n, S), ρc) ≤ _
        linarith only [hEAM_B, hT_S_bd, hT_ρc_bd, hTl_B, hC_pos]
      have hq_iter :
          (R + 1) *
            ((encPair encNat (encPair (encPair encUnary encBits)
              (encPair encUnary (encPair encBits encBits)))
              (R, ((n, h), (kIdx, (z, []))))).length + R +
              (kIdx + (encNat R).length + 2) ^ dq +
              ((Finset.range (R + 1)).sup fun i =>
                Te ((n, h), z ++ BitString.binaryWord kIdx i ++ []))) ≤
          QB + C_q := by
        have hR1 : R + 1 ≤ (M0 + 1) * (P + 1) := by nlinarith only [hR_le]
        have hRnat : (encNat R).length ≤ R := length_encNat_le R
        have hencQ_le : (encPair encNat (encPair (encPair encUnary encBits)
            (encPair encUnary (encPair encBits encBits)))
            (R, ((n, h), (kIdx, (z, []))))).length + R ≤
            (8 * (M0 + 1) + 12) * (P + 1) + 4 * (cA + 1) * (Tn + 1) := by
          rw [length_encPair, length_encPair, length_encPair, length_encPair, length_encPair,
            encUnary_apply, List.length_replicate, encUnary_apply, List.length_replicate,
            encBits_apply, encBits_apply, encBits_apply, List.length_nil]
          nlinarith only [hR_le, hRnat, hnP, hh_len, hkIdx_le]
        have hdq_le : (kIdx + (encNat R).length + 2) ^ dq ≤
            (2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1) := by
          have hbase : kIdx + (encNat R).length + 2 ≤ (2 * M0 + 2) * (P + 1) := by
            nlinarith only [hkIdx_le, hRnat, hR_le]
          calc (kIdx + (encNat R).length + 2) ^ dq
              ≤ ((2 * M0 + 2) * (P + 1)) ^ dq := Nat.pow_le_pow_left hbase dq
            _ ≤ ((2 * M0 + 2) * (P + 1)) ^ (d - 1) :=
                Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hdq_d1
            _ = (2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1) := mul_pow ..
        have hinner : (encPair encNat (encPair (encPair encUnary encBits)
            (encPair encUnary (encPair encBits encBits)))
            (R, ((n, h), (kIdx, (z, []))))).length + R +
            (kIdx + (encNat R).length + 2) ^ dq +
            ((Finset.range (R + 1)).sup fun i =>
              Te ((n, h), z ++ BitString.binaryWord kIdx i ++ [])) ≤
            (2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1) +
              (8 * (M0 + 1) + 12) * (P + 1) + (6 * cA + 6) * ((Tn + 1) * L) := by
          have hTnL : Tn + 1 ≤ (Tn + 1) * L := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          have hpos : 1 ≤ (Tn + 1) * L := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          have hcomb : 4 * (cA + 1) * (Tn + 1) + (cA * ((Tn + 1) * L) + cA) ≤
              (6 * cA + 6) * ((Tn + 1) * L) := by nlinarith only [hTnL, hpos]
          linarith only [hencQ_le, hdq_le, hTeSup_le, hcomb]
        have hP_pow : (P + 1) * (P + 1) ^ (d - 1) = (P + 1) ^ d := by
          rw [← pow_succ', Nat.sub_add_cancel hd_pos]
        have hP_sq : (P + 1) * (P + 1) ≤ (P + 1) ^ d :=
          (sq (P + 1)).symm ▸ Nat.pow_le_pow_right (Nat.succ_pos _) hd_ge2
        have hterm1 : ((M0 + 1) * (P + 1)) * ((2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1)) ≤
            ((M0 + 1) * (2 * M0 + 2) ^ (d - 1)) * B := by
          have heq : ((M0 + 1) * (P + 1)) * ((2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1)) =
              ((M0 + 1) * (2 * M0 + 2) ^ (d - 1)) * ((P + 1) * (P + 1) ^ (d - 1)) := by ring
          rw [heq, hP_pow]; exact Nat.mul_le_mul_left _ hB_ge_Pd
        have hterm2 : ((M0 + 1) * (P + 1)) * ((8 * (M0 + 1) + 12) * (P + 1)) ≤
            ((M0 + 1) * (8 * (M0 + 1) + 12)) * B := by
          have heq : ((M0 + 1) * (P + 1)) * ((8 * (M0 + 1) + 12) * (P + 1)) =
              ((M0 + 1) * (8 * (M0 + 1) + 12)) * ((P + 1) * (P + 1)) := by ring
          rw [heq]; exact Nat.mul_le_mul_left _ (hP_sq.trans hB_ge_Pd)
        have hterm3 : ((M0 + 1) * (P + 1)) * ((6 * cA + 6) * ((Tn + 1) * L)) ≤
            ((M0 + 1) * (6 * cA + 6)) * B := by
          have heq : ((M0 + 1) * (P + 1)) * ((6 * cA + 6) * ((Tn + 1) * L)) =
              ((M0 + 1) * (6 * cA + 6)) * ((P + 1) * ((Tn + 1) * L)) := by ring
          rw [heq]; exact Nat.mul_le_mul_left _ hB_ge_PTL
        have hmul_inner := Nat.mul_le_mul hR1 hinner
        have hdist : ((M0 + 1) * (P + 1)) *
            ((2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1) +
              (8 * (M0 + 1) + 12) * (P + 1) + (6 * cA + 6) * ((Tn + 1) * L)) =
            ((M0 + 1) * (P + 1)) * ((2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1)) +
            ((M0 + 1) * (P + 1)) * ((8 * (M0 + 1) + 12) * (P + 1)) +
            ((M0 + 1) * (P + 1)) * ((6 * cA + 6) * ((Tn + 1) * L)) := by ring
        have hsum_QB :
            ((M0 + 1) * (2 * M0 + 2) ^ (d - 1)) * B +
            ((M0 + 1) * (8 * (M0 + 1) + 12)) * B +
            ((M0 + 1) * (6 * cA + 6)) * B ≤ QB := by
          have heq : ((M0 + 1) * (2 * M0 + 2) ^ (d - 1)) * B +
              ((M0 + 1) * (8 * (M0 + 1) + 12)) * B +
              ((M0 + 1) * (6 * cA + 6)) * B + 10 * B = QB := by
            dsimp only [QB, C_q]; ring
          linarith only [heq]
        linarith only [hmul_inner, hdist, hterm1, hterm2, hterm3, hsum_QB]
      have hT_ycw_bd : T_ycw ((z, ρ), y) ≤ 180 * CB + QB + 180 * C_base + C_q := by
        rw [hT_ycw]; dsimp only [Function.comp_apply, fR, fh, fS, fρc, fρidx, fsk, fkIdx]
        change (T_Rnat ((z, ρ), y) +
          (((EAM ((z, ρ), y)).length + T_h ((z, ρ), y)) +
            (T_kIdx ((z, ρ), y) + ((EAM ((z, ρ), y)).length + (EAM ((z, ρ), y)).length)))) +
          (R + 1) *
            ((encPair encNat (encPair (encPair encUnary encBits)
              (encPair encUnary (encPair encBits encBits)))
              (R, ((n, h), (kIdx, (z, []))))).length + R +
              (kIdx + (encNat R).length + 2) ^ dq +
              ((Finset.range (R + 1)).sup fun i =>
                Te ((n, h), z ++ BitString.binaryWord kIdx i ++ []))) ≤ _
        linarith only [hT_Rnat_bd, hEAM_B, hT_h_bd, hT_kIdx_bd, hq_iter, hC_pos]
      have hdec_pow : (y_cw.length + 1) ^ ddec ≤ DB := by
        rw [length_queryCodeword]
        have hR1 : R + 1 ≤ (M0 + 1) * (P + 1) := by nlinarith only [hR_le]
        have h1 : (R + 1) ^ ddec ≤ (M0 + 1) ^ d * (P + 1) ^ d := by
          calc (R + 1) ^ ddec ≤ ((M0 + 1) * (P + 1)) ^ ddec := Nat.pow_le_pow_left hR1 ddec
            _ ≤ ((M0 + 1) * (P + 1)) ^ d :=
                Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hddec_d
            _ = (M0 + 1) ^ d * (P + 1) ^ d := mul_pow ..
        have h2 : (M0 + 1) ^ d ≤ C_dec := by
          have := Nat.mul_le_mul_right ((M0 + 1) ^ d) (Nat.succ_pos ce_dec)
          dsimp only [C_dec]; linarith only [this]
        exact h1.trans ((Nat.mul_le_mul_right _ h2).trans (Nat.mul_le_mul_left _ hB_ge_Pd))
      have hT_w_bd : T_w ((z, ρ), y) ≤ 180 * CB + QB + DB + 180 * C_base + C_q + C_dec := by
        rw [hT_w]; dsimp only [Function.comp_apply, encBits_apply, fycw, fR, fh, fS, fρc, fρidx,
          fsk, fkIdx]
        change T_ycw ((z, ρ), y) + (y_cw.length + 1) ^ ddec ≤ _
        linarith only [hT_ycw_bd, hdec_pow]
      have hwT_len_le : wT.length ≤ DB + C_dec := by
        have h1 := hce_dec y_cw
        simp only [encBits_apply] at h1; rw [length_queryCodeword] at h1
        have hR1 : R + 1 ≤ (M0 + 1) * (P + 1) := by nlinarith only [hR_le]
        have hpow : (R + 1) ^ edec ≤ (M0 + 1) ^ d * B := by
          calc (R + 1) ^ edec ≤ ((M0 + 1) * (P + 1)) ^ edec := Nat.pow_le_pow_left hR1 edec
            _ ≤ ((M0 + 1) * (P + 1)) ^ d :=
                Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hedec_d
            _ = (M0 + 1) ^ d * (P + 1) ^ d := mul_pow ..
            _ ≤ (M0 + 1) ^ d * B := Nat.mul_le_mul_left _ hB_ge_Pd
        have hmul := Nat.mul_le_mul_left ce_dec hpow
        have hce_le : ce_dec * (M0 + 1) ^ d ≤ C_dec := by
          have := Nat.mul_le_mul_right ((M0 + 1) ^ d) (Nat.le_succ ce_dec)
          dsimp only [C_dec]; linarith only [this]
        have hce2 : ce_dec ≤ C_dec :=
          (Nat.le_mul_of_pos_right ce_dec (Nat.one_le_pow _ _ (Nat.succ_pos M0))).trans hce_le
        have hmul2 : ce_dec * (R + 1) ^ edec ≤ DB :=
          hmul.trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right B hce_le)
        linarith only [h1, hmul2, hce2]
      have hpair_eq_le : (encPair encNat encNat (wT.length, ℓ n)).length ≤
          2 * DB + CB + 2 * C_dec + 2 := by
        rw [length_encPair]
        have h1 : (encNat wT.length).length ≤ wT.length := length_encNat_le _
        have h2 : (encNat (ℓ n)).length ≤ ℓ n := length_encNat_le _
        linarith only [h1, h2, hwT_len_le, hℓ_B]
      by_cases hwEq : wT.length = ℓ n
      · rw [ite_eq_left (by change decide (wT.length = ℓ n) = true; exact decide_eq_true hwEq)]
        have hVw : Tv (z, wT) ≤ CB + C_base := by
          have h0 := hV_time z wT (by simpa [n] using hwEq)
          simp only [encBits_apply] at h0
          change n + Tℓ z + Tv (z, wT) ≤ ct * t n + ct at h0
          have h1 : ct * t n + ct ≤ CB + C_base :=
            Nat.add_le_add (Nat.mul_le_mul hC3 hB_ge_t) hC3
          linarith only [h0, h1]
        change n + Tr_AM z + (n + Ts n) +
          (((EAM ((z, ρ), y)).length + Tℓ z + ℓ n) +
            ((T_w ((z, ρ), y) + ((EAM ((z, ρ), y)).length + Tℓ z + ℓ n) +
              (encPair encNat encNat (wT.length, ℓ n)).length) +
              (((EAM ((z, ρ), y)).length + T_w ((z, ρ), y)) + Tv (z, wT)))) ≤ _
        linarith only [hn_B, hTr_bd, hTq_bd, hEAM_B, hTℓ_B, hℓ_B, hT_w_bd, hpair_eq_le, hVw]
      · rw [ite_eq_right (by
          change ¬(decide (wT.length = ℓ n) = true)
          exact mt of_decide_eq_true hwEq)]
        change n + Tr_AM z + (n + Ts n) +
          (((EAM ((z, ρ), y)).length + Tℓ z + ℓ n) +
            ((T_w ((z, ρ), y) + ((EAM ((z, ρ), y)).length + Tℓ z + ℓ n) +
              (encPair encNat encNat (wT.length, ℓ n)).length) +
              (EAM ((z, ρ), y)).length)) ≤ _
        linarith only [hn_B, hTr_bd, hTq_bd, hEAM_B, hTℓ_B, hℓ_B, hT_w_bd, hpair_eq_le]
  · exact fun z hzL => am_verifier_completeness E hV_iff hLearn hzL
  · intro z hzNotL; simp only [↓reduceIte]; intro ρ y
    have hno : ∀ w : List Bool, w.length = ℓ z.length → V (z, w) = false := fun w hw => by
      cases hVw : V (z, w) with
      | false => rfl
      | true => exact absurd ((hV_iff z).mpr ⟨w, hw, hVw⟩) hzNotL
    dsimp only [V_AM]; split_ifs with hℓ0 hwEq
    · exact hno [] (by simp [hℓ0])
    · exact hno _ hwEq
    · rfl

/-- **Lemma `lem:one curve lower bounds the other`** (`NP-hardness.tex:25-28`):
Contrapositive of `claim_nondeterministic_reduction`. If `L ∉ AMTIME(Ltime, m)`, then no
`m(n)`-sample `T(n)`-time learner for `C_{L,V}` (with unary-computable `alg.samples`) can achieve
error `eccErrorConst E` with `(p(n) + 1) * (T(n) + 1) * (log₂(T(n) + 1) + 1) + (p(n) + 1)^d + t(n)
≤ O(Ltime(n))`. -/
theorem lem_one_curve_lower_bounds_the_other {t p ℓ : ℕ → ℕ} {V : List Bool × List Bool → Bool}
    {L : Set (List Bool)} (E : EfficientBinaryECC)
    (hV : IsBoundedCertVerifier encBits t p ℓ V L) (hp_ge : ∀ n, n ≤ p n)
    {Ltime m T : ℕ → ℕ} (hnotAM : L ∉ AMTIME encBits Ltime m)
    {alg : CompPACLearner (certDim E ℓ)} (hm_samp : ∀ n, alg.samples n ≤ m n)
    (hSamp : ∃ (Ts Ss : ℕ → ℕ) (cs : ℕ),
      ComputableInO alg.samples encUnary encUnary Ts Ss ∧ ∀ n, Ts n ≤ cs * T n + cs)
    (hTime : alg.RunsInTime T)
    (hLearn : alg.LearnsPAC (certConceptClass E V ℓ) (eccErrorConst E) (1 / 3)) :
    ∃ d : ℕ, ∀ C : ℕ, ¬(∀ n,
      (p n + 1) * ((T n + 1) * (Nat.log 2 (T n + 1) + 1)) + (p n + 1) ^ d + t n ≤
        C * Ltime n + C) := by
  obtain ⟨d, hAM⟩ := claim_nondeterministic_reduction E hV hp_ge hm_samp hSamp hTime hLearn
  refine ⟨d, fun C hdom => hnotAM ?_⟩
  exact AMTIMEPerfectSoundness_subset_AMTIME
    (AMTIMEPerfectSoundness_mono_of_le_mul_add (Ct := C) (Cp := 1) hdom (fun _ => by omega) hAM)

/-- **Corollary `cor:randomized reduction`** (`NP-hardness.tex:86-89`):
If `C_{L,V}` has an `m(n)`-sample, time-`T(n)` PAC learner at error `eccErrorConst E` (with
unary-computable `alg.samples`), then
`L ∈ RTIME(2^{O(m(n))} * (T(n) + 1) * (log₂(T(n) + 1) + 1) * (t(n) + 1)^d)`. -/
theorem cor_randomized_reduction {t p ℓ : ℕ → ℕ} {V : List Bool × List Bool → Bool}
    {L : Set (List Bool)} (E : EfficientBinaryECC)
    (hV : IsBoundedCertVerifier encBits t p ℓ V L) (hp_ge : ∀ n, n ≤ p n) (hpt : ∀ n, p n ≤ t n)
    {alg : CompPACLearner (certDim E ℓ)} {m T : ℕ → ℕ}
    (hm_samp : ∀ n, alg.samples n ≤ m n)
    (hSamp : ∃ (Ts Ss : ℕ → ℕ) (cs : ℕ),
      ComputableInO alg.samples encUnary encUnary Ts Ss ∧ ∀ n, Ts n ≤ cs * T n + cs)
    (hTime : alg.RunsInTime T)
    (hLearn : alg.LearnsPAC (certConceptClass E V ℓ) (eccErrorConst E) (1 / 3)) :
    ∃ c d : ℕ, L ∈ RTIME encBits fun n =>
      2 ^ (c * m n) * ((T n + 1) * (Nat.log 2 (T n + 1) + 1) * (t n + 1) ^ d) := by
  obtain ⟨d, hAM⟩ := claim_nondeterministic_reduction E hV hp_ge hm_samp hSamp hTime hLearn
  obtain ⟨c, hRT⟩ := prop_amtime_upper_bounds hAM
  refine ⟨c, d + 1, RTIME_mono_of_le_mul_add (C := 4 * 2 ^ c) (fun n => ?_) hRT⟩
  have hp_le : p n + 1 ≤ t n + 1 := Nat.add_le_add_right (hpt n) 1
  have hpow : t n + 1 ≤ (t n + 1) ^ (d + 1) := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos (t n)) (Nat.succ_pos d)
  have h1 : (p n + 1) * ((T n + 1) * (Nat.log 2 (T n + 1) + 1)) ≤
      (T n + 1) * (Nat.log 2 (T n + 1) + 1) * (t n + 1) ^ (d + 1) :=
    (mul_comm _ _).le.trans (Nat.mul_le_mul_left _ (hp_le.trans hpow))
  have h2 : (p n + 1) ^ d ≤ (T n + 1) * (Nat.log 2 (T n + 1) + 1) * (t n + 1) ^ (d + 1) :=
    ((Nat.pow_le_pow_left hp_le d).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d))).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  have h3 : t n + 1 ≤ (T n + 1) * (Nat.log 2 (T n + 1) + 1) * (t n + 1) ^ (d + 1) :=
    hpow.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hsum : (p n + 1) * ((T n + 1) * (Nat.log 2 (T n + 1) + 1)) + (p n + 1) ^ d + t n + 1 ≤
      4 * ((T n + 1) * (Nat.log 2 (T n + 1) + 1) * (t n + 1) ^ (d + 1)) := by omega
  rw [show 2 ^ (c * m n + c) = 2 ^ c * 2 ^ (c * m n) by rw [pow_add, mul_comm]]
  calc 2 ^ c * 2 ^ (c * m n) *
        ((p n + 1) * ((T n + 1) * (Nat.log 2 (T n + 1) + 1)) + (p n + 1) ^ d + t n + 1)
      ≤ 2 ^ c * 2 ^ (c * m n) *
          (4 * ((T n + 1) * (Nat.log 2 (T n + 1) + 1) * (t n + 1) ^ (d + 1))) :=
        Nat.mul_le_mul_left _ hsum
    _ = 4 * 2 ^ c * (2 ^ (c * m n) *
          ((T n + 1) * (Nat.log 2 (T n + 1) + 1) * (t n + 1) ^ (d + 1))) := by ring
    _ ≤ _ := Nat.le_add_right ..

end Papers.arxiv_2507_13222
