module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Towell, "The Beautiful Deception:
   How 256 Bits Pretend to be Infinity", arXiv:2510.12802, https://arxiv.org/abs/2510.12802.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.OneWay.NP
public import CslibFrontier.Crypto.Computational.PRGToOneWay
public import CslibFrontier.Crypto.Computational.TrapdoorFunction
public import CslibFrontier.Crypto.Primitives.PRF.ToPRG
public import Papers.arxiv_2510_12802.Kolmogorov
public import Papers.arxiv_2510_12802.Security

import Cslib.Crypto.Primitives.PRG.Asymptotic
import Cslib.Crypto.Primitives.PRG.Basic
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.EncLen

/-!
# Complexity, Computational Relativity, and Asymmetry Results for `arXiv:2510.12802`

Formalizes the complexity-theoretic, computational-relativity, arrow-of-time, and
generation-specification asymmetry results of Section 10 of Alexander Towell's
*"The Beautiful Deception: How 256 Bits Pretend to be Infinity"* (`arXiv:2510.12802`, compiled
`main.tex`), together with unconditional non-degenerate witnesses
for the paper's core constructions.

## Main definitions

* `generatorImage`, `generatorImageVerifier`: the `NP` range-membership decision problem
  `{(n, S) | ∃ s, s.length = n ∧ G s = S}` for a deterministic generator `G`.
* `prfTargetSearchGame`: the cryptographic target-localization game for a PRF (`main.tex:786`).

## Main results

* `generatorImage_mem_NP`, `exists_polyTime_distinguisher_of_image_mem_P`,
  `exists_polyTime_distinguisher_of_SAT_mem_P`,
  `lazyDigestBlockPrefix_distinguishable_of_SAT_mem_P`,
  `lazyDigestBytePrefix_distinguishable_of_SAT_mem_P`,
  `not_SAT_mem_P_of_lazyDigestBytePrefix_indistinguishable`,
  `exists_polyTime_hash_inverter_of_SAT_mem_P`: Theorem (If `P = NP`, `LazyDigest` can be
  distinguished from random in polynomial time) and its contrapositive `P ≠ NP` bet
  (`main.tex:660-672`).
* `not_randomRelativeTo_unbounded_of_expanding`, `two_theories_separation`: Laplace's demon
  distinguishes every expanding deterministic generator, separating computational randomness from
  both unbounded distinguishing and Kolmogorov incompressibility (`main.tex:649-658`, `691-703`,
  `753-763`).
* `computational_arrow_of_time`, `trapdoor_temporal_asymmetry`: formalization of the
  computational arrow of time (easy forward generation, one-way backward seed inversion,
  computational indistinguishability, and trapdoor inversion asymmetry; `main.tex:707-748`).
* `generation_query_count`, `specification_query_lower_bound`,
  `specification_queries_exponential_lower_bound`, `localization_hard_of_prf`: Theorem (The
  Generation-Specification Asymmetry) — linear `O(m)` generation vs. `Ω(2^w)` random-oracle query
  lower bound for target specification and negligible oracle-PPT localization for PRFs
  (`main.tex:781-788`).
* `witness_digestStream_algebra`, `witness_lazyDigest_constructions`,
  `witness_randomOracleMeasure_nontrivial`, `witness_xor_uniform_nontrivial`: unconditional
  non-degenerate joint-hypothesis witnesses for the concrete constructions and theorems.
-/

public section

namespace Papers.arxiv_2510_12802

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 10.3: The `P ≠ NP` Bet (`main.tex:660-672`) -/

/-- The range-membership decision problem of a deterministic generator `G`: pairs `(n, S)` such
that `S = G s` for some `n`-bit seed `s` (`main.tex:664-670`). -/
@[expose, nolint defsWithUnderscore]
def generatorImage (G : List Bool → List Bool) : Set (ℕ × List Bool) :=
  {(n, S) : ℕ × List Bool | ∃ s : List Bool, s.length = n ∧ G s = S}

/-- Verifier for `generatorImage G`: reads the first `n` bits of certificate `w` and checks
whether `G (w.take n) = S`. -/
@[expose, nolint defsWithUnderscore]
def generatorImageVerifier (G : List Bool → List Bool)
    (p : (ℕ × List Bool) × List Bool) : Bool :=
  G (p.2.take p.1.1) == p.1.2

private theorem le_length_encPair_unary_bits (p : ℕ × List Bool) :
    p.1 ≤ (encPair encUnary encBits p).length := by
  enc_len

/-- `generatorImageVerifier G` verifies `generatorImage G` with certificate length
`Polynomial.X`. -/
theorem isVerifier_generatorImageVerifier (G : List Bool → List Bool) :
    IsVerifier (encPair encUnary encBits) Polynomial.X (generatorImageVerifier G)
      (generatorImage G) := by
  refine IsVerifier.of_padding (fun ⟨n, S⟩ w hw h => ?_) fun ⟨n, S⟩ hmem => ?_
  · rw [Polynomial.eval_X] at hw
    have hn := le_length_encPair_unary_bits (n, S)
    simp only [generatorImageVerifier, beq_iff_eq] at h
    exact ⟨w.take n, by rw [List.length_take]; omega, h⟩
  · obtain ⟨s, hs, hGs⟩ := hmem
    have hn := le_length_encPair_unary_bits (n, S)
    refine ⟨s, by rw [Polynomial.eval_X]; omega, fun k => ?_⟩
    simp only [generatorImageVerifier, ← hs, List.take_left, hGs, beq_self_eq_true]

/-- For every polynomial-time generator `G`, the range-membership problem `generatorImage G` lies
in `NP (encPair encUnary encBits)` (`main.tex:664-670`). -/
theorem generatorImage_mem_NP {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) :
    generatorImage G ∈ NP (encPair encUnary encBits) := by
  refine ⟨Polynomial.X, generatorImageVerifier G, ?_, isVerifier_generatorImageVerifier G⟩
  change ComputableInPolyTime
    (fun p : (ℕ × List Bool) × List Bool => G (p.2.take p.1.1) == p.1.2)
    (encPair (encPair encUnary encBits) encBits) encBool
  have hp := ComputableInPolyTime.id' (encIn := encPair (encPair encUnary encBits) encBits)
  have htake := ComputableInPolyTime.bitsTakeWithInput hp.snd' hp.fst'.fst'
  exact (hG.comp htake).beq hp.fst'.snd'

/-- Helper connecting the real-valued advantage of a range decider `dec` to
`Cslib.Crypto.PRG.Generator.advantage_rangeAdversary`. -/
private theorem one_half_le_advantage_rangeDecider
    {G : List Bool → List Bool} {L : ℕ → ℕ}
    (hlen : ∀ s, (G s).length = L s.length)
    (dec : ℕ × List Bool → Bool)
    (hdec : ∀ n S, (n, S) ∈ generatorImage G ↔ dec (n, S) = true)
    (n : ℕ) (hstretch : n < L n) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage
        (distinguishingGame (generatorEnsemble G n) (fun S => pure (dec (n, S))))
        (distinguishingGame (BitString.uniformList (L n)) (fun S => pure (dec (n, S)))) := by
  let D : Distinguisher := fun k S => pure (dec (k, S))
  have hfn : (fun y : BitString (L n) => ProbComp.eval (D n (List.ofFn y))) =
      (PRG.wordFamily G L n).rangeAdversary := by
    funext y
    rw [show ProbComp.eval (D n (List.ofFn y)) = PMF.pure (dec (n, List.ofFn y)) from
      ProbComp.eval_pure _]
    have hiff : (n, List.ofFn y) ∈ generatorImage G ↔ ∃ s, PRG.wordFamily G L n s = y := by
      constructor
      · rintro ⟨s, hs, hGs⟩
        refine ⟨BitString.ofList n s, ?_⟩
        change BitString.ofList (L n) (G (List.ofFn (BitString.ofList n s))) = y
        rw [BitString.ofFn_ofList hs, hGs, BitString.ofList_ofFn]
      · rintro ⟨s, hs⟩
        refine ⟨List.ofFn s, List.length_ofFn, ?_⟩
        have hlenG : (G (List.ofFn s)).length = L n := by
          simpa only [List.length_ofFn] using hlen (List.ofFn s)
        have hs' : BitString.ofList (L n) (G (List.ofFn s)) = y := hs
        have := congrArg List.ofFn hs'
        simpa only [BitString.ofFn_ofList hlenG] using this
    have hbool : dec (n, List.ofFn y) = decide (∃ s, PRG.wordFamily G L n s = y) :=
      Bool.eq_iff_iff.mpr (by rw [← hdec n (List.ofFn y), decide_eq_true_iff]; exact hiff)
    exact congrArg PMF.pure hbool
  have hreal_eq : distinguishingGame (generatorEnsemble G n) (D n) =
      (PRG.wordFamily G L n).realExperiment (PRG.wordFamily G L n).rangeAdversary := by
    rw [← PRG.wordFamily_realExperiment hlen D n, hfn]
  have hideal_eq : distinguishingGame (BitString.uniformList (L n)) (D n) =
      PRG.Generator.idealExperiment (PRG.wordFamily G L n).rangeAdversary := by
    rw [← PRG.wordFamily_idealExperiment L D n, hfn]
  have hadv_coe :
      ((Game.advantage
        (distinguishingGame (generatorEnsemble G n) (D n))
        (distinguishingGame (BitString.uniformList (L n)) (D n)) : ℝ≥0) : ℝ) =
      (PRG.wordFamily G L n).advantage (PRG.wordFamily G L n).rangeAdversary := by
    rw [hreal_eq, hideal_eq]
    rfl
  have hbound := (PRG.wordFamily G L n).one_sub_card_div_le_advantage_rangeAdversary
  have hcard : 2 * Fintype.card (BitString n) ≤ Fintype.card (BitString (L n)) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc 2 * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ, mul_comm]
      _ ≤ 2 ^ L n := Nat.pow_le_pow_right (by decide) hstretch
  have hpos : (0 : ℝ) < (Fintype.card (BitString (L n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hratio : (Fintype.card (BitString n) : ℝ) / (Fintype.card (BitString (L n)) : ℝ) ≤
      1 / 2 := by
    rw [div_le_iff₀ hpos]
    have hcardR : 2 * (Fintype.card (BitString n) : ℝ) ≤
        (Fintype.card (BitString (L n)) : ℝ) := by
      exact_mod_cast hcard
    linarith
  have hreal : (1 / 2 : ℝ) ≤
      ((Game.advantage
        (distinguishingGame (generatorEnsemble G n) (D n))
        (distinguishingGame (BitString.uniformList (L n)) (D n)) : ℝ≥0) : ℝ) := by
    rw [hadv_coe]
    linarith
  exact_mod_cast hreal

/-- If `generatorImage G ∈ P (encPair encUnary encBits)` for an expanding generator `G`, then a
deterministic polynomial-time distinguisher distinguishes `G` from uniform with advantage at least
`1 / 2` at every parameter `n` (`main.tex:664-670`). -/
theorem exists_polyTime_distinguisher_of_image_mem_P
    {G : List Bool → List Bool} {L : ℕ → ℕ}
    (hlen : ∀ s, (G s).length = L s.length)
    (hstretch : ∀ n, n < L n)
    (hP : generatorImage G ∈ P (encPair encUnary encBits)) :
    (∃ D : Distinguisher, IsPPT encBool D ∧
      ∀ n, (1 / 2 : ℝ≥0) ≤
        Game.advantage
          (distinguishingGame (generatorEnsemble G n) (D n))
          (distinguishingGame (BitString.uniformList (L n)) (D n))) ∧
    ¬ ComputationallyIndistinguishable (generatorEnsemble G)
      (fun n => BitString.uniformList (L n)) := by
  obtain ⟨dec, hdec_pt, hdec⟩ := hP
  let D : Distinguisher := fun n S => pure (dec (n, S))
  have hD_ppt : IsPPT encBool D := hdec_pt.isPPTOn.isPPT
  have hD_adv : ∀ n, (1 / 2 : ℝ≥0) ≤
      Game.advantage
        (distinguishingGame (generatorEnsemble G n) (D n))
        (distinguishingGame (BitString.uniformList (L n)) (D n)) :=
    fun n => one_half_le_advantage_rangeDecider hlen dec (fun k S => hdec (k, S)) n (hstretch n)
  refine ⟨⟨D, hD_ppt, hD_adv⟩, fun hind => ?_⟩
  exact not_negligible_of_eventually_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (Filter.Eventually.of_forall hD_adv) (hind D hD_ppt)

/-- **If `P = NP` (`SAT ∈ P`), every polynomial-time expanding generator can be distinguished from
uniform random in polynomial time** with advantage at least `1 / 2` (`main.tex:664-670`). -/
theorem exists_polyTime_distinguisher_of_SAT_mem_P
    {G : List Bool → List Bool} {L : ℕ → ℕ}
    (hG : ComputableInPolyTime G encBits encBits)
    (hlen : ∀ s, (G s).length = L s.length)
    (hstretch : ∀ n, n < L n)
    (hSAT : SAT ∈ P encCNF) :
    (∃ D : Distinguisher, IsPPT encBool D ∧
      ∀ n, (1 / 2 : ℝ≥0) ≤
        Game.advantage
          (distinguishingGame (generatorEnsemble G n) (D n))
          (distinguishingGame (BitString.uniformList (L n)) (D n))) ∧
    ¬ ComputationallyIndistinguishable (generatorEnsemble G)
      (fun n => BitString.uniformList (L n)) := by
  have hNP : generatorImage G ∈ NP (encPair encUnary encBits) := generatorImage_mem_NP hG
  have hP : generatorImage G ∈ P (encPair encUnary encBits) :=
    (CookLevin.SAT_npComplete.2 (encPair encUnary encBits) (generatorImage G) hNP).mem_P hSAT
  exact exists_polyTime_distinguisher_of_image_mem_P hlen hstretch hP

/-- **Theorem (`main.tex:664-670`, full-block `LazyDigest`)**: if `P = NP` (`SAT ∈ P`), then
full-block `LazyDigest` (`lazyDigestBlockPrefix`) can be distinguished from uniformly random bit
strings in polynomial time whenever it expands (`n < ℓ n * outLen n`). -/
theorem lazyDigestBlockPrefix_distinguishable_of_SAT_mem_P
    {h : List Bool → List Bool → List Bool} {ℓ inLen outLen : ℕ → ℕ}
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encPair encBits encBits) encBits)
    (hlen : ∀ key query, query.length = inLen key.length →
      (h key query).length = outLen key.length)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n))
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) encUnary (encList encBits))
    (hstretch : ∀ n, n < ℓ n * outLen n)
    (hSAT : SAT ∈ P encCNF) :
    (∃ D : Distinguisher, IsPPT encBool D ∧
      ∀ n, (1 / 2 : ℝ≥0) ≤
        Game.advantage
          (distinguishingGame (generatorEnsemble (lazyDigestBlockPrefix h ℓ inLen x) n) (D n))
          (distinguishingGame (BitString.uniformList (ℓ n * outLen n)) (D n))) ∧
    ¬ ComputationallyIndistinguishable
      (generatorEnsemble (lazyDigestBlockPrefix h ℓ inLen x))
      (fun n => BitString.uniformList (ℓ n * outLen n)) :=
  exists_polyTime_distinguisher_of_SAT_mem_P
    (computableInPolyTime_prgFromPRF hh hx)
    (length_prgFromPRF hlen x)
    hstretch
    hSAT

/-- **Theorem (`main.tex:664-670`, byte-projected `LazyDigest`)**: if `P = NP` (`SAT ∈ P`), then
byte-projected `LazyDigest` (`h(seed || i)[0]`) can be distinguished from uniformly random bytes
in polynomial time whenever `n < 8 * ℓ n`. -/
theorem lazyDigestBytePrefix_distinguishable_of_SAT_mem_P
    {h : List Bool → List Bool → List Bool} {ℓ inLen outLen : ℕ → ℕ}
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encPair encBits encBits) encBits)
    (hlen : ∀ key query, query.length = inLen key.length →
      (h key query).length = outLen key.length)
    (hout8 : ∀ n, 8 ≤ outLen n)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n))
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) encUnary (encList encBits))
    (hstretch : ∀ n, n < 8 * ℓ n)
    (hSAT : SAT ∈ P encCNF) :
    (∃ D : Distinguisher, IsPPT encBool D ∧
      ∀ n, (1 / 2 : ℝ≥0) ≤
        Game.advantage
          (distinguishingGame (generatorEnsemble (lazyDigestBytePrefix h ℓ inLen x) n) (D n))
          (distinguishingGame (BitString.uniformList (8 * ℓ n)) (D n))) ∧
    ¬ ComputationallyIndistinguishable
      (generatorEnsemble (lazyDigestBytePrefix h ℓ inLen x))
      (fun n => BitString.uniformList (8 * ℓ n)) :=
  exists_polyTime_distinguisher_of_SAT_mem_P
    (computableInPolyTime_lazyDigestBytePrefix hh hx)
    (length_lazyDigestBytePrefix hlen hout8 x)
    hstretch
    hSAT

/-- **Contrapositive ("The `P ≠ NP` Bet", `main.tex:660-672`)**: computational indistinguishability
of an expanding byte-projected `LazyDigest` implies `SAT ∉ P` (and `P ≠ NP`). -/
theorem not_SAT_mem_P_of_lazyDigestBytePrefix_indistinguishable
    {h : List Bool → List Bool → List Bool} {ℓ inLen outLen : ℕ → ℕ}
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encPair encBits encBits) encBits)
    (hlen : ∀ key query, query.length = inLen key.length →
      (h key query).length = outLen key.length)
    (hout8 : ∀ n, 8 ≤ outLen n)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n))
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) encUnary (encList encBits))
    (hstretch : ∀ n, n < 8 * ℓ n)
    (hind : ComputationallyIndistinguishable
      (generatorEnsemble (lazyDigestBytePrefix h ℓ inLen x))
      (fun n => BitString.uniformList (8 * ℓ n))) :
    SAT ∉ P encCNF ∧ P (encPair encUnary encBits) ≠ NP (encPair encUnary encBits) := by
  refine ⟨fun hSAT => (lazyDigestBytePrefix_distinguishable_of_SAT_mem_P hh hlen hout8 x hx
    hstretch hSAT).2 hind, fun hEq => ?_⟩
  have hNP : generatorImage (lazyDigestBytePrefix h ℓ inLen x) ∈ NP (encPair encUnary encBits) :=
    generatorImage_mem_NP (computableInPolyTime_lazyDigestBytePrefix hh hx)
  exact (exists_polyTime_distinguisher_of_image_mem_P
    (length_lazyDigestBytePrefix hlen hout8 x) hstretch (hEq ▸ hNP)).2 hind

/-- **Hash inversion under `P = NP`** (`main.tex:669`): if `SAT ∈ P`, every polynomial-time
function `f` admits a deterministic polynomial-time length-conditioned inverter. -/
theorem exists_polyTime_hash_inverter_of_SAT_mem_P
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    (hSAT : SAT ∈ P encCNF) :
    ∃ inverse : ℕ × List Bool → List Bool,
      ComputableInPolyTime inverse (encPair encUnary encBits) encBits ∧
        ∀ x, f (inverse (x.length, f x)) = f x :=
  exists_inverse_of_preimagePrefix_mem_P
    ((CookLevin.SAT_npComplete.2 encPreimagePrefix (preimagePrefix f)
      (preimagePrefix_mem_NP hf)).mem_P hSAT)

/-! ### Sections 10.2 & 10.5.3: Computational Relativity (`main.tex:649-658`, `753-763`) -/

/-- **Laplace's Demon theorem (`main.tex:691-703`, `761`)**: no expanding deterministic generator
is random relative to the class of all (computationally unbounded) distinguishers. -/
theorem not_randomRelativeTo_unbounded_of_expanding
    {G : List Bool → List Bool} {L : ℕ → ℕ}
    (hlen : ∀ s, (G s).length = L s.length)
    (hstretch : ∀ᶠ n in Filter.atTop, n < L n) :
    ¬ RandomRelativeTo (fun _ => True) (generatorEnsemble G) L := by
  classical
  intro hrand
  let dec : ℕ × List Bool → Bool := fun p => decide (p ∈ generatorImage G)
  let D : Distinguisher := fun n S => pure (dec (n, S))
  have hdec : ∀ n S, (n, S) ∈ generatorImage G ↔ dec (n, S) = true := fun n S => by
    simp [dec]
  have hneg := hrand.negligible (D := D) trivial
  have hge : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ≥0) ≤
      Game.advantage
        (distinguishingGame (generatorEnsemble G n) (D n))
        (distinguishingGame (BitString.uniformList (L n)) (D n)) := by
    filter_upwards [hstretch] with n hn
    exact one_half_le_advantage_rangeDecider hlen dec hdec n hn
  exact not_negligible_of_eventually_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) hge hneg

/-- **Separation of the Two Theories of Randomness (`main.tex:649-658`, `753-763`)**:
byte-projected `LazyDigest` built from a PRF with `8 ≤ outLen n` and `n < 8 * ℓ n`
simultaneously:
1. passes computational randomness relative to PPT observers (`RandomRelativeTo (IsPPT encBool)`),
2. fails randomness relative to unbounded observers (`¬ RandomRelativeTo (fun _ => True)`), and
3. fails Kolmogorov incompressibility on computable streams (`K(S[0..m]) ≤ |s| + c + O(log m)`). -/
theorem two_theories_separation
    {h : List Bool → List Bool → List Bool} {ℓ inLen outLen : ℕ → ℕ}
    (hh : PseudorandomFunctionOver inLen outLen h)
    (hout8 : ∀ n, 8 ≤ outLen n)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n))
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) encUnary (encList encBits))
    (hstretch : ∀ n, n < 8 * ℓ n)
    (encIdx : ℕ → List Bool)
    (hh_comp : Computable₂ h) (henc_comp : Computable encIdx) :
    RandomRelativeTo (IsPPT encBool)
        (generatorEnsemble (lazyDigestBytePrefix h ℓ inLen x)) (fun n => 8 * ℓ n) ∧
      ¬ RandomRelativeTo (fun _ => True)
        (generatorEnsemble (lazyDigestBytePrefix h ℓ inLen x)) (fun n => 8 * ℓ n) ∧
      ∃ algLen : ℕ, ∀ (seed : List Bool) (m : ℕ),
        Cslib.Kolmogorov.DescriptionMethod.universal.complexity
            (Encodable.encode ((streamTruncate (lazyDigestStream h encIdx seed) m).flatten)) ≤
          seed.length + algLen + (3 * Nat.log 2 (m + 1) + 4) := by
  have hprg := lazyDigestBytePrefix_prg hh hout8 x hx hstretch
  refine ⟨randomRelativeTo_ppt_iff.mpr hprg.indistinguishable,
    not_randomRelativeTo_unbounded_of_expanding
      (length_lazyDigestBytePrefix hh.length_eq hout8 x)
      (Filter.Eventually.of_forall hstretch),
    information_content_lazyDigest hh_comp henc_comp⟩

/-! ### Section 10.5: Theorem (The Computational Arrow of Time, `main.tex:707-748`) -/

/-- **Theorem (The Computational Arrow of Time, `main.tex:707-715`, `747`)**:
for byte-projected `LazyDigest` built from a PRF with `8 ≤ outLen n`, `n < 8 * ℓ n`, and
`2 * n ≤ 8 * ℓ n`, computationally bounded observers experience a provable one-way temporal
asymmetry:
1. **Forward generation is efficient** (`ComputableInPolyTime`),
2. **Backward inversion (recovering a seed from output) is computationally infeasible**
   (`Cslib.Crypto.OneWay`),
3. **Future outputs appear computationally indistinguishable from uniform randomness**
   (`RandomRelativeTo (IsPPT encBool)`),
4. **Unbounded observers ("Laplace's demon") still break the illusion**
   (`¬ RandomRelativeTo (fun _ => True)`). -/
theorem computational_arrow_of_time
    {h : List Bool → List Bool → List Bool} {ℓ inLen outLen : ℕ → ℕ}
    (hh : PseudorandomFunctionOver inLen outLen h)
    (hout8 : ∀ n, 8 ≤ outLen n)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n))
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) encUnary (encList encBits))
    (hstretch : ∀ n, n < 8 * ℓ n)
    (hdouble : ∀ n, 2 * n ≤ 8 * ℓ n) :
    ComputableInPolyTime (lazyDigestBytePrefix h ℓ inLen x) encBits encBits ∧
      OneWay (lazyDigestBytePrefix h ℓ inLen x) ∧
      RandomRelativeTo (IsPPT encBool)
        (generatorEnsemble (lazyDigestBytePrefix h ℓ inLen x)) (fun n => 8 * ℓ n) ∧
      ¬ RandomRelativeTo (fun _ => True)
        (generatorEnsemble (lazyDigestBytePrefix h ℓ inLen x)) (fun n => 8 * ℓ n) := by
  have hprg := lazyDigestBytePrefix_prg hh hout8 x hx hstretch
  exact ⟨hprg.polyTime, hprg.oneWay hdouble,
    randomRelativeTo_ppt_iff.mpr hprg.indistinguishable,
    not_randomRelativeTo_unbounded_of_expanding
      (length_lazyDigestBytePrefix hh.length_eq hout8 x)
      (Filter.Eventually.of_forall hstretch)⟩

/-- **Trapdoor functions as temporal asymmetry (`main.tex:735-745`)**: for any correct one-way
trapdoor function family `T`, possessing the trapdoor secret `sk` enables exact inversion of
`T.eval (T.publicKey sk)` (which is injective), while inversion without `sk` is infeasible for
every uniform PPT inverter. -/
theorem trapdoor_temporal_asymmetry {PK SK : Type} {X Y : PK → Type}
    [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    (T : ℕ → TrapdoorFunction PK SK X Y)
    (encPK : PK ↪ List Bool) (encX : (pk : PK) → X pk ↪ List Bool)
    (encY : (pk : PK) → Y pk ↪ List Bool)
    (hcorr : ∀ n, (T n).Correct)
    (how : TrapdoorFunction.OneWay T encPK encX encY) :
    (∀ n sk, sk ∈ (T n).keyGen.support →
      Function.Injective ((T n).eval ((T n).publicKey sk)) ∧
      ∀ x, (T n).invert sk ((T n).eval ((T n).publicKey sk) x) = x) ∧
    TrapdoorFunction.OneWay T encPK encX encY :=
  ⟨fun n sk hsk => ⟨(hcorr n).injective hsk, fun x => hcorr n sk hsk x⟩, how⟩

/-! ### Section 10.6: Theorem (The Generation-Specification Asymmetry, `main.tex:781-788`) -/

/-- **Generation is linear (`main.tex:784`)**: querying `m` distinct indices `x : Fin m ↪ D` from
an oracle requires exactly `m` oracle queries (`Cslib.Crypto.PRF.isQueryBounded_queryPoints`). -/
theorem generation_query_count {D R : Type} {m : ℕ} (x : Fin m ↪ D) :
    (PRF.queryPoints (R := R) x).IsQueryBounded m :=
  PRF.isQueryBounded_queryPoints x

/-- Auxiliary lazy-oracle probability bound: starting from a random-oracle cache containing no
entry equal to `y`, any adaptive randomized oracle program making at most `q` external queries
populates some cache entry with `y` with probability at most `q / |R|`. -/
private theorem lazy_cache_hit_prob_le {D R α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] [DecidableEq R] (y : R) :
    ∀ {q : ℕ} {prog : ProbOracleComp (fun _ : D => R) α},
      prog.IsQueryBounded q →
      ∀ cache : RandomOracle.Cache (fun _ : D => R),
        (∀ z, cache z ≠ some y) →
        ((ProbOracleComp.runWith
          (RandomOracle.answer fun _ : D => PMF.uniformOfFintype R) prog cache).map
            fun p => decide (∃ z, p.2 z = some y)) true ≤
          (q : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ := by
  intro q prog hq
  induction hq with
  | pure a n =>
    intro cache hno
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_apply]
    have hnot : ¬ ∃ z, cache z = some y := fun ⟨z, hz⟩ => hno z hz
    simp [hnot]
  | liftBind call cont n hcont ih =>
    intro cache hno
    cases call with
    | inl k =>
      have hrun :
          ProbOracleComp.runWith
            (RandomOracle.answer fun _ : D => PMF.uniformOfFintype R)
            (OracleComp.query (Sum.inl k) >>= cont) cache =
          (ProbComp.unifOracle k).bind fun r =>
            ProbOracleComp.runWith
              (RandomOracle.answer fun _ : D => PMF.uniformOfFintype R) (cont r) cache := by
        simp [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
          OracleComp.interpret_query, StateT.run_bind, StateT.run_lift]
      rw [hrun, PMF.map_bind, PMF.bind_apply]
      have hcost : n + Sum.elim (fun _ : ℕ => 0) (fun _ : D => 1) (Sum.inl k) = n := rfl
      rw [hcost]
      calc ∑' r, ProbComp.unifOracle k r *
              ((ProbOracleComp.runWith
                (RandomOracle.answer fun _ : D => PMF.uniformOfFintype R) (cont r) cache).map
                  fun p => decide (∃ z, p.2 z = some y)) true
          ≤ ∑' r, ProbComp.unifOracle k r * ((n : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹) :=
            tsum_le_tsum fun r => by gcongr; exact ih r cache hno
        _ = (∑' r, ProbComp.unifOracle k r) * ((n : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹) :=
            ENNReal.tsum_mul_right
        _ = (n : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ := by rw [PMF.tsum_coe, one_mul]
    | inr x =>
      have hrun :
          ProbOracleComp.runWith
            (RandomOracle.answer fun _ : D => PMF.uniformOfFintype R)
            (OracleComp.query (Sum.inr x) >>= cont) cache =
          (RandomOracle.answer (fun _ : D => PMF.uniformOfFintype R) x cache).bind fun vc =>
            ProbOracleComp.runWith
              (RandomOracle.answer fun _ : D => PMF.uniformOfFintype R) (cont vc.1) vc.2 := by
        simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
          OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind]
        rfl
      rw [hrun, PMF.map_bind]
      have hcost : n + Sum.elim (fun _ : ℕ => 0) (fun _ : D => 1) (Sum.inr x) = n + 1 := rfl
      rw [hcost]
      cases hcx : cache x with
      | some v =>
        rw [RandomOracle.answer_of_some _ _ _ _ hcx, PMF.pure_bind]
        refine (ih v cache hno).trans ?_
        gcongr
        omega
      | none =>
        rw [RandomOracle.answer_of_none _ _ _ hcx, PMF.bind_map, PMF.bind_apply]
        have hterm : ∀ v : R,
            PMF.uniformOfFintype R v *
              ((ProbOracleComp.runWith
                (RandomOracle.answer fun _ : D => PMF.uniformOfFintype R) (cont v)
                (Function.update cache x (some v))).map
                  fun p => decide (∃ z, p.2 z = some y)) true ≤
            (if v = y then (Fintype.card R : ℝ≥0∞)⁻¹ else 0) +
              PMF.uniformOfFintype R v * ((n : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹) := by
          intro v
          by_cases hvy : v = y
          · subst hvy
            simp only [↓reduceIte, PMF.uniformOfFintype_apply]
            have hle1 : ((ProbOracleComp.runWith
                (RandomOracle.answer fun _ : D => PMF.uniformOfFintype R) (cont v)
                (Function.update cache x (some v))).map
                  fun p => decide (∃ z, p.2 z = some v)) true ≤ 1 := PMF.coe_le_one _ _
            calc (Fintype.card R : ℝ≥0∞)⁻¹ * _ ≤ (Fintype.card R : ℝ≥0∞)⁻¹ * 1 := by gcongr
              _ = (Fintype.card R : ℝ≥0∞)⁻¹ := mul_one _
              _ ≤ (Fintype.card R : ℝ≥0∞)⁻¹ + _ := le_self_add
          · simp only [hvy, ↓reduceIte, zero_add]
            have hno' : ∀ z, Function.update cache x (some v) z ≠ some y := by
              intro z
              by_cases hz : z = x
              · subst hz
                simp [hvy]
              · simp [hz, hno z]
            have := ih v _ hno'
            gcongr
        calc ∑' v : R, PMF.uniformOfFintype R v * _
            ≤ ∑' v : R, ((if v = y then (Fintype.card R : ℝ≥0∞)⁻¹ else 0) +
                PMF.uniformOfFintype R v * ((n : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹)) :=
              tsum_le_tsum hterm
          _ = (∑' v : R, if v = y then (Fintype.card R : ℝ≥0∞)⁻¹ else 0) +
                ∑' v : R, PMF.uniformOfFintype R v * ((n : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹) :=
              tsum_add
          _ = (Fintype.card R : ℝ≥0∞)⁻¹ +
                (∑' v : R, PMF.uniformOfFintype R v) *
                  ((n : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹) := by
              rw [tsum_ite_eq, ENNReal.tsum_mul_right]
          _ = (Fintype.card R : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ := by
              rw [PMF.tsum_coe, one_mul]
          _ = ((n + 1 : ℕ) : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ := by
              push_cast
              ring

/-- **Specification query lower bound in the random oracle model (`main.tex:785`)**:
against a uniform random function `O : D → R`, ANY adaptive randomized oracle algorithm `A`
making at most `q` queries outputs a pre-image `x` with `O x = y` with probability at most
`(q + 1) / |R|`. -/
theorem specification_query_lower_bound {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] [DecidableEq R]
    (y : R) {q : ℕ} (A : ProbOracleComp (fun _ : D => R) D) (hq : A.IsQueryBounded q) :
    ((PMF.uniformOfFintype (D → R)).bind fun table =>
      (OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (table x)) A).map
          fun x => decide (table x = y)) true ≤
      ((q + 1 : ℕ) : ℝ≥0∞) / (Fintype.card R : ℝ≥0∞) := by
  let dist : D → PMF R := fun _ => PMF.uniformOfFintype R
  have hcomp := RandomOracle.run_interpret_answer_complete_prob dist A (fun _ => none)
  have heq :
      ((PMF.uniformOfFintype (D → R)).bind fun table =>
        (OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (table x)) A).map
            fun x => decide (table x = y)) =
      (ProbOracleComp.runWith (RandomOracle.answer dist) A (fun _ => none)).bind fun p =>
        (RandomOracle.complete dist p.2).map fun table => decide (table p.1 = y) := by
    have h1 := congrArg (PMF.map fun xt : D × (D → R) => decide (xt.2 xt.1 = y)) hcomp
    simp only [RandomOracle.complete_empty, Probability.PMF.monad_bind_eq_bind,
      PMF.map_bind, PMF.map_comp, Function.comp_def] at h1
    dsimp only [dist] at h1
    rw [Probability.PMF.pi_uniformOfFintype] at h1
    exact h1.symm
  rw [heq, PMF.bind_apply]
  have hstep : ∀ p : D × RandomOracle.Cache (fun _ : D => R),
      ((RandomOracle.complete dist p.2).map fun table => decide (table p.1 = y)) true ≤
        (if ∃ z, p.2 z = some y then (1 : ℝ≥0∞) else 0) + (Fintype.card R : ℝ≥0∞)⁻¹ := by
    intro ⟨x, cache⟩
    cases hcx : cache x with
    | some v =>
      by_cases hvy : v = y
      · subst hvy
        have hex : ∃ z, cache z = some v := ⟨x, hcx⟩
        simp only [hex, ↓reduceIte]
        exact (PMF.coe_le_one _ _).trans le_self_add
      · have hzero : ((RandomOracle.complete dist cache).map
            fun table => decide (table x = y)) true = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro table
          by_cases ht : table ∈ (RandomOracle.complete dist cache).support
          · have htx : table x = v := RandomOracle.complete_agrees dist cache table ht x v hcx
            have hdec : decide (table x = y) = false := decide_eq_false (by rw [htx]; exact hvy)
            simp [hdec]
          · rw [PMF.mem_support_iff, not_not] at ht
            simp [ht]
        rw [hzero]
        exact bot_le
    | none =>
      have hmarg : (RandomOracle.complete dist cache).map (fun table => table x) =
          PMF.uniformOfFintype R := by
        unfold RandomOracle.complete
        have hproj := Probability.PMF.pi_map_comp_injective
          (fun q => (cache q).elim (dist q) PMF.pure)
          (e := fun _ : Unit => x) (fun _ _ _ => rfl)
        have h1 := congrArg (PMF.map fun f : Unit → R => f ()) hproj
        rw [PMF.map_comp] at h1
        have hleft : (fun table : D → R => table x) = (fun f : Unit → R => f ()) ∘
            (fun (a : D → R) (_ : Unit) => a x) := rfl
        rw [hleft, h1]
        have hpi : (Probability.PMF.pi fun _ : Unit => (cache x).elim (dist x) PMF.pure) =
            Probability.PMF.pi fun _ : Unit => dist x := by
          simp [hcx]
        rw [hpi]
        ext r
        rw [PMF.map_apply, tsum_eq_single (fun _ : Unit => r)]
        · simp [Probability.PMF.pi_apply, dist]
        · intro f hf
          have hne : r ≠ f () := fun h => hf (funext fun u => by cases u; exact h.symm)
          simp [hne]
      have heq_y : ((RandomOracle.complete dist cache).map
          fun table => decide (table x = y)) true = (Fintype.card R : ℝ≥0∞)⁻¹ := by
        have hcomp2 : (fun table : D → R => decide (table x = y)) =
            (fun r : R => decide (r = y)) ∘ (fun table : D → R => table x) := rfl
        rw [hcomp2, ← PMF.map_comp, hmarg, PMF.map_apply, tsum_eq_single y]
        · simp [PMF.uniformOfFintype_apply]
        · intro r hr
          simp [hr]
      rw [heq_y]
      exact le_add_self
  have hsum_le :
      ∑' p, ProbOracleComp.runWith (RandomOracle.answer dist) A (fun _ => none) p *
        ((RandomOracle.complete dist p.2).map fun table => decide (table p.1 = y)) true ≤
      ∑' p, ProbOracleComp.runWith (RandomOracle.answer dist) A (fun _ => none) p *
        ((if ∃ z, p.2 z = some y then (1 : ℝ≥0∞) else 0) + (Fintype.card R : ℝ≥0∞)⁻¹) :=
    tsum_le_tsum fun p => by gcongr; exact hstep p
  have hhit_eq :
      ∑' p, ProbOracleComp.runWith (RandomOracle.answer dist) A (fun _ => none) p *
        (if ∃ z, p.2 z = some y then (1 : ℝ≥0∞) else 0) =
      ((ProbOracleComp.runWith (RandomOracle.answer dist) A (fun _ => none)).map
        fun p => decide (∃ z, p.2 z = some y)) true := by
    rw [PMF.map_apply]
    refine tsum_congr fun p => ?_
    by_cases h : ∃ z, p.2 z = some y <;> simp [h]
  have hhit_le := lazy_cache_hit_prob_le y hq (fun _ => none) (fun z => by simp)
  calc _ ≤ ∑' p, ProbOracleComp.runWith (RandomOracle.answer dist) A (fun _ => none) p *
            ((if ∃ z, p.2 z = some y then (1 : ℝ≥0∞) else 0) + (Fintype.card R : ℝ≥0∞)⁻¹) :=
          hsum_le
    _ = (∑' p, ProbOracleComp.runWith (RandomOracle.answer dist) A (fun _ => none) p *
            (if ∃ z, p.2 z = some y then (1 : ℝ≥0∞) else 0)) +
          (∑' p, ProbOracleComp.runWith (RandomOracle.answer dist) A (fun _ => none) p *
            (Fintype.card R : ℝ≥0∞)⁻¹) := by
          simp_rw [mul_add]
          exact tsum_add
    _ = ((ProbOracleComp.runWith (RandomOracle.answer dist) A (fun _ => none)).map
            fun p => decide (∃ z, p.2 z = some y)) true + (Fintype.card R : ℝ≥0∞)⁻¹ := by
          rw [hhit_eq, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ (q : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ + (Fintype.card R : ℝ≥0∞)⁻¹ := by
          gcongr
    _ = ((q + 1 : ℕ) : ℝ≥0∞) / (Fintype.card R : ℝ≥0∞) := by
          rw [div_eq_mul_inv]
          push_cast
          ring

/-- **Exponential query lower bound for `w`-bit target specification (`main.tex:785`)**:
finding an input mapping to a target `w`-bit digest `y : BitString w` with success probability at
least `p` requires at least `p * 2 ^ w - 1` random-oracle queries. -/
theorem specification_queries_exponential_lower_bound {D : Type} [Fintype D] [DecidableEq D]
    {w q : ℕ} (y : BitString w) (A : ProbOracleComp (fun _ : D => BitString w) D)
    (hq : A.IsQueryBounded q) {p : ℝ}
    (hp : p ≤ (((PMF.uniformOfFintype (D → BitString w)).bind fun table =>
      (OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (table x)) A).map
          fun x => decide (table x = y)) true).toReal) :
    p * (2 : ℝ) ^ w - 1 ≤ (q : ℝ) := by
  have hle := specification_query_lower_bound y A hq
  have hcard : Fintype.card (BitString w) = 2 ^ w := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have htop : (((q + 1 : ℕ) : ℝ≥0∞) / (Fintype.card (BitString w) : ℝ≥0∞)) ≠ ⊤ := by
    rw [hcard]
    exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)
  have hreal : (((PMF.uniformOfFintype (D → BitString w)).bind fun table =>
      (OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (table x)) A).map
          fun x => decide (table x = y)) true).toReal ≤
      ((q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ w := by
    have h1 := ENNReal.toReal_mono htop hle
    simpa only [hcard, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, Nat.cast_pow, Nat.cast_ofNat] using h1
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  have hcomb : p ≤ ((q : ℝ) + 1) / (2 : ℝ) ^ w := by
    have := hp.trans hreal
    push_cast at this
    exact this
  have hmul := (le_div_iff₀ h2pos).mp hcomb
  linarith

/-- Target-localization experiment for a length-preserving PRF `family` (`main.tex:786`):
sample an `n`-bit key `k` and a uniform `n`-bit target output `y`, run an oracle adversary
`adversary n y` with oracle access to `family k`, and succeed iff it returns an `n`-bit index `x`
with `family k x = y`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def prfTargetSearchGame (family : List Bool → List Bool → List Bool)
    (adversary : ℕ → List Bool → WordOracleComp Unit (List Bool)) (n : ℕ) : ProbComp Bool := do
  let key ← BitString.sampleList n
  let target ← BitString.sampleList n
  let x ← (adversary n target).run fun req => pure (prfOracle family n key req.2)
  return (decide (x.length = n) && (family key x == target))

private noncomputable def prfTargetSearchDistinguisher
    (adversary : ℕ → List Bool → WordOracleComp Unit (List Bool)) : OracleDistinguisher :=
  fun n _ => do
    let target ← ProbOracleComp.sample (BitString.sampleList n)
    let x ← adversary n target
    if x.length = n then
      (fun y => y == target) <$> (List.take n <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), x))
    else
      pure false

private theorem isOraclePPT_prfTargetSearchDistinguisher
    {adversary : ℕ → List Bool → WordOracleComp Unit (List Bool)}
    (hA : IsOraclePPT encBits adversary) :
    IsOraclePPT encBool (prfTargetSearchDistinguisher adversary) := by
  let E1 := encPair encUnary encBits
  let E2 := encPair E1 encBits
  let E3 := encPair E2 encBits
  have hsample : IsOraclePPTOn (Operation := Unit) E1 encBits
      (fun p : ℕ × List Bool => ProbOracleComp.sample (BitString.sampleList p.1)) :=
    (ComputableInPolyTime.sampleList (ComputableInPolyTime.fst encUnary encBits)).isOraclePPTOn
  have hadv : IsOraclePPTOn E2 encBits
      (fun p : (ℕ × List Bool) × List Bool => adversary p.1.1 p.2) :=
    hA.preprocess ((ComputableInPolyTime.fst encUnary encBits).comp
      (ComputableInPolyTime.fst E1 encBits) |>.prod (ComputableInPolyTime.snd E1 encBits))
  have hcond : ComputableInPolyTime
      (fun s : ((ℕ × List Bool) × List Bool) × List Bool => decide (s.2.length = s.1.1.1))
      E3 encBool := by
    have heq : (fun s : ((ℕ × List Bool) × List Bool) × List Bool =>
        decide (s.2.length = s.1.1.1)) =
        (fun s : ((ℕ × List Bool) × List Bool) × List Bool => s.2.length == s.1.1.1) := by
      funext s; by_cases h : s.2.length = s.1.1.1 <;> simp [h]
    rw [heq]
    have h1 : ComputableInPolyTime
        (fun s : ((ℕ × List Bool) × List Bool) × List Bool => s.2.length) E3 encUnary := by
      dsimp only [E3, E2, E1]; fun_prop
    have h2 : ComputableInPolyTime
        (fun s : ((ℕ × List Bool) × List Bool) × List Bool => s.1.1.1) E3 encUnary := by
      dsimp only [E3, E2, E1]; fun_prop
    exact ComputableInPolyTime.unary_beq h1 h2
  have hquery : IsOraclePPTOn E3 encBits
      (fun s : ((ℕ × List Bool) × List Bool) × List Bool =>
        List.take s.1.1.1 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), s.2)) :=
    IsOraclePPTOn.query_take ()
      (by dsimp only [E3, E2, E1]; fun_prop)
      (by dsimp only [E3, E2, E1]; fun_prop)
  have hbeq : ComputableInPolyTime
      (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => t.2 == t.1.1.2)
      (encPair E3 encBits) encBool := by
    have h1 : ComputableInPolyTime
        (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => t.2)
        (encPair E3 encBits) encBits := by
      dsimp only [E3, E2, E1]; fun_prop
    have h2 : ComputableInPolyTime
        (fun t : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => t.1.1.2)
        (encPair E3 encBits) encBits := by
      dsimp only [E3, E2, E1]; fun_prop
    exact h1.beq h2
  have hthen : IsOraclePPTOn E3 encBool
      (fun s : ((ℕ × List Bool) × List Bool) × List Bool =>
        (fun y => y == s.1.2) <$> (List.take s.1.1.1 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), s.2))) :=
    hquery.map_with (f := fun s y => y == s.1.2) hbeq
  have helse : IsOraclePPTOn (Operation := Unit) E3 encBool
      (fun _ : ((ℕ × List Bool) × List Bool) × List Bool => pure false) :=
    (ComputableInPolyTime.const (encIn := E3) (encOut := encBool) false).isOraclePPTOn
  have hbranch : IsOraclePPTOn E3 encBool
      (fun s : ((ℕ × List Bool) × List Bool) × List Bool =>
        if s.2.length = s.1.1.1 then
          (fun y => y == s.1.2) <$> (List.take s.1.1.1 <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), s.2))
        else pure false) := by
    simpa only [decide_eq_true_eq] using IsOraclePPTOn.ite hcond hthen helse
  have hstep2 := hadv.bind_with
    (second := fun (p : (ℕ × List Bool) × List Bool) (x : List Bool) =>
      if x.length = p.1.1 then
        (fun y => y == p.2) <$> (List.take p.1.1 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), x))
      else pure false) hbranch
  exact hsample.bind_with
    (second := fun (p : ℕ × List Bool) (target : List Bool) => do
      let x ← adversary p.1 target
      if x.length = p.1 then
        (fun y => y == target) <$> (List.take p.1 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), x))
      else pure false) hstep2

private theorem negligible_of_le {f g : ℕ → ℝ≥0} (hg : Negligible g) (hle : ∀ n, f n ≤ g n) :
    Negligible f := by
  intro k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hg k)
    (fun _ => bot_le) (fun n => by have := hle n; gcongr)

private theorem isCostBounded_map {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {cost : ι → ℕ} {prog : OracleComp spec α} {q : ℕ}
    (h : OracleComp.IsCostBounded cost prog q) (f : α → β) :
    OracleComp.IsCostBounded cost (f <$> prog) q := by
  have hmap : f <$> prog = prog >>= fun a => pure (f a) := (bind_pure_comp f prog).symm
  rw [hmap]
  simpa using h.bind fun a => OracleComp.IsCostBounded.pure (f a) 0

/-- **Localization is computationally infeasible for a PRF (`main.tex:786`)**:
given oracle access to a length-preserving `PseudorandomFunction family` under a hidden key `k`
and a uniform target `y ∈ {0,1}^n`, every uniform oracle-PPT algorithm finds an `n`-bit index `x`
with `family k x = y` with only negligible probability. -/
theorem localization_hard_of_prf {family : List Bool → List Bool → List Bool}
    (hfamily : PseudorandomFunction family)
    (adversary : ℕ → List Bool → WordOracleComp Unit (List Bool))
    (hA : IsOraclePPT encBits adversary) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (prfTargetSearchGame family adversary n)) := by
  let D := prfTargetSearchDistinguisher adversary
  have hD : IsOraclePPT encBool D := isOraclePPT_prfTargetSearchDistinguisher hA
  have hneg_adv := hfamily.secure D hD
  have hreal_eq : ∀ n,
      ProbComp.eval (prfTargetSearchGame family adversary n) =
        ProbComp.eval (prfRealGame id family D n) := by
    intro n
    simp only [prfTargetSearchGame, prfRealGame, D, prfTargetSearchDistinguisher,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
      BitString.eval_sampleList, id_eq]
    apply Probability.PMF.bind_congr_on_support
    intro k hk_mem
    have hk : k.length = n := BitString.length_of_mem_support_uniformList hk_mem
    congr 1 with target : 1
    congr 1 with x : 1
    by_cases hx : x.length = n
    · simp only [hx, ↓reduceIte, decide_true, Bool.true_and, ProbOracleComp.run_map,
        ProbOracleComp.run_query, map_pure, prfOracle, ProbComp.eval_pure]
      have hlen : (family k x).length = n := by
        simpa only [id_eq, hk] using hfamily.length_eq k x (by simp [hk, hx])
      rw [List.take_of_length_le hlen.le]
    · simp only [hx, ↓reduceIte, decide_false, Bool.false_and, ProbOracleComp.run_pure,
        ProbComp.eval_pure]
  obtain ⟨c, d, hqb⟩ := hA.query_bounds
  have hideal_le : ∀ n,
      Game.succProbability (ProbComp.eval (prfIdealGame id id D n)) ≤
        (((c * (2 * n + 2) ^ d + 1 : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n)) := by
    intro n
    simp only [Game.succProbability]
    have hev : ProbComp.eval (prfIdealGame id id D n) =
        (BitString.uniformList n).bind fun target =>
          (PMF.uniformOfFintype (BitString n → BitString n)).bind fun table =>
            (OracleComp.interpret
              (OracleComp.sumHandler ProbComp.unifOracle
                fun req => PMF.pure (randomFunctionOracle n table req.2))
              (adversary n target)).map fun x =>
                decide (x.length = n) &&
                  (List.ofFn (table (BitString.ofList n x)) == target) := by
      simp only [prfIdealGame, D, prfTargetSearchDistinguisher, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
        BitString.eval_sampleList, id_eq]
      rw [PMF.bind_comm]
      congr 1 with target : 1
      congr 1 with table : 1
      rw [ProbOracleComp.eval_run, PMF.map, Function.comp_def]
      congr 1 with x : 1
      by_cases hx : x.length = n
      · simp only [hx, ↓reduceIte, decide_true, Bool.true_and, ProbOracleComp.run_map,
          ProbOracleComp.run_query, map_pure, randomFunctionOracle, ProbComp.eval_pure]
        rw [List.take_of_length_le (by simp)]
      · simp only [hx, ↓reduceIte, decide_false, Bool.false_and, ProbOracleComp.run_pure,
          ProbComp.eval_pure]
    have hpt : ∀ target ∈ (BitString.uniformList n).support,
        ((PMF.uniformOfFintype (BitString n → BitString n)).bind fun table =>
          (OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifOracle
              fun req => PMF.pure (randomFunctionOracle n table req.2))
            (adversary n target)).map fun x =>
              decide (x.length = n) &&
                (List.ofFn (table (BitString.ofList n x)) == target)) true ≤
          ((c * (2 * n + 2) ^ d + 1 : ℕ) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞) := by
      intro target htarget
      have htlen : target.length = n := BitString.length_of_mem_support_uniformList htarget
      let adapted : ProbOracleComp (fun _ : BitString n => BitString n) (BitString n) :=
        BitString.ofList n <$> (OracleCodec.bitStrings n n).adapt (adversary n target)
      have hq_ad : adapted.IsQueryBounded (c * (2 * n + 2) ^ d) := by
        have hq0 := (hqb n target).1
        rw [htlen, show n + n + 2 = 2 * n + 2 by omega] at hq0
        have hq1 := (OracleCodec.bitStrings n n).isQueryBounded_adapt hq0
        exact isCostBounded_map hq1 (BitString.ofList n)
      have hle_spec := specification_query_lower_bound (BitString.ofList n target) adapted hq_ad
      have hcard : Fintype.card (BitString n) = 2 ^ n := by
        simp [Fintype.card_bool, Fintype.card_fin]
      rw [hcard] at hle_spec
      refine le_trans ?_ (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hle_spec)
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_le_tsum fun table => by
        have hint_eq :
            OracleComp.interpret
              (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (table q)) adapted =
            (OracleComp.interpret
              (OracleComp.sumHandler ProbComp.unifOracle
                fun req => PMF.pure (randomFunctionOracle n table req.2))
              (adversary n target)).map (BitString.ofList n) := by
          have hpure : (fun q => PMF.pure (table q)) =
              (fun q => (pure (table q) : PMF (BitString n))) := rfl
          simp only [adapted, OracleComp.interpret_map, OracleCodec.interpret_adapt, hpure,
            wordOracle_bitStrings]
          rfl
        have hinner :
            ((OracleComp.interpret
              (OracleComp.sumHandler ProbComp.unifOracle
                fun req => PMF.pure (randomFunctionOracle n table req.2))
              (adversary n target)).map fun x =>
                decide (x.length = n) &&
                  (List.ofFn (table (BitString.ofList n x)) == target)) true ≤
            ((OracleComp.interpret
              (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (table q)) adapted).map
                fun x => decide (table x = BitString.ofList n target)) true := by
          rw [hint_eq, PMF.map_comp, PMF.map_apply, PMF.map_apply]
          refine tsum_le_tsum fun x => ?_
          by_cases hx : x.length = n
          · by_cases heq : table (BitString.ofList n x) = BitString.ofList n target
            · simp [hx, heq, BitString.ofFn_ofList htlen]
            · have hlist : List.ofFn (table (BitString.ofList n x)) ≠ target := by
                intro h
                apply heq
                simpa only [BitString.ofList_ofFn] using congrArg (BitString.ofList n) h
              simp [hx, heq, hlist]
          · simp [hx]
        exact mul_le_mul_right hinner _
    have henn : (ProbComp.eval (prfIdealGame id id D n)) true ≤
        ((c * (2 * n + 2) ^ d + 1 : ℕ) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞) := by
      rw [hev, PMF.bind_apply]
      calc ∑' target, BitString.uniformList n target * _
          ≤ ∑' target, BitString.uniformList n target *
              (((c * (2 * n + 2) ^ d + 1 : ℕ) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞)) := by
            refine tsum_le_tsum fun target => ?_
            by_cases ht : target ∈ (BitString.uniformList n).support
            · exact mul_le_mul_right (hpt target ht) _
            · rw [PMF.mem_support_iff, not_not] at ht
              simp [ht]
        _ = (∑' target, BitString.uniformList n target) *
              (((c * (2 * n + 2) ^ d + 1 : ℕ) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞)) :=
            ENNReal.tsum_mul_right
        _ = ((c * (2 * n + 2) ^ d + 1 : ℕ) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞) := by
            rw [PMF.tsum_coe, one_mul]
    have htop : (((c * (2 * n + 2) ^ d + 1 : ℕ) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞)) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)
    have htoNN := ENNReal.toNNReal_mono htop henn
    rw [ENNReal.toNNReal_div, ENNReal.toNNReal_natCast, ENNReal.toNNReal_pow,
      ENNReal.toNNReal_ofNat, div_eq_mul_inv] at htoNN
    simpa only [one_div, inv_pow] using htoNN
  have hneg_ideal : Negligible fun n =>
      Game.succProbability (ProbComp.eval (prfIdealGame id id D n)) := by
    have hpoly : PolynomiallyBounded (fun n => c * (2 * n + 2) ^ d + 1) := by fun_prop
    have hgeom : Negligible (fun n => (1 / 2 : ℝ≥0) ^ n) :=
      negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)
    exact negligible_of_le (hgeom.polynomiallyBounded_mul hpoly) fun n => by
      simpa only [mul_comm] using hideal_le n
  refine negligible_of_le (hneg_adv.add hneg_ideal) fun n => ?_
  rw [hreal_eq n]
  have htri : (Game.succProbability (ProbComp.eval (prfRealGame id family D n)) : ℝ) ≤
      (Game.advantage (ProbComp.eval (prfRealGame id family D n))
        (ProbComp.eval (prfIdealGame id id D n)) : ℝ) +
      (Game.succProbability (ProbComp.eval (prfIdealGame id id D n)) : ℝ) := by
    change _ ≤ |(Game.succProbability _ : ℝ) - (Game.succProbability _ : ℝ)| + _
    linarith [le_abs_self ((Game.succProbability (ProbComp.eval (prfRealGame id family D n)) : ℝ) -
      (Game.succProbability (ProbComp.eval (prfIdealGame id id D n)) : ℝ))]
  exact_mod_cast htri

/-! ### Unconditional Non-Degenerate Witnesses -/

/-- Unconditional non-degenerate witness for the Section 8 `DigestStream` algebra
(`main.tex:506-550`) using non-constant `BitVec 8` streams. -/
theorem witness_digestStream_algebra :
    ∃ s₁ s₂ : DigestStream (BitVec 8),
      s₁ 0 ≠ s₁ 1 ∧
      streamXor s₁ s₂ 0 ≠ 0 ∧
      streamXor s₁ s₂ = streamXor s₂ s₁ ∧
      (streamTruncate (streamXor s₁ s₂) 4).take 2 = streamTruncate (streamXor s₁ s₂) 2 ∧
      streamSlice (streamXor s₁ s₂) 1 2 0 = s₁ 1 ^^^ s₂ 1 := by
  refine ⟨fun i => BitVec.ofNat 8 (3 * i + 1), fun i => BitVec.ofNat 8 (5 * i + 2),
    by decide, ?_, streamXor_comm _ _, streamTruncate_take _ (by omega), ?_⟩
  · rw [streamXor_apply]
    decide
  · rw [streamSlice_apply, streamXor_apply]

/-- Unconditional non-degenerate witness for the `LazyDigest` extended constructions
(`hierarchicalLazyDigest`, `rekeyingLazyDigest`, `spongeLazyDigest`, `xorMultiHash`,
`ultraSecureLazyDigest`) at nonzero multi-level coordinates. -/
theorem witness_lazyDigest_constructions :
    hierarchicalEpoch (2 ^ 40 + 3 * 2 ^ 20 + 7) = 1 ∧
    hierarchicalChunk (2 ^ 40 + 3 * 2 ^ 20 + 7) = 3 ∧
    hierarchicalPos (2 ^ 40 + 3 * 2 ^ 20 + 7) = 7 ∧
    rekeyingEpoch (2 * 2 ^ 32 + 5) = 2 ∧
    rekeyingLocalIndex (2 * 2 ^ 32 + 5) = 5 ∧
    (xorMultiHash 8 (fun (i : Fin 3) k q =>
      if i.val = 0 then k ++ q else List.replicate 8 true)
      (fun _ => [true, false, true, false, false, true, false, true]) [false]).length = 8 ∧
    (Keccak.byteXof Keccak.shake256Layout [1, 2, 3] 4).length = 4 := by
  have h1 := hierarchical_coords_eq (e := 1) (c := 3) (p := 7) (by norm_num) (by norm_num)
  have h2 := rekeying_coords_eq (e := 2) (l := 5) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, length_xorMultiHash _ _ _ _, Keccak.length_byteXof _ _ _⟩
  · simpa only [one_mul] using h1.1
  · simpa only [one_mul] using h1.2.1
  · simpa only [one_mul] using h1.2.2
  · exact h2.1
  · exact h2.2

/-- Unconditional non-degenerate witness for `randomOracleMeasure` (`main.tex:95-102`) on
distinct nontrivial bitstring inputs `[true, false] ≠ [false, true]`. -/
theorem witness_randomOracleMeasure_nontrivial :
    ([true, false] : List Bool) ≠ [false, true] ∧
    randomOracleMeasure.map (fun O : List Bool → ℕ → Bool => (O [true, false], O [false, true])) =
      Cslib.BitString.coinFlips.prod Cslib.BitString.coinFlips :=
  ⟨by decide, randomOracleMeasure_map_eval_prod (by decide)⟩

/-- Unconditional non-degenerate witness for `xor_uniform_of_exists_uniform` (`main.tex:412-414`)
with `m = 3` over `BitString 8` where two components are deterministic point masses and only one
component is uniform. -/
theorem witness_xor_uniform_nontrivial :
    ∃ (μ : Fin 3 → PMF (BitString 8)),
      μ 0 ≠ PMF.uniformOfFintype (BitString 8) ∧
      μ 2 ≠ PMF.uniformOfFintype (BitString 8) ∧
      (Probability.PMF.pi μ).map (fun x : Fin 3 → BitString 8 => ∑ i, x i) =
        PMF.uniformOfFintype (BitString 8) := by
  let μ : Fin 3 → PMF (BitString 8) := ![PMF.pure 0, PMF.uniformOfFintype (BitString 8), PMF.pure 0]
  refine ⟨μ, ?_, ?_, xor_uniform_of_exists_uniform μ 1 rfl⟩
  · intro h
    have h0 := congrArg (fun p : PMF (BitString 8) => p 0) h
    have hcard : Fintype.card (BitString 8) = 256 := by
      simp [Fintype.card_bool, Fintype.card_fin]
    simp only [μ, Matrix.cons_val_zero, PMF.pure_apply, ↓reduceIte,
      PMF.uniformOfFintype_apply, hcard] at h0
    have h2 := congrArg ENNReal.toReal h0
    norm_num at h2
  · intro h
    have h0 := congrArg (fun p : PMF (BitString 8) => p 0) h
    have hcard : Fintype.card (BitString 8) = 256 := by
      simp [Fintype.card_bool, Fintype.card_fin]
    simp only [μ, Matrix.cons_val, PMF.pure_apply, ↓reduceIte,
      PMF.uniformOfFintype_apply, hcard] at h0
    have h2 := congrArg ENNReal.toReal h0
    norm_num at h2

end Papers.arxiv_2510_12802
