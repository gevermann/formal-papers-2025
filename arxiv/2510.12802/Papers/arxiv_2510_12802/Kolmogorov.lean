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

public import CslibFrontier.Computability.Kolmogorov.ChaitinOmega
public import CslibFrontier.Computability.Kolmogorov.MartinLof
public import CslibFrontier.Computability.Kolmogorov.Partrec
public import CslibFrontier.Computability.Kolmogorov.PrefixFree
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2510_12802.Defs

import CslibFrontier.Computability.Kolmogorov.SelfDelimiting
import CslibFrontier.Foundations.Data.Nat.Primrec
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Kolmogorov Complexity, Computable Reals, and Uncomputable Random Oracles (`arXiv:2510.12802`)

Formalizes the algorithmic-information-theoretic and computability results from Sections 2.2, 6.1,
and 10.1 of Alexander Towell's *"The Beautiful Deception: How 256 Bits Pretend to be Infinity"*
(`arXiv:2510.12802`, compiled `main.tex`).

## Main definitions

* `IsComputableReal`: computably approximable real numbers (`main.tex:335-341`).

## Main results

* `information_content_pseudorandom_sequence`, `information_content_pseudorandom_sequence_log`,
  `information_content_lazyDigest`: **Theorem (Information Content of Pseudorandom Sequences)**
  (`main.tex:110-114`), proving `K(S[0..n]) ≤ |s| + |algorithm| + O(log n)` under the universal
  description method `Cslib.Kolmogorov.DescriptionMethod.universal`.
* `countable_setOf_isComputableReal`, `volume_setOf_isComputableReal`, `isComputableReal_rat`,
  `not_isComputableReal_chaitinOmega`: computable reals are countable, have Lebesgue measure zero,
  contain `ℚ`, and omit Chaitin's `Ω` (`main.tex:337-362`).
* `ae_randomOracle_uncomputable_and_incompressible`: **Theorem (Random Oracles as Uncomputable
  Objects)** (`main.tex:345-352`), proving that `randomOracleMeasure`-almost surely every input
  stream `O x` has maximal prefix Kolmogorov complexity `n - c ≤ K(O(x)[0..n]) ≤ n + O(log n)`,
  is uncomputable, and has unbounded prefix complexity.
* `constructivist_computability_dichotomy`: mathematical computability-and-measure dichotomy
  underlying Section 10.1 (`main.tex:626-634`).
-/

public section

namespace Papers.arxiv_2510_12802

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod
open Encodable Filter MeasureTheory Nat.Partrec
open scoped Topology

/-! ### Section 2.2: Information Content of Pseudorandom Sequences (`main.tex:110-114`) -/

private theorem nat_size_le_log_add_one (n : ℕ) : n.size ≤ Nat.log 2 (n + 1) + 1 :=
  Nat.size_le.mpr
    (lt_trans (Nat.lt_succ_self n) (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n + 1)))

private theorem nat_size_self_delimiting_le (n : ℕ) :
    n.size + (2 * n.size.size + 1) ≤ 3 * Nat.log 2 (n + 1) + 4 := by
  have h1 : n.size ≤ Nat.log 2 (n + 1) + 1 := nat_size_le_log_add_one n
  have h2 : n.size.size ≤ n.size := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

/-- **Theorem (Information Content of Pseudorandom Sequences)** (`main.tex:110-114`):
for any computable deterministic extended-output function `gen : List Bool → ℕ → List Bool`
mapping a finite seed `s` and output length `n` to the prefix `S[0..n]`, there is a fixed
algorithm constant `algLen` (independent of `s` and `n`) such that
`K(S[0..n]) ≤ |s| + |algorithm| + (n.size + 2 * n.size.size + 1)`. -/
theorem information_content_pseudorandom_sequence
    {gen : List Bool → ℕ → List Bool} (hgen : Computable₂ gen) :
    ∃ algLen : ℕ, ∀ (s : List Bool) (n : ℕ),
      universal.complexity (encode (gen s n)) ≤
        s.length + algLen + (n.size + 2 * n.size.size + 1) := by
  let dec : List Bool → ℕ := fun q =>
    let p := decodeSelfDelimiting q
    encode (gen p.2 (p.1.foldr Nat.bit 0))
  have hdec : Computable dec := by
    have hd : Computable decodeSelfDelimiting := primrec_decodeSelfDelimiting.to_comp
    have hnum : Computable fun q : List Bool => (decodeSelfDelimiting q).1.foldr Nat.bit 0 :=
      Primrec.list_foldr_nat_bit.to_comp.comp (Computable.fst.comp hd)
    have hseed : Computable fun q : List Bool => (decodeSelfDelimiting q).2 :=
      Computable.snd.comp hd
    exact Computable.encode.comp (hgen.comp hseed hnum)
  obtain ⟨c, hc⟩ := exists_ecomplexity_universal_le_of_partrec (f := fun q => (dec q : Part ℕ))
    hdec.partrec
  refine ⟨c, fun s n => ?_⟩
  let q : List Bool := selfDelimitingCode n.bits ++ s
  have hmem : encode (gen s n) ∈ (dec q : Part ℕ) := by
    simp only [Part.mem_coe, dec, q, decodeSelfDelimiting_selfDelimitingCode_append,
      Nat.foldr_bit_bits, Option.mem_def]
  have hle := hc q (encode (gen s n)) hmem
  rw [← natCast_complexity_universal] at hle
  have hnat : universal.complexity (encode (gen s n)) ≤ q.length + c := by
    exact_mod_cast hle
  have hqlen : q.length = n.size + (2 * n.size.size + 1) + s.length := by
    simp only [q, List.length_append, length_selfDelimitingCode, Nat.size_eq_bits_len]
  omega

/-- Explicit `O(log n)` form of **Theorem (Information Content of Pseudorandom Sequences)**
(`main.tex:110-114`): `K(S[0..n]) ≤ |s| + |algorithm| + 3 ⌊log₂(n + 1)⌋ + 4`. -/
theorem information_content_pseudorandom_sequence_log
    {gen : List Bool → ℕ → List Bool} (hgen : Computable₂ gen) :
    ∃ algLen : ℕ, ∀ (s : List Bool) (n : ℕ),
      universal.complexity (encode (gen s n)) ≤
        s.length + algLen + (3 * Nat.log 2 (n + 1) + 4) := by
  obtain ⟨algLen, hbound⟩ := information_content_pseudorandom_sequence hgen
  exact ⟨algLen, fun s n => (hbound s n).trans (by
    have hlog := nat_size_self_delimiting_le n
    omega)⟩

/-- Specialization of **Theorem (Information Content of Pseudorandom Sequences)**
(`main.tex:110-114`, `197`) to `lazyDigestStream`: for any computable hash `h` and computable index
encoder `encIdx`, truncating `lazyDigestStream h encIdx s` to `n` bytes has Kolmogorov complexity
bounded by `|s| + algLen + O(log n)`. -/
theorem information_content_lazyDigest
    {h : List Bool → List Bool → List Bool} (hh : Computable₂ h)
    {encIdx : ℕ → List Bool} (henc : Computable encIdx) :
    ∃ algLen : ℕ, ∀ (s : List Bool) (n : ℕ),
      universal.complexity
          (encode ((streamTruncate (lazyDigestStream h encIdx s) n).flatten)) ≤
        s.length + algLen + (3 * Nat.log 2 (n + 1) + 4) := by
  let gen : List Bool → ℕ → List Bool := fun s n =>
    (streamTruncate (lazyDigestStream h encIdx s) n).flatten
  have hgen : Computable₂ gen := by
    have hstep : Computable₂ fun (s : List Bool) (i : ℕ) => (h s (encIdx i)).take 8 := by
      have hhi : Computable fun p : List Bool × ℕ => h p.1 (encIdx p.2) :=
        hh.comp Computable.fst (henc.comp Computable.snd)
      exact Computable₂.mk <|
        (Primrec.list_take.to_comp.comp (Computable.const 8) hhi).of_eq fun _ => rfl
    have hlist : Computable₂ fun (s : List Bool) (n : ℕ) =>
        (List.range n).map (fun i => (h s (encIdx i)).take 8) := by
      have hstepRec : Computable₂ fun (p : List Bool × ℕ) (q : ℕ × List (List Bool)) =>
          q.2 ++ [(h p.1 (encIdx q.1)).take 8] :=
        Computable₂.mk <|
          (Primrec.list_append.to_comp.comp
            (Computable.snd.comp Computable.snd)
            (Primrec.list_cons.to_comp.comp
              (hstep.comp (Computable.fst.comp Computable.fst)
                (Computable.fst.comp Computable.snd))
              (Computable.const [])))
      have hrec : Computable fun p : List Bool × ℕ =>
          Nat.rec (motive := fun _ => List (List Bool)) ([] : List (List Bool))
            (fun i acc => acc ++ [(h p.1 (encIdx i)).take 8]) p.2 :=
        Computable.nat_rec Computable.snd (Computable.const []) hstepRec
      refine Computable₂.mk <| hrec.of_eq fun ⟨s, n⟩ => ?_
      induction n with
      | zero => rfl
      | succ k ih =>
        simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
        exact congrArg (· ++ [(h s (encIdx k)).take 8]) ih
    have hflat : Computable fun p : List Bool × ℕ =>
        ((List.range p.2).map (fun i => (h p.1 (encIdx i)).take 8)).flatten := by
      have hfl : Primrec (List.flatten (α := Bool)) := by
        have hcons : Primrec₂ fun (_ : List (List Bool)) (p : List Bool × List Bool) =>
            p.1 ++ p.2 :=
          Primrec₂.mk <| Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.snd.comp Primrec.snd)
        have hfold : Primrec fun l : List (List Bool) =>
            l.foldr (fun a acc => a ++ acc) ([] : List Bool) :=
          Primrec.list_foldr Primrec.id (Primrec.const []) hcons
        exact hfold.of_eq fun l => by
          induction l with
          | nil => rfl
          | cons a t ih => simp [ih]
      exact hfl.to_comp.comp hlist
    refine Computable₂.mk <| hflat.of_eq fun ⟨s, n⟩ => ?_
    simp only [gen, streamTruncate_eq_map_range]
    congr 1
    exact List.map_congr_left fun i _ => (lazyDigestStream_apply h encIdx s i).symm
  exact information_content_pseudorandom_sequence_log hgen

/-! ### Section 6.1: Computable Reals Have Measure Zero (`main.tex:335-362`) -/

/-- A real number `x : ℝ` is computable (`main.tex:335-341`) if there exist computable integer
numerator and positive natural denominator sequences approximating `x` to within `2⁻ᵐ` at every
precision `m : ℕ`. -/
@[nolint defsWithUnderscore]
def IsComputableReal (x : ℝ) : Prop :=
  ∃ (num : ℕ → ℤ) (den : ℕ → ℕ), Computable num ∧ Computable den ∧
    (∀ m, 0 < den m) ∧
    ∀ m : ℕ, |x - (num m : ℝ) / (den m : ℝ)| ≤ (2 : ℝ)⁻¹ ^ m

/-- Every rational number is a computable real (`main.tex:358`). -/
theorem isComputableReal_rat (q : ℚ) : IsComputableReal q := by
  refine ⟨fun _ => q.num, fun _ => q.den, Computable.const _, Computable.const _,
    fun _ => q.pos, fun m => ?_⟩
  rw [Rat.cast_def, sub_self, abs_zero]
  positivity

/-- Chaitin's halting probability `Ω` is not a computable real (`main.tex:354`), reducing directly
to `Cslib.Kolmogorov.DescriptionMethod.not_exists_computable_approx_chaitinOmega`. -/
theorem not_isComputableReal_chaitinOmega :
    ¬ IsComputableReal (chaitinOmega universalPrefix) := by
  rintro ⟨num, den, hnum, hden, hden_pos, happrox⟩
  apply not_exists_computable_approx_chaitinOmega
  refine ⟨fun m => (num m).toNat, den, ?_, hden, hden_pos, fun m => ?_⟩
  · have htoNat : Primrec Int.toNat := by
      have hbranch : Primrec₂ fun (_ : ℤ) (k : ℕ) =>
          if (k + 1) % 2 = 0 then (k + 1) / 2 else 0 :=
        Primrec₂.mk <| Primrec.ite
          (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_add.comp Primrec.snd
            (Primrec.const 1)) (Primrec.const 2)) (Primrec.const 0))
          (Primrec.nat_div.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
            (Primrec.const 2))
          (Primrec.const 0)
      refine Primrec.of_eq (Primrec.nat_casesOn (Primrec.encode (α := ℤ)) (Primrec.const 0)
        hbranch) ?_
      intro z
      cases z with
      | ofNat n =>
        cases n with
        | zero => rfl
        | succ k =>
          change (if (2 * (k + 1)) % 2 = 0 then (2 * (k + 1)) / 2 else 0) = k + 1
          split_ifs <;> omega
      | negSucc k =>
        change (if (2 * k + 1) % 2 = 0 then (2 * k + 1) / 2 else 0) = 0
        split_ifs <;> omega
    exact htoNat.to_comp.comp hnum
  · dsimp only
    have hΩ_pos : 0 < chaitinOmega universalPrefix := chaitinOmega_universalPrefix_pos
    have hd_pos : (0 : ℝ) < (den m : ℝ) := by exact_mod_cast hden_pos m
    by_cases hnm : 0 ≤ num m
    · have hcast : ((num m).toNat : ℝ) = (num m : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnm
      rw [hcast]
      exact happrox m
    · push Not at hnm
      have hto0 : (num m).toNat = 0 := Int.toNat_of_nonpos (le_of_lt hnm)
      rw [hto0, Nat.cast_zero, zero_div, sub_zero, abs_of_pos hΩ_pos]
      have hneg : (num m : ℝ) / (den m : ℝ) < 0 :=
        div_neg_of_neg_of_pos (by exact_mod_cast hnm) hd_pos
      have hle : chaitinOmega universalPrefix ≤
          |chaitinOmega universalPrefix - (num m : ℝ) / (den m : ℝ)| := by
        rw [abs_of_pos (by linarith)]
        linarith
      exact hle.trans (happrox m)

private theorem tendsto_approx_of_bound {x : ℝ} {f : ℕ → ℝ}
    (hf : ∀ m, |x - f m| ≤ (2 : ℝ)⁻¹ ^ m) :
    Tendsto f atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  exact (hf n).trans_lt ((pow_le_pow_of_le_one (by positivity) (by norm_num) hn).trans_lt hN)

/-- The set of computable reals is countable (`main.tex:338`). -/
theorem countable_setOf_isComputableReal : {x : ℝ | IsComputableReal x}.Countable := by
  classical
  let approx : Code × Code → ℕ → ℝ := fun p m =>
    let numVal : ℤ := ((p.1.eval m).getOrElse 0 |> decode (α := ℤ)).getD 0
    let denVal : ℕ := (p.2.eval m).getOrElse 1
    (numVal : ℝ) / (denVal : ℝ)
  have hsub : {x : ℝ | IsComputableReal x} ⊆
      ⋃ p : Code × Code, {x : ℝ | Tendsto (approx p) atTop (𝓝 x)} := by
    intro x ⟨num, den, hnum, hden, _, hbound⟩
    obtain ⟨c₁, hc₁⟩ := Code.exists_code.mp hnum.partrec
    obtain ⟨c₂, hc₂⟩ := Code.exists_code.mp hden.partrec
    refine Set.mem_iUnion.mpr ⟨(c₁, c₂), ?_⟩
    have heq : approx (c₁, c₂) = fun m => (num m : ℝ) / (den m : ℝ) := by
      funext m
      have h1 : c₁.eval m = Part.some (encode (num m)) := by
        simpa [encode_nat] using congrFun hc₁ m
      have h2 : c₂.eval m = Part.some (den m) := by
        simpa [encode_nat] using congrFun hc₂ m
      simp only [approx, h1, h2, Part.getOrElse_some, encodek, Option.getD_some]
    rw [heq]
    exact tendsto_approx_of_bound hbound
  refine (Set.countable_iUnion fun p : Code × Code => ?_).mono hsub
  refine Set.Subsingleton.countable fun x hx y hy => tendsto_nhds_unique hx hy

/-- **Computable reals have Lebesgue measure zero** (`main.tex:338`). -/
theorem volume_setOf_isComputableReal :
    volume {x : ℝ | IsComputableReal x} = 0 :=
  countable_setOf_isComputableReal.measure_zero volume

/-- Almost every real number is uncomputable (`main.tex:339, 359`). -/
theorem ae_not_isComputableReal : ∀ᵐ x ∂(volume : Measure ℝ), ¬ IsComputableReal x := by
  rw [ae_iff]
  simpa only [not_not] using volume_setOf_isComputableReal

/-! ### Section 6.1: Random Oracles as Uncomputable Objects (`main.tex:345-352`) -/

/-- Almost every random oracle drawn from `randomOracleMeasure` produces a Martin-Löf random
infinite bit sequence on every input `x : List Bool`. -/
theorem ae_randomOracle_isMartinLofRandom :
    ∀ᵐ O ∂randomOracleMeasure, ∀ x : List Bool, IsMartinLofRandom (O x) := by
  rw [ae_all_iff]
  intro x
  have hmeas : Measurable (fun O : List Bool → ℕ → Bool => O x) := measurable_pi_apply x
  have hset : MeasurableSet {s : ℕ → Bool | IsMartinLofRandom s} := by
    have heq : {s : ℕ → Bool | IsMartinLofRandom s} =
        (⋂ m : ℕ, ⋃ w ∈ universalMartinLofTest.cover m, prefixCylinderList w)ᶜ := by
      ext s
      simp [isMartinLofRandom_iff_passes_universalMartinLofTest]
    rw [heq]
    exact (MeasurableSet.iInter fun m =>
      MeasurableSet.biUnion (Set.to_countable _) fun w _ =>
        measurableSet_prefixCylinderList w).compl
  rw [ae_iff]
  have hpre : {O : List Bool → ℕ → Bool | ¬ IsMartinLofRandom (O x)} =
      (fun O : List Bool → ℕ → Bool => O x) ⁻¹' {s : ℕ → Bool | IsMartinLofRandom s}ᶜ := rfl
  rw [hpre, ← Measure.map_apply hmeas hset.compl, randomOracleMeasure_map_eval x]
  exact ae_iff.mp ae_isMartinLofRandom

/-- Prefix-free Kolmogorov complexity upper bound `K(w) ≤ |w| + O(log |w|)` for all binary
strings, pairing with the Levin–Schnorr lower bound for `K(O(x)[0..n]) ≈ n` (`main.tex:348`). -/
theorem exists_complexity_universalPrefixBits_le_length_add_log :
    ∃ C : ℕ, ∀ w : List Bool,
      universalPrefixBits.complexity w ≤ w.length + 2 * w.length.size + C := by
  obtain ⟨c, hc⟩ := exists_ecomplexity_universalPrefixBits_le_selfDelimiting
  refine ⟨c + 1, fun w => ?_⟩
  have hle := hc w
  rw [← natCast_complexity_universalPrefixBits] at hle
  have hnat : universalPrefixBits.complexity w ≤ w.length + 2 * w.length.size + 1 + c := by
    exact_mod_cast hle
  omega

/-- **Theorem (Random Oracles as Uncomputable Objects)** (`main.tex:345-352`):
`randomOracleMeasure`-almost surely, a random oracle `O : List Bool → ℕ → Bool` satisfies at
every input `x : List Bool`:
1. Maximal Kolmogorov complexity (`main.tex:348`): `∃ c, ∀ n, n ≤ K(O(x)[0..n]) + c` (matching
   the universal upper bound `K(O(x)[0..n]) ≤ n + O(log n)`).
2. Uncomputability (`main.tex:349`): no finite program computes `O x`.
3. Infinite information content (`main.tex:350`): `K(O(x)[0..n]) → ∞` as `n → ∞`. -/
theorem ae_randomOracle_uncomputable_and_incompressible :
    ∀ᵐ O ∂randomOracleMeasure, ∀ x : List Bool,
      (∃ c : ℕ, ∀ n : ℕ,
        n ≤ universalPrefixBits.complexity (List.ofFn fun i : Fin n => O x i) + c) ∧
      (¬ Computable (O x)) ∧
      Tendsto (fun n => universalPrefixBits.complexity (List.ofFn fun i : Fin n => O x i))
        atTop atTop := by
  filter_upwards [ae_randomOracle_isMartinLofRandom] with O hO x
  have hml : IsMartinLofRandom (O x) := hO x
  have hcomp : ∃ c : ℕ, ∀ n : ℕ,
      n ≤ universalPrefixBits.complexity (List.ofFn fun i : Fin n => O x i) + c :=
    le_complexity_of_isMartinLofRandom hml
  have huncomp : ¬ Computable (O x) := fun hc => not_isMartinLofRandom_of_computable hc hml
  have htend : Tendsto
      (fun n => universalPrefixBits.complexity (List.ofFn fun i : Fin n => O x i))
      atTop atTop := by
    obtain ⟨c, hc⟩ := hcomp
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b + c, fun n hn => ?_⟩
    have h := hc n
    omega
  exact ⟨hcomp, huncomp, htend⟩

/-- The set of computable infinite bit sequences has `coinFlips`-measure zero
(`main.tex:358-361`). -/
theorem coinFlips_setOf_computable :
    Cslib.BitString.coinFlips {s : ℕ → Bool | Computable s} = 0 := by
  have hsub : {s : ℕ → Bool | Computable s} ⊆ {s : ℕ → Bool | ¬ IsMartinLofRandom s} :=
    fun _ hs => not_isMartinLofRandom_of_computable hs
  exact measure_mono_null hsub (ae_iff.mp ae_isMartinLofRandom)

/-- The set of random oracles that are computable at any input has `randomOracleMeasure`-measure
zero (`main.tex:349, 626-634`). -/
theorem randomOracleMeasure_setOf_exists_computable :
    randomOracleMeasure {O : List Bool → ℕ → Bool | ∃ x, Computable (O x)} = 0 := by
  have hsub : {O : List Bool → ℕ → Bool | ∃ x, Computable (O x)} ⊆
      {O : List Bool → ℕ → Bool | ¬ ∀ x, IsMartinLofRandom (O x)} := by
    rintro O ⟨x, hx⟩ hml
    exact not_isMartinLofRandom_of_computable hx (hml x)
  exact measure_mono_null hsub (ae_iff.mp ae_randomOracle_isMartinLofRandom)

/-! ### Section 10.1: Computability Dichotomy (`main.tex:626-634`) -/

/-- Mathematical computability-and-measure dichotomy underlying **Theorem (The Constructivist
Equivalence)** (`main.tex:626-634`):
1. Computable reals have Lebesgue measure zero in `ℝ`, and Chaitin's `Ω` is an explicit
   uncomputable real.
2. Random oracles that are computable at any input have `randomOracleMeasure`-measure zero
   (almost every random oracle is uncomputable everywhere).
3. Every deterministic generator driven by a computable hash function produces a computable
   sequence (which therefore fails Martin-Löf randomness and carries only finite seed + program
   information). -/
theorem constructivist_computability_dichotomy :
    volume {x : ℝ | IsComputableReal x} = 0 ∧
    (¬ IsComputableReal (chaitinOmega universalPrefix)) ∧
    randomOracleMeasure {O : List Bool → ℕ → Bool | ∃ x, Computable (O x)} = 0 ∧
    ∀ (f : List Bool → ℕ → Bool), Computable₂ f →
      ∀ s : List Bool, Computable (f s) ∧ ¬ IsMartinLofRandom (f s) := by
  refine ⟨volume_setOf_isComputableReal, not_isComputableReal_chaitinOmega,
    randomOracleMeasure_setOf_exists_computable, fun f hf s => ?_⟩
  have hfs : Computable (f s) := hf.comp (Computable.const s) Computable.id
  exact ⟨hfs, not_isMartinLofRandom_of_computable hfs⟩

end Papers.arxiv_2510_12802
