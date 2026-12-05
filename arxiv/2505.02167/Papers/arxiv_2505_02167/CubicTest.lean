

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Laurent, Paul Underwood, "A Cubic
   Composite Test", arXiv:2505.02167v1, https://arxiv.org/abs/2505.02167v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.NthRoot.Defs
public import Mathlib.NumberTheory.CarmichaelNumber
public import Papers.arxiv_2505_02167.CubicReinforcement
public import Papers.arxiv_2505_02167.DiscriminantAndRoots
public import Papers.arxiv_2505_02167.ModCubicRing

import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Cubic Composite Test, Binary Exponentiation, and Witnesses (`arXiv:2505.02167`)

Formalization under standard Lean axioms of Sections 7–9 and Appendix I (`cubicB`, `cubicTest`,
and verification scripts) of Pierre Laurent and Paul Underwood, *A Cubic Composite Test*
(`main.tex`, `arXiv:2505.02167`):

1. **Appendix I `cubicB` algorithm (`main.tex`, lines 275–286)**:
   `cubicBStep` implements the coordinate squaring / squaring-times-`x` step verbatim, proved
   equivalent to `mulCoords` (`cubicBStep_false_eq_mulCoords`, `cubicBStep_true_eq_mulCoords`) and
   ring arithmetic in `ModRing n (depressedCubic a)` (`ofCoords_cubicBStep_false`,
   `ofCoords_cubicBStep_true`). Folding `cubicBStep` from `(0, 1, 0)` along `cubicBBits (n - 1)`
   yields `cubicBCoords n a` and `cubicB n k`, proved equal to
   `modX n (depressedCubic a) ^ (n - 1)` (`ofCoords_cubicBCoords`, `cubicBCoords_eq_powCoords`,
   `cubicB_eq_modX_pow`).
2. **Section 9 operation count comparison (`main.tex`, lines 180–205)**:
   `cubicBLoopSteps n`, `cubicBMulCount n`, and `cubicBRedCount n` satisfy
   `cubicBLoopSteps_eq_log2` (`Nat.log 2 (n - 1)`), `cubicBMulCount_eq` (`6 * Nat.log 2 (n - 1)`),
   `cubicBRedCount_eq` (`3 * Nat.log 2 (n - 1)`), and `cubicBRedCount_le_cubicBMulCount`.
3. **Section 7 Cubic Composite Test & Appendix I `cubicTest` (`main.tex`, lines 138–152, 290–308)**:
   `CubicStepResult`, `isCubeNat` (`isCubeNat_eq_true_iff`), `cubicTestStep`, and bounded loop
   `cubicTestBounded`, equipped with `ModRing` specification theorems and unconditional soundness
   (`composite_of_cubicTestStep_eq_composite`, `prime_of_cubicTestStep_eq_provedPrime`,
   `cubicTestStep_prime_ne_composite`, and their `cubicTestBounded` counterparts).
4. **Section 8 & Appendix I Cubic Pseudoprimes and Witnesses (`main.tex`, lines 156–178, 312–432)**:
   `IsCubicPseudoprime` on `ModRing n (depressedCubic (paramA k))`,
   `not_isCubicPseudoprime_of_prime`, `not_isCubicPseudoprime_of_cubicTestStep_ne_probablePrime`,
   Section 8 Test (vii)–(ix) semiprime family predicates (`IsSemiprimeFamily`), and concrete
   witnesses for primes (`7`, `11`), perfect cubes (`27`), Carmichael numbers (`561`, `1105`,
   `1729`), and semiprime families (`51`, `291`, `393`).

## Main declarations

* `CubicCompositeTest.cubicBStep`, `CubicCompositeTest.cubicBStep_def`,
  `CubicCompositeTest.cubicBStep_false_eq_mulCoords`,
  `CubicCompositeTest.cubicBStep_true_eq_mulCoords`,
  `CubicCompositeTest.ofCoords_cubicBStep_false`, `CubicCompositeTest.ofCoords_cubicBStep_true`,
  `CubicCompositeTest.cubicBBits`, `CubicCompositeTest.cubicBCoords`,
  `CubicCompositeTest.cubicB`, `CubicCompositeTest.ofCoords_cubicBCoords`,
  `CubicCompositeTest.cubicBCoords_eq_powCoords`, `CubicCompositeTest.cubicB_eq_modX_pow`:
  Appendix I `cubicB` algorithm and equivalence with `modX ^ (n - 1)`.
* `CubicCompositeTest.cubicBLoopSteps`, `CubicCompositeTest.cubicBMulCount`,
  `CubicCompositeTest.cubicBRedCount`, `CubicCompositeTest.cubicBLoopSteps_eq_log2`,
  `CubicCompositeTest.cubicBMulCount_eq`, `CubicCompositeTest.cubicBRedCount_eq`,
  `CubicCompositeTest.cubicBRedCount_le_cubicBMulCount`:
  Section 9 multiplication and modular-reduction complexity counts.
* `CubicCompositeTest.CubicStepResult`, `CubicCompositeTest.isCubeNat`,
  `CubicCompositeTest.isCubeNat_eq_true_iff`, `CubicCompositeTest.cubicTestStep`,
  `CubicCompositeTest.cubicTestStep_def`,
  `CubicCompositeTest.cubicBCoords_eq_one_iff`,
  `CubicCompositeTest.reinforcementCoordsLhs_cubicBCoords_iff`,
  `CubicCompositeTest.cubicTestStep_eq_probablePrime_iff`,
  `CubicCompositeTest.cubicTestStep_eq_retry_of_modX_pow_eq_one`,
  `CubicCompositeTest.cubicTestStep_eq_composite_of_reinforcement_ne`,
  `CubicCompositeTest.composite_of_cubicTestStep_eq_composite`,
  `CubicCompositeTest.prime_of_cubicTestStep_eq_provedPrime`,
  `CubicCompositeTest.cubicTestStep_prime_ne_composite`, `CubicCompositeTest.cubicTestBounded`,
  `CubicCompositeTest.composite_of_cubicTestBounded_eq_composite`,
  `CubicCompositeTest.prime_of_cubicTestBounded_eq_provedPrime`,
  `CubicCompositeTest.cubicTestBounded_prime_ne_composite`,
  `CubicCompositeTest.exists_step_of_cubicTestBounded_ne_retry`:
  Section 7 test step, bounded search, `ModRing` specifications, and unconditional soundness.
* `CubicCompositeTest.IsCubicPseudoprime`, `CubicCompositeTest.isCubicPseudoprime_iff`,
  `CubicCompositeTest.not_isCubicPseudoprime_of_prime`,
  `CubicCompositeTest.not_isCubicPseudoprime_of_cubicTestStep_ne_probablePrime`,
  `CubicCompositeTest.IsSemiprimeFamilyVii`, `CubicCompositeTest.IsSemiprimeFamilyViii`,
  `CubicCompositeTest.IsSemiprimeFamilyIx`, `CubicCompositeTest.IsSemiprimeFamily`,
  `CubicCompositeTest.not_prime_of_isSemiprimeFamily`,
  `CubicCompositeTest.witness_cubicTestStep_7_0`, `CubicCompositeTest.witness_cubicTestStep_11_0`,
  `CubicCompositeTest.witness_cubicTestStep_27_0`, `CubicCompositeTest.isCarmichael_1729`,
  `CubicCompositeTest.witness_carmichael_561`, `CubicCompositeTest.witness_carmichael_1105`,
  `CubicCompositeTest.witness_carmichael_1729`, `CubicCompositeTest.witness_semiprime_vii_51`,
  `CubicCompositeTest.witness_semiprime_viii_291`, `CubicCompositeTest.witness_semiprime_ix_393`:
  Section 8 pseudoprime predicate, semiprime families, and concrete verification witnesses.

## Source correspondence

From `main.tex` (`arXiv:2505.02167`):

* Section 7 (*Cubic test summary*, lines 138–152) and Appendix I (`cubicTest`, lines 290–308):
  `CubicCompositeTest.CubicStepResult`, `CubicCompositeTest.isCubeNat`,
  `CubicCompositeTest.cubicTestStep`, `CubicCompositeTest.cubicTestBounded`, and the soundness
  theorems `composite_of_cubicTestStep_eq_composite`, `prime_of_cubicTestStep_eq_provedPrime`,
  `composite_of_cubicTestBounded_eq_composite`, `prime_of_cubicTestBounded_eq_provedPrime`.
* Section 8 (*Verifications of the cubic test*, lines 156–178) and Appendix I (`Test (iii)`,
  `Test (vii)–(ix)`, lines 312–413):
  `CubicCompositeTest.IsCubicPseudoprime`, `CubicCompositeTest.IsSemiprimeFamily`, and the
  concrete witnesses `witness_carmichael_561`, `witness_carmichael_1105`,
  `witness_carmichael_1729`, `witness_semiprime_vii_51`, `witness_semiprime_viii_291`,
  `witness_semiprime_ix_393`.
* Section 9 (*Comparison with Baillie-PSW*, lines 180–205):
  `CubicCompositeTest.cubicBLoopSteps`, `CubicCompositeTest.cubicBMulCount`,
  `CubicCompositeTest.cubicBRedCount`, `CubicCompositeTest.cubicBLoopSteps_eq_log2`,
  `CubicCompositeTest.cubicBMulCount_eq`, `CubicCompositeTest.cubicBRedCount_eq`,
  `CubicCompositeTest.cubicBRedCount_le_cubicBMulCount`.
* Appendix I (`cubicB`, lines 275–286):
  `CubicCompositeTest.cubicBStep`, `CubicCompositeTest.cubicBBits`,
  `CubicCompositeTest.cubicBCoords`, `CubicCompositeTest.cubicB`,
  `CubicCompositeTest.ofCoords_cubicBCoords`, `CubicCompositeTest.cubicB_eq_modX_pow`.

-/

@[expose] public section

namespace Papers.arxiv_2505_02167

/-! ### 1. Appendix I `cubicB` Binary Exponentiation Algorithm -/

section CubicB

/-- Single binary-exponentiation step of the Appendix I `cubicB` algorithm (`main.tex`,
lines 279–284) in `(ZMod n × ZMod n × ZMod n)` coordinates: given `st = (s, t, u)` representing
`B = s * x ^ 2 + t * x + u` in `ModRing n (depressedCubic a)`, `cubicBStep n a false st` computes
`B ^ 2` and `cubicBStep n a true st` computes `B ^ 2 * x`. -/
def cubicBStep (n : ℕ) (a : ZMod n) (bit : Bool)
    (st : ZMod n × ZMod n × ZMod n) : ZMod n × ZMod n × ZMod n :=
  let s := st.1
  let t := st.2.1
  let u := st.2.2
  let s2 := a * s * s
  let t2 := t * t
  let u2 := u * u
  let stProd := 2 * a * s * t
  let tu := 2 * t * u
  let us := 2 * u * s
  if bit then
    let u' := a * (s2 + us + t2)
    let s' := s2 + stProd + tu
    let t' := u' + u2 + stProd
    (s', t', u')
  else
    let s' := s2 + us + t2
    let t' := s2 + stProd + tu
    let u' := stProd + u2
    (s', t', u')

/-- Definitional expansion of `CubicCompositeTest.cubicBStep`. -/
theorem cubicBStep_def (n : ℕ) (a : ZMod n) (bit : Bool)
    (st : ZMod n × ZMod n × ZMod n) :
    cubicBStep n a bit st =
      let s := st.1
      let t := st.2.1
      let u := st.2.2
      let s2 := a * s * s
      let t2 := t * t
      let u2 := u * u
      let stProd := 2 * a * s * t
      let tu := 2 * t * u
      let us := 2 * u * s
      if bit then
        let u' := a * (s2 + us + t2)
        let s' := s2 + stProd + tu
        let t' := u' + u2 + stProd
        (s', t', u')
      else
        let s' := s2 + us + t2
        let t' := s2 + stProd + tu
        let u' := stProd + u2
        (s', t', u') := rfl

/-- When `bit = false`, `cubicBStep n (a : ZMod n) false st` equals the coordinate square
`mulCoords n a st st`. -/
theorem cubicBStep_false_eq_mulCoords (n : ℕ) (a : ℤ) (st : ZMod n × ZMod n × ZMod n) :
    cubicBStep n (a : ZMod n) false st = mulCoords n a st st := by
  rw [cubicBStep_def, mulCoords_def]
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte]
  ext <;> dsimp only <;> ring

/-- When `bit = true`, `cubicBStep n (a : ZMod n) true st` equals
`mulCoords n a (mulCoords n a st st) (0, 1, 0)`. -/
theorem cubicBStep_true_eq_mulCoords (n : ℕ) (a : ℤ) (st : ZMod n × ZMod n × ZMod n) :
    cubicBStep n (a : ZMod n) true st = mulCoords n a (mulCoords n a st st) (0, 1, 0) := by
  rw [cubicBStep_def, mulCoords_def, mulCoords_def]
  dsimp only
  simp only [↓reduceIte]
  ext <;> dsimp only <;> ring

/-- Under `ofCoords n a`, `cubicBStep n (a : ZMod n) false st` computes the square of
`ofCoords n a st.1 st.2.1 st.2.2` in `ModRing n (depressedCubic a)`. -/
@[simp, grind =]
theorem ofCoords_cubicBStep_false (n : ℕ) (a : ℤ) (st : ZMod n × ZMod n × ZMod n) :
    ofCoords n a (cubicBStep n (a : ZMod n) false st).1
        (cubicBStep n (a : ZMod n) false st).2.1
        (cubicBStep n (a : ZMod n) false st).2.2 =
      ofCoords n a st.1 st.2.1 st.2.2 ^ 2 := by
  rw [cubicBStep_false_eq_mulCoords, ofCoords_mulCoords, sq]

/-- Under `ofCoords n a`, `cubicBStep n (a : ZMod n) true st` computes
`ofCoords n a st.1 st.2.1 st.2.2 ^ 2 * modX n (depressedCubic a)` in
`ModRing n (depressedCubic a)`. -/
@[simp, grind =]
theorem ofCoords_cubicBStep_true (n : ℕ) (a : ℤ) (st : ZMod n × ZMod n × ZMod n) :
    ofCoords n a (cubicBStep n (a : ZMod n) true st).1
        (cubicBStep n (a : ZMod n) true st).2.1
        (cubicBStep n (a : ZMod n) true st).2.2 =
      ofCoords n a st.1 st.2.1 st.2.2 ^ 2 * modX n (depressedCubic a) := by
  rw [cubicBStep_true_eq_mulCoords, ofCoords_mulCoords, ofCoords_mulCoords,
    ofCoords_zero_one_zero, sq]

/-- Fuel-bounded auxiliary function for `CubicCompositeTest.cubicBBits`. -/
def cubicBBitsAux : ℕ → ℕ → List Bool → List Bool
  | 0, _, acc => acc
  | fuel + 1, m, acc =>
    if m ≤ 1 then acc
    else cubicBBitsAux fuel (m / 2) (decide (m % 2 = 1) :: acc)

/-- MSB-to-LSB binary bits of `m : ℕ` strictly after its leading `1` bit for `2 ≤ m`, and `[]`
for `m ≤ 1`. -/
def cubicBBits (m : ℕ) : List Bool :=
  cubicBBitsAux m m []

private lemma cubicBBitsAux_eq_of_le :
    ∀ {fuel₁ fuel₂ m : ℕ} (acc : List Bool), m ≤ fuel₁ → m ≤ fuel₂ →
      cubicBBitsAux fuel₁ m acc = cubicBBitsAux fuel₂ m acc
  | 0, 0, _, _, _, _ => rfl
  | 0, fuel₂ + 1, m, acc, h1, _ => by
    have hm0 : m = 0 := by omega
    subst hm0
    simp [cubicBBitsAux]
  | fuel₁ + 1, 0, m, acc, _, h2 => by
    have hm0 : m = 0 := by omega
    subst hm0
    simp [cubicBBitsAux]
  | fuel₁ + 1, fuel₂ + 1, m, acc, h1, h2 => by
    simp only [cubicBBitsAux]
    split_ifs with hm
    · rfl
    · exact cubicBBitsAux_eq_of_le (decide (m % 2 = 1) :: acc) (by omega) (by omega)

private lemma cubicBBitsAux_eq_append :
    ∀ (fuel m : ℕ) (acc : List Bool),
      cubicBBitsAux fuel m acc = cubicBBitsAux fuel m [] ++ acc
  | 0, _, _ => rfl
  | fuel + 1, m, acc => by
    simp only [cubicBBitsAux]
    split_ifs
    · simp
    · rw [cubicBBitsAux_eq_append fuel (m / 2) (decide (m % 2 = 1) :: acc),
        cubicBBitsAux_eq_append fuel (m / 2) [decide (m % 2 = 1)], List.append_assoc]
      rfl

/-- For `m ≤ 1`, `cubicBBits m` is empty. -/
theorem cubicBBits_of_le_one {m : ℕ} (hm : m ≤ 1) : cubicBBits m = [] := by
  rcases m with _ | _ | k
  · simp [cubicBBits, cubicBBitsAux]
  · simp [cubicBBits, cubicBBitsAux]
  · omega

/-- `cubicBBits 0 = []`. -/
@[simp]
theorem cubicBBits_zero : cubicBBits 0 = [] := by
  simp [cubicBBits, cubicBBitsAux]

/-- `cubicBBits 1 = []`. -/
@[simp]
theorem cubicBBits_one : cubicBBits 1 = [] := by
  simp [cubicBBits, cubicBBitsAux]

/-- Recurrence for `cubicBBits m` when `2 ≤ m`: appends the least significant bit of `m` to
`cubicBBits (m / 2)`. -/
theorem cubicBBits_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    cubicBBits m = cubicBBits (m / 2) ++ [decide (m % 2 = 1)] := by
  rcases m with _ | k
  · omega
  · rw [cubicBBits, cubicBBitsAux.eq_2]
    have hnot : ¬ (k + 1 ≤ 1) := by omega
    rw [ite_eq_right hnot, cubicBBitsAux_eq_append]
    congr 1
    exact cubicBBitsAux_eq_of_le [] (by omega) le_rfl

/-- Length of `cubicBBits m` equals `Nat.log 2 m` for every `m : ℕ`. -/
theorem cubicBBits_length (m : ℕ) : (cubicBBits m).length = Nat.log 2 m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases le_or_gt m 1 with hm | hm
    · rw [cubicBBits_of_le_one hm, List.length_nil]
      rcases m with _ | _ | _ <;> simp at hm ⊢
    · have h2 : 2 ≤ m := hm
      rw [cubicBBits_of_two_le h2, List.length_append, List.length_singleton,
        ih (m / 2) (by omega), Nat.log_of_one_lt_of_le Nat.one_lt_two h2]

/-- Coordinate triple `(s, t, u)` of `B = x ^ (n - 1)` in `ModRing n (depressedCubic a)` computed
by folding `cubicBStep n (a : ZMod n)` from `(0, 1, 0)` along `cubicBBits (n - 1)` when `2 ≤ n`,
and returning `(0, 0, 1)` when `n ≤ 1`. -/
def cubicBCoords (n : ℕ) (a : ℤ) : ZMod n × ZMod n × ZMod n :=
  if 2 ≤ n then
    (cubicBBits (n - 1)).foldl (fun st bit ↦ cubicBStep n (a : ZMod n) bit st) (0, 1, 0)
  else
    (0, 0, 1)

/-- Definitional expansion of `CubicCompositeTest.cubicBCoords`. -/
theorem cubicBCoords_def (n : ℕ) (a : ℤ) :
    cubicBCoords n a =
      if 2 ≤ n then
        (cubicBBits (n - 1)).foldl (fun st bit ↦ cubicBStep n (a : ZMod n) bit st) (0, 1, 0)
      else
        (0, 0, 1) := rfl

/-- When `2 ≤ n`, `cubicBCoords n a` equals the fold of `cubicBStep n (a : ZMod n)` from `(0, 1, 0)`
along `cubicBBits (n - 1)`. -/
theorem cubicBCoords_of_two_le {n : ℕ} (hn : 2 ≤ n) (a : ℤ) :
    cubicBCoords n a =
      (cubicBBits (n - 1)).foldl (fun st bit ↦ cubicBStep n (a : ZMod n) bit st) (0, 1, 0) :=
  ite_eq_left hn

/-- Element `B = x ^ (n - 1)` in `ModRing n (depressedCubic (paramA k))` computed by Appendix I's
`cubicB(n, k)` algorithm (`main.tex`, lines 277–285). -/
noncomputable def cubicB (n : ℕ) (k : ℤ) : ModRing n (depressedCubic (paramA k)) :=
  let b := cubicBCoords n (paramA k)
  ofCoords n (paramA k) b.1 b.2.1 b.2.2

/-- Definitional expansion of `CubicCompositeTest.cubicB`. -/
theorem cubicB_def (n : ℕ) (k : ℤ) :
    cubicB n k =
      let b := cubicBCoords n (paramA k)
      ofCoords n (paramA k) b.1 b.2.1 b.2.2 := rfl

private lemma ofCoords_cubicBBits_foldl (n : ℕ) (a : ℤ) :
    ∀ {m : ℕ}, 1 ≤ m →
      let p := (cubicBBits m).foldl (fun st bit ↦ cubicBStep n (a : ZMod n) bit st) (0, 1, 0)
      ofCoords n a p.1 p.2.1 p.2.2 = modX n (depressedCubic a) ^ m := by
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simp [cubicBBits_one, ofCoords_zero_one_zero]
    · have h2 : 2 ≤ m := hm2
      have ih' := ih (m / 2) (by omega) (by omega)
      rw [cubicBBits_of_two_le h2, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hmod : m % 2 = 1
      · simp only [hmod, decide_true]
        rw [ofCoords_cubicBStep_true, ih', sq, ← pow_add, ← pow_succ]
        congr 1
        omega
      · simp only [hmod, decide_false]
        rw [ofCoords_cubicBStep_false, ih', sq, ← pow_add]
        congr 1
        omega

/-- Correctness of `cubicBCoords`: for `2 ≤ n`, evaluating `cubicBCoords n a` under `ofCoords n a`
equals `modX n (depressedCubic a) ^ (n - 1)` in `ModRing n (depressedCubic a)`. -/
@[simp, grind =]
theorem ofCoords_cubicBCoords {n : ℕ} (hn : 2 ≤ n) (a : ℤ) :
    ofCoords n a (cubicBCoords n a).1 (cubicBCoords n a).2.1 (cubicBCoords n a).2.2 =
      modX n (depressedCubic a) ^ (n - 1) := by
  rw [cubicBCoords_of_two_le hn]
  exact ofCoords_cubicBBits_foldl n a (by omega)

/-- For `2 ≤ n`, `cubicBCoords n a` coincides with `powCoords n a (0, 1, 0) (n - 1)`. -/
theorem cubicBCoords_eq_powCoords {n : ℕ} (hn : 2 ≤ n) (a : ℤ) :
    cubicBCoords n a = powCoords n a (0, 1, 0) (n - 1) := by
  have heq :
      ofCoords n a (cubicBCoords n a).1 (cubicBCoords n a).2.1 (cubicBCoords n a).2.2 =
        ofCoords n a (powCoords n a (0, 1, 0) (n - 1)).1
          (powCoords n a (0, 1, 0) (n - 1)).2.1
          (powCoords n a (0, 1, 0) (n - 1)).2.2 := by
    rw [ofCoords_cubicBCoords hn a, powCoords_modX_eq]
  obtain ⟨h1, h2, h3⟩ := ofCoords_injective heq
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- Correctness of `cubicB`: for `2 ≤ n`,
`cubicB n k = modX n (depressedCubic (paramA k)) ^ (n - 1)` in
`ModRing n (depressedCubic (paramA k))`. -/
theorem cubicB_eq_modX_pow {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    cubicB n k = modX n (depressedCubic (paramA k)) ^ (n - 1) := by
  rw [cubicB_def]
  exact ofCoords_cubicBCoords hn (paramA k)

end CubicB

/-! ### 2. Section 9 Operation Count Comparison -/

section OperationCounts

/-- Number of `cubicBStep` loop iterations performed by `cubicB` on input `n : ℕ`. -/
def cubicBLoopSteps (n : ℕ) : ℕ :=
  (cubicBBits (n - 1)).length

/-- Definitional expansion of `CubicCompositeTest.cubicBLoopSteps`. -/
theorem cubicBLoopSteps_def (n : ℕ) :
    cubicBLoopSteps n = (cubicBBits (n - 1)).length := rfl

/-- Number of main coordinate multiplications (`6` per loop step) in `cubicB` on input `n : ℕ`
(Section 9). -/
def cubicBMulCount (n : ℕ) : ℕ :=
  6 * cubicBLoopSteps n

/-- Definitional expansion of `CubicCompositeTest.cubicBMulCount`. -/
theorem cubicBMulCount_def (n : ℕ) : cubicBMulCount n = 6 * cubicBLoopSteps n := rfl

/-- Number of modular reductions modulo `n` (`3` per loop step) in `cubicB` on input `n : ℕ`
(Section 9). -/
def cubicBRedCount (n : ℕ) : ℕ :=
  3 * cubicBLoopSteps n

/-- Definitional expansion of `CubicCompositeTest.cubicBRedCount`. -/
theorem cubicBRedCount_def (n : ℕ) : cubicBRedCount n = 3 * cubicBLoopSteps n := rfl

/-- For `2 ≤ n`, `cubicBLoopSteps n` equals `Nat.log 2 (n - 1)`. -/
theorem cubicBLoopSteps_eq_log2 {n : ℕ} (hn : 2 ≤ n) :
    cubicBLoopSteps n = Nat.log 2 (n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rfl
  · rw [cubicBLoopSteps_def, cubicBBits_of_two_le (by omega), List.length_append,
      List.length_singleton, cubicBBits_length ((n - 1) / 2)]
    exact (Nat.log_of_one_lt_of_le Nat.one_lt_two (by omega)).symm

/-- For `2 ≤ n`, `cubicBMulCount n` equals `6 * Nat.log 2 (n - 1)`. -/
theorem cubicBMulCount_eq {n : ℕ} (hn : 2 ≤ n) :
    cubicBMulCount n = 6 * Nat.log 2 (n - 1) := by
  rw [cubicBMulCount_def, cubicBLoopSteps_eq_log2 hn]

/-- For `2 ≤ n`, `cubicBRedCount n` equals `3 * Nat.log 2 (n - 1)`. -/
theorem cubicBRedCount_eq {n : ℕ} (hn : 2 ≤ n) :
    cubicBRedCount n = 3 * Nat.log 2 (n - 1) := by
  rw [cubicBRedCount_def, cubicBLoopSteps_eq_log2 hn]

/-- The modular-reduction count `cubicBRedCount n` never exceeds the multiplication count
`cubicBMulCount n`. -/
theorem cubicBRedCount_le_cubicBMulCount (n : ℕ) :
    cubicBRedCount n ≤ cubicBMulCount n := by
  rw [cubicBRedCount_def, cubicBMulCount_def]
  omega

end OperationCounts

/-! ### 3. Section 7 Cubic Composite Test and Unconditional Soundness -/

section CubicTestAlgorithm

/-- Outcome of a single parametric iteration of the Section 7 cubic composite test. -/
inductive CubicStepResult
  | provedPrime
  | composite
  | retry
  | probablePrime
  deriving DecidableEq, Repr

/-- Computable test checking whether `n : ℕ` is a perfect cube (`∃ m : ℕ, m ^ 3 = n`). -/
def isCubeNat (n : ℕ) : Bool :=
  decide (Nat.nthRoot 3 n ^ 3 = n)

/-- Definitional expansion of `CubicCompositeTest.isCubeNat`. -/
theorem isCubeNat_def (n : ℕ) : isCubeNat n = decide (Nat.nthRoot 3 n ^ 3 = n) := rfl

/-- `isCubeNat n = true` if and only if `n` is a perfect cube in `ℕ`. -/
@[simp, grind =]
theorem isCubeNat_eq_true_iff (n : ℕ) : isCubeNat n = true ↔ ∃ m : ℕ, m ^ 3 = n := by
  rw [isCubeNat_def, decide_eq_true_eq]
  exact Nat.exists_pow_eq_iff'.symm

/-- Single parametric step of the Section 7 cubic composite test (`main.tex`, lines 140–152 and
292–307) for candidate `n : ℕ` and parameter `k : ℤ`. -/
def cubicTestStep (n : ℕ) (k : ℤ) : CubicStepResult :=
  if n < 2 || isCubeNat n then
    .composite
  else
    let aNat := (paramA k).toNat
    if !Nat.Prime aNat then
      .retry
    else if aNat = n then
      .provedPrime
    else if (n : ZMod aNat) ^ ((aNat - 1) / 3) = 1 then
      .retry
    else
      let g := Nat.gcd ((2 * k - 1).natAbs * aNat * (2 * aNat - 1)) n
      if g = n then
        .retry
      else if 1 < g then
        .composite
      else
        let B := cubicBCoords n (paramA k)
        if B = (0, 0, 1) then
          .retry
        else if reinforcementCoordsLhs n (paramA k) B ≠ (-1, 1, ((paramA k : ℤ) : ZMod n)) then
          .composite
        else
          .probablePrime

/-- Definitional expansion of `CubicCompositeTest.cubicTestStep`. -/
theorem cubicTestStep_def (n : ℕ) (k : ℤ) :
    cubicTestStep n k =
      if n < 2 || isCubeNat n then
        .composite
      else
        let aNat := (paramA k).toNat
        if !Nat.Prime aNat then
          .retry
        else if aNat = n then
          .provedPrime
        else if (n : ZMod aNat) ^ ((aNat - 1) / 3) = 1 then
          .retry
        else
          let g := Nat.gcd ((2 * k - 1).natAbs * aNat * (2 * aNat - 1)) n
          if g = n then
            .retry
          else if 1 < g then
            .composite
          else
            let B := cubicBCoords n (paramA k)
            if B = (0, 0, 1) then
              .retry
            else if reinforcementCoordsLhs n (paramA k) B ≠ (-1, 1, ((paramA k : ℤ) : ZMod n)) then
              .composite
            else
              .probablePrime := rfl

/-- For `2 ≤ n`, `cubicBCoords n a = (0, 0, 1)` holds if and only if
`modX n (depressedCubic a) ^ (n - 1) = 1` in `ModRing n (depressedCubic a)`. -/
theorem cubicBCoords_eq_one_iff {n : ℕ} (hn : 2 ≤ n) (a : ℤ) :
    cubicBCoords n a = (0, 0, 1) ↔ modX n (depressedCubic a) ^ (n - 1) = 1 := by
  rw [cubicBCoords_eq_powCoords hn a, modX_pow_eq_one_iff_powCoords]

/-- For `2 ≤ n`, `cubicB n k = 1` in `ModRing n (depressedCubic (paramA k))` holds if and only if
`cubicBCoords n (paramA k) = (0, 0, 1)`. -/
theorem cubicB_eq_one_iff {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    cubicB n k = 1 ↔ cubicBCoords n (paramA k) = (0, 0, 1) := by
  rw [cubicB_eq_modX_pow hn k, cubicBCoords_eq_one_iff hn (paramA k)]

/-- For `2 ≤ n`, the coordinate reinforcement condition
`reinforcementCoordsLhs n a (cubicBCoords n a) = (-1, 1, (a : ZMod n))` holds if and only if
`B ^ 2 + B + 1 = -x ^ 2 + x + a` for `B = modX n (depressedCubic a) ^ (n - 1)` in
`ModRing n (depressedCubic a)`. -/
theorem reinforcementCoordsLhs_cubicBCoords_iff {n : ℕ} (hn : 2 ≤ n) (a : ℤ) :
    reinforcementCoordsLhs n a (cubicBCoords n a) = (-1, 1, (a : ZMod n)) ↔
      (modX n (depressedCubic a) ^ (n - 1)) ^ 2 + modX n (depressedCubic a) ^ (n - 1) + 1 =
        -(modX n (depressedCubic a) ^ 2) + modX n (depressedCubic a) +
          (a : ModRing n (depressedCubic a)) := by
  rw [cubicBCoords_eq_powCoords hn a, reinforcement_modX_pow_iff_powCoords]

private lemma int_gcd_paramA_mul_disc_eq_one {n : ℕ} {k : ℤ}
    (hg : Nat.gcd ((2 * k - 1).natAbs * (paramA k).toNat * (2 * (paramA k).toNat - 1)) n = 1) :
    Int.gcd (paramA k * (2 * k - 1)) n = 1 := by
  have ha7 : 7 ≤ paramA k := seven_le_paramA k
  have haNat : (paramA k).natAbs = (paramA k).toNat := by omega
  have hcop_all : Nat.Coprime
      ((2 * k - 1).natAbs * (paramA k).toNat * (2 * (paramA k).toNat - 1)) n := hg
  have hcop_left : Nat.Coprime ((2 * k - 1).natAbs * (paramA k).toNat) n :=
    (Nat.coprime_mul_iff_left.mp hcop_all).1
  have hgcd_left : Nat.gcd ((paramA k * (2 * k - 1)).natAbs) n = 1 := by
    rw [Int.natAbs_mul, haNat, mul_comm]
    exact hcop_left
  exact hgcd_left

private lemma nat_gcd_paramA_triplet_eq_int_gcd (n : ℕ) (k : ℤ) :
    Nat.gcd ((2 * k - 1).natAbs * (paramA k).toNat * (2 * (paramA k).toNat - 1)) n =
      Int.gcd ((2 * k - 1) * paramA k * (2 * paramA k - 1)) n := by
  have ha7 : 7 ≤ paramA k := seven_le_paramA k
  have haNat : (paramA k).toNat = (paramA k).natAbs := by omega
  have h2aNat : 2 * (paramA k).toNat - 1 = (2 * paramA k - 1).natAbs := by omega
  rw [h2aNat, haNat, ← Int.natAbs_mul, ← Int.natAbs_mul]
  rfl

private lemma not_prime_of_isCubeNat {n : ℕ} (hn2 : 2 ≤ n) (hc : isCubeNat n = true) :
    ¬ Nat.Prime n := by
  obtain ⟨m, hm⟩ := (isCubeNat_eq_true_iff n).mp hc
  have hm2 : 2 ≤ m := by
    rcases m with _ | _ | k
    · simp at hm; omega
    · simp at hm; omega
    · omega
  have hmul : n = m * (m * m) := by rw [← hm]; ring
  rw [hmul]
  exact Nat.not_prime_mul (by omega) (by nlinarith)

/-- **Specification of `cubicTestStep` for `.probablePrime`**: `cubicTestStep n k = .probablePrime`
holds if and only if `2 ≤ n`, `n` is not a perfect cube, `(paramA k).toNat` is prime and distinct
from `n`, `(n : ZMod (paramA k).toNat) ^ (((paramA k).toNat - 1) / 3) ≠ 1`,
`Int.gcd ((2 * k - 1) * paramA k * (2 * paramA k - 1)) n = 1`, and in
`ModRing n (depressedCubic (paramA k))` the power `B = modX n (depressedCubic (paramA k)) ^ (n - 1)`
satisfies `B ≠ 1` and `B ^ 2 + B + 1 = -x ^ 2 + x + paramA k`. -/
theorem cubicTestStep_eq_probablePrime_iff (n : ℕ) (k : ℤ) :
    cubicTestStep n k = .probablePrime ↔
      2 ≤ n ∧
        ¬ (∃ m : ℕ, m ^ 3 = n) ∧
        Nat.Prime (paramA k).toNat ∧
        (paramA k).toNat ≠ n ∧
        (n : ZMod (paramA k).toNat) ^ (((paramA k).toNat - 1) / 3) ≠ 1 ∧
        Int.gcd ((2 * k - 1) * paramA k * (2 * paramA k - 1)) n = 1 ∧
        let B := modX n (depressedCubic (paramA k)) ^ (n - 1)
        B ≠ 1 ∧
        B ^ 2 + B + 1 =
          -(modX n (depressedCubic (paramA k)) ^ 2) + modX n (depressedCubic (paramA k)) +
            (paramA k : ModRing n (depressedCubic (paramA k))) := by
  rw [cubicTestStep_def]
  set aNat := (paramA k).toNat
  set g := Nat.gcd ((2 * k - 1).natAbs * aNat * (2 * aNat - 1)) n
  have hg_eq : g = Int.gcd ((2 * k - 1) * paramA k * (2 * paramA k - 1)) n :=
    nat_gcd_paramA_triplet_eq_int_gcd n k
  by_cases hn2 : n < 2
  · simp [hn2]
  · have h2le : 2 ≤ n := by omega
    by_cases hcube : isCubeNat n = true
    · simp [hn2, hcube, (isCubeNat_eq_true_iff n).mp hcube]
    · have hcube_false : isCubeNat n = false := Bool.eq_false_iff.mpr hcube
      have hno_cube : ¬ (∃ m : ℕ, m ^ 3 = n) := by rwa [← isCubeNat_eq_true_iff]
      simp only [hn2, hcube_false]
      by_cases hpa : Nat.Prime aNat
      · simp only [hpa]
        by_cases han : aNat = n
        · simp [han]
        · simp only [han]
          by_cases hres : (n : ZMod aNat) ^ ((aNat - 1) / 3) = 1
          · simp [hres]
          · simp only [hres]
            by_cases hgn : g = n
            · simp only [g, hgn, ↓reduceIte, Bool.not_true, decide_false, Bool.or_false,
                decide_true]
              constructor
              · intro heq; cases heq
              · rintro ⟨_, _, _, _, _, hgcd, _, _⟩
                have : g = 1 := hg_eq.trans hgcd
                omega
            · by_cases hg1 : 1 < g
              · simp only [g, hgn, hg1, ↓reduceIte, Bool.not_true, decide_false, Bool.or_false,
                  decide_true]
                constructor
                · intro heq; cases heq
                · rintro ⟨_, _, _, _, _, hgcd, _, _⟩
                  have : g = 1 := hg_eq.trans hgcd
                  omega
              · have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by
                  have := (Nat.gcd_eq_zero_iff.mp h0).2
                  omega
                have hg_one : g = 1 := by omega
                have hgcd_one : Int.gcd ((2 * k - 1) * paramA k * (2 * paramA k - 1)) n = 1 :=
                  hg_eq.symm.trans hg_one
                simp only [g, hgn, hg1, ↓reduceIte, Bool.not_true, decide_false, Bool.or_false,
                  decide_true]
                by_cases hB1 : cubicBCoords n (paramA k) = (0, 0, 1)
                · have hB_pow : modX n (depressedCubic (paramA k)) ^ (n - 1) = 1 :=
                    (cubicBCoords_eq_one_iff h2le (paramA k)).mp hB1
                  simp [hB1, hB_pow]
                · have hB_pow : modX n (depressedCubic (paramA k)) ^ (n - 1) ≠ 1 := by
                    rw [Ne, ← cubicBCoords_eq_one_iff h2le (paramA k)]
                    exact hB1
                  by_cases hreinf :
                      reinforcementCoordsLhs n (paramA k) (cubicBCoords n (paramA k)) =
                        (-1, 1, ((paramA k : ℤ) : ZMod n))
                  · have hreinf_ring :=
                      (reinforcementCoordsLhs_cubicBCoords_iff h2le (paramA k)).mp hreinf
                    simp [hB1, hreinf, h2le, hno_cube, han, hres, hgcd_one, hB_pow, hreinf_ring]
                  · have hreinf_ring :
                        (modX n (depressedCubic (paramA k)) ^ (n - 1)) ^ 2 +
                            modX n (depressedCubic (paramA k)) ^ (n - 1) + 1 ≠
                          -(modX n (depressedCubic (paramA k)) ^ 2) +
                            modX n (depressedCubic (paramA k)) +
                            (paramA k : ModRing n (depressedCubic (paramA k))) := by
                      rw [Ne, ← reinforcementCoordsLhs_cubicBCoords_iff h2le (paramA k)]
                      exact hreinf
                    simp [hB1, hreinf, hreinf_ring]
      · simp [hpa]

private lemma cubicTestStep_of_gcd_eq_one {n : ℕ} {k : ℤ}
    (hn2 : 2 ≤ n) (hnc : ¬ (∃ m : ℕ, m ^ 3 = n))
    (hpa : Nat.Prime (paramA k).toNat) (han : (paramA k).toNat ≠ n)
    (hres : (n : ZMod (paramA k).toNat) ^ (((paramA k).toNat - 1) / 3) ≠ 1)
    (hgcd : Int.gcd ((2 * k - 1) * paramA k * (2 * paramA k - 1)) n = 1) :
    cubicTestStep n k =
      let B := cubicBCoords n (paramA k)
      if B = (0, 0, 1) then .retry
      else if reinforcementCoordsLhs n (paramA k) B ≠ (-1, 1, ((paramA k : ℤ) : ZMod n)) then
        .composite
      else .probablePrime := by
  rw [cubicTestStep_def]
  have hn_lt : ¬ (n < 2) := by omega
  have hcube_false : isCubeNat n = false := by
    rw [Bool.eq_false_iff, ne_eq, isCubeNat_eq_true_iff]
    exact hnc
  have hg_eq : Nat.gcd ((2 * k - 1).natAbs * (paramA k).toNat *
      (2 * (paramA k).toNat - 1)) n = 1 :=
    (nat_gcd_paramA_triplet_eq_int_gcd n k).trans hgcd
  have hgn : Nat.gcd ((2 * k - 1).natAbs * (paramA k).toNat *
      (2 * (paramA k).toNat - 1)) n ≠ n := by omega
  have hg1 : ¬ (1 < Nat.gcd ((2 * k - 1).natAbs * (paramA k).toNat *
      (2 * (paramA k).toNat - 1)) n) := by omega
  simp [hn_lt, hcube_false, hpa, han, hres, hgn, hg1]

/-- Specification of the `B = 1` retry branch of `cubicTestStep` in terms of
`modX n (depressedCubic (paramA k)) ^ (n - 1) = 1` in `ModRing n (depressedCubic (paramA k))`. -/
theorem cubicTestStep_eq_retry_of_modX_pow_eq_one {n : ℕ} {k : ℤ}
    (hn2 : 2 ≤ n) (hnc : ¬ (∃ m : ℕ, m ^ 3 = n))
    (hpa : Nat.Prime (paramA k).toNat) (han : (paramA k).toNat ≠ n)
    (hres : (n : ZMod (paramA k).toNat) ^ (((paramA k).toNat - 1) / 3) ≠ 1)
    (hgcd : Int.gcd ((2 * k - 1) * paramA k * (2 * paramA k - 1)) n = 1)
    (hB1 : modX n (depressedCubic (paramA k)) ^ (n - 1) = 1) :
    cubicTestStep n k = .retry := by
  rw [cubicTestStep_of_gcd_eq_one hn2 hnc hpa han hres hgcd]
  have hB_coords : cubicBCoords n (paramA k) = (0, 0, 1) :=
    (cubicBCoords_eq_one_iff hn2 (paramA k)).mpr hB1
  simp [hB_coords]

/-- Specification of the reinforcement failure branch of `cubicTestStep` in terms of
`modX n (depressedCubic (paramA k)) ^ (n - 1)` in `ModRing n (depressedCubic (paramA k))`. -/
theorem cubicTestStep_eq_composite_of_reinforcement_ne {n : ℕ} {k : ℤ}
    (hn2 : 2 ≤ n) (hnc : ¬ (∃ m : ℕ, m ^ 3 = n))
    (hpa : Nat.Prime (paramA k).toNat) (han : (paramA k).toNat ≠ n)
    (hres : (n : ZMod (paramA k).toNat) ^ (((paramA k).toNat - 1) / 3) ≠ 1)
    (hgcd : Int.gcd ((2 * k - 1) * paramA k * (2 * paramA k - 1)) n = 1)
    (hB1 : modX n (depressedCubic (paramA k)) ^ (n - 1) ≠ 1)
    (hreinf : (modX n (depressedCubic (paramA k)) ^ (n - 1)) ^ 2 +
        modX n (depressedCubic (paramA k)) ^ (n - 1) + 1 ≠
        -(modX n (depressedCubic (paramA k)) ^ 2) + modX n (depressedCubic (paramA k)) +
          (paramA k : ModRing n (depressedCubic (paramA k)))) :
    cubicTestStep n k = .composite := by
  rw [cubicTestStep_of_gcd_eq_one hn2 hnc hpa han hres hgcd]
  have hB_coords : cubicBCoords n (paramA k) ≠ (0, 0, 1) := by
    rw [Ne, cubicBCoords_eq_one_iff hn2 (paramA k)]
    exact hB1
  have hreinf_coords :
      reinforcementCoordsLhs n (paramA k) (cubicBCoords n (paramA k)) ≠
        (-1, 1, ((paramA k : ℤ) : ZMod n)) := by
    rw [Ne, reinforcementCoordsLhs_cubicBCoords_iff hn2 (paramA k)]
    exact hreinf
  simp [hB_coords, hreinf_coords]

/-- **Unconditional soundness (composite verdict)**: if `cubicTestStep n k = .composite`, then
`n` is not prime. -/
theorem composite_of_cubicTestStep_eq_composite {n : ℕ} {k : ℤ}
    (h : cubicTestStep n k = .composite) : ¬ Nat.Prime n := by
  intro hn
  have h2le : 2 ≤ n := hn.two_le
  have hn_lt2 : ¬ (n < 2) := by omega
  rw [cubicTestStep_def] at h
  by_cases hcube : isCubeNat n = true
  · exact not_prime_of_isCubeNat h2le hcube hn
  · have hcube_false : isCubeNat n = false := Bool.eq_false_iff.mpr hcube
    simp only [hn_lt2, hcube_false] at h
    set aNat := (paramA k).toNat
    by_cases hpa : Nat.Prime aNat
    · simp only [hpa] at h
      by_cases han : aNat = n
      · simp [han] at h
      · simp only [han] at h
        by_cases hres : (n : ZMod aNat) ^ ((aNat - 1) / 3) = 1
        · simp [hres] at h
        · simp only [hres] at h
          set g := Nat.gcd ((2 * k - 1).natAbs * aNat * (2 * aNat - 1)) n
          by_cases hgn : g = n
          · simp [g, hgn] at h
          · by_cases hg1 : 1 < g
            · rcases hn.eq_one_or_self_of_dvd g (Nat.gcd_dvd_right _ _) with hg_eq1 | hg_eqn
              · omega
              · exact hgn hg_eqn
            · have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by
                have := (Nat.gcd_eq_zero_iff.mp h0).2
                omega
              have hg_one : g = 1 := by omega
              have hgcd_param : Int.gcd (paramA k * (2 * k - 1)) n = 1 :=
                int_gcd_paramA_mul_disc_eq_one hg_one
              simp only [g, hgn, hg1, ↓reduceIte, Bool.not_true, decide_false, Bool.or_false,
                decide_true] at h
              by_cases hB1 : cubicBCoords n (paramA k) = (0, 0, 1)
              · simp [hB1] at h
              · simp only [hB1, ↓reduceIte] at h
                have hB_pow1 : modX n (depressedCubic (paramA k)) ^ (n - 1) ≠ 1 := by
                  rw [Ne, ← cubicBCoords_eq_one_iff h2le (paramA k)]
                  exact hB1
                have hn_fact : Fact n.Prime := ⟨hn⟩
                have hreinf := prime_reinforcement_of_ne_one hgcd_param hB_pow1
                have hcoords :=
                  (reinforcementCoordsLhs_cubicBCoords_iff h2le (paramA k)).mpr hreinf
                simp [hcoords] at h
    · simp [hpa] at h

/-- **Unconditional soundness (prime verdict)**: if `cubicTestStep n k = .provedPrime`, then
`n` is prime. -/
theorem prime_of_cubicTestStep_eq_provedPrime {n : ℕ} {k : ℤ}
    (h : cubicTestStep n k = .provedPrime) : Nat.Prime n := by
  rw [cubicTestStep_def] at h
  by_cases hn2 : n < 2
  · simp [hn2] at h
  · by_cases hcube : isCubeNat n = true
    · simp [hn2, hcube] at h
    · have hcube_false : isCubeNat n = false := Bool.eq_false_iff.mpr hcube
      simp only [hn2, hcube_false, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
      set aNat := (paramA k).toNat
      by_cases hpa : Nat.Prime aNat
      · simp only [hpa, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases han : aNat = n
        · rwa [← han]
        · simp only [han, ↓reduceIte] at h
          split_ifs at h
      · simp [hpa] at h

/-- No prime `n` is ever declared `.composite` by `cubicTestStep n k`. -/
theorem cubicTestStep_prime_ne_composite {n : ℕ} (hn : n.Prime) (k : ℤ) :
    cubicTestStep n k ≠ .composite :=
  fun h ↦ composite_of_cubicTestStep_eq_composite h hn

/-- Auxiliary bounded loop for `CubicCompositeTest.cubicTestBounded`. -/
def cubicTestFrom (n : ℕ) : ℕ → ℕ → CubicStepResult
  | _, 0 => .retry
  | k, remaining + 1 =>
    match cubicTestStep n (k : ℤ) with
    | .retry => cubicTestFrom n (k + 1) remaining
    | res => res

/-- Bounded execution of Appendix I's `cubicTest` loop (`main.tex`, lines 292–307), testing
parameters `k = 1, 2, ..., K` in order while `cubicTestStep n (k : ℤ)` returns `.retry`, and
returning the first non-`.retry` outcome (or `.retry` if all `K` steps return `.retry`). -/
def cubicTestBounded (n K : ℕ) : CubicStepResult :=
  cubicTestFrom n 1 K

/-- Definitional expansion of `CubicCompositeTest.cubicTestBounded`. -/
theorem cubicTestBounded_def (n K : ℕ) :
    cubicTestBounded n K = cubicTestFrom n 1 K := rfl

/-- `cubicTestBounded n 0 = .retry`. -/
@[simp]
theorem cubicTestBounded_zero (n : ℕ) : cubicTestBounded n 0 = .retry := rfl

private lemma composite_of_cubicTestFrom_eq_composite {n k remaining : ℕ}
    (h : cubicTestFrom n k remaining = .composite) : ¬ Nat.Prime n := by
  induction remaining generalizing k with
  | zero => simp [cubicTestFrom] at h
  | succ rem ih =>
    simp only [cubicTestFrom] at h
    cases hstep : cubicTestStep n (k : ℤ) with
    | retry =>
      rw [hstep] at h
      exact ih h
    | provedPrime => simp [hstep] at h
    | composite => exact composite_of_cubicTestStep_eq_composite hstep
    | probablePrime => simp [hstep] at h

private lemma prime_of_cubicTestFrom_eq_provedPrime {n k remaining : ℕ}
    (h : cubicTestFrom n k remaining = .provedPrime) : Nat.Prime n := by
  induction remaining generalizing k with
  | zero => simp [cubicTestFrom] at h
  | succ rem ih =>
    simp only [cubicTestFrom] at h
    cases hstep : cubicTestStep n (k : ℤ) with
    | retry =>
      rw [hstep] at h
      exact ih h
    | provedPrime => exact prime_of_cubicTestStep_eq_provedPrime hstep
    | composite => simp [hstep] at h
    | probablePrime => simp [hstep] at h

/-- **Unconditional soundness of `cubicTestBounded` (composite verdict)**: if
`cubicTestBounded n K = .composite`, then `n` is not prime. -/
theorem composite_of_cubicTestBounded_eq_composite {n K : ℕ}
    (h : cubicTestBounded n K = .composite) : ¬ Nat.Prime n :=
  composite_of_cubicTestFrom_eq_composite h

/-- **Unconditional soundness of `cubicTestBounded` (prime verdict)**: if
`cubicTestBounded n K = .provedPrime`, then `n` is prime. -/
theorem prime_of_cubicTestBounded_eq_provedPrime {n K : ℕ}
    (h : cubicTestBounded n K = .provedPrime) : Nat.Prime n :=
  prime_of_cubicTestFrom_eq_provedPrime h

/-- No prime `n` is ever declared `.composite` by `cubicTestBounded n K`. -/
theorem cubicTestBounded_prime_ne_composite {n : ℕ} (hn : n.Prime) (K : ℕ) :
    cubicTestBounded n K ≠ .composite :=
  fun h ↦ composite_of_cubicTestBounded_eq_composite h hn

private lemma exists_step_of_cubicTestFrom_ne_retry {n k remaining : ℕ} {res : CubicStepResult}
    (h : cubicTestFrom n k remaining = res) (hres : res ≠ .retry) :
    ∃ j : ℕ, k ≤ j ∧ j < k + remaining ∧ cubicTestStep n (j : ℤ) = res := by
  induction remaining generalizing k with
  | zero =>
    simp only [cubicTestFrom] at h
    exact absurd h.symm hres
  | succ rem ih =>
    simp only [cubicTestFrom] at h
    cases hstep : cubicTestStep n (k : ℤ) with
    | retry =>
      rw [hstep] at h
      obtain ⟨j, hjk, hjlt, hj⟩ := ih h
      exact ⟨j, by omega, by omega, hj⟩
    | provedPrime =>
      rw [hstep] at h
      exact ⟨k, le_rfl, by omega, hstep.trans h⟩
    | composite =>
      rw [hstep] at h
      exact ⟨k, le_rfl, by omega, hstep.trans h⟩
    | probablePrime =>
      rw [hstep] at h
      exact ⟨k, le_rfl, by omega, hstep.trans h⟩

/-- If `cubicTestBounded n K` terminates with a non-`.retry` verdict `res`, some parameter
`1 ≤ j ≤ K` produced `cubicTestStep n (j : ℤ) = res`. -/
theorem exists_step_of_cubicTestBounded_ne_retry {n K : ℕ} {res : CubicStepResult}
    (h : cubicTestBounded n K = res) (hres : res ≠ .retry) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ K ∧ cubicTestStep n (j : ℤ) = res := by
  obtain ⟨j, hj1, hjlt, hj⟩ := exists_step_of_cubicTestFrom_ne_retry h hres
  exact ⟨j, hj1, by omega, hj⟩

end CubicTestAlgorithm

/-! ### 4. Section 8 Cubic Pseudoprimes, Semiprime Families, and Concrete Witnesses -/

section PseudoprimesAndWitnesses

/-- A composite integer `n ≥ 2` (not a perfect cube) is a *cubic pseudoprime* at parameter
`k : ℤ` if `(paramA k).toNat` is prime, `(n : ZMod (paramA k).toNat)` fails the Section 6
cubic-residue skip test, `n` is coprime to `(2 * k - 1) * paramA k * (2 * paramA k - 1)`, and
`B = modX n (depressedCubic (paramA k)) ^ (n - 1)` in `ModRing n (depressedCubic (paramA k))`
satisfies `B ≠ 1` and the Section 5 reinforcement congruence
`B ^ 2 + B + 1 = -x ^ 2 + x + paramA k`. -/
def IsCubicPseudoprime (n : ℕ) (k : ℤ) : Prop :=
  2 ≤ n ∧
    ¬ Nat.Prime n ∧
    ¬ (∃ m : ℕ, m ^ 3 = n) ∧
    Nat.Prime (paramA k).toNat ∧
    (n : ZMod (paramA k).toNat) ^ (((paramA k).toNat - 1) / 3) ≠ 1 ∧
    Int.gcd ((2 * k - 1) * paramA k * (2 * paramA k - 1)) n = 1 ∧
    let B := modX n (depressedCubic (paramA k)) ^ (n - 1)
    B ≠ 1 ∧
    B ^ 2 + B + 1 =
      -(modX n (depressedCubic (paramA k)) ^ 2) + modX n (depressedCubic (paramA k)) +
        (paramA k : ModRing n (depressedCubic (paramA k)))

/-- Definitional expansion of `CubicCompositeTest.IsCubicPseudoprime`. -/
theorem isCubicPseudoprime_def (n : ℕ) (k : ℤ) :
    IsCubicPseudoprime n k =
      (2 ≤ n ∧
        ¬ Nat.Prime n ∧
        ¬ (∃ m : ℕ, m ^ 3 = n) ∧
        Nat.Prime (paramA k).toNat ∧
        (n : ZMod (paramA k).toNat) ^ (((paramA k).toNat - 1) / 3) ≠ 1 ∧
        Int.gcd ((2 * k - 1) * paramA k * (2 * paramA k - 1)) n = 1 ∧
        let B := modX n (depressedCubic (paramA k)) ^ (n - 1)
        B ≠ 1 ∧
        B ^ 2 + B + 1 =
          -(modX n (depressedCubic (paramA k)) ^ 2) + modX n (depressedCubic (paramA k)) +
            (paramA k : ModRing n (depressedCubic (paramA k)))) := rfl

/-- Characterization of `IsCubicPseudoprime n k` in terms of `¬ Nat.Prime n` and
`cubicTestStep n k = .probablePrime`. -/
theorem isCubicPseudoprime_iff (n : ℕ) (k : ℤ) :
    IsCubicPseudoprime n k ↔ ¬ Nat.Prime n ∧ cubicTestStep n k = .probablePrime := by
  rw [isCubicPseudoprime_def, cubicTestStep_eq_probablePrime_iff]
  constructor
  · rintro ⟨h2, hnp, hnc, hpa, hres, hgcd, hB1, hreinf⟩
    refine ⟨hnp, h2, hnc, hpa, fun heq ↦ hnp (heq ▸ hpa), hres, hgcd, hB1, hreinf⟩
  · rintro ⟨hnp, h2, hnc, hpa, -, hres, hgcd, hB1, hreinf⟩
    exact ⟨h2, hnp, hnc, hpa, hres, hgcd, hB1, hreinf⟩

/-- No prime number is a cubic pseudoprime. -/
theorem not_isCubicPseudoprime_of_prime {n : ℕ} (hn : Nat.Prime n) (k : ℤ) :
    ¬ IsCubicPseudoprime n k := by
  rw [isCubicPseudoprime_def]
  exact fun h ↦ h.2.1 hn

/-- If `cubicTestStep n k ≠ .probablePrime`, then `n` is not a cubic pseudoprime at `k`. -/
theorem not_isCubicPseudoprime_of_cubicTestStep_ne_probablePrime {n : ℕ} {k : ℤ}
    (h : cubicTestStep n k ≠ .probablePrime) : ¬ IsCubicPseudoprime n k := by
  rw [isCubicPseudoprime_iff]
  exact fun ⟨_, hp⟩ ↦ h hp

/-- Section 8 Test (vii) semiprime family predicate: odd prime `p ≥ 3`, prime `q`, `4 ≤ j ≤ 16`,
and `q = 1 + 2 * j * (p - 1)`. -/
def IsSemiprimeFamilyVii (p q j : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime q ∧ 3 ≤ p ∧ 4 ≤ j ∧ j ≤ 16 ∧ q = 1 + 2 * j * (p - 1)

/-- Section 8 Test (viii) semiprime family predicate: odd prime `p ≥ 3`, prime `q`, `4 ≤ j ≤ 16`,
and `q = 1 + 2 * j * (p ^ 2 - 1)`. -/
def IsSemiprimeFamilyViii (p q j : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime q ∧ 3 ≤ p ∧ 4 ≤ j ∧ j ≤ 16 ∧ q = 1 + 2 * j * (p ^ 2 - 1)

/-- Section 8 Test (ix) semiprime family predicate: odd prime `p ≥ 3`, prime `q`, `4 ≤ j ≤ 16`,
and `q = 1 + 2 * j * (p ^ 2 + p + 1)`. -/
def IsSemiprimeFamilyIx (p q j : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime q ∧ 3 ≤ p ∧ 4 ≤ j ∧ j ≤ 16 ∧ q = 1 + 2 * j * (p ^ 2 + p + 1)

/-- Combined Section 8 Test (vii)–(ix) semiprime family predicate for `n = p * q`. -/
def IsSemiprimeFamily (n p q j : ℕ) : Prop :=
  n = p * q ∧
    (IsSemiprimeFamilyVii p q j ∨ IsSemiprimeFamilyViii p q j ∨ IsSemiprimeFamilyIx p q j)

/-- Any `n` in `IsSemiprimeFamily n p q j` satisfies `p < q` and is composite (`¬ Nat.Prime n`). -/
theorem not_prime_of_isSemiprimeFamily {n p q j : ℕ} (h : IsSemiprimeFamily n p q j) :
    p < q ∧ ¬ Nat.Prime n := by
  rcases h with ⟨rfl, hfam⟩
  rcases hfam with ⟨hp, hq, hp3, hj4, -, hq_eq⟩ |
      ⟨hp, hq, hp3, hj4, -, hq_eq⟩ |
      ⟨hp, hq, hp3, hj4, -, hq_eq⟩
  · have hp_add : 1 ≤ p := by omega
    have hmul : 2 * p ≤ 2 * j * (p - 1) := by
      have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_add).symm
      nlinarith
    have hpq : p < q := by omega
    exact ⟨hpq, Nat.not_prime_mul hp.ne_one hq.ne_one⟩
  · have hpsq : 1 ≤ p ^ 2 := by nlinarith
    have hmul : 2 * p ≤ 2 * j * (p ^ 2 - 1) := by
      have hp_eq : p ^ 2 = (p ^ 2 - 1) + 1 := (Nat.sub_add_cancel hpsq).symm
      nlinarith
    have hpq : p < q := by omega
    exact ⟨hpq, Nat.not_prime_mul hp.ne_one hq.ne_one⟩
  · have hpq : p < q := by nlinarith
    exact ⟨hpq, Nat.not_prime_mul hp.ne_one hq.ne_one⟩

/-- Concrete prime-certification witness at `n = 7`, `k = 0` (`paramA 0 = 7 = n`):
`cubicTestStep 7 0 = .provedPrime`. -/
theorem witness_cubicTestStep_7_0 : cubicTestStep 7 0 = .provedPrime := by
  decide

/-- Concrete probable-prime witness at `n = 11`, `k = 0` (`paramA 0 = 7`):
`cubicTestStep 11 0 = .probablePrime`. -/
theorem witness_cubicTestStep_11_0 : cubicTestStep 11 0 = .probablePrime := by
  decide

/-- Concrete perfect-cube witness at `n = 27`, `k = 0`:
`cubicTestStep 27 0 = .composite`. -/
theorem witness_cubicTestStep_27_0 : cubicTestStep 27 0 = .composite := by
  decide

/-- `1729 = 7 * 13 * 19` is a Carmichael number (proved via Korselt's criterion). -/
theorem isCarmichael_1729 : Nat.IsCarmichael 1729 := by
  rw [Nat.isCarmichael_iff_korselt]
  have hfac : (1729 : ℕ) = 7 * (13 * 19) := by norm_num
  have hp7 : Nat.Prime 7 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hsq : Squarefree 1729 := by
    rw [hfac]
    exact Nat.squarefree_mul_iff.mpr ⟨by decide, hp7.squarefree,
      Nat.squarefree_mul_iff.mpr ⟨by decide, hp13.squarefree, hp19.squarefree⟩⟩
  refine ⟨by omega, ?_, hsq, ?_⟩
  · rw [hfac]
    exact Nat.not_prime_mul (by omega) (by omega)
  · intro p hp hpdvd
    rw [hfac] at hpdvd
    rcases hp.dvd_mul.mp hpdvd with hp7d | hpdvd'
    · rw [(Nat.prime_dvd_prime_iff_eq hp hp7).mp hp7d]
      norm_num
    · rcases hp.dvd_mul.mp hpdvd' with hp13d | hp19d
      · rw [(Nat.prime_dvd_prime_iff_eq hp hp13).mp hp13d]
        norm_num
      · rw [(Nat.prime_dvd_prime_iff_eq hp hp19).mp hp19d]
        norm_num

/-- Concrete Carmichael witness at `n = 561`: `Nat.IsCarmichael 561`,
`cubicTestStep 561 0 = .retry`, `cubicTestStep 561 3 = .composite`,
`cubicTestBounded 561 4 = .composite`, and no `k : Fin 4` makes `561` a cubic pseudoprime. -/
theorem witness_carmichael_561 :
    Nat.IsCarmichael 561 ∧
      cubicTestStep 561 0 = .retry ∧
      cubicTestStep 561 3 = .composite ∧
      cubicTestBounded 561 4 = .composite ∧
      ∀ k : Fin 4, ¬ IsCubicPseudoprime 561 k := by
  refine ⟨Nat.isCarmichael_561, by decide, by decide, by decide, fun k ↦ ?_⟩
  fin_cases k <;> exact not_isCubicPseudoprime_of_cubicTestStep_ne_probablePrime (by decide)

/-- Concrete Carmichael witness at `n = 1105`: `Nat.IsCarmichael 1105`,
`cubicTestStep 1105 3 = .composite`, `cubicTestStep 1105 4 = .composite`,
`cubicTestBounded 1105 5 = .composite`, and no `k : Fin 5` makes `1105` a cubic pseudoprime. -/
theorem witness_carmichael_1105 :
    Nat.IsCarmichael 1105 ∧
      cubicTestStep 1105 3 = .composite ∧
      cubicTestStep 1105 4 = .composite ∧
      cubicTestBounded 1105 5 = .composite ∧
      ∀ k : Fin 5, ¬ IsCubicPseudoprime 1105 k := by
  refine ⟨Nat.isCarmichael_1105, by decide, by decide, by decide, fun k ↦ ?_⟩
  fin_cases k <;> exact not_isCubicPseudoprime_of_cubicTestStep_ne_probablePrime (by decide)

/-- Concrete Carmichael witness at `n = 1729`: `Nat.IsCarmichael 1729`,
`cubicTestStep 1729 0 = .composite`, `cubicTestStep 1729 9 = .composite`,
`cubicTestBounded 1729 10 = .composite`, and no `k : Fin 10` makes `1729` a cubic pseudoprime. -/
theorem witness_carmichael_1729 :
    Nat.IsCarmichael 1729 ∧
      cubicTestStep 1729 0 = .composite ∧
      cubicTestStep 1729 9 = .composite ∧
      cubicTestBounded 1729 10 = .composite ∧
      ∀ k : Fin 10, ¬ IsCubicPseudoprime 1729 k := by
  refine ⟨isCarmichael_1729, by decide, by decide, by decide, fun k ↦ ?_⟩
  fin_cases k <;> exact not_isCubicPseudoprime_of_cubicTestStep_ne_probablePrime (by decide)

/-- Concrete Section 8 Test (vii) semiprime witness (`p = 3, j = 4, q = 17, n = 51`). -/
theorem witness_semiprime_vii_51 :
    IsSemiprimeFamilyVii 3 17 4 ∧
      IsSemiprimeFamily 51 3 17 4 ∧
      cubicTestBounded 51 1 = .composite ∧
      ∀ k : Fin 5, ¬ IsCubicPseudoprime 51 k := by
  have hfam : IsSemiprimeFamilyVii 3 17 4 :=
    ⟨by decide, by decide, by omega, by omega, by omega, by norm_num⟩
  refine ⟨hfam, ⟨by norm_num, Or.inl hfam⟩, by decide, fun k ↦ ?_⟩
  fin_cases k <;> exact not_isCubicPseudoprime_of_cubicTestStep_ne_probablePrime (by decide)

/-- Concrete Section 8 Test (viii) semiprime witness (`p = 3, j = 6, q = 97, n = 291`). -/
theorem witness_semiprime_viii_291 :
    IsSemiprimeFamilyViii 3 97 6 ∧
      IsSemiprimeFamily 291 3 97 6 ∧
      cubicTestBounded 291 1 = .composite ∧
      ∀ k : Fin 5, ¬ IsCubicPseudoprime 291 k := by
  have hfam : IsSemiprimeFamilyViii 3 97 6 :=
    ⟨by decide, by decide, by omega, by omega, by omega, by norm_num⟩
  refine ⟨hfam, ⟨by norm_num, Or.inr (Or.inl hfam)⟩, by decide, fun k ↦ ?_⟩
  fin_cases k <;> exact not_isCubicPseudoprime_of_cubicTestStep_ne_probablePrime (by decide)

/-- Concrete Section 8 Test (ix) semiprime witness (`p = 3, j = 5, q = 131, n = 393`). -/
theorem witness_semiprime_ix_393 :
    IsSemiprimeFamilyIx 3 131 5 ∧
      IsSemiprimeFamily 393 3 131 5 ∧
      cubicTestBounded 393 4 = .composite ∧
      ∀ k : Fin 5, ¬ IsCubicPseudoprime 393 k := by
  have hfam : IsSemiprimeFamilyIx 3 131 5 :=
    ⟨by decide, by decide, by omega, by omega, by omega, by norm_num⟩
  refine ⟨hfam, ⟨by norm_num, Or.inr (Or.inr hfam)⟩, by decide, fun k ↦ ?_⟩
  fin_cases k <;> exact not_isCubicPseudoprime_of_cubicTestStep_ne_probablePrime (by decide)

end PseudoprimesAndWitnesses

end Papers.arxiv_2505_02167
