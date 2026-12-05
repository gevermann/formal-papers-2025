module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Glaser, Alexander May, Julian
   Nowakowski, "Super-Quadratic Quantum Speed-ups and Guessing Many Likely Keys",
   arXiv:2509.06549, https://arxiv.org/abs/2509.06549. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Event
public import Papers.arxiv_2509_06549.Entropy
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2509_06549.BerryEsseen
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Classical Single-Key and Multi-Key Guessing

Formalization of Section 3 of Glaser, May, and Nowakowski, *Super-Quadratic Quantum Speed-ups
and Guessing Many Likely Keys* (`arXiv:2509.06549`), covering:

* Definition 3.1 (Single-Key Guessing Problem), Algorithm 1 (`KeyGuess`), and Theorem 3.2
  (Arikan's classical runtime bound).
* Definition 3.3 (Multi-Key Guessing Problem), Algorithm 2 (`AbortedKeyGuess`), and Algorithm 3
  (`MultiKeyGuess`).
* Definition 3.5 (Core Set `C_χ^{n,δ}` and typical set `T_χ^{n,δ}`), Lemma 3.6 (probability mass
  bounds via Berry–Esseen and Hoeffding), and Lemma 3.7 (cardinality bound `|C_χ^{n,δ}|`).
* Theorem 3.4 (classical multi-key guessing runtime for `0 < c < 1/2` and `1/2 ≤ c < 1`).
-/

public section

namespace Papers.arxiv_2509_06549

open Finset Filter Real
open scoped ENNReal

variable {κ α : Type*}

/-! ### Single-key guessing (Definition 3.1, Algorithm 1, Theorem 3.2) -/

/-- Point-membership oracle `1_k : κ → Bool` returning `true` iff `x = k`. -/
def keyOracle [DecidableEq κ] (k x : κ) : Bool :=
  decide (x = k)

/-- `keyOracle k x = true` iff `x = k`. -/
theorem keyOracle_eq_true [DecidableEq κ] (k x : κ) : keyOracle k x = true ↔ x = k := by
  simp [keyOracle]

/-- `keyOracle k x = false` iff `x ≠ k`. -/
theorem keyOracle_eq_false [DecidableEq κ] (k x : κ) : keyOracle k x = false ↔ x ≠ k := by
  simp [keyOracle]

/-- Helper: if `z` is the unique index in `Fin N` where `f` returns `true`, then
`(List.finRange N).find? f = some z`. -/
theorem finRange_find?_eq_some_of_unique {N : ℕ} {f : Fin N → Bool} {z : Fin N}
    (hz : f z = true) (huniq : ∀ i : Fin N, f i = true → i = z) :
    (List.finRange N).find? f = some z := by
  cases hfind : (List.finRange N).find? f with
  | none =>
    exfalso
    have hmem : z ∈ List.finRange N := List.mem_finRange z
    have hf := List.find?_eq_none.mp hfind z hmem
    simp [hz] at hf
  | some i =>
    congr 1
    exact huniq i (List.find?_some hfind)

/-- Helper: if `f i = false` for all `i : Fin N`, then `(List.finRange N).find? f = none`. -/
theorem finRange_find?_eq_none_of_all_false {N : ℕ} {f : Fin N → Bool}
    (hfalse : ∀ i : Fin N, f i = false) :
    (List.finRange N).find? f = none :=
  List.find?_eq_none.mpr fun i _ => by simp [hfalse i]

/-- Support-restricted monotonicity for `PMF.toOuterMeasure` in `ℝ`. -/
theorem toOuterMeasure_toReal_mono_inter_support {β : Type*} (p : PMF β) {s t : Set β}
    (h : s ∩ p.support ⊆ t ∩ p.support) :
    (p.toOuterMeasure s).toReal ≤ (p.toOuterMeasure t).toReal := by
  have h1 : p.toOuterMeasure s = p.toOuterMeasure (s ∩ p.support) :=
    PMF.toOuterMeasure_apply_eq_of_inter_support_eq p (by rw [Set.inter_assoc, Set.inter_self])
  have h2 : p.toOuterMeasure t = p.toOuterMeasure (t ∩ p.support) :=
    PMF.toOuterMeasure_apply_eq_of_inter_support_eq p (by rw [Set.inter_assoc, Set.inter_self])
  rw [h1, h2]
  exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (p.toOuterMeasure.mono h)

/-- Algorithm 1 (`KeyGuess`, `alg:FullEnumSimple`, `main.tex:578-603`): queries keys in decreasing
order of probability via `e : KeyEnum p` until `oracle x = true`. -/
noncomputable def keyGuess [Finite κ] {p : PMF κ} (e : KeyEnum p) (oracle : κ → Bool) :
    Option κ :=
  ((List.finRange (supportCard p)).find? fun i => oracle (e.toEquiv i).1).map fun i =>
    (e.toEquiv i).1

/-- Number of oracle queries made by Algorithm 1 (`KeyGuess`). -/
noncomputable def keyGuessQueries [Finite κ] {p : PMF κ} (e : KeyEnum p) (oracle : κ → Bool) :
    ℕ :=
  match (List.finRange (supportCard p)).find? fun i => oracle (e.toEquiv i).1 with
  | some i => i.val + 1
  | none => supportCard p

/-- Correctness and exact query count of Algorithm 1 (`KeyGuess`) on any supported key `k`. -/
theorem keyGuess_correct [Finite κ] [DecidableEq κ] {p : PMF κ} (e : KeyEnum p)
    {k : κ} (hk : k ∈ p.support) :
    keyGuess e (keyOracle k) = some k ∧
      keyGuessQueries e (keyOracle k) = (e.toEquiv.symm ⟨k, hk⟩).val + 1 := by
  let idx : Fin (supportCard p) := e.toEquiv.symm ⟨k, hk⟩
  have hfind : (List.finRange (supportCard p)).find? (fun i => keyOracle k (e.toEquiv i).1) =
      some idx := by
    refine finRange_find?_eq_some_of_unique (by simp [keyOracle, idx]) fun i hi => ?_
    simp only [keyOracle, decide_eq_true_eq] at hi
    simpa [idx] using congrArg e.toEquiv.symm (Subtype.ext hi : e.toEquiv i = ⟨k, hk⟩)
  simp [keyGuess, keyGuessQueries, hfind, idx]

/-- Expected classical runtime `T_C(D) = E[T_KG] = ∑_i i · p_i` of `KeyGuess`. -/
noncomputable def classicalExpectedTime [Finite κ] (p : PMF κ) : ℝ :=
  guessingMoment p 1

/-- `T_C(D)` equals the first guessing moment `G_1(D)`. -/
theorem classicalExpectedTime_eq_guessingMoment [Finite κ] (p : PMF κ) :
    classicalExpectedTime p = guessingMoment p 1 := by
  unfold classicalExpectedTime; rfl

/-- `T_C(D) ≥ 1` for every finite-support distribution `D`. -/
theorem one_le_classicalExpectedTime [Finite κ] (p : PMF κ) :
    1 ≤ classicalExpectedTime p := by
  rw [classicalExpectedTime_eq_guessingMoment]
  exact guessingMoment_ge_one p zero_le_one

/-- `T_C(D)` equals the expected number of oracle queries made by Algorithm 1 (`KeyGuess`). -/
theorem classicalExpectedTime_eq_expected_queries [Finite κ] [DecidableEq κ] {p : PMF κ}
    (e : KeyEnum p) :
    classicalExpectedTime p =
      ∑ x ∈ supportFinset p, (p x).toReal * (keyGuessQueries e (keyOracle x) : ℝ) := by
  rw [classicalExpectedTime, guessingMoment_eq_sum e]
  refine Finset.sum_bij (fun i _ => (e.toEquiv i).1)
    (fun i _ => (mem_supportFinset p _).mpr (e.toEquiv i).2)
    (fun _ _ _ _ h => e.toEquiv.injective (Subtype.ext h))
    (fun x hx => ⟨e.toEquiv.symm ⟨x, (mem_supportFinset p x).mp hx⟩, Finset.mem_univ _, by simp⟩)
    fun i _ => ?_
  have hq := (keyGuess_correct e (e.toEquiv i).2).2
  have hsym : e.toEquiv.symm ⟨(e.toEquiv i).1, (e.toEquiv i).2⟩ = i := by simp
  rw [hq, hsym, Real.rpow_one, mul_comm, e.prob_eq]

/-- **Theorem 3.2 (Arikan's Classical Runtime Bound)** (`main.tex:607-619`, `theo:arikan`).
On input of a single-key guessing instance `(D, 1_k)`, `KeyGuess` outputs `k` in expected time
`2^{H_{1/2}(D)} / (1 + log₂ |K|) ≤ E[T_KG] ≤ 2^{H_{1/2}(D)}`. -/
theorem arikan_classical_runtime [Finite κ] (p : PMF κ) :
    (2 : ℝ) ^ renyiEntropy (1 / 2) p / (1 + Real.logb 2 (supportCard p)) ≤
        classicalExpectedTime p ∧
      classicalExpectedTime p ≤ (2 : ℝ) ^ renyiEntropy (1 / 2) p := by
  have h := arikan_inequality p zero_lt_one
  have hhalf : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
  simpa only [hhalf, one_mul, Real.rpow_one, classicalExpectedTime] using h

/-! ### Multi-key guessing (Definition 3.3, Algorithms 2 and 3) -/

/-- Definition 3.3 (`main.tex:626-631`): a tuple `k' : Fin m → Option κ` solves the multi-key
guessing instance `(k_1, …, k_m)` with fraction `c` iff at least `c * m` keys are recovered. -/
def IsMultiKeySolution [DecidableEq κ] {m : ℕ} (k : Fin m → κ) (c : ℝ)
    (k' : Fin m → Option κ) : Prop :=
  c * m ≤ ((Finset.univ.filter fun j : Fin m => k' j = some (k j)).card : ℝ)

/-- Unfolding characterization of `IsMultiKeySolution`. -/
theorem isMultiKeySolution_iff [DecidableEq κ] {m : ℕ} (k : Fin m → κ) (c : ℝ)
    (k' : Fin m → Option κ) :
    IsMultiKeySolution k c k' ↔
      c * m ≤ ((Finset.univ.filter fun j : Fin m => k' j = some (k j)).card : ℝ) := by
  unfold IsMultiKeySolution; rfl

/-- The set `M_t = {GetKey_D(1), …, GetKey_D(min(t, |K|))}` of the `t` most likely keys. -/
noncomputable def topKeys [Finite κ] [DecidableEq κ] {p : PMF κ} (e : KeyEnum p) (t : ℕ) :
    Finset κ :=
  (Finset.univ.filter fun i : Fin (supportCard p) => i.val < t).image fun i => (e.toEquiv i).1

/-- Membership characterization for `topKeys e t`. -/
theorem mem_topKeys_iff [Finite κ] [DecidableEq κ] {p : PMF κ} (e : KeyEnum p) (t : ℕ) (x : κ) :
    x ∈ topKeys e t ↔ ∃ hx : x ∈ p.support, (e.toEquiv.symm ⟨x, hx⟩).val < t := by
  simp only [topKeys, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(e.toEquiv i).2, by simpa using hi⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨e.toEquiv.symm ⟨x, hx⟩, hlt, by simp⟩

/-- Algorithm 2 (`AbortedKeyGuess`, `alg:aborted`, `main.tex:634-658`): queries at most the first
`t` most likely keys and returns `none` (`⊥`) if the key is not found within `t` trials. -/
noncomputable def abortedKeyGuess [Finite κ] {p : PMF κ} (e : KeyEnum p) (oracle : κ → Bool)
    (t : ℕ) : Option κ :=
  ((List.finRange (supportCard p)).find? fun i =>
      decide (i.val < t) && oracle (e.toEquiv i).1).map fun i => (e.toEquiv i).1

/-- Number of oracle queries made by Algorithm 2 (`AbortedKeyGuess`) with budget `t`. -/
noncomputable def abortedKeyGuessQueries [Finite κ] {p : PMF κ} (e : KeyEnum p) (oracle : κ → Bool)
    (t : ℕ) : ℕ :=
  match (List.finRange (supportCard p)).find? fun i =>
      decide (i.val < t) && oracle (e.toEquiv i).1 with
  | some i => i.val + 1
  | none => min t (supportCard p)

/-- Algorithm 2 (`AbortedKeyGuess`) makes at most `t` oracle queries. -/
theorem abortedKeyGuessQueries_le [Finite κ] {p : PMF κ} (e : KeyEnum p) (oracle : κ → Bool)
    (t : ℕ) : abortedKeyGuessQueries e oracle t ≤ t := by
  unfold abortedKeyGuessQueries
  cases h : (List.finRange (supportCard p)).find? (fun i =>
      decide (i.val < t) && oracle (e.toEquiv i).1) with
  | none => exact min_le_left t (supportCard p)
  | some i =>
    have hi := List.find?_some h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    dsimp only
    omega

/-- `AbortedKeyGuess` finds a supported key `k` iff `k` lies among the `t` most likely keys. -/
theorem abortedKeyGuess_eq_some_iff [Finite κ] [DecidableEq κ] {p : PMF κ} (e : KeyEnum p)
    {k : κ} (hk : k ∈ p.support) (t : ℕ) :
    abortedKeyGuess e (keyOracle k) t = some k ↔ k ∈ topKeys e t := by
  rw [mem_topKeys_iff]
  unfold abortedKeyGuess
  let idx : Fin (supportCard p) := e.toEquiv.symm ⟨k, hk⟩
  by_cases hlt : idx.val < t
  · have hfind : (List.finRange (supportCard p)).find? (fun i =>
        decide (i.val < t) && keyOracle k (e.toEquiv i).1) = some idx := by
      refine finRange_find?_eq_some_of_unique (by simp [keyOracle, idx, hlt]) fun i hi => ?_
      simp only [Bool.and_eq_true, keyOracle, decide_eq_true_eq] at hi
      simpa [idx] using congrArg e.toEquiv.symm (Subtype.ext hi.2 : e.toEquiv i = ⟨k, hk⟩)
    simp [hfind, idx, hk, hlt]
  · have hnone : (List.finRange (supportCard p)).find? (fun i =>
        decide (i.val < t) && keyOracle k (e.toEquiv i).1) = none := by
      refine finRange_find?_eq_none_of_all_false fun i => ?_
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, keyOracle]
      by_cases hi : i.val < t
      · right
        intro heq
        have hEq : i = idx := by
          simpa [idx] using congrArg e.toEquiv.symm (Subtype.ext heq : e.toEquiv i = ⟨k, hk⟩)
        exact hlt (hEq ▸ hi)
      · exact Or.inl hi
    simp [hnone, idx, hlt]

/-- `AbortedKeyGuess` returns `some _` on a supported key `k` iff `k ∈ topKeys e t`. -/
theorem abortedKeyGuess_isSome_iff [Finite κ] [DecidableEq κ] {p : PMF κ} (e : KeyEnum p)
    {k : κ} (hk : k ∈ p.support) (t : ℕ) :
    (abortedKeyGuess e (keyOracle k) t).isSome = true ↔ k ∈ topKeys e t := by
  rw [← abortedKeyGuess_eq_some_iff e hk t]
  constructor
  · intro h
    cases hval : abortedKeyGuess e (keyOracle k) t with
    | none => simp [hval] at h
    | some x =>
      unfold abortedKeyGuess at hval
      cases hf : (List.finRange (supportCard p)).find? (fun i =>
          decide (i.val < t) && keyOracle k (e.toEquiv i).1) with
      | none => simp [hf] at hval
      | some i =>
        have hi := List.find?_some hf
        simp only [Bool.and_eq_true, keyOracle, decide_eq_true_eq] at hi
        simp only [hf, Option.map_some, Option.some.injEq] at hval
        rw [← hval, hi.2]
  · intro h; simp [h]

/-- Stopping round `α_max ≥ 1` of Algorithm 3 (`MultiKeyGuess`, `alg:multiGuess`,
`main.tex:661-687`): the smallest `α ≥ 1` with `t = 2^α` at which at least `c * m` keys are
recovered, capped at `max 1 (Nat.clog 2 (supportCard p))`. -/
noncomputable def multiKeyGuessRounds [Finite κ] {p : PMF κ} (e : KeyEnum p)
    {m : ℕ} (oracles : Fin m → κ → Bool) (c : ℝ) : ℕ :=
  let maxR := max 1 (Nat.clog 2 (supportCard p))
  match (List.range' 1 maxR).find? fun α =>
      decide (c * m ≤ ((Finset.univ.filter fun j : Fin m =>
        (abortedKeyGuess e (oracles j) (2 ^ α)).isSome = true).card : ℝ)) with
  | some α => α
  | none => maxR

/-- Algorithm 3 (`MultiKeyGuess`, `alg:multiGuess`, `main.tex:661-687`): runs `AbortedKeyGuess`
with doubling budgets `t = 2, 4, …, 2^{α_max}` and returns the recovered key tuple. -/
noncomputable def multiKeyGuess [Finite κ] {p : PMF κ} (e : KeyEnum p)
    {m : ℕ} (oracles : Fin m → κ → Bool) (c : ℝ) : Fin m → Option κ :=
  fun j => abortedKeyGuess e (oracles j) (2 ^ multiKeyGuessRounds e oracles c)

/-- Unfolding identity for `multiKeyGuessRounds`. -/
theorem multiKeyGuessRounds_eq_find? [Finite κ] {p : PMF κ} (e : KeyEnum p)
    {m : ℕ} (oracles : Fin m → κ → Bool) (c : ℝ) :
    multiKeyGuessRounds e oracles c =
      match (List.range' 1 (max 1 (Nat.clog 2 (supportCard p)))).find? fun α =>
          decide (c * m ≤ ((Finset.univ.filter fun j : Fin m =>
            (abortedKeyGuess e (oracles j) (2 ^ α)).isSome = true).card : ℝ)) with
      | some α => α
      | none => max 1 (Nat.clog 2 (supportCard p)) := by
  unfold multiKeyGuessRounds; rfl

/-- Coordinate formula for `multiKeyGuess`. -/
theorem multiKeyGuess_apply [Finite κ] {p : PMF κ} (e : KeyEnum p)
    {m : ℕ} (oracles : Fin m → κ → Bool) (c : ℝ) (j : Fin m) :
    multiKeyGuess e oracles c j =
      abortedKeyGuess e (oracles j) (2 ^ multiKeyGuessRounds e oracles c) := by
  unfold multiKeyGuess; rfl

/-- Total oracle queries made by Algorithm 3 (`MultiKeyGuess`) across rounds `1, …, α_max`. -/
noncomputable def multiKeyGuessQueries [Finite κ] {p : PMF κ} (e : KeyEnum p)
    {m : ℕ} (oracles : Fin m → κ → Bool) (c : ℝ) : ℕ :=
  ∑ α ∈ Finset.Icc 1 (multiKeyGuessRounds e oracles c),
    ∑ j : Fin m, abortedKeyGuessQueries e (oracles j) (2 ^ α)

/-- Amortized query cost per key `T_MKG = multiKeyGuessQueries / m` of Algorithm 3. -/
noncomputable def multiKeyGuessAmortizedCost [Finite κ] {p : PMF κ} (e : KeyEnum p)
    {m : ℕ} (oracles : Fin m → κ → Bool) (c : ℝ) : ℝ :=
  (multiKeyGuessQueries e oracles c : ℝ) / m

/-- On any supported key tuple with `c ≤ 1`, Algorithm 3 (`MultiKeyGuess`) returns a valid
multi-key solution. -/
theorem multiKeyGuess_isSolution [Finite κ] [DecidableEq κ] {p : PMF κ} (e : KeyEnum p)
    {m : ℕ} {k : Fin m → κ} (hk : ∀ j, k j ∈ p.support) {c : ℝ} (hc : c ≤ 1) :
    IsMultiKeySolution k c (multiKeyGuess e (fun j => keyOracle (k j)) c) := by
  classical
  set maxR := max 1 (Nat.clog 2 (supportCard p))
  have hmax_ge : supportCard p ≤ 2 ^ maxR :=
    (Nat.le_pow_clog (by norm_num : 1 < 2) (supportCard p)).trans
      (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  have hmax_mem : maxR ∈ List.range' 1 maxR := by
    rw [List.mem_range']
    refine ⟨maxR - 1, ?_, ?_⟩ <;> omega
  have hmax_sat : c * m ≤ ((Finset.univ.filter fun j : Fin m =>
      (abortedKeyGuess e (keyOracle (k j)) (2 ^ maxR)).isSome = true).card : ℝ) := by
    have hall : (Finset.univ.filter fun j : Fin m =>
        (abortedKeyGuess e (keyOracle (k j)) (2 ^ maxR)).isSome = true) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        abortedKeyGuess_isSome_iff e (hk j), mem_topKeys_iff]
      exact ⟨hk j, (e.toEquiv.symm ⟨k j, hk j⟩).isLt.trans_le hmax_ge⟩
    rw [hall, Finset.card_univ, Fintype.card_fin]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hround_sat : c * m ≤ ((Finset.univ.filter fun j : Fin m =>
      (abortedKeyGuess e (keyOracle (k j))
        (2 ^ multiKeyGuessRounds e (fun j => keyOracle (k j)) c)).isSome = true).card : ℝ) := by
    cases hfind : (List.range' 1 maxR).find? (fun α =>
        decide (c * m ≤ ((Finset.univ.filter fun j : Fin m =>
          (abortedKeyGuess e (keyOracle (k j)) (2 ^ α)).isSome = true).card : ℝ))) with
    | some α =>
      have hround_eq : multiKeyGuessRounds e (fun j => keyOracle (k j)) c = α := by
        rw [multiKeyGuessRounds_eq_find?, hfind]
      rw [hround_eq]
      have h := List.find?_some hfind
      rwa [decide_eq_true_eq] at h
    | none =>
      have hround_eq : multiKeyGuessRounds e (fun j => keyOracle (k j)) c = maxR := by
        rw [multiKeyGuessRounds_eq_find?, hfind]
      rw [hround_eq]
      exact hmax_sat
  refine hround_sat.trans_eq ?_
  congr 2
  congr 1
  ext j
  simp only [multiKeyGuess, abortedKeyGuess_isSome_iff e (hk j),
    abortedKeyGuess_eq_some_iff e (hk j)]

/-- Stopping-round characterization: if `α₀ ≥ 1` has at least `c * m` keys in `topKeys e (2^α₀)`,
then `multiKeyGuessRounds ≤ α₀`. -/
theorem multiKeyGuessRounds_le_of_card_ge [Finite κ] [DecidableEq κ] {p : PMF κ} (e : KeyEnum p)
    {m : ℕ} {k : Fin m → κ} (hk : ∀ j, k j ∈ p.support) {c : ℝ} {α₀ : ℕ} (hα₀ : 1 ≤ α₀)
    (hcard : c * m ≤ ((Finset.univ.filter fun j : Fin m => k j ∈ topKeys e (2 ^ α₀)).card : ℝ)) :
    multiKeyGuessRounds e (fun j => keyOracle (k j)) c ≤ α₀ := by
  classical
  set maxR := max 1 (Nat.clog 2 (supportCard p))
  by_cases hle : maxR ≤ α₀
  · unfold multiKeyGuessRounds
    dsimp only
    cases hfind : (List.range' 1 maxR).find? (fun α =>
        decide (c * m ≤ ((Finset.univ.filter fun j : Fin m =>
          (abortedKeyGuess e (keyOracle (k j)) (2 ^ α)).isSome = true).card : ℝ))) with
    | none => exact hle
    | some α =>
      have hmem := List.mem_of_find?_eq_some hfind
      rw [List.mem_range'] at hmem
      dsimp only
      omega
  · push Not at hle
    have hmem : α₀ ∈ List.range' 1 maxR := by
      rw [List.mem_range']
      exact ⟨α₀ - 1, by omega, by omega⟩
    have hsat : decide (c * m ≤ ((Finset.univ.filter fun j : Fin m =>
        (abortedKeyGuess e (keyOracle (k j)) (2 ^ α₀)).isSome = true).card : ℝ)) = true := by
      rw [decide_eq_true_eq]
      refine hcard.trans_eq ?_
      congr 2; congr 1; ext j
      simp [abortedKeyGuess_isSome_iff e (hk j)]
    unfold multiKeyGuessRounds
    dsimp only
    cases hfind : (List.range' 1 maxR).find? (fun α =>
        decide (c * m ≤ ((Finset.univ.filter fun j : Fin m =>
          (abortedKeyGuess e (keyOracle (k j)) (2 ^ α)).isSome = true).card : ℝ))) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hfind α₀ hmem
      simp [hsat] at this
    | some α =>
      dsimp only
      by_contra hgt
      push Not at hgt
      have hfi := List.find?_eq_some_iff_getElem.mp hfind
      obtain ⟨_, k₀, hk₀, hgetk, hfirst⟩ := hfi
      simp only [List.getElem_range'] at hgetk
      have hlt_k₀ : α₀ - 1 < k₀ := by omega
      have hf := hfirst (α₀ - 1) hlt_k₀
      simp only [List.getElem_range', Bool.not_eq_true'] at hf
      have h1 : 1 + 1 * (α₀ - 1) = α₀ := by omega
      rw [h1, hsat] at hf
      exact Bool.noConfusion hf

/-- Geometric-series bound on total queries of Algorithm 3 (`MultiKeyGuess`):
`multiKeyGuessQueries ≤ m * (2 * 2^{α_max})`. -/
theorem multiKeyGuessQueries_le [Finite κ] {p : PMF κ} (e : KeyEnum p)
    {m : ℕ} (oracles : Fin m → κ → Bool) (c : ℝ) :
    multiKeyGuessQueries e oracles c ≤
      m * (2 * 2 ^ multiKeyGuessRounds e oracles c) := by
  set r := multiKeyGuessRounds e oracles c
  have hgeom : ∑ α ∈ Finset.Icc 1 r, 2 ^ α ≤ 2 * 2 ^ r := by
    induction r with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
  calc multiKeyGuessQueries e oracles c
      = ∑ α ∈ Finset.Icc 1 r, ∑ j : Fin m, abortedKeyGuessQueries e (oracles j) (2 ^ α) := rfl
    _ ≤ ∑ α ∈ Finset.Icc 1 r, ∑ _j : Fin m, 2 ^ α :=
        Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ =>
          abortedKeyGuessQueries_le e (oracles j) (2 ^ α)
    _ = ∑ α ∈ Finset.Icc 1 r, m * 2 ^ α := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = m * ∑ α ∈ Finset.Icc 1 r, 2 ^ α := (Finset.mul_sum _ _ _).symm
    _ ≤ m * (2 * 2 ^ r) := Nat.mul_le_mul_left m hgeom

/-- Amortized cost per key of Algorithm 3 (`MultiKeyGuess`) is at most `2 * 2^{α_max}`. -/
theorem multiKeyGuessAmortizedCost_le [Finite κ] {p : PMF κ} (e : KeyEnum p)
    {m : ℕ} (hm : 0 < m) (oracles : Fin m → κ → Bool) (c : ℝ) :
    multiKeyGuessAmortizedCost e oracles c ≤
      2 * (2 : ℝ) ^ multiKeyGuessRounds e oracles c := by
  unfold multiKeyGuessAmortizedCost
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [div_le_iff₀ hmR]
  have h := multiKeyGuessQueries_le e oracles c
  have hR : (multiKeyGuessQueries e oracles c : ℝ) ≤
      (m : ℝ) * (2 * (2 : ℝ) ^ multiKeyGuessRounds e oracles c) := by exact_mod_cast h
  linarith

/-- Stopping round of Algorithm 3 is bounded by `max 1 ⌈log₂ |K|⌉`. -/
theorem multiKeyGuessRounds_le_max_clog [Finite κ] {p : PMF κ} (e : KeyEnum p)
    {m : ℕ} (oracles : Fin m → κ → Bool) (c : ℝ) :
    multiKeyGuessRounds e oracles c ≤ max 1 (Nat.clog 2 (supportCard p)) := by
  unfold multiKeyGuessRounds
  dsimp only
  cases hfind : (List.range' 1 (max 1 (Nat.clog 2 (supportCard p)))).find? _ with
  | none => exact le_rfl
  | some α =>
    have hmem := List.mem_of_find?_eq_some hfind
    rw [List.mem_range'] at hmem
    dsimp only
    omega

/-! ### Core set and typical set (Definition 3.5, Lemmas 3.6 and 3.7) -/

/-- Definition 3.5 (`main.tex:714-720`): the core set `C_χ^{n,δ}` consists of all supported
`n`-tuples with probability at least `2^{-H(χ)n - δn}`. -/
noncomputable def coreSet [Finite α] (χ : PMF α) (n : ℕ) (δ : ℝ) : Finset (Fin n → α) :=
  (supportFinset (Cslib.Probability.PMF.iid χ n)).filter fun a =>
    (2 : ℝ) ^ (-(shannonEntropy χ * n) - δ * n) ≤ (Cslib.Probability.PMF.iid χ n a).toReal

/-- Typical set `T_χ^{n,δ}` (`main.tex:721-725`), contained in the core set `C_χ^{n,δ}`. -/
noncomputable def typicalSet [Finite α] (χ : PMF α) (n : ℕ) (δ : ℝ) : Finset (Fin n → α) :=
  (supportFinset (Cslib.Probability.PMF.iid χ n)).filter fun a =>
    (2 : ℝ) ^ (-(shannonEntropy χ * n) - δ * n) ≤ (Cslib.Probability.PMF.iid χ n a).toReal ∧
      (Cslib.Probability.PMF.iid χ n a).toReal ≤ (2 : ℝ) ^ (-(shannonEntropy χ * n) + δ * n)

/-- The typical set `T_χ^{n,δ}` is a subset of the core set `C_χ^{n,δ}`. -/
theorem typicalSet_subset_coreSet [Finite α] (χ : PMF α) (n : ℕ) (δ : ℝ) :
    typicalSet χ n δ ⊆ coreSet χ n δ := by
  intro a ha
  simp only [typicalSet, coreSet, Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, ha.2.1⟩

private theorem mem_coreSet_iff_sum_surprisal_le [Finite α] (χ : PMF α) (n : ℕ) (δ : ℝ)
    {a : Fin n → α} (ha : a ∈ (Cslib.Probability.PMF.iid χ n).support) :
    a ∈ coreSet χ n δ ↔
      ∑ i : Fin n, Cslib.Probability.PMF.surprisal χ (a i) ≤
        shannonEntropy χ * n + δ * n := by
  have ha' : a ∈ supportFinset (Cslib.Probability.PMF.iid χ n) := (mem_supportFinset _ a).mpr ha
  simp only [coreSet, Finset.mem_filter, ha', true_and]
  have hsur : Cslib.Probability.PMF.surprisal (Cslib.Probability.PMF.iid χ n) a =
      ∑ i : Fin n, Cslib.Probability.PMF.surprisal χ (a i) := by
    rw [Cslib.Probability.PMF.surprisal, Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
    have hpos : ∀ i : Fin n, (χ (a i)).toReal ≠ 0 := fun i =>
      (ENNReal.toReal_pos ((Cslib.Probability.PMF.mem_support_iid_iff χ a).mp ha i)
        (PMF.apply_ne_top χ _)).ne'
    rw [Real.logb_prod _ _ (fun i _ => hpos i), ← Finset.sum_neg_distrib]
    rfl
  rw [← hsur, Cslib.Probability.PMF.surprisal_le_iff_mass_ge _ a ha]
  have hexp : -(shannonEntropy χ * n + δ * n) = -(shannonEntropy χ * n) - δ * n := by ring
  rw [hexp]

/-- **Lemma 3.7 (`lemma:sizeCore`, `main.tex:785-801`)**:
for every distribution `χ`, `n ∈ ℕ`, and `δ ≥ 0`, `|C_χ^{n,δ}| ≤ 2^{H(χ)n + δn}`. -/
theorem card_coreSet_le [Finite α] (χ : PMF α) (n : ℕ) (δ : ℝ) :
    ((coreSet χ n δ).card : ℝ) ≤ (2 : ℝ) ^ (shannonEntropy χ * n + δ * n) := by
  have h1 : ((coreSet χ n δ).card : ℝ) * (2 : ℝ) ^ (-(shannonEntropy χ * n) - δ * n) ≤ 1 := by
    calc ((coreSet χ n δ).card : ℝ) * (2 : ℝ) ^ (-(shannonEntropy χ * n) - δ * n)
        = ∑ _a ∈ coreSet χ n δ, (2 : ℝ) ^ (-(shannonEntropy χ * n) - δ * n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ coreSet χ n δ, (Cslib.Probability.PMF.iid χ n a).toReal :=
          Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2
      _ ≤ ∑ a ∈ supportFinset (Cslib.Probability.PMF.iid χ n),
            (Cslib.Probability.PMF.iid χ n a).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => ENNReal.toReal_nonneg
      _ = 1 := sum_supportFinset_toReal _
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (shannonEntropy χ * n + δ * n) := by positivity
  have hmul : (2 : ℝ) ^ (-(shannonEntropy χ * n) - δ * n) *
      (2 : ℝ) ^ (shannonEntropy χ * n + δ * n) = 1 := by
    rw [← Real.rpow_add two_pos]
    have : -(shannonEntropy χ * n) - δ * n + (shannonEntropy χ * n + δ * n) = 0 := by ring
    rw [this, Real.rpow_zero]
  have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
  rw [mul_assoc, hmul, mul_one, one_mul] at h2
  exact h2

/-- Core-set inclusion (`main.tex:838`): if `H(χ)n + δn ≤ α`, then `C_χ^{n,δ} ⊆ M(α)`. -/
theorem coreSet_subset_topKeys [Finite α] [DecidableEq α] (χ : PMF α) (n : ℕ) (δ : ℝ)
    (e : KeyEnum (Cslib.Probability.PMF.iid χ n)) {r : ℕ}
    (hr : shannonEntropy χ * n + δ * n ≤ r) :
    coreSet χ n δ ⊆ topKeys e (2 ^ r) := by
  intro a ha
  have ha_supp : a ∈ (Cslib.Probability.PMF.iid χ n).support :=
    (mem_supportFinset _ a).mp (Finset.mem_filter.mp ha).1
  have ha_mass : (2 : ℝ) ^ (-(shannonEntropy χ * n) - δ * n) ≤
      (Cslib.Probability.PMF.iid χ n a).toReal := (Finset.mem_filter.mp ha).2
  rw [mem_topKeys_iff]
  refine ⟨ha_supp, ?_⟩
  by_contra hge
  push Not at hge
  let idx := e.toEquiv.symm ⟨a, ha_supp⟩
  have hsub : (Finset.Iic idx).image (fun j => (e.toEquiv j).1) ⊆ coreSet χ n δ := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
    simp only [coreSet, Finset.mem_filter, mem_supportFinset]
    refine ⟨(e.toEquiv j).2, ha_mass.trans ?_⟩
    have hprob := e.prob_antitone (Finset.mem_Iic.mp hj)
    rw [e.prob_eq, e.prob_eq] at hprob
    simpa [idx] using hprob
  have hcard_img : ((Finset.Iic idx).image (fun j => (e.toEquiv j).1)).card = idx.val + 1 := by
    rw [Finset.card_image_of_injective _ fun j₁ j₂ h => e.toEquiv.injective (Subtype.ext h)]
    simp [Fin.card_Iic]
  have hcard_le : idx.val + 1 ≤ (coreSet χ n δ).card := by
    rw [← hcard_img]; exact Finset.card_le_card hsub
  have hcore_le : ((coreSet χ n δ).card : ℝ) ≤ (2 : ℝ) ^ r := by
    calc ((coreSet χ n δ).card : ℝ)
        ≤ (2 : ℝ) ^ (shannonEntropy χ * n + δ * n) := card_coreSet_le χ n δ
      _ ≤ (2 : ℝ) ^ (r : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
      _ = (2 : ℝ) ^ r := Real.rpow_natCast 2 r
  have hnat_le : (coreSet χ n δ).card ≤ 2 ^ r := by exact_mod_cast hcore_le
  omega

/-- **Lemma 3.6, Part 1 (`lemma:typical`, `eq:typicalUpper`, `main.tex:728-735`)**:
for any finite-support distribution `χ`, there exists `C ≥ 0` such that for all `n ≥ 1` and
`δ ≥ 0`, `Pr_{k ← χ^n}[k ∈ C_χ^{n,δ}] ≥ 1/2 - C / √n`. -/
theorem coreSet_prob_ge_half_sub [Finite α] (χ : PMF α) :
    ∃ C ≥ 0, ∀ {n : ℕ}, 0 < n → ∀ {δ : ℝ}, 0 ≤ δ →
      (1 / 2 : ℝ) - C / √(n : ℝ) ≤
        ((Cslib.Probability.PMF.iid χ n).toOuterMeasure {k | k ∈ coreSet χ n δ}).toReal := by
  classical
  let := Fintype.ofFinite α
  by_cases hu : IsUniformOnSupport χ
  · refine ⟨0, le_rfl, fun {n} hn {δ} hδ => ?_⟩
    have hprob_one : ((Cslib.Probability.PMF.iid χ n).toOuterMeasure
        {k | k ∈ coreSet χ n δ}).toReal = 1 := by
      have hall : ∀ a ∈ (Cslib.Probability.PMF.iid χ n).support, a ∈ coreSet χ n δ := by
        intro a ha
        rw [mem_coreSet_iff_sum_surprisal_le χ n δ ha]
        have hsur_eq : ∀ i : Fin n, Cslib.Probability.PMF.surprisal χ (a i) =
            shannonEntropy χ := fun i => by
          have hi := (Cslib.Probability.PMF.mem_support_iid_iff χ a).mp ha i
          rw [Cslib.Probability.PMF.surprisal,
            toReal_eq_inv_supportCard_of_isUniformOnSupport hu hi, Real.logb_inv, neg_neg,
            ← renyiEntropy_one, renyiEntropy_of_isUniformOnSupport hu 1]
        simp_rw [hsur_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      rw [← sum_supportFinset_toReal (Cslib.Probability.PMF.iid χ n)]
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have ha' : a ∈ (Cslib.Probability.PMF.iid χ n).support := (mem_supportFinset _ a).mp ha
        simp [hall a ha']
      · intro a _ ha
        rw [mem_supportFinset] at ha
        simp [(PMF.apply_eq_zero_iff _ a).mpr ha]
    rw [hprob_one, zero_div, sub_zero]
    norm_num
  · -- Non-uniform `χ`: surprisal has strictly positive variance, apply Berry–Esseen.
    have hmean : ∑ b : α, (χ b).toReal * Cslib.Probability.PMF.surprisal χ b =
        shannonEntropy χ := (Cslib.Probability.PMF.entropy_eq_sum_surprisal χ).symm
    have hvar : 0 < ∑ a : α, (χ a).toReal *
        (Cslib.Probability.PMF.surprisal χ a -
          ∑ b : α, (χ b).toReal * Cslib.Probability.PMF.surprisal χ b) ^ 2 := by
      rw [hmean]
      have hnn : ∀ a ∈ (Finset.univ : Finset α),
          0 ≤ (χ a).toReal * (Cslib.Probability.PMF.surprisal χ a - shannonEntropy χ) ^ 2 :=
        fun a _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      rw [isUniformOnSupport_iff_toReal] at hu
      push Not at hu
      obtain ⟨x, hx, y, hy, hne⟩ := hu
      have hsur_ne : Cslib.Probability.PMF.surprisal χ x ≠ Cslib.Probability.PMF.surprisal χ y := by
        intro heq
        rw [Cslib.Probability.PMF.surprisal, Cslib.Probability.PMF.surprisal, neg_inj] at heq
        have hxpos : 0 < (χ x).toReal := ENNReal.toReal_pos hx (PMF.apply_ne_top χ x)
        have hypos : 0 < (χ y).toReal := ENNReal.toReal_pos hy (PMF.apply_ne_top χ y)
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        have hln : Real.log (χ x).toReal = Real.log (χ y).toReal := by
          simp only [Real.logb] at heq
          exact (div_left_inj₀ hlog2).mp heq
        exact hne (Real.log_injOn_pos hxpos hypos hln)
      have hex : ∃ z ∈ χ.support, Cslib.Probability.PMF.surprisal χ z ≠ shannonEntropy χ := by
        by_cases h1 : Cslib.Probability.PMF.surprisal χ x = shannonEntropy χ
        · exact ⟨y, hy, fun h2 => hsur_ne (h1.trans h2.symm)⟩
        · exact ⟨x, hx, h1⟩
      obtain ⟨z, hz, hz_ne⟩ := hex
      refine Finset.sum_pos' hnn ⟨z, Finset.mem_univ z, ?_⟩
      exact mul_pos (ENNReal.toReal_pos hz (PMF.apply_ne_top χ z))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hz_ne))
    obtain ⟨C, hCpos, hbe⟩ := berry_esseen_pmf χ (Cslib.Probability.PMF.surprisal χ) hvar
    refine ⟨C, hCpos.le, ?_⟩
    intro n hn δ hδ
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
    have hbe_t := hbe hn (δ * √(n : ℝ))
    have hcdf_ge : (1 / 2 : ℝ) ≤ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        (δ * √(n : ℝ) / √(∑ a : α, (χ a).toReal *
          (Cslib.Probability.PMF.surprisal χ a -
            ∑ b : α, (χ b).toReal * Cslib.Probability.PMF.surprisal χ b) ^ 2)) := by
      rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone (by positivity)
    have hprob_eq : ((Cslib.Probability.PMF.iid χ n).toOuterMeasure
          {k | k ∈ coreSet χ n δ}).toReal =
        ((Cslib.Probability.PMF.iid χ n).toOuterMeasure
          {v | (√(n : ℝ))⁻¹ * ∑ i : Fin n,
            (Cslib.Probability.PMF.surprisal χ (v i) -
              ∑ b : α, (χ b).toReal * Cslib.Probability.PMF.surprisal χ b) ≤
                δ * √(n : ℝ)}).toReal := by
      congr 1
      refine PMF.toOuterMeasure_apply_eq_of_inter_support_eq _ ?_
      ext v
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine and_congr_left fun hv => ?_
      rw [mem_coreSet_iff_sum_surprisal_le χ n δ hv, hmean, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_le_iff₀ hsqn, mul_left_comm, Real.mul_self_sqrt hnR.le]
      constructor <;> intro h <;> linarith
    rw [hprob_eq]
    have hlow := (abs_le.mp hbe_t).1
    linarith

/-- **Lemma 3.6, Part 2 (`lemma:typical`, `eq:typicalProb`, `main.tex:736-740`)**:
for any finite-support distribution `χ`, there exists `C > 0` such that for all `n ≥ 1` and
`ε ∈ (0, 1)`, setting `δ = C √(ln(ε⁻¹) / n)` gives `Pr_{k ← χ^n}[k ∈ C_χ^{n,δ}] ≥ 1 - ε`. -/
theorem exists_delta_coreSet_prob_ge [Finite α] (χ : PMF α) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      1 - ε ≤ ((Cslib.Probability.PMF.iid χ n).toOuterMeasure
        {k | k ∈ coreSet χ n (C * √(Real.log ε⁻¹ / n))}).toReal := by
  classical
  let := Fintype.ofFinite α
  set M : ℝ := (supportFinset χ).sup' (supportFinset_nonempty χ)
    fun a => Cslib.Probability.PMF.surprisal χ a
  have hM_nn : 0 ≤ M := by
    obtain ⟨a₀, ha₀⟩ := supportFinset_nonempty χ
    exact (Cslib.Probability.PMF.surprisal_nonneg χ a₀).trans
      (Finset.le_sup' (fun a => Cslib.Probability.PMF.surprisal χ a) ha₀)
  set B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨B / √2, by positivity, ?_⟩
  intro n hn ε hε0 hε1
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log ε⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩)
  set δ : ℝ := (B / √2) * √(Real.log ε⁻¹ / n)
  have hδ_nn : 0 ≤ δ := by positivity
  -- Apply Hoeffding's inequality (`Cslib.Probability.PMF.pi_sum_ge_mean_add`).
  have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add
    (p := fun _ : Fin n => χ)
    (score := fun _ a => Cslib.Probability.PMF.surprisal χ a)
    (bound := B) (ε := (n : ℝ) * δ) hB_pos.le
    (fun _ a ha => ⟨Cslib.Probability.PMF.surprisal_nonneg χ a,
      (Finset.le_sup' (fun b => Cslib.Probability.PMF.surprisal χ b)
        ((mem_supportFinset χ a).mpr ha)).trans (le_max_left _ _)⟩)
    (by positivity)
  rw [← Cslib.Probability.PMF.iid_eq_pi] at hhoeff
  have hmean_sum : ∑ _i : Fin n, ∑ a : α, (χ a).toReal * Cslib.Probability.PMF.surprisal χ a =
      shannonEntropy χ * n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Cslib.Probability.PMF.entropy_eq_sum_surprisal]
    change (n : ℝ) * shannonEntropy χ = shannonEntropy χ * n
    ring
  rw [hmean_sum, Fintype.card_fin] at hhoeff
  have hexp_eq : -2 * ((n : ℝ) * δ) ^ 2 / ((n : ℝ) * B ^ 2) = -Real.log ε⁻¹ := by
    have hδsq : δ ^ 2 = (B ^ 2 / 2) * (Real.log ε⁻¹ / n) := by
      simp only [δ, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (div_nonneg hlog_pos.le hnR.le)]
    rw [mul_pow, hδsq]
    have hBne : B ≠ 0 := hB_pos.ne'
    field_simp
  rw [hexp_eq, Real.exp_neg, Real.exp_log (inv_pos.mpr hε0), inv_inv] at hhoeff
  have hcompl : ((Cslib.Probability.PMF.iid χ n).toOuterMeasure
      {k | k ∉ coreSet χ n δ}).toReal ≤ ε := by
    refine le_trans ?_ hhoeff
    refine toOuterMeasure_toReal_mono_inter_support (Cslib.Probability.PMF.iid χ n) ?_
    rintro k ⟨hk_not, hk_supp⟩
    refine ⟨?_, hk_supp⟩
    rw [Set.mem_ofPred_eq, mem_coreSet_iff_sum_surprisal_le χ n δ hk_supp] at hk_not
    push Not at hk_not
    simp only [Set.mem_ofPred_eq]
    have hmul_comm : (n : ℝ) * δ = δ * n := mul_comm _ _
    linarith
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.iid χ n) {k | k ∈ coreSet χ n δ}
  have hset : ({k | k ∈ coreSet χ n δ} : Set (Fin n → α))ᶜ = {k | k ∉ coreSet χ n δ} := rfl
  rw [hset] at hadd
  linarith

/-! ### Theorem 3.4 (Classical Multi-Key Guessing Runtime) -/

/-- Shared high-probability stopping-round tail bound for both classical (`MultiKeyGuess`) and
quantum (`QuantumMultiKeyGuess`) multi-key guessing: if `topKeys e (2 ^ r)` has probability mass
at least `c' > c`, then at least `c * m` out of `m` i.i.d. keys lie in `topKeys e (2 ^ r)` with
probability at least `1 - exp(-2 (c' - c)² m)`. -/
theorem prob_card_topKeys_ge_of_mass_ge [Finite κ] [DecidableEq κ] (p : PMF κ)
    (e : KeyEnum p) {r : ℕ} {c c' : ℝ} (hcc' : c < c')
    (hmass : c' ≤ (p.toOuterMeasure {k | k ∈ topKeys e (2 ^ r)}).toReal) (m : ℕ) :
    1 - Real.exp (-2 * (c' - c) ^ 2 * m) ≤
      ((Cslib.Probability.PMF.iid p m).toOuterMeasure
        {ks | c * m ≤
          ((Finset.univ.filter fun j : Fin m => ks j ∈ topKeys e (2 ^ r)).card : ℝ)}).toReal := by
  classical
  let := Fintype.ofFinite κ
  let score : Fin m → κ → ℝ := fun _ k => if k ∈ topKeys e (2 ^ r) then 1 else 0
  have hscore : ∀ (j : Fin m) (k : κ), k ∈ p.support → score j k ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ k _
    simp only [score]
    split_ifs <;> norm_num
  have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
    (p := fun _ : Fin m => p) score hscore (γ := c' - c) (by linarith)
  rw [← Cslib.Probability.PMF.iid_eq_pi, Fintype.card_fin] at hhoeff
  have hmean : ∑ _j : Fin m, ∑ a : κ, (p a).toReal * score _j a =
      (m : ℝ) * (p.toOuterMeasure {k | k ∈ topKeys e (2 ^ r)}).toReal := by
    have hinner : ∑ a : κ, (p a).toReal * (if a ∈ topKeys e (2 ^ r) then (1 : ℝ) else 0) =
        (p.toOuterMeasure {k | k ∈ topKeys e (2 ^ r)}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      rfl
    simp_rw [score, hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hmean] at hhoeff
  have hbad : ((Cslib.Probability.PMF.iid p m).toOuterMeasure
      {ks | ¬(c * m ≤
        ((Finset.univ.filter fun j : Fin m => ks j ∈ topKeys e (2 ^ r)).card : ℝ))}).toReal ≤
      Real.exp (-2 * (c' - c) ^ 2 * m) := by
    refine le_trans ?_ (hhoeff.trans_eq (by ring_nf))
    refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun ks hks => ?_
    simp only [Set.mem_ofPred_eq, not_le] at hks ⊢
    have hsum_card : ∑ j : Fin m, score j (ks j) =
        ((Finset.univ.filter fun j : Fin m => ks j ∈ topKeys e (2 ^ r)).card : ℝ) := by
      simp [score]
    rw [hsum_card]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.iid p m)
    {ks | c * m ≤ ((Finset.univ.filter fun j : Fin m => ks j ∈ topKeys e (2 ^ r)).card : ℝ)}
  have hcompl : ({ks | c * m ≤ ((Finset.univ.filter fun j : Fin m =>
      ks j ∈ topKeys e (2 ^ r)).card : ℝ)} : Set (Fin m → κ))ᶜ =
      {ks | ¬(c * m ≤ ((Finset.univ.filter fun j : Fin m =>
        ks j ∈ topKeys e (2 ^ r)).card : ℝ))} := rfl
  rw [hcompl] at hadd
  linarith

/-- **Theorem 3.4, Part 1 (`theo:const`, `eq:smallC`, `main.tex:698-707`)**:
for a product distribution `D = χ^n` with finite support and `0 < c < 1/2`, there exist constants
`β > 0` and `N₀` such that for all `n ≥ N₀` and `m ≥ 1`, with probability at least
`1 - exp(-β m)`, `MultiKeyGuess` solves the instance in at most `max 1 ⌈H(χ)n⌉` rounds with
amortized cost per key at most `4 · 2^{H(χ)n}` (in particular `Õ(2^{H(χ)n})`). -/
theorem multiKeyGuess_small_c [Finite α] [DecidableEq α] (χ : PMF α)
    {c : ℝ} (hc1 : c < 1 / 2) :
    ∃ β > 0, ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n → ∀ {m : ℕ}, 0 < m →
      ∀ (e : KeyEnum (Cslib.Probability.PMF.iid χ n)),
        1 - Real.exp (-β * m) ≤
          ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid χ n) m).toOuterMeasure
            {ks | IsMultiKeySolution ks c
                (multiKeyGuess e (fun j => keyOracle (ks j)) c) ∧
              multiKeyGuessRounds e (fun j => keyOracle (ks j)) c ≤
                max 1 ⌈shannonEntropy χ * n⌉₊ ∧
              multiKeyGuessAmortizedCost e (fun j => keyOracle (ks j)) c ≤
                4 * (2 : ℝ) ^ (shannonEntropy χ * n)}).toReal := by
  obtain ⟨C, hC0, hcore⟩ := coreSet_prob_ge_half_sub χ
  set c' : ℝ := (c + 1 / 2) / 2
  have hcc' : c < c' := by simp only [c']; linarith
  have hc'half : c' < 1 / 2 := by simp only [c']; linarith
  set gap : ℝ := 1 / 2 - c'
  have hgap : 0 < gap := by simp only [gap]; linarith
  set N₀ : ℕ := max 1 (Nat.ceil ((C / gap) ^ 2))
  refine ⟨2 * (c' - c) ^ 2, by positivity, N₀, ?_⟩
  intro n hn m hm e
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega : 0 < N₀) hn
  have hsqn_ge : C / gap ≤ √(n : ℝ) := by
    have h1 : (C / gap) ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hn)
    exact (Real.sqrt_sq (div_nonneg hC0 hgap.le)).symm.trans_le (Real.sqrt_le_sqrt h1)
  have hC_div : C / √(n : ℝ) ≤ gap := by
    have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    rw [div_le_iff₀ hsqn_pos]
    have h2 := (div_le_iff₀ hgap).mp hsqn_ge
    linarith
  set r : ℕ := max 1 ⌈shannonEntropy χ * n⌉₊
  have hr_ge : shannonEntropy χ * n + 0 * n ≤ (r : ℝ) := by
    rw [zero_mul, add_zero]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hmass_core : c' ≤ ((Cslib.Probability.PMF.iid χ n).toOuterMeasure
      {k | k ∈ coreSet χ n 0}).toReal := by
    have hc0' := hcore hn_pos le_rfl
    have hgap_def : gap = 1 / 2 - c' := rfl
    linarith
  have hmass_top : c' ≤ ((Cslib.Probability.PMF.iid χ n).toOuterMeasure
      {k | k ∈ topKeys e (2 ^ r)}).toReal :=
    hmass_core.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun k hk =>
      coreSet_subset_topKeys χ n 0 e hr_ge hk)
  have htail := prob_card_topKeys_ge_of_mass_ge (Cslib.Probability.PMF.iid χ n) e hcc' hmass_top m
  have hexp_eq : -(2 * (c' - c) ^ 2) * m = -2 * (c' - c) ^ 2 * m := by ring
  rw [hexp_eq]
  refine htail.trans ?_
  refine toOuterMeasure_toReal_mono_inter_support
    (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid χ n) m) ?_
  rintro ks ⟨hcard, hsupp⟩
  have hks : ∀ j, ks j ∈ (Cslib.Probability.PMF.iid χ n).support :=
    (Cslib.Probability.PMF.mem_support_iid_iff _ ks).mp hsupp
  have hsol := multiKeyGuess_isSolution e hks (by linarith : c ≤ 1)
  have hrounds : multiKeyGuessRounds e (fun j => keyOracle (ks j)) c ≤ r :=
    multiKeyGuessRounds_le_of_card_ge e hks (le_max_left 1 _) hcard
  have hcost : multiKeyGuessAmortizedCost e (fun j => keyOracle (ks j)) c ≤
      4 * (2 : ℝ) ^ (shannonEntropy χ * n) := by
    have h1 := multiKeyGuessAmortizedCost_le e hm (fun j => keyOracle (ks j)) c
    have h2 : (2 : ℝ) ^ multiKeyGuessRounds e (fun j => keyOracle (ks j)) c ≤ (2 : ℝ) ^ r :=
      pow_le_pow_right₀ (by norm_num) hrounds
    have h3 : (2 : ℝ) ^ r ≤ 2 * (2 : ℝ) ^ (shannonEntropy χ * n) := by
      have hHnn : 0 ≤ shannonEntropy χ * n :=
        mul_nonneg (Cslib.Probability.PMF.entropy_nonneg χ) (Nat.cast_nonneg n)
      rcases eq_or_lt_of_le (Nat.zero_le ⌈shannonEntropy χ * n⌉₊) with h0 | hpos
      · have hr1 : r = 1 := by simp [r, ← h0]
        rw [hr1, pow_one]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (shannonEntropy χ * n) :=
          Real.one_le_rpow (by norm_num) hHnn
        linarith
      · have hr_eq : r = ⌈shannonEntropy χ * n⌉₊ := max_eq_right hpos
        rw [hr_eq, ← Real.rpow_natCast]
        have hlt : (⌈shannonEntropy χ * n⌉₊ : ℝ) ≤ shannonEntropy χ * n + 1 :=
          (Nat.ceil_lt_add_one hHnn).le
        calc (2 : ℝ) ^ (⌈shannonEntropy χ * n⌉₊ : ℝ)
            ≤ (2 : ℝ) ^ (shannonEntropy χ * n + 1) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt
          _ = (2 : ℝ) ^ (shannonEntropy χ * n) * 2 := by
              rw [Real.rpow_add two_pos, Real.rpow_one]
          _ = 2 * (2 : ℝ) ^ (shannonEntropy χ * n) := mul_comm _ _
    linarith
  exact ⟨⟨hsol, hrounds, hcost⟩, hsupp⟩

/-- **Theorem 3.4, Part 2 (`theo:const`, `eq:largeC`, `main.tex:708`)**:
for a product distribution `D = χ^n` with finite support and `1/2 ≤ c < 1`, there exist constants
`C > 0` and `β > 0` such that for all `n ≥ 1` and `m ≥ 1`, with probability at least
`1 - exp(-β m)`, `MultiKeyGuess` solves the instance with amortized cost per key at most
`4 · 2^{H(χ)n + C √n}`. -/
theorem multiKeyGuess_large_c [Finite α] [DecidableEq α] (χ : PMF α)
    {c : ℝ} (hc0 : 1 / 2 ≤ c) (hc1 : c < 1) :
    ∃ C > 0, ∃ β > 0, ∀ {n : ℕ}, 0 < n → ∀ {m : ℕ}, 0 < m →
      ∀ (e : KeyEnum (Cslib.Probability.PMF.iid χ n)),
        1 - Real.exp (-β * m) ≤
          ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid χ n) m).toOuterMeasure
            {ks | IsMultiKeySolution ks c
                (multiKeyGuess e (fun j => keyOracle (ks j)) c) ∧
              multiKeyGuessAmortizedCost e (fun j => keyOracle (ks j)) c ≤
                4 * (2 : ℝ) ^ (shannonEntropy χ * n + C * √(n : ℝ))}).toReal := by
  obtain ⟨C₀, hC₀pos, hcore⟩ := exists_delta_coreSet_prob_ge χ
  set c' : ℝ := (c + 1) / 2
  have hcc' : c < c' := by simp only [c']; linarith
  have hε0 : 0 < 1 - c' := by simp only [c']; linarith
  have hε1 : 1 - c' < 1 := by simp only [c']; linarith [hc0]
  have hlog_pos : 0 < Real.log (1 - c')⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩)
  set C : ℝ := C₀ * √(Real.log (1 - c')⁻¹)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, 2 * (c' - c) ^ 2, by positivity, ?_⟩
  intro n hn m hm e
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set δ : ℝ := C₀ * √(Real.log (1 - c')⁻¹ / n)
  have hδn : δ * n = C * √(n : ℝ) := by
    simp only [δ, C, Real.sqrt_div hlog_pos.le]
    have hsq : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hnR.le).symm
    have hsq_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
    calc C₀ * (√(Real.log (1 - c')⁻¹) / √(n : ℝ)) * n
        = C₀ * (√(Real.log (1 - c')⁻¹) / √(n : ℝ)) * (√(n : ℝ) * √(n : ℝ)) := by rw [← hsq]
      _ = C₀ * √(Real.log (1 - c')⁻¹) * √(n : ℝ) := by field_simp
  set r : ℕ := max 1 ⌈shannonEntropy χ * n + C * √(n : ℝ)⌉₊
  have hr_ge : shannonEntropy χ * n + δ * n ≤ (r : ℝ) := by
    rw [hδn]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hmass_core : c' ≤ ((Cslib.Probability.PMF.iid χ n).toOuterMeasure
      {k | k ∈ coreSet χ n δ}).toReal := by
    have h := hcore hn hε0 hε1
    linarith
  have hmass_top : c' ≤ ((Cslib.Probability.PMF.iid χ n).toOuterMeasure
      {k | k ∈ topKeys e (2 ^ r)}).toReal :=
    hmass_core.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun k hk =>
      coreSet_subset_topKeys χ n δ e hr_ge hk)
  have htail := prob_card_topKeys_ge_of_mass_ge (Cslib.Probability.PMF.iid χ n) e hcc' hmass_top m
  have hexp_eq : -(2 * (c' - c) ^ 2) * m = -2 * (c' - c) ^ 2 * m := by ring
  rw [hexp_eq]
  refine htail.trans ?_
  refine toOuterMeasure_toReal_mono_inter_support
    (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid χ n) m) ?_
  rintro ks ⟨hcard, hsupp⟩
  have hks : ∀ j, ks j ∈ (Cslib.Probability.PMF.iid χ n).support :=
    (Cslib.Probability.PMF.mem_support_iid_iff _ ks).mp hsupp
  have hsol := multiKeyGuess_isSolution e hks hc1.le
  have hrounds : multiKeyGuessRounds e (fun j => keyOracle (ks j)) c ≤ r :=
    multiKeyGuessRounds_le_of_card_ge e hks (le_max_left 1 _) hcard
  have hcost : multiKeyGuessAmortizedCost e (fun j => keyOracle (ks j)) c ≤
      4 * (2 : ℝ) ^ (shannonEntropy χ * n + C * √(n : ℝ)) := by
    have h1 := multiKeyGuessAmortizedCost_le e hm (fun j => keyOracle (ks j)) c
    have h2 : (2 : ℝ) ^ multiKeyGuessRounds e (fun j => keyOracle (ks j)) c ≤ (2 : ℝ) ^ r :=
      pow_le_pow_right₀ (by norm_num) hrounds
    have hexp_pos : 0 < shannonEntropy χ * n + C * √(n : ℝ) := by
      have hHnn : 0 ≤ shannonEntropy χ * n :=
        mul_nonneg (Cslib.Probability.PMF.entropy_nonneg χ) (Nat.cast_nonneg n)
      have hCsq : 0 < C * √(n : ℝ) := mul_pos hC_pos (Real.sqrt_pos.mpr hnR)
      linarith
    have hr_eq : r = ⌈shannonEntropy χ * n + C * √(n : ℝ)⌉₊ :=
      max_eq_right (Nat.ceil_pos.mpr hexp_pos)
    have h3 : (2 : ℝ) ^ r ≤ 2 * (2 : ℝ) ^ (shannonEntropy χ * n + C * √(n : ℝ)) := by
      rw [hr_eq, ← Real.rpow_natCast]
      have hlt : (⌈shannonEntropy χ * n + C * √(n : ℝ)⌉₊ : ℝ) ≤
          shannonEntropy χ * n + C * √(n : ℝ) + 1 :=
        (Nat.ceil_lt_add_one hexp_pos.le).le
      calc (2 : ℝ) ^ (⌈shannonEntropy χ * n + C * √(n : ℝ)⌉₊ : ℝ)
          ≤ (2 : ℝ) ^ (shannonEntropy χ * n + C * √(n : ℝ) + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt
        _ = (2 : ℝ) ^ (shannonEntropy χ * n + C * √(n : ℝ)) * 2 := by
            rw [Real.rpow_add two_pos, Real.rpow_one]
        _ = 2 * (2 : ℝ) ^ (shannonEntropy χ * n + C * √(n : ℝ)) := mul_comm _ _
    linarith
  exact ⟨⟨hsol, hcost⟩, hsupp⟩

end Papers.arxiv_2509_06549
