module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Mellaerts, "Quantum Prime
   Factorization: A Novel Approach Based on Fermat Method", arXiv:2508.10041,
   https://arxiv.org/abs/2508.10041. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10041.Defs
public import Papers.arxiv_2508_10041.FermatClassical
public import Papers.arxiv_2508_10041.IsingQubo
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum-of-Odds QUBO Encoding of Fermat's Method (§4.1)

Formalizes Subsection 4.1 of Julien Mellaerts, *Quantum Prime Factorization: A Novel Approach
Based on Fermat Method* (`arXiv:2508.10041`, `main.tex:362-414`):

- Identity `r^2 = ∑_{i=1}^r (2i - 1)` and shifted version `r₀^2 + ∑_{j=1}^m (2(r₀ + j) - 1) =
  (r₀ + m)^2`.
- Monotonicity constraint `u_i ≥ u_{i+1}` and quadratic penalty `P (u_{i+1} - u_{i+1} u_i)`.
- Exact QUBO compilation (degree `≤ 2`, zero ancillary variables), exact algebraic expansion
  (`sumOfOdds_exact_expansion`), and exact ground-state equivalence with Fermat representations
  `N = (r₀ + k)^2 - l^2`.
- Compiling counterexamples and repairs for the literal typos in `main.tex:379, 390, 410` (logged
  in `README.md` `## Formalization Notes`).
- RSA bitlength space-complexity bounds `2^(n/2) - 1 - √N`, `2^(n/2 - 2) - 1`, and
  `5 * 2^(n/2 - 2) - √N = O(2^(n/2))` (`main.tex:408-413`).
-/

public section

namespace Papers.arxiv_2508_10041

/-! ### Sum of Odd Numbers and Shifted Squares (`main.tex:365-382`) -/

/-- The sum of the first `r` odd positive integers equals `r^2` (`main.tex:365`). -/
theorem sum_odds_range_eq_sq (r : ℕ) :
    ∑ i ∈ Finset.range r, (2 * (i + 1) - 1) = r ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    rw [h1]
    ring

/-- 1-indexed form `∑_{i=1}^r (2 i - 1) = r^2` (`main.tex:365`). -/
theorem sum_odds_Icc_eq_sq (r : ℕ) :
    ∑ i ∈ Finset.Icc 1 r, (2 * i - 1) = r ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : r + 1 ∉ Finset.Icc 1 r := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    have h1 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    rw [h1]
    ring

/-- The five worked odd-sum examples in §4.1 (`main.tex:369-373`). -/
theorem sum_odds_paper_examples :
    1 ^ 2 = 1 ∧ 2 ^ 2 = 1 + 3 ∧ 3 ^ 2 = 1 + 3 + 5 ∧
      4 ^ 2 = 1 + 3 + 5 + 7 ∧ 5 ^ 2 = 1 + 3 + 5 + 7 + 9 := by
  norm_num

/-- Shifted sum-of-odds identity (repaired `main.tex:379`): starting from `r₀^2`, adding the
consecutive odd integers `2(r₀ + 1) - 1, ..., 2(r₀ + m) - 1` produces `(r₀ + m)^2`. -/
theorem shifted_sum_odds_eq_sq (r₀ m : ℕ) :
    r₀ ^ 2 + ∑ j ∈ Finset.range m, (2 * (r₀ + j + 1) - 1) = (r₀ + m) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have h1 : 2 * (r₀ + m + 1) - 1 = 2 * (r₀ + m) + 1 := by omega
    rw [h1]
    ring

/-- Binary prefix indicator of length `k` inside `Fin m`: `1` on indices `< k` and `0` on
indices `≥ k`. -/
def prefixIndicator (m k : ℕ) : Fin m → ℝ :=
  fun i ↦ if i.1 < k then 1 else 0

/-- Evaluation of `prefixIndicator`. -/
@[simp]
theorem prefixIndicator_apply (m k : ℕ) (i : Fin m) :
    prefixIndicator m k i = if i.1 < k then 1 else 0 := by
  rfl

/-- `prefixIndicator m k` is a binary configuration. -/
theorem isBinaryConfig_prefixIndicator (m k : ℕ) : IsBinaryConfig (prefixIndicator m k) := by
  rw [isBinaryConfig_iff]
  intro i
  simp only [prefixIndicator_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `prefixIndicator m k` is prefix-monotone (`u_i ≥ u_{i+1}`). -/
theorem isPrefixMonotone_prefixIndicator (m k : ℕ) : IsPrefixMonotone (prefixIndicator m k) := by
  rw [isPrefixMonotone_iff]
  intro i hi
  simp only [prefixIndicator_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · norm_num
  · exact le_rfl

/-- Evaluating `sumOfOddsXVal r₀` on `prefixIndicator m k` (`k ≤ m`) produces `(r₀ + k)^2`. -/
theorem sumOfOddsXVal_prefixIndicator (r₀ : ℕ) {m k : ℕ} (hk : k ≤ m) :
    sumOfOddsXVal r₀ (prefixIndicator m k) = ((r₀ + k : ℕ) : ℝ) ^ 2 := by
  rw [sumOfOddsXVal_eq]
  have hsum :
      (∑ i : Fin m, (2 * ((r₀ + i.1 + 1 : ℕ) : ℝ) - 1) * prefixIndicator m k i) =
        ∑ j ∈ Finset.range k, (2 * ((r₀ + j + 1 : ℕ) : ℝ) - 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (2 * ((r₀ + j + 1 : ℕ) : ℝ) - 1)) k]
    have hfin :
        (∑ i : Fin m, (2 * ((r₀ + i.1 + 1 : ℕ) : ℝ) - 1) * prefixIndicator m k i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k),
            (2 * ((r₀ + i.1 + 1 : ℕ) : ℝ) - 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [prefixIndicator_apply]
      split_ifs <;> ring
    rw [hfin]
    refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.1 hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum]
  have hcast :
      ((r₀ ^ 2 + ∑ j ∈ Finset.range k, (2 * (r₀ + j + 1) - 1) : ℕ) : ℝ) =
        (((r₀ + k) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast shifted_sum_odds_eq_sq r₀ k
  have hterm :
      (∑ j ∈ Finset.range k, ((2 * (r₀ + j + 1) - 1 : ℕ) : ℝ)) =
        ∑ j ∈ Finset.range k, (2 * ((r₀ + j + 1 : ℕ) : ℝ) - 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hge : 1 ≤ 2 * (r₀ + j + 1) := by omega
    rw [Nat.cast_sub hge]
    push_cast
    ring
  push_cast at hcast
  rw [hterm] at hcast
  simpa using hcast

/-- Evaluating `sumOfOddsYVal` on `prefixIndicator m l` (`l ≤ m`) produces `l^2`. -/
theorem sumOfOddsYVal_prefixIndicator {m l : ℕ} (hl : l ≤ m) :
    sumOfOddsYVal (prefixIndicator m l) = (l : ℝ) ^ 2 := by
  have h := sumOfOddsXVal_prefixIndicator 0 hl
  rw [sumOfOddsXVal_eq] at h
  rw [sumOfOddsYVal_eq]
  simpa using h

/-! ### Monotonicity Constraint and Quadratic Penalty (`main.tex:393-402`) -/

/-- Nonnegativity of the quadratic monotonicity penalty `∑ P (u_{i+1} - u_{i+1} u_i)` for any
binary vector `u` and `P ≥ 0` (`main.tex:401`). -/
theorem monotonePenalty_nonneg {m : ℕ} {P : ℝ} (hP : 0 ≤ P) {u : Fin m → ℝ}
    (hu : IsBinaryConfig u) :
    0 ≤ monotonePenalty P u := by
  rw [monotonePenalty_eq]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h0 := (isBinaryConfig_iff.1 hu) ⟨i.1, by omega⟩
  have h1 := (isBinaryConfig_iff.1 hu) ⟨i.1 + 1, by omega⟩
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] <;> nlinarith

/-- For binary `u` and `P > 0`, `monotonePenalty P u = 0` iff `u` is prefix-monotone
(`u_i ≥ u_{i+1}` for all `i`; `main.tex:395, 401`). -/
theorem monotonePenalty_eq_zero_iff {m : ℕ} {P : ℝ} (hP : 0 < P) {u : Fin m → ℝ}
    (hu : IsBinaryConfig u) :
    monotonePenalty P u = 0 ↔ IsPrefixMonotone u := by
  rw [monotonePenalty_eq, isPrefixMonotone_iff]
  have hterm_nonneg : ∀ i : Fin (m - 1),
      0 ≤ P * (u ⟨i.1 + 1, by omega⟩ - u ⟨i.1 + 1, by omega⟩ * u ⟨i.1, by omega⟩) := by
    intro i
    rcases (isBinaryConfig_iff.1 hu) ⟨i.1, by omega⟩ with h0 | h0 <;>
      rcases (isBinaryConfig_iff.1 hu) ⟨i.1 + 1, by omega⟩ with h1 | h1 <;>
      rw [h0, h1] <;> nlinarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hterm_nonneg i)]
  constructor
  · intro h i hi
    have hzero := h ⟨i, by omega⟩ (Finset.mem_univ _)
    rcases (isBinaryConfig_iff.1 hu) ⟨i, Nat.lt_of_succ_lt hi⟩ with h0 | h0 <;>
      rcases (isBinaryConfig_iff.1 hu) ⟨i + 1, hi⟩ with h1 | h1 <;>
      simp only [h0, h1] at hzero ⊢ <;>
      nlinarith
  · intro h i _
    have hle := h i.1 (by omega)
    rcases (isBinaryConfig_iff.1 hu) ⟨i.1, by omega⟩ with h0 | h0 <;>
      rcases (isBinaryConfig_iff.1 hu) ⟨i.1 + 1, by omega⟩ with h1 | h1 <;>
      simp only [h0, h1] at hle ⊢ <;>
      nlinarith

private lemma prefixMonotone_zero_of_ge {m : ℕ} {u : Fin m → ℝ}
    (hu : IsBinaryConfig u) (hmono : IsPrefixMonotone u) {a : ℕ} (ha : a < m)
    (h0 : u ⟨a, ha⟩ = 0) :
    ∀ b : ℕ, (hb : b < m) → a ≤ b → u ⟨b, hb⟩ = 0 := by
  intro b hb hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simpa using h0
  | succ d ih =>
    have hprev : u ⟨a + d, by omega⟩ = 0 := ih (by omega) (by omega)
    have hle := (isPrefixMonotone_iff.1 hmono) (a + d) hb
    rw [hprev] at hle
    rcases (isBinaryConfig_iff.1 hu) ⟨a + d + 1, hb⟩ with h | h
    · exact h
    · linarith

/-- A binary vector `u : Fin m → ℝ` is prefix-monotone iff it equals `prefixIndicator m k` for
some `k ≤ m` (`main.tex:393-396`). -/
theorem isBinary_and_isPrefixMonotone_iff_indicator {m : ℕ} {u : Fin m → ℝ} :
    (IsBinaryConfig u ∧ IsPrefixMonotone u) ↔ ∃ k ≤ m, u = prefixIndicator m k := by
  classical
  constructor
  · rintro ⟨hu, hmono⟩
    let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ u i = 0)
    by_cases hS : S.Nonempty
    · let i₀ : Fin m := S.min' hS
      have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS
      have hi₀_zero : u i₀ = 0 := (Finset.mem_filter.1 hi₀_mem).2
      refine ⟨i₀.1, le_of_lt i₀.2, ?_⟩
      funext j
      simp only [prefixIndicator_apply]
      split_ifs with hlt
      · have hj_not : j ∉ S := fun hj ↦ by
          have := Finset.min'_le S j hj
          exact not_le_of_gt hlt this
        have hj_ne0 : u j ≠ 0 := by
          intro h0
          exact hj_not (Finset.mem_filter.2 ⟨Finset.mem_univ j, h0⟩)
        rcases (isBinaryConfig_iff.1 hu) j with h | h
        · exact absurd h hj_ne0
        · exact h
      · exact prefixMonotone_zero_of_ge hu hmono i₀.2 hi₀_zero j.1 j.2 (by omega)
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨m, le_rfl, ?_⟩
      funext j
      simp only [prefixIndicator_apply, j.2, ↓reduceIte]
      have hj_ne0 : u j ≠ 0 := by
        intro h0
        have : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, h0⟩
        rw [hS] at this
        exact Finset.notMem_empty j this
      rcases (isBinaryConfig_iff.1 hu) j with h | h
      · exact absurd h hj_ne0
      · exact h
  · rintro ⟨k, _, rfl⟩
    exact ⟨isBinaryConfig_prefixIndicator m k, isPrefixMonotone_prefixIndicator m k⟩

/-! ### Exact QUBO Compilation of §4.1 (`main.tex:387-405`) -/

/-- Exact algebraic expansion of `(x_lo + x' - y' - N)^2` (repairing the sign and dropped `x_lo`
in `main.tex:390`). -/
theorem sumOfOdds_exact_expansion (xlo x' y' N : ℝ) :
    (xlo + x' - y' - N) ^ 2 =
      x' ^ 2 + y' ^ 2 - 2 * x' * y' + 2 * (xlo - N) * x' - 2 * (xlo - N) * y' + (xlo - N) ^ 2 := by
  ring

/-- QUBO model encoding `monotonePenalty P u` on `m` variables. -/
@[expose, simps]
def monotonePenaltyQubo (m : ℕ) (P : ℝ) : QuboModel m where
  q := fun i ↦ if 0 < i.1 then P else 0
  Q := Matrix.of fun i j ↦ if i.1 + 1 = j.1 then -P else 0

/-- Exact energy identity: `(monotonePenaltyQubo m P).energy u = monotonePenalty P u`. -/
theorem monotonePenaltyQubo_energy (m : ℕ) (P : ℝ) (u : Fin m → ℝ) :
    (monotonePenaltyQubo m P).energy u = monotonePenalty P u := by
  rw [QuboModel.energy_eq, monotonePenalty_eq]
  simp only [monotonePenaltyQubo, Matrix.of_apply]
  have hlin :
      (∑ i : Fin m, (if 0 < i.1 then P else 0) * u i) =
        ∑ i : Fin (m - 1), P * u ⟨i.1 + 1, by omega⟩ := by
    have hflt :
        (∑ i : Fin m, (if 0 < i.1 then P else 0) * u i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < i.1), P * u i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [hflt]
    refine Finset.sum_bij (fun i hi ↦ ⟨i.1 - 1, by
        have hpos : 0 < i.1 := (Finset.mem_filter.1 hi).2
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ by
        have ha' : 0 < a.1 := (Finset.mem_filter.1 ha).2
        have hb' : 0 < b.1 := (Finset.mem_filter.1 hb).2
        have hval : a.1 - 1 = b.1 - 1 := by simpa using congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun j _ ↦ ⟨⟨j.1 + 1, by have hj := j.2; omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by simp)⟩)
      (fun a ha ↦ by
        have ha' : 0 < a.1 := (Finset.mem_filter.1 ha).2
        congr 2
        exact Fin.ext (Nat.sub_add_cancel ha').symm)
  have hquad :
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          (if i.1 + 1 = j.1 then -P else 0) * u i * u j) =
        ∑ i : Fin (m - 1), -(P * (u ⟨i.1 + 1, by omega⟩ * u ⟨i.1, by omega⟩)) := by
    have hinner : ∀ i : Fin m,
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          (if i.1 + 1 = j.1 then -P else 0) * u i * u j) =
        if h : i.1 + 1 < m then -(P * (u ⟨i.1 + 1, h⟩ * u i)) else 0 := by
      intro i
      by_cases h : i.1 + 1 < m
      · simp only [h, ↓reduceDIte]
        have hmem : (⟨i.1 + 1, h⟩ : Fin m) ∈ Finset.univ.filter (fun j : Fin m ↦ i < j) := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Fin.lt_def.2 (by dsimp; omega)⟩
        rw [Finset.sum_eq_single ⟨i.1 + 1, h⟩]
        · simp only [↓reduceIte]
          ring
        · intro j _ hjne
          have hval : i.1 + 1 ≠ j.1 := fun heq ↦ hjne (Fin.ext heq.symm)
          simp [hval]
        · intro hnot
          exact absurd hmem hnot
      · simp only [h, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hval : i.1 + 1 ≠ j.1 := by omega
        simp [hval]
    simp_rw [hinner]
    have hflt2 :
        (∑ i : Fin m, if h : i.1 + 1 < m then -(P * (u ⟨i.1 + 1, h⟩ * u i)) else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 + 1 < m),
            if h : i.1 + 1 < m then -(P * (u ⟨i.1 + 1, h⟩ * u i)) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> rfl
    rw [hflt2]
    refine Finset.sum_bij (fun i hi ↦ ⟨i.1, by
        have hlt : i.1 + 1 < m := (Finset.mem_filter.1 hi).2
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, by have hj := j.2; omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; have hj := j.2; omega⟩,
        Fin.ext rfl⟩)
      (fun a ha ↦ by
        have hlt : a.1 + 1 < m := (Finset.mem_filter.1 ha).2
        simp [hlt])
  rw [hlin, hquad, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Embed a QUBO on `Fin m_x` into the left block of `Fin (m_x + m_y)`. -/
@[expose, simps]
def QuboModel.inl {m_x : ℕ} (M : QuboModel m_x) (m_y : ℕ) : QuboModel (m_x + m_y) where
  q := fun i ↦ if h : i.1 < m_x then M.q ⟨i.1, h⟩ else 0
  Q := Matrix.of fun i j ↦
    if hi : i.1 < m_x then if hj : j.1 < m_x then M.Q ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0

/-- Embed a QUBO on `Fin m_y` into the right block of `Fin (m_x + m_y)`. -/
@[expose, simps]
def QuboModel.inr {m_y : ℕ} (M : QuboModel m_y) (m_x : ℕ) : QuboModel (m_x + m_y) where
  q := fun i ↦ if h : m_x ≤ i.1 then M.q ⟨i.1 - m_x, by omega⟩ else 0
  Q := Matrix.of fun i j ↦
    if hi : m_x ≤ i.1 then
      if hj : m_x ≤ j.1 then M.Q ⟨i.1 - m_x, by omega⟩ ⟨j.1 - m_x, by omega⟩ else 0
    else 0

/-- Evaluating `M.inl m_y` on `Fin.append u v` equals `M.energy u`. -/
theorem QuboModel.energy_inl_append {m_x m_y : ℕ} (M : QuboModel m_x)
    (u : Fin m_x → ℝ) (v : Fin m_y → ℝ) :
    (M.inl m_y).energy (Fin.append u v) = M.energy u := by
  rw [QuboModel.energy_eq, QuboModel.energy_eq]
  simp only [QuboModel.inl, Matrix.of_apply]
  have hlin :
      (∑ i : Fin (m_x + m_y), (if h : i.1 < m_x then M.q ⟨i.1, h⟩ else 0) * Fin.append u v i) =
        ∑ i : Fin m_x, M.q i * u i := by
    rw [Fin.sum_univ_add]
    have h1 :
        (∑ i : Fin m_x,
          (if h : (Fin.castAdd m_y i).1 < m_x then M.q ⟨(Fin.castAdd m_y i).1, h⟩ else 0) *
            Fin.append u v (Fin.castAdd m_y i)) = ∑ i : Fin m_x, M.q i * u i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.2]
    have h2 :
        (∑ j : Fin m_y,
          (if h : (Fin.natAdd m_x j).1 < m_x then M.q ⟨(Fin.natAdd m_x j).1, h⟩ else 0) *
            Fin.append u v (Fin.natAdd m_x j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp
    rw [h1, h2, add_zero]
  have hquad :
      (∑ i : Fin (m_x + m_y), ∑ j ∈ Finset.univ.filter (fun j : Fin (m_x + m_y) ↦ i < j),
          (if hi : i.1 < m_x then if hj : j.1 < m_x then M.Q ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0) *
            Fin.append u v i * Fin.append u v j) =
        ∑ i : Fin m_x, ∑ j ∈ Finset.univ.filter (fun j : Fin m_x ↦ i < j),
          M.Q i j * u i * u j := by
    simp_rw [Finset.sum_filter]
    rw [Fin.sum_univ_add]
    have h2 :
        (∑ i : Fin m_y, ∑ j : Fin (m_x + m_y),
          if Fin.natAdd m_x i < j then
            (if hi : (Fin.natAdd m_x i).1 < m_x then
              if hj : j.1 < m_x then M.Q ⟨(Fin.natAdd m_x i).1, hi⟩ ⟨j.1, hj⟩ else 0 else 0) *
              Fin.append u v (Fin.natAdd m_x i) * Fin.append u v j
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      simp
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_add]
    have hr :
        (∑ j : Fin m_y,
          if Fin.castAdd m_y i < Fin.natAdd m_x j then
            (if hi : (Fin.castAdd m_y i).1 < m_x then
              if hj : (Fin.natAdd m_x j).1 < m_x then
                M.Q ⟨(Fin.castAdd m_y i).1, hi⟩ ⟨(Fin.natAdd m_x j).1, hj⟩ else 0 else 0) *
              Fin.append u v (Fin.castAdd m_y i) * Fin.append u v (Fin.natAdd m_x j)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp
    rw [hr, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt : (Fin.castAdd m_y i < Fin.castAdd m_y j) ↔ i < j := by
      rw [Fin.lt_def, Fin.lt_def]
      simp
    simp only [hlt, Fin.val_castAdd, i.2, j.2, ↓reduceDIte, Fin.append_left]
  rw [hlin, hquad]

/-- Evaluating `M.inr m_x` on `Fin.append u v` equals `M.energy v`. -/
theorem QuboModel.energy_inr_append {m_x m_y : ℕ} (M : QuboModel m_y)
    (u : Fin m_x → ℝ) (v : Fin m_y → ℝ) :
    (M.inr m_x).energy (Fin.append u v) = M.energy v := by
  rw [QuboModel.energy_eq, QuboModel.energy_eq]
  simp only [QuboModel.inr, Matrix.of_apply]
  have hlin :
      (∑ i : Fin (m_x + m_y),
        (if h : m_x ≤ i.1 then M.q ⟨i.1 - m_x, by omega⟩ else 0) * Fin.append u v i) =
        ∑ j : Fin m_y, M.q j * v j := by
    rw [Fin.sum_univ_add]
    have h1 :
        (∑ i : Fin m_x,
          (if h : m_x ≤ (Fin.castAdd m_y i).1 then M.q ⟨(Fin.castAdd m_y i).1 - m_x, by omega⟩
            else 0) * Fin.append u v (Fin.castAdd m_y i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp
    have h2 :
        (∑ j : Fin m_y,
          (if h : m_x ≤ (Fin.natAdd m_x j).1 then M.q ⟨(Fin.natAdd m_x j).1 - m_x, by omega⟩
            else 0) * Fin.append u v (Fin.natAdd m_x j)) = ∑ j : Fin m_y, M.q j * v j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    rw [h1, h2, zero_add]
  have hquad :
      (∑ i : Fin (m_x + m_y), ∑ j ∈ Finset.univ.filter (fun j : Fin (m_x + m_y) ↦ i < j),
          (if hi : m_x ≤ i.1 then
            if hj : m_x ≤ j.1 then M.Q ⟨i.1 - m_x, by omega⟩ ⟨j.1 - m_x, by omega⟩ else 0
          else 0) * Fin.append u v i * Fin.append u v j) =
        ∑ i : Fin m_y, ∑ j ∈ Finset.univ.filter (fun j : Fin m_y ↦ i < j),
          M.Q i j * v i * v j := by
    simp_rw [Finset.sum_filter]
    rw [Fin.sum_univ_add]
    have h1 :
        (∑ i : Fin m_x, ∑ j : Fin (m_x + m_y),
          if Fin.castAdd m_y i < j then
            (if hi : m_x ≤ (Fin.castAdd m_y i).1 then
              if hj : m_x ≤ j.1 then
                M.Q ⟨(Fin.castAdd m_y i).1 - m_x, by omega⟩ ⟨j.1 - m_x, by omega⟩ else 0
            else 0) * Fin.append u v (Fin.castAdd m_y i) * Fin.append u v j
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      simp
    rw [h1, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_add]
    have hl :
        (∑ j : Fin m_x,
          if Fin.natAdd m_x i < Fin.castAdd m_y j then
            (if hi : m_x ≤ (Fin.natAdd m_x i).1 then
              if hj : m_x ≤ (Fin.castAdd m_y j).1 then
                M.Q ⟨(Fin.natAdd m_x i).1 - m_x, by omega⟩
                  ⟨(Fin.castAdd m_y j).1 - m_x, by omega⟩ else 0
            else 0) * Fin.append u v (Fin.natAdd m_x i) * Fin.append u v (Fin.castAdd m_y j)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp
    rw [hl, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt : (Fin.natAdd m_x i < Fin.natAdd m_x j) ↔ i < j := by
      rw [Fin.lt_def, Fin.lt_def]
      simp
    simp only [hlt, Fin.val_natAdd, Nat.add_sub_cancel_left, Fin.append_right, Nat.le_add_right,
      ↓reduceDIte]
  rw [hlin, hquad]

/-- Appending two binary configurations yields a binary configuration. -/
theorem isBinaryConfig_append {m_x m_y : ℕ} {u : Fin m_x → ℝ} {v : Fin m_y → ℝ}
    (hu : IsBinaryConfig u) (hv : IsBinaryConfig v) :
    IsBinaryConfig (Fin.append u v) := by
  rw [isBinaryConfig_iff]
  intro i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · simpa using (isBinaryConfig_iff.1 hu) a
  · simpa using (isBinaryConfig_iff.1 hv) b

/-- Linear weight vector for the sum-of-odds QUBO on `Fin (m_x + m_y)`: positive odd increments
`+(2(r₀ + i + 1) - 1)` for `x'` and negative odd increments `-(2(j + 1) - 1)` for `y'`. -/
def sumOfOddsWeights (r₀ m_x m_y : ℕ) : Fin (m_x + m_y) → ℝ :=
  Fin.append (fun i : Fin m_x ↦ 2 * ((r₀ + i.1 + 1 : ℕ) : ℝ) - 1)
    (fun j : Fin m_y ↦ -(2 * ((j.1 + 1 : ℕ) : ℝ) - 1))

/-- Explicit QUBO model of size `m_x + m_y` encoding the penalized §4.1 sum-of-odds objective
with degree `≤ 2` and zero ancillary variables (`main.tex:387-405`). -/
def sumOfOddsQubo (N r₀ m_x m_y : ℕ) (P : ℝ) : QuboModel (m_x + m_y) :=
  ((QuboModel.ofAffineSq ((r₀ : ℝ) ^ 2 - (N : ℝ)) (sumOfOddsWeights r₀ m_x m_y)).add
    ((monotonePenaltyQubo m_x P).inl m_y)).add
    ((monotonePenaltyQubo m_y P).inr m_x)

/-- Exact QUBO representation of `sumOfOddsObjective` (§4.1, `main.tex:405`): for all binary
`u, v`, `sumOfOddsObjective N r₀ P u v` equals the QUBO energy plus `(r₀^2 - N)^2`. -/
theorem sumOfOddsObjective_eq_qubo_add_const (N r₀ : ℕ) {m_x m_y : ℕ} (P : ℝ)
    {u : Fin m_x → ℝ} {v : Fin m_y → ℝ} (hu : IsBinaryConfig u) (hv : IsBinaryConfig v) :
    sumOfOddsObjective N r₀ P u v =
      (sumOfOddsQubo N r₀ m_x m_y P).energy (Fin.append u v) + ((r₀ : ℝ) ^ 2 - (N : ℝ)) ^ 2 := by
  have haff :
      ((r₀ : ℝ) ^ 2 - (N : ℝ)) +
        ∑ i : Fin (m_x + m_y), sumOfOddsWeights r₀ m_x m_y i * Fin.append u v i =
      sumOfOddsXVal r₀ u - sumOfOddsYVal v - (N : ℝ) := by
    rw [Fin.sum_univ_add, sumOfOddsXVal_eq, sumOfOddsYVal_eq]
    simp only [sumOfOddsWeights, Fin.append_left, Fin.append_right, neg_mul, Finset.sum_neg_distrib]
    ring
  rw [sumOfOddsObjective_eq, sumOfOddsQubo, QuboModel.energy_add, QuboModel.energy_add,
    QuboModel.energy_inl_append, QuboModel.energy_inr_append,
    monotonePenaltyQubo_energy, monotonePenaltyQubo_energy]
  have hsq := affineSq_eq_quboEnergy_add_const ((r₀ : ℝ) ^ 2 - (N : ℝ))
    (sumOfOddsWeights r₀ m_x m_y) (isBinaryConfig_append hu hv)
  rw [haff] at hsq
  linarith

/-! ### Ground-State Equivalence and Completeness of §4.1 (`main.tex:379-405`) -/

/-- Nonnegativity of `sumOfOddsObjective` on binary configurations with `P ≥ 0`. -/
theorem sumOfOddsObjective_nonneg (N r₀ : ℕ) {m_x m_y : ℕ} {P : ℝ} (hP : 0 ≤ P)
    {u : Fin m_x → ℝ} {v : Fin m_y → ℝ} (hu : IsBinaryConfig u) (hv : IsBinaryConfig v) :
    0 ≤ sumOfOddsObjective N r₀ P u v := by
  rw [sumOfOddsObjective_eq]
  have h1 : 0 ≤ (sumOfOddsXVal r₀ u - sumOfOddsYVal v - (N : ℝ)) ^ 2 := sq_nonneg _
  have h2 := monotonePenalty_nonneg hP hu
  have h3 := monotonePenalty_nonneg hP hv
  linarith

/-- Exact zero-energy characterization of the §4.1 sum-of-odds QUBO (`main.tex:379-405`): for
binary `u, v` and `P > 0`, `sumOfOddsObjective N r₀ P u v = 0` iff `u` and `v` are prefix
indicators of lengths `k ≤ m_x`, `l ≤ m_y` giving a Fermat representation `N = (r₀ + k)^2 - l^2`. -/
theorem sumOfOddsObjective_eq_zero_iff (N r₀ : ℕ) {m_x m_y : ℕ} {P : ℝ} (hP : 0 < P)
    {u : Fin m_x → ℝ} {v : Fin m_y → ℝ} (hu : IsBinaryConfig u) (hv : IsBinaryConfig v) :
    sumOfOddsObjective N r₀ P u v = 0 ↔
      ∃ k ≤ m_x, ∃ l ≤ m_y,
        u = prefixIndicator m_x k ∧ v = prefixIndicator m_y l ∧ IsFermatRep N (r₀ + k) l := by
  constructor
  · intro h0
    rw [sumOfOddsObjective_eq] at h0
    have hsq_nn : 0 ≤ (sumOfOddsXVal r₀ u - sumOfOddsYVal v - (N : ℝ)) ^ 2 := sq_nonneg _
    have hpu_nn : 0 ≤ monotonePenalty P u := monotonePenalty_nonneg (le_of_lt hP) hu
    have hpv_nn : 0 ≤ monotonePenalty P v := monotonePenalty_nonneg (le_of_lt hP) hv
    have hsq0 : (sumOfOddsXVal r₀ u - sumOfOddsYVal v - (N : ℝ)) ^ 2 = 0 := by linarith
    have hpu0 : monotonePenalty P u = 0 := by linarith
    have hpv0 : monotonePenalty P v = 0 := by linarith
    have hmu : IsPrefixMonotone u := (monotonePenalty_eq_zero_iff hP hu).1 hpu0
    have hmv : IsPrefixMonotone v := (monotonePenalty_eq_zero_iff hP hv).1 hpv0
    obtain ⟨k, hk, rfl⟩ := isBinary_and_isPrefixMonotone_iff_indicator.1 ⟨hu, hmu⟩
    obtain ⟨l, hl, rfl⟩ := isBinary_and_isPrefixMonotone_iff_indicator.1 ⟨hv, hmv⟩
    refine ⟨k, hk, l, hl, rfl, rfl, ?_⟩
    rw [sumOfOddsXVal_prefixIndicator r₀ hk, sumOfOddsYVal_prefixIndicator hl,
      sq_eq_zero_iff, sub_eq_zero] at hsq0
    have hleR : (l : ℝ) ^ 2 ≤ ((r₀ + k : ℕ) : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    have hle : l ≤ r₀ + k := by
      have hleN : l ^ 2 ≤ (r₀ + k) ^ 2 := by exact_mod_cast hleR
      nlinarith
    rw [isFermatRep_iff]
    refine ⟨hle, ?_⟩
    have hle2 : l ^ 2 ≤ (r₀ + k) ^ 2 := Nat.pow_le_pow_left hle 2
    have hcast : (((r₀ + k) ^ 2 - l ^ 2 : ℕ) : ℝ) = (N : ℝ) := by
      rw [Nat.cast_sub hle2]
      push_cast at hsq0 ⊢
      linarith
    exact_mod_cast hcast
  · rintro ⟨k, hk, l, hl, rfl, rfl, hrep⟩
    rw [sumOfOddsObjective_eq, sumOfOddsXVal_prefixIndicator r₀ hk,
      sumOfOddsYVal_prefixIndicator hl]
    have hpu : monotonePenalty P (prefixIndicator m_x k) = 0 :=
      (monotonePenalty_eq_zero_iff hP (isBinaryConfig_prefixIndicator m_x k)).2
        (isPrefixMonotone_prefixIndicator m_x k)
    have hpv : monotonePenalty P (prefixIndicator m_y l) = 0 :=
      (monotonePenalty_eq_zero_iff hP (isBinaryConfig_prefixIndicator m_y l)).2
        (isPrefixMonotone_prefixIndicator m_y l)
    rw [hpu, hpv, add_zero, add_zero, sq_eq_zero_iff, sub_eq_zero]
    exact hrep.real_eq

/-- Completeness of the §4.1 sum-of-odds encoding: every Fermat representation `(x, y)` with
`r₀ ≤ x ≤ r₀ + m_x` and `y ≤ m_y` yields a binary global minimum attaining objective `0`. -/
theorem sumOfOddsObjective_exists_zero_of_isFermatRep {N r₀ m_x m_y x y : ℕ} {P : ℝ} (hP : 0 < P)
    (hrep : IsFermatRep N x y) (hr₀ : r₀ ≤ x) (hx : x - r₀ ≤ m_x) (hy : y ≤ m_y) :
    ∃ u : Fin m_x → ℝ, ∃ v : Fin m_y → ℝ,
      IsBinaryConfig u ∧ IsBinaryConfig v ∧ sumOfOddsObjective N r₀ P u v = 0 := by
  refine ⟨prefixIndicator m_x (x - r₀), prefixIndicator m_y y,
    isBinaryConfig_prefixIndicator m_x (x - r₀), isBinaryConfig_prefixIndicator m_y y, ?_⟩
  rw [sumOfOddsObjective_eq_zero_iff N r₀ hP
    (isBinaryConfig_prefixIndicator _ _) (isBinaryConfig_prefixIndicator _ _)]
  refine ⟨x - r₀, hx, y, hy, rfl, rfl, ?_⟩
  rwa [Nat.add_sub_of_le hr₀]

/-! ### Case-1 Source Discrepancy Counterexamples (§4.1, `README.md` `## Formalization Notes`) -/

/-- Counterexample for `main.tex:379`: using `x_lo = ⌈√N⌉^2` (already squared) inside the odd
increments `2(x_lo + j) - 1` produces non-squares (`N = 21`: `25 + 51 = 76`; `N = 15`:
`16 + 33 + 35 = 84`). -/
theorem sumOfOdds_literal_xlo_not_square :
    let xlo21 := ceilSqrt 21 ^ 2
    let xlo15 := ceilSqrt 15 ^ 2
    xlo21 = 25 ∧ ¬ IsSquare (xlo21 + (2 * (xlo21 + 1) - 1)) ∧
      xlo15 = 16 ∧ ¬ IsSquare (xlo15 + (2 * (xlo15 + 1) - 1) + (2 * (xlo15 + 2) - 1)) := by
  have hc21 : ceilSqrt 21 = 5 := by
    have hle : ceilSqrt 21 ≤ 5 := ceilSqrt_le_iff.2 (by norm_num)
    have hgt : ¬ ceilSqrt 21 ≤ 4 := fun h ↦ by
      have := ceilSqrt_le_iff.1 h
      omega
    omega
  have hc15 : ceilSqrt 15 = 4 := by
    have hle : ceilSqrt 15 ≤ 4 := ceilSqrt_le_iff.2 (by norm_num)
    have hgt : ¬ ceilSqrt 15 ≤ 3 := fun h ↦ by
      have := ceilSqrt_le_iff.1 h
      omega
    omega
  refine ⟨by rw [hc21]; norm_num, ?_, by rw [hc15]; norm_num, ?_⟩
  · rw [hc21]
    rintro ⟨k, hk⟩
    norm_num at hk
    have : k ≤ 9 := by nlinarith
    interval_cases k <;> omega
  · rw [hc15]
    rintro ⟨k, hk⟩
    norm_num at hk
    have : k ≤ 10 := by nlinarith
    interval_cases k <;> omega

/-- Counterexample for `main.tex:379, 382`: using the minus sign `(N - δ_min^2) / (2 δ_min)` for
`x_up` gives `1 < 4 = x` at `N = 15 = 3 * 5`, `δ_min = 3`, making `x_up^2 - N = -14 < 0`. -/
theorem xup_literal_minus_sign_counterexample :
    let N := 15
    let d := 3
    let xup_lit : ℝ := ((N : ℝ) - (d : ℝ) ^ 2) / (2 * (d : ℝ))
    IsFermatRep 15 4 1 ∧ xup_lit < (4 : ℝ) ∧ xup_lit ^ 2 - (N : ℝ) < 0 := by
  refine ⟨IsFermatRep.mk (by omega) (by norm_num), ?_, ?_⟩ <;> norm_num

/-- Counterexample for `main.tex:390`: the literal expanded QUBO expression
`x'^2 + y'^2 - 2x'y' + 2x'N - 2y'N` omits `x_lo` and reverses the signs of `2x'N` and `2y'N`, so
at `N = 15, x_lo = 16` it strictly prefers the non-solution `(0, 15)` (`-225`, true objective
`196`) over the true Fermat solution `(0, 1)` (`-29`, true objective `0`). -/
theorem sumOfOdds_qubo_literal_expansion_counterexample :
    let lit : ℝ → ℝ → ℝ → ℝ := fun x' y' N ↦ x' ^ 2 + y' ^ 2 - 2 * x' * y' + 2 * x' * N - 2 * y' * N
    let obj : ℝ → ℝ → ℝ := fun x' y' ↦ (16 + x' - y' - 15) ^ 2
    obj 0 1 = 0 ∧ obj 0 15 = 196 ∧ lit 0 15 15 < lit 0 1 15 := by
  norm_num

/-- Counterexample for `main.tex:410` typo `x_max - ⌈N⌉`: for `N = 15 = 3 * 5`, `δ_min = 3`,
`x_max - N = 4 - 15 = -11 < 0`, whereas `x_max - ⌈√N⌉ = 0 ≥ 0`. -/
theorem xMax_sub_N_neg_counterexample :
    fermatXMax 15 3 - (15 : ℝ) < 0 ∧ 0 ≤ fermatXMax 15 3 - (ceilSqrt 15 : ℝ) := by
  have hc : ceilSqrt 15 = 4 := by
    have hle : ceilSqrt 15 ≤ 4 := ceilSqrt_le_iff.2 (by norm_num)
    have hgt : ¬ ceilSqrt 15 ≤ 3 := fun h ↦ by
      have := ceilSqrt_le_iff.1 h
      omega
    omega
  rw [fermatXMax_eq, hc]
  norm_num

/-! ### §4.1 Space Complexity Analysis (`main.tex:408-413`) -/

/-- Exact RSA variable-count bounds for the §4.1 sum-of-odds encoding (`main.tex:410`): for odd
factors `p, q` of bitlength `m ≥ 2` (`2^(m - 1) + 1 ≤ q ≤ p ≤ 2^m - 1`) with `N = p * q`,
`x = (p + q) / 2`, `y = (p - q) / 2`:
1. `x - ⌈√N⌉ ≤ 2^m - 1 - √N`,
2. `y ≤ 2^(m - 2) - 1`,
3. `(x - ⌈√N⌉) + y ≤ 5 * 2^(m - 2) - √N`. -/
theorem sumOfOdds_rsa_space_bounds {N p q m : ℕ} (hm : 2 ≤ m) (hN : N = p * q)
    (hp : Odd p) (hq : Odd q) (hqp : q ≤ p)
    (hq_lo : 2 ^ (m - 1) + 1 ≤ q) (hp_hi : p ≤ 2 ^ m - 1) :
    let x := (p + q) / 2
    let y := (p - q) / 2
    ((x - ceilSqrt N : ℕ) : ℝ) ≤ (2 : ℝ) ^ m - 1 - Real.sqrt (N : ℝ) ∧
      (y : ℝ) ≤ (2 : ℝ) ^ (m - 2) - 1 ∧
      ((x - ceilSqrt N + y : ℕ) : ℝ) ≤ 5 * (2 : ℝ) ^ (m - 2) - Real.sqrt (N : ℝ) := by
  intro x y
  obtain ⟨hrep, hadd, hsub⟩ := exists_isFermatRep_of_odd_mul hN hp hq hqp
  have hceil_le : ceilSqrt N ≤ x := ceilSqrt_le_of_isFermatRep hrep
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (ceilSqrt N : ℝ) := by
    rw [ceilSqrt_eq_natCeil_sqrt]
    exact Nat.le_ceil _
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hx_le_nat : x ≤ 2 ^ m - 1 := by omega
  have hx_le_R : (x : ℝ) ≤ (2 : ℝ) ^ m - 1 := by
    have : (x : ℝ) ≤ ((2 ^ m - 1 : ℕ) : ℝ) := by exact_mod_cast hx_le_nat
    rw [Nat.cast_sub h2m_pos] at this
    simpa using this
  have hbound_x : ((x - ceilSqrt N : ℕ) : ℝ) ≤ (2 : ℝ) ^ m - 1 - Real.sqrt (N : ℝ) := by
    rw [Nat.cast_sub hceil_le]
    linarith
  have hpow_rel : 2 ^ m = 4 * 2 ^ (m - 2) := by
    have : m = (m - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hpow_rel1 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    have : m - 1 = (m - 2) + 1 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hy_le_nat : y ≤ 2 ^ (m - 2) - 1 := by
    have h2m2 : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
    omega
  have hy_le_R : (y : ℝ) ≤ (2 : ℝ) ^ (m - 2) - 1 := by
    have h2m2 : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
    have : (y : ℝ) ≤ ((2 ^ (m - 2) - 1 : ℕ) : ℝ) := by exact_mod_cast hy_le_nat
    rw [Nat.cast_sub h2m2] at this
    simpa using this
  have hpow_R : (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ (m - 2) := by exact_mod_cast hpow_rel
  have hbound_tot : ((x - ceilSqrt N + y : ℕ) : ℝ) ≤ 5 * (2 : ℝ) ^ (m - 2) - Real.sqrt (N : ℝ) := by
    rw [Nat.cast_add]
    linarith
  exact ⟨hbound_x, hy_le_R, hbound_tot⟩

/-- Asymptotic space complexity of the §4.1 sum-of-odds encoding (`main.tex:410`):
`5 * 2^(n/2 - 2) = O(2^(n/2))` as `n → ∞`. -/
theorem sumOfOdds_space_isBigO :
    (fun n : ℕ ↦ 5 * (2 : ℝ) ^ ((n : ℝ) / 2 - 2)) =O[Filter.atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) / 2)) := by
  refine Asymptotics.IsBigO.of_bound (5 / 4) (Filter.Eventually.of_forall fun n ↦ ?_)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hsub : (2 : ℝ) ^ ((n : ℝ) / 2 - 2) = (2 : ℝ) ^ ((n : ℝ) / 2) / 4 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hsub, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (le_of_lt hpos)]
  linarith

/-! ### Non-Degenerate Joint Witness (§4.1) -/

/-- Non-degenerate witness for the §4.1 sum-of-odds QUBO (`N = 21 = 5^2 - 2^2`, `r₀ = 5`,
`m_x = 2`, `m_y = 3`, `P = 10`): exhibits explicit binary vectors achieving objective `0` and
verifies exact agreement with `sumOfOddsQubo`. -/
theorem sumOfOdds_witness_21 :
    let u := prefixIndicator 2 0
    let v := prefixIndicator 3 2
    IsBinaryConfig u ∧ IsBinaryConfig v ∧
      sumOfOddsObjective 21 5 10 u v = 0 ∧
      (sumOfOddsQubo 21 5 2 3 10).energy (Fin.append u v) + ((5 : ℝ) ^ 2 - (21 : ℝ)) ^ 2 = 0 := by
  intro u v
  have hu : IsBinaryConfig u := isBinaryConfig_prefixIndicator 2 0
  have hv : IsBinaryConfig v := isBinaryConfig_prefixIndicator 3 2
  have h0 : sumOfOddsObjective 21 5 10 u v = 0 := by
    rw [sumOfOddsObjective_eq_zero_iff 21 5 (by norm_num) hu hv]
    exact ⟨0, by omega, 2, by omega, rfl, rfl, IsFermatRep.mk (by omega) (by norm_num)⟩
  refine ⟨hu, hv, h0, ?_⟩
  have hq := sumOfOddsObjective_eq_qubo_add_const 21 5 10 hu hv
  push_cast at hq
  linarith

end Papers.arxiv_2508_10041
