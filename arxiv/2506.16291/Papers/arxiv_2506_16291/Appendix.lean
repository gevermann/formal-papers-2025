module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Carlos Gustavo Moreira, Zhichao
   Wang, Yiwei Zhang, "On fast Lyapunov spectra for Markov-Rényi maps", arXiv:2506.16291v1,
   https://arxiv.org/abs/2506.16291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16291.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Strong Non-Decreasing Envelopes for Scaling Functions (Appendix)

Formalization of Section 5 (Appendix) of `arXiv:2506.16291v1`, constructing for every scaling
function $\psi : \mathbb{N} \to \mathbb{R}_{>0}$ a non-decreasing envelope
$g_\psi : \mathbb{N} \to \mathbb{R}_{>0}$ with $g_\psi(n) \le \psi(n)$,
$\limsup_{n \to \infty} g_\psi(n) / \psi(n) = 1$, $g_\psi(n) / n \to \infty$, and
$g_\psi(n + 1) / g_\psi(n) \to b_\psi$.

## Main declarations

* `IsLIndex`, `IsPIndex`, `IsMaximalInfiniteLSeq`, `IsMaximalInfinitePSeq`: L-indices,
  P-indices, and maximal infinite L- and P-sequences of real sequences.
* `lemma_maximalLSeq_props`: strict monotonicity along the maximal infinite L-sequence and
  lower bounds on intermediate gaps (Lemma 5.7).
* `exists_maximalInfiniteLSeq`, `exists_maximalInfinitePSeq`,
  `exists_maximalInfinitePSeq_of_frequently_lt`: existence of maximal infinite L- and P-sequences
  (Lemma 5.8).
* `exists_common_LIndex_PIndex`: arbitrarily large indices that are simultaneously L-indices of
  `a` and P-indices of `c` when `a / c` is eventually strictly increasing (Lemma 5.9).
* `appendix_key_lemma_one`: Lemma 5.5 (Key Lemma 1) for $1 < b_\psi < \infty$.
* `appendix_key_lemma_two`: Lemma 5.6 (Key Lemma 2) for $b_\psi = 1$.
* `exists_strong_envelope_top`: strong envelope construction for $b_\psi = \infty$
  (Proposition 5.2).
* `exists_strong_envelope_finite`: strong envelope construction for $1 < b_\psi < \infty$
  (Proposition 5.3).
* `exists_strong_envelope_one`: strong envelope construction for $b_\psi = 1$
  (Proposition 5.4).
* `appendix_theorem_strong_envelope`: unified strong envelope theorem for all scaling functions
  (Theorem 5.1).

## Source correspondence

* Section 5 definitions (`MR_FMWZ.tex`, L2045–2048): `IsLIndex`, `IsPIndex`,
  `IsMaximalInfiniteLSeq`, `IsMaximalInfinitePSeq`.
* Lemma 5.7 (L2052–2095): `lemma_maximalLSeq_props`.
* Lemma 5.8 (L2098–2109): `exists_maximalInfiniteLSeq`, `exists_maximalInfinitePSeq`.
* Lemma 5.9 (L2116–2150): `exists_common_LIndex_PIndex`.
* Lemma 5.5 (Key Lemma 1, L2032–2037): `appendix_key_lemma_one`.
* Lemma 5.6 (Key Lemma 2, L2039–2044): `appendix_key_lemma_two`.
* Proposition 5.2 (L2002–2007): `exists_strong_envelope_top`.
* Proposition 5.3 (L2008–2013): `exists_strong_envelope_finite`.
* Proposition 5.4 (L2014–2023): `exists_strong_envelope_one`.
* Theorem 5.1 (L1991–2000): `appendix_theorem_strong_envelope`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16291

open Set Filter Topology
open scoped ENNReal

/-! ### L-indices, P-indices, and maximal infinite L- and P-sequences -/

/-- An index `k ≥ 1` is an L-index of `a : ℕ → ℝ` if `a k < a n` for every `n > k`. -/
def IsLIndex (a : ℕ → ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ n : ℕ, k < n → a k < a n

lemma isLIndex_def (a : ℕ → ℝ) (k : ℕ) :
    IsLIndex a k = (1 ≤ k ∧ ∀ n : ℕ, k < n → a k < a n) := rfl

@[simp]
lemma isLIndex_iff {a : ℕ → ℝ} {k : ℕ} :
    IsLIndex a k ↔ 1 ≤ k ∧ ∀ n : ℕ, k < n → a k < a n := Iff.rfl

/-- An index `k ≥ 1` is a P-index of `a : ℕ → ℝ` if `a k < a n` for every `1 ≤ n < k`. -/
def IsPIndex (a : ℕ → ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ n : ℕ, 1 ≤ n → n < k → a k < a n

lemma isPIndex_def (a : ℕ → ℝ) (k : ℕ) :
    IsPIndex a k = (1 ≤ k ∧ ∀ n : ℕ, 1 ≤ n → n < k → a k < a n) := rfl

@[simp]
lemma isPIndex_iff {a : ℕ → ℝ} {k : ℕ} :
    IsPIndex a k ↔ 1 ≤ k ∧ ∀ n : ℕ, 1 ≤ n → n < k → a k < a n := Iff.rfl

/-- `n : ℕ → ℕ` is the maximal infinite L-sequence of `a : ℕ → ℝ` if `n 0 = 0`, `n` is strictly
increasing, and `{n k | k ≥ 1}` is precisely the set of all L-indices of `a`. -/
def IsMaximalInfiniteLSeq (a : ℕ → ℝ) (n : ℕ → ℕ) : Prop :=
  n 0 = 0 ∧ StrictMono n ∧ ∀ m : ℕ, 1 ≤ m → (IsLIndex a m ↔ ∃ k : ℕ, 1 ≤ k ∧ n k = m)

lemma isMaximalInfiniteLSeq_def (a : ℕ → ℝ) (n : ℕ → ℕ) :
    IsMaximalInfiniteLSeq a n =
      (n 0 = 0 ∧ StrictMono n ∧ ∀ m : ℕ, 1 ≤ m → (IsLIndex a m ↔ ∃ k : ℕ, 1 ≤ k ∧ n k = m)) := rfl

/-- `n : ℕ → ℕ` is the maximal infinite P-sequence of `a : ℕ → ℝ` if `n 0 = 0`, `n` is strictly
increasing, and `{n k | k ≥ 1}` is precisely the set of all P-indices of `a`. -/
def IsMaximalInfinitePSeq (a : ℕ → ℝ) (n : ℕ → ℕ) : Prop :=
  n 0 = 0 ∧ StrictMono n ∧ ∀ m : ℕ, 1 ≤ m → (IsPIndex a m ↔ ∃ k : ℕ, 1 ≤ k ∧ n k = m)

lemma isMaximalInfinitePSeq_def (a : ℕ → ℝ) (n : ℕ → ℕ) :
    IsMaximalInfinitePSeq a n =
      (n 0 = 0 ∧ StrictMono n ∧ ∀ m : ℕ, 1 ≤ m → (IsPIndex a m ↔ ∃ k : ℕ, 1 ≤ k ∧ n k = m)) := rfl

lemma IsMaximalInfiniteLSeq.pos_of_pos {a : ℕ → ℝ} {n : ℕ → ℕ}
    (hn : IsMaximalInfiniteLSeq a n) {k : ℕ} (hk : 1 ≤ k) : 1 ≤ n k := by
  have hlt : n 0 < n k := hn.2.1 (by omega)
  rw [hn.1] at hlt
  omega

lemma IsMaximalInfiniteLSeq.isLIndex {a : ℕ → ℝ} {n : ℕ → ℕ}
    (hn : IsMaximalInfiniteLSeq a n) {k : ℕ} (hk : 1 ≤ k) : IsLIndex a (n k) :=
  (hn.2.2 (n k) (hn.pos_of_pos hk)).mpr ⟨k, hk, rfl⟩

lemma IsMaximalInfinitePSeq.pos_of_pos {a : ℕ → ℝ} {n : ℕ → ℕ}
    (hn : IsMaximalInfinitePSeq a n) {k : ℕ} (hk : 1 ≤ k) : 1 ≤ n k := by
  have hlt : n 0 < n k := hn.2.1 (by omega)
  rw [hn.1] at hlt
  omega

lemma IsMaximalInfinitePSeq.isPIndex {a : ℕ → ℝ} {n : ℕ → ℕ}
    (hn : IsMaximalInfinitePSeq a n) {k : ℕ} (hk : 1 ≤ k) : IsPIndex a (n k) :=
  (hn.2.2 (n k) (hn.pos_of_pos hk)).mpr ⟨k, hk, rfl⟩

/-! ### Private enumeration, prefix-minimum, and block-index helpers -/

private lemma enum_unique {P : ℕ → Prop} {n₁ n₂ : ℕ → ℕ}
    (h1 : n₁ 0 = 0 ∧ StrictMono n₁ ∧ ∀ m : ℕ, 1 ≤ m → (P m ↔ ∃ k : ℕ, 1 ≤ k ∧ n₁ k = m))
    (h2 : n₂ 0 = 0 ∧ StrictMono n₂ ∧ ∀ m : ℕ, 1 ≤ m → (P m ↔ ∃ k : ℕ, 1 ≤ k ∧ n₂ k = m)) :
    n₁ = n₂ := by
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact h1.1.trans h2.1.symm
    | succ k =>
      have hle : ∀ (u v : ℕ → ℕ),
          (u 0 = 0 ∧ StrictMono u ∧ ∀ m : ℕ, 1 ≤ m → (P m ↔ ∃ j : ℕ, 1 ≤ j ∧ u j = m)) →
          (v 0 = 0 ∧ StrictMono v ∧ ∀ m : ℕ, 1 ≤ m → (P m ↔ ∃ j : ℕ, 1 ≤ j ∧ v j = m)) →
          (∀ j ≤ k, u j = v j) → v (k + 1) ≤ u (k + 1) := by
        intro u v hu hv heq
        have hu_pos : 1 ≤ u (k + 1) := by
          have : u 0 < u (k + 1) := hu.2.1 (Nat.succ_pos k)
          omega
        have hP : P (u (k + 1)) := (hu.2.2 _ hu_pos).mpr ⟨k + 1, Nat.succ_pos k, rfl⟩
        obtain ⟨j, _, hju⟩ := (hv.2.2 _ hu_pos).mp hP
        have hjk : k + 1 ≤ j := by
          by_contra hlt
          push Not at hlt
          have h1' : u j = v j := heq j (by omega)
          have hlt' : u j < u (k + 1) := hu.2.1 (by omega)
          omega
        exact (hv.2.1.monotone hjk).trans hju.le
      exact le_antisymm
        (hle n₂ n₁ h2 h1 fun j hj ↦ (ih j (by omega)).symm)
        (hle n₁ n₂ h1 h2 fun j hj ↦ ih j (by omega))

/-- The maximal infinite L-sequence of `a` is unique when it exists. -/
lemma IsMaximalInfiniteLSeq.unique {a : ℕ → ℝ} {n₁ n₂ : ℕ → ℕ}
    (h1 : IsMaximalInfiniteLSeq a n₁) (h2 : IsMaximalInfiniteLSeq a n₂) : n₁ = n₂ :=
  enum_unique h1 h2

/-- The maximal infinite P-sequence of `a` is unique when it exists. -/
lemma IsMaximalInfinitePSeq.unique {a : ℕ → ℝ} {n₁ n₂ : ℕ → ℕ}
    (h1 : IsMaximalInfinitePSeq a n₁) (h2 : IsMaximalInfinitePSeq a n₂) : n₁ = n₂ :=
  enum_unique h1 h2

private def iterNat (base : ℕ) (step : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => base
  | k + 1 => step k (iterNat base step k)

private lemma exists_enum_of_unbounded {P : ℕ → Prop} (hinf : ∀ N : ℕ, ∃ m : ℕ, N < m ∧ P m) :
    ∃ n : ℕ → ℕ, n 0 = 0 ∧ StrictMono n ∧
      ∀ m : ℕ, 1 ≤ m → (P m ↔ ∃ k : ℕ, 1 ≤ k ∧ n k = m) := by
  classical
  let step : ℕ → ℕ := fun prev ↦ Nat.find (hinf prev)
  have hstep : ∀ prev : ℕ, prev < step prev ∧ P (step prev) := fun prev ↦
    Nat.find_spec (hinf prev)
  let f : ℕ → ℕ := iterNat 0 (fun _ prev ↦ step prev)
  have hf0 : f 0 = 0 := rfl
  have hf_succ : ∀ k : ℕ, f k < f (k + 1) ∧ P (f (k + 1)) := fun k ↦ hstep (f k)
  have hmono : StrictMono f := strictMono_nat_of_lt_succ fun k ↦ (hf_succ k).1
  refine ⟨f, hf0, hmono, fun m hm ↦ ⟨?_, ?_⟩⟩
  · intro hPm
    have hex : ∃ j : ℕ, m ≤ f j := ⟨m, hmono.id_le m⟩
    let j : ℕ := Nat.find hex
    have hj_ge : m ≤ f j := Nat.find_spec hex
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      rw [hj0, hf0] at hj_ge
      omega
    obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hfk_lt : f k < m := by
      have hnot := Nat.find_min hex (show k < j by omega)
      omega
    have hle : f (k + 1) ≤ m := Nat.find_min' (hinf (f k)) ⟨hfk_lt, hPm⟩
    rw [hk] at hj_ge
    exact ⟨k + 1, by omega, le_antisymm hle hj_ge⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact (hf_succ j).2

private noncomputable def blockIdx (seq : ℕ → ℕ) (hmono : StrictMono seq) (n : ℕ) : ℕ := by
  classical
  exact Nat.find
    (⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (hmono.id_le (n + 1))⟩ : ∃ j, n < seq j) - 1

private lemma blockIdx_spec {seq : ℕ → ℕ} (hmono : StrictMono seq) {n : ℕ} (hn : seq 0 ≤ n) :
    seq (blockIdx seq hmono n) ≤ n ∧ n < seq (blockIdx seq hmono n + 1) := by
  classical
  set hex : ∃ j, n < seq j :=
    ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (hmono.id_le (n + 1))⟩
  set j := Nat.find hex
  have hj_gt : n < seq j := Nat.find_spec hex
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0] at hj_gt
    omega
  have hsucc : blockIdx seq hmono n + 1 = j := by
    change Nat.find hex - 1 + 1 = j; omega
  have hle : seq (blockIdx seq hmono n) ≤ n := by
    have hnot := Nat.find_min hex (show blockIdx seq hmono n < j by omega)
    omega
  exact ⟨hle, hsucc.symm ▸ hj_gt⟩

private lemma blockIdx_eq_of_mem {seq : ℕ → ℕ} (hmono : StrictMono seq) {n k : ℕ}
    (hle : seq k ≤ n) (hlt : n < seq (k + 1)) : blockIdx seq hmono n = k := by
  have h0 : seq 0 ≤ n := (hmono.monotone (Nat.zero_le k)).trans hle
  obtain ⟨h1, h2⟩ := blockIdx_spec hmono h0
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt' | hgt'
  · have : seq (blockIdx seq hmono n + 1) ≤ seq k := hmono.monotone (by omega)
    omega
  · have : seq (k + 1) ≤ seq (blockIdx seq hmono n) := hmono.monotone (by omega)
    omega

private lemma blockIdx_self {seq : ℕ → ℕ} (hmono : StrictMono seq) (k : ℕ) :
    blockIdx seq hmono (seq k) = k :=
  blockIdx_eq_of_mem hmono le_rfl (hmono (Nat.lt_succ_self k))

private lemma tendsto_blockIdx {seq : ℕ → ℕ} (hmono : StrictMono seq) :
    Tendsto (blockIdx seq hmono) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨seq M, fun n hn ↦ ?_⟩
  have h0 : seq 0 ≤ n := (hmono.monotone (Nat.zero_le M)).trans hn
  have hlt : seq M < seq (blockIdx seq hmono n + 1) :=
    lt_of_le_of_lt hn (blockIdx_spec hmono h0).2
  have hlt' : M < blockIdx seq hmono n + 1 := hmono.lt_iff_lt.mp hlt
  omega

private noncomputable def prefixMin (ψ : ℕ → ℝ) (M n : ℕ) : ℝ :=
  if h : 1 ≤ n ∧ n ≤ M then
    (Finset.Icc n M).inf' (Finset.nonempty_Icc.mpr h.2) ψ
  else 0

private lemma prefixMin_self (ψ : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) :
    prefixMin ψ M M = ψ M := by
  simp [prefixMin, hM]

private lemma prefixMin_pos {ψ : ℕ → ℝ} (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) : 0 < prefixMin ψ M n := by
  simp only [prefixMin, hn1, hnM, and_self, ↓reduceDIte, Finset.lt_inf'_iff]
  intro j hj
  exact hpos j (by have := Finset.mem_Icc.mp hj; omega)

private lemma prefixMin_le (ψ : ℕ → ℝ) {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    prefixMin ψ M n ≤ ψ n := by
  simp only [prefixMin, hn1, hnM, and_self, ↓reduceDIte]
  exact Finset.inf'_le ψ (Finset.mem_Icc.mpr ⟨le_rfl, hnM⟩)

private lemma prefixMin_mono (ψ : ℕ → ℝ) {M m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (hnM : n ≤ M) :
    prefixMin ψ M m ≤ prefixMin ψ M n := by
  have hmM : m ≤ M := hmn.trans hnM
  have hn1 : 1 ≤ n := hm1.trans hmn
  simp only [prefixMin, hm1, hmM, hn1, hnM, and_self, ↓reduceDIte]
  exact Finset.inf'_mono ψ (Finset.Icc_subset_Icc_left hmn) _

private lemma mono_on_pos_of_prefixMin_and_ge {g ψ : ℕ → ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hpre : ∀ n : ℕ, n < M → g n = prefixMin ψ M n) (hat : g M = ψ M)
    (hge : ∀ n : ℕ, M ≤ n → g n ≤ g (n + 1)) :
    ∀ m n : ℕ, 1 ≤ m → m ≤ n → g m ≤ g n := by
  have hstep : ∀ n : ℕ, 1 ≤ n → g n ≤ g (n + 1) := fun n hn ↦ by
    by_cases hlt : n < M
    · rw [hpre n hlt]
      by_cases hlt1 : n + 1 < M
      · rw [hpre (n + 1) hlt1]
        exact prefixMin_mono ψ hn (Nat.le_succ n) hlt1.le
      · have heq : n + 1 = M := by omega
        rw [heq, hat, ← prefixMin_self ψ hM]
        exact prefixMin_mono ψ hn hlt.le le_rfl
    · exact hge n (not_lt.mp hlt)
  intro m n hm hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    calc g m ≤ g (m + d) := ih (Nat.le_add_right m d)
      _ ≤ g (m + d + 1) := hstep (m + d) (by omega)

private lemma limsup_ratio_eq_one {g ψ : ℕ → ℝ} (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hle : ∀ n : ℕ, 1 ≤ n → g n ≤ ψ n)
    (heq : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ g n = ψ n) :
    limsup (fun n : ℕ ↦ ((g n / ψ n : ℝ) : EReal)) atTop = 1 := by
  apply le_antisymm
  · refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hdiv : g n / ψ n ≤ 1 := (div_le_one (hpos n hn)).mpr (hle n hn)
    exact_mod_cast hdiv
  · refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hNn, hn1, hgn⟩ := heq N
    refine ⟨n, hNn, ?_⟩
    rw [hgn, div_self (hpos n hn1).ne']
    exact le_rfl

private lemma max_mul_ratio_bounds {A B u v : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hu : 0 < u) (hv : 0 < v) :
    A ≤ max (A * u) (B * v) / max u v ∧ max (A * u) (B * v) / max u v ≤ B := by
  have hmax_pos : 0 < max u v := lt_of_lt_of_le hu (le_max_left u v)
  have hB : 0 < B := hA.trans_le hAB
  constructor
  · rw [le_div_iff₀ hmax_pos]
    calc A * max u v = max (A * u) (A * v) := mul_max_of_nonneg u v hA.le
      _ ≤ max (A * u) (B * v) := max_le_max le_rfl (mul_le_mul_of_nonneg_right hAB hv.le)
  · rw [div_le_iff₀ hmax_pos]
    calc max (A * u) (B * v) ≤ max (B * u) (B * v) :=
        max_le_max (mul_le_mul_of_nonneg_right hAB hu.le) le_rfl
      _ = B * max u v := (mul_max_of_nonneg u v hB.le).symm

private lemma quad_le_one_add_pow {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ k : ℕ, ((k : ℝ) * ((k : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hbern : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := by
      simpa [add_comm] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) k
    have hstep : (1 + δ) ^ (k + 1) = (1 + δ) ^ k + δ * (1 + δ) ^ k := by ring
    push_cast
    rw [hstep]
    nlinarith

private lemma tendsto_div_nat_atTop_of_ratio_ge {g : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < g n)
    {r : ℝ} (hr : 1 < r) (hratio : ∀ᶠ n : ℕ in atTop, r ≤ g (n + 1) / g n) :
    Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) atTop atTop := by
  rw [eventually_atTop] at hratio
  obtain ⟨N₀, hN₀⟩ := hratio
  let N := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  have hstep : ∀ n : ℕ, N ≤ n → r * g n ≤ g (n + 1) := fun n hn ↦
    (le_div_iff₀ (hpos n (hN1.trans hn))).mp (hN₀ n ((le_max_left N₀ 1).trans hn))
  have hpow : ∀ k : ℕ, r ^ k * g N ≤ g (N + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc r ^ (k + 1) * g N = r * (r ^ k * g N) := by ring
        _ ≤ r * g (N + k) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ g (N + k + 1) := hstep (N + k) (Nat.le_add_right N k)
  let δ := r - 1
  have hδ : 0 < δ := sub_pos.mpr hr
  have hr_pos : 0 < r := by linarith
  let c := g N / r ^ N
  have hc : 0 < c := div_pos (hpos N hN1) (pow_pos hr_pos N)
  have hlin : Tendsto (fun n : ℕ ↦ c * (((n : ℝ) - 1) / 2 * δ ^ 2)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) * (c * (δ ^ 2 / 2))) atTop atTop :=
      h1.atTop_mul_const (by positivity)
    exact h2.congr fun n ↦ by ring
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgn_lb : c * r ^ n ≤ g n := by
    have h1 := hpow (n - N)
    rw [Nat.add_sub_of_le hn] at h1
    have hpow_eq : r ^ n = r ^ (n - N) * r ^ N := by rw [← pow_add, Nat.sub_add_cancel hn]
    have h2 : c * r ^ n = r ^ (n - N) * g N := by
      dsimp only [c]; rw [hpow_eq]; field_simp [(pow_pos hr_pos N).ne']
    linarith
  have hq : ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 ≤ r ^ n := by
    have := quad_le_one_add_pow hδ.le n
    rwa [show (1 : ℝ) + δ = r by dsimp only [δ]; ring] at this
  have hdiv : ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ r ^ n / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]; linarith
  calc c * (((n : ℝ) - 1) / 2 * δ ^ 2)
      ≤ c * (r ^ n / (n : ℝ)) := mul_le_mul_of_nonneg_left hdiv hc.le
    _ = c * r ^ n / (n : ℝ) := by ring
    _ ≤ g n / (n : ℝ) := div_le_div_of_nonneg_right hgn_lb hn_pos.le

/-! ### Equivalents for `liminf = 0` and `smallBPsi = ⊤` -/

/-- For a sequence positive on `n ≥ 1`, `liminf (c n : EReal) = 0` holds iff `c` enters `(0, ε)`
arbitrarily far out for every `ε > 0`. -/
lemma liminf_ereal_eq_zero_iff {c : ℕ → ℝ} (hc : ∀ n : ℕ, 1 ≤ n → 0 < c n) :
    liminf (fun n : ℕ ↦ ((c n : ℝ) : EReal)) atTop = 0 ↔
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N < n ∧ c n < ε := by
  constructor
  · intro hlim ε hε N
    have hlt : liminf (fun n : ℕ ↦ ((c n : ℝ) : EReal)) atTop < (ε : EReal) := by
      rw [hlim]; exact_mod_cast hε
    have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    rw [frequently_atTop] at hfreq
    obtain ⟨n, hn, hcn⟩ := hfreq (N + 1)
    exact ⟨n, by omega, by exact_mod_cast hcn⟩
  · intro hfreq
    apply le_antisymm
    · have hle_eps : ∀ ε : ℝ, 0 < ε →
          liminf (fun n : ℕ ↦ ((c n : ℝ) : EReal)) atTop ≤ (ε : EReal) := by
        intro ε hε
        refine liminf_le_of_frequently_le ?_ (by isBoundedDefault)
        rw [frequently_atTop]
        intro N
        obtain ⟨n, hNn, hcn⟩ := hfreq ε hε N
        exact ⟨n, by omega, by exact_mod_cast hcn.le⟩
      set L := liminf (fun n : ℕ ↦ ((c n : ℝ) : EReal)) atTop
      rcases eq_or_ne L ⊤ with htop | hntop
      · have h1 := hle_eps 1 one_pos
        rw [htop] at h1
        exact absurd h1 (not_le_of_gt (EReal.coe_lt_top 1))
      · rcases eq_or_ne L ⊥ with hbot | hnbot
        · rw [hbot]; exact bot_le
        · rw [← EReal.coe_toReal hntop hnbot]
          have hL0 : L.toReal ≤ 0 := by
            by_contra hpos
            push Not at hpos
            have hhalf := hle_eps (L.toReal / 2) (half_pos hpos)
            rw [← EReal.coe_toReal hntop hnbot] at hhalf
            have hhalf' : L.toReal ≤ L.toReal / 2 := by exact_mod_cast hhalf
            linarith
          exact_mod_cast hL0
    · refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact_mod_cast (hc n hn).le

/-- `smallBPsi ψ = ⊤` iff `ψ(n)^(1/n) → ∞`. -/
lemma smallBPsi_eq_top_iff {ψ : ℕ → ℝ} :
    smallBPsi ψ = ⊤ ↔ Tendsto (fun n : ℕ ↦ (ψ n) ^ ((n : ℝ)⁻¹)) atTop atTop := by
  constructor
  · intro htop
    rw [tendsto_atTop_atTop]
    intro M
    have hlt : ENNReal.ofReal (max M 1) < smallBPsi ψ := by
      rw [htop]; exact ENNReal.ofReal_lt_top
    have hev := eventually_lt_of_lt_liminf hlt (by isBoundedDefault)
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have h1 := hN n ((le_max_left N 1).trans hn)
    have h1' : max M 1 < (ψ n) ^ ((n : ℝ)⁻¹) := by
      by_contra hle
      push Not at hle
      exact not_le_of_gt h1 (ENNReal.ofReal_le_ofReal hle)
    exact (le_max_left M 1).trans h1'.le
  · intro htend
    rw [smallBPsi_def]
    refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
    have hntop : c ≠ ⊤ := hc.ne
    have hev : ∀ᶠ n : ℕ in atTop, c.toReal + 1 ≤ (ψ n) ^ ((n : ℝ)⁻¹) :=
      htend.eventually (Ici_mem_atTop (c.toReal + 1))
    have hle : ENNReal.ofReal (c.toReal + 1) ≤
        liminf (fun n : ℕ ↦ ENNReal.ofReal ((ψ n) ^ ((n : ℝ)⁻¹))) atTop := by
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [hev] with n hn
      exact ENNReal.ofReal_le_ofReal hn
    have hclt : c < ENNReal.ofReal (c.toReal + 1) :=
      calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hntop).symm
        _ < ENNReal.ofReal (c.toReal + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    exact hclt.trans_le hle

private lemma liminf_div_pow_eq_zero_of_smallBPsi_lt {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n) {R : ℝ} (hR : 0 < R)
    (hlt : smallBPsi ψ < ENNReal.ofReal R) :
    liminf (fun n : ℕ ↦ ((ψ n / R ^ n : ℝ) : EReal)) atTop = 0 := by
  have hc_pos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n / R ^ n := fun n hn ↦
    div_pos (hpos n hn) (pow_pos hR n)
  rw [liminf_ereal_eq_zero_iff hc_pos]
  have hntop : smallBPsi ψ ≠ ⊤ := ne_top_of_lt (hlt.trans ENNReal.ofReal_lt_top)
  let b := (smallBPsi ψ).toReal
  have hb_eq : ENNReal.ofReal b = smallBPsi ψ := ENNReal.ofReal_toReal hntop
  have hb_nonneg : 0 ≤ b := ENNReal.toReal_nonneg
  have hb_lt_R : b < R := (ENNReal.ofReal_lt_ofReal_iff hR).mp (hb_eq.trans_lt hlt)
  let r := (b + R) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hb_lt_r : b < r := by dsimp only [r]; linarith
  have hr_lt_R : r < R := by dsimp only [r]; linarith
  have hlt_r : smallBPsi ψ < ENNReal.ofReal r := by
    rw [← hb_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hb_lt_r
  have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_r
  rw [frequently_atTop] at hfreq
  have htend0 : Tendsto (fun n : ℕ ↦ (r / R) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr_pos.le hR.le) ((div_lt_one hR).mpr hr_lt_R)
  intro ε hε N
  have hev : ∀ᶠ n : ℕ in atTop, (r / R) ^ n < ε := htend0.eventually (Iio_mem_nhds hε)
  rw [eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  obtain ⟨n, hn, hnr⟩ := hfreq (max M (N + 1))
  have hn1 : 1 ≤ n := by omega
  have hroot_lt : (ψ n) ^ ((n : ℝ)⁻¹) < r := (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hnr
  have hroot_nonneg : 0 ≤ (ψ n) ^ ((n : ℝ)⁻¹) := Real.rpow_nonneg (hpos n hn1).le _
  have hpow_lt : ψ n < r ^ n := by
    have h1 : ((ψ n) ^ ((n : ℝ)⁻¹)) ^ n < r ^ n :=
      pow_lt_pow_left₀ hroot_lt hroot_nonneg (by omega)
    have h2 : ((ψ n) ^ ((n : ℝ)⁻¹)) ^ n = ψ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos n hn1).le,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rwa [h2] at h1
  refine ⟨n, by omega, ?_⟩
  calc ψ n / R ^ n < r ^ n / R ^ n := div_lt_div_of_pos_right hpow_lt (pow_pos hR n)
    _ = (r / R) ^ n := (div_pow r R n).symm
    _ < ε := hM n ((le_max_left M (N + 1)).trans hn)

/-! ### Lemma 5.7, Lemma 5.8, and Lemma 5.9 -/

/-- **Lemma 5.7**: Along a maximal infinite L-sequence `0 = n_0 < n_1 < n_2 < ...` of `a`,
(i) `k ↦ a (n (k + 1))` is strictly increasing, and
(ii) for every `k ≥ 1` and every `m ∈ (n (k - 1), n k)`, `a (n k) ≤ a m`. -/
theorem lemma_maximalLSeq_props {a : ℕ → ℝ} {n : ℕ → ℕ}
    (hn : IsMaximalInfiniteLSeq a n) :
    StrictMono (fun k : ℕ ↦ a (n (k + 1))) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, n (k - 1) < m → m < n k → a (n k) ≤ a m := by
  constructor
  · intro k₁ k₂ hk
    exact (hn.isLIndex (by omega)).2 (n (k₂ + 1)) (hn.2.1 (by omega))
  · intro k hk
    have haux : ∀ d : ℕ, ∀ m : ℕ, n (k - 1) < m → m < n k → n k - m ≤ d → a (n k) ≤ a m := by
      intro d
      induction d with
      | zero => intro m _ hlt hle; omega
      | succ d ih =>
        intro m hgt hlt hle
        by_contra hlt_a
        push Not at hlt_a
        have hLm : IsLIndex a m := by
          refine ⟨by omega, fun r hmr ↦ ?_⟩
          rcases lt_trichotomy r (n k) with hr_lt | rfl | hr_gt
          · exact lt_of_lt_of_le hlt_a (ih r (by omega) hr_lt (by omega))
          · exact hlt_a
          · exact lt_trans hlt_a ((hn.isLIndex hk).2 r hr_gt)
        obtain ⟨j, _, hjm⟩ := (hn.2.2 m (by omega)).mp hLm
        have hj_gt : k - 1 < j := hn.2.1.lt_iff_lt.mp (by rw [hjm]; exact hgt)
        have hj_lt : j < k := hn.2.1.lt_iff_lt.mp (by rw [hjm]; exact hlt)
        omega
    intro m hgt hlt
    exact haux (n k - m) m hgt hlt le_rfl

/-- **Lemma 5.8 (i)**: Any real sequence `a` with `a(n) → ∞` admits a maximal infinite
L-sequence. -/
theorem exists_maximalInfiniteLSeq {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    ∃ n : ℕ → ℕ, IsMaximalInfiniteLSeq a n := by
  refine exists_enum_of_unbounded fun N ↦ ?_
  have hev : ∀ᶠ r : ℕ in atTop, a (N + 1) + 1 ≤ a r :=
    ha.eventually (Ici_mem_atTop (a (N + 1) + 1))
  rw [eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  let R := max R₀ (N + 1)
  have hS : (Finset.Icc (N + 1) R).Nonempty := Finset.nonempty_Icc.mpr (le_max_right R₀ (N + 1))
  let v := (Finset.Icc (N + 1) R).inf' hS a
  obtain ⟨j₀, hj₀S, hj₀v⟩ := Finset.exists_mem_eq_inf' hS a
  let T := (Finset.Icc (N + 1) R).filter (fun j ↦ a j = v)
  have hT : T.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀S, hj₀v.symm⟩⟩
  let m := T.max' hT
  have hmT : m ∈ T := Finset.max'_mem T hT
  have hmS : m ∈ Finset.Icc (N + 1) R := (Finset.mem_filter.mp hmT).1
  have hmv : a m = v := (Finset.mem_filter.mp hmT).2
  have hm_bounds := Finset.mem_Icc.mp hmS
  refine ⟨m, by omega, by omega, fun r hmr ↦ ?_⟩
  by_cases hrR : r ≤ R
  · have hrS : r ∈ Finset.Icc (N + 1) R := Finset.mem_Icc.mpr ⟨by omega, hrR⟩
    have hv_le : v ≤ a r := Finset.inf'_le a hrS
    have hne : a r ≠ v := fun heq ↦ by
      have hrm : r ≤ m := Finset.le_max' T r (Finset.mem_filter.mpr ⟨hrS, heq⟩)
      omega
    rw [hmv]
    exact lt_of_le_of_ne hv_le hne.symm
  · push Not at hrR
    have hv_le : v ≤ a (N + 1) :=
      Finset.inf'_le a (Finset.mem_Icc.mpr ⟨le_rfl, le_max_right R₀ (N + 1)⟩)
    have hr_ge : a (N + 1) + 1 ≤ a r := hR₀ r (by omega)
    linarith

/-- **Lemma 5.8 (ii)** (sequential form): Any positive sequence `c` entering `(0, ε)`
arbitrarily far out for every `ε > 0` admits a maximal infinite P-sequence. -/
theorem exists_maximalInfinitePSeq_of_frequently_lt {c : ℕ → ℝ}
    (hc : ∀ n : ℕ, 1 ≤ n → 0 < c n)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N < n ∧ c n < ε) :
    ∃ n : ℕ → ℕ, IsMaximalInfinitePSeq c n := by
  classical
  refine exists_enum_of_unbounded fun N ↦ ?_
  by_cases hN0 : N = 0
  · refine ⟨1, by omega, le_rfl, fun j hj1 hj2 ↦ by omega⟩
  · have hS : (Finset.Icc 1 N).Nonempty := Finset.nonempty_Icc.mpr (by omega)
    let v := (Finset.Icc 1 N).inf' hS c
    have hv : 0 < v := (Finset.lt_inf'_iff hS).mpr fun j hj ↦ hc j (Finset.mem_Icc.mp hj).1
    obtain ⟨r, hrN, hrv⟩ := hfreq v hv N
    have hex : ∃ m : ℕ, N < m ∧ c m < v := ⟨r, hrN, hrv⟩
    let m := Nat.find hex
    have hm_spec : N < m ∧ c m < v := Nat.find_spec hex
    refine ⟨m, hm_spec.1, by omega, fun j hj1 hjm ↦ ?_⟩
    by_cases hjN : j ≤ N
    · exact lt_of_lt_of_le hm_spec.2 (Finset.inf'_le c (Finset.mem_Icc.mpr ⟨hj1, hjN⟩))
    · have hnot := Nat.find_min hex hjm
      push Not at hnot
      exact lt_of_lt_of_le hm_spec.2 (hnot (by omega))

/-- **Lemma 5.8 (ii)**: Any positive sequence `c` with `liminf c(n) = 0` admits a maximal
infinite P-sequence. -/
theorem exists_maximalInfinitePSeq {c : ℕ → ℝ} (hc : ∀ n : ℕ, 1 ≤ n → 0 < c n)
    (hlim : liminf (fun n : ℕ ↦ ((c n : ℝ) : EReal)) atTop = 0) :
    ∃ n : ℕ → ℕ, IsMaximalInfinitePSeq c n :=
  exists_maximalInfinitePSeq_of_frequently_lt hc ((liminf_ereal_eq_zero_iff hc).mp hlim)

/-- **Lemma 5.9**: If `a, c` are positive on `n ≥ 1`, `a(n) → ∞`, `liminf c(n) = 0`, and
`a(n) / c(n)` is strictly increasing for `n > N₀`, then for every `N : ℕ` there exists `n' > N`
which is simultaneously an L-index of `a` and a P-index of `c`. -/
theorem exists_common_LIndex_PIndex {a c : ℕ → ℝ}
    (ha_pos : ∀ n : ℕ, 1 ≤ n → 0 < a n) (hc_pos : ∀ n : ℕ, 1 ≤ n → 0 < c n)
    (ha_top : Tendsto a atTop atTop)
    (hc_lim : liminf (fun n : ℕ ↦ ((c n : ℝ) : EReal)) atTop = 0)
    (h_ratio : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ m n : ℕ, N₀ < m → m < n → a m / c m < a n / c n)
    (N : ℕ) :
    ∃ n' : ℕ, N < n' ∧ IsLIndex a n' ∧ IsPIndex c n' := by
  classical
  obtain ⟨seq, hseq⟩ := exists_maximalInfiniteLSeq ha_top
  obtain ⟨_, hgap⟩ := lemma_maximalLSeq_props hseq
  obtain ⟨N₀, hN₀1, hratio⟩ := h_ratio
  have hc_freq := (liminf_ereal_eq_zero_iff hc_pos).mp hc_lim
  let K := N₀ + 1
  have hK1 : 1 ≤ K := by omega
  have hseqK_gt : N₀ < seq K := lt_of_lt_of_le (by omega : N₀ < K) (hseq.2.1.id_le K)
  have hgap_c : ∀ k : ℕ, K < k → ∀ m : ℕ, seq (k - 1) < m → m < seq k → c (seq k) < c m := by
    intro k hk m hm1 hm2
    have hseqk_pos : 1 ≤ seq k := hseq.pos_of_pos (by omega)
    have hm_gt_N₀ : N₀ < m :=
      lt_of_lt_of_le hseqK_gt ((hseq.2.1.monotone (by omega : K ≤ k - 1)).trans hm1.le)
    have hm1' : 1 ≤ m := by omega
    have hrat := hratio m (seq k) hm_gt_N₀ hm2
    have hale := hgap k (by omega) m hm1 hm2
    have ham := ha_pos m hm1'
    have hcm := hc_pos m hm1'
    have hck := hc_pos (seq k) hseqk_pos
    have hcross : a m * c (seq k) < a (seq k) * c m := by
      have := (div_lt_div_iff₀ hcm hck).mp hrat; linarith
    have hle2 : a (seq k) * c m ≤ a m * c m := mul_le_mul_of_nonneg_right hale hcm.le
    nlinarith
  have hsub_pos : ∀ k : ℕ, 1 ≤ k → 0 < c (seq k) := fun k hk ↦
    hc_pos (seq k) (hseq.pos_of_pos hk)
  have hsub_freq : ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ k : ℕ, M < k ∧ c (seq k) < ε := by
    intro ε hε M
    obtain ⟨m, hm_gt, hcm⟩ := hc_freq ε hε (max (seq M) (seq K))
    have hex : ∃ j : ℕ, m ≤ seq j := ⟨m, hseq.2.1.id_le m⟩
    let k := Nat.find hex
    have hk_ge : m ≤ seq k := Nat.find_spec hex
    have hk_gt_M : M < k :=
      hseq.2.1.lt_iff_lt.mp (lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hm_gt hk_ge))
    have hk_gt_K : K < k :=
      hseq.2.1.lt_iff_lt.mp (lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hm_gt hk_ge))
    have hprev_lt : seq (k - 1) < m := by
      have hnot := Nat.find_min hex (show k - 1 < k by omega); omega
    refine ⟨k, hk_gt_M, ?_⟩
    rcases eq_or_lt_of_le hk_ge with heq | hlt
    · rw [← heq]; exact hcm
    · exact (hgap_c k hk_gt_K m hprev_lt hlt).trans hcm
  obtain ⟨kSeq, hkSeq⟩ := exists_maximalInfinitePSeq_of_frequently_lt hsub_pos hsub_freq
  have hSK : (Finset.Icc 1 (seq K)).Nonempty := Finset.nonempty_Icc.mpr (hseq.pos_of_pos hK1)
  let v := (Finset.Icc 1 (seq K)).inf' hSK c
  have hv : 0 < v := (Finset.lt_inf'_iff hSK).mpr fun j hj ↦ hc_pos j (Finset.mem_Icc.mp hj).1
  let M₀ := max K N
  have hM₀1 : 1 ≤ M₀ := hK1.trans (le_max_left K N)
  have hSM : (Finset.Icc 1 M₀).Nonempty := Finset.nonempty_Icc.mpr hM₀1
  let w := min v ((Finset.Icc 1 M₀).inf' hSM (fun k ↦ c (seq k)))
  have hw : 0 < w := lt_min hv ((Finset.lt_inf'_iff hSM).mpr fun k hk ↦
    hsub_pos k (Finset.mem_Icc.mp hk).1)
  obtain ⟨k₁, _, hk₁w⟩ := hsub_freq w hw M₀
  have hex_k : ∃ k : ℕ, 1 ≤ k ∧ c (seq k) < w := ⟨k₁, by omega, hk₁w⟩
  let kStar := Nat.find hex_k
  have hkStar_spec : 1 ≤ kStar ∧ c (seq kStar) < w := Nat.find_spec hex_k
  have hkStar_gt_M₀ : M₀ < kStar := by
    by_contra hle
    have hmem : kStar ∈ Finset.Icc 1 M₀ := Finset.mem_Icc.mpr ⟨hkStar_spec.1, by omega⟩
    have h1 : w ≤ c (seq kStar) :=
      (min_le_right _ _).trans (Finset.inf'_le (fun k ↦ c (seq k)) hmem)
    linarith [hkStar_spec.2]
  have hkStar_P : IsPIndex (fun k ↦ c (seq k)) kStar := by
    refine ⟨hkStar_spec.1, fun j hj1 hjk ↦ ?_⟩
    have hnot := Nat.find_min hex_k hjk
    push Not at hnot
    exact lt_of_lt_of_le hkStar_spec.2 (hnot hj1)
  obtain ⟨m, hm1, hkm⟩ := (hkSeq.2.2 kStar hkStar_spec.1).mp hkStar_P
  refine ⟨seq (kSeq m), ?_, hseq.isLIndex (hkSeq.pos_of_pos hm1),
    hseq.pos_of_pos (hkSeq.pos_of_pos hm1), ?_⟩
  · rw [hkm]
    have hN_lt : N < kStar := lt_of_le_of_lt (le_max_right K N) hkStar_gt_M₀
    exact lt_of_lt_of_le hN_lt (hseq.2.1.id_le kStar)
  · intro j hj1 hjlt
    rw [hkm] at hjlt ⊢
    by_cases hjK : j ≤ seq K
    · have hv_le : v ≤ c j := Finset.inf'_le c (Finset.mem_Icc.mpr ⟨hj1, hjK⟩)
      exact lt_of_lt_of_le (lt_of_lt_of_le hkStar_spec.2 (min_le_left _ _)) hv_le
    · push Not at hjK
      have hex_r : ∃ r : ℕ, j ≤ seq r := ⟨j, hseq.2.1.id_le j⟩
      let r := Nat.find hex_r
      have hr_ge : j ≤ seq r := Nat.find_spec hex_r
      have hr_gt_K : K < r := hseq.2.1.lt_iff_lt.mp (lt_of_lt_of_le hjK hr_ge)
      have hr_prev : seq (r - 1) < j := by
        have hnot := Nat.find_min hex_r (show r - 1 < r by omega); omega
      have hr_le : r ≤ kStar := by
        have h1 : r - 1 < kStar := hseq.2.1.lt_iff_lt.mp (hr_prev.trans hjlt); omega
      rcases eq_or_lt_of_le hr_ge with heq | hj_lt_r
      · rw [heq] at hjlt ⊢
        exact hkStar_P.2 r (by omega) (hseq.2.1.lt_iff_lt.mp hjlt)
      · have hcr_lt : c (seq r) < c j := hgap_c r hr_gt_K j hr_prev hj_lt_r
        rcases eq_or_lt_of_le hr_le with heq | hr_lt
        · rw [heq] at hcr_lt; exact hcr_lt
        · exact (hkStar_P.2 r (by omega) hr_lt).trans hcr_lt

/-! ### Lemma 5.5 (Key Lemma 1) and Lemma 5.6 (Key Lemma 2) -/

/-- **Lemma 5.5 (Key Lemma 1)**: If `ψ` is positive on `n ≥ 1` with `smallBPsi ψ = ENNReal.ofReal b`
for `1 < b`, then for every `0 < ε < b - 1` and `N : ℕ`, there exists `n' > N` such that
`(b - ε)^(n - n') * ψ n' < ψ n` for all `n > n'` and
`(b + ε)^(n - n') * ψ n' < ψ n` for all `1 ≤ n < n'`. -/
theorem appendix_key_lemma_one {ψ : ℕ → ℝ} (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    {b : ℝ} (hb : 1 < b) (hsmall : smallBPsi ψ = ENNReal.ofReal b)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < b - 1) (N : ℕ) :
    ∃ n' : ℕ, N < n' ∧
      (∀ n : ℕ, n' < n → (b - ε) ^ (n - n') * ψ n' < ψ n) ∧
      (∀ n : ℕ, 1 ≤ n → n < n' → (b + ε) ^ ((n : ℤ) - (n' : ℤ)) * ψ n' < ψ n) := by
  have hbm_pos : 0 < b - ε := by linarith
  have hbp_pos : 0 < b + ε := by linarith
  let a : ℕ → ℝ := fun n ↦ ψ n / (b - ε) ^ n
  let c : ℕ → ℝ := fun n ↦ ψ n / (b + ε) ^ n
  have ha_pos : ∀ n : ℕ, 1 ≤ n → 0 < a n := fun n hn ↦
    div_pos (hpos n hn) (pow_pos hbm_pos n)
  have hc_pos : ∀ n : ℕ, 1 ≤ n → 0 < c n := fun n hn ↦
    div_pos (hpos n hn) (pow_pos hbp_pos n)
  have ha_top : Tendsto a atTop atTop := by
    let r₁ := b - ε / 2
    have hr₁_gt : b - ε < r₁ := by dsimp only [r₁]; linarith
    have hr₁_lt : r₁ < b := by dsimp only [r₁]; linarith
    have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; linarith
    have hlt_b : ENNReal.ofReal r₁ < smallBPsi ψ := by
      rw [hsmall]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hr₁_lt
    have hev := eventually_lt_of_lt_liminf hlt_b (by isBoundedDefault)
    have hpow_top : Tendsto (fun n : ℕ ↦ (r₁ / (b - ε)) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hbm_pos).mpr hr₁_gt)
    refine tendsto_atTop_mono' atTop ?_ hpow_top
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hroot_gt : r₁ < (ψ n) ^ ((n : ℝ)⁻¹) := by
      by_contra hle; push Not at hle
      exact not_le_of_gt hn (ENNReal.ofReal_le_ofReal hle)
    have hpow_le : r₁ ^ n ≤ ψ n := by
      have h1 : r₁ ^ n ≤ ((ψ n) ^ ((n : ℝ)⁻¹)) ^ n := pow_le_pow_left₀ hr₁_pos.le hroot_gt.le n
      have h2 : ((ψ n) ^ ((n : ℝ)⁻¹)) ^ n = ψ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos n hn1).le,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
      rwa [h2] at h1
    calc (r₁ / (b - ε)) ^ n = r₁ ^ n / (b - ε) ^ n := div_pow r₁ (b - ε) n
      _ ≤ ψ n / (b - ε) ^ n := div_le_div_of_nonneg_right hpow_le (pow_pos hbm_pos n).le
  have hc_lim : liminf (fun n : ℕ ↦ ((c n : ℝ) : EReal)) atTop = 0 :=
    liminf_div_pow_eq_zero_of_smallBPsi_lt hpos hbp_pos
      (by rw [hsmall]; exact (ENNReal.ofReal_lt_ofReal_iff hbp_pos).mpr (by linarith))
  have h_ratio : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ m n : ℕ, N₀ < m → m < n → a m / c m < a n / c n := by
    refine ⟨1, le_rfl, fun m n hm hmn ↦ ?_⟩
    have hrat_eq : ∀ k : ℕ, 1 ≤ k → a k / c k = ((b + ε) / (b - ε)) ^ k := fun k hk ↦ by
      dsimp only [a, c]; rw [div_pow]
      field_simp [(hpos k hk).ne', (pow_pos hbm_pos k).ne', (pow_pos hbp_pos k).ne']
    rw [hrat_eq m (by omega), hrat_eq n (by omega)]
    exact pow_lt_pow_right₀ ((one_lt_div hbm_pos).mpr (by linarith)) hmn
  obtain ⟨n', hn'N, hL, hP⟩ :=
    exists_common_LIndex_PIndex ha_pos hc_pos ha_top hc_lim h_ratio N
  refine ⟨n', hn'N, fun n hlt ↦ ?_, fun n hn1 hlt ↦ ?_⟩
  · have h2 : (b - ε) ^ n * a n' < ψ n := by
      have := (lt_div_iff₀ (pow_pos hbm_pos n)).mp (hL.2 n hlt); linarith
    have hpow_eq : (b - ε) ^ n = (b - ε) ^ (n - n') * (b - ε) ^ n' := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le]
    have h3 : (b - ε) ^ n * a n' = (b - ε) ^ (n - n') * ψ n' := by
      dsimp only [a]; rw [hpow_eq]; field_simp [(pow_pos hbm_pos n').ne']
    linarith
  · have h2 : (b + ε) ^ n * c n' < ψ n := by
      have := (lt_div_iff₀ (pow_pos hbp_pos n)).mp (hP.2 n hn1 hlt); linarith
    have h3 : (b + ε) ^ n * c n' = (b + ε) ^ ((n : ℤ) - (n' : ℤ)) * ψ n' := by
      dsimp only [c]; rw [zpow_sub₀ hbp_pos.ne', zpow_natCast, zpow_natCast]; ring
    linarith

/-- **Lemma 5.6 (Key Lemma 2)**: If `ψ` is a scaling function with `smallBPsi ψ = 1`, then for
every `ε > 0` and `N : ℕ`, there exists `n' > N` such that
`n * ψ n' < n' * ψ n` for all `n > n'` and `(1 + ε)^(n - n') * ψ n' < ψ n` for all
`1 ≤ n < n'`. -/
theorem appendix_key_lemma_two {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    (hsmall : smallBPsi ψ = 1) {ε : ℝ} (hε0 : 0 < ε) (N : ℕ) :
    ∃ n' : ℕ, N < n' ∧
      (∀ n : ℕ, n' < n → (n : ℝ) * ψ n' < (n' : ℝ) * ψ n) ∧
      (∀ n : ℕ, 1 ≤ n → n < n' → (1 + ε) ^ ((n : ℤ) - (n' : ℤ)) * ψ n' < ψ n) := by
  have h1e_pos : 0 < 1 + ε := by linarith
  let a : ℕ → ℝ := fun n ↦ ψ n / (n : ℝ)
  let c : ℕ → ℝ := fun n ↦ ψ n / (1 + ε) ^ n
  have ha_pos : ∀ n : ℕ, 1 ≤ n → 0 < a n := fun n hn ↦
    div_pos (hψ.1 n hn) (Nat.cast_pos.mpr (by omega))
  have hc_pos : ∀ n : ℕ, 1 ≤ n → 0 < c n := fun n hn ↦
    div_pos (hψ.1 n hn) (pow_pos h1e_pos n)
  have hc_lim : liminf (fun n : ℕ ↦ ((c n : ℝ) : EReal)) atTop = 0 := by
    refine liminf_div_pow_eq_zero_of_smallBPsi_lt hψ.1 h1e_pos ?_
    rw [hsmall, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff h1e_pos).mpr (by linarith)
  have h_ratio : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ m n : ℕ, N₀ < m → m < n → a m / c m < a n / c n := by
    let N₀ := max 1 (Nat.ceil (1 / ε))
    refine ⟨N₀, le_max_left _ _, ?_⟩
    have hrat_eq : ∀ k : ℕ, 1 ≤ k → a k / c k = (1 + ε) ^ k / (k : ℝ) := fun k hk ↦ by
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [a, c]
      field_simp [(hψ.1 k hk).ne', (pow_pos h1e_pos k).ne', hk0]
    have hstep : ∀ k : ℕ, N₀ < k →
        (1 + ε) ^ k / (k : ℝ) < (1 + ε) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hceil : (1 / ε : ℝ) < (k : ℝ) := by
        have h1 : (Nat.ceil (1 / ε) : ℝ) < (k : ℝ) := by
          exact_mod_cast lt_of_le_of_lt (le_max_right 1 _) hk
        exact (Nat.le_ceil (1 / ε)).trans_lt h1
      have hεk : 1 < ε * (k : ℝ) := by
        have := (div_lt_iff₀ hε0).mp hceil; linarith
      rw [div_lt_div_iff₀ hk_pos hk1_pos, pow_succ]
      have hpow_pos : 0 < (1 + ε) ^ k := pow_pos h1e_pos k
      push_cast
      nlinarith
    intro m n hm hmn
    rw [hrat_eq m (by omega), hrat_eq n (by omega)]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    induction d with
    | zero => exact hstep m hm
    | succ d ih =>
      calc (1 + ε) ^ m / (m : ℝ)
          < (1 + ε) ^ (m + d + 1) / ((m + d + 1 : ℕ) : ℝ) := ih (by omega)
        _ < (1 + ε) ^ (m + d + 1 + 1) / ((m + d + 1 + 1 : ℕ) : ℝ) := hstep (m + d + 1) (by omega)
  obtain ⟨n', hn'N, hL, hP⟩ :=
    exists_common_LIndex_PIndex ha_pos hc_pos hψ.2 hc_lim h_ratio N
  refine ⟨n', hn'N, fun n hlt ↦ ?_, fun n hn1 hlt ↦ ?_⟩
  · have hn'_pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have := (div_lt_div_iff₀ hn'_pos hn_pos).mp (hL.2 n hlt)
    linarith
  · have h2 : (1 + ε) ^ n * c n' < ψ n := by
      have := (lt_div_iff₀ (pow_pos h1e_pos n)).mp (hP.2 n hn1 hlt); linarith
    have h3 : (1 + ε) ^ n * c n' = (1 + ε) ^ ((n : ℤ) - (n' : ℤ)) * ψ n' := by
      dsimp only [c]; rw [zpow_sub₀ h1e_pos.ne', zpow_natCast, zpow_natCast]; ring
    linarith

/-! ### Propositions 5.2, 5.3, 5.4 and Theorem 5.1 -/

/-- **Proposition 5.2** ($b_\psi = \infty$): If `ψ` is positive on `n ≥ 1` and
`smallBPsi ψ = ⊤`, there exists a positive non-decreasing `g ≤ ψ` with
`limsup (g n / ψ n) = 1` and `g (n + 1) / g n → ∞`. -/
theorem exists_strong_envelope_top {ψ : ℕ → ℝ} (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (htop : smallBPsi ψ = ⊤) :
    ∃ g : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n → 0 < g n) ∧
      (∀ m n : ℕ, 1 ≤ m → m ≤ n → g m ≤ g n) ∧
      (∀ n : ℕ, 1 ≤ n → g n ≤ ψ n) ∧
      limsup (fun n : ℕ ↦ ((g n / ψ n : ℝ) : EReal)) atTop = 1 ∧
      Tendsto (fun n : ℕ ↦ g (n + 1) / g n) atTop atTop := by
  let a : ℕ → ℝ := fun n ↦ (ψ n) ^ ((n : ℝ)⁻¹)
  have ha_top : Tendsto a atTop atTop := smallBPsi_eq_top_iff.mp htop
  obtain ⟨seq, hseq⟩ := exists_maximalInfiniteLSeq ha_top
  have hmono : StrictMono seq := hseq.2.1
  have hsub_top : Tendsto (fun k : ℕ ↦ a (seq k)) atTop atTop :=
    ha_top.comp hmono.tendsto_atTop
  have hev_gt1 : ∀ᶠ k : ℕ in atTop, (1 : ℝ) < a (seq k) :=
    hsub_top.eventually (Ioi_mem_atTop 1)
  rw [eventually_atTop] at hev_gt1
  obtain ⟨K₀, hK₀⟩ := hev_gt1
  let K := max K₀ 1
  have hK1 : 1 ≤ K := le_max_right K₀ 1
  have hK_gt1 : ∀ k : ℕ, K ≤ k → 1 < a (seq k) := fun k hk ↦ hK₀ k ((le_max_left K₀ 1).trans hk)
  have ha_pow : ∀ n : ℕ, 1 ≤ n → (a n) ^ n = ψ n := fun n hn ↦ by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos n hn).le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  let g : ℕ → ℝ := fun n ↦
    if n < seq K then prefixMin ψ (seq K) n
    else (a (seq (blockIdx seq hmono n))) ^ n
  have hg_lt : ∀ n : ℕ, n < seq K → g n = prefixMin ψ (seq K) n := fun n hn ↦ by
    simp only [g, hn, ↓reduceIte]
  have hg_ge : ∀ n : ℕ, seq K ≤ n → g n = (a (seq (blockIdx seq hmono n))) ^ n := fun n hn ↦ by
    simp only [g, not_lt.mpr hn, ↓reduceIte]
  have hidx_ge_K : ∀ n : ℕ, seq K ≤ n → K ≤ blockIdx seq hmono n := fun n hn ↦ by
    have h0 : seq 0 ≤ n := by rw [hseq.1]; exact Nat.zero_le n
    have hlt : seq K < seq (blockIdx seq hmono n + 1) :=
      lt_of_le_of_lt hn (blockIdx_spec hmono h0).2
    have := hmono.lt_iff_lt.mp hlt
    omega
  have hg_at_seq : ∀ k : ℕ, K ≤ k → g (seq k) = ψ (seq k) := fun k hk ↦ by
    rw [hg_ge (seq k) (hmono.monotone hk), blockIdx_self hmono k,
      ha_pow (seq k) (hseq.pos_of_pos (by omega))]
  have hg_pos : ∀ n : ℕ, 1 ≤ n → 0 < g n := fun n hn ↦ by
    by_cases hlt : n < seq K
    · rw [hg_lt n hlt]; exact prefixMin_pos hpos hn hlt.le
    · push Not at hlt
      rw [hg_ge n hlt]
      exact pow_pos (lt_trans zero_lt_one (hK_gt1 _ (hidx_ge_K n hlt))) n
  have hg_le_ψ : ∀ n : ℕ, 1 ≤ n → g n ≤ ψ n := fun n hn ↦ by
    by_cases hlt : n < seq K
    · rw [hg_lt n hlt]; exact prefixMin_le ψ hn hlt.le
    · push Not at hlt
      rw [hg_ge n hlt]
      set k := blockIdx seq hmono n
      have hkK : K ≤ k := hidx_ge_K n hlt
      have h0 : seq 0 ≤ n := by rw [hseq.1]; exact Nat.zero_le n
      have hspec : seq k ≤ n ∧ n < seq (k + 1) := blockIdx_spec hmono h0
      have hale : a (seq k) ≤ a n := by
        rcases eq_or_lt_of_le hspec.1 with heq | hlt'
        · rw [heq]
        · exact ((hseq.isLIndex (by omega)).2 n hlt').le
      calc (a (seq k)) ^ n ≤ (a n) ^ n :=
            pow_le_pow_left₀ (lt_trans zero_lt_one (hK_gt1 k hkK)).le hale n
        _ = ψ n := ha_pow n hn
  have hratio_lb : ∀ n : ℕ, seq K ≤ n → a (seq (blockIdx seq hmono n)) ≤ g (n + 1) / g n := by
    intro n hn
    set k := blockIdx seq hmono n
    have hkK : K ≤ k := hidx_ge_K n hn
    have h0 : seq 0 ≤ n := by rw [hseq.1]; exact Nat.zero_le n
    have hspec : seq k ≤ n ∧ n < seq (k + 1) := blockIdx_spec hmono h0
    have hak_pos : 0 < a (seq k) := lt_trans zero_lt_one (hK_gt1 k hkK)
    rw [hg_ge n hn, hg_ge (n + 1) (by omega)]
    by_cases hnext : n + 1 < seq (k + 1)
    · have hidx1 : blockIdx seq hmono (n + 1) = k :=
        blockIdx_eq_of_mem hmono (hspec.1.trans (Nat.le_succ n)) hnext
      rw [hidx1, pow_succ, mul_div_cancel_left₀ _ (pow_pos hak_pos n).ne']
    · have hne : n + 1 = seq (k + 1) := by omega
      have hidx1 : blockIdx seq hmono (n + 1) = k + 1 := by
        rw [hne]; exact blockIdx_self hmono (k + 1)
      rw [hidx1]
      have hlt_a : a (seq k) < a (seq (k + 1)) :=
        (hseq.isLIndex (by omega)).2 (seq (k + 1)) (hmono (Nat.lt_succ_self k))
      have hpow_le : (a (seq k)) ^ n ≤ (a (seq (k + 1))) ^ n :=
        pow_le_pow_left₀ hak_pos.le hlt_a.le n
      rw [le_div_iff₀ (pow_pos hak_pos n), pow_succ']
      exact mul_le_mul hlt_a.le hpow_le (pow_pos hak_pos n).le (hak_pos.trans hlt_a).le
  have hg_mono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → g m ≤ g n :=
    mono_on_pos_of_prefixMin_and_ge (hseq.pos_of_pos hK1) hg_lt (hg_at_seq K le_rfl) fun n hn ↦ by
      have hn1 : 1 ≤ n := (hseq.pos_of_pos hK1).trans hn
      have h1 : 1 < g (n + 1) / g n :=
        lt_of_lt_of_le (hK_gt1 _ (hidx_ge_K n hn)) (hratio_lb n hn)
      have := (one_lt_div (hg_pos n hn1)).mp h1
      linarith
  refine ⟨g, hg_pos, hg_mono, hg_le_ψ, ?_, ?_⟩
  · refine limsup_ratio_eq_one hpos hg_le_ψ fun N ↦ ?_
    let k := max K N
    exact ⟨seq k, (le_max_right K N).trans (hmono.id_le k),
      hseq.pos_of_pos (hK1.trans (le_max_left K N)), hg_at_seq k (le_max_left K N)⟩
  · refine tendsto_atTop_mono' atTop ?_ (hsub_top.comp (tendsto_blockIdx hmono))
    filter_upwards [eventually_ge_atTop (seq K)] with n hn
    exact hratio_lb n hn

/-- **Proposition 5.3** ($1 < b_\psi < \infty$): If `ψ` is positive on `n ≥ 1` and
`smallBPsi ψ = ENNReal.ofReal b` with `1 < b`, there exists a positive non-decreasing `g ≤ ψ` with
`limsup (g n / ψ n) = 1` and `g (n + 1) / g n → b`. -/
theorem exists_strong_envelope_finite {ψ : ℕ → ℝ} (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    {b : ℝ} (hb : 1 < b) (hsmall : smallBPsi ψ = ENNReal.ofReal b) :
    ∃ g : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n → 0 < g n) ∧
      (∀ m n : ℕ, 1 ≤ m → m ≤ n → g m ≤ g n) ∧
      (∀ n : ℕ, 1 ≤ n → g n ≤ ψ n) ∧
      limsup (fun n : ℕ ↦ ((g n / ψ n : ℝ) : EReal)) atTop = 1 ∧
      Tendsto (fun n : ℕ ↦ g (n + 1) / g n) atTop (𝓝 b) := by
  let ε := (b - 1) / 2
  have hε0 : 0 < ε := by dsimp only [ε]; linarith
  have hε_lt : ε < b - 1 := by dsimp only [ε]; linarith
  have hεj : ∀ j : ℕ, 0 < ε / ((j + 1 : ℕ) : ℝ) ∧ ε / ((j + 1 : ℕ) : ℝ) < b - 1 := fun j ↦ by
    have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
    have hj_ge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
    exact ⟨div_pos hε0 hj_pos, (div_le_self hε0.le hj_ge1).trans_lt hε_lt⟩
  let P : ℕ → ℕ → Prop := fun j m ↦
    (∀ n : ℕ, m < n → (b - ε / ((j + 1 : ℕ) : ℝ)) ^ (n - m) * ψ m < ψ n) ∧
    (∀ n : ℕ, 1 ≤ n → n < m → (b + ε / ((j + 1 : ℕ) : ℝ)) ^ ((n : ℤ) - (m : ℤ)) * ψ m < ψ n)
  have hstep_ex : ∀ j N : ℕ, ∃ m : ℕ, N < m ∧ P j m := fun j N ↦
    appendix_key_lemma_one hpos hb hsmall (hεj j).1 (hεj j).2 N
  let seq : ℕ → ℕ := iterNat (Classical.choose (hstep_ex 0 0))
    (fun j prev ↦ Classical.choose (hstep_ex (j + 1) prev))
  have hseq0_spec : 0 < seq 0 ∧ P 0 (seq 0) := Classical.choose_spec (hstep_ex 0 0)
  have hseq_succ : ∀ j : ℕ, seq j < seq (j + 1) ∧ P (j + 1) (seq (j + 1)) := fun j ↦
    Classical.choose_spec (hstep_ex (j + 1) (seq j))
  have hmono : StrictMono seq := strictMono_nat_of_lt_succ fun j ↦ (hseq_succ j).1
  have hseq_P : ∀ j : ℕ, P j (seq j) := fun j ↦ by
    cases j with
    | zero => exact hseq0_spec.2
    | succ j => exact (hseq_succ j).2
  have hseq_pos : ∀ j : ℕ, 1 ≤ seq j := fun j ↦
    lt_of_lt_of_le hseq0_spec.1 (hmono.monotone (Nat.zero_le j))
  let f : ℕ → ℕ → ℝ := fun j n ↦ (b - ε / ((j + 1 : ℕ) : ℝ)) ^ (n - seq j) * ψ (seq j)
  let h : ℕ → ℕ → ℝ := fun j n ↦
    (b + ε / ((j + 2 : ℕ) : ℝ)) ^ ((n : ℤ) - (seq (j + 1) : ℤ)) * ψ (seq (j + 1))
  have hA_gt1 : ∀ j : ℕ, 1 < b - ε / ((j + 1 : ℕ) : ℝ) := fun j ↦ by linarith [(hεj j).2]
  have hB_gt1 : ∀ j : ℕ, 1 < b + ε / ((j + 2 : ℕ) : ℝ) := fun j ↦ by linarith [(hεj (j + 1)).1]
  have hf_self : ∀ j : ℕ, f j (seq j) = ψ (seq j) := fun j ↦ by simp [f]
  have hh_self : ∀ j : ℕ, h j (seq (j + 1)) = ψ (seq (j + 1)) := fun j ↦ by simp [h]
  have hf_pos : ∀ j n : ℕ, 0 < f j n := fun j n ↦
    mul_pos (pow_pos (lt_trans zero_lt_one (hA_gt1 j)) _) (hpos _ (hseq_pos j))
  have hh_pos : ∀ j n : ℕ, 0 < h j n := fun j n ↦
    mul_pos (zpow_pos (lt_trans zero_lt_one (hB_gt1 j)) _) (hpos _ (hseq_pos (j + 1)))
  have hf_le_ψ : ∀ j n : ℕ, seq j ≤ n → f j n ≤ ψ n := fun j n hn ↦ by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rw [hf_self j]
    · exact ((hseq_P j).1 n hlt).le
  have hh_le_ψ : ∀ j n : ℕ, seq j ≤ n → n ≤ seq (j + 1) → h j n ≤ ψ n := fun j n hn1 hn2 ↦ by
    rcases eq_or_lt_of_le hn2 with rfl | hlt
    · rw [hh_self j]
    · exact ((hseq_P (j + 1)).2 n ((hseq_pos j).trans hn1) hlt).le
  have hmax_left : ∀ j : ℕ, max (f j (seq j)) (h j (seq j)) = ψ (seq j) := fun j ↦ by
    rw [hf_self j, max_eq_left (hh_le_ψ j (seq j) le_rfl (hmono (Nat.lt_succ_self j)).le)]
  have hmax_right : ∀ j : ℕ, max (f j (seq (j + 1))) (h j (seq (j + 1))) = ψ (seq (j + 1)) :=
    fun j ↦ by
      rw [hh_self j, max_eq_right (hf_le_ψ j (seq (j + 1)) (hmono (Nat.lt_succ_self j)).le)]
  let g : ℕ → ℝ := fun n ↦
    if n < seq 0 then prefixMin ψ (seq 0) n
    else max (f (blockIdx seq hmono n) n) (h (blockIdx seq hmono n) n)
  have hg_lt : ∀ n : ℕ, n < seq 0 → g n = prefixMin ψ (seq 0) n := fun n hn ↦ by
    simp only [g, hn, ↓reduceIte]
  have hg_ge : ∀ n : ℕ, seq 0 ≤ n →
      g n = max (f (blockIdx seq hmono n) n) (h (blockIdx seq hmono n) n) := fun n hn ↦ by
    simp only [g, not_lt.mpr hn, ↓reduceIte]
  have hg_at_seq : ∀ j : ℕ, g (seq j) = ψ (seq j) := fun j ↦ by
    rw [hg_ge (seq j) (hmono.monotone (Nat.zero_le j)), blockIdx_self hmono j, hmax_left j]
  have hg_pos : ∀ n : ℕ, 1 ≤ n → 0 < g n := fun n hn ↦ by
    by_cases hlt : n < seq 0
    · rw [hg_lt n hlt]; exact prefixMin_pos hpos hn hlt.le
    · push Not at hlt
      rw [hg_ge n hlt]
      exact lt_of_lt_of_le (hf_pos _ n) (le_max_left _ _)
  have hg_le_ψ : ∀ n : ℕ, 1 ≤ n → g n ≤ ψ n := fun n hn ↦ by
    by_cases hlt : n < seq 0
    · rw [hg_lt n hlt]; exact prefixMin_le ψ hn hlt.le
    · push Not at hlt
      rw [hg_ge n hlt]
      have hspec := blockIdx_spec hmono hlt
      exact max_le (hf_le_ψ _ n hspec.1) (hh_le_ψ _ n hspec.1 hspec.2.le)
  have hratio_bounds : ∀ n : ℕ, seq 0 ≤ n →
      b - ε / ((blockIdx seq hmono n + 1 : ℕ) : ℝ) ≤ g (n + 1) / g n ∧
      g (n + 1) / g n ≤ b + ε / ((blockIdx seq hmono n + 2 : ℕ) : ℝ) := by
    intro n hn
    set j := blockIdx seq hmono n
    have hspec : seq j ≤ n ∧ n < seq (j + 1) := blockIdx_spec hmono hn
    have hg_n : g n = max (f j n) (h j n) := hg_ge n hn
    have hg_n1 : g (n + 1) = max (f j (n + 1)) (h j (n + 1)) := by
      by_cases hnext : n + 1 < seq (j + 1)
      · rw [hg_ge (n + 1) (by omega),
          blockIdx_eq_of_mem hmono (hspec.1.trans (Nat.le_succ n)) hnext]
      · have heq : n + 1 = seq (j + 1) := by omega
        rw [heq, hg_at_seq (j + 1), hmax_right j]
    have hf_step : f j (n + 1) = (b - ε / ((j + 1 : ℕ) : ℝ)) * f j n := by
      dsimp only [f]
      rw [show n + 1 - seq j = (n - seq j) + 1 by omega, pow_succ']
      ring
    have hh_step : h j (n + 1) = (b + ε / ((j + 2 : ℕ) : ℝ)) * h j n := by
      dsimp only [h]
      have hB_ne : b + ε / ((j + 2 : ℕ) : ℝ) ≠ 0 := (lt_trans zero_lt_one (hB_gt1 j)).ne'
      rw [show ((n + 1 : ℕ) : ℤ) - (seq (j + 1) : ℤ) =
        ((n : ℤ) - (seq (j + 1) : ℤ)) + 1 by omega, zpow_add_one₀ hB_ne]
      ring
    rw [hg_n, hg_n1, hf_step, hh_step]
    exact max_mul_ratio_bounds (lt_trans zero_lt_one (hA_gt1 j))
      (by linarith [(hεj j).1, (hεj (j + 1)).1]) (hf_pos j n) (hh_pos j n)
  have hg_mono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → g m ≤ g n :=
    mono_on_pos_of_prefixMin_and_ge (hseq_pos 0) hg_lt (hg_at_seq 0) fun n hn ↦ by
      have hn1 : 1 ≤ n := (hseq_pos 0).trans hn
      have h1 : 1 < g (n + 1) / g n := lt_of_lt_of_le (hA_gt1 _) (hratio_bounds n hn).1
      have := (one_lt_div (hg_pos n hn1)).mp h1
      linarith
  refine ⟨g, hg_pos, hg_mono, hg_le_ψ, ?_, ?_⟩
  · refine limsup_ratio_eq_one hpos hg_le_ψ fun N ↦
      ⟨seq N, hmono.id_le N, hseq_pos N, hg_at_seq N⟩
  · have hinv : Tendsto (fun j : ℕ ↦ ε / ((j + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := ε)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    have hinv2 : Tendsto (fun j : ℕ ↦ ε / ((j + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (hinv.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl
    have hlo : Tendsto (fun n : ℕ ↦ b - ε / ((blockIdx seq hmono n + 1 : ℕ) : ℝ)) atTop (𝓝 b) := by
      simpa using (tendsto_const_nhds (x := b)).sub (hinv.comp (tendsto_blockIdx hmono))
    have hhi : Tendsto (fun n : ℕ ↦ b + ε / ((blockIdx seq hmono n + 2 : ℕ) : ℝ)) atTop (𝓝 b) := by
      simpa using (tendsto_const_nhds (x := b)).add (hinv2.comp (tendsto_blockIdx hmono))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop (seq 0)] with n hn
      exact (hratio_bounds n hn).1
    · filter_upwards [eventually_ge_atTop (seq 0)] with n hn
      exact (hratio_bounds n hn).2

/-- **Proposition 5.4** ($b_\psi = 1$): If `ψ` is a scaling function with `smallBPsi ψ = 1`,
there exists a positive non-decreasing `g ≤ ψ` with `limsup (g n / ψ n) = 1`,
`g n / n → ∞`, and `g (n + 1) / g n → 1`. -/
theorem exists_strong_envelope_one {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    (hsmall : smallBPsi ψ = 1) :
    ∃ g : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n → 0 < g n) ∧
      (∀ m n : ℕ, 1 ≤ m → m ≤ n → g m ≤ g n) ∧
      (∀ n : ℕ, 1 ≤ n → g n ≤ ψ n) ∧
      limsup (fun n : ℕ ↦ ((g n / ψ n : ℝ) : EReal)) atTop = 1 ∧
      Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ g (n + 1) / g n) atTop (𝓝 1) := by
  let Q : ℝ → ℕ → Prop := fun ε m ↦
    (∀ n : ℕ, m < n → (n : ℝ) * ψ m < (m : ℝ) * ψ n) ∧
    (∀ n : ℕ, 1 ≤ n → n < m → (1 + ε) ^ ((n : ℤ) - (m : ℤ)) * ψ m < ψ n)
  have hstep_ex : ∀ (ε : ℝ), 0 < ε → ∀ N : ℕ, ∃ m : ℕ, N < m ∧ Q ε m :=
    fun ε hε N ↦ appendix_key_lemma_two hψ hsmall hε N
  have hinv_pos : ∀ prev : ℕ, 1 ≤ prev → (0 : ℝ) < 1 / (prev : ℝ) := fun prev hp ↦
    one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  let step : ℕ → ℕ := fun prev ↦
    if h : 1 ≤ prev then Classical.choose (hstep_ex (1 / (prev : ℝ)) (hinv_pos prev h) prev)
    else prev + 1
  let seq : ℕ → ℕ := iterNat (Classical.choose (hstep_ex 1 one_pos 0)) (fun _ prev ↦ step prev)
  have hseq0_spec : 0 < seq 0 ∧ Q 1 (seq 0) := Classical.choose_spec (hstep_ex 1 one_pos 0)
  have hseq_pos : ∀ j : ℕ, 1 ≤ seq j := by
    intro j
    induction j with
    | zero => exact hseq0_spec.1
    | succ j ih =>
      change 1 ≤ step (seq j)
      simp only [step, ih, ↓reduceDIte]
      have hsp := Classical.choose_spec (hstep_ex (1 / (seq j : ℝ)) (hinv_pos (seq j) ih) (seq j))
      omega
  have hseq_succ : ∀ j : ℕ, seq j < seq (j + 1) ∧ Q (1 / (seq j : ℝ)) (seq (j + 1)) := by
    intro j
    have h1 : 1 ≤ seq j := hseq_pos j
    change seq j < step (seq j) ∧ Q (1 / (seq j : ℝ)) (step (seq j))
    simp only [step, h1, ↓reduceDIte]
    exact Classical.choose_spec (hstep_ex (1 / (seq j : ℝ)) (hinv_pos (seq j) h1) (seq j))
  have hmono : StrictMono seq := strictMono_nat_of_lt_succ fun j ↦ (hseq_succ j).1
  have hseq_lin : ∀ j : ℕ, ∀ n : ℕ, seq j < n → (n : ℝ) * ψ (seq j) < (seq j : ℝ) * ψ n := by
    intro j
    cases j with
    | zero => exact hseq0_spec.2.1
    | succ j => exact (hseq_succ j).2.1
  let f : ℕ → ℕ → ℝ := fun j n ↦ (n : ℝ) * ψ (seq j) / (seq j : ℝ)
  let h : ℕ → ℕ → ℝ := fun j n ↦
    (1 + 1 / (seq j : ℝ)) ^ ((n : ℤ) - (seq (j + 1) : ℤ)) * ψ (seq (j + 1))
  have hseqj_pos : ∀ j : ℕ, (0 : ℝ) < (seq j : ℝ) := fun j ↦
    Nat.cast_pos.mpr (by have := hseq_pos j; omega)
  have hB_gt1 : ∀ j : ℕ, 1 < 1 + 1 / (seq j : ℝ) := fun j ↦ by
    have := one_div_pos.mpr (hseqj_pos j); linarith
  have hf_self : ∀ j : ℕ, f j (seq j) = ψ (seq j) := fun j ↦ by
    dsimp only [f]; exact mul_div_cancel_left₀ _ (hseqj_pos j).ne'
  have hh_self : ∀ j : ℕ, h j (seq (j + 1)) = ψ (seq (j + 1)) := fun j ↦ by simp [h]
  have hf_pos : ∀ j n : ℕ, 1 ≤ n → 0 < f j n := fun j n hn ↦
    div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (hψ.1 _ (hseq_pos j))) (hseqj_pos j)
  have hh_pos : ∀ j n : ℕ, 0 < h j n := fun j n ↦
    mul_pos (zpow_pos (lt_trans zero_lt_one (hB_gt1 j)) _) (hψ.1 _ (hseq_pos (j + 1)))
  have hf_le_ψ : ∀ j n : ℕ, seq j ≤ n → f j n ≤ ψ n := fun j n hn ↦ by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rw [hf_self j]
    · dsimp only [f]; rw [div_le_iff₀ (hseqj_pos j)]; linarith [hseq_lin j n hlt]
  have hh_le_ψ : ∀ j n : ℕ, seq j ≤ n → n ≤ seq (j + 1) → h j n ≤ ψ n := fun j n hn1 hn2 ↦ by
    rcases eq_or_lt_of_le hn2 with rfl | hlt
    · rw [hh_self j]
    · exact ((hseq_succ j).2.2 n ((hseq_pos j).trans hn1) hlt).le
  have hmax_left : ∀ j : ℕ, max (f j (seq j)) (h j (seq j)) = ψ (seq j) := fun j ↦ by
    rw [hf_self j, max_eq_left (hh_le_ψ j (seq j) le_rfl (hmono (Nat.lt_succ_self j)).le)]
  have hmax_right : ∀ j : ℕ, max (f j (seq (j + 1))) (h j (seq (j + 1))) = ψ (seq (j + 1)) :=
    fun j ↦ by
      rw [hh_self j, max_eq_right (hf_le_ψ j (seq (j + 1)) (hmono (Nat.lt_succ_self j)).le)]
  let g : ℕ → ℝ := fun n ↦
    if n < seq 0 then prefixMin ψ (seq 0) n
    else max (f (blockIdx seq hmono n) n) (h (blockIdx seq hmono n) n)
  have hg_lt : ∀ n : ℕ, n < seq 0 → g n = prefixMin ψ (seq 0) n := fun n hn ↦ by
    simp only [g, hn, ↓reduceIte]
  have hg_ge : ∀ n : ℕ, seq 0 ≤ n →
      g n = max (f (blockIdx seq hmono n) n) (h (blockIdx seq hmono n) n) := fun n hn ↦ by
    simp only [g, not_lt.mpr hn, ↓reduceIte]
  have hg_at_seq : ∀ j : ℕ, g (seq j) = ψ (seq j) := fun j ↦ by
    rw [hg_ge (seq j) (hmono.monotone (Nat.zero_le j)), blockIdx_self hmono j, hmax_left j]
  have hg_pos : ∀ n : ℕ, 1 ≤ n → 0 < g n := fun n hn ↦ by
    by_cases hlt : n < seq 0
    · rw [hg_lt n hlt]; exact prefixMin_pos hψ.1 hn hlt.le
    · push Not at hlt
      rw [hg_ge n hlt]
      exact lt_of_lt_of_le (hf_pos _ n hn) (le_max_left _ _)
  have hg_le_ψ : ∀ n : ℕ, 1 ≤ n → g n ≤ ψ n := fun n hn ↦ by
    by_cases hlt : n < seq 0
    · rw [hg_lt n hlt]; exact prefixMin_le ψ hn hlt.le
    · push Not at hlt
      rw [hg_ge n hlt]
      have hspec := blockIdx_spec hmono hlt
      exact max_le (hf_le_ψ _ n hspec.1) (hh_le_ψ _ n hspec.1 hspec.2.le)
  have hratio_bounds : ∀ n : ℕ, seq 0 ≤ n →
      1 + 1 / (n : ℝ) ≤ g (n + 1) / g n ∧
      g (n + 1) / g n ≤ 1 + 1 / (seq (blockIdx seq hmono n) : ℝ) := by
    intro n hn
    set j := blockIdx seq hmono n
    have hspec : seq j ≤ n ∧ n < seq (j + 1) := blockIdx_spec hmono hn
    have hn1 : 1 ≤ n := (hseq_pos j).trans hspec.1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hg_n : g n = max (f j n) (h j n) := hg_ge n hn
    have hg_n1 : g (n + 1) = max (f j (n + 1)) (h j (n + 1)) := by
      by_cases hnext : n + 1 < seq (j + 1)
      · rw [hg_ge (n + 1) (by omega),
          blockIdx_eq_of_mem hmono (hspec.1.trans (Nat.le_succ n)) hnext]
      · have heq : n + 1 = seq (j + 1) := by omega
        rw [heq, hg_at_seq (j + 1), hmax_right j]
    have hf_step : f j (n + 1) = (1 + 1 / (n : ℝ)) * f j n := by
      dsimp only [f]; push_cast; field_simp [hn_pos.ne', (hseqj_pos j).ne']
    have hh_step : h j (n + 1) = (1 + 1 / (seq j : ℝ)) * h j n := by
      dsimp only [h]
      have hB_ne : 1 + 1 / (seq j : ℝ) ≠ 0 := (lt_trans zero_lt_one (hB_gt1 j)).ne'
      rw [show ((n + 1 : ℕ) : ℤ) - (seq (j + 1) : ℤ) =
        ((n : ℤ) - (seq (j + 1) : ℤ)) + 1 by omega, zpow_add_one₀ hB_ne]
      ring
    have hAB : 1 + 1 / (n : ℝ) ≤ 1 + 1 / (seq j : ℝ) := by
      linarith [one_div_le_one_div_of_le (hseqj_pos j) (Nat.cast_le.mpr hspec.1)]
    rw [hg_n, hg_n1, hf_step, hh_step]
    exact max_mul_ratio_bounds (by positivity) hAB (hf_pos j n hn1) (hh_pos j n)
  have hg_mono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → g m ≤ g n :=
    mono_on_pos_of_prefixMin_and_ge (hseq_pos 0) hg_lt (hg_at_seq 0) fun n hn ↦ by
      have hn1 : 1 ≤ n := (hseq_pos 0).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : 1 < g (n + 1) / g n :=
        lt_of_lt_of_le (by have := one_div_pos.mpr hn_pos; linarith) (hratio_bounds n hn).1
      have := (one_lt_div (hg_pos n hn1)).mp h1
      linarith
  refine ⟨g, hg_pos, hg_mono, hg_le_ψ, ?_, ?_, ?_⟩
  · refine limsup_ratio_eq_one hψ.1 hg_le_ψ fun N ↦
      ⟨seq N, hmono.id_le N, hseq_pos N, hg_at_seq N⟩
  · have hcomp : Tendsto (fun n : ℕ ↦ ψ (seq (blockIdx seq hmono n)) /
        (seq (blockIdx seq hmono n) : ℝ)) atTop atTop :=
      (hψ.2.comp hmono.tendsto_atTop).comp (tendsto_blockIdx hmono)
    refine tendsto_atTop_mono' atTop ?_ hcomp
    filter_upwards [eventually_ge_atTop (seq 0)] with n hn
    have hspec := blockIdx_spec hmono hn
    have hn1 : 1 ≤ n := (hseq_pos (blockIdx seq hmono n)).trans hspec.1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hg_ge n hn]
    calc ψ (seq (blockIdx seq hmono n)) / (seq (blockIdx seq hmono n) : ℝ)
        = f (blockIdx seq hmono n) n / (n : ℝ) := by
          dsimp only [f]; field_simp [hn_pos.ne', (hseqj_pos (blockIdx seq hmono n)).ne']
      _ ≤ max (f (blockIdx seq hmono n) n) (h (blockIdx seq hmono n) n) / (n : ℝ) :=
          div_le_div_of_nonneg_right (le_max_left _ _) hn_pos.le
  · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (seq (blockIdx seq hmono n) : ℝ)) atTop (𝓝 1) :=
      h1.comp (hmono.tendsto_atTop.comp (tendsto_blockIdx hmono))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
    · filter_upwards [eventually_ge_atTop (seq 0)] with n hn
      exact (hratio_bounds n hn).1
    · filter_upwards [eventually_ge_atTop (seq 0)] with n hn
      exact (hratio_bounds n hn).2

/-- **Theorem 5.1**: For every scaling function `ψ : ℕ → ℝ`, there exists a positive
non-decreasing function `g : ℕ → ℝ` satisfying:
(a) `g n ≤ ψ n` for all `n ≥ 1`;
(b) `limsup_{n → ∞} g(n) / ψ(n) = 1`;
(c) `g(n) / n → ∞`;
(d) `g(n + 1) / g(n) → b_ψ` in `ℝ≥0∞`. -/
theorem appendix_theorem_strong_envelope {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    ∃ g : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n → 0 < g n) ∧
      (∀ m n : ℕ, 1 ≤ m → m ≤ n → g m ≤ g n) ∧
      (∀ n : ℕ, 1 ≤ n → g n ≤ ψ n) ∧
      limsup (fun n : ℕ ↦ ((g n / ψ n : ℝ) : EReal)) atTop = 1 ∧
      Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (g (n + 1) / g n)) atTop (𝓝 (smallBPsi ψ)) := by
  have h1le : 1 ≤ smallBPsi ψ := one_le_smallBPsi hψ
  rcases eq_or_ne (smallBPsi ψ) ⊤ with htop | hntop
  · obtain ⟨g, hg_pos, hg_mono, hg_le, hg_ls, hg_rat⟩ := exists_strong_envelope_top hψ.1 htop
    refine ⟨g, hg_pos, hg_mono, hg_le, hg_ls, ?_, ?_⟩
    · exact tendsto_div_nat_atTop_of_ratio_ge hg_pos (by norm_num : (1 : ℝ) < 2)
        (hg_rat.eventually (Ici_mem_atTop 2))
    · rw [htop, tendsto_order]
      refine ⟨fun a ha ↦ ?_, fun a ha ↦ absurd ha not_top_lt⟩
      have hantop : a ≠ ⊤ := ha.ne
      filter_upwards [hg_rat.eventually (Ioi_mem_atTop (a.toReal + 1))] with n hn
      calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal hantop).symm
        _ < ENNReal.ofReal (g (n + 1) / g n) :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := a)])).mpr
            (by linarith)
  · rcases eq_or_lt_of_le h1le with h1eq | h1lt
    · have hsmall : smallBPsi ψ = 1 := h1eq.symm
      obtain ⟨g, hg_pos, hg_mono, hg_le, hg_ls, hg_lin, hg_rat⟩ :=
        exists_strong_envelope_one hψ hsmall
      refine ⟨g, hg_pos, hg_mono, hg_le, hg_ls, hg_lin, ?_⟩
      rw [hsmall, ← ENNReal.ofReal_one]
      exact (ENNReal.continuous_ofReal.tendsto 1).comp hg_rat
    · let b := (smallBPsi ψ).toReal
      have hb_eq : smallBPsi ψ = ENNReal.ofReal b := (ENNReal.ofReal_toReal hntop).symm
      have hb_gt1 : 1 < b := by
        have h1 : ENNReal.ofReal 1 < ENNReal.ofReal b := by
          simpa [ENNReal.ofReal_one, hb_eq] using h1lt
        by_contra hle; push Not at hle
        exact not_le_of_gt h1 (ENNReal.ofReal_le_ofReal hle)
      obtain ⟨g, hg_pos, hg_mono, hg_le, hg_ls, hg_rat⟩ :=
        exists_strong_envelope_finite hψ.1 hb_gt1 hb_eq
      refine ⟨g, hg_pos, hg_mono, hg_le, hg_ls, ?_, ?_⟩
      · let r := (1 + b) / 2
        have hr1 : 1 < r := by dsimp only [r]; linarith
        have hrb : r < b := by dsimp only [r]; linarith
        exact tendsto_div_nat_atTop_of_ratio_ge hg_pos hr1
          ((hg_rat.eventually (Ioi_mem_nhds hrb)).mono fun _ hn ↦ le_of_lt hn)
      · rw [hb_eq]
        exact (ENNReal.continuous_ofReal.tendsto b).comp hg_rat

end Papers.arxiv_2506_16291
