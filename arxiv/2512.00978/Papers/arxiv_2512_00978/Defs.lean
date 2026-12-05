module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mircea Merca,
"MacMahon-type q-series", arXiv:2512.00978 (v1), https://arxiv.org/abs/2512.00978v1.
Original paper copyright (c) 2025 Mircea Merca, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.RingTheory.PowerSeries.Expand
public import Papers.arxiv_2512_00978.Inversion

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# MacMahon-Type Partition Functions, Formal Generating Series, and Analytic $q$-Series

This module formalizes the combinatorial partition functions, formal integer power series,
formal-to-analytic evaluation calculus, and analytic MacMahon-type $q$-series introduced in
Section 1 of Merca's paper.

## Main declarations (in `Papers.arxiv_2512_00978`)

* Tuple index types and finite truncations:
  `StrictlyIncPosTuple`, `WeaklyIncPosTuple`, `truncWeaklyIncFinset`, `mem_truncWeaklyIncFinset`.
* Combinatorial partition support finsets and signed divisor-partition functions:
  `aSupport`, `cSupport`, `vSupport`, `wSupport`, `vTruncSupport`, `wTruncSupport`,
  `aCoeff`, `cCoeff`, `vCoeff`, `wCoeff`, `vTruncCoeff`, `wTruncCoeff`, with boundary, vanishing,
  stabilization, nonnegativity, `natAbs` bounds, parity (`wCoeff_neg_one`, `wTruncCoeff_neg_one`),
  and examples (`vCoeff_one_three_five`, `vCoeff_neg_one_three_five`, `wCoeff_one_three_five`).
* Formal generating series in `ℤ⟦X⟧`:
  `aSeries`, `cSeries`, `vSeries`, `wSeries`, `vTruncSeries`, `wTruncSeries`,
  `divisorFactorSeries`, `one_sub_mul_X_pow_sq_mul_divisorFactorSeries`,
  `vTruncSeries_eq_sum_prod`, `wTruncSeries_eq_sum_prod`,
  `vTruncSeries_succ_right`, `wTruncSeries_succ_right`.
* Formal-to-analytic evaluation predicate and real identity theorem:
  `HasEvalAt`, `eq_of_hasEvalAt_real_Ioo`.
* Analytic MacMahon-type $q$-series on normed fields and generating-function identities:
  `macMahonA`, `macMahonC`, `macMahonV`, `macMahonW`, `macMahonVTrunc`, `macMahonWTrunc`,
  `summable_norm_macMahonA_term`, `summable_norm_macMahonC_term`, `summable_norm_macMahonV_term`,
  `summable_norm_macMahonW_term`, `tendsto_macMahonVTrunc`, `tendsto_macMahonWTrunc`,
  `hasEvalAt_vTruncSeries`, `hasEvalAt_wTruncSeries`, `hasEvalAt_vSeries`, `hasEvalAt_wSeries`,
  `hasEvalAt_aSeries`, `hasEvalAt_cSeries`, and `hasSum_*_mul_pow` / `tsum_*_mul_pow` corollaries.

## Source correspondence

* Abstract (`elsarticle-template-num-names_1.tex`, lines 123–134): factored-numerator forms of
  $V_k(q)$ and $W_k(q)$ (`macMahonV_one_eq`, `macMahonW_one_eq`).
* Section 1 (`elsarticle-template-num-names_1.tex`, lines 198–262): MacMahon's partition functions
  $a_k^\pm(n), c_k^\pm(n)$ and generating series $A_k^\pm(q), C_k^\pm(q)$, the weakly increasing
  partition functions $v_k^\pm(n), w_k^\pm(n)$ and generating series $V_k^\pm(q), W_k^\pm(q)$,
  worked examples $v_3^+(5) = 27$, $v_3^-(5) = 19$, $w_3^+(5) = 22$, and parity identity
  $w_k^-(n) = (-1)^{n+k} w_k^+(n)$.
* Section 1, Definition 1 (`elsarticle-template-num-names_1.tex`, lines 266–286): truncated
  partition functions $v_{k,m}^\pm(n), w_{k,m}^\pm(n)$ and generating series
  $V_{k,m}^\pm(q), W_{k,m}^\pm(q)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_00978

open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Tuple index types and finite weakly increasing truncations -/

/-- The subtype of strictly increasing $k$-tuples of positive natural numbers. -/
abbrev StrictlyIncPosTuple (k : ℕ) : Type :=
  {f : Fin k → ℕ // (∀ i, 1 ≤ f i) ∧ StrictMono f}

/-- The subtype of weakly increasing $k$-tuples of positive natural numbers. -/
abbrev WeaklyIncPosTuple (k : ℕ) : Type :=
  {f : Fin k → ℕ // (∀ i, 1 ≤ f i) ∧ Monotone f}

/-- The finite set of weakly increasing $k$-tuples in $\{1, \dots, m\}^k$. -/
def truncWeaklyIncFinset (k m : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 m).filter Monotone

lemma truncWeaklyIncFinset_def (k m : ℕ) :
    truncWeaklyIncFinset k m =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 m).filter Monotone := rfl

@[simp, grind =]
theorem mem_truncWeaklyIncFinset {k m : ℕ} {f : Fin k → ℕ} :
    f ∈ truncWeaklyIncFinset k m ↔ (∀ i, 1 ≤ f i ∧ f i ≤ m) ∧ Monotone f := by
  simp [truncWeaklyIncFinset_def, Fintype.mem_piFinset]

@[simp, grind =] theorem truncWeaklyIncFinset_zero_left (m : ℕ) :
    truncWeaklyIncFinset 0 m = Finset.univ := by
  ext f; simp only [mem_truncWeaklyIncFinset, Finset.mem_univ, iff_true]
  exact ⟨fun i ↦ i.elim0, Subsingleton.monotone f⟩

@[simp, grind =] theorem truncWeaklyIncFinset_succ_zero (k : ℕ) :
    truncWeaklyIncFinset (k + 1) 0 = ∅ := by
  ext f; simp only [mem_truncWeaklyIncFinset, Finset.notMem_empty, iff_false, not_and]
  intro h _; have := h 0; omega

private lemma sum_truncWeaklyIncFinset_prod_succ_succ {R : Type*} [CommSemiring R]
    (g : ℕ → R) (k m : ℕ) :
    (∑ f ∈ truncWeaklyIncFinset (k + 1) (m + 1), ∏ i : Fin (k + 1), g (f i)) =
      (∑ f ∈ truncWeaklyIncFinset (k + 1) m, ∏ i : Fin (k + 1), g (f i)) +
        (∑ f ∈ truncWeaklyIncFinset k (m + 1), ∏ i : Fin k, g (f i)) * g (m + 1) := by
  rw [← Finset.sum_filter_add_sum_filter_not (truncWeaklyIncFinset (k + 1) (m + 1))
    (fun f : Fin (k + 1) → ℕ ↦ f (Fin.last k) ≤ m)]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext f; simp only [Finset.mem_filter, mem_truncWeaklyIncFinset]
    exact ⟨fun ⟨⟨hb, hm⟩, hl⟩ ↦ ⟨fun i ↦ ⟨(hb i).1, (hm (Fin.le_last i)).trans hl⟩, hm⟩,
      fun ⟨hb, hm⟩ ↦ ⟨⟨fun i ↦ ⟨(hb i).1, (hb i).2.trans (Nat.le_succ m)⟩, hm⟩,
        (hb (Fin.last k)).2⟩⟩
  · rw [Finset.sum_mul]
    refine Finset.sum_bij' (fun f _ ↦ Fin.init f) (fun h _ ↦ Fin.snoc h (m + 1)) ?_ ?_ ?_ ?_ ?_
    · intro f hf; simp only [Finset.mem_filter, mem_truncWeaklyIncFinset] at hf ⊢
      exact ⟨fun i ↦ hf.1.1 i.castSucc, fun _ _ hij ↦ hf.1.2 (Fin.castSucc_le_castSucc_iff.mpr hij)⟩
    · intro h hh; simp only [Finset.mem_filter, mem_truncWeaklyIncFinset] at hh ⊢
      refine ⟨⟨fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simpa using hh.1 j) i,
        fun i j hij ↦ ?_⟩, by simp⟩
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
        · simpa using hh.2 (Fin.castSucc_le_castSucc_iff.mp hij)
        · exact absurd (hij.trans_lt j'.castSucc_lt_last) (lt_irrefl _)
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
        · simpa using (hh.1 i').2
        · simp
    · intro f hf; simp only [Finset.mem_filter, mem_truncWeaklyIncFinset] at hf
      have hlast : f (Fin.last k) = m + 1 := by have := (hf.1.1 (Fin.last k)).2; omega
      rw [← hlast, Fin.snoc_init_self]
    · intro h _; ext i; simp [Fin.init]
    · intro f hf; simp only [Finset.mem_filter, mem_truncWeaklyIncFinset] at hf
      have hlast : f (Fin.last k) = m + 1 := by have := (hf.1.1 (Fin.last k)).2; omega
      rw [Fin.prod_univ_castSucc, hlast]; rfl

private lemma sum_truncWeaklyIncFinset_prod_succ_right {R : Type*} [CommSemiring R]
    (g : ℕ → R) (k m : ℕ) :
    (∑ f ∈ truncWeaklyIncFinset k (m + 1), ∏ i : Fin k, g (f i)) =
      ∑ j ∈ Finset.range (k + 1),
        (∑ f ∈ truncWeaklyIncFinset j m, ∏ i : Fin j, g (f i)) * g (m + 1) ^ (k - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    conv_rhs => rw [Finset.sum_range_succ]
    rw [sum_truncWeaklyIncFinset_prod_succ_succ, ih, Nat.sub_self, pow_zero, mul_one, add_comm,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [mul_assoc, ← pow_succ, show k - j + 1 = k + 1 - j by omega]

/-! ### Combinatorial support finsets and MacMahon-type partition functions -/

/-- Support finset of pairs `(λ, t)` for MacMahon's partition function $a_k^\pm(n)$. -/
def aSupport (k n : ℕ) : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
  (((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter StrictMono) ×ˢ
    Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter fun p ↦ (∑ i, p.1 i * p.2 i) = n
/-- Support finset of pairs `(λ, t)` for MacMahon's odd-parts partition function $c_k^\pm(n)$. -/
def cSupport (k n : ℕ) : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
  (((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter StrictMono) ×ˢ
    Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
    fun p ↦ (∑ i, (2 * p.1 i - 1) * p.2 i) = n
/-- Support finset of pairs `(λ, t)` for the weakly increasing partition function $v_k^\pm(n)$. -/
def vSupport (k n : ℕ) : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
  (truncWeaklyIncFinset k n ×ˢ Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
    fun p ↦ (∑ i, p.1 i * p.2 i) = n
/-- Support finset of pairs `(λ, t)` for the weakly increasing odd-parts function $w_k^\pm(n)$. -/
def wSupport (k n : ℕ) : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
  (truncWeaklyIncFinset k n ×ˢ Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
    fun p ↦ (∑ i, (2 * p.1 i - 1) * p.2 i) = n
/-- Support finset of pairs `(λ, t)` for the truncated partition function $v_{k,m}^\pm(n)$. -/
def vTruncSupport (k m n : ℕ) : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
  (truncWeaklyIncFinset k m ×ˢ Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
    fun p ↦ (∑ i, p.1 i * p.2 i) = n
/-- Support finset of pairs `(λ, t)` for the truncated odd-parts function $w_{k,m}^\pm(n)$. -/
def wTruncSupport (k m n : ℕ) : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
  (truncWeaklyIncFinset k m ×ˢ Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
    fun p ↦ (∑ i, (2 * p.1 i - 1) * p.2 i) = n

lemma aSupport_def (k n : ℕ) :
    aSupport k n = (((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter StrictMono) ×ˢ
      Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter fun p ↦ (∑ i, p.1 i * p.2 i) = n :=
  rfl
lemma cSupport_def (k n : ℕ) :
    cSupport k n = (((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter StrictMono) ×ˢ
      Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
      fun p ↦ (∑ i, (2 * p.1 i - 1) * p.2 i) = n := rfl
lemma vSupport_def (k n : ℕ) :
    vSupport k n =
      (truncWeaklyIncFinset k n ×ˢ Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
        fun p ↦ (∑ i, p.1 i * p.2 i) = n := rfl
lemma wSupport_def (k n : ℕ) :
    wSupport k n =
      (truncWeaklyIncFinset k n ×ˢ Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
        fun p ↦ (∑ i, (2 * p.1 i - 1) * p.2 i) = n := rfl
lemma vTruncSupport_def (k m n : ℕ) :
    vTruncSupport k m n =
      (truncWeaklyIncFinset k m ×ˢ Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
        fun p ↦ (∑ i, p.1 i * p.2 i) = n := rfl
lemma wTruncSupport_def (k m n : ℕ) :
    wTruncSupport k m n =
      (truncWeaklyIncFinset k m ×ˢ Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
        fun p ↦ (∑ i, (2 * p.1 i - 1) * p.2 i) = n := rfl

private lemma entry_le_of_sum_mul_eq {k n : ℕ} {r t : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (ht : ∀ i, 1 ≤ t i) (hsum : (∑ j : Fin k, r j * t j) = n) (i : Fin k) :
    r i ≤ n ∧ t i ≤ n := by
  have hterm : r i * t i ≤ n :=
    hsum ▸ Finset.single_le_sum (fun j _ ↦ Nat.zero_le (r j * t j)) (Finset.mem_univ i)
  exact ⟨(Nat.le_mul_of_pos_right (r i) (ht i)).trans hterm,
    (Nat.le_mul_of_pos_left (t i) (hr i)).trans hterm⟩

private lemma mem_filtered_prod_iff {k m n : ℕ} {P : (Fin k → ℕ) → Prop} [DecidablePred P]
    {part : ℕ → ℕ} (hpart : ∀ x, 1 ≤ x → 1 ≤ part x) {p : (Fin k → ℕ) × (Fin k → ℕ)} :
    p ∈ (((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 m).filter P) ×ˢ
        Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
        (fun p ↦ (∑ i : Fin k, part (p.1 i) * p.2 i) = n) ↔
      (∀ i, 1 ≤ p.1 i ∧ p.1 i ≤ m) ∧ P p.1 ∧ (∀ i, 1 ≤ p.2 i) ∧
        (∑ i, part (p.1 i) * p.2 i) = n := by
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨⟨⟨h1, hP⟩, h2⟩, hs⟩ ↦ ⟨h1, hP, fun i ↦ (h2 i).1, hs⟩, fun ⟨h1, hP, h2, hs⟩ ↦ ?_⟩
  exact ⟨⟨⟨h1, hP⟩, fun i ↦ ⟨h2 i,
    (entry_le_of_sum_mul_eq (fun j ↦ hpart _ (h1 j).1) h2 hs i).2⟩⟩, hs⟩

@[simp, grind =] theorem mem_vTruncSupport_iff {k m n : ℕ} {p : (Fin k → ℕ) × (Fin k → ℕ)} :
    p ∈ vTruncSupport k m n ↔
      (∀ i, 1 ≤ p.1 i ∧ p.1 i ≤ m) ∧ Monotone p.1 ∧ (∀ i, 1 ≤ p.2 i) ∧ (∑ i, p.1 i * p.2 i) = n :=
  mem_filtered_prod_iff (part := id) fun _ hx ↦ hx
@[simp, grind =] theorem mem_wTruncSupport_iff {k m n : ℕ} {p : (Fin k → ℕ) × (Fin k → ℕ)} :
    p ∈ wTruncSupport k m n ↔
      (∀ i, 1 ≤ p.1 i ∧ p.1 i ≤ m) ∧ Monotone p.1 ∧ (∀ i, 1 ≤ p.2 i) ∧
        (∑ i, (2 * p.1 i - 1) * p.2 i) = n :=
  mem_filtered_prod_iff (part := fun x ↦ 2 * x - 1) fun _ hx ↦ by omega
@[simp, grind =] theorem mem_aSupport_iff {k n : ℕ} {p : (Fin k → ℕ) × (Fin k → ℕ)} :
    p ∈ aSupport k n ↔
      (∀ i, 1 ≤ p.1 i) ∧ StrictMono p.1 ∧ (∀ i, 1 ≤ p.2 i) ∧ (∑ i, p.1 i * p.2 i) = n := by
  have h := mem_filtered_prod_iff (k := k) (m := n) (n := n) (P := StrictMono) (part := id)
    (fun _ hx ↦ hx) (p := p)
  exact (show p ∈ aSupport k n ↔ _ from h).trans
    ⟨fun ⟨h1, hP, h2, hs⟩ ↦ ⟨fun i ↦ (h1 i).1, hP, h2, hs⟩,
     fun ⟨h1, hP, h2, hs⟩ ↦ ⟨fun i ↦ ⟨h1 i, (entry_le_of_sum_mul_eq h1 h2 hs i).1⟩, hP, h2, hs⟩⟩
@[simp, grind =] theorem mem_cSupport_iff {k n : ℕ} {p : (Fin k → ℕ) × (Fin k → ℕ)} :
    p ∈ cSupport k n ↔
      (∀ i, 1 ≤ p.1 i) ∧ StrictMono p.1 ∧ (∀ i, 1 ≤ p.2 i) ∧
        (∑ i, (2 * p.1 i - 1) * p.2 i) = n := by
  have h := mem_filtered_prod_iff (k := k) (m := n) (n := n) (P := StrictMono)
    (part := fun x ↦ 2 * x - 1) (fun _ hx ↦ by omega) (p := p)
  refine (show p ∈ cSupport k n ↔ _ from h).trans
    ⟨fun ⟨h1, hP, h2, hs⟩ ↦ ⟨fun i ↦ (h1 i).1, hP, h2, hs⟩, fun ⟨h1, hP, h2, hs⟩ ↦ ?_⟩
  have hodd : ∀ i, 1 ≤ 2 * p.1 i - 1 := fun i ↦ by have := h1 i; omega
  exact ⟨fun i ↦ ⟨h1 i, by have := (entry_le_of_sum_mul_eq hodd h2 hs i).1; have := h1 i; omega⟩,
    hP, h2, hs⟩
@[simp, grind =] theorem mem_vSupport_iff {k n : ℕ} {p : (Fin k → ℕ) × (Fin k → ℕ)} :
    p ∈ vSupport k n ↔
      (∀ i, 1 ≤ p.1 i) ∧ Monotone p.1 ∧ (∀ i, 1 ≤ p.2 i) ∧ (∑ i, p.1 i * p.2 i) = n :=
  (mem_vTruncSupport_iff (m := n)).trans
    ⟨fun ⟨h1, hm, h2, hs⟩ ↦ ⟨fun i ↦ (h1 i).1, hm, h2, hs⟩,
     fun ⟨h1, hm, h2, hs⟩ ↦ ⟨fun i ↦ ⟨h1 i, (entry_le_of_sum_mul_eq h1 h2 hs i).1⟩, hm, h2, hs⟩⟩
@[simp, grind =] theorem mem_wSupport_iff {k n : ℕ} {p : (Fin k → ℕ) × (Fin k → ℕ)} :
    p ∈ wSupport k n ↔
      (∀ i, 1 ≤ p.1 i) ∧ Monotone p.1 ∧ (∀ i, 1 ≤ p.2 i) ∧
        (∑ i, (2 * p.1 i - 1) * p.2 i) = n := by
  refine (mem_wTruncSupport_iff (m := n)).trans
    ⟨fun ⟨h1, hm, h2, hs⟩ ↦ ⟨fun i ↦ (h1 i).1, hm, h2, hs⟩, fun ⟨h1, hm, h2, hs⟩ ↦ ?_⟩
  have hodd : ∀ i, 1 ≤ 2 * p.1 i - 1 := fun i ↦ by have := h1 i; omega
  exact ⟨fun i ↦ ⟨h1 i, by have := (entry_le_of_sum_mul_eq hodd h2 hs i).1; have := h1 i; omega⟩,
    hm, h2, hs⟩

/-- MacMahon's signed divisor-partition function $a_k^\pm(n)$. -/
def aCoeff (ε : ℤˣ) (k n : ℕ) : ℤ :=
  ∑ p ∈ aSupport k n, (ε : ℤ) ^ ((∑ i : Fin k, p.2 i) + k) * ∏ i : Fin k, (p.2 i : ℤ)
/-- MacMahon's signed odd-parts divisor-partition function $c_k^\pm(n)$. -/
def cCoeff (ε : ℤˣ) (k n : ℕ) : ℤ :=
  ∑ p ∈ cSupport k n, (ε : ℤ) ^ ((∑ i : Fin k, p.2 i) + k) * ∏ i : Fin k, (p.2 i : ℤ)
/-- Weakly increasing MacMahon-type partition function $v_k^\pm(n)$. -/
def vCoeff (ε : ℤˣ) (k n : ℕ) : ℤ :=
  ∑ p ∈ vSupport k n, (ε : ℤ) ^ ((∑ i : Fin k, p.2 i) + k) * ∏ i : Fin k, (p.2 i : ℤ)
/-- Weakly increasing odd-parts MacMahon-type partition function $w_k^\pm(n)$. -/
def wCoeff (ε : ℤˣ) (k n : ℕ) : ℤ :=
  ∑ p ∈ wSupport k n, (ε : ℤ) ^ ((∑ i : Fin k, p.2 i) + k) * ∏ i : Fin k, (p.2 i : ℤ)
/-- Truncated weakly increasing MacMahon-type partition function $v_{k,m}^\pm(n)$. -/
def vTruncCoeff (ε : ℤˣ) (k m n : ℕ) : ℤ :=
  ∑ p ∈ vTruncSupport k m n, (ε : ℤ) ^ ((∑ i : Fin k, p.2 i) + k) * ∏ i : Fin k, (p.2 i : ℤ)
/-- Truncated weakly increasing odd-parts MacMahon-type partition function $w_{k,m}^\pm(n)$. -/
def wTruncCoeff (ε : ℤˣ) (k m n : ℕ) : ℤ :=
  ∑ p ∈ wTruncSupport k m n, (ε : ℤ) ^ ((∑ i : Fin k, p.2 i) + k) * ∏ i : Fin k, (p.2 i : ℤ)

lemma aCoeff_def (ε : ℤˣ) (k n : ℕ) :
    aCoeff ε k n = ∑ p ∈ aSupport k n, (ε : ℤ) ^ ((∑ i, p.2 i) + k) * ∏ i, (p.2 i : ℤ) := rfl
lemma cCoeff_def (ε : ℤˣ) (k n : ℕ) :
    cCoeff ε k n = ∑ p ∈ cSupport k n, (ε : ℤ) ^ ((∑ i, p.2 i) + k) * ∏ i, (p.2 i : ℤ) := rfl
lemma vCoeff_def (ε : ℤˣ) (k n : ℕ) :
    vCoeff ε k n = ∑ p ∈ vSupport k n, (ε : ℤ) ^ ((∑ i, p.2 i) + k) * ∏ i, (p.2 i : ℤ) := rfl
lemma wCoeff_def (ε : ℤˣ) (k n : ℕ) :
    wCoeff ε k n = ∑ p ∈ wSupport k n, (ε : ℤ) ^ ((∑ i, p.2 i) + k) * ∏ i, (p.2 i : ℤ) := rfl
lemma vTruncCoeff_def (ε : ℤˣ) (k m n : ℕ) :
    vTruncCoeff ε k m n =
      ∑ p ∈ vTruncSupport k m n, (ε : ℤ) ^ ((∑ i, p.2 i) + k) * ∏ i, (p.2 i : ℤ) := rfl
lemma wTruncCoeff_def (ε : ℤˣ) (k m n : ℕ) :
    wTruncCoeff ε k m n =
      ∑ p ∈ wTruncSupport k m n, (ε : ℤ) ^ ((∑ i, p.2 i) + k) * ∏ i, (p.2 i : ℤ) := rfl

/-! ### Boundary evaluations, vanishing, stabilization, bounds, and parity -/

private lemma sum_zero_support_eq {s : Finset ((Fin 0 → ℕ) × (Fin 0 → ℕ))} (ε : ℤˣ) (n : ℕ)
    (hs : ∀ p, p ∈ s ↔ 0 = n) :
    (∑ p ∈ s, (ε : ℤ) ^ ((∑ i : Fin 0, p.2 i) + 0) * ∏ i : Fin 0, (p.2 i : ℤ)) =
      if n = 0 then 1 else 0 := by
  let p₀ : (Fin 0 → ℕ) × (Fin 0 → ℕ) := (Fin.elim0, Fin.elim0)
  by_cases hn : n = 0
  · subst hn
    have heq : s = {p₀} := by
      ext p; simp [hs, Prod.ext (Subsingleton.elim p.1 p₀.1) (Subsingleton.elim p.2 p₀.2)]
    simp [heq]
  · rw [show s = ∅ by ext p; simp [hs, eq_comm, hn]]; simp [hn]

@[simp, grind =] theorem aCoeff_zero_left (ε : ℤˣ) (n : ℕ) :
    aCoeff ε 0 n = if n = 0 then 1 else 0 :=
  sum_zero_support_eq ε n fun p ↦ by simp [Subsingleton.strictMono p.1]
@[simp, grind =] theorem cCoeff_zero_left (ε : ℤˣ) (n : ℕ) :
    cCoeff ε 0 n = if n = 0 then 1 else 0 :=
  sum_zero_support_eq ε n fun p ↦ by simp [Subsingleton.strictMono p.1]
@[simp, grind =] theorem vCoeff_zero_left (ε : ℤˣ) (n : ℕ) :
    vCoeff ε 0 n = if n = 0 then 1 else 0 :=
  sum_zero_support_eq ε n fun p ↦ by simp [Subsingleton.monotone p.1]
@[simp, grind =] theorem wCoeff_zero_left (ε : ℤˣ) (n : ℕ) :
    wCoeff ε 0 n = if n = 0 then 1 else 0 :=
  sum_zero_support_eq ε n fun p ↦ by simp [Subsingleton.monotone p.1]
@[simp, grind =] theorem vTruncCoeff_zero_left (ε : ℤˣ) (m n : ℕ) :
    vTruncCoeff ε 0 m n = if n = 0 then 1 else 0 :=
  sum_zero_support_eq ε n fun p ↦ by simp [Subsingleton.monotone p.1]
@[simp, grind =] theorem wTruncCoeff_zero_left (ε : ℤˣ) (m n : ℕ) :
    wTruncCoeff ε 0 m n = if n = 0 then 1 else 0 :=
  sum_zero_support_eq ε n fun p ↦ by simp [Subsingleton.monotone p.1]
@[simp, grind =] theorem vTruncCoeff_succ_zero (ε : ℤˣ) (k n : ℕ) :
    vTruncCoeff ε (k + 1) 0 n = 0 := by simp [vTruncCoeff_def, vTruncSupport]
@[simp, grind =] theorem wTruncCoeff_succ_zero (ε : ℤˣ) (k n : ℕ) :
    wTruncCoeff ε (k + 1) 0 n = 0 := by simp [wTruncCoeff_def, wTruncSupport]

/-- Boundary evaluation of $v_{k,0}^\pm(n)$ across all $k, n \in \mathbb{N}$. -/
theorem vTruncCoeff_zero_mid (ε : ℤˣ) (k n : ℕ) :
    vTruncCoeff ε k 0 n = if k = 0 ∧ n = 0 then 1 else 0 := by rcases k with _ | k <;> simp

/-- Boundary evaluation of $w_{k,0}^\pm(n)$ across all $k, n \in \mathbb{N}$. -/
theorem wTruncCoeff_zero_mid (ε : ℤˣ) (k n : ℕ) :
    wTruncCoeff ε k 0 n = if k = 0 ∧ n = 0 then 1 else 0 := by rcases k with _ | k <;> simp

private lemma card_le_sum_mul {k : ℕ} {r t : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i) (ht : ∀ i, 1 ≤ t i) :
    k ≤ ∑ i : Fin k, r i * t i := by
  calc
    k = ∑ _ : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, r i * t i := Finset.sum_le_sum fun i _ ↦ by
        have := hr i; have := ht i; nlinarith

/-- Vanishing of $a_k^\pm(n)$ for $n < k$. -/
theorem aCoeff_eq_zero_of_lt (ε : ℤˣ) {k n : ℕ} (h : n < k) : aCoeff ε k n = 0 :=
  Finset.sum_eq_zero fun _ hp ↦ absurd ((mem_aSupport_iff.mp hp).2.2.2 ▸
    card_le_sum_mul (mem_aSupport_iff.mp hp).1 (mem_aSupport_iff.mp hp).2.2.1) (not_le_of_gt h)
/-- Vanishing of $c_k^\pm(n)$ for $n < k$. -/
theorem cCoeff_eq_zero_of_lt (ε : ℤˣ) {k n : ℕ} (h : n < k) : cCoeff ε k n = 0 :=
  Finset.sum_eq_zero fun _ hp ↦ by
    obtain ⟨h1, _, h2, hs⟩ := mem_cSupport_iff.mp hp
    exact absurd (hs ▸ card_le_sum_mul (fun i ↦ by have := h1 i; omega) h2) (not_le_of_gt h)
/-- Vanishing of $v_{k,m}^\pm(n)$ for $n < k$. -/
theorem vTruncCoeff_eq_zero_of_lt (ε : ℤˣ) {k m n : ℕ} (h : n < k) : vTruncCoeff ε k m n = 0 :=
  Finset.sum_eq_zero fun _ hp ↦ by
    obtain ⟨h1, _, h2, hs⟩ := mem_vTruncSupport_iff.mp hp
    exact absurd (hs ▸ card_le_sum_mul (fun i ↦ (h1 i).1) h2) (not_le_of_gt h)
/-- Vanishing of $w_{k,m}^\pm(n)$ for $n < k$. -/
theorem wTruncCoeff_eq_zero_of_lt (ε : ℤˣ) {k m n : ℕ} (h : n < k) : wTruncCoeff ε k m n = 0 :=
  Finset.sum_eq_zero fun _ hp ↦ by
    obtain ⟨h1, _, h2, hs⟩ := mem_wTruncSupport_iff.mp hp
    exact absurd (hs ▸ card_le_sum_mul (fun i ↦ by have := (h1 i).1; omega) h2) (not_le_of_gt h)
/-- Vanishing of $v_k^\pm(n)$ for $n < k$. -/
theorem vCoeff_eq_zero_of_lt (ε : ℤˣ) {k n : ℕ} (h : n < k) : vCoeff ε k n = 0 :=
  vTruncCoeff_eq_zero_of_lt ε h
/-- Vanishing of $w_k^\pm(n)$ for $n < k$. -/
theorem wCoeff_eq_zero_of_lt (ε : ℤˣ) {k n : ℕ} (h : n < k) : wCoeff ε k n = 0 :=
  wTruncCoeff_eq_zero_of_lt ε h

/-- Stabilization $v_{k,m}^\pm(n) = v_k^\pm(n)$ whenever $n \le m$. -/
theorem vTruncCoeff_eq_vCoeff_of_le (ε : ℤˣ) {k m n : ℕ} (hnm : n ≤ m) :
    vTruncCoeff ε k m n = vCoeff ε k n := by
  rw [vTruncCoeff_def, vCoeff_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p; simp only [mem_vTruncSupport_iff, mem_vSupport_iff]
  exact ⟨fun ⟨h1, hm, h2, hs⟩ ↦ ⟨fun i ↦ (h1 i).1, hm, h2, hs⟩, fun ⟨h1, hm, h2, hs⟩ ↦
    ⟨fun i ↦ ⟨h1 i, (entry_le_of_sum_mul_eq h1 h2 hs i).1.trans hnm⟩, hm, h2, hs⟩⟩

/-- Sharp stabilization $w_{k,m}^\pm(n) = w_k^\pm(n)$ whenever $n < 2m + 1$. -/
theorem wTruncCoeff_eq_wCoeff_of_lt (ε : ℤˣ) {k m n : ℕ} (hnm : n < 2 * m + 1) :
    wTruncCoeff ε k m n = wCoeff ε k n := by
  rw [wTruncCoeff_def, wCoeff_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p; simp only [mem_wTruncSupport_iff, mem_wSupport_iff]
  refine ⟨fun ⟨h1, hm, h2, hs⟩ ↦ ⟨fun i ↦ (h1 i).1, hm, h2, hs⟩, fun ⟨h1, hm, h2, hs⟩ ↦ ?_⟩
  have hodd : ∀ i, 1 ≤ 2 * p.1 i - 1 := fun i ↦ by have := h1 i; omega
  exact ⟨fun i ↦ ⟨h1 i, by have := (entry_le_of_sum_mul_eq hodd h2 hs i).1; have := h1 i; omega⟩,
    hm, h2, hs⟩

/-- Stabilization $w_{k,m}^\pm(n) = w_k^\pm(n)$ whenever $n \le m$. -/
theorem wTruncCoeff_eq_wCoeff_of_le (ε : ℤˣ) {k m n : ℕ} (hnm : n ≤ m) :
    wTruncCoeff ε k m n = wCoeff ε k n := wTruncCoeff_eq_wCoeff_of_lt ε (by omega)

private lemma int_units_abs (ε : ℤˣ) : |(ε : ℤ)| = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num

private lemma int_units_sq (ε : ℤˣ) : (ε : ℤ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num

private lemma prod_cast_nonneg {k : ℕ} (t : Fin k → ℕ) : 0 ≤ ∏ i : Fin k, (t i : ℤ) :=
  Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg (t i)

/-- Nonnegativity of $a_k^+(n)$. -/
theorem aCoeff_one_nonneg (k n : ℕ) : 0 ≤ aCoeff 1 k n :=
  Finset.sum_nonneg fun p _ ↦ by simpa using prod_cast_nonneg p.2
/-- Nonnegativity of $c_k^+(n)$. -/
theorem cCoeff_one_nonneg (k n : ℕ) : 0 ≤ cCoeff 1 k n :=
  Finset.sum_nonneg fun p _ ↦ by simpa using prod_cast_nonneg p.2
/-- Nonnegativity of $v_k^+(n)$. -/
theorem vCoeff_one_nonneg (k n : ℕ) : 0 ≤ vCoeff 1 k n :=
  Finset.sum_nonneg fun p _ ↦ by simpa using prod_cast_nonneg p.2
/-- Nonnegativity of $w_k^+(n)$. -/
theorem wCoeff_one_nonneg (k n : ℕ) : 0 ≤ wCoeff 1 k n :=
  Finset.sum_nonneg fun p _ ↦ by simpa using prod_cast_nonneg p.2
/-- Nonnegativity of $v_{k,m}^+(n)$. -/
theorem vTruncCoeff_one_nonneg (k m n : ℕ) : 0 ≤ vTruncCoeff 1 k m n :=
  Finset.sum_nonneg fun p _ ↦ by simpa using prod_cast_nonneg p.2
/-- Nonnegativity of $w_{k,m}^+(n)$. -/
theorem wTruncCoeff_one_nonneg (k m n : ℕ) : 0 ≤ wTruncCoeff 1 k m n :=
  Finset.sum_nonneg fun p _ ↦ by simpa using prod_cast_nonneg p.2

private lemma natAbs_sum_le_of_subset {k : ℕ} (ε : ℤˣ)
    {s₁ s₂ : Finset ((Fin k → ℕ) × (Fin k → ℕ))} (hsub : s₁ ⊆ s₂) :
    (∑ p ∈ s₁, (ε : ℤ) ^ ((∑ i : Fin k, p.2 i) + k) * ∏ i : Fin k, (p.2 i : ℤ)).natAbs ≤
      (∑ p ∈ s₂, (1 : ℤ) ^ ((∑ i : Fin k, p.2 i) + k) * ∏ i : Fin k, (p.2 i : ℤ)).natAbs := by
  have hy : 0 ≤ ∑ p ∈ s₂, (1 : ℤ) ^ ((∑ i : Fin k, p.2 i) + k) * ∏ i : Fin k, (p.2 i : ℤ) :=
    Finset.sum_nonneg fun p _ ↦ by simpa using prod_cast_nonneg p.2
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg hy]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [show (∑ p ∈ s₁, |(ε : ℤ) ^ ((∑ i, p.2 i) + k) * ∏ i, (p.2 i : ℤ)|) =
      ∑ p ∈ s₁, (1 : ℤ) ^ ((∑ i, p.2 i) + k) * ∏ i, (p.2 i : ℤ) from
    Finset.sum_congr rfl fun p _ ↦ by
      rw [abs_mul, abs_pow, int_units_abs, abs_of_nonneg (prod_cast_nonneg p.2)]]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ by simpa using prod_cast_nonneg p.2

/-- Uniform `natAbs` bound $|v_{k,m}^\pm(n)| \le v_k^+(n)$. -/
theorem natAbs_vTruncCoeff_le (ε : ℤˣ) (k m n : ℕ) :
    (vTruncCoeff ε k m n).natAbs ≤ (vCoeff 1 k n).natAbs :=
  natAbs_sum_le_of_subset ε fun _ hp ↦ by
    obtain ⟨h1, hm, h2, hs⟩ := mem_vTruncSupport_iff.mp hp
    exact mem_vSupport_iff.mpr ⟨fun i ↦ (h1 i).1, hm, h2, hs⟩

/-- Uniform `natAbs` bound $|w_{k,m}^\pm(n)| \le w_k^+(n)$. -/
theorem natAbs_wTruncCoeff_le (ε : ℤˣ) (k m n : ℕ) :
    (wTruncCoeff ε k m n).natAbs ≤ (wCoeff 1 k n).natAbs :=
  natAbs_sum_le_of_subset ε fun _ hp ↦ by
    obtain ⟨h1, hm, h2, hs⟩ := mem_wTruncSupport_iff.mp hp
    exact mem_wSupport_iff.mpr ⟨fun i ↦ (h1 i).1, hm, h2, hs⟩

/-- Odd-part partitions embed injectively into positive-part partitions, so
$w_k^+(n) \le v_k^+(n)$. -/
theorem wCoeff_one_le_vCoeff_one (k n : ℕ) : wCoeff 1 k n ≤ vCoeff 1 k n := by
  let φ : (Fin k → ℕ) × (Fin k → ℕ) → (Fin k → ℕ) × (Fin k → ℕ) :=
    fun p ↦ (fun i ↦ 2 * p.1 i - 1, p.2)
  let wt : (Fin k → ℕ) × (Fin k → ℕ) → ℤ :=
    fun q ↦ (1 : ℤ) ^ ((∑ i : Fin k, q.2 i) + k) * ∏ i : Fin k, (q.2 i : ℤ)
  have hinj : Set.InjOn φ (wSupport k n) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    rw [Finset.mem_coe, mem_wSupport_iff] at hp₁ hp₂
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only [φ] at h1 h2
    refine Prod.ext (funext fun i ↦ ?_) h2
    have hi := congrFun h1 i; have := hp₁.1 i; have := hp₂.1 i; omega
  have hsub : (wSupport k n).image φ ⊆ vSupport k n := fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rw [mem_wSupport_iff] at hp
    refine mem_vSupport_iff.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_, hp.2.2.1, hp.2.2.2⟩
    · dsimp only [φ]; have := hp.1 i; omega
    · dsimp only [φ]; have := hp.2.1 hij; omega
  rw [wCoeff_def, vCoeff_def]
  change (∑ p ∈ wSupport k n, wt (φ p)) ≤ ∑ q ∈ vSupport k n, wt q
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦ by
    simpa [wt] using prod_cast_nonneg q.2

/-- Parity identity $w_{k,m}^-(n) = (-1)^{n+k} w_{k,m}^+(n)$. -/
theorem wTruncCoeff_neg_one (k m n : ℕ) :
    wTruncCoeff (-1) k m n = (-1 : ℤ) ^ (n + k) * wTruncCoeff 1 k m n := by
  rw [wTruncCoeff_def, wTruncCoeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [mem_wTruncSupport_iff] at hp
  have hdecomp : n = 2 * (∑ i : Fin k, (p.1 i - 1) * p.2 i) + ∑ i : Fin k, p.2 i := by
    rw [← hp.2.2.2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show 2 * p.1 i - 1 = 2 * (p.1 i - 1) + 1 by have := (hp.1 i).1; omega,
        Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have hpow : (-1 : ℤ) ^ ((∑ i : Fin k, p.2 i) + k) = (-1 : ℤ) ^ (n + k) := by
    symm
    rw [show n + k = 2 * (∑ i : Fin k, (p.1 i - 1) * p.2 i) + ((∑ i : Fin k, p.2 i) + k) by omega,
      pow_add (-1 : ℤ) (2 * ∑ i : Fin k, (p.1 i - 1) * p.2 i), pow_mul]
    norm_num
  simp only [Units.val_neg, Units.val_one, one_pow, one_mul, hpow]

/-- Parity identity $w_k^-(n) = (-1)^{n+k} w_k^+(n)$. -/
theorem wCoeff_neg_one (k n : ℕ) :
    wCoeff (-1) k n = (-1 : ℤ) ^ (n + k) * wCoeff 1 k n := wTruncCoeff_neg_one k n n

/-! ### Formal power series in `ℤ⟦X⟧` and finite product-sum identities -/

/-- Formal generating series $A_k^\pm(X) = \sum_{n \ge 0} a_k^\pm(n) X^n$ in `ℤ⟦X⟧`. -/
noncomputable def aSeries (ε : ℤˣ) (k : ℕ) : ℤ⟦X⟧ := PowerSeries.mk (aCoeff ε k)
/-- Formal generating series $C_k^\pm(X) = \sum_{n \ge 0} c_k^\pm(n) X^n$ in `ℤ⟦X⟧`. -/
noncomputable def cSeries (ε : ℤˣ) (k : ℕ) : ℤ⟦X⟧ := PowerSeries.mk (cCoeff ε k)
/-- Formal generating series $V_k^\pm(X) = \sum_{n \ge 0} v_k^\pm(n) X^n$ in `ℤ⟦X⟧`. -/
noncomputable def vSeries (ε : ℤˣ) (k : ℕ) : ℤ⟦X⟧ := PowerSeries.mk (vCoeff ε k)
/-- Formal generating series $W_k^\pm(X) = \sum_{n \ge 0} w_k^\pm(n) X^n$ in `ℤ⟦X⟧`. -/
noncomputable def wSeries (ε : ℤˣ) (k : ℕ) : ℤ⟦X⟧ := PowerSeries.mk (wCoeff ε k)
/-- Truncated formal generating series $V_{k,m}^\pm(X) = \sum_{n \ge 0} v_{k,m}^\pm(n) X^n$. -/
noncomputable def vTruncSeries (ε : ℤˣ) (k m : ℕ) : ℤ⟦X⟧ := PowerSeries.mk (vTruncCoeff ε k m)
/-- Truncated formal generating series $W_{k,m}^\pm(X) = \sum_{n \ge 0} w_{k,m}^\pm(n) X^n$. -/
noncomputable def wTruncSeries (ε : ℤˣ) (k m : ℕ) : ℤ⟦X⟧ := PowerSeries.mk (wTruncCoeff ε k m)

lemma aSeries_def (ε : ℤˣ) (k : ℕ) : aSeries ε k = PowerSeries.mk (aCoeff ε k) := rfl
lemma cSeries_def (ε : ℤˣ) (k : ℕ) : cSeries ε k = PowerSeries.mk (cCoeff ε k) := rfl
lemma vSeries_def (ε : ℤˣ) (k : ℕ) : vSeries ε k = PowerSeries.mk (vCoeff ε k) := rfl
lemma wSeries_def (ε : ℤˣ) (k : ℕ) : wSeries ε k = PowerSeries.mk (wCoeff ε k) := rfl
lemma vTruncSeries_def (ε : ℤˣ) (k m : ℕ) :
    vTruncSeries ε k m = PowerSeries.mk (vTruncCoeff ε k m) := rfl
lemma wTruncSeries_def (ε : ℤˣ) (k m : ℕ) :
    wTruncSeries ε k m = PowerSeries.mk (wTruncCoeff ε k m) := rfl

@[simp, grind =] theorem coeff_aSeries (ε : ℤˣ) (k n : ℕ) :
    (aSeries ε k).coeff n = aCoeff ε k n := PowerSeries.coeff_mk n _
@[simp, grind =] theorem coeff_cSeries (ε : ℤˣ) (k n : ℕ) :
    (cSeries ε k).coeff n = cCoeff ε k n := PowerSeries.coeff_mk n _
@[simp, grind =] theorem coeff_vSeries (ε : ℤˣ) (k n : ℕ) :
    (vSeries ε k).coeff n = vCoeff ε k n := PowerSeries.coeff_mk n _
@[simp, grind =] theorem coeff_wSeries (ε : ℤˣ) (k n : ℕ) :
    (wSeries ε k).coeff n = wCoeff ε k n := PowerSeries.coeff_mk n _
@[simp, grind =] theorem coeff_vTruncSeries (ε : ℤˣ) (k m n : ℕ) :
    (vTruncSeries ε k m).coeff n = vTruncCoeff ε k m n := PowerSeries.coeff_mk n _
@[simp, grind =] theorem coeff_wTruncSeries (ε : ℤˣ) (k m n : ℕ) :
    (wTruncSeries ε k m).coeff n = wTruncCoeff ε k m n := PowerSeries.coeff_mk n _

/-- Divisibility $X^k \mid A_k^\pm(X)$ in `ℤ⟦X⟧`. -/
theorem X_pow_dvd_aSeries (ε : ℤˣ) (k : ℕ) : (PowerSeries.X : ℤ⟦X⟧) ^ k ∣ aSeries ε k :=
  PowerSeries.X_pow_dvd_iff.mpr fun n hn ↦ by rw [coeff_aSeries, aCoeff_eq_zero_of_lt ε hn]
/-- Divisibility $X^k \mid C_k^\pm(X)$ in `ℤ⟦X⟧`. -/
theorem X_pow_dvd_cSeries (ε : ℤˣ) (k : ℕ) : (PowerSeries.X : ℤ⟦X⟧) ^ k ∣ cSeries ε k :=
  PowerSeries.X_pow_dvd_iff.mpr fun n hn ↦ by rw [coeff_cSeries, cCoeff_eq_zero_of_lt ε hn]
/-- Divisibility $X^k \mid V_k^\pm(X)$ in `ℤ⟦X⟧`. -/
theorem X_pow_dvd_vSeries (ε : ℤˣ) (k : ℕ) : (PowerSeries.X : ℤ⟦X⟧) ^ k ∣ vSeries ε k :=
  PowerSeries.X_pow_dvd_iff.mpr fun n hn ↦ by rw [coeff_vSeries, vCoeff_eq_zero_of_lt ε hn]
/-- Divisibility $X^k \mid W_k^\pm(X)$ in `ℤ⟦X⟧`. -/
theorem X_pow_dvd_wSeries (ε : ℤˣ) (k : ℕ) : (PowerSeries.X : ℤ⟦X⟧) ^ k ∣ wSeries ε k :=
  PowerSeries.X_pow_dvd_iff.mpr fun n hn ↦ by rw [coeff_wSeries, wCoeff_eq_zero_of_lt ε hn]
/-- Divisibility $X^k \mid V_{k,m}^\pm(X)$ in `ℤ⟦X⟧`. -/
theorem X_pow_dvd_vTruncSeries (ε : ℤˣ) (k m : ℕ) :
    (PowerSeries.X : ℤ⟦X⟧) ^ k ∣ vTruncSeries ε k m :=
  PowerSeries.X_pow_dvd_iff.mpr fun n hn ↦ by
    rw [coeff_vTruncSeries, vTruncCoeff_eq_zero_of_lt ε hn]
/-- Divisibility $X^k \mid W_{k,m}^\pm(X)$ in `ℤ⟦X⟧`. -/
theorem X_pow_dvd_wTruncSeries (ε : ℤˣ) (k m : ℕ) :
    (PowerSeries.X : ℤ⟦X⟧) ^ k ∣ wTruncSeries ε k m :=
  PowerSeries.X_pow_dvd_iff.mpr fun n hn ↦ by
    rw [coeff_wTruncSeries, wTruncCoeff_eq_zero_of_lt ε hn]

/-- Single-factor formal divisor series $\sum_{t \ge 1} \varepsilon^{t+1} t X^{r t}$ in `ℤ⟦X⟧` for
$r \ge 1$ (and $0$ at $r = 0$). -/
noncomputable def divisorFactorSeries (ε : ℤˣ) (r : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if 1 ≤ r ∧ r ∣ n then (ε : ℤ) ^ (n / r + 1) * ((n / r : ℕ) : ℤ) else 0

lemma divisorFactorSeries_def (ε : ℤˣ) (r : ℕ) :
    divisorFactorSeries ε r = PowerSeries.mk fun n ↦
      if 1 ≤ r ∧ r ∣ n then (ε : ℤ) ^ (n / r + 1) * ((n / r : ℕ) : ℤ) else 0 := rfl

@[simp, grind =] theorem coeff_divisorFactorSeries (ε : ℤˣ) (r n : ℕ) :
    (divisorFactorSeries ε r).coeff n =
      if 1 ≤ r ∧ r ∣ n then (ε : ℤ) ^ (n / r + 1) * ((n / r : ℕ) : ℤ) else 0 :=
  PowerSeries.coeff_mk n _

@[grind =] theorem coeff_divisorFactorSeries_mul (ε : ℤˣ) {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    (divisorFactorSeries ε r).coeff (r * t) = (ε : ℤ) ^ (t + 1) * (t : ℤ) := by
  simp [hr, Nat.mul_div_right t hr]

/-- For $r \ge 1$, `divisorFactorSeries ε r` is the $r$-fold expansion of
`divisorFactorSeries ε 1`. -/
theorem divisorFactorSeries_eq_expand (ε : ℤˣ) {r : ℕ} (hr : r ≠ 0) :
    divisorFactorSeries ε r = PowerSeries.expand r hr (divisorFactorSeries ε 1) := by
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
  ext n; rw [PowerSeries.coeff_expand, coeff_divisorFactorSeries]
  by_cases hdvd : r ∣ n <;> simp [hr1, hdvd]

/-- Algebraic rational-generating identity
$(1 - \varepsilon X^r)^2 \sum_{t \ge 1} \varepsilon^{t+1} t X^{r t} = X^r$ in `ℤ⟦X⟧` ($r \ge 1$). -/
theorem one_sub_mul_X_pow_sq_mul_divisorFactorSeries (ε : ℤˣ) {r : ℕ} (hr : 1 ≤ r) :
    (1 - (ε : ℤ⟦X⟧) * PowerSeries.X ^ r) ^ 2 * divisorFactorSeries ε r = PowerSeries.X ^ r := by
  have hbase : (1 - (ε : ℤ⟦X⟧) * PowerSeries.X) ^ 2 * divisorFactorSeries ε 1 = PowerSeries.X := by
    have he2 : ((ε : ℤ) : ℤ⟦X⟧) ^ 2 = 1 := by rw [← Int.cast_pow, int_units_sq, Int.cast_one]
    have hC2 : 2 * ((ε : ℤ) : ℤ⟦X⟧) = PowerSeries.C (2 * (ε : ℤ)) := by simp
    have hsq : (1 - (ε : ℤ⟦X⟧) * PowerSeries.X) ^ 2 * divisorFactorSeries ε 1 =
        divisorFactorSeries ε 1 -
          PowerSeries.C (2 * (ε : ℤ)) * (PowerSeries.X * divisorFactorSeries ε 1) +
          PowerSeries.X * (PowerSeries.X * divisorFactorSeries ε 1) := by
      rw [show (1 - (ε : ℤ⟦X⟧) * PowerSeries.X) ^ 2 =
        1 - (2 * ((ε : ℤ) : ℤ⟦X⟧)) * PowerSeries.X + ((ε : ℤ) : ℤ⟦X⟧) ^ 2 * PowerSeries.X ^ 2 by
        ring, hC2, he2, one_mul]
      ring
    rw [hsq]
    ext n
    rcases n with _ | _ | m
    · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        PowerSeries.coeff_zero_X_mul, coeff_divisorFactorSeries, Nat.dvd_zero, le_refl, and_self,
        ↓reduceIte, Nat.zero_div]
      norm_num
    · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, coeff_divisorFactorSeries,
        le_refl, one_dvd, and_self, ↓reduceIte, Nat.div_one]
      rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
    · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        PowerSeries.coeff_succ_X_mul, coeff_divisorFactorSeries, le_refl, one_dvd, and_self,
        ↓reduceIte, Nat.div_one, show ¬ m + 1 + 1 = 1 by omega]
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [pow_add] <;> ring
  have hr0 : r ≠ 0 := by omega
  simpa [divisorFactorSeries_eq_expand ε hr0, map_mul, map_pow, map_sub, map_one, map_intCast,
    PowerSeries.expand_X] using congrArg (PowerSeries.expand r hr0) hbase

private lemma coeff_prod_divisorFactorSeries (ε : ℤˣ) {k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (n : ℕ) :
    (∏ i : Fin k, divisorFactorSeries ε (r i)).coeff n =
      ∑ t ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
        (fun t ↦ (∑ i : Fin k, r i * t i) = n),
        (ε : ℤ) ^ ((∑ i : Fin k, t i) + k) * ∏ i : Fin k, (t i : ℤ) := by
  classical
  rw [PowerSeries.coeff_prod, ← Finset.sum_filter_of_ne
    (p := fun l : Fin k →₀ ℕ ↦ ∀ i : Fin k, 1 ≤ l i ∧ r i ∣ l i)]
  · refine Finset.sum_bij' (fun l _ i ↦ l i / r i)
      (fun t _ ↦ Finsupp.equivFunOnFinite.symm fun i ↦ r i * t i) ?_ ?_ ?_ ?_ ?_
    · intro l hl; simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
      have hsum_rt : (∑ i : Fin k, r i * (l i / r i)) = n := by
        rw [← hl.1.1]; exact Finset.sum_congr rfl fun i _ ↦ Nat.mul_div_cancel' (hl.2 i).2
      have hpos : ∀ j, 1 ≤ l j / r j := fun j ↦ by
        rcases (hl.2 j).2 with ⟨c, hc⟩
        rcases c with _ | c; · have := (hl.2 j).1; simp [hc] at this
        · rw [hc, Nat.mul_div_right _ (hr j)]; omega
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_Icc.mpr ⟨hpos i, (entry_le_of_sum_mul_eq hr hpos hsum_rt i).2⟩, hsum_rt⟩
    · intro t ht; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_finsuppAntidiag.mpr ⟨by simpa using ht.2,
        fun _ _ ↦ Finset.mem_univ _⟩, fun i ↦ ?_⟩
      change 1 ≤ r i * t i ∧ r i ∣ r i * t i
      exact ⟨Nat.mul_pos (hr i) (ht.1 i).1, dvd_mul_right (r i) (t i)⟩
    · intro l hl; simp only [Finset.mem_filter] at hl; ext i; exact Nat.mul_div_cancel' (hl.2 i).2
    · intro t _; ext i; exact Nat.mul_div_right (t i) (hr i)
    · intro l hl; simp only [Finset.mem_filter] at hl
      rw [show (∏ i : Fin k, (divisorFactorSeries ε (r i)).coeff (l i)) =
          ∏ i : Fin k, ((ε : ℤ) ^ (l i / r i + 1) * ((l i / r i : ℕ) : ℤ)) from
        Finset.prod_congr rfl fun i _ ↦ by rw [coeff_divisorFactorSeries]; simp [hr i, (hl.2 i).2],
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      congr 1; simp [Finset.sum_add_distrib]
  · intro l _ hne i
    by_contra hi
    refine hne (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    rw [coeff_divisorFactorSeries]
    by_cases hdvd : r i ∣ l i
    · simp [hr i, show l i = 0 by omega]
    · simp [hdvd]

private lemma sum_coeff_prod_divisorFactorSeries {k : ℕ} (ε : ℤˣ) (S : Finset (Fin k → ℕ))
    (part : ℕ → ℕ) (hpart : ∀ f ∈ S, ∀ i, 1 ≤ part (f i)) (n : ℕ) :
    (∑ f ∈ S, (∏ i : Fin k, divisorFactorSeries ε (part (f i))).coeff n) =
      ∑ p ∈ (S ×ˢ Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
        (fun p ↦ (∑ i : Fin k, part (p.1 i) * p.2 i) = n),
        (ε : ℤ) ^ ((∑ i : Fin k, p.2 i) + k) * ∏ i : Fin k, (p.2 i : ℤ) := by
  rw [Finset.sum_congr rfl fun f hf ↦ coeff_prod_divisorFactorSeries ε (hpart f hf) n,
    Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.sum_filter]

/-- Exact finite product-sum representation of $V_{k,m}^\pm(X)$ in `ℤ⟦X⟧`. -/
theorem vTruncSeries_eq_sum_prod (ε : ℤˣ) (k m : ℕ) :
    vTruncSeries ε k m =
      ∑ f ∈ truncWeaklyIncFinset k m, ∏ i : Fin k, divisorFactorSeries ε (f i) := by
  ext n; rw [coeff_vTruncSeries, map_sum, vTruncCoeff_def, vTruncSupport]
  exact (sum_coeff_prod_divisorFactorSeries ε (truncWeaklyIncFinset k m) id
    (fun f hf i ↦ ((mem_truncWeaklyIncFinset.mp hf).1 i).1) n).symm

/-- Exact finite product-sum representation of $W_{k,m}^\pm(X)$ in `ℤ⟦X⟧`. -/
theorem wTruncSeries_eq_sum_prod (ε : ℤˣ) (k m : ℕ) :
    wTruncSeries ε k m =
      ∑ f ∈ truncWeaklyIncFinset k m, ∏ i : Fin k, divisorFactorSeries ε (2 * f i - 1) := by
  ext n; rw [coeff_wTruncSeries, map_sum, wTruncCoeff_def, wTruncSupport]
  refine (sum_coeff_prod_divisorFactorSeries ε (truncWeaklyIncFinset k m) (fun x ↦ 2 * x - 1)
    (fun f hf i ↦ ?_) n).symm
  have := ((mem_truncWeaklyIncFinset.mp hf).1 i).1; omega

/-- Recurrence expressing $V_{k,m+1}^\pm(X)$ in terms of $V_{j,m}^\pm(X)$ ($0 \le j \le k$). -/
theorem vTruncSeries_succ_right (ε : ℤˣ) (k m : ℕ) :
    vTruncSeries ε k (m + 1) =
      ∑ j ∈ Finset.range (k + 1),
        vTruncSeries ε j m * divisorFactorSeries ε (m + 1) ^ (k - j) := by
  simp_rw [vTruncSeries_eq_sum_prod]
  exact sum_truncWeaklyIncFinset_prod_succ_right (divisorFactorSeries ε) k m

/-- Recurrence expressing $W_{k,m+1}^\pm(X)$ in terms of $W_{j,m}^\pm(X)$ ($0 \le j \le k$). -/
theorem wTruncSeries_succ_right (ε : ℤˣ) (k m : ℕ) :
    wTruncSeries ε k (m + 1) =
      ∑ j ∈ Finset.range (k + 1),
        wTruncSeries ε j m * divisorFactorSeries ε (2 * m + 1) ^ (k - j) := by
  simp_rw [wTruncSeries_eq_sum_prod]
  simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using
    sum_truncWeaklyIncFinset_prod_succ_right (fun r ↦ divisorFactorSeries ε (2 * r - 1)) k m

/-! ### Worked partition examples via structural recurrence reduction -/

private def rangeSum : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | i + 1, g => rangeSum i g + g i

private lemma sum_range_eq_rangeSum (g : ℕ → ℤ) : ∀ M, (∑ j ∈ Finset.range M, g j) = rangeSum M g
  | 0 => rfl
  | i + 1 => by rw [Finset.sum_range_succ, sum_range_eq_rangeSum]; rfl

private def partStep (part : ℕ → ℕ) (s : ℤ) (prev : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | m + 1, n =>
      partStep part s prev m n +
        rangeSum (n + 1) fun i ↦
          (if 1 ≤ part (m + 1) ∧ part (m + 1) ∣ i then
            s ^ (i / part (m + 1) + 1) * ((i / part (m + 1) : ℕ) : ℤ) else 0) *
            prev (m + 1) (n - i)

private def partTruncRec (part : ℕ → ℕ) (s : ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, n => if n = 0 then 1 else 0
  | k + 1, m, n => partStep part s (partTruncRec part s k) m n

private lemma coeff_prod_eq_partTruncRec (ε : ℤˣ) (part : ℕ → ℕ) :
    ∀ k m n : ℕ,
      (∑ f ∈ truncWeaklyIncFinset k m, ∏ i : Fin k, divisorFactorSeries ε (part (f i))).coeff n =
        partTruncRec part (ε : ℤ) k m n
  | 0, _, n => by simp [partTruncRec, PowerSeries.coeff_one]
  | _ + 1, 0, _ => by simp [partTruncRec, partStep]
  | k + 1, m + 1, n => by
      rw [sum_truncWeaklyIncFinset_prod_succ_succ (fun r ↦ divisorFactorSeries ε (part r)) k m,
        map_add, coeff_prod_eq_partTruncRec ε part (k + 1) m n, mul_comm, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          fun i j ↦ (divisorFactorSeries ε (part (m + 1))).coeff i *
            (∑ f ∈ truncWeaklyIncFinset k (m + 1),
              ∏ idx : Fin k, divisorFactorSeries ε (part (f idx))).coeff j]
      simp_rw [coeff_divisorFactorSeries, coeff_prod_eq_partTruncRec ε part k (m + 1)]
      rw [sum_range_eq_rangeSum]; rfl

/-- Worked example $v_3^+(5) = 27$. -/
theorem vCoeff_one_three_five : vCoeff 1 3 5 = 27 := by
  rw [← vTruncCoeff_eq_vCoeff_of_le 1 (le_refl 5), ← coeff_vTruncSeries, vTruncSeries_eq_sum_prod]
  have h := coeff_prod_eq_partTruncRec 1 id 3 5 5
  rw [Units.val_one] at h; exact h.trans rfl

/-- Worked example $v_3^-(5) = 19$. -/
theorem vCoeff_neg_one_three_five : vCoeff (-1) 3 5 = 19 := by
  rw [← vTruncCoeff_eq_vCoeff_of_le (-1) (le_refl 5), ← coeff_vTruncSeries,
    vTruncSeries_eq_sum_prod]
  have h := coeff_prod_eq_partTruncRec (-1) id 3 5 5
  rw [Units.val_neg, Units.val_one] at h; exact h.trans rfl

/-- Worked example $w_3^+(5) = 22$. -/
theorem wCoeff_one_three_five : wCoeff 1 3 5 = 22 := by
  rw [← wTruncCoeff_eq_wCoeff_of_lt 1 (m := 3) (by decide), ← coeff_wTruncSeries,
    wTruncSeries_eq_sum_prod]
  have h := coeff_prod_eq_partTruncRec 1 (fun r ↦ 2 * r - 1) 3 3 5
  rw [Units.val_one] at h; exact h.trans rfl

/-! ### Reusable formal-to-analytic evaluation predicate `HasEvalAt` and identity theorem -/

section EvalAPI

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Formal-to-analytic evaluation predicate: `F : ℤ⟦X⟧` evaluates absolutely at `q : 𝕜` to `val`. -/
def HasEvalAt (F : ℤ⟦X⟧) (q val : 𝕜) : Prop :=
  Summable (fun n : ℕ ↦ ‖(F.coeff n : 𝕜) * q ^ n‖) ∧
    HasSum (fun n : ℕ ↦ (F.coeff n : 𝕜) * q ^ n) val

lemma hasEvalAt_def (F : ℤ⟦X⟧) (q val : 𝕜) :
    HasEvalAt F q val = (Summable (fun n : ℕ ↦ ‖(F.coeff n : 𝕜) * q ^ n‖) ∧
      HasSum (fun n : ℕ ↦ (F.coeff n : 𝕜) * q ^ n) val) := rfl

@[simp, grind =] theorem hasEvalAt_iff {F : ℤ⟦X⟧} {q val : 𝕜} :
    HasEvalAt F q val ↔ Summable (fun n : ℕ ↦ ‖(F.coeff n : 𝕜) * q ^ n‖) ∧
      HasSum (fun n : ℕ ↦ (F.coeff n : 𝕜) * q ^ n) val := Iff.rfl

namespace HasEvalAt

/-- Absolute summability of the evaluated series from `HasEvalAt`. -/
theorem summable_norm {F : ℤ⟦X⟧} {q val : 𝕜} (h : HasEvalAt F q val) :
    Summable fun n : ℕ ↦ ‖(F.coeff n : 𝕜) * q ^ n‖ := h.1
/-- Summability of the evaluated series from `HasEvalAt`. -/
theorem summable {F : ℤ⟦X⟧} {q val : 𝕜} (h : HasEvalAt F q val) :
    Summable fun n : ℕ ↦ (F.coeff n : 𝕜) * q ^ n := h.2.summable
/-- `HasSum` witness of the evaluated series from `HasEvalAt`. -/
theorem hasSum {F : ℤ⟦X⟧} {q val : 𝕜} (h : HasEvalAt F q val) :
    HasSum (fun n : ℕ ↦ (F.coeff n : 𝕜) * q ^ n) val := h.2
/-- `tsum` evaluation formula from `HasEvalAt`. -/
theorem tsum_eq {F : ℤ⟦X⟧} {q val : 𝕜} (h : HasEvalAt F q val) :
    (∑' n : ℕ, (F.coeff n : 𝕜) * q ^ n) = val := h.2.tsum_eq
/-- Uniqueness of the analytic evaluation value at `q : 𝕜`. -/
theorem unique {F : ℤ⟦X⟧} {q val₁ val₂ : 𝕜}
    (h₁ : HasEvalAt F q val₁) (h₂ : HasEvalAt F q val₂) : val₁ = val₂ := h₁.2.unique h₂.2

/-- Evaluation of the monomial power series `X ^ k` at `q : 𝕜`. -/
theorem X_pow (k : ℕ) (q : 𝕜) : HasEvalAt (PowerSeries.X ^ k) q (q ^ k) := by
  refine ⟨summable_of_ne_finset_zero (s := {k}) fun n hn ↦ ?_, ?_⟩
  · rw [Finset.mem_singleton] at hn; simp [PowerSeries.coeff_X_pow, hn]
  · convert hasSum_single k (f := fun n : ℕ ↦ ((PowerSeries.X ^ k : ℤ⟦X⟧).coeff n : 𝕜) * q ^ n)
      (fun n hn ↦ by simp [PowerSeries.coeff_X_pow, hn]) using 1
    simp [PowerSeries.coeff_X_pow]
/-- Evaluation of the indeterminate `X` at `q : 𝕜`. -/
theorem X (q : 𝕜) : HasEvalAt PowerSeries.X q q := by simpa only [pow_one] using X_pow 1 q
/-- Evaluation of the formal power series `1` at `q : 𝕜`. -/
theorem one (q : 𝕜) : HasEvalAt 1 q (1 : 𝕜) := by simpa only [pow_zero] using X_pow 0 q
/-- Integer scalar multiplication of a power-series evaluation at `q : 𝕜`. -/
theorem int_smul (c : ℤ) {F : ℤ⟦X⟧} {q v : 𝕜} (hF : HasEvalAt F q v) :
    HasEvalAt (c • F) q ((c : 𝕜) * v) := by
  refine ⟨(hF.1.mul_left ‖(c : 𝕜)‖).congr fun n ↦ by simp [mul_assoc, norm_mul], ?_⟩
  convert hF.2.mul_left (c : 𝕜) using 1; ext n; simp [mul_assoc]
/-- Evaluation of a constant integer power series `PowerSeries.C c` at `q : 𝕜`. -/
theorem const (c : ℤ) (q : 𝕜) : HasEvalAt (PowerSeries.C c) q (c : 𝕜) := by
  have h := int_smul c (one q); have hc1 : c • (1 : ℤ⟦X⟧) = PowerSeries.C c := by simp
  rwa [hc1, mul_one] at h
/-- Evaluation of the formal power series `0` at `q : 𝕜`. -/
theorem zero (q : 𝕜) : HasEvalAt 0 q (0 : 𝕜) := by
  have h := const 0 q; rwa [map_zero, Int.cast_zero] at h
/-- Sum of two power-series evaluations at `q : 𝕜`. -/
theorem add {F G : ℤ⟦X⟧} {q v₁ v₂ : 𝕜} (hF : HasEvalAt F q v₁) (hG : HasEvalAt G q v₂) :
    HasEvalAt (F + G) q (v₁ + v₂) := by
  refine ⟨(hF.1.add hG.1).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_, ?_⟩
  · simp only [map_add, Int.cast_add, add_mul]; exact norm_add_le _ _
  · convert hF.2.add hG.2 using 1; ext n; simp [add_mul]
/-- Negation of a power-series evaluation at `q : 𝕜`. -/
theorem neg {F : ℤ⟦X⟧} {q v : 𝕜} (hF : HasEvalAt F q v) : HasEvalAt (-F) q (-v) := by
  refine ⟨hF.1.congr fun n ↦ by simp, ?_⟩; convert hF.2.neg using 1; ext n; simp
/-- Difference of two power-series evaluations at `q : 𝕜`. -/
theorem sub {F G : ℤ⟦X⟧} {q v₁ v₂ : 𝕜} (hF : HasEvalAt F q v₁) (hG : HasEvalAt G q v₂) :
    HasEvalAt (F - G) q (v₁ - v₂) := by rw [sub_eq_add_neg, sub_eq_add_neg]; exact hF.add hG.neg

/-- Cauchy product of two absolutely convergent power-series evaluations at `q : 𝕜`. -/
theorem mul {F G : ℤ⟦X⟧} {q v₁ v₂ : 𝕜} (hF : HasEvalAt F q v₁) (hG : HasEvalAt G q v₂) :
    HasEvalAt (F * G) q (v₁ * v₂) := by
  let a : ℕ → 𝕜 := fun n ↦ (F.coeff n : 𝕜) * q ^ n
  let b : ℕ → 𝕜 := fun n ↦ (G.coeff n : 𝕜) * q ^ n
  have hterm : ∀ n : ℕ, ((F * G).coeff n : 𝕜) * q ^ n =
      ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2 := fun n ↦ by
    rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hkl, pow_add, Int.cast_mul]; dsimp only [a, b]; ring
  refine ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm hF.1 hG.1).congr
    fun n ↦ congrArg norm (hterm n).symm, ?_⟩
  have hsum_ab := summable_sum_mul_antidiagonal_of_summable_norm' hF.1 hF.summable hG.1 hG.summable
  have htsum :=
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm' hF.1 hF.summable hG.1 hG.summable
  rw [hF.tsum_eq, hG.tsum_eq] at htsum
  exact (htsum ▸ hsum_ab.hasSum).congr_fun hterm

/-- Power of a power-series evaluation at `q : 𝕜`. -/
theorem pow {F : ℤ⟦X⟧} {q v : 𝕜} (hF : HasEvalAt F q v) (k : ℕ) :
    HasEvalAt (F ^ k) q (v ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact one q
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hF

/-- Finite sum of power-series evaluations at `q : 𝕜`. -/
theorem finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℤ⟦X⟧} {v : ι → 𝕜} {q : 𝕜}
    (h : ∀ i ∈ s, HasEvalAt (F i) q (v i)) :
    HasEvalAt (∑ i ∈ s, F i) q (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero q
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Finite product of power-series evaluations at `q : 𝕜`. -/
theorem finset_prod {ι : Type*} (s : Finset ι) {F : ι → ℤ⟦X⟧} {v : ι → 𝕜} {q : 𝕜}
    (h : ∀ i ∈ s, HasEvalAt (F i) q (v i)) :
    HasEvalAt (∏ i ∈ s, F i) q (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact one q
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Evaluation of `PowerSeries.expand p hp F` at `q` from the evaluation of `F` at `q ^ p`. -/
theorem expand {F : ℤ⟦X⟧} {p : ℕ} (hp : p ≠ 0) {q v : 𝕜} (hF : HasEvalAt F (q ^ p) v) :
    HasEvalAt (PowerSeries.expand p hp F) q v := by
  let g : ℕ → 𝕜 := fun n ↦ ((PowerSeries.expand p hp F).coeff n : 𝕜) * q ^ n
  have hinj : Function.Injective (fun m : ℕ ↦ p * m) := mul_right_injective₀ hp
  have hcomp : ∀ m : ℕ, g (p * m) = (F.coeff m : 𝕜) * (q ^ p) ^ m := fun m ↦ by
    dsimp only [g]; rw [PowerSeries.coeff_expand_mul, pow_mul]
  have hzero : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ ↦ p * m) → g n = 0 := fun n hn ↦ by
    dsimp only [g]
    rw [PowerSeries.coeff_expand_of_not_dvd p hp F (fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩),
      Int.cast_zero, zero_mul]
  exact ⟨(hinj.summable_iff (f := fun n ↦ ‖g n‖) fun n hn ↦ by simp [hzero n hn]).mp
      (hF.1.congr fun m ↦ by dsimp only [Function.comp_def]; rw [hcomp m]),
    (hinj.hasSum_iff (f := g) hzero).mp (hF.2.congr_fun hcomp)⟩

/-- Evaluation of `PowerSeries.rescale a F` at `q` from the evaluation of `F` at `(a : 𝕜) * q`. -/
theorem rescale (a : ℤ) {F : ℤ⟦X⟧} {q v : 𝕜} (hF : HasEvalAt F ((a : 𝕜) * q) v) :
    HasEvalAt (PowerSeries.rescale a F) q v := by
  have hterm : ∀ n : ℕ,
      ((PowerSeries.rescale a F).coeff n : 𝕜) * q ^ n = (F.coeff n : 𝕜) * ((a : 𝕜) * q) ^ n :=
    fun n ↦ by rw [PowerSeries.coeff_rescale, Int.cast_mul, Int.cast_pow, mul_pow]; ring
  exact ⟨hF.1.congr fun n ↦ congrArg norm (hterm n).symm, hF.2.congr_fun hterm⟩

/-- Countable Fubini bridge for `HasEvalAt` wrapping `hasSum_eval_intPowerSeries_of_hasSum`. -/
theorem series_hasSum [CompleteSpace 𝕜] {f : ℕ → ℤ⟦X⟧} {g : ℤ⟦X⟧} {v : ℕ → 𝕜} {q : 𝕜}
    (hfg : HasSum f g) (hf : ∀ k, HasEvalAt (f k) q (v k))
    (hsum : Summable fun p : ℕ × ℕ ↦ ‖((f p.1).coeff p.2 : 𝕜) * q ^ p.2‖) :
    HasEvalAt g q (∑' k : ℕ, v k) ∧ HasSum v (∑' n : ℕ, (g.coeff n : 𝕜) * q ^ n) := by
  obtain ⟨_, hg_summable, hrow⟩ := hasSum_eval_intPowerSeries_of_hasSum hfg hsum
  have hv_hasSum : HasSum v (∑' n : ℕ, (g.coeff n : 𝕜) * q ^ n) :=
    hrow.congr_fun fun k ↦ ((hf k).tsum_eq).symm
  have hgnorm : Summable fun n : ℕ ↦ ‖(g.coeff n : 𝕜) * q ^ n‖ := by
    refine hsum.prod_symm.prod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hn := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hfg n
    have hmem : ({g.coeff n} : Set ℤ) ∈ nhds (g.coeff n) := isOpen_discrete _ |>.mem_nhds rfl
    obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp (hn.eventually hmem)
    rw [← show (∑ k ∈ s, (f k).coeff n) = g.coeff n from hs s le_rfl, Int.cast_sum, Finset.sum_mul]
    exact (norm_sum_le s _).trans
      ((hsum.prod_symm.prod_factor n).sum_le_tsum s fun _ _ ↦ norm_nonneg _)
  exact ⟨⟨hgnorm, hv_hasSum.tsum_eq.symm ▸ hg_summable.hasSum⟩, hv_hasSum⟩

end HasEvalAt

end EvalAPI

/-- Real-interval identity theorem for integer formal power series: if `F, G : ℤ⟦X⟧` evaluate to a
common real value at every `q ∈ (0, δ)` for some `δ > 0`, then `F = G`. -/
theorem eq_of_hasEvalAt_real_Ioo {F G : ℤ⟦X⟧} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ q ∈ Set.Ioo 0 δ, ∃ v : ℝ, HasEvalAt F q v ∧ HasEvalAt G q v) : F = G := by
  let D : ℤ⟦X⟧ := F - G
  have hD : ∀ q ∈ Set.Ioo 0 δ, HasEvalAt D q 0 := fun q hq ↦ by
    obtain ⟨v, hFq, hGq⟩ := h q hq; have hd := hFq.sub hGq; rwa [sub_self] at hd
  have hcoeff : ∀ n : ℕ, D.coeff n = 0 := fun n ↦ by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      let q₀ : ℝ := δ / 2
      have hq₀_pos : 0 < q₀ := by positivity
      have htail_q₀ : Summable fun j : ℕ ↦ ‖(D.coeff (n + 1 + j) : ℝ) * q₀ ^ (n + 1 + j)‖ :=
        ((summable_nat_add_iff (n + 1)).mpr
          (hD q₀ ⟨hq₀_pos, by dsimp [q₀]; linarith⟩).summable_norm).congr
          fun j ↦ by rw [Nat.add_comm j (n + 1)]
      let C : ℝ := ∑' j : ℕ, ‖(D.coeff (n + 1 + j) : ℝ) * q₀ ^ (n + 1 + j)‖
      have hC_nonneg : 0 ≤ C := tsum_nonneg fun _ ↦ norm_nonneg _
      let q : ℝ := min (q₀ / 2) (q₀ ^ (n + 1) / (2 * (C + 1)))
      have hq_pos : 0 < q := lt_min (by positivity) (by positivity)
      have hq_le_q₀ : q ≤ q₀ := (min_le_left _ _).trans (by linarith)
      have hDq := (hD q ⟨hq_pos, (min_le_left _ _).trans_lt (by dsimp [q₀]; linarith)⟩).hasSum
      have hDq' : HasSum (fun k : ℕ ↦ (D.coeff k : ℝ) * q ^ k)
          (0 + ∑ i ∈ Finset.range n, (D.coeff i : ℝ) * q ^ i) := by
        rwa [Finset.sum_eq_zero fun i hi ↦ by simp [ih i (Finset.mem_range.mp hi)], add_zero]
      have hshift : HasSum (fun k : ℕ ↦ (D.coeff (k + n) : ℝ) * q ^ (k + n))
          (-((D.coeff n : ℝ) * q ^ n) +
            ∑ i ∈ Finset.range 1, (D.coeff (i + n) : ℝ) * q ^ (i + n)) := by
        simpa [Finset.sum_range_one] using
          (hasSum_nat_add_iff (f := fun k ↦ (D.coeff k : ℝ) * q ^ k) n).mpr hDq'
      have hshift1 : HasSum (fun j : ℕ ↦ (D.coeff (n + 1 + j) : ℝ) * q ^ (n + 1 + j))
          (-((D.coeff n : ℝ) * q ^ n)) :=
        ((hasSum_nat_add_iff (f := fun k ↦ (D.coeff (k + n) : ℝ) * q ^ (k + n)) 1).mpr
          hshift).congr_fun fun j ↦ by rw [show n + 1 + j = j + 1 + n by omega]
      have hbound_term : ∀ j : ℕ, ‖(D.coeff (n + 1 + j) : ℝ) * q ^ (n + 1 + j)‖ ≤
          (q ^ (n + 1) / q₀ ^ (n + 1)) * ‖(D.coeff (n + 1 + j) : ℝ) * q₀ ^ (n + 1 + j)‖ := by
        intro j
        rw [norm_mul, norm_pow, Real.norm_of_nonneg hq_pos.le, norm_mul, norm_pow,
          Real.norm_of_nonneg hq₀_pos.le]
        have hqj : q ^ (n + 1 + j) ≤ (q ^ (n + 1) / q₀ ^ (n + 1)) * q₀ ^ (n + 1 + j) := by
          rw [pow_add q (n + 1) j, pow_add q₀ (n + 1) j, ← mul_assoc,
            div_mul_cancel₀ _ (pow_ne_zero _ hq₀_pos.ne')]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_pos.le hq_le_q₀ j)
            (pow_nonneg hq_pos.le _)
        exact (mul_le_mul_of_nonneg_left hqj (norm_nonneg _)).trans_eq (by ring)
      have htail_q : Summable fun j : ℕ ↦ ‖(D.coeff (n + 1 + j) : ℝ) * q ^ (n + 1 + j)‖ :=
        (htail_q₀.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_term
      have hnorm_le : ‖-((D.coeff n : ℝ) * q ^ n)‖ ≤ (q ^ (n + 1) / q₀ ^ (n + 1)) * C := by
        rw [← hshift1.tsum_eq]
        exact (norm_tsum_le_tsum_norm htail_q).trans
          ((Summable.tsum_le_tsum hbound_term htail_q (htail_q₀.mul_left _)).trans_eq tsum_mul_left)
      rw [norm_neg, norm_mul, norm_pow, Real.norm_of_nonneg hq_pos.le] at hnorm_le
      have hcancel : ‖(D.coeff n : ℝ)‖ ≤ (q / q₀ ^ (n + 1)) * C :=
        le_of_mul_le_mul_right (hnorm_le.trans_eq (by rw [pow_succ]; ring)) (pow_pos hq_pos n)
      have hq_div : q / q₀ ^ (n + 1) ≤ 1 / (2 * (C + 1)) := by
        rw [div_le_iff₀ (pow_pos hq₀_pos (n + 1)), one_div_mul_eq_div]; exact min_le_right _ _
      have hlt_one : ‖(D.coeff n : ℝ)‖ < 1 :=
        hcancel.trans_lt (((mul_le_mul_of_nonneg_right hq_div hC_nonneg).trans_eq
          (one_div_mul_eq_div _ _)).trans_lt (by rw [div_lt_one (by positivity)]; linarith))
      rw [Real.norm_eq_abs, ← Int.cast_abs] at hlt_one
      have ⟨h1, h2⟩ := abs_lt.mp (show |D.coeff n| < 1 by exact_mod_cast hlt_one); omega
  ext n; simpa [D, sub_eq_zero] using hcoeff n

/-! ### Analytic MacMahon-type $q$-series on normed fields -/

section AnalyticSeries

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Analytic MacMahon $q$-series $A_k^\pm(q)$ (`ε = 1` for `+`, `ε = -1` for `-`). -/
noncomputable def macMahonA (ε : ℤˣ) (k : ℕ) (q : 𝕜) : 𝕜 :=
  ∑' f : StrictlyIncPosTuple k, ∏ i : Fin k, q ^ (f.1 i) / (1 - (ε : 𝕜) * q ^ (f.1 i)) ^ 2
/-- Analytic MacMahon odd-parts $q$-series $C_k^\pm(q)$ (`ε = 1` for `+`, `ε = -1` for `-`). -/
noncomputable def macMahonC (ε : ℤˣ) (k : ℕ) (q : 𝕜) : 𝕜 :=
  ∑' f : StrictlyIncPosTuple k,
    ∏ i : Fin k, q ^ (2 * f.1 i - 1) / (1 - (ε : 𝕜) * q ^ (2 * f.1 i - 1)) ^ 2
/-- Analytic weakly increasing MacMahon-type $q$-series $V_k^\pm(q)$. -/
noncomputable def macMahonV (ε : ℤˣ) (k : ℕ) (q : 𝕜) : 𝕜 :=
  ∑' f : WeaklyIncPosTuple k, ∏ i : Fin k, q ^ (f.1 i) / (1 - (ε : 𝕜) * q ^ (f.1 i)) ^ 2
/-- Analytic weakly increasing odd-parts MacMahon-type $q$-series $W_k^\pm(q)$. -/
noncomputable def macMahonW (ε : ℤˣ) (k : ℕ) (q : 𝕜) : 𝕜 :=
  ∑' f : WeaklyIncPosTuple k,
    ∏ i : Fin k, q ^ (2 * f.1 i - 1) / (1 - (ε : 𝕜) * q ^ (2 * f.1 i - 1)) ^ 2
/-- Truncated analytic MacMahon-type $q$-series $V_{k,m}^\pm(q)$. -/
noncomputable def macMahonVTrunc (ε : ℤˣ) (k m : ℕ) (q : 𝕜) : 𝕜 :=
  ∑ f ∈ truncWeaklyIncFinset k m, ∏ i : Fin k, q ^ (f i) / (1 - (ε : 𝕜) * q ^ (f i)) ^ 2
/-- Truncated analytic odd-parts MacMahon-type $q$-series $W_{k,m}^\pm(q)$. -/
noncomputable def macMahonWTrunc (ε : ℤˣ) (k m : ℕ) (q : 𝕜) : 𝕜 :=
  ∑ f ∈ truncWeaklyIncFinset k m,
    ∏ i : Fin k, q ^ (2 * f i - 1) / (1 - (ε : 𝕜) * q ^ (2 * f i - 1)) ^ 2

lemma macMahonA_def (ε : ℤˣ) (k : ℕ) (q : 𝕜) :
    macMahonA ε k q = ∑' f : StrictlyIncPosTuple k,
      ∏ i : Fin k, q ^ (f.1 i) / (1 - (ε : 𝕜) * q ^ (f.1 i)) ^ 2 := rfl
lemma macMahonC_def (ε : ℤˣ) (k : ℕ) (q : 𝕜) :
    macMahonC ε k q = ∑' f : StrictlyIncPosTuple k,
      ∏ i : Fin k, q ^ (2 * f.1 i - 1) / (1 - (ε : 𝕜) * q ^ (2 * f.1 i - 1)) ^ 2 := rfl
lemma macMahonV_def (ε : ℤˣ) (k : ℕ) (q : 𝕜) :
    macMahonV ε k q = ∑' f : WeaklyIncPosTuple k,
      ∏ i : Fin k, q ^ (f.1 i) / (1 - (ε : 𝕜) * q ^ (f.1 i)) ^ 2 := rfl
lemma macMahonW_def (ε : ℤˣ) (k : ℕ) (q : 𝕜) :
    macMahonW ε k q = ∑' f : WeaklyIncPosTuple k,
      ∏ i : Fin k, q ^ (2 * f.1 i - 1) / (1 - (ε : 𝕜) * q ^ (2 * f.1 i - 1)) ^ 2 := rfl
lemma macMahonVTrunc_def (ε : ℤˣ) (k m : ℕ) (q : 𝕜) :
    macMahonVTrunc ε k m q = ∑ f ∈ truncWeaklyIncFinset k m,
      ∏ i : Fin k, q ^ (f i) / (1 - (ε : 𝕜) * q ^ (f i)) ^ 2 := rfl
lemma macMahonWTrunc_def (ε : ℤˣ) (k m : ℕ) (q : 𝕜) :
    macMahonWTrunc ε k m q = ∑ f ∈ truncWeaklyIncFinset k m,
      ∏ i : Fin k, q ^ (2 * f i - 1) / (1 - (ε : 𝕜) * q ^ (2 * f i - 1)) ^ 2 := rfl

private instance instUniqueStrictlyIncPosTupleZero : Unique (StrictlyIncPosTuple 0) where
  default := ⟨Fin.elim0, ⟨fun i ↦ i.elim0, Subsingleton.strictMono Fin.elim0⟩⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

private instance instUniqueWeaklyIncPosTupleZero : Unique (WeaklyIncPosTuple 0) where
  default := ⟨Fin.elim0, ⟨fun i ↦ i.elim0, Subsingleton.monotone Fin.elim0⟩⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

@[simp, grind =] theorem macMahonA_zero (ε : ℤˣ) (q : 𝕜) : macMahonA ε 0 q = 1 := by
  rw [macMahonA_def, tsum_fintype, Finset.univ_unique]; simp
@[simp, grind =] theorem macMahonC_zero (ε : ℤˣ) (q : 𝕜) : macMahonC ε 0 q = 1 := by
  rw [macMahonC_def, tsum_fintype, Finset.univ_unique]; simp
@[simp, grind =] theorem macMahonV_zero (ε : ℤˣ) (q : 𝕜) : macMahonV ε 0 q = 1 := by
  rw [macMahonV_def, tsum_fintype, Finset.univ_unique]; simp
@[simp, grind =] theorem macMahonW_zero (ε : ℤˣ) (q : 𝕜) : macMahonW ε 0 q = 1 := by
  rw [macMahonW_def, tsum_fintype, Finset.univ_unique]; simp
@[simp, grind =] theorem macMahonVTrunc_zero_left (ε : ℤˣ) (m : ℕ) (q : 𝕜) :
    macMahonVTrunc ε 0 m q = 1 := by simp [macMahonVTrunc_def]
@[simp, grind =] theorem macMahonWTrunc_zero_left (ε : ℤˣ) (m : ℕ) (q : 𝕜) :
    macMahonWTrunc ε 0 m q = 1 := by simp [macMahonWTrunc_def]

/-- Boundary evaluation of $V_{k,0}^\pm(q)$ across all $k \in \mathbb{N}$. -/
theorem macMahonVTrunc_zero_right (ε : ℤˣ) (k : ℕ) (q : 𝕜) :
    macMahonVTrunc ε k 0 q = if k = 0 then 1 else 0 := by
  rcases k with _ | k <;> simp [macMahonVTrunc_def]

/-- Boundary evaluation of $W_{k,0}^\pm(q)$ across all $k \in \mathbb{N}$. -/
theorem macMahonWTrunc_zero_right (ε : ℤˣ) (k : ℕ) (q : 𝕜) :
    macMahonWTrunc ε k 0 q = if k = 0 then 1 else 0 := by
  rcases k with _ | k <;> simp [macMahonWTrunc_def]

/-- Factored-numerator representation of $V_k^+(q)$. -/
theorem macMahonV_one_eq (k : ℕ) (q : 𝕜) :
    macMahonV 1 k q =
      ∑' f : WeaklyIncPosTuple k,
        q ^ (∑ i : Fin k, f.1 i) / ∏ i : Fin k, (1 - q ^ (f.1 i)) ^ 2 := by
  rw [macMahonV_def]
  exact tsum_congr fun _ ↦ by simp [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]

/-- Factored-numerator representation of $W_k^+(q)$. -/
theorem macMahonW_one_eq (k : ℕ) (q : 𝕜) :
    macMahonW 1 k q =
      ∑' f : WeaklyIncPosTuple k,
        q ^ (2 * (∑ i : Fin k, f.1 i) - k) / ∏ i : Fin k, (1 - q ^ (2 * f.1 i - 1)) ^ 2 := by
  rw [macMahonW_def]
  refine tsum_congr fun f ↦ ?_
  have hk : k = ∑ _ : Fin k, 1 := by simp
  have hadd : (∑ i : Fin k, (2 * f.1 i - 1)) + k = 2 * ∑ i : Fin k, f.1 i := by
    calc
      (∑ i : Fin k, (2 * f.1 i - 1)) + k
          = (∑ i : Fin k, (2 * f.1 i - 1)) + ∑ _ : Fin k, 1 := congrArg _ hk
      _ = ∑ i : Fin k, 2 * f.1 i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by have := f.2.1 i; omega
      _ = 2 * ∑ i : Fin k, f.1 i := (Finset.mul_sum _ _ _).symm
  simp [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    show (∑ i : Fin k, (2 * f.1 i - 1)) = 2 * (∑ i : Fin k, f.1 i) - k by omega]

/-- Analytic recurrence expressing $V_{k,m+1}^\pm(q)$ in terms of $V_{j,m}^\pm(q)$. -/
theorem macMahonVTrunc_succ_right (ε : ℤˣ) (k m : ℕ) (q : 𝕜) :
    macMahonVTrunc ε k (m + 1) q =
      ∑ j ∈ Finset.range (k + 1),
        macMahonVTrunc ε j m q *
          (q ^ (m + 1) / (1 - (ε : 𝕜) * q ^ (m + 1)) ^ 2) ^ (k - j) :=
  sum_truncWeaklyIncFinset_prod_succ_right (fun r ↦ q ^ r / (1 - (ε : 𝕜) * q ^ r) ^ 2) k m

/-- Analytic recurrence expressing $W_{k,m+1}^\pm(q)$ in terms of $W_{j,m}^\pm(q)$. -/
theorem macMahonWTrunc_succ_right (ε : ℤˣ) (k m : ℕ) (q : 𝕜) :
    macMahonWTrunc ε k (m + 1) q =
      ∑ j ∈ Finset.range (k + 1),
        macMahonWTrunc ε j m q *
          (q ^ (2 * m + 1) / (1 - (ε : 𝕜) * q ^ (2 * m + 1)) ^ 2) ^ (k - j) := by
  simp_rw [macMahonWTrunc_def]
  rw [sum_truncWeaklyIncFinset_prod_succ_right
    (fun r ↦ q ^ (2 * r - 1) / (1 - (ε : 𝕜) * q ^ (2 * r - 1)) ^ 2) k m,
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega]

/-! ### Tuple norm summability, $m \to \infty$ limits, and generating-function identities -/

private lemma norm_int_unit (ε : ℤˣ) : ‖((ε : ℤ) : 𝕜)‖ = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

private lemma norm_factor_le {q : 𝕜} (hq : ‖q‖ < 1) (ε : ℤˣ) {r : ℕ} (hr : 1 ≤ r) :
    ‖q ^ r / (1 - (ε : 𝕜) * q ^ r) ^ 2‖ ≤ (1 / (1 - ‖q‖) ^ 2) * ‖q‖ ^ r := by
  have hqr_le : ‖q‖ ^ r ≤ ‖q‖ := by simpa using pow_le_pow_of_le_one (norm_nonneg q) hq.le hr
  have hnorm_mul : ‖(ε : 𝕜) * q ^ r‖ = ‖q‖ ^ r := by rw [norm_mul, norm_int_unit, one_mul, norm_pow]
  have hden_pos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hden_le : 1 - ‖q‖ ≤ ‖1 - (ε : 𝕜) * q ^ r‖ := by
    have htri : (1 : ℝ) ≤ ‖1 - (ε : 𝕜) * q ^ r‖ + ‖(ε : 𝕜) * q ^ r‖ := by
      simpa using norm_add_le (1 - (ε : 𝕜) * q ^ r) ((ε : 𝕜) * q ^ r)
    linarith
  rw [norm_div, norm_pow, norm_pow, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg q) r) (pow_pos hden_pos 2)
    (pow_le_pow_left₀ hden_pos.le hden_le 2)

private lemma summable_pi_fin_prod {g : ℕ → ℝ} (hg0 : ∀ n, 0 ≤ g n) (hg : Summable g) :
    ∀ k : ℕ, Summable fun f : Fin k → ℕ ↦ ∏ i : Fin k, g (f i)
  | 0 => (hasSum_fintype _).summable
  | k + 1 => by
      have ih := summable_pi_fin_prod hg0 hg k
      have hprod : Summable fun p : ℕ × (Fin k → ℕ) ↦ g p.1 * ∏ i : Fin k, g (p.2 i) :=
        Summable.mul_of_nonneg hg ih hg0 fun f ↦ Finset.prod_nonneg fun i _ ↦ hg0 (f i)
      let e : (ℕ × (Fin k → ℕ)) ≃ (Fin (k + 1) → ℕ) := Fin.consEquiv fun _ : Fin (k + 1) ↦ ℕ
      exact e.summable_iff.mp (hprod.congr fun p ↦ by simp [e, Fin.prod_univ_succ])

private lemma summable_pi_geom_majorant (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun f : Fin k → ℕ ↦ ∏ i : Fin k, ((1 / (1 - ‖q‖) ^ 2) * ‖q‖ ^ (f i)) := by
  have hpos : 0 ≤ 1 / (1 - ‖q‖) ^ 2 := by have := sub_pos.mpr hq; positivity
  exact summable_pi_fin_prod (fun n ↦ mul_nonneg hpos (pow_nonneg (norm_nonneg q) n))
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _) k

private lemma summable_norm_tuple_prod {k : ℕ} {P : (Fin k → ℕ) → Prop}
    (hP1 : ∀ f, P f → ∀ i, 1 ≤ f i) (part : ℕ → ℕ) (hpart : ∀ x, 1 ≤ x → x ≤ part x)
    (ε : ℤˣ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun f : {f : Fin k → ℕ // P f} ↦
      ‖∏ i : Fin k, q ^ part (f.1 i) / (1 - (ε : 𝕜) * q ^ part (f.1 i)) ^ 2‖ := by
  refine ((summable_pi_geom_majorant k hq).subtype _).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun f ↦ ?_
  dsimp only [Function.comp_def]; rw [norm_prod]; gcongr with i
  have h1 := hP1 f.1 f.2 i
  have h2 := hpart (f.1 i) h1
  have : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  exact (norm_factor_le hq ε (h1.trans h2)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg q) hq.le h2) (by positivity))

/-- Absolute summability of the tuple terms defining $A_k^\pm(q)$ for $\lVert q \rVert < 1$. -/
theorem summable_norm_macMahonA_term (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun f : StrictlyIncPosTuple k ↦
      ‖∏ i : Fin k, q ^ (f.1 i) / (1 - (ε : 𝕜) * q ^ (f.1 i)) ^ 2‖ :=
  summable_norm_tuple_prod (fun _ hf ↦ hf.1) id (fun _ _ ↦ le_rfl) ε hq
/-- Absolute summability of the tuple terms defining $C_k^\pm(q)$ for $\lVert q \rVert < 1$. -/
theorem summable_norm_macMahonC_term (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun f : StrictlyIncPosTuple k ↦
      ‖∏ i : Fin k, q ^ (2 * f.1 i - 1) / (1 - (ε : 𝕜) * q ^ (2 * f.1 i - 1)) ^ 2‖ :=
  summable_norm_tuple_prod (fun _ hf ↦ hf.1) (fun x ↦ 2 * x - 1) (fun _ _ ↦ by omega) ε hq
/-- Absolute summability of the tuple terms defining $V_k^\pm(q)$ for $\lVert q \rVert < 1$. -/
theorem summable_norm_macMahonV_term (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun f : WeaklyIncPosTuple k ↦
      ‖∏ i : Fin k, q ^ (f.1 i) / (1 - (ε : 𝕜) * q ^ (f.1 i)) ^ 2‖ :=
  summable_norm_tuple_prod (fun _ hf ↦ hf.1) id (fun _ _ ↦ le_rfl) ε hq
/-- Absolute summability of the tuple terms defining $W_k^\pm(q)$ for $\lVert q \rVert < 1$. -/
theorem summable_norm_macMahonW_term (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun f : WeaklyIncPosTuple k ↦
      ‖∏ i : Fin k, q ^ (2 * f.1 i - 1) / (1 - (ε : 𝕜) * q ^ (2 * f.1 i - 1)) ^ 2‖ :=
  summable_norm_tuple_prod (fun _ hf ↦ hf.1) (fun x ↦ 2 * x - 1) (fun _ _ ↦ by omega) ε hq

private lemma tendsto_trunc_weaklyInc [CompleteSpace 𝕜] {k : ℕ} (T : (Fin k → ℕ) → 𝕜)
    (hsum : Summable fun f : WeaklyIncPosTuple k ↦ ‖T f.1‖) :
    Filter.Tendsto (fun m : ℕ ↦ ∑ f ∈ truncWeaklyIncFinset k m, T f) Filter.atTop
      (nhds (∑' f : WeaklyIncPosTuple k, T f.1)) := by
  classical
  let g : ℕ → WeaklyIncPosTuple k → 𝕜 := fun m f ↦ if ∀ i, f.1 i ≤ m then T f.1 else 0
  have hg_sum : ∀ m : ℕ, (∑' f : WeaklyIncPosTuple k, g m f) =
      ∑ f ∈ truncWeaklyIncFinset k m, T f := fun m ↦ by
    let B : Finset (Fin k → ℕ) := Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 m
    let p : (Fin k → ℕ) → Prop := fun f ↦ (∀ i, 1 ≤ f i) ∧ Monotone f
    have hfin : HasSum (g m) (∑ f ∈ B.subtype p, g m f) :=
      hasSum_sum_of_ne_finset_zero fun f hf ↦ by
        rw [Finset.mem_subtype, Fintype.mem_piFinset] at hf
        have hnot : ¬ ∀ i, f.1 i ≤ m := fun hle ↦ hf fun i ↦ Finset.mem_Icc.mpr ⟨f.2.1 i, hle i⟩
        simp [g, hnot]
    rw [hfin.tsum_eq, show (∑ f ∈ B.subtype p, g m f) = ∑ f ∈ B.subtype p, T f.1 from
      Finset.sum_congr rfl fun f hf ↦ by
        rw [Finset.mem_subtype, Fintype.mem_piFinset] at hf
        simp [g, show ∀ i, f.1 i ≤ m from fun i ↦ (Finset.mem_Icc.mp (hf i)).2],
      Finset.sum_subtype_eq_sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext f; simp only [B, p, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
      mem_truncWeaklyIncFinset]
    exact ⟨fun ⟨h, _, hm⟩ ↦ ⟨h, hm⟩, fun ⟨h, hm⟩ ↦ ⟨h, fun i ↦ (h i).1, hm⟩⟩
  simp_rw [← hg_sum]
  refine tendsto_tsum_of_dominated_convergence hsum (fun f ↦ tendsto_const_nhds.congr' ?_)
    (Filter.Eventually.of_forall fun m f ↦ by dsimp only [g]; split_ifs <;> simp)
  filter_upwards [Filter.eventually_ge_atTop (Finset.univ.sup f.1)] with m hm
  simp [g, show ∀ i, f.1 i ≤ m from fun i ↦ (Finset.le_sup (Finset.mem_univ i)).trans hm]

/-- Convergence $V_{k,m}^\pm(q) \to V_k^\pm(q)$ as $m \to \infty$ for $\lVert q \rVert < 1$. -/
theorem tendsto_macMahonVTrunc [CompleteSpace 𝕜] (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun m : ℕ ↦ macMahonVTrunc ε k m q) Filter.atTop (nhds (macMahonV ε k q)) :=
  tendsto_trunc_weaklyInc (fun f ↦ ∏ i : Fin k, q ^ (f i) / (1 - (ε : 𝕜) * q ^ (f i)) ^ 2)
    (summable_norm_macMahonV_term ε k hq)

/-- Convergence $W_{k,m}^\pm(q) \to W_k^\pm(q)$ as $m \to \infty$ for $\lVert q \rVert < 1$. -/
theorem tendsto_macMahonWTrunc [CompleteSpace 𝕜] (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun m : ℕ ↦ macMahonWTrunc ε k m q) Filter.atTop (nhds (macMahonW ε k q)) :=
  tendsto_trunc_weaklyInc
    (fun f ↦ ∏ i : Fin k, q ^ (2 * f i - 1) / (1 - (ε : 𝕜) * q ^ (2 * f i - 1)) ^ 2)
    (summable_norm_macMahonW_term ε k hq)

/-- Analytic evaluation of `divisorFactorSeries ε r` at `q` ($r \ge 1$, $\lVert q \rVert < 1$). -/
theorem hasEvalAt_divisorFactorSeries (ε : ℤˣ) {r : ℕ} (hr : 1 ≤ r) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalAt (divisorFactorSeries ε r) q (q ^ r / (1 - (ε : 𝕜) * q ^ r) ^ 2) := by
  have hbase : ∀ {w : 𝕜}, ‖w‖ < 1 →
      HasEvalAt (divisorFactorSeries ε 1) w (w / (1 - (ε : 𝕜) * w) ^ 2) := fun {w} hw ↦ by
    have hnorm_eq : ‖(ε : 𝕜) * w‖ < 1 := by rw [norm_mul, norm_int_unit, one_mul]; exact hw
    have hgeom := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm_eq).mul_left (ε : 𝕜)
    have he2 : ((ε : ℤ) : 𝕜) ^ 2 = 1 := by rw [← Int.cast_pow, int_units_sq, Int.cast_one]
    have hval : (ε : 𝕜) * (((ε : 𝕜) * w) / (1 - (ε : 𝕜) * w) ^ 2) = w / (1 - (ε : 𝕜) * w) ^ 2 := by
      rw [show (ε : 𝕜) * (((ε : 𝕜) * w) / (1 - (ε : 𝕜) * w) ^ 2) =
        (((ε : ℤ) : 𝕜) ^ 2 * w) / (1 - (ε : 𝕜) * w) ^ 2 by ring, he2, one_mul]
    rw [hval] at hgeom
    have hterm : ∀ n : ℕ, ((divisorFactorSeries ε 1).coeff n : 𝕜) * w ^ n =
        (ε : 𝕜) * ((n : 𝕜) * ((ε : 𝕜) * w) ^ n) := fun n ↦ by
      simp only [coeff_divisorFactorSeries, le_refl, one_dvd, and_self, ↓reduceIte, Nat.div_one]
      push_cast; rw [pow_add, pow_one, mul_pow]; ring
    refine ⟨(summable_norm_pow_mul_geometric_of_norm_lt_one 1 hw).congr fun n ↦ ?_,
      hgeom.congr_fun hterm⟩
    simp only [pow_one, hterm n, norm_mul, norm_int_unit, one_mul, norm_pow]
  have hr0 : r ≠ 0 := by omega
  rw [divisorFactorSeries_eq_expand ε hr0]
  exact HasEvalAt.expand hr0 (hbase (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hr0))

/-- Analytic evaluation of $V_{k,m}^\pm(X)$ at `q` for $\lVert q \rVert < 1$. -/
theorem hasEvalAt_vTruncSeries (ε : ℤˣ) (k m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalAt (vTruncSeries ε k m) q (macMahonVTrunc ε k m q) := by
  rw [vTruncSeries_eq_sum_prod, macMahonVTrunc_def]
  exact HasEvalAt.finset_sum _ fun f hf ↦ HasEvalAt.finset_prod _ fun i _ ↦
    hasEvalAt_divisorFactorSeries ε ((mem_truncWeaklyIncFinset.mp hf).1 i).1 hq

/-- Analytic evaluation of $W_{k,m}^\pm(X)$ at `q` for $\lVert q \rVert < 1$. -/
theorem hasEvalAt_wTruncSeries (ε : ℤˣ) (k m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalAt (wTruncSeries ε k m) q (macMahonWTrunc ε k m q) := by
  rw [wTruncSeries_eq_sum_prod, macMahonWTrunc_def]
  refine HasEvalAt.finset_sum _ fun f hf ↦ HasEvalAt.finset_prod _ fun i _ ↦
    hasEvalAt_divisorFactorSeries ε ?_ hq
  have := ((mem_truncWeaklyIncFinset.mp hf).1 i).1; omega

private lemma norm_intCast_le_natAbs (z : ℤ) : ‖(z : 𝕜)‖ ≤ (z.natAbs : ℝ) := by
  rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩ <;> simpa using Nat.norm_cast_le (α := 𝕜) m

private lemma coeff_prod_divisorFactorSeries_natAbs_le (ε : ℤˣ) {k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (n : ℕ) :
    ((∏ i : Fin k, divisorFactorSeries ε (r i)).coeff n).natAbs ≤
      ((∏ i : Fin k, divisorFactorSeries 1 (r i)).coeff n).natAbs := by
  rw [coeff_prod_divisorFactorSeries ε hr n, coeff_prod_divisorFactorSeries 1 hr n]
  simp only [Units.val_one, one_pow, one_mul]
  set s := (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
    fun t ↦ (∑ i : Fin k, r i * t i) = n
  have hy : 0 ≤ ∑ t ∈ s, ∏ i : Fin k, (t i : ℤ) := Finset.sum_nonneg fun t _ ↦ prod_cast_nonneg t
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg hy]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun t _ ↦ ?_)
  rw [abs_mul, abs_pow, int_units_abs, one_pow, one_mul, abs_of_nonneg (prod_cast_nonneg t)]

private lemma coeff_prod_divisorFactorSeries_one_nonneg {k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (n : ℕ) :
    0 ≤ (∏ i : Fin k, divisorFactorSeries 1 (r i)).coeff n := by
  rw [coeff_prod_divisorFactorSeries 1 hr n]
  exact Finset.sum_nonneg fun t _ ↦ by simpa using prod_cast_nonneg t

private lemma coeff_prod_divisorFactorSeries_eq_zero_of_gt (ε : ℤˣ) {k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) {n : ℕ} {i₀ : Fin k} (hgt : n < r i₀) :
    (∏ i : Fin k, divisorFactorSeries ε (r i)).coeff n = 0 := by
  rw [coeff_prod_divisorFactorSeries ε hr n]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at ht
  have := (entry_le_of_sum_mul_eq hr (fun j ↦ (ht.1 j).1) ht.2 i₀).1; omega

private lemma hasEvalAt_tupleSeries [CompleteSpace 𝕜] {k : ℕ} (ε : ℤˣ)
    {P : (Fin k → ℕ) → Prop} (hP1 : ∀ f, P f → ∀ i, 1 ≤ f i)
    (part : ℕ → ℕ) (hpart : ∀ x, 1 ≤ x → x ≤ part x)
    (F : ℤ⟦X⟧) (supF : ℕ → Finset ((Fin k → ℕ) × (Fin k → ℕ)))
    (hF_coeff : ∀ n, F.coeff n =
      ∑ p ∈ supF n, (ε : ℤ) ^ ((∑ i : Fin k, p.2 i) + k) * ∏ i : Fin k, (p.2 i : ℤ))
    (hsupF : ∀ n p, p ∈ supF n ↔ P p.1 ∧ (∀ i, 1 ≤ p.2 i) ∧ (∑ i, part (p.1 i) * p.2 i) = n)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalAt F q
      (∑' f : {f : Fin k → ℕ // P f},
        ∏ i : Fin k, q ^ part (f.1 i) / (1 - (ε : 𝕜) * q ^ part (f.1 i)) ^ 2) := by
  classical
  have hr : ∀ (f : {f : Fin k → ℕ // P f}) (i : Fin k), 1 ≤ part (f.1 i) := fun f i ↦
    (hP1 f.1 f.2 i).trans (hpart (f.1 i) (hP1 f.1 f.2 i))
  let gS : (Fin k → ℕ) → ℤ⟦X⟧ := fun f ↦ ∏ i : Fin k, divisorFactorSeries ε (part (f i))
  let S₁ : {f : Fin k → ℕ // P f} → ℤ⟦X⟧ :=
    fun f ↦ ∏ i : Fin k, divisorFactorSeries 1 (part (f.1 i))
  let V : {f : Fin k → ℕ // P f} → 𝕜 :=
    fun f ↦ ∏ i : Fin k, q ^ part (f.1 i) / (1 - (ε : 𝕜) * q ^ part (f.1 i)) ^ 2
  have hS_eval : ∀ f : {f : Fin k → ℕ // P f}, HasEvalAt (gS f.1) q (V f) := fun f ↦
    HasEvalAt.finset_prod _ fun i _ ↦ hasEvalAt_divisorFactorSeries ε (hr f i) hq
  have hnq : ‖(‖q‖ : ℝ)‖ < 1 := by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq
  have hmaj := summable_norm_tuple_prod (𝕜 := ℝ) hP1 part hpart 1 hnq
  have hS₁_eval : ∀ f : {f : Fin k → ℕ // P f}, HasEvalAt (S₁ f) ‖q‖
      (∏ i : Fin k, ‖q‖ ^ part (f.1 i) /
        (1 - (((1 : ℤˣ) : ℤ) : ℝ) * ‖q‖ ^ part (f.1 i)) ^ 2) := fun f ↦
    HasEvalAt.finset_prod _ fun i _ ↦ hasEvalAt_divisorFactorSeries 1 (hr f i) hnq
  let G : {f : Fin k → ℕ // P f} × ℕ → ℝ := fun fn ↦ ((S₁ fn.1).coeff fn.2 : ℝ) * ‖q‖ ^ fn.2
  have hG_nonneg : ∀ fn, 0 ≤ G fn := fun fn ↦
    mul_nonneg (by exact_mod_cast coeff_prod_divisorFactorSeries_one_nonneg (hr fn.1) fn.2)
      (pow_nonneg (norm_nonneg q) fn.2)
  have hG_sum : Summable G :=
    (summable_prod_of_nonneg hG_nonneg).mpr ⟨fun f ↦ (hS₁_eval f).summable,
      hmaj.of_nonneg_of_le (fun f ↦ tsum_nonneg fun n ↦ hG_nonneg (f, n)) fun f ↦ by
        rw [show (∑' n : ℕ, G (f, n)) = ∏ i : Fin k, ‖q‖ ^ part (f.1 i) /
            (1 - (((1 : ℤˣ) : ℤ) : ℝ) * ‖q‖ ^ part (f.1 i)) ^ 2 from (hS₁_eval f).tsum_eq]
        exact le_abs_self _⟩
  let H : {f : Fin k → ℕ // P f} × ℕ → 𝕜 := fun fn ↦ ((gS fn.1.1).coeff fn.2 : 𝕜) * q ^ fn.2
  have hH_norm : Summable fun fn ↦ ‖H fn‖ := by
    refine hG_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun fn ↦ ?_
    dsimp only [H, G]; rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) fn.2)
    have h1 := norm_intCast_le_natAbs (𝕜 := 𝕜) ((gS fn.1.1).coeff fn.2)
    have h2 : (((gS fn.1.1).coeff fn.2).natAbs : ℝ) ≤ (((S₁ fn.1).coeff fn.2).natAbs : ℝ) := by
      exact_mod_cast coeff_prod_divisorFactorSeries_natAbs_le ε (hr fn.1) fn.2
    have h3z : (((S₁ fn.1).coeff fn.2).natAbs : ℤ) = (S₁ fn.1).coeff fn.2 := by
      rw [Int.natCast_natAbs,
        abs_of_nonneg (coeff_prod_divisorFactorSeries_one_nonneg (hr fn.1) fn.2)]
    have h3 : (((S₁ fn.1).coeff fn.2).natAbs : ℝ) = ((S₁ fn.1).coeff fn.2 : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) h3z
    linarith
  have hH : Summable H := hH_norm.of_norm
  have hcol : ∀ n : ℕ, HasSum (fun f ↦ H (f, n)) ((F.coeff n : 𝕜) * q ^ n) := fun n ↦ by
    let B : Finset (Fin k → ℕ) := Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n
    have hfin : HasSum (fun f ↦ H (f, n)) (∑ f ∈ B.subtype P, H (f, n)) :=
      hasSum_sum_of_ne_finset_zero fun f hf ↦ by
        rw [Finset.mem_subtype, Fintype.mem_piFinset] at hf; push Not at hf
        obtain ⟨i, hi⟩ := hf
        have hgt : n < part (f.1 i) := (show n < f.1 i by
          have := hP1 f.1 f.2 i; rw [Finset.mem_Icc] at hi; omega).trans_le
          (hpart (f.1 i) (hP1 f.1 f.2 i))
        dsimp only [H, gS]
        rw [coeff_prod_divisorFactorSeries_eq_zero_of_gt ε (hr f) hgt, Int.cast_zero, zero_mul]
    suffices hsum_eq : (∑ f ∈ B.subtype P, H (f, n)) = (F.coeff n : 𝕜) * q ^ n by
      rwa [hsum_eq] at hfin
    dsimp only [H]; rw [← Finset.sum_mul, ← Int.cast_sum]; congr 2
    rw [Finset.sum_subtype_eq_sum_filter (f := fun f ↦ (gS f).coeff n), hF_coeff n,
      sum_coeff_prod_divisorFactorSeries ε (B.filter P) part
        (fun f hf i ↦ (hP1 f (Finset.mem_filter.mp hf).2 i).trans
          (hpart (f i) (hP1 f (Finset.mem_filter.mp hf).2 i))) n]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [hsupF, B, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_Icc]
    refine ⟨fun ⟨⟨⟨_, hP⟩, h2⟩, hs⟩ ↦ ⟨hP, fun i ↦ (h2 i).1, hs⟩, fun ⟨hP, h2, hs⟩ ↦ ?_⟩
    have hrp : ∀ j, 1 ≤ part (p.1 j) := fun j ↦
      (hP1 p.1 hP j).trans (hpart (p.1 j) (hP1 p.1 hP j))
    exact ⟨⟨⟨fun i ↦ ⟨hP1 p.1 hP i, (hpart _ (hP1 p.1 hP i)).trans
      (entry_le_of_sum_mul_eq hrp h2 hs i).1⟩, hP⟩,
      fun i ↦ ⟨h2 i, (entry_le_of_sum_mul_eq hrp h2 hs i).2⟩⟩, hs⟩
  have hF_norm : Summable fun n : ℕ ↦ ‖(F.coeff n : 𝕜) * q ^ n‖ :=
    hH_norm.prod_symm.prod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [← (hcol n).tsum_eq]; exact norm_tsum_le_tsum_norm (hH_norm.prod_symm.prod_factor n)
  have hcomm : (∑' n : ℕ, (F.coeff n : 𝕜) * q ^ n) = ∑' f : {f : Fin k → ℕ // P f}, V f := by
    calc
      (∑' n : ℕ, (F.coeff n : 𝕜) * q ^ n)
          = ∑' n : ℕ, ∑' f, H (f, n) := tsum_congr fun n ↦ (hcol n).tsum_eq.symm
      _ = ∑' f, ∑' n : ℕ, H (f, n) := Summable.tsum_comm (f := fun f n ↦ H (f, n)) hH
      _ = ∑' f, V f := tsum_congr fun f ↦ (hS_eval f).tsum_eq
  exact ⟨hF_norm, hcomm ▸ hF_norm.of_norm.hasSum⟩

/-- Analytic generating-function evaluation of $V_k^\pm(X)$ at `q` for $\lVert q \rVert < 1$. -/
theorem hasEvalAt_vSeries [CompleteSpace 𝕜] (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalAt (vSeries ε k) q (macMahonV ε k q) :=
  hasEvalAt_tupleSeries ε (fun _ hf ↦ hf.1) id (fun _ _ ↦ le_rfl) (vSeries ε k)
    (vSupport k) (coeff_vSeries ε k) (fun _ _ ↦ by simp [mem_vSupport_iff, and_assoc]) hq
/-- Analytic generating-function evaluation of $W_k^\pm(X)$ at `q` for $\lVert q \rVert < 1$. -/
theorem hasEvalAt_wSeries [CompleteSpace 𝕜] (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalAt (wSeries ε k) q (macMahonW ε k q) :=
  hasEvalAt_tupleSeries ε (fun _ hf ↦ hf.1) (fun x ↦ 2 * x - 1) (fun _ _ ↦ by omega)
    (wSeries ε k) (wSupport k) (coeff_wSeries ε k) (fun _ _ ↦ by simp [mem_wSupport_iff, and_assoc])
    hq
/-- Analytic generating-function evaluation of $A_k^\pm(X)$ at `q` for $\lVert q \rVert < 1$. -/
theorem hasEvalAt_aSeries [CompleteSpace 𝕜] (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalAt (aSeries ε k) q (macMahonA ε k q) :=
  hasEvalAt_tupleSeries ε (fun _ hf ↦ hf.1) id (fun _ _ ↦ le_rfl) (aSeries ε k)
    (aSupport k) (coeff_aSeries ε k) (fun _ _ ↦ by simp [mem_aSupport_iff, and_assoc]) hq
/-- Analytic generating-function evaluation of $C_k^\pm(X)$ at `q` for $\lVert q \rVert < 1$. -/
theorem hasEvalAt_cSeries [CompleteSpace 𝕜] (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalAt (cSeries ε k) q (macMahonC ε k q) :=
  hasEvalAt_tupleSeries ε (fun _ hf ↦ hf.1) (fun x ↦ 2 * x - 1) (fun _ _ ↦ by omega)
    (cSeries ε k) (cSupport k) (coeff_cSeries ε k) (fun _ _ ↦ by simp [mem_cSupport_iff, and_assoc])
    hq

/-- Generating-function `HasSum` identity for $V_{k,m}^\pm(q)$ on $\lVert q \rVert < 1$. -/
theorem hasSum_vTruncCoeff_mul_pow (ε : ℤˣ) (k m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (vTruncCoeff ε k m n : 𝕜) * q ^ n) (macMahonVTrunc ε k m q) := by
  simpa using (hasEvalAt_vTruncSeries ε k m hq).hasSum
/-- Generating-function `tsum` identity for $V_{k,m}^\pm(q)$ on $\lVert q \rVert < 1$. -/
theorem tsum_vTruncCoeff_mul_pow (ε : ℤˣ) (k m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (vTruncCoeff ε k m n : 𝕜) * q ^ n) = macMahonVTrunc ε k m q :=
  (hasSum_vTruncCoeff_mul_pow ε k m hq).tsum_eq
/-- Generating-function `HasSum` identity for $W_{k,m}^\pm(q)$ on $\lVert q \rVert < 1$. -/
theorem hasSum_wTruncCoeff_mul_pow (ε : ℤˣ) (k m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (wTruncCoeff ε k m n : 𝕜) * q ^ n) (macMahonWTrunc ε k m q) := by
  simpa using (hasEvalAt_wTruncSeries ε k m hq).hasSum
/-- Generating-function `tsum` identity for $W_{k,m}^\pm(q)$ on $\lVert q \rVert < 1$. -/
theorem tsum_wTruncCoeff_mul_pow (ε : ℤˣ) (k m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (wTruncCoeff ε k m n : 𝕜) * q ^ n) = macMahonWTrunc ε k m q :=
  (hasSum_wTruncCoeff_mul_pow ε k m hq).tsum_eq
/-- Generating-function `HasSum` identity $\sum_{n=0}^\infty v_k^\pm(n) q^n = V_k^\pm(q)$. -/
theorem hasSum_vCoeff_mul_pow [CompleteSpace 𝕜] (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (vCoeff ε k n : 𝕜) * q ^ n) (macMahonV ε k q) := by
  simpa using (hasEvalAt_vSeries ε k hq).hasSum
/-- Generating-function `tsum` identity $\sum_{n=0}^\infty v_k^\pm(n) q^n = V_k^\pm(q)$. -/
theorem tsum_vCoeff_mul_pow [CompleteSpace 𝕜] (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (vCoeff ε k n : 𝕜) * q ^ n) = macMahonV ε k q :=
  (hasSum_vCoeff_mul_pow ε k hq).tsum_eq
/-- Generating-function `HasSum` identity $\sum_{n=0}^\infty w_k^\pm(n) q^n = W_k^\pm(q)$. -/
theorem hasSum_wCoeff_mul_pow [CompleteSpace 𝕜] (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (wCoeff ε k n : 𝕜) * q ^ n) (macMahonW ε k q) := by
  simpa using (hasEvalAt_wSeries ε k hq).hasSum
/-- Generating-function `tsum` identity $\sum_{n=0}^\infty w_k^\pm(n) q^n = W_k^\pm(q)$. -/
theorem tsum_wCoeff_mul_pow [CompleteSpace 𝕜] (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (wCoeff ε k n : 𝕜) * q ^ n) = macMahonW ε k q :=
  (hasSum_wCoeff_mul_pow ε k hq).tsum_eq
/-- Generating-function `HasSum` identity $\sum_{n=0}^\infty a_k^\pm(n) q^n = A_k^\pm(q)$. -/
theorem hasSum_aCoeff_mul_pow [CompleteSpace 𝕜] (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (aCoeff ε k n : 𝕜) * q ^ n) (macMahonA ε k q) := by
  simpa using (hasEvalAt_aSeries ε k hq).hasSum
/-- Generating-function `tsum` identity $\sum_{n=0}^\infty a_k^\pm(n) q^n = A_k^\pm(q)$. -/
theorem tsum_aCoeff_mul_pow [CompleteSpace 𝕜] (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (aCoeff ε k n : 𝕜) * q ^ n) = macMahonA ε k q :=
  (hasSum_aCoeff_mul_pow ε k hq).tsum_eq
/-- Generating-function `HasSum` identity $\sum_{n=0}^\infty c_k^\pm(n) q^n = C_k^\pm(q)$. -/
theorem hasSum_cCoeff_mul_pow [CompleteSpace 𝕜] (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (cCoeff ε k n : 𝕜) * q ^ n) (macMahonC ε k q) := by
  simpa using (hasEvalAt_cSeries ε k hq).hasSum
/-- Generating-function `tsum` identity $\sum_{n=0}^\infty c_k^\pm(n) q^n = C_k^\pm(q)$. -/
theorem tsum_cCoeff_mul_pow [CompleteSpace 𝕜] (ε : ℤˣ) (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (cCoeff ε k n : 𝕜) * q ^ n) = macMahonC ε k q :=
  (hasSum_cCoeff_mul_pow ε k hq).tsum_eq

end AnalyticSeries

end Papers.arxiv_2512_00978
