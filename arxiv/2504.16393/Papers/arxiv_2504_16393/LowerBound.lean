module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Mundhra, "An Explicit and Efficient
   $O(n^2)$-Time Algorithm for Sorting Sumsets", arXiv:2504.16393,
   https://arxiv.org/abs/2504.16393. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Sort.LEQuery
public import Cslib.Algorithms.Lean.Query.Sort.Merge.Defs
public import Papers.arxiv_2504_16393.Defs
import Cslib.Algorithms.Lean.Query.Sort.Merge.Lemmas
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison Lower Bound and Dynamic Sumset Conjecture (`arXiv:2504.16393`)

Formalizes the $\Omega(n^k)$ comparison-based lower bound for sorting $k$-fold sumsets
(Corollary, `main.tex:239-241`) using `Cslib.FreeM (Cslib.Query.LEQuery _)` and an explicit
$(n - 1)^k$-facet adversary construction over strictly increasing real sequences, together with
Conjecture `conj:dynamic-sumsets` (Dynamic Sumset Maintenance, `main.tex:248-255`) in an
oracle-polymorphic `Cslib.FreeM (Cslib.Query.LEQuery α)` comparison model.

## Main definitions

* `Papers.arxiv_2504_16393.sumsetOracle`: pairwise comparison oracle for $k$-fold sums.
* `Papers.arxiv_2504_16393.IsKFoldSumsetComparisonSort`: specification of a comparison-based
  sorting algorithm for $k$-fold sumsets of $k$ sorted sequences of length $n$.
* `Papers.arxiv_2504_16393.queriedPairs`: exact trace of pairs queried during execution of a
  `Cslib.FreeM (LEQuery α)` program.
* `Papers.arxiv_2504_16393.DynamicSumsetDataStructure` and
  `Papers.arxiv_2504_16393.DynamicSumsetMaintenanceConjecture`: formalization of
  Conjecture `conj:dynamic-sumsets` (`main.tex:248-255`).

## Main results

* `mergeSort_isKFoldSumsetComparisonSort`: unconditional non-vacuity witness showing
  `Cslib.Query.mergeSort` satisfies `IsKFoldSumsetComparisonSort`.
* `kFoldSumset_comparison_lower_bound`: for every $k \ge 2$, $n \ge 1$, and every comparison-based
  $k$-fold sumset sorting algorithm `prog`, there exists a strictly increasing real input `X` on
  which `prog` performs at least $(n - 1)^k$ comparisons.
* `kFoldSumset_comparison_omega`: asymptotic form $\Omega(n^k)$ for every fixed $k \ge 2$
  (Corollary, `main.tex:239-241`), plus `oneFoldSumset_zero_comparisons` noting the $k = 1$ edge.
* `dynamicSumsetDataStructure_nonempty`: unconditional non-vacuity witness for
  `DynamicSumsetDataStructure` built on `Cslib.Query.mergeSort`.
-/

public section

namespace Papers.arxiv_2504_16393

open Cslib Cslib.Query

/-! ### Comparison-Based Model for $k$-Fold Sumset Sorting -/

/-- Pairwise comparison oracle on index tuples `Fin k → Fin n` induced by `kFoldSumVal X`. -/
@[expose] noncomputable def sumsetOracle {k n : ℕ} (X : Fin k → Fin n → ℝ) :
    {ι : Type} → LEQuery (Fin k → Fin n) ι → ι :=
  LEQuery.oracleOf fun p q ↦
    @decide (kFoldSumVal X p ≤ kFoldSumVal X q) (Classical.propDecidable _)

/-- A comparison-based algorithm (`FreeM (LEQuery (Fin k → Fin n))`) correctly sorts $k$-fold
sumsets of length $n$ if, for every $k$ non-decreasing real sequences $X_1, \dots, X_k$ of length
$n$, it outputs a permutation of all $n^k$ index tuples ordered by `kFoldSumVal X`. -/
@[expose] def IsKFoldSumsetComparisonSort (k n : ℕ)
    (prog : FreeM (LEQuery (Fin k → Fin n)) (List (Fin k → Fin n))) : Prop :=
  ∀ X : Fin k → Fin n → ℝ, (∀ m : Fin k, Monotone (X m)) →
    (prog.eval (sumsetOracle X)).Perm (Finset.univ : Finset (Fin k → Fin n)).toList ∧
    (prog.eval (sumsetOracle X)).Pairwise (fun p q ↦ kFoldSumVal X p ≤ kFoldSumVal X q)

/-- Unconditional non-vacuity witness: `Cslib.Query.mergeSort` satisfies
`IsKFoldSumsetComparisonSort k n` for all $k, n$. -/
theorem mergeSort_isKFoldSumsetComparisonSort (k n : ℕ) :
    IsKFoldSumsetComparisonSort k n
      (Cslib.Query.mergeSort (Finset.univ : Finset (Fin k → Fin n)).toList) := by
  intro X _
  classical
  let r : (Fin k → Fin n) → (Fin k → Fin n) → Prop :=
    fun p q ↦ kFoldSumVal X p ≤ kFoldSumVal X q
  have : Std.Total r := ⟨fun p q ↦ le_total (kFoldSumVal X p) (kFoldSumVal X q)⟩
  have : IsTrans (Fin k → Fin n) r := ⟨fun _ _ _ h1 h2 ↦ le_trans h1 h2⟩
  refine ⟨Cslib.Query.mergeSort_perm (sumsetOracle X) _, ?_⟩
  exact Cslib.Query.mergeSort_sorted r (sumsetOracle X) (fun a b ↦ by
    simp [sumsetOracle, r]) _

/-- Boundary remark for $k = 1$: since $X_1$ is already given sorted, $0$ comparisons suffice. -/
theorem oneFoldSumset_zero_comparisons (n : ℕ) :
    ∃ prog : FreeM (LEQuery (Fin 1 → Fin n)) (List (Fin 1 → Fin n)),
      IsKFoldSumsetComparisonSort 1 n prog ∧
      ∀ X : Fin 1 → Fin n → ℝ, prog.countQueries (sumsetOracle X) = 0 := by
  let out : List (Fin 1 → Fin n) := (List.finRange n).map fun j _ ↦ j
  refine ⟨pure out, ?_, fun _ ↦ FreeM.countQueries_pure _ _⟩
  intro X hX
  rw [FreeM.eval_pure]
  constructor
  · have hinj : Function.Injective (fun j : Fin n ↦ (fun _ : Fin 1 ↦ j)) := by
      intro a b hab
      exact congrFun hab 0
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map hinj) (Finset.nodup_toList _)]
    intro f
    simp only [List.mem_map, List.mem_finRange, true_and, Finset.mem_toList, Finset.mem_univ,
      iff_true]
    exact ⟨f 0, funext fun i ↦ by fin_cases i; rfl⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange n).imp fun hlt ↦ ?_
    rw [kFoldSumVal_one, kFoldSumVal_one]
    exact hX 0 (le_of_lt hlt)

/-! ### General `FreeM (LEQuery α)` Queried-Pairs Adversary Lemma -/

/-- Exact trace of pairs `(a, b)` queried along the execution of `p` under `oracle`. -/
@[expose] def queriedPairs {α β : Type} (oracle : {ι : Type} → LEQuery α ι → ι) :
    FreeM (LEQuery α) β → List (α × α)
  | .pure _ => []
  | .liftBind (.le a b) cont => (a, b) :: queriedPairs oracle (cont (oracle (.le a b)))

/-- The number of queried pairs equals `FreeM.countQueries`. -/
theorem queriedPairs_length {α β : Type} (oracle : {ι : Type} → LEQuery α ι → ι) :
    ∀ p : FreeM (LEQuery α) β, (queriedPairs oracle p).length = p.countQueries oracle
  | .pure a => by
      change ([] : List (α × α)).length = (pure a : FreeM (LEQuery α) β).countQueries oracle
      simp [FreeM.countQueries_pure]
  | .liftBind (.le a b) cont => by
      simp only [queriedPairs, List.length_cons]
      have hstep : (FreeM.liftBind (LEQuery.le a b) cont).countQueries oracle =
          1 + (cont (oracle (.le a b))).countQueries oracle := by
        change (FreeM.lift (LEQuery.le a b) >>= cont).countQueries oracle = _
        exact FreeM.countQueries_liftBind oracle (.le a b) cont
      rw [hstep, queriedPairs_length oracle (cont (oracle (.le a b)))]
      omega

/-- If two oracles agree on every pair queried during execution under `o₁`, then the program
produces identical outputs under `o₁` and `o₂`. -/
theorem eval_eq_of_oracle_eq_on_queriedPairs {α β : Type}
    (o₁ o₂ : {ι : Type} → LEQuery α ι → ι) :
    ∀ (p : FreeM (LEQuery α) β),
      (∀ ab ∈ queriedPairs o₁ p, o₁ (.le ab.1 ab.2) = o₂ (.le ab.1 ab.2)) →
      p.eval o₁ = p.eval o₂
  | .pure a, _ => by
      change (pure a : FreeM (LEQuery α) β).eval o₁ = (pure a : FreeM (LEQuery α) β).eval o₂
      simp [FreeM.eval_pure]
  | .liftBind (.le a b) cont, hagree => by
      have hab : o₁ (.le a b) = o₂ (.le a b) :=
        hagree (a, b) (by simp [queriedPairs])
      have hrest : ∀ cd ∈ queriedPairs o₁ (cont (o₁ (.le a b))),
          o₁ (.le cd.1 cd.2) = o₂ (.le cd.1 cd.2) :=
        fun cd hcd ↦ hagree cd (by simp [queriedPairs, hcd])
      have he1 : (FreeM.liftBind (LEQuery.le a b) cont).eval o₁ =
          (cont (o₁ (.le a b))).eval o₁ :=
        FreeM.eval_liftBind o₁ (.le a b) cont
      have he2 : (FreeM.liftBind (LEQuery.le a b) cont).eval o₂ =
          (cont (o₂ (.le a b))).eval o₂ :=
        FreeM.eval_liftBind o₂ (.le a b) cont
      rw [he1, he2, ← hab]
      exact eval_eq_of_oracle_eq_on_queriedPairs o₁ o₂ (cont (o₁ (.le a b))) hrest

/-! ### Explicit $(n - 1)^k$-Facet Adversary Construction for $k \ge 2$ -/

private def baseB (k n : ℕ) : ℤ :=
  20 * (k : ℤ) * (n : ℤ)

private def prefixSum {n : ℕ} (f : Fin (n - 1) → ℤ) (r : Fin n) : ℤ :=
  ∑ u : Fin (n - 1), if u.val < r.val then f u else 0

private def mkSeqInt (k n : ℕ) (a : Fin (k - 1) → Fin (n - 1) → ℤ) (c : Fin (n - 1) → ℤ)
    (m : Fin k) (r : Fin n) : ℤ :=
  if hm : m.val < k - 1 then
    (r.val : ℤ) * (baseB k n) ^ (m.val + 1) + prefixSum (a ⟨m.val, hm⟩) r
  else
    (r.val : ℤ) * (∑ j : Fin (k - 1), (baseB k n) ^ (j.val + 1)) + prefixSum c r

private def mkSeqReal (k n : ℕ) (a : Fin (k - 1) → Fin (n - 1) → ℤ) (c : Fin (n - 1) → ℤ)
    (m : Fin k) (r : Fin n) : ℝ :=
  (mkSeqInt k n a c m r : ℝ)

private theorem geom_tail_identity (B : ℤ) (m : ℕ) :
    (B - 1) * ∑ j ∈ Finset.range m, B ^ (j + 1) = B ^ (m + 1) - B := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring

private theorem abs_prefixSum_sub_le {n : ℕ} (f : Fin (n - 1) → ℤ)
    (hf : ∀ u, |f u| ≤ 2) (r s : Fin n) :
    |prefixSum f r - prefixSum f s| ≤ 2 * (n - 1 : ℤ) := by
  have hdiff : prefixSum f r - prefixSum f s =
      ∑ u : Fin (n - 1),
        ((if u.val < r.val then f u else 0) - (if u.val < s.val then f u else 0)) := by
    simp only [prefixSum, Finset.sum_sub_distrib]
  rw [hdiff]
  calc |∑ u : Fin (n - 1),
        ((if u.val < r.val then f u else 0) - (if u.val < s.val then f u else 0))|
    _ ≤ ∑ u : Fin (n - 1),
        |(if u.val < r.val then f u else 0) - (if u.val < s.val then f u else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u : Fin (n - 1), (2 : ℤ) := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        split_ifs
        · simp
        · simpa using hf u
        · simpa using hf u
        · simp
    _ = 2 * (n - 1 : ℤ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        cases n with
        | zero => exact Fin.elim0 r
        | succ n' => push_cast; ring

private theorem prefixSum_step {n : ℕ} (f : Fin (n - 1) → ℤ) {r : ℕ} (hr : r + 1 < n) :
    prefixSum f ⟨r + 1, hr⟩ - prefixSum f ⟨r, Nat.lt_of_succ_lt hr⟩ = f ⟨r, by omega⟩ := by
  simp only [prefixSum, ← Finset.sum_sub_distrib]
  have hsingle : ∀ u : Fin (n - 1),
      (if u.val < r + 1 then f u else 0) - (if u.val < r then f u else 0) =
        if u = ⟨r, by omega⟩ then f u else 0 := by
    intro u
    by_cases hu : u = ⟨r, by omega⟩
    · subst hu
      simp
    · have hne : u.val ≠ r := fun h ↦ hu (Fin.ext h)
      by_cases hlt : u.val < r
      · have hlt1 : u.val < r + 1 := by omega
        simp [hu, hlt, hlt1]
      · have hge1 : ¬ (u.val < r + 1) := by omega
        simp [hu, hlt, hge1]
  simp_rw [hsingle]
  simp

private theorem mkSeqInt_strictMono {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (a : Fin (k - 1) → Fin (n - 1) → ℤ) (c : Fin (n - 1) → ℤ)
    (ha : ∀ m u, |a m u| ≤ 2) (hc : ∀ u, |c u| ≤ 2) (m : Fin k) :
    StrictMono (mkSeqInt k n a c m) := by
  have hB : 40 ≤ baseB k n := by
    unfold baseB
    have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hstep : ∀ (r : ℕ) (hr : r + 1 < n),
      mkSeqInt k n a c m ⟨r, Nat.lt_of_succ_lt hr⟩ < mkSeqInt k n a c m ⟨r + 1, hr⟩ := by
    intro r hr
    unfold mkSeqInt
    split_ifs with hm
    · have hp := prefixSum_step (a ⟨m.val, hm⟩) hr
      have hab : -2 ≤ a ⟨m.val, hm⟩ ⟨r, by omega⟩ := (abs_le.mp (ha _ _)).1
      have hpow : baseB k n ≤ (baseB k n) ^ (m.val + 1) := by
        calc baseB k n = (baseB k n) ^ 1 := (pow_one _).symm
          _ ≤ (baseB k n) ^ (m.val + 1) :=
            pow_le_pow_right₀ (by linarith) (by omega)
      have hcast : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; ring
      rw [hcast]
      linarith
    · have hp := prefixSum_step c hr
      have hcb : -2 ≤ c ⟨r, by omega⟩ := (abs_le.mp (hc _)).1
      have hsum_ge : baseB k n ≤ ∑ j : Fin (k - 1), (baseB k n) ^ (j.val + 1) := by
        have h0 : (⟨0, by omega⟩ : Fin (k - 1)) ∈ Finset.univ := Finset.mem_univ _
        have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin (k - 1))),
            0 ≤ (baseB k n) ^ (j.val + 1) := fun j _ ↦ pow_nonneg (by linarith) _
        have hle := Finset.single_le_sum hnonneg h0
        simpa using hle
      have hcast : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; ring
      rw [hcast]
      linarith
  intro r₁ r₂ hlt
  obtain ⟨r₁, hr₁⟩ := r₁
  obtain ⟨r₂, hr₂⟩ := r₂
  change r₁ < r₂ at hlt
  induction r₂ with
  | zero => omega
  | succ r₂ ih =>
      by_cases heq : r₁ = r₂
      · subst heq
        exact hstep r₁ hr₂
      · exact lt_trans (ih (by omega) (by omega)) (hstep r₂ hr₂)

private theorem abs_weighted_sum_ge {M n : ℕ} {B : ℤ} (hn : 1 ≤ n)
    (hB : 8 * (n : ℤ) + 1 ≤ B) (coeff : Fin M → ℤ)
    (hbound : ∀ j, |coeff j| ≤ 2 * (n : ℤ)) (hne : ∃ j, coeff j ≠ 0) :
    B ≤ 2 * |∑ j : Fin M, coeff j * B ^ (j.val + 1)| := by
  classical
  let s : Finset (Fin M) := Finset.univ.filter fun j ↦ coeff j ≠ 0
  have hsne : s.Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let jstar : Fin M := s.max' hsne
  have hjstar_mem : jstar ∈ s := Finset.max'_mem s hsne
  have hjstar_ne : coeff jstar ≠ 0 := (Finset.mem_filter.mp hjstar_mem).2
  have hzero_above : ∀ j : Fin M, jstar < j → coeff j = 0 := by
    intro j hj
    by_contra hcj
    have hmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩
    exact not_lt_of_ge (Finset.le_max' s j hmem) hj
  have hsplit : ∑ j : Fin M, coeff j * B ^ (j.val + 1) =
      coeff jstar * B ^ (jstar.val + 1) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < jstar.val),
          coeff j * B ^ (j.val + 1) := by
    have hpart : (Finset.univ : Finset (Fin M)) =
        insert jstar (Finset.univ.filter (fun j : Fin M ↦ j.val < jstar.val)) ∪
          (Finset.univ.filter (fun j : Fin M ↦ jstar.val < j.val)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy j.val jstar.val with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (Fin.ext h))
      · exact Or.inr h
    have hdisj : Disjoint
        (insert jstar (Finset.univ.filter (fun j : Fin M ↦ j.val < jstar.val)))
        (Finset.univ.filter (fun j : Fin M ↦ jstar.val < j.val)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      rcases hj1 with rfl | hj1 <;> omega
    have hnotmem : jstar ∉ Finset.univ.filter (fun j : Fin M ↦ j.val < jstar.val) := by
      simp
    have hzero_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ jstar.val < j.val),
        coeff j * B ^ (j.val + 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hgt : jstar < j := (Finset.mem_filter.mp hj).2
      rw [hzero_above j hgt, zero_mul]
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj, Finset.sum_insert hnotmem, hzero_sum, add_zero]
  set tail := ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < jstar.val),
    coeff j * B ^ (j.val + 1)
  have hBpos : 0 < B := by
    have : (1 : ℤ) ≤ n := by exact_mod_cast hn
    linarith
  have htail_le : |tail| ≤ 2 * (n : ℤ) * ∑ r ∈ Finset.range jstar.val, B ^ (r + 1) := by
    have habs : |tail| ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < jstar.val),
        2 * (n : ℤ) * B ^ (j.val + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hBpos) _)]
      exact mul_le_mul_of_nonneg_right (hbound j) (pow_nonneg (le_of_lt hBpos) _)
    rw [← Finset.mul_sum] at habs
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < jstar.val), B ^ (j.val + 1) =
        ∑ r ∈ Finset.range jstar.val, B ^ (r + 1) := by
      refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro r hr
        have hlt : r < jstar.val := Finset.mem_range.mp hr
        exact ⟨⟨r, lt_trans hlt jstar.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · intro _ _; rfl
    rwa [hbij] at habs
  have hgeom := geom_tail_identity B jstar.val
  have h2tail : 2 * |tail| ≤ B ^ (jstar.val + 1) := by
    have h1 : (B - 1) * |tail| ≤ 2 * (n : ℤ) * (B ^ (jstar.val + 1) - B) := by
      calc (B - 1) * |tail|
        _ ≤ (B - 1) * (2 * (n : ℤ) * ∑ r ∈ Finset.range jstar.val, B ^ (r + 1)) :=
            mul_le_mul_of_nonneg_left htail_le (by linarith)
        _ = 2 * (n : ℤ) * ((B - 1) * ∑ r ∈ Finset.range jstar.val, B ^ (r + 1)) := by ring
        _ = 2 * (n : ℤ) * (B ^ (jstar.val + 1) - B) := by rw [hgeom]
    have h2 : 2 * (n : ℤ) * (B ^ (jstar.val + 1) - B) ≤ 2 * (n : ℤ) * B ^ (jstar.val + 1) := by
      have : (0 : ℤ) ≤ n := by positivity
      nlinarith
    have h3 : (B - 1) * (2 * |tail|) ≤ (B - 1) * B ^ (jstar.val + 1) := by
      have h4n : 4 * (n : ℤ) ≤ B - 1 := by linarith
      have hpow_nn : 0 ≤ B ^ (jstar.val + 1) := pow_nonneg (le_of_lt hBpos) _
      nlinarith
    exact le_of_mul_le_mul_left h3 (by linarith : 0 < B - 1)
  have hmain : B ^ (jstar.val + 1) ≤ |coeff jstar * B ^ (jstar.val + 1)| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hBpos) _)]
    have h1 : (1 : ℤ) ≤ |coeff jstar| := Int.one_le_abs hjstar_ne
    have hpow_nn : 0 ≤ B ^ (jstar.val + 1) := pow_nonneg (le_of_lt hBpos) _
    nlinarith
  have htri : |coeff jstar * B ^ (jstar.val + 1)| - |tail| ≤
      |coeff jstar * B ^ (jstar.val + 1) + tail| := by
    have := abs_sub_abs_le_abs_sub (coeff jstar * B ^ (jstar.val + 1)) (-tail)
    simpa [sub_neg_eq_add] using this
  have hpow_ge_B : B ≤ B ^ (jstar.val + 1) := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ (jstar.val + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  rw [hsplit]
  linarith

/-- Sum-difference decomposition into leading super-increasing term `L` and perturbation `E`. -/
private theorem sumValInt_sub_decomp {k n : ℕ} (hk : 2 ≤ k)
    (a : Fin (k - 1) → Fin (n - 1) → ℤ) (c : Fin (n - 1) → ℤ)
    (p q : Fin k → Fin n) :
    let d : Fin k → ℤ := fun m ↦ (p m).val - (q m).val
    let L : ℤ := ∑ j : Fin (k - 1),
      (d ⟨j.val, by omega⟩ + d ⟨k - 1, by omega⟩) * (baseB k n) ^ (j.val + 1)
    let E : ℤ :=
      (∑ j : Fin (k - 1),
        (prefixSum (a j) (p ⟨j.val, by omega⟩) - prefixSum (a j) (q ⟨j.val, by omega⟩))) +
      (prefixSum c (p ⟨k - 1, by omega⟩) - prefixSum c (q ⟨k - 1, by omega⟩))
    (∑ m : Fin k, mkSeqInt k n a c m (p m)) - (∑ m : Fin k, mkSeqInt k n a c m (q m)) =
      L + E := by
  intro d L E
  have hsplit_fin : ∀ f : Fin k → ℤ,
      ∑ m : Fin k, f m =
        (∑ j : Fin (k - 1), f ⟨j.val, by omega⟩) + f ⟨k - 1, by omega⟩ := by
    intro f
    let g : Fin ((k - 1) + 1) → ℤ := fun m ↦ f ⟨m.val, by omega⟩
    have h1 : ∑ m : Fin k, f m = ∑ m : Fin ((k - 1) + 1), g m := by
      refine Finset.sum_bij (fun m _ ↦ ⟨m.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
      · intro m _; exact ⟨⟨m.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [h1, Fin.sum_univ_castSucc]
    rfl
  rw [hsplit_fin (fun m ↦ mkSeqInt k n a c m (p m)),
      hsplit_fin (fun m ↦ mkSeqInt k n a c m (q m))]
  have hlt_eq : ∀ (j : Fin (k - 1)) (r : Fin n),
      mkSeqInt k n a c ⟨j.val, by omega⟩ r =
        (r.val : ℤ) * (baseB k n) ^ (j.val + 1) + prefixSum (a j) r := by
    intro j r
    unfold mkSeqInt
    simp only [j.isLt, ↓reduceDIte]
  have hlast_eq : ∀ r : Fin n,
      mkSeqInt k n a c ⟨k - 1, by omega⟩ r =
        (r.val : ℤ) * (∑ j : Fin (k - 1), (baseB k n) ^ (j.val + 1)) + prefixSum c r := by
    intro r
    unfold mkSeqInt
    have hnot : ¬ (k - 1 < k - 1) := by omega
    simp only [hnot, ↓reduceDIte]
  simp_rw [hlt_eq, hlast_eq]
  simp only [L, E, d, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
    add_mul, sub_mul]
  ring

private theorem abs_E_le {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (a : Fin (k - 1) → Fin (n - 1) → ℤ) (c : Fin (n - 1) → ℤ)
    (ha : ∀ m u, |a m u| ≤ 2) (hc : ∀ u, |c u| ≤ 2) (p q : Fin k → Fin n) :
    |(∑ j : Fin (k - 1),
        (prefixSum (a j) (p ⟨j.val, by omega⟩) - prefixSum (a j) (q ⟨j.val, by omega⟩))) +
      (prefixSum c (p ⟨k - 1, by omega⟩) - prefixSum c (q ⟨k - 1, by omega⟩))| <
      2 * (k : ℤ) * (n : ℤ) := by
  have h1 : |∑ j : Fin (k - 1),
      (prefixSum (a j) (p ⟨j.val, by omega⟩) - prefixSum (a j) (q ⟨j.val, by omega⟩))| ≤
      ((k - 1 : ℕ) : ℤ) * (2 * (n - 1 : ℤ)) := by
    calc |∑ j : Fin (k - 1),
          (prefixSum (a j) (p ⟨j.val, by omega⟩) - prefixSum (a j) (q ⟨j.val, by omega⟩))|
      _ ≤ ∑ j : Fin (k - 1),
          |prefixSum (a j) (p ⟨j.val, by omega⟩) - prefixSum (a j) (q ⟨j.val, by omega⟩)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (k - 1), (2 * (n - 1 : ℤ)) :=
          Finset.sum_le_sum fun j _ ↦ abs_prefixSum_sub_le (a j) (ha j) _ _
      _ = ((k - 1 : ℕ) : ℤ) * (2 * (n - 1 : ℤ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : |prefixSum c (p ⟨k - 1, by omega⟩) - prefixSum c (q ⟨k - 1, by omega⟩)| ≤
      2 * (n - 1 : ℤ) := abs_prefixSum_sub_le c hc _ _
  have htri := abs_add_le
    (∑ j : Fin (k - 1),
      (prefixSum (a j) (p ⟨j.val, by omega⟩) - prefixSum (a j) (q ⟨j.val, by omega⟩)))
    (prefixSum c (p ⟨k - 1, by omega⟩) - prefixSum c (q ⟨k - 1, by omega⟩))
  have hk_cast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hk_pos : (2 : ℤ) ≤ k := by exact_mod_cast hk
  have hn_pos : (2 : ℤ) ≤ n := by exact_mod_cast hn
  rw [hk_cast] at h1
  nlinarith

/-- Base perturbation: `a = 2` everywhere, `c = -1` everywhere. -/
private def baseA (k n : ℕ) : Fin (k - 1) → Fin (n - 1) → ℤ := fun _ _ ↦ 2
private def baseC (n : ℕ) : Fin (n - 1) → ℤ := fun _ ↦ -1

/-- Flip perturbation for a target tuple `t : Fin k → Fin (n - 1)`: sets `a_m(t_m) = 0` (else `2`)
for `m < k - 1` and `c(t_{k-1}) = 1` (else `-1`). -/
private def flipA {k n : ℕ} (t : Fin k → Fin (n - 1)) : Fin (k - 1) → Fin (n - 1) → ℤ :=
  fun m u ↦ if u = t ⟨m.val, by omega⟩ then 0 else 2

private def flipC {k n : ℕ} (hk : 2 ≤ k) (t : Fin k → Fin (n - 1)) : Fin (n - 1) → ℤ :=
  fun u ↦ if u = t ⟨k - 1, by omega⟩ then 1 else -1

/-- The two tuples `pFlip t` and `qFlip t` whose relative order flips between `base` and
`flip t`. -/
private def pFlip {k n : ℕ} (t : Fin k → Fin (n - 1)) : Fin k → Fin n :=
  fun m ↦ if m.val < k - 1 then ⟨(t m).val + 1, by omega⟩ else ⟨(t m).val, by omega⟩

private def qFlip {k n : ℕ} (t : Fin k → Fin (n - 1)) : Fin k → Fin n :=
  fun m ↦ if m.val < k - 1 then ⟨(t m).val, by omega⟩ else ⟨(t m).val + 1, by omega⟩

private theorem pFlip_injective {k n : ℕ} :
    Function.Injective (pFlip (k := k) (n := n)) := by
  intro t₁ t₂ h
  funext m
  have hm := congrFun h m
  unfold pFlip at hm
  split_ifs at hm
  · simp only [Fin.ext_iff] at hm ⊢
    omega
  · simp only [Fin.ext_iff] at hm ⊢
    exact hm

private theorem prefixSum_sub_range {n : ℕ} (f : Fin (n - 1) → ℤ)
    {r s : Fin n} (hrs : s.val ≤ r.val) :
    prefixSum f r - prefixSum f s =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (n - 1) ↦ s.val ≤ u.val ∧ u.val < r.val), f u := by
  simp only [prefixSum, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h1 : u.val < r.val <;> by_cases h2 : u.val < s.val
  · have : ¬ (s.val ≤ u.val ∧ u.val < r.val) := by omega
    simp [h1, h2]
  · have : s.val ≤ u.val ∧ u.val < r.val := by omega
    simp [h1, h2, this]
  · omega
  · have : ¬ (s.val ≤ u.val ∧ u.val < r.val) := by omega
    simp [h1, h2]

private theorem card_filter_Ico_fin {n : ℕ} {a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    (Finset.univ.filter (fun u : Fin (n - 1) ↦ a ≤ u.val ∧ u.val < b)).card = b - a := by
  have hbij : (Finset.univ.filter (fun u : Fin (n - 1) ↦ a ≤ u.val ∧ u.val < b)).card =
      (Finset.Ico a b).card := by
    refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hu).2
    · intro u₁ _ u₂ _ h
      exact Fin.ext h
    · intro m hm
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
      exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

/-- When `L(p, q) = 0` and `d_{k-1} < 0` (i.e. `D = q_{k-1} - p_{k-1} ≥ 1`), the base sum
difference is strictly positive, and the flip sum difference is strictly negative iff
`p = pFlip t ∧ q = qFlip t` and strictly positive otherwise. -/
private theorem degenerate_E_sign {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (t : Fin k → Fin (n - 1)) {p q : Fin k → Fin n}
    (hL0 : ∀ j : Fin (k - 1),
      ((p ⟨j.val, by omega⟩).val : ℤ) - (q ⟨j.val, by omega⟩).val +
        (((p ⟨k - 1, by omega⟩).val : ℤ) - (q ⟨k - 1, by omega⟩).val) = 0)
    (hDpos : (p ⟨k - 1, by omega⟩).val < (q ⟨k - 1, by omega⟩).val) :
    let EBase : ℤ :=
      (∑ j : Fin (k - 1),
        (prefixSum (baseA k n j) (p ⟨j.val, by omega⟩) -
          prefixSum (baseA k n j) (q ⟨j.val, by omega⟩))) +
      (prefixSum (baseC n) (p ⟨k - 1, by omega⟩) - prefixSum (baseC n) (q ⟨k - 1, by omega⟩))
    let EFlip : ℤ :=
      (∑ j : Fin (k - 1),
        (prefixSum (flipA t j) (p ⟨j.val, by omega⟩) -
          prefixSum (flipA t j) (q ⟨j.val, by omega⟩))) +
      (prefixSum (flipC hk t) (p ⟨k - 1, by omega⟩) -
        prefixSum (flipC hk t) (q ⟨k - 1, by omega⟩))
    0 < EBase ∧
    (p = pFlip t ∧ q = qFlip t → EFlip < 0) ∧
    (¬ (p = pFlip t ∧ q = qFlip t) → 0 < EFlip) := by
  intro EBase EFlip
  set D : ℕ := (q ⟨k - 1, by omega⟩).val - (p ⟨k - 1, by omega⟩).val
  have hD1 : 1 ≤ D := by omega
  have hpq_j : ∀ j : Fin (k - 1),
      (q ⟨j.val, by omega⟩).val + D = (p ⟨j.val, by omega⟩).val := by
    intro j
    have := hL0 j
    omega
  have hEBase_pos : 0 < EBase := by
    have hsumA : ∑ j : Fin (k - 1),
        (prefixSum (baseA k n j) (p ⟨j.val, by omega⟩) -
          prefixSum (baseA k n j) (q ⟨j.val, by omega⟩)) =
        ((k - 1 : ℕ) : ℤ) * (2 * (D : ℤ)) := by
      have hterm : ∀ j : Fin (k - 1),
          prefixSum (baseA k n j) (p ⟨j.val, by omega⟩) -
            prefixSum (baseA k n j) (q ⟨j.val, by omega⟩) = 2 * (D : ℤ) := by
        intro j
        have hle : (q ⟨j.val, by omega⟩).val ≤ (p ⟨j.val, by omega⟩).val := by
          have := hpq_j j; omega
        rw [prefixSum_sub_range _ hle]
        simp only [baseA, Finset.sum_const, nsmul_eq_mul,
          card_filter_Ico_fin hle (p ⟨j.val, by omega⟩).isLt]
        have hsub : (p ⟨j.val, by omega⟩).val - (q ⟨j.val, by omega⟩).val = D := by
          have := hpq_j j; omega
        rw [hsub]; ring
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsumC : prefixSum (baseC n) (p ⟨k - 1, by omega⟩) -
        prefixSum (baseC n) (q ⟨k - 1, by omega⟩) = (D : ℤ) := by
      have hneg := prefixSum_sub_range (baseC n) (le_of_lt hDpos)
      simp only [baseC, Finset.sum_const, nsmul_eq_mul,
        card_filter_Ico_fin (le_of_lt hDpos) (q ⟨k - 1, by omega⟩).isLt] at hneg
      linarith
    have hk1 : (1 : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by omega
    have hD1Z : (1 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD1
    dsimp only [EBase]
    rw [hsumA, hsumC]
    nlinarith
  have htermA_ge : ∀ j : Fin (k - 1),
      2 * ((D : ℤ) - 1) ≤
        prefixSum (flipA t j) (p ⟨j.val, by omega⟩) -
          prefixSum (flipA t j) (q ⟨j.val, by omega⟩) := by
    intro j
    have hle : (q ⟨j.val, by omega⟩).val ≤ (p ⟨j.val, by omega⟩).val := by
      have := hpq_j j; omega
    rw [prefixSum_sub_range _ hle]
    let I := Finset.univ.filter (fun u : Fin (n - 1) ↦
      (q ⟨j.val, by omega⟩).val ≤ u.val ∧ u.val < (p ⟨j.val, by omega⟩).val)
    have hcardI : I.card = D := by
      rw [card_filter_Ico_fin hle (p ⟨j.val, by omega⟩).isLt]
      have := hpq_j j; omega
    have hsum : ∑ u ∈ I, flipA t j u =
        (2 : ℤ) * (I.card : ℤ) - (if t ⟨j.val, by omega⟩ ∈ I then 2 else 0) := by
      have hrewrite : ∀ u ∈ I, flipA t j u = 2 - (if u = t ⟨j.val, by omega⟩ then 2 else 0) := by
        intro u _
        unfold flipA
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hdelta : ∑ u ∈ I, (if u = t ⟨j.val, by omega⟩ then (2 : ℤ) else 0) =
          if t ⟨j.val, by omega⟩ ∈ I then 2 else 0 := by
        simp [Finset.sum_ite_eq']
      rw [hdelta]
      ring
    rw [hsum, hcardI]
    split_ifs <;> omega
  have htermC_ge : (D : ℤ) - 2 ≤
      prefixSum (flipC hk t) (p ⟨k - 1, by omega⟩) -
        prefixSum (flipC hk t) (q ⟨k - 1, by omega⟩) := by
    have hneg := prefixSum_sub_range (flipC hk t) (le_of_lt hDpos)
    let J := Finset.univ.filter (fun u : Fin (n - 1) ↦
      (p ⟨k - 1, by omega⟩).val ≤ u.val ∧ u.val < (q ⟨k - 1, by omega⟩).val)
    have hcardJ : J.card = D :=
      card_filter_Ico_fin (le_of_lt hDpos) (q ⟨k - 1, by omega⟩).isLt
    have hsum : ∑ u ∈ J, flipC hk t u =
        -(J.card : ℤ) + (if t ⟨k - 1, by omega⟩ ∈ J then 2 else 0) := by
      have hrewrite : ∀ u ∈ J, flipC hk t u = -1 + (if u = t ⟨k - 1, by omega⟩ then 2 else 0) := by
        intro u _
        unfold flipC
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hdelta : ∑ u ∈ J, (if u = t ⟨k - 1, by omega⟩ then (2 : ℤ) else 0) =
          if t ⟨k - 1, by omega⟩ ∈ J then 2 else 0 := by
        simp [Finset.sum_ite_eq']
      rw [hdelta]
      ring
    rw [hsum, hcardJ] at hneg
    split_ifs at hneg <;> linarith
  refine ⟨hEBase_pos, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    have hA0 : ∀ j : Fin (k - 1),
        prefixSum (flipA t j) (pFlip t ⟨j.val, by omega⟩) -
          prefixSum (flipA t j) (qFlip t ⟨j.val, by omega⟩) = 0 := by
      intro j
      simp only [pFlip, qFlip, j.isLt, ↓reduceIte]
      rw [prefixSum_step (flipA t j)]
      simp [flipA]
    have hC1 : prefixSum (flipC hk t) (pFlip t ⟨k - 1, by omega⟩) -
        prefixSum (flipC hk t) (qFlip t ⟨k - 1, by omega⟩) = -1 := by
      have hnot : ¬ (k - 1 < k - 1) := by omega
      simp only [pFlip, qFlip, hnot, ↓reduceIte]
      have hst := prefixSum_step (flipC hk t) (r := (t ⟨k - 1, by omega⟩).val) (by omega)
      have hcval : flipC hk t ⟨(t ⟨k - 1, by omega⟩).val, by omega⟩ = 1 := by
        simp [flipC]
      linarith
    dsimp only [EFlip]
    simp_rw [hA0]
    rw [Finset.sum_const_zero, zero_add, hC1]
    omega
  · intro hne
    by_cases hD2 : 2 ≤ D
    · have hsumA_ge : 2 * ((D : ℤ) - 1) ≤
          ∑ j : Fin (k - 1),
            (prefixSum (flipA t j) (p ⟨j.val, by omega⟩) -
              prefixSum (flipA t j) (q ⟨j.val, by omega⟩)) := by
        have h0 : (⟨0, by omega⟩ : Fin (k - 1)) ∈ Finset.univ := Finset.mem_univ _
        have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (k - 1))),
            0 ≤ prefixSum (flipA t j) (p ⟨j.val, by omega⟩) -
              prefixSum (flipA t j) (q ⟨j.val, by omega⟩) := by
          intro j _
          have := htermA_ge j
          omega
        exact (htermA_ge ⟨0, by omega⟩).trans (Finset.single_le_sum hnn h0)
      have hD2Z : (2 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD2
      dsimp only [EFlip]
      linarith
    · have hDeq1 : D = 1 := by omega
      have hA_eq : ∀ j : Fin (k - 1),
          prefixSum (flipA t j) (p ⟨j.val, by omega⟩) -
            prefixSum (flipA t j) (q ⟨j.val, by omega⟩) =
          flipA t j ⟨(q ⟨j.val, by omega⟩).val, by have := hpq_j j; omega⟩ := by
        intro j
        have hqj_lt : (q ⟨j.val, by omega⟩).val + 1 < n := by
          have := hpq_j j; have := (p ⟨j.val, by omega⟩).isLt; omega
        have hpeq : p ⟨j.val, by omega⟩ = ⟨(q ⟨j.val, by omega⟩).val + 1, hqj_lt⟩ := by
          apply Fin.ext; dsimp only; have := hpq_j j; omega
        have hst := prefixSum_step (flipA t j) hqj_lt
        have hqeq : (⟨(q ⟨j.val, by omega⟩).val, Nat.lt_of_succ_lt hqj_lt⟩ : Fin n) =
            q ⟨j.val, by omega⟩ := Fin.ext rfl
        rw [← hpeq, hqeq] at hst
        exact hst
      have hC_eq : prefixSum (flipC hk t) (p ⟨k - 1, by omega⟩) -
          prefixSum (flipC hk t) (q ⟨k - 1, by omega⟩) =
          -flipC hk t ⟨(p ⟨k - 1, by omega⟩).val, by omega⟩ := by
        have hpk_lt : (p ⟨k - 1, by omega⟩).val + 1 < n := by
          have := (q ⟨k - 1, by omega⟩).isLt; omega
        have hqeq : q ⟨k - 1, by omega⟩ = ⟨(p ⟨k - 1, by omega⟩).val + 1, hpk_lt⟩ := by
          apply Fin.ext; dsimp only; omega
        have hst := prefixSum_step (flipC hk t) hpk_lt
        have hpeq : (⟨(p ⟨k - 1, by omega⟩).val, Nat.lt_of_succ_lt hpk_lt⟩ : Fin n) =
            p ⟨k - 1, by omega⟩ := Fin.ext rfl
        rw [← hqeq, hpeq] at hst
        linarith
      have hA_nn : ∀ j : Fin (k - 1),
          0 ≤ flipA t j ⟨(q ⟨j.val, by omega⟩).val, by have := hpq_j j; omega⟩ := by
        intro j; unfold flipA; split_ifs <;> omega
      dsimp only [EFlip]
      simp_rw [hA_eq]
      rw [hC_eq]
      by_cases hlast_eq : (p ⟨k - 1, by omega⟩).val = (t ⟨k - 1, by omega⟩).val
      · have hex : ∃ j : Fin (k - 1),
            (q ⟨j.val, by omega⟩).val ≠ (t ⟨j.val, by omega⟩).val := by
          by_contra hall
          push Not at hall
          apply hne
          constructor
          · funext m
            have hm_lt : m.val < k := m.isLt
            unfold pFlip
            by_cases hm : m.val < k - 1
            · simp only [hm, ↓reduceIte]
              have h1 := hpq_j ⟨m.val, hm⟩
              have h2 := hall ⟨m.val, hm⟩
              have hme : (⟨m.val, by omega⟩ : Fin k) = m := Fin.ext rfl
              rw [hme] at h1 h2
              apply Fin.ext; dsimp only; omega
            · simp only [hm, ↓reduceIte]
              have hmeq : m = ⟨k - 1, by omega⟩ := by apply Fin.ext; dsimp only; omega
              rw [hmeq]
              apply Fin.ext; dsimp only; exact hlast_eq
          · funext m
            have hm_lt : m.val < k := m.isLt
            unfold qFlip
            by_cases hm : m.val < k - 1
            · simp only [hm, ↓reduceIte]
              have h2 := hall ⟨m.val, hm⟩
              have hme : (⟨m.val, by omega⟩ : Fin k) = m := Fin.ext rfl
              rw [hme] at h2
              apply Fin.ext; dsimp only; exact h2
            · simp only [hm, ↓reduceIte]
              have hmeq : m = ⟨k - 1, by omega⟩ := by apply Fin.ext; dsimp only; omega
              rw [hmeq]
              apply Fin.ext; dsimp only; omega
        obtain ⟨j₀, hj₀⟩ := hex
        have h2le : (2 : ℤ) ≤ ∑ j : Fin (k - 1),
            flipA t j ⟨(q ⟨j.val, by omega⟩).val, by have := hpq_j j; omega⟩ := by
          have hj0val : flipA t j₀ ⟨(q ⟨j₀.val, by omega⟩).val,
              by have := hpq_j j₀; omega⟩ = 2 := by
            unfold flipA
            have hne_fin : (⟨(q ⟨j₀.val, by omega⟩).val, by have := hpq_j j₀; omega⟩ :
                Fin (n - 1)) ≠ t ⟨j₀.val, by omega⟩ := fun h ↦ hj₀ (congrArg Fin.val h)
            simp [hne_fin]
          rw [← hj0val]
          exact Finset.single_le_sum (fun j _ ↦ hA_nn j) (Finset.mem_univ j₀)
        have hc_le : flipC hk t ⟨(p ⟨k - 1, by omega⟩).val, by omega⟩ ≤ 1 := by
          unfold flipC; split_ifs <;> omega
        linarith
      · have hne_fin : (⟨(p ⟨k - 1, by omega⟩).val, by omega⟩ : Fin (n - 1)) ≠
            t ⟨k - 1, by omega⟩ := fun h ↦ hlast_eq (congrArg Fin.val h)
        have hc_val : flipC hk t ⟨(p ⟨k - 1, by omega⟩).val, by omega⟩ = -1 := by
          simp [flipC, hne_fin]
        have hsum_nn : 0 ≤ ∑ j : Fin (k - 1),
            flipA t j ⟨(q ⟨j.val, by omega⟩).val, by have := hpq_j j; omega⟩ :=
          Finset.sum_nonneg fun j _ ↦ hA_nn j
        rw [hc_val]
        linarith

/-- Main order-comparison dichotomy between `base` and `flip t`. -/
private theorem base_vs_flip_comparisons {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (t : Fin k → Fin (n - 1)) :
    let XBase := mkSeqReal k n (baseA k n) (baseC n)
    let XFlip := mkSeqReal k n (flipA t) (flipC hk t)
    (kFoldSumVal XBase (qFlip t) < kFoldSumVal XBase (pFlip t)) ∧
    (kFoldSumVal XFlip (pFlip t) < kFoldSumVal XFlip (qFlip t)) ∧
    (∀ p q : Fin k → Fin n,
      ¬ (p = pFlip t ∧ q = qFlip t) → ¬ (p = qFlip t ∧ q = pFlip t) →
      (kFoldSumVal XBase p ≤ kFoldSumVal XBase q ↔
        kFoldSumVal XFlip p ≤ kFoldSumVal XFlip q)) := by
  intro XBase XFlip
  have hba : ∀ m u, |baseA k n m u| ≤ 2 := fun _ _ ↦ by simp [baseA]
  have hbc : ∀ u, |baseC n u| ≤ 2 := fun _ ↦ by simp [baseC]
  have hfa : ∀ m u, |flipA t m u| ≤ 2 := fun m u ↦ by unfold flipA; split_ifs <;> simp
  have hfc : ∀ u, |flipC hk t u| ≤ 2 := fun u ↦ by unfold flipC; split_ifs <;> simp
  have hsum_cast : ∀ (a : Fin (k - 1) → Fin (n - 1) → ℤ) (c : Fin (n - 1) → ℤ)
      (p : Fin k → Fin n),
      kFoldSumVal (mkSeqReal k n a c) p = ((∑ m : Fin k, mkSeqInt k n a c m (p m) : ℤ) : ℝ) :=
    fun a c p ↦ kFoldSumVal_intCast (mkSeqInt k n a c) p
  have hB_ge : 8 * (n : ℤ) + 1 ≤ baseB k n := by
    unfold baseB
    have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hdiff_sign : ∀ (p q : Fin k → Fin n),
      ¬ (p = pFlip t ∧ q = qFlip t) → ¬ (p = qFlip t ∧ q = pFlip t) →
      (∑ m : Fin k, mkSeqInt k n (baseA k n) (baseC n) m (p m) ≤
        ∑ m : Fin k, mkSeqInt k n (baseA k n) (baseC n) m (q m) ↔
      ∑ m : Fin k, mkSeqInt k n (flipA t) (flipC hk t) m (p m) ≤
        ∑ m : Fin k, mkSeqInt k n (flipA t) (flipC hk t) m (q m)) := by
    intro p q hne1 hne2
    have hdecB := sumValInt_sub_decomp hk (baseA k n) (baseC n) p q
    have hdecF := sumValInt_sub_decomp hk (flipA t) (flipC hk t) p q
    set d : Fin k → ℤ := fun m ↦ (p m).val - (q m).val
    set coeff : Fin (k - 1) → ℤ := fun j ↦ d ⟨j.val, by omega⟩ + d ⟨k - 1, by omega⟩
    set L : ℤ := ∑ j : Fin (k - 1), coeff j * (baseB k n) ^ (j.val + 1)
    by_cases hL : ∃ j : Fin (k - 1), coeff j ≠ 0
    · have hcbound : ∀ j : Fin (k - 1), |coeff j| ≤ 2 * (n : ℤ) := by
        intro j
        have h1 : (p ⟨j.val, by omega⟩).val < n := (p _).isLt
        have h2 : (q ⟨j.val, by omega⟩).val < n := (q _).isLt
        have h3 : (p ⟨k - 1, by omega⟩).val < n := (p _).isLt
        have h4 : (q ⟨k - 1, by omega⟩).val < n := (q _).isLt
        rw [abs_le]
        dsimp only [coeff, d]
        omega
      have hLge : baseB k n ≤ 2 * |L| :=
        abs_weighted_sum_ge (by omega) hB_ge coeff hcbound hL
      have hEB := abs_E_le hk hn (baseA k n) (baseC n) hba hbc p q
      have hEF := abs_E_le hk hn (flipA t) (flipC hk t) hfa hfc p q
      have hBval : baseB k n = 20 * (k : ℤ) * (n : ℤ) := rfl
      rcases lt_or_gt_of_ne (show L ≠ 0 by
        intro h0; rw [h0, abs_zero, mul_zero] at hLge
        have : (2 : ℤ) ≤ k := by exact_mod_cast hk
        have : (2 : ℤ) ≤ n := by exact_mod_cast hn
        nlinarith) with hLneg | hLpos
      · have hLabs : |L| = -L := abs_of_neg hLneg
        rw [hLabs] at hLge
        have hB1 : (∑ m : Fin k, mkSeqInt k n (baseA k n) (baseC n) m (p m)) -
            (∑ m : Fin k, mkSeqInt k n (baseA k n) (baseC n) m (q m)) < 0 := by
          have := (abs_lt.mp hEB).2; linarith
        have hF1 : (∑ m : Fin k, mkSeqInt k n (flipA t) (flipC hk t) m (p m)) -
            (∑ m : Fin k, mkSeqInt k n (flipA t) (flipC hk t) m (q m)) < 0 := by
          have := (abs_lt.mp hEF).2; linarith
        constructor <;> intro _ <;> linarith
      · have hLabs : |L| = L := abs_of_pos hLpos
        rw [hLabs] at hLge
        have hB1 : 0 < (∑ m : Fin k, mkSeqInt k n (baseA k n) (baseC n) m (p m)) -
            (∑ m : Fin k, mkSeqInt k n (baseA k n) (baseC n) m (q m)) := by
          have := (abs_lt.mp hEB).1; linarith
        have hF1 : 0 < (∑ m : Fin k, mkSeqInt k n (flipA t) (flipC hk t) m (p m)) -
            (∑ m : Fin k, mkSeqInt k n (flipA t) (flipC hk t) m (q m)) := by
          have := (abs_lt.mp hEF).1; linarith
        constructor <;> intro h <;> linarith
    · push Not at hL
      have hLzero : L = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hL j, zero_mul]
      rcases lt_trichotomy (p ⟨k - 1, by omega⟩).val (q ⟨k - 1, by omega⟩).val with hlt | heq | hgt
      · obtain ⟨hEBpos, _, hEFpos⟩ := degenerate_E_sign hk hn t hL hlt
        have hF := hEFpos hne1
        have hLzero' : ∑ j : Fin (k - 1),
            (d ⟨j.val, by omega⟩ + d ⟨k - 1, by omega⟩) * (baseB k n) ^ (j.val + 1) = 0 := hLzero
        dsimp only at hdecB hdecF
        rw [hLzero', zero_add] at hdecB hdecF
        constructor <;> intro h <;> linarith
      · have hpq : p = q := by
          funext m
          have hm_lt : m.val < k := m.isLt
          by_cases hm : m.val < k - 1
          · have h1 := hL ⟨m.val, hm⟩
            have hme : (⟨m.val, by omega⟩ : Fin k) = m := Fin.ext rfl
            dsimp only [coeff, d] at h1
            rw [hme] at h1
            exact Fin.ext (by omega)
          · have hmeq : m = ⟨k - 1, by omega⟩ := by apply Fin.ext; dsimp only; omega
            rw [hmeq]
            exact Fin.ext heq
        subst hpq
        simp
      · have hL_swap : ∀ j : Fin (k - 1),
            ((q ⟨j.val, by omega⟩).val : ℤ) - (p ⟨j.val, by omega⟩).val +
              (((q ⟨k - 1, by omega⟩).val : ℤ) - (p ⟨k - 1, by omega⟩).val) = 0 := by
          intro j
          have := hL j
          dsimp only [coeff, d] at this
          omega
        obtain ⟨hEBpos, _, hEFpos⟩ := degenerate_E_sign hk hn t hL_swap hgt
        have hF := hEFpos (fun ⟨h1, h2⟩ ↦ hne2 ⟨h2, h1⟩)
        have hdecB' := sumValInt_sub_decomp hk (baseA k n) (baseC n) q p
        have hdecF' := sumValInt_sub_decomp hk (flipA t) (flipC hk t) q p
        have hLzero' : ∑ j : Fin (k - 1),
            (((q ⟨j.val, by omega⟩).val : ℤ) - (p ⟨j.val, by omega⟩).val +
              (((q ⟨k - 1, by omega⟩).val : ℤ) - (p ⟨k - 1, by omega⟩).val)) *
              (baseB k n) ^ (j.val + 1) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hL_swap j, zero_mul]
        dsimp only at hdecB' hdecF'
        rw [hLzero', zero_add] at hdecB' hdecF'
        constructor <;> intro _ <;> linarith
  have hL_pq : ∀ j : Fin (k - 1),
      ((pFlip t ⟨j.val, by omega⟩).val : ℤ) - (qFlip t ⟨j.val, by omega⟩).val +
        (((pFlip t ⟨k - 1, by omega⟩).val : ℤ) - (qFlip t ⟨k - 1, by omega⟩).val) = 0 := by
    intro j
    have hnot : ¬ (k - 1 < k - 1) := by omega
    simp only [pFlip, qFlip, j.isLt, hnot, ↓reduceIte]
    omega
  have hlt_pq : (pFlip t ⟨k - 1, by omega⟩).val < (qFlip t ⟨k - 1, by omega⟩).val := by
    have hnot : ¬ (k - 1 < k - 1) := by omega
    simp only [pFlip, qFlip, hnot, ↓reduceIte]
    omega
  obtain ⟨hEBpos, hEFneg, _⟩ := degenerate_E_sign hk hn t hL_pq hlt_pq
  have hdecB_pq := sumValInt_sub_decomp hk (baseA k n) (baseC n) (pFlip t) (qFlip t)
  have hdecF_pq := sumValInt_sub_decomp hk (flipA t) (flipC hk t) (pFlip t) (qFlip t)
  have hLzero_pq : ∑ j : Fin (k - 1),
      (((pFlip t ⟨j.val, by omega⟩).val : ℤ) - (qFlip t ⟨j.val, by omega⟩).val +
        (((pFlip t ⟨k - 1, by omega⟩).val : ℤ) - (qFlip t ⟨k - 1, by omega⟩).val)) *
        (baseB k n) ^ (j.val + 1) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hL_pq j, zero_mul]
  dsimp only at hdecB_pq hdecF_pq
  rw [hLzero_pq, zero_add] at hdecB_pq hdecF_pq
  have hFlt := hEFneg ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum_cast, hsum_cast, Int.cast_lt]
    linarith
  · rw [hsum_cast, hsum_cast, Int.cast_lt]
    linarith
  · intro p q hne1 hne2
    rw [hsum_cast, hsum_cast, hsum_cast, hsum_cast, Int.cast_le, Int.cast_le]
    exact hdiff_sign p q hne1 hne2

/-- In any list containing both `u` and `v`, if `f u < f v` and the list is pairwise `f · ≤ f ·`,
then it cannot also be pairwise `g · ≤ g ·` when `g v < g u`. -/
private theorem pairwise_ne_of_reversed_order {α : Type*} {l : List α} {u v : α}
    {f g : α → ℝ} (hu : u ∈ l) (hv : v ∈ l)
    (h1 : l.Pairwise fun a b ↦ f a ≤ f b) (h2 : l.Pairwise fun a b ↦ g a ≤ g b)
    (hf : f u < f v) (hg : g v < g u) : False := by
  have hne : u ≠ v := fun h ↦ by subst h; exact lt_irrefl _ hf
  induction l with
  | nil => simp at hu
  | cons x xs ih =>
      obtain ⟨hx1, hxs1⟩ := List.pairwise_cons.mp h1
      obtain ⟨hx2, hxs2⟩ := List.pairwise_cons.mp h2
      simp only [List.mem_cons] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact hne rfl
      · exact not_lt_of_ge (hx2 v hv) hg
      · exact not_lt_of_ge (hx1 u hu) hf
      · exact ih hu hv hxs1 hxs2

/-- **Main Lower Bound Theorem (Corollary, `main.tex:239-241`)**:
for every $k \ge 2$, every $n \ge 1$, and every comparison-based $k$-fold sumset sorting algorithm
`prog`, there exists a strictly increasing input $X : \mathrm{Fin}\,k \to \mathrm{Fin}\,n \to
\mathbb{R}$ on which `prog` performs at least $(n - 1)^k$ comparisons. -/
theorem kFoldSumset_comparison_lower_bound {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {prog : FreeM (LEQuery (Fin k → Fin n)) (List (Fin k → Fin n))}
    (hsort : IsKFoldSumsetComparisonSort k n prog) :
    ∃ X : Fin k → Fin n → ℝ, (∀ m : Fin k, StrictMono (X m)) ∧
      (n - 1) ^ k ≤ prog.countQueries (sumsetOracle X) := by
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨fun _ _ ↦ 0, fun _ a b hab ↦ by omega, ?_⟩
    simp [Nat.zero_pow (by omega : 0 < k)]
  · have hn2 : 2 ≤ n := by omega
    let XBase := mkSeqReal k n (baseA k n) (baseC n)
    have hba : ∀ m u, |baseA k n m u| ≤ 2 := fun _ _ ↦ by simp [baseA]
    have hbc : ∀ u, |baseC n u| ≤ 2 := fun _ ↦ by simp [baseC]
    have hBaseStrict : ∀ m : Fin k, StrictMono (XBase m) := fun m a b hab ↦
      Int.cast_lt.mpr (mkSeqInt_strictMono hk hn2 (baseA k n) (baseC n) hba hbc m hab)
    refine ⟨XBase, hBaseStrict, ?_⟩
    classical
    let qp := queriedPairs (sumsetOracle XBase) prog
    let canon : (Fin k → Fin n) × (Fin k → Fin n) → (Fin k → Fin n) :=
      fun ab ↦ if (ab.1 ⟨k - 1, by omega⟩).val < (ab.2 ⟨k - 1, by omega⟩).val then ab.1 else ab.2
    have hsub : (Finset.univ : Finset (Fin k → Fin (n - 1))).image pFlip ⊆
        (qp.map canon).toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨t, _, rfl⟩ := hx
      let XFlip := mkSeqReal k n (flipA t) (flipC hk t)
      have hfa : ∀ m u, |flipA t m u| ≤ 2 := fun m u ↦ by unfold flipA; split_ifs <;> simp
      have hfc : ∀ u, |flipC hk t u| ≤ 2 := fun u ↦ by unfold flipC; split_ifs <;> simp
      have hFlipStrict : ∀ m : Fin k, StrictMono (XFlip m) := fun m a b hab ↦
        Int.cast_lt.mpr (mkSeqInt_strictMono hk hn2 (flipA t) (flipC hk t) hfa hfc m hab)
      have hFlipMono : ∀ m : Fin k, Monotone (XFlip m) := fun m ↦ (hFlipStrict m).monotone
      obtain ⟨hB_lt, hF_lt, hagree_other⟩ := base_vs_flip_comparisons hk hn2 t
      obtain ⟨hpermB, hpairB⟩ := hsort XBase (fun m ↦ (hBaseStrict m).monotone)
      obtain ⟨hpermF, hpairF⟩ := hsort XFlip hFlipMono
      have hne_eval : prog.eval (sumsetOracle XBase) ≠ prog.eval (sumsetOracle XFlip) := by
        intro heq
        rw [heq] at hpairB
        have hp_mem : pFlip t ∈ prog.eval (sumsetOracle XFlip) :=
          hpermF.mem_iff.mpr (by simp)
        have hq_mem : qFlip t ∈ prog.eval (sumsetOracle XFlip) :=
          hpermF.mem_iff.mpr (by simp)
        exact pairwise_ne_of_reversed_order hq_mem hp_mem hpairB hpairF hB_lt hF_lt
      have hex_q : ∃ ab ∈ qp,
          (ab = (pFlip t, qFlip t) ∨ ab = (qFlip t, pFlip t)) := by
        by_contra hnone
        push Not at hnone
        apply hne_eval
        refine eval_eq_of_oracle_eq_on_queriedPairs _ _ prog fun ab hab ↦ ?_
        obtain ⟨h1, h2⟩ := hnone ab hab
        have hne1 : ¬ (ab.1 = pFlip t ∧ ab.2 = qFlip t) := fun ⟨a1, a2⟩ ↦ h1 (Prod.ext a1 a2)
        have hne2 : ¬ (ab.1 = qFlip t ∧ ab.2 = pFlip t) := fun ⟨a1, a2⟩ ↦ h2 (Prod.ext a1 a2)
        simp only [sumsetOracle, LEQuery.oracleOf_le, decide_eq_decide]
        exact hagree_other ab.1 ab.2 hne1 hne2
      obtain ⟨ab, hab, hcases⟩ := hex_q
      have hlt_pq : (pFlip t ⟨k - 1, by omega⟩).val < (qFlip t ⟨k - 1, by omega⟩).val := by
        have hnot : ¬ (k - 1 < k - 1) := by omega
        simp only [pFlip, qFlip, hnot, ↓reduceIte]
        omega
      have hcanon : canon ab = pFlip t := by
        rcases hcases with rfl | rfl
        · simp only [canon, hlt_pq, ↓reduceIte]
        · have hnotlt : ¬ ((qFlip t ⟨k - 1, by omega⟩).val < (pFlip t ⟨k - 1, by omega⟩).val) := by
            omega
          simp only [canon, hnotlt, ↓reduceIte]
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨ab, hab, hcanon⟩
    calc (n - 1) ^ k
      _ = (Finset.univ : Finset (Fin k → Fin (n - 1))).card := by
          simp
      _ = ((Finset.univ : Finset (Fin k → Fin (n - 1))).image pFlip).card :=
          (Finset.card_image_of_injective _ pFlip_injective).symm
      _ ≤ (qp.map canon).toFinset.card := Finset.card_le_card hsub
      _ ≤ (qp.map canon).length := List.toFinset_card_le _
      _ = qp.length := List.length_map _
      _ = prog.countQueries (sumsetOracle XBase) := queriedPairs_length _ _

/-- **Asymptotic Corollary (`main.tex:239-241`)**:
for every fixed $k \ge 2$, no comparison-based algorithm can beat $\Omega(n^k)$ comparisons on
the $k$-fold sumset sorting problem (with explicit constant $c = 2^{-k} > 0$ for all $n \ge 2$). -/
theorem kFoldSumset_comparison_omega (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (prog : FreeM (LEQuery (Fin k → Fin n)) (List (Fin k → Fin n))),
        IsKFoldSumsetComparisonSort k n prog →
        ∃ X : Fin k → Fin n → ℝ, (∀ m : Fin k, StrictMono (X m)) ∧
          c * (n : ℝ) ^ k ≤ (prog.countQueries (sumsetOracle X) : ℝ) := by
  refine ⟨(1 / 2 : ℝ) ^ k, by positivity, fun n hn prog hsort ↦ ?_⟩
  obtain ⟨X, hX, hlb⟩ := kFoldSumset_comparison_lower_bound hk (by omega) hsort
  refine ⟨X, hX, ?_⟩
  have hhalf : (1 / 2 : ℝ) * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hpow : (1 / 2 : ℝ) ^ k * (n : ℝ) ^ k ≤ ((n - 1 : ℕ) : ℝ) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hhalf k
  have hlbR : ((n - 1 : ℕ) : ℝ) ^ k ≤ (prog.countQueries (sumsetOracle X) : ℝ) := by
    exact_mod_cast hlb
  exact hpow.trans hlbR

/-! ### Conjecture `conj:dynamic-sumsets` (Dynamic Sumset Maintenance, `main.tex:248-255`) -/

/-- Multiset of all $k$-fold sums of $k$ lists of arbitrary lengths over an additive monoid. -/
@[expose] def listKFoldSums {α : Type*} [Add α] [Zero α] : (k : ℕ) → (Fin k → List α) → List α
  | 0, _ => [0]
  | k + 1, ls =>
      (ls (Fin.last k)).flatMap fun x ↦
        (listKFoldSums k fun m ↦ ls m.castSucc).map fun s ↦ s + x

/-- Comparison-based sorted insertion of `a` into a list using `LEQuery α`. -/
@[expose] def listInsertSortedQuery {α : Type} (a : α) : List α → FreeM (LEQuery α) (List α)
  | [] => pure [a]
  | x :: xs => do
      if ← LEQuery.ask a x then pure (a :: x :: xs)
      else (x :: ·) <$> listInsertSortedQuery a xs

/-- Comparison-based removal of one occurrence of `a` from a list using `LEQuery α`
(testing equality via `a ≤ x ∧ x ≤ a`). -/
@[expose] def listDeleteOneQuery {α : Type} (a : α) : List α → FreeM (LEQuery α) (List α)
  | [] => pure []
  | x :: xs => do
      let b1 ← LEQuery.ask a x
      let b2 ← LEQuery.ask x a
      if b1 && b2 then pure xs else (x :: ·) <$> listDeleteOneQuery a xs

/-- Pure sorted insertion under a `LinearOrder α`. -/
@[expose] def listInsertSorted {α : Type*} [LinearOrder α] (a : α) : List α → List α
  | [] => [a]
  | x :: xs => if a ≤ x then a :: x :: xs else x :: listInsertSorted a xs

/-- Pure single-occurrence deletion under a `LinearOrder α`. -/
@[expose] def listDeleteOne {α : Type*} [LinearOrder α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if a = x then xs else x :: listDeleteOne a xs

/-- Oracle-polymorphic comparison-based dynamic data structure maintaining the sorted $k$-fold
sumset of $k$ sorted lists under insertions and deletions (`conj:dynamic-sumsets`,
`main.tex:248-255`). Because operations receive only `[AddCommMonoid α]` and access the order
exclusively through `LEQuery α`, `FreeM.countQueries` enforces genuine comparison cost. -/
structure DynamicSumsetDataStructure (k : ℕ) where
  /-- Internal state type parameterized by the key carrier `α`. -/
  State : Type → Type
  /-- The $k$ currently maintained sorted lists. -/
  lists : ∀ {α : Type}, State α → Fin k → List α
  /-- The currently maintained sorted $k$-fold sumset. -/
  sumset : ∀ {α : Type}, State α → List α
  /-- Validity invariant for a given `LinearOrder α`. -/
  Valid : ∀ {α : Type} [AddCommMonoid α] [LinearOrder α], State α → Prop
  /-- Comparison-based initialization from $k$ sorted lists. -/
  init : ∀ {α : Type} [AddCommMonoid α], (Fin k → List α) → FreeM (LEQuery α) (State α)
  /-- Comparison-based insertion of `x` into list `i`. -/
  insertElem : ∀ {α : Type} [AddCommMonoid α],
    State α → Fin k → α → FreeM (LEQuery α) (State α)
  /-- Comparison-based deletion of one occurrence of `x` from list `i`. -/
  deleteElem : ∀ {α : Type} [AddCommMonoid α],
    State α → Fin k → α → FreeM (LEQuery α) (State α)
  /-- Validity implies every list is sorted and `sumset` is the sorted $k$-fold sumset. -/
  valid_sound : ∀ {α : Type} [AddCommMonoid α] [LinearOrder α] (s : State α), Valid s →
    (∀ i, (lists s i).Pairwise (· ≤ ·)) ∧
    (sumset s).Pairwise (· ≤ ·) ∧
    (sumset s).Perm (listKFoldSums k (lists s))
  /-- Initialization produces a valid state storing `ls`. -/
  init_spec : ∀ {α : Type} [AddCommMonoid α] [LinearOrder α] (ls : Fin k → List α),
    (∀ i, (ls i).Pairwise (· ≤ ·)) →
    let s := (init ls).eval (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b))
    Valid s ∧ lists s = ls
  /-- Insertion preserves validity and inserts `x` into list `i`. -/
  insert_spec : ∀ {α : Type} [AddCommMonoid α] [LinearOrder α] (s : State α) (i : Fin k) (x : α),
    Valid s →
    let s' := (insertElem s i x).eval (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b))
    Valid s' ∧ lists s' = Function.update (lists s) i (listInsertSorted x (lists s i))
  /-- Deletion preserves validity and deletes one occurrence of `x` from list `i`. -/
  delete_spec : ∀ {α : Type} [AddCommMonoid α] [LinearOrder α] (s : State α) (i : Fin k) (x : α),
    Valid s →
    let s' := (deleteElem s i x).eval (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b))
    Valid s' ∧ lists s' = Function.update (lists s) i (listDeleteOne x (lists s i))

/-- **Conjecture (Dynamic Sumset Maintenance)** (`conj:dynamic-sumsets`, `main.tex:248-255`):
there exists an oracle-polymorphic comparison-based dynamic data structure maintaining the sorted
$k$-fold sumset of $k$ sorted lists of size at most $n$ under insertions and deletions in
amortized $\tilde{O}(n^{k-1}) = O(n^{k-1} (\log n)^d)$ comparisons per update (expressed via a
potential function $\Phi$). -/
@[expose] def DynamicSumsetMaintenanceConjecture (k : ℕ) : Prop :=
  ∃ (ds : DynamicSumsetDataStructure k) (C d : ℕ)
    (Φ : ∀ {α : Type} [AddCommMonoid α] [LinearOrder α], ds.State α → ℕ),
    (∀ {α : Type} [AddCommMonoid α] [LinearOrder α] (ls : Fin k → List α),
      (∀ i, (ls i).Pairwise (· ≤ ·)) →
      Φ ((ds.init ls).eval (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b))) = 0) ∧
    (∀ {α : Type} [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
      (s : ds.State α) (i : Fin k) (x : α) (n : ℕ),
      ds.Valid s → 2 ≤ n → (∀ j, (ds.lists s j).length ≤ n) →
      let o : {ι : Type} → LEQuery α ι → ι := LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)
      (ds.insertElem s i x).countQueries o + Φ ((ds.insertElem s i x).eval o) ≤
        Φ s + C * n ^ (k - 1) * (Nat.clog 2 n + 1) ^ d ∧
      (ds.deleteElem s i x).countQueries o + Φ ((ds.deleteElem s i x).eval o) ≤
        Φ s + C * n ^ (k - 1) * (Nat.clog 2 n + 1) ^ d)

private theorem listInsertSortedQuery_eval {α : Type} [LinearOrder α] (a : α) (l : List α) :
    (listInsertSortedQuery a l).eval (LEQuery.oracleOf fun x y : α ↦ decide (x ≤ y)) =
      listInsertSorted a l := by
  induction l with
  | nil => simp [listInsertSortedQuery, listInsertSorted, FreeM.eval_pure]
  | cons x xs ih =>
      unfold listInsertSortedQuery listInsertSorted
      by_cases h : a ≤ x
      · simp [FreeM.eval_bind, LEQuery.oracleOf_le, h, FreeM.eval_pure]
      · simp [FreeM.eval_bind, LEQuery.oracleOf_le, h, FreeM.eval_map, ih]

private theorem listDeleteOneQuery_eval {α : Type} [LinearOrder α] (a : α) (l : List α) :
    (listDeleteOneQuery a l).eval (LEQuery.oracleOf fun x y : α ↦ decide (x ≤ y)) =
      listDeleteOne a l := by
  induction l with
  | nil => simp [listDeleteOneQuery, listDeleteOne, FreeM.eval_pure]
  | cons x xs ih =>
      unfold listDeleteOneQuery listDeleteOne
      by_cases h : a = x
      · subst h
        simp [FreeM.eval_bind, LEQuery.oracleOf_le, FreeM.eval_pure]
      · have hnot : ¬ (a ≤ x ∧ x ≤ a) := fun ⟨h1, h2⟩ ↦ h (le_antisymm h1 h2)
        simp only [FreeM.eval_bind, LEQuery.eval_ask, LEQuery.oracleOf_le, h, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq, hnot, FreeM.eval_map, ih]

private theorem mem_listInsertSorted {α : Type*} [LinearOrder α] {a y : α} {l : List α}
    (hy : y ∈ listInsertSorted a l) : y = a ∨ y ∈ l := by
  induction l with
  | nil => simpa [listInsertSorted] using hy
  | cons x xs ih =>
      unfold listInsertSorted at hy
      split_ifs at hy
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | rfl | hy
        · exact Or.inl rfl
        · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ hy)
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact Or.inr List.mem_cons_self
        · rcases ih hy with rfl | hxs
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hxs)

private theorem listInsertSorted_pairwise {α : Type*} [LinearOrder α] {a : α} {l : List α}
    (hl : l.Pairwise (· ≤ ·)) :
    (listInsertSorted a l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [listInsertSorted]
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hl
      unfold listInsertSorted
      split_ifs with hax
      · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hx, hxs⟩⟩
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hax
        · exact le_trans hax (hx y hy)
      · have hxa : x ≤ a := le_of_not_ge hax
        refine List.pairwise_cons.mpr ⟨?_, ih hxs⟩
        intro y hy
        rcases mem_listInsertSorted hy with rfl | hy
        · exact hxa
        · exact hx y hy

private theorem mem_listDeleteOne {α : Type*} [LinearOrder α] {a y : α} {l : List α}
    (hy : y ∈ listDeleteOne a l) : y ∈ l := by
  induction l with
  | nil => simp [listDeleteOne] at hy
  | cons x xs ih =>
      unfold listDeleteOne at hy
      split_ifs at hy
      · exact List.mem_cons_of_mem _ hy
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hy)

private theorem listDeleteOne_pairwise {α : Type*} [LinearOrder α] {a : α} {l : List α}
    (hl : l.Pairwise (· ≤ ·)) :
    (listDeleteOne a l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [listDeleteOne]
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hl
      unfold listDeleteOne
      split_ifs with hax
      · exact hxs
      · exact List.pairwise_cons.mpr ⟨fun y hy ↦ hx y (mem_listDeleteOne hy), ih hxs⟩

/-- Unconditional non-vacuity witness for `DynamicSumsetDataStructure`: naive recomputation via
`Cslib.Query.mergeSort` satisfies the full oracle-polymorphic comparison-based dynamic
specification for every $k$. -/
theorem dynamicSumsetDataStructure_nonempty (k : ℕ) :
    Nonempty (DynamicSumsetDataStructure k) := by
  refine ⟨{
    State := fun α ↦ (Fin k → List α) × List α
    lists := Prod.fst
    sumset := Prod.snd
    Valid := fun {α} _ _ st ↦
      (∀ i, (st.1 i).Pairwise (· ≤ ·)) ∧
      st.2.Pairwise (· ≤ ·) ∧
      st.2.Perm (listKFoldSums k st.1)
    init := fun ls ↦ do
      let s ← Cslib.Query.mergeSort (listKFoldSums k ls)
      pure (ls, s)
    insertElem := fun st i x ↦ do
      let li' ← listInsertSortedQuery x (st.1 i)
      let ls' := Function.update st.1 i li'
      let s' ← Cslib.Query.mergeSort (listKFoldSums k ls')
      pure (ls', s')
    deleteElem := fun st i x ↦ do
      let li' ← listDeleteOneQuery x (st.1 i)
      let ls' := Function.update st.1 i li'
      let s' ← Cslib.Query.mergeSort (listKFoldSums k ls')
      pure (ls', s')
    valid_sound := fun _ h ↦ h
    init_spec := fun {α} _ _ ls hls ↦ by
      simp only [FreeM.eval_bind, FreeM.eval_pure]
      refine ⟨⟨hls, ?_, Cslib.Query.mergeSort_perm _ _⟩, trivial⟩
      exact Cslib.Query.mergeSort_sorted (· ≤ ·)
        (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) (fun _ _ ↦ rfl) _
    insert_spec := fun {α} _ _ st i x hst ↦ by
      simp only [FreeM.eval_bind, FreeM.eval_pure, listInsertSortedQuery_eval]
      refine ⟨⟨fun j ↦ ?_, ?_, Cslib.Query.mergeSort_perm _ _⟩, trivial⟩
      · by_cases hj : j = i
        · subst hj; simpa using listInsertSorted_pairwise (hst.1 j)
        · simpa [hj] using hst.1 j
      · exact Cslib.Query.mergeSort_sorted (· ≤ ·)
          (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) (fun _ _ ↦ rfl) _
    delete_spec := fun {α} _ _ st i x hst ↦ by
      simp only [FreeM.eval_bind, FreeM.eval_pure, listDeleteOneQuery_eval]
      refine ⟨⟨fun j ↦ ?_, ?_, Cslib.Query.mergeSort_perm _ _⟩, trivial⟩
      · by_cases hj : j = i
        · subst hj; simpa using listDeleteOne_pairwise (hst.1 j)
        · simpa [hj] using hst.1 j
      · exact Cslib.Query.mergeSort_sorted (· ≤ ·)
          (LEQuery.oracleOf fun a b : α ↦ decide (a ≤ b)) (fun _ _ ↦ rfl) _
  }⟩

end Papers.arxiv_2504_16393
