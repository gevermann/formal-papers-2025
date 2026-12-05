module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Melvin Kallmayer, Leo
   Wennmann, "A Simple Algorithm for Trimmed Multipoint Evaluation", arXiv:2507.00196,
   https://arxiv.org/abs/2507.00196. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extended Binomial Coefficients, Trimmed Grids, and Trimmed Polynomials

Formalization of Section 2 (`sec:preliminaries`), the Extended Pascal Triangle
(`lem:extended-pascal`), the cumulative recursion identity (`eq:extended-pascal-2`),
the abstract running-time recurrence (`lem:TERunningTime`), and the multivariate
polynomial / trimmed-coefficient interface from *A Simple Algorithm for Trimmed
Multipoint Evaluation* (`arXiv:2507.00196`).

## Main definitions

* `Papers.arxiv_2507_00196.indexWeight`: sum of coordinates of `ℓ : Fin n → Fin (d + 1)`.
* `Papers.arxiv_2507_00196.trimmedLayer`, `extendedBinom`: the set $\binom{[n]}{k}_d$
  and extended binomial coefficient $\binom{n}{k}_d$.
* `Papers.arxiv_2507_00196.trimmedIndices`, `extendedBinomLe`: the cumulative trimmed index
  set $\binom{[n]}{\le D}_d$ and count $\binom{n}{\le D}_d$.
* `Papers.arxiv_2507_00196.trimmedList`: computable duplicate-free enumeration of
  `trimmedIndices n D d`.
* `Papers.arxiv_2507_00196.Grid`: Cartesian grid $Z = \{z_{1,0}, \dots, z_{1,d}\} \times \dots
  \times \{z_{n,0}, \dots, z_{n,d}\}$ with distinct coordinates along each axis.
* `Papers.arxiv_2507_00196.IsTrimmedPoly`, `toTrimmedCoeffs`, `ofTrimmedCoeffs`,
  `sliceLastPoly`: correspondence between `MvPolynomial (Fin n) F` of individual degree `≤ d`
  and total degree `≤ D` and trimmed coefficient arrays.

## Main results

* `Papers.arxiv_2507_00196.extendedBinom_succ` and `extendedBinom_eq_sum_sub`:
  Lemma `lem:extended-pascal` (Extended Pascal Triangle).
* `Papers.arxiv_2507_00196.extendedBinomLe_succ`: cumulative Extended Pascal identity
  (`eq:extended-pascal-2`).
* `Papers.arxiv_2507_00196.recurrence_bound`: abstract induction behind Lemma
  `lem:TERunningTime`.
-/

public section

namespace Papers.arxiv_2507_00196

universe u

open Finset

/-! ### Extended binomial coefficients and trimmed index sets -/

/-- The total weight `ℓ₀ + ⋯ + ℓ_{n-1}` of a multi-index `ℓ : Fin n → Fin (d + 1)`. -/
@[expose] def indexWeight {n d : ℕ} (ℓ : Fin n → Fin (d + 1)) : ℕ :=
  ∑ i : Fin n, (ℓ i : ℕ)

@[simp] theorem indexWeight_elim0 {d : ℕ} (ℓ : Fin 0 → Fin (d + 1)) :
    indexWeight ℓ = 0 := by
  simp [indexWeight]

@[simp] theorem indexWeight_zero {n d : ℕ} :
    indexWeight (fun _ : Fin n ↦ (0 : Fin (d + 1))) = 0 := by
  simp [indexWeight]

@[simp] theorem indexWeight_snoc {n d : ℕ} (ℓ' : Fin n → Fin (d + 1)) (j : Fin (d + 1)) :
    indexWeight (Fin.snoc ℓ' j) = indexWeight ℓ' + (j : ℕ) := by
  simp [indexWeight, Fin.sum_univ_castSucc]

/-- The set $\binom{[n]}{k}_d = \{\ell \in \{0, \dots, d\}^n : \ell_1 + \dots + \ell_n = k\}$. -/
def trimmedLayer (n : ℕ) (k : ℤ) (d : ℕ) : Finset (Fin n → Fin (d + 1)) :=
  Finset.univ.filter fun ℓ ↦ (indexWeight ℓ : ℤ) = k

/-- The extended binomial coefficient $\binom{n}{k}_d = \lvert\binom{[n]}{k}_d\rvert$. -/
def extendedBinom (n : ℕ) (k : ℤ) (d : ℕ) : ℕ :=
  (trimmedLayer n k d).card

/-- The cumulative trimmed index set $\binom{[n]}{\le D}_d = \{\ell \in \{0,\dots,d\}^n :
\sum_i \ell_i \le D\}$. -/
def trimmedIndices (n : ℕ) (D : ℤ) (d : ℕ) : Finset (Fin n → Fin (d + 1)) :=
  Finset.univ.filter fun ℓ ↦ (indexWeight ℓ : ℤ) ≤ D

/-- The cumulative extended binomial coefficient
$\binom{n}{\le D}_d = \lvert\binom{[n]}{\le D}_d\rvert$. -/
def extendedBinomLe (n : ℕ) (D : ℤ) (d : ℕ) : ℕ :=
  (trimmedIndices n D d).card

@[simp] theorem mem_trimmedLayer {n d : ℕ} {k : ℤ} {ℓ : Fin n → Fin (d + 1)} :
    ℓ ∈ trimmedLayer n k d ↔ (indexWeight ℓ : ℤ) = k := by
  simp [trimmedLayer]

@[simp] theorem mem_trimmedIndices {n d : ℕ} {D : ℤ} {ℓ : Fin n → Fin (d + 1)} :
    ℓ ∈ trimmedIndices n D d ↔ (indexWeight ℓ : ℤ) ≤ D := by
  simp [trimmedIndices]

theorem trimmedLayer_eq_empty_of_neg {n d : ℕ} {k : ℤ} (hk : k < 0) :
    trimmedLayer n k d = ∅ := by
  ext ℓ
  simp only [mem_trimmedLayer, notMem_empty, iff_false]
  omega

theorem extendedBinom_eq_zero_of_neg {n d : ℕ} {k : ℤ} (hk : k < 0) :
    extendedBinom n k d = 0 := by
  simp [extendedBinom, trimmedLayer_eq_empty_of_neg hk]

theorem trimmedIndices_eq_empty_of_neg {n d : ℕ} {D : ℤ} (hD : D < 0) :
    trimmedIndices n D d = ∅ := by
  ext ℓ
  simp only [mem_trimmedIndices, notMem_empty, iff_false]
  omega

theorem extendedBinomLe_eq_zero_of_neg {n d : ℕ} {D : ℤ} (hD : D < 0) :
    extendedBinomLe n D d = 0 := by
  simp [extendedBinomLe, trimmedIndices_eq_empty_of_neg hD]

theorem zero_mem_trimmedIndices {n d : ℕ} {D : ℤ} (hD : 0 ≤ D) :
    (fun _ : Fin n ↦ (0 : Fin (d + 1))) ∈ trimmedIndices n D d := by
  simp [hD]

theorem extendedBinomLe_pos {n d : ℕ} {D : ℤ} (hD : 0 ≤ D) :
    0 < extendedBinomLe n D d :=
  Finset.card_pos.mpr ⟨_, zero_mem_trimmedIndices hD⟩

theorem one_le_extendedBinomLe {n d : ℕ} {D : ℤ} (hD : 0 ≤ D) :
    1 ≤ extendedBinomLe n D d :=
  extendedBinomLe_pos hD

theorem extendedBinomLe_zero_of_nonneg {d : ℕ} {D : ℤ} (hD : 0 ≤ D) :
    extendedBinomLe 0 D d = 1 := by
  have h : trimmedIndices 0 D d = Finset.univ := by
    ext ℓ
    simp only [mem_trimmedIndices, indexWeight_elim0, Nat.cast_zero, mem_univ, iff_true]
    exact hD
  simp [extendedBinomLe, h]

/-- `trimmedIndices n D d` is the disjoint union of `trimmedLayer n i d` for `0 ≤ i ≤ D`. -/
theorem trimmedIndices_eq_biUnion_trimmedLayer (n d : ℕ) (D : ℤ) :
    trimmedIndices n D d = (Finset.Icc (0 : ℤ) D).biUnion fun i ↦ trimmedLayer n i d := by
  ext ℓ
  simp only [mem_trimmedIndices, mem_biUnion, mem_Icc, mem_trimmedLayer]
  constructor
  · intro h
    exact ⟨(indexWeight ℓ : ℤ), ⟨Int.natCast_nonneg _, h⟩, rfl⟩
  · rintro ⟨i, ⟨_, hiD⟩, rfl⟩
    exact hiD

/-- $\binom{n}{\le D}_d = \sum_{i = 0}^{D} \binom{n}{i}_d$. -/
theorem extendedBinomLe_eq_sum_extendedBinom (n d : ℕ) (D : ℤ) :
    extendedBinomLe n D d = ∑ i ∈ Finset.Icc (0 : ℤ) D, extendedBinom n i d := by
  rw [extendedBinomLe, trimmedIndices_eq_biUnion_trimmedLayer, Finset.card_biUnion]
  · rfl
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro ℓ hi hj
    rw [mem_trimmedLayer] at hi hj
    exact hij (hi.symm.trans hj)

/-- Embedding `ℓ' ↦ Fin.snoc ℓ' j` on bounded multi-indices. -/
private def snocEmb {n d : ℕ} (j : Fin (d + 1)) :
    (Fin n → Fin (d + 1)) ↪ (Fin (n + 1) → Fin (d + 1)) where
  toFun ℓ' := Fin.snoc ℓ' j
  inj' a b hab := funext fun i ↦ by simpa using congrFun hab i.castSucc

@[simp] private theorem snocEmb_apply {n d : ℕ} (j : Fin (d + 1)) (ℓ' : Fin n → Fin (d + 1)) :
    snocEmb j ℓ' = Fin.snoc ℓ' j :=
  rfl

private theorem disjoint_map_snocEmb {n d : ℕ} {j₁ j₂ : Fin (d + 1)} (hj : j₁ ≠ j₂)
    (s₁ s₂ : Finset (Fin n → Fin (d + 1))) :
    Disjoint (s₁.map (snocEmb j₁)) (s₂.map (snocEmb j₂)) := by
  rw [Finset.disjoint_left]
  intro ℓ h₁ h₂
  simp only [mem_map, snocEmb_apply] at h₁ h₂
  obtain ⟨ℓ₁, _, rfl⟩ := h₁
  obtain ⟨ℓ₂, _, heq⟩ := h₂
  have hlast := congrFun heq (Fin.last n)
  simp only [Fin.snoc_last] at hlast
  exact hj hlast.symm

private theorem trimmedIndices_succ_partition (n d : ℕ) (D : ℤ) :
    trimmedIndices (n + 1) D d =
      Finset.univ.biUnion fun j : Fin (d + 1) ↦
        (trimmedIndices n (D - (j : ℕ)) d).map (snocEmb j) := by
  classical
  ext ℓ
  simp only [mem_trimmedIndices, mem_biUnion, mem_univ, mem_map, snocEmb_apply, true_and]
  constructor
  · intro hℓ
    refine ⟨ℓ (Fin.last n), Fin.init ℓ, ?_, Fin.snoc_init_self ℓ⟩
    have hsum : indexWeight ℓ = indexWeight (Fin.init ℓ) + (ℓ (Fin.last n) : ℕ) := by
      simpa [Fin.snoc_init_self] using indexWeight_snoc (Fin.init ℓ) (ℓ (Fin.last n))
    omega
  · rintro ⟨j, ℓ', hℓ', rfl⟩
    rw [indexWeight_snoc]
    omega

/-- **Extended Pascal Triangle** (`lem:extended-pascal`, `main.tex:243-249`):
for all `n, d : ℕ` and `k : ℤ`, $\binom{n+1}{k}_d = \sum_{j=0}^{d} \binom{n}{k - j}_d$. -/
theorem extendedBinom_succ (n d : ℕ) (k : ℤ) :
    extendedBinom (n + 1) k d = ∑ j : Fin (d + 1), extendedBinom n (k - (j : ℕ)) d := by
  classical
  have hpart : trimmedLayer (n + 1) k d =
      Finset.univ.biUnion fun j : Fin (d + 1) ↦
        (trimmedLayer n (k - (j : ℕ)) d).map (snocEmb j) := by
    ext ℓ
    simp only [mem_trimmedLayer, mem_biUnion, mem_univ, mem_map, snocEmb_apply, true_and]
    constructor
    · intro hℓ
      refine ⟨ℓ (Fin.last n), Fin.init ℓ, ?_, Fin.snoc_init_self ℓ⟩
      have hsum : indexWeight ℓ = indexWeight (Fin.init ℓ) + (ℓ (Fin.last n) : ℕ) := by
        simpa [Fin.snoc_init_self] using indexWeight_snoc (Fin.init ℓ) (ℓ (Fin.last n))
      omega
    · rintro ⟨j, ℓ', hℓ', rfl⟩
      rw [indexWeight_snoc]
      omega
  rw [extendedBinom, hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_map, extendedBinom]
  · intro j₁ _ j₂ _ hj
    exact disjoint_map_snocEmb hj _ _

/-- **Extended Pascal Triangle** (`lem:extended-pascal`, `main.tex:243-249`) in `n - 1` form:
for `1 ≤ n`, $\binom{n}{k}_d = \sum_{j=0}^{d} \binom{n-1}{k - j}_d$. -/
theorem extendedBinom_eq_sum_sub {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (k : ℤ) :
    extendedBinom n k d = ∑ j ∈ Finset.Icc 0 d, extendedBinom (n - 1) (k - (j : ℤ)) d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, extendedBinom_succ,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ extendedBinom m (k - (j : ℤ)) d) (d + 1)]
  congr 1
  ext j
  simp

/-- **Cumulative Extended Pascal Identity** (`eq:extended-pascal-2`, `main.tex:295-298`):
$\binom{n+1}{\le D}_d = \sum_{j=0}^{d} \binom{n}{\le D - j}_d$. -/
theorem extendedBinomLe_succ (n d : ℕ) (D : ℤ) :
    extendedBinomLe (n + 1) D d = ∑ j : Fin (d + 1), extendedBinomLe n (D - (j : ℕ)) d := by
  classical
  rw [extendedBinomLe, trimmedIndices_succ_partition, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_map, extendedBinomLe]
  · intro j₁ _ j₂ _ hj
    exact disjoint_map_snocEmb hj _ _

/-- **Abstract Running-Time Recurrence** (`lem:TERunningTime`, `main.tex:444-458`):
if `T` vanishes at `n = 0` and on negative `D`, `M` is monotone in `n`, and
`T (n + 1) d D ≤ extendedBinomLe (n + 1) D d * M (n + 1) d + ∑ j, T n d (D - j)`,
then `T n d D ≤ extendedBinomLe n D d * M n d * n`. -/
theorem recurrence_bound (T : ℕ → ℕ → ℤ → ℕ) (M : ℕ → ℕ → ℕ)
    (hM_mono : ∀ n d, M n d ≤ M (n + 1) d)
    (hT_zero : ∀ d D, T 0 d D = 0)
    (hT_neg : ∀ n d D, D < 0 → T n d D = 0)
    (hT_rec : ∀ n d D, 0 ≤ D →
      T (n + 1) d D ≤
        extendedBinomLe (n + 1) D d * M (n + 1) d +
          ∑ j : Fin (d + 1), T n d (D - (j : ℕ))) :
    ∀ n d D, T n d D ≤ extendedBinomLe n D d * M n d * n := by
  intro n d
  induction n with
  | zero =>
    intro D
    simp [hT_zero]
  | succ n ih =>
    intro D
    by_cases hD : D < 0
    · rw [hT_neg _ _ _ hD]
      exact Nat.zero_le _
    · push Not at hD
      have hsum :
          ∑ j : Fin (d + 1), T n d (D - (j : ℕ)) ≤
            ∑ j : Fin (d + 1), extendedBinomLe n (D - (j : ℕ)) d * M (n + 1) d * n := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc T n d (D - (j : ℕ))
            ≤ extendedBinomLe n (D - (j : ℕ)) d * M n d * n := ih (D - (j : ℕ))
          _ ≤ extendedBinomLe n (D - (j : ℕ)) d * M (n + 1) d * n := by
              gcongr
              exact hM_mono n d
      calc T (n + 1) d D
          ≤ extendedBinomLe (n + 1) D d * M (n + 1) d +
              ∑ j : Fin (d + 1), T n d (D - (j : ℕ)) := hT_rec n d D hD
        _ ≤ extendedBinomLe (n + 1) D d * M (n + 1) d +
              ∑ j : Fin (d + 1), extendedBinomLe n (D - (j : ℕ)) d * M (n + 1) d * n := by
            gcongr
        _ = extendedBinomLe (n + 1) D d * M (n + 1) d +
              (∑ j : Fin (d + 1), extendedBinomLe n (D - (j : ℕ)) d) * M (n + 1) d * n := by
            congr 1
            rw [Finset.sum_mul, Finset.sum_mul]
        _ = extendedBinomLe (n + 1) D d * M (n + 1) d +
              extendedBinomLe (n + 1) D d * M (n + 1) d * n := by
            rw [← extendedBinomLe_succ]
        _ = extendedBinomLe (n + 1) D d * M (n + 1) d * (n + 1) := by
            ring

/-! ### Computable duplicate-free enumeration of `trimmedIndices` -/

/-- Computable duplicate-free list of all multi-indices in $\binom{[n]}{\le D}_d$. -/
@[expose] def trimmedList : (n : ℕ) → (D : ℤ) → (d : ℕ) → List (Fin n → Fin (d + 1))
  | 0, D, _ => if 0 ≤ D then [Fin.elim0] else []
  | n + 1, D, d =>
    (List.finRange (d + 1)).flatMap fun j : Fin (d + 1) ↦
      (trimmedList n (D - (j : ℕ)) d).map fun ℓ' ↦ Fin.snoc ℓ' j

theorem trimmedList_eq_nil_of_neg {n d : ℕ} {D : ℤ} (hD : D < 0) :
    trimmedList n D d = [] := by
  induction n generalizing D with
  | zero =>
    simp [trimmedList, not_le.mpr hD]
  | succ n ih =>
    simp only [trimmedList, List.flatMap_eq_nil_iff, List.map_eq_nil_iff]
    intro j _
    exact ih (by omega)

theorem mem_trimmedList {n d : ℕ} {D : ℤ} {ℓ : Fin n → Fin (d + 1)} :
    ℓ ∈ trimmedList n D d ↔ (indexWeight ℓ : ℤ) ≤ D := by
  induction n generalizing D with
  | zero =>
    have hℓ : ℓ = Fin.elim0 := funext fun i ↦ i.elim0
    subst hℓ
    by_cases hD : 0 ≤ D <;> simp [trimmedList, hD]
  | succ n ih =>
    simp only [trimmedList, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
    constructor
    · rintro ⟨j, ℓ', hℓ', rfl⟩
      have hw := (ih (D := D - (j : ℕ))).mp hℓ'
      rw [indexWeight_snoc]
      omega
    · intro hℓ
      refine ⟨ℓ (Fin.last n), Fin.init ℓ, ?_, Fin.snoc_init_self ℓ⟩
      rw [ih]
      have hsum : indexWeight ℓ = indexWeight (Fin.init ℓ) + (ℓ (Fin.last n) : ℕ) := by
        simpa [Fin.snoc_init_self] using indexWeight_snoc (Fin.init ℓ) (ℓ (Fin.last n))
      omega

theorem mem_trimmedList_iff_mem_trimmedIndices {n d : ℕ} {D : ℤ} {ℓ : Fin n → Fin (d + 1)} :
    ℓ ∈ trimmedList n D d ↔ ℓ ∈ trimmedIndices n D d := by
  rw [mem_trimmedList, mem_trimmedIndices]

theorem nodup_trimmedList (n : ℕ) (D : ℤ) (d : ℕ) : (trimmedList n D d).Nodup := by
  induction n generalizing D with
  | zero =>
    by_cases hD : 0 ≤ D <;> simp [trimmedList, hD]
  | succ n ih =>
    simp only [trimmedList]
    rw [List.nodup_flatMap]
    refine ⟨fun j _ ↦ (ih (D - (j : ℕ))).map fun a b hab ↦
      funext fun i ↦ by simpa using congrFun hab i.castSucc, ?_⟩
    refine (List.nodup_finRange (d + 1)).imp fun {j₁ j₂} hj ↦ ?_
    rw [Function.onFun, List.disjoint_iff_ne]
    intro a ha b hb hab
    rw [List.mem_map] at ha hb
    obtain ⟨ℓ₁, _, rfl⟩ := ha
    obtain ⟨ℓ₂, _, rfl⟩ := hb
    have hlast := congrFun hab (Fin.last n)
    simp only [Fin.snoc_last] at hlast
    exact hj hlast

theorem toFinset_trimmedList (n : ℕ) (D : ℤ) (d : ℕ) :
    (trimmedList n D d).toFinset = trimmedIndices n D d := by
  ext ℓ
  rw [List.mem_toFinset, mem_trimmedList_iff_mem_trimmedIndices]

theorem length_trimmedList (n : ℕ) (D : ℤ) (d : ℕ) :
    (trimmedList n D d).length = extendedBinomLe n D d := by
  rw [extendedBinomLe, ← toFinset_trimmedList,
    List.toFinset_card_of_nodup (nodup_trimmedList n D d)]

/-! ### Grids and evaluation points -/

/-- A Cartesian product grid $Z = \{z_{1,0}, \dots, z_{1,d}\} \times \dots \times
\{z_{n,0}, \dots, z_{n,d}\}$ over `F` with pairwise distinct grid points in each coordinate
(`main.tex:251`). -/
@[ext]
structure Grid (F : Type u) (n d : ℕ) where
  /-- Coordinate points `z_{i, j}` along axis `i : Fin n` and index `j : Fin (d + 1)`. -/
  coord : Fin n → Fin (d + 1) → F
  /-- Along every axis `i`, the `d + 1` grid points are pairwise distinct. -/
  injective : ∀ i : Fin n, Function.Injective (coord i)

/-- The grid point $Z_\ell = (z_{1,\ell_1}, \dots, z_{n,\ell_n})$ (`main.tex:251`). -/
@[expose] def Grid.evalPoint {F : Type u} {n d : ℕ} (Z : Grid F n d)
    (ℓ : Fin n → Fin (d + 1)) : Fin n → F :=
  fun i ↦ Z.coord i (ℓ i)

/-- Restriction of an `(n + 1)`-dimensional grid to its first `n` coordinates. -/
@[expose] def Grid.init {F : Type u} {n d : ℕ} (Z : Grid F (n + 1) d) : Grid F n d where
  coord := Fin.init Z.coord
  injective i := Z.injective i.castSucc

/-- The `(n + 1)`-st coordinate axis of an `(n + 1)`-dimensional grid. -/
@[expose] def Grid.lastCoord {F : Type u} {n d : ℕ} (Z : Grid F (n + 1) d) : Fin (d + 1) → F :=
  Z.coord (Fin.last n)

theorem Grid.lastCoord_injective {F : Type u} {n d : ℕ} (Z : Grid F (n + 1) d) :
    Function.Injective Z.lastCoord :=
  Z.injective (Fin.last n)

@[simp] theorem Grid.evalPoint_snoc {F : Type u} {n d : ℕ} (Z : Grid F (n + 1) d)
    (ℓ' : Fin n → Fin (d + 1)) (j : Fin (d + 1)) :
    Z.evalPoint (Fin.snoc ℓ' j) = Fin.snoc (Z.init.evalPoint ℓ') (Z.lastCoord j) := by
  ext i
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simp [Grid.evalPoint, Grid.lastCoord]
  · simp [Grid.evalPoint, Grid.init, Fin.init]

/-! ### Multivariate polynomials with individual and total degree bounds -/

/-- Convert a bounded multi-index `ℓ : Fin n → Fin (d + 1)` to a `Finsupp` monomial exponent. -/
noncomputable def toFinsupp {n d : ℕ} (ℓ : Fin n → Fin (d + 1)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (ℓ i : ℕ)

@[simp] theorem toFinsupp_apply {n d : ℕ} (ℓ : Fin n → Fin (d + 1)) (i : Fin n) :
    toFinsupp ℓ i = (ℓ i : ℕ) := by
  simp [toFinsupp]

theorem toFinsupp_injective {n d : ℕ} : Function.Injective (@toFinsupp n d) := by
  intro a b hab
  ext i
  have h := congrArg (fun f : Fin n →₀ ℕ ↦ f i) hab
  simpa using h

theorem toFinsupp_sum {n d : ℕ} (ℓ : Fin n → Fin (d + 1)) :
    (toFinsupp ℓ).sum (fun _ e ↦ e) = indexWeight ℓ := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  rfl

/-- Predicate stating that `P : MvPolynomial (Fin n) F` has individual degree at most `d`
and total degree at most `D`. -/
def IsTrimmedPoly {F : Type u} [CommSemiring F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) (d D : ℕ) : Prop :=
  (∀ i : Fin n, P.degreeOf i ≤ d) ∧ P.totalDegree ≤ D

theorem isTrimmedPoly_iff {F : Type u} [CommSemiring F] {n : ℕ}
    {P : MvPolynomial (Fin n) F} {d D : ℕ} :
    IsTrimmedPoly P d D ↔ (∀ i : Fin n, P.degreeOf i ≤ d) ∧ P.totalDegree ≤ D :=
  Iff.rfl

theorem IsTrimmedPoly.degreeOf_le {F : Type u} [CommSemiring F] {n d D : ℕ}
    {P : MvPolynomial (Fin n) F} (hP : IsTrimmedPoly P d D) (i : Fin n) :
    P.degreeOf i ≤ d :=
  hP.1 i

theorem IsTrimmedPoly.totalDegree_le {F : Type u} [CommSemiring F] {n d D : ℕ}
    {P : MvPolynomial (Fin n) F} (hP : IsTrimmedPoly P d D) :
    P.totalDegree ≤ D :=
  hP.2

theorem isTrimmedPoly_neg {F : Type u} [CommRing F] {n d D : ℕ}
    {P : MvPolynomial (Fin n) F} (hP : IsTrimmedPoly P d D) :
    IsTrimmedPoly (-P) d D :=
  ⟨fun i ↦ by simpa [MvPolynomial.degreeOf_neg] using hP.1 i,
   by simpa [MvPolynomial.totalDegree_neg] using hP.2⟩

theorem isTrimmedPoly_sub {F : Type u} [CommRing F] {n d D : ℕ}
    {P Q : MvPolynomial (Fin n) F} (hP : IsTrimmedPoly P d D) (hQ : IsTrimmedPoly Q d D) :
    IsTrimmedPoly (P - Q) d D := by
  rw [sub_eq_add_neg]
  exact ⟨fun i ↦ (MvPolynomial.degreeOf_add_le i P (-Q)).trans
      (max_le (hP.1 i) (by simpa [MvPolynomial.degreeOf_neg] using hQ.1 i)),
    (MvPolynomial.totalDegree_add P (-Q)).trans
      (max_le hP.2 (by simpa [MvPolynomial.totalDegree_neg] using hQ.2))⟩

theorem isTrimmedPoly_zero {F : Type u} [CommSemiring F] (n d D : ℕ) :
    IsTrimmedPoly (0 : MvPolynomial (Fin n) F) d D :=
  ⟨fun _ ↦ by simp, by simp⟩

theorem isTrimmedPoly_C {F : Type u} [CommSemiring F] (n d D : ℕ) (a : F) :
    IsTrimmedPoly (MvPolynomial.C a : MvPolynomial (Fin n) F) d D :=
  ⟨fun _ ↦ by simp, by simp⟩

theorem isTrimmedPoly_add {F : Type u} [CommSemiring F] {n d D : ℕ}
    {P Q : MvPolynomial (Fin n) F} (hP : IsTrimmedPoly P d D) (hQ : IsTrimmedPoly Q d D) :
    IsTrimmedPoly (P + Q) d D := by
  refine ⟨fun i ↦ (MvPolynomial.degreeOf_add_le i P Q).trans (max_le (hP.1 i) (hQ.1 i)),
    (MvPolynomial.totalDegree_add P Q).trans (max_le hP.2 hQ.2)⟩

theorem isTrimmedPoly_smul {F : Type u} [CommSemiring F] {n d D : ℕ}
    {P : MvPolynomial (Fin n) F} (c : F) (hP : IsTrimmedPoly P d D) :
    IsTrimmedPoly (c • P) d D := by
  refine ⟨fun i ↦ ?_, (MvPolynomial.totalDegree_smul_le c P).trans hP.2⟩
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  exact (MvPolynomial.degreeOf_le_iff.mp (hP.1 i)) m (MvPolynomial.support_smul hm)

theorem isTrimmedPoly_mono_totalDegree {F : Type u} [CommSemiring F] {n d D₁ D₂ : ℕ}
    {P : MvPolynomial (Fin n) F} (hP : IsTrimmedPoly P d D₁) (hD : D₁ ≤ D₂) :
    IsTrimmedPoly P d D₂ :=
  ⟨hP.1, hP.2.trans hD⟩

theorem isTrimmedPoly_sum {F : Type u} [CommSemiring F] {ι : Type*} {n d D : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) F) (hf : ∀ i ∈ s, IsTrimmedPoly (f i) d D) :
    IsTrimmedPoly (∑ i ∈ s, f i) d D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTrimmedPoly_zero n d D
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isTrimmedPoly_add (hf a (mem_insert_self a s))
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- Extract the coefficient array `(c_ℓ)_{ℓ ∈ {0,…,d}^n}` of a multivariate polynomial `P`. -/
noncomputable def toTrimmedCoeffs {F : Type u} [CommSemiring F] {n : ℕ} (d : ℕ)
    (P : MvPolynomial (Fin n) F) : (Fin n → Fin (d + 1)) → F :=
  fun ℓ ↦ P.coeff (toFinsupp ℓ)

/-- Reconstruct an `n`-variate polynomial of individual degree `≤ d` and total degree `≤ D`
from its trimmed coefficient array on `trimmedIndices n D d`. -/
noncomputable def ofTrimmedCoeffs {F : Type u} [CommSemiring F] {n d : ℕ} (D : ℤ)
    (c : (Fin n → Fin (d + 1)) → F) : MvPolynomial (Fin n) F :=
  ∑ ℓ ∈ trimmedIndices n D d, MvPolynomial.monomial (toFinsupp ℓ) (c ℓ)

theorem coeff_ofTrimmedCoeffs {F : Type u} [CommSemiring F] {n d : ℕ} (D : ℤ)
    (c : (Fin n → Fin (d + 1)) → F) (ℓ : Fin n → Fin (d + 1)) :
    (ofTrimmedCoeffs D c).coeff (toFinsupp ℓ) =
      if ℓ ∈ trimmedIndices n D d then c ℓ else 0 := by
  classical
  rw [ofTrimmedCoeffs, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, toFinsupp_injective.eq_iff]
  by_cases hℓ : ℓ ∈ trimmedIndices n D d
  · rw [ite_eq_left hℓ, Finset.sum_eq_single ℓ]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd hℓ h
  · rw [ite_eq_right hℓ, Finset.sum_eq_zero]
    intro b hb
    have hne : b ≠ ℓ := fun h ↦ hℓ (h ▸ hb)
    simp [hne]

theorem toTrimmedCoeffs_ofTrimmedCoeffs {F : Type u} [CommSemiring F] {n d : ℕ} (D : ℤ)
    (c : (Fin n → Fin (d + 1)) → F) {ℓ : Fin n → Fin (d + 1)}
    (hℓ : ℓ ∈ trimmedIndices n D d) :
    toTrimmedCoeffs d (ofTrimmedCoeffs D c) ℓ = c ℓ := by
  rw [toTrimmedCoeffs, coeff_ofTrimmedCoeffs, ite_eq_left hℓ]

theorem ofTrimmedCoeffs_isTrimmedPoly {F : Type u} [CommSemiring F] {n d D : ℕ}
    (c : (Fin n → Fin (d + 1)) → F) :
    IsTrimmedPoly (ofTrimmedCoeffs (D : ℤ) c) d D := by
  refine isTrimmedPoly_sum _ _ fun ℓ hℓ ↦ ?_
  rw [mem_trimmedIndices] at hℓ
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [MvPolynomial.degreeOf_le_iff]
    intro m hm
    have hmeq : m = toFinsupp ℓ := by
      have hsub := MvPolynomial.support_monomial_subset hm
      exact Finset.mem_singleton.mp hsub
    subst hmeq
    exact Nat.lt_succ_iff.mp (ℓ i).isLt
  · refine (MvPolynomial.totalDegree_monomial_le (toFinsupp ℓ) (c ℓ)).trans ?_
    have hsum : (toFinsupp ℓ).sum (fun _ ↦ id) = indexWeight ℓ := toFinsupp_sum ℓ
    omega

theorem ofTrimmedCoeffs_toTrimmedCoeffs {F : Type u} [CommSemiring F] {n d D : ℕ}
    {P : MvPolynomial (Fin n) F} (hP : IsTrimmedPoly P d D) :
    ofTrimmedCoeffs (D : ℤ) (toTrimmedCoeffs d P) = P := by
  classical
  ext m
  by_cases hm : (∀ i : Fin n, m i ≤ d) ∧ (∑ i : Fin n, m i) ≤ D
  · let ℓ : Fin n → Fin (d + 1) := fun i ↦ ⟨m i, Nat.lt_succ_of_le (hm.1 i)⟩
    have hmeq : toFinsupp ℓ = m := by
      ext i
      rfl
    have hℓmem : ℓ ∈ trimmedIndices n (D : ℤ) d := by
      rw [mem_trimmedIndices]
      have : indexWeight ℓ = ∑ i : Fin n, m i := rfl
      omega
    rw [← hmeq, coeff_ofTrimmedCoeffs, ite_eq_left hℓmem, toTrimmedCoeffs]
  · have hPzero : P.coeff m = 0 := by
      by_contra hne
      have hmem : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
      apply hm
      refine ⟨fun i ↦ (MvPolynomial.degreeOf_le_iff.mp (hP.1 i)) m hmem, ?_⟩
      have htot := MvPolynomial.le_totalDegree hmem
      have hsum : m.sum (fun _ e ↦ e) = ∑ i : Fin n, m i :=
        Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
      have hD := hP.2
      omega
    rw [hPzero, ofTrimmedCoeffs, MvPolynomial.coeff_sum, Finset.sum_eq_zero]
    intro ℓ hℓ
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    intro hmeq
    apply hm
    rw [← hmeq]
    refine ⟨fun i ↦ Nat.lt_succ_iff.mp (ℓ i).isLt, ?_⟩
    rw [mem_trimmedIndices] at hℓ
    have : ∑ i : Fin n, (toFinsupp ℓ) i = indexWeight ℓ := rfl
    omega

theorem eval_ofTrimmedCoeffs {F : Type u} [CommSemiring F] {n d : ℕ} (D : ℤ)
    (c : (Fin n → Fin (d + 1)) → F) (x : Fin n → F) :
    MvPolynomial.eval x (ofTrimmedCoeffs D c) =
      ∑ ℓ ∈ trimmedIndices n D d, c ℓ * ∏ i : Fin n, x i ^ (ℓ i : ℕ) := by
  rw [ofTrimmedCoeffs, map_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rfl

theorem ofTrimmedCoeffs_congr {F : Type u} [CommSemiring F] {n d : ℕ} (D : ℤ)
    {c₁ c₂ : (Fin n → Fin (d + 1)) → F}
    (h : ∀ ℓ ∈ trimmedIndices n D d, c₁ ℓ = c₂ ℓ) :
    ofTrimmedCoeffs D c₁ = ofTrimmedCoeffs D c₂ := by
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [h ℓ hℓ]

theorem ofTrimmedCoeffs_eq_zero_of_neg {F : Type u} [CommSemiring F] {n d : ℕ} {D : ℤ}
    (hD : D < 0) (c : (Fin n → Fin (d + 1)) → F) :
    ofTrimmedCoeffs D c = 0 := by
  simp [ofTrimmedCoeffs, trimmedIndices_eq_empty_of_neg hD]

theorem coeff_ofTrimmedCoeffs_eq_zero {F : Type u} [CommSemiring F] {n d : ℕ} (D : ℤ)
    (c : (Fin n → Fin (d + 1)) → F) {m : Fin n →₀ ℕ}
    (hm : ¬((∀ r : Fin n, m r ≤ d) ∧ ((∑ r : Fin n, m r : ℕ) : ℤ) ≤ D)) :
    (ofTrimmedCoeffs D c).coeff m = 0 := by
  classical
  rw [ofTrimmedCoeffs, MvPolynomial.coeff_sum, Finset.sum_eq_zero]
  intro ℓ hℓ
  rw [MvPolynomial.coeff_monomial, ite_eq_right]
  intro hmeq
  apply hm
  rw [← hmeq]
  rw [mem_trimmedIndices] at hℓ
  refine ⟨fun r ↦ Nat.lt_succ_iff.mp (ℓ r).isLt, ?_⟩
  simpa [indexWeight] using hℓ

theorem ofTrimmedCoeffs_eq_zero_of_all_zero {F : Type u} [CommSemiring F] {n d : ℕ} (D : ℤ)
    {c : (Fin n → Fin (d + 1)) → F}
    (h : ∀ ℓ ∈ trimmedIndices n D d, c ℓ = 0) :
    ofTrimmedCoeffs D c = 0 := by
  rw [ofTrimmedCoeffs]
  refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
  rw [h ℓ hℓ, map_zero]

/-- Slice the `i`-th coefficient polynomial $P_i(X_1, \dots, X_n)$ of an `(n + 1)`-variate
polynomial $P(X_1, \dots, X_{n+1}) = \sum_{i=0}^{d} P_i(X_1, \dots, X_n) X_{n+1}^i$
directly from its trimmed coefficient array. -/
noncomputable def sliceLastPoly {F : Type u} [CommSemiring F] {n d : ℕ} (D : ℤ)
    (c : (Fin (n + 1) → Fin (d + 1)) → F) (i : Fin (d + 1)) : MvPolynomial (Fin n) F :=
  ofTrimmedCoeffs (D - (i : ℕ)) (fun ℓ' ↦ c (Fin.snoc ℓ' i))

theorem sliceLastPoly_eq_ofTrimmedCoeffs {F : Type u} [CommSemiring F] {n d : ℕ} (D : ℤ)
    (c : (Fin (n + 1) → Fin (d + 1)) → F) (i : Fin (d + 1)) :
    sliceLastPoly D c i = ofTrimmedCoeffs (D - (i : ℕ)) (fun ℓ' ↦ c (Fin.snoc ℓ' i)) := by
  rfl

theorem ofTrimmedCoeffs_zero_eq_C {F : Type u} [CommSemiring F] {d : ℕ} {D : ℤ}
    (hD : 0 ≤ D) (c : (Fin 0 → Fin (d + 1)) → F) :
    ofTrimmedCoeffs D c = MvPolynomial.C (c Fin.elim0) := by
  have hset : trimmedIndices 0 D d = {Fin.elim0} := by
    ext x
    have hx : x = Fin.elim0 := funext fun i ↦ i.elim0
    subst hx
    simp [hD]
  have h0 : toFinsupp (Fin.elim0 : Fin 0 → Fin (d + 1)) = 0 := by
    ext i
    exact i.elim0
  rw [ofTrimmedCoeffs, hset, Finset.sum_singleton, h0, MvPolynomial.monomial_zero']

/-- Evaluation decomposition $P(x, y) = \sum_{i=0}^{d} P_i(x) \cdot y^i$ for `ofTrimmedCoeffs`. -/
theorem eval_ofTrimmedCoeffs_snoc {F : Type u} [CommSemiring F] {n d : ℕ} (D : ℤ)
    (c : (Fin (n + 1) → Fin (d + 1)) → F) (x : Fin n → F) (y : F) :
    MvPolynomial.eval (Fin.snoc x y) (ofTrimmedCoeffs D c) =
      ∑ i : Fin (d + 1), MvPolynomial.eval x (sliceLastPoly D c i) * y ^ (i : ℕ) := by
  classical
  rw [eval_ofTrimmedCoeffs, trimmedIndices_succ_partition, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_map, sliceLastPoly, eval_ofTrimmedCoeffs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    simp only [snocEmb_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_assoc]
  · intro j₁ _ j₂ _ hj
    exact disjoint_map_snocEmb hj _ _

end Papers.arxiv_2507_00196
