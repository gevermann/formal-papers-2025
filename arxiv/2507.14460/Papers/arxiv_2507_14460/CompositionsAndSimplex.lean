module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Díaz, "A Continuous Analogue for
   Young Diagrams", arXiv:2507.14460 (v1), https://arxiv.org/abs/2507.14460v1. Original paper
   copyright (c) 2025 Rafael Díaz, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Continuous Analogue for Compositions and the Ordered $k$-Simplex

This module formalizes Section 2 of Rafael Díaz, *A Continuous Analogue for Young Diagrams*
(`arXiv:2507.14460v1`) in Lean 4 with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_14460.orderedSimplex`, `Papers.arxiv_2507_14460.affineSimplex`, and
  `Papers.arxiv_2507_14460.orderedSimplexAffineEquiv`: Cartesian and affine coordinate models
  of the $k$-simplex $\Delta^k_x$ and their explicit coordinate bijection.
- `Papers.arxiv_2507_14460.compositionsOfLength` and
  `Papers.arxiv_2507_14460.totalCompositions`: integer compositions of $n$ (via `Composition n`)
  of length $k + 1$, bijection with strictly increasing integer tuples $0 < n_1 < \dots < n_k < n$
  in $\Delta^k_n$, cardinality $\binom{n-1}{k}$, total count $2^{n-1}$, and exponential
  generating function.
- `Papers.arxiv_2507_14460.integral_orderedSimplex_succ`,
  `Papers.arxiv_2507_14460.volume_real_orderedSimplex`, and
  `Papers.arxiv_2507_14460.kappa_eq_exp_sub_one`: recursive integration on $\Delta^k_x$,
  simplex volume $x^k / k!$, and the continuous composition analogue $\kappa(x) = e^x - 1$.

## Source correspondence

- Section 2 (`cafd.tex`, lines 73–98): continuous analogue for compositions, $\Delta^k_x$,
  affine coordinates, $\mathrm{vol}(\Delta^k_x) = x^k / k!$, $\kappa(x) = e^x - 1$, and EGF.
-/

public section

namespace Papers.arxiv_2507_14460

open MeasureTheory Set
open scoped Topology Interval

/-! ### Section 2: Continuous Analogue for Compositions -/

/-- The ordered $k$-simplex $\Delta^k_x \subseteq \mathbb{R}^k$ in Cartesian coordinates. -/
@[expose] def orderedSimplex (k : ℕ) (x : ℝ) : Set (Fin k → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ Monotone u ∧ ∀ i, u i ≤ x}

theorem orderedSimplex_def (k : ℕ) (x : ℝ) :
    orderedSimplex k x = {u | (∀ i, 0 ≤ u i) ∧ Monotone u ∧ ∀ i, u i ≤ x} := rfl

@[simp, grind =] theorem mem_orderedSimplex {k : ℕ} {x : ℝ} {u : Fin k → ℝ} :
    u ∈ orderedSimplex k x ↔ (∀ i, 0 ≤ u i) ∧ Monotone u ∧ ∀ i, u i ≤ x := Iff.rfl

@[simp] theorem orderedSimplex_zero (x : ℝ) : orderedSimplex 0 x = Set.univ := by
  ext u; simp [orderedSimplex, Monotone]

/-- The $k$-simplex $\Delta^k_x$ in affine coordinates. -/
@[expose] def affineSimplex (k : ℕ) (x : ℝ) : Set (Fin (k + 1) → ℝ) :=
  {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i = x}

theorem affineSimplex_def (k : ℕ) (x : ℝ) :
    affineSimplex k x = {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i = x} := rfl

@[simp, grind =] theorem mem_affineSimplex {k : ℕ} {x : ℝ} {z : Fin (k + 1) → ℝ} :
    z ∈ affineSimplex k x ↔ (∀ i, 0 ≤ z i) ∧ ∑ i, z i = x := Iff.rfl

/-- For $x \ge 0$, the $0$-simplex in affine coordinates is the singleton $\{x\}$. -/
theorem affineSimplex_zero {x : ℝ} (hx : 0 ≤ x) :
    affineSimplex 0 x = {fun _ ↦ x} := by
  ext z
  simp only [mem_affineSimplex, Set.mem_singleton_iff, funext_iff]
  constructor
  · rintro ⟨_, hsum⟩ i
    fin_cases i
    simpa using hsum
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [h i]; exact hx
    · simpa using h 0

private def augCoord {k : ℕ} (x : ℝ) (u : Fin k → ℝ) (m : ℕ) : ℝ :=
  if h0 : m = 0 then 0 else if hm : m ≤ k then u ⟨m - 1, by omega⟩ else x

private lemma augCoord_mono {k : ℕ} {x : ℝ} (hx0 : 0 ≤ x) {u : Fin k → ℝ}
    (hu : u ∈ orderedSimplex k x) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    augCoord x u m₁ ≤ augCoord x u m₂ := by
  rcases hu with ⟨h0, hmono, hx⟩; dsimp only [augCoord]
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ <;>
    first | exact le_rfl | exact h0 _ | exact hx0 | exact hx _ | omega
          | exact hmono (Fin.le_def.mpr (by dsimp only; omega))

/-- Explicit bijection between `orderedSimplex k x` and `affineSimplex k x` for $x \ge 0$. -/
def orderedSimplexAffineEquiv (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    orderedSimplex k x ≃ affineSimplex k x where
  toFun u :=
    ⟨fun i : Fin (k + 1) ↦ augCoord x u.1 (i.val + 1) - augCoord x u.1 i.val, by
      refine ⟨fun i ↦ sub_nonneg.mpr (augCoord_mono hx u.2 (Nat.le_succ _)), ?_⟩
      rw [Fin.sum_univ_eq_sum_range
        (fun m ↦ augCoord x u.1 (m + 1) - augCoord x u.1 m) (k + 1),
        Finset.sum_range_sub (fun m ↦ augCoord x u.1 m) (k + 1)]
      simp [augCoord]⟩
  invFun z :=
    let zExt : ℕ → ℝ := fun r ↦ if hr : r < k + 1 then z.1 ⟨r, hr⟩ else 0
    ⟨fun j : Fin k ↦ ∑ r ∈ Finset.range (j.val + 1), zExt r, by
      rcases z.2 with ⟨hz0, hzsum⟩
      have hzExt0 : ∀ r, 0 ≤ zExt r := fun r ↦ by
        dsimp only [zExt]
        split_ifs with hr
        · exact hz0 _
        · exact le_rfl
      have hsum_eq : ∑ r ∈ Finset.range (k + 1), zExt r = x := by
        have hz_eq : (∑ i : Fin (k + 1), z.1 i) = ∑ i : Fin (k + 1), zExt i.val :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp only [zExt]; simp [i.isLt]
        rw [← hzsum, hz_eq, Fin.sum_univ_eq_sum_range zExt (k + 1)]
      refine ⟨fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hzExt0 _, fun _ _ hj ↦ ?_, fun _ ↦ ?_⟩
      · exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.add_le_add_right hj 1)) (fun _ _ _ ↦ hzExt0 _)
      · rw [← hsum_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) (fun _ _ _ ↦ hzExt0 _)⟩
  left_inv u := by
    apply Subtype.ext; ext j; dsimp only
    have hcongr : ∀ r ∈ Finset.range (j.val + 1),
        (if hr : r < k + 1 then augCoord x u.1 (r + 1) - augCoord x u.1 r else 0) =
          augCoord x u.1 (r + 1) - augCoord x u.1 r := by
      intro r hr; rw [Finset.mem_range] at hr; simp [show r < k + 1 by omega]
    rw [Finset.sum_congr rfl hcongr,
      Finset.sum_range_sub (fun m ↦ augCoord x u.1 m) (j.val + 1)]
    have h1 : augCoord x u.1 (j.val + 1) = u.1 j := by simp [augCoord]
    have h0 : augCoord x u.1 0 = 0 := by simp [augCoord]
    rw [h1, h0, sub_zero]
  right_inv z := by
    apply Subtype.ext; ext i; dsimp only
    rcases z.2 with ⟨_, hzsum⟩
    let zExt : ℕ → ℝ := fun r ↦ if hr : r < k + 1 then z.1 ⟨r, hr⟩ else 0
    have hsum_eq : ∑ r ∈ Finset.range (k + 1), zExt r = x := by
      have hz_eq : (∑ j : Fin (k + 1), z.1 j) = ∑ j : Fin (k + 1), zExt j.val :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp only [zExt]; simp [j.isLt]
      rw [← hzsum, hz_eq, Fin.sum_univ_eq_sum_range zExt (k + 1)]
    have h_step : ∀ m ≤ k + 1,
        augCoord x (fun j : Fin k ↦ ∑ r ∈ Finset.range (j.val + 1), zExt r) m =
          ∑ r ∈ Finset.range m, zExt r := by
      intro m hm; dsimp only [augCoord]; split_ifs with h0 hle
      · simp [h0]
      · have hm1 : m - 1 + 1 = m := by omega
        simp [hm1]
      · have hmk : m = k + 1 := by omega
        subst hmk; exact hsum_eq.symm
    rw [h_step (i.val + 1) (by omega), h_step i.val (by omega), Finset.sum_range_succ_sub_sum]
    dsimp only [zExt]; simp [i.isLt]

/-- The finite set of compositions of $n$ (in `Composition n`) of length $k + 1$. -/
@[expose] noncomputable def compositionsOfLength (n k : ℕ) : Finset (Composition n) := by
  classical
  exact Finset.univ.filter (fun c : Composition n ↦ c.length = k + 1)

@[simp, grind =] theorem mem_compositionsOfLength {n k : ℕ} {c : Composition n} :
    c ∈ compositionsOfLength n k ↔ c.length = k + 1 := by
  classical
  simp [compositionsOfLength]

/-- The finite set of strictly increasing integer tuples $0 < t_0 < \dots < t_{k-1} < n$. -/
@[expose] def strictIntSimplex (n k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Ioo 0 n).filter StrictMono

@[simp, grind =] theorem mem_strictIntSimplex {n k : ℕ} {t : Fin k → ℕ} :
    t ∈ strictIntSimplex n k ↔ (∀ i, 0 < t i) ∧ StrictMono t ∧ ∀ i, t i < n := by
  simp only [strictIntSimplex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ (h1 i).1, h2, fun i ↦ (h1 i).2⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ ⟨h1 i, h3 i⟩, h2⟩⟩

/-- Every tuple $t \in \mathrm{strictIntSimplex}\ n\ k$ embeds as an interior integer point of
`orderedSimplex k n`. -/
theorem cast_mem_orderedSimplex_of_mem_strictIntSimplex {n k : ℕ} {t : Fin k → ℕ}
    (ht : t ∈ strictIntSimplex n k) :
    (fun i ↦ (t i : ℝ)) ∈ orderedSimplex k n ∧
      (∀ i, (0 : ℝ) < t i) ∧ StrictMono (fun i ↦ (t i : ℝ)) ∧ ∀ i, (t i : ℝ) < n := by
  rcases mem_strictIntSimplex.mp ht with ⟨h0, hmono, hlt⟩
  exact ⟨⟨fun _ ↦ Nat.cast_nonneg _, fun _ _ hij ↦ Nat.cast_le.mpr (hmono.monotone hij),
      fun i ↦ Nat.cast_le.mpr (hlt i).le⟩,
    fun i ↦ Nat.cast_pos.mpr (h0 i), fun _ _ hij ↦ Nat.cast_lt.mpr (hmono hij),
    fun i ↦ Nat.cast_lt.mpr (hlt i)⟩

private def natAugCoord {k : ℕ} (n : ℕ) (t : Fin k → ℕ) (m : ℕ) : ℕ :=
  if h0 : m = 0 then 0 else if hm : m ≤ k then t ⟨m - 1, by omega⟩ else n

private lemma natAugCoord_strictMono {k n : ℕ} (hn0 : 0 < n) {t : Fin k → ℕ}
    (ht : t ∈ strictIntSimplex n k) {m₁ m₂ : ℕ} (hm₁ : m₁ < m₂) (hm₂ : m₂ ≤ k + 1) :
    natAugCoord n t m₁ < natAugCoord n t m₂ := by
  rcases mem_strictIntSimplex.mp ht with ⟨h0, hmono, hn⟩
  dsimp only [natAugCoord]
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ <;>
    first | exact h0 _ | exact hn0 | exact hn _ | omega
          | exact hmono (Fin.lt_def.mpr (by dsimp only; omega))

private lemma sum_range_natAugCoord_sub {k n : ℕ} (hn0 : 0 < n) {t : Fin k → ℕ}
    (ht : t ∈ strictIntSimplex n k) {m : ℕ} (hm : m ≤ k + 1) :
    ∑ r ∈ Finset.range m, (natAugCoord n t (r + 1) - natAugCoord n t r) = natAugCoord n t m := by
  induction m with
  | zero => simp [natAugCoord]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hle := (natAugCoord_strictMono hn0 ht (Nat.lt_add_one m) hm).le; omega

private lemma list_getD_eq_getElem (l : List ℕ) (r : ℕ) (hr : r < l.length) :
    l.getD r 0 = l[r] := by simp [List.getD, hr]

private lemma sum_range_blocks_getD {n k : ℕ} (c : Composition n) (hlen : c.length = k + 1) :
    ∑ r ∈ Finset.range (k + 1), c.blocks.getD r 0 = n := by
  have hpsum := c.blocks_sum
  have hof : List.ofFn (fun r : Fin (k + 1) ↦ c.blocks.getD r.val 0) = c.blocks :=
    List.ext_getElem (by simp [hlen]) fun r _ hr2 ↦ by
      simp only [List.getElem_ofFn, list_getD_eq_getElem _ _ hr2]
  rw [← hof, List.sum_ofFn,
    Fin.sum_univ_eq_sum_range (fun r ↦ c.blocks.getD r 0) (k + 1)] at hpsum
  exact hpsum

/-- Bijection between compositions of $n \ge 1$ of length $k + 1$ and strictly increasing integer
tuples $0 < n_1 < \dots < n_k < n$ via partial sums $n_i = \sum_{j=0}^{i-1} l_j$. -/
def compositionStrictIntSimplexEquiv {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    {c : Composition n // c ∈ compositionsOfLength n k} ≃ {t // t ∈ strictIntSimplex n k} where
  toFun c :=
    ⟨fun i : Fin k ↦ ∑ r ∈ Finset.range (i.val + 1), c.1.blocks.getD r 0, by
      have hlen : c.1.blocks.length = k + 1 := mem_compositionsOfLength.mp c.2
      have hlt_sum : ∀ a b, a < b → b ≤ k + 1 →
          ∑ r ∈ Finset.range a, c.1.blocks.getD r 0 <
            ∑ r ∈ Finset.range b, c.1.blocks.getD r 0 := fun a b hab hb ↦
        Finset.sum_lt_sum_of_subset (Finset.range_mono (by omega))
          (Finset.mem_range.mpr (by omega)) Finset.notMem_range_self
          (by rw [list_getD_eq_getElem _ _ (by omega)]
              exact c.1.blocks_pos (List.getElem_mem _))
          (fun _ _ _ ↦ Nat.zero_le _)
      rw [mem_strictIntSimplex]
      refine ⟨fun i ↦ ?_, fun _ _ hij ↦ hlt_sum _ _ (by omega) (by omega), fun i ↦ ?_⟩
      · simpa using hlt_sum 0 (i.val + 1) (by omega) (by omega)
      · calc ∑ r ∈ Finset.range (i.val + 1), c.1.blocks.getD r 0
            < ∑ r ∈ Finset.range (k + 1), c.1.blocks.getD r 0 := hlt_sum _ _ (by omega) le_rfl
          _ = n := sum_range_blocks_getD c.1 hlen⟩
  invFun t :=
    ⟨{ blocks := List.ofFn
        (fun i : Fin (k + 1) ↦ natAugCoord n t.1 (i.val + 1) - natAugCoord n t.1 i.val)
       blocks_pos := fun {l} hl ↦ by
         rcases List.mem_ofFn.mp hl with ⟨i, rfl⟩
         have hlt := natAugCoord_strictMono hn t.2 (Nat.lt_add_one i.val) (by omega); omega
       blocks_sum := by
         rw [List.sum_ofFn,
           Fin.sum_univ_eq_sum_range
             (fun r ↦ natAugCoord n t.1 (r + 1) - natAugCoord n t.1 r) (k + 1),
           sum_range_natAugCoord_sub hn t.2 le_rfl]
         simp [natAugCoord] },
      mem_compositionsOfLength.mpr (by simp [Composition.length])⟩
  left_inv c := by
    have hlen : c.1.blocks.length = k + 1 := mem_compositionsOfLength.mp c.2
    have hsum_all := sum_range_blocks_getD c.1 hlen
    apply Subtype.ext; apply Composition.ext; apply List.ext_getElem (by simp [hlen])
    intro m _ hm; simp only [List.getElem_ofFn]
    have hget : c.1.blocks.getD m 0 = c.1.blocks[m] := list_getD_eq_getElem c.1.blocks m hm
    by_cases hmk : m = k
    · subst hmk
      have hk1 : ¬ m + 1 ≤ m := by omega
      have hsub_eq : (∑ r ∈ Finset.range m, c.1.blocks.getD r 0) + c.1.blocks[m] = n := by
        rw [← hget, ← Finset.sum_range_succ, hsum_all]
      by_cases hm0 : m = 0
      · subst hm0; simp at hsub_eq; simp [natAugCoord, hsub_eq]
      · have hm1 : m - 1 + 1 = m := by omega
        simp only [natAugCoord, Nat.add_one_ne_zero, hm0, hk1, ↓reduceDIte, le_rfl, hm1]
        omega
    · have h1 : m + 1 ≤ k := by omega
      have h2 : m ≤ k := by omega
      by_cases hm0 : m = 0
      · subst hm0
        simp only [natAugCoord, Nat.add_one_ne_zero, ↓reduceDIte, h1, tsub_zero]
        exact hget
      · have hm1 : m - 1 + 1 = m := by omega
        simp only [natAugCoord, Nat.add_one_ne_zero, hm0, h1, h2, hm1, ↓reduceDIte,
          Nat.add_sub_cancel, Finset.sum_range_succ, hget]
        omega
  right_inv t := by
    apply Subtype.ext; ext i; dsimp only [List.getElem_ofFn]
    have hcongr : ∀ r ∈ Finset.range (i.val + 1),
        (List.ofFn fun j : Fin (k + 1) ↦
          natAugCoord n t.1 (j.val + 1) - natAugCoord n t.1 j.val).getD r 0 =
          natAugCoord n t.1 (r + 1) - natAugCoord n t.1 r := fun r hr ↦ by
      rw [Finset.mem_range] at hr
      rw [list_getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    rw [Finset.sum_congr rfl hcongr, sum_range_natAugCoord_sub hn t.2 (by omega)]
    simp [natAugCoord]

private def strictIntSimplexPowersetEquiv (n k : ℕ) :
    {t // t ∈ strictIntSimplex n k} ≃ {u // u ∈ (Finset.Ioo 0 n).powersetCard k} where
  toFun t :=
    ⟨Finset.univ.image t.1, by
      rcases mem_strictIntSimplex.mp t.2 with ⟨h0, hmono, hn⟩
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_,
        by rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]⟩
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact Finset.mem_Ioo.mpr ⟨h0 i, hn i⟩⟩
  invFun u :=
    let hu := Finset.mem_powersetCard.mp u.2
    ⟨fun i : Fin k ↦ u.1.orderEmbOfFin hu.2 i, by
      rw [mem_strictIntSimplex]
      exact ⟨fun i ↦ (Finset.mem_Ioo.mp (hu.1 (Finset.orderEmbOfFin_mem _ _ _))).1,
        (u.1.orderEmbOfFin hu.2).strictMono,
        fun i ↦ (Finset.mem_Ioo.mp (hu.1 (Finset.orderEmbOfFin_mem _ _ _))).2⟩⟩
  left_inv t := by
    apply Subtype.ext; rcases mem_strictIntSimplex.mp t.2 with ⟨_, hmono, _⟩
    have hcard : (Finset.univ.image t.1).card = k := by
      rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]
    have heq := Finset.orderEmbOfFin_unique' (f := OrderEmbedding.ofStrictMono t.1 hmono)
      hcard (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact funext fun i ↦ (congrFun (congrArg DFunLike.coe heq) i).symm
  right_inv u := by
    apply Subtype.ext; have hu := (Finset.mem_powersetCard.mp u.2).2
    ext x; dsimp only
    rw [← Finset.mem_coe (s := u.1), ← Finset.range_orderEmbOfFin u.1 hu]
    simp

/-- The number of compositions of $n \ge 1$ of length $k + 1$ is $\binom{n - 1}{k}$. -/
theorem card_compositionsOfLength {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (compositionsOfLength n k).card = (n - 1).choose k := by
  let e := (compositionStrictIntSimplexEquiv hn k).trans (strictIntSimplexPowersetEquiv n k)
  have hcard_eq : (compositionsOfLength n k).card = ((Finset.Ioo 0 n).powersetCard k).card :=
    Finset.card_bij (fun c hc ↦ (e ⟨c, hc⟩).1) (fun c hc ↦ (e ⟨c, hc⟩).2)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
      (fun u hu ↦ ⟨(e.symm ⟨u, hu⟩).1, (e.symm ⟨u, hu⟩).2,
        congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)⟩)
  rw [hcard_eq, Finset.card_powersetCard, Nat.card_Ioo, Nat.sub_zero]

/-- The total number $c(n)$ of integer compositions of $n$. -/
@[expose] noncomputable def totalCompositions (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, (compositionsOfLength n k).card

theorem totalCompositions_def (n : ℕ) :
    totalCompositions n = ∑ k ∈ Finset.range n, (compositionsOfLength n k).card := rfl

/-- `totalCompositions n` agrees with `Fintype.card (Composition n)` for every $n \ge 1$. -/
theorem totalCompositions_eq_card_composition {n : ℕ} (hn : 1 ≤ n) :
    totalCompositions n = Fintype.card (Composition n) := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Composition n)))
    (f := fun c : Composition n ↦ c.length - 1) (t := Finset.range n) fun c _ ↦ by
      have hpos : 0 < c.length := Composition.length_pos_of_pos c hn
      have hle : c.length ≤ n := c.length_le
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only
      omega
  rw [Finset.card_univ] at hfib
  rw [totalCompositions_def, hfib]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg Finset.card ?_
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_compositionsOfLength]
  have hpos : 0 < c.length := Composition.length_pos_of_pos c hn
  have hsub : c.length = k + 1 ↔ c.length - 1 = k := by omega
  exact hsub

/-- For every $n \ge 1$, the total number of compositions of $n$ is $c(n) = 2^{n-1}$. -/
theorem totalCompositions_eq_two_pow {n : ℕ} (hn : 1 ≤ n) :
    totalCompositions n = 2 ^ (n - 1) := by
  rw [totalCompositions_def]; simp_rw [card_compositionsOfLength hn]
  have hn1 : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn1]; exact Nat.sum_range_choose (n - 1)

/-! ### Simplex Measurability, Recursive Integration, Volume, and $\kappa(x)$ -/

/-- The ordered simplex $\Delta^k_x$ is closed, hence measurable. -/
theorem isClosed_orderedSimplex (k : ℕ) (x : ℝ) : IsClosed (orderedSimplex k x) := by
  have heq : orderedSimplex k x =
      (⋂ i : Fin k, {u | 0 ≤ u i}) ∩
        (⋂ (i : Fin k) (j : Fin k) (_ : i ≤ j), {u | u i ≤ u j}) ∩
        (⋂ i : Fin k, {u | u i ≤ x}) := by
    ext u; simp only [mem_orderedSimplex, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun _ _ hij ↦ h2 hij⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun _ _ hij ↦ h2 _ _ hij, h3⟩⟩
  rw [heq]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply i) (continuous_apply j)
  · exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const

/-- The ordered simplex $\Delta^k_x$ is compact. -/
theorem isCompact_orderedSimplex (k : ℕ) (x : ℝ) : IsCompact (orderedSimplex k x) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := 0) (b := x))
    (isClosed_orderedSimplex k x) ?_
  intro u hu i _; exact ⟨hu.1 i, hu.2.2 i⟩

/-- The ordered simplex $\Delta^k_x$ is measurable. -/
theorem measurableSet_orderedSimplex (k : ℕ) (x : ℝ) : MeasurableSet (orderedSimplex k x) :=
  (isClosed_orderedSimplex k x).measurableSet

private lemma snoc_mem_orderedSimplex_iff {k : ℕ} {x t : ℝ} {v : Fin k → ℝ} :
    Fin.snoc v t ∈ orderedSimplex (k + 1) x ↔
      t ∈ Set.Icc 0 x ∧ v ∈ orderedSimplex k t := by
  simp only [mem_orderedSimplex, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨h0, hmono, hx⟩
    refine ⟨⟨by simpa using h0 (Fin.last k), by simpa using hx (Fin.last k)⟩,
      fun i ↦ by simpa using h0 i.castSucc,
      fun i j hij ↦ by simpa using hmono (Fin.castSucc_le_castSucc_iff.mpr hij),
      fun i ↦ by simpa using hmono (Fin.le_last i.castSucc)⟩
  · rintro ⟨⟨ht0, htx⟩, hv0, hvmono, hvt⟩
    refine ⟨Fin.lastCases (by simpa using ht0) (fun i ↦ by simpa using hv0 i), ?_,
      Fin.lastCases (by simpa using htx) (fun i ↦ by simpa using (hvt i).trans htx)⟩
    intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
      intro hij
    · simp
    · exfalso; exact not_le_of_gt (Fin.castSucc_lt_last j') hij
    · simpa using hvt i'
    · simpa using hvmono (Fin.castSucc_le_castSucc_iff.mp hij)

/-- Recursive integration formula on $\Delta^{k+1}_x$:
$\int_{\Delta^{k+1}_x} f(u)\,du = \int_0^x \left(\int_{\Delta^k_t} f(v, t)\,dv\right) dt$. -/
theorem integral_orderedSimplex_succ (k : ℕ) {x : ℝ} (hx : 0 ≤ x)
    {f : (Fin (k + 1) → ℝ) → ℝ} (hf : Continuous f) :
    (∫ u in orderedSimplex (k + 1) x, f u) =
      ∫ t in (0 : ℝ)..x, ∫ v in orderedSimplex k t, f (Fin.snoc v t) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
  have he_symm : ∀ p : ℝ × (Fin k → ℝ), e.symm p = Fin.snoc p.2 p.1 := by
    intro p; ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [e, MeasurableEquiv.piFinSuccAbove]
  have hpre : e.symm ⁻¹' orderedSimplex (k + 1) x =
      {p : ℝ × (Fin k → ℝ) | p.1 ∈ Set.Icc 0 x ∧ p.2 ∈ orderedSimplex k p.1} := by
    ext p
    simp only [Set.mem_preimage, he_symm, snoc_mem_orderedSimplex_iff, Set.mem_ofPred_eq]
  have hcont_prod : Continuous fun p : ℝ × (Fin k → ℝ) ↦ f (Fin.snoc p.2 p.1) := by
    refine hf.comp (continuous_pi fun i ↦ ?_)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_last] using continuous_fst
    · simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_snd
  have hint_prod : IntegrableOn (fun p : ℝ × (Fin k → ℝ) ↦ f (Fin.snoc p.2 p.1))
      (e.symm ⁻¹' orderedSimplex (k + 1) x) volume := by
    rw [hpre]
    have hsub : {p : ℝ × (Fin k → ℝ) | p.1 ∈ Set.Icc 0 x ∧ p.2 ∈ orderedSimplex k p.1} ⊆
        Set.Icc 0 x ×ˢ orderedSimplex k x := by
      rintro ⟨t, v⟩ ⟨ht, hv⟩; exact ⟨ht, hv.1, hv.2.1, fun i ↦ (hv.2.2 i).trans ht.2⟩
    exact (hcont_prod.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_orderedSimplex k x))).mono_set hsub
  have hset : (∫ u in orderedSimplex (k + 1) x, f u) =
      ∫ p in e.symm ⁻¹' orderedSimplex (k + 1) x, f (Fin.snoc p.2 p.1) := by
    have h1 := hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding f
      (orderedSimplex (k + 1) x)
    simp only [he_symm] at h1; exact h1.symm
  rw [hset]
  have heq_ind : (fun p : ℝ × (Fin k → ℝ) ↦
      (Set.Icc 0 x).indicator (fun t ↦ (orderedSimplex k t).indicator
        (fun v ↦ f (Fin.snoc v t)) p.2) p.1) =
      (e.symm ⁻¹' orderedSimplex (k + 1) x).indicator (fun p ↦ f (Fin.snoc p.2 p.1)) := by
    ext ⟨t, v⟩; rw [hpre, Set.indicator_apply, Set.indicator_apply, Set.indicator_apply]
    dsimp only [Set.mem_ofPred_eq]; split_ifs <;> simp_all
  have hind : (∫ p in e.symm ⁻¹' orderedSimplex (k + 1) x, f (Fin.snoc p.2 p.1)) =
      ∫ p : ℝ × (Fin k → ℝ),
        (Set.Icc 0 x).indicator (fun t ↦ (orderedSimplex k t).indicator
          (fun v ↦ f (Fin.snoc v t)) p.2) p.1 := by
    rw [← MeasureTheory.integral_indicator
      (e.symm.measurable (measurableSet_orderedSimplex _ _)), heq_ind]
  rw [hind, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod]
  · have hinner : (fun t : ℝ ↦ ∫ v : Fin k → ℝ,
        (Set.Icc 0 x).indicator (fun t' ↦ (orderedSimplex k t').indicator
          (fun v' ↦ f (Fin.snoc v' t')) v) t) =
        fun t : ℝ ↦ (Set.Icc 0 x).indicator
          (fun t' ↦ ∫ v in orderedSimplex k t', f (Fin.snoc v t')) t := by
      ext t; by_cases ht : t ∈ Set.Icc 0 x
      · simp [ht, MeasureTheory.integral_indicator (measurableSet_orderedSimplex k t)]
      · simp [ht]
    rw [hinner, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  · rw [← MeasureTheory.Measure.volume_eq_prod, heq_ind]
    exact hint_prod.integrable_indicator (e.symm.measurable (measurableSet_orderedSimplex _ _))

/-- The Euclidean volume of the $k$-simplex $\Delta^k_x$ for $x \ge 0$ is $x^k / k!$. -/
theorem volume_real_orderedSimplex (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    MeasureTheory.volume.real (orderedSimplex k x) = x ^ k / (k.factorial : ℝ) := by
  induction k generalizing x with
  | zero =>
    have huniv : (volume (Set.univ : Set (Fin 0 → ℝ))) = 1 := by
      have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ fun _ ↦ Set.univ := by
        ext; simp
      rw [hpi, MeasureTheory.volume_pi_pi]; simp
    simp [MeasureTheory.Measure.real, huniv]
  | succ k ih =>
    have hvol : MeasureTheory.volume.real (orderedSimplex (k + 1) x) =
        ∫ _ in orderedSimplex (k + 1) x, (1 : ℝ) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    rw [hvol, integral_orderedSimplex_succ k hx continuous_const]
    have hcongr : ∀ t ∈ Set.uIcc 0 x,
        (∫ _ in orderedSimplex k t, (1 : ℝ)) = t ^ k / (k.factorial : ℝ) := by
      intro t ht; rw [Set.uIcc_of_le hx] at ht
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, ih ht.1]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp

/-- The continuous analogue $\kappa(x) := \sum_{k=1}^{\infty} \mathrm{vol}(\Delta^k_x)$ of the
total composition count $c(n) = 2^{n-1}$. -/
@[expose] noncomputable def kappa (x : ℝ) : ℝ :=
  ∑' k : ℕ, if 1 ≤ k then MeasureTheory.volume.real (orderedSimplex k x) else 0

theorem kappa_def (x : ℝ) :
    kappa x =
      ∑' k : ℕ, if 1 ≤ k then MeasureTheory.volume.real (orderedSimplex k x) else 0 := rfl

private lemma hasSum_pos_terms_of_exp (x : ℝ) :
    HasSum (fun k : ℕ ↦ if 1 ≤ k then x ^ k / (k.factorial : ℝ) else 0) (Real.exp x - 1) := by
  have hexp : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have h0 : HasSum (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0) 1 :=
    hasSum_single 0 (fun _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hb)
  refine (hexp.sub h0).congr_fun fun k ↦ ?_
  cases k <;> simp

/-- For every $x \ge 0$, the series $\sum_{k=1}^{\infty} \mathrm{vol}(\Delta^k_x)$ has sum
$e^x - 1$. -/
theorem hasSum_kappa {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ ↦ if 1 ≤ k then MeasureTheory.volume.real (orderedSimplex k x) else 0)
      (Real.exp x - 1) := by
  refine (hasSum_pos_terms_of_exp x).congr_fun fun k ↦ ?_
  split_ifs with hk
  · exact volume_real_orderedSimplex k hx
  · rfl

/-- Closed form $\kappa(x) = e^x - 1$ for $x \ge 0$. -/
theorem kappa_eq_exp_sub_one {x : ℝ} (hx : 0 ≤ x) : kappa x = Real.exp x - 1 :=
  (hasSum_kappa hx).tsum_eq

/-- Exponential generating function identity $\sum_{n=1}^{\infty} c(n)\frac{x^n}{n!} =
\frac{1}{2}(e^{2x} - 1)$. -/
theorem hasSum_totalCompositions_egf (x : ℝ) :
    HasSum
      (fun n : ℕ ↦ if 1 ≤ n then (totalCompositions n : ℝ) * x ^ n / (n.factorial : ℝ) else 0)
      ((Real.exp (2 * x) - 1) / 2) := by
  refine ((hasSum_pos_terms_of_exp (2 * x)).div_const 2).congr_fun fun n ↦ ?_
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.le_add_left, ↓reduceIte, totalCompositions_eq_two_pow (Nat.le_add_left 1 n),
      Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
    rw [mul_pow, hpow]; ring

/-- Exponential generating function in terms of $\kappa$: for $x \ge 0$,
$\sum_{n=1}^{\infty} c(n)\frac{x^n}{n!} = \frac{\kappa(2 x)}{2}$. -/
theorem hasSum_totalCompositions_egf_eq_kappa {x : ℝ} (hx : 0 ≤ x) :
    HasSum
      (fun n : ℕ ↦ if 1 ≤ n then (totalCompositions n : ℝ) * x ^ n / (n.factorial : ℝ) else 0)
      (kappa (2 * x) / 2) := by
  rw [kappa_eq_exp_sub_one (by linarith)]
  exact hasSum_totalCompositions_egf x

end Papers.arxiv_2507_14460
