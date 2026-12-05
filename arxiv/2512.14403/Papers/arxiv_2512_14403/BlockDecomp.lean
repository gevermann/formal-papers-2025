module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeck Lim, Akshat Mudgal, Cosmin Pohoata,
   Xuancheng Shao, "On exponential Freiman dimension", arXiv:2512.14403,
   https://arxiv.org/abs/2512.14403. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.DiscreteBrunnMinkowski
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Papers.arxiv_2512_14403.Compression
public import Papers.arxiv_2512_14403.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Decomposition and Discrete Brunn--Minkowski Reduction

This module formalizes the second half of Section 2 (*Compressions and Brunn--Minkowski*) of *On
exponential Freiman dimension* (`arXiv:2512.14403`), partitioning a downward-closed subset
$A' \subseteq \mathbb{N}^d$ containing $\{0, 1\}^d$ (provided by
`Papers.arxiv_2512_14403.Compression`) into blocks $A_S$, $B_S$ and fibers $A_S(u)$, $B_S(w)$ and
applying the discrete Brunn--Minkowski inequality to reduce Theorem 1.1
(`thm:Cd-main`) to Theorem 1.2 (`lem:mainineq`).

## Main declarations

* `Papers.arxiv_2512_14403.blockA`, `Papers.arxiv_2512_14403.blockB`,
  `Papers.arxiv_2512_14403.sum_card_blockA`, `Papers.arxiv_2512_14403.sum_card_blockB`,
  `Papers.arxiv_2512_14403.blockA_univ_card`, `Papers.arxiv_2512_14403.blockB_univ_card`:
  block partition $A' = \bigsqcup_S A_S$ and $A' + A' = \bigsqcup_S B_S$ and top-block counts
  $2^d$ and $3^d$.
* `Papers.arxiv_2512_14403.toGridS`, `Papers.arxiv_2512_14403.fiberA`,
  `Papers.arxiv_2512_14403.fiberB`, `Papers.arxiv_2512_14403.card_blockA_eq_sum_fiberA`,
  `Papers.arxiv_2512_14403.card_blockB_eq_sum_fiberB`,
  `Papers.arxiv_2512_14403.fiberSum_subset`,
  `Papers.arxiv_2512_14403.fiberSum_shift_subset_right`,
  `Papers.arxiv_2512_14403.fiberSum_shift_subset_left`: fiber decomposition and Lemma 2.5
  (`lem:fibersum`).
* `Papers.arxiv_2512_14403.discrete_brunn_minkowski`: 1-to-1 recall of Lemma 2.6
  (`\label{lem:discbm}`, `Finset.discrete_brunn_minkowski_fin`).
* `Papers.arxiv_2512_14403.validCubeSeq_of_block`,
  `Papers.arxiv_2512_14403.card_add_self_ge_of_analytic`: construction of `ValidCubeSeq` via
  discrete Brunn--Minkowski (`Finset.card_add_add_negBoolCube_rpow_ge`) and reduction of
  Theorem 1.1 to Theorem 1.2.

## Source correspondence

From `A+A_cubes_arxiv.tex` (Section 2, lines 429--474):
* Lines 429--441: `blockA`, `blockB`, `fiberA`, `fiberB`, `sum_card_blockA`, `sum_card_blockB`,
  `blockA_univ_card`, `blockB_univ_card`, `card_blockA_eq_sum_fiberA`,
  `card_blockB_eq_sum_fiberB`.
* Lemma `\label{lem:fibersum}` (lines 442--452): `fiberSum_subset`,
  `fiberSum_shift_subset_right`, `fiberSum_shift_subset_left` (strengthened without unused
  emptiness assumptions).
* Lemma `\label{lem:discbm}` (lines 454--460): `discrete_brunn_minkowski`.
* Lines 461--474 (reduction to `\label{lem:mainineq}`): `validCubeSeq_of_block`,
  `card_add_self_ge_of_analytic`.

## Source notes

None (note: in the proof of `\label{lem:fibersum}`, line 451 writes $w = v \times \{1\}^{d-k}$
where $w = u \times \{1\}^{d-k}$ is intended so that $A_S(v) + \{1\}^{d-k} \subseteq B_S(u + v)$,
and the second inclusion holds whenever $\{0, 1\}^d \subseteq A$ without requiring
$A_S(u) = \emptyset$).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2512_14403

/-! ### Block Decomposition and `lem:fibersum` -/

section BlockDecomposition

/-- Block $A_S$ of elements $a \in A'$ with $a_i < 2$ for $i \in S$ and $a_i \ge 2$ for
$i \notin S$. -/
def blockA {d : ℕ} (A' : Finset (Fin d → ℕ)) (S : Finset (Fin d)) : Finset (Fin d → ℕ) :=
  A'.filter fun a ↦ ∀ i, (i ∈ S → a i < 2) ∧ (i ∉ S → 2 ≤ a i)

/-- Definitional unfolding of `blockA`. -/
theorem blockA_def {d : ℕ} (A' : Finset (Fin d → ℕ)) (S : Finset (Fin d)) :
    blockA A' S = A'.filter fun a ↦ ∀ i, (i ∈ S → a i < 2) ∧ (i ∉ S → 2 ≤ a i) := by
  rfl

/-- Membership characterization for `blockA`. -/
@[simp]
theorem mem_blockA {d : ℕ} {A' : Finset (Fin d → ℕ)} {S : Finset (Fin d)} {a : Fin d → ℕ} :
    a ∈ blockA A' S ↔ a ∈ A' ∧ ∀ i, (i ∈ S → a i < 2) ∧ (i ∉ S → 2 ≤ a i) := by
  simp [blockA_def]

/-- Block $B_S$ of elements $b \in A' + A'$ with $b_i < 3$ for $i \in S$ and $b_i \ge 3$ for
$i \notin S$. -/
def blockB {d : ℕ} (A' : Finset (Fin d → ℕ)) (S : Finset (Fin d)) : Finset (Fin d → ℕ) :=
  (A' + A').filter fun b ↦ ∀ i, (i ∈ S → b i < 3) ∧ (i ∉ S → 3 ≤ b i)

/-- Definitional unfolding of `blockB`. -/
theorem blockB_def {d : ℕ} (A' : Finset (Fin d → ℕ)) (S : Finset (Fin d)) :
    blockB A' S = (A' + A').filter fun b ↦ ∀ i, (i ∈ S → b i < 3) ∧ (i ∉ S → 3 ≤ b i) := by
  rfl

/-- Membership characterization for `blockB`. -/
@[simp]
theorem mem_blockB {d : ℕ} {A' : Finset (Fin d → ℕ)} {S : Finset (Fin d)} {b : Fin d → ℕ} :
    b ∈ blockB A' S ↔ b ∈ A' + A' ∧ ∀ i, (i ∈ S → b i < 3) ∧ (i ∉ S → 3 ≤ b i) := by
  simp [blockB_def]

/-- Partition identity $|A'| = \sum_{S \subseteq [d]} |A_S|$. -/
theorem sum_card_blockA {d : ℕ} (A' : Finset (Fin d → ℕ)) :
    ∑ S : Finset (Fin d), (blockA A' S).card = A'.card := by
  classical
  let f : (Fin d → ℕ) → Finset (Fin d) := fun a ↦ Finset.univ.filter fun i ↦ a i < 2
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) fun a _ ↦ Finset.mem_univ _]
  refine Finset.sum_congr rfl fun S _ ↦ congr_arg Finset.card ?_
  ext a
  simp only [Finset.mem_filter, mem_blockA, f]
  constructor
  · rintro ⟨ha, hS⟩
    refine ⟨ha, Finset.ext fun i ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      by_contra hni
      have hge := (hS i).2 hni
      omega
    · exact (hS i).1
  · rintro ⟨ha, hS⟩
    refine ⟨ha, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩⟩
    · have hmem : i ∈ Finset.univ.filter fun j ↦ a j < 2 := hS ▸ hi
      exact (Finset.mem_filter.mp hmem).2
    · have hnmem : i ∉ Finset.univ.filter fun j ↦ a j < 2 := fun h ↦ hi (hS.symm ▸ h)
      have hlt : ¬ a i < 2 := fun h ↦ hnmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega

/-- Partition identity $|A' + A'| = \sum_{S \subseteq [d]} |B_S|$. -/
theorem sum_card_blockB {d : ℕ} (A' : Finset (Fin d → ℕ)) :
    ∑ S : Finset (Fin d), (blockB A' S).card = (A' + A').card := by
  classical
  let f : (Fin d → ℕ) → Finset (Fin d) := fun b ↦ Finset.univ.filter fun i ↦ b i < 3
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) fun b _ ↦ Finset.mem_univ _]
  refine Finset.sum_congr rfl fun S _ ↦ congr_arg Finset.card ?_
  ext b
  simp only [Finset.mem_filter, mem_blockB, f]
  constructor
  · rintro ⟨hb, hS⟩
    refine ⟨hb, Finset.ext fun i ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      by_contra hni
      have hge := (hS i).2 hni
      omega
    · exact (hS i).1
  · rintro ⟨hb, hS⟩
    refine ⟨hb, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩⟩
    · have hmem : i ∈ Finset.univ.filter fun j ↦ b j < 3 := hS ▸ hi
      exact (Finset.mem_filter.mp hmem).2
    · have hnmem : i ∉ Finset.univ.filter fun j ↦ b j < 3 := fun h ↦ hi (hS.symm ▸ h)
      have hlt : ¬ b i < 3 := fun h ↦ hnmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega

/-- When $\{0, 1\}^d \subseteq A'$, the top block satisfies $|A_{[d]}| = 2^d$. -/
theorem blockA_univ_card {d : ℕ} {A' : Finset (Fin d → ℕ)}
    (hbool : ∀ u : Fin d → Fin 2, (fun i ↦ (u i).val) ∈ A') :
    (blockA A' Finset.univ).card = 2 ^ d := by
  classical
  have himg :
      blockA A' Finset.univ =
        Finset.univ.image fun u : Fin d → Fin 2 ↦ fun i ↦ (u i).val := by
    ext a
    simp only [mem_blockA, Finset.mem_univ, true_imp_iff, not_true_eq_false, false_implies,
      and_true, Finset.mem_image, true_and]
    constructor
    · rintro ⟨ha, hlt⟩
      exact ⟨fun i ↦ ⟨a i, hlt i⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨hbool u, fun i ↦ (u i).2⟩
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro u v huv
    ext i
    exact Fin.val_eq_of_eq (Fin.ext (congr_fun huv i))

/-- When $\{0, 1\}^d \subseteq A'$, the top sumset block satisfies $|B_{[d]}| = 3^d$. -/
theorem blockB_univ_card {d : ℕ} {A' : Finset (Fin d → ℕ)}
    (hbool : ∀ u : Fin d → Fin 2, (fun i ↦ (u i).val) ∈ A') :
    (blockB A' Finset.univ).card = 3 ^ d := by
  classical
  have himg :
      blockB A' Finset.univ =
        Finset.univ.image fun w : Fin d → Fin 3 ↦ fun i ↦ (w i).val := by
    ext b
    simp only [mem_blockB, Finset.mem_univ, true_imp_iff, not_true_eq_false, false_implies,
      and_true, Finset.mem_image, true_and]
    constructor
    · rintro ⟨hb, hlt⟩
      exact ⟨fun i ↦ ⟨b i, hlt i⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      refine ⟨?_, fun i ↦ (w i).2⟩
      let u : Fin d → Fin 2 := fun i ↦ if (w i).val = 0 then 0 else 1
      let v : Fin d → Fin 2 := fun i ↦ if (w i).val = 2 then 1 else 0
      refine Finset.mem_add.mpr ⟨_, hbool u, _, hbool v, ?_⟩
      ext i
      change (u i).val + (v i).val = (w i).val
      have hi := (w i).2
      have htri : (w i).val = 0 ∨ (w i).val = 1 ∨ (w i).val = 2 := by omega
      dsimp only [u, v]
      rcases htri with h0 | h1 | h2
      · rw [h0]; rfl
      · rw [h1]; rfl
      · rw [h2]; rfl
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro u v huv
    ext i
    exact Fin.val_eq_of_eq (Fin.ext (congr_fun huv i))

/-- Coordinatewise inclusion of `{0, 1}^S` into `{0, 1, 2}^S`. -/
def toGridS {d : ℕ} {S : Finset (Fin d)} (u : {i : Fin d // i ∈ S} → Fin 2) :
    {i : Fin d // i ∈ S} → Fin 3 :=
  fun i ↦ ⟨(u i).val, by omega⟩

/-- Definitional unfolding of `toGridS`. -/
theorem toGridS_def {d : ℕ} {S : Finset (Fin d)} :
    (toGridS (d := d) (S := S)) = fun u i ↦ ⟨(u i).val, by omega⟩ := by
  rfl

/-- Evaluation of `toGridS` at a coordinate. -/
@[simp]
theorem toGridS_apply {d : ℕ} {S : Finset (Fin d)} (u : {i : Fin d // i ∈ S} → Fin 2)
    (i : {i : Fin d // i ∈ S}) :
    (toGridS u i).val = (u i).val := by
  rfl

private lemma toGridS_add_apply {d : ℕ} {S : Finset (Fin d)}
    (u v : {i : Fin d // i ∈ S} → Fin 2) (i : {i : Fin d // i ∈ S}) :
    ((toGridS u + toGridS v) i).val = (u i).val + (v i).val := by
  change ((toGridS u i).val + (toGridS v i).val) % 3 = (u i).val + (v i).val
  simp only [toGridS_apply]
  have hu : (u i).val < 2 := (u i).2
  have hv : (v i).val < 2 := (v i).2
  omega

/-- Fiber $A_S(u) \subseteq \mathbb{Z}^{[d] \setminus S}$ consisting of the off-$S$ projections
of elements in $A_S$ whose $S$-coordinates match $u \in \{0, 1\}^S$. -/
def fiberA {d : ℕ} (A' : Finset (Fin d → ℕ)) (S : Finset (Fin d))
    (u : {i : Fin d // i ∈ S} → Fin 2) : Finset ({i : Fin d // i ∉ S} → ℤ) :=
  ((blockA A' S).filter fun a ↦ ∀ i : {i : Fin d // i ∈ S}, a i.1 = (u i).val).image
    fun a j ↦ (a j.1 : ℤ)

/-- Definitional unfolding of `fiberA`. -/
theorem fiberA_def {d : ℕ} (A' : Finset (Fin d → ℕ)) (S : Finset (Fin d))
    (u : {i : Fin d // i ∈ S} → Fin 2) :
    fiberA A' S u =
      ((blockA A' S).filter fun a ↦ ∀ i : {i : Fin d // i ∈ S}, a i.1 = (u i).val).image
        fun a j ↦ (a j.1 : ℤ) := by
  rfl

/-- Membership characterization for `fiberA`. -/
@[simp]
theorem mem_fiberA {d : ℕ} {A' : Finset (Fin d → ℕ)} {S : Finset (Fin d)}
    {u : {i : Fin d // i ∈ S} → Fin 2} {x : {i : Fin d // i ∉ S} → ℤ} :
    x ∈ fiberA A' S u ↔
      ∃ a ∈ blockA A' S, (∀ i : {i : Fin d // i ∈ S}, a i.1 = (u i).val) ∧
        (fun j : {i : Fin d // i ∉ S} ↦ (a j.1 : ℤ)) = x := by
  simp only [fiberA_def, Finset.mem_image, Finset.mem_filter, and_assoc]

/-- Fiber $B_S(w) \subseteq \mathbb{Z}^{[d] \setminus S}$ consisting of the off-$S$ projections
of elements in $B_S$ whose $S$-coordinates match $w \in \{0, 1, 2\}^S$. -/
def fiberB {d : ℕ} (A' : Finset (Fin d → ℕ)) (S : Finset (Fin d))
    (w : {i : Fin d // i ∈ S} → Fin 3) : Finset ({i : Fin d // i ∉ S} → ℤ) :=
  ((blockB A' S).filter fun b ↦ ∀ i : {i : Fin d // i ∈ S}, b i.1 = (w i).val).image
    fun b j ↦ (b j.1 : ℤ)

/-- Definitional unfolding of `fiberB`. -/
theorem fiberB_def {d : ℕ} (A' : Finset (Fin d → ℕ)) (S : Finset (Fin d))
    (w : {i : Fin d // i ∈ S} → Fin 3) :
    fiberB A' S w =
      ((blockB A' S).filter fun b ↦ ∀ i : {i : Fin d // i ∈ S}, b i.1 = (w i).val).image
        fun b j ↦ (b j.1 : ℤ) := by
  rfl

/-- Membership characterization for `fiberB`. -/
@[simp]
theorem mem_fiberB {d : ℕ} {A' : Finset (Fin d → ℕ)} {S : Finset (Fin d)}
    {w : {i : Fin d // i ∈ S} → Fin 3} {y : {i : Fin d // i ∉ S} → ℤ} :
    y ∈ fiberB A' S w ↔
      ∃ b ∈ blockB A' S, (∀ i : {i : Fin d // i ∈ S}, b i.1 = (w i).val) ∧
        (fun j : {i : Fin d // i ∉ S} ↦ (b j.1 : ℤ)) = y := by
  simp only [fiberB_def, Finset.mem_image, Finset.mem_filter, and_assoc]

/-- Partition identity $|A_S| = \sum_{u \in \{0, 1\}^S} |A_S(u)|$. -/
theorem card_blockA_eq_sum_fiberA {d : ℕ} (A' : Finset (Fin d → ℕ)) (S : Finset (Fin d)) :
    (blockA A' S).card = ∑ u : {i : Fin d // i ∈ S} → Fin 2, (fiberA A' S u).card := by
  classical
  let f : (Fin d → ℕ) → ({i : Fin d // i ∈ S} → Fin 2) :=
    fun a i ↦ if h : a i.1 < 2 then ⟨a i.1, h⟩ else 0
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) fun a _ ↦ Finset.mem_univ _]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hfilter :
      (blockA A' S).filter (fun a ↦ f a = u) =
        (blockA A' S).filter (fun a ↦ ∀ i : {i : Fin d // i ∈ S}, a i.1 = (u i).val) := by
    ext a
    simp only [Finset.mem_filter, mem_blockA]
    constructor
    · rintro ⟨⟨ha, hS⟩, hfa⟩
      refine ⟨⟨ha, hS⟩, fun i ↦ ?_⟩
      have hlt : a i.1 < 2 := (hS i.1).1 i.2
      have hfi : f a i = u i := congr_fun hfa i
      dsimp only [f] at hfi
      rw [dite_eq_left_of_eq_true (eq_true hlt)] at hfi
      exact congr_arg Fin.val hfi
    · rintro ⟨⟨ha, hS⟩, hau⟩
      refine ⟨⟨ha, hS⟩, ?_⟩
      ext i
      have hlt : a i.1 < 2 := (hS i.1).1 i.2
      dsimp only [f]
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      exact congr_arg Fin.val (Fin.ext (hau i))
  rw [hfilter, fiberA_def, Finset.card_image_of_injOn]
  intro a₁ ha₁ a₂ ha₂ heq
  rw [Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
  ext i
  by_cases hi : i ∈ S
  · exact (ha₁.2 ⟨i, hi⟩).trans (ha₂.2 ⟨i, hi⟩).symm
  · exact Int.ofNat.inj (congr_fun heq ⟨i, hi⟩)

/-- Partition identity $|B_S| = \sum_{w \in \{0, 1, 2\}^S} |B_S(w)|$. -/
theorem card_blockB_eq_sum_fiberB {d : ℕ} (A' : Finset (Fin d → ℕ)) (S : Finset (Fin d)) :
    (blockB A' S).card = ∑ w : {i : Fin d // i ∈ S} → Fin 3, (fiberB A' S w).card := by
  classical
  let f : (Fin d → ℕ) → ({i : Fin d // i ∈ S} → Fin 3) :=
    fun b i ↦ if h : b i.1 < 3 then ⟨b i.1, h⟩ else 0
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) fun b _ ↦ Finset.mem_univ _]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hfilter :
      (blockB A' S).filter (fun b ↦ f b = w) =
        (blockB A' S).filter (fun b ↦ ∀ i : {i : Fin d // i ∈ S}, b i.1 = (w i).val) := by
    ext b
    simp only [Finset.mem_filter, mem_blockB]
    constructor
    · rintro ⟨⟨hb, hS⟩, hfb⟩
      refine ⟨⟨hb, hS⟩, fun i ↦ ?_⟩
      have hlt : b i.1 < 3 := (hS i.1).1 i.2
      have hfi : f b i = w i := congr_fun hfb i
      dsimp only [f] at hfi
      rw [dite_eq_left_of_eq_true (eq_true hlt)] at hfi
      exact congr_arg Fin.val hfi
    · rintro ⟨⟨hb, hS⟩, hbw⟩
      refine ⟨⟨hb, hS⟩, ?_⟩
      ext i
      have hlt : b i.1 < 3 := (hS i.1).1 i.2
      dsimp only [f]
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      exact congr_arg Fin.val (Fin.ext (hbw i))
  rw [hfilter, fiberB_def, Finset.card_image_of_injOn]
  intro b₁ hb₁ b₂ hb₂ heq
  rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
  ext i
  by_cases hi : i ∈ S
  · exact (hb₁.2 ⟨i, hi⟩).trans (hb₂.2 ⟨i, hi⟩).symm
  · exact Int.ofNat.inj (congr_fun heq ⟨i, hi⟩)

private lemma nat_downset_add_mem {d : ℕ} {A' : Finset (Fin d → ℕ)}
    (hdown : ∀ u ∈ A', ∀ v : Fin d → ℕ, v ≤ u → v ∈ A')
    {a₁ a₂ b : Fin d → ℕ} (ha₁ : a₁ ∈ A') (ha₂ : a₂ ∈ A') (hble : b ≤ a₁ + a₂) :
    b ∈ A' + A' := by
  let c₁ : Fin d → ℕ := fun i ↦ min (b i) (a₁ i)
  let c₂ : Fin d → ℕ := fun i ↦ b i - c₁ i
  have hc₁ : c₁ ∈ A' := hdown a₁ ha₁ c₁ fun i ↦ min_le_right _ _
  have hc₂ : c₂ ∈ A' := hdown a₂ ha₂ c₂ fun i ↦ by
    have hbi : b i ≤ a₁ i + a₂ i := hble i
    change b i - min (b i) (a₁ i) ≤ a₂ i
    omega
  have hsum : c₁ + c₂ = b := by
    ext i
    change min (b i) (a₁ i) + (b i - min (b i) (a₁ i)) = b i
    have := min_le_left (b i) (a₁ i)
    omega
  rw [← hsum]
  exact Finset.add_mem_add hc₁ hc₂

/-- Fiber sumset inclusion: for a downward-closed set $A' \subseteq \mathbb{N}^d$ and any
$u, v \in \{0, 1\}^S$,
$A_S(u) + A_S(v) + \{-1, 0\}^{[d] \setminus S} \subseteq B_S(u + v)$. -/
theorem fiberSum_subset {d : ℕ} {A' : Finset (Fin d → ℕ)}
    (hdown : ∀ u ∈ A', ∀ v : Fin d → ℕ, v ≤ u → v ∈ A')
    (S : Finset (Fin d)) (u v : {i : Fin d // i ∈ S} → Fin 2) :
    fiberA A' S u + fiberA A' S v + Finset.negBoolCube {i : Fin d // i ∉ S} ⊆
      fiberB A' S (toGridS u + toGridS v) := by
  classical
  intro z hz
  obtain ⟨xy, hxy, e, he, rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hxy
  rw [mem_fiberA] at hx hy
  obtain ⟨a₁, ha₁_blk, ha₁_u, rfl⟩ := hx
  obtain ⟨a₂, ha₂_blk, ha₂_v, rfl⟩ := hy
  rw [Finset.mem_negBoolCube] at he
  rw [mem_blockA] at ha₁_blk ha₂_blk
  let b : Fin d → ℕ := fun i ↦
    if hi : i ∈ S then (u ⟨i, hi⟩).val + (v ⟨i, hi⟩).val
    else ((((a₁ i : ℤ) + (a₂ i : ℤ)) + e ⟨i, hi⟩)).toNat
  have hb_nonneg : ∀ j : {i : Fin d // i ∉ S},
      (3 : ℤ) ≤ (a₁ j.1 : ℤ) + (a₂ j.1 : ℤ) + e j := by
    intro j
    have h1 : 2 ≤ a₁ j.1 := (ha₁_blk.2 j.1).2 j.2
    have h2 : 2 ≤ a₂ j.1 := (ha₂_blk.2 j.1).2 j.2
    rcases he j with hej | hej <;> omega
  have hb_le : b ≤ a₁ + a₂ := by
    intro i
    change b i ≤ a₁ i + a₂ i
    by_cases hi : i ∈ S
    · have hu : a₁ i = (u ⟨i, hi⟩).val := ha₁_u ⟨i, hi⟩
      have hv : a₂ i = (v ⟨i, hi⟩).val := ha₂_v ⟨i, hi⟩
      have hbi : b i = (u ⟨i, hi⟩).val + (v ⟨i, hi⟩).val := by
        dsimp only [b]
        rw [dite_eq_left_of_eq_true (eq_true hi)]
      omega
    · have hle : e ⟨i, hi⟩ ≤ 0 := by rcases he ⟨i, hi⟩ with h | h <;> omega
      have hge3 : (3 : ℤ) ≤ (a₁ i : ℤ) + (a₂ i : ℤ) + e ⟨i, hi⟩ := hb_nonneg ⟨i, hi⟩
      have hbi : b i = (((a₁ i : ℤ) + (a₂ i : ℤ)) + e ⟨i, hi⟩).toNat := by
        dsimp only [b]
        rw [dite_eq_right_of_eq_false (eq_false hi)]
      omega
  have hb_add : b ∈ A' + A' := nat_downset_add_mem hdown ha₁_blk.1 ha₂_blk.1 hb_le
  have hb_blk : b ∈ blockB A' S := by
    refine mem_blockB.mpr ⟨hb_add, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩⟩
    · have hu : (u ⟨i, hi⟩).val < 2 := (u ⟨i, hi⟩).2
      have hv : (v ⟨i, hi⟩).val < 2 := (v ⟨i, hi⟩).2
      have hbi : b i = (u ⟨i, hi⟩).val + (v ⟨i, hi⟩).val := by
        dsimp only [b]
        rw [dite_eq_left_of_eq_true (eq_true hi)]
      omega
    · have hge3 : (3 : ℤ) ≤ (a₁ i : ℤ) + (a₂ i : ℤ) + e ⟨i, hi⟩ := hb_nonneg ⟨i, hi⟩
      have hbi : b i = (((a₁ i : ℤ) + (a₂ i : ℤ)) + e ⟨i, hi⟩).toNat := by
        dsimp only [b]
        rw [dite_eq_right_of_eq_false (eq_false hi)]
      omega
  refine mem_fiberB.mpr ⟨b, hb_blk, fun i ↦ ?_, ?_⟩
  · have hbi : b i.1 = (u i).val + (v i).val := by
      dsimp only [b]
      rw [dite_eq_left_of_eq_true (eq_true i.2)]
    rw [hbi, toGridS_add_apply]
  · ext j
    rcases j with ⟨j, hj⟩
    have hge3 : (3 : ℤ) ≤ (a₁ j : ℤ) + (a₂ j : ℤ) + e ⟨j, hj⟩ := hb_nonneg ⟨j, hj⟩
    have hbj : b j = (((a₁ j : ℤ) + (a₂ j : ℤ)) + e ⟨j, hj⟩).toNat := by
      dsimp only [b]
      rw [dite_eq_right_of_eq_false (eq_false hj)]
    simp only [Pi.add_apply]
    omega

/-- Shift inclusion for fibers: whenever $\{0, 1\}^d \subseteq A'$, for any
$u, v \in \{0, 1\}^S$ we have $A_S(v) + \{1\}^{[d] \setminus S} \subseteq B_S(u + v)$ (used
in particular when $A_S(u) = \emptyset$). -/
theorem fiberSum_shift_subset_right {d : ℕ} {A' : Finset (Fin d → ℕ)}
    (hbool : ∀ c : Fin d → Fin 2, (fun i ↦ (c i).val) ∈ A')
    (S : Finset (Fin d)) (u v : {i : Fin d // i ∈ S} → Fin 2) :
    (fiberA A' S v).image (· + fun _ ↦ (1 : ℤ)) ⊆
      fiberB A' S (toGridS u + toGridS v) := by
  classical
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  rw [mem_fiberA] at hy
  obtain ⟨a, ha_blk, ha_v, rfl⟩ := hy
  rw [mem_blockA] at ha_blk
  let c : Fin d → Fin 2 := fun i ↦ if hi : i ∈ S then u ⟨i, hi⟩ else 1
  let w : Fin d → ℕ := fun i ↦ (c i).val
  have hw_mem : w ∈ A' := hbool c
  have hbw_mem : a + w ∈ A' + A' := Finset.add_mem_add ha_blk.1 hw_mem
  have hbw_blk : a + w ∈ blockB A' S := by
    refine mem_blockB.mpr ⟨hbw_mem, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩⟩
    · have ha_lt : a i < 2 := (ha_blk.2 i).1 hi
      have hw_lt : w i < 2 := (c i).2
      change a i + w i < 3
      omega
    · have ha_ge : 2 ≤ a i := (ha_blk.2 i).2 hi
      have hw_eq : w i = 1 := by simp [w, c, hi]
      change 3 ≤ a i + w i
      omega
  refine mem_fiberB.mpr ⟨a + w, hbw_blk, fun i ↦ ?_, ?_⟩
  · have hw_eq : w i.1 = (u i).val := by simp [w, c, i.2]
    change a i.1 + w i.1 = ((toGridS u + toGridS v) i).val
    rw [ha_v i, hw_eq, toGridS_add_apply, Nat.add_comm]
  · ext j
    have hw_eq : w j.1 = 1 := by simp [w, c, j.2]
    simp [hw_eq]

/-- Symmetric form of `fiberSum_shift_subset_right`: whenever $\{0, 1\}^d \subseteq A'$, for any
$u, v \in \{0, 1\}^S$ we have $A_S(u) + \{1\}^{[d] \setminus S} \subseteq B_S(u + v)$ (used
in particular when $A_S(v) = \emptyset$). -/
theorem fiberSum_shift_subset_left {d : ℕ} {A' : Finset (Fin d → ℕ)}
    (hbool : ∀ c : Fin d → Fin 2, (fun i ↦ (c i).val) ∈ A')
    (S : Finset (Fin d)) (u v : {i : Fin d // i ∈ S} → Fin 2) :
    (fiberA A' S u).image (· + fun _ ↦ (1 : ℤ)) ⊆
      fiberB A' S (toGridS u + toGridS v) := by
  rw [add_comm (toGridS u) (toGridS v)]
  exact fiberSum_shift_subset_right hbool S v u

end BlockDecomposition

/-! ### Discrete Brunn--Minkowski and Reduction to Theorem 1.2 -/

section AnalyticReduction

/-- Discrete Brunn--Minkowski inequality: for $d \ge 1$ and non-empty
finite subsets $X, Y \subset \mathbb{Z}^d$,
$|X + Y + \{0, 1\}^d|^{1/d} \ge |X|^{1/d} + |Y|^{1/d}$. -/
theorem discrete_brunn_minkowski {d : ℕ} (hd : 1 ≤ d) {X Y : Finset (Fin d → ℤ)}
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    (X.card : ℝ) ^ ((d : ℝ)⁻¹) + (Y.card : ℝ) ^ ((d : ℝ)⁻¹) ≤
      ((X + Y + Finset.boolCube (Fin d)).card : ℝ) ^ ((d : ℝ)⁻¹) :=
  Finset.discrete_brunn_minkowski_fin hd hX hY

private lemma rpow_inv_le_of_card_le {n m r : ℕ} (hnm : n ≤ m) :
    (n : ℝ) ^ ((r : ℝ)⁻¹) ≤ (m : ℝ) ^ ((r : ℝ)⁻¹) :=
  Real.rpow_le_rpow (Nat.cast_nonneg n) (Nat.cast_le.mpr hnm) (by positivity)

/-- For any proper subset $S \subsetneq [d]$ (so $k := |S| < d$), setting
$x_u := |A_S(u)|^{1/(d-k)}$ and $y_w := |B_S(w)|^{1/(d-k)}$ yields a `ValidCubeSeq S.card x y`
whose $(d - k)$-th power sums recover $|A_S|$ and $|B_S|$. -/
theorem validCubeSeq_of_block {d : ℕ} {A' : Finset (Fin d → ℕ)}
    (hdown : ∀ u ∈ A', ∀ v : Fin d → ℕ, v ≤ u → v ∈ A')
    (hbool : ∀ c : Fin d → Fin 2, (fun i ↦ (c i).val) ∈ A')
    {S : Finset (Fin d)} (hS : S ≠ Finset.univ) :
    ∃ (x : (Fin S.card → Fin 2) → ℝ) (y : (Fin S.card → Fin 3) → ℝ),
      ValidCubeSeq S.card x y ∧
      (∑ u : Fin S.card → Fin 2, (x u) ^ (d - S.card) = ((blockA A' S).card : ℝ)) ∧
      (∑ w : Fin S.card → Fin 3, (y w) ^ (d - S.card) = ((blockB A' S).card : ℝ)) := by
  classical
  have hS_ssub : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hS
  have hk_lt : S.card < d := by simpa using Finset.card_lt_card hS_ssub
  have hr_ne : d - S.card ≠ 0 := Nat.sub_ne_zero_of_lt hk_lt
  have hne_compl : Nonempty {i : Fin d // i ∉ S} := by
    by_contra hnot
    rw [not_nonempty_iff] at hnot
    apply hS
    ext i
    simp only [Finset.mem_univ, iff_true]
    by_contra hi
    exact hnot.false ⟨i, hi⟩
  have hcard_compl : Fintype.card {i : Fin d // i ∉ S} = d - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  let e : Fin S.card ≃ {i : Fin d // i ∈ S} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let x : (Fin S.card → Fin 2) → ℝ := fun u ↦
    ((fiberA A' S (u ∘ e.symm)).card : ℝ) ^ (((d - S.card : ℕ) : ℝ)⁻¹)
  let y : (Fin S.card → Fin 3) → ℝ := fun w ↦
    ((fiberB A' S (w ∘ e.symm)).card : ℝ) ^ (((d - S.card : ℕ) : ℝ)⁻¹)
  have hgrid : ∀ u v : Fin S.card → Fin 2,
      toGridS (u ∘ e.symm) + toGridS (v ∘ e.symm) = (toGrid u + toGrid v) ∘ e.symm := by
    intro u v
    ext i
    change ((toGridS (u ∘ e.symm) + toGridS (v ∘ e.symm)) i).val =
      ((toGrid u + toGrid v) (e.symm i)).val
    rw [toGridS_add_apply]
    change (u (e.symm i)).val + (v (e.symm i)).val =
      ((toGrid u (e.symm i)).val + (toGrid v (e.symm i)).val) % 3
    have hu : (u (e.symm i)).val < 2 := (u (e.symm i)).2
    have hv : (v (e.symm i)).val < 2 := (v (e.symm i)).2
    simp only [toGrid_apply]
    omega
  refine ⟨x, y, ?_, ?_, ?_⟩
  · refine ⟨fun u ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _,
      fun w ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_, ?_⟩
    · intro u v
      by_cases hXu : (fiberA A' S (u ∘ e.symm)).Nonempty
      · by_cases hXv : (fiberA A' S (v ∘ e.symm)).Nonempty
        · have hBM := Finset.card_add_add_negBoolCube_rpow_ge hXu hXv
          rw [hcard_compl] at hBM
          have hsub := fiberSum_subset hdown S (u ∘ e.symm) (v ∘ e.symm)
          rw [hgrid u v] at hsub
          exact hBM.trans (rpow_inv_le_of_card_le (Finset.card_le_card hsub))
        · rw [Finset.not_nonempty_iff_eq_empty] at hXv
          have hxv0 : x v = 0 := by
            simp only [x, hXv, Finset.card_empty, Nat.cast_zero]
            exact Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hr_ne))
          have hsub := fiberSum_shift_subset_left hbool S (u ∘ e.symm) (v ∘ e.symm)
          rw [hgrid u v] at hsub
          have hinj : Function.Injective (fun z : {i : Fin d // i ∉ S} → ℤ ↦ z + fun _ ↦ 1) :=
            add_left_injective _
          have hle : (fiberA A' S (u ∘ e.symm)).card ≤
              (fiberB A' S ((toGrid u + toGrid v) ∘ e.symm)).card := by
            calc (fiberA A' S (u ∘ e.symm)).card
                = ((fiberA A' S (u ∘ e.symm)).image (· + fun _ ↦ (1 : ℤ))).card :=
                  (Finset.card_image_of_injective _ hinj).symm
              _ ≤ (fiberB A' S ((toGrid u + toGrid v) ∘ e.symm)).card :=
                  Finset.card_le_card hsub
          rw [hxv0, add_zero]
          exact rpow_inv_le_of_card_le hle
      · rw [Finset.not_nonempty_iff_eq_empty] at hXu
        have hxu0 : x u = 0 := by
          simp only [x, hXu, Finset.card_empty, Nat.cast_zero]
          exact Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hr_ne))
        have hsub := fiberSum_shift_subset_right hbool S (u ∘ e.symm) (v ∘ e.symm)
        rw [hgrid u v] at hsub
        have hinj : Function.Injective (fun z : {i : Fin d // i ∉ S} → ℤ ↦ z + fun _ ↦ 1) :=
          add_left_injective _
        have hle : (fiberA A' S (v ∘ e.symm)).card ≤
            (fiberB A' S ((toGrid u + toGrid v) ∘ e.symm)).card := by
          calc (fiberA A' S (v ∘ e.symm)).card
              = ((fiberA A' S (v ∘ e.symm)).image (· + fun _ ↦ (1 : ℤ))).card :=
                (Finset.card_image_of_injective _ hinj).symm
            _ ≤ (fiberB A' S ((toGrid u + toGrid v) ∘ e.symm)).card :=
                Finset.card_le_card hsub
        rw [hxu0, zero_add]
        exact rpow_inv_le_of_card_le hle
    · intro u v huv
      refine rpow_inv_le_of_card_le (Finset.card_le_card fun z hz ↦ ?_)
      rw [mem_fiberA] at hz ⊢
      obtain ⟨a, ha_blk, ha_v, rfl⟩ := hz
      rw [mem_blockA] at ha_blk
      let a' : Fin d → ℕ := fun i ↦ if hi : i ∈ S then (u (e.symm ⟨i, hi⟩)).val else a i
      have ha'le : a' ≤ a := by
        intro i
        by_cases hi : i ∈ S
        · have h1 := huv (e.symm ⟨i, hi⟩)
          have h2 : (u (e.symm ⟨i, hi⟩)).val ≤ (v (e.symm ⟨i, hi⟩)).val := Fin.le_def.mp h1
          have h3 : a i = (v (e.symm ⟨i, hi⟩)).val := ha_v ⟨i, hi⟩
          have hai : a' i = (u (e.symm ⟨i, hi⟩)).val := by
            dsimp only [a']
            rw [dite_eq_left_of_eq_true (eq_true hi)]
          change a' i ≤ a i
          rw [hai, h3]
          exact h2
        · have hai : a' i = a i := by
            dsimp only [a']
            rw [dite_eq_right_of_eq_false (eq_false hi)]
          change a' i ≤ a i
          rw [hai]
      have ha'_mem : a' ∈ A' := hdown a ha_blk.1 a' ha'le
      have ha'_blk : a' ∈ blockA A' S := by
        refine mem_blockA.mpr ⟨ha'_mem, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩⟩
        · have hai : a' i = (u (e.symm ⟨i, hi⟩)).val := by
            dsimp only [a']
            rw [dite_eq_left_of_eq_true (eq_true hi)]
          rw [hai]
          exact (u (e.symm ⟨i, hi⟩)).2
        · have hai : a' i = a i := by
            dsimp only [a']
            rw [dite_eq_right_of_eq_false (eq_false hi)]
          rw [hai]
          exact (ha_blk.2 i).2 hi
      refine ⟨a', ha'_blk, fun i ↦ ?_, ?_⟩
      · rcases i with ⟨i, hi⟩
        dsimp only [a']
        exact dite_eq_left_of_eq_true (eq_true hi)
      · ext j
        rcases j with ⟨j, hj⟩
        have haj : a' j = a j := by
          dsimp only [a']
          rw [dite_eq_right_of_eq_false (eq_false hj)]
        rw [haj]
  · have hpow : ∀ u : Fin S.card → Fin 2,
        (x u) ^ (d - S.card) = ((fiberA A' S (u ∘ e.symm)).card : ℝ) := fun u ↦
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hr_ne
    simp_rw [hpow]
    let eqv : (Fin S.card → Fin 2) ≃ ({i : Fin d // i ∈ S} → Fin 2) :=
      Equiv.piCongrLeft' (fun _ ↦ Fin 2) e
    have heqv_sum :
        (∑ u : Fin S.card → Fin 2, ((fiberA A' S (u ∘ e.symm)).card : ℝ)) =
          ∑ u' : {i : Fin d // i ∈ S} → Fin 2, ((fiberA A' S u').card : ℝ) :=
      Equiv.sum_comp eqv (fun u' ↦ ((fiberA A' S u').card : ℝ))
    rw [heqv_sum, ← Nat.cast_sum, ← card_blockA_eq_sum_fiberA]
  · have hpow : ∀ w : Fin S.card → Fin 3,
        (y w) ^ (d - S.card) = ((fiberB A' S (w ∘ e.symm)).card : ℝ) := fun w ↦
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hr_ne
    simp_rw [hpow]
    let eqv : (Fin S.card → Fin 3) ≃ ({i : Fin d // i ∈ S} → Fin 3) :=
      Equiv.piCongrLeft' (fun _ ↦ Fin 3) e
    have heqv_sum :
        (∑ w : Fin S.card → Fin 3, ((fiberB A' S (w ∘ e.symm)).card : ℝ)) =
          ∑ w' : {i : Fin d // i ∈ S} → Fin 3, ((fiberB A' S w').card : ℝ) :=
      Equiv.sum_comp eqv (fun w' ↦ ((fiberB A' S w').card : ℝ))
    rw [heqv_sum, ← Nat.cast_sum, ← card_blockB_eq_sum_fiberB]

/-- Conditional reduction from the hypercube analytic inequality to the parallelepiped sumset
lower bound: assuming the analytic inequality holds for `d` and all `0 ≤ k < d`, any finite set
$A$ containing a non-degenerate $d$-parallelepiped ($d \ge 1$) satisfies
$|A + A| \ge C_d (|A| - 2^d) + 3^d$. -/
theorem card_add_self_ge_of_analytic
    {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {A : Finset E} {d : ℕ} (hd : 1 ≤ d) (hP : ContainsParallelepiped A d)
    (hAnalytic : ∀ (k : ℕ), k < d →
      ∀ (x : (Fin k → Fin 2) → ℝ) (y : (Fin k → Fin 3) → ℝ),
        ValidCubeSeq k x y →
        expFreimanConst d * ∑ u : Fin k → Fin 2, (x u) ^ (d - k) ≤
          ∑ w : Fin k → Fin 3, (y w) ^ (d - k)) :
    expFreimanConst d * ((A.card : ℝ) - 2 ^ d) + 3 ^ d ≤ ((A + A).card : ℝ) := by
  obtain ⟨A', hA'_card, hA'_add, hA'_down, hA'_bool⟩ := downSet_reduction_nat hd hP
  have hblock_le : ∀ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)),
      expFreimanConst d * ((blockA A' S).card : ℝ) ≤ ((blockB A' S).card : ℝ) := by
    intro S hS
    have hSne : S ≠ Finset.univ := (Finset.mem_erase.mp hS).1
    have hSkd : S.card < d := by
      simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSne)
    obtain ⟨x, y, hValid, hsumA, hsumB⟩ := validCubeSeq_of_block hA'_down hA'_bool hSne
    have hineq := hAnalytic S.card hSkd x y hValid
    rwa [hsumA, hsumB] at hineq
  have hsumA_split :
      (∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)), ((blockA A' S).card : ℝ)) =
        (A.card : ℝ) - 2 ^ d := by
    have hpart := congr_arg (Nat.cast (R := ℝ)) (sum_card_blockA A')
    rw [Nat.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin d))),
      blockA_univ_card hA'_bool, hA'_card] at hpart
    push_cast at hpart
    linarith
  have hsumB_split :
      (∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)), ((blockB A' S).card : ℝ)) + 3 ^ d =
        ((A' + A').card : ℝ) := by
    have hpart := congr_arg (Nat.cast (R := ℝ)) (sum_card_blockB A')
    rw [Nat.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin d))),
      blockB_univ_card hA'_bool] at hpart
    push_cast at hpart
    linarith
  calc
    expFreimanConst d * ((A.card : ℝ) - 2 ^ d) + 3 ^ d
        = expFreimanConst d *
            (∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)), ((blockA A' S).card : ℝ)) +
            3 ^ d := by
          rw [hsumA_split]
    _ = (∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)),
            expFreimanConst d * ((blockA A' S).card : ℝ)) + 3 ^ d := by
          rw [Finset.mul_sum]
    _ ≤ (∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)),
            ((blockB A' S).card : ℝ)) + 3 ^ d := by
          gcongr with S hS
          exact hblock_le S hS
    _ = ((A' + A').card : ℝ) := hsumB_split
    _ ≤ ((A + A).card : ℝ) := Nat.cast_le.mpr hA'_add

end AnalyticReduction

end Papers.arxiv_2512_14403
