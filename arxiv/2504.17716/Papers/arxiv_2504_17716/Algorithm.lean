module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bertram, "Online Metric TSP",
   arXiv:2504.17716, https://arxiv.org/abs/2504.17716. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2504_17716.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_17716.BlockPartition
import Papers.arxiv_2504_17716.FillMostBlocks
import Papers.arxiv_2504_17716.FillMostBlocksCore

/-!
# `Recursively-Fill-Most-Blocks` and Main Upper-Bound Theorems

Formalizes the complete deterministic $O(\sqrt{n})$-competitive online metric TSP algorithm
`Recursively-Fill-Most-Blocks` from Christian Bertram, *Online Metric TSP*
(`arXiv:2504.17716`, Section 3 & Section 1.1, `main.tex:108-117, 353-389`).

## Main definitions

- `rfmbPlace`: recursive cell-placement function on prefix distance matrices (`main.tex:360-368`).
- `recursivelyFillMostBlocksAlg`: `OnlineMetricTSPAlg n` packaging `Recursively-Fill-Most-Blocks`.

## Main results

- `recursivelyFillMostBlocks_cost_tight`: sharp cost bound
  $c(A) \le 15(2 + \sqrt{2})\sqrt{n}\,\mathrm{OPT}(X)$ (`main.tex:377-385`).
- `recursivelyFillMostBlocks_cost`: Theorem `full-alg`, $c(A) \le 52\sqrt{n}\,\mathrm{OPT}(X)$
  (`main.tex:371-375`).
- `recursivelyFillMostBlocks_competitiveRatio` & `exists_det_sqrt_competitive_alg`:
  Theorem `sqrt-n-alg` (`main.tex:108-110`).
- `exists_det_sqrt_competitive_alg_euclidean`: Corollary `sqrt-n-alg-euclidean` in
  `EuclideanSpace ℝ (Fin d)` (`main.tex:115-117`).
-/

public section

namespace Papers.arxiv_2504_17716

/-! ### Recursive Algorithm Definition (`main.tex:360-368`) -/

/-- Empty cells of `Fin n` remaining after running `Fill-Most-Blocks` on the first `⌈n/2⌉`
points with distance matrix `Dpref`. -/
private noncomputable def fmbEmptyCells (n : ℕ) (hn : 0 < n)
    (Dpref : Fin (halfCeil n) → Fin (halfCeil n) → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ ((fmbRun n hn (halfCeil n) Dpref).arr j).isNone

/-- Prefix submatrix of the first `⌈n/2⌉` points extracted from a prefix matrix of size `k + 1`
with `⌈n/2⌉ ≤ k`. -/
private def extractFirstHalf {n : ℕ} {k : Fin n} (hk : halfCeil n ≤ k.1)
    (D : Fin (k.1 + 1) → Fin (k.1 + 1) → ℝ) :
    Fin (halfCeil n) → Fin (halfCeil n) → ℝ :=
  fun i j ↦ D ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_succ_of_le hk)⟩
              ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_succ_of_le hk)⟩

/-- Suffix submatrix of points `⌈n/2⌉, ..., k` extracted from a prefix matrix of size `k + 1`
with `⌈n/2⌉ ≤ k`. -/
private def extractSuffixPrefix {n : ℕ} {k : Fin n} (hk : halfCeil n ≤ k.1)
    (D : Fin (k.1 + 1) → Fin (k.1 + 1) → ℝ) :
    Fin ((k.1 - halfCeil n) + 1) → Fin ((k.1 - halfCeil n) + 1) → ℝ :=
  fun i j ↦
    D ⟨halfCeil n + i.1, by omega⟩ ⟨halfCeil n + j.1, by omega⟩

/-- Index bound for the second half of `Fin (m + 1)`: `⌈(m+1)/2⌉ ≤ k → k - ⌈(m+1)/2⌉ < (m+1)/2`. -/
private theorem sub_halfCeil_lt {m : ℕ} (k : Fin (m + 1)) (hk : halfCeil (m + 1) ≤ k.1) :
    k.1 - halfCeil (m + 1) < (m + 1) / 2 := by
  have := halfCeil_add_div_two (m + 1); omega

/-- Cell chosen by `Recursively-Fill-Most-Blocks` (`main.tex:360-368`) at step `k : Fin n` given
the prefix pairwise distance matrix `D : Fin (k.1 + 1) → Fin (k.1 + 1) → ℝ`. -/
noncomputable def rfmbPlace :
    (n : ℕ) → (k : Fin n) → (Fin (k.1 + 1) → Fin (k.1 + 1) → ℝ) → Fin n
  | 0, k, _ => k.elim0
  | n + 1, k, D =>
    let hn : 0 < n + 1 := Nat.succ_pos n
    if hk : k.1 < halfCeil (n + 1) then
      fmbPlaceCell (n + 1) hn ⟨k.1, hk⟩ D
    else
      let hk_ge : halfCeil (n + 1) ≤ k.1 := Nat.le_of_not_lt hk
      let E := fmbEmptyCells (n + 1) hn (extractFirstHalf hk_ge D)
      let k' : Fin ((n + 1) / 2) := ⟨k.1 - halfCeil (n + 1), sub_halfCeil_lt k hk_ge⟩
      let r : Fin ((n + 1) / 2) := rfmbPlace ((n + 1) / 2) k' (extractSuffixPrefix hk_ge D)
      if hr : r.1 < E.card then
        E.orderEmbOfFin rfl ⟨r.1, hr⟩
      else ⟨0, hn⟩
termination_by n => n
decreasing_by
  omega

/-- Evaluation of `rfmbPlace` in the first half (`k < ⌈(n+1)/2⌉`). -/
private theorem rfmbPlace_of_lt {m : ℕ} (k : Fin (m + 1))
    (D : Fin (k.1 + 1) → Fin (k.1 + 1) → ℝ) (hk : k.1 < halfCeil (m + 1)) :
    rfmbPlace (m + 1) k D = fmbPlaceCell (m + 1) (Nat.succ_pos m) ⟨k.1, hk⟩ D := by
  rw [rfmbPlace]
  simp only [hk, ↓reduceDIte]

/-- Evaluation of `rfmbPlace` in the second half (`⌈(n+1)/2⌉ ≤ k`). -/
private theorem rfmbPlace_of_ge {m : ℕ} (k : Fin (m + 1))
    (D : Fin (k.1 + 1) → Fin (k.1 + 1) → ℝ) (hk : halfCeil (m + 1) ≤ k.1) :
    let E := fmbEmptyCells (m + 1) (Nat.succ_pos m) (extractFirstHalf hk D)
    let k' : Fin ((m + 1) / 2) := ⟨k.1 - halfCeil (m + 1), sub_halfCeil_lt k hk⟩
    let r : Fin ((m + 1) / 2) := rfmbPlace ((m + 1) / 2) k' (extractSuffixPrefix hk D)
    rfmbPlace (m + 1) k D =
      if hr : r.1 < E.card then E.orderEmbOfFin rfl ⟨r.1, hr⟩ else ⟨0, Nat.succ_pos m⟩ := by
  rw [rfmbPlace]
  simp only [Nat.not_lt.mpr hk, ↓reduceDIte]

/-- `E.orderEmbOfFin rfl ⟨r.1, ...⟩` equals `E.orderEmbOfFin hE r`. -/
private theorem orderEmbOfFin_cast {α : Type*} [LinearOrder α] (E : Finset α)
    {d : ℕ} (hE : E.card = d) (r : Fin d) :
    E.orderEmbOfFin rfl ⟨r.1, hE.symm ▸ r.2⟩ = E.orderEmbOfFin hE r := by
  subst hE
  rfl

/-- Number of empty cells left by `Fill-Most-Blocks` on any pseudometric matrix of size `⌈n/2⌉`
is `n / 2`. -/
private theorem card_fmbEmptyCells {n : ℕ} (hn : 0 < n)
    (Dpref : Fin (halfCeil n) → Fin (halfCeil n) → ℝ) (hD : IsPseudoMetricMatrix Dpref) :
    (fmbEmptyCells n hn Dpref).card = n / 2 := by
  classical
  obtain ⟨Q, _, x, hx⟩ := exists_metricSpace_of_isPseudoMetricMatrix Dpref hD
  have hmat : distMatrix x = Dpref := funext fun i ↦ funext fun j ↦ hx i j
  subst hmat
  have hinv := fmbRun_inv hn x (halfCeil n) le_rfl le_rfl
  have hiff : ∀ j : Fin n,
      ((fmbRun n hn (halfCeil n) (distMatrix x)).arr j).isNone ↔
        ¬(fillMostBlocksArray n x j).isSome := by
    intro j
    rw [fillMostBlocksArray_of_pos hn x j]
    cases h : (fmbRun n hn (halfCeil n) (distMatrix x)).arr j with
    | none => simp
    | some idx =>
      have hlt : idx < halfCeil n := hinv.arr_lt j idx h
      simp [hlt]
  have hset : fmbEmptyCells n hn (distMatrix x) =
      Finset.univ.filter (fun j : Fin n ↦ ¬(fillMostBlocksArray n x j).isSome) := by
    ext j; simp only [fmbEmptyCells, Finset.mem_filter, Finset.mem_univ, true_and, hiff j]
  have hpart := occupiedCount_add_empty_eq (fillMostBlocksArray n x)
  rw [fillMostBlocksArray_occupiedCount n x] at hpart
  have hempty_eq : (fmbEmptyCells n hn (distMatrix x)).card =
      (Finset.univ.filter (fun j : Fin n ↦ (fillMostBlocksArray n x j).isNone)).card := by
    rw [hset]
    congr 1; ext j
    cases fillMostBlocksArray n x j <;> simp
  rw [hempty_eq]
  have := halfCeil_add_div_two n
  omega

/-- `rfmbPlace` places all `n` points injectively on every valid pseudometric matrix. -/
theorem rfmbPlace_injective (n : ℕ) (D : Fin n → Fin n → ℝ) (hD : IsPseudoMetricMatrix D) :
    Function.Injective (fun k : Fin n ↦ rfmbPlace n k (prefixDistMatrix D k)) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => intro k; exact k.elim0
    | succ m =>
      let hn : 0 < m + 1 := Nat.succ_pos m
      let h1 : ℕ := halfCeil (m + 1)
      have hh1_le : h1 ≤ m + 1 := halfCeil_le (m + 1)
      have hh1_add : h1 + (m + 1) / 2 = m + 1 := halfCeil_add_div_two (m + 1)
      let Dpref : Fin h1 → Fin h1 → ℝ :=
        fun i j ↦ D ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
      have hDpref : IsPseudoMetricMatrix Dpref :=
        ⟨fun _ ↦ hD.1 _, fun _ _ ↦ hD.2.1 _ _, fun _ _ _ ↦ hD.2.2 _ _ _⟩
      let Dsuf : Fin ((m + 1) / 2) → Fin ((m + 1) / 2) → ℝ :=
        fun i j ↦ D ⟨h1 + i.1, by omega⟩ ⟨h1 + j.1, by omega⟩
      have hDsuf : IsPseudoMetricMatrix Dsuf :=
        ⟨fun _ ↦ hD.1 _, fun _ _ ↦ hD.2.1 _ _, fun _ _ _ ↦ hD.2.2 _ _ _⟩
      let E := fmbEmptyCells (m + 1) hn Dpref
      have hE_card : E.card = (m + 1) / 2 := card_fmbEmptyCells hn Dpref hDpref
      have hlt_half : (m + 1) / 2 < m + 1 := by omega
      have hih := ih ((m + 1) / 2) hlt_half Dsuf hDsuf
      have hpref_sub : ∀ (k : Fin (m + 1)) (hk : k.1 < h1),
          prefixDistMatrix D k = prefixDistMatrix Dpref ⟨k.1, hk⟩ := by
        intro k hk; funext i j; rfl
      have hextract_pref : ∀ (k : Fin (m + 1)) (hk : h1 ≤ k.1),
          extractFirstHalf hk (prefixDistMatrix D k) = Dpref := by
        intro k hk; funext i j; rfl
      have hextract_suf : ∀ (k : Fin (m + 1)) (hk : halfCeil (m + 1) ≤ k.1),
          extractSuffixPrefix hk (prefixDistMatrix D k) =
            prefixDistMatrix Dsuf ⟨k.1 - halfCeil (m + 1), sub_halfCeil_lt k hk⟩ := by
        intro k hk; funext i j; rfl
      have hpref_some : ∀ (k : Fin (m + 1)) (hk : k.1 < h1),
          ((fmbRun (m + 1) hn h1 Dpref).arr
            (rfmbPlace (m + 1) k (prefixDistMatrix D k))).isSome := by
        intro k hk
        obtain ⟨Q, _, y, hy⟩ := exists_metricSpace_of_isPseudoMetricMatrix Dpref hDpref
        have hmat : distMatrix y = Dpref := funext fun i ↦ funext fun j ↦ hy i j
        rw [rfmbPlace_of_lt k _ hk, hpref_sub k hk, ← hmat, fmbRun_arr_at_placeCell hn y ⟨k.1, hk⟩]
        rfl
      have hsuf_eq : ∀ (k : Fin (m + 1)) (hk : halfCeil (m + 1) ≤ k.1),
          rfmbPlace (m + 1) k (prefixDistMatrix D k) =
            E.orderEmbOfFin hE_card
              (rfmbPlace ((m + 1) / 2) ⟨k.1 - halfCeil (m + 1), sub_halfCeil_lt k hk⟩
                (prefixDistMatrix Dsuf ⟨k.1 - halfCeil (m + 1), sub_halfCeil_lt k hk⟩)) := by
        intro k hk
        rw [rfmbPlace_of_ge k _ hk]
        simp only [hextract_pref k hk, hextract_suf k hk]
        have hr_lt : (rfmbPlace ((m + 1) / 2)
            ⟨k.1 - halfCeil (m + 1), sub_halfCeil_lt k hk⟩
            (prefixDistMatrix Dsuf
              ⟨k.1 - halfCeil (m + 1), sub_halfCeil_lt k hk⟩)).1 <
              (fmbEmptyCells (m + 1) (Nat.succ_pos m) Dpref).card := by
          change _ < E.card
          rw [hE_card]; exact Fin.isLt _
        simp only [hr_lt, ↓reduceDIte]
        exact orderEmbOfFin_cast E hE_card _
      have hsuf_none : ∀ (k : Fin (m + 1)) (hk : h1 ≤ k.1),
          ((fmbRun (m + 1) hn h1 Dpref).arr
            (rfmbPlace (m + 1) k (prefixDistMatrix D k))).isNone := by
        intro k hk
        rw [hsuf_eq k hk]
        have hmem := Finset.orderEmbOfFin_mem E hE_card
          (rfmbPlace ((m + 1) / 2) ⟨k.1 - h1, sub_halfCeil_lt k hk⟩
            (prefixDistMatrix Dsuf ⟨k.1 - h1, sub_halfCeil_lt k hk⟩))
        exact (Finset.mem_filter.mp hmem).2
      intro k₁ k₂ heq
      dsimp only at heq
      by_cases hk₁ : k₁.1 < h1 <;> by_cases hk₂ : k₂.1 < h1
      · rw [rfmbPlace_of_lt k₁ _ hk₁, rfmbPlace_of_lt k₂ _ hk₂,
            hpref_sub k₁ hk₁, hpref_sub k₂ hk₂] at heq
        have hinj := fillMostBlocks_claim_unassigned_block hn Dpref hDpref heq
        exact Fin.ext (congrArg (fun i : Fin h1 ↦ i.1) hinj)
      · have h1s := hpref_some k₁ hk₁
        have h2n := hsuf_none k₂ (Nat.le_of_not_lt hk₂)
        rw [heq] at h1s
        cases h : (fmbRun (m + 1) hn h1 Dpref).arr
            (rfmbPlace (m + 1) k₂ (prefixDistMatrix D k₂)) <;>
          simp [h] at h1s h2n
      · have h1n := hsuf_none k₁ (Nat.le_of_not_lt hk₁)
        have h2s := hpref_some k₂ hk₂
        rw [heq] at h1n
        cases h : (fmbRun (m + 1) hn h1 Dpref).arr
            (rfmbPlace (m + 1) k₂ (prefixDistMatrix D k₂)) <;>
          simp [h] at h1n h2s
      · have hk₁_ge : h1 ≤ k₁.1 := Nat.le_of_not_lt hk₁
        have hk₂_ge : h1 ≤ k₂.1 := Nat.le_of_not_lt hk₂
        rw [hsuf_eq k₁ hk₁_ge, hsuf_eq k₂ hk₂_ge] at heq
        have hr_eq := (E.orderEmbOfFin hE_card).injective heq
        have hk'_eq := hih hr_eq
        have hval := congrArg Fin.val hk'_eq
        dsimp only at hval
        exact Fin.ext (by omega)

/-- The complete deterministic online metric TSP algorithm `Recursively-Fill-Most-Blocks`
(`main.tex:360-368`). -/
noncomputable def recursivelyFillMostBlocksAlg (n : ℕ) : OnlineMetricTSPAlg n where
  place := rfmbPlace n
  injective := rfmbPlace_injective n

/-! ### Cost Analysis: Theorem `full-alg`, Theorem `sqrt-n-alg`, Corollary `sqrt-n-alg-euclidean` -/

/-- Monotonicity of `optSeq` under taking any sub-stream of `x : Fin n → M`. -/
private theorem optSeq_comp_le {M : Type*} [MetricSpace M] {n m : ℕ}
    (x : Fin n → M) (f : Fin m → Fin n) :
    optSeq (x ∘ f) ≤ optSeq x := by
  classical
  rw [optSeq_eq_optSet_image, optSeq_eq_optSet_image]
  refine optSet_mono fun y hy ↦ ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image_of_mem x (Finset.mem_univ (f i))

/-- Algebraic identity in the inductive step of Theorem `full-alg` (`main.tex:384`):
$11 + \frac{15(2 + \sqrt{2})}{\sqrt{2}} + 4 = 15(2 + \sqrt{2})$. -/
private theorem rfmb_recurrence_const :
    (11 : ℝ) + 15 * (2 + Real.sqrt 2) / Real.sqrt 2 + 4 = 15 * (2 + Real.sqrt 2) := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]
  nlinarith [hsq]

/-- Sharp numerical bound $15(2 + \sqrt{2}) \le 52$ (`main.tex:374, 377`). -/
private theorem fifteen_mul_two_add_sqrt_two_le :
    15 * (2 + Real.sqrt 2) ≤ 52 := by
  have hsqrt : Real.sqrt 2 ≤ 22 / 15 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith

/-- Sharp cost bound in the proof of Theorem `full-alg` (`main.tex:377-385`):
for every metric space `(M, d)` and every length-$n$ stream `x : Fin n → M`,
`Recursively-Fill-Most-Blocks` achieves cost at most $15(2 + \sqrt{2})\sqrt{n}\,\mathrm{OPT}(X)$. -/
theorem recursivelyFillMostBlocks_cost_tight {M : Type*} [MetricSpace M] (n : ℕ)
    (x : Fin n → M) :
    (recursivelyFillMostBlocksAlg n).algCost x ≤
      15 * (2 + Real.sqrt 2) * Real.sqrt n * optSeq x := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [OnlineMetricTSPAlg.algCost_eq_arrayCost, arrayCost_zero]
      simp
    | succ m =>
      let hn : 0 < m + 1 := Nat.succ_pos m
      let h1 : ℕ := halfCeil (m + 1)
      have hh1_le : h1 ≤ m + 1 := halfCeil_le (m + 1)
      have hh1_add : h1 + (m + 1) / 2 = m + 1 := halfCeil_add_div_two (m + 1)
      let xPref : Fin h1 → M := fun i ↦ x ⟨i.1, by omega⟩
      let xSuf : Fin ((m + 1) / 2) → M :=
        fun i ↦ x ⟨h1 + i.1, by omega⟩
      let A : Fin (m + 1) → M := (recursivelyFillMostBlocksAlg (m + 1)).finalArray x
      let A' : Fin (m + 1) → Option M := fillMostBlocksArray (m + 1) xPref
      let A_empty : Fin ((m + 1) / 2) → M :=
        (recursivelyFillMostBlocksAlg ((m + 1) / 2)).finalArray xSuf
      let E : Finset (Fin (m + 1)) := fmbEmptyCells (m + 1) hn (distMatrix xPref)
      have hE_card : E.card = (m + 1) / 2 :=
        card_fmbEmptyCells hn (distMatrix xPref) (isPseudoMetricMatrix_distMatrix xPref)
      let e : Fin ((m + 1) / 2) ↪o Fin (m + 1) := E.orderEmbOfFin hE_card
      have hinv := fmbRun_inv hn xPref h1 le_rfl le_rfl
      -- Characterization of `E` as the empty cells of `A'`
      have hA'_none_iff : ∀ j : Fin (m + 1), (A' j).isNone ↔ j ∈ E := by
        intro j
        change (fillMostBlocksArray (m + 1) xPref j).isNone ↔ _
        rw [fillMostBlocksArray_of_pos hn xPref j]
        simp only [E, fmbEmptyCells, Finset.mem_filter, Finset.mem_univ, true_and]
        cases h : (fmbRun (m + 1) hn h1 (distMatrix xPref)).arr j with
        | none => simp
        | some idx =>
          have hlt : idx < h1 := hinv.arr_lt j idx h
          simp [show idx < halfCeil (m + 1) from hlt]
      -- Agreement of `A` with `A'` on occupied cells of `A'`
      have hA_of_some : ∀ (j : Fin (m + 1)) (y : M), A' j = some y → A j = y := by
        intro j y hAy
        change fillMostBlocksArray (m + 1) xPref j = some y at hAy
        rw [fillMostBlocksArray_of_pos hn xPref j] at hAy
        cases h : (fmbRun (m + 1) hn h1 (distMatrix xPref)).arr j with
        | none => rw [h] at hAy; cases hAy
        | some idx =>
          have hlt : idx < h1 := hinv.arr_lt j idx h
          rw [h] at hAy
          simp only [show idx < halfCeil (m + 1) from hlt, ↓reduceDIte, Option.some.injEq] at hAy
          subst hAy
          let k : Fin (m + 1) := ⟨idx, by omega⟩
          have hplace : (recursivelyFillMostBlocksAlg (m + 1)).place k
              (prefixDistMatrix (distMatrix x) k) = j := by
            change rfmbPlace (m + 1) k (prefixDistMatrix (distMatrix x) k) = j
            rw [rfmbPlace_of_lt k _ hlt]
            have hpref_eq : prefixDistMatrix (distMatrix x) k =
                prefixDistMatrix (distMatrix xPref) ⟨idx, hlt⟩ := by
              funext a b; rfl
            rw [hpref_eq]
            have h2 := fmbRun_arr_at_placeCell hn xPref ⟨idx, hlt⟩
            exact hinv.arr_inj _ j idx h2 h
          have hfp := (recursivelyFillMostBlocksAlg (m + 1)).finalArray_place x k
          rw [hplace] at hfp
          exact hfp
      -- Agreement of `A` with `A_empty` along the strictly increasing embedding `e`
      have hA_of_e : ∀ r : Fin ((m + 1) / 2), A (e r) = A_empty r := by
        intro r
        let k' : Fin ((m + 1) / 2) :=
          ((recursivelyFillMostBlocksAlg ((m + 1) / 2)).placePerm xSuf).symm r
        have hk'_place :
            rfmbPlace ((m + 1) / 2) k' (prefixDistMatrix (distMatrix xSuf) k') = r := by
          have := (recursivelyFillMostBlocksAlg ((m + 1) / 2)).placePerm_apply xSuf k'
          rw [Equiv.apply_symm_apply] at this
          exact this.symm
        let k : Fin (m + 1) := ⟨h1 + k'.1, by omega⟩
        have hk_ge : halfCeil (m + 1) ≤ k.1 := Nat.le_add_right h1 k'.1
        have hextract_p : extractFirstHalf hk_ge (prefixDistMatrix (distMatrix x) k) =
            distMatrix xPref := by
          funext a b; rfl
        have hk_sub : k.1 - halfCeil (m + 1) = k'.1 := Nat.add_sub_cancel_left h1 k'.1
        have hr_val : rfmbPlace ((m + 1) / 2)
            ⟨k.1 - halfCeil (m + 1), sub_halfCeil_lt k hk_ge⟩
            (extractSuffixPrefix hk_ge (prefixDistMatrix (distMatrix x) k)) = r := by
          have hgen : ∀ (t : ℕ) (ht : t < (m + 1) / 2) (heq_t : t = k'.1)
              (D' : Fin (t + 1) → Fin (t + 1) → ℝ),
              (∀ (i j : Fin (t + 1)),
                D' i j = prefixDistMatrix (distMatrix xSuf) k'
                  ⟨i.1, heq_t ▸ i.2⟩ ⟨j.1, heq_t ▸ j.2⟩) →
              rfmbPlace ((m + 1) / 2) ⟨t, ht⟩ D' = r := by
            intro t ht heq_t D' hD'
            subst heq_t
            have hDeq : D' = prefixDistMatrix (distMatrix xSuf) k' :=
              funext fun i ↦ funext fun j ↦ hD' i j
            rw [hDeq]
            exact hk'_place
          refine hgen (k.1 - halfCeil (m + 1)) _ hk_sub _ fun i j ↦ ?_
          simp only [extractSuffixPrefix, prefixDistMatrix_apply, distMatrix_apply, xSuf]
          rfl
        have hplace_k : (recursivelyFillMostBlocksAlg (m + 1)).place k
            (prefixDistMatrix (distMatrix x) k) = e r := by
          change rfmbPlace (m + 1) k (prefixDistMatrix (distMatrix x) k) = e r
          rw [rfmbPlace_of_ge k _ hk_ge]
          have hE_eq : fmbEmptyCells (m + 1) hn
              (extractFirstHalf hk_ge (prefixDistMatrix (distMatrix x) k)) = E := by
            rw [hextract_p]
          simp only [hE_eq, hr_val]
          have hr_lt : r.1 < E.card := hE_card.symm ▸ r.2
          simp only [hr_lt, ↓reduceDIte]
          exact orderEmbOfFin_cast E hE_card r
        have hfp := (recursivelyFillMostBlocksAlg (m + 1)).finalArray_place x k
        rw [hplace_k] at hfp
        change (recursivelyFillMostBlocksAlg (m + 1)).finalArray x (e r) = A_empty r
        rw [hfp]
        rw [show A_empty r = xSuf k' from
          (recursivelyFillMostBlocksAlg ((m + 1) / 2)).finalArray_apply xSuf r]
      -- Every entry of `A` is some `x i`, so any distance between two cells of `A` is `≤ optSeq x`
      have hdist_A_le : ∀ j₁ j₂ : Fin (m + 1), dist (A j₁) (A j₂) ≤ optSeq x := by
        intro j₁ j₂
        dsimp only [A]
        rw [(recursivelyFillMostBlocksAlg (m + 1)).finalArray_apply x j₁,
            (recursivelyFillMostBlocksAlg (m + 1)).finalArray_apply x j₂]
        exact dist_le_optSeq x _ _
      -- Split adjacent pairs `i : Fin (m + 1)` into four cases according to `(A' i, A' (i+1))`
      let term : Fin (m + 1) → ℝ := fun i ↦
        if h : i.1 + 1 < m + 1 then dist (A i) (A ⟨i.1 + 1, h⟩) else 0
      let termSS : Fin (m + 1) → ℝ := fun i ↦
        if h : i.1 + 1 < m + 1 then
          match A' i, A' ⟨i.1 + 1, h⟩ with
          | some a, some b => dist a b
          | _, _ => 0
        else 0
      let S_nn : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦
        ∃ h : i.1 + 1 < m + 1, (A' i).isNone ∧ (A' ⟨i.1 + 1, h⟩).isNone
      let S_sn : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦
        ∃ h : i.1 + 1 < m + 1, (A' i).isSome ∧ (A' ⟨i.1 + 1, h⟩).isNone
      let S_ns : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦
        ∃ h : i.1 + 1 < m + 1, (A' i).isNone ∧ (A' ⟨i.1 + 1, h⟩).isSome
      have hterm_nn : ∀ i : Fin (m + 1), 0 ≤ term i := by
        intro i; dsimp only [term]; split_ifs
        · exact dist_nonneg
        · exact le_rfl
      -- Pointwise decomposition of `term i`
      have hpt : ∀ i : Fin (m + 1),
          term i = termSS i + (if i ∈ S_nn then term i else 0) +
            (if i ∈ S_sn then term i else 0) + (if i ∈ S_ns then term i else 0) := by
        intro i
        dsimp only [term, termSS]
        by_cases h : i.1 + 1 < m + 1
        · simp only [h, ↓reduceDIte, S_nn, S_sn, S_ns, Finset.mem_filter, Finset.mem_univ, true_and]
          cases h1' : A' i with
          | none =>
            cases h2' : A' ⟨i.1 + 1, h⟩ with
            | none => simp [h2']
            | some y₂ => simp [h2']
          | some y₁ =>
            cases h2' : A' ⟨i.1 + 1, h⟩ with
            | none => simp [h2']
            | some y₂ =>
              rw [hA_of_some i y₁ h1', hA_of_some ⟨i.1 + 1, h⟩ y₂ h2']
              simp [h2']
        · simp only [h, ↓reduceDIte, S_nn, S_sn, S_ns, Finset.mem_filter, Finset.mem_univ, true_and,
            IsEmpty.exists_iff, ↓reduceIte, add_zero]
      have hcost_decomp :
          arrayCost A = partialCost A' + (∑ i ∈ S_nn, term i) +
            (∑ i ∈ S_sn, term i) + ∑ i ∈ S_ns, term i := by
        rw [arrayCost_eq_sum, partialCost_eq_sum]
        have hsum_pt :
            ∑ i : Fin (m + 1), term i =
              (∑ i : Fin (m + 1), termSS i) +
              (∑ i : Fin (m + 1), if i ∈ S_nn then term i else 0) +
              (∑ i : Fin (m + 1), if i ∈ S_sn then term i else 0) +
              ∑ i : Fin (m + 1), if i ∈ S_ns then term i else 0 := by
          have h1 : ∑ i : Fin (m + 1), term i =
              ∑ i : Fin (m + 1), (termSS i + (if i ∈ S_nn then term i else 0) +
                (if i ∈ S_sn then term i else 0) + (if i ∈ S_ns then term i else 0)) :=
            Finset.sum_congr rfl fun i _ ↦ hpt i
          rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hfilt : ∀ S : Finset (Fin (m + 1)),
            ∑ i : Fin (m + 1), (if i ∈ S then term i else 0) = ∑ i ∈ S, term i := by
          intro S
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hfilt S_nn, hfilt S_sn, hfilt S_ns] at hsum_pt
        exact hsum_pt
      -- Bound 1: `∑ i ∈ S_nn, term i ≤ arrayCost A_empty`
      have hnn_le : ∑ i ∈ S_nn, term i ≤ arrayCost A_empty := by
        have hsurj : ∀ j : Fin (m + 1), j ∈ E → ∃ r : Fin ((m + 1) / 2), e r = j := by
          intro j hj
          have hmem : j ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin]; exact hj
          exact hmem
        -- Handle `m = 0` (`(m + 1) / 2 = 0`, so `S_nn = ∅`) separately
        by_cases hdiv0 : (m + 1) / 2 = 0
        · have hSnn_empty : S_nn = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro i hi
            obtain ⟨hlt, hi_n, _⟩ := (Finset.mem_filter.mp hi).2
            have hiE : i ∈ E := (hA'_none_iff i).mp hi_n
            have hpos : 0 < E.card := Finset.card_pos.mpr ⟨i, hiE⟩
            omega
          rw [hSnn_empty, Finset.sum_empty]
          exact arrayCost_nonneg _
        · have hdiv_pos : 0 < (m + 1) / 2 := Nat.pos_of_ne_zero hdiv0
          let toIdx : Fin (m + 1) → Fin ((m + 1) / 2) := fun i ↦
            if h : i ∈ E then (hsurj i h).choose else ⟨0, hdiv_pos⟩
          have htoIdx_spec : ∀ {i : Fin (m + 1)} (h : i ∈ E), e (toIdx i) = i := by
            intro i h; simp only [toIdx, h, ↓reduceDIte]; exact (hsurj i h).choose_spec
          have htoIdx_inj : Set.InjOn toIdx ↑S_nn := by
            intro i₁ hi₁ i₂ hi₂ heq
            have h1E : i₁ ∈ E := (hA'_none_iff i₁).mp (Finset.mem_filter.mp hi₁).2.2.1
            have h2E : i₂ ∈ E := (hA'_none_iff i₂).mp (Finset.mem_filter.mp hi₂).2.2.1
            rw [← htoIdx_spec h1E, ← htoIdx_spec h2E, heq]
          let termE : Fin ((m + 1) / 2) → ℝ := fun r ↦
            if h : r.1 + 1 < (m + 1) / 2 then
              dist (A_empty r) (A_empty ⟨r.1 + 1, h⟩)
            else 0
          have htermE_nn : ∀ r, 0 ≤ termE r := by
            intro r; dsimp only [termE]; split_ifs
            · exact dist_nonneg
            · exact le_rfl
          have hterm_eq : ∀ i ∈ S_nn, term i = termE (toIdx i) := by
            intro i hi
            obtain ⟨hlt, hi_n, hi1_n⟩ := (Finset.mem_filter.mp hi).2
            have hiE : i ∈ E := (hA'_none_iff i).mp hi_n
            have hi1E : (⟨i.1 + 1, hlt⟩ : Fin (m + 1)) ∈ E :=
              (hA'_none_iff ⟨i.1 + 1, hlt⟩).mp hi1_n
            set r₁ := toIdx i
            set r₂ := toIdx ⟨i.1 + 1, hlt⟩
            have hr₁ : e r₁ = i := htoIdx_spec hiE
            have hr₂ : e r₂ = ⟨i.1 + 1, hlt⟩ := htoIdx_spec hi1E
            have hr_lt : r₁ < r₂ := by
              rw [← e.lt_iff_lt, hr₁, hr₂]
              exact Nat.lt_succ_self i.1
            have hr1_succ_lt : r₁.1 + 1 < (m + 1) / 2 := Nat.lt_of_le_of_lt hr_lt r₂.2
            have hr2_eq : r₂ = ⟨r₁.1 + 1, hr1_succ_lt⟩ := by
              apply Fin.ext
              by_contra hne
              have hstrict : r₁.1 + 1 < r₂.1 := lt_of_le_of_ne hr_lt (Ne.symm hne)
              let rmid : Fin ((m + 1) / 2) := ⟨r₁.1 + 1, hr1_succ_lt⟩
              have h1 : (e r₁).1 < (e rmid).1 := e.strictMono (Nat.lt_succ_self r₁.1)
              have h2 : (e rmid).1 < (e r₂).1 := e.strictMono hstrict
              have he1 : (e r₁).1 = i.1 := congrArg Fin.val hr₁
              have he2 : (e r₂).1 = i.1 + 1 := congrArg Fin.val hr₂
              omega
            dsimp only [term, termE]
            simp only [hlt, hr1_succ_lt, ↓reduceDIte]
            rw [← hr₂, ← hr₁, hr2_eq, hA_of_e r₁, hA_of_e ⟨r₁.1 + 1, hr1_succ_lt⟩]
          rw [arrayCost_eq_sum]
          calc
            ∑ i ∈ S_nn, term i = ∑ i ∈ S_nn, termE (toIdx i) := Finset.sum_congr rfl hterm_eq
            _ = ∑ r ∈ S_nn.image toIdx, termE r :=
                  (Finset.sum_image fun a ha b hb h ↦ htoIdx_inj ha hb h).symm
            _ ≤ ∑ r : Fin ((m + 1) / 2), termE r :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun r _ _ ↦ htermE_nn r
      -- Bound 2: `∑ i ∈ S_sn, term i ≤ gapCount A' * optSeq x` (via `IsGapStart`)
      have hsn_le : ∑ i ∈ S_sn, term i ≤ (gapCount A' : ℝ) * optSeq x := by
        let nextFin : Fin (m + 1) → Fin (m + 1) := fun i ↦
          if h : i.1 + 1 < m + 1 then ⟨i.1 + 1, h⟩ else i
        have hnext_inj : Set.InjOn nextFin ↑S_sn := by
          intro i₁ hi₁ i₂ hi₂ heq
          obtain ⟨h1, _, _⟩ := (Finset.mem_filter.mp hi₁).2
          obtain ⟨h2, _, _⟩ := (Finset.mem_filter.mp hi₂).2
          simp only [nextFin, h1, h2, ↓reduceDIte] at heq
          exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        have hnext_sub : S_sn.image nextFin ⊆ Finset.univ.filter (IsGapStart A') := by
          intro j hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨hlt, hisome, hi1none⟩ := (Finset.mem_filter.mp hi).2
          simp only [nextFin, hlt, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          refine isGapStart_of_prev_isSome hi1none fun _ ↦ ?_
          have heq : (⟨(⟨i.1 + 1, hlt⟩ : Fin (m + 1)).1 - 1,
              Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt⟩ : Fin (m + 1)) = i :=
            Fin.ext (Nat.add_sub_cancel i.1 1)
          rw [heq]; exact hisome
        have hcard_sn : S_sn.card ≤ gapCount A' := by
          rw [gapCount_eq_card_gapStart, ← Finset.card_image_of_injOn hnext_inj]
          exact Finset.card_le_card hnext_sub
        calc
          ∑ i ∈ S_sn, term i ≤ ∑ _i ∈ S_sn, optSeq x := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            obtain ⟨hlt, _, _⟩ := (Finset.mem_filter.mp hi).2
            dsimp only [term]; simp only [hlt, ↓reduceDIte]; exact hdist_A_le _ _
          _ = (S_sn.card : ℝ) * optSeq x := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (gapCount A' : ℝ) * optSeq x :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_sn) (optSeq_nonneg x)
      -- Bound 3: `∑ i ∈ S_ns, term i ≤ gapCount A' * optSeq x` (via `IsGapEnd`)
      have hns_le : ∑ i ∈ S_ns, term i ≤ (gapCount A' : ℝ) * optSeq x := by
        have hsub : S_ns ⊆ Finset.univ.filter (IsGapEnd A') := by
          intro i hi
          obtain ⟨hlt, hinone, hi1some⟩ := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, hinone, fun _ ↦ hi1some⟩
        have hcard_ns : S_ns.card ≤ gapCount A' := by
          rw [gapCount_eq_card_gapEnd]
          exact Finset.card_le_card hsub
        calc
          ∑ i ∈ S_ns, term i ≤ ∑ _i ∈ S_ns, optSeq x := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            obtain ⟨hlt, _, _⟩ := (Finset.mem_filter.mp hi).2
            dsimp only [term]; simp only [hlt, ↓reduceDIte]; exact hdist_A_le _ _
          _ = (S_ns.card : ℝ) * optSeq x := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (gapCount A' : ℝ) * optSeq x :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ns) (optSeq_nonneg x)
      -- Combine via Lemma `half-alg` and strong induction hypothesis
      have hopt_pref : optSeq xPref ≤ optSeq x :=
        optSeq_comp_le x fun i : Fin h1 ↦ ⟨i.1, by omega⟩
      have hopt_suf : optSeq xSuf ≤ optSeq x :=
        optSeq_comp_le x fun i : Fin ((m + 1) / 2) ↦ ⟨h1 + i.1, by omega⟩
      have hspec := fillMostBlocks_spec (m + 1) xPref
      have hgaps : (gapCount A' : ℝ) ≤ 2 * Real.sqrt (m + 1 : ℕ) := hspec.2.1
      have hpc : partialCost A' ≤ 11 * Real.sqrt (m + 1 : ℕ) * optSeq x := by
        have h1' := hspec.2.2
        have hmul : 11 * Real.sqrt (m + 1 : ℕ) * optSeq xPref ≤
            11 * Real.sqrt (m + 1 : ℕ) * optSeq x :=
          mul_le_mul_of_nonneg_left hopt_pref (by positivity)
        exact le_trans h1' hmul
      have hrec : arrayCost A_empty ≤
          15 * (2 + Real.sqrt 2) * (Real.sqrt (m + 1 : ℕ) / Real.sqrt 2) * optSeq x := by
        have hih' := ih ((m + 1) / 2) (by omega) xSuf
        rw [OnlineMetricTSPAlg.algCost_eq_arrayCost] at hih'
        have hdiv_le : (((m + 1) / 2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / 2 := by
          have hnat : 2 * ((m + 1) / 2) ≤ m + 1 := Nat.mul_div_le (m + 1) 2
          have hreal : (2 : ℝ) * (((m + 1) / 2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
            exact_mod_cast hnat
          linarith
        have hsqrt_le : Real.sqrt (((m + 1) / 2 : ℕ) : ℝ) ≤
            Real.sqrt ((m + 1 : ℕ) : ℝ) / Real.sqrt 2 := by
          rw [← Real.sqrt_div (by positivity)]
          exact Real.sqrt_le_sqrt hdiv_le
        have hC_nn : (0 : ℝ) ≤ 15 * (2 + Real.sqrt 2) := by positivity
        calc
          arrayCost A_empty
            ≤ 15 * (2 + Real.sqrt 2) * Real.sqrt (((m + 1) / 2 : ℕ) : ℝ) * optSeq xSuf := hih'
          _ ≤ 15 * (2 + Real.sqrt 2) * (Real.sqrt ((m + 1 : ℕ) : ℝ) / Real.sqrt 2) *
                optSeq xSuf :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsqrt_le hC_nn) (optSeq_nonneg xSuf)
          _ ≤ 15 * (2 + Real.sqrt 2) * (Real.sqrt ((m + 1 : ℕ) : ℝ) / Real.sqrt 2) * optSeq x :=
              mul_le_mul_of_nonneg_left hopt_suf (by positivity)
      rw [OnlineMetricTSPAlg.algCost_eq_arrayCost]
      have hopt_nn : 0 ≤ optSeq x := optSeq_nonneg x
      have hgap_mul : 2 * (gapCount A' : ℝ) * optSeq x ≤
          4 * Real.sqrt ((m + 1 : ℕ) : ℝ) * optSeq x := by
        have := mul_le_mul_of_nonneg_right hgaps hopt_nn
        linarith
      have hconst := rfmb_recurrence_const
      have hcomb :
          11 * Real.sqrt ((m + 1 : ℕ) : ℝ) * optSeq x +
            15 * (2 + Real.sqrt 2) * (Real.sqrt ((m + 1 : ℕ) : ℝ) / Real.sqrt 2) * optSeq x +
            4 * Real.sqrt ((m + 1 : ℕ) : ℝ) * optSeq x =
          15 * (2 + Real.sqrt 2) * Real.sqrt ((m + 1 : ℕ) : ℝ) * optSeq x := by
        calc
          _ = (11 + 15 * (2 + Real.sqrt 2) / Real.sqrt 2 + 4) *
                Real.sqrt ((m + 1 : ℕ) : ℝ) * optSeq x := by ring
          _ = 15 * (2 + Real.sqrt 2) * Real.sqrt ((m + 1 : ℕ) : ℝ) * optSeq x := by
            rw [hconst]
      linarith

/-- Theorem `full-alg` (`main.tex:371-375`): for every metric space `(M, d)` and every online
stream `x : Fin n → M`, the deterministic algorithm `Recursively-Fill-Most-Blocks` irrevocably
places each point into a distinct cell of a length-$n$ array with total cost at most
$52\sqrt{n}\,\mathrm{OPT}(X)$. -/
theorem recursivelyFillMostBlocks_cost {M : Type*} [MetricSpace M] (n : ℕ) (x : Fin n → M) :
    (recursivelyFillMostBlocksAlg n).algCost x ≤ 52 * Real.sqrt n * optSeq x := by
  have htight := recursivelyFillMostBlocks_cost_tight n x
  have h52 := fifteen_mul_two_add_sqrt_two_le
  have hfac : 0 ≤ Real.sqrt n * optSeq x := mul_nonneg (Real.sqrt_nonneg _) (optSeq_nonneg x)
  have hmul : 15 * (2 + Real.sqrt 2) * (Real.sqrt n * optSeq x) ≤
      52 * (Real.sqrt n * optSeq x) := mul_le_mul_of_nonneg_right h52 hfac
  linarith

/-- Concrete competitive ratio bound for `Recursively-Fill-Most-Blocks`:
`52 * Real.sqrt n` across all metric spaces `(M, d)`. -/
theorem recursivelyFillMostBlocks_competitiveRatio :
    HasCompetitiveRatio recursivelyFillMostBlocksAlg (fun n ↦ 52 * Real.sqrt n) :=
  fun n _ _ x ↦ recursivelyFillMostBlocks_cost n x

/-- Theorem `sqrt-n-alg` (`main.tex:108-110`): there exists a deterministic algorithm for online
metric TSP with competitive ratio $O(\sqrt{n})$. -/
theorem exists_det_sqrt_competitive_alg :
    ∃ (alg : ∀ n, OnlineMetricTSPAlg n) (C : ℝ),
      0 < C ∧ HasCompetitiveRatio alg (fun n ↦ C * Real.sqrt n) :=
  ⟨recursivelyFillMostBlocksAlg, 52, by norm_num, recursivelyFillMostBlocks_competitiveRatio⟩

/-- Corollary `sqrt-n-alg-euclidean` (`main.tex:115-117`): for every dimension `d : ℕ`, there
exists a deterministic algorithm for online TSP in $d$-dimensional Euclidean space with
competitive ratio $O(\sqrt{n})$ (and universal constant independent of `d`). -/
theorem exists_det_sqrt_competitive_alg_euclidean (d : ℕ) :
    ∃ (alg : ∀ n, FixedOnlineTSPAlg (EuclideanSpace ℝ (Fin d)) n) (C : ℝ),
      0 < C ∧ HasFixedCompetitiveRatio (EuclideanSpace ℝ (Fin d)) alg
        (fun n ↦ C * Real.sqrt n) := by
  refine ⟨fun n ↦ (recursivelyFillMostBlocksAlg n).toFixed, 52, by norm_num, fun n x ↦ ?_⟩
  rw [OnlineMetricTSPAlg.algCost_toFixed]
  exact recursivelyFillMostBlocks_cost n x

end Papers.arxiv_2504_17716
