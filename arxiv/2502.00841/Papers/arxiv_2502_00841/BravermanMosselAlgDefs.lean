module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Dimitris
   Fotakis, Panagiotis Patsilinakos, Michalis Xefteris, "Polynomial Time Learning-Augmented
   Algorithms for NP-hard Permutation Problems", arXiv:2502.00841,
   https://arxiv.org/abs/2502.00841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00841.Defs
public import Papers.arxiv_2502_00841.DPDecomp
public import Papers.arxiv_2502_00841.BravermanMosselPrep
public import Papers.arxiv_2502_00841.BravermanMosselBound
public import Papers.arxiv_2502_00841.QueryModel
public import Papers.arxiv_2502_00841.NoisyBinarySearch
public import Papers.arxiv_2502_00841.SubsamplingChain
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Braverman–Mossel `O(n log n)`-Query Algorithm for NSWR (Theorem 1)

This module formalizes and unconditionally proves **Theorem 1 (`theorem:mainbraverman`)** of
`arXiv:2502.00841` (originally Braverman–Mossel 2008): given `α > 0`, `0 < ε < 1/2`, and a noisy
prediction model `IsNoisyPredictionModel μ σStar ε q` on `Fin n` (`n ≥ 2`), the randomized
adaptive query algorithm `nswrAlgProg` (sampling coin flips `c : CoinSpace n (bmLevels n α)` from
`coinMeasure n (bmLevels n α)`):

1. Makes at most `C_q * (α + 1) * ε⁻¹ ^ 4 * n * Real.log n` pairwise queries on every execution
   path (`nswrAlgProg_maxQueries_le`, hence `O(n log n)` for fixed `α, ε`).
2. Performs at most `(n : ℝ) ^ (C_t * (α + 1) * ε⁻¹ ^ 4)` DP transition and query operations on
   every execution path (`nswrAlgOps_le`, hence `n^{O((α + 1) ε^{-4})}` time).
3. Outputs an exact `s`-optimal permutation of `q ω` except with probability at most
   `(n : ℝ) ^ (-α)` under the joint product measure `μ.prod (coinMeasure n (bmLevels n α))`
   (`theorem_mainbraverman`).

## Main definitions

- `Papers.arxiv_2502_00841.bmLevels`: number of subsampling levels `K`.
- `Papers.arxiv_2502_00841.nswrAlgProg`: randomized adaptive query program for NSWR.
- `Papers.arxiv_2502_00841.nswrAlgOps`: deterministic DP-transition plus query operation count.

## Main results

- `Papers.arxiv_2502_00841.nswrAlgProg_maxQueries_le`: deterministic `O(n log n)` query bound.
- `Papers.arxiv_2502_00841.nswrAlgOps_le`: deterministic `n^{O((α + 1) ε^{-4})}` work bound.

(The failure-probability analysis `nswrAlgProg_fail_prob_le` and full Theorem 1
`theorem_mainbraverman` are proved in `Papers.arxiv_2502_00841.BravermanMosselAlg`.)
-/

public section

namespace Papers.arxiv_2502_00841

open MeasureTheory ProbabilityTheory Finset

/-! ### Algorithm Parameters and Size Guard -/

/-- Base sample size target `B = ⌈(α + 6) log n⌉ + 1`. -/
noncomputable def bmBaseSize (n : ℕ) (α : ℝ) : ℕ :=
  Nat.ceil ((α + 6) * Real.log (n : ℝ)) + 1

/-- Number of subsampling doubling levels `K`. -/
noncomputable def bmLevels (n : ℕ) (α : ℝ) : ℕ :=
  if n < 2 * bmBaseSize n α then 0 else Nat.log 2 (n / bmBaseSize n α)

/-- Per-level NSWR displacement radius `D₀ = ⌈nswrDisplacementBound n (α + 4) ε⌉ + 1`. -/
noncomputable def bmDispRadius (n : ℕ) (α ε : ℝ) : ℕ :=
  Nat.ceil (nswrDisplacementBound n (α + 4) ε) + 1

/-- MWU noisy-binary-search step budget `T`. -/
noncomputable def bmSearchSteps (n : ℕ) (α ε : ℝ) : ℕ :=
  Nat.ceil (32 * (α + 7) * ε⁻¹ ^ 2 * Real.log (n : ℝ)) + 8

/-- Separated-block width `b > max (2 D₀) (2 T)`. -/
noncomputable def bmBlockSize (n : ℕ) (α ε : ℝ) : ℕ :=
  max (2 * bmDispRadius n α ε) (2 * bmSearchSteps n α ε) + 1

/-- Interval density length `L = 4 * (16 * b + 1)`. -/
noncomputable def bmSparseLen (n : ℕ) (α ε : ℝ) : ℕ :=
  4 * (16 * bmBlockSize n α ε + 1)

/-- Banded DP refinement radius `D_band = L + D₀`. -/
noncomputable def bmBandWidth (n : ℕ) (α ε : ℝ) : ℕ :=
  bmSparseLen n α ε + bmDispRadius n α ε

/-- Computable size-guard predicate ensuring `|S_t(c)| ≤ 4 * n / 2^(K - t)` for all `t ≤ K`. -/
def IsSizeGood (n K : ℕ) (c : CoinSpace n K) : Prop :=
  ∀ t : Fin (K + 1), (subSet c t.val).card * 2 ^ (K - t.val) ≤ 4 * n

/-- Characterization of `IsSizeGood`. -/
theorem isSizeGood_iff {n K : ℕ} {c : CoinSpace n K} :
    IsSizeGood n K c ↔ ∀ t : Fin (K + 1), (subSet c t.val).card * 2 ^ (K - t.val) ≤ 4 * n := by
  rfl

/-- Parameter API lemmas for cross-module verification. -/
theorem bmBaseSize_eq (n : ℕ) (α : ℝ) :
    bmBaseSize n α = Nat.ceil ((α + 6) * Real.log (n : ℝ)) + 1 := by rfl

theorem bmLevels_eq (n : ℕ) (α : ℝ) :
    bmLevels n α = if n < 2 * bmBaseSize n α then 0 else Nat.log 2 (n / bmBaseSize n α) := by rfl

theorem bmDispRadius_eq (n : ℕ) (α ε : ℝ) :
    bmDispRadius n α ε = Nat.ceil (nswrDisplacementBound n (α + 4) ε) + 1 := by rfl

theorem bmSearchSteps_eq (n : ℕ) (α ε : ℝ) :
    bmSearchSteps n α ε = Nat.ceil (32 * (α + 7) * ε⁻¹ ^ 2 * Real.log (n : ℝ)) + 8 := by rfl

theorem bmBlockSize_eq (n : ℕ) (α ε : ℝ) :
    bmBlockSize n α ε = max (2 * bmDispRadius n α ε) (2 * bmSearchSteps n α ε) + 1 := by rfl

theorem bmSparseLen_eq (n : ℕ) (α ε : ℝ) :
    bmSparseLen n α ε = 4 * (16 * bmBlockSize n α ε + 1) := by rfl

theorem bmBandWidth_eq (n : ℕ) (α ε : ℝ) :
    bmBandWidth n α ε = bmSparseLen n α ε + bmDispRadius n α ε := by rfl

private instance instDecidableIsSizeGood (n K : ℕ) (c : CoinSpace n K) :
    Decidable (IsSizeGood n K c) := by
  unfold IsSizeGood
  infer_instance

/-! ### Deterministic Sorting by Key and Inversion-Span Displacement Lemma -/

/-- Deterministic permutation of `Fin m` sorting elements in nondecreasing order of `key`. -/
noncomputable def sortByKey {m : ℕ} (key : Fin m → ℕ) : Equiv.Perm (Fin m) :=
  let l := (List.finRange m).mergeSort (fun a b ↦ decide (key a ≤ key b))
  have hperm : l.Perm (List.finRange m) := List.mergeSort_perm _ _
  have hlen : l.length = m := hperm.length_eq.trans List.length_finRange
  have hnd : l.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange m)
  let toFun : Fin m → Fin m := fun i ↦ l[i.val]'(by omega)
  have hinj : Function.Injective toFun := fun i j heq ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
  Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj)

/-- `sortByKey key` orders indices in nondecreasing order of `key`. -/
theorem sortByKey_mono {m : ℕ} (key : Fin m → ℕ) {i j : Fin m} (hij : i < j) :
    key (sortByKey key i) ≤ key (sortByKey key j) := by
  let le : Fin m → Fin m → Bool := fun a b ↦ decide (key a ≤ key b)
  let l := (List.finRange m).mergeSort le
  have hpair : l.Pairwise (fun a b ↦ le a b = true) :=
    List.pairwise_mergeSort
      (fun a b c h1 h2 ↦ by
        simp only [le, decide_eq_true_eq] at h1 h2 ⊢
        omega)
      (fun a b ↦ by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]
        omega)
      (List.finRange m)
  have hperm : l.Perm (List.finRange m) := List.mergeSort_perm _ _
  have hlen : l.length = m := hperm.length_eq.trans List.length_finRange
  have hlt := List.pairwise_iff_getElem.mp hpair i.val j.val (by omega) (by omega) hij
  simp only [le, decide_eq_true_eq] at hlt
  exact hlt

/-- If every inversion `(u, v)` of `π` relative to `σ` has `σ`-rank span `≤ L`, then
`posDisplacement σ π ≤ L`. -/
theorem posDisplacement_le_of_inv_span_le {m L : ℕ} {σ π : Equiv.Perm (Fin m)}
    (hspan : ∀ u v : Fin m, σ.symm u < σ.symm v → π.symm v < π.symm u →
      (σ.symm v).val - (σ.symm u).val ≤ L) :
    posDisplacement σ π ≤ L := by
  rw [posDisplacement_le_iff]
  intro x
  have h1 : (π.symm x).val ≤ (σ.symm x).val + L := by
    by_contra hgt
    push Not at hgt
    let A := (Finset.univ : Finset (Fin m)).filter fun y ↦ (π.symm y).val ≤ (π.symm x).val
    let B := (Finset.univ : Finset (Fin m)).filter fun y ↦ (σ.symm y).val ≤ (σ.symm x).val + L
    have hAB : A ⊆ B := by
      intro y hy
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      by_contra hy_gt
      push Not at hy_gt
      have hxy : σ.symm x < σ.symm y := by change (σ.symm x).val < (σ.symm y).val; omega
      have hne : y ≠ x := fun heq ↦ by subst heq; omega
      have hpi_lt : π.symm y < π.symm x :=
        lt_of_le_of_ne hy (fun h ↦ hne (π.symm.injective h))
      have hsp := hspan x y hxy hpi_lt
      omega
    have hcardA : A.card = (π.symm x).val + 1 := by
      have hinj : Set.InjOn (fun y : Fin m ↦ (π.symm y).val) A :=
        fun y₁ _ y₂ _ h ↦ π.symm.injective (Fin.ext h)
      have himg : A.image (fun y : Fin m ↦ (π.symm y).val) =
          Finset.range ((π.symm x).val + 1) := by
        ext k
        simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨y, hy, rfl⟩; omega
        · intro hk
          have hkm : k < m := by have := (π.symm x).isLt; omega
          exact ⟨π ⟨k, hkm⟩, by simp; omega, by simp⟩
      rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]
    have hcardB : B.card ≤ (σ.symm x).val + L + 1 := by
      have hinj : Set.InjOn (fun y : Fin m ↦ (σ.symm y).val) B :=
        fun y₁ _ y₂ _ h ↦ σ.symm.injective (Fin.ext h)
      have hsub : B.image (fun y : Fin m ↦ (σ.symm y).val) ⊆
          Finset.range ((σ.symm x).val + L + 1) := by
        intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨y, hy, rfl⟩ := hk
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact Finset.mem_range.mpr (by omega)
      calc B.card = (B.image fun y : Fin m ↦ (σ.symm y).val).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range ((σ.symm x).val + L + 1)).card := Finset.card_le_card hsub
        _ = (σ.symm x).val + L + 1 := Finset.card_range _
    have hle := Finset.card_le_card hAB
    omega
  have h2 : (σ.symm x).val ≤ (π.symm x).val + L := by
    by_contra hgt
    push Not at hgt
    let A := (Finset.univ : Finset (Fin m)).filter fun y ↦ (π.symm x).val ≤ (π.symm y).val
    let B := (Finset.univ : Finset (Fin m)).filter fun y ↦ (σ.symm x).val - L ≤ (σ.symm y).val
    have hAB : A ⊆ B := by
      intro y hy
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      by_contra hy_lt
      push Not at hy_lt
      have hyx : σ.symm y < σ.symm x := by change (σ.symm y).val < (σ.symm x).val; omega
      have hne : x ≠ y := fun heq ↦ by subst heq; omega
      have hpi_lt : π.symm x < π.symm y :=
        lt_of_le_of_ne hy (fun h ↦ hne (π.symm.injective h))
      have hsp := hspan y x hyx hpi_lt
      omega
    have hcardA : A.card = m - (π.symm x).val := by
      have hinj : Set.InjOn (fun y : Fin m ↦ (π.symm y).val - (π.symm x).val) A := by
        intro y₁ hy₁ y₂ hy₂ heq
        simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
        dsimp only at heq
        exact π.symm.injective (Fin.ext (by omega))
      have himg : A.image (fun y : Fin m ↦ (π.symm y).val - (π.symm x).val) =
          Finset.range (m - (π.symm x).val) := by
        ext k
        simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨y, hy, rfl⟩; have := (π.symm y).isLt; omega
        · intro hk
          have hkm : (π.symm x).val + k < m := by omega
          exact ⟨π ⟨(π.symm x).val + k, hkm⟩, by simp, by simp⟩
      rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]
    have hcardB : B.card ≤ m - ((σ.symm x).val - L) := by
      have hinj : Set.InjOn (fun y : Fin m ↦ (σ.symm y).val - ((σ.symm x).val - L)) B := by
        intro y₁ hy₁ y₂ hy₂ heq
        simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
        dsimp only at heq
        exact σ.symm.injective (Fin.ext (by omega))
      have hsub : B.image (fun y : Fin m ↦ (σ.symm y).val - ((σ.symm x).val - L)) ⊆
          Finset.range (m - ((σ.symm x).val - L)) := by
        intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨y, hy, rfl⟩ := hk
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact Finset.mem_range.mpr (by have := (σ.symm y).isLt; omega)
      calc B.card = (B.image fun y : Fin m ↦ (σ.symm y).val - ((σ.symm x).val - L)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (m - ((σ.symm x).val - L))).card := Finset.card_le_card hsub
        _ = m - ((σ.symm x).val - L) := Finset.card_range _
    have hle := Finset.card_le_card hAB
    omega
  omega

/-! ### Stagewise Insertion and `nswrAlgProg` Definition -/

/-- Separated blocks `C : Fin R → Fin (2 * T) → Fin n` extracted from `π_t` on `S_t`, where
`R = S_t.card / (4 * b)` and `2 * T ≤ b`. -/
def stageBlocks {n b T : ℕ} (hb : 2 * T ≤ b) (S : Finset (Fin n))
    (π : Equiv.Perm (Fin S.card)) :
    Fin (S.card / (4 * b)) → Fin (2 * T) → Fin n :=
  fun j s ↦
    subsetOrderEmb S (π ⟨4 * j.val * b + s.val, by
      have hj := j.isLt
      have hs := s.isLt
      have hdiv : 4 * b * (S.card / (4 * b)) ≤ S.card := Nat.mul_div_le S.card (4 * b)
      have h1 : 4 * (j.val + 1) * b ≤ 4 * b * (S.card / (4 * b)) := by
        have hjl : j.val + 1 ≤ S.card / (4 * b) := hj
        calc 4 * (j.val + 1) * b = 4 * b * (j.val + 1) := by ring
          _ ≤ 4 * b * (S.card / (4 * b)) := Nat.mul_le_mul_left _ hjl
      nlinarith⟩)

theorem stageBlocks_apply {n b T : ℕ} (hb : 2 * T ≤ b) (S : Finset (Fin n))
    (π : Equiv.Perm (Fin S.card)) (j : Fin (S.card / (4 * b))) (s : Fin (2 * T)) :
    ∃ hlt : 4 * j.val * b + s.val < S.card,
      stageBlocks hb S π j s = subsetOrderEmb S (π ⟨4 * j.val * b + s.val, hlt⟩) := by
  exact ⟨_, rfl⟩

theorem stageBlocks_ne {n b T : ℕ} (hb : 2 * T ≤ b) {S : Finset (Fin n)}
    (π : Equiv.Perm (Fin S.card)) {x : Fin n} (hx : x ∉ S)
    (j : Fin (S.card / (4 * b))) (s : Fin (2 * T)) :
    stageBlocks hb S π j s ≠ x := fun heq ↦
  hx (heq ▸ subsetOrderEmb_mem S _)

theorem stageBlocks_inj {n b T : ℕ} (hb : 2 * T ≤ b) (S : Finset (Fin n))
    (π : Equiv.Perm (Fin S.card)) :
    Function.Injective (Function.uncurry (stageBlocks hb S π)) := by
  rintro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ heq
  have h1 := π.injective ((subsetOrderEmb S).injective heq)
  have hval : 4 * j₁.val * b + s₁.val = 4 * j₂.val * b + s₂.val := congrArg Fin.val h1
  have hs₁ := s₁.isLt
  have hs₂ := s₂.isLt
  have hj : j₁.val = j₂.val := by nlinarith
  have hs : s₁.val = s₂.val := by nlinarith
  exact Prod.ext (Fin.ext hj) (Fin.ext hs)

/-- Run `mwuSearchProg` sequentially on every element of a list `xs`. -/
noncomputable def searchManyProg {n R T : ℕ} (ε : ℝ)
    (C : Fin R → Fin (2 * T) → Fin n) : List (Fin n) → QueryProg n (Fin n → ℕ)
  | [] => .ret fun _ ↦ 0
  | x :: xs =>
    (mwuSearchProg ε x C).bind fun g ↦
      (searchManyProg ε C xs).map fun f y ↦ if y = x then g else f y

private theorem searchManyProg_maxQueries_le {n R T : ℕ} (ε : ℝ)
    (C : Fin R → Fin (2 * T) → Fin n) :
    ∀ xs : List (Fin n), (searchManyProg ε C xs).maxQueries ≤ xs.length * (2 * T) := by
  intro xs
  induction xs with
  | nil => simp [searchManyProg]
  | cons x xs ih =>
    unfold searchManyProg
    have h1 := mwuSearchProg_maxQueries_le ε x C
    refine (QueryProg.maxQueries_bind_le _ _ (B := xs.length * (2 * T)) fun _ ↦ ?_).trans ?_
    · rw [QueryProg.maxQueries_map]; exact ih
    · simp only [List.length_cons]; ring_nf; omega

theorem searchManyProg_queriesIn {n R T : ℕ} (ε : ℝ)
    (C : Fin R → Fin (2 * T) → Fin n) {S : Finset (UpperPair n)} :
    ∀ xs : List (Fin n),
      (∀ x ∈ xs, ∀ (j : Fin R) (s : Fin (2 * T)),
        ∃ h : C j s ≠ x, QueryProg.pairOf (C j s) x h ∈ S) →
      QueryProg.QueriesIn S (searchManyProg ε C xs) := by
  intro xs
  induction xs with
  | nil => intro _; exact QueryProg.queriesIn_ret _ _
  | cons x xs ih =>
    intro hC
    unfold searchManyProg
    exact (mwuSearchProg_queriesIn ε x C (hC x (List.mem_cons_self ..))).bind fun _ ↦
      (ih fun y hy ↦ hC y (List.mem_cons_of_mem _ hy)).map _

theorem searchManyProg_run_mem {n R T : ℕ} (ε : ℝ)
    (C : Fin R → Fin (2 * T) → Fin n) (q : QueryMatrix n) :
    ∀ {xs : List (Fin n)}, xs.Nodup → ∀ {y : Fin n}, y ∈ xs →
      (searchManyProg ε C xs).run q y = (mwuSearchProg ε y C).run q := by
  intro xs hnd y hy
  induction xs with
  | nil => cases hy
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    unfold searchManyProg
    simp only [QueryProg.run_bind, QueryProg.run_map]
    rcases List.mem_cons.mp hy with rfl | hy'
    · simp
    · have hne : y ≠ x := fun h ↦ hnd.1 (h ▸ hy')
      simp [hne, ih hnd.2 hy']

/-- Merge `π_t` on `S_t` with MWU gap estimates `gapOf` for `S_{t+1} \ S_t` into a pre-sorted
ordering of `Fin S_{t+1}.card`. -/
noncomputable def mergeStagePerm {n b : ℕ} {S₀ S₁ : Finset (Fin n)}
    (π₀ : Equiv.Perm (Fin S₀.card)) (gapOf : Fin n → ℕ) : Equiv.Perm (Fin S₁.card) :=
  sortByKey fun u : Fin S₁.card ↦
    if hmem : subsetOrderEmb S₁ u ∈ S₀ then
      (π₀.symm (mem_iff_exists_subsetOrderEmb.mp hmem).choose).val
    else
      4 * gapOf (subsetOrderEmb S₁ u) * b

theorem mergeStagePerm_eq {n b : ℕ} {S₀ S₁ : Finset (Fin n)}
    (π₀ : Equiv.Perm (Fin S₀.card)) (gapOf : Fin n → ℕ) :
    mergeStagePerm (b := b) (S₁ := S₁) π₀ gapOf =
      sortByKey fun u : Fin S₁.card ↦
        if hmem : subsetOrderEmb S₁ u ∈ S₀ then
          (π₀.symm (mem_iff_exists_subsetOrderEmb.mp hmem).choose).val
        else
          4 * gapOf (subsetOrderEmb S₁ u) * b := by rfl

/-- Stage-`t` query program returning an ordering of `subSet c t` (when `K ≥ 1` and size-good). -/
noncomputable def stageProg {n : ℕ} (α ε : ℝ) {K : ℕ} (c : CoinSpace n K) :
    (t : ℕ) → QueryProg n (Equiv.Perm (Fin (subSet c t).card))
  | 0 =>
    let S₀ := subSet c 0
    bandedRefineProg (subsetOrderEmb S₀).toEmbedding 1 S₀.card
  | t + 1 =>
    let S₀ := subSet c t
    let S₁ := subSet c (t + 1)
    let b := bmBlockSize n α ε
    let T := bmSearchSteps n α ε
    have hb : 2 * T ≤ b := by
      unfold b bmBlockSize; omega
    let newElems : List (Fin n) := (S₁ \ S₀).sort (· ≤ ·)
    (stageProg α ε c t).bind fun π₀ ↦
      let C := stageBlocks hb S₀ π₀
      (searchManyProg ε C newElems).bind fun gapOf ↦
        let π' := mergeStagePerm (b := b) π₀ gapOf
        bandedRefineProg (subsetOrderEmb S₁).toEmbedding π' (bmBandWidth n α ε)

theorem stageProg_zero {n : ℕ} (α ε : ℝ) {K : ℕ} (c : CoinSpace n K) :
    stageProg α ε c 0 =
      bandedRefineProg (subsetOrderEmb (subSet c 0)).toEmbedding 1 (subSet c 0).card := by rfl

theorem stageProg_succ {n : ℕ} (α ε : ℝ) {K : ℕ} (c : CoinSpace n K) (t : ℕ) :
    stageProg α ε c (t + 1) =
      (stageProg α ε c t).bind fun π₀ ↦
        let hb : 2 * bmSearchSteps n α ε ≤ bmBlockSize n α ε := by unfold bmBlockSize; omega
        (searchManyProg ε (stageBlocks hb (subSet c t) π₀)
            ((subSet c (t + 1) \ subSet c t).sort (· ≤ ·))).bind fun gapOf ↦
          bandedRefineProg (subsetOrderEmb (subSet c (t + 1))).toEmbedding
            (mergeStagePerm (b := bmBlockSize n α ε) π₀ gapOf) (bmBandWidth n α ε) := by rfl

/-- Canonical conversion `Equiv.Perm (Fin (subSet c K).card) → Equiv.Perm (Fin n)` using
`subSet_top c le_rfl`. -/
def permOfTop {n K : ℕ} (c : CoinSpace n K)
    (π : Equiv.Perm (Fin (subSet c K).card)) : Equiv.Perm (Fin n) :=
  have hcard : (subSet c K).card = n := by
    rw [subSet_top c le_rfl, Finset.card_univ, Fintype.card_fin]
  (Equiv.cast (congrArg Fin hcard)).symm.trans (π.trans (Equiv.cast (congrArg Fin hcard)))

theorem permOfTop_apply {n K : ℕ} (c : CoinSpace n K)
    (π : Equiv.Perm (Fin (subSet c K).card)) (i : Fin (subSet c K).card)
    (hcard : (subSet c K).card = n) :
    permOfTop c π (Equiv.cast (congrArg Fin hcard) i) =
      Equiv.cast (congrArg Fin hcard) (π i) := by
  unfold permOfTop
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]

/-- **Braverman–Mossel randomized adaptive query program (`theorem:mainbraverman`)**:
given coin flips `c : CoinSpace n (bmLevels n α)`, if `K = 0` (`n < 2 B`) solves `Fin n` directly
with `bandedRefineProg`; if `K ≥ 1` and `IsSizeGood n K c`, runs `stageProg α ε c K` and casts to
`Equiv.Perm (Fin n)`; otherwise aborts immediately with `1` (making `0` queries and `0` ops). -/
noncomputable def nswrAlgProg (n : ℕ) (α ε : ℝ) (c : CoinSpace n (bmLevels n α)) :
    QueryProg n (Equiv.Perm (Fin n)) :=
  if bmLevels n α = 0 then
    bandedRefineProg (Function.Embedding.refl (Fin n)) 1 n
  else if IsSizeGood n (bmLevels n α) c then
    (stageProg α ε c (bmLevels n α)).map (permOfTop c)
  else
    .ret 1

theorem nswrAlgProg_of_levels_zero {n : ℕ} {α ε : ℝ} (c : CoinSpace n (bmLevels n α))
    (hK : bmLevels n α = 0) :
    nswrAlgProg n α ε c = bandedRefineProg (Function.Embedding.refl (Fin n)) 1 n := by
  unfold nswrAlgProg; simp [hK]

theorem nswrAlgProg_of_sizeGood {n : ℕ} {α ε : ℝ} (c : CoinSpace n (bmLevels n α))
    (hK : bmLevels n α ≠ 0) (hgood : IsSizeGood n (bmLevels n α) c) :
    nswrAlgProg n α ε c = (stageProg α ε c (bmLevels n α)).map (permOfTop c) := by
  unfold nswrAlgProg; simp [hK, hgood]

/-- Explicit deterministic operation count (DP state transitions plus worst-case query depth) for
`nswrAlgProg n α ε c`. -/
noncomputable def nswrAlgOps (n : ℕ) (α ε : ℝ) (c : CoinSpace n (bmLevels n α)) : ℕ :=
  let K := bmLevels n α
  if K = 0 then
    dpDecompWork n n 0 (n - 1) + (nswrAlgProg n α ε c).maxQueries
  else if IsSizeGood n K c then
    dpDecompWork (subSet c 0).card (subSet c 0).card 0 ((subSet c 0).card - 1) +
      (∑ t : Fin K,
        dpDecompWork (subSet c (t.val + 1)).card (bmBandWidth n α ε) 0
          ((subSet c (t.val + 1)).card - 1)) +
      (nswrAlgProg n α ε c).maxQueries
  else 0

/-! ### Deterministic Query and Operation-Count Bounds -/

private theorem half_le_log_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hexp
  exact hlog2.trans (Real.log_le_log (by norm_num) h2)

private theorem bmBaseSize_le_real {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) :
    (bmBaseSize n α : ℝ) ≤ 10 * (α + 1) * Real.log (n : ℝ) := by
  have hlog : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le hn
  unfold bmBaseSize
  have hceil : (Nat.ceil ((α + 6) * Real.log (n : ℝ)) : ℝ) <
      (α + 6) * Real.log (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  push_cast
  nlinarith

private theorem bmBandWidth_le_real {n : ℕ} (hn : 2 ≤ n) {α ε : ℝ} (hα : 0 < α)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (bmBandWidth n α ε : ℝ) ≤ 500000 * (α + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) ∧
    (bmSearchSteps n α ε : ℝ) ≤ 300 * (α + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) := by
  have hlog : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le hn
  have hinv : (2 : ℝ) < ε⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hε0]; linarith
  have hinv2 : (4 : ℝ) ≤ ε⁻¹ ^ 2 := by nlinarith
  have hinv4 : (16 : ℝ) ≤ ε⁻¹ ^ 4 := by
    have : ε⁻¹ ^ 4 = (ε⁻¹ ^ 2) ^ 2 := by ring
    rw [this]; nlinarith
  have hinv2_le_inv4 : ε⁻¹ ^ 2 ≤ ε⁻¹ ^ 4 := by nlinarith
  have hD0 : (bmDispRadius n α ε : ℝ) ≤ 3300 * (α + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) := by
    unfold bmDispRadius
    rw [nswrDisplacementBound_eq]
    have hceil : (Nat.ceil (640 * (α + 4 + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ)) : ℝ) <
        640 * (α + 4 + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have ha5 : α + 4 + 1 ≤ 5 * (α + 1) := by linarith
    have h1 : (1 : ℝ) ≤ 100 * (α + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) := by
      have ha1 : (16 : ℝ) ≤ (α + 1) * ε⁻¹ ^ 4 := by nlinarith
      nlinarith
    push_cast
    nlinarith
  have hT : (bmSearchSteps n α ε : ℝ) ≤ 300 * (α + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) := by
    unfold bmSearchSteps
    have hceil : (Nat.ceil (32 * (α + 7) * ε⁻¹ ^ 2 * Real.log (n : ℝ)) : ℝ) <
        32 * (α + 7) * ε⁻¹ ^ 2 * Real.log (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have ha7 : α + 7 ≤ 7 * (α + 1) := by linarith
    have h1 : 32 * (α + 7) * ε⁻¹ ^ 2 * Real.log (n : ℝ) ≤
        224 * (α + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) := by
      have hnon : 0 ≤ 32 * Real.log (n : ℝ) := by positivity
      have hmul1 : (α + 7) * ε⁻¹ ^ 2 ≤ 7 * (α + 1) * ε⁻¹ ^ 4 := by nlinarith
      nlinarith
    have h9 : (9 : ℝ) ≤ 76 * (α + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) := by
      have ha1 : (16 : ℝ) ≤ (α + 1) * ε⁻¹ ^ 4 := by nlinarith
      nlinarith
    push_cast
    linarith
  have hb : (bmBlockSize n α ε : ℝ) ≤ 6700 * (α + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) := by
    unfold bmBlockSize
    push_cast
    have h1 : (1 : ℝ) ≤ 100 * (α + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) := by
      have ha1 : (16 : ℝ) ≤ (α + 1) * ε⁻¹ ^ 4 := by nlinarith
      nlinarith
    have hmax : max (2 * (bmDispRadius n α ε : ℝ)) (2 * (bmSearchSteps n α ε : ℝ)) ≤
        6600 * (α + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) := max_le (by linarith) (by linarith)
    linarith
  have hband : (bmBandWidth n α ε : ℝ) ≤ 500000 * (α + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) := by
    unfold bmBandWidth bmSparseLen
    push_cast
    have h4 : (4 : ℝ) ≤ 100 * (α + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) := by
      have ha1 : (16 : ℝ) ≤ (α + 1) * ε⁻¹ ^ 4 := by nlinarith
      nlinarith
    linarith
  exact ⟨hband, hT⟩

private theorem sum_subSet_card_le_of_isSizeGood {n K : ℕ} {c : CoinSpace n K}
    (hgood : IsSizeGood n K c) :
    (∑ t : Fin K, (subSet c (t.val + 1)).card) ≤ 8 * n := by
  have hreal : ((∑ t : Fin K, (subSet c (t.val + 1)).card : ℕ) : ℝ) ≤ 8 * (n : ℝ) := by
    rw [Nat.cast_sum]
    calc ∑ t : Fin K, ((subSet c (t.val + 1)).card : ℝ)
        ≤ ∑ t : Fin K, 4 * (n : ℝ) * (1 / 2 : ℝ) ^ (K - (t.val + 1)) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have ht := hgood ⟨t.val + 1, by omega⟩
          have htR : ((subSet c (t.val + 1)).card : ℝ) * (2 : ℝ) ^ (K - (t.val + 1)) ≤
              4 * (n : ℝ) := by exact_mod_cast ht
          rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ _)]
          exact htR
      _ = 4 * (n : ℝ) * ∑ t : Fin K, (1 / 2 : ℝ) ^ (K - 1 - t.val) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have heq : K - (t.val + 1) = K - 1 - t.val := by omega
          rw [heq]
      _ = 4 * (n : ℝ) * ∑ j : Fin K, (1 / 2 : ℝ) ^ j.val := by
          congr 1
          let eRev : Fin K ≃ Fin K := Fin.revPerm
          rw [← Equiv.sum_comp eRev]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          simp only [eRev, Fin.revPerm_apply, Fin.val_rev]
          omega
      _ ≤ 4 * (n : ℝ) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsum : ∑ j : Fin K, (1 / 2 : ℝ) ^ j.val = ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j :=
            Fin.sum_univ_eq_sum_range (fun j ↦ (1 / 2 : ℝ) ^ j) K
          rw [hsum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
          have heq : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K := by ring
          linarith
      _ = 8 * (n : ℝ) := by ring
  exact_mod_cast hreal

private theorem stageProg_maxQueries_le {n K : ℕ} (α ε : ℝ) (c : CoinSpace n K) :
    ∀ t : ℕ,
      (stageProg α ε c t).maxQueries ≤
        (subSet c 0).card * (subSet c 0).card +
        ((subSet c t).card - (subSet c 0).card) * (2 * bmSearchSteps n α ε) +
        (∑ r ∈ Finset.range t, 2 * bmBandWidth n α ε * (subSet c (r + 1)).card) := by
  intro t
  induction t with
  | zero =>
    unfold stageProg
    have h1 := (bandedRefineProg_maxQueries_le (subsetOrderEmb (subSet c 0)).toEmbedding 1
      (subSet c 0).card).2
    simp only [Nat.sub_self, zero_mul, Finset.range_zero, Finset.sum_empty, add_zero]
    exact h1
  | succ t ih =>
    unfold stageProg
    dsimp only
    set S₀ := subSet c t
    set S₁ := subSet c (t + 1)
    set newElems := (S₁ \ S₀).sort (· ≤ ·)
    have hlen_new : newElems.length = S₁.card - S₀.card := by
      rw [Finset.length_sort, Finset.card_sdiff_of_subset (subSet_mono c (Nat.le_succ t))]
    have hmono0 : (subSet c 0).card ≤ S₀.card :=
      Finset.card_le_card (subSet_mono c (Nat.zero_le t))
    have hmono1 : S₀.card ≤ S₁.card :=
      Finset.card_le_card (subSet_mono c (Nat.le_succ t))
    refine (QueryProg.maxQueries_bind_le _ _
      (B := newElems.length * (2 * bmSearchSteps n α ε) +
        2 * bmBandWidth n α ε * S₁.card) fun π₀ ↦ ?_).trans ?_
    · refine (QueryProg.maxQueries_bind_le _ _
        (B := 2 * bmBandWidth n α ε * S₁.card) fun gapOf ↦ ?_).trans ?_
      · exact (bandedRefineProg_maxQueries_le _ _ _).1
      · exact Nat.add_le_add_right (searchManyProg_maxQueries_le ε _ newElems) _
    · rw [Finset.sum_range_succ, hlen_new]
      have hdiff : (S₀.card - (subSet c 0).card) * (2 * bmSearchSteps n α ε) +
          (S₁.card - S₀.card) * (2 * bmSearchSteps n α ε) =
          (S₁.card - (subSet c 0).card) * (2 * bmSearchSteps n α ε) := by
        rw [← add_mul]; congr 1; omega
      dsimp only [S₀, S₁] at hdiff ⊢
      omega

/-- **Deterministic `O(n log n)` query bound for `nswrAlgProg`**: on every coin sample `c` and
every `n ≥ 2`, `α > 0`, `0 < ε < 1/2`, `nswrAlgProg` makes at most
`9000000 * (α + 1) * ε⁻¹ ^ 4 * n * Real.log n` pairwise queries. -/
theorem nswrAlgProg_maxQueries_le {n : ℕ} (hn : 2 ≤ n) {α ε : ℝ} (hα : 0 < α)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (c : CoinSpace n (bmLevels n α)) :
    ((nswrAlgProg n α ε c).maxQueries : ℝ) ≤
      9000000 * (α + 1) * ε⁻¹ ^ 4 * (n : ℝ) * Real.log (n : ℝ) := by
  have hB_le := bmBaseSize_le_real hn hα
  obtain ⟨hband_le, hT_le⟩ := bmBandWidth_le_real hn hα hε0 hε1
  have hinv4 : (16 : ℝ) ≤ ε⁻¹ ^ 4 := by
    have hinv : (2 : ℝ) < ε⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hε0]; linarith
    have hinv2 : (4 : ℝ) ≤ ε⁻¹ ^ 2 := by nlinarith
    have : ε⁻¹ ^ 4 = (ε⁻¹ ^ 2) ^ 2 := by ring
    rw [this]; nlinarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  unfold nswrAlgProg
  split_ifs with hK hgood
  · have hsmall : n < 2 * bmBaseSize n α := by
      by_contra hge
      push Not at hge
      have hlog_ge : 1 ≤ Nat.log 2 (n / bmBaseSize n α) := by
        have hq : 2 ≤ n / bmBaseSize n α :=
          (Nat.le_div_iff_mul_le (by unfold bmBaseSize; omega)).mpr (by omega)
        exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hq)
      have hK_eq : bmLevels n α = Nat.log 2 (n / bmBaseSize n α) := by
        unfold bmLevels
        have hnot : ¬n < 2 * bmBaseSize n α := by omega
        simp [hnot]
      omega
    have hq := (bandedRefineProg_maxQueries_le (Function.Embedding.refl (Fin n)) 1 n).2
    have hqR : ((bandedRefineProg (Function.Embedding.refl (Fin n)) 1 n).maxQueries : ℝ) ≤
        (n : ℝ) * (n : ℝ) := by exact_mod_cast hq
    have hnR : (n : ℝ) ≤ 2 * (bmBaseSize n α : ℝ) := by exact_mod_cast hsmall.le
    have hB_le_4 : (bmBaseSize n α : ℝ) ≤ 10 * (α + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ ε⁻¹ ^ 4 := by linarith
      nlinarith
    nlinarith
  · rw [QueryProg.maxQueries_map]
    have hstage := stageProg_maxQueries_le α ε c (bmLevels n α)
    have hsum_card := sum_subSet_card_le_of_isSizeGood hgood
    have hsum_eq : (∑ r ∈ Finset.range (bmLevels n α),
          2 * bmBandWidth n α ε * (subSet c (r + 1)).card) =
        2 * bmBandWidth n α ε * ∑ t : Fin (bmLevels n α), (subSet c (t.val + 1)).card := by
      rw [← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    have hge2B : 2 * bmBaseSize n α ≤ n := by
      by_contra hlt
      push Not at hlt
      have : bmLevels n α = 0 := by unfold bmLevels; simp [hlt]
      exact hK this
    have hS0_le : (subSet c 0).card ≤ 8 * bmBaseSize n α := by
      have h0 := hgood ⟨0, Nat.succ_pos _⟩
      dsimp only at h0
      rw [Nat.sub_zero] at h0
      have hK_eq : bmLevels n α = Nat.log 2 (n / bmBaseSize n α) := by
        unfold bmLevels
        have hnot : ¬n < 2 * bmBaseSize n α := by omega
        simp [hnot]
      have hlt_pow : n / bmBaseSize n α < 2 ^ (bmLevels n α + 1) := by
        rw [hK_eq]
        exact Nat.lt_pow_succ_log_self (by norm_num) _
      have hBpos : 0 < bmBaseSize n α := by unfold bmBaseSize; omega
      have hn_lt : n < 2 ^ (bmLevels n α + 1) * bmBaseSize n α := by
        have h1 := Nat.div_add_mod n (bmBaseSize n α)
        have h2 := Nat.mod_lt n hBpos
        have h3 : n / bmBaseSize n α + 1 ≤ 2 ^ (bmLevels n α + 1) := hlt_pow
        nlinarith
      have hpow_pos : 0 < 2 ^ bmLevels n α := by positivity
      have hmul : (subSet c 0).card * 2 ^ bmLevels n α ≤
          8 * bmBaseSize n α * 2 ^ bmLevels n α := by
        have hpow_succ : 2 ^ (bmLevels n α + 1) = 2 * 2 ^ bmLevels n α := by ring
        nlinarith
      exact Nat.le_of_mul_le_mul_right hmul hpow_pos
    have hS0_sq : (subSet c 0).card * (subSet c 0).card ≤ 32 * bmBaseSize n α * n := by
      nlinarith
    have htop : (subSet c (bmLevels n α)).card - (subSet c 0).card ≤ n := by
      have hle : (subSet c (bmLevels n α)).card ≤ n :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      omega
    have htot : (stageProg α ε c (bmLevels n α)).maxQueries ≤
        32 * bmBaseSize n α * n + n * (2 * bmSearchSteps n α ε) +
        16 * bmBandWidth n α ε * n := by
      have hband_mul : 2 * bmBandWidth n α ε *
            (∑ t : Fin (bmLevels n α), (subSet c (t.val + 1)).card) ≤
          16 * bmBandWidth n α ε * n := by
        calc 2 * bmBandWidth n α ε * (∑ t : Fin (bmLevels n α), (subSet c (t.val + 1)).card)
            ≤ 2 * bmBandWidth n α ε * (8 * n) := Nat.mul_le_mul_left _ hsum_card
          _ = 16 * bmBandWidth n α ε * n := by ring
      have hsearch_mul : ((subSet c (bmLevels n α)).card - (subSet c 0).card) *
            (2 * bmSearchSteps n α ε) ≤ n * (2 * bmSearchSteps n α ε) :=
        Nat.mul_le_mul_right _ htop
      omega
    have htotR : ((stageProg α ε c (bmLevels n α)).maxQueries : ℝ) ≤
        32 * (bmBaseSize n α : ℝ) * (n : ℝ) + (n : ℝ) * (2 * (bmSearchSteps n α ε : ℝ)) +
        16 * (bmBandWidth n α ε : ℝ) * (n : ℝ) := by exact_mod_cast htot
    have hB_le_4 : (bmBaseSize n α : ℝ) ≤ 10 * (α + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ ε⁻¹ ^ 4 := by linarith
      nlinarith
    nlinarith
  · simp only [QueryProg.maxQueries_ret, Nat.cast_zero]
    positivity

/-- **Deterministic `n^{O((α + 1) ε^{-4})}` operation-count bound for `nswrAlgOps`**:
on every coin sample `c` and every `n ≥ 2`, `α > 0`, `0 < ε < 1/2`, the total number of DP
transitions plus pairwise queries is bounded by `(n : ℝ) ^ (4100000 * (α + 1) * ε⁻¹ ^ 4)`. -/
theorem nswrAlgOps_le {n : ℕ} (hn : 2 ≤ n) {α ε : ℝ} (hα : 0 < α)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (c : CoinSpace n (bmLevels n α)) :
    (nswrAlgOps n α ε c : ℝ) ≤ (n : ℝ) ^ (4100000 * (α + 1) * ε⁻¹ ^ 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le hn
  have hinv4 : (16 : ℝ) ≤ ε⁻¹ ^ 4 := by
    have hinv : (2 : ℝ) < ε⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hε0]; linarith
    have hinv2 : (4 : ℝ) ≤ ε⁻¹ ^ 2 := by nlinarith
    have : ε⁻¹ ^ 4 = (ε⁻¹ ^ 2) ^ 2 := by ring
    rw [this]; nlinarith
  have hB_le := bmBaseSize_le_real hn hα
  obtain ⟨hband_le, _⟩ := bmBandWidth_le_real hn hα hε0 hε1
  have hq_le := nswrAlgProg_maxQueries_le hn hα hε0 hε1 c
  set Y : ℝ := (α + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ)
  have hY_ge : (8 : ℝ) ≤ Y := by dsimp only [Y]; nlinarith
  have hlog_le_Y : Real.log (n : ℝ) ≤ Y := by dsimp only [Y]; nlinarith
  have h2_le_exp : ∀ k : ℕ, ((2 ^ k : ℕ) : ℝ) ≤ Real.exp (k : ℝ) := fun k ↦ by
    push_cast
    calc (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) k
      _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hdp_bound_n : ∀ (m D : ℕ), m ≤ n →
      (dpDecompWork m D 0 (m - 1) : ℝ) ≤ 4 * (n : ℝ) * Real.exp (8 * (D : ℝ)) := by
    intro m D hmn
    have h1 := dpDecompWork_le m D 0 (m - 1)
    have h2 := dpDecompTreeNodes_le 0 (m - 1)
    have h3 : 2 * dpDecompTreeNodes 0 (m - 1) ≤ 4 * n := by omega
    have h4 : dpDecompWork m D 0 (m - 1) ≤ 4 * n * 2 ^ (8 * D) :=
      h1.trans (Nat.mul_le_mul_right _ h3)
    have h4R : (dpDecompWork m D 0 (m - 1) : ℝ) ≤ 4 * (n : ℝ) * ((2 ^ (8 * D) : ℕ) : ℝ) := by
      exact_mod_cast h4
    refine h4R.trans ?_
    have he := h2_le_exp (8 * D)
    rw [Nat.cast_mul, Nat.cast_ofNat] at he
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have h24 : (9000000 : ℝ) ≤ Real.exp 24 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow := pow_le_pow_left₀ (by norm_num) h2e 24
    rw [← Real.exp_nat_mul, mul_one] at hpow
    norm_num at hpow
    linarith [show (9000000 : ℝ) ≤ (2 : ℝ) ^ 24 by norm_num]
  have h4e : (4 : ℝ) ≤ Real.exp 2 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow := pow_le_pow_left₀ (by norm_num) h2e 2
    rw [← Real.exp_nat_mul, mul_one] at hpow
    norm_num at hpow
    linarith [show (4 : ℝ) ≤ (2 : ℝ) ^ 2 by norm_num]
  have hq_exp : ((nswrAlgProg n α ε c).maxQueries : ℝ) ≤ Real.exp (100 * Y) := by
    refine hq_le.trans ?_
    have h1 : 9000000 * (α + 1) * ε⁻¹ ^ 4 * (n : ℝ) * Real.log (n : ℝ) =
        9000000 * Y * (n : ℝ) := by dsimp only [Y]; ring
    rw [h1]
    have hY_exp : Y ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
    have hn_exp : (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
    calc 9000000 * Y * (n : ℝ)
        ≤ Real.exp 24 * Real.exp Y * Real.exp (Real.log (n : ℝ)) := by
          rw [← hn_exp]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h24 hY_exp (by positivity) (Real.exp_pos _).le) (by positivity)
      _ = Real.exp (24 + Y + Real.log (n : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (100 * Y) := Real.exp_le_exp.mpr (by linarith)
  have hrpow_eq : (n : ℝ) ^ (4100000 * (α + 1) * ε⁻¹ ^ 4) = Real.exp (4100000 * Y) := by
    rw [Real.rpow_def_of_pos hn_pos]; dsimp only [Y]; congr 1; ring
  rw [hrpow_eq]
  unfold nswrAlgOps
  dsimp only
  split_ifs with hK hgood
  · have hsmall : n < 2 * bmBaseSize n α := by
      by_contra hge
      push Not at hge
      have hlog_ge : 1 ≤ Nat.log 2 (n / bmBaseSize n α) := by
        have hq : 2 ≤ n / bmBaseSize n α :=
          (Nat.le_div_iff_mul_le (by unfold bmBaseSize; omega)).mpr (by omega)
        exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hq)
      have hK_eq : bmLevels n α = Nat.log 2 (n / bmBaseSize n α) := by
        unfold bmLevels
        have hnot : ¬n < 2 * bmBaseSize n α := by omega
        simp [hnot]
      omega
    have hdp := hdp_bound_n n n le_rfl
    have hn_le_Y : (n : ℝ) ≤ 20 * Y := by
      have hnR : (n : ℝ) ≤ 2 * (bmBaseSize n α : ℝ) := by exact_mod_cast hsmall.le
      dsimp only [Y]; nlinarith
    have hdp_exp : (dpDecompWork n n 0 (n - 1) : ℝ) ≤ Real.exp (200 * Y) := by
      refine hdp.trans ?_
      have hn_exp : (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
      calc 4 * (n : ℝ) * Real.exp (8 * (n : ℝ))
          ≤ Real.exp 2 * Real.exp (Real.log (n : ℝ)) * Real.exp (8 * (20 * Y)) := by
            rw [← hn_exp]
            exact mul_le_mul (mul_le_mul_of_nonneg_right h4e (by positivity))
              (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
        _ = Real.exp (2 + Real.log (n : ℝ) + 160 * Y) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (200 * Y) := Real.exp_le_exp.mpr (by linarith)
    push_cast
    calc (dpDecompWork n n 0 (n - 1) : ℝ) + ((nswrAlgProg n α ε c).maxQueries : ℝ)
        ≤ Real.exp (200 * Y) + Real.exp (100 * Y) := add_le_add hdp_exp hq_exp
      _ ≤ Real.exp 1 * Real.exp (200 * Y) := by
          have h1 : Real.exp (100 * Y) ≤ Real.exp (200 * Y) := Real.exp_le_exp.mpr (by linarith)
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          nlinarith [Real.exp_pos (200 * Y)]
      _ = Real.exp (1 + 200 * Y) := (Real.exp_add 1 (200 * Y)).symm
      _ ≤ Real.exp (4100000 * Y) := Real.exp_le_exp.mpr (by linarith)
  · have hge2B : 2 * bmBaseSize n α ≤ n := by
      by_contra hlt; push Not at hlt
      exact hK (by unfold bmLevels; simp [hlt])
    have hS0_le : (subSet c 0).card ≤ 8 * bmBaseSize n α := by
      have h0 := hgood ⟨0, Nat.succ_pos _⟩
      dsimp only at h0; rw [Nat.sub_zero] at h0
      have hK_eq : bmLevels n α = Nat.log 2 (n / bmBaseSize n α) := by
        unfold bmLevels
        have hnot : ¬n < 2 * bmBaseSize n α := by omega
        simp [hnot]
      have hlt_pow : n / bmBaseSize n α < 2 ^ (bmLevels n α + 1) := by
        rw [hK_eq]; exact Nat.lt_pow_succ_log_self (by norm_num) _
      have hBpos : 0 < bmBaseSize n α := by unfold bmBaseSize; omega
      have hn_lt : n < 2 ^ (bmLevels n α + 1) * bmBaseSize n α := by
        have h1 := Nat.div_add_mod n (bmBaseSize n α)
        have h2 := Nat.mod_lt n hBpos
        have h3 : n / bmBaseSize n α + 1 ≤ 2 ^ (bmLevels n α + 1) := hlt_pow
        nlinarith
      have hpow_pos : 0 < 2 ^ bmLevels n α := by positivity
      have hmul : (subSet c 0).card * 2 ^ bmLevels n α ≤
          8 * bmBaseSize n α * 2 ^ bmLevels n α := by
        have hpow_succ : 2 ^ (bmLevels n α + 1) = 2 * 2 ^ bmLevels n α := by ring
        nlinarith
      exact Nat.le_of_mul_le_mul_right hmul hpow_pos
    have hS0_le_n : (subSet c 0).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hdp0 : (dpDecompWork (subSet c 0).card (subSet c 0).card 0 ((subSet c 0).card - 1) : ℝ) ≤
        Real.exp (700 * Y) := by
      refine (hdp_bound_n _ _ hS0_le_n).trans ?_
      have hS0R : ((subSet c 0).card : ℝ) ≤ 80 * Y := by
        have h1 : ((subSet c 0).card : ℝ) ≤ 8 * (bmBaseSize n α : ℝ) := by exact_mod_cast hS0_le
        dsimp only [Y]; nlinarith
      have hn_exp : (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
      calc 4 * (n : ℝ) * Real.exp (8 * ((subSet c 0).card : ℝ))
          ≤ Real.exp 2 * Real.exp (Real.log (n : ℝ)) * Real.exp (8 * (80 * Y)) := by
            rw [← hn_exp]
            exact mul_le_mul (mul_le_mul_of_nonneg_right h4e (by positivity))
              (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
        _ = Real.exp (2 + Real.log (n : ℝ) + 640 * Y) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (700 * Y) := Real.exp_le_exp.mpr (by linarith)
    have hK_le_n : bmLevels n α ≤ n := by
      unfold bmLevels
      split_ifs
      · omega
      · exact (Nat.log_le_self 2 _).trans (Nat.div_le_self n _)
    have hdp_sum : (∑ t : Fin (bmLevels n α),
          (dpDecompWork (subSet c (t.val + 1)).card (bmBandWidth n α ε) 0
            ((subSet c (t.val + 1)).card - 1) : ℝ)) ≤
        Real.exp (4050000 * Y) := by
      have hterm : ∀ t : Fin (bmLevels n α),
          (dpDecompWork (subSet c (t.val + 1)).card (bmBandWidth n α ε) 0
            ((subSet c (t.val + 1)).card - 1) : ℝ) ≤
          4 * (n : ℝ) * Real.exp (8 * (bmBandWidth n α ε : ℝ)) := fun t ↦
        hdp_bound_n _ _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
      calc ∑ t : Fin (bmLevels n α),
              (dpDecompWork (subSet c (t.val + 1)).card (bmBandWidth n α ε) 0
                ((subSet c (t.val + 1)).card - 1) : ℝ)
          ≤ ∑ _t : Fin (bmLevels n α),
              4 * (n : ℝ) * Real.exp (8 * (bmBandWidth n α ε : ℝ)) :=
            Finset.sum_le_sum fun t _ ↦ hterm t
        _ = (bmLevels n α : ℝ) * (4 * (n : ℝ) * Real.exp (8 * (bmBandWidth n α ε : ℝ))) := by simp
        _ ≤ (n : ℝ) * (4 * (n : ℝ) * Real.exp (8 * (500000 * Y))) := by
            have hKR : (bmLevels n α : ℝ) ≤ (n : ℝ) := by exact_mod_cast hK_le_n
            exact mul_le_mul hKR (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by dsimp only [Y]; linarith)) (by positivity))
              (by positivity) (by positivity)
        _ ≤ Real.exp 2 * Real.exp (Real.log (n : ℝ)) * Real.exp (Real.log (n : ℝ)) *
              Real.exp (4000000 * Y) := by
            have hn_exp : (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
            rw [← hn_exp]
            have hrew : (n : ℝ) * (4 * (n : ℝ) * Real.exp (8 * (500000 * Y))) =
                4 * (n : ℝ) * (n : ℝ) * Real.exp (4000000 * Y) := by
              rw [show (8 : ℝ) * (500000 * Y) = 4000000 * Y by ring]
              ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h4e (by positivity)) (by positivity))
              (Real.exp_pos _).le
        _ = Real.exp (2 + Real.log (n : ℝ) + Real.log (n : ℝ) + 4000000 * Y) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp (4050000 * Y) := Real.exp_le_exp.mpr (by linarith)
    push_cast
    calc (dpDecompWork (subSet c 0).card (subSet c 0).card 0 ((subSet c 0).card - 1) : ℝ) +
          (∑ t : Fin (bmLevels n α),
            (dpDecompWork (subSet c (t.val + 1)).card (bmBandWidth n α ε) 0
              ((subSet c (t.val + 1)).card - 1) : ℝ)) +
          ((nswrAlgProg n α ε c).maxQueries : ℝ)
        ≤ Real.exp (700 * Y) + Real.exp (4050000 * Y) + Real.exp (100 * Y) :=
          add_le_add (add_le_add hdp0 hdp_sum) hq_exp
      _ ≤ 3 * Real.exp (4050000 * Y) := by
          have h1 : Real.exp (700 * Y) ≤ Real.exp (4050000 * Y) := Real.exp_le_exp.mpr (by linarith)
          have h2 : Real.exp (100 * Y) ≤ Real.exp (4050000 * Y) := Real.exp_le_exp.mpr (by linarith)
          linarith
      _ ≤ Real.exp 2 * Real.exp (4050000 * Y) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (2 + 4050000 * Y) := (Real.exp_add 2 _).symm
      _ ≤ Real.exp (4100000 * Y) := Real.exp_le_exp.mpr (by linarith)
  · simp only [Nat.cast_zero]
    exact (Real.exp_pos _).le

/-! ### Probabilistic Correctness Analysis (`theorem:mainbraverman`) -/

end Papers.arxiv_2502_00841
