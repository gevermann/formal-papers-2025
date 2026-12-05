module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabhat Tamrakar, Bismark Bimpong, S. K.
   Katiyar, Sayandip Pandit, Mrinal Kanti Roychowdhury, "Optimal Sets and Quantization Errors
   under Geometric Constraints for Discrete Distributions", arXiv:2507.07923v2,
   https://arxiv.org/abs/2507.07923v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_07923.Basic
public import Papers.arxiv_2507_07923.FiniteTriangle

/-!
# Constrained Quantization on the Equilateral Triangle Lateral Boundary (`arXiv:2507.07923v2`)

This module formalizes constrained quantization for general 7-point discrete probability
distributions `sevenPointMeasure w` supported on `{-3, -2, -1, 0, 1, 2, 3}` with positive
rational weights `w`, constrained to the union `triSet3 = triLeftSide (-3) 3 ∪ triRightSide (-3) 3`
of the two lateral sides of the equilateral triangle with base `[-3, 3]`.

## Main declarations

- `Papers.arxiv_2507_07923.triSet3`: lateral boundary `AC ∪ BC` with base `[-3, 3]`.
- `Papers.arxiv_2507_07923.triPtRat`: point on `triSet3` parameterized by `(side, t)`.
- `Papers.arxiv_2507_07923.triOptimalFinsetOfTuple`: finite codebook induced by `(side, mean)`
  pairs.
- `Papers.arxiv_2507_07923.triOptimalSets`: finite collection of constrained optimal codebooks.
- `Papers.arxiv_2507_07923.constrainedQuantizationError_triSet3`: exact `n`-th constrained
  quantization error on `triSet3` for `1 ≤ n ≤ 7`.
- `Papers.arxiv_2507_07923.isConstrainedOptimalSet_triSet3_iff`: exact characterization of all
  constrained optimal `n`-point sets on `triSet3`.
- `Papers.arxiv_2507_07923.card_triOptimalSets`: exact cardinality of the set of optimal
  `n`-point codebooks.

## Source correspondence

- `Pbt.tex` (Sections 3 and 4):
  - Equilateral triangle constraint: `\label{sub12}` (Propositions 3.2.1–3.2.8, Remark 3.2.9,
    Proposition 4.2.1).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_07923

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Geometry and parameterization of `triSet3` -/

/-- Lateral boundary `AC ∪ BC` of the equilateral triangle with base `[-3, 3]`. -/
def triSet3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  triLeftSide (-3) 3 ∪ triRightSide (-3) 3

/-- Definitional equation for `triSet3`. -/
theorem triSet3_def : triSet3 = triLeftSide (-3) 3 ∪ triRightSide (-3) 3 := rfl

/-- Parameterized point on `triSet3` corresponding to `(side, t) : Bool × ℚ`. -/
def triPtRat : Bool × ℚ → EuclideanSpace ℝ (Fin 2)
  | (false, q) => triLeftPt (-3) (q : ℝ)
  | (true, q) => triRightPt 3 (q : ℝ)

/-- Definitional equation for `triPtRat`. -/
theorem triPtRat_def (p : Bool × ℚ) :
    triPtRat p = if p.1 then triRightPt 3 (p.2 : ℝ) else triLeftPt (-3) (p.2 : ℝ) := by
  rcases p with ⟨_ | _, q⟩ <;> rfl

/-- Optimal finset `Finset (EuclideanSpace ℝ (Fin 2))` built from a tuple `ts : List (Bool × ℚ)`. -/
def triOptimalFinsetOfTuple (ts : List (Bool × ℚ)) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (ts.map triPtRat).toFinset

/-- Definitional equation for `triOptimalFinsetOfTuple`. -/
theorem triOptimalFinsetOfTuple_def (ts : List (Bool × ℚ)) :
    triOptimalFinsetOfTuple ts = (ts.map triPtRat).toFinset := rfl

/-- Finite set of all constrained optimal `n`-point sets on `triSet3` for `sevenPointMeasure w`. -/
def triOptimalSets (w : Fin 7 → ℚ) (n : ℕ) : Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
  ((triOptimalTuplesQ w n).map triOptimalFinsetOfTuple).toFinset

/-- Definitional equation for `triOptimalSets`. -/
theorem triOptimalSets_def (w : Fin 7 → ℚ) (n : ℕ) :
    triOptimalSets w n = ((triOptimalTuplesQ w n).map triOptimalFinsetOfTuple).toFinset := rfl

/-- Membership of `triPtRat p` in `triSet3` when `p.2 ∈ [-3, 3]`. -/
theorem triPtRat_mem_triSet3 {p : Bool × ℚ} (hp : p.2 ∈ Set.Icc (-3) 3) :
    triPtRat p ∈ triSet3 := by
  have h1 : (-3 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp.1
  have h2 : (p.2 : ℝ) ≤ 3 := by exact_mod_cast hp.2
  rcases p with ⟨_ | _, q⟩
  · exact Or.inl (triLeftPt_mem_triLeftSide h1 (by linarith))
  · exact Or.inr (triRightPt_mem_triRightSide (by linarith) h2)

/-- Strict monotonicity of `p ↦ (triPtRat p).ofLp 0` on `Bool × [-3, 3]` with respect to
`triPairLtQ`. -/
theorem triPtRat_ofLp_zero_strictMono {a b : Bool × ℚ} (ha : a.2 ∈ Set.Icc (-3) 3)
    (hb : b.2 ∈ Set.Icc (-3) 3) (hlt : triPairLtQ a b) :
    (triPtRat a).ofLp 0 < (triPtRat b).ofLp 0 := by
  have ha1 : (-3 : ℝ) ≤ (a.2 : ℝ) := by exact_mod_cast ha.1
  have ha2 : (a.2 : ℝ) ≤ 3 := by exact_mod_cast ha.2
  have hb1 : (-3 : ℝ) ≤ (b.2 : ℝ) := by exact_mod_cast hb.1
  have hb2 : (b.2 : ℝ) ≤ 3 := by exact_mod_cast hb.2
  rcases a with ⟨sa, qa⟩
  rcases b with ⟨sb, qb⟩
  rcases hlt with ⟨rfl, rfl⟩ | ⟨rfl, hq⟩
  · rw [triPtRat_def, triPtRat_def]; simp; linarith
  · have hqR : (qa : ℝ) < (qb : ℝ) := by exact_mod_cast hq
    cases sa <;> rw [triPtRat_def, triPtRat_def] <;> simp <;> linarith

private theorem exists_triRep_of_mem_triSet3 {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ triSet3) :
    ∃ (s : Bool) (t : ℝ),
      (if s then (-9 : ℝ) ≤ t ∧ t ≤ 3 else (-3 : ℝ) ≤ t ∧ t ≤ 9) ∧
      p = if s then triRightPt 3 t else triLeftPt (-3) t := by
  rcases hp with hpL | hpR
  · obtain ⟨t, ht, rfl⟩ := exists_eq_triLeftPt_of_mem hpL
    exact ⟨false, t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩
  · obtain ⟨t, ht, rfl⟩ := exists_eq_triRightPt_of_mem hpR
    exact ⟨true, t, ⟨by linarith [ht.1], ht.2⟩, rfl⟩

private theorem mem_triSet3_inj_ofLp_zero {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ triSet3) (hq : q ∈ triSet3) (hx : p.ofLp 0 = q.ofLp 0) : p = q := by
  rw [← mkPlane_ofLp p, ← mkPlane_ofLp q, mkPlane_eq_iff]
  refine ⟨hx, ?_⟩
  rcases hp with ⟨hp1, hp2, hp3⟩ | ⟨hp1, hp2, hp3⟩ <;>
    rcases hq with ⟨hq1, hq2, hq3⟩ | ⟨hq1, hq2, hq3⟩
  · rw [hp3, hq3, hx]
  · have : p.ofLp 0 = 0 := by linarith
    have : q.ofLp 0 = 0 := by linarith
    rw [hp3, hq3, ‹p.ofLp 0 = 0›, ‹q.ofLp 0 = 0›]; ring
  · have : p.ofLp 0 = 0 := by linarith
    have : q.ofLp 0 = 0 := by linarith
    rw [hp3, hq3, ‹p.ofLp 0 = 0›, ‹q.ofLp 0 = 0›]; ring
  · rw [hp3, hq3, hx]

private theorem sqDistReal_sub_sub_eq (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) (x y : ℝ) :
    (sqDistReal y p₁ - sqDistReal y p₂) - (sqDistReal x p₁ - sqDistReal x p₂) =
      2 * (p₂.ofLp 0 - p₁.ofLp 0) * (y - x) := by
  rw [sqDistReal_eq, sqDistReal_eq, sqDistReal_eq, sqDistReal_eq]; ring

/-! ### 2. Contiguous interval partitions and block quadratic identity -/

private structure IsValidTriPart (k lo total : ℕ) (minSide : Bool)
    (loFn lenFn : Fin k → ℕ) (sideFn : Fin k → Bool) : Prop where
  empty_eq : k = 0 → lo = total
  len_pos : ∀ i : Fin k, 1 ≤ lenFn i
  lo_zero : ∀ hk : 0 < k, loFn ⟨0, hk⟩ = lo
  lo_succ : ∀ (i : ℕ) (hi : i + 1 < k),
    loFn ⟨i + 1, hi⟩ = loFn ⟨i, by omega⟩ + lenFn ⟨i, by omega⟩
  lo_last : ∀ hk : 0 < k,
    loFn ⟨k - 1, by omega⟩ + lenFn ⟨k - 1, by omega⟩ = total
  side_zero : ∀ hk : 0 < k, minSide ≤ sideFn ⟨0, hk⟩
  side_succ : ∀ (i : ℕ) (hi : i + 1 < k),
    sideFn ⟨i, by omega⟩ ≤ sideFn ⟨i + 1, hi⟩

private theorem isValidTriPart_lo_add_len_le {k lo total : ℕ} {minSide : Bool}
    {loFn lenFn : Fin k → ℕ} {sideFn : Fin k → Bool}
    (hv : IsValidTriPart k lo total minSide loFn lenFn sideFn) :
    ∀ (i : ℕ) (hi : i < k), loFn ⟨i, hi⟩ + lenFn ⟨i, hi⟩ ≤ total := by
  intro i hi
  obtain ⟨r, hr⟩ : ∃ r : ℕ, i + r = k - 1 := ⟨k - 1 - i, by omega⟩
  induction r generalizing i with
  | zero =>
    have : i = k - 1 := by omega
    subst this; exact (hv.lo_last (by omega)).le
  | succ r ih =>
    have hi1 : i + 1 < k := by omega
    calc loFn ⟨i, hi⟩ + lenFn ⟨i, hi⟩
        = loFn ⟨i + 1, hi1⟩ := (hv.lo_succ i hi1).symm
      _ ≤ loFn ⟨i + 1, hi1⟩ + lenFn ⟨i + 1, hi1⟩ := Nat.le_add_right _ _
      _ ≤ total := ih (i + 1) hi1 (by omega)

private theorem isValidTriPart_disjoint {k lo total : ℕ} {minSide : Bool}
    {loFn lenFn : Fin k → ℕ} {sideFn : Fin k → Bool}
    (hv : IsValidTriPart k lo total minSide loFn lenFn sideFn) {i j : Fin k} (hij : i < j) :
    loFn i + lenFn i ≤ loFn j := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, i.1 + (d + 1) = j.1 := ⟨j.1 - i.1 - 1, by omega⟩
  induction d generalizing i with
  | zero =>
    have hi1 : i.1 + 1 < k := by omega
    have heq : (⟨i.1 + 1, hi1⟩ : Fin k) = j := Fin.ext (by omega)
    have hsucc := hv.lo_succ i.1 hi1
    have hi_eq : (⟨i.1, by omega⟩ : Fin k) = i := Fin.ext rfl
    rw [heq, hi_eq] at hsucc; exact hsucc.ge
  | succ d ih =>
    have hi1 : i.1 + 1 < k := by omega
    have hsucc := hv.lo_succ i.1 hi1
    have hi_eq : (⟨i.1, by omega⟩ : Fin k) = i := Fin.ext rfl
    rw [hi_eq] at hsucc
    let iNext : Fin k := ⟨i.1 + 1, hi1⟩
    have h1 : iNext < j := Fin.lt_def.2 (by dsimp [iNext]; omega)
    have h2 : iNext.1 + (d + 1) = j.1 := by dsimp [iNext]; omega
    exact hsucc.ge.trans ((Nat.le_add_right _ _).trans (@ih iNext h1 h2))

private theorem isValidTriPart_side_mono {k lo total : ℕ} {minSide : Bool}
    {loFn lenFn : Fin k → ℕ} {sideFn : Fin k → Bool}
    (hv : IsValidTriPart k lo total minSide loFn lenFn sideFn) {i j : Fin k} (hij : i ≤ j) :
    sideFn i ≤ sideFn j := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, i.1 + d = j.1 := ⟨j.1 - i.1, by omega⟩
  induction d generalizing i with
  | zero =>
    have : i = j := Fin.ext (by omega)
    subst this; exact le_rfl
  | succ d ih =>
    have hi1 : i.1 + 1 < k := by omega
    have hsucc := hv.side_succ i.1 hi1
    have hi_eq : (⟨i.1, by omega⟩ : Fin k) = i := Fin.ext rfl
    rw [hi_eq] at hsucc
    let iNext : Fin k := ⟨i.1 + 1, hi1⟩
    have h1 : iNext ≤ j := Fin.le_def.2 (by dsimp [iNext]; omega)
    have h2 : iNext.1 + d = j.1 := by dsimp [iNext]; omega
    exact hsucc.trans (@ih iNext h1 h2)

private theorem isValidTriPart_tail {k lo total : ℕ} {minSide : Bool}
    {loFn lenFn : Fin (k + 1) → ℕ} {sideFn : Fin (k + 1) → Bool}
    (hv : IsValidTriPart (k + 1) lo total minSide loFn lenFn sideFn) :
    IsValidTriPart k (lo + lenFn 0) total (sideFn 0)
      (fun i : Fin k ↦ loFn i.succ) (fun i : Fin k ↦ lenFn i.succ)
      (fun i : Fin k ↦ sideFn i.succ) where
  empty_eq hk := by
    subst hk
    have h0 : loFn 0 = lo := hv.lo_zero (by omega)
    have hlast := hv.lo_last (by omega)
    have h1 : (⟨0 + 1 - 1, by omega⟩ : Fin 1) = 0 := Fin.ext rfl
    rw [h1, h0] at hlast; exact hlast
  len_pos i := hv.len_pos i.succ
  lo_zero hk := by
    have h0 : loFn 0 = lo := hv.lo_zero (by omega)
    have hs := hv.lo_succ 0 (by omega)
    have h0' : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext rfl
    rw [h0', h0] at hs; exact hs
  lo_succ i hi := hv.lo_succ (i + 1) (by omega)
  lo_last hk := by
    have hlast := hv.lo_last (by omega)
    have hlast_eq : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = (⟨k - 1, by omega⟩ : Fin k).succ :=
      Fin.ext (by simp; omega)
    rw [hlast_eq] at hlast; exact hlast
  side_zero hk := hv.side_succ 0 (by omega)
  side_succ i hi := hv.side_succ (i + 1) (by omega)

private theorem isValidTriPart_cons {k lo total len : ℕ} {minSide s : Bool}
    (hs : minSide ≤ s) (hlen : 1 ≤ len)
    {loFn lenFn : Fin k → ℕ} {sideFn : Fin k → Bool}
    (hv : IsValidTriPart k (lo + len) total s loFn lenFn sideFn) :
    IsValidTriPart (k + 1) lo total minSide
      (Fin.cons lo loFn) (Fin.cons len lenFn) (Fin.cons s sideFn) where
  empty_eq hk := Nat.noConfusion hk
  len_pos i := Fin.cases hlen hv.len_pos i
  lo_zero _ := rfl
  lo_succ i hi := by
    rcases i with _ | i
    · exact hv.lo_zero (Nat.succ_lt_succ_iff.1 hi)
    · exact hv.lo_succ i (Nat.succ_lt_succ_iff.1 hi)
  lo_last _ := by
    rcases k with _ | k
    · exact (Nat.add_zero _).trans (hv.empty_eq rfl)
    · exact hv.lo_last (Nat.zero_lt_succ k)
  side_zero _ := hs
  side_succ i hi := by
    rcases i with _ | i
    · exact hv.side_zero (Nat.succ_lt_succ_iff.1 hi)
    · exact hv.side_succ i (Nat.succ_lt_succ_iff.1 hi)

private theorem mem_range'_one_iff {x m : ℕ} : x ∈ List.range' 1 m ↔ 1 ≤ x ∧ x ≤ m := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; simp only [Nat.one_mul]; omega
  · rintro ⟨h1, hm⟩; exact ⟨x - 1, by omega, by simp only [Nat.one_mul]; omega⟩

private theorem sum_fin7_eq_sum_Ico {M : Type*} [AddCommMonoid M] (f : Fin 7 → M) :
    (∑ i : Fin 7, f i) = ∑ m ∈ Finset.Ico 0 7, if h : m < 7 then f ⟨m, h⟩ else 0 := by
  have hIco : Finset.Ico 0 7 = (Finset.univ : Finset (Fin 7)).map Fin.valEmbedding := by decide
  rw [hIco, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private theorem mem_triEnumPartitionsAux_iff (w : Fin 7 → ℚ) (k lo total : ℕ) (minSide : Bool)
    (p : ℚ × List (Bool × ℚ)) :
    p ∈ triEnumPartitionsAux w k lo total minSide ↔
      ∃ (loFn lenFn : Fin k → ℕ) (sideFn : Fin k → Bool),
        IsValidTriPart k lo total minSide loFn lenFn sideFn ∧
        p.1 = ∑ i : Fin k, triBlockErrQ w (loFn i) (lenFn i) (sideFn i) ∧
        p.2 = List.ofFn fun i : Fin k ↦ (sideFn i, triBlockMeanQ w (loFn i) (lenFn i)) := by
  induction k generalizing lo minSide p with
  | zero =>
    rw [triEnumPartitionsAux_zero]
    by_cases hlt : lo = total
    · subst hlt
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, ⟨fun _ ↦ rfl, fun i ↦ i.elim0,
          fun hk ↦ by omega, fun i hi ↦ by omega, fun hk ↦ by omega,
          fun hk ↦ by omega, fun i hi ↦ by omega⟩, by simp, by simp⟩
      · rintro ⟨_, _, _, _, hp1, hp2⟩
        ext <;> simp [hp1, hp2]
    · simp only [beq_iff_eq, hlt, ↓reduceIte, List.not_mem_nil, false_iff, not_exists, not_and]
      intro _ _ _ hv _ _
      exact hlt (hv.empty_eq rfl)
  | succ k ih =>
    rw [triEnumPartitionsAux_succ]
    simp only [List.mem_flatMap, List.mem_map, mem_range'_one_iff]
    constructor
    · rintro ⟨s, hs, len, hlen, q, hq, rfl⟩
      have hminS : minSide ≤ s := by cases minSide <;> simp_all
      rcases (ih (lo + len) s q).1 hq with ⟨loFn, lenFn, sideFn, hv, hq1, hq2⟩
      refine ⟨Fin.cons lo loFn, Fin.cons len lenFn, Fin.cons s sideFn,
        isValidTriPart_cons hminS hlen.1 hv, ?_, ?_⟩
      · rw [Fin.sum_univ_succ, hq1]; rfl
      · rw [List.ofFn_succ, hq2]; rfl
    · rintro ⟨loFn, lenFn, sideFn, hv, hp1, hp2⟩
      have hle_tot : lenFn 0 ≤ total - lo := by
        have h0 := hv.lo_zero (by omega)
        have hle := isValidTriPart_lo_add_len_le hv 0 (by omega)
        have h0_eq : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext rfl
        rw [h0_eq] at h0 hle; omega
      have hs : sideFn 0 ∈ if minSide then [true] else [false, true] := by
        have hminS := hv.side_zero (by omega)
        have h0_eq : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext rfl
        rw [h0_eq] at hminS
        cases minSide <;> cases hsf : sideFn 0 <;> rw [hsf] at hminS <;>
          revert hminS <;> decide
      refine ⟨sideFn 0, hs, lenFn 0, ⟨hv.len_pos 0, hle_tot⟩,
        (∑ i : Fin k, triBlockErrQ w (loFn i.succ) (lenFn i.succ) (sideFn i.succ),
          List.ofFn fun i : Fin k ↦
            (sideFn i.succ, triBlockMeanQ w (loFn i.succ) (lenFn i.succ))),
        (ih (lo + lenFn 0) (sideFn 0) _).2 ⟨_, _, _, isValidTriPart_tail hv, rfl, rfl⟩, ?_⟩
      have h0 : loFn 0 = lo := hv.lo_zero (by omega)
      ext
      · simp only [hp1, Fin.sum_univ_succ, h0]
      · simp only [hp2, List.ofFn_succ, h0]

private theorem sum_partition_Ico {M : Type*} [AddCommMonoid M] {k lo total : ℕ}
    {minSide : Bool} {loFn lenFn : Fin k → ℕ} {sideFn : Fin k → Bool}
    (hv : IsValidTriPart k lo total minSide loFn lenFn sideFn) (g : ℕ → M) :
    (∑ r : Fin k, ∑ i ∈ Finset.Ico (loFn r) (loFn r + lenFn r), g i) =
      ∑ i ∈ Finset.Ico lo total, g i := by
  induction k generalizing lo minSide with
  | zero => simp [hv.empty_eq rfl]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have h0 : loFn 0 = lo := hv.lo_zero (by omega)
    have hle : lo + lenFn 0 ≤ total := by
      have := isValidTriPart_lo_add_len_le hv 0 (by omega)
      have heq : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext rfl
      rw [heq, h0] at this; exact this
    rw [h0, ih (isValidTriPart_tail hv)]
    exact Finset.sum_Ico_consecutive g (Nat.le_add_right lo (lenFn 0)) hle

private theorem triBlockWeightQ_pos (w : Fin 7 → ℚ) (hw_pos : ∀ i, 0 < w i)
    {lo len : ℕ} (hlen : 1 ≤ len) (htot : lo + len ≤ 7) :
    0 < triBlockWeightQ w lo len := by
  rw [triBlockWeightQ_def]
  refine lt_of_lt_of_le (by simp [show lo < 7 by omega, hw_pos])
    (Finset.single_le_sum (fun m _ ↦ ?_) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩))
  split_ifs with hm
  · exact (hw_pos ⟨m, hm⟩).le
  · exact le_rfl

private theorem triBlockMeanQ_mem_Icc (w : Fin 7 → ℚ) (hw_pos : ∀ i, 0 < w i)
    {lo len : ℕ} (hlen : 1 ≤ len) (htot : lo + len ≤ 7) :
    triBlockMeanQ w lo len ∈ Set.Icc (-3) 3 := by
  have hW : 0 < triBlockWeightQ w lo len := triBlockWeightQ_pos w hw_pos hlen htot
  rw [Set.mem_Icc, triBlockMeanQ_def, le_div_iff₀ hW, div_le_iff₀ hW,
    triBlockSum1Q_def, triBlockWeightQ_def, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun m _ ↦ ?_, Finset.sum_le_sum fun m _ ↦ ?_⟩ <;>
    by_cases hm : m < 7
  · simp only [hm, ↓reduceDIte]
    exact (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_left (sevenPointXQ_mem_Icc ⟨m, hm⟩).1 (hw_pos ⟨m, hm⟩).le)
  · simp [hm]
  · simp only [hm, ↓reduceDIte]
    exact (mul_le_mul_of_nonneg_left (sevenPointXQ_mem_Icc ⟨m, hm⟩).2
      (hw_pos ⟨m, hm⟩).le).trans_eq (mul_comm _ _)
  · simp [hm]

private theorem triBlockMeanQ_strictMono (w : Fin 7 → ℚ) (hw_pos : ∀ i, 0 < w i)
    {lo₁ len₁ lo₂ len₂ : ℕ} (hlen₁ : 1 ≤ len₁) (hlen₂ : 1 ≤ len₂)
    (hdisj : lo₁ + len₁ ≤ lo₂) (htot : lo₂ + len₂ ≤ 7) :
    triBlockMeanQ w lo₁ len₁ < triBlockMeanQ w lo₂ len₂ := by
  have hW₁ : 0 < triBlockWeightQ w lo₁ len₁ := triBlockWeightQ_pos w hw_pos hlen₁ (by omega)
  have hW₂ : 0 < triBlockWeightQ w lo₂ len₂ := triBlockWeightQ_pos w hw_pos hlen₂ htot
  have hlo₂7 : lo₂ < 7 := by omega
  let piv : ℚ := sevenPointXQ ⟨lo₂, hlo₂7⟩
  have hlt1 : triBlockSum1Q w lo₁ len₁ < piv * triBlockWeightQ w lo₁ len₁ := by
    rw [triBlockSum1Q_def, triBlockWeightQ_def, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun m hm ↦ ?_) ⟨lo₁, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩, ?_⟩
    · have hmlt : m < lo₂ := (Finset.mem_Ico.1 hm).2.trans_le hdisj
      have hm7 : m < 7 := by omega
      simp only [hm7, ↓reduceDIte]
      exact (mul_lt_mul_of_pos_left
        (strictMono_sevenPointXQ (Fin.mk_lt_mk.2 hmlt)) (hw_pos ⟨m, hm7⟩)).le.trans_eq
        (mul_comm _ _)
    · have hmlt : lo₁ < lo₂ := by omega
      have hlo₁7 : lo₁ < 7 := by omega
      simp only [hlo₁7, ↓reduceDIte]
      exact (mul_lt_mul_of_pos_left
        (strictMono_sevenPointXQ (Fin.mk_lt_mk.2 hmlt)) (hw_pos ⟨lo₁, hlo₁7⟩)).trans_eq
        (mul_comm _ _)
  have hle2 : piv * triBlockWeightQ w lo₂ len₂ ≤ triBlockSum1Q w lo₂ len₂ := by
    rw [triBlockSum1Q_def, triBlockWeightQ_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hmge : lo₂ ≤ m := (Finset.mem_Ico.1 hm).1
    have hmlt7 : m < 7 := (Finset.mem_Ico.1 hm).2.trans_le htot
    simp only [hmlt7, ↓reduceDIte]
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left
      (strictMono_sevenPointXQ.monotone (Fin.mk_le_mk.2 hmge)) (hw_pos ⟨m, hmlt7⟩).le)
  rw [triBlockMeanQ_def, triBlockMeanQ_def, div_lt_div_iff₀ hW₁ hW₂]
  nlinarith

private theorem sum_triBlock_sqDistReal (w : Fin 7 → ℚ) (hw_pos : ∀ i, 0 < w i)
    {lo len : ℕ} (hlen : 1 ≤ len) (htot : lo + len ≤ 7) (s : Bool) (t : ℝ) :
    (∑ m ∈ Finset.Ico lo (lo + len),
      if h : m < 7 then
        (w ⟨m, h⟩ : ℝ) *
          sqDistReal (sevenPointX ⟨m, h⟩) (if s then triRightPt 3 t else triLeftPt (-3) t)
      else 0) =
      (triBlockErrQ w lo len s : ℝ) +
        (1 / 4) * (triBlockWeightQ w lo len : ℝ) *
          ((triBlockMeanQ w lo len : ℝ) - t) ^ 2 := by
  let S : Finset ℕ := Finset.Ico lo (lo + len)
  have hW_pos : (0 : ℝ) < (triBlockWeightQ w lo len : ℝ) := by
    exact_mod_cast triBlockWeightQ_pos w hw_pos hlen htot
  have hW_ne : (triBlockWeightQ w lo len : ℝ) ≠ 0 := hW_pos.ne'
  let wR : ℕ → ℝ := fun m ↦ if h : m < 7 then (w ⟨m, h⟩ : ℝ) else 0
  let xR : ℕ → ℝ := fun m ↦ if h : m < 7 then sevenPointX ⟨m, h⟩ else 0
  have hsumW : ∑ m ∈ S, wR m = (triBlockWeightQ w lo len : ℝ) := by
    rw [triBlockWeightQ_def]; push_cast
    exact Finset.sum_congr rfl fun m _ ↦ by by_cases hm : m < 7 <;> simp [wR, hm]
  have hsum1 : ∑ m ∈ S, wR m * xR m = (triBlockSum1Q w lo len : ℝ) := by
    rw [triBlockSum1Q_def]; push_cast
    exact Finset.sum_congr rfl fun m _ ↦ by by_cases hm : m < 7 <;> simp [wR, xR, hm]
  have hsum2 : ∑ m ∈ S, wR m * xR m ^ 2 = (triBlockSum2Q w lo len : ℝ) := by
    rw [triBlockSum2Q_def]; push_cast
    exact Finset.sum_congr rfl fun m _ ↦ by by_cases hm : m < 7 <;> simp [wR, xR, hm]
  have hmean : (∑ m ∈ S, wR m * xR m) / (∑ m ∈ S, wR m) = (triBlockMeanQ w lo len : ℝ) := by
    rw [hsum1, hsumW, triBlockMeanQ_def]; push_cast; rfl
  have hpar := sum_weighted_sq_sub_eq S wR xR (hsumW ▸ hW_ne) t
  rw [hmean] at hpar
  have hsub_sq : (∑ m ∈ S, wR m * (xR m - (triBlockMeanQ w lo len : ℝ)) ^ 2) =
      (triBlockSum2Q w lo len : ℝ) -
        2 * (triBlockMeanQ w lo len : ℝ) * (triBlockSum1Q w lo len : ℝ) +
        (triBlockMeanQ w lo len : ℝ) ^ 2 * (triBlockWeightQ w lo len : ℝ) := by
    have hexp : ∀ m ∈ S, wR m * (xR m - (triBlockMeanQ w lo len : ℝ)) ^ 2 =
        wR m * xR m ^ 2 - 2 * (triBlockMeanQ w lo len : ℝ) * (wR m * xR m) +
          (triBlockMeanQ w lo len : ℝ) ^ 2 * wR m := fun m _ ↦ by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum2, hsum1, hsumW]
  cases s
  · have hplus3 : (∑ m ∈ S, wR m * (xR m + 3) ^ 2) =
        (triBlockSum2Q w lo len : ℝ) + 6 * (triBlockSum1Q w lo len : ℝ) +
          9 * (triBlockWeightQ w lo len : ℝ) := by
      have hexp : ∀ m ∈ S, wR m * (xR m + 3) ^ 2 =
          wR m * xR m ^ 2 + 6 * (wR m * xR m) + 9 * wR m := fun m _ ↦ by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hsum2, hsum1, hsumW]
    have hlhs : (∑ m ∈ Finset.Ico lo (lo + len),
        if h : m < 7 then (w ⟨m, h⟩ : ℝ) * sqDistReal (sevenPointX ⟨m, h⟩) (triLeftPt (-3) t)
        else 0) = (1 / 4) * (∑ m ∈ S, wR m * (xR m - t) ^ 2) +
          (3 / 4) * ((triBlockSum2Q w lo len : ℝ) + 6 * (triBlockSum1Q w lo len : ℝ) +
            9 * (triBlockWeightQ w lo len : ℝ)) := by
      rw [← hplus3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m < 7
      · simp [wR, xR, hm, sqDistReal_triLeftPt]; ring
      · simp [wR, xR, hm]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hlhs, hpar, hsub_sq, hsumW, triBlockErrQ_def]
    simp only [Bool.false_eq_true, ↓reduceIte, triBlockMeanQ_def]
    push_cast; field_simp [hW_ne]; ring
  · have hsub3 : (∑ m ∈ S, wR m * (3 - xR m) ^ 2) =
        (triBlockSum2Q w lo len : ℝ) - 6 * (triBlockSum1Q w lo len : ℝ) +
          9 * (triBlockWeightQ w lo len : ℝ) := by
      have hexp : ∀ m ∈ S, wR m * (3 - xR m) ^ 2 =
          wR m * xR m ^ 2 - 6 * (wR m * xR m) + 9 * wR m := fun m _ ↦ by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hsum2, hsum1, hsumW]
    have hlhs : (∑ m ∈ Finset.Ico lo (lo + len),
        if h : m < 7 then (w ⟨m, h⟩ : ℝ) * sqDistReal (sevenPointX ⟨m, h⟩) (triRightPt 3 t)
        else 0) = (1 / 4) * (∑ m ∈ S, wR m * (xR m - t) ^ 2) +
          (3 / 4) * ((triBlockSum2Q w lo len : ℝ) - 6 * (triBlockSum1Q w lo len : ℝ) +
            9 * (triBlockWeightQ w lo len : ℝ)) := by
      rw [← hsub3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m < 7
      · simp [wR, xR, hm, sqDistReal_triRightPt]; ring
      · simp [wR, xR, hm]
    simp only [↓reduceIte]
    rw [hlhs, hpar, hsub_sq, hsumW, triBlockErrQ_def]
    simp only [↓reduceIte, triBlockMeanQ_def]
    push_cast; field_simp [hW_ne]; ring

/-! ### 3. Monotone interval decomposition and strict antitonicity of `triMinErrQ` -/

private theorem strictMono_fin_le_val {m K : ℕ} (g : Fin m → Fin K)
    (hg : ∀ i j : Fin m, i < j → g i < g j) : ∀ r : Fin m, r.1 ≤ (g r).1 := by
  rcases m with _ | m
  · intro r; exact r.elim0
  · intro r
    induction r using Fin.induction with
    | zero => exact Nat.zero_le _
    | @succ r ih =>
      have hlt_r := hg r.castSucc r.succ Fin.castSucc_lt_succ
      have h1 : r.castSucc.1 = r.1 := Fin.val_castSucc r
      have h2 : r.succ.1 = r.1 + 1 := Fin.val_succ r
      omega

private theorem exists_monotone_interval_partition (N : ℕ) (hN : 1 ≤ N) {K : ℕ}
    (f : Fin N → Fin K) (hf : ∀ i₁ i₂ : Fin N, i₁ ≤ i₂ → f i₁ ≤ f i₂) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ K ∧
      ∃ (loFn lenFn : Fin m → ℕ) (gFn : Fin m → Fin K),
        IsValidTriPart m 0 N false loFn lenFn (fun _ ↦ false) ∧
        (∀ i j : Fin m, i < j → gFn i < gFn j) ∧
        ∀ (r : Fin m) (x : ℕ) (hx : x < N),
          x ∈ Finset.Ico (loFn r) (loFn r + lenFn r) → f ⟨x, hx⟩ = gFn r := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · exact ⟨1, le_rfl, (by have := (f ⟨0, by omega⟩).isLt; omega), (fun _ : Fin 1 ↦ 0),
        (fun _ : Fin 1 ↦ 1), (fun _ : Fin 1 ↦ f ⟨0, by omega⟩),
        { empty_eq := fun hk ↦ by omega, len_pos := fun _ ↦ le_rfl, lo_zero := fun _ ↦ rfl,
          lo_succ := fun i hi ↦ by omega, lo_last := fun _ ↦ rfl, side_zero := fun _ ↦ le_rfl,
          side_succ := fun i hi ↦ by omega },
        fun i j hij ↦ by omega, fun _ x hx _ ↦ congrArg f (Fin.ext (by omega))⟩
    · obtain ⟨m, hm1, hmK, loFn, lenFn, gFn, hv, hg, hval⟩ :=
        ih (by omega)
          (fun i : Fin (n + 1) ↦ f ⟨i.1, by omega⟩)
          (fun i₁ i₂ hle ↦ hf ⟨i₁.1, by omega⟩ ⟨i₂.1, by omega⟩ hle)
      have hlast_lt : m - 1 < m := by omega
      let lastIdx : Fin m := ⟨m - 1, hlast_lt⟩
      have hlast_eq : loFn lastIdx + lenFn lastIdx = n + 1 := hv.lo_last hm1
      have hgn_eq : f ⟨n, by omega⟩ = gFn lastIdx := by
        have hlen_pos := hv.len_pos lastIdx
        exact hval lastIdx n (by omega) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      have hle_next : gFn lastIdx ≤ f ⟨n + 1, by omega⟩ :=
        hgn_eq ▸ hf ⟨n, by omega⟩ ⟨n + 1, by omega⟩ (Fin.mk_le_mk.2 (by omega))
      rcases eq_or_lt_of_le hle_next with heq | hlt
      · refine ⟨m, hm1, hmK, loFn,
          (fun r : Fin m ↦ if r = lastIdx then lenFn r + 1 else lenFn r), gFn,
          { empty_eq := fun hk ↦ by omega
            len_pos := fun r ↦ by split_ifs <;> have := hv.len_pos r <;> omega
            lo_zero := hv.lo_zero
            lo_succ := fun i hi ↦ by
              have hne : (⟨i, by omega⟩ : Fin m) ≠ lastIdx :=
                Fin.ne_of_lt (by change i < m - 1; omega)
              simp only [hne, ↓reduceIte, hv.lo_succ i hi]
            lo_last := fun _ ↦ by
              change loFn lastIdx +
                (if lastIdx = lastIdx then lenFn lastIdx + 1 else lenFn lastIdx) = n + 2
              simp only [↓reduceIte]; omega
            side_zero := fun _ ↦ le_rfl
            side_succ := fun _ _ ↦ le_rfl },
          hg, fun r x hx hxmem ↦ ?_⟩
        by_cases hr : r = lastIdx
        · subst hr
          simp only [↓reduceIte, Finset.mem_Ico] at hxmem
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hxmem.2) with hxlt | hxn1
          · exact hval lastIdx x (hlast_eq ▸ hxlt) (Finset.mem_Ico.2 ⟨hxmem.1, hxlt⟩)
          · exact (congrArg f (Fin.ext (hxn1.trans hlast_eq))).trans heq.symm
        · simp only [hr, ↓reduceIte] at hxmem
          have hr1 : r.1 < m - 1 := Nat.lt_of_le_of_ne (Nat.le_pred_of_lt r.isLt)
            (fun h ↦ hr (Fin.ext h))
          have hrlt : r < lastIdx := Fin.lt_def.2 hr1
          have hdisj : loFn r + lenFn r ≤ loFn lastIdx := isValidTriPart_disjoint hv hrlt
          have hlo_last : loFn lastIdx ≤ n + 1 := Nat.le_of_add_right_le hlast_eq.le
          have hx_lt : x < loFn r + lenFn r := (Finset.mem_Ico.1 hxmem).2
          have hlt_n1 : x < n + 1 := by omega
          exact hval r x hlt_n1 hxmem
      · have hg_ge := strictMono_fin_le_val gFn hg lastIdx
        have hmK' : m + 1 ≤ K := by
          have h1 : m - 1 ≤ (gFn lastIdx).1 := hg_ge
          have h2 := Fin.lt_def.1 hlt
          have h3 := (f ⟨n + 1, by omega⟩).isLt
          omega
        refine ⟨m + 1, by omega, hmK', Fin.snoc loFn (n + 1), Fin.snoc lenFn 1,
          Fin.snoc gFn (f ⟨n + 1, by omega⟩),
          { empty_eq := fun hk ↦ by omega
            len_pos := Fin.lastCases (by simp) fun r ↦ by simpa using hv.len_pos r
            lo_zero := fun _ ↦ by
              have hk0 : (⟨0, by omega⟩ : Fin (m + 1)) = (⟨0, hm1⟩ : Fin m).castSucc := rfl
              rw [hk0, Fin.snoc_castSucc, hv.lo_zero hm1]
            lo_succ := fun i hi ↦ by
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hi) with him | hilt
              · have hi1 : (⟨i + 1, hi⟩ : Fin (m + 1)) = Fin.last m := Fin.ext him
                have hi0 : (⟨i, by omega⟩ : Fin (m + 1)) = lastIdx.castSucc :=
                  Fin.ext (by change i = m - 1; omega)
                rw [hi1, hi0, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_castSucc, hlast_eq]
              · have hi1 : (⟨i + 1, hi⟩ : Fin (m + 1)) =
                    (⟨i + 1, hilt⟩ : Fin m).castSucc := rfl
                have hi0 : (⟨i, by omega⟩ : Fin (m + 1)) =
                    (⟨i, by omega⟩ : Fin m).castSucc := rfl
                rw [hi1, hi0, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
                  hv.lo_succ i hilt]
            lo_last := fun _ ↦ by
              have hlast1 : (⟨(m + 1) - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp
              rw [hlast1, Fin.snoc_last, Fin.snoc_last]
            side_zero := fun _ ↦ le_rfl
            side_succ := fun _ _ ↦ le_rfl },
          fun i j hij ↦ by
            refine Fin.lastCases (fun i hij ↦ ?_) (fun j i hij ↦ ?_) j i hij
            · obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_of_lt hij)
              rw [Fin.snoc_last, Fin.snoc_castSucc]
              rcases eq_or_lt_of_le (show i'.1 ≤ m - 1 by omega) with heq | hlti
              · have : i' = lastIdx := Fin.ext heq
                subst this; exact hlt
              · exact (hg i' lastIdx hlti).trans hlt
            · obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last
                (Fin.ne_of_lt (hij.trans (Fin.castSucc_lt_last j)))
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hg i' j hij,
          fun r x hx hxmem ↦ by
            refine Fin.lastCases (fun hxmem ↦ ?_) (fun q hxmem ↦ ?_) r hxmem
            · rw [Fin.snoc_last, Fin.snoc_last, Finset.mem_Ico] at hxmem
              have : x = n + 1 := by omega
              subst this; rw [Fin.snoc_last]
            · have hxmem' : x ∈ Finset.Ico (loFn q) (loFn q + lenFn q) := by
                simpa only [Fin.snoc_castSucc] using hxmem
              rw [Fin.snoc_castSucc]
              exact hval q x ((Finset.mem_Ico.1 hxmem').2.trans_le
                (isValidTriPart_lo_add_len_le hv q.1 q.2)) hxmem'⟩

private theorem foldl_min_le (init : ℚ) (l : List (ℚ × List (Bool × ℚ))) :
    l.foldl (fun acc q ↦ min acc q.1) init ≤ init ∧
      ∀ q ∈ l, l.foldl (fun acc q ↦ min acc q.1) init ≤ q.1 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih (min init x.1)
    refine ⟨h1.trans (min_le_left _ _), fun q hq ↦ ?_⟩
    rcases List.mem_cons.1 hq with rfl | hmem
    · exact h1.trans (min_le_right _ _)
    · exact h2 q hmem

private theorem exists_foldl_min_eq (init : ℚ) (l : List (ℚ × List (Bool × ℚ))) :
    l.foldl (fun acc q ↦ min acc q.1) init = init ∨
      ∃ q ∈ l, l.foldl (fun acc q ↦ min acc q.1) init = q.1 := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rcases ih (min init x.1) with h0 | ⟨q, hq, heq⟩
    · simp only [List.foldl_cons, h0]
      rcases min_cases init x.1 with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact Or.inl hm
      · exact Or.inr ⟨x, List.mem_cons_self, hm⟩
    · exact Or.inr ⟨q, List.mem_cons_of_mem x hq, heq⟩

private theorem triMinErrQ_le_of_isValidTriPart (w : Fin 7 → ℚ) {k : ℕ}
    {loFn lenFn : Fin k → ℕ} {sideFn : Fin k → Bool}
    (hv : IsValidTriPart k 0 7 false loFn lenFn sideFn) :
    triMinErrQ w k ≤ ∑ i : Fin k, triBlockErrQ w (loFn i) (lenFn i) (sideFn i) := by
  let p : ℚ × List (Bool × ℚ) :=
    (∑ i : Fin k, triBlockErrQ w (loFn i) (lenFn i) (sideFn i),
      List.ofFn fun i : Fin k ↦ (sideFn i, triBlockMeanQ w (loFn i) (lenFn i)))
  have hmem : p ∈ triPartitionsQ w k := (mem_triEnumPartitionsAux_iff w k 0 7 false p).2
    ⟨loFn, lenFn, sideFn, hv, rfl, rfl⟩
  rw [triMinErrQ_def]
  cases hL : triPartitionsQ w k with
  | nil => simp [hL] at hmem
  | cons q qs =>
    rw [hL, List.mem_cons] at hmem
    rcases hmem with rfl | hqs
    · exact (foldl_min_le p.1 qs).1
    · exact (foldl_min_le q.1 qs).2 p hqs

private theorem mem_triOptimalTuplesQ_iff (w : Fin 7 → ℚ) {n : ℕ}
    (ts : List (Bool × ℚ)) :
    ts ∈ triOptimalTuplesQ w n ↔
      ∃ (loFn lenFn : Fin n → ℕ) (sideFn : Fin n → Bool),
        IsValidTriPart n 0 7 false loFn lenFn sideFn ∧
        (∑ i : Fin n, triBlockErrQ w (loFn i) (lenFn i) (sideFn i)) = triMinErrQ w n ∧
        ts = List.ofFn fun i : Fin n ↦ (sideFn i, triBlockMeanQ w (loFn i) (lenFn i)) := by
  rw [triOptimalTuplesQ_def, List.mem_dedup, List.mem_map]
  simp only [List.mem_filter, beq_iff_eq, Prod.exists]
  constructor
  · rintro ⟨err, ts', ⟨hmem, herr'⟩, rfl⟩
    subst herr'
    rcases (mem_triEnumPartitionsAux_iff w n 0 7 false (triMinErrQ w n, ts')).1 hmem with
      ⟨loFn, lenFn, sideFn, hv, herr, hts⟩
    exact ⟨loFn, lenFn, sideFn, hv, herr.symm, hts⟩
  · rintro ⟨loFn, lenFn, sideFn, hv, herr, rfl⟩
    refine ⟨triMinErrQ w n, _, ⟨(mem_triEnumPartitionsAux_iff w n 0 7 false _).2
      ⟨loFn, lenFn, sideFn, hv, herr.symm, rfl⟩, rfl⟩, rfl⟩

private theorem exists_optimal_triPart (w : Fin 7 → ℚ) {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7) :
    ∃ (loFn lenFn : Fin n → ℕ) (sideFn : Fin n → Bool),
      IsValidTriPart n 0 7 false loFn lenFn sideFn ∧
      (∑ i : Fin n, triBlockErrQ w (loFn i) (lenFn i) (sideFn i)) = triMinErrQ w n := by
  have hne : triPartitionsQ w n ≠ [] := by
    let loFn : Fin n → ℕ := fun i ↦ i.1
    let lenFn : Fin n → ℕ := fun i ↦ if i.1 + 1 = n then 7 - (n - 1) else 1
    let sideFn : Fin n → Bool := fun _ ↦ false
    have hv : IsValidTriPart n 0 7 false loFn lenFn sideFn :=
      { empty_eq := fun hk ↦ by omega
        len_pos := fun i ↦ by dsimp [lenFn]; split_ifs <;> omega
        lo_zero := fun _ ↦ rfl
        lo_succ := fun i hi ↦ by
          have hne1 : i + 1 ≠ n := by omega
          dsimp only [loFn, lenFn]; rw [ite_eq_right hne1]
        lo_last := fun hk ↦ by
          have hlast : (n - 1) + 1 = n := by omega
          simp [loFn, lenFn, hlast]; omega
        side_zero := fun _ ↦ le_rfl
        side_succ := fun _ _ ↦ le_rfl }
    intro hemp
    have hmem := (mem_triEnumPartitionsAux_iff w n 0 7 false
      (∑ i : Fin n, triBlockErrQ w (loFn i) (lenFn i) (sideFn i),
        List.ofFn fun i : Fin n ↦ (sideFn i, triBlockMeanQ w (loFn i) (lenFn i)))).2
      ⟨loFn, lenFn, sideFn, hv, rfl, rfl⟩
    rw [← triPartitionsQ_def, hemp] at hmem; simp at hmem
  cases hL : triPartitionsQ w n with
  | nil => exact False.elim (hne hL)
  | cons q qs =>
    have hex : ∃ p ∈ triPartitionsQ w n, p.1 = triMinErrQ w n := by
      rw [triMinErrQ_def, hL]
      rcases exists_foldl_min_eq q.1 qs with h0 | ⟨p, hp, heq⟩
      · exact ⟨q, List.mem_cons_self, h0.symm⟩
      · exact ⟨p, List.mem_cons_of_mem q hp, heq.symm⟩
    obtain ⟨p, hp, herr⟩ := hex
    rcases (mem_triEnumPartitionsAux_iff w n 0 7 false p).1 hp with
      ⟨loFn, lenFn, sideFn, hv, hp1, _⟩
    exact ⟨loFn, lenFn, sideFn, hv, hp1.symm.trans herr⟩

private theorem triBlockErrQ_split (w : Fin 7 → ℚ) (hw_pos : ∀ i, 0 < w i)
    (lo a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : lo + a + b ≤ 7) (s : Bool) :
    triBlockErrQ w lo a s + triBlockErrQ w (lo + a) b s < triBlockErrQ w lo (a + b) s := by
  have hW1 : 0 < triBlockWeightQ w lo a := triBlockWeightQ_pos w hw_pos ha (by omega)
  have hW2 : 0 < triBlockWeightQ w (lo + a) b := triBlockWeightQ_pos w hw_pos hb hab
  have hW12 : triBlockWeightQ w lo (a + b) =
      triBlockWeightQ w lo a + triBlockWeightQ w (lo + a) b := by
    simp only [triBlockWeightQ_def, ← Nat.add_assoc]
    exact (Finset.sum_Ico_consecutive _ (Nat.le_add_right lo a)
      (Nat.le_add_right (lo + a) b)).symm
  have hS1 : triBlockSum1Q w lo (a + b) =
      triBlockSum1Q w lo a + triBlockSum1Q w (lo + a) b := by
    simp only [triBlockSum1Q_def, ← Nat.add_assoc]
    exact (Finset.sum_Ico_consecutive _ (Nat.le_add_right lo a)
      (Nat.le_add_right (lo + a) b)).symm
  have hS2 : triBlockSum2Q w lo (a + b) =
      triBlockSum2Q w lo a + triBlockSum2Q w (lo + a) b := by
    simp only [triBlockSum2Q_def, ← Nat.add_assoc]
    exact (Finset.sum_Ico_consecutive _ (Nat.le_add_right lo a)
      (Nat.le_add_right (lo + a) b)).symm
  have hm1 : triBlockMeanQ w lo a < triBlockMeanQ w (lo + a) b :=
    triBlockMeanQ_strictMono w hw_pos ha hb le_rfl hab
  rw [triBlockMeanQ_def, triBlockMeanQ_def, div_lt_div_iff₀ hW1 hW2] at hm1
  have hdiff_ne :
      triBlockSum1Q w lo a * triBlockWeightQ w (lo + a) b -
        triBlockSum1Q w (lo + a) b * triBlockWeightQ w lo a ≠ 0 := by linarith
  have hsq_pos :
      0 < (triBlockSum1Q w lo a * triBlockWeightQ w (lo + a) b -
        triBlockSum1Q w (lo + a) b * triBlockWeightQ w lo a) ^ 2 /
        (4 * triBlockWeightQ w lo a * triBlockWeightQ w (lo + a) b *
          (triBlockWeightQ w lo a + triBlockWeightQ w (lo + a) b)) := by positivity
  have hid : triBlockErrQ w lo (a + b) s -
      (triBlockErrQ w lo a s + triBlockErrQ w (lo + a) b s) =
      (triBlockSum1Q w lo a * triBlockWeightQ w (lo + a) b -
        triBlockSum1Q w (lo + a) b * triBlockWeightQ w lo a) ^ 2 /
        (4 * triBlockWeightQ w lo a * triBlockWeightQ w (lo + a) b *
          (triBlockWeightQ w lo a + triBlockWeightQ w (lo + a) b)) := by
    have hW1_ne : triBlockWeightQ w lo a ≠ 0 := hW1.ne'
    have hW2_ne : triBlockWeightQ w (lo + a) b ≠ 0 := hW2.ne'
    have hW12_ne : triBlockWeightQ w lo a + triBlockWeightQ w (lo + a) b ≠ 0 := by linarith
    cases s <;> simp only [triBlockErrQ_def, Bool.false_eq_true, ↓reduceIte, hW12, hS1, hS2] <;>
      field_simp <;> ring
  linarith

private theorem triMinErrQ_strictAntiOn (w : Fin 7 → ℚ) (hw_pos : ∀ i, 0 < w i)
    {k : ℕ} (hk2 : 2 ≤ k) (hk7 : k ≤ 7) :
    triMinErrQ w k < triMinErrQ w (k - 1) := by
  let m := k - 1
  have hm1 : 1 ≤ m := by omega
  have hm6 : m ≤ 6 := by omega
  obtain ⟨loFn, lenFn, sideFn, hv, herr⟩ := exists_optimal_triPart w hm1 (by omega)
  have hsum7 : ∑ r : Fin m, lenFn r = 7 := by
    have h := sum_partition_Ico hv (fun _ ↦ (1 : ℕ))
    simpa [Nat.card_Ico] using h
  have hex_ge2 : ∃ r₀ : Fin m, 2 ≤ lenFn r₀ := by
    by_contra hlt2
    push Not at hlt2
    have hle : ∑ r : Fin m, lenFn r ≤ m :=
      (Finset.sum_le_sum fun r _ ↦ Nat.lt_succ_iff.1 (hlt2 r)).trans_eq (by simp)
    omega
  obtain ⟨r₀, hr₀⟩ := hex_ge2
  have hr₀_lt : r₀.1 < m := r₀.isLt
  let splitIdx : Fin (m + 1) → Fin m := fun j ↦
    ⟨if j.1 ≤ r₀.1 then j.1 else j.1 - 1, by
      have hj := j.isLt; split_ifs <;> omega⟩
  have hsplit_zero : splitIdx ⟨0, by omega⟩ = ⟨0, hm1⟩ := Fin.ext (by simp [splitIdx])
  have hsplit_succ : splitIdx r₀.succ = r₀ := Fin.ext (by simp [splitIdx])
  let loFn' : Fin (m + 1) → ℕ := fun j ↦
    if j.1 = r₀.1 + 1 then loFn r₀ + 1 else loFn (splitIdx j)
  let lenFn' : Fin (m + 1) → ℕ := fun j ↦
    if j.1 = r₀.1 then 1 else if j.1 = r₀.1 + 1 then lenFn r₀ - 1 else lenFn (splitIdx j)
  let sideFn' : Fin (m + 1) → Bool := fun j ↦ sideFn (splitIdx j)
  have hv' : IsValidTriPart (m + 1) 0 7 false loFn' lenFn' sideFn' :=
    { empty_eq := fun hk ↦ by omega
      len_pos := fun j ↦ by
        dsimp only [lenFn']; split_ifs
        · exact le_rfl
        · omega
        · exact hv.len_pos (splitIdx j)
      lo_zero := fun _ ↦ by
        have h1 : (0 : ℕ) ≠ r₀.1 + 1 := by omega
        dsimp only [loFn']; rw [ite_eq_right h1, hsplit_zero, hv.lo_zero hm1]
      lo_succ := fun i hi ↦ by
        dsimp only [loFn', lenFn']
        rcases lt_trichotomy i r₀.1 with hilt | rfl | higt
        · have h1 : i + 1 ≠ r₀.1 + 1 := by omega
          have h2 : i ≠ r₀.1 + 1 := by omega
          have h3 : i ≠ r₀.1 := by omega
          have hs1' : ∀ hp, splitIdx ⟨i + 1, hp⟩ = ⟨i + 1, by omega⟩ :=
            fun hp ↦ Fin.ext (by simp [splitIdx, show i + 1 ≤ r₀.1 by omega])
          have hs0' : ∀ hp, splitIdx ⟨i, hp⟩ = ⟨i, by omega⟩ :=
            fun hp ↦ Fin.ext (by simp [splitIdx, show i ≤ r₀.1 by omega])
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h2, hs1', hs0']
          exact hv.lo_succ i (by omega)
        · have h1 : r₀.1 ≠ r₀.1 + 1 := by omega
          have hs0' : ∀ hp, splitIdx ⟨r₀.1, hp⟩ = r₀ := fun hp ↦ Fin.ext (by simp [splitIdx])
          rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_left rfl, hs0']
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt higt) with heq1 | hgt1
          · have h2 : i = r₀.1 + 1 := heq1.symm
            subst h2
            have h1 : r₀.1 + 1 + 1 ≠ r₀.1 + 1 := by omega
            have h3 : r₀.1 + 1 ≠ r₀.1 := by omega
            have hs1' : ∀ hp, splitIdx ⟨r₀.1 + 1 + 1, hp⟩ = ⟨r₀.1 + 1, by omega⟩ := fun hp ↦ by
              apply Fin.ext; dsimp only [splitIdx]; rw [ite_eq_right (by omega)]; omega
            have hs0' : ∀ hp, splitIdx ⟨r₀.1 + 1, hp⟩ = r₀ := fun hp ↦ by
              apply Fin.ext; dsimp only [splitIdx]; rw [ite_eq_right (by omega)]; omega
            rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right h3, hs1', hs0']
            simp only [↓reduceIte]
            have hsucc := hv.lo_succ r₀.1 (by omega)
            have hidx0 : (⟨r₀.1, by omega⟩ : Fin m) = r₀ := Fin.ext rfl
            rw [hidx0] at hsucc; omega
          · have h1 : i + 1 ≠ r₀.1 + 1 := by omega
            have h2 : i ≠ r₀.1 + 1 := by omega
            have h3 : i ≠ r₀.1 := by omega
            have hs1' : ∀ hp, splitIdx ⟨i + 1, hp⟩ = ⟨i, by omega⟩ :=
              fun hp ↦ Fin.ext (by simp [splitIdx, show ¬ (i + 1 ≤ r₀.1) by omega])
            have hs0' : ∀ hp, splitIdx ⟨i, hp⟩ = ⟨i - 1, by omega⟩ :=
              fun hp ↦ Fin.ext (by simp [splitIdx, show ¬ (i ≤ r₀.1) by omega])
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h2, hs1', hs0']
            have hsucc := hv.lo_succ (i - 1) (by omega)
            have heq1 : i - 1 + 1 = i := by omega
            simp_rw [heq1] at hsucc; exact hsucc
      lo_last := fun _ ↦ by
        dsimp only [loFn', lenFn']
        rcases eq_or_lt_of_le (show r₀.1 ≤ m - 1 by omega) with hrm | hrlt
        · have heq1 : (m + 1) - 1 = r₀.1 + 1 := by omega
          have hne1 : (m + 1) - 1 ≠ r₀.1 := by omega
          rw [ite_eq_left heq1, ite_eq_right hne1, ite_eq_left heq1]
          have hlast := hv.lo_last hm1
          have hlast_eq_r : (⟨m - 1, by omega⟩ : Fin m) = r₀ := Fin.ext hrm.symm
          rw [hlast_eq_r] at hlast; omega
        · have hne1 : (m + 1) - 1 ≠ r₀.1 + 1 := by omega
          have hne2 : (m + 1) - 1 ≠ r₀.1 := by omega
          have hs' : ∀ hp, splitIdx ⟨(m + 1) - 1, hp⟩ = ⟨m - 1, by omega⟩ :=
            fun hp ↦ Fin.ext (by dsimp only [splitIdx]; rw [ite_eq_right (by omega)]; omega)
          rw [ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne1, hs']
          exact hv.lo_last hm1
      side_zero := fun _ ↦ by
        simp only [sideFn', hsplit_zero]; exact hv.side_zero hm1
      side_succ := fun i hi ↦ by
        refine isValidTriPart_side_mono hv (Fin.le_def.2 ?_)
        dsimp only [splitIdx]; split_ifs <;> omega }
  have hk_eq : m + 1 = k := by omega
  have hle_k : triMinErrQ w k ≤
      ∑ j : Fin (m + 1), triBlockErrQ w (loFn' j) (lenFn' j) (sideFn' j) :=
    hk_eq ▸ triMinErrQ_le_of_isValidTriPart w hv'
  have hsuccAbove_val : ∀ j : Fin m,
      (r₀.succ.succAbove j).1 = if j ≤ r₀ then j.1 else j.1 + 1 := fun j ↦ by
    by_cases hj : j ≤ r₀
    · have hlt : j.castSucc < r₀.succ :=
        Fin.lt_def.2 (by simp only [Fin.val_castSucc, Fin.val_succ]; exact Nat.lt_succ_of_le hj)
      simp [Fin.succAbove, hlt, hj]
    · have hnlt : ¬ (j.castSucc < r₀.succ) :=
        not_lt.2 (Fin.le_def.2 (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
      simp [Fin.succAbove, hnlt, hj]
  have hsum_eq : (∑ j : Fin (m + 1), triBlockErrQ w (loFn' j) (lenFn' j) (sideFn' j)) =
      (∑ r : Fin m, triBlockErrQ w (loFn r) (lenFn r) (sideFn r)) -
        triBlockErrQ w (loFn r₀) (lenFn r₀) (sideFn r₀) +
        triBlockErrQ w (loFn r₀) 1 (sideFn r₀) +
        triBlockErrQ w (loFn r₀ + 1) (lenFn r₀ - 1) (sideFn r₀) := by
    rw [Fin.sum_univ_succAbove _ r₀.succ]
    have hsucc_term : triBlockErrQ w (loFn' r₀.succ) (lenFn' r₀.succ) (sideFn' r₀.succ) =
        triBlockErrQ w (loFn r₀ + 1) (lenFn r₀ - 1) (sideFn r₀) := by
      have hne : r₀.succ.1 ≠ r₀.1 := by simp
      dsimp only [loFn', lenFn', sideFn']
      rw [ite_eq_left (by simp), ite_eq_right hne, ite_eq_left (by simp), hsplit_succ]
    have hrest : (∑ j : Fin m,
        triBlockErrQ w (loFn' (r₀.succ.succAbove j)) (lenFn' (r₀.succ.succAbove j))
          (sideFn' (r₀.succ.succAbove j))) =
        (∑ j : Fin m,
          if j = r₀ then triBlockErrQ w (loFn r₀) 1 (sideFn r₀)
          else triBlockErrQ w (loFn j) (lenFn j) (sideFn j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsa := hsuccAbove_val j
      have hj_lt := j.isLt
      dsimp only [loFn', lenFn', sideFn']
      rcases lt_trichotomy j r₀ with hjlt | hj_eq | hjgt
      · have hjle : j ≤ r₀ := hjlt.le
        have hjne : j ≠ r₀ := hjlt.ne
        have hval_j : (r₀.succ.succAbove j).1 = j.1 := by rw [hsa, ite_eq_left hjle]
        have h1 : (r₀.succ.succAbove j).1 ≠ r₀.1 + 1 := by omega
        have h2 : (r₀.succ.succAbove j).1 ≠ r₀.1 := by omega
        have hs : splitIdx (r₀.succ.succAbove j) = j := by
          refine Fin.ext ?_
          change (if (r₀.succ.succAbove j).1 ≤ r₀.1 then (r₀.succ.succAbove j).1
            else (r₀.succ.succAbove j).1 - 1) = j.1
          rw [hval_j, ite_eq_left (by omega)]
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, hs, ite_eq_right hjne]
      · have hjle : j ≤ r₀ := hj_eq.le
        have hval_j : (r₀.succ.succAbove j).1 = j.1 := by rw [hsa, ite_eq_left hjle]
        have hj1 : (r₀.succ.succAbove j).1 = r₀.1 := hval_j.trans (congrArg Fin.val hj_eq)
        have h1 : (r₀.succ.succAbove j).1 ≠ r₀.1 + 1 := by omega
        have hs : splitIdx (r₀.succ.succAbove j) = j := by
          refine Fin.ext ?_
          change (if (r₀.succ.succAbove j).1 ≤ r₀.1 then (r₀.succ.succAbove j).1
            else (r₀.succ.succAbove j).1 - 1) = j.1
          rw [hval_j, ite_eq_left (by omega)]
        rw [ite_eq_right h1, ite_eq_left hj1, hs, ite_eq_left hj_eq, hj_eq]
      · have hjle : ¬ (j ≤ r₀) := not_le.2 hjgt
        have hjne : j ≠ r₀ := hjgt.ne'
        have hval_j : (r₀.succ.succAbove j).1 = j.1 + 1 := by rw [hsa, ite_eq_right hjle]
        have h1 : (r₀.succ.succAbove j).1 ≠ r₀.1 + 1 := by omega
        have h2 : (r₀.succ.succAbove j).1 ≠ r₀.1 := by omega
        have hs : splitIdx (r₀.succ.succAbove j) = j := by
          refine Fin.ext ?_
          have hnot : ¬ (j.1 + 1 ≤ r₀.1) := by have := Fin.lt_def.1 hjgt; omega
          change (if (r₀.succ.succAbove j).1 ≤ r₀.1 then (r₀.succ.succAbove j).1
            else (r₀.succ.succAbove j).1 - 1) = j.1
          rw [hval_j, ite_eq_right hnot]
          exact Nat.add_sub_cancel j.1 1
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, hs, ite_eq_right hjne]
    rw [hsucc_term, hrest]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
      (fun j ↦ triBlockErrQ w (loFn j) (lenFn j) (sideFn j)) (Finset.mem_univ r₀)
    have hsplit2 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
      (fun j ↦ if j = r₀ then triBlockErrQ w (loFn r₀) 1 (sideFn r₀)
        else triBlockErrQ w (loFn j) (lenFn j) (sideFn j)) (Finset.mem_univ r₀)
    have herase : (∑ j ∈ Finset.univ.erase r₀,
        if j = r₀ then triBlockErrQ w (loFn r₀) 1 (sideFn r₀)
        else triBlockErrQ w (loFn j) (lenFn j) (sideFn j)) =
        ∑ j ∈ Finset.univ.erase r₀, triBlockErrQ w (loFn j) (lenFn j) (sideFn j) :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_erase.1 hj).1
    simp only [↓reduceIte, herase] at hsplit2
    linarith
  have htot : loFn r₀ + lenFn r₀ ≤ 7 := isValidTriPart_lo_add_len_le hv r₀.1 r₀.2
  have hlt_split := triBlockErrQ_split w hw_pos (loFn r₀) 1 (lenFn r₀ - 1)
    le_rfl (by omega) (by omega) (sideFn r₀)
  have hlen_eq : 1 + (lenFn r₀ - 1) = lenFn r₀ := by omega
  rw [hlen_eq] at hlt_split
  linarith

private theorem triMinErrQ_anti (w : Fin 7 → ℚ) (hw_pos : ∀ i, 0 < w i) :
    ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → n ≤ 7 → triMinErrQ w n ≤ triMinErrQ w m
  | m, n, hm, hmn, hn7 => by
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, m + d = n := ⟨n - m, by omega⟩
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have hlt := triMinErrQ_strictAntiOn w hw_pos (show 2 ≤ m + d + 1 by omega) hn7
      simp only [Nat.add_sub_cancel] at hlt
      exact hlt.le.trans (ih (by omega) (by omega))

private theorem triMinErrQ_strictAnti {w : Fin 7 → ℚ} {n : ℕ}
    (hdec : ∀ k ∈ Finset.Icc 2 n, triMinErrQ w k < triMinErrQ w (k - 1)) :
    ∀ {m : ℕ}, 1 ≤ m → m < n → triMinErrQ w n < triMinErrQ w m
  | m, hm, hmn => by
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, m + (d + 1) = n := ⟨n - m - 1, by omega⟩
    induction d with
    | zero => exact hdec (m + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    | succ d ih =>
      have h1 := ih (fun k hk ↦ hdec k (Finset.mem_Icc.2
        ⟨(Finset.mem_Icc.1 hk).1, (Finset.mem_Icc.1 hk).2.trans (by omega)⟩)) (by omega)
      have h2 := hdec (m + d + 2) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      change triMinErrQ w (m + d + 2) < triMinErrQ w (m + (d + 1)) at h2
      exact h2.trans h1

/-! ### 4. Main universal theorems for `triSet3` -/

private theorem exists_partition_lower_bound_of_subset_triSet3 (w : Fin 7 → ℚ)
    (hw_pos : ∀ i, 0 < w i) {β : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : (β : Set (EuclideanSpace ℝ (Fin 2))) ⊆ triSet3) (hβ : β.Nonempty) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ β.card ∧
      ∃ (loFn lenFn : Fin m → ℕ) (sideFn : Fin m → Bool) (tFn : Fin m → ℝ),
        IsValidTriPart m 0 7 false loFn lenFn sideFn ∧
        distortionError (sevenPointMeasure w) (β : Set (EuclideanSpace ℝ (Fin 2))) =
          (∑ r : Fin m, (triBlockErrQ w (loFn r) (lenFn r) (sideFn r) : ℝ)) +
            (1 / 4) * ∑ r : Fin m,
              (triBlockWeightQ w (loFn r) (lenFn r) : ℝ) *
                ((triBlockMeanQ w (loFn r) (lenFn r) : ℝ) - tFn r) ^ 2 ∧
        (∀ r : Fin m,
          (if sideFn r then (-9 : ℝ) ≤ tFn r ∧ tFn r ≤ 3 else (-3 : ℝ) ≤ tFn r ∧ tFn r ≤ 9) ∧
          (if sideFn r then triRightPt 3 (tFn r) else triLeftPt (-3) (tFn r)) ∈ β) := by
  let rOrd : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop :=
    fun u v ↦ u.ofLp 0 ≤ v.ofLp 0
  have htot_ord : Std.Total rOrd := ⟨fun u v ↦ le_total (u.ofLp 0) (v.ofLp 0)⟩
  let bs : List (EuclideanSpace ℝ (Fin 2)) := β.toList.insertionSort rOrd
  have hperm : bs.Perm β.toList := List.perm_insertionSort rOrd β.toList
  have hlen_bs : bs.length = β.card := hperm.length_eq.trans (Finset.length_toList β)
  have hK1 : 1 ≤ bs.length := hlen_bs ▸ Finset.card_pos.2 hβ
  let b : Fin bs.length → EuclideanSpace ℝ (Fin 2) := fun k ↦ bs.get k
  have hb_mem : ∀ k : Fin bs.length, b k ∈ β := fun k ↦
    Finset.mem_toList.1 (hperm.mem_iff.1 (List.get_mem bs k))
  have hb_inj : Function.Injective b := fun k₁ k₂ heq ↦
    (List.Nodup.get_inj_iff (β.nodup_toList.perm hperm.symm)).1 heq
  have hb_mono : ∀ k₁ k₂ : Fin bs.length, k₁ ≤ k₂ → (b k₁).ofLp 0 ≤ (b k₂).ofLp 0 := by
    intro k₁ k₂ hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_get.1 (List.pairwise_insertionSort rOrd β.toList) k₁ k₂ hlt
  have hb_strict : ∀ k₁ k₂ : Fin bs.length, k₁ < k₂ → (b k₁).ofLp 0 < (b k₂).ofLp 0 := by
    intro k₁ k₂ hlt
    refine lt_of_le_of_ne (hb_mono k₁ k₂ hlt.le) fun heq ↦ ?_
    exact (Fin.ne_of_lt hlt) (hb_inj (mem_triSet3_inj_ofLp_zero (hsub (hb_mem k₁))
      (hsub (hb_mem k₂)) heq))
  have hex_k : ∀ i : Fin 7, ∃ k : ℕ, ∃ hk : k < bs.length,
      ∀ j : Fin bs.length, sqDistReal (sevenPointX i) (b ⟨k, hk⟩) ≤
        sqDistReal (sevenPointX i) (b j) := by
    intro i
    obtain ⟨k₀, _, hk₀⟩ := (Finset.univ : Finset (Fin bs.length)).exists_min_image
      (fun j : Fin bs.length ↦ sqDistReal (sevenPointX i) (b j))
      ⟨⟨0, hK1⟩, Finset.mem_univ _⟩
    exact ⟨k₀.1, k₀.2, fun j ↦ hk₀ j (Finset.mem_univ j)⟩
  let f : Fin 7 → Fin bs.length := fun i ↦
    ⟨Nat.find (hex_k i), (Nat.find_spec (hex_k i)).fst⟩
  have hf_le : ∀ (i : Fin 7) (j : Fin bs.length),
      sqDistReal (sevenPointX i) (b (f i)) ≤ sqDistReal (sevenPointX i) (b j) :=
    fun i j ↦ (Nat.find_spec (hex_k i)).snd j
  have hf_lt : ∀ (i : Fin 7) (j : Fin bs.length),
      j < f i → sqDistReal (sevenPointX i) (b (f i)) < sqDistReal (sevenPointX i) (b j) := by
    intro i j hj
    refine lt_of_le_of_ne (hf_le i j) fun heq ↦ Nat.find_min (hex_k i) hj ⟨j.2, fun l ↦ ?_⟩
    exact heq.symm.trans_le (hf_le i l)
  have hf_mono : ∀ i₁ i₂ : Fin 7, i₁ ≤ i₂ → f i₁ ≤ f i₂ := by
    intro i₁ i₂ hi
    rcases eq_or_lt_of_le hi with rfl | hilt
    · exact le_rfl
    · by_contra hnot
      push Not at hnot
      have h1 := hf_lt i₁ (f i₂) hnot
      have h2 := hf_le i₂ (f i₁)
      have hid := sqDistReal_sub_sub_eq (b (f i₂)) (b (f i₁)) (sevenPointX i₁) (sevenPointX i₂)
      have hx_lt : sevenPointX i₁ < sevenPointX i₂ := strictMono_sevenPointX hilt
      have hb_lt : (b (f i₂)).ofLp 0 < (b (f i₁)).ofLp 0 := hb_strict (f i₂) (f i₁) hnot
      nlinarith
  obtain ⟨m, hm1, hmK, loFn, lenFn, gFn, hv, hg, hval⟩ :=
    exists_monotone_interval_partition 7 (by norm_num) f hf_mono
  have hrep : ∀ r : Fin m, ∃ (s : Bool) (t : ℝ),
      (if s then (-9 : ℝ) ≤ t ∧ t ≤ 3 else (-3 : ℝ) ≤ t ∧ t ≤ 9) ∧
      b (gFn r) = if s then triRightPt 3 t else triLeftPt (-3) t :=
    fun r ↦ exists_triRep_of_mem_triSet3 (hsub (hb_mem (gFn r)))
  choose sideFn tFn ht_bd hb_eq using hrep
  have hside_mono : ∀ (i : ℕ) (hi : i + 1 < m), sideFn ⟨i, by omega⟩ ≤ sideFn ⟨i + 1, hi⟩ := by
    intro i hi
    have hlt_x : (b (gFn ⟨i, by omega⟩)).ofLp 0 < (b (gFn ⟨i + 1, hi⟩)).ofLp 0 :=
      hb_strict _ _ (hg ⟨i, by omega⟩ ⟨i + 1, hi⟩ (Fin.mk_lt_mk.2 (by omega)))
    rw [hb_eq ⟨i, by omega⟩, hb_eq ⟨i + 1, hi⟩] at hlt_x
    have hbd1 := ht_bd ⟨i, by omega⟩
    have hbd2 := ht_bd ⟨i + 1, hi⟩
    rcases hs1 : sideFn ⟨i, by omega⟩ <;> rcases hs2 : sideFn ⟨i + 1, hi⟩ with _ | _
    · exact le_rfl
    · exact Bool.false_le _
    · simp only [hs1, ↓reduceIte, triRightPt_ofLp_zero] at hlt_x hbd1
      simp only [hs2, Bool.false_eq_true, ↓reduceIte, triLeftPt_ofLp_zero] at hlt_x hbd2
      linarith
    · exact le_rfl
  have hv' : IsValidTriPart m 0 7 false loFn lenFn sideFn :=
    ⟨hv.empty_eq, hv.len_pos, hv.lo_zero, hv.lo_succ, hv.lo_last, fun _ ↦ Bool.false_le _,
      hside_mono⟩
  refine ⟨m, hm1, hmK.trans_eq hlen_bs, loFn, lenFn, sideFn, tFn, hv', ?_, ?_⟩
  · rw [distortionError_sevenPointMeasure w hw_pos β, sum_fin7_eq_sum_Ico,
      ← sum_partition_Ico hv']
    have hblock : ∀ r : Fin m,
        (∑ mIdx ∈ Finset.Ico (loFn r) (loFn r + lenFn r),
          if h : mIdx < 7 then
            (w ⟨mIdx, h⟩ : ℝ) * pointSqDistToSet (toPlane (sevenPointX ⟨mIdx, h⟩))
              (β : Set (EuclideanSpace ℝ (Fin 2)))
          else 0) =
        (triBlockErrQ w (loFn r) (lenFn r) (sideFn r) : ℝ) +
          (1 / 4) * ((triBlockWeightQ w (loFn r) (lenFn r) : ℝ) *
            ((triBlockMeanQ w (loFn r) (lenFn r) : ℝ) - tFn r) ^ 2) := by
      intro r
      have htot := isValidTriPart_lo_add_len_le hv' r.1 r.2
      rw [← mul_assoc (1 / 4 : ℝ),
        ← sum_triBlock_sqDistReal w hw_pos (hv'.len_pos r) htot (sideFn r) (tFn r)]
      refine Finset.sum_congr rfl fun mIdx hmIdx ↦ ?_
      by_cases hm7 : mIdx < 7
      · simp only [hm7, ↓reduceDIte]
        rw [← hb_eq r, ← hval r mIdx hm7 hmIdx]
        congr 1
        refine le_antisymm (pointSqDistToSet_le_of_mem (hb_mem (f ⟨mIdx, hm7⟩)))
          (le_pointSqDistToSet hβ fun y hy ↦ ?_)
        obtain ⟨k, hk⟩ := List.mem_iff_get.1 (hperm.mem_iff.2 (Finset.mem_toList.2 hy))
        exact hk ▸ hf_le ⟨mIdx, hm7⟩ k
      · simp [hm7]
    rw [Finset.sum_congr rfl fun r _ ↦ hblock r, Finset.sum_add_distrib, ← Finset.mul_sum]
  · intro r
    refine ⟨ht_bd r, ?_⟩
    rw [← hb_eq r]
    exact hb_mem (gFn r)

private theorem distortionError_triPart_le (w : Fin 7 → ℚ) (hw_pos : ∀ i, 0 < w i)
    {n : ℕ} {loFn lenFn : Fin n → ℕ} {sideFn : Fin n → Bool}
    (hv : IsValidTriPart n 0 7 false loFn lenFn sideFn) :
    distortionError (sevenPointMeasure w)
      ((List.ofFn fun r : Fin n ↦
        triPtRat (sideFn r, triBlockMeanQ w (loFn r) (lenFn r))).toFinset :
        Set (EuclideanSpace ℝ (Fin 2))) ≤
      ∑ r : Fin n, (triBlockErrQ w (loFn r) (lenFn r) (sideFn r) : ℝ) := by
  let ptFn : Fin n → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ triPtRat (sideFn r, triBlockMeanQ w (loFn r) (lenFn r))
  rw [distortionError_sevenPointMeasure w hw_pos (List.ofFn ptFn).toFinset, sum_fin7_eq_sum_Ico,
    ← sum_partition_Ico hv]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have htot := isValidTriPart_lo_add_len_le hv r.1 r.2
  have hblock := sum_triBlock_sqDistReal w hw_pos (hv.len_pos r) htot (sideFn r)
    (triBlockMeanQ w (loFn r) (lenFn r) : ℝ)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at hblock
  rw [← hblock]
  refine Finset.sum_le_sum fun mIdx _ ↦ ?_
  by_cases hm7 : mIdx < 7
  · simp only [hm7, ↓reduceDIte]
    refine mul_le_mul_of_nonneg_left ?_ (Rat.cast_nonneg.2 (hw_pos ⟨mIdx, hm7⟩).le)
    have hmem_pt : (if sideFn r then triRightPt 3 (triBlockMeanQ w (loFn r) (lenFn r) : ℝ)
        else triLeftPt (-3) (triBlockMeanQ w (loFn r) (lenFn r) : ℝ)) ∈
        (List.ofFn ptFn).toFinset := by
      rw [← triPtRat_def (sideFn r, triBlockMeanQ w (loFn r) (lenFn r)),
        List.mem_toFinset, List.mem_ofFn]
      exact ⟨r, rfl⟩
    exact pointSqDistToSet_le_of_mem hmem_pt
  · simp [hm7]

/-- Exact `n`-th constrained quantization error on `triSet3` for `sevenPointMeasure w` and
`1 ≤ n ≤ 7`. -/
theorem constrainedQuantizationError_triSet3 (w : Fin 7 → ℚ)
    (hw_pos : ∀ i, 0 < w i)
    {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7) :
    constrainedQuantizationError (sevenPointMeasure w) triSet3 n = (triMinErrQ w n : ℝ) := by
  have hR : triSet3.Nonempty := ⟨triLeftPt (-3) 0, Or.inl (triLeftPt_mem_triLeftSide
    (by norm_num) (by norm_num))⟩
  have hupper : constrainedQuantizationError (sevenPointMeasure w) triSet3 n ≤
      (triMinErrQ w n : ℝ) := by
    obtain ⟨loFn, lenFn, sideFn, hv, herr⟩ := exists_optimal_triPart w hn1 hn7
    let ptFn : Fin n → EuclideanSpace ℝ (Fin 2) :=
      fun r ↦ triPtRat (sideFn r, triBlockMeanQ w (loFn r) (lenFn r))
    let β : Finset (EuclideanSpace ℝ (Fin 2)) := (List.ofFn ptFn).toFinset
    have hsub : (β : Set (EuclideanSpace ℝ (Fin 2))) ⊆ triSet3 := by
      intro p hp
      simp only [β, Finset.mem_coe, List.mem_toFinset, List.mem_ofFn] at hp
      rcases hp with ⟨r, rfl⟩
      exact triPtRat_mem_triSet3 (triBlockMeanQ_mem_Icc w hw_pos (hv.len_pos r)
        (isValidTriPart_lo_add_len_le hv r.1 r.2))
    have h1 : 1 ≤ β.card :=
      Finset.card_pos.2 ⟨ptFn ⟨0, hn1⟩, List.mem_toFinset.2 (List.mem_ofFn.2 ⟨⟨0, hn1⟩, rfl⟩)⟩
    have hle : β.card ≤ n := (List.toFinset_card_le _).trans_eq List.length_ofFn
    have herrR : (∑ r : Fin n, (triBlockErrQ w (loFn r) (lenFn r) (sideFn r) : ℝ)) =
        (triMinErrQ w n : ℝ) := by exact_mod_cast herr
    exact (constrainedQuantizationError_le hsub h1 hle).trans
      ((distortionError_triPart_le w hw_pos hv).trans_eq herrR)
  have hlower : (triMinErrQ w n : ℝ) ≤
      constrainedQuantizationError (sevenPointMeasure w) triSet3 n := by
    refine le_constrainedQuantizationError hR hn1 fun β hsub h1 hle ↦ ?_
    obtain ⟨m, hm1, hmβ, loFn, lenFn, sideFn, tFn, hv, hdist, _⟩ :=
      exists_partition_lower_bound_of_subset_triSet3 w hw_pos hsub (Finset.card_pos.1 h1)
    have hmin_le : triMinErrQ w n ≤ triMinErrQ w m :=
      triMinErrQ_anti w hw_pos hm1 (hmβ.trans hle) hn7
    have herr_le : (triMinErrQ w m : ℝ) ≤
        ∑ r : Fin m, (triBlockErrQ w (loFn r) (lenFn r) (sideFn r) : ℝ) := by
      exact_mod_cast triMinErrQ_le_of_isValidTriPart w hv
    have hnonneg : 0 ≤ (1 / 4 : ℝ) * ∑ r : Fin m,
        (triBlockWeightQ w (loFn r) (lenFn r) : ℝ) *
          ((triBlockMeanQ w (loFn r) (lenFn r) : ℝ) - tFn r) ^ 2 := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ ↦ ?_)
      have hW : (0 : ℝ) < (triBlockWeightQ w (loFn r) (lenFn r) : ℝ) := by
        exact_mod_cast triBlockWeightQ_pos w hw_pos (hv.len_pos r)
          (isValidTriPart_lo_add_len_le hv r.1 r.2)
      exact mul_nonneg hW.le (sq_nonneg _)
    have hmin_leR : (triMinErrQ w n : ℝ) ≤ (triMinErrQ w m : ℝ) := by exact_mod_cast hmin_le
    linarith
  exact le_antisymm hupper hlower

private theorem mem_triOptimalSets_iff (w : Fin 7 → ℚ) {n : ℕ}
    (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    β ∈ triOptimalSets w n ↔
      ∃ (loFn lenFn : Fin n → ℕ) (sideFn : Fin n → Bool),
        IsValidTriPart n 0 7 false loFn lenFn sideFn ∧
        (∑ r : Fin n, triBlockErrQ w (loFn r) (lenFn r) (sideFn r)) = triMinErrQ w n ∧
        β = (List.ofFn fun r : Fin n ↦
          triPtRat (sideFn r, triBlockMeanQ w (loFn r) (lenFn r))).toFinset := by
  rw [triOptimalSets, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨ts, hts, rfl⟩
    obtain ⟨loFn, lenFn, sideFn, hv, herr, rfl⟩ :=
      (mem_triOptimalTuplesQ_iff w ts).1 hts
    refine ⟨loFn, lenFn, sideFn, hv, herr, ?_⟩
    rw [triOptimalFinsetOfTuple, List.map_ofFn]; rfl
  · rintro ⟨loFn, lenFn, sideFn, hv, herr, rfl⟩
    refine ⟨List.ofFn fun r : Fin n ↦ (sideFn r, triBlockMeanQ w (loFn r) (lenFn r)),
      (mem_triOptimalTuplesQ_iff w _).2 ⟨loFn, lenFn, sideFn, hv, herr, rfl⟩, ?_⟩
    rw [triOptimalFinsetOfTuple, List.map_ofFn]; rfl

private theorem triTuple_pairwise_lt (w : Fin 7 → ℚ) (hw_pos : ∀ i, 0 < w i) {n : ℕ}
    {loFn lenFn : Fin n → ℕ} {sideFn : Fin n → Bool}
    (hv : IsValidTriPart n 0 7 false loFn lenFn sideFn) {r₁ r₂ : Fin n} (hlt : r₁ < r₂) :
    triPairLtQ (sideFn r₁, triBlockMeanQ w (loFn r₁) (lenFn r₁))
      (sideFn r₂, triBlockMeanQ w (loFn r₂) (lenFn r₂)) := by
  have hm_lt := triBlockMeanQ_strictMono w hw_pos (hv.len_pos r₁) (hv.len_pos r₂)
    (isValidTriPart_disjoint hv hlt) (isValidTriPart_lo_add_len_le hv r₂.1 r₂.2)
  have hside_le := isValidTriPart_side_mono hv hlt.le
  rcases hs1 : sideFn r₁ <;> rcases hs2 : sideFn r₂ with _ | _
  · exact Or.inr ⟨rfl, hm_lt⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · rw [hs1, hs2] at hside_le; exact absurd hside_le (by decide)
  · exact Or.inr ⟨rfl, hm_lt⟩

/-- Characterization of all constrained optimal `n`-point sets on `triSet3` for
`sevenPointMeasure w` and `1 ≤ n ≤ 7`. -/
theorem isConstrainedOptimalSet_triSet3_iff (w : Fin 7 → ℚ)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    (hdec : ∀ k ∈ Finset.Icc 2 n, triMinErrQ w k < triMinErrQ w (k - 1))
    (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet (sevenPointMeasure w) triSet3 n β ↔ β ∈ triOptimalSets w n := by
  have hqn := constrainedQuantizationError_triSet3 w hw_pos hn1 hn7
  constructor
  · rintro ⟨hsub, _, hcard, hdist, _⟩
    have hβ : β.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨m, hm1, hmβ, loFn, lenFn, sideFn, tFn, hv, hdist', hpt_mem⟩ :=
      exists_partition_lower_bound_of_subset_triSet3 w hw_pos hsub hβ
    have hm_eq : m = n := by
      by_contra hne
      have hmlt : m < n := by omega
      have hmin_lt : triMinErrQ w n < triMinErrQ w m := triMinErrQ_strictAnti hdec hm1 hmlt
      have herr_le : (triMinErrQ w m : ℝ) ≤
          ∑ r : Fin m, (triBlockErrQ w (loFn r) (lenFn r) (sideFn r) : ℝ) := by
        exact_mod_cast triMinErrQ_le_of_isValidTriPart w hv
      have hnonneg : 0 ≤ (1 / 4 : ℝ) * ∑ r : Fin m,
          (triBlockWeightQ w (loFn r) (lenFn r) : ℝ) *
            ((triBlockMeanQ w (loFn r) (lenFn r) : ℝ) - tFn r) ^ 2 := by
        refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ ↦ ?_)
        have hW : (0 : ℝ) < (triBlockWeightQ w (loFn r) (lenFn r) : ℝ) := by
          exact_mod_cast triBlockWeightQ_pos w hw_pos (hv.len_pos r)
            (isValidTriPart_lo_add_len_le hv r.1 r.2)
        exact mul_nonneg hW.le (sq_nonneg _)
      have hmin_ltR : (triMinErrQ w n : ℝ) < (triMinErrQ w m : ℝ) := by exact_mod_cast hmin_lt
      linarith [hqn]
    subst hm_eq
    have herr_le : (triMinErrQ w m : ℝ) ≤
        ∑ r : Fin m, (triBlockErrQ w (loFn r) (lenFn r) (sideFn r) : ℝ) := by
      exact_mod_cast triMinErrQ_le_of_isValidTriPart w hv
    have hsum_sq_nonneg : 0 ≤ ∑ r : Fin m,
        (triBlockWeightQ w (loFn r) (lenFn r) : ℝ) *
          ((triBlockMeanQ w (loFn r) (lenFn r) : ℝ) - tFn r) ^ 2 := by
      refine Finset.sum_nonneg fun r _ ↦ ?_
      have hW : (0 : ℝ) < (triBlockWeightQ w (loFn r) (lenFn r) : ℝ) := by
        exact_mod_cast triBlockWeightQ_pos w hw_pos (hv.len_pos r)
          (isValidTriPart_lo_add_len_le hv r.1 r.2)
      exact mul_nonneg hW.le (sq_nonneg _)
    have herr_eqR : (∑ r : Fin m, (triBlockErrQ w (loFn r) (lenFn r) (sideFn r) : ℝ)) =
        (triMinErrQ w m : ℝ) := by
      generalize (triMinErrQ w m : ℝ) = qMin at herr_le hqn ⊢; linarith
    have herr_eq : (∑ r : Fin m, triBlockErrQ w (loFn r) (lenFn r) (sideFn r)) =
        triMinErrQ w m := by exact_mod_cast herr_eqR
    have hsum_sq_zero : (∑ r : Fin m,
        (triBlockWeightQ w (loFn r) (lenFn r) : ℝ) *
          ((triBlockMeanQ w (loFn r) (lenFn r) : ℝ) - tFn r) ^ 2) = 0 := by
      generalize (triMinErrQ w m : ℝ) = qMin at herr_eqR hqn ⊢; linarith
    have ht_eq : ∀ r : Fin m, tFn r = (triBlockMeanQ w (loFn r) (lenFn r) : ℝ) := by
      intro r
      have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦ ?_).1 hsum_sq_zero r
        (Finset.mem_univ r)
      · have hW : (0 : ℝ) < (triBlockWeightQ w (loFn r) (lenFn r) : ℝ) := by
          exact_mod_cast triBlockWeightQ_pos w hw_pos (hv.len_pos r)
            (isValidTriPart_lo_add_len_le hv r.1 r.2)
        have hsq0 : ((triBlockMeanQ w (loFn r) (lenFn r) : ℝ) - tFn r) ^ 2 = 0 :=
          (mul_eq_zero.1 hterm_zero).resolve_left hW.ne'
        linarith [sq_eq_zero_iff.1 hsq0]
      · have hW' : (0 : ℝ) < (triBlockWeightQ w (loFn r') (lenFn r') : ℝ) := by
          exact_mod_cast triBlockWeightQ_pos w hw_pos (hv.len_pos r')
            (isValidTriPart_lo_add_len_le hv r'.1 r'.2)
        exact mul_nonneg hW'.le (sq_nonneg _)
    let ptFn : Fin m → EuclideanSpace ℝ (Fin 2) :=
      fun r ↦ triPtRat (sideFn r, triBlockMeanQ w (loFn r) (lenFn r))
    have hpt_inj : Function.Injective ptFn := by
      intro r₁ r₂ heq
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · have hb1 := triBlockMeanQ_mem_Icc w hw_pos (hv.len_pos r₁)
          (isValidTriPart_lo_add_len_le hv r₁.1 r₁.2)
        have hb2 := triBlockMeanQ_mem_Icc w hw_pos (hv.len_pos r₂)
          (isValidTriPart_lo_add_len_le hv r₂.1 r₂.2)
        have hx_lt := triPtRat_ofLp_zero_strictMono hb1 hb2 (triTuple_pairwise_lt w hw_pos hv hlt)
        change (ptFn r₁).ofLp 0 < (ptFn r₂).ofLp 0 at hx_lt
        rw [heq] at hx_lt; exact absurd hx_lt (lt_irrefl _)
      · rfl
      · have hb1 := triBlockMeanQ_mem_Icc w hw_pos (hv.len_pos r₁)
          (isValidTriPart_lo_add_len_le hv r₁.1 r₁.2)
        have hb2 := triBlockMeanQ_mem_Icc w hw_pos (hv.len_pos r₂)
          (isValidTriPart_lo_add_len_le hv r₂.1 r₂.2)
        have hx_lt := triPtRat_ofLp_zero_strictMono hb2 hb1 (triTuple_pairwise_lt w hw_pos hv hgt)
        change (ptFn r₂).ofLp 0 < (ptFn r₁).ofLp 0 at hx_lt
        rw [heq] at hx_lt; exact absurd hx_lt (lt_irrefl _)
    have hsub_β : Finset.univ.image ptFn ⊆ β := by
      intro p hp
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨r, rfl⟩
      have hmem := (hpt_mem r).2
      rw [ht_eq r] at hmem
      dsimp only [ptFn]; rw [triPtRat_def]; exact hmem
    have hcard_eq : (Finset.univ.image ptFn).card = m :=
      (Finset.card_image_of_injective Finset.univ hpt_inj).trans (Finset.card_fin m)
    have himg : Finset.univ.image ptFn = β :=
      Finset.eq_of_subset_of_card_le hsub_β (by omega)
    have hβ_eq : β = (List.ofFn fun r : Fin m ↦
        triPtRat (sideFn r, triBlockMeanQ w (loFn r) (lenFn r))).toFinset := by
      rw [← himg]; ext x
      simp only [ptFn, Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_ofFn]
    exact (mem_triOptimalSets_iff w β).2 ⟨loFn, lenFn, sideFn, hv, herr_eq, hβ_eq⟩
  · intro hβ
    obtain ⟨loFn, lenFn, sideFn, hv, herr_eq, rfl⟩ :=
      (mem_triOptimalSets_iff w β).1 hβ
    let ptFn : Fin n → EuclideanSpace ℝ (Fin 2) :=
      fun r ↦ triPtRat (sideFn r, triBlockMeanQ w (loFn r) (lenFn r))
    have hsub : ((List.ofFn ptFn).toFinset : Set (EuclideanSpace ℝ (Fin 2))) ⊆ triSet3 := by
      intro p hp
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_ofFn] at hp
      rcases hp with ⟨r, rfl⟩
      exact triPtRat_mem_triSet3 (triBlockMeanQ_mem_Icc w hw_pos (hv.len_pos r)
        (isValidTriPart_lo_add_len_le hv r.1 r.2))
    have h1 : 1 ≤ (List.ofFn ptFn).toFinset.card :=
      Finset.card_pos.2 ⟨ptFn ⟨0, hn1⟩, List.mem_toFinset.2 (List.mem_ofFn.2 ⟨⟨0, hn1⟩, rfl⟩)⟩
    have hle : (List.ofFn ptFn).toFinset.card ≤ n :=
      (List.toFinset_card_le _).trans_eq List.length_ofFn
    have herrR : (∑ r : Fin n, (triBlockErrQ w (loFn r) (lenFn r) (sideFn r) : ℝ)) =
        (triMinErrQ w n : ℝ) := by exact_mod_cast herr_eq
    have hdist_le := (distortionError_triPart_le w hw_pos hv).trans_eq herrR
    rcases lt_or_eq_of_le hn1 with hn2 | rfl
    · have hn1_lt : 1 ≤ n - 1 := by omega
      have hn7_lt : n - 1 ≤ 7 := by omega
      have hlt_prev : constrainedQuantizationError (sevenPointMeasure w) triSet3 n <
          constrainedQuantizationError (sevenPointMeasure w) triSet3 (n - 1) := by
        rw [hqn, constrainedQuantizationError_triSet3 w hw_pos hn1_lt hn7_lt]
        exact_mod_cast hdec n (Finset.mem_Icc.2 ⟨hn2, le_rfl⟩)
      exact isConstrainedOptimalSet_of_lt_prev hn2 hlt_prev hsub h1 hle
        (le_antisymm (hqn ▸ hdist_le) (constrainedQuantizationError_le hsub h1 hle))
    · have hcard1 : (List.ofFn ptFn).toFinset.card = 1 := le_antisymm hle h1
      obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.1 hcard1
      have hprob := isProbabilityMeasure_sevenPointMeasure w hw_pos hw_sum
      have hdist_eq : distortionError (sevenPointMeasure w)
          ((List.ofFn ptFn).toFinset : Set (EuclideanSpace ℝ (Fin 2))) =
          constrainedQuantizationError (sevenPointMeasure w) triSet3 1 :=
        le_antisymm (hqn ▸ hdist_le) (constrainedQuantizationError_le hsub h1 hle)
      rw [hb₀] at hsub hdist_eq ⊢
      exact isConstrainedOptimalSet_singleton (hsub (Finset.mem_singleton_self b₀)) hdist_eq

private theorem triOptimalFinsetOfTuple_eq_of_pairwise :
    ∀ (ts₁ ts₂ : List (Bool × ℚ)),
      ts₁.Pairwise triPairLtQ → (∀ p ∈ ts₁, p.2 ∈ Set.Icc (-3) 3) →
      ts₂.Pairwise triPairLtQ → (∀ p ∈ ts₂, p.2 ∈ Set.Icc (-3) 3) →
      triOptimalFinsetOfTuple ts₁ = triOptimalFinsetOfTuple ts₂ → ts₁ = ts₂
  | [], [], _, _, _, _, _ => rfl
  | [], b :: bs, _, _, _, _, hfin => by
    have hb : triPtRat b ∈ triOptimalFinsetOfTuple (b :: bs) := by simp [triOptimalFinsetOfTuple]
    rw [← hfin] at hb; simp [triOptimalFinsetOfTuple] at hb
  | a :: as, [], _, _, _, _, hfin => by
    have ha : triPtRat a ∈ triOptimalFinsetOfTuple (a :: as) := by simp [triOptimalFinsetOfTuple]
    rw [hfin] at ha; simp [triOptimalFinsetOfTuple] at ha
  | a :: as, b :: bs, hs1, hbd1, hs2, hbd2, hfin => by
    rw [List.pairwise_cons] at hs1 hs2
    have ha_mem : triPtRat a ∈ triOptimalFinsetOfTuple (b :: bs) := by
      rw [← hfin]; simp [triOptimalFinsetOfTuple]
    have hb_mem : triPtRat b ∈ triOptimalFinsetOfTuple (a :: as) := by
      rw [hfin]; simp [triOptimalFinsetOfTuple]
    simp only [triOptimalFinsetOfTuple, List.map_cons, List.toFinset_cons,
      Finset.mem_insert, List.mem_toFinset, List.mem_map] at ha_mem hb_mem
    have ha_bd : a.2 ∈ Set.Icc (-3) 3 := hbd1 a List.mem_cons_self
    have hb_bd : b.2 ∈ Set.Icc (-3) 3 := hbd2 b List.mem_cons_self
    have hle1 : (triPtRat b).ofLp 0 ≤ (triPtRat a).ofLp 0 := by
      rcases ha_mem with heq | ⟨b', hb', heq⟩
      · rw [heq]
      · rw [← heq]
        exact (triPtRat_ofLp_zero_strictMono hb_bd (hbd2 b' (List.mem_cons_of_mem b hb'))
          (hs2.1 b' hb')).le
    have hle2 : (triPtRat a).ofLp 0 ≤ (triPtRat b).ofLp 0 := by
      rcases hb_mem with heq | ⟨a', ha', heq⟩
      · rw [heq]
      · rw [← heq]
        exact (triPtRat_ofLp_zero_strictMono ha_bd (hbd1 a' (List.mem_cons_of_mem a ha'))
          (hs1.1 a' ha')).le
    have hab : a = b := by
      by_contra hne
      have htri : triPairLtQ a b ∨ triPairLtQ b a := by
        rcases a with ⟨sa, qa⟩; rcases b with ⟨sb, qb⟩
        cases sa <;> cases sb
        · rcases lt_trichotomy qa qb with h | rfl | h
          · exact Or.inl (Or.inr ⟨rfl, h⟩)
          · exact False.elim (hne rfl)
          · exact Or.inr (Or.inr ⟨rfl, h⟩)
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · rcases lt_trichotomy qa qb with h | rfl | h
          · exact Or.inl (Or.inr ⟨rfl, h⟩)
          · exact False.elim (hne rfl)
          · exact Or.inr (Or.inr ⟨rfl, h⟩)
      rcases htri with hlt | hlt
      · exact absurd (triPtRat_ofLp_zero_strictMono ha_bd hb_bd hlt) (not_lt.2 hle1)
      · exact absurd (triPtRat_ofLp_zero_strictMono hb_bd ha_bd hlt) (not_lt.2 hle2)
    subst hab
    have hnot_as : triPtRat a ∉ triOptimalFinsetOfTuple as := by
      simp only [triOptimalFinsetOfTuple, List.mem_toFinset, List.mem_map, not_exists, not_and]
      intro x hx heq
      have hlt := triPtRat_ofLp_zero_strictMono ha_bd (hbd1 x (List.mem_cons_of_mem a hx))
        (hs1.1 x hx)
      rw [heq] at hlt; exact lt_irrefl _ hlt
    have hnot_bs : triPtRat a ∉ triOptimalFinsetOfTuple bs := by
      simp only [triOptimalFinsetOfTuple, List.mem_toFinset, List.mem_map, not_exists, not_and]
      intro x hx heq
      have hlt := triPtRat_ofLp_zero_strictMono ha_bd (hbd2 x (List.mem_cons_of_mem a hx))
        (hs2.1 x hx)
      rw [heq] at hlt; exact lt_irrefl _ hlt
    have hfin_tail : triOptimalFinsetOfTuple as = triOptimalFinsetOfTuple bs := by
      have h1 : (insert (triPtRat a) (triOptimalFinsetOfTuple as)).erase (triPtRat a) =
          triOptimalFinsetOfTuple as := Finset.erase_insert hnot_as
      have h2 : (insert (triPtRat a) (triOptimalFinsetOfTuple bs)).erase (triPtRat a) =
          triOptimalFinsetOfTuple bs := Finset.erase_insert hnot_bs
      have hcons1 : triOptimalFinsetOfTuple (a :: as) =
          insert (triPtRat a) (triOptimalFinsetOfTuple as) := by simp [triOptimalFinsetOfTuple]
      have hcons2 : triOptimalFinsetOfTuple (a :: bs) =
          insert (triPtRat a) (triOptimalFinsetOfTuple bs) := by simp [triOptimalFinsetOfTuple]
      rw [← h1, ← h2, ← hcons1, ← hcons2, hfin]
    exact congrArg (a :: ·) (triOptimalFinsetOfTuple_eq_of_pairwise as bs hs1.2
      (fun p hp ↦ hbd1 p (List.mem_cons_of_mem a hp)) hs2.2
      (fun p hp ↦ hbd2 p (List.mem_cons_of_mem a hp)) hfin_tail)

/-- Number of distinct constrained optimal `n`-point sets on `triSet3` equals the length of
`triOptimalTuplesQ w n`. -/
theorem card_triOptimalSets (w : Fin 7 → ℚ) (hw_pos : ∀ i, 0 < w i)
    {n : ℕ} :
    ((triOptimalSets w n).card : ℕ) = (triOptimalTuplesQ w n).length := by
  have hnodup : (triOptimalTuplesQ w n).Nodup := List.nodup_dedup _
  have hsorted : ∀ ts ∈ triOptimalTuplesQ w n,
      ts.Pairwise triPairLtQ ∧ ∀ p ∈ ts, p.2 ∈ Set.Icc (-3) 3 := by
    intro ts hts
    obtain ⟨loFn, lenFn, sideFn, hv, _, rfl⟩ :=
      (mem_triOptimalTuplesQ_iff w ts).1 hts
    rw [List.pairwise_iff_get]
    refine ⟨fun i j hij ↦ ?_, fun p hp ↦ ?_⟩
    · simp only [List.get_ofFn] at hij ⊢
      exact triTuple_pairwise_lt w hw_pos hv hij
    · obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hp
      exact triBlockMeanQ_mem_Icc w hw_pos (hv.len_pos r)
        (isValidTriPart_lo_add_len_le hv r.1 r.2)
  have hinj : ∀ ts₁ ∈ triOptimalTuplesQ w n, ∀ ts₂ ∈ triOptimalTuplesQ w n,
      triOptimalFinsetOfTuple ts₁ = triOptimalFinsetOfTuple ts₂ → ts₁ = ts₂ :=
    fun ts₁ hts₁ ts₂ hts₂ ↦ triOptimalFinsetOfTuple_eq_of_pairwise ts₁ ts₂
      (hsorted ts₁ hts₁).1 (hsorted ts₁ hts₁).2 (hsorted ts₂ hts₂).1 (hsorted ts₂ hts₂).2
  have hnodup_map : ((triOptimalTuplesQ w n).map triOptimalFinsetOfTuple).Nodup :=
    hnodup.map_on hinj
  rw [triOptimalSets, List.toFinset_card_of_nodup hnodup_map, List.length_map]

end

end Papers.arxiv_2507_07923
