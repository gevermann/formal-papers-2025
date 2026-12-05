module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "Descriptions of Cantor
   Sets: A Set-Theoretic Survey and Open Problems", arXiv:2506.13103,
   https://arxiv.org/abs/2506.13103, DOI: https://doi.org/10.69882/adba.chf.2026071. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.AffineCantorSet
public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2506_13103.Representations

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Base-$q$ Expansion Representation of Cantor Sets

This module formalizes Section 2.5 of Mohsen Soltanifar, *Descriptions of
Cantor Sets: A Set-Theoretic Survey and Open Problems* (`arXiv:2506.13103`):

- Equi-sloped affine contractions $T_a(x) = \frac{1}{q} x + \frac{a}{q}$ ($q \ge 2$,
  $a \in A \subseteq \{0, \dots, q - 1\}$, $|A| \ge 2$) and the resulting `qAryIFS`.
- Stage-$n$ closed cylinder intervals of length $q^{-n}$ and $q^{-n}$-Lipschitz continuity of
  $n$-fold compositions $T_{a_1} \circ \dots \circ T_{a_n}$.
- Equivalence between the affine-IFS attractor and the infinite base-$q$ expansion set
  $\{x \in [0, 1] \mid x = \sum_{n=1}^\infty a_n / q^n,\; a_n \in A\}$.
- Application to the classical middle-third Cantor set $C$ (`q = 3`, `A = {0, 2}`), showing that
  $C$ is closed and simultaneously $F_\sigma$ and $G_\delta$ in `[0, 1]`.

## Main declarations

- `qAryContraction`, `qAryIFS`, `qAryCylinder`: equi-sloped contractions, IFS, and cylinders.
- `qAryIFS_ifsEval_eq`, `qAryIFS_ifsEval_image_Icc`, `qAryIFS_ifsEval_lipschitzWith`:
  exact stage-$n$ composition formula, interval image, and $q^{-n}$-Lipschitz bound.
- `qArySet`, `qAry_hasSum_mem_cylinder`, `qAryIFS_stageSet_eq`, `qAryIFS_attractor_eq_qArySet`,
  `IsQAryCantorSet`: base-$q$ expansion representation and IFS-attractor equivalence.
- `middleThirdCantor`, `middleThirdCantor_eq_qAryIFS_attractor`, `middleThirdCantor_isClosed`,
  `middleThirdCantor_eq_cantorSet`, `middleThirdCantor_isFSigma_and_isGDelta`: middle-third Cantor
  set properties.

## Source correspondence

- `preprintarticle.tex`:
  - Section 2.5: all declarations in this module.
- `Mathlib.Topology.Instances.CantorSet`: `middleThirdCantor_eq_cantorSet` bridges to
  `cantorSet`.
-/

@[expose] public section

namespace Papers.arxiv_2506_13103

open Set Filter Topology Metric Dynamics
open scoped ENNReal NNReal

/-! ### Section 2.5: `q`-Ary Expansion -/

section QAryExpansion

/-- The $a$-th base-$q$ affine contraction $T_a(x) = \frac{1}{q} x + \frac{a}{q}$ for
$q \ge 2$ and $0 \le a < q$. -/
noncomputable def qAryContraction (q : ℕ) (_hq : 2 ≤ q) (a : ℕ) (ha : a < q) :
    AffineContraction where
  ratio := 1 / (q : ℝ)
  shift := (a : ℝ) / (q : ℝ)
  ratio_nonneg := by positivity
  ratio_lt_one := by
    have hq' : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    exact (div_lt_one (by positivity)).mpr hq'
  shift_nonneg := by positivity
  ratio_add_shift_le_one := by
    have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
    rw [← add_div, div_le_one hqpos]
    have ha1 : (a : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ q)
    linarith

lemma qAryContraction_apply (q : ℕ) (hq : 2 ≤ q) (a : ℕ) (ha : a < q) (x : ℝ) :
    (qAryContraction q hq a ha).apply x = (1 / (q : ℝ)) * x + (a : ℝ) / (q : ℝ) :=
  rfl

/-- The affine IFS $\{T_a\}_{a \in A}$ associated with base $q \ge 2$ and a digit set
$A \subseteq \{0, \dots, q - 1\}$ with $|A| \ge 2$. -/
noncomputable def qAryIFS (q : ℕ) (hq : 2 ≤ q) (A : Finset ℕ) (hA_sub : ∀ a ∈ A, a < q)
    (hA_card : 2 ≤ A.card) : AffineIFS where
  numMaps := A.card
  two_le_numMaps := hA_card
  maps i :=
    let a := A.orderEmbOfFin rfl i
    qAryContraction q hq a (hA_sub a (A.orderEmbOfFin_mem rfl i))
  separated i j hij := by
    have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · left
      have ha_lt : A.orderEmbOfFin rfl i < A.orderEmbOfFin rfl j :=
        (A.orderEmbOfFin rfl).strictMono hlt
      simp only [qAryContraction_apply, mul_one, mul_zero, zero_add, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hqpos.le
      exact_mod_cast (by omega : 1 + A.orderEmbOfFin rfl i ≤ A.orderEmbOfFin rfl j)
    · right
      have ha_lt : A.orderEmbOfFin rfl j < A.orderEmbOfFin rfl i :=
        (A.orderEmbOfFin rfl).strictMono hgt
      simp only [qAryContraction_apply, mul_one, mul_zero, zero_add, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hqpos.le
      exact_mod_cast (by omega : 1 + A.orderEmbOfFin rfl j ≤ A.orderEmbOfFin rfl i)

/-- The stage-`n` closed cylinder interval
$\left[\sum_{k=0}^{n-1} \frac{a_k}{q^{k+1}}, \sum_{k=0}^{n-1} \frac{a_k}{q^{k+1}} +
\frac{1}{q^n}\right]$ of length $q^{-n}$ corresponding to a digit prefix `a : ℕ → ℕ`. -/
noncomputable def qAryCylinder (q n : ℕ) (a : ℕ → ℕ) : Set ℝ :=
  Icc (∑ k ∈ Finset.range n, (a k : ℝ) / (q : ℝ) ^ (k + 1))
      (∑ k ∈ Finset.range n, (a k : ℝ) / (q : ℝ) ^ (k + 1) + 1 / (q : ℝ) ^ n)

lemma qAryCylinder_def (q n : ℕ) (a : ℕ → ℕ) :
    qAryCylinder q n a =
      Icc (∑ k ∈ Finset.range n, (a k : ℝ) / (q : ℝ) ^ (k + 1))
          (∑ k ∈ Finset.range n, (a k : ℝ) / (q : ℝ) ^ (k + 1) + 1 / (q : ℝ) ^ n) :=
  rfl

/-- **Cylinder endpoint identity (Section 2.5)**: composing $T_{a_0} \circ \dots \circ T_{a_{n-1}}$
on `[0, 1]` yields the exact closed interval `qAryCylinder q n a` of length $q^{-n}$. -/
theorem qAryIFS_ifsEval_eq (q : ℕ) (hq : 2 ≤ q) (A : Finset ℕ) (hA_sub : ∀ a ∈ A, a < q)
    (hA_card : 2 ≤ A.card) (n : ℕ) (α : ℕ → Fin A.card) (x : ℝ) :
    ifsEval (fun i ↦ ((qAryIFS q hq A hA_sub hA_card).maps i).apply) n α x =
      (∑ k ∈ Finset.range n,
        ((A.orderEmbOfFin rfl (α k) : ℝ) / (q : ℝ) ^ (k + 1))) + x / (q : ℝ) ^ n := by
  dsimp only [qAryIFS]
  induction n generalizing x with
  | zero =>
    simp [ifsEval_zero]
  | succ n ih =>
    rw [ifsEval_succ, ih, qAryContraction_apply, Finset.sum_range_succ, pow_succ]
    ring

/-- The image of `[0, 1]` under $T_{a_0} \circ \dots \circ T_{a_{n-1}}$ equals the closed
cylinder interval `qAryCylinder q n (fun k ↦ A.orderEmbOfFin rfl (α k))`. -/
theorem qAryIFS_ifsEval_image_Icc (q : ℕ) (hq : 2 ≤ q) (A : Finset ℕ) (hA_sub : ∀ a ∈ A, a < q)
    (hA_card : 2 ≤ A.card) (n : ℕ) (α : ℕ → Fin A.card) :
    (ifsEval (fun i ↦ ((qAryIFS q hq A hA_sub hA_card).maps i).apply) n α) '' Icc (0 : ℝ) 1 =
      qAryCylinder q n (fun k ↦ A.orderEmbOfFin rfl (α k)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  ext y
  simp only [mem_image, mem_Icc, qAryCylinder_def, qAryIFS_ifsEval_eq]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · have : 0 ≤ x / (q : ℝ) ^ n := div_nonneg hx0 hqpos.le
      linarith
    · have : x / (q : ℝ) ^ n ≤ 1 / (q : ℝ) ^ n := div_le_div_of_nonneg_right hx1 hqpos.le
      linarith
  · rintro ⟨hy0, hy1⟩
    let S := ∑ k ∈ Finset.range n, ((A.orderEmbOfFin rfl (α k) : ℝ) / (q : ℝ) ^ (k + 1))
    refine ⟨(y - S) * (q : ℝ) ^ n, ⟨?_, ?_⟩, ?_⟩
    · exact mul_nonneg (sub_nonneg.mpr hy0) hqpos.le
    · have hsub : y - S ≤ 1 / (q : ℝ) ^ n := sub_le_iff_le_add'.mpr hy1
      calc
        (y - S) * (q : ℝ) ^ n ≤ (1 / (q : ℝ) ^ n) * (q : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hsub hqpos.le
        _ = 1 := one_div_mul_cancel hqpos.ne'
    · dsimp only [S]
      rw [mul_div_cancel_right₀ _ hqpos.ne']
      ring

/-- **Lipschitz bound (Section 2.5)**: each $n$-fold composition $T_{a_0} \circ \dots \circ
T_{a_{n-1}}$ is $q^{-n}$-Lipschitz continuous on `ℝ`. -/
theorem qAryIFS_ifsEval_lipschitzWith (q : ℕ) (hq : 2 ≤ q) (A : Finset ℕ) (hA_sub : ∀ a ∈ A, a < q)
    (hA_card : 2 ≤ A.card) (n : ℕ) (α : ℕ → Fin A.card) :
    LipschitzWith (Real.toNNReal (1 / (q : ℝ) ^ n))
      (ifsEval (fun i ↦ ((qAryIFS q hq A hA_sub hA_card).maps i).apply) n α) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hnonneg : 0 ≤ 1 / (q : ℝ) ^ n := by positivity
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hnonneg,
    qAryIFS_ifsEval_eq, qAryIFS_ifsEval_eq]
  have heq : (∑ k ∈ Finset.range n, (A.orderEmbOfFin rfl (α k) : ℝ) / (q : ℝ) ^ (k + 1)) +
      x / (q : ℝ) ^ n -
      ((∑ k ∈ Finset.range n, (A.orderEmbOfFin rfl (α k) : ℝ) / (q : ℝ) ^ (k + 1)) +
      y / (q : ℝ) ^ n) = (1 / (q : ℝ) ^ n) * (x - y) := by ring
  rw [heq, abs_mul, abs_of_nonneg hnonneg]

/-- The **base-$q$ expansion set** with allowed digit set `A ⊆ ℕ`:
$\{x \in [0, 1] \mid \exists a \in A^{\mathbb{N}},\, x = \sum_{n=1}^\infty a_n / q^n\}$. -/
def qArySet (q : ℕ) (A : Set ℕ) : Set ℝ :=
  {x ∈ Icc (0 : ℝ) 1 | ∃ a : ℕ → ℕ, (∀ n, a n ∈ A) ∧
    HasSum (fun n ↦ (a n : ℝ) / (q : ℝ) ^ (n + 1)) x}

lemma qArySet_def (q : ℕ) (A : Set ℕ) :
    qArySet q A = {x ∈ Icc (0 : ℝ) 1 | ∃ a : ℕ → ℕ, (∀ n, a n ∈ A) ∧
      HasSum (fun n ↦ (a n : ℝ) / (q : ℝ) ^ (n + 1)) x} :=
  rfl

/-- Every infinite digit string `a : ℕ → ℕ` with `a n < q` (`q ≥ 2`) produces a summable
base-$q$ series whose sum lies in `[0, 1]` and in every finite cylinder `qAryCylinder q n a`. -/
theorem qAry_hasSum_mem_cylinder {q : ℕ} (hq : 2 ≤ q) {a : ℕ → ℕ} (ha : ∀ n, a n < q) :
    Summable (fun n ↦ (a n : ℝ) / (q : ℝ) ^ (n + 1)) ∧
    (∑' n, (a n : ℝ) / (q : ℝ) ^ (n + 1)) ∈ Icc (0 : ℝ) 1 ∧
    ∀ n : ℕ, (∑' k, (a k : ℝ) / (q : ℝ) ^ (k + 1)) ∈ qAryCylinder q n a := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hinv_lt : (1 / (q : ℝ)) < 1 := (div_lt_one hqpos).mpr hq1
  have hgeom : Summable (fun n : ℕ ↦ ((q - 1 : ℝ) / (q : ℝ)) * (1 / (q : ℝ)) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hinv_lt).mul_left _
  have hsum : Summable (fun n ↦ (a n : ℝ) / (q : ℝ) ^ (n + 1)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
    have han1 : (a n : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast ha n
    have han : (a n : ℝ) ≤ (q : ℝ) - 1 := by linarith
    rw [pow_succ', div_mul_eq_mul_div, one_div_pow, mul_one_div, div_div, mul_comm (q : ℝ)]
    exact div_le_div_of_nonneg_right han (by positivity)
  have htail : ∀ n : ℕ,
      (∑' k, (a k : ℝ) / (q : ℝ) ^ (k + 1)) ∈ qAryCylinder q n a := by
    intro n
    rw [← hsum.sum_add_tsum_nat_add n]
    simp only [qAryCylinder_def, mem_Icc]
    refine ⟨?_, ?_⟩
    · have hnonneg : 0 ≤ ∑' i : ℕ, (a (i + n) : ℝ) / (q : ℝ) ^ (i + n + 1) :=
        tsum_nonneg fun _ ↦ by positivity
      linarith
    · have htsum_le :
          (∑' i : ℕ, (a (i + n) : ℝ) / (q : ℝ) ^ (i + n + 1)) ≤ 1 / (q : ℝ) ^ n := by
        have hgeom_n :
            Summable (fun i : ℕ ↦ ((q - 1 : ℝ) / (q : ℝ) ^ (n + 1)) * (1 / (q : ℝ)) ^ i) :=
          (summable_geometric_of_lt_one (by positivity) hinv_lt).mul_left _
        calc
          (∑' i : ℕ, (a (i + n) : ℝ) / (q : ℝ) ^ (i + n + 1))
            ≤ ∑' i : ℕ, ((q - 1 : ℝ) / (q : ℝ) ^ (n + 1)) * (1 / (q : ℝ)) ^ i := by
              refine (hsum.comp_injective (add_left_injective n)).tsum_le_tsum
                (fun i ↦ ?_) hgeom_n
              have han1 : (a (i + n) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast ha (i + n)
              have han : (a (i + n) : ℝ) ≤ (q : ℝ) - 1 := by linarith
              have hpow : (q : ℝ) ^ (i + n + 1) = (q : ℝ) ^ (n + 1) * (q : ℝ) ^ i := by
                rw [show i + n + 1 = (n + 1) + i by omega, pow_add]
              rw [hpow, one_div_pow, div_mul_eq_mul_div, mul_one_div, div_div,
                mul_comm ((q : ℝ) ^ i)]
              exact div_le_div_of_nonneg_right han (by positivity)
          _ = ((q - 1 : ℝ) / (q : ℝ) ^ (n + 1)) * (1 - 1 / (q : ℝ))⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hinv_lt]
          _ = 1 / (q : ℝ) ^ n := by
              have hsub_ne : (1 : ℝ) - 1 / (q : ℝ) ≠ 0 := sub_ne_zero.mpr hinv_lt.ne'
              rw [pow_succ']
              field_simp [hqpos.ne', hsub_ne]
      linarith
  have hmem0 : (∑' n, (a n : ℝ) / (q : ℝ) ^ (n + 1)) ∈ Icc (0 : ℝ) 1 := by
    simpa [qAryCylinder_def] using htail 0
  exact ⟨hsum, hmem0, htail⟩

/-- Stage-`n` set of `qAryIFS` equals the union of `qAryCylinder q n` over digit words in `A^n`. -/
theorem qAryIFS_stageSet_eq (q : ℕ) (hq : 2 ≤ q) (A : Finset ℕ) (hA_sub : ∀ a ∈ A, a < q)
    (hA_card : 2 ≤ A.card) (n : ℕ) :
    (qAryIFS q hq A hA_sub hA_card).stageSet n =
      ⋃ (w : Fin n → ℕ) (_ : ∀ k, w k ∈ A),
        qAryCylinder q n (fun k ↦ if hk : k < n then w ⟨k, hk⟩ else 0) := by
  induction n with
  | zero =>
    ext x
    simp [qAryCylinder_def]
  | succ n ih =>
    rw [AffineIFS.stageSet_succ, ih, AffineIFS.hutchinson_def]
    ext x
    simp only [mem_iUnion, mem_image, exists_prop]
    constructor
    · rintro ⟨i, y, ⟨w, hwA, hy⟩, rfl⟩
      let a0 := A.orderEmbOfFin rfl i
      let w' : Fin (n + 1) → ℕ := Fin.cases a0 w
      have hw'A : ∀ k, w' k ∈ A := by
        intro k
        refine Fin.cases ?_ (fun j ↦ hwA j) k
        exact A.orderEmbOfFin_mem rfl i
      refine ⟨w', hw'A, ?_⟩
      simp only [qAryCylinder_def, mem_Icc] at hy ⊢
      dsimp only [qAryIFS]
      rw [qAryContraction_apply]
      have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
      have hinv_nonneg : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
      have hsum_eq : (∑ k ∈ Finset.range (n + 1),
          ((if hk : k < n + 1 then w' ⟨k, hk⟩ else 0 : ℕ) : ℝ) / (q : ℝ) ^ (k + 1)) =
          (a0 : ℝ) / (q : ℝ) + (1 / (q : ℝ)) *
          (∑ k ∈ Finset.range n, ((if hk : k < n then w ⟨k, hk⟩ else 0 : ℕ) : ℝ) /
            (q : ℝ) ^ (k + 1)) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.zero_lt_succ, ↓reduceDIte, zero_add, pow_one]
        have hw0 : w' ⟨0, Nat.zero_lt_succ n⟩ = a0 := rfl
        rw [hw0, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k < n := Finset.mem_range.mp hk
        have hkn1 : k + 1 < n + 1 := Nat.succ_lt_succ hkn
        simp only [hkn, hkn1, ↓reduceDIte]
        have hwk : w' ⟨k + 1, hkn1⟩ = w ⟨k, hkn⟩ := rfl
        rw [hwk, pow_succ']
        ring
      rw [hsum_eq]
      have hmul1 := mul_le_mul_of_nonneg_left hy.1 hinv_nonneg
      have hmul2 := mul_le_mul_of_nonneg_left hy.2 hinv_nonneg
      have hpow : 1 / (q : ℝ) ^ (n + 1) = (1 / (q : ℝ)) * (1 / (q : ℝ) ^ n) := by
        rw [pow_succ', one_div_mul_one_div]
      rw [hpow]
      refine ⟨by linarith, by linarith⟩
    · rintro ⟨w, hwA, hx⟩
      have hw0 : w ⟨0, Nat.zero_lt_succ n⟩ ∈ A := hwA ⟨0, Nat.zero_lt_succ n⟩
      have hrange : w ⟨0, Nat.zero_lt_succ n⟩ ∈ Set.range (A.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hw0
      obtain ⟨i, hi_eq⟩ := hrange
      let w' : Fin n → ℕ := fun j ↦ w j.succ
      have hw'A : ∀ j, w' j ∈ A := fun j ↦ hwA j.succ
      have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
      let y := (x - (w ⟨0, Nat.zero_lt_succ n⟩ : ℝ) / (q : ℝ)) * (q : ℝ)
      refine ⟨i, y, ⟨w', hw'A, ?_⟩, ?_⟩
      · simp only [qAryCylinder_def, mem_Icc] at hx ⊢
        have hsum_eq : (∑ k ∈ Finset.range (n + 1),
            ((if hk : k < n + 1 then w ⟨k, hk⟩ else 0 : ℕ) : ℝ) / (q : ℝ) ^ (k + 1)) =
            (w ⟨0, Nat.zero_lt_succ n⟩ : ℝ) / (q : ℝ) + (1 / (q : ℝ)) *
            (∑ k ∈ Finset.range n, ((if hk : k < n then w' ⟨k, hk⟩ else 0 : ℕ) : ℝ) /
              (q : ℝ) ^ (k + 1)) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.zero_lt_succ, ↓reduceDIte, zero_add, pow_one, add_comm]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k < n := Finset.mem_range.mp hk
          have hkn1 : k + 1 < n + 1 := Nat.succ_lt_succ hkn
          simp only [hkn, hkn1, ↓reduceDIte]
          have hwk : w ⟨k + 1, hkn1⟩ = w' ⟨k, hkn⟩ := rfl
          rw [hwk, pow_succ']
          ring
        rw [hsum_eq] at hx
        have hpow : 1 / (q : ℝ) ^ (n + 1) = (1 / (q : ℝ)) * (1 / (q : ℝ) ^ n) := by
          rw [pow_succ', one_div_mul_one_div]
        rw [hpow] at hx
        dsimp only [y]
        refine ⟨?_, ?_⟩
        · have h0 : (1 / (q : ℝ)) *
              (∑ k ∈ Finset.range n, ((if hk : k < n then w' ⟨k, hk⟩ else 0 : ℕ) : ℝ) /
                (q : ℝ) ^ (k + 1)) ≤ x - (w ⟨0, Nat.zero_lt_succ n⟩ : ℝ) / (q : ℝ) := by
            linarith [hx.1]
          calc
            ∑ k ∈ Finset.range n,
                ((if hk : k < n then w' ⟨k, hk⟩ else 0 : ℕ) : ℝ) / (q : ℝ) ^ (k + 1)
              = ((1 / (q : ℝ)) * (∑ k ∈ Finset.range n,
                  ((if hk : k < n then w' ⟨k, hk⟩ else 0 : ℕ) : ℝ) / (q : ℝ) ^ (k + 1))) *
                  (q : ℝ) := by field_simp [hqpos.ne']
            _ ≤ (x - (w ⟨0, Nat.zero_lt_succ n⟩ : ℝ) / (q : ℝ)) * (q : ℝ) :=
                  mul_le_mul_of_nonneg_right h0 hqpos.le
        · have h1 : x - (w ⟨0, Nat.zero_lt_succ n⟩ : ℝ) / (q : ℝ) ≤
              (1 / (q : ℝ)) * ((∑ k ∈ Finset.range n,
                ((if hk : k < n then w' ⟨k, hk⟩ else 0 : ℕ) : ℝ) / (q : ℝ) ^ (k + 1)) +
                1 / (q : ℝ) ^ n) := by linarith [hx.2]
          calc
            (x - (w ⟨0, Nat.zero_lt_succ n⟩ : ℝ) / (q : ℝ)) * (q : ℝ)
              ≤ ((1 / (q : ℝ)) * ((∑ k ∈ Finset.range n,
                  ((if hk : k < n then w' ⟨k, hk⟩ else 0 : ℕ) : ℝ) / (q : ℝ) ^ (k + 1)) +
                  1 / (q : ℝ) ^ n)) * (q : ℝ) := mul_le_mul_of_nonneg_right h1 hqpos.le
            _ = _ := by field_simp [hqpos.ne']
      · dsimp only [qAryIFS, y]
        rw [qAryContraction_apply, hi_eq]
        field_simp [hqpos.ne']
        ring

private lemma qAryCylinder_last_digit_le {q n : ℕ} (hq : 2 ≤ q) {d : ℕ} (hd : d < q) :
    (d : ℝ) / (q : ℝ) ^ (n + 1) + 1 / (q : ℝ) ^ (n + 1) ≤ 1 / (q : ℝ) ^ n := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hle : (d : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : d + 1 ≤ q)
  rw [← add_div, pow_succ', ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_one hqpos).mpr hle) (by positivity)

/-- **Attractor equals $q$-ary expansion set (Section 2.5)**: for $q \ge 2$ and
$A \subseteq \{0, \dots, q - 1\}$ with $|A| \ge 2$, the attractor of `qAryIFS q hq A` equals
`qArySet q (A : Set ℕ)`. -/
theorem qAryIFS_attractor_eq_qArySet (q : ℕ) (hq : 2 ≤ q) (A : Finset ℕ) (hA_sub : ∀ a ∈ A, a < q)
    (hA_card : 2 ≤ A.card) :
    (qAryIFS q hq A hA_sub hA_card).attractor = qArySet q (A : Set ℕ) := by
  ext x
  simp only [AffineIFS.attractor_def, mem_iInter, qAryIFS_stageSet_eq, mem_iUnion, exists_prop,
    qArySet_def, mem_ofPred_eq, Finset.mem_coe]
  constructor
  · intro hx
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨w, _, hw⟩ := hx 0
      simpa [qAryCylinder_def] using hw
    have hstep : ∀ (n : ℕ) (w : Fin (n + 1) → ℕ), (∀ k, w k ∈ A) →
        x ∈ qAryCylinder q (n + 1) (fun k ↦ if hk : k < n + 1 then w ⟨k, hk⟩ else 0) →
        x ∈ qAryCylinder q n (fun k ↦ if hk : k < n then w ⟨k, Nat.lt_succ_of_lt hk⟩ else 0) := by
      intro n w hwA hw
      simp only [qAryCylinder_def, mem_Icc] at hw ⊢
      rw [Finset.sum_range_succ] at hw
      simp only [Nat.lt_succ_self, ↓reduceDIte] at hw
      have hlast_nonneg : 0 ≤ (w ⟨n, Nat.lt_succ_self n⟩ : ℝ) / (q : ℝ) ^ (n + 1) := by
        positivity
      have hlast_le := qAryCylinder_last_digit_le (n := n) hq
        (hA_sub _ (hwA ⟨n, Nat.lt_succ_self n⟩))
      have hsum_congr : (∑ k ∈ Finset.range n,
          ((if hk : k < n + 1 then w ⟨k, hk⟩ else 0 : ℕ) : ℝ) / (q : ℝ) ^ (k + 1)) =
          (∑ k ∈ Finset.range n,
          ((if hk : k < n then w ⟨k, Nat.lt_succ_of_lt hk⟩ else 0 : ℕ) : ℝ) /
            (q : ℝ) ^ (k + 1)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k < n := Finset.mem_range.mp hk
        simp [hkn, Nat.lt_succ_of_lt hkn]
      rw [hsum_congr] at hw
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have htrunc : ∀ (m n : ℕ) (hmn : m ≤ n) (w : Fin n → ℕ), (∀ k, w k ∈ A) →
        x ∈ qAryCylinder q n (fun k ↦ if hk : k < n then w ⟨k, hk⟩ else 0) →
        x ∈ qAryCylinder q m
          (fun k ↦ if hk : k < m then w ⟨k, Nat.lt_of_lt_of_le hk hmn⟩ else 0) := by
      intro m n hmn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      induction d with
      | zero =>
        intro w _ hw
        simpa using hw
      | succ d ihd =>
        intro w hwA hw
        have hw' := hstep (m + d) w hwA hw
        exact ihd (Nat.le_add_right m d) (fun k ↦ w ⟨k.1, Nat.lt_succ_of_lt k.2⟩)
          (fun k ↦ hwA _) hw'
    let GoodPrefix : ∀ m : ℕ, (Fin m → ℕ) → Prop := fun m u ↦
      (∀ k, u k ∈ A) ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ (hmn : m ≤ n) (w : Fin n → ℕ),
        (∀ k, w k ∈ A) ∧
        x ∈ qAryCylinder q n (fun k ↦ if hk : k < n then w ⟨k, hk⟩ else 0) ∧
        ∀ k : Fin m, w ⟨k.1, Nat.lt_of_lt_of_le k.2 hmn⟩ = u k
    have hex_step : ∀ (m : ℕ) (u : Fin m → ℕ), GoodPrefix m u →
        ∃ d ∈ A, GoodPrefix (m + 1) (Fin.snoc u d) := by
      intro m u ⟨huA, hinf⟩
      have hex_d : ∃ d ∈ A, ∀ N : ℕ, ∃ n ≥ N, ∃ (hmn : m + 1 ≤ n) (w : Fin n → ℕ),
          (∀ k, w k ∈ A) ∧
          x ∈ qAryCylinder q n (fun k ↦ if hk : k < n then w ⟨k, hk⟩ else 0) ∧
          (∀ k : Fin m, w ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_of_succ_le hmn)⟩ = u k) ∧
          w ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hmn⟩ = d := by
        by_contra! hno
        choose B hB using hno
        let M := max (m + 1) (A.attach.sup (fun d ↦ B d.1 d.2) + 1)
        obtain ⟨n, hnM, hmn, w, hwA, hw, hw_eq⟩ := hinf M
        have hmn1 : m + 1 ≤ n := le_trans (le_max_left _ _) hnM
        have hdm : w ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hmn1⟩ ∈ A := hwA _
        have hB_le : B (w ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hmn1⟩) hdm ≤
            A.attach.sup (fun d ↦ B d.1 d.2) :=
          Finset.le_sup (f := fun d ↦ B d.1 d.2) (Finset.mem_attach A ⟨_, hdm⟩)
        have hn_ge : B (w ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hmn1⟩) hdm ≤ n := by
          have := le_max_right (m + 1) (A.attach.sup (fun d ↦ B d.1 d.2) + 1)
          omega
        exact hB _ hdm n hn_ge hmn1 w hwA hw hw_eq rfl
      obtain ⟨d, hdA, hinf_d⟩ := hex_d
      refine ⟨d, hdA, ?_, ?_⟩
      · intro k
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simpa using hdA
        · simpa using huA j
      · intro N
        obtain ⟨n, hnN, hmn1, w, hwA, hw, hw_eq, hw_last⟩ := hinf_d N
        refine ⟨n, hnN, hmn1, w, hwA, hw, fun k ↦ ?_⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simpa using hw_last
        · simpa using hw_eq j
    have hgood0 : GoodPrefix 0 Fin.elim0 := by
      refine ⟨fun k ↦ Fin.elim0 k, fun N ↦ ?_⟩
      obtain ⟨w, hwA, hw⟩ := hx N
      exact ⟨N, le_rfl, Nat.zero_le N, w, hwA, hw, fun k ↦ Fin.elim0 k⟩
    let tower : ∀ m : ℕ, {u : Fin m → ℕ // GoodPrefix m u} :=
      Nat.rec ⟨Fin.elim0, hgood0⟩ fun m prev ↦
        let h := hex_step m prev.1 prev.2
        ⟨Fin.snoc prev.1 h.choose, h.choose_spec.2⟩
    let a : ℕ → ℕ := fun k ↦ (tower (k + 1)).1 (Fin.last k)
    have haA : ∀ k, a k ∈ A := fun k ↦ (tower (k + 1)).2.1 (Fin.last k)
    have ha_lt : ∀ k, a k < q := fun k ↦ hA_sub (a k) (haA k)
    obtain ⟨hsum, _, _⟩ := qAry_hasSum_mem_cylinder hq ha_lt
    have htower_eq : ∀ (m k : ℕ) (hkm : k < m), (tower m).1 ⟨k, hkm⟩ = a k := by
      intro m
      induction m with
      | zero => intro k hkm; omega
      | succ m ihm =>
        intro k hkm
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkm) with hlt | rfl
        · have hsnoc : (tower (m + 1)).1 ⟨k, hkm⟩ = (tower m).1 ⟨k, hlt⟩ := by
            dsimp only [tower]
            exact Fin.snoc_castSucc _ _ (⟨k, hlt⟩ : Fin m)
          exact hsnoc.trans (ihm k hlt)
        · rfl
    have hcyl_a : ∀ m : ℕ, x ∈ qAryCylinder q m a := by
      intro m
      obtain ⟨n, _, hmn, w, hwA, hw, hw_eq⟩ := (tower m).2.2 m
      have hxm := htrunc m n hmn w hwA hw
      have hcongr : (∑ k ∈ Finset.range m,
          ((if hk : k < m then w ⟨k, Nat.lt_of_lt_of_le hk hmn⟩ else 0 : ℕ) : ℝ) /
            (q : ℝ) ^ (k + 1)) =
          ∑ k ∈ Finset.range m, (a k : ℝ) / (q : ℝ) ^ (k + 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k < m := Finset.mem_range.mp hk
        simp only [hkm, ↓reduceDIte]
        rw [hw_eq ⟨k, hkm⟩, htower_eq m k hkm]
      simpa only [qAryCylinder_def, hcongr] using hxm
    have hx_eq : (∑' k, (a k : ℝ) / (q : ℝ) ^ (k + 1)) = x := by
      refine tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
      have hinv1 : (1 / (q : ℝ)) < 1 := (div_lt_one (by positivity)).mpr hq1
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hinv1
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have hxn := hcyl_a n
      simp only [qAryCylinder_def, mem_Icc] at hxn
      rw [Real.dist_eq, abs_lt]
      have hpow_le : 1 / (q : ℝ) ^ n ≤ (1 / (q : ℝ)) ^ N := by
        rw [← one_div_pow]
        exact pow_le_pow_of_le_one (by positivity) hinv1.le hn
      refine ⟨by linarith [hxn.2, hpow_le], by linarith [hxn.1]⟩
    refine ⟨hxIcc, a, haA, ?_⟩
    rw [← hx_eq]
    exact hsum.hasSum
  · rintro ⟨_, a, haA, hsum⟩ n
    obtain ⟨_, _, hcyl⟩ := qAry_hasSum_mem_cylinder hq (fun k ↦ hA_sub (a k) (haA k))
    rw [hsum.tsum_eq] at hcyl
    refine ⟨fun i ↦ a i.1, fun i ↦ haA i.1, ?_⟩
    have hcongr : (∑ k ∈ Finset.range n,
        ((if hk : k < n then a k else 0 : ℕ) : ℝ) / (q : ℝ) ^ (k + 1)) =
        ∑ k ∈ Finset.range n, (a k : ℝ) / (q : ℝ) ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [Finset.mem_range.mp hk]
    simpa only [qAryCylinder_def, hcongr] using hcyl n

/-- A subset `Γ ⊆ [0, 1]` admits a **$q$-ary expansion representation** if `Γ = qArySet q A`
for some base `q ≥ 2` and digit set `A ⊆ {0, ..., q - 1}` of size `≥ 2`. -/
def IsQAryCantorSet (Γ : Set ℝ) : Prop :=
  ∃ (q : ℕ) (A : Finset ℕ), 2 ≤ q ∧ (∀ a ∈ A, a < q) ∧ 2 ≤ A.card ∧ Γ = qArySet q (A : Set ℕ)

lemma isQAryCantorSet_def (Γ : Set ℝ) :
    IsQAryCantorSet Γ =
      ∃ (q : ℕ) (A : Finset ℕ), 2 ≤ q ∧ (∀ a ∈ A, a < q) ∧ 2 ≤ A.card ∧
        Γ = qArySet q (A : Set ℕ) :=
  rfl

/-- The classical middle-third Cantor set $C = \{x \in [0, 1] \mid x = \sum_{n=1}^\infty a_n / 3^n,
\; a_n \in \{0, 2\}\}$. -/
def middleThirdCantor : Set ℝ :=
  qArySet 3 ({0, 2} : Set ℕ)

lemma middleThirdCantor_def :
    middleThirdCantor = qArySet 3 ({0, 2} : Set ℕ) :=
  rfl

/-- Digit set `{0, 2} ⊆ {0, 1, 2}` for the middle-third Cantor set. -/
def middleThirdDigits : Finset ℕ := {0, 2}

lemma middleThirdDigits_def : middleThirdDigits = {0, 2} :=
  rfl

lemma middleThirdDigits_sub : ∀ a ∈ middleThirdDigits, a < 3 := by
  intro a ha
  simp only [middleThirdDigits_def, Finset.mem_insert, Finset.mem_singleton] at ha
  omega

lemma middleThirdDigits_card : 2 ≤ middleThirdDigits.card := by decide

/-- The middle-third Cantor set is the attractor of the ternary IFS `qAryIFS 3 {0, 2}`. -/
theorem middleThirdCantor_eq_qAryIFS_attractor :
    middleThirdCantor =
      (qAryIFS 3 (by decide) middleThirdDigits middleThirdDigits_sub
        middleThirdDigits_card).attractor := by
  rw [qAryIFS_attractor_eq_qArySet]
  simp [middleThirdCantor_def, middleThirdDigits_def]

/-- The middle-third Cantor set is closed in `ℝ`. -/
theorem middleThirdCantor_isClosed : IsClosed middleThirdCantor := by
  rw [middleThirdCantor_eq_qAryIFS_attractor]
  exact (qAryIFS 3 (by decide) middleThirdDigits middleThirdDigits_sub
    middleThirdDigits_card).attractor_nonempty_isCompact.2.isClosed

/-- The middle-third Cantor set is a subset of `[0, 1]`. -/
theorem middleThirdCantor_subset_Icc : middleThirdCantor ⊆ Icc (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- The classical middle-third Cantor set coincides with Mathlib's canonical `cantorSet`. -/
theorem middleThirdCantor_eq_cantorSet : middleThirdCantor = cantorSet := by
  rw [cantorSet_eq_zero_two_ofDigits]
  ext x
  simp only [middleThirdCantor_def, qArySet_def, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
    Real.ofDigits, Real.ofDigitsTerm]
  constructor
  · rintro ⟨_, a, ha, hsum⟩
    refine ⟨fun n ↦ if a n = 0 then 0 else 2, fun n ↦ by dsimp only; split_ifs <;> decide, ?_⟩
    rw [← hsum.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rcases ha n with h0 | h2
    · simp [h0]
    · simp [h2, div_eq_mul_inv]
  · rintro ⟨a, ha, rfl⟩
    let b : ℕ → ℕ := fun n ↦ (a n : ℕ)
    have hb_mem : ∀ n, b n = 0 ∨ b n = 2 := by
      intro n
      have hne : a n ≠ 1 := ha n
      have hlt : (a n : ℕ) < 3 := (a n).isLt
      have hne_nat : (a n : ℕ) ≠ 1 := fun h ↦ hne (Fin.ext h)
      dsimp only [b]
      omega
    have hb_lt : ∀ n, b n < 3 := fun n ↦ (a n).isLt
    obtain ⟨hsum, hxIcc, _⟩ := qAry_hasSum_mem_cylinder (by decide : 2 ≤ 3) hb_lt
    have hterm : ∀ n, (b n : ℝ) / ((3 : ℕ) : ℝ) ^ (n + 1) =
        ((a n : ℕ) : ℝ) * (((3 : ℕ) : ℝ) ^ (n + 1))⁻¹ := by
      intro n
      dsimp only [b]
      rw [div_eq_mul_inv]
    simp_rw [← hterm]
    exact ⟨hxIcc, b, hb_mem, hsum.hasSum⟩

/-- The middle-third Cantor set is simultaneously $F_\sigma$ and $G_\delta$ in `[0, 1]`
(Section 2.1). -/
theorem middleThirdCantor_isFSigma_and_isGDelta :
    IsFSigmaOnIcc middleThirdCantor ∧ IsGDeltaOnIcc middleThirdCantor :=
  ⟨isClosed_Icc_isFSigma middleThirdCantor_subset_Icc middleThirdCantor_isClosed,
   isClosed_Icc_isGDelta middleThirdCantor_subset_Icc middleThirdCantor_isClosed⟩

end QAryExpansion

end Papers.arxiv_2506_13103
