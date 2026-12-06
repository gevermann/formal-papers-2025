module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjie Shi, Chengjie Yu, "Sharp
   Gagliardo-Nirenberg inequality and logarithmic Sobolev inequality on integer lattices",
   arXiv:2511.00393, https://arxiv.org/abs/2511.00393v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntCuboid
public import PaperLib.Combinatorics.SimpleGraph.OneForm

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Papers.arxiv_2511_00393.BrascampLiebInequality
import Papers.arxiv_2511_00393.BrascampLiebRigidity
import Papers.arxiv_2511_00393.DirectionalVariation
import Papers.arxiv_2511_00393.EntropyVariation
import Papers.arxiv_2511_00393.LatticeDifferential

/-!
# Sharp Discrete Gagliardo–Nirenberg, Sobolev, and Isoperimetric Inequalities on Integer Lattices

This module formalizes the sharp discrete Gagliardo–Nirenberg inequality, the sharp discrete
Sobolev inequality, the sharp discrete isoperimetric inequality, and their cuboid and cube rigidity
characterizations on $\mathbb{Z}^n$ (`Fin n → ℤ`, $n \ge 2$) from Yongjie Shi and Chengjie Yu,
*"Sharp Gagliardo-Nirenberg inequality and logarithmic Sobolev inequality on integer lattices"*
(`arXiv:2511.00393v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Sharp discrete Gagliardo–Nirenberg inequality and cuboid rigidity**:
   $\|f\|_{n/(n-1)} \le \frac{1}{2} \prod_{i=1}^n \|\partial_i f\|_1^{1/n}$ for finitely supported
   $f : \mathbb{Z}^n \to \mathbb{R}$ ($n \ge 2$), with equality if and only if
   $f = c \cdot \mathbf{1}_A$ for some integer cuboid $A \subseteq \mathbb{Z}^n$.
2. **Sharp discrete Sobolev inequality and cube rigidity**:
   $\|f\|_{n/(n-1)} \le \frac{1}{2n} \|df\|_1$ with equality if and only if
   $f = c \cdot \mathbf{1}_Q$ for an integer cube $Q \subseteq \mathbb{Z}^n$.
3. **Sharp discrete isoperimetric inequality and cube rigidity**:
   $|A|^{n-1} \le \frac{1}{2^n n^n} |\partial A|^n$ for finite $A \subseteq \mathbb{Z}^n$
   ($n \ge 2$), with equality if and only if $A = \emptyset$ or $A$ is an integer cube (and
   equivalently $A$ is an integer cube when $A$ is nonempty).

## Main declarations

- `Papers.arxiv_2511_00393.support_indicator_one_finite`,
  `Papers.arxiv_2511_00393.support_smul_indicator_one_finite`: finite-support helpers for
  indicators and scaled indicators of finite sets.
- `Papers.arxiv_2511_00393.lpNorm_le_half_prod_latticePartial_rpow`,
  `Papers.arxiv_2511_00393.lpNorm_eq_half_prod_latticePartial_rpow_iff`: sharp discrete
  Gagliardo–Nirenberg inequality and cuboid rigidity on $\mathbb{Z}^n$.
- `Papers.arxiv_2511_00393.lpNorm_le_inv_two_mul_oneFormLpNorm_graphDiff`,
  `Papers.arxiv_2511_00393.lpNorm_eq_inv_two_mul_oneFormLpNorm_graphDiff_iff`: sharp discrete
  Sobolev inequality and cube rigidity on $\mathbb{Z}^n$.
- `Papers.arxiv_2511_00393.ncard_pow_le_inv_pow_mul_edgeBoundarySet_pow`,
  `Papers.arxiv_2511_00393.ncard_pow_eq_inv_pow_mul_edgeBoundarySet_pow_iff`,
  `Papers.arxiv_2511_00393.ncard_pow_eq_edgeBoundarySet_pow_iff_of_nonempty`: sharp discrete
  isoperimetric inequality and cube rigidity on $\mathbb{Z}^n$.

## Source correspondence

- `Sharp-Gagliardo-Nirenberg-2025-10-30.tex` (`arXiv:2511.00393v1`), Section 1 and Section 3:
  - Sharp Gagliardo–Nirenberg inequality and cuboid rigidity (Theorem 1.1 / Eq. (1.1),
    lines 140–146 and 333–369):
    `Papers.arxiv_2511_00393.lpNorm_le_half_prod_latticePartial_rpow`,
    `Papers.arxiv_2511_00393.lpNorm_eq_half_prod_latticePartial_rpow_iff`.
  - Sharp Sobolev inequality and cube rigidity (Corollary 1.1 / Eq. (1.2),
    lines 148–154 and 371–377):
    `Papers.arxiv_2511_00393.lpNorm_le_inv_two_mul_oneFormLpNorm_graphDiff`,
    `Papers.arxiv_2511_00393.lpNorm_eq_inv_two_mul_oneFormLpNorm_graphDiff_iff`.
  - Sharp isoperimetric inequality and cube rigidity (Eq. (1.3), lines 156–160):
    `Papers.arxiv_2511_00393.ncard_pow_le_inv_pow_mul_edgeBoundarySet_pow`,
    `Papers.arxiv_2511_00393.ncard_pow_eq_inv_pow_mul_edgeBoundarySet_pow_iff`,
    `Papers.arxiv_2511_00393.ncard_pow_eq_edgeBoundarySet_pow_iff_of_nonempty`.

## Formalization Notes

- In Eq. (1.3) (`Sharp-Gagliardo-Nirenberg-2025-10-30.tex`, `arXiv:2511.00393v1`,
  Section 1, lines 156–160), equality $|A|^{n-1} = \frac{1}{2^n n^n} |\partial A|^n$ also holds
  trivially for $A = \emptyset$ when $n \ge 2$ (whereas cubes as defined in lines 234–236 are
  nonempty). Here the rigidity characterization is stated both
  unconditionally (`A = ∅ ∨ IsIntCube A` in
  `Papers.arxiv_2511_00393.ncard_pow_eq_inv_pow_mul_edgeBoundarySet_pow_iff`) and for nonempty
  subsets $A$ (`IsIntCube A` in
  `Papers.arxiv_2511_00393.ncard_pow_eq_edgeBoundarySet_pow_iff_of_nonempty`).
-/

public section

namespace Papers.arxiv_2511_00393

open scoped ENNReal
open Combinatorics.Grid SimpleGraph

/-! ### Finite-product and support helpers -/

section AlgebraicAndSupportHelpers

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact mul_le_mul (hle a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hle a (Finset.mem_insert_self a s)))

private lemma eq_of_le_of_prod_eq_of_pos {ι : Type*} {s : Finset ι} {u v : ι → ℝ}
    (hu : ∀ i ∈ s, 0 < u i) (hle : ∀ i ∈ s, u i ≤ v i)
    (hprod : ∏ i ∈ s, u i = ∏ i ∈ s, v i) :
    ∀ i ∈ s, u i = v i := by
  classical
  intro i hi
  refine le_antisymm (hle i hi) (le_of_not_gt fun hlt ↦ ?_)
  have hrest_pos : 0 < ∏ j ∈ s.erase i, u j :=
    Finset.prod_pos fun j hj ↦ hu j (Finset.mem_of_mem_erase hj)
  have hrest_le : ∏ j ∈ s.erase i, u j ≤ ∏ j ∈ s.erase i, v j :=
    prod_le_prod_nonneg (s.erase i) (fun j hj ↦ (hu j (Finset.mem_of_mem_erase hj)).le)
      (fun j hj ↦ hle j (Finset.mem_of_mem_erase hj))
  have hstrict : u i * ∏ j ∈ s.erase i, u j < v i * ∏ j ∈ s.erase i, v j := by
    calc
      u i * ∏ j ∈ s.erase i, u j
        < v i * ∏ j ∈ s.erase i, u j := mul_lt_mul_of_pos_right hlt hrest_pos
      _ ≤ v i * ∏ j ∈ s.erase i, v j :=
          mul_le_mul_of_nonneg_left hrest_le ((hu i hi).le.trans (hle i hi))
  rw [Finset.mul_prod_erase s u hi, Finset.mul_prod_erase s v hi] at hstrict
  exact hstrict.ne hprod

/-- For any finite set $A \subseteq \alpha$, the indicator function $\mathbf{1}_A : \alpha \to
\mathbb{R}$ has finite support. -/
lemma support_indicator_one_finite {α : Type*} {A : Set α} (hA : A.Finite) :
    (A.indicator (1 : α → ℝ)).support.Finite :=
  hA.subset fun _ hz ↦ by
    by_contra hzA
    exact hz (Set.indicator_of_notMem hzA _)

/-- For any real scalar $c \in \mathbb{R}$ and any finite set $A \subseteq \alpha$, the scaled
indicator function $c \cdot \mathbf{1}_A : \alpha \to \mathbb{R}$ has finite support. -/
lemma support_smul_indicator_one_finite {α : Type*} (c : ℝ) {A : Set α} (hA : A.Finite) :
    (c • A.indicator (1 : α → ℝ)).support.Finite :=
  (support_indicator_one_finite hA).subset (Function.support_const_smul_subset c _)

end AlgebraicAndSupportHelpers

/-! ### Sharp discrete Gagliardo–Nirenberg inequality and cuboid rigidity -/

section GagliardoNirenberg

private lemma prod_coordMax_abs_rpow_le_half_prod_latticePartial {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) :
    (∏ i : Fin n,
        MeasureTheory.lpNorm (coordMax i (fun z ↦ |f z|)) 1 MeasureTheory.Measure.count) ^
        (1 / (n : ℝ)) ≤
      (1 / 2 : ℝ) * ∏ i : Fin n,
        MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count ^
          (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [prod_rpow_eq Finset.univ (fun _ _ ↦ MeasureTheory.lpNorm_nonneg)]
  have hterm : ∀ i : Fin n,
      MeasureTheory.lpNorm (coordMax i (fun z ↦ |f z|)) 1 MeasureTheory.Measure.count ^
          (1 / (n : ℝ)) ≤
        (1 / 2 : ℝ) ^ (1 / (n : ℝ)) *
          MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count ^
            (1 / (n : ℝ)) := fun i ↦ by
    rw [← Real.mul_rpow (by positivity) MeasureTheory.lpNorm_nonneg]
    exact Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg
      (lpNorm_one_coordMax_abs_le_half_lpNorm_one_latticePartial i hf) (by positivity)
  calc
    ∏ i : Fin n,
        MeasureTheory.lpNorm (coordMax i (fun z ↦ |f z|)) 1 MeasureTheory.Measure.count ^
          (1 / (n : ℝ))
      ≤ ∏ i : Fin n,
          ((1 / 2 : ℝ) ^ (1 / (n : ℝ)) *
            MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count ^
              (1 / (n : ℝ))) :=
        prod_le_prod_nonneg Finset.univ
          (fun _ _ ↦ Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
          (fun i _ ↦ hterm i)
    _ = (∏ _i : Fin n, (1 / 2 : ℝ) ^ (1 / (n : ℝ))) *
          ∏ i : Fin n,
            MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count ^
              (1 / (n : ℝ)) := Finset.prod_mul_distrib
    _ = (1 / 2 : ℝ) * ∏ i : Fin n,
          MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count ^
            (1 / (n : ℝ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity), one_div_mul_cancel hn_pos.ne', Real.rpow_one]

/-- **Sharp discrete Gagliardo–Nirenberg inequality** on $\mathbb{Z}^n$: for $n \ge 2$ and any
finitely supported function $f : \mathbb{Z}^n \to \mathbb{R}$,
$$\|f\|_{n/(n-1)} \le \frac{1}{2} \prod_{i=1}^n \|\partial_i f\|_1^{1/n}.$$ -/
theorem lpNorm_le_half_prod_latticePartial_rpow {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) :
    MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
      MeasureTheory.Measure.count ≤
      (1 / 2 : ℝ) * ∏ i : Fin n,
        MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count ^
          (1 / (n : ℝ)) := by
  have haesm : MeasureTheory.AEStronglyMeasurable f MeasureTheory.Measure.count :=
    (memLp_count_of_support_finite (p := 1) hf).aestronglyMeasurable
  have habs_fin : (fun z : Fin n → ℤ ↦ |f z|).support.Finite :=
    hf.subset fun z hz ↦ by simpa using hz
  rw [← MeasureTheory.lpNorm_fun_abs haesm]
  exact (lpNorm_le_prod_coordMax_rpow hn habs_fin (fun z ↦ abs_nonneg (f z))).trans
    (prod_coordMax_abs_rpow_le_half_prod_latticePartial (by omega) hf)

private lemma lpNorm_eq_half_prod_latticePartial_rpow_of_isIntCuboid {n : ℕ} (hn : 2 ≤ n)
    (c : ℝ) {A : Set (Fin n → ℤ)} (hA : IsIntCuboid A) :
    MeasureTheory.lpNorm (c • A.indicator (1 : (Fin n → ℤ) → ℝ))
      (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1))) MeasureTheory.Measure.count =
      (1 / 2 : ℝ) * ∏ i : Fin n,
        MeasureTheory.lpNorm
          (latticePartial i (c • A.indicator (1 : (Fin n → ℤ) → ℝ))) 1
          MeasureTheory.Measure.count ^ (1 / (n : ℝ)) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hq_pos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos hn_pos (by linarith)
  have hA_pos : (0 : ℝ) < A.ncard := Nat.cast_pos.mpr hA.ncard_pos
  have hlhs :
      MeasureTheory.lpNorm (c • A.indicator (1 : (Fin n → ℤ) → ℝ))
          (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1))) MeasureTheory.Measure.count =
        |c| * (A.ncard : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
    rw [MeasureTheory.lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs,
      lpNorm_indicator_one_count hq_pos hA.finite, one_div_div]
  have hterm : ∀ i : Fin n,
      MeasureTheory.lpNorm
          (latticePartial i (c • A.indicator (1 : (Fin n → ℤ) → ℝ))) 1
          MeasureTheory.Measure.count ^ (1 / (n : ℝ)) =
        |c| ^ (1 / (n : ℝ)) *
          MeasureTheory.lpNorm
            (latticePartial i (A.indicator (1 : (Fin n → ℤ) → ℝ))) 1
            MeasureTheory.Measure.count ^ (1 / (n : ℝ)) := fun i ↦ by
    rw [latticePartial_smul, MeasureTheory.lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg c) MeasureTheory.lpNorm_nonneg]
  simp_rw [hterm]
  rw [hlhs, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c), one_div_mul_cancel hn_pos.ne',
    Real.rpow_one, ← prod_rpow_eq Finset.univ (fun _ _ ↦ MeasureTheory.lpNorm_nonneg),
    prod_lpNorm_one_latticePartial_indicator_isIntCuboid (by omega) hA,
    Real.mul_rpow (by positivity) (pow_nonneg hA_pos.le _), ← Real.rpow_natCast (2 : ℝ) n,
    ← Real.rpow_mul zero_le_two, mul_one_div_cancel hn_pos.ne', Real.rpow_one,
    ← Real.rpow_natCast (A.ncard : ℝ) (n - 1), ← Real.rpow_mul hA_pos.le,
    Nat.cast_sub (by omega), Nat.cast_one, mul_one_div]
  ring

/-- **Rigidity of the sharp discrete Gagliardo–Nirenberg inequality** on $\mathbb{Z}^n$: for
$n \ge 2$ and any finitely supported function $f : \mathbb{Z}^n \to \mathbb{R}$, equality holds in
$$\|f\|_{n/(n-1)} \le \frac{1}{2} \prod_{i=1}^n \|\partial_i f\|_1^{1/n}$$
if and only if $f = c \cdot \mathbf{1}_A$ for some $c \in \mathbb{R}$ and some integer cuboid
$A \subseteq \mathbb{Z}^n$. -/
theorem lpNorm_eq_half_prod_latticePartial_rpow_iff {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) :
    MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
      MeasureTheory.Measure.count =
      (1 / 2 : ℝ) * ∏ i : Fin n,
        MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count ^
          (1 / (n : ℝ)) ↔
      ∃ (c : ℝ) (A : Set (Fin n → ℤ)),
        IsIntCuboid A ∧ f = c • A.indicator 1 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_cases hf_zero : f = 0
    · exact ⟨0, {0}, isIntCuboid_singleton 0, by rw [hf_zero, zero_smul]⟩
    · have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < n := by linarith
      let g : (Fin n → ℤ) → ℝ := fun z ↦ |f z|
      have hg_fin : g.support.Finite := hf.subset fun z hz ↦ by simpa [g] using hz
      have hg0 : 0 ≤ g := fun z ↦ abs_nonneg (f z)
      have hg_ne : g ≠ 0 := fun h0 ↦ hf_zero <| funext fun z ↦ abs_eq_zero.mp (congr_fun h0 z)
      have haesm : MeasureTheory.AEStronglyMeasurable f MeasureTheory.Measure.count :=
        (memLp_count_of_support_finite (p := 1) hf).aestronglyMeasurable
      have hbl_le := lpNorm_le_prod_coordMax_rpow hn hg_fin hg0
      have hgn_step := prod_coordMax_abs_rpow_le_half_prod_latticePartial (by omega) hf
      have hnorm_g :
          MeasureTheory.lpNorm g (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
            MeasureTheory.Measure.count =
          MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
            MeasureTheory.Measure.count :=
        MeasureTheory.lpNorm_fun_abs haesm _
      have hbl_eq :
          MeasureTheory.lpNorm g (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
            MeasureTheory.Measure.count =
          (∏ i : Fin n,
            MeasureTheory.lpNorm (coordMax i g) 1 MeasureTheory.Measure.count) ^
            (1 / (n : ℝ)) :=
        le_antisymm hbl_le (by linarith [hnorm_g, heq, hgn_step])
      have hprod_step_eq :
          (∏ i : Fin n,
              MeasureTheory.lpNorm (coordMax i g) 1 MeasureTheory.Measure.count) ^
              (1 / (n : ℝ)) =
            (1 / 2 : ℝ) * ∏ i : Fin n,
              MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count ^
                (1 / (n : ℝ)) :=
        le_antisymm hgn_step (by linarith [hnorm_g, heq, hbl_le])
      obtain ⟨c, A, hc, hprod, hg_eq⟩ := (lpNorm_eq_prod_coordMax_rpow_iff hn hg_fin hg0).mp hbl_eq
      obtain ⟨_, hAne, _⟩ := finite_and_nonempty_of_smul_indicator_ne_zero hg_fin hg_ne hg_eq
      have hprod_rpow_eq :
          ∏ i : Fin n,
              MeasureTheory.lpNorm (coordMax i g) 1 MeasureTheory.Measure.count ^
                (1 / (n : ℝ)) =
            ∏ i : Fin n,
              ((1 / 2 : ℝ) *
                MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count) ^
                (1 / (n : ℝ)) := by
        rw [← prod_rpow_eq Finset.univ (fun _ _ ↦ MeasureTheory.lpNorm_nonneg), hprod_step_eq]
        calc
          (1 / 2 : ℝ) * ∏ i : Fin n,
              MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count ^
                (1 / (n : ℝ))
            = (∏ _i : Fin n, (1 / 2 : ℝ) ^ (1 / (n : ℝ))) *
                ∏ i : Fin n,
                  MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count ^
                    (1 / (n : ℝ)) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by positivity), one_div_mul_cancel hn_pos.ne', Real.rpow_one]
          _ = ∏ i : Fin n,
                ((1 / 2 : ℝ) *
                  MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count) ^
                  (1 / (n : ℝ)) := by
                rw [← Finset.prod_mul_distrib]
                exact Finset.prod_congr rfl fun i _ ↦
                  (Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 / 2)
                    MeasureTheory.lpNorm_nonneg).symm
      have hi_eq : ∀ i : Fin n,
          MeasureTheory.lpNorm (coordMax i g) 1 MeasureTheory.Measure.count =
            (1 / 2 : ℝ) *
              MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count := by
        intro i
        have hrpow_eq := eq_of_le_of_prod_eq_of_pos
          (fun j _ ↦ Real.rpow_pos_of_pos (lpNorm_one_coordMax_pos_of_ne_zero j hg_fin hg0 hg_ne) _)
          (fun j _ ↦ Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg
            (lpNorm_one_coordMax_abs_le_half_lpNorm_one_latticePartial j hf) (by positivity))
          hprod_rpow_eq i (Finset.mem_univ i)
        exact (rpow_eq_iff_of_nonneg MeasureTheory.lpNorm_nonneg
          (mul_nonneg (by positivity) MeasureTheory.lpNorm_nonneg)
          (one_div_ne_zero hn_pos.ne')).mp hrpow_eq
      have habs : ∀ z : Fin n → ℤ, |f z| = c * A.indicator 1 z := fun z ↦ by
        simpa [g] using congr_fun hg_eq z
      have hslice : ∀ (z : Fin n → ℤ) (i : Fin n), z ∈ A →
          c = (1 / 2 : ℝ) * ∫ k : ℤ,
            |f (Function.update z i (k + 1)) - f (Function.update z i k)|
              ∂MeasureTheory.Measure.count := by
        intro z i hzA
        have hc_le : c ≤ coordMax i g (coordDrop i z) := by
          have hgz : g z = c := by simp [g, habs z, Set.indicator_of_mem hzA]
          exact hgz ▸ le_coordMax_coordDrop i hg_fin z
        obtain ⟨t, ht⟩ := exists_coordInsert_eq_coordMax i hg_fin (coordDrop i z)
        have hc_ge : coordMax i g (coordDrop i z) ≤ c := by
          rw [← ht]
          calc
            g (coordInsert i (coordDrop i z) t)
              = c * A.indicator 1 (coordInsert i (coordDrop i z) t) := habs _
            _ ≤ c * 1 := mul_le_mul_of_nonneg_left
                (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _) hc.le
            _ = c := mul_one c
        exact (le_antisymm hc_le hc_ge).trans (coordMax_abs_eq_half_integral_of_lpNorm_eq i hf
          (hi_eq i) z)
      obtain ⟨s, a, b, _, hab, hA_cuboid, hf_eq⟩ :=
        eq_smul_indicator_pi_Icc_of_slice_eq hf hc hAne hprod habs hslice
      exact ⟨s, A, isIntCuboid_iff.mpr ⟨a, b, hab, hA_cuboid⟩, hf_eq⟩
  · rintro ⟨c, A, hA, rfl⟩
    exact lpNorm_eq_half_prod_latticePartial_rpow_of_isIntCuboid hn c hA

end GagliardoNirenberg

/-! ### Sharp discrete Sobolev inequality and cube rigidity -/

section DiscreteSobolev

/-- **Sharp discrete Sobolev inequality** on $\mathbb{Z}^n$: for $n \ge 2$ and any finitely
supported function $f : \mathbb{Z}^n \to \mathbb{R}$,
$$\|f\|_{n/(n-1)} \le \frac{1}{2n} \|df\|_1.$$ -/
theorem lpNorm_le_inv_two_mul_oneFormLpNorm_graphDiff {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) :
    MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
      MeasureTheory.Measure.count ≤
      (1 / (2 * (n : ℝ))) *
        (intLatticeGraph n).oneFormLpNorm 1 ((intLatticeGraph n).graphDiff f) := by
  calc
    MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
        MeasureTheory.Measure.count
      ≤ (1 / 2 : ℝ) * ∏ i : Fin n,
          MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count ^
            (1 / (n : ℝ)) :=
        lpNorm_le_half_prod_latticePartial_rpow hn hf
    _ ≤ (1 / 2 : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n,
          MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count) :=
        mul_le_mul_of_nonneg_left
          (prod_rpow_inv_card_le_inv_mul_sum (by omega) (fun _ ↦ MeasureTheory.lpNorm_nonneg))
          (by positivity)
    _ = (1 / (2 * (n : ℝ))) *
          (intLatticeGraph n).oneFormLpNorm 1 ((intLatticeGraph n).graphDiff f) := by
        rw [oneFormLpNorm_one_graphDiff_intLatticeGraph hf]
        ring

/-- **Rigidity of the sharp discrete Sobolev inequality** on $\mathbb{Z}^n$: for $n \ge 2$ and any
finitely supported function $f : \mathbb{Z}^n \to \mathbb{R}$, equality holds in
$$\|f\|_{n/(n-1)} \le \frac{1}{2n} \|df\|_1$$
if and only if $f = c \cdot \mathbf{1}_Q$ for some $c \in \mathbb{R}$ and some integer cube
$Q \subseteq \mathbb{Z}^n$. -/
theorem lpNorm_eq_inv_two_mul_oneFormLpNorm_graphDiff_iff {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) :
    MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
      MeasureTheory.Measure.count =
      (1 / (2 * (n : ℝ))) *
        (intLatticeGraph n).oneFormLpNorm 1 ((intLatticeGraph n).graphDiff f) ↔
      ∃ (c : ℝ) (Q : Set (Fin n → ℤ)),
        IsIntCube Q ∧ f = c • Q.indicator 1 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_cases hf_zero : f = 0
    · exact ⟨0, {0}, isIntCube_singleton 0, by rw [hf_zero, zero_smul]⟩
    · have hgn := lpNorm_le_half_prod_latticePartial_rpow hn hf
      have hamgm := prod_rpow_inv_card_le_inv_mul_sum (by omega)
        (a := fun i : Fin n ↦
          MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count)
        (fun _ ↦ MeasureTheory.lpNorm_nonneg)
      have hdiff := oneFormLpNorm_one_graphDiff_intLatticeGraph hf
      have hrhs_eq :
          (1 / 2 : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n,
              MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count) =
            (1 / (2 * (n : ℝ))) *
              (intLatticeGraph n).oneFormLpNorm 1 ((intLatticeGraph n).graphDiff f) := by
        rw [hdiff]; ring
      have hgn_eq :
          MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
              MeasureTheory.Measure.count =
            (1 / 2 : ℝ) * ∏ i : Fin n,
              MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count ^
                (1 / (n : ℝ)) :=
        le_antisymm hgn (by linarith [heq, hrhs_eq, hamgm])
      have hamgm_eq :
          (∏ i : Fin n,
              MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count ^
                (1 / (n : ℝ))) =
            (1 / (n : ℝ)) * ∑ i : Fin n,
              MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count :=
        le_antisymm hamgm (by linarith [heq, hrhs_eq, hgn])
      obtain ⟨c, Q, hQ_cub, hf_eq⟩ :=
        (lpNorm_eq_half_prod_latticePartial_rpow_iff hn hf).mp hgn_eq
      obtain ⟨_, _, hc_ne⟩ := finite_and_nonempty_of_smul_indicator_ne_zero hf hf_zero hf_eq
      have hall_eq := (prod_rpow_inv_card_eq_inv_mul_sum_iff (by omega)
        (fun i ↦ lpNorm_one_latticePartial_pos_of_ne_zero i hf hf_zero)).mp hamgm_eq
      have hQ_cube : IsIntCube Q := by
        refine hQ_cub.isIntCube_iff_lpNorm_eq.mpr fun i j ↦ ?_
        have hij := hall_eq i j
        rw [hf_eq, latticePartial_smul, latticePartial_smul, MeasureTheory.lpNorm_const_smul,
          MeasureTheory.lpNorm_const_smul] at hij
        exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hc_ne) hij
      exact ⟨c, Q, hQ_cube, hf_eq⟩
  · rintro ⟨c, Q, hQ, rfl⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hgn_eq := (lpNorm_eq_half_prod_latticePartial_rpow_iff hn hf).mpr
      ⟨c, Q, hQ.isIntCuboid, rfl⟩
    have hconst_ind := hQ.isIntCuboid.isIntCube_iff_lpNorm_eq.mp hQ
    let i₀ : Fin n := ⟨0, by omega⟩
    let M : ℝ :=
      MeasureTheory.lpNorm
        (latticePartial i₀ (c • Q.indicator (1 : (Fin n → ℤ) → ℝ))) 1
        MeasureTheory.Measure.count
    have hM_nn : 0 ≤ M := MeasureTheory.lpNorm_nonneg
    have hconst : ∀ i : Fin n,
        MeasureTheory.lpNorm
          (latticePartial i (c • Q.indicator (1 : (Fin n → ℤ) → ℝ))) 1
          MeasureTheory.Measure.count = M := fun i ↦ by
      dsimp only [M]
      rw [latticePartial_smul, latticePartial_smul, MeasureTheory.lpNorm_const_smul,
        MeasureTheory.lpNorm_const_smul, hconst_ind i i₀]
    rw [hgn_eq, oneFormLpNorm_one_graphDiff_intLatticeGraph hf]
    simp_rw [hconst]
    rw [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Real.rpow_natCast, ← Real.rpow_mul hM_nn, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    field_simp [hn_pos.ne']

end DiscreteSobolev

/-! ### Sharp discrete isoperimetric inequality and cube rigidity -/

section Isoperimetric

private lemma indicator_sob_pow_eq {n : ℕ} (hn : 2 ≤ n) {A : Set (Fin n → ℤ)} (hA : A.Finite) :
    MeasureTheory.lpNorm (A.indicator (1 : (Fin n → ℤ) → ℝ))
        (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1))) MeasureTheory.Measure.count ^ n =
      (A.ncard : ℝ) ^ (n - 1) ∧
    ((1 / (2 * (n : ℝ))) *
        (intLatticeGraph n).oneFormLpNorm 1
          ((intLatticeGraph n).graphDiff (A.indicator (1 : (Fin n → ℤ) → ℝ)))) ^ n =
      (1 / ((2 : ℝ) ^ n * (n : ℝ) ^ n)) *
        (((intLatticeGraph n).edgeBoundarySet A).ncard : ℝ) ^ n := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hq_pos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos hn_pos (by linarith)
  constructor
  · rw [lpNorm_indicator_one_count hq_pos hA, one_div_div, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ hn_pos.ne',
      ← Nat.cast_one, ← Nat.cast_sub (by omega), Real.rpow_natCast]
  · rw [oneFormLpNorm_one_graphDiff_indicator_intLatticeGraph hA, mul_pow, one_div,
      inv_pow, mul_pow, one_div]

/-- **Sharp discrete isoperimetric inequality** on $\mathbb{Z}^n$: for $n \ge 2$ and any finite
subset $A \subseteq \mathbb{Z}^n$,
$$|A|^{n-1} \le \frac{1}{2^n n^n} |\partial A|^n.$$ -/
theorem ncard_pow_le_inv_pow_mul_edgeBoundarySet_pow {n : ℕ} (hn : 2 ≤ n)
    {A : Set (Fin n → ℤ)} (hA : A.Finite) :
    (A.ncard : ℝ) ^ (n - 1) ≤
      (1 / ((2 : ℝ) ^ n * (n : ℝ) ^ n)) *
        (((intLatticeGraph n).edgeBoundarySet A).ncard : ℝ) ^ n := by
  obtain ⟨hlhs, hrhs⟩ := indicator_sob_pow_eq hn hA
  rw [← hlhs, ← hrhs]
  exact pow_le_pow_left₀ MeasureTheory.lpNorm_nonneg
    (lpNorm_le_inv_two_mul_oneFormLpNorm_graphDiff hn (support_indicator_one_finite hA)) n

/-- **Rigidity of the sharp discrete isoperimetric inequality** on $\mathbb{Z}^n$: for $n \ge 2$
and any finite subset $A \subseteq \mathbb{Z}^n$, equality holds in
$$|A|^{n-1} = \frac{1}{2^n n^n} |\partial A|^n$$
if and only if $A = \emptyset$ or $A$ is an integer cube in $\mathbb{Z}^n$. -/
theorem ncard_pow_eq_inv_pow_mul_edgeBoundarySet_pow_iff {n : ℕ} (hn : 2 ≤ n)
    {A : Set (Fin n → ℤ)} (hA : A.Finite) :
    (A.ncard : ℝ) ^ (n - 1) =
      (1 / ((2 : ℝ) ^ n * (n : ℝ) ^ n)) *
        (((intLatticeGraph n).edgeBoundarySet A).ncard : ℝ) ^ n ↔
      A = ∅ ∨ IsIntCube A := by
  have hf := support_indicator_one_finite hA
  obtain ⟨hlhs, hrhs⟩ := indicator_sob_pow_eq hn hA
  have hrhs_nn : 0 ≤ (1 / (2 * (n : ℝ))) *
      (intLatticeGraph n).oneFormLpNorm 1
        ((intLatticeGraph n).graphDiff (A.indicator (1 : (Fin n → ℤ) → ℝ))) := by
    rw [oneFormLpNorm_one_graphDiff_indicator_intLatticeGraph hA]
    positivity
  rw [← hlhs, ← hrhs, pow_left_inj₀ MeasureTheory.lpNorm_nonneg hrhs_nn (by omega),
    lpNorm_eq_inv_two_mul_oneFormLpNorm_graphDiff_iff hn hf]
  constructor
  · rintro ⟨c, Q, hQ, heq⟩
    rcases A.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · exact Or.inl rfl
    · right
      have hz₀Q : z₀ ∈ Q := by
        by_contra hz₀Q
        have hv := congr_fun heq z₀
        simp [hz₀, hz₀Q] at hv
      have hc1 : c = 1 := by
        have hv := congr_fun heq z₀
        simpa [hz₀, hz₀Q] using hv.symm
      subst hc1
      rw [one_smul] at heq
      have hAQ : A = Q := by
        ext z
        constructor <;> intro hz
        · by_contra hz'
          have hv := congr_fun heq z
          simp [hz, hz'] at hv
        · by_contra hz'
          have hv := congr_fun heq z
          simp [hz, hz'] at hv
      rwa [hAQ]
  · rintro (rfl | hQ)
    · exact ⟨0, {0}, isIntCube_singleton 0, by ext; simp⟩
    · exact ⟨1, A, hQ, (one_smul _ _).symm⟩

/-- For any nonempty finite subset $A \subseteq \mathbb{Z}^n$ ($n \ge 2$), equality holds in the
sharp discrete isoperimetric inequality $|A|^{n-1} = \frac{1}{2^n n^n} |\partial A|^n$ if and only
if $A$ is an integer cube in $\mathbb{Z}^n$. -/
theorem ncard_pow_eq_edgeBoundarySet_pow_iff_of_nonempty {n : ℕ} (hn : 2 ≤ n)
    {A : Set (Fin n → ℤ)} (hA : A.Finite) (hAne : A.Nonempty) :
    (A.ncard : ℝ) ^ (n - 1) =
      (1 / ((2 : ℝ) ^ n * (n : ℝ) ^ n)) *
        (((intLatticeGraph n).edgeBoundarySet A).ncard : ℝ) ^ n ↔
      IsIntCube A := by
  rw [ncard_pow_eq_inv_pow_mul_edgeBoundarySet_pow_iff hn hA]
  exact ⟨fun h ↦ h.resolve_left hAne.ne_empty, Or.inr⟩

end Isoperimetric

end Papers.arxiv_2511_00393
