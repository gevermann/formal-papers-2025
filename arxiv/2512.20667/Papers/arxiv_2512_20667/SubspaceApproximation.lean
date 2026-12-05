module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan J. Font, Sergio Macario, "Best
   approximation results for fuzzy-number-valued continuous functions", arXiv:2512.20667 (v1),
   https://arxiv.org/abs/2512.20667v1, DOI: https://doi.org/10.3390/axioms12020192. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20667.MultiplierSeparation
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Best Approximation in Subspaces of Continuous Fuzzy-Number-Valued Functions

This module formalizes Section 3 (Definition 3.1 and Theorem 3.2) of Font and Macario
(`arXiv:2512.20667v1`), proving that for a nonempty compact Hausdorff space $K$, a subspace
$W \subseteq C(K, \mathbb{E}^1)$ whose multiplier set $\mathrm{Conv}(W)$ separates the points
of $K$, and any $f \in C(K, \mathbb{E}^1)$, there exists $x \in K$ such that
$$d(f, W) = d_x(f, W).$$

## Main declarations

- `Papers.arxiv_2512_20667.pointwiseRealSmul`, `Papers.arxiv_2512_20667.IsFuzzySubspace`:
  real scalar multiplication on $C(K, \mathbb{E}^1)$ and subspaces closed under addition and
  scalar multiplication.
- `Papers.arxiv_2512_20667.distToSet`, `Papers.arxiv_2512_20667.pointwiseDistToSet`:
  global distance $d(f, A) = \inf_{g \in A} D(f, g)$ and pointwise distance
  $d_x(f, A) = \inf_{g \in A} d_\infty(f(x), g(x))$ (Definition 3.1).
- `Papers.arxiv_2512_20667.upperSemicontinuous_pointwiseDistToSet`:
  upper semicontinuity of $x \mapsto d_x(f, A)$ for nonempty $A$.
- `Papers.arxiv_2512_20667.exists_distToSet_eq_pointwiseDistToSet`:
  existence of $x \in K$ attaining $d(f, W) = d_x(f, W)$ (Theorem 3.2).

## Source correspondence

- `BestApproxFuzzyRevised.tex` lines 403–410 (Definition 3.1):
  `IsFuzzySubspace`, `distToSet`, `pointwiseDistToSet`.
- `BestApproxFuzzyRevised.tex` lines 414–503 (`\label{main}`,
  Theorem 3.2): `exists_distToSet_eq_pointwiseDistToSet`.

## Formalization notes

- In the proof of Theorem 3.2 (`BestApproxFuzzyRevised.tex`, lines 498–501), the paper writes
  that $\gamma(x) := \inf_{g \in W} d_\infty(f(x), g(x))$ is "continuous" and therefore attains
  its supremum on compact $K$. In general $\gamma$ is only **upper semicontinuous** as a
  pointwise infimum of continuous functions (for example, on $K = [0, 1]$ with
  $W = \{g \in C([0, 1], \mathbb{E}^1) : g(0) = \tilde{0}\}$ and $f \equiv \tilde{1}$, we have
  $\gamma(0) = 1$ and $\gamma(x) = 0$ for all $x > 0$). Upper semicontinuity on nonempty
  compact $K$ still implies attainment of the supremum (`UpperSemicontinuousOn.exists_isMaxOn`),
  so Theorem 3.2 holds unconditionally as stated; see `Papers/arxiv_2512_20667/README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

open PaperLib (FuzzyNumber)
open Set Filter Topology

namespace Papers.arxiv_2512_20667

section Definitions

variable {K : Type*} [TopologicalSpace K]

private lemma dist_smul_smul_le (c : ℝ) (u v : FuzzyNumber) :
    dist (c • u) (c • v) ≤ |c| * dist u v :=
  (FuzzyNumber.dist_smul c u v).le

/-- Pointwise real scalar multiplication of `f : C(K, FuzzyNumber)` by `c : ℝ`. -/
noncomputable def pointwiseRealSmul (c : ℝ) (f : C(K, FuzzyNumber)) : C(K, FuzzyNumber) where
  toFun x := c • f x
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun x ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hf := Metric.tendsto_nhds.mp (f.continuous.continuousAt (x := x))
      (ε / (|c| + 1)) (by positivity)
    filter_upwards [hf] with y hy
    calc dist (c • f y) (c • f x)
        ≤ |c| * dist (f y) (f x) := dist_smul_smul_le c (f y) (f x)
      _ ≤ (|c| + 1) * dist (f y) (f x) :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Evaluation of `pointwiseRealSmul c f` at `x`. -/
@[simp] lemma pointwiseRealSmul_apply (c : ℝ) (f : C(K, FuzzyNumber)) (x : K) :
    pointwiseRealSmul c f x = c • f x := rfl

/-- Zero scalar multiplication on `C(K, FuzzyNumber)` yields `pointwiseZero`. -/
@[simp] lemma zero_pointwiseRealSmul (f : C(K, FuzzyNumber)) :
    pointwiseRealSmul 0 f = pointwiseZero :=
  ContinuousMap.ext fun x ↦ zero_smul ℝ (f x)

/-- A subset `W : Set C(K, FuzzyNumber)` is a fuzzy subspace if it is nonempty and closed under
pointwise addition and real scalar multiplication. -/
def IsFuzzySubspace (W : Set C(K, FuzzyNumber)) : Prop :=
  W.Nonempty ∧
    (∀ f ∈ W, ∀ g ∈ W, pointwiseAdd f g ∈ W) ∧
    (∀ c : ℝ, ∀ f ∈ W, pointwiseRealSmul c f ∈ W)

lemma IsFuzzySubspace.zero_mem {W : Set C(K, FuzzyNumber)} (hW : IsFuzzySubspace W) :
    pointwiseZero ∈ W := by
  obtain ⟨g₀, hg₀⟩ := hW.1
  simpa using hW.2.2 0 g₀ hg₀

/-- Global distance $d(f, A) := \inf_{g \in A} D(f, g)$ from `f : C(K, FuzzyNumber)` to
`A : Set C(K, FuzzyNumber)` (Definition 3.1). -/
noncomputable def distToSet [CompactSpace K] (f : C(K, FuzzyNumber))
    (A : Set C(K, FuzzyNumber)) : ℝ :=
  sInf ((fun g : C(K, FuzzyNumber) ↦ dist f g) '' A)

/-- Pointwise distance $d_x(f, A) := \inf_{g \in A} d_\infty(f(x), g(x))$ from `f` to `A` at
`x : K` (Definition 3.1). -/
noncomputable def pointwiseDistToSet (f : C(K, FuzzyNumber)) (A : Set C(K, FuzzyNumber))
    (x : K) : ℝ :=
  sInf ((fun g : C(K, FuzzyNumber) ↦ dist (f x) (g x)) '' A)

end Definitions

section Auxiliary

variable {K : Type*} [TopologicalSpace K]

private lemma distToSet_bddBelow [CompactSpace K] (f : C(K, FuzzyNumber))
    (A : Set C(K, FuzzyNumber)) :
    BddBelow ((fun g : C(K, FuzzyNumber) ↦ dist f g) '' A) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨g, _, rfl⟩
  exact dist_nonneg

private lemma pointwiseDistToSet_bddBelow (f : C(K, FuzzyNumber)) (A : Set C(K, FuzzyNumber))
    (x : K) : BddBelow ((fun g : C(K, FuzzyNumber) ↦ dist (f x) (g x)) '' A) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨g, _, rfl⟩
  exact dist_nonneg

private lemma pointwiseDistToSet_nonneg (f : C(K, FuzzyNumber)) {A : Set C(K, FuzzyNumber)}
    (hA : A.Nonempty) (x : K) : 0 ≤ pointwiseDistToSet f A x := by
  obtain ⟨g₀, hg₀⟩ := hA
  exact le_csInf ⟨dist (f x) (g₀ x), g₀, hg₀, rfl⟩ (by rintro _ ⟨g, _, rfl⟩; exact dist_nonneg)

private lemma pointwiseDistToSet_eq_iInf (f : C(K, FuzzyNumber)) (A : Set C(K, FuzzyNumber))
    (x : K) :
    pointwiseDistToSet f A x = ⨅ g : A, dist (f x) (g.1 x) := by
  unfold pointwiseDistToSet
  rw [sInf_image']

/-- For nonempty $A \subseteq C(K, \mathbb{E}^1)$, the pointwise distance map
$x \mapsto d_x(f, A)$ is upper semicontinuous on $K$. -/
theorem upperSemicontinuous_pointwiseDistToSet (f : C(K, FuzzyNumber))
    {A : Set C(K, FuzzyNumber)} (hA : A.Nonempty) :
    UpperSemicontinuous (pointwiseDistToSet f A) := by
  have : Nonempty A := hA.to_subtype
  have heq : pointwiseDistToSet f A = fun x ↦ ⨅ g : A, dist (f x) (g.1 x) :=
    funext (pointwiseDistToSet_eq_iInf f A)
  rw [heq]
  refine upperSemicontinuous_ciInf (fun x ↦ ?_) (fun g ↦ ?_)
  · refine ⟨0, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact dist_nonneg
  · exact (f.continuous.dist g.1.continuous).upperSemicontinuous

private lemma pointwiseDistToSet_le_distToSet [CompactSpace K] (f : C(K, FuzzyNumber))
    {A : Set C(K, FuzzyNumber)} (hA : A.Nonempty) (x : K) :
    pointwiseDistToSet f A x ≤ distToSet f A := by
  obtain ⟨g₀, hg₀⟩ := hA
  refine le_csInf ⟨dist f g₀, g₀, hg₀, rfl⟩ ?_
  rintro _ ⟨g, hgA, rfl⟩
  calc pointwiseDistToSet f A x
      ≤ dist (f x) (g x) := csInf_le (pointwiseDistToSet_bddBelow f A x) ⟨g, hgA, rfl⟩
    _ ≤ dist f g := ContinuousMap.dist_apply_le_dist x

private lemma range_pointwiseDistToSet_bddAbove [CompactSpace K] (f : C(K, FuzzyNumber))
    {A : Set C(K, FuzzyNumber)} (hA : A.Nonempty) :
    BddAbove (Set.range (pointwiseDistToSet f A)) := by
  refine ⟨distToSet f A, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact pointwiseDistToSet_le_distToSet f hA x

private noncomputable def tailCombo {m : ℕ}
    (φ : Fin m → C(K, unitInterval)) (gList : Fin m → C(K, FuzzyNumber)) :
    ℕ → C(K, FuzzyNumber)
  | 0 => pointwiseZero
  | d + 1 =>
    if h : m - (d + 1) < m then
      let i : Fin m := ⟨m - (d + 1), h⟩
      pointwiseAdd (unitIntervalSmul (φ i) (gList i))
        (unitIntervalSmul (oneSub (φ i)) (tailCombo φ gList d))
    else pointwiseZero

private lemma tailCombo_mem {W : Set C(K, FuzzyNumber)} (hW : IsFuzzySubspace W)
    {m : ℕ} {φ : Fin m → C(K, unitInterval)} (hφ : ∀ i, φ i ∈ convSet W)
    {gList : Fin m → C(K, FuzzyNumber)} (hg : ∀ i, gList i ∈ W) (d : ℕ) :
    tailCombo φ gList d ∈ W := by
  induction d with
  | zero =>
    simp only [tailCombo]
    exact hW.zero_mem
  | succ d ih =>
    simp only [tailCombo]
    split_ifs with h
    · let i : Fin m := ⟨m - (d + 1), h⟩
      exact hφ i (gList i) (hg i) (tailCombo φ gList d) ih
    · exact hW.zero_mem

private lemma tailCombo_eval {m : ℕ}
    (φ : Fin m → C(K, unitInterval)) (gList : Fin m → C(K, FuzzyNumber)) :
    ∀ d ≤ m, ∀ t : K,
      tailCombo φ gList d t =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ m - d ≤ i.1),
          ((∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1 ∧ j.1 < i.1),
            (1 - (φ j t : ℝ))) * (φ i t : ℝ)) • gList i t := by
  intro d
  induction d with
  | zero =>
    intro _ t
    have hemp : Finset.univ.filter (fun i : Fin m ↦ m ≤ i.1) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le]
      exact i.isLt
    simp [tailCombo, hemp]
  | succ d ih =>
    intro hd t
    have hr : m - (d + 1) < m := by omega
    let i₀ : Fin m := ⟨m - (d + 1), hr⟩
    have hstep : tailCombo φ gList (d + 1) t =
        (φ i₀ t : ℝ) • gList i₀ t + (1 - (φ i₀ t : ℝ)) • tailCombo φ gList d t := by
      simp [tailCombo, hr, i₀]
    have hsplit : Finset.univ.filter (fun i : Fin m ↦ m - (d + 1) ≤ i.1) =
        insert i₀ (Finset.univ.filter (fun i : Fin m ↦ m - d ≤ i.1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i₀,
        Fin.ext_iff]
      omega
    have hnotmem : i₀ ∉ Finset.univ.filter (fun i : Fin m ↦ m - d ≤ i.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, i₀]
      omega
    rw [hstep, ih (Nat.le_of_succ_le hd), hsplit, Finset.sum_insert hnotmem]
    have hemp_j : Finset.univ.filter (fun j : Fin m ↦ m - (d + 1) ≤ j.1 ∧ j.1 < i₀.1) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and, not_lt, i₀]
      omega
    rw [hemp_j, Finset.prod_empty, one_mul]
    have hsmul_sum : (1 - (φ i₀ t : ℝ)) •
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ m - d ≤ i.1),
          ((∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1 ∧ j.1 < i.1),
            (1 - (φ j t : ℝ))) * (φ i t : ℝ)) • gList i t) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ m - d ≤ i.1),
          (1 - (φ i₀ t : ℝ)) •
            (((∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1 ∧ j.1 < i.1),
              (1 - (φ j t : ℝ))) * (φ i t : ℝ)) • gList i t) := by
      clear hsplit hnotmem hemp_j
      induction Finset.univ.filter (fun i : Fin m ↦ m - d ≤ i.1) using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          smul_add _, ihs]
    rw [hsmul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_gt : m - d ≤ i.1 := (Finset.mem_filter.mp hi).2
    have hsplit_j :
        Finset.univ.filter (fun j : Fin m ↦ m - (d + 1) ≤ j.1 ∧ j.1 < i.1) =
          insert i₀ (Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1 ∧ j.1 < i.1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i₀,
        Fin.ext_iff]
      omega
    have hnotmem_j : i₀ ∉ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1 ∧ j.1 < i.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, i₀]
      omega
    simp only [hsplit_j, Finset.prod_insert hnotmem_j, mul_smul]

private lemma finset_sum_smul_of_nonneg {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (u : FuzzyNumber) :
    (∑ i ∈ s, c i) • u = ∑ i ∈ s, c i • u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      FuzzyNumber.add_smul_of_nonneg (hc a (Finset.mem_insert_self a s))
        (Finset.sum_nonneg fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))]

private lemma finset_smul_sum_of_nonneg {ι : Type*} (s : Finset ι) {c : ℝ} (_hc : 0 ≤ c)
    (u : ι → FuzzyNumber) :
    c • (∑ i ∈ s, u i) = ∑ i ∈ s, c • u i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, smul_add c, ih]

private lemma finset_prod_one_sub_le_one {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg0 : ∀ i ∈ s, 0 ≤ g i) (hg1 : ∀ i ∈ s, g i ≤ 1) :
    ∏ i ∈ s, (1 - g i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    calc (1 - g a) * ∏ i ∈ s, (1 - g i)
        ≤ 1 * 1 := mul_le_mul (sub_le_self 1 (hg0 a (Finset.mem_insert_self a s)))
          (ih (fun i hi ↦ hg0 i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hg1 i (Finset.mem_insert_of_mem hi)))
          (Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hg1 i (Finset.mem_insert_of_mem hi)))
          zero_le_one
      _ = 1 := one_mul 1

private lemma finset_prod_one_sub_le_of_mem {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg0 : ∀ i ∈ s, 0 ≤ g i) (hg1 : ∀ i ∈ s, g i ≤ 1) {i₀ : ι} (hi₀ : i₀ ∈ s) :
    ∏ i ∈ s, (1 - g i) ≤ 1 - g i₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hi₀ (Finset.notMem_empty _)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, (1 - g i) :=
      Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hg1 i (Finset.mem_insert_of_mem hi))
    have hprod_le1 : ∏ i ∈ s, (1 - g i) ≤ 1 :=
      finset_prod_one_sub_le_one s g (fun i hi ↦ hg0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hg1 i (Finset.mem_insert_of_mem hi))
    rcases Finset.mem_insert.mp hi₀ with rfl | hi₀'
    · exact mul_le_of_le_one_right
        (sub_nonneg.mpr (hg1 i₀ (Finset.mem_insert_self i₀ s))) hprod_le1
    · exact (mul_le_of_le_one_left hprod_nonneg
        (sub_le_self 1 (hg0 a (Finset.mem_insert_self a s)))).trans
        (ih (fun i hi ↦ hg0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hg1 i (Finset.mem_insert_of_mem hi)) hi₀')

private lemma telescoping_partition_sum {m : ℕ} (φ : Fin m → ℝ) :
    ∀ r ≤ m,
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < r),
        (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), (1 - φ j)) * φ i) =
      1 - ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < r), (1 - φ j) := by
  intro r hr
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hr' : r < m := Nat.lt_of_succ_le hr
    let i₀ : Fin m := ⟨r, hr'⟩
    have hsplit : Finset.univ.filter (fun i : Fin m ↦ i.1 < r + 1) =
        insert i₀ (Finset.univ.filter (fun i : Fin m ↦ i.1 < r)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i₀, Fin.ext_iff]
      omega
    have hnotmem : i₀ ∉ Finset.univ.filter (fun i : Fin m ↦ i.1 < r) := by
      simp [i₀]
    rw [hsplit, Finset.sum_insert hnotmem, Finset.prod_insert hnotmem, ih hr'.le]
    dsimp [i₀]
    ring

end Auxiliary

section MainTheorem

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]

/-- **Theorem 3.2 (Font--Macario, `arXiv:2512.20667v1`)**:
Let $K$ be a nonempty compact Hausdorff space, let $W \subseteq C(K, \mathbb{E}^1)$ be a
fuzzy subspace such that $\mathrm{Conv}(W)$ separates the points of $K$, and let
$f \in C(K, \mathbb{E}^1)$. Then there exists $x \in K$ such that
$$d(f, W) = d_x(f, W).$$ -/
theorem exists_distToSet_eq_pointwiseDistToSet {W : Set C(K, FuzzyNumber)}
    (hW : IsFuzzySubspace W) (hsep : SeparatesPoints (convSet W))
    (f : C(K, FuzzyNumber)) :
    ∃ x : K, distToSet f W = pointwiseDistToSet f W x := by
  classical
  let S : ℝ := sSup (Set.range (pointwiseDistToSet f W))
  have hS_ge : ∀ x : K, pointwiseDistToSet f W x ≤ S := fun x ↦
    le_csSup (range_pointwiseDistToSet_bddAbove f hW.1) ⟨x, rfl⟩
  have hS_nonneg : 0 ≤ S := by
    obtain ⟨x₀⟩ := ‹Nonempty K›
    exact (pointwiseDistToSet_nonneg f hW.1 x₀).trans (hS_ge x₀)
  have hupper : distToSet f W ≤ S := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε3 : 0 < ε / 3 := by positivity
    have hchoice : ∀ x' : K, ∃ g ∈ W, dist (f x') (g x') < S + ε / 3 := by
      intro x'
      have hlt : pointwiseDistToSet f W x' < S + ε / 3 := lt_of_le_of_lt (hS_ge x') (by linarith)
      obtain ⟨r, ⟨g, hgW, rfl⟩, hrg⟩ :=
        exists_lt_of_csInf_lt (hW.1.image _) hlt
      exact ⟨g, hgW, hrg⟩
    choose fx hfxW hfx_lt using hchoice
    let N : K → Set K := fun x' ↦ {t : K | dist (f t) (fx x' t) < S + ε / 3}
    have hN_open : ∀ x' : K, IsOpen (N x') := fun x' ↦
      isOpen_lt (f.continuous.dist (fx x').continuous) continuous_const
    have hx_mem_N : ∀ x' : K, x' ∈ N x' := hfx_lt
    have hsep_nhds : ∀ x' : K, ∃ U : Set K, IsOpen U ∧ x' ∈ U ∧ U ⊆ N x' ∧
        ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
          ∃ φ ∈ convSet W, (∀ t ∈ U, 1 - δ < (φ t : ℝ)) ∧ (∀ t ∉ N x', (φ t : ℝ) < δ) :=
      fun x' ↦ exists_nhds_approx_of_separatesPoints hsep (hN_open x') (hx_mem_N x')
    choose U hU_open hx_mem_U hU_sub hU_approx using hsep_nhds
    obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open fun x _ ↦
      Set.mem_iUnion.mpr ⟨x, hx_mem_U x⟩
    let m : ℕ := F.card
    have hm_pos : 0 < m := by
      obtain ⟨x₀⟩ := ‹Nonempty K›
      obtain ⟨x', hx'F, _⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ x₀))
      exact Finset.card_pos.mpr ⟨x', hx'F⟩
    have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hm_ge_one : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    let e : Fin m ≃ F := F.equivFin.symm
    let pts : Fin m → K := fun i ↦ (e i).1
    let gList : Fin m → C(K, FuzzyNumber) := fun i ↦ fx (pts i)
    let NList : Fin m → Set K := fun i ↦ N (pts i)
    let UList : Fin m → Set K := fun i ↦ U (pts i)
    have hcov_fin : ∀ t : K, ∃ i : Fin m, t ∈ UList i := by
      intro t
      obtain ⟨x', hx'F, htU⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ t))
      refine ⟨F.equivFin ⟨x', hx'F⟩, ?_⟩
      simpa [UList, pts, e] using htU
    let k : ℝ := dist f pointwiseZero + (∑ i : Fin m, dist f (gList i)) + 1
    have hk_pos : 0 < k := by
      have hsum_nn : 0 ≤ ∑ i : Fin m, dist f (gList i) :=
        Finset.sum_nonneg fun i _ ↦ dist_nonneg
      linarith [dist_nonneg (x := f) (y := pointwiseZero)]
    have hk_zero : dist f pointwiseZero ≤ k := by
      have hsum_nn : 0 ≤ ∑ i : Fin m, dist f (gList i) :=
        Finset.sum_nonneg fun i _ ↦ dist_nonneg
      linarith
    have hk_item : ∀ i : Fin m, dist f (gList i) ≤ k := fun i ↦ by
      have hle := Finset.single_le_sum (fun j _ ↦ dist_nonneg (x := f) (y := gList j))
        (Finset.mem_univ i)
      linarith [dist_nonneg (x := f) (y := pointwiseZero)]
    let δ : ℝ := min (1 / 4) ((ε / 3) / (k * (m : ℝ)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_lt_half : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have hδ_km : δ * k * (m : ℝ) ≤ ε / 3 := by
      have h1 : δ ≤ (ε / 3) / (k * (m : ℝ)) := min_le_right _ _
      calc δ * k * (m : ℝ)
          = δ * (k * (m : ℝ)) := mul_assoc _ _ _
        _ ≤ ((ε / 3) / (k * (m : ℝ))) * (k * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ε / 3 := div_mul_cancel₀ _ (by positivity)
    have hδ_k : δ * k ≤ ε / 3 := by
      calc δ * k
          = (δ * k) * 1 := (mul_one _).symm
        _ ≤ (δ * k) * (m : ℝ) := mul_le_mul_of_nonneg_left hm_ge_one (by positivity)
        _ = δ * k * (m : ℝ) := rfl
        _ ≤ ε / 3 := hδ_km
    have hφ_ex : ∀ i : Fin m, ∃ φ ∈ convSet W,
        (∀ t ∈ UList i, 1 - δ < (φ t : ℝ)) ∧ (∀ t ∉ NList i, (φ t : ℝ) < δ) :=
      fun i ↦ hU_approx (pts i) δ hδ_pos hδ_lt_half
    choose φ hφ_mem hφ_U hφ_N using hφ_ex
    let ψ_val : Fin m → K → ℝ := fun i t ↦
      (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), (1 - (φ j t : ℝ))) *
        (φ i t : ℝ)
    have hψ_nonneg : ∀ i : Fin m, ∀ t : K, 0 ≤ ψ_val i t := fun i t ↦
      mul_nonneg
        (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (unitInterval.le_one _))
        (unitInterval.nonneg _)
    have hψ_sum_eq : ∀ t : K,
        (∑ i : Fin m, ψ_val i t) = 1 - ∏ j : Fin m, (1 - (φ j t : ℝ)) := by
      intro t
      have hfull : Finset.univ.filter (fun i : Fin m ↦ i.1 < m) = Finset.univ := by
        ext i; simp
      have htel := telescoping_partition_sum (fun i : Fin m ↦ (φ i t : ℝ)) m le_rfl
      simpa only [hfull, ψ_val] using htel
    have hψ_sum_nonneg : ∀ t : K, 0 ≤ ∑ i : Fin m, ψ_val i t := fun t ↦
      Finset.sum_nonneg fun i _ ↦ hψ_nonneg i t
    have hψ_sum_le_one : ∀ t : K, ∑ i : Fin m, ψ_val i t ≤ 1 := by
      intro t
      rw [hψ_sum_eq t]
      exact sub_le_self 1 (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (unitInterval.le_one _))
    have hψ_sum_gt : ∀ t : K, 1 - δ < ∑ i : Fin m, ψ_val i t := by
      intro t
      obtain ⟨i₀, hti₀⟩ := hcov_fin t
      have hφi₀ : 1 - δ < (φ i₀ t : ℝ) := hφ_U i₀ t hti₀
      have hprod_le := finset_prod_one_sub_le_of_mem Finset.univ (fun j : Fin m ↦ (φ j t : ℝ))
        (fun j _ ↦ unitInterval.nonneg _) (fun j _ ↦ unitInterval.le_one _) (Finset.mem_univ i₀)
      rw [hψ_sum_eq t]
      linarith
    have hψ_not_N : ∀ i : Fin m, ∀ t ∉ NList i, ψ_val i t < δ := by
      intro i t htN
      dsimp only [ψ_val]
      have hprod_le1 : ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1),
          (1 - (φ j t : ℝ)) ≤ 1 :=
        finset_prod_one_sub_le_one _ (fun j ↦ (φ j t : ℝ))
          (fun j _ ↦ unitInterval.nonneg _) (fun j _ ↦ unitInterval.le_one _)
      calc (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), (1 - (φ j t : ℝ))) *
              (φ i t : ℝ)
          ≤ 1 * (φ i t : ℝ) := mul_le_mul_of_nonneg_right hprod_le1 (unitInterval.nonneg _)
        _ = (φ i t : ℝ) := one_mul _
        _ < δ := hφ_N i t htN
    let h : C(K, FuzzyNumber) := tailCombo φ gList m
    have hh_mem : h ∈ W := tailCombo_mem hW hφ_mem (fun i ↦ hfxW (pts i)) m
    have hh_eval : ∀ t : K, h t = ∑ i : Fin m, ψ_val i t • gList i t := by
      intro t
      have hfull : Finset.univ.filter (fun i : Fin m ↦ m - m ≤ i.1) = Finset.univ := by
        ext i; simp
      have hinner : ∀ i : Fin m,
          Finset.univ.filter (fun j : Fin m ↦ m - m ≤ j.1 ∧ j.1 < i.1) =
            Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1) := by
        intro i; ext j; simp
      simpa only [h, hfull, hinner, ψ_val] using tailCombo_eval φ gList m le_rfl t
    have hh_dist : dist f h ≤ S + ε := by
      rw [ContinuousMap.dist_le (by linarith)]
      intro t
      let st : ℝ := ∑ i : Fin m, ψ_val i t
      have hst0 : 0 ≤ st := hψ_sum_nonneg t
      have hst1 : st ≤ 1 := hψ_sum_le_one t
      have hst_gt : 1 - δ < st := hψ_sum_gt t
      have hterm1 : dist (f t) (st • f t) ≤ ε / 3 := by
        have hf1 : f t = (1 : ℝ) • f t := (one_smul ℝ (f t)).symm
        calc dist (f t) (st • f t)
            = dist ((1 : ℝ) • f t) (st • f t) := by rw [← hf1]
          _ ≤ |(1 : ℝ) - st| * dist (f t) 0 :=
              FuzzyNumber.dist_smul_left_of_nonneg zero_le_one hst0 (f t)
          _ = (1 - st) * dist (f t) (pointwiseZero t) := by
              rw [abs_of_nonneg (sub_nonneg.mpr hst1), pointwiseZero_apply]
          _ ≤ δ * dist f pointwiseZero :=
              mul_le_mul (by linarith) (ContinuousMap.dist_apply_le_dist t)
                dist_nonneg hδ_pos.le
          _ ≤ δ * k := mul_le_mul_of_nonneg_left hk_zero hδ_pos.le
          _ ≤ ε / 3 := hδ_k
      have hst_smul : st • f t = ∑ i : Fin m, ψ_val i t • f t :=
        finset_sum_smul_of_nonneg Finset.univ (fun i : Fin m ↦ ψ_val i t)
          (fun i _ ↦ hψ_nonneg i t) (f t)
      have hterm2 : dist (st • f t) (h t) ≤ (S + ε / 3) + ε / 3 := by
        have hsum_le : dist (st • f t) (h t) ≤
            ∑ i : Fin m, ψ_val i t * dist (f t) (gList i t) := by
          rw [hst_smul, hh_eval t]
          refine (FuzzyNumber.dist_sum_le_sum_dist Finset.univ _ _).trans ?_
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [FuzzyNumber.dist_smul, abs_of_nonneg (hψ_nonneg i t)]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ t ∈ NList i)]
          at hsum_le
        have hI :
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ t ∈ NList i),
              ψ_val i t * dist (f t) (gList i t) ≤ S + ε / 3 := by
          calc ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ t ∈ NList i),
                ψ_val i t * dist (f t) (gList i t)
              ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ t ∈ NList i),
                  ψ_val i t * (S + ε / 3) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hiN : t ∈ NList i := (Finset.mem_filter.mp hi).2
                exact mul_le_mul_of_nonneg_left (le_of_lt hiN) (hψ_nonneg i t)
            _ = (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ t ∈ NList i), ψ_val i t) *
                  (S + ε / 3) := (Finset.sum_mul _ _ _).symm
            _ ≤ (∑ i : Fin m, ψ_val i t) * (S + ε / 3) :=
                mul_le_mul_of_nonneg_right
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun i _ _ ↦ hψ_nonneg i t) (by linarith)
            _ ≤ 1 * (S + ε / 3) := mul_le_mul_of_nonneg_right hst1 (by linarith)
            _ = S + ε / 3 := one_mul _
        have hJ :
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ t ∉ NList i),
              ψ_val i t * dist (f t) (gList i t) ≤ ε / 3 := by
          calc ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ t ∉ NList i),
                ψ_val i t * dist (f t) (gList i t)
              ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin m ↦ t ∉ NList i), (δ * k) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hiN : t ∉ NList i := (Finset.mem_filter.mp hi).2
                exact mul_le_mul (hψ_not_N i t hiN).le
                  ((ContinuousMap.dist_apply_le_dist t).trans (hk_item i))
                  dist_nonneg hδ_pos.le
            _ ≤ ∑ _i : Fin m, (δ * k) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ ↦ by positivity
            _ = δ * k * (m : ℝ) := by simp [mul_comm]
            _ ≤ ε / 3 := hδ_km
        linarith
      calc dist (f t) (h t)
          ≤ dist (f t) (st • f t) + dist (st • f t) (h t) := dist_triangle _ _ _
        _ ≤ ε / 3 + ((S + ε / 3) + ε / 3) := add_le_add hterm1 hterm2
        _ = S + ε := by ring
    exact (csInf_le (distToSet_bddBelow f W) ⟨h, hh_mem, rfl⟩).trans hh_dist
  have husc : UpperSemicontinuousOn (pointwiseDistToSet f W) Set.univ :=
    (upperSemicontinuous_pointwiseDistToSet f hW.1).upperSemicontinuousOn Set.univ
  obtain ⟨x₀, _, hx₀_max⟩ :=
    husc.exists_isMaxOn Set.univ_nonempty isCompact_univ
  have hS_eq : S = pointwiseDistToSet f W x₀ := by
    refine le_antisymm ?_ (hS_ge x₀)
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    exact hx₀_max (Set.mem_univ y)
  refine ⟨x₀, le_antisymm (hupper.trans hS_eq.le) ?_⟩
  exact pointwiseDistToSet_le_distToSet f hW.1 x₀

end MainTheorem

section WitnessAndErratum

/-- The proper fuzzy subspace of continuous fuzzy-number-valued functions on `[0, 1]` vanishing
at `0`. -/
def zeroAtZeroSubspace : Set C(unitInterval, FuzzyNumber) := {g | g 0 = 0}

/-- Membership characterization for `zeroAtZeroSubspace`. -/
@[simp] lemma mem_zeroAtZeroSubspace_iff (g : C(unitInterval, FuzzyNumber)) :
    g ∈ zeroAtZeroSubspace ↔ g 0 = 0 := Iff.rfl

/-- `zeroAtZeroSubspace` is a fuzzy subspace of `C(unitInterval, FuzzyNumber)`. -/
theorem isFuzzySubspace_zeroAtZeroSubspace : IsFuzzySubspace zeroAtZeroSubspace := by
  refine ⟨⟨pointwiseZero, by simp⟩, fun f hf g hg ↦ ?_, fun c f hf ↦ ?_⟩
  · simp only [mem_zeroAtZeroSubspace_iff, pointwiseAdd_apply] at *
    rw [hf, hg, add_zero]
  · simp only [mem_zeroAtZeroSubspace_iff, pointwiseRealSmul_apply] at *
    rw [hf, smul_zero]

/-- `zeroAtZeroSubspace` is a proper subset of `C(unitInterval, FuzzyNumber)`, witnessed by the
constant function `1`. -/
theorem zeroAtZeroSubspace_ne_univ : zeroAtZeroSubspace ≠ Set.univ := by
  intro huniv
  have hmem : ContinuousMap.const unitInterval (1 : FuzzyNumber) ∈ zeroAtZeroSubspace := by
    rw [huniv]
    exact Set.mem_univ _
  rw [mem_zeroAtZeroSubspace_iff, ContinuousMap.const_apply] at hmem
  have hu := congr_arg (fun u : FuzzyNumber ↦ u.upper 0) hmem
  simp only [FuzzyNumber.upper_one ⟨le_rfl, zero_le_one⟩,
    FuzzyNumber.upper_zero ⟨le_rfl, zero_le_one⟩] at hu
  exact one_ne_zero hu

/-- Every continuous `[0, 1]`-valued multiplier belongs to `convSet zeroAtZeroSubspace`. -/
theorem convSet_zeroAtZeroSubspace_eq_univ : convSet zeroAtZeroSubspace = Set.univ := by
  ext φ
  simp only [Set.mem_univ, iff_true]
  intro f hf g hg
  simp only [mem_zeroAtZeroSubspace_iff, pointwiseAdd_apply, unitIntervalSmul_apply] at *
  rw [hf, hg, smul_zero, smul_zero, add_zero]

/-- `convSet zeroAtZeroSubspace` separates the points of `unitInterval`. -/
theorem separatesPoints_convSet_zeroAtZeroSubspace :
    SeparatesPoints (convSet zeroAtZeroSubspace) := by
  rw [convSet_zeroAtZeroSubspace_eq_univ]
  intro s t hst
  exact ⟨ContinuousMap.id unitInterval, Set.mem_univ _, hst⟩

private lemma dist_one_zero_fuzzyNumber : dist (1 : FuzzyNumber) 0 = 1 := by
  change dist (FuzzyNumber.crisp 1) (FuzzyNumber.crisp 0) = 1
  rw [FuzzyNumber.dist_crisp]
  norm_num

private noncomputable def rampFun (x : unitInterval) : C(unitInterval, FuzzyNumber) where
  toFun t := min ((t : ℝ) / (x : ℝ)) 1 • (1 : FuzzyNumber)
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun t ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hcont : Continuous fun s : unitInterval ↦ min ((s : ℝ) / (x : ℝ)) 1 :=
      (continuous_subtype_val.div_const (x : ℝ)).min continuous_const
    have hlim := Metric.tendsto_nhds.mp (hcont.continuousAt (x := t)) ε hε
    filter_upwards [hlim] with s hs
    have hnonneg : ∀ u : unitInterval, 0 ≤ min ((u : ℝ) / (x : ℝ)) 1 := fun u ↦
      le_min (div_nonneg (unitInterval.nonneg u) (unitInterval.nonneg x)) zero_le_one
    refine (FuzzyNumber.dist_smul_left_of_nonneg (hnonneg s) (hnonneg t)
      (1 : FuzzyNumber)).trans_lt ?_
    rw [dist_one_zero_fuzzyNumber, mul_one]
    simpa [Real.dist_eq] using hs

private lemma rampFun_mem (x : unitInterval) : rampFun x ∈ zeroAtZeroSubspace := by
  simp [rampFun]

private lemma rampFun_apply_self {x : unitInterval} (hx : x ≠ 0) : rampFun x x = 1 := by
  have hx_pos : 0 < (x : ℝ) :=
    lt_of_le_of_ne (unitInterval.nonneg x) (Ne.symm (Subtype.coe_ne_coe.mpr hx))
  simp [rampFun, div_self hx_pos.ne']

/-- At `x = 0`, the pointwise distance from the constant function `1` to `zeroAtZeroSubspace`
equals `1`. -/
theorem pointwiseDistToSet_const_one_zeroAtZeroSubspace_zero :
    pointwiseDistToSet (ContinuousMap.const unitInterval (1 : FuzzyNumber))
      zeroAtZeroSubspace 0 = 1 := by
  have himg :
      ((fun g : C(unitInterval, FuzzyNumber) ↦
          dist (ContinuousMap.const unitInterval (1 : FuzzyNumber) 0) (g 0)) ''
        zeroAtZeroSubspace) = {1} := by
    ext r
    simp only [Set.mem_image, mem_zeroAtZeroSubspace_iff, ContinuousMap.const_apply,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨g, hg0, rfl⟩
      rw [hg0, dist_one_zero_fuzzyNumber]
    · rintro rfl
      exact ⟨pointwiseZero, rfl, dist_one_zero_fuzzyNumber⟩
  rw [pointwiseDistToSet, himg, csInf_singleton]

/-- At every `x ≠ 0` in `[0, 1]`, the pointwise distance from the constant function `1` to
`zeroAtZeroSubspace` equals `0`. -/
theorem pointwiseDistToSet_const_one_zeroAtZeroSubspace_of_ne_zero {x : unitInterval}
    (hx : x ≠ 0) :
    pointwiseDistToSet (ContinuousMap.const unitInterval (1 : FuzzyNumber))
      zeroAtZeroSubspace x = 0 := by
  let f : C(unitInterval, FuzzyNumber) := ContinuousMap.const unitInterval (1 : FuzzyNumber)
  refine le_antisymm ?_ (pointwiseDistToSet_nonneg f isFuzzySubspace_zeroAtZeroSubspace.1 x)
  have hle : pointwiseDistToSet f zeroAtZeroSubspace x ≤ dist (f x) (rampFun x x) :=
    csInf_le (pointwiseDistToSet_bddBelow f zeroAtZeroSubspace x) ⟨rampFun x, rampFun_mem x, rfl⟩
  simpa [f, rampFun_apply_self hx] using hle

/-- Discontinuity counterexample: the pointwise distance map
`x ↦ pointwiseDistToSet (ContinuousMap.const unitInterval 1) zeroAtZeroSubspace x` takes value `1`
at `0` and `0` on `(0, 1]`, hence is not continuous on `[0, 1]`. -/
theorem not_continuous_pointwiseDistToSet_erratum :
    ¬ Continuous
      (pointwiseDistToSet (ContinuousMap.const unitInterval (1 : FuzzyNumber))
        zeroAtZeroSubspace) := by
  intro hcont
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuous_iff.mp hcont 0 (1 / 2) (by norm_num)
  let c : ℝ := min (δ / 2) 1
  have hc_pos : 0 < c := lt_min (half_pos hδ) zero_lt_one
  let y : unitInterval := ⟨c, hc_pos.le, min_le_right _ _⟩
  have hy_ne : y ≠ 0 := by
    intro hy0
    have : (y : ℝ) = 0 := congr_arg Subtype.val hy0
    linarith
  have hdist_y : dist y 0 < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg hc_pos.le]
    have hc_le : c ≤ δ / 2 := min_le_left _ _
    linarith
  have hval := hδ_spec y hdist_y
  rw [pointwiseDistToSet_const_one_zeroAtZeroSubspace_of_ne_zero hy_ne,
    pointwiseDistToSet_const_one_zeroAtZeroSubspace_zero, Real.dist_eq] at hval
  norm_num at hval

/-- Non-degenerate joint-hypothesis witness for `exists_distToSet_eq_pointwiseDistToSet`
(Theorem 3.2): on `unitInterval`, `zeroAtZeroSubspace` is a proper fuzzy subspace whose
multiplier set separates points, and for the constant function `1`, the global distance
`distToSet f zeroAtZeroSubspace` equals `pointwiseDistToSet f zeroAtZeroSubspace 0` and `1`. -/
theorem witness_subspaceApproximation :
    let f : C(unitInterval, FuzzyNumber) := ContinuousMap.const unitInterval (1 : FuzzyNumber)
    IsFuzzySubspace zeroAtZeroSubspace ∧
      zeroAtZeroSubspace ≠ Set.univ ∧
      SeparatesPoints (convSet zeroAtZeroSubspace) ∧
      distToSet f zeroAtZeroSubspace = pointwiseDistToSet f zeroAtZeroSubspace 0 ∧
      distToSet f zeroAtZeroSubspace = 1 := by
  intro f
  refine ⟨isFuzzySubspace_zeroAtZeroSubspace, zeroAtZeroSubspace_ne_univ,
    separatesPoints_convSet_zeroAtZeroSubspace, ?_⟩
  have h0 : pointwiseDistToSet f zeroAtZeroSubspace 0 = 1 :=
    pointwiseDistToSet_const_one_zeroAtZeroSubspace_zero
  have hge : 1 ≤ distToSet f zeroAtZeroSubspace :=
    (le_of_eq h0.symm).trans
      (pointwiseDistToSet_le_distToSet f isFuzzySubspace_zeroAtZeroSubspace.1 0)
  have hle : distToSet f zeroAtZeroSubspace ≤ 1 := by
    have hmem : pointwiseZero ∈ zeroAtZeroSubspace := by
      rw [mem_zeroAtZeroSubspace_iff, pointwiseZero_apply]
    have hdist_le : dist f pointwiseZero ≤ 1 := by
      rw [ContinuousMap.dist_le zero_le_one]
      intro t
      rw [ContinuousMap.const_apply, pointwiseZero_apply, dist_one_zero_fuzzyNumber]
    exact (csInf_le (distToSet_bddBelow f zeroAtZeroSubspace)
      ⟨pointwiseZero, hmem, rfl⟩).trans hdist_le
  have heq : distToSet f zeroAtZeroSubspace = 1 := le_antisymm hle hge
  exact ⟨heq.trans h0.symm, heq⟩

end WitnessAndErratum

end Papers.arxiv_2512_20667
