module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikram Singh, Min Sun, "An Algorithm to
   Solve Cardinality Constrained Quadratic Optimization Problem with an Application to the Best
   Subset Selection in Regression", arXiv:2504.04043v1, https://arxiv.org/abs/2504.04043, DOI:
   https://doi.org/10.14736/kyb-2026-3-0373. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Problem Formulations: CCQO, OLS, BSS, BBSS, MIO, and Submatrix Lower Bounds

Formalization of the optimization problem formulations and equivalence results from Sections 1, 2,
and 4 of Singh and Sun (`arXiv:2504.04043v1`), carried out under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_04043.l0Norm`: $\ell_0$ support cardinality $\|x\|_0$ on `κ → ℝ`, with
  `_def`, `l0Norm_zero`, `l0Norm_neg`, `l0Norm_smul_of_ne_zero`, `l0Norm_single_of_ne_zero`,
  `l0Norm_le_card`, `l0Norm_eq_zero_iff`, `l0Norm_pos_of_ne_zero`, `l0Norm_le_of_eq_zero`,
  `l0Norm_update_zero`, and `l0Norm_update_ne_zero`.
- `Papers.arxiv_2504_04043.boxSet`, `Papers.arxiv_2504_04043.ccqoObj`,
  `Papers.arxiv_2504_04043.ccqoFeasibleSet`, `Papers.arxiv_2504_04043.IsCCQOMin`: coordinate
  boxes, quadratic objective, cardinality-constrained box feasible set, optimality predicate for
  CCQO, compactness, and existence theorems (`exists_isCCQOMin`, `exists_isCCQOMin_of_zero_mem`).
- `Papers.arxiv_2504_04043.IsOLSSol`, `Papers.arxiv_2504_04043.bssFeasibleSet`,
  `Papers.arxiv_2504_04043.IsBSSSol`, `Papers.arxiv_2504_04043.exists_isBSSSol`: ordinary
  least-squares optimality (OLS), normal-equation and full-rank uniqueness equivalences
  (`isOLSSol_iff_normalEq`, `isOLSSol_iff_eq_multipleOlsEstimate`), best subset selection (BSS),
  and unconditional existence of BSS minimizers via finite-dimensional orthogonal projection.
- `Papers.arxiv_2504_04043.bssQ`, `Papers.arxiv_2504_04043.bssq`,
  `Papers.arxiv_2504_04043.bssc`, `Papers.arxiv_2504_04043.ccqoObj_bss_eq_olsObjective`,
  `Papers.arxiv_2504_04043.isBSSSol_iff_isCCQOMin_of_exists_mem_boxSet`: quadratic reformulation
  BBSS and exact optimality and optimal-value equivalence with BSS when a BSS minimizer lies in
  the bounding box.
- `Papers.arxiv_2504_04043.IsMIOCardFeasible`,
  `Papers.arxiv_2504_04043.l0Norm_le_iff_exists_isMIOCardFeasible`,
  `Papers.arxiv_2504_04043.isBSSSol_box_iff_mio`: mixed-integer big-$M$ reformulation of the
  cardinality constraint and optimality equivalence on `[-M, M]^κ`.
- `Papers.arxiv_2504_04043.subBoxSet`, `Papers.arxiv_2504_04043.subsetBoxMin`,
  `Papers.arxiv_2504_04043.extendZero`, `Papers.arxiv_2504_04043.ccqoObj_extendZero`,
  `Papers.arxiv_2504_04043.subsetBoxMin_eq_submatrix_sInf`: support-restricted coordinate boxes,
  tight box lower bounds `lb f(V)`, and exact reduction to the principal submatrix problem over
  `I : Finset κ`.

## Source correspondence

From `main.tex`:

- Section 1 (Eq. (CCQO)): `l0Norm`, `boxSet`, `ccqoObj`, `ccqoFeasibleSet`, `IsCCQOMin`,
  `exists_isCCQOMin`, `exists_isCCQOMin_of_zero_mem`.
- Section 2 (Eq. (OLS), Eq. (BSS)): `IsOLSSol`, `isOLSSol_iff_normalEq`,
  `isOLSSol_iff_eq_multipleOlsEstimate`, `bssFeasibleSet`, `IsBSSSol`, `exists_isBSSSol`.
- Subsection 2.2 (MIO formulation): `IsMIOCardFeasible`, `l0Norm_le_iff_exists_isMIOCardFeasible`,
  `isBSSSol_box_iff_mio`.
- Section 4 (Eq. (BBSS) and `lb f(V)`): `bssQ`, `bssq`, `bssc`, `ccqoObj_bss_eq_olsObjective`,
  `isCCQOMin_of_isBSSSol`, `isBSSSol_of_isCCQOMin_of_mem_boxSet`, `isBSSSol_of_isCCQOMin`,
  `isBSSSol_iff_isCCQOMin_of_exists_mem_boxSet`, `subBoxSet`, `subsetBoxMin`, `extendZero`,
  `ccqoObj_extendZero`, `subsetBoxMin_eq_submatrix_sInf`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2504_04043

/-! ### Support Cardinality (`l0Norm`) -/

section L0Norm

variable {κ : Type*} [Fintype κ]

/-- The $\ell_0$ support cardinality $\|x\|_0$ of a coordinate vector `x : κ → ℝ`, defined as the
number of nonzero entries $\{i \in \kappa : x_i \ne 0\}$. -/
noncomputable def l0Norm (x : κ → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i ↦ x i ≠ 0).card

lemma l0Norm_def (x : κ → ℝ) [DecidablePred fun i ↦ x i ≠ 0] :
    l0Norm x = (Finset.univ.filter fun i ↦ x i ≠ 0).card := by
  classical
  unfold l0Norm
  congr 1
  ext i
  simp

@[simp, grind =]
lemma l0Norm_zero : l0Norm (0 : κ → ℝ) = 0 := by
  classical
  simp [l0Norm_def]

@[simp, grind =]
lemma l0Norm_neg (x : κ → ℝ) : l0Norm (-x) = l0Norm x := by
  classical
  simp [l0Norm_def]

/-- Scaling a vector `x : κ → ℝ` by a nonzero scalar `c ≠ 0` preserves its $\ell_0$ support
cardinality `l0Norm x`. -/
theorem l0Norm_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (x : κ → ℝ) :
    l0Norm (c • x) = l0Norm x := by
  classical
  simp [l0Norm_def, hc]

@[simp, grind =]
lemma l0Norm_single_of_ne_zero [DecidableEq κ] (i : κ) {a : ℝ} (ha : a ≠ 0) :
    l0Norm (Pi.single i a : κ → ℝ) = 1 := by
  classical
  rw [l0Norm_def]
  have hfilt : (Finset.univ.filter fun j : κ ↦ (Pi.single i a : κ → ℝ) j ≠ 0) = {i} := by
    ext j
    simp [Pi.single_apply, ha]
  rw [hfilt, Finset.card_singleton]

/-- The $\ell_0$ support cardinality `l0Norm x` is at most `Fintype.card κ`. -/
theorem l0Norm_le_card (x : κ → ℝ) : l0Norm x ≤ Fintype.card κ := by
  classical
  rw [l0Norm_def]
  exact Finset.card_filter_le (Finset.univ : Finset κ) _

/-- The $\ell_0$ support cardinality `l0Norm x` vanishes if and only if `x = 0`. -/
@[simp]
theorem l0Norm_eq_zero_iff (x : κ → ℝ) : l0Norm x = 0 ↔ x = 0 := by
  classical
  rw [l0Norm_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [funext_iff]

/-- Any nonzero vector `x : κ → ℝ` has strictly positive $\ell_0$ support cardinality. -/
theorem l0Norm_pos_of_ne_zero {x : κ → ℝ} (hx : x ≠ 0) : 0 < l0Norm x :=
  Nat.pos_of_ne_zero fun h0 ↦ hx ((l0Norm_eq_zero_iff x).mp h0)

/-- If every coordinate of `x : κ → ℝ` outside `I : Finset κ` vanishes, then
`l0Norm x ≤ I.card`. -/
theorem l0Norm_le_of_eq_zero {x : κ → ℝ} {I : Finset κ} (hI : ∀ i, i ∉ I → x i = 0) :
    l0Norm x ≤ I.card := by
  classical
  rw [l0Norm_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi
  by_contra hni
  exact hi.2 (hI i hni)

/-- Setting coordinate `i` of `x : κ → ℝ` to `0` keeps `l0Norm x` unchanged when `x i = 0` and
decreases it by `1` otherwise. -/
theorem l0Norm_update_zero [DecidableEq κ] (x : κ → ℝ) (i : κ) :
    l0Norm (Function.update x i 0) = if x i = 0 then l0Norm x else l0Norm x - 1 := by
  classical
  rw [l0Norm_def, l0Norm_def]
  have hfilt : (Finset.univ.filter fun j ↦ Function.update x i 0 j ≠ 0) =
      (Finset.univ.filter fun j ↦ x j ≠ 0).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      Function.update_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hfilt]
  by_cases hx : x i = 0
  · rw [Finset.erase_eq_of_notMem (by simp [hx])]
    simp [hx]
  · rw [Finset.card_erase_of_mem (by simp [hx])]
    simp [hx]

/-- Setting a single coordinate `i` of `x : κ → ℝ` to `0` cannot increase `l0Norm x`. -/
theorem l0Norm_update_zero_le [DecidableEq κ] (x : κ → ℝ) (i : κ) :
    l0Norm (Function.update x i 0) ≤ l0Norm x := by
  rw [l0Norm_update_zero]
  split_ifs <;> omega

/-- Updating coordinate `i` of `x : κ → ℝ` to a nonzero value `a ≠ 0` increases `l0Norm x` by `1`
if `x i = 0` and keeps it unchanged otherwise. -/
theorem l0Norm_update_ne_zero [DecidableEq κ] (x : κ → ℝ) (i : κ) {a : ℝ} (ha : a ≠ 0) :
    l0Norm (Function.update x i a) = if x i = 0 then l0Norm x + 1 else l0Norm x := by
  classical
  rw [l0Norm_def, l0Norm_def]
  have hfilt : (Finset.univ.filter fun j ↦ Function.update x i a j ≠ 0) =
      insert i (Finset.univ.filter fun j ↦ x j ≠ 0) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Function.update_apply]
    by_cases hji : j = i
    · subst hji; simp [ha]
    · simp [hji]
  rw [hfilt]
  by_cases hx : x i = 0
  · rw [Finset.card_insert_of_notMem (by simp [hx])]
    simp [hx]
  · rw [Finset.card_insert_of_mem (by simp [hx])]
    simp [hx]

/-- Updating a coordinate of `x : κ → ℝ` to a nonzero value `a ≠ 0` increases `l0Norm x` by at
most `1`. -/
theorem l0Norm_update_ne_zero_le [DecidableEq κ] (x : κ → ℝ) (i : κ) {a : ℝ} (ha : a ≠ 0) :
    l0Norm (Function.update x i a) ≤ l0Norm x + 1 := by
  rw [l0Norm_update_ne_zero x i ha]
  split_ifs <;> omega

/-- Updating a single coordinate of `x : κ → ℝ` to any scalar `a : ℝ` increases `l0Norm x` by at
most `1`. -/
theorem l0Norm_update_le [DecidableEq κ] (x : κ → ℝ) (i : κ) (a : ℝ) :
    l0Norm (Function.update x i a) ≤ l0Norm x + 1 := by
  by_cases ha : a = 0
  · subst ha
    exact (l0Norm_update_zero_le x i).trans (Nat.le_succ _)
  · exact l0Norm_update_ne_zero_le x i ha

end L0Norm

/-! ### Coordinate Boxes and CCQO -/

section BoxSet

variable {κ : Type*}

/-- Closed coordinate box $[\underline{B}, \overline{B}] = \prod_{i \in \kappa} [lb_i, ub_i]$. -/
def boxSet (lb ub : κ → ℝ) : Set (κ → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc (lb i) (ub i)

lemma boxSet_def (lb ub : κ → ℝ) :
    boxSet lb ub = Set.pi Set.univ fun i ↦ Set.Icc (lb i) (ub i) := by
  simp [boxSet]

@[simp, grind =]
lemma mem_boxSet_iff (lb ub : κ → ℝ) (x : κ → ℝ) :
    x ∈ boxSet lb ub ↔ ∀ i, lb i ≤ x i ∧ x i ≤ ub i := by
  simp [boxSet_def, Pi.le_def, forall_and]

/-- Every coordinate box `boxSet lb ub` in `κ → ℝ` is closed in the product topology. -/
theorem isClosed_boxSet (lb ub : κ → ℝ) : IsClosed (boxSet lb ub) :=
  isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- Every coordinate box `boxSet lb ub` in `κ → ℝ` is compact in the product topology. -/
theorem isCompact_boxSet (lb ub : κ → ℝ) : IsCompact (boxSet lb ub) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- A coordinate box `boxSet lb ub` is nonempty if and only if `lb i ≤ ub i` for every `i`. -/
theorem nonempty_boxSet_iff (lb ub : κ → ℝ) :
    (boxSet lb ub).Nonempty ↔ ∀ i, lb i ≤ ub i := by
  refine ⟨fun ⟨x, hx⟩ i ↦ ?_, fun h ↦ ⟨lb, ?_⟩⟩
  · have hi := (mem_boxSet_iff lb ub x).mp hx i
    exact hi.1.trans hi.2
  · rw [mem_boxSet_iff]
    exact fun i ↦ ⟨le_rfl, h i⟩

/-- The origin `0 : κ → ℝ` belongs to `boxSet lb ub` if and only if `lb i ≤ 0 ≤ ub i` for every
`i`. -/
theorem zero_mem_boxSet_iff (lb ub : κ → ℝ) :
    (0 : κ → ℝ) ∈ boxSet lb ub ↔ ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i := by
  simp [mem_boxSet_iff]

end BoxSet

section CCQO

variable {κ : Type*} [Fintype κ]

/-- Quadratic objective function $f(x) = \frac{1}{2} x^{\mathsf{T}} Q x + q^{\mathsf{T}} x + c$
for cardinality-constrained quadratic optimization (CCQO). -/
noncomputable def ccqoObj (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (x : κ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + q ⬝ᵥ x + c

lemma ccqoObj_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) :
    ccqoObj Q q c = fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + q ⬝ᵥ x + c := by
  funext x
  simp [ccqoObj]

@[simp, grind =]
lemma ccqoObj_apply (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (x : κ → ℝ) :
    ccqoObj Q q c x = (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + q ⬝ᵥ x + c := by
  simp [ccqoObj]

/-- Evaluating the quadratic objective `ccqoObj Q q c` at `0 : κ → ℝ` yields the constant `c`. -/
lemma ccqoObj_zero (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) :
    ccqoObj Q q c 0 = c := by
  simp [ccqoObj_apply]

private lemma continuous_sum {α β : Type*} [TopologicalSpace α] (s : Finset β)
    {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous fun x ↦ ∑ b ∈ s, f b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have hsub : Continuous fun x ↦ ∑ b ∈ s, f b x :=
        ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add hsub

/-- The quadratic objective `ccqoObj Q q c` is continuous on `κ → ℝ` for any finite index type
`κ`. -/
theorem continuous_ccqoObj (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) :
    Continuous (ccqoObj Q q c) := by
  rw [ccqoObj_def]
  have hmulVec : ∀ i : κ, Continuous fun x : κ → ℝ ↦ (Q *ᵥ x) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_sum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
  have hquad : Continuous fun x : κ → ℝ ↦ x ⬝ᵥ (Q *ᵥ x) := by
    simp only [dotProduct]
    exact continuous_sum Finset.univ fun i _ ↦ (continuous_apply i).mul (hmulVec i)
  have hlin : Continuous fun x : κ → ℝ ↦ q ⬝ᵥ x := by
    simp only [dotProduct]
    exact continuous_sum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)
  exact ((continuous_const.mul hquad).add hlin).add continuous_const

private lemma isClosed_l0Norm_le (k : ℕ) :
    IsClosed {x : κ → ℝ | l0Norm x ≤ k} := by
  classical
  have heq : {x : κ → ℝ | l0Norm x ≤ k} =
      ⋃ I : {I : Finset κ // I.card ≤ k}, {x : κ → ℝ | ∀ i, i ∉ I.1 → x i = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    refine ⟨fun hx ↦ ⟨Finset.univ.filter (fun i ↦ x i ≠ 0), ?_, ?_⟩, fun ⟨I, hI, hx⟩ ↦ ?_⟩
    · simpa [l0Norm_def] using hx
    · intro i hi
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    · exact (l0Norm_le_of_eq_zero hx).trans hI
  rw [heq]
  refine isClosed_iUnion_of_finite fun I ↦ ?_
  have hsub : {x : κ → ℝ | ∀ i, i ∉ I.1 → x i = 0} =
      ⋂ i : {i : κ // i ∉ I.1}, {x : κ → ℝ | x i.1 = 0} := by
    ext x
    simp
  rw [hsub]
  exact isClosed_iInter fun i ↦ isClosed_eq (continuous_apply i.1) continuous_const

/-- Feasible set $\{x \in B : \|x\|_0 \le k\}$ for cardinality-constrained quadratic optimization
(CCQO). -/
def ccqoFeasibleSet (lb ub : κ → ℝ) (k : ℕ) : Set (κ → ℝ) :=
  {x | x ∈ boxSet lb ub ∧ l0Norm x ≤ k}

lemma ccqoFeasibleSet_def (lb ub : κ → ℝ) (k : ℕ) :
    ccqoFeasibleSet lb ub k = {x | x ∈ boxSet lb ub ∧ l0Norm x ≤ k} := by
  simp [ccqoFeasibleSet]

@[simp, grind =]
lemma mem_ccqoFeasibleSet_iff (lb ub : κ → ℝ) (k : ℕ) (x : κ → ℝ) :
    x ∈ ccqoFeasibleSet lb ub k ↔ x ∈ boxSet lb ub ∧ l0Norm x ≤ k :=
  Iff.rfl

/-- The cardinality-constrained box feasible set `ccqoFeasibleSet lb ub k` is closed in
`κ → ℝ`. -/
theorem isClosed_ccqoFeasibleSet (lb ub : κ → ℝ) (k : ℕ) :
    IsClosed (ccqoFeasibleSet lb ub k) :=
  (isClosed_boxSet lb ub).inter (isClosed_l0Norm_le k)

/-- The cardinality-constrained box feasible set `ccqoFeasibleSet lb ub k` is compact in
`κ → ℝ`. -/
theorem isCompact_ccqoFeasibleSet (lb ub : κ → ℝ) (k : ℕ) :
    IsCompact (ccqoFeasibleSet lb ub k) :=
  (isCompact_boxSet lb ub).of_isClosed_subset (isClosed_ccqoFeasibleSet lb ub k)
    fun _ hx ↦ hx.1

/-- Global optimality predicate for cardinality-constrained quadratic optimization (CCQO): `x` lies
in `ccqoFeasibleSet lb ub k` and minimizes `ccqoObj Q q c` over `ccqoFeasibleSet lb ub k`. -/
def IsCCQOMin (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (k : ℕ)
    (x : κ → ℝ) : Prop :=
  x ∈ ccqoFeasibleSet lb ub k ∧ IsMinOn (ccqoObj Q q c) (ccqoFeasibleSet lb ub k) x

lemma isCCQOMin_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (k : ℕ)
    (x : κ → ℝ) :
    IsCCQOMin Q q c lb ub k x ↔
      x ∈ ccqoFeasibleSet lb ub k ∧ IsMinOn (ccqoObj Q q c) (ccqoFeasibleSet lb ub k) x :=
  Iff.rfl

/-- Unfolded characterization of `IsCCQOMin Q q c lb ub k x` in terms of box membership,
`l0Norm x ≤ k`, and objective optimality over all `k`-sparse points in `boxSet lb ub`. -/
theorem isCCQOMin_iff (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (k : ℕ)
    (x : κ → ℝ) :
    IsCCQOMin Q q c lb ub k x ↔
      x ∈ boxSet lb ub ∧ l0Norm x ≤ k ∧
        ∀ y, y ∈ boxSet lb ub → l0Norm y ≤ k → ccqoObj Q q c x ≤ ccqoObj Q q c y := by
  simp only [IsCCQOMin, isMinOn_iff, mem_ccqoFeasibleSet_iff, and_imp, and_assoc]

/-- Whenever `ccqoFeasibleSet lb ub k` is nonempty, `ccqoObj Q q c` attains a global minimum on
it (for arbitrary `Q`, `q`, `c`). -/
theorem exists_isCCQOMin (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) {lb ub : κ → ℝ} {k : ℕ}
    (hne : (ccqoFeasibleSet lb ub k).Nonempty) :
    ∃ x, IsCCQOMin Q q c lb ub k x :=
  (isCompact_ccqoFeasibleSet lb ub k).exists_isMinOn hne (continuous_ccqoObj Q q c).continuousOn

/-- If `0` lies in `boxSet lb ub` (that is, `lb i ≤ 0 ≤ ub i` for all `i`), then
`ccqoFeasibleSet lb ub k` is nonempty and `IsCCQOMin Q q c lb ub k` has a solution. -/
theorem exists_isCCQOMin_of_zero_mem (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) {lb ub : κ → ℝ}
    (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (k : ℕ) :
    ∃ x, IsCCQOMin Q q c lb ub k x :=
  exists_isCCQOMin Q q c ⟨0, (zero_mem_boxSet_iff lb ub).mpr h0, by simp⟩

end CCQO

/-! ### OLS, BSS, BBSS, and MIO Formulations -/

section BSSFeasible

variable {κ : Type*} [Fintype κ]

/-- Feasible set $\{\beta \in \mathbb{R}^\kappa : \|\beta\|_0 \le k\}$ for best subset
selection. -/
def bssFeasibleSet (k : ℕ) : Set (κ → ℝ) :=
  {β | l0Norm β ≤ k}

lemma bssFeasibleSet_def (k : ℕ) :
    (bssFeasibleSet k : Set (κ → ℝ)) = {β | l0Norm β ≤ k} := by
  simp [bssFeasibleSet]

@[simp, grind =]
lemma mem_bssFeasibleSet_iff (k : ℕ) (β : κ → ℝ) :
    β ∈ bssFeasibleSet k ↔ l0Norm β ≤ k :=
  Iff.rfl

/-- The zero vector `0 : κ → ℝ` belongs to `bssFeasibleSet k` for every `k : ℕ`. -/
lemma zero_mem_bssFeasibleSet (k : ℕ) : (0 : κ → ℝ) ∈ bssFeasibleSet k := by
  simp

/-- The best-subset-selection feasible set `bssFeasibleSet k` is closed in `κ → ℝ`. -/
theorem isClosed_bssFeasibleSet (k : ℕ) :
    IsClosed (bssFeasibleSet k : Set (κ → ℝ)) :=
  isClosed_l0Norm_le k

end BSSFeasible

section OLSAndBSS

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Optimality predicate for ordinary least squares (OLS): `β` globally minimizes the
residual sum of squares `ProbabilityTheory.olsObjective X y`. -/
def IsOLSSol (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : Prop :=
  IsMinOn (ProbabilityTheory.olsObjective X y) Set.univ β

lemma isOLSSol_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    IsOLSSol X y β ↔ IsMinOn (ProbabilityTheory.olsObjective X y) Set.univ β :=
  Iff.rfl

/-- Unfolded characterization of `IsOLSSol X y β` as global minimization of
`ProbabilityTheory.olsObjective X y` over all `β' : κ → ℝ`. -/
theorem isOLSSol_iff (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    IsOLSSol X y β ↔
      ∀ β' : κ → ℝ, ProbabilityTheory.olsObjective X y β ≤ ProbabilityTheory.olsObjective X y β' :=
  ⟨fun h β' ↦ h (Set.mem_univ β'), fun h β' _ ↦ h β'⟩

/-- A coefficient vector `β : κ → ℝ` is an OLS minimizer for `(X, y)` if and only if it
satisfies the normal equations `ProbabilityTheory.gramMatrix X *ᵥ β = Xᵀ *ᵥ y`. -/
theorem isOLSSol_iff_normalEq (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    IsOLSSol X y β ↔ ProbabilityTheory.gramMatrix X *ᵥ β = Xᵀ *ᵥ y :=
  ProbabilityTheory.isMinOn_olsObjective_iff_normalEq X y β

/-- When `X.mulVec` is injective (full column rank), `IsOLSSol X y β` holds if and only if
`β` equals the closed-form estimator `ProbabilityTheory.multipleOlsEstimate X y`. -/
theorem isOLSSol_iff_eq_multipleOlsEstimate [DecidableEq κ] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (y : ι → ℝ) (β : κ → ℝ) :
    IsOLSSol X y β ↔ β = ProbabilityTheory.multipleOlsEstimate X y :=
  ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate
    ((ProbabilityTheory.isUnit_det_gramMatrix_iff_injective X).mpr hX) y β

/-- Optimality predicate for best subset selection (BSS): `β` has support cardinality at
most `k` and minimizes `ProbabilityTheory.olsObjective X y` over all `k`-sparse vectors. -/
def IsBSSSol (X : Matrix ι κ ℝ) (y : ι → ℝ) (k : ℕ) (β : κ → ℝ) : Prop :=
  β ∈ bssFeasibleSet k ∧ IsMinOn (ProbabilityTheory.olsObjective X y) (bssFeasibleSet k) β

lemma isBSSSol_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (k : ℕ) (β : κ → ℝ) :
    IsBSSSol X y k β ↔
      β ∈ bssFeasibleSet k ∧ IsMinOn (ProbabilityTheory.olsObjective X y) (bssFeasibleSet k) β :=
  Iff.rfl

/-- Unfolded characterization of `IsBSSSol X y k β` in terms of `l0Norm β ≤ k` and minimization
of `ProbabilityTheory.olsObjective X y` over all `k`-sparse vectors. -/
theorem isBSSSol_iff (X : Matrix ι κ ℝ) (y : ι → ℝ) (k : ℕ) (β : κ → ℝ) :
    IsBSSSol X y k β ↔
      l0Norm β ≤ k ∧
        ∀ β', l0Norm β' ≤ k →
          ProbabilityTheory.olsObjective X y β ≤ ProbabilityTheory.olsObjective X y β' := by
  simp only [IsBSSSol, isMinOn_iff, mem_bssFeasibleSet_iff]

private lemma exists_min_olsObjective_on_support (X : Matrix ι κ ℝ) (y : ι → ℝ) (I : Finset κ) :
    ∃ β : κ → ℝ, (∀ i, i ∉ I → β i = 0) ∧
      ∀ β' : κ → ℝ, (∀ i, i ∉ I → β' i = 0) →
        ProbabilityTheory.olsObjective X y β ≤ ProbabilityTheory.olsObjective X y β' := by
  classical
  let T : (I → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun α ↦ WithLp.toLp 2 (X.submatrix id Subtype.val *ᵥ α)
      map_add' := fun α₁ α₂ ↦ by
        ext i
        simp [Matrix.mulVec_add]
      map_smul' := fun r α ↦ by
        ext i
        simp [Matrix.mulVec_smul] }
  let S : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range T
  have _ : Module.Finite ℝ S := Module.Finite.range T
  have hS_closed : IsClosed (S : Set (EuclideanSpace ℝ ι)) :=
    Submodule.isClosed_of_finiteDimensional S
  have hS_complete : IsComplete (S : Set (EuclideanSpace ℝ ι)) := hS_closed.isComplete
  let yLp : EuclideanSpace ℝ ι := WithLp.toLp 2 y
  obtain ⟨v, hvS, hvmin⟩ := Submodule.exists_norm_eq_iInf_of_complete_subspace S hS_complete yLp
  obtain ⟨α, rfl⟩ := hvS
  let β : κ → ℝ := fun i ↦ if hi : i ∈ I then α ⟨i, hi⟩ else 0
  have hmulVec_eq : ∀ (γ : κ → ℝ), (∀ i, i ∉ I → γ i = 0) →
      X *ᵥ γ = X.submatrix id Subtype.val *ᵥ (fun j : I ↦ γ j.1) := fun γ hγ ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    have hsum : (∑ j : κ, X i j * γ j) = ∑ j ∈ I, X i j * γ j := by
      refine (Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ ?_).symm
      rw [hγ j hj, mul_zero]
    rw [hsum, ← Finset.sum_coe_sort I fun j ↦ X i j * γ j]
  have hβ_supp : ∀ i, i ∉ I → β i = 0 := fun i hi ↦ by simp [β, hi]
  refine ⟨β, hβ_supp, fun β' hβ' ↦ ?_⟩
  let α' : I → ℝ := fun j ↦ β' j.1
  have hβ_sub : (fun j : I ↦ β j.1) = α := by
    ext j
    simp [β, j.2]
  have hobj_eq : ∀ (γ : κ → ℝ) (hγ : ∀ i, i ∉ I → γ i = 0),
      ProbabilityTheory.olsObjective X y γ =
        ‖yLp - T (fun j : I ↦ γ j.1)‖ ^ 2 := fun γ hγ ↦ by
    have hsub : yLp - T (fun j : I ↦ γ j.1) = WithLp.toLp 2 (y - X *ᵥ γ) := by
      ext i
      change y i - (X.submatrix id Subtype.val *ᵥ fun j : I ↦ γ j.1) i = y i - (X *ᵥ γ) i
      rw [hmulVec_eq γ hγ]
    rw [hsub, EuclideanSpace.real_norm_sq_eq]
    simp [ProbabilityTheory.olsObjective_apply]
  rw [hobj_eq β hβ_supp, hobj_eq β' hβ', hβ_sub]
  have hbdd : BddBelow (Set.range fun w : (S : Set (EuclideanSpace ℝ ι)) ↦ ‖yLp - w‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  have hle : ‖yLp - T α‖ ≤ ‖yLp - T α'‖ := by
    rw [hvmin]
    exact ciInf_le hbdd ⟨T α', LinearMap.mem_range_self T α'⟩
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Unconditional existence of a best-subset-selection minimizer `IsBSSSol X y k β` for any
design matrix `X`, response `y`, and cardinality bound `k`, proved by orthogonal projection onto
each support subspace of size at most `k`. -/
theorem exists_isBSSSol (X : Matrix ι κ ℝ) (y : ι → ℝ) (k : ℕ) :
    ∃ β, IsBSSSol X y k β := by
  classical
  let f : Finset κ → (κ → ℝ) := fun I ↦
    Classical.choose (exists_min_olsObjective_on_support X y I)
  have hf_spec : ∀ I : Finset κ, (∀ i, i ∉ I → f I i = 0) ∧
      ∀ β' : κ → ℝ, (∀ i, i ∉ I → β' i = 0) →
        ProbabilityTheory.olsObjective X y (f I) ≤ ProbabilityTheory.olsObjective X y β' :=
    fun I ↦ Classical.choose_spec (exists_min_olsObjective_on_support X y I)
  let ℱ : Finset (Finset κ) := Finset.univ.filter fun I : Finset κ ↦ I.card ≤ k
  have hℱ_ne : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨I₀, hI₀_mem, hI₀_min⟩ :=
    Finset.exists_min_image ℱ (fun I ↦ ProbabilityTheory.olsObjective X y (f I)) hℱ_ne
  rw [Finset.mem_filter] at hI₀_mem
  refine ⟨f I₀, ?_, fun β' hβ' ↦ ?_⟩
  · rw [mem_bssFeasibleSet_iff]
    exact (l0Norm_le_of_eq_zero (hf_spec I₀).1).trans hI₀_mem.2
  · rw [mem_bssFeasibleSet_iff] at hβ'
    let I' : Finset κ := Finset.univ.filter fun i ↦ β' i ≠ 0
    have hI'_mem : I' ∈ ℱ := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [I', l0Norm_def] using hβ'
    have hβ'_supp : ∀ i, i ∉ I' → β' i = 0 := fun i hi ↦ by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    exact (hI₀_min I' hI'_mem).trans ((hf_spec I').2 β' hβ'_supp)

/-- Unconditional existence of an ordinary least-squares minimizer `IsOLSSol X y β` for any
design matrix `X : Matrix ι κ ℝ` and response `y : ι → ℝ`. -/
theorem exists_isOLSSol (X : Matrix ι κ ℝ) (y : ι → ℝ) : ∃ β, IsOLSSol X y β := by
  obtain ⟨β, _, hmin⟩ := exists_isBSSSol X y (Fintype.card κ)
  refine ⟨β, fun β' _ ↦ hmin ?_⟩
  rw [mem_bssFeasibleSet_iff]
  exact l0Norm_le_card β'

end OLSAndBSS

section BSSQuadraticDefs

variable {ι κ : Type*} [Fintype ι]

/-- Hessian matrix $Q = 2 X^{\mathsf{T}} X$ in the box-constrained BSS quadratic reformulation. -/
noncomputable def bssQ (X : Matrix ι κ ℝ) : Matrix κ κ ℝ := (2 : ℝ) • ProbabilityTheory.gramMatrix X

lemma bssQ_def (X : Matrix ι κ ℝ) : bssQ X = (2 : ℝ) • ProbabilityTheory.gramMatrix X := by
  simp [bssQ]

@[simp, grind =]
lemma bssQ_apply (X : Matrix ι κ ℝ) (j l : κ) :
    bssQ X j l = 2 * ProbabilityTheory.gramMatrix X j l := by
  simp [bssQ]

/-- The quadratic-form matrix `bssQ X = 2 • gramMatrix X` is symmetric. -/
theorem bssQ_isSymm (X : Matrix ι κ ℝ) : (bssQ X).IsSymm := by
  rw [bssQ_def, Matrix.IsSymm, Matrix.transpose_smul, ProbabilityTheory.gramMatrix_transpose]

/-- Taking the transpose leaves `bssQ X` unchanged. -/
@[simp, grind =]
theorem bssQ_transpose (X : Matrix ι κ ℝ) : (bssQ X)ᵀ = bssQ X :=
  bssQ_isSymm X

/-- Linear term $q = -2 X^{\mathsf{T}} y$ in the box-constrained BSS quadratic reformulation. -/
noncomputable def bssq (X : Matrix ι κ ℝ) (y : ι → ℝ) : κ → ℝ := (-2 : ℝ) • (Xᵀ *ᵥ y)

lemma bssq_def (X : Matrix ι κ ℝ) (y : ι → ℝ) : bssq X y = (-2 : ℝ) • (Xᵀ *ᵥ y) := by
  simp [bssq]

@[simp, grind =]
lemma bssq_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) :
    bssq X y j = -2 * (Xᵀ *ᵥ y) j := by
  simp [bssq]

end BSSQuadraticDefs

section BSSQuadraticPosSemidef

variable {ι κ : Type*} [Fintype ι] [Finite κ]

/-- For finite `ι` and `κ`, `bssQ X = 2 • gramMatrix X` is positive semidefinite. -/
theorem bssQ_posSemidef (X : Matrix ι κ ℝ) : (bssQ X).PosSemidef :=
  (ProbabilityTheory.gramMatrix_posSemidef X).smul (by norm_num : (0 : ℝ) ≤ 2)

end BSSQuadraticPosSemidef

section BSSCDef

variable {ι : Type*} [Fintype ι]

/-- Constant term $c = y^{\mathsf{T}} y$ in the box-constrained BSS quadratic reformulation. -/
noncomputable def bssc (y : ι → ℝ) : ℝ := y ⬝ᵥ y

lemma bssc_def (y : ι → ℝ) : bssc y = y ⬝ᵥ y := by
  simp [bssc]

@[simp, grind =]
lemma bssc_apply (y : ι → ℝ) : bssc y = y ⬝ᵥ y := by
  simp [bssc]

end BSSCDef

section BssBbssEquivalence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Identity between the BBSS quadratic objective `ccqoObj (bssQ X) (bssq X y) (bssc y) β` and
the residual sum of squares `ProbabilityTheory.olsObjective X y β`. -/
theorem ccqoObj_bss_eq_olsObjective (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    ccqoObj (bssQ X) (bssq X y) (bssc y) β = ProbabilityTheory.olsObjective X y β := by
  rw [ccqoObj_apply, bssQ_def, bssq_def, bssc_def]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, smul_dotProduct, smul_eq_mul]
  rw [ProbabilityTheory.dotProduct_gramMatrix_mulVec]
  have hcross : (Xᵀ *ᵥ y) ⬝ᵥ β = ∑ i : ι, y i * (X *ᵥ β) i := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rfl
  rw [hcross, ProbabilityTheory.olsObjective_def]
  have hy : y ⬝ᵥ y = ∑ i : ι, y i ^ 2 := by
    simp [dotProduct, sq]
  rw [hy]
  have hterm : ∀ i : ι,
      (y i - (X *ᵥ β) i) ^ 2 = (X *ᵥ β) i ^ 2 + (-2 : ℝ) * (y i * (X *ᵥ β) i) + y i ^ 2 :=
    fun i ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Any BSS minimizer `β` belonging to `boxSet lb ub` is also a minimizer of the box-constrained
quadratic reformulation `IsCCQOMin (bssQ X) (bssq X y) (bssc y) lb ub k`. -/
theorem isCCQOMin_of_isBSSSol {X : Matrix ι κ ℝ} {y : ι → ℝ} {lb ub : κ → ℝ} {k : ℕ}
    {β : κ → ℝ} (hβ : IsBSSSol X y k β) (hbox : β ∈ boxSet lb ub) :
    IsCCQOMin (bssQ X) (bssq X y) (bssc y) lb ub k β := by
  refine ⟨⟨hbox, hβ.1⟩, fun β' hβ' ↦ ?_⟩
  change ccqoObj (bssQ X) (bssq X y) (bssc y) β ≤ ccqoObj (bssQ X) (bssq X y) (bssc y) β'
  rw [ccqoObj_bss_eq_olsObjective, ccqoObj_bss_eq_olsObjective]
  exact hβ.2 hβ'.2

/-- If a specific BSS minimizer `β₀` lies in `boxSet lb ub`, then every minimizer `β` of the
box-constrained reformulation `IsCCQOMin (bssQ X) (bssq X y) (bssc y) lb ub k` is a BSS
minimizer. -/
theorem isBSSSol_of_isCCQOMin_of_mem_boxSet {X : Matrix ι κ ℝ} {y : ι → ℝ}
    {lb ub : κ → ℝ} {k : ℕ} {β₀ β : κ → ℝ}
    (hβ₀ : IsBSSSol X y k β₀) (hβ₀_mem : β₀ ∈ boxSet lb ub)
    (hβ : IsCCQOMin (bssQ X) (bssq X y) (bssc y) lb ub k β) :
    IsBSSSol X y k β := by
  refine ⟨hβ.1.2, fun β' hβ' ↦ ?_⟩
  change ProbabilityTheory.olsObjective X y β ≤ ProbabilityTheory.olsObjective X y β'
  have hle : ProbabilityTheory.olsObjective X y β ≤ ProbabilityTheory.olsObjective X y β₀ := by
    rw [← ccqoObj_bss_eq_olsObjective, ← ccqoObj_bss_eq_olsObjective]
    exact hβ.2 ⟨hβ₀_mem, hβ₀.1⟩
  exact hle.trans (hβ₀.2 hβ')

/-- Assuming at least one BSS minimizer lies in `boxSet lb ub`, any minimizer `β` of the
box-constrained reformulation `IsCCQOMin (bssQ X) (bssq X y) (bssc y) lb ub k` is a BSS
minimizer. -/
theorem isBSSSol_of_isCCQOMin {X : Matrix ι κ ℝ} {y : ι → ℝ} {lb ub : κ → ℝ} {k : ℕ}
    (hex : ∃ β₀, IsBSSSol X y k β₀ ∧ β₀ ∈ boxSet lb ub) {β : κ → ℝ}
    (hβ : IsCCQOMin (bssQ X) (bssq X y) (bssc y) lb ub k β) :
    IsBSSSol X y k β := by
  obtain ⟨β₀, hβ₀, hβ₀_mem⟩ := hex
  exact isBSSSol_of_isCCQOMin_of_mem_boxSet hβ₀ hβ₀_mem hβ

/-- Provided some BSS minimizer lies in `boxSet lb ub`, a point `β ∈ boxSet lb ub` solves BSS
if and only if it solves the box-constrained quadratic reformulation `IsCCQOMin`. -/
theorem isBSSSol_iff_isCCQOMin_of_exists_mem_boxSet {X : Matrix ι κ ℝ} {y : ι → ℝ}
    {lb ub : κ → ℝ} {k : ℕ} (hex : ∃ β₀, IsBSSSol X y k β₀ ∧ β₀ ∈ boxSet lb ub)
    {β : κ → ℝ} (hbox : β ∈ boxSet lb ub) :
    IsBSSSol X y k β ↔ IsCCQOMin (bssQ X) (bssq X y) (bssc y) lb ub k β :=
  ⟨fun hβ ↦ isCCQOMin_of_isBSSSol hβ hbox, fun hβ ↦ isBSSSol_of_isCCQOMin hex hβ⟩

/-- Provided some BSS minimizer lies in `boxSet lb ub`, the infimal objective values of the
box-constrained quadratic reformulation and the unconstrained BSS problem coincide. -/
theorem sInf_ccqoObj_bss_eq_sInf_olsObjective_of_exists_mem_boxSet {X : Matrix ι κ ℝ}
    {y : ι → ℝ} {lb ub : κ → ℝ} {k : ℕ}
    (hex : ∃ β₀, IsBSSSol X y k β₀ ∧ β₀ ∈ boxSet lb ub) :
    sInf (ccqoObj (bssQ X) (bssq X y) (bssc y) '' ccqoFeasibleSet lb ub k) =
      sInf (ProbabilityTheory.olsObjective X y '' bssFeasibleSet k) := by
  obtain ⟨β₀, hβ₀, hβ₀_mem⟩ := hex
  have hbdd_ols : BddBelow (ProbabilityTheory.olsObjective X y '' bssFeasibleSet k) :=
    ⟨0, by rintro _ ⟨β, _, rfl⟩; exact ProbabilityTheory.olsObjective_nonneg X y β⟩
  have hbdd_ccqo : BddBelow (ccqoObj (bssQ X) (bssq X y) (bssc y) '' ccqoFeasibleSet lb ub k) :=
    ⟨0, by
      rintro _ ⟨β, _, rfl⟩
      rw [ccqoObj_bss_eq_olsObjective]
      exact ProbabilityTheory.olsObjective_nonneg X y β⟩
  have h1 : sInf (ccqoObj (bssQ X) (bssq X y) (bssc y) '' ccqoFeasibleSet lb ub k) =
      ProbabilityTheory.olsObjective X y β₀ := by
    have hmin := isCCQOMin_of_isBSSSol hβ₀ hβ₀_mem
    refine le_antisymm ?_ ?_
    · rw [← ccqoObj_bss_eq_olsObjective X y β₀]
      exact csInf_le hbdd_ccqo ⟨β₀, hmin.1, rfl⟩
    · refine le_csInf ⟨ccqoObj (bssQ X) (bssq X y) (bssc y) β₀, ⟨β₀, hmin.1, rfl⟩⟩ ?_
      rintro _ ⟨β, hβ, rfl⟩
      rw [← ccqoObj_bss_eq_olsObjective X y β₀]
      exact hmin.2 hβ
  have h2 : sInf (ProbabilityTheory.olsObjective X y '' bssFeasibleSet k) =
      ProbabilityTheory.olsObjective X y β₀ := by
    refine le_antisymm (csInf_le hbdd_ols ⟨β₀, hβ₀.1, rfl⟩) ?_
    refine le_csInf ⟨ProbabilityTheory.olsObjective X y β₀, ⟨β₀, hβ₀.1, rfl⟩⟩ ?_
    rintro _ ⟨β, hβ, rfl⟩
    exact hβ₀.2 hβ
  exact h1.trans h2.symm

end BssBbssEquivalence

section MIOFormulation

variable {κ : Type*} [Fintype κ]

/-- Mixed-integer optimization cardinality constraint $-Mz \le \beta \le Mz$,
$\sum_{i \in \kappa} z_i \le k$, $z \in \{0, 1\}^\kappa$ with big-$M$ bound `M`. -/
def IsMIOCardFeasible (M : ℝ) (k : ℕ) (β : κ → ℝ) (z : κ → ℕ) : Prop :=
  (∀ i, z i = 0 ∨ z i = 1) ∧ (∑ i, z i ≤ k) ∧
    ∀ i, -(M * (z i : ℝ)) ≤ β i ∧ β i ≤ M * (z i : ℝ)

lemma isMIOCardFeasible_def (M : ℝ) (k : ℕ) (β : κ → ℝ) (z : κ → ℕ) :
    IsMIOCardFeasible M k β z ↔
      (∀ i, z i = 0 ∨ z i = 1) ∧ (∑ i, z i ≤ k) ∧
        ∀ i, -(M * (z i : ℝ)) ≤ β i ∧ β i ≤ M * (z i : ℝ) :=
  Iff.rfl

/-- Absolute-value reformulation of the big-$M$ constraint in `IsMIOCardFeasible M k β z`. -/
theorem isMIOCardFeasible_iff (M : ℝ) (k : ℕ) (β : κ → ℝ) (z : κ → ℕ) :
    IsMIOCardFeasible M k β z ↔
      (∀ i, z i = 0 ∨ z i = 1) ∧ (∑ i, z i ≤ k) ∧ ∀ i, |β i| ≤ M * (z i : ℝ) := by
  simp [IsMIOCardFeasible, abs_le]

/-- Under a nonnegative bound `0 ≤ M`, any `(β, z)` satisfying `IsMIOCardFeasible M k β z` obeys
the coordinatewise bound `|β i| ≤ M`. -/
theorem abs_le_of_isMIOCardFeasible {M : ℝ} (hM : 0 ≤ M) {k : ℕ} {β : κ → ℝ} {z : κ → ℕ}
    (hz : IsMIOCardFeasible M k β z) (i : κ) : |β i| ≤ M := by
  have hi := ((isMIOCardFeasible_iff M k β z).mp hz).2.2 i
  rcases hz.1 i with h0 | h1
  · rw [h0] at hi
    simp only [Nat.cast_zero, mul_zero] at hi
    exact hi.trans hM
  · rw [h1] at hi
    simpa using hi

/-- For any `β` bounded coordinatewise by `|β i| ≤ M`, the cardinality bound `l0Norm β ≤ k`
holds if and only if there exists a binary vector `z` satisfying `IsMIOCardFeasible M k β z`. -/
theorem l0Norm_le_iff_exists_isMIOCardFeasible {M : ℝ} (k : ℕ)
    {β : κ → ℝ} (hβ : ∀ i, |β i| ≤ M) :
    l0Norm β ≤ k ↔ ∃ z : κ → ℕ, IsMIOCardFeasible M k β z := by
  classical
  refine ⟨fun hl0 ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · refine ⟨fun i ↦ if β i = 0 then 0 else 1, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
    · dsimp only
      split_ifs <;> simp
    · calc
        (∑ i : κ, if β i = 0 then 0 else 1) =
            (Finset.univ.filter fun i ↦ β i ≠ 0).card := by
          simp [Finset.card_filter]
        _ = l0Norm β := (l0Norm_def β).symm
        _ ≤ k := hl0
    · by_cases hbi : β i = 0
      · simp [hbi]
      · simp [hbi, abs_le.mp (hβ i)]
  · have hle : ∀ i : κ, (if β i ≠ 0 then 1 else 0) ≤ z i := fun i ↦ by
      by_cases hbi : β i = 0
      · simp [hbi]
      · have h1_if : (if β i ≠ 0 then 1 else 0) = 1 := by simp [hbi]
        rw [h1_if]
        rcases hz.1 i with h0 | h1
        · exfalso
          have hbounds := hz.2.2 i
          rw [h0] at hbounds
          simp only [Nat.cast_zero, mul_zero, neg_zero] at hbounds
          exact hbi (le_antisymm hbounds.2 hbounds.1)
        · omega
    calc
      l0Norm β = (Finset.univ.filter fun i ↦ β i ≠ 0).card := l0Norm_def β
      _ = ∑ i : κ, (if β i ≠ 0 then 1 else 0) := by simp [Finset.card_filter]
      _ ≤ ∑ i : κ, z i := Finset.sum_le_sum fun i _ ↦ hle i
      _ ≤ k := hz.2.1

end MIOFormulation

section MIOEquivalence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- For `0 ≤ M`, minimizing `ProbabilityTheory.olsObjective X y` over `k`-sparse vectors in
`[-M, M]^κ` is equivalent to minimizing it over all big-$M$ feasible pairs `(β, z)` satisfying
`IsMIOCardFeasible M k β z`. -/
theorem isBSSSol_box_iff_mio (X : Matrix ι κ ℝ) (y : ι → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (k : ℕ) (β : κ → ℝ) :
    (l0Norm β ≤ k ∧ (∀ i, |β i| ≤ M) ∧
      ∀ β', l0Norm β' ≤ k → (∀ i, |β' i| ≤ M) →
        ProbabilityTheory.olsObjective X y β ≤ ProbabilityTheory.olsObjective X y β') ↔
      ∃ z : κ → ℕ, IsMIOCardFeasible M k β z ∧
        ∀ β' z', IsMIOCardFeasible M k β' z' →
          ProbabilityTheory.olsObjective X y β ≤ ProbabilityTheory.olsObjective X y β' := by
  refine ⟨fun ⟨hl0, hβ, hmin⟩ ↦ ?_, fun ⟨z, hz, hmin⟩ ↦ ?_⟩
  · obtain ⟨z, hz⟩ := (l0Norm_le_iff_exists_isMIOCardFeasible k hβ).mp hl0
    refine ⟨z, hz, fun β' z' hz' ↦ ?_⟩
    have hβ' : ∀ i, |β' i| ≤ M := abs_le_of_isMIOCardFeasible hM hz'
    have hl0' : l0Norm β' ≤ k :=
      (l0Norm_le_iff_exists_isMIOCardFeasible k hβ').mpr ⟨z', hz'⟩
    exact hmin β' hl0' hβ'
  · have hβ : ∀ i, |β i| ≤ M := abs_le_of_isMIOCardFeasible hM hz
    have hl0 : l0Norm β ≤ k :=
      (l0Norm_le_iff_exists_isMIOCardFeasible k hβ).mpr ⟨z, hz⟩
    refine ⟨hl0, hβ, fun β' hl0' hβ' ↦ ?_⟩
    obtain ⟨z', hz'⟩ := (l0Norm_le_iff_exists_isMIOCardFeasible k hβ').mp hl0'
    exact hmin β' z' hz'

end MIOEquivalence

/-! ### Support-Restricted Boxes and Submatrix Lower Bounds -/

section SubBoxDefs

variable {κ : Type*}

/-- Support-restricted coordinate box $\{x \in B : \forall i \notin I,\, x_i = 0\}$ corresponding
to a working box whose coordinates outside `I` are fixed to `[0, 0]`. -/
def subBoxSet (lb ub : κ → ℝ) (I : Finset κ) : Set (κ → ℝ) :=
  {x | x ∈ boxSet lb ub ∧ ∀ i, i ∉ I → x i = 0}

lemma subBoxSet_def (lb ub : κ → ℝ) (I : Finset κ) :
    subBoxSet lb ub I = {x | x ∈ boxSet lb ub ∧ ∀ i, i ∉ I → x i = 0} := by
  simp [subBoxSet]

@[simp, grind =]
lemma mem_subBoxSet_iff (lb ub : κ → ℝ) (I : Finset κ) (x : κ → ℝ) :
    x ∈ subBoxSet lb ub I ↔ x ∈ boxSet lb ub ∧ ∀ i, i ∉ I → x i = 0 :=
  Iff.rfl

/-- Every support-restricted coordinate box `subBoxSet lb ub I` is closed in `κ → ℝ`. -/
theorem isClosed_subBoxSet (lb ub : κ → ℝ) (I : Finset κ) :
    IsClosed (subBoxSet lb ub I) := by
  have heq : subBoxSet lb ub I =
      boxSet lb ub ∩ ⋂ i : {i : κ // i ∉ I}, {x : κ → ℝ | x i.1 = 0} := by
    ext x
    simp
  rw [heq]
  exact (isClosed_boxSet lb ub).inter
    (isClosed_iInter fun i ↦ isClosed_eq (continuous_apply i.1) continuous_const)

/-- Every support-restricted coordinate box `subBoxSet lb ub I` is compact in `κ → ℝ`. -/
theorem isCompact_subBoxSet (lb ub : κ → ℝ) (I : Finset κ) :
    IsCompact (subBoxSet lb ub I) :=
  (isCompact_boxSet lb ub).of_isClosed_subset (isClosed_subBoxSet lb ub I)
    fun _ hx ↦ hx.1

/-- If `lb i ≤ 0 ≤ ub i` for every `i`, then `0 : κ → ℝ` belongs to `subBoxSet lb ub I`. -/
theorem zero_mem_subBoxSet {lb ub : κ → ℝ} (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (I : Finset κ) :
    (0 : κ → ℝ) ∈ subBoxSet lb ub I :=
  ⟨(zero_mem_boxSet_iff lb ub).mpr h0, fun _ _ ↦ rfl⟩

/-- If `lb i ≤ 0 ≤ ub i` for every `i`, then `subBoxSet lb ub I` is nonempty. -/
theorem nonempty_subBoxSet_of_zero_mem {lb ub : κ → ℝ} (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i)
    (I : Finset κ) : (subBoxSet lb ub I).Nonempty :=
  ⟨0, zero_mem_subBoxSet h0 I⟩

/-- Support-restricted boxes `subBoxSet lb ub I` are monotone with respect to inclusion
`I ⊆ J`. -/
theorem subBoxSet_mono (lb ub : κ → ℝ) {I J : Finset κ} (hIJ : I ⊆ J) :
    subBoxSet lb ub I ⊆ subBoxSet lb ub J :=
  fun _ hx ↦ ⟨hx.1, fun i hi ↦ hx.2 i fun hiI ↦ hi (hIJ hiI)⟩

end SubBoxDefs

section SubBoxFintype

variable {κ : Type*} [Fintype κ]

/-- Whenever `I.card ≤ k`, every point in `subBoxSet lb ub I` is `k`-sparse and hence belongs to
`ccqoFeasibleSet lb ub k`. -/
theorem subBoxSet_subset_ccqoFeasibleSet (lb ub : κ → ℝ) {I : Finset κ} {k : ℕ}
    (hI : I.card ≤ k) :
    subBoxSet lb ub I ⊆ ccqoFeasibleSet lb ub k :=
  fun _ hx ↦ ⟨hx.1, (l0Norm_le_of_eq_zero hx.2).trans hI⟩

/-- Restricting support to `Finset.univ` recovers the full coordinate box `boxSet lb ub`. -/
@[simp]
theorem subBoxSet_univ (lb ub : κ → ℝ) :
    subBoxSet lb ub Finset.univ = boxSet lb ub := by
  ext x
  simp

/-- Tight lower bound $lb\, f(V) = \min_{x \in V} f(x)$ over the support-restricted box
`subBoxSet lb ub I`. -/
noncomputable def subsetBoxMin (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (I : Finset κ) : ℝ :=
  sInf (ccqoObj Q q c '' subBoxSet lb ub I)

lemma subsetBoxMin_def (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (I : Finset κ) :
    subsetBoxMin Q q c lb ub I = sInf (ccqoObj Q q c '' subBoxSet lb ub I) := by
  simp [subsetBoxMin]

/-- Whenever `subBoxSet lb ub I` is nonempty, `ccqoObj Q q c` attains a minimum on it. -/
theorem exists_isMinOn_subBoxSet (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} {I : Finset κ} (hne : (subBoxSet lb ub I).Nonempty) :
    ∃ x ∈ subBoxSet lb ub I, IsMinOn (ccqoObj Q q c) (subBoxSet lb ub I) x :=
  (isCompact_subBoxSet lb ub I).exists_isMinOn hne (continuous_ccqoObj Q q c).continuousOn

/-- The lower bound `subsetBoxMin Q q c lb ub I` is at most `ccqoObj Q q c x` for every point
`x ∈ subBoxSet lb ub I`. -/
theorem subsetBoxMin_le_of_mem (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} {I : Finset κ} {x : κ → ℝ} (hx : x ∈ subBoxSet lb ub I) :
    subsetBoxMin Q q c lb ub I ≤ ccqoObj Q q c x := by
  rw [subsetBoxMin_def]
  have hbdd : BddBelow (ccqoObj Q q c '' subBoxSet lb ub I) :=
    (isCompact_subBoxSet lb ub I).bddBelow_image (continuous_ccqoObj Q q c).continuousOn
  exact csInf_le hbdd ⟨x, hx, rfl⟩

/-- If `x ∈ subBoxSet lb ub I` minimizes `ccqoObj Q q c` on `subBoxSet lb ub I`, then
`subsetBoxMin Q q c lb ub I` equals `ccqoObj Q q c x`. -/
theorem subsetBoxMin_eq_of_isMinOn (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} {I : Finset κ} {x : κ → ℝ} (hx : x ∈ subBoxSet lb ub I)
    (hmin : IsMinOn (ccqoObj Q q c) (subBoxSet lb ub I) x) :
    subsetBoxMin Q q c lb ub I = ccqoObj Q q c x := by
  refine le_antisymm (subsetBoxMin_le_of_mem Q q c hx) ?_
  rw [subsetBoxMin_def]
  refine le_csInf ⟨ccqoObj Q q c x, ⟨x, hx, rfl⟩⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hmin hy

/-- The box lower bound `subsetBoxMin Q q c lb ub` is antitone under `I ⊆ J` whenever
`subBoxSet lb ub I` is nonempty. -/
theorem subsetBoxMin_antitone (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} {I J : Finset κ} (hIJ : I ⊆ J) (hne : (subBoxSet lb ub I).Nonempty) :
    subsetBoxMin Q q c lb ub J ≤ subsetBoxMin Q q c lb ub I := by
  rw [subsetBoxMin_def, subsetBoxMin_def]
  have hbdd : BddBelow (ccqoObj Q q c '' subBoxSet lb ub J) :=
    (isCompact_subBoxSet lb ub J).bddBelow_image (continuous_ccqoObj Q q c).continuousOn
  exact csInf_le_csInf hbdd (hne.image _) (Set.image_mono (subBoxSet_mono lb ub hIJ))

end SubBoxFintype

section ExtendZeroDefs

variable {κ : Type*}

/-- Zero-extension of a subvector `β : I → ℝ` indexed by `I : Finset κ` to `κ → ℝ`. -/
noncomputable def extendZero (I : Finset κ) (β : I → ℝ) (i : κ) : ℝ := by
  classical
  exact if hi : i ∈ I then β ⟨i, hi⟩ else 0

lemma extendZero_def (I : Finset κ) (β : I → ℝ) [DecidablePred (· ∈ I)] :
    extendZero I β = fun i ↦ if hi : i ∈ I then β ⟨i, hi⟩ else 0 := by
  ext i
  by_cases hi : i ∈ I
  · simp [extendZero, hi]
  · simp [extendZero, hi]

@[simp, grind =]
lemma extendZero_apply_of_mem {I : Finset κ} (β : I → ℝ) {i : κ} (hi : i ∈ I) :
    extendZero I β i = β ⟨i, hi⟩ := by
  classical
  simp [extendZero, hi]

@[simp, grind =]
lemma extendZero_apply_of_notMem {I : Finset κ} (β : I → ℝ) {i : κ} (hi : i ∉ I) :
    extendZero I β i = 0 := by
  classical
  simp [extendZero, hi]

/-- Provided `lb i ≤ 0 ≤ ub i` for every `i`, the zero-extension `extendZero I β` lies in
`subBoxSet lb ub I` if and only if `β` lies in the restricted box over `I`. -/
theorem extendZero_mem_subBoxSet_iff {lb ub : κ → ℝ} (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i)
    (I : Finset κ) (β : I → ℝ) :
    extendZero I β ∈ subBoxSet lb ub I ↔
      β ∈ boxSet (fun i : I ↦ lb i.1) (fun i : I ↦ ub i.1) := by
  simp only [mem_subBoxSet_iff, mem_boxSet_iff]
  refine ⟨fun ⟨hbox, _⟩ ⟨i, hi⟩ ↦ ?_, fun hbox ↦ ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩⟩
  · simpa [hi] using hbox i
  · by_cases hi : i ∈ I
    · simpa [hi] using hbox ⟨i, hi⟩
    · simpa [hi] using h0 i
  · exact extendZero_apply_of_notMem β hi

end ExtendZeroDefs

section SubmatrixLowerBound

variable {κ : Type*} [Fintype κ]

private lemma dotProduct_extendZero (v : κ → ℝ) (I : Finset κ) (β : I → ℝ) :
    v ⬝ᵥ extendZero I β = (fun i : I ↦ v i.1) ⬝ᵥ β := by
  simp only [dotProduct]
  have hsum : (∑ i : κ, v i * extendZero I β i) = ∑ i ∈ I, v i * extendZero I β i := by
    refine (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_).symm
    rw [extendZero_apply_of_notMem β hi, mul_zero]
  rw [hsum, ← Finset.sum_coe_sort I fun i ↦ v i * extendZero I β i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [extendZero_apply_of_mem β i.2]

/-- Evaluating `ccqoObj Q q c` on `extendZero I β` equals evaluating the reduced quadratic
objective on `β : I → ℝ` formed from the principal submatrix `Q.submatrix Subtype.val Subtype.val`
and subvector `fun i : I ↦ q i.1`. -/
theorem ccqoObj_extendZero (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (I : Finset κ) (β : I → ℝ) :
    ccqoObj Q q c (extendZero I β) =
      ccqoObj (Q.submatrix Subtype.val Subtype.val) (fun i : I ↦ q i.1) c β := by
  rw [ccqoObj_apply, ccqoObj_apply, dotProduct_extendZero q I β]
  have hmul : (fun i : I ↦ (Q *ᵥ extendZero I β) i.1) =
      Q.submatrix Subtype.val Subtype.val *ᵥ β := by
    ext i
    exact dotProduct_extendZero (Q i.1) I β
  have hquad : extendZero I β ⬝ᵥ (Q *ᵥ extendZero I β) =
      β ⬝ᵥ (Q.submatrix Subtype.val Subtype.val *ᵥ β) := by
    rw [dotProduct_comm, dotProduct_extendZero, hmul, dotProduct_comm]
  rw [hquad]

/-- Provided `lb i ≤ 0 ≤ ub i` for every `i`, `subsetBoxMin Q q c lb ub I` equals the infimum
of the principal-submatrix quadratic objective over the restricted box indexed by `I`. -/
theorem subsetBoxMin_eq_submatrix_sInf (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (I : Finset κ) :
    subsetBoxMin Q q c lb ub I =
      sInf (ccqoObj (Q.submatrix Subtype.val Subtype.val) (fun i : I ↦ q i.1) c ''
        boxSet (fun i : I ↦ lb i.1) (fun i : I ↦ ub i.1)) := by
  rw [subsetBoxMin_def]
  congr 1
  ext r
  simp only [Set.mem_image]
  refine ⟨fun ⟨x, hx, hrx⟩ ↦ ?_, fun ⟨β, hβ, hrβ⟩ ↦ ?_⟩
  · have hext : extendZero I (fun i : I ↦ x i.1) = x := by
      ext i
      by_cases hi : i ∈ I
      · exact extendZero_apply_of_mem _ hi
      · rw [extendZero_apply_of_notMem _ hi, hx.2 i hi]
    refine ⟨fun i : I ↦ x i.1, ?_, ?_⟩
    · rw [← extendZero_mem_subBoxSet_iff h0 I, hext]
      exact hx
    · rw [← hrx, ← ccqoObj_extendZero Q q c I, hext]
  · refine ⟨extendZero I β, (extendZero_mem_subBoxSet_iff h0 I β).mpr hβ, ?_⟩
    rw [ccqoObj_extendZero, hrβ]

/-- Provided `lb i ≤ 0 ≤ ub i` for every `i`, there exists a minimizer `β : I → ℝ` of the
principal-submatrix quadratic objective over the restricted box on `I` whose objective value
attains `subsetBoxMin Q q c lb ub I`. -/
theorem exists_isMinOn_submatrix_boxSet (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} (h0 : ∀ i, lb i ≤ 0 ∧ 0 ≤ ub i) (I : Finset κ) :
    ∃ β ∈ boxSet (fun i : I ↦ lb i.1) (fun i : I ↦ ub i.1),
      IsMinOn (ccqoObj (Q.submatrix Subtype.val Subtype.val) (fun i : I ↦ q i.1) c)
        (boxSet (fun i : I ↦ lb i.1) (fun i : I ↦ ub i.1)) β ∧
        subsetBoxMin Q q c lb ub I =
          ccqoObj (Q.submatrix Subtype.val Subtype.val) (fun i : I ↦ q i.1) c β := by
  let QI : Matrix I I ℝ := Q.submatrix Subtype.val Subtype.val
  let qI : I → ℝ := fun i ↦ q i.1
  let lbI : I → ℝ := fun i ↦ lb i.1
  let ubI : I → ℝ := fun i ↦ ub i.1
  have hneI : (boxSet lbI ubI).Nonempty := (nonempty_boxSet_iff lbI ubI).mpr fun i ↦
    (h0 i.1).1.trans (h0 i.1).2
  obtain ⟨β, hβ, hmin⟩ :=
    (isCompact_boxSet lbI ubI).exists_isMinOn hneI (continuous_ccqoObj QI qI c).continuousOn
  refine ⟨β, hβ, hmin, ?_⟩
  rw [subsetBoxMin_eq_submatrix_sInf Q q c h0 I]
  have hbdd : BddBelow (ccqoObj QI qI c '' boxSet lbI ubI) :=
    (isCompact_boxSet lbI ubI).bddBelow_image (continuous_ccqoObj QI qI c).continuousOn
  refine le_antisymm (csInf_le hbdd ⟨β, hβ, rfl⟩) ?_
  refine le_csInf ⟨ccqoObj QI qI c β, ⟨β, hβ, rfl⟩⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact hmin hγ

end SubmatrixLowerBound

end Papers.arxiv_2504_04043
