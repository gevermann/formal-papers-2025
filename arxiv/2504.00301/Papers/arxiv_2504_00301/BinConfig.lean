module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Configurations and Tail Sums for the Liquid Bin Model

This module formalizes the configuration spaces and tail liquid sums of the continuous-time
deterministic liquid bin model on $\mathbb{Z}$ (`arXiv:2504.00301`), under standard Lean axioms:

1. **Finite-front and admissible bin configurations**: `IsFiniteFrontBinConfig`,
   `FiniteFrontBinConfig` ($\mathcal{A}'$), `IsAdmissibleBinConfig`, `BinConfig` ($\mathcal{A}$),
   `tsum_ofReal_eq_top_iff_not_summable`, `BinConfig.front`, and the unit bin indicator `binUnit`.
2. **Tail liquid sums**: `tailSum` ($(\Sigma x)_m = \sum_{k \ge m} x_k$), finite interval-sum
   reduction `tailSum_eq_sum_Icc`, one-bin recurrence `tailSum_eq_add_succ`, linearity on
   finite-front sequences, strict antitonicity up to $f(x) + 1$, and divergence
   `BinConfig.tendsto_tailSum_atBot_atTop` as $m \to -\infty$.

## Main declarations

- `Papers.arxiv_2504_00301.IsFiniteFrontBinConfig`,
  `Papers.arxiv_2504_00301.FiniteFrontBinConfig`
- `Papers.arxiv_2504_00301.IsAdmissibleBinConfig`, `Papers.arxiv_2504_00301.BinConfig`,
  `Papers.arxiv_2504_00301.tsum_ofReal_eq_top_iff_not_summable`,
  `Papers.arxiv_2504_00301.BinConfig.front`
- `Papers.arxiv_2504_00301.binUnit`, `Papers.arxiv_2504_00301.tailSum`,
  `Papers.arxiv_2504_00301.BinConfig.strictAntiOn_tailSum`,
  `Papers.arxiv_2504_00301.BinConfig.tendsto_tailSum_atBot_atTop`

## Source correspondence

- `main.tex`:
  - `\label{subsec:defLBM}` (lines 310–325): `IsFiniteFrontBinConfig`, `FiniteFrontBinConfig`,
    `IsAdmissibleBinConfig`, `BinConfig`, `BinConfig.front`, `binUnit`, `tailSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00301

open Filter Function Set
open scoped ENNReal NNReal Topology

/-! ### Finite-front and admissible bin configurations -/

section BinConfigs

/-- A bin configuration $x : \mathbb{Z} \to \mathbb{R}$ has a finite front ($\mathcal{A}'$) if all
bin amounts are nonnegative and vanish to the right of some integer index $f$. -/
def IsFiniteFrontBinConfig (x : ℤ → ℝ) : Prop :=
  (∀ k : ℤ, 0 ≤ x k) ∧ ∃ f : ℤ, ∀ k : ℤ, f < k → x k = 0

/-- Definitional formula for `IsFiniteFrontBinConfig`. -/
theorem isFiniteFrontBinConfig_def (x : ℤ → ℝ) :
    IsFiniteFrontBinConfig x = ((∀ k : ℤ, 0 ≤ x k) ∧ ∃ f : ℤ, ∀ k : ℤ, f < k → x k = 0) := by rfl

@[simp, grind =]
theorem isFiniteFrontBinConfig_iff {x : ℤ → ℝ} :
    IsFiniteFrontBinConfig x ↔ (∀ k : ℤ, 0 ≤ x k) ∧ ∃ f : ℤ, ∀ k : ℤ, f < k → x k = 0 := by rfl

/-- Subtype carrier $\mathcal{A}'$ of nonnegative bin configurations with a finite front. -/
abbrev FiniteFrontBinConfig : Type := {x : ℤ → ℝ // IsFiniteFrontBinConfig x}

@[ext]
theorem FiniteFrontBinConfig.ext {x y : FiniteFrontBinConfig} (h : ∀ k : ℤ, x.val k = y.val k) :
    x = y := Subtype.ext (funext h)

/-- Every bin of a finite-front configuration contains a nonnegative amount of liquid. -/
theorem FiniteFrontBinConfig.nonneg (x : FiniteFrontBinConfig) (k : ℤ) : 0 ≤ x.val k :=
  x.property.1 k

/-- An admissible bin configuration $x \in \mathcal{A}$ is a nonnegative sequence on $\mathbb{Z}$
with infinite total liquid ($\neg\mathrm{Summable}\,x$) and a front $f \in \mathbb{Z}$ such that
$x_k > 0 \iff k \le f$. -/
def IsAdmissibleBinConfig (x : ℤ → ℝ) : Prop :=
  (∀ k : ℤ, 0 ≤ x k) ∧ ¬ Summable x ∧ ∃ f : ℤ, ∀ k : ℤ, 0 < x k ↔ k ≤ f

/-- Definitional formula for `IsAdmissibleBinConfig`. -/
theorem isAdmissibleBinConfig_def (x : ℤ → ℝ) :
    IsAdmissibleBinConfig x =
      ((∀ k : ℤ, 0 ≤ x k) ∧ ¬ Summable x ∧ ∃ f : ℤ, ∀ k : ℤ, 0 < x k ↔ k ≤ f) := by rfl

@[simp, grind =]
theorem isAdmissibleBinConfig_iff {x : ℤ → ℝ} :
    IsAdmissibleBinConfig x ↔
      (∀ k : ℤ, 0 ≤ x k) ∧ ¬ Summable x ∧ ∃ f : ℤ, ∀ k : ℤ, 0 < x k ↔ k ≤ f := by rfl

/-- Extended-real infinite-liquid characterization $\sum_{k \in \mathbb{Z}} x_k = +\infty \iff
\neg\mathrm{Summable}\,x$ for nonnegative sequences. -/
theorem tsum_ofReal_eq_top_iff_not_summable {x : ℤ → ℝ} (hx : ∀ k : ℤ, 0 ≤ x k) :
    (∑' k : ℤ, ENNReal.ofReal (x k)) = ⊤ ↔ ¬ Summable x := by
  lift x to ℤ → ℝ≥0 using hx
  simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.tsum_coe_eq_top_iff_not_summable_coe (f := x)

/-- Every admissible bin configuration has a finite front. -/
theorem IsAdmissibleBinConfig.isFiniteFrontBinConfig {x : ℤ → ℝ} (hx : IsAdmissibleBinConfig x) :
    IsFiniteFrontBinConfig x := by
  rcases hx with ⟨hnn, _, f, hf⟩
  exact ⟨hnn, f, fun k hk ↦ le_antisymm (not_lt.mp (mt (hf k).mp (not_le.mpr hk))) (hnn k)⟩

/-- Subtype carrier $\mathcal{A}$ of admissible configurations of the liquid bin model. -/
abbrev BinConfig : Type := {x : ℤ → ℝ // IsAdmissibleBinConfig x}

@[ext]
theorem BinConfig.ext {x y : BinConfig} (h : ∀ k : ℤ, x.val k = y.val k) : x = y :=
  Subtype.ext (funext h)

/-- Nonnegativity of liquid in bin $k$ for $x \in \mathcal{A}$. -/
theorem BinConfig.nonneg (x : BinConfig) (k : ℤ) : 0 ≤ x.val k := x.property.1 k

/-- Non-summability of $x \in \mathcal{A}$ over $\mathbb{Z}$. -/
theorem BinConfig.not_summable (x : BinConfig) : ¬ Summable x.val := x.property.2.1

@[simp]
theorem BinConfig.tsum_ofReal_eq_top (x : BinConfig) :
    (∑' k : ℤ, ENNReal.ofReal (x.val k)) = ⊤ :=
  (tsum_ofReal_eq_top_iff_not_summable x.nonneg).mpr x.not_summable

/-- Inclusion of admissible bin configurations $\mathcal{A}$ into $\mathcal{A}'$. -/
def BinConfig.toFiniteFront (x : BinConfig) : FiniteFrontBinConfig :=
  ⟨x.val, x.property.isFiniteFrontBinConfig⟩

@[simp, grind =]
theorem BinConfig.toFiniteFront_val (x : BinConfig) : x.toFiniteFront.val = x.val := by rfl

/-- Coercion from admissible bin configurations $\mathcal{A}$ to $\mathcal{A}'$. -/
instance instCoeBinConfigFiniteFront : Coe BinConfig FiniteFrontBinConfig :=
  ⟨BinConfig.toFiniteFront⟩

/-- The front $f(x) = \max\{k \in \mathbb{Z} \mid x_k > 0\}$ of $x \in \mathcal{A}$. -/
noncomputable def BinConfig.front (x : BinConfig) : ℤ := sSup {k : ℤ | 0 < x.val k}

/-- Definitional formula for `BinConfig.front`. -/
theorem BinConfig.front_def (x : BinConfig) : x.front = sSup {k : ℤ | 0 < x.val k} := by rfl

/-- Uniqueness of the front witness $f(x)$ of an admissible bin configuration. -/
theorem BinConfig.front_eq_of_forall {x : BinConfig} {f : ℤ}
    (hf : ∀ k : ℤ, 0 < x.val k ↔ k ≤ f) : x.front = f := by
  rw [front_def, show {k : ℤ | 0 < x.val k} = Iic f from Set.ext hf, csSup_Iic]

@[simp, grind =]
theorem BinConfig.pos_iff_le_front (x : BinConfig) (k : ℤ) : 0 < x.val k ↔ k ≤ x.front := by
  obtain ⟨f, hf⟩ := x.property.2.2; rw [x.front_eq_of_forall hf, hf]

@[simp, grind =]
theorem BinConfig.eq_zero_iff_front_lt (x : BinConfig) (k : ℤ) : x.val k = 0 ↔ x.front < k := by
  rw [← not_le, ← x.pos_iff_le_front]
  exact ⟨fun h0 ↦ by simp [h0], fun hnp ↦ le_antisymm (not_lt.mp hnp) (x.nonneg k)⟩

/-- Strict positivity $0 < x_{f(x)}$ at the front bin. -/
theorem BinConfig.front_pos (x : BinConfig) : 0 < x.val x.front :=
  (x.pos_iff_le_front x.front).mpr le_rfl

/-- All bins strictly to the right of $f(x)$ are empty. -/
theorem BinConfig.eq_zero_of_front_lt (x : BinConfig) {k : ℤ} (hk : x.front < k) : x.val k = 0 :=
  (x.eq_zero_iff_front_lt k).mpr hk

/-- Unit indicator configuration $e(j) : \mathbb{Z} \to \mathbb{R}$ placing one unit of liquid in
bin $j$ and zero elsewhere. -/
def binUnit (j : ℤ) : ℤ → ℝ := fun k ↦ if k = j then 1 else 0

/-- Definitional formula for `binUnit`. -/
theorem binUnit_def (j : ℤ) : binUnit j = fun k ↦ if k = j then 1 else 0 := by rfl

@[simp, grind =]
theorem binUnit_apply (j k : ℤ) : binUnit j k = if k = j then 1 else 0 := by rfl

/-- `binUnit j` is nonnegative at every bin. -/
theorem binUnit_nonneg (j k : ℤ) : 0 ≤ binUnit j k := by rw [binUnit_apply]; split_ifs <;> norm_num

/-- `binUnit j` vanishes strictly above $j$. -/
theorem binUnit_eq_zero_of_lt {j k : ℤ} (hjk : j < k) : binUnit j k = 0 := by
  rw [binUnit_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hjk.ne']

/-- `binUnit j` is summable over $\mathbb{Z}$. -/
theorem summable_binUnit (j : ℤ) : Summable (binUnit j) :=
  summable_of_ne_finset_zero (s := {j}) fun k hk ↦ by
    rw [binUnit_apply, ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mpr h) hk]

/-- Every unit indicator $e(j)$ belongs to $\mathcal{A}'$. -/
theorem isFiniteFrontBinConfig_binUnit (j : ℤ) : IsFiniteFrontBinConfig (binUnit j) :=
  ⟨binUnit_nonneg j, j, fun _ hk ↦ binUnit_eq_zero_of_lt hk⟩

/-- No unit indicator $e(j)$ belongs to $\mathcal{A}$. -/
theorem not_isAdmissibleBinConfig_binUnit (j : ℤ) : ¬ IsAdmissibleBinConfig (binUnit j) :=
  fun h ↦ h.2.1 (summable_binUnit j)

/-! ### Tail liquid sum -/

/-- Tail liquid sum $(\Sigma x)_m = \sum_{k \ge m} x_k$ in bin $m$ and all bins to its right. -/
noncomputable def tailSum (x : ℤ → ℝ) (m : ℤ) : ℝ := ∑' k : {k : ℤ // m ≤ k}, x k

/-- Definitional formula for `tailSum`. -/
theorem tailSum_def (x : ℤ → ℝ) (m : ℤ) : tailSum x m = ∑' k : {k : ℤ // m ≤ k}, x k := by rfl

private lemma eq_zero_of_not_mem_tailSubtype {x : ℤ → ℝ} {f m : ℤ}
    (hf : ∀ k : ℤ, f < k → x k = 0) {u : {k : ℤ // m ≤ k}}
    (hu : u ∉ (Finset.Icc m f).subtype (fun k : ℤ ↦ m ≤ k)) : x u.1 = 0 := by
  rw [Finset.mem_subtype, Finset.mem_Icc] at hu
  exact hf u.1 (lt_of_not_ge fun hle ↦ hu ⟨u.2, hle⟩)

/-- Finite support of `{k : ℤ // m ≤ k} ↦ x k` whenever $x$ vanishes above $f$. -/
theorem finite_support_tail_of_eq_zero {x : ℤ → ℝ} {f : ℤ} (hf : ∀ k : ℤ, f < k → x k = 0)
    (m : ℤ) : (Function.support fun k : {k : ℤ // m ≤ k} ↦ x k).Finite :=
  ((Finset.Icc m f).subtype (fun k : ℤ ↦ m ≤ k)).finite_toSet.subset fun _ hu ↦ by
    by_contra hns; exact hu (eq_zero_of_not_mem_tailSubtype hf (Finset.mem_coe.not.mp hns))

/-- Summability of `{k : ℤ // m ≤ k} ↦ x k` whenever $x$ vanishes above $f$. -/
theorem summable_tail_of_eq_zero {x : ℤ → ℝ} {f : ℤ} (hf : ∀ k : ℤ, f < k → x k = 0) (m : ℤ) :
    Summable (fun k : {k : ℤ // m ≤ k} ↦ x k) :=
  summable_of_ne_finset_zero (s := (Finset.Icc m f).subtype (fun k : ℤ ↦ m ≤ k)) fun _ hu ↦
    eq_zero_of_not_mem_tailSubtype hf hu

/-- Finite interval-sum formula `tailSum x m = ∑ k ∈ Finset.Icc m f, x k` when $x$ vanishes
above $f$. -/
theorem tailSum_eq_sum_Icc {x : ℤ → ℝ} {f : ℤ} (hf : ∀ k : ℤ, f < k → x k = 0) (m : ℤ) :
    tailSum x m = ∑ k ∈ Finset.Icc m f, x k := by
  rw [tailSum_def, tsum_eq_sum (s := (Finset.Icc m f).subtype (fun k : ℤ ↦ m ≤ k))
    (fun _ hu ↦ eq_zero_of_not_mem_tailSubtype hf hu)]
  exact Finset.sum_bij (fun u _ ↦ u.1) (fun _ hu ↦ Finset.mem_subtype.mp hu)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_Icc.mp hk).1⟩, Finset.mem_subtype.mpr hk, rfl⟩) (fun _ _ ↦ rfl)

/-- Vanishing of `tailSum` strictly to the right of any front bound $f$. -/
theorem tailSum_eq_zero_of_lt {x : ℤ → ℝ} {f m : ℤ} (hf : ∀ k : ℤ, f < k → x k = 0)
    (hfm : f < m) : tailSum x m = 0 := by
  rw [tailSum_eq_sum_Icc hf m, Finset.Icc_eq_empty (not_le.mpr hfm), Finset.sum_empty]

/-- One-bin recurrence `tailSum x m = x m + tailSum x (m + 1)` under a finite front. -/
theorem tailSum_eq_add_succ {x : ℤ → ℝ} {f : ℤ} (hf : ∀ k : ℤ, f < k → x k = 0) (m : ℤ) :
    tailSum x m = x m + tailSum x (m + 1) := by
  have hf' : ∀ k : ℤ, max f m < k → x k = 0 := fun k hk ↦ hf k ((le_max_left f m).trans_lt hk)
  rw [tailSum_eq_sum_Icc hf' m, tailSum_eq_sum_Icc hf' (m + 1)]
  have hset : Finset.Icc m (max f m) = insert m (Finset.Icc (m + 1) (max f m)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hset, Finset.sum_insert (by simp)]

/-- Additivity of `tailSum` on finite-front configurations. -/
theorem tailSum_add {x y : ℤ → ℝ} (hx : ∃ f : ℤ, ∀ k : ℤ, f < k → x k = 0)
    (hy : ∃ f : ℤ, ∀ k : ℤ, f < k → y k = 0) (m : ℤ) :
    tailSum (fun k ↦ x k + y k) m = tailSum x m + tailSum y m := by
  rcases hx with ⟨f₁, hf₁⟩; rcases hy with ⟨f₂, hf₂⟩
  have hx' : ∀ k : ℤ, max f₁ f₂ < k → x k = 0 := fun k hk ↦ hf₁ k ((le_max_left _ _).trans_lt hk)
  have hy' : ∀ k : ℤ, max f₁ f₂ < k → y k = 0 := fun k hk ↦ hf₂ k ((le_max_right _ _).trans_lt hk)
  have hxy : ∀ k : ℤ, max f₁ f₂ < k → x k + y k = 0 := fun k hk ↦ by simp [hx' k hk, hy' k hk]
  rw [tailSum_eq_sum_Icc hxy m, tailSum_eq_sum_Icc hx' m, tailSum_eq_sum_Icc hy' m,
    Finset.sum_add_distrib]

/-- Scalar-multiplication linearity of `tailSum` on finite-front configurations. -/
theorem tailSum_const_mul {x : ℤ → ℝ} (hx : ∃ f : ℤ, ∀ k : ℤ, f < k → x k = 0) (c : ℝ) (m : ℤ) :
    tailSum (fun k ↦ c * x k) m = c * tailSum x m := by
  rcases hx with ⟨f, hf⟩
  have hcx : ∀ k : ℤ, f < k → c * x k = 0 := fun k hk ↦ by simp [hf k hk]
  rw [tailSum_eq_sum_Icc hcx m, tailSum_eq_sum_Icc hf m, Finset.mul_sum]

@[simp, grind =]
theorem tailSum_binUnit (j k : ℤ) : tailSum (binUnit j) k = if k ≤ j then 1 else 0 := by
  have hf : ∀ m : ℤ, max j k < m → binUnit j m = 0 :=
    fun m hm ↦ binUnit_eq_zero_of_lt ((le_max_left j k).trans_lt hm)
  rw [tailSum_eq_sum_Icc hf k]
  split_ifs with hkj
  · have hj : j ∈ Finset.Icc k (max j k) := Finset.mem_Icc.mpr ⟨hkj, le_max_left j k⟩
    rw [Finset.sum_eq_single j (fun m _ hmj ↦ by simp [hmj]) (fun hnot ↦ absurd hj hnot)]
    simp
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hjm : m ≠ j := by have := (Finset.mem_Icc.mp hm).1; omega
    simp [binUnit_apply, hjm]

/-- Nonnegativity of `tailSum` on $\mathcal{A}'$. -/
theorem IsFiniteFrontBinConfig.tailSum_nonneg {x : ℤ → ℝ} (hx : IsFiniteFrontBinConfig x)
    (m : ℤ) : 0 ≤ tailSum x m := by
  rcases hx with ⟨hnn, f, hf⟩
  rw [tailSum_eq_sum_Icc hf m]; exact Finset.sum_nonneg fun k _ ↦ hnn k

/-- Antitonicity of `tailSum` on $\mathcal{A}'$. -/
theorem IsFiniteFrontBinConfig.tailSum_antitone {x : ℤ → ℝ} (hx : IsFiniteFrontBinConfig x) :
    Antitone (tailSum x) := by
  rcases hx with ⟨hnn, f, hf⟩
  intro m₁ m₂ hm
  rw [tailSum_eq_sum_Icc hf m₁, tailSum_eq_sum_Icc hf m₂]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hk ↦ Finset.mem_Icc.mpr ⟨hm.trans (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩)
    (fun k _ _ ↦ hnn k)

/-- Nonnegativity of `tailSum` for $x \in \mathcal{A}$. -/
theorem BinConfig.tailSum_nonneg (x : BinConfig) (m : ℤ) : 0 ≤ tailSum x.val m :=
  x.property.isFiniteFrontBinConfig.tailSum_nonneg m

/-- Antitonicity of `tailSum` for $x \in \mathcal{A}$. -/
theorem BinConfig.tailSum_antitone (x : BinConfig) : Antitone (tailSum x.val) :=
  x.property.isFiniteFrontBinConfig.tailSum_antitone

/-- Interval-sum formula `tailSum x.val m = ∑ k ∈ Icc m x.front, x.val k` for
$x \in \mathcal{A}$. -/
theorem BinConfig.tailSum_eq_sum_Icc (x : BinConfig) (m : ℤ) :
    tailSum x.val m = ∑ k ∈ Finset.Icc m x.front, x.val k :=
  Papers.arxiv_2504_00301.tailSum_eq_sum_Icc (fun _ hk ↦ x.eq_zero_of_front_lt hk) m

/-- One-bin recurrence `tailSum x.val m = x.val m + tailSum x.val (m + 1)` for
$x \in \mathcal{A}$. -/
theorem BinConfig.tailSum_eq_add_succ (x : BinConfig) (m : ℤ) :
    tailSum x.val m = x.val m + tailSum x.val (m + 1) :=
  Papers.arxiv_2504_00301.tailSum_eq_add_succ (fun _ hk ↦ x.eq_zero_of_front_lt hk) m

/-- `tailSum x.val m` vanishes for all $m > f(x)$. -/
theorem BinConfig.tailSum_eq_zero_of_front_lt (x : BinConfig) {m : ℤ} (hm : x.front < m) :
    tailSum x.val m = 0 :=
  tailSum_eq_zero_of_lt (fun _ hk ↦ x.eq_zero_of_front_lt hk) hm

@[simp, grind =]
theorem BinConfig.tailSum_pos_iff_le_front (x : BinConfig) (m : ℤ) :
    0 < tailSum x.val m ↔ m ≤ x.front := by
  refine ⟨fun hpos ↦ ?_, fun hm ↦ ?_⟩
  · by_contra hm; exact hpos.ne' (x.tailSum_eq_zero_of_front_lt (not_le.mp hm))
  · rw [x.tailSum_eq_add_succ m]
    linarith [x.tailSum_nonneg (m + 1), (x.pos_iff_le_front m).mpr hm]

@[simp, grind =]
theorem BinConfig.tailSum_eq_zero_iff_front_lt (x : BinConfig) (m : ℤ) :
    tailSum x.val m = 0 ↔ x.front < m := by
  rw [← not_le, ← x.tailSum_pos_iff_le_front]
  exact ⟨fun h0 ↦ by simp [h0], fun hnp ↦ le_antisymm (not_lt.mp hnp) (x.tailSum_nonneg m)⟩

/-- Strict decrease `tailSum x.val (m + 1) < tailSum x.val m` for $m \le f(x)$. -/
theorem BinConfig.tailSum_succ_lt (x : BinConfig) {m : ℤ} (hm : m ≤ x.front) :
    tailSum x.val (m + 1) < tailSum x.val m := by
  rw [x.tailSum_eq_add_succ m]; linarith [(x.pos_iff_le_front m).mpr hm]

/-- Strict decrease of `tailSum x.val` on $(-\infty, f(x) + 1]$. -/
theorem BinConfig.strictAntiOn_tailSum (x : BinConfig) :
    StrictAntiOn (tailSum x.val) (Iic (x.front + 1)) := fun m₁ hm₁ m₂ hm₂ hlt ↦ by
  have hm₁_le : m₁ ≤ x.front := by rw [mem_Iic] at hm₁ hm₂; omega
  exact (x.tailSum_antitone (Int.add_one_le_iff.mpr hlt)).trans_lt (x.tailSum_succ_lt hm₁_le)

/-- Divergence `tailSum x.val m → +∞` as $m \to -\infty$ for $x \in \mathcal{A}$. -/
theorem BinConfig.tendsto_tailSum_atBot_atTop (x : BinConfig) :
    Tendsto (tailSum x.val) atBot atTop := by
  rw [tendsto_atTop]; intro b
  have hex : ∃ m₀ : ℤ, b ≤ tailSum x.val m₀ := by
    by_contra! hlt
    refine x.not_summable (summable_of_sum_le x.nonneg (c := max b 0) fun u ↦ ?_)
    rcases u.eq_empty_or_nonempty with rfl | hu
    · exact le_max_right b 0
    · let m := u.min' hu
      have hsub : ∑ k ∈ u, x.val k ≤ ∑ k ∈ Finset.Icc m x.front, x.val k := by
        rw [← Finset.sum_filter_of_ne fun k _ hne ↦
          not_lt.mp ((x.eq_zero_iff_front_lt k).not.mp hne)]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_Icc.mpr
            ⟨u.min'_le k (Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2⟩)
          (fun k _ _ ↦ x.nonneg k)
      rw [← x.tailSum_eq_sum_Icc m] at hsub
      exact hsub.trans ((hlt m).le.trans (le_max_left b 0))
  rcases hex with ⟨m₀, hm₀⟩
  exact eventually_atBot.mpr ⟨m₀, fun m hm ↦ hm₀.trans (x.tailSum_antitone hm)⟩

end BinConfigs

end Papers.arxiv_2504_00301

end
