module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalmali Bandyopadhyay, Kyle Byassee, and Curt Lynch, "Upper and Lower Solution Method for Regular
Discrete Second-Order Single-Variable BVPs", arXiv:2506.16526, https://arxiv.org/abs/2506.16526
(DOI: 10.46787/pump.v9i.6129). Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2506_16526.Auxiliary

import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Solution Operator, Function Space, and Brouwer Fixed-Point Existence

This module formalizes Steps 2–4 of the proof of Theorem `\ref{Theorem}` in
Bandyopadhyay–Byassee–Lynch (`arXiv:2506.16526`):

1. **Function spaces (`Step 2`)**: the finite-dimensional domain `[0, T + 2] → ℝ` is modeled by
   `Fin (T + 3) → ℝ` under the supremum norm. The homogeneous boundary subspace
   `Papers.arxiv_2506_16526.solutionDirSubmodule`
   ($E_0 = \{u \mid u^\Delta(0) = 0,\, u(T + 2) = 0\}$) is a real Banach space whose norm agrees
   with $\max_{t \in [1, T + 1]} |u(t)|$ (`norm_eq_sup'_of_mem_solutionDirSubmodule`), and
   `Papers.arxiv_2506_16526.solutionAffineSet`
   ($E = \{u \mid u^\Delta(0) = 0,\, u(T + 2) = c\,g(T + 2)\}$) is a closed convex affine translate
   of $E_0$.
2. **Solution operator and Brouwer fixed point (`Step 3`)**:
   `Papers.arxiv_2506_16526.solutionOp` (`\eqref{t_operator}`) maps $E$ continuously into $E$,
   maps $E \cap \overline{B}_r(0)$ into itself whenever
   $r \ge c\,g(T + 2) + \sum_{s=1}^{T+1} s\,M$ (`solutionOp_mapsTo_closedBall`), and therefore
   admits a fixed point by Brouwer's fixed-point theorem (`exists_fixedPt_solutionOp`, proved via
   `TauCeti.brouwerFixedPoint_compactConvex_continuousOn`).
3. **Fixed-point / auxiliary-solution equivalence (`Step 4`)**: `u` is a fixed point of
   `solutionOp` (at $c = 1$) if and only if `u` solves the auxiliary problem
   `\eqref{regular_problem}` (`isFixedPt_solutionOpFun_iff_isAuxSolution`), yielding
   `exists_isAuxSolution`.

## Main declarations

* `Papers.arxiv_2506_16526.toDiscreteFun`, `Papers.arxiv_2506_16526.ofDiscreteFun`
* `Papers.arxiv_2506_16526.solutionDirSubmodule`, `Papers.arxiv_2506_16526.solutionAffineSet`
* `Papers.arxiv_2506_16526.norm_eq_sup'_of_mem_solutionDirSubmodule`
* `Papers.arxiv_2506_16526.solutionOp`, `Papers.arxiv_2506_16526.solutionOpFun`
* `Papers.arxiv_2506_16526.solutionOp_mem_solutionAffineSet`,
  `Papers.arxiv_2506_16526.continuous_solutionOp`
* `Papers.arxiv_2506_16526.solutionOp_mapsTo_closedBall`,
  `Papers.arxiv_2506_16526.exists_fixedPt_solutionOp`
* `Papers.arxiv_2506_16526.isFixedPt_solutionOpFun_iff_isAuxSolution`,
  `Papers.arxiv_2506_16526.exists_isAuxSolution`

## Source correspondence

* `arxiv_version.tex`, Section 4, Steps 2–4:
  - Repaired Banach space & affine translate (`Step 2`):
    `Papers.arxiv_2506_16526.solutionDirSubmodule`,
    `Papers.arxiv_2506_16526.solutionAffineSet`,
    `Papers.arxiv_2506_16526.norm_eq_sup'_of_mem_solutionDirSubmodule`
  - Solution operator `\eqref{t_operator}`: `Papers.arxiv_2506_16526.solutionOp`,
    `Papers.arxiv_2506_16526.solutionOpFun`
  - Repaired ball invariance & Brouwer fixed point (`Step 3`):
    `Papers.arxiv_2506_16526.solutionOp_mapsTo_closedBall`,
    `Papers.arxiv_2506_16526.exists_fixedPt_solutionOp`
  - Fixed-point equivalence (`Step 4`):
    `Papers.arxiv_2506_16526.isFixedPt_solutionOpFun_iff_isAuxSolution`

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2506_16526/ErrataWitnesses.lean`:
- In Step 2, $E$ is an affine subspace rather than a linear space when $c\,g(T + 2) > 0$, and
  $\max_{t \in [1, T+1]} u(t)$ omits absolute values; `solutionDirSubmodule` ($E_0$) with
  $\max_{t \in [1, T+1]} |u(t)|$ is the repaired Banach space, and `solutionAffineSet` ($E$) is its
  closed convex affine translate.
- In Step 3, ball invariance requires $r \ge c\,g(T + 2) + \sum_{s=1}^{T+1} s\,M$ rather than
  $r \ge \sum_{s=1}^{T+1} s\,M$.
-/

@[expose] public section

namespace Papers.arxiv_2506_16526

section Embedding

/-- Extend a finite-domain function `u : Fin (T + 3) → ℝ` on `[0, T + 2]` to `ℕ → ℝ` by `0`
outside `[0, T + 2]`. -/
def toDiscreteFun {T : ℕ} (u : Fin (T + 3) → ℝ) (t : ℕ) : ℝ :=
  if ht : t < T + 3 then u ⟨t, ht⟩ else 0

/-- Definitional equality for `toDiscreteFun`. -/
lemma toDiscreteFun_def {T : ℕ} (u : Fin (T + 3) → ℝ) :
    toDiscreteFun u = fun t ↦ if ht : t < T + 3 then u ⟨t, ht⟩ else 0 :=
  rfl

/-- Evaluation of `toDiscreteFun u t` for `t < T + 3`. -/
@[simp, grind =]
lemma toDiscreteFun_of_lt {T : ℕ} (u : Fin (T + 3) → ℝ) {t : ℕ} (ht : t < T + 3) :
    toDiscreteFun u t = u ⟨t, ht⟩ := by
  simp only [toDiscreteFun_def, ht, ↓reduceDIte]

/-- Restrict `u : ℕ → ℝ` to the finite domain `Fin (T + 3) → ℝ`. -/
def ofDiscreteFun (T : ℕ) (u : ℕ → ℝ) : Fin (T + 3) → ℝ :=
  fun i ↦ u i

/-- Definitional equality for `ofDiscreteFun`. -/
lemma ofDiscreteFun_def (T : ℕ) (u : ℕ → ℝ) :
    ofDiscreteFun T u = fun i : Fin (T + 3) ↦ u i :=
  rfl

/-- Evaluation of `ofDiscreteFun T u i`. -/
@[simp, grind =]
lemma ofDiscreteFun_apply (T : ℕ) (u : ℕ → ℝ) (i : Fin (T + 3)) :
    ofDiscreteFun T u i = u i :=
  rfl

/-- Restricting `toDiscreteFun u` recovers `u`. -/
@[simp]
lemma ofDiscreteFun_toDiscreteFun {T : ℕ} (u : Fin (T + 3) → ℝ) :
    ofDiscreteFun T (toDiscreteFun u) = u := by
  ext i
  simp

/-- Extending `ofDiscreteFun T u` agrees with `u` on `discreteDomain T`. -/
lemma toDiscreteFun_ofDiscreteFun_of_mem {T : ℕ} (u : ℕ → ℝ) {t : ℕ}
    (ht : t ∈ discreteDomain T) :
    toDiscreteFun (ofDiscreteFun T u) t = u t := by
  rw [mem_discreteDomain_iff] at ht
  rw [toDiscreteFun_of_lt _ (by omega), ofDiscreteFun_apply]

/-- Continuity of coordinate evaluation `u ↦ toDiscreteFun u t` on `Fin (T + 3) → ℝ`. -/
lemma continuous_toDiscreteFun_eval (T t : ℕ) :
    Continuous fun u : Fin (T + 3) → ℝ ↦ toDiscreteFun u t := by
  by_cases ht : t < T + 3
  · simpa only [toDiscreteFun_of_lt _ ht] using continuous_apply (⟨t, ht⟩ : Fin (T + 3))
  · have hzero : (fun u : Fin (T + 3) → ℝ ↦ toDiscreteFun u t) = fun _ ↦ 0 := by
      ext u
      simp only [toDiscreteFun_def, ht, ↓reduceDIte]
    rw [hzero]
    exact continuous_const

end Embedding

section FunctionSpace

/-- Homogeneous linear subspace $E_0 = \{u : [0, T + 2] \to \mathbb{R} \mid u^\Delta(0) = 0,\,
u(T + 2) = 0\}$ inside `Fin (T + 3) → ℝ`. This is the linear direction of the affine solution
space and forms a finite-dimensional real Banach space under
`‖u‖ = max_{t ∈ [1, T + 1]} |u(t)|`. -/
def solutionDirSubmodule (T : ℕ) : Submodule ℝ (Fin (T + 3) → ℝ) where
  carrier := {u | u ⟨1, by omega⟩ - u ⟨0, by omega⟩ = 0 ∧ u (Fin.last (T + 2)) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hu hv ⊢
    constructor <;> linarith
  smul_mem' := by
    intro a u hu
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hu ⊢
    exact ⟨by linear_combination a * hu.1, by simp [hu.2]⟩

/-- Membership characterization for `solutionDirSubmodule`. -/
@[simp, grind =]
lemma mem_solutionDirSubmodule_iff {T : ℕ} {u : Fin (T + 3) → ℝ} :
    u ∈ solutionDirSubmodule T ↔
      u ⟨1, by omega⟩ - u ⟨0, by omega⟩ = 0 ∧ u (Fin.last (T + 2)) = 0 :=
  Iff.rfl

/-- `solutionDirSubmodule T` is closed in `Fin (T + 3) → ℝ`. -/
lemma isClosed_solutionDirSubmodule (T : ℕ) :
    IsClosed (solutionDirSubmodule T : Set (Fin (T + 3) → ℝ)) := by
  have heq : (solutionDirSubmodule T : Set (Fin (T + 3) → ℝ)) =
      {u | u ⟨1, by omega⟩ - u ⟨0, by omega⟩ = 0} ∩ {u | u (Fin.last (T + 2)) = 0} := rfl
  rw [heq]
  have h1 : IsClosed {u : Fin (T + 3) → ℝ | u ⟨1, by omega⟩ - u ⟨0, by omega⟩ = 0} :=
    isClosed_eq ((continuous_apply (⟨1, by omega⟩ : Fin (T + 3))).sub
      (continuous_apply (⟨0, by omega⟩ : Fin (T + 3)))) continuous_const
  have h2 : IsClosed {u : Fin (T + 3) → ℝ | u (Fin.last (T + 2)) = 0} :=
    isClosed_eq (continuous_apply (Fin.last (T + 2))) continuous_const
  exact h1.inter h2

/-- `solutionDirSubmodule T` is a complete normed real vector space (Banach space). -/
instance instCompleteSpaceSolutionDirSubmodule (T : ℕ) :
    CompleteSpace (solutionDirSubmodule T) :=
  (isClosed_solutionDirSubmodule T).completeSpace_coe

/-- For every $u \in E_0$, the ambient supremum norm `‖u‖` on `Fin (T + 3) → ℝ` coincides with
the interior maximum norm $\max_{t \in [1, T + 1]} |u(t)|$. -/
theorem norm_eq_sup'_of_mem_solutionDirSubmodule {T : ℕ} {u : Fin (T + 3) → ℝ}
    (hu : u ∈ solutionDirSubmodule T) :
    ‖u‖ = (Finset.Icc 1 (T + 1)).sup' (Finset.nonempty_Icc.mpr (by omega))
      (fun t ↦ |toDiscreteFun u t|) := by
  rw [mem_solutionDirSubmodule_iff] at hu
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 (T + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hsup_nonneg : 0 ≤ (Finset.Icc 1 (T + 1)).sup' (Finset.nonempty_Icc.mpr (by omega))
      (fun t ↦ |toDiscreteFun u t|) :=
    (abs_nonneg _).trans (Finset.le_sup' (fun t ↦ |toDiscreteFun u t|) h1_mem)
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg hsup_nonneg]
    intro i
    rw [Real.norm_eq_abs]
    rcases eq_or_lt_of_le (Nat.zero_le i.val) with hi0 | hi_pos
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0.symm
      rw [hi_eq, show u ⟨0, by omega⟩ = u ⟨1, by omega⟩ by linarith [hu.1],
        ← toDiscreteFun_of_lt u (by omega : 1 < T + 3)]
      exact Finset.le_sup' (fun t ↦ |toDiscreteFun u t|) h1_mem
    · by_cases hi_last : i.val = T + 2
      · have hi_eq : i = Fin.last (T + 2) := Fin.ext hi_last
        rw [hi_eq, hu.2, abs_zero]
        exact hsup_nonneg
      · have hi_mem : i.val ∈ Finset.Icc 1 (T + 1) :=
          Finset.mem_Icc.mpr ⟨hi_pos, by omega⟩
        rw [← toDiscreteFun_of_lt u i.isLt]
        exact Finset.le_sup' (fun t ↦ |toDiscreteFun u t|) hi_mem
  · refine Finset.sup'_le (Finset.nonempty_Icc.mpr (by omega)) _ fun t ht ↦ ?_
    have ht_mem := Finset.mem_Icc.mp ht
    rw [toDiscreteFun_of_lt u (by omega : t < T + 3), ← Real.norm_eq_abs]
    exact norm_le_pi_norm u ⟨t, by omega⟩

/-- The affine solution space $E = \{u : [0, T + 2] \to \mathbb{R} \mid u^\Delta(0) = 0,\,
u(T + 2) = c\,g(T + 2)\}$ modeled as a subset of `Fin (T + 3) → ℝ`. -/
def solutionAffineSet (T : ℕ) (c : ℝ) (g : ℕ → ℝ) : Set (Fin (T + 3) → ℝ) :=
  {u | u ⟨1, by omega⟩ - u ⟨0, by omega⟩ = 0 ∧ u (Fin.last (T + 2)) = c * g (T + 2)}

/-- Definitional equality for `solutionAffineSet`. -/
lemma solutionAffineSet_def (T : ℕ) (c : ℝ) (g : ℕ → ℝ) :
    solutionAffineSet T c g =
      {u | u ⟨1, by omega⟩ - u ⟨0, by omega⟩ = 0 ∧ u (Fin.last (T + 2)) = c * g (T + 2)} :=
  rfl

/-- Membership characterization for `solutionAffineSet`. -/
@[simp, grind =]
lemma mem_solutionAffineSet_iff {T : ℕ} {c : ℝ} {g : ℕ → ℝ} {u : Fin (T + 3) → ℝ} :
    u ∈ solutionAffineSet T c g ↔
      u ⟨1, by omega⟩ - u ⟨0, by omega⟩ = 0 ∧ u (Fin.last (T + 2)) = c * g (T + 2) :=
  Iff.rfl

/-- The affine space `solutionAffineSet T c g` is closed in `Fin (T + 3) → ℝ`. -/
lemma isClosed_solutionAffineSet (T : ℕ) (c : ℝ) (g : ℕ → ℝ) :
    IsClosed (solutionAffineSet T c g) := by
  have heq : solutionAffineSet T c g =
      {u | u ⟨1, by omega⟩ - u ⟨0, by omega⟩ = 0} ∩
        {u | u (Fin.last (T + 2)) = c * g (T + 2)} := rfl
  rw [heq]
  have h1 : IsClosed {u : Fin (T + 3) → ℝ | u ⟨1, by omega⟩ - u ⟨0, by omega⟩ = 0} :=
    isClosed_eq ((continuous_apply (⟨1, by omega⟩ : Fin (T + 3))).sub
      (continuous_apply (⟨0, by omega⟩ : Fin (T + 3)))) continuous_const
  have h2 : IsClosed {u : Fin (T + 3) → ℝ | u (Fin.last (T + 2)) = c * g (T + 2)} :=
    isClosed_eq (continuous_apply (Fin.last (T + 2))) continuous_const
  exact h1.inter h2

/-- The affine space `solutionAffineSet T c g` is convex. -/
lemma convex_solutionAffineSet (T : ℕ) (c : ℝ) (g : ℕ → ℝ) :
    Convex ℝ (solutionAffineSet T c g) := by
  intro u hu v hv a b _ _ hab
  rw [mem_solutionAffineSet_iff] at hu hv ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · linear_combination a * hu.1 + b * hv.1
  · linear_combination a * hu.2 + b * hv.2 + c * g (T + 2) * hab

/-- The constant function `fun _ ↦ c * g (T + 2)` lies in `solutionAffineSet T c g`. -/
lemma const_mem_solutionAffineSet (T : ℕ) (c : ℝ) (g : ℕ → ℝ) :
    (fun _ : Fin (T + 3) ↦ c * g (T + 2)) ∈ solutionAffineSet T c g := by
  simp

/-- The difference of any two elements of `solutionAffineSet T c g` lies in the linear Banach
space `solutionDirSubmodule T`, so `dist u v = max_{t ∈ [1, T + 1]} |u(t) - v(t)|`. -/
lemma sub_mem_solutionDirSubmodule {T : ℕ} {c : ℝ} {g : ℕ → ℝ} {u v : Fin (T + 3) → ℝ}
    (hu : u ∈ solutionAffineSet T c g) (hv : v ∈ solutionAffineSet T c g) :
    u - v ∈ solutionDirSubmodule T := by
  rw [mem_solutionAffineSet_iff] at hu hv
  rw [mem_solutionDirSubmodule_iff]
  simp only [Pi.sub_apply]
  exact ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩

end FunctionSpace

section SolutionOperator

/-- Solution operator `\mathcal{T}` on `Fin (T + 3) → ℝ`:
$$
  (\mathcal{T} u)(t) = c\,g(T + 2) +
    \sum_{s=t}^{T+1} \sum_{i=1}^s \tilde{h}(i, u(i), u^\Delta(i - 1)).
$$ -/
noncomputable def solutionOp (T : ℕ) (c : ℝ) (h : ℕ → ℝ → ℝ → ℝ) (α β g : ℕ → ℝ)
    (u : Fin (T + 3) → ℝ) : Fin (T + 3) → ℝ :=
  fun t ↦ c * g (T + 2) +
    ∑ s ∈ Finset.Icc (t : ℕ) (T + 1), ∑ i ∈ Finset.Icc 1 s,
      auxNonlinearity h α β i (toDiscreteFun u i) (deltaDeriv (toDiscreteFun u) (i - 1))

/-- Definitional equality for `solutionOp`. -/
lemma solutionOp_def (T : ℕ) (c : ℝ) (h : ℕ → ℝ → ℝ → ℝ) (α β g : ℕ → ℝ)
    (u : Fin (T + 3) → ℝ) :
    solutionOp T c h α β g u = fun t : Fin (T + 3) ↦ c * g (T + 2) +
      ∑ s ∈ Finset.Icc (t : ℕ) (T + 1), ∑ i ∈ Finset.Icc 1 s,
        auxNonlinearity h α β i (toDiscreteFun u i) (deltaDeriv (toDiscreteFun u) (i - 1)) :=
  rfl

/-- Evaluation formula for `solutionOp`. -/
@[simp, grind =]
lemma solutionOp_apply (T : ℕ) (c : ℝ) (h : ℕ → ℝ → ℝ → ℝ) (α β g : ℕ → ℝ)
    (u : Fin (T + 3) → ℝ) (t : Fin (T + 3)) :
    solutionOp T c h α β g u t = c * g (T + 2) +
      ∑ s ∈ Finset.Icc (t : ℕ) (T + 1), ∑ i ∈ Finset.Icc 1 s,
        auxNonlinearity h α β i (toDiscreteFun u i) (deltaDeriv (toDiscreteFun u) (i - 1)) :=
  rfl

/-- `solutionOp` maps every function into the affine space `solutionAffineSet T c g` (`E`). -/
theorem solutionOp_mem_solutionAffineSet (T : ℕ) (c : ℝ) (h : ℕ → ℝ → ℝ → ℝ) (α β g : ℕ → ℝ)
    (u : Fin (T + 3) → ℝ) :
    solutionOp T c h α β g u ∈ solutionAffineSet T c g := by
  rw [mem_solutionAffineSet_iff]
  constructor
  · simp only [solutionOp_apply]
    have hsplit : Finset.Icc 0 (T + 1) = insert 0 (Finset.Icc 1 (T + 1)) := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h0_notin : (0 : ℕ) ∉ Finset.Icc 1 (T + 1) := by simp
    rw [hsplit, Finset.sum_insert h0_notin]
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty, zero_add]
    ring
  · simp only [solutionOp_apply, Fin.val_last,
      Finset.Icc_eq_empty_of_lt (by omega : T + 1 < T + 2), Finset.sum_empty, add_zero]

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (S : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `solutionOp T c h α β g` on `Fin (T + 3) → ℝ` under continuity of
$h(t, \cdot, \cdot)$ for all $t \in [1, T + 1]$ and $\alpha \le \beta$ on $[0, T + 2]$. -/
theorem continuous_solutionOp {T : ℕ} {c : ℝ} {h : ℕ → ℝ → ℝ → ℝ} {α β g : ℕ → ℝ}
    (hh_cont : ∀ t ∈ discreteInterior T, Continuous fun p : ℝ × ℝ ↦ h t p.1 p.2)
    (hαβ : ∀ t ∈ discreteDomain T, α t ≤ β t) :
    Continuous (solutionOp T c h α β g) := by
  rw [continuous_pi_iff]
  intro t
  have hterm : ∀ s ∈ Finset.Icc (t : ℕ) (T + 1), ∀ i ∈ Finset.Icc 1 s,
      Continuous fun u : Fin (T + 3) → ℝ ↦
        auxNonlinearity h α β i (toDiscreteFun u i) (deltaDeriv (toDiscreteFun u) (i - 1)) := by
    intro s hs i hi
    have hs_le : s ≤ T + 1 := (Finset.mem_Icc.mp hs).2
    have hi_mem := Finset.mem_Icc.mp hi
    have hi_int : i ∈ discreteInterior T :=
      mem_discreteInterior_iff.mpr ⟨hi_mem.1, hi_mem.2.trans hs_le⟩
    have hi_dom : i ∈ discreteDomain T := discreteInterior_subset_discreteDomain T hi_int
    have hi_prev_dom : i - 1 ∈ discreteDomain T := by
      rw [mem_discreteDomain_iff] at hi_dom ⊢
      omega
    have hcont_aux := continuous_auxNonlinearity (hh_cont i hi_int) (hαβ i hi_dom)
      (hαβ (i - 1) hi_prev_dom)
    have hcont_u : Continuous fun u : Fin (T + 3) → ℝ ↦ toDiscreteFun u i :=
      continuous_toDiscreteFun_eval T i
    have hcont_du : Continuous fun u : Fin (T + 3) → ℝ ↦ deltaDeriv (toDiscreteFun u) (i - 1) := by
      simp only [deltaDeriv_apply, Nat.sub_add_cancel hi_mem.1]
      exact (continuous_toDiscreteFun_eval T i).sub (continuous_toDiscreteFun_eval T (i - 1))
    exact hcont_aux.comp (hcont_u.prodMk hcont_du)
  refine continuous_const.add ?_
  exact continuous_sum_finset _ _ fun s hs ↦ continuous_sum_finset _ _ fun i hi ↦ hterm s hs i hi

/-- Ball invariance: if $0 \le c\,g(T + 2)$, $0 \le M$, $|\tilde{h}(t, x, y)| \le M$ on
$[1, T + 1] \times \mathbb{R}^2$, and $r \ge c\,g(T + 2) + \sum_{s=1}^{T+1} s\,M$, then
`solutionOp T c h α β g` maps `solutionAffineSet T c g ∩ Metric.closedBall 0 r` into itself. -/
theorem solutionOp_mapsTo_closedBall {T : ℕ} {c : ℝ} {h : ℕ → ℝ → ℝ → ℝ} {α β g : ℕ → ℝ}
    {M r : ℝ} (hcg : 0 ≤ c * g (T + 2)) (hM_nonneg : 0 ≤ M)
    (hM_bound : ∀ t ∈ discreteInterior T, ∀ x y : ℝ, |auxNonlinearity h α β t x y| ≤ M)
    (hr : c * g (T + 2) + ∑ s ∈ Finset.Icc 1 (T + 1), (s : ℝ) * M ≤ r) :
    Set.MapsTo (solutionOp T c h α β g)
      (solutionAffineSet T c g ∩ Metric.closedBall 0 r)
      (solutionAffineSet T c g ∩ Metric.closedBall 0 r) := by
  intro u _
  refine ⟨solutionOp_mem_solutionAffineSet T c h α β g u, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hr_nonneg : 0 ≤ r := by
    have hsum_nonneg : 0 ≤ ∑ s ∈ Finset.Icc 1 (T + 1), (s : ℝ) * M :=
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (Nat.cast_nonneg s) hM_nonneg
    linarith
  rw [pi_norm_le_iff_of_nonneg hr_nonneg]
  intro t
  rw [Real.norm_eq_abs, solutionOp_apply]
  have hterm_le : ∀ s ∈ Finset.Icc (t : ℕ) (T + 1),
      |∑ i ∈ Finset.Icc 1 s,
        auxNonlinearity h α β i (toDiscreteFun u i) (deltaDeriv (toDiscreteFun u) (i - 1))| ≤
      (s : ℝ) * M := by
    intro s hs
    have hs_le : s ≤ T + 1 := (Finset.mem_Icc.mp hs).2
    calc
      |∑ i ∈ Finset.Icc 1 s,
          auxNonlinearity h α β i (toDiscreteFun u i) (deltaDeriv (toDiscreteFun u) (i - 1))|
          ≤ ∑ i ∈ Finset.Icc 1 s,
            |auxNonlinearity h α β i (toDiscreteFun u i)
              (deltaDeriv (toDiscreteFun u) (i - 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.Icc 1 s, M := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_mem := Finset.mem_Icc.mp hi
        exact hM_bound i (mem_discreteInterior_iff.mpr ⟨hi_mem.1, hi_mem.2.trans hs_le⟩) _ _
      _ = (s : ℝ) * M := by
        rw [Finset.sum_const, Nat.card_Icc, show s + 1 - 1 = s by omega, nsmul_eq_mul]
  have hsum_le :
      |∑ s ∈ Finset.Icc (t : ℕ) (T + 1), ∑ i ∈ Finset.Icc 1 s,
        auxNonlinearity h α β i (toDiscreteFun u i) (deltaDeriv (toDiscreteFun u) (i - 1))| ≤
      ∑ s ∈ Finset.Icc 1 (T + 1), (s : ℝ) * M := by
    calc
      |∑ s ∈ Finset.Icc (t : ℕ) (T + 1), ∑ i ∈ Finset.Icc 1 s,
          auxNonlinearity h α β i (toDiscreteFun u i) (deltaDeriv (toDiscreteFun u) (i - 1))|
          ≤ ∑ s ∈ Finset.Icc (t : ℕ) (T + 1),
            |∑ i ∈ Finset.Icc 1 s,
              auxNonlinearity h α β i (toDiscreteFun u i)
                (deltaDeriv (toDiscreteFun u) (i - 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ Finset.Icc (t : ℕ) (T + 1), (s : ℝ) * M := Finset.sum_le_sum hterm_le
      _ ≤ ∑ s ∈ Finset.Icc 0 (T + 1), (s : ℝ) * M := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun s _ _ ↦ mul_nonneg (Nat.cast_nonneg s) hM_nonneg)
        intro s hs
        rw [Finset.mem_Icc] at hs ⊢
        omega
      _ = ∑ s ∈ Finset.Icc 1 (T + 1), (s : ℝ) * M := by
        have hsplit : Finset.Icc 0 (T + 1) = insert 0 (Finset.Icc 1 (T + 1)) := by
          ext s
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, zero_add]
  calc
    |c * g (T + 2) + ∑ s ∈ Finset.Icc (t : ℕ) (T + 1), ∑ i ∈ Finset.Icc 1 s,
        auxNonlinearity h α β i (toDiscreteFun u i) (deltaDeriv (toDiscreteFun u) (i - 1))|
        ≤ |c * g (T + 2)| +
          |∑ s ∈ Finset.Icc (t : ℕ) (T + 1), ∑ i ∈ Finset.Icc 1 s,
            auxNonlinearity h α β i (toDiscreteFun u i) (deltaDeriv (toDiscreteFun u) (i - 1))| :=
          abs_add_le _ _
    _ ≤ c * g (T + 2) + ∑ s ∈ Finset.Icc 1 (T + 1), (s : ℝ) * M := by
        rw [abs_of_nonneg hcg]
        exact add_le_add le_rfl hsum_le
    _ ≤ r := hr

/-- Brouwer fixed-point existence for `solutionOp`: if $h(t, \cdot, \cdot)$ is continuous on
$\mathbb{R}^2$ for all $t \in [1, T + 1]$, $\alpha \le \beta$ on $[0, T + 2]$,
$0 \le c\,g(T + 2)$, $0 \le M$, and $|\tilde{h}| \le M$ on $[1, T + 1] \times \mathbb{R}^2$, then
for any $r \ge c\,g(T + 2) + \sum_{s=1}^{T+1} s\,M$ there exists
$u \in E \cap \overline{B}_r(0)$ such that $\mathcal{T} u = u$. -/
theorem exists_fixedPt_solutionOp {T : ℕ} {c : ℝ} {h : ℕ → ℝ → ℝ → ℝ} {α β g : ℕ → ℝ}
    {M r : ℝ}
    (hh_cont : ∀ t ∈ discreteInterior T, Continuous fun p : ℝ × ℝ ↦ h t p.1 p.2)
    (hαβ : ∀ t ∈ discreteDomain T, α t ≤ β t)
    (hcg : 0 ≤ c * g (T + 2)) (hM_nonneg : 0 ≤ M)
    (hM_bound : ∀ t ∈ discreteInterior T, ∀ x y : ℝ, |auxNonlinearity h α β t x y| ≤ M)
    (hr : c * g (T + 2) + ∑ s ∈ Finset.Icc 1 (T + 1), (s : ℝ) * M ≤ r) :
    ∃ u ∈ solutionAffineSet T c g ∩ Metric.closedBall 0 r,
      Function.IsFixedPt (solutionOp T c h α β g) u := by
  let K : Set (Fin (T + 3) → ℝ) := solutionAffineSet T c g ∩ Metric.closedBall 0 r
  have hK_closed : IsClosed K := (isClosed_solutionAffineSet T c g).inter Metric.isClosed_closedBall
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : Fin (T + 3) → ℝ) r).of_isClosed_subset hK_closed
      Set.inter_subset_right
  have hK_conv : Convex ℝ K := (convex_solutionAffineSet T c g).inter (convex_closedBall 0 r)
  have hsum_nonneg : 0 ≤ ∑ s ∈ Finset.Icc 1 (T + 1), (s : ℝ) * M :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (Nat.cast_nonneg s) hM_nonneg
  have hK_ne : K.Nonempty := by
    refine ⟨fun _ ↦ c * g (T + 2), const_mem_solutionAffineSet T c g, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith)]
    intro _
    rw [Real.norm_eq_abs, abs_of_nonneg hcg]
    linarith
  exact TauCeti.brouwerFixedPoint_compactConvex_continuousOn hK_compact hK_conv hK_ne
    (continuous_solutionOp hh_cont hαβ).continuousOn
    (solutionOp_mapsTo_closedBall hcg hM_nonneg hM_bound hr)

/-- Solution operator `\mathcal{T}` at $c = 1$ acting directly on sequences `u : ℕ → ℝ`. -/
noncomputable def solutionOpFun (T : ℕ) (h : ℕ → ℝ → ℝ → ℝ) (α β g u : ℕ → ℝ) (t : ℕ) : ℝ :=
  g (T + 2) + ∑ s ∈ Finset.Icc t (T + 1), ∑ i ∈ Finset.Icc 1 s,
    auxNonlinearity h α β i (u i) (deltaDeriv u (i - 1))

/-- Definitional equality for `solutionOpFun`. -/
lemma solutionOpFun_def (T : ℕ) (h : ℕ → ℝ → ℝ → ℝ) (α β g u : ℕ → ℝ) :
    solutionOpFun T h α β g u = fun t ↦ g (T + 2) +
      ∑ s ∈ Finset.Icc t (T + 1), ∑ i ∈ Finset.Icc 1 s,
        auxNonlinearity h α β i (u i) (deltaDeriv u (i - 1)) :=
  rfl

/-- Evaluation formula for `solutionOpFun`. -/
@[simp, grind =]
lemma solutionOpFun_apply (T : ℕ) (h : ℕ → ℝ → ℝ → ℝ) (α β g u : ℕ → ℝ) (t : ℕ) :
    solutionOpFun T h α β g u t = g (T + 2) +
      ∑ s ∈ Finset.Icc t (T + 1), ∑ i ∈ Finset.Icc 1 s,
        auxNonlinearity h α β i (u i) (deltaDeriv u (i - 1)) :=
  rfl

/-- Compatibility of `solutionOp` (at $c = 1$) and `solutionOpFun` under `toDiscreteFun`. -/
lemma toDiscreteFun_solutionOp_one {T : ℕ} {h : ℕ → ℝ → ℝ → ℝ} {α β g : ℕ → ℝ}
    {u : Fin (T + 3) → ℝ} {t : ℕ} (ht : t ∈ discreteDomain T) :
    toDiscreteFun (solutionOp T 1 h α β g u) t = solutionOpFun T h α β g (toDiscreteFun u) t := by
  rw [mem_discreteDomain_iff] at ht
  rw [toDiscreteFun_of_lt _ (by omega), solutionOp_apply, one_mul, solutionOpFun_apply]

/-- Fixed-point equivalence: a sequence `u : ℕ → ℝ` agrees with `solutionOpFun T h α β g u` on
$[0, T + 2]$ if and only if `u` is a solution of the auxiliary boundary value problem. -/
theorem isFixedPt_solutionOpFun_iff_isAuxSolution {T : ℕ} {h : ℕ → ℝ → ℝ → ℝ}
    {α β g u : ℕ → ℝ} :
    (∀ t ∈ discreteDomain T, solutionOpFun T h α β g u t = u t) ↔
      IsAuxSolution T h α β g u := by
  constructor
  · intro hfix
    have hT2 : u (T + 2) = g (T + 2) := by
      have hval := hfix (T + 2) (add_two_mem_discreteDomain T)
      simpa [solutionOpFun_apply, Finset.Icc_eq_empty_of_lt (by omega : T + 1 < T + 2)]
        using hval.symm
    have hdelta : ∀ k ≤ T + 1, deltaDeriv u k = - ∑ i ∈ Finset.Icc 1 k,
        auxNonlinearity h α β i (u i) (deltaDeriv u (i - 1)) := by
      intro k hk
      have hk_dom : k ∈ discreteDomain T := mem_discreteDomain_iff.mpr (by omega)
      have hk1_dom : k + 1 ∈ discreteDomain T := mem_discreteDomain_iff.mpr (by omega)
      have huk := (hfix k hk_dom).symm
      have huk1 := (hfix (k + 1) hk1_dom).symm
      have hsplit : Finset.Icc k (T + 1) = insert k (Finset.Icc (k + 1) (T + 1)) := by
        ext s
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [deltaDeriv_apply, huk1, huk]
      simp only [solutionOpFun_apply]
      rw [hsplit, Finset.sum_insert (by simp)]
      ring
    have h0 : deltaDeriv u 0 = 0 := by
      rw [hdelta 0 (Nat.zero_le _)]
      simp
    refine ⟨fun t ht ↦ ?_, h0, hT2⟩
    rw [mem_discreteInterior_iff] at ht
    have hdt : deltaDeriv u t = - ∑ i ∈ Finset.Icc 1 t,
        auxNonlinearity h α β i (u i) (deltaDeriv u (i - 1)) := hdelta t ht.2
    have hdt_prev : deltaDeriv u (t - 1) = - ∑ i ∈ Finset.Icc 1 (t - 1),
        auxNonlinearity h α β i (u i) (deltaDeriv u (i - 1)) := hdelta (t - 1) (by omega)
    have hsplit : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp; omega)] at hdt
    rw [secondDeltaDeriv_apply, Nat.sub_add_cancel ht.1]
    linarith [hdt, hdt_prev]
  · rintro ⟨hde, h0, hT2⟩
    have hdelta : ∀ k ≤ T + 1, deltaDeriv u k = - ∑ i ∈ Finset.Icc 1 k,
        auxNonlinearity h α β i (u i) (deltaDeriv u (i - 1)) := by
      intro k
      induction k with
      | zero =>
        intro _
        simpa using h0
      | succ k ih =>
        intro hk
        have hstep := hde (k + 1) (mem_discreteInterior_iff.mpr ⟨by omega, hk⟩)
        rw [secondDeltaDeriv_apply, Nat.add_sub_cancel] at hstep
        have hprev := ih (by omega)
        have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext i
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hsplit, Finset.sum_insert (by simp), Nat.add_sub_cancel]
        linarith
    have hback : ∀ d ≤ T + 2,
        solutionOpFun T h α β g u (T + 2 - d) = u (T + 2 - d) := by
      intro d
      induction d with
      | zero =>
        intro _
        simp [solutionOpFun_apply, hT2]
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        set t : ℕ := T + 2 - (d + 1)
        have ht_succ : t + 1 = T + 2 - d := by omega
        have ht_le : t ≤ T + 1 := by omega
        have hsplit : Finset.Icc t (T + 1) = insert t (Finset.Icc (t + 1) (T + 1)) := by
          ext s
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hdt := hdelta t ht_le
        rw [deltaDeriv_apply] at hdt
        rw [solutionOpFun_apply, hsplit, Finset.sum_insert (by simp)]
        have hprev' : g (T + 2) + ∑ s ∈ Finset.Icc (t + 1) (T + 1), ∑ i ∈ Finset.Icc 1 s,
            auxNonlinearity h α β i (u i) (deltaDeriv u (i - 1)) = u (t + 1) := by
          simpa [ht_succ, solutionOpFun_apply] using hprev
        linarith
    intro t ht
    rw [mem_discreteDomain_iff] at ht
    have heq : T + 2 - (T + 2 - t) = t := by omega
    rw [← heq]
    exact hback (T + 2 - t) (by omega)

/-- Existence of a solution to the auxiliary boundary value problem whenever $h(t, \cdot, \cdot)$
is continuous on $\mathbb{R}^2$ for all $t \in [1, T + 1]$, $g > 0$ on $[0, T + 2]$, and
$\alpha \le \beta$ on $[0, T + 2]$. -/
theorem exists_isAuxSolution {T : ℕ} {h : ℕ → ℝ → ℝ → ℝ} {g α β : ℕ → ℝ}
    (hh_cont : ∀ t ∈ discreteInterior T, Continuous fun p : ℝ × ℝ ↦ h t p.1 p.2)
    (hg_pos : ∀ t ∈ discreteDomain T, 0 < g t)
    (hαβ : ∀ t ∈ discreteDomain T, α t ≤ β t) :
    ∃ u : ℕ → ℝ, IsAuxSolution T h α β g u := by
  obtain ⟨M, hM_pos, hM_bound⟩ := exists_pos_bound_auxNonlinearity hh_cont hαβ
  let r : ℝ := 1 * g (T + 2) + ∑ s ∈ Finset.Icc 1 (T + 1), (s : ℝ) * M
  have hgT2 : 0 ≤ 1 * g (T + 2) := by
    rw [one_mul]
    exact (hg_pos (T + 2) (add_two_mem_discreteDomain T)).le
  obtain ⟨uFin, _, hfix⟩ := exists_fixedPt_solutionOp (c := 1) (M := M) (r := r)
    hh_cont hαβ hgT2 hM_pos.le hM_bound le_rfl
  refine ⟨toDiscreteFun uFin, isFixedPt_solutionOpFun_iff_isAuxSolution.mp fun t ht ↦ ?_⟩
  rw [← toDiscreteFun_solutionOp_one ht, hfix.eq]

end SolutionOperator

end Papers.arxiv_2506_16526
