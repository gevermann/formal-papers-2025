module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Alhussein, "A New Approach to
   Defining Cochain Complexes for Tri-dendriform algebra", arXiv:2512.19322 (v1),
   https://arxiv.org/abs/2512.19322. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2512_19322.Examples
public import Papers.arxiv_2512_19322.TriDendriformCoboundary

import Mathlib.Algebra.BigOperators.Fin

/-!
# Degree-2 and General-Degree Subset Specializations of the Tri-dendriform Coboundary

This module establishes all explicit component specializations of $\delta_{\mathrm{tri}}$ displayed
in the proof of Theorem 6 (Section III) of H. Alhussein, *A New Approach to Defining Cochain
Complexes for Tri-dendriform algebra* (`arXiv:2512.19322v1`):

1. **Degree-$2$ component formulas** across all seven nonempty subsets of `Fin 3` (`idxThreeZero`
   through `idxThreeUniv`).
2. **General-$n$ subset specializations** at `{0}`, `{1}`, interior singletons `{r}`,
   `{Fin.last (n + 1)}`, `{0, 1}`, general initial segments `initSeg (n + 1) k` (including
   `{0, 1, 2}`), and `Finset.univ`.
3. **Concrete rational counterexamples** over `ℚ` on `oneDimExample ℚ` witnessing four minor
   typographical slips in the illustrative subset displays of `main__2_.tex`.

## Main declarations

- `Papers.«arxiv-2512.19322».coboundary_two_idxThreeZero` through
  `Papers.«arxiv-2512.19322».coboundary_two_idxThreeUniv`: degree-$2$ coboundary formulas.
- `Papers.«arxiv-2512.19322».initSeg`,
  `Papers.«arxiv-2512.19322».coboundary_singleton_zero`,
  `Papers.«arxiv-2512.19322».coboundary_singleton_one`,
  `Papers.«arxiv-2512.19322».coboundary_singleton_interior`,
  `Papers.«arxiv-2512.19322».coboundary_singleton_last`,
  `Papers.«arxiv-2512.19322».coboundary_pair_zero_one`,
  `Papers.«arxiv-2512.19322».coboundary_triple_zero_one_two`,
  `Papers.«arxiv-2512.19322».coboundary_initial_segment`,
  `Papers.«arxiv-2512.19322».coboundary_univ`: general-degree subset specializations.
- `Papers.«arxiv-2512.19322».singletonInteriorCounterexampleCochain`,
  `Papers.«arxiv-2512.19322».coboundary_singletonInteriorCounterexample`,
  `Papers.«arxiv-2512.19322».coboundary_singletonInteriorCounterexample_ne_unrepaired`,
  `Papers.«arxiv-2512.19322».initialSegmentCounterexampleCochain`,
  `Papers.«arxiv-2512.19322».coboundary_initialSegmentCounterexample`,
  `Papers.«arxiv-2512.19322».coboundary_initialSegmentCounterexample_ne_unrepaired`,
  `Papers.«arxiv-2512.19322».singletonDotSupportCounterexampleCochain`,
  `Papers.«arxiv-2512.19322».singletonPrecSupportCounterexampleCochain`,
  `Papers.«arxiv-2512.19322».coboundary_singletonZeroDotSupportCounterexample`,
  `Papers.«arxiv-2512.19322».coboundary_singletonZeroCounterexample_ne_unrepaired_line854`,
  `Papers.«arxiv-2512.19322».coboundary_singletonZeroCounterexample_ne_unrepaired_line912`,
  `Papers.«arxiv-2512.19322».coboundary_singletonZeroPrecSupportCounterexample`,
  `Papers.«arxiv-2512.19322».coboundary_singletonZeroCounterexample_ne_unrepaired_line905`,
  `Papers.«arxiv-2512.19322».coboundary_singletonLastDotSupportCounterexample`,
  `Papers.«arxiv-2512.19322».coboundary_singletonLastCounterexample_ne_unrepaired_line966`:
  concrete `ℚ` counterexamples on `oneDimExample ℚ`.

## Source correspondence

- `main__2_.tex` (`arXiv:2512.19322v1`), Section III, proof of Theorem 6:
  - Degree-$2$ coboundary across all $7$ subsets of $\{1, 2, 3\}$ (lines 655–691):
    `coboundary_two_idxThreeZero` through `coboundary_two_idxThreeUniv`.
  - General-$n$ subset displays (lines 911–1028): `coboundary_singleton_zero` (911–915),
    `coboundary_singleton_one` (931–937), `coboundary_singleton_interior` (946–955),
    `coboundary_singleton_last` (962–967), `coboundary_pair_zero_one` (975–979),
    `coboundary_triple_zero_one_two` (988–993), `coboundary_initial_segment` (1005–1011), and
    `coboundary_univ` (1023–1027). See `README.md` (`## Formalization Notes`) for details of the
    four repaired intermediate display slips and the accompanying `ℚ` counterexamples below.
-/

public section

namespace Papers.arxiv_2512_19322

open TridendriformAlgebra

/-! ### 1. Explicit degree-$2$ coboundary formulas across `NonemptyFinset 3` -/

section DegreeTwo

private lemma fin2_eq {α : Type*} (u v : Fin 2 → α) (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v :=
  funext fun k ↦ by
    cases k using Fin.cases with
    | zero => exact h0
    | succ k => rw [Subsingleton.elim k 0]; exact h1

private lemma fin2_tail_eq {B : Type*} (b : Fin 3 → B) : Fin.tail b = ![b 1, b 2] :=
  fin2_eq _ _ rfl rfl

private lemma fin2_init_eq {B : Type*} (b : Fin 3 → B) : Fin.init b = ![b 0, b 1] :=
  fin2_eq _ _ rfl rfl

private lemma fin2_contractNth_zero_eq {B : Type*} (op : B → B → B) (b : Fin 3 → B) :
    Fin.contractNth (0 : Fin 2).castSucc op b = ![op (b 0) (b 1), b 2] :=
  fin2_eq _ _ rfl rfl

private lemma fin2_contractNth_one_eq {B : Type*} (op : B → B → B) (b : Fin 3 → B) :
    Fin.contractNth (1 : Fin 2).castSucc op b = ![b 0, op (b 1) (b 2)] :=
  fin2_eq _ _ rfl rfl

variable {R B N : Type*} [CommSemiring R] [AddCommMonoid B] [Module R B]
  [AddCommGroup N] [Module R N]

private lemma coboundary_two_eval {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (g : Cochain R B N 2) (K : NonemptyFinset 3) (b : Fin 3 → B) :
    coboundary M 2 g K b =
      leftCoface M K g b - innerCoface T K 0 g b + innerCoface T K 1 g b -
        rightCoface M K g b := by
  rw [coboundary_apply_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul, Fin.val_one, Nat.reduceAdd,
    (show (-1 : ℤ) ^ 2 = 1 by decide), one_zsmul, (show (-1 : ℤ) ^ 3 = -1 by decide)]
  abel

private lemma leftCoface_two_notMem {T : TridendriformAlgebra R B} (M : Bimodule T N)
    {K : NonemptyFinset 3} (I : NonemptyFinset 2) (hmem : (0 : Fin 3) ∉ K.1)
    (hI : ∀ x : Fin 2, x.succ ∈ K.1 ↔ x ∈ I.1) (g : Cochain R B N 2) (b : Fin 3 → B) :
    leftCoface M K g b = M.lsucc (b 0) (g I ![b 1, b 2]) := by
  rw [leftCoface_of_zero_notMem M hmem, fin2_tail_eq]
  have hp : (⟨K.1.preimage Fin.succ (Fin.succ_injective 2).injOn,
      preimage_succ_nonempty (fun h ↦ hmem (h ▸ Finset.mem_singleton_self 0))⟩ :
      NonemptyFinset 2) = I := by
    apply Subtype.ext; ext x; simp [hI x]
  rw [hp]

private lemma leftCoface_two_mem {T : TridendriformAlgebra R B} (M : Bimodule T N)
    {K : NonemptyFinset 3} (I : NonemptyFinset 2) (hmem : (0 : Fin 3) ∈ K.1) (h0 : K.1 ≠ {0})
    (hI : ∀ x : Fin 2, x.succ ∈ K.1 ↔ x ∈ I.1) (g : Cochain R B N 2) (b : Fin 3 → B) :
    leftCoface M K g b = M.ldot (b 0) (g I ![b 1, b 2]) := by
  rw [leftCoface_of_zero_mem_of_ne M hmem h0, fin2_tail_eq]
  have hp : (⟨K.1.preimage Fin.succ (Fin.succ_injective 2).injOn, preimage_succ_nonempty h0⟩ :
      NonemptyFinset 2) = I := by
    apply Subtype.ext; ext x; simp [hI x]
  rw [hp]

private lemma rightCoface_two_notMem {T : TridendriformAlgebra R B} (M : Bimodule T N)
    {K : NonemptyFinset 3} (I : NonemptyFinset 2) (hmem : Fin.last 2 ∉ K.1)
    (hI : ∀ x : Fin 2, x.castSucc ∈ K.1 ↔ x ∈ I.1) (g : Cochain R B N 2) (b : Fin 3 → B) :
    rightCoface M K g b = M.rprec (g I ![b 0, b 1]) (b 2) := by
  rw [rightCoface_of_last_notMem M hmem, fin2_init_eq]
  have hp : (⟨K.1.preimage Fin.castSucc (Fin.castSucc_injective 2).injOn,
      preimage_castSucc_nonempty (fun h ↦ hmem (h ▸ Finset.mem_singleton_self _))⟩ :
      NonemptyFinset 2) = I := by
    apply Subtype.ext; ext x; simp [hI x]
  rw [hp]; rfl

private lemma rightCoface_two_mem {T : TridendriformAlgebra R B} (M : Bimodule T N)
    {K : NonemptyFinset 3} (I : NonemptyFinset 2) (hmem : Fin.last 2 ∈ K.1)
    (hlast : K.1 ≠ {Fin.last 2})
    (hI : ∀ x : Fin 2, x.castSucc ∈ K.1 ↔ x ∈ I.1) (g : Cochain R B N 2) (b : Fin 3 → B) :
    rightCoface M K g b = M.rdot (g I ![b 0, b 1]) (b 2) := by
  rw [rightCoface_of_last_mem_of_ne M hmem hlast, fin2_init_eq]
  have hp : (⟨K.1.preimage Fin.castSucc (Fin.castSucc_injective 2).injOn,
      preimage_castSucc_nonempty hlast⟩ : NonemptyFinset 2) = I := by
    apply Subtype.ext; ext x; simp [hI x]
  rw [hp]; rfl

/-- Degree-$2$ tri-dendriform coboundary at `idxThreeZero` ($\{0\}$). -/
theorem coboundary_two_idxThreeZero {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (g : Cochain R B N 2) (b : Fin 3 → B) :
    coboundary M 2 g idxThreeZero b =
      M.lprec (b 0) (g idxPrec ![b 1, b 2]) + M.lprec (b 0) (g idxSucc ![b 1, b 2]) +
        M.lprec (b 0) (g idxDot ![b 1, b 2]) - g idxPrec ![T.prec (b 0) (b 1), b 2] +
        g idxPrec ![b 0, T.totalMul (b 1) (b 2)] - M.rprec (g idxPrec ![b 0, b 1]) (b 2) := by
  rw [coboundary_two_eval, leftCoface_of_eq_singleton_zero M idxThreeZero_val,
    sum_nonemptyFinset_two, fin2_tail_eq, rightCoface_two_notMem M idxPrec (by decide) (by decide),
    innerCoface_apply, (show contractNonemptyFinset 0 idxThreeZero = idxPrec by decide),
    innerOp_of_mem_of_notMem T (by decide) (by decide), fin2_contractNth_zero_eq,
    innerCoface_apply, (show contractNonemptyFinset 1 idxThreeZero = idxPrec by decide),
    innerOp_of_notMem_of_notMem T (by decide) (by decide), fin2_contractNth_one_eq]

/-- Degree-$2$ tri-dendriform coboundary at `idxThreeOne` ($\{1\}$). -/
theorem coboundary_two_idxThreeOne {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (g : Cochain R B N 2) (b : Fin 3 → B) :
    coboundary M 2 g idxThreeOne b =
      M.lsucc (b 0) (g idxPrec ![b 1, b 2]) - g idxPrec ![T.succ (b 0) (b 1), b 2] +
        g idxSucc ![b 0, T.prec (b 1) (b 2)] - M.rprec (g idxSucc ![b 0, b 1]) (b 2) := by
  rw [coboundary_two_eval, leftCoface_two_notMem M idxPrec (by decide) (by decide),
    rightCoface_two_notMem M idxSucc (by decide) (by decide),
    innerCoface_apply, (show contractNonemptyFinset 0 idxThreeOne = idxPrec by decide),
    innerOp_of_notMem_of_mem T (by decide) (by decide), fin2_contractNth_zero_eq,
    innerCoface_apply, (show contractNonemptyFinset 1 idxThreeOne = idxSucc by decide),
    innerOp_of_mem_of_notMem T (by decide) (by decide), fin2_contractNth_one_eq]

/-- Degree-$2$ tri-dendriform coboundary at `idxThreeTwo` ($\{2\}$). -/
theorem coboundary_two_idxThreeTwo {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (g : Cochain R B N 2) (b : Fin 3 → B) :
    coboundary M 2 g idxThreeTwo b =
      M.lsucc (b 0) (g idxSucc ![b 1, b 2]) - g idxSucc ![T.totalMul (b 0) (b 1), b 2] +
        g idxSucc ![b 0, T.succ (b 1) (b 2)] - M.rsucc (g idxPrec ![b 0, b 1]) (b 2) -
        M.rsucc (g idxSucc ![b 0, b 1]) (b 2) - M.rsucc (g idxDot ![b 0, b 1]) (b 2) := by
  rw [coboundary_two_eval, leftCoface_two_notMem M idxSucc (by decide) (by decide),
    rightCoface_of_eq_singleton_last M (by decide), sum_nonemptyFinset_two, fin2_init_eq,
    innerCoface_apply, (show contractNonemptyFinset 0 idxThreeTwo = idxSucc by decide),
    innerOp_of_notMem_of_notMem T (by decide) (by decide), fin2_contractNth_zero_eq,
    innerCoface_apply, (show contractNonemptyFinset 1 idxThreeTwo = idxSucc by decide),
    innerOp_of_notMem_of_mem T (by decide) (by decide), fin2_contractNth_one_eq]
  change _ - _ + _ - (M.rsucc (g idxPrec ![b 0, b 1]) (b 2) +
    M.rsucc (g idxSucc ![b 0, b 1]) (b 2) + M.rsucc (g idxDot ![b 0, b 1]) (b 2)) = _
  abel

/-- Degree-$2$ tri-dendriform coboundary at `idxThreeZeroOne` ($\{0, 1\}$). -/
theorem coboundary_two_idxThreeZeroOne {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (g : Cochain R B N 2) (b : Fin 3 → B) :
    coboundary M 2 g idxThreeZeroOne b =
      M.ldot (b 0) (g idxPrec ![b 1, b 2]) - g idxPrec ![T.dot (b 0) (b 1), b 2] +
        g idxDot ![b 0, T.prec (b 1) (b 2)] - M.rprec (g idxDot ![b 0, b 1]) (b 2) := by
  rw [coboundary_two_eval, leftCoface_two_mem M idxPrec (by decide) (by decide) (by decide),
    rightCoface_two_notMem M idxDot (by decide) (by decide),
    innerCoface_apply, (show contractNonemptyFinset 0 idxThreeZeroOne = idxPrec by decide),
    innerOp_of_mem_of_mem T (by decide) (by decide), fin2_contractNth_zero_eq,
    innerCoface_apply, (show contractNonemptyFinset 1 idxThreeZeroOne = idxDot by decide),
    innerOp_of_mem_of_notMem T (by decide) (by decide), fin2_contractNth_one_eq]

/-- Degree-$2$ tri-dendriform coboundary at `idxThreeZeroTwo` ($\{0, 2\}$). -/
theorem coboundary_two_idxThreeZeroTwo {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (g : Cochain R B N 2) (b : Fin 3 → B) :
    coboundary M 2 g idxThreeZeroTwo b =
      M.ldot (b 0) (g idxSucc ![b 1, b 2]) - g idxDot ![T.prec (b 0) (b 1), b 2] +
        g idxDot ![b 0, T.succ (b 1) (b 2)] - M.rdot (g idxPrec ![b 0, b 1]) (b 2) := by
  rw [coboundary_two_eval, leftCoface_two_mem M idxSucc (by decide) (by decide) (by decide),
    rightCoface_two_mem M idxPrec (by decide) (by decide) (by decide),
    innerCoface_apply, (show contractNonemptyFinset 0 idxThreeZeroTwo = idxDot by decide),
    innerOp_of_mem_of_notMem T (by decide) (by decide), fin2_contractNth_zero_eq,
    innerCoface_apply, (show contractNonemptyFinset 1 idxThreeZeroTwo = idxDot by decide),
    innerOp_of_notMem_of_mem T (by decide) (by decide), fin2_contractNth_one_eq]

/-- Degree-$2$ tri-dendriform coboundary at `idxThreeOneTwo` ($\{1, 2\}$). -/
theorem coboundary_two_idxThreeOneTwo {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (g : Cochain R B N 2) (b : Fin 3 → B) :
    coboundary M 2 g idxThreeOneTwo b =
      M.lsucc (b 0) (g idxDot ![b 1, b 2]) - g idxDot ![T.succ (b 0) (b 1), b 2] +
        g idxSucc ![b 0, T.dot (b 1) (b 2)] - M.rdot (g idxSucc ![b 0, b 1]) (b 2) := by
  rw [coboundary_two_eval, leftCoface_two_notMem M idxDot (by decide) (by decide),
    rightCoface_two_mem M idxSucc (by decide) (by decide) (by decide),
    innerCoface_apply, (show contractNonemptyFinset 0 idxThreeOneTwo = idxDot by decide),
    innerOp_of_notMem_of_mem T (by decide) (by decide), fin2_contractNth_zero_eq,
    innerCoface_apply, (show contractNonemptyFinset 1 idxThreeOneTwo = idxSucc by decide),
    innerOp_of_mem_of_mem T (by decide) (by decide), fin2_contractNth_one_eq]

/-- Degree-$2$ tri-dendriform coboundary at `idxThreeUniv` ($\{0, 1, 2\}$). -/
theorem coboundary_two_idxThreeUniv {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (g : Cochain R B N 2) (b : Fin 3 → B) :
    coboundary M 2 g idxThreeUniv b =
      M.ldot (b 0) (g idxDot ![b 1, b 2]) - g idxDot ![T.dot (b 0) (b 1), b 2] +
        g idxDot ![b 0, T.dot (b 1) (b 2)] - M.rdot (g idxDot ![b 0, b 1]) (b 2) := by
  rw [coboundary_two_eval, leftCoface_two_mem M idxDot (by decide) (by decide) (by decide),
    rightCoface_two_mem M idxDot (by decide) (by decide) (by decide),
    innerCoface_apply, (show contractNonemptyFinset 0 idxThreeUniv = idxDot by decide),
    innerOp_of_mem_of_mem T (by decide) (by decide), fin2_contractNth_zero_eq,
    innerCoface_apply, (show contractNonemptyFinset 1 idxThreeUniv = idxDot by decide),
    innerOp_of_mem_of_mem T (by decide) (by decide), fin2_contractNth_one_eq]

end DegreeTwo

/-! ### 2. General-degree subset specializations of $\delta_{\mathrm{tri}}$ -/

section GeneralSubsets

/-- The nonempty initial segment $\{x \in \mathrm{Fin}(m + 1) \mid x \le k\}$ of `Fin (m + 1)`. -/
@[expose]
def initSeg (m k : ℕ) : NonemptyFinset (m + 1) :=
  ⟨Finset.univ.filter (fun x : Fin (m + 1) ↦ x.val ≤ k), ⟨0, by simp⟩⟩

theorem initSeg_def (m k : ℕ) :
    initSeg m k = ⟨Finset.univ.filter (fun x : Fin (m + 1) ↦ x.val ≤ k), ⟨0, by simp⟩⟩ := by rfl

@[simp, grind =]
theorem initSeg_val (m k : ℕ) :
    (initSeg m k).1 = Finset.univ.filter (fun x : Fin (m + 1) ↦ x.val ≤ k) := by rfl

@[grind =]
theorem mem_initSeg_iff (m k : ℕ) (x : Fin (m + 1)) :
    x ∈ (initSeg m k).1 ↔ x.val ≤ k := by simp [initSeg]

private lemma sum_fin_split_three {α : Type*} [AddCommMonoid α] {m : ℕ} (F : Fin m → α)
    {k : ℕ} (hk : k < m) :
    ∑ j : Fin m, F j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < k), F j) + F ⟨k, hk⟩ +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k < j.val), F j) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ j.val ≤ k) F]
  have hgt : Finset.univ.filter (fun j : Fin m ↦ ¬ j.val ≤ k) =
      Finset.univ.filter (fun j : Fin m ↦ k < j.val) := by ext j; simp
  rw [hgt, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun j : Fin m ↦ j.val ≤ k)) (fun j : Fin m ↦ j.val < k) F]
  have hlt : (Finset.univ.filter (fun j : Fin m ↦ j.val ≤ k)).filter (fun j : Fin m ↦ j.val < k) =
      Finset.univ.filter (fun j : Fin m ↦ j.val < k) := by ext j; simp; omega
  have heq :
      (Finset.univ.filter (fun j : Fin m ↦ j.val ≤ k)).filter (fun j : Fin m ↦ ¬ j.val < k) =
        {⟨k, hk⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hlt, heq, Finset.sum_singleton]

private lemma sum_fin_split_four {α : Type*} [AddCommMonoid α] {m : ℕ} (F : Fin m → α)
    {r : ℕ} (hr0 : 0 < r) (hrm : r < m) :
    ∑ j : Fin m, F j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < r - 1), F j) +
        F ⟨r - 1, by omega⟩ + F ⟨r, hrm⟩ +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ r < j.val), F j) := by
  rw [sum_fin_split_three F hrm]
  have hsub :
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < r), F j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < r - 1), F j) +
          F ⟨r - 1, by omega⟩ := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun j : Fin m ↦ j.val < r)) (fun j : Fin m ↦ j.val < r - 1) F]
    have hlt :
        (Finset.univ.filter (fun j : Fin m ↦ j.val < r)).filter (fun j : Fin m ↦ j.val < r - 1) =
          Finset.univ.filter (fun j : Fin m ↦ j.val < r - 1) := by ext j; simp; omega
    have heq :
        (Finset.univ.filter (fun j : Fin m ↦ j.val < r)).filter
            (fun j : Fin m ↦ ¬ j.val < r - 1) =
          {⟨r - 1, by omega⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hlt, heq, Finset.sum_singleton]
  rw [hsub]

private lemma sum_filter_gt_one_eq_sum_succ_succ {α : Type*} [AddCommGroup α] {n : ℕ}
    (F : Fin (n + 2) → α) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) ↦ 1 < j.val), F j) =
      ∑ k : Fin n, F k.succ.succ := by
  have h1 : ∑ j : Fin (n + 2), F j = F 0 + (F 1 + ∑ k : Fin n, F k.succ.succ) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; rfl
  have h2 := sum_fin_split_three F (show 1 < n + 2 by omega)
  have hf0 : Finset.univ.filter (fun j : Fin (n + 2) ↦ j.val < 1) = {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_zero]
    omega
  have h1eq : (⟨1, by omega⟩ : Fin (n + 2)) = 1 := rfl
  rw [hf0, Finset.sum_singleton, h1eq, add_assoc] at h2
  exact add_left_cancel (add_left_cancel (h2.symm.trans h1))

variable {R B N : Type*} [CommSemiring R] [AddCommMonoid B] [Module R B]
  [AddCommGroup N] [Module R N]

/-- General-$n$ subset specialization of $\delta_{\mathrm{tri}}^{n+1}$ at the singleton `{0}`. -/
theorem coboundary_singleton_zero {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ)
    (g : Cochain R B N (n + 1)) (b : Fin (n + 2) → B) :
    let I0 : NonemptyFinset (n + 1) := ⟨{0}, Finset.singleton_nonempty 0⟩
    coboundary M (n + 1) g ⟨{0}, Finset.singleton_nonempty 0⟩ b =
      (∑ I' : NonemptyFinset (n + 1), M.lprec (b 0) (g I' (Fin.tail b))) -
        g I0 (Fin.contractNth (0 : Fin (n + 1)).castSucc (fun x y ↦ T.prec x y) b) +
        (∑ k : Fin n,
          (-1 : ℤ) ^ ((k : ℕ) + 2) •
            g I0 (Fin.contractNth k.succ.castSucc (fun x y ↦ T.totalMul x y) b)) +
        (-1 : ℤ) ^ (n + 2) • M.rprec (g I0 (Fin.init b)) (b (Fin.last (n + 1))) := by
  intro I0
  let K0 : NonemptyFinset (n + 2) := ⟨{0}, Finset.singleton_nonempty 0⟩
  change coboundary M (n + 1) g K0 b = _
  rw [coboundary_apply_apply, leftCoface_of_eq_singleton_zero M rfl, Fin.sum_univ_succ]
  have hc_all (j : Fin (n + 1)) : contractNonemptyFinset j K0 = I0 := by
    apply Subtype.ext
    simp only [contractNonemptyFinset_val, K0, Finset.image_singleton, I0]
    rfl
  have h0 : innerCoface T K0 0 g b =
      g I0 (Fin.contractNth (0 : Fin (n + 1)).castSucc (fun x y ↦ T.prec x y) b) := by
    rw [innerCoface_apply, hc_all 0, innerOp_of_mem_of_notMem T (by simp [K0]) (by simp [K0])]
  have hsucc (k : Fin n) :
      innerCoface T K0 k.succ g b =
        g I0 (Fin.contractNth k.succ.castSucc (fun x y ↦ T.totalMul x y) b) := by
    rw [innerCoface_apply, hc_all k.succ, innerOp_of_notMem_of_notMem T]
    · simp only [K0, Finset.mem_singleton]; exact Fin.ext_iff.not.mpr (by simp)
    · simp [K0]
  have hlast_notMem : Fin.last (n + 1) ∉ K0.1 := by
    simp only [K0, Finset.mem_singleton]; exact Fin.last_pos.ne'
  have hright : rightCoface M K0 g b = M.rprec (g I0 (Fin.init b)) (b (Fin.last (n + 1))) := by
    rw [rightCoface_of_last_notMem M hlast_notMem]
    have hp : (⟨K0.1.preimage Fin.castSucc (Fin.castSucc_injective (n + 1)).injOn,
        preimage_castSucc_nonempty (fun h ↦ hlast_notMem (h ▸ Finset.mem_singleton_self _))⟩ :
        NonemptyFinset (n + 1)) = I0 := by
      apply Subtype.ext; ext x
      simp only [Finset.mem_preimage, K0, Finset.mem_singleton, I0]
      exact ⟨fun hx ↦ Fin.castSucc_eq_zero_iff.mp hx, fun hx ↦ by simp [hx]⟩
    rw [hp]
  rw [h0, hright]
  simp only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul, Fin.val_succ, hsucc]
  abel

/-- Sharp general-$n$ subset specialization of $\delta_{\mathrm{tri}}^{n+1}$ at an interior
singleton `{r}` (`0 < r.val` and `r.val < n + 1`), with single outer coface terms. -/
theorem coboundary_singleton_interior {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ)
    {r : Fin (n + 2)} (hr0 : 0 < r.val) (hrlast : r.val < n + 1)
    (g : Cochain R B N (n + 1)) (b : Fin (n + 2) → B) :
    let rPrev : Fin (n + 1) := ⟨r.val - 1, by omega⟩
    let rCurr : Fin (n + 1) := ⟨r.val, hrlast⟩
    let IrPrev : NonemptyFinset (n + 1) := ⟨{rPrev}, Finset.singleton_nonempty _⟩
    let IrCurr : NonemptyFinset (n + 1) := ⟨{rCurr}, Finset.singleton_nonempty _⟩
    coboundary M (n + 1) g ⟨{r}, Finset.singleton_nonempty r⟩ b =
      M.lsucc (b 0) (g IrPrev (Fin.tail b)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val < r.val - 1),
          (-1 : ℤ) ^ ((j : ℕ) + 1) •
            g IrPrev (Fin.contractNth j.castSucc (fun x y ↦ T.totalMul x y) b)) +
        (-1 : ℤ) ^ (r : ℕ) •
          g IrPrev (Fin.contractNth rPrev.castSucc (fun x y ↦ T.succ x y) b) +
        (-1 : ℤ) ^ ((r : ℕ) + 1) •
          g IrCurr (Fin.contractNth rCurr.castSucc (fun x y ↦ T.prec x y) b) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ r.val < j.val),
          (-1 : ℤ) ^ ((j : ℕ) + 1) •
            g IrCurr (Fin.contractNth j.castSucc (fun x y ↦ T.totalMul x y) b)) +
        (-1 : ℤ) ^ (n + 2) • M.rprec (g IrCurr (Fin.init b)) (b (Fin.last (n + 1))) := by
  intro rPrev rCurr IrPrev IrCurr
  let Kr : NonemptyFinset (n + 2) := ⟨{r}, Finset.singleton_nonempty r⟩
  change coboundary M (n + 1) g Kr b = _
  rw [coboundary_apply_apply, sum_fin_split_four _ hr0 hrlast]
  have h0_notMem : (0 : Fin (n + 2)) ∉ Kr.1 := by
    simp only [Kr, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]; omega
  have hleft : leftCoface M Kr g b = M.lsucc (b 0) (g IrPrev (Fin.tail b)) := by
    rw [leftCoface_of_zero_notMem M h0_notMem]
    have hp : (⟨Kr.1.preimage Fin.succ (Fin.succ_injective (n + 1)).injOn,
        preimage_succ_nonempty (fun h ↦ h0_notMem (h ▸ Finset.mem_singleton_self 0))⟩ :
        NonemptyFinset (n + 1)) = IrPrev := by
      apply Subtype.ext; ext x
      simp only [Finset.mem_preimage, Kr, Finset.mem_singleton, IrPrev, Fin.ext_iff, Fin.val_succ,
        rPrev]
      omega
    rw [hp]
  have hc_lt {j : Fin (n + 1)} (hj : j.val < r.val) : contractNonemptyFinset j Kr = IrPrev := by
    apply Subtype.ext; simp only [contractNonemptyFinset_val, Kr, Finset.image_singleton, IrPrev]
    exact congrArg singleton (Fin.ext (by simp [contractIdx_val_of_gt j hj, rPrev]))
  have hc_ge {j : Fin (n + 1)} (hj : r.val ≤ j.val) : contractNonemptyFinset j Kr = IrCurr := by
    apply Subtype.ext; simp only [contractNonemptyFinset_val, Kr, Finset.image_singleton, IrCurr]
    exact congrArg singleton (Fin.ext (by simp [contractIdx_val_of_le j hj, rCurr]))
  have hsum_lt :=
    Finset.sum_congr (s₁ := Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val < r.val - 1))
      rfl fun j hj ↦ by
        have hjlt : j.val < r.val - 1 := (Finset.mem_filter.mp hj).2
        have hin : innerCoface T Kr j g b =
            g IrPrev (Fin.contractNth j.castSucc (fun x y ↦ T.totalMul x y) b) := by
          rw [innerCoface_apply, hc_lt (by omega), innerOp_of_notMem_of_notMem T]
          · simp only [Kr, Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc]; omega
          · simp only [Kr, Finset.mem_singleton, Fin.ext_iff, Fin.val_succ]; omega
        exact congrArg ((-1 : ℤ) ^ ((j : ℕ) + 1) • ·) hin
  have hin_prev :
      (-1 : ℤ) ^ (((⟨r.val - 1, by omega⟩ : Fin (n + 1)) : ℕ) + 1) •
          innerCoface T Kr ⟨r.val - 1, by omega⟩ g b =
        (-1 : ℤ) ^ (r : ℕ) •
          g IrPrev (Fin.contractNth rPrev.castSucc (fun x y ↦ T.succ x y) b) := by
    change (-1 : ℤ) ^ ((r.val - 1) + 1) • innerCoface T Kr rPrev g b = _
    rw [(show r.val - 1 + 1 = r.val by omega), innerCoface_apply,
      hc_lt (show r.val - 1 < r.val by omega), innerOp_of_notMem_of_mem T]
    · simp only [Kr, Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc, rPrev]; omega
    · simp only [Kr, Finset.mem_singleton, Fin.ext_iff, Fin.val_succ, rPrev]; omega
  have hin_curr :
      (-1 : ℤ) ^ (((⟨r.val, hrlast⟩ : Fin (n + 1)) : ℕ) + 1) •
          innerCoface T Kr ⟨r.val, hrlast⟩ g b =
        (-1 : ℤ) ^ ((r : ℕ) + 1) •
          g IrCurr (Fin.contractNth rCurr.castSucc (fun x y ↦ T.prec x y) b) := by
    change (-1 : ℤ) ^ ((r : ℕ) + 1) • innerCoface T Kr rCurr g b = _
    rw [innerCoface_apply, hc_ge (le_refl r.val), innerOp_of_mem_of_notMem T (by simp [Kr, rCurr])]
    simp only [Kr, Finset.mem_singleton, Fin.ext_iff, Fin.val_succ, rCurr]; omega
  have hsum_gt :=
    Finset.sum_congr (s₁ := Finset.univ.filter (fun j : Fin (n + 1) ↦ r.val < j.val))
      rfl fun j hj ↦ by
        have hjgt : r.val < j.val := (Finset.mem_filter.mp hj).2
        have hin : innerCoface T Kr j g b =
            g IrCurr (Fin.contractNth j.castSucc (fun x y ↦ T.totalMul x y) b) := by
          rw [innerCoface_apply, hc_ge (le_of_lt hjgt), innerOp_of_notMem_of_notMem T]
          · simp only [Kr, Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc]; omega
          · simp only [Kr, Finset.mem_singleton, Fin.ext_iff, Fin.val_succ]; omega
        exact congrArg ((-1 : ℤ) ^ ((j : ℕ) + 1) • ·) hin
  have hlast_notMem : Fin.last (n + 1) ∉ Kr.1 := by
    simp only [Kr, Finset.mem_singleton, Fin.ext_iff, Fin.val_last]; omega
  have hright : rightCoface M Kr g b = M.rprec (g IrCurr (Fin.init b)) (b (Fin.last (n + 1))) := by
    rw [rightCoface_of_last_notMem M hlast_notMem]
    have hp : (⟨Kr.1.preimage Fin.castSucc (Fin.castSucc_injective (n + 1)).injOn,
        preimage_castSucc_nonempty (fun h ↦ hlast_notMem (h ▸ Finset.mem_singleton_self _))⟩ :
        NonemptyFinset (n + 1)) = IrCurr := by
      apply Subtype.ext; ext x
      simp only [Finset.mem_preimage, Kr, Finset.mem_singleton, IrCurr, Fin.ext_iff,
        Fin.val_castSucc, rCurr]
    rw [hp]
  rw [hleft, hsum_lt, hin_prev, hin_curr, hsum_gt, hright]
  abel

/-- General-$n$ subset specialization of $\delta_{\mathrm{tri}}^{n+2}$ at the singleton `{1}`. -/
theorem coboundary_singleton_one {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ)
    (g : Cochain R B N (n + 2)) (b : Fin (n + 3) → B) :
    let I0 : NonemptyFinset (n + 2) := ⟨{0}, Finset.singleton_nonempty 0⟩
    let I1 : NonemptyFinset (n + 2) := ⟨{1}, Finset.singleton_nonempty 1⟩
    coboundary M (n + 2) g ⟨{1}, Finset.singleton_nonempty 1⟩ b =
      M.lsucc (b 0) (g I0 (Fin.tail b)) -
        g I0 (Fin.contractNth (0 : Fin (n + 2)).castSucc (fun x y ↦ T.succ x y) b) +
        g I1 (Fin.contractNth (1 : Fin (n + 2)).castSucc (fun x y ↦ T.prec x y) b) +
        (∑ k : Fin n,
          (-1 : ℤ) ^ ((k : ℕ) + 3) •
            g I1 (Fin.contractNth k.succ.succ.castSucc (fun x y ↦ T.totalMul x y) b)) +
        (-1 : ℤ) ^ (n + 3) • M.rprec (g I1 (Fin.init b)) (b (Fin.last (n + 2))) := by
  intro I0 I1
  have hr0 : 0 < ((1 : Fin (n + 3)) : ℕ) := by simp
  have hrlast : ((1 : Fin (n + 3)) : ℕ) < n + 2 := by simp
  have h := coboundary_singleton_interior M (n + 1) hr0 hrlast g b
  dsimp only at h
  have hr1 : ((1 : Fin (n + 3)) : ℕ) = 1 := by simp
  have hp0 : (⟨(1 : Fin (n + 3)).val - 1, by omega⟩ : Fin (n + 2)) = 0 := by ext; simp
  have hp1 : (⟨(1 : Fin (n + 3)).val, hrlast⟩ : Fin (n + 2)) = 1 := by ext; simp
  have hI0 :
      (⟨{⟨(1 : Fin (n + 3)).val - 1, by omega⟩}, Finset.singleton_nonempty _⟩ :
        NonemptyFinset (n + 2)) = I0 := by apply Subtype.ext; simp [I0]
  have hI1 :
      (⟨{⟨(1 : Fin (n + 3)).val, hrlast⟩}, Finset.singleton_nonempty _⟩ :
        NonemptyFinset (n + 2)) = I1 := by apply Subtype.ext; simp [I1]
  rw [h, hI0, hI1, hp0, hp1]
  simp only [hr1, Nat.sub_self, not_lt_zero, Finset.filter_false, Finset.sum_empty, pow_one,
    neg_one_zsmul, Nat.reduceAdd, (show (-1 : ℤ) ^ 2 = 1 by decide), one_zsmul,
    sum_filter_gt_one_eq_sum_succ_succ, Fin.val_succ,
    (show ∀ m : ℕ, m + 1 + 1 + 1 = m + 3 by intro m; ring)]
  abel

/-- General-$n$ subset specialization of $\delta_{\mathrm{tri}}^{n+1}$ at the last singleton
`{Fin.last (n + 1)}`. -/
theorem coboundary_singleton_last {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ)
    (g : Cochain R B N (n + 1)) (b : Fin (n + 2) → B) :
    let Ilast : NonemptyFinset (n + 1) := ⟨{Fin.last n}, Finset.singleton_nonempty (Fin.last n)⟩
    coboundary M (n + 1) g ⟨{Fin.last (n + 1)}, Finset.singleton_nonempty _⟩ b =
      M.lsucc (b 0) (g Ilast (Fin.tail b)) +
        (∑ k : Fin n,
          (-1 : ℤ) ^ ((k : ℕ) + 1) •
            g Ilast (Fin.contractNth k.castSucc.castSucc (fun x y ↦ T.totalMul x y) b)) +
        (-1 : ℤ) ^ (n + 1) •
          g Ilast (Fin.contractNth (Fin.last n).castSucc (fun x y ↦ T.succ x y) b) +
        (-1 : ℤ) ^ (n + 2) •
          ∑ I'' : NonemptyFinset (n + 1), M.rsucc (g I'' (Fin.init b)) (b (Fin.last (n + 1))) := by
  intro Ilast
  let Klast : NonemptyFinset (n + 2) := ⟨{Fin.last (n + 1)}, Finset.singleton_nonempty _⟩
  change coboundary M (n + 1) g Klast b = _
  rw [coboundary_apply_apply, rightCoface_of_eq_singleton_last M rfl, Fin.sum_univ_castSucc]
  have h0_notMem : (0 : Fin (n + 2)) ∉ Klast.1 := by
    simp only [Klast, Finset.mem_singleton]; exact Fin.last_pos.ne
  have hleft : leftCoface M Klast g b = M.lsucc (b 0) (g Ilast (Fin.tail b)) := by
    rw [leftCoface_of_zero_notMem M h0_notMem]
    have hp : (⟨Klast.1.preimage Fin.succ (Fin.succ_injective (n + 1)).injOn,
        preimage_succ_nonempty (fun h ↦ h0_notMem (h ▸ Finset.mem_singleton_self 0))⟩ :
        NonemptyFinset (n + 1)) = Ilast := by
      apply Subtype.ext; ext x
      simp only [Finset.mem_preimage, Klast, Finset.mem_singleton, Ilast, ← Fin.succ_last]
      exact (Fin.succ_injective _).eq_iff
    rw [hp]
  have hc_all (j : Fin (n + 1)) : contractNonemptyFinset j Klast = Ilast := by
    apply Subtype.ext
    simp only [contractNonemptyFinset_val, Klast, Finset.image_singleton, Ilast]
    congr 1; ext; simp [contractIdx_def, Nat.not_le_of_gt j.2]
  have hcast (k : Fin n) :
      innerCoface T Klast k.castSucc g b =
        g Ilast (Fin.contractNth k.castSucc.castSucc (fun x y ↦ T.totalMul x y) b) := by
    rw [innerCoface_apply, hc_all k.castSucc, innerOp_of_notMem_of_notMem T]
    · simp only [Klast, Finset.mem_singleton]; exact (Fin.castSucc_lt_last _).ne
    · simp only [Klast, Finset.mem_singleton]; rw [← Fin.succ_last]
      exact fun h ↦ (Fin.castSucc_lt_last k).ne (Fin.succ_injective _ h)
  have hlast_inner :
      innerCoface T Klast (Fin.last n) g b =
        g Ilast (Fin.contractNth (Fin.last n).castSucc (fun x y ↦ T.succ x y) b) := by
    rw [innerCoface_apply, hc_all (Fin.last n), innerOp_of_notMem_of_mem T]
    · simp only [Klast, Finset.mem_singleton]; exact (Fin.castSucc_lt_last _).ne
    · simp only [Klast, Finset.mem_singleton, Fin.succ_last]
  rw [hleft, hlast_inner]
  simp only [Fin.val_castSucc, Fin.val_last, hcast]
  abel

/-- Sharp general-$n$ subset specialization of $\delta_{\mathrm{tri}}^{n+1}$ at a proper initial
segment `initSeg (n + 1) k` ($\{0, \dots, k\}$ with `1 ≤ k` and `k < n + 1`), where the
$\prec$-contraction at position `k` evaluates `g` at `initSeg n k` rather than `initSeg n (k - 1)`.
-/
theorem coboundary_initial_segment {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n + 1)
    (g : Cochain R B N (n + 1)) (b : Fin (n + 2) → B) :
    let Iprev := initSeg n (k - 1)
    let Icurr := initSeg n k
    coboundary M (n + 1) g (initSeg (n + 1) k) b =
      M.ldot (b 0) (g Iprev (Fin.tail b)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val < k),
          (-1 : ℤ) ^ ((j : ℕ) + 1) •
            g Iprev (Fin.contractNth j.castSucc (fun x y ↦ T.dot x y) b)) +
        (-1 : ℤ) ^ (k + 1) •
          g Icurr (Fin.contractNth (⟨k, hkn⟩ : Fin (n + 1)).castSucc (fun x y ↦ T.prec x y) b) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ k < j.val),
          (-1 : ℤ) ^ ((j : ℕ) + 1) •
            g Icurr (Fin.contractNth j.castSucc (fun x y ↦ T.totalMul x y) b)) +
        (-1 : ℤ) ^ (n + 2) • M.rprec (g Icurr (Fin.init b)) (b (Fin.last (n + 1))) := by
  intro Iprev Icurr
  let Kseg := initSeg (n + 1) k
  change coboundary M (n + 1) g Kseg b = _
  rw [coboundary_apply_apply, sum_fin_split_three _ hkn]
  have h0_mem : (0 : Fin (n + 2)) ∈ Kseg.1 := by simp [Kseg]
  have hne_zero : Kseg.1 ≠ {0} := by
    intro h
    have h1 : (⟨1, by omega⟩ : Fin (n + 2)) ∈ ({0} : Finset (Fin (n + 2))) :=
      h ▸ (by simp [Kseg, hk1])
    exact absurd (Finset.mem_singleton.mp h1) (by simp)
  have hleft : leftCoface M Kseg g b = M.ldot (b 0) (g Iprev (Fin.tail b)) := by
    rw [leftCoface_of_zero_mem_of_ne M h0_mem hne_zero]
    have hp : (⟨Kseg.1.preimage Fin.succ (Fin.succ_injective (n + 1)).injOn,
        preimage_succ_nonempty hne_zero⟩ : NonemptyFinset (n + 1)) = Iprev := by
      apply Subtype.ext; ext x
      simp only [Finset.mem_preimage, Kseg, mem_initSeg_iff, Fin.val_succ, Iprev]
      omega
    rw [hp]
  have hc_lt {j : Fin (n + 1)} (hj : j.val < k) : contractNonemptyFinset j Kseg = Iprev := by
    apply Subtype.ext; ext s
    by_cases hsj : s = j
    · subst hsj; rw [mem_contractNonemptyFinset_self_iff]
      simp only [Kseg, mem_initSeg_iff, Fin.val_castSucc, Fin.val_succ, Iprev]; omega
    · rw [mem_contractNonemptyFinset_of_ne_iff j Kseg hsj]
      simp only [Kseg, mem_initSeg_iff, Iprev]
      by_cases hslt : s.castSucc < j.succ
      · rw [Fin.succAbove_of_castSucc_lt _ _ hslt, Fin.val_castSucc]
        have hsle : s.val ≤ j.val := by simpa [Fin.lt_def] using hslt
        omega
      · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hslt), Fin.val_succ]; omega
  have hc_ge {j : Fin (n + 1)} (hj : k ≤ j.val) : contractNonemptyFinset j Kseg = Icurr := by
    apply Subtype.ext; ext s
    by_cases hsj : s = j
    · subst hsj; rw [mem_contractNonemptyFinset_self_iff]
      simp only [Kseg, mem_initSeg_iff, Fin.val_castSucc, Fin.val_succ, Icurr]; omega
    · rw [mem_contractNonemptyFinset_of_ne_iff j Kseg hsj]
      simp only [Kseg, mem_initSeg_iff, Icurr]
      by_cases hslt : s.castSucc < j.succ
      · rw [Fin.succAbove_of_castSucc_lt _ _ hslt, Fin.val_castSucc]
      · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hslt), Fin.val_succ]
        have hsge : j.val + 1 ≤ s.val := by simpa [Fin.le_def] using not_lt.mp hslt
        omega
  have hsum_lt :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val < k),
        (-1 : ℤ) ^ ((j : ℕ) + 1) • innerCoface T Kseg j g b) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val < k),
        (-1 : ℤ) ^ ((j : ℕ) + 1) •
          g Iprev (Fin.contractNth j.castSucc (fun x y ↦ T.dot x y) b) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j.val < k := (Finset.mem_filter.mp hj).2
    rw [innerCoface_apply, hc_lt hjlt, innerOp_of_mem_of_mem T]
    · simp only [Kseg, mem_initSeg_iff, Fin.val_castSucc]; omega
    · simp only [Kseg, mem_initSeg_iff, Fin.val_succ]; omega
  have hin_curr :
      (-1 : ℤ) ^ (((⟨k, hkn⟩ : Fin (n + 1)) : ℕ) + 1) • innerCoface T Kseg ⟨k, hkn⟩ g b =
        (-1 : ℤ) ^ (k + 1) •
          g Icurr (Fin.contractNth (⟨k, hkn⟩ : Fin (n + 1)).castSucc (fun x y ↦ T.prec x y) b) := by
    change (-1 : ℤ) ^ (k + 1) • innerCoface T Kseg ⟨k, hkn⟩ g b = _
    rw [innerCoface_apply, hc_ge (le_refl k), innerOp_of_mem_of_notMem T (by simp [Kseg])
      (by simp [Kseg])]
  have hsum_gt :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ k < j.val),
        (-1 : ℤ) ^ ((j : ℕ) + 1) • innerCoface T Kseg j g b) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ k < j.val),
        (-1 : ℤ) ^ ((j : ℕ) + 1) •
          g Icurr (Fin.contractNth j.castSucc (fun x y ↦ T.totalMul x y) b) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjgt : k < j.val := (Finset.mem_filter.mp hj).2
    rw [innerCoface_apply, hc_ge (le_of_lt hjgt), innerOp_of_notMem_of_notMem T]
    · simp only [Kseg, mem_initSeg_iff, Fin.val_castSucc]; omega
    · simp only [Kseg, mem_initSeg_iff, Fin.val_succ]; omega
  have hlast_notMem : Fin.last (n + 1) ∉ Kseg.1 := by
    simp only [Kseg, mem_initSeg_iff, Fin.val_last]; omega
  have hright : rightCoface M Kseg g b = M.rprec (g Icurr (Fin.init b)) (b (Fin.last (n + 1))) := by
    rw [rightCoface_of_last_notMem M hlast_notMem]
    have hp : (⟨Kseg.1.preimage Fin.castSucc (Fin.castSucc_injective (n + 1)).injOn,
        preimage_castSucc_nonempty (fun h ↦ hlast_notMem (h ▸ Finset.mem_singleton_self _))⟩ :
        NonemptyFinset (n + 1)) = Icurr := by
      apply Subtype.ext; ext x; simp [Kseg, Icurr]
    rw [hp]
  rw [hleft, hsum_lt, hin_curr, hsum_gt, hright]
  abel

/-- General-$n$ subset specialization of $\delta_{\mathrm{tri}}^{n+2}$ at the pair `{0, 1}`. -/
theorem coboundary_pair_zero_one {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ)
    (g : Cochain R B N (n + 2)) (b : Fin (n + 3) → B) :
    let I0 : NonemptyFinset (n + 2) := ⟨{0}, Finset.singleton_nonempty 0⟩
    let I01 : NonemptyFinset (n + 2) := ⟨{0, 1}, ⟨0, by simp⟩⟩
    coboundary M (n + 2) g ⟨{0, 1}, ⟨0, by simp⟩⟩ b =
      M.ldot (b 0) (g I0 (Fin.tail b)) -
        g I0 (Fin.contractNth (0 : Fin (n + 2)).castSucc (fun x y ↦ T.dot x y) b) +
        g I01 (Fin.contractNth (1 : Fin (n + 2)).castSucc (fun x y ↦ T.prec x y) b) +
        (∑ k : Fin n,
          (-1 : ℤ) ^ ((k : ℕ) + 3) •
            g I01 (Fin.contractNth k.succ.succ.castSucc (fun x y ↦ T.totalMul x y) b)) +
        (-1 : ℤ) ^ (n + 3) • M.rprec (g I01 (Fin.init b)) (b (Fin.last (n + 2))) := by
  intro I0 I01
  have hK : (⟨{0, 1}, ⟨0, by simp⟩⟩ : NonemptyFinset (n + 3)) = initSeg (n + 2) 1 := by
    apply Subtype.ext; ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_initSeg_iff, Fin.ext_iff, Fin.val_zero,
      Fin.val_one]
    omega
  have hI0 : initSeg (n + 1) 0 = I0 := by
    apply Subtype.ext; ext x
    simp only [mem_initSeg_iff, I0, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
    omega
  have hI01 : initSeg (n + 1) 1 = I01 := by
    apply Subtype.ext; ext x
    simp only [mem_initSeg_iff, I01, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_zero, Fin.val_one]
    omega
  have hflt : Finset.univ.filter (fun j : Fin (n + 2) ↦ j.val < 1) = {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_zero]
    omega
  have h := coboundary_initial_segment M (n + 1) (k := 1) (le_refl 1) (by omega) g b
  dsimp only at h
  have h1eq : (⟨1, by omega⟩ : Fin (n + 2)) = 1 := rfl
  rw [hK, h, hI0, hI01, hflt, Finset.sum_singleton, h1eq]
  simp only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul, Nat.reduceAdd,
    (show (-1 : ℤ) ^ 2 = 1 by decide), one_zsmul, sum_filter_gt_one_eq_sum_succ_succ, Fin.val_succ,
    (show ∀ m : ℕ, m + 1 + 1 + 1 = m + 3 by intro m; ring)]
  abel

/-- Sharp general-$n$ subset specialization of $\delta_{\mathrm{tri}}^{n+3}$ at the initial triple
`initSeg (n + 3) 2` ($\{0, 1, 2\}$), specializing `coboundary_initial_segment` at `k = 2`. -/
theorem coboundary_triple_zero_one_two {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ)
    (g : Cochain R B N (n + 3)) (b : Fin (n + 4) → B) :
    let I01 := initSeg (n + 2) 1
    let I012 := initSeg (n + 2) 2
    coboundary M (n + 3) g (initSeg (n + 3) 2) b =
      M.ldot (b 0) (g I01 (Fin.tail b)) -
        g I01 (Fin.contractNth (0 : Fin (n + 3)).castSucc (fun x y ↦ T.dot x y) b) +
        g I01 (Fin.contractNth (1 : Fin (n + 3)).castSucc (fun x y ↦ T.dot x y) b) -
        g I012 (Fin.contractNth (2 : Fin (n + 3)).castSucc (fun x y ↦ T.prec x y) b) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 3) ↦ 2 < j.val),
          (-1 : ℤ) ^ ((j : ℕ) + 1) •
            g I012 (Fin.contractNth j.castSucc (fun x y ↦ T.totalMul x y) b)) +
        (-1 : ℤ) ^ (n + 4) • M.rprec (g I012 (Fin.init b)) (b (Fin.last (n + 3))) := by
  intro I01 I012
  have hseg := coboundary_initial_segment M (n + 2) (k := 2) (by omega) (by omega) g b
  dsimp only at hseg
  have hfilt : Finset.univ.filter (fun j : Fin (n + 3) ↦ j.val < 2) = {0, 1} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_one]
    omega
  have h0ne1 : (0 : Fin (n + 3)) ≠ 1 := by simp
  have h2eq : (⟨2, by omega⟩ : Fin (n + 3)) = (2 : Fin (n + 3)) := by
    ext; simp [Nat.mod_eq_of_lt (show 2 < n + 3 by omega)]
  rw [hseg, hfilt, Finset.sum_pair h0ne1, h2eq]
  simp only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul, Fin.val_one, Nat.reduceAdd,
    (show (-1 : ℤ) ^ 2 = 1 by decide), one_zsmul, (show (-1 : ℤ) ^ 3 = -1 by decide)]
  abel

/-- General-$n$ subset specialization of $\delta_{\mathrm{tri}}^{n+1}$ at `Finset.univ`. -/
theorem coboundary_univ {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ)
    (g : Cochain R B N (n + 1)) (b : Fin (n + 2) → B) :
    let Iuniv : NonemptyFinset (n + 1) := ⟨Finset.univ, Finset.univ_nonempty⟩
    coboundary M (n + 1) g ⟨Finset.univ, Finset.univ_nonempty⟩ b =
      M.ldot (b 0) (g Iuniv (Fin.tail b)) +
        (∑ j : Fin (n + 1),
          (-1 : ℤ) ^ ((j : ℕ) + 1) •
            g Iuniv (Fin.contractNth j.castSucc (fun x y ↦ T.dot x y) b)) +
        (-1 : ℤ) ^ (n + 2) • M.rdot (g Iuniv (Fin.init b)) (b (Fin.last (n + 1))) := by
  intro Iuniv
  let Kuniv : NonemptyFinset (n + 2) := ⟨Finset.univ, Finset.univ_nonempty⟩
  change coboundary M (n + 1) g Kuniv b = _
  rw [coboundary_apply_apply]
  have huniv_ne_zero : Kuniv.1 ≠ {0} := by
    intro h
    have h1 : Fin.last (n + 1) ∈ ({0} : Finset (Fin (n + 2))) := h ▸ Finset.mem_univ _
    exact Fin.last_pos.ne' (Finset.mem_singleton.mp h1)
  have huniv_ne_last : Kuniv.1 ≠ {Fin.last (n + 1)} := by
    intro h
    have h0 : (0 : Fin (n + 2)) ∈ ({Fin.last (n + 1)} : Finset (Fin (n + 2))) :=
      h ▸ Finset.mem_univ _
    exact Fin.last_pos.ne (Finset.mem_singleton.mp h0)
  have hleft : leftCoface M Kuniv g b = M.ldot (b 0) (g Iuniv (Fin.tail b)) := by
    rw [leftCoface_of_zero_mem_of_ne M (Finset.mem_univ 0) huniv_ne_zero]
    have hp : (⟨Kuniv.1.preimage Fin.succ (Fin.succ_injective (n + 1)).injOn,
        preimage_succ_nonempty huniv_ne_zero⟩ : NonemptyFinset (n + 1)) = Iuniv := by
      apply Subtype.ext; ext x; simp [Kuniv, Iuniv]
    rw [hp]
  have hc_univ (j : Fin (n + 1)) : contractNonemptyFinset j Kuniv = Iuniv := by
    apply Subtype.ext; ext s
    simp only [contractNonemptyFinset_val, Kuniv, Finset.mem_image, Finset.mem_univ, true_and,
      Iuniv, iff_true]
    exact ⟨j.succ.succAbove s, contractIdx_succAbove j s⟩
  have hinner (j : Fin (n + 1)) :
      innerCoface T Kuniv j g b =
        g Iuniv (Fin.contractNth j.castSucc (fun x y ↦ T.dot x y) b) := by
    rw [innerCoface_apply, hc_univ j,
      innerOp_of_mem_of_mem T (Finset.mem_univ _) (Finset.mem_univ _)]
  have hright : rightCoface M Kuniv g b =
      M.rdot (g Iuniv (Fin.init b)) (b (Fin.last (n + 1))) := by
    rw [rightCoface_of_last_mem_of_ne M (Finset.mem_univ _) huniv_ne_last]
    have hp : (⟨Kuniv.1.preimage Fin.castSucc (Fin.castSucc_injective (n + 1)).injOn,
        preimage_castSucc_nonempty huniv_ne_last⟩ : NonemptyFinset (n + 1)) = Iuniv := by
      apply Subtype.ext; ext x; simp [Kuniv, Iuniv]
    rw [hp]
  rw [hleft, hright]
  simp only [hinner]

end GeneralSubsets

/-! ### 3. Concrete `ℚ`-linear counterexamples on `oneDimExample ℚ` for errata verification -/

section Counterexamples

/-- Standard $3$-multilinear map on `Fin 1 → R` sending `(b₀, b₁, b₂)` to
`(b₀ 0 * (b₁ 0 * (b₂ 0 * 1))) • oneDimBasisVec R`, taking `oneDimBasisVec R` at `(e, e, e)`. -/
def oneDimBasisTrilinear (R : Type*) [CommRing R] :
    MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ (Fin 1 → R)) (Fin 1 → R) :=
  (LinearMap.toSpanSingleton R (Fin 1 → R) (oneDimBasisVec R)).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin R 3 R).compLinearMap fun _ ↦ LinearMap.proj (0 : Fin 1))

theorem oneDimBasisTrilinear_def (R : Type*) [CommRing R] :
    oneDimBasisTrilinear R =
      (LinearMap.toSpanSingleton R (Fin 1 → R) (oneDimBasisVec R)).compMultilinearMap
        ((MultilinearMap.mkPiAlgebraFin R 3 R).compLinearMap fun _ ↦ LinearMap.proj (0 : Fin 1)) :=
  by rfl

@[simp, grind =]
theorem oneDimBasisTrilinear_apply (R : Type*) [CommRing R] (b : Fin 3 → (Fin 1 → R)) :
    oneDimBasisTrilinear R b = (b 0 0 * (b 1 0 * (b 2 0 * 1))) • oneDimBasisVec R := by
  simp [oneDimBasisTrilinear_def, List.ofFn_succ]

@[grind =]
theorem oneDimBasisTrilinear_const_basis (R : Type*) [CommRing R] :
    oneDimBasisTrilinear R (fun _ ↦ oneDimBasisVec R) = oneDimBasisVec R := by simp

private lemma contractNth_const_eq {α : Type*} (j : Fin 3) {op : α → α → α} {e : α}
    (hop : op e e = e) :
    Fin.contractNth j.castSucc op (fun _ : Fin 4 ↦ e) = fun _ : Fin 3 ↦ e := by
  funext i; fin_cases i <;> fin_cases j <;> simp [Fin.contractNth, hop]

/-- The interior singleton `{2}` in `NonemptyFinset 4`. -/
@[expose]
def idxFourTwo : NonemptyFinset 4 := ⟨{2}, Finset.singleton_nonempty 2⟩

theorem idxFourTwo_def : idxFourTwo = ⟨{2}, Finset.singleton_nonempty 2⟩ := by rfl
@[simp, grind =] theorem idxFourTwo_val : idxFourTwo.1 = ({2} : Finset (Fin 4)) := by rfl

/-- The initial-segment subset `{0, 1, 2}` in `NonemptyFinset 4`. -/
@[expose]
def idxFourZeroOneTwo : NonemptyFinset 4 := ⟨{0, 1, 2}, ⟨0, by simp⟩⟩

theorem idxFourZeroOneTwo_def : idxFourZeroOneTwo = ⟨{0, 1, 2}, ⟨0, by simp⟩⟩ := by rfl
@[simp, grind =]
theorem idxFourZeroOneTwo_val : idxFourZeroOneTwo.1 = ({0, 1, 2} : Finset (Fin 4)) := by rfl

theorem idxFourZeroOneTwo_eq_initSeg : idxFourZeroOneTwo = initSeg 3 2 := by decide

/-- Degree-$3$ `ℚ`-cochain on `oneDimExample ℚ` supported on `idxThreeOne` (`{1}`) and equal to
`oneDimBasisTrilinear ℚ` there. -/
def singletonInteriorCounterexampleCochain : Cochain ℚ (Fin 1 → ℚ) (Fin 1 → ℚ) 3 :=
  Pi.single idxThreeOne (oneDimBasisTrilinear ℚ)

theorem singletonInteriorCounterexampleCochain_def :
    singletonInteriorCounterexampleCochain = Pi.single idxThreeOne (oneDimBasisTrilinear ℚ) := by
  rfl

/-- True coboundary value on `singletonInteriorCounterexampleCochain` at `idxFourTwo` (`{2}`) and
`(e, e, e, e)`: equals `oneDimBasisVec ℚ`. -/
theorem coboundary_singletonInteriorCounterexample :
    coboundary (Bimodule.regular (oneDimExample ℚ)) 3 singletonInteriorCounterexampleCochain
        idxFourTwo (fun _ ↦ oneDimBasisVec ℚ) =
      oneDimBasisVec ℚ := by
  have hr0 : 0 < ((2 : Fin 4) : ℕ) := by decide
  have hrlast : ((2 : Fin 4) : ℕ) < 3 := by decide
  have h := coboundary_singleton_interior (Bimodule.regular (oneDimExample ℚ)) 2 hr0 hrlast
    singletonInteriorCounterexampleCochain (fun _ ↦ oneDimBasisVec ℚ)
  dsimp only at h
  have hp1 : (⟨(2 : Fin 4).val - 1, by decide⟩ : Fin 3) = 1 := by decide
  have hp2 : (⟨(2 : Fin 4).val, by decide⟩ : Fin 3) = 2 := by decide
  have hPrev :
      (⟨{⟨(2 : Fin 4).val - 1, by decide⟩}, Finset.singleton_nonempty _⟩ : NonemptyFinset 3) =
        idxThreeOne := by decide
  have hCurr :
      (⟨{⟨(2 : Fin 4).val, by decide⟩}, Finset.singleton_nonempty _⟩ : NonemptyFinset 3) =
        idxThreeTwo := by decide
  have hflt1 : Finset.univ.filter (fun j : Fin 3 ↦ j.val < (2 : Fin 4).val - 1) = {0} := by decide
  have hflt2 : Finset.univ.filter (fun j : Fin 3 ↦ (2 : Fin 4).val < j.val) = ∅ := by decide
  change coboundary _ 3 _ ⟨{2}, Finset.singleton_nonempty 2⟩ _ = _
  rw [h, hPrev, hCurr, hp1, hp2, hflt1, hflt2, Finset.sum_singleton, Finset.sum_empty,
    (show singletonInteriorCounterexampleCochain idxThreeOne = oneDimBasisTrilinear ℚ from
      Pi.single_eq_same _ _),
    (show singletonInteriorCounterexampleCochain idxThreeTwo = 0 from
      Pi.single_eq_of_ne (by decide) _),
    (show Fin.tail (fun _ : Fin 4 ↦ oneDimBasisVec ℚ) = fun _ : Fin 3 ↦ oneDimBasisVec ℚ from rfl),
    contractNth_const_eq 0 (oneDimExample_totalMul_basis ℚ),
    contractNth_const_eq 1 (oneDimExample_succ_basis ℚ)]
  simp

/-- Discrepancy witness for the un-repaired interior-singleton display at $n = 3, r = 3$ over `ℚ`
on `oneDimExample ℚ`: replacing the single left coface term by a `Fin 2`-sum and the right coface
term by the empty `2 < j.val` sum yields `(2 : ℚ) • oneDimBasisVec ℚ ≠ oneDimBasisVec ℚ`. -/
theorem coboundary_singletonInteriorCounterexample_ne_unrepaired :
    let T := oneDimExample ℚ
    let M := Bimodule.regular T
    let g := singletonInteriorCounterexampleCochain
    let b : Fin 4 → (Fin 1 → ℚ) := fun _ ↦ oneDimBasisVec ℚ
    let unrepaired :=
      (∑ _i : Fin 2, M.lsucc (b 0) (g idxThreeOne (Fin.tail b))) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j.val < 1),
          (-1 : ℤ) ^ ((j : ℕ) + 1) •
            g idxThreeOne (Fin.contractNth j.castSucc (fun x y ↦ T.totalMul x y) b)) +
        (-1 : ℤ) ^ 2 •
          g idxThreeOne (Fin.contractNth (1 : Fin 3).castSucc (fun x y ↦ T.succ x y) b) +
        (-1 : ℤ) ^ 3 •
          g idxThreeTwo (Fin.contractNth (2 : Fin 3).castSucc (fun x y ↦ T.prec x y) b) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ 2 < j.val),
          (-1 : ℤ) ^ ((j : ℕ) + 1) •
            g idxThreeTwo (Fin.contractNth j.castSucc (fun x y ↦ T.totalMul x y) b)) +
        (∑ _j ∈ Finset.univ.filter (fun j : Fin 3 ↦ 2 < j.val),
          (-1 : ℤ) ^ 4 • M.rprec (g idxThreeTwo (Fin.init b)) (b (Fin.last 3)))
    unrepaired = (2 : ℚ) • oneDimBasisVec ℚ ∧
      unrepaired ≠ coboundary M 3 g idxFourTwo b := by
  intro T M g b unrepaired
  have hunrep : unrepaired = (2 : ℚ) • oneDimBasisVec ℚ := by
    dsimp only [unrepaired, M, T, b]
    rw [Fin.sum_univ_two,
      (show Finset.univ.filter (fun j : Fin 3 ↦ j.val < 1) = {0} by decide),
      (show Finset.univ.filter (fun j : Fin 3 ↦ 2 < j.val) = ∅ by decide),
      Finset.sum_singleton, Finset.sum_empty, Finset.sum_empty,
      (show g idxThreeOne = oneDimBasisTrilinear ℚ from Pi.single_eq_same _ _),
      (show g idxThreeTwo = 0 from Pi.single_eq_of_ne (by decide) _),
      (show Fin.tail (fun _ : Fin 4 ↦ oneDimBasisVec ℚ) = fun _ : Fin 3 ↦ oneDimBasisVec ℚ from
        rfl),
      contractNth_const_eq 0 (oneDimExample_totalMul_basis ℚ),
      contractNth_const_eq 1 (oneDimExample_succ_basis ℚ)]
    simp [two_smul]
  refine ⟨hunrep, ?_⟩
  rw [hunrep, coboundary_singletonInteriorCounterexample]
  intro h
  have h0 := congrFun h 0
  simp only [Pi.smul_apply, oneDimBasisVec_apply_zero, smul_eq_mul, mul_one] at h0
  norm_num at h0

/-- Degree-$3$ `ℚ`-cochain on `oneDimExample ℚ` supported on `idxThreeUniv` (`{0, 1, 2}`) and equal
to `oneDimBasisTrilinear ℚ` there (vanishing on `idxThreeZeroOne = {0, 1}`). -/
def initialSegmentCounterexampleCochain : Cochain ℚ (Fin 1 → ℚ) (Fin 1 → ℚ) 3 :=
  Pi.single idxThreeUniv (oneDimBasisTrilinear ℚ)

theorem initialSegmentCounterexampleCochain_def :
    initialSegmentCounterexampleCochain = Pi.single idxThreeUniv (oneDimBasisTrilinear ℚ) := by rfl

/-- True coboundary value on `initialSegmentCounterexampleCochain` at `idxFourZeroOneTwo`
(`{0, 1, 2}`) and `(e, e, e, e)`: equals `0`. -/
theorem coboundary_initialSegmentCounterexample :
    coboundary (Bimodule.regular (oneDimExample ℚ)) 3 initialSegmentCounterexampleCochain
        idxFourZeroOneTwo (fun _ ↦ oneDimBasisVec ℚ) = 0 := by
  rw [idxFourZeroOneTwo_eq_initSeg, coboundary_triple_zero_one_two,
    (show initSeg 2 1 = idxThreeZeroOne by decide),
    (show initSeg 2 2 = idxThreeUniv by decide),
    (show Finset.univ.filter (fun j : Fin 3 ↦ 2 < j.val) = ∅ by decide),
    Finset.sum_empty,
    (show initialSegmentCounterexampleCochain idxThreeZeroOne = 0 from
      Pi.single_eq_of_ne (by decide) _),
    (show initialSegmentCounterexampleCochain idxThreeUniv = oneDimBasisTrilinear ℚ from
      Pi.single_eq_same _ _),
    (show Fin.init (fun _ : Fin 4 ↦ oneDimBasisVec ℚ) = fun _ : Fin 3 ↦ oneDimBasisVec ℚ from rfl),
    contractNth_const_eq 2 (oneDimExample_prec_basis ℚ)]
  simp

/-- Discrepancy witness for the un-repaired initial-segment display at $n = 3, I = \{0, 1, 2\}$ over
`ℚ` on `oneDimExample ℚ`: replacing `idxThreeUniv` (`{0, 1, 2}`) by `idxThreeZeroOne` (`{0, 1}`) in
the `j = 2` `prec`-contraction term yields `oneDimBasisVec ℚ ≠ 0`, whereas the true coboundary
vanishes. -/
theorem coboundary_initialSegmentCounterexample_ne_unrepaired :
    let T := oneDimExample ℚ
    let M := Bimodule.regular T
    let g := initialSegmentCounterexampleCochain
    let b : Fin 4 → (Fin 1 → ℚ) := fun _ ↦ oneDimBasisVec ℚ
    let unrepaired :=
      M.ldot (b 0) (g idxThreeZeroOne (Fin.tail b)) -
        g idxThreeZeroOne (Fin.contractNth (0 : Fin 3).castSucc (fun x y ↦ T.dot x y) b) +
        g idxThreeZeroOne (Fin.contractNth (1 : Fin 3).castSucc (fun x y ↦ T.dot x y) b) -
        g idxThreeZeroOne (Fin.contractNth (2 : Fin 3).castSucc (fun x y ↦ T.prec x y) b) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ 2 < j.val),
          (-1 : ℤ) ^ ((j : ℕ) + 1) •
            g idxThreeUniv (Fin.contractNth j.castSucc (fun x y ↦ T.totalMul x y) b)) +
        (-1 : ℤ) ^ 4 • M.rprec (g idxThreeUniv (Fin.init b)) (b (Fin.last 3))
    unrepaired = oneDimBasisVec ℚ ∧
      unrepaired ≠ coboundary M 3 g idxFourZeroOneTwo b := by
  intro T M g b unrepaired
  have hunrep : unrepaired = oneDimBasisVec ℚ := by
    dsimp only [unrepaired, M, T, b]
    rw [(show Finset.univ.filter (fun j : Fin 3 ↦ 2 < j.val) = ∅ by decide),
      Finset.sum_empty,
      (show g idxThreeZeroOne = 0 from Pi.single_eq_of_ne (by decide) _),
      (show g idxThreeUniv = oneDimBasisTrilinear ℚ from Pi.single_eq_same _ _),
      (show Fin.init (fun _ : Fin 4 ↦ oneDimBasisVec ℚ) = fun _ : Fin 3 ↦ oneDimBasisVec ℚ from
        rfl)]
    simp
  refine ⟨hunrep, ?_⟩
  rw [hunrep, coboundary_initialSegmentCounterexample]
  exact oneDimBasisVec_ne_zero ℚ

/-- Standard $2$-multilinear map on `Fin 1 → R` sending `(b₀, b₁)` to
`(b₀ 0 * (b₁ 0 * 1)) • oneDimBasisVec R`, taking `oneDimBasisVec R` at `(e, e)`. -/
def oneDimBasisBilinear (R : Type*) [CommRing R] :
    MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ (Fin 1 → R)) (Fin 1 → R) :=
  (LinearMap.toSpanSingleton R (Fin 1 → R) (oneDimBasisVec R)).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin R 2 R).compLinearMap fun _ ↦ LinearMap.proj (0 : Fin 1))

theorem oneDimBasisBilinear_def (R : Type*) [CommRing R] :
    oneDimBasisBilinear R =
      (LinearMap.toSpanSingleton R (Fin 1 → R) (oneDimBasisVec R)).compMultilinearMap
        ((MultilinearMap.mkPiAlgebraFin R 2 R).compLinearMap fun _ ↦ LinearMap.proj (0 : Fin 1)) :=
  by rfl

@[simp, grind =]
theorem oneDimBasisBilinear_apply (R : Type*) [CommRing R] (b : Fin 2 → (Fin 1 → R)) :
    oneDimBasisBilinear R b = (b 0 0 * (b 1 0 * 1)) • oneDimBasisVec R := by
  simp [oneDimBasisBilinear_def, List.ofFn_succ]

@[grind =]
theorem oneDimBasisBilinear_const_basis (R : Type*) [CommRing R] :
    oneDimBasisBilinear R (fun _ ↦ oneDimBasisVec R) = oneDimBasisVec R := by simp

private lemma contractNth_fin2_const_eq {α : Type*} (j : Fin 2) {op : α → α → α} {e : α}
    (hop : op e e = e) :
    Fin.contractNth j.castSucc op (fun _ : Fin 3 ↦ e) = fun _ : Fin 2 ↦ e := by
  funext i; fin_cases i <;> fin_cases j <;> simp [Fin.contractNth, hop]

/-- Degree-$2$ `ℚ`-cochain on `oneDimExample ℚ` supported on `idxDot` (`{0, 1}`) and equal to
`oneDimBasisBilinear ℚ` there. -/
def singletonDotSupportCounterexampleCochain : Cochain ℚ (Fin 1 → ℚ) (Fin 1 → ℚ) 2 :=
  Pi.single idxDot (oneDimBasisBilinear ℚ)

theorem singletonDotSupportCounterexampleCochain_def :
    singletonDotSupportCounterexampleCochain = Pi.single idxDot (oneDimBasisBilinear ℚ) := by
  rfl

/-- Degree-$2$ `ℚ`-cochain on `oneDimExample ℚ` supported on `idxPrec` (`{0}`) and equal to
`oneDimBasisBilinear ℚ` there. -/
def singletonPrecSupportCounterexampleCochain : Cochain ℚ (Fin 1 → ℚ) (Fin 1 → ℚ) 2 :=
  Pi.single idxPrec (oneDimBasisBilinear ℚ)

theorem singletonPrecSupportCounterexampleCochain_def :
    singletonPrecSupportCounterexampleCochain = Pi.single idxPrec (oneDimBasisBilinear ℚ) := by
  rfl

private lemma singletonDot_at_singleton (i : Fin 2) :
    singletonDotSupportCounterexampleCochain ⟨{i}, Finset.singleton_nonempty i⟩ = 0 :=
  Pi.single_eq_of_ne (by fin_cases i <;> decide) _

private lemma coboundary_singletonDotSupport_eval_helper :
    (![oneDimBasisVec ℚ, oneDimBasisVec ℚ] = fun _ : Fin 2 ↦ oneDimBasisVec ℚ) ∧
      singletonDotSupportCounterexampleCochain idxPrec = 0 ∧
      singletonDotSupportCounterexampleCochain idxSucc = 0 ∧
      singletonDotSupportCounterexampleCochain idxDot = oneDimBasisBilinear ℚ := by
  refine ⟨by ext i; fin_cases i <;> rfl, Pi.single_eq_of_ne (by decide) _,
    Pi.single_eq_of_ne (by decide) _, Pi.single_eq_same _ _⟩

private lemma ne_coboundary_zero_witness (K : NonemptyFinset 3)
    {x : Fin 1 → ℚ} (hx : x = 0)
    (hval : coboundary (Bimodule.regular (oneDimExample ℚ)) 2
      singletonDotSupportCounterexampleCochain K (fun _ ↦ oneDimBasisVec ℚ) =
      oneDimBasisVec ℚ ∨
      coboundary (Bimodule.regular (oneDimExample ℚ)) 2
        singletonDotSupportCounterexampleCochain K (fun _ ↦ oneDimBasisVec ℚ) =
        -oneDimBasisVec ℚ) :
    x ≠ coboundary (Bimodule.regular (oneDimExample ℚ)) 2
      singletonDotSupportCounterexampleCochain K (fun _ ↦ oneDimBasisVec ℚ) := by
  subst hx
  rcases hval with h | h <;> rw [h]
  · exact (oneDimBasisVec_ne_zero ℚ).symm
  · rw [ne_eq, zero_eq_neg]; exact oneDimBasisVec_ne_zero ℚ

/-- True coboundary value on `singletonDotSupportCounterexampleCochain` at `idxThreeZero` (`{0}`)
and `(e, e, e)`: equals `oneDimBasisVec ℚ`. -/
theorem coboundary_singletonZeroDotSupportCounterexample :
    coboundary (Bimodule.regular (oneDimExample ℚ)) 2 singletonDotSupportCounterexampleCochain
        idxThreeZero (fun _ ↦ oneDimBasisVec ℚ) =
      oneDimBasisVec ℚ := by
  obtain ⟨he2, hp, hs, hd⟩ := coboundary_singletonDotSupport_eval_helper
  rw [coboundary_two_idxThreeZero, oneDimExample_prec_basis, oneDimExample_totalMul_basis,
    he2, hp, hs, hd]
  simp only [Bimodule.regular_lprec, Bimodule.regular_rprec, zero_apply, LinearMap.zero_apply,
    oneDimBasisBilinear_const_basis, oneDimExample_prec_basis, map_zero, zero_add, sub_zero,
    add_zero]

private lemma singletonZero_unrepaired_line854_eq_zero :
    (∑ I' ∈ Finset.univ.filter (fun I' : NonemptyFinset 2 ↦ (0 : Fin 2) ∉ I'.1),
        (Bimodule.regular (oneDimExample ℚ)).lprec (oneDimBasisVec ℚ)
          (singletonDotSupportCounterexampleCochain I'
            (Fin.tail (fun _ : Fin 3 ↦ oneDimBasisVec ℚ)))) -
      singletonDotSupportCounterexampleCochain idxPrec
        ![(oneDimExample ℚ).prec (oneDimBasisVec ℚ) (oneDimBasisVec ℚ), oneDimBasisVec ℚ] +
      singletonDotSupportCounterexampleCochain idxPrec
        ![oneDimBasisVec ℚ, (oneDimExample ℚ).totalMul (oneDimBasisVec ℚ) (oneDimBasisVec ℚ)] -
      (Bimodule.regular (oneDimExample ℚ)).rprec
        (singletonDotSupportCounterexampleCochain idxPrec
          ![oneDimBasisVec ℚ, oneDimBasisVec ℚ]) (oneDimBasisVec ℚ) = 0 := by
  have hflt : Finset.univ.filter (fun I' : NonemptyFinset 2 ↦ (0 : Fin 2) ∉ I'.1) = {idxSucc} := by
    decide
  obtain ⟨_, hp, hs, _⟩ := coboundary_singletonDotSupport_eval_helper
  rw [hflt, Finset.sum_singleton, hp, hs]
  simp only [zero_apply, LinearMap.zero_apply, map_zero, sub_zero, add_zero]

/-- Discrepancy witness for `main__2_.tex` line 854 ($I = \{1\}$, $n = 2$): omitting $I' = \{1\}$
and restricting $T_0$ to nonempty subsets $I' \subseteq \{2\}$ (`{1}` only) drops the `idxDot`
(`{0, 1}`) contribution and yields $0 \ne e$. -/
theorem coboundary_singletonZeroCounterexample_ne_unrepaired_line854 :
    let b : Fin 3 → (Fin 1 → ℚ) := fun _ ↦ oneDimBasisVec ℚ
    let unrepaired :=
      (∑ I' ∈ Finset.univ.filter (fun I' : NonemptyFinset 2 ↦ (0 : Fin 2) ∉ I'.1),
          (Bimodule.regular (oneDimExample ℚ)).lprec (b 0)
            (singletonDotSupportCounterexampleCochain I' (Fin.tail b))) -
        singletonDotSupportCounterexampleCochain idxPrec
          ![(oneDimExample ℚ).prec (b 0) (b 1), b 2] +
        singletonDotSupportCounterexampleCochain idxPrec
          ![b 0, (oneDimExample ℚ).totalMul (b 1) (b 2)] -
        (Bimodule.regular (oneDimExample ℚ)).rprec
          (singletonDotSupportCounterexampleCochain idxPrec ![b 0, b 1]) (b 2)
    unrepaired = 0 ∧
      unrepaired ≠ coboundary (Bimodule.regular (oneDimExample ℚ)) 2
        singletonDotSupportCounterexampleCochain idxThreeZero b :=
  ⟨singletonZero_unrepaired_line854_eq_zero,
    ne_coboundary_zero_witness idxThreeZero singletonZero_unrepaired_line854_eq_zero
      (Or.inl coboundary_singletonZeroDotSupportCounterexample)⟩

private lemma singletonZero_unrepaired_line912_eq_zero :
    (∑ i : Fin 2,
        (Bimodule.regular (oneDimExample ℚ)).lprec (oneDimBasisVec ℚ)
          (singletonDotSupportCounterexampleCochain ⟨{i}, Finset.singleton_nonempty i⟩
            (Fin.tail (fun _ : Fin 3 ↦ oneDimBasisVec ℚ)))) -
      singletonDotSupportCounterexampleCochain idxPrec
        (Fin.contractNth (0 : Fin 2).castSucc (fun x y ↦ (oneDimExample ℚ).prec x y)
          (fun _ : Fin 3 ↦ oneDimBasisVec ℚ)) +
      (∑ k : Fin 1,
        (-1 : ℤ) ^ ((k : ℕ) + 2) •
          singletonDotSupportCounterexampleCochain idxPrec
            (Fin.contractNth k.succ.castSucc (fun x y ↦ (oneDimExample ℚ).totalMul x y)
              (fun _ : Fin 3 ↦ oneDimBasisVec ℚ))) +
      (-1 : ℤ) ^ 3 •
        (Bimodule.regular (oneDimExample ℚ)).rprec
          (singletonDotSupportCounterexampleCochain idxPrec
            (Fin.init (fun _ : Fin 3 ↦ oneDimBasisVec ℚ))) (oneDimBasisVec ℚ) = 0 := by
  obtain ⟨_, hp, _, _⟩ := coboundary_singletonDotSupport_eval_helper
  rw [Fin.sum_univ_two, Fin.sum_univ_one, singletonDot_at_singleton 0,
    singletonDot_at_singleton 1, hp]
  simp only [zero_apply, map_zero, LinearMap.zero_apply, add_zero, sub_zero, smul_zero]

/-- Discrepancy witness for `main__2_.tex` line 912 (Section III, proof of Theorem 6, $I = \{1\}$,
$n = 2$): summing only over the $2$ singletons `idxPrec`, `idxSucc` instead of all $3$ nonempty
subsets of `Fin 2` omits `idxDot` and yields $0 \ne e$. -/
theorem coboundary_singletonZeroCounterexample_ne_unrepaired_line912 :
    let e := oneDimBasisVec ℚ
    let b : Fin 3 → (Fin 1 → ℚ) := fun _ ↦ e
    let unrepaired :=
      (∑ i : Fin 2,
          (Bimodule.regular (oneDimExample ℚ)).lprec e
            (singletonDotSupportCounterexampleCochain ⟨{i}, Finset.singleton_nonempty i⟩
              (Fin.tail b))) -
        singletonDotSupportCounterexampleCochain idxPrec
          (Fin.contractNth (0 : Fin 2).castSucc (fun x y ↦ (oneDimExample ℚ).prec x y) b) +
        (∑ k : Fin 1,
          (-1 : ℤ) ^ ((k : ℕ) + 2) •
            singletonDotSupportCounterexampleCochain idxPrec
              (Fin.contractNth k.succ.castSucc
                (fun x y ↦ (oneDimExample ℚ).totalMul x y) b)) +
        (-1 : ℤ) ^ 3 •
          (Bimodule.regular (oneDimExample ℚ)).rprec
            (singletonDotSupportCounterexampleCochain idxPrec (Fin.init b)) (b (Fin.last 2))
    unrepaired = 0 ∧
      unrepaired ≠ coboundary (Bimodule.regular (oneDimExample ℚ)) 2
        singletonDotSupportCounterexampleCochain idxThreeZero b :=
  ⟨singletonZero_unrepaired_line912_eq_zero,
    ne_coboundary_zero_witness idxThreeZero singletonZero_unrepaired_line912_eq_zero
      (Or.inl coboundary_singletonZeroDotSupportCounterexample)⟩

/-- True coboundary value on `singletonPrecSupportCounterexampleCochain` at `idxThreeZero` (`{0}`)
and `(e, e, e)`: equals `0`. -/
theorem coboundary_singletonZeroPrecSupportCounterexample :
    coboundary (Bimodule.regular (oneDimExample ℚ)) 2 singletonPrecSupportCounterexampleCochain
        idxThreeZero (fun _ ↦ oneDimBasisVec ℚ) = 0 := by
  have he2 : ![oneDimBasisVec ℚ, oneDimBasisVec ℚ] = fun _ : Fin 2 ↦ oneDimBasisVec ℚ := by
    ext i; fin_cases i <;> rfl
  have hp : singletonPrecSupportCounterexampleCochain idxPrec = oneDimBasisBilinear ℚ :=
    Pi.single_eq_same _ _
  have hs : singletonPrecSupportCounterexampleCochain idxSucc = 0 :=
    Pi.single_eq_of_ne (by decide) _
  have hd : singletonPrecSupportCounterexampleCochain idxDot = 0 := Pi.single_eq_of_ne (by decide) _
  rw [coboundary_two_idxThreeZero, oneDimExample_prec_basis, oneDimExample_totalMul_basis,
    he2, hp, hs, hd]
  simp only [Bimodule.regular_lprec, Bimodule.regular_rprec, zero_apply,
    oneDimBasisBilinear_const_basis, oneDimExample_prec_basis, map_zero, add_zero, sub_self,
    zero_add]

/-- Discrepancy witness for `main__2_.tex` line 905 ($I = \{1\}$, $n = 2$): omitting the sign
$(-1)^{n+1} = -1$ on the $T_{n+1}$ right boundary term `M.rprec (g idxPrec (Fin.init b)) (b 2)`
yields `(2 : ℚ) • oneDimBasisVec ℚ ≠ 0`, whereas the true coboundary vanishes. -/
theorem coboundary_singletonZeroCounterexample_ne_unrepaired_line905 :
    let T := oneDimExample ℚ
    let M := Bimodule.regular T
    let g := singletonPrecSupportCounterexampleCochain
    let b : Fin 3 → (Fin 1 → ℚ) := fun _ ↦ oneDimBasisVec ℚ
    let unrepaired :=
      (∑ I' : NonemptyFinset 2, M.lprec (b 0) (g I' (Fin.tail b))) -
        g idxPrec (Fin.contractNth (0 : Fin 2).castSucc (fun x y ↦ T.prec x y) b) +
        (∑ k : Fin 1,
          (-1 : ℤ) ^ ((k : ℕ) + 2) •
            g idxPrec (Fin.contractNth k.succ.castSucc (fun x y ↦ T.totalMul x y) b)) +
        M.rprec (g idxPrec (Fin.init b)) (b (Fin.last 2))
    unrepaired = (2 : ℚ) • oneDimBasisVec ℚ ∧
      unrepaired ≠ coboundary M 2 g idxThreeZero b := by
  intro T M g b unrepaired
  have hunrep : unrepaired = (2 : ℚ) • oneDimBasisVec ℚ := by
    dsimp only [unrepaired, M, T, b]
    rw [sum_nonemptyFinset_two, Fin.sum_univ_one]
    have htail : Fin.tail (fun _ : Fin 3 ↦ oneDimBasisVec ℚ) = fun _ : Fin 2 ↦ oneDimBasisVec ℚ :=
      rfl
    have hinit : Fin.init (fun _ : Fin 3 ↦ oneDimBasisVec ℚ) = fun _ : Fin 2 ↦ oneDimBasisVec ℚ :=
      rfl
    have hc1 : Fin.contractNth ((0 : Fin 1).succ.castSucc)
        (fun x y ↦ (oneDimExample ℚ).totalMul x y) (fun _ : Fin 3 ↦ oneDimBasisVec ℚ) =
        fun _ : Fin 2 ↦ oneDimBasisVec ℚ :=
      contractNth_fin2_const_eq 1 (oneDimExample_totalMul_basis ℚ)
    have hp : g idxPrec = oneDimBasisBilinear ℚ := Pi.single_eq_same _ _
    have hs : g idxSucc = 0 := Pi.single_eq_of_ne (by decide) _
    have hd : g idxDot = 0 := Pi.single_eq_of_ne (by decide) _
    rw [htail, hinit, contractNth_fin2_const_eq 0 (oneDimExample_prec_basis ℚ), hc1, hp, hs, hd]
    simp only [zero_apply, oneDimBasisBilinear_const_basis, Bimodule.regular_lprec,
      Bimodule.regular_rprec, oneDimExample_prec_basis, map_zero, add_zero, sub_self, zero_add,
      Fin.val_zero, (show (-1 : ℤ) ^ (0 + 2) = 1 by decide), one_zsmul, two_smul]
  refine ⟨hunrep, ?_⟩
  rw [hunrep, coboundary_singletonZeroPrecSupportCounterexample]
  intro h
  have h0 := congrFun h 0
  simp only [Pi.smul_apply, oneDimBasisVec_apply_zero, smul_eq_mul, mul_one, Pi.zero_apply] at h0
  norm_num at h0

/-- True coboundary value on `singletonDotSupportCounterexampleCochain` at `idxThreeTwo` (`{2}`)
and `(e, e, e)`: equals `-oneDimBasisVec ℚ`. -/
theorem coboundary_singletonLastDotSupportCounterexample :
    coboundary (Bimodule.regular (oneDimExample ℚ)) 2 singletonDotSupportCounterexampleCochain
        idxThreeTwo (fun _ ↦ oneDimBasisVec ℚ) =
      -oneDimBasisVec ℚ := by
  obtain ⟨he2, hp, hs, hd⟩ := coboundary_singletonDotSupport_eval_helper
  rw [coboundary_two_idxThreeTwo, oneDimExample_succ_basis, oneDimExample_totalMul_basis,
    he2, hp, hs, hd]
  simp only [Bimodule.regular_lsucc, Bimodule.regular_rsucc, zero_apply, LinearMap.zero_apply,
    oneDimBasisBilinear_const_basis, oneDimExample_succ_basis, map_zero, sub_zero, zero_add,
    zero_sub]

private lemma singletonLast_unrepaired_line966_eq_zero :
    (Bimodule.regular (oneDimExample ℚ)).lsucc (oneDimBasisVec ℚ)
        (singletonDotSupportCounterexampleCochain idxSucc
          (Fin.tail (fun _ : Fin 3 ↦ oneDimBasisVec ℚ))) +
      (∑ k : Fin 1,
        (-1 : ℤ) ^ ((k : ℕ) + 1) •
          singletonDotSupportCounterexampleCochain idxSucc
            (Fin.contractNth k.castSucc.castSucc (fun x y ↦ (oneDimExample ℚ).totalMul x y)
              (fun _ : Fin 3 ↦ oneDimBasisVec ℚ))) +
      (-1 : ℤ) ^ 2 •
        singletonDotSupportCounterexampleCochain idxSucc
          (Fin.contractNth (1 : Fin 2).castSucc (fun x y ↦ (oneDimExample ℚ).succ x y)
            (fun _ : Fin 3 ↦ oneDimBasisVec ℚ)) +
      (-1 : ℤ) ^ 3 •
        ∑ i : Fin 2,
          (Bimodule.regular (oneDimExample ℚ)).rsucc
            (singletonDotSupportCounterexampleCochain ⟨{i}, Finset.singleton_nonempty i⟩
              (Fin.init (fun _ : Fin 3 ↦ oneDimBasisVec ℚ))) (oneDimBasisVec ℚ) = 0 := by
  obtain ⟨_, _, hs, _⟩ := coboundary_singletonDotSupport_eval_helper
  rw [Fin.sum_univ_one, Fin.sum_univ_two, singletonDot_at_singleton 0,
    singletonDot_at_singleton 1, hs]
  simp only [zero_apply, map_zero, LinearMap.zero_apply, add_zero, smul_zero]

/-- Discrepancy witness for `main__2_.tex` line 966 ($I = \{n + 1\}$, $n = 2$): summing the right
boundary action only over the $2$ singletons `idxPrec`, `idxSucc` instead of all $3$ nonempty
subsets of `Fin 2` omits `idxDot` and yields $0 \ne -e$. -/
theorem coboundary_singletonLastCounterexample_ne_unrepaired_line966 :
    let T := oneDimExample ℚ
    let M := Bimodule.regular T
    let g := singletonDotSupportCounterexampleCochain
    let b : Fin 3 → (Fin 1 → ℚ) := fun _ ↦ oneDimBasisVec ℚ
    let unrepaired :=
      M.lsucc (b 0) (g idxSucc (Fin.tail b)) +
        (∑ k : Fin 1,
          (-1 : ℤ) ^ ((k : ℕ) + 1) •
            g idxSucc (Fin.contractNth k.castSucc.castSucc (fun x y ↦ T.totalMul x y) b)) +
        (-1 : ℤ) ^ 2 • g idxSucc (Fin.contractNth (1 : Fin 2).castSucc (fun x y ↦ T.succ x y) b) +
        (-1 : ℤ) ^ 3 •
          ∑ i : Fin 2, M.rsucc (g ⟨{i}, Finset.singleton_nonempty i⟩ (Fin.init b)) (b (Fin.last 2))
    unrepaired = 0 ∧ unrepaired ≠ coboundary M 2 g idxThreeTwo b :=
  ⟨singletonLast_unrepaired_line966_eq_zero,
    ne_coboundary_zero_witness idxThreeTwo singletonLast_unrepaired_line966_eq_zero
      (Or.inr coboundary_singletonLastDotSupportCounterexample)⟩

end Counterexamples

end Papers.arxiv_2512_19322
