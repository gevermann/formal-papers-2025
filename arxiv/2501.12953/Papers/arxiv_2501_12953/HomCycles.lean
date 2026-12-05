module

/- Source paper attribution (adapted work):
   Adapted from: Zichao Dong, Jun Gao, Hong Liu, "Bipartite Turán problems via graph gluing",
   arXiv:2501.12953, https://arxiv.org/abs/2501.12953 (DOI: https://doi.org/10.1112/blms.70243).
   Copyright © 2025 Zichao Dong, Jun Gao, Hong Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Nat.Log

/-!
# Homomorphic Even Cycles and Asymmetric Degenerate Cycle Bounds

This module develops homomorphic even-cycle counts (`SimpleGraph.homEvenCycleCount`), fixed-endpoint
homomorphic path counts (`SimpleGraph.homPathCount`), spectral moment inequalities for even cycles,
an asymmetric upper bound on degenerate alternating homomorphic even cycles, and an existence
theorem for relation-avoiding homomorphic even cycles under a `β`-nice binary relation.

## Main declarations

- **Closed walks, homomorphic paths, and even cycles**:
  `SimpleGraph.closedWalkFinset`, `SimpleGraph.homPathFinset`, `SimpleGraph.homPathCount`,
  `SimpleGraph.homPathCount_eq_adjMatrix_pow`, `SimpleGraph.homEvenCycleCount`,
  `SimpleGraph.homEvenCycleCount_eq_trace_adjMatrix_nat`,
  `SimpleGraph.homEvenCycleCount_cast_eq_trace_adjMatrix_real`,
  `SimpleGraph.homEvenCycleCount_cast_eq_sum_adjEigenvalues_pow`,
  `SimpleGraph.sum_homPathCount_sq`, `SimpleGraph.homEvenCycleEquivHom`.
- **Spectral Hölder inequality for even-cycle homomorphisms**:
  `SimpleGraph.homEvenCycleCount_pred_le`.
- **Asymmetric degenerate homomorphic even-cycle bound**:
  `SimpleGraph.IsAlternatingTuple`, `SimpleGraph.badAlternatingHomCycles`,
  `SimpleGraph.card_bad_homEvenCycle_le`.
- **Good homomorphic even cycles under `β`-nice relations**:
  `SimpleGraph.IsBetaNice`, `SimpleGraph.isBetaNice_def`,
  `SimpleGraph.exists_good_homEvenCycle_of_isBetaNice`,
  `SimpleGraph.exists_good_closedWalk_of_isBetaNice`.

## Source correspondence

Corresponds to `turan_merge_arxiv.tex` (`arXiv:2501.12953`):
- `\label{coro: hom_cycle}`: `SimpleGraph.homEvenCycleCount_pred_le`.
- `\label{lem: de-cycle}`: `SimpleGraph.card_bad_homEvenCycle_le`.
- `\label{lem:goodC2k}`: `Papers.arxiv_2501_12953.IsBetaNice`,
  `Papers.arxiv_2501_12953.exists_good_homEvenCycle_of_isBetaNice`,
  `Papers.arxiv_2501_12953.exists_good_closedWalk_of_isBetaNice`.
-/

@[expose] public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2501_12953

/-! ### 1. Closed Walks, Homomorphic Paths, and Even-Cycle Counts -/

section ClosedWalks

variable {V : Type*} [Fintype V]

/-- The finite set of closed walk tuples `x : Fin m → V` in `G`, where every vertex `x i` is
adjacent to its cyclic successor `x ((i + 1) mod m)`. -/
def closedWalkFinset (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) : Finset (Fin m → V) :=
  Finset.univ.filter fun x ↦
    ∀ i : Fin m, G.Adj (x i) (x ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

/-- Definitional unfolding of `Papers.arxiv_2501_12953.closedWalkFinset`. -/
lemma closedWalkFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    closedWalkFinset G m = Finset.univ.filter fun x ↦
      ∀ i : Fin m, G.Adj (x i) (x ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) :=
  rfl

@[simp]
lemma mem_closedWalkFinset {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} {x : Fin m → V} :
    x ∈ closedWalkFinset G m ↔
      ∀ i : Fin m, G.Adj (x i) (x ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
  simp [closedWalkFinset_def]

/-- For nonzero length `m`, membership in `closedWalkFinset G m` is equivalent to
`∀ i : Fin m, G.Adj (x i) (x (i + 1))`. -/
lemma mem_closedWalkFinset_iff_add_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} [NeZero m] {x : Fin m → V} :
    x ∈ closedWalkFinset G m ↔ ∀ i : Fin m, G.Adj (x i) (x (i + 1)) := by
  rw [mem_closedWalkFinset]; refine forall_congr' fun i ↦ ?_
  rw [show (⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin m) = i + 1 from
    Fin.ext (by simp [Fin.val_add, Nat.add_mod_mod])]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of homomorphic `2m`-cycles in `G`, extended to `m = 0` by `Fintype.card V` so that
`homEvenCycleCount G m = tr(A(G)^{2m})` holds for every `m : ℕ`. -/
def homEvenCycleCount : ℕ → ℕ
  | 0 => Fintype.card V
  | m + 1 => (closedWalkFinset G (2 * (m + 1))).card

@[simp]
lemma homEvenCycleCount_zero : homEvenCycleCount G 0 = Fintype.card V := rfl

@[simp]
lemma homEvenCycleCount_succ (m : ℕ) :
    homEvenCycleCount G (m + 1) = (closedWalkFinset G (2 * (m + 1))).card := rfl

/-- For every `m ≥ 1`, closed walk tuples of length `2m` correspond bijectively to graph
homomorphisms `cycleGraph (2 * m) →g G`. -/
def homEvenCycleEquivHom {m : ℕ} (hm : 1 ≤ m) :
    {x : Fin (2 * m) → V // x ∈ closedWalkFinset G (2 * m)} ≃ (cycleGraph (2 * m) →g G) where
  toFun x :=
    { toFun := x.1
      map_rel' := by
        have : NeZero (2 * m) := ⟨by omega⟩
        have hx := mem_closedWalkFinset_iff_add_one.mp x.2
        have h1 : (1 : Fin (2 * m)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
        intro u v huv; rw [cycleGraph_adj'] at huv
        rcases huv with huv | hvu
        · have hs : u - v = 1 := Fin.ext (by rw [huv, h1])
          rw [← sub_add_cancel u v, hs, add_comm]; exact (hx v).symm
        · have hs : v - u = 1 := Fin.ext (by rw [hvu, h1])
          rw [← sub_add_cancel v u, hs, add_comm]; exact hx u }
  invFun f :=
    ⟨f, by
      have : NeZero (2 * m) := ⟨by omega⟩
      rw [mem_closedWalkFinset_iff_add_one]; intro i
      apply f.map_rel; rw [cycleGraph_adj']; right
      simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]⟩
  left_inv _ := rfl
  right_inv _ := rfl

end ClosedWalks

section HomPathsAndTraces

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite set of homomorphic `t`-edge paths `(x 0, ..., x t)` in `G` starting at `a` and
ending at `b`. -/
def homPathFinset (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (a b : V) :
    Finset (Fin (t + 1) → V) :=
  Finset.univ.filter fun x ↦
    x 0 = a ∧ x (Fin.last t) = b ∧ ∀ i : Fin t, G.Adj (x i.castSucc) (x i.succ)

/-- Definitional unfolding of `Papers.arxiv_2501_12953.homPathFinset`. -/
lemma homPathFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (a b : V) :
    homPathFinset G t a b = Finset.univ.filter fun x ↦
      x 0 = a ∧ x (Fin.last t) = b ∧ ∀ i : Fin t, G.Adj (x i.castSucc) (x i.succ) := rfl

@[simp]
lemma mem_homPathFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} {a b : V} {x : Fin (t + 1) → V} : x ∈ homPathFinset G t a b ↔
      x 0 = a ∧ x (Fin.last t) = b ∧ ∀ i : Fin t, G.Adj (x i.castSucc) (x i.succ) := by
  simp [homPathFinset_def]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of homomorphic `t`-edge paths in `G` from `a` to `b`. -/
def homPathCount (t : ℕ) (a b : V) : ℕ :=
  (homPathFinset G t a b).card

/-- Definitional unfolding of `Papers.arxiv_2501_12953.homPathCount`. -/
lemma homPathCount_def (t : ℕ) (a b : V) : homPathCount G t a b = (homPathFinset G t a b).card :=
  rfl

private lemma homPathCount_zero (a b : V) : homPathCount G 0 a b = if a = b then 1 else 0 := by
  rw [homPathCount_def]
  split_ifs with hab
  · subst hab
    have hEq : homPathFinset G 0 a a = {fun _ : Fin 1 ↦ a} := by
      ext x; simp only [mem_homPathFinset, Finset.mem_singleton]
      exact ⟨fun ⟨h0, _, _⟩ ↦ funext fun i ↦ by fin_cases i; exact h0,
        fun h ↦ h ▸ ⟨rfl, rfl, fun i ↦ i.elim0⟩⟩
    rw [hEq, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx; rw [mem_homPathFinset] at hx; exact hab (hx.1.symm.trans hx.2.1)

private lemma homPathCount_succ (t : ℕ) (a b : V) :
    homPathCount G (t + 1) a b = ∑ c ∈ G.neighborFinset a, homPathCount G t c b := by
  simp only [homPathCount_def]; rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x _ ↦ ⟨x 1, fun i : Fin (t + 1) ↦ x i.succ⟩) ?_ ?_ ?_
  · intro x hx; rw [mem_homPathFinset] at hx
    rw [Finset.mem_sigma, mem_neighborFinset, mem_homPathFinset]
    exact ⟨hx.1 ▸ hx.2.2 0, rfl, by simpa [Fin.succ_last] using hx.2.1, fun i ↦ hx.2.2 i.succ⟩
  · intro x₁ hx₁ x₂ hx₂ heq; rw [mem_homPathFinset] at hx₁ hx₂
    have ht : (fun i : Fin (t + 1) ↦ x₁ i.succ) = (fun i : Fin (t + 1) ↦ x₂ i.succ) := by
      simpa using congrArg Sigma.snd heq
    exact funext (Fin.cases (hx₁.1.trans hx₂.1.symm) fun j ↦ congrFun ht j)
  · rintro ⟨c, y⟩ hcy
    rw [Finset.mem_sigma, mem_neighborFinset, mem_homPathFinset] at hcy
    rcases hcy with ⟨hac, hy0, hylast, hyadj⟩; dsimp only at hac hy0 hylast hyadj
    let z : Fin (t + 2) → V := Fin.cons (α := fun _ ↦ V) a y
    refine ⟨z, mem_homPathFinset.mpr ⟨by simp [z],
      by dsimp only [z]; rw [← Fin.succ_last, Fin.cons_succ]; exact hylast,
      fun i ↦ Fin.cases ?_ (fun j ↦ by simpa [z] using hyadj j) i⟩,
      Sigma.ext (by change Fin.cons (α := fun _ ↦ V) a y (0 : Fin (t + 1)).succ = c
                    rw [Fin.cons_succ, hy0]) (heq_of_eq (funext fun i ↦ by simp [z]))⟩
    change G.Adj (Fin.cons (α := fun _ ↦ V) a y 0)
      (Fin.cons (α := fun _ ↦ V) a y (0 : Fin (t + 1)).succ)
    rw [Fin.cons_zero, Fin.cons_succ, hy0]; exact hac

/-- The homomorphic `t`-edge path count equals the `(a, b)` entry of the `t`-th power of the
natural-number adjacency matrix. -/
theorem homPathCount_eq_adjMatrix_pow (t : ℕ) (a b : V) :
    homPathCount G t a b = ((G.adjMatrix ℕ) ^ t) a b := by
  induction t generalizing a with
  | zero => rw [homPathCount_zero, pow_zero, Matrix.one_apply]
  | succ t ih =>
    rw [homPathCount_succ, pow_succ', Matrix.mul_apply]
    have ht : ∀ c : V, G.adjMatrix ℕ a c * ((G.adjMatrix ℕ) ^ t) c b =
        if c ∈ G.neighborFinset a then ((G.adjMatrix ℕ) ^ t) c b else 0 := fun c ↦ by
      simp [adjMatrix_apply, mem_neighborFinset]
    simp_rw [ht, Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun c _ ↦ ih c

/-- The homomorphic `t`-edge path count is symmetric in its endpoints `a` and `b`. -/
lemma homPathCount_comm (t : ℕ) (a b : V) : homPathCount G t a b = homPathCount G t b a := by
  rw [homPathCount_eq_adjMatrix_pow, homPathCount_eq_adjMatrix_pow]
  have hs : (((G.adjMatrix ℕ) ^ t)ᵀ) = (G.adjMatrix ℕ) ^ t := by
    rw [Matrix.transpose_pow, (G.isSymm_adjMatrix (α := ℕ)).eq]
  simpa [Matrix.transpose_apply] using congrFun (congrFun hs b) a

private lemma card_closedWalkFinset_succ (n : ℕ) :
    (closedWalkFinset G (n + 1)).card = ((G.adjMatrix ℕ) ^ (n + 1)).trace := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, ← homPathCount_eq_adjMatrix_pow, homPathCount_def]
  rw [← Finset.card_sigma]
  let snoc0 : (Fin (n + 1) → V) → (Fin (n + 2) → V) := fun x ↦ Fin.snoc (α := fun _ ↦ V) x (x 0)
  have hstep : ∀ i : Fin (n + 1),
      (i.val < n → i.succ = (i + 1).castSucc) ∧ (¬ i.val < n → i = Fin.last n ∧ i + 1 = 0) := by
    intro i; have hi := i.isLt
    refine ⟨fun hlt ↦ Fin.ext (by
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n + 1),
        Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 1)]), fun hge ↦ ?_⟩
    have hlast : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
    exact ⟨hlast, Fin.ext (by rw [hlast]; simp)⟩
  refine Finset.card_bij (fun x _ ↦ ⟨x 0, snoc0 x⟩) ?_ ?_ ?_
  · intro x hx; rw [mem_closedWalkFinset_iff_add_one] at hx
    rw [Finset.mem_sigma, mem_homPathFinset]
    refine ⟨Finset.mem_univ _, Fin.snoc_castSucc (α := fun _ ↦ V) (x 0) x 0,
      Fin.snoc_last (α := fun _ ↦ V) (x 0) x, fun i ↦ ?_⟩
    dsimp only [snoc0]; rw [Fin.snoc_castSucc (α := fun _ ↦ V)]
    by_cases hlt : i.val < n
    · rw [(hstep i).1 hlt, Fin.snoc_castSucc (α := fun _ ↦ V)]; exact hx i
    · obtain ⟨hlast, hadd⟩ := (hstep i).2 hlt
      rw [hlast, Fin.succ_last, Fin.snoc_last (α := fun _ ↦ V), ← hadd, ← hlast]; exact hx i
  · intro x₁ _ x₂ _ heq
    have hs : snoc0 x₁ = snoc0 x₂ := by simpa using congrArg Sigma.snd heq
    exact funext fun i ↦ by simpa [snoc0] using congrFun hs i.castSucc
  · rintro ⟨a, y⟩ hay
    rw [Finset.mem_sigma, mem_homPathFinset] at hay
    rcases hay with ⟨-, hy0, hylast, hyadj⟩; dsimp only at hy0 hylast hyadj
    refine ⟨fun i : Fin (n + 1) ↦ y i.castSucc, mem_closedWalkFinset_iff_add_one.mpr fun i ↦ ?_,
      Sigma.ext hy0 (heq_of_eq (funext (Fin.lastCases
        (by simpa [snoc0] using hy0.trans hylast.symm) fun j ↦ by simp [snoc0])))⟩
    by_cases hlt : i.val < n
    · rw [← (hstep i).1 hlt]; exact hyadj i
    · obtain ⟨hlast, hadd⟩ := (hstep i).2 hlt
      rw [hadd, show (0 : Fin (n + 1)).castSucc = 0 from rfl, hy0, ← hylast, ← Fin.succ_last n]
      simpa [hlast] using hyadj i

/-- For every `m : ℕ`, `homEvenCycleCount G m` equals the trace of `(G.adjMatrix ℕ) ^ (2 * m)`. -/
theorem homEvenCycleCount_eq_trace_adjMatrix_nat (m : ℕ) :
    homEvenCycleCount G m = ((G.adjMatrix ℕ) ^ (2 * m)).trace := by
  cases m with
  | zero => simp [Matrix.trace]
  | succ m =>
    rw [homEvenCycleCount_succ, show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
    exact card_closedWalkFinset_succ G (2 * m + 1)

/-- For every `m : ℕ`, `(homEvenCycleCount G m : ℝ)` equals the trace of
`(G.adjMatrix ℝ) ^ (2 * m)`. -/
theorem homEvenCycleCount_cast_eq_trace_adjMatrix_real (m : ℕ) :
    (homEvenCycleCount G m : ℝ) = ((G.adjMatrix ℝ) ^ (2 * m)).trace := by
  rw [homEvenCycleCount_eq_trace_adjMatrix_nat]
  have hmap : (G.adjMatrix ℕ).map (Nat.castRingHom ℝ) = G.adjMatrix ℝ := by
    ext i j; simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp
  have hpow : ((G.adjMatrix ℕ) ^ (2 * m)).map (Nat.castRingHom ℝ) = (G.adjMatrix ℝ) ^ (2 * m) := by
    rw [← hmap, ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
  rw [← hpow]; simp [Matrix.trace]

/-- For every `m : ℕ`, `(homEvenCycleCount G m : ℝ)` equals the `2m`-th spectral moment
`∑ i, (G.adjEigenvalues i) ^ (2 * m)`. -/
theorem homEvenCycleCount_cast_eq_sum_adjEigenvalues_pow (m : ℕ) :
    (homEvenCycleCount G m : ℝ) =
      ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ (2 * m) := by
  rw [homEvenCycleCount_cast_eq_trace_adjMatrix_real,
    trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow]

/-- Concatenation identity: summing `(homPathCount G t a b) ^ 2` over all endpoint pairs `(a, b)`
equals `homEvenCycleCount G t`. -/
theorem sum_homPathCount_sq (t : ℕ) :
    ∑ a : V, ∑ b : V, (homPathCount G t a b) ^ 2 = homEvenCycleCount G t := by
  rw [homEvenCycleCount_eq_trace_adjMatrix_nat, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.diag_apply, two_mul, pow_add, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [sq, ← homPathCount_eq_adjMatrix_pow G t a b, ← homPathCount_eq_adjMatrix_pow G t b a,
    homPathCount_comm G t b a]

end HomPathsAndTraces

/-! ### 2. Spectral Hölder Inequality for Even-Cycle Homomorphisms -/

section HomCycleHolder

/-- For integers `k ≥ 2` and `0 ≤ ℓ ≤ k - 1` and any finite simple graph `G`,
`hom(C_{2k-2}, G) ≤ hom(C_{2ℓ}, G)^{1 / (k - ℓ)} * hom(C_{2k}, G)^{1 - 1 / (k - ℓ)}`. -/
theorem homEvenCycleCount_pred_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : ℓ ≤ k - 1) :
    (homEvenCycleCount G (k - 1) : ℝ) ≤
      (homEvenCycleCount G ℓ : ℝ) ^ ((1 : ℝ) / ((k - ℓ : ℕ) : ℝ)) *
        (homEvenCycleCount G k : ℝ) ^ (1 - (1 : ℝ) / ((k - ℓ : ℕ) : ℝ)) := by
  classical
  by_cases hEq : ℓ = k - 1
  · subst hEq; rw [show k - (k - 1) = 1 by omega]; simp
  · have hd_gt : (1 : ℝ) < ((k - ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k - ℓ)
    let d : ℝ := ((k - ℓ : ℕ) : ℝ)
    have hd_pos : 0 < d := by linarith
    have hd1_pos : 0 < d - 1 := by linarith
    let q : ℝ := d / (d - 1)
    have hq_pos : 0 < q := div_pos hd_pos hd1_pos
    have hpq : d.HolderConjugate q := by
      rw [Real.holderConjugate_iff]; refine ⟨hd_gt, ?_⟩
      dsimp only [q]; field_simp [hd_pos.ne', hd1_pos.ne']; ring
    have hq_inv : 1 / q = 1 - 1 / d := by dsimp only [q]; field_simp [hd_pos.ne', hd1_pos.ne']
    simp_rw [homEvenCycleCount_cast_eq_sum_adjEigenvalues_pow, pow_mul]
    rw [← hq_inv]
    let a : Fin (Fintype.card V) → ℝ := fun i ↦ (G.adjEigenvalues i) ^ 2
    let f : Fin (Fintype.card V) → ℝ := fun i ↦ ((a i) ^ ℓ) ^ (1 / d)
    let g : Fin (Fintype.card V) → ℝ := fun i ↦ ((a i) ^ k) ^ (1 / q)
    have hprod : ∀ i, (a i) ^ (k - 1) = f i * g i := fun i ↦ by
      rcases eq_or_lt_of_le (sq_nonneg (G.adjEigenvalues i)) with h0 | hpos
      · have h0' : a i = 0 := h0.symm
        simp [f, g, h0', zero_pow (by omega : k ≠ 0), zero_pow (by omega : k - 1 ≠ 0),
          inv_ne_zero hq_pos.ne']
      · simp only [f, g]
        rw [← Real.rpow_natCast (a i) ℓ, ← Real.rpow_natCast (a i) k,
          ← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos,
          ← Real.rpow_natCast (a i) (k - 1)]
        congr 1; rw [hq_inv, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        field_simp [hd_pos.ne']; dsimp only [d]; rw [Nat.cast_sub (by omega : ℓ ≤ k)]; ring
    have hfp : ∀ i, (f i) ^ d = (a i) ^ ℓ := fun i ↦ by
      simp only [f]
      rw [← Real.rpow_mul (pow_nonneg (sq_nonneg _) ℓ), one_div_mul_cancel hd_pos.ne',
        Real.rpow_one]
    have hgq : ∀ i, (g i) ^ q = (a i) ^ k := fun i ↦ by
      simp only [g]
      rw [← Real.rpow_mul (pow_nonneg (sq_nonneg _) k), one_div_mul_cancel hq_pos.ne',
        Real.rpow_one]
    calc
      ∑ i : Fin (Fintype.card V), (a i) ^ (k - 1)
          = ∑ i : Fin (Fintype.card V), f i * g i := Finset.sum_congr rfl fun i _ ↦ hprod i
      _ ≤ (∑ i : Fin (Fintype.card V), (f i) ^ d) ^ (1 / d) *
            (∑ i : Fin (Fintype.card V), (g i) ^ q) ^ (1 / q) :=
          Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
            (fun i _ ↦ Real.rpow_nonneg (pow_nonneg (sq_nonneg _) ℓ) _)
            (fun i _ ↦ Real.rpow_nonneg (pow_nonneg (sq_nonneg _) k) _)
      _ = (∑ i : Fin (Fintype.card V), (a i) ^ ℓ) ^ (1 / d) *
            (∑ i : Fin (Fintype.card V), (a i) ^ k) ^ (1 / q) := by simp_rw [hfp, hgq]

end HomCycleHolder

/-! ### 3. Asymmetric Degenerate Homomorphic Even-Cycle Bound -/

section AsymmetricDefs

/-- A tuple `x : Fin (2 * k) → V` alternates in `(X₁, X₂)` if even-indexed entries lie in `X₁` and
odd-indexed entries lie in `X₂`. -/
def IsAlternatingTuple {V : Type*} {k : ℕ} (X₁ X₂ : Finset V) (x : Fin (2 * k) → V) : Prop :=
  ∀ i : Fin (2 * k), if i.val % 2 = 0 then x i ∈ X₁ else x i ∈ X₂

/-- Definitional unfolding of `SimpleGraph.IsAlternatingTuple`. -/
lemma isAlternatingTuple_def {V : Type*} {k : ℕ} (X₁ X₂ : Finset V) (x : Fin (2 * k) → V) :
    IsAlternatingTuple X₁ X₂ x ↔
      ∀ i : Fin (2 * k), if i.val % 2 = 0 then x i ∈ X₁ else x i ∈ X₂ := Iff.rfl

/-- Decidability of `SimpleGraph.IsAlternatingTuple` for vertex sets with decidable equality. -/
instance instDecidableIsAlternatingTuple {V : Type*} [DecidableEq V] {k : ℕ}
    (X₁ X₂ : Finset V) (x : Fin (2 * k) → V) : Decidable (IsAlternatingTuple X₁ X₂ x) :=
  inferInstanceAs (Decidable (∀ i : Fin (2 * k), if i.val % 2 = 0 then x i ∈ X₁ else x i ∈ X₂))

end AsymmetricDefs

section AsymmetricDegenerateCycles

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The finite set of homomorphic `2k`-cycles in `G` alternating in `(X₁, X₂)` or `(X₂, X₁)`
that contain a pair of distinct indices `i ≠ j` satisfying `R (x i) (x j)`. -/
def badAlternatingHomCycles (X₁ X₂ : Finset V) (R : V → V → Prop) [DecidableRel R] (k : ℕ) :
    Finset (Fin (2 * k) → V) :=
  (closedWalkFinset G (2 * k)).filter fun x ↦
    (IsAlternatingTuple X₁ X₂ x ∨ IsAlternatingTuple X₂ X₁ x) ∧
      ∃ i j : Fin (2 * k), i ≠ j ∧ R (x i) (x j)

/-- Definitional unfolding of `Papers.arxiv_2501_12953.badAlternatingHomCycles`. -/
lemma badAlternatingHomCycles_def (X₁ X₂ : Finset V) (R : V → V → Prop) [DecidableRel R] (k : ℕ) :
    badAlternatingHomCycles G X₁ X₂ R k =
      (closedWalkFinset G (2 * k)).filter fun x ↦
        (IsAlternatingTuple X₁ X₂ x ∨ IsAlternatingTuple X₂ X₁ x) ∧
          ∃ i j : Fin (2 * k), i ≠ j ∧ R (x i) (x j) := rfl

private def pathBucket (t r : ℕ) : Finset (Fin (t + 1) → V) :=
  Finset.univ.filter fun p ↦
    (∀ i : Fin t, G.Adj (p i.castSucc) (p i.succ)) ∧
      Nat.log 2 (homPathCount G t (p 0) (p (Fin.last t))) = r

private def anchoredHomCycles (X₁ X₂ : Finset V) (R : V → V → Prop) [DecidableRel R] (m : ℕ) :
    Finset (Fin (2 * (m + 1)) → V) :=
  (closedWalkFinset G (2 * (m + 1))).filter fun x ↦
    IsAlternatingTuple X₁ X₂ x ∧
      ∃ d : Fin (2 * (m + 1)), 1 ≤ d.val ∧ d.val ≤ m + 1 ∧ R (x d) (x 0)

private def dyadicCell (X₁ X₂ : Finset V) (R : V → V → Prop) [DecidableRel R]
    {m : ℕ} (hm : 1 ≤ m) (r t : ℕ) : Finset (Fin (2 * (m + 1)) → V) :=
  (anchoredHomCycles G X₁ X₂ R m).filter fun x ↦
    Nat.log 2 (homPathCount G m (x ⟨m + 2, by omega⟩) (x 0)) = r ∧
      Nat.log 2 (homPathCount G (m + 1) (x 1) (x ⟨m + 2, by omega⟩)) = t

private lemma homPathCount_sq_le_homEvenCycleCount (t : ℕ) (a b : V) :
    (homPathCount G t a b) ^ 2 ≤ homEvenCycleCount G t := by
  rw [← sum_homPathCount_sq G t]
  exact (Finset.single_le_sum (f := fun b' : V ↦ (homPathCount G t a b') ^ 2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a' : V ↦ ∑ b' : V, (homPathCount G t a' b') ^ 2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a))

private lemma sum_pathBucket_le (t N : ℕ) :
    ∑ r ∈ Finset.range N, (pathBucket G t r).card * 2 ^ r ≤ homEvenCycleCount G t := by
  rw [← sum_homPathCount_sq G t]
  let P : Finset (Fin (t + 1) → V) :=
    Finset.univ.filter fun p ↦ ∀ i : Fin t, G.Adj (p i.castSucc) (p i.succ)
  let logP : (Fin (t + 1) → V) → ℕ := fun p ↦ Nat.log 2 (homPathCount G t (p 0) (p (Fin.last t)))
  have hfilt : ∀ r, pathBucket G t r = P.filter fun p ↦ logP p = r := fun r ↦ by
    ext p; simp [pathBucket, P, logP]
  simp_rw [hfilt]
  have hbucket : ∑ r ∈ Finset.range N, (P.filter fun p ↦ logP p = r).card * 2 ^ r ≤
      ∑ p ∈ P, 2 ^ logP p := by
    have hEq : ∀ r ∈ Finset.range N, (P.filter fun p ↦ logP p = r).card * 2 ^ r =
        ∑ p ∈ P.filter (fun p ↦ logP p = r), 2 ^ logP p := fun r _ ↦ by
      rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]]; simp
    rw [Finset.sum_congr rfl hEq, ← Finset.sum_biUnion]
    · exact Finset.sum_le_sum_of_subset fun p hp ↦ by
        obtain ⟨_, _, hp'⟩ := Finset.mem_biUnion.mp hp; exact (Finset.mem_filter.mp hp').1
    · intro r₁ _ r₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  refine hbucket.trans ?_
  rw [← Fintype.sum_prod_type', ← Finset.sum_fiberwise_of_maps_to
    (t := (Finset.univ : Finset (V × V))) (g := fun p ↦ (p 0, p (Fin.last t)))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_le_sum fun ab _ ↦ ?_
  have hfib : P.filter (fun p ↦ (p 0, p (Fin.last t)) = ab) = homPathFinset G t ab.1 ab.2 := by
    ext p; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, mem_homPathFinset,
      Prod.ext_iff]; tauto
  have hconst : ∑ p ∈ homPathFinset G t ab.1 ab.2, 2 ^ logP p =
      homPathCount G t ab.1 ab.2 * 2 ^ Nat.log 2 (homPathCount G t ab.1 ab.2) := by
    have heq : ∑ p ∈ homPathFinset G t ab.1 ab.2, 2 ^ logP p =
        ∑ _p ∈ homPathFinset G t ab.1 ab.2, 2 ^ Nat.log 2 (homPathCount G t ab.1 ab.2) :=
      Finset.sum_congr rfl fun p hp ↦ by rw [mem_homPathFinset] at hp; simp [logP, hp.1, hp.2.1]
    rw [heq]; simp [homPathCount_def]
  rw [hfib, hconst, sq]
  by_cases hc : homPathCount G t ab.1 ab.2 = 0
  · simp [hc]
  · exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hc)

end AsymmetricDegenerateCycles

section AsymmetricAux

private lemma card_le_mul_of_mapsTo {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → β} {C : ℝ} (hmap : ∀ a ∈ s, f a ∈ t)
    (hfib : ∀ b ∈ t, ((s.filter (fun a ↦ f a = b)).card : ℝ) ≤ C) :
    (s.card : ℝ) ≤ (t.card : ℝ) * C := by
  rw [Finset.card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
  exact (Finset.sum_le_sum hfib).trans (by simp)

private lemma card_le_two_pow_succ_of_injOn {α β : Type*} {s : Finset α} {u : Finset β}
    {f : α → β} {k : ℕ} (hinj : s.Nonempty → Nat.log 2 u.card = k ∧
      (∀ a ∈ s, f a ∈ u) ∧ Set.InjOn f s) :
    (s.card : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
  by_cases hne : s.Nonempty
  · obtain ⟨hlog, hmaps, hin⟩ := hinj hne
    have hlt : u.card < 2 ^ (k + 1) := by
      rw [← hlog]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    exact_mod_cast (Finset.card_le_card_of_injOn f hmaps hin).trans hlt.le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity

private lemma sum_two_pow_lt_int (N : ℕ) (z : ℤ) :
    ∑ t ∈ (Finset.range N).filter (fun t : ℕ ↦ (t : ℤ) < z), (2 : ℝ) ^ (t + 1) ≤
      2 * (2 : ℝ) ^ z := by
  by_cases hz : z ≤ 0
  · have hemp : (Finset.range N).filter (fun t : ℕ ↦ (t : ℤ) < z) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro t ht; rw [Finset.mem_filter] at ht; omega
    rw [hemp, Finset.sum_empty]; positivity
  · set U : ℕ := z.toNat
    have hU : (U : ℤ) = z := Int.toNat_of_nonneg (by omega)
    have hsub : (Finset.range N).filter (fun t : ℕ ↦ (t : ℤ) < z) ⊆ Finset.range U := fun t ht ↦ by
      rw [Finset.mem_filter] at ht; rw [Finset.mem_range]; omega
    have hgeom : ∑ t ∈ Finset.range U, (2 : ℝ) ^ (t + 1) = 2 * ((2 : ℝ) ^ U - 1) := by
      induction U with
      | zero => simp
      | succ u ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans (by
      rw [hgeom, ← hU, zpow_natCast]; linarith)

private lemma sum_two_pow_le_int (N : ℕ) (z : ℤ) :
    ∑ r ∈ (Finset.range N).filter (fun r : ℕ ↦ (r : ℤ) ≤ z), (2 : ℝ) ^ (r + 1) ≤
      4 * (2 : ℝ) ^ z := by
  have hfilt : (Finset.range N).filter (fun r : ℕ ↦ (r : ℤ) ≤ z) =
      (Finset.range N).filter (fun r : ℕ ↦ (r : ℤ) < z + 1) := by
    ext r; simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦ by omega
  rw [hfilt]
  exact (sum_two_pow_lt_int N (z + 1)).trans (le_of_eq (by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring))

private lemma exists_zpow_two_between {lam : ℝ} (hlam : 0 < lam) :
    ∃ q : ℤ, lam ≤ (2 : ℝ) ^ q ∧ (2 : ℝ) ^ q < 2 * lam := by
  set q : ℤ := ⌈Real.log lam / Real.log 2⌉
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log lam ≤ (q : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp (Int.le_ceil _)
  have h2 : (q : ℝ) * Real.log 2 < Real.log lam + Real.log 2 := by
    have := (lt_div_iff₀ hlog2).mp
      (by linarith [Int.ceil_lt_add_one (Real.log lam / Real.log 2)] :
        (q : ℝ) - 1 < Real.log lam / Real.log 2)
    linarith
  have hpow : (2 : ℝ) ^ q = Real.exp ((q : ℝ) * Real.log 2) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  refine ⟨q, by rw [hpow, ← Real.exp_log hlam]; exact Real.exp_le_exp.mpr h1, ?_⟩
  rw [hpow, show 2 * lam = Real.exp (Real.log lam + Real.log 2) by
    rw [Real.exp_add, Real.exp_log hlam, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]]
  exact Real.exp_lt_exp.mpr h2

private def idxA {m : ℕ} (i : Fin (m + 1)) : Fin (2 * (m + 1)) :=
  ⟨(m + 2 + i.val) % (2 * (m + 1)), Nat.mod_lt _ (by omega)⟩

private def idxB {m : ℕ} (hm : 1 ≤ m) (j : Fin (m + 2)) : Fin (2 * (m + 1)) :=
  ⟨j.val + 1, by omega⟩

private lemma pA_pB_inj {V : Type*} {m : ℕ} (hm : 1 ≤ m) {x₁ x₂ : Fin (2 * (m + 1)) → V}
    (hA : (fun i ↦ x₁ (idxA i)) = (fun i ↦ x₂ (idxA i)))
    (hB : (fun j ↦ x₁ (idxB hm j)) = (fun j ↦ x₂ (idxB hm j))) : x₁ = x₂ := by
  ext u
  by_cases hu0 : u.val = 0
  · rw [show u = idxA (Fin.last m) from Fin.ext (by
      simp [idxA, show m + 2 + m = 2 * (m + 1) by omega, hu0])]
    exact congrFun hA (Fin.last m)
  · by_cases huB : u.val ≤ m + 2
    · rw [show u = idxB hm ⟨u.val - 1, by omega⟩ from Fin.ext (by simp [idxB]; omega)]
      exact congrFun hB ⟨u.val - 1, by omega⟩
    · rw [show u = idxA ⟨u.val - (m + 2), by omega⟩ from Fin.ext (by
        simp [idxA, show m + 2 + (u.val - (m + 2)) = u.val by omega, Nat.mod_eq_of_lt u.isLt])]
      exact congrFun hA ⟨u.val - (m + 2), by omega⟩

private lemma isAlternatingTuple_rotate {V : Type*} {k : ℕ} {X₁ X₂ : Finset V}
    {x : Fin (2 * k) → V} (j : Fin (2 * k))
    (hx : IsAlternatingTuple X₁ X₂ x ∨ IsAlternatingTuple X₂ X₁ x) :
    IsAlternatingTuple X₁ X₂ (fun i ↦ x (j + i)) ∨
      IsAlternatingTuple X₂ X₁ (fun i ↦ x (j + i)) := by
  have hpar : ∀ i : Fin (2 * k), (j + i).val % 2 = (j.val + i.val) % 2 := fun i ↦ by
    rw [Fin.val_add]; exact Nat.mod_mod_of_dvd (j.val + i.val) ⟨k, rfl⟩
  have hstep : ∀ A B : Finset V, IsAlternatingTuple A B x →
      IsAlternatingTuple A B (fun i ↦ x (j + i)) ∨
        IsAlternatingTuple B A (fun i ↦ x (j + i)) := fun A B hAB ↦ by
    by_cases hj : j.val % 2 = 0
    · exact Or.inl fun i ↦ by
        simpa [show (j + i).val % 2 = i.val % 2 by rw [hpar]; omega] using hAB (j + i)
    · refine Or.inr fun i ↦ ?_
      by_cases hi : i.val % 2 = 0
      · simpa [hi, show (j + i).val % 2 ≠ 0 by rw [hpar]; omega] using hAB (j + i)
      · simpa [hi, show (j + i).val % 2 = 0 by rw [hpar]; omega] using hAB (j + i)
  exact hx.elim (hstep X₁ X₂) fun h ↦ (hstep X₂ X₁ h).symm

private lemma isAlternatingTuple_reflect {V : Type*} {k : ℕ} [NeZero (2 * k)] {X₁ X₂ : Finset V}
    {x : Fin (2 * k) → V} (hx : IsAlternatingTuple X₁ X₂ x ∨ IsAlternatingTuple X₂ X₁ x) :
    IsAlternatingTuple X₁ X₂ (fun i ↦ x (-i)) ∨ IsAlternatingTuple X₂ X₁ (fun i ↦ x (-i)) := by
  have hpar : ∀ i : Fin (2 * k), (-i).val % 2 = i.val % 2 := fun i ↦ by
    by_cases hi0 : i = 0
    · simp [hi0]
    · rw [Fin.val_neg, ite_eq_right_iff.mpr fun h ↦ absurd h hi0]; have := i.isLt; omega
  exact hx.imp (fun h i ↦ by simpa [hpar i] using h (-i)) (fun h i ↦ by simpa [hpar i] using h (-i))

end AsymmetricAux

section AsymmetricProof

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma pA_mem_homPathFinset {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (2 * (m + 1)) → V} (hx : x ∈ closedWalkFinset G (2 * (m + 1))) :
    (fun i : Fin (m + 1) ↦ x (idxA i)) ∈ homPathFinset G m (x ⟨m + 2, by omega⟩) (x 0) := by
  rw [mem_closedWalkFinset_iff_add_one] at hx; rw [mem_homPathFinset]
  refine ⟨congrArg x (Fin.ext (by simp [idxA, Nat.mod_eq_of_lt (by omega : m + 2 < 2 * (m + 1))])),
    congrArg x (Fin.ext (by simp [idxA, show m + 2 + m = 2 * (m + 1) by omega])), fun i ↦ ?_⟩
  rw [show idxA i.succ = idxA i.castSucc + 1 from Fin.ext (by
    simp [idxA, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1)),
      Nat.mod_add_mod, add_assoc])]
  exact hx (idxA i.castSucc)

private lemma pB_mem_homPathFinset {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (2 * (m + 1)) → V} (hx : x ∈ closedWalkFinset G (2 * (m + 1))) :
    (fun j : Fin (m + 2) ↦ x (idxB hm j)) ∈
      homPathFinset G (m + 1) (x 1) (x ⟨m + 2, by omega⟩) := by
  rw [mem_closedWalkFinset_iff_add_one] at hx; rw [mem_homPathFinset]
  refine ⟨congrArg x (Fin.ext (by simp [idxB, Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))])),
    congrArg x (Fin.ext (by simp [idxB])), fun j ↦ ?_⟩
  rw [show idxB hm j.succ = idxB hm j.castSucc + 1 from Fin.ext (by
    simp [idxB, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1)),
      Nat.mod_eq_of_lt (by omega : j.val + 1 + 1 < 2 * (m + 1))])]
  exact hx (idxB hm j.castSucc)

variable (G : SimpleGraph V) [DecidableRel G.Adj] (X₁ X₂ : Finset V) (R : V → V → Prop)
  [DecidableRel R]

private lemma card_dyadicCell_le_alpha {m : ℕ} (hm : 1 ≤ m) {Δ₁ : ℝ} (hΔ₁ : 0 ≤ Δ₁)
    (hX₁_deg : ∀ v ∈ X₁, ((G.neighborFinset v ∩ X₂).card : ℝ) ≤ Δ₁) (r t : ℕ) :
    ((dyadicCell G X₁ X₂ R hm r t).card : ℝ) ≤
      ((pathBucket G m r).card : ℝ) * Δ₁ * (2 : ℝ) ^ (t + 1) := by
  let pA : (Fin (2 * (m + 1)) → V) → (Fin (m + 1) → V) := fun x i ↦ x (idxA i)
  let pB : (Fin (2 * (m + 1)) → V) → (Fin (m + 2) → V) := fun x j ↦ x (idxB hm j)
  have h0A : idxA (0 : Fin (m + 1)) = ⟨m + 2, by omega⟩ :=
    Fin.ext (by simp [idxA, Nat.mod_eq_of_lt (by omega : m + 2 < 2 * (m + 1))])
  have hlA : idxA (Fin.last m) = 0 :=
    Fin.ext (by simp [idxA, show m + 2 + m = 2 * (m + 1) by omega])
  have h1v : (1 : Fin (2 * (m + 1))).val = 1 := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))]
  rw [mul_assoc]
  refine card_le_mul_of_mapsTo (f := pA) (t := pathBucket G m r) (fun x hx ↦ ?_) fun q _ ↦ ?_
  · have hmem := mem_homPathFinset.mp (pA_mem_homPathFinset hm
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
    simp only [pathBucket, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hmem.2.2, by dsimp only [pA]; rw [hmem.1, hmem.2.1]; exact (Finset.mem_filter.mp hx).2.1⟩
  · by_cases hqX : q (Fin.last m) ∈ X₁
    · let F := (dyadicCell G X₁ X₂ R hm r t).filter fun x ↦ pA x = q
      have hmapY : ∀ x ∈ F, x 1 ∈ G.neighborFinset (q (Fin.last m)) ∩ X₂ := fun x hxF ↦ by
        have hxS := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxF).1).1
        have hx0 : x 0 = q (Fin.last m) := by
          simpa [pA, hlA] using congrFun (Finset.mem_filter.mp hxF).2 (Fin.last m)
        exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr
          (by rw [← hx0]; simpa using (mem_closedWalkFinset_iff_add_one.mp hxS.1) 0),
          by simpa [IsAlternatingTuple, h1v] using hxS.2.1 1⟩
      have hfibY : ∀ y ∈ G.neighborFinset (q (Fin.last m)) ∩ X₂,
          ((F.filter fun x ↦ x 1 = y).card : ℝ) ≤ (2 : ℝ) ^ (t + 1) := fun y _ ↦
        card_le_two_pow_succ_of_injOn (u := homPathFinset G (m + 1) y (q 0)) (f := pB)
          fun ⟨x₀, hx₀⟩ ↦ by
            have hx₀F := Finset.mem_filter.mp hx₀
            have hx₀m2 : x₀ ⟨m + 2, by omega⟩ = q 0 := by
              simpa [pA, h0A] using congrFun (Finset.mem_filter.mp hx₀F.1).2 0
            refine ⟨by simpa [homPathCount_def, hx₀F.2, hx₀m2] using
                (Finset.mem_filter.mp (Finset.mem_filter.mp hx₀F.1).1).2.2, fun x hx ↦ ?_,
              fun x₁ hx₁ x₂ hx₂ hB ↦ pA_pB_inj hm ((Finset.mem_filter.mp
                (Finset.mem_filter.mp hx₁).1).2.trans (Finset.mem_filter.mp
                (Finset.mem_filter.mp hx₂).1).2.symm) hB⟩
            have hxF := Finset.mem_filter.mp hx
            have hxm2 : x ⟨m + 2, by omega⟩ = q 0 := by
              simpa [pA, h0A] using congrFun (Finset.mem_filter.mp hxF.1).2 0
            simpa [hxF.2, hxm2] using pB_mem_homPathFinset hm
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxF.1).1).1).1
      exact (card_le_mul_of_mapsTo hmapY hfibY).trans
        (mul_le_mul_of_nonneg_right (hX₁_deg (q (Fin.last m)) hqX) (by positivity))
    · have hemp : (dyadicCell G X₁ X₂ R hm r t).filter (fun x ↦ pA x = q) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        have hx0 : x 0 = q (Fin.last m) := by
          simpa [pA, hlA] using congrFun (Finset.mem_filter.mp hx).2 (Fin.last m)
        exact hqX (hx0 ▸ by simpa [IsAlternatingTuple] using
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2.1 0)
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity

private lemma card_dyadicCell_le_beta {m : ℕ} (hm : 1 ≤ m) {s₂ : ℝ} (hs₂ : 0 ≤ s₂)
    (hX₂_rel : ∀ u : V, ∀ v ∈ X₂, (((G.neighborFinset v ∩ X₁).filter (R u ·)).card : ℝ) ≤ s₂)
    (r t : ℕ) :
    ((dyadicCell G X₁ X₂ R hm r t).card : ℝ) ≤
      ((pathBucket G (m + 1) t).card : ℝ) * ((m + 1 : ℕ) : ℝ) * s₂ * (2 : ℝ) ^ (r + 1) := by
  let pA : (Fin (2 * (m + 1)) → V) → (Fin (m + 1) → V) := fun x i ↦ x (idxA i)
  let pB : (Fin (2 * (m + 1)) → V) → (Fin (m + 2) → V) := fun x j ↦ x (idxB hm j)
  have h0B : idxB hm 0 = 1 :=
    Fin.ext (by simp [idxB, Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))])
  have hlB : idxB hm (Fin.last (m + 1)) = ⟨m + 2, by omega⟩ := Fin.ext (by simp [idxB])
  have h1v : (1 : Fin (2 * (m + 1))).val = 1 := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))]
  rw [show ((pathBucket G (m + 1) t).card : ℝ) * ((m + 1 : ℕ) : ℝ) * s₂ * (2 : ℝ) ^ (r + 1) =
    ((pathBucket G (m + 1) t).card : ℝ) * (((m + 1 : ℕ) : ℝ) * s₂ * (2 : ℝ) ^ (r + 1)) by ring]
  refine card_le_mul_of_mapsTo (f := pB) (t := pathBucket G (m + 1) t) (fun x hx ↦ ?_) fun q _ ↦ ?_
  · have hmem := mem_homPathFinset.mp (pB_mem_homPathFinset hm
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
    simp only [pathBucket, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hmem.2.2, by dsimp only [pB]; rw [hmem.1, hmem.2.1]; exact (Finset.mem_filter.mp hx).2.2⟩
  · by_cases hqX : q 0 ∈ X₂
    · let F := (dyadicCell G X₁ X₂ R hm r t).filter fun x ↦ pB x = q
      have hcov : F ⊆ (Finset.univ : Finset (Fin (m + 1))).biUnion fun j ↦
          F.filter (fun x ↦ R (q j.castSucc) (x 0)) := fun x hxF ↦ by
        obtain ⟨d, hd1, hdm, hRd⟩ :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxF).1).1).2.2
        let j : Fin (m + 1) := ⟨d.val - 1, by omega⟩
        have hxd : x d = q j.castSucc := by
          rw [show d = idxB hm j.castSucc from Fin.ext (by simp [idxB, j]; omega),
            ← (Finset.mem_filter.mp hxF).2]
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hxF, hxd ▸ hRd⟩⟩
      have hFj_le : ∀ j : Fin (m + 1),
          ((F.filter (fun x ↦ R (q j.castSucc) (x 0))).card : ℝ) ≤ s₂ * (2 : ℝ) ^ (r + 1) := by
        intro j
        let Fj := F.filter (fun x ↦ R (q j.castSucc) (x 0))
        let Yj := (G.neighborFinset (q 0) ∩ X₁).filter (R (q j.castSucc) ·)
        have hmapY : ∀ x ∈ Fj, x 0 ∈ Yj := fun x hxFj ↦ by
          have hxF := (Finset.mem_filter.mp hxFj).1
          have hxS := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxF).1).1
          have hx1 : x 1 = q 0 := by simpa [pB, h0B] using congrFun (Finset.mem_filter.mp hxF).2 0
          have hadj01 : G.Adj (x 0) (x 1) := by
            simpa using (mem_closedWalkFinset_iff_add_one.mp hxS.1) 0
          exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
            ⟨(mem_neighborFinset G _ _).mpr (hx1 ▸ hadj01.symm),
              by simpa [IsAlternatingTuple] using hxS.2.1 0⟩, (Finset.mem_filter.mp hxFj).2⟩
        have hfibY : ∀ y ∈ Yj, ((Fj.filter fun x ↦ x 0 = y).card : ℝ) ≤ (2 : ℝ) ^ (r + 1) :=
          fun y _ ↦ card_le_two_pow_succ_of_injOn (u := homPathFinset G m (q (Fin.last (m + 1))) y)
            (f := pA) fun ⟨x₀, hx₀⟩ ↦ by
              have hx₀y := Finset.mem_filter.mp hx₀
              have hx₀F := (Finset.mem_filter.mp hx₀y.1).1
              have hx₀m2 : x₀ ⟨m + 2, by omega⟩ = q (Fin.last (m + 1)) := by
                simpa [pB, hlB] using congrFun (Finset.mem_filter.mp hx₀F).2 (Fin.last (m + 1))
              refine ⟨by simpa [homPathCount_def, hx₀y.2, hx₀m2] using
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hx₀F).1).2.1, fun x hx ↦ ?_,
                fun x₁ hx₁ x₂ hx₂ hA ↦ pA_pB_inj hm hA ((Finset.mem_filter.mp (Finset.mem_filter.mp
                  (Finset.mem_filter.mp hx₁).1).1).2.trans (Finset.mem_filter.mp
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).1).2.symm)⟩
              have hxy := Finset.mem_filter.mp hx
              have hxF := (Finset.mem_filter.mp hxy.1).1
              have hxm2 : x ⟨m + 2, by omega⟩ = q (Fin.last (m + 1)) := by
                simpa [pB, hlB] using congrFun (Finset.mem_filter.mp hxF).2 (Fin.last (m + 1))
              simpa [hxy.2, hxm2] using pA_mem_homPathFinset hm
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxF).1).1).1
        exact (card_le_mul_of_mapsTo hmapY hfibY).trans
          (mul_le_mul_of_nonneg_right (hX₂_rel (q j.castSucc) (q 0) hqX) (by positivity))
      have hF_le : (F.card : ℝ) ≤
          ∑ j : Fin (m + 1), ((F.filter fun x ↦ R (q j.castSucc) (x 0)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      exact hF_le.trans ((Finset.sum_le_sum fun j _ ↦ hFj_le j).trans (by simp [mul_assoc]))
    · have hemp : (dyadicCell G X₁ X₂ R hm r t).filter (fun x ↦ pB x = q) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        have hx1 : x 1 = q 0 := by simpa [pB, h0B] using congrFun (Finset.mem_filter.mp hx).2 0
        exact hqX (hx1 ▸ by simpa [IsAlternatingTuple, h1v] using
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2.1 1)
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity

private lemma anchoredHomCycles_eq_empty_of_zero {m : ℕ} (hm : 1 ≤ m) {Δ₁ s₂ : ℝ}
    (hX₁_deg : ∀ v ∈ X₁, ((G.neighborFinset v ∩ X₂).card : ℝ) ≤ Δ₁)
    (hX₂_rel : ∀ u : V, ∀ v ∈ X₂, (((G.neighborFinset v ∩ X₁).filter (R u ·)).card : ℝ) ≤ s₂)
    (hzero : Δ₁ * (homEvenCycleCount G m : ℝ) = 0 ∨
      ((m + 1 : ℕ) : ℝ) * s₂ * (homEvenCycleCount G (m + 1) : ℝ) = 0) :
    anchoredHomCycles G X₁ X₂ R m = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
  have hx' := Finset.mem_filter.mp hx
  rcases hx'.2 with ⟨halt, d, -, -, hR⟩
  have h1v : (1 : Fin (2 * (m + 1))).val = 1 := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))]
  have hx0 : x 0 ∈ X₁ := by simpa [IsAlternatingTuple] using halt 0
  have hx1 : x 1 ∈ X₂ := by simpa [IsAlternatingTuple, h1v] using halt 1
  have hadj : G.Adj (x 0) (x 1) := by simpa using (mem_closedWalkFinset_iff_add_one.mp hx'.1) 0
  have hΔ1 : 0 < Δ₁ := by
    have h1 : (1 : ℝ) ≤ ((G.neighborFinset (x 0) ∩ X₂).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr
        ⟨x 1, Finset.mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr hadj, hx1⟩⟩
    linarith [hX₁_deg (x 0) hx0]
  have hs2 : 0 < s₂ := by
    have h1 : (1 : ℝ) ≤ (((G.neighborFinset (x 1) ∩ X₁).filter (R (x d) ·)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨x 0, Finset.mem_filter.mpr
        ⟨Finset.mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr hadj.symm, hx0⟩, hR⟩⟩
    linarith [hX₂_rel (x d) (x 1) hx1]
  have hcm : (0 : ℝ) < (homEvenCycleCount G m : ℝ) := by
    have hp : 0 < homPathCount G m (x ⟨m + 2, by omega⟩) (x 0) :=
      Finset.card_pos.mpr ⟨_, pA_mem_homPathFinset hm hx'.1⟩
    have hle := homPathCount_sq_le_homEvenCycleCount G m (x ⟨m + 2, by omega⟩) (x 0)
    exact_mod_cast (show 0 < homEvenCycleCount G m by nlinarith)
  have hck : (0 : ℝ) < (homEvenCycleCount G (m + 1) : ℝ) := by
    rw [homEvenCycleCount_succ]; exact_mod_cast Finset.card_pos.mpr ⟨x, hx'.1⟩
  rcases hzero with hA0 | hB0
  · exact (mul_pos hΔ1 hcm).ne' hA0
  · exact (mul_pos (mul_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)) hs2) hck).ne' hB0

private lemma card_anchored_homCycles_le {m : ℕ} (hm : 1 ≤ m) {Δ₁ s₂ : ℝ} (hΔ₁ : 0 ≤ Δ₁)
    (hs₂ : 0 ≤ s₂) (hX₁_deg : ∀ v ∈ X₁, ((G.neighborFinset v ∩ X₂).card : ℝ) ≤ Δ₁)
    (hX₂_rel : ∀ u : V, ∀ v ∈ X₂, (((G.neighborFinset v ∩ X₁).filter (R u ·)).card : ℝ) ≤ s₂) :
    ((anchoredHomCycles G X₁ X₂ R m).card : ℝ) ≤
      8 * Real.sqrt (((m + 1 : ℕ) : ℝ) * Δ₁ * s₂ *
        (homEvenCycleCount G m : ℝ) * (homEvenCycleCount G (m + 1) : ℝ)) := by
  let A_val : ℝ := Δ₁ * (homEvenCycleCount G m : ℝ)
  let B_val : ℝ := ((m + 1 : ℕ) : ℝ) * s₂ * (homEvenCycleCount G (m + 1) : ℝ)
  by_cases hzero : A_val = 0 ∨ B_val = 0
  · rw [anchoredHomCycles_eq_empty_of_zero G X₁ X₂ R hm hX₁_deg hX₂_rel hzero, Finset.card_empty,
      Nat.cast_zero]; positivity
  push Not at hzero
  have hA_pos : 0 < A_val := lt_of_le_of_ne (mul_nonneg hΔ₁ (Nat.cast_nonneg _)) (Ne.symm hzero.1)
  have hB_pos : 0 < B_val :=
    lt_of_le_of_ne (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hs₂) (Nat.cast_nonneg _))
      (Ne.symm hzero.2)
  let N : ℕ := homEvenCycleCount G m + homEvenCycleCount G (m + 1) + 1
  have hS_decomp : (anchoredHomCycles G X₁ X₂ R m).card =
      ∑ r ∈ Finset.range N, ∑ t ∈ Finset.range N, (dyadicCell G X₁ X₂ R hm r t).card := by
    rw [← Finset.sum_product']
    have hmap : ∀ x ∈ anchoredHomCycles G X₁ X₂ R m,
        (Nat.log 2 (homPathCount G m (x ⟨m + 2, by omega⟩) (x 0)),
          Nat.log 2 (homPathCount G (m + 1) (x 1) (x ⟨m + 2, by omega⟩))) ∈
          Finset.range N ×ˢ Finset.range N := fun x _ ↦ by
      have hb : ∀ (t : ℕ) (a b : V), Nat.log 2 (homPathCount G t a b) ≤ homEvenCycleCount G t :=
        fun t a b ↦ (Nat.log_le_self 2 _).trans
          (by have := homPathCount_sq_le_homEvenCycleCount G t a b; nlinarith)
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; dsimp only [N]
      exact ⟨by have := hb m (x ⟨m + 2, by omega⟩) (x 0); omega,
        by have := hb (m + 1) (x 1) (x ⟨m + 2, by omega⟩); omega⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    exact Finset.sum_congr rfl fun rt _ ↦ congrArg Finset.card
      (by ext x; simp [dyadicCell, Prod.ext_iff])
  let lam : ℝ := Real.sqrt (B_val / A_val)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
  obtain ⟨q, hq_le, hq_lt⟩ := exists_zpow_two_between hlam_pos
  have hα_sum : ∑ r ∈ Finset.range N, ((pathBucket G m r).card : ℝ) * (2 : ℝ) ^ r ≤
      (homEvenCycleCount G m : ℝ) := by exact_mod_cast sum_pathBucket_le G m N
  have hβ_sum : ∑ t ∈ Finset.range N, ((pathBucket G (m + 1) t).card : ℝ) * (2 : ℝ) ^ t ≤
      (homEvenCycleCount G (m + 1) : ℝ) := by exact_mod_cast sum_pathBucket_le G (m + 1) N
  have hsplit : ((anchoredHomCycles G X₁ X₂ R m).card : ℝ) =
      ∑ r ∈ Finset.range N, ∑ t ∈ (Finset.range N).filter (fun t : ℕ ↦ (t : ℤ) < (r : ℤ) + q),
        ((dyadicCell G X₁ X₂ R hm r t).card : ℝ) +
      ∑ t ∈ Finset.range N, ∑ r ∈ (Finset.range N).filter (fun r : ℕ ↦ (r : ℤ) ≤ (t : ℤ) - q),
        ((dyadicCell G X₁ X₂ R hm r t).card : ℝ) := by
    rw [hS_decomp, Nat.cast_sum]; simp_rw [Nat.cast_sum]
    have hi : ∀ r ∈ Finset.range N,
        ∑ t ∈ Finset.range N, ((dyadicCell G X₁ X₂ R hm r t).card : ℝ) =
          ∑ t ∈ (Finset.range N).filter (fun t : ℕ ↦ (t : ℤ) < (r : ℤ) + q),
            ((dyadicCell G X₁ X₂ R hm r t).card : ℝ) +
          ∑ t ∈ (Finset.range N).filter (fun t : ℕ ↦ ¬ ((t : ℤ) < (r : ℤ) + q)),
            ((dyadicCell G X₁ X₂ R hm r t).card : ℝ) :=
      fun r _ ↦ (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [Finset.sum_congr rfl hi, Finset.sum_add_distrib]
    congr 1; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r _ ↦ by
      simp [show (¬ ((t : ℤ) < (r : ℤ) + q)) ↔ (r : ℤ) ≤ (t : ℤ) - q by omega]
  have hsum1 : ∑ r ∈ Finset.range N,
      ∑ t ∈ (Finset.range N).filter (fun t : ℕ ↦ (t : ℤ) < (r : ℤ) + q),
        ((dyadicCell G X₁ X₂ R hm r t).card : ℝ) ≤ 4 * A_val * lam := by
    have h1 : _ ≤ ∑ r ∈ Finset.range N,
        ((pathBucket G m r).card : ℝ) * Δ₁ * (2 * (2 : ℝ) ^ ((r : ℤ) + q)) :=
      Finset.sum_le_sum fun r _ ↦ (Finset.sum_le_sum fun t _ ↦
        card_dyadicCell_le_alpha G X₁ X₂ R hm hΔ₁ hX₁_deg r t).trans (by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_two_pow_lt_int N ((r : ℤ) + q)) (by positivity))
    have h2 : ∑ r ∈ Finset.range N,
        ((pathBucket G m r).card : ℝ) * Δ₁ * (2 * (2 : ℝ) ^ ((r : ℤ) + q)) =
        2 * Δ₁ * (2 : ℝ) ^ q *
          ∑ r ∈ Finset.range N, ((pathBucket G m r).card : ℝ) * (2 : ℝ) ^ r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]; ring
    exact h1.trans (h2 ▸ (mul_le_mul (mul_le_mul_of_nonneg_left hq_lt.le (by positivity)) hα_sum
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans
      (le_of_eq (by dsimp only [A_val]; ring)))
  have hsum2 : ∑ t ∈ Finset.range N,
      ∑ r ∈ (Finset.range N).filter (fun r : ℕ ↦ (r : ℤ) ≤ (t : ℤ) - q),
        ((dyadicCell G X₁ X₂ R hm r t).card : ℝ) ≤ 4 * B_val * lam⁻¹ := by
    have h1 : _ ≤ ∑ t ∈ Finset.range N, ((pathBucket G (m + 1) t).card : ℝ) * ((m + 1 : ℕ) : ℝ) *
        s₂ * (4 * (2 : ℝ) ^ ((t : ℤ) - q)) :=
      Finset.sum_le_sum fun t _ ↦ (Finset.sum_le_sum fun r _ ↦
        card_dyadicCell_le_beta G X₁ X₂ R hm hs₂ hX₂_rel r t).trans (by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_two_pow_le_int N ((t : ℤ) - q)) (by positivity))
    have h2 : ∑ t ∈ Finset.range N, ((pathBucket G (m + 1) t).card : ℝ) * ((m + 1 : ℕ) : ℝ) *
        s₂ * (4 * (2 : ℝ) ^ ((t : ℤ) - q)) =
        4 * ((m + 1 : ℕ) : ℝ) * s₂ * ((2 : ℝ) ^ q)⁻¹ *
          ∑ t ∈ Finset.range N, ((pathBucket G (m + 1) t).card : ℝ) * (2 : ℝ) ^ t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv]; ring
    exact h1.trans (h2 ▸ (mul_le_mul
      (mul_le_mul_of_nonneg_left (inv_anti₀ hlam_pos hq_le) (by positivity))
      hβ_sum (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans
      (le_of_eq (by dsimp only [B_val]; ring)))
  have h1 : A_val * lam = Real.sqrt (A_val * B_val) := by
    rw [← Real.sqrt_sq (mul_nonneg hA_pos.le hlam_pos.le)]; congr 1
    dsimp only [lam]; rw [mul_pow, Real.sq_sqrt (div_nonneg hB_pos.le hA_pos.le)]
    field_simp [hA_pos.ne']
  have h2 : B_val * lam⁻¹ = Real.sqrt (A_val * B_val) := by
    rw [← Real.sqrt_sq (mul_nonneg hB_pos.le (inv_nonneg.mpr hlam_pos.le))]; congr 1
    dsimp only [lam]; rw [mul_pow, inv_pow, Real.sq_sqrt (div_nonneg hB_pos.le hA_pos.le)]
    field_simp [hA_pos.ne', hB_pos.ne']
  rw [hsplit]
  exact (add_le_add hsum1 hsum2).trans (le_of_eq (by
    rw [show 4 * A_val * lam + 4 * B_val * lam⁻¹ = 8 * Real.sqrt (A_val * B_val) by linarith]
    congr 2; dsimp only [A_val, B_val]; ring))

private lemma card_badAlternatingHomCycles_le_anchored (m : ℕ) :
    (badAlternatingHomCycles G X₁ X₂ R (m + 1)).card ≤
      ((anchoredHomCycles G X₁ X₂ R m).card + (anchoredHomCycles G X₂ X₁ R m).card) *
        (4 * (m + 1)) := by
  have : NeZero (2 * (m + 1)) := ⟨by omega⟩
  let S₁ := anchoredHomCycles G X₁ X₂ R m
  let S₂ := anchoredHomCycles G X₂ X₁ R m
  let φ : (Fin (2 * (m + 1)) → V) × Fin (2 * (m + 1)) × Bool → (Fin (2 * (m + 1)) → V) :=
    fun ⟨z, j, b⟩ ↦ if b then fun i ↦ z (j - i) else fun i ↦ z (i - j)
  have hcov : badAlternatingHomCycles G X₁ X₂ R (m + 1) ⊆
      ((S₁ ∪ S₂) ×ˢ ((Finset.univ : Finset (Fin (2 * (m + 1)))) ×ˢ
        (Finset.univ : Finset Bool))).image φ := by
    intro x hx
    rw [badAlternatingHomCycles_def, Finset.mem_filter, mem_closedWalkFinset_iff_add_one] at hx
    rcases hx with ⟨hwalk, halt, i, j, hij, hR⟩
    let y : Fin (2 * (m + 1)) → V := fun t ↦ x (j + t)
    have hy_walk : y ∈ closedWalkFinset G (2 * (m + 1)) := by
      rw [mem_closedWalkFinset_iff_add_one]; intro t; simpa [y, add_assoc] using hwalk (j + t)
    have hy_alt := isAlternatingTuple_rotate j halt
    let d : Fin (2 * (m + 1)) := i - j
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hij
    have hd_pos : 1 ≤ d.val := by have : d.val ≠ 0 := fun h0 ↦ hd_ne (Fin.ext h0); omega
    have hy_R : R (y d) (y 0) := by simpa [y, d] using hR
    rw [Finset.mem_image]
    by_cases hd_le : d.val ≤ m + 1
    · refine ⟨(y, j, false), ?_, by ext t; simp [φ, y]⟩
      simp only [Finset.mem_product, Finset.mem_union, Finset.mem_univ, and_true]
      exact hy_alt.imp (fun h ↦ Finset.mem_filter.mpr ⟨hy_walk, h, d, hd_pos, hd_le, hy_R⟩)
        (fun h ↦ Finset.mem_filter.mpr ⟨hy_walk, h, d, hd_pos, hd_le, hy_R⟩)
    · let z : Fin (2 * (m + 1)) → V := fun t ↦ y (-t)
      have hz_walk : z ∈ closedWalkFinset G (2 * (m + 1)) := by
        rw [mem_closedWalkFinset_iff_add_one]; intro t
        have hyw := mem_closedWalkFinset_iff_add_one.mp hy_walk (-(t + 1))
        rw [show -(t + 1) + 1 = -t by abel] at hyw; exact hyw.symm
      have hnd_val : (-d).val = 2 * (m + 1) - d.val := by
        rw [Fin.val_neg, ite_eq_right_iff.mpr fun h ↦ absurd h hd_ne]
      have hnd_pos : 1 ≤ (-d).val := by have := d.isLt; omega
      have hnd_le : (-d).val ≤ m + 1 := by omega
      refine ⟨(z, j, true), ?_, by ext t; simp only [φ, ite_true, z, y]; congr 1; abel⟩
      simp only [Finset.mem_product, Finset.mem_union, Finset.mem_univ, and_true]
      exact (isAlternatingTuple_reflect hy_alt).imp
        (fun h ↦ Finset.mem_filter.mpr ⟨hz_walk, h, -d, hnd_pos, hnd_le, by simpa [z] using hy_R⟩)
        (fun h ↦ Finset.mem_filter.mpr ⟨hz_walk, h, -d, hnd_pos, hnd_le, by simpa [z] using hy_R⟩)
  refine (Finset.card_le_card hcov).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_bool, show 2 * (m + 1) * 2 = 4 * (m + 1) by ring]
  exact Nat.mul_le_mul_right _ (Finset.card_union_le S₁ S₂)

/-- **Asymmetric degenerate homomorphic even-cycle bound**: for `k ≥ 2`, `0 ≤ ℓ ≤ k - 1`, and
subsets `X₁, X₂ ⊆ V` with degree bounds `Δ₁, Δ₂` and `R`-degree bounds `s₁, s₂` across
`(X₁, X₂)`, the count of alternating bad homomorphic `2k`-cycles is at most
`64 * k^(3/2) * max(Δ₁ s₂, Δ₂ s₁)^(1/2) * hom(C_{2ℓ}, G)^(1/(2(k-ℓ))) *`
`hom(C_{2k}, G)^(1 - 1/(2(k-ℓ)))`. -/
theorem card_bad_homEvenCycle_le {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : ℓ ≤ k - 1)
    {Δ₁ Δ₂ s₁ s₂ : ℝ} (hΔ₁ : 0 ≤ Δ₁) (hΔ₂ : 0 ≤ Δ₂) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hX₁_deg : ∀ v ∈ X₁, ((G.neighborFinset v ∩ X₂).card : ℝ) ≤ Δ₁)
    (hX₁_rel : ∀ u : V, ∀ v ∈ X₁, (((G.neighborFinset v ∩ X₂).filter (R u ·)).card : ℝ) ≤ s₁)
    (hX₂_deg : ∀ v ∈ X₂, ((G.neighborFinset v ∩ X₁).card : ℝ) ≤ Δ₂)
    (hX₂_rel : ∀ u : V, ∀ v ∈ X₂, (((G.neighborFinset v ∩ X₁).filter (R u ·)).card : ℝ) ≤ s₂) :
    ((badAlternatingHomCycles G X₁ X₂ R k).card : ℝ) ≤
      64 * (k : ℝ) ^ ((3 : ℝ) / 2) * (max (Δ₁ * s₂) (Δ₂ * s₁)) ^ ((1 : ℝ) / 2) *
        (homEvenCycleCount G ℓ : ℝ) ^ ((1 : ℝ) / (2 * ((k - ℓ : ℕ) : ℝ))) *
        (homEvenCycleCount G k : ℝ) ^ (1 - (1 : ℝ) / (2 * ((k - ℓ : ℕ) : ℝ))) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  let M : ℝ := max (Δ₁ * s₂) (Δ₂ * s₁)
  have hM_nn : 0 ≤ M := le_trans (mul_nonneg hΔ₁ hs₂) (le_max_left _ _)
  have hS_bound : ∀ {a b : ℝ}, a * b ≤ M →
      8 * Real.sqrt (((m + 1 : ℕ) : ℝ) * a * b *
        (homEvenCycleCount G m : ℝ) * (homEvenCycleCount G (m + 1) : ℝ)) ≤
      8 * Real.sqrt (((m + 1 : ℕ) : ℝ) * M *
        (homEvenCycleCount G m : ℝ) * (homEvenCycleCount G (m + 1) : ℝ)) := by
    intro a b hab
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
    have h1 : ((m + 1 : ℕ) : ℝ) * a * b ≤ ((m + 1 : ℕ) : ℝ) * M := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have hS1 := (card_anchored_homCycles_le G X₁ X₂ R hm hΔ₁ hs₂ hX₁_deg hX₂_rel).trans
    (hS_bound (le_max_left _ _))
  have hS2 := (card_anchored_homCycles_le G X₂ X₁ R hm hΔ₂ hs₁ hX₂_deg hX₁_rel).trans
    (hS_bound (le_max_right _ _))
  have hstep1 : ((badAlternatingHomCycles G X₁ X₂ R (m + 1)).card : ℝ) ≤
      64 * ((m + 1 : ℕ) : ℝ) * Real.sqrt (((m + 1 : ℕ) : ℝ) * M *
        (homEvenCycleCount G m : ℝ) * (homEvenCycleCount G (m + 1) : ℝ)) := by
    have hcast : ((badAlternatingHomCycles G X₁ X₂ R (m + 1)).card : ℝ) ≤
        (((anchoredHomCycles G X₁ X₂ R m).card : ℝ) +
          ((anchoredHomCycles G X₂ X₁ R m).card : ℝ)) * (4 * ((m + 1 : ℕ) : ℝ)) := by
      exact_mod_cast card_badAlternatingHomCycles_le_anchored G X₁ X₂ R m
    nlinarith
  have hpred := homEvenCycleCount_pred_le G hk hℓ
  simp only [Nat.add_sub_cancel] at hpred
  let d : ℝ := (((m + 1) - ℓ : ℕ) : ℝ)
  have hd_ge1 : (1 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast (by omega : 1 ≤ (m + 1) - ℓ)
  have hd_pos : 0 < d := by linarith
  have hk_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcm_nn : (0 : ℝ) ≤ (homEvenCycleCount G m : ℝ) := Nat.cast_nonneg _
  have hck_nn : (0 : ℝ) ≤ (homEvenCycleCount G (m + 1) : ℝ) := Nat.cast_nonneg _
  have hcl_nn : (0 : ℝ) ≤ (homEvenCycleCount G ℓ : ℝ) := Nat.cast_nonneg _
  rw [Real.sqrt_mul (mul_nonneg (mul_nonneg hk_nn hM_nn) hcm_nn),
    Real.sqrt_mul (mul_nonneg hk_nn hM_nn), Real.sqrt_mul hk_nn,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow] at hstep1
  have hk32 : ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) =
      ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
    conv_lhs => arg 1; rw [← Real.rpow_one ((m + 1 : ℕ) : ℝ)]
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]; norm_num
  have hhom_le : (homEvenCycleCount G m : ℝ) ^ ((1 : ℝ) / 2) *
        (homEvenCycleCount G (m + 1) : ℝ) ^ ((1 : ℝ) / 2) ≤
      (homEvenCycleCount G ℓ : ℝ) ^ ((1 : ℝ) / (2 * d)) *
        (homEvenCycleCount G (m + 1) : ℝ) ^ (1 - (1 : ℝ) / (2 * d)) := by
    have h1 := Real.rpow_le_rpow hcm_nn hpred (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
    rw [Real.mul_rpow (Real.rpow_nonneg hcl_nn _) (Real.rpow_nonneg hck_nn _),
      ← Real.rpow_mul hcl_nn, ← Real.rpow_mul hck_nn,
      show (1 : ℝ) / d * ((1 : ℝ) / 2) = (1 : ℝ) / (2 * d) by ring] at h1
    refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hck_nn _)).trans (le_of_eq ?_)
    rw [mul_assoc]; congr 1
    rcases eq_or_lt_of_le hck_nn with h0 | hpos
    · rw [← h0, Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0), mul_zero]
      have hhalf : 1 / (2 * d) ≤ 1 / 2 :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
      rw [Real.zero_rpow (by linarith : (1 : ℝ) - 1 / (2 * d) ≠ 0)]
    · rw [← Real.rpow_add hpos]; congr 1; dsimp only [d]; field_simp [hd_pos.ne']; ring
  have hfin := mul_le_mul_of_nonneg_left hhom_le
    (show 0 ≤ 64 * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * M ^ ((1 : ℝ) / 2) by positivity)
  linarith [show 64 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * M ^ ((1 : ℝ) / 2) *
      (homEvenCycleCount G m : ℝ) ^ ((1 : ℝ) / 2) *
      (homEvenCycleCount G (m + 1) : ℝ) ^ ((1 : ℝ) / 2)) =
    64 * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * M ^ ((1 : ℝ) / 2) *
      ((homEvenCycleCount G m : ℝ) ^ ((1 : ℝ) / 2) *
        (homEvenCycleCount G (m + 1) : ℝ) ^ ((1 : ℝ) / 2)) by rw [← hk32]; ring]

end AsymmetricProof

/-! ### 4. Good Homomorphic Even Cycles Under `β`-Nice Relations -/

section BetaNiceDef

variable {V : Type*} [Fintype V]

/-- A binary relation `R` on the vertex set of a finite graph `G` is `β`-nice if for every pair
of vertices `u, v`, at most `β * deg_G(v)` neighbors `w` of `v` satisfy `R u w`. -/
def IsBetaNice (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : V → V → Prop) [DecidableRel R] (β : ℝ) : Prop :=
  ∀ u v : V, (((G.neighborFinset v).filter (R u ·)).card : ℝ) ≤ β * (G.degree v : ℝ)

/-- Definitional unfolding of `SimpleGraph.IsBetaNice`. -/
lemma isBetaNice_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : V → V → Prop) [DecidableRel R] (β : ℝ) : IsBetaNice G R β ↔
      ∀ u v : V, (((G.neighborFinset v).filter (R u ·)).card : ℝ) ≤ β * (G.degree v : ℝ) := Iff.rfl

end BetaNiceDef

section BetaNiceAux

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exists_maxCut_degree_ge_half (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∃ A : Finset V, ∀ v : V, H.degree v ≤ 2 * (H.between (A : Set V) (A : Set V)ᶜ).degree v := by
  classical
  let cut : Finset V → ℕ := fun S ↦ (H.between (S : Set V) (S : Set V)ᶜ).edgeFinset.card
  obtain ⟨A, -, hAmax⟩ := Finset.exists_max_image Finset.univ cut ⟨∅, Finset.mem_univ _⟩
  refine ⟨A, fun v ↦ ?_⟩
  let A' : Finset V := if v ∈ A then A.erase v else insert v A
  let H₀ := H.between (A : Set V) (A : Set V)ᶜ
  let H' := H.between (A' : Set V) (A' : Set V)ᶜ
  have hv' : v ∈ A' ↔ v ∉ A := by dsimp only [A']; by_cases h : v ∈ A <;> simp [h]
  have hmem : ∀ w : V, w ≠ v → (w ∈ A' ↔ w ∈ A) := fun w hw ↦ by
    dsimp only [A']; split_ifs <;> simp [hw]
  have hfilt : H₀.edgeFinset.filter (v ∉ ·) = H'.edgeFinset.filter (v ∉ ·) := by
    ext e; rcases e with ⟨a, b⟩
    simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, H₀, H', between_adj,
      Set.mem_compl_iff, Finset.mem_coe, Sym2.mem_iff, not_or]
    constructor <;> rintro ⟨⟨hadj, hside⟩, ha, hb⟩ <;>
      exact ⟨⟨hadj, by simpa only [hmem a (Ne.symm ha), hmem b (Ne.symm hb)] using hside⟩, ha, hb⟩
  have hsum_deg : H₀.degree v + H'.degree v = H.degree v := by
    simp only [← card_neighborFinset_eq_degree]
    have hdisj : Disjoint (H₀.neighborFinset v) (H'.neighborFinset v) := by
      rw [Finset.disjoint_left]; intro w hw0 hw'
      simp only [mem_neighborFinset, H₀, H', between_adj, Set.mem_compl_iff,
        Finset.mem_coe] at hw0 hw'
      have hw := hmem w hw0.1.ne.symm; tauto
    have hunion : H₀.neighborFinset v ∪ H'.neighborFinset v = H.neighborFinset v := by
      ext w; simp only [Finset.mem_union, mem_neighborFinset, H₀, H', between_adj,
        Set.mem_compl_iff, Finset.mem_coe]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hadj ↦ ?_⟩
      have hw := hmem w hadj.ne.symm; by_cases hva : v ∈ A <;> by_cases hwa : w ∈ A <;> tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcard : ∀ K : SimpleGraph V, [DecidableRel K.Adj] →
      K.edgeFinset.card = (K.edgeFinset.filter (v ∉ ·)).card + K.degree v := fun K _ ↦ by
    rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, add_comm,
      Finset.card_filter_add_card_filter_not]
  have hle : H'.edgeFinset.card ≤ H₀.edgeFinset.card := hAmax A' (Finset.mem_univ _)
  rw [hcard H₀, hcard H', hfilt] at hle; change H.degree v ≤ 2 * H₀.degree v; omega

private lemma exists_balanced_dyadic_bipartite (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : 0 < H.edgeFinset.card) :
    let m := Nat.log 2 (Fintype.card V) + 1
    ∃ (X₁ X₂ : Finset V) (a b : ℕ), Disjoint X₁ X₂ ∧ X₁.Nonempty ∧ X₂.Nonempty ∧
      (∀ u ∈ X₁, H.degree u ≤ 2 ^ (a + 1)) ∧ (∀ v ∈ X₂, H.degree v ≤ 2 ^ (b + 1)) ∧
      X₁.card * 2 ^ a ≤ 2 * m * (∑ u ∈ X₁, (H.neighborFinset u ∩ X₂).card) ∧
      X₂.card * 2 ^ b ≤ 2 * m * (∑ u ∈ X₁, (H.neighborFinset u ∩ X₂).card) := by
  classical
  set m : ℕ := Nat.log 2 (Fintype.card V) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  obtain ⟨A, hAdeg⟩ := exists_maxCut_degree_ge_half H
  let B : Finset V := Finset.univ \ A
  let H₀ := H.between (A : Set V) (A : Set V)ᶜ
  have hlog_lt : ∀ v : V, Nat.log 2 (H.degree v) < m := fun v ↦
    Nat.lt_succ_of_le (Nat.log_mono_right (H.degree_lt_card_verts v).le)
  let buck : Finset V → Fin m → Finset V := fun S i ↦
    S.filter fun v ↦ 1 ≤ H.degree v ∧ Nat.log 2 (H.degree v) = i.val
  have hpick : ∀ (S T : Finset V) (hST : Disjoint S T)
      (_ : ∀ u ∈ S, H₀.neighborFinset u = H.neighborFinset u ∩ T) (i₀ : Fin m)
      (_ : 0 < (buck S i₀).card * 2 ^ i₀.val)
      (_ : ∀ j, (buck T j).card * 2 ^ j.val ≤ (buck S i₀).card * 2 ^ i₀.val),
      ∃ (X₁ X₂ : Finset V) (a b : ℕ), Disjoint X₁ X₂ ∧ X₁.Nonempty ∧ X₂.Nonempty ∧
        (∀ u ∈ X₁, H.degree u ≤ 2 ^ (a + 1)) ∧ (∀ v ∈ X₂, H.degree v ≤ 2 ^ (b + 1)) ∧
        X₁.card * 2 ^ a ≤ 2 * m * (∑ u ∈ X₁, (H.neighborFinset u ∩ X₂).card) ∧
        X₂.card * 2 ^ b ≤ 2 * m * (∑ u ∈ X₁, (H.neighborFinset u ∩ X₂).card) := by
    intro S T hST hcut i₀ hpos hmaxT
    let e : Fin m → ℕ := fun j ↦ ∑ u ∈ buck S i₀, (H.neighborFinset u ∩ buck T j).card
    have hsum : (buck S i₀).card * 2 ^ i₀.val ≤ 2 * ∑ j : Fin m, e j := by
      have h1 : (buck S i₀).card * 2 ^ i₀.val ≤ ∑ u ∈ buck S i₀, H.degree u := by
        rw [show (buck S i₀).card * 2 ^ i₀.val = ∑ _u ∈ buck S i₀, 2 ^ i₀.val by simp]
        exact Finset.sum_le_sum fun u hu ↦ by
          have h := (Finset.mem_filter.mp hu).2; rw [← h.2]; exact Nat.pow_log_le_self 2 (by omega)
      have h2 : ∑ u ∈ buck S i₀, H.degree u ≤ 2 * ∑ u ∈ buck S i₀, H₀.degree u := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun u _ ↦ hAdeg u
      have h3 : ∑ u ∈ buck S i₀, H₀.degree u = ∑ j : Fin m, e j := by
        dsimp only [e]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [← card_neighborFinset_eq_degree, hcut u (Finset.mem_filter.mp hu).1,
          Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset (Fin m)))
            (f := fun w ↦ ⟨Nat.log 2 (H.degree w), hlog_lt w⟩) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun j _ ↦ congrArg Finset.card (Finset.ext fun w ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset, buck, Fin.ext_iff]
        exact ⟨fun ⟨⟨hadj, hwT⟩, hlog⟩ ↦ ⟨hadj, hwT,
            Finset.card_pos.mpr ⟨u, (mem_neighborFinset H _ _).mpr hadj.symm⟩, hlog⟩,
          fun ⟨hadj, hwT, _, hlog⟩ ↦ ⟨⟨hadj, hwT⟩, hlog⟩⟩
      omega
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) e
      ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    have hsum_le : ∑ j : Fin m, e j ≤ m * e j₀ :=
      (Finset.sum_le_sum fun j _ ↦ hj₀ j (Finset.mem_univ _)).trans (by simp)
    have hW1 : (buck S i₀).card * 2 ^ i₀.val ≤ 2 * m * e j₀ := by nlinarith
    have he_pos : 0 < e j₀ := by nlinarith
    have hneS : (buck S i₀).Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [e, h] at he_pos
    have hneT : (buck T j₀).Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [e, h] at he_pos
    exact ⟨buck S i₀, buck T j₀, i₀.val, j₀.val,
      hST.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _), hneS, hneT,
      fun u hu ↦ by
        rw [← (Finset.mem_filter.mp hu).2.2]; exact (Nat.lt_pow_succ_log_self (by norm_num) _).le,
      fun v hv ↦ by
        rw [← (Finset.mem_filter.mp hv).2.2]; exact (Nat.lt_pow_succ_log_self (by norm_num) _).le,
      hW1, (hmaxT j₀).trans hW1⟩
  let W : Fin m ⊕ Fin m → ℕ :=
    Sum.elim (fun i ↦ (buck A i).card * 2 ^ i.val) (fun j ↦ (buck B j).card * 2 ^ j.val)
  obtain ⟨smax, -, hsmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m ⊕ Fin m)) W
    ⟨Sum.inl ⟨0, hm_pos⟩, Finset.mem_univ _⟩
  have hW_pos : 0 < W smax := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp hH; rcases e with ⟨u₀, v₀⟩
    have hdu : 1 ≤ H.degree u₀ :=
      Finset.card_pos.mpr ⟨v₀, (mem_neighborFinset H _ _).mpr (mem_edgeFinset.mp he)⟩
    let i₀ : Fin m := ⟨Nat.log 2 (H.degree u₀), hlog_lt u₀⟩
    by_cases huA : u₀ ∈ A
    · exact (Nat.mul_pos (Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨huA, hdu, rfl⟩⟩)
        (by positivity)).trans_le (hsmax (Sum.inl i₀) (Finset.mem_univ _))
    · exact (Nat.mul_pos (Finset.card_pos.mpr
        ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huA⟩, hdu, rfl⟩⟩)
        (by positivity)).trans_le (hsmax (Sum.inr i₀) (Finset.mem_univ _))
  rcases smax with i₀ | j₀
  · refine hpick A B Finset.disjoint_sdiff (fun u hu ↦ ?_) i₀ hW_pos
      (fun j ↦ hsmax (Sum.inr j) (Finset.mem_univ _))
    ext w; simp only [mem_neighborFinset, H₀, between_adj, Set.mem_compl_iff, Finset.mem_coe,
      Finset.mem_inter, B, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  · refine hpick B A Finset.disjoint_sdiff.symm (fun u hu ↦ ?_) j₀ hW_pos
      (fun i ↦ hsmax (Sum.inl i) (Finset.mem_univ _))
    have huA : u ∉ A := (Finset.mem_sdiff.mp hu).2
    ext w; simp only [mem_neighborFinset, H₀, between_adj, Set.mem_compl_iff, Finset.mem_coe,
      Finset.mem_inter]; tauto

private lemma homEvenCycleCount_between_ge (H : SimpleGraph V) [DecidableRel H.Adj]
    {X₁ X₂ : Finset V} (hdisj : Disjoint X₁ X₂) (hX₁ : X₁.Nonempty) (hX₂ : X₂.Nonempty) (ℓ : ℕ) :
    let G' := H.between (X₁ : Set V) (X₂ : Set V)
    let E : ℝ := ((∑ u ∈ X₁, (H.neighborFinset u ∩ X₂).card : ℕ) : ℝ)
    (E ^ 2 / ((X₁.card : ℝ) * (X₂.card : ℝ))) ^ ℓ ≤ (homEvenCycleCount G' ℓ : ℝ) := by
  intro G' E
  have hX1_pos : (0 : ℝ) < (X₁.card : ℝ) := Nat.cast_pos.mpr hX₁.card_pos
  have hX2_pos : (0 : ℝ) < (X₂.card : ℝ) := Nat.cast_pos.mpr hX₂.card_pos
  have hV_ne : Nonempty V := ⟨hX₁.choose⟩
  let s : ℝ := Real.sqrt ((X₁.card : ℝ) * (X₂.card : ℝ))
  let c : V → ℝ := fun v ↦
    if v ∈ X₁ then Real.sqrt (X₂.card : ℝ) else if v ∈ X₂ then Real.sqrt (X₁.card : ℝ) else 0
  have hcc : c ⬝ᵥ c = 2 * (X₁.card : ℝ) * (X₂.card : ℝ) := by
    rw [dotProduct]
    have ht : ∀ v : V, c v * c v =
        (if v ∈ X₁ then (X₂.card : ℝ) else 0) + (if v ∈ X₂ then (X₁.card : ℝ) else 0) := fun v ↦ by
      by_cases h1 : v ∈ X₁
      · simp [c, h1, Finset.disjoint_left.mp hdisj h1, Real.mul_self_sqrt hX2_pos.le]
      · by_cases h2 : v ∈ X₂
        · simp [c, h1, h2, Real.mul_self_sqrt hX1_pos.le]
        · simp [c, h1, h2]
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]; ring
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    have : c ⬝ᵥ c = 0 := by simp [h0]
    nlinarith [mul_pos hX1_pos hX2_pos]
  have hcAc : c ⬝ᵥ (G'.adjMatrix ℝ *ᵥ c) = 2 * E * s := by
    rw [dotProduct]; simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hsq1 : Real.sqrt (X₂.card : ℝ) * Real.sqrt (X₁.card : ℝ) = s := by
      dsimp only [s]; rw [mul_comm, Real.sqrt_mul hX1_pos.le]
    have hsq2 : Real.sqrt (X₁.card : ℝ) * Real.sqrt (X₂.card : ℝ) = s := by
      dsimp only [s]; rw [Real.sqrt_mul hX1_pos.le]
    have hpair : ∀ u v : V, c u * (G'.adjMatrix ℝ u v * c v) =
        (if u ∈ X₁ ∧ v ∈ X₂ ∧ H.Adj u v then s else 0) +
        (if u ∈ X₂ ∧ v ∈ X₁ ∧ H.Adj u v then s else 0) := fun u v ↦ by
      by_cases hG' : G'.Adj u v
      · rcases hG' with ⟨hadj, ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩⟩
        · rw [Finset.mem_coe] at hu1 hv2
          simp [c, hu1, Finset.disjoint_left.mp hdisj hu1, Finset.disjoint_right.mp hdisj hv2,
            hv2, hadj, adjMatrix_apply, show G'.Adj u v from ⟨hadj, Or.inl ⟨hu1, hv2⟩⟩, hsq1]
        · rw [Finset.mem_coe] at hu2 hv1
          simp [c, Finset.disjoint_right.mp hdisj hu2, hu2, hv1,
            Finset.disjoint_left.mp hdisj hv1, hadj, adjMatrix_apply,
            show G'.Adj u v from ⟨hadj, Or.inr ⟨hu2, hv1⟩⟩, hsq2]
      · have hn1 : ¬ (u ∈ X₁ ∧ v ∈ X₂ ∧ H.Adj u v) := fun ⟨a, b, h⟩ ↦ hG' ⟨h, Or.inl ⟨a, b⟩⟩
        have hn2 : ¬ (u ∈ X₂ ∧ v ∈ X₁ ∧ H.Adj u v) := fun ⟨a, b, h⟩ ↦ hG' ⟨h, Or.inr ⟨a, b⟩⟩
        simp [adjMatrix_apply, hG', hn1, hn2]
    simp_rw [hpair, Finset.sum_add_distrib]
    have hsum1 : (∑ u : V, ∑ v : V, if u ∈ X₁ ∧ v ∈ X₂ ∧ H.Adj u v then s else 0) = E * s := by
      have hi : ∀ u : V, (∑ v : V, if u ∈ X₁ ∧ v ∈ X₂ ∧ H.Adj u v then s else 0) =
          if u ∈ X₁ then ((H.neighborFinset u ∩ X₂).card : ℝ) * s else 0 := fun u ↦ by
        by_cases hu : u ∈ X₁
        · simp only [hu, true_and, ↓reduceIte]
          have hc : ∀ v : V, (if v ∈ X₂ ∧ H.Adj u v then s else 0) =
              if v ∈ H.neighborFinset u ∩ X₂ then s else 0 := fun v ↦ by
            simp [mem_neighborFinset, and_comm]
          simp_rw [hc, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        · simp [hu]
      simp_rw [hi, Finset.sum_ite_mem, Finset.univ_inter, E, Nat.cast_sum, Finset.sum_mul]
    have hsum2 : (∑ u : V, ∑ v : V, if u ∈ X₂ ∧ v ∈ X₁ ∧ H.Adj u v then s else 0) = E * s := by
      rw [Finset.sum_comm]
      have hs : ∀ v u : V, (u ∈ X₂ ∧ v ∈ X₁ ∧ H.Adj u v) ↔ (v ∈ X₁ ∧ u ∈ X₂ ∧ H.Adj v u) :=
        fun _ _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩⟩
      simp_rw [hs]; exact hsum1
    rw [hsum1, hsum2]; ring
  let r : ℝ := E / s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hX1_pos hX2_pos)
  have hray : r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G'.adjMatrix ℝ *ᵥ c) := by
    rw [hcc, hcAc]
    have hsq : (X₁.card : ℝ) * (X₂.card : ℝ) = s * s :=
      (Real.mul_self_sqrt (mul_pos hX1_pos hX2_pos).le).symm
    exact le_of_eq (by dsimp only [r]; rw [mul_assoc, hsq]; field_simp [hs_pos.ne'])
  have hr_le : r ≤ G'.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
    rw [← G'.adjSpectralRadius_eq_adjEigenvalues_zero]
    exact le_adjSpectralRadius_of_dotProduct_mulVec hc_ne hray
  rw [← show r ^ 2 = E ^ 2 / ((X₁.card : ℝ) * (X₂.card : ℝ)) by
    dsimp only [r, s]; rw [div_pow, Real.sq_sqrt (mul_pos hX1_pos hX2_pos).le],
    ← pow_mul, homEvenCycleCount_cast_eq_sum_adjEigenvalues_pow]
  exact (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hs_pos.le) hr_le (2 * ℓ)).trans
    (Finset.single_le_sum (f := fun i : Fin (Fintype.card V) ↦ (G'.adjEigenvalues i) ^ (2 * ℓ))
      (fun i _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) ℓ) (Finset.mem_univ _))

private lemma closedWalk_between_isAlternating_of_mem (H : SimpleGraph V) [DecidableRel H.Adj]
    {X₁ X₂ : Finset V} (hdisj : Disjoint X₁ X₂) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : Fin (2 * ℓ) → V}
    (hx : x ∈ closedWalkFinset (H.between (X₁ : Set V) (X₂ : Set V)) (2 * ℓ))
    (h0 : x ⟨0, by omega⟩ ∈ X₁) : IsAlternatingTuple X₁ X₂ x := by
  have : NeZero (2 * ℓ) := ⟨by omega⟩
  rw [mem_closedWalkFinset_iff_add_one] at hx
  have hstep : ∀ t : ℕ, (ht : t < 2 * ℓ) →
      if t % 2 = 0 then x ⟨t, ht⟩ ∈ X₁ else x ⟨t, ht⟩ ∈ X₂ := by
    intro t
    induction t with
    | zero => intro _; simpa using h0
    | succ t ih =>
      intro ht; have ht' : t < 2 * ℓ := by omega
      have hsucc : (⟨t, ht'⟩ : Fin (2 * ℓ)) + 1 = ⟨t + 1, ht⟩ := Fin.ext (by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * ℓ), Nat.mod_eq_of_lt ht])
      have hadj := hx ⟨t, ht'⟩; rw [hsucc, between_adj] at hadj
      have hprev := ih ht'
      by_cases hp : t % 2 = 0
      · simp only [hp, ↓reduceIte] at hprev; simp only [show (t + 1) % 2 ≠ 0 by omega, ↓reduceIte]
        exact hadj.2.elim And.right fun h ↦ absurd h.1 (Finset.disjoint_left.mp hdisj hprev)
      · simp only [hp, ↓reduceIte] at hprev; simp only [show (t + 1) % 2 = 0 by omega, ↓reduceIte]
        exact hadj.2.elim (fun h ↦ absurd h.1 (Finset.disjoint_right.mp hdisj hprev)) And.right
  intro i; exact hstep i.val i.isLt

private lemma beta_nice_strict_ineq {n ℓ a b : ℕ} {β : ℝ} (hn : 2 ≤ n) (hℓ : 2 ≤ ℓ)
    (hβ_nn : 0 ≤ β)
    (hβ : β < (10 ^ 7 * (ℓ : ℝ) ^ 3 * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) *
      (Real.log (n : ℝ)) ^ 4)⁻¹) :
    64 * (ℓ : ℝ) ^ ((3 : ℝ) / 2) * (4 * β * (2 : ℝ) ^ (a + b)) ^ ((1 : ℝ) / 2) *
      (n : ℝ) ^ ((1 : ℝ) / (2 * (ℓ : ℝ))) <
      Real.sqrt ((2 : ℝ) ^ (a + b)) / (2 * ((Nat.log 2 n + 1 : ℕ) : ℝ)) := by
  set m : ℕ := Nat.log 2 n + 1
  have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog_pow : ((Nat.log 2 n : ℝ) * Real.log 2) ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  have hm_le : (m : ℝ) ≤ 3 * Real.log (n : ℝ) := by dsimp only [m]; push_cast; nlinarith
  have hm_sq : (m : ℝ) ^ 2 ≤ 9 * (Real.log (n : ℝ)) ^ 2 := by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _; nlinarith
  have hlog_bd : 65536 * (m : ℝ) ^ 2 ≤ 10 ^ 7 * (Real.log (n : ℝ)) ^ 4 := by
    have h1 := mul_le_mul hm_sq (by nlinarith : (0.47 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2)
      (by norm_num) (by positivity)
    have h2 : (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ 2 = (Real.log (n : ℝ)) ^ 4 := by ring
    nlinarith [sq_nonneg ((Real.log (n : ℝ)) ^ 2)]
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsq_lt : (64 * (ℓ : ℝ) ^ ((3 : ℝ) / 2) * (4 * β * (2 : ℝ) ^ (a + b)) ^ ((1 : ℝ) / 2) *
        (n : ℝ) ^ ((1 : ℝ) / (2 * (ℓ : ℝ)))) ^ 2 <
      (Real.sqrt ((2 : ℝ) ^ (a + b)) / (2 * (m : ℝ))) ^ 2 := by
    have hsq_l : ((ℓ : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (ℓ : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hℓ_pos.le]; norm_num
    have hsq_M : ((4 * β * (2 : ℝ) ^ (a + b)) ^ ((1 : ℝ) / 2)) ^ 2 = 4 * β * (2 : ℝ) ^ (a + b) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
    have hsq_n : ((n : ℝ) ^ ((1 : ℝ) / (2 * (ℓ : ℝ)))) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; congr 1
      push_cast; field_simp [hℓ_pos.ne']
    rw [mul_pow, mul_pow, mul_pow, hsq_l, hsq_M, hsq_n, div_pow, Real.sq_sqrt (by positivity),
      lt_div_iff₀ (by positivity : (0 : ℝ) < (2 * (m : ℝ)) ^ 2)]
    have hdenom_pos : 0 < 10 ^ 7 * (ℓ : ℝ) ^ 3 * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) *
        (Real.log (n : ℝ)) ^ 4 := by positivity
    have hβ_mul : β * (10 ^ 7 * (ℓ : ℝ) ^ 3 * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) *
        (Real.log (n : ℝ)) ^ 4) < 1 := by
      have h := mul_lt_mul_of_pos_right hβ hdenom_pos
      rwa [inv_mul_cancel₀ hdenom_pos.ne'] at h
    have h65536 : 65536 * (m : ℝ) ^ 2 * (ℓ : ℝ) ^ 3 * β * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) < 1 := by
      linarith [mul_le_mul_of_nonneg_right hlog_bd
        (show 0 ≤ β * (ℓ : ℝ) ^ 3 * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) by positivity)]
    linarith [mul_lt_mul_of_pos_right h65536 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (a + b))]
  nlinarith [show 0 ≤ 64 * (ℓ : ℝ) ^ ((3 : ℝ) / 2) * (4 * β * (2 : ℝ) ^ (a + b)) ^ ((1 : ℝ) / 2) *
      (n : ℝ) ^ ((1 : ℝ) / (2 * (ℓ : ℝ))) by positivity,
    show 0 < Real.sqrt ((2 : ℝ) ^ (a + b)) / (2 * (m : ℝ)) by positivity]

end BetaNiceAux

section BetaNiceGoodCycles

variable {V : Type*} [Fintype V]

/-- Every non-empty finite simple graph `H` on `n` vertices equipped with a `β`-nice binary
relation `R` satisfying `β < (10^7 * ℓ^3 * n^(1/ℓ) * (log n)^4)⁻¹` (`ℓ ≥ 2`) admits a closed walk
tuple `x ∈ H.closedWalkFinset (2 * ℓ)` avoiding `R (x i) (x j)` for all distinct indices `i ≠ j`. -/
theorem exists_good_closedWalk_of_isBetaNice {H : SimpleGraph V} [DecidableRel H.Adj]
    {R : V → V → Prop} [DecidableRel R] {ℓ : ℕ} {β : ℝ} (hℓ : 2 ≤ ℓ) (hH : 0 < H.edgeFinset.card)
    (hR : IsBetaNice H R β)
    (hβ : β < (10 ^ 7 * (ℓ : ℝ) ^ 3 * (Fintype.card V : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) *
      (Real.log (Fintype.card V : ℝ)) ^ 4)⁻¹) :
    ∃ x ∈ closedWalkFinset H (2 * ℓ),
      ∀ i j : Fin (2 * ℓ), i ≠ j → ¬ R (x i) (x j) := by
  classical
  set n : ℕ := Fintype.card V
  have hn : 2 ≤ n := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp hH; rcases e with ⟨u, v⟩
    simpa [Finset.card_pair (mem_edgeFinset.mp he).ne] using Finset.card_le_univ ({u, v} : Finset V)
  have hβ_nn : 0 ≤ β := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp hH; rcases e with ⟨u, v⟩
    have hdeg_pos : (0 : ℝ) < (H.degree v : ℝ) := Nat.cast_pos.mpr
      (Finset.card_pos.mpr ⟨u, (mem_neighborFinset H _ _).mpr (mem_edgeFinset.mp he).symm⟩)
    have h0 : (0 : ℝ) ≤ (((H.neighborFinset v).filter (R u ·)).card : ℝ) := Nat.cast_nonneg _
    nlinarith [hR u v]
  set m : ℕ := Nat.log 2 n + 1
  obtain ⟨X₁, X₂, a, b, hdisj, hX₁, hX₂, hdeg1, hdeg2, hbal1, hbal2⟩ :=
    exists_balanced_dyadic_bipartite H hH
  let G' := H.between (X₁ : Set V) (X₂ : Set V)
  let E : ℝ := ((∑ u ∈ X₁, (H.neighborFinset u ∩ X₂).card : ℕ) : ℝ)
  have hpow_le_ratio :
      (2 : ℝ) ^ (a + b) / (4 * (m : ℝ) ^ 2) ≤ E ^ 2 / ((X₁.card : ℝ) * (X₂.card : ℝ)) := by
    have h1 : (X₁.card : ℝ) * (2 : ℝ) ^ a ≤ 2 * (m : ℝ) * E := by
      dsimp only [E, m]; exact_mod_cast hbal1
    have h2 : (X₂.card : ℝ) * (2 : ℝ) ^ b ≤ 2 * (m : ℝ) * E := by
      dsimp only [E, m]; exact_mod_cast hbal2
    have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [div_le_div_iff₀ (by positivity)
      (mul_pos (Nat.cast_pos.mpr hX₁.card_pos) (Nat.cast_pos.mpr hX₂.card_pos)), pow_add]
    linarith
  have hhom_lb : ((2 : ℝ) ^ (a + b) / (4 * (m : ℝ) ^ 2)) ^ ℓ ≤ (homEvenCycleCount G' ℓ : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hpow_le_ratio ℓ).trans
      (homEvenCycleCount_between_ge H hdisj hX₁ hX₂ ℓ)
  have hhom_pos : (0 : ℝ) < (homEvenCycleCount G' ℓ : ℝ) := lt_of_lt_of_le (by positivity) hhom_lb
  have hhom_rpow : Real.sqrt ((2 : ℝ) ^ (a + b)) / (2 * (m : ℝ)) ≤
      (homEvenCycleCount G' ℓ : ℝ) ^ ((1 : ℝ) / (2 * (ℓ : ℝ))) := by
    have hbase : (Real.sqrt ((2 : ℝ) ^ (a + b)) / (2 * (m : ℝ))) ^ (2 * ℓ) ≤
        (homEvenCycleCount G' ℓ : ℝ) := by
      rw [pow_mul, div_pow, Real.sq_sqrt (by positivity),
        show (2 * (m : ℝ)) ^ 2 = 4 * (m : ℝ) ^ 2 by ring]
      exact hhom_lb
    have h1 := Real.rpow_le_rpow (by positivity) hbase (by positivity : (0 : ℝ) ≤ 1 / (2 * (ℓ : ℝ)))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    rwa [show ((2 * ℓ : ℕ) : ℝ) * (1 / (2 * (ℓ : ℝ))) = 1 by
      push_cast; field_simp [(by positivity : (ℓ : ℝ) ≠ 0)], Real.rpow_one] at h1
  have hsub_deg : ∀ (Y : Finset V) (v : V) (d : ℕ), H.degree v ≤ d →
      ((G'.neighborFinset v ∩ Y).card : ℝ) ≤ (d : ℝ) := fun Y v d hd ↦
    Nat.cast_le.mpr ((Finset.card_le_card fun w hw ↦ (mem_neighborFinset H _ _).mpr
      (between_le ((mem_neighborFinset G' _ _).mp (Finset.mem_inter.mp hw).1))).trans
      ((card_neighborFinset_eq_degree H v).le.trans hd))
  have hsub_rel : ∀ (Y : Finset V) (u v : V) (d : ℕ), H.degree v ≤ d →
      (((G'.neighborFinset v ∩ Y).filter (R u ·)).card : ℝ) ≤ β * (d : ℝ) := fun Y u v d hd ↦ by
    have hsub : (G'.neighborFinset v ∩ Y).filter (R u ·) ⊆ (H.neighborFinset v).filter (R u ·) :=
      fun w hw ↦ Finset.mem_filter.mpr ⟨(mem_neighborFinset H _ _).mpr
        (between_le ((mem_neighborFinset G' _ _).mp
          (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).1)), (Finset.mem_filter.mp hw).2⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      ((hR u v).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hβ_nn))
  have hbad := card_bad_homEvenCycle_le G' X₁ X₂ R hℓ (Nat.zero_le (ℓ - 1))
    (by positivity : (0 : ℝ) ≤ ((2 ^ (a + 1) : ℕ) : ℝ))
    (by positivity : (0 : ℝ) ≤ ((2 ^ (b + 1) : ℕ) : ℝ))
    (mul_nonneg hβ_nn (by positivity)) (mul_nonneg hβ_nn (by positivity))
    (fun v hv ↦ hsub_deg X₂ v _ (hdeg1 v hv)) (fun u v hv ↦ hsub_rel X₂ u v _ (hdeg1 v hv))
    (fun v hv ↦ hsub_deg X₁ v _ (hdeg2 v hv)) (fun u v hv ↦ hsub_rel X₁ u v _ (hdeg2 v hv))
  simp only [Nat.sub_zero, homEvenCycleCount_zero, Nat.cast_pow, Nat.cast_ofNat] at hbad
  rw [show max ((2 : ℝ) ^ (a + 1) * (β * (2 : ℝ) ^ (b + 1)))
      ((2 : ℝ) ^ (b + 1) * (β * (2 : ℝ) ^ (a + 1))) = 4 * β * (2 : ℝ) ^ (a + b) by
    rw [show (2 : ℝ) ^ (a + 1) * (β * (2 : ℝ) ^ (b + 1)) = 4 * β * (2 : ℝ) ^ (a + b) by
        rw [pow_succ, pow_succ, pow_add]; ring,
      show (2 : ℝ) ^ (b + 1) * (β * (2 : ℝ) ^ (a + 1)) = 4 * β * (2 : ℝ) ^ (a + b) by
        rw [pow_succ, pow_succ, pow_add]; ring, max_self]] at hbad
  have hbad_lt : ((badAlternatingHomCycles G' X₁ X₂ R ℓ).card : ℝ) <
      (homEvenCycleCount G' ℓ : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right
      ((beta_nice_strict_ineq (a := a) (b := b) hn hℓ hβ_nn hβ).trans_le hhom_rpow)
      (Real.rpow_pos_of_pos hhom_pos (1 - (1 : ℝ) / (2 * (ℓ : ℝ))))
    rw [← Real.rpow_add hhom_pos, add_sub_cancel, Real.rpow_one] at hmul
    exact hbad.trans_lt hmul
  have hcard_lt : (badAlternatingHomCycles G' X₁ X₂ R ℓ).card <
      (closedWalkFinset G' (2 * ℓ)).card := by
    obtain ⟨m', rfl⟩ : ∃ m' : ℕ, ℓ = m' + 1 := ⟨ℓ - 1, by omega⟩
    rw [homEvenCycleCount_succ] at hbad_lt; exact_mod_cast hbad_lt
  obtain ⟨x, hx⟩ :
      (closedWalkFinset G' (2 * ℓ) \ badAlternatingHomCycles G' X₁ X₂ R ℓ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
  obtain ⟨hxG', hxnot⟩ := Finset.mem_sdiff.mp hx
  refine ⟨x, by rw [mem_closedWalkFinset] at hxG' ⊢; exact fun i ↦ between_le (hxG' i),
    fun i j hij hRij ↦ hxnot (Finset.mem_filter.mpr ⟨hxG', ?_, i, j, hij, hRij⟩)⟩
  rcases ((between_adj).mp ((mem_closedWalkFinset.mp hxG') ⟨0, by omega⟩)).2 with ⟨h1, -⟩ | ⟨h2, -⟩
  · exact Or.inl (closedWalk_between_isAlternating_of_mem H hdisj (by omega) hxG' h1)
  · exact Or.inr (closedWalk_between_isAlternating_of_mem H hdisj.symm (by omega)
      (by simpa [between_comm] using hxG') h2)

/-- Every non-empty finite simple graph `H` on `n` vertices equipped with a `β`-nice binary
relation `R` satisfying `β < (10^7 * ℓ^3 * n^(1/ℓ) * (log n)^4)⁻¹` (`ℓ ≥ 2`) contains a
homomorphic `2ℓ`-cycle `x : cycleGraph (2 * ℓ) →g H` such that `R (x i) (x j)` fails for all
distinct indices `i ≠ j`. -/
theorem exists_good_homEvenCycle_of_isBetaNice {H : SimpleGraph V} [DecidableRel H.Adj]
    {R : V → V → Prop} [DecidableRel R] {ℓ : ℕ} {β : ℝ} (hℓ : 2 ≤ ℓ) (hH : 0 < H.edgeFinset.card)
    (hR : IsBetaNice H R β)
    (hβ : β < (10 ^ 7 * (ℓ : ℝ) ^ 3 * (Fintype.card V : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) *
      (Real.log (Fintype.card V : ℝ)) ^ 4)⁻¹) :
    ∃ x : cycleGraph (2 * ℓ) →g H,
      ∀ i j : Fin (2 * ℓ), i ≠ j → ¬ R (x i) (x j) := by
  obtain ⟨x, hx, hgood⟩ := exists_good_closedWalk_of_isBetaNice hℓ hH hR hβ
  exact ⟨homEvenCycleEquivHom H (by omega) ⟨x, hx⟩, hgood⟩

end BetaNiceGoodCycles

end Papers.arxiv_2501_12953
