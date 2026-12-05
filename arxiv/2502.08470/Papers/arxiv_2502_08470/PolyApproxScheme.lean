module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Cass, Francesco Piatti, Jeffrey Pei,
   "Numerical Schemes for Signature Kernels", arXiv:2502.08470,
   https://arxiv.org/abs/2502.08470v1, DOI: https://doi.org/10.1137/25m1740681. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import Papers.arxiv_2502_08470.GridPropagator
public import Papers.arxiv_2502_08470.PowerSeriesPropagator
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Polynomial Approximation Scheme and Local Truncation Error

Formalizes the truncation operators, polynomial approximation scheme, and local truncation error
from Section 3.2 of *Numerical Schemes for Signature Kernels* (`arXiv:2502.08470`) under standard
Lean axioms: sequence truncation operators $g^{\le m}$, $g^{>m}$, $g^{\ge m}$ (Definition 3.2),
the truncated polynomial coefficient subspace $E_N$ and projection $\pi_m$ (Definition 3.3), the
order-$N$ polynomial approximation numerical scheme $\hat{k}^N$ (Definition 3.4 and Remark 3.4),
and the Local Truncation Error bound (Proposition 3.4).

## Source correspondence

Formalizes Section 3.2: Definition 3.2, Eq. `\label{espace}`, Definition 3.3,
Definition 3.4, Remark 3.4, Eq. `\label{ltedef}`, and
Proposition 3.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_08470

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Nat

/-! ### Section 1: Sequence truncation operators (Definitions 3.2 and 3.3) -/

/-- Definition 3.2: prefix truncation $g^{\le m} = (g_0, \dots, g_m, 0, \dots)$. -/
def seqTruncLE (m : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ≤ m then g n else 0

/-- Definitional unfolding of `seqTruncLE`. -/
theorem seqTruncLE_def (m : ℕ) (g : ℕ → ℝ) (n : ℕ) :
    seqTruncLE m g n = if n ≤ m then g n else 0 := by
  rw [seqTruncLE]

/-- Definition 3.2: tail truncation $g^{> m} = (0, \dots, 0, g_{m+1}, g_{m+2}, \dots)$. -/
def seqTruncGT (m : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  if m < n then g n else 0

/-- Definitional unfolding of `seqTruncGT`. -/
theorem seqTruncGT_def (m : ℕ) (g : ℕ → ℝ) (n : ℕ) :
    seqTruncGT m g n = if m < n then g n else 0 := by
  rw [seqTruncGT]

/-- Definition 3.2: tail truncation $g^{\ge m} = (0, \dots, 0, g_m, g_{m+1}, \dots)$. -/
def seqTruncGE (m : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  if m ≤ n then g n else 0

/-- Definitional unfolding of `seqTruncGE`. -/
theorem seqTruncGE_def (m : ℕ) (g : ℕ → ℝ) (n : ℕ) :
    seqTruncGE m g n = if m ≤ n then g n else 0 := by
  rw [seqTruncGE]

/-- Decomposition $g^{\le m} + g^{> m} = g$. -/
theorem seqTruncLE_add_seqTruncGT (m : ℕ) (g : ℕ → ℝ) :
    seqTruncLE m g + seqTruncGT m g = g := by
  funext n
  simp only [Pi.add_apply, seqTruncLE_def, seqTruncGT_def]
  by_cases h : n ≤ m
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]

/-- Tail truncation identity $g^{> m} = g - g^{\le m}$. -/
theorem seqTruncGT_eq_sub (m : ℕ) (g : ℕ → ℝ) :
    seqTruncGT m g = g - seqTruncLE m g := by
  funext n
  have h := congrFun (seqTruncLE_add_seqTruncGT m g) n
  simp only [Pi.add_apply, Pi.sub_apply] at h ⊢
  linarith

/-- Identification $g^{\ge m + 1} = g^{> m}$. -/
theorem seqTruncGE_succ_eq_seqTruncGT (m : ℕ) (g : ℕ → ℝ) :
    seqTruncGE (m + 1) g = seqTruncGT m g := by
  funext n
  simp only [seqTruncGE_def, seqTruncGT_def, Nat.succ_le_iff]

/-- Prefix truncation is idempotent. -/
@[simp] theorem seqTruncLE_idem (m : ℕ) (g : ℕ → ℝ) :
    seqTruncLE m (seqTruncLE m g) = seqTruncLE m g := by
  funext n; by_cases h : n ≤ m <;> simp [seqTruncLE_def, h]

/-- Prefix truncation preserves `unitSeq`. -/
@[simp] theorem seqTruncLE_unitSeq (m : ℕ) : seqTruncLE m unitSeq = unitSeq := by
  funext n; cases n <;> simp [seqTruncLE_def]

/-- Tail truncation kills `unitSeq`. -/
@[simp] theorem seqTruncGT_unitSeq (m : ℕ) : seqTruncGT m unitSeq = 0 := by
  funext n; cases n <;> simp [seqTruncGT_def]

/-- Prefix truncation distributes over subtraction. -/
theorem seqTruncLE_sub (m : ℕ) (g h : ℕ → ℝ) :
    seqTruncLE m (g - h) = seqTruncLE m g - seqTruncLE m h := by
  funext n; by_cases hn : n ≤ m <;> simp [seqTruncLE_def, hn]

/-- Tail truncation distributes over subtraction. -/
theorem seqTruncGT_sub (m : ℕ) (g h : ℕ → ℝ) :
    seqTruncGT m (g - h) = seqTruncGT m g - seqTruncGT m h := by
  funext n; by_cases hn : m < n <;> simp [seqTruncGT_def, hn]

/-- Subspace $E_N = \{e \in \mathbb{R}^{\mathbb{N}_0} : e = e^{\le N}\}$ of order-$N$
polynomial coefficient sequences. -/
def truncSubspace (N : ℕ) : Submodule ℝ (ℕ → ℝ) where
  carrier := {e : ℕ → ℝ | e = seqTruncLE N e}
  add_mem' {a b} ha hb := by
    change a + b = seqTruncLE N (a + b)
    funext n
    have ha' := congrFun ha n; have hb' := congrFun hb n
    by_cases hn : n ≤ N <;> simp [seqTruncLE_def, hn] at ha' hb' ⊢; linarith
  zero_mem' := by funext n; simp [seqTruncLE_def]
  smul_mem' c {a} ha := by
    change c • a = seqTruncLE N (c • a)
    funext n
    have ha' := congrFun ha n
    by_cases hn : n ≤ N <;> simp [seqTruncLE_def, hn] at ha' ⊢
    simp [ha']

/-- Characterization of membership in `truncSubspace N`. -/
@[simp] theorem mem_truncSubspace_iff {N : ℕ} {e : ℕ → ℝ} :
    e ∈ truncSubspace N ↔ ∀ n : ℕ, N < n → e n = 0 := by
  change e = seqTruncLE N e ↔ _
  constructor
  · intro he n hn
    have := congrFun he n
    simpa [seqTruncLE_def, not_le.mpr hn] using this
  · intro h; funext n
    by_cases hn : n ≤ N
    · simp [seqTruncLE_def, hn]
    · simp [seqTruncLE_def, hn, h n (not_le.mp hn)]

/-- `seqTruncLE N g` lies in `truncSubspace N`. -/
theorem seqTruncLE_mem_truncSubspace (N : ℕ) (g : ℕ → ℝ) :
    seqTruncLE N g ∈ truncSubspace N :=
  mem_truncSubspace_iff.mpr fun n hn ↦ by simp [seqTruncLE_def, not_le.mpr hn]

/-- Every element of `truncSubspace N` is weighted-bounded for any `r > 0`. -/
theorem isWeightedBounded_of_mem_truncSubspace {r : ℝ} {N : ℕ} {e : ℕ → ℝ}
    (he : e ∈ truncSubspace N) : IsWeightedBounded r e := by
  let M := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun n ↦ weightedSeqTerm r e n)
  have hM : 0 ≤ M := le_trans (weightedSeqTerm_nonneg r e 0)
    (Finset.le_sup' (f := fun n ↦ weightedSeqTerm r e n)
      (Finset.mem_range.mpr (Nat.succ_pos N)))
  refine (weightedSeqNorm_le_iff (r := r) (p := e) (M := M)).mpr (fun n ↦ ?_) |>.1
  by_cases hn : n ≤ N
  · exact Finset.le_sup' (f := fun k ↦ weightedSeqTerm r e k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  · rw [weightedSeqTerm_def, mem_truncSubspace_iff.mp he n (not_le.mp hn),
      mul_zero, zero_div, abs_zero]
    exact hM

/-- Prefix truncation preserves weighted boundedness and does not increase the weighted norm. -/
theorem isWeightedBounded_seqTruncLE {r : ℝ} (m : ℕ) (g : ℕ → ℝ) :
    IsWeightedBounded r (seqTruncLE m g) :=
  isWeightedBounded_of_mem_truncSubspace (seqTruncLE_mem_truncSubspace m g)

/-- Prefix truncation is contractive in `weightedSeqNorm`. -/
theorem weightedSeqNorm_seqTruncLE_le {r : ℝ} (m : ℕ) {g : ℕ → ℝ} (hg : IsWeightedBounded r g) :
    weightedSeqNorm r (seqTruncLE m g) ≤ weightedSeqNorm r g := by
  refine (weightedSeqNorm_le_iff (r := r) (p := seqTruncLE m g)
    (M := weightedSeqNorm r g)).mpr (fun n ↦ ?_) |>.2
  by_cases hn : n ≤ m
  · simpa [weightedSeqTerm_def, seqTruncLE_def, hn] using weightedSeqTerm_le_weightedSeqNorm hg n
  · simp [weightedSeqTerm_def, seqTruncLE_def, hn, weightedSeqNorm_nonneg]

/-- Tail truncation preserves weighted boundedness. -/
theorem isWeightedBounded_seqTruncGT {r : ℝ} (m : ℕ) {g : ℕ → ℝ} (hg : IsWeightedBounded r g) :
    IsWeightedBounded r (seqTruncGT m g) := by
  refine (weightedSeqNorm_le_iff (r := r) (p := seqTruncGT m g)
    (M := weightedSeqNorm r g)).mpr (fun n ↦ ?_) |>.1
  by_cases hn : m < n
  · simpa [weightedSeqTerm_def, seqTruncGT_def, hn] using weightedSeqTerm_le_weightedSeqNorm hg n
  · simp [weightedSeqTerm_def, seqTruncGT_def, hn, weightedSeqNorm_nonneg]

/-- Tail truncation is contractive in `weightedSeqNorm`. -/
theorem weightedSeqNorm_seqTruncGT_le {r : ℝ} (m : ℕ) {g : ℕ → ℝ} (hg : IsWeightedBounded r g) :
    weightedSeqNorm r (seqTruncGT m g) ≤ weightedSeqNorm r g := by
  refine (weightedSeqNorm_le_iff (r := r) (p := seqTruncGT m g)
    (M := weightedSeqNorm r g)).mpr (fun n ↦ ?_) |>.2
  by_cases hn : m < n
  · simpa [weightedSeqTerm_def, seqTruncGT_def, hn] using weightedSeqTerm_le_weightedSeqNorm hg n
  · simp [weightedSeqTerm_def, seqTruncGT_def, hn, weightedSeqNorm_nonneg]

/-- Definition 3.3: pair truncation operator
$\pi_m(g, h) = (g^{\le m}, h^{\le m})$. -/
def pairTrunc (m : ℕ) (gh : (ℕ → ℝ) × (ℕ → ℝ)) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (seqTruncLE m gh.1, seqTruncLE m gh.2)

/-- Definitional unfolding of `pairTrunc`. -/
theorem pairTrunc_def (m : ℕ) (gh : (ℕ → ℝ) × (ℕ → ℝ)) :
    pairTrunc m gh = (seqTruncLE m gh.1, seqTruncLE m gh.2) := by
  rw [pairTrunc]

/-- Definition 3.3: bundled linear map
$\pi_m : (\mathbb{R}^2)^{\mathbb{N}_0} \to E_m \times E_m$. -/
def pairTruncLinearMap (m : ℕ) :
    ((ℕ → ℝ) × (ℕ → ℝ)) →ₗ[ℝ] (truncSubspace m × truncSubspace m) where
  toFun gh :=
    (⟨seqTruncLE m gh.1, seqTruncLE_mem_truncSubspace m gh.1⟩,
     ⟨seqTruncLE m gh.2, seqTruncLE_mem_truncSubspace m gh.2⟩)
  map_add' x y := by
    ext n <;> by_cases hn : n ≤ m <;> simp [seqTruncLE_def, hn]
  map_smul' c x := by
    ext n <;> by_cases hn : n ≤ m <;> simp [seqTruncLE_def, hn]

/-! ### Section 2: Polynomial approximation numerical scheme (Definition 3.4 & Remark 3.4) -/

/-- Truncated one-step propagator $\Lambda^{\le N}_{C;\,[a,b]\times[c,d]} = \pi_N \circ
\Lambda_{C;\,[a,b]\times[c,d]}$ (Definition 3.4). -/
noncomputable def polyApproxOp (N : ℕ) (C Δab Δcd : ℝ) (pq : (ℕ → ℝ) × (ℕ → ℝ)) :
    (ℕ → ℝ) × (ℕ → ℝ) :=
  pairTrunc N (goursatPropagator C Δab Δcd pq)

/-- Definitional unfolding of `polyApproxOp`. -/
theorem polyApproxOp_def (N : ℕ) (C Δab Δcd : ℝ) (pq : (ℕ → ℝ) × (ℕ → ℝ)) :
    polyApproxOp N C Δab Δcd pq =
      (seqTruncLE N (goursatTopCoeff C Δcd pq.1 pq.2),
       seqTruncLE N (goursatTopCoeff C Δab pq.2 pq.1)) := by
  rw [polyApproxOp, pairTrunc_def, goursatPropagator_def]

/-- Remark 3.4: on $E_N \times E_N$, the truncated operator $\Lambda^{\le N}$ reduces to finite
sums for $n \le N$ and vanishes for $n > N$. -/
theorem polyApproxOp_fst_eq_finSum {N : ℕ} {C Δab Δcd : ℝ} {p q : ℕ → ℝ}
    (hq : q ∈ truncSubspace N) (n : ℕ) :
    (polyApproxOp N C Δab Δcd (p, q)).1 n =
      if n ≤ N then
        (∑ k ∈ Finset.range (n + 1),
          p k * ((C * Δcd) ^ (n - k) * (k ! : ℝ) / (((n - k)! : ℝ) * (n ! : ℝ)))) +
        (∑ k ∈ Finset.Icc 1 N,
          q k * (C ^ n * Δcd ^ (n + k) * (k ! : ℝ) / (((n + k)! : ℝ) * (n ! : ℝ))))
      else 0 := by
  rw [polyApproxOp_def]
  dsimp only
  rw [seqTruncLE_def]
  split_ifs with hn
  · rw [goursatTopCoeff_def]
    congr 1
    have hts : (∑' k : ℕ,
        q (k + 1) * (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
          (((n + (k + 1))! : ℝ) * (n ! : ℝ)))) =
        ∑ k ∈ Finset.range N,
          q (k + 1) * (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
            (((n + (k + 1))! : ℝ) * (n ! : ℝ))) := by
      refine tsum_eq_sum fun k hk ↦ ?_
      have hgt : N < k + 1 := by simp only [Finset.mem_range, not_lt] at hk; omega
      rw [mem_truncSubspace_iff.mp hq (k + 1) hgt, zero_mul]
    rw [hts]
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
    · intro k₁ _ k₂ _ h; omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  · rfl

/-- Remark 3.4 (second component): on $E_N \times E_N$, the second component of
$\Lambda^{\le N}$ reduces to a finite sum for $n \le N$ and vanishes for $n > N$. -/
theorem polyApproxOp_snd_eq_finSum {N : ℕ} {C Δab Δcd : ℝ} {p q : ℕ → ℝ}
    (hp : p ∈ truncSubspace N) (n : ℕ) :
    (polyApproxOp N C Δab Δcd (p, q)).2 n =
      if n ≤ N then
        (∑ k ∈ Finset.range (n + 1),
          q k * ((C * Δab) ^ (n - k) * (k ! : ℝ) / (((n - k)! : ℝ) * (n ! : ℝ)))) +
        (∑ k ∈ Finset.Icc 1 N,
          p k * (C ^ n * Δab ^ (n + k) * (k ! : ℝ) / (((n + k)! : ℝ) * (n ! : ℝ))))
      else 0 := by
  have hsymm : (polyApproxOp N C Δab Δcd (p, q)).2 n =
      (polyApproxOp N C Δcd Δab (q, p)).1 n := by
    rw [polyApproxOp_def, polyApproxOp_def]
  rw [hsymm]
  exact polyApproxOp_fst_eq_finSum hp n

section PolyApproxGrid

variable {u u' v v' : ℝ}
variable (N : ℕ) (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
variable (C : Fin P_I.n → Fin P_J.n → ℝ)

private noncomputable def polyApproxPQ (i j : ℕ) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (match j with
   | 0 => unitSeq
   | j' + 1 =>
     if h : i < P_I.n ∧ j' < P_J.n then
       let prev := polyApproxPQ i j'
       seqTruncLE N (goursatTopCoeff (C ⟨i, h.1⟩ ⟨j', h.2⟩)
         (P_J.pts ⟨j' + 1, by omega⟩ - P_J.pts ⟨j', by omega⟩) prev.1 prev.2)
     else unitSeq,
   match i with
   | 0 => unitSeq
   | i' + 1 =>
     if h : i' < P_I.n ∧ j < P_J.n then
       let prev := polyApproxPQ i' j
       seqTruncLE N (goursatTopCoeff (C ⟨i', h.1⟩ ⟨j, h.2⟩)
         (P_I.pts ⟨i' + 1, by omega⟩ - P_I.pts ⟨i', by omega⟩) prev.2 prev.1)
     else unitSeq)
termination_by i + j

/-- Definition 3.4: truncated horizontal edge coefficients $\hat{p}^{ij} \in E_N$. -/
noncomputable def polyApproxP (i j : ℕ) : ℕ → ℝ := (polyApproxPQ N P_I P_J C i j).1

/-- Definition 3.4: truncated vertical edge coefficients $\hat{q}^{ij} \in E_N$. -/
noncomputable def polyApproxQ (i j : ℕ) : ℕ → ℝ := (polyApproxPQ N P_I P_J C i j).2

/-- Definition 3.4: truncated cell output $\hat{\Lambda}_{ij} = (\hat{p}^{i,j+1},
\hat{q}^{i+1,j}) \in E_N^2$. -/
noncomputable def polyApproxLambda (i : Fin P_I.n) (j : Fin P_J.n) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (polyApproxP N P_I P_J C i.1 (j.1 + 1), polyApproxQ N P_I P_J C (i.1 + 1) j.1)

/-- Definitional unfolding of `polyApproxLambda`. -/
theorem polyApproxLambda_def (i : Fin P_I.n) (j : Fin P_J.n) :
    polyApproxLambda N P_I P_J C i j =
      (polyApproxP N P_I P_J C i.1 (j.1 + 1), polyApproxQ N P_I P_J C (i.1 + 1) j.1) := by
  rw [polyApproxLambda]

/-- Initial bottom edge condition $\hat{p}^{i,0} = (1, 0, 0, \dots)$. -/
@[simp] theorem polyApproxP_zero_right (i : ℕ) : polyApproxP N P_I P_J C i 0 = unitSeq := by
  rw [polyApproxP, polyApproxPQ.eq_def]

/-- Initial left edge condition $\hat{q}^{0,j} = (1, 0, 0, \dots)$. -/
@[simp] theorem polyApproxQ_zero_left (j : ℕ) : polyApproxQ N P_I P_J C 0 j = unitSeq := by
  rw [polyApproxQ, polyApproxPQ.eq_def]

/-- Recursive step for $\hat{p}^{i, j+1}$. -/
theorem polyApproxP_succ_right (i : Fin P_I.n) (j : Fin P_J.n) :
    polyApproxP N P_I P_J C i.1 (j.1 + 1) =
      seqTruncLE N (goursatTopCoeff (C i j) (P_J.pts j.succ - P_J.pts j.castSucc)
        (polyApproxP N P_I P_J C i.1 j.1) (polyApproxQ N P_I P_J C i.1 j.1)) := by
  rw [polyApproxP, polyApproxPQ.eq_def]
  have h : i.1 < P_I.n ∧ j.1 < P_J.n := ⟨i.2, j.2⟩
  simp only [h, and_self, dite_true, polyApproxP, polyApproxQ]
  rfl

/-- Recursive step for $\hat{q}^{i+1, j}$. -/
theorem polyApproxQ_succ_left (i : Fin P_I.n) (j : Fin P_J.n) :
    polyApproxQ N P_I P_J C (i.1 + 1) j.1 =
      seqTruncLE N (goursatTopCoeff (C i j) (P_I.pts i.succ - P_I.pts i.castSucc)
        (polyApproxQ N P_I P_J C i.1 j.1) (polyApproxP N P_I P_J C i.1 j.1)) := by
  rw [polyApproxQ, polyApproxPQ.eq_def]
  have h : i.1 < P_I.n ∧ j.1 < P_J.n := ⟨i.2, j.2⟩
  simp only [h, and_self, dite_true, polyApproxP, polyApproxQ]
  rfl

/-- Each $\hat{p}^{ij}$ lies in $E_N$. -/
theorem polyApproxP_mem_truncSubspace (i j : ℕ) :
    polyApproxP N P_I P_J C i j ∈ truncSubspace N := by
  cases j with
  | zero =>
    rw [polyApproxP_zero_right]
    exact mem_truncSubspace_iff.mpr fun n hn ↦ by
      cases n with | zero => omega | succ m => simp
  | succ j' =>
    rw [polyApproxP, polyApproxPQ.eq_def]
    dsimp only
    split_ifs
    · exact seqTruncLE_mem_truncSubspace N _
    · exact mem_truncSubspace_iff.mpr fun n hn ↦ by
        cases n with | zero => omega | succ m => simp

/-- Each $\hat{q}^{ij}$ lies in $E_N$. -/
theorem polyApproxQ_mem_truncSubspace (i j : ℕ) :
    polyApproxQ N P_I P_J C i j ∈ truncSubspace N := by
  cases i with
  | zero =>
    rw [polyApproxQ_zero_left]
    exact mem_truncSubspace_iff.mpr fun n hn ↦ by
      cases n with | zero => omega | succ m => simp
  | succ i' =>
    rw [polyApproxQ, polyApproxPQ.eq_def]
    dsimp only
    split_ifs
    · exact seqTruncLE_mem_truncSubspace N _
    · exact mem_truncSubspace_iff.mpr fun n hn ↦ by
        cases n with | zero => omega | succ m => simp

/-- Definition 3.4: endpoint approximation
$\hat{k}^N(s_{\ell_x}, t_{\ell_y}) = \frac{1}{2} \sum_{n=0}^{N}
(\hat{p}^{\ell_x-1, \ell_y}_n (s_{\ell_x} - s_{\ell_x-1})^n +
\hat{q}^{\ell_x, \ell_y-1}_n (t_{\ell_y} - t_{\ell_y-1})^n)$. -/
noncomputable def polyApproxEndpoint : ℝ :=
  (1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1),
    (polyApproxP N P_I P_J C (P_I.n - 1) P_J.n n *
        (P_I.pts (Fin.last P_I.n) - P_I.pts ⟨P_I.n - 1, by have := P_I.hn; omega⟩) ^ n +
     polyApproxQ N P_I P_J C P_I.n (P_J.n - 1) n *
        (P_J.pts (Fin.last P_J.n) - P_J.pts ⟨P_J.n - 1, by have := P_J.hn; omega⟩) ^ n)

/-- Definitional unfolding of `polyApproxEndpoint`. -/
theorem polyApproxEndpoint_def :
    polyApproxEndpoint N P_I P_J C =
      (1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1),
        (polyApproxP N P_I P_J C (P_I.n - 1) P_J.n n *
            (P_I.pts (Fin.last P_I.n) - P_I.pts ⟨P_I.n - 1, by have := P_I.hn; omega⟩) ^ n +
         polyApproxQ N P_I P_J C P_I.n (P_J.n - 1) n *
            (P_J.pts (Fin.last P_J.n) - P_J.pts ⟨P_J.n - 1, by have := P_J.hn; omega⟩) ^ n) := by
  rw [polyApproxEndpoint]

/-- When all cell slopes vanish, `polyApproxP` and `polyApproxQ` stay equal to `unitSeq`. -/
theorem polyApproxPQ_eq_unitSeq_of_zero {C : Fin P_I.n → Fin P_J.n → ℝ}
    (hC : ∀ i j, C i j = 0) :
    ∀ i j : ℕ, polyApproxP N P_I P_J C i j = unitSeq ∧ polyApproxQ N P_I P_J C i j = unitSeq := by
  have haux : ∀ m : ℕ, ∀ i j : ℕ, i + j = m →
      polyApproxP N P_I P_J C i j = unitSeq ∧ polyApproxQ N P_I P_J C i j = unitSeq := by
    intro m; induction m with
    | zero =>
      intro i j hij
      have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi; subst hj; exact ⟨polyApproxP_zero_right _ _ _ _ _, polyApproxQ_zero_left _ _ _ _ _⟩
    | succ m ih =>
      intro i j hij
      constructor
      · cases j with
        | zero => exact polyApproxP_zero_right _ _ _ _ _
        | succ j' =>
          by_cases h : i < P_I.n ∧ j' < P_J.n
          · rw [polyApproxP_succ_right N P_I P_J C ⟨i, h.1⟩ ⟨j', h.2⟩, hC,
              (ih i j' (by omega)).1, (ih i j' (by omega)).2]
            funext n; cases n <;> simp [seqTruncLE_def, goursatTopCoeff_unitSeq]
          · rw [polyApproxP, polyApproxPQ.eq_def]; simp [h]
      · cases i with
        | zero => exact polyApproxQ_zero_left _ _ _ _ _
        | succ i' =>
          by_cases h : i' < P_I.n ∧ j < P_J.n
          · rw [polyApproxQ_succ_left N P_I P_J C ⟨i', h.1⟩ ⟨j, h.2⟩, hC,
              (ih i' j (by omega)).1, (ih i' j (by omega)).2]
            funext n; cases n <;> simp [seqTruncLE_def, goursatTopCoeff_unitSeq]
          · rw [polyApproxQ, polyApproxPQ.eq_def]; simp [h]
  intro i j; exact haux (i + j) i j rfl

/-- When both meshes vanish, `polyApproxP` and `polyApproxQ` stay equal to `unitSeq`. -/
theorem polyApproxPQ_eq_unitSeq_of_mesh_zero (hI : P_I.mesh = 0) (hJ : P_J.mesh = 0) :
    ∀ i j : ℕ, polyApproxP N P_I P_J C i j = unitSeq ∧ polyApproxQ N P_I P_J C i j = unitSeq := by
  have haux : ∀ m : ℕ, ∀ i j : ℕ, i + j = m →
      polyApproxP N P_I P_J C i j = unitSeq ∧ polyApproxQ N P_I P_J C i j = unitSeq := by
    intro m; induction m with
    | zero =>
      intro i j hij
      have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi; subst hj; exact ⟨polyApproxP_zero_right _ _ _ _ _, polyApproxQ_zero_left _ _ _ _ _⟩
    | succ m ih =>
      intro i j hij
      constructor
      · cases j with
        | zero => exact polyApproxP_zero_right _ _ _ _ _
        | succ j' =>
          by_cases h : i < P_I.n ∧ j' < P_J.n
          · have hδ : P_J.pts (⟨j', h.2⟩ : Fin P_J.n).succ -
                P_J.pts (⟨j', h.2⟩ : Fin P_J.n).castSucc = 0 :=
              le_antisymm ((P_J.sub_le_mesh ⟨j', h.2⟩).trans hJ.le) (P_J.sub_nonneg_pts _)
            rw [polyApproxP_succ_right N P_I P_J C ⟨i, h.1⟩ ⟨j', h.2⟩, hδ,
              (ih i j' (by omega)).1, (ih i j' (by omega)).2]
            funext n; cases n <;> simp [seqTruncLE_def, goursatTopCoeff_unitSeq]
          · rw [polyApproxP, polyApproxPQ.eq_def]; simp [h]
      · cases i with
        | zero => exact polyApproxQ_zero_left _ _ _ _ _
        | succ i' =>
          by_cases h : i' < P_I.n ∧ j < P_J.n
          · have hδ : P_I.pts (⟨i', h.1⟩ : Fin P_I.n).succ -
                P_I.pts (⟨i', h.1⟩ : Fin P_I.n).castSucc = 0 :=
              le_antisymm ((P_I.sub_le_mesh ⟨i', h.1⟩).trans hI.le) (P_I.sub_nonneg_pts _)
            rw [polyApproxQ_succ_left N P_I P_J C ⟨i', h.1⟩ ⟨j, h.2⟩, hδ,
              (ih i' j (by omega)).1, (ih i' j (by omega)).2]
            funext n; cases n <;> simp [seqTruncLE_def, goursatTopCoeff_unitSeq]
          · rw [polyApproxQ, polyApproxPQ.eq_def]; simp [h]
  intro i j; exact haux (i + j) i j rfl

end PolyApproxGrid

/-! ### Section 3: Core tail-truncation estimates and Local Truncation Error (Proposition 3.4) -/

private lemma factorial_mul_le_add_local (n m : ℕ) : n ! * m ! ≤ (n + m)! := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    calc n ! * ((k + 1) * k !) = (k + 1) * (n ! * k !) := by ring
      _ ≤ (n + k + 1) * (n + k)! := Nat.mul_le_mul (by omega) ih

/-- Tail sum bound for the modified Bessel series:
$\sum_{k=0}^\infty \frac{\alpha^{N+1+k}}{((N+1+k)!)^2} \le
\frac{\alpha^{N+1}}{((N+1)!)^2} I_0(2\sqrt{\alpha})$ for $\alpha \ge 0$. -/
theorem besselI_tail_tsum_le {α : ℝ} (hα : 0 ≤ α) (N : ℕ) :
    (∑' k : ℕ, α ^ (N + 1 + k) / (((N + 1 + k)! : ℝ) ^ 2)) ≤
      (α ^ (N + 1) / (((N + 1)! : ℝ) ^ 2)) * Real.besselI 0 (2 * Real.sqrt α) := by
  have hbes := hasSum_besselI_zero_two_sqrt hα 1
  simp only [one_pow, mul_one] at hbes
  have hle : ∀ k : ℕ, α ^ (N + 1 + k) / (((N + 1 + k)! : ℝ) ^ 2) ≤
      (α ^ (N + 1) / (((N + 1)! : ℝ) ^ 2)) * (α ^ k / ((k ! : ℝ) ^ 2)) := by
    intro k
    have hfac : (((N + 1)! : ℝ) * (k ! : ℝ)) ^ 2 ≤ (((N + 1 + k)! : ℝ) ^ 2) := by
      gcongr; exact_mod_cast factorial_mul_le_add_local (N + 1) k
    rw [pow_add, div_mul_div_comm, ← mul_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
  have hsum : Summable (fun k : ℕ ↦ α ^ (N + 1 + k) / (((N + 1 + k)! : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle (hbes.summable.mul_left _)
  calc (∑' k : ℕ, α ^ (N + 1 + k) / (((N + 1 + k)! : ℝ) ^ 2))
      ≤ ∑' k : ℕ, (α ^ (N + 1) / (((N + 1)! : ℝ) ^ 2)) * (α ^ k / ((k ! : ℝ) ^ 2)) :=
        hsum.tsum_le_tsum hle (hbes.summable.mul_left _)
    _ = (α ^ (N + 1) / (((N + 1)! : ℝ) ^ 2)) * Real.besselI 0 (2 * Real.sqrt α) := by
        rw [tsum_mul_left, hbes.tsum_eq]

/-- Key Step 1 bound (Eq. `\label{l1te1eq}` and Theorem 3.2 error-2 bound):
$\|\pi_N(\Lambda_{C;[a,b]\times[c,d]}(p, q)^{> N})\|_{\gamma + 1} \le
\|(p, q)\|_\gamma \frac{(\gamma K \Delta^2)^{N+1}}{((N+1)!)^2} I_0(2\sqrt{\gamma K}\Delta)$. -/
theorem weightedSeqNorm_truncLE_goursatTopCoeff_truncGT_le {C K Δ Δcd : ℝ} {γ N : ℕ}
    (hK : 0 < K) (hΔ : 0 < Δ) (hγ : 1 ≤ γ) (hC : |C| ≤ K) (hΔcd0 : 0 ≤ Δcd) (hΔcd : Δcd ≤ Δ)
    {p q : ℕ → ℝ} (hq : IsWeightedBounded ((γ : ℝ) * K * Δ) q) :
    weightedSeqNorm (((γ + 1 : ℕ) : ℝ) * K * Δ)
      (seqTruncLE N (goursatTopCoeff C Δcd (seqTruncGT N p) (seqTruncGT N q))) ≤
      weightedPairNorm ((γ : ℝ) * K * Δ) (p, q) *
        ((((γ : ℝ) * K * Δ ^ 2) ^ (N + 1)) / (((N + 1)! : ℝ) ^ 2)) *
        Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ) := by
  set r₁ : ℝ := (γ : ℝ) * K * Δ
  set r₂ : ℝ := ((γ + 1 : ℕ) : ℝ) * K * Δ
  set M : ℝ := weightedPairNorm r₁ (p, q)
  have hr₁ : 0 < r₁ := by positivity
  have hr₂ : 0 < r₂ := by positivity
  have hM0 : 0 ≤ M := weightedPairNorm_nonneg r₁ (p, q)
  have hMq : weightedSeqNorm r₁ q ≤ M := by
    simp only [M, weightedPairNorm_def]; exact le_max_right _ _
  refine (weightedSeqNorm_le_iff (r := r₂)
    (p := seqTruncLE N (goursatTopCoeff C Δcd (seqTruncGT N p) (seqTruncGT N q)))
    (M := M * ((((γ : ℝ) * K * Δ ^ 2) ^ (N + 1)) / (((N + 1)! : ℝ) ^ 2)) *
      Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ))).mpr (fun n ↦ ?_) |>.2
  by_cases hn : n ≤ N
  · rw [weightedSeqTerm_def, seqTruncLE_def, ite_eq_left_iff.mpr fun h ↦ (h hn).elim,
      goursatTopCoeff_def]
    have hfin0 : (∑ k ∈ Finset.range (n + 1),
        seqTruncGT N p k * ((C * Δcd) ^ (n - k) * (k ! : ℝ) / (((n - k)! : ℝ) * (n ! : ℝ)))) =
        0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k ≤ N := by simp only [Finset.mem_range] at hk; omega
      simp [seqTruncGT_def, not_lt.mpr hkn]
    rw [hfin0, zero_add]
    have htail_shift :
        (∑' k : ℕ, seqTruncGT N q (k + 1) *
          (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
            (((n + (k + 1))! : ℝ) * (n ! : ℝ)))) =
        ∑' j : ℕ, q (N + 1 + j) *
          (C ^ n * Δcd ^ (n + (N + 1 + j)) * ((N + 1 + j)! : ℝ) /
            (((n + (N + 1 + j))! : ℝ) * (n ! : ℝ))) := by
      have hq_sum : Summable (fun k : ℕ ↦ seqTruncGT N q (k + 1) *
          (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
            (((n + (k + 1))! : ℝ) * (n ! : ℝ)))) :=
        summable_goursatTopCoeff_tail
          (summable_pow_of_isWeightedBounded hr₁ (isWeightedBounded_seqTruncGT N hq) Δcd) n
      rw [← hq_sum.sum_add_tsum_nat_add N]
      have hpre0 : (∑ k ∈ Finset.range N, seqTruncGT N q (k + 1) *
          (C ^ n * Δcd ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
            (((n + (k + 1))! : ℝ) * (n ! : ℝ)))) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkN : ¬ N < k + 1 := by simp only [Finset.mem_range] at hk; omega
        simp [seqTruncGT_def, hkN]
      rw [hpre0, zero_add]
      refine tsum_congr fun j ↦ ?_
      have hgt : N < j + N + 1 := by omega
      rw [seqTruncGT_def, ite_eq_left_iff.mpr fun h ↦ (h hgt).elim,
        show j + N + 1 = N + 1 + j by omega]
    rw [htail_shift, abs_div, abs_of_pos (pow_pos hr₂ n), ← tsum_mul_left]
    have hfac_n : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hterm_le : ∀ j : ℕ,
        |((n ! : ℝ) ^ 2) * (q (N + 1 + j) *
          (C ^ n * Δcd ^ (n + (N + 1 + j)) * ((N + 1 + j)! : ℝ) /
            (((n + (N + 1 + j))! : ℝ) * (n ! : ℝ))))| ≤
        M * r₂ ^ n * (((γ : ℝ) * K * Δ ^ 2) ^ (N + 1 + j) / (((N + 1 + j)! : ℝ) ^ 2)) := by
      intro j
      set m := N + 1 + j
      have hqm : |q m| * ((m ! : ℝ) ^ 2) ≤ M * r₁ ^ m :=
        ((le_div_iff₀ (by positivity)).mp (abs_le_weightedSeqNorm hr₁ hq m)).trans
          (mul_le_mul_of_nonneg_right hMq (pow_nonneg hr₁.le m))
      have hfac_m : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hfac_nm : ((n + m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + m))
      have hfac_le : (n ! : ℝ) * (m ! : ℝ) ≤ ((n + m)! : ℝ) := by
        exact_mod_cast factorial_mul_le_add_local n m
      have hdiv : (n ! : ℝ) / ((n + m)! : ℝ) ≤ 1 / (m ! : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hKD_le : (K * Δ) ^ n ≤ r₂ ^ n := by
        have hge1 : (1 : ℝ) ≤ ((γ + 1 : ℕ) : ℝ) ^ n :=
          one_le_pow₀ (by exact_mod_cast (show 1 ≤ γ + 1 by omega))
        have hr2 : r₂ ^ n = ((γ + 1 : ℕ) : ℝ) ^ n * (K * Δ) ^ n := by
          simp only [r₂, mul_assoc, mul_pow]
        rw [hr2]; nlinarith [pow_nonneg (mul_nonneg hK.le hΔ.le) n]
      rw [pow_add Δcd n m]
      simp only [abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_nonneg hΔcd0]
      calc ((n ! : ℝ) ^ 2) *
            (|q m| * (|C| ^ n * (Δcd ^ n * Δcd ^ m) * (m ! : ℝ) / (((n + m)! : ℝ) * (n ! : ℝ))))
          = (|C| ^ n * Δcd ^ n) * (|q m| * ((m ! : ℝ) ^ 2)) * Δcd ^ m *
            ((n ! : ℝ) / ((n + m)! : ℝ)) / (m ! : ℝ) := by
            field_simp [hfac_n, hfac_m, hfac_nm]
        _ ≤ (K ^ n * Δ ^ n) * (M * r₁ ^ m) * Δ ^ m * (1 / (m ! : ℝ)) / (m ! : ℝ) := by gcongr
        _ = (K * Δ) ^ n * (M * (((γ : ℝ) * K * Δ ^ 2) ^ m / ((m ! : ℝ) ^ 2))) := by
            simp only [r₁, mul_pow, sq Δ]; field_simp [hfac_m]
        _ ≤ r₂ ^ n * (M * (((γ : ℝ) * K * Δ ^ 2) ^ m / ((m ! : ℝ) ^ 2))) := by gcongr
        _ = M * r₂ ^ n * (((γ : ℝ) * K * Δ ^ 2) ^ m / ((m ! : ℝ) ^ 2)) := by ring
    have hbes := hasSum_besselI_zero_two_sqrt (α := (γ : ℝ) * K * Δ ^ 2) (by positivity) 1
    simp only [one_pow, mul_one] at hbes
    have htail_sum : Summable (fun j : ℕ ↦
        ((γ : ℝ) * K * Δ ^ 2) ^ (N + 1 + j) / (((N + 1 + j)! : ℝ) ^ 2)) := by
      have := hbes.summable.comp_injective (fun a b (h : N + 1 + a = N + 1 + b) ↦ by omega)
      simpa [Function.comp_def] using this
    have hnorm_sum : Summable (fun j : ℕ ↦
        ‖((n ! : ℝ) ^ 2) * (q (N + 1 + j) *
          (C ^ n * Δcd ^ (n + (N + 1 + j)) * ((N + 1 + j)! : ℝ) /
            (((n + (N + 1 + j))! : ℝ) * (n ! : ℝ))))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun j ↦ by simpa only [Real.norm_eq_abs] using hterm_le j)
        (htail_sum.mul_left _)
    have habs_sum : Summable (fun j : ℕ ↦
        |((n ! : ℝ) ^ 2) * (q (N + 1 + j) *
          (C ^ n * Δcd ^ (n + (N + 1 + j)) * ((N + 1 + j)! : ℝ) /
            (((n + (N + 1 + j))! : ℝ) * (n ! : ℝ))))|) := by
      simpa only [Real.norm_eq_abs] using hnorm_sum
    have hsq_eq : Real.sqrt ((γ : ℝ) * K * Δ ^ 2) = Real.sqrt ((γ : ℝ) * K) * Δ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hΔ.le]
    have hnum : |∑' j : ℕ, ((n ! : ℝ) ^ 2) * (q (N + 1 + j) *
        (C ^ n * Δcd ^ (n + (N + 1 + j)) * ((N + 1 + j)! : ℝ) /
          (((n + (N + 1 + j))! : ℝ) * (n ! : ℝ))))| ≤
        M * r₂ ^ n * ((((γ : ℝ) * K * Δ ^ 2) ^ (N + 1) / (((N + 1)! : ℝ) ^ 2)) *
          Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ)) := by
      calc |∑' j : ℕ, _|
          ≤ ∑' j : ℕ, |_| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' j : ℕ, M * r₂ ^ n *
              (((γ : ℝ) * K * Δ ^ 2) ^ (N + 1 + j) / (((N + 1 + j)! : ℝ) ^ 2)) :=
            habs_sum.tsum_le_tsum hterm_le (htail_sum.mul_left _)
        _ = M * r₂ ^ n * ∑' j : ℕ,
              (((γ : ℝ) * K * Δ ^ 2) ^ (N + 1 + j) / (((N + 1 + j)! : ℝ) ^ 2)) := tsum_mul_left
        _ ≤ M * r₂ ^ n * ((((γ : ℝ) * K * Δ ^ 2) ^ (N + 1) / (((N + 1)! : ℝ) ^ 2)) *
              Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ)) := by
            gcongr
            have htail := besselI_tail_tsum_le (α := (γ : ℝ) * K * Δ ^ 2) (by positivity) N
            rwa [hsq_eq, ← mul_assoc] at htail
    rw [div_le_iff₀ (pow_pos hr₂ n)]
    linarith [hnum]
  · rw [weightedSeqTerm_def, seqTruncLE_def, ite_eq_right_iff.mpr fun h ↦ (hn h).elim,
      mul_zero, zero_div, abs_zero]
    have := (Real.besselI_zero_left_pos (2 * Real.sqrt ((γ : ℝ) * K) * Δ)).le
    positivity

/-- One-step polynomial approximation at the top-right corner $(b, d)$ (Eq. `\label{ltedef}`):
$\hat{k}^N(b, d) = \frac{1}{2} \sum_{n=0}^N (\hat{p}_n (b - a)^n + \hat{q}_n (d - c)^n)$
where $(\hat{p}, \hat{q}) = \Lambda^{\le N}_{C;[a,b]\times[c,d]}(p^{\le N}, q^{\le N})$. -/
noncomputable def localTruncApprox (N : ℕ) (C a b c d : ℝ) (p q : ℕ → ℝ) : ℝ :=
  let pqHat := polyApproxOp N C (b - a) (d - c) (pairTrunc N (p, q))
  (1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1), (pqHat.1 n * (b - a) ^ n + pqHat.2 n * (d - c) ^ n)

/-- Definitional unfolding of `localTruncApprox`. -/
theorem localTruncApprox_def (N : ℕ) (C a b c d : ℝ) (p q : ℕ → ℝ) :
    localTruncApprox N C a b c d p q =
      (1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1),
        ((polyApproxOp N C (b - a) (d - c) (pairTrunc N (p, q))).1 n * (b - a) ^ n +
         (polyApproxOp N C (b - a) (d - c) (pairTrunc N (p, q))).2 n * (d - c) ^ n) := by
  rw [localTruncApprox]

/-- Helper bounding a weighted-bounded finite or infinite linear combination at scale `r`. -/
theorem abs_half_sum_range_le {r Δ Δ₁ Δ₂ : ℝ} (hr : 0 < r) (hΔ₁0 : 0 ≤ Δ₁) (hΔ₁ : Δ₁ ≤ Δ)
    (hΔ₂0 : 0 ≤ Δ₂) (hΔ₂ : Δ₂ ≤ Δ) (hΔ0 : 0 ≤ Δ) {u v : ℕ → ℝ}
    (hu : IsWeightedBounded r u) (hv : IsWeightedBounded r v) (N : ℕ) :
    |(1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1), (u n * Δ₁ ^ n + v n * Δ₂ ^ n)| ≤
      weightedPairNorm r (u, v) * Real.besselI 0 (2 * Real.sqrt (r * Δ)) := by
  set M := weightedPairNorm r (u, v)
  have hMu : weightedSeqNorm r u ≤ M := by
    simp only [M, weightedPairNorm_def]; exact le_max_left _ _
  have hMv : weightedSeqNorm r v ≤ M := by
    simp only [M, weightedPairNorm_def]; exact le_max_right _ _
  have hM0 : 0 ≤ M := weightedPairNorm_nonneg r (u, v)
  have hbes := hasSum_besselI_zero_two_sqrt (α := r * Δ) (by positivity) 1
  simp only [one_pow, mul_one] at hbes
  have hterm : ∀ n : ℕ, |u n * Δ₁ ^ n + v n * Δ₂ ^ n| ≤
      2 * M * ((r * Δ) ^ n / ((n ! : ℝ) ^ 2)) := by
    intro n
    have hu_n : |u n| ≤ M * r ^ n / ((n ! : ℝ) ^ 2) :=
      (abs_le_weightedSeqNorm hr hu n).trans (by gcongr)
    have hv_n : |v n| ≤ M * r ^ n / ((n ! : ℝ) ^ 2) :=
      (abs_le_weightedSeqNorm hr hv n).trans (by gcongr)
    calc |u n * Δ₁ ^ n + v n * Δ₂ ^ n|
        ≤ |u n| * Δ₁ ^ n + |v n| * Δ₂ ^ n := by
          simpa [abs_mul, abs_pow, abs_of_nonneg hΔ₁0, abs_of_nonneg hΔ₂0] using
            abs_add_le (u n * Δ₁ ^ n) (v n * Δ₂ ^ n)
      _ ≤ (M * r ^ n / ((n ! : ℝ) ^ 2)) * Δ ^ n + (M * r ^ n / ((n ! : ℝ) ^ 2)) * Δ ^ n := by
          gcongr
      _ = 2 * M * ((r * Δ) ^ n / ((n ! : ℝ) ^ 2)) := by rw [mul_pow]; ring
  calc |(1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1), (u n * Δ₁ ^ n + v n * Δ₂ ^ n)|
      = (1 / 2 : ℝ) * |∑ n ∈ Finset.range (N + 1), (u n * Δ₁ ^ n + v n * Δ₂ ^ n)| := by
        rw [abs_mul, abs_of_pos (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1), |u n * Δ₁ ^ n + v n * Δ₂ ^ n| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1), (2 * M * ((r * Δ) ^ n / ((n ! : ℝ) ^ 2))) := by
        gcongr with n _; exact hterm n
    _ = M * ∑ n ∈ Finset.range (N + 1), ((r * Δ) ^ n / ((n ! : ℝ) ^ 2)) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ M * Real.besselI 0 (2 * Real.sqrt (r * Δ)) := by
        gcongr
        rw [← hbes.tsum_eq]
        exact hbes.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)

/-- Helper bounding a weighted-bounded tail series at scale `r`. -/
theorem abs_half_tsum_tail_le {r Δ Δ₁ Δ₂ : ℝ} (hr : 0 < r) (hΔ₁0 : 0 ≤ Δ₁) (hΔ₁ : Δ₁ ≤ Δ)
    (hΔ₂0 : 0 ≤ Δ₂) (hΔ₂ : Δ₂ ≤ Δ) (hΔ0 : 0 ≤ Δ) {u v : ℕ → ℝ}
    (hu : IsWeightedBounded r u) (hv : IsWeightedBounded r v) (N : ℕ) :
    |(1 / 2 : ℝ) * ∑' k : ℕ, (u (N + 1 + k) * Δ₁ ^ (N + 1 + k) +
        v (N + 1 + k) * Δ₂ ^ (N + 1 + k))| ≤
      weightedPairNorm r (u, v) * ((r * Δ) ^ (N + 1) / (((N + 1)! : ℝ) ^ 2)) *
        Real.besselI 0 (2 * Real.sqrt (r * Δ)) := by
  set M := weightedPairNorm r (u, v)
  have hMu : weightedSeqNorm r u ≤ M := by
    simp only [M, weightedPairNorm_def]; exact le_max_left _ _
  have hMv : weightedSeqNorm r v ≤ M := by
    simp only [M, weightedPairNorm_def]; exact le_max_right _ _
  have hM0 : 0 ≤ M := weightedPairNorm_nonneg r (u, v)
  have hbes := hasSum_besselI_zero_two_sqrt (α := r * Δ) (by positivity) 1
  simp only [one_pow, mul_one] at hbes
  have htail_sum : Summable (fun k : ℕ ↦ (r * Δ) ^ (N + 1 + k) / (((N + 1 + k)! : ℝ) ^ 2)) := by
    have := hbes.summable.comp_injective (fun a b (h : N + 1 + a = N + 1 + b) ↦ by omega)
    simpa [Function.comp_def] using this
  have hterm : ∀ k : ℕ,
      |u (N + 1 + k) * Δ₁ ^ (N + 1 + k) + v (N + 1 + k) * Δ₂ ^ (N + 1 + k)| ≤
      2 * M * ((r * Δ) ^ (N + 1 + k) / (((N + 1 + k)! : ℝ) ^ 2)) := by
    intro k
    set m := N + 1 + k
    have hu_m : |u m| ≤ M * r ^ m / ((m ! : ℝ) ^ 2) :=
      (abs_le_weightedSeqNorm hr hu m).trans (by gcongr)
    have hv_m : |v m| ≤ M * r ^ m / ((m ! : ℝ) ^ 2) :=
      (abs_le_weightedSeqNorm hr hv m).trans (by gcongr)
    calc |u m * Δ₁ ^ m + v m * Δ₂ ^ m|
        ≤ |u m| * Δ₁ ^ m + |v m| * Δ₂ ^ m := by
          simpa [abs_mul, abs_pow, abs_of_nonneg hΔ₁0, abs_of_nonneg hΔ₂0] using
            abs_add_le (u m * Δ₁ ^ m) (v m * Δ₂ ^ m)
      _ ≤ (M * r ^ m / ((m ! : ℝ) ^ 2)) * Δ ^ m + (M * r ^ m / ((m ! : ℝ) ^ 2)) * Δ ^ m := by
          gcongr
      _ = 2 * M * ((r * Δ) ^ m / ((m ! : ℝ) ^ 2)) := by rw [mul_pow]; ring
  have hnorm_sum : Summable (fun k : ℕ ↦
      ‖u (N + 1 + k) * Δ₁ ^ (N + 1 + k) + v (N + 1 + k) * Δ₂ ^ (N + 1 + k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa only [Real.norm_eq_abs] using hterm k) (htail_sum.mul_left _)
  have habs_sum : Summable (fun k : ℕ ↦
      |u (N + 1 + k) * Δ₁ ^ (N + 1 + k) + v (N + 1 + k) * Δ₂ ^ (N + 1 + k)|) := by
    simpa only [Real.norm_eq_abs] using hnorm_sum
  calc |(1 / 2 : ℝ) * ∑' k : ℕ, (u (N + 1 + k) * Δ₁ ^ (N + 1 + k) +
          v (N + 1 + k) * Δ₂ ^ (N + 1 + k))|
      = (1 / 2 : ℝ) * |∑' k : ℕ, (u (N + 1 + k) * Δ₁ ^ (N + 1 + k) +
          v (N + 1 + k) * Δ₂ ^ (N + 1 + k))| := by
        rw [abs_mul, abs_of_pos (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * ∑' k : ℕ, |u (N + 1 + k) * Δ₁ ^ (N + 1 + k) +
          v (N + 1 + k) * Δ₂ ^ (N + 1 + k)| := by
        gcongr; simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ (1 / 2 : ℝ) * ∑' k : ℕ, (2 * M * ((r * Δ) ^ (N + 1 + k) / (((N + 1 + k)! : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left (habs_sum.tsum_le_tsum hterm (htail_sum.mul_left _))
          (by norm_num)
    _ = M * ∑' k : ℕ, ((r * Δ) ^ (N + 1 + k) / (((N + 1 + k)! : ℝ) ^ 2)) := by
        rw [tsum_mul_left]; ring
    _ ≤ M * (((r * Δ) ^ (N + 1) / (((N + 1)! : ℝ) ^ 2)) *
          Real.besselI 0 (2 * Real.sqrt (r * Δ))) := by
        gcongr; exact besselI_tail_tsum_le (by positivity) N
    _ = M * ((r * Δ) ^ (N + 1) / (((N + 1)! : ℝ) ^ 2)) *
          Real.besselI 0 (2 * Real.sqrt (r * Δ)) := by ring

/-- **Proposition 3.4 (`\label{prop:lte}`, Local Truncation Error)**: for a single rectangle
$[a, b] \times [c, d]$ with coupling $C \ne 0$, $\Delta = \max(b - a, d - c) > 0$, and boundary
power-series coefficients $(p, q)$ of finite weighted norm $\|(p, q)\|_\gamma$ ($\gamma \ge 1$),
the local truncation error $|k(b, d) - \hat{k}^N(b, d)|$ satisfies
$$
  |k(b, d) - \hat{k}^N(b, d)| \le 2 \|(p, q)\|_\gamma
  I_0(2\sqrt{\gamma |C|} \Delta)\, I_0(2\sqrt{(\gamma + 1) |C|} \Delta)\,
  \frac{(|C| \Delta^2)^{N+1} (\gamma + 1)^{N+1}}{((N + 1)!)^2}.
$$ -/
theorem local_truncation_error_bound {C a b c d : ℝ} {γ N : ℕ}
    (hC : C ≠ 0) (hab : a ≤ b) (hcd : c ≤ d) (hΔ : 0 < max (b - a) (d - c)) (hγ : 1 ≤ γ)
    {σ τ : ℝ → ℝ} {p q : ℕ → ℝ}
    (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hτ : ContDiffOn ℝ 1 τ (Icc c d))
    (hmatch : σ a = τ c)
    (hp : IsWeightedBounded ((γ : ℝ) * |C| * max (b - a) (d - c)) p)
    (hq : IsWeightedBounded ((γ : ℝ) * |C| * max (b - a) (d - c)) q)
    (hσ_eq : ∀ r ∈ Icc a b, HasSum (fun n : ℕ ↦ p n * (r - a) ^ n) (σ r))
    (hτ_eq : ∀ r ∈ Icc c d, HasSum (fun n : ℕ ↦ q n * (r - c) ^ n) (τ r)) :
    let Δ := max (b - a) (d - c)
    |goursatRiemannSol C a c σ τ b d - localTruncApprox N C a b c d p q| ≤
      2 * weightedPairNorm ((γ : ℝ) * |C| * Δ) (p, q) *
        Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * |C|) * Δ) *
        Real.besselI 0 (2 * Real.sqrt (((γ + 1 : ℕ) : ℝ) * |C|) * Δ) *
        ((|C| * Δ ^ 2) ^ (N + 1) * (((γ + 1 : ℕ) : ℝ) ^ (N + 1)) / (((N + 1)! : ℝ) ^ 2)) := by
  intro Δ
  set K := |C|
  have hK : 0 < K := abs_pos.mpr hC
  have hΔab0 : 0 ≤ b - a := sub_nonneg.mpr hab
  have hΔcd0 : 0 ≤ d - c := sub_nonneg.mpr hcd
  have hΔab : b - a ≤ Δ := le_max_left _ _
  have hΔcd : d - c ≤ Δ := le_max_right _ _
  set r₁ := (γ : ℝ) * K * Δ
  set r₂ := ((γ + 1 : ℕ) : ℝ) * K * Δ
  have hr₁ : 0 < r₁ := by positivity
  have hr₂ : 0 < r₂ := by positivity
  set pTil := goursatTopCoeff C (d - c) p q
  set qTil := goursatTopCoeff C (b - a) q p
  set pqHat := polyApproxOp N C (b - a) (d - c) (pairTrunc N (p, q))
  have hpTil_bdd : IsWeightedBounded r₂ pTil :=
    isWeightedBounded_goursatTopCoeff hK hΔ hγ le_rfl hΔcd0 hΔcd hp hq
  have hqTil_bdd : IsWeightedBounded r₂ qTil :=
    isWeightedBounded_goursatTopCoeff hK hΔ hγ le_rfl hΔab0 hΔab hq hp
  have hsum_top := hasSum_goursatTopCoeff (C := C) hab hcd hσ hτ hmatch
    (summable_pow_of_isWeightedBounded hr₁ hp (b - a))
    (summable_pow_of_isWeightedBounded hr₁ hq (d - c)) hσ_eq hτ_eq (right_mem_Icc.mpr hab)
  have hsum_right := hasSum_goursatRightCoeff (C := C) hab hcd hσ hτ hmatch
    (summable_pow_of_isWeightedBounded hr₁ hp (b - a))
    (summable_pow_of_isWeightedBounded hr₁ hq (d - c)) hσ_eq hτ_eq (right_mem_Icc.mpr hcd)
  have hsum_comb : HasSum (fun n : ℕ ↦ pTil n * (b - a) ^ n + qTil n * (d - c) ^ n)
      (2 * goursatRiemannSol C a c σ τ b d) := by
    simpa [two_mul] using hsum_top.add hsum_right
  have hdecomp : goursatRiemannSol C a c σ τ b d - localTruncApprox N C a b c d p q =
      (1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1),
        ((pTil n - pqHat.1 n) * (b - a) ^ n + (qTil n - pqHat.2 n) * (d - c) ^ n) +
      (1 / 2 : ℝ) * ∑' k : ℕ,
        (pTil (N + 1 + k) * (b - a) ^ (N + 1 + k) +
         qTil (N + 1 + k) * (d - c) ^ (N + 1 + k)) := by
    have hsplit := hsum_comb.summable.sum_add_tsum_nat_add (N + 1)
    rw [hsum_comb.tsum_eq] at hsplit
    rw [localTruncApprox_def]
    have hsub : (∑ n ∈ Finset.range (N + 1), (pTil n * (b - a) ^ n + qTil n * (d - c) ^ n)) -
        (∑ n ∈ Finset.range (N + 1), (pqHat.1 n * (b - a) ^ n + pqHat.2 n * (d - c) ^ n)) =
        ∑ n ∈ Finset.range (N + 1),
          ((pTil n - pqHat.1 n) * (b - a) ^ n + (qTil n - pqHat.2 n) * (d - c) ^ n) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hts : (∑' k : ℕ, (pTil (k + (N + 1)) * (b - a) ^ (k + (N + 1)) +
        qTil (k + (N + 1)) * (d - c) ^ (k + (N + 1)))) =
        ∑' k : ℕ, (pTil (N + 1 + k) * (b - a) ^ (N + 1 + k) +
          qTil (N + 1 + k) * (d - c) ^ (N + 1 + k)) :=
      tsum_congr fun k ↦ by rw [Nat.add_comm k (N + 1)]
    rw [hts] at hsplit
    linarith
  -- Identify error components e1^<=N and e2^<=N as seqTruncLE N (goursatTopCoeff ... truncGT N ...)
  set e1 := seqTruncLE N (goursatTopCoeff C (d - c) (seqTruncGT N p) (seqTruncGT N q))
  set e2 := seqTruncLE N (goursatTopCoeff C (b - a) (seqTruncGT N q) (seqTruncGT N p))
  have he1_eq : ∀ n ∈ Finset.range (N + 1), pTil n - pqHat.1 n = e1 n := by
    intro n hn
    have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hpq1 : pqHat.1 n = seqTruncLE N (goursatTopCoeff C (d - c)
        (seqTruncLE N p) (seqTruncLE N q)) n := by
      simp only [pqHat, polyApproxOp_def, pairTrunc_def]
    rw [hpq1]
    simp only [e1, seqTruncLE_def, hn', ite_true, pTil]
    have hadd := goursatTopCoeff_add (C := C) (Δcd := d - c) (n := n)
      (p₁ := seqTruncLE N p) (p₂ := seqTruncGT N p)
      (q₁ := seqTruncLE N q) (q₂ := seqTruncGT N q)
      (summable_goursatTopCoeff_tail
        (summable_pow_of_isWeightedBounded hr₁ (isWeightedBounded_seqTruncLE N q) _) n)
      (summable_goursatTopCoeff_tail
        (summable_pow_of_isWeightedBounded hr₁ (isWeightedBounded_seqTruncGT N hq) _) n)
    rw [seqTruncLE_add_seqTruncGT, seqTruncLE_add_seqTruncGT] at hadd
    linarith
  have he2_eq : ∀ n ∈ Finset.range (N + 1), qTil n - pqHat.2 n = e2 n := by
    intro n hn
    have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hpq2 : pqHat.2 n = seqTruncLE N (goursatTopCoeff C (b - a)
        (seqTruncLE N q) (seqTruncLE N p)) n := by
      simp only [pqHat, polyApproxOp_def, pairTrunc_def]
    rw [hpq2]
    simp only [e2, seqTruncLE_def, hn', ite_true, qTil]
    have hadd := goursatTopCoeff_add (C := C) (Δcd := b - a) (n := n)
      (p₁ := seqTruncLE N q) (p₂ := seqTruncGT N q)
      (q₁ := seqTruncLE N p) (q₂ := seqTruncGT N p)
      (summable_goursatTopCoeff_tail
        (summable_pow_of_isWeightedBounded hr₁ (isWeightedBounded_seqTruncLE N p) _) n)
      (summable_goursatTopCoeff_tail
        (summable_pow_of_isWeightedBounded hr₁ (isWeightedBounded_seqTruncGT N hp) _) n)
    rw [seqTruncLE_add_seqTruncGT, seqTruncLE_add_seqTruncGT] at hadd
    linarith
  have hsq2 : Real.sqrt (r₂ * Δ) = Real.sqrt (((γ + 1 : ℕ) : ℝ) * K) * Δ := by
    rw [show r₂ * Δ = (((γ + 1 : ℕ) : ℝ) * K) * Δ ^ 2 by simp only [r₂]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hΔ.le]
  have hLTE1 : |(1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1),
      ((pTil n - pqHat.1 n) * (b - a) ^ n + (qTil n - pqHat.2 n) * (d - c) ^ n)| ≤
      weightedPairNorm r₁ (p, q) *
        Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ) *
        Real.besselI 0 (2 * Real.sqrt (((γ + 1 : ℕ) : ℝ) * K) * Δ) *
        ((K * Δ ^ 2) ^ (N + 1) * (((γ + 1 : ℕ) : ℝ) ^ (N + 1)) / (((N + 1)! : ℝ) ^ 2)) := by
    have hsum_eq : (∑ n ∈ Finset.range (N + 1),
        ((pTil n - pqHat.1 n) * (b - a) ^ n + (qTil n - pqHat.2 n) * (d - c) ^ n)) =
        ∑ n ∈ Finset.range (N + 1), (e1 n * (b - a) ^ n + e2 n * (d - c) ^ n) :=
      Finset.sum_congr rfl fun n hn ↦ by rw [he1_eq n hn, he2_eq n hn]
    rw [hsum_eq]
    have he1_bdd : IsWeightedBounded r₂ e1 :=
      isWeightedBounded_of_mem_truncSubspace (seqTruncLE_mem_truncSubspace N _)
    have he2_bdd : IsWeightedBounded r₂ e2 :=
      isWeightedBounded_of_mem_truncSubspace (seqTruncLE_mem_truncSubspace N _)
    have he_norm : weightedPairNorm r₂ (e1, e2) ≤
        weightedPairNorm r₁ (p, q) *
          ((((γ : ℝ) * K * Δ ^ 2) ^ (N + 1)) / (((N + 1)! : ℝ) ^ 2)) *
          Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ) := by
      rw [weightedPairNorm_def]
      refine max_le
        (weightedSeqNorm_truncLE_goursatTopCoeff_truncGT_le hK hΔ hγ le_rfl hΔcd0 hΔcd hq)
        ((weightedSeqNorm_truncLE_goursatTopCoeff_truncGT_le hK hΔ hγ le_rfl hΔab0 hΔab hp).trans
          (by rw [weightedPairNorm_def, weightedPairNorm_def, max_comm]))
    have hγ_le : ((γ : ℝ) * K * Δ ^ 2) ^ (N + 1) ≤
        (K * Δ ^ 2) ^ (N + 1) * (((γ + 1 : ℕ) : ℝ) ^ (N + 1)) := by
      rw [← mul_pow]
      have h1 : (γ : ℝ) ≤ ((γ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ γ
      have h2 : (γ : ℝ) * K * Δ ^ 2 ≤ K * Δ ^ 2 * ((γ + 1 : ℕ) : ℝ) := by
        nlinarith [mul_nonneg hK.le (sq_nonneg Δ)]
      exact pow_le_pow_left₀ (by positivity) h2 (N + 1)
    have hstep := abs_half_sum_range_le hr₂ hΔab0 hΔab hΔcd0 hΔcd hΔ.le he1_bdd he2_bdd N
    rw [hsq2, ← mul_assoc] at hstep
    have hbes1 : 0 ≤ Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ) :=
      (Real.besselI_zero_left_pos _).le
    have hbes2 : 0 ≤ Real.besselI 0 (2 * Real.sqrt (((γ + 1 : ℕ) : ℝ) * K) * Δ) :=
      (Real.besselI_zero_left_pos _).le
    have hM0 : 0 ≤ weightedPairNorm r₁ (p, q) := weightedPairNorm_nonneg r₁ (p, q)
    calc |(1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1), (e1 n * (b - a) ^ n + e2 n * (d - c) ^ n)|
        ≤ weightedPairNorm r₂ (e1, e2) *
            Real.besselI 0 (2 * Real.sqrt (((γ + 1 : ℕ) : ℝ) * K) * Δ) := hstep
      _ ≤ (weightedPairNorm r₁ (p, q) *
            ((((γ : ℝ) * K * Δ ^ 2) ^ (N + 1)) / (((N + 1)! : ℝ) ^ 2)) *
            Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ)) *
            Real.besselI 0 (2 * Real.sqrt (((γ + 1 : ℕ) : ℝ) * K) * Δ) := by gcongr
      _ ≤ (weightedPairNorm r₁ (p, q) *
            (((K * Δ ^ 2) ^ (N + 1) * (((γ + 1 : ℕ) : ℝ) ^ (N + 1))) / (((N + 1)! : ℝ) ^ 2)) *
            Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ)) *
            Real.besselI 0 (2 * Real.sqrt (((γ + 1 : ℕ) : ℝ) * K) * Δ) := by gcongr
      _ = weightedPairNorm r₁ (p, q) *
            Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ) *
            Real.besselI 0 (2 * Real.sqrt (((γ + 1 : ℕ) : ℝ) * K) * Δ) *
            ((K * Δ ^ 2) ^ (N + 1) * (((γ + 1 : ℕ) : ℝ) ^ (N + 1)) / (((N + 1)! : ℝ) ^ 2)) := by
          ring
  have hLTE2 : |(1 / 2 : ℝ) * ∑' k : ℕ,
      (pTil (N + 1 + k) * (b - a) ^ (N + 1 + k) +
       qTil (N + 1 + k) * (d - c) ^ (N + 1 + k))| ≤
      weightedPairNorm r₁ (p, q) *
        Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ) *
        Real.besselI 0 (2 * Real.sqrt (((γ + 1 : ℕ) : ℝ) * K) * Δ) *
        ((K * Δ ^ 2) ^ (N + 1) * (((γ + 1 : ℕ) : ℝ) ^ (N + 1)) / (((N + 1)! : ℝ) ^ 2)) := by
    have hstep := abs_half_tsum_tail_le hr₂ hΔab0 hΔab hΔcd0 hΔcd hΔ.le hpTil_bdd hqTil_bdd N
    rw [hsq2, ← mul_assoc] at hstep
    have hnorm_til : weightedPairNorm r₂ (pTil, qTil) ≤
        weightedPairNorm r₁ (p, q) * Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ) := by
      rw [weightedPairNorm_def]
      exact max_le
        (weightedSeqNorm_goursatTopCoeff_le hK hΔ hγ le_rfl hΔcd0 hΔcd hp hq)
        ((weightedSeqNorm_goursatTopCoeff_le hK hΔ hγ le_rfl hΔab0 hΔab hq hp).trans
          (by rw [weightedPairNorm_def, weightedPairNorm_def, max_comm]))
    have hr2_pow : (r₂ * Δ) ^ (N + 1) =
        (K * Δ ^ 2) ^ (N + 1) * (((γ + 1 : ℕ) : ℝ) ^ (N + 1)) := by
      rw [← mul_pow]; congr 1; simp only [r₂]; ring
    have hbes2 : 0 ≤ Real.besselI 0 (2 * Real.sqrt (((γ + 1 : ℕ) : ℝ) * K) * Δ) :=
      (Real.besselI_zero_left_pos _).le
    calc |(1 / 2 : ℝ) * ∑' k : ℕ, _|
        ≤ weightedPairNorm r₂ (pTil, qTil) * ((r₂ * Δ) ^ (N + 1) / (((N + 1)! : ℝ) ^ 2)) *
            Real.besselI 0 (2 * Real.sqrt (((γ + 1 : ℕ) : ℝ) * K) * Δ) := hstep
      _ ≤ (weightedPairNorm r₁ (p, q) * Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ)) *
            ((r₂ * Δ) ^ (N + 1) / (((N + 1)! : ℝ) ^ 2)) *
            Real.besselI 0 (2 * Real.sqrt (((γ + 1 : ℕ) : ℝ) * K) * Δ) := by gcongr
      _ = weightedPairNorm r₁ (p, q) *
            Real.besselI 0 (2 * Real.sqrt ((γ : ℝ) * K) * Δ) *
            Real.besselI 0 (2 * Real.sqrt (((γ + 1 : ℕ) : ℝ) * K) * Δ) *
            ((K * Δ ^ 2) ^ (N + 1) * (((γ + 1 : ℕ) : ℝ) ^ (N + 1)) / (((N + 1)! : ℝ) ^ 2)) := by
          rw [hr2_pow]; ring
  rw [hdecomp]
  exact (abs_add_le _ _).trans (by linarith [hLTE1, hLTE2])

end Papers.arxiv_2502_08470
