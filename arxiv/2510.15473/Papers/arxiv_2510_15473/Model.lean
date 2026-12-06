module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Berenbrink, Robert Elsässer, Tom
   Friedetzky, Hamed Hosseinpour, Dominik Kaaser, Peter Kling, Thomas Sauerwald, "(Almost)
   Perfect Discrete Iterative Load Balancing", arXiv:2510.15473 (v1),
   https://arxiv.org/abs/2510.15473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Discrete Iterative Load Balancing Model, Matchings, and Spectral Parameters

Formalizes Section 2 of `arXiv:2510.15473v1`:
1. Token configurations (`TokenConfig`, `IsValidConfig`), discrepancy (`discr`, `natDiscr`),
   and average load (`avgLoad`).
2. Balancing matrices of matchings (`balancingMatrix`), matrix interval products (`matrixProd`),
   and their double stochasticity (`balancingMatrix_mem_doublyStochastic`,
   `matrixProd_mem_doublyStochastic`).
3. Both the standard discrete load balancing process (`standardStep`, `standardLoad`) and the
   height-sensitive load balancing process (`hsStep`, `hsRun`).
4. `(K, ε)`-smoothing (`IsSmoothingSeq`), `(τ_g, τ_l)`-good matching sequences
   (`IsMarginallyGoodMatchingSeq`, `IsGoodMatchingSeq`), eigenvalue parameters
   (`symSpectralParam`, `matrixSpectralParam`), and the three concrete models:
   balancing circuits, random matchings (`diffusionMatrix`), and the asynchronous model.

## Main declarations

* `Papers.arxiv_2510_15473.TokenConfig`, `Papers.arxiv_2510_15473.IsValidConfig`
* `Papers.arxiv_2510_15473.balancingMatrix`, `Papers.arxiv_2510_15473.matrixProd`
* `Papers.arxiv_2510_15473.standardStep`, `Papers.arxiv_2510_15473.hsStep`
* `Papers.arxiv_2510_15473.IsSmoothingSeq`, `Papers.arxiv_2510_15473.IsGoodMatchingSeq`
* `Papers.arxiv_2510_15473.diffusionMatrix`, `Papers.arxiv_2510_15473.IsRandomMatchingModel`

## Source correspondence

* Section 2, Definition 1 (`Camera-Ready-arXiv-long.tex:692-695`), Definition 2 and
  Equations `(2.1)`–`(2.2)` (`Camera-Ready-arXiv-long.tex:703-710`), and Equations
  `(2.3)`–`(2.4)` (`Camera-Ready-arXiv-long.tex:756-768`).

## Formalization Notes

* Line 683 defines $\mathbf{M}_{u,v}^{(t)} := 1/2$ for $u \neq v$ matched, $0$ for $u \neq v$
  unmatched, and $\mathbf{M}_{u,u}^{(t)} := 1$ for $u$ unmatched, omitting $\mathbf{M}_{u,u}^{(t)}
  := 1/2$ for matched $u$ which is used throughout lines 1022, 1183, and 2379. We include
  $\mathbf{M}_{u,u}^{(t)} = 1/2$ for matched $u$.
* `IsMarginallyGoodMatchingSeq` formalizes the literal marginal mixing inequalities
  Equations `(2.1)`–`(2.2)` of Definition 2 (`Camera-Ready-arXiv-long.tex:703-710`).
  `IsGoodMatchingSeq` adds mutual roundwise independence (`iIndepFun M P`), matching
  validity, and measurability—making explicit the interval/roundwise independence relied on in
  Claim 2 (`Camera-Ready-arXiv-long.tex:1885`) and the stage restarts of Theorem 2.1
  (`Camera-Ready-arXiv-long.tex:2236-2263`), and satisfied by all three concrete models in
  Section 2.3 (`IsBalancingCircuitModel`, `IsRandomMatchingModel`, `IsAsyncModel`).
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2510_15473

section LoadVectorsAndDiscrepancy

/-- The real discrepancy of a real-valued load vector `x : V → ℝ`, defined as
`max_i x i - min_j x j` (and `0` if `V` is empty). -/
noncomputable def discr {V : Type*} [Fintype V] (x : V → ℝ) : ℝ := by
  classical
  exact if h : Nonempty V then
    univ.sup' (univ_nonempty_iff.mpr h) x - univ.inf' (univ_nonempty_iff.mpr h) x
  else 0

/-- Definitional unfolding of `discr`. -/
theorem discr_def {V : Type*} [Fintype V] (x : V → ℝ) :
    discr x = by
      classical
      exact if h : Nonempty V then
        univ.sup' (univ_nonempty_iff.mpr h) x - univ.inf' (univ_nonempty_iff.mpr h) x
      else 0 := by rfl

/-- Evaluation of `discr` on a nonempty vertex set. -/
theorem discr_eq_sup'_sub_inf' {V : Type*} [Fintype V] [Nonempty V] (x : V → ℝ) :
    discr x = univ.sup' univ_nonempty x - univ.inf' univ_nonempty x := by
  classical
  have hne : Nonempty V := ‹_›
  simp [discr_def, hne]

/-- Discrepancy of a natural-number load vector viewed in `ℝ`. -/
noncomputable def natDiscr {V : Type*} [Fintype V] (x : V → ℕ) : ℝ :=
  discr (fun v ↦ (x v : ℝ))

/-- Definitional unfolding of `natDiscr`. -/
theorem natDiscr_def {V : Type*} [Fintype V] (x : V → ℕ) :
    natDiscr x = discr (fun v ↦ (x v : ℝ)) := by rfl

/-- Discrepancy of any real load vector on a nonempty vertex set is nonnegative. -/
theorem discr_nonneg {V : Type*} [Fintype V] [Nonempty V] (x : V → ℝ) : 0 ≤ discr x := by
  rw [discr_eq_sup'_sub_inf']
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h1 : univ.inf' univ_nonempty x ≤ x v₀ := inf'_le _ (mem_univ v₀)
  have h2 : x v₀ ≤ univ.sup' univ_nonempty x := le_sup' _ (mem_univ v₀)
  linarith

/-- Natural-number discrepancy is nonnegative. -/
theorem natDiscr_nonneg {V : Type*} [Fintype V] [Nonempty V] (x : V → ℕ) : 0 ≤ natDiscr x := by
  rw [natDiscr_def]
  exact discr_nonneg _

/-- Any pair of vertices differs in load by at most `discr x`. -/
theorem abs_sub_le_discr {V : Type*} [Fintype V] [Nonempty V] (x : V → ℝ) (u v : V) :
    |x u - x v| ≤ discr x := by
  rw [discr_eq_sup'_sub_inf', abs_le]
  have hu1 : univ.inf' univ_nonempty x ≤ x u := inf'_le _ (mem_univ u)
  have hu2 : x u ≤ univ.sup' univ_nonempty x := le_sup' _ (mem_univ u)
  have hv1 : univ.inf' univ_nonempty x ≤ x v := inf'_le _ (mem_univ v)
  have hv2 : x v ≤ univ.sup' univ_nonempty x := le_sup' _ (mem_univ v)
  constructor <;> linarith

/-- Adding a constant to a load vector preserves discrepancy. -/
@[simp]
theorem discr_add_const {V : Type*} [Fintype V] [Nonempty V] (x : V → ℝ) (c : ℝ) :
    discr (fun v ↦ x v + c) = discr x := by
  rw [discr_eq_sup'_sub_inf', discr_eq_sup'_sub_inf']
  have hsup : univ.sup' univ_nonempty (fun v ↦ x v + c) = univ.sup' univ_nonempty x + c := by
    apply le_antisymm
    · refine sup'_le _ _ fun v _ ↦ ?_
      linarith [le_sup' x (mem_univ v)]
    · obtain ⟨v, _, hv⟩ := exists_mem_eq_sup' univ_nonempty x
      rw [hv]
      exact le_sup' (fun w ↦ x w + c) (mem_univ v)
  have hinf : univ.inf' univ_nonempty (fun v ↦ x v + c) = univ.inf' univ_nonempty x + c := by
    apply le_antisymm
    · obtain ⟨v, _, hv⟩ := exists_mem_eq_inf' univ_nonempty x
      rw [hv]
      exact inf'_le (fun w ↦ x w + c) (mem_univ v)
    · refine le_inf' _ _ fun v _ ↦ ?_
      linarith [inf'_le x (mem_univ v)]
  rw [hsup, hinf]
  ring

/-- The average load `(∑ v, x v) / |V|` of an integer load vector. -/
noncomputable def avgLoad {V : Type*} [Fintype V] (x : V → ℕ) : ℝ :=
  (∑ v : V, (x v : ℝ)) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `avgLoad`. -/
theorem avgLoad_def {V : Type*} [Fintype V] (x : V → ℕ) :
    avgLoad x = (∑ v : V, (x v : ℝ)) / (Fintype.card V : ℝ) := by rfl

end LoadVectorsAndDiscrepancy

section BalancingMatrices

/-- The `V × V` balancing matrix associated to a matching `M : Subgraph G`.
Matched edges `{u, v}` receive `1 / 2` at `(u, u)`, `(u, v)`, `(v, u)`, `(v, v)`,
and unmatched vertices `u` receive `1` at `(u, u)`. -/
noncomputable def balancingMatrix {V : Type*} {G : SimpleGraph V} (M : Subgraph G) :
    Matrix V V ℝ :=
  Matrix.of fun u v ↦ by
    classical
    exact if M.Adj u v then (1 / 2 : ℝ)
      else if u = v then (if u ∈ M.support then (1 / 2 : ℝ) else 1) else 0

/-- Definitional unfolding of `balancingMatrix`. -/
theorem balancingMatrix_def {V : Type*} {G : SimpleGraph V} (M : Subgraph G) :
    balancingMatrix M = Matrix.of fun u v ↦ by
      classical
      exact if M.Adj u v then (1 / 2 : ℝ)
        else if u = v then (if u ∈ M.support then (1 / 2 : ℝ) else 1) else 0 := by rfl

/-- Entrywise evaluation of `balancingMatrix`. -/
@[simp]
theorem balancingMatrix_apply {V : Type*} {G : SimpleGraph V} (M : Subgraph G)
    [DecidableRel M.Adj] [DecidablePred (· ∈ M.support)] [DecidableEq V] (u v : V) :
    balancingMatrix M u v = if M.Adj u v then (1 / 2 : ℝ)
      else if u = v then (if u ∈ M.support then (1 / 2 : ℝ) else 1) else 0 := by
  classical
  simp only [balancingMatrix_def, Matrix.of_apply]
  split_ifs <;> rfl

/-- Entry of `balancingMatrix M` along a matching edge `{u, v}` is `1 / 2`. -/
theorem balancingMatrix_of_adj {V : Type*} {G : SimpleGraph V} {M : Subgraph G} {u v : V}
    (huv : M.Adj u v) : balancingMatrix M u v = (1 / 2 : ℝ) := by
  classical
  simp [balancingMatrix_apply, huv]

/-- Diagonal entry of `balancingMatrix M` at a matched vertex `u ∈ M.support` is `1 / 2`. -/
theorem balancingMatrix_self_of_mem {V : Type*} {G : SimpleGraph V} {M : Subgraph G} {u : V}
    (hu : u ∈ M.support) : balancingMatrix M u u = (1 / 2 : ℝ) := by
  classical
  have hnotself : ¬M.Adj u u := fun h ↦ (M.adj_sub h).ne rfl
  simp [balancingMatrix_apply, hnotself, hu]

/-- Diagonal entry of `balancingMatrix M` at an unmatched vertex `u ∉ M.support` is `1`. -/
theorem balancingMatrix_self_of_not_mem {V : Type*} {G : SimpleGraph V} {M : Subgraph G} {u : V}
    (hu : u ∉ M.support) : balancingMatrix M u u = 1 := by
  classical
  have hnotself : ¬M.Adj u u := fun h ↦ (M.adj_sub h).ne rfl
  simp [balancingMatrix_apply, hnotself, hu]

/-- Off-diagonal entry of `balancingMatrix M` on a non-edge `{u, v}` is `0`. -/
theorem balancingMatrix_of_ne_of_not_adj {V : Type*} {G : SimpleGraph V} {M : Subgraph G}
    {u v : V} (hne : u ≠ v) (hadj : ¬M.Adj u v) : balancingMatrix M u v = 0 := by
  classical
  simp [balancingMatrix_apply, hne, hadj]

/-- `balancingMatrix M` is symmetric for any subgraph `M`. -/
theorem balancingMatrix_isSymm {V : Type*} {G : SimpleGraph V} (M : Subgraph G) :
    (balancingMatrix M).IsSymm := by
  classical
  ext u v
  simp only [Matrix.transpose_apply, balancingMatrix_apply]
  by_cases hadj : M.Adj v u
  · simp [hadj, hadj.symm]
  · have hadj' : ¬M.Adj u v := fun h ↦ hadj h.symm
    by_cases huv : v = u
    · subst huv; simp [hadj]
    · simp [hadj, hadj', huv, Ne.symm huv]

/-- `balancingMatrix M` is Hermitian as a real matrix. -/
theorem balancingMatrix_isHermitian {V : Type*} {G : SimpleGraph V} (M : Subgraph G) :
    (balancingMatrix M).IsHermitian :=
  balancingMatrix_isSymm M

/-- For a matching `M`, every vertex in `M.support` has a unique matching partner. -/
theorem matching_partner_exists_unique {V : Type*} {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsMatching) {u : V} (hu : u ∈ M.support) : ∃! v, M.Adj u v :=
  hM (hM.support_eq_verts ▸ hu)

/-- `balancingMatrix M` is doubly stochastic whenever `M` is a matching. -/
theorem balancingMatrix_mem_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Subgraph G} (hM : M.IsMatching) :
    balancingMatrix M ∈ doublyStochastic ℝ V := by
  classical
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
  · simp only [balancingMatrix_apply]
    split_ifs <;> norm_num
  · by_cases hu : u ∈ M.support
    · obtain ⟨w, hw, huniq⟩ := matching_partner_exists_unique hM hu
      have hwu : w ≠ u := (M.adj_sub hw).ne.symm
      have hsum : ∑ v : V, balancingMatrix M u v =
          balancingMatrix M u u + balancingMatrix M u w := by
        rw [← Finset.add_sum_erase _ _ (mem_univ u)]
        have hw_er : w ∈ univ.erase u := mem_erase.mpr ⟨hwu, mem_univ w⟩
        rw [← Finset.add_sum_erase _ _ hw_er]
        have hzero : ∑ v ∈ (univ.erase u).erase w, balancingMatrix M u v = 0 := by
          refine Finset.sum_eq_zero fun y hy ↦ ?_
          have hyw : y ≠ w := (mem_erase.mp hy).1
          have hyu : y ≠ u := (mem_erase.mp (mem_erase.mp hy).2).1
          have hnot : ¬M.Adj u y := fun h ↦ hyw (huniq y h)
          simp [balancingMatrix_apply, hnot, hyu.symm]
        rw [hzero, add_zero]
      rw [hsum]
      have hnotself : ¬M.Adj u u := fun h ↦ (M.adj_sub h).ne rfl
      simp [balancingMatrix_apply, hnotself, hu, hw]
      norm_num
    · have hzero : ∑ v : V, balancingMatrix M u v = balancingMatrix M u u := by
        refine Finset.sum_eq_single u ?_ (by simp)
        intro y _ hyu
        have hnot : ¬M.Adj u y := fun h ↦ hu ((Subgraph.mem_support M).mpr ⟨y, h⟩)
        simp [balancingMatrix_apply, hnot, hyu.symm]
      rw [hzero]
      have hnotself : ¬M.Adj u u := fun h ↦ (M.adj_sub h).ne rfl
      simp [balancingMatrix_apply, hnotself, hu]
  · have hsym : ∀ u, balancingMatrix M u v = balancingMatrix M v u := fun u ↦ by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun (balancingMatrix_isSymm M) v) u
    simp_rw [hsym]
    by_cases hv : v ∈ M.support
    · obtain ⟨w, hw, huniq⟩ := matching_partner_exists_unique hM hv
      have hwv : w ≠ v := (M.adj_sub hw).ne.symm
      have hsum : ∑ u : V, balancingMatrix M v u =
          balancingMatrix M v v + balancingMatrix M v w := by
        rw [← Finset.add_sum_erase _ _ (mem_univ v)]
        have hw_er : w ∈ univ.erase v := mem_erase.mpr ⟨hwv, mem_univ w⟩
        rw [← Finset.add_sum_erase _ _ hw_er]
        have hzero : ∑ u ∈ (univ.erase v).erase w, balancingMatrix M v u = 0 := by
          refine Finset.sum_eq_zero fun y hy ↦ ?_
          have hyw : y ≠ w := (mem_erase.mp hy).1
          have hyv : y ≠ v := (mem_erase.mp (mem_erase.mp hy).2).1
          have hnot : ¬M.Adj v y := fun h ↦ hyw (huniq y h)
          simp [balancingMatrix_apply, hnot, hyv.symm]
        rw [hzero, add_zero]
      rw [hsum]
      have hnotself : ¬M.Adj v v := fun h ↦ (M.adj_sub h).ne rfl
      simp [balancingMatrix_apply, hnotself, hv, hw]
      norm_num
    · have hzero : ∑ u : V, balancingMatrix M v u = balancingMatrix M v v := by
        refine Finset.sum_eq_single v ?_ (by simp)
        intro y _ hyv
        have hnot : ¬M.Adj v y := fun h ↦ hv ((Subgraph.mem_support M).mpr ⟨y, h⟩)
        simp [balancingMatrix_apply, hnot, hyv.symm]
      rw [hzero]
      have hnotself : ¬M.Adj v v := fun h ↦ (M.adj_sub h).ne rfl
      simp [balancingMatrix_apply, hnotself, hv]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Matrix product `∏_{k=0}^{len-1} A (start + k)` in left-to-right order. -/
noncomputable def matrixProdFrom (A : ℕ → Matrix V V ℝ) (start : ℕ) : ℕ → Matrix V V ℝ
  | 0 => 1
  | len + 1 => matrixProdFrom A start len * A (start + len)

/-- Definitional base equation for `matrixProdFrom`. -/
@[simp]
theorem matrixProdFrom_zero (A : ℕ → Matrix V V ℝ) (start : ℕ) :
    matrixProdFrom A start 0 = 1 := by rfl

/-- Step equation on the right for `matrixProdFrom`. -/
@[simp]
theorem matrixProdFrom_succ (A : ℕ → Matrix V V ℝ) (start len : ℕ) :
    matrixProdFrom A start (len + 1) = matrixProdFrom A start len * A (start + len) := by rfl

/-- Left-peeling identity for `matrixProdFrom`. -/
theorem matrixProdFrom_succ_left (A : ℕ → Matrix V V ℝ) (start len : ℕ) :
    matrixProdFrom A start (len + 1) = A start * matrixProdFrom A (start + 1) len := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [matrixProdFrom_succ, ih, matrixProdFrom_succ, Matrix.mul_assoc]
    congr 2
    ring_nf

/-- Splitting a product into two contiguous segments. -/
theorem matrixProdFrom_add (A : ℕ → Matrix V V ℝ) (start len₁ len₂ : ℕ) :
    matrixProdFrom A start (len₁ + len₂) =
      matrixProdFrom A start len₁ * matrixProdFrom A (start + len₁) len₂ := by
  induction len₂ with
  | zero => simp
  | succ len₂ ih =>
    rw [← Nat.add_assoc, matrixProdFrom_succ, ih, matrixProdFrom_succ, Matrix.mul_assoc,
      Nat.add_assoc]

/-- Interval product `A^[a, b] = ∏_{s=a}^{b} A s` (`1` if `b < a`). -/
noncomputable def matrixProd (A : ℕ → Matrix V V ℝ) (a b : ℕ) : Matrix V V ℝ :=
  if a ≤ b then matrixProdFrom A a (b - a + 1) else 1

/-- Definitional unfolding of `matrixProd`. -/
theorem matrixProd_def (A : ℕ → Matrix V V ℝ) (a b : ℕ) :
    matrixProd A a b = if a ≤ b then matrixProdFrom A a (b - a + 1) else 1 := by rfl

/-- When `b < a`, `matrixProd A a b` is the identity matrix. -/
@[simp]
theorem matrixProd_of_lt (A : ℕ → Matrix V V ℝ) {a b : ℕ} (h : b < a) :
    matrixProd A a b = 1 := by
  simp [matrixProd_def, not_le.mpr h]

/-- Single-round product `matrixProd A a a = A a`. -/
@[simp]
theorem matrixProd_self (A : ℕ → Matrix V V ℝ) (a : ℕ) :
    matrixProd A a a = A a := by
  simp [matrixProd_def]

/-- Right extension of `matrixProd`. -/
theorem matrixProd_succ_right (A : ℕ → Matrix V V ℝ) {a b : ℕ} (hab : a ≤ b + 1) :
    matrixProd A a (b + 1) = matrixProd A a b * A (b + 1) := by
  by_cases hlt : a ≤ b
  · have hsub : b + 1 - a = (b - a) + 1 := by omega
    have hsum : a + (b - a + 1) = b + 1 := by omega
    simp only [matrixProd_def, hab, hlt, ↓reduceIte, hsub, matrixProdFrom_succ, hsum]
  · have ha : a = b + 1 := by omega
    subst ha
    simp

/-- Left extension of `matrixProd`. -/
theorem matrixProd_succ_left (A : ℕ → Matrix V V ℝ) {a b : ℕ} (hab : a ≤ b) :
    matrixProd A a b = A a * matrixProd A (a + 1) b := by
  by_cases ha1 : a + 1 ≤ b
  · have hsub : b - a + 1 = (b - (a + 1) + 1) + 1 := by omega
    simp only [matrixProd_def, hab, ha1, ↓reduceIte, hsub, matrixProdFrom_succ_left]
  · have heq : a = b := by omega
    subst heq
    simp

/-- Concatenation of adjacent intervals in `matrixProd`. -/
theorem matrixProd_mul_matrixProd (A : ℕ → Matrix V V ℝ) {a m b : ℕ}
    (ham : a ≤ m + 1) (hmb : m ≤ b) :
    matrixProd A a m * matrixProd A (m + 1) b = matrixProd A a b := by
  by_cases ha : a ≤ m
  · by_cases hm1 : m + 1 ≤ b
    · have hab : a ≤ b := ha.trans (Nat.le_trans (Nat.le_succ m) hm1)
      have hlen : m - a + 1 + (b - (m + 1) + 1) = b - a + 1 := by omega
      have hidx : a + (m - a + 1) = m + 1 := by omega
      calc
        matrixProd A a m * matrixProd A (m + 1) b
            = matrixProdFrom A a (m - a + 1) *
                matrixProdFrom A (a + (m - a + 1)) (b - (m + 1) + 1) := by
              simp [matrixProd_def, ha, hm1, hidx]
        _ = matrixProdFrom A a (m - a + 1 + (b - (m + 1) + 1)) :=
              (matrixProdFrom_add A a _ _).symm
        _ = matrixProd A a b := by simp [matrixProd_def, hab, hlen]
    · have hmb_eq : m = b := by omega
      subst hmb_eq
      simp
  · have ha_eq : a = m + 1 := by omega
    subst ha_eq
    simp

/-- `matrixProdFrom` of doubly stochastic matrices is doubly stochastic. -/
theorem matrixProdFrom_mem_doublyStochastic {A : ℕ → Matrix V V ℝ}
    (hA : ∀ s, A s ∈ doublyStochastic ℝ V) (start len : ℕ) :
    matrixProdFrom A start len ∈ doublyStochastic ℝ V := by
  induction len with
  | zero => simp [(doublyStochastic ℝ V).one_mem]
  | succ len ih => exact (doublyStochastic ℝ V).mul_mem ih (hA _)

/-- `matrixProd` of doubly stochastic matrices is doubly stochastic. -/
theorem matrixProd_mem_doublyStochastic {A : ℕ → Matrix V V ℝ}
    (hA : ∀ s, A s ∈ doublyStochastic ℝ V) (a b : ℕ) :
    matrixProd A a b ∈ doublyStochastic ℝ V := by
  rw [matrixProd_def]
  split_ifs
  · exact matrixProdFrom_mem_doublyStochastic hA a _
  · exact (doublyStochastic ℝ V).one_mem

/-- Entrywise sum over a subset `D : Finset V` (`M^{[a,b]}_{u,D}`). -/
noncomputable def matrixEntrySetSum {W : Type*} (A : Matrix W W ℝ) (u : W) (D : Finset W) : ℝ :=
  ∑ v ∈ D, A u v

/-- Definitional unfolding of `matrixEntrySetSum`. -/
theorem matrixEntrySetSum_def {W : Type*} (A : Matrix W W ℝ) (u : W) (D : Finset W) :
    matrixEntrySetSum A u D = ∑ v ∈ D, A u v := by rfl

end BalancingMatrices

section DiscreteAndHeightProcesses

/-- Token configuration assigning each token `i : T` a vertex location `loc i : V` and a
1-indexed height `height i : ℕ`. -/
@[ext]
structure TokenConfig (V T : Type*) where
  /-- Current vertex occupied by each token. -/
  loc : T → V
  /-- Current 1-indexed height of each token on its vertex. -/
  height : T → ℕ

/-- Load at vertex `u` in a token configuration. -/
noncomputable def TokenConfig.load {V T : Type*} [Fintype T] (cfg : TokenConfig V T)
    (u : V) : ℕ := by
  classical
  exact (univ.filter fun i : T ↦ cfg.loc i = u).card

/-- Definitional unfolding of `TokenConfig.load`. -/
theorem TokenConfig.load_def {V T : Type*} [Fintype T] (cfg : TokenConfig V T) (u : V) :
    cfg.load u = by
      classical
      exact (univ.filter fun i : T ↦ cfg.loc i = u).card := by rfl

/-- Total number of tokens equals the sum of node loads. -/
theorem TokenConfig.sum_load {V T : Type*} [Fintype V] [Fintype T] (cfg : TokenConfig V T) :
    ∑ u : V, cfg.load u = Fintype.card T := by
  classical
  simp only [TokenConfig.load_def cfg, card_filter]
  rw [Finset.sum_comm]
  simp

/-- A token configuration is valid if heights on every vertex `u` are distinct integers in
`{1, ..., load u}`. -/
def IsValidConfig {V T : Type*} [Fintype T] (cfg : TokenConfig V T) : Prop :=
  (∀ i : T, 1 ≤ cfg.height i ∧ cfg.height i ≤ cfg.load (cfg.loc i)) ∧
  (∀ i j : T, cfg.loc i = cfg.loc j → cfg.height i = cfg.height j → i = j)

/-- Definitional unfolding of `IsValidConfig`. -/
theorem isValidConfig_def {V T : Type*} [Fintype T] (cfg : TokenConfig V T) :
    IsValidConfig cfg =
      ((∀ i : T, 1 ≤ cfg.height i ∧ cfg.height i ≤ cfg.load (cfg.loc i)) ∧
      (∀ i j : T, cfg.loc i = cfg.loc j → cfg.height i = cfg.height j → i = j)) := by rfl

/-- Standard canonical initial configuration realizing an integer load vector `x₀ : V → ℕ` on the
token type `Σ u : V, Fin (x₀ u)`. -/
def canonicalInitConfig {V : Type*} (x₀ : V → ℕ) : TokenConfig V (Σ u : V, Fin (x₀ u)) where
  loc p := p.1
  height p := p.2.1 + 1

/-- Load of `canonicalInitConfig x₀` equals `x₀`. -/
@[simp]
theorem canonicalInitConfig_load {V : Type*} [Fintype V] (x₀ : V → ℕ) (u : V) :
    (canonicalInitConfig x₀).load u = x₀ u := by
  classical
  rw [TokenConfig.load_def]
  have hcard : (univ.filter fun p : Σ v : V, Fin (x₀ v) ↦ (canonicalInitConfig x₀).loc p = u).card =
      (Finset.univ.image fun k : Fin (x₀ u) ↦ (⟨u, k⟩ : Σ v : V, Fin (x₀ v))).card := by
    congr 1
    ext ⟨v, k⟩
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [canonicalInitConfig, Finset.mem_univ, true_and, Sigma.mk.inj_iff]
    constructor
    · rintro rfl; exact ⟨k, rfl, HEq.rfl⟩
    · rintro ⟨k', rfl, _⟩; rfl
  rw [hcard, card_image_of_injective _ (fun a b h ↦ by cases h; rfl), card_univ,
    Fintype.card_fin]

/-- `canonicalInitConfig x₀` is always a valid token configuration. -/
theorem isValidConfig_canonicalInitConfig {V : Type*} [Fintype V] (x₀ : V → ℕ) :
    IsValidConfig (canonicalInitConfig x₀) := by
  refine ⟨fun ⟨u, k⟩ ↦ ?_, fun ⟨u₁, k₁⟩ ⟨u₂, k₂⟩ hloc hht ↦ ?_⟩
  · rw [canonicalInitConfig_load]
    exact ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩
  · dsimp only [canonicalInitConfig] at hloc hht
    subst hloc
    congr 1
    exact Fin.ext (Nat.succ.inj hht)

/-- One round of the standard discrete load balancing process for matching `M` and per-edge coins
`coin : Sym2 V → Bool`. For a matched pair `{u, v}` with `x u ≠ x v`, `coin s(u, v) = true`
assigns the excess token (when `x u + x v` is odd) to the heavier vertex, and `false` to the
lighter vertex. When `x u = x v`, `x u + x v` is even so outcome is `(x u, x v)`. -/
noncomputable def standardStep {V : Type*} {G : SimpleGraph V} (M : Subgraph G) (hM : M.IsMatching)
    (coin : Sym2 V → Bool) (x : V → ℕ) (u : V) : ℕ := by
  classical
  exact if hu : u ∈ M.support then
    let v := (matching_partner_exists_unique hM hu).choose
    if x v ≤ x u then
      if coin s(u, v) then (x u + x v + 1) / 2 else (x u + x v) / 2
    else
      if coin s(u, v) then (x u + x v) / 2 else (x u + x v + 1) / 2
  else x u

/-- Definitional unfolding of `standardStep`. -/
theorem standardStep_def {V : Type*} {G : SimpleGraph V} (M : Subgraph G) (hM : M.IsMatching)
    (coin : Sym2 V → Bool) (x : V → ℕ) :
    standardStep M hM coin x = fun u ↦ by
      classical
      exact if hu : u ∈ M.support then
        let v := (matching_partner_exists_unique hM hu).choose
        if x v ≤ x u then
          if coin s(u, v) then (x u + x v + 1) / 2 else (x u + x v) / 2
        else
          if coin s(u, v) then (x u + x v) / 2 else (x u + x v + 1) / 2
      else x u := by rfl

/-- Evaluation of `standardStep` on an unmatched vertex. -/
theorem standardStep_of_not_mem {V : Type*} {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsMatching) (coin : Sym2 V → Bool) (x : V → ℕ) {u : V} (hu : u ∉ M.support) :
    standardStep M hM coin x u = x u := by
  classical
  simp [standardStep_def, hu]

/-- Evaluation of `standardStep` on a matched pair `M.Adj u v`. -/
theorem standardStep_of_adj {V : Type*} {G : SimpleGraph V} {M : Subgraph G} (hM : M.IsMatching)
    (coin : Sym2 V → Bool) (x : V → ℕ) {u v : V} (huv : M.Adj u v) :
    standardStep M hM coin x u =
      if x v ≤ x u then
        if coin s(u, v) then (x u + x v + 1) / 2 else (x u + x v) / 2
      else
        if coin s(u, v) then (x u + x v) / 2 else (x u + x v + 1) / 2 := by
  classical
  have hu : u ∈ M.support := (Subgraph.mem_support M).mpr ⟨v, huv⟩
  have hv_eq : (matching_partner_exists_unique hM hu).choose = v :=
    ((matching_partner_exists_unique hM hu).choose_spec.2 v huv).symm
  simp only [standardStep_def, hu, ↓reduceDIte, hv_eq]

/-- Iterated standard discrete load vector `X^(t)` for matching sequence `M` and per-round coins
`coins : ℕ → Sym2 V → Bool`. Round `t ≥ 1` uses `M t` and `coins t`. -/
noncomputable def standardRun {V : Type*} {G : SimpleGraph V} (M : ℕ → Subgraph G)
    (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → Bool) (x₀ : V → ℕ) : ℕ → V → ℕ
  | 0 => x₀
  | t + 1 => standardStep (M (t + 1)) (hM (t + 1)) (coins (t + 1)) (standardRun M hM coins x₀ t)

@[simp]
theorem standardRun_zero {V : Type*} {G : SimpleGraph V} (M : ℕ → Subgraph G)
    (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → Bool) (x₀ : V → ℕ) :
    standardRun M hM coins x₀ 0 = x₀ := by rfl

@[simp]
theorem standardRun_succ {V : Type*} {G : SimpleGraph V} (M : ℕ → Subgraph G)
    (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → Bool) (x₀ : V → ℕ) (t : ℕ) :
    standardRun M hM coins x₀ (t + 1) =
      standardStep (M (t + 1)) (hM (t + 1)) (coins (t + 1)) (standardRun M hM coins x₀ t) := by
  rfl

/-- Height-sensitive single-round update for matching `M` and per-edge per-height coins
`coin : Sym2 V → ℕ → Bool`.
For a matched edge `M.Adj u v` with `x u ≥ x v`:
1. Moving step moves top `⌈(x u - x v)/2⌉` tokens from `u` to `v` so `u` keeps `⌊(x u + x v)/2⌋`
   tokens and `v` gets `⌈(x u + x v)/2⌉` tokens (preserving relative order).
2. Shuffling step swaps sibling pairs at heights `1 ≤ h ≤ ⌊(x u + x v)/2⌋` iff `coin s(u,v) h`,
   and when `x u + x v` is odd moves the excess token at height `(x u + x v + 1)/2` from `v` to
   `u` iff `coin s(u,v) ((x u + x v + 1)/2)`. -/
noncomputable def hsStep {V T : Type*} [Fintype T] {G : SimpleGraph V} (M : Subgraph G)
    (hM : M.IsMatching) (coin : Sym2 V → ℕ → Bool) (cfg : TokenConfig V T) :
    TokenConfig V T := by
  classical
  exact
    { loc := fun i ↦
        let u := cfg.loc i
        let h := cfg.height i
        if hu : u ∈ M.support then
          let v := (matching_partner_exists_unique hM hu).choose
          let xu := cfg.load u
          let xv := cfg.load v
          if xv ≤ xu then
            if h ≤ (xu + xv) / 2 then
              if coin s(u, v) h then v else u
            else
              let h' := h - (xu - xv) / 2
              if coin s(u, v) h' then u else v
          else
            if coin s(u, v) h then v else u
        else u
      height := fun i ↦
        let u := cfg.loc i
        let h := cfg.height i
        if hu : u ∈ M.support then
          let v := (matching_partner_exists_unique hM hu).choose
          let xu := cfg.load u
          let xv := cfg.load v
          if xv ≤ xu then
            if h ≤ (xu + xv) / 2 then h else h - (xu - xv) / 2
          else h
        else h }

/-- Post-moving-step location and height of token `i` under matching `M`. -/
noncomputable def hsMovePos {V T : Type*} [Fintype T] {G : SimpleGraph V} (M : Subgraph G)
    (hM : M.IsMatching) (cfg : TokenConfig V T) (i : T) : V × ℕ := by
  classical
  exact
    let u := cfg.loc i
    let h := cfg.height i
    if hu : u ∈ M.support then
      let v := (matching_partner_exists_unique hM hu).choose
      let xu := cfg.load u
      let xv := cfg.load v
      if xv ≤ xu then
        if h ≤ (xu + xv) / 2 then (u, h) else (v, h - (xu - xv) / 2)
      else (u, h)
    else (u, h)

/-- Post-shuffling location of a token starting from post-moving position `(w, h')` on `M`. -/
noncomputable def hsShuffleLoc {V : Type*} {G : SimpleGraph V} (M : Subgraph G) (hM : M.IsMatching)
    (coin : Sym2 V → ℕ → Bool) (w : V) (h' : ℕ) : V := by
  classical
  exact
    if hw : w ∈ M.support then
      let partner := (matching_partner_exists_unique hM hw).choose
      if coin s(w, partner) h' then partner else w
    else w

/-- Definitional unfolding of `hsMovePos`. -/
theorem hsMovePos_def {V T : Type*} [Fintype T] {G : SimpleGraph V} (M : Subgraph G)
    (hM : M.IsMatching) (cfg : TokenConfig V T) (i : T) :
    hsMovePos M hM cfg i = by
      classical
      exact
        let u := cfg.loc i
        let h := cfg.height i
        if hu : u ∈ M.support then
          let v := (matching_partner_exists_unique hM hu).choose
          let xu := cfg.load u
          let xv := cfg.load v
          if xv ≤ xu then
            if h ≤ (xu + xv) / 2 then (u, h) else (v, h - (xu - xv) / 2)
          else (u, h)
        else (u, h) := by rfl

/-- Definitional unfolding of `hsShuffleLoc`. -/
theorem hsShuffleLoc_def {V : Type*} {G : SimpleGraph V} (M : Subgraph G) (hM : M.IsMatching)
    (coin : Sym2 V → ℕ → Bool) (w : V) (h' : ℕ) :
    hsShuffleLoc M hM coin w h' = by
      classical
      exact
        if hw : w ∈ M.support then
          let partner := (matching_partner_exists_unique hM hw).choose
          if coin s(w, partner) h' then partner else w
        else w := by rfl

/-- `hsStep` equals moving followed by shuffling. -/
theorem hsStep_eq_shuffle_move {V T : Type*} [Fintype T] {G : SimpleGraph V} (M : Subgraph G)
    (hM : M.IsMatching) (coin : Sym2 V → ℕ → Bool) (cfg : TokenConfig V T) :
    hsStep M hM coin cfg =
      { loc := fun i ↦ let p := hsMovePos M hM cfg i; hsShuffleLoc M hM coin p.1 p.2
        height := fun i ↦ (hsMovePos M hM cfg i).2 } := by
  classical
  ext i
  · dsimp only
    by_cases hi : cfg.loc i ∈ M.support
    · set v := (matching_partner_exists_unique hM hi).choose
      have huv : M.Adj (cfg.loc i) v := (matching_partner_exists_unique hM hi).choose_spec.1
      have hv_supp : v ∈ M.support := (Subgraph.mem_support M).mpr ⟨cfg.loc i, huv.symm⟩
      have hpart_v : (matching_partner_exists_unique hM hv_supp).choose = cfg.loc i :=
        ((matching_partner_exists_unique hM hv_supp).choose_spec.2 (cfg.loc i) huv.symm).symm
      by_cases hxv : cfg.load v ≤ cfg.load (cfg.loc i)
      · by_cases hh : cfg.height i ≤ (cfg.load (cfg.loc i) + cfg.load v) / 2
        · have hm : hsMovePos M hM cfg i = (cfg.loc i, cfg.height i) := by
            rw [hsMovePos_def]; dsimp only; split_ifs; rfl
          rw [hm, hsShuffleLoc_def]
          dsimp only [hsStep]
          split_ifs <;> rfl
        · have hm : hsMovePos M hM cfg i =
              (v, cfg.height i - (cfg.load (cfg.loc i) - cfg.load v) / 2) := by
            rw [hsMovePos_def]; dsimp only; split_ifs; rfl
          rw [hm, hsShuffleLoc_def]
          dsimp only [hsStep]
          simp only [hv_supp, hpart_v, Sym2.eq_swap]
          split_ifs <;> rfl
      · have hm : hsMovePos M hM cfg i = (cfg.loc i, cfg.height i) := by
          rw [hsMovePos_def]; dsimp only; split_ifs; rfl
        rw [hm, hsShuffleLoc_def]
        dsimp only [hsStep]
        split_ifs <;> rfl
    · have hm : hsMovePos M hM cfg i = (cfg.loc i, cfg.height i) := by
        rw [hsMovePos_def]; dsimp only; split_ifs; rfl
      rw [hm, hsShuffleLoc_def]
      dsimp only [hsStep]
      split_ifs; rfl
  · simp only [hsStep, hsMovePos]
    split_ifs <;> rfl

/-- Evaluation of `hsMovePos` for a token at an unmatched vertex. -/
theorem hsMovePos_of_not_mem {V T : Type*} [Fintype T] {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsMatching) (cfg : TokenConfig V T) {i : T} (hu : cfg.loc i ∉ M.support) :
    hsMovePos M hM cfg i = (cfg.loc i, cfg.height i) := by
  classical
  rw [hsMovePos_def M hM cfg]
  dsimp only
  simp [hu]

/-- Evaluation of `hsMovePos` for a token at a matched vertex `M.Adj (cfg.loc i) v`. -/
theorem hsMovePos_of_adj {V T : Type*} [Fintype T] {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsMatching) (cfg : TokenConfig V T) {i : T} {v : V}
    (huv : M.Adj (cfg.loc i) v) :
    hsMovePos M hM cfg i =
      if cfg.load v ≤ cfg.load (cfg.loc i) then
        if cfg.height i ≤ (cfg.load (cfg.loc i) + cfg.load v) / 2 then (cfg.loc i, cfg.height i)
        else (v, cfg.height i - (cfg.load (cfg.loc i) - cfg.load v) / 2)
      else (cfg.loc i, cfg.height i) := by
  classical
  have hu : cfg.loc i ∈ M.support := (Subgraph.mem_support M).mpr ⟨v, huv⟩
  have hv : (matching_partner_exists_unique hM hu).choose = v :=
    ((matching_partner_exists_unique hM hu).choose_spec.2 v huv).symm
  rw [hsMovePos_def]
  dsimp only
  simp [hu, hv]

/-- Evaluation of `hsShuffleLoc` at an unmatched vertex. -/
theorem hsShuffleLoc_of_not_mem {V : Type*} {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsMatching) (coin : Sym2 V → ℕ → Bool) {w : V} (hw : w ∉ M.support) (h' : ℕ) :
    hsShuffleLoc M hM coin w h' = w := by
  classical
  rw [hsShuffleLoc_def]
  simp [hw]

/-- Evaluation of `hsShuffleLoc` on a matched edge `M.Adj w partner`. -/
theorem hsShuffleLoc_of_adj {V : Type*} {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsMatching) (coin : Sym2 V → ℕ → Bool) {w partner : V}
    (hw : M.Adj w partner) (h' : ℕ) :
    hsShuffleLoc M hM coin w h' = if coin s(w, partner) h' then partner else w := by
  classical
  have hws : w ∈ M.support := (Subgraph.mem_support M).mpr ⟨partner, hw⟩
  have hp : (matching_partner_exists_unique hM hws).choose = partner :=
    ((matching_partner_exists_unique hM hws).choose_spec.2 partner hw).symm
  rw [hsShuffleLoc_def]
  simp [hws, hp]

/-- Location of token `i` after `hsStep` equals `hsShuffleLoc` applied to `hsMovePos`. -/
theorem hsStep_loc_eq {V T : Type*} [Fintype T] {G : SimpleGraph V} (M : Subgraph G)
    (hM : M.IsMatching) (coin : Sym2 V → ℕ → Bool) (cfg : TokenConfig V T) (i : T) :
    (hsStep M hM coin cfg).loc i =
      let p := hsMovePos M hM cfg i
      hsShuffleLoc M hM coin p.1 p.2 := by
  rw [hsStep_eq_shuffle_move]

/-- Height of token `i` after `hsStep` equals `(hsMovePos M hM cfg i).2`. -/
theorem hsStep_height_eq {V T : Type*} [Fintype T] {G : SimpleGraph V} (M : Subgraph G)
    (hM : M.IsMatching) (coin : Sym2 V → ℕ → Bool) (cfg : TokenConfig V T) (i : T) :
    (hsStep M hM coin cfg).height i = (hsMovePos M hM cfg i).2 := by
  rw [hsStep_eq_shuffle_move M hM coin cfg]

/-- Iterated height-sensitive process `hsRun` starting from `cfg₀`. Round `t ≥ 1` uses matching
`M t` and coins `coins t`. -/
noncomputable def hsRun {V T : Type*} [Fintype T] {G : SimpleGraph V} (M : ℕ → Subgraph G)
    (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → ℕ → Bool) (cfg₀ : TokenConfig V T) :
    ℕ → TokenConfig V T
  | 0 => cfg₀
  | t + 1 => hsStep (M (t + 1)) (hM (t + 1)) (coins (t + 1)) (hsRun M hM coins cfg₀ t)

@[simp]
theorem hsRun_zero {V T : Type*} [Fintype T] {G : SimpleGraph V} (M : ℕ → Subgraph G)
    (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → ℕ → Bool) (cfg₀ : TokenConfig V T) :
    hsRun M hM coins cfg₀ 0 = cfg₀ := by rfl

@[simp]
theorem hsRun_succ {V T : Type*} [Fintype T] {G : SimpleGraph V} (M : ℕ → Subgraph G)
    (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → ℕ → Bool) (cfg₀ : TokenConfig V T)
    (t : ℕ) :
    hsRun M hM coins cfg₀ (t + 1) =
      hsStep (M (t + 1)) (hM (t + 1)) (coins (t + 1)) (hsRun M hM coins cfg₀ t) := by rfl

end DiscreteAndHeightProcesses

section SmoothingAndGoodMatchings

/-- Definition 1 (`Camera-Ready-arXiv-long.tex:692-695`): a sequence `(M^{(s)})_{s=1}^t` (`t ≥ 1`)
is `(K, ε)`-smoothing if for every `x₀ : V → ℝ` with `discr x₀ ≤ K`, the continuous load vector
`x₀ ᵥ* M^{[1, t]}` satisfies `discr (x₀ ᵥ* M^{[1, t]}) ≤ ε`. -/
def IsSmoothingSeq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (t : ℕ) (K ε : ℝ) : Prop :=
  1 ≤ t ∧ ∀ x₀ : V → ℝ, discr x₀ ≤ K →
    discr (x₀ ᵥ* matrixProd (fun s ↦ balancingMatrix (M s)) 1 t) ≤ ε

/-- Definitional characterization of `IsSmoothingSeq`. -/
theorem isSmoothingSeq_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (t : ℕ) (K ε : ℝ) :
    IsSmoothingSeq M t K ε ↔
      1 ≤ t ∧ ∀ x₀ : V → ℝ, discr x₀ ≤ K →
        discr (x₀ ᵥ* matrixProd (fun s ↦ balancingMatrix (M s)) 1 t) ≤ ε := by rfl

/-- Squared `ℓ₂`-distance of row `u` of `A` from the uniform vector `1 / n`. -/
noncomputable def rowDistSqUniform {V : Type*} [Fintype V] (A : Matrix V V ℝ) (u : V) : ℝ :=
  ∑ v : V, (A u v - (Fintype.card V : ℝ)⁻¹) ^ 2

/-- Squared `ℓ₂`-norm of row `u` of `A`. -/
noncomputable def rowNormSq {V : Type*} [Fintype V] (A : Matrix V V ℝ) (u : V) : ℝ :=
  ∑ v : V, (A u v) ^ 2

@[simp]
theorem rowDistSqUniform_apply {V : Type*} [Fintype V] (A : Matrix V V ℝ) (u : V) :
    rowDistSqUniform A u = ∑ v : V, (A u v - (Fintype.card V : ℝ)⁻¹) ^ 2 := by rfl

@[simp]
theorem rowNormSq_apply {V : Type*} [Fintype V] (A : Matrix V V ℝ) (u : V) :
    rowNormSq A u = ∑ v : V, (A u v) ^ 2 := by rfl

/-- Marginal `(τ_g, τ_l)`-goodness (`Definition 2`, Equations `(2.1)` and `(2.2)`,
`Camera-Ready-arXiv-long.tex:703-710`) for a stochastic matching sequence
`M : ℕ → Ω → Subgraph G`. -/
def IsMarginallyGoodMatchingSeq {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G) (τg τl : ℕ) (P : Measure Ω) : Prop :=
  (∀ t : ℕ, P.real {ω | ∀ u : V,
      rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s ω)) (t + 1) (t + τg)) u ≤
        ((Fintype.card V : ℝ) ^ 7)⁻¹} ≥ 1 - ((Fintype.card V : ℝ) ^ 3)⁻¹) ∧
  (∀ t : ℕ, ∀ u : V, P.real {ω |
      rowNormSq (matrixProd (fun s ↦ balancingMatrix (M s ω)) (t + 1) (t + τl)) u ≤
        (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹} ≥ 1 - (Real.log (Fintype.card V : ℝ) ^ 11)⁻¹)

/-- Definitional characterization of `IsMarginallyGoodMatchingSeq`. -/
theorem isMarginallyGoodMatchingSeq_iff {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G) (τg τl : ℕ)
    (P : Measure Ω) :
    IsMarginallyGoodMatchingSeq M τg τl P ↔
      (∀ t : ℕ, P.real {ω | ∀ u : V,
          rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s ω)) (t + 1) (t + τg)) u ≤
            ((Fintype.card V : ℝ) ^ 7)⁻¹} ≥ 1 - ((Fintype.card V : ℝ) ^ 3)⁻¹) ∧
      (∀ t : ℕ, ∀ u : V, P.real {ω |
          rowNormSq (matrixProd (fun s ↦ balancingMatrix (M s ω)) (t + 1) (t + τl)) u ≤
            (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹} ≥
        1 - (Real.log (Fintype.card V : ℝ) ^ 11)⁻¹) := by rfl

/-- Full `(τ_g, τ_l)`-goodness adding mutual roundwise independence (`iIndepFun M P`), matching
validity, and measurability on top of `IsMarginallyGoodMatchingSeq` (making explicit the
interval independence used in `Camera-Ready-arXiv-long.tex:1885, 2236-2263` and satisfied by
both deterministic balancing circuits and independent random matchings). -/
def IsGoodMatchingSeq {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G) (τg τl : ℕ) (P : Measure Ω)
    [MeasurableSpace (Subgraph G)] : Prop :=
  IsMarginallyGoodMatchingSeq M τg τl P ∧
  iIndepFun M P ∧
  (∀ t ω, (M t ω).IsMatching) ∧
  (∀ t, Measurable (M t))

/-- Definitional characterization of `IsGoodMatchingSeq`. -/
theorem isGoodMatchingSeq_iff {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G) (τg τl : ℕ) (P : Measure Ω)
    [MeasurableSpace (Subgraph G)] :
    IsGoodMatchingSeq M τg τl P ↔
      IsMarginallyGoodMatchingSeq M τg τl P ∧
      iIndepFun M P ∧
      (∀ t ω, (M t ω).IsMatching) ∧
      (∀ t, Measurable (M t)) := by rfl

/-- Fairness and mutual independence of the shuffling coin family
`coins : ℕ → Sym2 V → ℕ → Ω → Bool`, together with independence from the matching sequence `M`. -/
def IsFairCoinProcess {V Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] (M : ℕ → Ω → Subgraph G)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (P : Measure Ω) : Prop :=
  (∀ t e h, Measurable (coins t e h)) ∧
  (∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2) ∧
  iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P ∧
  IndepFun (fun ω t ↦ M t ω) (fun ω t e h ↦ coins t e h ω) P

/-- Definitional characterization of `IsFairCoinProcess`. -/
theorem isFairCoinProcess_iff {V Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] (M : ℕ → Ω → Subgraph G)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (P : Measure Ω) :
    IsFairCoinProcess M coins P ↔
      (∀ t e h, Measurable (coins t e h)) ∧
      (∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2) ∧
      iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P ∧
      IndepFun (fun ω t ↦ M t ω) (fun ω t e h ↦ coins t e h ω) P := by rfl

/-- Fairness and mutual independence of per-round per-edge coins
`sCoins : ℕ → Sym2 V → Ω → Bool` for the standard discrete load balancing process, together with
independence from the matching sequence `M`. -/
def IsFairStandardCoinProcess {V Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] (M : ℕ → Ω → Subgraph G)
    (sCoins : ℕ → Sym2 V → Ω → Bool) (P : Measure Ω) : Prop :=
  (∀ t e, Measurable (sCoins t e)) ∧
  (∀ t e, P.real {ω | sCoins t e ω = true} = 1 / 2) ∧
  iIndepFun (fun p : ℕ × Sym2 V ↦ sCoins p.1 p.2) P ∧
  IndepFun (fun ω t ↦ M t ω) (fun ω t e ↦ sCoins t e ω) P

/-- Definitional characterization of `IsFairStandardCoinProcess`. -/
theorem isFairStandardCoinProcess_iff {V Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] (M : ℕ → Ω → Subgraph G)
    (sCoins : ℕ → Sym2 V → Ω → Bool) (P : Measure Ω) :
    IsFairStandardCoinProcess M sCoins P ↔
      (∀ t e, Measurable (sCoins t e)) ∧
      (∀ t e, P.real {ω | sCoins t e ω = true} = 1 / 2) ∧
      iIndepFun (fun p : ℕ × Sym2 V ↦ sCoins p.1 p.2) P ∧
      IndepFun (fun ω t ↦ M t ω) (fun ω t e ↦ sCoins t e ω) P := by rfl

/-- Maximum nontrivial eigenvalue magnitude `max(|λ₂(A)|, |λ_n(A)|)` of a real symmetric
matrix `A` (with `0` when `|V| ≤ 1`). -/
noncomputable def symSpectralParam {V : Type*} [Fintype V] (A : Matrix V V ℝ) : ℝ := by
  classical
  exact if h : A.IsHermitian then
    ⨆ i : {i : Fin (Fintype.card V) // 0 < (i : ℕ)}, |h.eigenvalues₀ i|
  else 0

/-- Definitional unfolding of `symSpectralParam`. -/
theorem symSpectralParam_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    symSpectralParam A = by
      classical
      exact if h : A.IsHermitian then
        ⨆ i : {i : Fin (Fintype.card V) // 0 < (i : ℕ)}, |h.eigenvalues₀ i|
      else 0 := by rfl

/-- Spectral parameter `λ(M)` defined in Section 2.3 (line 749): `symSpectralParam M` when `M` is
symmetric, and `symSpectralParam (M * Mᵀ)` otherwise. -/
noncomputable def matrixSpectralParam {V : Type*} [Fintype V] (A : Matrix V V ℝ) : ℝ :=
  if A.IsSymm then symSpectralParam A else symSpectralParam (A * Aᵀ)

/-- Definitional unfolding of `matrixSpectralParam`. -/
theorem matrixSpectralParam_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    matrixSpectralParam A =
      if A.IsSymm then symSpectralParam A else symSpectralParam (A * Aᵀ) := by rfl

/-- Diffusion matrix `P` of graph `G` with degree parameter `Δ` (Section 2.3, line 764):
`P_{u,v} = 1/(2Δ)` for `G.Adj u v`, `P_{u,u} = 1 - deg(u)/(2Δ)`, `0` otherwise. -/
noncomputable def diffusionMatrix {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ by
    classical
    exact if G.Adj u v then (2 * (Δ : ℝ))⁻¹
      else if u = v then 1 - (G.degree u : ℝ) / (2 * (Δ : ℝ))
      else 0

/-- Definitional unfolding of `diffusionMatrix`. -/
theorem diffusionMatrix_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) :
    diffusionMatrix G Δ = Matrix.of fun u v ↦ by
      classical
      exact if G.Adj u v then (2 * (Δ : ℝ))⁻¹
        else if u = v then 1 - (G.degree u : ℝ) / (2 * (Δ : ℝ))
        else 0 := by rfl

/-- Entrywise evaluation of `diffusionMatrix`. -/
@[simp]
theorem diffusionMatrix_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ) (u v : V) :
    diffusionMatrix G Δ u v =
      if G.Adj u v then (2 * (Δ : ℝ))⁻¹
      else if u = v then 1 - (G.degree u : ℝ) / (2 * (Δ : ℝ))
      else 0 := by
  classical
  simp only [diffusionMatrix_def, Matrix.of_apply]
  split_ifs <;> rfl

/-- Random matching model conditions (Section 2.3, lines 759–772). -/
def IsRandomMatchingModel {V Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] (M : ℕ → Ω → Subgraph G) (pMin : ℝ) (P : Measure Ω) : Prop :=
  (∀ t ω, (M t ω).IsMatching) ∧
  (∀ t, Measurable (M t)) ∧
  iIndepFun M P ∧
  0 < pMin ∧
  ∀ (t : ℕ) {u v : V}, G.Adj u v → pMin ≤ P.real {ω | (M t ω).Adj u v}

/-- Definitional characterization of `IsRandomMatchingModel`. -/
theorem isRandomMatchingModel_iff {V Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] (M : ℕ → Ω → Subgraph G) (pMin : ℝ) (P : Measure Ω) :
    IsRandomMatchingModel M pMin P ↔
      (∀ t ω, (M t ω).IsMatching) ∧
      (∀ t, Measurable (M t)) ∧
      iIndepFun M P ∧
      0 < pMin ∧
      ∀ (t : ℕ) {u v : V}, G.Adj u v → pMin ≤ P.real {ω | (M t ω).Adj u v} := by rfl

/-- Balancing circuit model conditions (Section 2.3, lines 752–758): a deterministic `Δ`-periodic
sequence of matchings (`Δ ≥ 1`, `M (s + Δ) = M s` for all `s ≥ 1`). -/
def IsBalancingCircuitModel {V : Type*} {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (Δ : ℕ) : Prop :=
  0 < Δ ∧ (∀ t, (M t).IsMatching) ∧ ∀ s ≥ 1, M (s + Δ) = M s

/-- Definitional characterization of `IsBalancingCircuitModel`. -/
theorem isBalancingCircuitModel_iff {V : Type*} {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (Δ : ℕ) :
    IsBalancingCircuitModel M Δ ↔
      0 < Δ ∧ (∀ t, (M t).IsMatching) ∧ ∀ s ≥ 1, M (s + Δ) = M s := by rfl

/-- Asynchronous (single-edge) model conditions (Section 2.3, lines 773–776): in each round an
edge of `G` is chosen uniformly at random. -/
def IsAsyncModel {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {G : SimpleGraph V} [DecidableRel G.Adj] [MeasurableSpace (Subgraph G)]
    (M : ℕ → Ω → Subgraph G) (P : Measure Ω) : Prop :=
  (∀ t ω, (M t ω).IsMatching) ∧
  (∀ t, Measurable (M t)) ∧
  iIndepFun M P ∧
  (∀ t ω, (M t ω).edgeSet.ncard = 1) ∧
  ∀ (t : ℕ) {u v : V}, G.Adj u v →
    P.real {ω | (M t ω).Adj u v} = (G.edgeFinset.card : ℝ)⁻¹

/-- Definitional characterization of `IsAsyncModel`. -/
theorem isAsyncModel_iff {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {G : SimpleGraph V} [DecidableRel G.Adj] [MeasurableSpace (Subgraph G)]
    (M : ℕ → Ω → Subgraph G) (P : Measure Ω) :
    IsAsyncModel M P ↔
      (∀ t ω, (M t ω).IsMatching) ∧
      (∀ t, Measurable (M t)) ∧
      iIndepFun M P ∧
      (∀ t ω, (M t ω).edgeSet.ncard = 1) ∧
      ∀ (t : ℕ) {u v : V}, G.Adj u v →
        P.real {ω | (M t ω).Adj u v} = (G.edgeFinset.card : ℝ)⁻¹ := by rfl

end SmoothingAndGoodMatchings

section StageRestart

/-- Generic Fubini/product-measure step composition: if `past : Ω → α` and `future : Ω → β` are
independent under probability measure `P`, `A` depends on `past`, and every `a ∈ A` yields
conditional future success probability `≥ p`, then `P(A ∩ B) ≥ p * P(A)`. -/
theorem measureReal_inter_ge_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {past : Ω → α} {future : Ω → β} (hpast : Measurable past) (hfut : Measurable future)
    (hind : IndepFun past future P) {A : Set α} (hA : MeasurableSet A)
    {B : α → Set β} (hB : MeasurableSet {p : α × β | p.2 ∈ B p.1})
    {q : ℝ} (hq : ∀ a ∈ A, q ≤ P.real (future ⁻¹' B a)) :
    q * P.real (past ⁻¹' A) ≤ P.real {ω | past ω ∈ A ∧ future ω ∈ B (past ω)} := by
  classical
  have hpush : P.map (fun ω ↦ (past ω, future ω)) = (P.map past).prod (P.map future) :=
    (indepFun_iff_map_prod_eq_prod_map_map hpast.aemeasurable hfut.aemeasurable).mp hind
  have hmeas_set : MeasurableSet {p : α × β | p.1 ∈ A ∧ p.2 ∈ B p.1} :=
    (hA.preimage measurable_fst).inter hB
  have h1 : P.real {ω | past ω ∈ A ∧ future ω ∈ B (past ω)} =
      ((P.map past).prod (P.map future)).real {p : α × β | p.1 ∈ A ∧ p.2 ∈ B p.1} := by
    simp only [Measure.real_def]
    rw [← hpush, Measure.map_apply (hpast.prodMk hfut) hmeas_set]
    rfl
  rw [h1]
  have hf : IsProbabilityMeasure (P.map future) :=
    (Measure.isProbabilityMeasure_map_iff hfut.aemeasurable).mpr ‹_›
  simp only [Measure.real_def]
  rw [Measure.prod_apply hmeas_set]
  have hset_eq : ∀ a, Prod.mk a ⁻¹' {p : α × β | p.1 ∈ A ∧ p.2 ∈ B p.1} =
      if a ∈ A then B a else ∅ := fun a ↦ by
    ext b
    split_ifs with ha <;> simp [ha]
  simp_rw [hset_eq]
  have hbound : ∀ a : α, (A.indicator (fun _ ↦ ENNReal.ofReal q) a) ≤
      (P.map future) (if a ∈ A then B a else ∅) := fun a ↦ by
    by_cases ha : a ∈ A
    · rw [Set.indicator_of_mem ha]
      simp only [ha, ↓reduceIte]
      have hBm : MeasurableSet (B a) := hB.preimage (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hfut hBm]
      have hq' := hq a ha
      rw [Measure.real_def] at hq'
      exact ENNReal.ofReal_le_of_le_toReal hq'
    · simp [ha]
  have hlint : ∫⁻ a, A.indicator (fun _ ↦ ENNReal.ofReal q) a ∂(P.map past) ≤
      ∫⁻ a, (P.map future) (if a ∈ A then B a else ∅) ∂(P.map past) :=
    lintegral_mono hbound
  have hleft : ∫⁻ a, A.indicator (fun _ ↦ ENNReal.ofReal q) a ∂(P.map past) =
      ENNReal.ofReal q * (P.map past) A := by
    rw [lintegral_indicator hA, setLIntegral_const]
  rw [hleft, Measure.map_apply hpast hA] at hlint
  have hfin : (∫⁻ a, (P.map future) (if a ∈ A then B a else ∅) ∂(P.map past)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := (1 : NNReal))) ?_
    calc
      ∫⁻ a, (P.map future) (if a ∈ A then B a else ∅) ∂(P.map past)
          ≤ ∫⁻ _ : α, (1 : ENNReal) ∂(P.map past) :=
            lintegral_mono fun _ ↦
              (measure_mono (Set.subset_univ _)).trans_eq
                (@IsProbabilityMeasure.measure_univ _ _ _ hf)
      _ = 1 := by simp
  have hreal := ENNReal.toReal_mono hfin hlint
  rw [ENNReal.toReal_mul] at hreal
  by_cases hq0 : 0 ≤ q
  · rw [ENNReal.toReal_ofReal hq0] at hreal
    simpa [Measure.real_def] using hreal
  · have hq_neg : q < 0 := not_le.mp hq0
    exact (mul_nonpos_of_nonpos_of_nonneg hq_neg.le ENNReal.toReal_nonneg).trans
      ENNReal.toReal_nonneg

end StageRestart

end Papers.arxiv_2510_15473
