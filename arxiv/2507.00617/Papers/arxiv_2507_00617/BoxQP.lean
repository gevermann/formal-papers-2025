module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kružík, David Horák, "Accelerating
   MPGP-type Methods Through Preconditioning", arXiv:2507.00617,
   https://arxiv.org/abs/2507.00617v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.AugmentedLagrangian.BarrierSchurKKT
public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Box-Constrained Quadratic Programming, Gradient Splitting, and Maximal Feasible Step

Mathematical foundations for box-constrained quadratic programming (QP) and the gradient splitting
used in MPGP-type algorithms (`arXiv:2507.00617`, Sections 1 and 2):

1. **Box-constrained QP**: quadratic cost `qpCost A b x = (1 / 2) * (x ⬝ᵥ (A *ᵥ x)) - x ⬝ᵥ b`,
   gradient `qpGrad A b x = A *ᵥ x - b`, box feasible set `boxSet l u = Set.Icc l u`, exact
   second-order Taylor expansion, and variational optimality when `A.PosSemidef`.
2. **Active/free sets and gradient splitting**: `activeSet l u x`, `freeSet l u x`, free gradient
   `freeGrad`, chopped gradient `choppedGrad`, Euclidean box projection `boxProj` (bridged to
   `BoxProjection.extendedEuclideanBoxProj`), and projected gradient `projGrad = freeGrad +
   choppedGrad`, together with `freeGrad ⬝ᵥ choppedGrad = 0` and Euclidean nearest-point projection
   optimality.
3. **KKT and global optimality**: equivalence between `projGrad l u x (qpGrad A b x) = 0`,
   existence of KKT multipliers `AugmentedLagrangian.IsBoxKKT`, and global QP minimization
   `IsMinOn (qpCost A b) (boxSet l u) x` for positive semidefinite Hessians on nondegenerate boxes
   `∀ i, l i < u i`.
4. **Step-direction invariants and maximal feasible step**: active-set monotonicity along
   `-freeGrad`, free-set preservation along `-choppedGrad`, and the closed-form formula
   `maxFeasibleStep` matching `IsGreatest {α : ℝ | x - α • p ∈ boxSet l u}`.

## Main declarations

- `Papers.arxiv_2507_00617.qpCost`, `Papers.arxiv_2507_00617.qpGrad`,
  `Papers.arxiv_2507_00617.boxSet`, `Papers.arxiv_2507_00617.qpCost_sub_eq`.
- `Papers.arxiv_2507_00617.activeSet`, `Papers.arxiv_2507_00617.freeSet`,
  `Papers.arxiv_2507_00617.freeGrad`, `Papers.arxiv_2507_00617.choppedGrad`,
  `Papers.arxiv_2507_00617.boxProj`, `Papers.arxiv_2507_00617.projGrad`.
- `Papers.arxiv_2507_00617.boxProj_eq_extendedEuclideanBoxProj`,
  `Papers.arxiv_2507_00617.boxProj_isMinOn_norm_sq`,
  `Papers.arxiv_2507_00617.projGrad_eq_zero_iff_exists_isBoxKKT`,
  `Papers.arxiv_2507_00617.projGrad_eq_zero_iff_isMinOn`.
- `Papers.arxiv_2507_00617.activeSet_subset_sub_smul_freeGrad`,
  `Papers.arxiv_2507_00617.freeSet_subset_sub_smul_choppedGrad`,
  `Papers.arxiv_2507_00617.maxFeasibleStep`,
  `Papers.arxiv_2507_00617.isGreatest_maxFeasibleStep`.

## Source correspondence

- `main.tex` (`arXiv:2507.00617`, Sections 1 and 2):
  - Section 1 (`f(x) = 1/2 x^T A x - x^T b`, `Ω`): `qpCost`, `boxSet`, `qpGrad`,
    `qpCost_sub_eq`, `isMinOn_qpCost_iff_variational`.
  - Section 2: `activeSet`, `freeSet`,
    `freeGrad`, `choppedGrad`, `boxProj`, `projGrad`,
    `dotProduct_freeGrad_choppedGrad`, `projGrad_eq_zero_iff_isMinOn`,
    `activeSet_subset_sub_smul_freeGrad`, `freeSet_subset_sub_smul_choppedGrad`,
    `maxFeasibleStep`, `isGreatest_maxFeasibleStep`.
-/

@[expose] public section

namespace Papers.arxiv_2507_00617

open Matrix Set

section QPProblem

variable {ι : Type*}

/-- Box-constrained feasible region $\Omega = \{x \mid l \le x \le u\}$. -/
def boxSet (l u : ι → ℝ) : Set (ι → ℝ) :=
  Set.Icc l u

theorem boxSet_def (l u : ι → ℝ) : boxSet l u = Set.Icc l u := rfl

@[simp, grind =]
theorem mem_boxSet_iff {l u x : ι → ℝ} : x ∈ boxSet l u ↔ ∀ i, l i ≤ x i ∧ x i ≤ u i :=
  ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

/-- The box feasible set $\Omega = \{x \mid l \le x \le u\}$ is convex (`arXiv:2507.00617`,
Section 1). -/
theorem convex_boxSet (l u : ι → ℝ) : Convex ℝ (boxSet l u) :=
  convex_Icc l u

/-- The box feasible set $\Omega = \{x \mid l \le x \le u\}$ is closed (`arXiv:2507.00617`,
Section 1). -/
theorem isClosed_boxSet (l u : ι → ℝ) : IsClosed (boxSet l u) :=
  isClosed_Icc

variable [Fintype ι]

/-- Quadratic objective function $f(x) = \frac{1}{2} x^T A x - x^T b$. -/
noncomputable def qpCost (A : Matrix ι ι ℝ) (b x : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) - x ⬝ᵥ b

theorem qpCost_def (A : Matrix ι ι ℝ) (b x : ι → ℝ) :
    qpCost A b x = (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) - x ⬝ᵥ b := rfl

@[simp, grind =]
theorem qpCost_apply (A : Matrix ι ι ℝ) (b x : ι → ℝ) :
    qpCost A b x = (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) - x ⬝ᵥ b := rfl

/-- Gradient $g(x) = A x - b$ of the quadratic cost function. -/
def qpGrad (A : Matrix ι ι ℝ) (b x : ι → ℝ) : ι → ℝ :=
  A *ᵥ x - b

theorem qpGrad_def (A : Matrix ι ι ℝ) (b x : ι → ℝ) :
    qpGrad A b x = A *ᵥ x - b := rfl

@[simp, grind =]
theorem qpGrad_apply (A : Matrix ι ι ℝ) (b x : ι → ℝ) (i : ι) :
    qpGrad A b x i = (A *ᵥ x) i - b i := rfl

/-- Exact second-order expansion of `qpCost A b` when `A` is symmetric (`A.IsSymm`). -/
theorem qpCost_sub_eq {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b x y : ι → ℝ) :
    qpCost A b y - qpCost A b x =
      qpGrad A b x ⬝ᵥ (y - x) + (1 / 2 : ℝ) * ((y - x) ⬝ᵥ (A *ᵥ (y - x))) := by
  have hsym : x ⬝ᵥ (A *ᵥ (y - x)) = (y - x) ⬝ᵥ (A *ᵥ x) := by
    rw [dotProduct_comm x, dotProduct_mulVec, ← vecMul_transpose, hA.eq,
      ← dotProduct_mulVec, dotProduct_comm]
  have hsplit : y = x + (y - x) := by abel
  conv_lhs =>
    rw [hsplit]
    simp only [qpCost_apply, mulVec_add, dotProduct_add, add_dotProduct]
  rw [hsym, dotProduct_comm (y - x) (A *ᵥ x), dotProduct_comm (y - x) b]
  conv_rhs => rw [qpGrad_def, sub_dotProduct]
  ring

/-- Quadratic descent identity along `x - α • d` for a symmetric matrix `A`. -/
theorem qpCost_sub_smul {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b x d : ι → ℝ) (α : ℝ) :
    qpCost A b (x - α • d) =
      qpCost A b x - α * (qpGrad A b x ⬝ᵥ d) + (1 / 2 : ℝ) * α ^ 2 * (d ⬝ᵥ (A *ᵥ d)) := by
  have h := qpCost_sub_eq hA b x (x - α • d)
  have hdx : x - α • d - x = (-α) • d := by ext i; simp [sub_eq_add_neg]
  rw [hdx, dotProduct_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul] at h
  linarith

/-- Variational optimality characterization for a positive semidefinite quadratic cost:
`x ∈ boxSet l u` minimizes `qpCost A b` on `boxSet l u` iff `∀ y ∈ boxSet l u, 0 ≤ g(x) ⬝ᵥ (y - x)`.
-/
theorem isMinOn_qpCost_iff_variational {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (b : ι → ℝ)
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) :
    IsMinOn (qpCost A b) (boxSet l u) x ↔ ∀ y ∈ boxSet l u, 0 ≤ qpGrad A b x ⬝ᵥ (y - x) := by
  have hsymm : A.IsSymm := hA.isHermitian.isSymm
  constructor
  · intro hmin y hy
    by_contra hneg
    push Not at hneg
    let d := y - x
    have hgd : qpGrad A b x ⬝ᵥ d < 0 := hneg
    have hq_nn : 0 ≤ d ⬝ᵥ (A *ᵥ d) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg d
    have hconv : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • d ∈ boxSet l u := fun t ht ↦ by
      rw [mem_boxSet_iff]
      intro i
      have hxi := mem_boxSet_iff.mp hx i
      have hyi := mem_boxSet_iff.mp hy i
      have hcomb : (x + t • d) i = (1 - t) * x i + t * y i := by simp [d]; ring
      rw [hcomb]
      constructor <;> nlinarith [ht.1, ht.2, hxi.1, hxi.2, hyi.1, hyi.2]
    rcases eq_or_lt_of_le hq_nn with hq0 | hqpos
    · have h1 : qpCost A b x ≤ qpCost A b (x + (1 : ℝ) • d) := hmin (hconv 1 ⟨zero_le_one, le_rfl⟩)
      have heq := qpCost_sub_eq hsymm b x (x + (1 : ℝ) • d)
      have hd1 : x + (1 : ℝ) • d - x = d := by ext i; simp
      rw [hd1, ← hq0, mul_zero, add_zero] at heq
      linarith
    · let t : ℝ := min 1 ((-(qpGrad A b x ⬝ᵥ d)) / (d ⬝ᵥ (A *ᵥ d)))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hgd) hqpos)
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, min_le_left _ _⟩
      have hmin_t : qpCost A b x ≤ qpCost A b (x + t • d) := hmin (hconv t ht_mem)
      have heq := qpCost_sub_eq hsymm b x (x + t • d)
      have hdt : x + t • d - x = t • d := by ext i; simp
      rw [hdt, dotProduct_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul] at heq
      have hbound : t * (d ⬝ᵥ (A *ᵥ d)) ≤ -(qpGrad A b x ⬝ᵥ d) :=
        (le_div_iff₀ hqpos).mp (min_le_right _ _)
      have hlt : qpCost A b (x + t • d) < qpCost A b x := by
        nlinarith [ht_pos, hgd, hbound]
      linarith
  · intro hvar y hy
    have heq := qpCost_sub_eq hsymm b x y
    have hq_nn : 0 ≤ (y - x) ⬝ᵥ (A *ᵥ (y - x)) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (y - x)
    have hv := hvar y hy
    change qpCost A b x ≤ qpCost A b y
    linarith

end QPProblem

section GradientSplitting

variable {ι : Type*}

/-- Active set $\mathcal{A}(x) = \{i \mid x_i = l_i \text{ or } x_i = u_i\}$. -/
def activeSet (l u x : ι → ℝ) : Set ι :=
  {i | x i = l i ∨ x i = u i}

@[simp, grind =]
theorem mem_activeSet_iff {l u x : ι → ℝ} {i : ι} :
    i ∈ activeSet l u x ↔ x i = l i ∨ x i = u i := Iff.rfl

/-- Free set $\mathcal{F}(x) = \{i \mid l_i < x_i < u_i\}$. -/
def freeSet (l u x : ι → ℝ) : Set ι :=
  {i | l i < x i ∧ x i < u i}

@[simp, grind =]
theorem mem_freeSet_iff {l u x : ι → ℝ} {i : ι} :
    i ∈ freeSet l u x ↔ l i < x i ∧ x i < u i := Iff.rfl

/-- For `x ∈ boxSet l u`, `activeSet l u x` and `freeSet l u x` are disjoint and cover `ι`. -/
theorem activeSet_freeSet_compl {l u x : ι → ℝ} (hx : ∀ i, l i ≤ x i ∧ x i ≤ u i) :
    (freeSet l u x)ᶜ = activeSet l u x := by
  ext i
  have hi := hx i
  simp only [Set.mem_compl_iff, mem_freeSet_iff, mem_activeSet_iff]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    exact h ⟨lt_of_le_of_ne hi.1 (Ne.symm hnot.1), lt_of_le_of_ne hi.2 hnot.2⟩
  · rintro (hl | hu) ⟨hlt1, hlt2⟩ <;> linarith

/-- Disjointness of `activeSet l u x` and `freeSet l u x`. -/
theorem disjoint_activeSet_freeSet (l u x : ι → ℝ) :
    Disjoint (activeSet l u x) (freeSet l u x) := by
  rw [Set.disjoint_left]
  rintro i (hl | hu) ⟨hlt1, hlt2⟩ <;> linarith

/-- Free gradient $g^f$: equals $g_i$ on the free set $\mathcal{F}(x)$ and $0$ elsewhere. -/
noncomputable def freeGrad (l u x g : ι → ℝ) : ι → ℝ :=
  fun i ↦ if l i < x i ∧ x i < u i then g i else 0

theorem freeGrad_def (l u x g : ι → ℝ) :
    freeGrad l u x g = fun i ↦ if l i < x i ∧ x i < u i then g i else 0 := rfl

@[simp, grind =]
theorem freeGrad_apply (l u x g : ι → ℝ) (i : ι) :
    freeGrad l u x g i = if l i < x i ∧ x i < u i then g i else 0 := rfl

theorem freeGrad_eq_zero_of_mem_activeSet {l u x g : ι → ℝ} {i : ι}
    (hi : i ∈ activeSet l u x) : freeGrad l u x g i = 0 := by
  simp only [freeGrad_apply]
  split_ifs with hf
  · exact ((Set.disjoint_left.mp (disjoint_activeSet_freeSet l u x)) hi hf).elim
  · rfl

/-- Chopped gradient $g^c$: vanishes on $\mathcal{F}(x)$, equals $\min(g_i, 0)$ when
`x i = l i`, and $\max(g_i, 0)$ when `x i = u i`. -/
noncomputable def choppedGrad (l u x g : ι → ℝ) : ι → ℝ :=
  fun i ↦
    if l i < x i ∧ x i < u i then 0
    else if x i = l i then min (g i) 0
    else if x i = u i then max (g i) 0
    else 0

theorem choppedGrad_def (l u x g : ι → ℝ) :
    choppedGrad l u x g =
      fun i ↦
        if l i < x i ∧ x i < u i then 0
        else if x i = l i then min (g i) 0
        else if x i = u i then max (g i) 0
        else 0 := rfl

@[simp, grind =]
theorem choppedGrad_apply (l u x g : ι → ℝ) (i : ι) :
    choppedGrad l u x g i =
      if l i < x i ∧ x i < u i then 0
      else if x i = l i then min (g i) 0
      else if x i = u i then max (g i) 0
      else 0 := rfl

theorem choppedGrad_eq_zero_of_mem_freeSet {l u x g : ι → ℝ} {i : ι}
    (hi : i ∈ freeSet l u x) : choppedGrad l u x g i = 0 := by
  simp [choppedGrad_apply, hi.1, hi.2]

/-- Projected gradient $g^P = g^f + g^c$. -/
noncomputable def projGrad (l u x g : ι → ℝ) : ι → ℝ :=
  freeGrad l u x g + choppedGrad l u x g

theorem projGrad_def (l u x g : ι → ℝ) :
    projGrad l u x g = freeGrad l u x g + choppedGrad l u x g := rfl

@[simp, grind =]
theorem projGrad_apply (l u x g : ι → ℝ) (i : ι) :
    projGrad l u x g i = freeGrad l u x g i + choppedGrad l u x g i := rfl

/-- Coordinatewise Euclidean box projection $P_\Omega(x)_i = \min(u_i, \max(l_i, x_i))$. -/
def boxProj (l u x : ι → ℝ) : ι → ℝ :=
  fun i ↦ min (u i) (max (l i) (x i))

theorem boxProj_def (l u x : ι → ℝ) :
    boxProj l u x = fun i ↦ min (u i) (max (l i) (x i)) := rfl

@[simp, grind =]
theorem boxProj_apply (l u x : ι → ℝ) (i : ι) :
    boxProj l u x i = min (u i) (max (l i) (x i)) := rfl

/-- When `∀ i, l i ≤ u i`, `boxProj l u x` belongs to `boxSet l u`. -/
theorem boxProj_mem {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i) (x : ι → ℝ) :
    boxProj l u x ∈ boxSet l u := by
  rw [mem_boxSet_iff]
  intro i
  simp only [boxProj_apply, le_min_iff, le_max_iff, min_le_iff]
  exact ⟨⟨hlu i, Or.inl le_rfl⟩, Or.inl le_rfl⟩

/-- `boxProj l u` fixes every point of `boxSet l u`. -/
theorem boxProj_eq_self {l u x : ι → ℝ} (hx : x ∈ boxSet l u) :
    boxProj l u x = x := by
  ext i
  have hi := mem_boxSet_iff.mp hx i
  simp only [boxProj_apply, max_eq_right hi.1, min_eq_right hi.2]

/-- Bridge between `boxProj` and `BoxProjection.extendedEuclideanBoxProj` on finite-bound boxes.
-/
theorem boxProj_eq_extendedEuclideanBoxProj {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i) (x : ι → ℝ) :
    WithLp.toLp 2 (boxProj l u x) =
      BoxProjection.extendedEuclideanBoxProj (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal))
        (WithLp.toLp 2 x) := by
  ext i
  simp only [boxProj_apply, BoxProjection.extendedEuclideanBoxProj_apply,
    BoxProjection.extendedScalarBoxProj_coe_coe]
  rcases le_total (x i) (l i) with hxl | hxl
  · rw [max_eq_left hxl, min_eq_right (hlu i), min_eq_left (hxl.trans (hlu i)),
      max_eq_right hxl]
  · rcases le_total (x i) (u i) with hxu | hxu
    · rw [max_eq_right hxl, min_eq_right hxu, min_eq_left hxu, max_eq_left hxl]
    · rw [max_eq_right hxl, min_eq_left hxu, min_eq_right hxu, max_eq_left (hlu i)]

section FiniteSplit

variable [Fintype ι]

/-- Orthogonality of the free and chopped gradients: $g^f \cdot g^c = 0$. -/
theorem dotProduct_freeGrad_choppedGrad (l u x g : ι → ℝ) :
    freeGrad l u x g ⬝ᵥ choppedGrad l u x g = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hf : l i < x i ∧ x i < u i
  · simp [choppedGrad_apply, hf]
  · simp [freeGrad_apply, hf]

/-- Pythagorean decomposition $\|g^P\|_2^2 = \|g^f\|_2^2 + \|g^c\|_2^2$. -/
theorem norm_sq_projGrad (l u x g : ι → ℝ) :
    projGrad l u x g ⬝ᵥ projGrad l u x g =
      freeGrad l u x g ⬝ᵥ freeGrad l u x g + choppedGrad l u x g ⬝ᵥ choppedGrad l u x g := by
  have horth := dotProduct_freeGrad_choppedGrad l u x g
  have hcomm : choppedGrad l u x g ⬝ᵥ freeGrad l u x g = 0 := by
    rwa [dotProduct_comm]
  simp only [projGrad_def, add_dotProduct, dotProduct_add, horth, hcomm, add_zero, zero_add]

/-- Euclidean nearest-point projection property of `boxProj l u`. -/
theorem boxProj_isMinOn_norm_sq {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i) (x : ι → ℝ) :
    IsMinOn (fun y : ι → ℝ ↦ (y - x) ⬝ᵥ (y - x)) (boxSet l u) (boxProj l u x) := by
  intro y hy
  let lE : ι → EReal := fun i ↦ (l i : EReal)
  let uE : ι → EReal := fun i ↦ (u i : EReal)
  have hExt : BoxProjection.IsExtendedBox lE uE := fun i ↦
    ⟨EReal.coe_le_coe_iff.mpr (hlu i), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have hyE : WithLp.toLp 2 y ∈ BoxProjection.extendedBox lE uE := fun i ↦ by
    have hi := mem_boxSet_iff.mp hy i
    simp [lE, uE, hi.1, hi.2]
  have hvi := (BoxProjection.isVariationalInequalitySol_extendedEuclideanBoxProj
    hExt (WithLp.toLp 2 x)).2 (WithLp.toLp 2 y) hyE
  let pE := BoxProjection.extendedEuclideanBoxProj lE uE (WithLp.toLp 2 x)
  have hdecomp : WithLp.toLp 2 y - WithLp.toLp 2 x =
      (WithLp.toLp 2 y - pE) + (pE - WithLp.toLp 2 x) := by abel
  have hsq : ‖pE - WithLp.toLp 2 x‖ ^ 2 ≤ ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real]
    have h1 : 0 ≤ ‖WithLp.toLp 2 y - pE‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ inner ℝ (WithLp.toLp 2 y - pE) (pE - WithLp.toLp 2 x) := by
      rw [real_inner_comm]
      simpa only [pE] using hvi
    linarith
  have hnorm : ∀ z : ι → ℝ, ‖WithLp.toLp 2 z - WithLp.toLp 2 x‖ ^ 2 = (z - x) ⬝ᵥ (z - x) := by
    intro z
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  have hpE : pE = WithLp.toLp 2 (boxProj l u x) :=
    (boxProj_eq_extendedEuclideanBoxProj hlu x).symm
  rw [hpE, hnorm (boxProj l u x), hnorm y] at hsq
  exact hsq

end FiniteSplit

end GradientSplitting

section KKTAndOptimality

/-- Equivalence between `projGrad l u x g = 0` and existence of KKT multipliers
`AugmentedLagrangian.IsBoxKKT (fun _ ↦ g) l u x zL zU` on nondegenerate boxes `∀ i, l i < u i`.
-/
theorem projGrad_eq_zero_iff_exists_isBoxKKT {ι : Type*} [Finite ι]
    {l u : ι → ℝ} (hlu : ∀ i, l i < u i)
    {x : ι → ℝ} (hx : x ∈ boxSet l u) (g : ι → ℝ) :
    projGrad l u x g = 0 ↔
      ∃ zL zU, AugmentedLagrangian.IsBoxKKT (fun _ ↦ g) l u x zL zU := by
  classical
  have := Fintype.ofFinite ι
  have hle : ∀ i, l i ≤ u i := fun i ↦ (hlu i).le
  rw [AugmentedLagrangian.exists_isBoxKKT_iff (fun _ ↦ g) hle x]
  constructor
  · intro hpg
    refine ⟨hx, fun y hy ↦ Finset.sum_nonneg fun i _ ↦ ?_⟩
    have hi_pg := congr_fun hpg i
    simp only [projGrad_apply, freeGrad_apply, choppedGrad_apply, Pi.zero_apply] at hi_pg
    have hxi := mem_boxSet_iff.mp hx i
    have hyi := mem_boxSet_iff.mp hy i
    by_cases hf : l i < x i ∧ x i < u i
    · have hgi : g i = 0 := by simpa [hf] using hi_pg
      simp [hgi]
    · rcases eq_or_lt_of_le hxi.1 with hxl | hxl
      · have hmin : min (g i) 0 = 0 := by simpa [hf, hxl.symm] using hi_pg
        have hgn : 0 ≤ g i := min_eq_right_iff.mp hmin
        exact mul_nonneg hgn (sub_nonneg.mpr (hxl ▸ hyi.1))
      · have hxu : x i = u i := by
          by_contra hne
          exact hf ⟨hxl, lt_of_le_of_ne hxi.2 hne⟩
        have hne : u i ≠ l i := (hlu i).ne'
        have hmax : max (g i) 0 = 0 := by simpa [hf, hxu, hne] using hi_pg
        have hgn : g i ≤ 0 := max_eq_right_iff.mp hmax
        have hyn : y i - x i ≤ 0 := sub_nonpos.mpr (hxu ▸ hyi.2)
        exact mul_nonneg_of_nonpos_of_nonpos hgn hyn
  · rintro ⟨_, hvar⟩
    ext i
    have hdot : ∀ c : ℝ, g ⬝ᵥ (Function.update x i c - x) = g i * (c - x i) := fun c ↦ by
      rw [dotProduct, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hupd : ∀ c : ℝ, l i ≤ c → c ≤ u i → Function.update x i c ∈ boxSet l u :=
      fun c hc1 hc2 ↦ mem_boxSet_iff.mpr fun j ↦ by
        rcases eq_or_ne j i with hji | hji
        · subst hji; simp [hc1, hc2]
        · simp [hji, (mem_boxSet_iff.mp hx j).1, (mem_boxSet_iff.mp hx j).2]
    have hxi := mem_boxSet_iff.mp hx i
    simp only [projGrad_apply, freeGrad_apply, choppedGrad_apply, Pi.zero_apply]
    by_cases hf : l i < x i ∧ x i < u i
    · have hl_var := hdot (l i) ▸ hvar (Function.update x i (l i)) (hupd (l i) le_rfl (hle i))
      have hu_var := hdot (u i) ▸ hvar (Function.update x i (u i)) (hupd (u i) (hle i) le_rfl)
      have hgi1 : g i ≤ 0 := by nlinarith [hf.1]
      have hgi2 : 0 ≤ g i := by nlinarith [hf.2]
      have hgi : g i = 0 := le_antisymm hgi1 hgi2
      simp [hf, hgi]
    · rcases eq_or_lt_of_le hxi.1 with hxl | hxl
      · have hu_var := hdot (u i) ▸ hvar (Function.update x i (u i)) (hupd (u i) (hle i) le_rfl)
        have hgi : 0 ≤ g i := by nlinarith [hlu i, hxl]
        simp [hxl.symm, min_eq_right hgi]
      · have hxu : x i = u i := by
          by_contra hne
          exact hf ⟨hxl, lt_of_le_of_ne hxi.2 hne⟩
        have hne : u i ≠ l i := (hlu i).ne'
        have hl_var := hdot (l i) ▸ hvar (Function.update x i (l i)) (hupd (l i) le_rfl (hle i))
        have hgi : g i ≤ 0 := by nlinarith [hlu i, hxu]
        simp [hxu, hne, max_eq_right hgi]

/-- Stopping-criterion optimality theorem (`arXiv:2507.00617`, Section 2): for a symmetric
positive semidefinite Hessian `A` and nondegenerate box `∀ i, l i < u i`, `projGrad = 0` at
`x ∈ boxSet l u` is equivalent to `x` minimizing `qpCost A b` on `boxSet l u`. -/
theorem projGrad_eq_zero_iff_isMinOn {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (b : ι → ℝ)
    {l u : ι → ℝ} (hlu : ∀ i, l i < u i) {x : ι → ℝ} (hx : x ∈ boxSet l u) :
    projGrad l u x (qpGrad A b x) = 0 ↔ IsMinOn (qpCost A b) (boxSet l u) x := by
  have hle : ∀ i, l i ≤ u i := fun i ↦ (hlu i).le
  rw [projGrad_eq_zero_iff_exists_isBoxKKT hlu hx (qpGrad A b x),
    AugmentedLagrangian.exists_isBoxKKT_iff (fun _ ↦ qpGrad A b x) hle x,
    isMinOn_qpCost_iff_variational hA b hx, boxSet_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

end KKTAndOptimality

section StepDirectionsAndMaxStep

variable {ι : Type*}

/-- A step in direction `-freeGrad` cannot reduce the active set: every coordinate active at
`x` remains active at `x - α • freeGrad l u x g`. -/
theorem activeSet_subset_sub_smul_freeGrad (l u x g : ι → ℝ) (α : ℝ) :
    activeSet l u x ⊆ activeSet l u (x - α • freeGrad l u x g) := by
  intro i hi
  have h0 : freeGrad l u x g i = 0 := freeGrad_eq_zero_of_mem_activeSet hi
  rw [mem_activeSet_iff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, sub_zero]
  exact mem_activeSet_iff.mp hi

/-- A step in direction `-choppedGrad` cannot move any free coordinate out of the free set:
every coordinate free at `x` stays free at `x - α • choppedGrad l u x g`. -/
theorem freeSet_subset_sub_smul_choppedGrad (l u x g : ι → ℝ) (α : ℝ) :
    freeSet l u x ⊆ freeSet l u (x - α • choppedGrad l u x g) := by
  intro i hi
  have h0 : choppedGrad l u x g i = 0 := choppedGrad_eq_zero_of_mem_freeSet hi
  rw [mem_freeSet_iff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, sub_zero]
  exact mem_freeSet_iff.mp hi

/-- Any feasible step in direction `-choppedGrad` cannot expand the active set (`arXiv:2507.00617`,
Section 2). -/
theorem activeSet_sub_smul_choppedGrad_subset {l u x g : ι → ℝ} (hx : x ∈ boxSet l u) {α : ℝ}
    (hstep : x - α • choppedGrad l u x g ∈ boxSet l u) :
    activeSet l u (x - α • choppedGrad l u x g) ⊆ activeSet l u x := by
  rw [← activeSet_freeSet_compl (mem_boxSet_iff.mp hx),
    ← activeSet_freeSet_compl (mem_boxSet_iff.mp hstep)]
  exact Set.compl_subset_compl.mpr (freeSet_subset_sub_smul_choppedGrad l u x g α)

/-- Coordinatewise step ratio to the violated bound along `-p`: `(x i - l i) / p i` when
`0 < p i` and `(x i - u i) / p i` when `p i < 0` (`0` when `p i = 0`). -/
noncomputable def feasibleStepRatio (l u x p : ι → ℝ) (i : ι) : ℝ :=
  if 0 < p i then (x i - l i) / p i
  else if p i < 0 then (x i - u i) / p i
  else 0

private lemma feasibleStepRatio_nonneg {l u x p : ι → ℝ} (hx : x ∈ boxSet l u) (i : ι) :
    0 ≤ feasibleStepRatio l u x p i := by
  have hi := mem_boxSet_iff.mp hx i
  simp only [feasibleStepRatio]
  split_ifs with hp1 hp2
  · exact div_nonneg (sub_nonneg.mpr hi.1) hp1.le
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr hi.2) hp2.le
  · exact le_rfl

variable [Fintype ι]

/-- Closed-form maximal feasible step length along `-p`:
$\min(\{(x_i - l_i)/p_i : p_i > 0\} \cup \{(x_i - u_i)/p_i : p_i < 0\})$ (or `0` if `p = 0`). -/
noncomputable def maxFeasibleStep (l u x p : ι → ℝ) : ℝ := by
  classical
  exact if hne : (Finset.univ.filter fun i ↦ p i ≠ 0).Nonempty then
    (Finset.univ.filter fun i ↦ p i ≠ 0).inf' hne (feasibleStepRatio l u x p)
  else 0

theorem maxFeasibleStep_nonneg {l u x p : ι → ℝ} (hx : x ∈ boxSet l u) :
    0 ≤ maxFeasibleStep l u x p := by
  classical
  unfold maxFeasibleStep
  split_ifs with hne
  · exact Finset.le_inf' hne _ fun i _ ↦ feasibleStepRatio_nonneg hx i
  · exact le_rfl

theorem maxFeasibleStep_le_of_pos {l u x p : ι → ℝ} {i : ι} (hp : 0 < p i) :
    maxFeasibleStep l u x p ≤ (x i - l i) / p i := by
  classical
  have hi : i ∈ Finset.univ.filter (fun j ↦ p j ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp.ne'⟩
  have hne : (Finset.univ.filter fun j ↦ p j ≠ 0).Nonempty := ⟨i, hi⟩
  have hle := Finset.inf'_le (feasibleStepRatio l u x p) hi
  rw [maxFeasibleStep]
  split_ifs
  simpa [feasibleStepRatio, hp] using hle

theorem maxFeasibleStep_le_of_neg {l u x p : ι → ℝ} {i : ι} (hp : p i < 0) :
    maxFeasibleStep l u x p ≤ (x i - u i) / p i := by
  classical
  have hi : i ∈ Finset.univ.filter (fun j ↦ p j ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp.ne⟩
  have hne : (Finset.univ.filter fun j ↦ p j ≠ 0).Nonempty := ⟨i, hi⟩
  have hle := Finset.inf'_le (feasibleStepRatio l u x p) hi
  rw [maxFeasibleStep]
  split_ifs
  simpa [feasibleStepRatio, hp, not_lt.mpr hp.le] using hle

theorem sub_smul_mem_boxSet_iff {l u x p : ι → ℝ} (hx : x ∈ boxSet l u) (hp : p ≠ 0)
    {α : ℝ} (hα : 0 ≤ α) :
    x - α • p ∈ boxSet l u ↔ α ≤ maxFeasibleStep l u x p := by
  classical
  have hp_ex : ∃ i, p i ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hp (funext h0)
  obtain ⟨i₀, hi₀⟩ := hp_ex
  have hne : (Finset.univ.filter fun i ↦ p i ≠ 0).Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  constructor
  · intro hmem
    rw [maxFeasibleStep]
    split_ifs
    refine Finset.le_inf' hne _ fun i hi ↦ ?_
    have hpi : p i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hmi := mem_boxSet_iff.mp hmem i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hmi
    simp only [feasibleStepRatio]
    rcases lt_trichotomy (p i) 0 with hneg | h0 | hpos
    · split_ifs with hp1
      · linarith
      · rw [le_div_iff_of_neg hneg]; linarith [hmi.2]
    · exact (hpi h0).elim
    · split_ifs with hp1
      · exact (le_div_iff₀ hpos).mpr (by linarith [hmi.1])
      · exact (hp1 hpos).elim
  · intro hle
    rw [mem_boxSet_iff]
    intro i
    have hxi := mem_boxSet_iff.mp hx i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_trichotomy (p i) 0 with hneg | h0 | hpos
    · have hα_le : α ≤ (x i - u i) / p i := hle.trans (maxFeasibleStep_le_of_neg hneg)
      have hmul : (x i - u i) ≤ α * p i := (le_div_iff_of_neg hneg).mp hα_le
      have hp_nonneg : 0 ≤ -(α * p i) := by nlinarith [hα, hneg]
      constructor <;> linarith [hxi.1, hxi.2]
    · simp only [h0, mul_zero, sub_zero]
      exact hxi
    · have hα_le : α ≤ (x i - l i) / p i := hle.trans (maxFeasibleStep_le_of_pos hpos)
      have hmul : α * p i ≤ x i - l i := (le_div_iff₀ hpos).mp hα_le
      have hp_nonneg : 0 ≤ α * p i := mul_nonneg hα hpos.le
      constructor <;> linarith [hxi.1, hxi.2]

/-- Characterization of `maxFeasibleStep` as $\max \{\alpha \mid x - \alpha p \in \Omega\}$
(`arXiv:2507.00617`, Algorithms 1, 4, 6, 9 and closed-form step formula). -/
theorem isGreatest_maxFeasibleStep {l u x p : ι → ℝ} (hx : x ∈ boxSet l u) (hp : p ≠ 0) :
    IsGreatest {α : ℝ | x - α • p ∈ boxSet l u} (maxFeasibleStep l u x p) := by
  refine ⟨(sub_smul_mem_boxSet_iff hx hp (maxFeasibleStep_nonneg hx)).mpr le_rfl, ?_⟩
  intro α hmem
  rcases le_total 0 α with hα | hα
  · exact (sub_smul_mem_boxSet_iff hx hp hα).mp hmem
  · exact hα.trans (maxFeasibleStep_nonneg hx)

/-- Any step along `-choppedGrad` with step length `0 < α < maxFeasibleStep` strictly releases
every active component where `choppedGrad ≠ 0` into `freeSet`, while keeping `freeSet` inside
`freeSet` (Section 2, "A step in the direction `-g^c` may reduce the active set"). -/
theorem choppedGrad_step_releases_active {l u x g : ι → ℝ}
    (hx : x ∈ boxSet l u) {α : ℝ} (hα_pos : 0 < α)
    (hα_lt : α < maxFeasibleStep l u x (choppedGrad l u x g)) {i : ι}
    (hc : choppedGrad l u x g i ≠ 0) :
    i ∈ freeSet l u (x - α • choppedGrad l u x g) := by
  have hxi := mem_boxSet_iff.mp hx i
  have hmem : x - α • choppedGrad l u x g ∈ boxSet l u := by
    by_cases hcz : choppedGrad l u x g = 0
    · simpa [hcz] using hx
    · exact (sub_smul_mem_boxSet_iff hx hcz hα_pos.le).mpr hα_lt.le
  have hmi := mem_boxSet_iff.mp hmem i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mem_freeSet_iff] at hmi ⊢
  rcases lt_trichotomy (choppedGrad l u x g i) 0 with hneg | h0 | hpos
  · have hlt : α < (x i - u i) / choppedGrad l u x g i :=
      hα_lt.trans_le (maxFeasibleStep_le_of_neg hneg)
    have hupper : x i - α * choppedGrad l u x g i < u i := by
      have hmul := (lt_div_iff_of_neg hneg).mp hlt
      linarith
    have hlower : l i < x i - α * choppedGrad l u x g i := by
      have hpos_step : 0 < -(α * choppedGrad l u x g i) := by nlinarith [hα_pos, hneg]
      linarith [hxi.1]
    exact ⟨hlower, hupper⟩
  · exact (hc h0).elim
  · have hlt : α < (x i - l i) / choppedGrad l u x g i :=
      hα_lt.trans_le (maxFeasibleStep_le_of_pos hpos)
    have hlower : l i < x i - α * choppedGrad l u x g i := by
      have hmul := (lt_div_iff₀ hpos).mp hlt
      linarith
    have hupper : x i - α * choppedGrad l u x g i < u i := by
      have hpos_step : 0 < α * choppedGrad l u x g i := mul_pos hα_pos hpos
      linarith [hxi.2]
    exact ⟨hlower, hupper⟩

end StepDirectionsAndMaxStep

end Papers.arxiv_2507_00617
