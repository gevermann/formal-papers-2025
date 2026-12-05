module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengming Xu, Mengmeng LI, "Multilevel
   constructions of constant dimension codes based on one-factorization of complete graphs",
   arXiv:2510.27071 (v1), https://arxiv.org/abs/2510.27071v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ConstantDimCode
public import PaperLib.InformationTheory.Coding.FerrersDiagram
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases

/-!
# Rectangular Ferrers Diagrams and Ferrers Diagram Rank-Metric Codes

This module formalizes Section 1 and the foundational definitions and bounds of Section 2.1 of
Xu and Li (`arXiv:2510.27071v1`):

1. **Rank metric and MRD codes**:
   * `rankDist A B := (A - B).rank`: the rank metric $d_R(A, B) = \mathrm{rank}(A - B)$ on
     $m \times n$ matrices over a field $F$.
   * `IsRankMetricCode`, `IsLinearRankMetricCode`, `IsLinearMRDCode`: general and linear
     rank-metric codes and maximum rank-distance (MRD) codes attaining the Singleton-like
     bound $\max(m, n)(\min(m, n) - \delta + 1)$.
2. **Rectangular $m \times n$ Ferrers diagrams (Definition 2.2, Example 2.1)**:
   * `RectFerrersDiagram m n`: $m \times n$ Ferrers diagrams represented by a monotone column-height
     vector $\gamma : \text{Fin } n \to \mathbb{N}$ bounded by $m$, with `IsProper` (first row has
     $n$ dots and rightmost column has $m$ dots), `rowWidth` ($\rho_i$), `transpose`
     ($\mathcal{F}^t = [\rho_m, \dots, \rho_1]$), `IsFull`, `full`, and canonical embedding
     `toSquare : RectFerrersDiagram m n → RankMetric.FerrersDiagram (max m n)`.
   * `example2_1_diagram`, `example2_1_transpose_colHeight`: Example 2.1 ($\mathcal{F} = [1, 2, 4]$
     and $\mathcal{F}^t = [1, 1, 2, 3]$).
3. **Ferrers diagram rank-metric codes and the Etzion--Silberstein bound (Definition 2.3
   `\label{mrDef3}`, Lemma 2.4 `\label{mrlem1}`)**:
   * `RectFerrersDiagram.matrixSpace`, `IsFDRMC`, `maxFDRMCDim` ($\dim(\mathcal{F}, \delta)$),
     `RectFerrersDiagram.nuAt` ($\nu_i$), `RectFerrersDiagram.nuMin`
     ($v_{\min}(\mathcal{F}, \delta)$), `IsOptimalFDRMC`.
   * `finrank_le_nuMin`, `maxFDRMCDim_le_nuMin`: Lemma 2.4, proving
     $\dim(\mathcal{F}, \delta) \le v_{\min}(\mathcal{F}, \delta) =
     \min_{0 \le i \le \delta - 1} \nu_i$.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2510_27071

/-! ### 1. Rank Metric and Maximum Rank-Distance (MRD) Codes -/

private lemma rank_neg_matrix {F : Type*} [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) : (-M).rank = M.rank := by
  have hr : LinearMap.range (-M).mulVecLin = LinearMap.range M.mulVecLin := by
    ext v
    simp only [LinearMap.mem_range]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨-w, by simpa [Matrix.mulVec_neg] using hw⟩,
      fun ⟨w, hw⟩ ↦ ⟨-w, by simpa [Matrix.mulVec_neg] using hw⟩⟩
  change Module.finrank F (LinearMap.range (-M).mulVecLin) =
    Module.finrank F (LinearMap.range M.mulVecLin)
  rw [hr]

private lemma finrank_map_of_injective {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (f : V →ₗ[F] W) (hf : Function.Injective f) (S : Submodule F V) :
    Module.finrank F (S.map f) = Module.finrank F S := by
  let g : S →ₗ[F] S.map f :=
    { toFun := fun x ↦ ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun c x ↦ by ext; simp }
  have hbij : Function.Bijective g :=
    ⟨fun x y h ↦ Subtype.ext (hf (congrArg Subtype.val h)),
     fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  exact (LinearEquiv.ofBijective g hbij).finrank_eq.symm

/-- The rank distance $d_R(A, B) = \mathrm{rank}(A - B)$ between two $m \times n$ matrices over a
field $F$. -/
noncomputable def rankDist {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) : ℕ :=
  (A - B).rank

lemma rankDist_def {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) :
    rankDist A B = (A - B).rank := rfl

@[simp, grind =] lemma rankDist_self {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) : rankDist A A = 0 := by
  simp [rankDist]

lemma rankDist_comm {F : Type*} [Field F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) : rankDist A B = rankDist B A := by
  rw [rankDist, rankDist, ← neg_sub B A, rank_neg_matrix]

@[simp] lemma rankDist_zero_right {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) : rankDist A 0 = A.rank := by
  simp [rankDist]

@[simp] lemma rankDist_zero_left {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) : rankDist 0 A = A.rank := by
  rw [rankDist_comm, rankDist_zero_right]

/-- The Singleton-like dimension bound $\max(m, n)(\min(m, n) - \delta + 1)$ for an $m \times n$
rank-metric code with minimum rank distance $\delta$. -/
def mrdBound (m n δ : ℕ) : ℕ :=
  if δ = 0 then m * n else max m n * (min m n + 1 - δ)

@[simp] lemma mrdBound_pos {m n δ : ℕ} (hδ : 1 ≤ δ) :
    mrdBound m n δ = max m n * (min m n + 1 - δ) := by
  have hne : δ ≠ 0 := by omega
  simp [mrdBound, hne]

lemma mrdBound_of_le {m n δ : ℕ} (hmn : m ≤ n) (hδ : 1 ≤ δ) :
    mrdBound m n δ = n * (m + 1 - δ) := by
  rw [mrdBound_pos hδ, max_eq_right hmn, min_eq_left hmn]

lemma mrdBound_of_ge {m n δ : ℕ} (hnm : n ≤ m) (hδ : 1 ≤ δ) :
    mrdBound m n δ = m * (n + 1 - δ) := by
  rw [mrdBound_pos hδ, max_eq_left hnm, min_eq_right hnm]

/-- An $(m \times n, M, \delta)_q$ rank-metric code is a subset $C \subseteq F^{m \times n}$ of
cardinality $M$ such that $d_R(A, B) \ge \delta$ for all distinct $A, B \in C$. -/
def IsRankMetricCode {F : Type*} [Field F] {m n : ℕ} (M δ : ℕ)
    (C : Set (Matrix (Fin m) (Fin n) F)) : Prop :=
  C.ncard = M ∧ ∀ A ∈ C, ∀ B ∈ C, A ≠ B → δ ≤ rankDist A B

/-- An $[m \times n, k, \delta]_q$ linear rank-metric code is a $k$-dimensional $F$-linear
subspace $C \le F^{m \times n}$ such that every nonzero matrix $A \in C$ has rank at least
$\delta$. -/
def IsLinearRankMetricCode (F : Type*) [Field F] {m n : ℕ} (k δ : ℕ)
    (C : Submodule F (Matrix (Fin m) (Fin n) F)) : Prop :=
  Module.finrank F C = k ∧ ∀ A ∈ C, A ≠ 0 → δ ≤ A.rank

@[simp, grind =] lemma isLinearRankMetricCode_iff {F : Type*} [Field F] {m n k δ : ℕ}
    {C : Submodule F (Matrix (Fin m) (Fin n) F)} :
    IsLinearRankMetricCode F k δ C ↔
      Module.finrank F C = k ∧ ∀ A ∈ C, A ≠ 0 → δ ≤ A.rank := Iff.rfl

/-- An $[m \times n, \delta]_q$ linear maximum rank-distance (MRD) code is a linear rank-metric
code of dimension `mrdBound m n δ`. -/
def IsLinearMRDCode (F : Type*) [Field F] {m n : ℕ} (δ : ℕ)
    (C : Submodule F (Matrix (Fin m) (Fin n) F)) : Prop :=
  IsLinearRankMetricCode F (mrdBound m n δ) δ C

@[simp, grind =] lemma isLinearMRDCode_iff {F : Type*} [Field F] {m n δ : ℕ}
    {C : Submodule F (Matrix (Fin m) (Fin n) F)} :
    IsLinearMRDCode F δ C ↔
      Module.finrank F C = mrdBound m n δ ∧ ∀ A ∈ C, A ≠ 0 → δ ≤ A.rank := Iff.rfl

/-- Any $[m \times n, k, \delta]_q$ linear rank-metric code over a finite field $F$ is an
$(m \times n, |F|^k, \delta)_q$ rank-metric code. -/
theorem IsLinearRankMetricCode.isRankMetricCode {F : Type*} [Field F] [Fintype F]
    {m n k δ : ℕ} {C : Submodule F (Matrix (Fin m) (Fin n) F)}
    (hC : IsLinearRankMetricCode F k δ C) :
    IsRankMetricCode (Fintype.card F ^ k) δ (C : Set (Matrix (Fin m) (Fin n) F)) := by
  classical
  refine ⟨?_, fun A hA B hB hne ↦ ?_⟩
  · rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    exact (Module.card_eq_pow_finrank (K := F) (V := C)).trans (by rw [hC.1])
  · rw [rankDist_def]
    exact hC.2 (A - B) (C.sub_mem hA hB) (sub_ne_zero.mpr hne)

/-! ### 2. Rectangular $m \times n$ Ferrers Diagrams (Definition 2.2, Example 2.1) -/

private lemma card_fin_filter_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < m)).card = m := by
  refine (Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_).trans (Finset.card_range m)
  · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro a _ b _ hab; exact Fin.ext hab
  · intro r hr; exact ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hm⟩, by simpa using hr, rfl⟩

private lemma card_fin_filter_ge {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val)).card = n - m := by
  refine (Finset.card_bij (fun i _ ↦ i.val - m) ?_ ?_ ?_).trans (Finset.card_range (n - m))
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    have hlt := i.isLt
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hval : a.val - m = b.val - m := hab
    exact Fin.ext (by omega)
  · intro r hr
    have hr' := Finset.mem_range.mp hr
    exact ⟨⟨m + r, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right m r⟩,
      by dsimp; omega⟩

/-- An $m \times n$ top-right justified *Ferrers diagram* (Definition 2.2),
represented by its monotonically nondecreasing column-height vector
`colHeight : Fin n → ℕ` with `∀ j, colHeight j ≤ m`. -/
@[ext]
structure RectFerrersDiagram (m n : ℕ) where
  /-- The number of dots $\gamma_j$ in column $j$ ($0 \le j < n$). -/
  colHeight : Fin n → ℕ
  /-- Column heights are bounded by the number of rows $m$. -/
  colHeight_le : ∀ j : Fin n, colHeight j ≤ m
  /-- Column heights are nondecreasing from left to right (all dots are shifted to the right and
  the number of dots in each row is at most that in the previous row). -/
  colHeight_mono : Monotone colHeight

namespace RectFerrersDiagram

instance instDecidableEq {m n : ℕ} : DecidableEq (RectFerrersDiagram m n) :=
  fun D₁ D₂ ↦ decidable_of_iff (D₁.colHeight = D₂.colHeight)
    ⟨fun h ↦ RectFerrersDiagram.ext h, congrArg colHeight⟩

/-- Pointwise inclusion order on $m \times n$ Ferrers diagrams: $\mathcal{F}_1 \le \mathcal{F}_2$
if every column height of $\mathcal{F}_1$ is at most the corresponding column height of
$\mathcal{F}_2$. -/
instance instPartialOrder {m n : ℕ} : PartialOrder (RectFerrersDiagram m n) where
  le D₁ D₂ := ∀ j : Fin n, D₁.colHeight j ≤ D₂.colHeight j
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ j := (h₁₂ j).trans (h₂₃ j)
  le_antisymm _ _ h₁₂ h₂₁ :=
    RectFerrersDiagram.ext (funext fun j ↦ le_antisymm (h₁₂ j) (h₂₁ j))

@[simp, grind =] lemma le_iff_colHeight {m n : ℕ} {D₁ D₂ : RectFerrersDiagram m n} :
    D₁ ≤ D₂ ↔ ∀ j : Fin n, D₁.colHeight j ≤ D₂.colHeight j := Iff.rfl

/-- The active cell set $\{(i, j) \in \text{Fin } m \times \text{Fin } n \mid i < \gamma_j\}$ of an
$m \times n$ Ferrers diagram. -/
def cells {m n : ℕ} (D : RectFerrersDiagram m n) : Finset (Fin m × Fin n) :=
  Finset.univ.filter (fun p : Fin m × Fin n ↦ p.1.val < D.colHeight p.2)

@[simp, grind =] lemma mem_cells_iff {m n : ℕ} (D : RectFerrersDiagram m n)
    (i : Fin m) (j : Fin n) :
    (i, j) ∈ D.cells ↔ i.val < D.colHeight j := by
  simp [cells]

lemma colHeight_eq_card_rows {m n : ℕ} (D : RectFerrersDiagram m n) (j : Fin n) :
    D.colHeight j = (Finset.univ.filter (fun i : Fin m ↦ (i, j) ∈ D.cells)).card := by
  simp only [mem_cells_iff]
  exact (card_fin_filter_lt (D.colHeight_le j)).symm

/-- An $m \times n$ Ferrers diagram satisfies the boundary condition of Definition 2.2 if the
first row has $n$ dots ($\gamma_j \ge 1$ for all $j$) and the rightmost
column has $m$ dots ($\gamma_{n-1} = m$ whenever $n > 0$). -/
def IsProper {m n : ℕ} (D : RectFerrersDiagram m n) : Prop :=
  (∀ j : Fin n, 1 ≤ D.colHeight j) ∧ (∀ j : Fin n, j.val + 1 = n → D.colHeight j = m)

/-- An $m \times n$ Ferrers diagram is *full* if every column has height $m$ (so it has $m n$
dots). -/
def IsFull {m n : ℕ} (D : RectFerrersDiagram m n) : Prop :=
  ∀ j : Fin n, D.colHeight j = m

/-- The full $m \times n$ Ferrers diagram $[m, m, \dots, m]$. -/
def full (m n : ℕ) : RectFerrersDiagram m n where
  colHeight := fun _ ↦ m
  colHeight_le := fun _ ↦ le_rfl
  colHeight_mono := fun _ _ _ ↦ le_rfl

@[simp, grind =] lemma colHeight_full (m n : ℕ) (j : Fin n) :
    (full m n).colHeight j = m := rfl

lemma isFull_full (m n : ℕ) : (full m n).IsFull := fun _ ↦ rfl

/-- The number of dots $\rho_i$ in row $i \in \text{Fin } m$ of $\mathcal{F}$. -/
def rowWidth {m n : ℕ} (D : RectFerrersDiagram m n) (i : Fin m) : ℕ :=
  (Finset.univ.filter (fun j : Fin n ↦ i.val < D.colHeight j)).card

lemma rowWidth_le {m n : ℕ} (D : RectFerrersDiagram m n) (i : Fin m) :
    D.rowWidth i ≤ n := by
  unfold rowWidth
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

lemma rowWidth_antitone {m n : ℕ} (D : RectFerrersDiagram m n) :
    Antitone D.rowWidth := by
  intro i₁ i₂ hi
  unfold rowWidth
  exact Finset.card_le_card fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hi (Finset.mem_filter.mp hj).2⟩

/-- The transposed Ferrers diagram $\mathcal{F}^t = [\rho_m, \rho_{m-1}, \dots, \rho_1]$ of size
$n \times m$. -/
def transpose {m n : ℕ} (D : RectFerrersDiagram m n) : RectFerrersDiagram n m where
  colHeight := fun i : Fin m ↦ D.rowWidth i.rev
  colHeight_le := fun i ↦ D.rowWidth_le i.rev
  colHeight_mono := fun _ _ hi ↦ D.rowWidth_antitone (Fin.rev_le_rev.mpr hi)

@[simp, grind =] lemma colHeight_transpose {m n : ℕ} (D : RectFerrersDiagram m n) (i : Fin m) :
    D.transpose.colHeight i = D.rowWidth i.rev := rfl

/-- A cell $(i, j) \in \text{Fin } n \times \text{Fin } m$ belongs to $\mathcal{F}^t$ if and only
if $(j.\text{rev}, i.\text{rev})$ belongs to $\mathcal{F}$. -/
theorem mem_cells_transpose_iff {m n : ℕ} (D : RectFerrersDiagram m n) (i : Fin n) (j : Fin m) :
    (i, j) ∈ D.transpose.cells ↔ (j.rev, i.rev) ∈ D.cells := by
  rw [mem_cells_iff, mem_cells_iff, colHeight_transpose, rowWidth]
  let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ j.rev.val < D.colHeight k)
  have hS_le : S.card ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
  have hS_closed : ∀ k₁ k₂ : Fin n, k₁ ∈ S → k₁ ≤ k₂ → k₂ ∈ S := fun k₁ k₂ hk₁ hle ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le (Finset.mem_filter.mp hk₁).2 (D.colHeight_mono hle)⟩
  have hS_eq : S = Finset.univ.filter (fun k : Fin n ↦ n - S.card ≤ k.val) := by
    refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hlt
      have hsub : Finset.univ.filter (fun a : Fin n ↦ k.val ≤ a.val) ⊆ S := fun a ha ↦
        hS_closed k a hk (Fin.le_def.mpr (Finset.mem_filter.mp ha).2)
      have hcard := Finset.card_le_card hsub
      rw [card_fin_filter_ge k.isLt.le] at hcard
      omega
    · have hcard_ge := card_fin_filter_ge (Nat.sub_le n S.card)
      rw [Nat.sub_sub_self hS_le] at hcard_ge
      exact hcard_ge.le
  change i.val < S.card ↔ _
  have hi_mem : i.rev ∈ S ↔ j.rev.val < D.colHeight i.rev := by simp [S]
  rw [← hi_mem]
  conv_rhs => rw [hS_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]
  have hi_lt := i.isLt
  omega

@[simp] theorem transpose_transpose {m n : ℕ} (D : RectFerrersDiagram m n) :
    D.transpose.transpose = D := by
  ext j
  rw [colHeight_eq_card_rows D.transpose.transpose j, colHeight_eq_card_rows D j]
  congr 1; ext i
  rw [ Finset.mem_filter, Finset.mem_filter, mem_cells_transpose_iff, mem_cells_transpose_iff,
    Fin.rev_rev, Fin.rev_rev]

/-- Column heights of the square extension of `D` to size `(max m n) × (max m n)`. -/
def toSquareColHeight {m n : ℕ} (D : RectFerrersDiagram m n) (k : Fin (max m n)) : ℕ :=
  if h : max m n - n ≤ k.val then
    D.colHeight ⟨k.val - (max m n - n), by have := k.isLt; have := le_max_right m n; omega⟩
  else 0

lemma toSquareColHeight_le {m n : ℕ} (D : RectFerrersDiagram m n)
    (k : Fin (max m n)) : toSquareColHeight D k ≤ max m n := by
  unfold toSquareColHeight
  split_ifs with h
  · exact (D.colHeight_le _).trans (le_max_left m n)
  · exact Nat.zero_le _

lemma toSquareColHeight_mono {m n : ℕ} (D : RectFerrersDiagram m n) :
    Monotone (toSquareColHeight D) := by
  intro k₁ k₂ hk
  unfold toSquareColHeight
  have hk_val : k₁.val ≤ k₂.val := Fin.le_def.mp hk
  split_ifs with h₁ h₂ h₂
  · exact D.colHeight_mono (Fin.le_def.mpr (by dsimp; omega))
  · exfalso; exact h₂ (h₁.trans hk_val)
  · exact Nat.zero_le _
  · exact le_rfl

/-- Canonical embedding of an $m \times n$ rectangular Ferrers diagram into the square
`RankMetric.FerrersDiagram (max m n)` carrier by placing $\mathcal{F}$ in the top-right $m \times n$
corner (padding on the left with $\max(m, n) - n$ empty columns). -/
def toSquare {m n : ℕ} (D : RectFerrersDiagram m n) :
    RankMetric.FerrersDiagram (max m n) :=
  RankMetric.FerrersDiagram.ofColHeight (toSquareColHeight D) (toSquareColHeight_mono D)

@[simp] lemma colHeight_toSquare_of_lt {m n : ℕ} (D : RectFerrersDiagram m n)
    (k : Fin (max m n)) (hk : k.val < max m n - n) :
    D.toSquare.colHeight k = 0 := by
  rw [toSquare, RankMetric.FerrersDiagram.colHeight_ofColHeight _ _ (toSquareColHeight_le D)]
  have hnot : ¬ max m n - n ≤ k.val := not_le.mpr hk
  simp [toSquareColHeight, hnot]

@[simp] lemma colHeight_toSquare_add {m n : ℕ} (D : RectFerrersDiagram m n) (j : Fin n) :
    D.toSquare.colHeight ⟨max m n - n + j.val, by have := le_max_right m n; omega⟩ =
      D.colHeight j := by
  rw [toSquare, RankMetric.FerrersDiagram.colHeight_ofColHeight _ _ (toSquareColHeight_le D)]
  have hle : max m n - n ≤ max m n - n + j.val := Nat.le_add_right _ _
  simp [toSquareColHeight, hle]

/-- Example 2.1: the $4 \times 3$ Ferrers diagram $\mathcal{F} = [1, 2, 4]$. -/
def example2_1_diagram : RectFerrersDiagram 4 3 where
  colHeight := ![1, 2, 4]
  colHeight_le := fun j ↦ by fin_cases j <;> decide
  colHeight_mono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide

/-- Example 2.1: the transposed $3 \times 4$ Ferrers diagram $\mathcal{F}^t = [1, 1, 2, 3]$. -/
theorem example2_1_transpose_colHeight :
    example2_1_diagram.transpose.colHeight = ![1, 1, 2, 3] := by
  ext i; fin_cases i <;> rfl

/-! ### 3. Ferrers Diagram Rank-Metric Codes and Lemma 2.4 -/

/-- The $R$-submodule of $m \times n$ matrices supported on the cells of $\mathcal{F}$ (all entries
outside $\mathcal{F}$ vanish). -/
def matrixSpace (R : Type*) [Semiring R] {m n : ℕ} (D : RectFerrersDiagram m n) :
    Submodule R (Matrix (Fin m) (Fin n) R) where
  carrier := {A | ∀ i : Fin m, ∀ j : Fin n, D.colHeight j ≤ i.val → A i j = 0}
  add_mem' := fun hA hB i j hij ↦ by simp [hA i j hij, hB i j hij]
  zero_mem' := fun _ _ _ ↦ rfl
  smul_mem' := fun c _ hA i j hij ↦ by simp [hA i j hij]

@[simp, grind =] lemma mem_matrixSpace_iff {R : Type*} [Semiring R] {m n : ℕ}
    (D : RectFerrersDiagram m n) (A : Matrix (Fin m) (Fin n) R) :
    A ∈ D.matrixSpace R ↔ ∀ i : Fin m, ∀ j : Fin n, D.colHeight j ≤ i.val → A i j = 0 :=
  Iff.rfl

lemma matrixSpace_mono {R : Type*} [Semiring R] {m n : ℕ} {D₁ D₂ : RectFerrersDiagram m n}
    (h : D₁ ≤ D₂) : D₁.matrixSpace R ≤ D₂.matrixSpace R :=
  fun _ hA i j hij ↦ hA i j ((h j).trans hij)

@[simp] lemma matrixSpace_full (R : Type*) [Semiring R] (m n : ℕ) :
    (full m n).matrixSpace R = ⊤ := by
  ext A
  simp only [mem_matrixSpace_iff, colHeight_full, Submodule.mem_top, iff_true]
  intro i _ hi
  omega

/-- The deletion count $\nu_i(\mathcal{F}, \delta)$ of Lemma 2.4: the number of
dots remaining in $\mathcal{F}$ after removing the first $i$ rows and the rightmost
$\delta - 1 - i$ columns (for $0 \le i \le \delta - 1$). -/
def nuAt {m n : ℕ} (D : RectFerrersDiagram m n) (δ i : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - (δ - 1 - i)), (D.colHeight j - i)

lemma nuAt_def {m n : ℕ} (D : RectFerrersDiagram m n) (δ i : ℕ) :
    D.nuAt δ i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - (δ - 1 - i)), (D.colHeight j - i) :=
  rfl

/-- At $i = 0$ (removing $0$ rows and the rightmost $\delta - 1$ columns),
$\nu_0(\mathcal{F}, \delta) = \sum_{j < n - (\delta - 1)} \gamma_j$. -/
lemma nuAt_zero {m n : ℕ} (D : RectFerrersDiagram m n) (δ : ℕ) :
    D.nuAt δ 0 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - (δ - 1)), D.colHeight j := by
  simp [nuAt_def]

/-- The Etzion--Silberstein upper bound $v_{\min}(\mathcal{F}, \delta) =
\min\{\nu_i \mid 0 \le i \le \delta - 1\}$ of Lemma 2.4. -/
def nuMin {m n : ℕ} (D : RectFerrersDiagram m n) (δ : ℕ) : ℕ :=
  if h : 0 < δ then
    (Finset.range δ).inf' (Finset.nonempty_range_iff.mpr h.ne') (D.nuAt δ)
  else
    ∑ j : Fin n, D.colHeight j

lemma nuMin_pos_def {m n : ℕ} (D : RectFerrersDiagram m n) {δ : ℕ} (hδ : 0 < δ) :
    D.nuMin δ = (Finset.range δ).inf' (Finset.nonempty_range_iff.mpr hδ.ne') (D.nuAt δ) := by
  simp [nuMin, hδ]

lemma nuMin_le_nuAt {m n : ℕ} (D : RectFerrersDiagram m n) {δ i : ℕ} (hi : i < δ) :
    D.nuMin δ ≤ D.nuAt δ i := by
  rw [nuMin_pos_def D (lt_of_le_of_lt (Nat.zero_le i) hi)]
  exact Finset.inf'_le (D.nuAt δ) (Finset.mem_range.mpr hi)

lemma le_nuMin_iff {m n : ℕ} (D : RectFerrersDiagram m n) {δ k : ℕ} (hδ : 0 < δ) :
    k ≤ D.nuMin δ ↔ ∀ i < δ, k ≤ D.nuAt δ i := by
  rw [nuMin_pos_def D hδ, Finset.le_inf'_iff]
  simp only [Finset.mem_range]

/-- Bridge between `RectFerrersDiagram.nuAt` and `RankMetric.FerrersDiagram.nuAt` under `toSquare`:
removing the first $i$ rows and last $\delta - 1 - i$ columns of `D` equals `D.toSquare.nuAt δ`
at $j = \delta - 1 - i$. -/
theorem toSquare_nuAt {m n : ℕ} (D : RectFerrersDiagram m n) {δ i : ℕ} (hi : i < δ) :
    D.toSquare.nuAt δ (δ - 1 - i) = D.nuAt δ i := by
  rw [RankMetric.FerrersDiagram.nuAt_def, nuAt_def]
  have hsub :
      Finset.univ.filter (fun k : Fin (max m n) ↦
        max m n - n ≤ k.val ∧ k.val < max m n - (δ - 1 - i)) ⊆
      Finset.univ.filter (fun k : Fin (max m n) ↦ k.val < max m n - (δ - 1 - i)) :=
    fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.2⟩
  have hsplit :
      ∑ k ∈ Finset.univ.filter (fun k : Fin (max m n) ↦ k.val < max m n - (δ - 1 - i)),
        (D.toSquare.colHeight k + (δ - 1 - i) + 1 - δ) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (max m n) ↦
          max m n - n ≤ k.val ∧ k.val < max m n - (δ - 1 - i)),
        (D.toSquare.colHeight k - i) := by
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun k _ ↦ by omega
    · intro k hk hnot
      have hk' := (Finset.mem_filter.mp hk).2
      have hnot' : ¬ (max m n - n ≤ k.val ∧ k.val < max m n - (δ - 1 - i)) := by simpa using hnot
      rw [colHeight_toSquare_of_lt D k (by omega)]; omega
  rw [hsplit]
  have hle : n ≤ max m n := le_max_right m n
  refine Finset.sum_bij
    (fun k hk ↦ (⟨k.val - (max m n - n),
      by have := (Finset.mem_filter.mp hk).2.1; have := k.isLt; omega⟩ : Fin n))
    (fun k hk ↦ by
      rcases Finset.mem_filter.mp hk with ⟨_, h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
    (fun a ha b hb hab ↦ by
      have ha1 := (Finset.mem_filter.mp ha).2.1; have hb1 := (Finset.mem_filter.mp hb).2.1
      have hval : a.val - (max m n - n) = b.val - (max m n - n) := congrArg Fin.val hab
      exact Fin.ext (by omega))
    (fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      refine ⟨⟨max m n - n + j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; omega, by dsimp; omega⟩⟩,
        Fin.ext (by dsimp; omega)⟩)
    (fun k hk ↦ by
      have hk1 := (Finset.mem_filter.mp hk).2.1
      set j : Fin n := ⟨k.val - (max m n - n), by omega⟩
      have hkj : k = ⟨max m n - n + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hkj, colHeight_toSquare_add])

/-- Bridge between `RectFerrersDiagram.nuMin` and `RankMetric.FerrersDiagram.nuMin` under
`toSquare`. -/
@[simp] theorem toSquare_nuMin {m n : ℕ} (D : RectFerrersDiagram m n) {δ : ℕ} (hδ : 1 ≤ δ) :
    D.toSquare.nuMin δ = D.nuMin δ := by
  refine le_antisymm ((le_nuMin_iff D hδ).mpr fun i hi ↦ ?_)
    ((RankMetric.FerrersDiagram.le_nuMin_iff D.toSquare hδ).mpr fun j hj ↦ ?_)
  · rw [← toSquare_nuAt D hi]
    exact RankMetric.FerrersDiagram.nuMin_le_nuAt D.toSquare (by omega)
  · have hi : δ - 1 - j < δ := by omega
    have heq := toSquare_nuAt D hi
    rw [show δ - 1 - (δ - 1 - j) = j by omega] at heq
    exact heq ▸ nuMin_le_nuAt D hi

private lemma nuAt_eq_card_cells_filter {m n : ℕ} (D : RectFerrersDiagram m n) (δ i : ℕ) :
    D.nuAt δ i =
      (D.cells.filter (fun p : Fin m × Fin n ↦ i ≤ p.1.val ∧ p.2.val < n - (δ - 1 - i))).card := by
  let S := D.cells.filter (fun p : Fin m × Fin n ↦ i ≤ p.1.val ∧ p.2.val < n - (δ - 1 - i))
  rw [nuAt_def]
  have hpart : S = (Finset.univ.filter (fun j : Fin n ↦ j.val < n - (δ - 1 - i))).biUnion
      (fun j ↦ S.filter (fun p ↦ p.2 = j)) := by
    ext ⟨r, c⟩; simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨c, h3, ⟨h1, h2, h3⟩, rfl⟩,
      fun ⟨_, _, ⟨h1, h2, h3⟩, rfl⟩ ↦ ⟨h1, h2, h3⟩⟩
  change _ = S.card; rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := (Finset.mem_filter.mp hj).2
    rw [← Nat.card_Ico i (D.colHeight j)]
    refine (Finset.card_bij (fun p _ ↦ p.1.val) ?_ ?_ ?_).symm
    · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hS, rfl⟩
      rcases Finset.mem_filter.mp hS with ⟨hcell, hi', _⟩
      exact Finset.mem_Ico.mpr ⟨hi', (mem_cells_iff _ _ _).mp hcell⟩
    · intro a ha b hb hab
      exact Prod.ext (Fin.ext hab)
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    · intro r hr; rcases Finset.mem_Ico.mp hr with ⟨hr1, hr2⟩
      exact ⟨(⟨r, lt_of_lt_of_le hr2 (D.colHeight_le j)⟩, j),
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(mem_cells_iff _ _ _).mpr hr2, hr1, hj'⟩, rfl⟩, rfl⟩
  · intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    exact fun _ hp₁ hp₂ ↦ hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

/-- Transposition duality for deletion counts:
$\nu_i(\mathcal{F}^t, \delta) = \nu_{\delta - 1 - i}(\mathcal{F}, \delta)$ for
$0 \le i < \delta$. -/
theorem nuAt_transpose {m n : ℕ} (D : RectFerrersDiagram m n) {δ i : ℕ} (hi : i < δ) :
    D.transpose.nuAt δ i = D.nuAt δ (δ - 1 - i) := by
  rw [nuAt_eq_card_cells_filter, nuAt_eq_card_cells_filter,
    show δ - 1 - (δ - 1 - i) = i by omega]
  refine Finset.card_bij (fun p _ ↦ (p.2.rev, p.1.rev)) ?_ ?_ ?_
  · intro ⟨r, c⟩ hp; rcases Finset.mem_filter.mp hp with ⟨hcell, hr, hc⟩
    dsimp only at hr hc; have := r.isLt; have := c.isLt
    exact Finset.mem_filter.mpr ⟨(mem_cells_transpose_iff D r c).mp hcell,
      by dsimp [Fin.val_rev]; omega, by dsimp [Fin.val_rev]; omega⟩
  · intro a _ b _ hab; simp only [Prod.mk.injEq, Fin.rev_inj] at hab; exact Prod.ext hab.2 hab.1
  · intro ⟨r, c⟩ hq; rcases Finset.mem_filter.mp hq with ⟨hcell, hr, hc⟩
    dsimp only at hr hc; have := r.isLt; have := c.isLt
    refine ⟨(c.rev, r.rev), Finset.mem_filter.mpr ⟨?_,
      by dsimp [Fin.val_rev]; omega, by dsimp [Fin.val_rev]; omega⟩, by simp⟩
    rw [mem_cells_transpose_iff, Fin.rev_rev, Fin.rev_rev]; exact hcell

/-- Transposition invariance of $v_{\min}(\mathcal{F}, \delta)$:
$v_{\min}(\mathcal{F}^t, \delta) = v_{\min}(\mathcal{F}, \delta)$ for $\delta \ge 1$. -/
@[simp] theorem nuMin_transpose {m n : ℕ} (D : RectFerrersDiagram m n) {δ : ℕ} (hδ : 1 ≤ δ) :
    D.transpose.nuMin δ = D.nuMin δ := by
  refine le_antisymm ((le_nuMin_iff D hδ).mpr fun i hi ↦ ?_)
    ((le_nuMin_iff D.transpose hδ).mpr fun i hi ↦ ?_)
  · have hi' : δ - 1 - i < δ := by omega
    calc D.transpose.nuMin δ ≤ D.transpose.nuAt δ (δ - 1 - i) := nuMin_le_nuAt D.transpose hi'
      _ = D.nuAt δ i := by rw [nuAt_transpose D hi', show δ - 1 - (δ - 1 - i) = i by omega]
  · rw [nuAt_transpose D hi]; exact nuMin_le_nuAt D (by omega)

end RectFerrersDiagram

/-- Zero-padding embedding of $m \times n$ matrices into the top-right $m \times n$ block of
$\max(m, n) \times \max(m, n)$ square matrices. -/
def embedToSquare (R : Type*) [Semiring R] (m n : ℕ) :
    Matrix (Fin m) (Fin n) R →ₗ[R] Matrix (Fin (max m n)) (Fin (max m n)) R where
  toFun A i k :=
    if hi : i.val < m then
      if hk : max m n - n ≤ k.val then
        A ⟨i.val, hi⟩ ⟨k.val - (max m n - n), by have := k.isLt; have := le_max_right m n; omega⟩
      else 0
    else 0
  map_add' A B := by
    ext i k
    change (if hi : i.val < m then if hk : max m n - n ≤ k.val then (A + B) _ _ else 0 else 0) =
      (if hi : i.val < m then if hk : max m n - n ≤ k.val then A _ _ else 0 else 0) +
      (if hi : i.val < m then if hk : max m n - n ≤ k.val then B _ _ else 0 else 0)
    split_ifs <;> simp
  map_smul' c A := by
    ext i k
    change (if hi : i.val < m then if hk : max m n - n ≤ k.val then (c • A) _ _ else 0 else 0) =
      c • (if hi : i.val < m then if hk : max m n - n ≤ k.val then A _ _ else 0 else 0)
    split_ifs <;> simp

@[simp] lemma embedToSquare_apply (R : Type*) [Semiring R] (m n : ℕ)
    (A : Matrix (Fin m) (Fin n) R) (i k : Fin (max m n)) :
    embedToSquare R m n A i k =
      if hi : i.val < m then
        if hk : max m n - n ≤ k.val then
          A ⟨i.val, hi⟩ ⟨k.val - (max m n - n), by have := k.isLt; have := le_max_right m n; omega⟩
        else 0
      else 0 := rfl

lemma embedToSquare_injective (R : Type*) [Semiring R] (m n : ℕ) :
    Function.Injective (embedToSquare R m n) := by
  intro A B h; ext i j
  have hle_m := le_max_left m n; have hle_n := le_max_right m n
  have hval := congr_fun (congr_fun h ⟨i.val, lt_of_lt_of_le i.isLt hle_m⟩)
    ⟨max m n - n + j.val, by omega⟩
  simpa [embedToSquare_apply, i.isLt, Nat.le_add_right (max m n - n) j.val] using hval

lemma embedToSquare_mem_toSquare {R : Type*} [Semiring R] {m n : ℕ}
    (D : RectFerrersDiagram m n) (A : Matrix (Fin m) (Fin n) R) (hA : A ∈ D.matrixSpace R) :
    embedToSquare R m n A ∈ D.toSquare.matrixSpace R := by
  rw [RankMetric.FerrersDiagram.mem_matrixSpace_iff_colHeight]
  intro i k hik; rw [embedToSquare_apply]
  split_ifs with hi hk
  · have hle_n := le_max_right m n
    set j : Fin n := ⟨k.val - (max m n - n), by omega⟩
    have hkj : k = ⟨max m n - n + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hkj, RectFerrersDiagram.colHeight_toSquare_add] at hik
    exact hA ⟨i.val, hi⟩ j hik
  · rfl
  · rfl

/-- Zero-padding an $m \times n$ matrix into $\max(m, n) \times \max(m, n)$ preserves matrix rank
over any field. -/
theorem rank_embedToSquare {F : Type*} [Field F] {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    (embedToSquare F m n A).rank = A.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  let ι : (Fin m → F) →ₗ[F] (Fin (max m n) → F) :=
    { toFun := fun v i ↦ if hi : i.val < m then v ⟨i.val, hi⟩ else 0
      map_add' := fun u v ↦ by
        ext i
        change (if hi : i.val < m then u ⟨i.val, hi⟩ + v ⟨i.val, hi⟩ else 0) =
          (if hi : i.val < m then u ⟨i.val, hi⟩ else 0) +
          (if hi : i.val < m then v ⟨i.val, hi⟩ else 0)
        by_cases hi : i.val < m <;> simp [hi]
      map_smul' := fun c v ↦ by
        ext i
        change (if hi : i.val < m then c * v ⟨i.val, hi⟩ else 0) =
          c * (if hi : i.val < m then v ⟨i.val, hi⟩ else 0)
        by_cases hi : i.val < m <;> simp [hi] }
  have hι : Function.Injective ι := by
    intro u v h; ext i
    have hval := congr_fun h ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left m n)⟩
    change (if hi : i.val < m then u ⟨i.val, hi⟩ else 0) =
      (if hi : i.val < m then v ⟨i.val, hi⟩ else 0) at hval
    simpa [i.isLt] using hval
  have hrange : Set.range (embedToSquare F m n A).col ⊆ insert 0 (ι '' Set.range A.col) := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : max m n - n ≤ k.val
    · right; have hle_n := le_max_right m n
      refine ⟨A.col ⟨k.val - (max m n - n), by omega⟩, ⟨_, rfl⟩, ?_⟩
      ext i
      change (if hi : i.val < m then A ⟨i.val, hi⟩ ⟨k.val - (max m n - n), _⟩ else 0) =
        embedToSquare F m n A i k
      rw [embedToSquare_apply]; by_cases hi : i.val < m <;> simp [hi, hk]
    · left; ext i; change embedToSquare F m n A i k = 0
      rw [embedToSquare_apply]; by_cases hi : i.val < m <;> simp [hi, hk]
  have hrange2 : ι '' Set.range A.col ⊆ Set.range (embedToSquare F m n A).col := by
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    have hle_n := le_max_right m n
    refine ⟨⟨max m n - n + j.val, by omega⟩, ?_⟩
    ext i; have hk : max m n - n ≤ max m n - n + j.val := Nat.le_add_right _ _
    change embedToSquare F m n A i ⟨max m n - n + j.val, _⟩ =
      if hi : i.val < m then A ⟨i.val, hi⟩ j else 0
    rw [embedToSquare_apply]; by_cases hi : i.val < m <;> simp [hi, hk]
  have hspan : Submodule.span F (Set.range (embedToSquare F m n A).col) =
      (Submodule.span F (Set.range A.col)).map ι := by
    rw [Submodule.map_span]
    refine le_antisymm (Submodule.span_le.mpr fun v hv ↦ ?_) (Submodule.span_mono hrange2)
    rcases hrange hv with rfl | hv'
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span hv'
  rw [hspan, finrank_map_of_injective ι hι]

/-- Definition 2.3: an $[m \times n, k, \delta]_q$ linear rank-metric code
$\mathcal{C}$ is an $[\mathcal{F}, k, \delta]_q$ *Ferrers diagram rank-metric code (FDRMC)* if
every matrix $U \in \mathcal{C}$ vanishes outside $\mathcal{F}$. -/
def IsFDRMC (F : Type*) [Field F] {m n : ℕ} (D : RectFerrersDiagram m n) (k δ : ℕ)
    (C : Submodule F (Matrix (Fin m) (Fin n) F)) : Prop :=
  C ≤ D.matrixSpace F ∧ IsLinearRankMetricCode F k δ C

@[simp, grind =] lemma isFDRMC_iff {F : Type*} [Field F] {m n : ℕ}
    {D : RectFerrersDiagram m n} {k δ : ℕ} {C : Submodule F (Matrix (Fin m) (Fin n) F)} :
    IsFDRMC F D k δ C ↔
      C ≤ D.matrixSpace F ∧ Module.finrank F C = k ∧ ∀ A ∈ C, A ≠ 0 → δ ≤ A.rank :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every $[\mathcal{F}, k, \delta]_q$ FDRMC over $\mathcal{F} \le \mathcal{F}'$ is also an
$[\mathcal{F}', k, \delta]_q$ FDRMC. -/
lemma IsFDRMC.mono_diagram {F : Type*} [Field F] {m n : ℕ}
    {D₁ D₂ : RectFerrersDiagram m n} {k δ : ℕ} {C : Submodule F (Matrix (Fin m) (Fin n) F)}
    (hC : IsFDRMC F D₁ k δ C) (hle : D₁ ≤ D₂) :
    IsFDRMC F D₂ k δ C :=
  ⟨hC.1.trans (RectFerrersDiagram.matrixSpace_mono hle), hC.2⟩

/-- Antidiagonal transposition of an $m \times n$ matrix into an $n \times m$ matrix, sending
$(i, j)$ to $A_{j.\text{rev}, i.\text{rev}}$. -/
def rectAntidiagTranspose {R : Type*} {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin n) (Fin m) R :=
  fun i j ↦ A j.rev i.rev

/-- Antidiagonal transposition as an $R$-linear equivalence
$F^{m \times n} \simeq_R F^{n \times m}$. -/
def rectAntidiagTransposeLinearEquiv (R : Type*) [Semiring R] (m n : ℕ) :
    Matrix (Fin m) (Fin n) R ≃ₗ[R] Matrix (Fin n) (Fin m) R where
  toFun := rectAntidiagTranspose
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl
  invFun := rectAntidiagTranspose
  left_inv A := by ext i j; simp [rectAntidiagTranspose]
  right_inv A := by ext i j; simp [rectAntidiagTranspose]

theorem rank_rectAntidiagTranspose {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    (rectAntidiagTranspose A).rank = A.rank := by
  have heq : rectAntidiagTranspose A = (A.submatrix Fin.revPerm Fin.revPerm)ᵀ := by ext i j; rfl
  rw [heq, Matrix.rank_transpose, Matrix.rank_submatrix]

/-- Antidiagonal transposition maps an $[\mathcal{F}, k, \delta]_q$ FDRMC to an
$[\mathcal{F}^t, k, \delta]_q$ FDRMC. -/
theorem IsFDRMC.transpose_map {F : Type*} [Field F] {m n : ℕ}
    {D : RectFerrersDiagram m n} {k δ : ℕ} {C : Submodule F (Matrix (Fin m) (Fin n) F)}
    (hC : IsFDRMC F D k δ C) :
    IsFDRMC F D.transpose k δ
      (C.map (rectAntidiagTransposeLinearEquiv F m n).toLinearMap) := by
  rw [isFDRMC_iff] at hC ⊢
  rcases hC with ⟨hsub, hdim, hrank⟩
  refine ⟨?_, by rw [LinearEquiv.finrank_map_eq, hdim], ?_⟩
  · rintro _ ⟨A, hAC, rfl⟩ i j hij
    have hnot : (i, j) ∉ D.transpose.cells := by
      rw [RectFerrersDiagram.mem_cells_iff]; omega
    rw [RectFerrersDiagram.mem_cells_transpose_iff,
      RectFerrersDiagram.mem_cells_iff, not_lt] at hnot
    exact hsub hAC j.rev i.rev hnot
  · rintro _ ⟨A, hAC, rfl⟩ hne
    change δ ≤ (rectAntidiagTranspose A).rank
    rw [rank_rectAntidiagTranspose]
    exact hrank A hAC (fun h0 ↦ hne (by simp [h0]))

/-- If there exists an $[\mathcal{F}, k, \delta]_q$ FDRMC, then there exists an
$[\mathcal{F}^t, k, \delta]_q$ FDRMC (and vice versa). -/
theorem exists_isFDRMC_transpose_iff {F : Type*} [Field F] {m n : ℕ}
    (D : RectFerrersDiagram m n) (k δ : ℕ) :
    (∃ C, IsFDRMC F D.transpose k δ C) ↔ ∃ C, IsFDRMC F D k δ C := by
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ ⟨_, hC.transpose_map⟩⟩
  have h := hC.transpose_map
  rw [RectFerrersDiagram.transpose_transpose] at h
  exact ⟨_, h⟩

/-- **Lemma 2.4**: the dimension of any $[\mathcal{F}, k, \delta]_q$ Ferrers
diagram rank-metric code (with $\delta \ge 1$) is at most
$v_{\min}(\mathcal{F}, \delta) = \min_{0 \le i \le \delta - 1} \nu_i$. -/
theorem finrank_le_nuMin {F : Type*} [Field F] {m n : ℕ} (D : RectFerrersDiagram m n)
    {δ : ℕ} (hδ : 1 ≤ δ) {C : Submodule F (Matrix (Fin m) (Fin n) F)}
    (hsub : C ≤ D.matrixSpace F) (hrank : ∀ A ∈ C, A ≠ 0 → δ ≤ A.rank) :
    Module.finrank F C ≤ D.nuMin δ := by
  rw [← D.toSquare_nuMin hδ]
  have hmap_sub : C.map (embedToSquare F m n) ≤ D.toSquare.matrixSpace F := by
    rintro _ ⟨A, hAC, rfl⟩
    exact embedToSquare_mem_toSquare D A (hsub hAC)
  have hmap_rank : ∀ B ∈ C.map (embedToSquare F m n), B ≠ 0 → δ ≤ B.rank := by
    rintro _ ⟨A, hAC, rfl⟩ hne
    rw [rank_embedToSquare]
    exact hrank A hAC (fun h0 ↦ hne (by simp [h0]))
  have hbound := RankMetric.finrank_le_nuMin D.toSquare hδ hmap_sub hmap_rank
  rwa [finrank_map_of_injective (embedToSquare F m n) (embedToSquare_injective F m n) C] at hbound

theorem IsFDRMC.le_nuMin {F : Type*} [Field F] {m n : ℕ} {D : RectFerrersDiagram m n}
    {k δ : ℕ} {C : Submodule F (Matrix (Fin m) (Fin n) F)}
    (hδ : 1 ≤ δ) (hC : IsFDRMC F D k δ C) :
    k ≤ D.nuMin δ :=
  hC.2.1 ▸ finrank_le_nuMin D hδ hC.1 hC.2.2

/-- The largest possible dimension $\dim(\mathcal{F}, \delta)$ of an $[\mathcal{F}, k, \delta]_q$
Ferrers diagram rank-metric code over $F$. -/
noncomputable def maxFDRMCDim (F : Type*) [Field F] {m n : ℕ}
    (D : RectFerrersDiagram m n) (δ : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ C : Submodule F (Matrix (Fin m) (Fin n) F), IsFDRMC F D k δ C}

/-- **Lemma 2.4 (`\label{mrlem1}`, $\dim(\mathcal{F}, \delta)$ form)**:
$\dim(\mathcal{F}, \delta) \le v_{\min}(\mathcal{F}, \delta)$ for every $\delta \ge 1$. -/
theorem maxFDRMCDim_le_nuMin (F : Type*) [Field F] {m n : ℕ}
    (D : RectFerrersDiagram m n) {δ : ℕ} (hδ : 1 ≤ δ) :
    maxFDRMCDim F D δ ≤ D.nuMin δ := by
  unfold maxFDRMCDim
  have hne : ({k : ℕ | ∃ C : Submodule F (Matrix (Fin m) (Fin n) F),
      IsFDRMC F D k δ C}).Nonempty :=
    ⟨0, ⊥, bot_le, finrank_bot F _, fun A hA hne ↦ (hne ((Submodule.mem_bot F).mp hA)).elim⟩
  exact csSup_le hne fun k ⟨C, hC⟩ ↦ hC.le_nuMin hδ

/-- An $[\mathcal{F}, k, \delta]_q$ Ferrers diagram rank-metric code is *optimal* if its dimension
attains the Etzion--Silberstein bound $k = v_{\min}(\mathcal{F}, \delta)$. -/
def IsOptimalFDRMC (F : Type*) [Field F] {m n : ℕ} (D : RectFerrersDiagram m n) (δ : ℕ)
    (C : Submodule F (Matrix (Fin m) (Fin n) F)) : Prop :=
  IsFDRMC F D (D.nuMin δ) δ C

@[simp, grind =] lemma isOptimalFDRMC_iff {F : Type*} [Field F] {m n : ℕ}
    {D : RectFerrersDiagram m n} {δ : ℕ} {C : Submodule F (Matrix (Fin m) (Fin n) F)} :
    IsOptimalFDRMC F D δ C ↔ IsFDRMC F D (D.nuMin δ) δ C := Iff.rfl

/-- Subdiagram optimality transfer: if $\mathcal{F}_1 \le \mathcal{F}_2$ have the same Etzion--
Silberstein bound $v_{\min}(\mathcal{F}_1, \delta) = v_{\min}(\mathcal{F}_2, \delta)$, then any
optimal $[\mathcal{F}_1, v_{\min}(\mathcal{F}_1, \delta), \delta]_q$ FDRMC is also an optimal
$[\mathcal{F}_2, v_{\min}(\mathcal{F}_2, \delta), \delta]_q$ FDRMC. -/
theorem IsOptimalFDRMC.mono_diagram_of_nuMin_eq {F : Type*} [Field F] {m n : ℕ}
    {D₁ D₂ : RectFerrersDiagram m n} {δ : ℕ} {C : Submodule F (Matrix (Fin m) (Fin n) F)}
    (hC : IsOptimalFDRMC F D₁ δ C) (hle : D₁ ≤ D₂) (hnu : D₁.nuMin δ = D₂.nuMin δ) :
    IsOptimalFDRMC F D₂ δ C := by
  rw [isOptimalFDRMC_iff, ← hnu]
  exact hC.mono_diagram hle

/-- Transposition preserves optimal FDRMCs for $\delta \ge 1$. -/
theorem exists_isOptimalFDRMC_transpose_iff {F : Type*} [Field F] {m n : ℕ}
    (D : RectFerrersDiagram m n) {δ : ℕ} (hδ : 1 ≤ δ) :
    (∃ C, IsOptimalFDRMC F D.transpose δ C) ↔ ∃ C, IsOptimalFDRMC F D δ C := by
  simp only [isOptimalFDRMC_iff, D.nuMin_transpose hδ, exists_isFDRMC_transpose_iff]

end Papers.arxiv_2510_27071
