module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08657.AppendixStability
public import Papers.arxiv_2501_08657.CharacteristicExponents
public import Papers.arxiv_2501_08657.Defs
public import Papers.arxiv_2501_08657.ExistenceSupersolutions
public import Papers.arxiv_2501_08657.HalfSpacePowBarrier
public import Papers.arxiv_2501_08657.LiouvilleNonexistence
public import Papers.arxiv_2501_08657.StrongMinimumPrinciple
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Operations

import Papers.arxiv_2501_08657.OperatorCalculus
import Papers.arxiv_2501_08657.Preliminaries
import Papers.arxiv_2501_08657.RadialOperators
import Papers.arxiv_2501_08657.RadialRepresentation
import Papers.arxiv_2501_08657.SymmetricQuadIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Critical Exponents, Scheme Table, and Open Problem 2 Upper Bound

Formalizes Section 2 (Remark `\ref{T49-5}`, solution classes, power-transform monotonicity,
critical exponents `\eqref{9924eq1}`, and the full scheme table) together with the Open Problem 2
whole-space radial-truncation supersolution construction from Galise–Ishii (`arXiv:2501.08657`):

* `remark_T49_5`: sign and exact fractional scaling of $(x_N)_+^\mu$ along $e_N$ for
  $0 < \mu < s < 1$.
* `HasNontrivialHalfSpaceSupersol`, `HasPosHalfSpaceSupersol`, `HasLittleOHalfSpaceSupersol`,
  and strong minimum principle equivalence `hasNontrivialHalfSpaceSupersol_iff_hasPos`.
* `HasPosHalfSpaceSupersol.powTransform`, `HasNontrivialHalfSpaceSupersol.powTransform`,
  `HasLittleOHalfSpaceSupersol.powTransform_pos`, `superExponentSet_upward`,
  `subExponentSet_downward`, `subExponentSet_downward_of_admissible`,
  `subLittleOExponentSet_downward`.
* `superExponentSet`, `subExponentSet`, `subLittleOExponentSet`, `pStar`, `pSubStar`,
  `pSubStarLittleO`, and all 11 scheme-table bounds (`pStar_min_lt` through
  `pSubStar_max_eq_ge_neg_one`).
* `openProblem2_supersol`, `pStar_max_upper`, `pStar_max_mem_Icc`: whole-space
  truncated-radial supersolutions for $\mathcal{I}^+_k u + u^p \le 0$ when
  $p > 1 + 2s / \bar\gamma(k, s)$.

All results are proved under standard Lean axioms. Source discrepancies: none.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Remark `\ref{T49-5}` -/

section RemarkT495

/-- Remark `\ref{T49-5}` (`main.tex:664-670`): for $0 < \mu < s < 1$, the half-space power
barrier $z(x) = (x_N)_+^\mu$ satisfies $c_{s,\mu} < 0$ and
$\mathcal{I}_{e_N} z(x) = C_s c_{s,\mu} x_N^{\mu - 2s} = C_s c_{s,\mu} z(x)^{1 - 2s/\mu}$ in
$\mathbb{R}^N_+$. -/
theorem remark_T49_5 {N : ℕ} (hN : 0 < N) {s μ : ℝ} (hs₁ : s < 1) (hμ₀ : 0 < μ) (hμs : μ < s)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ halfSpacePos N) :
    halfSpacePowConst s μ < 0 ∧
      dirFracOp s (eLast N) (halfSpacePow μ) x =
        fracConst s * halfSpacePowConst s μ * (lastCoord x) ^ (μ - 2 * s) ∧
      dirFracOp s (eLast N) (halfSpacePow μ) x =
        fracConst s * halfSpacePowConst s μ * (halfSpacePow μ x) ^ (1 - 2 * s / μ) :=
  ⟨halfSpacePowConst_neg hμ₀ hμs hs₁,
    dirFracOp_halfSpacePow_eLast hN (hμ₀.trans hμs) hs₁ hμ₀ (by linarith) hx,
    dirFracOp_halfSpacePow_eq_eLast hN (hμ₀.trans hμs) hs₁ hμ₀ (by linarith) hx⟩

end RemarkT495

/-! ### Solution classes and strong minimum principle equivalence -/

section SolutionClasses

/-- Nonnegative nontrivial half-space viscosity supersolution of $\mathcal{I} u + u^p = 0$ in
$\mathbb{R}^N_+$ vanishing on $\mathbb{R}^N \setminus \mathbb{R}^N_+$. -/
def HasNontrivialHalfSpaceSupersol (N : ℕ) (op : TruncLapKind) (s p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IsHalfSpacePowSupersol op s p u ∧
    (∀ x ∉ halfSpacePos N, u x = 0) ∧
    (∀ x ∈ halfSpacePos N, 0 ≤ u x) ∧
    ∃ x ∈ halfSpacePos N, u x ≠ 0

theorem hasNontrivialHalfSpaceSupersol_def (N : ℕ) (op : TruncLapKind) (s p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    HasNontrivialHalfSpaceSupersol N op s p u =
      (IsHalfSpacePowSupersol op s p u ∧
        (∀ x ∉ halfSpacePos N, u x = 0) ∧
        (∀ x ∈ halfSpacePos N, 0 ≤ u x) ∧
        ∃ x ∈ halfSpacePos N, u x ≠ 0) := by rfl

@[simp]
theorem hasNontrivialHalfSpaceSupersol_iff (N : ℕ) (op : TruncLapKind) (s p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    HasNontrivialHalfSpaceSupersol N op s p u ↔
      IsHalfSpacePowSupersol op s p u ∧
        (∀ x ∉ halfSpacePos N, u x = 0) ∧
        (∀ x ∈ halfSpacePos N, 0 ≤ u x) ∧
        ∃ x ∈ halfSpacePos N, u x ≠ 0 := Iff.rfl

/-- Strictly positive half-space viscosity supersolution of $\mathcal{I} u + u^p = 0$ in
$\mathbb{R}^N_+$ vanishing on $\mathbb{R}^N \setminus \mathbb{R}^N_+$. -/
def HasPosHalfSpaceSupersol (N : ℕ) (op : TruncLapKind) (s p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IsHalfSpacePowSupersol op s p u ∧
    (∀ x ∉ halfSpacePos N, u x = 0) ∧
    ∀ x ∈ halfSpacePos N, 0 < u x

theorem hasPosHalfSpaceSupersol_def (N : ℕ) (op : TruncLapKind) (s p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    HasPosHalfSpaceSupersol N op s p u =
      (IsHalfSpacePowSupersol op s p u ∧
        (∀ x ∉ halfSpacePos N, u x = 0) ∧
        ∀ x ∈ halfSpacePos N, 0 < u x) := by rfl

@[simp]
theorem hasPosHalfSpaceSupersol_iff (N : ℕ) (op : TruncLapKind) (s p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    HasPosHalfSpaceSupersol N op s p u ↔
      IsHalfSpacePowSupersol op s p u ∧
        (∀ x ∉ halfSpacePos N, u x = 0) ∧
        ∀ x ∈ halfSpacePos N, 0 < u x := Iff.rfl

/-- Nonnegative nontrivial half-space viscosity supersolution satisfying the little-$o$ decay
condition $u(x) = o(|x|^{2s/(1-p)})$ as $|x| \to \infty$ in $\mathbb{R}^N_+$. -/
def HasLittleOHalfSpaceSupersol (N : ℕ) (op : TruncLapKind) (s p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  HasNontrivialHalfSpaceSupersol N op s p u ∧
    Filter.Tendsto (fun x ↦ |u x| / ‖x‖ ^ (2 * s / (1 - p)))
      (Filter.comap norm Filter.atTop ⊓ Filter.principal (halfSpacePos N)) (nhds 0)

theorem hasLittleOHalfSpaceSupersol_def (N : ℕ) (op : TruncLapKind) (s p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    HasLittleOHalfSpaceSupersol N op s p u =
      (HasNontrivialHalfSpaceSupersol N op s p u ∧
        Filter.Tendsto (fun x ↦ |u x| / ‖x‖ ^ (2 * s / (1 - p)))
          (Filter.comap norm Filter.atTop ⊓ Filter.principal (halfSpacePos N)) (nhds 0)) := by rfl

@[simp]
theorem hasLittleOHalfSpaceSupersol_iff (N : ℕ) (op : TruncLapKind) (s p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    HasLittleOHalfSpaceSupersol N op s p u ↔
      HasNontrivialHalfSpaceSupersol N op s p u ∧
        Filter.Tendsto (fun x ↦ |u x| / ‖x‖ ^ (2 * s / (1 - p)))
          (Filter.comap norm Filter.atTop ⊓ Filter.principal (halfSpacePos N)) (nhds 0) := Iff.rfl

/-- Every positive half-space supersolution in dimension $N > 0$ is nontrivial. -/
theorem HasPosHalfSpaceSupersol.hasNontrivial {N : ℕ} (hN : 0 < N) {op : TruncLapKind}
    {s p : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : HasPosHalfSpaceSupersol N op s p u) :
    HasNontrivialHalfSpaceSupersol N op s p u := by
  rw [hasPosHalfSpaceSupersol_iff] at hu
  rw [hasNontrivialHalfSpaceSupersol_iff]
  exact ⟨hu.1, hu.2.1, fun x hx ↦ (hu.2.2 x hx).le,
    ⟨eLast N, eLast_mem_halfSpacePos hN, (hu.2.2 (eLast N) (eLast_mem_halfSpacePos hN)).ne'⟩⟩

/-- Strong minimum principle equivalence: for $\mathcal{I} \in \{\mathcal{I}^-_N,
\mathcal{I}^+_1, \dots, \mathcal{I}^+_N\}$ ($N \ge 2$), nontrivial nonnegative supersolutions in
$\mathbb{R}^N_+$ are strictly positive throughout $\mathbb{R}^N_+$. -/
theorem hasNontrivialHalfSpaceSupersol_iff_hasPos {N : ℕ} (hN : 2 ≤ N) (op : TruncLapKind)
    (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (p : ℝ) {u : EuclideanSpace ℝ (Fin N) → ℝ} :
    HasNontrivialHalfSpaceSupersol N op s p u ↔ HasPosHalfSpaceSupersol N op s p u := by
  have hN0 : 0 < N := by omega
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu.hasNontrivial hN0⟩
  rw [hasNontrivialHalfSpaceSupersol_iff] at hu
  rcases hu with ⟨hsup, hout, hnn, x₀, hx₀, hx₀_ne⟩
  have hu_all_nn : ∀ x, 0 ≤ u x := fun x ↦ by
    by_cases hx : x ∈ halfSpacePos N
    · exact hnn x hx
    · exact (hout x hx).ge
  rcases strongMinimumPrinciple hN hs₀ hs₁ op hop (isOpen_halfSpacePos N)
      (isConnected_halfSpacePos hN0).isPreconnected
      (isViscositySupersol_zero_of_nonneg_pow hsup.1 hnn) hu_all_nn with hzero | hpos
  · exact absurd (hzero x₀ hx₀) hx₀_ne
  · rw [hasPosHalfSpaceSupersol_iff]
    exact ⟨hsup, hout, hpos⟩

end SolutionClasses

/-! ### Critical exponents `\eqref{9924eq1}` -/

section CriticalExponents

/-- Superlinear existence exponent set $\{p > 1 : \exists u \text{ nontrivial supersol}\}$. -/
def superExponentSet (N : ℕ) (op : TruncLapKind) (s : ℝ) : Set ℝ :=
  {p : ℝ | 1 < p ∧ ∃ u, HasNontrivialHalfSpaceSupersol N op s p u}

theorem superExponentSet_def (N : ℕ) (op : TruncLapKind) (s : ℝ) :
    superExponentSet N op s =
      {p : ℝ | 1 < p ∧ ∃ u, HasNontrivialHalfSpaceSupersol N op s p u} := by rfl

@[simp]
theorem mem_superExponentSet_iff (N : ℕ) (op : TruncLapKind) (s p : ℝ) :
    p ∈ superExponentSet N op s ↔ 1 < p ∧ ∃ u, HasNontrivialHalfSpaceSupersol N op s p u :=
  Iff.rfl

/-- Sublinear existence exponent set $\{p < 1 : \exists u \text{ nontrivial supersol}\}$. -/
def subExponentSet (N : ℕ) (op : TruncLapKind) (s : ℝ) : Set ℝ :=
  {p : ℝ | p < 1 ∧ ∃ u, HasNontrivialHalfSpaceSupersol N op s p u}

theorem subExponentSet_def (N : ℕ) (op : TruncLapKind) (s : ℝ) :
    subExponentSet N op s =
      {p : ℝ | p < 1 ∧ ∃ u, HasNontrivialHalfSpaceSupersol N op s p u} := by rfl

@[simp]
theorem mem_subExponentSet_iff (N : ℕ) (op : TruncLapKind) (s p : ℝ) :
    p ∈ subExponentSet N op s ↔ p < 1 ∧ ∃ u, HasNontrivialHalfSpaceSupersol N op s p u :=
  Iff.rfl

/-- Sublinear little-$o$ existence exponent set. -/
def subLittleOExponentSet (N : ℕ) (op : TruncLapKind) (s : ℝ) : Set ℝ :=
  {p : ℝ | p < 1 ∧ ∃ u, HasLittleOHalfSpaceSupersol N op s p u}

theorem subLittleOExponentSet_def (N : ℕ) (op : TruncLapKind) (s : ℝ) :
    subLittleOExponentSet N op s =
      {p : ℝ | p < 1 ∧ ∃ u, HasLittleOHalfSpaceSupersol N op s p u} := by rfl

@[simp]
theorem mem_subLittleOExponentSet_iff (N : ℕ) (op : TruncLapKind) (s p : ℝ) :
    p ∈ subLittleOExponentSet N op s ↔ p < 1 ∧ ∃ u, HasLittleOHalfSpaceSupersol N op s p u :=
  Iff.rfl

/-- Superlinear critical exponent
$p^* = \inf \{p > 1 : \exists u \text{ nontrivial supersol}\}$. -/
def pStar (N : ℕ) (op : TruncLapKind) (s : ℝ) : EReal :=
  sInf ((↑) '' superExponentSet N op s : Set EReal)

theorem pStar_def (N : ℕ) (op : TruncLapKind) (s : ℝ) :
    pStar N op s = sInf ((↑) '' superExponentSet N op s : Set EReal) := by rfl

/-- Sublinear critical exponent $p_* = \sup \{p < 1 : \exists u \text{ nontrivial supersol}\}$. -/
def pSubStar (N : ℕ) (op : TruncLapKind) (s : ℝ) : EReal :=
  sSup ((↑) '' subExponentSet N op s : Set EReal)

theorem pSubStar_def (N : ℕ) (op : TruncLapKind) (s : ℝ) :
    pSubStar N op s = sSup ((↑) '' subExponentSet N op s : Set EReal) := by rfl

/-- Sublinear little-$o$ critical exponent $\tilde p_*$. -/
def pSubStarLittleO (N : ℕ) (op : TruncLapKind) (s : ℝ) : EReal :=
  sSup ((↑) '' subLittleOExponentSet N op s : Set EReal)

theorem pSubStarLittleO_def (N : ℕ) (op : TruncLapKind) (s : ℝ) :
    pSubStarLittleO N op s = sSup ((↑) '' subLittleOExponentSet N op s : Set EReal) := by rfl

theorem one_le_pStar (N : ℕ) (op : TruncLapKind) (s : ℝ) : (1 : EReal) ≤ pStar N op s := by
  rw [pStar_def]
  refine le_sInf ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_superExponentSet_iff] at hp
  exact_mod_cast hp.1.le

theorem pSubStar_le_one (N : ℕ) (op : TruncLapKind) (s : ℝ) : pSubStar N op s ≤ (1 : EReal) := by
  rw [pSubStar_def]
  refine sSup_le ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_subExponentSet_iff] at hp
  exact_mod_cast hp.1.le

theorem pSubStarLittleO_le_one (N : ℕ) (op : TruncLapKind) (s : ℝ) :
    pSubStarLittleO N op s ≤ (1 : EReal) := by
  rw [pSubStarLittleO_def]
  refine sSup_le ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_subLittleOExponentSet_iff] at hp
  exact_mod_cast hp.1.le

end CriticalExponents

/-! ### Power-transform monotonicity -/

section PowerTransformMonotonicity

/-- Power transformation preserves strictly positive half-space supersolutions for $1 < p < q$
or $q < p < 1$. -/
theorem HasPosHalfSpaceSupersol.powTransform {N : ℕ} {op : TruncLapKind}
    (hk₁ : 1 ≤ op.rank) (hkN : op.rank ≤ N) {s p q : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hpq : (1 < p ∧ p < q) ∨ (q < p ∧ p < 1)) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : HasPosHalfSpaceSupersol N op s p u) :
    HasPosHalfSpaceSupersol N op s q (_root_.Papers.arxiv_2501_08657.powTransform p q u) := by
  rw [hasPosHalfSpaceSupersol_iff] at hu ⊢
  rcases hu with ⟨hsup, hout, hpos⟩
  have hunonneg : ∀ x, 0 ≤ u x := fun x ↦ by
    by_cases hx : x ∈ halfSpacePos N
    · exact (hpos x hx).le
    · exact (hout x hx).ge
  obtain ⟨hvis, hvpos, hvnn, hv0⟩ := propS op hk₁ hkN hs₀ hs₁ hpq hsup.1 hpos hunonneg
  exact ⟨⟨hvis, fun x _ ↦ hvnn x⟩, fun x hx ↦ hv0 x (hout x hx), hvpos⟩

/-- Power transformation preserves nonnegative nontrivial half-space supersolutions for
$1 < p < q$ or $0 < q < p < 1$. -/
theorem HasNontrivialHalfSpaceSupersol.powTransform {N : ℕ} {op : TruncLapKind}
    (hk₁ : 1 ≤ op.rank) (hkN : op.rank ≤ N) {s p q : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hpq : (1 < p ∧ p < q) ∨ (0 < q ∧ q < p ∧ p < 1)) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : HasNontrivialHalfSpaceSupersol N op s p u) :
    HasNontrivialHalfSpaceSupersol N op s q
      (_root_.Papers.arxiv_2501_08657.powTransform p q u) := by
  rw [hasNontrivialHalfSpaceSupersol_iff] at hu ⊢
  rcases hu with ⟨hsup, hout, hnn, x₀, hx₀, hx₀_ne⟩
  have hunonneg : ∀ x, 0 ≤ u x := fun x ↦ by
    by_cases hx : x ∈ halfSpacePos N
    · exact hnn x hx
    · exact (hout x hx).ge
  have hpq' : (1 < p ∧ p < q) ∨ (q < p ∧ p < 1) := by
    rcases hpq with h | ⟨_, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
  obtain ⟨hvis, hvnn, hv0⟩ := propS2 op hk₁ hkN hs₀ hs₁ hpq hsup.1 hunonneg
  have hvx₀_pos : 0 < _root_.Papers.arxiv_2501_08657.powTransform p q u x₀ := by
    rw [powTransform_apply]
    exact mul_pos (powTransformScale_pos hpq')
      (Real.rpow_pos_of_pos (lt_of_le_of_ne (hnn x₀ hx₀) hx₀_ne.symm) _)
  exact ⟨⟨hvis, fun x _ ↦ hvnn x⟩, fun x hx ↦ hv0 x (hout x hx), fun x _ ↦ hvnn x,
    ⟨x₀, hx₀, hvx₀_pos.ne'⟩⟩

private lemma rank_bounds_of_admissible' {N : ℕ} (hN : 1 ≤ N) {op : TruncLapKind}
    (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N) :
    1 ≤ op.rank ∧ op.rank ≤ N := by
  rcases hop with rfl | ⟨k, rfl, hk₀, hkN⟩
  · exact ⟨hN, le_rfl⟩
  · exact ⟨hk₀, hkN⟩

/-- Power transformation preserves little-$o$ half-space supersolutions for $q < p < 1$ and
admissible operators $\mathcal{I} \in \{\mathcal{I}^-_N, \mathcal{I}^+_1, \dots,
\mathcal{I}^+_N\}$ ($N \ge 2$). -/
theorem HasLittleOHalfSpaceSupersol.powTransform_pos {N : ℕ} (hN : 2 ≤ N) (op : TruncLapKind)
    (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N) {s p q : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hpq : q < p ∧ p < 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : HasLittleOHalfSpaceSupersol N op s p u) :
    HasLittleOHalfSpaceSupersol N op s q
      (_root_.Papers.arxiv_2501_08657.powTransform p q u) := by
  have hN0 : 0 < N := by omega
  obtain ⟨hk₁, hkN⟩ := rank_bounds_of_admissible' (by omega) hop
  rw [hasLittleOHalfSpaceSupersol_iff] at hu ⊢
  rcases hu with ⟨hu_nt, ho⟩
  have hu_pos : HasPosHalfSpaceSupersol N op s p u :=
    (hasNontrivialHalfSpaceSupersol_iff_hasPos hN op hop hs₀ hs₁ p).1 hu_nt
  have hv_pos : HasPosHalfSpaceSupersol N op s q
      (_root_.Papers.arxiv_2501_08657.powTransform p q u) :=
    hu_pos.powTransform hk₁ hkN hs₀ hs₁ (Or.inr hpq)
  refine ⟨hv_pos.hasNontrivial hN0, ?_⟩
  set α := powTransformScale p q
  set β := powTransformExp p q
  have hβ : β ∈ Ioo 0 1 := powTransformExp_mem_Ioo (Or.inr hpq)
  have hα : 0 < α := powTransformScale_pos (Or.inr hpq)
  have hβ_eq : (2 * s / (1 - p)) * β = 2 * s / (1 - q) := by
    have h1p : 1 - p ≠ 0 := by linarith [hpq.2]
    have h1q : 1 - q ≠ 0 := by linarith [hpq.1, hpq.2]
    have hq1 : q - 1 ≠ 0 := by linarith [hpq.1, hpq.2]
    dsimp only [β]
    rw [powTransformExp_def]
    field_simp [h1p, h1q, hq1]
    ring
  have hcont : ContinuousAt (fun t : ℝ ↦ α * t ^ β) 0 :=
    ((Real.continuous_rpow_const hβ.1.le).continuousAt).const_mul α
  have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦
      α * (|u x| / ‖x‖ ^ (2 * s / (1 - p))) ^ β)
      (comap norm atTop ⊓ 𝓟 (halfSpacePos N)) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ α * t ^ β) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hβ.1.ne', mul_zero] using hcont.tendsto
    exact h1.comp ho
  refine hlim.congr' ?_
  filter_upwards
    [(tendsto_comap.mono_left inf_le_left).eventually (eventually_ge_atTop (1 : ℝ)),
      mem_inf_of_right (mem_principal_self _)] with x (hx1 : 1 ≤ ‖x‖) (hx_hp : x ∈ halfSpacePos N)
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans_le hx1
  have hux_nn : 0 ≤ u x := ((hasPosHalfSpaceSupersol_iff N op s p u).1 hu_pos).2.2 x hx_hp |>.le
  have hvx_nn : 0 ≤ _root_.Papers.arxiv_2501_08657.powTransform p q u x :=
    ((hasPosHalfSpaceSupersol_iff N op s q _).1 hv_pos).2.2 x hx_hp |>.le
  rw [abs_of_nonneg hux_nn, abs_of_nonneg hvx_nn, powTransform_apply,
    Real.div_rpow hux_nn (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le, hβ_eq,
    ← mul_div_assoc]

theorem superExponentSet_upward {N : ℕ} {op : TruncLapKind} (hk₁ : 1 ≤ op.rank)
    (hkN : op.rank ≤ N) {s p q : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hpq : p < q)
    (hp : p ∈ superExponentSet N op s) : q ∈ superExponentSet N op s := by
  rw [mem_superExponentSet_iff] at hp ⊢
  rcases hp with ⟨hp1, u, hu⟩
  exact ⟨hp1.trans hpq, _, hu.powTransform hk₁ hkN hs₀ hs₁ (Or.inl ⟨hp1, hpq⟩)⟩

theorem subExponentSet_downward {N : ℕ} {op : TruncLapKind} (hk₁ : 1 ≤ op.rank)
    (hkN : op.rank ≤ N) {s p q : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hq₀ : 0 < q)
    (hqp : q < p) (hp : p ∈ subExponentSet N op s) : q ∈ subExponentSet N op s := by
  rw [mem_subExponentSet_iff] at hp ⊢
  rcases hp with ⟨hp1, u, hu⟩
  exact ⟨hqp.trans hp1, _, hu.powTransform hk₁ hkN hs₀ hs₁ (Or.inr ⟨hq₀, hqp, hp1⟩)⟩

theorem subExponentSet_downward_of_admissible {N : ℕ} (hN : 2 ≤ N) (op : TruncLapKind)
    (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N) {s p q : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hqp : q < p) (hp : p ∈ subExponentSet N op s) :
    q ∈ subExponentSet N op s := by
  have hN0 : 0 < N := by omega
  obtain ⟨hk₁, hkN⟩ := rank_bounds_of_admissible' (by omega) hop
  rw [mem_subExponentSet_iff] at hp ⊢
  rcases hp with ⟨hp1, u, hu⟩
  have hu_pos := (hasNontrivialHalfSpaceSupersol_iff_hasPos hN op hop hs₀ hs₁ p).1 hu
  exact ⟨hqp.trans hp1, _, (hu_pos.powTransform hk₁ hkN hs₀ hs₁ (Or.inr ⟨hqp, hp1⟩)).hasNontrivial
    hN0⟩

theorem subLittleOExponentSet_downward {N : ℕ} (hN : 2 ≤ N) (op : TruncLapKind)
    (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N) {s p q : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hqp : q < p) (hp : p ∈ subLittleOExponentSet N op s) :
    q ∈ subLittleOExponentSet N op s := by
  rw [mem_subLittleOExponentSet_iff] at hp ⊢
  rcases hp with ⟨hp1, u, hu⟩
  exact ⟨hqp.trans hp1, _, hu.powTransform_pos hN op hop hs₀ hs₁ ⟨hqp, hp1⟩⟩

end PowerTransformMonotonicity

/-! ### `EReal` lattice helpers and scheme table bounds (`main.tex:268-282`) -/

section SchemeTable

private lemma sInf_coe_le_of_Ioi_subset {S : Set ℝ} {a : ℝ} (h : ∀ p : ℝ, a < p → p ∈ S) :
    sInf ((↑) '' S : Set EReal) ≤ (a : EReal) := by
  induction hm : sInf ((↑) '' S : Set EReal) using EReal.rec with
  | bot => exact bot_le
  | top =>
    have hmem : ((a + 1 : ℝ) : EReal) ∈ ((↑) '' S : Set EReal) :=
      ⟨a + 1, h (a + 1) (by linarith), rfl⟩
    have hle : sInf ((↑) '' S : Set EReal) ≤ ((a + 1 : ℝ) : EReal) := sInf_le hmem
    rw [hm, top_le_iff] at hle
    exact absurd hle (EReal.coe_ne_top _)
  | coe r =>
    by_contra hlt
    rw [not_le, EReal.coe_lt_coe_iff] at hlt
    let p : ℝ := (a + r) / 2
    have hmem : (p : EReal) ∈ ((↑) '' S : Set EReal) := ⟨p, h p (by dsimp [p]; linarith), rfl⟩
    have hle : sInf ((↑) '' S : Set EReal) ≤ (p : EReal) := sInf_le hmem
    rw [hm, EReal.coe_le_coe_iff] at hle
    dsimp [p] at hle
    linarith

private lemma le_sSup_coe_of_Ioo_subset {S : Set ℝ} {b a : ℝ} (hba : b < a)
    (h : ∀ p : ℝ, p ∈ Ioo b a → p ∈ S) : (a : EReal) ≤ sSup ((↑) '' S : Set EReal) := by
  induction hm : sSup ((↑) '' S : Set EReal) using EReal.rec with
  | top => exact le_top
  | bot =>
    let p : ℝ := (b + a) / 2
    have hmem : (p : EReal) ∈ ((↑) '' S : Set EReal) :=
      ⟨p, h p ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩, rfl⟩
    have hle : (p : EReal) ≤ sSup ((↑) '' S : Set EReal) := le_sSup hmem
    rw [hm, le_bot_iff] at hle
    exact absurd hle (EReal.coe_ne_bot _)
  | coe r =>
    by_contra hlt
    rw [not_le, EReal.coe_lt_coe_iff] at hlt
    let p : ℝ := (max b r + a) / 2
    have hmem : (p : EReal) ∈ ((↑) '' S : Set EReal) :=
      ⟨p, h p ⟨by dsimp [p]; linarith [le_max_left b r, max_lt hba hlt],
        by dsimp [p]; linarith [max_lt hba hlt]⟩, rfl⟩
    have hle : (p : EReal) ≤ sSup ((↑) '' S : Set EReal) := le_sSup hmem
    rw [hm, EReal.coe_le_coe_iff] at hle
    dsimp [p] at hle
    linarith [le_max_right b r, max_lt hba hlt]

private lemma le_sSup_coe_of_Iio_subset {S : Set ℝ} {a : ℝ} (h : ∀ p : ℝ, p < a → p ∈ S) :
    (a : EReal) ≤ sSup ((↑) '' S : Set EReal) :=
  le_sSup_coe_of_Ioo_subset (b := a - 1) (by linarith) fun p hp ↦ h p hp.2

private lemma hasNontrivial_of_th1 {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k < N) {s p : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 0 < p) :
    ∃ (u : EuclideanSpace ℝ (Fin N) → ℝ) (M : ℝ),
      (∀ x, |u x| ≤ M) ∧ HasNontrivialHalfSpaceSupersol N (.min k) s p u := by
  have hN : 0 < N := by omega
  obtain ⟨u, _, _, ⟨M, hM⟩, hu_nn, hsup, hu_out, L, hL, _, hlim⟩ :=
    th1 hk₀ hkN hs₀ hs₁ hp
  obtain ⟨t, ht, htx⟩ := hlim 0
  let x₀ : EuclideanSpace ℝ (Fin N) := t • eLast N
  have hx₀_lc : lastCoord x₀ = t := by
    dsimp only [x₀]
    rw [lastCoord_smul, lastCoord_eLast hN, mul_one]
  refine ⟨u, M, hM, hsup, hu_out, fun x _ ↦ hu_nn x,
    ⟨x₀, by rwa [mem_halfSpacePos_iff, hx₀_lc], by rw [htx x₀ hx₀_lc]; exact hL.ne'⟩⟩

/-- Scheme table: $p^*(N, \mathcal{I}^-_k, s) = 1$ for $1 \le k < N$. -/
theorem pStar_min_lt {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k < N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    pStar N (.min k) s = (1 : EReal) := by
  refine le_antisymm ?_ (one_le_pStar N (.min k) s)
  rw [pStar_def]
  refine sInf_coe_le_of_Ioi_subset fun p hp ↦ ?_
  rw [mem_superExponentSet_iff]
  obtain ⟨u, _, _, hu⟩ := hasNontrivial_of_th1 hk₀ hkN hs₀ hs₁ (zero_lt_one.trans hp)
  exact ⟨hp, u, hu⟩

/-- Scheme table: $p_*(N, \mathcal{I}^-_k, s) = 1$ for $1 \le k < N$. -/
theorem pSubStar_min_lt {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k < N) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    pSubStar N (.min k) s = (1 : EReal) := by
  refine le_antisymm (pSubStar_le_one N (.min k) s) ?_
  rw [pSubStar_def]
  refine le_sSup_coe_of_Ioo_subset (b := 0) zero_lt_one fun p hp ↦ ?_
  rw [mem_subExponentSet_iff]
  obtain ⟨u, _, _, hu⟩ := hasNontrivial_of_th1 hk₀ hkN hs₀ hs₁ hp.1
  exact ⟨hp.2, u, hu⟩

/-- Scheme table: $\tilde p_*(N, \mathcal{I}^-_k, s) = 1$ for $1 \le k < N$. -/
theorem pSubStarLittleO_min_lt {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k < N) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    pSubStarLittleO N (.min k) s = (1 : EReal) := by
  refine le_antisymm (pSubStarLittleO_le_one N (.min k) s) ?_
  rw [pSubStarLittleO_def]
  refine le_sSup_coe_of_Ioo_subset (b := 0) zero_lt_one fun p hp ↦ ?_
  rw [mem_subLittleOExponentSet_iff]
  obtain ⟨u, M, hM, hu⟩ := hasNontrivial_of_th1 hk₀ hkN hs₀ hs₁ hp.1
  have hα : 0 < 2 * s / (1 - p) := div_pos (by linarith) (sub_pos.2 hp.2)
  have hnorm : Tendsto (norm : EuclideanSpace ℝ (Fin N) → ℝ)
      (comap norm atTop ⊓ 𝓟 (halfSpacePos N)) atTop := tendsto_comap.mono_left inf_le_left
  have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦
      max M 0 * ‖x‖ ^ (-(2 * s / (1 - p))))
      (comap norm atTop ⊓ 𝓟 (halfSpacePos N)) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ max M 0 * r ^ (-(2 * s / (1 - p)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop hα).const_mul (max M 0)
    exact h1.comp hnorm
  have ho : Tendsto (fun x ↦ |u x| / ‖x‖ ^ (2 * s / (1 - p)))
      (comap norm atTop ⊓ 𝓟 (halfSpacePos N)) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun x ↦ div_nonneg (abs_nonneg _)
      (Real.rpow_nonneg (norm_nonneg _) _)) ?_ hlim
    filter_upwards [hnorm.eventually (eventually_ge_atTop (1 : ℝ))] with x (hx1 : 1 ≤ ‖x‖)
    have hx0 : 0 < ‖x‖ := zero_lt_one.trans_le hx1
    rw [div_eq_mul_inv, ← Real.rpow_neg hx0.le]
    exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left M 0)) (Real.rpow_nonneg hx0.le _)
  exact ⟨hp.2, u, hu, ho⟩

/-- Scheme table: $1 \le p^*(N, \mathcal{I}^-_N, s) \le 1 + 2s / \gamma^+(N, s)$ for $N \ge 2$. -/
theorem pStar_min_eq {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    (1 : EReal) ≤ pStar N (.min N) s ∧
      pStar N (.min N) s ≤ ((1 + 2 * s / gammaPlus N s : ℝ) : EReal) := by
  have hN0 : 0 < N := by omega
  refine ⟨one_le_pStar N (.min N) s, ?_⟩
  rw [pStar_def]
  refine sInf_coe_le_of_Ioi_subset fun p hp ↦ ?_
  have hgp_pos : 0 < gammaPlus N s :=
    (gammaTilde_spec hN hs₀ hs₁).1.trans (lemma_T49_1 hN hs₀ hs₁).1
  have hp1 : 1 < p := lt_of_le_of_lt (by linarith [div_pos (by linarith : 0 < 2 * s) hgp_pos]) hp
  obtain ⟨u, _, _, hsup, hout, hpos, _⟩ := thIN hN hs₀ hs₁ hp
  exact ⟨hp1, u, (HasPosHalfSpaceSupersol.hasNontrivial hN0 ⟨hsup, hout, hpos⟩)⟩

private lemma subLittleOExponentSet_empty_of_admissible {N : ℕ} (hN : 2 ≤ N) (op : TruncLapKind)
    (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) :
    subLittleOExponentSet N op s = ∅ := by
  obtain ⟨hk₁, hkN⟩ := rank_bounds_of_admissible' (by omega) hop
  ext p
  simp only [mem_subLittleOExponentSet_iff, mem_empty_iff_false, iff_false, not_and, not_exists]
  intro hp1 u hu
  rcases hu with ⟨hu_nt, ho⟩
  rcases lt_or_ge 0 p with hp₀ | hp_le
  · have hzero := prop_1novprop1 hN op hop hs₀ hs₁ hp₀ hp1.le hu_nt.1 hu_nt.2.2.1
    obtain ⟨x, hx, hxne⟩ := hu_nt.2.2.2
    exact hxne (hzero x hx)
  · have hu_pos := (hasNontrivialHalfSpaceSupersol_iff_hasPos hN op hop hs₀ hs₁ p).1 hu_nt
    exact thmsingular_little_o (by omega) op hk₁ hkN hs₀ hs₁ hp_le hu_pos.1 hu_pos.2.2 ho

/-- Scheme table: $\tilde p_*(N, \mathcal{I}^-_N, s) = -\infty$ for $N \ge 2$. -/
theorem pSubStarLittleO_min_eq {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    pSubStarLittleO N (.min N) s = ⊥ := by
  rw [pSubStarLittleO_def,
    subLittleOExponentSet_empty_of_admissible hN (.min N) (Or.inl rfl) hs₀ hs₁,
    image_empty, sSup_empty]

private lemma pSubStar_le_zero_of_admissible {N : ℕ} (hN : 2 ≤ N) (op : TruncLapKind)
    (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) :
    pSubStar N op s ≤ (0 : EReal) := by
  rw [pSubStar_def]
  refine sSup_le ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_subExponentSet_iff] at hp
  rcases hp with ⟨hp1, u, hu⟩
  change (p : EReal) ≤ ((0 : ℝ) : EReal)
  rw [EReal.coe_le_coe_iff]
  by_contra hpos
  rw [not_le] at hpos
  have hzero := prop_1novprop1 hN op hop hs₀ hs₁ hpos hp1.le hu.1 hu.2.2.1
  obtain ⟨x, hx, hxne⟩ := hu.2.2.2
  exact hxne (hzero x hx)

private lemma neg_one_le_pSubStar_of_singular {N : ℕ} (hN : 2 ≤ N) (op : TruncLapKind)
    (hop : (∃ k, 1 ≤ k ∧ k ≤ N ∧ op = .min k) ∨ op = .max N) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) :
    ((-1 : ℝ) : EReal) ≤ pSubStar N op s := by
  have hN0 : 0 < N := by omega
  rw [pSubStar_def]
  refine le_sSup_coe_of_Iio_subset fun p hp ↦ ?_
  obtain ⟨u, _, _, _, hsup, hout, hpos⟩ := th_singular (by omega) hs₀ hs₁ hp op hop
  exact ⟨by linarith, u, (HasPosHalfSpaceSupersol.hasNontrivial hN0 ⟨hsup, hout, hpos⟩)⟩

/-- Scheme table: $-1 \le p_*(N, \mathcal{I}^-_N, s) \le 0$ for $N \ge 2$. -/
theorem pSubStar_min_eq {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ((-1 : ℝ) : EReal) ≤ pSubStar N (.min N) s ∧ pSubStar N (.min N) s ≤ (0 : EReal) :=
  ⟨neg_one_le_pSubStar_of_singular hN (.min N) (Or.inl ⟨N, by omega, le_rfl, rfl⟩) hs₀ hs₁,
    pSubStar_le_zero_of_admissible hN (.min N) (Or.inl rfl) hs₀ hs₁⟩

/-- Scheme table: $1 + 2s / (\bar\gamma(k, s) + 1) \le p^*(N, \mathcal{I}^+_k, s)$ for
$1 \le k \le N$, $N \ge 2$ (with $s < 1/2$ if $k = 1$). -/
theorem pStar_max_lower_of_lt {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N) (hN : 2 ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hk1 : k = 1 → s < 1 / 2) :
    ((1 + 2 * s / (gammaBar k s + 1) : ℝ) : EReal) ≤ pStar N (.max k) s := by
  rw [pStar_def]
  refine le_sInf ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_superExponentSet_iff] at hp
  rcases hp with ⟨hp1, u, hu⟩
  rw [EReal.coe_le_coe_iff]
  by_contra hlt
  rw [not_le] at hlt
  have hzero := th3 hk₀ hkN hN hs₀ hs₁ hk1 (zero_lt_one.trans hp1) hlt hu.1 hu.2.2.1
  obtain ⟨x, hx, hxne⟩ := hu.2.2.2
  exact hxne (hzero x hx)

/-- Scheme table: $1 / (1 - s) \le p^*(N, \mathcal{I}^+_1, s)$ for $1/2 \le s < 1$ and
$N \ge 2$. -/
theorem pStar_max_one_lower_of_half_le {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 1 / 2 ≤ s)
    (hs₁ : s < 1) : ((1 / (1 - s) : ℝ) : EReal) ≤ pStar N (.max 1) s := by
  rw [pStar_def]
  refine le_sInf ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_superExponentSet_iff] at hp
  rcases hp with ⟨hp1, u, hu⟩
  rw [EReal.coe_le_coe_iff]
  by_contra hlt
  rw [not_le] at hlt
  have hzero := th4 hN hs₀ hs₁ (zero_lt_one.trans hp1) hlt hu.1 hu.2.2.1
  obtain ⟨x, hx, hxne⟩ := hu.2.2.2
  exact hxne (hzero x hx)

/-- Scheme table: $\tilde p_*(N, \mathcal{I}^+_k, s) = -\infty$ for $1 \le k \le N$, $N \ge 2$. -/
theorem pSubStarLittleO_max {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N) (hN : 2 ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) : pSubStarLittleO N (.max k) s = ⊥ := by
  rw [pSubStarLittleO_def,
    subLittleOExponentSet_empty_of_admissible hN (.max k) (Or.inr ⟨k, rfl, hk₀, hkN⟩) hs₀ hs₁,
    image_empty, sSup_empty]

/-- Scheme table: $p_*(N, \mathcal{I}^+_k, s) \le 0$ for $1 \le k \le N$, $N \ge 2$. -/
theorem pSubStar_max_le_zero {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N) (hN : 2 ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) : pSubStar N (.max k) s ≤ (0 : EReal) :=
  pSubStar_le_zero_of_admissible hN (.max k) (Or.inr ⟨k, rfl, hk₀, hkN⟩) hs₀ hs₁

/-- Scheme table: $-1 \le p_*(N, \mathcal{I}^+_N, s) \le 0$ for $N \ge 2$. -/
theorem pSubStar_max_eq_ge_neg_one {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ((-1 : ℝ) : EReal) ≤ pSubStar N (.max N) s ∧ pSubStar N (.max N) s ≤ (0 : EReal) :=
  ⟨neg_one_le_pSubStar_of_singular hN (.max N) (Or.inr rfl) hs₀ hs₁,
    pSubStar_max_le_zero (by omega) le_rfl hN hs₀ hs₁⟩

end SchemeTable

/-! ### Open Problem 2 whole-space upper bound (`main.tex:289-293`) -/

section OpenProblem2

private lemma radialDirIntegral_zero_radialPosProfile {s γ r : ℝ} (hr : 1 < r) :
    radialDirIntegral s (radialPosProfile 1 γ) r 0 = cPerp s γ * r ^ (-γ - 2 * s) := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hcongr : EqOn
      (fun u : ℝ ↦ (radialPosProfile 1 γ (r ^ 2 * (1 + u ^ 2 + 2 * u * 0)) +
        radialPosProfile 1 γ (r ^ 2 * (1 + u ^ 2 - 2 * u * 0)) -
        2 * radialPosProfile 1 γ (r ^ 2)) / u ^ (1 + 2 * s))
      (fun u : ℝ ↦ ((r ^ 2 * (1 + u ^ 2 + 2 * u * 0)) ^ (-γ / 2) +
        (r ^ 2 * (1 + u ^ 2 - 2 * u * 0)) ^ (-γ / 2) -
        2 * (r ^ 2) ^ (-γ / 2)) / u ^ (1 + 2 * s)) (Ioi 0) := fun u hu ↦ by
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    have h1u : 1 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u, mem_Ioi.1 hu]
    have hge : 1 ≤ r ^ 2 * (1 + u ^ 2) := one_le_mul_of_one_le_of_one_le hr2 h1u
    dsimp only
    simp only [mul_zero, add_zero, sub_zero]
    rw [radialPosProfile_of_ge hge, radialPosProfile_of_ge hr2]
  rw [radialDirIntegral_def, setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact radialIntegral_rpow_zero_eq_cPerp hr₀ γ

private lemma abs_sub_rpow_integral_Ioo {r γ : ℝ} (hr : 2 < r) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    IntegrableOn (fun u : ℝ ↦ |1 - u| ^ (-γ)) (Ioo (1 - 1 / r) (1 + 1 / r)) ∧
      ∫ u in Ioo (1 - 1 / r) (1 + 1 / r), |1 - u| ^ (-γ) = 2 * (1 / r) ^ (1 - γ) / (1 - γ) := by
  have hr₀ : 0 < r := by linarith
  have h1r : 0 < 1 / r := one_div_pos.mpr hr₀
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ₁
  have hbase : IntervalIntegrable (fun t : ℝ ↦ t ^ (-γ)) volume 0 (1 / r) :=
    intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / r) (by linarith)
  have hL_int : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (-γ)) volume (1 - 1 / r) 1 := by
    simpa [sub_sub_cancel, sub_self] using hbase.symm.comp_sub_left 1
  have hR_int : IntervalIntegrable (fun u : ℝ ↦ (u - 1) ^ (-γ)) volume 1 (1 + 1 / r) := by
    simpa [sub_self, add_comm] using hbase.comp_sub_right 1
  have hL_ion : IntegrableOn (fun u : ℝ ↦ |1 - u| ^ (-γ)) (Ioo (1 - 1 / r) 1) :=
    (hL_int.1.mono_set Ioo_subset_Ioc_self).congr_fun
      (fun u hu ↦ by dsimp only; rw [abs_of_pos (sub_pos.2 hu.2)]) measurableSet_Ioo
  have hR_ion : IntegrableOn (fun u : ℝ ↦ |1 - u| ^ (-γ)) (Ioo 1 (1 + 1 / r)) :=
    (hR_int.1.mono_set Ioo_subset_Ioc_self).congr_fun
      (fun u hu ↦ by dsimp only; rw [abs_sub_comm, abs_of_pos (sub_pos.2 hu.1)]) measurableSet_Ioo
  have hsplit : (Ioo (1 - 1 / r) (1 + 1 / r) : Set ℝ) =ᵐ[volume]
      (Ioo (1 - 1 / r) 1 ∪ Ioo 1 (1 + 1 / r) : Set ℝ) := by
    have hne : ∀ᵐ (u : ℝ) ∂volume, u ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with u hu
    constructor
    · intro h
      rcases lt_or_gt_of_ne hu with hlt | hgt
      · exact Or.inl ⟨h.1, hlt⟩
      · exact Or.inr ⟨hgt, h.2⟩
    · rintro (h | h)
      · exact ⟨h.1, h.2.trans (by linarith)⟩
      · exact ⟨(by linarith : 1 - 1 / r < 1).trans h.1, h.2⟩
  have hint_all : IntegrableOn (fun u : ℝ ↦ |1 - u| ^ (-γ)) (Ioo (1 - 1 / r) (1 + 1 / r)) :=
    (hL_ion.union hR_ion).congr_set_ae hsplit
  have hval_base : ∫ t in (0 : ℝ)..(1 / r), t ^ (-γ) = (1 / r) ^ (1 - γ) / (1 - γ) := by
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -γ)), show -γ + 1 = 1 - γ by ring,
      Real.zero_rpow h1γ.ne', sub_zero]
  have hL_val : ∫ u in Ioo (1 - 1 / r) 1, |1 - u| ^ (-γ) = (1 / r) ^ (1 - γ) / (1 - γ) := by
    have hL_eq : ∫ u in Ioo (1 - 1 / r) 1, |1 - u| ^ (-γ) =
        ∫ u in Ioo (1 - 1 / r) 1, (1 - u) ^ (-γ) :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [abs_of_pos (sub_pos.2 hu.2)]
    rw [hL_eq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_left (fun t ↦ t ^ (-γ)) 1,
      sub_self, sub_sub_cancel, hval_base]
  have hR_val : ∫ u in Ioo 1 (1 + 1 / r), |1 - u| ^ (-γ) = (1 / r) ^ (1 - γ) / (1 - γ) := by
    have hR_eq : ∫ u in Ioo 1 (1 + 1 / r), |1 - u| ^ (-γ) =
        ∫ u in Ioo 1 (1 + 1 / r), (u - 1) ^ (-γ) :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [abs_sub_comm, abs_of_pos (sub_pos.2 hu.1)]
    rw [hR_eq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_right (fun t ↦ t ^ (-γ)) 1,
      sub_self, add_sub_cancel_left, hval_base]
  have hdisj : Disjoint (Ioo (1 - 1 / r) 1) (Ioo 1 (1 + 1 / r)) :=
    disjoint_left.2 fun _ h1 h2 ↦ lt_asymm h1.2 h2.1
  refine ⟨hint_all, ?_⟩
  rw [setIntegral_congr_set hsplit, setIntegral_union hdisj measurableSet_Ioo hL_ion hR_ion,
    hL_val, hR_val]
  ring

private lemma radialDirIntegral_one_err {s γ r : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (hr : 2 < r) :
    |radialDirIntegral s (radialPosProfile 1 γ) r 1 - cHatPos s γ * r ^ (-γ - 2 * s)| ≤
      (fracConst s * (2 : ℝ) ^ (1 + 2 * s) *
        (2 * radialPosProfile 1 γ 0 + 2 / (1 - γ))) * r ^ (-1 - 2 * s) := by
  have hr₀ : 0 < r := by linarith
  have h1r : 0 < 1 / r := one_div_pos.mpr hr₀
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ₁
  let g := radialPosProfile 1 γ
  let f₁ : ℝ → ℝ := fun u ↦ (g (r ^ 2 * (1 + u ^ 2 + 2 * u * 1)) +
    g (r ^ 2 * (1 + u ^ 2 - 2 * u * 1)) - 2 * g (r ^ 2)) / u ^ (1 + 2 * s)
  let f₂ : ℝ → ℝ := fun u ↦ ((r ^ 2 * (1 + u ^ 2 + 2 * u * 1)) ^ (-γ / 2) +
    (r ^ 2 * (1 + u ^ 2 - 2 * u * 1)) ^ (-γ / 2) - 2 * (r ^ 2) ^ (-γ / 2)) / u ^ (1 + 2 * s)
  have hf₁_int : IntegrableOn f₁ (Ioi 0) :=
    integrableOn_radialDirIntegral hs₀ hs₁ hr₀ (θ := 1) ⟨by norm_num, le_rfl⟩
      ((contDiff_radialPosProfile one_pos).of_le (by norm_num))
      (growth_of_memGrowthSpaceOn_radial (N := 1) le_rfl
        (memGrowthSpace_radialPosFun hs₀ one_pos hγ₀))
  have hf₂_eq : EqOn f₂ (fun u : ℝ ↦
      r ^ (-γ) * (((1 + u) ^ (-γ) + |1 - u| ^ (-γ) - 2) / u ^ (1 + 2 * s))) (Ioi 0) := by
    intro u (hu : 0 < u)
    have hpow_sq : ∀ {a : ℝ}, 0 ≤ a → (r ^ 2 * a ^ 2) ^ (-γ / 2) = r ^ (-γ) * a ^ (-γ) :=
      fun {a} ha ↦ by
        rw [show r ^ 2 * a ^ 2 = (r * a) ^ 2 by ring, ← Real.rpow_natCast (r * a) 2,
          ← Real.rpow_mul (mul_nonneg hr₀.le ha), show ((2 : ℕ) : ℝ) * (-γ / 2) = -γ by ring,
          Real.mul_rpow hr₀.le ha]
    have h1 : (r ^ 2 * (1 + u ^ 2 + 2 * u * 1)) ^ (-γ / 2) = r ^ (-γ) * (1 + u) ^ (-γ) := by
      rw [show 1 + u ^ 2 + 2 * u * 1 = (1 + u) ^ 2 by ring]
      exact hpow_sq (by linarith)
    have h2 : (r ^ 2 * (1 + u ^ 2 - 2 * u * 1)) ^ (-γ / 2) = r ^ (-γ) * |1 - u| ^ (-γ) := by
      rw [show 1 + u ^ 2 - 2 * u * 1 = |1 - u| ^ 2 by rw [sq_abs]; ring]
      exact hpow_sq (abs_nonneg _)
    have h3 : (r ^ 2) ^ (-γ / 2) = r ^ (-γ) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr₀.le]
      congr 1; push_cast; ring
    dsimp only [f₂]
    rw [h1, h2, h3]
    ring
  have hf₂_int : IntegrableOn f₂ (Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_cHatPos hs₀ hs₁ (by linarith) hγ₁).const_mul (r ^ (-γ)))
      (fun u hu ↦ (hf₂_eq hu).symm) measurableSet_Ioi
  let d : ℝ → ℝ := fun u ↦ f₁ u - f₂ u
  have hd_int : IntegrableOn d (Ioi 0) := hf₁_int.sub hf₂_int
  have hval_diff : radialDirIntegral s g r 1 - cHatPos s γ * r ^ (-γ - 2 * s) =
      fracConst s * r ^ (-2 * s) * ∫ u in Ioi (0 : ℝ), d u := by
    rw [radialDirIntegral_def, ← radialIntegral_rpow_one_eq_cHatPos hr₀ γ]
    have h1 : ∫ u in Ioi (0 : ℝ), (g (r ^ 2 * (1 + u ^ 2 + 2 * u * 1)) +
        g (r ^ 2 * (1 + u ^ 2 - 2 * u * 1)) - 2 * g (r ^ 2)) / u ^ (1 + 2 * s) =
        ∫ u in Ioi (0 : ℝ), f₁ u := rfl
    have h2 : ∫ τ in Ioi (0 : ℝ), ((r ^ 2 * (1 + τ ^ 2 + 2 * τ * 1)) ^ (-γ / 2) +
        (r ^ 2 * (1 + τ ^ 2 - 2 * τ * 1)) ^ (-γ / 2) - 2 * (r ^ 2) ^ (-γ / 2)) /
        τ ^ (1 + 2 * s) = ∫ u in Ioi (0 : ℝ), f₂ u := rfl
    rw [h1, h2, ← mul_sub, ← integral_sub hf₁_int hf₂_int]
  have hd_eq : ∀ u ∈ Ioi (0 : ℝ),
      d u = (g (r ^ 2 * (1 - u) ^ 2) - (r ^ 2 * (1 - u) ^ 2) ^ (-γ / 2)) / u ^ (1 + 2 * s) :=
    fun u (_ : 0 < u) ↦ by
      have hr2 : 1 ≤ r ^ 2 := by nlinarith
      have hplus : 1 ≤ r ^ 2 * (1 + u ^ 2 + 2 * u * 1) := by nlinarith
      dsimp only [d, f₁, f₂, g]
      rw [radialPosProfile_of_ge hplus, radialPosProfile_of_ge hr2,
        show 1 + u ^ 2 - 2 * u * 1 = (1 - u) ^ 2 by ring]
      ring
  have hd_zero : ∀ u ∈ Ioi (0 : ℝ) \ Ioo (1 - 1 / r) (1 + 1 / r), d u = 0 := by
    rintro u ⟨hu0, hu_nmem⟩
    rw [hd_eq u hu0]
    have hge1 : 1 ≤ r ^ 2 * (1 - u) ^ 2 := by
      have hle : 1 / r ≤ |1 - u| := by
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hu_nmem
        rcases hu_nmem with h | h
        · rw [abs_of_nonneg (by linarith [h1r])]; linarith
        · rw [abs_sub_comm, abs_of_nonneg (by linarith [h1r])]; linarith
      have h1 : 1 ≤ r * |1 - u| := by
        calc (1 : ℝ) = r * (1 / r) := (mul_one_div_cancel hr₀.ne').symm
          _ ≤ r * |1 - u| := mul_le_mul_of_nonneg_left hle hr₀.le
      nlinarith [sq_abs (1 - u)]
    dsimp only [g]
    rw [radialPosProfile_of_ge hge1, sub_self, zero_div]
  have hIoo_sub : Ioo (1 - 1 / r) (1 + 1 / r) ⊆ Ioi (0 : ℝ) := fun u hu ↦
    lt_trans (by
      have : 1 / r < 1 := (div_lt_one hr₀).2 (by linarith)
      linarith) hu.1
  have hint_eq : ∫ u in Ioi (0 : ℝ), d u = ∫ u in Ioo (1 - 1 / r) (1 + 1 / r), d u := by
    have hunion :
        Ioi (0 : ℝ) = Ioo (1 - 1 / r) (1 + 1 / r) ∪ (Ioi 0 \ Ioo (1 - 1 / r) (1 + 1 / r)) :=
      (union_sdiff_cancel hIoo_sub).symm
    conv_lhs => rw [hunion]
    rw [setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioi.diff measurableSet_Ioo)
      (hd_int.mono_set hIoo_sub) (hd_int.mono_set sdiff_subset),
      setIntegral_eq_zero_of_forall_eq_zero hd_zero, add_zero]
  obtain ⟨habs_int, habs_val⟩ := abs_sub_rpow_integral_Ioo hr hγ₀ hγ₁
  have hbd_int : IntegrableOn
      (fun u : ℝ ↦ (2 : ℝ) ^ (1 + 2 * s) * (g 0 + r ^ (-γ) * |1 - u| ^ (-γ)))
      (Ioo (1 - 1 / r) (1 + 1 / r)) :=
    ((continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self).add
      (habs_int.const_mul (r ^ (-γ)))).const_mul _
  have hnorm_le : |∫ u in Ioo (1 - 1 / r) (1 + 1 / r), d u| ≤
      (2 : ℝ) ^ (1 + 2 * s) * (2 * g 0 + 2 / (1 - γ)) * r⁻¹ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∫ u in Ioo (1 - 1 / r) (1 + 1 / r), ‖d u‖ ≤
        ∫ u in Ioo (1 - 1 / r) (1 + 1 / r),
          (2 : ℝ) ^ (1 + 2 * s) * (g 0 + r ^ (-γ) * |1 - u| ^ (-γ)) := by
      refine setIntegral_mono_on (hd_int.mono_set hIoo_sub).norm hbd_int measurableSet_Ioo
        fun u hu ↦ ?_
      have hu_half : 1 / 2 < u := by
        have : 1 / r < 1 / 2 := (one_div_lt_one_div hr₀ zero_lt_two).2 hr
        linarith [hu.1]
      have hu0 : 0 < u := lt_trans (by norm_num) hu_half
      have hden_le : (u ^ (1 + 2 * s))⁻¹ ≤ (2 : ℝ) ^ (1 + 2 * s) := by
        rw [← Real.rpow_neg hu0.le, show (2 : ℝ) ^ (1 + 2 * s) = (2⁻¹ : ℝ) ^ (-(1 + 2 * s)) by
          rw [Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
      have hg_bd : |g (r ^ 2 * (1 - u) ^ 2)| ≤ g 0 := by
        rw [abs_of_pos (radialPosProfile_pos one_pos hγ₀ _)]
        exact (strictAnti_radialPosProfile one_pos hγ₀).antitone (by positivity)
      have hrpow_eq : (r ^ 2 * (1 - u) ^ 2) ^ (-γ / 2) = r ^ (-γ) * |1 - u| ^ (-γ) := by
        rw [show r ^ 2 * (1 - u) ^ 2 = (r * |1 - u|) ^ 2 by rw [mul_pow, sq_abs],
          ← Real.rpow_natCast (r * |1 - u|) 2,
          ← Real.rpow_mul (mul_nonneg hr₀.le (abs_nonneg _)),
          show ((2 : ℕ) : ℝ) * (-γ / 2) = -γ by ring, Real.mul_rpow hr₀.le (abs_nonneg _)]
      rw [Real.norm_eq_abs, hd_eq u hu0, abs_div, abs_of_pos (Real.rpow_pos_of_pos hu0 _),
        div_eq_mul_inv, mul_comm _ (u ^ (1 + 2 * s))⁻¹]
      refine mul_le_mul hden_le ?_ (abs_nonneg _) (by positivity)
      refine (abs_sub _ _).trans ?_
      rw [hrpow_eq, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr₀.le _) (Real.rpow_nonneg
        (abs_nonneg _) _))]
      exact add_le_add hg_bd le_rfl
    have heval : ∫ u in Ioo (1 - 1 / r) (1 + 1 / r),
        (2 : ℝ) ^ (1 + 2 * s) * (g 0 + r ^ (-γ) * |1 - u| ^ (-γ)) =
        (2 : ℝ) ^ (1 + 2 * s) * (2 * g 0 + 2 / (1 - γ)) * r⁻¹ := by
      rw [integral_const_mul,
        integral_add (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (habs_int.const_mul (r ^ (-γ))), integral_const_mul, habs_val]
      have hlen : ∫ _ in Ioo (1 - 1 / r) (1 + 1 / r), g 0 = (2 * g 0) * r⁻¹ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]
        rw [show (1 + 1 / r) - (1 - 1 / r) = 2 * r⁻¹ by rw [one_div]; ring]
        ring
      have hrpow_mul : r ^ (-γ) * (2 * (1 / r) ^ (1 - γ) / (1 - γ)) = (2 / (1 - γ)) * r⁻¹ := by
        rw [one_div, Real.inv_rpow hr₀.le, ← Real.rpow_neg hr₀.le,
          show -(1 - γ) = γ - 1 by ring]
        calc r ^ (-γ) * (2 * r ^ (γ - 1) / (1 - γ))
            = (2 / (1 - γ)) * (r ^ (-γ) * r ^ (γ - 1)) := by ring
          _ = (2 / (1 - γ)) * r ^ (-γ + (γ - 1)) := by rw [← Real.rpow_add hr₀]
          _ = (2 / (1 - γ)) * r⁻¹ := by rw [show -γ + (γ - 1) = -1 by ring, Real.rpow_neg_one]
      rw [hlen, hrpow_mul]
      ring
    exact hpt.trans_eq heval
  rw [hval_diff, hint_eq, abs_mul, abs_of_nonneg (mul_nonneg (fracConst_pos hs₀ hs₁).le
    (Real.rpow_nonneg hr₀.le _))]
  refine (mul_le_mul_of_nonneg_left hnorm_le (mul_nonneg (fracConst_pos hs₀ hs₁).le
    (Real.rpow_nonneg hr₀.le _))).trans_eq ?_
  have hrpow_neg : r ^ (-2 * s) * r⁻¹ = r ^ (-1 - 2 * s) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hr₀]
    congr 1; ring
  calc fracConst s * r ^ (-2 * s) * ((2 : ℝ) ^ (1 + 2 * s) * (2 * g 0 + 2 / (1 - γ)) * r⁻¹)
      = fracConst s * (2 : ℝ) ^ (1 + 2 * s) * (2 * g 0 + 2 / (1 - γ)) * (r ^ (-2 * s) * r⁻¹) := by
        ring
    _ = fracConst s * (2 : ℝ) ^ (1 + 2 * s) * (2 * g 0 + 2 / (1 - γ)) * r ^ (-1 - 2 * s) := by
        rw [hrpow_neg]

private lemma openProblem2_outer_bound {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N) {s p γ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hc_neg : cTrunc k s γ < 0)
    (hp_eq : 1 + 2 * s / γ = p) :
    ∃ R₁ : ℝ, 2 < R₁ ∧ ∀ x : EuclideanSpace ℝ (Fin N), R₁ ≤ ‖x‖ →
      truncFracOpMax k s (radialPosFun (N := N) 1 γ) x ≤
        (cTrunc k s γ / 2) * (radialPosFun (N := N) 1 γ x) ^ p := by
  let g := radialPosProfile 1 γ
  let v := radialPosFun (N := N) 1 γ
  let C_err : ℝ := fracConst s * (2 : ℝ) ^ (1 + 2 * s) * (2 * g 0 + 2 / (1 - γ))
  have hC_nn : 0 ≤ C_err := by
    have hg0 : 0 < g 0 := radialPosProfile_pos one_pos hγ₀ 0
    have h1γ : 0 < 1 - γ := sub_pos.2 hγ₁
    have hfc : 0 < fracConst s := fracConst_pos hs₀ hs₁
    positivity
  have hlim : Tendsto (fun R : ℝ ↦ C_err * R ^ (γ - 1)) atTop (𝓝 0) := by
    have h := ((_root_.tendsto_rpow_neg_atTop (show 0 < 1 - γ by linarith)).const_mul C_err)
    simpa [mul_zero, show -(1 - γ) = γ - 1 by ring] using h
  have hneg2 : 0 < (-cTrunc k s γ) / 2 := by linarith
  obtain ⟨R₁, hR₁_bd, hR₁_gt⟩ :=
    ((hlim.eventually (eventually_le_nhds hneg2)).and (eventually_gt_atTop (2 : ℝ))).exists
  refine ⟨R₁, hR₁_gt, fun x hxR₁ ↦ ?_⟩
  have hxn2 : 2 < ‖x‖ := hR₁_gt.trans_le hxR₁
  have hx0 : 0 < ‖x‖ := by linarith
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.1 hx0.ne'
  have hx1 : 1 ≤ ‖x‖ ^ 2 := by nlinarith
  have hv_mem : MemGrowthSpaceOn s (Set.univ : Set (EuclideanSpace ℝ (Fin N))) v :=
    MemGrowthSpaceOn.of_bounded hs₀ Set.univ
      (contDiff_radialPosFun (N := N) one_pos (γ := γ)).continuous.measurable fun y ↦ by
        rw [abs_of_pos (radialPosFun_pos one_pos hγ₀ y), radialPosFun_def]
        exact (strictAnti_radialPosProfile one_pos hγ₀).antitone (sq_nonneg _)
  have hmax := truncFracOpMax_radial hk₀ hkN hs₀ hs₁
    ((contDiff_radialPosProfile one_pos).of_le (by norm_num))
    (convexOn_radialPosProfile one_pos hγ₀)
    (convexOn_deriv_deriv_radialPosProfile one_pos hγ₀) hv_mem (mem_univ x) hx_ne
  have h0 := radialDirIntegral_zero_radialPosProfile (s := s) (γ := γ) (by linarith : 1 < ‖x‖)
  have h1 := (abs_le.1 (radialDirIntegral_one_err hs₀ hs₁ hγ₀ hγ₁ hxn2)).2
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hk₀)
  have herr_le : C_err * ‖x‖ ^ (-1 - 2 * s) ≤ (-cTrunc k s γ / 2) * ‖x‖ ^ (-γ - 2 * s) := by
    have hpow_le : ‖x‖ ^ (γ - 1) ≤ R₁ ^ (γ - 1) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hxR₁ (by linarith)
    have hpow_eq : ‖x‖ ^ (-1 - 2 * s) = ‖x‖ ^ (γ - 1) * ‖x‖ ^ (-γ - 2 * s) := by
      rw [← Real.rpow_add hx0]
      congr 1; ring
    rw [hpow_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hpow_le hC_nn).trans hR₁_bd)
      (Real.rpow_nonneg hx0.le _)
  have hvp : (v x) ^ p = ‖x‖ ^ (-γ - 2 * s) := by
    have hgp : -γ * p = -γ - 2 * s := by
      rw [← hp_eq]
      field_simp [hγ₀.ne']
      ring
    dsimp only [v]
    rw [radialPosFun_eq_norm_rpow hx1, ← Real.rpow_mul hx0.le, hgp]
  have hcalc : truncFracOpMax k s v x ≤
      cHatPos s γ * ‖x‖ ^ (-γ - 2 * s) + C_err * ‖x‖ ^ (-1 - 2 * s) +
        ((k : ℝ) - 1) * (cPerp s γ * ‖x‖ ^ (-γ - 2 * s)) := by
    have hv_eq : v = fun z ↦ radialPosProfile 1 γ (‖z‖ ^ 2) := by
      ext z; dsimp only [v]; rw [radialPosFun_def]
    rw [hv_eq, hmax, h0]
    nlinarith
  rw [cTrunc_def] at herr_le ⊢
  rw [hvp]
  linarith

private lemma openProblem2_inner_bound {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N) {s γ R₁ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hγ₀ : 0 < γ) (hR₁ : 2 < R₁)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_mem : MemGrowthSpace s ψ)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ halfSpacePos N) (hx₀_lt : ‖x₀‖ < R₁)
    (hψ_eq : ψ x₀ = R₁ ^ (-γ))
    (hψ_le_const : ∀ y, ψ y ≤ R₁ ^ (-γ))
    (hψ_le_v : ∀ y, ψ y ≤ radialPosFun (N := N) 1 γ y)
    {r₀ M₀ : ℝ} (hqψ : HasQuadDiffAt ψ x₀ r₀ M₀) :
    let T : ℝ := (2 ^ (1 / γ) + 1) * R₁
    let B₀ : ℝ := fracConst s * T * ((1 / 2) * R₁ ^ (-γ)) / (2 * T) ^ (1 + 2 * s)
    truncFracOpMax k s ψ x₀ ≤ -B₀ := by
  intro T B₀
  have hR₁_pos : 0 < R₁ := by linarith
  have h2pow : (1 : ℝ) < 2 ^ (1 / γ) :=
    Real.one_lt_rpow one_lt_two (one_div_pos.2 hγ₀)
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hT_gt : 2 * R₁ < T := by dsimp [T]; nlinarith
  have hT_gt1 : 1 < T := by linarith
  refine truncFracOpMax_le hkN fun ξ ↦ ?_
  have hdir_nonpos : ∀ i : Fin k, dirFracOp s (frameVec ξ i) ψ x₀ ≤ 0 := fun i ↦ by
    rw [dirFracOp_def]
    refine mul_nonpos_of_nonneg_of_nonpos (fracConst_pos hs₀ hs₁).le ?_
    rw [← neg_nonneg, ← integral_neg]
    refine setIntegral_nonneg measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
    rw [neg_nonneg, secondDiffIntegrand_def]
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith [hψ_le_const (x₀ + τ • frameVec ξ i), hψ_le_const (x₀ - τ • frameVec ξ i),
        hψ_eq]) (Real.rpow_nonneg hτ.le _)
  let i₀ : Fin k := ⟨0, hk₀⟩
  let e := frameVec ξ i₀
  have he_norm : ‖e‖ = 1 := norm_frameVec ξ i₀
  have hsum_le_e : frameSumOp s ξ ψ x₀ ≤ dirFracOp s e ψ x₀ := by
    rw [frameSumOp_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    exact add_le_of_nonpos_right (Finset.sum_nonpos fun i _ ↦ hdir_nonpos i)
  have hint_e : IntegrableOn (secondDiffIntegrand s e ψ x₀) (Ioi 0) :=
    integrableOn_secondDiffIntegrand hs₀ hs₁ hψ_mem hx₀ hqψ he_norm
  have hsplit1 := integral_Ioi_split hT_pos.le hint_e
  have hsplit2 := integral_Ioi_split (by linarith : T ≤ 2 * T)
    (hint_e.mono_set (Ioi_subset_Ioi hT_pos.le))
  have hneg_Ioo0 : ∫ τ in Ioo 0 T, secondDiffIntegrand s e ψ x₀ τ ≤ 0 := by
    rw [← neg_nonneg, ← integral_neg]
    refine setIntegral_nonneg measurableSet_Ioo fun τ hτ ↦ ?_
    rw [neg_nonneg, secondDiffIntegrand_def]
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith [hψ_le_const (x₀ + τ • e), hψ_le_const (x₀ - τ • e), hψ_eq])
      (Real.rpow_nonneg hτ.1.le _)
  have hneg_Ioi2T : ∫ τ in Ioi (2 * T), secondDiffIntegrand s e ψ x₀ τ ≤ 0 := by
    rw [← neg_nonneg, ← integral_neg]
    refine setIntegral_nonneg measurableSet_Ioi fun τ (hτ : 2 * T < τ) ↦ ?_
    have hτ0 : 0 < τ := by linarith
    rw [neg_nonneg, secondDiffIntegrand_def]
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith [hψ_le_const (x₀ + τ • e), hψ_le_const (x₀ - τ • e), hψ_eq])
      (Real.rpow_nonneg hτ0.le _)
  let K : ℝ := ((1 / 2) * R₁ ^ (-γ)) / (2 * T) ^ (1 + 2 * s)
  have hK_pos : 0 < K := by positivity
  have hmid : ∫ τ in Ioo T (2 * T), secondDiffIntegrand s e ψ x₀ τ ≤ -(T * K) := by
    have hpt : ∀ τ ∈ Ioo T (2 * T), secondDiffIntegrand s e ψ x₀ τ ≤ -K := fun τ hτ ↦ by
      have hτ0 : 0 < τ := hT_pos.trans hτ.1
      have hnorm_ge : 2 ^ (1 / γ) * R₁ ≤ ‖x₀ + τ • e‖ := by
        have h1 : ‖τ • e‖ - ‖x₀‖ ≤ ‖x₀ + τ • e‖ := by
          have := norm_sub_le (x₀ + τ • e) x₀
          rw [add_sub_cancel_left] at this
          linarith
        have hτe : ‖τ • e‖ = τ := by
          rw [norm_smul, Real.norm_of_nonneg hτ0.le, he_norm, mul_one]
        have hTR : T - R₁ = 2 ^ (1 / γ) * R₁ := by dsimp [T]; ring
        linarith [hτ.1]
      have hnorm1 : 1 ≤ ‖x₀ + τ • e‖ ^ 2 := by
        have : 2 < ‖x₀ + τ • e‖ := by nlinarith
        nlinarith
      have hv_bd : radialPosFun (N := N) 1 γ (x₀ + τ • e) ≤ (1 / 2) * R₁ ^ (-γ) := by
        rw [radialPosFun_eq_norm_rpow hnorm1]
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_ge (by linarith)).trans_eq ?_
        rw [Real.mul_rpow (by positivity) hR₁_pos.le, ← Real.rpow_mul (by norm_num),
          mul_neg, one_div_mul_cancel hγ₀.ne', Real.rpow_neg_one, one_div]
      have hnum : ψ (x₀ + τ • e) + ψ (x₀ - τ • e) - 2 * ψ x₀ ≤ -((1 / 2) * R₁ ^ (-γ)) := by
        linarith [hψ_le_v (x₀ + τ • e), hψ_le_const (x₀ - τ • e), hψ_eq]
      have hτ_pow_le : τ ^ (1 + 2 * s) ≤ (2 * T) ^ (1 + 2 * s) :=
        Real.rpow_le_rpow hτ0.le hτ.2.le (by positivity)
      rw [secondDiffIntegrand_def]
      calc (ψ (x₀ + τ • e) + ψ (x₀ - τ • e) - 2 * ψ x₀) / τ ^ (1 + 2 * s)
          ≤ (-((1 / 2) * R₁ ^ (-γ))) / τ ^ (1 + 2 * s) :=
            div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hτ0.le _)
        _ = -(((1 / 2) * R₁ ^ (-γ)) / τ ^ (1 + 2 * s)) := neg_div _ _
        _ ≤ -(((1 / 2) * R₁ ^ (-γ)) / (2 * T) ^ (1 + 2 * s)) :=
            neg_le_neg (div_le_div_of_nonneg_left (by positivity)
              (Real.rpow_pos_of_pos hτ0 _) hτ_pow_le)
    have hmono := setIntegral_mono_on (hint_e.mono_set (Ioo_subset_Ioi_self.trans
        (Ioi_subset_Ioi hT_pos.le)))
        (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo hpt
    have heval : ∫ _ in Ioo T (2 * T), (-K) = -(T * K) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith),
        show 2 * T - T = T by ring]
      ring
    exact hmono.trans_eq heval
  have hdir_le : dirFracOp s e ψ x₀ ≤ -B₀ := by
    rw [dirFracOp_def]
    have hint_le : ∫ τ in Ioi (0 : ℝ), secondDiffIntegrand s e ψ x₀ τ ≤ -(T * K) := by
      linarith
    calc fracConst s * ∫ τ in Ioi (0 : ℝ), secondDiffIntegrand s e ψ x₀ τ
        ≤ fracConst s * (-(T * K)) := mul_le_mul_of_nonneg_left hint_le (fracConst_pos hs₀ hs₁).le
      _ = -B₀ := by dsimp [B₀, K]; ring
  exact hsum_le_e.trans hdir_le

/-- Open Problem 2 upper bound construction (`main.tex:289-293`): for $1 \le k \le N$, $N \ge 2$,
$s \in (0, 1)$ ($s < 1/2$ when $k = 1$), and $p > 1 + 2s / \bar\gamma(k, s)$, there exists a
bounded positive viscosity supersolution $u$ of $\mathcal{I}^+_k u + u^p = 0$ in $\mathbb{R}^N_+$
vanishing outside $\mathbb{R}^N_+$ that is lower semicontinuous on $\mathbb{R}^N$ and continuous
on $\mathbb{R}^N_+$. -/
theorem openProblem2_supersol {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N) (_hN : 2 ≤ N)
    {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hk1 : k = 1 → s < 1 / 2)
    (hp : 1 + 2 * s / gammaBar k s < p) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      LowerSemicontinuous u ∧ ContinuousOn u (halfSpacePos N) ∧
      (∃ M : ℝ, ∀ x, |u x| ≤ M) ∧ HasPosHalfSpaceSupersol N (.max k) s p u := by
  obtain ⟨hgb_mem, _, hgb_neg, _⟩ := gammaBar_spec hk₀ hs₀ hs₁ hk1
  have hp1 : 1 < p := lt_of_le_of_lt
    (by linarith [div_pos (by linarith : 0 < 2 * s) hgb_mem.1]) hp
  set γ : ℝ := 2 * s / (p - 1)
  have hγ₀ : 0 < γ := div_pos (by linarith) (sub_pos.2 hp1)
  have hγ_gb : γ < gammaBar k s := by
    rw [div_lt_iff₀ (sub_pos.2 hp1), ← div_lt_iff₀' hgb_mem.1]
    linarith
  have hγ₁ : γ < 1 := hγ_gb.trans hgb_mem.2
  have hc_neg : cTrunc k s γ < 0 := hgb_neg γ ⟨hγ₀, hγ_gb⟩
  have hp_eq : 1 + 2 * s / γ = p := by
    dsimp only [γ]
    field_simp [hs₀.ne', (sub_pos.2 hp1).ne']
    ring
  obtain ⟨R₁, hR₁_gt, houter⟩ :=
    openProblem2_outer_bound hk₀ hkN hs₀ hs₁ hγ₀ hγ₁ hc_neg hp_eq
  have hR₁_pos : 0 < R₁ := by linarith
  let v : EuclideanSpace ℝ (Fin N) → ℝ := radialPosFun (N := N) 1 γ
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ min (R₁ ^ (-γ)) (v x)
  let u₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    by classical exact if x ∈ halfSpacePos N then w x else 0
  have hv_cont : Continuous v := (contDiff_radialPosFun (N := N) one_pos (γ := γ)).continuous
  have hw_cont : Continuous w := continuous_const.min hv_cont
  have hw_pos : ∀ x, 0 < w x := fun x ↦
    lt_min (Real.rpow_pos_of_pos hR₁_pos _) (radialPosFun_pos one_pos hγ₀ x)
  have hw_le_const : ∀ x, w x ≤ R₁ ^ (-γ) := fun x ↦ min_le_left _ _
  have hw_le_v : ∀ x, w x ≤ v x := fun x ↦ min_le_right _ _
  have hu₀_nn : ∀ x, 0 ≤ u₀ x := fun x ↦ by
    classical
    dsimp only [u₀]
    split_ifs
    · exact (hw_pos x).le
    · exact le_rfl
  have hu₀_le_const : ∀ x, u₀ x ≤ R₁ ^ (-γ) := fun x ↦ by
    classical
    dsimp only [u₀]
    split_ifs
    · exact hw_le_const x
    · exact (Real.rpow_pos_of_pos hR₁_pos _).le
  have hu₀_le_v : ∀ x, u₀ x ≤ v x := fun x ↦ by
    classical
    dsimp only [u₀]
    split_ifs
    · exact hw_le_v x
    · exact (radialPosFun_pos one_pos hγ₀ x).le
  have hu₀_of_mem : ∀ {x}, x ∈ halfSpacePos N → u₀ x = w x := fun {x} hx ↦ by
    classical exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hu₀_of_notMem : ∀ {x}, x ∉ halfSpacePos N → u₀ x = 0 := fun {x} hx ↦ by
    classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hu₀_lsc : LowerSemicontinuous u₀ := lowerSemicontinuous_iff_isOpen_preimage.2 fun a ↦ by
    by_cases ha : a < 0
    · rw [show u₀ ⁻¹' Ioi a = univ from eq_univ_of_forall fun x ↦ lt_of_lt_of_le ha (hu₀_nn x)]
      exact isOpen_univ
    · rw [show u₀ ⁻¹' Ioi a = halfSpacePos N ∩ {x | a < w x} by
        ext x; simp only [mem_preimage, mem_Ioi, mem_inter_iff, mem_ofPred_eq]
        constructor
        · intro hx
          by_cases hm : x ∈ halfSpacePos N
          · exact ⟨hm, by rwa [hu₀_of_mem hm] at hx⟩
          · rw [hu₀_of_notMem hm] at hx; linarith
        · rintro ⟨hm, hx⟩
          rwa [hu₀_of_mem hm]]
      exact (isOpen_halfSpacePos N).inter (isOpen_lt continuous_const hw_cont)
  have hu₀_contOn : ContinuousOn u₀ (halfSpacePos N) :=
    hw_cont.continuousOn.congr fun _ hx ↦ hu₀_of_mem hx
  have hu₀_meas : Measurable u₀ := by
    rw [show u₀ = Set.indicator (halfSpacePos N) w by
      ext x; by_cases hx : x ∈ halfSpacePos N
      · rw [hu₀_of_mem hx, Set.indicator_of_mem hx]
      · rw [hu₀_of_notMem hx, Set.indicator_of_notMem hx]]
    exact hw_cont.measurable.indicator (isOpen_halfSpacePos N).measurableSet
  have hu₀_mem : MemGrowthSpace s u₀ :=
    MemGrowthSpaceOn.of_bounded hs₀ (halfSpacePos N) hu₀_meas
      fun x ↦ by rw [abs_of_nonneg (hu₀_nn x)]; exact hu₀_le_const x
  let T : ℝ := (2 ^ (1 / γ) + 1) * R₁
  let B₀ : ℝ := fracConst s * T * ((1 / 2) * R₁ ^ (-γ)) / (2 * T) ^ (1 + 2 * s)
  have hT_pos : 0 < T := by
    have : 0 < (2 : ℝ) ^ (1 / γ) := Real.rpow_pos_of_pos zero_lt_two _
    dsimp [T]; positivity
  have hB₀_pos : 0 < B₀ := by
    have : 0 < fracConst s := fracConst_pos hs₀ hs₁
    have : 0 < R₁ ^ (-γ) := Real.rpow_pos_of_pos hR₁_pos _
    dsimp [B₀]; positivity
  let α₀ : ℝ := min ((-cTrunc k s γ) / 2) (B₀ / (R₁ ^ (-γ)) ^ p)
  have hα₀_pos : 0 < α₀ := lt_min (by linarith) (div_pos hB₀_pos (Real.rpow_pos_of_pos
    (Real.rpow_pos_of_pos hR₁_pos _) _))
  have hu₀_visc : ∀ x₀ ∈ halfSpacePos N, ∀ r > 0, Metric.ball x₀ r ⊆ halfSpacePos N →
      ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r) →
      φ x₀ = u₀ x₀ → (∀ x ∈ Metric.ball x₀ r, φ x ≤ u₀ x) →
      truncFracOp (.max k) s (patchOnBall u₀ φ x₀ r) x₀ + α₀ * (u₀ x₀) ^ p ≤ 0 := by
    intro x₀ hx₀ r hr _ φ hφ hφ0 hφle
    let ψ := patchOnBall u₀ φ x₀ r
    have hψ_mem : MemGrowthSpace s ψ := hu₀_mem.patchOnBall hr hφ.continuousOn
    have hψ_at : ContDiffAt ℝ 2 ψ x₀ :=
      ((hφ.contDiffWithinAt (mem_closedBall_self hr.le)).contDiffAt
        (mem_nhds_iff.2 ⟨r, hr, ball_subset_closedBall⟩)).congr_of_eventuallyEq
        (Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self hr))
          fun _ hy ↦ patchOnBall_of_mem u₀ φ hy)
    obtain ⟨r₀, M₀, hqψ⟩ := hasQuadDiffAt_of_contDiffAt hψ_at
    have hψ_le_u₀ : ∀ y, ψ y ≤ u₀ y := fun y ↦ by
      dsimp only [ψ]
      by_cases hy : y ∈ Metric.ball x₀ r
      · exact (patchOnBall_of_mem u₀ φ hy).trans_le (hφle y hy)
      · exact (patchOnBall_of_notMem u₀ φ hy).le
    have hψ_x₀ : ψ x₀ = u₀ x₀ := by
      dsimp only [ψ]; rw [patchOnBall_of_mem u₀ φ (mem_ball_self hr), hφ0]
    rw [truncFracOp_max]
    by_cases hx₀_norm : R₁ ≤ ‖x₀‖
    · have hv_le_R₁ : v x₀ ≤ R₁ ^ (-γ) := by
        have hx1 : 1 ≤ ‖x₀‖ ^ 2 := by nlinarith
        dsimp only [v]
        rw [radialPosFun_eq_norm_rpow hx1]
        exact Real.rpow_le_rpow_of_nonpos hR₁_pos hx₀_norm (by linarith)
      have hu₀_eq_v : u₀ x₀ = v x₀ := by
        rw [hu₀_of_mem hx₀]; exact min_eq_right hv_le_R₁
      have hv_mem : MemGrowthSpace s v := memGrowthSpace_radialPosFun hs₀ one_pos hγ₀
      obtain ⟨_, _, hqv⟩ := hasQuadDiffAt_of_contDiffAt
        ((contDiff_radialPosFun (N := N) one_pos (γ := γ)).of_le (by norm_num)).contDiffAt
      have hmono := truncFracOp_mono_at (.max k) hkN hs₀ hs₁ hψ_mem hv_mem hx₀ hqψ hqv
        (fun y ↦ (hψ_le_u₀ y).trans (hu₀_le_v y)) (hψ_x₀.trans hu₀_eq_v)
      rw [truncFracOp_max, truncFracOp_max] at hmono
      dsimp only [ψ, v] at hmono hu₀_eq_v
      have h_out := (houter x₀ hx₀_norm).trans_eq (by rw [← hu₀_eq_v])
      have hα_le : α₀ * (u₀ x₀) ^ p ≤ ((-cTrunc k s γ) / 2) * (u₀ x₀) ^ p :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (hu₀_nn x₀) _)
      linarith
    · rw [not_le] at hx₀_norm
      have hR₁_lt_v : R₁ ^ (-γ) < v x₀ := by
        have hx2 : ‖x₀‖ ^ 2 < R₁ ^ 2 := by nlinarith [norm_nonneg x₀]
        have hprof := strictAnti_radialPosProfile one_pos hγ₀ hx2
        have hR₁_sq : (1 : ℝ) ≤ R₁ ^ 2 := by nlinarith
        have hR₁_eq : radialPosProfile 1 γ (R₁ ^ 2) = R₁ ^ (-γ) := by
          rw [radialPosProfile_of_ge hR₁_sq, ← Real.rpow_natCast R₁ 2,
            ← Real.rpow_mul hR₁_pos.le]
          congr 1; push_cast; ring
        rwa [hR₁_eq, ← radialPosFun_def] at hprof
      have hu₀_eq_R₁ : u₀ x₀ = R₁ ^ (-γ) := by
        rw [hu₀_of_mem hx₀]; exact min_eq_left hR₁_lt_v.le
      have h_in := openProblem2_inner_bound hk₀ hkN hs₀ hs₁ hγ₀ hR₁_gt hψ_mem hx₀ hx₀_norm
        (hψ_x₀.trans hu₀_eq_R₁) (fun y ↦ (hψ_le_u₀ y).trans (hu₀_le_const y))
        (fun y ↦ (hψ_le_u₀ y).trans (hu₀_le_v y)) hqψ
      have hα_le : α₀ * (u₀ x₀) ^ p ≤ B₀ := by
        rw [hu₀_eq_R₁]
        have h1 := mul_le_mul_of_nonneg_right
          (min_le_right ((-cTrunc k s γ) / 2) (B₀ / (R₁ ^ (-γ)) ^ p))
          (Real.rpow_nonneg (Real.rpow_pos_of_pos hR₁_pos (-γ)).le p)
        rwa [div_mul_cancel₀ _
          (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hR₁_pos (-γ)) p).ne'] at h1
      linarith
  let ε : ℝ := α₀ ^ (1 / (p - 1))
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hα₀_pos _
  let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ε * u₀ x
  have hu_lsc : LowerSemicontinuous u := lowerSemicontinuous_iff_isOpen_preimage.2 fun a ↦ by
    rw [show u ⁻¹' Ioi a = u₀ ⁻¹' Ioi (a / ε) by
      ext x; simp only [mem_preimage, mem_Ioi, u]
      exact (div_lt_iff₀' hε_pos).symm]
    exact lowerSemicontinuous_iff_isOpen_preimage.1 hu₀_lsc (a / ε)
  refine ⟨u, hu_lsc, continuousOn_const.mul hu₀_contOn,
    ⟨ε * R₁ ^ (-γ), fun x ↦ by
      dsimp only [u]
      rw [abs_mul, abs_of_pos hε_pos, abs_of_nonneg (hu₀_nn x)]
      exact mul_le_mul_of_nonneg_left (hu₀_le_const x) hε_pos.le⟩,
    ⟨⟨by simpa only [u, Pi.smul_def, smul_eq_mul] using hu₀_mem.smul ε,
      hu_lsc.lowerSemicontinuousOn _, ?_⟩,
      fun x _ ↦ mul_nonneg hε_pos.le (hu₀_nn x)⟩,
    fun x hx ↦ by dsimp only [u]; rw [hu₀_of_notMem hx, mul_zero],
    fun x hx ↦ by
      dsimp only [u]; rw [hu₀_of_mem hx]; exact mul_pos hε_pos (hw_pos x)⟩
  intro x₀ hx₀ r hr hball φ₀ hφ₀ hφ0_eq hφ0_le
  let ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ε⁻¹ * φ₀ y
  have hpatch_eq : patchOnBall u φ₀ x₀ r = fun y ↦ ε * patchOnBall u₀ ψ₀ x₀ r y := by
    ext y
    by_cases hy : y ∈ Metric.ball x₀ r
    · rw [patchOnBall_of_mem u φ₀ hy, patchOnBall_of_mem u₀ ψ₀ hy]
      dsimp only [ψ₀]; rw [mul_inv_cancel_left₀ hε_pos.ne']
    · rw [patchOnBall_of_notMem u φ₀ hy, patchOnBall_of_notMem u₀ ψ₀ hy]
  have hscale : (ε * u₀ x₀) ^ p = ε * α₀ * (u₀ x₀) ^ p := by
    rw [Real.mul_rpow hε_pos.le (hu₀_nn x₀),
      show ε ^ p = ε * ε ^ (p - 1) by
        conv_lhs => rw [show p = 1 + (p - 1) by ring]; rw [Real.rpow_add hε_pos, Real.rpow_one],
      show ε ^ (p - 1) = α₀ by
        dsimp only [ε]; rw [← Real.rpow_mul hα₀_pos.le,
          one_div_mul_cancel (sub_pos.2 hp1).ne', Real.rpow_one]]
  change truncFracOp (.max k) s (patchOnBall u φ₀ x₀ r) x₀ + (ε * u₀ x₀) ^ p ≤ 0
  rw [hpatch_eq, truncFracOp_smul_nonneg (.max k) hkN hε_pos.le (patchOnBall u₀ ψ₀ x₀ r) x₀,
    hscale]
  have hineq := hu₀_visc x₀ hx₀ r hr hball ψ₀ (hφ₀.const_smul ε⁻¹)
    (by dsimp only [ψ₀, u] at hφ0_eq ⊢; rw [hφ0_eq, inv_mul_cancel_left₀ hε_pos.ne'])
    fun x hx ↦ by dsimp only [ψ₀]; rw [inv_mul_le_iff₀ hε_pos]; exact hφ0_le x hx
  nlinarith [mul_le_mul_of_nonneg_left hineq hε_pos.le]

/-- Open Problem 2 upper bound on $p^*(N, \mathcal{I}^+_k, s)$ (`main.tex:289-293`):
$p^*(N, \mathcal{I}^+_k, s) \le 1 + 2s / \bar\gamma(k, s)$. -/
theorem pStar_max_upper {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N) (hN : 2 ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hk1 : k = 1 → s < 1 / 2) :
    pStar N (.max k) s ≤ ((1 + 2 * s / gammaBar k s : ℝ) : EReal) := by
  have hN0 : 0 < N := by omega
  have hgb_pos : 0 < gammaBar k s := (gammaBar_spec hk₀ hs₀ hs₁ hk1).1.1
  rw [pStar_def]
  refine sInf_coe_le_of_Ioi_subset fun p hp ↦ ?_
  have hp1 : 1 < p := lt_of_le_of_lt
    (by linarith [div_pos (by linarith : 0 < 2 * s) hgb_pos]) hp
  obtain ⟨u, _, _, _, hu⟩ := openProblem2_supersol hk₀ hkN hN hs₀ hs₁ hk1 hp
  exact ⟨hp1, u, hu.hasNontrivial hN0⟩

/-- Combined scheme-table and Open Problem 2 bounds:
$p^*(N, \mathcal{I}^+_k, s) \in [1 + 2s / (\bar\gamma(k, s) + 1),\, 1 + 2s / \bar\gamma(k, s)]$. -/
theorem pStar_max_mem_Icc {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N) (hN : 2 ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hk1 : k = 1 → s < 1 / 2) :
    pStar N (.max k) s ∈
      Set.Icc ((1 + 2 * s / (gammaBar k s + 1) : ℝ) : EReal)
        ((1 + 2 * s / gammaBar k s : ℝ) : EReal) :=
  ⟨pStar_max_lower_of_lt hk₀ hkN hN hs₀ hs₁ hk1, pStar_max_upper hk₀ hkN hN hs₀ hs₁ hk1⟩

end OpenProblem2

end Papers.arxiv_2501_08657

end
