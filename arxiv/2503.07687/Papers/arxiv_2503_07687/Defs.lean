module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Axel Roques, Samuel Gruffaz, Kyurae Kim,
   Alain Oliviero-Durmus, Laurent Oudre, "Personalized Convolutional Dictionary Learning of
   Physiological Time Series", arXiv:2503.07687 (v1), https://arxiv.org/abs/2503.07687. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions for Personalized Convolutional Dictionary Learning

Shared notations, multivariate linear convolution, non-overlapping subpart extraction, the
Convolutional Dictionary Learning (CDL) and Personalized CDL (PerCDL) objectives, and the
structural and boundedness assumptions for the theoretical guarantees.

## Main declarations

- `Papers.«arxiv-2503.07687».l0Norm`: $\ell_0$ support cardinality of a discrete sequence via
  `EuclideanSpace.l0Norm`.
- `Papers.«arxiv-2503.07687».linConv`: multivariate linear convolution of scalar activations with a
  vector-valued atom.
- `Papers.«arxiv-2503.07687».extractSubpart`,
  `Papers.«arxiv-2503.07687».extractSubpart_linConv_of_nonOverlapping`,
  `Papers.«arxiv-2503.07687».extractSubpart_sum_linConv_of_nonOverlapping`,
  `Papers.«arxiv-2503.07687».extractSubpart_sum_linConv_add_noise_of_nonOverlapping_one`:
  non-overlapping window extraction from single-atom and multi-atom convolutions (noiseless and
  noisy mixed-effect decomposition).
- `Papers.«arxiv-2503.07687».cdlObjective`, `Papers.«arxiv-2503.07687».perCdlObjective`: CDL and
  PerCDL penalized reconstruction objectives.
- `Papers.«arxiv-2503.07687».IsNonnegActivations`, `Papers.«arxiv-2503.07687».IsUnitNormDictionary`:
  feasibility constraints on activations and dictionary atoms.
- `Papers.«arxiv-2503.07687».gramAt`, `Papers.«arxiv-2503.07687».expectedGram`,
  `Papers.«arxiv-2503.07687».IsStructureLaw`,
  `Papers.«arxiv-2503.07687».IsStructureLaw.integrable_gramAt_norm`: population Gram matrix
  $\mathbb{E}_{\mathcal{P}}[\mathcal{L}(a)^\top \mathcal{L}(a)]$, norm integrability, and
  positive-definiteness assumption.
- `Papers.«arxiv-2503.07687».BoundedObsCounts`: bounded positive per-subject observation counts
  $1 \le p_s \le C$.

## Source correspondence

From `main.tex` (`arXiv:2503.07687v1`):
- Section 2 (`\label{sec:methodology}`): $\ell_0$/$\ell_2$ norms, linear convolution, CDL
  (`\label{eq:cdl}`), PerCDL (`\label{eq:PerCDL}`), and non-overlapping subpart decomposition
  (`\label{eq:mixed_effect}`).
- Section 2.5 (`\label{sec:theory}`): `\label{assumption:structure}` and
  `\label{assumption:nb_observations}`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2503_07687

/-! ### Norms and Multivariate Linear Convolution -/

section NormsAndConv

/-- The $\ell_0$-norm of a discrete real sequence, counting nonzero entries via
`EuclideanSpace.l0Norm`. -/
noncomputable def l0Norm {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℕ :=
  EuclideanSpace.l0Norm (WithLp.toLp 2 u)

lemma l0Norm_def {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    l0Norm u = EuclideanSpace.l0Norm (WithLp.toLp 2 u) := by
  rfl

lemma l0Norm_eq_card {ι : Type*} [Fintype ι] (u : ι → ℝ)
    [DecidablePred fun t : ι ↦ u t ≠ 0] :
    l0Norm u = (Finset.univ.filter fun t ↦ u t ≠ 0).card := by
  simpa only [l0Norm_def] using EuclideanSpace.l0Norm_def (WithLp.toLp 2 u)

@[simp]
lemma l0Norm_zero {ι : Type*} [Fintype ι] : l0Norm (0 : ι → ℝ) = 0 := by
  rw [l0Norm_def]
  exact EuclideanSpace.l0Norm_zero

lemma l0Norm_le_card {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    l0Norm u ≤ Fintype.card ι :=
  EuclideanSpace.l0Norm_le_card (WithLp.toLp 2 u)

theorem l0Norm_eq_zero_iff {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    l0Norm u = 0 ↔ u = 0 := by
  rw [l0Norm_def, EuclideanSpace.l0Norm_eq_zero_iff]
  exact ⟨fun h ↦ funext fun i ↦ congrArg (fun x : EuclideanSpace ℝ ι ↦ x i) h,
    fun h ↦ h ▸ rfl⟩

theorem l0Norm_pos_of_ne_zero {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : u ≠ 0) :
    0 < l0Norm u :=
  EuclideanSpace.l0Norm_pos_of_ne_zero fun h ↦
    hu (funext fun i ↦ congrArg (fun x : EuclideanSpace ℝ ι ↦ x i) h)

theorem l0Norm_smul_of_ne_zero {ι : Type*} [Fintype ι] {c : ℝ} (hc : c ≠ 0) (u : ι → ℝ) :
    l0Norm (c • u) = l0Norm u :=
  EuclideanSpace.l0Norm_smul_of_ne_zero hc (WithLp.toLp 2 u)

lemma norm_sq_euclideanSpace_prod {N P : ℕ} (x : EuclideanSpace ℝ (Fin N × Fin P)) :
    ‖x‖ ^ 2 = ∑ m : Fin N, ∑ p : Fin P, x (m, p) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs]
  exact Fintype.sum_prod_type fun mp : Fin N × Fin P ↦ x mp ^ 2

/-- Multivariate linear convolution `z * y` of a scalar activation sequence
`z : Fin (N - L + 1) → ℝ` with an atom `y : EuclideanSpace ℝ (Fin L × Fin P)`, producing a
signal in `EuclideanSpace ℝ (Fin N × Fin P)` with zero-padding outside the valid range. -/
noncomputable def linConv {N L P : ℕ} (z : Fin (N - L + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin L × Fin P)) : EuclideanSpace ℝ (Fin N × Fin P) :=
  WithLp.toLp 2 fun mp : Fin N × Fin P ↦
    ∑ l : Fin L,
      (if h : l.1 ≤ mp.1.1 ∧ mp.1.1 - l.1 < N - L + 1 then
        z ⟨mp.1.1 - l.1, h.2⟩
      else 0) * y (l, mp.2)

lemma linConv_def {N L P : ℕ} (z : Fin (N - L + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin L × Fin P)) :
    linConv z y = WithLp.toLp 2 fun mp : Fin N × Fin P ↦
      ∑ l : Fin L,
        (if h : l.1 ≤ mp.1.1 ∧ mp.1.1 - l.1 < N - L + 1 then
          z ⟨mp.1.1 - l.1, h.2⟩
        else 0) * y (l, mp.2) := by
  rfl

@[simp]
lemma linConv_apply {N L P : ℕ} (z : Fin (N - L + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin L × Fin P)) (m : Fin N) (p : Fin P) :
    linConv z y (m, p) =
      ∑ l : Fin L,
        (if h : l.1 ≤ m.1 ∧ m.1 - l.1 < N - L + 1 then
          z ⟨m.1 - l.1, h.2⟩
        else 0) * y (l, p) := by
  rfl

lemma linConv_zero_left {N L P : ℕ} (y : EuclideanSpace ℝ (Fin L × Fin P)) :
    linConv (0 : Fin (N - L + 1) → ℝ) y = 0 := by
  ext ⟨m, p⟩
  simp [linConv_apply]

lemma linConv_zero_right {N L P : ℕ} (z : Fin (N - L + 1) → ℝ) :
    linConv z (0 : EuclideanSpace ℝ (Fin L × Fin P)) = 0 := by
  ext ⟨m, p⟩
  simp [linConv_apply]

lemma linConv_add_left {N L P : ℕ} (z₁ z₂ : Fin (N - L + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin L × Fin P)) :
    linConv (z₁ + z₂) y = linConv z₁ y + linConv z₂ y := by
  ext ⟨m, p⟩
  simp only [linConv_apply, Pi.add_apply, PiLp.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs <;> ring

lemma linConv_add_right {N L P : ℕ} (z : Fin (N - L + 1) → ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin L × Fin P)) :
    linConv z (y₁ + y₂) = linConv z y₁ + linConv z y₂ := by
  ext ⟨m, p⟩
  simp only [linConv_apply, PiLp.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

lemma linConv_smul_left {N L P : ℕ} (c : ℝ) (z : Fin (N - L + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin L × Fin P)) :
    linConv (c • z) y = c • linConv z y := by
  ext ⟨m, p⟩
  simp only [linConv_apply, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs <;> ring

lemma linConv_smul_right {N L P : ℕ} (c : ℝ) (z : Fin (N - L + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin L × Fin P)) :
    linConv z (c • y) = c • linConv z y := by
  ext ⟨m, p⟩
  simp only [linConv_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Extract a length-`L` multivariate window starting at index `t` (`t + L ≤ N`) from a signal
`x : EuclideanSpace ℝ (Fin N × Fin P)`. -/
noncomputable def extractSubpart {N L P : ℕ} (x : EuclideanSpace ℝ (Fin N × Fin P))
    (t : ℕ) (ht : t + L ≤ N) : EuclideanSpace ℝ (Fin L × Fin P) :=
  WithLp.toLp 2 fun lp : Fin L × Fin P ↦ x (⟨t + lp.1.1, by omega⟩, lp.2)

lemma extractSubpart_def {N L P : ℕ} (x : EuclideanSpace ℝ (Fin N × Fin P))
    (t : ℕ) (ht : t + L ≤ N) :
    extractSubpart x t ht =
      WithLp.toLp 2 fun lp : Fin L × Fin P ↦ x (⟨t + lp.1.1, by omega⟩, lp.2) := by
  rfl

@[simp]
lemma extractSubpart_apply {N L P : ℕ} (x : EuclideanSpace ℝ (Fin N × Fin P))
    (t : ℕ) (ht : t + L ≤ N) (lp : Fin L × Fin P) :
    extractSubpart x t ht lp = x (⟨t + lp.1.1, by omega⟩, lp.2) := by
  rfl

lemma extractSubpart_add {N L P : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin N × Fin P))
    (t : ℕ) (ht : t + L ≤ N) :
    extractSubpart (x₁ + x₂) t ht = extractSubpart x₁ t ht + extractSubpart x₂ t ht := by
  ext ⟨l, p⟩
  simp [PiLp.add_apply]

lemma extractSubpart_smul {N L P : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin N × Fin P))
    (t : ℕ) (ht : t + L ≤ N) :
    extractSubpart (c • x) t ht = c • extractSubpart x t ht := by
  ext ⟨l, p⟩
  simp [PiLp.smul_apply]

lemma extractSubpart_sum {N L P : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin N × Fin P)) (t : ℕ) (ht : t + L ≤ N) :
    extractSubpart (∑ k ∈ s, f k) t ht = ∑ k ∈ s, extractSubpart (f k) t ht := by
  ext ⟨l, p⟩
  simp [extractSubpart_apply, WithLp.ofLp_sum, Finset.sum_apply]

lemma extractSubpart_linConv_eq_zero_of_disjoint {N L P : ℕ}
    (z : Fin (N - L + 1) → ℝ) (y : EuclideanSpace ℝ (Fin L × Fin P))
    (t₀ : ℕ) (ht₀ : t₀ + L ≤ N)
    (hdisj : ∀ i : Fin (N - L + 1), z i ≠ 0 → i.1 + L ≤ t₀ ∨ t₀ + L ≤ i.1) :
    extractSubpart (linConv z y) t₀ ht₀ = 0 := by
  ext ⟨l₀, p₀⟩
  simp only [extractSubpart_apply, linConv_apply, PiLp.zero_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  split_ifs with h
  · have hz0 : z ⟨t₀ + l₀.1 - l.1, h.2⟩ = 0 := by
      by_contra hz
      have hcases := hdisj ⟨t₀ + l₀.1 - l.1, h.2⟩ hz
      dsimp only at hcases
      omega
    simp [hz0]
  · simp

/-- Under non-overlapping length-`L` activation windows `{t j | j : Fin p}`, extracting window `t j`
from `linConv z y` isolates the single atom contribution `z ⟨t j, _⟩ • y`. -/
theorem extractSubpart_linConv_of_nonOverlapping {N L P p : ℕ}
    (z : Fin (N - L + 1) → ℝ) (y : EuclideanSpace ℝ (Fin L × Fin P))
    (t : Fin p → ℕ)
    (hdisj : ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ → t j₁ + L ≤ t j₂ ∨ t j₂ + L ≤ t j₁)
    (hsupp : ∀ i : Fin (N - L + 1), z i ≠ 0 → ∃ j : Fin p, t j = i.1)
    (j : Fin p) (hj : t j + L ≤ N) :
    extractSubpart (linConv z y) (t j) hj = z ⟨t j, by omega⟩ • y := by
  ext ⟨l₀, p₀⟩
  simp only [extractSubpart_apply, linConv_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single l₀]
  · split_ifs with h0
    · congr 2
      ext
      dsimp only
      omega
    · exfalso
      apply h0
      exact ⟨le_add_self, by omega⟩
  · intro l _ hl_ne
    split_ifs with h
    · have hz0 : z ⟨t j + l₀.1 - l.1, h.2⟩ = 0 := by
        by_contra hz
        obtain ⟨j', hj'⟩ := hsupp ⟨t j + l₀.1 - l.1, h.2⟩ hz
        dsimp only at hj'
        by_cases hj_eq : j' = j
        · subst hj_eq
          apply hl_ne
          ext
          omega
        · have hcases := hdisj j' j hj_eq
          omega
      simp [hz0]
    · simp
  · intro hmem
    exact absurd (Finset.mem_univ l₀) hmem

/-- Unit-activation specialization of `extractSubpart_linConv_of_nonOverlapping`. -/
theorem extractSubpart_linConv_of_nonOverlapping_one {N L P p : ℕ}
    (z : Fin (N - L + 1) → ℝ) (y : EuclideanSpace ℝ (Fin L × Fin P))
    (t : Fin p → ℕ)
    (hdisj : ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ → t j₁ + L ≤ t j₂ ∨ t j₂ + L ≤ t j₁)
    (hsupp : ∀ i : Fin (N - L + 1), z i ≠ 0 → ∃ j : Fin p, t j = i.1)
    (j : Fin p) (hj : t j + L ≤ N) (hz1 : z ⟨t j, by omega⟩ = 1) :
    extractSubpart (linConv z y) (t j) hj = y := by
  rw [extractSubpart_linConv_of_nonOverlapping z y t hdisj hsupp j hj, hz1, one_smul]

/-- Multi-atom non-overlapping subpart extraction: if `K` activation sequences `z k` are supported
on pairwise disjoint length-`L` windows `{t k j | j : Fin (p k)}`, extracting window `t k j`
from `∑ k', linConv (z k') (y k')` recovers `z k ⟨t k j, _⟩ • y k`. -/
theorem extractSubpart_sum_linConv_of_nonOverlapping {K N L P : ℕ}
    (p : Fin K → ℕ) (z : Fin K → Fin (N - L + 1) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin L × Fin P))
    (t : ∀ k : Fin K, Fin (p k) → ℕ)
    (hdisj : ∀ (k₁ : Fin K) (j₁ : Fin (p k₁)) (k₂ : Fin K) (j₂ : Fin (p k₂)),
      k₁ ≠ k₂ ∨ j₁.1 ≠ j₂.1 → t k₁ j₁ + L ≤ t k₂ j₂ ∨ t k₂ j₂ + L ≤ t k₁ j₁)
    (hsupp : ∀ (k : Fin K) (i : Fin (N - L + 1)), z k i ≠ 0 → ∃ j : Fin (p k), t k j = i.1)
    (k : Fin K) (j : Fin (p k)) (hkj : t k j + L ≤ N) :
    extractSubpart (∑ k' : Fin K, linConv (z k') (y k')) (t k j) hkj =
      z k ⟨t k j, by omega⟩ • y k := by
  rw [extractSubpart_sum, Finset.sum_eq_single k]
  · exact extractSubpart_linConv_of_nonOverlapping (z k) (y k) (t k)
      (fun j₁ j₂ hj_ne ↦ hdisj k j₁ k j₂ (Or.inr (Fin.val_ne_of_ne hj_ne))) (hsupp k) j hkj
  · intro k' _ hk'_ne
    refine extractSubpart_linConv_eq_zero_of_disjoint (z k') (y k') (t k j) hkj fun i hi ↦ ?_
    obtain ⟨j', hj'⟩ := hsupp k' i hi
    rw [← hj']
    exact hdisj k' j' k j (Or.inl hk'_ne)
  · intro hmem
    exact absurd (Finset.mem_univ k) hmem

/-- Unit-activation specialization of `extractSubpart_sum_linConv_of_nonOverlapping`. -/
theorem extractSubpart_sum_linConv_of_nonOverlapping_one {K N L P : ℕ}
    (p : Fin K → ℕ) (z : Fin K → Fin (N - L + 1) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin L × Fin P))
    (t : ∀ k : Fin K, Fin (p k) → ℕ)
    (hdisj : ∀ (k₁ : Fin K) (j₁ : Fin (p k₁)) (k₂ : Fin K) (j₂ : Fin (p k₂)),
      k₁ ≠ k₂ ∨ j₁.1 ≠ j₂.1 → t k₁ j₁ + L ≤ t k₂ j₂ ∨ t k₂ j₂ + L ≤ t k₁ j₁)
    (hsupp : ∀ (k : Fin K) (i : Fin (N - L + 1)), z k i ≠ 0 → ∃ j : Fin (p k), t k j = i.1)
    (k : Fin K) (j : Fin (p k)) (hkj : t k j + L ≤ N) (hz1 : z k ⟨t k j, by omega⟩ = 1) :
    extractSubpart (∑ k' : Fin K, linConv (z k') (y k')) (t k j) hkj = y k := by
  rw [extractSubpart_sum_linConv_of_nonOverlapping p z y t hdisj hsupp k j hkj, hz1, one_smul]

/-- Mixed-effect subpart decomposition (`eq:mixed_effect`): under non-overlapping unit activations,
extracting window `t k j` from `(∑ k', linConv (z k') (y k')) + eps` yields
`y k + extractSubpart eps (t k j) hkj`. -/
theorem extractSubpart_sum_linConv_add_noise_of_nonOverlapping_one {K N L P : ℕ}
    (p : Fin K → ℕ) (z : Fin K → Fin (N - L + 1) → ℝ)
    (y : Fin K → EuclideanSpace ℝ (Fin L × Fin P))
    (eps : EuclideanSpace ℝ (Fin N × Fin P))
    (t : ∀ k : Fin K, Fin (p k) → ℕ)
    (hdisj : ∀ (k₁ : Fin K) (j₁ : Fin (p k₁)) (k₂ : Fin K) (j₂ : Fin (p k₂)),
      k₁ ≠ k₂ ∨ j₁.1 ≠ j₂.1 → t k₁ j₁ + L ≤ t k₂ j₂ ∨ t k₂ j₂ + L ≤ t k₁ j₁)
    (hsupp : ∀ (k : Fin K) (i : Fin (N - L + 1)), z k i ≠ 0 → ∃ j : Fin (p k), t k j = i.1)
    (k : Fin K) (j : Fin (p k)) (hkj : t k j + L ≤ N) (hz1 : z k ⟨t k j, by omega⟩ = 1) :
    extractSubpart ((∑ k' : Fin K, linConv (z k') (y k')) + eps) (t k j) hkj =
      y k + extractSubpart eps (t k j) hkj := by
  rw [extractSubpart_add,
    extractSubpart_sum_linConv_of_nonOverlapping_one p z y t hdisj hsupp k j hkj hz1]

end NormsAndConv

/-! ### CDL and PerCDL Objectives -/

section Objectives

/-- Nonnegativity constraint on convolutional activations `Z`. -/
def IsNonnegActivations {S K M : ℕ} (Z : Fin S → Fin K → Fin M → ℝ) : Prop :=
  ∀ s k t, 0 ≤ Z s k t

lemma isNonnegActivations_def {S K M : ℕ} (Z : Fin S → Fin K → Fin M → ℝ) :
    IsNonnegActivations Z = ∀ s k t, 0 ≤ Z s k t := by
  rfl

@[simp]
lemma isNonnegActivations_iff {S K M : ℕ} {Z : Fin S → Fin K → Fin M → ℝ} :
    IsNonnegActivations Z ↔ ∀ s k t, 0 ≤ Z s k t := by
  rfl

/-- Unit $\ell_2$-norm constraint on dictionary atoms `Phi`. -/
def IsUnitNormDictionary {K L P : ℕ}
    (Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)) : Prop :=
  ∀ k, ‖Phi k‖ = 1

lemma isUnitNormDictionary_def {K L P : ℕ}
    (Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)) :
    IsUnitNormDictionary Phi = ∀ k, ‖Phi k‖ = 1 := by
  rfl

@[simp]
lemma isUnitNormDictionary_iff {K L P : ℕ}
    {Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)} :
    IsUnitNormDictionary Phi ↔ ∀ k, ‖Phi k‖ = 1 := by
  rfl

/-- The Convolutional Dictionary Learning (CDL) objective function. -/
noncomputable def cdlObjective {S K N L P : ℕ} (lam : ℝ)
    (X : Fin S → EuclideanSpace ℝ (Fin N × Fin P))
    (Z : Fin S → Fin K → Fin (N - L + 1) → ℝ)
    (Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)) : ℝ :=
  (∑ s : Fin S, ‖X s - ∑ k : Fin K, linConv (Z s k) (Phi k)‖ ^ 2) +
    lam * ∑ s : Fin S, ∑ k : Fin K, (l0Norm (Z s k) : ℝ)

lemma cdlObjective_def {S K N L P : ℕ} (lam : ℝ)
    (X : Fin S → EuclideanSpace ℝ (Fin N × Fin P))
    (Z : Fin S → Fin K → Fin (N - L + 1) → ℝ)
    (Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)) :
    cdlObjective lam X Z Phi =
      (∑ s : Fin S, ‖X s - ∑ k : Fin K, linConv (Z s k) (Phi k)‖ ^ 2) +
        lam * ∑ s : Fin S, ∑ k : Fin K, (l0Norm (Z s k) : ℝ) := by
  rfl

/-- The Personalized Convolutional Dictionary Learning (PerCDL) objective function with
transformation `f`. -/
noncomputable def perCdlObjective {S K N L P M : ℕ}
    (f : EuclideanSpace ℝ (Fin L × Fin P) → (Fin M → ℝ) → EuclideanSpace ℝ (Fin L × Fin P))
    (lam : ℝ)
    (X : Fin S → EuclideanSpace ℝ (Fin N × Fin P))
    (Z : Fin S → Fin K → Fin (N - L + 1) → ℝ)
    (Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P))
    (A : Fin S → Fin K → Fin M → ℝ) : ℝ :=
  (∑ s : Fin S, ‖X s - ∑ k : Fin K, linConv (Z s k) (f (Phi k) (A s k))‖ ^ 2) +
    lam * ∑ s : Fin S, ∑ k : Fin K, (l0Norm (Z s k) : ℝ)

lemma perCdlObjective_def {S K N L P M : ℕ}
    (f : EuclideanSpace ℝ (Fin L × Fin P) → (Fin M → ℝ) → EuclideanSpace ℝ (Fin L × Fin P))
    (lam : ℝ)
    (X : Fin S → EuclideanSpace ℝ (Fin N × Fin P))
    (Z : Fin S → Fin K → Fin (N - L + 1) → ℝ)
    (Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P))
    (A : Fin S → Fin K → Fin M → ℝ) :
    perCdlObjective f lam X Z Phi A =
      (∑ s : Fin S, ‖X s - ∑ k : Fin K, linConv (Z s k) (f (Phi k) (A s k))‖ ^ 2) +
        lam * ∑ s : Fin S, ∑ k : Fin K, (l0Norm (Z s k) : ℝ) := by
  rfl

lemma cdlObjective_nonneg {S K N L P : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (X : Fin S → EuclideanSpace ℝ (Fin N × Fin P))
    (Z : Fin S → Fin K → Fin (N - L + 1) → ℝ)
    (Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P)) :
    0 ≤ cdlObjective lam X Z Phi := by
  rw [cdlObjective_def]
  positivity

lemma perCdlObjective_nonneg {S K N L P M : ℕ}
    (f : EuclideanSpace ℝ (Fin L × Fin P) → (Fin M → ℝ) → EuclideanSpace ℝ (Fin L × Fin P))
    {lam : ℝ} (hlam : 0 ≤ lam)
    (X : Fin S → EuclideanSpace ℝ (Fin N × Fin P))
    (Z : Fin S → Fin K → Fin (N - L + 1) → ℝ)
    (Phi : Fin K → EuclideanSpace ℝ (Fin L × Fin P))
    (A : Fin S → Fin K → Fin M → ℝ) :
    0 ≤ perCdlObjective f lam X Z Phi A := by
  rw [perCdlObjective_def]
  positivity

end Objectives

/-! ### Statistical Model Assumptions -/

section Assumptions

/-- Single-observation Gram matrix $\mathcal{L}(a)^\top \mathcal{L}(a)$ for an operator family
`LOp : Θ → Matrix ι ι ℝ`. -/
def gramAt {Θ ι : Type*} [Fintype ι] (LOp : Θ → Matrix ι ι ℝ) (a : Θ) : Matrix ι ι ℝ :=
  (LOp a)ᵀ * LOp a

lemma gramAt_def {Θ ι : Type*} [Fintype ι] (LOp : Θ → Matrix ι ι ℝ) (a : Θ) :
    gramAt LOp a = (LOp a)ᵀ * LOp a := by
  rfl

@[simp]
lemma gramAt_apply {Θ ι : Type*} [Fintype ι] (LOp : Θ → Matrix ι ι ℝ) (a : Θ) (i j : ι) :
    gramAt LOp a i j = ∑ k : ι, LOp a k i * LOp a k j := by
  simp [gramAt_def, Matrix.mul_apply]

lemma gramAt_isSymm {Θ ι : Type*} [Fintype ι] (LOp : Θ → Matrix ι ι ℝ) (a : Θ) :
    (gramAt LOp a).IsSymm := by
  rw [Matrix.IsSymm, gramAt_def, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma gramAt_posSemidef {Θ ι : Type*} [Fintype ι] (LOp : Θ → Matrix ι ι ℝ) (a : Θ) :
    (gramAt LOp a).PosSemidef := by
  simpa only [gramAt_def] using Matrix.posSemidef_transpose_mul_self (LOp a)

/-- Entrywise expected Gram matrix
$\mathbb{E}_{\mathcal{P}}[\mathcal{L}(a)^\top \mathcal{L}(a)]$ under a measure `μ` on parameter
space `Θ`. -/
noncomputable def expectedGram {Θ ι : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (LOp : Θ → Matrix ι ι ℝ) [Fintype ι] : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ a, gramAt LOp a i j ∂μ

lemma expectedGram_def {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    (μ : Measure Θ) (LOp : Θ → Matrix ι ι ℝ) :
    expectedGram μ LOp = Matrix.of fun i j ↦ ∫ a, gramAt LOp a i j ∂μ := by
  rfl

@[simp]
lemma expectedGram_apply {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    (μ : Measure Θ) (LOp : Θ → Matrix ι ι ℝ) (i j : ι) :
    expectedGram μ LOp i j = ∫ a, gramAt LOp a i j ∂μ := by
  rfl

lemma expectedGram_isSymm {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    (μ : Measure Θ) (LOp : Θ → Matrix ι ι ℝ) :
    (expectedGram μ LOp).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, expectedGram_apply]
  refine integral_congr_ae (ae_of_all μ fun a ↦ ?_)
  exact congrArg (fun M : Matrix ι ι ℝ ↦ M i j) (gramAt_isSymm LOp a)

lemma expectedGram_isHermitian {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    (μ : Measure Θ) (LOp : Θ → Matrix ι ι ℝ) :
    (expectedGram μ LOp).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (expectedGram_isSymm μ LOp)

private lemma sum_quadForm_expectedGram {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    (μ : Measure Θ) (LOp : Θ → Matrix ι ι ℝ)
    (hint : ∀ i j : ι, Integrable (fun a ↦ gramAt LOp a i j) μ) (x : ι → ℝ) :
    (∑ i : ι, ∑ j : ι, x i * (expectedGram μ LOp i j * x j)) =
      ∫ a, (∑ i : ι, ∑ j : ι, x i * (gramAt LOp a i j * x j)) ∂μ := by
  have hint_term : ∀ i j : ι,
      Integrable (fun a ↦ x i * (gramAt LOp a i j * x j)) μ :=
    fun i j ↦ ((hint i j).mul_const (x j)).const_mul (x i)
  calc
    ∑ i : ι, ∑ j : ι, x i * (expectedGram μ LOp i j * x j)
        = ∑ i : ι, ∑ j : ι, ∫ a, x i * (gramAt LOp a i j * x j) ∂μ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [expectedGram_apply, ← integral_mul_const, ← integral_const_mul]
    _ = ∑ i : ι, ∫ a, (∑ j : ι, x i * (gramAt LOp a i j * x j)) ∂μ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (integral_finsetSum _ fun j _ ↦ hint_term i j).symm
    _ = ∫ a, (∑ i : ι, ∑ j : ι, x i * (gramAt LOp a i j * x j)) ∂μ :=
          (integral_finsetSum _ fun i _ ↦
            integrable_finsetSum _ fun j _ ↦ hint_term i j).symm

lemma expectedGram_posSemidef {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    (μ : Measure Θ) (LOp : Θ → Matrix ι ι ℝ)
    (hint : ∀ i j : ι, Integrable (fun a ↦ gramAt LOp a i j) μ) :
    (expectedGram μ LOp).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact expectedGram_isSymm μ LOp
  · have hdot_exp : star x ⬝ᵥ (expectedGram μ LOp *ᵥ x) =
        ∑ i : ι, ∑ j : ι, x i * (expectedGram μ LOp i j * x j) := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hdot_a : ∀ a : Θ, star x ⬝ᵥ (gramAt LOp a *ᵥ x) =
        ∑ i : ι, ∑ j : ι, x i * (gramAt LOp a i j * x j) := by
      intro a
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hquad : star x ⬝ᵥ (expectedGram μ LOp *ᵥ x) =
        ∫ a, star x ⬝ᵥ (gramAt LOp a *ᵥ x) ∂μ := by
      rw [hdot_exp, sum_quadForm_expectedGram μ LOp hint x]
      simp_rw [hdot_a]
    rw [hquad]
    refine integral_nonneg fun a ↦ ?_
    change 0 ≤ star x ⬝ᵥ (gramAt LOp a *ᵥ x)
    simpa only [star_trivial] using (gramAt_posSemidef LOp a).dotProduct_mulVec_nonneg x

lemma inner_expectedGram_toEuclideanLin {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    [DecidableEq ι] (μ : Measure Θ) (LOp : Θ → Matrix ι ι ℝ)
    (hint : ∀ i j : ι, Integrable (fun a ↦ gramAt LOp a i j) μ) (x : EuclideanSpace ℝ ι) :
    ⟪x, (expectedGram μ LOp).toEuclideanLin x⟫_ℝ =
      ∫ a, ‖(LOp a).toEuclideanLin x‖ ^ 2 ∂μ := by
  have hlin : ∀ (A : Matrix ι ι ℝ) (i : ι),
      (A.toEuclideanLin x) i = ∑ j : ι, A i j * x j := fun A i ↦ by
    simpa only [Matrix.toEuclideanCLM_apply] using Matrix.toEuclideanCLM_apply_apply A x i
  have hdot_exp : ⟪x, (expectedGram μ LOp).toEuclideanLin x⟫_ℝ =
      ∑ i : ι, ∑ j : ι, x i * (expectedGram μ LOp i j * x j) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.re_to_real, inner, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hlin, mul_comm, Finset.mul_sum]
  have hdot_a : ∀ a : Θ, ‖(LOp a).toEuclideanLin x‖ ^ 2 =
      ∑ i : ι, ∑ j : ι, x i * (gramAt LOp a i j * x j) := by
    intro a
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, hlin, gramAt_apply]
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hdot_exp, sum_quadForm_expectedGram μ LOp hint x]
  simp_rw [hdot_a]

/-- Standing structural hypothesis: `μ` is a probability distribution on `Θ`, the Gram matrix
`a ↦ (LOp a)ᵀ * LOp a` is entrywise `μ`-integrable, and its expectation `expectedGram μ LOp` is
symmetric positive definite. -/
def IsStructureLaw {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    (μ : Measure Θ) (LOp : Θ → Matrix ι ι ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    (∀ i j : ι, Integrable (fun a ↦ gramAt LOp a i j) μ) ∧
    (expectedGram μ LOp).PosDef

lemma isStructureLaw_def {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    (μ : Measure Θ) (LOp : Θ → Matrix ι ι ℝ) :
    IsStructureLaw μ LOp =
      (IsProbabilityMeasure μ ∧
        (∀ i j : ι, Integrable (fun a ↦ gramAt LOp a i j) μ) ∧
        (expectedGram μ LOp).PosDef) := by
  rfl

@[simp]
lemma isStructureLaw_iff {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    {μ : Measure Θ} {LOp : Θ → Matrix ι ι ℝ} :
    IsStructureLaw μ LOp ↔
      IsProbabilityMeasure μ ∧
        (∀ i j : ι, Integrable (fun a ↦ gramAt LOp a i j) μ) ∧
        (expectedGram μ LOp).PosDef := by
  rfl

/-- Under `IsStructureLaw μ LOp`, the entrywise $\ell_1$ matrix norm
`a ↦ ∑ i : ι, ∑ j : ι, ‖gramAt LOp a i j‖` (and hence `‖gramAt LOp a‖`) is `μ`-integrable,
matching $\mathbb{E}_{\mathcal{P}}(|\mathcal{L}(a)^\top \mathcal{L}(a)|) < \infty$ in
`assumption:structure`. -/
theorem IsStructureLaw.integrable_gramAt_norm {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    {μ : Measure Θ} {LOp : Θ → Matrix ι ι ℝ} (h : IsStructureLaw μ LOp) :
    Integrable (fun a ↦ ∑ i : ι, ∑ j : ι, ‖gramAt LOp a i j‖) μ :=
  integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (h.2.1 i j).norm

/-- Standing bounded-observations hypothesis: for every subject `s ≥ 1`, the observation count
`p s` satisfies `1 ≤ p s` and `(p s : ℝ) ≤ C`. -/
def BoundedObsCounts (p : ℕ → ℕ) (C : ℝ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → 1 ≤ p s ∧ (p s : ℝ) ≤ C

lemma boundedObsCounts_def (p : ℕ → ℕ) (C : ℝ) :
    BoundedObsCounts p C = ∀ s : ℕ, 1 ≤ s → 1 ≤ p s ∧ (p s : ℝ) ≤ C := by
  rfl

@[simp]
lemma boundedObsCounts_iff {p : ℕ → ℕ} {C : ℝ} :
    BoundedObsCounts p C ↔ ∀ s : ℕ, 1 ≤ s → 1 ≤ p s ∧ (p s : ℝ) ≤ C := by
  rfl

end Assumptions

end Papers.arxiv_2503_07687
