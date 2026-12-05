module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Extensions of Operator-Valued
   Kernels on $\mathbb{F}^{+}_{d}$", arXiv:2510.10935v3, https://arxiv.org/abs/2510.10935v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10935.Preliminaries
public import PaperLib.Analysis.CompletelyMonotone.HausdorffMoment
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# The $d = 1$ Hausdorff Moment Kernel and Truncated Extensions

This module formalizes the $d = 1$ connection between the operator-valued kernel extension
framework on $\mathbb{F}^{+}_{d}$ and the classical truncated Hausdorff moment problem on $[0, 1]$
from James Tian's preprint *Extensions of Operator-Valued Kernels on $\mathbb{F}^{+}_{d}$*
(`arXiv:2510.10935v3`):

* Identification of the one-generator free monoid $\mathbb{F}^{+}_{1}$ (`FreeWord 1`) with
  $\mathbb{N}$ via word length (`freeWordOneEquivNat`) and with `Multiplicative ℕ`
  (`freeWordOneMulEquiv`), identifying $\Lambda_N$ with $\{0, \dots, N\}$.
* The Hausdorff moment kernel $K(\alpha, \beta) = s_{|\alpha|+|\beta|} I_H$ associated with a
  finite Borel measure $\mu$ on $[0, 1]$ (`hausdorffMoment`, `hausdorffKernel`), its shifted
  kernel identity (`shiftedKernel_hausdorffKernel`), and complete monotonicity of its moment
  sequence (`hausdorffMoment_alternating_sum_nonneg`).
* Global and truncated positive definiteness and shift dominance for the Hausdorff moment kernel
  (`hausdorffKernel_isPosDefKernel`, `hausdorffKernel_isShiftDominated`,
  `hausdorffKernel_isPosDefKernelOn_ballWords`, `hausdorffKernel_isShiftDominatedOn_interiorWords`).
* Failure of the converse at $d = 1$, $N = 2$, $H = \mathbb{C}$ (`nonHankelCounterexample`): an
  explicit scalar kernel that is globally positive definite and globally shift-dominated (hence
  admissible on $\Lambda_2$ and $\Lambda_1$), yet fails both the Hankel property on $\Lambda_2$
  and the Hausdorff inequality on $\Lambda_1$, so neither it nor any interior or boundary
  extension arises from a Hausdorff moment measure.
* Concrete $L^2(\mu)$ realization when a measure $\mu$ exists (`mulCoordOp`, `hausdorffEmbed`):
  multiplication by $x$ on $L^2(\mu)$ is a bounded, positive, self-adjoint contraction $T$, and
  $W^{\ast} T^{|\alpha|} (T^{|\beta|})^{\ast} W = K(\alpha, \beta)$ for $W c = c \cdot 1$.

## Main declarations

* `Papers.arxiv_2510_10935.freeWordOneEquivNat`,
  `Papers.arxiv_2510_10935.freeWordOneMulEquiv`
* `Papers.arxiv_2510_10935.hausdorffMoment`,
  `Papers.arxiv_2510_10935.hausdorffKernel`,
  `Papers.arxiv_2510_10935.shiftedKernel_hausdorffKernel`
* `Papers.arxiv_2510_10935.hausdorffKernel_isPosDefKernel`,
  `Papers.arxiv_2510_10935.hausdorffKernel_isShiftDominated`,
  `Papers.arxiv_2510_10935.hausdorffKernel_isPosDefKernelOn_ballWords`,
  `Papers.arxiv_2510_10935.hausdorffKernel_isShiftDominatedOn_interiorWords`
* `Papers.arxiv_2510_10935.nonHankelCounterexample`,
  `Papers.arxiv_2510_10935.nonHankelCounterexample_isPosDefKernelOn_ballWords`,
  `Papers.arxiv_2510_10935.nonHankelCounterexample_isShiftDominatedOn_interiorWords`,
  `Papers.arxiv_2510_10935.nonHankelCounterexample_not_hankel_on_ballWords`,
  `Papers.arxiv_2510_10935.nonHankelCounterexample_not_hausdorff_interiorExtension`
* `Papers.arxiv_2510_10935.mulCoordOp`,
  `Papers.arxiv_2510_10935.hausdorffEmbed`,
  `Papers.arxiv_2510_10935.hausdorffKernel_eq_adjoint_embed_comp_mulCoordOp`
* `hausdorffMoment_isCompletelyMonotoneSeq`,
  `exists_measure_and_selfAdjoint_contraction_of_completelyMonotone_hankel`,
  `exists_measure_boundaryExtension_of_completelyMonotone_hankel`

## Source correspondence

* Section 3 of `arXiv:2510.10935v3`:
  - Remark 3.3:
    `freeWordOneEquivNat`, `freeWordOneMulEquiv`, `hausdorffMoment`, `hausdorffKernel`,
    `hausdorffMoment_alternating_sum_nonneg`, `nonHankelCounterexample`, `mulCoordOp`,
    `hausdorffEmbed`, `hausdorffKernel_eq_adjoint_embed_comp_mulCoordOp`,
    `hausdorffMoment_isCompletelyMonotoneSeq`,
    `exists_measure_and_selfAdjoint_contraction_of_completelyMonotone_hankel`, and
    `exists_measure_boundaryExtension_of_completelyMonotone_hankel`.
  - Lemma 3.4:
    `hausdorffKernel_isPosDefKernel`, `hausdorffKernel_isShiftDominated`,
    `hausdorffKernel_isPosDefKernelOn_ballWords`,
    `hausdorffKernel_isShiftDominatedOn_interiorWords`.
-/

@[expose] public section

namespace Papers.arxiv_2510_10935

open InnerProductSpace ContinuousLinearMap MeasureTheory
open scoped ComplexOrder ComplexConjugate InnerProduct

/-! ### Identification of $\mathbb{F}^{+}_{1}$ with $\mathbb{N}$ -/

section FreeWordOne

/-- Canonical equivalence between the single-generator free monoid $\mathbb{F}^{+}_{1}$ and
$\mathbb{N}$ via word length. -/
def freeWordOneEquivNat : FreeWord 1 ≃ ℕ where
  toFun := wordLength
  invFun n := FreeMonoid.ofList (List.replicate n (0 : Fin 1))
  left_inv α := by
    ext1
    simp only [wordLength_def]
    exact (List.eq_replicate_iff.mpr ⟨rfl, fun i _ ↦ Fin.eq_zero i⟩).symm
  right_inv n := by
    simp [wordLength_def]

lemma freeWordOneEquivNat_def (α : FreeWord 1) :
    freeWordOneEquivNat α = wordLength α :=
  rfl

@[simp, grind =]
theorem freeWordOneEquivNat_apply (α : FreeWord 1) :
    freeWordOneEquivNat α = wordLength α :=
  rfl

lemma freeWordOneEquivNat_symm_apply (n : ℕ) :
    freeWordOneEquivNat.symm n = FreeMonoid.ofList (List.replicate n (0 : Fin 1)) :=
  rfl

theorem freeWordOneEquivNat_one :
    freeWordOneEquivNat (1 : FreeWord 1) = 0 :=
  rfl

theorem freeWordOneEquivNat_of (i : Fin 1) :
    freeWordOneEquivNat (FreeMonoid.of i) = 1 :=
  rfl

theorem freeWordOneEquivNat_mul (α β : FreeWord 1) :
    freeWordOneEquivNat (α * β) = freeWordOneEquivNat α + freeWordOneEquivNat β :=
  wordLength_mul α β

theorem freeWordOneEquivNat_mul_of (α : FreeWord 1) (i : Fin 1) :
    freeWordOneEquivNat (α * FreeMonoid.of i) = freeWordOneEquivNat α + 1 :=
  wordLength_mul_of α i

@[simp]
theorem freeWordOneEquivNat_symm_zero :
    freeWordOneEquivNat.symm 0 = (1 : FreeWord 1) :=
  rfl

@[simp]
theorem freeWordOneEquivNat_symm_one :
    freeWordOneEquivNat.symm 1 = FreeMonoid.of (0 : Fin 1) :=
  rfl

theorem freeWordOneEquivNat_symm_add (m n : ℕ) :
    freeWordOneEquivNat.symm (m + n) =
      freeWordOneEquivNat.symm m * freeWordOneEquivNat.symm n := by
  apply freeWordOneEquivNat.injective
  simp only [freeWordOneEquivNat_mul, Equiv.apply_symm_apply]

theorem freeWordOneEquivNat_symm_succ (n : ℕ) :
    freeWordOneEquivNat.symm (n + 1) =
      freeWordOneEquivNat.symm n * FreeMonoid.of (0 : Fin 1) := by
  simpa using freeWordOneEquivNat_symm_add n 1

/-- Multiplicative isomorphism
$\mathbb{F}^{+}_{1} \simeq^{\ast} \mathrm{Multiplicative}\,\mathbb{N}$
induced by word length. -/
def freeWordOneMulEquiv : FreeWord 1 ≃* Multiplicative ℕ where
  toEquiv := freeWordOneEquivNat.trans Multiplicative.ofAdd
  map_mul' α β := by
    simp [ofAdd_add]

lemma freeWordOneMulEquiv_apply (α : FreeWord 1) :
    freeWordOneMulEquiv α = Multiplicative.ofAdd (wordLength α) :=
  rfl

lemma freeWordOneMulEquiv_symm_apply (n : Multiplicative ℕ) :
    freeWordOneMulEquiv.symm n = freeWordOneEquivNat.symm (Multiplicative.toAdd n) :=
  rfl

theorem mem_ballWords_one_iff {N : ℕ} {α : FreeWord 1} :
    α ∈ ballWords 1 N ↔ freeWordOneEquivNat α ≤ N :=
  Iff.rfl

theorem mem_interiorWords_one_iff {N : ℕ} {α : FreeWord 1} :
    α ∈ interiorWords 1 N ↔ freeWordOneEquivNat α + 1 ≤ N :=
  Iff.rfl

theorem freeWordOneEquivNat_image_ballWords (N : ℕ) :
    freeWordOneEquivNat '' ballWords 1 N = Set.Iic N := by
  ext n
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact hα
  · intro hn
    refine ⟨freeWordOneEquivNat.symm n, ?_, by simp⟩
    rw [mem_ballWords_iff, ← freeWordOneEquivNat_apply, freeWordOneEquivNat.apply_symm_apply]
    exact hn

theorem freeWordOneEquivNat_image_interiorWords {N : ℕ} (hN : 1 ≤ N) :
    freeWordOneEquivNat '' interiorWords 1 N = Set.Iic (N - 1) := by
  rw [interiorWords_eq_ballWords_sub hN]
  exact freeWordOneEquivNat_image_ballWords (N - 1)

end FreeWordOne

/-! ### Hausdorff moments and the Hausdorff moment kernel -/

section HausdorffKernel

/-- The $k$-th power moment $\int_0^1 x^k \, d\mu(x)$ of a Borel measure $\mu$ on $[0, 1]$. -/
noncomputable def hausdorffMoment (μ : Measure (Set.Icc (0 : ℝ) 1)) (k : ℕ) : ℝ :=
  ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ k ∂μ

lemma hausdorffMoment_def (μ : Measure (Set.Icc (0 : ℝ) 1)) (k : ℕ) :
    hausdorffMoment μ k = ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ k ∂μ :=
  rfl

private lemma continuous_coe_Icc_pow (k : ℕ) :
    Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ k) :=
  continuous_subtype_val.pow k

private lemma continuous_complex_coe_Icc_pow (k : ℕ) :
    Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ (((x : ℝ) ^ k : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp (continuous_coe_Icc_pow k)

theorem integrable_pow_Icc (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] (k : ℕ) :
    Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ k) μ := by
  refine Integrable.of_bound (continuous_coe_Icc_pow k).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg x.2.1 k)]
  exact pow_le_one₀ x.2.1 x.2.2

theorem integrable_complex_pow_Icc (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] (k : ℕ) :
    Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ (((x : ℝ) ^ k : ℝ) : ℂ)) μ := by
  refine Integrable.of_bound (continuous_complex_coe_Icc_pow k).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg x.2.1 k)]
  exact pow_le_one₀ x.2.1 x.2.2

theorem hausdorffMoment_nonneg (μ : Measure (Set.Icc (0 : ℝ) 1)) (k : ℕ) :
    0 ≤ hausdorffMoment μ k :=
  integral_nonneg fun x ↦ pow_nonneg x.2.1 k

theorem hausdorffMoment_zero (μ : Measure (Set.Icc (0 : ℝ) 1)) :
    hausdorffMoment μ 0 = μ.real Set.univ := by
  simp [hausdorffMoment_def]

theorem hausdorffMoment_antitone (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ]
    {k l : ℕ} (hkl : k ≤ l) :
    hausdorffMoment μ l ≤ hausdorffMoment μ k := by
  refine integral_mono (integrable_pow_Icc μ l) (integrable_pow_Icc μ k) fun x ↦ ?_
  exact pow_le_pow_of_le_one x.2.1 x.2.2 hkl

theorem hausdorffMoment_add_two_le (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ]
    (k : ℕ) :
    hausdorffMoment μ (k + 2) ≤ hausdorffMoment μ k :=
  hausdorffMoment_antitone μ (Nat.le_add_right k 2)

theorem hausdorffMoment_ofReal (μ : Measure (Set.Icc (0 : ℝ) 1)) (k : ℕ) :
    (hausdorffMoment μ k : ℂ) = ∫ x : Set.Icc (0 : ℝ) 1, (((x : ℝ) ^ k : ℝ) : ℂ) ∂μ := by
  rw [hausdorffMoment_def, ← integral_complex_ofReal]

theorem hausdorffMoment_alternating_sum_eq_integral (μ : Measure (Set.Icc (0 : ℝ) 1))
    [IsFiniteMeasure μ] (k m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) * hausdorffMoment μ (k + j) =
      ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ k * (1 - (x : ℝ)) ^ m ∂μ := by
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ j * (m.choose j : ℝ) * hausdorffMoment μ (k + j) =
        ∫ x : Set.Icc (0 : ℝ) 1, (-1 : ℝ) ^ j * (m.choose j : ℝ) * (x : ℝ) ^ (k + j) ∂μ := by
    intro j _
    rw [hausdorffMoment_def, integral_const_mul]
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum _ fun j _ ↦
    (integrable_pow_Icc μ (k + j)).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hpow : (1 - (x : ℝ)) ^ m =
      ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) * (x : ℝ) ^ j := by
    have hbin := (Commute.all (-(x : ℝ)) (1 : ℝ)).add_pow m
    rw [show 1 - (x : ℝ) = (-(x : ℝ)) + 1 by ring, hbin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, neg_pow]
    ring
  dsimp only
  rw [hpow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add]
  ring

theorem hausdorffMoment_alternating_sum_nonneg (μ : Measure (Set.Icc (0 : ℝ) 1))
    [IsFiniteMeasure μ] (k m : ℕ) :
    0 ≤ ∑ j ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ j * (m.choose j : ℝ) * hausdorffMoment μ (k + j) := by
  rw [hausdorffMoment_alternating_sum_eq_integral]
  refine integral_nonneg fun x ↦ ?_
  exact mul_nonneg (pow_nonneg x.2.1 k) (pow_nonneg (sub_nonneg.mpr x.2.2) m)

section KernelDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The $d = 1$ operator-valued Hausdorff moment kernel
$K(\alpha, \beta) = \left(\int_0^1 x^{|\alpha| + |\beta|} \, d\mu(x)\right) I_H$. -/
noncomputable def hausdorffKernel (μ : Measure (Set.Icc (0 : ℝ) 1))
    (α β : FreeWord 1) : H →L[ℂ] H :=
  ((hausdorffMoment μ (wordLength α + wordLength β) : ℝ) : ℂ) • (1 : H →L[ℂ] H)

lemma hausdorffKernel_def (μ : Measure (Set.Icc (0 : ℝ) 1)) (α β : FreeWord 1) :
    hausdorffKernel (H := H) μ α β =
      ((hausdorffMoment μ (wordLength α + wordLength β) : ℝ) : ℂ) • (1 : H →L[ℂ] H) :=
  rfl

@[simp, grind =]
theorem hausdorffKernel_apply (μ : Measure (Set.Icc (0 : ℝ) 1)) (α β : FreeWord 1) (u : H) :
    hausdorffKernel μ α β u =
      ((hausdorffMoment μ (wordLength α + wordLength β) : ℝ) : ℂ) • u :=
  rfl

theorem inner_hausdorffKernel_right (μ : Measure (Set.Icc (0 : ℝ) 1))
    (α β : FreeWord 1) (u v : H) :
    ⟪u, hausdorffKernel μ α β v⟫_ℂ =
      ((hausdorffMoment μ (wordLength α + wordLength β) : ℝ) : ℂ) * ⟪u, v⟫_ℂ := by
  rw [hausdorffKernel_apply, inner_smul_right]

theorem hausdorffKernel_hankel (μ : Measure (Set.Icc (0 : ℝ) 1)) {α β γ δ : FreeWord 1}
    (h : wordLength α + wordLength β = wordLength γ + wordLength δ) :
    hausdorffKernel (H := H) μ α β = hausdorffKernel (H := H) μ γ δ := by
  simp [hausdorffKernel_def, h]

theorem shiftedKernel_hausdorffKernel (μ : Measure (Set.Icc (0 : ℝ) 1))
    (α β : FreeWord 1) :
    shiftedKernel (hausdorffKernel (H := H) μ) α β =
      ((hausdorffMoment μ (wordLength α + wordLength β + 2) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  simp only [shiftedKernel_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    hausdorffKernel_def, wordLength_mul_of]
  rw [show wordLength α + 1 + (wordLength β + 1) = wordLength α + wordLength β + 2 by omega]

theorem shiftedKernel_hausdorffKernel_apply (μ : Measure (Set.Icc (0 : ℝ) 1))
    (α β : FreeWord 1) (u : H) :
    shiftedKernel (hausdorffKernel (H := H) μ) α β u =
      ((hausdorffMoment μ (wordLength α + wordLength β + 2) : ℝ) : ℂ) • u := by
  rw [shiftedKernel_hausdorffKernel]
  rfl

theorem hausdorffKernel_sub_shiftedKernel (μ : Measure (Set.Icc (0 : ℝ) 1))
    (α β : FreeWord 1) :
    hausdorffKernel (H := H) μ α β - shiftedKernel (hausdorffKernel (H := H) μ) α β =
      ((hausdorffMoment μ (wordLength α + wordLength β) -
        hausdorffMoment μ (wordLength α + wordLength β + 2) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  rw [hausdorffKernel_def, shiftedKernel_hausdorffKernel, Complex.ofReal_sub, sub_smul]

end KernelDef

end HausdorffKernel

/-! ### Positive definiteness and shift dominance for the Hausdorff kernel -/

section PosDefAndShiftDom

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma continuous_sum_pow_smul (m : ℕ) (α : Fin m → FreeWord 1) (u : Fin m → H) :
    Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦
      ∑ j : Fin m, ((x : ℝ) ^ wordLength (α j) : ℝ) • u j) := by
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  exact (continuous_coe_Icc_pow (wordLength (α j))).smul continuous_const

private lemma continuous_norm_sq_sum_pow_smul (m : ℕ) (α : Fin m → FreeWord 1) (u : Fin m → H) :
    Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦
      ‖∑ j : Fin m, ((x : ℝ) ^ wordLength (α j) : ℝ) • u j‖ ^ 2) :=
  (continuous_sum_pow_smul m α u).norm.pow 2

private lemma integrable_norm_sq_sum_pow_smul (μ : Measure (Set.Icc (0 : ℝ) 1))
    [IsFiniteMeasure μ] (m : ℕ) (α : Fin m → FreeWord 1) (u : Fin m → H) :
    Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦
      ‖∑ j : Fin m, ((x : ℝ) ^ wordLength (α j) : ℝ) • u j‖ ^ 2) μ := by
  have hcont := continuous_norm_sq_sum_pow_smul m α u
  obtain ⟨C, hC⟩ := (isCompact_univ.bddAbove_image hcont.continuousOn)
  refine Integrable.of_bound hcont.aestronglyMeasurable (max C 0) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (hC ⟨x, Set.mem_univ x, rfl⟩).trans (le_max_left C 0)

theorem sum_inner_hausdorffKernel_eq_integral (μ : Measure (Set.Icc (0 : ℝ) 1))
    [IsFiniteMeasure μ] (m : ℕ) (α : Fin m → FreeWord 1) (u : Fin m → H) :
    ∑ j : Fin m, ∑ k : Fin m, ⟪u j, hausdorffKernel μ (α j) (α k) (u k)⟫_ℂ =
      ((∫ x : Set.Icc (0 : ℝ) 1,
        ‖∑ j : Fin m, ((x : ℝ) ^ wordLength (α j) : ℝ) • u j‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hterm : ∀ j k : Fin m,
      ⟪u j, hausdorffKernel μ (α j) (α k) (u k)⟫_ℂ =
        ∫ x : Set.Icc (0 : ℝ) 1,
          (((x : ℝ) ^ (wordLength (α j) + wordLength (α k)) : ℝ) : ℂ) * ⟪u j, u k⟫_ℂ ∂μ := by
    intro j k
    rw [inner_hausdorffKernel_right, hausdorffMoment_ofReal, ← integral_mul_const]
  simp_rw [hterm]
  have hint : ∀ j k : Fin m,
      Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦
        (((x : ℝ) ^ (wordLength (α j) + wordLength (α k)) : ℝ) : ℂ) * ⟪u j, u k⟫_ℂ) μ :=
    fun j k ↦ (integrable_complex_pow_Icc μ (wordLength (α j) + wordLength (α k))).mul_const _
  have hsum_inner : ∀ j : Fin m,
      (∑ k : Fin m, ∫ x : Set.Icc (0 : ℝ) 1,
        (((x : ℝ) ^ (wordLength (α j) + wordLength (α k)) : ℝ) : ℂ) * ⟪u j, u k⟫_ℂ ∂μ) =
        ∫ x : Set.Icc (0 : ℝ) 1, ∑ k : Fin m,
          (((x : ℝ) ^ (wordLength (α j) + wordLength (α k)) : ℝ) : ℂ) * ⟪u j, u k⟫_ℂ ∂μ :=
    fun j ↦ (integral_finsetSum Finset.univ fun k _ ↦ hint j k).symm
  simp_rw [hsum_inner]
  rw [← integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ hint j k]
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change ∑ j : Fin m, ∑ k : Fin m,
      (((x : ℝ) ^ (wordLength (α j) + wordLength (α k)) : ℝ) : ℂ) * ⟪u j, u k⟫_ℂ =
    ((‖∑ j : Fin m, ((x : ℝ) ^ wordLength (α j) : ℝ) • u j‖ ^ 2 : ℝ) : ℂ)
  have hsq : ∀ v : H, ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := fun v ↦ by
    simp [inner_self_eq_norm_sq_to_K]
  rw [hsq, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← algebraMap_smul ℂ ((x : ℝ) ^ wordLength (α j)) (u j),
    ← algebraMap_smul ℂ ((x : ℝ) ^ wordLength (α k)) (u k),
    RCLike.algebraMap_eq_ofReal, inner_smul_real_left, inner_smul_real_right,
    Complex.real_smul, Complex.real_smul, pow_add]
  push_cast
  ring

theorem sum_inner_hausdorffKernel_sub_shiftedKernel_eq_integral
    (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ]
    (m : ℕ) (α : Fin m → FreeWord 1) (u : Fin m → H) :
    ∑ j : Fin m, ∑ k : Fin m,
        ⟪u j, ((hausdorffKernel (H := H) μ (α j) (α k) -
          shiftedKernel (hausdorffKernel (H := H) μ) (α j) (α k)) (u k))⟫_ℂ =
      ((∫ x : Set.Icc (0 : ℝ) 1,
        (1 - (x : ℝ) ^ 2) *
          ‖∑ j : Fin m, ((x : ℝ) ^ wordLength (α j) : ℝ) • u j‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  simp only [sub_apply, inner_sub_right, Finset.sum_sub_distrib]
  rw [sum_inner_hausdorffKernel_eq_integral]
  have hshift :
      ∑ j : Fin m, ∑ k : Fin m,
          ⟪u j, shiftedKernel (hausdorffKernel (H := H) μ) (α j) (α k) (u k)⟫_ℂ =
        ((∫ x : Set.Icc (0 : ℝ) 1,
          (x : ℝ) ^ 2 * ‖∑ j : Fin m, ((x : ℝ) ^ wordLength (α j) : ℝ) • u j‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    have hmul :
        ∑ j : Fin m, ∑ k : Fin m,
            ⟪u j, shiftedKernel (hausdorffKernel (H := H) μ) (α j) (α k) (u k)⟫_ℂ =
          ∑ j : Fin m, ∑ k : Fin m,
            ⟪u j, hausdorffKernel (H := H) μ (α j * FreeMonoid.of 0)
              (α k * FreeMonoid.of 0) (u k)⟫_ℂ := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      simp [shiftedKernel_def]
    rw [hmul, sum_inner_hausdorffKernel_eq_integral]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hvec : (∑ j : Fin m, ((x : ℝ) ^ wordLength (α j * FreeMonoid.of 0) : ℝ) • u j) =
        (x : ℝ) • ∑ j : Fin m, ((x : ℝ) ^ wordLength (α j) : ℝ) • u j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [wordLength_mul_of, pow_succ', smul_smul]
    dsimp only
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg x.2.1, mul_pow]
  rw [hshift, ← Complex.ofReal_sub]
  congr 1
  have hint2 : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦
      (x : ℝ) ^ 2 * ‖∑ j : Fin m, ((x : ℝ) ^ wordLength (α j) : ℝ) • u j‖ ^ 2) μ := by
    refine (integrable_norm_sq_sum_pow_smul μ m α u).bdd_mul (c := 1)
      (continuous_coe_Icc_pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ x.2.1 x.2.2
  rw [← integral_sub (integrable_norm_sq_sum_pow_smul μ m α u) hint2]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

/-- Global positive definiteness of the Hausdorff moment kernel. -/
theorem hausdorffKernel_isPosDefKernel (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] :
    IsPosDefKernel (hausdorffKernel (H := H) μ) := by
  intro m α _ u
  rw [sum_inner_hausdorffKernel_eq_integral]
  exact Complex.zero_le_real.mpr (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Global one-step shift dominance $K_{\Sigma} \le K$ for the Hausdorff moment kernel. -/
theorem hausdorffKernel_isShiftDominated (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] :
    IsShiftDominatedOn Set.univ (hausdorffKernel (H := H) μ) := by
  intro m α _ u
  rw [sum_inner_hausdorffKernel_sub_shiftedKernel_eq_integral]
  refine Complex.zero_le_real.mpr (integral_nonneg fun x ↦ ?_)
  exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ x.2.1 x.2.2)) (sq_nonneg _)

/-- Truncated positive definiteness of the Hausdorff moment kernel on $\Lambda_N$. -/
theorem hausdorffKernel_isPosDefKernelOn_ballWords (μ : Measure (Set.Icc (0 : ℝ) 1))
    [IsFiniteMeasure μ] (N : ℕ) :
    IsPosDefKernelOn (ballWords 1 N) (hausdorffKernel (H := H) μ) :=
  (hausdorffKernel_isPosDefKernel μ).isPosDefKernelOn (ballWords 1 N)

/-- Truncated shift dominance $K_{\Sigma} \le K$ on the interior block $\Lambda_{N-1}$. -/
theorem hausdorffKernel_isShiftDominatedOn_interiorWords (μ : Measure (Set.Icc (0 : ℝ) 1))
    [IsFiniteMeasure μ] (N : ℕ) :
    IsShiftDominatedOn (interiorWords 1 N) (hausdorffKernel (H := H) μ) :=
  (hausdorffKernel_isShiftDominated μ).mono (Set.subset_univ _)

theorem hausdorffKernel_isInteriorExtension (μ : Measure (Set.Icc (0 : ℝ) 1))
    [IsFiniteMeasure μ] (N : ℕ) :
    IsInteriorExtension (hausdorffKernel (H := H) μ) N (hausdorffKernel (H := H) μ) :=
  ⟨hausdorffKernel_isPosDefKernel μ, fun _ _ _ _ ↦ rfl, hausdorffKernel_isShiftDominated μ⟩

theorem hausdorffKernel_isBoundaryExtension (μ : Measure (Set.Icc (0 : ℝ) 1))
    [IsFiniteMeasure μ] (N : ℕ) :
    IsBoundaryExtension (hausdorffKernel (H := H) μ) N (hausdorffKernel (H := H) μ) :=
  ⟨hausdorffKernel_isInteriorExtension μ N, fun _ _ _ _ ↦ rfl⟩

end PosDefAndShiftDom

/-! ### Converse failure counterexample ($d = 1$, $N = 2$, $H = \mathbb{C}$) -/

section Counterexample

/-- Explicit scalar kernel on $\mathbb{F}^{+}_{1}$ defined by $K(\alpha, \beta) = 1$ if
$|\alpha| = |\beta| = 0$, $1/4$ if $|\alpha| = |\beta| = 1$, and $0$ otherwise. It is globally
positive definite and globally shift-dominated, yet neither Hankel on $\Lambda_2$ nor compatible
with the Hausdorff inequality $s_1 \ge s_2$ on $\Lambda_1$. -/
noncomputable def nonHankelCounterexample (α β : FreeWord 1) : ℂ →L[ℂ] ℂ :=
  if wordLength α = 0 ∧ wordLength β = 0 then (1 : ℂ →L[ℂ] ℂ)
  else if wordLength α = 1 ∧ wordLength β = 1 then (1 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ)
  else 0

lemma nonHankelCounterexample_def (α β : FreeWord 1) :
    nonHankelCounterexample α β =
      if wordLength α = 0 ∧ wordLength β = 0 then (1 : ℂ →L[ℂ] ℂ)
      else if wordLength α = 1 ∧ wordLength β = 1 then (1 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ)
      else 0 :=
  rfl

@[simp, grind =]
theorem nonHankelCounterexample_apply (α β : FreeWord 1) (z : ℂ) :
    nonHankelCounterexample α β z =
      if wordLength α = 0 ∧ wordLength β = 0 then z
      else if wordLength α = 1 ∧ wordLength β = 1 then (1 / 4 : ℂ) * z
      else 0 := by
  simp only [nonHankelCounterexample_def]
  split_ifs <;> simp

theorem nonHankelCounterexample_one_one :
    nonHankelCounterexample 1 1 = (1 : ℂ →L[ℂ] ℂ) := by
  simp [nonHankelCounterexample_def]

theorem nonHankelCounterexample_of_of :
    nonHankelCounterexample (FreeMonoid.of 0) (FreeMonoid.of 0) =
      (1 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  simp [nonHankelCounterexample_def]

theorem nonHankelCounterexample_one_of :
    nonHankelCounterexample 1 (FreeMonoid.of 0) = 0 := by
  simp [nonHankelCounterexample_def]

theorem nonHankelCounterexample_one_of_mul_of :
    nonHankelCounterexample 1 (FreeMonoid.of 0 * FreeMonoid.of 0) = 0 := by
  simp [nonHankelCounterexample_def]

theorem shiftedKernel_nonHankelCounterexample (α β : FreeWord 1) :
    shiftedKernel nonHankelCounterexample α β =
      if wordLength α = 0 ∧ wordLength β = 0 then (1 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ) else 0 := by
  simp only [shiftedKernel_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    nonHankelCounterexample_def, wordLength_mul_of]
  by_cases h0 : wordLength α = 0 ∧ wordLength β = 0
  · simp [h0.1, h0.2]
  · have h1 : ¬(wordLength α + 1 = 1 ∧ wordLength β + 1 = 1) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 h))]
    simp

private lemma inner_sum_indicator_eq_norm_sq {m : ℕ} (p : Fin m → Prop) [DecidablePred p]
    (u : Fin m → ℂ) :
    (∑ j : Fin m, ∑ k : Fin m, if p j ∧ p k then ⟪u j, u k⟫_ℂ else 0) =
      ((‖∑ j : Fin m, if p j then u j else 0‖ ^ 2 : ℝ) : ℂ) := by
  have hsq : ∀ v : ℂ, ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := fun v ↦ by
    simp [inner_self_eq_norm_sq_to_K]
  rw [hsq, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hpj : p j <;> by_cases hpk : p k <;> simp [hpj, hpk]

theorem nonHankelCounterexample_isPosDefKernel :
    IsPosDefKernel nonHankelCounterexample := by
  classical
  intro m α _ u
  have hsum :
      (∑ j : Fin m, ∑ k : Fin m, ⟪u j, nonHankelCounterexample (α j) (α k) (u k)⟫_ℂ) =
        ((‖∑ j : Fin m, if wordLength (α j) = 0 then u j else 0‖ ^ 2 +
          (1 / 4 : ℝ) * ‖∑ j : Fin m, if wordLength (α j) = 1 then u j else 0‖ ^ 2 : ℝ) : ℂ) := by
    have hsplit : ∀ j k : Fin m,
        ⟪u j, nonHankelCounterexample (α j) (α k) (u k)⟫_ℂ =
          (if wordLength (α j) = 0 ∧ wordLength (α k) = 0 then ⟪u j, u k⟫_ℂ else 0) +
          (1 / 4 : ℂ) *
            (if wordLength (α j) = 1 ∧ wordLength (α k) = 1 then ⟪u j, u k⟫_ℂ else 0) := by
      intro j k
      rw [nonHankelCounterexample_apply]
      split_ifs with h0 h1
      · exfalso; omega
      · simp
      · simp
        ring
      · simp
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, inner_sum_indicator_eq_norm_sq]
    push_cast
    ring
  rw [hsum]
  exact Complex.zero_le_real.mpr (by positivity)

theorem nonHankelCounterexample_isShiftDominated :
    IsShiftDominatedOn Set.univ nonHankelCounterexample := by
  classical
  intro m α _ u
  have hsum :
      (∑ j : Fin m, ∑ k : Fin m,
          ⟪u j, (nonHankelCounterexample (α j) (α k) -
            shiftedKernel nonHankelCounterexample (α j) (α k)) (u k)⟫_ℂ) =
        (((3 / 4 : ℝ) * ‖∑ j : Fin m, if wordLength (α j) = 0 then u j else 0‖ ^ 2 +
          (1 / 4 : ℝ) * ‖∑ j : Fin m, if wordLength (α j) = 1 then u j else 0‖ ^ 2 : ℝ) : ℂ) := by
    have hsplit : ∀ j k : Fin m,
        ⟪u j, (nonHankelCounterexample (α j) (α k) -
          shiftedKernel nonHankelCounterexample (α j) (α k)) (u k)⟫_ℂ =
          (3 / 4 : ℂ) *
            (if wordLength (α j) = 0 ∧ wordLength (α k) = 0 then ⟪u j, u k⟫_ℂ else 0) +
          (1 / 4 : ℂ) *
            (if wordLength (α j) = 1 ∧ wordLength (α k) = 1 then ⟪u j, u k⟫_ℂ else 0) := by
      intro j k
      rw [sub_apply, inner_sub_right, nonHankelCounterexample_apply,
        shiftedKernel_nonHankelCounterexample]
      split_ifs with h0 h1
      · exfalso; omega
      · simp
        ring
      · simp
        ring
      · simp
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, inner_sum_indicator_eq_norm_sq]
    push_cast
    ring
  rw [hsum]
  exact Complex.zero_le_real.mpr (by positivity)

theorem nonHankelCounterexample_isPosDefKernelOn_ballWords :
    IsPosDefKernelOn (ballWords 1 2) nonHankelCounterexample :=
  nonHankelCounterexample_isPosDefKernel.isPosDefKernelOn (ballWords 1 2)

theorem nonHankelCounterexample_isShiftDominatedOn_interiorWords :
    IsShiftDominatedOn (interiorWords 1 2) nonHankelCounterexample :=
  nonHankelCounterexample_isShiftDominated.mono (Set.subset_univ _)

theorem nonHankelCounterexample_mem_boundaryExtensions :
    nonHankelCounterexample ∈ boundaryExtensions nonHankelCounterexample 2 :=
  ⟨⟨nonHankelCounterexample_isPosDefKernel, fun _ _ _ _ ↦ rfl,
    nonHankelCounterexample_isShiftDominated⟩, fun _ _ _ _ ↦ rfl⟩

theorem nonHankelCounterexample_not_hankel_on_ballWords :
    ¬ ∃ s : ℕ → (ℂ →L[ℂ] ℂ),
      ∀ α ∈ ballWords 1 2, ∀ β ∈ ballWords 1 2,
        nonHankelCounterexample α β = s (wordLength α + wordLength β) := by
  rintro ⟨s, hs⟩
  have h0 : (1 : FreeWord 1) ∈ ballWords 1 2 := by simp
  have h1 : FreeMonoid.of (0 : Fin 1) ∈ ballWords 1 2 := by simp
  have h2 : FreeMonoid.of (0 : Fin 1) * FreeMonoid.of (0 : Fin 1) ∈ ballWords 1 2 := by simp
  have hs02 := hs 1 h0 (FreeMonoid.of 0 * FreeMonoid.of 0) h2
  have hs11 := hs (FreeMonoid.of 0) h1 (FreeMonoid.of 0) h1
  have hlen : wordLength (1 : FreeWord 1) +
      wordLength (FreeMonoid.of (0 : Fin 1) * FreeMonoid.of 0) =
      wordLength (FreeMonoid.of (0 : Fin 1)) + wordLength (FreeMonoid.of (0 : Fin 1)) := by simp
  rw [hlen, ← hs11, nonHankelCounterexample_one_of_mul_of, nonHankelCounterexample_of_of] at hs02
  have hval := congrArg (fun f : ℂ →L[ℂ] ℂ ↦ f 1) hs02
  norm_num at hval

theorem nonHankelCounterexample_not_eq_hausdorffKernel_on_ballWords
    (μ : Measure (Set.Icc (0 : ℝ) 1)) :
    ¬ ∀ α ∈ ballWords 1 2, ∀ β ∈ ballWords 1 2,
      nonHankelCounterexample α β = hausdorffKernel (H := ℂ) μ α β := by
  intro h
  apply nonHankelCounterexample_not_hankel_on_ballWords
  refine ⟨fun k ↦ ((hausdorffMoment μ k : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ), fun α hα β hβ ↦ ?_⟩
  exact (h α hα β hβ).trans (hausdorffKernel_def μ α β)

theorem nonHankelCounterexample_not_hausdorff_boundaryExtension
    {Ktilde : FreeWord 1 → FreeWord 1 → (ℂ →L[ℂ] ℂ)}
    (hK : Ktilde ∈ boundaryExtensions nonHankelCounterexample 2)
    (μ : Measure (Set.Icc (0 : ℝ) 1)) :
    Ktilde ≠ hausdorffKernel (H := ℂ) μ := by
  intro hEq
  apply nonHankelCounterexample_not_eq_hausdorffKernel_on_ballWords μ
  intro α hα β hβ
  rw [← hK.2 α hα β hβ, hEq]

theorem nonHankelCounterexample_not_hausdorff_interiorExtension
    {Ktilde : FreeWord 1 → FreeWord 1 → (ℂ →L[ℂ] ℂ)}
    (hK : Ktilde ∈ interiorExtensions nonHankelCounterexample 2)
    (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] :
    Ktilde ≠ hausdorffKernel (H := ℂ) μ := by
  intro hEq
  have h0 : (1 : FreeWord 1) ∈ interiorWords 1 2 := by simp
  have h1 : FreeMonoid.of (0 : Fin 1) ∈ interiorWords 1 2 := by simp
  have h01 := hK.2.1 1 h0 (FreeMonoid.of 0) h1
  have h11 := hK.2.1 (FreeMonoid.of 0) h1 (FreeMonoid.of 0) h1
  rw [hEq, nonHankelCounterexample_one_of] at h01
  rw [hEq, nonHankelCounterexample_of_of] at h11
  have hm1 : hausdorffMoment μ 1 = 0 := by
    have hv := congrArg (fun f : ℂ →L[ℂ] ℂ ↦ (f 1).re) h01
    simpa [hausdorffKernel_apply] using hv
  have hm2 : hausdorffMoment μ 2 = 1 / 4 := by
    have hv := congrArg (fun f : ℂ →L[ℂ] ℂ ↦ (f 1).re) h11
    simpa [hausdorffKernel_apply] using hv
  have hmono : hausdorffMoment μ 2 ≤ hausdorffMoment μ 1 :=
    hausdorffMoment_antitone μ (by decide : 1 ≤ 2)
  linarith

end Counterexample

/-! ### Multiplication by $x$ on $L^2(\mu)$ and the concrete model realization -/

section L2Model

private lemma norm_coord_mul_le (x : Set.Icc (0 : ℝ) 1) (z : ℂ) :
    ‖((x : ℝ) : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg x.2.1]
  exact mul_le_of_le_one_left (norm_nonneg z) x.2.2

lemma memLp_coord_mul (μ : Measure (Set.Icc (0 : ℝ) 1)) (f : Lp ℂ 2 μ) :
    MemLp (fun x : Set.Icc (0 : ℝ) 1 ↦ ((x : ℝ) : ℂ) * f x) 2 μ := by
  have hmeas : AEStronglyMeasurable
      (fun x : Set.Icc (0 : ℝ) 1 ↦ ((x : ℝ) : ℂ) * f x) μ :=
    (Complex.continuous_ofReal.comp continuous_subtype_val).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  refine (Lp.memLp f).of_le_mul (c := 1) hmeas (ae_of_all _ fun x ↦ ?_)
  simpa only [one_mul] using norm_coord_mul_le x (f x)

/-- Multiplication by the coordinate function $x$ on $L^2(\mu)$ for a Borel measure $\mu$
on $[0, 1]$. -/
noncomputable def mulCoordOp (μ : Measure (Set.Icc (0 : ℝ) 1)) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_coord_mul μ f).toLp (fun x ↦ ((x : ℝ) : ℂ) * f x)
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
    1
    fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(memLp_coord_mul μ f).coeFn_toLp] with x hx
      rw [hx]
      exact norm_coord_mul_le x (f x)

theorem mulCoordOp_apply (μ : Measure (Set.Icc (0 : ℝ) 1)) (f : Lp ℂ 2 μ) :
    mulCoordOp μ f =
      (memLp_coord_mul μ f).toLp (fun x : Set.Icc (0 : ℝ) 1 ↦ ((x : ℝ) : ℂ) * f x) :=
  rfl

theorem coeFn_mulCoordOp (μ : Measure (Set.Icc (0 : ℝ) 1)) (f : Lp ℂ 2 μ) :
    ⇑(mulCoordOp μ f) =ᵐ[μ] fun x : Set.Icc (0 : ℝ) 1 ↦ ((x : ℝ) : ℂ) * f x := by
  rw [mulCoordOp_apply]
  exact (memLp_coord_mul μ f).coeFn_toLp

theorem coeFn_mulCoordOp_pow (μ : Measure (Set.Icc (0 : ℝ) 1)) (k : ℕ) (f : Lp ℂ 2 μ) :
    ⇑((mulCoordOp μ ^ k) f) =ᵐ[μ] fun x : Set.Icc (0 : ℝ) 1 ↦ ((x : ℝ) ^ k : ℂ) * f x := by
  induction k with
  | zero =>
    filter_upwards with x
    simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    filter_upwards [coeFn_mulCoordOp μ ((mulCoordOp μ ^ k) f), ih] with x hx1 hx2
    rw [hx1, hx2, pow_succ']
    ring

theorem norm_mulCoordOp_le_one (μ : Measure (Set.Icc (0 : ℝ) 1)) :
    ‖mulCoordOp μ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem isSelfAdjoint_mulCoordOp (μ : Measure (Set.Icc (0 : ℝ) 1)) :
    IsSelfAdjoint (mulCoordOp μ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  change ∀ f g : Lp ℂ 2 μ, ⟪mulCoordOp μ f, g⟫_ℂ = ⟪f, mulCoordOp μ g⟫_ℂ
  intro f g
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulCoordOp μ f, coeFn_mulCoordOp μ g] with x hfx hgx
  rw [hfx, hgx]
  simp only [RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

theorem adjoint_mulCoordOp (μ : Measure (Set.Icc (0 : ℝ) 1)) :
    (mulCoordOp μ)† = mulCoordOp μ :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_mulCoordOp μ)

theorem isPositive_mulCoordOp (μ : Measure (Set.Icc (0 : ℝ) 1)) :
    (mulCoordOp μ).IsPositive := by
  refine ⟨fun f g ↦ ?_, fun f ↦ ?_⟩
  · exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_mulCoordOp μ)) f g
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, L2.inner_def, RCLike.re_to_complex]
    have hre :
        ∫ x : Set.Icc (0 : ℝ) 1, ⟪mulCoordOp μ f x, f x⟫_ℂ ∂μ =
          ((∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) * ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_mulCoordOp μ f] with x hx
      rw [hx]
      rw [← smul_eq_mul, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [hre, Complex.ofReal_re]
    exact integral_nonneg fun x ↦ mul_nonneg x.2.1 (sq_nonneg _)

theorem mulCoordOp_nonneg (μ : Measure (Set.Icc (0 : ℝ) 1)) :
    0 ≤ mulCoordOp μ :=
  (ContinuousLinearMap.nonneg_iff_isPositive).mpr (isPositive_mulCoordOp μ)

theorem adjoint_comp_mulCoordOp_le_one (μ : Measure (Set.Icc (0 : ℝ) 1)) :
    (mulCoordOp μ)† ∘L mulCoordOp μ ≤ 1 := by
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨fun f g ↦ ?_, fun f ↦ ?_⟩
  · change ⟪(1 - (mulCoordOp μ)† ∘L mulCoordOp μ) f, g⟫_ℂ =
      ⟪f, (1 - (mulCoordOp μ)† ∘L mulCoordOp μ) g⟫_ℂ
    simp only [sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, inner_sub_right,
      adjoint_inner_left, adjoint_inner_right]
  · have hsq : ∀ v : Lp ℂ 2 μ, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v ↦ by
      rw [← RCLike.re_to_complex]
      exact inner_self_eq_norm_sq v
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, one_apply_eq_self,
      comp_apply, inner_sub_left, RCLike.re_to_complex, Complex.sub_re,
      adjoint_inner_left, hsq f, hsq (mulCoordOp μ f)]
    have hle : ‖mulCoordOp μ f‖ ≤ ‖f‖ :=
      (mulCoordOp μ).le_opNorm f |>.trans (mul_le_of_le_one_left (norm_nonneg f)
        (norm_mulCoordOp_le_one μ))
    nlinarith [norm_nonneg f, norm_nonneg (mulCoordOp μ f)]

/-- The constant function $1$ viewed as an element of $L^2(\mu)$ for a finite Borel measure $\mu$
on $[0, 1]$. -/
noncomputable def constOneLp (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] :
    Lp ℂ 2 μ :=
  (memLp_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))

theorem coeFn_constOneLp (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] :
    ⇑(constOneLp μ) =ᵐ[μ] fun _ ↦ (1 : ℂ) :=
  (memLp_const (1 : ℂ)).coeFn_toLp

/-- The embedding $W : \mathbb{C} \to L^2(\mu)$ sending $c \mapsto c \cdot 1$. -/
noncomputable def hausdorffEmbed (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] :
    ℂ →L[ℂ] Lp ℂ 2 μ :=
  ContinuousLinearMap.toSpanSingleton ℂ (constOneLp μ)

lemma hausdorffEmbed_def (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] :
    hausdorffEmbed μ = ContinuousLinearMap.toSpanSingleton ℂ (constOneLp μ) :=
  rfl

@[simp, grind =]
theorem hausdorffEmbed_apply (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] (c : ℂ) :
    hausdorffEmbed μ c = c • constOneLp μ :=
  rfl

/-- The $L^2(\mu)$ inner product $\langle 1, T^k 1 \rangle$ equals the $k$-th Hausdorff moment
of $\mu$. -/
theorem inner_constOneLp_mulCoordOp_pow (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ]
    (k : ℕ) :
    ⟪constOneLp μ, (mulCoordOp μ ^ k) (constOneLp μ)⟫_ℂ = (hausdorffMoment μ k : ℂ) := by
  rw [L2.inner_def, hausdorffMoment_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_constOneLp μ, coeFn_mulCoordOp_pow μ k (constOneLp μ)] with x hx1 hx2
  rw [hx2, hx1, mul_one]
  simp [← Complex.ofReal_pow]

/-- Realization of the $d = 1$ Hausdorff moment kernel via multiplication by $x$ on $L^2(\mu)$:
$W^{\ast} T^{|\alpha|} T^{|\beta|} W = K(\alpha, \beta)$. -/
theorem hausdorffKernel_eq_adjoint_embed_comp_mulCoordOp
    (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] (α β : FreeWord 1) :
    (hausdorffEmbed μ)† ∘L (mulCoordOp μ ^ wordLength α) ∘L
        (mulCoordOp μ ^ wordLength β) ∘L hausdorffEmbed μ =
      hausdorffKernel (H := ℂ) μ α β := by
  refine ContinuousLinearMap.ext fun c ↦ ext_inner_left ℂ fun d ↦ ?_
  rw [comp_apply, adjoint_inner_right, comp_apply, comp_apply, ← mul_apply_eq_comp,
    ← pow_add, hausdorffEmbed_apply, hausdorffEmbed_apply, map_smul, inner_smul_left,
    inner_smul_right, inner_constOneLp_mulCoordOp_pow, inner_hausdorffKernel_right]
  change conj d * (c * (hausdorffMoment μ (wordLength α + wordLength β) : ℂ)) =
    (hausdorffMoment μ (wordLength α + wordLength β) : ℂ) * (c * conj d)
  ring

/-- Adjoint-symmetric realization $W^{\ast} T^{|\alpha|} (T^{|\beta|})^{\ast} W = K(\alpha, \beta)$
using self-adjointness of $T = \mathrm{mulCoordOp}\,\mu$. -/
theorem hausdorffKernel_eq_adjoint_embed_comp_mulCoordOp_adjoint
    (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] (α β : FreeWord 1) :
    (hausdorffEmbed μ)† ∘L (mulCoordOp μ ^ wordLength α) ∘L
        ((mulCoordOp μ ^ wordLength β)†) ∘L hausdorffEmbed μ =
      hausdorffKernel (H := ℂ) μ α β := by
  have hpow : (mulCoordOp μ ^ wordLength β)† = mulCoordOp μ ^ wordLength β :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp ((isSelfAdjoint_mulCoordOp μ).pow (wordLength β))
  rw [hpow, hausdorffKernel_eq_adjoint_embed_comp_mulCoordOp]

/-- Coincidence between global Hankel moment kernels and self-adjoint contraction models: any
Hankel kernel whose entries are the moments of a finite Borel measure $\mu$ on $[0, 1]$ is
globally positive definite, globally shift-dominated, and realized by a self-adjoint contraction
(multiplication by $x$ on $L^2(\mu)$). -/
theorem exists_selfAdjoint_contraction_realization_of_moments
    (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] {s : ℕ → ℝ}
    (hs : ∀ k, hausdorffMoment μ k = s k)
    {K : FreeWord 1 → FreeWord 1 → (ℂ →L[ℂ] ℂ)}
    (hK : ∀ α β, K α β = ((s (wordLength α + wordLength β) : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) :
    K = hausdorffKernel (H := ℂ) μ ∧
      IsPosDefKernel K ∧
      IsShiftDominatedOn Set.univ K ∧
      (∃ (H' : Type) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H')
          (_ : CompleteSpace H') (T : H' →L[ℂ] H') (W : ℂ →L[ℂ] H'),
        IsSelfAdjoint T ∧ ‖T‖ ≤ 1 ∧
          ∀ α β, K α β = W† ∘L (T ^ wordLength α) ∘L ((T ^ wordLength β)†) ∘L W) := by
  have hEq : K = hausdorffKernel (H := ℂ) μ := by
    funext α β
    ext
    simp [hK α β, ← hs (wordLength α + wordLength β), hausdorffKernel_apply]
  refine ⟨hEq, hEq ▸ hausdorffKernel_isPosDefKernel μ,
    hEq ▸ hausdorffKernel_isShiftDominated μ, ?_⟩
  refine ⟨Lp ℂ 2 μ, inferInstance, inferInstance, inferInstance, mulCoordOp μ,
    hausdorffEmbed μ, isSelfAdjoint_mulCoordOp μ, norm_mulCoordOp_le_one μ, fun α β ↦ ?_⟩
  rw [hEq, hausdorffKernel_eq_adjoint_embed_comp_mulCoordOp_adjoint]

/-- If a truncated scalar kernel $K$ on $\Lambda_N \times \Lambda_N$ is Hankel with entries
$s_{|\alpha| + |\beta|}$ matching the moments $s_0, \dots, s_{2N}$ of a finite Borel measure $\mu$
on $[0, 1]$, then the Hausdorff moment kernel of $\mu$ belongs to $E_{\mathrm{bd}}(K)$ and is
realized by multiplication by $x$ on $L^2(\mu)$. -/
theorem hausdorffKernel_mem_boundaryExtensions_of_truncated_moments
    (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] (N : ℕ) {s : ℕ → ℝ}
    (hs : ∀ k ≤ 2 * N, hausdorffMoment μ k = s k)
    {K : FreeWord 1 → FreeWord 1 → (ℂ →L[ℂ] ℂ)}
    (hK : ∀ α ∈ ballWords 1 N, ∀ β ∈ ballWords 1 N,
      K α β = ((s (wordLength α + wordLength β) : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) :
    hausdorffKernel (H := ℂ) μ ∈ boundaryExtensions K N ∧
      ∀ α β, hausdorffKernel (H := ℂ) μ α β =
        (hausdorffEmbed μ)† ∘L (mulCoordOp μ ^ wordLength α) ∘L
          ((mulCoordOp μ ^ wordLength β)†) ∘L hausdorffEmbed μ := by
  refine ⟨⟨⟨hausdorffKernel_isPosDefKernel μ, ?_, hausdorffKernel_isShiftDominated μ⟩, ?_⟩, ?_⟩
  · intro α hα β hβ
    have hα' : α ∈ ballWords 1 N := interiorWords_subset_ballWords 1 N hα
    have hβ' : β ∈ ballWords 1 N := interiorWords_subset_ballWords 1 N hβ
    have hlen : wordLength α + wordLength β ≤ 2 * N := by
      simp only [mem_ballWords_iff] at hα' hβ'
      omega
    rw [hK α hα' β hβ', ← hs _ hlen]
    rfl
  · intro α hα β hβ
    have hlen : wordLength α + wordLength β ≤ 2 * N := by
      simp only [mem_ballWords_iff] at hα hβ
      omega
    rw [hK α hα β hβ, ← hs _ hlen]
    rfl
  · intro α β
    exact (hausdorffKernel_eq_adjoint_embed_comp_mulCoordOp_adjoint μ α β).symm

/-- The Hausdorff moment sequence of a finite Borel measure on $[0, 1]$ is completely monotone. -/
theorem hausdorffMoment_isCompletelyMonotoneSeq (μ : Measure (Set.Icc (0 : ℝ) 1))
    [IsFiniteMeasure μ] :
    TauCeti.IsCompletelyMonotoneSeq (hausdorffMoment μ) :=
  TauCeti.RepresentsHausdorffMoment.isCompletelyMonotoneSeq
    (TauCeti.representsHausdorffMoment_iff.mpr ⟨inferInstance, fun _ ↦ rfl⟩)

/-- Any global scalar Hankel kernel generated by a completely monotone sequence $s$ arises from
a finite Borel measure $\mu$ on $[0, 1]$, is globally positive definite and shift-dominated,
and admits a self-adjoint contraction realization. -/
theorem exists_measure_and_selfAdjoint_contraction_of_completelyMonotone_hankel {s : ℕ → ℝ}
    (hs : TauCeti.IsCompletelyMonotoneSeq s)
    {K : FreeWord 1 → FreeWord 1 → (ℂ →L[ℂ] ℂ)}
    (hK : ∀ α β, K α β =
      ((s (wordLength α + wordLength β) : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) :
    ∃ (μ : Measure (Set.Icc (0 : ℝ) 1)) (_ : IsFiniteMeasure μ),
      K = hausdorffKernel (H := ℂ) μ ∧
      IsPosDefKernel K ∧
      IsShiftDominatedOn Set.univ K ∧
      (∃ (H' : Type) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H')
          (_ : CompleteSpace H') (T : H' →L[ℂ] H') (W : ℂ →L[ℂ] H'),
        IsSelfAdjoint T ∧ ‖T‖ ≤ 1 ∧
          ∀ α β, K α β = W† ∘L (T ^ wordLength α) ∘L ((T ^ wordLength β)†) ∘L W) := by
  obtain ⟨μ, hμ⟩ := (TauCeti.hausdorff_moment s).mp hs
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  exact ⟨μ, hμ.isFiniteMeasure,
    exists_selfAdjoint_contraction_realization_of_moments μ hμ.integral_pow_eq hK⟩

/-- Any truncated scalar Hankel kernel on $\Lambda_N \times \Lambda_N$ matching a completely
monotone sequence $s$ admits a finite Borel measure $\mu$ on $[0, 1]$ whose Hausdorff moment
kernel belongs to $E_{\mathrm{bd}}(K)$ and is realized by multiplication by $x$ on
$L^2(\mu)$. -/
theorem exists_measure_boundaryExtension_of_completelyMonotone_hankel (N : ℕ) {s : ℕ → ℝ}
    (hs : TauCeti.IsCompletelyMonotoneSeq s)
    {K : FreeWord 1 → FreeWord 1 → (ℂ →L[ℂ] ℂ)}
    (hK : ∀ α ∈ ballWords 1 N, ∀ β ∈ ballWords 1 N,
      K α β = ((s (wordLength α + wordLength β) : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) :
    ∃ (μ : Measure (Set.Icc (0 : ℝ) 1)) (_ : IsFiniteMeasure μ),
      hausdorffKernel (H := ℂ) μ ∈ boundaryExtensions K N ∧
      ∀ α β, hausdorffKernel (H := ℂ) μ α β =
        (hausdorffEmbed μ)† ∘L (mulCoordOp μ ^ wordLength α) ∘L
          ((mulCoordOp μ ^ wordLength β)†) ∘L hausdorffEmbed μ := by
  obtain ⟨μ, hμ⟩ := (TauCeti.hausdorff_moment s).mp hs
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  exact ⟨μ, hμ.isFiniteMeasure,
    hausdorffKernel_mem_boundaryExtensions_of_truncated_moments μ N
      (fun k _ ↦ hμ.integral_pow_eq k) hK⟩

end L2Model

end Papers.arxiv_2510_10935
