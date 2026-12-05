module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. G. Dani and Ojas Sahasrabudhe,
   "Continued fraction expansions of complex numbers, Lagrange's theorem, and badly approximable
   numbers", arXiv:2512.06937 (v1, Lagrange.tex), https://arxiv.org/abs/2512.06937v1.
   Original paper copyright (c) 2025 S. G. Dani and Ojas Sahasrabudhe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2512_06937.EuclideanSubringClassification
public import Papers.arxiv_2512_06937.SigmaForms

/-!
# General Complex Continued Fraction Expansions, Convergents, Relative Errors, and Neat Subsets

General continued fraction framework over discrete Euclidean subrings $\Gamma \le \mathbb{C}$ from
S. G. Dani and Ojas Sahasrabudhe, *Continued fraction expansions of complex numbers, Lagrange's
theorem, and badly approximable numbers* (`Lagrange.tex`,
`arXiv:2512.06937v1`): iteration sequences, general and algorithmic continued fraction expansions,
nearest-integer and farthest-within-$r$ algorithms, associated $\mathcal{Q}$-pairs and
$\mathrm{GL}(2, \Gamma)$ convergent matrices, denominator divergence, convergence of convergents,
relative errors, iteration radii, and neat subsets.

## Main declarations

* `Papers.arxiv_2512_06937.IsIterationSeq`, `Papers.arxiv_2512_06937.IsCFExpansion`,
  `Papers.arxiv_2512_06937.IsCFExpansion.not_mem_quotientSubfield`: iteration sequences, continued
  fraction
  expansions of $z_0 \in \mathbb{C} \setminus K$, and irrationality by strict norm descent.
* `Papers.arxiv_2512_06937.IsCFAlgorithm`, `Papers.arxiv_2512_06937.algIterSeq`,
  `Papers.arxiv_2512_06937.algPartialQuot`,
  `Papers.arxiv_2512_06937.IsAlgorithmicCFExpansion`,
  `Papers.arxiv_2512_06937.isAlgorithmicCFExpansion_algPartialQuot`,
  `Papers.arxiv_2512_06937.nearestIntAlgorithm`,
  `Papers.arxiv_2512_06937.farthestWithinAlgorithm`,
  `Papers.arxiv_2512_06937.exists_isCFExpansion_norm_sub_lt`: continued fraction algorithms and
  concrete instances.
* `Papers.arxiv_2512_06937.convNum`, `Papers.arxiv_2512_06937.convNumPrev`,
  `Papers.arxiv_2512_06937.convDen`, `Papers.arxiv_2512_06937.convDenPrev`,
  `Papers.arxiv_2512_06937.convNum_mul_convDenPrev_sub`, `Papers.arxiv_2512_06937.cfMatrix`,
  `Papers.arxiv_2512_06937.cfGLMatrix`: associated
  $\mathcal{Q}$-pairs and convergent matrices in $\mathrm{M}(2, \mathbb{C})$ and
  $\mathrm{GL}(2, \Gamma)$.
* `Papers.arxiv_2512_06937.convDen_mul_sub_convNum`,
  `Papers.arxiv_2512_06937.IsCFExpansion.convDen_ne_zero`,
  `Papers.arxiv_2512_06937.iter_mul_convDen_add_convDenPrev`,
  `Papers.arxiv_2512_06937.iter_mul_convDen_add_convDenPrev_mul`,
  `Papers.arxiv_2512_06937.norm_sub_convergent_le`,
  `Papers.arxiv_2512_06937.tendsto_norm_convDen_atTop`,
  `Papers.arxiv_2512_06937.tendsto_convergent_of_isCFExpansion`: algebraic relations, $\|q_n\| \to
  \infty$, and
  $p_n / q_n \to z_0$.
* `Papers.arxiv_2512_06937.relError`,
  `Papers.arxiv_2512_06937.norm_relError_le_inv_norm_sub_one`,
  `Papers.arxiv_2512_06937.norm_relError_pred_le`,
  `Papers.arxiv_2512_06937.iterRadius`, `Papers.arxiv_2512_06937.IsNeatSubset`,
  `Papers.arxiv_2512_06937.bddAbove_norm_relError_of_isNeatSubset`,
  `Papers.arxiv_2512_06937.exists_norm_relError_le_of_isNeatSubset`,
  `Papers.arxiv_2512_06937.isBounded_relError_of_isNeatSubset`: relative errors $\delta_n$,
  iteration radius, neat
  subsets, and uniform boundedness of $\{\delta_n \mid n \in N\}$ and
  $\{\delta_{n-1} \mid n \in N\}$.

## Source correspondence

* `Section:Prelim` (lines 231–250) and Remark 3.7 (lines 459–462):
  `Papers.arxiv_2512_06937.IsIterationSeq`,
  `Papers.arxiv_2512_06937.IsCFExpansion`, `Papers.arxiv_2512_06937.IsCFAlgorithm`,
  `Papers.arxiv_2512_06937.algIterSeq`,
  `Papers.arxiv_2512_06937.algPartialQuot`, `Papers.arxiv_2512_06937.IsAlgorithmicCFExpansion`,
  `Papers.arxiv_2512_06937.nearestIntAlgorithm`,
  `Papers.arxiv_2512_06937.farthestWithinAlgorithm`, `Papers.arxiv_2512_06937.convNum`,
  `Papers.arxiv_2512_06937.convDen`, `Papers.arxiv_2512_06937.iterRadius`.
* `lazy1` (lines 255–269): `Papers.arxiv_2512_06937.convDen_mul_sub_convNum`,
  `Papers.arxiv_2512_06937.IsCFExpansion.convDen_ne_zero`,
  `Papers.arxiv_2512_06937.iter_mul_convDen_add_convDenPrev`,
  `Papers.arxiv_2512_06937.iter_mul_convDen_add_convDenPrev_mul`,
  `Papers.arxiv_2512_06937.norm_sub_convergent_le`.
* `qntoinfinity` (lines 271–279): `Papers.arxiv_2512_06937.tendsto_norm_convDen_atTop`,
  `Papers.arxiv_2512_06937.tendsto_convergent_of_isCFExpansion`.
* `theta1` (lines 287–306): `Papers.arxiv_2512_06937.relError`,
  `Papers.arxiv_2512_06937.norm_relError_le_inv_norm_sub_one`,
  `Papers.arxiv_2512_06937.norm_relError_pred_le`.
* `theta2` (lines 308–317): `Papers.arxiv_2512_06937.IsNeatSubset`,
  `Papers.arxiv_2512_06937.bddAbove_norm_relError_of_isNeatSubset`,
  `Papers.arxiv_2512_06937.exists_norm_relError_le_of_isNeatSubset`,
  `Papers.arxiv_2512_06937.isBounded_relError_of_isNeatSubset`.
* `Section:Hines` (lines 354–357): `Papers.arxiv_2512_06937.cfMatrix`,
  `Papers.arxiv_2512_06937.cfGLMatrix`,
  `Papers.arxiv_2512_06937.det_cfMatrix`,
  `Papers.arxiv_2512_06937.cfMatrix_mem_subringMatrixAddSubgroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06937

open Complex Matrix

/-! ### 1. Iteration sequences, continued fraction expansions, and algorithms -/

section Subring

variable {Γ : Subring ℂ}

/-- A sequence $z : \mathbb{N} \to \mathbb{C}$ is an iteration sequence for $a : \mathbb{N} \to
\Gamma$ if $0 < \|z_n - a_n\| < 1$ and $z_{n+1} = (z_n - a_n)^{-1}$ for all $n \in \mathbb{N}$. -/
def IsIterationSeq (a : ℕ → Γ) (z : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 0 < ‖z n - (a n : ℂ)‖ ∧ ‖z n - (a n : ℂ)‖ < 1 ∧ z (n + 1) = (z n - (a n : ℂ))⁻¹

/-- Definitional equation for `IsIterationSeq`. -/
theorem isIterationSeq_def (a : ℕ → Γ) (z : ℕ → ℂ) :
    IsIterationSeq a z = (∀ n : ℕ, 0 < ‖z n - (a n : ℂ)‖ ∧ ‖z n - (a n : ℂ)‖ < 1 ∧
      z (n + 1) = (z n - (a n : ℂ))⁻¹) := by rfl
@[grind =] theorem isIterationSeq_iff {a : ℕ → Γ} {z : ℕ → ℂ} :
    IsIterationSeq a z ↔ ∀ n : ℕ, 0 < ‖z n - (a n : ℂ)‖ ∧ ‖z n - (a n : ℂ)‖ < 1 ∧
      z (n + 1) = (z n - (a n : ℂ))⁻¹ := by rfl

section IterLemmas

variable {a : ℕ → Γ} {z : ℕ → ℂ}

/-- Strict positivity $0 < \|z_n - a_n\|$ along an iteration sequence. -/
theorem IsIterationSeq.norm_sub_pos (h : IsIterationSeq a z) (n : ℕ) : 0 < ‖z n - (a n : ℂ)‖ :=
  (h n).1
/-- Strict unit-ball bound $\|z_n - a_n\| < 1$ along an iteration sequence. -/
theorem IsIterationSeq.norm_sub_lt_one (h : IsIterationSeq a z) (n : ℕ) : ‖z n - (a n : ℂ)‖ < 1 :=
  (h n).2.1
/-- Recurrence $z_{n+1} = (z_n - a_n)^{-1}$ along an iteration sequence. -/
theorem IsIterationSeq.succ_eq (h : IsIterationSeq a z) (n : ℕ) :
    z (n + 1) = (z n - (a n : ℂ))⁻¹ := (h n).2.2
/-- Nonvanishing $z_n - a_n \ne 0$ along an iteration sequence. -/
theorem IsIterationSeq.sub_ne_zero (h : IsIterationSeq a z) (n : ℕ) : z n - (a n : ℂ) ≠ 0 :=
  norm_pos_iff.mp (h.norm_sub_pos n)

/-- Every successor iterate $z_{n+1}$ in an iteration sequence satisfies $1 < \|z_{n+1}\|$. -/
theorem IsIterationSeq.one_lt_norm_succ (h : IsIterationSeq a z) (n : ℕ) : 1 < ‖z (n + 1)‖ := by
  rw [h.succ_eq n, norm_inv]; exact one_lt_inv_iff₀.mpr ⟨h.norm_sub_pos n, h.norm_sub_lt_one n⟩

/-- Every iterate $z_n$ with $1 \le n$ in an iteration sequence satisfies $1 < \|z_n\|$. -/
theorem IsIterationSeq.one_lt_norm_of_pos (h : IsIterationSeq a z) {n : ℕ} (hn : 1 ≤ n) :
    1 < ‖z n‖ := by rcases n with _ | k <;> [omega; exact h.one_lt_norm_succ k]

/-- Every iterate $z_n$ with $1 \le n$ in an iteration sequence is nonzero. -/
theorem IsIterationSeq.ne_zero_of_pos (h : IsIterationSeq a z) {n : ℕ} (hn : 1 ≤ n) : z n ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans (h.one_lt_norm_of_pos hn))

/-- Every partial quotient $a_{n+1}$ in an iteration sequence is nonzero. -/
theorem IsIterationSeq.partialQuot_ne_zero_succ (h : IsIterationSeq a z) (n : ℕ) :
    a (n + 1) ≠ 0 := fun ha ↦
  (h.one_lt_norm_succ n).not_gt (by simpa [ha] using h.norm_sub_lt_one (n + 1))

/-- Every partial quotient $a_n$ with $1 \le n$ in an iteration sequence is nonzero. -/
theorem IsIterationSeq.partialQuot_ne_zero_of_pos (h : IsIterationSeq a z) {n : ℕ} (hn : 1 ≤ n) :
    a n ≠ 0 := by rcases n with _ | k <;> [omega; exact h.partialQuot_ne_zero_succ k]

/-- Triangle-inequality bound $\|a_n\| \le \|z_n\| + 1$ along an iteration sequence. -/
theorem IsIterationSeq.norm_partialQuot_le (h : IsIterationSeq a z) (n : ℕ) :
    ‖(a n : ℂ)‖ ≤ ‖z n‖ + 1 :=
  (by ring_nf : ‖(a n : ℂ)‖ = ‖z n - (z n - (a n : ℂ))‖).trans_le
    ((norm_sub_le _ _).trans (add_le_add le_rfl (h.norm_sub_lt_one n).le))

/-- Shifting an iteration sequence by $m \in \mathbb{N}$ yields an iteration sequence. -/
theorem IsIterationSeq.shift (h : IsIterationSeq a z) (m : ℕ) :
    IsIterationSeq (fun k ↦ a (m + k)) (fun k ↦ z (m + k)) :=
  fun k ↦ by simpa only [Nat.add_assoc] using h (m + k)

end IterLemmas

/-- A pair $(a, z)$ is a continued fraction expansion of $z_0 \in \mathbb{C}$ over $\Gamma$ if
$z(0) = z_0$ and $z$ is an iteration sequence for $a$. -/
def IsCFExpansion (z₀ : ℂ) (a : ℕ → Γ) (z : ℕ → ℂ) : Prop :=
  z 0 = z₀ ∧ IsIterationSeq a z

/-- Definitional equation for `IsCFExpansion`. -/
theorem isCFExpansion_def (z₀ : ℂ) (a : ℕ → Γ) (z : ℕ → ℂ) :
    IsCFExpansion z₀ a z = (z 0 = z₀ ∧ IsIterationSeq a z) := by rfl
@[grind =] theorem isCFExpansion_iff {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} :
    IsCFExpansion z₀ a z ↔ z 0 = z₀ ∧ IsIterationSeq a z := by rfl

/-- Initial-value projection $z(0) = z_0$ of `IsCFExpansion`. -/
theorem IsCFExpansion.zero_eq {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} (h : IsCFExpansion z₀ a z) :
    z 0 = z₀ := h.1
/-- Iteration-sequence projection of `IsCFExpansion`. -/
theorem IsCFExpansion.isIterationSeq {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} (h : IsCFExpansion z₀ a z) :
    IsIterationSeq a z := h.2
/-- Shifting a continued fraction expansion by $m$ gives a continued fraction expansion of $z_m$. -/
theorem IsCFExpansion.shift {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} (h : IsCFExpansion z₀ a z) (m : ℕ) :
    IsCFExpansion (z m) (fun k ↦ a (m + k)) (fun k ↦ z (m + k)) :=
  ⟨rfl, h.isIterationSeq.shift m⟩

private lemma not_exists_iter_eq_div_of_isIterationSeq [IsDiscreteEuclideanSubring Γ]
    {a : ℕ → Γ} {z : ℕ → ℂ} (hz : IsIterationSeq a z) : ∀ m : ℕ, ¬∃ (k : ℕ) (p q : Γ),
      q ≠ 0 ∧ Complex.normSq (q : ℂ) = m ∧ z k = (p : ℂ) / (q : ℂ) := by
  intro m; refine Nat.strongRecOn m fun m ih ⟨k, p, q, hq, hmq, hzk⟩ ↦ ?_
  let q' : Γ := p - a k * q
  have hq_ne : (q : ℂ) ≠ 0 := Subtype.coe_ne_coe.mpr hq
  have hq'_coe : (q' : ℂ) = (q : ℂ) * (z k - (a k : ℂ)) := by
    change (p : ℂ) - (a k : ℂ) * (q : ℂ) = (q : ℂ) * (z k - (a k : ℂ)); rw [hzk]; field_simp [hq_ne]
  have hq'_ne : q' ≠ 0 := fun h0 ↦
    mul_ne_zero hq_ne (hz.sub_ne_zero k) (hq'_coe.symm.trans (by simp [h0]))
  have hq'_lt : ‖(q' : ℂ)‖ < ‖(q : ℂ)‖ := by
    rw [hq'_coe, norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hq_ne) (hz.norm_sub_lt_one k)
  obtain ⟨m', hm'⟩ := exists_nat_normSq Γ q'
  have hm'_lt : (m' : ℝ) < (m : ℝ) := by
    rw [← hm', ← hmq, normSq_eq_norm_sq, normSq_eq_norm_sq]
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hq'_lt
  have hzk1 : z (k + 1) = (q : ℂ) / (q' : ℂ) := by
    rw [hz.succ_eq k, show z k - (a k : ℂ) = (q' : ℂ) / (q : ℂ) by
      rw [hq'_coe, mul_div_cancel_left₀ _ hq_ne], inv_div]
  exact ih m' (by exact_mod_cast hm'_lt) ⟨k + 1, q, q', hq'_ne, hm', hzk1⟩

/-- If $z_0$ admits a continued fraction expansion over a discrete Euclidean subring $\Gamma$, then
$z_0$ lies outside `quotientSubfield Γ`. -/
theorem IsCFExpansion.not_mem_quotientSubfield [IsDiscreteEuclideanSubring Γ]
    {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} (h : IsCFExpansion z₀ a z) : z₀ ∉ quotientSubfield Γ := by
  intro hz₀
  obtain ⟨p, q, hq, hdiv⟩ := mem_quotientSubfield_iff.mp hz₀
  obtain ⟨m, hm⟩ := exists_nat_normSq Γ q
  exact not_exists_iter_eq_div_of_isIterationSeq h.isIterationSeq m
    ⟨0, p, q, hq, hm, h.zero_eq.trans hdiv⟩

/-- Every iterate $z_n$ of a continued fraction expansion over a discrete Euclidean subring $\Gamma$
lies outside `quotientSubfield Γ`. -/
theorem IsCFExpansion.iter_not_mem_quotientSubfield [IsDiscreteEuclideanSubring Γ]
    {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} (h : IsCFExpansion z₀ a z) (n : ℕ) :
    z n ∉ quotientSubfield Γ := (h.shift n).not_mem_quotientSubfield

/-- A function $f : \mathbb{C} \to \Gamma$ is an algorithm for continued fraction expansions over
$\Gamma$ if $\|\zeta - f(\zeta)\| < 1$ for every $\zeta \notin K$. -/
def IsCFAlgorithm (Γ : Subring ℂ) (f : ℂ → Γ) : Prop :=
  ∀ ζ ∉ quotientSubfield Γ, ‖ζ - (f ζ : ℂ)‖ < 1

/-- Definitional equation for `IsCFAlgorithm`. -/
theorem isCFAlgorithm_def (Γ : Subring ℂ) (f : ℂ → Γ) :
    IsCFAlgorithm Γ f = (∀ ζ ∉ quotientSubfield Γ, ‖ζ - (f ζ : ℂ)‖ < 1) := by rfl
@[grind =] theorem isCFAlgorithm_iff {f : ℂ → Γ} :
    IsCFAlgorithm Γ f ↔ ∀ ζ ∉ quotientSubfield Γ, ‖ζ - (f ζ : ℂ)‖ < 1 := by rfl

/-- Recursive iteration sequence $z_0, z_1, \dots$ produced by $f : \mathbb{C} \to \Gamma$ starting
at $z_0 \in \mathbb{C}$. -/
noncomputable def algIterSeq (z₀ : ℂ) (f : ℂ → Γ) : ℕ → ℂ
  | 0 => z₀
  | n + 1 => (algIterSeq z₀ f n - (f (algIterSeq z₀ f n) : ℂ))⁻¹

/-- Definitional case-split equation for `algIterSeq`. -/
theorem algIterSeq_def (z₀ : ℂ) (f : ℂ → Γ) (n : ℕ) : algIterSeq z₀ f n = match n with
    | 0 => z₀ | k + 1 => (algIterSeq z₀ f k - (f (algIterSeq z₀ f k) : ℂ))⁻¹ := by cases n <;> rfl
@[simp, grind =] theorem algIterSeq_zero (z₀ : ℂ) (f : ℂ → Γ) : algIterSeq z₀ f 0 = z₀ := by rfl
@[simp, grind =] theorem algIterSeq_succ (z₀ : ℂ) (f : ℂ → Γ) (n : ℕ) :
    algIterSeq z₀ f (n + 1) = (algIterSeq z₀ f n - (f (algIterSeq z₀ f n) : ℂ))⁻¹ := by rfl

/-- Sequence of partial quotients $a_n = f(z_n)$ produced by $f : \mathbb{C} \to \Gamma$ starting at
$z_0 \in \mathbb{C}$. -/
noncomputable def algPartialQuot (z₀ : ℂ) (f : ℂ → Γ) (n : ℕ) : Γ := f (algIterSeq z₀ f n)

/-- Definitional equation for `algPartialQuot`. -/
theorem algPartialQuot_def (z₀ : ℂ) (f : ℂ → Γ) :
    algPartialQuot z₀ f = fun n ↦ f (algIterSeq z₀ f n) := by rfl
@[simp, grind =] theorem algPartialQuot_apply (z₀ : ℂ) (f : ℂ → Γ) (n : ℕ) :
    algPartialQuot z₀ f n = f (algIterSeq z₀ f n) := by rfl

/-- Predicate that $(a, z)$ is the algorithmic continued fraction expansion of $z_0$ generated by a
continued fraction algorithm $f : \mathbb{C} \to \Gamma$. -/
def IsAlgorithmicCFExpansion (z₀ : ℂ) (f : ℂ → Γ) (a : ℕ → Γ) (z : ℕ → ℂ) : Prop :=
  IsCFAlgorithm Γ f ∧ IsCFExpansion z₀ a z ∧ ∀ n : ℕ, a n = f (z n)

/-- Definitional equation for `IsAlgorithmicCFExpansion`. -/
theorem isAlgorithmicCFExpansion_def (z₀ : ℂ) (f : ℂ → Γ) (a : ℕ → Γ) (z : ℕ → ℂ) :
    IsAlgorithmicCFExpansion z₀ f a z =
      (IsCFAlgorithm Γ f ∧ IsCFExpansion z₀ a z ∧ ∀ n : ℕ, a n = f (z n)) := by rfl
@[grind =] theorem isAlgorithmicCFExpansion_iff {z₀ : ℂ} {f : ℂ → Γ} {a : ℕ → Γ} {z : ℕ → ℂ} :
    IsAlgorithmicCFExpansion z₀ f a z ↔
      IsCFAlgorithm Γ f ∧ IsCFExpansion z₀ a z ∧ ∀ n : ℕ, a n = f (z n) := by rfl

/-- Algorithm validity projection of `IsAlgorithmicCFExpansion`. -/
theorem IsAlgorithmicCFExpansion.isCFAlgorithm {z₀ : ℂ} {f : ℂ → Γ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (h : IsAlgorithmicCFExpansion z₀ f a z) : IsCFAlgorithm Γ f := h.1
/-- Continued fraction expansion projection of `IsAlgorithmicCFExpansion`. -/
theorem IsAlgorithmicCFExpansion.isCFExpansion {z₀ : ℂ} {f : ℂ → Γ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (h : IsAlgorithmicCFExpansion z₀ f a z) : IsCFExpansion z₀ a z := h.2.1
/-- Partial-quotient evaluation projection $a_n = f(z_n)$ of `IsAlgorithmicCFExpansion`. -/
theorem IsAlgorithmicCFExpansion.partialQuot_eq {z₀ : ℂ} {f : ℂ → Γ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (h : IsAlgorithmicCFExpansion z₀ f a z) (n : ℕ) : a n = f (z n) := h.2.2 n

/-- Every continued fraction algorithm $f : \mathbb{C} \to \Gamma$ produces a valid algorithmic
continued fraction expansion on every $z_0 \notin K$. -/
theorem isAlgorithmicCFExpansion_algPartialQuot {z₀ : ℂ} {f : ℂ → Γ}
    (hz₀ : z₀ ∉ quotientSubfield Γ) (hf : IsCFAlgorithm Γ f) :
    IsAlgorithmicCFExpansion z₀ f (algPartialQuot z₀ f) (algIterSeq z₀ f) := by
  have hnotmem : ∀ n : ℕ, algIterSeq z₀ f n ∉ quotientSubfield Γ := fun n ↦ by
    induction n with
    | zero => exact hz₀
    | succ k ih => rw [algIterSeq_succ]; exact not_mem_quotientSubfield_sub_inv ih _
  refine ⟨hf, ⟨rfl, fun n ↦ ⟨?_, ?_, rfl⟩⟩, fun _ ↦ rfl⟩
  · rw [algPartialQuot_apply, norm_pos_iff, sub_ne_zero]
    exact fun heq ↦ hnotmem n (heq ▸ coe_mem_quotientSubfield Γ _)
  · rw [algPartialQuot_apply]; exact hf (algIterSeq z₀ f n) (hnotmem n)

end Subring

/-- Nearest-integer continued fraction algorithm assigning to each $z \in \mathbb{C}$ an element of
$\Gamma$ minimizing $\|z - \gamma\|$. -/
noncomputable def nearestIntAlgorithm (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] (z : ℂ) : Γ :=
  (exists_mem_norm_sub_eq_infDist Γ z).choose
/-- Definitional equation for `nearestIntAlgorithm`. -/
theorem nearestIntAlgorithm_def (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] (z : ℂ) :
    nearestIntAlgorithm Γ z = (exists_mem_norm_sub_eq_infDist Γ z).choose := by rfl
/-- `nearestIntAlgorithm Γ z` realizes `Metric.infDist z (Γ : Set ℂ)`. -/
theorem norm_sub_nearestIntAlgorithm_eq_infDist (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ]
    (z : ℂ) : ‖z - (nearestIntAlgorithm Γ z : ℂ)‖ = Metric.infDist z (Γ : Set ℂ) :=
  (exists_mem_norm_sub_eq_infDist Γ z).choose_spec
/-- Uniform error bound $\|z - f(z)\| \le r_0(\Gamma)$ for `nearestIntAlgorithm`. -/
theorem norm_sub_nearestIntAlgorithm_le_coveringRadius (Γ : Subring ℂ)
    [IsDiscreteEuclideanSubring Γ] (z : ℂ) :
    ‖z - (nearestIntAlgorithm Γ z : ℂ)‖ ≤ coveringRadius Γ :=
  (norm_sub_nearestIntAlgorithm_eq_infDist Γ z).trans_le
    (infDist_le_coveringRadius IsDiscreteEuclideanSubring.span_eq_top z)
/-- `nearestIntAlgorithm` is a continued fraction algorithm over any discrete Euclidean
subring $\Gamma \le \mathbb{C}$. -/
theorem isCFAlgorithm_nearestIntAlgorithm (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] :
    IsCFAlgorithm Γ (nearestIntAlgorithm Γ) :=
  fun ζ _ ↦ (norm_sub_nearestIntAlgorithm_le_coveringRadius Γ ζ).trans_lt (coveringRadius_lt_one Γ)

/-- For $r > r_0(\Gamma)$ and $z \in \mathbb{C}$, there exists an element of $\Gamma$ at maximal
distance from $z$ among all elements of $\Gamma$ strictly within distance $r$ of $z$. -/
theorem exists_mem_norm_sub_lt_and_forall_le (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ]
    {r : ℝ} (hr₀ : coveringRadius Γ < r) (z : ℂ) :
    ∃ a : Γ, ‖z - (a : ℂ)‖ < r ∧ ∀ b : Γ, ‖z - (b : ℂ)‖ < r → ‖z - (b : ℂ)‖ ≤ ‖z - (a : ℂ)‖ := by
  have hfin : {a : Γ | ‖z - (a : ℂ)‖ < r}.Finite :=
    (finite_setOf_norm_sub_le Γ z r).subset fun _ ha ↦
      Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp ha))
  obtain ⟨a₀, ha₀⟩ :=
    exists_mem_norm_sub_lt_of_coveringRadius_lt IsDiscreteEuclideanSubring.span_eq_top hr₀ z
  classical
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image hfin.toFinset (fun b : Γ ↦ ‖z - (b : ℂ)‖)
    ⟨a₀, hfin.mem_toFinset.mpr ha₀⟩
  exact ⟨a, hfin.mem_toFinset.mp ha_mem, fun b hb ↦ ha_max b (hfin.mem_toFinset.mpr hb)⟩

/-- Farthest-within-$r$ selection map assigning to each $z \in \mathbb{C}$ a point of $\Gamma$ at
maximal distance from $z$ within the open ball of radius $r > r_0(\Gamma)$. -/
noncomputable def farthestWithinAlgorithm (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ]
    (r : ℝ) (hr₀ : coveringRadius Γ < r) (z : ℂ) : Γ :=
  (exists_mem_norm_sub_lt_and_forall_le Γ hr₀ z).choose
/-- Definitional equation for `farthestWithinAlgorithm`. -/
theorem farthestWithinAlgorithm_def (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ]
    (r : ℝ) (hr₀ : coveringRadius Γ < r) (z : ℂ) :
    farthestWithinAlgorithm Γ r hr₀ z =
      (exists_mem_norm_sub_lt_and_forall_le Γ hr₀ z).choose := by rfl
/-- `farthestWithinAlgorithm Γ r hr₀ z` lies strictly within distance $r$ of $z$. -/
theorem norm_sub_farthestWithinAlgorithm_lt (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ]
    {r : ℝ} (hr₀ : coveringRadius Γ < r) (z : ℂ) :
    ‖z - (farthestWithinAlgorithm Γ r hr₀ z : ℂ)‖ < r :=
  (exists_mem_norm_sub_lt_and_forall_le Γ hr₀ z).choose_spec.1
/-- `farthestWithinAlgorithm Γ r hr₀ z` maximizes $\|z - a\|$ among all $a \in \Gamma$ satisfying
$\|z - a\| < r$. -/
theorem le_norm_sub_farthestWithinAlgorithm (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ]
    {r : ℝ} (hr₀ : coveringRadius Γ < r) (z : ℂ) {b : Γ} (hb : ‖z - (b : ℂ)‖ < r) :
    ‖z - (b : ℂ)‖ ≤ ‖z - (farthestWithinAlgorithm Γ r hr₀ z : ℂ)‖ :=
  (exists_mem_norm_sub_lt_and_forall_le Γ hr₀ z).choose_spec.2 b hb
/-- For $r_0(\Gamma) < r \le 1$, `farthestWithinAlgorithm` is a continued fraction algorithm
over $\Gamma$. -/
theorem isCFAlgorithm_farthestWithinAlgorithm (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ]
    {r : ℝ} (hr₀ : coveringRadius Γ < r) (hr₁ : r ≤ 1) :
    IsCFAlgorithm Γ (farthestWithinAlgorithm Γ r hr₀) :=
  fun ζ _ ↦ (norm_sub_farthestWithinAlgorithm_lt Γ hr₀ ζ).trans_le hr₁

/-- For every $z_0 \notin K$ and every radius $r$ with $r_0(\Gamma) < r \le 1$, there exists a
continued fraction expansion $(a, z)$ of $z_0$ satisfying $\|z_n - a_n\| < r$ for all
$n \in \mathbb{N}$. -/
theorem exists_isCFExpansion_norm_sub_lt {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ]
    {z₀ : ℂ} {r : ℝ} (hz₀ : z₀ ∉ quotientSubfield Γ) (hr₀ : coveringRadius Γ < r) (hr₁ : r ≤ 1) :
    ∃ (a : ℕ → Γ) (z : ℕ → ℂ), IsCFExpansion z₀ a z ∧ ∀ n : ℕ, ‖z n - (a n : ℂ)‖ < r := by
  let f := farthestWithinAlgorithm Γ r hr₀
  have halg := isAlgorithmicCFExpansion_algPartialQuot hz₀
    (isCFAlgorithm_farthestWithinAlgorithm Γ hr₀ hr₁)
  exact ⟨algPartialQuot z₀ f, algIterSeq z₀ f, halg.isCFExpansion, fun n ↦
    norm_sub_farthestWithinAlgorithm_lt Γ hr₀ (algIterSeq z₀ f n)⟩

/-! ### 2. Associated $\mathcal{Q}$-pair and convergent matrices -/

section Semiring

variable {R : Type*} [Semiring R]

/-- Numerator sequence $p_n$ ($n \ge 0$) of the $\mathcal{Q}$-pair of $a : \mathbb{N} \to R$. -/
def convNum (a : ℕ → R) : ℕ → R
  | 0 => a 0 | 1 => a 1 * a 0 + 1 | n + 2 => a (n + 2) * convNum a (n + 1) + convNum a n
/-- Definitional case-split equation for `convNum`. -/
theorem convNum_def (a : ℕ → R) (n : ℕ) : convNum a n = match n with
    | 0 => a 0 | 1 => a 1 * a 0 + 1 | k + 2 => a (k + 2) * convNum a (k + 1) + convNum a k := by
  rcases n with _ | _ | k <;> rfl

/-- Shifted numerator sequence $p_{n-1}$ ($n \ge 0$, $p_{-1} = 1$) of $a : \mathbb{N} \to R$. -/
def convNumPrev (a : ℕ → R) : ℕ → R | 0 => 1 | n + 1 => convNum a n
/-- Definitional case-split equation for `convNumPrev`. -/
theorem convNumPrev_def (a : ℕ → R) (n : ℕ) : convNumPrev a n = match n with
    | 0 => 1 | k + 1 => convNum a k := by cases n <;> rfl

/-- Denominator sequence $q_n$ ($n \ge 0$) of the $\mathcal{Q}$-pair of $a : \mathbb{N} \to R$. -/
def convDen (a : ℕ → R) : ℕ → R
  | 0 => 1 | 1 => a 1 | n + 2 => a (n + 2) * convDen a (n + 1) + convDen a n
/-- Definitional case-split equation for `convDen`. -/
theorem convDen_def (a : ℕ → R) (n : ℕ) : convDen a n = match n with
    | 0 => 1 | 1 => a 1 | k + 2 => a (k + 2) * convDen a (k + 1) + convDen a k := by
  rcases n with _ | _ | k <;> rfl

/-- Shifted denominator sequence $q_{n-1}$ ($n \ge 0$, $q_{-1} = 0$) of $a : \mathbb{N} \to R$. -/
def convDenPrev (a : ℕ → R) : ℕ → R | 0 => 0 | n + 1 => convDen a n
/-- Definitional case-split equation for `convDenPrev`. -/
theorem convDenPrev_def (a : ℕ → R) (n : ℕ) : convDenPrev a n = match n with
    | 0 => 0 | k + 1 => convDen a k := by cases n <;> rfl

@[simp, grind =] theorem convNum_zero (a : ℕ → R) : convNum a 0 = a 0 := by rfl
@[simp, grind =] theorem convNum_one (a : ℕ → R) : convNum a 1 = a 1 * a 0 + 1 := by rfl
@[simp, grind =] theorem convNum_add_two (a : ℕ → R) (n : ℕ) :
    convNum a (n + 2) = a (n + 2) * convNum a (n + 1) + convNum a n := by rfl
@[simp, grind =] theorem convNumPrev_zero (a : ℕ → R) : convNumPrev a 0 = 1 := by rfl
@[simp, grind =] theorem convNumPrev_succ (a : ℕ → R) (n : ℕ) :
    convNumPrev a (n + 1) = convNum a n := by rfl
@[simp, grind =] theorem convDen_zero (a : ℕ → R) : convDen a 0 = 1 := by rfl
@[simp, grind =] theorem convDen_one (a : ℕ → R) : convDen a 1 = a 1 := by rfl
@[simp, grind =] theorem convDen_add_two (a : ℕ → R) (n : ℕ) :
    convDen a (n + 2) = a (n + 2) * convDen a (n + 1) + convDen a n := by rfl
@[simp, grind =] theorem convDenPrev_zero (a : ℕ → R) : convDenPrev a 0 = 0 := by rfl
@[simp, grind =] theorem convDenPrev_succ (a : ℕ → R) (n : ℕ) :
    convDenPrev a (n + 1) = convDen a n := by rfl

/-- Uniform step recurrence $p_{n+1} = a_{n+1} p_n + p_{n-1}$ for all $n \in \mathbb{N}$. -/
theorem convNum_succ (a : ℕ → R) (n : ℕ) :
    convNum a (n + 1) = a (n + 1) * convNum a n + convNumPrev a n := by cases n <;> rfl
/-- Uniform step recurrence $q_{n+1} = a_{n+1} q_n + q_{n-1}$ for all $n \in \mathbb{N}$. -/
theorem convDen_succ (a : ℕ → R) (n : ℕ) :
    convDen a (n + 1) = a (n + 1) * convDen a n + convDenPrev a n := by
  rcases n with _ | n <;> [simp; rfl]

private lemma convNumPrev_eq_pred (a : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    convNumPrev a n = convNum a (n - 1) := by rcases n with _ | k <;> [omega; rfl]
private lemma convDenPrev_eq_pred (a : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    convDenPrev a n = convDen a (n - 1) := by rcases n with _ | k <;> [omega; rfl]

end Semiring

/-- Determinant identity $p_n q_{n-1} - p_{n-1} q_n = (-1)^{n+1}$ for the $\mathcal{Q}$-pair over a
commutative ring. -/
theorem convNum_mul_convDenPrev_sub {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    convNum a n * convDenPrev a n - convNumPrev a n * convDen a n = (-1 : R) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [convNum_succ, convDen_succ, convNumPrev_succ, convDenPrev_succ, pow_succ]
    linear_combination -ih

section Matrices

variable {Γ : Subring ℂ}

@[simp, norm_cast] theorem coe_convNum (a : ℕ → Γ) (n : ℕ) :
    (↑(convNum a n) : ℂ) = convNum (fun k ↦ (a k : ℂ)) n := by
  induction n using Nat.strongRecOn with | ind n ih =>
    rcases n with _ | _ | k <;> [rfl; simp; rw [convNum_add_two, convNum_add_two, Subring.coe_add,
      Subring.coe_mul, ih (k + 1) (by omega), ih k (by omega)]]
@[simp, norm_cast] theorem coe_convNumPrev (a : ℕ → Γ) (n : ℕ) :
    (↑(convNumPrev a n) : ℂ) = convNumPrev (fun k ↦ (a k : ℂ)) n := by cases n <;> simp
@[simp, norm_cast] theorem coe_convDen (a : ℕ → Γ) (n : ℕ) :
    (↑(convDen a n) : ℂ) = convDen (fun k ↦ (a k : ℂ)) n := by
  induction n using Nat.strongRecOn with | ind n ih =>
    rcases n with _ | _ | k <;> [simp; rfl; rw [convDen_add_two, convDen_add_two, Subring.coe_add,
      Subring.coe_mul, ih (k + 1) (by omega), ih k (by omega)]]
@[simp, norm_cast] theorem coe_convDenPrev (a : ℕ → Γ) (n : ℕ) :
    (↑(convDenPrev a n) : ℂ) = convDenPrev (fun k ↦ (a k : ℂ)) n := by cases n <;> simp

/-- Convergent matrix $g_n = \begin{pmatrix} p_n & p_{n-1} \\ q_n & q_{n-1} \end{pmatrix} \in
\mathrm{M}(2, \mathbb{C})$ associated with $a : \mathbb{N} \to \Gamma$. -/
def cfMatrix (a : ℕ → Γ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  twoByTwo (↑(convNum a n) : ℂ) (↑(convNumPrev a n) : ℂ)
    (↑(convDen a n) : ℂ) (↑(convDenPrev a n) : ℂ)
/-- Definitional equation for `cfMatrix`. -/
theorem cfMatrix_def (a : ℕ → Γ) (n : ℕ) :
    cfMatrix a n = twoByTwo (↑(convNum a n) : ℂ) (↑(convNumPrev a n) : ℂ)
      (↑(convDen a n) : ℂ) (↑(convDenPrev a n) : ℂ) := by rfl
@[simp, grind =] theorem cfMatrix_zero_zero (a : ℕ → Γ) (n : ℕ) :
    cfMatrix a n 0 0 = (↑(convNum a n) : ℂ) := by rw [cfMatrix_def, twoByTwo_zero_zero]
@[simp, grind =] theorem cfMatrix_zero_one (a : ℕ → Γ) (n : ℕ) :
    cfMatrix a n 0 1 = (↑(convNumPrev a n) : ℂ) := by rw [cfMatrix_def, twoByTwo_zero_one]
@[simp, grind =] theorem cfMatrix_one_zero (a : ℕ → Γ) (n : ℕ) :
    cfMatrix a n 1 0 = (↑(convDen a n) : ℂ) := by rw [cfMatrix_def, twoByTwo_one_zero]
@[simp, grind =] theorem cfMatrix_one_one (a : ℕ → Γ) (n : ℕ) :
    cfMatrix a n 1 1 = (↑(convDenPrev a n) : ℂ) := by rw [cfMatrix_def, twoByTwo_one_one]

/-- Initial convergent matrix $g_0 = \begin{pmatrix} a_0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
theorem cfMatrix_zero (a : ℕ → Γ) : cfMatrix a 0 = twoByTwo (a 0 : ℂ) 1 1 0 := by
  rw [cfMatrix_def, convNum_zero, convNumPrev_zero, convDen_zero, convDenPrev_zero,
    OneMemClass.coe_one, ZeroMemClass.coe_zero]

/-- Multiplicative step $g_{n+1} = g_n \begin{pmatrix} a_{n+1} & 1 \\ 1 & 0 \end{pmatrix}$ for
`cfMatrix`. -/
theorem cfMatrix_succ (a : ℕ → Γ) (n : ℕ) :
    cfMatrix a (n + 1) = cfMatrix a n * twoByTwo (a (n + 1) : ℂ) 1 1 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, cfMatrix_zero_zero,
      cfMatrix_zero_one, cfMatrix_one_zero, cfMatrix_one_one, twoByTwo_zero_zero,
      twoByTwo_zero_one, twoByTwo_one_zero, twoByTwo_one_one, coe_convNum,
      coe_convNumPrev, coe_convDen, coe_convDenPrev, convNum_succ, convDen_succ, convNumPrev_succ,
      convDenPrev_succ, Subring.coe_add, Subring.coe_mul] <;> ring

/-- Determinant formula $\det(g_n) = (-1)^{n+1}$ for `cfMatrix`. -/
theorem det_cfMatrix (a : ℕ → Γ) (n : ℕ) : (cfMatrix a n).det = (-1 : ℂ) ^ (n + 1) := by
  rw [cfMatrix_def, det_twoByTwo, coe_convNum, coe_convDenPrev, coe_convNumPrev, coe_convDen]
  exact convNum_mul_convDenPrev_sub (fun k ↦ (a k : ℂ)) n
/-- Every convergent matrix `cfMatrix a n` has determinant $1$ or $-1$. -/
theorem det_cfMatrix_eq_one_or_neg_one (a : ℕ → Γ) (n : ℕ) :
    (cfMatrix a n).det = 1 ∨ (cfMatrix a n).det = -1 :=
  det_cfMatrix a n ▸ neg_one_pow_eq_or ℂ (n + 1)
/-- Every convergent matrix `cfMatrix a n` belongs to $\mathrm{M}(2, \Gamma)$. -/
theorem cfMatrix_mem_subringMatrixAddSubgroup (a : ℕ → Γ) (n : ℕ) :
    cfMatrix a n ∈ subringMatrixAddSubgroup Γ := by
  rw [mem_subringMatrixAddSubgroup_iff]; intro i j; fin_cases i <;> fin_cases j
  · rw [Fin.zero_eta, cfMatrix_zero_zero]; exact (convNum a n).2
  · rw [Fin.zero_eta, Fin.mk_one, cfMatrix_zero_one]; exact (convNumPrev a n).2
  · rw [Fin.mk_one, Fin.zero_eta, cfMatrix_one_zero]; exact (convDen a n).2
  · rw [Fin.mk_one, cfMatrix_one_one]; exact (convDenPrev a n).2

private lemma mul_adjugate_twoByTwo {p p' q q' s : Γ} (hdet : p * q' - p' * q = s)
    (hsq : s * s = 1) :
    twoByTwo p p' q q' * (s • twoByTwo q' (-p') (-q) p) = 1 ∧
      (s • twoByTwo q' (-p') (-q) p) * twoByTwo p p' q q' = 1 := by
  constructor <;> refine Matrix.ext fun i j ↦ ?_ <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      smul_eq_mul, twoByTwo_zero_zero, twoByTwo_zero_one, twoByTwo_one_zero,
      twoByTwo_one_one, Matrix.one_apply, zero_ne_one, one_ne_zero, ↓reduceIte] <;>
    first | linear_combination s * hdet + hsq | ring

/-- Invertible convergent matrix $g_n \in \mathrm{GL}(2, \Gamma)$ associated with
$a : \mathbb{N} \to \Gamma$. -/
def cfGLMatrix (a : ℕ → Γ) (n : ℕ) : Matrix.GeneralLinearGroup (Fin 2) Γ where
  val := twoByTwo (convNum a n) (convNumPrev a n) (convDen a n) (convDenPrev a n)
  inv := ((-1 : Γ) ^ (n + 1)) •
    twoByTwo (convDenPrev a n) (-convNumPrev a n) (-convDen a n) (convNum a n)
  val_inv := (mul_adjugate_twoByTwo (convNum_mul_convDenPrev_sub a n)
    (by rw [← mul_pow, neg_one_mul, neg_neg, one_pow])).1
  inv_val := (mul_adjugate_twoByTwo (convNum_mul_convDenPrev_sub a n)
    (by rw [← mul_pow, neg_one_mul, neg_neg, one_pow])).2
/-- Underlying $2 \times 2$ matrix over $\Gamma$ of `cfGLMatrix`. -/
theorem cfGLMatrix_val (a : ℕ → Γ) (n : ℕ) :
    (cfGLMatrix a n : Matrix (Fin 2) (Fin 2) Γ) =
      twoByTwo (convNum a n) (convNumPrev a n) (convDen a n) (convDenPrev a n) := by rfl
@[simp, grind =] theorem cfGLMatrix_zero_zero (a : ℕ → Γ) (n : ℕ) :
    cfGLMatrix a n 0 0 = convNum a n := by rw [cfGLMatrix_val, twoByTwo_zero_zero]
@[simp, grind =] theorem cfGLMatrix_zero_one (a : ℕ → Γ) (n : ℕ) :
    cfGLMatrix a n 0 1 = convNumPrev a n := by rw [cfGLMatrix_val, twoByTwo_zero_one]
@[simp, grind =] theorem cfGLMatrix_one_zero (a : ℕ → Γ) (n : ℕ) :
    cfGLMatrix a n 1 0 = convDen a n := by rw [cfGLMatrix_val, twoByTwo_one_zero]
@[simp, grind =] theorem cfGLMatrix_one_one (a : ℕ → Γ) (n : ℕ) :
    cfGLMatrix a n 1 1 = convDenPrev a n := by rw [cfGLMatrix_val, twoByTwo_one_one]
/-- Each entry of `cfGLMatrix a n`, coerced from $\Gamma$ to $\mathbb{C}$, coincides with the
corresponding entry of `cfMatrix a n`. -/
@[simp] theorem coe_cfGLMatrix_apply (a : ℕ → Γ) (n : ℕ) (i j : Fin 2) :
    ((cfGLMatrix a n i j : Γ) : ℂ) = cfMatrix a n i j := by fin_cases i <;> fin_cases j <;> simp
/-- Mapping `cfGLMatrix a n` entrywise into $\mathbb{C}$ recovers `cfMatrix a n`. -/
theorem map_cfGLMatrix (a : ℕ → Γ) (n : ℕ) :
    (cfGLMatrix a n : Matrix (Fin 2) (Fin 2) Γ).map Γ.subtype = cfMatrix a n := by
  ext i j; exact coe_cfGLMatrix_apply a n i j

/-! ### 3. Convergent identities, denominator growth, relative errors, and neat subsets -/

private lemma mul_iter_succ_eq_add_one {a : ℕ → Γ} {z : ℕ → ℂ} (hz : IsIterationSeq a z) (n : ℕ) :
    z (n + 1) * z n = z (n + 1) * (a n : ℂ) + 1 := by
  have hmul : z (n + 1) * (z n - (a n : ℂ)) = 1 := by
    rw [hz.succ_eq n, inv_mul_cancel₀ (hz.sub_ne_zero n)]
  linear_combination hmul
private lemma one_lt_prod_norm_iter_succ {a : ℕ → Γ} {z : ℕ → ℂ} (hz : IsIterationSeq a z) (n : ℕ) :
    1 < ∏ k ∈ Finset.range (n + 1), ‖z (k + 1)‖ := by
  induction n with
  | zero => simpa using hz.one_lt_norm_succ 0
  | succ k ih =>
    rw [Finset.prod_range_succ]; exact one_lt_mul_of_lt_of_le ih (hz.one_lt_norm_succ (k + 1)).le
private lemma cassini_coe (a : ℕ → Γ) (n : ℕ) :
    (↑(convNum a n) : ℂ) * (↑(convDenPrev a n) : ℂ) -
      (↑(convNumPrev a n) : ℂ) * (↑(convDen a n) : ℂ) = (-1 : ℂ) ^ (n + 1) := by
  simpa only [coe_convNum, coe_convDenPrev, coe_convNumPrev, coe_convDen] using
    convNum_mul_convDenPrev_sub (fun k ↦ (a k : ℂ)) n

/-- Product identity $z_{n+1} q_n + q_{n-1} = z_1 \cdots z_{n+1}$ along a continued fraction
expansion. -/
theorem iter_mul_convDen_add_convDenPrev {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (h : IsCFExpansion z₀ a z) (n : ℕ) :
    z (n + 1) * (↑(convDen a n) : ℂ) + (↑(convDenPrev a n) : ℂ) =
      ∏ k ∈ Finset.range (n + 1), z (k + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih, coe_convDen, convDen_succ, coe_convDenPrev,
      convDenPrev_succ, ← coe_convDen, ← coe_convDenPrev]
    linear_combination -((↑(convDen a k) : ℂ) * mul_iter_succ_eq_add_one h.isIterationSeq (k + 1))

/-- The denominator combination $z_{n+1} q_n + q_{n-1}$ is nonzero for every $n \in \mathbb{N}$. -/
theorem iter_mul_convDen_add_convDenPrev_ne_zero {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (h : IsCFExpansion z₀ a z) (n : ℕ) :
    z (n + 1) * (↑(convDen a n) : ℂ) + (↑(convDenPrev a n) : ℂ) ≠ 0 := by
  rw [iter_mul_convDen_add_convDenPrev h n]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ h.isIterationSeq.ne_zero_of_pos (by omega)

/-- Möbius reconstruction identity $(z_{n+1} q_n + q_{n-1}) z_0 = z_{n+1} p_n + p_{n-1}$ along a
continued fraction expansion. -/
theorem iter_mul_convDen_add_convDenPrev_mul {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (h : IsCFExpansion z₀ a z) (n : ℕ) :
    (z (n + 1) * (↑(convDen a n) : ℂ) + (↑(convDenPrev a n) : ℂ)) * z₀ =
      z (n + 1) * (↑(convNum a n) : ℂ) + (↑(convNumPrev a n) : ℂ) := by
  induction n with
  | zero =>
    simp only [convDen_zero, convDenPrev_zero, convNum_zero, convNumPrev_zero,
      OneMemClass.coe_one, ZeroMemClass.coe_zero, mul_one, add_zero, ← h.zero_eq]
    exact mul_iter_succ_eq_add_one h.isIterationSeq 0
  | succ k ih =>
    rw [coe_convDen, convDen_succ, coe_convDenPrev, convDenPrev_succ, coe_convNum, convNum_succ,
      coe_convNumPrev, convNumPrev_succ, ← coe_convDen, ← coe_convDenPrev, ← coe_convNum,
      ← coe_convNumPrev]
    have hstep := mul_iter_succ_eq_add_one h.isIterationSeq (k + 1)
    linear_combination z (k + 2) * ih - ((↑(convDen a k) : ℂ) * z₀ - (↑(convNum a k) : ℂ)) * hstep

/-- Error-product formula $q_n z_0 - p_n = (-1)^n (z_1 \cdots z_{n+1})^{-1}$ for all
$n \in \mathbb{N}$ along a continued fraction expansion. -/
theorem convDen_mul_sub_convNum {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (h : IsCFExpansion z₀ a z) (n : ℕ) :
    (↑(convDen a n) : ℂ) * z₀ - (↑(convNum a n) : ℂ) =
      (-1 : ℂ) ^ n * (∏ k ∈ Finset.range (n + 1), z (k + 1))⁻¹ := by
  let P : ℂ := ∏ k ∈ Finset.range (n + 1), z (k + 1)
  have hP_eq : z (n + 1) * (↑(convDen a n) : ℂ) + (↑(convDenPrev a n) : ℂ) = P :=
    iter_mul_convDen_add_convDenPrev h n
  have hP_ne : P ≠ 0 := hP_eq ▸ iter_mul_convDen_add_convDenPrev_ne_zero h n
  have hmul : P * ((↑(convDen a n) : ℂ) * z₀ - (↑(convNum a n) : ℂ)) = (-1 : ℂ) ^ n := by
    have hm := iter_mul_convDen_add_convDenPrev_mul h n
    have hpow : -((-1 : ℂ) ^ (n + 1)) = (-1 : ℂ) ^ n := by rw [pow_succ]; ring
    linear_combination -hP_eq * ((↑(convDen a n) : ℂ) * z₀ - (↑(convNum a n) : ℂ)) +
      (↑(convDen a n) : ℂ) * hm - cassini_coe a n + hpow
  exact mul_left_cancel₀ hP_ne
    (hmul.trans (by rw [← mul_assoc, mul_comm P ((-1 : ℂ) ^ n), mul_assoc, mul_inv_cancel₀ hP_ne,
      mul_one]))

/-- Every convergent denominator $q_n$ of a continued fraction expansion over a discrete Euclidean
subring $\Gamma$ is nonzero. -/
theorem IsCFExpansion.convDen_ne_zero [IsDiscreteEuclideanSubring Γ]
    {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} (h : IsCFExpansion z₀ a z) (n : ℕ) : convDen a n ≠ 0 := by
  intro hq0
  have hid := convDen_mul_sub_convNum h n
  rw [hq0, ZeroMemClass.coe_zero, zero_mul, zero_sub] at hid
  have hnorm : ‖(↑(convNum a n) : ℂ)‖ = (∏ k ∈ Finset.range (n + 1), ‖z (k + 1)‖)⁻¹ := by
    simpa only [norm_neg, norm_mul, norm_pow, norm_one, one_pow, one_mul, norm_inv,
      Complex.norm_prod] using congrArg norm hid
  have hgt1 : 1 < ∏ k ∈ Finset.range (n + 1), ‖z (k + 1)‖ :=
    one_lt_prod_norm_iter_succ h.isIterationSeq n
  have hp_pos : 0 < ‖(↑(convNum a n) : ℂ)‖ := by rw [hnorm]; positivity
  have hp_ne : convNum a n ≠ 0 := fun hp0 ↦ hp_pos.ne' (by simp [hp0])
  exact (hnorm ▸ inv_lt_one_of_one_lt₀ hgt1).not_ge (one_le_norm_of_ne_zero hp_ne)
/-- Every convergent denominator $(q_n : \mathbb{C})$ of a continued fraction expansion over a
discrete Euclidean subring $\Gamma$ is nonzero in $\mathbb{C}$. -/
theorem IsCFExpansion.coe_convDen_ne_zero [IsDiscreteEuclideanSubring Γ]
    {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} (h : IsCFExpansion z₀ a z) (n : ℕ) :
    (↑(convDen a n) : ℂ) ≠ 0 := Subtype.coe_ne_coe.mpr (h.convDen_ne_zero n)

private lemma coe_convDen_ne_zero_of_norm_convDenPrev_le {a : ℕ → Γ} {n : ℕ}
    (hq : ‖(↑(convDenPrev a n) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖) : (↑(convDen a n) : ℂ) ≠ 0 := by
  intro hq0
  have hqp0 : (↑(convDenPrev a n) : ℂ) = 0 := norm_le_zero_iff.mp (by simpa [hq0] using hq)
  have hcas := cassini_coe a n
  rw [hq0, hqp0, mul_zero, mul_zero, sub_self] at hcas
  exact pow_ne_zero (n + 1) (neg_ne_zero.mpr one_ne_zero) hcas.symm

/-- Quantitative approximation bound: if $\|q_{n-1}\| \le \|q_n\|$, then
$\|z_0 - p_n / q_n\| \le \|q_n\|^{-2} (\|z_{n+1}\| - \|q_{n-1} / q_n\|)^{-1}$. -/
theorem norm_sub_convergent_le {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} (h : IsCFExpansion z₀ a z) {n : ℕ}
    (hq : ‖(↑(convDenPrev a n) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖) :
    ‖z₀ - (↑(convNum a n) : ℂ) / (↑(convDen a n) : ℂ)‖ ≤
      (‖(↑(convDen a n) : ℂ)‖ ^ 2)⁻¹ *
        (‖z (n + 1)‖ - ‖(↑(convDenPrev a n) : ℂ) / (↑(convDen a n) : ℂ)‖)⁻¹ := by
  let q : ℂ := (↑(convDen a n) : ℂ); let q' : ℂ := (↑(convDenPrev a n) : ℂ)
  let p : ℂ := (↑(convNum a n) : ℂ)
  have hq_ne : q ≠ 0 := coe_convDen_ne_zero_of_norm_convDenPrev_le hq
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
  have hratio_le : ‖q' / q‖ ≤ 1 := by rw [norm_div]; exact (div_le_one hq_pos).mpr hq
  have hdiff_pos : 0 < ‖z (n + 1)‖ - ‖q' / q‖ := by linarith [h.isIterationSeq.one_lt_norm_succ n]
  have hrev : ‖z (n + 1)‖ - ‖q' / q‖ ≤ ‖z (n + 1) + q' / q‖ := by
    simpa only [add_sub_cancel_right, tsub_le_iff_right] using
      norm_sub_le (z (n + 1) + q' / q) (q' / q)
  have hprod_le : ‖q‖ * (‖z (n + 1)‖ - ‖q' / q‖) ≤ ‖z (n + 1) * q + q'‖ := by
    calc ‖q‖ * (‖z (n + 1)‖ - ‖q' / q‖)
        ≤ ‖q‖ * ‖z (n + 1) + q' / q‖ := mul_le_mul_of_nonneg_left hrev hq_pos.le
      _ = ‖q * (z (n + 1) + q' / q)‖ := (norm_mul _ _).symm
      _ = ‖z (n + 1) * q + q'‖ := by congr 1; rw [mul_add, mul_comm q, mul_div_cancel₀ _ hq_ne]
  have herr : ‖q * z₀ - p‖ = ‖z (n + 1) * q + q'‖⁻¹ := by
    have hid := convDen_mul_sub_convNum h n
    rw [← iter_mul_convDen_add_convDenPrev h n] at hid
    simpa only [q, q', p, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv]
      using congrArg norm hid
  have hsub_eq : ‖z₀ - p / q‖ = ‖q‖⁻¹ * ‖q * z₀ - p‖ := by
    rw [show z₀ - p / q = q⁻¹ * (q * z₀ - p) by field_simp [hq_ne], norm_mul, norm_inv]
  rw [hsub_eq, herr]
  calc ‖q‖⁻¹ * ‖z (n + 1) * q + q'‖⁻¹
      ≤ ‖q‖⁻¹ * (‖q‖ * (‖z (n + 1)‖ - ‖q' / q‖))⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hq_pos hdiff_pos) hprod_le)
          (inv_nonneg.mpr hq_pos.le)
    _ = (‖q‖ ^ 2)⁻¹ * (‖z (n + 1)‖ - ‖q' / q‖)⁻¹ := by
        rw [mul_inv, ← mul_assoc, ← inv_pow, sq]

private lemma norm_convDen_mul_sub_convNum_le_one {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (h : IsCFExpansion z₀ a z) (n : ℕ) :
    ‖(↑(convDen a n) : ℂ) * z₀ - (↑(convNum a n) : ℂ)‖ ≤ 1 := by
  have hid := congrArg norm (convDen_mul_sub_convNum h n)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv,
    Complex.norm_prod] at hid
  exact hid ▸ inv_le_one_of_one_le₀ (one_lt_prod_norm_iter_succ h.isIterationSeq n).le

/-- Along any continued fraction expansion over a discrete Euclidean subring $\Gamma$, the
convergent denominator norms $\|q_n\|$ tend to $+\infty$ as $n \to \infty$. -/
theorem tendsto_norm_convDen_atTop [IsDiscreteEuclideanSubring Γ]
    {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} (h : IsCFExpansion z₀ a z) :
    Filter.Tendsto (fun n ↦ ‖(↑(convDen a n) : ℂ)‖) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro b; by_contra! hnot
  let R : ℝ := max b 0
  let M : Set ℕ := {n : ℕ | ‖(↑(convDen a n) : ℂ)‖ ≤ R}
  have hM_inf : M.Infinite := Set.infinite_iff_exists_gt.mpr fun k ↦ by
    obtain ⟨n, hn_ge, hn_lt⟩ := hnot (k + 1)
    exact ⟨n, hn_lt.le.trans (le_max_left b 0), by omega⟩
  let S_q : Set Γ := {q : Γ | ‖(0 : ℂ) - (q : ℂ)‖ ≤ R}
  let S_p : Set Γ := {p : Γ | ‖(0 : ℂ) - (p : ℂ)‖ ≤ R * ‖z₀‖ + 1}
  have hfin_prod : (S_q ×ˢ S_p).Finite :=
    (finite_setOf_norm_sub_le Γ 0 R).prod (finite_setOf_norm_sub_le Γ 0 (R * ‖z₀‖ + 1))
  have hmaps : Set.MapsTo (fun n : ℕ ↦ (convDen a n, convNum a n)) M (S_q ×ˢ S_p) := by
    intro n hn
    have hn' : ‖(↑(convDen a n) : ℂ)‖ ≤ R := Set.mem_ofPred.mp hn
    refine ⟨Set.mem_ofPred.mpr (by simpa only [zero_sub, norm_neg] using hn'),
      Set.mem_ofPred.mpr ?_⟩
    rw [zero_sub, norm_neg]
    calc ‖(↑(convNum a n) : ℂ)‖
        = ‖(↑(convDen a n) : ℂ) * z₀ - ((↑(convDen a n) : ℂ) * z₀ - (↑(convNum a n) : ℂ))‖ := by
          ring_nf
      _ ≤ ‖(↑(convDen a n) : ℂ) * z₀‖ + ‖(↑(convDen a n) : ℂ) * z₀ - (↑(convNum a n) : ℂ)‖ :=
          norm_sub_le _ _
      _ = ‖(↑(convDen a n) : ℂ)‖ * ‖z₀‖ + ‖(↑(convDen a n) : ℂ) * z₀ - (↑(convNum a n) : ℂ)‖ := by
          rw [norm_mul]
      _ ≤ R * ‖z₀‖ + 1 := add_le_add (mul_le_mul_of_nonneg_right hn' (norm_nonneg z₀))
          (norm_convDen_mul_sub_convNum_le_one h n)
  obtain ⟨m, -, n, -, hmn_ne, hpair⟩ := hM_inf.exists_ne_map_eq_of_mapsTo hmaps hfin_prod
  have hprod_eq : ∀ u v : ℕ, u < v →
      convDen a u = convDen a v → convNum a u = convNum a v → False := by
    intro u v huv hqu hpu
    have hnorm_eq : ‖(↑(convDen a u) : ℂ) * z₀ - (↑(convNum a u) : ℂ)‖ =
        ‖(↑(convDen a v) : ℂ) * z₀ - (↑(convNum a v) : ℂ)‖ := by rw [hqu, hpu]
    have hprod_inv : (∏ k ∈ Finset.range (u + 1), ‖z (k + 1)‖)⁻¹ =
        (∏ k ∈ Finset.range (v + 1), ‖z (k + 1)‖)⁻¹ := by
      have hu := congrArg norm (convDen_mul_sub_convNum h u)
      have hv := congrArg norm (convDen_mul_sub_convNum h v)
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv,
        Complex.norm_prod] at hu hv
      exact hu.symm.trans (hnorm_eq.trans hv)
    have hprod : ∏ k ∈ Finset.range (u + 1), ‖z (k + 1)‖ =
        ∏ k ∈ Finset.range (v + 1), ‖z (k + 1)‖ := inv_inj.mp hprod_inv
    obtain ⟨d, hd⟩ : ∃ d : ℕ, v + 1 = (u + 1) + (d + 1) := ⟨v - u - 1, by omega⟩
    have hprod_rhs : ∏ k ∈ Finset.range (v + 1), ‖z (k + 1)‖ =
        (∏ k ∈ Finset.range (u + 1), ‖z (k + 1)‖) *
          ∏ x ∈ Finset.range (d + 1), ‖z (u + 1 + x + 1)‖ := by rw [hd, Finset.prod_range_add]
    rw [hprod_rhs] at hprod
    have hshift : ∏ x ∈ Finset.range (d + 1), ‖z (u + 1 + x + 1)‖ =
        ∏ x ∈ Finset.range (d + 1), ‖(fun k ↦ z (u + 1 + k)) (x + 1)‖ :=
      Finset.prod_congr rfl fun x _ ↦ by simp [Nat.add_assoc]
    have htail_gt : 1 < ∏ x ∈ Finset.range (d + 1), ‖z (u + 1 + x + 1)‖ :=
      hshift ▸ one_lt_prod_norm_iter_succ (h.isIterationSeq.shift (u + 1)) d
    nlinarith [zero_lt_one.trans (one_lt_prod_norm_iter_succ h.isIterationSeq u)]
  rcases lt_or_gt_of_ne hmn_ne with hlt | hgt
  · exact hprod_eq m n hlt (Prod.ext_iff.mp hpair).1 (Prod.ext_iff.mp hpair).2
  · exact hprod_eq n m hgt (Prod.ext_iff.mp hpair).1.symm (Prod.ext_iff.mp hpair).2.symm

/-- Along any continued fraction expansion of $z_0$ over a discrete Euclidean subring $\Gamma$, the
convergents $p_n / q_n$ converge to $z_0$ as $n \to \infty$. -/
theorem tendsto_convergent_of_isCFExpansion [IsDiscreteEuclideanSubring Γ]
    {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} (h : IsCFExpansion z₀ a z) :
    Filter.Tendsto (fun n ↦ (↑(convNum a n) : ℂ) / (↑(convDen a n) : ℂ))
      Filter.atTop (nhds z₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_norm_convDen_atTop h).inv_tendsto_atTop
  have hq_ne : (↑(convDen a n) : ℂ) ≠ 0 := h.coe_convDen_ne_zero n
  have hq_pos : 0 < ‖(↑(convDen a n) : ℂ)‖ := norm_pos_iff.mpr hq_ne
  have hdiff : (↑(convNum a n) : ℂ) / (↑(convDen a n) : ℂ) - z₀ =
      -(((↑(convDen a n) : ℂ) * z₀ - (↑(convNum a n) : ℂ)) / (↑(convDen a n) : ℂ)) := by
    field_simp [hq_ne]; ring
  rw [hdiff, norm_neg, norm_div, ← one_div]
  exact div_le_div_of_nonneg_right (norm_convDen_mul_sub_convNum_le_one h n) hq_pos.le

/-- Relative error $\delta_n = q_n(q_n z_0 - p_n)$ associated with $z_0 \in \mathbb{C}$ and a
sequence $a : \mathbb{N} \to \Gamma$. -/
def relError (z₀ : ℂ) (a : ℕ → Γ) (n : ℕ) : ℂ :=
  (↑(convDen a n) : ℂ) * ((↑(convDen a n) : ℂ) * z₀ - (↑(convNum a n) : ℂ))
/-- Definitional equation for `relError`. -/
theorem relError_def (z₀ : ℂ) (a : ℕ → Γ) (n : ℕ) : relError z₀ a n =
    (↑(convDen a n) : ℂ) * ((↑(convDen a n) : ℂ) * z₀ - (↑(convNum a n) : ℂ)) := by rfl
/-- Equivalent convergent-error form $\delta_n = q_n^2 (z_0 - p_n / q_n)$ when $q_n \ne 0$. -/
theorem relError_eq_sq_mul_sub {z₀ : ℂ} {a : ℕ → Γ} {n : ℕ} (hq : convDen a n ≠ 0) :
    relError z₀ a n =
      (↑(convDen a n) : ℂ) ^ 2 * (z₀ - (↑(convNum a n) : ℂ) / (↑(convDen a n) : ℂ)) := by
  have hq_ne : (↑(convDen a n) : ℂ) ≠ 0 := Subtype.coe_ne_coe.mpr hq
  rw [relError_def]; field_simp [hq_ne]

/-- For $1 \le n$ with $\|q_{n-1}\| \le \|q_n\|$, the relative error satisfies
$\|\delta_n\| \le (\|z_{n+1}\| - 1)^{-1}$. -/
theorem norm_relError_le_inv_norm_sub_one {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ}
    (h : IsCFExpansion z₀ a z) {n : ℕ} (hn : 1 ≤ n)
    (hq : ‖(↑(convDen a (n - 1)) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖) :
    ‖relError z₀ a n‖ ≤ (‖z (n + 1)‖ - 1)⁻¹ := by
  have hq' : ‖(↑(convDenPrev a n) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖ := by
    rwa [convDenPrev_eq_pred a hn]
  have hq_ne_coe : (↑(convDen a n) : ℂ) ≠ 0 := coe_convDen_ne_zero_of_norm_convDenPrev_le hq'
  have hq_ne : convDen a n ≠ 0 := fun h0 ↦ hq_ne_coe (by simp [h0])
  have hq_pos : 0 < ‖(↑(convDen a n) : ℂ)‖ := norm_pos_iff.mpr hq_ne_coe
  have hratio_le : ‖(↑(convDenPrev a n) : ℂ) / (↑(convDen a n) : ℂ)‖ ≤ 1 := by
    rw [norm_div]; exact (div_le_one hq_pos).mpr hq'
  have hsub_pos : 0 < ‖z (n + 1)‖ - 1 := sub_pos.mpr (h.isIterationSeq.one_lt_norm_succ n)
  rw [relError_eq_sq_mul_sub hq_ne, norm_mul, norm_pow]
  calc ‖(↑(convDen a n) : ℂ)‖ ^ 2 * ‖z₀ - (↑(convNum a n) : ℂ) / (↑(convDen a n) : ℂ)‖
      ≤ ‖(↑(convDen a n) : ℂ)‖ ^ 2 * ((‖(↑(convDen a n) : ℂ)‖ ^ 2)⁻¹ *
          (‖z (n + 1)‖ - ‖(↑(convDenPrev a n) : ℂ) / (↑(convDen a n) : ℂ)‖)⁻¹) :=
        mul_le_mul_of_nonneg_left (norm_sub_convergent_le h hq') (sq_nonneg _)
    _ = (‖z (n + 1)‖ - ‖(↑(convDenPrev a n) : ℂ) / (↑(convDen a n) : ℂ)‖)⁻¹ := by
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hq_pos.ne'), one_mul]
    _ ≤ (‖z (n + 1)‖ - 1)⁻¹ := inv_anti₀ hsub_pos (by linarith)

private lemma norm_relError_pred_le_of_ne_zero {z₀ : ℂ} {a : ℕ → Γ} {n : ℕ} (hn : 1 ≤ n)
    (hq_ne : (↑(convDen a n) : ℂ) ≠ 0)
    (hq : ‖(↑(convDen a (n - 1)) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖) :
    ‖relError z₀ a (n - 1)‖ ≤ ‖relError z₀ a n‖ + 1 := by
  have hcas : (↑(convNum a n) : ℂ) * (↑(convDen a (n - 1)) : ℂ) -
      (↑(convNum a (n - 1)) : ℂ) * (↑(convDen a n) : ℂ) = (-1 : ℂ) ^ (n + 1) := by
    rw [← convDenPrev_eq_pred a hn, ← convNumPrev_eq_pred a hn]; exact cassini_coe a n
  let r : ℂ := (↑(convDen a (n - 1)) : ℂ) / (↑(convDen a n) : ℂ)
  have hid : relError z₀ a (n - 1) = relError z₀ a n * r ^ 2 + (-1 : ℂ) ^ (n + 1) * r := by
    dsimp only [r]; rw [relError_def, relError_def, ← hcas]; field_simp [hq_ne]; ring
  have hr_le : ‖r‖ ≤ 1 := by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hq_ne)).mpr hq
  have hr_sq_le : ‖r‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg r) hr_le 2
  rw [hid]
  calc ‖relError z₀ a n * r ^ 2 + (-1 : ℂ) ^ (n + 1) * r‖
      ≤ ‖relError z₀ a n * r ^ 2‖ + ‖(-1 : ℂ) ^ (n + 1) * r‖ := norm_add_le _ _
    _ = ‖relError z₀ a n‖ * ‖r‖ ^ 2 + ‖r‖ := by
        simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    _ ≤ ‖relError z₀ a n‖ * 1 + 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hr_sq_le (norm_nonneg _)) hr_le
    _ = ‖relError z₀ a n‖ + 1 := by ring

/-- For $1 \le n$ with $\|q_{n-1}\| \le \|q_n\|$, the preceding relative error satisfies
$\|\delta_{n-1}\| \le \|\delta_n\| + 1$. -/
theorem norm_relError_pred_le [IsDiscreteEuclideanSubring Γ]
    {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} (h : IsCFExpansion z₀ a z) {n : ℕ} (hn : 1 ≤ n)
    (hq : ‖(↑(convDen a (n - 1)) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖) :
    ‖relError z₀ a (n - 1)‖ ≤ ‖relError z₀ a n‖ + 1 :=
  norm_relError_pred_le_of_ne_zero hn (h.coe_convDen_ne_zero n) hq

/-- Radius $\sup_{n \ge 1} \|z_n - a_n\|$ of an iteration sequence $z$ with respect to $a$. -/
noncomputable def iterRadius (a : ℕ → Γ) (z : ℕ → ℂ) : ℝ :=
  ⨆ n : ℕ, ‖z (n + 1) - (a (n + 1) : ℂ)‖
/-- Definitional equation for `iterRadius`. -/
theorem iterRadius_def (a : ℕ → Γ) (z : ℕ → ℂ) :
    iterRadius a z = ⨆ n : ℕ, ‖z (n + 1) - (a (n + 1) : ℂ)‖ := by rfl
/-- Nonnegativity of `iterRadius`. -/
theorem iterRadius_nonneg (a : ℕ → Γ) (z : ℕ → ℂ) : 0 ≤ iterRadius a z :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _
/-- Every step $1 \le n$ of an iteration sequence satisfies $\|z_n - a_n\| \le \mathrm{iterRadius}$.
-/
theorem IsIterationSeq.norm_sub_le_iterRadius {a : ℕ → Γ} {z : ℕ → ℂ}
    (h : IsIterationSeq a z) {n : ℕ} (hn : 1 ≤ n) : ‖z n - (a n : ℂ)‖ ≤ iterRadius a z := by
  rcases n with _ | k
  · omega
  · rw [iterRadius_def]
    have hbdd : BddAbove (Set.range fun m : ℕ ↦ ‖z (m + 1) - (a (m + 1) : ℂ)‖) :=
      ⟨1, by rintro _ ⟨m, rfl⟩; exact (h.norm_sub_lt_one (m + 1)).le⟩
    exact le_ciSup hbdd k
/-- The radius of any iteration sequence is at most $1$. -/
theorem IsIterationSeq.iterRadius_le_one {a : ℕ → Γ} {z : ℕ → ℂ} (h : IsIterationSeq a z) :
    iterRadius a z ≤ 1 := ciSup_le fun k ↦ (h.norm_sub_lt_one (k + 1)).le
/-- Upper bound criterion for `iterRadius`: if $0 \le r$ and $\|z_n - a_n\| \le r$ for all
$n \ge 1$, then `iterRadius a z ≤ r`. -/
theorem iterRadius_le_of_forall {a : ℕ → Γ} {z : ℕ → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ n ≥ 1, ‖z n - (a n : ℂ)‖ ≤ r) : iterRadius a z ≤ r :=
  Real.iSup_le (fun k ↦ h (k + 1) (Nat.le_add_left 1 k)) hr
/-- For every $z_0 \notin K$ and $r_0(\Gamma) < r \le 1$, there exists a continued fraction
expansion $(a, z)$ of $z_0$ whose iteration radius is at most $r$. -/
theorem exists_isCFExpansion_iterRadius_le [IsDiscreteEuclideanSubring Γ] {z₀ : ℂ} {r : ℝ}
    (hz₀ : z₀ ∉ quotientSubfield Γ) (hr₀ : coveringRadius Γ < r) (hr₁ : r ≤ 1) :
    ∃ (a : ℕ → Γ) (z : ℕ → ℂ), IsCFExpansion z₀ a z ∧ iterRadius a z ≤ r := by
  obtain ⟨a, z, hcf, hlt⟩ := exists_isCFExpansion_norm_sub_lt hz₀ hr₀ hr₁
  exact ⟨a, z, hcf, iterRadius_le_of_forall ((coveringRadius_nonneg Γ).trans hr₀.le)
    fun n _ ↦ (hlt n).le⟩

/-- A subset $N \subseteq \mathbb{N}$ is neat for $(a, z)$ if $N \subseteq \mathbb{N}_{\ge 1}$,
$\sup_{n \in N} \|z_n - a_n\| < 1$, and $\|q_{n-1}\| \le \|q_n\|$ for all $n \in N$. -/
def IsNeatSubset (a : ℕ → Γ) (z : ℕ → ℂ) (N : Set ℕ) : Prop :=
  (∀ n ∈ N, 1 ≤ n) ∧ sSup ((fun n ↦ ‖z n - (a n : ℂ)‖) '' N) < 1 ∧
    ∀ n ∈ N, ‖(↑(convDen a (n - 1)) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖
/-- Definitional equation for `IsNeatSubset`. -/
theorem isNeatSubset_def (a : ℕ → Γ) (z : ℕ → ℂ) (N : Set ℕ) :
    IsNeatSubset a z N = ((∀ n ∈ N, 1 ≤ n) ∧ sSup ((fun n ↦ ‖z n - (a n : ℂ)‖) '' N) < 1 ∧
      ∀ n ∈ N, ‖(↑(convDen a (n - 1)) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖) := by rfl
@[grind =] theorem isNeatSubset_iff {a : ℕ → Γ} {z : ℕ → ℂ} {N : Set ℕ} :
    IsNeatSubset a z N ↔ (∀ n ∈ N, 1 ≤ n) ∧ sSup ((fun n ↦ ‖z n - (a n : ℂ)‖) '' N) < 1 ∧
      ∀ n ∈ N, ‖(↑(convDen a (n - 1)) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖ := by rfl

/-- Along an iteration sequence, $N \subseteq \mathbb{N}$ is neat if and only if $N \subseteq
\mathbb{N}_{\ge 1}$, there exists $r < 1$ bounding $\|z_n - a_n\|$ uniformly on $N$, and
$\|q_{n-1}\| \le \|q_n\|$ on $N$. -/
theorem IsIterationSeq.isNeatSubset_iff_exists_lt_one {a : ℕ → Γ} {z : ℕ → ℂ}
    (hz : IsIterationSeq a z) {N : Set ℕ} :
    IsNeatSubset a z N ↔
      (∀ n ∈ N, 1 ≤ n) ∧ (∃ r < 1, ∀ n ∈ N, ‖z n - (a n : ℂ)‖ ≤ r) ∧
        ∀ n ∈ N, ‖(↑(convDen a (n - 1)) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖ := by
  rw [isNeatSubset_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun hsup ↦ ?_, ?_⟩
  · have hbdd : BddAbove ((fun n ↦ ‖z n - (a n : ℂ)‖) '' N) :=
      ⟨1, by rintro _ ⟨n, -, rfl⟩; exact (hz.norm_sub_lt_one n).le⟩
    exact ⟨_, hsup, fun n hn ↦ le_csSup hbdd ⟨n, hn, rfl⟩⟩
  · rintro ⟨r, hr1, hr⟩
    rcases N.eq_empty_or_nonempty with rfl | hne
    · simp
    · exact (csSup_le (hne.image _) (by rintro _ ⟨n, hn, rfl⟩; exact hr n hn)).trans_lt hr1

/-- Uniform norm bound on both $\delta_n$ and $\delta_{n-1}$ across any neat subset $N \subseteq
\mathbb{N}$ of a continued fraction expansion. -/
theorem exists_norm_relError_le_of_isNeatSubset {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} {N : Set ℕ}
    (h : IsCFExpansion z₀ a z) (hN : IsNeatSubset a z N) :
    ∃ M ≥ 0, ∀ n ∈ N, ‖relError z₀ a n‖ ≤ M ∧ ‖relError z₀ a (n - 1)‖ ≤ M + 1 := by
  obtain ⟨hN1, ⟨r, hr1, hr⟩, hq⟩ := (h.isIterationSeq.isNeatSubset_iff_exists_lt_one).mp hN
  let r' : ℝ := max r (1 / 2)
  have hr'_pos : 0 < r' := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right r (1 / 2))
  have hr'_inv_gt : 1 < r'⁻¹ := one_lt_inv_iff₀.mpr ⟨hr'_pos, max_lt hr1 (by norm_num)⟩
  let M : ℝ := (r'⁻¹ - 1)⁻¹
  refine ⟨M, inv_nonneg.mpr (by linarith), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := hN1 n hn
  have hqn : ‖(↑(convDen a (n - 1)) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖ := hq n hn
  have hq_ne : (↑(convDen a n) : ℂ) ≠ 0 :=
    coe_convDen_ne_zero_of_norm_convDenPrev_le (by rwa [convDenPrev_eq_pred a hn1])
  have hnorm_z_ge : r'⁻¹ ≤ ‖z (n + 1)‖ := by
    rw [h.isIterationSeq.succ_eq n, norm_inv]
    exact inv_anti₀ (h.isIterationSeq.norm_sub_pos n) ((hr n hn).trans (le_max_left r (1 / 2)))
  have hM_bound : ‖relError z₀ a n‖ ≤ M :=
    (norm_relError_le_inv_norm_sub_one h hn1 hqn).trans (inv_anti₀ (by linarith) (by linarith))
  exact ⟨hM_bound, (norm_relError_pred_le_of_ne_zero hn1 hq_ne hqn).trans (by linarith)⟩

/-- On any neat subset $N$, the relative-error norms $\{\|\delta_n\| \mid n \in N\}$ are bounded
above. -/
theorem bddAbove_norm_relError_of_isNeatSubset {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} {N : Set ℕ}
    (h : IsCFExpansion z₀ a z) (hN : IsNeatSubset a z N) :
    BddAbove ((fun n ↦ ‖relError z₀ a n‖) '' N) := by
  obtain ⟨M, -, hM⟩ := exists_norm_relError_le_of_isNeatSubset h hN
  exact ⟨M, by rintro _ ⟨n, hn, rfl⟩; exact (hM n hn).1⟩

/-- On any neat subset $N$, both $\{\delta_n \mid n \in N\}$ and $\{\delta_{n-1} \mid n \in N\}$ are
bounded in $\mathbb{C}$. -/
theorem isBounded_relError_of_isNeatSubset {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} {N : Set ℕ}
    (h : IsCFExpansion z₀ a z) (hN : IsNeatSubset a z N) :
    Bornology.IsBounded ((fun n ↦ relError z₀ a n) '' N) ∧
      Bornology.IsBounded ((fun n ↦ relError z₀ a (n - 1)) '' N) := by
  obtain ⟨M, -, hM⟩ := exists_norm_relError_le_of_isNeatSubset h hN
  rw [isBounded_iff_forall_norm_le, isBounded_iff_forall_norm_le]
  exact ⟨⟨M, by rintro _ ⟨n, hn, rfl⟩; exact (hM n hn).1⟩,
    ⟨M + 1, by rintro _ ⟨n, hn, rfl⟩; exact (hM n hn).2⟩⟩

end Matrices
end Papers.arxiv_2512_06937

end
