module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Rezzouk, "Criticality of the abelian
   sandpile in dimension 1", arXiv:2509.03697 (v1), https://arxiv.org/abs/2509.03697. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03697.GreenWalk
public import Papers.arxiv_2509_03697.Excursion
public import Papers.arxiv_2509_03697.GeometricThreshold
public import Papers.arxiv_2509_03697.RatioCriteria

/-!
# Main Criticality Theorems for the 1D Dissipative Abelian Sandpile

This module unifies the Green-function/random-walk equivalence (`GreenWalk.lean`), the excursion
reduction and finite-trap invariance (`Excursion.lean`), the barycentric tail analysis
(`Barycenter.lean`), the golden-ratio threshold (`GeometricThreshold.lean`), and the
$x_{n+1}/x_n^2$ ratio criteria (`RatioCriteria.lean`) to state every main result of
`arXiv:2509.03697v1` directly in terms of full-line sandpile criticality (`IsCritical` /
`IsNonCritical`) and positive half-line criticality (`IsHalfLineCritical`).

## Main declarations

* Full-line reductions (Remarks 2.4–2.5, Theorem 4.4, Corollary 4.6):
  `isNonCritical_iff_halfLines`, `isCritical_iff_halfLines`, `isCritical_iff_of_symmetric`,
  `isCritical_iff_of_symmDiff_finite`, `symmTrapSet`,
  `isCritical_symmTrapSet_iff`.
* Half-line criticality characterizations (Lemma 5.2, Theorems 2.7–2.8, Remark 2.9,
  Theorems 2.10–2.11, Corollaries 2.13–2.14):
  `isHalfLineCritical_iff_tendsto_sum_tailR_atTop`,
  `not_isHalfLineCritical_of_le_mul_pow`, `not_isHalfLineCritical_of_isBigO`,
  `exists_isTrapSeq_le_and_isHalfLineCritical_of_tendsto`,
  `exists_isTrapSeq_le_and_isHalfLineCritical_of_isLittleO`,
  `exists_isTrapSeq_le_pow_and_isHalfLineCritical`,
  `not_isHalfLineCritical_of_eventually_div_sq_le`,
  `not_isHalfLineCritical_of_limsup_div_sq_lt_one`,
  `isHalfLineCritical_of_tendsto_sum_strongCritTerm_atTop`,
  `isHalfLineCritical_of_not_summable_strongCritTerm`,
  `isHalfLineCritical_of_eventually_le_div_sq`,
  `isHalfLineCritical_of_one_lt_liminf_div_sq`,
  `isHalfLineCritical_of_forall_exists_pow_two_pow_lt`.
* Examples 2.16–2.17, Remark 2.18, and Section 2.2 spacing-monotonicity counterexample:
  `not_isHalfLineCritical_of_asymptotic_pow_lt_two`,
  `not_isHalfLineCritical_of_asymptotic_mul_pow_two_pow_gt_one`,
  `isHalfLineCritical_of_eventually_pow_gt_two_le`,
  `isHalfLineCritical_of_asymptotic_pow_gt_two`,
  `isHalfLineCritical_of_asymptotic_mul_pow_two_pow_lt_one`,
  `isHalfLineCritical_of_eq_pow_two_pow_mul_one_add`,
  `isHalfLineCritical_of_quadratic_recurrence_ge_one`,
  `not_isHalfLineCritical_of_quadratic_recurrence_lt_one`,
  `isHalfLineCritical_criticalDoubleExpSeq`,
  `not_isHalfLineCritical_noncriticalDoubleExpSeq`,
  `exists_trapSeq_two_mul_halfLineCritical_and_noncritical`,
  `exists_symmetric_trapSet_two_mul_critical_and_noncritical`.

## Source correspondence

* `AbelianSandpile.tex` (`arXiv:2509.03697v1`):
  Sections 2.1–2.2, 4.2, and 5.1–5.4.

## Formalization notes

See `Papers/arxiv-2509.03697/README.md` (`## Formalization Notes`) for the numerator note in
Equation (9) of Theorem 4.4 (`\label{eq:absorption_formula}`).
-/

@[expose] public section

namespace Papers.arxiv_2509_03697

open Filter Function Set
open scoped BigOperators ENNReal Topology

/-! ### 1. Full-line sandpile criticality: half-line reduction, symmetry, and finite changes -/

/-- **Theorem 4.4 (`\label{thm:excursion_equivalence}`) for sandpile non-criticality**:
The dissipative Abelian sandpile model on $\mathbb{Z}$ with trap set $D$ is non-critical if and
only if both half-line walks have finite expected stopping times
$\mathbb{E}_1[\tau_+] < \infty$ and $\mathbb{E}_{-1}[\tau_-] < \infty$. -/
theorem isNonCritical_iff_halfLines (D : Set ℤ) :
    IsNonCritical D ↔
      expectedPosHalfLineTime D 1 < ⊤ ∧ expectedNegHalfLineTime D (-1) < ⊤ := by
  rw [isNonCritical_iff_forall_expectedStoppingTime_lt_top, ← expectedStoppingTime_zero_lt_top_iff]
  exact ⟨fun h ↦ h 0, fun h x ↦ (expectedStoppingTime_lt_top_iff_zero D x).mpr h⟩

/-- **Theorem 4.4 (`\label{thm:excursion_equivalence}`) for sandpile criticality**:
The dissipative Abelian sandpile model on $\mathbb{Z}$ with trap set $D$ is critical if and only
if at least one of the two half-line walks has infinite expected stopping time. -/
theorem isCritical_iff_halfLines (D : Set ℤ) :
    IsCritical D ↔
      expectedPosHalfLineTime D 1 = ⊤ ∨ expectedNegHalfLineTime D (-1) = ⊤ := by
  rw [isCritical_iff, isNonCritical_iff_halfLines, not_and_or, not_lt, top_le_iff, not_lt,
    top_le_iff]

/-- **Remark 2.5 (symmetric trap distributions)**:
If $D$ is symmetric about $0$ ($x \in D \iff -x \in D$), then the full sandpile model on
$\mathbb{Z}$ is critical if and only if the positive half-line walk is critical. -/
theorem isCritical_iff_of_symmetric {D : Set ℤ} (hsym : ∀ x : ℤ, x ∈ D ↔ -x ∈ D) :
    IsCritical D ↔ expectedPosHalfLineTime D 1 = ⊤ := by
  rw [isCritical_iff, isNonCritical_iff_forall_expectedStoppingTime_lt_top]
  constructor
  · intro h
    by_contra hlt
    have hpos : expectedPosHalfLineTime D 1 < ⊤ := lt_top_iff_ne_top.mpr hlt
    have h0 : expectedStoppingTime D 0 < ⊤ :=
      (expectedStoppingTime_zero_lt_top_iff_of_symmetric hsym).mpr hpos
    exact h fun x ↦ (expectedStoppingTime_lt_top_iff_zero D x).mpr h0
  · intro htop hfin
    have h0 : expectedStoppingTime D 0 < ⊤ := hfin 0
    have hpos : expectedPosHalfLineTime D 1 < ⊤ :=
      (expectedStoppingTime_zero_lt_top_iff_of_symmetric hsym).mp h0
    exact hpos.ne htop

/-- **Corollary 4.6 (`\label{cor:trap_independence}`)**:
Adding or removing finitely many traps does not change the criticality of the Abelian sandpile
model on $\mathbb{Z}$. -/
theorem isCritical_iff_of_symmDiff_finite {D₁ D₂ : Set ℤ}
    (hfin : (symmDiff D₁ D₂).Finite) : IsCritical D₁ ↔ IsCritical D₂ := by
  rw [isCritical_iff_forall_expectedStoppingTime_eq_top,
    isCritical_iff_forall_expectedStoppingTime_eq_top]
  exact forall_congr' fun x ↦ expectedStoppingTime_eq_top_iff_of_symmDiff_finite hfin x

/-- Symmetric full-line trap set $D = \{x_k \mid k \ge 1\} \cup \{-x_k \mid k \ge 1\}$
associated with a positive half-line trap sequence $x : \mathbb{N} \to \mathbb{Z}$. -/
def symmTrapSet (x : ℕ → ℤ) : Set ℤ :=
  trapSetOfSeq x ∪ (fun z : ℤ ↦ -z) '' trapSetOfSeq x

theorem mem_symmTrapSet_iff {x : ℕ → ℤ} {z : ℤ} :
    z ∈ symmTrapSet x ↔ z ∈ trapSetOfSeq x ∨ -z ∈ trapSetOfSeq x := by
  simp only [symmTrapSet, Set.mem_union, Set.mem_image]
  constructor
  · rintro (h | ⟨w, hw, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by simpa using hw)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨-z, h, neg_neg z⟩

/-- For any positive trap sequence $x$, `symmTrapSet x` is symmetric and agrees with
`trapSetOfSeq x` on $\mathbb{Z}_{>0}$, so full-line criticality on `symmTrapSet x` is equivalent
to positive half-line criticality `IsHalfLineCritical x`. -/
theorem isCritical_symmTrapSet_iff {x : ℕ → ℤ} (hx : IsTrapSeq x) :
    IsCritical (symmTrapSet x) ↔ IsHalfLineCritical x := by
  have hsym : ∀ z : ℤ, z ∈ symmTrapSet x ↔ -z ∈ symmTrapSet x := by
    intro z
    simp only [mem_symmTrapSet_iff, neg_neg]
    exact or_comm
  rw [isCritical_iff_of_symmetric hsym, isHalfLineCritical_iff]
  have hcongr : expectedPosHalfLineTime (symmTrapSet x) 1 =
      expectedPosHalfLineTime (trapSetOfSeq x) 1 := by
    refine expectedPosHalfLineTime_congr (fun z hz ↦ ?_) 1
    rw [mem_symmTrapSet_iff]
    constructor
    · rintro (h | h)
      · exact h
      · obtain ⟨k, hk, hxk⟩ := h
        have hpos := hx.pos hk
        omega
    · exact Or.inl
  rw [hcongr]

/-! ### 2. Half-line criticality criteria: Lemma 5.2 and Theorems 2.7–2.11, Corollaries 2.13–2.14 -/

/-- **Lemma 5.2 (`\label{lemma:5.2}`)**:
The half-line model for a trap sequence $x$ is critical if and only if
$\sum_{k=1}^n R_k^{(n)} (x_{k+1} - x_k) \to \infty$ as $n \to \infty$. -/
theorem isHalfLineCritical_iff_tendsto_sum_tailR_atTop {x : ℕ → ℤ} (hx : IsTrapSeq x) :
    IsHalfLineCritical x ↔
      Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, tailR x n k * ((x (k + 1) : ℝ) - (x k : ℝ)))
        atTop atTop :=
  (isHalfLineCritical_iff_tendsto_seqA_atTop hx).trans
    (tendsto_seqA_atTop_iff_tendsto_sum_tailR_atTop hx)

/-- **Theorem 2.7 (`\label{Weaknonc}`, explicit bound form)**:
If $x_k \le C \rho^k$ for all $k \ge 1$ with $\rho < \frac{3 + \sqrt{5}}{2}$, then the half-line
model is non-critical. -/
theorem not_isHalfLineCritical_of_le_mul_pow {x : ℕ → ℤ} (hx : IsTrapSeq x) {ρ C : ℝ}
    (hρ : ρ < goldenRatioSq) (hC : 0 < C)
    (hle : ∀ k ≥ 1, (x k : ℝ) ≤ C * ρ ^ k) : ¬ IsHalfLineCritical x := by
  rw [isHalfLineCritical_iff_tendsto_seqA_atTop hx]
  exact (bddAbove_range_seqA_and_not_tendsto_of_le_mul_pow hx hρ hC hle).2.2

/-- **Theorem 2.7 (`\label{Weaknonc}`, `Asymptotics.IsBigO` form)**:
If $x_k = O(\rho^k)$ as $k \to \infty$ with $0 \le \rho < \frac{3 + \sqrt{5}}{2}$, then the
half-line model is non-critical. -/
theorem not_isHalfLineCritical_of_isBigO {x : ℕ → ℤ} (hx : IsTrapSeq x) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < goldenRatioSq)
    (hO : (fun k : ℕ ↦ (x k : ℝ)) =O[atTop] (fun k : ℕ ↦ ρ ^ k)) :
    ¬ IsHalfLineCritical x := by
  rw [isHalfLineCritical_iff_tendsto_seqA_atTop hx]
  exact (bddAbove_range_seqA_and_not_tendsto_of_isBigO hx hρ0 hρ hO).2

/-- **Theorem 2.8 (`\label{Weaknonctwo}`, ratio divergence form)**:
For any strictly increasing sequence of positive integers $(y_k)$ satisfying
$\frac{y_k}{k \phi^k} \to \infty$, there exists a critical trap sequence $(x_k)$ with
$x_k \le y_k$ for all $k \ge 1$. -/
theorem exists_isTrapSeq_le_and_isHalfLineCritical_of_tendsto {y : ℕ → ℤ}
    (hy1 : 1 ≤ y 1) (hy : ∀ k ≥ 1, y k < y (k + 1))
    (hlim : Tendsto (fun k : ℕ ↦ (y k : ℝ) / ((k : ℝ) * goldenRatioSq ^ k)) atTop atTop) :
    ∃ x : ℕ → ℤ, IsTrapSeq x ∧ (∀ k ≥ 1, x k ≤ y k) ∧ IsHalfLineCritical x := by
  obtain ⟨x, hx, hle, hnb⟩ := exists_isTrapSeq_le_and_not_bddAbove_of_tendsto hy1 hy hlim
  refine ⟨x, hx, hle, ?_⟩
  by_contra hnc
  exact hnb.2.2.2 ((not_isHalfLineCritical_iff_bddAbove_seqA hx).mp hnc)

/-- **Theorem 2.8 (`\label{Weaknonctwo}`, `Asymptotics.IsLittleO` form)**:
For any strictly increasing sequence of positive integers $(y_k)$ such that
$k \left(\frac{3 + \sqrt{5}}{2}\right)^k = o(y_k)$ as $k \to \infty$, there exists a critical trap
sequence $(x_k)$ with $x_k \le y_k$ for all $k \ge 1$. -/
theorem exists_isTrapSeq_le_and_isHalfLineCritical_of_isLittleO {y : ℕ → ℤ}
    (hy1 : 1 ≤ y 1) (hy : ∀ k ≥ 1, y k < y (k + 1))
    (ho : (fun k : ℕ ↦ (k : ℝ) * goldenRatioSq ^ k) =o[atTop] (fun k : ℕ ↦ (y k : ℝ))) :
    ∃ x : ℕ → ℤ, IsTrapSeq x ∧ (∀ k ≥ 1, x k ≤ y k) ∧ IsHalfLineCritical x := by
  obtain ⟨x, hx, hle, hnb⟩ := exists_isTrapSeq_le_and_not_bddAbove_of_isLittleO hy1 hy ho
  refine ⟨x, hx, hle, ?_⟩
  by_contra hnc
  exact hnb.2.2.2 ((not_isHalfLineCritical_iff_bddAbove_seqA hx).mp hnc)

/-- **Remark 2.9 (`\label{remark:counterexample}`)**:
For every $\rho > \frac{3 + \sqrt{5}}{2}$, there exists a critical trap sequence $(x_k)$ with
$x_k \le \rho^k$ for all $k \ge 1$. -/
theorem exists_isTrapSeq_le_pow_and_isHalfLineCritical {ρ : ℝ} (hρ : goldenRatioSq < ρ) :
    ∃ x : ℕ → ℤ, IsTrapSeq x ∧ (∀ k ≥ 1, (x k : ℝ) ≤ ρ ^ k) ∧ IsHalfLineCritical x := by
  obtain ⟨x, hx, _, hle, _, hnb⟩ := exists_isTrapSeq_le_pow_and_not_bddAbove hρ
  refine ⟨x, hx, hle, ?_⟩
  by_contra hnc
  exact hnb ((not_isHalfLineCritical_iff_bddAbove_seqA hx).mp hnc)

/-- **Theorem 2.10 (`\label{thm:Notc}`, explicit eventual bound form)**:
If there exists $\beta < 1$ such that eventually $\frac{x_{n+1}}{x_n^2} \le \beta$, then the
half-line model is non-critical. -/
theorem not_isHalfLineCritical_of_eventually_div_sq_le {x : ℕ → ℤ} (hx : IsTrapSeq x) {β : ℝ}
    (hβ1 : β < 1) (hEv : ∀ᶠ n in atTop, (x (n + 1) : ℝ) / (x n : ℝ) ^ 2 ≤ β) :
    ¬ IsHalfLineCritical x := by
  rw [isHalfLineCritical_iff_tendsto_seqA_atTop hx]
  exact not_tendsto_seqA_atTop_of_eventually_div_sq_le hx hβ1 hEv

/-- **Theorem 2.10 (`\label{thm:Notc}`, `Filter.limsup` form)**:
If $\limsup_{n \to \infty} \frac{x_{n+1}}{x_n^2} < 1$, then the half-line model is non-critical.
-/
theorem not_isHalfLineCritical_of_limsup_div_sq_lt_one {x : ℕ → ℤ} (hx : IsTrapSeq x)
    (hlim : Filter.limsup (fun n : ℕ ↦ (((x (n + 1) : ℝ) / (x n : ℝ) ^ 2 : ℝ) : EReal)) atTop <
      (1 : EReal)) : ¬ IsHalfLineCritical x := by
  rw [isHalfLineCritical_iff_tendsto_seqA_atTop hx]
  exact not_tendsto_seqA_atTop_of_limsup_div_sq_lt_one hx hlim

/-- **Theorem 2.11 (`\label{thm:Strongc}`, partial-sum divergence form)**:
If $\sum_{n=1}^N x_n \prod_{r=1}^{n-1} \frac{1}{1 + x_r} \to \infty$, then the half-line model is
critical. -/
theorem isHalfLineCritical_of_tendsto_sum_strongCritTerm_atTop {x : ℕ → ℤ} (hx : IsTrapSeq x)
    (hdiv : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, strongCritTerm x n) atTop atTop) :
    IsHalfLineCritical x := by
  rw [isHalfLineCritical_iff_tendsto_seqA_atTop hx]
  exact tendsto_seqA_atTop_of_tendsto_sum_strongCritTerm_atTop hx hdiv

/-- **Theorem 2.11 (`\label{thm:Strongc}`, non-summability form)**:
If $\sum_{n=1}^\infty x_n \prod_{r=1}^{n-1} \frac{1}{1 + x_r}$ diverges, then the half-line model
is critical. -/
theorem isHalfLineCritical_of_not_summable_strongCritTerm {x : ℕ → ℤ} (hx : IsTrapSeq x)
    (hns : ¬ Summable (fun n : ℕ ↦ strongCritTerm x (n + 1))) : IsHalfLineCritical x := by
  rw [isHalfLineCritical_iff_tendsto_seqA_atTop hx]
  exact tendsto_seqA_atTop_of_not_summable_strongCritTerm hx hns

/-- **Corollary 2.13 (`\label{cor:weakc}`, explicit eventual bound form)**:
If there exists $\alpha > 1$ such that eventually $\alpha \le \frac{x_{n+1}}{x_n^2}$, then the
half-line model is critical. -/
theorem isHalfLineCritical_of_eventually_le_div_sq {x : ℕ → ℤ} (hx : IsTrapSeq x) {α : ℝ}
    (hα : 1 < α) (hEv : ∀ᶠ n in atTop, α ≤ (x (n + 1) : ℝ) / (x n : ℝ) ^ 2) :
    IsHalfLineCritical x := by
  rw [isHalfLineCritical_iff_tendsto_seqA_atTop hx]
  exact tendsto_seqA_atTop_of_eventually_le_div_sq hx hα hEv

/-- **Corollary 2.13 (`\label{cor:weakc}`, `Filter.liminf` form)**:
If $\liminf_{n \to \infty} \frac{x_{n+1}}{x_n^2} > 1$, then the half-line model is critical. -/
theorem isHalfLineCritical_of_one_lt_liminf_div_sq {x : ℕ → ℤ} (hx : IsTrapSeq x)
    (hlim : (1 : EReal) <
      Filter.liminf (fun n : ℕ ↦ (((x (n + 1) : ℝ) / (x n : ℝ) ^ 2 : ℝ) : EReal)) atTop) :
    IsHalfLineCritical x := by
  rw [isHalfLineCritical_iff_tendsto_seqA_atTop hx]
  exact tendsto_seqA_atTop_of_one_lt_liminf_div_sq hx hlim

/-- **Corollary 2.14 (`\label{Weakcthreshold}`)**:
If for every $a > 1$ there exists $k \ge 1$ with $x_k > a^{2^k}$, then the half-line model is
critical. -/
theorem isHalfLineCritical_of_forall_exists_pow_two_pow_lt {x : ℕ → ℤ} (hx : IsTrapSeq x)
    (hdom : ∀ a : ℝ, 1 < a → ∃ k ≥ 1, a ^ (2 ^ k) < (x k : ℝ)) : IsHalfLineCritical x := by
  rw [isHalfLineCritical_iff_tendsto_seqA_atTop hx]
  exact tendsto_seqA_atTop_of_forall_exists_pow_two_pow_lt hx hdom

/-! ### 3. Examples 2.16–2.17 and Section 2.2 spacing-monotonicity counterexample -/

/-- **Example 2.16(1) (`\label{ex:noncritical}`)**:
If $x_k \sim a^{b^k}$ with $a > 1$ and $1 < b < 2$, then the half-line model is non-critical. -/
theorem not_isHalfLineCritical_of_asymptotic_pow_lt_two {x : ℕ → ℤ} (hx : IsTrapSeq x) {a b : ℝ}
    (ha : 1 < a) (hb1 : 1 < b) (hb2 : b < 2)
    (hsim : Tendsto (fun k : ℕ ↦ (x k : ℝ) / a ^ (b ^ k)) atTop (𝓝 1)) :
    ¬ IsHalfLineCritical x := by
  rw [isHalfLineCritical_iff_tendsto_seqA_atTop hx]
  exact (not_tendsto_seqA_of_asymptotic_pow_lt_two hx ha hb1 hb2 hsim).2

/-- **Example 2.16(2) (`\label{ex:noncritical}`)**:
If $x_k \sim \lambda a^{2^k}$ with $a > 1$ and $\lambda > 1$, then the half-line model is
non-critical. -/
theorem not_isHalfLineCritical_of_asymptotic_mul_pow_two_pow_gt_one {x : ℕ → ℤ} (hx : IsTrapSeq x)
    {a lam : ℝ} (ha : 1 < a) (hlam : 1 < lam)
    (hsim : Tendsto (fun k : ℕ ↦ (x k : ℝ) / (lam * a ^ (2 ^ k))) atTop (𝓝 1)) :
    ¬ IsHalfLineCritical x := by
  rw [isHalfLineCritical_iff_tendsto_seqA_atTop hx]
  exact (not_tendsto_seqA_of_asymptotic_mul_pow_two_pow_gt_one hx ha hlam hsim).2

/-- **Example 2.17(1) (`\label{ex:critical}`, eventual lower bound form)**:
If $x_k \ge a^{b^k}$ eventually with $a > 1$ and $b > 2$, then the half-line model is critical. -/
theorem isHalfLineCritical_of_eventually_pow_gt_two_le {x : ℕ → ℤ} (hx : IsTrapSeq x) {a b : ℝ}
    (ha : 1 < a) (hb : 2 < b) (hEv : ∀ᶠ k in atTop, a ^ (b ^ k) ≤ (x k : ℝ)) :
    IsHalfLineCritical x := by
  rw [isHalfLineCritical_iff_tendsto_seqA_atTop hx]
  exact tendsto_seqA_atTop_of_eventually_pow_gt_two_le hx ha hb hEv

/-- **Example 2.17(1) (`\label{ex:critical}`, asymptotic form)**:
If $x_k \sim a^{b^k}$ with $a > 1$ and $b > 2$, then the half-line model is critical. -/
theorem isHalfLineCritical_of_asymptotic_pow_gt_two {x : ℕ → ℤ} (hx : IsTrapSeq x) {a b : ℝ}
    (ha : 1 < a) (hb : 2 < b)
    (hsim : Tendsto (fun k : ℕ ↦ (x k : ℝ) / a ^ (b ^ k)) atTop (𝓝 1)) :
    IsHalfLineCritical x := by
  rw [isHalfLineCritical_iff_tendsto_seqA_atTop hx]
  exact tendsto_seqA_atTop_of_asymptotic_pow_gt_two hx ha hb hsim

/-- **Example 2.17(2) (`\label{ex:critical}`)**:
If $x_k \sim \lambda a^{2^k}$ with $a > 1$ and $0 < \lambda < 1$, then the half-line model is
critical. -/
theorem isHalfLineCritical_of_asymptotic_mul_pow_two_pow_lt_one {x : ℕ → ℤ} (hx : IsTrapSeq x)
    {a lam : ℝ} (ha : 1 < a) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hsim : Tendsto (fun k : ℕ ↦ (x k : ℝ) / (lam * a ^ (2 ^ k))) atTop (𝓝 1)) :
    IsHalfLineCritical x := by
  rw [isHalfLineCritical_iff_tendsto_seqA_atTop hx]
  exact tendsto_seqA_atTop_of_asymptotic_mul_pow_two_pow_lt_one hx ha hlam0 hlam1 hsim

/-- **Example 2.17(3) (`\label{ex:critical}`)**:
If $x_k = a^{2^k}(1 + \varepsilon_k)$ for all $k \ge 1$ with $a > 1$ and
$\sum_{k=0}^\infty |\varepsilon_k| < \infty$, then the half-line model is critical. -/
theorem isHalfLineCritical_of_eq_pow_two_pow_mul_one_add {x : ℕ → ℤ} (hx : IsTrapSeq x) {a : ℝ}
    (ha : 1 < a) {ε : ℕ → ℝ} (hε : Summable fun k : ℕ ↦ |ε k|)
    (hxeq : ∀ k ≥ 1, (x k : ℝ) = a ^ (2 ^ k) * (1 + ε k)) : IsHalfLineCritical x := by
  rw [isHalfLineCritical_iff_tendsto_seqA_atTop hx]
  exact tendsto_seqA_atTop_of_eq_pow_two_pow_mul_one_add hx ha hε hxeq

/-- **Remark 2.18 (criticality for $|I_{k+1}| = c |I_k|^2$ with $c \ge 1$, lines 366–380)**:
If trap spacings satisfy $I_{k+1} = c I_k^2$ with $c \ge 1$ and $c I_0 > 1$ and
$x_k = \sum_{j=1}^k I_j$ for $k \ge 1$, then the half-line model is critical. -/
theorem isHalfLineCritical_of_quadratic_recurrence_ge_one {x : ℕ → ℤ} (hx : IsTrapSeq x)
    {I : ℕ → ℝ} {c : ℝ} (hc : 1 ≤ c) (hcI0 : 1 < c * I 0)
    (hrec : ∀ k : ℕ, I (k + 1) = c * (I k) ^ 2)
    (hxsum : ∀ k ≥ 1, (x k : ℝ) = ∑ j ∈ Finset.Icc 1 k, I j) : IsHalfLineCritical x := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  set a := c * I 0
  have hI : ∀ k : ℕ, I k = (1 / c) * a ^ (2 ^ k) := quadratic_recurrence_explicit hc0.ne' hrec
  rcases eq_or_lt_of_le hc with rfl | hc_gt
  · have hI1 : ∀ k : ℕ, I k = a ^ (2 ^ k) := fun k ↦ by simpa [one_div] using hI k
    let ε : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (∑ j ∈ Finset.Ico 1 k, I j) / a ^ (2 ^ k)
    have hI_pos : ∀ k : ℕ, 0 < I k := fun k ↦ by
      rw [hI1 k]; exact pow_pos (lt_trans zero_lt_one hcI0) _
    have hε_nonneg : ∀ k : ℕ, 0 ≤ ε k := by
      intro k; dsimp only [ε]; split_ifs
      · exact le_rfl
      · exact div_nonneg (Finset.sum_nonneg fun j _ ↦ (hI_pos j).le) (by positivity)
    have hε_le : ∀ k : ℕ, |ε k| ≤ (k : ℝ) / a ^ k := by
      intro k
      rw [abs_of_nonneg (hε_nonneg k)]
      dsimp only [ε]
      split_ifs with hk0
      · subst hk0; simp
      · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hsum_le : ∑ j ∈ Finset.Ico 1 k, I j ≤ (k : ℝ) * a ^ (2 ^ (k - 1)) := by
          calc ∑ j ∈ Finset.Ico 1 k, I j
              ≤ ∑ _j ∈ Finset.Ico 1 k, a ^ (2 ^ (k - 1)) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                rw [hI1 j]
                exact pow_le_pow_right₀ hcI0.le
                  (Nat.pow_le_pow_right (by omega) (by have := (Finset.mem_Ico.mp hj).2; omega))
            _ = ((k - 1 : ℕ) : ℝ) * a ^ (2 ^ (k - 1)) := by simp
            _ ≤ (k : ℝ) * a ^ (2 ^ (k - 1)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) (by positivity)
        have hpow_split : a ^ (2 ^ k) = a ^ (2 ^ (k - 1)) * a ^ (2 ^ (k - 1)) := by
          have : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_two]
          rw [this, pow_add]
        have hdiv_le : (∑ j ∈ Finset.Ico 1 k, I j) / a ^ (2 ^ k) ≤ (k : ℝ) / a ^ (2 ^ (k - 1)) := by
          refine le_trans (div_le_div_of_nonneg_right hsum_le (by positivity)) (le_of_eq ?_)
          rw [hpow_split]
          have ha_ne : a ^ (2 ^ (k - 1)) ≠ 0 := pow_ne_zero _ (by linarith)
          field_simp [ha_ne]
        have hk_le_pow : k ≤ 2 ^ (k - 1) := by have := Nat.lt_two_pow_self (n := k - 1); omega
        exact le_trans hdiv_le (div_le_div_of_nonneg_left (Nat.cast_nonneg k)
          (pow_pos (lt_trans zero_lt_one hcI0) k) (pow_le_pow_right₀ hcI0.le hk_le_pow))
    have hdom_sum : Summable (fun k : ℕ ↦ (k : ℝ) / a ^ k) := by
      set r := (1 + a⁻¹) / 2
      have ha_inv_lt : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ hcI0
      have hr0 : 0 ≤ r := by dsimp [r]; positivity
      have hr1 : r < 1 := by dsimp [r]; linarith
      have hr_gt : a⁻¹ < r := by dsimp [r]; linarith
      have hratio :
          Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ) * a⁻¹) atTop (𝓝 (1 * a⁻¹)) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 1)
        rw [add_zero] at h1
        refine (h1.congr' ?_).mul tendsto_const_nhds
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hk0]
      rw [one_mul] at hratio
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hratio.eventually (gt_mem_nhds hr_gt))
      set K := max N 1
      have hpow_le : ∀ m : ℕ, ((m + K : ℕ) : ℝ) / a ^ (m + K) ≤ ((K : ℝ) / a ^ K) * r ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hkm : K ≤ m + K := by omega
          have hstep := hN (m + K) (le_trans (le_max_left N 1) hkm)
          have hmk_pos : (0 : ℝ) < ((m + K : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right N 1)) hkm)
          have hdiv_eq : ((m + 1 + K : ℕ) : ℝ) / a ^ (m + 1 + K) =
              (((m + K + 1 : ℕ) : ℝ) / ((m + K : ℕ) : ℝ) * a⁻¹) *
                (((m + K : ℕ) : ℝ) / a ^ (m + K)) := by
            have ha0 : a ≠ 0 := (lt_trans zero_lt_one hcI0).ne'
            rw [show m + 1 + K = m + K + 1 by omega, pow_succ]
            field_simp [hmk_pos.ne', ha0]
          rw [hdiv_eq, pow_succ]
          calc (((m + K + 1 : ℕ) : ℝ) / ((m + K : ℕ) : ℝ) * a⁻¹) *
                  (((m + K : ℕ) : ℝ) / a ^ (m + K))
              ≤ r * (((K : ℝ) / a ^ K) * r ^ m) :=
                mul_le_mul hstep.le ih (by positivity) hr0
            _ = ((K : ℝ) / a ^ K) * (r ^ m * r) := by ring
      rw [← summable_nat_add_iff K]
      exact Summable.of_nonneg_of_le (fun m ↦ by positivity) hpow_le
        ((summable_geometric_of_lt_one hr0 hr1).mul_left _)
    have hε_sum : Summable (fun k : ℕ ↦ |ε k|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hε_le hdom_sum
    refine isHalfLineCritical_of_eq_pow_two_pow_mul_one_add hx hcI0 hε_sum fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by omega
    have hIcc : Finset.Icc 1 k = insert k (Finset.Ico 1 k) := by ext; simp; omega
    rw [hxsum k hk, hIcc, Finset.sum_insert (by simp), hI1 k]
    dsimp only [ε]; rw [ite_eq_right hk0]
    have ha_ne : a ^ (2 ^ k) ≠ 0 := pow_ne_zero _ (by linarith)
    field_simp [ha_ne]
  · refine isHalfLineCritical_of_asymptotic_mul_pow_two_pow_lt_one hx hcI0
      (one_div_pos.mpr hc0) ((div_lt_one hc0).mpr hc_gt) ?_
    have hsim := tendsto_sum_div_quadratic_recurrence_one hc0 hcI0 hrec
    refine hsim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [hxsum k hk, hI k]

/-- **Remark 2.18 (non-criticality for $|I_{k+1}| = c |I_k|^2$ with $0 < c < 1$, lines 366–380)**:
If trap spacings satisfy $I_{k+1} = c I_k^2$ with $0 < c < 1$ and $c I_0 > 1$ and
$x_k = \sum_{j=1}^k I_j$ for $k \ge 1$, then the half-line model is non-critical. -/
theorem not_isHalfLineCritical_of_quadratic_recurrence_lt_one {x : ℕ → ℤ} (hx : IsTrapSeq x)
    {I : ℕ → ℝ} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hcI0 : 1 < c * I 0)
    (hrec : ∀ k : ℕ, I (k + 1) = c * (I k) ^ 2)
    (hxsum : ∀ k ≥ 1, (x k : ℝ) = ∑ j ∈ Finset.Icc 1 k, I j) : ¬ IsHalfLineCritical x := by
  refine not_isHalfLineCritical_of_asymptotic_mul_pow_two_pow_gt_one hx hcI0
    ((one_lt_div hc0).mpr hc1) ?_
  have hsim := tendsto_sum_div_quadratic_recurrence_one hc0 hcI0 hrec
  refine hsim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [hxsum k hk, quadratic_recurrence_explicit hc0.ne' hrec k]

/-- The concrete trap sequence $x_k = 2^{2^k}$ yields a critical half-line walk. -/
theorem isHalfLineCritical_criticalDoubleExpSeq :
    IsHalfLineCritical criticalDoubleExpSeq :=
  (isHalfLineCritical_iff_tendsto_seqA_atTop isTrapSeq_criticalDoubleExpSeq).mpr
    tendsto_seqA_criticalDoubleExpSeq

/-- The dilated trap sequence $y_k = 2 \cdot 2^{2^k}$ yields a non-critical half-line walk. -/
theorem not_isHalfLineCritical_noncriticalDoubleExpSeq :
    ¬ IsHalfLineCritical noncriticalDoubleExpSeq := by
  rw [isHalfLineCritical_iff_tendsto_seqA_atTop isTrapSeq_noncriticalDoubleExpSeq]
  exact not_tendsto_seqA_noncriticalDoubleExpSeq.2

/-- **Section 2.2 spacing-monotonicity counterexample (half-line)**:
Doubling every trap position ($y_k = 2 x_k > x_k$) can turn a critical half-line walk
($\mathbb{E}_1(\tau_+) = \infty$) into a non-critical one ($\mathbb{E}_1(\tau_+) < \infty$). -/
theorem exists_trapSeq_two_mul_halfLineCritical_and_noncritical :
    ∃ x y : ℕ → ℤ,
      IsTrapSeq x ∧ IsTrapSeq y ∧
        (∀ k : ℕ, y k = 2 * x k) ∧
        (∀ k ≥ 1, x k < y k) ∧
        IsHalfLineCritical x ∧
        ¬ IsHalfLineCritical y :=
  ⟨criticalDoubleExpSeq, noncriticalDoubleExpSeq,
    isTrapSeq_criticalDoubleExpSeq, isTrapSeq_noncriticalDoubleExpSeq,
    noncriticalDoubleExpSeq_eq_two_mul,
    fun _ hk ↦ criticalDoubleExpSeq_lt_noncriticalDoubleExpSeq hk,
    isHalfLineCritical_criticalDoubleExpSeq,
    not_isHalfLineCritical_noncriticalDoubleExpSeq⟩

/-- **Section 2.2 spacing-monotonicity counterexample (full Abelian sandpile on $\mathbb{Z}$)**:
Doubling every trap position of a symmetric trap configuration turns a critical Abelian sandpile
model (`IsCritical`, $\mathbb{E}_x(T) = \infty$ for all $x \in \mathbb{Z}$) into a non-critical
one (`IsNonCritical`, $\mathbb{E}_x(T) < \infty$ for all $x \in \mathbb{Z}$). -/
theorem exists_symmetric_trapSet_two_mul_critical_and_noncritical :
    ∃ x y : ℕ → ℤ,
      IsTrapSeq x ∧ IsTrapSeq y ∧
        (∀ k : ℕ, y k = 2 * x k) ∧
        (∀ k ≥ 1, x k < y k) ∧
        IsCritical (symmTrapSet x) ∧
        IsNonCritical (symmTrapSet y) := by
  refine ⟨criticalDoubleExpSeq, noncriticalDoubleExpSeq,
    isTrapSeq_criticalDoubleExpSeq, isTrapSeq_noncriticalDoubleExpSeq,
    noncriticalDoubleExpSeq_eq_two_mul,
    fun _ hk ↦ criticalDoubleExpSeq_lt_noncriticalDoubleExpSeq hk, ?_, ?_⟩
  · exact (isCritical_symmTrapSet_iff isTrapSeq_criticalDoubleExpSeq).mpr
      isHalfLineCritical_criticalDoubleExpSeq
  · have hnc : ¬ IsCritical (symmTrapSet noncriticalDoubleExpSeq) := by
      rw [isCritical_symmTrapSet_iff isTrapSeq_noncriticalDoubleExpSeq]
      exact not_isHalfLineCritical_noncriticalDoubleExpSeq
    exact not_not.mp hnc

end Papers.arxiv_2509_03697
