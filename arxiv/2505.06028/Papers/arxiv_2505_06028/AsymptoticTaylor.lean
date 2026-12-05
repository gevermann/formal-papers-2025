module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emma Caizergues, François Durand, Marc Noy,
Élie de Panafieu, and Vlady Ravelomanana, "Probability of a Condorcet Winner for Large
Electorates: An Analytic Combinatorics Approach", arXiv:2505.06028 (v1),
https://arxiv.org/abs/2505.06028. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Analytic.Multivariate.CumulantSmoothness
public import PaperLib.Combinatorics.Analytic.Multivariate.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2505_06028.SingularityContour

import Mathlib.Analysis.Complex.Exponential

/-!
# Formal Taylor Polynomials and Remainder Bounds (`arXiv:2505.06028`, Appendix A.4)

Formalizes the univariate and multivariate formal Taylor series, degree/parity/norm bounds,
and zeroth-order expansion for $F(\bm{t}, y)$ used in Theorem `\label{th:asympt_expansion}`
and Lemma `\label{th:compute_a1}` (`arxiv.tex`, Appendix A.4, lines 3126–3625).

## Main declarations

- `subcriticalFactorSeries`, `criticalFactorSeries`, `expMomentPoly`, `asymptTaylorPoly`,
  `singularityShiftVec`, `evalIPoly`, `polyL1Norm`: formal factor series, Taylor polynomials
  $F_{\mathrm{poly}, k}$, singularity shift vector $\bm{b}$, complex $i\bm{t}$-evaluation, and
  polynomial $\ell^1$ coefficient norm.
- `asymptTaylorPoly_mem_support_parity`, `asymptTaylorPoly_mem_support_deg_le`,
  `asymptTaylorPoly_coeff_abs_sum_le`: parity, degree bound $\le 3k$, and uniform $\ell^1$ bound
  on bounded deviation sets.
- `asymptTaylorPoly_zero`: explicit formula for $k = 0$.

## Source correspondence

- `arxiv.tex`:
  - Appendix A.4 (`\label{th:asympt_expansion}`, lines 3216–3625).

## Formalization notes

- Lines 3502 and 3520: the coefficient of $y^1$ in
  $A(\bm{\zeta} e^{i \bm{t} y})$ carries the coordinatewise factor $\zeta_j$ on
  $\partial_j A(\bm{\zeta})$, recorded explicitly in `asymptTaylorPoly_one`.
-/

public section

namespace Papers.arxiv_2505_06028

open Filter MvPowerSeries
open scoped Matrix Topology

/-! ### 1. Formal Taylor Series, Polynomials, and Singularity Shift -/

/-- Formal univariate Taylor series $(1 - x e^T)^{-1}$ in $\mathbb{R}\llbracket T\rrbracket$. -/
noncomputable def subcriticalFactorSeries (x : ℝ) : PowerSeries ℝ :=
  (PowerSeries.mk fun m : ℕ ↦ if m = 0 then 1 - x else -(x / (m.factorial : ℝ)))⁻¹

/-- Unfolding definition of `subcriticalFactorSeries`. -/
theorem subcriticalFactorSeries_def (x : ℝ) :
    subcriticalFactorSeries x =
      (PowerSeries.mk fun m : ℕ ↦ if m = 0 then 1 - x else -(x / (m.factorial : ℝ)))⁻¹ := by
  rfl

/-- Formal univariate Taylor series $T / (e^T - 1)$ in $\mathbb{R}\llbracket T\rrbracket$. -/
noncomputable def criticalFactorSeries : PowerSeries ℝ :=
  (PowerSeries.mk fun m : ℕ ↦ 1 / ((m + 1).factorial : ℝ))⁻¹

/-- Unfolding definition of `criticalFactorSeries`. -/
theorem criticalFactorSeries_def :
    criticalFactorSeries = (PowerSeries.mk fun m : ℕ ↦ 1 / ((m + 1).factorial : ℝ))⁻¹ := by
  rfl

/-- Homogeneous degree-$q$ polynomial $\frac{1}{q!} \sum_m f_m x^m (\sum_j m_j X_j)^q$ encoding
the order-$q$ exponential Taylor term of a real series $F$ at $x$. -/
noncomputable def expMomentPoly {d : ℕ} (F : MvPowerSeries (Fin d) ℝ) (x : Fin d → ℝ) (q : ℕ) :
    MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (1 / (q.factorial : ℝ)) * ∑ f : Fin q → Fin d,
    MvPolynomial.C (∑' m : Fin d →₀ ℕ,
      MvPowerSeries.coeff m F * (∏ j : Fin d, x j ^ (m j)) * ∏ i : Fin q, (m (f i) : ℝ)) *
    ∏ i : Fin q, MvPolynomial.X (f i)

/-- Unfolding definition of `expMomentPoly`. -/
theorem expMomentPoly_def {d : ℕ} (F : MvPowerSeries (Fin d) ℝ) (x : Fin d → ℝ) (q : ℕ) :
    expMomentPoly F x q = MvPolynomial.C (1 / (q.factorial : ℝ)) * ∑ f : Fin q → Fin d,
      MvPolynomial.C (∑' m : Fin d →₀ ℕ,
        MvPowerSeries.coeff m F * (∏ j : Fin d, x j ^ (m j)) * ∏ i : Fin q, (m (f i) : ℝ)) *
      ∏ i : Fin q, MvPolynomial.X (f i) := by
  rfl

/-- Order-$k$ formal Taylor polynomial $F_{\mathrm{poly}, k}(\bm{d})$ in $X_1, \dots, X_d$
corresponding to $F_k(\bm{t})$ with $X_j = i t_j$ and deviation
$\bm{d} = \bm{\kappa}_n - \bm{\lambda} n$. -/
noncomputable def asymptTaylorPoly {d : ℕ} (B A : MvPowerSeries (Fin d) ℝ)
    (τ : Fin d → ℝ) (k : ℕ) (dvec : Fin d → ℝ) : MvPolynomial (Fin d) ℝ :=
  let ζ := Real.expVec τ
  let S := MvPowerSeries.subcriticalSet τ
  let C := MvPowerSeries.criticalSet τ
  let Z := B.evalReal ζ
  let S₁ : PowerSeries (MvPolynomial (Fin d) ℝ) := PowerSeries.mk fun q ↦ expMomentPoly A ζ q
  let S₂ : PowerSeries (MvPolynomial (Fin d) ℝ) := ∏ j ∈ S, PowerSeries.mk fun m ↦
    MvPolynomial.C (PowerSeries.coeff m (subcriticalFactorSeries (ζ j))) * MvPolynomial.X j ^ m
  let S₃ : PowerSeries (MvPolynomial (Fin d) ℝ) := ∏ j ∈ C, PowerSeries.mk fun m ↦
    MvPolynomial.C (PowerSeries.coeff m criticalFactorSeries) * MvPolynomial.X j ^ m
  let S₄ : PowerSeries (MvPolynomial (Fin d) ℝ) := PowerSeries.mk fun q ↦
    MvPolynomial.C (1 / (q.factorial : ℝ)) *
      (- ∑ j : Fin d, MvPolynomial.C (dvec j) * MvPolynomial.X j) ^ q
  let U_B : PowerSeries (MvPolynomial (Fin d) ℝ) := PowerSeries.mk fun q ↦
    if q = 0 then 0 else MvPolynomial.C (1 / Z) * expMomentPoly B ζ q
  let logTerm : ℕ → MvPolynomial (Fin d) ℝ := fun m ↦
    ∑ a ∈ Finset.Ico 1 (m + 1),
      MvPolynomial.C ((-1 : ℝ) ^ (a - 1) / (a : ℝ)) * PowerSeries.coeff m (U_B ^ a)
  let E_tail : PowerSeries (MvPolynomial (Fin d) ℝ) := PowerSeries.mk fun m ↦
    if m = 0 then 0 else logTerm (m + 2)
  let S₅ : PowerSeries (MvPolynomial (Fin d) ℝ) := PowerSeries.mk fun m ↦
    ∑ s ∈ Finset.range (m + 1),
      MvPolynomial.C (1 / (s.factorial : ℝ)) * PowerSeries.coeff m (E_tail ^ s)
  PowerSeries.coeff k (S₁ * S₂ * S₃ * S₄ * S₅)

/-- Unfolding definition of `asymptTaylorPoly`. -/
theorem asymptTaylorPoly_def {d : ℕ} (B A : MvPowerSeries (Fin d) ℝ)
    (τ : Fin d → ℝ) (k : ℕ) (dvec : Fin d → ℝ) :
    asymptTaylorPoly B A τ k dvec =
      let ζ := Real.expVec τ
      let S := MvPowerSeries.subcriticalSet τ
      let C := MvPowerSeries.criticalSet τ
      let Z := B.evalReal ζ
      let S₁ : PowerSeries (MvPolynomial (Fin d) ℝ) := PowerSeries.mk fun q ↦ expMomentPoly A ζ q
      let S₂ : PowerSeries (MvPolynomial (Fin d) ℝ) := ∏ j ∈ S, PowerSeries.mk fun m ↦
        MvPolynomial.C (PowerSeries.coeff m (subcriticalFactorSeries (ζ j))) *
          MvPolynomial.X j ^ m
      let S₃ : PowerSeries (MvPolynomial (Fin d) ℝ) := ∏ j ∈ C, PowerSeries.mk fun m ↦
        MvPolynomial.C (PowerSeries.coeff m criticalFactorSeries) * MvPolynomial.X j ^ m
      let S₄ : PowerSeries (MvPolynomial (Fin d) ℝ) := PowerSeries.mk fun q ↦
        MvPolynomial.C (1 / (q.factorial : ℝ)) *
          (- ∑ j : Fin d, MvPolynomial.C (dvec j) * MvPolynomial.X j) ^ q
      let U_B : PowerSeries (MvPolynomial (Fin d) ℝ) := PowerSeries.mk fun q ↦
        if q = 0 then 0 else MvPolynomial.C (1 / Z) * expMomentPoly B ζ q
      let logTerm : ℕ → MvPolynomial (Fin d) ℝ := fun m ↦
        ∑ a ∈ Finset.Ico 1 (m + 1),
          MvPolynomial.C ((-1 : ℝ) ^ (a - 1) / (a : ℝ)) * PowerSeries.coeff m (U_B ^ a)
      let E_tail : PowerSeries (MvPolynomial (Fin d) ℝ) := PowerSeries.mk fun m ↦
        if m = 0 then 0 else logTerm (m + 2)
      let S₅ : PowerSeries (MvPolynomial (Fin d) ℝ) := PowerSeries.mk fun m ↦
        ∑ s ∈ Finset.range (m + 1),
          MvPolynomial.C (1 / (s.factorial : ℝ)) * PowerSeries.coeff m (E_tail ^ s)
      PowerSeries.coeff k (S₁ * S₂ * S₃ * S₄ * S₅) := by
  rfl

/-- Singularity shift vector $\bm{b}$ from `\label{th:compute_a1}` (`arxiv.tex`, lines 3487–3488):
$b_j = -1/2$ for $j \in \mathcal{C}$ and $b_j = \zeta_j / (1 - \zeta_j)$ for $j \in \mathcal{S}$. -/
noncomputable def singularityShiftVec {d : ℕ} (τ : Fin d → ℝ) (j : Fin d) : ℝ :=
  if j ∈ MvPowerSeries.criticalSet τ then -(1 / 2 : ℝ) else Real.exp (τ j) / (1 - Real.exp (τ j))

/-- Unfolding definition of `singularityShiftVec`. -/
theorem singularityShiftVec_def {d : ℕ} (τ : Fin d → ℝ) :
    singularityShiftVec τ = fun j ↦
      if j ∈ MvPowerSeries.criticalSet τ then -(1 / 2 : ℝ)
      else Real.exp (τ j) / (1 - Real.exp (τ j)) := by
  rfl

/-- Coordinatewise evaluation of `singularityShiftVec`. -/
@[simp, grind =]
theorem singularityShiftVec_apply {d : ℕ} (τ : Fin d → ℝ) (j : Fin d) :
    singularityShiftVec τ j =
      if j ∈ MvPowerSeries.criticalSet τ then -(1 / 2 : ℝ)
      else Real.exp (τ j) / (1 - Real.exp (τ j)) := by
  rfl

/-! ### 2. Polynomial Parity, Degree, and L1-Norm Machinery -/

private def HasDegreeParity {d : ℕ} (k : ℕ) (P : MvPolynomial (Fin d) ℝ) : Prop :=
  ∀ m ∈ P.support, (∑ j : Fin d, m j) % 2 = k % 2

private lemma hasDegreeParity_zero {d : ℕ} (k : ℕ) :
    HasDegreeParity k (0 : MvPolynomial (Fin d) ℝ) := by
  intro m hm; simp at hm

private lemma hasDegreeParity_C {d : ℕ} (c : ℝ) :
    HasDegreeParity 0 (MvPolynomial.C c : MvPolynomial (Fin d) ℝ) := by
  intro m hm
  rw [← MvPolynomial.monomial_zero'] at hm
  have hm0 : m = 0 := by simpa using MvPolynomial.support_monomial_subset hm
  subst hm0; simp

private lemma hasDegreeParity_X {d : ℕ} (j : Fin d) :
    HasDegreeParity 1 (MvPolynomial.X j : MvPolynomial (Fin d) ℝ) := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm; simp [Finsupp.single_apply]

private lemma hasDegreeParity_of_mod_eq {d : ℕ} {k k' : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hmod : k % 2 = k' % 2) (hP : HasDegreeParity k P) : HasDegreeParity k' P :=
  fun m hm ↦ (hP m hm).trans hmod

private lemma hasDegreeParity_add {d : ℕ} {k : ℕ} {P Q : MvPolynomial (Fin d) ℝ}
    (hP : HasDegreeParity k P) (hQ : HasDegreeParity k Q) : HasDegreeParity k (P + Q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hmP | hmQ
  · exact hP m hmP
  · exact hQ m hmQ

private lemma hasDegreeParity_neg {d : ℕ} {k : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : HasDegreeParity k P) : HasDegreeParity k (-P) := by
  intro m hm
  have : m ∈ P.support := by simpa using hm
  exact hP m this

private lemma hasDegreeParity_C_mul {d : ℕ} {k : ℕ} (c : ℝ) {P : MvPolynomial (Fin d) ℝ}
    (hP : HasDegreeParity k P) : HasDegreeParity k (MvPolynomial.C c * P) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul (MvPolynomial.C c) P hm) with
    ⟨a, ha, b, hb, rfl⟩
  rw [← MvPolynomial.monomial_zero'] at ha
  have ha0 : a = 0 := by simpa using MvPolynomial.support_monomial_subset ha
  subst ha0; simpa using hP b hb

private lemma hasDegreeParity_mul {d : ℕ} {k₁ k₂ : ℕ} {P Q : MvPolynomial (Fin d) ℝ}
    (hP : HasDegreeParity k₁ P) (hQ : HasDegreeParity k₂ Q) :
    HasDegreeParity (k₁ + k₂) (P * Q) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hm) with ⟨a, ha, b, hb, rfl⟩
  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
  rw [Nat.add_mod, hP a ha, hQ b hb, ← Nat.add_mod]

private lemma hasDegreeParity_sum {ι : Type*} {d : ℕ} {k : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin d) ℝ) (hf : ∀ i ∈ s, HasDegreeParity k (f i)) :
    HasDegreeParity k (∑ i ∈ s, f i) := by
  intro m hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨i, hi, hmi⟩
  exact hf i hi m hmi

private lemma hasDegreeParity_pow {d : ℕ} {k : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : HasDegreeParity k P) (n : ℕ) : HasDegreeParity (n * k) (P ^ n) := by
  induction n with
  | zero => simpa using hasDegreeParity_C (1 : ℝ)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact hasDegreeParity_mul ih hP

private lemma hasDegreeParity_prod_X {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Fin d) :
    HasDegreeParity s.card (∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial (Fin d) ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDegreeParity_C (1 : ℝ)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact hasDegreeParity_mul (hasDegreeParity_X (f a)) ih

private def HasTotalDegLe {d : ℕ} (D : ℕ) (P : MvPolynomial (Fin d) ℝ) : Prop :=
  ∀ m ∈ P.support, ∑ j : Fin d, m j ≤ D

private lemma hasTotalDegLe_mono {d : ℕ} {D₁ D₂ : ℕ} (h : D₁ ≤ D₂)
    {P : MvPolynomial (Fin d) ℝ} (hP : HasTotalDegLe D₁ P) : HasTotalDegLe D₂ P :=
  fun m hm ↦ (hP m hm).trans h

private lemma hasTotalDegLe_zero {d : ℕ} (D : ℕ) :
    HasTotalDegLe D (0 : MvPolynomial (Fin d) ℝ) := by
  intro m hm; simp at hm

private lemma hasTotalDegLe_C {d : ℕ} (D : ℕ) (c : ℝ) :
    HasTotalDegLe D (MvPolynomial.C c : MvPolynomial (Fin d) ℝ) := by
  intro m hm
  rw [← MvPolynomial.monomial_zero'] at hm
  have hm0 : m = 0 := by simpa using MvPolynomial.support_monomial_subset hm
  subst hm0; simp

private lemma hasTotalDegLe_X {d : ℕ} (j : Fin d) :
    HasTotalDegLe 1 (MvPolynomial.X j : MvPolynomial (Fin d) ℝ) := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm; simp [Finsupp.single_apply]

private lemma hasTotalDegLe_add {d : ℕ} {D : ℕ} {P Q : MvPolynomial (Fin d) ℝ}
    (hP : HasTotalDegLe D P) (hQ : HasTotalDegLe D Q) : HasTotalDegLe D (P + Q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hmP | hmQ
  · exact hP m hmP
  · exact hQ m hmQ

private lemma hasTotalDegLe_neg {d : ℕ} {D : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : HasTotalDegLe D P) : HasTotalDegLe D (-P) := by
  intro m hm
  have : m ∈ P.support := by simpa using hm
  exact hP m this

private lemma hasTotalDegLe_C_mul {d : ℕ} {D : ℕ} (c : ℝ) {P : MvPolynomial (Fin d) ℝ}
    (hP : HasTotalDegLe D P) : HasTotalDegLe D (MvPolynomial.C c * P) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul (MvPolynomial.C c) P hm) with
    ⟨a, ha, b, hb, rfl⟩
  rw [← MvPolynomial.monomial_zero'] at ha
  have ha0 : a = 0 := by simpa using MvPolynomial.support_monomial_subset ha
  subst ha0; simpa using hP b hb

private lemma hasTotalDegLe_mul {d : ℕ} {D₁ D₂ : ℕ} {P Q : MvPolynomial (Fin d) ℝ}
    (hP : HasTotalDegLe D₁ P) (hQ : HasTotalDegLe D₂ Q) :
    HasTotalDegLe (D₁ + D₂) (P * Q) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hm) with ⟨a, ha, b, hb, rfl⟩
  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
  exact Nat.add_le_add (hP a ha) (hQ b hb)

private lemma hasTotalDegLe_sum {ι : Type*} {d : ℕ} {D : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin d) ℝ) (hf : ∀ i ∈ s, HasTotalDegLe D (f i)) :
    HasTotalDegLe D (∑ i ∈ s, f i) := by
  intro m hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨i, hi, hmi⟩
  exact hf i hi m hmi

private lemma hasTotalDegLe_pow {d : ℕ} {D : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : HasTotalDegLe D P) (n : ℕ) : HasTotalDegLe (n * D) (P ^ n) := by
  induction n with
  | zero => simpa using hasTotalDegLe_C 0 (1 : ℝ)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact hasTotalDegLe_mul ih hP

private lemma hasTotalDegLe_prod_X {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Fin d) :
    HasTotalDegLe s.card (∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial (Fin d) ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasTotalDegLe_C 0 (1 : ℝ)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact hasTotalDegLe_mul (hasTotalDegLe_X (f a)) ih

/-- Coefficient $\ell^1$-norm $\sum_{m} |P_m|$ of a multivariate real polynomial. -/
noncomputable def polyL1Norm {d : ℕ} (P : MvPolynomial (Fin d) ℝ) : ℝ :=
  ∑ m ∈ P.support, |P.coeff m|

/-- Unfolding definition of `polyL1Norm`. -/
theorem polyL1Norm_def {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    polyL1Norm P = ∑ m ∈ P.support, |P.coeff m| := by
  rfl

/-- Nonnegativity of `polyL1Norm`. -/
theorem polyL1Norm_nonneg {d : ℕ} (P : MvPolynomial (Fin d) ℝ) : 0 ≤ polyL1Norm P :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma polyL1Norm_zero {d : ℕ} : polyL1Norm (0 : MvPolynomial (Fin d) ℝ) = 0 := by
  simp [polyL1Norm]

/-- Coefficient $\ell^1$-norm of a constant polynomial. -/
theorem polyL1Norm_C {d : ℕ} (c : ℝ) :
    polyL1Norm (MvPolynomial.C c : MvPolynomial (Fin d) ℝ) = |c| := by
  by_cases hc : c = 0
  · subst hc; simp [polyL1Norm]
  · simp [polyL1Norm, MvPolynomial.support_C, hc]

/-- Coefficient $\ell^1$-norm of a coordinate variable `MvPolynomial.X j`. -/
theorem polyL1Norm_X {d : ℕ} (j : Fin d) :
    polyL1Norm (MvPolynomial.X j : MvPolynomial (Fin d) ℝ) = 1 := by
  simp [polyL1Norm, MvPolynomial.support_X]

private lemma polyL1Norm_monomial_le {d : ℕ} (m : Fin d →₀ ℕ) (c : ℝ) :
    polyL1Norm (MvPolynomial.monomial m c) ≤ |c| := by
  by_cases hc : c = 0
  · subst hc; simp [polyL1Norm]
  · simp [polyL1Norm, MvPolynomial.support_monomial, hc]

/-- Triangle inequality for `polyL1Norm`. -/
theorem polyL1Norm_add {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ) :
    polyL1Norm (P + Q) ≤ polyL1Norm P + polyL1Norm Q := by
  classical
  let s := P.support ∪ Q.support
  have hP : polyL1Norm P = ∑ m ∈ s, |P.coeff m| := by
    rw [polyL1Norm]
    exact Finset.sum_subset Finset.subset_union_left fun m _ hm ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero]
  have hQ : polyL1Norm Q = ∑ m ∈ s, |Q.coeff m| := by
    rw [polyL1Norm]
    exact Finset.sum_subset Finset.subset_union_right fun m _ hm ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero]
  have hPQ : polyL1Norm (P + Q) = ∑ m ∈ s, |(P + Q).coeff m| := by
    rw [polyL1Norm]
    exact Finset.sum_subset MvPolynomial.support_add fun m _ hm ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero]
  rw [hPQ, hP, hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from
    DFunLike.congr_fun (AddMonoidAlgebra.coeff_add P Q) m]
  exact abs_add_le _ _

/-- Negation invariance of `polyL1Norm`. -/
theorem polyL1Norm_neg {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    polyL1Norm (-P) = polyL1Norm P := by
  rw [polyL1Norm, polyL1Norm]
  have hsupp : (-P).support = P.support := by
    ext m; simp [MvPolynomial.mem_support_iff]
  rw [hsupp]
  exact Finset.sum_congr rfl fun m _ ↦ by simp

/-- Triangle inequality for finite sums under `polyL1Norm`. -/
theorem polyL1Norm_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin d) ℝ) :
    polyL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1Norm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyL1Norm_add _ _).trans (add_le_add le_rfl ih)

/-- Submultiplicativity of `polyL1Norm`. -/
theorem polyL1Norm_mul {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ) :
    polyL1Norm (P * Q) ≤ polyL1Norm P * polyL1Norm Q := by
  have hmul : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ MvPolynomial.monomial_mul_monomial
  rw [hmul]
  refine (polyL1Norm_sum _ _).trans ?_
  calc ∑ a ∈ P.support, polyL1Norm (∑ b ∈ Q.support,
          MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support,
          polyL1Norm (MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b)) :=
        Finset.sum_le_sum fun a _ ↦ polyL1Norm_sum _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, |P.coeff a * Q.coeff b| :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ polyL1Norm_monomial_le _ _
    _ = polyL1Norm P * polyL1Norm Q := by
        simp_rw [abs_mul, ← Finset.mul_sum, ← Finset.sum_mul]; rfl

/-- Scalar-multiplication bound for `polyL1Norm`. -/
theorem polyL1Norm_C_mul {d : ℕ} (c : ℝ) (P : MvPolynomial (Fin d) ℝ) :
    polyL1Norm (MvPolynomial.C c * P) ≤ |c| * polyL1Norm P :=
  (polyL1Norm_mul _ _).trans_eq (by rw [polyL1Norm_C])

/-- Power bound for `polyL1Norm`. -/
theorem polyL1Norm_pow {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (n : ℕ) :
    polyL1Norm (P ^ n) ≤ polyL1Norm P ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← MvPolynomial.C_1, polyL1Norm_C, abs_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (polyL1Norm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (polyL1Norm_nonneg P))

/-- Complex evaluation of a real multivariate polynomial at $i \bm{t}$. -/
noncomputable def evalIPoly {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (t : Fin d → ℂ) : ℂ :=
  MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun j ↦ Complex.I * t j) P

/-- Unfolding definition of `evalIPoly`. -/
theorem evalIPoly_def {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (t : Fin d → ℂ) :
    evalIPoly P t = MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun j ↦ Complex.I * t j) P := by
  rfl

private lemma evalIPoly_eq_sum_support {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (t : Fin d → ℂ) :
    evalIPoly P t = ∑ m ∈ P.support,
      (P.coeff m : ℂ) * Complex.I ^ (∑ j : Fin d, m j) * ∏ j : Fin d, t j ^ (m j) := by
  rw [evalIPoly, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have halg : (algebraMap ℝ ℂ) (P.coeff m) = (P.coeff m : ℂ) := rfl
  rw [halg]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

/-- Polynomial evaluation bound at $i\bm{t}$ in terms of `polyL1Norm P` and total degree. -/
theorem norm_evalIPoly_le {d : ℕ} {D : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hD : ∀ m ∈ P.support, ∑ j : Fin d, m j ≤ D) (t : Fin d → ℂ) :
    ‖evalIPoly P t‖ ≤ polyL1Norm P * (‖t‖ + 1) ^ D := by
  rw [evalIPoly_eq_sum_support]
  refine (norm_sum_le _ _).trans ?_
  rw [polyL1Norm, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_I, one_pow,
    mul_one, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hprod : (∏ j : Fin d, ‖t j ^ (m j)‖) ≤ (‖t‖ + 1) ^ (∑ j : Fin d, m j) := by
    calc (∏ j : Fin d, ‖t j ^ (m j)‖)
        = ∏ j : Fin d, ‖t j‖ ^ (m j) := by simp [norm_pow]
      _ ≤ ∏ j : Fin d, (‖t‖ + 1) ^ (m j) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm t j).trans (by linarith)) _
      _ = (‖t‖ + 1) ^ (∑ j : Fin d, m j) :=
          Finset.prod_pow_eq_pow_sum Finset.univ (fun j ↦ m j) (‖t‖ + 1)
  exact hprod.trans (pow_le_pow_right₀ (by linarith [norm_nonneg t]) (hD m hm))

/-! ### 3. Parity, Degree, and Uniform L1 Bounds for `asymptTaylorPoly` -/

private def SeriesHasParity {d : ℕ} (P : PowerSeries (MvPolynomial (Fin d) ℝ)) : Prop :=
  ∀ m : ℕ, HasDegreeParity m (PowerSeries.coeff m P)

private lemma seriesHasParity_mul {d : ℕ} {P Q : PowerSeries (MvPolynomial (Fin d) ℝ)}
    (hP : SeriesHasParity P) (hQ : SeriesHasParity Q) : SeriesHasParity (P * Q) := by
  intro m
  rw [PowerSeries.coeff_mul]
  refine hasDegreeParity_sum _ _ fun p hp ↦ ?_
  have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
  rw [← hsum]
  exact hasDegreeParity_mul (hP p.1) (hQ p.2)

private lemma seriesHasParity_pow {d : ℕ} {P : PowerSeries (MvPolynomial (Fin d) ℝ)}
    (hP : SeriesHasParity P) (n : ℕ) : SeriesHasParity (P ^ n) := by
  induction n with
  | zero =>
    intro m
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs with hm
    · subst hm; simpa using hasDegreeParity_C (1 : ℝ)
    · exact hasDegreeParity_zero m
  | succ n ih =>
    rw [pow_succ]
    exact seriesHasParity_mul ih hP

private lemma seriesHasParity_prod {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → PowerSeries (MvPolynomial (Fin d) ℝ)) (hf : ∀ i ∈ s, SeriesHasParity (f i)) :
    SeriesHasParity (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs with hm
    · subst hm; simpa using hasDegreeParity_C (1 : ℝ)
    · exact hasDegreeParity_zero m
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact seriesHasParity_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDegreeParity_expMomentPoly {d : ℕ} (F : MvPowerSeries (Fin d) ℝ)
    (x : Fin d → ℝ) (q : ℕ) : HasDegreeParity q (expMomentPoly F x q) := by
  rw [expMomentPoly_def]
  refine hasDegreeParity_C_mul _ (hasDegreeParity_sum _ _ fun f _ ↦ ?_)
  refine hasDegreeParity_C_mul _ ?_
  simpa using hasDegreeParity_prod_X (Finset.univ : Finset (Fin q)) f

private lemma hasTotalDegLe_expMomentPoly {d : ℕ} (F : MvPowerSeries (Fin d) ℝ)
    (x : Fin d → ℝ) (q : ℕ) : HasTotalDegLe q (expMomentPoly F x q) := by
  rw [expMomentPoly_def]
  refine hasTotalDegLe_C_mul _ (hasTotalDegLe_sum _ _ fun f _ ↦ ?_)
  refine hasTotalDegLe_C_mul _ ?_
  simpa using hasTotalDegLe_prod_X (Finset.univ : Finset (Fin q)) f

private def SeriesHasDegScale {d : ℕ} (P : PowerSeries (MvPolynomial (Fin d) ℝ))
    (c : ℕ) : Prop :=
  ∀ m : ℕ, HasTotalDegLe (c * m) (PowerSeries.coeff m P)

private lemma seriesHasDegScale_mul {d : ℕ} {c : ℕ}
    {P Q : PowerSeries (MvPolynomial (Fin d) ℝ)}
    (hP : SeriesHasDegScale P c) (hQ : SeriesHasDegScale Q c) :
    SeriesHasDegScale (P * Q) c := by
  intro m
  rw [PowerSeries.coeff_mul]
  refine hasTotalDegLe_sum _ _ fun p hp ↦ ?_
  have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
  have hmul := hasTotalDegLe_mul (hP p.1) (hQ p.2)
  rwa [← Nat.mul_add, hsum] at hmul

private lemma seriesHasDegScale_pow {d : ℕ} {c : ℕ}
    {P : PowerSeries (MvPolynomial (Fin d) ℝ)} (hP : SeriesHasDegScale P c) (n : ℕ) :
    SeriesHasDegScale (P ^ n) c := by
  induction n with
  | zero =>
    intro m
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact hasTotalDegLe_C _ 1
    · exact hasTotalDegLe_zero _
  | succ n ih =>
    rw [pow_succ]
    exact seriesHasDegScale_mul ih hP

private lemma seriesHasDegScale_prod {ι : Type*} {d : ℕ} {c : ℕ} (s : Finset ι)
    (f : ι → PowerSeries (MvPolynomial (Fin d) ℝ)) (hf : ∀ i ∈ s, SeriesHasDegScale (f i) c) :
    SeriesHasDegScale (∏ i ∈ s, f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs
    · exact hasTotalDegLe_C _ 1
    · exact hasTotalDegLe_zero _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact seriesHasDegScale_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma seriesHasDegScale_mono {d : ℕ} {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂)
    {P : PowerSeries (MvPolynomial (Fin d) ℝ)} (hP : SeriesHasDegScale P c₁) :
    SeriesHasDegScale P c₂ :=
  fun m ↦ hasTotalDegLe_mono (Nat.mul_le_mul_right m hc) (hP m)

private lemma hasTotalDegLe_pow_shift2 {d : ℕ} {P : PowerSeries (MvPolynomial (Fin d) ℝ)}
    (h0 : PowerSeries.coeff 0 P = 0) (hP : ∀ m, HasTotalDegLe (m + 2) (PowerSeries.coeff m P)) :
    ∀ s m : ℕ, HasTotalDegLe (m + 2 * s) (PowerSeries.coeff m (P ^ s)) := by
  intro s
  induction s with
  | zero =>
    intro m
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact hasTotalDegLe_C _ 1
    · exact hasTotalDegLe_zero _
  | succ s ih =>
    intro m
    rw [pow_succ, PowerSeries.coeff_mul]
    refine hasTotalDegLe_sum _ _ fun p hp ↦ ?_
    have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, h0, mul_zero]
      exact hasTotalDegLe_zero _
    · have hmul := hasTotalDegLe_mul (ih p.1) (hP p.2)
      have hle : p.1 + 2 * s + (p.2 + 2) = m + 2 * (s + 1) := by omega
      rwa [hle] at hmul

private noncomputable def asymptS1 {d : ℕ} (A : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  PowerSeries.mk fun q ↦ expMomentPoly A (Real.expVec τ) q

private noncomputable def asymptS2 {d : ℕ} (τ : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  ∏ j ∈ MvPowerSeries.subcriticalSet τ, PowerSeries.mk fun m ↦
    MvPolynomial.C (PowerSeries.coeff m (subcriticalFactorSeries (Real.expVec τ j))) *
      MvPolynomial.X j ^ m

private noncomputable def asymptS3 {d : ℕ} (τ : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  ∏ j ∈ MvPowerSeries.criticalSet τ, PowerSeries.mk fun m ↦
    MvPolynomial.C (PowerSeries.coeff m criticalFactorSeries) * MvPolynomial.X j ^ m

private noncomputable def asymptS4 {d : ℕ} (dvec : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  PowerSeries.mk fun q ↦
    MvPolynomial.C (1 / (q.factorial : ℝ)) *
      (- ∑ j : Fin d, MvPolynomial.C (dvec j) * MvPolynomial.X j) ^ q

private noncomputable def asymptUB {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  let ζ := Real.expVec τ
  let Z := B.evalReal ζ
  PowerSeries.mk fun q ↦ if q = 0 then 0 else MvPolynomial.C (1 / Z) * expMomentPoly B ζ q

private noncomputable def asymptLogTerm {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ)
    (m : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ a ∈ Finset.Ico 1 (m + 1),
    MvPolynomial.C ((-1 : ℝ) ^ (a - 1) / (a : ℝ)) * PowerSeries.coeff m (asymptUB B τ ^ a)

private noncomputable def asymptETail {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  PowerSeries.mk fun m ↦ if m = 0 then 0 else asymptLogTerm B τ (m + 2)

private noncomputable def asymptS5 {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) (τ : Fin d → ℝ) :
    PowerSeries (MvPolynomial (Fin d) ℝ) :=
  PowerSeries.mk fun m ↦
    ∑ s ∈ Finset.range (m + 1),
      MvPolynomial.C (1 / (s.factorial : ℝ)) * PowerSeries.coeff m (asymptETail B τ ^ s)

private lemma asymptTaylorPoly_eq_indep_mul {d : ℕ} (B A : MvPowerSeries (Fin d) ℝ)
    (τ : Fin d → ℝ) (k : ℕ) (dvec : Fin d → ℝ) :
    asymptTaylorPoly B A τ k dvec =
      PowerSeries.coeff k
        ((asymptS1 A τ * asymptS2 τ * asymptS3 τ * asymptS5 B τ) * asymptS4 dvec) := by
  rw [asymptTaylorPoly_def]
  dsimp only
  congr 1
  change asymptS1 A τ * asymptS2 τ * asymptS3 τ * asymptS4 dvec * asymptS5 B τ =
    asymptS1 A τ * asymptS2 τ * asymptS3 τ * asymptS5 B τ * asymptS4 dvec
  ring

private lemma asymptTaylorPoly_props {d : ℕ} (B A : MvPowerSeries (Fin d) ℝ)
    (τ : Fin d → ℝ) (k : ℕ) (dvec : Fin d → ℝ) :
    HasDegreeParity k (asymptTaylorPoly B A τ k dvec) ∧
      HasTotalDegLe (3 * k) (asymptTaylorPoly B A τ k dvec) := by
  rw [asymptTaylorPoly_eq_indep_mul]
  have hS₁_p : SeriesHasParity (asymptS1 A τ) := fun q ↦ by
    rw [asymptS1, PowerSeries.coeff_mk]; exact hasDegreeParity_expMomentPoly A _ q
  have hS₁_d : SeriesHasDegScale (asymptS1 A τ) 1 := fun q ↦ by
    rw [asymptS1, PowerSeries.coeff_mk, one_mul]; exact hasTotalDegLe_expMomentPoly A _ q
  have hS₂_p : SeriesHasParity (asymptS2 τ) :=
    seriesHasParity_prod (MvPowerSeries.subcriticalSet τ) _ fun j _ m ↦ by
      rw [PowerSeries.coeff_mk]
      exact hasDegreeParity_C_mul _ (by simpa using hasDegreeParity_pow (hasDegreeParity_X j) m)
  have hS₂_d : SeriesHasDegScale (asymptS2 τ) 1 :=
    seriesHasDegScale_prod (MvPowerSeries.subcriticalSet τ) _ fun j _ m ↦ by
      rw [PowerSeries.coeff_mk, one_mul]
      exact hasTotalDegLe_C_mul _ (by simpa using hasTotalDegLe_pow (hasTotalDegLe_X j) m)
  have hS₃_p : SeriesHasParity (asymptS3 τ) :=
    seriesHasParity_prod (MvPowerSeries.criticalSet τ) _ fun j _ m ↦ by
      rw [PowerSeries.coeff_mk]
      exact hasDegreeParity_C_mul _ (by simpa using hasDegreeParity_pow (hasDegreeParity_X j) m)
  have hS₃_d : SeriesHasDegScale (asymptS3 τ) 1 :=
    seriesHasDegScale_prod (MvPowerSeries.criticalSet τ) _ fun j _ m ↦ by
      rw [PowerSeries.coeff_mk, one_mul]
      exact hasTotalDegLe_C_mul _ (by simpa using hasTotalDegLe_pow (hasTotalDegLe_X j) m)
  have hlin_p : HasDegreeParity 1 (- ∑ j : Fin d, MvPolynomial.C (dvec j) * MvPolynomial.X j) :=
    hasDegreeParity_neg (hasDegreeParity_sum _ _ fun j _ ↦
      hasDegreeParity_C_mul _ (hasDegreeParity_X j))
  have hlin_d : HasTotalDegLe 1 (- ∑ j : Fin d, MvPolynomial.C (dvec j) * MvPolynomial.X j) :=
    hasTotalDegLe_neg (hasTotalDegLe_sum _ _ fun j _ ↦
      hasTotalDegLe_C_mul _ (hasTotalDegLe_X j))
  have hS₄_p : SeriesHasParity (asymptS4 dvec) := fun q ↦ by
    rw [asymptS4, PowerSeries.coeff_mk]
    exact hasDegreeParity_C_mul _ (by simpa using hasDegreeParity_pow hlin_p q)
  have hS₄_d : SeriesHasDegScale (asymptS4 dvec) 1 := fun q ↦ by
    rw [asymptS4, PowerSeries.coeff_mk, one_mul]
    exact hasTotalDegLe_C_mul _ (by simpa using hasTotalDegLe_pow hlin_d q)
  have hUB_p : SeriesHasParity (asymptUB B τ) := fun q ↦ by
    rw [asymptUB, PowerSeries.coeff_mk]
    split_ifs
    · exact hasDegreeParity_zero q
    · exact hasDegreeParity_C_mul _ (hasDegreeParity_expMomentPoly B _ q)
  have hUB_d : SeriesHasDegScale (asymptUB B τ) 1 := fun q ↦ by
    rw [asymptUB, PowerSeries.coeff_mk, one_mul]
    split_ifs
    · exact hasTotalDegLe_zero q
    · exact hasTotalDegLe_C_mul _ (hasTotalDegLe_expMomentPoly B _ q)
  have hlog_p : ∀ m, HasDegreeParity m (asymptLogTerm B τ m) := fun m ↦
    hasDegreeParity_sum _ _ fun a _ ↦
      hasDegreeParity_C_mul _ (seriesHasParity_pow hUB_p a m)
  have hlog_d : ∀ m, HasTotalDegLe m (asymptLogTerm B τ m) := fun m ↦
    hasTotalDegLe_sum _ _ fun a _ ↦
      hasTotalDegLe_C_mul _ (by simpa using seriesHasDegScale_pow hUB_d a m)
  have hE_p : SeriesHasParity (asymptETail B τ) := fun m ↦ by
    rw [asymptETail, PowerSeries.coeff_mk]
    split_ifs
    · exact hasDegreeParity_zero m
    · exact hasDegreeParity_of_mod_eq (by omega) (hlog_p (m + 2))
  have hE_0 : PowerSeries.coeff 0 (asymptETail B τ) = 0 := by
    rw [asymptETail, PowerSeries.coeff_mk]; simp
  have hE_d : ∀ m, HasTotalDegLe (m + 2) (PowerSeries.coeff m (asymptETail B τ)) := fun m ↦ by
    rw [asymptETail, PowerSeries.coeff_mk]
    split_ifs
    · exact hasTotalDegLe_zero _
    · exact hlog_d (m + 2)
  have hS₅_p : SeriesHasParity (asymptS5 B τ) := fun m ↦ by
    rw [asymptS5, PowerSeries.coeff_mk]
    exact hasDegreeParity_sum _ _ fun s _ ↦
      hasDegreeParity_C_mul _ (seriesHasParity_pow hE_p s m)
  have hS₅_d : SeriesHasDegScale (asymptS5 B τ) 3 := fun m ↦ by
    rw [asymptS5, PowerSeries.coeff_mk]
    refine hasTotalDegLe_sum _ _ fun s hs ↦ ?_
    have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    exact hasTotalDegLe_C_mul _
      (hasTotalDegLe_mono (by omega) (hasTotalDegLe_pow_shift2 hE_0 hE_d s m))
  refine ⟨?_, ?_⟩
  · exact seriesHasParity_mul (seriesHasParity_mul (seriesHasParity_mul
      (seriesHasParity_mul hS₁_p hS₂_p) hS₃_p) hS₅_p) hS₄_p k
  · exact seriesHasDegScale_mul (seriesHasDegScale_mul (seriesHasDegScale_mul
      (seriesHasDegScale_mul (seriesHasDegScale_mono (by norm_num) hS₁_d)
        (seriesHasDegScale_mono (by norm_num) hS₂_d))
      (seriesHasDegScale_mono (by norm_num) hS₃_d)) hS₅_d)
      (seriesHasDegScale_mono (by norm_num) hS₄_d) k

/-- Parity property of `asymptTaylorPoly`: every monomial in $F_{\mathrm{poly}, k}$ has total
degree congruent to $k$ modulo $2$. -/
theorem asymptTaylorPoly_mem_support_parity {d : ℕ} (B A : MvPowerSeries (Fin d) ℝ)
    (τ : Fin d → ℝ) (k : ℕ) (dvec : Fin d → ℝ) :
    ∀ m ∈ (asymptTaylorPoly B A τ k dvec).support, (∑ j : Fin d, m j) % 2 = k % 2 :=
  (asymptTaylorPoly_props B A τ k dvec).1

/-- Degree bound for `asymptTaylorPoly`: every monomial in $F_{\mathrm{poly}, k}$ has total
degree at most $3k$. -/
theorem asymptTaylorPoly_mem_support_deg_le {d : ℕ} (B A : MvPowerSeries (Fin d) ℝ)
    (τ : Fin d → ℝ) (k : ℕ) (dvec : Fin d → ℝ) :
    ∀ m ∈ (asymptTaylorPoly B A τ k dvec).support, (∑ j : Fin d, m j) ≤ 3 * k :=
  (asymptTaylorPoly_props B A τ k dvec).2

/-- Uniform $\ell^1$-norm bound on `asymptTaylorPoly` for bounded deviation vectors
$\bm{d} = \bm{\kappa}_n - \bm{\lambda} n$. -/
theorem asymptTaylorPoly_coeff_abs_sum_le {d : ℕ} (B A : MvPowerSeries (Fin d) ℝ)
    (τ : Fin d → ℝ) (k : ℕ) (C_κ : ℝ) :
    ∃ M ≥ 0, ∀ dvec : Fin d → ℝ, (∀ j : Fin d, |dvec j| ≤ C_κ) →
      ∑ m ∈ (asymptTaylorPoly B A τ k dvec).support,
        |(asymptTaylorPoly B A τ k dvec).coeff m| ≤ M := by
  let P_ind : PowerSeries (MvPolynomial (Fin d) ℝ) :=
    asymptS1 A τ * asymptS2 τ * asymptS3 τ * asymptS5 B τ
  let M_ind : ℝ := ∑ m ∈ Finset.range (k + 1), polyL1Norm (PowerSeries.coeff m P_ind)
  let M_S4 : ℝ := ∑ q ∈ Finset.range (k + 1), (1 / (q.factorial : ℝ)) * ((d : ℝ) * max C_κ 0) ^ q
  refine ⟨M_ind * M_S4, mul_nonneg (Finset.sum_nonneg fun _ _ ↦ polyL1Norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ by positivity), fun dvec hdvec ↦ ?_⟩
  have hS4_le : ∀ q : ℕ, polyL1Norm (PowerSeries.coeff q (asymptS4 dvec)) ≤
      (1 / (q.factorial : ℝ)) * ((d : ℝ) * max C_κ 0) ^ q := fun q ↦ by
    rw [asymptS4, PowerSeries.coeff_mk]
    refine (polyL1Norm_C_mul _ _).trans ?_
    rw [abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((polyL1Norm_pow _ q).trans ?_) (by positivity)
    refine pow_le_pow_left₀ (polyL1Norm_nonneg _) ?_ q
    rw [polyL1Norm_neg]
    refine (polyL1Norm_sum _ _).trans ?_
    calc ∑ j : Fin d, polyL1Norm (MvPolynomial.C (dvec j) * MvPolynomial.X j)
        ≤ ∑ j : Fin d, |dvec j| * polyL1Norm (MvPolynomial.X j) :=
          Finset.sum_le_sum fun j _ ↦ polyL1Norm_C_mul _ _
      _ ≤ ∑ _j : Fin d, max C_κ 0 := Finset.sum_le_sum fun j _ ↦ by
          rw [polyL1Norm_X, mul_one]; exact (hdvec j).trans (le_max_left _ _)
      _ = (d : ℝ) * max C_κ 0 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hasy : asymptTaylorPoly B A τ k dvec = PowerSeries.coeff k (P_ind * asymptS4 dvec) :=
    asymptTaylorPoly_eq_indep_mul B A τ k dvec
  change polyL1Norm (asymptTaylorPoly B A τ k dvec) ≤ M_ind * M_S4
  rw [hasy, PowerSeries.coeff_mul]
  refine (polyL1Norm_sum _ _).trans ?_
  calc ∑ p ∈ Finset.antidiagonal k,
        polyL1Norm (PowerSeries.coeff p.1 P_ind * PowerSeries.coeff p.2 (asymptS4 dvec))
      ≤ ∑ p ∈ Finset.antidiagonal k,
          polyL1Norm (PowerSeries.coeff p.1 P_ind) *
            polyL1Norm (PowerSeries.coeff p.2 (asymptS4 dvec)) :=
        Finset.sum_le_sum fun p _ ↦ polyL1Norm_mul _ _
    _ ≤ ∑ p ∈ Finset.antidiagonal k,
          polyL1Norm (PowerSeries.coeff p.1 P_ind) *
            ((1 / (p.2.factorial : ℝ)) * ((d : ℝ) * max C_κ 0) ^ p.2) :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hS4_le p.2) (polyL1Norm_nonneg _)
    _ ≤ ∑ m₁ ∈ Finset.range (k + 1), ∑ m₂ ∈ Finset.range (k + 1),
          polyL1Norm (PowerSeries.coeff m₁ P_ind) *
            ((1 / (m₂.factorial : ℝ)) * ((d : ℝ) * max C_κ 0) ^ m₂) := by
        rw [← Finset.sum_product']
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦
          mul_nonneg (polyL1Norm_nonneg _) (by positivity))
        have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩
    _ = M_ind * M_S4 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl

/-! ### 4. Explicit $k = 0$ and $k = 1$ Formulas -/

/-- Summability of moment-weighted absolute series coefficients under `ConvergesNear`. -/
theorem summable_abs_coeff_mul_prod_mul_sum_pow {d : ℕ}
    {F : MvPowerSeries (Fin d) ℝ} {ζ : Fin d → ℝ} (hζ : ∀ j, 0 ≤ ζ j)
    (hconv : F.ConvergesNear ζ) (q : ℕ) :
    Summable (fun m : Fin d →₀ ℕ ↦
      |MvPowerSeries.coeff m F| * (∏ j : Fin d, ζ j ^ (m j)) * (∑ j : Fin d, (m j : ℝ)) ^ q) := by
  by_cases hd0 : d = 0
  · subst hd0
    exact Summable.of_finite
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
  rw [convergesNear_def] at hconv
  rcases hconv with ⟨R, hlt, hR⟩
  have hlt_nn : ∀ j, ζ j < R j := fun j ↦ by simpa [abs_of_nonneg (hζ j)] using hlt j
  have hR_pos : ∀ j, 0 < R j := fun j ↦ (hζ j).trans_lt (hlt_nn j)
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
  let ρ : ℝ := max (1 / 2 : ℝ) (Finset.univ.sup' hne fun j ↦ ζ j / R j)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρ_lt1 : ρ < 1 := max_lt (by norm_num)
    ((Finset.sup'_lt_iff hne).mpr fun j _ ↦ (div_lt_one (hR_pos j)).mpr (hlt_nn j))
  have hζ_le_ρR : ∀ j, ζ j ≤ ρ * R j := fun j ↦ by
    have h1 : ζ j / R j ≤ ρ :=
      (Finset.le_sup' (fun j ↦ ζ j / R j) (Finset.mem_univ j)).trans (le_max_right _ _)
    exact (div_le_iff₀ (hR_pos j)).mp h1
  let α : ℝ := -Real.log ρ
  have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg hρ_pos hρ_lt1)
  have hR_sum : Summable (fun m : Fin d →₀ ℕ ↦
      |MvPowerSeries.coeff m F| * ∏ j : Fin d, R j ^ (m j)) := by
    rw [onClosedPolydisc_def] at hR
    exact hR.congr fun m ↦ by simp [abs_of_pos (hR_pos _)]
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (mul_nonneg (abs_nonneg _)
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ j) _)) (by positivity)) (fun m ↦ ?_)
    (hR_sum.mul_right ((q.factorial : ℝ) / α ^ q))
  have hprod_le : (∏ j : Fin d, ζ j ^ (m j)) ≤
      (∏ j : Fin d, R j ^ (m j)) * ρ ^ (∑ j : Fin d, m j) := by
    calc (∏ j : Fin d, ζ j ^ (m j))
        ≤ ∏ j : Fin d, (ρ * R j) ^ (m j) := Finset.prod_le_prod₀
            (fun j _ ↦ pow_nonneg (hζ j) _) fun j _ ↦ pow_le_pow_left₀ (hζ j) (hζ_le_ρR j) _
      _ = (∏ j : Fin d, R j ^ (m j)) * ∏ j : Fin d, ρ ^ (m j) := by
            simp_rw [mul_pow, Finset.prod_mul_distrib]; ring
      _ = (∏ j : Fin d, R j ^ (m j)) * ρ ^ (∑ j : Fin d, m j) := by
            rw [Finset.prod_pow_eq_pow_sum]
  have hpow_le : (∑ j : Fin d, (m j : ℝ)) ^ q * ρ ^ (∑ j : Fin d, m j) ≤
      (q.factorial : ℝ) / α ^ q := by
    set S : ℝ := ∑ j : Fin d, (m j : ℝ)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hρ_exp : ρ ^ (∑ j : Fin d, m j) = Real.exp (-(α * S)) := by
      rw [← Real.exp_log hρ_pos, ← Real.exp_nat_mul]
      congr 1; simp [α, S, Nat.cast_sum]; ring
    have hexp_bound : (α * S) ^ q / (q.factorial : ℝ) ≤ Real.exp (α * S) :=
      Real.pow_div_factorial_le_exp (α * S) (mul_nonneg hα_pos.le hS_nn) q
    rw [hρ_exp, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div,
      le_div_iff₀ (pow_pos hα_pos q)]
    rw [div_le_iff₀ (by positivity)] at hexp_bound
    rw [mul_pow] at hexp_bound
    nlinarith [show (0 : ℝ) ≤ (q.factorial : ℝ) by positivity]
  calc |MvPowerSeries.coeff m F| * (∏ j : Fin d, ζ j ^ (m j)) * (∑ j : Fin d, (m j : ℝ)) ^ q
      ≤ |MvPowerSeries.coeff m F| * ((∏ j : Fin d, R j ^ (m j)) * ρ ^ (∑ j : Fin d, m j)) *
          (∑ j : Fin d, (m j : ℝ)) ^ q := by gcongr
    _ = (|MvPowerSeries.coeff m F| * ∏ j : Fin d, R j ^ (m j)) *
          ((∑ j : Fin d, (m j : ℝ)) ^ q * ρ ^ (∑ j : Fin d, m j)) := by ring
    _ ≤ (|MvPowerSeries.coeff m F| * ∏ j : Fin d, R j ^ (m j)) *
          ((q.factorial : ℝ) / α ^ q) := mul_le_mul_of_nonneg_left hpow_le
            (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hR_pos j).le _))

/-- Degree bound for `expMomentPoly`. -/
theorem expMomentPoly_mem_support_deg_le {d : ℕ} (F : MvPowerSeries (Fin d) ℝ)
    (x : Fin d → ℝ) (q : ℕ) :
    ∀ m ∈ (expMomentPoly F x q).support, ∑ j : Fin d, m j ≤ q :=
  hasTotalDegLe_expMomentPoly F x q

/-- Coefficient $\ell^1$-norm bound for `expMomentPoly` under `ConvergesNear`. -/
theorem expMomentPoly_polyL1Norm_le {d : ℕ} {F : MvPowerSeries (Fin d) ℝ}
    {ζ : Fin d → ℝ} (hζ : ∀ j, 0 ≤ ζ j) (hconv : F.ConvergesNear ζ) (q : ℕ) :
    polyL1Norm (expMomentPoly F ζ q) ≤
      (1 / (q.factorial : ℝ)) * ∑' m : Fin d →₀ ℕ,
        |MvPowerSeries.coeff m F| * (∏ j : Fin d, ζ j ^ (m j)) * (∑ j : Fin d, (m j : ℝ)) ^ q := by
  rw [expMomentPoly_def]
  refine (polyL1Norm_C_mul _ _).trans ?_
  rw [abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum : (∑ f : Fin q → Fin d, polyL1Norm
      (MvPolynomial.C (∑' m : Fin d →₀ ℕ, MvPowerSeries.coeff m F *
          (∏ j : Fin d, ζ j ^ (m j)) * ∏ i : Fin q, (m (f i) : ℝ)) *
        ∏ i : Fin q, MvPolynomial.X (f i))) ≤
      ∑ f : Fin q → Fin d, ∑' m : Fin d →₀ ℕ,
        |MvPowerSeries.coeff m F| * (∏ j : Fin d, ζ j ^ (m j)) * ∏ i : Fin q, (m (f i) : ℝ) := by
    refine Finset.sum_le_sum fun f _ ↦ ?_
    refine (polyL1Norm_C_mul _ _).trans ?_
    have hprod_one : polyL1Norm (∏ i : Fin q, (MvPolynomial.X (f i) : MvPolynomial (Fin d) ℝ)) ≤
        1 := by
      have hpr : ∀ s : Finset (Fin q),
          polyL1Norm (∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial (Fin d) ℝ)) ≤ 1 := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => rw [Finset.prod_empty, ← MvPolynomial.C_1, polyL1Norm_C, abs_one]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact (polyL1Norm_mul _ _).trans (by simpa [polyL1Norm_X] using ih)
      exact hpr Finset.univ
    have hnorm_sum : Summable (fun m : Fin d →₀ ℕ ↦
        |MvPowerSeries.coeff m F| * (∏ j : Fin d, ζ j ^ (m j)) *
          ∏ i : Fin q, (m (f i) : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (mul_nonneg (abs_nonneg _)
          (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ j) _))
          (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)) (fun m ↦ ?_)
        (summable_abs_coeff_mul_prod_mul_sum_pow hζ hconv q)
      have hp : (∏ i : Fin q, (m (f i) : ℝ)) ≤ (∑ j : Fin d, (m j : ℝ)) ^ q := by
        calc (∏ i : Fin q, (m (f i) : ℝ))
            ≤ ∏ _i : Fin q, (∑ j : Fin d, (m j : ℝ)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦
                Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ (f i))
          _ = (∑ j : Fin d, (m j : ℝ)) ^ q := by simp
      exact mul_le_mul_of_nonneg_left hp
        (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ j) _))
    have htsum_abs : |∑' m : Fin d →₀ ℕ, MvPowerSeries.coeff m F *
          (∏ j : Fin d, ζ j ^ (m j)) * ∏ i : Fin q, (m (f i) : ℝ)| ≤
        ∑' m : Fin d →₀ ℕ, |MvPowerSeries.coeff m F| * (∏ j : Fin d, ζ j ^ (m j)) *
          ∏ i : Fin q, (m (f i) : ℝ) := by
      have hterm_abs : ∀ m : Fin d →₀ ℕ,
          ‖MvPowerSeries.coeff m F * (∏ j : Fin d, ζ j ^ (m j)) *
              ∏ i : Fin q, (m (f i) : ℝ)‖ =
            |MvPowerSeries.coeff m F| * (∏ j : Fin d, ζ j ^ (m j)) *
              ∏ i : Fin q, (m (f i) : ℝ) := fun m ↦ by
        have h1 : |∏ j : Fin d, ζ j ^ (m j)| = ∏ j : Fin d, ζ j ^ (m j) :=
          abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ j) _)
        have h2 : |∏ i : Fin q, (m (f i) : ℝ)| = ∏ i : Fin q, (m (f i) : ℝ) :=
          abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, h1, h2]
      have hs_abs : Summable (fun m : Fin d →₀ ℕ ↦
          ‖MvPowerSeries.coeff m F * (∏ j : Fin d, ζ j ^ (m j)) *
            ∏ i : Fin q, (m (f i) : ℝ)‖) := by
        simpa only [hterm_abs] using hnorm_sum
      refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hs_abs).trans ?_
      exact hs_abs.tsum_le_tsum (fun m ↦ (hterm_abs m).le) hnorm_sum
    exact (mul_le_mul_of_nonneg_left hprod_one (abs_nonneg _)).trans
      ((mul_one _).le.trans htsum_abs)
  refine (polyL1Norm_sum _ _).trans (hsum.trans ?_)
  have hterm : ∀ f : Fin q → Fin d, Summable (fun m : Fin d →₀ ℕ ↦
      |MvPowerSeries.coeff m F| * (∏ j : Fin d, ζ j ^ (m j)) *
        ∏ i : Fin q, (m (f i) : ℝ)) := fun f ↦ by
    refine Summable.of_nonneg_of_le (fun m ↦
        mul_nonneg (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun j _ ↦
          pow_nonneg (hζ j) _)) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))
      (fun m ↦ ?_) (summable_abs_coeff_mul_prod_mul_sum_pow hζ hconv q)
    have hp : (∏ i : Fin q, (m (f i) : ℝ)) ≤ (∑ j : Fin d, (m j : ℝ)) ^ q := by
      calc (∏ i : Fin q, (m (f i) : ℝ))
          ≤ ∏ _i : Fin q, (∑ j : Fin d, (m j : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦
              Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ (f i))
        _ = (∑ j : Fin d, (m j : ℝ)) ^ q := by simp
    exact mul_le_mul_of_nonneg_left hp
      (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ j) _))
  rw [← Summable.tsum_finsetSum (fun f _ ↦ hterm f)]
  refine (summable_sum fun f _ ↦ hterm f).tsum_le_tsum (fun m ↦ ?_)
    (summable_abs_coeff_mul_prod_mul_sum_pow hζ hconv q)
  rw [← Finset.mul_sum, Fintype.sum_pow]

/-- Zeroth exponential moment polynomial equals the constant polynomial $F(x)$. -/
theorem expMomentPoly_zero {d : ℕ} (F : MvPowerSeries (Fin d) ℝ) (x : Fin d → ℝ) :
    expMomentPoly F x 0 = MvPolynomial.C (F.evalReal x) := by
  rw [expMomentPoly_def, Nat.factorial_zero, Nat.cast_one, div_one, MvPolynomial.C_1, one_mul]
  rw [Finset.sum_eq_single Fin.elim0]
  · simp [F.evalReal_def]
  · intro f _ hf; exact absurd (Subsingleton.elim f Fin.elim0) hf
  · intro h; exact absurd (Finset.mem_univ _) h

/-- First exponential moment polynomial equals $\sum_j x_j (\nabla_{\mathrm{real}} F)_j(x) X_j$. -/
theorem expMomentPoly_one {d : ℕ} (F : MvPowerSeries (Fin d) ℝ) (x : Fin d → ℝ) :
    expMomentPoly F x 1 =
      ∑ j : Fin d, MvPolynomial.C (x j * F.evalRealGrad x j) * MvPolynomial.X j := by
  rw [expMomentPoly_def, Nat.factorial_one, Nat.cast_one, div_one, MvPolynomial.C_1, one_mul]
  let e : (Fin 1 → Fin d) ≃ Fin d := ⟨fun f ↦ f 0, fun j _ ↦ j,
    fun f ↦ by ext i; rw [Fin.eq_zero i], fun _ ↦ rfl⟩
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he : e.symm j = fun _ ↦ j := rfl
  rw [he]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  congr 1; congr 1
  rw [evalRealGrad_def, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m j = 0
  · simp [hm]
  · have hprod : x j * ∏ l : Fin d, x l ^ (m l - (Finsupp.single j 1 : Fin d →₀ ℕ) l) =
        ∏ l : Fin d, x l ^ (m l) := by
      have hsplit1 : (∏ l : Fin d, x l ^ (m l - (Finsupp.single j 1 : Fin d →₀ ℕ) l)) =
          x j ^ (m j - 1) * ∏ l ∈ Finset.univ.erase j, x l ^ (m l) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun l hl ↦ ?_
          have hlj : l ≠ j := Finset.ne_of_mem_erase hl
          simp [hlj]
      have hsplit2 : (∏ l : Fin d, x l ^ (m l)) =
          x j ^ (m j) * ∏ l ∈ Finset.univ.erase j, x l ^ (m l) :=
        (Finset.mul_prod_erase Finset.univ (fun l ↦ x l ^ (m l)) (Finset.mem_univ j)).symm
      rw [hsplit1, hsplit2, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]
    calc MvPowerSeries.coeff m F * (∏ l : Fin d, x l ^ (m l)) * (m j : ℝ)
        = MvPowerSeries.coeff m F *
            (x j * ∏ l : Fin d, x l ^ (m l - (Finsupp.single j 1 : Fin d →₀ ℕ) l)) *
            (m j : ℝ) := by rw [hprod]
      _ = x j * (MvPowerSeries.coeff m F * (m j : ℝ) *
            ∏ l : Fin d, x l ^ (m l - (Finsupp.single j 1 : Fin d →₀ ℕ) l)) := by ring

/-- Zeroth Taylor coefficient of `subcriticalFactorSeries`. -/
theorem subcriticalFactorSeries_coeff_zero (x : ℝ) :
    PowerSeries.coeff 0 (subcriticalFactorSeries x) = (1 - x)⁻¹ := by
  rw [subcriticalFactorSeries_def, PowerSeries.coeff_inv, PowerSeries.constantCoeff_mk]
  simp

/-- First Taylor coefficient of `subcriticalFactorSeries`. -/
theorem subcriticalFactorSeries_coeff_one (x : ℝ) :
    PowerSeries.coeff 1 (subcriticalFactorSeries x) = x / (1 - x) ^ 2 := by
  have h0 : PowerSeries.coeff 0 (subcriticalFactorSeries x) = (1 - x)⁻¹ :=
    subcriticalFactorSeries_coeff_zero x
  rw [subcriticalFactorSeries_def] at h0 ⊢
  rw [PowerSeries.coeff_inv]
  have ha : (Finset.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} := by decide
  rw [ha]
  simp only [one_ne_zero, ↓reduceIte, PowerSeries.constantCoeff_mk,
    Finset.sum_insert (by decide : (0, 1) ∉ ({(1, 0)} : Finset (ℕ × ℕ))),
    Finset.sum_singleton, lt_self_iff_false, zero_lt_one, PowerSeries.coeff_mk,
    Nat.factorial_one, Nat.cast_one, div_one, zero_add]
  rw [h0, div_eq_mul_inv, ← inv_pow]
  ring

/-- Zeroth Taylor coefficient of `criticalFactorSeries`. -/
theorem criticalFactorSeries_coeff_zero :
    PowerSeries.coeff 0 criticalFactorSeries = 1 := by
  rw [criticalFactorSeries_def, PowerSeries.coeff_inv, PowerSeries.constantCoeff_mk]
  simp

/-- First Taylor coefficient of `criticalFactorSeries`. -/
theorem criticalFactorSeries_coeff_one :
    PowerSeries.coeff 1 criticalFactorSeries = -(1 / 2 : ℝ) := by
  have h0 : PowerSeries.coeff 0 criticalFactorSeries = 1 :=
    criticalFactorSeries_coeff_zero
  rw [criticalFactorSeries_def] at h0 ⊢
  rw [PowerSeries.coeff_inv]
  have ha : (Finset.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} := by decide
  rw [ha]
  simp only [one_ne_zero, ↓reduceIte, PowerSeries.constantCoeff_mk, zero_add,
    Nat.factorial_one, Nat.cast_one, div_one, inv_one,
    Finset.sum_insert (by decide : (0, 1) ∉ ({(1, 0)} : Finset (ℕ × ℕ))),
    Finset.sum_singleton, lt_self_iff_false, zero_lt_one, PowerSeries.coeff_mk]
  rw [h0]
  norm_num

/-- Zeroth coefficient of a finite product of power series. -/
theorem powerSeries_coeff_zero_prod {ι R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → PowerSeries R) :
    PowerSeries.coeff 0 (∏ i ∈ s, f i) = ∏ i ∈ s, PowerSeries.coeff 0 (f i) := by
  simp_rw [PowerSeries.coeff_zero_eq_constantCoeff, map_prod]

/-- First coefficient of a product of two power series. -/
theorem powerSeries_coeff_one_mul {R : Type*} [Semiring R] (P Q : PowerSeries R) :
    PowerSeries.coeff 1 (P * Q) =
      PowerSeries.coeff 0 P * PowerSeries.coeff 1 Q +
        PowerSeries.coeff 1 P * PowerSeries.coeff 0 Q := by
  have ha : (Finset.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} := by decide
  rw [PowerSeries.coeff_mul, ha,
    Finset.sum_insert (by decide : (0, 1) ∉ ({(1, 0)} : Finset (ℕ × ℕ))),
    Finset.sum_singleton]

private lemma powerSeries_coeff_zero_mul {R : Type*} [Semiring R] (P Q : PowerSeries R) :
    PowerSeries.coeff 0 (P * Q) = PowerSeries.coeff 0 P * PowerSeries.coeff 0 Q := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

/-- First coefficient of a finite product of power series. -/
theorem powerSeries_coeff_one_prod {ι R : Type*} [DecidableEq ι] [CommRing R] (s : Finset ι)
    (f : ι → PowerSeries R) :
    PowerSeries.coeff 1 (∏ i ∈ s, f i) =
      ∑ i ∈ s, (∏ l ∈ s.erase i, PowerSeries.coeff 0 (f l)) * PowerSeries.coeff 1 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, powerSeries_coeff_one_mul, ih, powerSeries_coeff_zero_prod,
      Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    have hrest : (∑ i ∈ s, PowerSeries.coeff 0 (f a) *
          ((∏ l ∈ s.erase i, PowerSeries.coeff 0 (f l)) * PowerSeries.coeff 1 (f i))) =
        ∑ i ∈ s, (∏ l ∈ (insert a s).erase i, PowerSeries.coeff 0 (f l)) *
          PowerSeries.coeff 1 (f i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hia : a ≠ i := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia,
        Finset.prod_insert (fun h ↦ ha (Finset.erase_subset _ _ h))]
      ring
    rw [hrest, add_comm]
    congr 1; ring

/-- Explicit formula for the zeroth Taylor polynomial `asymptTaylorPoly B A τ 0 dvec`. -/
theorem asymptTaylorPoly_zero {d : ℕ} (B A : MvPowerSeries (Fin d) ℝ)
    (τ : Fin d → ℝ) (dvec : Fin d → ℝ) :
    asymptTaylorPoly B A τ 0 dvec =
      MvPolynomial.C (A.evalReal (Real.expVec τ) /
        ∏ j ∈ MvPowerSeries.subcriticalSet τ, (1 - Real.expVec τ j)) := by
  rw [asymptTaylorPoly_def]
  dsimp only
  simp only [powerSeries_coeff_zero_mul, powerSeries_coeff_zero_prod, PowerSeries.coeff_mk,
    expMomentPoly_zero, subcriticalFactorSeries_coeff_zero, criticalFactorSeries_coeff_zero,
    pow_zero, mul_one, map_one, Finset.prod_const_one, zero_add, Finset.range_one,
    Finset.sum_singleton, PowerSeries.coeff_one, ↓reduceIte, Nat.factorial_zero, Nat.cast_one,
    div_one]
  simp only [← map_prod, ← map_mul, div_eq_mul_inv, Finset.prod_inv_distrib]

/-- Real evaluation of `expMomentPoly F ζ q` at $\bm{t} \in \mathbb{R}^d$. -/
theorem expMomentPoly_eval {d : ℕ} {F : MvPowerSeries (Fin d) ℝ}
    {ζ : Fin d → ℝ} (hζ : ∀ j, 0 ≤ ζ j) (hconv : F.ConvergesNear ζ)
    (q : ℕ) (t : Fin d → ℝ) :
    MvPolynomial.eval t (expMomentPoly F ζ q) =
      (1 / (q.factorial : ℝ)) * ∑' m : Fin d →₀ ℕ,
        MvPowerSeries.coeff m F * (∏ j : Fin d, ζ j ^ (m j)) *
          (∑ j : Fin d, (m j : ℝ) * t j) ^ q := by
  rw [expMomentPoly_def, map_mul, MvPolynomial.eval_C, map_sum]
  congr 1
  have hterm : ∀ f : Fin q → Fin d,
      Summable (fun m : Fin d →₀ ℕ ↦
        MvPowerSeries.coeff m F * (∏ j : Fin d, ζ j ^ (m j)) *
          ((∏ i : Fin q, (m (f i) : ℝ)) * ∏ i : Fin q, t (f i))) := fun f ↦ by
    have hdom := (summable_abs_coeff_mul_prod_mul_sum_pow hζ hconv q).mul_right
      (∏ i : Fin q, |t (f i)|)
    refine Summable.of_norm_bounded hdom fun m ↦ ?_
    have h1 : |∏ j : Fin d, ζ j ^ (m j)| = ∏ j : Fin d, ζ j ^ (m j) :=
      abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ j) _)
    have h2 : |∏ i : Fin q, (m (f i) : ℝ)| = ∏ i : Fin q, (m (f i) : ℝ) :=
      abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, h1, h2]
    have hprod_le : (∏ i : Fin q, (m (f i) : ℝ)) ≤ (∑ j : Fin d, (m j : ℝ)) ^ q := by
      calc (∏ i : Fin q, (m (f i) : ℝ))
          ≤ ∏ _i : Fin q, (∑ j : Fin d, (m j : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦
              Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ (f i))
        _ = (∑ j : Fin d, (m j : ℝ)) ^ q := by simp
    have htp : |∏ i : Fin q, t (f i)| = ∏ i : Fin q, |t (f i)| := by
      induction Finset.univ (α := Fin q) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.prod_insert ha, abs_mul, ih]
    rw [htp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le
      (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ j) _)))
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  have hsplit : ∑ f : Fin q → Fin d,
        MvPolynomial.eval t (MvPolynomial.C (∑' m : Fin d →₀ ℕ,
          MvPowerSeries.coeff m F * (∏ j : Fin d, ζ j ^ (m j)) * ∏ i : Fin q, (m (f i) : ℝ)) *
          ∏ i : Fin q, MvPolynomial.X (f i)) =
      ∑ f : Fin q → Fin d, ∑' m : Fin d →₀ ℕ,
        MvPowerSeries.coeff m F * (∏ j : Fin d, ζ j ^ (m j)) *
          ((∏ i : Fin q, (m (f i) : ℝ)) * ∏ i : Fin q, t (f i)) := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, ← tsum_mul_right]
    exact tsum_congr fun m ↦ by ring
  rw [hsplit, ← Summable.tsum_finsetSum (fun f _ ↦ hterm f)]
  refine tsum_congr fun m ↦ ?_
  rw [← Finset.mul_sum, Fintype.sum_pow]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ by rw [Finset.prod_mul_distrib]

/-- Vanishing of low-order coefficients of powers of a zero-constant-term power series. -/
theorem powerSeries_coeff_pow_eq_zero_of_lt {R : Type*} [Semiring R]
    {P : PowerSeries R} (h0 : PowerSeries.coeff 0 P = 0) :
    ∀ {a m : ℕ}, m < a → PowerSeries.coeff m (P ^ a) = 0 := by
  intro a
  induction a with
  | zero => intro m hm; omega
  | succ a ih =>
    intro m hm
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · simp [hp2, h0]
    · rw [ih (by omega), zero_mul]

end Papers.arxiv_2505_06028

end
