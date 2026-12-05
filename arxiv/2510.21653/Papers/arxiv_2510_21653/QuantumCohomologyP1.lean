module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Cheng, Reese Lance, Nikhil
   Nagabandi, Andrey Smirnov, "Quantum Difference Equations for Grassmannians", arXiv:2510.21653
   (v1), https://arxiv.org/abs/2510.21653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2510_21653.Combinatorics
public import Papers.arxiv_2510_21653.SymmetricPolynomials

/-!
# Quantum Cohomology Operator $M^C(z)$ and $\mathrm{QH}^*_T(\mathrm{Gr}(1, n))$ QDE Solution

Formalization of Sections 3.1 and 3.3 of Xingyu Cheng, Reese Lance, Nikhil Nagabandi, and Andrey
Smirnov, *Quantum Difference Equations for Grassmannians* (`arXiv:2510.21653v1`): the quantum
multiplication operator $M^C(z) = -c_1(\mathcal{O}(-1)) *$ via the cohomological Pieri rule
(`Proposition 3.1`) and the Gamma-function solution $\psi_\lambda^{1n}$ for
$\mathrm{QH}^*_T(\mathrm{Gr}(1, n))$ (`Proposition 3.3`). All results are
proved under standard Lean axioms.

## Main declarations

- **Operator $M^C(z)$ (`Proposition 3.1`)**: `mcBasisAction`, `mcOperator`,
  `mcLinearMap`, `diagOne`, `boxDiagOne`, `mcOperator_basisVec`, `mcOperator_p1_lt`,
  `mcOperator_p1_top`, `mcOperator_noneq`.
- **$\mathrm{QH}^*_T(\mathrm{Gr}(1, n))$ QDE (`Proposition 3.3`)**:
  `cohSolP1Coeff`, `cohSolP1Series`, `eulerTwistDeriv`,
  `eulerTwistDeriv_eq_smul_add_mul_derivative`, `mcOperatorP1Series`, `cohSolP1_solves_qde`.

## Source correspondence

- `maindraft.tex` Section 3.1 (`Proposition 3.1`, lines 424--429): `mcOperator`,
  `mcOperator_basisVec`, `mcOperator_p1_lt`, `mcOperator_p1_top`, `mcOperator_noneq`.
- `maindraft.tex` Section 3.3 (`Proposition 3.3`, lines 520--577):
  `cohSolP1Coeff`, `cohSolP1Series`, `eulerTwistDeriv`, `cohSolP1_solves_qde`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_21653

open Finset YoungDiagram

/-! ### Section 3.1: The quantum multiplication operator $M^C(z)$ -/

/-- Matrix column of `M^C(z) = -c_1(\mathcal{O}(-1)) *` acting on `σ_μ`
(`Proposition 3.1`). -/
def mcBasisAction {R : Type*} [CommRing R] (k n : ℕ) (hk : k ≤ n) (u : ℕ → R) (z : R)
    (μ : BoxDiagram k (n - k)) : BoxDiagram k (n - k) → R :=
  (∑ lam ∈ addBoxShapes k (n - k) μ, basisVec lam) +
    (∑ i : Fin k, u (subsetEmb hk μ i).val) • basisVec μ +
    z • ∑ ν ∈ rimRemoveShapes k (n - k) μ, basisVec ν

/-- The quantum multiplication operator `M^C(z) = -c_1(\mathcal{O}(-1)) *` acting `R`-linearly
on `BoxDiagram k (n - k) → R` (`Proposition 3.1`). -/
def mcOperator {R : Type*} [CommRing R] (k n : ℕ) (hk : k ≤ n) (u : ℕ → R) (z : R)
    (f : BoxDiagram k (n - k) → R) : BoxDiagram k (n - k) → R :=
  ∑ μ : BoxDiagram k (n - k), f μ • mcBasisAction k n hk u z μ

/-- `M^C(z)` packaged as an `R`-linear endomorphism of `BoxDiagram k (n - k) → R`. -/
def mcLinearMap {R : Type*} [CommRing R] (k n : ℕ) (hk : k ≤ n) (u : ℕ → R) (z : R) :
    (BoxDiagram k (n - k) → R) →ₗ[R] (BoxDiagram k (n - k) → R) where
  toFun := mcOperator k n hk u z
  map_add' f g := by simp [mcOperator, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp [mcOperator, mul_smul, Finset.smul_sum]

/-- **Cohomological Pieri rule (`Proposition 3.1`)**: action of `M^C(z)` on the
Schubert basis vector `σ_μ`. -/
theorem mcOperator_basisVec {R : Type*} [CommRing R] (k n : ℕ) (hk : k ≤ n) (u : ℕ → R) (z : R)
    (μ : BoxDiagram k (n - k)) :
    mcOperator k n hk u z (basisVec μ) =
      (∑ lam ∈ addBoxShapes k (n - k) μ, basisVec lam) +
        (∑ i : Fin k, u (subsetEmb hk μ i).val) • basisVec μ +
        z • ∑ ν ∈ rimRemoveShapes k (n - k) μ, basisVec ν := by
  classical
  rw [mcOperator, Finset.sum_eq_single μ]
  · simp [mcBasisAction]
  · intro μ' _ hne; simp [basisVec_of_ne hne]
  · intro hmem; exact absurd (Finset.mem_univ μ) hmem

/-- Nonequivariant specialization (`u = 0`) of `M^C(z)` on `σ_μ`. -/
theorem mcOperator_noneq {R : Type*} [CommRing R] (k n : ℕ) (hk : k ≤ n) (z : R)
    (μ : BoxDiagram k (n - k)) :
    mcOperator k n hk 0 z (basisVec μ) =
      (∑ lam ∈ addBoxShapes k (n - k) μ, basisVec lam) +
        z • ∑ ν ∈ rimRemoveShapes k (n - k) μ, basisVec ν := by
  rw [mcOperator_basisVec]; simp

/-- One-row Young diagram `(p)` of length `p`. -/
def diagOne (p : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun _ : Fin 1 ↦ p) antitone_const

@[simp] theorem rowLen_diagOne_zero (p : ℕ) : (diagOne p).rowLen 0 = p := by
  simpa [diagOne] using
    YoungDiagram.rowLen_ofRowLensFin (fun _ : Fin 1 ↦ p) antitone_const ⟨0, by omega⟩

@[simp] theorem rowLen_diagOne_of_pos (p : ℕ) {i : ℕ} (hi : 0 < i) : (diagOne p).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le (fun _ : Fin 1 ↦ p) antitone_const hi

@[simp] theorem card_diagOne (p : ℕ) : (diagOne p).card = p := by
  rw [diagOne, YoungDiagram.card_ofRowLensFin]; simp

theorem fitsInBox_diagOne_iff (m p : ℕ) : (diagOne p).FitsInBox 1 m ↔ p ≤ m := by
  rw [fitsInBox_iff]
  exact ⟨fun h ↦ by simpa [rowLen_diagOne_zero] using h.2,
    fun hp ↦ ⟨YoungDiagram.colLen_zero_ofRowLensFin_le _ _,
      by simpa [rowLen_diagOne_zero] using hp⟩⟩

/-- The 1-row box diagram `(p) ∈ BoxDiagram 1 (n - 1)` for `p ≤ n - 1`. -/
def boxDiagOne (n p : ℕ) (hp : p ≤ n - 1) : BoxDiagram 1 (n - 1) :=
  ⟨diagOne p, (fitsInBox_diagOne_iff (n - 1) p).mpr hp⟩

private theorem boxDiagram_one_eq_boxDiagOne {n : ℕ} (lam : BoxDiagram 1 (n - 1)) :
    lam = boxDiagOne n (lam.1.rowLen 0) (lam.rowLen_le 0) := by
  refine Subtype.ext (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [boxDiagOne]
  · rw [boxDiagOne, rowLen_diagOne_of_pos _ hi,
      YoungDiagram.rowLen_eq_zero_of_colLen_le (lam.colLen_zero_le.trans hi)]

/-- Specialization of `M^C(z)` to `Gr(1, n) = \mathbb{P}^{n-1}` for `p < n - 1`:
`M^C(z) \sigma_p = \sigma_{p+1} + u_p \sigma_p` (`Proposition 3.1`, Case 1). -/
theorem mcOperator_p1_lt {R : Type*} [CommRing R] {n p : ℕ} (hn : 1 ≤ n) (hp : p < n - 1)
    (u : ℕ → R) (z : R) :
    mcOperator 1 n hn u z (basisVec (boxDiagOne n p (Nat.le_of_lt hp))) =
      basisVec (boxDiagOne n (p + 1) hp) +
        u p • basisVec (boxDiagOne n p (Nat.le_of_lt hp)) := by
  have hadd : addBoxShapes 1 (n - 1) (boxDiagOne n p (Nat.le_of_lt hp)) =
      {boxDiagOne n (p + 1) hp} := by
    ext lam; simp only [mem_addBoxShapes_iff, Finset.mem_singleton]
    refine ⟨fun ⟨_, hcard⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hc := YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le
      simp only [Finset.sum_range_one] at hc; rw [boxDiagOne, card_diagOne] at hcard
      rw [boxDiagram_one_eq_boxDiagOne lam]; simp [show lam.1.rowLen 0 = p + 1 by omega]
    · subst h; refine ⟨YoungDiagram.le_of_forall_rowLen_le fun i ↦ ?_, by simp [boxDiagOne]⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [boxDiagOne]
      · simp [boxDiagOne, hi]
  have hrim : rimRemoveShapes 1 (n - 1) (boxDiagOne n p (Nat.le_of_lt hp)) = ∅ := by
    ext ν; simp only [mem_rimRemoveShapes_iff, Finset.notMem_empty, iff_false, not_and]
    intro hcard _; rw [boxDiagOne, card_diagOne] at hcard; omega
  rw [mcOperator_basisVec, hadd, hrim]; simp [boxDiagOne]

/-- Specialization of `M^C(z)` to `Gr(1, n) = \mathbb{P}^{n-1}` at the top class `p = n - 1`:
`M^C(z) \sigma_{n-1} = u_{n-1} \sigma_{n-1} + z \sigma_0` (`Proposition 3.1`,
Case 2). -/
theorem mcOperator_p1_top {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (u : ℕ → R) (z : R) :
    mcOperator 1 n hn u z (basisVec (boxDiagOne n (n - 1) le_rfl)) =
      u (n - 1) • basisVec (boxDiagOne n (n - 1) le_rfl) +
        z • basisVec (boxDiagOne n 0 (Nat.zero_le _)) := by
  have hadd : addBoxShapes 1 (n - 1) (boxDiagOne n (n - 1) le_rfl) = ∅ := by
    ext lam; simp only [mem_addBoxShapes_iff, Finset.notMem_empty, iff_false, not_and]
    intro _ hcard
    have hc := YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le
    have hle := lam.rowLen_le 0; simp only [Finset.sum_range_one] at hc
    rw [boxDiagOne, card_diagOne] at hcard; omega
  have hrim : rimRemoveShapes 1 (n - 1) (boxDiagOne n (n - 1) le_rfl) =
      {boxDiagOne n 0 (Nat.zero_le _)} := by
    ext ν; simp only [mem_rimRemoveShapes_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hcard, _⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hc := YoungDiagram.card_eq_sum_range_rowLen ν.1 ν.colLen_zero_le
      simp only [Finset.sum_range_one] at hc; rw [boxDiagOne, card_diagOne] at hcard
      rw [boxDiagram_one_eq_boxDiagOne ν]; simp [show ν.1.rowLen 0 = 0 by omega]
    · subst h; refine ⟨by simp [boxDiagOne]; omega, fun i hi ↦ ?_⟩
      interval_cases i; simp [boxDiagOne]
  rw [mcOperator_basisVec, hadd, hrim]; simp [boxDiagOne]

/-! ### Section 3.3: $\mathrm{QH}^*_T(\mathrm{Gr}(1, n))$ QDE solution -/

/-- Degree-`d` power-series coefficient of the `\mathbb{P}^{n-1}` QDE solution `\psi_{(p)}^{1n}`
(excluding the `z^{x/\epsilon}` factor) (`Proposition 3.3`). -/
noncomputable def cohSolP1Coeff (n : ℕ) (x ε : ℂ) (u : ℕ → ℂ) (p d : ℕ) : ℂ :=
  evalFactSchur 1 (diagOne p) (fun _ ↦ x + (d : ℂ) * ε) u /
    ((∏ l ∈ Finset.range n, Complex.Gamma (x / ε + (d : ℂ) - u l / ε + 1)) * ε ^ (n * d))

theorem cohSolP1Coeff_def (n : ℕ) (x ε : ℂ) (u : ℕ → ℂ) (p d : ℕ) :
    cohSolP1Coeff n x ε u p d =
      evalFactSchur 1 (diagOne p) (fun _ ↦ x + (d : ℂ) * ε) u /
        ((∏ l ∈ Finset.range n, Complex.Gamma (x / ε + (d : ℂ) - u l / ε + 1)) * ε ^ (n * d)) := by
  rfl

/-- Formal power series part of `\psi_{(p)}^{1n}(x, u, z)`
(`Proposition 3.3`). -/
noncomputable def cohSolP1Series (n : ℕ) (x ε : ℂ) (u : ℕ → ℂ) (p : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun d ↦ cohSolP1Coeff n x ε u p d

@[simp] theorem coeff_cohSolP1Series (n : ℕ) (x ε : ℂ) (u : ℕ → ℂ) (p d : ℕ) :
    PowerSeries.coeff d (cohSolP1Series n x ε u p) = cohSolP1Coeff n x ε u p d :=
  PowerSeries.coeff_mk d _

/-- Twisted logarithmic Euler derivative sending `\sum_d a_d z^d \mapsto \sum_d (x + d\epsilon)
a_d z^d`, representing `\epsilon z \partial_z (z^{x/\epsilon} F(z)) = z^{x/\epsilon}
\mathrm{eulerTwistDeriv}_{x,\epsilon}(F)(z)`. -/
noncomputable def eulerTwistDeriv {R : Type*} [CommRing R] (x ε : R) (F : PowerSeries R) :
    PowerSeries R :=
  PowerSeries.mk fun d ↦ (x + (d : R) * ε) * PowerSeries.coeff d F

@[simp] theorem coeff_eulerTwistDeriv {R : Type*} [CommRing R] (x ε : R) (F : PowerSeries R)
    (d : ℕ) :
    PowerSeries.coeff d (eulerTwistDeriv x ε F) = (x + (d : R) * ε) * PowerSeries.coeff d F :=
  PowerSeries.coeff_mk d _

/-- Algebraic identity `\mathrm{eulerTwistDeriv}_{x,\epsilon}(F) = x \cdot F + \epsilon \cdot
X F'(X)`. -/
theorem eulerTwistDeriv_eq_smul_add_mul_derivative {R : Type*} [CommRing R] (x ε : R)
    (F : PowerSeries R) :
    eulerTwistDeriv x ε F = x • F + ε • (PowerSeries.X * PowerSeries.derivative F) := by
  ext d; cases d with
  | zero => simp
  | succ d =>
    simp only [coeff_eulerTwistDeriv, map_add, PowerSeries.coeff_smul, smul_eq_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_add, Nat.cast_one]
    ring

/-- Action of `M^C(z)` on a sequence of formal power series `\psi : \mathbb{N} \to
\mathbb{C}\llbracket z \rrbracket` for `\mathrm{QH}^*_T(\mathrm{Gr}(1, n))`
(`Proposition 3.3`). -/
noncomputable def mcOperatorP1Series (n : ℕ) (u : ℕ → ℂ) (ψ : ℕ → PowerSeries ℂ) (p : ℕ) :
    PowerSeries ℂ :=
  if p < n - 1 then ψ (p + 1) + u p • ψ p
  else if p = n - 1 then u (n - 1) • ψ (n - 1) + PowerSeries.X * ψ 0
  else 0

theorem mcOperatorP1Series_def (n : ℕ) (u : ℕ → ℂ) (ψ : ℕ → PowerSeries ℂ) (p : ℕ) :
    mcOperatorP1Series n u ψ p =
      if p < n - 1 then ψ (p + 1) + u p • ψ p
      else if p = n - 1 then u (n - 1) • ψ (n - 1) + PowerSeries.X * ψ 0
      else 0 := by
  rfl

private theorem evalFactSchur_diagOne (p : ℕ) (y : ℂ) (u : ℕ → ℂ) :
    evalFactSchur 1 (diagOne p) (fun _ ↦ y) u = cohFallingFact y u p := by
  rw [evalFactSchur_one, rowLen_diagOne_zero]

private lemma cohFallingFact_eq_prod (x : ℂ) (u : ℕ → ℂ) (b : ℕ) :
    cohFallingFact x u b = ∏ m ∈ Finset.range b, (x - u m) := by
  induction b with
  | zero => simp
  | succ b ih => rw [cohFallingFact_succ, Finset.prod_range_succ, ih]

/-- **Proposition 3.3**: for `p < n` and any torus fixed point
`x = u_i` (`i < n`), `\psi_{(p)}^{1n}` solves the `\mathrm{QH}^*_T(\mathrm{Gr}(1, n))` QDE. -/
theorem cohSolP1_solves_qde {n p i : ℕ} (hp : p < n) (hi : i < n) {ε : ℂ} (hε : ε ≠ 0)
    (u : ℕ → ℂ)
    (hreg : ∀ d : ℕ, 1 ≤ d → ∀ l ∈ Finset.range n, u i / ε + (d : ℂ) - u l / ε ≠ 0) :
    eulerTwistDeriv (u i) ε (cohSolP1Series n (u i) ε u p) =
      mcOperatorP1Series n u (cohSolP1Series n (u i) ε u) p := by
  rcases (by omega : p < n - 1 ∨ p = n - 1) with hlt | rfl
  · rw [mcOperatorP1Series, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    ext d
    simp only [coeff_eulerTwistDeriv, coeff_cohSolP1Series, map_add, PowerSeries.coeff_smul,
      smul_eq_mul, cohSolP1Coeff, evalFactSchur_diagOne, cohFallingFact_succ, mul_div_assoc',
      ← add_div]
    congr 1; ring
  · have hn1 : 1 ≤ n := by omega
    rw [mcOperatorP1Series, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.lt_irrefl _)),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    ext d; cases d with
    | zero =>
      simp only [coeff_eulerTwistDeriv, coeff_cohSolP1Series, map_add, PowerSeries.coeff_smul,
        smul_eq_mul, PowerSeries.coeff_zero_X_mul, add_zero, cohSolP1Coeff, evalFactSchur_diagOne,
        Nat.cast_zero, zero_mul, mul_div_assoc']
      congr 1
      have hprod0 : (∏ m ∈ Finset.range n, (u i - u m)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hi) (sub_self (u i))
      have hsplit : (∏ m ∈ Finset.range n, (u i - u m)) =
          cohFallingFact (u i) u (n - 1) * (u i - u (n - 1)) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, ← cohFallingFact_eq_prod,
          cohFallingFact_succ]
      rw [hsplit] at hprod0; linear_combination hprod0
    | succ d =>
      simp only [coeff_eulerTwistDeriv, coeff_cohSolP1Series, map_add, PowerSeries.coeff_smul,
        smul_eq_mul, PowerSeries.coeff_succ_X_mul, cohSolP1Coeff, evalFactSchur_diagOne,
        cohFallingFact_zero, mul_div_assoc']
      set D := (∏ l ∈ Finset.range n,
        Complex.Gamma (u i / ε + ((d + 1 : ℕ) : ℂ) - u l / ε + 1)) * ε ^ (n * (d + 1))
      have hdiff : ((u i + ((d + 1 : ℕ) : ℂ) * ε) *
            cohFallingFact (u i + ((d + 1 : ℕ) : ℂ) * ε) u (n - 1)) / D -
          (u (n - 1) * cohFallingFact (u i + ((d + 1 : ℕ) : ℂ) * ε) u (n - 1)) / D =
          (∏ l ∈ Finset.range n, (u i + ((d + 1 : ℕ) : ℂ) * ε - u l)) / D := by
        rw [← sub_div]; congr 1
        conv_rhs =>
          rw [show n = (n - 1) + 1 by omega, ← cohFallingFact_eq_prod, cohFallingFact_succ]
        ring
      rw [eq_add_of_sub_eq' hdiff]; congr 1
      have hnum : (∏ l ∈ Finset.range n, (u i + ((d + 1 : ℕ) : ℂ) * ε - u l)) =
          ε ^ n * ∏ l ∈ Finset.range n, (u i / ε + ((d + 1 : ℕ) : ℂ) - u l / ε) := by
        calc (∏ l ∈ Finset.range n, (u i + ((d + 1 : ℕ) : ℂ) * ε - u l))
            = ∏ l ∈ Finset.range n, (ε * (u i / ε + ((d + 1 : ℕ) : ℂ) - u l / ε)) :=
                Finset.prod_congr rfl fun l _ ↦ by field_simp [hε]
          _ = (∏ _l ∈ Finset.range n, ε) *
                ∏ l ∈ Finset.range n, (u i / ε + ((d + 1 : ℕ) : ℂ) - u l / ε) :=
                Finset.prod_mul_distrib
          _ = ε ^ n * ∏ l ∈ Finset.range n, (u i / ε + ((d + 1 : ℕ) : ℂ) - u l / ε) := by
                simp
      have hgamma : (∏ l ∈ Finset.range n,
            Complex.Gamma (u i / ε + ((d + 1 : ℕ) : ℂ) - u l / ε + 1)) =
          (∏ l ∈ Finset.range n, (u i / ε + ((d + 1 : ℕ) : ℂ) - u l / ε)) *
            ∏ l ∈ Finset.range n, Complex.Gamma (u i / ε + (d : ℂ) - u l / ε + 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        rw [Complex.Gamma_add_one _ (hreg (d + 1) (by omega) l hl)]; congr 2; push_cast; ring
      have hnonz : (∏ l ∈ Finset.range n, (u i / ε + ((d + 1 : ℕ) : ℂ) - u l / ε)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l hl ↦ hreg (d + 1) (by omega) l hl
      dsimp only [D]
      rw [hnum, hgamma, show n * (d + 1) = n + n * d by ring, pow_add,
        mul_comm (ε ^ n), mul_assoc (∏ l ∈ Finset.range n, _),
        mul_left_comm (∏ l ∈ Finset.range n, Complex.Gamma _),
        mul_div_mul_left _ _ hnonz,
        div_mul_eq_div_div, div_self (pow_ne_zero n hε)]

end Papers.arxiv_2510_21653
