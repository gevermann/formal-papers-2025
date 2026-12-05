module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Evgeniy V. Chizhonkov, "A
   sufficient condition for the existence of smooth solutions of the relativistic cold plasma
   equations on any given time interval", arXiv:2510.16613 (v1),
   https://arxiv.org/abs/2510.16613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16613.Defs
public import Papers.arxiv_2510_16613.Characteristics
public import PaperLib.Analysis.ODE.MatrixRiccati
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Source Discrepancy Counterexamples and Sharp Repairs (`arXiv:2510.16613v1`)

Formal counterexamples and sharp repairs for the three mathematical discrepancies verified in
Rozanova & Chizhonkov (2025), *A sufficient condition for the existence of smooth solutions of the
relativistic cold plasma equations on any given time interval* (`arXiv:2510.16613v1`):

1. **Discrepancy 1 (Theorem 2 `\label{T2}`, L296–314)**: Matrix-dimension swap `(n × m)` vs
   `(m × n)` in the rectangular matrix Riccati equation and Radon's lemma, together with a `2 × 1`
   witness (`theorem2_two_by_one_witness`) and the repaired `(m × n)` formulation
   (`theorem2_radon_repaired`).
2. **Discrepancy 2 (Eq `\eqref{M}`, L322–340)**: Block entries with `M₂₁ = (1, 0)ᵀ` that fail
   to reproduce `\eqref{char1d}` at `(p, e) = (0, 0)` for any choices of the remaining entries,
   together with the exact repaired vector Riccati matrix (`isVectorRiccatiSolOn_repaired_iff`).
3. **Discrepancy 3 (L230)**: The `n = ⌊T / π⌋` floor formula gives `n = 0` for `0 < T < π` (such as
   `T = 1`), yet smooth initial data `erratumFloorP₀ ρ = -5 arctan ρ`, `erratumFloorE₀ ρ = 2`
   satisfy the `n = 0` condition uniformly (`≥ 2 > 0`) while breaking down (`charQ ... (1/2) 0 < 0`)
   before `θ = 1`.
-/

namespace Papers.arxiv_2510_16613

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Matrix Topology

/-! ### Erratum 1: Theorem 2 (`\label{T2}`) Matrix-Dimension Swap -/

/-- **Erratum 1 (dimension mismatch witness at `n = 1, m = 2`)**: in Theorem 2 (`\label{T2}`) of
`arXiv:2510.16613v1`, the Riccati solution `W` is misstated as `n × m` instead of `m × n`. At
`n = 1` and `m = 2`, `M₂₂ : Matrix (Fin 2) (Fin 2) ℝ` cannot left-multiply a `1 × 2` matrix
(`Fin 2 ≠ Fin 1`, `IsEmpty (Fin 2 ≃ Fin 1)`), and for a block linear solution
`Y = Matrix.fromRows Q P : Matrix (Fin 1 ⊕ Fin 2) (Fin 1) ℝ` with `Q : Matrix (Fin 1) (Fin 1) ℝ`,
the lower block `P = Y.toRows₂` and quotient `P * Q⁻¹` have type `Matrix (Fin 2) (Fin 1) ℝ`
(`m × n`, not `n × m`). -/
theorem theorem2_dim_mismatch :
    (Fin 2 : Type) ≠ (Fin 1 : Type) ∧ IsEmpty (Fin 2 ≃ Fin 1) ∧
      ∀ (Y : Matrix (Fin 1 ⊕ Fin 2) (Fin 1) ℝ) (M₂₂ : Matrix (Fin 2) (Fin 2) ℝ),
        let Q : Matrix (Fin 1) (Fin 1) ℝ := Y.toRows₁
        let P : Matrix (Fin 2) (Fin 1) ℝ := Y.toRows₂
        (M₂₂ * (P * Q⁻¹) : Matrix (Fin 2) (Fin 1) ℝ) = M₂₂ * P * Q⁻¹ := by
  have hempty : IsEmpty (Fin 2 ≃ Fin 1) := ⟨fun e ↦ by
    have hc := Fintype.card_congr e
    simp at hc⟩
  refine ⟨fun h ↦ hempty.false (Equiv.cast h), hempty, fun Y M₂₂ ↦ ?_⟩
  simp [Matrix.mul_assoc]

/-- Positive `2 × 1` (`m × n`) matrix Riccati witness confirming well-typedness of `(m × n)`
solutions at `n = 1, m = 2` via `ODE.radonVecTwoW`. -/
private lemma theorem2_two_by_one_witness :
    ODE.IsMatrixRiccatiSolOn
      (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ Matrix.replicateRow (Fin 1) ODE.radonVecTwoM12)
      (fun _ ↦ Matrix.replicateCol (Fin 1) ODE.radonVecTwoM21)
      (fun _ ↦ ODE.radonVecTwoM22)
      (fun t ↦ Matrix.replicateCol (Fin 1) (ODE.radonVecTwoW t))
      (Icc 0 (Real.pi / 4)) :=
  ODE.isVectorRiccatiSolOn_iff_matrixRiccatiSolOn.mp
    ODE.radonVecTwo_isVectorRiccatiSolOn.2.2.2.2.2.1

/-- **Repaired Theorem 2 (`\label{T2}`)**: for `Y(t) = Matrix.fromRows (Q t) (P t)` of size
`(n + m) × n` solving `Y'(t) = Matrix.fromBlocks (M₁₁ t) (M₁₂ t) (M₂₁ t) (M₂₂ t) * Y(t)` on `S`
with `Q t₀ = 1`, `P t₀ = W₀ : Matrix m n ℝ`, and `(Q t).det ≠ 0` on `S`, the matrix quotient
`W(t) = P(t) * (Q t)⁻¹ : Matrix m n ℝ` solves the `(m × n)` rectangular matrix Riccati ODE on `S`
and satisfies `W(t₀) = W₀`. -/
theorem theorem2_radon_repaired {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ}
    {S : Set ℝ} {t₀ : ℝ} {W₀ : Matrix m n ℝ}
    (hY : ∀ t ∈ S, HasDerivWithinAt (fun s ↦ Matrix.fromRows (Q s) (P s))
      (Matrix.fromBlocks (M₁₁ t) (M₁₂ t) (M₂₁ t) (M₂₂ t) * Matrix.fromRows (Q t) (P t)) S t)
    (hdet : ∀ t ∈ S, (Q t).det ≠ 0) (hQ₀ : Q t₀ = 1) (hP₀ : P t₀ = W₀) :
    ODE.IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ (fun t ↦ P t * (Q t)⁻¹) S ∧
      P t₀ * (Q t₀)⁻¹ = W₀ :=
  ODE.isMatrixRiccatiSolOn_mul_inv_and_eq_of_isRadonLinearSolOn
    (ODE.isRadonLinearSolOn_iff_fromRows.mpr hY) hdet hQ₀ hP₀

/-! ### Erratum 2: Garbled Block Entries in Eq `\eqref{M}` -/

/-- **Erratum 2 (Eq `\eqref{M}` garbled-block counterexample)**: for any choices of the remaining
scalar, row, and `2 × 2` blocks (`m₁₁, m₁₂, m₂₂`, covering any values of `F, G, d` in
`arXiv:2510.16613v1` Eq `\eqref{M}`), setting `m₂₁ = ![1, 0]` forces `dp/dθ = 1 ≠ 0` at
`(p, e) = (0, 0)`, whereas `\eqref{char1d}` has `dp/dθ = 0`; in particular, `(0, 0)` solves
`IsGradCharSolOn` on `Set.univ` for any trajectory `P` while failing `ODE.IsVectorRiccatiSolOn`.
-/
theorem eqM_garbled_rhs_mismatch (P : ℝ → ℝ) (m₁₁ : ℝ → ℝ) (m₁₂ : ℝ → Fin 2 → ℝ)
    (m₂₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ t : ℝ,
      ((![(1 : ℝ), 0] + m₂₂ t *ᵥ ![0, 0] - m₁₁ t • ![0, 0] -
        (m₁₂ t ⬝ᵥ ![0, 0]) • ![0, 0] : Fin 2 → ℝ) 0 = 1) ∧
      (-(0 : ℝ) - plasmaK (P t) * (0 : ℝ) ^ 2 = 0)) ∧
    IsGradCharSolOn univ P (fun _ ↦ 0) (fun _ ↦ 0) ∧
    ¬ ODE.IsVectorRiccatiSolOn m₁₁ m₁₂ (fun _ ↦ ![1, 0]) m₂₂ (fun _ ↦ ![0, 0]) univ := by
  have hzero : (![(0 : ℝ), 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
  refine ⟨fun t ↦ ⟨by rw [hzero]; simp, by simp⟩,
    isGradCharSolOn_iff.mpr fun θ _ ↦ ?_, fun hvec ↦ ?_⟩
  · constructor <;> simpa using hasDerivWithinAt_const θ univ (0 : ℝ)
  · have hd := (ODE.isVectorRiccatiSolOn_fin_two_iff.mp hvec 0 (mem_univ 0)).1
    have heq := (hasDerivWithinAt_univ.mp hd).unique (hasDerivAt_const 0 (0 : ℝ))
    simp at heq

/-- **Repaired Eq `\eqref{M}`**: the vector Riccati system with `m₁₁ = 0`,
`m₁₂(t) = ![K(P(t)), 0]`, `m₂₁ = 0`, `m₂₂(t) = !![0, -1; K(P(t)), 0]` for `w = ![p, e]` is
equivalent to `\eqref{char1d}` (`IsGradCharSolOn S P p e`). -/
theorem isVectorRiccatiSolOn_repaired_iff (S : Set ℝ) (P p e : ℝ → ℝ) :
    ODE.IsVectorRiccatiSolOn 0 (fun t ↦ ![plasmaK (P t), 0]) 0
      (fun t ↦ !![0, -1; plasmaK (P t), 0]) (fun t ↦ ![p t, e t]) S ↔
      IsGradCharSolOn S P p e := by
  rw [ODE.isVectorRiccatiSolOn_fin_two_iff, isGradCharSolOn_iff]
  refine ⟨fun h θ hθ ↦ ?_, fun h θ hθ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := h θ hθ
    exact ⟨h1.congr_deriv (by simp; ring), h2.congr_deriv (by simp; ring)⟩
  · obtain ⟨h1, h2⟩ := h θ hθ
    exact ⟨h1.congr_deriv (by simp; ring), h2.congr_deriv (by simp; ring)⟩

/-! ### Erratum 3: Breakdown for `0 < T < π` under the `n = ⌊T / π⌋` Floor Rule -/

/-- Counterexample initial momentum `P₀(ρ) = -5 arctan ρ` for Erratum 3 (L230 floor bug). -/
def erratumFloorP₀ (ρ : ℝ) : ℝ := -5 * Real.arctan ρ

@[simp]
theorem erratumFloorP₀_apply (ρ : ℝ) : erratumFloorP₀ ρ = -5 * Real.arctan ρ := by rfl

/-- Counterexample initial electric field `E₀(ρ) = 2` for Erratum 3 (L230 floor bug). -/
def erratumFloorE₀ (_ : ℝ) : ℝ := 2

@[simp]
theorem erratumFloorE₀_apply (ρ : ℝ) : erratumFloorE₀ ρ = 2 := by rfl

/-- Smoothness (`C^∞`) of the counterexample initial momentum `erratumFloorP₀`. -/
theorem contDiff_erratumFloorP₀ : ContDiff ℝ ∞ erratumFloorP₀ := by
  have heq : erratumFloorP₀ = fun ρ ↦ -5 * Real.arctan ρ := by
    ext ρ; rw [erratumFloorP₀_apply]
  rw [heq]
  exact contDiff_const.mul Real.contDiff_arctan

/-- Smoothness (`C^∞`) of the counterexample initial electric field `erratumFloorE₀`. -/
theorem contDiff_erratumFloorE₀ : ContDiff ℝ ∞ erratumFloorE₀ := by
  have heq : erratumFloorE₀ = fun _ ↦ (2 : ℝ) := by
    ext ρ; rw [erratumFloorE₀_apply]
  rw [heq]
  exact contDiff_const

private lemma hasDerivAt_erratumFloorP₀ (ρ : ℝ) :
    HasDerivAt erratumFloorP₀ (-5 / (1 + ρ ^ 2)) ρ := by
  have heq : erratumFloorP₀ = fun x ↦ -5 * Real.arctan x := by
    ext x; rw [erratumFloorP₀_apply]
  rw [heq]
  have hd := (Real.hasDerivAt_arctan ρ).const_mul (-5 : ℝ)
  convert hd using 1
  ring

/-- Non-constancy of the characteristic energy `plasmaC` on `(erratumFloorP₀, erratumFloorE₀)`. -/
theorem plasmaC_erratumFloor_zero_ne_one :
    plasmaC erratumFloorP₀ erratumFloorE₀ 0 ≠ plasmaC erratumFloorP₀ erratumFloorE₀ 1 := by
  rw [plasmaC_apply, plasmaC_apply, erratumFloorP₀_apply, erratumFloorP₀_apply,
    erratumFloorE₀_apply, erratumFloorE₀_apply, Real.arctan_zero]
  have h1 : (0 : ℝ) < Real.arctan 1 := by
    simpa [Real.arctan_zero] using Real.arctan_strictMono one_pos
  have hsq : 1 < Real.sqrt (1 + (-5 * Real.arctan 1) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [sq_pos_of_pos h1]
  have h0 : Real.sqrt (1 + (-5 * (0 : ℝ)) ^ 2) = 1 := by norm_num
  rw [h0]
  linarith

/-- At `T = 1` (`0 < T < π`), the paper's floor rule `n = ⌊T / π⌋` evaluates to `0`. -/
theorem erratumFloor_n_eq_zero : ⌊(1 : ℝ) / Real.pi⌋ = 0 := by
  rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
  refine ⟨div_nonneg zero_le_one Real.pi_pos.le, ?_⟩
  rw [div_lt_one Real.pi_pos]
  linarith [Real.two_le_pi]

/-- Uniform lower bound `≥ 2 > 0` for the `n = 0` (`K_-⁻¹ (1 - e₀)² - e₀² / K_- - p₀²`)
sufficient-condition expression on `erratumFloorP₀, erratumFloorE₀`. -/
theorem erratumFloor_cond_ge_two (ρ : ℝ) :
    plasmaKMin erratumFloorP₀ erratumFloorE₀ ρ ^ (-1 : ℤ) * (1 - deriv erratumFloorE₀ ρ) ^ 2 -
      (deriv erratumFloorE₀ ρ) ^ 2 / plasmaKMin erratumFloorP₀ erratumFloorE₀ ρ -
      (deriv erratumFloorP₀ ρ) ^ 2 ≥ 2 := by
  have hde : deriv erratumFloorE₀ ρ = 0 := by
    have heq : erratumFloorE₀ = fun _ ↦ (2 : ℝ) := by ext x; rw [erratumFloorE₀_apply]
    rw [heq, deriv_const]
  have hdp : deriv erratumFloorP₀ ρ = -5 / (1 + ρ ^ 2) := (hasDerivAt_erratumFloorP₀ ρ).deriv
  have hC6 : 6 ≤ plasmaC erratumFloorP₀ erratumFloorE₀ ρ := by
    rw [plasmaC_apply, erratumFloorE₀_apply]
    have h1 : 1 ≤ Real.sqrt (1 + erratumFloorP₀ ρ ^ 2) := by
      simpa [relGamma_apply] using one_le_relGamma (erratumFloorP₀ ρ)
    linarith
  have hCpos : 0 < plasmaC erratumFloorP₀ erratumFloorE₀ ρ := by linarith
  have hKinv : 27 ≤ plasmaKMin erratumFloorP₀ erratumFloorE₀ ρ ^ (-1 : ℤ) := by
    rw [zpow_neg_one, plasmaKMin_apply, inv_div]
    have hpow : (6 : ℝ) ^ 3 ≤ plasmaC erratumFloorP₀ erratumFloorE₀ ρ ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hC6 3
    linarith
  have hdp_sq : (deriv erratumFloorP₀ ρ) ^ 2 ≤ 25 := by
    rw [hdp, div_pow]
    have hden : 1 ≤ (1 + ρ ^ 2) ^ 2 := by nlinarith [sq_nonneg ρ]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [hde, sub_zero, one_pow, mul_one, zero_pow two_ne_zero, zero_div, sub_zero]
  linarith

/-- Despite `erratumFloor_cond_ge_two` holding uniformly for all `ρ : ℝ` with `n = ⌊1 / π⌋ = 0`,
the characteristic Jacobian `q(θ, 0)` becomes negative before `θ = 1` (already at `θ = 1 / 2`). -/
theorem charQ_erratumFloor_half_neg :
    charQ erratumFloorP₀ erratumFloorE₀ (1 / 2) 0 < 0 := by
  let P₀ := erratumFloorP₀
  let E₀ := erratumFloorE₀
  have hP₀ : ContDiff ℝ 1 P₀ := contDiff_erratumFloorP₀.of_le (by simp)
  have hE₀ : ContDiff ℝ 1 E₀ := contDiff_erratumFloorE₀.of_le (by simp)
  let P : ℝ → ℝ := fun θ ↦ charP P₀ E₀ θ 0
  let E : ℝ → ℝ := fun θ ↦ charE P₀ E₀ θ 0
  let pBar : ℝ → ℝ := fun θ ↦ charPBar P₀ E₀ θ 0
  let eBar : ℝ → ℝ := fun θ ↦ charEBar P₀ E₀ θ 0
  let q : ℝ → ℝ := fun θ ↦ charQ P₀ E₀ θ 0
  have hP0 : P 0 = 0 := by simp [P, P₀, erratumFloorP₀_apply]
  have hC0 : plasmaC P₀ E₀ 0 = 6 := by
    simp [P₀, E₀, plasmaC_apply, erratumFloorP₀_apply, erratumFloorE₀_apply]
    norm_num
  have hpBar0 : pBar 0 = -5 := by
    simp only [pBar, charPBar_zero]
    exact (hasDerivAt_erratumFloorP₀ 0).deriv.trans (by norm_num)
  have heBar0 : eBar 0 = 0 := by
    simp only [eBar, charEBar_zero]
    have heq : E₀ = fun _ ↦ (2 : ℝ) := by ext x; simp [E₀, erratumFloorE₀_apply]
    rw [heq, deriv_const]
  have hq0 : q 0 = 1 := charQ_zero P₀ E₀ 0
  have hP_eq : P = charPPt (P₀ 0) (E₀ 0) := by ext s; dsimp only [P]; rw [charP_apply]
  have hE_eq : E = charEPt (P₀ 0) (E₀ 0) := by ext s; dsimp only [E]; rw [charE_apply]
  have hP_deriv : ∀ θ : ℝ, HasDerivAt P (-E θ) θ := fun θ ↦ by
    rw [hP_eq, hE_eq]; exact hasDerivAt_charPPt (P₀ 0) (E₀ 0) θ
  have hlin := isExtLinCharSolOn_iff.mp (isExtLinCharSolOn_charDeriv hP₀ hE₀ 0)
  have hpBar_deriv : ∀ θ : ℝ, HasDerivAt pBar (-eBar θ) θ := fun θ ↦
    hasDerivWithinAt_univ.mp (hlin θ (mem_univ θ)).1
  have heBar_deriv : ∀ θ : ℝ, HasDerivAt eBar (plasmaK (P θ) * pBar θ) θ := fun θ ↦
    hasDerivWithinAt_univ.mp (hlin θ (mem_univ θ)).2.1
  have hq_deriv : ∀ θ : ℝ, HasDerivAt q (plasmaK (P θ) * pBar θ) θ := fun θ ↦
    hasDerivWithinAt_univ.mp (hlin θ (mem_univ θ)).2.2
  have heBar_eq : ∀ θ : ℝ, eBar θ = q θ - 1 := by
    have hzd : ∀ θ : ℝ, HasDerivAt (q - eBar) 0 θ := fun θ ↦
      ((hq_deriv θ).sub (heBar_deriv θ)).congr_deriv (sub_self _)
    intro θ
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hzd s).differentiableAt)
      (fun s ↦ (hzd s).deriv) θ 0
    change q θ - eBar θ = q 0 - eBar 0 at hconst
    linarith [hq0, heBar0]
  have hE_abs : ∀ θ : ℝ, |E θ| ≤ 2 := fun θ ↦ by
    have hle := abs_charE_le P₀ E₀ θ 0
    rw [hC0] at hle
    simpa [E, show (6 : ℝ) - 2 = 2 ^ 2 by norm_num] using hle
  have hP_abs : ∀ {θ : ℝ}, 0 ≤ θ → |P θ| ≤ 2 * θ := fun {θ} hθ ↦ by
    have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hP_deriv s).hasDerivWithinAt)
      (fun s _ ↦ by simpa [Real.norm_eq_abs] using hE_abs s)
      (mem_univ (0 : ℝ)) (mem_univ θ)
    simpa [Real.norm_eq_abs, hP0, abs_of_nonneg hθ] using hmv
  have mvt_le : ∀ {f f' : ℝ → ℝ} {a b C : ℝ}, a ≤ b →
      (∀ s : ℝ, HasDerivAt f (f' s) s) → (∀ s ∈ Icc a b, f' s ≤ C) →
      f b - f a ≤ C * (b - a) := fun {f f' a b C} hab hfd hle ↦ by
    have hsub : ∀ s : ℝ, HasDerivAt (fun x ↦ f x - C * x) (f' s - C) s := fun s ↦
      ((hfd s).sub ((hasDerivAt_id s).const_mul C)).congr_deriv (by ring)
    have hanti : AntitoneOn (fun x ↦ f x - C * x) (Icc a b) :=
      antitoneOn_of_deriv_nonpos (convex_Icc a b)
        (fun s _ ↦ (hsub s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hsub s).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by rw [(hsub s).deriv]; linarith [hle s (interior_subset hs)]
    have hdiff := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    dsimp only at hdiff
    linarith
  have hpBar_neg : ∀ θ ∈ Icc (0 : ℝ) (1 / 2), pBar θ ≤ -1 := by
    let V : ℝ → ℝ := fun θ ↦ pBar θ ^ 2 + eBar θ ^ 2
    let W : ℝ → ℝ := fun θ ↦ V θ * Real.exp (-θ)
    have hV_deriv : ∀ θ : ℝ, HasDerivAt V (2 * (plasmaK (P θ) - 1) * pBar θ * eBar θ) θ :=
      fun θ ↦ by
        have h1 := (hpBar_deriv θ).pow 2
        have h2 := (heBar_deriv θ).pow 2
        exact (h1.add h2).congr_deriv (by ring)
    have hW_deriv : ∀ θ : ℝ,
        HasDerivAt W ((2 * (plasmaK (P θ) - 1) * pBar θ * eBar θ - V θ) * Real.exp (-θ)) θ :=
      fun θ ↦ ((hV_deriv θ).mul (hasDerivAt_neg θ).exp).congr_deriv (by ring)
    have hW_anti : Antitone W := antitone_of_deriv_nonpos
      (fun θ ↦ (hW_deriv θ).differentiableAt) fun θ ↦ by
        rw [(hW_deriv θ).deriv]
        refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (Real.exp_pos _).le
        have hK1 : plasmaK (P θ) ≤ 1 := plasmaK_le_one _
        rcases le_total 0 (pBar θ * eBar θ) with hpe | hpe
        · have hnonpos : 2 * (plasmaK (P θ) - 1) * pBar θ * eBar θ ≤ 0 := by
            rw [mul_assoc (2 * (plasmaK (P θ) - 1))]
            exact mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hK1)) hpe
          have hV0 : 0 ≤ V θ := add_nonneg (sq_nonneg _) (sq_nonneg _)
          linarith
        · have h1 : 2 * (plasmaK (P θ) - 1) * pBar θ * eBar θ =
              2 * (1 - plasmaK (P θ)) * (-(pBar θ * eBar θ)) := by ring
          have h2 : 2 * (1 - plasmaK (P θ)) * (-(pBar θ * eBar θ)) ≤
              2 * 1 * (-(pBar θ * eBar θ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith [plasmaK_pos (P θ)]) (by norm_num))
              (neg_nonneg.mpr hpe)
          have h3 : 2 * 1 * (-(pBar θ * eBar θ)) ≤ V θ := by
            dsimp [V]; nlinarith [sq_nonneg (pBar θ + eBar θ)]
          linarith
    have hexp_half : Real.exp (1 / 2) ≤ 2 := by
      have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
      have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at h2
      linarith
    have heBar_bnd : ∀ θ ∈ Icc (0 : ℝ) (1 / 2), -eBar θ ≤ 8 := fun θ hθ ↦ by
      have hW_le : W θ ≤ W 0 := hW_anti hθ.1
      have hV0 : W 0 = 25 := by simp [W, V, hpBar0, heBar0]; norm_num
      rw [hV0] at hW_le
      have hV_le : V θ ≤ 25 * Real.exp θ := by
        have := mul_le_mul_of_nonneg_right hW_le (Real.exp_pos θ).le
        simpa [W, mul_assoc, ← Real.exp_add] using this
      have hexp_le : Real.exp θ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hθ.2
      have hesq : eBar θ ^ 2 < 64 := by
        have : eBar θ ^ 2 ≤ V θ := le_add_of_nonneg_left (sq_nonneg _)
        nlinarith [Real.exp_pos (1 / 2)]
      have he_gt : -8 < eBar θ := by by_contra! h; nlinarith
      linarith
    intro θ hθ
    have hmv := mvt_le hθ.1 hpBar_deriv fun s hs ↦
      heBar_bnd s ⟨hs.1, hs.2.trans hθ.2⟩
    linarith [hpBar0, hθ.2]
  have hq_anti : AntitoneOn q (Icc (0 : ℝ) (1 / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
      (fun θ _ ↦ (hq_deriv θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hq_deriv θ).differentiableAt.differentiableWithinAt)
      fun θ hθ ↦ by
        rw [(hq_deriv θ).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (plasmaK_pos _).le
          ((hpBar_neg θ (interior_subset hθ)).trans (by norm_num))
  by_contra! hq_half
  have hpBar_tight : ∀ θ ∈ Icc (0 : ℝ) (1 / 2), pBar θ ≤ -5 + θ := by
    have he_bnd : ∀ s ∈ Icc (0 : ℝ) (1 / 2), -eBar s ≤ 1 := fun s hs ↦ by
      have hqs0 : 0 ≤ q s := hq_half.trans (hq_anti hs ⟨by norm_num, le_rfl⟩ hs.2)
      rw [heBar_eq s]
      linarith
    intro θ hθ
    have hmv := mvt_le hθ.1 hpBar_deriv fun s hs ↦
      he_bnd s ⟨hs.1, hs.2.trans hθ.2⟩
    linarith [hpBar0]
  have hK_lower : ∀ {r a : ℝ}, 0 ≤ r → 0 < a → 1 + 4 * r ^ 2 ≤ a ^ 2 →
      ∀ {θ : ℝ}, θ ∈ Icc 0 r → ((1 + 4 * r ^ 2) * a)⁻¹ ≤ plasmaK (P θ) := by
    intro r a hr ha ha2 θ hθ
    have hPa : |P θ| ≤ 2 * r := (hP_abs hθ.1).trans (by linarith [hθ.2])
    have hPsq : P θ ^ 2 ≤ 4 * r ^ 2 := by
      have := sq_le_sq' (by linarith [abs_le.mp hPa]) (abs_le.mp hPa).2
      linarith
    have h1P : 1 + P θ ^ 2 ≤ 1 + 4 * r ^ 2 := by linarith
    have hsqrt : Real.sqrt (1 + P θ ^ 2) ≤ a := by
      rw [Real.sqrt_le_left ha.le]
      exact h1P.trans ha2
    have hden : (1 + P θ ^ 2) * Real.sqrt (1 + P θ ^ 2) ≤ (1 + 4 * r ^ 2) * a :=
      mul_le_mul h1P hsqrt (Real.sqrt_nonneg _) (by positivity)
    rw [plasmaK_apply]
    exact inv_anti₀ (mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))) hden
  have hq_fifth : q (1 / 5) ≤ 79 / 319 := by
    have hmv := mvt_le (a := (0 : ℝ)) (b := 1 / 5) (C := -1200 / 319) (by norm_num) hq_deriv
      fun s hs ↦ by
        have hsHalf : s ∈ Icc (0 : ℝ) (1 / 2) := ⟨hs.1, hs.2.trans (by norm_num)⟩
        have hK : (250 : ℝ) / 319 ≤ plasmaK (P s) := by
          have h := hK_lower (r := 1 / 5) (a := 11 / 10) (by norm_num) (by norm_num)
            (by norm_num) hs
          rwa [show ((1 + 4 * ((1 : ℝ) / 5) ^ 2) * (11 / 10))⁻¹ = 250 / 319 by norm_num] at h
        have hp : pBar s ≤ -24 / 5 := (hpBar_tight s hsHalf).trans (by linarith [hs.2])
        nlinarith [plasmaK_pos (P s)]
    linarith [hq0]
  have hq_three_tenths : q (3 / 10) ≤ -10501 / 260304 := by
    have hmv := mvt_le (a := (1 / 5 : ℝ)) (b := 3 / 10) (C := -1175 / 408) (by norm_num) hq_deriv
      fun s hs ↦ by
        have hs0 : s ∈ Icc (0 : ℝ) (3 / 10) := ⟨by linarith [hs.1], hs.2⟩
        have hsHalf : s ∈ Icc (0 : ℝ) (1 / 2) := ⟨hs0.1, hs0.2.trans (by norm_num)⟩
        have hK : (125 : ℝ) / 204 ≤ plasmaK (P s) := by
          have h := hK_lower (r := 3 / 10) (a := 6 / 5) (by norm_num) (by norm_num)
            (by norm_num) hs0
          rwa [show ((1 + 4 * ((3 : ℝ) / 10) ^ 2) * (6 / 5))⁻¹ = 125 / 204 by norm_num] at h
        have hp : pBar s ≤ -47 / 10 := (hpBar_tight s hsHalf).trans (by linarith [hs.2])
        nlinarith [plasmaK_pos (P s)]
    linarith
  have hq_le : q (1 / 2) ≤ q (3 / 10) :=
    hq_anti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  linarith

/-- Consequently, no smooth solution to the Cauchy problem (`\eqref{u1}`, `\eqref{cd1}`) exists
on `[0, 1] × ℝ` for `(erratumFloorP₀, erratumFloorE₀)`. -/
theorem not_exists_isColdPlasma1DCauchySolOn_erratumFloor :
    ¬ ∃ P E, IsColdPlasma1DCauchySolOn (Icc 0 1) erratumFloorP₀ erratumFloorE₀ P E := by
  rintro ⟨P, E, hsol⟩
  have hpos := charQ_pos_of_isColdPlasma1DCauchySolOn_Icc (by norm_num)
    (contDiff_erratumFloorP₀.of_le (by simp)) (contDiff_erratumFloorE₀.of_le (by simp))
    hsol (θ := 1 / 2) ⟨by norm_num, by norm_num⟩ (0 : ℝ)
  exact (not_lt_of_ge hpos.le) charQ_erratumFloor_half_neg

end

end

end Papers.arxiv_2510_16613
