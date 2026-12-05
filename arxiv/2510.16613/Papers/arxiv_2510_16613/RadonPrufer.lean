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
public import PaperLib.Analysis.ODE.MatrixRiccati
public import PaperLib.Analysis.ODE.Sturm
public import PaperLib.Analysis.ODE.NonlinearComparison
public import PaperLib.Analysis.ODE.PhasePlaneComparison
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Radon's Lemma, Shifted Sturm–Liouville Reduction, and Prüfer Polar Lift (`arXiv:2510.16613`)

Formalization of Radon's lemma (Theorem 2, `\label{T2}`), the repaired Riccati linearization
(`\eqref{M}`), and the shifted Sturm–Liouville and Prüfer polar reduction from Section 3.1 of
Rozanova & Chizhonkov (`arXiv:2510.16613v1`).
-/

namespace Papers.arxiv_2510_16613

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology intervalIntegral

/-! ### Section 1: Radon's Lemma (Theorem 2) and Repaired Riccati Linearization -/

/-- **Theorem 2 (Radon's Lemma, `\label{T2}`)** for rectangular real matrix Riccati equations
with consistent block dimensions (`M₁₁ : n×n`, `M₁₂ : n×m`, `M₂₁ : m×n`, `M₂₂ : m×m`,
`Q : n×n`, `P : m×n`, `W = P * Q⁻¹ : m×n`). -/
theorem radon_lemma_matrix_riccati {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ} {W₀ : Matrix m n ℝ} {S : Set ℝ}
    (hQP : ODE.IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P S)
    (hdet : ∀ t ∈ S, (Q t).det ≠ 0) (hQ₀ : Q 0 = 1) (hP₀ : P 0 = W₀) :
    ODE.IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ (fun t ↦ P t * (Q t)⁻¹) S ∧
      P 0 * (Q 0)⁻¹ = W₀ :=
  ODE.isMatrixRiccatiSolOn_mul_inv_and_eq_of_isRadonLinearSolOn hQP hdet hQ₀ hP₀

/-- **Repaired Eq. `\eqref{M}`**: the extended linearized characteristic system
(`IsExtLinCharSolOn S P pBar eBar q`) induces a solution `(p, e) = (p̄ / q, ē / q)` of
`IsGradCharSolOn` wherever `q ≠ 0` on `S`, via `ODE.isVectorRiccatiSolOn_smul_inv_of_linear`
with `m₁₁ = 0`, `m₁₂ = ![K(P), 0]`, `m₂₁ = 0`, and `m₂₂ = !![0, -1; K(P), 0]`. -/
theorem isGradCharSolOn_of_isExtLinCharSolOn {S : Set ℝ} {P pBar eBar q : ℝ → ℝ}
    (h : IsExtLinCharSolOn S P pBar eBar q) (hq : ∀ θ ∈ S, q θ ≠ 0) :
    IsGradCharSolOn S P (fun θ ↦ pBar θ / q θ) (fun θ ↦ eBar θ / q θ) := by
  rw [isExtLinCharSolOn_iff] at h
  rw [isGradCharSolOn_iff]
  let m₁₁ : ℝ → ℝ := fun _ ↦ 0
  let m₁₂ : ℝ → Fin 2 → ℝ := fun θ ↦ ![plasmaK (P θ), 0]
  let m₂₁ : ℝ → Fin 2 → ℝ := fun _ ↦ 0
  let m₂₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun θ ↦ !![0, -1; plasmaK (P θ), 0]
  let vec : ℝ → Fin 2 → ℝ := fun θ ↦ ![pBar θ, eBar θ]
  have hq' : ∀ θ ∈ S,
      HasDerivWithinAt q (m₁₁ θ * q θ + ∑ j : Fin 2, m₁₂ θ j * vec θ j) S θ := by
    intro θ hθ
    refine (h θ hθ).2.2.congr_deriv ?_
    simp [m₁₁, m₁₂, vec, Fin.sum_univ_two]
  have hvec' : ∀ θ ∈ S, ∀ i : Fin 2,
      HasDerivWithinAt (fun s ↦ vec s i)
        (m₂₁ θ i * q θ + ∑ j : Fin 2, m₂₂ θ i j * vec θ j) S θ := by
    intro θ hθ i
    fin_cases i
    · refine (h θ hθ).1.congr_deriv ?_
      simp [m₂₁, m₂₂, vec, Fin.sum_univ_two]
    · refine (h θ hθ).2.1.congr_deriv ?_
      simp [m₂₁, m₂₂, vec, Fin.sum_univ_two]
  have hric := ODE.isVectorRiccatiSolOn_smul_inv_of_linear hq' hvec' hq
  rw [ODE.isVectorRiccatiSolOn_fin_two_iff] at hric
  intro θ hθ
  obtain ⟨h0, h1⟩ := hric θ hθ
  have hw0 : (fun s ↦ (q s)⁻¹ • vec s 0) = fun s ↦ pBar s / q s := by
    ext s; simp [vec, smul_eq_mul, div_eq_inv_mul]
  have hw1 : (fun s ↦ (q s)⁻¹ • vec s 1) = fun s ↦ eBar s / q s := by
    ext s; simp [vec, smul_eq_mul, div_eq_inv_mul]
  refine ⟨?_, ?_⟩
  · refine (h0.congr (fun s _ ↦ (congrFun hw0 s).symm) (congrFun hw0 θ).symm).congr_deriv ?_
    simp only [m₁₁, m₁₂, m₂₁, m₂₂, Pi.zero_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, vec, div_eq_inv_mul]
    ring
  · refine (h1.congr (fun s _ ↦ (congrFun hw1 s).symm) (congrFun hw1 θ).symm).congr_deriv ?_
    simp only [m₁₁, m₁₂, m₂₁, m₂₂, Pi.zero_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, vec, div_eq_inv_mul]
    ring

/-! ### Section 2: Shifted Sturm–Liouville Reduction and Prüfer Polar Lift -/

/-- Conservation of `eBar - q` on convex domains containing `0`: `eBar θ = q θ + e₀ - 1`. -/
theorem eBar_eq_q_add_sub_one {S : Set ℝ} {P pBar eBar q : ℝ → ℝ} {e₀ : ℝ}
    (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    (h : IsExtLinCharSolOn S P pBar eBar q) (hq₀ : q 0 = 1) (he₀ : eBar 0 = e₀) :
    ∀ θ ∈ S, eBar θ = q θ + e₀ - 1 := by
  rw [isExtLinCharSolOn_iff] at h
  have hd : ∀ θ ∈ S, HasDerivWithinAt (eBar - q) 0 S θ := fun θ hθ ↦ by
    simpa only [sub_self] using (h θ hθ).2.1.sub (h θ hθ).2.2
  intro θ hθ
  have hconst := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := 0)
    (fun _ _ ↦ norm_zero.le) h0 hθ
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  simp only [Pi.sub_apply] at hconst
  linarith [hconst, hq₀, he₀]

/-- Shifted Sturm–Liouville reduction: setting `u θ = q θ - (1 - e₀)` and `v θ = pBar θ`
solves `ODE.IsSturmLiouvilleSolOn (fun θ ↦ (plasmaK (P θ))⁻¹) (fun _ ↦ 1) u v S`. -/
theorem isSturmLiouvilleSolOn_shifted_of_isExtLinCharSolOn {S : Set ℝ} {P pBar eBar q : ℝ → ℝ}
    {e₀ : ℝ} (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    (h : IsExtLinCharSolOn S P pBar eBar q) (hq₀ : q 0 = 1) (he₀ : eBar 0 = e₀) :
    ODE.IsSturmLiouvilleSolOn (fun θ ↦ (plasmaK (P θ))⁻¹) (fun _ ↦ 1)
      (fun θ ↦ q θ - (1 - e₀)) pBar S := by
  have he := eBar_eq_q_add_sub_one hS h0 h hq₀ he₀
  rw [isExtLinCharSolOn_iff] at h
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro θ hθ
  refine ⟨inv_pos.2 (plasmaK_pos (P θ)), ?_, ?_⟩
  · refine ((h θ hθ).2.2.sub_const (1 - e₀)).congr_deriv ?_
    rw [div_inv_eq_mul, mul_comm]
  · refine (h θ hθ).1.congr_deriv ?_
    rw [he θ hθ]; ring

/-- Prüfer Euclidean amplitude `r(θ) = √(u(θ)² + v(θ)²)` in the `(u, v)` phase plane. -/
def pruferRadius (u v : ℝ → ℝ) (θ : ℝ) : ℝ :=
  Real.sqrt (u θ ^ 2 + v θ ^ 2)

theorem pruferRadius_def (u v : ℝ → ℝ) :
    pruferRadius u v = fun θ ↦ Real.sqrt (u θ ^ 2 + v θ ^ 2) := by rfl

@[simp]
theorem pruferRadius_apply (u v : ℝ → ℝ) (θ : ℝ) :
    pruferRadius u v θ = Real.sqrt (u θ ^ 2 + v θ ^ 2) := by rfl

/-- Nonsingular integral representation of the Prüfer phase angle. -/
def pruferPhaseInt (P u v : ℝ → ℝ) (φ₀ θ : ℝ) : ℝ :=
  φ₀ + ∫ s in (0 : ℝ)..θ, (plasmaK (P s) * v s ^ 2 + u s ^ 2) / (u s ^ 2 + v s ^ 2)

theorem pruferPhaseInt_def (P u v : ℝ → ℝ) (φ₀ : ℝ) :
    pruferPhaseInt P u v φ₀ =
      fun θ ↦ φ₀ + ∫ s in (0 : ℝ)..θ,
        (plasmaK (P s) * v s ^ 2 + u s ^ 2) / (u s ^ 2 + v s ^ 2) := by rfl

@[simp]
theorem pruferPhaseInt_apply (P u v : ℝ → ℝ) (φ₀ θ : ℝ) :
    pruferPhaseInt P u v φ₀ θ =
      φ₀ + ∫ s in (0 : ℝ)..θ,
        (plasmaK (P s) * v s ^ 2 + u s ^ 2) / (u s ^ 2 + v s ^ 2) := by rfl

private lemma u_sq_add_v_sq_pos_and_zero_dichotomy {P u v : ℝ → ℝ}
    (hu : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt u (plasmaK (P θ) * v θ) (Ici 0) θ)
    (hv : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt v (-u θ) (Ici 0) θ) :
    (0 < u 0 ^ 2 + v 0 ^ 2 → ∀ θ ∈ Ici (0 : ℝ), 0 < u θ ^ 2 + v θ ^ 2) ∧
    (u 0 = 0 ∧ v 0 = 0 → ∀ θ ∈ Ici (0 : ℝ), u θ = 0 ∧ v θ = 0) := by
  have hr2 : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ u s ^ 2 + v s ^ 2)
      (2 * (plasmaK (P θ) - 1) * u θ * v θ) (Ici 0) θ := by
    intro θ hθ
    refine (((hu θ hθ).pow 2).add ((hv θ hθ).pow 2)).congr_deriv ?_
    ring
  have hmono : MonotoneOn (fun s ↦ (u s ^ 2 + v s ^ 2) * Real.exp s) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) ?_
      (f' := fun θ ↦ (2 * (plasmaK (P θ) - 1) * u θ * v θ + (u θ ^ 2 + v θ ^ 2)) * Real.exp θ)
      ?_ ?_
    · exact fun θ hθ ↦
        ((hr2 θ hθ).mul (Real.hasDerivAt_exp θ).hasDerivWithinAt).continuousWithinAt
    · intro θ hθ
      have hθ0 : θ ∈ Ici (0 : ℝ) := interior_subset hθ
      exact (((hr2 θ hθ0).mul (Real.hasDerivAt_exp θ).hasDerivWithinAt).mono
        interior_subset).congr_deriv (by ring)
    · intro θ hθ
      have hK0 : 0 ≤ plasmaK (P θ) := (plasmaK_pos (P θ)).le
      have hK1 : 0 ≤ 1 - plasmaK (P θ) := sub_nonneg.2 (plasmaK_le_one (P θ))
      have hid : 2 * (plasmaK (P θ) - 1) * u θ * v θ + (u θ ^ 2 + v θ ^ 2) =
          plasmaK (P θ) * (u θ ^ 2 + v θ ^ 2) + (1 - plasmaK (P θ)) * (u θ - v θ) ^ 2 := by
        ring
      rw [hid]
      exact mul_nonneg (add_nonneg (mul_nonneg hK0 (by positivity))
        (mul_nonneg hK1 (sq_nonneg _))) (Real.exp_pos θ).le
  have hanti : AntitoneOn (fun s ↦ (u s ^ 2 + v s ^ 2) * Real.exp (-s)) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) ?_
      (f' := fun θ ↦ (2 * (plasmaK (P θ) - 1) * u θ * v θ - (u θ ^ 2 + v θ ^ 2)) *
        Real.exp (-θ)) ?_ ?_
    · exact fun θ hθ ↦ ((hr2 θ hθ).mul
        ((Real.hasDerivAt_exp (-θ)).comp θ (hasDerivAt_neg θ)).hasDerivWithinAt).continuousWithinAt
    · intro θ hθ
      have hθ0 : θ ∈ Ici (0 : ℝ) := interior_subset hθ
      refine (((hr2 θ hθ0).mul
        ((Real.hasDerivAt_exp (-θ)).comp θ (hasDerivAt_neg θ)).hasDerivWithinAt).mono
        interior_subset).congr_deriv ?_
      dsimp only [Function.comp_apply]; ring
    · intro θ hθ
      have hK0 : 0 ≤ plasmaK (P θ) := (plasmaK_pos (P θ)).le
      have hK1 : 0 ≤ 1 - plasmaK (P θ) := sub_nonneg.2 (plasmaK_le_one (P θ))
      have hid : 2 * (plasmaK (P θ) - 1) * u θ * v θ - (u θ ^ 2 + v θ ^ 2) =
          -(plasmaK (P θ) * (u θ ^ 2 + v θ ^ 2) +
            (1 - plasmaK (P θ)) * (u θ + v θ) ^ 2) := by ring
      rw [hid]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (add_nonneg
        (mul_nonneg hK0 (by positivity)) (mul_nonneg hK1 (sq_nonneg _)))) (Real.exp_pos (-θ)).le
  refine ⟨fun hpos θ hθ ↦ ?_, fun ⟨hu0, hv0⟩ θ hθ ↦ ?_⟩
  · have hle := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hθ hθ
    dsimp only at hle
    rw [Real.exp_zero, mul_one] at hle
    exact pos_of_mul_pos_left (hpos.trans_le hle) (Real.exp_pos θ).le
  · have hle := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) hθ hθ
    dsimp only at hle
    rw [hu0, hv0, neg_zero, Real.exp_zero, zero_pow two_ne_zero, add_zero, zero_mul] at hle
    have hsq0 : u θ ^ 2 + v θ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hle (Real.exp_pos (-θ))
    have huθ : u θ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (v θ)]) (sq_nonneg _)
    have hvθ : v θ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (u θ)]) (sq_nonneg _)
    exact ⟨sq_eq_zero_iff.1 huθ, sq_eq_zero_iff.1 hvθ⟩

private lemma exists_initial_polar_angle {u₀ v₀ : ℝ} (hpos : 0 < u₀ ^ 2 + v₀ ^ 2) :
    ∃ φ₀ ∈ Ico (0 : ℝ) (2 * Real.pi),
      u₀ = Real.sqrt (u₀ ^ 2 + v₀ ^ 2) * Real.sin φ₀ ∧
      v₀ = Real.sqrt (u₀ ^ 2 + v₀ ^ 2) * Real.cos φ₀ := by
  set r₀ : ℝ := Real.sqrt (u₀ ^ 2 + v₀ ^ 2)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.2 hpos
  have hr₀_sq : r₀ ^ 2 = u₀ ^ 2 + v₀ ^ 2 := Real.sq_sqrt hpos.le
  rcases lt_trichotomy v₀ 0 with hv_neg | hv_zero | hv_pos
  · have hv_ne : v₀ ≠ 0 := hv_neg.ne
    have hden : Real.sqrt (1 + (u₀ / v₀) ^ 2) = r₀ / (-v₀) := by
      have h1 : 1 + (u₀ / v₀) ^ 2 = (r₀ / (-v₀)) ^ 2 := by
        calc 1 + (u₀ / v₀) ^ 2 = (u₀ ^ 2 + v₀ ^ 2) / v₀ ^ 2 := by field_simp [hv_ne]; ring
          _ = r₀ ^ 2 / v₀ ^ 2 := by rw [hr₀_sq]
          _ = (r₀ / (-v₀)) ^ 2 := by ring
      rw [h1, Real.sqrt_sq (div_nonneg hr₀_pos.le (neg_pos.2 hv_neg).le)]
    refine ⟨Real.pi + Real.arctan (u₀ / v₀), ?_, ?_, ?_⟩
    · have h1 := Real.neg_pi_div_two_lt_arctan (u₀ / v₀)
      have h2 := Real.arctan_lt_pi_div_two (u₀ / v₀)
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · rw [Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_arctan, hden]
      field_simp [hv_ne, hr₀_pos.ne']; ring
    · rw [Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_arctan, hden]
      field_simp [hv_ne, hr₀_pos.ne']; ring
  · subst hv_zero
    have hu_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hpos
    rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
    · refine ⟨3 * Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
      · have hr : r₀ = -u₀ := by
          rw [← Real.sqrt_sq (neg_pos.2 hu_neg).le]
          exact congrArg Real.sqrt (by ring)
        rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add,
          Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, hr]
        ring
      · rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add,
          Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
        ring
    · refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
      · have hr : r₀ = u₀ := by
          rw [← Real.sqrt_sq hu_pos.le]
          exact congrArg Real.sqrt (by ring)
        rw [Real.sin_pi_div_two, mul_one, hr]
      · rw [Real.cos_pi_div_two, mul_zero]
  · have hv_ne : v₀ ≠ 0 := hv_pos.ne'
    have hden : Real.sqrt (1 + (u₀ / v₀) ^ 2) = r₀ / v₀ := by
      have h1 : 1 + (u₀ / v₀) ^ 2 = (r₀ / v₀) ^ 2 := by
        calc 1 + (u₀ / v₀) ^ 2 = (u₀ ^ 2 + v₀ ^ 2) / v₀ ^ 2 := by field_simp [hv_ne]; ring
          _ = r₀ ^ 2 / v₀ ^ 2 := by rw [hr₀_sq]
          _ = (r₀ / v₀) ^ 2 := by ring
      rw [h1, Real.sqrt_sq (div_nonneg hr₀_pos.le hv_pos.le)]
    rcases le_or_gt 0 u₀ with hu_nn | hu_neg
    · refine ⟨Real.arctan (u₀ / v₀), ?_, ?_, ?_⟩
      · exact ⟨Real.arctan_nonneg.2 (div_nonneg hu_nn hv_pos.le),
          (Real.arctan_lt_pi_div_two _).trans (by linarith [Real.pi_pos])⟩
      · rw [Real.sin_arctan, hden]; field_simp [hv_ne, hr₀_pos.ne']
      · rw [Real.cos_arctan, hden]; field_simp [hv_ne, hr₀_pos.ne']
    · have harc_neg : Real.arctan (u₀ / v₀) < 0 := by
        simpa only [Real.arctan_zero] using
          Real.arctan_strictMono (div_neg_of_neg_of_pos hu_neg hv_pos)
      refine ⟨2 * Real.pi + Real.arctan (u₀ / v₀), ?_, ?_, ?_⟩
      · exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (u₀ / v₀), Real.pi_pos], by linarith⟩
      · rw [Real.sin_add, Real.sin_two_pi, Real.cos_two_pi, Real.sin_arctan, hden]
        field_simp [hv_ne, hr₀_pos.ne']; ring
      · rw [Real.cos_add, Real.cos_two_pi, Real.sin_two_pi, Real.cos_arctan, hden]
        field_simp [hv_ne, hr₀_pos.ne']; ring

private lemma one_step_polar_lift {K u v : ℝ → ℝ} {J : Set ℝ} {s α c : ℝ}
    (hs : s ∈ J) (hc : 0 < c)
    (hJ_r : ∀ τ ∈ J, c ≤ Real.sqrt (u τ ^ 2 + v τ ^ 2))
    (hJ_uv : ∀ τ ∈ J, |u τ - u s| < c / 4 ∧ |v τ - v s| < c / 4)
    (hu : ∀ τ ∈ J, HasDerivWithinAt u (K τ * v τ) J τ)
    (hv : ∀ τ ∈ J, HasDerivWithinAt v (-u τ) J τ)
    (hinit_u : u s = Real.sqrt (u s ^ 2 + v s ^ 2) * Real.sin α)
    (hinit_v : v s = Real.sqrt (u s ^ 2 + v s ^ 2) * Real.cos α) :
    let den := fun τ ↦ v τ * v s + u τ * u s
    let num := fun τ ↦ u τ * v s - v τ * u s
    let ψ := fun τ ↦ α + Real.arctan (num τ / den τ)
    ψ s = α ∧
    (∀ τ ∈ J, 0 < den τ) ∧
    (∀ τ ∈ J, u τ = Real.sqrt (u τ ^ 2 + v τ ^ 2) * Real.sin (ψ τ) ∧
      v τ = Real.sqrt (u τ ^ 2 + v τ ^ 2) * Real.cos (ψ τ)) ∧
    (∀ τ ∈ J, HasDerivWithinAt ψ ((K τ * v τ ^ 2 + u τ ^ 2) / (u τ ^ 2 + v τ ^ 2)) J τ) := by
  dsimp only
  set den : ℝ → ℝ := fun τ ↦ v τ * v s + u τ * u s
  set num : ℝ → ℝ := fun τ ↦ u τ * v s - v τ * u s
  set ψ : ℝ → ℝ := fun τ ↦ α + Real.arctan (num τ / den τ)
  have hrs_ge : c ≤ Real.sqrt (u s ^ 2 + v s ^ 2) := hJ_r s hs
  have hrs_sq_pos : 0 < u s ^ 2 + v s ^ 2 := by
    have := sq_pos_of_pos (hc.trans_le hrs_ge)
    rwa [Real.sq_sqrt (by positivity)] at this
  have hden_pos : ∀ τ ∈ J, 0 < den τ := by
    intro τ hτ
    have hrs : c ≤ Real.sqrt (u s ^ 2 + v s ^ 2) := hJ_r s hs
    have hus_le : |u s| ≤ Real.sqrt (u s ^ 2 + v s ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (v s)])
    have hvs_le : |v s| ≤ Real.sqrt (u s ^ 2 + v s ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (u s)])
    have ⟨hdu, hdv⟩ := hJ_uv τ hτ
    have h1 : |u s * (u τ - u s)| < Real.sqrt (u s ^ 2 + v s ^ 2) * (c / 4) := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hus_le (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hdu (hc.trans_le hrs))
    have h2 : |v s * (v τ - v s)| < Real.sqrt (u s ^ 2 + v s ^ 2) * (c / 4) := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hvs_le (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hdv (hc.trans_le hrs))
    have hsum : Real.sqrt (u s ^ 2 + v s ^ 2) * (c / 2) ≤ (u s ^ 2 + v s ^ 2) / 2 := by
      have hsq : Real.sqrt (u s ^ 2 + v s ^ 2) * Real.sqrt (u s ^ 2 + v s ^ 2) =
          u s ^ 2 + v s ^ 2 := Real.mul_self_sqrt (by positivity)
      nlinarith
    have hsub1 := (abs_lt.1 h1).1
    have hsub2 := (abs_lt.1 h2).1
    have hden_eq : den τ = (u s ^ 2 + v s ^ 2) + v s * (v τ - v s) + u s * (u τ - u s) := by
      simp only [den]; ring
    linarith
  have hψs : ψ s = α := by
    dsimp only [ψ, num]
    rw [mul_comm (u s) (v s), sub_self, zero_div, Real.arctan_zero, add_zero]
  have hrecon : ∀ τ ∈ J, u τ = Real.sqrt (u τ ^ 2 + v τ ^ 2) * Real.sin (ψ τ) ∧
      v τ = Real.sqrt (u τ ^ 2 + v τ ^ 2) * Real.cos (ψ τ) := by
    intro τ hτ
    set rτ := Real.sqrt (u τ ^ 2 + v τ ^ 2)
    set rs := Real.sqrt (u s ^ 2 + v s ^ 2)
    have hrτ_pos : 0 < rτ := hc.trans_le (hJ_r τ hτ)
    have hrs_pos : 0 < rs := hc.trans_le hrs_ge
    have hden_τ : 0 < den τ := hden_pos τ hτ
    have hid_sq : den τ ^ 2 + num τ ^ 2 = (u τ ^ 2 + v τ ^ 2) * (u s ^ 2 + v s ^ 2) := by
      simp only [den, num]; ring
    have hsqrt_q : Real.sqrt (1 + (num τ / den τ) ^ 2) = rτ * rs / den τ := by
      have h1 : 1 + (num τ / den τ) ^ 2 = (rτ * rs / den τ) ^ 2 := by
        rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hden_τ.ne']
        exact hid_sq
      rw [h1, Real.sqrt_sq (by positivity)]
    have hsinΔ : Real.sin (Real.arctan (num τ / den τ)) = num τ / (rτ * rs) := by
      rw [Real.sin_arctan, hsqrt_q]
      field_simp [hden_τ.ne', hrτ_pos.ne', hrs_pos.ne']
    have hcosΔ : Real.cos (Real.arctan (num τ / den τ)) = den τ / (rτ * rs) := by
      rw [Real.cos_arctan, hsqrt_q]
      field_simp [hden_τ.ne', hrτ_pos.ne', hrs_pos.ne']
    have hsq_rs : rs ^ 2 = u s ^ 2 + v s ^ 2 := Real.sq_sqrt (by positivity)
    have hsinα : Real.sin α = u s / rs := by rw [hinit_u]; field_simp [hrs_pos.ne']
    have hcosα : Real.cos α = v s / rs := by rw [hinit_v]; field_simp [hrs_pos.ne']
    have hsin_add : Real.sin (ψ τ) = u τ / rτ := by
      rw [show ψ τ = α + Real.arctan (num τ / den τ) from rfl, Real.sin_add, hsinΔ, hcosΔ,
        hsinα, hcosα]
      simp only [den, num]
      field_simp [hrτ_pos.ne', hrs_pos.ne']
      rw [hsq_rs]; ring
    have hcos_add : Real.cos (ψ τ) = v τ / rτ := by
      rw [show ψ τ = α + Real.arctan (num τ / den τ) from rfl, Real.cos_add, hsinΔ, hcosΔ,
        hsinα, hcosα]
      simp only [den, num]
      field_simp [hrτ_pos.ne', hrs_pos.ne']
      rw [hsq_rs]; ring
    exact ⟨by rw [hsin_add]; field_simp [hrτ_pos.ne'], by rw [hcos_add]; field_simp [hrτ_pos.ne']⟩
  have hderiv : ∀ τ ∈ J,
      HasDerivWithinAt ψ ((K τ * v τ ^ 2 + u τ ^ 2) / (u τ ^ 2 + v τ ^ 2)) J τ := by
    intro τ hτ
    have hden_τ : 0 < den τ := hden_pos τ hτ
    have hrτ_pos : 0 < Real.sqrt (u τ ^ 2 + v τ ^ 2) := hc.trans_le (hJ_r τ hτ)
    have hrτ_sq : 0 < u τ ^ 2 + v τ ^ 2 := by
      have := sq_pos_of_pos hrτ_pos
      rwa [Real.sq_sqrt (by positivity)] at this
    have hnum_d : HasDerivWithinAt num (K τ * v τ * v s + u τ * u s) J τ := by
      refine (((hu τ hτ).mul_const (v s)).sub ((hv τ hτ).mul_const (u s))).congr_deriv ?_
      ring
    have hden_d : HasDerivWithinAt den (-u τ * v s + K τ * v τ * u s) J τ := by
      refine (((hv τ hτ).mul_const (v s)).add ((hu τ hτ).mul_const (u s))).congr_deriv ?_
      ring
    have hq_d := hnum_d.div hden_d hden_τ.ne'
    have harctan_d := (Real.hasDerivAt_arctan (num τ / den τ)).comp_hasDerivWithinAt τ hq_d
    refine (harctan_d.const_add α).congr_deriv ?_
    have hid_sq : den τ ^ 2 + num τ ^ 2 = (u τ ^ 2 + v τ ^ 2) * (u s ^ 2 + v s ^ 2) := by
      simp only [den, num]; ring
    have hnum_id : (K τ * v τ * v s + u τ * u s) * den τ -
        num τ * (-u τ * v s + K τ * v τ * u s) =
        (K τ * v τ ^ 2 + u τ ^ 2) * (u s ^ 2 + v s ^ 2) := by
      simp only [den, num]; ring
    have hden2_ne : den τ ^ 2 ≠ 0 := pow_ne_zero 2 hden_τ.ne'
    have h1plus : 1 + (num τ / den τ) ^ 2 =
        ((u τ ^ 2 + v τ ^ 2) * (u s ^ 2 + v s ^ 2)) / den τ ^ 2 := by
      rw [← hid_sq]; field_simp [hden_τ.ne']
    rw [h1plus, div_mul_div_comm]
    calc (1 : ℝ) * ((K τ * v τ * v s + u τ * u s) * den τ -
            num τ * (-u τ * v s + K τ * v τ * u s)) /
          (((u τ ^ 2 + v τ ^ 2) * (u s ^ 2 + v s ^ 2)) / den τ ^ 2 * den τ ^ 2)
        = ((K τ * v τ ^ 2 + u τ ^ 2) * (u s ^ 2 + v s ^ 2)) /
            ((u τ ^ 2 + v τ ^ 2) * (u s ^ 2 + v s ^ 2)) := by
          rw [one_mul, hnum_id, div_mul_cancel₀ _ hden2_ne]
      _ = (K τ * v τ ^ 2 + u τ ^ 2) / (u τ ^ 2 + v τ ^ 2) := by
          field_simp [hrs_sq_pos.ne', hrτ_sq.ne']
  exact ⟨hψs, hden_pos, hrecon, hderiv⟩

private structure LiftPiece (K u v : ℝ → ℝ) (k : ℕ) where
  angle : ℝ
  fn : ℝ → ℝ
  recon_start : u k = pruferRadius u v k * Real.sin angle ∧
    v k = pruferRadius u v k * Real.cos angle
  fn_start : fn k = angle
  recon : ∀ τ ∈ Icc (k : ℝ) (k + 1),
    u τ = pruferRadius u v τ * Real.sin (fn τ) ∧
    v τ = pruferRadius u v τ * Real.cos (fn τ)
  deriv : ∀ τ ∈ Icc (k : ℝ) (k + 1), HasDerivWithinAt fn
    ((K τ * v τ ^ 2 + u τ ^ 2) / (u τ ^ 2 + v τ ^ 2)) (Icc (k : ℝ) (k + 1)) τ

private lemma exists_prufer_lift_Icc {K u v : ℝ → ℝ} {a b α₀ : ℝ} (hab : a < b)
    (hu : ∀ τ ∈ Icc a b, HasDerivWithinAt u (K τ * v τ) (Icc a b) τ)
    (hv : ∀ τ ∈ Icc a b, HasDerivWithinAt v (-u τ) (Icc a b) τ)
    (hpos : ∀ τ ∈ Icc a b, 0 < u τ ^ 2 + v τ ^ 2)
    (hinit_u : u a = Real.sqrt (u a ^ 2 + v a ^ 2) * Real.sin α₀)
    (hinit_v : v a = Real.sqrt (u a ^ 2 + v a ^ 2) * Real.cos α₀) :
    ∃ ψ : ℝ → ℝ, ψ a = α₀ ∧
      (∀ τ ∈ Icc a b, u τ = Real.sqrt (u τ ^ 2 + v τ ^ 2) * Real.sin (ψ τ) ∧
        v τ = Real.sqrt (u τ ^ 2 + v τ ^ 2) * Real.cos (ψ τ)) ∧
      (∀ τ ∈ Icc a b, HasDerivWithinAt ψ ((K τ * v τ ^ 2 + u τ ^ 2) / (u τ ^ 2 + v τ ^ 2))
        (Icc a b) τ) := by
  have hu_cont : ContinuousOn u (Icc a b) := fun τ hτ ↦ (hu τ hτ).continuousWithinAt
  have hv_cont : ContinuousOn v (Icc a b) := fun τ hτ ↦ (hv τ hτ).continuousWithinAt
  have hr_cont : ContinuousOn (fun τ ↦ Real.sqrt (u τ ^ 2 + v τ ^ 2)) (Icc a b) :=
    Real.continuous_sqrt.comp_continuousOn ((hu_cont.pow 2).add (hv_cont.pow 2))
  obtain ⟨τ₀, hτ₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.2 hab.le⟩ hr_cont
  set c : ℝ := Real.sqrt (u τ₀ ^ 2 + v τ₀ ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.2 (hpos τ₀ hτ₀)
  have hc_le : ∀ τ ∈ Icc a b, c ≤ Real.sqrt (u τ ^ 2 + v τ ^ 2) := fun τ hτ ↦ hmin hτ
  have hu_uc : UniformContinuousOn u (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hu_cont
  have hv_uc : UniformContinuousOn v (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hv_cont
  rw [Metric.uniformContinuousOn_iff] at hu_uc hv_uc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hu_uc (c / 4) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hv_uc (c / 4) (by positivity)
  set δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((b - a) / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN_gt
    exact (div_pos (sub_pos.2 hab) hδ_pos).not_gt hN_gt
  set h : ℝ := (b - a) / N
  have hh_pos : 0 < h := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hN_pos)
  have hh_lt : h < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.2 hN_pos)]
    rw [div_lt_iff₀ hδ_pos] at hN_gt
    linarith
  let t : ℕ → ℝ := fun i ↦ a + i * h
  have ht0 : t 0 = a := by simp [t]
  have htN : t N = b := by
    dsimp only [t, h]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN_pos.ne'), add_sub_cancel]
  have ht_mem : ∀ i ≤ N, t i ∈ Icc a b := fun i hi ↦ by
    have hi_le : (i : ℝ) ≤ N := Nat.cast_le.2 hi
    refine ⟨?_, ?_⟩
    · dsimp only [t]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh_pos.le)
    calc a + i * h ≤ a + N * h := by nlinarith
      _ = b := by rw [← htN]
  have hsub_mem : ∀ i < N, Icc (t i) (t (i + 1)) ⊆ Icc a b := fun i hi τ hτ ↦
    ⟨(ht_mem i hi.le).1.trans hτ.1, hτ.2.trans (ht_mem (i + 1) hi).2⟩
  have hstep_uv : ∀ i < N, ∀ τ ∈ Icc (t i) (t (i + 1)),
      |u τ - u (t i)| < c / 4 ∧ |v τ - v (t i)| < c / 4 := by
    intro i hi τ hτ
    have hdist : dist τ (t i) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hτ.1)]
      calc τ - t i ≤ t (i + 1) - t i := sub_le_sub_right hτ.2 _
        _ = h := by simp [t]; ring
        _ < δ := hh_lt
    exact ⟨hδ₁ τ (hsub_mem i hi hτ) (t i) (ht_mem i hi.le) (hdist.trans_le (min_le_left _ _)),
      hδ₂ τ (hsub_mem i hi hτ) (t i) (ht_mem i hi.le) (hdist.trans_le (min_le_right _ _))⟩
  let stepAngle : ℕ → ℝ → ℝ := fun i α ↦
    α + Real.arctan ((u (t (i + 1)) * v (t i) - v (t (i + 1)) * u (t i)) /
      (v (t (i + 1)) * v (t i) + u (t (i + 1)) * u (t i)))
  let α : ℕ → ℝ := Nat.rec α₀ stepAngle
  have hα0 : α 0 = α₀ := rfl
  have hα_succ : ∀ i, α (i + 1) = stepAngle i (α i) := fun _ ↦ rfl
  have hstep_all : ∀ m ≤ N,
      u (t m) = Real.sqrt (u (t m) ^ 2 + v (t m) ^ 2) * Real.sin (α m) ∧
      v (t m) = Real.sqrt (u (t m) ^ 2 + v (t m) ^ 2) * Real.cos (α m) ∧
      ∃ ψ : ℝ → ℝ, ψ a = α₀ ∧ ψ (t m) = α m ∧
        (∀ τ ∈ Icc a (t m), u τ = Real.sqrt (u τ ^ 2 + v τ ^ 2) * Real.sin (ψ τ) ∧
          v τ = Real.sqrt (u τ ^ 2 + v τ ^ 2) * Real.cos (ψ τ)) ∧
        (m = 0 ∨ ∀ τ ∈ Icc a (t m), HasDerivWithinAt ψ
          ((K τ * v τ ^ 2 + u τ ^ 2) / (u τ ^ 2 + v τ ^ 2)) (Icc a (t m)) τ) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨by rw [ht0, hα0]; exact hinit_u, by rw [ht0, hα0]; exact hinit_v,
        fun _ ↦ α₀, rfl, rfl, fun τ hτ ↦ ?_, Or.inl rfl⟩
      obtain rfl : τ = a := le_antisymm (by simpa [ht0] using hτ.2) hτ.1
      exact ⟨hinit_u, hinit_v⟩
    | succ m ih =>
      intro hm_succ
      have hm : m < N := hm_succ
      obtain ⟨hu_m, hv_m, ψ₁, hψ₁_a, hψ₁_tm, hrecon₁, hderiv₁_or⟩ := ih hm.le
      have hJ := hsub_mem m hm
      have hs_mem : t m ∈ Icc (t m) (t (m + 1)) := left_mem_Icc.2 (by simp [t]; linarith)
      have he_mem : t (m + 1) ∈ Icc (t m) (t (m + 1)) := right_mem_Icc.2 (by simp [t]; linarith)
      have h1 := one_step_polar_lift hs_mem hc_pos (fun τ hτ ↦ hc_le τ (hJ hτ))
        (hstep_uv m hm) (fun τ hτ ↦ (hu τ (hJ hτ)).mono hJ)
        (fun τ hτ ↦ (hv τ (hJ hτ)).mono hJ) hu_m hv_m
      dsimp only at h1
      obtain ⟨hψ₂_tm, -, hrecon₂, hderiv₂⟩ := h1
      set ψ₂ : ℝ → ℝ := fun τ ↦ α m + Real.arctan
        ((u τ * v (t m) - v τ * u (t m)) / (v τ * v (t m) + u τ * u (t m)))
      have hψ₂_succ : ψ₂ (t (m + 1)) = α (m + 1) := hα_succ m
      have hrecon_succ := hrecon₂ (t (m + 1)) he_mem
      change u (t (m + 1)) = Real.sqrt (u (t (m + 1)) ^ 2 + v (t (m + 1)) ^ 2) *
          Real.sin (ψ₂ (t (m + 1))) ∧
        v (t (m + 1)) = Real.sqrt (u (t (m + 1)) ^ 2 + v (t (m + 1)) ^ 2) *
          Real.cos (ψ₂ (t (m + 1))) at hrecon_succ
      rw [hψ₂_succ] at hrecon_succ
      refine ⟨hrecon_succ.1, hrecon_succ.2, ?_⟩
      cases m with
      | zero =>
        refine ⟨ψ₂, ?_, hψ₂_succ, ?_, Or.inr ?_⟩
        · dsimp only [ψ₂]
          rw [hα0, ht0, mul_comm (u a) (v a), sub_self, zero_div, Real.arctan_zero, add_zero]
        · intro τ hτ; exact hrecon₂ τ ⟨by simpa only [ht0] using hτ.1, hτ.2⟩
        · intro τ hτ
          have hd := hderiv₂ τ ⟨by simpa only [ht0] using hτ.1, hτ.2⟩
          simpa only [ht0] using hd
      | succ m' =>
        have hderiv₁ : ∀ τ ∈ Icc a (t (m' + 1)), HasDerivWithinAt ψ₁
            ((K τ * v τ ^ 2 + u τ ^ 2) / (u τ ^ 2 + v τ ^ 2)) (Icc a (t (m' + 1))) τ :=
          hderiv₁_or.resolve_left (by simp)
        let ψ : ℝ → ℝ := fun τ ↦ if τ ≤ t (m' + 1) then ψ₁ τ else ψ₂ τ
        have hψ_left : EqOn ψ ψ₁ (Icc a (t (m' + 1))) := fun τ hτ ↦ ite_eq_left hτ.2
        have hψ_right : EqOn ψ ψ₂ (Icc (t (m' + 1)) (t (m' + 2))) := fun τ hτ ↦ by
          rcases eq_or_lt_of_le hτ.1 with rfl | hlt
          · simp only [ψ, le_rfl, ↓reduceIte, hψ₁_tm]; exact hψ₂_tm.symm
          · exact ite_eq_right hlt.not_ge
        have hta_le : a ≤ t (m' + 1) := (ht_mem (m' + 1) hm.le).1
        have htm_le : t (m' + 1) ≤ t (m' + 2) := by simp [t]; linarith
        have hunion : Icc a (t (m' + 1)) ∪ Icc (t (m' + 1)) (t (m' + 2)) =
            Icc a (t (m' + 2)) := Icc_union_Icc_eq_Icc hta_le htm_le
        refine ⟨ψ, ?_, ?_, ?_, Or.inr ?_⟩
        · rw [hψ_left ⟨le_rfl, hta_le⟩, hψ₁_a]
        · rw [hψ_right he_mem, hψ₂_succ]
        · intro τ hτ
          rcases le_total τ (t (m' + 1)) with hle | hge
          · rw [hψ_left ⟨hτ.1, hle⟩]; exact hrecon₁ τ ⟨hτ.1, hle⟩
          · rw [hψ_right ⟨hge, hτ.2⟩]; exact hrecon₂ τ ⟨hge, hτ.2⟩
        · intro τ hτ
          rcases lt_trichotomy τ (t (m' + 1)) with hlt | rfl | hgt
          · have hmem : Icc a (t (m' + 1)) ∈ 𝓝[Icc a (t (m' + 2))] τ :=
              mem_nhdsWithin.2 ⟨Iio (t (m' + 1)), isOpen_Iio, hlt,
                fun x ⟨hx1, hx2⟩ ↦ ⟨hx2.1, hx1.le⟩⟩
            exact ((hderiv₁ τ ⟨hτ.1, hlt.le⟩).congr hψ_left
              (hψ_left ⟨hτ.1, hlt.le⟩)).mono_of_mem_nhdsWithin hmem
          · have hd1 := (hderiv₁ (t (m' + 1)) ⟨hta_le, le_rfl⟩).congr hψ_left
              (hψ_left ⟨hta_le, le_rfl⟩)
            have hd2 := (hderiv₂ (t (m' + 1)) hs_mem).congr hψ_right (hψ_right hs_mem)
            simpa only [hunion] using hd1.union hd2
          · have hmem : Icc (t (m' + 1)) (t (m' + 2)) ∈ 𝓝[Icc a (t (m' + 2))] τ :=
              mem_nhdsWithin.2 ⟨Ioi (t (m' + 1)), isOpen_Ioi, hgt,
                fun x ⟨hx1, hx2⟩ ↦ ⟨hx1.le, hx2.2⟩⟩
            exact ((hderiv₂ τ ⟨hgt.le, hτ.2⟩).congr hψ_right
              (hψ_right ⟨hgt.le, hτ.2⟩)).mono_of_mem_nhdsWithin hmem
  obtain ⟨_, _, ψ, hψa, _, hrecon, hderiv_or⟩ := hstep_all N le_rfl
  rw [htN] at hrecon
  have hderiv := hderiv_or.resolve_left hN_pos.ne'
  rw [htN] at hderiv
  exact ⟨ψ, hψa, hrecon, hderiv⟩

/-- If `(p̄, ē, q)` solves `IsExtLinCharSolOn` on `Ici 0` with `q 0 = 1`, `p̄ 0 = 0`, `ē 0 = 0`,
then `q θ = 1`, `p̄ θ = 0`, and `ē θ = 0` for all `θ ≥ 0`. -/
theorem eq_const_of_isExtLinCharSolOn_zero_init {P pBar eBar q : ℝ → ℝ}
    (h : IsExtLinCharSolOn (Ici 0) P pBar eBar q)
    (hq₀ : q 0 = 1) (hp₀ : pBar 0 = 0) (he₀ : eBar 0 = 0) :
    ∀ θ ≥ 0, q θ = 1 ∧ pBar θ = 0 ∧ eBar θ = 0 := by
  set u : ℝ → ℝ := fun θ ↦ q θ - 1
  have hSL := isSturmLiouvilleSolOn_shifted_of_isExtLinCharSolOn (convex_Ici 0)
    (le_rfl : (0 : ℝ) ∈ Ici 0) h hq₀ he₀
  rw [ODE.isSturmLiouvilleSolOn_iff] at hSL
  have hu : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt u (plasmaK (P θ) * pBar θ) (Ici 0) θ :=
    fun θ hθ ↦ by simpa only [u, sub_zero, div_inv_eq_mul, mul_comm] using (hSL θ hθ).2.1
  have hv : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt pBar (-u θ) (Ici 0) θ :=
    fun θ hθ ↦ by simpa only [u, sub_zero, one_mul] using (hSL θ hθ).2.2
  have hzero := (u_sq_add_v_sq_pos_and_zero_dichotomy hu hv).2 ⟨by simp [u, hq₀], hp₀⟩
  have he := eBar_eq_q_add_sub_one (convex_Ici 0) (le_rfl : (0 : ℝ) ∈ Ici 0) h hq₀ he₀
  intro θ hθ
  obtain ⟨huθ, hpθ⟩ := hzero θ hθ
  have hqθ : q θ = 1 := by simp only [u, sub_eq_zero] at huθ; exact huθ
  exact ⟨hqθ, hpθ, by rw [he θ hθ, hqθ]; ring⟩

/-- **Prüfer polar lift on `Ici 0`**: when `0 < e₀² + p₀²`, the shifted Sturm–Liouville
coordinates `(u, v) = (q - (1 - e₀), p̄)` have strictly positive amplitude `r(θ) > 0` everywhere
on `Ici 0` and lift to a global Prüfer solution `(r, φ)` with `u = r sin φ`, `v = r cos φ`,
`φ 0 = φ₀ ∈ [0, 2π)`, and `HasDerivAt φ (K(P θ) cos²(φ θ) + sin²(φ θ)) θ` for all `θ ≥ 0`. -/
theorem exists_prufer_lift_of_isExtLinCharSolOn {P pBar eBar q : ℝ → ℝ} {p₀ e₀ : ℝ}
    (h : IsExtLinCharSolOn (Ici 0) P pBar eBar q)
    (hq₀ : q 0 = 1) (hp₀ : pBar 0 = p₀) (he₀ : eBar 0 = e₀)
    (hpos : 0 < e₀ ^ 2 + p₀ ^ 2) :
    let u := fun θ ↦ q θ - (1 - e₀)
    let r := pruferRadius u pBar
    ∃ φ₀ ∈ Ico (0 : ℝ) (2 * Real.pi), ∃ φ : ℝ → ℝ,
      φ 0 = φ₀ ∧
      (∀ θ ≥ 0, 0 < r θ ∧ u θ = r θ * Real.sin (φ θ) ∧ pBar θ = r θ * Real.cos (φ θ)) ∧
      ODE.IsPruferSolOn (fun θ ↦ (plasmaK (P θ))⁻¹) (fun _ ↦ 1) r φ (Ici 0) ∧
      (∀ θ ≥ 0, HasDerivAt φ
        (plasmaK (P θ) * Real.cos (φ θ) ^ 2 + Real.sin (φ θ) ^ 2) θ) := by
  dsimp only
  set u : ℝ → ℝ := fun θ ↦ q θ - (1 - e₀)
  set v : ℝ → ℝ := pBar
  set r : ℝ → ℝ := pruferRadius u v
  have hSL := isSturmLiouvilleSolOn_shifted_of_isExtLinCharSolOn (convex_Ici 0)
    (le_rfl : (0 : ℝ) ∈ Ici 0) h hq₀ he₀
  rw [ODE.isSturmLiouvilleSolOn_iff] at hSL
  have hu : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt u (plasmaK (P θ) * v θ) (Ici 0) θ :=
    fun θ hθ ↦ by simpa only [div_inv_eq_mul, mul_comm] using (hSL θ hθ).2.1
  have hv : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt v (-u θ) (Ici 0) θ :=
    fun θ hθ ↦ by simpa only [one_mul] using (hSL θ hθ).2.2
  have hu0 : u 0 = e₀ := by simp [u, hq₀]
  have hv0 : v 0 = p₀ := hp₀
  have hpos0 : 0 < u 0 ^ 2 + v 0 ^ 2 := by rwa [hu0, hv0]
  have hpos_all : ∀ θ ∈ Ici (0 : ℝ), 0 < u θ ^ 2 + v θ ^ 2 :=
    (u_sq_add_v_sq_pos_and_zero_dichotomy hu hv).1 hpos0
  have hr_pos : ∀ θ ≥ 0, 0 < r θ := fun θ hθ ↦ Real.sqrt_pos.2 (hpos_all θ hθ)
  obtain ⟨φ₀, hφ₀_mem, hinit_u, hinit_v⟩ := exists_initial_polar_angle hpos0
  let hstep : ∀ (k : ℕ) (α : ℝ), u k = r k * Real.sin α ∧ v k = r k * Real.cos α →
      LiftPiece (fun τ ↦ plasmaK (P τ)) u v k := fun k α ⟨huk, hvk⟩ ↦
    let hsub : Icc (k : ℝ) (k + 1) ⊆ Ici 0 := fun _ hτ ↦ (Nat.cast_nonneg k).trans hτ.1
    let hex := exists_prufer_lift_Icc (a := (k : ℝ)) (b := (k : ℝ) + 1) (α₀ := α)
      (by linarith) (fun τ hτ ↦ (hu τ (hsub hτ)).mono hsub)
      (fun τ hτ ↦ (hv τ (hsub hτ)).mono hsub) (fun τ hτ ↦ hpos_all τ (hsub hτ))
      (by simpa only [r, pruferRadius_apply] using huk)
      (by simpa only [r, pruferRadius_apply] using hvk)
    ⟨α, Classical.choose hex, ⟨huk, hvk⟩, (Classical.choose_spec hex).1,
      (Classical.choose_spec hex).2.1, (Classical.choose_spec hex).2.2⟩
  let nextPiece : ∀ k : ℕ, LiftPiece (fun τ ↦ plasmaK (P τ)) u v k →
      LiftPiece (fun τ ↦ plasmaK (P τ)) u v (k + 1) := fun k prev ↦
    have hmem : ((k + 1 : ℕ) : ℝ) ∈ Icc (k : ℝ) (k + 1) := by
      push_cast; exact right_mem_Icc.2 (by linarith)
    have hrec := prev.recon ((k + 1 : ℕ) : ℝ) hmem
    hstep (k + 1) (prev.fn ((k + 1 : ℕ) : ℝ)) hrec
  let piece0 : LiftPiece (fun τ ↦ plasmaK (P τ)) u v 0 :=
    hstep 0 φ₀ ⟨by simpa only [Nat.cast_zero, r, pruferRadius_apply] using hinit_u,
      by simpa only [Nat.cast_zero, r, pruferRadius_apply] using hinit_v⟩
  let chain : ∀ k : ℕ, LiftPiece (fun τ ↦ plasmaK (P τ)) u v k :=
    Nat.rec piece0 nextPiece
  have hglue : ∀ k : ℕ, (chain k).fn (k + 1 : ℝ) = (chain (k + 1)).fn (k + 1 : ℝ) := fun k ↦ by
    have h1 : (chain (k + 1)).angle = (chain k).fn ((k + 1 : ℕ) : ℝ) := by
      dsimp only [chain, nextPiece, hstep]
    have h2 : (chain (k + 1)).fn ((k + 1 : ℕ) : ℝ) = (chain (k + 1)).angle :=
      (chain (k + 1)).fn_start
    push_cast at h1 h2
    rw [h2, h1]
  let d₀ : ℝ := plasmaK (P 0) * Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2
  let φ : ℝ → ℝ := fun θ ↦ if 0 ≤ θ then (chain ⌊θ⌋₊).fn θ else φ₀ + θ * d₀
  have hφ_on_Icc : ∀ k : ℕ, EqOn φ (chain k).fn (Icc (k : ℝ) (k + 1)) := by
    intro k θ hθ
    have hθ_nn : 0 ≤ θ := (Nat.cast_nonneg k).trans hθ.1
    dsimp only [φ]
    rw [ite_eq_left hθ_nn]
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt
    · have hfl : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
        rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      rw [hfl]; exact (hglue k).symm
    · have hfl : ⌊θ⌋₊ = k := (Nat.floor_eq_iff hθ_nn).2 ⟨hθ.1, hlt⟩
      rw [hfl]
  have hφ0 : φ 0 = φ₀ := by
    have h0_mem : (0 : ℝ) ∈ Icc ((0 : ℕ) : ℝ) ((0 : ℕ) + 1) := by
      simp only [Nat.cast_zero, zero_add]; exact ⟨le_rfl, zero_le_one⟩
    rw [hφ_on_Icc 0 h0_mem]
    have h0_ang : (chain 0).angle = φ₀ := rfl
    have h0_st := (chain 0).fn_start
    rw [Nat.cast_zero, h0_ang] at h0_st
    exact h0_st
  have hrecon_all : ∀ θ ≥ 0, u θ = r θ * Real.sin (φ θ) ∧ v θ = r θ * Real.cos (φ θ) := by
    intro θ hθ
    set k := ⌊θ⌋₊
    have hk_mem : θ ∈ Icc (k : ℝ) (k + 1) :=
      ⟨Nat.floor_le hθ, (Nat.lt_floor_add_one θ).le⟩
    rw [hφ_on_Icc k hk_mem]
    exact (chain k).recon θ hk_mem
  have hderiv_raw : ∀ θ ≥ 0, HasDerivWithinAt φ
      (plasmaK (P θ) * Real.cos (φ θ) ^ 2 + Real.sin (φ θ) ^ 2) (Ici 0) θ := by
    intro θ hθ
    have hval_eq : (plasmaK (P θ) * v θ ^ 2 + u θ ^ 2) / (u θ ^ 2 + v θ ^ 2) =
        plasmaK (P θ) * Real.cos (φ θ) ^ 2 + Real.sin (φ θ) ^ 2 := by
      have ⟨huθ, hvθ⟩ := hrecon_all θ hθ
      have hrθ_ne : r θ ≠ 0 := (hr_pos θ hθ).ne'
      have hsq : u θ ^ 2 + v θ ^ 2 = r θ ^ 2 := by
        rw [huθ, hvθ]
        calc (r θ * Real.sin (φ θ)) ^ 2 + (r θ * Real.cos (φ θ)) ^ 2
            = r θ ^ 2 * (Real.sin (φ θ) ^ 2 + Real.cos (φ θ) ^ 2) := by ring
          _ = r θ ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
      rw [hsq, huθ, hvθ]
      field_simp [hrθ_ne]
    rcases hk_eq : ⌊θ⌋₊ with _ | k'
    · have hk_mem : θ ∈ Icc ((0 : ℕ) : ℝ) ((0 : ℕ) + 1) := by
        rw [← hk_eq]; exact ⟨Nat.floor_le hθ, (Nat.lt_floor_add_one θ).le⟩
      have hd_0 := ((chain 0).deriv θ hk_mem).congr (hφ_on_Icc 0) (hφ_on_Icc 0 hk_mem)
      rw [hval_eq] at hd_0
      simp only [Nat.cast_zero, zero_add] at hk_mem hd_0
      rcases eq_or_lt_of_le hk_mem.1 with rfl | h_gt
      · exact hd_0.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
      · have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 θ := Icc_mem_nhds h_gt (by
          have := Nat.lt_floor_add_one θ; rw [hk_eq] at this; simpa using this)
        exact (hd_0.hasDerivAt hnhds).hasDerivWithinAt
    · have hk_mem : θ ∈ Icc ((k' + 1 : ℕ) : ℝ) ((k' + 1 : ℕ) + 1) := by
        rw [← hk_eq]; exact ⟨Nat.floor_le hθ, (Nat.lt_floor_add_one θ).le⟩
      have hd_k := ((chain (k' + 1)).deriv θ hk_mem).congr (hφ_on_Icc (k' + 1))
        (hφ_on_Icc (k' + 1) hk_mem)
      rw [hval_eq] at hd_k
      rcases eq_or_lt_of_le hk_mem.1 with h_eq | h_gt
      · have hk'_mem : θ ∈ Icc (k' : ℝ) (k' + 1) := by
          rw [← h_eq]; push_cast; exact right_mem_Icc.2 (by linarith)
        have hd_k' := ((chain k').deriv θ hk'_mem).congr (hφ_on_Icc k') (hφ_on_Icc k' hk'_mem)
        rw [hval_eq] at hd_k'
        have hunion : Icc (k' : ℝ) (k' + 1) ∪ Icc ((k' + 1 : ℕ) : ℝ) ((k' + 1 : ℕ) + 1) =
            Icc (k' : ℝ) ((k' + 1 : ℕ) + 1) := by
          push_cast; exact Icc_union_Icc_eq_Icc (by linarith) (by linarith)
        have hhd := hd_k'.union hd_k
        rw [hunion] at hhd
        push_cast at h_eq
        have hnhds : Icc (k' : ℝ) ((k' + 1 : ℕ) + 1) ∈ 𝓝 θ := by
          apply Icc_mem_nhds <;> push_cast <;> linarith
        exact (hhd.hasDerivAt hnhds).hasDerivWithinAt
      · have hlt_succ : θ < ((k' + 1 : ℕ) : ℝ) + 1 := by
          have := Nat.lt_floor_add_one θ; rw [hk_eq] at this; exact this
        have hnhds : Icc ((k' + 1 : ℕ) : ℝ) ((k' + 1 : ℕ) + 1) ∈ 𝓝 θ :=
          Icc_mem_nhds h_gt hlt_succ
        exact (hd_k.hasDerivAt hnhds).hasDerivWithinAt
  have hderiv_all : ∀ θ ≥ 0, HasDerivAt φ
      (plasmaK (P θ) * Real.cos (φ θ) ^ 2 + Real.sin (φ θ) ^ 2) θ := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ with rfl | hpos_θ
    · have hdR := hderiv_raw 0 (le_rfl : (0 : ℝ) ∈ Ici 0)
      rw [hφ0] at hdR
      have hdL : HasDerivWithinAt φ d₀ (Iic 0) 0 := by
        have hlin : HasDerivWithinAt (fun s : ℝ ↦ φ₀ + s * d₀) d₀ (Iic 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d₀).const_add φ₀ |>.hasDerivWithinAt
        refine hlin.congr (fun s hs ↦ ?_) (by rw [hφ0]; ring)
        rcases eq_or_lt_of_le (show s ≤ 0 from hs) with rfl | hlt
        · rw [hφ0]; ring
        · dsimp only [φ]; exact ite_eq_right hlt.not_ge
      have hunion : Iic (0 : ℝ) ∪ Ici 0 = univ := Iic_union_Ici
      have hhd := hdL.union hdR
      rw [hunion, hasDerivWithinAt_univ] at hhd
      simpa only [hφ0] using hhd
    · exact (hderiv_raw θ hθ).hasDerivAt (Ici_mem_nhds hpos_θ)
  have hprufer : ODE.IsPruferSolOn (fun θ ↦ (plasmaK (P θ))⁻¹) (fun _ ↦ 1) r φ (Ici 0) := by
    rw [ODE.isPruferSolOn_iff]
    intro θ hθ
    have ⟨huθ, hvθ⟩ := hrecon_all θ hθ
    have hrθ_pos := hr_pos θ hθ
    have hK_pos := plasmaK_pos (P θ)
    have hr_d : HasDerivWithinAt r
        (r θ * (((plasmaK (P θ))⁻¹)⁻¹ - 1) * Real.sin (φ θ) * Real.cos (φ θ)) (Ici 0) θ := by
      have h2 := ((hu θ hθ).pow 2).add ((hv θ hθ).pow 2)
      have hsqrt := (Real.hasDerivAt_sqrt (hpos_all θ hθ).ne').comp_hasDerivWithinAt θ h2
      refine hsqrt.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, inv_inv]
      change (1 / (2 * r θ)) * (2 * u θ * (plasmaK (P θ) * v θ) + 2 * v θ * (-u θ)) =
        r θ * (plasmaK (P θ) - 1) * Real.sin (φ θ) * Real.cos (φ θ)
      rw [huθ, hvθ]
      field_simp [hrθ_pos.ne']
      ring
    refine ⟨inv_pos.2 hK_pos, hrθ_pos, ?_, hr_d⟩
    refine (hderiv_all θ hθ).hasDerivWithinAt.congr_deriv ?_
    rw [div_inv_eq_mul, mul_comm, one_mul]
  exact ⟨φ₀, hφ₀_mem, φ, hφ0, fun θ hθ ↦ ⟨hr_pos θ hθ, hrecon_all θ hθ⟩, hprufer, hderiv_all⟩

/-- When `P` is continuous on `Ici 0`, the Prüfer phase equals the explicit integral
`pruferPhaseInt P u pBar φ₀`. -/
theorem pruferPhaseInt_eq_of_continuousOn {P pBar eBar q φ : ℝ → ℝ} {p₀ e₀ φ₀ : ℝ}
    (h : IsExtLinCharSolOn (Ici 0) P pBar eBar q)
    (hP_cont : ContinuousOn P (Ici 0))
    (hq₀ : q 0 = 1) (hp₀ : pBar 0 = p₀) (he₀ : eBar 0 = e₀)
    (hpos : 0 < e₀ ^ 2 + p₀ ^ 2)
    (hφ₀ : φ 0 = φ₀)
    (hrecon : ∀ θ ≥ 0,
      q θ - (1 - e₀) = pruferRadius (fun s ↦ q s - (1 - e₀)) pBar θ * Real.sin (φ θ) ∧
      pBar θ = pruferRadius (fun s ↦ q s - (1 - e₀)) pBar θ * Real.cos (φ θ))
    (hderiv : ∀ θ ≥ 0, HasDerivAt φ
      (plasmaK (P θ) * Real.cos (φ θ) ^ 2 + Real.sin (φ θ) ^ 2) θ) :
    ∀ θ ≥ 0, pruferPhaseInt P (fun s ↦ q s - (1 - e₀)) pBar φ₀ θ = φ θ := by
  intro θ hθ
  set u : ℝ → ℝ := fun s ↦ q s - (1 - e₀)
  set r : ℝ → ℝ := pruferRadius u pBar
  have hSL := isSturmLiouvilleSolOn_shifted_of_isExtLinCharSolOn (convex_Ici 0)
    (le_rfl : (0 : ℝ) ∈ Ici 0) h hq₀ he₀
  have hu_cont : ContinuousOn u (Ici 0) := hSL.continuousOn_left
  have hv_cont : ContinuousOn pBar (Ici 0) := hSL.continuousOn_right
  rw [ODE.isSturmLiouvilleSolOn_iff] at hSL
  have hu : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (plasmaK (P s) * pBar s) (Ici 0) s :=
    fun s hs ↦ by simpa only [div_inv_eq_mul, mul_comm] using (hSL s hs).2.1
  have hv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt pBar (-u s) (Ici 0) s :=
    fun s hs ↦ by simpa only [one_mul] using (hSL s hs).2.2
  have hpos_all : ∀ s ∈ Ici (0 : ℝ), 0 < u s ^ 2 + pBar s ^ 2 :=
    (u_sq_add_v_sq_pos_and_zero_dichotomy hu hv).1 (by simp [u, hq₀, hp₀, hpos])
  have hK_cont : ContinuousOn (fun s ↦ plasmaK (P s)) (Ici 0) := by
    have hg : ContinuousOn (fun s ↦ (1 + P s ^ 2) * Real.sqrt (1 + P s ^ 2)) (Ici 0) :=
      (continuousOn_const.add (hP_cont.pow 2)).mul
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (hP_cont.pow 2)))
    have hgnz : ∀ s ∈ Ici (0 : ℝ), (1 + P s ^ 2) * Real.sqrt (1 + P s ^ 2) ≠ 0 := fun s _ ↦
      (mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
        (by simpa only [relGamma_apply] using relGamma_pos (P s))).ne'
    simp_rw [plasmaK_apply]
    exact hg.inv₀ hgnz
  have hg_cont : ContinuousOn
      (fun s ↦ (plasmaK (P s) * pBar s ^ 2 + u s ^ 2) / (u s ^ 2 + pBar s ^ 2)) (Icc 0 θ) := by
    have hsub : Icc 0 θ ⊆ Ici 0 := Icc_subset_Ici_self
    exact (((hK_cont.mono hsub).mul ((hv_cont.mono hsub).pow 2)).add
      ((hu_cont.mono hsub).pow 2)).div
      (((hu_cont.mono hsub).pow 2).add ((hv_cont.mono hsub).pow 2))
      (fun s hs ↦ (hpos_all s (hsub hs)).ne')
  have hφ_deriv : ∀ s ∈ Ioo 0 θ, HasDerivAt φ
      ((plasmaK (P s) * pBar s ^ 2 + u s ^ 2) / (u s ^ 2 + pBar s ^ 2)) s := by
    intro s hs
    have ⟨hus, hvs⟩ := hrecon s hs.1.le
    change u s = r s * Real.sin (φ s) at hus
    change pBar s = r s * Real.cos (φ s) at hvs
    have hr_pos : 0 < r s := Real.sqrt_pos.2 (hpos_all s hs.1.le)
    have hsq : u s ^ 2 + pBar s ^ 2 = r s ^ 2 := by
      rw [hus, hvs]
      calc (r s * Real.sin (φ s)) ^ 2 + (r s * Real.cos (φ s)) ^ 2
          = r s ^ 2 * (Real.sin (φ s) ^ 2 + Real.cos (φ s) ^ 2) := by ring
        _ = r s ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    refine (hderiv s hs.1.le).congr_deriv ?_
    rw [hsq, hus, hvs]
    field_simp [hr_pos.ne']
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ
    (fun s hs ↦ (hderiv s hs.1).continuousAt.continuousWithinAt)
    hφ_deriv
    (hg_cont.intervalIntegrable_of_Icc hθ)
  simp only [pruferPhaseInt_apply, hint, hφ₀]
  ring

end

end

end Papers.arxiv_2510_16613
