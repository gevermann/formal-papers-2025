module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Gerasimov, Dmitry R. Lebedev,
   and Sergey V. Oblezin, "Global $GL_2$ Hecke-Baxter operator", arXiv:2507.09979 (v2),
   https://arxiv.org/abs/2507.09979. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09979.GL2ZDistGreen
public import Papers.arxiv_2507_09979.GL2ZDistLocalization

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Uniqueness of the $\mathrm{GL}_2(\mathbb{Z})$-Invariant Principal Series Distribution

This module completes the proof of Lemma 3.1 (Part 2, `\label{SphVect2}`) from Section 3 of
Anton A. Gerasimov, Dmitry R. Lebedev, and Sergey V. Oblezin,
*Global $\mathrm{GL}_2$ Hecke-Baxter operator* (`arXiv:2507.09979v2`): for spectral parameters
$\gamma_1, \gamma_2 \in \mathbb{C}$ with $\mathrm{Im}(\gamma_1 - \gamma_2) > 1$,

- `HeckeBaxter.gl2ZDist_unique`: every $\mathrm{GL}_2(\mathbb{Z})$-invariant finite-order
  tempered distribution $\Lambda$ on the smooth principal series $\mathcal{V}_\gamma^{(t)}$
  (`IsSmoothPrincipalSeries γ₁ γ₂`, bounded in $C^k(O_2(\mathbb{R}))$ for some $k \in \mathbb{N}$)
  is a unique complex scalar multiple of `gl2ZDist γ₁ γ₂`;
- `HeckeBaxter.gl2ZDist_unique_of_continuous`: order-$0$ companion for continuous functionals on
  $\mathrm{Ind}_B^{\mathrm{GL}_2(\mathbb{R})} \chi_\gamma^B$ bounded by the $O_2(\mathbb{R})$
  supremum norm.

All declarations are verified under standard Lean axioms.

## Main declarations

- `HeckeBaxter.gl2ZDist_unique`: full finite-order uniqueness on `IsSmoothPrincipalSeries γ₁ γ₂`
  for `1 < (γ₁ - γ₂).im`.
- `HeckeBaxter.gl2ZDist_unique_of_continuous`: order-$0$ companion on continuous vectors in the
  principal series for `1 < (γ₁ - γ₂).im`.
- `HeckeBaxter.gl2ZDist_unique_nonvacuous`: joint non-vacuity witness at `(3 * I, I)`.

## Source correspondence

- `HBGL2Qv2.tex` (`arXiv:2507.09979v2`):
  - Section 3, Lemma 3.1 Part 2 (`HBGL2Qv2.tex:1095-1107, 1119-1142`, `\label{SphVect2}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open Matrix MeasureTheory
open scoped Papers.arxiv_2507_09979.HeckeBaxter

/-! ### 1. Local Bruhat/Dirichlet bounds, partition of unity, and uniqueness -/

private abbrev IsPSAdd (γ₁ γ₂ : ℂ) (Λ : (GL (Fin 2) ℝ → ℂ) → ℂ) : Prop :=
  ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
    Continuous F₁ → IsInPrincipalSeries γ₁ γ₂ F₁ →
    Continuous F₂ → IsInPrincipalSeries γ₁ γ₂ F₂ →
    Λ (F₁ + F₂) = Λ F₁ + Λ F₂

private abbrev IsPSSmul (γ₁ γ₂ : ℂ) (Λ : (GL (Fin 2) ℝ → ℂ) → ℂ) : Prop :=
  ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
    Continuous F → IsInPrincipalSeries γ₁ γ₂ F → Λ (a • F) = a * Λ F

private abbrev IsPSO2Bound (γ₁ γ₂ : ℂ) (Λ : (GL (Fin 2) ℝ → ℂ) → ℂ) (C : ℝ) : Prop :=
  ∀ {F : GL (Fin 2) ℝ → ℂ}, Continuous F → IsInPrincipalSeries γ₁ γ₂ F → ∀ M : ℝ,
    (∀ k : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖F k‖ ≤ M) →
    ‖Λ F‖ ≤ C * M

private abbrev IsPSGL2ZInv (γ₁ γ₂ : ℂ) (Λ : (GL (Fin 2) ℝ → ℂ) → ℂ) : Prop :=
  ∀ {F : GL (Fin 2) ℝ → ℂ}, Continuous F → IsInPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
    Λ (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = Λ F

private lemma rowNorm_unipotent_mul_ratGammaR_le {Q : ℕ} (hQ : 0 < Q) {q : ℚ}
    (hq_den : q.den ≤ Q) {x : ℝ} (hx : |x - (q : ℝ)| < 1 / ((Q : ℝ) * (q.den : ℝ))) :
    rowNorm (unipotentGL2R x * ratGammaR q) ≤ 3 / (q.den : ℝ) := by
  obtain ⟨hγ00, hγ10, hl_nn, hl_lt, hdet⟩ := ratGamma_entries q
  set n : ℝ := (q.den : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr q.pos
  have hn_le_Q : n ≤ (Q : ℝ) := Nat.cast_le.mpr hq_den
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hinvQ_le : 1 / (Q : ℝ) ≤ 1 / n := one_div_le_one_div_of_le hn_pos hn_le_Q
  have hqn : (q : ℝ) = (q.num : ℝ) / n := Rat.cast_def q
  set l₀ : ℤ := (ratGamma q : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  set k₀ : ℤ := (ratGamma q : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  have he00 : ((unipotentGL2R x * ratGammaR q : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 0 = n * (x - (q : ℝ)) := by
    rw [ratGammaR_def, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      unipotentGL2R_coe]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    change (((ratGamma q : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ℝ) +
      x * (((ratGamma q : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) = n * (x - (q : ℝ))
    rw [hγ00, hγ10, Int.cast_neg, Int.cast_natCast, hqn]
    change -(q.num : ℝ) + x * n = n * (x - (q.num : ℝ) / n)
    field_simp [hn_pos.ne']; ring
  have he01 : ((unipotentGL2R x * ratGammaR q : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 1 / n + (l₀ : ℝ) * (x - (q : ℝ)) := by
    rw [ratGammaR_def, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      unipotentGL2R_coe]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    change (k₀ : ℝ) + x * (l₀ : ℝ) = 1 / n + (l₀ : ℝ) * (x - (q : ℝ))
    have hdetR : (k₀ : ℝ) * n + (l₀ : ℝ) * (q.num : ℝ) = 1 := by dsimp [n]; norm_cast
    rw [hqn]; field_simp [hn_pos.ne']; linear_combination hdetR
  have h00_le : |((unipotentGL2R x * ratGammaR q : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 0| ≤ 1 / n := by
    rw [he00, abs_mul, abs_of_pos hn_pos]
    calc n * |x - (q : ℝ)| ≤ n * (1 / ((Q : ℝ) * n)) :=
          mul_le_mul_of_nonneg_left hx.le hn_pos.le
      _ = 1 / (Q : ℝ) := by field_simp [hn_pos.ne', hQ_pos.ne']
      _ ≤ 1 / n := hinvQ_le
  have h01_le : |((unipotentGL2R x * ratGammaR q : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 1| ≤ 2 / n := by
    have hlR0 : (0 : ℝ) ≤ (l₀ : ℝ) := by exact_mod_cast hl_nn
    have hlR_le : (l₀ : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hl_lt.le
    rw [he01]
    calc |1 / n + (l₀ : ℝ) * (x - (q : ℝ))|
        ≤ |1 / n| + |(l₀ : ℝ) * (x - (q : ℝ))| := abs_add_le _ _
      _ = 1 / n + (l₀ : ℝ) * |x - (q : ℝ)| := by
          rw [abs_of_pos (one_div_pos.mpr hn_pos), abs_mul, abs_of_nonneg hlR0]
      _ ≤ 1 / n + n * (1 / ((Q : ℝ) * n)) :=
          add_le_add le_rfl (mul_le_mul hlR_le hx.le (abs_nonneg _) hn_pos.le)
      _ = 1 / n + 1 / (Q : ℝ) := by field_simp [hn_pos.ne', hQ_pos.ne']
      _ ≤ 1 / n + 1 / n := add_le_add le_rfl hinvQ_le
      _ = 2 / n := by ring
  rw [rowNorm_def]
  have hsq : ((unipotentGL2R x * ratGammaR q : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
      ((unipotentGL2R x * ratGammaR q : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 ≤ (3 / n) ^ 2 := by
    rw [← sq_abs (((unipotentGL2R x * ratGammaR q : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 0 0),
      ← sq_abs (((unipotentGL2R x * ratGammaR q : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 0 1)]
    calc |((unipotentGL2R x * ratGammaR q : GL (Fin 2) ℝ) :
            Matrix (Fin 2) (Fin 2) ℝ) 0 0| ^ 2 +
          |((unipotentGL2R x * ratGammaR q : GL (Fin 2) ℝ) :
            Matrix (Fin 2) (Fin 2) ℝ) 0 1| ^ 2
        ≤ (1 / n) ^ 2 + (2 / n) ^ 2 :=
          add_le_add (sq_le_sq' (by linarith [abs_nonneg (((unipotentGL2R x * ratGammaR q :
            GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0)]) h00_le)
            (sq_le_sq' (by linarith [abs_nonneg (((unipotentGL2R x * ratGammaR q :
              GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1)]) h01_le)
      _ = 5 / n ^ 2 := by ring
      _ ≤ (3 / n) ^ 2 := by rw [div_pow]; gcongr; norm_num
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma abs_det_gl2Z_map (γ : GL (Fin 2) ℤ) :
    |((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).det| = 1 := by
  have hmap : ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).det = (((γ : Matrix (Fin 2) (Fin 2) ℤ).det : ℤ) : ℝ) := by
    change ((Int.castRingHom ℝ).mapMatrix (γ : Matrix (Fin 2) (Fin 2) ℤ)).det = _
    rw [← RingHom.map_det]; rfl
  rw [hmap, ← Int.cast_abs]
  rcases Int.units_eq_one_or γ.det with h | h <;>
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using
      congrArg (fun u : ℤˣ ↦ ((|(u : ℤ)| : ℤ) : ℝ)) h

private lemma abs_det_orthogonal {k : Matrix (Fin 2) (Fin 2) ℝ}
    (hk : k ∈ Matrix.orthogonalGroup (Fin 2) ℝ) : |k.det| = 1 := by
  have h1 : k * k.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hk
  have hsq : k.det ^ 2 = 1 := by
    calc k.det ^ 2 = k.det * k.transpose.det := by rw [sq, Matrix.det_transpose]
      _ = (k * k.transpose).det := (Matrix.det_mul k k.transpose).symm
      _ = 1 := by rw [h1, Matrix.det_one]
  rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]

private lemma norm_sphericalInduced_ratGammaR_inv_le {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im)
    {Q : ℕ} (hQ : 0 < Q) {q : ℚ} (hq_den : q.den ≤ Q) {k : GL (Fin 2) ℝ}
    (hk : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
    (hin : inUpperSheet
      (Set.Ioo ((q : ℝ) - 1 / ((Q : ℝ) * (q.den : ℝ)))
        ((q : ℝ) + 1 / ((Q : ℝ) * (q.den : ℝ))))
      (k * (ratGammaR q)⁻¹)) :
    ‖sphericalInduced γ₁ γ₂ (k * (ratGammaR q)⁻¹)‖ ≤
      (3 : ℝ) ^ (1 + (γ₁ - γ₂).im) * (q.den : ℝ) ^ (-(1 + (γ₁ - γ₂).im)) := by
  rw [inUpperSheet_iff] at hin
  set σ : ℝ := (γ₁ - γ₂).im
  set g : GL (Fin 2) ℝ := k * (ratGammaR q)⁻¹
  obtain ⟨b, hb, hbg⟩ := eq_borel_mul_unipotent_of_zero_zero_ne_zero hin.1
  set x : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 / (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  have hx : |x - (q : ℝ)| < 1 / ((Q : ℝ) * (q.den : ℝ)) := abs_sub_lt_iff.mpr
    ⟨by linarith [hin.2.2], by linarith [hin.2.1]⟩
  have hk_eq : k = b * (unipotentGL2R x * ratGammaR q) := by
    calc k = g * ratGammaR q := by simp [g]
      _ = (b * unipotentGL2R x) * ratGammaR q := by rw [← hbg]
      _ = b * (unipotentGL2R x * ratGammaR q) := mul_assoc _ _ _
  have h1 : 1 = |(b : Matrix (Fin 2) (Fin 2) ℝ) 0 0| *
      rowNorm (unipotentGL2R x * ratGammaR q) := by
    rw [← rowNorm_orthogonal hk, hk_eq, rowNorm_borel_mul hb]
  have hmul_row : rowNorm g * rowNorm (unipotentGL2R x * ratGammaR q) =
      rowNorm (unipotentGL2R x) := by
    rw [hbg, rowNorm_borel_mul hb, mul_right_comm, ← h1, one_mul]
  have hux : 1 ≤ rowNorm (unipotentGL2R x) := by
    rw [rowNorm_def, unipotentGL2R_coe]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]
    exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg x])
  have hn_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have hr_le := rowNorm_unipotent_mul_ratGammaR_le hQ hq_den hx
  have hr_pos : 0 < rowNorm (unipotentGL2R x * ratGammaR q) := rowNorm_pos _
  have hrg_ge : (q.den : ℝ) / 3 ≤ rowNorm g := by
    calc (q.den : ℝ) / 3 = (3 / (q.den : ℝ))⁻¹ := by field_simp
      _ ≤ (rowNorm (unipotentGL2R x * ratGammaR q))⁻¹ := inv_anti₀ hr_pos hr_le
      _ ≤ rowNorm (unipotentGL2R x) / rowNorm (unipotentGL2R x * ratGammaR q) := by
          rw [← one_div]; exact div_le_div_of_nonneg_right hux hr_pos.le
      _ = rowNorm g := by rw [← hmul_row, mul_div_cancel_right₀ _ hr_pos.ne']
  have hdet_g : |(g : Matrix (Fin 2) (Fin 2) ℝ).det| = 1 := by
    rw [show g = k * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (ratGamma q)⁻¹ from by
      simp [g, ratGammaR_def, map_inv], Units.val_mul, Matrix.det_mul, abs_mul,
      abs_det_orthogonal hk, abs_det_gl2Z_map, mul_one]
  have hsq_eq : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
      (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 = rowNorm g ^ 2 := by
    rw [rowNorm_def, Real.sq_sqrt (row_sq_sum_pos g).le]
  rw [norm_sphericalInduced, hdet_g, Real.one_rpow, one_mul, hsq_eq,
    ← Real.rpow_natCast (rowNorm g) 2, ← Real.rpow_mul (rowNorm_pos g).le, Nat.cast_ofNat,
    show (2 : ℝ) * (-(1 + σ) / 2) = -(1 + σ) by ring]
  have hσ_pos : 0 < 1 + σ := by linarith
  calc rowNorm g ^ (-(1 + σ))
      ≤ ((q.den : ℝ) / 3) ^ (-(1 + σ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hrg_ge (by linarith)
    _ = ((q.den : ℝ) ^ (-(1 + σ))) / ((3 : ℝ) ^ (-(1 + σ))) :=
        Real.div_rpow hn_pos.le (by positivity) _
    _ = (3 : ℝ) ^ (1 + σ) * (q.den : ℝ) ^ (-(1 + σ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), div_inv_eq_mul,
          mul_comm]

private lemma rat_cell_nu_bound {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im)
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ} (hν_inv : IsPSGL2ZInv γ₁ γ₂ ν)
    {Cν : ℝ} (hbd : IsPSO2Bound γ₁ γ₂ ν Cν)
    {Q : ℕ} (hQ : 0 < Q) {q : ℚ} (hq_den : q.den ≤ Q)
    {G : GL (Fin 2) ℝ → ℂ} (hGc : Continuous G) (hGp : IsInPrincipalSeries γ₁ γ₂ G)
    (hG_supp : ∀ g : GL (Fin 2) ℝ,
      ¬ inUpperSheet (Set.Ioo ((q : ℝ) - 1 / ((Q : ℝ) * (q.den : ℝ)))
        ((q : ℝ) + 1 / ((Q : ℝ) * (q.den : ℝ)))) g → G g = 0)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ k : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖G k‖ ≤ M) :
    ‖ν G‖ ≤ Cν * ((3 : ℝ) ^ (1 + (γ₁ - γ₂).im) * (q.den : ℝ) ^ (-(1 + (γ₁ - γ₂).im)) * M) := by
  let γqR : GL (Fin 2) ℝ := ratGammaR q
  let G' : GL (Fin 2) ℝ → ℂ := fun g ↦ G (g * γqR⁻¹)
  have hG'c : Continuous G' := hGc.comp (continuous_id.mul continuous_const)
  have hG'p : IsInPrincipalSeries γ₁ γ₂ G' := isInPrincipalSeries_right_mul γ₁ γ₂ hGp γqR⁻¹
  have hν_eq : ν G = ν G' := by
    have hinv := hν_inv hG'c hG'p (ratGamma q)
    change ν (fun g ↦ G' (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (ratGamma q))) =
      ν G' at hinv
    rw [← ratGammaR_def q] at hinv
    rwa [show (fun g ↦ G' (g * γqR)) = G by ext g; simp [G']] at hinv
  have hG'_o2 : ∀ k : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ →
      ‖G' k‖ ≤ (3 : ℝ) ^ (1 + (γ₁ - γ₂).im) * (q.den : ℝ) ^ (-(1 + (γ₁ - γ₂).im)) * M :=
    fun k hk ↦ by
    by_cases hin : inUpperSheet
        (Set.Ioo ((q : ℝ) - 1 / ((Q : ℝ) * (q.den : ℝ)))
          ((q : ℝ) + 1 / ((Q : ℝ) * (q.den : ℝ))))
        (k * γqR⁻¹)
    · rw [show G' k = G (k * γqR⁻¹) from rfl,
        eq_sphericalInduced_mul_iwasawaO2 γ₁ γ₂ hGp (k * γqR⁻¹), norm_mul]
      exact mul_le_mul (norm_sphericalInduced_ratGammaR_inv_le hγ hQ hq_den hk hin)
        (hM _ (iwasawaO2_mem _)) (norm_nonneg _) (by positivity)
    · rw [show G' k = G (k * γqR⁻¹) from rfl, hG_supp _ hin, norm_zero]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hM0
  rw [hν_eq]
  exact hbd hG'c hG'p _ hG'_o2

private def ratBallSet (B : ℝ) (N : ℕ) : Finset ℚ := by
  classical
  exact (((Finset.Icc 1 N).sigma fun n ↦
      Finset.Icc (-Int.ceil ((B + 1) * (n : ℝ))) (Int.ceil ((B + 1) * (n : ℝ)))).image
    fun p ↦ (p.2 : ℚ) / (p.1 : ℚ)).filter
    (fun q : ℚ ↦ |(q : ℝ)| ≤ B + 1 ∧ q.den ≤ N)

private lemma mem_ratBallSet_of_le {B : ℝ} {N : ℕ} {q : ℚ}
    (hqB : |(q : ℝ)| ≤ B + 1) (hqN : q.den ≤ N) : q ∈ ratBallSet B N := by
  classical
  rw [ratBallSet, Finset.mem_filter, Finset.mem_image]
  refine ⟨⟨⟨q.den, q.num⟩, ?_, ?_⟩, hqB, hqN⟩
  · rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨q.pos, hqN⟩, ?_⟩
    have hmul : |(q.num : ℝ)| ≤ (B + 1) * (q.den : ℝ) := by
      have hn : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
      have hq : (q.num : ℝ) = (q : ℝ) * (q.den : ℝ) := by
        rw [Rat.cast_def, div_mul_cancel₀ _ hn.ne']
      rw [hq, abs_mul, abs_of_pos hn]
      exact mul_le_mul_of_nonneg_right hqB hn.le
    have hceil : ((Int.ceil ((B + 1) * (q.den : ℝ)) : ℤ) : ℝ) ≥ (B + 1) * (q.den : ℝ) :=
      Int.le_ceil _
    rw [abs_le] at hmul
    exact ⟨by exact_mod_cast (by linarith : -(Int.ceil ((B + 1) * (q.den : ℝ)) : ℝ) ≤ q.num),
      by exact_mod_cast (by linarith : (q.num : ℝ) ≤ Int.ceil ((B + 1) * (q.den : ℝ)))⟩
  · simp [Rat.num_div_den]

private lemma sum_ratBallSet_filter_rpow_le {B σ : ℝ} (hB : 0 ≤ B) {N₀ Q : ℕ} :
    ∑ q ∈ (ratBallSet B Q).filter (fun q : ℚ ↦ N₀ < q.den),
        (q.den : ℝ) ^ (-(1 + σ)) ≤
      (2 * B + 5) * ∑ n ∈ Finset.Icc (N₀ + 1) Q, ((n : ℝ) ^ σ)⁻¹ := by
  classical
  let J := (ratBallSet B Q).filter (fun q : ℚ ↦ N₀ < q.den)
  let K : ℕ → ℤ := fun n ↦ Int.ceil ((B + 1) * (n : ℝ))
  let T := (Finset.Icc (N₀ + 1) Q).sigma fun n ↦ Finset.Icc (-K n) (K n)
  let emb : ℚ → (Σ _ : ℕ, ℤ) := fun q ↦ ⟨q.den, q.num⟩
  have hemb_inj : Function.Injective emb := fun q₁ q₂ h ↦ by
    have hd : q₁.den = q₂.den := congrArg Sigma.fst h
    have hn : q₁.num = q₂.num := by
      have := congrArg (fun p : Σ _ : ℕ, ℤ ↦ p.2) h
      simpa [emb] using this
    rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂, hd, hn]
  have hsub : J.image emb ⊆ T := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨q, hqJ, rfl⟩ := hp
    rw [Finset.mem_filter, ratBallSet, Finset.mem_filter] at hqJ
    obtain ⟨⟨_, hqB, hqQ⟩, hqN₀⟩ := hqJ
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨by dsimp [emb]; exact ⟨hqN₀, hqQ⟩, ?_⟩
    have hmul : |(q.num : ℝ)| ≤ (B + 1) * (q.den : ℝ) := by
      have hn : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
      have hq : (q.num : ℝ) = (q : ℝ) * (q.den : ℝ) := by
        rw [Rat.cast_def, div_mul_cancel₀ _ hn.ne']
      rw [hq, abs_mul, abs_of_pos hn]
      exact mul_le_mul_of_nonneg_right hqB hn.le
    have hceil : (K q.den : ℝ) ≥ (B + 1) * (q.den : ℝ) := Int.le_ceil _
    rw [abs_le] at hmul
    exact ⟨by exact_mod_cast (by linarith : -(K q.den : ℝ) ≤ q.num),
      by exact_mod_cast (by linarith : (q.num : ℝ) ≤ (K q.den : ℝ))⟩
  calc ∑ q ∈ J, (q.den : ℝ) ^ (-(1 + σ))
      = ∑ p ∈ J.image emb, (p.1 : ℝ) ^ (-(1 + σ)) := by
        rw [Finset.sum_image (fun x _ y _ h ↦ hemb_inj h)]
    _ ≤ ∑ p ∈ T, (p.1 : ℝ) ^ (-(1 + σ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ = ∑ n ∈ Finset.Icc (N₀ + 1) Q,
          ∑ _ ∈ Finset.Icc (-K n) (K n), (n : ℝ) ^ (-(1 + σ)) := Finset.sum_sigma _ _ _
    _ ≤ ∑ n ∈ Finset.Icc (N₀ + 1) Q, (2 * B + 5) * ((n : ℝ) ^ σ)⁻¹ := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn1 : 1 ≤ n := by rw [Finset.mem_Icc] at hn; omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hK0 : 0 ≤ K n := Int.ceil_nonneg (by positivity)
        have hcard : ((Finset.Icc (-K n) (K n)).card : ℝ) ≤ (2 * B + 5) * (n : ℝ) := by
          have h1 : ((Finset.Icc (-K n) (K n)).card : ℤ) = 2 * K n + 1 := by
            rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
          have hcardR : ((Finset.Icc (-K n) (K n)).card : ℝ) = 2 * (K n : ℝ) + 1 := by
            exact_mod_cast h1
          have hceil_lt : (K n : ℝ) < (B + 1) * (n : ℝ) + 1 := Int.ceil_lt_add_one _
          have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          nlinarith
        rw [Finset.sum_const, nsmul_eq_mul]
        calc ((Finset.Icc (-K n) (K n)).card : ℝ) * (n : ℝ) ^ (-(1 + σ))
            ≤ ((2 * B + 5) * (n : ℝ)) * (n : ℝ) ^ (-(1 + σ)) :=
              mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hn_pos.le _)
          _ = (2 * B + 5) * ((n : ℝ) * (n : ℝ) ^ (-(1 + σ))) := by ring
          _ = (2 * B + 5) * ((n : ℝ) ^ σ)⁻¹ := by
              congr 1
              nth_rw 1 [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_pos, show (1 : ℝ) + -(1 + σ) = -σ by ring,
                Real.rpow_neg hn_pos.le]
    _ = (2 * B + 5) * ∑ n ∈ Finset.Icc (N₀ + 1) Q, ((n : ℝ) ^ σ)⁻¹ :=
        (Finset.mul_sum _ _ _).symm

private def tent (c ρ x : ℝ) : ℝ := max 0 (1 - |x - c| / ρ)

private lemma continuous_tent (c ρ : ℝ) : Continuous (tent c ρ) :=
  continuous_const.max (continuous_const.sub ((continuous_abs.comp (continuous_id.sub
    continuous_const)).div_const ρ))

private lemma tent_nonneg (c ρ x : ℝ) : 0 ≤ tent c ρ x := le_max_left _ _

private lemma tent_eq_zero_of_not_mem {c ρ x : ℝ} (hρ : 0 < ρ)
    (hx : x ∉ Set.Ioo (c - ρ) (c + ρ)) : tent c ρ x = 0 := by
  have hle : ρ ≤ |x - c| := by
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with h1 | h2
    · exact le_abs.mpr (Or.inr (by linarith))
    · exact le_abs.mpr (Or.inl (by linarith))
  have h1 : 1 ≤ |x - c| / ρ := (one_le_div hρ).mpr hle
  rw [tent, max_eq_left (by linarith)]

private lemma tent_pos_of_mem {c ρ x : ℝ} (hρ : 0 < ρ)
    (hx : x ∈ Set.Ioo (c - ρ) (c + ρ)) : 0 < tent c ρ x := by
  have hlt : |x - c| < ρ := abs_sub_lt_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1 : |x - c| / ρ < 1 := (div_lt_one hρ).mpr hlt
  exact lt_max_of_lt_right (by linarith)

private def pouDenom (B : ℝ) {ι : Type*} (s : Finset ι) (c ρ : ι → ℝ) (x : ℝ) : ℝ :=
  max 0 (|x| - B) + ∑ i ∈ s, tent (c i) (ρ i) x

private lemma continuous_pouDenom (B : ℝ) {ι : Type*} (s : Finset ι) (c ρ : ι → ℝ) :
    Continuous (pouDenom B s c ρ) := by
  classical
  have hsum : Continuous (fun x : ℝ ↦ ∑ i ∈ s, tent (c i) (ρ i) x) := by
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ)))
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((continuous_tent (c a) (ρ a)).add ih).congr fun _ ↦ rfl
  exact (continuous_const.max (continuous_abs.sub continuous_const)).add hsum

private lemma pouDenom_pos {B : ℝ} {ι : Type*} (s : Finset ι) (c ρ : ι → ℝ)
    (hρ : ∀ i ∈ s, 0 < ρ i)
    (hcov : ∀ x ∈ Set.Icc (-B) B, ∃ i ∈ s, x ∈ Set.Ioo (c i - ρ i) (c i + ρ i))
    (x : ℝ) : 0 < pouDenom B s c ρ x := by
  by_cases hx : |x| ≤ B
  · obtain ⟨i, hi, hix⟩ := hcov x (abs_le.mp hx)
    have hsum_pos : 0 < ∑ j ∈ s, tent (c j) (ρ j) x :=
      Finset.sum_pos' (fun j _ ↦ tent_nonneg (c j) (ρ j) x)
        ⟨i, hi, tent_pos_of_mem (hρ i hi) hix⟩
    have h0 : 0 ≤ max 0 (|x| - B) := le_max_left _ _
    linarith [show pouDenom B s c ρ x = max 0 (|x| - B) + ∑ j ∈ s, tent (c j) (ρ j) x from rfl]
  · have hlt : B < |x| := not_le.mp hx
    have hmax : 0 < max 0 (|x| - B) := lt_max_of_lt_right (by linarith)
    have hsum_nn : 0 ≤ ∑ j ∈ s, tent (c j) (ρ j) x :=
      Finset.sum_nonneg fun j _ ↦ tent_nonneg (c j) (ρ j) x
    linarith [show pouDenom B s c ρ x = max 0 (|x| - B) + ∑ j ∈ s, tent (c j) (ρ j) x from rfl]

private def pou (B : ℝ) {ι : Type*} (s : Finset ι) (c ρ : ι → ℝ) (i : ι) (x : ℝ) : ℝ :=
  tent (c i) (ρ i) x / pouDenom B s c ρ x

private lemma continuous_pou (B : ℝ) {ι : Type*} (s : Finset ι) (c ρ : ι → ℝ)
    (hρ : ∀ i ∈ s, 0 < ρ i)
    (hcov : ∀ x ∈ Set.Icc (-B) B, ∃ i ∈ s, x ∈ Set.Ioo (c i - ρ i) (c i + ρ i))
    (i : ι) : Continuous (pou B s c ρ i) :=
  (continuous_tent (c i) (ρ i)).div (continuous_pouDenom B s c ρ)
    fun x ↦ (pouDenom_pos s c ρ hρ hcov x).ne'

private lemma pou_nonneg (B : ℝ) {ι : Type*} (s : Finset ι) (c ρ : ι → ℝ)
    (hρ : ∀ i ∈ s, 0 < ρ i)
    (hcov : ∀ x ∈ Set.Icc (-B) B, ∃ i ∈ s, x ∈ Set.Ioo (c i - ρ i) (c i + ρ i))
    (i : ι) (x : ℝ) : 0 ≤ pou B s c ρ i x :=
  div_nonneg (tent_nonneg _ _ _) (pouDenom_pos s c ρ hρ hcov x).le

private lemma pou_le_one (B : ℝ) {ι : Type*} (s : Finset ι) (c ρ : ι → ℝ)
    (hρ : ∀ i ∈ s, 0 < ρ i)
    (hcov : ∀ x ∈ Set.Icc (-B) B, ∃ i ∈ s, x ∈ Set.Ioo (c i - ρ i) (c i + ρ i))
    {i : ι} (hi : i ∈ s) (x : ℝ) : pou B s c ρ i x ≤ 1 := by
  have hden := pouDenom_pos s c ρ hρ hcov x
  rw [pou, div_le_one hden]
  have hle_sum : tent (c i) (ρ i) x ≤ ∑ j ∈ s, tent (c j) (ρ j) x :=
    Finset.single_le_sum (fun j _ ↦ tent_nonneg (c j) (ρ j) x) hi
  linarith [le_max_left (0 : ℝ) (|x| - B),
    show pouDenom B s c ρ x = max 0 (|x| - B) + ∑ j ∈ s, tent (c j) (ρ j) x from rfl]

private lemma pou_eq_zero_of_not_mem (B : ℝ) {ι : Type*} (s : Finset ι) (c ρ : ι → ℝ)
    {i : ι} (hρi : 0 < ρ i) {x : ℝ} (hx : x ∉ Set.Ioo (c i - ρ i) (c i + ρ i)) :
    pou B s c ρ i x = 0 := by
  simp [pou, tent_eq_zero_of_not_mem hρi hx]

private lemma sum_pou_eq_one {B : ℝ} {ι : Type*} (s : Finset ι) (c ρ : ι → ℝ)
    (hρ : ∀ i ∈ s, 0 < ρ i)
    (hcov : ∀ x ∈ Set.Icc (-B) B, ∃ i ∈ s, x ∈ Set.Ioo (c i - ρ i) (c i + ρ i))
    {x : ℝ} (hx : x ∈ Set.Icc (-B) B) :
    ∑ i ∈ s, pou B s c ρ i x = 1 := by
  have hden_eq : pouDenom B s c ρ x = ∑ i ∈ s, tent (c i) (ρ i) x := by
    have hxabs : |x| - B ≤ 0 := by linarith [abs_le.mpr hx]
    simp [pouDenom, max_eq_left hxabs]
  have hden_pos := pouDenom_pos s c ρ hρ hcov x
  simp_rw [pou, ← Finset.sum_div, ← hden_eq]
  exact div_self hden_pos.ne'

private def glPou (f : ℝ → ℝ) (g : GL (Fin 2) ℝ) : ℝ :=
  if (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 then 0
  else f ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 / (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)

private lemma continuous_glPou {f : ℝ → ℝ} (hf : Continuous f)
    {R : ℝ} (hR : ∀ x : ℝ, R ≤ |x| → f x = 0) : Continuous (glPou f) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  by_cases hg0 : (g₀ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0
  · set R₁ : ℝ := max R 1
    have hR₁ : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hR₁_van : ∀ x : ℝ, R₁ ≤ |x| → f x = 0 := fun x hx ↦
      hR x ((le_max_left R 1).trans hx)
    have hg01_ne : (g₀ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ≠ 0 := fun h1 ↦ by
      have hpos := row_sq_sum_pos g₀; rw [hg0, h1] at hpos; norm_num at hpos
    set c : ℝ := |(g₀ : Matrix (Fin 2) (Fin 2) ℝ) 0 1|
    have hc : 0 < c := abs_pos.mpr hg01_ne
    let U : Set (GL (Fin 2) ℝ) :=
      { g | |(g : Matrix (Fin 2) (Fin 2) ℝ) 0 0| < c / (2 * R₁) } ∩
        { g | c / 2 < |(g : Matrix (Fin 2) (Fin 2) ℝ) 0 1| }
    have hU_open : IsOpen U :=
      (isOpen_Iio.preimage (continuous_abs.comp (gl2R_entry_continuous 0 0))).inter
        (isOpen_Ioi.preimage (continuous_abs.comp (gl2R_entry_continuous 0 1)))
    have hg0_U : g₀ ∈ U := by
      refine ⟨?_, ?_⟩
      · change |(g₀ : Matrix (Fin 2) (Fin 2) ℝ) 0 0| < c / (2 * R₁)
        rw [hg0, abs_zero]; positivity
      · change c / 2 < |(g₀ : Matrix (Fin 2) (Fin 2) ℝ) 0 1|
        change c / 2 < c; linarith
    have hev : glPou f =ᶠ[nhds g₀] (fun _ : GL (Fin 2) ℝ ↦ (0 : ℝ)) := by
      filter_upwards [hU_open.mem_nhds hg0_U] with g hgU
      by_cases hg00 : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0
      · simp [glPou, hg00]
      · have h00_lt : |(g : Matrix (Fin 2) (Fin 2) ℝ) 0 0| < c / (2 * R₁) := hgU.1
        have h01_gt : c / 2 < |(g : Matrix (Fin 2) (Fin 2) ℝ) 0 1| := hgU.2
        have hr_le : R₁ ≤ |(g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 /
            (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0| := by
          rw [abs_div, le_div_iff₀ (abs_pos.mpr hg00)]
          have h1 : R₁ * |(g : Matrix (Fin 2) (Fin 2) ℝ) 0 0| < R₁ * (c / (2 * R₁)) :=
            mul_lt_mul_of_pos_left h00_lt hR₁
          have h2 : R₁ * (c / (2 * R₁)) = c / 2 := by field_simp [hR₁.ne']
          linarith
        simp [glPou, hg00, hR₁_van _ hr_le]
    exact (continuousAt_congr hev).mpr continuousAt_const
  · have hev : glPou f =ᶠ[nhds g₀] fun g ↦
        f ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 / (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) := by
      filter_upwards [(isOpen_ne.preimage (gl2R_entry_continuous 0 0)).mem_nhds hg0] with g hg
      rw [glPou]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hg
    exact (continuousAt_congr hev).mpr <|
      (hf.continuousAt).comp ((gl2R_entry_continuous 0 1).continuousAt.div
        (gl2R_entry_continuous 0 0).continuousAt hg0)

private lemma glPou_borel_mul (f : ℝ → ℝ) {b : GL (Fin 2) ℝ}
    (hb : (b : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0) (g : GL (Fin 2) ℝ) :
    glPou f (b * g) = glPou f g := by
  obtain ⟨h00, h01⟩ := borel_mul_row0 hb g
  have hb00 := borel_zero_zero_ne_zero hb
  simp only [glPou, h00, h01, mul_eq_zero, hb00, false_or]
  split_ifs with hg0
  · rfl
  · rw [mul_div_mul_left _ _ hb00]

private lemma glPou_pou_vanish {B : ℝ} {ι : Type*} (s : Finset ι) (c ρ : ι → ℝ)
    {i : ι} (hρi : 0 < ρ i) {g : GL (Fin 2) ℝ}
    (hg : ¬ inUpperSheet (Set.Ioo (c i - ρ i) (c i + ρ i)) g) :
    glPou (pou B s c ρ i) g = 0 := by
  by_cases hg0 : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0
  · simp [glPou, hg0]
  · simp only [inUpperSheet_iff, hg0, ne_eq, not_false_eq_true, true_and] at hg
    simp [glPou, hg0, pou_eq_zero_of_not_mem B s c ρ hρi hg]

private lemma glPou_pou_sum_eq_one {B : ℝ} {ι : Type*} (s : Finset ι) (c ρ : ι → ℝ)
    (hρ : ∀ i ∈ s, 0 < ρ i)
    (hcov : ∀ x ∈ Set.Icc (-B) B, ∃ i ∈ s, x ∈ Set.Ioo (c i - ρ i) (c i + ρ i))
    {g : GL (Fin 2) ℝ} (hg : inUpperSheet (Set.Icc (-B) B) g) :
    ∑ i ∈ s, glPou (pou B s c ρ i) g = 1 := by
  rw [inUpperSheet_iff] at hg
  simp only [glPou, hg.1, ↓reduceIte]
  exact sum_pou_eq_one s c ρ hρ hcov hg.2

/-- **Uniqueness of the $\mathrm{GL}_2(\mathbb{Z})$-invariant distribution (Lemma 3.1, Part 2,
`\label{SphVect2}`)**: for `1 < (γ₁ - γ₂).im`, every `GL₂(ℤ)`-invariant linear functional `Λ` on
continuous functions in `Ind_B^{GL₂(ℝ)} χ_γ^B` bounded by the `O₂(ℝ)` supremum norm is a unique
complex scalar multiple of `gl2ZDist γ₁ γ₂`. -/
theorem gl2ZDist_unique_of_continuous {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im)
    (Λ : (GL (Fin 2) ℝ → ℂ) → ℂ)
    (hΛ_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      Continuous F₁ → IsInPrincipalSeries γ₁ γ₂ F₁ →
      Continuous F₂ → IsInPrincipalSeries γ₁ γ₂ F₂ → Λ (F₁ + F₂) = Λ F₁ + Λ F₂)
    (hΛ_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      Continuous F → IsInPrincipalSeries γ₁ γ₂ F → Λ (a • F) = a * Λ F)
    (hΛ_bound : ∃ C : ℝ, ∀ {F : GL (Fin 2) ℝ → ℂ},
      Continuous F → IsInPrincipalSeries γ₁ γ₂ F → ∀ M : ℝ,
      (∀ k : GL (Fin 2) ℝ,
        (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖F k‖ ≤ M) →
      ‖Λ F‖ ≤ C * M)
    (hΛ_inv : ∀ {F : GL (Fin 2) ℝ → ℂ},
      Continuous F → IsInPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
      Λ (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = Λ F) :
    ∃! c : ℂ, ∀ {F : GL (Fin 2) ℝ → ℂ}, Continuous F →
      ∀ (hF_ps : IsInPrincipalSeries γ₁ γ₂ F), Λ F = c * gl2ZDist γ₁ γ₂ F hF_ps := by
  classical
  obtain ⟨C₀, hC₀⟩ := hΛ_bound
  have hΛ_bd : IsPSO2Bound γ₁ γ₂ Λ (max C₀ 0) := fun {F} hFc hFp M hM ↦ by
    by_cases hM0 : 0 ≤ M
    · exact (hC₀ hFc hFp M hM).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0)
    · exfalso
      have h1 := hM 1 (Matrix.mem_orthogonalGroup_iff _ _ |>.mpr (by simp))
      linarith [norm_nonneg (F 1)]
  obtain ⟨c, hc_lim⟩ := exists_tendsto_cuspBump hΛ_add hΛ_smul hΛ_bd
  refine ⟨c, ?_, ?_⟩
  · let ν : (GL (Fin 2) ℝ → ℂ) → ℂ := fun F ↦
      if h : IsInPrincipalSeries γ₁ γ₂ F then Λ F - c * gl2ZDist γ₁ γ₂ F h else 0
    have hν_apply : ∀ {F : GL (Fin 2) ℝ → ℂ} (hFp : IsInPrincipalSeries γ₁ γ₂ F),
        ν F = Λ F - c * gl2ZDist γ₁ γ₂ F hFp := fun {F} hFp ↦ by simp [ν, hFp]
    have hν_add : IsPSAdd γ₁ γ₂ ν := fun {F₁ F₂} h1c h1p h2c h2p ↦ by
      rw [hν_apply (isInPrincipalSeries_add h1p h2p), hν_apply h1p, hν_apply h2p,
        hΛ_add h1c h1p h2c h2p, gl2ZDist_add hγ h1c h1p h2c h2p]
      ring
    have hν_smul : IsPSSmul γ₁ γ₂ ν := fun a {F} hFc hFp ↦ by
      rw [hν_apply (isInPrincipalSeries_smul a hFp), hν_apply hFp,
        hΛ_smul a hFc hFp, gl2ZDist_smul a hFp]
      ring
    obtain ⟨C_d, hC_d0, hC_d⟩ := gl2ZDist_o2_bound hγ
    set Cν : ℝ := max C₀ 0 + ‖c‖ * C_d
    have hCν0 : 0 ≤ Cν := add_nonneg (le_max_right _ _) (mul_nonneg (norm_nonneg _) hC_d0)
    have hν_bd : IsPSO2Bound γ₁ γ₂ ν Cν := fun {F} hFc hFp M hM ↦ by
      rw [hν_apply hFp]
      calc ‖Λ F - c * gl2ZDist γ₁ γ₂ F hFp‖
          ≤ ‖Λ F‖ + ‖c * gl2ZDist γ₁ γ₂ F hFp‖ := norm_sub_le _ _
        _ = ‖Λ F‖ + ‖c‖ * ‖gl2ZDist γ₁ γ₂ F hFp‖ := by rw [norm_mul]
        _ ≤ max C₀ 0 * M + ‖c‖ * (C_d * M) :=
            add_le_add (hΛ_bd hFc hFp M hM)
              (mul_le_mul_of_nonneg_left (hC_d hFc hFp M hM) (norm_nonneg _))
        _ = Cν * M := by dsimp [Cν]; ring
    have hν_inv : IsPSGL2ZInv γ₁ γ₂ ν := fun {F} hFc hFp γ ↦ by
      have hFp' := isInPrincipalSeries_right_mul γ₁ γ₂ hFp
        (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)
      rw [hν_apply hFp', hν_apply hFp, hΛ_inv hFc hFp γ, gl2ZDist_right_mul γ₁ γ₂ hFp γ]
    have hν_cusp : Filter.Tendsto (fun r : ℝ ↦ ν (cuspBump γ₁ γ₂ r)) Filter.atTop (nhds 0) := by
      have heq : (fun r : ℝ ↦ ν (cuspBump γ₁ γ₂ r)) = fun r : ℝ ↦
          Λ (cuspBump γ₁ γ₂ r) -
            c * gl2ZDist γ₁ γ₂ (cuspBump γ₁ γ₂ r) (isInPrincipalSeries_cuspBump γ₁ γ₂ r) :=
        funext fun r ↦ hν_apply (isInPrincipalSeries_cuspBump γ₁ γ₂ r)
      rw [heq]
      simpa only [mul_one, sub_self] using
        hc_lim.sub ((tendsto_const_nhds (x := c)).mul (tendsto_gl2ZDist_cuspBump hγ))
    have hdelta := exists_delta_cusp_bound hν_add hν_smul hCν0 hν_bd hν_cusp
    intro F hFc hFp
    suffices h0 : ν F = 0 by
      rw [hν_apply hFp] at h0; exact sub_eq_zero.mp h0
    obtain ⟨M, hM0, hM⟩ := exists_o2_sup_bound hFc
    suffices hbound : ∀ ε > 0, ‖ν F‖ ≤ ε * M by
      by_contra hne
      have hpos : 0 < ‖ν F‖ := norm_pos_iff.mpr hne
      have hε : 0 < ‖ν F‖ / (2 * (M + 1)) := by positivity
      have hle := hbound _ hε
      have hlt : (‖ν F‖ / (2 * (M + 1))) * M < ‖ν F‖ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    intro ε hε
    obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := hdelta (ε / 3) (by positivity)
    let φ₀ : GL (Fin 2) ℝ → ℝ := fun g ↦ flatBump ((2 / δ₀) * uCoord g)
    let F_cusp : GL (Fin 2) ℝ → ℂ := fun g ↦ ((φ₀ g : ℝ) : ℂ) * F g
    let F_body : GL (Fin 2) ℝ → ℂ := fun g ↦ ((1 - φ₀ g : ℝ) : ℂ) * F g
    have hφ₀_cont : Continuous φ₀ :=
      continuous_flatBump.comp (continuous_const.mul continuous_uCoord)
    have hFc_cusp : Continuous F_cusp := (Complex.continuous_ofReal.comp hφ₀_cont).mul hFc
    have hFp_cusp : IsInPrincipalSeries γ₁ γ₂ F_cusp :=
      isInPrincipalSeries_smul_real φ₀ (fun b hb g ↦ by simp [φ₀, uCoord_borel_mul hb]) hFp
    have hFc_body : Continuous F_body :=
      (Complex.continuous_ofReal.comp (continuous_const.sub hφ₀_cont)).mul hFc
    have hFp_body : IsInPrincipalSeries γ₁ γ₂ F_body :=
      isInPrincipalSeries_smul_real (fun g ↦ 1 - φ₀ g)
        (fun b hb g ↦ by simp [φ₀, uCoord_borel_mul hb]) hFp
    have hF_split : F = F_cusp + F_body := by
      ext g; simp only [F_cusp, F_body, Pi.add_apply]; push_cast; ring
    have hF_cusp_supp : ∀ g : GL (Fin 2) ℝ, δ₀ ≤ uCoord g → F_cusp g = 0 := fun g hg ↦ by
      have h2 : 2 ≤ (2 / δ₀) * uCoord g := by
        calc (2 : ℝ) = (2 / δ₀) * δ₀ := by field_simp [hδ₀.ne']
          _ ≤ (2 / δ₀) * uCoord g := mul_le_mul_of_nonneg_left hg (by positivity)
      simp [F_cusp, φ₀, flatBump_eq_zero_of_two_le h2]
    have hF_cusp_o2 : ∀ k : GL (Fin 2) ℝ,
        (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖F_cusp k‖ ≤ M :=
      fun k hk ↦ by
      rw [show F_cusp k = ((φ₀ k : ℝ) : ℂ) * F k from rfl, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (flatBump_nonneg _)]
      exact (mul_le_mul (flatBump_le_one _) (hM k hk) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have hν_cusp_le : ‖ν F_cusp‖ ≤ (ε / 3) * M :=
      hδ₀_spec hFc_cusp hFp_cusp hF_cusp_supp M hM0 hF_cusp_o2
    have hF_body_o2 : ∀ k : GL (Fin 2) ℝ,
        (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖F_body k‖ ≤ M :=
      fun k hk ↦ by
      have h1f : |1 - φ₀ k| ≤ 1 := by
        have := flatBump_nonneg ((2 / δ₀) * uCoord k); have := flatBump_le_one ((2 / δ₀) * uCoord k)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [show F_body k = ((1 - φ₀ k : ℝ) : ℂ) * F k from rfl, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact (mul_le_mul h1f (hM k hk) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    set B : ℝ := max 1 (2 / δ₀)
    have hB0 : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
    have hF_body_supp : ∀ g : GL (Fin 2) ℝ,
        ¬ inUpperSheet (Set.Icc (-B) B) g → F_body g = 0 := fun g hg ↦ by
      by_cases hu : uCoord g ≤ δ₀ / 2
      · have hle1 : (2 / δ₀) * uCoord g ≤ 1 := by
          calc (2 / δ₀) * uCoord g ≤ (2 / δ₀) * (δ₀ / 2) :=
                mul_le_mul_of_nonneg_left hu (by positivity)
            _ = 1 := by field_simp [hδ₀.ne']
        simp [F_body, φ₀, flatBump_eq_one_of_le_one hle1]
      · exfalso
        have hu_gt : δ₀ / 2 < uCoord g := not_le.mp hu
        have hg00 : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 := by
          intro h0
          have hu0 : uCoord g = 0 := by simp [uCoord_def, h0]
          linarith
        set x : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 / (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
        have hu_eq : uCoord g = 1 / Real.sqrt (1 + x ^ 2) := by
          have hr_eq : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
              (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 =
              (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 * (1 + x ^ 2) := by
            dsimp [x]; field_simp [hg00]
          rw [uCoord_def, rowNorm_def, hr_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
            div_mul_eq_div_div, div_self (abs_pos.mpr hg00).ne']
        have hsqrt_lt : Real.sqrt (1 + x ^ 2) < 2 / δ₀ := by
          rw [hu_eq] at hu_gt
          have hs_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
          calc Real.sqrt (1 + x ^ 2) < (δ₀ / 2)⁻¹ := (lt_inv_comm₀ (by positivity) hs_pos).mp <| by
                simpa [one_div] using hu_gt
            _ = 2 / δ₀ := by field_simp
        have hx_abs : |x| ≤ B := by
          have h1 : x ^ 2 ≤ 1 + x ^ 2 := by linarith
          calc |x| = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
            _ ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_le_sqrt h1
            _ ≤ 2 / δ₀ := hsqrt_lt.le
            _ ≤ B := le_max_right _ _
        exact hg ((inUpperSheet_iff _ _).mpr ⟨hg00, abs_le.mp hx_abs⟩)
    set σ : ℝ := (γ₁ - γ₂).im
    set K_σ : ℝ := (Cν + 1) * (3 : ℝ) ^ (1 + σ) * (2 * B + 5)
    have hK_σ_pos : 0 < K_σ := by positivity
    have hsum_p : Summable (fun n : ℕ ↦ ((n : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hγ
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hsum_p.hasSum.tendsto_sum_nat
      (ε / (3 * K_σ)) (by positivity)
    let N₀ : ℕ := max 1 N₁
    have htail : ∀ Q : ℕ, N₀ < Q →
        K_σ * ∑ n ∈ Finset.Icc (N₀ + 1) Q, ((n : ℝ) ^ σ)⁻¹ ≤ ε / 3 := fun Q hNQ ↦ by
      have hdiff1 : dist (∑ n ∈ Finset.range (N₀ + 1), ((n : ℝ) ^ σ)⁻¹)
          (∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹) < ε / (3 * K_σ) :=
        hN₁ (N₀ + 1) (by omega)
      have hle_tsum : ∑ n ∈ Finset.range (Q + 1), ((n : ℝ) ^ σ)⁻¹ ≤
          ∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹ :=
        hsum_p.sum_le_tsum _ fun _ _ ↦ by positivity
      have hle_tsum₀ : ∑ n ∈ Finset.range (N₀ + 1), ((n : ℝ) ^ σ)⁻¹ ≤
          ∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹ :=
        hsum_p.sum_le_tsum _ fun _ _ ↦ by positivity
      have hIcc_eq : ∑ n ∈ Finset.Icc (N₀ + 1) Q, ((n : ℝ) ^ σ)⁻¹ =
          ∑ n ∈ Finset.range (Q + 1), ((n : ℝ) ^ σ)⁻¹ -
            ∑ n ∈ Finset.range (N₀ + 1), ((n : ℝ) ^ σ)⁻¹ := by
        have hdisj : Disjoint (Finset.range (N₀ + 1)) (Finset.Icc (N₀ + 1) Q) := by
          rw [Finset.disjoint_left]
          intro a ha hb; rw [Finset.mem_range] at ha; rw [Finset.mem_Icc] at hb; omega
        have hunion : Finset.range (N₀ + 1) ∪ Finset.Icc (N₀ + 1) Q = Finset.range (Q + 1) := by
          ext a; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
        have hsum_u := Finset.sum_union hdisj (f := fun n : ℕ ↦ ((n : ℝ) ^ σ)⁻¹)
        rw [hunion] at hsum_u; linarith
      have hsum_lt : ∑ n ∈ Finset.Icc (N₀ + 1) Q, ((n : ℝ) ^ σ)⁻¹ ≤ ε / (3 * K_σ) := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_tsum₀)] at hdiff1
        linarith
      calc K_σ * ∑ n ∈ Finset.Icc (N₀ + 1) Q, ((n : ℝ) ^ σ)⁻¹
          ≤ K_σ * (ε / (3 * K_σ)) := mul_le_mul_of_nonneg_left hsum_lt hK_σ_pos.le
        _ = ε / 3 := by field_simp [hK_σ_pos.ne']
    let S₀ : Finset ℚ := ratBallSet B N₀
    have hS₀_pos : (0 : ℝ) < (S₀.card : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) S₀.card]
    have hr_exists : ∀ q : ℚ, ∃ r > 0, ∀ {G : GL (Fin 2) ℝ → ℂ},
        Continuous G → IsInPrincipalSeries γ₁ γ₂ G →
        (∀ g : GL (Fin 2) ℝ,
          ¬ inUpperSheet (Set.Ioo ((q : ℝ) - r) ((q : ℝ) + r)) g → G g = 0) →
        ∀ M' : ℝ, 0 ≤ M' →
        (∀ k : GL (Fin 2) ℝ,
          (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖G k‖ ≤ M') →
        ‖ν G‖ ≤ (ε / (3 * ((S₀.card : ℝ) + 1))) * M' := fun q ↦
      exists_rat_neighborhood_bound hν_inv hdelta q (div_pos hε (mul_pos (by norm_num) hS₀_pos))
    let r_fn : ℚ → ℝ := fun q ↦ (hr_exists q).choose
    have hr_pos : ∀ q : ℚ, 0 < r_fn q := fun q ↦ (hr_exists q).choose_spec.1
    have hr_spec : ∀ q : ℚ, ∀ {G : GL (Fin 2) ℝ → ℂ},
        Continuous G → IsInPrincipalSeries γ₁ γ₂ G →
        (∀ g : GL (Fin 2) ℝ,
          ¬ inUpperSheet (Set.Ioo ((q : ℝ) - r_fn q) ((q : ℝ) + r_fn q)) g → G g = 0) →
        ∀ M' : ℝ, 0 ≤ M' →
        (∀ k : GL (Fin 2) ℝ,
          (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖G k‖ ≤ M') →
        ‖ν G‖ ≤ (ε / (3 * ((S₀.card : ℝ) + 1))) * M' := fun q ↦
      (hr_exists q).choose_spec.2
    let r_min : ℝ := if h : S₀.Nonempty then S₀.inf' h r_fn else 1
    have hr_min_pos : 0 < r_min := by
      dsimp [r_min]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr fun q _ ↦ hr_pos q
      · exact zero_lt_one
    have hr_min_le : ∀ q ∈ S₀, r_min ≤ r_fn q := fun q hq ↦ by
      have hne : S₀.Nonempty := ⟨q, hq⟩
      simp only [r_min, hne, ↓reduceDIte]
      exact Finset.inf'_le r_fn hq
    obtain ⟨Q, hQ_gt⟩ := exists_nat_gt (max (N₀ : ℝ) (1 / r_min))
    have hNQ : N₀ < Q := by
      have : (N₀ : ℝ) < (Q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hQ_gt
      exact_mod_cast this
    have hQ0 : 0 < Q := by omega
    have hinvQ_lt : 1 / (Q : ℝ) < r_min := by
      have h1 : 1 / r_min < (Q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hQ_gt
      exact (div_lt_iff₀ (Nat.cast_pos.mpr hQ0)).mpr <| by
        rw [mul_comm]
        exact (div_lt_iff₀ hr_min_pos).mp (by simpa [one_div] using h1)
    let J : Finset ℚ := (ratBallSet B Q).filter (fun q : ℚ ↦ N₀ < q.den)
    let s : Finset (ℚ ⊕ ℚ) :=
      S₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ J.map ⟨Sum.inr, Sum.inr_injective⟩
    let cFn : ℚ ⊕ ℚ → ℝ := Sum.elim (fun q : ℚ ↦ (q : ℝ)) (fun q : ℚ ↦ (q : ℝ))
    let ρFn : ℚ ⊕ ℚ → ℝ :=
      Sum.elim r_fn (fun q : ℚ ↦ 1 / ((Q : ℝ) * (q.den : ℝ)))
    have hρ_pos : ∀ i ∈ s, 0 < ρFn i := fun i _ ↦ by
      rcases i with q | q
      · exact hr_pos q
      · dsimp [ρFn]; positivity
    have hcov : ∀ x ∈ Set.Icc (-B) B,
        ∃ i ∈ s, x ∈ Set.Ioo (cFn i - ρFn i) (cFn i + ρFn i) := fun x hx ↦ by
      obtain ⟨q, hxq, hqQ⟩ := Real.exists_rat_abs_sub_le_and_den_le x hQ0
      have hq_den_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ0
      have hlt_cell : |x - (q : ℝ)| < 1 / ((Q : ℝ) * (q.den : ℝ)) := by
        refine lt_of_le_of_lt hxq ?_
        exact one_div_lt_one_div_of_lt (by positivity)
          (mul_lt_mul_of_pos_right (by linarith) hq_den_pos)
      have hcell_le1 : 1 / ((Q : ℝ) * (q.den : ℝ)) ≤ 1 := by
        refine div_le_one_of_le₀ ?_ (by positivity)
        have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ0
        have : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.pos
        nlinarith
      have hqB : |(q : ℝ)| ≤ B + 1 := by
        have hxB : |x| ≤ B := abs_le.mpr hx
        calc |(q : ℝ)| = |x - (x - (q : ℝ))| := by ring_nf
          _ ≤ |x| + |x - (q : ℝ)| := abs_sub _ _
          _ ≤ B + 1 := add_le_add hxB (hlt_cell.le.trans hcell_le1)
      by_cases hqn : q.den ≤ N₀
      · have hqS : q ∈ S₀ := mem_ratBallSet_of_le hqB hqn
        refine ⟨Sum.inl q, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨q, hqS, rfl⟩), ?_⟩
        have hlt_r : |x - (q : ℝ)| < r_fn q := by
          calc |x - (q : ℝ)| < 1 / ((Q : ℝ) * (q.den : ℝ)) := hlt_cell
            _ ≤ 1 / (Q : ℝ) := by
                refine one_div_le_one_div_of_le hQ_pos ?_
                have : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.pos
                nlinarith
            _ < r_min := hinvQ_lt
            _ ≤ r_fn q := hr_min_le q hqS
        rw [abs_sub_lt_iff] at hlt_r
        dsimp [cFn, ρFn]
        exact ⟨by linarith [hlt_r.2], by linarith [hlt_r.1]⟩
      · have hqJ : q ∈ J :=
          Finset.mem_filter.mpr ⟨mem_ratBallSet_of_le hqB hqQ, not_le.mp hqn⟩
        refine ⟨Sum.inr q, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨q, hqJ, rfl⟩), ?_⟩
        rw [abs_sub_lt_iff] at hlt_cell
        dsimp [cFn, ρFn]
        exact ⟨by linarith [hlt_cell.2], by linarith [hlt_cell.1]⟩
    let ψ : (ℚ ⊕ ℚ) → GL (Fin 2) ℝ → ℝ := fun i ↦ glPou (pou B s cFn ρFn i)
    let G_i : (ℚ ⊕ ℚ) → GL (Fin 2) ℝ → ℂ := fun i g ↦ ((ψ i g : ℝ) : ℂ) * F_body g
    have hGi_cont : ∀ i ∈ s, Continuous (G_i i) := fun i hi ↦ by
      have hvan : ∀ x : ℝ, |cFn i| + ρFn i ≤ |x| → pou B s cFn ρFn i x = 0 := fun x hx ↦
        pou_eq_zero_of_not_mem B s cFn ρFn (hρ_pos i hi) fun hmem ↦ by
          have : |x| < |cFn i| + ρFn i := by
            rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              rcases abs_cases (cFn i) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
              linarith [hmem.1, hmem.2]
          linarith
      exact (Complex.continuous_ofReal.comp
        (continuous_glPou (continuous_pou B s cFn ρFn hρ_pos hcov i) hvan)).mul hFc_body
    have hGi_ps : ∀ i ∈ s, IsInPrincipalSeries γ₁ γ₂ (G_i i) := fun i _ ↦
      isInPrincipalSeries_smul_real (ψ i) (fun b hb g ↦ glPou_borel_mul _ hb g) hFp_body
    have hGi_o2 : ∀ i ∈ s, ∀ k : GL (Fin 2) ℝ,
        (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖G_i i k‖ ≤ M :=
      fun i hi k hk ↦ by
      have h0 : 0 ≤ ψ i k := by
        dsimp [ψ, glPou]; split_ifs
        · exact le_rfl
        · exact pou_nonneg B s cFn ρFn hρ_pos hcov i _
      have h1 : ψ i k ≤ 1 := by
        dsimp [ψ, glPou]; split_ifs
        · exact zero_le_one
        · exact pou_le_one B s cFn ρFn hρ_pos hcov hi _
      rw [show G_i i k = ((ψ i k : ℝ) : ℂ) * F_body k from rfl, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg h0]
      exact (mul_le_mul h1 (hF_body_o2 k hk) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hF_body_eq : F_body = ∑ i ∈ s, G_i i := by
      ext g
      rw [Finset.sum_apply]
      by_cases hg : inUpperSheet (Set.Icc (-B) B) g
      · have hsum1 : ∑ i ∈ s, ((ψ i g : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_sum, glPou_pou_sum_eq_one s cFn ρFn hρ_pos hcov hg,
            Complex.ofReal_one]
        simp_rw [G_i]
        rw [← Finset.sum_mul, hsum1, one_mul]
      · simp_rw [G_i, hF_body_supp g hg, mul_zero, Finset.sum_const_zero]
    obtain ⟨_, _, hν_sum⟩ := ps_sum hν_add hν_smul s G_i hGi_cont hGi_ps
    have hS_disj : Disjoint (S₀.map ⟨Sum.inl, Sum.inl_injective⟩)
        (J.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      rw [Finset.mem_map] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, h⟩ := hy
      exact absurd h (by simp)
    have hS₀_sum : ∑ q ∈ S₀, ‖ν (G_i (Sum.inl q))‖ ≤ (ε / 3) * M := by
      have hterm : ∀ q ∈ S₀, ‖ν (G_i (Sum.inl q))‖ ≤ (ε / (3 * ((S₀.card : ℝ) + 1))) * M :=
        fun q hq ↦ by
        have hi : Sum.inl q ∈ s := Finset.mem_union_left _ (Finset.mem_map.mpr ⟨q, hq, rfl⟩)
        refine hr_spec q (hGi_cont _ hi) (hGi_ps _ hi) (fun g hg ↦ ?_) M hM0 (hGi_o2 _ hi)
        simp [G_i, ψ, glPou_pou_vanish s cFn ρFn (hρ_pos _ hi) hg]
      calc ∑ q ∈ S₀, ‖ν (G_i (Sum.inl q))‖
          ≤ ∑ _ ∈ S₀, (ε / (3 * ((S₀.card : ℝ) + 1))) * M := Finset.sum_le_sum hterm
        _ = ((S₀.card : ℝ) / ((S₀.card : ℝ) + 1)) * ((ε / 3) * M) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            generalize (S₀.card : ℝ) = k
            simp only [div_eq_mul_inv, mul_inv]
            ring
        _ ≤ 1 * ((ε / 3) * M) :=
            mul_le_mul_of_nonneg_right ((div_le_one hS₀_pos).mpr (by linarith))
              (mul_nonneg (div_nonneg hε.le (by norm_num)) hM0)
        _ = (ε / 3) * M := one_mul _
    have hJ_sum : ∑ q ∈ J, ‖ν (G_i (Sum.inr q))‖ ≤ (ε / 3) * M := by
      have hterm : ∀ q ∈ J, ‖ν (G_i (Sum.inr q))‖ ≤
          (Cν + 1) * (3 : ℝ) ^ (1 + σ) * (q.den : ℝ) ^ (-(1 + σ)) * M := fun q hq ↦ by
        have hi : Sum.inr q ∈ s := Finset.mem_union_right _ (Finset.mem_map.mpr ⟨q, hq, rfl⟩)
        have hqQ : q.den ≤ Q :=
          ((Finset.mem_filter.mp hq).1 |> fun hm ↦ (Finset.mem_filter.mp hm).2.2)
        have hle := rat_cell_nu_bound hγ hν_inv hν_bd hQ0 hqQ
          (hGi_cont _ hi) (hGi_ps _ hi)
          (fun g hg ↦ by simp [G_i, ψ, glPou_pou_vanish s cFn ρFn (hρ_pos _ hi) hg])
          hM0 (hGi_o2 _ hi)
        refine hle.trans ?_
        have hC_le : Cν ≤ Cν + 1 := by linarith
        have hnn : 0 ≤ (3 : ℝ) ^ (1 + σ) * (q.den : ℝ) ^ (-(1 + σ)) * M := by positivity
        calc Cν * ((3 : ℝ) ^ (1 + σ) * (q.den : ℝ) ^ (-(1 + σ)) * M)
            ≤ (Cν + 1) * ((3 : ℝ) ^ (1 + σ) * (q.den : ℝ) ^ (-(1 + σ)) * M) :=
              mul_le_mul_of_nonneg_right hC_le hnn
          _ = (Cν + 1) * (3 : ℝ) ^ (1 + σ) * (q.den : ℝ) ^ (-(1 + σ)) * M := by ring
      calc ∑ q ∈ J, ‖ν (G_i (Sum.inr q))‖
          ≤ ∑ q ∈ J, ((Cν + 1) * (3 : ℝ) ^ (1 + σ) * M) * (q.den : ℝ) ^ (-(1 + σ)) :=
            Finset.sum_le_sum fun q hq ↦ (hterm q hq).trans_eq (by ring)
        _ = ((Cν + 1) * (3 : ℝ) ^ (1 + σ) * M) * ∑ q ∈ J, (q.den : ℝ) ^ (-(1 + σ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((Cν + 1) * (3 : ℝ) ^ (1 + σ) * M) *
              ((2 * B + 5) * ∑ n ∈ Finset.Icc (N₀ + 1) Q, ((n : ℝ) ^ σ)⁻¹) :=
            mul_le_mul_of_nonneg_left (sum_ratBallSet_filter_rpow_le hB0) (by positivity)
        _ = (K_σ * ∑ n ∈ Finset.Icc (N₀ + 1) Q, ((n : ℝ) ^ σ)⁻¹) * M := by
            dsimp [K_σ]; ring
        _ ≤ (ε / 3) * M := mul_le_mul_of_nonneg_right (htail Q hNQ) hM0
    have hν_body_le : ‖ν F_body‖ ≤ (2 * ε / 3) * M := by
      calc ‖ν F_body‖ = ‖∑ i ∈ s, ν (G_i i)‖ := by rw [hF_body_eq, hν_sum]
        _ ≤ ∑ i ∈ s, ‖ν (G_i i)‖ := norm_sum_le _ _
        _ = ∑ q ∈ S₀, ‖ν (G_i (Sum.inl q))‖ + ∑ q ∈ J, ‖ν (G_i (Sum.inr q))‖ := by
            rw [Finset.sum_union hS_disj, Finset.sum_map, Finset.sum_map]; rfl
        _ ≤ (ε / 3) * M + (ε / 3) * M := add_le_add hS₀_sum hJ_sum
        _ = (2 * ε / 3) * M := by ring
    calc ‖ν F‖ = ‖ν F_cusp + ν F_body‖ := by
          rw [hF_split, hν_add hFc_cusp hFp_cusp hFc_body hFp_body]
      _ ≤ ‖ν F_cusp‖ + ‖ν F_body‖ := norm_add_le _ _
      _ ≤ (ε / 3) * M + (2 * ε / 3) * M := add_le_add hν_cusp_le hν_body_le
      _ = ε * M := by ring
  · intro c' hc'
    have hlim' : Filter.Tendsto (fun r : ℝ ↦ Λ (cuspBump γ₁ γ₂ r)) Filter.atTop (nhds c') := by
      have heq : (fun r : ℝ ↦ Λ (cuspBump γ₁ γ₂ r)) = fun r : ℝ ↦
          c' * gl2ZDist γ₁ γ₂ (cuspBump γ₁ γ₂ r) (isInPrincipalSeries_cuspBump γ₁ γ₂ r) :=
        funext fun r ↦ hc' (continuous_cuspBump γ₁ γ₂ r) (isInPrincipalSeries_cuspBump γ₁ γ₂ r)
      rw [heq]
      simpa only [mul_one] using
        (tendsto_const_nhds (x := c')).mul (tendsto_gl2ZDist_cuspBump hγ)
    exact tendsto_nhds_unique hlim' hc_lim

/-- **Uniqueness of the $\mathrm{GL}_2(\mathbb{Z})$-invariant distribution (Lemma 3.1, Part 2,
`\label{SphVect2}`)**: for `1 < (γ₁ - γ₂).im`, every `GL₂(ℤ)`-invariant finite-order tempered
distribution `Λ` on smooth principal series test vectors `IsSmoothPrincipalSeries γ₁ γ₂` is a
unique complex scalar multiple of `gl2ZDist γ₁ γ₂`. -/
theorem gl2ZDist_unique {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im)
    (Λ : (GL (Fin 2) ℝ → ℂ) → ℂ)
    (hΛ_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      Λ (F₁ + F₂) = Λ F₁ + Λ F₂)
    (hΛ_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → Λ (a • F) = a * Λ F)
    (hΛ_bound : ∃ (k : ℕ) (C : ℝ), IsSmoothPSBounded γ₁ γ₂ k C Λ)
    (hΛ_inv : ∀ {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
      Λ (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = Λ F) :
    ∃! c : ℂ, ∀ {F : GL (Fin 2) ℝ → ℂ},
      ∀ (hF_ps : IsSmoothPrincipalSeries γ₁ γ₂ F), Λ F = c * gl2ZDist γ₁ γ₂ F hF_ps.1 := by
  classical
  obtain ⟨k, C₀, hC₀⟩ := hΛ_bound
  obtain ⟨A, B_Λ, hAB_Λ⟩ := uhpFourierCoeff_zero_euler hγ hΛ_add hΛ_smul hC₀ hΛ_inv
  obtain ⟨B_E, hAB_E⟩ := gl2ZDist_uhpFourierCoeff_zero_eq hγ
  let ν : (GL (Fin 2) ℝ → ℂ) → ℂ := fun F ↦
    if h : IsInPrincipalSeries γ₁ γ₂ F then Λ F - A * gl2ZDist γ₁ γ₂ F h else 0
  have hν_apply : ∀ {F : GL (Fin 2) ℝ → ℂ} (hFp : IsInPrincipalSeries γ₁ γ₂ F),
      ν F = Λ F - A * gl2ZDist γ₁ γ₂ F hFp := fun hFp ↦ by simp [ν, hFp]
  have hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂ := fun {F₁ F₂} h1 h2 ↦ by
    rw [hν_apply (isInPrincipalSeries_add h1.1 h2.1), hν_apply h1.1, hν_apply h2.1,
      hΛ_add h1 h2, gl2ZDist_add hγ h1.continuous h1.1 h2.continuous h2.1]
    ring
  have hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F := fun a {F} hF ↦ by
    rw [hν_apply (isInPrincipalSeries_smul a hF.1), hν_apply hF.1,
      hΛ_smul a hF, gl2ZDist_smul a hF.1]
    ring
  let D : (GL (Fin 2) ℝ → ℂ) → ℂ := fun F ↦
    if h : IsInPrincipalSeries γ₁ γ₂ F then gl2ZDist γ₁ γ₂ F h else 0
  have hD_apply : ∀ {F : GL (Fin 2) ℝ → ℂ} (hFp : IsInPrincipalSeries γ₁ γ₂ F),
      D F = gl2ZDist γ₁ γ₂ F hFp := fun hFp ↦ by simp [D, hFp]
  have hD_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      D (F₁ + F₂) = D F₁ + D F₂ := fun {F₁ F₂} h1 h2 ↦ by
    rw [hD_apply (isInPrincipalSeries_add h1.1 h2.1), hD_apply h1.1, hD_apply h2.1,
      gl2ZDist_add hγ h1.continuous h1.1 h2.continuous h2.1]
  have hD_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → D (a • F) = a * D F := fun a {F} hF ↦ by
    rw [hD_apply (isInPrincipalSeries_smul a hF.1), hD_apply hF.1, gl2ZDist_smul a hF.1]
  obtain ⟨C_d, _, hC_d⟩ := gl2ZDist_finiteOrder_bound hγ k
  have hD_bd : IsSmoothPSBounded γ₁ γ₂ k C_d D :=
    hC_d D fun {F} hF ↦ hD_apply hF
  have hν_bd : IsSmoothPSBounded γ₁ γ₂ k (C₀ + ‖A‖ * C_d) ν := fun {F} hF M hM ↦ by
    rw [hν_apply hF.1]
    calc ‖Λ F - A * gl2ZDist γ₁ γ₂ F hF.1‖
        ≤ ‖Λ F‖ + ‖A * gl2ZDist γ₁ γ₂ F hF.1‖ := norm_sub_le _ _
      _ = ‖Λ F‖ + ‖A‖ * ‖D F‖ := by rw [norm_mul, hD_apply hF.1]
      _ ≤ C₀ * M + ‖A‖ * (C_d * M) :=
          add_le_add (hC₀ hF M hM) (mul_le_mul_of_nonneg_left (hD_bd hF M hM) (norm_nonneg A))
      _ = (C₀ + ‖A‖ * C_d) * M := by ring
  have hν_inv : ∀ {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
      ν (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = ν F :=
    fun {F} hF γ ↦ by
    rw [hν_apply (isInPrincipalSeries_right_mul γ₁ γ₂ hF.1 _), hν_apply hF.1,
      hΛ_inv hF γ, gl2ZDist_right_mul γ₁ γ₂ hF.1 γ]
  have hzero : ∀ {y : ℝ}, 0 < y →
      uhpFourierCoeff ν γ₁ γ₂ 0 y = (B_Λ - A * B_E) * (y : ℂ) ^ (1 - sEisenstein γ₁ γ₂) :=
    fun {y} hy ↦ by
    let f_Λ : ℝ → ℂ := fun x ↦ Λ (uhpSpherical γ₁ γ₂ x y)
    let f_E : ℝ → ℂ := fun x ↦ gl2ZDist γ₁ γ₂ (uhpSpherical γ₁ γ₂ x y)
      (isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ x y).1
    have hfΛ_int : IntervalIntegrable f_Λ volume 0 1 :=
      ((uhpPairFun_continuousOn hΛ_add hΛ_smul hC₀).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun _ _ ↦ ⟨trivial, hy⟩).intervalIntegrable
    have hfE_int : IntervalIntegrable f_E volume 0 1 := by
      have heq_f : f_E = fun x ↦ uhpPairFun D γ₁ γ₂ x y := by
        ext x; rw [uhpPairFun_def, hD_apply (isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ x y).1]
      rw [heq_f]
      exact ((uhpPairFun_continuousOn hD_add hD_smul hD_bd).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun _ _ ↦ ⟨trivial, hy⟩).intervalIntegrable
    have hfun : (fun x ↦ uhpPairFun ν γ₁ γ₂ x y) = fun x ↦ f_Λ x - A * f_E x := by
      ext x; rw [uhpPairFun_def, hν_apply (isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ x y).1]
    rw [uhpFourierCoeff_def, hfun,
      TauCeti.fourierCoeffOn_sub zero_lt_one hfΛ_int (hfE_int.const_mul A) 0,
      fourierCoeffOn.const_mul f_E A 0 zero_lt_one]
    dsimp only [f_Λ, f_E]
    rw [show fourierCoeffOn zero_lt_one (fun x ↦ Λ (uhpSpherical γ₁ γ₂ x y)) 0 =
        uhpFourierCoeff Λ γ₁ γ₂ 0 y from rfl, hAB_Λ hy, hAB_E hy]
    ring
  have hν_zero : ∀ {F : GL (Fin 2) ℝ → ℂ}, IsSmoothPrincipalSeries γ₁ γ₂ F → ν F = 0 :=
    fun hF ↦ nu_eq_zero_of_zero_leading hγ hν_add hν_smul hν_bd hν_inv (B_Λ - A * B_E) hzero hF
  refine ⟨A, fun {F} hF_ps ↦ ?_, fun c' hc' ↦ ?_⟩
  · have h0 := hν_zero hF_ps
    rw [hν_apply hF_ps.1] at h0
    exact sub_eq_zero.mp h0
  · obtain ⟨y, _, hy_ne⟩ := gl2ZDist_uhpSpherical_ne_zero hγ
    have hsp := isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ 0 y
    have h1 := hc' hsp
    have h2 := hν_zero hsp
    rw [hν_apply hsp.1, sub_eq_zero] at h2
    exact mul_right_cancel₀ hy_ne (h1.symm.trans h2)

/-- Joint non-vacuity witness for `gl2ZDist_unique` and `gl2ZDist_unique_of_continuous` at the
in-domain spectral parameter `γ = (3i, i)` (`Im(γ₁) = 3 ≠ 0`, `Im(γ₂) = 1 ≠ 0`,
`Im(γ₁ - γ₂) = 2 > 1`). -/
theorem gl2ZDist_unique_nonvacuous :
    (3 * Complex.I).im ≠ 0 ∧ Complex.I.im ≠ 0 ∧ 1 < (3 * Complex.I - Complex.I).im ∧
      ∃ (Λ : (GL (Fin 2) ℝ → ℂ) → ℂ) (C : ℝ),
        (∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
          IsSmoothPrincipalSeries (3 * Complex.I) Complex.I F₁ →
          IsSmoothPrincipalSeries (3 * Complex.I) Complex.I F₂ →
          Λ (F₁ + F₂) = Λ F₁ + Λ F₂) ∧
        (∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
          IsSmoothPrincipalSeries (3 * Complex.I) Complex.I F → Λ (a • F) = a * Λ F) ∧
        IsSmoothPSBounded (3 * Complex.I) Complex.I 0 C Λ ∧
        (∀ {F : GL (Fin 2) ℝ → ℂ},
          IsSmoothPrincipalSeries (3 * Complex.I) Complex.I F → ∀ γ : GL (Fin 2) ℤ,
          Λ (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = Λ F) ∧
        (∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ}, Continuous F₁ →
          IsInPrincipalSeries (3 * Complex.I) Complex.I F₁ → Continuous F₂ →
          IsInPrincipalSeries (3 * Complex.I) Complex.I F₂ → Λ (F₁ + F₂) = Λ F₁ + Λ F₂) ∧
        (∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ}, Continuous F →
          IsInPrincipalSeries (3 * Complex.I) Complex.I F → Λ (a • F) = a * Λ F) ∧
        (∀ {F : GL (Fin 2) ℝ → ℂ}, Continuous F →
          IsInPrincipalSeries (3 * Complex.I) Complex.I F → ∀ M : ℝ,
          (∀ k : GL (Fin 2) ℝ,
            (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖F k‖ ≤ M) →
          ‖Λ F‖ ≤ C * M) ∧
        (∀ {F : GL (Fin 2) ℝ → ℂ}, Continuous F →
          IsInPrincipalSeries (3 * Complex.I) Complex.I F → ∀ γ : GL (Fin 2) ℤ,
          Λ (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = Λ F) ∧
        (∃ F : GL (Fin 2) ℝ → ℂ, IsSmoothPrincipalSeries (3 * Complex.I) Complex.I F ∧
          Continuous F ∧ IsInPrincipalSeries (3 * Complex.I) Complex.I F ∧ Λ F ≠ 0) := by
  classical
  have h1 : (3 * Complex.I).im ≠ 0 := by simp
  have h2 : Complex.I.im ≠ 0 := by simp
  have hγ : 1 < (3 * Complex.I - Complex.I).im := by simp; norm_num
  let Λ : (GL (Fin 2) ℝ → ℂ) → ℂ := fun F ↦
    if h : IsInPrincipalSeries (3 * Complex.I) Complex.I F then
      gl2ZDist (3 * Complex.I) Complex.I F h
    else 0
  have hΛ_apply : ∀ {F : GL (Fin 2) ℝ → ℂ} (hFp : IsInPrincipalSeries (3 * Complex.I) Complex.I F),
      Λ F = gl2ZDist (3 * Complex.I) Complex.I F hFp := fun hFp ↦ by simp [Λ, hFp]
  obtain ⟨C, _, hC⟩ := gl2ZDist_o2_bound hγ
  obtain ⟨y₀, _, hy₀_ne⟩ := gl2ZDist_uhpSpherical_ne_zero hγ
  let F₀ : GL (Fin 2) ℝ → ℂ := uhpSpherical (3 * Complex.I) Complex.I 0 y₀
  have hF₀_sm : IsSmoothPrincipalSeries (3 * Complex.I) Complex.I F₀ :=
    isSmoothPrincipalSeries_uhpSpherical (3 * Complex.I) Complex.I 0 y₀
  refine ⟨h1, h2, hγ, Λ, C, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨F₀, hF₀_sm, hF₀_sm.continuous, hF₀_sm.1, ?_⟩⟩
  · intro F₁ F₂ h1s h2s
    rw [hΛ_apply (isInPrincipalSeries_add h1s.1 h2s.1), hΛ_apply h1s.1, hΛ_apply h2s.1,
      gl2ZDist_add hγ h1s.continuous h1s.1 h2s.continuous h2s.1]
  · intro a F hFs
    rw [hΛ_apply (isInPrincipalSeries_smul a hFs.1), hΛ_apply hFs.1, gl2ZDist_smul a hFs.1]
  · intro F hFs M hM
    rw [hΛ_apply hFs.1]
    refine hC hFs.continuous hFs.1 M fun m hm ↦ ?_
    obtain ⟨refl, θ, rfl⟩ := orthogonal_eq_rotO2 hm
    cases refl
    · simpa using hM 0 le_rfl θ
    · rw [isInPrincipalSeries_rotO2_true_eq hFs.1]
      simpa using hM 0 le_rfl (-θ)
  · intro F hFs γ
    rw [hΛ_apply (isInPrincipalSeries_right_mul _ _ hFs.1 _), hΛ_apply hFs.1,
      gl2ZDist_right_mul (3 * Complex.I) Complex.I hFs.1 γ]
  · intro F₁ F₂ h1c h1p h2c h2p
    rw [hΛ_apply (isInPrincipalSeries_add h1p h2p), hΛ_apply h1p, hΛ_apply h2p,
      gl2ZDist_add hγ h1c h1p h2c h2p]
  · intro a F _ hFp
    rw [hΛ_apply (isInPrincipalSeries_smul a hFp), hΛ_apply hFp, gl2ZDist_smul a hFp]
  · intro F hFc hFp M hM
    rw [hΛ_apply hFp]
    exact hC hFc hFp M hM
  · intro F _ hFp γ
    rw [hΛ_apply (isInPrincipalSeries_right_mul _ _ hFp _), hΛ_apply hFp,
      gl2ZDist_right_mul (3 * Complex.I) Complex.I hFp γ]
  · rw [hΛ_apply hF₀_sm.1]; exact hy₀_ne

end HeckeBaxter
end Papers.arxiv_2507_09979
