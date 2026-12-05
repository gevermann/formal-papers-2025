module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Basti, Fabio Camilli, "$$L^p$$
   error estimates for numerical approximation of convex Hamilton–Jacobi equations",
   arXiv:2512.24051, https://arxiv.org/abs/2512.24051, DOI:
   https://doi.org/10.1007/s00211-026-01569-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24051.FiniteDifferenceLinfty
public import Papers.arxiv_2512_24051.TransportDuality

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Adjoint $L^1$ and $L^p$ Error Estimates for the Semi-Discrete Finite-Difference Scheme

Section 2.1 adjoint-method $L^1$ convergence rate `O(h + Δt)` (Theorem 2.6) and $L^p$
interpolation rate `O((h + Δt)^{1/2 + 1/(2p)})` (Corollary 2.7) for Alessio Basti and
Fabio Camilli, *"$L^p$ error estimates for numerical approximation of convex Hamilton–Jacobi
equations"* (`arXiv:2512.24051v2`, `Basti_Camilli_accepted.tex`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Time-linear interpolant**: `fdTimeInterp`, `fdTimeInterp_def`, `fdTimeInterp_apply`,
  `fdTimeInterp_nat_mul`, `fdTimeInterp_mem_Icc`, `isLatticePeriodic_fdTimeInterp`,
  `lipschitzWith_fdTimeInterp_space`, `isPeriodicSemiConcaveDiff_fdTimeInterp`,
  `abs_fdTimeInterp_sub_time_le`, `hasDerivAt_fdTimeInterp_time`, `deriv_fdTimeInterp_time`,
  `gradient_fdTimeInterp_sub_eq`.
- **Step-difference and residual $L^1$ bounds**: `integral_norm_gradient_fdScheme_succ_sub_le`,
  `integral_abs_ham_gradient_fdTimeInterp_sub_le`, `integral_abs_ham_sub_numHam_fdScheme_le`.
- **Viscosity solution a.e. PDE and semiconcavity**:
  `isPeriodicSemiConcaveDiff_of_isForwardHJViscositySolution`,
  `ae_deriv_add_hamiltonian_eq_zero_of_isForwardHJViscositySolution`.
- **Main estimates**: `thm_stima_L1_finitediff`, `thm_stima_L1_finitediff_eLpNorm`, and
  `cor_stima_Lp`.

## Source correspondence

- `Basti_Camilli_accepted.tex` (`arXiv:2512.24051v2`):
  - Time-linear interpolation: `fdTimeInterp`.
  - Theorem 2.6: `thm_stima_L1_finitediff` and `thm_stima_L1_finitediff_eLpNorm`.
  - Corollary 2.7: `cor_stima_Lp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_24051

open Filter Finset MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Time-Linear Interpolant of the Finite-Difference Scheme -/

section TimeInterpolation

variable {d : ℕ}

/-- Piecewise time-linear interpolant `\eqref{time_interpolation}` of the finite-difference scheme
`fdScheme F g h dt`. -/
def fdTimeInterp (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (h dt t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let n : ℕ := Int.toNat ⌊t / dt⌋
  let θ : ℝ := t / dt - (n : ℝ)
  (1 - θ) * fdScheme F g h dt n x + θ * fdScheme F g h dt (n + 1) x

lemma fdTimeInterp_def (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (h dt : ℝ) :
    fdTimeInterp F g h dt = fun t x ↦
      (1 - (t / dt - (Int.toNat ⌊t / dt⌋ : ℝ))) *
          fdScheme F g h dt (Int.toNat ⌊t / dt⌋) x +
        (t / dt - (Int.toNat ⌊t / dt⌋ : ℝ)) *
          fdScheme F g h dt (Int.toNat ⌊t / dt⌋ + 1) x := by
  funext t x; rw [fdTimeInterp]

@[simp, grind =]
lemma fdTimeInterp_apply (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (h dt t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fdTimeInterp F g h dt t x =
      (1 - (t / dt - (Int.toNat ⌊t / dt⌋ : ℝ))) *
          fdScheme F g h dt (Int.toNat ⌊t / dt⌋) x +
        (t / dt - (Int.toNat ⌊t / dt⌋ : ℝ)) *
          (fdScheme F g h dt (Int.toNat ⌊t / dt⌋) x -
            dt * F (-fwdDiffVec h (fdScheme F g h dt (Int.toNat ⌊t / dt⌋)) x,
              bwdDiffVec h (fdScheme F g h dt (Int.toNat ⌊t / dt⌋)) x)) := by
  rw [fdTimeInterp_def]; dsimp only; rw [fdScheme_succ_apply]

lemma fdTimeInterp_zero (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (h dt : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fdTimeInterp F g h dt 0 x = g x := by
  rw [fdTimeInterp_def]; simp

lemma fdTimeInterp_nat_mul (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) {dt : ℝ} (hdt : 0 < dt) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fdTimeInterp F g h dt ((n : ℝ) * dt) x = fdScheme F g h dt n x := by
  rw [fdTimeInterp_def]
  dsimp only
  rw [mul_div_cancel_right₀ _ hdt.ne', Int.floor_natCast, Int.toNat_natCast, sub_self, sub_zero,
    one_mul, zero_mul, add_zero]

lemma fdTimeInterp_mem_Icc (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) {dt : ℝ} (hdt : 0 < dt) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt))
    (x : EuclideanSpace ℝ (Fin d)) :
    fdTimeInterp F g h dt t x =
      (1 - (t - (n : ℝ) * dt) / dt) * fdScheme F g h dt n x +
        ((t - (n : ℝ) * dt) / dt) * fdScheme F g h dt (n + 1) x := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [fdTimeInterp_nat_mul F g h hdt (n + 1) x]
    have hθ : (((n + 1 : ℕ) : ℝ) * dt - (n : ℝ) * dt) / dt = 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      field_simp [hdt.ne']; ring
    rw [hθ, sub_self, zero_mul, one_mul, zero_add]
  · have hfloor : ⌊t / dt⌋ = (n : ℤ) := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · exact (le_div_iff₀ hdt).mpr ht.1
      · exact (div_lt_iff₀ hdt).mpr (by simpa [Nat.cast_add, Nat.cast_one] using hlt)
    have htoNat : Int.toNat ⌊t / dt⌋ = n := by rw [hfloor, Int.toNat_natCast]
    have hθ : t / dt - (n : ℝ) = (t - (n : ℝ) * dt) / dt := by
      field_simp [hdt.ne']
    rw [fdTimeInterp_def]
    dsimp only
    rw [htoNat, hθ]

private lemma fdTimeInterp_weight_mem_Icc {dt t : ℝ} (hdt : 0 < dt) (ht : 0 ≤ t) :
    t / dt - (Int.toNat ⌊t / dt⌋ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hfl_nn : (0 : ℤ) ≤ ⌊t / dt⌋ := Int.floor_nonneg.mpr (div_nonneg ht hdt.le)
  have hcast : (Int.toNat ⌊t / dt⌋ : ℝ) = (⌊t / dt⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl_nn
  rw [hcast]
  exact ⟨sub_nonneg.mpr (Int.floor_le _),
    sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le⟩

theorem isLatticePeriodic_fdTimeInterp
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Dynamics.IsLatticePeriodic g)
    (h dt t : ℝ) : Dynamics.IsLatticePeriodic (fdTimeInterp F g h dt t) := by
  intro x k
  rw [fdTimeInterp_def]
  dsimp only
  rw [isLatticePeriodic_fdScheme F hg h dt (Int.toNat ⌊t / dt⌋) x k,
    isLatticePeriodic_fdScheme F hg h dt (Int.toNat ⌊t / dt⌋ + 1) x k]

theorem lipschitzWith_fdTimeInterp_space {R h dt : ℝ} {Kg : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : LipschitzWith Kg g) (hKg : (Kg : ℝ) ≤ R) {t : ℝ} (ht : 0 ≤ t) :
    LipschitzWith Kg (fdTimeInterp F g h dt t) := by
  have hθ := fdTimeInterp_weight_mem_Icc hM.dt_pos ht
  set n : ℕ := Int.toNat ⌊t / dt⌋
  set θ : ℝ := t / dt - (n : ℝ)
  have h0 : LipschitzWith Kg (fdScheme F g h dt n) := lipschitzWith_fdScheme hM hg hKg n
  have h1 : LipschitzWith Kg (fdScheme F g h dt (n + 1)) :=
    lipschitzWith_fdScheme hM hg hKg (n + 1)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [fdTimeInterp_def]
  dsimp only
  rw [Real.dist_eq]
  have hrew : ((1 - θ) * fdScheme F g h dt n x + θ * fdScheme F g h dt (n + 1) x) -
      ((1 - θ) * fdScheme F g h dt n y + θ * fdScheme F g h dt (n + 1) y) =
      (1 - θ) * (fdScheme F g h dt n x - fdScheme F g h dt n y) +
        θ * (fdScheme F g h dt (n + 1) x - fdScheme F g h dt (n + 1) y) := by ring
  change |(1 - θ) * fdScheme F g h dt n x + θ * fdScheme F g h dt (n + 1) x -
      ((1 - θ) * fdScheme F g h dt n y + θ * fdScheme F g h dt (n + 1) y)| ≤ (Kg : ℝ) * dist x y
  rw [hrew]
  calc
    |(1 - θ) * (fdScheme F g h dt n x - fdScheme F g h dt n y) +
        θ * (fdScheme F g h dt (n + 1) x - fdScheme F g h dt (n + 1) y)|
      ≤ |(1 - θ) * (fdScheme F g h dt n x - fdScheme F g h dt n y)| +
          |θ * (fdScheme F g h dt (n + 1) x - fdScheme F g h dt (n + 1) y)| := abs_add_le _ _
    _ = (1 - θ) * |fdScheme F g h dt n x - fdScheme F g h dt n y| +
          θ * |fdScheme F g h dt (n + 1) x - fdScheme F g h dt (n + 1) y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ.2), abs_of_nonneg hθ.1]
    _ ≤ (1 - θ) * ((Kg : ℝ) * dist x y) + θ * ((Kg : ℝ) * dist x y) := by
        gcongr
        · exact sub_nonneg.mpr hθ.2
        · simpa only [Real.dist_eq] using h0.dist_le_mul x y
        · exact hθ.1
        · simpa only [Real.dist_eq] using h1.dist_le_mul x y
    _ = (Kg : ℝ) * dist x y := by ring

theorem isPeriodicSemiConcaveDiff_fdTimeInterp {R h dt : ℝ} {Kg Cg : ℝ≥0}
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsNumericalHamiltonian H F) (hM : IsMonotoneFDScheme R h dt F)
    (hg : IsPaperInitialDatum Kg Cg g) (hKg : (Kg : ℝ) ≤ R) {t : ℝ} (ht : 0 ≤ t) :
    Dynamics.IsPeriodicSemiConcaveDiff (2 * (Cg : ℝ)) (fdTimeInterp F g h dt t) := by
  have hθ := fdTimeInterp_weight_mem_Icc hM.dt_pos ht
  have heq : fdTimeInterp F g h dt t = fun x ↦
      (1 - (t / dt - (Int.toNat ⌊t / dt⌋ : ℝ))) *
          fdScheme F g h dt (Int.toNat ⌊t / dt⌋) x +
        (t / dt - (Int.toNat ⌊t / dt⌋ : ℝ)) *
          fdScheme F g h dt (Int.toNat ⌊t / dt⌋ + 1) x := by
    rw [fdTimeInterp_def]
  rw [heq]
  exact isPeriodicSemiConcaveDiff_convex_comb hθ
    (isPeriodicSemiConcaveDiff_fdScheme hF.contDiff_one hF.convexOn hM hg.lipschitzWith hKg
      hg.isPeriodicSemiConcaveDiff _)
    (isPeriodicSemiConcaveDiff_fdScheme hF.contDiff_one hF.convexOn hM hg.lipschitzWith hKg
      hg.isPeriodicSemiConcaveDiff _)

private lemma abs_fdTimeInterp_sub_of_mem_Icc {R h dt : ℝ} {Kg : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) (hM : IsMonotoneFDScheme R h dt F)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : LipschitzWith Kg g) (hKg : (Kg : ℝ) ≤ R)
    (n : ℕ) {s t : ℝ}
    (hs : s ∈ Set.Icc ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt))
    (ht : t ∈ Set.Icc ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt))
    (x : EuclideanSpace ℝ (Fin d)) :
    |fdTimeInterp F g h dt t x - fdTimeInterp F g h dt s x| ≤
      numHamSupNorm Kg F * |t - s| := by
  have hdt := hM.dt_pos
  rw [fdTimeInterp_mem_Icc F g h hdt n ht x, fdTimeInterp_mem_Icc F g h hdt n hs x]
  have hrew : ((1 - (t - (n : ℝ) * dt) / dt) * fdScheme F g h dt n x +
        ((t - (n : ℝ) * dt) / dt) * fdScheme F g h dt (n + 1) x) -
      ((1 - (s - (n : ℝ) * dt) / dt) * fdScheme F g h dt n x +
        ((s - (n : ℝ) * dt) / dt) * fdScheme F g h dt (n + 1) x) =
      ((t - s) / dt) * (fdScheme F g h dt (n + 1) x - fdScheme F g h dt n x) := by
    field_simp [hdt.ne']; ring
  rw [hrew, abs_mul, abs_div, abs_of_pos hdt]
  calc
    (|t - s| / dt) * |fdScheme F g h dt (n + 1) x - fdScheme F g h dt n x|
      ≤ (|t - s| / dt) * (dt * numHamSupNorm Kg F) :=
        mul_le_mul_of_nonneg_left (abs_fdScheme_succ_sub_le hF hM hg hKg n x) (by positivity)
    _ = numHamSupNorm Kg F * |t - s| := by field_simp [hdt.ne']

private lemma abs_fdTimeInterp_sub_step_ind {R h dt : ℝ} {Kg : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) (hM : IsMonotoneFDScheme R h dt F)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : LipschitzWith Kg g) (hKg : (Kg : ℝ) ≤ R)
    (n k : ℕ) {s t : ℝ} (hst : s ≤ t)
    (hs : s ∈ Set.Icc ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt))
    (ht : t ∈ Set.Icc (((n + k : ℕ) : ℝ) * dt) (((n + k + 1 : ℕ) : ℝ) * dt))
    (x : EuclideanSpace ℝ (Fin d)) :
    |fdTimeInterp F g h dt t x - fdTimeInterp F g h dt s x| ≤
      numHamSupNorm Kg F * (t - s) := by
  induction k generalizing t with
  | zero =>
    rw [Nat.add_zero] at ht
    simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using
      abs_fdTimeInterp_sub_of_mem_Icc hF hM hg hKg n hs ht x
  | succ k ih =>
    let r : ℝ := ((n + k + 1 : ℕ) : ℝ) * dt
    have hsr : s ≤ r := by
      refine hs.2.trans (mul_le_mul_of_nonneg_right ?_ hM.dt_pos.le)
      norm_cast; omega
    have hr_prev : r ∈ Set.Icc (((n + k : ℕ) : ℝ) * dt) (((n + k + 1 : ℕ) : ℝ) * dt) := by
      refine ⟨mul_le_mul_of_nonneg_right ?_ hM.dt_pos.le, le_rfl⟩
      norm_cast; omega
    have hr_next : r ∈ Set.Icc (((n + (k + 1) : ℕ) : ℝ) * dt)
        (((n + (k + 1) + 1 : ℕ) : ℝ) * dt) := by
      refine ⟨le_of_eq ?_, mul_le_mul_of_nonneg_right ?_ hM.dt_pos.le⟩
      · dsimp only [r]; push_cast; ring
      · norm_cast; omega
    have hrt : r ≤ t := le_trans (le_of_eq (by dsimp only [r]; push_cast; ring)) ht.1
    have h1 := ih hsr hr_prev
    have h2 := abs_fdTimeInterp_sub_of_mem_Icc hF hM hg hKg (n + (k + 1)) hr_next ht x
    rw [abs_of_nonneg (sub_nonneg.mpr hrt)] at h2
    have htri := abs_sub_le (fdTimeInterp F g h dt t x) (fdTimeInterp F g h dt r x)
      (fdTimeInterp F g h dt s x)
    linarith

theorem abs_fdTimeInterp_sub_time_le {R h dt : ℝ} {Kg : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) (hM : IsMonotoneFDScheme R h dt F)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : LipschitzWith Kg g) (hKg : (Kg : ℝ) ≤ R)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : EuclideanSpace ℝ (Fin d)) :
    |fdTimeInterp F g h dt t x - fdTimeInterp F g h dt s x| ≤
      numHamSupNorm Kg F * |t - s| := by
  have hmem (r : ℝ) (hr : 0 ≤ r) :
      r ∈ Set.Icc ((Int.toNat ⌊r / dt⌋ : ℝ) * dt)
        (((Int.toNat ⌊r / dt⌋ + 1 : ℕ) : ℝ) * dt) := by
    have hθ := fdTimeInterp_weight_mem_Icc hM.dt_pos hr
    refine ⟨(le_div_iff₀ hM.dt_pos).mp (sub_nonneg.mp hθ.1), ?_⟩
    have hlt : r / dt ≤ (Int.toNat ⌊r / dt⌋ : ℝ) + 1 := sub_le_iff_le_add'.mp hθ.2
    rw [Nat.cast_add, Nat.cast_one]
    exact (div_le_iff₀ hM.dt_pos).mp hlt
  have hord {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
      |fdTimeInterp F g h dt b x - fdTimeInterp F g h dt a x| ≤
        numHamSupNorm Kg F * (b - a) := by
    set n : ℕ := Int.toNat ⌊a / dt⌋
    set m : ℕ := Int.toNat ⌊b / dt⌋
    have hnm : n ≤ m := Int.toNat_le_toNat
      (Int.floor_mono (div_le_div_of_nonneg_right hab hM.dt_pos.le))
    have hm_eq : m = n + (m - n) := (Nat.add_sub_cancel' hnm).symm
    have hmb : b ∈ Set.Icc ((m : ℝ) * dt) (((m + 1 : ℕ) : ℝ) * dt) := hmem b hb
    rw [hm_eq] at hmb
    exact abs_fdTimeInterp_sub_step_ind hF hM hg hKg n (m - n) hab (hmem a ha) hmb x
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hord hs ht hst
  · rw [abs_sub_comm (fdTimeInterp F g h dt t x), abs_sub_comm t s,
      abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hord ht hs hts

theorem hasDerivAt_fdTimeInterp_time
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) {dt : ℝ} (hdt : 0 < dt) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt))
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ fdTimeInterp F g h dt s x)
      (-F (-fwdDiffVec h (fdScheme F g h dt n) x, bwdDiffVec h (fdScheme F g h dt n) x)) t := by
  let u0 := fdScheme F g h dt n x
  let u1 := fdScheme F g h dt (n + 1) x
  let L : ℝ → ℝ := fun s ↦ (1 - (s - (n : ℝ) * dt) / dt) * u0 + ((s - (n : ℝ) * dt) / dt) * u1
  have hθ : HasDerivAt (fun s : ℝ ↦ (s - (n : ℝ) * dt) / dt) (1 / dt) t := by
    simpa only [one_div] using ((hasDerivAt_id' t).sub_const ((n : ℝ) * dt)).div_const dt
  have hL : HasDerivAt L ((u1 - u0) / dt) t := by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub hθ).mul_const u0
    have h2 := hθ.mul_const u1
    refine (h1.add h2).congr_deriv ?_
    ring
  have hval : (u1 - u0) / dt =
      -F (-fwdDiffVec h (fdScheme F g h dt n) x, bwdDiffVec h (fdScheme F g h dt n) x) := by
    dsimp only [u1, u0]
    rw [fdScheme_succ_apply]
    field_simp [hdt.ne']
    ring
  have hev : (fun s ↦ fdTimeInterp F g h dt s x) =ᶠ[𝓝 t] L := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact fdTimeInterp_mem_Icc F g h hdt n (Ioo_subset_Icc_self hs) x
  rw [← hval]
  exact hL.congr_of_eventuallyEq hev

theorem deriv_fdTimeInterp_time
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) {dt : ℝ} (hdt : 0 < dt) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt))
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ fdTimeInterp F g h dt s x) t =
      -F (-fwdDiffVec h (fdScheme F g h dt n) x, bwdDiffVec h (fdScheme F g h dt n) x) :=
  (hasDerivAt_fdTimeInterp_time F g h hdt n ht x).deriv

theorem gradient_fdTimeInterp_sub_eq
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) {dt : ℝ} (hdt : 0 < dt) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt))
    {x : EuclideanSpace ℝ (Fin d)}
    (hdiff0 : DifferentiableAt ℝ (fdScheme F g h dt n) x)
    (hdiff1 : DifferentiableAt ℝ (fdScheme F g h dt (n + 1)) x) :
    gradient (fdTimeInterp F g h dt t) x - gradient (fdScheme F g h dt n) x =
      ((t - (n : ℝ) * dt) / dt) •
        (gradient (fdScheme F g h dt (n + 1)) x - gradient (fdScheme F g h dt n) x) := by
  let θ : ℝ := (t - (n : ℝ) * dt) / dt
  have hfun : fdTimeInterp F g h dt t =
      (1 - θ) • fdScheme F g h dt n + θ • fdScheme F g h dt (n + 1) := by
    ext y
    exact fdTimeInterp_mem_Icc F g h hdt n ht y
  rw [hfun, TauCeti.gradient_add (hdiff0.const_smul (1 - θ)) (hdiff1.const_smul θ),
    TauCeti.gradient_const_smul, TauCeti.gradient_const_smul]
  simp only [starRingEnd_apply, star_trivial]
  module

end TimeInterpolation

/-! ### Step-Difference Gradient Bound ($I_1$) and Finite-Difference Residual ($I_2$) -/

section StepDiffAndResidualBounds

variable {d : ℕ}

private lemma integrableOn_fundamentalCube_of_bounded {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Dynamics.fundamentalCube d)))
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    IntegrableOn f (Dynamics.fundamentalCube d) volume :=
  (integrableOn_const (C := M) (hs := by
    rw [Dynamics.volume_fundamentalCube]; exact ENNReal.one_ne_top)).mono' hf_meas
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)

private lemma continuous_fwdDiff (h : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Continuous v)
    (i : Fin d) : Continuous (Dynamics.coordFwdDiff i h v) := by
  rw [Dynamics.coordFwdDiff_def]
  exact ((hv.comp (continuous_id.add continuous_const)).sub hv).div_const h

private lemma continuous_bwdDiff (h : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Continuous v)
    (i : Fin d) : Continuous (Dynamics.coordBwdDiff i h v) := by
  rw [Dynamics.coordBwdDiff_def]
  exact (hv.sub (hv.comp (continuous_id.sub continuous_const))).div_const h

private lemma continuous_fwdDiffVec (h : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : Continuous v) : Continuous (fwdDiffVec h v) := by
  have heq : fwdDiffVec h v =
      fun x ↦ WithLp.toLp 2 fun i ↦ Dynamics.coordFwdDiff i h v x :=
    funext fun x ↦ fwdDiffVec_def h v x
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    (continuous_pi fun i ↦ continuous_fwdDiff h hv i)

private lemma continuous_bwdDiffVec (h : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : Continuous v) : Continuous (bwdDiffVec h v) := by
  have heq : bwdDiffVec h v =
      fun x ↦ WithLp.toLp 2 fun i ↦ Dynamics.coordBwdDiff i h v x :=
    funext fun x ↦ bwdDiffVec_def h v x
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    (continuous_pi fun i ↦ continuous_bwdDiff h hv i)

private lemma hasFDerivAt_toLp_fun {f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {L : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin d, HasFDerivAt (f i) (L i) x) :
    HasFDerivAt (fun y ↦ WithLp.toLp 2 fun i ↦ f i y)
      (∑ i : Fin d, (L i).smulRight (EuclideanSpace.single i (1 : ℝ))) x := by
  have heq : (fun y ↦ WithLp.toLp 2 fun i ↦ f i y) =
      fun y ↦ ∑ i : Fin d, f i y • EuclideanSpace.single i (1 : ℝ) := by
    ext y j
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  rw [heq]
  exact HasFDerivAt.fun_sum fun i _ ↦ (hf i).smul_const (EuclideanSpace.single i (1 : ℝ))

private lemma partialDeriv_fdStep_diff_pointwise {R h dt : ℝ} {Kg : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 1 F) (hM : IsMonotoneFDScheme R h dt F)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : LipschitzWith Kg v) (hKg : (Kg : ℝ) ≤ R)
    {x : EuclideanSpace ℝ (Fin d)} (hdx : DifferentiableAt ℝ v x)
    (hdp : ∀ i : Fin d, DifferentiableAt ℝ v (x + h • EuclideanSpace.single i 1))
    (hdm : ∀ i : Fin d, DifferentiableAt ℝ v (x - h • EuclideanSpace.single i 1)) :
    DifferentiableAt ℝ (fdStep F h dt v) x ∧
      ‖gradient (fdStep F h dt v) x - gradient v x‖ ≤
        dt * (numHamPartialSupNorm R F * ∑ j : Fin d, ∑ i : Fin d,
          (|EuclideanSpace.partialDeriv j (Dynamics.coordFwdDiff i h v) x| +
            |EuclideanSpace.partialDeriv j (Dynamics.coordBwdDiff i h v) x|)) := by
  let e (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  have hf_fwd (i : Fin d) :
      HasFDerivAt (Dynamics.coordFwdDiff i h v) (fderiv ℝ (Dynamics.coordFwdDiff i h v) x) x := by
    have heq : Dynamics.coordFwdDiff i h v = fun y ↦ h⁻¹ • (v (y + h • e i) - v y) := by
      ext y; rw [Dynamics.coordFwdDiff_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    have hd_sh : DifferentiableAt ℝ (fun y ↦ v (y + h • e i)) x :=
      (hdp i).comp x ((differentiableAt_id).add_const (h • e i))
    have hd_fwd : DifferentiableAt ℝ (Dynamics.coordFwdDiff i h v) x := by
      rw [heq]; exact (hd_sh.sub hdx).const_smul h⁻¹
    exact hd_fwd.hasFDerivAt
  have hf_bwd (i : Fin d) :
      HasFDerivAt (Dynamics.coordBwdDiff i h v) (fderiv ℝ (Dynamics.coordBwdDiff i h v) x) x := by
    have heq : Dynamics.coordBwdDiff i h v = fun y ↦ h⁻¹ • (v y - v (y - h • e i)) := by
      ext y; rw [Dynamics.coordBwdDiff_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    have hd_sh : DifferentiableAt ℝ (fun y ↦ v (y - h • e i)) x :=
      (hdm i).comp x ((differentiableAt_id).sub_const (h • e i))
    have hd_bwd : DifferentiableAt ℝ (Dynamics.coordBwdDiff i h v) x := by
      rw [heq]; exact (hdx.sub hd_sh).const_smul h⁻¹
    exact hd_bwd.hasFDerivAt
  let Lp := ∑ i : Fin d, (fderiv ℝ (Dynamics.coordFwdDiff i h v) x).smulRight (e i)
  let Lq := ∑ i : Fin d, (fderiv ℝ (Dynamics.coordBwdDiff i h v) x).smulRight (e i)
  have hvec_p : HasFDerivAt (fwdDiffVec h v) Lp x := by
    have heq : fwdDiffVec h v = fun y ↦ WithLp.toLp 2 fun i ↦ Dynamics.coordFwdDiff i h v y := by
      ext y i; exact fwdDiffVec_apply h v y i
    rw [heq]; exact hasFDerivAt_toLp_fun hf_fwd
  have hvec_q : HasFDerivAt (bwdDiffVec h v) Lq x := by
    have heq : bwdDiffVec h v = fun y ↦ WithLp.toLp 2 fun i ↦ Dynamics.coordBwdDiff i h v y := by
      ext y i; exact bwdDiffVec_apply h v y i
    rw [heq]; exact hasFDerivAt_toLp_fun hf_bwd
  let W : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ F (-fwdDiffVec h v y, bwdDiffVec h v y)
  have hW : HasFDerivAt W
      ((fderiv ℝ F (-fwdDiffVec h v x, bwdDiffVec h v x)).comp ((-Lp).prod Lq)) x :=
    (hF.differentiable one_ne_zero _).hasFDerivAt.comp x (hvec_p.neg.prodMk hvec_q)
  have hfd_step : fdStep F h dt v = v - dt • W := by
    ext y; simp [fdStep_apply, W, Pi.sub_apply, smul_eq_mul]
  have hdiff_step : DifferentiableAt ℝ (fdStep F h dt v) x := by
    rw [hfd_step]; exact hdx.sub (hW.differentiableAt.const_smul dt)
  refine ⟨hdiff_step, ?_⟩
  have hgrad_diff : gradient (fdStep F h dt v) x - gradient v x = -(dt • gradient W x) := by
    rw [hfd_step, TauCeti.gradient_sub hdx (hW.differentiableAt.const_smul dt),
      TauCeti.gradient_const_smul]
    simp only [starRingEnd_apply, star_trivial]
    abel
  rw [hgrad_diff, norm_neg, norm_smul, Real.norm_of_nonneg hM.dt_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ hM.dt_pos.le
  have hgradW_sum : gradient W x =
      ∑ j : Fin d, EuclideanSpace.partialDeriv j W x • e j := by
    have hrepr := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' (gradient W x)
    conv_lhs => rw [← hrepr]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.partialDeriv_eq_inner_gradient,
      real_inner_comm]
  have hnorm_gradW : ‖gradient W x‖ ≤ ∑ j : Fin d, |EuclideanSpace.partialDeriv j W x| := by
    rw [hgradW_sum]
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, show ‖e j‖ = 1 by simp [e, PiLp.norm_single], mul_one]
  refine hnorm_gradW.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hpq_mem : (-fwdDiffVec h v x, bwdDiffVec h v x) ∈ numHamBox d R := mem_numHamBox_iff.mpr
    ⟨fun i ↦ (abs_neg_fwdDiffVec_apply_le_of_lipschitzWith hv hM.h_pos x i).trans hKg,
     fun i ↦ by
       rw [bwdDiffVec_apply]
       exact (abs_bwdDiff_le_of_lipschitzWith hv hM.h_pos i x).trans hKg⟩
  have hpd_W : EuclideanSpace.partialDeriv j W x =
      ∑ i : Fin d,
        (numHamPartialP i F (-fwdDiffVec h v x, bwdDiffVec h v x) *
            (-EuclideanSpace.partialDeriv j (Dynamics.coordFwdDiff i h v) x) +
          numHamPartialQ i F (-fwdDiffVec h v x, bwdDiffVec h v x) *
            EuclideanSpace.partialDeriv j (Dynamics.coordBwdDiff i h v) x) := by
    rw [EuclideanSpace.partialDeriv_apply, hW.fderiv, ContinuousLinearMap.comp_apply,
      fderiv_numHam_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (((-Lp).prod Lq) (e j)).1 i =
        -EuclideanSpace.partialDeriv j (Dynamics.coordFwdDiff i h v) x := by
      simp [Lp, e, EuclideanSpace.partialDeriv_apply, EuclideanSpace.single, Pi.single_apply]
    have h2 : (((-Lp).prod Lq) (e j)).2 i =
        EuclideanSpace.partialDeriv j (Dynamics.coordBwdDiff i h v) x := by
      simp [Lq, e, EuclideanSpace.partialDeriv_apply, EuclideanSpace.single, Pi.single_apply]
    rw [h1, h2]
  rw [hpd_W]
  refine (Finset.abs_sum_le_sum_abs _ Finset.univ).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨hP, hQ⟩ := abs_numHamPartial_le hF hpq_mem i
  calc
    |numHamPartialP i F (-fwdDiffVec h v x, bwdDiffVec h v x) *
          (-EuclideanSpace.partialDeriv j (Dynamics.coordFwdDiff i h v) x) +
        numHamPartialQ i F (-fwdDiffVec h v x, bwdDiffVec h v x) *
          EuclideanSpace.partialDeriv j (Dynamics.coordBwdDiff i h v) x|
      ≤ |numHamPartialP i F (-fwdDiffVec h v x, bwdDiffVec h v x)| *
            |EuclideanSpace.partialDeriv j (Dynamics.coordFwdDiff i h v) x| +
          |numHamPartialQ i F (-fwdDiffVec h v x, bwdDiffVec h v x)| *
            |EuclideanSpace.partialDeriv j (Dynamics.coordBwdDiff i h v) x| := by
        simpa only [abs_mul, abs_neg] using abs_add_le
          (numHamPartialP i F (-fwdDiffVec h v x, bwdDiffVec h v x) *
            (-EuclideanSpace.partialDeriv j (Dynamics.coordFwdDiff i h v) x))
          (numHamPartialQ i F (-fwdDiffVec h v x, bwdDiffVec h v x) *
            EuclideanSpace.partialDeriv j (Dynamics.coordBwdDiff i h v) x)
    _ ≤ numHamPartialSupNorm R F *
            |EuclideanSpace.partialDeriv j (Dynamics.coordFwdDiff i h v) x| +
          numHamPartialSupNorm R F *
            |EuclideanSpace.partialDeriv j (Dynamics.coordBwdDiff i h v) x| := by
        gcongr
    _ = numHamPartialSupNorm R F *
          (|EuclideanSpace.partialDeriv j (Dynamics.coordFwdDiff i h v) x| +
            |EuclideanSpace.partialDeriv j (Dynamics.coordBwdDiff i h v) x|) := by ring

private lemma integrableOn_fundamentalCube_abs_partialDeriv_of_lip {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith L f) (j : Fin d) :
    IntegrableOn (fun x ↦ |EuclideanSpace.partialDeriv j f x|)
      (Dynamics.fundamentalCube d) volume := by
  have hm : Measurable (fun x ↦ |fderiv ℝ f x (EuclideanSpace.single j 1)|) :=
    continuous_abs.measurable.comp
      (measurable_fderiv_apply_const ℝ f (EuclideanSpace.single j 1))
  exact integrableOn_fundamentalCube_of_bounded hm.aestronglyMeasurable (M := (L : ℝ))
    fun x ↦ by rw [abs_abs]; exact EuclideanSpace.abs_partialDeriv_le_of_lipschitz j hf x

private lemma lipschitzWith_fwdDiff {K : ℝ≥0} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : LipschitzWith K v) {h : ℝ} (hh : 0 < h) (i : Fin d) :
    LipschitzWith (Real.toNNReal (2 * (K : ℝ) / h)) (Dynamics.coordFwdDiff i h v) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity),
    Dynamics.coordFwdDiff_apply, Dynamics.coordFwdDiff_apply]
  have h1 := hv.dist_le_mul (x + h • EuclideanSpace.single i 1)
    (y + h • EuclideanSpace.single i 1)
  have h2 := hv.dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm, add_sub_add_right_eq_sub] at h1
  rw [Real.dist_eq, dist_eq_norm] at h2
  have hsub : (v (x + h • EuclideanSpace.single i 1) - v x) / h -
      (v (y + h • EuclideanSpace.single i 1) - v y) / h =
      ((v (x + h • EuclideanSpace.single i 1) - v (y + h • EuclideanSpace.single i 1)) -
        (v x - v y)) / h := by ring
  rw [hsub, abs_div, abs_of_pos hh]
  refine (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h1 h2)) hh.le).trans_eq ?_
  ring

private lemma lipschitzWith_bwdDiff {K : ℝ≥0} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : LipschitzWith K v) {h : ℝ} (hh : 0 < h) (i : Fin d) :
    LipschitzWith (Real.toNNReal (2 * (K : ℝ) / h)) (Dynamics.coordBwdDiff i h v) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity),
    Dynamics.coordBwdDiff_apply, Dynamics.coordBwdDiff_apply]
  have h1 := hv.dist_le_mul x y
  have h2 := hv.dist_le_mul (x - h • EuclideanSpace.single i 1)
    (y - h • EuclideanSpace.single i 1)
  rw [Real.dist_eq, dist_eq_norm] at h1
  rw [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] at h2
  have hsub : (v x - v (x - h • EuclideanSpace.single i 1)) / h -
      (v y - v (y - h • EuclideanSpace.single i 1)) / h =
      ((v x - v y) -
        (v (x - h • EuclideanSpace.single i 1) - v (y - h • EuclideanSpace.single i 1))) / h := by
    ring
  rw [hsub, abs_div, abs_of_pos hh]
  refine (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h1 h2)) hh.le).trans_eq ?_
  ring

private lemma integrableOn_fundamentalCube_norm_gradient_fdScheme_sub {R h dt : ℝ} {Kg : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : LipschitzWith Kg g) (hKg : (Kg : ℝ) ≤ R) (n : ℕ) :
    IntegrableOn (fun x ↦ ‖gradient (fdScheme F g h dt (n + 1)) x -
        gradient (fdScheme F g h dt n) x‖) (Dynamics.fundamentalCube d) volume :=
  integrableOn_fundamentalCube_of_bounded
    ((TauCeti.measurable_gradient _).sub
      (TauCeti.measurable_gradient _)).norm.aestronglyMeasurable
    (M := (Kg : ℝ) + (Kg : ℝ)) fun x ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add
        (norm_gradient_fdScheme_le hM hg hKg (n + 1) x)
        (norm_gradient_fdScheme_le hM hg hKg n x))

theorem integral_norm_gradient_fdScheme_succ_sub_le {R h dt : ℝ} {Kg Cg : ℝ≥0}
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsNumericalHamiltonian H F) (hg : IsPaperInitialDatum Kg Cg g)
    (hKg : (Kg : ℝ) ≤ R) (hM : IsMonotoneFDScheme R h dt F) (n : ℕ) :
    ∫ x in Dynamics.fundamentalCube d,
        ‖gradient (fdScheme F g h dt (n + 1)) x - gradient (fdScheme F g h dt n) x‖ ≤
      dt * (numHamPartialSupNorm R F * ((d : ℝ) * (d : ℝ) * (8 * (Cg : ℝ)))) := by
  let v := fdScheme F g h dt n
  have hv_lip : LipschitzWith Kg v := lipschitzWith_fdScheme hM hg.lipschitzWith hKg n
  have hv_sc : Dynamics.IsPeriodicSemiConcaveDiff (2 * (Cg : ℝ)) v :=
    isPeriodicSemiConcaveDiff_fdScheme hF.contDiff_one hF.convexOn hM hg.lipschitzWith hKg
      hg.isPeriodicSemiConcaveDiff n
  have hae_diff : ∀ᵐ x ∂volume.restrict (Dynamics.fundamentalCube d),
      DifferentiableAt ℝ v x ∧
        (∀ i : Fin d, DifferentiableAt ℝ v (x + h • EuclideanSpace.single i 1)) ∧
        (∀ i : Fin d, DifferentiableAt ℝ v (x - h • EuclideanSpace.single i 1)) := by
    have h0 := ae_restrict_of_ae (s := Dynamics.fundamentalCube d)
      (hv_lip.ae_differentiableAt (μ := volume))
    have hp : ∀ᵐ x ∂volume.restrict (Dynamics.fundamentalCube d),
        ∀ i : Fin d, DifferentiableAt ℝ v (x + h • EuclideanSpace.single i 1) := by
      rw [ae_all_iff]
      intro i
      exact ae_restrict_of_ae ((measurePreserving_add_right volume
        (h • EuclideanSpace.single i (1 : ℝ))).quasiMeasurePreserving.ae
        (hv_lip.ae_differentiableAt (μ := volume)))
    have hm : ∀ᵐ x ∂volume.restrict (Dynamics.fundamentalCube d),
        ∀ i : Fin d, DifferentiableAt ℝ v (x - h • EuclideanSpace.single i 1) := by
      rw [ae_all_iff]
      intro i
      simpa only [sub_eq_add_neg] using ae_restrict_of_ae ((measurePreserving_add_right volume
        (-(h • EuclideanSpace.single i (1 : ℝ)))).quasiMeasurePreserving.ae
        (hv_lip.ae_differentiableAt (μ := volume)))
    filter_upwards [h0, hp, hm] with x hdx hdp hdm
    exact ⟨hdx, hdp, hdm⟩
  let RHS : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    dt * (numHamPartialSupNorm R F * ∑ j : Fin d, ∑ i : Fin d,
      (|EuclideanSpace.partialDeriv j (Dynamics.coordFwdDiff i h v) x| +
        |EuclideanSpace.partialDeriv j (Dynamics.coordBwdDiff i h v) x|))
  have hae_le : ∀ᵐ x ∂volume.restrict (Dynamics.fundamentalCube d),
      ‖gradient (fdScheme F g h dt (n + 1)) x - gradient v x‖ ≤ RHS x := by
    filter_upwards [hae_diff] with x ⟨hdx, hdp, hdm⟩
    simpa only [fdScheme_succ] using
      (partialDeriv_fdStep_diff_pointwise hF.contDiff_one hM hv_lip hKg hdx hdp hdm).2
  have hint_lhs := integrableOn_fundamentalCube_norm_gradient_fdScheme_sub hM hg.lipschitzWith
    hKg n
  have hint_fwd (i j : Fin d) :=
    integrableOn_fundamentalCube_abs_partialDeriv_of_lip
      (lipschitzWith_fwdDiff hv_lip hM.h_pos i) j
  have hint_bwd (i j : Fin d) :=
    integrableOn_fundamentalCube_abs_partialDeriv_of_lip
      (lipschitzWith_bwdDiff hv_lip hM.h_pos i) j
  have hint_term (j i : Fin d) : IntegrableOn
      (fun x ↦ |EuclideanSpace.partialDeriv j (Dynamics.coordFwdDiff i h v) x| +
        |EuclideanSpace.partialDeriv j (Dynamics.coordBwdDiff i h v) x|)
      (Dynamics.fundamentalCube d) volume := (hint_fwd i j).add (hint_bwd i j)
  have hint_rhs : IntegrableOn RHS (Dynamics.fundamentalCube d) volume :=
    ((integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦ hint_term j i).const_mul _).const_mul dt
  have hmono : ∫ x in Dynamics.fundamentalCube d,
      ‖gradient (fdScheme F g h dt (n + 1)) x - gradient v x‖ ≤
      ∫ x in Dynamics.fundamentalCube d, RHS x :=
    integral_mono_ae hint_lhs hint_rhs hae_le
  have hrhs_eq : ∫ x in Dynamics.fundamentalCube d, RHS x =
      dt * (numHamPartialSupNorm R F * ∑ j : Fin d, ∑ i : Fin d,
        ((∫ x in Dynamics.fundamentalCube d,
            |EuclideanSpace.partialDeriv j (Dynamics.coordFwdDiff i h v) x|) +
          (∫ x in Dynamics.fundamentalCube d,
            |EuclideanSpace.partialDeriv j (Dynamics.coordBwdDiff i h v) x|))) := by
    dsimp only [RHS]
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun i _ ↦ hint_term j i]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_term j i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact integral_add (hint_fwd i j) (hint_bwd i j)
  have hsum_le : ∑ j : Fin d, ∑ i : Fin d,
      ((∫ x in Dynamics.fundamentalCube d,
          |EuclideanSpace.partialDeriv j (Dynamics.coordFwdDiff i h v) x|) +
        (∫ x in Dynamics.fundamentalCube d,
          |EuclideanSpace.partialDeriv j (Dynamics.coordBwdDiff i h v) x|)) ≤
      (d : ℝ) * (d : ℝ) * (8 * (Cg : ℝ)) := by
    have h4 : 2 * max (2 * (Cg : ℝ)) 0 = 4 * (Cg : ℝ) := by
      rw [max_eq_left (by positivity : (0 : ℝ) ≤ 2 * (Cg : ℝ))]; ring
    calc
      ∑ j : Fin d, ∑ i : Fin d,
          ((∫ x in Dynamics.fundamentalCube d,
              |EuclideanSpace.partialDeriv j (Dynamics.coordFwdDiff i h v) x|) +
            (∫ x in Dynamics.fundamentalCube d,
              |EuclideanSpace.partialDeriv j (Dynamics.coordBwdDiff i h v) x|))
        ≤ ∑ _j : Fin d, ∑ _i : Fin d, (4 * (Cg : ℝ) + 4 * (Cg : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ add_le_add ?_ ?_
          · exact (Dynamics.integral_abs_partialDeriv_fwdDiff_le hv_lip.continuous hv_sc
              hM.h_pos i j).trans_eq h4
          · exact (Dynamics.integral_abs_partialDeriv_bwdDiff_le hv_lip.continuous hv_sc
              hM.h_pos i j).trans_eq h4
      _ = (d : ℝ) * (d : ℝ) * (8 * (Cg : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  refine hmono.trans (hrhs_eq ▸ ?_)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum_le (numHamPartialSupNorm_nonneg R hF.contDiff_one))
    hM.dt_pos.le

theorem integral_abs_ham_gradient_fdTimeInterp_sub_le {R h dt : ℝ} {Kg Cg MH : ℝ≥0}
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) (hg : IsPaperInitialDatum Kg Cg g)
    (hF : IsNumericalHamiltonian H F) (hKg : (Kg : ℝ) ≤ R) (hM : IsMonotoneFDScheme R h dt F)
    (hH_lip : LipschitzOnWith MH H (closedBall 0 Kg)) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt)) :
    ∫ x in Dynamics.fundamentalCube d,
        |H (gradient (fdTimeInterp F g h dt t) x) - H (gradient (fdScheme F g h dt n) x)| ≤
      (MH : ℝ) * (dt * (numHamPartialSupNorm R F * ((d : ℝ) * (d : ℝ) * (8 * (Cg : ℝ))))) := by
  have ht_nn : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg n) hM.dt_pos.le).trans ht.1
  have hu_lip : LipschitzWith Kg (fdTimeInterp F g h dt t) :=
    lipschitzWith_fdTimeInterp_space hM hg.lipschitzWith hKg ht_nn
  have hun_lip : LipschitzWith Kg (fdScheme F g h dt n) :=
    lipschitzWith_fdScheme hM hg.lipschitzWith hKg n
  have hun1_lip : LipschitzWith Kg (fdScheme F g h dt (n + 1)) :=
    lipschitzWith_fdScheme hM hg.lipschitzWith hKg (n + 1)
  have hθ : (t - (n : ℝ) * dt) / dt ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hM.dt_pos.le,
     (div_le_one hM.dt_pos).mpr (by
       have hle := ht.2
       rw [Nat.cast_add, Nat.cast_one] at hle
       linarith)⟩
  obtain ⟨CH, hCH⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg).exists_bound_of_continuousOn
      hH.continuous.continuousOn
  have hpt : ∀ᵐ x ∂volume.restrict (Dynamics.fundamentalCube d),
      |H (gradient (fdTimeInterp F g h dt t) x) - H (gradient (fdScheme F g h dt n) x)| ≤
        (MH : ℝ) *
          ‖gradient (fdScheme F g h dt (n + 1)) x - gradient (fdScheme F g h dt n) x‖ := by
    filter_upwards [ae_restrict_of_ae (hun_lip.ae_differentiableAt (μ := volume)),
      ae_restrict_of_ae (hun1_lip.ae_differentiableAt (μ := volume))] with x hx0 hx1
    have hm1 : gradient (fdTimeInterp F g h dt t) x ∈
        closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg :=
      mem_closedBall_zero_iff.mpr <| by
        rw [TauCeti.norm_gradient_eq_norm_fderiv]
        exact norm_fderiv_le_of_lipschitz ℝ hu_lip
    have hm2 : gradient (fdScheme F g h dt n) x ∈
        closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg :=
      mem_closedBall_zero_iff.mpr (norm_gradient_fdScheme_le hM hg.lipschitzWith hKg n x)
    have hH_sub : |H (gradient (fdTimeInterp F g h dt t) x) -
          H (gradient (fdScheme F g h dt n) x)| ≤
        (MH : ℝ) * ‖gradient (fdTimeInterp F g h dt t) x - gradient (fdScheme F g h dt n) x‖ := by
      rw [← Real.norm_eq_abs]
      simpa only [dist_eq_norm] using hH_lip.dist_le_mul _ hm1 _ hm2
    have hgr := gradient_fdTimeInterp_sub_eq F g h hM.dt_pos n ht hx0 hx1
    have hnorm_le : ‖gradient (fdTimeInterp F g h dt t) x - gradient (fdScheme F g h dt n) x‖ ≤
        ‖gradient (fdScheme F g h dt (n + 1)) x - gradient (fdScheme F g h dt n) x‖ := by
      rw [hgr, norm_smul, Real.norm_of_nonneg hθ.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
    exact hH_sub.trans (mul_le_mul_of_nonneg_left hnorm_le MH.coe_nonneg)
  have hint_lhs : IntegrableOn
      (fun x ↦ |H (gradient (fdTimeInterp F g h dt t) x) -
        H (gradient (fdScheme F g h dt n) x)|)
      (Dynamics.fundamentalCube d) volume :=
    integrableOn_fundamentalCube_of_bounded
      (continuous_abs.measurable.comp
        ((hH.continuous.measurable.comp (TauCeti.measurable_gradient _)).sub
          (hH.continuous.measurable.comp
            (TauCeti.measurable_gradient _)))).aestronglyMeasurable
      (M := CH + CH) fun x ↦ by
        rw [abs_abs]
        have hm1 : gradient (fdTimeInterp F g h dt t) x ∈
            closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg :=
          mem_closedBall_zero_iff.mpr <| by
            rw [TauCeti.norm_gradient_eq_norm_fderiv]
            exact norm_fderiv_le_of_lipschitz ℝ hu_lip
        have hm2 : gradient (fdScheme F g h dt n) x ∈
            closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg :=
          mem_closedBall_zero_iff.mpr (norm_gradient_fdScheme_le hM hg.lipschitzWith hKg n x)
        exact (abs_sub _ _).trans (add_le_add
          (by simpa [Real.norm_eq_abs] using hCH _ hm1)
          (by simpa [Real.norm_eq_abs] using hCH _ hm2))
  have hint_rhs : IntegrableOn
      (fun x ↦ (MH : ℝ) * ‖gradient (fdScheme F g h dt (n + 1)) x -
        gradient (fdScheme F g h dt n) x‖)
      (Dynamics.fundamentalCube d) volume :=
    (integrableOn_fundamentalCube_norm_gradient_fdScheme_sub hM hg.lipschitzWith hKg n).const_mul
      (MH : ℝ)
  calc
    ∫ x in Dynamics.fundamentalCube d,
        |H (gradient (fdTimeInterp F g h dt t) x) - H (gradient (fdScheme F g h dt n) x)|
      ≤ ∫ x in Dynamics.fundamentalCube d,
          (MH : ℝ) *
            ‖gradient (fdScheme F g h dt (n + 1)) x - gradient (fdScheme F g h dt n) x‖ :=
        integral_mono_ae hint_lhs hint_rhs hpt
    _ = (MH : ℝ) * ∫ x in Dynamics.fundamentalCube d,
          ‖gradient (fdScheme F g h dt (n + 1)) x - gradient (fdScheme F g h dt n) x‖ :=
        integral_const_mul _ _
    _ ≤ (MH : ℝ) * (dt * (numHamPartialSupNorm R F * ((d : ℝ) * (d : ℝ) * (8 * (Cg : ℝ))))) :=
        mul_le_mul_of_nonneg_left
          (integral_norm_gradient_fdScheme_succ_sub_le hF hg hKg hM n) MH.coe_nonneg

theorem integral_abs_ham_sub_numHam_fdScheme_le {R h dt : ℝ} {Kg Cg : ℝ≥0}
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) (hg : IsPaperInitialDatum Kg Cg g)
    (hF : IsNumericalHamiltonian H F) (hKg : (Kg : ℝ) ≤ R) (hM : IsMonotoneFDScheme R h dt F)
    (n : ℕ) :
    ∫ x in Dynamics.fundamentalCube d,
        |H (gradient (fdScheme F g h dt n) x) -
          F (-fwdDiffVec h (fdScheme F g h dt n) x, bwdDiffVec h (fdScheme F g h dt n) x)| ≤
      (8 * (d : ℝ) * numHamPartialSupNorm R F * (Cg : ℝ)) * h := by
  let v := fdScheme F g h dt n
  have hv_lip : LipschitzWith Kg v := lipschitzWith_fdScheme hM hg.lipschitzWith hKg n
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      |H (gradient v x) - F (-fwdDiffVec h v x, bwdDiffVec h v x)| ≤
        numHamPartialSupNorm R F * ∑ i : Fin d,
          (|Dynamics.coordFwdDiff i h v x - EuclideanSpace.partialDeriv i v x| +
            |Dynamics.coordBwdDiff i h v x - EuclideanSpace.partialDeriv i v x|) := by
    have hmem1 : (-gradient v x, gradient v x) ∈ numHamBox d R := mem_numHamBox_iff.mpr
      ⟨fun i ↦ by
         rw [PiLp.neg_apply, abs_neg, ← Real.norm_eq_abs]
         exact (PiLp.norm_apply_le _ i).trans
           ((norm_gradient_fdScheme_le hM hg.lipschitzWith hKg n x).trans hKg),
       fun i ↦ by
         rw [← Real.norm_eq_abs]
         exact (PiLp.norm_apply_le _ i).trans
           ((norm_gradient_fdScheme_le hM hg.lipschitzWith hKg n x).trans hKg)⟩
    have hmem2' :=
      mem_numHamBox_iff.mp (fdScheme_slopes_mem_numHamBox hM hg.lipschitzWith hKg n x)
    have hmem2 : (-fwdDiffVec h v x, bwdDiffVec h v x) ∈ numHamBox d R :=
      mem_numHamBox_iff.mpr ⟨fun i ↦ (hmem2'.1 i).trans hKg, fun i ↦ (hmem2'.2 i).trans hKg⟩
    have hsub := abs_numHam_sub_le_sum hF.contDiff_one hmem1 hmem2
    rw [abs_sub_comm, hF.consistent (gradient v x)] at hsub
    refine hsub.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpd_eq : gradient v x i = EuclideanSpace.partialDeriv i v x := by
      rw [EuclideanSpace.partialDeriv_eq_inner_gradient, real_inner_comm,
        EuclideanSpace.inner_single_left]
      simp only [starRingEnd_apply, star_one, one_mul]
    rw [PiLp.neg_apply, PiLp.neg_apply, fwdDiffVec_apply, bwdDiffVec_apply, hpd_eq,
      show (-Dynamics.coordFwdDiff i h v x) - (-EuclideanSpace.partialDeriv i v x) =
        -(Dynamics.coordFwdDiff i h v x - EuclideanSpace.partialDeriv i v x) by ring, abs_neg]
  obtain ⟨CH, hCH⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg).exists_bound_of_continuousOn
      hH.continuous.continuousOn
  have hc_fwdVec : Continuous (fwdDiffVec h v) := continuous_fwdDiffVec h hv_lip.continuous
  have hc_bwdVec : Continuous (bwdDiffVec h v) := continuous_bwdDiffVec h hv_lip.continuous
  have hint_lhs : IntegrableOn
      (fun x ↦ |H (gradient v x) - F (-fwdDiffVec h v x, bwdDiffVec h v x)|)
      (Dynamics.fundamentalCube d) volume :=
    integrableOn_fundamentalCube_of_bounded
      (continuous_abs.measurable.comp
        ((hH.continuous.measurable.comp (TauCeti.measurable_gradient _)).sub
          (hF.contDiff_one.continuous.measurable.comp
            (hc_fwdVec.neg.measurable.prodMk hc_bwdVec.measurable)))).aestronglyMeasurable
      (M := CH + numHamSupNorm Kg F) fun x ↦ by
        rw [abs_abs]
        have hm1 : gradient v x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg :=
          mem_closedBall_zero_iff.mpr (norm_gradient_fdScheme_le hM hg.lipschitzWith hKg n x)
        have hm2 := fdScheme_slopes_mem_numHamBox hM hg.lipschitzWith hKg n x
        exact (abs_sub _ _).trans (add_le_add
          (by simpa [Real.norm_eq_abs] using hCH _ hm1)
          (abs_le_numHamSupNorm hF.contDiff_one.continuous hm2))
  have hi1 (i : Fin d) : IntegrableOn
      (fun x ↦ |Dynamics.coordFwdDiff i h v x - EuclideanSpace.partialDeriv i v x|)
      (Dynamics.fundamentalCube d) volume :=
    integrableOn_fundamentalCube_of_bounded
      (continuous_abs.measurable.comp
        ((continuous_fwdDiff h hv_lip.continuous i).measurable.sub
          (measurable_fderiv_apply_const ℝ v
            (EuclideanSpace.single i 1)))).aestronglyMeasurable
      (M := (Kg : ℝ) + (Kg : ℝ)) fun x ↦ by
        rw [abs_abs]
        exact (abs_sub _ _).trans (add_le_add
          (abs_fwdDiff_le_of_lipschitzWith hv_lip hM.h_pos i x)
          (EuclideanSpace.abs_partialDeriv_le_of_lipschitz i hv_lip x))
  have hi2 (i : Fin d) : IntegrableOn
      (fun x ↦ |Dynamics.coordBwdDiff i h v x - EuclideanSpace.partialDeriv i v x|)
      (Dynamics.fundamentalCube d) volume :=
    integrableOn_fundamentalCube_of_bounded
      (continuous_abs.measurable.comp
        ((continuous_bwdDiff h hv_lip.continuous i).measurable.sub
          (measurable_fderiv_apply_const ℝ v
            (EuclideanSpace.single i 1)))).aestronglyMeasurable
      (M := (Kg : ℝ) + (Kg : ℝ)) fun x ↦ by
        rw [abs_abs]
        exact (abs_sub _ _).trans (add_le_add
          (abs_bwdDiff_le_of_lipschitzWith hv_lip hM.h_pos i x)
          (EuclideanSpace.abs_partialDeriv_le_of_lipschitz i hv_lip x))
  have hi (i : Fin d) : IntegrableOn
      (fun x ↦ |Dynamics.coordFwdDiff i h v x - EuclideanSpace.partialDeriv i v x| +
        |Dynamics.coordBwdDiff i h v x - EuclideanSpace.partialDeriv i v x|)
      (Dynamics.fundamentalCube d) volume := (hi1 i).add (hi2 i)
  have hint_rhs : IntegrableOn (fun x ↦ numHamPartialSupNorm R F * ∑ i : Fin d,
      (|Dynamics.coordFwdDiff i h v x - EuclideanSpace.partialDeriv i v x| +
        |Dynamics.coordBwdDiff i h v x - EuclideanSpace.partialDeriv i v x|))
      (Dynamics.fundamentalCube d) volume :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hi i).const_mul _
  have hmono := integral_mono hint_lhs hint_rhs hpt
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hi i] at hmono
  refine hmono.trans ?_
  have hsum_bd : ∑ i : Fin d, ∫ x in Dynamics.fundamentalCube d,
      (|Dynamics.coordFwdDiff i h v x - EuclideanSpace.partialDeriv i v x| +
        |Dynamics.coordBwdDiff i h v x - EuclideanSpace.partialDeriv i v x|) ≤
      (d : ℝ) * (8 * (Cg : ℝ) * h) := by
    calc
      ∑ i : Fin d, ∫ x in Dynamics.fundamentalCube d,
          (|Dynamics.coordFwdDiff i h v x - EuclideanSpace.partialDeriv i v x| +
            |Dynamics.coordBwdDiff i h v x - EuclideanSpace.partialDeriv i v x|)
        ≤ ∑ _i : Fin d, (8 * (Cg : ℝ) * h) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [integral_add (hi1 i) (hi2 i)]
          have hfd := fdScheme_finite_difference_l1_bound hg hF hKg hM n i
          linarith only [hfd.1, hfd.2]
      _ = (d : ℝ) * (8 * (Cg : ℝ) * h) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hsum_bd
    (numHamPartialSupNorm_nonneg R hF.contDiff_one)).trans_eq (by ring)

end StepDiffAndResidualBounds

/-! ### Viscosity Solution Semiconcavity and A.E. Hamilton–Jacobi Identity -/

section ViscosityAE

variable {d : ℕ}

local instance instIsAddHaarMeasureVolumeSpaceTimeAE :
    (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

theorem isPeriodicSemiConcaveDiff_of_isForwardHJViscositySolution
    {Kg Cg : ℝ≥0} {T : ℝ} {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) (hg : IsPaperInitialDatum Kg Cg g) (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsForwardHJViscositySolution H g T u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Dynamics.IsPeriodicSemiConcaveDiff (2 * (Cg : ℝ)) (u t) := by
  have heq : u t = Dynamics.hopfLaxConvex H g t :=
    funext fun x ↦ hu.eq_hopfLaxConvex hH.convexOn hg.isLatticePeriodic hg.lipschitzWith hT ht x
  rw [heq]
  exact hg.isPeriodicSemiConcaveDiff.hopfLaxConvex hg.continuous hH.convexOn t

private lemma abs_projIcc_sub_le {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (s r : ℝ) :
    |(Set.projIcc t₀ t₁ ht s : ℝ) - (Set.projIcc t₀ t₁ ht r : ℝ)| ≤ |s - r| := by
  have hs_val : (Set.projIcc t₀ t₁ ht s : ℝ) = max t₀ (min t₁ s) := by rw [Set.projIcc]
  have hr_val : (Set.projIcc t₀ t₁ ht r : ℝ) = max t₀ (min t₁ r) := by rw [Set.projIcc]
  rw [hs_val, hr_val]
  exact (abs_max_sub_max_le_max t₀ (min t₁ s) t₀ (min t₁ r)).trans <|
    max_le (by simp) ((abs_min_sub_min_le_max t₁ s t₁ r).trans (max_le (by simp) le_rfl))

theorem ae_deriv_add_hamiltonian_eq_zero_of_isForwardHJViscositySolution
    {Kg : ℝ≥0} {T : ℝ} {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : Continuous H) (hg_per : Dynamics.IsLatticePeriodic g) (hg_lip : LipschitzWith Kg g)
    (hT : 0 < T) {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsForwardHJViscositySolution H g T u) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × ℝ
        ∂volume.restrict (Dynamics.fundamentalCube d ×ˢ Set.Ioo 0 T),
      deriv (fun s ↦ u s p.1) p.2 + H (gradient (u p.2) p.1) = 0 := by
  obtain ⟨hMH_nn, hu_lip, hu_tlip⟩ := viscosity_lipschitz_regularity hH hg_per hg_lip hT hu
  set M_H := sSup ((fun p ↦ |H p|) '' closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg)
  let w : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ u (Set.projIcc 0 T hT.le p.2 : ℝ) p.1
  have hw_lip : LipschitzWith (Real.toNNReal ((Kg : ℝ) + M_H)) w := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (add_nonneg Kg.coe_nonneg hMH_nn)]
    let tp : ℝ := (Set.projIcc 0 T hT.le p.2 : ℝ)
    let tq : ℝ := (Set.projIcc 0 T hT.le q.2 : ℝ)
    have htp : tp ∈ Set.Icc 0 T := (Set.projIcc 0 T hT.le p.2).2
    have htq : tq ∈ Set.Icc 0 T := (Set.projIcc 0 T hT.le q.2).2
    have h1 : |u tp p.1 - u tp q.1| ≤ (Kg : ℝ) * ‖p.1 - q.1‖ := by
      rw [← Real.norm_eq_abs]
      simpa only [dist_eq_norm] using (hu_lip tp htp).dist_le_mul p.1 q.1
    have h2 : |u tp q.1 - u tq q.1| ≤ M_H * |tp - tq| := hu_tlip tp htp tq htq q.1
    have hpx : ‖p.1 - q.1‖ ≤ dist p q := by rw [← dist_eq_norm]; exact le_max_left _ _
    have hpt : |tp - tq| ≤ dist p q :=
      (abs_projIcc_sub_le hT.le p.2 q.2).trans (by simp [Real.dist_eq, Prod.dist_eq])
    calc
      |w p - w q| ≤ |u tp p.1 - u tp q.1| + |u tp q.1 - u tq q.1| := abs_sub_le _ _ _
      _ ≤ (Kg : ℝ) * ‖p.1 - q.1‖ + M_H * |tp - tq| := add_le_add h1 h2
      _ ≤ (Kg : ℝ) * dist p q + M_H * dist p q :=
          add_le_add (mul_le_mul_of_nonneg_left hpx Kg.coe_nonneg)
            (mul_le_mul_of_nonneg_left hpt hMH_nn)
      _ = ((Kg : ℝ) + M_H) * dist p q := by ring
  have hrad := ae_restrict_of_ae (s := Dynamics.fundamentalCube d ×ˢ Set.Ioo 0 T)
    (hw_lip.ae_differentiableAt (μ := volume))
  have hmem := ae_restrict_mem (μ := (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)))
    (Dynamics.measurableSet_fundamentalCube.prod (measurableSet_Ioo (a := (0 : ℝ)) (b := T)))
  rcases isForwardHJViscositySolution_iff.mp hu with ⟨hu_cont, -, -, hu_sol⟩
  filter_upwards [hrad, hmem] with p hdp hp_mem
  have hdiff_u : DifferentiableAt ℝ (Function.uncurry u) (p.2, p.1) := by
    let swap : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × ℝ := fun q ↦ (q.2, q.1)
    have hev : w ∘ swap =ᶠ[𝓝 (p.2, p.1)] Function.uncurry u := by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp_mem.2, trivial⟩] with q hq
      dsimp only [Function.comp_apply, swap, w]
      rw [Set.projIcc_of_mem hT.le (Ioo_subset_Icc_self hq.1)]
      rfl
    have hswap : DifferentiableAt ℝ swap (p.2, p.1) :=
      differentiableAt_snd.prodMk differentiableAt_fst
    exact (DifferentiableAt.comp (p.2, p.1) hdp hswap).congr_of_eventuallyEq hev.symm
  have hHc : Continuous (Function.uncurry fun (_ : EuclideanSpace ℝ (Fin d))
      (q : EuclideanSpace ℝ (Fin d)) ↦ H q) :=
    hH.comp continuous_snd
  exact deriv_add_eq_zero_of_isEvolutiveHJSolutionOn_of_differentiableAt
    hHc isOpen_Ioo (hu_cont.mono (Set.prod_mono Ioo_subset_Icc_self subset_rfl))
    hu_sol hp_mem.2 p.1 hdiff_u

end ViscosityAE

/-! ### Theorem 2.6 ($L^1$ Rate) and Corollary 2.7 ($L^p$ Rate) -/

section MainEstimates

variable {d : ℕ}

private lemma aestronglyMeasurable_and_ae_timeDeriv_le_of_spaceTimeLip {T Kx Kt : ℝ}
    (hT : 0 ≤ T) (hKx : 0 ≤ Kx) (hKt : 0 ≤ Kt) {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u t x - u s y| ≤ Kx * ‖x - y‖ + Kt * |t - s|) :
    AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ deriv (fun s ↦ u s p.1) p.2)
        ((volume.restrict (Dynamics.fundamentalCube d)).prod (volume.restrict (Set.Ioo 0 T))) ∧
      ∀ᵐ p ∂((volume.restrict (Dynamics.fundamentalCube d)).prod
          (volume.restrict (Set.Ioo 0 T))),
        |deriv (fun s ↦ u s p.1) p.2| ≤ Kt := by
  have hprod : (volume.restrict (Dynamics.fundamentalCube d)).prod
      (volume.restrict (Set.Ioo 0 T)) =
      (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).restrict
        (Dynamics.fundamentalCube d ×ˢ Set.Ioo 0 T) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hcd (k : ℕ) : ContDiff ℝ ∞ (spaceTimeMollify u 0 T k) :=
    contDiff_spaceTimeMollify hT (continuousOn_of_spaceTimeLip hKx hKt hu) k
  have hae : ∀ᵐ p ∂((volume.restrict (Dynamics.fundamentalCube d)).prod
      (volume.restrict (Set.Ioo 0 T))),
      Tendsto (fun k ↦ deriv (fun s ↦ spaceTimeMollify u 0 T k (p.1, s)) p.2) atTop
        (𝓝 (deriv (fun s ↦ u s p.1) p.2)) := by
    rw [hprod]; exact ae_tendsto_timeDeriv_spaceTimeMollify hT hKx hKt hu
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ ?_) hae, ?_⟩
  · have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        deriv (fun s ↦ spaceTimeMollify u 0 T k (p.1, s)) p.2) =
        fun p ↦ fderiv ℝ (spaceTimeMollify u 0 T k) p (0, 1) := funext fun p ↦
      (((hcd k).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
    rw [heq]
    exact (((hcd k).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  · filter_upwards [hae] with p hp
    exact le_of_tendsto hp.abs (Eventually.of_forall fun k ↦
      abs_deriv_spaceTimeMollify_le hT hKx hKt hu k p.1 p.2)

private lemma aestronglyMeasurable_and_ae_gradient_le_of_spaceTimeLip {T Kx Kt : ℝ}
    (hT : 0 ≤ T) (hKx : 0 ≤ Kx) (hKt : 0 ≤ Kt) {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u t x - u s y| ≤ Kx * ‖x - y‖ + Kt * |t - s|) :
    AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ gradient (u p.2) p.1)
        ((volume.restrict (Dynamics.fundamentalCube d)).prod (volume.restrict (Set.Ioo 0 T))) ∧
      ∀ᵐ p ∂((volume.restrict (Dynamics.fundamentalCube d)).prod
          (volume.restrict (Set.Ioo 0 T))),
        ‖gradient (u p.2) p.1‖ ≤ Kx := by
  have hprod : (volume.restrict (Dynamics.fundamentalCube d)).prod
      (volume.restrict (Set.Ioo 0 T)) =
      (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).restrict
        (Dynamics.fundamentalCube d ×ˢ Set.Ioo 0 T) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hcd (k : ℕ) : ContDiff ℝ ∞ (spaceTimeMollify u 0 T k) :=
    contDiff_spaceTimeMollify hT (continuousOn_of_spaceTimeLip hKx hKt hu) k
  have hae : ∀ᵐ p ∂((volume.restrict (Dynamics.fundamentalCube d)).prod
      (volume.restrict (Set.Ioo 0 T))),
      Tendsto (fun k ↦ gradient (fun y ↦ spaceTimeMollify u 0 T k (y, p.2)) p.1) atTop
        (𝓝 (gradient (u p.2) p.1)) := by
    rw [hprod]; exact ae_tendsto_gradient_spaceTimeMollify hT hKx hKt hu
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ ?_) hae, ?_⟩
  · exact (contDiff_spatialGradient (n := 0)
      ((hcd k).of_le (by simp))).continuous.aestronglyMeasurable
  · filter_upwards [hae] with p hp
    exact le_of_tendsto hp.norm (Eventually.of_forall fun k ↦
      norm_gradient_spaceTimeMollify_le hT hKx hKt hu k p.1 p.2)

/-- **Theorem 2.6 (`\label{thm:stima_L1_finitediff}`, lines 384–496): Adjoint $L^1$ Error
Estimate `O(h + Δt)` for the Semi-Discrete Finite-Difference Scheme**. -/
theorem thm_stima_L1_finitediff {d : ℕ} {Kg Cg : ℝ≥0} {R T : ℝ}
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) (hg : IsPaperInitialDatum Kg Cg g)
    (hF : IsNumericalHamiltonian H F) (hKg : (Kg : ℝ) ≤ R) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {h dt : ℝ} {N : ℕ}, (N : ℝ) * dt = T → IsMonotoneFDScheme R h dt F →
        ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsForwardHJViscositySolution H g T u →
          ∀ n : ℕ, n ≤ N →
            ∫ x in Dynamics.fundamentalCube d,
              |fdScheme F g h dt n x - u ((n : ℝ) * dt) x| ≤ C * (h + dt) := by
  obtain ⟨MH, hMH_lip⟩ := hH.exists_lipschitzOnWith_closedBall 0 Kg
  let M_H : ℝ := sSup ((fun p ↦ |H p|) '' closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg)
  let M_F : ℝ := numHamSupNorm Kg F
  let C_grad : ℝ := numHamPartialSupNorm R F * ((d : ℝ) * (d : ℝ) * (8 * (Cg : ℝ)))
  let C_I1 : ℝ := (MH : ℝ) * C_grad
  let C_I2 : ℝ := 8 * (d : ℝ) * numHamPartialSupNorm R F * (Cg : ℝ)
  let C_exp : ℝ := Real.exp (transportDivConst H (2 * (Cg : ℝ)) (Kg : ℝ) * T)
  let C : ℝ := C_exp * (T * (C_I1 + C_I2) + 1) + 1
  have hLF_nn : 0 ≤ numHamPartialSupNorm R F := numHamPartialSupNorm_nonneg R hF.contDiff_one
  have hC_grad_nn : 0 ≤ C_grad := by dsimp only [C_grad]; positivity
  have hCI1_nn : 0 ≤ C_I1 := mul_nonneg MH.coe_nonneg hC_grad_nn
  have hCI2_nn : 0 ≤ C_I2 := by dsimp only [C_I2]; positivity
  have hCexp_pos : 0 < C_exp := Real.exp_pos _
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun {h dt N} hNT hM u hu n hn ↦ ?_⟩
  have hh := hM.h_pos
  have hdt := hM.dt_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [fdScheme_zero, Nat.cast_zero, zero_mul,
      (isForwardHJViscositySolution_iff.mp hu).2.2.1, sub_self, abs_zero, integral_zero]
    exact mul_nonneg hC_pos.le (add_pos hh hdt).le
  obtain ⟨hMH_nn, hu_lip, hu_tlip⟩ :=
    viscosity_lipschitz_regularity hH.continuous hg.isLatticePeriodic hg.lipschitzWith hT hu
  have hMF_nn : 0 ≤ M_F := numHamSupNorm_nonneg Kg hF.contDiff_one.continuous
  let Kt : ℝ := max M_H M_F
  have hKt_nn : 0 ≤ Kt := le_max_of_le_left hMH_nn
  let u_ε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fdTimeInterp F g h dt
  let τ : ℝ := (n : ℝ) * dt
  have hτ_pos : 0 < τ := mul_pos (Nat.cast_pos.mpr hn_pos) hdt
  have hτ_le_T : τ ≤ T := by
    rw [← hNT]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt.le
  have huε_lip_T : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u_ε t x - u_ε s y| ≤ (Kg : ℝ) * ‖x - y‖ + Kt * |t - s| := fun t ht s hs x y ↦ by
    have hsp := (lipschitzWith_fdTimeInterp_space hM hg.lipschitzWith hKg ht.1).dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at hsp
    have htm := abs_fdTimeInterp_sub_time_le hF.contDiff_one.continuous hM hg.lipschitzWith hKg
      ht.1 hs.1 y
    have htri := abs_sub_le (u_ε t x) (u_ε t y) (u_ε s y)
    have hMF_le : M_F * |t - s| ≤ Kt * |t - s| :=
      mul_le_mul_of_nonneg_right (le_max_right M_H M_F) (abs_nonneg _)
    linarith
  have hu_lip_T : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u t x - u s y| ≤ (Kg : ℝ) * ‖x - y‖ + Kt * |t - s| := fun t ht s hs x y ↦ by
    have hsp := (hu_lip t ht).dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at hsp
    have htm := hu_tlip t ht s hs y
    have htri := abs_sub_le (u t x) (u t y) (u s y)
    have hMH_le : M_H * |t - s| ≤ Kt * |t - s| :=
      mul_le_mul_of_nonneg_right (le_max_left M_H M_F) (abs_nonneg _)
    linarith
  have hIcc_sub : Set.Icc 0 τ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hτ_le_T
  have hdual := lipschitz_backwardTransportDuality_l1_le (t₀ := 0) (t₁ := τ) hτ_pos.le
    hH.contDiff hH.convexOn (u₁ := u_ε) (u₂ := u) Kg.coe_nonneg hKt_nn
    (fun t ht s hs x y ↦ huε_lip_T t (hIcc_sub ht) s (hIcc_sub hs) x y)
    (fun t ht s hs x y ↦ hu_lip_T t (hIcc_sub ht) s (hIcc_sub hs) x y)
    (fun t ht ↦ isPeriodicSemiConcaveDiff_fdTimeInterp hF hM hg hKg ht.1)
    (fun t ht ↦ isPeriodicSemiConcaveDiff_of_isForwardHJViscositySolution hH hg hT hu
      (hIcc_sub ht))
  have hlhs_eq : (∫ x in Dynamics.fundamentalCube d, |u_ε τ x - u τ x|) =
      ∫ x in Dynamics.fundamentalCube d, |fdScheme F g h dt n x - u ((n : ℝ) * dt) x| :=
    setIntegral_congr_fun Dynamics.measurableSet_fundamentalCube fun x _ ↦ by
      dsimp only [u_ε, τ]; rw [fdTimeInterp_nat_mul F g h hdt n x]
  have hinit_zero : (∫ x in Dynamics.fundamentalCube d, |u_ε 0 x - u 0 x|) = 0 := by
    have hz : (fun x ↦ |u_ε 0 x - u 0 x|) = fun _ ↦ (0 : ℝ) := funext fun x ↦ by
      dsimp only [u_ε]
      rw [fdTimeInterp_zero, (isForwardHJViscositySolution_iff.mp hu).2.2.1 x, sub_self, abs_zero]
    rw [hz, integral_zero]
  rw [hlhs_eq, hinit_zero, zero_add, sub_zero] at hdual
  let Q : Set (EuclideanSpace ℝ (Fin d)) := Dynamics.fundamentalCube d
  let I : Set ℝ := Set.Ioo 0 T
  let μQ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Q
  let μI : Measure ℝ := volume.restrict I
  have hfinQ : IsFiniteMeasure μQ := ⟨by
    rw [Measure.restrict_apply_univ, Dynamics.volume_fundamentalCube]; exact ENNReal.one_lt_top⟩
  have hfinI : IsFiniteMeasure μI :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨hm1, hbd_dt_ε⟩ :=
    aestronglyMeasurable_and_ae_timeDeriv_le_of_spaceTimeLip hT.le Kg.coe_nonneg hKt_nn huε_lip_T
  obtain ⟨hm2, hbd_dt_u⟩ :=
    aestronglyMeasurable_and_ae_timeDeriv_le_of_spaceTimeLip hT.le Kg.coe_nonneg hKt_nn hu_lip_T
  obtain ⟨hm3, hbd_g_ε⟩ :=
    aestronglyMeasurable_and_ae_gradient_le_of_spaceTimeLip hT.le Kg.coe_nonneg hKt_nn huε_lip_T
  obtain ⟨hm4, hbd_g_u⟩ :=
    aestronglyMeasurable_and_ae_gradient_le_of_spaceTimeLip hT.le Kg.coe_nonneg hKt_nn hu_lip_T
  have hbdd_H : BddAbove ((fun p ↦ |H p|) '' closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg) :=
    ((isCompact_closedBall 0 Kg).image hH.continuous.abs).bddAbove
  let Rfn : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦
    abs ((deriv (fun s ↦ u_ε s p.1) p.2 + H (gradient (u_ε p.2) p.1)) -
      (deriv (fun s ↦ u s p.1) p.2 + H (gradient (u p.2) p.1)))
  have hR_int : Integrable Rfn (μQ.prod μI) := by
    have hmR : AEStronglyMeasurable Rfn (μQ.prod μI) :=
      continuous_abs.comp_aestronglyMeasurable
        ((hm1.add (hH.continuous.comp_aestronglyMeasurable hm3)).sub
          (hm2.add (hH.continuous.comp_aestronglyMeasurable hm4)))
    have hbd_R : ∀ᵐ p ∂(μQ.prod μI), ‖Rfn p‖ ≤ 2 * (Kt + M_H) := by
      filter_upwards [hbd_dt_ε, hbd_dt_u, hbd_g_ε, hbd_g_u] with p h1 h2 h3 h4
      rw [Real.norm_eq_abs, abs_abs]
      have hH1 : |H (gradient (u_ε p.2) p.1)| ≤ M_H :=
        le_csSup hbdd_H ⟨_, mem_closedBall_zero_iff.mpr h3, rfl⟩
      have hH2 : |H (gradient (u p.2) p.1)| ≤ M_H :=
        le_csSup hbdd_H ⟨_, mem_closedBall_zero_iff.mpr h4, rfl⟩
      exact (abs_sub _ _).trans
        ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans (by linarith))
    exact (integrable_const (2 * (Kt + M_H))).mono' hmR hbd_R
  have hR_int_sub (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      Integrable Rfn (μQ.prod (volume.restrict (Set.Ioo a b))) :=
    hR_int.mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono (Set.Ioo_subset_Ioo ha hb) le_rfl))
  have hR_ivl (m : ℕ) (hm : m < n) :
      IntervalIntegrable (fun t ↦ ∫ x in Q, Rfn (x, t)) volume
        ((m : ℝ) * dt) (((m + 1 : ℕ) : ℝ) * dt) := by
    have ha : 0 ≤ (m : ℝ) * dt := mul_nonneg (Nat.cast_nonneg m) hdt.le
    have hab : (m : ℝ) * dt ≤ ((m + 1 : ℕ) : ℝ) * dt :=
      mul_le_mul_of_nonneg_right (by norm_cast; omega) hdt.le
    have hb : ((m + 1 : ℕ) : ℝ) * dt ≤ T := by
      rw [← hNT]
      exact mul_le_mul_of_nonneg_right (by norm_cast; omega) hdt.le
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (hR_int_sub ((m : ℝ) * dt) (((m + 1 : ℕ) : ℝ) * dt) ha hab hb).integral_prod_right
  have hsplit : (∫ t in (0 : ℝ)..τ, ∫ x in Q, Rfn (x, t)) =
      ∑ m ∈ Finset.range n, ∫ t in ((m : ℝ) * dt)..(((m + 1 : ℕ) : ℝ) * dt),
        ∫ x in Q, Rfn (x, t) := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ) * dt) (μ := volume)
      (f := fun t ↦ ∫ x in Q, Rfn (x, t)) hR_ivl
    simpa [τ] using hadj.symm
  have hstep_bound (m : ℕ) (hm : m < n) :
      (∫ t in ((m : ℝ) * dt)..(((m + 1 : ℕ) : ℝ) * dt), ∫ x in Q, Rfn (x, t)) ≤
        C_I1 * dt ^ 2 + C_I2 * h * dt := by
    let a : ℝ := (m : ℝ) * dt
    let b : ℝ := ((m + 1 : ℕ) : ℝ) * dt
    let Im : Set ℝ := Set.Ioo a b
    let μIm : Measure ℝ := volume.restrict Im
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg m) hdt.le
    have hab : a ≤ b := mul_le_mul_of_nonneg_right (by norm_cast; omega) hdt.le
    have hbT : b ≤ T := by
      rw [← hNT]
      exact mul_le_mul_of_nonneg_right (by norm_cast; omega) hdt.le
    have hba : b - a = dt := by
      dsimp only [a, b]; rw [Nat.cast_add, Nat.cast_one]; ring
    have hfinIm : IsFiniteMeasure μIm :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have hprod_m : μQ.prod μIm =
        (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).restrict (Q ×ˢ Im) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hR_m_int : Integrable Rfn (μQ.prod μIm) := hR_int_sub a b ha hab hbT
    have hIm_sub : Im ⊆ I := Set.Ioo_subset_Ioo ha hbT
    have hle_prod : μQ.prod μIm ≤ μQ.prod μI :=
      Measure.prod_mono le_rfl (Measure.restrict_mono hIm_sub le_rfl)
    have hae_pde : ∀ᵐ p ∂(μQ.prod μIm),
        deriv (fun s ↦ u s p.1) p.2 + H (gradient (u p.2) p.1) = 0 := by
      rw [hprod_m]
      exact ae_mono (Measure.restrict_mono (Set.prod_mono subset_rfl hIm_sub) le_rfl)
        (ae_deriv_add_hamiltonian_eq_zero_of_isForwardHJViscositySolution hH.continuous
          hg.isLatticePeriodic hg.lipschitzWith hT hu)
    let v := fdScheme F g h dt m
    let E1 : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦
      |H (gradient (u_ε p.2) p.1) - H (gradient v p.1)|
    let E2 : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦
      |H (gradient v p.1) - F (-fwdDiffVec h v p.1, bwdDiffVec h v p.1)|
    have hv_lip : LipschitzWith Kg v := lipschitzWith_fdScheme hM hg.lipschitzWith hKg m
    have hE1_int : Integrable E1 (μQ.prod μIm) := by
      have hm_uε_g : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ gradient (u_ε p.2) p.1) (μQ.prod μIm) :=
        hm3.mono_measure hle_prod
      have hm_v_g : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ gradient v p.1) (μQ.prod μIm) :=
        ((TauCeti.measurable_gradient v).comp measurable_fst).aestronglyMeasurable
      have hmE1 : AEStronglyMeasurable E1 (μQ.prod μIm) :=
        continuous_abs.comp_aestronglyMeasurable
          ((hH.continuous.comp_aestronglyMeasurable hm_uε_g).sub
            (hH.continuous.comp_aestronglyMeasurable hm_v_g))
      have hbdE1 : ∀ᵐ p ∂(μQ.prod μIm), ‖E1 p‖ ≤ 2 * M_H := by
        rw [hprod_m]
        filter_upwards
          [ae_restrict_mem (Dynamics.measurableSet_fundamentalCube.prod measurableSet_Ioo)]
          with p hp
        rw [Real.norm_eq_abs, abs_abs]
        have hp_nn : 0 ≤ p.2 := ha.trans hp.2.1.le
        have hnorm1 : ‖gradient (u_ε p.2) p.1‖ ≤ Kg := by
          rw [TauCeti.norm_gradient_eq_norm_fderiv]
          exact norm_fderiv_le_of_lipschitz ℝ
            (lipschitzWith_fdTimeInterp_space hM hg.lipschitzWith hKg hp_nn)
        have hnorm2 : ‖gradient v p.1‖ ≤ Kg :=
          norm_gradient_fdScheme_le hM hg.lipschitzWith hKg m p.1
        have hH1 : |H (gradient (u_ε p.2) p.1)| ≤ M_H :=
          le_csSup hbdd_H ⟨_, mem_closedBall_zero_iff.mpr hnorm1, rfl⟩
        have hH2 : |H (gradient v p.1)| ≤ M_H :=
          le_csSup hbdd_H ⟨_, mem_closedBall_zero_iff.mpr hnorm2, rfl⟩
        exact (abs_sub _ _).trans (by linarith)
      exact (integrable_const (2 * M_H)).mono' hmE1 hbdE1
    have hE2_int : Integrable E2 (μQ.prod μIm) := by
      have hc_fwdVec : Continuous (fwdDiffVec h v) := continuous_fwdDiffVec h hv_lip.continuous
      have hc_bwdVec : Continuous (bwdDiffVec h v) := continuous_bwdDiffVec h hv_lip.continuous
      have hmE2 : AEStronglyMeasurable E2 (μQ.prod μIm) :=
        (continuous_abs.measurable.comp
          ((hH.continuous.measurable.comp
              ((TauCeti.measurable_gradient v).comp measurable_fst)).sub
            (hF.contDiff_one.continuous.measurable.comp
              ((hc_fwdVec.neg.measurable.comp measurable_fst).prodMk
                (hc_bwdVec.measurable.comp measurable_fst))))).aestronglyMeasurable
      have hbdE2 : ∀ᵐ p ∂(μQ.prod μIm), ‖E2 p‖ ≤ M_H + M_F := Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        have hH1 : |H (gradient v p.1)| ≤ M_H :=
          le_csSup hbdd_H ⟨_, mem_closedBall_zero_iff.mpr
            (norm_gradient_fdScheme_le hM hg.lipschitzWith hKg m p.1), rfl⟩
        have hF1 : |F (-fwdDiffVec h v p.1, bwdDiffVec h v p.1)| ≤ M_F :=
          abs_le_numHamSupNorm hF.contDiff_one.continuous
            (fdScheme_slopes_mem_numHamBox hM hg.lipschitzWith hKg m p.1)
        exact (abs_sub _ _).trans (add_le_add hH1 hF1)
      exact (integrable_const (M_H + M_F)).mono' hmE2 hbdE2
    have hae_le_m : ∀ᵐ p ∂(μQ.prod μIm), Rfn p ≤ E1 p + E2 p := by
      have hmem_m : ∀ᵐ p ∂(μQ.prod μIm), p ∈ Q ×ˢ Im := by
        rw [hprod_m]
        exact ae_restrict_mem (Dynamics.measurableSet_fundamentalCube.prod measurableSet_Ioo)
      filter_upwards [hae_pde, hmem_m] with p hpde hp_mem
      have hdt_eq := deriv_fdTimeInterp_time F g h hdt m hp_mem.2 p.1
      dsimp only [Rfn, E1, E2, v]
      rw [hpde, sub_zero, hdt_eq]
      have hrew : -F (-fwdDiffVec h (fdScheme F g h dt m) p.1,
            bwdDiffVec h (fdScheme F g h dt m) p.1) + H (gradient (u_ε p.2) p.1) =
          (H (gradient (u_ε p.2) p.1) - H (gradient (fdScheme F g h dt m) p.1)) +
            (H (gradient (fdScheme F g h dt m) p.1) -
              F (-fwdDiffVec h (fdScheme F g h dt m) p.1,
                bwdDiffVec h (fdScheme F g h dt m) p.1)) := by ring
      rw [hrew]
      exact abs_add_le _ _
    have hmono_prod : ∫ p, Rfn p ∂(μQ.prod μIm) ≤
        (∫ p, E1 p ∂(μQ.prod μIm)) + ∫ p, E2 p ∂(μQ.prod μIm) :=
      (integral_mono_ae hR_m_int (hE1_int.add hE2_int) hae_le_m).trans_eq
        (integral_add hE1_int hE2_int)
    have hprod_ivl {G : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hG : Integrable G (μQ.prod μIm)) :
        (∫ t in a..b, ∫ x in Q, G (x, t)) = ∫ p, G p ∂(μQ.prod μIm) := by
      rw [integral_prod_symm _ hG, intervalIntegral.integral_of_le hab,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hE1_ivl_int : IntervalIntegrable (fun t ↦ ∫ x in Q, E1 (x, t)) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hE1_int.integral_prod_right
    have hE1_bd : (∫ t in a..b, ∫ x in Q, E1 (x, t)) ≤ C_I1 * dt ^ 2 := by
      have hslice : ∀ t ∈ Set.Icc a b, (∫ x in Q, E1 (x, t)) ≤ C_I1 * dt := fun t ht ↦
        (integral_abs_ham_gradient_fdTimeInterp_sub_le hH hg hF hKg hM hMH_lip m ht).trans_eq
          (by dsimp only [C_I1, C_grad]; ring)
      calc
        (∫ t in a..b, ∫ x in Q, E1 (x, t))
          ≤ ∫ _t in a..b, (C_I1 * dt) :=
            intervalIntegral.integral_mono_on hab hE1_ivl_int intervalIntegrable_const hslice
        _ = C_I1 * dt ^ 2 := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hba]; ring
    have hE2_bd : (∫ t in a..b, ∫ x in Q, E2 (x, t)) ≤ C_I2 * h * dt := by
      have hconst_x : (∫ x in Q, E2 (x, 0)) ≤ C_I2 * h :=
        integral_abs_ham_sub_numHam_fdScheme_le hH hg hF hKg hM m
      have heq_t : (fun t ↦ ∫ x in Q, E2 (x, t)) = fun _ ↦ ∫ x in Q, E2 (x, 0) :=
        funext fun _ ↦ rfl
      rw [heq_t, intervalIntegral.integral_const, smul_eq_mul, hba]
      exact (mul_le_mul_of_nonneg_left hconst_x hdt.le).trans_eq (by ring)
    rw [hprod_ivl hR_m_int]
    exact hmono_prod.trans (by rw [← hprod_ivl hE1_int, ← hprod_ivl hE2_int]; linarith)
  have hres_tot : (∫ t in (0 : ℝ)..τ, ∫ x in Q, Rfn (x, t)) ≤ T * (C_I1 + C_I2) * (h + dt) := by
    rw [hsplit]
    calc
      ∑ m ∈ Finset.range n, ∫ t in ((m : ℝ) * dt)..(((m + 1 : ℕ) : ℝ) * dt),
          ∫ x in Q, Rfn (x, t)
        ≤ ∑ m ∈ Finset.range n, (C_I1 * dt ^ 2 + C_I2 * h * dt) :=
          Finset.sum_le_sum fun m hm ↦ hstep_bound m (Finset.mem_range.mp hm)
      _ = τ * (C_I1 * dt + C_I2 * h) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, τ]; ring
      _ ≤ T * ((C_I1 + C_I2) * (h + dt)) :=
          mul_le_mul hτ_le_T (by nlinarith) (by positivity) hT.le
      _ = T * (C_I1 + C_I2) * (h + dt) := by ring
  have hexp_le : Real.exp (transportDivConst H (2 * (Cg : ℝ)) (Kg : ℝ) * τ) ≤ C_exp :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hτ_le_T (transportDivConst_nonneg hH.contDiff _ Kg.coe_nonneg))
  have hres_nn : 0 ≤ ∫ t in (0 : ℝ)..τ, ∫ x in Q, Rfn (x, t) := by
    rw [intervalIntegral.integral_of_le hτ_pos.le]
    exact setIntegral_nonneg measurableSet_Ioc fun t _ ↦
      setIntegral_nonneg Dynamics.measurableSet_fundamentalCube fun x _ ↦ abs_nonneg _
  have hmul_le : Real.exp (transportDivConst H (2 * (Cg : ℝ)) (Kg : ℝ) * τ) *
      (∫ t in (0 : ℝ)..τ, ∫ x in Q, Rfn (x, t)) ≤ C_exp * (T * (C_I1 + C_I2) * (h + dt)) :=
    mul_le_mul hexp_le hres_tot hres_nn hCexp_pos.le
  refine hdual.trans (hmul_le.trans ?_)
  dsimp only [C]
  have h1 : (0 : ℝ) ≤ h + dt := (add_pos hh hdt).le
  nlinarith [mul_nonneg hCexp_pos.le h1]

private lemma continuous_fdScheme_sub_visc {Kg : ℝ≥0} {R T h dt : ℝ} {N : ℕ}
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : LipschitzWith Kg g) (hKg : (Kg : ℝ) ≤ R)
    (hNT : (N : ℝ) * dt = T) (hM : IsMonotoneFDScheme R h dt F)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsForwardHJViscositySolution H g T u)
    {n : ℕ} (hn : n ≤ N) :
    Continuous (fun x ↦ fdScheme F g h dt n x - u ((n : ℝ) * dt) x) := by
  have hn_mem : (n : ℝ) * dt ∈ Set.Icc 0 T := by
    refine ⟨mul_nonneg (Nat.cast_nonneg n) hM.dt_pos.le, ?_⟩
    rw [← hNT]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hM.dt_pos.le
  have hcont_u : Continuous (u ((n : ℝ) * dt)) :=
    (isForwardHJViscositySolution_iff.mp hu).1.comp_continuous
      (continuous_const.prodMk continuous_id) fun x ↦ ⟨hn_mem, trivial⟩
  exact (lipschitzWith_fdScheme hM hg hKg n).continuous.sub hcont_u

/-- `eLpNorm ... 1` version of Theorem 2.6 on `fundamentalCube d`:
`‖u_n^ε - u(·, n * dt)‖_{L^1(\mathbb{T}^d)} ≤ C * (h + dt)` uniformly for `n ≤ N`. -/
theorem thm_stima_L1_finitediff_eLpNorm {d : ℕ} {Kg Cg : ℝ≥0} {R T : ℝ}
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) (hg : IsPaperInitialDatum Kg Cg g)
    (hF : IsNumericalHamiltonian H F) (hKg : (Kg : ℝ) ≤ R) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {h dt : ℝ} {N : ℕ}, (N : ℝ) * dt = T → IsMonotoneFDScheme R h dt F →
        ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsForwardHJViscositySolution H g T u →
          ∀ n : ℕ, n ≤ N →
            eLpNorm (fun x ↦ fdScheme F g h dt n x - u ((n : ℝ) * dt) x) 1
                (volume.restrict (Dynamics.fundamentalCube d)) ≤
              ENNReal.ofReal (C * (h + dt)) := by
  obtain ⟨C, hC_pos, hC⟩ := thm_stima_L1_finitediff hH hg hF hKg hT
  refine ⟨C, hC_pos, fun {h dt N} hNT hM u hu n hn ↦ ?_⟩
  have hcont := continuous_fdScheme_sub_visc hg.lipschitzWith hKg hNT hM hu hn
  have hint : IntegrableOn (fun x ↦ |fdScheme F g h dt n x - u ((n : ℝ) * dt) x|)
      (Dynamics.fundamentalCube d) volume := by
    rw [IntegrableOn, Dynamics.fundamentalCube_def, ← MeasureTheory.unitCubeIco_def,
      volume_restrict_unitCubeIco_eq]
    exact hcont.abs.continuousOn.integrableOn_compact (isCompact_unitCube d)
  rw [eLpNorm_one_eq_lintegral_eNorm hcont.aestronglyMeasurable]
  have hlin : (∫⁻ x in Dynamics.fundamentalCube d,
        ‖fdScheme F g h dt n x - u ((n : ℝ) * dt) x‖ₑ) =
      ENNReal.ofReal (∫ x in Dynamics.fundamentalCube d,
        |fdScheme F g h dt n x - u ((n : ℝ) * dt) x|) := by
    have heq : (fun x ↦ ‖fdScheme F g h dt n x - u ((n : ℝ) * dt) x‖ₑ) =
        fun x ↦ ENNReal.ofReal |fdScheme F g h dt n x - u ((n : ℝ) * dt) x| := by
      ext x; exact Real.eNorm_eq_ofReal_abs _
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  rw [hlin]
  exact ENNReal.ofReal_le_ofReal (hC hNT hM u hu n hn)

/-- **Corollary 2.7 (`\label{cor:stima_Lp}`, lines 499–517): $L^p$ Convergence Rate
`O((h + Δt)^{1/2 + 1/(2p)})` for `1 ≤ p ≤ ∞`**. -/
theorem cor_stima_Lp {d : ℕ} {Kg Cg : ℝ≥0} {R T : ℝ}
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) (hg : IsPaperInitialDatum Kg Cg g)
    (hF : IsNumericalHamiltonian H F) (hKg : (Kg : ℝ) ≤ R) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : ℝ≥0∞, 1 ≤ p →
        ∀ {h dt : ℝ} {N : ℕ}, (N : ℝ) * dt = T → IsMonotoneFDScheme R h dt F →
          ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsForwardHJViscositySolution H g T u →
            ∀ n : ℕ, n ≤ N →
              eLpNorm (fun x ↦ fdScheme F g h dt n x - u ((n : ℝ) * dt) x) p
                  (volume.restrict (Dynamics.fundamentalCube d)) ≤
                ENNReal.ofReal (C * (h + dt) ^ (1 / 2 + 1 / (2 * p.toReal))) := by
  obtain ⟨C1, hC1_pos, hC1⟩ := thm_stima_L1_finitediff hH hg hF hKg hT
  obtain ⟨C2, hC2_pos, hC2⟩ := thm_Linfty_estimate hH hg hF hKg hT
  let C : ℝ := max C1 C2
  have hC_pos : 0 < C := lt_max_of_lt_left hC1_pos
  refine ⟨C, hC_pos, fun p hp {h dt N} hNT hM u hu n hn ↦ ?_⟩
  have hε_pos : 0 < h + dt := add_pos hM.h_pos hM.dt_pos
  have hcont := continuous_fdScheme_sub_visc hg.lipschitzWith hKg hNT hM hu hn
  have hl1 : ∫ x in Dynamics.fundamentalCube d,
      |fdScheme F g h dt n x - u ((n : ℝ) * dt) x| ≤ C * (h + dt) :=
    (hC1 hNT hM u hu n hn).trans (mul_le_mul_of_nonneg_right (le_max_left C1 C2) hε_pos.le)
  have hlinf : ∀ x, |fdScheme F g h dt n x - u ((n : ℝ) * dt) x| ≤ C * (h + dt) ^ (1 / 2 : ℝ) :=
    fun x ↦ by
      rw [← Real.sqrt_eq_rpow]
      exact (hC2 hNT hM u hu n hn x).trans
        (mul_le_mul_of_nonneg_right (le_max_right C1 C2) (Real.sqrt_nonneg _))
  have hinterp := eLpNorm_fundamentalCube_le_of_l1_linf hp hcont.aestronglyMeasurable
    (mul_nonneg hC_pos.le hε_pos.le)
    (mul_nonneg hC_pos.le (Real.rpow_nonneg hε_pos.le _)) hl1 hlinf
  refine hinterp.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  set r : ℝ := p.toReal⁻¹
  rw [Real.mul_rpow hC_pos.le hε_pos.le,
    Real.mul_rpow hC_pos.le (Real.rpow_nonneg hε_pos.le _),
    ← Real.rpow_mul hε_pos.le]
  calc
    C ^ r * (h + dt) ^ r * (C ^ (1 - r) * (h + dt) ^ ((1 / 2 : ℝ) * (1 - r)))
      = (C ^ r * C ^ (1 - r)) * ((h + dt) ^ r * (h + dt) ^ ((1 / 2 : ℝ) * (1 - r))) := by ring
    _ = C ^ (r + (1 - r)) * (h + dt) ^ (r + (1 / 2 : ℝ) * (1 - r)) := by
        rw [← Real.rpow_add hC_pos, ← Real.rpow_add hε_pos]
    _ = C * (h + dt) ^ (1 / 2 + 1 / (2 * p.toReal)) := by
        rw [show r + (1 - r) = 1 by ring, Real.rpow_one]
        congr 2
        dsimp only [r]
        rw [div_eq_mul_inv (1 : ℝ) (2 * p.toReal), mul_inv, one_mul]
        ring

end MainEstimates

end Papers.arxiv_2512_24051
