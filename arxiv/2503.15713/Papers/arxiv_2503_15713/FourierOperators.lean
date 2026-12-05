module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dyachenko, Dmitry E. Pelinovsky,
   "Bifurcations of unstable eigenvalues for Stokes waves derived from conserved energy",
   arXiv:2503.15713 (v1), https://arxiv.org/abs/2503.15713. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Periodic Sobolev Spaces and Pseudo-Differential Operators on $\mathbb{T}$

This module sets up the $2\pi$-periodic Sobolev Hilbert spaces $H^m_{\mathrm{per}}(\mathbb{T})$
(`Hper m`), the normalized $L^2(\mathbb{T})$ inner product $\langle f, g \rangle$, parity
subspaces of even and odd periodic functions, and the bounded Fourier multiplier operators:
* spatial differentiation $\partial_u : H^{m+1}_{\mathrm{per}}(\mathbb{T}) \toL[\mathbb{R}]
  H^m_{\mathrm{per}}(\mathbb{T})$ (`derivOp`),
* periodic Hilbert transform $\mathcal{H} : H^m_{\mathrm{per}}(\mathbb{T}) \toL[\mathbb{R}]
  H^m_{\mathrm{per}}(\mathbb{T})$ (`hilbertOp`),
* Dirichlet-to-Neumann / positive pseudo-differential operator $K = -\mathcal{H}\partial_u :
  H^{m+1}_{\mathrm{per}}(\mathbb{T}) \toL[\mathbb{R}] H^m_{\mathrm{per}}(\mathbb{T})$ (`kOp`),
* zero-mean pseudoinverse $K^{-1}_0 : H^m_{\mathrm{per}}(\mathbb{T}) \toL[\mathbb{R}]
  H^{m+1}_{\mathrm{per}}(\mathbb{T})$ (`kInv0`).

## Main declarations

* `Papers.arxiv_2503_15713.Hper`, `Papers.arxiv_2503_15713.inner0`,
  `Papers.arxiv_2503_15713.norm0`: $2\pi$-periodic Sobolev spaces and normalized inner product.
* `Papers.arxiv_2503_15713.IsEvenPeriodic`, `Papers.arxiv_2503_15713.IsOddPeriodic`,
  `Papers.arxiv_2503_15713.inner0_eq_zero_of_even_odd`: even and odd Fourier parity predicates
  and orthogonality.
* `Papers.arxiv_2503_15713.derivOp`, `Papers.arxiv_2503_15713.hilbertOp`,
  `Papers.arxiv_2503_15713.kOp`, `Papers.arxiv_2503_15713.kInv0`: periodic differentiation,
  Hilbert transform, positive operator $K$, and zero-mean pseudoinverse $K^{-1}_0$.
* `Papers.arxiv_2503_15713.neg_hilbertOp_derivOp`,
  `Papers.arxiv_2503_15713.hilbertOp_sq_of_zeroMean`,
  `Papers.arxiv_2503_15713.inner0_hilbertOp_skew`, `Papers.arxiv_2503_15713.inner0_kOp_symm`,
  `Papers.arxiv_2503_15713.inner0_kOp_nonneg`, `Papers.arxiv_2503_15713.ker_kOp_iff`,
  `Papers.arxiv_2503_15713.exists_kOp_eq_iff`: operator identities, symmetry, skew-adjointness,
  kernel characterization, and Fredholm solvability for $K$.

## Source correspondence

* `main.tex`:
  * Fourier symbols of $\mathcal{H}$ and $K = -\mathcal{H}\partial_u$,
    $\mathcal{H}^2 = -\mathrm{Id}$ on zero-mean functions, $K 1 = 0$,
    $\mathrm{Ker}(K) = \mathrm{span}(1)$, and normalized inner product
    $\langle f, g \rangle = \frac{1}{2\pi}\oint \bar{f}(u) g(u)\, du$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2503_15713

/-- Scoped witness that the fundamental period `2 * Real.pi` is strictly positive. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-- The $2\pi$-periodic Sobolev Hilbert space $H^m_{\mathrm{per}}(\mathbb{T})$ of order `m : ℕ`. -/
abbrev Hper (m : ℕ) : Type :=
  PeriodicSobolev 1 (2 * Real.pi) m

/-- Integer wavevector `![n]` in `Fin 1 → ℤ`. -/
def mode1 (n : ℤ) : Fin 1 → ℤ :=
  ![n]

/-- Definitional unfolding of `mode1`. -/
theorem mode1_def (n : ℤ) : mode1 n = ![n] := rfl

/-- Evaluation of `mode1 n` at `0`. -/
@[simp]
theorem mode1_zero (n : ℤ) : mode1 n 0 = n := rfl

/-- Negation of `mode1 n`. -/
@[simp]
theorem neg_mode1 (n : ℤ) : -mode1 n = mode1 (-n) := by
  ext i
  fin_cases i
  rfl

/-- Every `k : Fin 1 → ℤ` equals `mode1 (k 0)`. -/
theorem eq_mode1 (k : Fin 1 → ℤ) : k = mode1 (k 0) := by
  ext i
  fin_cases i
  rfl

/-- Squared periodic frequency weight on $[0, 2\pi]$ equals `(k 0 : ℝ) ^ 2`. -/
@[simp]
theorem periodicFreqSq_two_pi (k : Fin 1 → ℤ) :
    periodicFreqSq (2 * Real.pi) k = (k 0 : ℝ) ^ 2 := by
  rw [periodicFreqSq_def, Fin.sum_univ_one]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hdiv : 2 * Real.pi * (k 0 : ℝ) / (2 * Real.pi) = (k 0 : ℝ) := by
    field_simp [hpi]
  rw [hdiv]

/-- Integer sign function `sgn : ℤ → ℝ` taking values `-1`, `0`, `1`. -/
def intSgn (n : ℤ) : ℝ :=
  if 0 < n then 1 else if n < 0 then -1 else 0

/-- Definitional unfolding of `intSgn`. -/
theorem intSgn_def (n : ℤ) :
    intSgn n = if 0 < n then 1 else if n < 0 then -1 else 0 := rfl

/-- `intSgn 0 = 0`. -/
@[simp]
theorem intSgn_zero : intSgn 0 = 0 := by
  simp [intSgn_def]

/-- `intSgn (-n) = -intSgn n`. -/
@[simp]
theorem intSgn_neg (n : ℤ) : intSgn (-n) = -intSgn n := by
  simp only [intSgn_def, Left.neg_pos_iff, Left.neg_neg_iff]
  by_cases hp : 0 < n
  · have hn : ¬ n < 0 := not_lt.2 hp.le
    simp [hp, hn]
  · by_cases hn : n < 0
    · simp [hp, hn]
    · simp [hp, hn]

/-- `intSgn n * (n : ℝ) = |(n : ℝ)|`. -/
theorem intSgn_mul_cast (n : ℤ) : intSgn n * (n : ℝ) = |(n : ℝ)| := by
  simp only [intSgn_def]
  by_cases hp : 0 < n
  · have hpr : (0 : ℝ) < (n : ℝ) := Int.cast_pos.2 hp
    simp [hp, abs_of_pos hpr]
  · by_cases hn : n < 0
    · have hnr : (n : ℝ) < 0 := Int.cast_lt_zero.2 hn
      simp [hp, hn, abs_of_neg hnr]
    · have hz : n = 0 := le_antisymm (not_lt.1 hp) (not_lt.1 hn)
      subst hz
      simp

/-- `intSgn n * intSgn n = if n = 0 then 0 else 1`. -/
theorem intSgn_sq (n : ℤ) : intSgn n * intSgn n = if n = 0 then 0 else 1 := by
  simp only [intSgn_def]
  by_cases hp : 0 < n
  · simp [hp, hp.ne']
  · by_cases hn : n < 0
    · simp [hp, hn, hn.ne]
    · have hz : n = 0 := le_antisymm (not_lt.1 hp) (not_lt.1 hn)
      subst hz
      simp

/-- `|intSgn n| ≤ 1`. -/
theorem abs_intSgn_le_one (n : ℤ) : |intSgn n| ≤ 1 := by
  simp only [intSgn_def]
  split_ifs <;> norm_num

/-- Normalized $L^2(\mathbb{T})$ inner product
$\langle f, g \rangle = \frac{1}{2\pi}\oint f g\,du$. -/
def inner0 (f g : Hper 0) : ℝ :=
  (2 * Real.pi)⁻¹ * ⟪f, g⟫_ℝ

/-- Definitional unfolding of `inner0`. -/
theorem inner0_def (f g : Hper 0) : inner0 f g = (2 * Real.pi)⁻¹ * ⟪f, g⟫_ℝ := rfl

/-- Normalized $L^2(\mathbb{T})$ norm $\|f\|_{L^2} = \sqrt{\langle f, f \rangle}$. -/
def norm0 (f : Hper 0) : ℝ :=
  Real.sqrt (inner0 f f)

/-- Definitional unfolding of `norm0`. -/
theorem norm0_def (f : Hper 0) : norm0 f = Real.sqrt (inner0 f f) := rfl

/-- Symmetry of `inner0`. -/
theorem inner0_comm (f g : Hper 0) : inner0 f g = inner0 g f := by
  simp only [inner0_def, real_inner_comm]

/-- Left additivity of `inner0`. -/
theorem inner0_add_left (f₁ f₂ g : Hper 0) :
    inner0 (f₁ + f₂) g = inner0 f₁ g + inner0 f₂ g := by
  simp only [inner0_def, inner_add_left, mul_add]

/-- Right additivity of `inner0`. -/
theorem inner0_add_right (f g₁ g₂ : Hper 0) :
    inner0 f (g₁ + g₂) = inner0 f g₁ + inner0 f g₂ := by
  simp only [inner0_def, inner_add_right, mul_add]

/-- Left scalar multiplication of `inner0`. -/
theorem inner0_smul_left (r : ℝ) (f g : Hper 0) : inner0 (r • f) g = r * inner0 f g := by
  simp only [inner0_def, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Right scalar multiplication of `inner0`. -/
theorem inner0_smul_right (r : ℝ) (f g : Hper 0) : inner0 f (r • g) = r * inner0 f g := by
  simp only [inner0_def, inner_smul_right]
  ring

/-- Left negation of `inner0`. -/
theorem inner0_neg_left (f g : Hper 0) : inner0 (-f) g = -inner0 f g := by
  simpa only [neg_one_smul, neg_one_mul] using inner0_smul_left (-1) f g

/-- Right negation of `inner0`. -/
theorem inner0_neg_right (f g : Hper 0) : inner0 f (-g) = -inner0 f g := by
  simpa only [neg_one_smul, neg_one_mul] using inner0_smul_right (-1) f g

/-- Left subtraction of `inner0`. -/
theorem inner0_sub_left (f₁ f₂ g : Hper 0) :
    inner0 (f₁ - f₂) g = inner0 f₁ g - inner0 f₂ g := by
  rw [sub_eq_add_neg, inner0_add_left, inner0_neg_left, sub_eq_add_neg]

/-- Right subtraction of `inner0`. -/
theorem inner0_sub_right (f g₁ g₂ : Hper 0) :
    inner0 f (g₁ - g₂) = inner0 f g₁ - inner0 f g₂ := by
  rw [sub_eq_add_neg, inner0_add_right, inner0_neg_right, sub_eq_add_neg]

/-- Parseval series for `inner0 f g`:
`inner0 f g = ∑' k : Fin 1 → ℤ, (cos_k f * cos_k g + sin_k f * sin_k g)`. -/
theorem inner0_eq_tsum (f g : Hper 0) :
    inner0 f g = ∑' k : Fin 1 → ℤ,
      (torusCosCoeff f.val k * torusCosCoeff g.val k +
        torusSinCoeff f.val k * torusSinCoeff g.val k) := by
  rw [inner0_def, PeriodicSobolev.inner_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  simp only [pow_one, pow_zero, mul_one]
  field_simp [hpi]

/-- `inner0 f f` is nonnegative. -/
theorem inner0_self_nonneg (f : Hper 0) : 0 ≤ inner0 f f := by
  rw [inner0_def]
  exact mul_nonneg (inv_nonneg.2 Real.two_pi_pos.le) real_inner_self_nonneg

/-- `inner0 f f = 0` iff `f = 0`. -/
@[simp]
theorem inner0_self_eq_zero {f : Hper 0} : inner0 f f = 0 ↔ f = 0 := by
  rw [inner0_def, mul_eq_zero, inv_eq_zero, or_iff_right Real.two_pi_pos.ne',
    inner_self_eq_zero]

/-- `norm0 f ^ 2 = inner0 f f`. -/
theorem norm0_sq (f : Hper 0) : norm0 f ^ 2 = inner0 f f :=
  Real.sq_sqrt (inner0_self_nonneg f)

/-- `norm0 f` is nonnegative. -/
theorem norm0_nonneg (f : Hper 0) : 0 ≤ norm0 f :=
  Real.sqrt_nonneg _

/-- `0 < norm0 f` iff `f ≠ 0`. -/
theorem norm0_pos_iff {f : Hper 0} : 0 < norm0 f ↔ f ≠ 0 := by
  rw [norm0_def, Real.sqrt_pos, lt_iff_le_and_ne, and_iff_right (inner0_self_nonneg f),
    ne_comm, ne_eq, inner0_self_eq_zero]

/-- `norm0 f ^ 2` is positive when `f ≠ 0`. -/
theorem norm0_sq_pos {f : Hper 0} (hf : f ≠ 0) : 0 < norm0 f ^ 2 :=
  sq_pos_of_pos (norm0_pos_iff.2 hf)

/-- The constant function `1` in `Hper m`. -/
def constOne (m : ℕ) : Hper m :=
  PeriodicSobolev.ofRealFourierCoeffs
    (fun k ↦ if k = 0 then 1 else 0)
    (fun _ ↦ 0)
    (fun k ↦ by by_cases hk : k = 0 <;> simp [hk])
    (fun _ ↦ by simp)
    (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp only [Finset.mem_singleton] at hk
      simp [hk])

/-- Cosine Fourier coefficients of `constOne m`. -/
@[simp]
theorem torusCosCoeff_constOne (m : ℕ) (k : Fin 1 → ℤ) :
    torusCosCoeff (constOne m).val k = if k = 0 then 1 else 0 := by
  unfold constOne
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Sine Fourier coefficients of `constOne m`. -/
@[simp]
theorem torusSinCoeff_constOne (m : ℕ) (k : Fin 1 → ℤ) :
    torusSinCoeff (constOne m).val k = 0 := by
  unfold constOne
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- `toLower` maps `constOne m₂` to `constOne m₁`. -/
@[simp]
theorem toLower_constOne {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    PeriodicSobolev.toLower h (constOne m₂) = constOne m₁ := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · simp [PeriodicSobolev.val_toLower]
  · simp [PeriodicSobolev.val_toLower]

/-- `inner0 (constOne 0) f = torusCosCoeff f.val 0`. -/
theorem inner0_constOne_left (f : Hper 0) :
    inner0 (constOne 0) f = torusCosCoeff f.val 0 := by
  rw [inner0_eq_tsum, tsum_eq_single (0 : Fin 1 → ℤ)]
  · simp only [torusCosCoeff_constOne, ↓reduceIte, one_mul, torusSinCoeff_constOne, zero_mul,
      add_zero]
  · intro k hk
    simp only [torusCosCoeff_constOne, hk, ↓reduceIte, zero_mul, torusSinCoeff_constOne, add_zero]

/-- `inner0 (constOne 0) (constOne 0) = 1`. -/
@[simp]
theorem inner0_constOne_self : inner0 (constOne 0) (constOne 0) = 1 := by
  rw [inner0_constOne_left, torusCosCoeff_constOne]
  simp

/-- `constOne m` is nonzero. -/
theorem constOne_ne_zero (m : ℕ) : constOne m ≠ 0 := by
  intro h
  have h0 : inner0 (constOne 0) (constOne 0) = 0 := by
    have hlow : PeriodicSobolev.toLower (Nat.zero_le m) (constOne m) = 0 := by
      rw [h, map_zero]
    rw [toLower_constOne] at hlow
    rw [hlow, inner0_def, inner_zero_left, mul_zero]
  rw [inner0_constOne_self] at h0
  exact one_ne_zero h0

/-- A function in `Hper 0` is **even** if all its sine Fourier coefficients vanish. -/
def IsEvenPeriodic (f : Hper 0) : Prop :=
  ∀ k : Fin 1 → ℤ, torusSinCoeff f.val k = 0

/-- Definitional unfolding of `IsEvenPeriodic`. -/
theorem isEvenPeriodic_def (f : Hper 0) :
    IsEvenPeriodic f ↔ ∀ k : Fin 1 → ℤ, torusSinCoeff f.val k = 0 := Iff.rfl

/-- A function in `Hper 0` is **odd** if all its cosine Fourier coefficients vanish. -/
def IsOddPeriodic (f : Hper 0) : Prop :=
  ∀ k : Fin 1 → ℤ, torusCosCoeff f.val k = 0

/-- Definitional unfolding of `IsOddPeriodic`. -/
theorem isOddPeriodic_def (f : Hper 0) :
    IsOddPeriodic f ↔ ∀ k : Fin 1 → ℤ, torusCosCoeff f.val k = 0 := Iff.rfl

/-- `constOne 0` is even. -/
theorem isEvenPeriodic_constOne : IsEvenPeriodic (constOne 0) := fun k ↦ by
  simp

/-- `0` is even. -/
theorem isEvenPeriodic_zero : IsEvenPeriodic (0 : Hper 0) := fun k ↦ by
  rw [PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic Real.two_pi_pos]

/-- `0` is odd. -/
theorem isOddPeriodic_zero : IsOddPeriodic (0 : Hper 0) := fun k ↦ by
  rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic Real.two_pi_pos]

/-- `IsEvenPeriodic` is closed under addition. -/
theorem IsEvenPeriodic.add {f g : Hper 0} (hf : IsEvenPeriodic f) (hg : IsEvenPeriodic g) :
    IsEvenPeriodic (f + g) := fun k ↦ by
  rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic Real.two_pi_pos, hf k, hg k, add_zero]

/-- `IsEvenPeriodic` is closed under negation. -/
theorem IsEvenPeriodic.neg {f : Hper 0} (hf : IsEvenPeriodic f) : IsEvenPeriodic (-f) := fun k ↦ by
  rw [PeriodicSobolev.val_neg, torusSinCoeff_neg_periodic Real.two_pi_pos, hf k, neg_zero]

/-- `IsEvenPeriodic` is closed under subtraction. -/
theorem IsEvenPeriodic.sub {f g : Hper 0} (hf : IsEvenPeriodic f) (hg : IsEvenPeriodic g) :
    IsEvenPeriodic (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- `IsEvenPeriodic` is closed under scalar multiplication. -/
theorem IsEvenPeriodic.smul (r : ℝ) {f : Hper 0} (hf : IsEvenPeriodic f) :
    IsEvenPeriodic (r • f) := fun k ↦ by
  rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos, hf k, mul_zero]

/-- `IsOddPeriodic` is closed under addition. -/
theorem IsOddPeriodic.add {f g : Hper 0} (hf : IsOddPeriodic f) (hg : IsOddPeriodic g) :
    IsOddPeriodic (f + g) := fun k ↦ by
  rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic Real.two_pi_pos, hf k, hg k, add_zero]

/-- `IsOddPeriodic` is closed under negation. -/
theorem IsOddPeriodic.neg {f : Hper 0} (hf : IsOddPeriodic f) : IsOddPeriodic (-f) := fun k ↦ by
  rw [PeriodicSobolev.val_neg, torusCosCoeff_neg_periodic Real.two_pi_pos, hf k, neg_zero]

/-- `IsOddPeriodic` is closed under subtraction. -/
theorem IsOddPeriodic.sub {f g : Hper 0} (hf : IsOddPeriodic f) (hg : IsOddPeriodic g) :
    IsOddPeriodic (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- `IsOddPeriodic` is closed under scalar multiplication. -/
theorem IsOddPeriodic.smul (r : ℝ) {f : Hper 0} (hf : IsOddPeriodic f) :
    IsOddPeriodic (r • f) := fun k ↦ by
  rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos, hf k, mul_zero]

/-- An odd periodic function has zero mean (`inner0 (constOne 0) f = 0`). -/
theorem IsOddPeriodic.inner0_constOne {f : Hper 0} (hf : IsOddPeriodic f) :
    inner0 (constOne 0) f = 0 := by
  rw [inner0_constOne_left, hf 0]

/-- Every even periodic function is orthogonal to every odd periodic function in `inner0`. -/
theorem inner0_eq_zero_of_even_odd {f g : Hper 0}
    (hf : IsEvenPeriodic f) (hg : IsOddPeriodic g) : inner0 f g = 0 := by
  rw [inner0_eq_tsum]
  exact (tsum_congr fun k ↦ by simp [hf k, hg k]).trans tsum_zero

/-- Constructor for a bounded linear operator `Hper m₁ →L[ℝ] Hper m₂` from cosine and sine Fourier
coefficient rules `(cOut, sOut)` satisfying energy bounds. -/
def mkFourierOp {m₁ m₂ : ℕ}
    (cOut sOut : Hper m₁ → (Fin 1 → ℤ) → ℝ)
    (hcEven : ∀ u k, cOut u (-k) = cOut u k)
    (hsOdd : ∀ u k, sOut u (-k) = -sOut u k)
    (hcAdd : ∀ u v k, cOut (u + v) k = cOut u k + cOut v k)
    (hsAdd : ∀ u v k, sOut (u + v) k = sOut u k + sOut v k)
    (hcSmul : ∀ (r : ℝ) u k, cOut (r • u) k = r * cOut u k)
    (hsSmul : ∀ (r : ℝ) u k, sOut (r • u) k = r * sOut u k)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ u k,
      (1 + periodicFreqSq (2 * Real.pi) k) ^ m₂ * (cOut u k ^ 2 + sOut u k ^ 2) ≤
        C ^ 2 * ((1 + periodicFreqSq (2 * Real.pi) k) ^ m₁ *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))) :
    Hper m₁ →L[ℝ] Hper m₂ :=
  have hsum : ∀ u : Hper m₁, Summable fun k : Fin 1 → ℤ ↦
      (1 + periodicFreqSq (2 * Real.pi) k) ^ m₂ * (cOut u k ^ 2 + sOut u k ^ 2) := fun u ↦
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos (2 * Real.pi) m₂ k).le (by positivity))
      (hBound u) (((memPeriodicSobolev_iff (2 * Real.pi) m₁ u.val).1 u.mem).mul_left (C ^ 2))
  let F : Hper m₁ → Hper m₂ := fun u ↦
    PeriodicSobolev.ofRealFourierCoeffs (cOut u) (sOut u) (hcEven u) (hsOdd u) (hsum u)
  LinearMap.mkContinuous
    { toFun := F
      map_add' := fun u v ↦ by
        apply PeriodicSobolev.ext
        refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
        · change torusCosCoeff (F (u + v)).val k = torusCosCoeff (F u + F v).val k
          rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic Real.two_pi_pos]
          simp [F, hcAdd]
        · change torusSinCoeff (F (u + v)).val k = torusSinCoeff (F u + F v).val k
          rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic Real.two_pi_pos]
          simp [F, hsAdd]
      map_smul' := fun r u ↦ by
        apply PeriodicSobolev.ext
        refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
        · change torusCosCoeff (F (r • u)).val k = torusCosCoeff (r • F u).val k
          rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos]
          simp [F, hcSmul]
        · change torusSinCoeff (F (r • u)).val k = torusSinCoeff (r • F u).val k
          rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos]
          simp [F, hsSmul] }
    C fun u ↦ by
      change ‖F u‖ ≤ C * ‖u‖
      have hsq : ‖F u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
        rw [mul_pow]
        have hhs := (PeriodicSobolev.hasSum_norm_sq u).mul_left (C ^ 2)
        refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq (F u)) hhs
        simp only [F, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
        have hpi : 0 ≤ (2 * Real.pi) ^ (1 : ℕ) := by positivity
        calc
          (2 * Real.pi) ^ (1 : ℕ) * (1 + periodicFreqSq (2 * Real.pi) k) ^ m₂ *
              (cOut u k ^ 2 + sOut u k ^ 2)
              = (2 * Real.pi) ^ (1 : ℕ) *
                  ((1 + periodicFreqSq (2 * Real.pi) k) ^ m₂ * (cOut u k ^ 2 + sOut u k ^ 2)) := by
                ring
          _ ≤ (2 * Real.pi) ^ (1 : ℕ) *
                (C ^ 2 * ((1 + periodicFreqSq (2 * Real.pi) k) ^ m₁ *
                  (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))) :=
                mul_le_mul_of_nonneg_left (hBound u k) hpi
          _ = C ^ 2 * ((2 * Real.pi) ^ (1 : ℕ) * (1 + periodicFreqSq (2 * Real.pi) k) ^ m₁ *
                (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by ring
      nlinarith [norm_nonneg (F u), mul_nonneg hC0 (norm_nonneg u)]

/-- Spatial derivative $\partial_u : H^{m+1}_{\mathrm{per}}(\mathbb{T}) \toL[\mathbb{R}]
H^m_{\mathrm{per}}(\mathbb{T})$ acting on Fourier coefficients by `(a_k, b_k) ↦ (-k b_k, k a_k)`. -/
def derivOp (m : ℕ) : Hper (m + 1) →L[ℝ] Hper m :=
  mkFourierOp
    (fun u k ↦ -(k 0 : ℝ) * torusSinCoeff u.val k)
    (fun u k ↦ (k 0 : ℝ) * torusCosCoeff u.val k)
    (fun u k ↦ by
      simp only [Pi.neg_apply, Int.cast_neg, torusSinCoeff_neg]
      ring)
    (fun u k ↦ by
      simp only [Pi.neg_apply, Int.cast_neg, torusCosCoeff_neg]
      ring)
    (fun u v k ↦ by
      rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic Real.two_pi_pos]
      ring)
    (fun u v k ↦ by
      rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic Real.two_pi_pos]
      ring)
    (fun r u k ↦ by
      rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos]
      ring)
    (fun r u k ↦ by
      rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos]
      ring)
    zero_le_one fun u k ↦ by
      rw [periodicFreqSq_two_pi, one_pow, one_mul]
      have hw : 0 ≤ (1 + (k 0 : ℝ) ^ 2) ^ m := by positivity
      have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
      have hsq : (-(k 0 : ℝ) * torusSinCoeff u.val k) ^ 2 +
            ((k 0 : ℝ) * torusCosCoeff u.val k) ^ 2 =
          (k 0 : ℝ) ^ 2 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring
      have hle1 : (k 0 : ℝ) ^ 2 ≤ 1 + (k 0 : ℝ) ^ 2 := le_add_of_nonneg_left zero_le_one
      rw [hsq, pow_succ]
      calc
        (1 + (k 0 : ℝ) ^ 2) ^ m *
            ((k 0 : ℝ) ^ 2 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))
            ≤ (1 + (k 0 : ℝ) ^ 2) ^ m *
                ((1 + (k 0 : ℝ) ^ 2) * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle1 hcs) hw
        _ = (1 + (k 0 : ℝ) ^ 2) ^ m * (1 + (k 0 : ℝ) ^ 2) *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring

/-- Cosine Fourier coefficients of `derivOp m u`. -/
@[simp]
theorem torusCosCoeff_derivOp (m : ℕ) (u : Hper (m + 1)) (k : Fin 1 → ℤ) :
    torusCosCoeff (derivOp m u).val k = -(k 0 : ℝ) * torusSinCoeff u.val k := by
  unfold derivOp mkFourierOp
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Sine Fourier coefficients of `derivOp m u`. -/
@[simp]
theorem torusSinCoeff_derivOp (m : ℕ) (u : Hper (m + 1)) (k : Fin 1 → ℤ) :
    torusSinCoeff (derivOp m u).val k = (k 0 : ℝ) * torusCosCoeff u.val k := by
  unfold derivOp mkFourierOp
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- `derivOp m (constOne (m + 1)) = 0`. -/
@[simp]
theorem derivOp_constOne (m : ℕ) : derivOp m (constOne (m + 1)) = 0 := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_derivOp, torusSinCoeff_constOne, PeriodicSobolev.val_zero,
      torusCosCoeff_zero_periodic Real.two_pi_pos, mul_zero]
  · rw [PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic Real.two_pi_pos,
      torusSinCoeff_derivOp, torusCosCoeff_constOne]
    by_cases hk : k = 0
    · subst hk
      simp
    · simp [hk]

/-- `derivOp` maps even functions to odd functions. -/
theorem IsEvenPeriodic.derivOp {m : ℕ} {u : Hper (m + 1)}
    (hu : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le _) u)) :
    IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le _) (derivOp m u)) := fun k ↦ by
  simp only [PeriodicSobolev.val_toLower, torusCosCoeff_derivOp]
  have h := hu k
  simp only [PeriodicSobolev.val_toLower] at h
  rw [h, mul_zero]

/-- `derivOp` maps odd functions to even functions. -/
theorem IsOddPeriodic.derivOp {m : ℕ} {u : Hper (m + 1)}
    (hu : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le _) u)) :
    IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le _) (derivOp m u)) := fun k ↦ by
  simp only [PeriodicSobolev.val_toLower, torusSinCoeff_derivOp]
  have h := hu k
  simp only [PeriodicSobolev.val_toLower] at h
  rw [h, mul_zero]

/-- Periodic Hilbert transform $\mathcal{H} : H^m_{\mathrm{per}}(\mathbb{T}) \toL[\mathbb{R}]
H^m_{\mathrm{per}}(\mathbb{T})$ with symbol $\hat{\mathcal{H}}_n = i\,\mathrm{sgn}(n)$ for
$n \ne 0$ and $\hat{\mathcal{H}}_0 = 0$. -/
def hilbertOp (m : ℕ) : Hper m →L[ℝ] Hper m :=
  mkFourierOp
    (fun u k ↦ -intSgn (k 0) * torusSinCoeff u.val k)
    (fun u k ↦ intSgn (k 0) * torusCosCoeff u.val k)
    (fun u k ↦ by
      simp only [Pi.neg_apply, intSgn_neg, torusSinCoeff_neg]
      ring)
    (fun u k ↦ by
      simp only [Pi.neg_apply, intSgn_neg, torusCosCoeff_neg]
      ring)
    (fun u v k ↦ by
      rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic Real.two_pi_pos]
      ring)
    (fun u v k ↦ by
      rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic Real.two_pi_pos]
      ring)
    (fun r u k ↦ by
      rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos]
      ring)
    (fun r u k ↦ by
      rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos]
      ring)
    zero_le_one fun u k ↦ by
      rw [one_pow, one_mul]
      have hw : 0 ≤ (1 + periodicFreqSq (2 * Real.pi) k) ^ m :=
        (one_add_periodicFreqSq_pow_pos (2 * Real.pi) m k).le
      have hsgn : intSgn (k 0) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (abs_intSgn_le_one (k 0))
      have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
      have hsq : (-intSgn (k 0) * torusSinCoeff u.val k) ^ 2 +
            (intSgn (k 0) * torusCosCoeff u.val k) ^ 2 =
          intSgn (k 0) ^ 2 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring
      rw [hsq]
      calc
        (1 + periodicFreqSq (2 * Real.pi) k) ^ m *
            (intSgn (k 0) ^ 2 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))
            ≤ (1 + periodicFreqSq (2 * Real.pi) k) ^ m *
                (1 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsgn hcs) hw
        _ = (1 + periodicFreqSq (2 * Real.pi) k) ^ m *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring

/-- Cosine Fourier coefficients of `hilbertOp m u`. -/
@[simp]
theorem torusCosCoeff_hilbertOp (m : ℕ) (u : Hper m) (k : Fin 1 → ℤ) :
    torusCosCoeff (hilbertOp m u).val k = -intSgn (k 0) * torusSinCoeff u.val k := by
  unfold hilbertOp mkFourierOp
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Sine Fourier coefficients of `hilbertOp m u`. -/
@[simp]
theorem torusSinCoeff_hilbertOp (m : ℕ) (u : Hper m) (k : Fin 1 → ℤ) :
    torusSinCoeff (hilbertOp m u).val k = intSgn (k 0) * torusCosCoeff u.val k := by
  unfold hilbertOp mkFourierOp
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- `hilbertOp m (constOne m) = 0`. -/
@[simp]
theorem hilbertOp_constOne (m : ℕ) : hilbertOp m (constOne m) = 0 := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_hilbertOp, torusSinCoeff_constOne, PeriodicSobolev.val_zero,
      torusCosCoeff_zero_periodic Real.two_pi_pos, mul_zero]
  · rw [PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic Real.two_pi_pos,
      torusSinCoeff_hilbertOp, torusCosCoeff_constOne]
    by_cases hk : k = 0
    · subst hk
      simp
    · simp [hk]

/-- `hilbertOp` commutes with `PeriodicSobolev.toLower`. -/
theorem toLower_hilbertOp {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : Hper m₂) :
    PeriodicSobolev.toLower h (hilbertOp m₂ u) = hilbertOp m₁ (PeriodicSobolev.toLower h u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · simp [PeriodicSobolev.val_toLower]
  · simp [PeriodicSobolev.val_toLower]

/-- `hilbertOp` maps even functions to odd functions. -/
theorem IsEvenPeriodic.hilbertOp {m : ℕ} {u : Hper m}
    (hu : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le _) u)) :
    IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le _) (hilbertOp m u)) := fun k ↦ by
  simp only [PeriodicSobolev.val_toLower, torusCosCoeff_hilbertOp]
  have h := hu k
  simp only [PeriodicSobolev.val_toLower] at h
  rw [h, mul_zero]

/-- `hilbertOp` maps odd functions to even functions. -/
theorem IsOddPeriodic.hilbertOp {m : ℕ} {u : Hper m}
    (hu : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le _) u)) :
    IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le _) (hilbertOp m u)) := fun k ↦ by
  simp only [PeriodicSobolev.val_toLower, torusSinCoeff_hilbertOp]
  have h := hu k
  simp only [PeriodicSobolev.val_toLower] at h
  rw [h, mul_zero]

/-- $\mathcal{H}^2 = -\mathrm{Id}$ on zero-mean periodic functions (`inner0 (constOne 0) u = 0`). -/
theorem hilbertOp_sq_of_zeroMean (f : Hper 0) (hf : inner0 (constOne 0) f = 0) :
    hilbertOp 0 (hilbertOp 0 f) = -f := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_hilbertOp, torusSinCoeff_hilbertOp, PeriodicSobolev.val_neg,
      torusCosCoeff_neg_periodic Real.two_pi_pos]
    by_cases hk : k = 0
    · subst hk
      rw [inner0_constOne_left] at hf
      simp [hf]
    · have hk0 : k 0 ≠ 0 := fun h0 ↦ hk (by ext i; fin_cases i; exact h0)
      have hsq : intSgn (k 0) * intSgn (k 0) = 1 := by
        rw [intSgn_sq]
        simp [hk0]
      calc
        -intSgn (k 0) * (intSgn (k 0) * torusCosCoeff f.val k)
            = -(intSgn (k 0) * intSgn (k 0)) * torusCosCoeff f.val k := by ring
        _ = -torusCosCoeff f.val k := by rw [hsq]; ring
  · rw [torusSinCoeff_hilbertOp, torusCosCoeff_hilbertOp, PeriodicSobolev.val_neg,
      torusSinCoeff_neg_periodic Real.two_pi_pos]
    by_cases hk : k = 0
    · subst hk
      simp
    · have hk0 : k 0 ≠ 0 := fun h0 ↦ hk (by ext i; fin_cases i; exact h0)
      have hsq : intSgn (k 0) * intSgn (k 0) = 1 := by
        rw [intSgn_sq]
        simp [hk0]
      calc
        intSgn (k 0) * (-intSgn (k 0) * torusSinCoeff f.val k)
            = -(intSgn (k 0) * intSgn (k 0)) * torusSinCoeff f.val k := by ring
        _ = -torusSinCoeff f.val k := by rw [hsq]; ring

/-- Skew-adjointness of `hilbertOp 0` with respect to `inner0`:
`inner0 f (hilbertOp 0 g) = -inner0 (hilbertOp 0 f) g`. -/
theorem inner0_hilbertOp_skew (f g : Hper 0) :
    inner0 f (hilbertOp 0 g) = -inner0 (hilbertOp 0 f) g := by
  rw [inner0_eq_tsum, inner0_eq_tsum, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  simp only [torusCosCoeff_hilbertOp, torusSinCoeff_hilbertOp]
  ring

/-- The positive self-adjoint pseudo-differential operator
$K = -\mathcal{H}\partial_u : H^{m+1}_{\mathrm{per}}(\mathbb{T}) \toL[\mathbb{R}]
H^m_{\mathrm{per}}(\mathbb{T})$ with Fourier symbol $|n|$. -/
def kOp (m : ℕ) : Hper (m + 1) →L[ℝ] Hper m :=
  mkFourierOp
    (fun u k ↦ |(k 0 : ℝ)| * torusCosCoeff u.val k)
    (fun u k ↦ |(k 0 : ℝ)| * torusSinCoeff u.val k)
    (fun u k ↦ by
      simp only [Pi.neg_apply, Int.cast_neg, abs_neg, torusCosCoeff_neg])
    (fun u k ↦ by
      simp only [Pi.neg_apply, Int.cast_neg, abs_neg, torusSinCoeff_neg]
      ring)
    (fun u v k ↦ by
      rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic Real.two_pi_pos]
      ring)
    (fun u v k ↦ by
      rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic Real.two_pi_pos]
      ring)
    (fun r u k ↦ by
      rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos]
      ring)
    (fun r u k ↦ by
      rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos]
      ring)
    zero_le_one fun u k ↦ by
      rw [periodicFreqSq_two_pi, one_pow, one_mul]
      have hw : 0 ≤ (1 + (k 0 : ℝ) ^ 2) ^ m := by positivity
      have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
      have hsq : (|(k 0 : ℝ)| * torusCosCoeff u.val k) ^ 2 +
            (|(k 0 : ℝ)| * torusSinCoeff u.val k) ^ 2 =
          (k 0 : ℝ) ^ 2 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
        rw [mul_pow, mul_pow, sq_abs]
        ring
      have hle1 : (k 0 : ℝ) ^ 2 ≤ 1 + (k 0 : ℝ) ^ 2 := le_add_of_nonneg_left zero_le_one
      rw [hsq, pow_succ]
      calc
        (1 + (k 0 : ℝ) ^ 2) ^ m *
            ((k 0 : ℝ) ^ 2 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))
            ≤ (1 + (k 0 : ℝ) ^ 2) ^ m *
                ((1 + (k 0 : ℝ) ^ 2) * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle1 hcs) hw
        _ = (1 + (k 0 : ℝ) ^ 2) ^ m * (1 + (k 0 : ℝ) ^ 2) *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring

/-- Cosine Fourier coefficients of `kOp m u`. -/
@[simp]
theorem torusCosCoeff_kOp (m : ℕ) (u : Hper (m + 1)) (k : Fin 1 → ℤ) :
    torusCosCoeff (kOp m u).val k = |(k 0 : ℝ)| * torusCosCoeff u.val k := by
  unfold kOp mkFourierOp
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Sine Fourier coefficients of `kOp m u`. -/
@[simp]
theorem torusSinCoeff_kOp (m : ℕ) (u : Hper (m + 1)) (k : Fin 1 → ℤ) :
    torusSinCoeff (kOp m u).val k = |(k 0 : ℝ)| * torusSinCoeff u.val k := by
  unfold kOp mkFourierOp
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Fundamental operator factorization $K u = -\mathcal{H}(\partial_u u)$. -/
theorem neg_hilbertOp_derivOp (m : ℕ) (u : Hper (m + 1)) :
    -(hilbertOp m (derivOp m u)) = kOp m u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [PeriodicSobolev.val_neg, torusCosCoeff_neg_periodic Real.two_pi_pos,
      torusCosCoeff_hilbertOp, torusSinCoeff_derivOp, torusCosCoeff_kOp]
    calc
      -(-intSgn (k 0) * ((k 0 : ℝ) * torusCosCoeff u.val k))
          = (intSgn (k 0) * (k 0 : ℝ)) * torusCosCoeff u.val k := by ring
      _ = |(k 0 : ℝ)| * torusCosCoeff u.val k := by rw [intSgn_mul_cast]
  · rw [PeriodicSobolev.val_neg, torusSinCoeff_neg_periodic Real.two_pi_pos,
      torusSinCoeff_hilbertOp, torusCosCoeff_derivOp, torusSinCoeff_kOp]
    calc
      -(intSgn (k 0) * (-(k 0 : ℝ) * torusSinCoeff u.val k))
          = (intSgn (k 0) * (k 0 : ℝ)) * torusSinCoeff u.val k := by ring
      _ = |(k 0 : ℝ)| * torusSinCoeff u.val k := by rw [intSgn_mul_cast]

/-- Corollary: $\mathcal{H}(\partial_u u) = -K u$. -/
theorem hilbertOp_derivOp (m : ℕ) (u : Hper (m + 1)) :
    hilbertOp m (derivOp m u) = -(kOp m u) := by
  rw [← neg_hilbertOp_derivOp, neg_neg]

/-- `kOp m (constOne (m + 1)) = 0`. -/
@[simp]
theorem kOp_constOne (m : ℕ) : kOp m (constOne (m + 1)) = 0 := by
  rw [← neg_hilbertOp_derivOp, derivOp_constOne, map_zero, neg_zero]

/-- `kOp` commutes with `PeriodicSobolev.toLower`. -/
theorem toLower_kOp {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : Hper (m₂ + 1)) :
    PeriodicSobolev.toLower h (kOp m₂ u) =
      kOp m₁ (PeriodicSobolev.toLower (Nat.add_le_add_right h 1) u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · simp [PeriodicSobolev.val_toLower]
  · simp [PeriodicSobolev.val_toLower]

/-- `kOp` preserves even parity. -/
theorem IsEvenPeriodic.kOp {m : ℕ} {u : Hper (m + 1)}
    (hu : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le _) u)) :
    IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le _) (kOp m u)) := fun k ↦ by
  simp only [PeriodicSobolev.val_toLower, torusSinCoeff_kOp]
  have h := hu k
  simp only [PeriodicSobolev.val_toLower] at h
  rw [h, mul_zero]

/-- `kOp` preserves odd parity. -/
theorem IsOddPeriodic.kOp {m : ℕ} {u : Hper (m + 1)}
    (hu : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le _) u)) :
    IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le _) (kOp m u)) := fun k ↦ by
  simp only [PeriodicSobolev.val_toLower, torusCosCoeff_kOp]
  have h := hu k
  simp only [PeriodicSobolev.val_toLower] at h
  rw [h, mul_zero]

/-- Symmetry of `kOp 0` with respect to `inner0`: `inner0 f (kOp 0 g) = inner0 (kOp 0 f) g`. -/
theorem inner0_kOp_symm (f g : Hper 1) :
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 1) f) (kOp 0 g) =
      inner0 (kOp 0 f) (PeriodicSobolev.toLower (Nat.zero_le 1) g) := by
  rw [inner0_eq_tsum, inner0_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [PeriodicSobolev.val_toLower, torusCosCoeff_kOp, torusSinCoeff_kOp]
  ring

/-- Nonnegativity of the quadratic form `inner0 f (kOp 0 f)`. -/
theorem inner0_kOp_nonneg (f : Hper 1) :
    0 ≤ inner0 (PeriodicSobolev.toLower (Nat.zero_le 1) f) (kOp 0 f) := by
  rw [inner0_eq_tsum]
  refine tsum_nonneg fun k ↦ ?_
  simp only [PeriodicSobolev.val_toLower, torusCosCoeff_kOp, torusSinCoeff_kOp]
  have h1 : 0 ≤ torusCosCoeff f.val k * (|(k 0 : ℝ)| * torusCosCoeff f.val k) := by
    nlinarith [abs_nonneg (k 0 : ℝ), sq_nonneg (torusCosCoeff f.val k)]
  have h2 : 0 ≤ torusSinCoeff f.val k * (|(k 0 : ℝ)| * torusSinCoeff f.val k) := by
    nlinarith [abs_nonneg (k 0 : ℝ), sq_nonneg (torusSinCoeff f.val k)]
  exact add_nonneg h1 h2

/-- The range of `kOp m` is orthogonal to `constOne 0`. -/
theorem inner0_constOne_kOp (m : ℕ) (u : Hper (m + 1)) :
    inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le m) (kOp m u)) = 0 := by
  rw [inner0_constOne_left, PeriodicSobolev.val_toLower, torusCosCoeff_kOp]
  simp

/-- Kernel characterization $\mathrm{Ker}(K) = \mathrm{span}(1)$:
`kOp m u = 0` iff `u` is a constant multiple of `constOne (m + 1)`. -/
theorem ker_kOp_iff {m : ℕ} (u : Hper (m + 1)) :
    kOp m u = 0 ↔ ∃ c : ℝ, u = c • constOne (m + 1) := by
  constructor
  · intro hu
    refine ⟨torusCosCoeff u.val 0, ?_⟩
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos,
        torusCosCoeff_constOne]
      by_cases hk : k = 0
      · subst hk
        simp
      · have hk0 : (k 0 : ℝ) ≠ 0 :=
          Int.cast_ne_zero.2 fun h0 ↦ hk (by ext i; fin_cases i; exact h0)
        have hc0 : |(k 0 : ℝ)| * torusCosCoeff u.val k = 0 := by
          have h1 := congrArg (fun w : Hper m ↦ torusCosCoeff w.val k) hu
          rw [torusCosCoeff_kOp, PeriodicSobolev.val_zero,
            torusCosCoeff_zero_periodic Real.two_pi_pos] at h1
          exact h1
        have hck : torusCosCoeff u.val k = 0 :=
          (mul_eq_zero.1 hc0).resolve_left (abs_ne_zero.2 hk0)
        simp [hk, hck]
    · rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos,
        torusSinCoeff_constOne, mul_zero]
      by_cases hk : k = 0
      · subst hk
        simp
      · have hk0 : (k 0 : ℝ) ≠ 0 :=
          Int.cast_ne_zero.2 fun h0 ↦ hk (by ext i; fin_cases i; exact h0)
        have hs0 : |(k 0 : ℝ)| * torusSinCoeff u.val k = 0 := by
          have h1 := congrArg (fun w : Hper m ↦ torusSinCoeff w.val k) hu
          rw [torusSinCoeff_kOp, PeriodicSobolev.val_zero,
            torusSinCoeff_zero_periodic Real.two_pi_pos] at h1
          exact h1
        exact (mul_eq_zero.1 hs0).resolve_left (abs_ne_zero.2 hk0)
  · rintro ⟨c, rfl⟩
    rw [map_smul, kOp_constOne, smul_zero]

/-- Zero-mean pseudoinverse $K^{-1}_0 : H^m_{\mathrm{per}}(\mathbb{T}) \toL[\mathbb{R}]
H^{m+1}_{\mathrm{per}}(\mathbb{T})$ acting on Fourier coefficients by $|k|^{-1}$ for $k \ne 0$ and
$0$ for $k = 0$. -/
def kInv0 (m : ℕ) : Hper m →L[ℝ] Hper (m + 1) :=
  mkFourierOp
    (fun u k ↦ if k = 0 then 0 else |(k 0 : ℝ)|⁻¹ * torusCosCoeff u.val k)
    (fun u k ↦ if k = 0 then 0 else |(k 0 : ℝ)|⁻¹ * torusSinCoeff u.val k)
    (fun u k ↦ by
      by_cases hk : k = 0
      · subst hk
        simp
      · have hnk : -k ≠ 0 := neg_ne_zero.2 hk
        simp [hk, hnk, torusCosCoeff_neg])
    (fun u k ↦ by
      by_cases hk : k = 0
      · subst hk
        simp
      · have hnk : -k ≠ 0 := neg_ne_zero.2 hk
        simp only [hk, hnk, ↓reduceIte, Pi.neg_apply, Int.cast_neg, abs_neg, torusSinCoeff_neg]
        ring)
    (fun u v k ↦ by
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte, PeriodicSobolev.val_add,
          torusCosCoeff_add_periodic Real.two_pi_pos]
        ring)
    (fun u v k ↦ by
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte, PeriodicSobolev.val_add,
          torusSinCoeff_add_periodic Real.two_pi_pos]
        ring)
    (fun r u k ↦ by
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte, PeriodicSobolev.val_smul,
          torusCosCoeff_smul_periodic Real.two_pi_pos]
        ring)
    (fun r u k ↦ by
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte, PeriodicSobolev.val_smul,
          torusSinCoeff_smul_periodic Real.two_pi_pos]
        ring)
    (by norm_num : (0 : ℝ) ≤ 2) fun u k ↦ by
      rw [periodicFreqSq_two_pi, pow_succ]
      have hw : 0 ≤ (1 + (k 0 : ℝ) ^ 2) ^ m := by positivity
      have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
      by_cases hk : k = 0
      · subst hk
        simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          mul_zero]
        exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ 2) (mul_nonneg hw hcs)
      · have hk0 : (k 0 : ℝ) ≠ 0 :=
          Int.cast_ne_zero.2 fun h0 ↦ hk (by ext i; fin_cases i; exact h0)
        have h1le : (1 : ℝ) ≤ (k 0 : ℝ) ^ 2 := by
          have h1 : (1 : ℝ) ≤ |(k 0 : ℝ)| := by
            exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 hk0)
          rw [← sq_abs]
          nlinarith
        have hratio : (1 + (k 0 : ℝ) ^ 2) * (|(k 0 : ℝ)|⁻¹) ^ 2 ≤ 2 ^ 2 := by
          have hinv : (|(k 0 : ℝ)|⁻¹) ^ 2 = ((k 0 : ℝ) ^ 2)⁻¹ := by
            rw [inv_pow, sq_abs]
          rw [hinv]
          have hk2pos : 0 < (k 0 : ℝ) ^ 2 := sq_pos_of_ne_zero hk0
          rw [mul_inv_le_iff₀ hk2pos]
          nlinarith
        have hsq : ((if k = 0 then 0 else |(k 0 : ℝ)|⁻¹ * torusCosCoeff u.val k) ^ 2 +
              (if k = 0 then 0 else |(k 0 : ℝ)|⁻¹ * torusSinCoeff u.val k) ^ 2) =
            (|(k 0 : ℝ)|⁻¹) ^ 2 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
          simp only [hk, ↓reduceIte]
          ring
        rw [hsq]
        calc
          (1 + (k 0 : ℝ) ^ 2) ^ m * (1 + (k 0 : ℝ) ^ 2) *
              ((|(k 0 : ℝ)|⁻¹) ^ 2 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))
              = (1 + (k 0 : ℝ) ^ 2) ^ m *
                  ((1 + (k 0 : ℝ) ^ 2) * (|(k 0 : ℝ)|⁻¹) ^ 2) *
                  (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring
          _ ≤ (1 + (k 0 : ℝ) ^ 2) ^ m * (2 ^ 2) *
                (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hw) hcs
          _ = 2 ^ 2 * ((1 + (k 0 : ℝ) ^ 2) ^ m *
                (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by ring

/-- Cosine Fourier coefficients of `kInv0 m u`. -/
@[simp]
theorem torusCosCoeff_kInv0 (m : ℕ) (u : Hper m) (k : Fin 1 → ℤ) :
    torusCosCoeff (kInv0 m u).val k =
      if k = 0 then 0 else |(k 0 : ℝ)|⁻¹ * torusCosCoeff u.val k := by
  unfold kInv0 mkFourierOp
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Sine Fourier coefficients of `kInv0 m u`. -/
@[simp]
theorem torusSinCoeff_kInv0 (m : ℕ) (u : Hper m) (k : Fin 1 → ℤ) :
    torusSinCoeff (kInv0 m u).val k =
      if k = 0 then 0 else |(k 0 : ℝ)|⁻¹ * torusSinCoeff u.val k := by
  unfold kInv0 mkFourierOp
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- `kInv0 m u` has zero mean (`inner0 (constOne 0) (toLower _ (kInv0 m u)) = 0`). -/
@[simp]
theorem inner0_constOne_kInv0 (m : ℕ) (u : Hper m) :
    inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le (m + 1)) (kInv0 m u)) = 0 := by
  rw [inner0_constOne_left, PeriodicSobolev.val_toLower, torusCosCoeff_kInv0]
  simp

/-- `kOp m (kInv0 m g) = g` whenever `g` has zero mean. -/
theorem kOp_kInv0_of_zeroMean {m : ℕ} {g : Hper m}
    (hg : inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le m) g) = 0) :
    kOp m (kInv0 m g) = g := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_kOp, torusCosCoeff_kInv0]
    by_cases hk : k = 0
    · subst hk
      rw [inner0_constOne_left, PeriodicSobolev.val_toLower] at hg
      simp [hg]
    · have hk0 : (k 0 : ℝ) ≠ 0 :=
        Int.cast_ne_zero.2 fun h0 ↦ hk (by ext i; fin_cases i; exact h0)
      simp only [hk, ↓reduceIte]
      rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.2 hk0), one_mul]
  · rw [torusSinCoeff_kOp, torusSinCoeff_kInv0]
    by_cases hk : k = 0
    · subst hk
      simp
    · have hk0 : (k 0 : ℝ) ≠ 0 :=
        Int.cast_ne_zero.2 fun h0 ↦ hk (by ext i; fin_cases i; exact h0)
      simp only [hk, ↓reduceIte]
      rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.2 hk0), one_mul]

/-- `kInv0 m (kOp m u) = u` whenever `u` has zero mean. -/
theorem kInv0_kOp_of_zeroMean {m : ℕ} {u : Hper (m + 1)}
    (hu : inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le (m + 1)) u) = 0) :
    kInv0 m (kOp m u) = u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_kInv0, torusCosCoeff_kOp]
    by_cases hk : k = 0
    · subst hk
      rw [inner0_constOne_left, PeriodicSobolev.val_toLower] at hu
      simp [hu]
    · have hk0 : (k 0 : ℝ) ≠ 0 :=
        Int.cast_ne_zero.2 fun h0 ↦ hk (by ext i; fin_cases i; exact h0)
      simp only [hk, ↓reduceIte]
      rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hk0), one_mul]
  · rw [torusSinCoeff_kInv0, torusSinCoeff_kOp]
    by_cases hk : k = 0
    · subst hk
      simp
    · have hk0 : (k 0 : ℝ) ≠ 0 :=
        Int.cast_ne_zero.2 fun h0 ↦ hk (by ext i; fin_cases i; exact h0)
      simp only [hk, ↓reduceIte]
      rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hk0), one_mul]

/-- Fredholm solvability for $K$: `∃ w, kOp m w = g` iff `g` has zero mean, with unique zero-mean
solution `kInv0 m g`. -/
theorem exists_kOp_eq_iff {m : ℕ} (g : Hper m) :
    (∃ w : Hper (m + 1), kOp m w = g) ↔
      inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le m) g) = 0 :=
  ⟨fun ⟨w, hw⟩ ↦ hw ▸ inner0_constOne_kOp m w, fun hg ↦ ⟨kInv0 m g, kOp_kInv0_of_zeroMean hg⟩⟩

/-- Unique zero-mean solution of `kOp m w = g`. -/
theorem eq_kInv0_of_kOp_eq {m : ℕ} {w : Hper (m + 1)} {g : Hper m}
    (hw : kOp m w = g)
    (hw0 : inner0 (constOne 0) (PeriodicSobolev.toLower (Nat.zero_le (m + 1)) w) = 0) :
    w = kInv0 m g := by
  rw [← hw, kInv0_kOp_of_zeroMean hw0]

/-- Key identity `kInv0 m (derivOp m η) = hilbertOp (m + 1) η` (since
`K (H η) = -H ∂_u H η = -H^2 ∂_u η = ∂_u η` and `H η` has zero mean). -/
theorem kInv0_derivOp (m : ℕ) (η : Hper (m + 1)) :
    kInv0 m (derivOp m η) = hilbertOp (m + 1) η := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_kInv0, torusCosCoeff_derivOp, torusCosCoeff_hilbertOp]
    by_cases hk : k = 0
    · subst hk
      simp
    · have hk0z : k 0 ≠ 0 := fun h0 ↦ hk (by ext i; fin_cases i; exact h0)
      have hk0 : (k 0 : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk0z
      simp only [hk, ↓reduceIte]
      have hdiv : |(k 0 : ℝ)|⁻¹ * -(k 0 : ℝ) = -intSgn (k 0) := by
        have hmul : |(k 0 : ℝ)| * (-intSgn (k 0)) = -(k 0 : ℝ) := by
          calc
            |(k 0 : ℝ)| * (-intSgn (k 0)) = -(intSgn (k 0) * |(k 0 : ℝ)|) := by ring
            _ = -(intSgn (k 0) * (intSgn (k 0) * (k 0 : ℝ))) := by rw [intSgn_mul_cast]
            _ = -((intSgn (k 0) * intSgn (k 0)) * (k 0 : ℝ)) := by ring
            _ = -(k 0 : ℝ) := by rw [intSgn_sq]; simp [hk0z]
        rw [inv_mul_eq_iff_eq_mul₀ (abs_ne_zero.2 hk0), hmul]
      calc
        |(k 0 : ℝ)|⁻¹ * (-(k 0 : ℝ) * torusSinCoeff η.val k)
            = (|(k 0 : ℝ)|⁻¹ * -(k 0 : ℝ)) * torusSinCoeff η.val k := by ring
        _ = -intSgn (k 0) * torusSinCoeff η.val k := by rw [hdiv]
  · rw [torusSinCoeff_kInv0, torusSinCoeff_derivOp, torusSinCoeff_hilbertOp]
    by_cases hk : k = 0
    · subst hk
      simp
    · have hk0z : k 0 ≠ 0 := fun h0 ↦ hk (by ext i; fin_cases i; exact h0)
      have hk0 : (k 0 : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk0z
      simp only [hk, ↓reduceIte]
      have hdiv : |(k 0 : ℝ)|⁻¹ * (k 0 : ℝ) = intSgn (k 0) := by
        have hmul : |(k 0 : ℝ)| * intSgn (k 0) = (k 0 : ℝ) := by
          calc
            |(k 0 : ℝ)| * intSgn (k 0) = (intSgn (k 0) * (k 0 : ℝ)) * intSgn (k 0) := by
              rw [intSgn_mul_cast]
            _ = (intSgn (k 0) * intSgn (k 0)) * (k 0 : ℝ) := by ring
            _ = (k 0 : ℝ) := by rw [intSgn_sq]; simp [hk0z]
        rw [inv_mul_eq_iff_eq_mul₀ (abs_ne_zero.2 hk0), hmul]
      calc
        |(k 0 : ℝ)|⁻¹ * ((k 0 : ℝ) * torusCosCoeff η.val k)
            = (|(k 0 : ℝ)|⁻¹ * (k 0 : ℝ)) * torusCosCoeff η.val k := by ring
        _ = intSgn (k 0) * torusCosCoeff η.val k := by rw [hdiv]

/-- `kInv0` preserves even parity. -/
theorem IsEvenPeriodic.kInv0 {m : ℕ} {u : Hper m}
    (hu : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le _) u)) :
    IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le _) (kInv0 m u)) := fun k ↦ by
  simp only [PeriodicSobolev.val_toLower, torusSinCoeff_kInv0]
  by_cases hk : k = 0
  · simp [hk]
  · have h := hu k
    simp only [PeriodicSobolev.val_toLower] at h
    simp [hk, h]

/-- `kInv0` preserves odd parity. -/
theorem IsOddPeriodic.kInv0 {m : ℕ} {u : Hper m}
    (hu : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le _) u)) :
    IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le _) (kInv0 m u)) := fun k ↦ by
  simp only [PeriodicSobolev.val_toLower, torusCosCoeff_kInv0]
  by_cases hk : k = 0
  · simp [hk]
  · have h := hu k
    simp only [PeriodicSobolev.val_toLower] at h
    simp [hk, h]

end Papers.arxiv_2503_15713
