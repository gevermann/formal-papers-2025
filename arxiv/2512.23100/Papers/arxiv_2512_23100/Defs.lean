module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon-Hwi Kim, "Phase Space Formulation of
   S-matrix", arXiv:2512.23100 (v1), https://arxiv.org/abs/2512.23100. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Noncommutative.MoyalDeformation.AdjointExp

import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.FieldSimp

/-!
# Perturbation-Series Derivations and Formal Automorphism Exponentials

This module develops positively-graded perturbation-series derivations `seriesDeriv` and their
formal automorphism exponentials `expSeriesDeriv` on `PowerSeries A` for Joon-Hwi Kim, *Phase Space
Formulation of S-matrix* (`arXiv:2512.23100v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2512.23100».seriesDeriv`: formal perturbation-series derivation
  `∑_{m ≥ 0} X^m d_m` acting on `PowerSeries A`.
* `Papers.«arxiv-2512.23100».expSeriesDeriv`: formal automorphism exponential
  `exp(∑_{m ≥ 1} X^m d_m) : PowerSeries A ≃ₐ[R] PowerSeries A` for `d 0 = 0`.
* `Papers.«arxiv-2512.23100».expSeriesDeriv_map_bilin`: preservation of filtered bilinear brackets
  under `expSeriesDeriv` whenever `seriesDeriv d` acts as a derivation.
* `Papers.«arxiv-2512.23100».singleDerivSeq`,
  `Papers.«arxiv-2512.23100».expSeriesDeriv_singleDerivSeq`: compatibility with single-generator
  `PowerSeries.formalExpDeriv`.
* `Papers.«arxiv-2512.23100».map_expSeriesDeriv`: naturality of `expSeriesDeriv` under
  intertwining `R`-algebra homomorphisms.
* `Papers.«arxiv-2512.23100».coeff_one_expSeriesDeriv_C`,
  `Papers.«arxiv-2512.23100».coeff_two_expSeriesDeriv_C`,
  `Papers.«arxiv-2512.23100».coeff_three_expSeriesDeriv_C`: explicit perturbation expansions of
  `expSeriesDeriv d hd0 (PowerSeries.C a)` up to third order.

## Source correspondence

From `body.tex`:
* `\Sec{PSFOR}` (`\Sec{CLAS}`, `\Sec{TFUZ}`): formal exponential operators `\eqref{U.sol}`,
  `\eqref{ag.Diff}`, `\eqref{sU.sol}`, `\eqref{ag.sDiff}`, and `\eqref{tw.U}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_23100

section SeriesDeriv

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Formal perturbation-series derivation `∑_{m ≥ 0} X^m d_m` acting on `PowerSeries A`. -/
noncomputable def seriesDeriv (d : ℕ → TauCeti.derivationLieAlgebra R A) :
    TauCeti.derivationLieAlgebra R (PowerSeries A) where
  val :=
    { toFun := fun φ ↦ PowerSeries.mk fun n ↦
        ∑ ij ∈ Finset.antidiagonal n, (d ij.1 : Module.End R A) (PowerSeries.coeff ij.2 φ)
      map_add' := fun φ ψ ↦ by ext n; simp [Finset.sum_add_distrib]
      map_smul' := fun r φ ↦ by ext n; simp [Finset.smul_sum] }
  property := TauCeti.mem_derivationLieAlgebra.mpr fun φ ψ ↦ by
    ext n
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, map_add,
      PowerSeries.coeff_mul, map_sum, TauCeti.derivationLieAlgebra.leibniz,
      Finset.sum_add_distrib]
    have hL :
        (∑ ij ∈ Finset.antidiagonal n, ∑ ab ∈ Finset.antidiagonal ij.2,
          (d ij.1 : Module.End R A) (PowerSeries.coeff ab.1 φ) * PowerSeries.coeff ab.2 ψ) =
        ∑ rs ∈ Finset.antidiagonal n,
          (∑ ia ∈ Finset.antidiagonal rs.1,
            (d ia.1 : Module.End R A) (PowerSeries.coeff ia.2 φ)) *
            PowerSeries.coeff rs.2 ψ := by
      simp_rw [Finset.sum_mul, Finset.sum_sigma']
      exact Finset.sum_nbij'
        (fun ⟨⟨i, _⟩, ⟨a, b⟩⟩ ↦ ⟨(i + a, b), (i, a)⟩)
        (fun ⟨⟨_, b⟩, ⟨i, a⟩⟩ ↦ ⟨(i, a + b), (a, b)⟩)
        (fun ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
          exact ⟨by omega, trivial⟩)
        (fun ⟨⟨r, b⟩, ⟨i, a⟩⟩ hy ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy ⊢
          exact ⟨by omega, trivial⟩)
        (fun ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
          exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq rfl))
        (fun ⟨⟨r, b⟩, ⟨i, a⟩⟩ hy ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
          exact Sigma.ext (Prod.ext (by dsimp only; omega) rfl) (heq_of_eq rfl))
        (fun _ _ ↦ rfl)
    have hR :
        (∑ ij ∈ Finset.antidiagonal n, ∑ ab ∈ Finset.antidiagonal ij.2,
          PowerSeries.coeff ab.1 φ * (d ij.1 : Module.End R A) (PowerSeries.coeff ab.2 ψ)) =
        ∑ rs ∈ Finset.antidiagonal n,
          PowerSeries.coeff rs.1 φ *
            (∑ ib ∈ Finset.antidiagonal rs.2,
              (d ib.1 : Module.End R A) (PowerSeries.coeff ib.2 ψ)) := by
      simp_rw [Finset.mul_sum, Finset.sum_sigma']
      exact Finset.sum_nbij'
        (fun ⟨⟨i, _⟩, ⟨a, b⟩⟩ ↦ ⟨(a, i + b), (i, b)⟩)
        (fun ⟨⟨a, _⟩, ⟨i, b⟩⟩ ↦ ⟨(i, a + b), (a, b)⟩)
        (fun ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
          exact ⟨by omega, trivial⟩)
        (fun ⟨⟨a, s⟩, ⟨i, b⟩⟩ hy ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy ⊢
          exact ⟨by omega, trivial⟩)
        (fun ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
          exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq rfl))
        (fun ⟨⟨a, s⟩, ⟨i, b⟩⟩ hy ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
          exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq rfl))
        (fun _ _ ↦ rfl)
    rw [hL, hR]

/-- Definitional unfolding of `seriesDeriv`. -/
theorem seriesDeriv_def (d : ℕ → TauCeti.derivationLieAlgebra R A) (φ : PowerSeries A) :
    (seriesDeriv d : Module.End R (PowerSeries A)) φ =
      PowerSeries.mk fun n ↦
        ∑ ij ∈ Finset.antidiagonal n, (d ij.1 : Module.End R A) (PowerSeries.coeff ij.2 φ) := by
  rfl

@[simp, grind =]
theorem coeff_seriesDeriv (d : ℕ → TauCeti.derivationLieAlgebra R A) (n : ℕ)
    (φ : PowerSeries A) :
    PowerSeries.coeff n ((seriesDeriv d : Module.End R (PowerSeries A)) φ) =
      ∑ ij ∈ Finset.antidiagonal n, (d ij.1 : Module.End R A) (PowerSeries.coeff ij.2 φ) := by
  rw [seriesDeriv_def, PowerSeries.coeff_mk]

/-- Action of `seriesDeriv` on constant series `PowerSeries.C a`. -/
theorem seriesDeriv_C (d : ℕ → TauCeti.derivationLieAlgebra R A) (a : A) :
    (seriesDeriv d : Module.End R (PowerSeries A)) (PowerSeries.C a) =
      PowerSeries.mk fun n ↦ (d n : Module.End R A) a := by
  ext n
  rw [coeff_seriesDeriv, PowerSeries.coeff_mk, Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨i, _ | j⟩ hmem hne
    · rw [Finset.mem_antidiagonal, add_zero] at hmem
      exact (hne (Prod.ext hmem rfl)).elim
    · simp [PowerSeries.coeff_succ_C]
  · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (add_zero n))).elim

@[grind =]
theorem coeff_seriesDeriv_C (d : ℕ → TauCeti.derivationLieAlgebra R A) (n : ℕ) (a : A) :
    PowerSeries.coeff n ((seriesDeriv d : Module.End R (PowerSeries A)) (PowerSeries.C a)) =
      (d n : Module.End R A) a := by
  rw [seriesDeriv_C, PowerSeries.coeff_mk]

@[simp, grind =]
theorem seriesDeriv_X (d : ℕ → TauCeti.derivationLieAlgebra R A) :
    (seriesDeriv d : Module.End R (PowerSeries A)) PowerSeries.X = 0 := by
  ext n
  rw [coeff_seriesDeriv, map_zero]
  refine Finset.sum_eq_zero fun ij _ ↦ ?_
  rw [PowerSeries.coeff_X]
  split_ifs
  · exact TauCeti.derivationLieAlgebra.apply_one_eq_zero (d ij.1)
  · exact map_zero _

@[simp]
theorem seriesDeriv_zero :
    seriesDeriv (0 : ℕ → TauCeti.derivationLieAlgebra R A) = 0 := by
  refine TauCeti.derivationLieAlgebra.ext fun φ ↦ ?_
  ext n; simp

@[simp]
theorem seriesDeriv_neg (d : ℕ → TauCeti.derivationLieAlgebra R A) :
    seriesDeriv (-d) = -seriesDeriv d := by
  refine TauCeti.derivationLieAlgebra.ext fun φ ↦ ?_
  ext n; simp

@[simp]
theorem seriesDeriv_add (d₁ d₂ : ℕ → TauCeti.derivationLieAlgebra R A) :
    seriesDeriv (d₁ + d₂) = seriesDeriv d₁ + seriesDeriv d₂ := by
  refine TauCeti.derivationLieAlgebra.ext fun φ ↦ ?_
  ext n; simp [Finset.sum_add_distrib]

private theorem coeff_seriesDeriv_pow_eq_zero_of_lt_add
    {d : ℕ → TauCeti.derivationLieAlgebra R A} (hd0 : d 0 = 0) {s : ℕ} {φ : PowerSeries A}
    (hφ : ∀ m < s, PowerSeries.coeff m φ = 0) :
    ∀ {k n : ℕ}, n < s + k →
      PowerSeries.coeff n (((seriesDeriv d : Module.End R (PowerSeries A)) ^ k) φ) = 0
  | 0, n, hnk => by simpa using hφ n hnk
  | k + 1, n, hnk => by
    rw [pow_succ', mul_apply_eq_comp, coeff_seriesDeriv]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    by_cases h0 : ij.1 = 0
    · simp [h0, hd0]
    · rw [coeff_seriesDeriv_pow_eq_zero_of_lt_add hd0 hφ (k := k) (n := ij.2) (by omega),
        map_zero]

/-- If `d 0 = 0`, then `(seriesDeriv d)^k φ` vanishes at all perturbation orders `n < k`. -/
theorem coeff_seriesDeriv_pow_eq_zero_of_lt {d : ℕ → TauCeti.derivationLieAlgebra R A}
    (hd0 : d 0 = 0) {k n : ℕ} (h : n < k) (φ : PowerSeries A) :
    PowerSeries.coeff n (((seriesDeriv d : Module.End R (PowerSeries A)) ^ k) φ) = 0 :=
  coeff_seriesDeriv_pow_eq_zero_of_lt_add hd0 (s := 0) (fun _ hm ↦ (Nat.not_lt_zero _ hm).elim)
    (by simpa using h)

private theorem coeff_seriesDeriv_pow_congr_le (d : ℕ → TauCeti.derivationLieAlgebra R A)
    {φ ψ : PowerSeries A} {m : ℕ} (h : ∀ r ≤ m, PowerSeries.coeff r φ = PowerSeries.coeff r ψ) :
    ∀ (k : ℕ), ∀ r ≤ m,
      PowerSeries.coeff r (((seriesDeriv d : Module.End R (PowerSeries A)) ^ k) φ) =
        PowerSeries.coeff r (((seriesDeriv d : Module.End R (PowerSeries A)) ^ k) ψ)
  | 0, r, hr => h r hr
  | k + 1, r, hr => by
    simp_rw [pow_succ', mul_apply_eq_comp, coeff_seriesDeriv]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [coeff_seriesDeriv_pow_congr_le d h k ij.2 (by omega)]

end SeriesDeriv

section ExpSeriesDeriv

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]

private theorem inv_factorial_mul_choose {k i j : ℕ} (h : i + j = k) :
    ((k.factorial : ℚ)⁻¹ * (k.choose i : ℚ)) = (i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹ := by
  subst h
  have hfac : ((i + j).choose i * i.factorial * j.factorial : ℚ) = ((i + j).factorial : ℚ) := by
    have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at hc
    exact_mod_cast hc
  have hpos : ((i + j).choose i : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← hfac]
  field_simp

private noncomputable def expSeriesDerivFun (d : ℕ → TauCeti.derivationLieAlgebra R A) :
    PowerSeries A →ₗ[R] PowerSeries A where
  toFun φ := PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1),
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ •
        PowerSeries.coeff n (((seriesDeriv d : Module.End R (PowerSeries A)) ^ k) φ)
  map_add' φ ψ := by ext n; simp [smul_add, Finset.sum_add_distrib]
  map_smul' r φ := by ext n; simp [smul_comm _ r, Finset.smul_sum]

private theorem coeff_expSeriesDerivFun (d : ℕ → TauCeti.derivationLieAlgebra R A)
    (φ : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff n (expSeriesDerivFun d φ) =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (k.factorial : ℚ)⁻¹ •
          PowerSeries.coeff n (((seriesDeriv d : Module.End R (PowerSeries A)) ^ k) φ) := by
  exact PowerSeries.coeff_mk n (fun n ↦ ∑ k ∈ Finset.range (n + 1),
    algebraMap ℚ R (k.factorial : ℚ)⁻¹ •
      PowerSeries.coeff n (((seriesDeriv d : Module.End R (PowerSeries A)) ^ k) φ))

private theorem coeff_expSeriesDerivFun_of_le {d : ℕ → TauCeti.derivationLieAlgebra R A}
    (hd0 : d 0 = 0) (φ : PowerSeries A) {n m : ℕ} (hm : n ≤ m) :
    PowerSeries.coeff n (expSeriesDerivFun d φ) =
      ∑ k ∈ Finset.range (m + 1),
        algebraMap ℚ R (k.factorial : ℚ)⁻¹ •
          PowerSeries.coeff n (((seriesDeriv d : Module.End R (PowerSeries A)) ^ k) φ) := by
  rw [coeff_expSeriesDerivFun]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [coeff_seriesDeriv_pow_eq_zero_of_lt hd0 hk φ, smul_zero]

private theorem expSeriesDerivFun_comp_of_commute {d₁ d₂ : ℕ → TauCeti.derivationLieAlgebra R A}
    (hd₁ : d₁ 0 = 0) (hd₂ : d₂ 0 = 0)
    (hcomm : Commute (seriesDeriv d₂ : Module.End R (PowerSeries A))
      (seriesDeriv d₁ : Module.End R (PowerSeries A)))
    (φ : PowerSeries A) :
    expSeriesDerivFun d₂ (expSeriesDerivFun d₁ φ) = expSeriesDerivFun (d₁ + d₂) φ := by
  ext n
  let trunc : PowerSeries A := ∑ j ∈ Finset.range (n + 1),
    algebraMap ℚ R (j.factorial : ℚ)⁻¹ • ((seriesDeriv d₁ : Module.End R (PowerSeries A)) ^ j) φ
  have htrunc : ∀ r ≤ n, PowerSeries.coeff r (expSeriesDerivFun d₁ φ) =
      PowerSeries.coeff r trunc := fun r hr ↦ by
    rw [coeff_expSeriesDerivFun_of_le hd₁ φ hr, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [PowerSeries.coeff_smul]
  rw [coeff_expSeriesDerivFun, coeff_expSeriesDerivFun]
  have hL :
      (∑ i ∈ Finset.range (n + 1),
        algebraMap ℚ R (i.factorial : ℚ)⁻¹ • PowerSeries.coeff n
          (((seriesDeriv d₂ : Module.End R (PowerSeries A)) ^ i) (expSeriesDerivFun d₁ φ))) =
      ∑ ij ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        (algebraMap ℚ R (ij.1.factorial : ℚ)⁻¹ * algebraMap ℚ R (ij.2.factorial : ℚ)⁻¹) •
          PowerSeries.coeff n ((((seriesDeriv d₂ : Module.End R (PowerSeries A)) ^ ij.1) *
            ((seriesDeriv d₁ : Module.End R (PowerSeries A)) ^ ij.2)) φ) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_seriesDeriv_pow_congr_le d₂ htrunc i n le_rfl]
    simp only [trunc, map_sum, map_smul, Finset.smul_sum, mul_apply_eq_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_smul, smul_smul]
  rw [hL]
  have hsplit :
      (∑ ij ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        (algebraMap ℚ R (ij.1.factorial : ℚ)⁻¹ * algebraMap ℚ R (ij.2.factorial : ℚ)⁻¹) •
          PowerSeries.coeff n ((((seriesDeriv d₂ : Module.End R (PowerSeries A)) ^ ij.1) *
            ((seriesDeriv d₁ : Module.End R (PowerSeries A)) ^ ij.2)) φ)) =
      ∑ k ∈ Finset.range (n + 1), ∑ ij ∈ Finset.antidiagonal k,
        (algebraMap ℚ R (ij.1.factorial : ℚ)⁻¹ * algebraMap ℚ R (ij.2.factorial : ℚ)⁻¹) •
          PowerSeries.coeff n ((((seriesDeriv d₂ : Module.End R (PowerSeries A)) ^ ij.1) *
            ((seriesDeriv d₁ : Module.End R (PowerSeries A)) ^ ij.2)) φ) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun ij : ℕ × ℕ ↦ ij.1 + ij.2 < n + 1)
        (Finset.range (n + 1) ×ˢ Finset.range (n + 1)))]
    · rw [Finset.sum_sigma']
      exact Finset.sum_nbij'
        (fun ij ↦ ⟨ij.1 + ij.2, ij⟩)
        (fun x ↦ x.2)
        (fun ⟨i, j⟩ hij ↦ by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_sigma, Finset.mem_antidiagonal] at hij ⊢
          exact ⟨hij.2, trivial⟩)
        (fun ⟨k, ⟨i, j⟩⟩ hx ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal,
            Finset.mem_filter, Finset.mem_product] at hx ⊢
          exact ⟨⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
        (fun ⟨k, ⟨i, j⟩⟩ hx ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
          exact Sigma.ext hx.2 (heq_of_eq rfl))
        (fun _ _ ↦ rfl)
    · rintro ⟨i, j⟩ hij hnot
      rw [Finset.mem_filter] at hnot
      have hge : n < j + i := by
        have : ¬ i + j < n + 1 := fun hlt ↦ hnot ⟨hij, hlt⟩
        omega
      rw [mul_apply_eq_comp,
        coeff_seriesDeriv_pow_eq_zero_of_lt_add hd₂
          (fun m hm ↦ coeff_seriesDeriv_pow_eq_zero_of_lt hd₁ hm φ) hge,
        smul_zero]
  rw [hsplit]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum : ((seriesDeriv (d₁ + d₂) : TauCeti.derivationLieAlgebra R (PowerSeries A)) :
      Module.End R (PowerSeries A)) =
      (seriesDeriv d₂ : Module.End R (PowerSeries A)) +
        (seriesDeriv d₁ : Module.End R (PowerSeries A)) := by
    rw [seriesDeriv_add]
    exact add_comm _ _
  rw [hsum, hcomm.add_pow' k, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [LinearMap.smul_apply, map_nsmul, ← Nat.cast_smul_eq_nsmul R (k.choose ij.1), smul_smul,
    ← map_natCast (algebraMap ℚ R),
    ← map_mul (algebraMap ℚ R) (k.factorial : ℚ)⁻¹ (k.choose ij.1 : ℚ),
    inv_factorial_mul_choose hij, map_mul]

private theorem expSeriesDerivFun_zero_apply (φ : PowerSeries A) :
    expSeriesDerivFun (0 : ℕ → TauCeti.derivationLieAlgebra R A) φ = φ := by
  ext n
  rw [coeff_expSeriesDerivFun, seriesDeriv_zero, Finset.sum_eq_single 0]
  · simp
  · rintro (_ | k) _ hk
    · exact (hk rfl).elim
    · simp [pow_succ']
  · exact fun hn ↦ (hn (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim

omit [Algebra ℚ R] in
private theorem end_pow_bilin {Q : Type*} [AddCommGroup Q] [Module R Q]
    (L : Q →ₗ[R] Q →ₗ[R] Q) (D : Module.End R Q)
    (hD : ∀ x y : Q, D (L x y) = L (D x) y + L x (D y)) :
    ∀ (k : ℕ) (x y : Q),
      (D ^ k) (L x y) =
        ∑ ij ∈ Finset.antidiagonal k, k.choose ij.1 • L ((D ^ ij.1) x) ((D ^ ij.2) y)
  | 0, x, y => by simp
  | k + 1, x, y => by
    rw [pow_succ', mul_apply_eq_comp, end_pow_bilin L D hD k x y, map_sum]
    have hstep :
        (∑ ij ∈ Finset.antidiagonal k, D (k.choose ij.1 • L ((D ^ ij.1) x) ((D ^ ij.2) y))) =
        (∑ ij ∈ Finset.antidiagonal k,
          k.choose ij.1 • L ((D ^ (ij.1 + 1)) x) ((D ^ ij.2) y)) +
        (∑ ij ∈ Finset.antidiagonal k,
          k.choose ij.1 • L ((D ^ ij.1) x) ((D ^ (ij.2 + 1)) y)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [map_nsmul, hD, nsmul_add, pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
    have hA :
        (∑ ij ∈ Finset.antidiagonal k, k.choose ij.1 • L ((D ^ (ij.1 + 1)) x) ((D ^ ij.2) y)) =
        (∑ i ∈ Finset.range k, k.choose i • L ((D ^ (i + 1)) x) ((D ^ (k - i)) y)) +
          L ((D ^ (k + 1)) x) y := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ k.choose a • L ((D ^ (a + 1)) x) ((D ^ b) y)) k,
        Finset.sum_range_succ]
      simp
    have hB :
        (∑ ij ∈ Finset.antidiagonal k, k.choose ij.1 • L ((D ^ ij.1) x) ((D ^ (ij.2 + 1)) y)) =
        L x ((D ^ (k + 1)) y) +
          ∑ i ∈ Finset.range k,
            k.choose (i + 1) • L ((D ^ (i + 1)) x) ((D ^ (k - (i + 1) + 1)) y) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ k.choose a • L ((D ^ a) x) ((D ^ (b + 1)) y)) k,
        Finset.sum_range_succ']
      simp [add_comm]
    have hR :
        (∑ ij ∈ Finset.antidiagonal (k + 1),
          (k + 1).choose ij.1 • L ((D ^ ij.1) x) ((D ^ ij.2) y)) =
        L x ((D ^ (k + 1)) y) +
          (∑ i ∈ Finset.range k,
            (k + 1).choose (i + 1) • L ((D ^ (i + 1)) x) ((D ^ (k + 1 - (i + 1))) y)) +
          L ((D ^ (k + 1)) x) y := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (k + 1).choose a • L ((D ^ a) x) ((D ^ b) y)) (k + 1),
        Finset.sum_range_succ _ (k + 1), Nat.sub_self, Nat.choose_self, pow_zero,
        one_apply_eq_self, one_smul, Finset.sum_range_succ' _ k, Nat.choose_zero_right,
        Nat.sub_zero, pow_zero, one_apply_eq_self, one_smul]
      abel
    have hmid :
        (∑ i ∈ Finset.range k,
          k.choose i • L ((D ^ (i + 1)) x) ((D ^ (k - i)) y)) +
        (∑ i ∈ Finset.range k,
          k.choose (i + 1) • L ((D ^ (i + 1)) x) ((D ^ (k - (i + 1) + 1)) y)) =
        ∑ i ∈ Finset.range k,
          (k + 1).choose (i + 1) • L ((D ^ (i + 1)) x) ((D ^ (k + 1 - (i + 1))) y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hsub1 : k - (i + 1) + 1 = k - i := by omega
      have hsub2 : k + 1 - (i + 1) = k - i := by omega
      rw [hsub1, hsub2, ← add_nsmul, Nat.choose_succ_succ]
    rw [hstep, hA, hB, hR, ← hmid]
    abel

private theorem expSeriesDerivFun_map_bilin {B : Type*} [Ring B] [Algebra R B]
    (L : PowerSeries B →ₗ[R] PowerSeries B →ₗ[R] PowerSeries B)
    (hL_coeff : ∀ (n : ℕ) (φ₁ φ₂ ψ₁ ψ₂ : PowerSeries B),
      (∀ r ≤ n, PowerSeries.coeff r φ₁ = PowerSeries.coeff r φ₂) →
      (∀ r ≤ n, PowerSeries.coeff r ψ₁ = PowerSeries.coeff r ψ₂) →
      PowerSeries.coeff n (L φ₁ ψ₁) = PowerSeries.coeff n (L φ₂ ψ₂))
    (hL_zero : ∀ {i j n : ℕ} {φ ψ : PowerSeries B},
      (∀ a < i, PowerSeries.coeff a φ = 0) →
      (∀ b < j, PowerSeries.coeff b ψ = 0) →
      n < i + j → PowerSeries.coeff n (L φ ψ) = 0)
    {d : ℕ → TauCeti.derivationLieAlgebra R B} (hd0 : d 0 = 0)
    (hD : ∀ φ ψ : PowerSeries B,
      (seriesDeriv d : Module.End R (PowerSeries B)) (L φ ψ) =
        L ((seriesDeriv d : Module.End R (PowerSeries B)) φ) ψ +
          L φ ((seriesDeriv d : Module.End R (PowerSeries B)) ψ))
    (φ ψ : PowerSeries B) :
    expSeriesDerivFun d (L φ ψ) = L (expSeriesDerivFun d φ) (expSeriesDerivFun d ψ) := by
  ext n
  let D : Module.End R (PowerSeries B) := seriesDeriv d
  let U : PowerSeries B :=
    ∑ i ∈ Finset.range (n + 1), algebraMap ℚ R (i.factorial : ℚ)⁻¹ • (D ^ i) φ
  let V : PowerSeries B :=
    ∑ j ∈ Finset.range (n + 1), algebraMap ℚ R (j.factorial : ℚ)⁻¹ • (D ^ j) ψ
  have hU : ∀ r ≤ n, PowerSeries.coeff r (expSeriesDerivFun d φ) = PowerSeries.coeff r U :=
    fun r hr ↦ by
      rw [coeff_expSeriesDerivFun_of_le hd0 φ hr, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [PowerSeries.coeff_smul]
  have hV : ∀ r ≤ n, PowerSeries.coeff r (expSeriesDerivFun d ψ) = PowerSeries.coeff r V :=
    fun r hr ↦ by
      rw [coeff_expSeriesDerivFun_of_le hd0 ψ hr, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [PowerSeries.coeff_smul]
  rw [hL_coeff n _ _ _ _ hU hV]
  have hRHS :
      PowerSeries.coeff n (L U V) =
      ∑ ij ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        (algebraMap ℚ R (ij.1.factorial : ℚ)⁻¹ * algebraMap ℚ R (ij.2.factorial : ℚ)⁻¹) •
          PowerSeries.coeff n (L ((D ^ ij.1) φ) ((D ^ ij.2) ψ)) := by
    rw [Finset.sum_product]
    simp only [U, V, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      PowerSeries.coeff_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm]
  rw [hRHS]
  have hsplit :
      (∑ ij ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        (algebraMap ℚ R (ij.1.factorial : ℚ)⁻¹ * algebraMap ℚ R (ij.2.factorial : ℚ)⁻¹) •
          PowerSeries.coeff n (L ((D ^ ij.1) φ) ((D ^ ij.2) ψ))) =
      ∑ k ∈ Finset.range (n + 1), ∑ ij ∈ Finset.antidiagonal k,
        (algebraMap ℚ R (ij.1.factorial : ℚ)⁻¹ * algebraMap ℚ R (ij.2.factorial : ℚ)⁻¹) •
          PowerSeries.coeff n (L ((D ^ ij.1) φ) ((D ^ ij.2) ψ)) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun ij : ℕ × ℕ ↦ ij.1 + ij.2 < n + 1)
        (Finset.range (n + 1) ×ˢ Finset.range (n + 1)))]
    · rw [Finset.sum_sigma']
      exact Finset.sum_nbij'
        (fun ij ↦ ⟨ij.1 + ij.2, ij⟩)
        (fun x ↦ x.2)
        (fun ⟨i, j⟩ hij ↦ by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_sigma, Finset.mem_antidiagonal] at hij ⊢
          exact ⟨hij.2, trivial⟩)
        (fun ⟨k, ⟨i, j⟩⟩ hx ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal,
            Finset.mem_filter, Finset.mem_product] at hx ⊢
          exact ⟨⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
        (fun ⟨k, ⟨i, j⟩⟩ hx ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
          exact Sigma.ext hx.2 (heq_of_eq rfl))
        (fun _ _ ↦ rfl)
    · rintro ⟨i, j⟩ hij hnot
      rw [Finset.mem_filter] at hnot
      have hgt : n < i + j := by
        have : ¬ i + j < n + 1 := fun hlt ↦ hnot ⟨hij, hlt⟩
        omega
      rw [hL_zero (fun a ha ↦ coeff_seriesDeriv_pow_eq_zero_of_lt hd0 ha φ)
          (fun b hb ↦ coeff_seriesDeriv_pow_eq_zero_of_lt hd0 hb ψ) hgt, smul_zero]
  rw [hsplit, coeff_expSeriesDerivFun]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [end_pow_bilin L D hD k φ ψ, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul R (k.choose ij.1), smul_smul,
    ← map_natCast (algebraMap ℚ R), ← map_mul, inv_factorial_mul_choose hij, map_mul]

private theorem expSeriesDerivFun_mul {d : ℕ → TauCeti.derivationLieAlgebra R A}
    (hd0 : d 0 = 0) (φ ψ : PowerSeries A) :
    expSeriesDerivFun d (φ * ψ) = expSeriesDerivFun d φ * expSeriesDerivFun d ψ :=
  expSeriesDerivFun_map_bilin (LinearMap.mul R (PowerSeries A))
    (fun n φ₁ φ₂ ψ₁ ψ₂ hφ hψ ↦ by
      simp only [LinearMap.mul_apply', PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      rw [hφ ij.1 (by omega), hψ ij.2 (by omega)])
    (fun {i j n φ' ψ'} hφ' hψ' hn ↦ by
      simp only [LinearMap.mul_apply', PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha : ab.1 < i
      · rw [hφ' ab.1 ha, zero_mul]
      · rw [hψ' ab.2 (by omega), mul_zero])
    hd0
    (fun φ' ψ' ↦ TauCeti.derivationLieAlgebra.leibniz (seriesDeriv d) φ' ψ')
    φ ψ

private theorem expSeriesDerivFun_one (d : ℕ → TauCeti.derivationLieAlgebra R A) :
    expSeriesDerivFun d (1 : PowerSeries A) = 1 := by
  ext n
  rw [coeff_expSeriesDerivFun, Finset.sum_eq_single 0]
  · simp
  · rintro (_ | k) _ hk
    · exact (hk rfl).elim
    · rw [pow_succ, mul_apply_eq_comp,
        TauCeti.derivationLieAlgebra.apply_one_eq_zero (seriesDeriv d), map_zero, map_zero,
        smul_zero]
  · exact fun hn ↦ (hn (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim

/-- Formal automorphism exponential `exp(∑_{m ≥ 1} X^m d_m) : PowerSeries A ≃ₐ[R] PowerSeries A`
of a positively-graded derivation sequence `d` (`d 0 = 0`). -/
noncomputable def expSeriesDeriv (d : ℕ → TauCeti.derivationLieAlgebra R A) (hd0 : d 0 = 0) :
    PowerSeries A ≃ₐ[R] PowerSeries A where
  toFun := expSeriesDerivFun d
  invFun := expSeriesDerivFun (-d)
  left_inv φ := by
    have hcomm : Commute (seriesDeriv (-d) : Module.End R (PowerSeries A))
        (seriesDeriv d : Module.End R (PowerSeries A)) := by
      rw [seriesDeriv_neg]; exact Commute.neg_left rfl
    rw [expSeriesDerivFun_comp_of_commute hd0 (by simp [hd0]) hcomm, add_neg_cancel,
      expSeriesDerivFun_zero_apply]
  right_inv φ := by
    have hcomm : Commute (seriesDeriv d : Module.End R (PowerSeries A))
        (seriesDeriv (-d) : Module.End R (PowerSeries A)) := by
      rw [seriesDeriv_neg]; exact Commute.neg_right rfl
    rw [expSeriesDerivFun_comp_of_commute (by simp [hd0]) hd0 hcomm, neg_add_cancel,
      expSeriesDerivFun_zero_apply]
  map_mul' := expSeriesDerivFun_mul hd0
  map_add' := (expSeriesDerivFun d).map_add
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one, map_smul, expSeriesDerivFun_one]

/-- Definitional unfolding of `expSeriesDeriv`. -/
theorem expSeriesDeriv_def (d : ℕ → TauCeti.derivationLieAlgebra R A) (hd0 : d 0 = 0)
    (φ : PowerSeries A) :
    expSeriesDeriv d hd0 φ =
      PowerSeries.mk fun n ↦
        ∑ k ∈ Finset.range (n + 1),
          algebraMap ℚ R (k.factorial : ℚ)⁻¹ •
            PowerSeries.coeff n (((seriesDeriv d : Module.End R (PowerSeries A)) ^ k) φ) := by
  rfl

/-- If `seriesDeriv d` acts as a derivation of a filtered bilinear operation `L` on
`PowerSeries B`, then `expSeriesDeriv d hd0` preserves `L`. -/
theorem expSeriesDeriv_map_bilin {B : Type*} [Ring B] [Algebra R B]
    (L : PowerSeries B →ₗ[R] PowerSeries B →ₗ[R] PowerSeries B)
    (hL_coeff : ∀ (n : ℕ) (φ₁ φ₂ ψ₁ ψ₂ : PowerSeries B),
      (∀ r ≤ n, PowerSeries.coeff r φ₁ = PowerSeries.coeff r φ₂) →
      (∀ r ≤ n, PowerSeries.coeff r ψ₁ = PowerSeries.coeff r ψ₂) →
      PowerSeries.coeff n (L φ₁ ψ₁) = PowerSeries.coeff n (L φ₂ ψ₂))
    (hL_zero : ∀ {i j n : ℕ} {φ ψ : PowerSeries B},
      (∀ a < i, PowerSeries.coeff a φ = 0) →
      (∀ b < j, PowerSeries.coeff b ψ = 0) →
      n < i + j → PowerSeries.coeff n (L φ ψ) = 0)
    {d : ℕ → TauCeti.derivationLieAlgebra R B} (hd0 : d 0 = 0)
    (hD : ∀ φ ψ : PowerSeries B,
      (seriesDeriv d : Module.End R (PowerSeries B)) (L φ ψ) =
        L ((seriesDeriv d : Module.End R (PowerSeries B)) φ) ψ +
          L φ ((seriesDeriv d : Module.End R (PowerSeries B)) ψ))
    (φ ψ : PowerSeries B) :
    expSeriesDeriv d hd0 (L φ ψ) = L (expSeriesDeriv d hd0 φ) (expSeriesDeriv d hd0 ψ) :=
  expSeriesDerivFun_map_bilin L hL_coeff hL_zero hd0 hD φ ψ

@[simp, grind =]
theorem coeff_expSeriesDeriv (d : ℕ → TauCeti.derivationLieAlgebra R A) (hd0 : d 0 = 0)
    (φ : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff n (expSeriesDeriv d hd0 φ) =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (k.factorial : ℚ)⁻¹ •
          PowerSeries.coeff n (((seriesDeriv d : Module.End R (PowerSeries A)) ^ k) φ) :=
  coeff_expSeriesDerivFun d φ n

/-- Truncated sum expansion of `expSeriesDeriv` up to any upper bound `m ≥ n`. -/
theorem coeff_expSeriesDeriv_of_le {d : ℕ → TauCeti.derivationLieAlgebra R A} (hd0 : d 0 = 0)
    (φ : PowerSeries A) {n m : ℕ} (hm : n ≤ m) :
    PowerSeries.coeff n (expSeriesDeriv d hd0 φ) =
      ∑ k ∈ Finset.range (m + 1),
        algebraMap ℚ R (k.factorial : ℚ)⁻¹ •
          PowerSeries.coeff n (((seriesDeriv d : Module.End R (PowerSeries A)) ^ k) φ) :=
  coeff_expSeriesDerivFun_of_le hd0 φ hm

@[simp, grind =]
theorem constantCoeff_expSeriesDeriv (d : ℕ → TauCeti.derivationLieAlgebra R A) (hd0 : d 0 = 0)
    (φ : PowerSeries A) :
    PowerSeries.constantCoeff (expSeriesDeriv d hd0 φ) = PowerSeries.constantCoeff φ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expSeriesDeriv, Finset.range_one,
    Finset.sum_singleton]
  simp

@[simp]
theorem expSeriesDeriv_symm (d : ℕ → TauCeti.derivationLieAlgebra R A) (hd0 : d 0 = 0) :
    (expSeriesDeriv d hd0).symm = expSeriesDeriv (-d) (by simp [hd0]) :=
  AlgEquiv.ext fun _ ↦ rfl

@[simp, grind =]
theorem expSeriesDeriv_X (d : ℕ → TauCeti.derivationLieAlgebra R A) (hd0 : d 0 = 0) :
    expSeriesDeriv d hd0 PowerSeries.X = PowerSeries.X := by
  ext n
  rw [coeff_expSeriesDeriv, Finset.sum_eq_single 0]
  · simp
  · rintro (_ | k) _ hk
    · exact (hk rfl).elim
    · rw [pow_succ, mul_apply_eq_comp, seriesDeriv_X, map_zero, map_zero, smul_zero]
  · exact fun hn ↦ (hn (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim

omit [Algebra ℚ R] in
/-- Single-term derivation sequence placing `D` at perturbation degree `1` and `0` elsewhere. -/
def singleDerivSeq (D : TauCeti.derivationLieAlgebra R A) :
    ℕ → TauCeti.derivationLieAlgebra R A :=
  fun m ↦ if m = 1 then D else 0

omit [Algebra ℚ R] in
/-- Definitional unfolding of `singleDerivSeq`. -/
theorem singleDerivSeq_def (D : TauCeti.derivationLieAlgebra R A) :
    singleDerivSeq D = fun m ↦ if m = 1 then D else 0 := by
  rfl

omit [Algebra ℚ R] in
@[simp, grind =]
theorem singleDerivSeq_apply (D : TauCeti.derivationLieAlgebra R A) (m : ℕ) :
    singleDerivSeq D m = if m = 1 then D else 0 := by
  rfl

/-- Compatibility of `expSeriesDeriv` on `singleDerivSeq D` with `PowerSeries.formalExpDeriv D`. -/
theorem expSeriesDeriv_singleDerivSeq (D : TauCeti.derivationLieAlgebra R A) :
    expSeriesDeriv (singleDerivSeq D) (by simp) = PowerSeries.formalExpDeriv D := by
  have hpow : ∀ (k n : ℕ) (φ : PowerSeries A),
      PowerSeries.coeff n
          (((seriesDeriv (singleDerivSeq D) : Module.End R (PowerSeries A)) ^ k) φ) =
        if k ≤ n then ((D : Module.End R A) ^ k) (PowerSeries.coeff (n - k) φ) else 0 := by
    intro k
    induction k with
    | zero => intro n φ; simp
    | succ k ih =>
      intro n φ
      rcases n with _ | n
      · rw [coeff_seriesDeriv_pow_eq_zero_of_lt (by simp) (Nat.zero_lt_succ k) φ]
        simp
      · rw [pow_succ', mul_apply_eq_comp, coeff_seriesDeriv,
          Finset.sum_eq_single (1, n)]
        · simp only [singleDerivSeq_apply, ↓reduceIte, ih n φ, pow_succ', mul_apply_eq_comp,
            Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
          split_ifs <;> simp
        · rintro ⟨i, j⟩ hmem hne
          rw [Finset.mem_antidiagonal] at hmem
          by_cases hi : i = 1
          · exact (hne (Prod.ext hi (by omega))).elim
          · simp [singleDerivSeq_apply, hi]
        · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (by omega))).elim
  refine AlgEquiv.ext fun φ ↦ ?_
  ext n
  rw [coeff_expSeriesDeriv, PowerSeries.coeff_formalExpDeriv,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k m ↦
        algebraMap ℚ R (k.factorial : ℚ)⁻¹ • ((D : Module.End R A) ^ k) (PowerSeries.coeff m φ))
      n]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [hpow k n φ, ite_eq_left_iff.mpr (fun hnot ↦ (hnot (Nat.lt_succ_iff.mp hk)).elim)]

/-- Naturality of `expSeriesDeriv` under an `R`-algebra homomorphism intertwining `dA` and `dB`. -/
theorem map_expSeriesDeriv {B : Type*} [Ring B] [Algebra R B] (Φ : A →ₐ[R] B)
    {dA : ℕ → TauCeti.derivationLieAlgebra R A} {dB : ℕ → TauCeti.derivationLieAlgebra R B}
    (hdA : dA 0 = 0) (hdB : dB 0 = 0)
    (hΦ : ∀ (m : ℕ) (a : A), Φ ((dA m : Module.End R A) a) = (dB m : Module.End R B) (Φ a))
    (φ : PowerSeries A) :
    PowerSeries.map (Φ : A →+* B) (expSeriesDeriv dA hdA φ) =
      expSeriesDeriv dB hdB (PowerSeries.map (Φ : A →+* B) φ) := by
  have hpow : ∀ (k : ℕ) (ψ : PowerSeries A),
      PowerSeries.map (Φ : A →+* B) (((seriesDeriv dA : Module.End R (PowerSeries A)) ^ k) ψ) =
        ((seriesDeriv dB : Module.End R (PowerSeries B)) ^ k)
          (PowerSeries.map (Φ : A →+* B) ψ) := by
    intro k
    induction k with
    | zero => intro ψ; simp
    | succ k ih =>
      intro ψ
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
      ext n
      simp [coeff_seriesDeriv, hΦ]
  ext n
  simp only [PowerSeries.coeff_map, coeff_expSeriesDeriv, RingHom.coe_coe, map_sum,
    AlgHom.map_smul_of_tower]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hpow k φ, PowerSeries.coeff_map]
  rfl

/-- First-order perturbation coefficient of `expSeriesDeriv d hd0 (PowerSeries.C a)`. -/
theorem coeff_one_expSeriesDeriv_C {d : ℕ → TauCeti.derivationLieAlgebra R A} (hd0 : d 0 = 0)
    (a : A) :
    PowerSeries.coeff 1 (expSeriesDeriv d hd0 (PowerSeries.C a)) =
      (d 1 : Module.End R A) a := by
  have hr : Finset.range 2 = {0, 1} := by decide
  have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [coeff_expSeriesDeriv, hr, Finset.sum_pair (by decide)]
  simp [ha1, hd0]

/-- Second-order perturbation coefficient of `expSeriesDeriv d hd0 (PowerSeries.C a)`. -/
theorem coeff_two_expSeriesDeriv_C {d : ℕ → TauCeti.derivationLieAlgebra R A} (hd0 : d 0 = 0)
    (a : A) :
    PowerSeries.coeff 2 (expSeriesDeriv d hd0 (PowerSeries.C a)) =
      (d 2 : Module.End R A) a +
        algebraMap ℚ R (2 : ℚ)⁻¹ • (d 1 : Module.End R A) ((d 1 : Module.End R A) a) := by
  have hr : Finset.range 3 = {0, 1, 2} := by decide
  have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have ha2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have hd2_2 : PowerSeries.coeff 2
      (((seriesDeriv d : Module.End R (PowerSeries A)) ^ 2) (PowerSeries.C a)) =
      (d 1 : Module.End R A) ((d 1 : Module.End R A) a) := by
    rw [sq, mul_apply_eq_comp, coeff_seriesDeriv, ha2]
    simp [hd0, ha1]
  rw [coeff_expSeriesDeriv, hr, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [hd2_2, ha2, PowerSeries.coeff_C]

/-- Third-order perturbation coefficient of `expSeriesDeriv d hd0 (PowerSeries.C a)`. -/
theorem coeff_three_expSeriesDeriv_C {d : ℕ → TauCeti.derivationLieAlgebra R A} (hd0 : d 0 = 0)
    (a : A) :
    PowerSeries.coeff 3 (expSeriesDeriv d hd0 (PowerSeries.C a)) =
      (d 3 : Module.End R A) a +
        algebraMap ℚ R (2 : ℚ)⁻¹ •
          ((d 1 : Module.End R A) ((d 2 : Module.End R A) a) +
            (d 2 : Module.End R A) ((d 1 : Module.End R A) a)) +
        algebraMap ℚ R (6 : ℚ)⁻¹ •
          (d 1 : Module.End R A) ((d 1 : Module.End R A) ((d 1 : Module.End R A) a)) := by
  have hr : Finset.range 4 = {0, 1, 2, 3} := by decide
  have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have ha2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have ha3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  have hd2_2 : PowerSeries.coeff 2
      (((seriesDeriv d : Module.End R (PowerSeries A)) ^ 2) (PowerSeries.C a)) =
      (d 1 : Module.End R A) ((d 1 : Module.End R A) a) := by
    rw [sq, mul_apply_eq_comp, coeff_seriesDeriv, ha2]
    simp [hd0, ha1]
  have hd2_3 : PowerSeries.coeff 3
      (((seriesDeriv d : Module.End R (PowerSeries A)) ^ 2) (PowerSeries.C a)) =
      (d 1 : Module.End R A) ((d 2 : Module.End R A) a) +
        (d 2 : Module.End R A) ((d 1 : Module.End R A) a) := by
    rw [sq, mul_apply_eq_comp, coeff_seriesDeriv, ha3]
    simp [hd0, ha2, ha1]
  have hd3_3 : PowerSeries.coeff 3
      (((seriesDeriv d : Module.End R (PowerSeries A)) ^ 3) (PowerSeries.C a)) =
      (d 1 : Module.End R A) ((d 1 : Module.End R A) ((d 1 : Module.End R A) a)) := by
    rw [pow_succ', mul_apply_eq_comp, coeff_seriesDeriv, ha3]
    simp [hd0, hd2_2,
      coeff_seriesDeriv_pow_eq_zero_of_lt hd0 (by decide : 1 < 2) (PowerSeries.C a),
      coeff_seriesDeriv_pow_eq_zero_of_lt hd0 (by decide : 0 < 2) (PowerSeries.C a)]
  rw [coeff_expSeriesDeriv, hr, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  simp only [Nat.factorial, Nat.cast_one, inv_one, map_one, one_smul, pow_zero,
    one_apply_eq_self, PowerSeries.coeff_C, OfNat.ofNat_ne_zero, ↓reduceIte, zero_add, pow_one,
    coeff_seriesDeriv_C, hd2_3, hd3_3, add_assoc]
  norm_num

end ExpSeriesDeriv

end Papers.arxiv_2512_23100
