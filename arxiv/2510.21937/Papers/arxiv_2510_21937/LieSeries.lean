module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandra Celletti, Christoph Lhotka,
   Giuseppe Pucacco, "The dynamics around the collinear points of the elliptic three-body
   problem: A normal form approach", arXiv:2510.21937, https://arxiv.org/abs/2510.21937v1, DOI:
   https://doi.org/10.1016/j.physd.2024.134302. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2510_21937.TrigPhasePoly

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Lie-Series Canonical Transformations and Coordinate-Inversion Recursion

This module formalizes Poisson-preserving formal Lie-series transformations on
`PowerSeries TrigPhasePoly`, the coordinate-inversion sequence `w_k = {W, χ_k} + Γ_k`, and the
extended-phase-space action-shift step from Celletti, Lhotka, and Pucacco (`arXiv:2510.21937v1`),
under standard Lean axioms.

## Main declarations

- `psBilin`, `psPoisson`, `psPoisson_skew`, `psPoisson_self`: coefficientwise extension of the
  Darboux Poisson bracket to formal `ε`-power series `PowerSeries TrigPhasePoly`.
- `lieAd`, `iterLieAd`, `expLieStep`, `expLieStep_psPoisson`, `expLieEquiv`: iterated Lie adjoint
  operator `L_χ^r`, order-`k` exponential `exp(ε^k L_{χ_k})`, Poisson-automorphism preservation, and
  explicit inverse `exp(ε^k L_{-χ_k})`.
- `lieSeriesTransform`, `lieSeriesTransform_psPoisson`, `coeff_lieSeriesTransform_stabilize`,
  `lieGamma`, `solss_coeff_zero`, `solss_coeff_one`, `solss_coeff_two`, `solss_coeff_succ`:
  composed `N`-step Lie transform and the coordinate-inversion recursion `w_k = {W, χ_k} + Γ_k`.
- `extShift`, `extExpLieStep`, `coeff_extExpLieStep_H0Res`, `totalDegree_extExpLieStep_le`:
  extended-phase-space Lie step subtracting `homologicalOp lamx omegaz χ_k` at order `k` while
  preserving polynomial degree bounds.

## Source correspondence

- Section 2.5 (`\label{normf}`, Proposition `\label{pro:cm}`, `E_HALO_v15_C.tex`, lines 577–601)
  and Section 3 (`\label{sec:NF1}`, lines 623–638, 708–722):
  `expLieStep`, `expLieEquiv`, `lieSeriesTransform`, `lieGamma`, `solss_coeff_zero`,
  `solss_coeff_one`, `solss_coeff_two`, `solss_coeff_succ`, `extExpLieStep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_21937

noncomputable section

open MvPolynomial

/-- Coefficientwise extension of a `ℂ`-bilinear map `B` on `TrigPhasePoly` to
`PowerSeries TrigPhasePoly`. -/
def psBilin (B : TrigPhasePoly →ₗ[ℂ] TrigPhasePoly →ₗ[ℂ] TrigPhasePoly) :
    PowerSeries TrigPhasePoly →ₗ[ℂ] PowerSeries TrigPhasePoly →ₗ[ℂ] PowerSeries TrigPhasePoly where
  toFun f :=
    { toFun := fun g ↦ PowerSeries.mk fun n ↦
        ∑ p ∈ Finset.antidiagonal n, B (PowerSeries.coeff p.1 f) (PowerSeries.coeff p.2 g)
      map_add' g₁ g₂ := PowerSeries.ext fun n ↦ by
        simp only [PowerSeries.coeff_mk, map_add, Finset.sum_add_distrib]
      map_smul' c g := PowerSeries.ext fun n ↦ by
        simp only [PowerSeries.coeff_mk, PowerSeries.coeff_smul, map_smul, Finset.smul_sum,
          RingHom.id_apply] }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ PowerSeries.ext fun n ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, map_add,
      LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' c f := LinearMap.ext fun g ↦ PowerSeries.ext fun n ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, PowerSeries.coeff_smul,
      map_smul, LinearMap.smul_apply, Finset.smul_sum, RingHom.id_apply]

/-- Coefficient formula for `psBilin`. -/
@[simp]
theorem coeff_psBilin (B : TrigPhasePoly →ₗ[ℂ] TrigPhasePoly →ₗ[ℂ] TrigPhasePoly)
    (n : ℕ) (f g : PowerSeries TrigPhasePoly) :
    PowerSeries.coeff n (psBilin B f g) =
      ∑ p ∈ Finset.antidiagonal n, B (PowerSeries.coeff p.1 f) (PowerSeries.coeff p.2 g) :=
  PowerSeries.coeff_mk n
    (fun m ↦ ∑ p ∈ Finset.antidiagonal m, B (PowerSeries.coeff p.1 f) (PowerSeries.coeff p.2 g))

/-- Formal multiplication on `PowerSeries TrigPhasePoly` equals `psBilin (LinearMap.mul ℂ _)`. -/
theorem psBilin_mul_eq_mul (f g : PowerSeries TrigPhasePoly) :
    psBilin (LinearMap.mul ℂ TrigPhasePoly) f g = f * g :=
  PowerSeries.ext fun n ↦ by rw [coeff_psBilin, PowerSeries.coeff_mul]; rfl

/-- Coefficientwise formal Poisson bracket on `PowerSeries TrigPhasePoly`. -/
def psPoisson :
    PowerSeries TrigPhasePoly →ₗ[ℂ] PowerSeries TrigPhasePoly →ₗ[ℂ] PowerSeries TrigPhasePoly :=
  psBilin trigPoisson

/-- Definitional unfolding of `psPoisson`. -/
theorem psPoisson_def : psPoisson = psBilin trigPoisson := by rfl

/-- Coefficient formula for `psPoisson`. -/
@[simp]
theorem coeff_psPoisson (n : ℕ) (f g : PowerSeries TrigPhasePoly) :
    PowerSeries.coeff n (psPoisson f g) =
      ∑ p ∈ Finset.antidiagonal n,
        trigPoisson (PowerSeries.coeff p.1 f) (PowerSeries.coeff p.2 g) :=
  coeff_psBilin trigPoisson n f g

/-- Skew-symmetry `psPoisson f g = -psPoisson g f`. -/
theorem psPoisson_skew (f g : PowerSeries TrigPhasePoly) : psPoisson f g = -psPoisson g f :=
  PowerSeries.ext fun n ↦ by
    simp only [coeff_psPoisson, map_neg]
    conv_rhs => rw [← Finset.sum_neg_distrib, ← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun p _ ↦ trigPoisson_skew _ _

/-- Alternating diagonal `psPoisson f f = 0`. -/
@[simp]
theorem psPoisson_self (f : PowerSeries TrigPhasePoly) : psPoisson f f = 0 :=
  PowerSeries.ext fun n ↦ by
    rw [coeff_psPoisson, map_zero]
    have h : 2 • ∑ p ∈ Finset.antidiagonal n,
        trigPoisson (PowerSeries.coeff p.1 f) (PowerSeries.coeff p.2 f) = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [← Finset.Nat.sum_antidiagonal_swap]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun p _ ↦ by simp [trigPoisson_skew (PowerSeries.coeff p.2 f)]
    exact (smul_eq_zero.mp h).resolve_left (by decide)

/-- The adjoint Lie derivation `F ↦ {F, χ}` on `TrigPhasePoly`. -/
def lieAd (χ : TrigPhasePoly) : Derivation ℂ TrigPhasePoly TrigPhasePoly where
  toLinearMap := trigPoisson.flip χ
  map_one_eq_zero' := by rw [LinearMap.flip_apply, ← C_1, trigPoisson_C_left]
  leibniz' F G := by simp only [LinearMap.flip_apply, trigPoisson_mul_left, smul_eq_mul]; ring

/-- Definitional unfolding of `lieAd`. -/
theorem lieAd_def (χ : TrigPhasePoly) :
    (lieAd χ : TrigPhasePoly → TrigPhasePoly) = (trigPoisson · χ) := by rfl

/-- Evaluation formula `lieAd χ F = trigPoisson F χ`. -/
@[simp]
theorem lieAd_apply (χ F : TrigPhasePoly) : lieAd χ F = trigPoisson F χ := by rfl

/-- `lieAd χ` is a Poisson derivation of `(TrigPhasePoly, trigPoisson)`. -/
theorem lieAd_trigPoisson (χ F G : TrigPhasePoly) :
    lieAd χ (trigPoisson F G) =
      trigPoisson (lieAd χ F) G + trigPoisson F (lieAd χ G) := by
  simp only [lieAd_apply]
  exact trigPoisson_right_leibniz_bracket F G χ

/-- `lieAd (-χ) = -lieAd χ`. -/
@[simp]
theorem lieAd_neg (χ : TrigPhasePoly) : lieAd (-χ) = -lieAd χ := by ext F; simp

/-- Degree bound `(lieAd χ F).totalDegree ≤ F.totalDegree + χ.totalDegree - 2`. -/
theorem totalDegree_lieAd_le (χ F : TrigPhasePoly) :
    (lieAd χ F).totalDegree ≤ F.totalDegree + χ.totalDegree - 2 :=
  totalDegree_trigPoisson_le F χ

/-- Iterated Lie adjoint operator `L_χ^r`. -/
def iterLieAd (χ : TrigPhasePoly) : ℕ → (TrigPhasePoly →ₗ[ℂ] TrigPhasePoly)
  | 0 => LinearMap.id
  | r + 1 => (lieAd χ).toLinearMap.comp (iterLieAd χ r)

/-- Zero-th iterate `iterLieAd χ 0 = id`. -/
@[simp]
theorem iterLieAd_zero (χ : TrigPhasePoly) : iterLieAd χ 0 = LinearMap.id := by rfl

/-- Successor iterate `iterLieAd χ (r + 1) F = lieAd χ (iterLieAd χ r F)`. -/
@[simp]
theorem iterLieAd_succ (χ : TrigPhasePoly) (r : ℕ) (F : TrigPhasePoly) :
    iterLieAd χ (r + 1) F = lieAd χ (iterLieAd χ r F) := by rfl

/-- Negating the generator scales `iterLieAd (-χ) r` by `(-1 : ℂ) ^ r`. -/
@[simp]
theorem iterLieAd_neg (χ : TrigPhasePoly) (r : ℕ) (F : TrigPhasePoly) :
    iterLieAd (-χ) r F = (-1 : ℂ) ^ r • iterLieAd χ r F := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [iterLieAd_succ, lieAd_neg, neg_apply, ih, Derivation.map_smul, pow_succ', neg_mul,
      one_mul, neg_smul]

/-- Degree bound for `iterLieAd χ r F` when `χ.totalDegree ≤ k + 2`. -/
theorem totalDegree_iterLieAd_le {χ : TrigPhasePoly} {k : ℕ} (hχ : χ.totalDegree ≤ k + 2)
    (r : ℕ) (F : TrigPhasePoly) :
    (iterLieAd χ r F).totalDegree ≤ F.totalDegree + r * k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iterLieAd_succ]
    have hstep : ∀ G : TrigPhasePoly, (lieAd χ G).totalDegree ≤ G.totalDegree + k := fun G ↦ by
      by_cases hG : G.totalDegree = 0
      · rw [totalDegree_eq_zero_iff_eq_C.mp hG]; simp [lieAd_apply]
      · have := totalDegree_lieAd_le χ G; omega
    refine (hstep _).trans ?_
    have hmul : (r + 1) * k = r * k + k := Nat.succ_mul r k
    omega

private lemma iterLieAd_bilin_leibniz (χ : TrigPhasePoly)
    (B : TrigPhasePoly →ₗ[ℂ] TrigPhasePoly →ₗ[ℂ] TrigPhasePoly)
    (hB : ∀ x y : TrigPhasePoly, lieAd χ (B x y) = B (lieAd χ x) y + B x (lieAd χ y)) :
    ∀ (r : ℕ) (a b : TrigPhasePoly),
      iterLieAd χ r (B a b) =
        ∑ p ∈ Finset.antidiagonal r,
          (r.choose p.1 : ℂ) • B (iterLieAd χ p.1 a) (iterLieAd χ p.2 b) := by
  intro r a b
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iterLieAd_succ, ih, map_sum]
    have hbody : ∀ p : ℕ × ℕ,
        lieAd χ ((r.choose p.1 : ℂ) • B (iterLieAd χ p.1 a) (iterLieAd χ p.2 b)) =
          (r.choose p.1 : ℂ) • B (lieAd χ (iterLieAd χ p.1 a)) (iterLieAd χ p.2 b) +
            (r.choose p.1 : ℂ) • B (iterLieAd χ p.1 a) (lieAd χ (iterLieAd χ p.2 b)) :=
      fun p ↦ by rw [Derivation.map_smul, hB, smul_add]
    simp_rw [hbody, Finset.sum_add_distrib]
    have hleft :
        (∑ p ∈ Finset.antidiagonal r,
            (r.choose p.1 : ℂ) • B (lieAd χ (iterLieAd χ p.1 a)) (iterLieAd χ p.2 b)) =
          ∑ p ∈ Finset.antidiagonal (r + 1),
            ((if p.1 = 0 then (0 : ℂ) else (r.choose (p.1 - 1) : ℂ)) •
              B (iterLieAd χ p.1 a) (iterLieAd χ p.2 b)) := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp only [↓reduceIte, zero_smul, zero_add]
      exact Finset.sum_congr rfl fun p _ ↦ by simp
    have hright :
        (∑ p ∈ Finset.antidiagonal r,
            (r.choose p.1 : ℂ) • B (iterLieAd χ p.1 a) (lieAd χ (iterLieAd χ p.2 b))) =
          ∑ p ∈ Finset.antidiagonal (r + 1),
            ((if p.2 = 0 then (0 : ℂ) else (r.choose p.1 : ℂ)) •
              B (iterLieAd χ p.1 a) (iterLieAd χ p.2 b)) := by
      rw [Finset.Nat.sum_antidiagonal_succ']
      simp only [↓reduceIte, zero_smul, zero_add]
      exact Finset.sum_congr rfl fun p _ ↦ by simp
    rw [hleft, hright, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ hp ↦ ?_
    have hsum : i + j = r + 1 := Finset.mem_antidiagonal.mp hp
    rw [← add_smul]
    congr 1
    rcases i with _ | i
    · have hj : j ≠ 0 := by omega
      simp [hj]
    · rcases j with _ | j
      · have hi : i = r := by omega
        subst hi; simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
        have hr : r = i + (j + 1) := by omega
        subst hr; norm_cast

private lemma invFact_mul_choose {r i j : ℕ} (h : i + j = r) :
    ((Nat.factorial r : ℂ)⁻¹) * (r.choose i : ℂ) =
      ((Nat.factorial i : ℂ)⁻¹) * ((Nat.factorial j : ℂ)⁻¹) := by
  subst h
  have hnat : ((i + j).choose i * Nat.factorial i * Nat.factorial j : ℕ) =
      Nat.factorial (i + j) := by
    rw [Nat.choose_symm_add]; exact Nat.add_choose_mul_factorial_mul_factorial i j
  have hc : ((i + j).choose i : ℂ) * (Nat.factorial i : ℂ) * (Nat.factorial j : ℂ) =
      (Nat.factorial (i + j) : ℂ) := by exact_mod_cast hnat
  have hi : (Nat.factorial i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hj : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hij : (Nat.factorial (i + j) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + j))
  field_simp [hi, hj, hij]
  linear_combination hc

private lemma iterLieAd_bilin_div_factorial (χ : TrigPhasePoly)
    (B : TrigPhasePoly →ₗ[ℂ] TrigPhasePoly →ₗ[ℂ] TrigPhasePoly)
    (hB : ∀ x y : TrigPhasePoly, lieAd χ (B x y) = B (lieAd χ x) y + B x (lieAd χ y))
    (r : ℕ) (a b : TrigPhasePoly) :
    ((Nat.factorial r : ℂ)⁻¹) • iterLieAd χ r (B a b) =
      ∑ p ∈ Finset.antidiagonal r,
        B (((Nat.factorial p.1 : ℂ)⁻¹) • iterLieAd χ p.1 a)
          (((Nat.factorial p.2 : ℂ)⁻¹) • iterLieAd χ p.2 b) := by
  rw [iterLieAd_bilin_leibniz χ B hB, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [smul_smul, invFact_mul_choose (Finset.mem_antidiagonal.mp hp)]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

/-- Order-`k` formal Lie exponential step `exp(ε^k L_{χ_k})` acting on `PowerSeries TrigPhasePoly`.
For `k = 0`, it acts as the identity. -/
def expLieStep (k : ℕ) (χk : TrigPhasePoly) :
    PowerSeries TrigPhasePoly →ₗ[ℂ] PowerSeries TrigPhasePoly where
  toFun f :=
    if k = 0 then f
    else PowerSeries.mk fun n ↦
      ∑ r ∈ Finset.range (n / k + 1),
        ((Nat.factorial r : ℂ)⁻¹) • iterLieAd χk r (PowerSeries.coeff (n - r * k) f)
  map_add' f g := by
    split_ifs with hk
    · rfl
    · exact PowerSeries.ext fun n ↦ by
        simp only [PowerSeries.coeff_mk, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    split_ifs with hk
    · rfl
    · exact PowerSeries.ext fun n ↦ by
        simp only [PowerSeries.coeff_mk, PowerSeries.coeff_smul, map_smul, smul_comm c,
          Finset.smul_sum, RingHom.id_apply]

/-- Coefficient formula for `expLieStep k χk f` when `1 ≤ k`. -/
@[simp]
theorem coeff_expLieStep {k : ℕ} (hk : 1 ≤ k) (χk : TrigPhasePoly)
    (f : PowerSeries TrigPhasePoly) (n : ℕ) :
    PowerSeries.coeff n (expLieStep k χk f) =
      ∑ r ∈ Finset.range (n / k + 1),
        ((Nat.factorial r : ℂ)⁻¹) • iterLieAd χk r (PowerSeries.coeff (n - r * k) f) := by
  have hne : k ≠ 0 := by omega
  change PowerSeries.coeff n (if k = 0 then f else _) = _
  simp [hne]

/-- For `k = 0`, `expLieStep 0 χ₀` is the identity. -/
@[simp]
theorem expLieStep_zero (χ₀ : TrigPhasePoly) (f : PowerSeries TrigPhasePoly) :
    expLieStep 0 χ₀ f = f := by rfl

/-- `expLieStep k χk` fixes coefficients of order `< k`. -/
theorem coeff_expLieStep_lt {k m : ℕ} (hm : m < k) (χk : TrigPhasePoly)
    (f : PowerSeries TrigPhasePoly) :
    PowerSeries.coeff m (expLieStep k χk f) = PowerSeries.coeff m f := by
  have hk : 1 ≤ k := by omega
  rw [coeff_expLieStep hk, Nat.div_eq_of_lt hm]; simp

/-- Order-`k` coefficient formula for `expLieStep k χk f` when `1 ≤ k`. -/
theorem coeff_expLieStep_self {k : ℕ} (hk : 1 ≤ k) (χk : TrigPhasePoly)
    (f : PowerSeries TrigPhasePoly) :
    PowerSeries.coeff k (expLieStep k χk f) =
      PowerSeries.coeff k f + trigPoisson (PowerSeries.coeff 0 f) χk := by
  rw [coeff_expLieStep hk, Nat.div_self hk, Finset.sum_range_succ, Finset.sum_range_one]
  simp [add_comm]

/-- `expLieStep k χk` preserves any bilinear map `B` for which `lieAd χk` is a derivation. -/
theorem expLieStep_psBilin (k : ℕ) (χk : TrigPhasePoly)
    (B : TrigPhasePoly →ₗ[ℂ] TrigPhasePoly →ₗ[ℂ] TrigPhasePoly)
    (hB : ∀ x y : TrigPhasePoly, lieAd χk (B x y) = B (lieAd χk x) y + B x (lieAd χk y))
    (f g : PowerSeries TrigPhasePoly) :
    expLieStep k χk (psBilin B f g) =
      psBilin B (expLieStep k χk f) (expLieStep k χk g) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_expLieStep hk, coeff_psBilin]
  let S := ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1))).filter
    fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦ (q.1.1 + q.1.2) * k + (q.2.1 + q.2.2) = n
  let F : (ℕ × ℕ) × (ℕ × ℕ) → TrigPhasePoly := fun q ↦
    B (((Nat.factorial q.1.1 : ℂ)⁻¹) • iterLieAd χk q.1.1 (PowerSeries.coeff q.2.1 f))
      (((Nat.factorial q.1.2 : ℂ)⁻¹) • iterLieAd χk q.1.2 (PowerSeries.coeff q.2.2 g))
  have hL :
      (∑ r ∈ Finset.range (n / k + 1),
          ((Nat.factorial r : ℂ)⁻¹) •
            iterLieAd χk r (PowerSeries.coeff (n - r * k) (psBilin B f g))) =
        ∑ q ∈ S, F q := by
    simp_rw [coeff_psBilin, map_sum, Finset.smul_sum, iterLieAd_bilin_div_factorial χk B hB]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun t _ ↦ ((t.2.1, t.2.2), (t.1.2.1, t.1.2.2)))
      (fun q _ ↦ ⟨⟨q.1.1 + q.1.2, (q.2.1, q.2.2)⟩, (q.1.1, q.1.2)⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨r, a, b⟩, i, j⟩ ht
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at ht
      rcases ht with ⟨⟨hr, hab⟩, hij⟩
      have hrk : r * k ≤ n := (Nat.le_div_iff_mul_le hk).mp (Nat.lt_succ_iff.mp hr)
      have h1 : i < n + 1 := by nlinarith
      have h2 : j < n + 1 := by nlinarith
      have h3 : a < n + 1 := by omega
      have h4 : b < n + 1 := by omega
      simp [S, h1, h2, h3, h4, hij, hab, hrk]
    · rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ hq
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      have hrk : (i + j) * k ≤ n := by omega
      have hdiv : i + j < n / k + 1 := Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hk).mpr hrk)
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
      exact ⟨⟨hdiv, by omega⟩, trivial⟩
    · rintro ⟨⟨r, a, b⟩, i, j⟩ ht
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at ht
      ext <;> simp [ht.2]
    · rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ _; rfl
    · intro _ _; rfl
  have hR :
      (∑ uv ∈ Finset.antidiagonal n,
          B (PowerSeries.coeff uv.1 (expLieStep k χk f))
            (PowerSeries.coeff uv.2 (expLieStep k χk g))) =
        ∑ q ∈ S, F q := by
    have hsum2 : ∀ uv : ℕ × ℕ,
        B (PowerSeries.coeff uv.1 (expLieStep k χk f))
            (PowerSeries.coeff uv.2 (expLieStep k χk g)) =
          ∑ i ∈ Finset.range (uv.1 / k + 1), ∑ j ∈ Finset.range (uv.2 / k + 1),
            B (((Nat.factorial i : ℂ)⁻¹) • iterLieAd χk i (PowerSeries.coeff (uv.1 - i * k) f))
              (((Nat.factorial j : ℂ)⁻¹) •
                iterLieAd χk j (PowerSeries.coeff (uv.2 - j * k) g)) := by
      intro uv
      rw [coeff_expLieStep hk, coeff_expLieStep hk]
      trans ∑ i ∈ Finset.range (uv.1 / k + 1),
          (B (((Nat.factorial i : ℂ)⁻¹) • iterLieAd χk i (PowerSeries.coeff (uv.1 - i * k) f)))
            (∑ j ∈ Finset.range (uv.2 / k + 1),
              ((Nat.factorial j : ℂ)⁻¹) • iterLieAd χk j (PowerSeries.coeff (uv.2 - j * k) g))
      · rw [map_sum B, LinearMap.sum_apply]
      · exact Finset.sum_congr rfl fun i _ ↦ map_sum (B _) _ _
    simp_rw [hsum2]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun t _ ↦ ((t.1.2, t.2), (t.1.1.1 - t.1.2 * k, t.1.1.2 - t.2 * k)))
      (fun q _ ↦ ⟨⟨(q.1.1 * k + q.2.1, q.1.2 * k + q.2.2), q.1.1⟩, q.1.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨⟨u, v⟩, i⟩, j⟩ ht
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at ht
      rcases ht with ⟨⟨huv, hi⟩, hj⟩
      have hik : i * k ≤ u := (Nat.le_div_iff_mul_le hk).mp (Nat.lt_succ_iff.mp hi)
      have hjk : j * k ≤ v := (Nat.le_div_iff_mul_le hk).mp (Nat.lt_succ_iff.mp hj)
      have h1 : i < n + 1 := by nlinarith
      have h2 : j < n + 1 := by nlinarith
      have h3 : u - i * k < n + 1 := by omega
      have h4 : v - j * k < n + 1 := by omega
      have heq : (i + j) * k + (u - i * k + (v - j * k)) = n := by rw [add_mul]; omega
      simp [S, h1, h2, h3, h4, heq]
    · rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ hq
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      have heq : (i + j) * k + (a + b) = n := hq.2
      rw [add_mul] at heq
      have hi : i < (i * k + a) / k + 1 :=
        Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hk).mpr (Nat.le_add_right _ _))
      have hj : j < (j * k + b) / k + 1 :=
        Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hk).mpr (Nat.le_add_right _ _))
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range]
      exact ⟨⟨by omega, hi⟩, hj⟩
    · rintro ⟨⟨⟨u, v⟩, i⟩, j⟩ ht
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at ht
      have hik : i * k ≤ u := (Nat.le_div_iff_mul_le hk).mp (Nat.lt_succ_iff.mp ht.1.2)
      have hjk : j * k ≤ v := (Nat.le_div_iff_mul_le hk).mp (Nat.lt_succ_iff.mp ht.2)
      ext <;> simp <;> omega
    · rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ _; ext <;> simp
    · intro _ _; rfl
  exact hL.trans hR.symm

/-- `expLieStep k χk` preserves `psPoisson`. -/
theorem expLieStep_psPoisson (k : ℕ) (χk : TrigPhasePoly) (f g : PowerSeries TrigPhasePoly) :
    expLieStep k χk (psPoisson f g) =
      psPoisson (expLieStep k χk f) (expLieStep k χk g) :=
  expLieStep_psBilin k χk trigPoisson (fun x y ↦ lieAd_trigPoisson χk x y) f g

/-- `expLieStep k χk` preserves multiplication in `PowerSeries TrigPhasePoly`. -/
theorem expLieStep_mul (k : ℕ) (χk : TrigPhasePoly) (f g : PowerSeries TrigPhasePoly) :
    expLieStep k χk (f * g) = expLieStep k χk f * expLieStep k χk g := by
  rw [← psBilin_mul_eq_mul, ← psBilin_mul_eq_mul (expLieStep k χk f)]
  exact expLieStep_psBilin k χk (LinearMap.mul ℂ TrigPhasePoly) (fun x y ↦ by
    simp only [LinearMap.mul_apply', Derivation.leibniz, smul_eq_mul]; ring) f g

/-- `expLieStep k χk` fixes constant power series `PowerSeries.C 1 = 1`. -/
theorem expLieStep_one (k : ℕ) (χk : TrigPhasePoly) : expLieStep k χk 1 = 1 := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hiter1 : ∀ m : ℕ, iterLieAd χk (m + 1) 1 = 0 := fun m ↦ by
    induction m with
    | zero => exact (lieAd χk).map_one_eq_zero
    | succ m ihm => rw [iterLieAd_succ, ihm, map_zero]
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_expLieStep hk, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases h0 : n - r * k = 0
    · have hr0 : r ≠ 0 := by
        intro hr
        subst hr
        rw [zero_mul, Nat.sub_zero] at h0
        exact hn h0
      have hc : PowerSeries.coeff (n - r * k) (1 : PowerSeries TrigPhasePoly) = 1 := by simp [h0]
      rcases Nat.exists_eq_succ_of_ne_zero hr0 with ⟨r', rfl⟩
      rw [hc, hiter1 r', smul_zero]
    · simp [PowerSeries.coeff_one, h0]

/-- `expLieStep k χk` fixes `1` and `ℂ`-algebra scalars, bundled as an `AlgHom`. -/
def expLieStepAlgHom (k : ℕ) (χk : TrigPhasePoly) :
    PowerSeries TrigPhasePoly →ₐ[ℂ] PowerSeries TrigPhasePoly where
  toFun := expLieStep k χk
  map_one' := expLieStep_one k χk
  map_mul' := expLieStep_mul k χk
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, map_smul, expLieStep_one]

/-- Evaluation of `expLieStepAlgHom`. -/
@[simp]
theorem expLieStepAlgHom_apply (k : ℕ) (χk : TrigPhasePoly) (f : PowerSeries TrigPhasePoly) :
    expLieStepAlgHom k χk f = expLieStep k χk f := by rfl

/-- Inverse identity `expLieStep k (-χk) (expLieStep k χk f) = f`. -/
theorem expLieStep_neg_comp (k : ℕ) (χk : TrigPhasePoly) (f : PowerSeries TrigPhasePoly) :
    expLieStep k (-χk) (expLieStep k χk f) = f := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_expLieStep hk]
  simp_rw [coeff_expLieStep hk, map_sum, Finset.smul_sum, map_smul, iterLieAd_neg, smul_smul]
  have hadd : ∀ i j : ℕ,
      iterLieAd χk i (iterLieAd χk j (PowerSeries.coeff (n - i * k - j * k) f)) =
        iterLieAd χk (i + j) (PowerSeries.coeff (n - (i + j) * k) f) := by
    intro i j
    have hind : ∀ (a : ℕ) (G : TrigPhasePoly),
        iterLieAd χk a (iterLieAd χk j G) = iterLieAd χk (a + j) G := by
      intro a G
      induction a with
      | zero => simp
      | succ a ih => rw [iterLieAd_succ, ih, Nat.succ_add, iterLieAd_succ]
    rw [hind i, show n - i * k - j * k = n - (i + j) * k by rw [add_mul]; omega]
  simp_rw [hadd]
  rw [Finset.sum_sigma']
  have hbij :
      (∑ t ∈ (Finset.range (n / k + 1)).sigma fun i ↦ Finset.range ((n - i * k) / k + 1),
          ((Nat.factorial t.1 : ℂ)⁻¹ * ((Nat.factorial t.2 : ℂ)⁻¹ * (-1 : ℂ) ^ t.1)) •
            iterLieAd χk (t.1 + t.2) (PowerSeries.coeff (n - (t.1 + t.2) * k) f)) =
        ∑ r ∈ Finset.range (n / k + 1),
          ∑ p ∈ Finset.antidiagonal r,
            ((Nat.factorial p.1 : ℂ)⁻¹ * ((Nat.factorial p.2 : ℂ)⁻¹ * (-1 : ℂ) ^ p.1)) •
              iterLieAd χk r (PowerSeries.coeff (n - r * k) f) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun t _ ↦ ⟨t.1 + t.2, (t.1, t.2)⟩)
      (fun s _ ↦ ⟨s.2.1, s.2.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ ht
      simp only [Finset.mem_sigma, Finset.mem_range] at ht
      have hik : i * k ≤ n := (Nat.le_div_iff_mul_le hk).mp (Nat.lt_succ_iff.mp ht.1)
      have hjk : j * k ≤ n - i * k := (Nat.le_div_iff_mul_le hk).mp (Nat.lt_succ_iff.mp ht.2)
      have hijk : (i + j) * k ≤ n := by rw [add_mul]; omega
      simp [Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hk).mpr hijk)]
    · rintro ⟨r, ⟨i, j⟩⟩ hs
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hs
      have hrk : r * k ≤ n := (Nat.le_div_iff_mul_le hk).mp (Nat.lt_succ_iff.mp hs.1)
      have hik : i * k ≤ n := by nlinarith [hs.2]
      have hjk : j * k ≤ n - i * k := by rw [← hs.2, add_mul] at hrk; omega
      simp [Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hk).mpr hik),
        Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hk).mpr hjk)]
    · rintro ⟨i, j⟩ _; rfl
    · rintro ⟨r, ⟨i, j⟩⟩ hs
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hs
      ext <;> simp [hs.2]
    · rintro ⟨i, j⟩ _; rfl
  rw [hbij]
  have hcancel : ∀ r : ℕ,
      (∑ p ∈ Finset.antidiagonal r,
          ((Nat.factorial p.1 : ℂ)⁻¹ * ((Nat.factorial p.2 : ℂ)⁻¹ * (-1 : ℂ) ^ p.1)) •
            iterLieAd χk r (PowerSeries.coeff (n - r * k) f)) =
        if r = 0 then PowerSeries.coeff n f else 0 := by
    intro r
    rw [← Finset.sum_smul]
    have hcoeff :
        (∑ p ∈ Finset.antidiagonal r,
            (Nat.factorial p.1 : ℂ)⁻¹ * ((Nat.factorial p.2 : ℂ)⁻¹ * (-1 : ℂ) ^ p.1)) =
          if r = 0 then 1 else 0 := by
      have heq :
          (∑ p ∈ Finset.antidiagonal r,
              (Nat.factorial p.1 : ℂ)⁻¹ * ((Nat.factorial p.2 : ℂ)⁻¹ * (-1 : ℂ) ^ p.1)) =
            (Nat.factorial r : ℂ)⁻¹ *
              ∑ p ∈ Finset.antidiagonal r,
                (-1 : ℂ) ^ p.1 * (1 : ℂ) ^ p.2 * (r.choose p.1 : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hinv := invFact_mul_choose (Finset.mem_antidiagonal.mp hp)
        calc
          (Nat.factorial p.1 : ℂ)⁻¹ * ((Nat.factorial p.2 : ℂ)⁻¹ * (-1 : ℂ) ^ p.1)
            = ((Nat.factorial p.1 : ℂ)⁻¹ * (Nat.factorial p.2 : ℂ)⁻¹) * (-1 : ℂ) ^ p.1 := by ring
          _ = ((Nat.factorial r : ℂ)⁻¹ * (r.choose p.1 : ℂ)) * (-1 : ℂ) ^ p.1 := by rw [← hinv]
          _ = (Nat.factorial r : ℂ)⁻¹ * ((-1 : ℂ) ^ p.1 * (1 : ℂ) ^ p.2 * (r.choose p.1 : ℂ)) := by
              ring
      rw [heq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ (-1 : ℂ) ^ a * (1 : ℂ) ^ b * (r.choose a : ℂ)),
        ← add_pow (-1 : ℂ) 1 r]
      norm_num
      split_ifs with hr <;> simp [hr]
    rw [hcoeff]
    split_ifs with hr
    · subst hr; simp
    · simp
  simp_rw [hcancel]; simp

/-- Bundled `ℂ`-algebra equivalence `PowerSeries TrigPhasePoly ≃ₐ[ℂ] PowerSeries TrigPhasePoly`
for `expLieStep k χk` with explicit inverse `expLieStep k (-χk)`. -/
def expLieEquiv (k : ℕ) (χk : TrigPhasePoly) :
    PowerSeries TrigPhasePoly ≃ₐ[ℂ] PowerSeries TrigPhasePoly where
  __ := expLieStepAlgHom k χk
  invFun := expLieStep k (-χk)
  left_inv := expLieStep_neg_comp k χk
  right_inv f := by simpa using expLieStep_neg_comp k (-χk) f

/-- Forward evaluation of `expLieEquiv`. -/
@[simp]
theorem expLieEquiv_apply (k : ℕ) (χk : TrigPhasePoly) (f : PowerSeries TrigPhasePoly) :
    expLieEquiv k χk f = expLieStep k χk f := by rfl

/-- Inverse evaluation of `expLieEquiv`. -/
@[simp]
theorem expLieEquiv_symm_apply (k : ℕ) (χk : TrigPhasePoly) (f : PowerSeries TrigPhasePoly) :
    (expLieEquiv k χk).symm f = expLieStep k (-χk) f := by rfl

/-- Composed formal Lie transform `exp(ε^N L_{χ_N}) ∘ ... ∘ exp(ε L_{χ_1})`. -/
def lieSeriesTransform (χ : ℕ → TrigPhasePoly) :
    ℕ → (PowerSeries TrigPhasePoly →ₐ[ℂ] PowerSeries TrigPhasePoly)
  | 0 => AlgHom.id ℂ (PowerSeries TrigPhasePoly)
  | N + 1 => (expLieStepAlgHom (N + 1) (χ (N + 1))).comp (lieSeriesTransform χ N)

/-- Base case `lieSeriesTransform χ 0 = id`. -/
@[simp]
theorem lieSeriesTransform_zero (χ : ℕ → TrigPhasePoly) (f : PowerSeries TrigPhasePoly) :
    lieSeriesTransform χ 0 f = f := by rfl

/-- Inductive step `lieSeriesTransform χ (N + 1) f = expLieStep (N + 1) (χ (N + 1)) (...)`. -/
@[simp]
theorem lieSeriesTransform_succ (χ : ℕ → TrigPhasePoly) (N : ℕ)
    (f : PowerSeries TrigPhasePoly) :
    lieSeriesTransform χ (N + 1) f =
      expLieStep (N + 1) (χ (N + 1)) (lieSeriesTransform χ N f) := by rfl

/-- `lieSeriesTransform χ N` is a formal canonical transformation preserving `psPoisson`. -/
theorem lieSeriesTransform_psPoisson (χ : ℕ → TrigPhasePoly) (N : ℕ)
    (f g : PowerSeries TrigPhasePoly) :
    lieSeriesTransform χ N (psPoisson f g) =
      psPoisson (lieSeriesTransform χ N f) (lieSeriesTransform χ N g) := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [lieSeriesTransform_succ, ih, expLieStep_psPoisson]

/-- Coefficient stabilization: for `k ≤ N`, the `k`-th coefficient of `lieSeriesTransform χ N f`
equals that of `lieSeriesTransform χ k f`. -/
theorem coeff_lieSeriesTransform_stabilize (χ : ℕ → TrigPhasePoly) {k N : ℕ} (h : k ≤ N)
    (f : PowerSeries TrigPhasePoly) :
    PowerSeries.coeff k (lieSeriesTransform χ N f) =
      PowerSeries.coeff k (lieSeriesTransform χ k f) := by
  induction N with
  | zero =>
    have hk : k = 0 := Nat.le_zero.mp h
    subst hk; rfl
  | succ N ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rfl
    · rw [lieSeriesTransform_succ, coeff_expLieStep_lt hlt, ih (Nat.lt_succ_iff.mp hlt)]

/-- Remainder function `Γ_k(W, χ₁, ..., χ_{k-1})` in the Lie coordinate-inversion recursion. -/
def lieGamma (χ : ℕ → TrigPhasePoly) (W : TrigPhasePoly) (k : ℕ) : TrigPhasePoly :=
  PowerSeries.coeff k (lieSeriesTransform χ (k - 1) (PowerSeries.C W))

/-- Definitional unfolding of `lieGamma`. -/
theorem lieGamma_def (χ : ℕ → TrigPhasePoly) (W : TrigPhasePoly) (k : ℕ) :
    lieGamma χ W k = PowerSeries.coeff k (lieSeriesTransform χ (k - 1) (PowerSeries.C W)) := by rfl

/-- `lieGamma χ W k` depends only on `χ 1, ..., χ (k - 1)`. -/
theorem lieGamma_congr {χ₁ χ₂ : ℕ → TrigPhasePoly} {W : TrigPhasePoly} {k : ℕ}
    (h : ∀ j < k, χ₁ j = χ₂ j) :
    lieGamma χ₁ W k = lieGamma χ₂ W k := by
  have heq : ∀ m ≤ k - 1, lieSeriesTransform χ₁ m (PowerSeries.C W) =
      lieSeriesTransform χ₂ m (PowerSeries.C W) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [lieSeriesTransform_succ, lieSeriesTransform_succ, ih (Nat.le_of_succ_le hm)]
      have hlt : m + 1 < k := by omega
      rw [h (m + 1) hlt]
  simp only [lieGamma_def, heq (k - 1) le_rfl]

/-- Zero-th order coordinate-inversion term `w₀ = W`. -/
@[simp]
theorem solss_coeff_zero (χ : ℕ → TrigPhasePoly) (N : ℕ) (W : TrigPhasePoly) :
    PowerSeries.coeff 0 (lieSeriesTransform χ N (PowerSeries.C W)) = W := by
  rw [coeff_lieSeriesTransform_stabilize χ (Nat.zero_le N)]; simp

/-- First-order coordinate-inversion term `w₁ = {W, χ₁}`. -/
theorem solss_coeff_one (χ : ℕ → TrigPhasePoly) {N : ℕ} (hN : 1 ≤ N) (W : TrigPhasePoly) :
    PowerSeries.coeff 1 (lieSeriesTransform χ N (PowerSeries.C W)) =
      trigPoisson W (χ 1) := by
  rw [coeff_lieSeriesTransform_stabilize χ hN, lieSeriesTransform_succ,
    coeff_expLieStep_self le_rfl, lieSeriesTransform_zero]
  simp

/-- Second-order coordinate-inversion term `w₂ = {W, χ₂} + (1/2) {{W, χ₁}, χ₁}`. -/
theorem solss_coeff_two (χ : ℕ → TrigPhasePoly) {N : ℕ} (hN : 2 ≤ N) (W : TrigPhasePoly) :
    PowerSeries.coeff 2 (lieSeriesTransform χ N (PowerSeries.C W)) =
      trigPoisson W (χ 2) + (1 / 2 : ℂ) • trigPoisson (trigPoisson W (χ 1)) (χ 1) := by
  rw [coeff_lieSeriesTransform_stabilize χ hN, lieSeriesTransform_succ,
    coeff_expLieStep_self (by decide), solss_coeff_zero]
  have h1 : PowerSeries.coeff 2 (lieSeriesTransform χ 1 (PowerSeries.C W)) =
      (1 / 2 : ℂ) • trigPoisson (trigPoisson W (χ 1)) (χ 1) := by
    rw [lieSeriesTransform_succ, coeff_expLieStep (by decide), lieSeriesTransform_zero]
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [h1, add_comm]

/-- General order-`k` coordinate-inversion recursion `w_k = {W, χ_k} + Γ_k(W, χ₁, ..., χ_{k-1})`. -/
theorem solss_coeff_succ (χ : ℕ → TrigPhasePoly) {k N : ℕ} (hk : 1 ≤ k) (hN : k ≤ N)
    (W : TrigPhasePoly) :
    PowerSeries.coeff k (lieSeriesTransform χ N (PowerSeries.C W)) =
      trigPoisson W (χ k) + lieGamma χ W k := by
  rw [coeff_lieSeriesTransform_stabilize χ hN]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  rw [lieSeriesTransform_succ, coeff_expLieStep_self hk, solss_coeff_zero,
    lieGamma_def, Nat.succ_sub_one, add_comm]

/-- First-order remainder `lieGamma χ W 1 = 0`. -/
theorem lieGamma_one (χ : ℕ → TrigPhasePoly) (W : TrigPhasePoly) :
    lieGamma χ W 1 = 0 := by
  simp [lieGamma_def]

/-- Explicit second-order remainder `lieGamma χ W 2 = (1/2) {{W, χ₁}, χ₁}`. -/
theorem lieGamma_two (χ : ℕ → TrigPhasePoly) (W : TrigPhasePoly) :
    lieGamma χ W 2 = (1 / 2 : ℂ) • trigPoisson (trigPoisson W (χ 1)) (χ 1) := by
  rw [lieGamma_def, show (2 - 1 : ℕ) = 1 from rfl, lieSeriesTransform_succ,
    coeff_expLieStep (by decide), lieSeriesTransform_zero]
  simp [Finset.sum_range_succ, Nat.factorial]

/-- Extended-phase-space shift produced by `{F, χ_k} = -∂_f χ_k` under `exp(ε^k L_{χ_k}^{ext})`. -/
def extShift (k : ℕ) (χk : TrigPhasePoly) : PowerSeries TrigPhasePoly :=
  if k = 0 then 0
  else PowerSeries.mk fun n ↦
    if k ∣ n ∧ n ≠ 0 then
      ((Nat.factorial (n / k) : ℂ)⁻¹) • iterLieAd χk (n / k - 1) (-pderivAnglePoly χk)
    else 0

/-- Definitional unfolding of `extShift`. -/
theorem extShift_def (k : ℕ) (χk : TrigPhasePoly) :
    extShift k χk =
      if k = 0 then 0
      else PowerSeries.mk fun n ↦
        if k ∣ n ∧ n ≠ 0 then
          ((Nat.factorial (n / k) : ℂ)⁻¹) • iterLieAd χk (n / k - 1) (-pderivAnglePoly χk)
        else 0 := by rfl

/-- Extended-phase-space Lie transform step acting on `F + H`:
returns the new `F`-free Hamiltonian series `expLieStep k χk H + extShift k χk`. -/
def extExpLieStep (k : ℕ) (χk : TrigPhasePoly) (H : PowerSeries TrigPhasePoly) :
    PowerSeries TrigPhasePoly :=
  expLieStep k χk H + extShift k χk

/-- Definitional unfolding of `extExpLieStep`. -/
theorem extExpLieStep_def (k : ℕ) (χk : TrigPhasePoly) (H : PowerSeries TrigPhasePoly) :
    extExpLieStep k χk H = expLieStep k χk H + extShift k χk := by rfl

/-- `extExpLieStep k χk` fixes coefficients of order `< k`. -/
theorem coeff_extExpLieStep_lt {k m : ℕ} (hm : m < k) (χk : TrigPhasePoly)
    (H : PowerSeries TrigPhasePoly) :
    PowerSeries.coeff m (extExpLieStep k χk H) = PowerSeries.coeff m H := by
  rw [extExpLieStep_def, map_add, coeff_expLieStep_lt hm, extShift_def]
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ↓reduceIte, PowerSeries.coeff_mk]
  have hnot : ¬ (k ∣ m ∧ m ≠ 0) := fun ⟨hdvd, hm0⟩ ↦
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd).not_gt hm
  simp [hnot]

/-- Order-`k` coefficient update under `extExpLieStep k χk` (`1 ≤ k`):
`coeff k H + {coeff 0 H, χk} - ∂_f χk`. -/
theorem coeff_extExpLieStep_self {k : ℕ} (hk : 1 ≤ k) (χk : TrigPhasePoly)
    (H : PowerSeries TrigPhasePoly) :
    PowerSeries.coeff k (extExpLieStep k χk H) =
      PowerSeries.coeff k H + trigPoisson (PowerSeries.coeff 0 H) χk - pderivAnglePoly χk := by
  have hk0 : k ≠ 0 := by omega
  rw [extExpLieStep_def, map_add, coeff_expLieStep_self hk, extShift_def]
  simp only [hk0, ↓reduceIte, PowerSeries.coeff_mk, dvd_refl, ne_eq, not_false_eq_true, and_self,
    Nat.div_self hk, Nat.sub_self, iterLieAd_zero, LinearMap.id_apply, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul]
  abel

/-- When `coeff 0 H = H0Res lamx omegaz`, `extExpLieStep k χk` subtracts
`homologicalOp lamx omegaz χk` at order `k`. -/
theorem coeff_extExpLieStep_H0Res {lamx omegaz : ℝ} {k : ℕ} (hk : 1 ≤ k) (χk : TrigPhasePoly)
    {H : PowerSeries TrigPhasePoly} (h0 : PowerSeries.coeff 0 H = H0Res lamx omegaz) :
    PowerSeries.coeff k (extExpLieStep k χk H) =
      PowerSeries.coeff k H - homologicalOp lamx omegaz χk := by
  rw [coeff_extExpLieStep_self hk, h0, homologicalOp_def, trigPoisson_skew (H0Res lamx omegaz) χk]
  abel

/-- Preservation of the `+ 2` total-degree grading under `extExpLieStep k χk` (`1 ≤ k`). -/
theorem totalDegree_extExpLieStep_le {k : ℕ} (hk : 1 ≤ k) {χk : TrigPhasePoly}
    (hχ : χk.totalDegree ≤ k + 2) {H : PowerSeries TrigPhasePoly}
    (hH : ∀ j, (PowerSeries.coeff j H).totalDegree ≤ j + 2) (n : ℕ) :
    (PowerSeries.coeff n (extExpLieStep k χk H)).totalDegree ≤ n + 2 := by
  rw [extExpLieStep_def, map_add]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [coeff_expLieStep hk]
    refine totalDegree_finsetSum_le fun r hr ↦ (totalDegree_smul_le _ _).trans ?_
    have hrk : r * k ≤ n :=
      (Nat.le_div_iff_mul_le hk).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    refine (totalDegree_iterLieAd_le hχ r _).trans ?_
    have hcoeff := hH (n - r * k)
    omega
  · rw [extShift_def]
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte, PowerSeries.coeff_mk]
    split_ifs with hdiv
    · refine (totalDegree_smul_le _ _).trans ?_
      refine (totalDegree_iterLieAd_le hχ (n / k - 1) (-pderivAnglePoly χk)).trans ?_
      have hneg : (-pderivAnglePoly χk).totalDegree ≤ χk.totalDegree :=
        (totalDegree_trigPhasePoly_neg_le _).trans (totalDegree_pderivAnglePoly_le χk)
      have hpos : 1 ≤ n / k := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hdiv.2) hdiv.1) hk
      have hmul : n / k * k = n := Nat.div_mul_cancel hdiv.1
      have hsub : (n / k - 1) * k + k = n := by
        calc
          (n / k - 1) * k + k = (n / k - 1 + 1) * k := by ring
          _ = n / k * k := by rw [Nat.sub_add_cancel hpos]
          _ = n := hmul
      omega
    · simp

end

end Papers.arxiv_2510_21937
