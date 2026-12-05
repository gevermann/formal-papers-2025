module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Auffarth, Jorge Duque Franco, "On
   the Picard number and the extension degree of period matrices of complex tori",
   arXiv:2503.21642, https://arxiv.org/abs/2503.21642, DOI:
   https://doi.org/10.1016/j.jpaa.2025.108097. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Basic
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Isogeny
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.NeronSeveri
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.PeriodMatrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2503_21642.PeriodExtension
public import Papers.arxiv_2503_21642.PicardRankMatrix

import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.CMSplitting
import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.PoincareReducibility
import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.SimplePicardBounds
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Extension Degree Bounds, Picard-Maximality Characterization, and Dimension-One Errata

This module formalizes Section 3 (first half) of Auffarth–Duque Franco (`arXiv:2503.21642`) under
standard Lean axioms: polarizability of `ρ`-maximal complex tori, the rearranged degree-Picard
inequality, Beauville's characterization of `ρ`-maximality for `g ≥ 2`, the extension-degree
Picard bounds for `d ∈ {2, 3, 4}`, the `ρ < g → d ≥ 5` consequence, the five-way characterization
of `ρ`-maximality, explicit `g = 1` counterexamples for the unguarded dimension statements, and
`g = 2` non-vacuity witnesses.

## Main declarations

- Remark 3.1: `isPolarizable_of_isRhoMaximal`.
- Rearranged degree bound: `periodDegree_rat_ge_of_hasPeriodMatrix`, `periodDegree_ereal_ge`.
- Beauville's Proposition 3 (`2 ≤ X.dim`): `isRhoMaximal_iff_exists_cm_areIsogenous_pow`,
  `isRhoMaximal_iff_finrank_end_eq`.
- Theorem 1.2 (`2 ≤ g`): `periodDegree_eq_two_iff_isRhoMaximal`,
  `isPolarizable_of_periodDegree_eq_two`, `picardNumber_bounds_of_periodDegree_eq_three`,
  `picardNumber_div_bounds_of_periodDegree_eq_three`,
  `picardNumber_bounds_of_periodDegree_eq_four`, `theorem_NS1002`.
- Remark 3.2: `five_le_periodDegree_of_picardNumber_lt_dim`,
  `five_le_periodDegree_of_picardNumber_eq_zero`.
- Theorem 3.1: `finrank_end_le_two_mul_dim_sq`, `theorem_max_tfae`, `theorem_max_ii_to_v_tfae`.
- Dimension-one errata & `g = 2` witnesses: `cubicNonRealPeriod`, `quarticImagPeriod`,
  `periodDegree_ofUpperHalfPlane_cubicNonRealPeriod`,
  `periodDegree_ofUpperHalfPlane_quarticImagPeriod`, `thm_NS1002_erratum_dim_one_cubic`,
  `thm_NS1002_erratum_dim_one_quartic`, `theorem_max_erratum_dim_one`,
  `witness_dim_two_degree_two`, `witness_dim_two_degree_three`, `witness_dim_two_degree_four`.

## Source correspondence

- `arXiv:2503.21642`, `intro.tex` (lines 47–57) and `s3.tex`:
  - `s3.tex:4-9`: `isPolarizable_of_isRhoMaximal`.
  - `s3.tex:16-19`: `periodDegree_rat_ge_of_hasPeriodMatrix`,
    `periodDegree_ereal_ge`.
  - `intro.tex:47-57`, `s3.tex:14-28`: `theorem_NS1002` and its itemwise
    corollaries (for `2 ≤ g`), plus `g = 1` counterexamples `thm_NS1002_erratum_dim_one_cubic` and
    `thm_NS1002_erratum_dim_one_quartic`.
  - `s3.tex:30-37` (Remark 3.2): `five_le_periodDegree_of_picardNumber_lt_dim`,
    `five_le_periodDegree_of_picardNumber_eq_zero`.
  - `s3.tex:41-55`: `finrank_end_le_two_mul_dim_sq`, `theorem_max_tfae`
    (for `2 ≤ X.dim`), `theorem_max_ii_to_v_tfae` (for `1 ≤ X.dim`), and `g = 1` counterexample
    `theorem_max_erratum_dim_one`.
-/

public section
noncomputable section

universe u

namespace Papers.arxiv_2503_21642

open PaperLib.AlgebraicGeometry PaperLib.AlgebraicGeometry.ComplexTorus
open scoped IntermediateField

/-! ### 1. Polarizability of `ρ`-maximal complex tori (`\label{rem:Kodaira}`, `s3.tex:4-9`) -/

/-- Every `ρ`-maximal complex torus is polarizable (an abelian variety). -/
theorem isPolarizable_of_isRhoMaximal {X : ComplexTorus.{u}} (hX : X.IsRhoMaximal) :
    X.IsPolarizable :=
  hX.isPolarizable

/-! ### 2. Rearranged degree-Picard inequality (`\label{eq:ineq0306}`, `s3.tex:16-19`) -/

/-- For a complex torus `X` of dimension `g ≥ 2` with period matrix `τ` and finite period degree
`d`, `2 ≤ 2 * (1 + (g^2 - ρ(X)) / (g * (g - 1))) ≤ d` over `ℚ`. -/
theorem periodDegree_rat_ge_of_hasPeriodMatrix {X : ComplexTorus.{u}} {g d : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hg : 2 ≤ g) (hτ : X.HasPeriodMatrix g τ)
    (hd : periodDegree X = (d : ℕ∞)) :
    2 ≤ 2 * (1 + ((g : ℚ) ^ 2 - (X.picardNumber : ℚ)) / ((g : ℚ) * ((g : ℚ) - 1))) ∧
      2 * (1 + ((g : ℚ) ^ 2 - (X.picardNumber : ℚ)) / ((g : ℚ) * ((g : ℚ) - 1))) ≤ (d : ℚ) := by
  have hden : (0 : ℚ) < (g : ℚ) * ((g : ℚ) - 1) := by
    have hgq : (2 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
    nlinarith
  have hρ_le : (X.picardNumber : ℚ) ≤ (g : ℚ) ^ 2 := by
    have hle : X.picardNumber ≤ g ^ 2 := hτ.dim_eq ▸ X.picardNumber_le
    exact_mod_cast hle
  have hge := picardNumber_rat_ge_of_periodDegree_eq_nat hτ hd
  have hmain : (g : ℚ) ^ 2 - (g : ℚ) * ((g : ℚ) - 1) * ((d : ℚ) / 2 - 1) ≤ (X.picardNumber : ℚ) :=
    hge.1.trans hge.2
  have hdiv_nonneg :
      0 ≤ ((g : ℚ) ^ 2 - (X.picardNumber : ℚ)) / ((g : ℚ) * ((g : ℚ) - 1)) :=
    div_nonneg (sub_nonneg.mpr hρ_le) hden.le
  have hdiv_le :
      ((g : ℚ) ^ 2 - (X.picardNumber : ℚ)) / ((g : ℚ) * ((g : ℚ) - 1)) ≤ (d : ℚ) / 2 - 1 := by
    rw [div_le_iff₀ hden]
    linarith
  constructor <;> linarith

/-- Unconditional `EReal` form of `2 ≤ 2 * (1 + (g^2 - ρ(X)) / (g * (g - 1))) ≤ d_X` for any
complex torus `X` of dimension `g ≥ 2`, including `periodDegree X = ⊤`. -/
theorem periodDegree_ereal_ge {X : ComplexTorus.{u}} {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hg : 2 ≤ g) (hτ : X.HasPeriodMatrix g τ) :
    (2 : EReal) ≤
      ((2 * (1 + ((g : ℝ) ^ 2 - (X.picardNumber : ℝ)) / ((g : ℝ) * ((g : ℝ) - 1))) : ℝ) : EReal) ∧
    ((2 * (1 + ((g : ℝ) ^ 2 - (X.picardNumber : ℝ)) / ((g : ℝ) * ((g : ℝ) - 1))) : ℝ) : EReal) ≤
      ENNReal.toEReal (ENat.toENNReal (periodDegree X)) := by
  have hdenR : (0 : ℝ) < (g : ℝ) * ((g : ℝ) - 1) := by
    have hgr : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    nlinarith
  have hρ_leR : (X.picardNumber : ℝ) ≤ (g : ℝ) ^ 2 := by
    have hle : X.picardNumber ≤ g ^ 2 := hτ.dim_eq ▸ X.picardNumber_le
    exact_mod_cast hle
  have hloR : (2 : ℝ) ≤
      2 * (1 + ((g : ℝ) ^ 2 - (X.picardNumber : ℝ)) / ((g : ℝ) * ((g : ℝ) - 1))) := by
    have hnn : 0 ≤ ((g : ℝ) ^ 2 - (X.picardNumber : ℝ)) / ((g : ℝ) * ((g : ℝ) - 1)) :=
      div_nonneg (sub_nonneg.mpr hρ_leR) hdenR.le
    linarith
  refine ⟨?_, ?_⟩
  · change ((2 : ℝ) : EReal) ≤ _
    exact EReal.coe_le_coe_iff.mpr hloR
  · by_cases htop : periodDegree X = ⊤
    · rw [htop, ENat.toENNReal_top, EReal.coe_ennreal_top]
      exact le_top
    · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp htop
      have hrat := (periodDegree_rat_ge_of_hasPeriodMatrix hg hτ hd.symm).2
      have hhiR :
          2 * (1 + ((g : ℝ) ^ 2 - (X.picardNumber : ℝ)) / ((g : ℝ) * ((g : ℝ) - 1))) ≤
            (d : ℝ) := by
        simpa using (Rat.cast_le (K := ℝ)).mpr hrat
      rw [← hd, ENat.toENNReal_coe, ENNReal.toEReal_natCast]
      change _ ≤ ((d : ℝ) : EReal)
      exact EReal.coe_le_coe_iff.mpr hhiR

/-! ### 3. Beauville's Proposition 3 for `2 ≤ X.dim` -/

private lemma sum_sq_lt_sq_sum_of_two_le_card {r : ℕ} {f : Fin r → ℕ}
    (hr : 2 ≤ r) (hf : ∀ i : Fin r, 1 ≤ f i) :
    (∑ i : Fin r, f i ^ 2) < (∑ i : Fin r, f i) ^ 2 := by
  have hsum_le : ∀ s : Finset (Fin r), (∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]; omega
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := by simp [Fin.ext_iff, i0, i1]
  have h0 : 1 ≤ f i0 := hf i0
  have h1 : 1 ≤ ∑ i ∈ Finset.univ.erase i0, f i :=
    (hf i1).trans (Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩))
  have htail := hsum_le (Finset.univ.erase i0)
  rw [← Finset.sum_erase_add Finset.univ (fun i ↦ f i ^ 2) (Finset.mem_univ i0),
    ← Finset.sum_erase_add Finset.univ f (Finset.mem_univ i0), add_sq]
  nlinarith

/-- **Beauville's characterization (isogeny form, `2 ≤ X.dim`)**: a complex torus `X` of dimension
`g ≥ 2` is `ρ`-maximal if and only if `X` is isogenous to `E ^ g` for some elliptic curve `E` with
complex multiplication. -/
theorem isRhoMaximal_iff_exists_cm_areIsogenous_pow {X : ComplexTorus.{u}} (hg : 2 ≤ X.dim) :
    X.IsRhoMaximal ↔
      ∃ E : ComplexTorus.{u},
        E.IsEllipticCurve ∧ E.HasComplexMultiplication ∧ X.AreIsogenous (E.pow X.dim) := by
  refine ⟨fun hX ↦ ?_, ?_⟩
  · have hXeq : X.picardNumber = X.dim ^ 2 := (X.isRhoMaximal_iff).mp hX
    obtain ⟨r, B, k, hBk, hpair, hiso⟩ := hX.isPolarizable.exists_simple_pow_decomposition
    have hdim_sum : X.dim = ∑ i : Fin r, (B i).dim * k i := by
      rw [hiso.dim_eq, dim_finPi]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dim_pow, mul_comm]
    have hterm_pos : ∀ i : Fin r, 1 ≤ (B i).dim * k i := fun i ↦ by
      have hBpos : 0 < (B i).dim := ((B i).isSimple_iff.mp (hBk i).2.1).1
      nlinarith [(hBk i).2.2]
    have hpic_sum : X.dim ^ 2 = ∑ i : Fin r, ((B i).pow (k i)).picardNumber := by
      rw [← hXeq, hiso.picardNumber_eq,
        picardNumber_finPi_pow_of_pairwise_not_areIsogenous k
          (fun i ↦ (hBk i).1) (fun i ↦ (hBk i).2.1) hpair]
    have hpic_le : ∑ i : Fin r, ((B i).pow (k i)).picardNumber ≤
        ∑ i : Fin r, ((B i).dim * k i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        have hle := ((B i).pow (k i)).picardNumber_le
        rwa [dim_pow, mul_comm] at hle
    have hr_ne_zero : r ≠ 0 := by
      rintro rfl
      simp at hdim_sum
      omega
    have hr_lt_two : r < 2 := by
      by_contra hge2
      have hlt := sum_sq_lt_sq_sum_of_two_le_card (Nat.le_of_not_lt hge2) hterm_pos
      rw [← hdim_sum] at hlt
      omega
    have hr : r = 1 := by omega
    subst hr
    have hiso0 : X.AreIsogenous ((B 0).pow (k 0)) := hiso.trans (finPiOneIso _).areIsogenous
    have hdim0 : X.dim = (B 0).dim * k 0 := by rw [hiso0.dim_eq, dim_pow, mul_comm]
    have hpic0 : ((B 0).pow (k 0)).picardNumber = ((B 0).dim * k 0) ^ 2 := by
      rw [← hiso0.picardNumber_eq, ← hdim0, hXeq]
    have hbound := IsSimple.two_mul_picardNumber_pow_le (hBk 0).2.1 (hBk 0).1 (k 0)
    rw [hpic0] at hbound
    have hBdim_pos : 1 ≤ (B 0).dim := ((B 0).isSimple_iff.mp (hBk 0).2.1).1
    have hk0_pos : 1 ≤ k 0 := (hBk 0).2.2
    have hcancel : 2 * ((B 0).dim * k 0) ≤ 2 * k 0 + 1 :=
      Nat.le_of_mul_le_mul_left (by nlinarith) (by positivity : 0 < (B 0).dim * k 0)
    have hBdim_eq_one : (B 0).dim = 1 := by nlinarith
    have hE : (B 0).IsEllipticCurve := ((B 0).isEllipticCurve_iff).mpr hBdim_eq_one
    have hk0_eq : k 0 = X.dim := by rw [hdim0, hBdim_eq_one, one_mul]
    have hCM : (B 0).HasComplexMultiplication := by
      by_contra hncm
      have hncm_eq := hE.two_mul_picardNumber_pow_of_not_hasComplexMultiplication hncm (k 0)
      rw [hpic0, hBdim_eq_one, one_mul] at hncm_eq
      nlinarith
    exact ⟨B 0, hE, hCM, hk0_eq ▸ hiso0⟩
  · rintro ⟨E, _, hCM, hiso⟩
    rw [isRhoMaximal_iff, hiso.picardNumber_eq, hCM.picardNumber_pow]

/-- **Beauville's characterization (endomorphism-rank form, `2 ≤ X.dim`)**: a complex torus `X` of
dimension `g ≥ 2` is `ρ`-maximal if and only if `Module.finrank ℤ X.End = 2 * X.dim ^ 2`. -/
theorem isRhoMaximal_iff_finrank_end_eq {X : ComplexTorus.{u}} (hg : 2 ≤ X.dim) :
    X.IsRhoMaximal ↔ Module.finrank ℤ X.End = 2 * X.dim ^ 2 := by
  rw [isRhoMaximal_iff_exists_cm_areIsogenous_pow hg,
    finrank_end_eq_two_mul_dim_sq_iff_areIsogenous_pow (by omega : 1 ≤ X.dim)]
  exact ⟨fun ⟨E, _, hCM, hiso⟩ ↦ ⟨E, hCM, hiso⟩,
    fun ⟨E, hCM, hiso⟩ ↦ ⟨E, ((E.hasComplexMultiplication_iff).mp hCM).1, hCM, hiso⟩⟩

/-! ### 4. Theorem 1.2 (`\label{thm:NS1002}`, `intro.tex:47-57`, `s3.tex:14-28`) for `2 ≤ g` -/

/-- For a complex torus `X` of dimension `g ≥ 2` with period matrix `τ`,
`periodDegree X = 2` if and only if `X` is `ρ`-maximal. -/
theorem periodDegree_eq_two_iff_isRhoMaximal {X : ComplexTorus.{u}} {g : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hg : 2 ≤ g) (hτ : X.HasPeriodMatrix g τ) :
    periodDegree X = 2 ↔ X.IsRhoMaximal := by
  have hgX : 2 ≤ X.dim := hτ.dim_eq ▸ hg
  refine ⟨fun hd ↦ ?_, fun hX ↦ ?_⟩
  · have hbound := (periodDegree_rat_ge_of_hasPeriodMatrix hg hτ
      (show periodDegree X = ((2 : ℕ) : ℕ∞) from hd)).2
    have hden : (0 : ℚ) < (g : ℚ) * ((g : ℚ) - 1) := by
      have hgq : (2 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
      nlinarith
    have hdiv_le : ((g : ℚ) ^ 2 - (X.picardNumber : ℚ)) / ((g : ℚ) * ((g : ℚ) - 1)) ≤ 0 := by
      linarith
    have hnum_le : (g : ℚ) ^ 2 - (X.picardNumber : ℚ) ≤ 0 :=
      (div_nonpos_iff.mp hdiv_le).elim (fun h ↦ absurd h.2 (not_le.mpr hden)) (fun h ↦ h.1)
    have hge : g ^ 2 ≤ X.picardNumber := by exact_mod_cast (sub_nonpos.mp hnum_le)
    rw [isRhoMaximal_iff, hτ.dim_eq]
    exact le_antisymm (hτ.dim_eq ▸ X.picardNumber_le) hge
  · obtain ⟨E, hE, hCM, hiso⟩ := (isRhoMaximal_iff_exists_cm_areIsogenous_pow hgX).mp hX
    rw [AreIsogenous.periodDegree_eq hiso, periodDegree_pow_pos E (by omega : 1 ≤ X.dim)]
    exact (IsEllipticCurve.hasComplexMultiplication_iff_periodDegree_eq_two hE).mp hCM

/-- Intrinsic form of `periodDegree X = 2 ↔ X.IsRhoMaximal` for any complex torus `X` of dimension
`2 ≤ X.dim`. -/
theorem periodDegree_eq_two_iff_isRhoMaximal_of_two_le_dim {X : ComplexTorus.{u}}
    (hg : 2 ≤ X.dim) : periodDegree X = 2 ↔ X.IsRhoMaximal :=
  periodDegree_eq_two_iff_isRhoMaximal hg X.exists_hasPeriodMatrix.choose_spec

/-- If `X` has dimension `g ≥ 2` with period matrix `τ` and `periodDegree X = 2`, then `X` is
polarizable (an abelian variety). -/
theorem isPolarizable_of_periodDegree_eq_two {X : ComplexTorus.{u}} {g : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hg : 2 ≤ g) (hτ : X.HasPeriodMatrix g τ)
    (hd : periodDegree X = 2) : X.IsPolarizable :=
  ((periodDegree_eq_two_iff_isRhoMaximal hg hτ).mp hd).isPolarizable

/-- If `X` has dimension `g ≥ 2` with period matrix `τ` and `periodDegree X = 3`, then
`g * (g + 1) ≤ 2 * X.picardNumber` and `X.picardNumber < g ^ 2`. -/
theorem picardNumber_bounds_of_periodDegree_eq_three {X : ComplexTorus.{u}} {g : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hg : 2 ≤ g) (hτ : X.HasPeriodMatrix g τ)
    (hd : periodDegree X = 3) :
    g * (g + 1) ≤ 2 * X.picardNumber ∧ X.picardNumber < g ^ 2 := by
  have hge := picardNumber_rat_ge_of_periodDegree_eq_nat hτ
    (show periodDegree X = ((3 : ℕ) : ℕ∞) from hd)
  have hrat : (g : ℚ) * ((g : ℚ) + 1) ≤ 2 * (X.picardNumber : ℚ) := by linarith [hge.1, hge.2]
  have hlo : g * (g + 1) ≤ 2 * X.picardNumber := by exact_mod_cast hrat
  have hle : X.picardNumber ≤ g ^ 2 := hτ.dim_eq ▸ X.picardNumber_le
  have hne : X.picardNumber ≠ g ^ 2 := by
    intro heq
    have hmax : X.IsRhoMaximal := by rw [isRhoMaximal_iff, hτ.dim_eq]; exact heq
    have hd2 : periodDegree X = 2 := (periodDegree_eq_two_iff_isRhoMaximal hg hτ).mpr hmax
    rw [hd] at hd2
    exact absurd hd2 (by decide)
  exact ⟨hlo, lt_of_le_of_ne hle hne⟩

/-- Exact integer-division form of the `d = 3` bound: `g * (g + 1) / 2 ≤ X.picardNumber < g ^ 2`. -/
theorem picardNumber_div_bounds_of_periodDegree_eq_three {X : ComplexTorus.{u}} {g : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hg : 2 ≤ g) (hτ : X.HasPeriodMatrix g τ)
    (hd : periodDegree X = 3) :
    g * (g + 1) / 2 ≤ X.picardNumber ∧ X.picardNumber < g ^ 2 := by
  obtain ⟨hlo, hhi⟩ := picardNumber_bounds_of_periodDegree_eq_three hg hτ hd
  exact ⟨by omega, hhi⟩

/-- If `X` has dimension `g ≥ 2` with period matrix `τ` and `periodDegree X = 4`, then
`g ≤ X.picardNumber` and `X.picardNumber < g ^ 2`. -/
theorem picardNumber_bounds_of_periodDegree_eq_four {X : ComplexTorus.{u}} {g : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hg : 2 ≤ g) (hτ : X.HasPeriodMatrix g τ)
    (hd : periodDegree X = 4) :
    g ≤ X.picardNumber ∧ X.picardNumber < g ^ 2 := by
  have hge := picardNumber_rat_ge_of_periodDegree_eq_nat hτ
    (show periodDegree X = ((4 : ℕ) : ℕ∞) from hd)
  have hrat : (g : ℚ) ≤ (X.picardNumber : ℚ) := by linarith [hge.1, hge.2]
  have hlo : g ≤ X.picardNumber := by exact_mod_cast hrat
  have hle : X.picardNumber ≤ g ^ 2 := hτ.dim_eq ▸ X.picardNumber_le
  have hne : X.picardNumber ≠ g ^ 2 := by
    intro heq
    have hmax : X.IsRhoMaximal := by rw [isRhoMaximal_iff, hτ.dim_eq]; exact heq
    have hd2 : periodDegree X = 2 := (periodDegree_eq_two_iff_isRhoMaximal hg hτ).mpr hmax
    rw [hd] at hd2
    exact absurd hd2 (by decide)
  exact ⟨hlo, lt_of_le_of_ne hle hne⟩

/-- Combined statement of the three Picard-number extension-degree bounds (`2 ≤ g`):
1. `periodMatrixDegree τ = 2 ↔ X.IsRhoMaximal` (and in particular `X.IsPolarizable`);
2. `periodMatrixDegree τ = 3 → g * (g + 1) / 2 ≤ X.picardNumber < g ^ 2`;
3. `periodMatrixDegree τ = 4 → g ≤ X.picardNumber < g ^ 2`. -/
theorem theorem_NS1002 {X : ComplexTorus.{u}} {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hg : 2 ≤ g) (hτ : X.HasPeriodMatrix g τ) :
    ((periodMatrixDegree τ = 2 ↔ X.IsRhoMaximal) ∧
      (periodMatrixDegree τ = 2 → X.IsPolarizable)) ∧
    (periodMatrixDegree τ = 3 → g * (g + 1) / 2 ≤ X.picardNumber ∧ X.picardNumber < g ^ 2) ∧
    (periodMatrixDegree τ = 4 → g ≤ X.picardNumber ∧ X.picardNumber < g ^ 2) := by
  rw [← HasPeriodMatrix.periodDegree_eq hτ]
  exact ⟨⟨periodDegree_eq_two_iff_isRhoMaximal hg hτ,
      isPolarizable_of_periodDegree_eq_two hg hτ⟩,
    picardNumber_div_bounds_of_periodDegree_eq_three hg hτ,
    picardNumber_bounds_of_periodDegree_eq_four hg hτ⟩

/-! ### 5. Lower bound `5 ≤ periodDegree X` for `ρ(X) < dim X` (Remark 3.2, `s3.tex:30-37`) -/

/-- If `X.picardNumber < X.dim`, then `5 ≤ periodDegree X` (unconditionally in `ℕ∞`). -/
theorem five_le_periodDegree_of_picardNumber_lt_dim {X : ComplexTorus.{u}}
    (hlt : X.picardNumber < X.dim) : (5 : ℕ∞) ≤ periodDegree X := by
  have hg2 : 2 ≤ X.dim := by
    by_contra hlt2
    have hle1 : X.dim ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · omega
    · have hρ1 : X.picardNumber = 1 :=
        ((X.isEllipticCurve_iff).mpr h1).picardNumber_eq_one
      omega
  by_cases htop : periodDegree X = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp htop
    have hτ := X.exists_hasPeriodMatrix.choose_spec
    have hge := picardNumber_rat_ge_of_periodDegree_eq_nat hτ hd.symm
    have hmain :
        (X.dim : ℚ) ^ 2 - (X.dim : ℚ) * ((X.dim : ℚ) - 1) * ((d : ℚ) / 2 - 1) ≤
          (X.picardNumber : ℚ) := hge.1.trans hge.2
    have hd5 : 5 ≤ d := by
      by_contra hlt5
      have hd4 : (d : ℚ) ≤ 4 := by exact_mod_cast (show d ≤ 4 by omega)
      have hgq : (2 : ℚ) ≤ (X.dim : ℚ) := by exact_mod_cast hg2
      have hltq : (X.picardNumber : ℚ) < (X.dim : ℚ) := by exact_mod_cast hlt
      have hpos : (0 : ℚ) < (X.dim : ℚ) * ((X.dim : ℚ) - 1) := by nlinarith
      nlinarith
    rw [← hd]
    exact_mod_cast hd5

/-- If `1 ≤ X.dim` and `X.picardNumber = 0`, then `5 ≤ periodDegree X`. -/
theorem five_le_periodDegree_of_picardNumber_eq_zero {X : ComplexTorus.{u}} (hg : 1 ≤ X.dim)
    (hρ : X.picardNumber = 0) : (5 : ℕ∞) ≤ periodDegree X :=
  five_le_periodDegree_of_picardNumber_lt_dim (by omega)

/-! ### 6. Characterization of `ρ`-maximal complex tori (`\label{theorem:max}`, `s3.tex:41-55`) -/

/-- Shimizu's upper bound: for every complex torus `X`, `Module.finrank ℤ X.End ≤ 2 * X.dim ^ 2`. -/
theorem finrank_end_le_two_mul_dim_sq (X : ComplexTorus.{u}) :
    Module.finrank ℤ X.End ≤ 2 * X.dim ^ 2 :=
  X.finrank_end_le

/-- Four-way equivalence of conditions (ii)–(v) of the maximality characterization for every
positive-dimensional complex torus (`1 ≤ X.dim`). -/
theorem theorem_max_ii_to_v_tfae {X : ComplexTorus.{u}} (hg : 1 ≤ X.dim) :
    List.TFAE
      [Module.finrank ℤ X.End = 2 * X.dim ^ 2,
       ∃ E : ComplexTorus.{u},
         E.IsEllipticCurve ∧ E.HasComplexMultiplication ∧ X.AreIsogenous (E.pow X.dim),
       ∃ E : Fin X.dim → ComplexTorus.{u},
         (∀ i, (E i).IsEllipticCurve ∧ (E i).HasComplexMultiplication) ∧
         (∀ i j, (E i).AreIsogenous (E j)) ∧
         Nonempty (X.Iso (ComplexTorus.finPi E)),
       periodDegree X = 2] := by
  tfae_have 1 ↔ 2 := by
    rw [finrank_end_eq_two_mul_dim_sq_iff_areIsogenous_pow hg]
    exact ⟨fun ⟨E, hCM, hiso⟩ ↦ ⟨E, ((E.hasComplexMultiplication_iff).mp hCM).1, hCM, hiso⟩,
      fun ⟨E, _, hCM, hiso⟩ ↦ ⟨E, hCM, hiso⟩⟩
  tfae_have 1 ↔ 3 := by
    rw [finrank_end_eq_two_mul_dim_sq_iff_iso_finPi hg]
    exact ⟨fun ⟨E, hCM, hiso, e⟩ ↦
        ⟨E, fun i ↦ ⟨((E i).hasComplexMultiplication_iff.mp (hCM i)).1, hCM i⟩, hiso, e⟩,
      fun ⟨E, hCM, hiso, e⟩ ↦ ⟨E, fun i ↦ (hCM i).2, hiso, e⟩⟩
  tfae_have 2 → 4
  | ⟨E, hE, hCM, hiso⟩ => by
    rw [AreIsogenous.periodDegree_eq hiso, periodDegree_pow_pos E hg]
    exact (IsEllipticCurve.hasComplexMultiplication_iff_periodDegree_eq_two hE).mp hCM
  tfae_have 4 → 1 := fun hd ↦ by
    rcases eq_or_lt_of_le hg with h1 | hg2
    · have hE : X.IsEllipticCurve := (X.isEllipticCurve_iff).mpr h1.symm
      have hCM : X.HasComplexMultiplication :=
        (IsEllipticCurve.hasComplexMultiplication_iff_periodDegree_eq_two hE).mpr hd
      rw [((X.hasComplexMultiplication_iff).mp hCM).2, ← h1]
      norm_num
    · exact (isRhoMaximal_iff_finrank_end_eq hg2).mp
        ((periodDegree_eq_two_iff_isRhoMaximal_of_two_le_dim hg2).mp hd)
  tfae_finish

/-- Five-way characterization of `ρ`-maximal complex tori of dimension `2 ≤ X.dim`:
(i) `X` is `ρ`-maximal;
(ii) `Module.finrank ℤ X.End = 2 * X.dim ^ 2`;
(iii) `X` is isogenous to `E ^ g` for a CM elliptic curve `E`;
(iv) `X` is isomorphic to a product of `g` pairwise isogenous CM elliptic curves;
(v) `periodDegree X = 2`. -/
theorem theorem_max_tfae {X : ComplexTorus.{u}} (hg : 2 ≤ X.dim) :
    List.TFAE
      [X.IsRhoMaximal,
       Module.finrank ℤ X.End = 2 * X.dim ^ 2,
       ∃ E : ComplexTorus.{u},
         E.IsEllipticCurve ∧ E.HasComplexMultiplication ∧ X.AreIsogenous (E.pow X.dim),
       ∃ E : Fin X.dim → ComplexTorus.{u},
         (∀ i, (E i).IsEllipticCurve ∧ (E i).HasComplexMultiplication) ∧
         (∀ i j, (E i).AreIsogenous (E j)) ∧
         Nonempty (X.Iso (ComplexTorus.finPi E)),
       periodDegree X = 2] := by
  have htail := theorem_max_ii_to_v_tfae (X := X) (by omega)
  tfae_have 1 ↔ 2 := isRhoMaximal_iff_finrank_end_eq hg
  tfae_have 2 ↔ 3 := htail.out 1 2
  tfae_have 3 ↔ 4 := htail.out 2 3
  tfae_have 4 ↔ 5 := htail.out 3 4
  tfae_finish

/-! ### 7. Explicit `g = 1` counterexamples and `g = 2` non-vacuity witnesses -/

/-- A non-real cube root of `2`, `2^(1/3) * (-1/2 + i √3 / 2) ∈ ℂ`, in the upper half-plane. -/
def cubicNonRealPeriod : ℂ :=
  ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * (-(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I)

theorem cubicNonRealPeriod_def :
    cubicNonRealPeriod =
      ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * (-(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I) := by
  rfl

/-- The imaginary part of `cubicNonRealPeriod` is nonzero. -/
theorem cubicNonRealPeriod_im_ne_zero : cubicNonRealPeriod.im ≠ 0 := by
  rw [cubicNonRealPeriod_def]
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hpos2 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have him : (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) *
      (-(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I)).im =
      (2 : ℝ) ^ (1 / 3 : ℝ) * (Real.sqrt 3 / 2) := by
    simp [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [him]
  exact mul_ne_zero hpos1.ne' hpos2.ne'

/-- `cubicNonRealPeriod ^ 3 = 2`. -/
theorem cubicNonRealPeriod_pow_three : cubicNonRealPeriod ^ 3 = 2 := by
  rw [cubicNonRealPeriod_def, mul_pow]
  have h2 : (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) ^ 3 = 2 := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hω : (-(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I) ^ 3 = 1 := by
    have hs : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    calc
      (-(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I) ^ 3
          = -(1 / 8 : ℂ) + (3 / 4 : ℂ) * ((Real.sqrt 3 : ℂ) / 2) * Complex.I
            - (3 / 2 : ℂ) * ((Real.sqrt 3 : ℂ) ^ 2 / 4) * Complex.I ^ 2
            + ((Real.sqrt 3 : ℂ) ^ 2 * (Real.sqrt 3 : ℂ) / 8) * Complex.I ^ 3 := by
            push_cast; ring
      _ = 1 := by rw [hs, hI2, hI3]; ring
  rw [h2, hω, mul_one]

/-- The purely imaginary fourth root of `2`, `2^(1/4) * i ∈ ℂ`. -/
def quarticImagPeriod : ℂ :=
  ((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) * Complex.I

theorem quarticImagPeriod_def :
    quarticImagPeriod = ((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) * Complex.I := by
  rfl

/-- The imaginary part of `quarticImagPeriod` is nonzero. -/
theorem quarticImagPeriod_im_ne_zero : quarticImagPeriod.im ≠ 0 := by
  rw [quarticImagPeriod_def]
  simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]

/-- `quarticImagPeriod ^ 4 = 2`. -/
theorem quarticImagPeriod_pow_four : quarticImagPeriod ^ 4 = 2 := by
  rw [quarticImagPeriod_def, mul_pow]
  have h2 : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ^ 4 = 2 := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hI4 : Complex.I ^ 4 = 1 := by simp
  rw [h2, hI4, mul_one]

private lemma irreducible_X_pow_sub_two_rat {n : ℕ} (hn : 1 ≤ n) :
    Irreducible ((Polynomial.X : Polynomial ℚ) ^ n - Polynomial.C 2) := by
  let fZ : Polynomial ℤ := Polynomial.X ^ n - Polynomial.C 2
  have hfZ_monic : fZ.Monic := Polynomial.monic_X_pow_sub_C (2 : ℤ) (by omega)
  have hfZ_deg : fZ.degree = (n : WithBot ℕ) :=
    Polynomial.degree_X_pow_sub_C (by omega : 0 < n) (2 : ℤ)
  have hfZ_irr : Irreducible fZ := by
    apply Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)})
    · exact (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr Int.prime_two
    · rw [hfZ_monic.leadingCoeff, Ideal.mem_span_singleton]
      norm_num
    · intro k hk
      rw [hfZ_deg] at hk
      have hkn : k < n := WithBot.coe_lt_coe.mp hk
      rw [Ideal.mem_span_singleton]
      simp only [fZ, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hkn.ne), zero_sub]
      by_cases hk0 : k = 0 <;> simp [hk0]
    · rw [hfZ_deg]
      exact_mod_cast (show 0 < n by omega)
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      have h0n : 0 ≠ n := by omega
      simp [fZ, Polynomial.coeff_X_pow, h0n]
    · exact hfZ_monic.isPrimitive
  have hmap : fZ.map (Int.castRingHom ℚ) = (Polynomial.X : Polynomial ℚ) ^ n - Polynomial.C 2 := by
    simp only [fZ, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    norm_num
  rw [← hmap]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfZ_monic.isPrimitive).mp
    hfZ_irr

private lemma periodDegree_ofUpperHalfPlane_of_pow_eq_two {τ : ℂ} (hτ : τ.im ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (hpow : τ ^ n = 2) :
    periodDegree (ofUpperHalfPlane τ hτ) = (n : ℕ∞) := by
  let p : Polynomial ℚ := Polynomial.X ^ n - Polynomial.C 2
  have hp_monic : p.Monic := Polynomial.monic_X_pow_sub_C (2 : ℚ) (by omega)
  have hp_irr : Irreducible p := irreducible_X_pow_sub_two_rat hn
  have hp_eval : Polynomial.aeval τ p = 0 := by
    simp [p, hpow]
  have hmin : minpoly ℚ τ = p := (minpoly.eq_of_irreducible_of_monic hp_irr hp_eval hp_monic).symm
  have hint : IsIntegral ℚ τ := ⟨p, hp_monic, hp_eval⟩
  have hfr : Module.finrank ℚ ℚ⟮τ⟯ = n := by
    rw [IntermediateField.adjoin.finrank hint, hmin,
      Polynomial.natDegree_X_pow_sub_C]
  have hfd : FiniteDimensional ℚ ℚ⟮τ⟯ := IntermediateField.adjoin.finiteDimensional hint
  rw [periodDegree_eq_natCast_iff, periodField_ofUpperHalfPlane]
  exact ⟨hn, hfd, hfr⟩

/-- The elliptic curve associated to `cubicNonRealPeriod` has period extension degree `3`. -/
theorem periodDegree_ofUpperHalfPlane_cubicNonRealPeriod :
    periodDegree (ofUpperHalfPlane cubicNonRealPeriod cubicNonRealPeriod_im_ne_zero) = 3 :=
  periodDegree_ofUpperHalfPlane_of_pow_eq_two cubicNonRealPeriod_im_ne_zero (by decide)
    cubicNonRealPeriod_pow_three

/-- The elliptic curve associated to `quarticImagPeriod` has period extension degree `4`. -/
theorem periodDegree_ofUpperHalfPlane_quarticImagPeriod :
    periodDegree (ofUpperHalfPlane quarticImagPeriod quarticImagPeriod_im_ne_zero) = 4 :=
  periodDegree_ofUpperHalfPlane_of_pow_eq_two quarticImagPeriod_im_ne_zero (by decide)
    quarticImagPeriod_pow_four

/-- Dimension-one counterexample (`d = 3`) showing that `2 ≤ g` is necessary in Items 1 and 2 of
the extension-degree Picard bounds and in the `(i) ↔ (v)` equivalence of the maximality
characterization: an elliptic curve can be `ρ`-maximal with `periodDegree X = 3` and
`X.picardNumber = 1 = 1 ^ 2`. -/
theorem thm_NS1002_erratum_dim_one_cubic :
    ∃ X : ComplexTorus.{0}, ∃ τ : Matrix (Fin 1) (Fin 1) ℂ,
      X.HasPeriodMatrix 1 τ ∧ X.IsRhoMaximal ∧ periodDegree X = 3 ∧
        ¬ (X.picardNumber < 1 ^ 2) := by
  refine ⟨ofUpperHalfPlane cubicNonRealPeriod cubicNonRealPeriod_im_ne_zero,
    Matrix.of fun _ _ ↦ cubicNonRealPeriod,
    hasPeriodMatrix_ofUpperHalfPlane cubicNonRealPeriod cubicNonRealPeriod_im_ne_zero,
    (isEllipticCurve_ofUpperHalfPlane _ _).isRhoMaximal,
    periodDegree_ofUpperHalfPlane_cubicNonRealPeriod, ?_⟩
  rw [(isEllipticCurve_ofUpperHalfPlane _ _).picardNumber_eq_one]
  norm_num

/-- Dimension-one counterexample (`d = 4`) showing that `2 ≤ g` is necessary in Item 3 of the
extension-degree Picard bounds: an elliptic curve can be `ρ`-maximal with `periodDegree X = 4`
and `X.picardNumber = 1 = 1 ^ 2`. -/
theorem thm_NS1002_erratum_dim_one_quartic :
    ∃ X : ComplexTorus.{0}, ∃ τ : Matrix (Fin 1) (Fin 1) ℂ,
      X.HasPeriodMatrix 1 τ ∧ X.IsRhoMaximal ∧ periodDegree X = 4 ∧
        ¬ (X.picardNumber < 1 ^ 2) := by
  refine ⟨ofUpperHalfPlane quarticImagPeriod quarticImagPeriod_im_ne_zero,
    Matrix.of fun _ _ ↦ quarticImagPeriod,
    hasPeriodMatrix_ofUpperHalfPlane quarticImagPeriod quarticImagPeriod_im_ne_zero,
    (isEllipticCurve_ofUpperHalfPlane _ _).isRhoMaximal,
    periodDegree_ofUpperHalfPlane_quarticImagPeriod, ?_⟩
  rw [(isEllipticCurve_ofUpperHalfPlane _ _).picardNumber_eq_one]
  norm_num

/-- Dimension-one counterexample showing that `2 ≤ X.dim` is necessary for `(i) ↔ (ii)` and
`(i) ↔ (v)` in the maximality characterization: a non-CM elliptic curve is `ρ`-maximal yet has
`Module.finrank ℤ X.End = 1 ≠ 2 * 1 ^ 2` and `periodDegree X = 3 ≠ 2`. -/
theorem theorem_max_erratum_dim_one :
    ∃ X : ComplexTorus.{0},
      X.dim = 1 ∧ X.IsRhoMaximal ∧
        Module.finrank ℤ X.End ≠ 2 * X.dim ^ 2 ∧ periodDegree X ≠ 2 := by
  let E := ofUpperHalfPlane cubicNonRealPeriod cubicNonRealPeriod_im_ne_zero
  have hE : E.IsEllipticCurve := isEllipticCurve_ofUpperHalfPlane _ _
  have hd3 : periodDegree E = 3 := periodDegree_ofUpperHalfPlane_cubicNonRealPeriod
  have hncm : ¬ E.HasComplexMultiplication := by
    rw [IsEllipticCurve.hasComplexMultiplication_iff_periodDegree_eq_two hE, hd3]
    decide
  have hfr : Module.finrank ℤ E.End = 1 :=
    hE.finrank_end_eq_one_of_not_hasComplexMultiplication hncm
  refine ⟨E, dim_ofUpperHalfPlane _ _, hE.isRhoMaximal, ?_, ?_⟩
  · rw [hfr, (E.isEllipticCurve_iff).mp hE]; norm_num
  · rw [hd3]; decide

/-- Intended-domain `g = 2` witness with `periodDegree X = 2` and `X.picardNumber = 4`
(`ρ`-maximal): the square `(E_i)^2` of the Gaussian elliptic curve. -/
theorem witness_dim_two_degree_two :
    let X : ComplexTorus.{0} := (ofUpperHalfPlane Complex.I (by simp)).pow 2
    X.dim = 2 ∧ periodDegree X = 2 ∧ X.picardNumber = 4 ∧ X.IsRhoMaximal := by
  dsimp only
  let E := ofUpperHalfPlane Complex.I (by simp)
  have hE : E.IsEllipticCurve := isEllipticCurve_ofUpperHalfPlane _ _
  have hCM : E.HasComplexMultiplication := hasComplexMultiplication_ofUpperHalfPlane_I
  have hdim : (E.pow 2).dim = 2 := by rw [dim_pow, (E.isEllipticCurve_iff).mp hE]
  have hdeg : periodDegree (E.pow 2) = 2 := by
    rw [periodDegree_pow_pos E (by omega),
      (IsEllipticCurve.hasComplexMultiplication_iff_periodDegree_eq_two hE).mp hCM]
  have hρ : (E.pow 2).picardNumber = 4 := by
    rw [hCM.picardNumber_pow 2]; norm_num
  exact ⟨hdim, hdeg, hρ, by rw [isRhoMaximal_iff, hdim, hρ]; norm_num⟩

/-- Intended-domain `g = 2` witness with `periodDegree X = 3` and `X.picardNumber = 3` (attaining
the `g * (g + 1) / 2` lower bound strictly below `g ^ 2 = 4`). -/
theorem witness_dim_two_degree_three :
    let X : ComplexTorus.{0} :=
      (ofUpperHalfPlane cubicNonRealPeriod cubicNonRealPeriod_im_ne_zero).pow 2
    X.dim = 2 ∧ periodDegree X = 3 ∧ X.picardNumber = 3 := by
  dsimp only
  let E := ofUpperHalfPlane cubicNonRealPeriod cubicNonRealPeriod_im_ne_zero
  have hE : E.IsEllipticCurve := isEllipticCurve_ofUpperHalfPlane _ _
  have hd3 : periodDegree E = 3 := periodDegree_ofUpperHalfPlane_cubicNonRealPeriod
  have hncm : ¬ E.HasComplexMultiplication := by
    rw [IsEllipticCurve.hasComplexMultiplication_iff_periodDegree_eq_two hE, hd3]
    decide
  refine ⟨by rw [dim_pow, (E.isEllipticCurve_iff).mp hE],
    by rw [periodDegree_pow_pos E (by omega), hd3], ?_⟩
  rw [hE.picardNumber_pow_of_not_hasComplexMultiplication hncm 2]

/-- Intended-domain `g = 2` witness with `periodDegree X = 4` and `X.picardNumber = 3`
(satisfying `g = 2 ≤ 3 < 4 = g ^ 2`). -/
theorem witness_dim_two_degree_four :
    let X : ComplexTorus.{0} :=
      (ofUpperHalfPlane quarticImagPeriod quarticImagPeriod_im_ne_zero).pow 2
    X.dim = 2 ∧ periodDegree X = 4 ∧ X.picardNumber = 3 := by
  dsimp only
  let E := ofUpperHalfPlane quarticImagPeriod quarticImagPeriod_im_ne_zero
  have hE : E.IsEllipticCurve := isEllipticCurve_ofUpperHalfPlane _ _
  have hd4 : periodDegree E = 4 := periodDegree_ofUpperHalfPlane_quarticImagPeriod
  have hncm : ¬ E.HasComplexMultiplication := by
    rw [IsEllipticCurve.hasComplexMultiplication_iff_periodDegree_eq_two hE, hd4]
    decide
  refine ⟨by rw [dim_pow, (E.isEllipticCurve_iff).mp hE],
    by rw [periodDegree_pow_pos E (by omega), hd4], ?_⟩
  rw [hE.picardNumber_pow_of_not_hasComplexMultiplication hncm 2]

end Papers.arxiv_2503_21642
