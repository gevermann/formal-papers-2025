module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Gonçalves, João Paulo Ferreira,
   "On a Sharp Fourier Extension Inequality on the Circle with Lacunary Spectrum",
   arXiv:2510.20934, https://arxiv.org/abs/2510.20934v1, DOI: https://doi.org/10.1112/mtk.70139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircleExtension.FatouDeficit
public import Papers.arxiv_2510_20934.SexticBounds

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Sharp Circle Fourier Extension Inequality for Lacunary Spectrum ($q > 3$)

This module formalizes the sharp circle Fourier extension conjecture in dimension $d = 2$
(`\label{Conjecture}`, Eq. `\label{Inequalityofratios}`) and proves the main unconditional sharp
$L^2(\mathbb{S}^1) \to L^6(\mathbb{R}^2)$ Fourier extension inequality with full extremizer
characterization for symmetric lacunary spectra with constant $> 3$ (`\label{Lacunarycaseq>3}`,
Eq. `\label{SharpInequality}`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_20934.circleExtSharpConst`,
  `Papers.arxiv_2510_20934.circleExtOptConst`,
  `Papers.arxiv_2510_20934.circleFourierExt_one_ratio_eq`.
- `Papers.arxiv_2510_20934.SharpCircleExtensionConjecture`,
  `Papers.arxiv_2510_20934.sharpCircleExtensionConjecture_iff_horizon`,
  `Papers.arxiv_2510_20934.circleExtOptConst_eq_of_conjecture`.
- `Papers.arxiv_2510_20934.sharp_circleFourierExt_lacunary`,
  `Papers.arxiv_2510_20934.sharp_circleFourierExt_lacunary_ratio`,
  `Papers.arxiv_2510_20934.lamGeom`,
  `Papers.arxiv_2510_20934.isLacunaryThree_lamGeom`,
  `Papers.arxiv_2510_20934.sharp_circleFourierExt_geomSpec`,
  `Papers.arxiv_2510_20934.exists_strict_sharp_circleFourierExt_lam4`.

## Source correspondence

Formalizes `SFE.tex` (`arXiv:2510.20934v1`):
- `\label{Conjecture}`, `\label{Inequalityofratios}`: `circleExtSharpConst`, `circleExtOptConst`,
  `circleFourierExt_one_ratio_eq`, `SharpCircleExtensionConjecture`,
  `sharpCircleExtensionConjecture_iff_horizon`, `circleExtOptConst_eq_of_conjecture`.
- `\label{Lacunarycaseq>3}`, `\label{SharpInequality}`: `sharp_circleFourierExt_lacunary`,
  `sharp_circleFourierExt_lacunary_ratio`, `sharp_circleFourierExt_geomSpec`,
  `exists_strict_sharp_circleFourierExt_lam4`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20934

open MeasureTheory Set
open scoped Real

local instance instFactTwoPiPosMainThm : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### 1. Sharp constant, optimal ratio $C_{\mathrm{opt}}$, and `\label{Conjecture}` -/

/-- The conjectured sharp $L^2(\mathbb{S}^1) \to L^6(\mathbb{R}^2)$ extension constant
$(2\pi)^4 \int_0^\infty J_0(r)^6 \, r \, dr$, attained by nonzero constant functions on
$\mathbb{S}^1$. -/
def circleExtSharpConst : ℝ :=
  (2 * π) ^ 4 * ∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r

/-- Definitional unfolding of `circleExtSharpConst`. -/
theorem circleExtSharpConst_def :
    circleExtSharpConst = (2 * π) ^ 4 * ∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r := by rfl

/-- Strict positivity of `circleExtSharpConst`. -/
theorem circleExtSharpConst_pos : 0 < circleExtSharpConst := by
  rw [circleExtSharpConst_def]
  exact mul_pos (by positivity) integral_besselJ_zero_pow_six_mul_pos

/-- Optimal sixth-power circle Fourier extension ratio
$C_{\mathrm{opt}} = \sup_{f \in L^2(\mathbb{S}^1) \setminus \{0\}}
  \|\widehat{f\sigma}\|_{L^6(\mathbb{R}^2)}^6 / \|f\|_{L^2(\mathbb{S}^1)}^6$. -/
def circleExtOptConst : ℝ :=
  sSup {q : ℝ | ∃ f : AddCircle (2 * π) → ℂ, MemLp f 2 volume ∧ ¬ (f =ᵐ[volume] 0) ∧
    q = (∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6) /
      (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3}

private lemma not_ae_eq_zero_iff_integral_norm_sq_pos {f : AddCircle (2 * π) → ℂ}
    (hf : MemLp f 2 volume) :
    ¬ (f =ᵐ[volume] 0) ↔ 0 < ∫ w : AddCircle (2 * π), ‖f w‖ ^ 2 := by
  constructor
  · intro hne
    by_contra! hle
    have hzero : ∫ w : AddCircle (2 * π), ‖f w‖ ^ 2 = 0 :=
      le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hf.integrable_norm_pow (by norm_num))).mp hzero
    refine hne ?_
    filter_upwards [hae_sq] with w hw
    exact norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp (by simpa using hw))
  · intro hpos hae
    have hzero : ∫ w : AddCircle (2 * π), ‖f w‖ ^ 2 = ∫ _ : AddCircle (2 * π), (0 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with w hw
      simp [hw]
    rw [integral_zero] at hzero
    linarith

/-- Constant-function attainment identity: for the unit constant
function $\mathbf{1}$ on $\mathbb{S}^1$,
$\|\widehat{\sigma}\|_{L^6(\mathbb{R}^2)}^6 / \|\mathbf{1}\|_{L^2(\mathbb{S}^1)}^6 =
(2\pi)^4 \int_0^\infty J_0(r)^6 \, r \, dr$. -/
theorem circleFourierExt_one_ratio_eq :
    (∫ x : EuclideanSpace ℝ (Fin 2),
        ‖circleFourierExt (fun _ : AddCircle (2 * π) ↦ (1 : ℂ)) x‖ ^ 6) /
      (∫ _w : AddCircle (2 * π), ‖(1 : ℂ)‖ ^ 2) ^ 3 =
    (2 * π) ^ 4 * ∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r := by
  have hden : 0 < (∫ _w : AddCircle (2 * π), ‖(1 : ℂ)‖ ^ 2) ^ 3 := by
    rw [integral_norm_sq_const_addCircle, norm_one, one_pow, mul_one]
    positivity
  rw [circleFourierExt_const_eq_sharp_bound (1 : ℂ), mul_div_cancel_right₀ _ hden.ne']

/-- Sharp circle Fourier extension conjecture in dimension $d = 2$ (`\label{Conjecture}`,
Eq. `\label{Inequalityofratios}`): for every $f \in L^2(\mathbb{S}^1)$ not almost everywhere zero,
$\|\widehat{f\sigma}\|_{L^6(\mathbb{R}^2)}^6 / \|f\|_{L^2(\mathbb{S}^1)}^6 \le
  (2\pi)^4 \int_0^\infty J_0(r)^6 \, r \, dr$. -/
def SharpCircleExtensionConjecture : Prop :=
  ∀ f : AddCircle (2 * π) → ℂ, MemLp f 2 volume → ¬ (f =ᵐ[volume] 0) →
    (∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6) /
        (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3 ≤
      (2 * π) ^ 4 * ∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r

/-- Equivalence between `SharpCircleExtensionConjecture` (ratio form on
$L^2(\mathbb{S}^1) \setminus \{0\}$) and the canonical global inequality
`MeasureTheory.SharpCircleFourierExtensionConjecture`. -/
theorem sharpCircleExtensionConjecture_iff_horizon :
    SharpCircleExtensionConjecture ↔ MeasureTheory.SharpCircleFourierExtensionConjecture := by
  unfold SharpCircleExtensionConjecture
  rw [sharpCircleFourierExtensionConjecture_iff_ratio]
  constructor
  · intro h f hf hpos
    exact h f hf ((not_ae_eq_zero_iff_integral_norm_sq_pos hf).mpr hpos)
  · intro h f hf hne
    exact h f hf ((not_ae_eq_zero_iff_integral_norm_sq_pos hf).mp hne)

/-- Under `SharpCircleExtensionConjecture`, the optimal ratio `circleExtOptConst` equals
`circleExtSharpConst`. -/
theorem circleExtOptConst_eq_of_conjecture (hconj : SharpCircleExtensionConjecture) :
    circleExtOptConst = circleExtSharpConst := by
  let S : Set ℝ :=
    {q : ℝ | ∃ f : AddCircle (2 * π) → ℂ, MemLp f 2 volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      q = (∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6) /
        (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3}
  have hmem : circleExtSharpConst ∈ S := by
    refine ⟨fun _ ↦ (1 : ℂ), memLp_const (1 : ℂ), ?_, ?_⟩
    · rw [not_ae_eq_zero_iff_integral_norm_sq_pos (memLp_const (1 : ℂ)),
        integral_norm_sq_const_addCircle, norm_one, one_pow, mul_one]
      exact Real.two_pi_pos
    · exact circleFourierExt_one_ratio_eq.symm
  have hub : ∀ q ∈ S, q ≤ circleExtSharpConst := by
    rintro q ⟨f, hf, hne, rfl⟩
    exact hconj f hf hne
  change sSup S = circleExtSharpConst
  exact le_antisymm (csSup_le ⟨circleExtSharpConst, hmem⟩ hub)
    (le_csSup ⟨circleExtSharpConst, hub⟩ hmem)

/-! ### 2. Unconditional sharp inequality for lacunary spectrum -/

/-- **Sharp circle Fourier extension inequality and extremizer characterization for lacunary
spectrum with constant $> 3$** (`\label{Lacunarycaseq>3}`, Eq. `\label{SharpInequality}`):
for every lacunary sequence $\lambda : \mathbb{N} \to \mathbb{N}$ satisfying $\lambda_0 = 0$,
$\lambda_1 > 0$, and $\lambda_{n+1} > 3 \lambda_n$ (`IsLacunaryThree lam`), and every
$f \in L^2(\mathbb{S}^1)$ with $\mathrm{spec}(f) \subseteq \{\pm \lambda_n : n \ge 0\}$, the
extension `circleFourierExt f` belongs to $L^6(\mathbb{R}^2)$, satisfies
$$
  \int_{\mathbb{R}^2} \|\widehat{f\sigma}(x)\|^6 \, dx \le
    (2\pi)^4 \left(\int_0^\infty J_0(r)^6 \, r \, dr\right)
      \left(\int_{\mathbb{S}^1} \|f(w)\|^2 \, dw\right)^3,
$$
and attains equality if and only if $\widehat{f}(k) = 0$ for every $k \ne 0$. -/
theorem sharp_circleFourierExt_lacunary {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {f : AddCircle (2 * π) → ℂ} (hf : MemLp f 2 volume)
    (hspec : fourierSpectrum f ⊆ lacunarySpec lam) :
    MemLp (circleFourierExt f) 6 volume ∧
    (∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6 ≤
      (2 * π) ^ 4 * (∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r) *
        (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3) ∧
    (∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6 =
      (2 * π) ^ 4 * (∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r) *
        (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3 ↔
      ∀ k : ℤ, k ≠ 0 → fourierCoeff f k = 0) := by
  set C : ℝ := (2 * π) ^ 4 * ∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r
  set δ : ℝ := (2 * π) ^ 7 * ((1 / 16 : ℝ) * Real.besselSexticDiag 0 0 0)
  have hC_pos : 0 < C := circleExtSharpConst_pos
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    exact mul_pos (by positivity) (mul_pos (by norm_num) (Real.besselSexticDiag_pos 0 0 0))
  have hF : SexticFRequiredBounds lam := sexticFRequiredBounds_of_isLacunaryThree hlam
  have hpoly : ∀ (S : Finset ℤ), (S : Set ℤ) ⊆ lacunarySpec lam → ∀ c : ℤ → ℂ,
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt (circleTrigPoly S c) x‖ ^ 6) +
        δ * ∑ k ∈ S.erase 0, ‖c k‖ ^ 6 ≤
        C * (∫ w : AddCircle (2 * π), ‖circleTrigPoly S c w‖ ^ 2) ^ 3 :=
    fun S hS c ↦ integral_norm_pow_six_circleFourierExt_circleTrigPoly_deficit_of_bounds
      hlam hF hS c
  obtain ⟨hmem6, _, hle, hdef⟩ :=
    integral_norm_pow_six_circleFourierExt_le_of_trigPoly_deficit hC_pos.le hδ_pos.le
      hpoly hf hspec
  refine ⟨hmem6, hle, ⟨fun heq ↦ fourierCoeff_eq_zero_of_circleFourierExt_eq_of_deficit hδ_pos
    hdef heq, fun h0 ↦ integral_norm_pow_six_circleFourierExt_eq_of_fourierCoeff_eq_zero hf h0⟩⟩

/-- Ratio formulation of `\label{Lacunarycaseq>3}` for nonzero $f \in L^2(\mathbb{S}^1)$ with
lacunary spectrum ($q > 3$), showing that equality holds if and only if $f$ is almost everywhere
constant. -/
theorem sharp_circleFourierExt_lacunary_ratio {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {f : AddCircle (2 * π) → ℂ} (hf : MemLp f 2 volume) (hne : ¬ (f =ᵐ[volume] 0))
    (hspec : fourierSpectrum f ⊆ lacunarySpec lam) :
    ((∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6) /
        (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3 ≤
      (2 * π) ^ 4 * ∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r) ∧
    ((∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6) /
        (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3 =
      (2 * π) ^ 4 * ∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r ↔
      ∀ k : ℤ, k ≠ 0 → fourierCoeff f k = 0) := by
  have hpos := (not_ae_eq_zero_iff_integral_norm_sq_pos hf).mp hne
  have hpow : 0 < (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3 := pow_pos hpos 3
  obtain ⟨_, hle, heq_iff⟩ := sharp_circleFourierExt_lacunary hlam hf hspec
  refine ⟨(div_le_iff₀ hpow).mpr hle, ?_⟩
  rw [div_eq_iff hpow.ne', heq_iff]

/-! ### 3. Geometric spectrum $\{0\} \cup \{\pm q^n : n \ge 0\}$ ($q \ge 4$) & non-vacuity -/

/-- Geometric lacunary sequence $\lambda_{q, 0} = 0$ and $\lambda_{q, n+1} = q^n$. -/
def lamGeom (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => q ^ n

/-- For every integer base $q \ge 4$, `lamGeom q` satisfies `IsLacunaryThree (lamGeom q)`. -/
theorem isLacunaryThree_lamGeom {q : ℕ} (hq : 4 ≤ q) : IsLacunaryThree (lamGeom q) := by
  rw [isLacunaryThree_iff]
  refine ⟨rfl, by simp [lamGeom], fun n hn ↦ ?_⟩
  rcases n with _ | m
  · omega
  · simp only [lamGeom, pow_succ]
    have hpos : 0 < q ^ m := Nat.pos_of_ne_zero (pow_ne_zero m (by omega))
    nlinarith

/-- Sharp circle Fourier extension inequality for geometric spectra
$\mathrm{spec}(f) \subseteq \{0\} \cup \{\pm q^n : n \ge 0\}$ with integer base $q \ge 4$
(covering $q = 4$ and $q = 5$). -/
theorem sharp_circleFourierExt_geomSpec {q : ℕ} (hq : 4 ≤ q)
    {f : AddCircle (2 * π) → ℂ} (hf : MemLp f 2 volume)
    (hspec : fourierSpectrum f ⊆ {0} ∪ {k : ℤ | ∃ n : ℕ, k = (q : ℤ) ^ n ∨ k = -((q : ℤ) ^ n)}) :
    MemLp (circleFourierExt f) 6 volume ∧
    (∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6 ≤
      (2 * π) ^ 4 * (∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r) *
        (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3) ∧
    (∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6 =
      (2 * π) ^ 4 * (∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r) *
        (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3 ↔
      ∀ k : ℤ, k ≠ 0 → fourierCoeff f k = 0) := by
  refine sharp_circleFourierExt_lacunary (isLacunaryThree_lamGeom hq) hf (fun k hk ↦ ?_)
  rcases hspec hk with h0 | ⟨n, rfl | rfl⟩
  · rw [Set.mem_singleton_iff.mp h0]; exact zero_mem_lacunarySpec (isLacunaryThree_lamGeom hq)
  · exact mem_lacunarySpec_iff.mpr ⟨n + 1, Or.inl (by simp [lamGeom])⟩
  · exact mem_lacunarySpec_iff.mpr ⟨n + 1, Or.inr (by simp [lamGeom])⟩

/-- Non-vacuity and strict-inequality witness for `\label{Lacunarycaseq>3}`: there exists a
non-constant $f \in L^2(\mathbb{S}^1)$ supported in `lacunarySpec lam4` (which is not a
$P(3)$-set) satisfying strict inequality in Eq. `\label{SharpInequality}`. -/
theorem exists_strict_sharp_circleFourierExt_lam4 :
    ∃ f : AddCircle (2 * π) → ℂ,
      MemLp f 2 volume ∧
      fourierSpectrum f ⊆ lacunarySpec lam4 ∧
      ¬ (f =ᵐ[volume] 0) ∧
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6 <
        (2 * π) ^ 4 * (∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r) *
          (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3 := by
  let f : AddCircle (2 * π) → ℂ := circleTrigPoly ({1} : Finset ℤ) (fun _ ↦ 1)
  have hf : MemLp f 2 volume := memLp_two_circleTrigPoly ({1} : Finset ℤ) (fun _ ↦ 1)
  have hc1 : fourierCoeff f 1 = 1 := by
    dsimp only [f]; rw [fourierCoeff_circleTrigPoly]; simp
  have hspec : fourierSpectrum f ⊆ lacunarySpec lam4 := by
    intro k hk
    have hne : fourierCoeff f k ≠ 0 := (mem_fourierSpectrum_iff f k).mp hk
    dsimp only [f] at hne
    rw [fourierCoeff_circleTrigPoly] at hne
    by_cases hk1 : k = 1
    · subst hk1; exact mem_lacunarySpec_iff.mpr ⟨1, Or.inl (by simp)⟩
    · simp [hk1] at hne
  have hne0 : ¬ (f =ᵐ[volume] 0) := by
    rw [not_ae_eq_zero_iff_integral_norm_sq_pos hf]
    dsimp only [f]
    rw [integral_norm_sq_circleTrigPoly]
    simp [Real.pi_pos]
  obtain ⟨_, hle, heq_iff⟩ := sharp_circleFourierExt_lacunary isLacunaryThree_lam4 hf hspec
  have hneq : ∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6 ≠
      (2 * π) ^ 4 * (∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r) *
        (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3 := by
    intro heq
    have h0 := heq_iff.mp heq 1 one_ne_zero
    rw [hc1] at h0
    exact one_ne_zero h0
  exact ⟨f, hf, hspec, hne0, lt_of_le_of_ne hle hneq⟩

end Papers.arxiv_2510_20934

end
