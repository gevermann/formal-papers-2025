module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandip Kumar Maiti, Satyajit Sahoo,
   Gorachand Chakraborty, "Convexity of the Berezin range of operators on
   $\mathcal{H}_\gamma(\mathbb{D})$", arXiv:2505.24495, https://arxiv.org/abs/2505.24495. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedHardy.Basic
public import PaperLib.Analysis.Complex.WeightedHardy.DiskBridges
public import PaperLib.Analysis.Complex.WeightedHardy.ReproducingKernel
public import PaperLib.Analysis.Complex.WeightedHardy.WeightSequence
public import PaperLib.Analysis.Fourier.HardyComposition
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.UnitBallSpace.Multiplier
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Definitions, Reproducing Kernel, and Berezin Range on $\mathcal{H}_\gamma(\mathbb{D})$

For $\gamma > 0$, identifies $k_\lambda(z) = (1 - \overline{\lambda} z)^{-\gamma}$
and its squared norm $(1 - |\lambda|^2)^{-\gamma}$, defines the Berezin transform, Berezin
range, and Berezin radius both on general scalar RKHSs (`RKHS`) and on
`Complex.WeightedHardySpace`, proves Lemma 2.1 (Cowen–Felder Proposition 3.2), and bridges
$\gamma = 1$ and $\gamma = 2$ to the canonical Hardy and Bergman spaces.

## Main declarations

* `Papers.arxiv_2505_24495.rkhsBerezinTransform`, `rkhsBerezinRangeOn`, `rkhsBerezinRange`,
  `rkhsBerezinRadiusOn`, `rkhsBerezinRadius`, `lemma_2_1_on`, `lemma_2_1`:
  general RKHS Berezin transform, range, radius, and Lemma 2.1.
* `Papers.arxiv_2505_24495.hγWeight`, `hγWeight_def`, `hγWeight_apply_of_pos`,
  `instIsDiscWeightHGamma`, `weightedKernelSeries_hγWeight`, `reproducingKernel_hγWeight_apply`,
  `norm_reproducingKernel_hγWeight_sq`: canonical $\mathcal{H}_\gamma(\mathbb{D})$ weight & kernel.
* `Papers.arxiv_2505_24495.berezinTransform`, `berezinRange`, `berezinRadius`,
  `rankOneOp`, `berezinTransform_rankOneOp_hγWeight`, `hγOneEquiv`, `hγTwoEquiv`:
  Berezin calculus on weighted Hardy spaces, rank-one operators, and Hardy/Bergman bridges.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Papers.arxiv_2505_24495

/-! ### Section 1: General RKHS Berezin Transform, Range, Radius, and Lemma 2.1 -/

section GeneralRKHS

variable (X : Type*) (H : Type*)
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- Berezin transform `⟪k̂_x, T k̂_x⟫_ℂ` of `T : H →L[ℂ] H` at `x : X`, matching
`⟨T k̂_x, k̂_x⟩` in linear-in-first-argument inner product notation. -/
def rkhsBerezinTransform (T : H →L[ℂ] H) (x : X) : ℂ :=
  ⟪NormedSpace.normalize (RKHS.kerFun H x 1), T (NormedSpace.normalize (RKHS.kerFun H x 1))⟫_ℂ

theorem rkhsBerezinTransform_def (T : H →L[ℂ] H) (x : X) :
    rkhsBerezinTransform X H T x =
      ⟪NormedSpace.normalize (RKHS.kerFun H x 1),
        T (NormedSpace.normalize (RKHS.kerFun H x 1))⟫_ℂ := by rfl

/-- Berezin range of `T : H →L[ℂ] H` over a subset `Ω : Set X`. -/
def rkhsBerezinRangeOn (T : H →L[ℂ] H) (Ω : Set X) : Set ℂ :=
  rkhsBerezinTransform X H T '' Ω

theorem rkhsBerezinRangeOn_def (T : H →L[ℂ] H) (Ω : Set X) :
    rkhsBerezinRangeOn X H T Ω = rkhsBerezinTransform X H T '' Ω := by rfl

@[simp, grind =]
theorem mem_rkhsBerezinRangeOn_iff {T : H →L[ℂ] H} {Ω : Set X} {z : ℂ} :
    z ∈ rkhsBerezinRangeOn X H T Ω ↔ ∃ x ∈ Ω, rkhsBerezinTransform X H T x = z := by rfl

/-- Full-domain Berezin range of `T : H →L[ℂ] H` over `X`. -/
def rkhsBerezinRange (T : H →L[ℂ] H) : Set ℂ :=
  Set.range (rkhsBerezinTransform X H T)

theorem rkhsBerezinRange_def (T : H →L[ℂ] H) :
    rkhsBerezinRange X H T = Set.range (rkhsBerezinTransform X H T) := by rfl

@[simp, grind =]
theorem mem_rkhsBerezinRange_iff {T : H →L[ℂ] H} {z : ℂ} :
    z ∈ rkhsBerezinRange X H T ↔ ∃ x : X, rkhsBerezinTransform X H T x = z := by rfl

theorem rkhsBerezinRange_eq_on_univ (T : H →L[ℂ] H) :
    rkhsBerezinRange X H T = rkhsBerezinRangeOn X H T Set.univ := by
  refine Set.ext fun z ↦ ?_
  simp

/-- Berezin radius of `T : H →L[ℂ] H` over a subset `Ω : Set X`. -/
def rkhsBerezinRadiusOn (T : H →L[ℂ] H) (Ω : Set X) : ℝ :=
  sSup (norm '' rkhsBerezinRangeOn X H T Ω)

theorem rkhsBerezinRadiusOn_def (T : H →L[ℂ] H) (Ω : Set X) :
    rkhsBerezinRadiusOn X H T Ω = sSup (norm '' rkhsBerezinRangeOn X H T Ω) := by rfl

/-- Full-domain Berezin radius of `T : H →L[ℂ] H`. -/
def rkhsBerezinRadius (T : H →L[ℂ] H) : ℝ :=
  sSup (norm '' rkhsBerezinRange X H T)

theorem rkhsBerezinRadius_def (T : H →L[ℂ] H) :
    rkhsBerezinRadius X H T = sSup (norm '' rkhsBerezinRange X H T) := by rfl

private lemma norm_normalize_le_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) :
    ‖NormedSpace.normalize v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (NormedSpace.norm_normalize hv).le

/-- When the reproducing kernel never vanishes on `Ω`, `Ber_Ω(T) ⊆ W(T)`. -/
theorem rkhsBerezinRangeOn_subset_numericalRange (T : H →L[ℂ] H) {Ω : Set X}
    (hk : ∀ x ∈ Ω, RKHS.kerFun H x 1 ≠ 0) :
    rkhsBerezinRangeOn X H T Ω ⊆ T.numericalRange := by
  rintro _ ⟨x, hx, rfl⟩
  rw [rkhsBerezinTransform_def]
  exact T.inner_apply_self_mem_numericalRange (NormedSpace.norm_normalize (hk x hx))

theorem norm_rkhsBerezinTransform_le_opNorm (T : H →L[ℂ] H) (x : X) :
    ‖rkhsBerezinTransform X H T x‖ ≤ ‖T‖ := by
  rw [rkhsBerezinTransform_def]
  calc
    ‖⟪NormedSpace.normalize (RKHS.kerFun H x 1),
        T (NormedSpace.normalize (RKHS.kerFun H x 1))⟫_ℂ‖
        ≤ ‖NormedSpace.normalize (RKHS.kerFun H x 1)‖ *
            ‖T (NormedSpace.normalize (RKHS.kerFun H x 1))‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖T‖ * 1) := by
          refine mul_le_mul (norm_normalize_le_one _)
            ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_normalize_le_one _)
              (norm_nonneg T))) (norm_nonneg _) zero_le_one
    _ = ‖T‖ := by ring

theorem bddAbove_norm_rkhsBerezinRangeOn (T : H →L[ℂ] H) (Ω : Set X) :
    BddAbove (norm '' rkhsBerezinRangeOn X H T Ω) := by
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
  exact norm_rkhsBerezinTransform_le_opNorm X H T x

/-- When `Ω` is nonempty and kernels do not vanish on `Ω`, `ber_Ω(T) ≤ w(T)`. -/
theorem rkhsBerezinRadiusOn_le_numericalRadius (T : H →L[ℂ] H) {Ω : Set X}
    (hne : Ω.Nonempty) (hk : ∀ x ∈ Ω, RKHS.kerFun H x 1 ≠ 0) :
    rkhsBerezinRadiusOn X H T Ω ≤ T.numericalRadius :=
  csSup_le_csSup T.bddAbove_norm_image_numericalRange
    ((hne.image (rkhsBerezinTransform X H T)).image norm)
    (Set.image_mono (rkhsBerezinRangeOn_subset_numericalRange X H T hk))

theorem rkhsBerezinRadiusOn_le_opNorm (T : H →L[ℂ] H) (Ω : Set X) :
    rkhsBerezinRadiusOn X H T Ω ≤ ‖T‖ := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · simp [rkhsBerezinRadiusOn_def, rkhsBerezinRangeOn_def, norm_nonneg T]
  · refine csSup_le ((hne.image _).image norm) ?_
    rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
    exact norm_rkhsBerezinTransform_le_opNorm X H T x

theorem rkhsBerezinTransform_multiplierOp {g : X → ℂ} (hg : RKHS.IsMultiplier H g) {x : X}
    (hx : RKHS.kerFun H x 1 ≠ 0) :
    rkhsBerezinTransform X H (RKHS.multiplierOp H hg) x = g x := by
  let k := RKHS.kerFun H x 1
  let khat := NormedSpace.normalize k
  have hkhat : ‖khat‖ = 1 := NormedSpace.norm_normalize hx
  have hnorm_khat : khat = ((‖k‖⁻¹ : ℝ) : ℂ) • k := by
    dsimp only [khat, NormedSpace.normalize]
    rw [← Complex.coe_smul]
  have hadj : (RKHS.multiplierOp H hg).adjoint khat = starRingEnd ℂ (g x) • khat := by
    rw [hnorm_khat, map_smul, RKHS.adjoint_multiplierOp_kerFun hg x, smul_comm]
  rw [rkhsBerezinTransform_def]
  change ⟪khat, RKHS.multiplierOp H hg khat⟫_ℂ = g x
  rw [← ContinuousLinearMap.adjoint_inner_left, hadj, inner_smul_left, Complex.conj_conj,
    inner_self_eq_norm_sq_to_K, hkhat]
  simp

theorem rkhsBerezinRangeOn_multiplierOp {g : X → ℂ} (hg : RKHS.IsMultiplier H g) {Ω : Set X}
    (hk : ∀ x ∈ Ω, RKHS.kerFun H x 1 ≠ 0) :
    rkhsBerezinRangeOn X H (RKHS.multiplierOp H hg) Ω = g '' Ω := by
  refine Set.ext fun z ↦ ?_
  simp only [mem_rkhsBerezinRangeOn_iff, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (rkhsBerezinTransform_multiplierOp X H hg (hk x hx)).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rkhsBerezinTransform_multiplierOp X H hg (hk x hx)⟩

/-- **Lemma 2.1** (Cowen–Felder Proposition 3.2) on a nonvanishing-kernel subset `Ω`. -/
theorem lemma_2_1_on {g : X → ℂ} (hg : RKHS.IsMultiplier H g) {Ω : Set X}
    (hk : ∀ x ∈ Ω, RKHS.kerFun H x 1 ≠ 0) :
    Convex ℝ (rkhsBerezinRangeOn X H (RKHS.multiplierOp H hg) Ω) ↔ Convex ℝ (g '' Ω) := by
  rw [rkhsBerezinRangeOn_multiplierOp X H hg hk]

/-- **Lemma 2.1** (Cowen–Felder Proposition 3.2) on the full RKHS domain `X`. -/
theorem lemma_2_1 {g : X → ℂ} (hg : RKHS.IsMultiplier H g)
    (hk : ∀ x : X, RKHS.kerFun H x 1 ≠ 0) :
    Convex ℝ (rkhsBerezinRange X H (RKHS.multiplierOp H hg)) ↔ Convex ℝ (Set.range g) := by
  rw [rkhsBerezinRange_eq_on_univ, lemma_2_1_on X H hg (fun x _ ↦ hk x), Set.image_univ]

end GeneralRKHS

/-! ### Section 2: Weight Sequence and Reproducing Kernel of $\mathcal{H}_\gamma(\mathbb{D})$ -/

section HGammaWeight

/-- Weight sequence $\beta_n(\gamma) = \frac{n!\,\Gamma(\gamma)}{\Gamma(n + \gamma)}$ for
$\mathcal{H}_\gamma(\mathbb{D})$ when $\gamma > 0$ (defaulting to `1` for $\gamma \le 0$). -/
def hγWeight (γ : ℝ) (n : ℕ) : ℝ :=
  if 0 < γ then (n.factorial : ℝ) * Real.Gamma γ / Real.Gamma ((n : ℝ) + γ) else 1

theorem hγWeight_def (γ : ℝ) (n : ℕ) :
    hγWeight γ n =
      if 0 < γ then (n.factorial : ℝ) * Real.Gamma γ / Real.Gamma ((n : ℝ) + γ) else 1 := by rfl

theorem hγWeight_apply_of_pos {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    hγWeight γ n = (n.factorial : ℝ) * Real.Gamma γ / Real.Gamma ((n : ℝ) + γ) := by
  rw [hγWeight_def]; simp [hγ]

theorem hγWeight_pos (γ : ℝ) (n : ℕ) : 0 < hγWeight γ n := by
  by_cases hγ : 0 < γ
  · rw [hγWeight_apply_of_pos hγ]
    have hg1 : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
    have hg2 : 0 < Real.Gamma ((n : ℝ) + γ) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  · rw [hγWeight_def]; simp [hγ]

theorem hγWeight_ne_zero (γ : ℝ) (n : ℕ) : hγWeight γ n ≠ 0 :=
  (hγWeight_pos γ n).ne'

@[simp, grind =]
theorem hγWeight_zero {γ : ℝ} (hγ : 0 < γ) : hγWeight γ 0 = 1 := by
  rw [hγWeight_apply_of_pos hγ, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero,
    zero_add, div_self (Real.Gamma_pos_of_pos hγ).ne']

theorem hγWeight_succ {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    hγWeight γ (n + 1) = ((n : ℝ) + 1) / ((n : ℝ) + γ) * hγWeight γ n := by
  have hng_pos : 0 < (n : ℝ) + γ := by positivity
  have hG_eq : Real.Gamma (((n + 1 : ℕ) : ℝ) + γ) = ((n : ℝ) + γ) * Real.Gamma ((n : ℝ) + γ) := by
    rw [Nat.cast_add, Nat.cast_one, add_right_comm, Real.Gamma_add_one hng_pos.ne']
  rw [hγWeight_apply_of_pos hγ, hγWeight_apply_of_pos hγ, hG_eq, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) + γ)).ne']

@[simp, grind =]
theorem hγWeight_one (n : ℕ) : hγWeight 1 n = 1 := by
  induction n with
  | zero => exact hγWeight_zero zero_lt_one
  | succ n ih =>
    rw [hγWeight_succ zero_lt_one n, ih, div_self (by positivity), one_mul]

@[simp, grind =]
theorem hγWeight_two (n : ℕ) : hγWeight 2 n = ((n : ℝ) + 1)⁻¹ := by
  induction n with
  | zero => simp [hγWeight_zero (by norm_num : (0 : ℝ) < 2)]
  | succ n ih =>
    rw [hγWeight_succ (by norm_num : (0 : ℝ) < 2) n, ih, Nat.cast_add, Nat.cast_one]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring

theorem hγWeight_antitone {γ : ℝ} (hγ : 1 ≤ γ) : Antitone (hγWeight γ) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [hγWeight_succ hγ0 n]
  exact mul_le_of_le_one_left (hγWeight_pos γ n).le
    ((div_le_one (by positivity)).mpr (by linarith))

private lemma complex_choose_add_sub_one_eq_inv_hγWeight {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    Ring.choose ((γ : ℂ) + (n : ℂ) - 1) n = ((hγWeight γ n : ℝ)⁻¹ : ℂ) := by
  have hγc : ∀ k : ℕ, (γ : ℂ) ≠ -(k : ℂ) := fun k heq ↦ by
    have hre := congrArg Complex.re heq
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hgam := Complex.Gamma_add_nat_div_Gamma_eq (γ : ℂ) (n := n) hγc
  have hpoch : (descPochhammer ℤ n).smeval ((γ : ℂ) + (n : ℂ) - 1) =
      (ascPochhammer ℂ n).eval (γ : ℂ) := by
    rw [Polynomial.descPochhammer_smeval_eq_ascPochhammer]
    have hs : (γ : ℂ) + (n : ℂ) - 1 - (n : ℂ) + 1 = (γ : ℂ) := by ring
    rw [hs, Polynomial.ascPochhammer_smeval_eq_eval]
  have hG1 : Complex.Gamma (γ : ℂ) = (Real.Gamma γ : ℂ) := Complex.Gamma_ofReal γ
  have hG2 : Complex.Gamma ((γ : ℂ) + (n : ℂ)) = (Real.Gamma ((n : ℝ) + γ) : ℂ) := by
    rw [add_comm (γ : ℂ) (n : ℂ), ← Complex.ofReal_natCast n, ← Complex.ofReal_add,
      Complex.Gamma_ofReal]
  rw [Ring.choose_eq_smul, hpoch, ← hgam, hG1, hG2, hγWeight_apply_of_pos hγ]
  have hG : (Real.Gamma γ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hγ).ne'
  have hGn : (Real.Gamma ((n : ℝ) + γ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hn : ((n.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  simp only [smul_eq_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  field_simp [hG, hGn, hn]

private lemma one_div_one_sub_cpow_hasSum {γ : ℝ} (hγ : 0 < γ) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((hγWeight γ n : ℝ)⁻¹ : ℂ) * ζ ^ n) (1 / (1 - ζ) ^ (γ : ℂ)) := by
  have hps := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (γ : ℂ)
  have hball : ζ ∈ Metric.eball (0 : ℂ) 1 := by
    simpa [← ENNReal.coe_one, Metric.eball_coe] using hζ
  have hsum : HasSum (fun n : ℕ ↦
      FormalMultilinearSeries.ofScalars ℂ (fun m ↦ Ring.choose ((γ : ℂ) + m - 1) m) n
        (fun _ ↦ ζ)) (1 / (1 - ζ) ^ (γ : ℂ)) := by
    simpa only [zero_add] using hps.hasSum hball
  refine hsum.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, complex_choose_add_sub_one_eq_inv_hγWeight hγ n,
    smul_eq_mul]

/-- Every `hγWeight γ` is an admissible disc weight sequence for `Complex.WeightedHardySpace`. -/
scoped instance instIsDiscWeightHGamma (γ : ℝ) : Complex.IsDiscWeight (hγWeight γ) := by
  by_cases hγ : 0 < γ
  · rw [Complex.isDiscWeight_iff_summable_ofReal_pow]
    refine ⟨hγWeight_pos γ, fun t ht0 ht1 ↦ ?_⟩
    have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0]; exact ht1
    simpa only [Complex.ofReal_inv] using (one_div_one_sub_cpow_hasSum hγ ht_ball).summable
  · have heq : hγWeight γ = fun _ : ℕ ↦ (1 : ℝ) := funext fun n ↦ by
      rw [hγWeight_def]; simp [hγ]
    rw [heq]
    exact Complex.isDiscWeight_const zero_lt_one

/-- Kernel power series on $\mathcal{H}_\gamma(\mathbb{D})$:
$S_{\beta(\gamma)}(\zeta) = (1 - \zeta)^{-\gamma}$. -/
theorem weightedKernelSeries_hγWeight {γ : ℝ} (hγ : 0 < γ) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    Complex.weightedKernelSeries (hγWeight γ) ζ = (1 - ζ) ^ (-(γ : ℂ)) := by
  rw [Complex.weightedKernelSeries_def]
  have hts : (∑' n : ℕ, ((hγWeight γ n : ℂ)⁻¹) * ζ ^ n) = 1 / (1 - ζ) ^ (γ : ℂ) := by
    simpa only [Complex.ofReal_inv] using (one_div_one_sub_cpow_hasSum hγ hζ).tsum_eq
  rw [hts, one_div, Complex.cpow_neg]

/-- Reproducing kernel evaluation $k_\lambda(z) = (1 - \overline{\lambda} z)^{-\gamma}$
on $\mathcal{H}_\gamma(\mathbb{D})$. -/
theorem reproducingKernel_hγWeight_apply {γ : ℝ} (hγ : 0 < γ) {lam z : ℂ}
    (hlam : lam ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.WeightedHardySpace.reproducingKernel (hγWeight γ) hlam z =
      (1 - starRingEnd ℂ lam * z) ^ (-(γ : ℂ)) := by
  rw [Complex.WeightedHardySpace.reproducingKernel_apply_of_mem (hγWeight γ) hlam hz]
  have hprod : starRingEnd ℂ lam * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg lam, norm_nonneg z, mem_ball_zero_iff.mp hlam, mem_ball_zero_iff.mp hz]
  have hks := weightedKernelSeries_hγWeight hγ hprod
  rw [Complex.weightedKernelSeries_def] at hks
  convert hks using 1
  exact tsum_congr fun n ↦ by rw [div_eq_inv_mul, mul_comm]

/-- Squared norm of the reproducing kernel in $\mathcal{H}_\gamma(\mathbb{D})$:
$\|k_\lambda\|^2 = (1 - |\lambda|^2)^{-\gamma}$. -/
theorem norm_reproducingKernel_hγWeight_sq {γ : ℝ} (hγ : 0 < γ) {lam : ℂ}
    (hlam : lam ∈ ball (0 : ℂ) 1) :
    ‖Complex.WeightedHardySpace.reproducingKernel (hγWeight γ) hlam‖ ^ 2 =
      (1 - ‖lam‖ ^ 2) ^ (-γ) := by
  rw [Complex.WeightedHardySpace.norm_reproducingKernel_sq]
  have hlam_lt : ‖lam‖ < 1 := mem_ball_zero_iff.mp hlam
  have hpos : 0 < 1 - ‖lam‖ ^ 2 := by nlinarith [norm_nonneg lam]
  have hball : ((‖lam‖ ^ 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg lam]
  have hsum := (one_div_one_sub_cpow_hasSum hγ hball).tsum_eq
  have hLHS : ((∑' n : ℕ, ‖lam‖ ^ (2 * n) / hγWeight γ n : ℝ) : ℂ) =
      ∑' n : ℕ, ((hγWeight γ n : ℝ)⁻¹ : ℂ) * ((‖lam‖ ^ 2 : ℝ) : ℂ) ^ n := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_pow, pow_mul]
  have hRHS : (1 : ℂ) / (1 - ((‖lam‖ ^ 2 : ℝ) : ℂ)) ^ (γ : ℂ) =
      (((1 - ‖lam‖ ^ 2) ^ (-γ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hpos.le,
      ← Complex.ofReal_div, one_div, Real.rpow_neg hpos.le]
  have hceq : ((∑' n : ℕ, ‖lam‖ ^ (2 * n) / hγWeight γ n : ℝ) : ℂ) =
      (((1 - ‖lam‖ ^ 2) ^ (-γ) : ℝ) : ℂ) := by
    rw [hLHS, hsum, hRHS]
  exact Complex.ofReal_inj.mp hceq

/-- Reciprocal squared norm $\|k_\lambda\|^{-2} = (1 - |\lambda|^2)^\gamma$. -/
theorem inv_norm_reproducingKernel_hγWeight_sq {γ : ℝ} (hγ : 0 < γ) {lam : ℂ}
    (hlam : lam ∈ ball (0 : ℂ) 1) :
    (‖Complex.WeightedHardySpace.reproducingKernel (hγWeight γ) hlam‖ ^ 2)⁻¹ =
      (1 - ‖lam‖ ^ 2) ^ γ := by
  have hpos : 0 < 1 - ‖lam‖ ^ 2 := by
    have := mem_ball_zero_iff.mp hlam
    nlinarith [norm_nonneg lam]
  rw [norm_reproducingKernel_hγWeight_sq hγ hlam, Real.rpow_neg hpos.le, inv_inv]

end HGammaWeight

/-! ### Section 3: Berezin Calculus on `WeightedHardySpace` and Rank-One Operators -/

section WeightedHardyBerezin

variable {β : ℕ → ℝ} [Complex.IsDiscWeight β]

/-- Berezin transform of `T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β`, matching
`⟪k̂_λ, T k̂_λ⟫_ℂ` on `Metric.ball (0 : ℂ) 1` and `0` outside. -/
def berezinTransform
    (T : Complex.WeightedHardySpace β →L[ℂ] Complex.WeightedHardySpace β) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ ball (0 : ℂ) 1 then
    ⟪NormedSpace.normalize (Complex.WeightedHardySpace.reproducingKernel β hz),
      T (NormedSpace.normalize (Complex.WeightedHardySpace.reproducingKernel β hz))⟫_ℂ
  else 0

theorem berezinTransform_def
    (T : Complex.WeightedHardySpace β →L[ℂ] Complex.WeightedHardySpace β) (z : ℂ) :
    berezinTransform T z = by
      classical
      exact if hz : z ∈ ball (0 : ℂ) 1 then
        ⟪NormedSpace.normalize (Complex.WeightedHardySpace.reproducingKernel β hz),
          T (NormedSpace.normalize (Complex.WeightedHardySpace.reproducingKernel β hz))⟫_ℂ
      else 0 := by rfl

@[simp, grind =]
theorem berezinTransform_apply_of_mem_ball
    (T : Complex.WeightedHardySpace β →L[ℂ] Complex.WeightedHardySpace β)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    berezinTransform T z =
      ⟪NormedSpace.normalize (Complex.WeightedHardySpace.reproducingKernel β hz),
        T (NormedSpace.normalize (Complex.WeightedHardySpace.reproducingKernel β hz))⟫_ℂ := by
  classical
  rw [berezinTransform_def]; simp [hz]

@[simp]
theorem berezinTransform_apply_of_notMem_ball
    (T : Complex.WeightedHardySpace β →L[ℂ] Complex.WeightedHardySpace β)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    berezinTransform T z = 0 := by
  classical
  rw [berezinTransform_def]; simp [hz]

/-- Berezin range `Ber(T)` on `WeightedHardySpace β` over the open unit disc `ball (0 : ℂ) 1`. -/
def berezinRange
    (T : Complex.WeightedHardySpace β →L[ℂ] Complex.WeightedHardySpace β) : Set ℂ :=
  berezinTransform T '' ball (0 : ℂ) 1

theorem berezinRange_def
    (T : Complex.WeightedHardySpace β →L[ℂ] Complex.WeightedHardySpace β) :
    berezinRange T = berezinTransform T '' ball (0 : ℂ) 1 := by rfl

@[simp, grind =]
theorem mem_berezinRange_iff
    {T : Complex.WeightedHardySpace β →L[ℂ] Complex.WeightedHardySpace β} {w : ℂ} :
    w ∈ berezinRange T ↔ ∃ z ∈ ball (0 : ℂ) 1, berezinTransform T z = w := by rfl

/-- Berezin radius `ber(T)` on `WeightedHardySpace β`. -/
def berezinRadius
    (T : Complex.WeightedHardySpace β →L[ℂ] Complex.WeightedHardySpace β) : ℝ :=
  sSup (norm '' berezinRange T)

theorem berezinRadius_def
    (T : Complex.WeightedHardySpace β →L[ℂ] Complex.WeightedHardySpace β) :
    berezinRadius T = sSup (norm '' berezinRange T) := by rfl

theorem berezinTransform_eq_rkhsBerezinTransform
    (T : Complex.WeightedHardySpace β →L[ℂ] Complex.WeightedHardySpace β)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    berezinTransform T z =
      @rkhsBerezinTransform ℂ (Complex.WeightedHardySpace β) _ _ _
        (Complex.WeightedHardySpace.rkhs β) T z := by
  rw [berezinTransform_apply_of_mem_ball T hz, rkhsBerezinTransform_def]
  rw [@Complex.WeightedHardySpace.kerFun_eq_reproducingKernel β _ z hz]

theorem berezinRange_eq_rkhsBerezinRangeOn
    (T : Complex.WeightedHardySpace β →L[ℂ] Complex.WeightedHardySpace β) :
    berezinRange T =
      @rkhsBerezinRangeOn ℂ (Complex.WeightedHardySpace β) _ _ _
        (Complex.WeightedHardySpace.rkhs β) T (ball (0 : ℂ) 1) := by
  refine Set.ext fun w ↦ ?_
  simp only [mem_berezinRange_iff, rkhsBerezinRangeOn_def, Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, (berezinTransform_eq_rkhsBerezinTransform T hz).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, berezinTransform_eq_rkhsBerezinTransform T hz⟩

theorem berezinRadius_eq_rkhsBerezinRadiusOn
    (T : Complex.WeightedHardySpace β →L[ℂ] Complex.WeightedHardySpace β) :
    berezinRadius T =
      @rkhsBerezinRadiusOn ℂ (Complex.WeightedHardySpace β) _ _ _
        (Complex.WeightedHardySpace.rkhs β) T (ball (0 : ℂ) 1) := by
  rw [berezinRadius_def, rkhsBerezinRadiusOn_def, berezinRange_eq_rkhsBerezinRangeOn]

theorem berezinRange_nonempty
    (T : Complex.WeightedHardySpace β →L[ℂ] Complex.WeightedHardySpace β) :
    (berezinRange T).Nonempty :=
  ⟨berezinTransform T 0, ⟨0, mem_ball_self zero_lt_one, rfl⟩⟩

theorem berezinRange_subset_numericalRange
    (T : Complex.WeightedHardySpace β →L[ℂ] Complex.WeightedHardySpace β) :
    berezinRange T ⊆ T.numericalRange := by
  rintro _ ⟨z, hz, rfl⟩
  rw [berezinTransform_apply_of_mem_ball T hz]
  exact T.inner_apply_self_mem_numericalRange
    (NormedSpace.norm_normalize (Complex.WeightedHardySpace.reproducingKernel_ne_zero β hz))

theorem berezinRadius_le_numericalRadius
    (T : Complex.WeightedHardySpace β →L[ℂ] Complex.WeightedHardySpace β) :
    berezinRadius T ≤ T.numericalRadius :=
  csSup_le_csSup T.bddAbove_norm_image_numericalRange
    ((berezinRange_nonempty T).image norm)
    (Set.image_mono (berezinRange_subset_numericalRange T))

theorem berezinRadius_le_opNorm
    (T : Complex.WeightedHardySpace β →L[ℂ] Complex.WeightedHardySpace β) :
    berezinRadius T ≤ ‖T‖ :=
  (berezinRadius_le_numericalRadius T).trans T.numericalRadius_le_opNorm

theorem continuousOn_berezinTransform
    (T : Complex.WeightedHardySpace β →L[ℂ] Complex.WeightedHardySpace β) :
    ContinuousOn (berezinTransform T) (ball (0 : ℂ) 1) := by
  have hk_cont : Continuous fun z : ball (0 : ℂ) 1 ↦
      Complex.WeightedHardySpace.reproducingKernel β z.2 :=
    Complex.WeightedHardySpace.continuous_reproducingKernel
  have hkhat_cont : Continuous fun z : ball (0 : ℂ) 1 ↦
      NormedSpace.normalize (Complex.WeightedHardySpace.reproducingKernel β z.2) := by
    have hfun : (fun z : ball (0 : ℂ) 1 ↦
        NormedSpace.normalize (Complex.WeightedHardySpace.reproducingKernel β z.2)) =
        fun z : ball (0 : ℂ) 1 ↦
          ((‖Complex.WeightedHardySpace.reproducingKernel β z.2‖⁻¹ : ℝ) : ℂ) •
            Complex.WeightedHardySpace.reproducingKernel β z.2 := by
      funext z
      dsimp only [NormedSpace.normalize]
      rw [← Complex.coe_smul]
    rw [hfun]
    refine (Complex.continuous_ofReal.comp
      ((Continuous.norm hk_cont).inv₀ fun z ↦ norm_ne_zero_iff.mpr
        (Complex.WeightedHardySpace.reproducingKernel_ne_zero β z.2))).smul hk_cont
  have hsub : Continuous fun z : ball (0 : ℂ) 1 ↦ berezinTransform T z := by
    have hfun : (fun z : ball (0 : ℂ) 1 ↦ berezinTransform T z) =
        fun z : ball (0 : ℂ) 1 ↦
          ⟪NormedSpace.normalize (Complex.WeightedHardySpace.reproducingKernel β z.2),
            T (NormedSpace.normalize (Complex.WeightedHardySpace.reproducingKernel β z.2))⟫_ℂ :=
      funext fun z ↦ berezinTransform_apply_of_mem_ball T z.2
    rw [hfun]
    exact Continuous.inner hkhat_cont (T.continuous.comp hkhat_cont)
  exact continuousOn_iff_continuous_domRestrict.mpr hsub

theorem isConnected_berezinRange
    (T : Complex.WeightedHardySpace β →L[ℂ] Complex.WeightedHardySpace β) :
    IsConnected (berezinRange T) :=
  ((convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.mpr one_pos)).image
    (berezinTransform T) (continuousOn_berezinTransform T)

/-- Rank-one bounded linear operator $f \mapsto \langle f, g \rangle h = \text{⟪g, f⟫\_ℂ} • h$ on
`WeightedHardySpace β`. -/
def rankOneOp (g h : Complex.WeightedHardySpace β) :
    Complex.WeightedHardySpace β →L[ℂ] Complex.WeightedHardySpace β :=
  (InnerProductSpace.toDual ℂ (Complex.WeightedHardySpace β) g).smulRight h

theorem rankOneOp_def (g h : Complex.WeightedHardySpace β) :
    rankOneOp g h =
      (InnerProductSpace.toDual ℂ (Complex.WeightedHardySpace β) g).smulRight h := by rfl

@[simp, grind =]
theorem rankOneOp_apply (g h f : Complex.WeightedHardySpace β) :
    rankOneOp g h f = ⟪g, f⟫_ℂ • h := by rfl

theorem adjoint_rankOneOp (g h : Complex.WeightedHardySpace β) :
    (rankOneOp g h).adjoint = rankOneOp h g := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, rankOneOp_apply, rankOneOp_apply, inner_smul_left,
    inner_smul_right, mul_comm, inner_conj_symm]

theorem opNorm_rankOneOp (g h : Complex.WeightedHardySpace β) :
    ‖rankOneOp g h‖ = ‖g‖ * ‖h‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg g) (norm_nonneg h))
      fun f ↦ ?_
    rw [rankOneOp_apply, norm_smul]
    calc
      ‖⟪g, f⟫_ℂ‖ * ‖h‖ ≤ (‖g‖ * ‖f‖) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm g f) (norm_nonneg h)
      _ = ‖g‖ * ‖h‖ * ‖f‖ := by ring
  · by_cases hg : g = 0
    · simp [hg]
    · have hval : ‖rankOneOp g h g‖ = ‖g‖ ^ 2 * ‖h‖ := by
        rw [rankOneOp_apply, norm_smul, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow, Complex.norm_of_nonneg (sq_nonneg _)]
      have hle : ‖g‖ ^ 2 * ‖h‖ ≤ ‖rankOneOp g h‖ * ‖g‖ := by
        rw [← hval]; exact (rankOneOp g h).le_opNorm g
      have hpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
      nlinarith

theorem berezinTransform_rankOneOp (g h : Complex.WeightedHardySpace β)
    {lam : ℂ} (hlam : lam ∈ ball (0 : ℂ) 1) :
    berezinTransform (rankOneOp g h) lam =
      ((‖Complex.WeightedHardySpace.reproducingKernel β hlam‖ ^ 2 : ℝ)⁻¹ : ℂ) *
        (starRingEnd ℂ (g lam) * h lam) := by
  let k := Complex.WeightedHardySpace.reproducingKernel β hlam
  have hkn : NormedSpace.normalize k = ((‖k‖⁻¹ : ℝ) : ℂ) • k := by
    dsimp only [NormedSpace.normalize]
    rw [← Complex.coe_smul]
  rw [berezinTransform_apply_of_mem_ball _ hlam]
  change ⟪NormedSpace.normalize k, rankOneOp g h (NormedSpace.normalize k)⟫_ℂ = _
  rw [rankOneOp_apply, hkn, inner_smul_left, inner_smul_right, inner_smul_right,
    Complex.conj_ofReal, Complex.WeightedHardySpace.inner_reproducingKernel_right β hlam g,
    Complex.WeightedHardySpace.inner_reproducingKernel_left β hlam h]
  have hinv : ((‖k‖⁻¹ : ℝ) : ℂ) * ((‖k‖⁻¹ : ℝ) : ℂ) = ((‖k‖ ^ 2 : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, ← sq, Complex.ofReal_inv]
  calc
    ((‖k‖⁻¹ : ℝ) : ℂ) * (((‖k‖⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (g lam) * h lam)
        = (((‖k‖⁻¹ : ℝ) : ℂ) * ((‖k‖⁻¹ : ℝ) : ℂ)) * (starRingEnd ℂ (g lam) * h lam) := by ring
    _ = ((‖k‖ ^ 2 : ℝ)⁻¹ : ℂ) * (starRingEnd ℂ (g lam) * h lam) := by rw [hinv]

/-- Explicit Berezin transform formula for rank-one operators on $\mathcal{H}_\gamma(\mathbb{D})$:
$\widetilde{T}(\lambda) = (1 - |\lambda|^2)^\gamma \overline{g(\lambda)} h(\lambda)$. -/
theorem berezinTransform_rankOneOp_hγWeight {γ : ℝ} (hγ : 0 < γ)
    (g h : Complex.WeightedHardySpace (hγWeight γ)) {lam : ℂ} (hlam : lam ∈ ball (0 : ℂ) 1) :
    berezinTransform (rankOneOp g h) lam =
      (((1 - ‖lam‖ ^ 2) ^ γ : ℝ) : ℂ) * (starRingEnd ℂ (g lam) * h lam) := by
  rw [berezinTransform_rankOneOp g h hlam, ← Complex.ofReal_inv,
    inv_norm_reproducingKernel_hγWeight_sq hγ hlam]

end WeightedHardyBerezin

/-! ### Section 4: Hardy ($\gamma = 1$) and Bergman ($\gamma = 2$) Bridges and Non-Vacuity -/

section CanonicalBridges

private def hγOneToWeightOne :
    Complex.WeightedHardySpace (hγWeight 1) ≃ₗᵢ[ℂ]
      Complex.WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ)) where
  toFun f := ⟨f.toFun, f.coeff, by simpa [hγWeight_one] using f.summable_norm_sq_mul, f.toFun_eq'⟩
  invFun g := ⟨g.toFun, g.coeff, by simpa [hγWeight_one] using g.summable_norm_sq_mul, g.toFun_eq'⟩
  left_inv f := Complex.WeightedHardySpace.ext_coeff fun _ ↦ rfl
  right_inv g := Complex.WeightedHardySpace.ext_coeff fun _ ↦ rfl
  map_add' _ _ := Complex.WeightedHardySpace.ext_coeff fun _ ↦ rfl
  map_smul' _ _ := Complex.WeightedHardySpace.ext_coeff fun _ ↦ rfl
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Complex.WeightedHardySpace.norm_sq_eq_tsum, Complex.WeightedHardySpace.norm_sq_eq_tsum]
    exact tsum_congr fun n ↦ by simp [hγWeight_one]

/-- Linear isometric equivalence identifying $\mathcal{H}_1(\mathbb{D})$ with the canonical
Hardy space `TauCeti.HardySpace`. -/
def hγOneEquiv :
    Complex.WeightedHardySpace (hγWeight 1) ≃ₗᵢ[ℂ] TauCeti.HardySpace :=
  hγOneToWeightOne.trans Complex.WeightedHardySpace.hardySpaceIso

@[simp, grind =]
theorem hγOneEquiv_apply_diskFunction (f : Complex.WeightedHardySpace (hγWeight 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (hγOneEquiv f).diskFunction z = f z := by
  change (Complex.WeightedHardySpace.hardySpaceIso (hγOneToWeightOne f)).diskFunction z = f z
  rw [Complex.WeightedHardySpace.diskFunction_hardySpaceIso_of_mem _ hz]
  rfl

private def hγTwoToBergmanWeight :
    Complex.WeightedHardySpace (hγWeight 2) ≃ₗᵢ[ℂ]
      Complex.WeightedHardySpace (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) where
  toFun f := ⟨f.toFun, f.coeff, by simpa [hγWeight_two] using f.summable_norm_sq_mul, f.toFun_eq'⟩
  invFun g := ⟨g.toFun, g.coeff, by simpa [hγWeight_two] using g.summable_norm_sq_mul, g.toFun_eq'⟩
  left_inv f := Complex.WeightedHardySpace.ext_coeff fun _ ↦ rfl
  right_inv g := Complex.WeightedHardySpace.ext_coeff fun _ ↦ rfl
  map_add' _ _ := Complex.WeightedHardySpace.ext_coeff fun _ ↦ rfl
  map_smul' _ _ := Complex.WeightedHardySpace.ext_coeff fun _ ↦ rfl
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Complex.WeightedHardySpace.norm_sq_eq_tsum, Complex.WeightedHardySpace.norm_sq_eq_tsum]
    exact tsum_congr fun n ↦ by simp [hγWeight_two]

/-- Linear isometric equivalence identifying $\mathcal{H}_2(\mathbb{D})$ with the canonical
Bergman space `Complex.DiskBergmanSpace 2`. -/
def hγTwoEquiv :
    Complex.WeightedHardySpace (hγWeight 2) ≃ₗᵢ[ℂ] Complex.DiskBergmanSpace 2 :=
  hγTwoToBergmanWeight.trans Complex.WeightedHardySpace.diskBergmanTwoEquiv.symm

@[simp, grind =]
theorem hγTwoEquiv_apply (f : Complex.WeightedHardySpace (hγWeight 2)) (z : ℂ) :
    hγTwoEquiv f z = f z := by
  change (Complex.WeightedHardySpace.diskBergmanTwoEquiv.symm (hγTwoToBergmanWeight f)) z = f z
  rw [Complex.WeightedHardySpace.diskBergmanTwoEquiv_symm_apply_fun]
  rfl

theorem berezinRange_hγOneEquiv_conj
    (T : Complex.WeightedHardySpace (hγWeight 1) →L[ℂ] Complex.WeightedHardySpace (hγWeight 1)) :
    TauCeti.HardySpace.berezinRange
        ((hγOneEquiv : Complex.WeightedHardySpace (hγWeight 1) →L[ℂ] TauCeti.HardySpace) ∘L T ∘L
          (hγOneEquiv.symm : TauCeti.HardySpace →L[ℂ] Complex.WeightedHardySpace (hγWeight 1))) =
      berezinRange T := by
  have hk_eq : ∀ {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1),
      hγOneEquiv (Complex.WeightedHardySpace.reproducingKernel (hγWeight 1) hz) =
        TauCeti.HardySpace.reproducingKernel ⟨z, hz⟩ := fun {z} hz ↦ by
    refine ext_inner_right ℂ fun x ↦ ?_
    have hinner :
        ⟪hγOneEquiv (Complex.WeightedHardySpace.reproducingKernel (hγWeight 1) hz), x⟫_ℂ =
          ⟪Complex.WeightedHardySpace.reproducingKernel (hγWeight 1) hz,
            hγOneEquiv.symm x⟫_ℂ := by
      have hmap := hγOneEquiv.inner_map_map
        (Complex.WeightedHardySpace.reproducingKernel (hγWeight 1) hz) (hγOneEquiv.symm x)
      simpa using hmap
    rw [hinner, Complex.WeightedHardySpace.inner_reproducingKernel_left,
      TauCeti.HardySpace.inner_reproducingKernel]
    have hx_eq : hγOneEquiv (hγOneEquiv.symm x) = x := hγOneEquiv.apply_symm_apply x
    rw [← hγOneEquiv_apply_diskFunction (hγOneEquiv.symm x) hz, hx_eq]
  refine Set.ext fun w ↦ ?_
  simp only [TauCeti.HardySpace.mem_berezinRange_iff, mem_berezinRange_iff]
  refine exists_congr fun z ↦ and_congr_right fun hz ↦ ?_
  rw [TauCeti.HardySpace.berezinTransform_apply_of_mem_ball _ hz,
    berezinTransform_apply_of_mem_ball T hz, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  have hnorm_ker :
      (hγOneEquiv.symm : TauCeti.HardySpace →L[ℂ] Complex.WeightedHardySpace (hγWeight 1))
          (NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel ⟨z, hz⟩)) =
        NormedSpace.normalize (Complex.WeightedHardySpace.reproducingKernel (hγWeight 1) hz) := by
    rw [← hk_eq hz]
    dsimp only [NormedSpace.normalize]
    rw [← IsScalarTower.algebraMap_smul ℂ, Complex.coe_algebraMap, ← Complex.coe_smul,
      hγOneEquiv.norm_map, map_smul]
    congr 1
    exact hγOneEquiv.symm_apply_apply _
  have hadj : ⟪NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel ⟨z, hz⟩),
      hγOneEquiv (T (NormedSpace.normalize
        (Complex.WeightedHardySpace.reproducingKernel (hγWeight 1) hz)))⟫_ℂ =
      ⟪NormedSpace.normalize (Complex.WeightedHardySpace.reproducingKernel (hγWeight 1) hz),
        T (NormedSpace.normalize
          (Complex.WeightedHardySpace.reproducingKernel (hγWeight 1) hz))⟫_ℂ := by
    rw [← hk_eq hz]
    dsimp only [NormedSpace.normalize]
    rw [← IsScalarTower.algebraMap_smul ℂ, Complex.coe_algebraMap, ← Complex.coe_smul,
      inner_smul_left, inner_smul_left, hγOneEquiv.norm_map, hγOneEquiv.inner_map_map]
  rw [hnorm_ker]
  exact eq_iff_iff.mp (congrArg (· = w) hadj)

/-- Non-vacuity witness confirming nontriviality of $\mathcal{H}_\gamma(\mathbb{D})$ and distinct
Berezin ranges for `0`, `id`, and a rank-one monomial operator for every `γ > 0`. -/
theorem nonvacuity_witness_hγSpace {γ : ℝ} (hγ : 0 < γ) :
    Nontrivial (Complex.WeightedHardySpace (hγWeight γ)) ∧
      berezinRange (ContinuousLinearMap.id ℂ (Complex.WeightedHardySpace (hγWeight γ))) = {1} ∧
      berezinRange (rankOneOp (Complex.WeightedHardySpace.monomial (hγWeight γ) 1)
        (Complex.WeightedHardySpace.monomial (hγWeight γ) 1)) ≠ {1} := by
  refine ⟨inferInstance, ?_, ?_⟩
  · refine Set.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨berezinRange_nonempty _, fun w hw ↦ ?_⟩
    obtain ⟨z, hz, rfl⟩ := mem_berezinRange_iff.mp hw
    rw [berezinTransform_apply_of_mem_ball _ hz, ContinuousLinearMap.id_apply,
      inner_self_eq_norm_sq_to_K,
      NormedSpace.norm_normalize (Complex.WeightedHardySpace.reproducingKernel_ne_zero _ hz)]
    simp
  · intro heq
    have h0 : (0 : ℂ) ∈ berezinRange
        (rankOneOp (Complex.WeightedHardySpace.monomial (hγWeight γ) 1)
          (Complex.WeightedHardySpace.monomial (hγWeight γ) 1)) := by
      refine mem_berezinRange_iff.mpr ⟨0, mem_ball_self zero_lt_one, ?_⟩
      rw [berezinTransform_rankOneOp_hγWeight hγ _ _ (mem_ball_self zero_lt_one)]
      simp [Complex.WeightedHardySpace.monomial_apply_of_mem _ 1 (mem_ball_self zero_lt_one)]
    rw [heq, Set.mem_singleton_iff] at h0
    norm_num at h0

end CanonicalBridges

end Papers.arxiv_2505_24495
