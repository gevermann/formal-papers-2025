module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Dubovets'ka, Mykhailo Moklyachuk,
   "Minimax Estimation Problem for Periodically Correlated Stochastic Processes",
   arXiv:2510.14033, https://arxiv.org/abs/2510.14033. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Period-Interval Fourier Basis and Vector-Valued Parseval Identity

This module establishes the bijection $\mathbb{N} \simeq \mathbb{Z}$ indexing the circle Fourier
basis $\{\tilde{e}_k\}_{k=1}^\infty$ on $[0, T)$ used by Dubovets'ka and Moklyachuk
(`arXiv:2510.14033`), defines the period Hilbert space $L_2([0, T); H)$ for
$H = L_2(\Omega, \mathcal{F}, \mathbb{P})$, and proves the $H$-valued Parseval identity and
Fourier series convergence in $L_2([0, T); H)$.

## Main declarations

- `Papers.arxiv_2510_14033.paperFreq`, `Papers.arxiv_2510_14033.paperSwap`: the bijection
  $\mathbb{N} \simeq \mathbb{Z}$ sending $n \mapsto (-1)^{n+1} \lfloor (n+1)/2 \rfloor$ and the
  $(2k \leftrightarrow 2k+1)$ conjugation swap.
- `Papers.arxiv_2510_14033.ProbL2`, `Papers.arxiv_2510_14033.PeriodL2`: the Hilbert spaces
  $H = L_2(\Omega, \mathcal{F}, \mathbb{P})$ and $L_2([0, T); H)$.
- `Papers.arxiv_2510_14033.pcComponentFun`, `Papers.arxiv_2510_14033.pcComponentL2`,
  `Papers.arxiv_2510_14033.scalarComponentFun`: Fourier component projections on $[0, T)$.
- `Papers.arxiv_2510_14033.tendsto_fourierPartialSum`,
  `Papers.arxiv_2510_14033.inner_periodL2_eq_tsum_pcComponentL2`,
  `Papers.arxiv_2510_14033.norm_sq_periodL2_eq_tsum_pcComponentL2`: $L_2([0, T); H)$ Fourier
  convergence and vector-valued Parseval identities.

## Source correspondence

Corresponds to `New-ArXiv-MinimaxEstimation.tex`
(`arXiv:2510.14033`), Section 2, lines 113–126 (orthonormal basis $\{\tilde{e}_k\}_{k=1}^\infty$
on $[0, T)$ and Fourier expansion of period slices $\zeta_j$).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal Real Interval
open MeasureTheory Filter Topology

namespace Papers.arxiv_2510_14033

section FrequencyBijection

/-- The paper's frequency sequence $m(n) = (-1)^{n+1} \lfloor (n+1)/2 \rfloor \in \mathbb{Z}$
for $n \in \mathbb{N}$ (corresponding to $k = n + 1 \ge 1$). -/
def paperFreqFun (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ (n + 1) * Int.ofNat ((n + 1) / 2)

/-- Inverse map $\mathbb{Z} \to \mathbb{N}$ for `paperFreqFun`. -/
def paperFreqInvFun (m : ℤ) : ℕ :=
  if 0 ≤ m then (if m = 0 then 0 else 2 * m.natAbs - 1) else 2 * m.natAbs

lemma paperFreqInvFun_paperFreqFun (n : ℕ) : paperFreqInvFun (paperFreqFun n) = n := by
  dsimp [paperFreqFun, paperFreqInvFun]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [hodd.neg_one_pow]
    rcases k with _ | k
    · simp
    · push_cast
      have hneg : ¬ (0 : ℤ) ≤ -1 * ((2 * ((k : ℤ) + 1) + 1) / 2) := by omega
      rw [ite_eq_right hneg]
      have habs : (-1 * ((2 * ((k : ℤ) + 1) + 1) / 2)).natAbs = k + 1 := by
        have heq : -1 * ((2 * ((k : ℤ) + 1) + 1) / 2) = -((k + 1 : ℕ) : ℤ) := by omega
        rw [heq, Int.natAbs_neg, Int.natAbs_natCast]
      omega
  · have heven : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
    rw [heven.neg_one_pow]
    push_cast
    have hpos : (0 : ℤ) ≤ 1 * ((2 * (k : ℤ) + 1 + 1) / 2) := by omega
    have hne : (1 : ℤ) * ((2 * (k : ℤ) + 1 + 1) / 2) ≠ 0 := by omega
    rw [ite_eq_left hpos, ite_eq_right hne]
    have habs : (1 * ((2 * (k : ℤ) + 1 + 1) / 2)).natAbs = k + 1 := by
      have heq : 1 * ((2 * (k : ℤ) + 1 + 1) / 2) = ((k + 1 : ℕ) : ℤ) := by omega
      rw [heq, Int.natAbs_natCast]
    omega

lemma paperFreqFun_paperFreqInvFun (m : ℤ) : paperFreqFun (paperFreqInvFun m) = m := by
  dsimp [paperFreqFun, paperFreqInvFun]
  split_ifs with hm0 hm1
  · subst hm1; simp
  · have hnat : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm1
    have heven : Even (2 * m.natAbs - 1 + 1) := ⟨m.natAbs, by omega⟩
    rw [heven.neg_one_pow]
    have habs : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm0
    omega
  · have hneg : m < 0 := not_le.mp hm0
    have hodd : Odd (2 * m.natAbs + 1) := ⟨m.natAbs, rfl⟩
    rw [hodd.neg_one_pow]
    have habs : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos hneg.le
    omega

/-- The paper's bijection $\mathbb{N} \simeq \mathbb{Z}$ sending $n$ to
$(-1)^{n+1} \lfloor (n+1)/2 \rfloor$. -/
def paperFreq : ℕ ≃ ℤ where
  toFun := paperFreqFun
  invFun := paperFreqInvFun
  left_inv := paperFreqInvFun_paperFreqFun
  right_inv := paperFreqFun_paperFreqInvFun

/-- The $(2k \leftrightarrow 2k+1)$ conjugation permutation on $\mathbb{N}$ ($0$-indexed:
$0 \mapsto 0$, $2m+1 \leftrightarrow 2m+2$). -/
def paperSwapFun (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n % 2 = 1 then n + 1 else n - 1

lemma paperSwapFun_involutive (n : ℕ) : paperSwapFun (paperSwapFun n) = n := by
  dsimp [paperSwapFun]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · have hne1 : ¬ n % 2 = 1 := by omega
      rw [ite_eq_right hn0, ite_eq_right hne1]
      have hn1_ne0 : n - 1 ≠ 0 := by omega
      have hn1_mod : (n - 1) % 2 = 1 := by omega
      rw [ite_eq_right hn1_ne0, ite_eq_left hn1_mod]
      omega
    · rw [ite_eq_right hn0, ite_eq_left hmod]
      have hn1_ne0 : n + 1 ≠ 0 := by omega
      have hn1_mod : ¬ (n + 1) % 2 = 1 := by omega
      rw [ite_eq_right hn1_ne0, ite_eq_right hn1_mod]
      omega

/-- The involutive bijection $\mathbb{N} \simeq \mathbb{N}$ negating `paperFreq`. -/
def paperSwap : ℕ ≃ ℕ where
  toFun := paperSwapFun
  invFun := paperSwapFun
  left_inv := paperSwapFun_involutive
  right_inv := paperSwapFun_involutive

@[simp]
lemma paperSwap_zero : paperSwap 0 = 0 :=
  rfl

lemma paperFreq_paperSwap (n : ℕ) : paperFreq (paperSwap n) = -paperFreq n := by
  change paperFreqFun (paperSwapFun n) = -paperFreqFun n
  dsimp [paperFreqFun, paperSwapFun]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases k with _ | k
    · simp
    · have hne : 2 * (k + 1) ≠ 0 := by omega
      have hmod : ¬ (2 * (k + 1)) % 2 = 1 := by omega
      rw [ite_eq_right hne, ite_eq_right hmod]
      have he1 : Even (2 * (k + 1) - 1 + 1) := ⟨k + 1, by omega⟩
      have ho2 : Odd (2 * (k + 1) + 1) := ⟨k + 1, rfl⟩
      rw [he1.neg_one_pow, ho2.neg_one_pow]
      omega
  · have hne : 2 * k + 1 ≠ 0 := by omega
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    rw [ite_eq_right hne, ite_eq_left hmod]
    have ho1 : Odd (2 * k + 1 + 1 + 1) := ⟨k + 1, by omega⟩
    have he2 : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
    rw [ho1.neg_one_pow, he2.neg_one_pow]
    omega

end FrequencyBijection

section PeriodSpace

variable {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)

/-- The Hilbert space $H = L_2(\Omega, \mathcal{F}, \mathbb{P})$. -/
abbrev ProbL2 : Type _ := Lp ℂ 2 ℙ

/-- Restricted Lebesgue measure on $(0, T]$ for period $T > 0$. -/
noncomputable def periodMeasure (T : ℝ) : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) T)

instance isFiniteMeasure_periodMeasure (T : ℝ) : IsFiniteMeasure (periodMeasure T) := by
  rw [periodMeasure]
  infer_instance

/-- The period Hilbert space $L_2([0, T); H)$ of square-integrable $H$-valued functions on
$(0, T]$. -/
abbrev PeriodL2 (T : ℝ) : Type _ := Lp (ProbL2 ℙ) 2 (periodMeasure T)

/-- Helper: every continuous function `ℝ → E` belongs to `MemLp f 2 (periodMeasure T)`. -/
lemma continuous_memLp_periodMeasure {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {f : ℝ → E} (hf : Continuous f) :
    MemLp f 2 (periodMeasure T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hae : ∀ᵐ u ∂periodMeasure T, ‖f u‖ ≤ C := by
    rw [periodMeasure, ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun u hu ↦ hC u (Set.Ioc_subset_Icc_self hu)
  refine (eLpNorm_le_of_ae_bound hf.aestronglyMeasurable hae).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (measure_ne_top (periodMeasure T) Set.univ)) ENNReal.ofReal_lt_top

/-- The $n$-th Fourier component on $[0, T)$ of a function $f : \mathbb{R} \to H$ relative to
$\tilde{e}_{n+1}(u) = T^{-1/2} e^{2\pi i m(n) u / T}$:
$$c_n(f) = T^{-1/2} \int_0^T \overline{\tilde{e}_{n+1}(u)} f(u) \, du.$$ -/
noncomputable def pcComponentFun (T : ℝ) (f : ℝ → ProbL2 ℙ) (n : ℕ) : ProbL2 ℙ :=
  ((T ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
    ∫ u in (0 : ℝ)..T, star (fourier (paperFreq n) (u : AddCircle T)) • f u

lemma pcComponentFun_def (T : ℝ) (f : ℝ → ProbL2 ℙ) (n : ℕ) :
    pcComponentFun ℙ T f n =
      ((T ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
        ∫ u in (0 : ℝ)..T, star (fourier (paperFreq n) (u : AddCircle T)) • f u := rfl

/-- The $n$-th Fourier component on $[0, T)$ of an element $X \in L_2([0, T); H)$. -/
noncomputable def pcComponentL2 (T : ℝ) (X : PeriodL2 ℙ T) (n : ℕ) : ProbL2 ℙ :=
  pcComponentFun ℙ T (X : ℝ → ProbL2 ℙ) n

lemma pcComponentL2_def (T : ℝ) (X : PeriodL2 ℙ T) (n : ℕ) :
    pcComponentL2 ℙ T X n = pcComponentFun ℙ T (X : ℝ → ProbL2 ℙ) n := rfl

/-- Scalar Fourier component $a_n(\varphi) = T^{-1/2} \int_0^T \overline{e^{2\pi i m(n) u / T}}
\varphi(u) \, du$ of a scalar function $\varphi : \mathbb{R} \to \mathbb{C}$ on $[0, T)$. -/
noncomputable def scalarComponentFun (T : ℝ) (φ : ℝ → ℂ) (n : ℕ) : ℂ :=
  ((T ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    ∫ u in (0 : ℝ)..T, star (fourier (paperFreq n) (u : AddCircle T)) * φ u

lemma scalarComponentFun_def (T : ℝ) (φ : ℝ → ℂ) (n : ℕ) :
    scalarComponentFun T φ n =
      ((T ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ u in (0 : ℝ)..T, star (fourier (paperFreq n) (u : AddCircle T)) * φ u := rfl

lemma pcComponentFun_eq_fourierCoeffOn {T : ℝ} (hT : 0 < T) (f : ℝ → ProbL2 ℙ) (n : ℕ) :
    pcComponentFun ℙ T f n =
      ((T ^ (1 / 2 : ℝ) : ℝ) : ℂ) • fourierCoeffOn hT f (paperFreq n) := by
  rw [pcComponentFun, fourierCoeffOn_eq_integral (a := 0) (b := T)]
  simp only [sub_zero, fourier_neg, RCLike.star_def, ← IsScalarTower.algebraMap_smul ℂ (1 / T),
    Complex.coe_algebraMap, smul_smul, ← Complex.ofReal_mul]
  have hpow : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) * (1 / T) := by
    have h1T : (1 / T : ℝ) = T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    rw [h1T, ← Real.rpow_add hT]
    norm_num
  rw [hpow]
  congr 1
  exact intervalIntegral.integral_congr fun u _ ↦ by simp

lemma scalarComponentFun_eq_fourierCoeffOn {T : ℝ} (hT : 0 < T) (φ : ℝ → ℂ) (n : ℕ) :
    scalarComponentFun T φ n =
      ((T ^ (1 / 2 : ℝ) : ℝ) : ℂ) * fourierCoeffOn hT φ (paperFreq n) := by
  rw [scalarComponentFun, fourierCoeffOn_eq_integral (a := 0) (b := T)]
  simp only [sub_zero, fourier_neg, RCLike.star_def, smul_eq_mul, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul]
  have hpow : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) * (1 / T) := by
    have h1T : (1 / T : ℝ) = T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    rw [h1T, ← Real.rpow_add hT]
    norm_num
  rw [hpow]
  congr 1
  exact intervalIntegral.integral_congr fun u _ ↦ by simp

lemma pcComponentFun_congr_ae {T : ℝ} (hT : 0 < T) {f g : ℝ → ProbL2 ℙ}
    (h : f =ᵐ[periodMeasure T] g) (n : ℕ) :
    pcComponentFun ℙ T f n = pcComponentFun ℙ T g n := by
  rw [pcComponentFun_eq_fourierCoeffOn ℙ hT f n, pcComponentFun_eq_fourierCoeffOn ℙ hT g n,
    congrFun (fourierCoeffOn_congr_ae hT h) (paperFreq n)]

lemma integrableOn_fourier_smul {T : ℝ} (hT : 0 < T) (X : PeriodL2 ℙ T) (m : ℤ) :
    IntervalIntegrable
      (fun u : ℝ ↦ star (fourier m (u : AddCircle T)) • (X : ℝ → ProbL2 ℙ) u)
      volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
  have hX : Integrable (X : ℝ → ProbL2 ℙ) (volume.restrict (Set.Ioc 0 T)) :=
    (Lp.memLp X).integrable one_le_two
  have hcont : Continuous (fun u : ℝ ↦ star (fourier m (u : AddCircle T))) :=
    continuous_star.comp ((fourier m).continuous.comp (AddCircle.continuous_mk' T))
  refine hX.bdd_smul 1 hcont.aestronglyMeasurable.restrict (ae_of_all _ fun u ↦ ?_)
  rw [norm_star, fourier_apply, Circle.norm_coe]

/-- The $n$-th normalized Fourier mode $\tilde{e}_{n+1}(u) v$ in $L_2([0, T); H)$. -/
noncomputable def fourierModeLp {T : ℝ} (n : ℕ) (v : ProbL2 ℙ) : PeriodL2 ℙ T :=
  MemLp.toLp
    (fun u : ℝ ↦ (((T ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      fourier (paperFreq n) (u : AddCircle T)) • v)
    (continuous_memLp_periodMeasure
      ((continuous_const.mul ((fourier (paperFreq n)).continuous.comp
        (AddCircle.continuous_mk' T))).smul continuous_const))

lemma fourierModeLp_coeFn {T : ℝ} (n : ℕ) (v : ProbL2 ℙ) :
    (fourierModeLp ℙ (T := T) n v : ℝ → ProbL2 ℙ) =ᵐ[periodMeasure T]
      (fun u : ℝ ↦ (((T ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        fourier (paperFreq n) (u : AddCircle T)) • v) :=
  MemLp.coeFn_toLp _

lemma fourierModeLp_add {T : ℝ} (n : ℕ) (v₁ v₂ : ProbL2 ℙ) :
    fourierModeLp ℙ (T := T) n (v₁ + v₂) =
      fourierModeLp ℙ (T := T) n v₁ + fourierModeLp ℙ (T := T) n v₂ := by
  apply Lp.ext
  refine (fourierModeLp_coeFn ℙ (T := T) n (v₁ + v₂)).trans ?_
  filter_upwards [Lp.coeFn_add (fourierModeLp ℙ (T := T) n v₁)
      (fourierModeLp ℙ (T := T) n v₂),
    fourierModeLp_coeFn ℙ (T := T) n v₁,
    fourierModeLp_coeFn ℙ (T := T) n v₂] with u hu1 hu2 hu3
  rw [hu1, Pi.add_apply, hu2, hu3, smul_add]

lemma fourierModeLp_sub {T : ℝ} (n : ℕ) (v₁ v₂ : ProbL2 ℙ) :
    fourierModeLp ℙ (T := T) n (v₁ - v₂) =
      fourierModeLp ℙ (T := T) n v₁ - fourierModeLp ℙ (T := T) n v₂ := by
  apply Lp.ext
  refine (fourierModeLp_coeFn ℙ (T := T) n (v₁ - v₂)).trans ?_
  filter_upwards [Lp.coeFn_sub (fourierModeLp ℙ (T := T) n v₁)
      (fourierModeLp ℙ (T := T) n v₂),
    fourierModeLp_coeFn ℙ (T := T) n v₁,
    fourierModeLp_coeFn ℙ (T := T) n v₂] with u hu1 hu2 hu3
  rw [hu1, Pi.sub_apply, hu2, hu3, smul_sub]

lemma inner_fourierModeLp_periodL2 {T : ℝ} (hT : 0 < T) (n : ℕ) (v : ProbL2 ℙ)
    (X : PeriodL2 ℙ T) :
    ⟪fourierModeLp ℙ (T := T) n v, X⟫_ℂ = ⟪v, pcComponentL2 ℙ T X n⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun u : ℝ ↦
      ⟪(fourierModeLp ℙ (T := T) n v : ℝ → ProbL2 ℙ) u, (X : ℝ → ProbL2 ℙ) u⟫_ℂ)
      =ᵐ[periodMeasure T]
      (fun u : ℝ ↦ (((T ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        star (fourier (paperFreq n) (u : AddCircle T))) * ⟪v, (X : ℝ → ProbL2 ℙ) u⟫_ℂ) := by
    filter_upwards [fourierModeLp_coeFn ℙ (T := T) n v] with u hu
    rw [hu, inner_smul_left, Complex.star_def, map_mul, Complex.conj_ofReal, mul_assoc]
  rw [integral_congr_ae hae]
  have hint : IntervalIntegrable (fun u : ℝ ↦
      star (fourier (paperFreq n) (u : AddCircle T)) • (X : ℝ → ProbL2 ℙ) u)
      volume 0 T :=
    integrableOn_fourier_smul ℙ hT X (paperFreq n)
  have hcomm := (innerSL ℂ v).intervalIntegral_comp_comm hint
  simp only [innerSL_apply_apply] at hcomm
  rw [pcComponentL2, pcComponentFun, inner_smul_right, ← hcomm,
    intervalIntegral.integral_of_le hT.le, ← integral_const_mul]
  change (∫ u in Set.Ioc 0 T, _) = ∫ u in Set.Ioc 0 T, _
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  rw [inner_smul_right, mul_assoc]

lemma inner_fourierModeLp_self {T : ℝ} (hT : 0 < T) (n₁ n₂ : ℕ) (v₁ v₂ : ProbL2 ℙ) :
    ⟪fourierModeLp ℙ (T := T) n₁ v₁, fourierModeLp ℙ (T := T) n₂ v₂⟫_ℂ =
      if n₁ = n₂ then ⟪v₁, v₂⟫_ℂ else 0 := by
  rw [inner_fourierModeLp_periodL2 ℙ hT, pcComponentL2]
  rw [pcComponentFun_congr_ae ℙ hT (fourierModeLp_coeFn ℙ (T := T) n₂ v₂), pcComponentFun]
  have hsmul (u : ℝ) :
      star (fourier (paperFreq n₁) (u : AddCircle T)) •
        ((((T ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          fourier (paperFreq n₂) (u : AddCircle T)) • v₂) =
        (((T ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (star (fourier (paperFreq n₁) (u : AddCircle T)) *
            fourier (paperFreq n₂) (u : AddCircle T))) • v₂ := by
    rw [smul_smul]; ring_nf
  simp_rw [hsmul]
  have hint_scal : IntervalIntegrable (fun u : ℝ ↦
      ((T ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (star (fourier (paperFreq n₁) (u : AddCircle T)) *
          fourier (paperFreq n₂) (u : AddCircle T))) volume 0 T := by
    refine Continuous.intervalIntegrable ?_ 0 T
    exact continuous_const.mul
      ((continuous_star.comp ((fourier _).continuous.comp (AddCircle.continuous_mk' T))).mul
        ((fourier _).continuous.comp (AddCircle.continuous_mk' T)))
  have hcomm := ((1 : ℂ →L[ℂ] ℂ).smulRight v₂).intervalIntegral_comp_comm hint_scal
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self] at hcomm
  rw [hcomm, smul_smul, intervalIntegral.integral_const_mul]
  have horth : (∫ u in (0 : ℝ)..T,
      star (fourier (paperFreq n₁) (u : AddCircle T)) *
        fourier (paperFreq n₂) (u : AddCircle T)) =
      if n₁ = n₂ then (T : ℂ) else 0 := by
    have : Fact (0 < T) := ⟨hT⟩
    have hcoeff : fourierCoeff (fourier (paperFreq n₂) : AddCircle T → ℂ)
        (paperFreq n₁) =
        (1 / T) • ∫ u in (0 : ℝ)..0 + T,
          @fourier T (-paperFreq n₁) u • @fourier T (paperFreq n₂) u :=
      fourierCoeff_eq_intervalIntegral _ _ 0
    rw [zero_add] at hcoeff
    have hconv : (∫ u in (0 : ℝ)..T,
        star (fourier (paperFreq n₁) (u : AddCircle T)) *
          fourier (paperFreq n₂) (u : AddCircle T)) =
        (T : ℂ) * fourierCoeff (fourier (paperFreq n₂) : AddCircle T → ℂ)
          (paperFreq n₁) := by
      rw [hcoeff, Complex.real_smul]
      have hfour (u : ℝ) :
          @fourier T (-paperFreq n₁) u • @fourier T (paperFreq n₂) u =
            star (fourier (paperFreq n₁) (u : AddCircle T)) *
              fourier (paperFreq n₂) (u : AddCircle T) := by
        rw [fourier_neg, RCLike.star_def, smul_eq_mul]
      simp_rw [hfour]
      push_cast
      rw [← mul_assoc, mul_one_div_cancel (Complex.ofReal_ne_zero.mpr hT.ne'), one_mul]
    rw [hconv, fourierCoeff_fourier]
    split_ifs with h
    · subst h; simp
    · have hne : paperFreq n₁ ≠ paperFreq n₂ := fun heq ↦ h (paperFreq.injective heq)
      simp [Pi.single_eq_of_ne hne]
  rw [horth]
  split_ifs with h
  · subst h
    have hpow :
        ((T ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((T ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (T : ℂ)) = 1 := by
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hT]
      norm_num
      rw [← Complex.ofReal_mul, Real.rpow_neg_one, inv_mul_cancel₀ hT.ne', Complex.ofReal_one]
    rw [hpow, one_smul]
  · simp

/-- $N$-term Fourier partial sum on $L_2([0, T); H)$. -/
noncomputable def fourierPartialSum {T : ℝ} (N : ℕ) (X : PeriodL2 ℙ T) :
    PeriodL2 ℙ T :=
  ∑ n ∈ Finset.range N, fourierModeLp ℙ (T := T) n (pcComponentL2 ℙ T X n)

private lemma inner_fourierPartialSum_self {T : ℝ} (hT : 0 < T) (N : ℕ) (X : PeriodL2 ℙ T) :
    ⟪fourierPartialSum ℙ (T := T) N X, fourierPartialSum ℙ (T := T) N X⟫_ℂ =
      ∑ n ∈ Finset.range N, ((‖pcComponentL2 ℙ T X n‖ ^ 2 : ℝ) : ℂ) := by
  rw [fourierPartialSum, sum_inner]
  refine Finset.sum_congr rfl fun n hnN ↦ ?_
  rw [inner_sum, Finset.sum_eq_single n]
  · rw [inner_fourierModeLp_self ℙ hT, ite_eq_left rfl, inner_self_eq_norm_sq_to_K]
    norm_cast
  · intro m _ hm; rw [inner_fourierModeLp_self ℙ hT, ite_eq_right hm.symm]
  · intro hn; exact absurd hnN hn

private lemma norm_fourierPartialSum_sq {T : ℝ} (hT : 0 < T) (N : ℕ) (X : PeriodL2 ℙ T) :
    ‖fourierPartialSum ℙ (T := T) N X‖ ^ 2 =
      ∑ n ∈ Finset.range N, ‖pcComponentL2 ℙ T X n‖ ^ 2 := by
  have hre := congrArg Complex.re (inner_fourierPartialSum_self ℙ hT N X)
  rw [inner_self_eq_norm_sq_to_K] at hre
  norm_cast at hre

private lemma norm_sub_fourierPartialSum_sq {T : ℝ} (hT : 0 < T) (N : ℕ) (X : PeriodL2 ℙ T) :
    ‖X - fourierPartialSum ℙ (T := T) N X‖ ^ 2 =
      ‖X‖ ^ 2 - ∑ n ∈ Finset.range N, ‖pcComponentL2 ℙ T X n‖ ^ 2 := by
  have hinner_PX : ⟪fourierPartialSum ℙ (T := T) N X, X⟫_ℂ =
      ∑ n ∈ Finset.range N, ((‖pcComponentL2 ℙ T X n‖ ^ 2 : ℝ) : ℂ) := by
    rw [fourierPartialSum, sum_inner]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_fourierModeLp_periodL2 ℙ hT, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hre : RCLike.re ⟪X, fourierPartialSum ℙ (T := T) N X⟫_ℂ =
      ∑ n ∈ Finset.range N, ‖pcComponentL2 ℙ T X n‖ ^ 2 := by
    rw [inner_re_symm, hinner_PX]
    norm_cast
  rw [norm_sub_sq (𝕜 := ℂ), hre, norm_fourierPartialSum_sq ℙ hT N X]
  ring

private lemma norm_fourierPartialSum_le {T : ℝ} (hT : 0 < T) (N : ℕ) (X : PeriodL2 ℙ T) :
    ‖fourierPartialSum ℙ (T := T) N X‖ ≤ ‖X‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h := norm_sub_fourierPartialSum_sq ℙ hT N X
  have hnonneg : 0 ≤ ‖X - fourierPartialSum ℙ (T := T) N X‖ ^ 2 := sq_nonneg _
  rw [norm_fourierPartialSum_sq ℙ hT N X]
  linarith

/-- Convergence of the Fourier partial sums $P_N X \to X$ in $L_2([0, T); H)$ for every
$X \in L_2([0, T); H)$. -/
theorem tendsto_fourierPartialSum {T : ℝ} (hT : 0 < T) (X : PeriodL2 ℙ T) :
    Tendsto (fun N : ℕ ↦ fourierPartialSum ℙ (T := T) N X) atTop (nhds X) := by
  refine Lp.induction (p := 2) (by norm_num)
    (fun Y : PeriodL2 ℙ T ↦ Tendsto (fun N : ℕ ↦ fourierPartialSum ℙ (T := T) N Y) atTop (nhds Y))
    ?_ ?_ ?_ X
  · intro c s hs hμs
    let Y := Lp.simpleFunc.indicatorConst 2 hs hμs.ne c
    have hY_eq : (Y : PeriodL2 ℙ T) = indicatorConstLp 2 hs hμs.ne c :=
      Lp.simpleFunc.coe_indicatorConst hs hμs.ne c
    change Tendsto (fun N : ℕ ↦ fourierPartialSum ℙ (T := T) N (Y : PeriodL2 ℙ T))
      atTop (nhds (Y : PeriodL2 ℙ T))
    have hlim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖pcComponentL2 ℙ T Y n‖ ^ 2)
        atTop (nhds (‖(Y : PeriodL2 ℙ T)‖ ^ 2)) := by
      have hae : ((Y : PeriodL2 ℙ T) : ℝ → ProbL2 ℙ) =ᵐ[periodMeasure T]
          s.indicator (fun _ ↦ c) := by
        rw [hY_eq]; exact indicatorConstLp_coeFn
      have hcomp (n : ℕ) : pcComponentL2 ℙ T Y n =
          ((T ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            (fourierCoeffOn hT (s.indicator (fun _ ↦ (1 : ℂ))) (paperFreq n) • c) := by
        rw [pcComponentL2, pcComponentFun_congr_ae ℙ hT hae, pcComponentFun_eq_fourierCoeffOn ℙ hT]
        congr 1
        rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral,
          ← IsScalarTower.algebraMap_smul ℂ (1 / (T - 0)), Complex.real_smul, mul_smul]
        congr 1
        have hint : IntervalIntegrable (fun u : ℝ ↦
            fourier (-paperFreq n) (u : AddCircle (T - 0)) •
              s.indicator (fun _ ↦ (1 : ℂ)) u) volume 0 T := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
          have h1 : Integrable (s.indicator (fun _ ↦ (1 : ℂ))) (volume.restrict (Set.Ioc 0 T)) :=
            (integrable_indicator_iff hs).mpr (integrableOn_const (hs := hμs.ne))
          refine h1.bdd_mul (c := 1) ?_ (ae_of_all _ fun u ↦ ?_)
          · exact ((fourier _).continuous.comp
              (AddCircle.continuous_mk' _)).aestronglyMeasurable.restrict
          · rw [fourier_apply, Circle.norm_coe]
        have hcomm := ((1 : ℂ →L[ℂ] ℂ).smulRight c).intervalIntegral_comp_comm hint
        simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self] at hcomm
        rw [← hcomm]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        by_cases hu : u ∈ s <;> simp [hu]
      have hparseval : HasSum (fun n : ℕ ↦ ‖pcComponentL2 ℙ T Y n‖ ^ 2)
          (‖(Y : PeriodL2 ℙ T)‖ ^ 2) := by
        have hL2 : MemLp (s.indicator (fun _ ↦ (1 : ℂ))) 2 (volume.restrict (Set.Ioc 0 T)) :=
          memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℂ) (Or.inr hμs.ne)
        have hscal := hasSum_sq_fourierCoeffOn hT hL2
        have hbij := (paperFreq.hasSum_iff).mpr hscal
        have hmul := hbij.mul_right (T * ‖c‖ ^ 2)
        have hrhs : (((T - 0)⁻¹ • ∫ x in (0 : ℝ)..T, ‖s.indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2) *
            (T * ‖c‖ ^ 2)) = ‖(Y : PeriodL2 ℙ T)‖ ^ 2 := by
          rw [sub_zero, smul_eq_mul, hY_eq, norm_indicatorConstLp (by simp) (by simp)]
          have hTinv : T⁻¹ * (∫ x in (0 : ℝ)..T, ‖s.indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2) *
              (T * ‖c‖ ^ 2) =
              (∫ x in (0 : ℝ)..T, ‖s.indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2) * ‖c‖ ^ 2 := by
            calc
              T⁻¹ * (∫ x in (0 : ℝ)..T, ‖s.indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2) * (T * ‖c‖ ^ 2)
                = (T⁻¹ * T) * (∫ x in (0 : ℝ)..T, ‖s.indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2) *
                    ‖c‖ ^ 2 := by ring
              _ = (∫ x in (0 : ℝ)..T, ‖s.indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2) * ‖c‖ ^ 2 := by
                    rw [inv_mul_cancel₀ hT.ne', one_mul]
          have hint_eq : (∫ x in (0 : ℝ)..T, ‖s.indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2) =
              (periodMeasure T).real s := by
            rw [intervalIntegral.integral_of_le hT.le]
            have hfun : (fun x : ℝ ↦ ‖s.indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2) =
                s.indicator (fun _ ↦ (1 : ℝ)) := by
              ext x
              by_cases hx : x ∈ s <;> simp [hx]
            rw [hfun, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
            rfl
          rw [hTinv, hint_eq]
          simp only [ENNReal.toReal_ofNat, mul_pow]
          rw [← Real.rpow_natCast ((periodMeasure T).real s ^ (1 / 2 : ℝ)),
            ← Real.rpow_mul measureReal_nonneg]
          norm_num
          ring
        rw [← hrhs]
        refine hmul.congr_fun fun n ↦ ?_
        rw [hcomp n, norm_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hT.le _), mul_pow, mul_pow,
          ← Real.rpow_natCast, ← Real.rpow_mul hT.le]
        norm_num
        ring
      exact hparseval.tendsto_sum_nat
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun N : ℕ ↦ ‖fourierPartialSum ℙ (T := T) N Y - Y‖ ^ 2) atTop (nhds 0) := by
      simp_rw [norm_sub_rev, norm_sub_fourierPartialSum_sq ℙ hT]
      have hsub : Tendsto (fun N : ℕ ↦
          ‖(Y : PeriodL2 ℙ T)‖ ^ 2 - ∑ n ∈ Finset.range N, ‖pcComponentL2 ℙ T Y n‖ ^ 2)
          atTop (nhds (‖(Y : PeriodL2 ℙ T)‖ ^ 2 - ‖(Y : PeriodL2 ℙ T)‖ ^ 2)) :=
        tendsto_const_nhds.sub hlim
      rwa [sub_self] at hsub
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  · intro f g hf hg _ hPf hPg
    have hadd (N : ℕ) : fourierPartialSum ℙ (T := T) N (hf.toLp f + hg.toLp g) =
        fourierPartialSum ℙ (T := T) N (hf.toLp f) +
          fourierPartialSum ℙ (T := T) N (hg.toLp g) := by
      simp only [fourierPartialSum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hcomp : pcComponentL2 ℙ T (hf.toLp f + hg.toLp g) n =
          pcComponentL2 ℙ T (hf.toLp f) n + pcComponentL2 ℙ T (hg.toLp g) n := by
        rw [pcComponentL2, pcComponentFun_congr_ae ℙ hT (Lp.coeFn_add _ _), pcComponentFun]
        have hintf := integrableOn_fourier_smul ℙ hT (hf.toLp f) (paperFreq n)
        have hintg := integrableOn_fourier_smul ℙ hT (hg.toLp g) (paperFreq n)
        simp_rw [Pi.add_apply, smul_add]
        rw [intervalIntegral.integral_add hintf hintg, smul_add]
        rfl
      rw [hcomp, fourierModeLp_add]
    simp_rw [hadd]
    exact hPf.add hPg
  · rw [← closure_eq_iff_isClosed]
    refine subset_antisymm (fun Z hZ ↦ ?_) subset_closure
    rw [Metric.mem_closure_iff] at hZ
    rw [Set.mem_ofPred_eq, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨W, hW, hdist⟩ := hZ (ε / 3) (by positivity)
    rw [Set.mem_ofPred_eq, Metric.tendsto_atTop] at hW
    obtain ⟨N₀, hN₀⟩ := hW (ε / 3) (by positivity)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have h1 : ‖fourierPartialSum ℙ (T := T) N Z - fourierPartialSum ℙ (T := T) N W‖ ≤ ‖Z - W‖ := by
      have hsub : fourierPartialSum ℙ (T := T) N Z - fourierPartialSum ℙ (T := T) N W =
          fourierPartialSum ℙ (T := T) N (Z - W) := by
        simp only [fourierPartialSum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hcomp : pcComponentL2 ℙ T (Z - W) n =
            pcComponentL2 ℙ T Z n - pcComponentL2 ℙ T W n := by
          rw [pcComponentL2, pcComponentFun_congr_ae ℙ hT (Lp.coeFn_sub _ _), pcComponentFun]
          have hintZ := integrableOn_fourier_smul ℙ hT Z (paperFreq n)
          have hintW := integrableOn_fourier_smul ℙ hT W (paperFreq n)
          simp_rw [Pi.sub_apply, smul_sub]
          rw [intervalIntegral.integral_sub hintZ hintW, smul_sub]
          rfl
        rw [hcomp, fourierModeLp_sub]
      rw [hsub]
      exact norm_fourierPartialSum_le ℙ hT N (Z - W)
    rw [dist_eq_norm] at hdist ⊢
    have h2 := hN₀ N hN
    rw [dist_eq_norm] at h2
    have htri : ‖fourierPartialSum ℙ (T := T) N Z - Z‖ ≤
        ‖fourierPartialSum ℙ (T := T) N Z - fourierPartialSum ℙ (T := T) N W‖ +
          ‖fourierPartialSum ℙ (T := T) N W - W‖ + ‖W - Z‖ := by
      calc
        ‖fourierPartialSum ℙ (T := T) N Z - Z‖
          = ‖(fourierPartialSum ℙ (T := T) N Z - fourierPartialSum ℙ (T := T) N W) +
              (fourierPartialSum ℙ (T := T) N W - W) + (W - Z)‖ := by
            congr 1; abel
        _ ≤ ‖(fourierPartialSum ℙ (T := T) N Z - fourierPartialSum ℙ (T := T) N W) +
              (fourierPartialSum ℙ (T := T) N W - W)‖ + ‖W - Z‖ := norm_add_le _ _
        _ ≤ ‖fourierPartialSum ℙ (T := T) N Z - fourierPartialSum ℙ (T := T) N W‖ +
              ‖fourierPartialSum ℙ (T := T) N W - W‖ + ‖W - Z‖ := by
            gcongr; exact norm_add_le _ _
    have hsymm : ‖W - Z‖ = ‖Z - W‖ := norm_sub_rev W Z
    linarith

lemma summable_norm_sq_pcComponentL2 {T : ℝ} (hT : 0 < T) (X : PeriodL2 ℙ T) :
    Summable (fun n : ℕ ↦ ‖pcComponentL2 ℙ T X n‖ ^ 2) := by
  refine summable_of_sum_range_le (c := ‖X‖ ^ 2) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  have h := norm_sub_fourierPartialSum_sq ℙ hT N X
  have hnonneg : 0 ≤ ‖X - fourierPartialSum ℙ (T := T) N X‖ ^ 2 := sq_nonneg _
  linarith

/-- Vector-valued Parseval's identity in $L_2([0, T); H)$:
$$\langle X, Y \rangle_{L_2([0, T); H)} = \sum_{n=0}^{\infty} \langle c_n(X), c_n(Y) \rangle_H.$$ -/
theorem hasSum_inner_pcComponentL2 {T : ℝ} (hT : 0 < T) (X Y : PeriodL2 ℙ T) :
    HasSum (fun n : ℕ ↦ ⟪pcComponentL2 ℙ T X n, pcComponentL2 ℙ T Y n⟫_ℂ) ⟪X, Y⟫_ℂ := by
  have hsum : Summable (fun n : ℕ ↦ ⟪pcComponentL2 ℙ T X n, pcComponentL2 ℙ T Y n⟫_ℂ) := by
    refine Summable.of_norm_bounded
      (((summable_norm_sq_pcComponentL2 ℙ hT X).add
        (summable_norm_sq_pcComponentL2 ℙ hT Y)).div_const 2) fun n ↦ ?_
    refine (norm_inner_le_norm _ _).trans ?_
    nlinarith [sq_nonneg (‖pcComponentL2 ℙ T X n‖ - ‖pcComponentL2 ℙ T Y n‖)]
  have hlim : Tendsto (fun N : ℕ ↦ ⟪fourierPartialSum ℙ (T := T) N X, Y⟫_ℂ) atTop (nhds ⟪X, Y⟫_ℂ) :=
    ((continuous_id.inner continuous_const).tendsto X).comp (tendsto_fourierPartialSum ℙ hT X)
  have hpart (N : ℕ) : ⟪fourierPartialSum ℙ (T := T) N X, Y⟫_ℂ =
      ∑ n ∈ Finset.range N, ⟪pcComponentL2 ℙ T X n, pcComponentL2 ℙ T Y n⟫_ℂ := by
    rw [fourierPartialSum, sum_inner]
    exact Finset.sum_congr rfl fun n _ ↦ inner_fourierModeLp_periodL2 ℙ hT n _ Y
  simp_rw [hpart] at hlim
  exact hsum.hasSum_iff_tendsto_nat.mpr hlim

theorem inner_periodL2_eq_tsum_pcComponentL2 {T : ℝ} (hT : 0 < T) (X Y : PeriodL2 ℙ T) :
    ⟪X, Y⟫_ℂ = ∑' n : ℕ, ⟪pcComponentL2 ℙ T X n, pcComponentL2 ℙ T Y n⟫_ℂ :=
  (hasSum_inner_pcComponentL2 ℙ hT X Y).tsum_eq.symm

theorem hasSum_norm_sq_pcComponentL2 {T : ℝ} (hT : 0 < T) (X : PeriodL2 ℙ T) :
    HasSum (fun n : ℕ ↦ ‖pcComponentL2 ℙ T X n‖ ^ 2) (‖X‖ ^ 2) := by
  have h := (Complex.continuous_re.tendsto ⟪X, X⟫_ℂ).comp
    (hasSum_inner_pcComponentL2 ℙ hT X X).tendsto_sum_nat
  rw [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h
  simp only [Complex.coe_algebraMap, Complex.ofReal_re] at h
  have hcongr (N : ℕ) :
      Complex.re (∑ n ∈ Finset.range N, ⟪pcComponentL2 ℙ T X n, pcComponentL2 ℙ T X n⟫_ℂ) =
        ∑ n ∈ Finset.range N, ‖pcComponentL2 ℙ T X n‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hlim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖pcComponentL2 ℙ T X n‖ ^ 2)
      atTop (nhds (‖X‖ ^ 2)) := by
    simpa only [Function.comp_def, hcongr] using h
  exact (summable_norm_sq_pcComponentL2 ℙ hT X).hasSum_iff_tendsto_nat.mpr hlim

theorem norm_sq_periodL2_eq_tsum_pcComponentL2 {T : ℝ} (hT : 0 < T) (X : PeriodL2 ℙ T) :
    ‖X‖ ^ 2 = ∑' n : ℕ, ‖pcComponentL2 ℙ T X n‖ ^ 2 :=
  (hasSum_norm_sq_pcComponentL2 ℙ hT X).tsum_eq.symm

end PeriodSpace

end Papers.arxiv_2510_14033
