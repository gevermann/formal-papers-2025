module
/- Source paper attribution (adapted work):
Title: On the supremum and its location of the standardized uniform empirical process
Authors: Dietmar Ferger
Source: arXiv:2512.17674 (v1), https://arxiv.org/abs/2512.17674
Copyright: Copyright (c) 2025 Dietmar Ferger
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Probability.BrownianMotion.BridgeArgmax
public import PaperLib.Probability.SkorokhodSpace.Argmax
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Independence.InfinitePi

import PaperLib.Probability.EmpiricalProcess.CubeFunctionalCLT

/-!
# Unweighted Uniform Empirical Process Comparison in $\mathcal{D}[0, 1]$

This module formalizes the unweighted (non-standardized) uniform empirical process contrast from
Section 1 of Dietmar Ferger, *On the supremum and its location of the standardized uniform
empirical process* (`arXiv:2512.17674v1`), proved unconditionally under standard Lean axioms.

In contrast to the standardized empirical process $Q_n$ whose earliest maximizer $\tau_n$ and
rescaled supremum $a_n V_n - b_n$ become asymptotically independent, the unweighted uniform
empirical process $u_n(t) = \sqrt{n}(F_n(t) - t)$ in the Skorokhod space $\mathcal{D}[0, 1]$
has supremum $W_n = \sup_{0 \le t \le 1} |u_n(t)|$ and earliest maximizer
$\sigma_n = \min \{t \in [0, 1] : \max\{|u_n(t)|, |u_n(t-)|\} = W_n\}$ satisfying
$(\sigma_n, W_n) = L(u_n) \xrightarrow{\mathcal{D}} (T, W)$, where $T = a(|B|)$ is the almost
surely unique maximizer of $|B|$ for a standard Brownian bridge $B$, $W = \|B\|_\infty$, and
$T$ and $W$ are not independent.

## Main declarations

* `Papers.arxiv_2512_17674.unweightedUniformEmpiricalPath`: càdlàg path
  $u_n \in \mathcal{D}[0, 1]$ given for $n > 0$ by $t \mapsto \sqrt{n}(F_n(t) - t)$
  (and $0$ for $n = 0$).
* `Papers.arxiv_2512_17674.unweightedUniformEmpiricalSup`: unweighted supremum
  $W_n = \sup_{0 \le t \le 1} |u_n(t)|$ and its identification with `supAbsFunctional` and
  $\sqrt{n} \sup_{0 \le t \le 1} |F_n(t) - t|$.
* `Papers.arxiv_2512_17674.unweightedUniformMaxLoc`,
  `Papers.arxiv_2512_17674.unweightedUniformMaxLocI`: earliest maximizing location $\sigma_n$,
  attainment $\max\{|u_n(\sigma_n)|, |u_n(\sigma_n-)|\} = W_n$, minimality, and functional
  representation $(\sigma_n, W_n) = L(u_n)$.
* `Papers.arxiv_2512_17674.argmaxSupAbsFunctional`,
  `Papers.arxiv_2512_17674.measurable_argmaxSupAbsFunctional`,
  `Papers.arxiv_2512_17674.continuousAt_argmaxSupAbsFunctional_ofContinuous`,
  `Papers.arxiv_2512_17674.not_continuousAt_argmaxSupAbsFunctional_const_one`,
  `Papers.arxiv_2512_17674.not_continuousAt_argmaxSupAbsFunctional_zero`: the joint
  functional $L(f) = (a(|f|), M(|f|))$ on $\mathcal{D}[0, 1]$, its Borel measurability, its
  continuity at continuous paths whose modulus has a unique maximizer, and its discontinuity at
  the constant path $1$ and the zero path $0 \in C_0[0, 1]$.
* `Papers.arxiv_2512_17674.tendstoInDistribution_unweightedUniformEmpiricalPath`,
  `Papers.arxiv_2512_17674.tendstoInDistribution_unweightedMaxLoc_and_sup`: Donsker's functional
  central limit theorem $u_n \xrightarrow{\mathcal{D}} B$ in $\mathcal{D}[0, 1]$ and the
  continuous mapping theorem $(\sigma_n, W_n) \xrightarrow{\mathcal{D}} (T, W)$.
* `Papers.arxiv_2512_17674.ae_unique_maximizer_abs_brownianBridge`,
  `Papers.arxiv_2512_17674.not_indepFun_brownianBridge_argmaxAbs_and_norm`,
  `Papers.arxiv_2512_17674.exists_iid_uniform_unweightedMaxLoc_and_sup_convergence`: almost-sure
  uniqueness of $T$, non-independence of $(T, W)$, and concrete i.i.d. uniform realization.

## Source correspondence

From `MaximizerStandardizedEmpiricalProcess.tex`
(`arXiv:2512.17674v1`, Section 1, lines 225–248):

* Unweighted empirical process $u_n$, supremum $W_n$, and earliest maximizer $\sigma_n$
  (lines 226–232): `Papers.arxiv_2512_17674.unweightedUniformEmpiricalPath`,
  `Papers.arxiv_2512_17674.unweightedUniformEmpiricalSup`,
  `Papers.arxiv_2512_17674.unweightedUniformMaxLoc`.
* Joint Skorokhod functional $L = (a \circ |\cdot|, M \circ |\cdot|)$, measurability, sharp
  continuity at continuous paths with unique modulus maximizer, and discontinuity counterexamples
  at $1$ and $0$ (lines 234–235):
  `Papers.arxiv_2512_17674.argmaxSupAbsFunctional`,
  `Papers.arxiv_2512_17674.unweightedMaxLoc_and_sup_eq_argmaxSupAbsFunctional`,
  `Papers.arxiv_2512_17674.measurable_argmaxSupAbsFunctional`,
  `Papers.arxiv_2512_17674.continuousAt_argmaxSupAbsFunctional_ofContinuous`,
  `Papers.arxiv_2512_17674.not_continuousAt_argmaxSupAbsFunctional_const_one`,
  `Papers.arxiv_2512_17674.not_continuousAt_argmaxSupAbsFunctional_zero`.
* Donsker's theorem $u_n \xrightarrow{\mathcal{D}} B$ in $\mathcal{D}[0, 1]$ and continuous
  mapping $(\sigma_n, W_n) \xrightarrow{\mathcal{D}} (T, W)$ (lines 235–238):
  `Papers.arxiv_2512_17674.tendstoInDistribution_unweightedUniformEmpiricalPath`,
  `Papers.arxiv_2512_17674.tendstoInDistribution_unweightedMaxLoc_and_sup`.
* Almost-sure uniqueness of $T = a(|B|)$ and non-independence of $(T, W)$
  (lines 238 and 240–248):
  `Papers.arxiv_2512_17674.ae_unique_maximizer_abs_brownianBridge`,
  `Papers.arxiv_2512_17674.not_indepFun_brownianBridge_argmaxAbs_and_norm`.

## Formalization Notes

* Section 1 (`MaximizerStandardizedEmpiricalProcess.tex`, line 234) asserts that the joint
  functional $L = (a \circ |\cdot|, M \circ |\cdot|)$ is "continuous on $C[0, 1]$". This fails
  at continuous paths whose modulus has multiple maximizers, including the constant path $1$
  (`Papers.arxiv_2512_17674.not_continuousAt_argmaxSupAbsFunctional_const_one`) and the zero
  path $0 \in C_0[0, 1]$ satisfying Brownian bridge boundary conditions $f(0) = f(1) = 0$
  (`Papers.arxiv_2512_17674.not_continuousAt_argmaxSupAbsFunctional_zero`). The sharp
  continuity condition requires a unique maximizer of $|\gamma|$
  (`Papers.arxiv_2512_17674.continuousAt_argmaxSupAbsFunctional_ofContinuous`), which holds
  almost surely for the Brownian bridge
  (`Papers.arxiv_2512_17674.ae_unique_maximizer_abs_brownianBridge`), so the continuous mapping
  argument for $(\sigma_n, W_n) \xrightarrow{\mathcal{D}} (T, W)$ still goes through intact. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_17674

open Filter MeasureTheory Set TauCeti TauCeti.Probability ProbabilityTheory
open scoped ENNReal Finset Topology unitInterval

/-! ### 1. Unweighted uniform empirical path $u_n$, supremum $W_n$, and maximizer $\sigma_n$ -/

section UnweightedDefinitions

private lemma isCadlagOnIcc_indicator_Iic (c : ℝ) :
    IsCadlagOnIcc (fun t : unitInterval ↦ (Set.Iic (t : ℝ)).indicator (1 : ℝ → ℝ) c) := by
  refine (isCadlagOnIcc_iff _).mpr ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · by_cases hct : c ≤ (t : ℝ)
    · have hval : (Set.Iic (t : ℝ)).indicator (1 : ℝ → ℝ) c = 1 :=
        Set.indicator_of_mem (Set.mem_Iic.mpr hct) (1 : ℝ → ℝ)
      rw [hval]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (htu : t < u)
      have hcu : c ≤ (u : ℝ) := hct.trans (Subtype.coe_lt_coe.mpr htu).le
      exact (Set.indicator_of_mem (Set.mem_Iic.mpr hcu) (1 : ℝ → ℝ)).symm
    · push Not at hct
      have hval : (Set.Iic (t : ℝ)).indicator (1 : ℝ → ℝ) c = 0 :=
        Set.indicator_of_notMem (by simp [hct]) (1 : ℝ → ℝ)
      rw [hval]
      have hopen : IsOpen {u : unitInterval | (u : ℝ) < c} :=
        isOpen_Iio.preimage continuous_subtype_val
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hct)] with u (huc : (u : ℝ) < c)
      exact (Set.indicator_of_notMem (by simp [huc]) (1 : ℝ → ℝ)).symm
  · by_cases hct : c < (t : ℝ)
    · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      have hopen : IsOpen {u : unitInterval | c < (u : ℝ)} :=
        isOpen_Ioi.preimage continuous_subtype_val
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hct)] with u (hcu : c < (u : ℝ))
      exact (Set.indicator_of_mem (Set.mem_Iic.mpr hcu.le) (1 : ℝ → ℝ)).symm
    · push Not at hct
      refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u (hut : u < t)
      have hcu : (u : ℝ) < c := (Subtype.coe_lt_coe.mpr hut).trans_le hct
      exact (Set.indicator_of_notMem (by simp [hcu]) (1 : ℝ → ℝ)).symm

private lemma isCadlagOnIcc_empiricalCdf_fin {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    IsCadlagOnIcc
      (fun t : unitInterval ↦ @empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x (t : ℝ)) := by
  have hind : ∀ s : Finset (Fin n),
      IsCadlagOnIcc (fun t : unitInterval ↦
        ∑ i ∈ s, (Set.Iic (t : ℝ)).indicator (1 : ℝ → ℝ) (x i)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      exact (show (fun _ : unitInterval ↦ (0 : ℝ)) =
        fun t : unitInterval ↦ ∑ i ∈ (∅ : Finset (Fin n)),
          (Set.Iic (t : ℝ)).indicator (1 : ℝ → ℝ) (x i) by ext; simp) ▸
        isCadlagOnIcc_const 0
    | cons a s has ih =>
      have hadd := (isCadlagOnIcc_indicator_Iic (x a)).add ih
      have heq :
          ((fun t : unitInterval ↦ (Set.Iic (t : ℝ)).indicator (1 : ℝ → ℝ) (x a)) +
            fun t : unitInterval ↦
              ∑ i ∈ s, (Set.Iic (t : ℝ)).indicator (1 : ℝ → ℝ) (x i)) =
          fun t : unitInterval ↦
            ∑ i ∈ Finset.cons a s has, (Set.Iic (t : ℝ)).indicator (1 : ℝ → ℝ) (x i) := by
        ext t
        rw [Pi.add_apply, Finset.cons_eq_insert, Finset.sum_insert has]
      exact heq ▸ hadd
  have hsum := (hind Finset.univ).smul ((n : ℝ)⁻¹)
  have heq :
      (((n : ℝ)⁻¹) • fun t : unitInterval ↦
        ∑ i : Fin n, (Set.Iic (t : ℝ)).indicator (1 : ℝ → ℝ) (x i)) =
      fun t : unitInterval ↦ @empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x (t : ℝ) := by
    ext t
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simp [empiricalCdfOfFintype_apply, Pi.smul_apply, smul_eq_mul]
  exact heq ▸ hsum

/-- For $n > 0$, the centered empirical process path
$t \mapsto \sqrt{n}(F_n(t) - t)$ on `unitInterval` is càdlàg (`IsCadlagOnIcc`). -/
theorem isCadlagOnIcc_unweightedUniformEmpirical {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    IsCadlagOnIcc (fun t : unitInterval ↦
      √(n : ℝ) * (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x (t : ℝ) - (t : ℝ))) := by
  have hsub := (isCadlagOnIcc_empiricalCdf_fin hn x).sub continuous_subtype_val.isCadlagOnIcc
  have heq :
      (√(n : ℝ) • ((fun t : unitInterval ↦
        @empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x (t : ℝ)) - Subtype.val)) =
      fun t : unitInterval ↦
        √(n : ℝ) * (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x (t : ℝ) - (t : ℝ)) := by
    ext t
    simp [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  exact heq ▸ hsub.smul √(n : ℝ)

/-- The unweighted uniform empirical process path $u_n \in \mathcal{D}[0, 1]$, given for $n > 0$ by
$u_n(t) = \sqrt{n}(F_n(t) - t)$ for $t \in [0, 1]$ and by $0$ when $n = 0$. -/
def unweightedUniformEmpiricalPath (n : ℕ) (x : Fin n → ℝ) : SkorokhodD01 :=
  if hn : 0 < n then
    ⟨fun t : unitInterval ↦
      √(n : ℝ) * (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x (t : ℝ) - (t : ℝ)),
      isCadlagOnIcc_unweightedUniformEmpirical hn x⟩
  else 0

theorem unweightedUniformEmpiricalPath_def (n : ℕ) (x : Fin n → ℝ) :
    unweightedUniformEmpiricalPath n x =
      if hn : 0 < n then
        ⟨fun t : unitInterval ↦
          √(n : ℝ) * (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x (t : ℝ) - (t : ℝ)),
          isCadlagOnIcc_unweightedUniformEmpirical hn x⟩
      else 0 := by
  rfl

@[simp, grind =]
theorem unweightedUniformEmpiricalPath_zero (x : Fin 0 → ℝ) :
    unweightedUniformEmpiricalPath 0 x = 0 := by
  rw [unweightedUniformEmpiricalPath_def]
  split_ifs with hn
  · exact absurd hn (Nat.not_lt_zero 0)
  · rfl

@[simp, grind =]
theorem unweightedUniformEmpiricalPath_apply_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (t : unitInterval) :
    unweightedUniformEmpiricalPath n x t =
      √(n : ℝ) * (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x (t : ℝ) - (t : ℝ)) := by
  rw [unweightedUniformEmpiricalPath_def]
  split_ifs
  rfl

/-- Borel measurability of the sample-to-path map `x ↦ unweightedUniformEmpiricalPath n x` into
`SkorokhodD01`. -/
theorem measurable_unweightedUniformEmpiricalPath (n : ℕ) :
    Measurable (unweightedUniformEmpiricalPath n) := by
  refine (DavydovZitikisSpace.measurable_iff_eval (l := 1) (D := SkorokhodD01) _).mpr fun z ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [unweightedUniformEmpiricalPath_zero, DavydovZitikisSpace.eval_zero]
    exact measurable_const
  · change Measurable fun x : Fin n → ℝ ↦ unweightedUniformEmpiricalPath n x (z 0)
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simp_rw [unweightedUniformEmpiricalPath_apply_of_pos hn, empiricalCdfOfFintype_apply]
    refine measurable_const.mul ((measurable_const.mul ?_).sub measurable_const)
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply i)

/-- The unweighted uniform empirical supremum $W_n = \sup_{0 \le t \le 1} |u_n(t)|$. -/
def unweightedUniformEmpiricalSup (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  sSup (Set.range fun t : unitInterval ↦ |unweightedUniformEmpiricalPath n x t|)

theorem unweightedUniformEmpiricalSup_def (n : ℕ) (x : Fin n → ℝ) :
    unweightedUniformEmpiricalSup n x =
      sSup (Set.range fun t : unitInterval ↦ |unweightedUniformEmpiricalPath n x t|) := by
  rfl

/-- Identification of `unweightedUniformEmpiricalSup` with `supAbsFunctional` of
`unweightedUniformEmpiricalPath`. -/
@[simp, grind =]
theorem unweightedUniformEmpiricalSup_eq_supAbsFunctional (n : ℕ) (x : Fin n → ℝ) :
    unweightedUniformEmpiricalSup n x =
      supAbsFunctional (unweightedUniformEmpiricalPath n x) := by
  rw [unweightedUniformEmpiricalSup_def, supAbsFunctional_def]

/-- At sample size `0`, `unweightedUniformEmpiricalSup 0 x` vanishes. -/
theorem unweightedUniformEmpiricalSup_zero (x : Fin 0 → ℝ) :
    unweightedUniformEmpiricalSup 0 x = 0 := by
  simp [unweightedUniformEmpiricalSup_eq_supAbsFunctional]

/-- Nonnegativity of `unweightedUniformEmpiricalSup n x` for all `n` and `x`. -/
theorem unweightedUniformEmpiricalSup_nonneg (n : ℕ) (x : Fin n → ℝ) :
    0 ≤ unweightedUniformEmpiricalSup n x := by
  rw [unweightedUniformEmpiricalSup_eq_supAbsFunctional]
  exact supAbsFunctional_nonneg _

/-- Representation $W_n = \sqrt{n} \sup_{0 \le t \le 1} |F_n(t) - t|$ for $n > 0$. -/
theorem unweightedUniformEmpiricalSup_eq_sqrt_mul_sSup {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    unweightedUniformEmpiricalSup n x =
      √(n : ℝ) * sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
        |@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x t.1 - t.1|) '' Set.univ) := by
  let rawPath : SkorokhodD01 :=
    ⟨fun t : unitInterval ↦ @empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x (t : ℝ) - (t : ℝ),
      (isCadlagOnIcc_empiricalCdf_fin hn x).sub continuous_subtype_val.isCadlagOnIcc⟩
  have hpath : unweightedUniformEmpiricalPath n x = √(n : ℝ) • rawPath := by
    ext t
    simp [rawPath, unweightedUniformEmpiricalPath_apply_of_pos hn]
  rw [unweightedUniformEmpiricalSup_eq_supAbsFunctional, hpath, supAbsFunctional_smul,
    abs_of_nonneg (Real.sqrt_nonneg _), supAbsFunctional_def, Set.image_univ]
  rfl

/-- Borel measurability of `unweightedUniformEmpiricalSup n : (Fin n → ℝ) → ℝ`. -/
theorem measurable_unweightedUniformEmpiricalSup (n : ℕ) :
    Measurable (unweightedUniformEmpiricalSup n) := by
  change Measurable fun x : Fin n → ℝ ↦ unweightedUniformEmpiricalSup n x
  simp_rw [unweightedUniformEmpiricalSup_eq_supAbsFunctional]
  exact continuous_supAbsFunctional.measurable.comp (measurable_unweightedUniformEmpiricalPath n)

/-- The earliest maximizing point
$\sigma_n = \min \{t \in [0, 1] : \max\{|u_n(t)|, |u_n(t-)|\} = W_n\}$ of $|u_n|$. -/
def unweightedUniformMaxLoc (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  sInf {t : ℝ | ∃ u : unitInterval, (u : ℝ) = t ∧
    max |unweightedUniformEmpiricalPath n x u|
      |(unweightedUniformEmpiricalPath n x).leftLim u| =
      unweightedUniformEmpiricalSup n x}

theorem unweightedUniformMaxLoc_def (n : ℕ) (x : Fin n → ℝ) :
    unweightedUniformMaxLoc n x =
      sInf {t : ℝ | ∃ u : unitInterval, (u : ℝ) = t ∧
        max |unweightedUniformEmpiricalPath n x u|
          |(unweightedUniformEmpiricalPath n x).leftLim u| =
          unweightedUniformEmpiricalSup n x} := by
  rfl

/-- Identification of `unweightedUniformMaxLoc` with `argmaxAbsFunctional` of
`unweightedUniformEmpiricalPath`. -/
@[simp, grind =]
theorem unweightedUniformMaxLoc_eq_argmaxAbsFunctional (n : ℕ) (x : Fin n → ℝ) :
    unweightedUniformMaxLoc n x =
      argmaxAbsFunctional (unweightedUniformEmpiricalPath n x) := by
  let f := unweightedUniformEmpiricalPath n x
  let S : Set ℝ := {t : ℝ | ∃ u : unitInterval, (u : ℝ) = t ∧
    max |f u| |f.leftLim u| = unweightedUniformEmpiricalSup n x}
  rw [unweightedUniformMaxLoc_def]
  change sInf S = argmaxAbsFunctional f
  rw [argmaxAbsFunctional_def, argmaxFunctional_def, ← argmaxAbsFunctionalI_def]
  let u₀ : unitInterval := argmaxAbsFunctionalI f
  have hu₀_mem : (u₀ : ℝ) ∈ S := ⟨u₀, rfl, by
    rw [unweightedUniformEmpiricalSup_eq_supAbsFunctional]
    exact max_abs_apply_leftLim_argmaxAbsFunctionalI f⟩
  have hle : ∀ t ∈ S, (u₀ : ℝ) ≤ t := by
    rintro t ⟨u, rfl, hu⟩
    rw [unweightedUniformEmpiricalSup_eq_supAbsFunctional] at hu
    exact Subtype.coe_le_coe.mpr (argmaxAbsFunctionalI_le_of_mem hu)
  exact le_antisymm (csInf_le ⟨(u₀ : ℝ), hle⟩ hu₀_mem) (le_csInf ⟨(u₀ : ℝ), hu₀_mem⟩ hle)

/-- At sample size `0`, `unweightedUniformMaxLoc 0 x` vanishes. -/
theorem unweightedUniformMaxLoc_zero (x : Fin 0 → ℝ) :
    unweightedUniformMaxLoc 0 x = 0 := by
  simp [unweightedUniformMaxLoc_eq_argmaxAbsFunctional]

/-- For every `n` and `x`, `unweightedUniformMaxLoc n x` lies in `[0, 1]`. -/
theorem unweightedUniformMaxLoc_mem_Icc (n : ℕ) (x : Fin n → ℝ) :
    unweightedUniformMaxLoc n x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unweightedUniformMaxLoc_eq_argmaxAbsFunctional]
  exact ⟨argmaxAbsFunctional_nonneg _, argmaxAbsFunctional_le_one _⟩

/-- The earliest maximizing point $\sigma_n$ viewed as an element of `unitInterval`. -/
def unweightedUniformMaxLocI (n : ℕ) (x : Fin n → ℝ) : unitInterval :=
  ⟨unweightedUniformMaxLoc n x, unweightedUniformMaxLoc_mem_Icc n x⟩

theorem unweightedUniformMaxLocI_def (n : ℕ) (x : Fin n → ℝ) :
    unweightedUniformMaxLocI n x =
      ⟨unweightedUniformMaxLoc n x, unweightedUniformMaxLoc_mem_Icc n x⟩ := by
  rfl

/-- Coercion of `unweightedUniformMaxLocI n x` to `ℝ`. -/
@[simp, grind =]
theorem coe_unweightedUniformMaxLocI (n : ℕ) (x : Fin n → ℝ) :
    (unweightedUniformMaxLocI n x : ℝ) = unweightedUniformMaxLoc n x := by
  rfl

/-- Identification of `unweightedUniformMaxLocI` with `argmaxAbsFunctionalI` of
`unweightedUniformEmpiricalPath`. -/
theorem unweightedUniformMaxLocI_eq_argmaxAbsFunctionalI (n : ℕ) (x : Fin n → ℝ) :
    unweightedUniformMaxLocI n x =
      argmaxAbsFunctionalI (unweightedUniformEmpiricalPath n x) := by
  ext
  rw [coe_unweightedUniformMaxLocI, unweightedUniformMaxLoc_eq_argmaxAbsFunctional,
    argmaxAbsFunctional_def, argmaxFunctional_def, argmaxAbsFunctionalI_def]

/-- Attainment at $\sigma_n$: $\max\{|u_n(\sigma_n)|, |u_n(\sigma_n-)|\} = W_n$. -/
theorem max_abs_apply_leftLim_unweightedUniformMaxLocI (n : ℕ) (x : Fin n → ℝ) :
    max |unweightedUniformEmpiricalPath n x (unweightedUniformMaxLocI n x)|
      |(unweightedUniformEmpiricalPath n x).leftLim (unweightedUniformMaxLocI n x)| =
      unweightedUniformEmpiricalSup n x := by
  rw [unweightedUniformMaxLocI_eq_argmaxAbsFunctionalI,
    unweightedUniformEmpiricalSup_eq_supAbsFunctional]
  exact max_abs_apply_leftLim_argmaxAbsFunctionalI (unweightedUniformEmpiricalPath n x)

/-- Minimality of $\sigma_n$: every $t \in [0, 1]$ attaining $\max\{|u_n(t)|, |u_n(t-)|\} = W_n$
satisfies $\sigma_n \le t$. -/
theorem unweightedUniformMaxLoc_le_of_eq {n : ℕ} {x : Fin n → ℝ} {t : unitInterval}
    (ht : max |unweightedUniformEmpiricalPath n x t|
      |(unweightedUniformEmpiricalPath n x).leftLim t| =
      unweightedUniformEmpiricalSup n x) :
    unweightedUniformMaxLoc n x ≤ (t : ℝ) := by
  rw [unweightedUniformMaxLoc_eq_argmaxAbsFunctional, argmaxAbsFunctional_def,
    argmaxFunctional_def, ← argmaxAbsFunctionalI_def]
  rw [unweightedUniformEmpiricalSup_eq_supAbsFunctional] at ht
  exact Subtype.coe_le_coe.mpr (argmaxAbsFunctionalI_le_of_mem ht)

/-- Borel measurability of `unweightedUniformMaxLoc n : (Fin n → ℝ) → ℝ`. -/
theorem measurable_unweightedUniformMaxLoc (n : ℕ) :
    Measurable (unweightedUniformMaxLoc n) := by
  change Measurable fun x : Fin n → ℝ ↦ unweightedUniformMaxLoc n x
  simp_rw [unweightedUniformMaxLoc_eq_argmaxAbsFunctional]
  exact measurable_argmaxAbsFunctional.comp (measurable_unweightedUniformEmpiricalPath n)

end UnweightedDefinitions

/-! ### 2. Measurability and continuity of $L = (a \circ |\cdot|, M \circ |\cdot|)$ -/

section JointSkorokhodFunctional

private lemma sSup_range_abs_eq_norm_continuous (γ : C(unitInterval, ℝ)) :
    sSup (Set.range fun t : unitInterval ↦ |γ t|) = ‖γ‖ := by
  let S : Set ℝ := Set.range fun t : unitInterval ↦ |γ t|
  have hne : S.Nonempty := Set.range_nonempty _
  have hbdd : BddAbove S := ⟨‖γ‖, by rintro _ ⟨t, rfl⟩; exact γ.norm_coe_le_norm t⟩
  have hnn : 0 ≤ sSup S := Real.sSup_nonneg (by rintro _ ⟨t, rfl⟩; exact abs_nonneg _)
  refine le_antisymm (csSup_le hne (by rintro _ ⟨t, rfl⟩; exact γ.norm_coe_le_norm t)) ?_
  refine (ContinuousMap.norm_le γ hnn).mpr fun t ↦ ?_
  rw [Real.norm_eq_abs]
  exact le_csSup hbdd ⟨t, rfl⟩

/-- The joint argmax-and-supremum modulus functional
$L(f) = (a(|f|), M(|f|)) = (\mathrm{argmaxAbsFunctional}(f), \mathrm{supAbsFunctional}(f))$
mapping $\mathcal{D}[0, 1]$ into $\mathbb{R}^2$. -/
def argmaxSupAbsFunctional (f : SkorokhodD01) : ℝ × ℝ :=
  (argmaxAbsFunctional f, supAbsFunctional f)

theorem argmaxSupAbsFunctional_def :
    argmaxSupAbsFunctional =
      fun f : SkorokhodD01 ↦ (argmaxAbsFunctional f, supAbsFunctional f) := by
  rfl

@[simp, grind =]
theorem argmaxSupAbsFunctional_apply (f : SkorokhodD01) :
    argmaxSupAbsFunctional f = (argmaxAbsFunctional f, supAbsFunctional f) := by
  rfl

/-- Functional representation $(\sigma_n, W_n) = L(u_n)$. -/
theorem unweightedMaxLoc_and_sup_eq_argmaxSupAbsFunctional (n : ℕ) (x : Fin n → ℝ) :
    (unweightedUniformMaxLoc n x, unweightedUniformEmpiricalSup n x) =
      argmaxSupAbsFunctional (unweightedUniformEmpiricalPath n x) := by
  simp [argmaxSupAbsFunctional_apply]

/-- On embedded continuous paths, `supAbsFunctional` coincides with the uniform norm `‖γ‖`. -/
@[scoped simp]
theorem supAbsFunctional_ofContinuous_eq_norm (γ : C(unitInterval, ℝ)) :
    supAbsFunctional (SkorokhodD01.ofContinuous γ) = ‖γ‖ := by
  rw [supAbsFunctional_def]
  simpa [SkorokhodD01.ofContinuous_apply] using sSup_range_abs_eq_norm_continuous γ

/-- On embedded continuous paths, `argmaxAbsFunctional` coincides with `continuousArgmaxAbs`. -/
@[scoped simp]
theorem argmaxAbsFunctional_ofContinuous_eq_continuousArgmaxAbs (γ : C(unitInterval, ℝ)) :
    argmaxAbsFunctional (SkorokhodD01.ofContinuous γ) = (continuousArgmaxAbs γ : ℝ) := by
  rw [argmaxAbsFunctional_ofContinuous, continuousArgmaxAbs_def, continuousArgmax_def]
  rfl

/-- Evaluation of `argmaxSupAbsFunctional` on an embedded continuous path
`γ : C(unitInterval, ℝ)`. -/
theorem argmaxSupAbsFunctional_ofContinuous (γ : C(unitInterval, ℝ)) :
    argmaxSupAbsFunctional (SkorokhodD01.ofContinuous γ) =
      ((continuousArgmaxAbs γ : ℝ), ‖γ‖) := by
  rw [argmaxSupAbsFunctional_apply, argmaxAbsFunctional_ofContinuous_eq_continuousArgmaxAbs,
    supAbsFunctional_ofContinuous_eq_norm]

/-- Borel measurability of $L = (a \circ |\cdot|, M \circ |\cdot|)$ on $\mathcal{D}[0, 1]$. -/
theorem measurable_argmaxSupAbsFunctional : Measurable argmaxSupAbsFunctional :=
  measurable_argmaxAbsFunctional.prodMk continuous_supAbsFunctional.measurable

/-- Continuity of $L = (a \circ |\cdot|, M \circ |\cdot|)$ at any embedded continuous path
$\gamma \in C[0, 1]$ whose modulus $|\gamma|$ attains its supremum $\|\gamma\|_\infty$ at a unique
point of $[0, 1]$. -/
theorem continuousAt_argmaxSupAbsFunctional_ofContinuous {γ : C(unitInterval, ℝ)}
    (hγ : ∃! t₀ : unitInterval, |γ t₀| = ‖γ‖) :
    ContinuousAt argmaxSupAbsFunctional (SkorokhodD01.ofContinuous γ) := by
  have hγ' : ∃! t₀ : unitInterval, |γ t₀| = sSup (Set.range fun t : unitInterval ↦ |γ t|) := by
    rwa [sSup_range_abs_eq_norm_continuous]
  exact (continuousAt_argmaxAbsFunctional_ofContinuous hγ').prodMk
    continuous_supAbsFunctional.continuousAt

/-- The joint functional $L = (a \circ |\cdot|, M \circ |\cdot|)$ is not continuous at the
constant path $1 \in C[0, 1]$, disproving unconditioned continuity of $L$ on $C[0, 1]$
(see `README.md#formalization-notes`). -/
theorem not_continuousAt_argmaxSupAbsFunctional_const_one :
    ¬ ContinuousAt argmaxSupAbsFunctional
        (SkorokhodD01.ofContinuous (ContinuousMap.const unitInterval 1)) := by
  have heq : SkorokhodD01.ofContinuous (ContinuousMap.const unitInterval 1) =
      SkorokhodD01.const 1 := by
    ext t
    rfl
  rw [heq]
  intro hcont
  exact not_continuousAt_argmaxAbsFunctional_const_one (continuous_fst.continuousAt.comp hcont)

/-- The joint functional $L = (a \circ |\cdot|, M \circ |\cdot|)$ is not continuous at the zero
path $0 \in C_0[0, 1]$ (which satisfies Brownian bridge boundary conditions $f(0) = f(1) = 0$):
the approximating paths $\gamma_n(t) = (n + 1)^{-1} t (1 - t) \in C_0[0, 1]$ satisfy
$\gamma_n(0) = \gamma_n(1) = 0$ and $\gamma_n \to 0$ uniformly (hence in $\mathcal{D}[0, 1]$),
yet the first coordinate of $L(\gamma_n)$ equals $1 / 2$ for every $n$ while that of $L(0)$
equals $0$ (see `README.md#formalization-notes`). -/
theorem not_continuousAt_argmaxSupAbsFunctional_zero :
    ¬ ContinuousAt argmaxSupAbsFunctional
        (SkorokhodD01.ofContinuous (0 : C(unitInterval, ℝ))) := by
  intro hcont
  let γ : ℕ → C(unitInterval, ℝ) := fun n ↦
    ⟨fun t : unitInterval ↦ ((n : ℝ) + 1)⁻¹ * ((t : ℝ) * (1 - (t : ℝ))),
      continuous_const.mul
        (continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val))⟩
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  have hγ_tendsto :
      Tendsto (fun n ↦ SkorokhodD01.ofContinuous (γ n)) atTop
        (𝓝 (SkorokhodD01.ofContinuous (0 : C(unitInterval, ℝ)))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hdist : ∀ n : ℕ,
        dist (SkorokhodD01.ofContinuous (γ n))
          (SkorokhodD01.ofContinuous (0 : C(unitInterval, ℝ))) ≤ ((n : ℝ) + 1)⁻¹ := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      refine dist_le_sup_abs _ _ (inv_nonneg.mpr hpos.le) fun t ↦ ?_
      rw [SkorokhodD01.ofContinuous_apply, SkorokhodD01.ofContinuous_apply,
        ContinuousMap.zero_apply, sub_zero]
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hprod_nn : 0 ≤ (t : ℝ) * (1 - (t : ℝ)) := mul_nonneg ht0 (sub_nonneg.mpr ht1)
      have hprod_le : (t : ℝ) * (1 - (t : ℝ)) ≤ 1 := by nlinarith
      change |((n : ℝ) + 1)⁻¹ * ((t : ℝ) * (1 - (t : ℝ)))| ≤ ((n : ℝ) + 1)⁻¹
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) hprod_nn)]
      calc
        ((n : ℝ) + 1)⁻¹ * ((t : ℝ) * (1 - (t : ℝ))) ≤ ((n : ℝ) + 1)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr hpos.le)
        _ = ((n : ℝ) + 1)⁻¹ := mul_one _
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact squeeze_zero (fun _ ↦ dist_nonneg) hdist hinv
  have hfst_tendsto :
      Tendsto (fun n ↦ (argmaxSupAbsFunctional (SkorokhodD01.ofContinuous (γ n))).1) atTop
        (𝓝 (argmaxSupAbsFunctional (SkorokhodD01.ofContinuous (0 : C(unitInterval, ℝ)))).1) :=
    (continuous_fst.continuousAt.comp hcont).tendsto.comp hγ_tendsto
  have hzero :
      (argmaxSupAbsFunctional (SkorokhodD01.ofContinuous (0 : C(unitInterval, ℝ)))).1 = 0 := by
    rw [argmaxSupAbsFunctional_apply, argmaxAbsFunctional_ofContinuous_eq_continuousArgmaxAbs,
      continuousArgmaxAbs_zero]
    rfl
  have hhalf : ∀ n : ℕ,
      (argmaxSupAbsFunctional (SkorokhodD01.ofContinuous (γ n))).1 = 1 / 2 := by
    intro n
    rw [argmaxSupAbsFunctional_apply, argmaxAbsFunctional_ofContinuous_eq_continuousArgmaxAbs]
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hval_half : |γ n half| = ((n : ℝ) + 1)⁻¹ * (1 / 4) := by
      have h1 : (half : ℝ) * (1 - (half : ℝ)) = 1 / 4 := by
        change (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4
        norm_num
      change |((n : ℝ) + 1)⁻¹ * ((half : ℝ) * (1 - (half : ℝ)))| = ((n : ℝ) + 1)⁻¹ * (1 / 4)
      rw [h1, abs_of_nonneg (by positivity)]
    have hnorm : ‖γ n‖ = ((n : ℝ) + 1)⁻¹ * (1 / 4) := by
      refine le_antisymm ?_ ?_
      · refine (ContinuousMap.norm_le (γ n) (by positivity)).mpr fun t ↦ ?_
        rw [Real.norm_eq_abs]
        have hprod_nn : 0 ≤ (t : ℝ) * (1 - (t : ℝ)) :=
          mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)
        have hprod_le : (t : ℝ) * (1 - (t : ℝ)) ≤ 1 / 4 := by
          nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]
        change |((n : ℝ) + 1)⁻¹ * ((t : ℝ) * (1 - (t : ℝ)))| ≤ ((n : ℝ) + 1)⁻¹ * (1 / 4)
        rw [abs_of_nonneg (mul_nonneg hpos.le hprod_nn)]
        exact mul_le_mul_of_nonneg_left hprod_le hpos.le
      · rw [← hval_half, ← Real.norm_eq_abs]
        exact (γ n).norm_coe_le_norm half
    have hspec := continuousArgmaxAbs_spec (γ n)
    set t₀ : unitInterval := continuousArgmaxAbs (γ n)
    rw [hnorm] at hspec
    have hprod_nn : 0 ≤ (t₀ : ℝ) * (1 - (t₀ : ℝ)) := mul_nonneg t₀.2.1 (sub_nonneg.mpr t₀.2.2)
    have hval_t₀ : |γ n t₀| = ((n : ℝ) + 1)⁻¹ * ((t₀ : ℝ) * (1 - (t₀ : ℝ))) := by
      change |((n : ℝ) + 1)⁻¹ * ((t₀ : ℝ) * (1 - (t₀ : ℝ)))| =
        ((n : ℝ) + 1)⁻¹ * ((t₀ : ℝ) * (1 - (t₀ : ℝ)))
      exact abs_of_nonneg (mul_nonneg hpos.le hprod_nn)
    rw [hval_t₀] at hspec
    have hprod_eq : (t₀ : ℝ) * (1 - (t₀ : ℝ)) = 1 / 4 := mul_left_cancel₀ hpos.ne' hspec
    have hsq : ((t₀ : ℝ) - 1 / 2) ^ 2 = 0 := by linarith
    have hsub : (t₀ : ℝ) - 1 / 2 = 0 := sq_eq_zero_iff.mp hsq
    linarith
  rw [hzero] at hfst_tendsto
  have hconst :
      Tendsto (fun n ↦ (argmaxSupAbsFunctional (SkorokhodD01.ofContinuous (γ n))).1) atTop
        (𝓝 (1 / 2 : ℝ)) := by
    simp_rw [hhalf]
    exact tendsto_const_nhds
  have hcontra : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique hconst hfst_tendsto
  norm_num at hcontra

end JointSkorokhodFunctional

/-! ### 3. Donsker's theorem and $(\sigma_n, W_n) \xrightarrow{\mathcal{D}} (T, W)$ -/

section DonskerAndContinuousMapping

private def clampCube01One (u : ℝ) : Cube01 1 :=
  fun _ : Fin 1 ↦ Set.projIcc 0 1 zero_le_one u

private lemma continuous_clampCube01One : Continuous clampCube01One :=
  continuous_pi fun _ ↦ continuous_projIcc

private lemma clampCube01One_mem_cubeQuadrant_iff_of_le_one {u : ℝ} (hu : u ≤ 1) (z : Cube01 1) :
    clampCube01One u ∈ cubeQuadrant z ↔ u ≤ (z 0 : ℝ) := by
  rw [mem_cubeQuadrant, Fin.forall_fin_one, ← Subtype.coe_le_coe]
  change (Set.projIcc 0 1 zero_le_one u : ℝ) ≤ (z 0 : ℝ) ↔ u ≤ (z 0 : ℝ)
  rw [Set.coe_projIcc, min_eq_right hu, max_le_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(z 0).2.1, h⟩⟩

private lemma cubeCdf_map_clampCube01One_uniformMeasure :
    cubeCdf ((uniformMeasure (0 : ℝ) 1).map clampCube01One) =
      cubeCdf (volume : Measure (Cube01 1)) := by
  ext z
  rw [cubeCdf_volume, Fin.prod_univ_one, cubeCdf_def, measureReal_def,
    Measure.map_apply continuous_clampCube01One.measurable (measurableSet_cubeQuadrant z)]
  have hae : (clampCube01One ⁻¹' cubeQuadrant z : Set ℝ) =ᵐ[uniformMeasure (0 : ℝ) 1]
      Set.Iic (z 0 : ℝ) := by
    filter_upwards [ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1)] with u hu
    exact clampCube01One_mem_cubeQuadrant_iff_of_le_one hu.2 z
  rw [measure_congr hae, ← measureReal_def]
  have hcdf := cdf_uniformMeasure (zero_lt_one' ℝ) (z 0 : ℝ)
  rw [ProbabilityTheory.cdf_eq_real] at hcdf
  rw [hcdf]
  rcases eq_or_lt_of_le (z 0).2.1 with hz0 | hz0
  · rw [← hz0]
    simp
  · rcases eq_or_lt_of_le (z 0).2.2 with hz1 | hz1
    · rw [hz1]
      simp
    · split_ifs with h1 h2
      · linarith
      · linarith
      · ring

private def sampleToCubeRow (n j : ℕ) (x : Fin n → ℝ) : Cube01 1 :=
  if hj : j < n then clampCube01One (x ⟨j, hj⟩) else 0

private lemma measurable_sampleToCubeRow (n j : ℕ) : Measurable (sampleToCubeRow n j) := by
  unfold sampleToCubeRow
  split_ifs with hj
  · exact continuous_clampCube01One.measurable.comp (measurable_pi_apply (⟨j, hj⟩ : Fin n))
  · exact measurable_const

private lemma unweightedPath_eq_cubeEmpiricalProcessD_of_le_one (n : ℕ) {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ≤ 1) (ν : Measure (Cube01 1)) [IsFiniteMeasure ν]
    (hν : cubeCdf ν = cubeCdf (volume : Measure (Cube01 1))) :
    unweightedUniformEmpiricalPath n x =
      cubeEmpiricalProcessD SkorokhodD01 n (sampleToCubeRow n) ν x := by
  ext t
  change unweightedUniformEmpiricalPath n x t =
    DavydovZitikisSpace.eval (cubeEmpiricalProcessD SkorokhodD01 n (sampleToCubeRow n) ν x)
      (fun _ : Fin 1 ↦ t)
  rw [eval_cubeEmpiricalProcessD, hν]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cubeEmpiricalProcess_zero]
  · rw [unweightedUniformEmpiricalPath_apply_of_pos hn, cubeEmpiricalProcess_def,
      cubeCdf_volume, Fin.prod_univ_one]
    congr 1
    congr 1
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [empiricalCdfOfFintype_apply, cubeEmpiricalCdf_def, Fintype.card_fin,
      ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (sampleToCubeRow n i.1 x ∈ cubeQuadrant (fun _ : Fin 1 ↦ t)) ↔
        x i ≤ (t : ℝ) := by
      have hrow : sampleToCubeRow n i.1 x = clampCube01One (x i) := by
        unfold sampleToCubeRow
        split_ifs with hlt
        · rfl
        · exact absurd i.2 hlt
      rw [hrow]
      exact clampCube01One_mem_cubeQuadrant_iff_of_le_one (hx i) (fun _ : Fin 1 ↦ t)
    by_cases hxt : x i ≤ (t : ℝ)
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hxt),
        cubeQuadrantIndicator_of_mem (hi.mpr hxt)]
      rfl
    · rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp hxt),
        cubeQuadrantIndicator_of_notMem (mt hi.mp hxt)]

/-- **Donsker's theorem in $\mathcal{D}[0, 1]$ for the unweighted uniform empirical process**:
for any triangular array $(X_{m, i})_{i < k_m}$ of row-wise independent $\mathrm{Uniform}(0, 1)$
random variables with $k_m \to \infty$, the unweighted empirical paths $u_{k_m}$ converge in
distribution in `SkorokhodD01` to a standard Brownian bridge embedded via
`SkorokhodD01.ofContinuous`. -/
theorem tendstoInDistribution_unweightedUniformEmpiricalPath
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {X : (m : ℕ) → Fin (k m) → Ω m → ℝ}
    (hX_indep : ∀ m, iIndepFun (X m) (P m))
    (hX_law : ∀ m i, HasLaw (X m i) (uniformMeasure 0 1) (P m)) :
    TendstoInDistribution
      (fun m ω ↦ unweightedUniformEmpiricalPath (k m) (fun i ↦ X m i ω))
      atTop SkorokhodD01.ofContinuous P
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
  let Q : (m : ℕ) → Measure (Fin (k m) → ℝ) :=
    fun m ↦ Measure.pi fun _ : Fin (k m) ↦ uniformMeasure (0 : ℝ) 1
  let Y : (m : ℕ) → ℕ → (Fin (k m) → ℝ) → Cube01 1 := fun m ↦ sampleToCubeRow (k m)
  have hY_meas (m j : ℕ) (_ : j < k m) : Measurable (Y m j) :=
    measurable_sampleToCubeRow (k m) j
  have hY0_prob (m : ℕ) : IsProbabilityMeasure ((Q m).map (Y m 0)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_sampleToCubeRow (k m) 0).aemeasurable).mpr inferInstance
  have hY_indep (m : ℕ) : iIndepFun ((Finset.range (k m)).restrict (Y m)) (Q m) := by
    have hcoord : iIndepFun (fun (i : Fin (k m)) (x : Fin (k m) → ℝ) ↦
        clampCube01One (x i)) (Q m) :=
      (iIndepFun_pi (μ := fun _ : Fin (k m) ↦ uniformMeasure (0 : ℝ) 1)
        fun _ ↦ measurable_id.aemeasurable).comp
        (fun _ ↦ clampCube01One) (fun _ ↦ continuous_clampCube01One.measurable)
    have hpre := hcoord.precomp
      (g := fun j : Finset.range (k m) ↦ (⟨j.1, Finset.mem_range.mp j.2⟩ : Fin (k m)))
      (fun a b hab ↦ Subtype.ext (Fin.ext_iff.mp hab))
    refine hpre.congr fun j ↦ Filter.Eventually.of_forall fun x ↦ ?_
    change clampCube01One (x ⟨j.1, Finset.mem_range.mp j.2⟩) = sampleToCubeRow (k m) j.1 x
    unfold sampleToCubeRow
    split_ifs with hj
    · rfl
    · exact absurd (Finset.mem_range.mp j.2) hj
  have hY_map (m j : ℕ) (hj : j < k m) :
      (Q m).map (Y m j) = (uniformMeasure (0 : ℝ) 1).map clampCube01One := by
    let idx : Fin (k m) := ⟨j, hj⟩
    have heq : Y m j = clampCube01One ∘ (fun x : Fin (k m) → ℝ ↦ x idx) := by
      ext x
      unfold Y sampleToCubeRow
      split_ifs
      rfl
    rw [heq, ← Measure.map_map continuous_clampCube01One.measurable
      (measurable_pi_apply idx),
      (measurePreserving_eval (fun _ : Fin (k m) ↦ uniformMeasure (0 : ℝ) 1) idx).map_eq]
  have hY_iid (m j : ℕ) (hj : j < k m) : (Q m).map (Y m j) = (Q m).map (Y m 0) := by
    rw [hY_map m j hj, hY_map m 0 (Nat.zero_le j |>.trans_lt hj)]
  have hJ : TendstoUniformly (fun m ↦ cubeCdf ((Q m).map (Y m 0)))
      (cubeCdf (volume : Measure (Cube01 1))) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
    filter_upwards [hk.eventually_gt_atTop 0] with m hm z
    rw [hY_map m 0 hm, cubeCdf_map_clampCube01One_uniformMeasure]
    simpa using hε
  have hD := tendstoInDistribution_cubeEmpiricalProcessD SkorokhodD01 hk hY_meas hY_indep hY_iid
    (μ := (volume : Measure (Cube01 1))) continuous_cubeCdf_volume hJ
  have hmap_bridge :
      (pinnedBridgeLaw (volume : Measure (Cube01 1)) continuous_cubeCdf_volume :
        Measure C(Cube01 1, ℝ)) =
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map
        continuousMapCube01OneEquiv.symm := by
    have h1 := map_continuousMapCube01OneEquiv_pinnedBridgeLaw_volume_eq_stdWienerChord
    have h2 : (fun w : C(unitInterval, ℝ) ↦ (⟨fun t : unitInterval ↦ w t - (t : ℝ) * w 1,
        w.continuous.sub (continuous_subtype_val.mul continuous_const)⟩ : C(unitInterval, ℝ))) =
        ⇑bridgeProjCLM := by ext w t; rfl
    rw [h2, ← coe_stdBrownianBridgeMeasure] at h1
    rw [← h1, Measure.map_map continuousMapCube01OneEquiv.symm.continuous.measurable
      continuousMapCube01OneEquiv.continuous.measurable]
    simp [Function.comp_def]
  have hlim_comp :
      (DavydovZitikisSpace.ofContinuous (l := 1) (D := SkorokhodD01) ∘
        continuousMapCube01OneEquiv.symm) = SkorokhodD01.ofContinuous := by
    ext γ t
    rfl
  have hofCont_meas : Measurable (SkorokhodD01.ofContinuous : C(unitInterval, ℝ) → SkorokhodD01) :=
    hlim_comp ▸ (DavydovZitikisSpace.continuous_ofContinuous (l := 1) (D := SkorokhodD01)).comp
      continuousMapCube01OneEquiv.symm.continuous |>.measurable
  have hlim_pm :
      (⟨(pinnedBridgeLaw (volume : Measure (Cube01 1)) continuous_cubeCdf_volume :
          Measure C(Cube01 1, ℝ)).map DavydovZitikisSpace.ofContinuous,
        (Measure.isProbabilityMeasure_map_iff hD.aemeasurable_limit).mpr inferInstance⟩ :
        ProbabilityMeasure SkorokhodD01) =
      ⟨(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map SkorokhodD01.ofContinuous,
        (Measure.isProbabilityMeasure_map_iff hofCont_meas.aemeasurable).mpr inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective <| by
      simp only [ProbabilityMeasure.coe_mk]
      rw [hmap_bridge, Measure.map_map
        (DavydovZitikisSpace.continuous_ofContinuous (l := 1) (D := SkorokhodD01)).measurable
        continuousMapCube01OneEquiv.symm.continuous.measurable, hlim_comp]
  have hrow_aemeas (m : ℕ) :
      AEMeasurable (fun ω ↦ unweightedUniformEmpiricalPath (k m) (fun i ↦ X m i ω)) (P m) :=
    (measurable_unweightedUniformEmpiricalPath (k m)).comp_aemeasurable
      ((hX_indep m).hasLaw_pi (hX_law m)).aemeasurable
  have hrow_pm (m : ℕ) :
      (⟨(Q m).map (fun x ↦
          cubeEmpiricalProcessD SkorokhodD01 (k m) (Y m) ((Q m).map (Y m 0)) x),
        (Measure.isProbabilityMeasure_map_iff (hD.forall_aemeasurable m)).mpr inferInstance⟩ :
        ProbabilityMeasure SkorokhodD01) =
      ⟨(P m).map (fun ω ↦ unweightedUniformEmpiricalPath (k m) (fun i ↦ X m i ω)),
        (Measure.isProbabilityMeasure_map_iff (hrow_aemeas m)).mpr inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.coe_mk]
    have hVec : HasLaw (fun ω i ↦ X m i ω) (Q m) (P m) := (hX_indep m).hasLaw_pi (hX_law m)
    have hP_eq : (P m).map (fun ω ↦ unweightedUniformEmpiricalPath (k m) (fun i ↦ X m i ω)) =
        (Q m).map (unweightedUniformEmpiricalPath (k m)) := by
      rw [show (fun ω ↦ unweightedUniformEmpiricalPath (k m) (fun i ↦ X m i ω)) =
          unweightedUniformEmpiricalPath (k m) ∘ (fun ω i ↦ X m i ω) from rfl,
        ← AEMeasurable.map_map_of_aemeasurable
          (measurable_unweightedUniformEmpiricalPath (k m)).aemeasurable hVec.aemeasurable,
        hVec.map_eq]
    rw [hP_eq]
    refine Measure.map_congr ?_
    rcases Nat.eq_zero_or_pos (k m) with hm0 | hm
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      have hlhs : cubeEmpiricalProcessD SkorokhodD01 (k m) (Y m) ((Q m).map (Y m 0)) x = 0 :=
        DavydovZitikisSpace.eval_injective (l := 1) (D := SkorokhodD01) <| funext fun z ↦ by
          have hsqrt0 : √((k m : ℝ)) = 0 := by rw [hm0]; simp
          rw [eval_cubeEmpiricalProcessD, cubeEmpiricalProcess_def, hsqrt0, zero_mul,
            DavydovZitikisSpace.eval_zero]
      have hrhs : unweightedUniformEmpiricalPath (k m) x = 0 := by
        rw [unweightedUniformEmpiricalPath_def]
        split_ifs with hpos
        · exact absurd (hm0 ▸ hpos) (Nat.not_lt_zero 0)
        · rfl
      exact hlhs.trans hrhs.symm
    · have hae_le : ∀ᵐ x ∂(Q m), ∀ i : Fin (k m), x i ≤ 1 :=
        ae_all_iff.mpr fun i ↦
          ((measurePreserving_eval (fun _ : Fin (k m) ↦ uniformMeasure (0 : ℝ) 1)
            i).quasiMeasurePreserving.ae (ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1))).mono
            fun _ hu ↦ hu.2
      have hcdf_eq : cubeCdf ((Q m).map (Y m 0)) = cubeCdf (volume : Measure (Cube01 1)) := by
        rw [hY_map m 0 hm, cubeCdf_map_clampCube01One_uniformMeasure]
      exact hae_le.mono fun x hx ↦
        (unweightedPath_eq_cubeEmpiricalProcessD_of_le_one (k m) hx _ hcdf_eq).symm
  exact
    { forall_aemeasurable := hrow_aemeas
      aemeasurable_limit := hofCont_meas.aemeasurable
      tendsto := (hlim_pm ▸ hD.tendsto).congr hrow_pm }

/-- **Joint convergence $(\sigma_n, W_n) \xrightarrow{\mathcal{D}} (T, W)$**: by Donsker's theorem
and the continuous mapping theorem for $L = (a \circ |\cdot|, M \circ |\cdot|)$ on
$\mathcal{D}[0, 1]$, the earliest maximizer and supremum of the unweighted uniform empirical
process converge jointly in distribution to $(T, W) = (a(|B|), \|B\|_\infty)$ under
`stdBrownianBridgeMeasure`. -/
theorem tendstoInDistribution_unweightedMaxLoc_and_sup
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {X : (m : ℕ) → Fin (k m) → Ω m → ℝ}
    (hX_indep : ∀ m, iIndepFun (X m) (P m))
    (hX_law : ∀ m i, HasLaw (X m i) (uniformMeasure 0 1) (P m)) :
    TendstoInDistribution
      (fun m ω ↦
        (unweightedUniformMaxLoc (k m) (fun i ↦ X m i ω),
          unweightedUniformEmpiricalSup (k m) (fun i ↦ X m i ω)))
      atTop
      (fun γ : C(unitInterval, ℝ) ↦ ((continuousArgmaxAbs γ : ℝ), ‖γ‖))
      P (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
  have hpath := tendstoInDistribution_unweightedUniformEmpiricalPath hk hX_indep hX_law
  have hcont : ∀ᵐ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      ContinuousAt argmaxSupAbsFunctional (SkorokhodD01.ofContinuous γ) :=
    ae_unique_maximizer_abs_stdBrownianBridgeMeasure.mono fun _ hγ ↦
      continuousAt_argmaxSupAbsFunctional_ofContinuous hγ
  have hcmt := hpath.comp_of_ae_continuousAt_eval measurable_argmaxSupAbsFunctional hcont
  simpa only [Function.comp_def, ← unweightedMaxLoc_and_sup_eq_argmaxSupAbsFunctional,
    argmaxSupAbsFunctional_ofContinuous] using hcmt

/-- Single-space i.i.d. specialization of `tendstoInDistribution_unweightedUniformEmpiricalPath`
for a sequence $(X_i)_{i \in \mathbb{N}}$ of independent $\mathrm{Uniform}(0, 1)$ random variables:
$u_n \xrightarrow{\mathcal{D}} B$ in `SkorokhodD01` as $n \to \infty$. -/
theorem tendstoInDistribution_unweightedUniformEmpiricalPath_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P) :
    TendstoInDistribution
      (fun n ω ↦ unweightedUniformEmpiricalPath n (fun i : Fin n ↦ X i.1 ω))
      atTop SkorokhodD01.ofContinuous (fun _ ↦ P)
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
  exact tendstoInDistribution_unweightedUniformEmpiricalPath tendsto_id
    (fun _ ↦ hX_indep.precomp Fin.val_injective) (fun _ i ↦ hX_law i.1)

/-- Single-space i.i.d. specialization of `tendstoInDistribution_unweightedMaxLoc_and_sup`:
$(\sigma_n, W_n) \xrightarrow{\mathcal{D}} (T, W)$ as $n \to \infty$. -/
theorem tendstoInDistribution_unweightedMaxLoc_and_sup_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P) :
    TendstoInDistribution
      (fun n ω ↦
        (unweightedUniformMaxLoc n (fun i : Fin n ↦ X i.1 ω),
          unweightedUniformEmpiricalSup n (fun i : Fin n ↦ X i.1 ω)))
      atTop
      (fun γ : C(unitInterval, ℝ) ↦ ((continuousArgmaxAbs γ : ℝ), ‖γ‖))
      (fun _ ↦ P) (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
  exact tendstoInDistribution_unweightedMaxLoc_and_sup tendsto_id
    (fun _ ↦ hX_indep.precomp Fin.val_injective) (fun _ i ↦ hX_law i.1)

end DonskerAndContinuousMapping

/-! ### 4. Almost-sure uniqueness of $T$ and non-independence of $(T, W)$ -/

section BrownianBridgeLimitContrast

/-- Almost surely under `stdBrownianBridgeMeasure`, $|B|$ attains its uniform norm $\|B\|_\infty$
at a unique point of $[0, 1]$, namely $T = \mathrm{continuousArgmaxAbs}(B)$. -/
theorem ae_unique_maximizer_abs_brownianBridge :
    ∀ᵐ γ : C(unitInterval, ℝ) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      (∃! t : unitInterval, |γ t| = ‖γ‖) ∧
        ∀ t : unitInterval, |γ t| = ‖γ‖ ↔ t = continuousArgmaxAbs γ := by
  refine ae_unique_maximizer_abs_stdBrownianBridgeMeasure.mono fun γ hγ ↦ ⟨hγ, fun t ↦ ?_⟩
  obtain ⟨t₀, _, huniq⟩ := hγ
  have harg : continuousArgmaxAbs γ = t₀ := huniq _ (continuousArgmaxAbs_spec γ)
  exact ⟨fun ht ↦ (huniq t ht).trans harg.symm, fun ht ↦ ht ▸ continuousArgmaxAbs_spec γ⟩

/-- **Non-independence of $(T, W)$ for the Brownian bridge**: in contrast to the asymptotic
independence of $(\tau_n, a_n V_n - b_n)$ in the standardized case, the limiting maximizer
$T = a(|B|)$ and supremum $W = \|B\|_\infty$ of the unweighted empirical process are not
independent under `stdBrownianBridgeMeasure`. -/
theorem not_indepFun_brownianBridge_argmaxAbs_and_norm :
    ¬ IndepFun (fun γ : C(unitInterval, ℝ) ↦ (continuousArgmaxAbs γ : ℝ))
      (fun γ : C(unitInterval, ℝ) ↦ ‖γ‖)
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
  exact not_indepFun_argmaxAbs_norm_stdBrownianBridgeMeasure
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Concrete non-vacuity realization on the countable product space
`(ℕ → ℝ, Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1)` jointly witnessing i.i.d. uniform
coordinate projections, Donsker convergence in `SkorokhodD01`, joint convergence
$(\sigma_n, W_n) \xrightarrow{\mathcal{D}} (T, W)$, almost-sure uniqueness of $T$, and
non-independence of $(T, W)$. -/
theorem exists_iid_uniform_unweightedMaxLoc_and_sup_convergence :
    let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
    iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) P₀ ∧
      (∀ i : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω i) (uniformMeasure 0 1) P₀) ∧
      TendstoInDistribution
        (fun n ω ↦ unweightedUniformEmpiricalPath n (fun i : Fin n ↦ ω i.1))
        atTop SkorokhodD01.ofContinuous (fun _ ↦ P₀)
        (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) ∧
      TendstoInDistribution
        (fun n ω ↦
          (unweightedUniformMaxLoc n (fun i : Fin n ↦ ω i.1),
            unweightedUniformEmpiricalSup n (fun i : Fin n ↦ ω i.1)))
        atTop
        (fun γ : C(unitInterval, ℝ) ↦ ((continuousArgmaxAbs γ : ℝ), ‖γ‖))
        (fun _ ↦ P₀) (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) ∧
      (∀ᵐ γ : C(unitInterval, ℝ) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
        ∃! t : unitInterval, |γ t| = ‖γ‖) ∧
      ¬ IndepFun (fun γ : C(unitInterval, ℝ) ↦ (continuousArgmaxAbs γ : ℝ))
        (fun γ : C(unitInterval, ℝ) ↦ ‖γ‖)
        (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
  intro P₀
  let X₀ : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hindep : iIndepFun X₀ P₀ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1)
  have hlaw : ∀ i : ℕ, HasLaw (X₀ i) (uniformMeasure 0 1) P₀ := fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1) i).hasLaw
  have hpath :=
    tendstoInDistribution_unweightedUniformEmpiricalPath_iid (P := P₀) (X := X₀) hindep hlaw
  have hpair :=
    tendstoInDistribution_unweightedMaxLoc_and_sup_iid (P := P₀) (X := X₀) hindep hlaw
  exact ⟨hindep, hlaw, hpath, hpair,
    ae_unique_maximizer_abs_stdBrownianBridgeMeasure,
    not_indepFun_brownianBridge_argmaxAbs_and_norm⟩

end BrownianBridgeLimitContrast

end Papers.arxiv_2512_17674
