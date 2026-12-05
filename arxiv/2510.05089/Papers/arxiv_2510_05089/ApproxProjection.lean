module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amira Abbas, Yanlin Chen, Tuyen Nguyen,
   Ronald de Wolf, "QuantumBoost: A lazy, yet fast, quantum algorithm for learning with weak
   hypotheses", arXiv:2510.05089v1, https://arxiv.org/abs/2510.05089v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2510_05089.Bregman
public import Papers.arxiv_2510_05089.QuantumSubroutines
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Classical and Quantum Approximate Bregman Projections (Lemma 11 & Theorem 16)

This module formalizes the noisy binary search algorithm for implicitly computing a
`ζ ε |X|`-approximate Bregman projection (`scaleClip c̃ N`) onto `Γ_ε`, instantiated with both:

1. **Classical uniform sampling** (**Lemma 11**, `lem:approx`, Barak–Hardt–Kale 2009,
   `main.tex:464-469`), proved via an elementary multiplicative Chernoff bound on
   `Cslib.Probability.PMF.pi` with runtime
   `O((t / (ε ζ²)) (log log (ρ / ζ) + log (1 / δ)) log (ρ / ζ))`.
2. **Quantum mean estimation** (**Theorem 16**, `thm:quantum_approx`, `main.tex:638-650`),
   instantiating each binary-search step with `mean_estimation` from `QuantumSubroutines` for
   runtime `O((t / (√ε ζ)) (log log (ρ / ζ) + log (1 / δ)) log (ρ / ζ))`.

## Main definitions

- `binSearchSteps`: step count `⌈log (4 ρ / ζ) / log 2⌉₊ + 1` of noisy binary search.
- `noisyBinSearchLoop`, `noisyBinSearch`: adaptive monadic (`PMF.bind`) noisy binary search on
  `[1, 1 + ρ]`.
- `classicalMeanEstPMF`, `classicalApproxProjPMF`: classical sample-mean estimator and approximate
  projection algorithm (`lem:approx`).
- `quantumMeanEstPMF`, `quantumApproxProjPMF`: quantum mean-estimation oracle and approximate
  projection algorithm (`thm:quantum_approx`).

## Main results

- `noisyBinSearch_correct`: generic correctness and union-bound error guarantee for noisy binary
  search with any `(ε, ζ, δ')`-accurate mean estimator family.
- `approx_bregman_classical`: **Lemma 11 (`lem:approx`, `main.tex:464-469`)**.
- `approx_bregman_quantum`: **Theorem 16 (`thm:quantum_approx`, `main.tex:638-650`)**.
-/

public section

open Finset Real
open scoped BigOperators ENNReal

namespace Papers.arxiv_2510_05089

/-! ### Adaptive Noisy Binary Search over `PMF` -/

section NoisyBinarySearch

/-- Number of bisection steps `⌈log (4 ρ / ζ) / log 2⌉₊ + 1` to shrink an interval of length `ρ`
to width at most `ζ / 4`. -/
noncomputable def binSearchSteps (ρ ζ : ℝ) : ℕ :=
  ⌈Real.log (4 * ρ / ζ) / Real.log 2⌉₊ + 1

/-- Adaptive `k`-step noisy binary search loop on `[l, r]` using randomized density oracle `est`
and decision threshold `τ`. -/
noncomputable def noisyBinSearchLoop (est : ℝ → PMF ℝ) (τ : ℝ) :
    ℕ → ℝ → ℝ → PMF (ℝ × ℝ)
  | 0, l, r => PMF.pure (l, r)
  | k + 1, l, r =>
      let m := (l + r) / 2
      (est m).bind fun μhat =>
        if τ < μhat then noisyBinSearchLoop est τ k l m
        else noisyBinSearchLoop est τ k m r

/-- Top-level adaptive noisy binary search on `[1, 1 + ρ]`. Performs one initial check at `c = 1`
(returning `1` immediately if `N` is already well inside `Γ_ε`), and otherwise bisects `[1, 1 + ρ]`
for `s` steps and returns the right endpoint `r_s`. -/
noncomputable def noisyBinSearch (est : ℝ → PMF ℝ) (τ : ℝ) (s : ℕ) (ρ : ℝ) : PMF ℝ :=
  (est 1).bind fun μ0 =>
    if τ < μ0 then PMF.pure 1
    else (noisyBinSearchLoop est τ s 1 (1 + ρ)).map Prod.snd

/-- Union bound for `PMF.bind`: if the first step avoids `G` with probability at most `δ₁`, and
for every `a ∈ G` the continuation hits `B` with probability at most `δ₂`, then the composition
hits `B` with probability at most `δ₁ + δ₂`. -/
theorem pmf_bind_toOuterMeasure_le {α β : Type*} (p : PMF α) (f : α → PMF β)
    (G : Set α) (B : Set β) {δ₁ δ₂ : ℝ≥0∞}
    (h1 : p.toOuterMeasure Gᶜ ≤ δ₁)
    (h2 : ∀ a ∈ G, (f a).toOuterMeasure B ≤ δ₂) :
    (p.bind f).toOuterMeasure B ≤ δ₁ + δ₂ := by
  classical
  have hbind : (p.bind f).toOuterMeasure B = ∑' a : α, p a * (f a).toOuterMeasure B := by
    simp_rw [PMF.toOuterMeasure_apply]
    calc ∑' b : β, B.indicator (p.bind f) b
        = ∑' b : β, ∑' a : α, p a * B.indicator (f a) b := by
          refine tsum_congr fun b => ?_
          by_cases hb : b ∈ B
          · rw [Set.indicator_of_mem hb, PMF.bind_apply]
            exact tsum_congr fun a => by rw [Set.indicator_of_mem hb]
          · rw [Set.indicator_of_notMem hb]
            simp only [Set.indicator_of_notMem hb, mul_zero, tsum_zero]
      _ = ∑' a : α, ∑' b : β, p a * B.indicator (f a) b := tsum_comm
      _ = ∑' a : α, p a * ∑' b : β, B.indicator (f a) b :=
          tsum_congr fun a => ENNReal.tsum_mul_left
  rw [hbind]
  have hsplit : ∑' a : α, p a * (f a).toOuterMeasure B ≤
      ∑' a : α, (Gᶜ.indicator p a + p a * δ₂) := by
    refine CompleteLattice.summable.tsum_le_tsum (fun a => ?_) CompleteLattice.summable
    by_cases ha : a ∈ G
    · have hle : p a * (f a).toOuterMeasure B ≤ p a * δ₂ := by
        have := h2 a ha; gcongr
      exact hle.trans le_add_self
    · have hmem : a ∈ Gᶜ := ha
      have hle1 : (f a).toOuterMeasure B ≤ 1 := by
        calc (f a).toOuterMeasure B ≤ (f a).toOuterMeasure Set.univ :=
              (f a).toOuterMeasure.mono (Set.subset_univ _)
          _ = 1 := by rw [PMF.toOuterMeasure_apply]; simp [(f a).tsum_coe]
      calc p a * (f a).toOuterMeasure B ≤ p a * 1 := by gcongr
        _ = Gᶜ.indicator p a := by simp [Set.indicator, hmem]
        _ ≤ Gᶜ.indicator p a + p a * δ₂ := le_self_add
  calc ∑' a : α, p a * (f a).toOuterMeasure B
      ≤ ∑' a : α, (Gᶜ.indicator p a + p a * δ₂) := hsplit
    _ = (∑' a : α, Gᶜ.indicator p a) + (∑' a : α, p a * δ₂) :=
        CompleteLattice.summable.tsum_add CompleteLattice.summable
    _ = p.toOuterMeasure Gᶜ + (∑' a : α, p a) * δ₂ := by
        rw [← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right]
    _ = p.toOuterMeasure Gᶜ + δ₂ := by rw [p.tsum_coe, one_mul]
    _ ≤ δ₁ + δ₂ := by gcongr

/-- Step-wise oracle accuracy predicate at scaling factor `c`: when `density (scaleClip c N) ≥ ε/2`
the estimate is within multiplicative error `ζ / 4`, and when `< ε / 2` it lies strictly below
`τ = (1 + ζ / 3) ε`. -/
def GoodDensityEst {X : Type*} [Fintype X] (N : X → ℝ) (ε ζ c μhat : ℝ) : Prop :=
  let g := density (scaleClip c N)
  (ε / 2 ≤ g → |μhat - g| ≤ (ζ / 4) * g) ∧
    (g < ε / 2 → μhat < (1 + ζ / 3) * ε)

private theorem goodDensityEst_gt {X : Type*} [Fintype X] {N : X → ℝ} {ε ζ c μhat : ℝ}
    (hε : 0 < ε) (hζ0 : 0 < ζ) (hgood : GoodDensityEst N ε ζ c μhat)
    (hgt : (1 + ζ / 3) * ε < μhat) :
    ε < density (scaleClip c N) := by
  set g := density (scaleClip c N)
  have hge : ε / 2 ≤ g := by
    by_contra hlt
    push Not at hlt
    linarith [hgood.2 hlt]
  have herr := hgood.1 hge
  have hhi : μhat ≤ (1 + ζ / 4) * g := by
    have := (abs_sub_le_iff.mp herr).1
    linarith
  have h1 : (1 + ζ / 3) * ε < (1 + ζ / 4) * g := lt_of_lt_of_le hgt hhi
  nlinarith

private theorem goodDensityEst_le {X : Type*} [Fintype X] {N : X → ℝ} {ε ζ c μhat : ℝ}
    (hε : 0 < ε) (hζ0 : 0 < ζ) (hζ1 : ζ < 1 / 2) (hgood : GoodDensityEst N ε ζ c μhat)
    (hle : μhat ≤ (1 + ζ / 3) * ε) :
    density (scaleClip c N) ≤ (1 + 2 * ζ / 3) * ε := by
  set g := density (scaleClip c N)
  rcases lt_or_ge g (ε / 2) with hlt | hge
  · nlinarith
  · have herr := hgood.1 hge
    have hlo : (1 - ζ / 4) * g ≤ μhat := by
      have := (abs_sub_le_iff.mp herr).2
      linarith
    have h1 : (1 - ζ / 4) * g ≤ (1 + ζ / 3) * ε := hlo.trans hle
    have h2 : (1 + ζ / 3) ≤ (1 + 2 * ζ / 3) * (1 - ζ / 4) := by nlinarith
    have h3 : (1 - ζ / 4) * g ≤ (1 - ζ / 4) * ((1 + 2 * ζ / 3) * ε) := by
      calc (1 - ζ / 4) * g ≤ (1 + ζ / 3) * ε := h1
        _ ≤ (1 + 2 * ζ / 3) * (1 - ζ / 4) * ε := by nlinarith
        _ = (1 - ζ / 4) * ((1 + 2 * ζ / 3) * ε) := by ring
    have hpos : 0 < 1 - ζ / 4 := by linarith
    exact le_of_mul_le_mul_left h3 hpos

private theorem supportCard_ge_of_bregmanProjection {X : Type*} [Fintype X] [Nonempty X]
    {ε c : ℝ} {N Mstar : X → ℝ} (hN : IsDiscreteMeasure N)
    (hMstar : Mstar = scaleClip c N) (hproj : IsBregmanProjection ε N Mstar) :
    ε * (Fintype.card X : ℝ) ≤ (supportCard N : ℝ) := by
  refine (weight_ge_mul_card_of_isHighDensity hproj.1).trans
    (weight_le_supportCard hproj.1.1 fun x hx => ?_)
  have hNx0 : N x = 0 := le_antisymm hx (hN x).1
  rw [hMstar, scaleClip_zero_of_eq_zero hNx0]

/-- Loop invariant theorem for `noisyBinSearchLoop`. -/
private theorem noisyBinSearchLoop_correct {X : Type*} [Fintype X] {N : X → ℝ}
    {ε ζ ρ δ' : ℝ} (hε : 0 < ε) (hζ0 : 0 < ζ) (hζ1 : ζ < 1 / 2) (hδ' : 0 ≤ δ')
    (est : ℝ → PMF ℝ)
    (hest : ∀ c : ℝ, 1 ≤ c → c ≤ 1 + ρ →
      (est c).toOuterMeasure {μhat | ¬ GoodDensityEst N ε ζ c μhat} ≤ ENNReal.ofReal δ') :
    ∀ (k : ℕ) (l r : ℝ),
      1 ≤ l → l ≤ r → r ≤ 1 + ρ →
      density (scaleClip l N) ≤ (1 + 2 * ζ / 3) * ε →
      ε ≤ density (scaleClip r N) →
      (noisyBinSearchLoop est ((1 + ζ / 3) * ε) k l r).toOuterMeasure
        {p : ℝ × ℝ | ¬ (1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 + ρ ∧
          p.2 - p.1 = (r - l) / (2 : ℝ) ^ k ∧
          density (scaleClip p.1 N) ≤ (1 + 2 * ζ / 3) * ε ∧
          ε ≤ density (scaleClip p.2 N))} ≤ ENNReal.ofReal ((k : ℝ) * δ') := by
  intro k
  induction k with
  | zero =>
    intro l r hl hlr hr hgl hgr
    simp only [noisyBinSearchLoop, pow_zero, div_one, Nat.cast_zero, zero_mul, ENNReal.ofReal_zero]
    rw [PMF.toOuterMeasure_pure_apply]
    simp [hl, hlr, hr, hgl, hgr]
  | succ k ih =>
    intro l r hl hlr hr hgl hgr
    set m : ℝ := (l + r) / 2
    have hm_lo : 1 ≤ m := by simp only [m]; linarith
    have hm_hi : m ≤ 1 + ρ := by simp only [m]; linarith
    have hlm : l ≤ m := by simp only [m]; linarith
    have hmr : m ≤ r := by simp only [m]; linarith
    have hwidth_l : (m - l) / (2 : ℝ) ^ k = (r - l) / (2 : ℝ) ^ (k + 1) := by
      simp only [m, pow_succ]; ring
    have hwidth_r : (r - m) / (2 : ℝ) ^ k = (r - l) / (2 : ℝ) ^ (k + 1) := by
      simp only [m, pow_succ]; ring
    simp only [noisyBinSearchLoop]
    set B : Set (ℝ × ℝ) := {p : ℝ × ℝ | ¬ (1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 + ρ ∧
      p.2 - p.1 = (r - l) / (2 : ℝ) ^ (k + 1) ∧
      density (scaleClip p.1 N) ≤ (1 + 2 * ζ / 3) * ε ∧
      ε ≤ density (scaleClip p.2 N))}
    have hbind := pmf_bind_toOuterMeasure_le (est m)
      (fun μhat => if (1 + ζ / 3) * ε < μhat
        then noisyBinSearchLoop est ((1 + ζ / 3) * ε) k l m
        else noisyBinSearchLoop est ((1 + ζ / 3) * ε) k m r)
      {μhat | GoodDensityEst N ε ζ m μhat} B
      (by simpa only [Set.compl_ofPred] using hest m hm_lo hm_hi)
      (fun μhat hgood => by
        split_ifs with hgt
        · have hgm : ε ≤ density (scaleClip m N) := (goodDensityEst_gt hε hζ0 hgood hgt).le
          simpa only [B, hwidth_l] using ih l m hl hlm hm_hi hgl hgm
        · push Not at hgt
          have hgm : density (scaleClip m N) ≤ (1 + 2 * ζ / 3) * ε :=
            goodDensityEst_le hε hζ0 hζ1 hgood hgt
          simpa only [B, hwidth_r] using ih m r hm_lo hmr hr hgm hgr)
    refine hbind.trans ?_
    rw [← ENNReal.ofReal_add hδ' (mul_nonneg (Nat.cast_nonneg k) hδ')]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast; linarith

/-- **Generic correctness of adaptive noisy binary search (`noisyBinSearch`)**:
If `M* = scaleClip c N` is the exact Bregman projection of `N` onto `Γ_ε` with `c ∈ [1, 1 + ρ]`,
and `est` is a family of randomized density estimators failing with probability at most
`δ' = δ / (s + 1)` at each `c ∈ [1, 1 + ρ]` where `s = binSearchSteps ρ ζ`, then `noisyBinSearch`
returns `c̃ ∈ [1, 1 + ρ]` with probability at least `1 - δ` such that:
1. `scaleClip c̃ N` is a `ζ ε |X|`-approximate Bregman projection of `M*` onto `Γ_ε`;
2. `ε ≤ density (scaleClip c̃ N)`;
3. If additionally `density N ≤ (1 + ζ) * ε`, then `density (scaleClip c̃ N) ≤ (1 + ζ) * ε`. -/
theorem noisyBinSearch_correct {X : Type*} [Fintype X] [Nonempty X]
    {N Mstar : X → ℝ} {ε ζ ρ c δ : ℝ}
    (hε : 0 < ε) (hζ0 : 0 < ζ) (hζ1 : ζ < 1 / 2) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hN : IsDiscreteMeasure N)
    (hc2 : c ≤ 1 + ρ)
    (hMstar : Mstar = scaleClip c N)
    (hproj : IsBregmanProjection ε N Mstar)
    (est : ℝ → PMF ℝ)
    (hest : ∀ x : ℝ, 1 ≤ x → x ≤ 1 + ρ →
      (est x).toOuterMeasure {μhat | ¬ GoodDensityEst N ε ζ x μhat} ≤
        ENNReal.ofReal (δ / ((binSearchSteps ρ ζ + 1 : ℕ) : ℝ))) :
    let s := binSearchSteps ρ ζ
    ((noisyBinSearch est ((1 + ζ / 3) * ε) s ρ).toOuterMeasure
      {ctilde : ℝ | ¬ (1 ≤ ctilde ∧ ctilde ≤ 1 + ρ ∧
        IsApproxBregmanProjection ε (ζ * ε * (Fintype.card X : ℝ)) Mstar (scaleClip ctilde N) ∧
        ε ≤ density (scaleClip ctilde N) ∧
        (density N ≤ (1 + ζ) * ε → density (scaleClip ctilde N) ≤ (1 + ζ) * ε))}).toReal ≤ δ := by
  intro s
  set δ' : ℝ := δ / ((s + 1 : ℕ) : ℝ)
  have hs1_pos : (0 : ℝ) < (s + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos s)
  have hδ'_nonneg : 0 ≤ δ' := div_nonneg hδ.le hs1_pos.le
  have hsupp : ε * (Fintype.card X : ℝ) ≤ (supportCard N : ℝ) :=
    supportCard_ge_of_bregmanProjection hN hMstar hproj
  set Bad : Set ℝ := {ctilde : ℝ | ¬ (1 ≤ ctilde ∧ ctilde ≤ 1 + ρ ∧
    IsApproxBregmanProjection ε (ζ * ε * (Fintype.card X : ℝ)) Mstar (scaleClip ctilde N) ∧
    ε ≤ density (scaleClip ctilde N) ∧
    (density N ≤ (1 + ζ) * ε → density (scaleClip ctilde N) ≤ (1 + ζ) * ε))}
  have hpow : 4 * ρ / ζ ≤ (2 : ℝ) ^ s := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hs_ge : Real.log (4 * ρ / ζ) / Real.log 2 ≤ (s : ℝ) := by
      simp only [s, binSearchSteps, Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil (Real.log (4 * ρ / ζ) / Real.log 2)]
    have hmul : Real.log (4 * ρ / ζ) ≤ (s : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp hs_ge
    calc 4 * ρ / ζ = Real.exp (Real.log (4 * ρ / ζ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((s : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hmul
      _ = (2 : ℝ) ^ s := by
          rw [mul_comm, ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast]
  have hwidth : ρ / (2 : ℝ) ^ s ≤ ζ / 4 := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ s := pow_pos two_pos s
    rw [div_le_div_iff₀ h2pos four_pos]
    have h1 := (div_le_iff₀ hζ0).mp hpow
    linarith
  have hgr : ε ≤ density (scaleClip (1 + ρ) N) := by
    have h1 : ε ≤ density Mstar := hproj.1.2
    rw [hMstar] at h1
    exact h1.trans (density_scaleClip_mono hc2 (fun x => (hN x).1))
  have hENN : (noisyBinSearch est ((1 + ζ / 3) * ε) s ρ).toOuterMeasure Bad ≤
      ENNReal.ofReal δ := by
    rw [noisyBinSearch]
    have hbind := pmf_bind_toOuterMeasure_le (est 1)
      (fun μ0 => if (1 + ζ / 3) * ε < μ0 then PMF.pure 1
        else (noisyBinSearchLoop est ((1 + ζ / 3) * ε) s 1 (1 + ρ)).map Prod.snd)
      {μ0 | GoodDensityEst N ε ζ 1 μ0} Bad
      (δ₁ := ENNReal.ofReal δ') (δ₂ := ENNReal.ofReal ((s : ℝ) * δ'))
      (by simpa only [Set.compl_ofPred] using hest 1 le_rfl (by linarith))
      (fun μ0 hgood0 => by
        split_ifs with hgt0
        · -- Case 1: `g(1) > ε`, so `N ∈ Γ_ε`, `M* = N = scaleClip 1 N`, and returning `1` is exact!
          have hg1 : ε < density (scaleClip 1 N) := goodDensityEst_gt hε hζ0 hgood0 hgt0
          have hg1_N : ε < density N := by rwa [scaleClip_one hN] at hg1
          obtain ⟨M₀, -, huniq⟩ := existsUnique_bregmanProjection hε hN hsupp
          have hMseq : Mstar = N :=
            (huniq Mstar hproj).trans (huniq N (isBregmanProjection_self ⟨hN, hg1_N.le⟩)).symm
          have h1_good : (1 : ℝ) ∉ Bad := by
            simp only [Bad, Set.mem_ofPred_eq, not_not]
            refine ⟨le_rfl, by linarith, ?_, hg1.le, fun hle => by rwa [scaleClip_one hN]⟩
            rw [scaleClip_one hN, hMseq]
            refine ⟨⟨hN, hg1_N.le⟩, fun M _ => le_self_add⟩
          rw [PMF.toOuterMeasure_pure_apply]
          simp [h1_good]
        · -- Case 2: `g(1) ≤ (1 + 2ζ/3) ε`, so the bisection invariant holds on `[1, 1 + ρ]`.
          push Not at hgt0
          have hg1 : density (scaleClip 1 N) ≤ (1 + 2 * ζ / 3) * ε :=
            goodDensityEst_le hε hζ0 hζ1 hgood0 hgt0
          have hloop := noisyBinSearchLoop_correct hε hζ0 hζ1 hδ'_nonneg est hest s 1 (1 + ρ)
            le_rfl (by linarith) le_rfl hg1 hgr
          have hmap : ((noisyBinSearchLoop est ((1 + ζ / 3) * ε) s 1 (1 + ρ)).map
              Prod.snd).toOuterMeasure Bad =
              (noisyBinSearchLoop est ((1 + ζ / 3) * ε) s 1 (1 + ρ)).toOuterMeasure
                (Prod.snd ⁻¹' Bad) := by
            rw [PMF.toOuterMeasure_map_apply]
          rw [hmap]
          have hsub : Prod.snd ⁻¹' Bad ⊆
              {p : ℝ × ℝ | ¬ (1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 + ρ ∧
                p.2 - p.1 = (1 + ρ - 1) / (2 : ℝ) ^ s ∧
                density (scaleClip p.1 N) ≤ (1 + 2 * ζ / 3) * ε ∧
                ε ≤ density (scaleClip p.2 N))} := by
            intro p hp hok
            obtain ⟨hl1, hlr, hr2, hdiff, hgl, hgr'⟩ := hok
            have hdiff' : p.2 - p.1 ≤ ζ / 4 := by
              rw [hdiff, add_sub_cancel_left]; exact hwidth
            have hrat : p.2 / p.1 ≤ 1 + ζ / 4 := by
              have hlpos : 0 < p.1 := lt_of_lt_of_le zero_lt_one hl1
              rw [div_le_iff₀ hlpos]
              nlinarith
            have hdens_hi : density (scaleClip p.2 N) ≤ (1 + ζ) * ε := by
              have hsubh := density_scaleClip_le_mul_div (lt_of_lt_of_le zero_lt_one hl1) hlr N
              have hg_nonneg : 0 ≤ density (scaleClip p.1 N) :=
                div_nonneg (Finset.sum_nonneg fun x _ =>
                  (scaleClip_isDiscreteMeasure (by linarith) (fun y => (hN y).1) x).1)
                  (Nat.cast_nonneg _)
              have hprod : (p.2 / p.1) * density (scaleClip p.1 N) ≤
                  (1 + ζ / 4) * ((1 + 2 * ζ / 3) * ε) :=
                mul_le_mul hrat hgl hg_nonneg (by positivity)
              have hcoeff : (1 + ζ / 4) * (1 + 2 * ζ / 3) ≤ 1 + ζ := by nlinarith
              calc density (scaleClip p.2 N)
                  ≤ (p.2 / p.1) * density (scaleClip p.1 N) := hsubh
                _ ≤ (1 + ζ / 4) * ((1 + 2 * ζ / 3) * ε) := hprod
                _ = ((1 + ζ / 4) * (1 + 2 * ζ / 3)) * ε := by ring
                _ ≤ (1 + ζ) * ε := mul_le_mul_of_nonneg_right hcoeff hε.le
            have happrox := isApproxBregmanProjection_scaleClip hε hζ0.le (hl1.trans hlr) hN hsupp
              hproj hgr' hdens_hi
            exact hp ⟨hl1.trans hlr, hr2, happrox, hgr', fun _ => hdens_hi⟩
          exact ((noisyBinSearchLoop est ((1 + ζ / 3) * ε) s 1 (1 + ρ)).toOuterMeasure.mono
            hsub).trans hloop)
    refine hbind.trans ?_
    rw [← ENNReal.ofReal_add hδ'_nonneg (mul_nonneg (Nat.cast_nonneg s) hδ'_nonneg)]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : δ' + (s : ℝ) * δ' = δ := by
      simp only [δ']; push_cast; field_simp [hs1_pos.ne']; ring
    linarith
  calc ((noisyBinSearch est ((1 + ζ / 3) * ε) s ρ).toOuterMeasure Bad).toReal
      ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
    _ = δ := ENNReal.toReal_ofReal hδ.le

end NoisyBinarySearch

/-! ### Multiplicative Chernoff Bound and Classical Approximate Projection (Lemma 11) -/

section ClassicalApproxProj

/-- Elementary convexity inequality: for `x ∈ [0, 1]` and `t ∈ ℝ`,
`exp (t * x) ≤ 1 + (exp t - 1) * x`. -/
private theorem exp_mul_le_linear {t x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (t * x) ≤ 1 + (Real.exp t - 1) * x := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t) (sub_nonneg.mpr hx1) hx0
    (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm] at h
  linarith

/-- Elementary upper bound `exp u ≤ 1 + u + (3 / 2) * u^2` for `0 ≤ u ≤ 1 / 3`. -/
private theorem exp_le_quad_third {u : ℝ} (hu1 : u ≤ 1 / 3) :
    Real.exp u ≤ 1 + u + (3 / 2 : ℝ) * u ^ 2 := by
  have hpos : 0 < 1 - u := by linarith
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h2 : Real.exp u ≤ 1 / (1 - u) := by
    rw [le_div_iff₀ hpos]
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have h3 : 1 / (1 - u) ≤ 1 + u + (3 / 2 : ℝ) * u ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg u]
  exact h2.trans h3

/-- Elementary upper bound `exp (-u) ≤ 1 - u + u^2 / 2` for `0 ≤ u`. -/
private theorem exp_neg_le_quad {u : ℝ} (hu0 : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hsum : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu0 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_mul, div_one, zero_add] at h
    linarith
  have hpos : 0 < 1 + u + u ^ 2 / 2 := by positivity
  have h1 : Real.exp (-u) ≤ 1 / (1 + u + u ^ 2 / 2) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hpos hsum
  have h2 : 1 / (1 + u + u ^ 2 / 2) ≤ 1 - u + u ^ 2 / 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg (u ^ 2)]
  exact h1.trans h2

/-- MGF factorization for i.i.d. uniform draws on `X` via `Cslib.Probability.PMF.pi`. -/
private theorem pi_uniform_expect_prod {X : Type*} [Fintype X] [Nonempty X] (K : ℕ)
    (g : X → ℝ) :
    let u : PMF X := Cslib.Probability.PMF.uniformOfFintype X
    let p : PMF (Fin K → X) := Cslib.Probability.PMF.pi fun _ : Fin K => u
    ∑ ω : Fin K → X, (p ω).toReal * (∏ r : Fin K, g (ω r)) =
      ((∑ x : X, g x) / (Fintype.card X : ℝ)) ^ K := by
  intro u p
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hu : ∀ x : X, (u x).toReal = (Fintype.card X : ℝ)⁻¹ := fun x => by
    simp only [u, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  have hp : ∀ ω : Fin K → X, (p ω).toReal = ∏ r : Fin K, (u (ω r)).toReal := fun ω => by
    simp only [p, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  have hrew : ∑ ω : Fin K → X, (p ω).toReal * (∏ r : Fin K, g (ω r)) =
      ∑ ω : Fin K → X, ∏ r : Fin K, ((u (ω r)).toReal * g (ω r)) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hp ω, Finset.prod_mul_distrib]
  rw [hrew, ← Fintype.prod_sum (fun (_ : Fin K) (x : X) => (u x).toReal * g x)]
  simp only [hu, ← Finset.mul_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; ring

/-- Exponential Markov inequality on `Fin K → X` under `p`. -/
private theorem pmf_chernoff_upper {X : Type*} [Fintype X] [Nonempty X] {K : ℕ}
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {t thresh : ℝ} (ht : 0 < t) :
    let u : PMF X := Cslib.Probability.PMF.uniformOfFintype X
    let p : PMF (Fin K → X) := Cslib.Probability.PMF.pi fun _ : Fin K => u
    let μ : ℝ := (∑ x : X, f x) / (Fintype.card X : ℝ)
    (p.toOuterMeasure {ω | thresh ≤ ∑ r : Fin K, f (ω r)}).toReal ≤
      Real.exp ((K : ℝ) * (Real.exp t - 1) * μ - t * thresh) := by
  classical
  intro u p μ
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hmarkov : (p.toOuterMeasure {ω | thresh ≤ ∑ r : Fin K, f (ω r)}).toReal ≤
      Real.exp (-(t * thresh)) *
        ∑ ω : Fin K → X, (p ω).toReal * Real.exp (t * ∑ r : Fin K, f (ω r)) := by
    rw [PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum (fun ω _ => by
        by_cases h : ω ∈ {ω : Fin K → X | thresh ≤ ∑ r : Fin K, f (ω r)}
        · simp [Set.indicator, h, PMF.apply_ne_top]
        · simp [Set.indicator, h]),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : thresh ≤ ∑ r : Fin K, f (ω r)
    · simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte]
      have h1 : 1 ≤ Real.exp (-(t * thresh)) * Real.exp (t * ∑ r : Fin K, f (ω r)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      have hp0 : 0 ≤ (p ω).toReal := ENNReal.toReal_nonneg
      calc (p ω).toReal = (p ω).toReal * 1 := (mul_one _).symm
        _ ≤ (p ω).toReal * (Real.exp (-(t * thresh)) *
              Real.exp (t * ∑ r : Fin K, f (ω r))) := mul_le_mul_of_nonneg_left h1 hp0
        _ = Real.exp (-(t * thresh)) *
              ((p ω).toReal * Real.exp (t * ∑ r : Fin K, f (ω r))) := by ring
    · simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte, ENNReal.toReal_zero]
      positivity
  have hmgf : ∑ ω : Fin K → X, (p ω).toReal * Real.exp (t * ∑ r : Fin K, f (ω r)) =
      ((∑ x : X, Real.exp (t * f x)) / (Fintype.card X : ℝ)) ^ K := by
    have hprod : ∀ ω : Fin K → X,
        Real.exp (t * ∑ r : Fin K, f (ω r)) = ∏ r : Fin K, Real.exp (t * f (ω r)) := fun ω => by
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod]
    exact pi_uniform_expect_prod K (fun x => Real.exp (t * f x))
  have hlin : (∑ x : X, Real.exp (t * f x)) / (Fintype.card X : ℝ) ≤
      Real.exp ((Real.exp t - 1) * μ) := by
    have hsum_le : ∑ x : X, Real.exp (t * f x) ≤
        (Fintype.card X : ℝ) + (Real.exp t - 1) * ∑ x : X, f x := by
      calc ∑ x : X, Real.exp (t * f x)
          ≤ ∑ x : X, (1 + (Real.exp t - 1) * f x) :=
            Finset.sum_le_sum fun x _ => exp_mul_le_linear (hf x).1 (hf x).2
        _ = (Fintype.card X : ℝ) + (Real.exp t - 1) * ∑ x : X, f x := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              ← Finset.mul_sum]
    have hdiv : (∑ x : X, Real.exp (t * f x)) / (Fintype.card X : ℝ) ≤
        1 + (Real.exp t - 1) * μ := by
      simp only [μ]
      rw [div_le_iff₀ hcard]
      have hmul : (1 + (Real.exp t - 1) * ((∑ x : X, f x) / (Fintype.card X : ℝ))) *
          (Fintype.card X : ℝ) = (Fintype.card X : ℝ) + (Real.exp t - 1) * ∑ x : X, f x := by
        field_simp [hcard.ne']
      linarith
    exact hdiv.trans (by linarith [Real.add_one_le_exp ((Real.exp t - 1) * μ)])
  calc (p.toOuterMeasure {ω | thresh ≤ ∑ r : Fin K, f (ω r)}).toReal
      ≤ Real.exp (-(t * thresh)) *
          ((∑ x : X, Real.exp (t * f x)) / (Fintype.card X : ℝ)) ^ K := by
        rw [← hmgf]; exact hmarkov
    _ ≤ Real.exp (-(t * thresh)) * (Real.exp ((Real.exp t - 1) * μ)) ^ K := by
        gcongr
    _ = Real.exp ((K : ℝ) * (Real.exp t - 1) * μ - t * thresh) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- Exponential Markov lower-tail inequality on `Fin K → X`. -/
private theorem pmf_chernoff_lower {X : Type*} [Fintype X] [Nonempty X] {K : ℕ}
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {t thresh : ℝ} (ht : 0 < t) :
    let u : PMF X := Cslib.Probability.PMF.uniformOfFintype X
    let p : PMF (Fin K → X) := Cslib.Probability.PMF.pi fun _ : Fin K => u
    let μ : ℝ := (∑ x : X, f x) / (Fintype.card X : ℝ)
    (p.toOuterMeasure {ω | ∑ r : Fin K, f (ω r) ≤ thresh}).toReal ≤
      Real.exp ((K : ℝ) * (Real.exp (-t) - 1) * μ + t * thresh) := by
  classical
  intro u p μ
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hmarkov : (p.toOuterMeasure {ω | ∑ r : Fin K, f (ω r) ≤ thresh}).toReal ≤
      Real.exp (t * thresh) *
        ∑ ω : Fin K → X, (p ω).toReal * Real.exp ((-t) * ∑ r : Fin K, f (ω r)) := by
    rw [PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum (fun ω _ => by
        by_cases h : ω ∈ {ω : Fin K → X | ∑ r : Fin K, f (ω r) ≤ thresh}
        · simp [Set.indicator, h, PMF.apply_ne_top]
        · simp [Set.indicator, h]),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : ∑ r : Fin K, f (ω r) ≤ thresh
    · simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte]
      have h1 : 1 ≤ Real.exp (t * thresh) * Real.exp ((-t) * ∑ r : Fin K, f (ω r)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      have hp0 : 0 ≤ (p ω).toReal := ENNReal.toReal_nonneg
      calc (p ω).toReal = (p ω).toReal * 1 := (mul_one _).symm
        _ ≤ (p ω).toReal * (Real.exp (t * thresh) *
              Real.exp ((-t) * ∑ r : Fin K, f (ω r))) := mul_le_mul_of_nonneg_left h1 hp0
        _ = Real.exp (t * thresh) *
              ((p ω).toReal * Real.exp ((-t) * ∑ r : Fin K, f (ω r))) := by ring
    · simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte, ENNReal.toReal_zero]
      positivity
  have hmgf : ∑ ω : Fin K → X, (p ω).toReal * Real.exp ((-t) * ∑ r : Fin K, f (ω r)) =
      ((∑ x : X, Real.exp ((-t) * f x)) / (Fintype.card X : ℝ)) ^ K := by
    have hprod : ∀ ω : Fin K → X,
        Real.exp ((-t) * ∑ r : Fin K, f (ω r)) =
          ∏ r : Fin K, Real.exp ((-t) * f (ω r)) := fun ω => by
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod]
    exact pi_uniform_expect_prod K (fun x => Real.exp ((-t) * f x))
  have hlin : (∑ x : X, Real.exp ((-t) * f x)) / (Fintype.card X : ℝ) ≤
      Real.exp ((Real.exp (-t) - 1) * μ) := by
    have hsum_le : ∑ x : X, Real.exp ((-t) * f x) ≤
        (Fintype.card X : ℝ) + (Real.exp (-t) - 1) * ∑ x : X, f x := by
      calc ∑ x : X, Real.exp ((-t) * f x)
          ≤ ∑ x : X, (1 + (Real.exp (-t) - 1) * f x) :=
            Finset.sum_le_sum fun x _ => exp_mul_le_linear (hf x).1 (hf x).2
        _ = (Fintype.card X : ℝ) + (Real.exp (-t) - 1) * ∑ x : X, f x := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              ← Finset.mul_sum]
    have hdiv : (∑ x : X, Real.exp ((-t) * f x)) / (Fintype.card X : ℝ) ≤
        1 + (Real.exp (-t) - 1) * μ := by
      simp only [μ]
      rw [div_le_iff₀ hcard]
      have hmul : (1 + (Real.exp (-t) - 1) * ((∑ x : X, f x) / (Fintype.card X : ℝ))) *
          (Fintype.card X : ℝ) = (Fintype.card X : ℝ) + (Real.exp (-t) - 1) * ∑ x : X, f x := by
        field_simp [hcard.ne']
      linarith
    exact hdiv.trans (by linarith [Real.add_one_le_exp ((Real.exp (-t) - 1) * μ)])
  calc (p.toOuterMeasure {ω | ∑ r : Fin K, f (ω r) ≤ thresh}).toReal
      ≤ Real.exp (t * thresh) *
          ((∑ x : X, Real.exp ((-t) * f x)) / (Fintype.card X : ℝ)) ^ K := by
        rw [← hmgf]; exact hmarkov
    _ ≤ Real.exp (t * thresh) * (Real.exp ((Real.exp (-t) - 1) * μ)) ^ K := by
        gcongr
    _ = Real.exp ((K : ℝ) * (Real.exp (-t) - 1) * μ + t * thresh) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- Number of classical uniform draws per binary-search step:
`K = ⌈192 * log (2 / δ') / (ε * ζ²)⌉₊ + 1`. -/
noncomputable def classicalSamplesPerStep (ε ζ δ' : ℝ) : ℕ :=
  ⌈192 * Real.log (2 / δ') / (ε * ζ ^ 2)⌉₊ + 1

/-- Classical sample-mean estimator `PMF ℝ` using `K` i.i.d. uniform draws from `X`. -/
noncomputable def classicalMeanEstPMF {X : Type*} [Fintype X] [Nonempty X]
    (K : ℕ) (f : X → ℝ) : PMF ℝ :=
  (Cslib.Probability.PMF.pi fun _ : Fin K => Cslib.Probability.PMF.uniformOfFintype X).map
    fun ω => (∑ r : Fin K, f (ω r)) / (K : ℝ)

/-- Classical approximate Bregman projection algorithm (`lem:approx`, `main.tex:464-469`):
adaptive noisy binary search with `classicalMeanEstPMF`. -/
noncomputable def classicalApproxProjPMF {X : Type*} [Fintype X] [Nonempty X]
    (N : X → ℝ) (ε ζ ρ δ : ℝ) : PMF ℝ :=
  let s := binSearchSteps ρ ζ
  let δ' := δ / ((s + 1 : ℕ) : ℝ)
  let K := classicalSamplesPerStep ε ζ δ'
  noisyBinSearch (fun c => classicalMeanEstPMF K (scaleClip c N)) ((1 + ζ / 3) * ε) s ρ

/-- Single-step accuracy of `classicalMeanEstPMF` via multiplicative Chernoff. -/
private theorem classicalMeanEstPMF_good {X : Type*} [Fintype X] [Nonempty X]
    {N : X → ℝ} (hN : IsDiscreteMeasure N) {ε ζ δ' c : ℝ}
    (hε : 0 < ε) (hζ0 : 0 < ζ) (hζ1 : ζ < 1 / 2) (hδ'0 : 0 < δ') (hδ'1 : δ' < 1) (hc : 1 ≤ c) :
    let K := classicalSamplesPerStep ε ζ δ'
    (classicalMeanEstPMF K (scaleClip c N)).toOuterMeasure
      {μhat | ¬ GoodDensityEst N ε ζ c μhat} ≤ ENNReal.ofReal δ' := by
  intro K
  set f := scaleClip c N
  have hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := scaleClip_isDiscreteMeasure (by linarith) (fun x => (hN x).1)
  set g : ℝ := density f
  have hKpos : 0 < K := Nat.succ_pos _
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  have hK_ge : 192 * Real.log (2 / δ') / (ε * ζ ^ 2) ≤ (K : ℝ) := by
    simp only [K, classicalSamplesPerStep, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (192 * Real.log (2 / δ') / (ε * ζ ^ 2))]
  have hlog_pos : 0 < Real.log (2 / δ') := Real.log_pos ((one_lt_div hδ'0).mpr (by linarith))
  have hKεζ : 192 * Real.log (2 / δ') ≤ (K : ℝ) * (ε * ζ ^ 2) :=
    (div_le_iff₀ (by positivity)).mp hK_ge
  let p : PMF (Fin K → X) :=
    Cslib.Probability.PMF.pi fun _ : Fin K => Cslib.Probability.PMF.uniformOfFintype X
  have hmap : (classicalMeanEstPMF K f).toOuterMeasure {μhat | ¬ GoodDensityEst N ε ζ c μhat} =
      p.toOuterMeasure {ω : Fin K → X | ¬ GoodDensityEst N ε ζ c
        ((∑ r : Fin K, f (ω r)) / (K : ℝ))} := by
    rw [classicalMeanEstPMF, PMF.toOuterMeasure_map_apply]; rfl
  rw [hmap]
  suffices hreal : (p.toOuterMeasure {ω : Fin K → X | ¬ GoodDensityEst N ε ζ c
      ((∑ r : Fin K, f (ω r)) / (K : ℝ))}).toReal ≤ δ' by
    rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hreal
  rcases lt_or_ge g (ε / 2) with hglt | hgge
  · -- Cutoff case `g < ε / 2`: upper Chernoff with `t = 1 / 3`.
    have hsub : {ω : Fin K → X | ¬ GoodDensityEst N ε ζ c ((∑ r : Fin K, f (ω r)) / (K : ℝ))} ⊆
        {ω : Fin K → X | (1 + ζ / 3) * ε * K ≤ ∑ r : Fin K, f (ω r)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, GoodDensityEst, not_and] at hω ⊢
      have hnot : ¬ (∑ r : Fin K, f (ω r)) / (K : ℝ) < (1 + ζ / 3) * ε := fun hlt =>
        hω (fun hge => absurd hge (not_le.mpr hglt)) (fun _ => hlt)
      have hbad : (1 + ζ / 3) * ε ≤ (∑ r : Fin K, f (ω r)) / (K : ℝ) := not_lt.mp hnot
      exact (le_div_iff₀ hK0).mp hbad
    have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (p.toOuterMeasure.mono hsub)
    have hch := pmf_chernoff_upper (K := K) f hf (t := (1 / 3 : ℝ))
      (thresh := (1 + ζ / 3) * ε * K) (by norm_num)
    have hexp_le : (K : ℝ) * (Real.exp (1 / 3) - 1) * g - (1 / 3) * ((1 + ζ / 3) * ε * K) ≤
        Real.log δ' := by
      have he3 : Real.exp (1 / 3) ≤ 3 / 2 := by
        have h := exp_le_quad_third (u := (1 / 3 : ℝ)) le_rfl
        linarith
      have h1 : (Real.exp (1 / 3) - 1) * g ≤ (1 / 2) * (ε / 2) := by
        have hg0 : 0 ≤ g := div_nonneg (Finset.sum_nonneg fun x _ => (hf x).1) (Nat.cast_nonneg _)
        have hpos : 0 ≤ Real.exp (1 / 3) - 1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
        nlinarith
      have h1K : (K : ℝ) * ((Real.exp (1 / 3) - 1) * g) ≤ (K : ℝ) * ((1 / 2) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left h1 hK0.le
      have h2 : (K : ℝ) * (Real.exp (1 / 3) - 1) * g - (1 / 3) * ((1 + ζ / 3) * ε * K) ≤
          -((K : ℝ) * ε / 12) := by
        nlinarith
      have h3 : Real.log (2 / δ') ≤ (K : ℝ) * ε / 12 := by
        have hζsq : ζ ^ 2 ≤ 1 / 4 := by nlinarith
        nlinarith
      have hlog_le : -Real.log (2 / δ') ≤ Real.log δ' := by
        rw [Real.log_div two_ne_zero hδ'0.ne']
        linarith [Real.log_pos one_lt_two]
      linarith
    exact hmono.trans (hch.trans (by
      calc Real.exp ((K : ℝ) * (Real.exp (1 / 3) - 1) * g - (1 / 3) * ((1 + ζ / 3) * ε * K))
          ≤ Real.exp (Real.log δ') := Real.exp_le_exp.mpr hexp_le
        _ = δ' := Real.exp_log hδ'0))
  · -- Main multiplicative case `ε / 2 ≤ g`: union of upper tail (`t = ζ / 12`) and lower tail
    -- (`t = ζ / 4`).
    set B_hi : Set (Fin K → X) := {ω | (1 + ζ / 4) * g * K ≤ ∑ r : Fin K, f (ω r)}
    set B_lo : Set (Fin K → X) := {ω | ∑ r : Fin K, f (ω r) ≤ (1 - ζ / 4) * g * K}
    have hsub : {ω : Fin K → X | ¬ GoodDensityEst N ε ζ c ((∑ r : Fin K, f (ω r)) / (K : ℝ))} ⊆
        B_hi ∪ B_lo := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, GoodDensityEst, not_and] at hω
      have hbad : ¬ |(∑ r : Fin K, f (ω r)) / (K : ℝ) - g| ≤ (ζ / 4) * g := by
        intro hok
        exact hω (fun _ => hok) (fun hlt => absurd hlt (not_lt.mpr hgge))
      rw [abs_sub_le_iff, not_and_or] at hbad
      rcases hbad with h1 | h2
      · left; simp only [B_hi, Set.mem_ofPred_eq]
        have : (1 + ζ / 4) * g ≤ (∑ r : Fin K, f (ω r)) / (K : ℝ) := by linarith
        exact (le_div_iff₀ hK0).mp this
      · right; simp only [B_lo, Set.mem_ofPred_eq]
        have : (∑ r : Fin K, f (ω r)) / (K : ℝ) ≤ (1 - ζ / 4) * g := by linarith
        exact (div_le_iff₀ hK0).mp this
    have hunion : (p.toOuterMeasure {ω : Fin K → X | ¬ GoodDensityEst N ε ζ c
        ((∑ r : Fin K, f (ω r)) / (K : ℝ))}).toReal ≤
        (p.toOuterMeasure B_hi).toReal + (p.toOuterMeasure B_lo).toReal := by
      have h1 : p.toOuterMeasure {ω : Fin K → X | ¬ GoodDensityEst N ε ζ c
          ((∑ r : Fin K, f (ω r)) / (K : ℝ))} ≤
          p.toOuterMeasure B_hi + p.toOuterMeasure B_lo := by
        refine (p.toOuterMeasure.mono hsub).trans ?_
        simp only [PMF.toOuterMeasure_apply]
        rw [← CompleteLattice.summable.tsum_add CompleteLattice.summable]
        refine CompleteLattice.summable.tsum_le_tsum (fun ω => ?_) CompleteLattice.summable
        by_cases h1' : ω ∈ B_hi <;> by_cases h2' : ω ∈ B_lo <;> simp [Set.indicator, h1', h2']
      have h2 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
          Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩) h1
      rwa [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at h2
    have hhi : (p.toOuterMeasure B_hi).toReal ≤ δ' / 2 := by
      have hch := pmf_chernoff_upper (K := K) f hf (t := ζ / 12) (thresh := (1 + ζ / 4) * g * K)
        (by positivity)
      have hexp_le : (K : ℝ) * (Real.exp (ζ / 12) - 1) * g - (ζ / 12) * ((1 + ζ / 4) * g * K) ≤
          Real.log (δ' / 2) := by
        have hq := exp_le_quad_third (u := ζ / 12) (by linarith)
        have h1 : (K : ℝ) * (Real.exp (ζ / 12) - 1) * g - (ζ / 12) * ((1 + ζ / 4) * g * K) ≤
            -((K : ℝ) * g * ζ ^ 2 / 96) := by
          have hg0 : 0 ≤ g := by linarith
          have hsub_q : Real.exp (ζ / 12) - 1 ≤ ζ / 12 + (3 / 2) * (ζ / 12) ^ 2 := by linarith
          have hmul_q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_q hK0.le) hg0
          linarith
        have h2 : (K : ℝ) * (ε * ζ ^ 2) / 192 ≤ (K : ℝ) * g * ζ ^ 2 / 96 := by nlinarith
        have hlog_eq : -Real.log (2 / δ') = Real.log (δ' / 2) := by
          rw [← Real.log_inv, inv_div]
        linarith
      exact hch.trans (by
        calc Real.exp ((K : ℝ) * (Real.exp (ζ / 12) - 1) * g - (ζ / 12) * ((1 + ζ / 4) * g * K))
            ≤ Real.exp (Real.log (δ' / 2)) := Real.exp_le_exp.mpr hexp_le
          _ = δ' / 2 := Real.exp_log (by positivity))
    have hlo : (p.toOuterMeasure B_lo).toReal ≤ δ' / 2 := by
      have hch := pmf_chernoff_lower (K := K) f hf (t := ζ / 4) (thresh := (1 - ζ / 4) * g * K)
        (by positivity)
      have hexp_le : (K : ℝ) * (Real.exp (-(ζ / 4)) - 1) * g + (ζ / 4) * ((1 - ζ / 4) * g * K) ≤
          Real.log (δ' / 2) := by
        have hq := exp_neg_le_quad (u := ζ / 4) (by positivity)
        have h1 : (K : ℝ) * (Real.exp (-(ζ / 4)) - 1) * g + (ζ / 4) * ((1 - ζ / 4) * g * K) ≤
            -((K : ℝ) * g * ζ ^ 2 / 32) := by
          have hg0 : 0 ≤ g := by linarith
          have hsub_q : Real.exp (-(ζ / 4)) - 1 ≤ -(ζ / 4) + (ζ / 4) ^ 2 / 2 := by linarith
          have hmul_q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_q hK0.le) hg0
          linarith
        have h2 : (K : ℝ) * (ε * ζ ^ 2) / 192 ≤ (K : ℝ) * g * ζ ^ 2 / 32 := by nlinarith
        have hlog_eq : -Real.log (2 / δ') = Real.log (δ' / 2) := by
          rw [← Real.log_inv, inv_div]
        linarith
      exact hch.trans (by
        calc Real.exp ((K : ℝ) * (Real.exp (-(ζ / 4)) - 1) * g + (ζ / 4) * ((1 - ζ / 4) * g * K))
            ≤ Real.exp (Real.log (δ' / 2)) := Real.exp_le_exp.mpr hexp_le
          _ = δ' / 2 := Real.exp_log (by positivity))
    linarith

/-- **Lemma 11 (`lem:approx`, Barak–Hardt–Kale 2009, `main.tex:464-469`)**:
Given a measure `N` on `X` whose exact Bregman projection onto `Γ_ε` is `M* = scaleClip c N` with
`c ∈ [1, 1 + ρ]`, and entry/sampling cost `t > 0`, `classicalApproxProjPMF` computes a constant
`c̃ ∈ [1, 1 + ρ]` with probability at least `1 - δ` such that `scaleClip c̃ N` is a
`ζ ε |X|`-approximate Bregman projection of `M*` onto `Γ_ε` (and satisfies
`ε ≤ density (scaleClip c̃ N) ≤ (1 + ζ) ε` whenever `density N ≤ (1 + ζ) ε`).
The total classical runtime `t * (s + 1) * K` satisfies the explicit
`O((t / (ε ζ²)) (log log (ρ / ζ) + log (1 / δ)) log (ρ / ζ))` upper bound. -/
theorem approx_bregman_classical {X : Type*} [Fintype X] [Nonempty X]
    {N Mstar : X → ℝ} {ε ζ ρ c δ t : ℝ}
    (hε : 0 < ε) (hζ0 : 0 < ζ) (hζ1 : ζ < 1 / 2) (hρ : 0 < ρ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht : 0 ≤ t)
    (hN : IsDiscreteMeasure N)
    (hc2 : c ≤ 1 + ρ)
    (hMstar : Mstar = scaleClip c N)
    (hproj : IsBregmanProjection ε N Mstar) :
    let s := binSearchSteps ρ ζ
    let δ' := δ / ((s + 1 : ℕ) : ℝ)
    let K := classicalSamplesPerStep ε ζ δ'
    ((classicalApproxProjPMF N ε ζ ρ δ).toOuterMeasure
      {ctilde : ℝ | ¬ (1 ≤ ctilde ∧ ctilde ≤ 1 + ρ ∧
        IsApproxBregmanProjection ε (ζ * ε * (Fintype.card X : ℝ)) Mstar (scaleClip ctilde N) ∧
        ε ≤ density (scaleClip ctilde N) ∧
        (density N ≤ (1 + ζ) * ε → density (scaleClip ctilde N) ≤ (1 + ζ) * ε))}).toReal ≤ δ ∧
      t * ((s + 1 : ℕ) : ℝ) * (K : ℝ) ≤
        t * (max 0 (Real.log (4 * ρ / ζ) / Real.log 2) + 3) *
          (192 * (Real.log (2 / δ) + Real.log (max 0 (Real.log (4 * ρ / ζ) / Real.log 2) + 3)) /
            (ε * ζ ^ 2) + 2) := by
  intro s δ' K
  have hs1_pos : (0 : ℝ) < (s + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos s)
  have hs1_ge : (1 : ℝ) ≤ (s + 1 : ℕ) := by exact_mod_cast Nat.succ_pos s
  have hδ'0 : 0 < δ' := div_pos hδ0 hs1_pos
  have hδ'1 : δ' < 1 := by
    simp only [δ']
    exact (div_lt_one hs1_pos).mpr (lt_of_lt_of_le hδ1 hs1_ge)
  constructor
  · exact noisyBinSearch_correct hε hζ0 hζ1 hρ hδ0 hN hc2 hMstar hproj
      (fun x => classicalMeanEstPMF K (scaleClip x N))
      (fun x hx1 _ => classicalMeanEstPMF_good hN hε hζ0 hζ1 hδ'0 hδ'1 hx1)
  · have hs_le : ((s + 1 : ℕ) : ℝ) ≤ max 0 (Real.log (4 * ρ / ζ) / Real.log 2) + 3 := by
      simp only [s, binSearchSteps, Nat.cast_add, Nat.cast_one]
      have hceil : (⌈Real.log (4 * ρ / ζ) / Real.log 2⌉₊ : ℝ) ≤
          max 0 (Real.log (4 * ρ / ζ) / Real.log 2) + 1 := by
        rcases le_total 0 (Real.log (4 * ρ / ζ) / Real.log 2) with h | h
        · rw [max_eq_right h]; exact (Nat.ceil_lt_add_one h).le
        · rw [max_eq_left h, Nat.ceil_eq_zero.mpr h]; norm_num
      linarith
    have hlog_le : Real.log (2 / δ') ≤
        Real.log (2 / δ) + Real.log (max 0 (Real.log (4 * ρ / ζ) / Real.log 2) + 3) := by
      have heq : 2 / δ' = (2 / δ) * ((s + 1 : ℕ) : ℝ) := by
        simp only [δ']; field_simp [hδ0.ne', hs1_pos.ne']
      rw [heq, Real.log_mul (by positivity) hs1_pos.ne']
      gcongr
    have hK_le : (K : ℝ) ≤
        192 * (Real.log (2 / δ) + Real.log (max 0 (Real.log (4 * ρ / ζ) / Real.log 2) + 3)) /
          (ε * ζ ^ 2) + 2 := by
      simp only [K, classicalSamplesPerStep, Nat.cast_add, Nat.cast_one]
      have hlog_pos : 0 ≤ Real.log (2 / δ') :=
        (Real.log_pos ((one_lt_div hδ'0).mpr (by linarith))).le
      have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 192 * Real.log (2 / δ') /
        (ε * ζ ^ 2))).le
      have hmono : 192 * Real.log (2 / δ') / (ε * ζ ^ 2) ≤
          192 * (Real.log (2 / δ) + Real.log (max 0 (Real.log (4 * ρ / ζ) / Real.log 2) + 3)) /
            (ε * ζ ^ 2) := by
        gcongr
      linarith
    have hstep1 : t * ((s + 1 : ℕ) : ℝ) ≤
        t * (max 0 (Real.log (4 * ρ / ζ) / Real.log 2) + 3) :=
      mul_le_mul_of_nonneg_left hs_le ht
    exact mul_le_mul hstep1 hK_le (Nat.cast_nonneg K) (by positivity)

end ClassicalApproxProj

/-! ### Quantum Approximate Bregman Projection (Theorem 16) -/

section QuantumApproxProj

/-- Quantum mean-estimation oracle `PMF ℝ` on `scaleClip c N` for `N : Fin m → ℝ`, instantiated
with Theorem 14 (`mean_estimation`) at precision `ζ / 4` and failure probability `δ'`. -/
noncomputable def quantumMeanEstPMF {m : ℕ} (hm : 0 < m) (N : Fin m → ℝ)
    (hN : IsDiscreteMeasure N) (ε ζ δ' c : ℝ) : PMF ℝ :=
  if hc : 1 ≤ c then
    let A := meanEstPrecision ε (ζ / 4)
    let M := aeGridSize A
    let L := aeRepetitions δ'
    let hv : ∀ i, 0 ≤ scaleClip c N i ∧ scaleClip c N i ≤ 1 :=
      scaleClip_isDiscreteMeasure (by linarith) (fun i => (hN i).1)
    let U := meanEstUnitary hm (scaleClip c N) hv
    (Cslib.Probability.PMF.pi fun _ : Fin L =>
      aePMF M (aeGridSize_pos A) U ⟨0, hm⟩ true).map
      fun ω => (medianOfFin (fun r => aeEstimate M (ω r))) ^ 2
  else
    PMF.pure 0

/-- Quantum approximate Bregman projection algorithm (`thm:quantum_approx`, `main.tex:638-650`):
adaptive noisy binary search with `quantumMeanEstPMF`. -/
noncomputable def quantumApproxProjPMF {m : ℕ} (hm : 0 < m) (N : Fin m → ℝ)
    (hN : IsDiscreteMeasure N) (ε ζ ρ δ : ℝ) : PMF ℝ :=
  let s := binSearchSteps ρ ζ
  let δ' := δ / ((s + 1 : ℕ) : ℝ)
  noisyBinSearch (quantumMeanEstPMF hm N hN ε ζ δ') ((1 + ζ / 3) * ε) s ρ

/-- Single-step accuracy of `quantumMeanEstPMF`, directly instantiating `mean_estimation`. -/
private theorem quantumMeanEstPMF_good {m : ℕ} (hm : 0 < m) {N : Fin m → ℝ}
    (hN : IsDiscreteMeasure N) {ε ζ δ' c : ℝ}
    (hε : 0 < ε) (hζ0 : 0 < ζ) (hζ1 : ζ < 1 / 2) (hδ'0 : 0 < δ') (hδ'1 : δ' < 1) (hc : 1 ≤ c) :
    (quantumMeanEstPMF hm N hN ε ζ δ' c).toOuterMeasure
      {μhat | ¬ GoodDensityEst N ε ζ c μhat} ≤ ENNReal.ofReal δ' := by
  have hv : ∀ i, 0 ≤ scaleClip c N i ∧ scaleClip c N i ≤ 1 :=
    scaleClip_isDiscreteMeasure (by linarith) (fun i => (hN i).1)
  obtain ⟨hcase1, hcase2, -⟩ :=
    mean_estimation hm hε hδ'0 hδ'1 (by positivity : 0 < ζ / 4) (by linarith : ζ / 4 < 1 / 2)
      (scaleClip c N) hv
  set A := meanEstPrecision ε (ζ / 4)
  set M := aeGridSize A
  set L := aeRepetitions δ'
  set U := meanEstUnitary hm (scaleClip c N) hv
  set p : PMF (Fin L → Fin M) :=
    Cslib.Probability.PMF.pi fun _ : Fin L => aePMF M (aeGridSize_pos A) U ⟨0, hm⟩ true
  set est : (Fin L → Fin M) → ℝ := fun ω => (medianOfFin (fun r => aeEstimate M (ω r))) ^ 2
  have hmap : (quantumMeanEstPMF hm N hN ε ζ δ' c).toOuterMeasure
      {μhat | ¬ GoodDensityEst N ε ζ c μhat} =
      p.toOuterMeasure {ω : Fin L → Fin M | ¬ GoodDensityEst N ε ζ c (est ω)} := by
    simp only [quantumMeanEstPMF, hc, ↓reduceDIte]
    rw [PMF.toOuterMeasure_map_apply]; rfl
  rw [hmap]
  suffices hreal : (p.toOuterMeasure {ω : Fin L → Fin M |
      ¬ GoodDensityEst N ε ζ c (est ω)}).toReal ≤ δ' by
    rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hμ_eq : (∑ i : Fin m, scaleClip c N i) / (m : ℝ) = density (scaleClip c N) := by
    rw [density_eq_sum_div, Fintype.card_fin]
  rw [hμ_eq] at hcase1 hcase2
  rcases lt_or_ge (density (scaleClip c N)) (ε / 2) with hlt | hge
  · have hsub : {ω : Fin L → Fin M | ¬ GoodDensityEst N ε ζ c (est ω)} ⊆
        {ω : Fin L → Fin M | (1 + ζ / 4 / 3) * ε ≤ est ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, GoodDensityEst, not_and] at hω ⊢
      have hnot : ¬ est ω < (1 + ζ / 3) * ε := fun hok =>
        hω (fun h => absurd h (not_le.mpr hlt)) (fun _ => hok)
      have hbad : (1 + ζ / 3) * ε ≤ est ω := not_lt.mp hnot
      nlinarith
    exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (p.toOuterMeasure.mono hsub)).trans (hcase2 hlt)
  · have hsub : {ω : Fin L → Fin M | ¬ GoodDensityEst N ε ζ c (est ω)} ⊆
        {ω : Fin L → Fin M | density (scaleClip c N) * (ζ / 4) <
          |est ω - density (scaleClip c N)|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, GoodDensityEst, not_and] at hω ⊢
      have hbad : ¬ |est ω - density (scaleClip c N)| ≤ (ζ / 4) * density (scaleClip c N) := by
        intro hok
        exact hω (fun _ => hok) (fun h => absurd h (not_lt.mpr hge))
      linarith
    exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (p.toOuterMeasure.mono hsub)).trans (hcase1 hge)

/-- **Theorem 16 (`thm:quantum_approx`, `main.tex:638-650`)**:
Given a measure `N : Fin m → ℝ` whose exact Bregman projection onto `Γ_ε` is `M* = scaleClip c N`
with `c ∈ [1, 1 + ρ]`, and entry-computation/superposition cost `t ≥ 0`, `quantumApproxProjPMF`
computes a constant `c̃ ∈ [1, 1 + ρ]` with probability at least `1 - δ` such that `scaleClip c̃ N`
is a `ζ ε m`-approximate Bregman projection of `M*` onto `Γ_ε` (and satisfies
`ε ≤ density (scaleClip c̃ N) ≤ (1 + ζ) ε` whenever `density N ≤ (1 + ζ) ε`).
The total quantum runtime across `s + 1` binary-search calls to `mean_estimation` satisfies
`t * (s + 1) * L(δ') * M(A) = O((t / (√ε ζ)) (log log (ρ / ζ) + log (1 / δ)) log (ρ / ζ))`. -/
theorem approx_bregman_quantum {m : ℕ} (hm : 0 < m)
    {N Mstar : Fin m → ℝ} {ε ζ ρ c δ t : ℝ}
    (hε : 0 < ε) (hζ0 : 0 < ζ) (hζ1 : ζ < 1 / 2) (hρ : 0 < ρ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht : 0 ≤ t)
    (hN : IsDiscreteMeasure N)
    (hc2 : c ≤ 1 + ρ)
    (hMstar : Mstar = scaleClip c N)
    (hproj : IsBregmanProjection ε N Mstar) :
    let s := binSearchSteps ρ ζ
    let δ' := δ / ((s + 1 : ℕ) : ℝ)
    let L := aeRepetitions δ'
    let M := aeGridSize (meanEstPrecision ε (ζ / 4))
    ((quantumApproxProjPMF hm N hN ε ζ ρ δ).toOuterMeasure
      {ctilde : ℝ | ¬ (1 ≤ ctilde ∧ ctilde ≤ 1 + ρ ∧
        IsApproxBregmanProjection ε (ζ * ε * (m : ℝ)) Mstar (scaleClip ctilde N) ∧
        ε ≤ density (scaleClip ctilde N) ∧
        (density N ≤ (1 + ζ) * ε → density (scaleClip ctilde N) ≤ (1 + ζ) * ε))}).toReal ≤ δ ∧
      t * ((s + 1 : ℕ) : ℝ) * ((L * M : ℕ) : ℝ) ≤
        t * (max 0 (Real.log (4 * ρ / ζ) / Real.log 2) + 3) *
          ((50 * (Real.log (1 / δ) +
            Real.log (max 0 (Real.log (4 * ρ / ζ) / Real.log 2) + 3)) + 2) *
            (16 * Real.pi / (Real.sqrt ε * ζ) + Real.pi + 2)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  intro s δ' L M
  have hs1_pos : (0 : ℝ) < (s + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos s)
  have hs1_ge : (1 : ℝ) ≤ (s + 1 : ℕ) := by exact_mod_cast Nat.succ_pos s
  have hδ'0 : 0 < δ' := div_pos hδ0 hs1_pos
  have hδ'1 : δ' < 1 := by
    simp only [δ']
    exact (div_lt_one hs1_pos).mpr (lt_of_lt_of_le hδ1 hs1_ge)
  constructor
  · have hcor := noisyBinSearch_correct hε hζ0 hζ1 hρ hδ0 hN hc2 hMstar hproj
      (quantumMeanEstPMF hm N hN ε ζ δ')
      (fun x hx1 _ => quantumMeanEstPMF_good hm hN hε hζ0 hζ1 hδ'0 hδ'1 hx1)
    simpa only [quantumApproxProjPMF, Fintype.card_fin] using hcor
  · obtain ⟨-, -, hcost⟩ :=
      mean_estimation hm hε hδ'0 hδ'1 (by positivity : 0 < ζ / 4) (by linarith : ζ / 4 < 1 / 2)
        N hN
    have hs_le : ((s + 1 : ℕ) : ℝ) ≤ max 0 (Real.log (4 * ρ / ζ) / Real.log 2) + 3 := by
      simp only [s, binSearchSteps, Nat.cast_add, Nat.cast_one]
      have hceil : (⌈Real.log (4 * ρ / ζ) / Real.log 2⌉₊ : ℝ) ≤
          max 0 (Real.log (4 * ρ / ζ) / Real.log 2) + 1 := by
        rcases le_total 0 (Real.log (4 * ρ / ζ) / Real.log 2) with h | h
        · rw [max_eq_right h]; exact (Nat.ceil_lt_add_one h).le
        · rw [max_eq_left h, Nat.ceil_eq_zero.mpr h]; norm_num
      linarith
    have hlog_le : Real.log (1 / δ') ≤
        Real.log (1 / δ) + Real.log (max 0 (Real.log (4 * ρ / ζ) / Real.log 2) + 3) := by
      have heq : 1 / δ' = (1 / δ) * ((s + 1 : ℕ) : ℝ) := by
        simp only [δ']; field_simp [hδ0.ne', hs1_pos.ne']
      rw [heq, Real.log_mul (by positivity) hs1_pos.ne']
      gcongr
    have h16 : 4 * Real.pi / (Real.sqrt ε * (ζ / 4)) = 16 * Real.pi / (Real.sqrt ε * ζ) := by
      field_simp; ring
    have hLM_le : ((L * M : ℕ) : ℝ) ≤
        (50 * (Real.log (1 / δ) +
          Real.log (max 0 (Real.log (4 * ρ / ζ) / Real.log 2) + 3)) + 2) *
          (16 * Real.pi / (Real.sqrt ε * ζ) + Real.pi + 2) := by
      have h1 : ((L * M : ℕ) : ℝ) ≤
          (50 * Real.log (1 / δ') + 2) * (16 * Real.pi / (Real.sqrt ε * ζ) + Real.pi + 2) := by
        simpa only [L, M, h16] using hcost
      refine h1.trans ?_
      gcongr
    have hstep1 : t * ((s + 1 : ℕ) : ℝ) ≤
        t * (max 0 (Real.log (4 * ρ / ζ) / Real.log 2) + 3) :=
      mul_le_mul_of_nonneg_left hs_le ht
    exact mul_le_mul hstep1 hLM_le (Nat.cast_nonneg _) (by positivity)

end QuantumApproxProj

end Papers.arxiv_2510_05089
