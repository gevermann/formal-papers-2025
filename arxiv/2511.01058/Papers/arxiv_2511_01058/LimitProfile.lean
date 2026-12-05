module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Howes, "Limit profiles and cutoff
   for the Burnside process on Sylow double cosets", arXiv:2511.01058,
   https://arxiv.org/abs/2511.01058, DOI: https://doi.org/10.1007/s10959-026-01488-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MixingCutoff.Basic
public import Papers.arxiv_2511_01058.LimitAsymptotics
public import Papers.arxiv_2511_01058.MixingBounds

/-!
# Limit Profiles, Cutoff Dichotomy, and Variable-Start Asymptotics

This module proves the main asymptotic limit-profile theorem, the cutoff
dichotomy (`HasCutoff` at `p log k` with window `p` when `k → ∞`, and no cutoff for fixed `k`),
and the variable-start limit profiles (Remark 1.4(3)).

## Main declarations

In `Papers.arxiv_2511_01058`:
* `maxTvDist_sylow_le_one`, `tendsto_maxTvDist_sylow_fixed`,
  `tendsto_maxTvDist_sylowBlockSubgroup_fixed`, `tendsto_maxTvDist_sylow_cutoff`,
  `tendsto_maxTvDist_sylowBlockSubgroup_cutoff`.
* `hasCutoff_sylowBurnside`, `hasCutoff_sylowBlockSubgroup`,
  `not_exists_hasCutoff_sylowBurnside_fixed`, `not_exists_hasCutoff_sylowBlockSubgroup_fixed`.
* `abs_tvDistVec_sylow_pow_sub_le_of_card_eq`, `tendsto_tvDistVec_sylow_fixed`,
  `tendsto_tvDistVec_sylow_one_step_of_maxCoset`, `tendsto_tvDistVec_sylow_cutoff`.

## Source correspondence

`main.tex` (`arXiv:2511.01058v1`):
* `\label{thrm:mix}`, `\label{eq:cutoff}`: `tendsto_maxTvDist_sylow_fixed`,
  `tendsto_maxTvDist_sylow_cutoff`, `hasCutoff_sylowBurnside`,
  `not_exists_hasCutoff_sylowBurnside_fixed`.
* Remark 1.4(3): `abs_tvDistVec_sylow_pow_sub_le_of_card_eq`, `tendsto_tvDistVec_sylow_fixed`,
  `tendsto_tvDistVec_sylow_one_step_of_maxCoset`, `tendsto_tvDistVec_sylow_cutoff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Pointwise Topology
open Filter

namespace Papers.arxiv_2511_01058

/-! ### 1. Limit profiles (`thrm:mix`) and cutoff dichotomy -/

section LimitProfileTheorems

private lemma tendsto_of_abs_sub_le {α : Type*} {l : Filter α} {f g err : α → ℝ} {L : ℝ}
    (hg : Tendsto g l (𝓝 L)) (herr : Tendsto err l (𝓝 0))
    (hbd : ∀ᶠ m in l, |f m - g m| ≤ err m) : Tendsto f l (𝓝 L) := by
  have hlo : Tendsto (fun m ↦ g m - err m) l (𝓝 L) := by simpa using hg.sub herr
  have hhi : Tendsto (fun m ↦ g m + err m) l (𝓝 L) := by simpa using hg.add herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hbd] with m hm
    linarith [(abs_sub_le_iff.mp hm).2]
  · filter_upwards [hbd] with m hm
    linarith [(abs_sub_le_iff.mp hm).1]

private lemma tvDistVec_le_one_of_isProbDist {S : Type*} [Fintype S] {μ ν : S → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (hν : ProbabilityTheory.IsProbDist ν) :
    ProbabilityTheory.tvDistVec μ ν ≤ 1 := by
  rw [ProbabilityTheory.tvDistVec_apply]
  calc (1 / 2 : ℝ) * ∑ x : S, |μ x - ν x|
      ≤ (1 / 2 : ℝ) * ∑ x : S, (μ x + ν x) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by norm_num)
        exact (abs_sub _ _).trans_eq
          (by rw [abs_of_nonneg (hμ.nonneg x), abs_of_nonneg (hν.nonneg x)])
    _ = 1 := by rw [Finset.sum_add_distrib, hμ.sum_eq_one, hν.sum_eq_one]; norm_num

private lemma tvDistVec_sylow_zero (p k : ℕ) (H : Subgroup (Equiv.Perm (Fin (p * k))))
    (σ : Equiv.Perm (Fin (p * k))) :
    ProbabilityTheory.tvDistVec ((sylowBurnsideMatrix p k H ^ 0) σ)
        (sylowBurnsideStatDist p k H) =
      1 - sylowBurnsideStatDist p k H σ := by
  have hrow : (sylowBurnsideMatrix p k H ^ 0) σ = Pi.single σ 1 := by
    ext τ; simp [pow_zero, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hrow, ProbabilityTheory.tvDistVec_comm,
    tvDistVec_pi_single_of_isProbDist (isProbDist_sylowBurnsideStatDist p k H) σ]

/-- Worst-case total-variation distance for the Sylow--Burnside process is at most `1`. -/
theorem maxTvDist_sylow_le_one (p k : ℕ) (H : Subgroup (Equiv.Perm (Fin (p * k)))) (t : ℕ) :
    (sylowBurnsideMatrix p k H).maxTvDist (sylowBurnsideStatDist p k H) t ≤ 1 := by
  rw [Matrix.maxTvDist_eq_sup']
  refine Finset.sup'_le _ _ fun σ _ ↦ tvDistVec_le_one_of_isProbDist ?_ ?_
  · have hPt := (isStochasticMatrix_sylowBurnsideMatrix p k H).pow t
    exact ProbabilityTheory.isProbDist_iff.mpr ⟨hPt.nonneg σ, hPt.row_sum σ⟩
  · exact isProbDist_sylowBurnsideStatDist p k H

private lemma sylowBurnsideStatDist_sylow_le_inv_prime {p k : ℕ} [hp : Fact p.Prime] (hk1 : 1 ≤ k)
    (hk : k < p) (P : Sylow p (Equiv.Perm (Fin (p * k)))) (σ : Equiv.Perm (Fin (p * k))) :
    sylowBurnsideStatDist p k (P : Subgroup (Equiv.Perm (Fin (p * k)))) σ ≤ 1 / (p : ℝ) := by
  let H : Subgroup (Equiv.Perm (Fin (p * k))) := P
  have hcard : Nat.card (DoubleCoset.doubleCoset σ (H : Set _) H) = p ^ sylowCosetLog p k P σ :=
    (card_doubleCoset_sylow_eq_pow p k hk P σ).1
  change sylowBurnsideStatDist p k H σ ≤ 1 / (p : ℝ)
  rw [sylowBurnsideStatDist_apply, hcard]
  have hZ : 0 < totalDoubleCosetCount p k H := totalDoubleCosetCount_pos p k H
  have ha : 1 ≤ sylowCosetLog p k P σ :=
    hk1.trans (card_doubleCoset_sylow_eq_pow p k hk P σ).2.1
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp_pow : p ≤ p ^ sylowCosetLog p k P σ :=
    (pow_one p).symm.trans_le (Nat.pow_le_pow_right hp.out.pos ha)
  have hprod : p ≤ totalDoubleCosetCount p k H * p ^ sylowCosetLog p k P σ :=
    hp_pow.trans (Nat.le_mul_of_pos_left _ hZ)
  have hprodR : (p : ℝ) ≤
      (totalDoubleCosetCount p k H : ℝ) * (p ^ sylowCosetLog p k P σ : ℕ) := by
    exact_mod_cast hprod
  rw [one_div]
  exact inv_anti₀ hp_pos (by simpa [Nat.cast_pow] using hprodR)

/-- Fixed-$k$ limit profile: for diverging primes
`p_m → ∞`, positive integers `1 ≤ k_m < p_m` converging to `k₀`, any Sylow `p_m`-subgroups
`P_m`, and every `c ≥ 0`,
`d_m(⌊c * p_m⌋) → 1 - (1 - e^{-c})^{k₀}`. -/
theorem tendsto_maxTvDist_sylow_fixed {p k : ℕ → ℕ} [∀ m, Fact (p m).Prime] {k₀ : ℕ} {c : ℝ}
    (P : ∀ m, Sylow (p m) (Equiv.Perm (Fin (p m * k m))))
    (hp : Tendsto p atTop atTop) (hk : Tendsto k atTop (𝓝 k₀))
    (hkpos : ∀ m, 1 ≤ k m) (hkp : ∀ m, k m < p m) (hc : 0 ≤ c) :
    Tendsto (fun m ↦ (sylowBurnsideMatrix (p m) (k m) (P m : Subgroup _)).maxTvDist
        (sylowBurnsideStatDist (p m) (k m) (P m : Subgroup _)) ⌊c * (p m : ℝ)⌋₊)
      atTop (𝓝 (1 - (1 - Real.exp (-c)) ^ k₀)) := by
  have hk0 : 1 ≤ k₀ := by
    have hev : ∀ᶠ m in atTop, k m = k₀ := by
      simpa [nhds_discrete, Filter.tendsto_pure] using hk
    obtain ⟨m, hm⟩ := hev.exists
    rw [← hm]; exact hkpos m
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_mul, Nat.floor_zero, neg_zero, Real.exp_zero, sub_self,
      zero_pow (by omega : k₀ ≠ 0), sub_zero]
    have hlo : Tendsto (fun m ↦ 1 - 1 / (p m : ℝ)) atTop (𝓝 1) := by
      have hpinv : Tendsto (fun m ↦ 1 / (p m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hp)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards with m
      let Hm : Subgroup (Equiv.Perm (Fin (p m * k m))) := P m
      let δ₁ : Equiv.Perm (Fin (p m * k m)) → ℝ := Pi.single 1 (1 : ℝ)
      have hδ₁ : ProbabilityTheory.IsProbDist δ₁ := ProbabilityTheory.isProbDist_iff.mpr
        ⟨fun τ ↦ by simp [δ₁, Pi.single_apply]; split_ifs <;> norm_num,
         by simp [δ₁]⟩
      have hsup := Matrix.tvDistVec_vecMul_pow_le_maxTvDist
        (sylowBurnsideMatrix (p m) (k m) Hm)
        (sylowBurnsideStatDist (p m) (k m) Hm) 0 hδ₁
      rw [pow_zero, Matrix.vecMul_one, ProbabilityTheory.tvDistVec_comm,
        tvDistVec_pi_single_of_isProbDist (isProbDist_sylowBurnsideStatDist _ _ _) 1] at hsup
      linarith [sylowBurnsideStatDist_sylow_le_inv_prime (hkpos m) (hkp m) (P m) 1]
    · filter_upwards with m
      exact maxTvDist_sylow_le_one (p m) (k m) (P m : Subgroup (Equiv.Perm (Fin (p m * k m)))) 0
  · have hlim : Tendsto (fun m ↦ 1 - (1 - (1 - 1 / (p m : ℝ)) ^ ⌊c * (p m : ℝ)⌋₊) ^ k m)
        atTop (𝓝 (1 - (1 - Real.exp (-c)) ^ k₀)) :=
      tendsto_const_nhds.sub (tendsto_geomMax_fixed' hp hk hc)
    have herr := tendsto_burnsideError_linear c hp
    refine tendsto_of_abs_sub_le hlim herr ?_
    have hp11 : ∀ᶠ m in atTop, 11 ≤ p m := hp.eventually (eventually_ge_atTop 11)
    have hfl1 : ∀ᶠ m in atTop, 1 ≤ ⌊c * (p m : ℝ)⌋₊ := by
      have hmul : Tendsto (fun m ↦ c * (p m : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hp).const_mul_atTop hc_pos
      filter_upwards [hmul.eventually (eventually_ge_atTop 1)] with m hm
      exact Nat.le_floor (by simpa using hm)
    filter_upwards [hp11, hfl1] with m hm11 hm1
    exact abs_maxTvDist_sylow_pow_sub_le (p m) (k m) hm11 (hkp m) (P m) hm1

/-- Fixed-$k$ limit profile specialized to the
canonical Sylow subgroup `sylowBlockSubgroup (p m) (k m)`. -/
theorem tendsto_maxTvDist_sylowBlockSubgroup_fixed {p k : ℕ → ℕ} [∀ m, Fact (p m).Prime]
    {k₀ : ℕ} {c : ℝ} (hp : Tendsto p atTop atTop) (hk : Tendsto k atTop (𝓝 k₀))
    (hkpos : ∀ m, 1 ≤ k m) (hkp : ∀ m, k m < p m) (hc : 0 ≤ c) :
    Tendsto (fun m ↦ (sylowBurnsideMatrix (p m) (k m)
          (sylowBlockSubgroup (p m) (k m))).maxTvDist
        (sylowBurnsideStatDist (p m) (k m) (sylowBlockSubgroup (p m) (k m)))
        ⌊c * (p m : ℝ)⌋₊)
      atTop (𝓝 (1 - (1 - Real.exp (-c)) ^ k₀)) :=
  tendsto_maxTvDist_sylow_fixed (fun m ↦ sylowBlock (p m) (k m) (hkp m)) hp hk hkpos hkp hc

/-- Diverging-$k$ cutoff limit profile: for diverging
primes `p_m → ∞`, `k_m → ∞` with `k_m < p_m` for all `m`, any Sylow `p_m`-subgroups `P_m`, and
every `c : ℝ`,
`d_m(⌊p_m log k_m + c p_m⌋) → 1 - exp(-e^{-c})`. -/
theorem tendsto_maxTvDist_sylow_cutoff {p k : ℕ → ℕ} [∀ m, Fact (p m).Prime] (c : ℝ)
    (P : ∀ m, Sylow (p m) (Equiv.Perm (Fin (p m * k m))))
    (hp : Tendsto p atTop atTop) (hk : Tendsto k atTop atTop) (hkp : ∀ m, k m < p m) :
    Tendsto (fun m ↦ (sylowBurnsideMatrix (p m) (k m) (P m : Subgroup _)).maxTvDist
        (sylowBurnsideStatDist (p m) (k m) (P m : Subgroup _))
        ⌊(p m : ℝ) * Real.log (k m : ℝ) + c * (p m : ℝ)⌋₊)
      atTop (𝓝 (1 - Real.exp (-Real.exp (-c)))) := by
  have hkp_ev : ∀ᶠ m in atTop, k m < p m := Eventually.of_forall hkp
  have hlim : Tendsto (fun m ↦
      1 - (1 - (1 - 1 / (p m : ℝ)) ^
        ⌊(p m : ℝ) * Real.log (k m : ℝ) + c * (p m : ℝ)⌋₊) ^ k m)
      atTop (𝓝 (1 - Real.exp (-Real.exp (-c)))) :=
    tendsto_const_nhds.sub (tendsto_geomMax_diverging' c hp hk hkp_ev)
  have herr := tendsto_burnsideError_cutoff c hp hkp_ev
  refine tendsto_of_abs_sub_le hlim herr ?_
  have hp11 : ∀ᶠ m in atTop, 11 ≤ p m := hp.eventually (eventually_ge_atTop 11)
  have hlog : Tendsto (fun m ↦ Real.log (k m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hk)
  have hfl1 : ∀ᶠ m in atTop, 1 ≤ ⌊(p m : ℝ) * Real.log (k m : ℝ) + c * (p m : ℝ)⌋₊ := by
    filter_upwards [hp.eventually (eventually_ge_atTop 1),
      hlog.eventually (eventually_ge_atTop (1 - c))] with m hpm hlm
    have hpmR : (1 : ℝ) ≤ (p m : ℝ) := by exact_mod_cast hpm
    have harg : (1 : ℝ) ≤ (p m : ℝ) * Real.log (k m : ℝ) + c * (p m : ℝ) := by nlinarith
    exact Nat.le_floor (by simpa using harg)
  filter_upwards [hp11, hfl1] with m hm11 hm1
  exact abs_maxTvDist_sylow_pow_sub_le (p m) (k m) hm11 (hkp m) (P m) hm1

/-- Diverging-$k$ cutoff limit profile specialized to
`sylowBlockSubgroup (p m) (k m)`. -/
theorem tendsto_maxTvDist_sylowBlockSubgroup_cutoff {p k : ℕ → ℕ} [∀ m, Fact (p m).Prime] (c : ℝ)
    (hp : Tendsto p atTop atTop) (hk : Tendsto k atTop atTop) (hkp : ∀ m, k m < p m) :
    Tendsto (fun m ↦ (sylowBurnsideMatrix (p m) (k m)
          (sylowBlockSubgroup (p m) (k m))).maxTvDist
        (sylowBurnsideStatDist (p m) (k m) (sylowBlockSubgroup (p m) (k m)))
        ⌊(p m : ℝ) * Real.log (k m : ℝ) + c * (p m : ℝ)⌋₊)
      atTop (𝓝 (1 - Real.exp (-Real.exp (-c)))) :=
  tendsto_maxTvDist_sylow_cutoff c (fun m ↦ sylowBlock (p m) (k m) (hkp m)) hp hk hkp

/-- **Cutoff phenomenon (Remark 1.2(2))**: when `p_m → ∞` and `k_m → ∞` with `k_m < p_m`, the
Sylow--Burnside process exhibits Aldous--Diaconis total-variation cutoff at `t_m = p_m log k_m`
with window `p_m`. -/
theorem hasCutoff_sylowBurnside {p k : ℕ → ℕ} [∀ m, Fact (p m).Prime]
    (P : ∀ m, Sylow (p m) (Equiv.Perm (Fin (p m * k m))))
    (hp : Tendsto p atTop atTop) (hk : Tendsto k atTop atTop) (hkp : ∀ m, k m < p m) :
    ProbabilityTheory.HasCutoff
      (fun m t ↦ (sylowBurnsideMatrix (p m) (k m) (P m : Subgroup _)).maxTvDist
        (sylowBurnsideStatDist (p m) (k m) (P m : Subgroup _)) t)
      (fun m ↦ (p m : ℝ) * Real.log (k m : ℝ)) := by
  have hlog : Tendsto (fun m ↦ Real.log (k m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hk)
  have ht : Tendsto (fun m ↦ (p m : ℝ) * Real.log (k m : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hp).atTop_mul_atTop₀ hlog
  have hwt : Tendsto (fun m ↦ (p m : ℝ) / ((p m : ℝ) * Real.log (k m : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun m ↦ 1 / Real.log (k m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    refine hinv.congr' ?_
    filter_upwards [hp.eventually (eventually_ge_atTop 1)] with m hpm
    have hp0 : (p m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hp0]
  have hd : ∀ m, Antitone (fun t ↦ (sylowBurnsideMatrix (p m) (k m)
      (P m : Subgroup _)).maxTvDist (sylowBurnsideStatDist (p m) (k m) (P m : Subgroup _)) t) :=
    fun m ↦ Matrix.maxTvDist_antitone (isStochasticMatrix_sylowBurnsideMatrix _ _ _)
      (isStationaryMeasure_sylowBurnsideMatrix _ _ _)
  have hd_bounds : ∀ m t,
      0 ≤ (sylowBurnsideMatrix (p m) (k m) (P m : Subgroup _)).maxTvDist
          (sylowBurnsideStatDist (p m) (k m) (P m : Subgroup _)) t ∧
        (sylowBurnsideMatrix (p m) (k m) (P m : Subgroup _)).maxTvDist
          (sylowBurnsideStatDist (p m) (k m) (P m : Subgroup _)) t ≤ 1 :=
    fun m t ↦ ⟨Matrix.maxTvDist_nonneg _ _ _, maxTvDist_sylow_le_one _ _ _ _⟩
  let f_hi : ℝ → ℝ := fun c ↦ 2 * (1 - Real.exp (-Real.exp (-c)))
  let f_lo : ℝ → ℝ := fun c ↦ (1 - Real.exp (-Real.exp c)) * (1 - Real.exp (-c))
  have hf_hi : Tendsto f_hi atTop (𝓝 0) := by
    have h1 : Tendsto (fun c : ℝ ↦ Real.exp (-c)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun c : ℝ ↦ Real.exp (-Real.exp (-c))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h1.neg
    simpa [f_hi] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h2).const_mul 2
  have hf_lo : Tendsto f_lo atTop (𝓝 1) := by
    have h1 : Tendsto (fun c : ℝ ↦ Real.exp (-Real.exp c)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr Real.tendsto_exp_atTop)
    have h2 : Tendsto (fun c : ℝ ↦ Real.exp (-c)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa [f_lo] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h2)
  have hhi : ∀ c > 0, ∀ᶠ m in atTop,
      (sylowBurnsideMatrix (p m) (k m) (P m : Subgroup _)).maxTvDist
        (sylowBurnsideStatDist (p m) (k m) (P m : Subgroup _))
        ⌊(p m : ℝ) * Real.log (k m : ℝ) + c * (p m : ℝ)⌋₊ ≤ f_hi c := by
    intro c _
    have hlim := tendsto_maxTvDist_sylow_cutoff c P hp hk hkp
    have hpos : 0 < 1 - Real.exp (-Real.exp (-c)) := by
      have : Real.exp (-Real.exp (-c)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _))
      linarith
    have hlt : 1 - Real.exp (-Real.exp (-c)) < f_hi c := by dsimp only [f_hi]; linarith
    exact hlim.eventually (eventually_le_nhds hlt)
  have hlo : ∀ c > 0, ∀ᶠ m in atTop,
      f_lo c ≤ (sylowBurnsideMatrix (p m) (k m) (P m : Subgroup _)).maxTvDist
        (sylowBurnsideStatDist (p m) (k m) (P m : Subgroup _))
        ⌊(p m : ℝ) * Real.log (k m : ℝ) - c * (p m : ℝ)⌋₊ := by
    intro c _
    have hlim := tendsto_maxTvDist_sylow_cutoff (-c) P hp hk hkp
    have h1 : 0 < 1 - Real.exp (-Real.exp c) := by
      have : Real.exp (-Real.exp c) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _))
      linarith
    have h2 : 1 - Real.exp (-c) < 1 := by linarith [Real.exp_pos (-c)]
    have hlt : f_lo c < 1 - Real.exp (-Real.exp (-(-c))) := by
      dsimp only [f_lo]; rw [neg_neg]; nlinarith
    have hev := hlim.eventually (eventually_ge_nhds hlt)
    filter_upwards [hev] with m hm
    simpa only [sub_eq_add_neg, neg_mul] using hm
  exact ProbabilityTheory.hasCutoff_of_window ht hwt hd hd_bounds hhi hf_hi hlo hf_lo

/-- Cutoff specialized to `sylowBlockSubgroup (p m) (k m)`. -/
theorem hasCutoff_sylowBlockSubgroup {p k : ℕ → ℕ} [∀ m, Fact (p m).Prime]
    (hp : Tendsto p atTop atTop) (hk : Tendsto k atTop atTop) (hkp : ∀ m, k m < p m) :
    ProbabilityTheory.HasCutoff
      (fun m t ↦ (sylowBurnsideMatrix (p m) (k m) (sylowBlockSubgroup (p m) (k m))).maxTvDist
        (sylowBurnsideStatDist (p m) (k m) (sylowBlockSubgroup (p m) (k m))) t)
      (fun m ↦ (p m : ℝ) * Real.log (k m : ℝ)) :=
  hasCutoff_sylowBurnside (fun m ↦ sylowBlock (p m) (k m) (hkp m)) hp hk hkp

/-- **Non-cutoff for fixed `k` (Abstract / Remark 1.2)**: when `k_m` stabilizes at `k₀ ≥ 1` and
`p_m → ∞`, the Sylow--Burnside process does not exhibit cutoff at any scale. -/
theorem not_exists_hasCutoff_sylowBurnside_fixed {p k : ℕ → ℕ} [∀ m, Fact (p m).Prime]
    {k₀ : ℕ} (P : ∀ m, Sylow (p m) (Equiv.Perm (Fin (p m * k m))))
    (hp : Tendsto p atTop atTop) (hk : Tendsto k atTop (𝓝 k₀))
    (hkpos : ∀ m, 1 ≤ k m) (hkp : ∀ m, k m < p m) :
    ¬ ∃ t, ProbabilityTheory.HasCutoff
      (fun m n ↦ (sylowBurnsideMatrix (p m) (k m) (P m : Subgroup _)).maxTvDist
        (sylowBurnsideStatDist (p m) (k m) (P m : Subgroup _)) n) t := by
  have hk0 : 1 ≤ k₀ := by
    have hev : ∀ᶠ m in atTop, k m = k₀ := by
      simpa [nhds_discrete, Filter.tendsto_pure] using hk
    obtain ⟨m, hm⟩ := hev.exists
    rw [← hm]; exact hkpos m
  have hhd : ∀ m, Antitone (fun n ↦ (sylowBurnsideMatrix (p m) (k m)
      (P m : Subgroup _)).maxTvDist (sylowBurnsideStatDist (p m) (k m) (P m : Subgroup _)) n) :=
    fun m ↦ Matrix.maxTvDist_antitone (isStochasticMatrix_sylowBurnsideMatrix _ _ _)
      (isStationaryMeasure_sylowBurnsideMatrix _ _ _)
  let L₁ : ℝ := 1 - (1 - Real.exp (-1)) ^ k₀
  let L₂ : ℝ := 1 - (1 - Real.exp (-2)) ^ k₀
  have hL₁_lt : L₁ < 1 := by
    have h0 : 0 < 1 - Real.exp (-1) := by
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    have hpow : 0 < (1 - Real.exp (-1)) ^ k₀ := pow_pos h0 k₀
    dsimp only [L₁]; linarith
  have hL₂_pos : 0 < L₂ := by
    have h0 : 0 ≤ 1 - Real.exp (-2) := by
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
    have h1 : 1 - Real.exp (-2) < 1 := by linarith [Real.exp_pos (-2)]
    have hpow : (1 - Real.exp (-2)) ^ k₀ < 1 := pow_lt_one₀ h0 h1 (by omega)
    dsimp only [L₂]; linarith
  let α : ℝ := L₂ / 2
  let β : ℝ := (1 + L₁) / 2
  have hα : 0 < α := half_pos hL₂_pos
  have hβ : β < 1 := by dsimp only [β]; linarith
  have hs : ∀ᶠ m in atTop, 0 < (p m : ℝ) := by
    filter_upwards [hp.eventually (eventually_ge_atTop 1)] with m hm
    exact_mod_cast hm
  have hupper : ∀ᶠ m in atTop,
      (sylowBurnsideMatrix (p m) (k m) (P m : Subgroup _)).maxTvDist
        (sylowBurnsideStatDist (p m) (k m) (P m : Subgroup _)) ⌊(1 : ℝ) * (p m : ℝ)⌋₊ ≤ β := by
    have hlim := tendsto_maxTvDist_sylow_fixed P hp hk hkpos hkp (c := 1) zero_le_one
    have hlt : 1 - (1 - Real.exp (-1)) ^ k₀ < β := by dsimp only [β, L₁] at hL₁_lt ⊢; linarith
    exact hlim.eventually (eventually_le_nhds hlt)
  have hlower : ∀ᶠ m in atTop,
      α ≤ (sylowBurnsideMatrix (p m) (k m) (P m : Subgroup _)).maxTvDist
        (sylowBurnsideStatDist (p m) (k m) (P m : Subgroup _)) ⌊(2 : ℝ) * (p m : ℝ)⌋₊ := by
    have hlim := tendsto_maxTvDist_sylow_fixed P hp hk hkpos hkp (c := 2) (by norm_num)
    have hlt : α < 1 - (1 - Real.exp (-2)) ^ k₀ := by dsimp only [α, L₂] at hL₂_pos ⊢; linarith
    exact hlim.eventually (eventually_ge_nhds hlt)
  exact ProbabilityTheory.not_exists_hasCutoff_of_antitone hhd hα hβ one_pos (by norm_num) hs
    hupper hlower

/-- Non-cutoff for fixed `k` specialized to `sylowBlockSubgroup (p m) (k m)`. -/
theorem not_exists_hasCutoff_sylowBlockSubgroup_fixed {p k : ℕ → ℕ} [∀ m, Fact (p m).Prime]
    {k₀ : ℕ} (hp : Tendsto p atTop atTop) (hk : Tendsto k atTop (𝓝 k₀))
    (hkpos : ∀ m, 1 ≤ k m) (hkp : ∀ m, k m < p m) :
    ¬ ∃ t, ProbabilityTheory.HasCutoff
      (fun m n ↦ (sylowBurnsideMatrix (p m) (k m) (sylowBlockSubgroup (p m) (k m))).maxTvDist
        (sylowBurnsideStatDist (p m) (k m) (sylowBlockSubgroup (p m) (k m))) n) t :=
  not_exists_hasCutoff_sylowBurnside_fixed (fun m ↦ sylowBlock (p m) (k m) (hkp m))
    hp hk hkpos hkp

end LimitProfileTheorems

/-! ### 2. Variable starting-state bounds and limit profiles (Remark 1.4(3)) -/

section VariableStartProfiles

/-- Literal cardinality-parameterized form of `\label{thrm:bound}`: if `|P σ P| = p ^ a`, then
`|‖P^t_σ - π‖_TV - (1 - (1 - (1 - 1/p)^t)^(2k - a))| ≤ 4 p^4 / (p - 1)! + t / (p - 2)!`. -/
theorem abs_tvDistVec_sylow_pow_sub_le_of_card_eq (p k : ℕ) [hp : Fact p.Prime] (hp11 : 11 ≤ p)
    (hk : k < p) (P : Sylow p (Equiv.Perm (Fin (p * k)))) (σ : Equiv.Perm (Fin (p * k)))
    {a t : ℕ} (ha : Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p ^ a) (ht : 1 ≤ t) :
    |ProbabilityTheory.tvDistVec
          ((sylowBurnsideMatrix p k (P : Subgroup _) ^ t) σ)
          (sylowBurnsideStatDist p k (P : Subgroup _)) -
        (1 - (1 - (1 - 1 / (p : ℝ)) ^ t) ^ (2 * k - a))| ≤
      4 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ) + (t : ℝ) / (Nat.factorial (p - 2) : ℝ) := by
  have ha' : Nat.card (DoubleCoset.doubleCoset σ
      (↑(P : Subgroup (Equiv.Perm (Fin (p * k)))) : Set _)
      ↑(P : Subgroup (Equiv.Perm (Fin (p * k))))) = p ^ a := ha
  have hlog : sylowCosetLog p k (P : Subgroup _) σ = a := by
    rw [sylowCosetLog_def, ha', Nat.log_pow hp.out.one_lt]
  simpa only [hlog] using abs_tvDistVec_sylow_pow_sub_le p k hp11 hk P σ ht

/-- Fixed-defect variable-`σ` limit profile (Remark 1.4(3)): if `r_m = 2 * k_m - T_m(σ_m)`
stabilizes at `r₀ ≥ 1` while `p_m → ∞`, then for every `c ≥ 0`,
`‖P^{⌊c p_m⌋}_{σ_m} - π_m‖_TV → 1 - (1 - e^{-c})^{r₀}`. -/
theorem tendsto_tvDistVec_sylow_fixed {p k : ℕ → ℕ} [∀ m, Fact (p m).Prime] {r₀ : ℕ} {c : ℝ}
    (P : ∀ m, Sylow (p m) (Equiv.Perm (Fin (p m * k m))))
    (σ : ∀ m, Equiv.Perm (Fin (p m * k m)))
    (hp : Tendsto p atTop atTop) (hkp : ∀ m, k m < p m)
    (hr : Tendsto (fun m ↦ 2 * k m - sylowCosetLog (p m) (k m) (P m) (σ m)) atTop (𝓝 r₀))
    (hr0 : 1 ≤ r₀) (hc : 0 ≤ c) :
    Tendsto (fun m ↦ ProbabilityTheory.tvDistVec
        ((sylowBurnsideMatrix (p m) (k m) (P m : Subgroup _) ^ ⌊c * (p m : ℝ)⌋₊) (σ m))
        (sylowBurnsideStatDist (p m) (k m) (P m : Subgroup _)))
      atTop (𝓝 (1 - (1 - Real.exp (-c)) ^ r₀)) := by
  let r : ℕ → ℕ := fun m ↦ 2 * k m - sylowCosetLog (p m) (k m) (P m) (σ m)
  have hr_ev : ∀ᶠ m in atTop, r m = r₀ := by
    simpa [nhds_discrete, Filter.tendsto_pure] using hr
  have hr_le_k : ∀ m, r m ≤ k m := fun m ↦ by
    have hbd := (card_doubleCoset_sylow_eq_pow (p m) (k m) (hkp m) (P m) (σ m)).2
    dsimp only [r]; omega
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_mul, Nat.floor_zero, neg_zero, Real.exp_zero, sub_self,
      zero_pow (by omega : r₀ ≠ 0), sub_zero]
    have hlo : Tendsto (fun m ↦ 1 - 1 / (p m : ℝ)) atTop (𝓝 1) := by
      have hpinv : Tendsto (fun m ↦ 1 / (p m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hp)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hr_ev] with m hm
      have hk1 : 1 ≤ k m := (hr0.trans_eq hm.symm).trans (hr_le_k m)
      rw [tvDistVec_sylow_zero]
      linarith [sylowBurnsideStatDist_sylow_le_inv_prime hk1 (hkp m) (P m) (σ m)]
    · filter_upwards with m
      exact tvDistVec_le_one_of_isProbDist (by
        have hPt := (isStochasticMatrix_sylowBurnsideMatrix (p m) (k m) (P m : Subgroup _)).pow 0
        exact ProbabilityTheory.isProbDist_iff.mpr ⟨hPt.nonneg _, hPt.row_sum _⟩)
        (isProbDist_sylowBurnsideStatDist _ _ _)
  · have hlim : Tendsto (fun m ↦ 1 - (1 - (1 - 1 / (p m : ℝ)) ^ ⌊c * (p m : ℝ)⌋₊) ^ r m)
        atTop (𝓝 (1 - (1 - Real.exp (-c)) ^ r₀)) :=
      tendsto_const_nhds.sub (tendsto_geomMax_fixed' hp hr hc)
    have herr := tendsto_burnsideError_linear c hp
    refine tendsto_of_abs_sub_le hlim herr ?_
    have hp11 : ∀ᶠ m in atTop, 11 ≤ p m := hp.eventually (eventually_ge_atTop 11)
    have hfl1 : ∀ᶠ m in atTop, 1 ≤ ⌊c * (p m : ℝ)⌋₊ := by
      have hmul : Tendsto (fun m ↦ c * (p m : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hp).const_mul_atTop hc_pos
      filter_upwards [hmul.eventually (eventually_ge_atTop 1)] with m hm
      exact Nat.le_floor (by simpa using hm)
    filter_upwards [hp11, hfl1] with m hm11 hm1
    exact abs_tvDistVec_sylow_pow_sub_le (p m) (k m) hm11 (hkp m) (P m) (σ m) hm1

/-- One-step convergence from maximal-size double cosets (Remark 1.4(3)): if `T_m(σ_m) = 2 * k_m`
eventually and `p_m → ∞`, then `‖P_{σ_m} - π_m‖_TV → 0` in `1` step. -/
theorem tendsto_tvDistVec_sylow_one_step_of_maxCoset {p k : ℕ → ℕ} [∀ m, Fact (p m).Prime]
    (P : ∀ m, Sylow (p m) (Equiv.Perm (Fin (p m * k m))))
    (σ : ∀ m, Equiv.Perm (Fin (p m * k m)))
    (hp : Tendsto p atTop atTop) (hkp : ∀ m, k m < p m)
    (hmax : ∀ᶠ m in atTop, sylowCosetLog (p m) (k m) (P m) (σ m) = 2 * k m) :
    Tendsto (fun m ↦ ProbabilityTheory.tvDistVec
        ((sylowBurnsideMatrix (p m) (k m) (P m : Subgroup _) ^ 1) (σ m))
        (sylowBurnsideStatDist (p m) (k m) (P m : Subgroup _)))
      atTop (𝓝 0) := by
  have herr : Tendsto (fun m ↦
      4 * (p m : ℝ) ^ 4 / (Nat.factorial (p m - 1) : ℝ) +
        (1 : ℝ) / (Nat.factorial (p m - 2) : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_burnsideError_of_le (p := p) (t := fun _ ↦ 1) 0 (C := 1) hp
      (Eventually.of_forall fun _ ↦ by simp)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr ?_ ?_
  · filter_upwards with m
    exact ProbabilityTheory.tvDistVec_nonneg _ _
  · filter_upwards [hp.eventually (eventually_ge_atTop 11), hmax] with m hm11 hmmax
    have hbd := (abs_sub_le_iff.mp
      (abs_tvDistVec_sylow_pow_sub_le (p m) (k m) hm11 (hkp m) (P m) (σ m) le_rfl)).1
    have hsub : 2 * k m - sylowCosetLog (p m) (k m) (P m) (σ m) = 0 := by omega
    rw [hsub, pow_zero, sub_self, sub_zero] at hbd
    simpa using hbd

/-- Diverging-defect variable-`σ` limit profile (Remark 1.4(3)): if
`r_m = 2 * k_m - T_m(σ_m) → ∞` while `p_m → ∞` and `k_m < p_m`, then for every `c : ℝ`,
`‖P^{⌊p_m log r_m + c p_m⌋}_{σ_m} - π_m‖_TV → 1 - exp(-e^{-c})`. -/
theorem tendsto_tvDistVec_sylow_cutoff {p k : ℕ → ℕ} [∀ m, Fact (p m).Prime] (c : ℝ)
    (P : ∀ m, Sylow (p m) (Equiv.Perm (Fin (p m * k m))))
    (σ : ∀ m, Equiv.Perm (Fin (p m * k m)))
    (hp : Tendsto p atTop atTop) (hkp : ∀ m, k m < p m)
    (hr : Tendsto (fun m ↦ 2 * k m - sylowCosetLog (p m) (k m) (P m) (σ m)) atTop atTop) :
    Tendsto (fun m ↦ ProbabilityTheory.tvDistVec
        ((sylowBurnsideMatrix (p m) (k m) (P m : Subgroup _) ^
          ⌊(p m : ℝ) * Real.log ((2 * k m - sylowCosetLog (p m) (k m) (P m) (σ m) : ℕ) : ℝ) +
            c * (p m : ℝ)⌋₊) (σ m))
        (sylowBurnsideStatDist (p m) (k m) (P m : Subgroup _)))
      atTop (𝓝 (1 - Real.exp (-Real.exp (-c)))) := by
  let r : ℕ → ℕ := fun m ↦ 2 * k m - sylowCosetLog (p m) (k m) (P m) (σ m)
  have hrp : ∀ᶠ m in atTop, r m < p m := Eventually.of_forall fun m ↦ by
    have hbd := (card_doubleCoset_sylow_eq_pow (p m) (k m) (hkp m) (P m) (σ m)).2
    have hkp' := hkp m
    dsimp only [r]; omega
  have hlim : Tendsto (fun m ↦
      1 - (1 - (1 - 1 / (p m : ℝ)) ^
        ⌊(p m : ℝ) * Real.log (r m : ℝ) + c * (p m : ℝ)⌋₊) ^ r m)
      atTop (𝓝 (1 - Real.exp (-Real.exp (-c)))) :=
    tendsto_const_nhds.sub (tendsto_geomMax_diverging' c hp hr hrp)
  have herr := tendsto_burnsideError_cutoff c hp hrp
  refine tendsto_of_abs_sub_le hlim herr ?_
  have hp11 : ∀ᶠ m in atTop, 11 ≤ p m := hp.eventually (eventually_ge_atTop 11)
  have hlog : Tendsto (fun m ↦ Real.log (r m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hr)
  have hfl1 : ∀ᶠ m in atTop, 1 ≤ ⌊(p m : ℝ) * Real.log (r m : ℝ) + c * (p m : ℝ)⌋₊ := by
    filter_upwards [hp.eventually (eventually_ge_atTop 1),
      hlog.eventually (eventually_ge_atTop (1 - c))] with m hpm hlm
    have hpmR : (1 : ℝ) ≤ (p m : ℝ) := by exact_mod_cast hpm
    have harg : (1 : ℝ) ≤ (p m : ℝ) * Real.log (r m : ℝ) + c * (p m : ℝ) := by nlinarith
    exact Nat.le_floor (by simpa using harg)
  filter_upwards [hp11, hfl1] with m hm11 hm1
  exact abs_tvDistVec_sylow_pow_sub_le (p m) (k m) hm11 (hkp m) (P m) (σ m) hm1

end VariableStartProfiles

end Papers.arxiv_2511_01058
