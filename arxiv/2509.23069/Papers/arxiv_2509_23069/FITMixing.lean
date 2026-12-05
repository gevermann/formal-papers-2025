module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Teyssier, "Every cutoff profile is
   possible", arXiv:2509.23069, https://arxiv.org/abs/2509.23069, DOI:
   https://doi.org/10.1214/26-ejp1541. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2509.23069/README.md.
-/

public import Papers.arxiv_2509_23069.ScalingTriplets
public import Papers.arxiv_2509_23069.FITHitting
public import Papers.arxiv_2509_23069.BoundedWindow

/-!
# Total-Variation Mixing Estimates and Bounded-Window Realization for FIT Markov Chains

This module formalizes the per-state and worst-case total-variation mixing profiles
$\mathrm{d}_x^{(\varepsilon)}(t)$ and $\mathrm{d}^{(\varepsilon)}(t)$ of fruit-inosculated-tree
(FIT) Markov chains, their quantitative linear-in-$\ell_0$ fruit-occupancy and total-variation
approximation bounds against the deterministic target profile $F_{(k, \ell, \rho)} = 1 - G$, the
bounded-window discrete-time realization theorem on $\mathcal{B}$, and the submultiplicativity
obstruction demonstrating necessity of the window constraint $W(f) \le L(f)$.

## Main declarations

* `fitStateTvDist`, `fitMaxTvDist`, `fitMaxTvDist_eq_maxTvDist`: per-state and worst-case
  total-variation distances $\mathrm{d}_x^{(\varepsilon)}(t)$ and
  $\mathrm{d}^{(\varepsilon)}(t)$ and bridge to `Matrix.maxTvDist`.
* `one_sub_linear_le_fitLaw_branch_fruit`, `abs_fitLaw_trunk_fruit_sub_trunk_zero_le`,
  `abs_fitLaw_trunk_zero_hitFruit_le_sub_fitHitCDF_le`,
  `abs_fitLaw_trunk_zero_fruit_sub_fitHitCDF_le`, `exists_const_eps_fitLaw_fruit_bounds`:
  quantitative linear-in-$\ell_0$ and qualitative fruit-occupancy bounds from branch and trunk
  states.
* `fitTargetProfile_sub_linear_le_fitStationary_sub_pow_fruit`,
  `abs_fitMaxTvDist_sub_fitTargetProfile_le_linear`,
  `exists_const_eps_abs_fitMaxTvDist_sub_fitTargetProfile_le`: root-to-fruit lower bound and uniform
  linear-in-$\ell_0$ worst-case total-variation approximation
  $|\mathrm{d}^{(\varepsilon)}(t) - F(t)| \le (16\ell_0 + 8)\varepsilon$.
* `natProfileSupDist`, `exists_markovChain_seq_natProfileSupDist_tendsto`,
  `exists_markovChain_seq_canonicalBoundedWindowProfile`,
  `exists_markovChain_seq_boundedWindowBoundaryCounterexample`: guarded discrete supremum distance
  and uniform realization of every $f \in \mathcal{B}$ by primitive finite Markov chains.
* `maxTvDist_add_le_two_mul`, `maxTvDist_two_mul_le_two_mul_sq`,
  `exists_pos_maxTvDist_le_exp_of_lt_half`, `longLowPlateauCounterexample`,
  `not_exists_markovChain_seq_longLowPlateauCounterexample`: submultiplicativity
  $\mathrm{d}(s + t) \le 2\mathrm{d}(s)\mathrm{d}(t)$, exponential decay below $1/2$, and refutation
  of bounded-window realization without $W(f) \le L(f)$.

## Source correspondence

`main.tex`:
* Section 3.3 (`main.tex:615-622`): `fitStateTvDist`, `fitMaxTvDist`, `fitMaxTvDist_eq_maxTvDist`.
* `\label{lem: probability to be at the fruit at a given time}` (`main.tex:627-658`):
  `one_sub_linear_le_fitLaw_branch_fruit`, `abs_fitLaw_trunk_fruit_sub_trunk_zero_le`,
  `abs_fitLaw_trunk_zero_hitFruit_le_sub_fitHitCDF_le`,
  `abs_fitLaw_trunk_zero_fruit_sub_fitHitCDF_le`, `exists_const_eps_fitLaw_fruit_bounds`.
* `\label{prop: total variation estimate explicit with epsilon}` (`main.tex:662-687`):
  `fitTargetProfile_sub_linear_le_fitStationary_sub_pow_fruit`,
  `abs_fitMaxTvDist_sub_fitTargetProfile_le_linear`,
  `exists_const_eps_abs_fitMaxTvDist_sub_fitTargetProfile_le`.
* `\label{prop: strongest result for discrete and bounded time}` (`main.tex:715-728`):
  `natProfileSupDist`, `exists_markovChain_seq_natProfileSupDist_tendsto`,
  `exists_markovChain_seq_canonicalBoundedWindowProfile`,
  `exists_markovChain_seq_boundedWindowBoundaryCounterexample`.
* Remark 3.9 (`main.tex:729-731`): `maxTvDist_add_le_two_mul`, `maxTvDist_two_mul_le_two_mul_sq`,
  `exists_pos_maxTvDist_le_exp_of_lt_half`, `longLowPlateauCounterexample`,
  `not_exists_markovChain_seq_longLowPlateauCounterexample`.

## Formalization notes

* In Remark 3.9 (`main.tex:730`), the prose writes submultiplicativity as
  "$\mathrm{d}(t) \le 2 \mathrm{d}(t)^2$", a typographical slip for
  $\mathrm{d}(2t) \le 2 \mathrm{d}(t)^2$ (citing Levin–Peres Section 4.7). Both the general
  submultiplicative inequality $\mathrm{d}(s + t) \le 2 \mathrm{d}(s) \mathrm{d}(t)$
  (`maxTvDist_add_le_two_mul`) and its $s = t$ specialization
  $\mathrm{d}(2t) \le 2 \mathrm{d}(t)^2$ (`maxTvDist_two_mul_le_two_mul_sq`), together with the
  resulting exponential bound (`exists_pos_maxTvDist_le_exp_of_lt_half`) and low-plateau
  counterexample (`not_exists_markovChain_seq_longLowPlateauCounterexample`), are formalized.
-/

@[expose] public section

namespace Papers.arxiv_2509_23069

open Filter Finset MeasureTheory Set ProbabilityTheory
open scoped BigOperators Matrix NNReal ENNReal Topology

private lemma eps_mem_half_of_mem_eight {a : ℕ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / (8 * (a : ℝ) + 8))) :
    ε ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have hden : (0 : ℝ) < 8 * (a : ℝ) + 8 := by positivity
  have hlt : (8 * (a : ℝ) + 8) * ε < 1 := by
    have := mul_lt_mul_of_pos_left hε.2 hden
    rwa [mul_one_div_cancel hden.ne'] at this
  exact ⟨hε.1, by nlinarith [Nat.cast_nonneg (α := ℝ) a, hε.1]⟩

private lemma row_isProbDist_of_isStochasticMatrix {S : Type*} [Fintype S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (x : S) : IsProbDist (P x) :=
  ⟨fun y ↦ hP.nonneg x y, hP.row_sum x⟩

/-! ### 1. Per-state and worst-case TV distance for FIT chains -/

section FITMixingDefs

/-- Per-state total-variation distance $\mathrm{d}_x^{(\varepsilon)}(t) =
d_{\mathrm{TV}}(P^t(x, \cdot), \pi_\varepsilon)$ of the FIT Markov chain started at $x$. -/
noncomputable def fitStateTvDist (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ)
    (x : FITState k ℓ) (t : ℕ) : ℝ :=
  tvDistVec ((fitMatrix k ℓ ρ ε ^ t) x) (fitStationary k ℓ ρ ε)

lemma fitStateTvDist_def (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ)
    (x : FITState k ℓ) (t : ℕ) :
    fitStateTvDist k ℓ ρ ε x t =
      tvDistVec ((fitMatrix k ℓ ρ ε ^ t) x) (fitStationary k ℓ ρ ε) := rfl

/-- Worst-case total-variation distance
$\mathrm{d}^{(\varepsilon)}(t) = \max_{x \in S} \mathrm{d}_x^{(\varepsilon)}(t)$ of the FIT Markov
chain at step $t$. -/
noncomputable def fitMaxTvDist (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ) (t : ℕ) :
    ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x ↦ fitStateTvDist k ℓ ρ ε x t

lemma fitMaxTvDist_def (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ) (t : ℕ) :
    fitMaxTvDist k ℓ ρ ε t =
      Finset.univ.sup' Finset.univ_nonempty fun x ↦ fitStateTvDist k ℓ ρ ε x t := rfl

lemma fitStateTvDist_le_fitMaxTvDist (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ)
    (x : FITState k ℓ) (t : ℕ) :
    fitStateTvDist k ℓ ρ ε x t ≤ fitMaxTvDist k ℓ ρ ε t :=
  Finset.le_sup' (f := fun y ↦ fitStateTvDist k ℓ ρ ε y t) (Finset.mem_univ x)

/-- Bridge identifying `fitMaxTvDist` with `Matrix.maxTvDist` of `fitMatrix` against
`fitStationary`. -/
theorem fitMaxTvDist_eq_maxTvDist (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ)
    (t : ℕ) :
    fitMaxTvDist k ℓ ρ ε t = (fitMatrix k ℓ ρ ε).maxTvDist (fitStationary k ℓ ρ ε) t :=
  (Matrix.maxTvDist_eq_sup' (fitMatrix k ℓ ρ ε) (fitStationary k ℓ ρ ε) t).symm

end FITMixingDefs

/-! ### 2. Fruit-occupancy estimates at fixed times -/

section FruitOccupancy

variable {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}

/-- Quantitative branch fruit-occupancy lower bound: under `IsWeakFITParams`,
$\varepsilon \in (0, 1/(8\ell_0 + 8))$, and $t \ge \ell_0$, starting from `.branch i r` gives
$\mathbb{P}_{y}(X_t = z) \ge 1 - (9\ell_0 + 4)\varepsilon$. -/
theorem one_sub_linear_le_fitLaw_branch_fruit (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / (8 * (ℓ 0 : ℝ) + 8))) (i : Fin k) (r : Fin (ℓ i.succ - 1))
    {t : ℕ} (ht : ℓ 0 ≤ t) :
    1 - (9 * (ℓ 0 : ℝ) + 4) * ε ≤
      (fitLaw k ℓ ρ ε (.branch i r)).real {ω | ω t = .fruit} := by
  have hε' := eps_mem_half_of_mem_eight hε
  set d := ℓ i.succ - 1 - (r : ℕ)
  have hd_le : d ≤ t := by have := hP.ell_succ_le i; omega
  have hsub : {ω : ℕ → FITState k ℓ | fitHitFruit ω = (d : WithTop ℕ)} ⊆
      {ω | fitHitFruit ω ≤ (t : WithTop ℕ)} := fun ω hω ↦ by
    change fitHitFruit ω ≤ (t : WithTop ℕ)
    rw [show fitHitFruit ω = (d : WithTop ℕ) from hω]
    exact WithTop.coe_le_coe.mpr hd_le
  have hhit_le : 1 - (ℓ 0 : ℝ) * ε ≤
      (fitLaw k ℓ ρ ε (.branch i r)).real {ω | fitHitFruit ω ≤ (t : WithTop ℕ)} :=
    (one_sub_ell_zero_mul_le_fitLaw_branch_hitFruit hP hε' i r).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
  have hpost := fitLaw_hit_sub_linear_le_fitLaw_fruit hP hε (.branch i r) (le_rfl : t ≤ t)
  linarith

/-- Quantitative trunk-shift comparison: under `IsWeakFITParams` and $\varepsilon \in (0, 1/2)$,
for every $0 \le j \le \ell_0$ and $t \ge 0$,
$|\mathbb{P}_{x_j}(X_t = z) - \mathbb{P}_{x_0}(X_{t+j} = z)| \le \ell_0 \varepsilon$. -/
theorem abs_fitLaw_trunk_fruit_sub_trunk_zero_le (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (j : Fin (ℓ 0 + 1)) (t : ℕ) :
    |(fitLaw k ℓ ρ ε (.trunk j)).real {ω | ω t = .fruit} -
      (fitLaw k ℓ ρ ε (.trunk 0)).real {ω | ω (t + (j : ℕ)) = .fruit}| ≤ (ℓ 0 : ℝ) * ε := by
  set P := fitMatrix k ℓ ρ ε
  have hS := isStochasticMatrix_fitMatrix hP hε
  have hPj := hS.pow (j : ℕ)
  have hPt := hS.pow t
  rw [fitLaw_real_eval_eq_pow hP hε (.trunk j) .fruit t,
    fitLaw_real_eval_eq_pow hP hε (.trunk 0) .fruit (t + (j : ℕ)),
    Nat.add_comm t (j : ℕ), pow_add, Matrix.mul_apply]
  have hrow1 : (P ^ t) (.trunk j) .fruit =
      ∑ y : FITState k ℓ, (P ^ (j : ℕ)) (.trunk 0) y * (P ^ t) (.trunk j) .fruit := by
    rw [← Finset.sum_mul, hPj.row_sum (.trunk 0), one_mul]
  have hdiff : (P ^ t) (.trunk j) .fruit -
      ∑ y : FITState k ℓ, (P ^ (j : ℕ)) (.trunk 0) y * (P ^ t) y .fruit =
      ∑ y ∈ Finset.univ.erase (.trunk j),
        (P ^ (j : ℕ)) (.trunk 0) y * ((P ^ t) (.trunk j) .fruit - (P ^ t) y .fruit) := by
    conv_lhs => rw [hrow1]
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ (.trunk j))]
    simp only [sub_self, zero_add, mul_sub]
  have hbd_entry (y : FITState k ℓ) : |(P ^ t) (.trunk j) .fruit - (P ^ t) y .fruit| ≤ 1 := by
    have h1 := (row_isProbDist_of_isStochasticMatrix hPt (.trunk j)).le_one .fruit
    have h2 := (row_isProbDist_of_isStochasticMatrix hPt y).le_one .fruit
    exact abs_sub_le_iff.mpr ⟨by linarith [hPt.nonneg y .fruit],
      by linarith [hPt.nonneg (.trunk j) .fruit]⟩
  have herase_sum : ∑ y ∈ Finset.univ.erase (.trunk j), (P ^ (j : ℕ)) (.trunk 0) y =
      1 - (P ^ (j : ℕ)) (.trunk 0) (.trunk j) := by
    linarith [Finset.add_sum_erase Finset.univ ((P ^ (j : ℕ)) (.trunk 0))
      (Finset.mem_univ (.trunk j)), hPj.row_sum (.trunk 0)]
  calc |(P ^ t) (.trunk j) .fruit -
          ∑ y : FITState k ℓ, (P ^ (j : ℕ)) (.trunk 0) y * (P ^ t) y .fruit|
      = |∑ y ∈ Finset.univ.erase (.trunk j),
          (P ^ (j : ℕ)) (.trunk 0) y * ((P ^ t) (.trunk j) .fruit - (P ^ t) y .fruit)| := by
        rw [hdiff]
    _ ≤ ∑ y ∈ Finset.univ.erase (.trunk j),
          |(P ^ (j : ℕ)) (.trunk 0) y * ((P ^ t) (.trunk j) .fruit - (P ^ t) y .fruit)| :=
        abs_sum_le_sum_abs _ _
    _ = ∑ y ∈ Finset.univ.erase (.trunk j),
          (P ^ (j : ℕ)) (.trunk 0) y * |(P ^ t) (.trunk j) .fruit - (P ^ t) y .fruit| :=
        Finset.sum_congr rfl fun y _ ↦ by rw [abs_mul, abs_of_nonneg (hPj.nonneg _ y)]
    _ ≤ ∑ y ∈ Finset.univ.erase (.trunk j), (P ^ (j : ℕ)) (.trunk 0) y * 1 :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hbd_entry y) (hPj.nonneg _ y)
    _ = 1 - (P ^ (j : ℕ)) (.trunk 0) (.trunk j) := by simp [herase_sum]
    _ ≤ (j : ℝ) * ε := by linarith [one_sub_mul_le_pow_fitMatrix_trunk hP hε j]
    _ ≤ (ℓ 0 : ℝ) * ε :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ j.2)) hε.1.le

/-- Quantitative root cumulative-hitting approximation: under `IsWeakFITParams` and
$\varepsilon \in (0, 1/2)$, for all $t \in \mathbb{N}$,
$|\mathbb{P}_{x_0}(T_z \le t) - G(t)| \le (2\ell_0 + 1)\varepsilon$. -/
theorem abs_fitLaw_trunk_zero_hitFruit_le_sub_fitHitCDF_le (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (t : ℕ) :
    |(fitLaw k ℓ ρ ε (.trunk 0)).real {ω | fitHitFruit ω ≤ (t : WithTop ℕ)} -
      fitHitCDF k ℓ ρ (t : ℝ)| ≤ (2 * (ℓ 0 : ℝ) + 1) * ε := by
  have hmeas_hit : Measurable (fitHitFruit (k := k) (ℓ := ℓ)) := by
    rw [fitHitFruit_def]
    exact (Filtration.adapted_piLE.isStoppingTime_hittingAfter
      (f := Filtration.piLE (X := fun _ : ℕ ↦ FITState k ℓ))
      (measurableSet_singleton (FITState.fruit : FITState k ℓ))).measurable'
  let E : Fin k → Set (ℕ → FITState k ℓ) :=
    fun i ↦ {ω | fitHitFruit ω = ((ℓ 0 + ℓ i.succ : ℕ) : WithTop ℕ)}
  set H : Set (ℕ → FITState k ℓ) := {ω | fitHitFruit ω ≤ (t : WithTop ℕ)}
  have hE_meas (i : Fin k) : MeasurableSet (E i) :=
    (measurableSet_singleton _).preimage hmeas_hit
  have hH_meas : MeasurableSet H := measurableSet_Iic.preimage hmeas_hit
  have hdisj_all : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)) E :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne
      (hP.injective_ell_succ (Nat.add_left_cancel (WithTop.coe_inj.mp (h1.symm.trans h2))))
  have hE_lb (i : Fin k) :
      ρ i * (1 - (2 * (ℓ 0 : ℝ) + 1) * ε) ≤ (fitLaw k ℓ ρ ε (.trunk 0)).real (E i) := by
    have hT : ((ℓ 0 - ((0 : Fin (ℓ 0 + 1)) : ℕ) + ℓ i.succ : ℕ) : ℝ) ≤ 2 * (ℓ 0 : ℝ) + 1 := by
      exact_mod_cast (show ℓ 0 - 0 + ℓ i.succ ≤ 2 * ℓ 0 + 1 by have := hP.ell_succ_le i; omega)
    have h0 := mul_one_sub_mul_le_fitLaw_trunk_hitFruit hP hε 0 i
    simp only [Fin.val_zero, Nat.sub_zero] at h0
    exact (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hT hε.1.le) 1) (hP.rho_nonneg i)).trans h0
  let S_le := Finset.univ.filter (fun i : Fin k ↦ ℓ 0 + ℓ i.succ ≤ t)
  let S_gt := Finset.univ.filter (fun i : Fin k ↦ ¬ ℓ 0 + ℓ i.succ ≤ t)
  have hG_eq : fitHitCDF k ℓ ρ (t : ℝ) = ∑ i ∈ S_le, ρ i := fitHitCDF_nat_eq_sum_filter t
  have hG_compl : ∑ i ∈ S_gt, ρ i = 1 - fitHitCDF k ℓ ρ (t : ℝ) := by
    have hsp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
      (fun i : Fin k ↦ ℓ 0 + ℓ i.succ ≤ t) ρ
    linarith [hP.sum_rho]
  have hlin_nn : 0 ≤ (2 * (ℓ 0 : ℝ) + 1) * ε := mul_nonneg (by positivity) hε.1.le
  have hG_Icc := fitHitCDF_mem_Icc hP (t : ℝ)
  have hlo : fitHitCDF k ℓ ρ (t : ℝ) - (2 * (ℓ 0 : ℝ) + 1) * ε ≤
      (fitLaw k ℓ ρ ε (.trunk 0)).real H := by
    have hsub : (⋃ i ∈ S_le, E i) ⊆ H := Set.iUnion₂_subset fun i hi ω hω ↦ by
      change fitHitFruit ω ≤ (t : WithTop ℕ)
      rw [show fitHitFruit ω = ((ℓ 0 + ℓ i.succ : ℕ) : WithTop ℕ) from hω]
      exact WithTop.coe_le_coe.mpr (Finset.mem_filter.mp hi).2
    have hdisj_le : Set.PairwiseDisjoint (↑S_le : Set (Fin k)) E :=
      hdisj_all.subset (Finset.coe_subset.mpr (Finset.subset_univ _))
    have hmeas_sum : ∑ i ∈ S_le, (fitLaw k ℓ ρ ε (.trunk 0)).real (E i) ≤
        (fitLaw k ℓ ρ ε (.trunk 0)).real H := by
      have h1 := ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (μ := fitLaw k ℓ ρ ε (.trunk 0)) hsub)
      rwa [measure_biUnion_finset hdisj_le (fun i _ ↦ hE_meas i),
        ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _] at h1
    have hsum_lb : fitHitCDF k ℓ ρ (t : ℝ) * (1 - (2 * (ℓ 0 : ℝ) + 1) * ε) ≤
        ∑ i ∈ S_le, (fitLaw k ℓ ρ ε (.trunk 0)).real (E i) := by
      rw [hG_eq, Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ hE_lb i
    nlinarith [hG_Icc.2]
  have hhi : (fitLaw k ℓ ρ ε (.trunk 0)).real H ≤
      fitHitCDF k ℓ ρ (t : ℝ) + (2 * (ℓ 0 : ℝ) + 1) * ε := by
    set U := ⋃ i ∈ S_gt, E i
    have hdisj_gt : Set.PairwiseDisjoint (↑S_gt : Set (Fin k)) E :=
      hdisj_all.subset (Finset.coe_subset.mpr (Finset.subset_univ _))
    have hU_meas : MeasurableSet U :=
      MeasurableSet.biUnion S_gt.countable_toSet fun i _ ↦ hE_meas i
    have hdisj_HU : Disjoint H U := Set.disjoint_left.mpr fun ω hωH hωU ↦ by
      obtain ⟨i, hi, hωi⟩ := Set.mem_iUnion₂.mp hωU
      have hle : ℓ 0 + ℓ i.succ ≤ t := WithTop.coe_le_coe.mp (by
        change ((ℓ 0 + ℓ i.succ : ℕ) : WithTop ℕ) ≤ (t : WithTop ℕ)
        rw [← show fitHitFruit ω = ((ℓ 0 + ℓ i.succ : ℕ) : WithTop ℕ) from hωi]; exact hωH)
      exact (Finset.mem_filter.mp hi).2 hle
    have hu : fitLaw k ℓ ρ ε (.trunk 0) (H ∪ U) ≤ 1 := prob_le_one
    rw [measure_union hdisj_HU hU_meas] at hu
    have hR := ENNReal.toReal_mono ENNReal.one_ne_top hu
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one,
      measure_biUnion_finset hdisj_gt (fun i _ ↦ hE_meas i),
      ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _] at hR
    change (fitLaw k ℓ ρ ε (.trunk 0)).real H +
      ∑ i ∈ S_gt, (fitLaw k ℓ ρ ε (.trunk 0)).real (E i) ≤ 1 at hR
    have hsum_gt : (1 - fitHitCDF k ℓ ρ (t : ℝ)) * (1 - (2 * (ℓ 0 : ℝ) + 1) * ε) ≤
        ∑ i ∈ S_gt, (fitLaw k ℓ ρ ε (.trunk 0)).real (E i) := by
      rw [← hG_compl, Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ hE_lb i
    nlinarith [hG_Icc.1, hG_Icc.2]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Quantitative root fruit-occupancy approximation: under `IsWeakFITParams` and
$\varepsilon \in (0, 1/(8\ell_0 + 8))$, for all $t \in \mathbb{N}$,
$|\mathbb{P}_{x_0}(X_t = z) - G(t)| \le (10\ell_0 + 5)\varepsilon$. -/
theorem abs_fitLaw_trunk_zero_fruit_sub_fitHitCDF_le (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / (8 * (ℓ 0 : ℝ) + 8))) (t : ℕ) :
    |(fitLaw k ℓ ρ ε (.trunk 0)).real {ω | ω t = .fruit} - fitHitCDF k ℓ ρ (t : ℝ)| ≤
      (10 * (ℓ 0 : ℝ) + 5) * ε := by
  have hε' := eps_mem_half_of_mem_eight hε
  have hsub : {ω : ℕ → FITState k ℓ | ω t = .fruit} ⊆ {ω | fitHitFruit ω ≤ (t : WithTop ℕ)} :=
    fun ω hω ↦ by
      change fitHitFruit ω ≤ (t : WithTop ℕ)
      rw [fitHitFruit_def]
      exact hittingAfter_le_of_mem (Nat.zero_le t) (Set.mem_singleton_iff.mpr hω)
  have hle_hit : (fitLaw k ℓ ρ ε (.trunk 0)).real {ω | ω t = .fruit} ≤
      (fitLaw k ℓ ρ ε (.trunk 0)).real {ω | fitHitFruit ω ≤ (t : WithTop ℕ)} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hge_hit := fitLaw_hit_sub_linear_le_fitLaw_fruit hP hε (.trunk 0) (le_rfl : t ≤ t)
  have hcdf := abs_sub_le_iff.mp (abs_fitLaw_trunk_zero_hitFruit_le_sub_fitHitCDF_le hP hε' t)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Qualitative fruit-occupancy bounds for strict FIT tuples $(k, \ell, \rho) \in \mathcal{P}$:
there exist $C_2 > 0$ and $\varepsilon_2 > 0$ such that for $\varepsilon \in (0, \varepsilon_2)$,
branch states satisfy $\mathbb{P}_y(X_t = z) \ge 1 - C_2\varepsilon$ ($t \ge \ell_0$), trunk states
satisfy $|\mathbb{P}_{x_j}(X_t = z) - \mathbb{P}_{x_0}(X_{t+j} = z)| \le C_2\varepsilon$, and the
root satisfies $|\mathbb{P}_{x_0}(X_t = z) - G(t)| \le C_2\varepsilon$ ($t \ge \ell_0 + 1$). -/
theorem exists_const_eps_fitLaw_fruit_bounds (hP : IsFITParams k ℓ ρ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₂,
      (∀ (i : Fin k) (r : Fin (ℓ i.succ - 1)) {t : ℕ}, ℓ 0 ≤ t →
        1 - C₂ * ε ≤ (fitLaw k ℓ ρ ε (.branch i r)).real {ω | ω t = .fruit}) ∧
      (∀ (j : Fin (ℓ 0 + 1)) (t : ℕ),
        |(fitLaw k ℓ ρ ε (.trunk j)).real {ω | ω t = .fruit} -
          (fitLaw k ℓ ρ ε (.trunk 0)).real {ω | ω (t + (j : ℕ)) = .fruit}| ≤ C₂ * ε) ∧
      (∀ {t : ℕ}, ℓ 0 + 1 ≤ t →
        |(fitLaw k ℓ ρ ε (.trunk 0)).real {ω | ω t = .fruit} - fitHitCDF k ℓ ρ (t : ℝ)| ≤
          C₂ * ε) := by
  have hW := hP.isWeakFITParams
  refine ⟨10 * (ℓ 0 : ℝ) + 5, by positivity, 1 / (8 * (ℓ 0 : ℝ) + 8), by positivity,
    fun ε hε ↦ ⟨fun i r t ht ↦ ?_, fun j t ↦ ?_, fun _ ↦ ?_⟩⟩
  · nlinarith [one_sub_linear_le_fitLaw_branch_fruit hW hε i r ht,
      Nat.cast_nonneg (α := ℝ) (ℓ 0), hε.1]
  · nlinarith [abs_fitLaw_trunk_fruit_sub_trunk_zero_le hW (eps_mem_half_of_mem_eight hε) j t,
      Nat.cast_nonneg (α := ℝ) (ℓ 0), hε.1]
  · exact abs_fitLaw_trunk_zero_fruit_sub_fitHitCDF_le hW hε _

end FruitOccupancy

/-! ### 3. Explicit total-variation mixing estimates -/

section TVEstimates

variable {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}

/-- Single-state root-to-fruit lower bound: under `IsWeakFITParams` and
$\varepsilon \in (0, 1/(8\ell_0 + 8))$, for every $t \in \mathbb{N}$,
$F(t) - (14\ell_0 + 7)\varepsilon \le \pi_\varepsilon(z) - P^t(x_0, z)$. -/
theorem fitTargetProfile_sub_linear_le_fitStationary_sub_pow_fruit (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / (8 * (ℓ 0 : ℝ) + 8))) (t : ℕ) :
    fitTargetProfile k ℓ ρ (t : ℝ) - (14 * (ℓ 0 : ℝ) + 7) * ε ≤
      fitStationary k ℓ ρ ε .fruit - (fitMatrix k ℓ ρ ε ^ t) (.trunk 0) .fruit := by
  have hε' := eps_mem_half_of_mem_eight hε
  have hπ := one_sub_linear_le_fitStationary_fruit hP hε
  have h0 := (abs_sub_le_iff.mp (abs_fitLaw_trunk_zero_fruit_sub_fitHitCDF_le hP hε t)).1
  rw [fitLaw_real_eval_eq_pow hP hε' (.trunk 0) .fruit t] at h0
  rw [fitTargetProfile_def]
  linarith

/-- Quantitative linear-in-$\ell_0$ worst-case total-variation estimate: under `IsWeakFITParams` and
$\varepsilon \in (0, 1/(8\ell_0 + 8))$, for every $t \in \mathbb{N}$,
$|\mathrm{d}^{(\varepsilon)}(t) - F_{(k, \ell, \rho)}(t)| \le (16\ell_0 + 8)\varepsilon$. -/
theorem abs_fitMaxTvDist_sub_fitTargetProfile_le_linear (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / (8 * (ℓ 0 : ℝ) + 8))) (t : ℕ) :
    |fitMaxTvDist k ℓ ρ ε t - fitTargetProfile k ℓ ρ (t : ℝ)| ≤ (16 * (ℓ 0 : ℝ) + 8) * ε := by
  have hε' := eps_mem_half_of_mem_eight hε
  have hPt := (isStochasticMatrix_fitMatrix hP hε').pow t
  have hπ_prob := isProbDist_fitStationary k ℓ ρ ε
  have hπ_lb := one_sub_linear_le_fitStationary_fruit hP hε
  have hlo : fitTargetProfile k ℓ ρ (t : ℝ) - (16 * (ℓ 0 : ℝ) + 8) * ε ≤
      fitMaxTvDist k ℓ ρ ε t := by
    have hrow := row_isProbDist_of_isStochasticMatrix hPt (.trunk 0)
    have hsum_eq : ∑ y, (fitMatrix k ℓ ρ ε ^ t) (.trunk 0) y = ∑ y, fitStationary k ℓ ρ ε y :=
      hrow.sum_eq_one.trans hπ_prob.sum_eq_one.symm
    have hev := abs_sum_sub_le_tvDistVec hsum_eq ({FITState.fruit} : Finset (FITState k ℓ))
    rw [Finset.sum_singleton, ← fitStateTvDist_def] at hev
    have h1 := (neg_le_abs _).trans
      (hev.trans (fitStateTvDist_le_fitMaxTvDist k ℓ ρ ε (.trunk 0) t))
    have h2 := fitTargetProfile_sub_linear_le_fitStationary_sub_pow_fruit hP hε t
    nlinarith [Nat.cast_nonneg (α := ℝ) (ℓ 0), hε.1]
  have hhi : fitMaxTvDist k ℓ ρ ε t ≤
      fitTargetProfile k ℓ ρ (t : ℝ) + (16 * (ℓ 0 : ℝ) + 8) * ε := by
    rw [fitMaxTvDist_def]
    refine Finset.sup'_le _ _ fun x _ ↦ ?_
    by_cases ht : t ≤ ℓ 0
    · rw [fitTargetProfile_eq_one_of_le_ell_zero hP (Nat.cast_le.mpr ht), fitStateTvDist_def]
      have hle1 := tvDistVec_le_one (row_isProbDist_of_isStochasticMatrix hPt x) hπ_prob
      nlinarith [Nat.cast_nonneg (α := ℝ) (ℓ 0), hε.1]
    · have ht_ge : ℓ 0 ≤ t := by omega
      have htv := (abs_sub_le_iff.mp (tvDistVec_approx_one_sub_apply
        (row_isProbDist_of_isStochasticMatrix hPt x) hπ_prob .fruit)).1
      rw [← fitStateTvDist_def, ← fitLaw_real_eval_eq_pow hP hε' x .fruit t] at htv
      have hF_nn := (fitTargetProfile_mem_Icc hP (t : ℝ)).1
      cases x with
      | fruit =>
          have hfr := one_sub_linear_le_fitLaw_fruit hP hε t
          nlinarith [Nat.cast_nonneg (α := ℝ) (ℓ 0), hε.1]
      | branch i r =>
          have hbr := one_sub_linear_le_fitLaw_branch_fruit hP hε i r ht_ge
          nlinarith [Nat.cast_nonneg (α := ℝ) (ℓ 0), hε.1]
      | trunk j =>
          have hsh := (abs_sub_le_iff.mp (abs_fitLaw_trunk_fruit_sub_trunk_zero_le hP hε' j t)).2
          have hrt := (abs_sub_le_iff.mp
            (abs_fitLaw_trunk_zero_fruit_sub_fitHitCDF_le hP hε (t + (j : ℕ)))).2
          have hmon : fitHitCDF k ℓ ρ (t : ℝ) ≤ fitHitCDF k ℓ ρ ((t + (j : ℕ) : ℕ) : ℝ) :=
            monotone_fitHitCDF hP (Nat.cast_le.mpr (Nat.le_add_right t j))
          rw [fitTargetProfile_def]
          nlinarith [Nat.cast_nonneg (α := ℝ) (ℓ 0), hε.1]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Qualitative worst-case total-variation estimate for strict FIT tuples
$(k, \ell, \rho) \in \mathcal{P}$: there exist $C_3 > 0$ and $\varepsilon_3 > 0$ such that for all
$\varepsilon \in (0, \varepsilon_3)$ and all $t \in \mathbb{N}$,
$|\mathrm{d}^{(\varepsilon)}(t) - F_{(k, \ell, \rho)}(t)| \le C_3\varepsilon$. -/
theorem exists_const_eps_abs_fitMaxTvDist_sub_fitTargetProfile_le (hP : IsFITParams k ℓ ρ) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∃ ε₃ : ℝ, 0 < ε₃ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₃, ∀ t : ℕ,
      |fitMaxTvDist k ℓ ρ ε t - fitTargetProfile k ℓ ρ (t : ℝ)| ≤ C₃ * ε :=
  ⟨16 * (ℓ 0 : ℝ) + 8, by positivity, 1 / (8 * (ℓ 0 : ℝ) + 8), by positivity,
    fun _ hε t ↦ abs_fitMaxTvDist_sub_fitTargetProfile_le_linear hP.isWeakFITParams hε t⟩

end TVEstimates

/-! ### 4. Bounded-window realization by finite Markov chains -/

section BoundedWindowRealization

/-- Guarded discrete uniform distance $\sup_{t \in \mathbb{N}} |d(t) - f(t)|$ on
$\mathbb{N} \to \mathbb{R}$ (defaulting to $0$ if $\{|d(t) - f(t)| : t \in \mathbb{N}\}$ is not
bounded above). -/
noncomputable def natProfileSupDist (d f : ℕ → ℝ) : ℝ := by
  classical
  exact if BddAbove (Set.range fun t : ℕ ↦ |d t - f t|) then ⨆ t : ℕ, |d t - f t| else 0

lemma natProfileSupDist_def (d f : ℕ → ℝ) :
    natProfileSupDist d f = by
      classical
      exact if BddAbove (Set.range fun t : ℕ ↦ |d t - f t|) then ⨆ t : ℕ, |d t - f t| else 0 := rfl

/-- For $[0, 1]$-valued discrete profiles, $\{|d(t) - f(t)| : t \in \mathbb{N}\}$ is bounded
above. -/
theorem bddAbove_range_nat_abs_sub_of_mem_Icc {d f : ℕ → ℝ}
    (hd : ∀ t, d t ∈ Set.Icc (0 : ℝ) 1) (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1) :
    BddAbove (Set.range fun t : ℕ ↦ |d t - f t|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact abs_sub_le_iff.mpr ⟨by linarith [(hd t).2, (hf t).1], by linarith [(hf t).2, (hd t).1]⟩

/-- On $[0, 1]$-valued discrete profiles, `natProfileSupDist d f` equals
$\sup_{t \in \mathbb{N}} |d(t) - f(t)|$. -/
theorem natProfileSupDist_eq_iSup_of_mem_Icc {d f : ℕ → ℝ}
    (hd : ∀ t, d t ∈ Set.Icc (0 : ℝ) 1) (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1) :
    natProfileSupDist d f = ⨆ t : ℕ, |d t - f t| := by
  classical
  rw [natProfileSupDist_def, ite_eq_left (bddAbove_range_nat_abs_sub_of_mem_Icc hd hf)]

/-- `natProfileSupDist` is nonnegative everywhere. -/
theorem natProfileSupDist_nonneg (d f : ℕ → ℝ) : 0 ≤ natProfileSupDist d f := by
  classical
  rw [natProfileSupDist_def]
  split_ifs with hb
  · exact (abs_nonneg (d 0 - f 0)).trans (le_ciSup hb 0)
  · exact le_rfl

/-- Pointwise bound $|d(t) - f(t)| \le \sup_{s \in \mathbb{N}} |d(s) - f(s)|$ for $[0, 1]$-valued
discrete profiles. -/
theorem abs_sub_le_natProfileSupDist_of_mem_Icc {d f : ℕ → ℝ}
    (hd : ∀ t, d t ∈ Set.Icc (0 : ℝ) 1) (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    |d t - f t| ≤ natProfileSupDist d f := by
  rw [natProfileSupDist_eq_iSup_of_mem_Icc hd hf]
  exact le_ciSup (bddAbove_range_nat_abs_sub_of_mem_Icc hd hf) t

/-- Characterization $\sup_{t \in \mathbb{N}} |d(t) - f(t)| \le \varepsilon \iff
\forall t, |d(t) - f(t)| \le \varepsilon$ for $[0, 1]$-valued discrete profiles. -/
theorem natProfileSupDist_le_iff_of_mem_Icc {d f : ℕ → ℝ}
    (hd : ∀ t, d t ∈ Set.Icc (0 : ℝ) 1) (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} :
    natProfileSupDist d f ≤ ε ↔ ∀ t : ℕ, |d t - f t| ≤ ε := by
  rw [natProfileSupDist_eq_iSup_of_mem_Icc hd hf]
  exact ⟨fun h t ↦ (le_ciSup (bddAbove_range_nat_abs_sub_of_mem_Icc hd hf) t).trans h,
    fun h ↦ ciSup_le h⟩

@[simp, grind =]
theorem natProfileSupDist_self (f : ℕ → ℝ) : natProfileSupDist f f = 0 := by
  classical
  have hb : BddAbove (Set.range fun t : ℕ ↦ |f t - f t|) := ⟨0, by rintro _ ⟨t, rfl⟩; simp⟩
  rw [natProfileSupDist_def, ite_eq_left hb]; simp

private lemma maxTvDist_mem_Icc {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    {π : S → ℝ} (hP : IsStochasticMatrix P) (hπ : IsProbDist π) (t : ℕ) :
    P.maxTvDist π t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨P.maxTvDist_nonneg π t, Matrix.maxTvDist_le_of_forall zero_le_one
    fun _ hν ↦ tvDistVec_le_one ((hP.pow t).vecMul_isProbDist hν) hπ⟩

/-- **Bounded-window discrete realization**: for every $f \in \mathcal{B}$, there exists a sequence
of finite primitive row-stochastic Markov chains $(S_n, P_n, \pi_n)$ whose worst-case
total-variation profiles converge uniformly on $\mathbb{N}$ to $f$. -/
theorem exists_markovChain_seq_natProfileSupDist_tendsto {f : ℕ → ℝ}
    (hf : IsBoundedWindowProfile f) :
    ∃ (S : ℕ → Type) (_ : ∀ n, Fintype (S n)) (_ : ∀ n, DecidableEq (S n))
      (_ : ∀ n, Nonempty (S n)) (P : ∀ n, Matrix (S n) (S n) ℝ) (π : ∀ n, S n → ℝ),
      (∀ n, IsStochasticMatrix (P n)) ∧ (∀ n, (P n).IsPrimitive) ∧
        (∀ n, IsProbDist (π n)) ∧ (∀ n, IsStationaryMeasure (P n) (π n)) ∧
        Tendsto (fun n ↦ natProfileSupDist ((P n).maxTvDist (π n)) f) atTop (𝓝 0) := by
  obtain ⟨k, ℓ, ρ, hW, -, hfeq⟩ := exists_isWeakFITParams_fitTargetProfile_eq hf
  let εSeq : ℕ → ℝ := fun n ↦ 1 / ((8 * (ℓ 0 : ℝ) + 9) * ((n : ℝ) + 1))
  have hε8 (n : ℕ) : εSeq n ∈ Set.Ioo (0 : ℝ) (1 / (8 * (ℓ 0 : ℝ) + 8)) := by
    refine ⟨by positivity, one_div_lt_one_div_of_lt (by positivity) ?_⟩
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hℓ : (0 : ℝ) ≤ (ℓ 0 : ℝ) := Nat.cast_nonneg (ℓ 0)
    nlinarith
  have hε2 (n : ℕ) : εSeq n ∈ Set.Ioo (0 : ℝ) (1 / 2) := eps_mem_half_of_mem_eight (hε8 n)
  refine ⟨fun _ ↦ FITState k ℓ, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun n ↦ fitMatrix k ℓ ρ (εSeq n), fun n ↦ fitStationary k ℓ ρ (εSeq n),
    fun n ↦ isStochasticMatrix_fitMatrix hW (hε2 n),
    fun n ↦ isPrimitive_fitMatrix hW (hε2 n),
    fun n ↦ isProbDist_fitStationary k ℓ ρ (εSeq n),
    fun n ↦ isStationaryMeasure_fitStationary hW (hε2 n), ?_⟩
  have hbd (n : ℕ) :
      natProfileSupDist ((fitMatrix k ℓ ρ (εSeq n)).maxTvDist (fitStationary k ℓ ρ (εSeq n))) f ≤
        (16 * (ℓ 0 : ℝ) + 8) * εSeq n := by
    rw [natProfileSupDist_le_iff_of_mem_Icc
      (maxTvDist_mem_Icc (isStochasticMatrix_fitMatrix hW (hε2 n))
        (isProbDist_fitStationary k ℓ ρ (εSeq n))) hf.1.2.1]
    intro t
    rw [← fitMaxTvDist_eq_maxTvDist, hfeq t]
    exact abs_fitMaxTvDist_sub_fitTargetProfile_le_linear hW (hε8 n) t
  have htop : Tendsto (fun n : ℕ ↦ (8 * (ℓ 0 : ℝ) + 9) * ((n : ℝ) + 1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hlim0 : Tendsto (fun n : ℕ ↦ (16 * (ℓ 0 : ℝ) + 8) * εSeq n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.div_atTop htop : Tendsto εSeq atTop (𝓝 0)).const_mul
        (16 * (ℓ 0 : ℝ) + 8)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
    (fun n ↦ natProfileSupDist_nonneg _ _) hbd

/-- Intended-domain witness: `canonicalBoundedWindowProfile` is uniformly realized on $\mathbb{N}$
by a sequence of finite primitive Markov chains. -/
theorem exists_markovChain_seq_canonicalBoundedWindowProfile :
    ∃ (S : ℕ → Type) (_ : ∀ n, Fintype (S n)) (_ : ∀ n, DecidableEq (S n))
      (_ : ∀ n, Nonempty (S n)) (P : ∀ n, Matrix (S n) (S n) ℝ) (π : ∀ n, S n → ℝ),
      (∀ n, IsStochasticMatrix (P n)) ∧ (∀ n, (P n).IsPrimitive) ∧
        (∀ n, IsProbDist (π n)) ∧ (∀ n, IsStationaryMeasure (P n) (π n)) ∧
        Tendsto (fun n ↦ natProfileSupDist ((P n).maxTvDist (π n)) canonicalBoundedWindowProfile)
          atTop (𝓝 0) :=
  exists_markovChain_seq_natProfileSupDist_tendsto
    isBoundedWindowProfile_canonicalBoundedWindowProfile

/-- Boundary witness: `boundedWindowBoundaryCounterexample` ($W(f) = L(f) = 1$) is also uniformly
realized on $\mathbb{N}$ by finite primitive Markov chains via weak FIT parameters. -/
theorem exists_markovChain_seq_boundedWindowBoundaryCounterexample :
    ∃ (S : ℕ → Type) (_ : ∀ n, Fintype (S n)) (_ : ∀ n, DecidableEq (S n))
      (_ : ∀ n, Nonempty (S n)) (P : ∀ n, Matrix (S n) (S n) ℝ) (π : ∀ n, S n → ℝ),
      (∀ n, IsStochasticMatrix (P n)) ∧ (∀ n, (P n).IsPrimitive) ∧
        (∀ n, IsProbDist (π n)) ∧ (∀ n, IsStationaryMeasure (P n) (π n)) ∧
        Tendsto (fun n ↦
          natProfileSupDist ((P n).maxTvDist (π n)) boundedWindowBoundaryCounterexample)
          atTop (𝓝 0) :=
  exists_markovChain_seq_natProfileSupDist_tendsto
    isBoundedWindowProfile_boundedWindowBoundaryCounterexample

end BoundedWindowRealization

/-! ### 5. Submultiplicativity of `maxTvDist` and necessity of $W(f) \le L(f)$ -/

section Submultiplicativity

open Matrix

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}

/-- Submultiplicativity of worst-case total-variation distance: for any finite row-stochastic
matrix $P$ with stationary probability distribution $\pi$,
$\mathrm{d}(s + t) \le 2\,\mathrm{d}(s)\,\mathrm{d}(t)$. -/
theorem maxTvDist_add_le_two_mul (hP : IsStochasticMatrix P) (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure P π) (s t : ℕ) :
    P.maxTvDist π (s + t) ≤ 2 * P.maxTvDist π s * P.maxTvDist π t := by
  refine P.maxTvDist_le_of_forall
    (mul_nonneg (mul_nonneg (by norm_num) (P.maxTvDist_nonneg π s)) (P.maxTvDist_nonneg π t))
    fun ν hν ↦ ?_
  set μ := ν ᵥ* P ^ s
  have hμ_prob : IsProbDist μ := (hP.pow s).vecMul_isProbDist hν
  set c := tvDistVec μ π
  have hc_le : c ≤ P.maxTvDist π s := P.tvDistVec_vecMul_pow_le_maxTvDist π s hν
  have hvec_st : ν ᵥ* P ^ (s + t) = μ ᵥ* P ^ t := by rw [pow_add, ← Matrix.vecMul_vecMul]
  have hπ_t : π ᵥ* P ^ t = π := hπ_stat.pow t
  by_cases hc0 : c = 0
  · have hμπ : μ = π := tvDistVec_eq_zero_iff.mp hc0
    rw [hvec_st, hμπ, hπ_t, tvDistVec_self]
    exact mul_nonneg (mul_nonneg (by norm_num) (P.maxTvDist_nonneg π s)) (P.maxTvDist_nonneg π t)
  · have hc_pos : 0 < c := lt_of_le_of_ne (tvDistVec_nonneg μ π) (Ne.symm hc0)
    let δ : S → ℝ := fun x ↦ μ x - π x
    let δp : S → ℝ := fun x ↦ max (δ x) 0
    let δn : S → ℝ := fun x ↦ max (-δ x) 0
    have hsub (x : S) : δp x - δn x = δ x := by
      rcases le_total 0 (δ x) with h | h
      · simp [δp, δn, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      · simp [δp, δn, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    have hadd (x : S) : δp x + δn x = |δ x| := by
      rcases le_total 0 (δ x) with h | h
      · simp [δp, δn, max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
      · simp [δp, δn, max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
    have hsum_zero : ∑ x : S, (δp x - δn x) = 0 := by
      simp_rw [hsub, δ, Finset.sum_sub_distrib, hμ_prob.sum_eq_one, hπ_prob.sum_eq_one, sub_self]
    have hsum_abs : ∑ x : S, (δp x + δn x) = 2 * c := by
      simp_rw [hadd, δ]; dsimp only [c]; rw [tvDistVec_apply]; ring
    rw [Finset.sum_sub_distrib] at hsum_zero
    rw [Finset.sum_add_distrib] at hsum_abs
    have hsum_p : ∑ x : S, δp x = c := by linarith
    have hsum_n : ∑ x : S, δn x = c := by linarith
    let μp : S → ℝ := fun x ↦ c⁻¹ * δp x
    let μn : S → ℝ := fun x ↦ c⁻¹ * δn x
    have hμp : IsProbDist μp := ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le) (le_max_right _ _),
      by simp only [μp, ← Finset.mul_sum, hsum_p, inv_mul_cancel₀ hc_pos.ne']⟩
    have hμn : IsProbDist μn := ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le) (le_max_right _ _),
      by simp only [μn, ← Finset.mul_sum, hsum_n, inv_mul_cancel₀ hc_pos.ne']⟩
    have hcoord (y : S) :
        (μ ᵥ* P ^ t) y - π y =
          c * (((μp ᵥ* P ^ t) y - π y) - ((μn ᵥ* P ^ t) y - π y)) := by
      have hπy := congrFun hπ_t.symm y
      have hdecomp (x : S) : μ x - π x = c * (μp x - μn x) := by
        dsimp only [μp, μn]
        rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul, hsub]
      calc (μ ᵥ* P ^ t) y - π y
          = (μ ᵥ* P ^ t) y - (π ᵥ* P ^ t) y := by rw [← hπy]
        _ = ∑ x : S, (μ x - π x) * (P ^ t) x y := by
            simp only [Matrix.vecMul, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
        _ = c * (∑ x : S, μp x * (P ^ t) x y - ∑ x : S, μn x * (P ^ t) x y) := by
            simp_rw [hdecomp, mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
        _ = c * (((μp ᵥ* P ^ t) y - π y) - ((μn ᵥ* P ^ t) y - π y)) := by
            simp only [Matrix.vecMul, dotProduct]; ring
    have htv_le : tvDistVec (μ ᵥ* P ^ t) π ≤
        c * (tvDistVec (μp ᵥ* P ^ t) π + tvDistVec (μn ᵥ* P ^ t) π) := by
      simp only [tvDistVec_apply]
      have hsum_y : ∑ y : S, |(μ ᵥ* P ^ t) y - π y| ≤
          c * (∑ y : S, |(μp ᵥ* P ^ t) y - π y| + ∑ y : S, |(μn ᵥ* P ^ t) y - π y|) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [hcoord y, abs_mul, abs_of_pos hc_pos]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) hc_pos.le
      linarith
    rw [hvec_st]
    calc tvDistVec (μ ᵥ* P ^ t) π
        ≤ c * (tvDistVec (μp ᵥ* P ^ t) π + tvDistVec (μn ᵥ* P ^ t) π) := htv_le
      _ ≤ P.maxTvDist π s * (P.maxTvDist π t + P.maxTvDist π t) :=
          mul_le_mul hc_le
            (add_le_add (P.tvDistVec_vecMul_pow_le_maxTvDist π t hμp)
              (P.tvDistVec_vecMul_pow_le_maxTvDist π t hμn))
            (add_nonneg (tvDistVec_nonneg _ _) (tvDistVec_nonneg _ _))
            (P.maxTvDist_nonneg π s)
      _ = 2 * P.maxTvDist π s * P.maxTvDist π t := by ring

/-- Doubling specialization $\mathrm{d}(2t) \le 2\,\mathrm{d}(t)^2$ of worst-case total-variation
submultiplicativity. -/
theorem maxTvDist_two_mul_le_two_mul_sq (hP : IsStochasticMatrix P) (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure P π) (t : ℕ) :
    P.maxTvDist π (2 * t) ≤ 2 * P.maxTvDist π t ^ 2 := by
  rw [two_mul]
  exact (maxTvDist_add_le_two_mul hP hπ_prob hπ_stat t t).trans_eq (by ring)

private lemma maxTvDist_mul_le_half_mul_pow (hP : IsStochasticMatrix P) (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure P π) (t : ℕ) :
    ∀ {q : ℕ}, 1 ≤ q → P.maxTvDist π (q * t) ≤ (1 / 2 : ℝ) * (2 * P.maxTvDist π t) ^ q
  | 1, _ => by simp
  | q + 2, _ => by
      have ih := maxTvDist_mul_le_half_mul_pow hP hπ_prob hπ_stat t (Nat.succ_pos q)
      calc P.maxTvDist π ((q + 2) * t)
          = P.maxTvDist π ((q + 1) * t + t) := by congr 1; ring
        _ ≤ 2 * P.maxTvDist π ((q + 1) * t) * P.maxTvDist π t :=
            maxTvDist_add_le_two_mul hP hπ_prob hπ_stat ((q + 1) * t) t
        _ ≤ 2 * ((1 / 2 : ℝ) * (2 * P.maxTvDist π t) ^ (q + 1)) * P.maxTvDist π t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih (by norm_num))
              (P.maxTvDist_nonneg π t)
        _ = (1 / 2 : ℝ) * (2 * P.maxTvDist π t) ^ (q + 2) := by ring

/-- Exponential decay of `maxTvDist` past $2t$ once $\mathrm{d}(t) < 1/2$ at some $t \ge 1$:
there exists $c > 0$ such that $\mathrm{d}(s) \le e^{-c s / t}$ for all $s \ge 2t$. -/
theorem exists_pos_maxTvDist_le_exp_of_lt_half (hP : IsStochasticMatrix P)
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) {t : ℕ} (ht : 1 ≤ t)
    (hd : P.maxTvDist π t < 1 / 2) :
    ∃ c > 0, ∀ s ≥ 2 * t, P.maxTvDist π s ≤ Real.exp (-c * (s : ℝ) / (t : ℝ)) := by
  set r : ℝ := max (2 * P.maxTvDist π t) (1 / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr_lt1 : r < 1 := max_lt (by linarith) (by norm_num)
  set c : ℝ := -Real.log r / 2
  have hc_pos : 0 < c := div_pos (neg_pos.mpr (Real.log_neg hr_pos hr_lt1)) (by norm_num)
  refine ⟨c, hc_pos, fun s hs ↦ ?_⟩
  let q : ℕ := s / t
  have ht_pos : 0 < t := ht
  have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le ht_pos).mpr hs
  have hqt_le : q * t ≤ s := Nat.div_mul_le_self s t
  have hs_lt : s < (q + 1) * t := by
    have hdiv : t * q + s % t = s := Nat.div_add_mod s t
    have hmod : s % t < t := Nat.mod_lt s ht_pos
    have hcomm : (q + 1) * t = t * q + t := by ring
    omega
  have htR_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hs_le_2qt : (s : ℝ) ≤ 2 * (q : ℝ) * (t : ℝ) := by
    have h1 : (s : ℝ) ≤ ((q + 1) * t : ℕ) := Nat.cast_le.mpr hs_lt.le
    push_cast at h1
    have hq2R : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq2
    nlinarith
  have hexp_le : (q : ℝ) * Real.log r ≤ -c * (s : ℝ) / (t : ℝ) := by
    have hlog : Real.log r = -(2 * c) := by dsimp [c]; ring
    rw [hlog, le_div_iff₀ htR_pos]
    nlinarith
  calc P.maxTvDist π s
      ≤ P.maxTvDist π (q * t) := (P.maxTvDist_antitone hP hπ_stat) hqt_le
    _ ≤ (1 / 2 : ℝ) * (2 * P.maxTvDist π t) ^ q :=
        maxTvDist_mul_le_half_mul_pow hP hπ_prob hπ_stat t (by omega)
    _ ≤ 1 * r ^ q := mul_le_mul (by norm_num)
        (pow_le_pow_left₀ (mul_nonneg (by norm_num) (P.maxTvDist_nonneg π t)) (le_max_left _ _) q)
        (pow_nonneg (mul_nonneg (by norm_num) (P.maxTvDist_nonneg π t)) q) zero_le_one
    _ = Real.exp ((q : ℝ) * Real.log r) := by
        rw [one_mul]
        conv_lhs => rw [← Real.exp_log hr_pos]
        rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (-c * (s : ℝ) / (t : ℝ)) := Real.exp_le_exp.mpr hexp_le

end Submultiplicativity

section LowPlateauObstruction

/-- Candidate profile $1, 1/4, 1/4, 0, 0, \dots$ in $\mathcal{A} \setminus \mathcal{B}$, with
$L(f) = 0$, $M(f) = 2$, and $W(f) = 2 > L(f)$, exhibiting a low plateau incompatible with
submultiplicativity. -/
noncomputable def longLowPlateauCounterexample : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 4
  | 2 => 1 / 4
  | _ + 3 => 0

lemma longLowPlateauCounterexample_def :
    longLowPlateauCounterexample = fun | 0 => 1 | 1 => 1 / 4 | 2 => 1 / 4 | _ + 3 => 0 := rfl

@[simp, grind =] lemma longLowPlateauCounterexample_zero :
    longLowPlateauCounterexample 0 = 1 := rfl
@[simp, grind =] lemma longLowPlateauCounterexample_one :
    longLowPlateauCounterexample 1 = 1 / 4 := rfl
@[simp, grind =] lemma longLowPlateauCounterexample_two :
    longLowPlateauCounterexample 2 = 1 / 4 := rfl
@[simp, grind =] lemma longLowPlateauCounterexample_add_three (n : ℕ) :
    longLowPlateauCounterexample (n + 3) = 0 := rfl

/-- `longLowPlateauCounterexample` belongs to $\mathcal{A}$ (`IsBoundedWindowCandidate`). -/
theorem isBoundedWindowCandidate_longLowPlateauCounterexample :
    IsBoundedWindowCandidate longLowPlateauCounterexample := by
  rw [isBoundedWindowCandidate_iff_exists]
  refine ⟨antitone_nat_of_succ_le fun n ↦ ?_, fun t ↦ ?_, rfl, ⟨1, by norm_num⟩, ⟨3, rfl⟩⟩
  · rcases n with _ | _ | _ | n <;> dsimp only [longLowPlateauCounterexample] <;> norm_num
  · rcases t with _ | _ | _ | t <;> dsimp only [longLowPlateauCounterexample] <;> norm_num

@[simp, grind =] lemma plateauEnd_longLowPlateauCounterexample :
    plateauEnd longLowPlateauCounterexample = 0 := by
  rw [plateauEnd_eq_iff isBoundedWindowCandidate_longLowPlateauCounterexample]; norm_num

@[simp, grind =] lemma supportEnd_longLowPlateauCounterexample :
    supportEnd longLowPlateauCounterexample = 2 := by
  rw [supportEnd_eq_iff isBoundedWindowCandidate_longLowPlateauCounterexample]
  exact ⟨by norm_num, rfl⟩

@[simp, grind =] lemma windowLength_longLowPlateauCounterexample :
    windowLength longLowPlateauCounterexample = 2 := by
  rw [windowLength_def, supportEnd_longLowPlateauCounterexample,
    plateauEnd_longLowPlateauCounterexample]

/-- `longLowPlateauCounterexample` violates $W(f) \le L(f)$ and hence lies outside $\mathcal{B}$. -/
theorem not_isBoundedWindowProfile_longLowPlateauCounterexample :
    ¬ IsBoundedWindowProfile longLowPlateauCounterexample := by
  simp [isBoundedWindowProfile_iff]

/-- Necessity of $W(f) \le L(f)$: no sequence of finite row-stochastic matrices with stationary
probability distributions can realize `longLowPlateauCounterexample` uniformly in
`natProfileSupDist`. -/
theorem not_exists_markovChain_seq_longLowPlateauCounterexample :
    ¬ ∃ (S : ℕ → Type) (_ : ∀ n, Fintype (S n)) (_ : ∀ n, DecidableEq (S n))
        (_ : ∀ n, Nonempty (S n)) (P : ∀ n, Matrix (S n) (S n) ℝ) (π : ∀ n, S n → ℝ),
        (∀ n, IsStochasticMatrix (P n)) ∧ (∀ n, IsProbDist (π n)) ∧
          (∀ n, IsStationaryMeasure (P n) (π n)) ∧
          Tendsto (fun n ↦ natProfileSupDist ((P n).maxTvDist (π n)) longLowPlateauCounterexample)
            atTop (𝓝 0) := by
  rintro ⟨S, _, _, _, P, π, hP, hπ_prob, hπ_stat, hlim⟩
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32))).exists
  have hd_mem := maxTvDist_mem_Icc (hP n) (hπ_prob n)
  have hf_mem := isBoundedWindowCandidate_longLowPlateauCounterexample.2.1
  have h1 := (abs_sub_le_natProfileSupDist_of_mem_Icc hd_mem hf_mem 1).trans_lt hn
  have h2 := (abs_sub_le_natProfileSupDist_of_mem_Icc hd_mem hf_mem 2).trans_lt hn
  simp only [longLowPlateauCounterexample_one, longLowPlateauCounterexample_two] at h1 h2
  have hd1 : (P n).maxTvDist (π n) 1 < 9 / 32 := by linarith [(abs_lt.mp h1).2]
  have hd2 : 7 / 32 < (P n).maxTvDist (π n) 2 := by linarith [(abs_lt.mp h2).1]
  have hsub := maxTvDist_two_mul_le_two_mul_sq (hP n) (hπ_prob n) (hπ_stat n) 1
  simp only [mul_one] at hsub
  have hd1_nn := (P n).maxTvDist_nonneg (π n) 1
  nlinarith

end LowPlateauObstruction

end Papers.arxiv_2509_23069
