module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryokichi Tanaka, "Cutoff for congestion
   dynamics and related generalized exclusion processes", arXiv:2502.06071,
   https://arxiv.org/abs/2502.06071v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06071.LoadDrift

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section 3 Cutoff Lower Bound for Congestion Dynamics (`Thm:lower`)

This module formalizes Theorem `Thm:lower` from Section 3 of Ryokichi Tanaka's paper
(`arXiv:2502.06071`), establishing the cutoff lower bound for the Glauber congestion dynamics
at $t_n = \lceil \frac{1}{2} n \log n \rceil$ with window $n$ for all $Q \ge 2$ and
$0 < \rho < 1$, under standard Lean axioms.

## Main declarations

* `exists_balanced_config`: constructs a balanced initial configuration $\sigma_0 \in \mathcal{S}_n$
  satisfying $|\xi_u(\sigma_0)/n - 1/Q| \le 1/n$ for all $u \in S$.
* `sum_loadMatrixCount_var_le`, `sum_normLoadMatrix_var_le`: uniform-in-time summed row-variance
  bounds for the load matrix $\xi^{\sigma_0}(t)$ and normalized load matrix
  $\bar\xi^{\sigma_0}(t)$.
* `normLoadMatrix_stationary_mean_eq`, `normLoadMatrix_stationary_var_le`: exact stationary mean
  $1/Q$ (via resource-permutation symmetry of `gibbsDist`) and $O(1/n)$ stationary variance bound
  for $\bar\xi^{\sigma_0}_{u,v}$.
* `normLoadMatrix_diag_mean_approx`: uniform $O(1/n)$ approximation for the diagonal mean
  $\mathbb{E}_{\sigma_0}[\bar\xi^{\sigma_0}_{u,u}(t)]$.
* `glauberMaxTvDist_lower_window_bound`, `tendsto_liminf_glauberMaxTvDist_lower`: Theorem
  `Thm:lower`, proving $D_{\mathrm{TV}}(t_n - \lfloor \alpha n \rfloor) \ge 1 - C e^{-2\alpha}$
  for all sufficiently large $\kappa$ and
  $\lim_{\alpha \to \infty} \liminf_{\kappa \to \infty} D_{\mathrm{TV}}(t_n - \lfloor \alpha n
  \rfloor) = 1$.

## Source correspondence

`20250207congestion.tex` (`arXiv:2502.06071`):
* One-step load-matrix drift identity: lines 1177–1204.
* Theorem `\label{Thm:lower}` and its proof: lines 1912–2021.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Finset TauCeti.Probability

namespace Papers.arxiv_2502_06071

/-! ### 0. Internal Bridge Helpers for `glauberChainLaw` -/

private lemma integrable_eval_glauberChainLaw {Q n κ : ℕ} (ν : Measure (ConfigSpace Q n κ))
    [IsFiniteMeasure ν] (t : ℕ) (f : ConfigSpace Q n κ → ℝ) :
    Integrable (fun ω : ℕ → ConfigSpace Q n κ ↦ f (ω t)) (glauberChainLaw Q n κ ν) := by
  rw [glauberChainLaw_def]; exact integrable_eval_markovChainLaw (glauberKernel Q n κ) ν t f

private lemma condExp_eval_succ_glauberChainLaw {Q n κ : ℕ} (ν : Measure (ConfigSpace Q n κ))
    [IsFiniteMeasure ν] (t : ℕ) (f : ConfigSpace Q n κ → ℝ) :
    (glauberChainLaw Q n κ ν)[fun ω ↦ f (ω (t + 1)) | Filtration.piLE t]
      =ᵐ[glauberChainLaw Q n κ ν]
        fun ω ↦ ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ (ω t) σ' * f σ' := by
  rw [glauberChainLaw_def]
  exact condExp_eval_succ_markovChainLaw (isStochasticMatrix_glauberMatrix Q n κ)
    (glauberKernel_apply_singleton Q n κ) ν t f

private lemma integral_glauber_eval_dirac {Q n κ : ℕ} (σ₀ : ConfigSpace Q n κ) (t : ℕ)
    (f : ConfigSpace Q n κ → ℝ) :
    ∫ ω, f (ω t) ∂(glauberChainLaw Q n κ (Measure.dirac σ₀)) =
      ∑ σ : ConfigSpace Q n κ, (glauberMatrix Q n κ ^ t) σ₀ σ * f σ := by
  rw [glauberChainLaw_def]
  exact integral_eval_markovChainLaw_dirac (isStochasticMatrix_glauberMatrix Q n κ)
    (glauberKernel_apply_singleton Q n κ) σ₀ t f

private lemma integral_glauber_eval_zero_dirac {Q n κ : ℕ} (σ₀ : ConfigSpace Q n κ)
    (f : ConfigSpace Q n κ → ℝ) :
    ∫ ω, f (ω 0) ∂(glauberChainLaw Q n κ (Measure.dirac σ₀)) = f σ₀ := by
  rw [integral_glauber_eval_dirac, pow_zero, Finset.sum_eq_single σ₀]
  · simp
  · intro σ _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ σ₀) h

private lemma integral_glauber_eval_stationary {Q n κ : ℕ} (t : ℕ) (f : ConfigSpace Q n κ → ℝ) :
    ∫ ω, f (ω t) ∂(glauberChainLaw Q n κ
        (toFiniteMeasure (gibbsDist (Q := Q) (n := n) (κ := κ)))) =
      ∑ σ : ConfigSpace Q n κ, gibbsDist σ * f σ := by
  rw [glauberChainLaw_def, integral_eval_markovChainLaw (isStochasticMatrix_glauberMatrix Q n κ)
    (glauberKernel_apply_singleton Q n κ) (fun σ ↦ (gibbsDist_pos σ).le) t f,
    (isStationaryMeasure_glauberMatrix_gibbsDist Q n κ).pow t]

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma loadCount_le_players {Q n : ℕ} (σ : Fin n → Fin Q) (v : Fin Q) :
    loadCount σ v ≤ n := by
  simpa [sum_loadCount σ] using
    Finset.single_le_sum (f := fun w : Fin Q ↦ loadCount σ w) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ v)

/-! ### 1. Balanced Initial Configuration -/

private lemma loadCount_mod_eq {Q n : ℕ} (hQ : 0 < Q) (u : Fin Q) :
    loadCount (fun i : Fin n ↦ (⟨i.1 % Q, Nat.mod_lt _ hQ⟩ : Fin Q)) u =
      n / Q + if u.1 < n % Q then 1 else 0 := by
  classical
  rw [loadCount_apply]
  let m : ℕ := n / Q + if u.1 < n % Q then 1 else 0
  have hdiv : Q * (n / Q) + n % Q = n := Nat.div_add_mod n Q
  have hcard : (Finset.univ.filter fun i : Fin n ↦
      (⟨i.1 % Q, Nat.mod_lt _ hQ⟩ : Fin Q) = u).card = (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.1 / Q, ?_⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun k _ ↦ ?_)
    · have hmod : i.1 % Q = u.1 := congrArg Fin.val (Finset.mem_filter.mp hi).2
      have hlt : Q * (i.1 / Q) + u.1 < Q * (n / Q) + n % Q := by
        rw [← hmod, Nat.div_add_mod, hdiv]; exact i.2
      dsimp only [m]; split_ifs with hu
      · exact (Nat.mul_lt_mul_left hQ).mp (by have := Nat.mod_lt n hQ; nlinarith)
      · rw [add_zero]; exact (Nat.mul_lt_mul_left hQ).mp (by omega)
    · have hm1 : i₁.1 % Q = u.1 := congrArg Fin.val (Finset.mem_filter.mp hi₁).2
      have hm2 : i₂.1 % Q = u.1 := congrArg Fin.val (Finset.mem_filter.mp hi₂).2
      have hd : i₁.1 / Q = i₂.1 / Q := congrArg Fin.val heq
      exact Fin.ext (by rw [← Nat.div_add_mod i₁.1 Q, ← Nat.div_add_mod i₂.1 Q, hd, hm1, hm2])
    · have hlt : Q * k.1 + u.1 < n := by
        have hk : k.1 < m := k.2
        dsimp only [m] at hk; split_ifs at hk with hu
        · have : Q * k.1 ≤ Q * (n / Q) := Nat.mul_le_mul_left Q (Nat.le_of_lt_succ hk); omega
        · have hmul : Q * (k.1 + 1) ≤ Q * (n / Q) := Nat.mul_le_mul_left Q hk
          have : Q * k.1 + u.1 < Q * (k.1 + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          omega
      refine ⟨⟨Q * k.1 + u.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩,
        Fin.ext ?_⟩
      · simpa [Nat.mul_add_mod] using Nat.mod_eq_of_lt u.2
      · change (Q * k.1 + u.1) / Q = k.1
        rw [Nat.mul_add_div hQ, Nat.div_eq_of_lt u.2, add_zero]
  simpa [m] using hcard

/-- For $0 < Q$, $0 < n$, and $n \le \kappa Q$, there exists a balanced configuration
$\sigma_0 \in \mathcal{S}_n$ satisfying $|\xi_u(\sigma_0)/n - 1/Q| \le 1/n$ for all $u \in S$
(Section 3, proof of Theorem `\label{Thm:lower}`). -/
theorem exists_balanced_config {Q n κ : ℕ} (hQ : 0 < Q) (hn : 0 < n) (hle : n ≤ κ * Q) :
    ∃ σ₀ : ConfigSpace Q n κ,
      ∀ u : Fin Q, |(loadCount σ₀.1 u : ℝ) / (n : ℝ) - 1 / (Q : ℝ)| ≤ 1 / (n : ℝ) := by
  let f : Fin n → Fin Q := fun i ↦ ⟨i.1 % Q, Nat.mod_lt _ hQ⟩
  have hcap : ∀ u : Fin Q, loadCount f u ≤ κ := fun u ↦ by
    rw [loadCount_mod_eq hQ u]
    have hdiv : Q * (n / Q) + n % Q = n := Nat.div_add_mod n Q
    have hle' : n ≤ Q * κ := by simpa [Nat.mul_comm] using hle
    split_ifs with hu
    · exact (Nat.mul_lt_mul_left hQ).mp (by omega : Q * (n / Q) < Q * κ)
    · exact Nat.le_of_mul_le_mul_left (by omega : Q * (n / Q) ≤ Q * κ) hQ
  refine ⟨⟨f, hcap⟩, fun u ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hdiff : |(loadCount f u : ℝ) - (n : ℝ) / (Q : ℝ)| ≤ 1 := by
    rw [loadCount_mod_eq hQ u]
    have hdiv : (n : ℝ) = (Q : ℝ) * ((n / Q : ℕ) : ℝ) + ((n % Q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod n Q).symm
    have hfrac : (n : ℝ) / (Q : ℝ) = ((n / Q : ℕ) : ℝ) + ((n % Q : ℕ) : ℝ) / (Q : ℝ) := by
      rw [hdiv, add_div, mul_div_cancel_left₀ _ hQ_pos.ne']
    have hr0 : (0 : ℝ) ≤ ((n % Q : ℕ) : ℝ) / (Q : ℝ) := by positivity
    have hr1 : ((n % Q : ℕ) : ℝ) / (Q : ℝ) ≤ 1 := by
      rw [div_le_one hQ_pos]; exact_mod_cast (Nat.mod_lt n hQ).le
    rw [hfrac, abs_le]; split_ifs <;> push_cast <;> constructor <;> linarith
  rw [show (loadCount f u : ℝ) / (n : ℝ) - 1 / (Q : ℝ) =
      ((loadCount f u : ℝ) - (n : ℝ) / (Q : ℝ)) / (n : ℝ) by field_simp [hn_pos.ne', hQ_pos.ne'],
    abs_div, abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right hdiff hn_pos.le

private lemma balanced_count_sub_le_one {Q n κ : ℕ} (hn : 0 < n) (hQ : 0 < Q)
    {σ₀ : ConfigSpace Q n κ}
    (hbal : ∀ u : Fin Q, |(loadCount σ₀.1 u : ℝ) / (n : ℝ) - 1 / (Q : ℝ)| ≤ 1 / (n : ℝ))
    (u : Fin Q) :
    |(loadCount σ₀.1 u : ℝ) - (n : ℝ) / (Q : ℝ)| ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  rw [show (loadCount σ₀.1 u : ℝ) - (n : ℝ) / (Q : ℝ) =
      (n : ℝ) * ((loadCount σ₀.1 u : ℝ) / (n : ℝ) - 1 / (Q : ℝ)) by
        field_simp [hn_pos.ne', hQ_pos.ne'],
    abs_mul, abs_of_pos hn_pos]
  exact (mul_le_mul_of_nonneg_left (hbal u) hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])

private lemma balanced_count_ge_half {Q n κ : ℕ} (hQ : 0 < Q) (hnQ : 2 * Q ≤ n)
    {σ₀ : ConfigSpace Q n κ}
    (hbal : ∀ u : Fin Q, |(loadCount σ₀.1 u : ℝ) / (n : ℝ) - 1 / (Q : ℝ)| ≤ 1 / (n : ℝ))
    (u : Fin Q) :
    (n : ℝ) / (2 * (Q : ℝ)) ≤ (loadCount σ₀.1 u : ℝ) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hsub := (abs_le.mp (balanced_count_sub_le_one (by omega) hQ hbal u)).1
  have h1 : (1 : ℝ) ≤ (n : ℝ) / (2 * (Q : ℝ)) := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast hnQ
  linarith [show (n : ℝ) / (Q : ℝ) = (n : ℝ) / (2 * (Q : ℝ)) + (n : ℝ) / (2 * (Q : ℝ)) by ring]

/-! ### 2. Private One-Step Load-Matrix Drift and Step-Size Bounds -/

private lemma glauber_loadMatrix_step_abs_le_one {Q n κ : ℕ} {σ₀ σ σ' : ConfigSpace Q n κ}
    (hpos : 0 < glauberMatrix Q n κ σ σ') (u v : Fin Q) :
    |(loadMatrixCount σ₀ σ' u v : ℝ) - (loadMatrixCount σ₀ σ u v : ℝ)| ≤ 1 := by
  by_cases hEq : σ = σ'
  · subst hEq; simp
  · have hex : ∃ i : Fin n, ∀ j : Fin n, j ≠ i → σ.1 j = σ'.1 j := by
      by_contra hnot; linarith [glauberMatrix_apply_of_not_adj hEq hnot]
    obtain ⟨i, hadj⟩ := hex
    have hupd : Function.update σ.1 i (σ'.1 i) = σ'.1 := by
      ext j; by_cases hji : j = i <;> simp [hji, hadj]
    have hw : σ'.1 i = σ.1 i ∨ loadCount σ.1 (σ'.1 i) < κ := by
      by_cases hwi : σ'.1 i = σ.1 i
      · exact Or.inl hwi
      · refine Or.inr ?_
        have h1 := loadCount_update_target σ.1 i hwi
        rw [hupd] at h1; have h2 := σ'.2 (σ'.1 i); omega
    rw [show σ' = updateConfig σ i (σ'.1 i) hw from ConfigSpace.ext hupd.symm,
      loadMatrixCount_updateConfig]
    split_ifs <;> norm_num

private lemma abs_glauber_loadMatrix_one_step_mean_le_one {Q n κ : ℕ}
    (σ₀ σ : ConfigSpace Q n κ) (u v : Fin Q) :
    |∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' *
      ((loadMatrixCount σ₀ σ' u v : ℝ) - (loadMatrixCount σ₀ σ u v : ℝ))| ≤ 1 := by
  have hst := isStochasticMatrix_glauberMatrix Q n κ
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' := Finset.sum_le_sum fun σ' _ ↦ by
        rw [abs_mul, abs_of_nonneg (hst.nonneg σ σ')]
        rcases eq_or_lt_of_le (hst.nonneg σ σ') with h0 | hpos
        · rw [← h0, zero_mul]
        · exact mul_le_of_le_one_right hpos.le (glauber_loadMatrix_step_abs_le_one hpos u v)
    _ = 1 := hst.row_sum σ

private lemma sum_sub_loadCount_eq {Q n κ : ℕ} (σ : ConfigSpace Q n κ) :
    ∑ w : Fin Q, ((κ - loadCount σ.1 w : ℕ) : ℝ) = ((κ * Q - n : ℕ) : ℝ) := by
  rw [Nat.cast_sub (le_mul_of_configSpace σ),
    Finset.sum_congr rfl fun w _ ↦ Nat.cast_sub (σ.2 w), Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum,
    sum_loadCount]
  push_cast; ring

/-- Exact one-step conditional drift of `loadMatrixCount` under the Glauber dynamics. -/
private lemma glauber_loadMatrix_one_step_mean {Q n κ : ℕ} (hn : 0 < n)
    (σ₀ σ : ConfigSpace Q n κ) (u v : Fin Q) :
    ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' *
        ((loadMatrixCount σ₀ σ' u v : ℝ) - (loadMatrixCount σ₀ σ u v : ℝ)) =
      ((loadCount σ₀.1 u : ℝ) / (n : ℝ)) *
        (((κ - loadCount σ.1 v : ℕ) : ℝ) / (1 + ((κ * Q - n : ℕ) : ℝ))) -
      ((loadMatrixCount σ₀ σ u v : ℝ) / (n : ℝ)) *
        (((κ * Q - n : ℕ) : ℝ) / (1 + ((κ * Q - n : ℕ) : ℝ))) := by
  classical
  have hle : n ≤ κ * Q := le_mul_of_configSpace σ
  let D : ℝ := 1 + ((κ * Q - n : ℕ) : ℝ)
  have hden : 1 + (κ * Q : ℝ) - (n : ℝ) = D := by
    dsimp only [D]; rw [Nat.cast_sub hle]; push_cast; ring
  let T : Finset (Fin n × Fin Q) :=
    Finset.univ.filter fun p : Fin n × Fin Q ↦ p.2 ≠ σ.1 p.1 ∧ loadCount σ.1 p.2 < κ
  let S : Finset (ConfigSpace Q n κ) :=
    Finset.univ.filter fun σ' : ConfigSpace Q n κ ↦
      σ' ≠ σ ∧ ∃ i : Fin n, ∀ j : Fin n, j ≠ i → σ.1 j = σ'.1 j
  let term : Fin n × Fin Q → ℝ := fun p ↦
    (((κ - loadCount σ.1 p.2 : ℕ) : ℝ) / ((n : ℝ) * D)) *
      ((if σ₀.1 p.1 = u ∧ p.2 = v then (1 : ℝ) else 0) -
        (if σ₀.1 p.1 = u ∧ σ.1 p.1 = v then (1 : ℝ) else 0))
  have hsub_S : ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' *
      ((loadMatrixCount σ₀ σ' u v : ℝ) - (loadMatrixCount σ₀ σ u v : ℝ)) =
      ∑ σ' ∈ S, glauberMatrix Q n κ σ σ' *
        ((loadMatrixCount σ₀ σ' u v : ℝ) - (loadMatrixCount σ₀ σ u v : ℝ)) := by
    symm; refine Finset.sum_subset (Finset.subset_univ S) fun σ' _ hnot ↦ ?_
    by_cases hEq : σ' = σ
    · subst hEq; simp
    · rw [glauberMatrix_apply_of_not_adj (Ne.symm hEq)
        (fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq, h⟩)), zero_mul]
  have hbij : ∑ σ' ∈ S, glauberMatrix Q n κ σ σ' *
      ((loadMatrixCount σ₀ σ' u v : ℝ) - (loadMatrixCount σ₀ σ u v : ℝ)) =
      ∑ p ∈ T, term p := by
    symm
    refine Finset.sum_bij
      (fun p hp ↦ updateConfig σ p.1 p.2 (Or.inr (Finset.mem_filter.mp hp).2.2))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ _ heq ↦ ?_) (fun σ' hσ' ↦ ?_) (fun p hp ↦ ?_)
    · have hp' := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hsame ↦ ?_, p.1,
        fun j hji ↦ by simp [updateConfig_val, hji]⟩
      have := congrFun (congrArg Subtype.val hsame) p.1
      simp only [updateConfig_val, Function.update_self] at this; exact hp'.1 this
    · have hval := congrArg Subtype.val heq
      have hp1 := (Finset.mem_filter.mp hp₁).2
      have hi : p₁.1 = p₂.1 := by
        by_contra hne
        have h1 := congrFun hval p₁.1
        simp only [updateConfig_val, Function.update_self, Function.update_of_ne hne] at h1
        exact hp1.1 h1
      have hw : p₁.2 = p₂.2 := by
        have h1 := congrFun hval p₁.1
        simp only [updateConfig_val, Function.update_self, hi] at h1; exact h1
      exact Prod.ext hi hw
    · obtain ⟨hne, i, hadj⟩ := (Finset.mem_filter.mp hσ').2
      have hupd : Function.update σ.1 i (σ'.1 i) = σ'.1 := by
        ext j; by_cases hji : j = i <;> simp [hji, hadj]
      have hne_i : σ'.1 i ≠ σ.1 i := fun heq ↦ hne (ConfigSpace.ext (funext fun j ↦ by
        by_cases hji : j = i
        · subst hji; exact heq
        · exact (hadj j hji).symm))
      have hcap : loadCount σ.1 (σ'.1 i) < κ := by
        have h1 := loadCount_update_target σ.1 i hne_i
        rw [hupd] at h1; have h2 := σ'.2 (σ'.1 i); omega
      exact ⟨(i, σ'.1 i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_i, hcap⟩,
        ConfigSpace.ext hupd⟩
    · have hp' := (Finset.mem_filter.mp hp).2
      let σ' := updateConfig σ p.1 p.2 (Or.inr hp'.2)
      have hne : σ ≠ σ' := fun hsame ↦ by
        have := congrFun (congrArg Subtype.val hsame) p.1
        simp only [σ', updateConfig_val, Function.update_self] at this; exact hp'.1 this.symm
      have hmat := glauberMatrix_apply_of_ne hn hne p.1
        (fun j hji ↦ by simp [σ', updateConfig_val, hji])
      rw [show σ'.1 p.1 = p.2 by simp [σ', updateConfig_val], hden] at hmat
      dsimp only [term]; rw [hmat, loadMatrixCount_updateConfig]
  have hfull : ∑ p ∈ T, term p = ∑ p : Fin n × Fin Q, term p := by
    refine Finset.sum_subset (Finset.subset_univ T) fun p _ hnot ↦ ?_
    have hnot' : ¬ (p.2 ≠ σ.1 p.1 ∧ loadCount σ.1 p.2 < κ) :=
      fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    dsimp only [term]
    by_cases hw : p.2 = σ.1 p.1
    · rw [hw, sub_self, mul_zero]
    · simp [Nat.sub_eq_zero_of_le (not_lt.mp fun hlt ↦ hnot' ⟨hw, hlt⟩)]
  rw [hsub_S, hbij, hfull, Fintype.sum_prod_type]
  have hsplit : ∑ i : Fin n, ∑ w : Fin Q, term (i, w) =
      (∑ i : Fin n, ∑ w : Fin Q, (((κ - loadCount σ.1 w : ℕ) : ℝ) / ((n : ℝ) * D)) *
          (if σ₀.1 i = u ∧ w = v then (1 : ℝ) else 0)) -
      (∑ i : Fin n, ∑ w : Fin Q, (((κ - loadCount σ.1 w : ℕ) : ℝ) / ((n : ℝ) * D)) *
          (if σ₀.1 i = u ∧ σ.1 i = v then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun w _ ↦ by dsimp only [term]; ring
  rw [hsplit]
  have hterm1 : (∑ i : Fin n, ∑ w : Fin Q, (((κ - loadCount σ.1 w : ℕ) : ℝ) / ((n : ℝ) * D)) *
        (if σ₀.1 i = u ∧ w = v then (1 : ℝ) else 0)) =
      ((loadCount σ₀.1 u : ℝ) / (n : ℝ)) * (((κ - loadCount σ.1 v : ℕ) : ℝ) / D) := by
    have hinner : ∀ i : Fin n,
        (∑ w : Fin Q, (((κ - loadCount σ.1 w : ℕ) : ℝ) / ((n : ℝ) * D)) *
          (if σ₀.1 i = u ∧ w = v then (1 : ℝ) else 0)) =
        (if σ₀.1 i = u then (1 : ℝ) else 0) * (((κ - loadCount σ.1 v : ℕ) : ℝ) / ((n : ℝ) * D)) :=
      fun i ↦ by
        rw [Finset.sum_eq_single v]
        · by_cases hiu : σ₀.1 i = u <;> simp [hiu]
        · intro w _ hwv; simp [hwv]
        · intro hv; exact absurd (Finset.mem_univ v) hv
    simp_rw [hinner, ← Finset.sum_mul]
    have hcnt : (∑ i : Fin n, if σ₀.1 i = u then (1 : ℝ) else 0) = (loadCount σ₀.1 u : ℝ) := by
      rw [loadCount_apply, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [hcnt, div_mul_div_comm, ← mul_div_assoc]
  have hterm2 : (∑ i : Fin n, ∑ w : Fin Q, (((κ - loadCount σ.1 w : ℕ) : ℝ) / ((n : ℝ) * D)) *
        (if σ₀.1 i = u ∧ σ.1 i = v then (1 : ℝ) else 0)) =
      ((loadMatrixCount σ₀ σ u v : ℝ) / (n : ℝ)) * (((κ * Q - n : ℕ) : ℝ) / D) := by
    have hinner : ∀ i : Fin n,
        (∑ w : Fin Q, (((κ - loadCount σ.1 w : ℕ) : ℝ) / ((n : ℝ) * D)) *
          (if σ₀.1 i = u ∧ σ.1 i = v then (1 : ℝ) else 0)) =
        (((κ * Q - n : ℕ) : ℝ) / ((n : ℝ) * D)) *
          (if σ₀.1 i = u ∧ σ.1 i = v then (1 : ℝ) else 0) := fun i ↦ by
      rw [← Finset.sum_mul, ← Finset.sum_div, sum_sub_loadCount_eq σ]
    simp_rw [hinner, ← Finset.mul_sum]
    have hcnt : (∑ i : Fin n, if σ₀.1 i = u ∧ σ.1 i = v then (1 : ℝ) else 0) =
        (loadMatrixCount σ₀ σ u v : ℝ) := by
      rw [loadMatrixCount_def, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [hcnt, div_mul_div_comm, div_mul_eq_mul_div, mul_comm ((κ * Q - n : ℕ) : ℝ)]
  rw [hterm1, hterm2]

/-! ### 3. Parameter Thresholds and Summed Row-Variance Bounds -/

private lemma lower_param_bounds {Q κ : ℕ} {ρ : ℝ} (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hκ : ⌈(2 * (Q : ℝ) + 2) / (ρ * (1 - ρ))⌉₊ + 2 ≤ κ) :
    let N : ℕ := κ * Q
    let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
    let D : ℝ := 1 + ((N - n : ℕ) : ℝ)
    let r : ℝ := ((N - n : ℕ) : ℝ) / ((n : ℝ) * D)
    0 < n ∧ 2 * Q ≤ n ∧ n < N ∧ (Q : ℝ) ≤ D ∧ (1 - ρ) * (N : ℝ) < D ∧
    (n : ℝ) ≤ ρ * (N : ℝ) ∧ (N : ℝ) ≤ 2 * D * (n : ℝ) ∧
    0 ≤ 1 - r ∧ r < 1 / (n : ℝ) ∧ 1 / (2 * (n : ℝ)) ≤ 1 - (1 - r) ^ 2 ∧
    2 * (n : ℝ) / D ≤ 2 * ρ / (1 - ρ) ∧
    1 / ((N - n : ℕ) : ℝ) ≤ (ρ / (1 - ρ)) / (n : ℝ) := by
  intro N n D r
  have hQ_pos : 0 < Q := by omega
  have hQ2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hκ_ge : (2 * (Q : ℝ) + 2) / (ρ * (1 - ρ)) ≤ (κ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 2) hκ)
  have hN_ge : (4 * (Q : ℝ) + 4) / (ρ * (1 - ρ)) ≤ (N : ℝ) := by
    rw [show (N : ℝ) = (κ : ℝ) * (Q : ℝ) by dsimp only [N]; push_cast; ring]
    calc (4 * (Q : ℝ) + 4) / (ρ * (1 - ρ))
        = ((2 * (Q : ℝ) + 2) / (ρ * (1 - ρ))) * 2 := by ring
      _ ≤ (κ : ℝ) * (Q : ℝ) := mul_le_mul hκ_ge hQ2 (by positivity) (by positivity)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hprod_ge : 4 * (Q : ℝ) + 4 ≤ ρ * (1 - ρ) * (N : ℝ) := by
    linarith [(div_le_iff₀ (by positivity : 0 < ρ * (1 - ρ))).mp hN_ge]
  have hρN_ge : 4 * (Q : ℝ) + 4 ≤ ρ * (N : ℝ) := by nlinarith
  have h1mρN_ge : 4 * (Q : ℝ) + 4 ≤ (1 - ρ) * (N : ℝ) := by nlinarith
  have hn_le : (n : ℝ) ≤ ρ * (N : ℝ) := Nat.floor_le (by positivity)
  have hn_gt : ρ * (N : ℝ) - 1 < (n : ℝ) := by linarith [Nat.lt_floor_add_one (ρ * (N : ℝ))]
  have hn_ge_2Q : 2 * Q ≤ n := le_of_lt (by exact_mod_cast (by push_cast; linarith :
    ((2 * Q : ℕ) : ℝ) < (n : ℝ)))
  have hn_pos : 0 < n := by omega
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_lt : n < N := by exact_mod_cast (lt_of_le_of_lt hn_le (by nlinarith) : (n : ℝ) < (N : ℝ))
  have hD_eq : D = 1 + (N : ℝ) - (n : ℝ) := by dsimp only [D]; rw [Nat.cast_sub hn_lt.le]; ring
  have hD_gt : (1 - ρ) * (N : ℝ) < D := by rw [hD_eq]; linarith
  have hD_pos : 0 < D := lt_trans (by positivity) hD_gt
  have hN_le_2Dn : (N : ℝ) ≤ 2 * D * (n : ℝ) := by
    have := mul_le_mul hD_gt.le (show (ρ / 2) * (N : ℝ) ≤ (n : ℝ) by linarith) (by positivity)
      hD_pos.le
    nlinarith
  have hNm_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn_lt)
  have hr_lt : r < 1 / (n : ℝ) := by
    dsimp only [r, D]; rw [div_lt_div_iff₀ (by positivity) hn_pos_r]; nlinarith
  have hr_le_one : r ≤ 1 := by
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos_r]; exact_mod_cast hn_pos
    linarith
  have hr_ge : 1 / (2 * (n : ℝ)) ≤ r := by
    dsimp only [r, D]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 : ℝ) ≤ ((N - n : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn_lt
    nlinarith
  have h1mr2 : 1 / (2 * (n : ℝ)) ≤ 1 - (1 - r) ^ 2 := by
    rw [show 1 - (1 - r) ^ 2 = r * (2 - r) by ring]
    have : 0 < 1 / (2 * (n : ℝ)) := by positivity
    nlinarith
  have h2nD : 2 * (n : ℝ) / D ≤ 2 * ρ / (1 - ρ) := by
    rw [div_le_div_iff₀ hD_pos h1mρ]; nlinarith
  have hinv_Nm : 1 / ((N - n : ℕ) : ℝ) ≤ (ρ / (1 - ρ)) / (n : ℝ) := by
    rw [div_le_div_iff₀ hNm_pos hn_pos_r]
    have hNm_ge : (1 - ρ) * (N : ℝ) ≤ ((N - n : ℕ) : ℝ) := by rw [Nat.cast_sub hn_lt.le]; linarith
    have hmul : (n : ℝ) ≤ (ρ / (1 - ρ)) * ((1 - ρ) * (N : ℝ)) := by
      rwa [show (ρ / (1 - ρ)) * ((1 - ρ) * (N : ℝ)) = ρ * (N : ℝ) by field_simp [h1mρ.ne']]
    calc 1 * (n : ℝ) ≤ (ρ / (1 - ρ)) * ((1 - ρ) * (N : ℝ)) := by simpa using hmul
      _ ≤ (ρ / (1 - ρ)) * ((N - n : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hNm_ge (by positivity)
  exact ⟨hn_pos, hn_ge_2Q, hn_lt, by linarith, hD_gt, hn_le, hN_le_2Dn,
    sub_nonneg.mpr hr_le_one, hr_lt, h1mr2, h2nD, hinv_Nm⟩

/-- Exact one-step summed row-variance inequality for `loadMatrixCount` under any initial
probability measure `ν` on `ConfigSpace Q n κ`. -/
private lemma sum_loadMatrixCount_var_step_le {Q n κ : ℕ} (hQ : 0 < Q) (hn2 : 2 ≤ n)
    (hQD : (Q : ℝ) ≤ 1 + ((κ * Q - n : ℕ) : ℝ)) (σ₀ : ConfigSpace Q n κ)
    (hbal : ∀ u : Fin Q, |(loadCount σ₀.1 u : ℝ) / (n : ℝ) - 1 / (Q : ℝ)| ≤ 1 / (n : ℝ))
    (ν : Measure (ConfigSpace Q n κ)) [IsProbabilityMeasure ν] (t : ℕ) (v : Fin Q) :
    let μ := glauberChainLaw Q n κ ν
    let D : ℝ := 1 + ((κ * Q - n : ℕ) : ℝ)
    let r : ℝ := ((κ * Q - n : ℕ) : ℝ) / ((n : ℝ) * D)
    ∑ u : Fin Q,
      ∫ ω, ((loadMatrixCount σ₀ (ω (t + 1)) u v : ℝ) -
        ∫ ω', (loadMatrixCount σ₀ (ω' (t + 1)) u v : ℝ) ∂μ) ^ 2 ∂μ ≤
      (1 - r) ^ 2 * (∑ u : Fin Q,
        ∫ ω, ((loadMatrixCount σ₀ (ω t) u v : ℝ) -
          ∫ ω', (loadMatrixCount σ₀ (ω' t) u v : ℝ) ∂μ) ^ 2 ∂μ) +
      2 * (n : ℝ) / D + 4 * (Q : ℝ) := by
  intro μ D r
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hst := isStochasticMatrix_glauberMatrix Q n κ
  let f : Fin Q → ConfigSpace Q n κ → ℝ := fun u σ ↦ (loadMatrixCount σ₀ σ u v : ℝ)
  let a : Fin Q → ℝ := fun u ↦ (loadCount σ₀.1 u : ℝ) / (n : ℝ)
  let g : ConfigSpace Q n κ → ℝ := fun σ ↦ (loadCount σ.1 v : ℝ)
  let m0 : Fin Q → ℝ := fun u ↦ ∫ ω, f u (ω t) ∂μ
  let m1 : Fin Q → ℝ := fun u ↦ ∫ ω, f u (ω (t + 1)) ∂μ
  let mg : ℝ := ∫ ω, g (ω t) ∂μ
  let muStep : Fin Q → ConfigSpace Q n κ → ℝ := fun u σ ↦
    ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' * f u σ'
  have hmu_diff : ∀ (u : Fin Q) (σ : ConfigSpace Q n κ),
      muStep u σ - f u σ =
        ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' * (f u σ' - f u σ) := fun u σ ↦ by
    dsimp only [muStep]
    calc (∑ σ', glauberMatrix Q n κ σ σ' * f u σ') - f u σ
        = (∑ σ', glauberMatrix Q n κ σ σ' * f u σ') -
            (∑ σ', glauberMatrix Q n κ σ σ') * f u σ := by rw [hst.row_sum σ, one_mul]
      _ = ∑ σ', glauberMatrix Q n κ σ σ' * (f u σ' - f u σ) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmu_eq : ∀ (u : Fin Q) (σ : ConfigSpace Q n κ),
      muStep u σ = (1 - r) * f u σ - (a u / D) * g σ + a u * ((κ : ℝ) / D) := fun u σ ↦ by
    have h1 := hmu_diff u σ
    rw [glauber_loadMatrix_one_step_mean hn σ₀ σ u v, Nat.cast_sub (σ.2 v)] at h1
    have halg : a u * (((κ : ℝ) - g σ) / D) - (f u σ / (n : ℝ)) * (((κ * Q - n : ℕ) : ℝ) / D) =
        a u * ((κ : ℝ) / D) - (a u / D) * g σ - r * f u σ := by
      dsimp only [r]; field_simp [hn_pos.ne', hD_pos.ne']
    dsimp only [a, f, g] at halg ⊢; linarith
  have hm1_eq : ∀ u : Fin Q, m1 u = (1 - r) * m0 u - (a u / D) * mg + a u * ((κ : ℝ) / D) :=
    fun u ↦ by
      have hintf : Integrable (fun ω ↦ (1 - r) * f u (ω t)) μ :=
        (integrable_eval_glauberChainLaw ν t (f u)).const_mul _
      have hintg : Integrable (fun ω ↦ (a u / D) * g (ω t)) μ :=
        (integrable_eval_glauberChainLaw ν t g).const_mul _
      have hintfg : Integrable (fun ω ↦ (1 - r) * f u (ω t) - (a u / D) * g (ω t)) μ :=
        hintf.sub hintg
      calc m1 u = ∫ ω, μ[fun ω' ↦ f u (ω' (t + 1)) | Filtration.piLE t] ω ∂μ :=
            (integral_condExp (Filtration.piLE.le t)).symm
        _ = ∫ ω, muStep u (ω t) ∂μ :=
            integral_congr_ae (condExp_eval_succ_glauberChainLaw ν t (f u))
        _ = ∫ ω, (((1 - r) * f u (ω t) - (a u / D) * g (ω t)) + a u * ((κ : ℝ) / D)) ∂μ :=
            integral_congr_ae (Eventually.of_forall fun ω ↦ hmu_eq u (ω t))
        _ = (1 - r) * m0 u - (a u / D) * mg + a u * ((κ : ℝ) / D) := by
            rw [integral_add hintfg (integrable_const _), integral_sub hintf hintg,
              integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  have hsum_f : ∀ σ : ConfigSpace Q n κ, ∑ u : Fin Q, f u σ = g σ := fun σ ↦ by
    dsimp only [f, g]; exact_mod_cast sum_loadMatrixCount_row σ₀ σ v
  have hsum_m0 : ∑ u : Fin Q, m0 u = mg := by
    dsimp only [m0, mg]
    rw [← integral_finset_sum_real Finset.univ
      (fun u _ ↦ integrable_eval_glauberChainLaw ν t (f u))]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ hsum_f (ω t))
  have hsum_a_sq : ∑ u : Fin Q, (a u) ^ 2 ≤ 1 := by
    have hsum_a : ∑ u : Fin Q, a u = 1 := by
      dsimp only [a]; rw [← Finset.sum_div,
        show (∑ u : Fin Q, (loadCount σ₀.1 u : ℝ)) = (n : ℝ) by exact_mod_cast sum_loadCount σ₀.1,
        div_self hn_pos.ne']
    have hle : ∑ u : Fin Q, (a u) ^ 2 ≤ ∑ u : Fin Q, a u := Finset.sum_le_sum fun u _ ↦ by
      have ha0 : 0 ≤ a u := by dsimp only [a]; positivity
      have ha1 : a u ≤ 1 := by
        dsimp only [a]; rw [div_le_one hn_pos]; exact_mod_cast loadCount_le_players σ₀.1 u
      nlinarith
    linarith
  have hr_lt_half : r < 1 / 2 := by
    dsimp only [r, D]; have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  have hr_nonneg : 0 ≤ r := by dsimp only [r, D]; positivity
  have hcoef_le : (∑ u : Fin Q, (a u) ^ 2) / D ^ 2 - 2 * (1 - r) / ((Q : ℝ) * D) ≤ 0 := by
    have h1 := div_le_div_of_nonneg_right hsum_a_sq (sq_nonneg D)
    have h2 : 1 / D ^ 2 ≤ 1 / ((Q : ℝ) * D) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hD_pos) (mul_pos hQ_pos hD_pos)]; nlinarith
    have h3 : 1 / ((Q : ℝ) * D) ≤ 2 * (1 - r) / ((Q : ℝ) * D) :=
      div_le_div_of_nonneg_right (by linarith) (mul_pos hQ_pos hD_pos).le
    linarith
  have hcent_abs : ∀ {h : ConfigSpace Q n κ → ℝ} {B : ℝ},
      (∀ τ, 0 ≤ h τ) → (∀ τ, h τ ≤ B) → ∀ σ, |h σ - ∫ ω, h (ω t) ∂μ| ≤ B := fun {h B} h0 hB σ ↦ by
    have hm0 : 0 ≤ ∫ ω, h (ω t) ∂μ := integral_nonneg fun ω ↦ h0 (ω t)
    have hmB : ∫ ω, h (ω t) ∂μ ≤ B :=
      (integral_mono (integrable_eval_glauberChainLaw ν t h) (integrable_const _)
        fun ω ↦ hB (ω t)).trans_eq (by rw [integral_const, probReal_univ, one_smul])
    rw [abs_le]; constructor <;> linarith [h0 σ, hB σ]
  have hg_abs : ∀ σ : ConfigSpace Q n κ, |g σ - mg| ≤ (n : ℝ) := fun σ ↦
    hcent_abs (fun _ ↦ by dsimp only [g]; positivity)
      (fun τ ↦ by dsimp only [g]; exact_mod_cast loadCount_le_players τ.1 v) σ
  have hf_abs : ∀ (u : Fin Q) (σ : ConfigSpace Q n κ),
      |f u σ - m0 u| ≤ (loadCount σ₀.1 u : ℝ) := fun u σ ↦
    hcent_abs (fun _ ↦ by dsimp only [f]; positivity)
      (fun τ ↦ by dsimp only [f]; exact_mod_cast loadMatrixCount_le_loadCount_left σ₀ τ u v) σ
  have hpt_u : ∀ (u : Fin Q) (σ : ConfigSpace Q n κ),
      ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' * (f u σ' - m1 u) ^ 2 ≤
        (muStep u σ - m1 u) ^ 2 + 4 := fun u σ ↦ by
    have hcross : ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' * (f u σ' - muStep u σ) = 0 :=
      by
        rw [show ∑ σ', glauberMatrix Q n κ σ σ' * (f u σ' - muStep u σ) =
            muStep u σ - (∑ σ', glauberMatrix Q n κ σ σ') * muStep u σ by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring, hst.row_sum σ, one_mul, sub_self]
    have hexpand : ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' * (f u σ' - m1 u) ^ 2 =
        (muStep u σ - m1 u) ^ 2 +
          ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' * (f u σ' - muStep u σ) ^ 2 := by
      have hterm : ∀ σ', glauberMatrix Q n κ σ σ' * (f u σ' - m1 u) ^ 2 =
          glauberMatrix Q n κ σ σ' * (muStep u σ - m1 u) ^ 2 +
            2 * (muStep u σ - m1 u) * (glauberMatrix Q n κ σ σ' * (f u σ' - muStep u σ)) +
            glauberMatrix Q n κ σ σ' * (f u σ' - muStep u σ) ^ 2 := fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hst.row_sum σ, one_mul, hcross, mul_zero, add_zero]
    have hvar4 : ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' * (f u σ' - muStep u σ) ^ 2 ≤
        4 := by
      calc _ ≤ ∑ σ', glauberMatrix Q n κ σ σ' * 4 := Finset.sum_le_sum fun σ' _ ↦ by
              rcases eq_or_lt_of_le (hst.nonneg σ σ') with h0 | hpos
              · rw [← h0, zero_mul, zero_mul]
              · refine mul_le_mul_of_nonneg_left ?_ hpos.le
                have habs : |f u σ' - muStep u σ| ≤ 2 := by
                  rw [show f u σ' - muStep u σ = (f u σ' - f u σ) -
                    ∑ τ, glauberMatrix Q n κ σ τ * (f u τ - f u σ) by linarith [hmu_diff u σ]]
                  have h1 : |f u σ' - f u σ| ≤ 1 := glauber_loadMatrix_step_abs_le_one hpos u v
                  have h2 : |∑ τ, glauberMatrix Q n κ σ τ * (f u τ - f u σ)| ≤ 1 :=
                    abs_glauber_loadMatrix_one_step_mean_le_one σ₀ σ u v
                  linarith [abs_sub (f u σ' - f u σ)
                    (∑ τ, glauberMatrix Q n κ σ τ * (f u τ - f u σ))]
                rw [← sq_abs]
                linarith [sq_le_sq' (by linarith [abs_nonneg (f u σ' - muStep u σ)]) habs]
        _ = 4 := by rw [← Finset.sum_mul, hst.row_sum σ, one_mul]
    linarith
  have hpt_sum : ∀ σ : ConfigSpace Q n κ,
      ∑ u : Fin Q, ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' * (f u σ' - m1 u) ^ 2 ≤
        (1 - r) ^ 2 * (∑ u : Fin Q, (f u σ - m0 u) ^ 2) + 2 * (n : ℝ) / D + 4 * (Q : ℝ) := by
    intro σ
    have h1 : ∑ u : Fin Q, ∑ σ' : ConfigSpace Q n κ,
          glauberMatrix Q n κ σ σ' * (f u σ' - m1 u) ^ 2 ≤
        (∑ u : Fin Q, (muStep u σ - m1 u) ^ 2) + 4 * (Q : ℝ) := by
      calc _ ≤ ∑ u : Fin Q, ((muStep u σ - m1 u) ^ 2 + 4) := Finset.sum_le_sum fun u _ ↦ hpt_u u σ
        _ = (∑ u : Fin Q, (muStep u σ - m1 u) ^ 2) + 4 * (Q : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]; ring
    have hexp : ∑ u : Fin Q, (muStep u σ - m1 u) ^ 2 =
        (1 - r) ^ 2 * (∑ u : Fin Q, (f u σ - m0 u) ^ 2) +
          ((∑ u : Fin Q, (a u) ^ 2) / D ^ 2 - 2 * (1 - r) / ((Q : ℝ) * D)) * (g σ - mg) ^ 2 -
          2 * ((1 - r) / D) * (g σ - mg) *
            ∑ u : Fin Q, (a u - 1 / (Q : ℝ)) * (f u σ - m0 u) := by
      have hterm : ∀ u : Fin Q, (muStep u σ - m1 u) ^ 2 =
          (1 - r) ^ 2 * (f u σ - m0 u) ^ 2 + ((a u) ^ 2 / D ^ 2) * (g σ - mg) ^ 2 -
            2 * ((1 - r) / D) * (g σ - mg) * (1 / (Q : ℝ)) * (f u σ - m0 u) -
            2 * ((1 - r) / D) * (g σ - mg) * ((a u - 1 / (Q : ℝ)) * (f u σ - m0 u)) := fun u ↦ by
        rw [show muStep u σ - m1 u = (1 - r) * (f u σ - m0 u) - (a u / D) * (g σ - mg) by
          rw [hmu_eq u σ, hm1_eq u]; ring]
        field_simp [hD_pos.ne']; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, ← Finset.sum_div]
      rw [show ∑ u : Fin Q, (f u σ - m0 u) = g σ - mg by
        rw [Finset.sum_sub_distrib, hsum_f σ, hsum_m0]]
      field_simp [hD_pos.ne', hQ_pos.ne']; ring
    have herr : |∑ u : Fin Q, (a u - 1 / (Q : ℝ)) * (f u σ - m0 u)| ≤ 1 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ u : Fin Q, (1 / (n : ℝ)) * (loadCount σ₀.1 u : ℝ) :=
            Finset.sum_le_sum fun u _ ↦ by
              rw [abs_mul]; exact mul_le_mul (hbal u) (hf_abs u σ) (abs_nonneg _) (by positivity)
        _ = (1 / (n : ℝ)) * ∑ u : Fin Q, (loadCount σ₀.1 u : ℝ) := (Finset.mul_sum _ _ _).symm
        _ = 1 := by
            rw [show (∑ u : Fin Q, (loadCount σ₀.1 u : ℝ)) = (n : ℝ) by
              exact_mod_cast sum_loadCount σ₀.1]; field_simp [hn_pos.ne']
    have hrem_le : -2 * ((1 - r) / D) * (g σ - mg) *
        (∑ u : Fin Q, (a u - 1 / (Q : ℝ)) * (f u σ - m0 u)) ≤ 2 * (n : ℝ) / D := by
      refine (le_abs_self _).trans ?_
      have h1mr1 : (1 - r) / D ≤ 1 / D := div_le_div_of_nonneg_right (by linarith) hD_pos.le
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg two_pos.le,
        abs_of_nonneg (div_nonneg (by linarith) hD_pos.le)]
      calc 2 * ((1 - r) / D) * |g σ - mg| * |∑ u : Fin Q, (a u - 1 / (Q : ℝ)) * (f u σ - m0 u)|
          ≤ 2 * (1 / D) * (n : ℝ) * 1 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1mr1 two_pos.le) (hg_abs σ)
              (abs_nonneg _) (by positivity)) herr (abs_nonneg _) (by positivity)
        _ = 2 * (n : ℝ) / D := by ring
    linarith [mul_nonpos_of_nonpos_of_nonneg hcoef_le (sq_nonneg (g σ - mg))]
  have hLHS : ∑ u : Fin Q, ∫ ω, (f u (ω (t + 1)) - m1 u) ^ 2 ∂μ =
      ∫ ω, (∑ u : Fin Q, ∑ σ' : ConfigSpace Q n κ,
        glauberMatrix Q n κ (ω t) σ' * (f u σ' - m1 u) ^ 2) ∂μ := by
    rw [integral_finset_sum_real Finset.univ fun u _ ↦ integrable_eval_glauberChainLaw ν t
      (fun σ ↦ ∑ σ', glauberMatrix Q n κ σ σ' * (f u σ' - m1 u) ^ 2)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← integral_condExp (Filtration.piLE.le t)]
    exact integral_congr_ae (condExp_eval_succ_glauberChainLaw ν t (fun σ ↦ (f u σ - m1 u) ^ 2))
  have hint_sum0 : Integrable (fun ω ↦ ∑ u : Fin Q, (f u (ω t) - m0 u) ^ 2) μ :=
    integrable_finset_sum_real Finset.univ
      fun u _ ↦ integrable_eval_glauberChainLaw ν t (fun σ ↦ (f u σ - m0 u) ^ 2)
  have hint_lhs : Integrable (fun ω ↦ ∑ u : Fin Q, ∑ σ' : ConfigSpace Q n κ,
      glauberMatrix Q n κ (ω t) σ' * (f u σ' - m1 u) ^ 2) μ :=
    integrable_finset_sum_real Finset.univ fun u _ ↦ integrable_eval_glauberChainLaw ν t
      (fun σ ↦ ∑ σ', glauberMatrix Q n κ σ σ' * (f u σ' - m1 u) ^ 2)
  have hint_rhs1 : Integrable
      (fun ω ↦ (1 - r) ^ 2 * (∑ u : Fin Q, (f u (ω t) - m0 u) ^ 2) + 2 * (n : ℝ) / D) μ :=
    (hint_sum0.const_mul _).add (integrable_const _)
  change ∑ u : Fin Q, ∫ ω, (f u (ω (t + 1)) - m1 u) ^ 2 ∂μ ≤ _
  rw [hLHS]
  calc ∫ ω, (∑ u : Fin Q, ∑ σ', glauberMatrix Q n κ (ω t) σ' * (f u σ' - m1 u) ^ 2) ∂μ
      ≤ ∫ ω, (((1 - r) ^ 2 * (∑ u : Fin Q, (f u (ω t) - m0 u) ^ 2) + 2 * (n : ℝ) / D) +
          4 * (Q : ℝ)) ∂μ :=
        integral_mono_ae hint_lhs (hint_rhs1.add (integrable_const _))
          (Eventually.of_forall fun ω ↦ hpt_sum (ω t))
    _ = (1 - r) ^ 2 * (∑ u : Fin Q, ∫ ω, (f u (ω t) - m0 u) ^ 2 ∂μ) +
          2 * (n : ℝ) / D + 4 * (Q : ℝ) := by
        rw [integral_add hint_rhs1 (integrable_const _),
          integral_add (hint_sum0.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, integral_const, probReal_univ, one_smul, one_smul,
          integral_finset_sum_real Finset.univ fun u _ ↦
            integrable_eval_glauberChainLaw ν t (fun σ ↦ (f u σ - m0 u) ^ 2)]

/-- Summed row-variance bound for the unnormalized load matrix $\xi^{\sigma_0}(t)$ started from
any balanced configuration $\sigma_0$ (proof of Theorem `\label{Thm:lower}`, lines 1966–1974). -/
theorem sum_loadMatrixCount_var_le {Q : ℕ} {ρ : ℝ} (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∃ κ₀ : ℕ, ∀ κ ≥ κ₀,
      let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
      ∀ (σ₀ : ConfigSpace Q n κ),
        (∀ u : Fin Q, |(loadCount σ₀.1 u : ℝ) / (n : ℝ) - 1 / (Q : ℝ)| ≤ 1 / (n : ℝ)) →
        ∀ (t : ℕ) (v : Fin Q),
          let μ := glauberChainLaw Q n κ (Measure.dirac σ₀)
          ∑ u : Fin Q,
            ∫ ω, ((loadMatrixCount σ₀ (ω t) u v : ℝ) -
              ∫ ω', (loadMatrixCount σ₀ (ω' t) u v : ℝ) ∂μ) ^ 2 ∂μ ≤ C * (n : ℝ) := by
  have hQ_pos : 0 < Q := by omega
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  let K : ℝ := 2 * ρ / (1 - ρ) + 4 * (Q : ℝ)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨2 * K, by positivity, ⌈(2 * (Q : ℝ) + 2) / (ρ * (1 - ρ))⌉₊ + 2, fun κ hκ ↦ ?_⟩
  intro n σ₀ hbal t v μ
  obtain ⟨hn_pos, hn2Q, _, hQD, _, _, _, _, _, h1mr2, h2nD, _⟩ :=
    lower_param_bounds hQ hρ0 hρ1 hκ
  have hn2 : 2 ≤ n := by omega
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let D : ℝ := 1 + ((κ * Q - n : ℕ) : ℝ)
  let r : ℝ := ((κ * Q - n : ℕ) : ℝ) / ((n : ℝ) * D)
  have hfix : (1 - r) ^ 2 * (2 * K * (n : ℝ)) + K ≤ 2 * K * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h1mr2 (show 0 ≤ 2 * K * (n : ℝ) by positivity)
    rw [show (1 / (2 * (n : ℝ))) * (2 * K * (n : ℝ)) = K by field_simp [hn_pos_r.ne']] at hmul
    linarith
  induction t with
  | zero =>
    have hzero : ∀ u : Fin Q,
        ∫ ω, ((loadMatrixCount σ₀ (ω 0) u v : ℝ) -
          ∫ ω', (loadMatrixCount σ₀ (ω' 0) u v : ℝ) ∂μ) ^ 2 ∂μ = 0 := fun u ↦ by
      rw [integral_glauber_eval_zero_dirac σ₀ (fun σ ↦ (loadMatrixCount σ₀ σ u v : ℝ)),
        integral_glauber_eval_zero_dirac σ₀
          (fun σ ↦ ((loadMatrixCount σ₀ σ u v : ℝ) - (loadMatrixCount σ₀ σ₀ u v : ℝ)) ^ 2),
        sub_self, sq, mul_zero]
    simp_rw [hzero, Finset.sum_const_zero]; positivity
  | succ t ih =>
    have hstep := sum_loadMatrixCount_var_step_le hQ_pos hn2 hQD σ₀ hbal (Measure.dirac σ₀) t v
    dsimp only at hstep
    have h1 := mul_le_mul_of_nonneg_left ih (sq_nonneg (1 - r))
    have hK_eq : 2 * ρ / (1 - ρ) + 4 * (Q : ℝ) = K := rfl
    linarith

private lemma inv_sq_loadCount_le {Q n κ : ℕ} (hQ : 0 < Q) (hn2Q : 2 * Q ≤ n)
    {σ₀ : ConfigSpace Q n κ}
    (hbal : ∀ u : Fin Q, |(loadCount σ₀.1 u : ℝ) / (n : ℝ) - 1 / (Q : ℝ)| ≤ 1 / (n : ℝ))
    (u : Fin Q) :
    ((loadCount σ₀.1 u : ℝ) ^ 2)⁻¹ ≤ 4 * (Q : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hcnt_ge := balanced_count_ge_half hQ hn2Q hbal u
  have hcnt_pos : (0 : ℝ) < (loadCount σ₀.1 u : ℝ) := lt_of_lt_of_le (by positivity) hcnt_ge
  rw [inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hcnt_pos) (sq_pos_of_pos hn_pos_r)]
  have hsq : ((n : ℝ) / (2 * (Q : ℝ))) ^ 2 ≤ (loadCount σ₀.1 u : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [div_pos hn_pos_r (mul_pos two_pos hQ_pos)]) hcnt_ge
  rw [div_pow] at hsq
  linarith [(div_le_iff₀ (show (0 : ℝ) < (2 * (Q : ℝ)) ^ 2 by positivity)).mp hsq]

/-- Summed row-variance bound for the normalized load matrix $\bar\xi^{\sigma_0}(t)$
(proof of Theorem `\label{Thm:lower}`, lines 1975–1979). -/
theorem sum_normLoadMatrix_var_le {Q : ℕ} {ρ : ℝ} (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∃ κ₀ : ℕ, ∀ κ ≥ κ₀,
      let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
      ∀ (σ₀ : ConfigSpace Q n κ),
        (∀ u : Fin Q, |(loadCount σ₀.1 u : ℝ) / (n : ℝ) - 1 / (Q : ℝ)| ≤ 1 / (n : ℝ)) →
        ∀ (t : ℕ) (v : Fin Q),
          let μ := glauberChainLaw Q n κ (Measure.dirac σ₀)
          ∑ u : Fin Q,
            ∫ ω, (normLoadMatrix σ₀ (ω t) u v -
              ∫ ω', normLoadMatrix σ₀ (ω' t) u v ∂μ) ^ 2 ∂μ ≤ C / (n : ℝ) := by
  have hQ_pos : 0 < Q := by omega
  obtain ⟨C₀, hC₀, κ₁, hvar⟩ := sum_loadMatrixCount_var_le hQ hρ0 hρ1
  let κ₀ := max κ₁ (⌈(2 * (Q : ℝ) + 2) / (ρ * (1 - ρ))⌉₊ + 2)
  refine ⟨4 * (Q : ℝ) ^ 2 * C₀, by positivity, κ₀, fun κ hκ ↦ ?_⟩
  intro n σ₀ hbal t v μ
  obtain ⟨hn_pos, hn2Q, _, _, _, _, _, _, _, _, _, _⟩ :=
    lower_param_bounds hQ hρ0 hρ1 (le_trans (le_max_right _ _) hκ)
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hterm : ∀ u : Fin Q,
      ∫ ω, (normLoadMatrix σ₀ (ω t) u v - ∫ ω', normLoadMatrix σ₀ (ω' t) u v ∂μ) ^ 2 ∂μ ≤
        (4 * (Q : ℝ) ^ 2 / (n : ℝ) ^ 2) *
          ∫ ω, ((loadMatrixCount σ₀ (ω t) u v : ℝ) -
            ∫ ω', (loadMatrixCount σ₀ (ω' t) u v : ℝ) ∂μ) ^ 2 ∂μ := fun u ↦ by
    have hmean_div : ∫ ω', normLoadMatrix σ₀ (ω' t) u v ∂μ =
        (∫ ω', (loadMatrixCount σ₀ (ω' t) u v : ℝ) ∂μ) / (loadCount σ₀.1 u : ℝ) := by
      simp_rw [normLoadMatrix_def]; exact integral_div _ _
    have hsq_eq : (fun ω : ℕ → ConfigSpace Q n κ ↦
        (normLoadMatrix σ₀ (ω t) u v - ∫ ω', normLoadMatrix σ₀ (ω' t) u v ∂μ) ^ 2) =
        fun ω ↦ ((loadCount σ₀.1 u : ℝ) ^ 2)⁻¹ *
          ((loadMatrixCount σ₀ (ω t) u v : ℝ) -
            ∫ ω', (loadMatrixCount σ₀ (ω' t) u v : ℝ) ∂μ) ^ 2 := by
      ext ω; rw [hmean_div, normLoadMatrix_def, ← sub_div, div_pow, div_eq_inv_mul]
    rw [hsq_eq, integral_const_mul]
    exact mul_le_mul_of_nonneg_right (inv_sq_loadCount_le hQ_pos hn2Q hbal u)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  calc ∑ u : Fin Q,
        ∫ ω, (normLoadMatrix σ₀ (ω t) u v - ∫ ω', normLoadMatrix σ₀ (ω' t) u v ∂μ) ^ 2 ∂μ
      ≤ (4 * (Q : ℝ) ^ 2 / (n : ℝ) ^ 2) * ∑ u : Fin Q,
          ∫ ω, ((loadMatrixCount σ₀ (ω t) u v : ℝ) -
            ∫ ω', (loadMatrixCount σ₀ (ω' t) u v : ℝ) ∂μ) ^ 2 ∂μ := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun u _ ↦ hterm u
    _ ≤ (4 * (Q : ℝ) ^ 2 / (n : ℝ) ^ 2) * (C₀ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (hvar κ (le_trans (le_max_left _ _) hκ) σ₀ hbal t v)
          (by positivity)
    _ = 4 * (Q : ℝ) ^ 2 * C₀ / (n : ℝ) := by field_simp [hn_pos_r.ne']

/-! ### 4. Stationary Mean and Variance of the Normalized Load Matrix -/

private lemma loadMatrixCount_stationary_mean_eq {Q n κ : ℕ} (h : n ≤ κ * Q)
    (σ₀ : ConfigSpace Q n κ) (u v : Fin Q) :
    ∑ σ : ConfigSpace Q n κ, gibbsDist σ * (loadMatrixCount σ₀ σ u v : ℝ) =
      (loadCount σ₀.1 u : ℝ) / (Q : ℝ) := by
  have hQ_pos : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos v).ne'
  have hsymm : ∀ w : Fin Q,
      ∑ σ : ConfigSpace Q n κ, gibbsDist σ * (loadMatrixCount σ₀ σ u w : ℝ) =
        ∑ σ : ConfigSpace Q n κ, gibbsDist σ * (loadMatrixCount σ₀ σ u v : ℝ) := fun w ↦ by
    let sw : Fin Q ≃ Fin Q := Equiv.swap w v
    have hload_sw : ∀ (σ : ConfigSpace Q n κ) (z : Fin Q),
        loadCount (sw ∘ σ.1) z = loadCount σ.1 (sw z) := fun σ z ↦ by
      simp only [loadCount_apply, Function.comp_apply]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h1 ↦ by rw [← h1]; simp [sw], fun h1 ↦ by rw [h1]; simp [sw]⟩
    let perm : ConfigSpace Q n κ → ConfigSpace Q n κ := fun σ ↦
      ⟨sw ∘ σ.1, fun z ↦ by rw [hload_sw σ z]; exact σ.2 (sw z)⟩
    let e : ConfigSpace Q n κ ≃ ConfigSpace Q n κ :=
      ⟨perm, perm,
        fun σ ↦ ConfigSpace.ext (funext fun i ↦ by simp [perm, sw]),
        fun σ ↦ ConfigSpace.ext (funext fun i ↦ by simp [perm, sw])⟩
    have he_val : ∀ σ : ConfigSpace Q n κ, (e σ).1 = sw ∘ σ.1 := fun _ ↦ rfl
    refine (Fintype.sum_equiv e _ _ fun σ ↦ ?_).symm
    have hgibbs : gibbsDist (e σ) = gibbsDist σ := by
      rw [gibbsDist_apply, gibbsDist_apply]; congr 1; congr 1; congr 1
      rw [gibbsPotential_def, gibbsPotential_def]
      exact Fintype.sum_equiv sw _ _ fun z ↦ by rw [he_val σ, hload_sw σ z]
    have hmat : loadMatrixCount σ₀ (e σ) u w = loadMatrixCount σ₀ σ u v := by
      rw [loadMatrixCount_def, loadMatrixCount_def]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, he_val σ, Function.comp_apply]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa [sw] using congrArg sw h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, by rw [h2]; simp [sw]⟩⟩
    rw [hgibbs, hmat]
  refine eq_div_of_mul_eq hQ_pos ?_
  rw [mul_comm]
  calc (Q : ℝ) * ∑ σ : ConfigSpace Q n κ, gibbsDist σ * (loadMatrixCount σ₀ σ u v : ℝ)
      = ∑ w : Fin Q, ∑ σ : ConfigSpace Q n κ, gibbsDist σ * (loadMatrixCount σ₀ σ u w : ℝ) := by
          rw [Finset.sum_congr rfl fun w _ ↦ hsymm w, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ σ : ConfigSpace Q n κ, ∑ w : Fin Q, gibbsDist σ * (loadMatrixCount σ₀ σ u w : ℝ) :=
          Finset.sum_comm
    _ = ∑ σ : ConfigSpace Q n κ, gibbsDist σ * (loadCount σ₀.1 u : ℝ) :=
          Finset.sum_congr rfl fun σ _ ↦ by
            rw [← Finset.mul_sum]; congr 1; exact_mod_cast sum_loadMatrixCount_col σ₀ σ u
    _ = (loadCount σ₀.1 u : ℝ) := by
          rw [← Finset.sum_mul, (isProbDist_gibbsDist h).2, one_mul]

/-- By resource-permutation symmetry of the Gibbs distribution `gibbsDist`, every entry
$\bar\xi^{\sigma_0}_{u,v}$ with $\xi_u(\sigma_0) > 0$ has exact stationary mean $1/Q$. -/
theorem normLoadMatrix_stationary_mean_eq {Q n κ : ℕ} (h : n ≤ κ * Q)
    (σ₀ : ConfigSpace Q n κ) {u : Fin Q} (hu : 0 < loadCount σ₀.1 u) (v : Fin Q) :
    ∑ σ : ConfigSpace Q n κ, gibbsDist σ * normLoadMatrix σ₀ σ u v = 1 / (Q : ℝ) := by
  have hu_pos : (0 : ℝ) < (loadCount σ₀.1 u : ℝ) := Nat.cast_pos.mpr hu
  have h1 : ∑ σ : ConfigSpace Q n κ, gibbsDist σ * normLoadMatrix σ₀ σ u v =
      (∑ σ : ConfigSpace Q n κ, gibbsDist σ * (loadMatrixCount σ₀ σ u v : ℝ)) /
        (loadCount σ₀.1 u : ℝ) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun σ _ ↦ by rw [normLoadMatrix_def]; ring
  rw [h1, loadMatrixCount_stationary_mean_eq h σ₀ u v]; field_simp [hu_pos.ne']

/-- Stationary variance bound for the normalized load matrix $\bar\xi^{\sigma_0}_{u,v}$ under
`gibbsDist` (proof of Theorem `\label{Thm:lower}`, lines 1980–1983). -/
theorem normLoadMatrix_stationary_var_le {Q : ℕ} {ρ : ℝ} (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∃ κ₀ : ℕ, ∀ κ ≥ κ₀,
      let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
      ∀ (σ₀ : ConfigSpace Q n κ),
        (∀ u : Fin Q, |(loadCount σ₀.1 u : ℝ) / (n : ℝ) - 1 / (Q : ℝ)| ≤ 1 / (n : ℝ)) →
        ∀ (u v : Fin Q),
          ∑ σ : ConfigSpace Q n κ, gibbsDist σ *
            (normLoadMatrix σ₀ σ u v - 1 / (Q : ℝ)) ^ 2 ≤ C / (n : ℝ) := by
  have hQ_pos : 0 < Q := by omega
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  let K : ℝ := 2 * ρ / (1 - ρ) + 4 * (Q : ℝ)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨8 * (Q : ℝ) ^ 2 * K, by positivity, ⌈(2 * (Q : ℝ) + 2) / (ρ * (1 - ρ))⌉₊ + 2,
    fun κ hκ ↦ ?_⟩
  intro n σ₀ hbal u v
  obtain ⟨hn_pos, hn2Q, hn_lt, hQD, _, _, _, _, _, h1mr2, h2nD, _⟩ :=
    lower_param_bounds hQ hρ0 hρ1 hκ
  have hn2 : 2 ≤ n := by omega
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let ν : Measure (ConfigSpace Q n κ) :=
    toFiniteMeasure (gibbsDist (Q := Q) (n := n) (κ := κ))
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_toFiniteMeasure (isProbDist_gibbsDist hn_lt.le)
  have hstep := sum_loadMatrixCount_var_step_le hQ_pos hn2 hQD σ₀ hbal ν 0 v
  dsimp only at hstep
  have hmean : ∀ (t : ℕ) (w : Fin Q),
      ∫ ω, (loadMatrixCount σ₀ (ω t) w v : ℝ) ∂(glauberChainLaw Q n κ ν) =
        (loadCount σ₀.1 w : ℝ) / (Q : ℝ) := fun t w ↦ by
    rw [integral_glauber_eval_stationary t (fun σ ↦ (loadMatrixCount σ₀ σ w v : ℝ)),
      loadMatrixCount_stationary_mean_eq hn_lt.le σ₀ w v]
  let V : ℝ := ∑ w : Fin Q, ∑ σ : ConfigSpace Q n κ,
    gibbsDist σ * ((loadMatrixCount σ₀ σ w v : ℝ) - (loadCount σ₀.1 w : ℝ) / (Q : ℝ)) ^ 2
  have hV_eq : ∀ t : ℕ,
      (∑ w : Fin Q, ∫ ω, ((loadMatrixCount σ₀ (ω t) w v : ℝ) -
        ∫ ω', (loadMatrixCount σ₀ (ω' t) w v : ℝ) ∂(glauberChainLaw Q n κ ν)) ^ 2
        ∂(glauberChainLaw Q n κ ν)) = V := fun t ↦ Finset.sum_congr rfl fun w _ ↦ by
    rw [hmean t w, integral_glauber_eval_stationary t
      (fun σ ↦ ((loadMatrixCount σ₀ σ w v : ℝ) - (loadCount σ₀.1 w : ℝ) / (Q : ℝ)) ^ 2)]
  rw [hV_eq 0, hV_eq 1] at hstep
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun σ _ ↦
    mul_nonneg (gibbsDist_pos σ).le (sq_nonneg _)
  have hV_le : V ≤ 2 * K * (n : ℝ) := by
    have hmul : (1 / (2 * (n : ℝ))) * V ≤ K := by
      have := mul_le_mul_of_nonneg_right h1mr2 hV_nn
      have hK_eq : 2 * ρ / (1 - ρ) + 4 * (Q : ℝ) = K := rfl
      linarith
    have h2 := (le_div_iff₀' (show 0 < 1 / (2 * (n : ℝ)) by positivity)).mpr hmul
    rwa [show K / (1 / (2 * (n : ℝ))) = 2 * K * (n : ℝ) by field_simp [hn_pos_r.ne']] at h2
  have hsingle : ∑ σ : ConfigSpace Q n κ, gibbsDist σ *
      ((loadMatrixCount σ₀ σ u v : ℝ) - (loadCount σ₀.1 u : ℝ) / (Q : ℝ)) ^ 2 ≤ V :=
    Finset.single_le_sum (f := fun w : Fin Q ↦ ∑ σ : ConfigSpace Q n κ,
      gibbsDist σ * ((loadMatrixCount σ₀ σ w v : ℝ) - (loadCount σ₀.1 w : ℝ) / (Q : ℝ)) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun σ _ ↦ mul_nonneg (gibbsDist_pos σ).le (sq_nonneg _))
      (Finset.mem_univ u)
  have hcnt_pos : (0 : ℝ) < (loadCount σ₀.1 u : ℝ) :=
    lt_of_lt_of_le (by positivity) (balanced_count_ge_half hQ_pos hn2Q hbal u)
  have hscale : ∑ σ : ConfigSpace Q n κ, gibbsDist σ *
      (normLoadMatrix σ₀ σ u v - 1 / (Q : ℝ)) ^ 2 =
      ((loadCount σ₀.1 u : ℝ) ^ 2)⁻¹ * ∑ σ : ConfigSpace Q n κ, gibbsDist σ *
        ((loadMatrixCount σ₀ σ u v : ℝ) - (loadCount σ₀.1 u : ℝ) / (Q : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [normLoadMatrix_def]; field_simp [hcnt_pos.ne']
  rw [hscale]
  calc _ ≤ (4 * (Q : ℝ) ^ 2 / (n : ℝ) ^ 2) * (2 * K * (n : ℝ)) :=
        mul_le_mul (inv_sq_loadCount_le hQ_pos hn2Q hbal u) (hsingle.trans hV_le)
          (Finset.sum_nonneg fun σ _ ↦ mul_nonneg (gibbsDist_pos σ).le (sq_nonneg _))
          (by positivity)
    _ = 8 * (Q : ℝ) ^ 2 * K / (n : ℝ) := by field_simp [hn_pos_r.ne']; ring

/-! ### 5. Diagonal Mean Approximation for `normLoadMatrix` -/

private lemma integral_glauber_loadCount_eq_load {Q n κ : ℕ} (σ₀ : ConfigSpace Q n κ)
    (t : ℕ) (u : Fin Q) :
    ∫ ω, (loadCount (ω t).1 u : ℝ) ∂(glauberChainLaw Q n κ (Measure.dirac σ₀)) =
      ∫ η, ((η t).1 u : ℝ) ∂(loadChainLaw Q n κ (Measure.dirac (toLoad σ₀))) := by
  have hmap : (glauberChainLaw Q n κ (Measure.dirac σ₀)).map (fun ω k ↦ toLoad (ω k)) =
      loadChainLaw Q n κ (Measure.dirac (toLoad σ₀)) := by
    rw [glauberChainLaw_map_toLoad, Measure.map_dirac' Measurable.of_discrete]
  rw [← hmap]
  have hmeas_proj : Measurable (fun ω : ℕ → ConfigSpace Q n κ ↦ fun k ↦ toLoad (ω k)) :=
    Measurable.of_eval fun k ↦ (Measurable.of_discrete (f := toLoad)).comp (measurable_pi_apply k)
  have hmeas_f : Measurable (fun η : ℕ → LoadSpace Q n κ ↦ ((η t).1 u : ℝ)) :=
    (Measurable.of_discrete (f := fun ξ : LoadSpace Q n κ ↦ (ξ.1 u : ℝ))).comp
      (measurable_pi_apply t)
  rw [integral_map hmeas_proj.aemeasurable hmeas_f.aestronglyMeasurable]
  rfl

/-- Uniform-in-time $O(1/n)$ approximation for the diagonal mean
$\mathbb{E}_{\sigma_0}[\bar\xi^{\sigma_0}_{u,u}(t)]$ started from a balanced configuration
$\sigma_0$ (proof of Theorem `\label{Thm:lower}`, lines 1984–1999). -/
theorem normLoadMatrix_diag_mean_approx {Q : ℕ} {ρ : ℝ} (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∃ κ₀ : ℕ, ∀ κ ≥ κ₀,
      let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
      ∀ (σ₀ : ConfigSpace Q n κ),
        (∀ u : Fin Q, |(loadCount σ₀.1 u : ℝ) / (n : ℝ) - 1 / (Q : ℝ)| ≤ 1 / (n : ℝ)) →
        ∀ (t : ℕ) (u : Fin Q),
          |∫ ω, normLoadMatrix σ₀ (ω t) u u ∂(glauberChainLaw Q n κ (Measure.dirac σ₀)) -
            (1 / (Q : ℝ) +
              (1 - ((κ * Q - n : ℕ) : ℝ) /
                ((n : ℝ) * (1 + ((κ * Q - n : ℕ) : ℝ)))) ^ t * (1 - 1 / (Q : ℝ)))| ≤
            C / (n : ℝ) := by
  have hQ_pos : 0 < Q := by omega
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  refine ⟨ρ / (1 - ρ), by positivity, ⌈(2 * (Q : ℝ) + 2) / (ρ * (1 - ρ))⌉₊ + 2, fun κ hκ ↦ ?_⟩
  intro n σ₀ hbal t u
  obtain ⟨hn_pos, hn2Q, hn_lt, _, _, _, hN_le_2Dn, h1mr_nn, _, _, _, hinv_Nm⟩ :=
    lower_param_bounds hQ hρ0 hρ1 hκ
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let N : ℕ := κ * Q
  let D : ℝ := 1 + ((N - n : ℕ) : ℝ)
  let r : ℝ := ((N - n : ℕ) : ℝ) / ((n : ℝ) * D)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hNm_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn_lt)
  have hu_pos : (0 : ℝ) < (loadCount σ₀.1 u : ℝ) :=
    lt_of_lt_of_le (by positivity) (balanced_count_ge_half hQ_pos hn2Q hbal u)
  let μ := glauberChainLaw Q n κ (Measure.dirac σ₀)
  let E : ℕ → ℝ := fun k ↦ ∫ ω, normLoadMatrix σ₀ (ω k) u u ∂μ
  let err : ℕ → ℝ := fun k ↦ (E k - 1 / (Q : ℝ)) - (1 - r) ^ k * (1 - 1 / (Q : ℝ))
  have hL_bound : ∀ k : ℕ,
      |(∫ ω, (loadCount (ω k).1 u : ℝ) ∂μ) - (n : ℝ) / (Q : ℝ)| ≤ 1 := fun k ↦ by
    rw [integral_glauber_loadCount_eq_load σ₀ k u,
      load_coord_mean_eq hn_pos (toLoad σ₀) k u, toLoad_apply, abs_mul, abs_pow]
    let s : ℝ := ((N : ℕ) : ℝ) / (D * (n : ℝ))
    have hs0 : 0 ≤ s := by dsimp only [s]; positivity
    have hs2 : s ≤ 2 := by dsimp only [s]; rw [div_le_iff₀ (mul_pos hD_pos hn_pos_r)]; linarith
    have hpow : |1 - s| ^ k ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
    calc |1 - s| ^ k * |(loadCount σ₀.1 u : ℝ) - (n : ℝ) / (Q : ℝ)|
        ≤ 1 * 1 := mul_le_mul hpow (balanced_count_sub_le_one hn_pos hQ_pos hbal u)
          (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hrec : ∀ k : ℕ,
      err (k + 1) = (1 - r) * err k +
        ((n : ℝ) / (Q : ℝ) - ∫ ω, (loadCount (ω k).1 u : ℝ) ∂μ) / ((n : ℝ) * D) := fun k ↦ by
    have hstep_pt : ∀ σ : ConfigSpace Q n κ,
        ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' * normLoadMatrix σ₀ σ' u u =
          (1 - r) * normLoadMatrix σ₀ σ u u +
            ((κ : ℝ) - (loadCount σ.1 u : ℝ)) / ((n : ℝ) * D) := fun σ ↦ by
      have hst := isStochasticMatrix_glauberMatrix Q n κ
      have hdiff : (∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' *
          normLoadMatrix σ₀ σ' u u) - normLoadMatrix σ₀ σ u u =
          (∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' *
            ((loadMatrixCount σ₀ σ' u u : ℝ) - (loadMatrixCount σ₀ σ u u : ℝ))) /
            (loadCount σ₀.1 u : ℝ) := by
        calc (∑ σ', glauberMatrix Q n κ σ σ' * normLoadMatrix σ₀ σ' u u) -
              normLoadMatrix σ₀ σ u u
            = (∑ σ', glauberMatrix Q n κ σ σ' * normLoadMatrix σ₀ σ' u u) -
                (∑ σ', glauberMatrix Q n κ σ σ') * normLoadMatrix σ₀ σ u u := by
                  rw [hst.row_sum σ, one_mul]
          _ = (∑ σ', glauberMatrix Q n κ σ σ' *
                ((loadMatrixCount σ₀ σ' u u : ℝ) - (loadMatrixCount σ₀ σ u u : ℝ))) /
                (loadCount σ₀.1 u : ℝ) := by
                  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
                  exact Finset.sum_congr rfl fun _ _ ↦ by
                    rw [normLoadMatrix_def, normLoadMatrix_def]; ring
      rw [glauber_loadMatrix_one_step_mean hn_pos σ₀ σ u u, Nat.cast_sub (σ.2 u)] at hdiff
      have halg : (((loadCount σ₀.1 u : ℝ) / (n : ℝ)) * (((κ : ℝ) - (loadCount σ.1 u : ℝ)) / D) -
          ((loadMatrixCount σ₀ σ u u : ℝ) / (n : ℝ)) * (((N - n : ℕ) : ℝ) / D)) /
            (loadCount σ₀.1 u : ℝ) =
          ((κ : ℝ) - (loadCount σ.1 u : ℝ)) / ((n : ℝ) * D) - r * normLoadMatrix σ₀ σ u u := by
        rw [normLoadMatrix_def]; dsimp only [r]
        field_simp [hu_pos.ne', hn_pos_r.ne', hD_pos.ne']
      linarith
    have hEk1 : E (k + 1) = (1 - r) * E k +
        ((κ : ℝ) - ∫ ω, (loadCount (ω k).1 u : ℝ) ∂μ) / ((n : ℝ) * D) := by
      have hintE : Integrable (fun ω ↦ (1 - r) * normLoadMatrix σ₀ (ω k) u u) μ :=
        (integrable_eval_glauberChainLaw (Measure.dirac σ₀) k
          (fun σ ↦ normLoadMatrix σ₀ σ u u)).const_mul _
      have hintL : Integrable (fun ω ↦ (loadCount (ω k).1 u : ℝ)) μ :=
        integrable_eval_glauberChainLaw (Measure.dirac σ₀) k (fun σ ↦ (loadCount σ.1 u : ℝ))
      have hintR : Integrable (fun ω ↦ ((κ : ℝ) - (loadCount (ω k).1 u : ℝ)) / ((n : ℝ) * D)) μ :=
        ((integrable_const _).sub hintL).div_const _
      calc E (k + 1)
          = ∫ ω, μ[fun ω' ↦ normLoadMatrix σ₀ (ω' (k + 1)) u u | Filtration.piLE k] ω ∂μ :=
            (integral_condExp (Filtration.piLE.le k)).symm
        _ = ∫ ω, (∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ (ω k) σ' *
              normLoadMatrix σ₀ σ' u u) ∂μ :=
            integral_congr_ae (condExp_eval_succ_glauberChainLaw (Measure.dirac σ₀) k
              (fun σ ↦ normLoadMatrix σ₀ σ u u))
        _ = ∫ ω, ((1 - r) * normLoadMatrix σ₀ (ω k) u u +
              ((κ : ℝ) - (loadCount (ω k).1 u : ℝ)) / ((n : ℝ) * D)) ∂μ :=
            integral_congr_ae (Eventually.of_forall fun ω ↦ hstep_pt (ω k))
        _ = (1 - r) * E k +
              ((κ : ℝ) - ∫ ω, (loadCount (ω k).1 u : ℝ) ∂μ) / ((n : ℝ) * D) := by
            rw [integral_add hintE hintR, integral_const_mul, integral_div,
              integral_sub (integrable_const _) hintL, integral_const, probReal_univ, one_smul]
    have hrQ : r / (Q : ℝ) = ((κ : ℝ) - (n : ℝ) / (Q : ℝ)) / ((n : ℝ) * D) := by
      have hNm_cast : ((N - n : ℕ) : ℝ) = (κ : ℝ) * (Q : ℝ) - (n : ℝ) := by
        rw [Nat.cast_sub (show n ≤ N from hn_lt.le), show (N : ℝ) = (κ : ℝ) * (Q : ℝ) by
          dsimp only [N]; push_cast; ring]
      dsimp only [r]; rw [hNm_cast]; field_simp [hQr.ne', hn_pos_r.ne', hD_pos.ne']
    have hident : ((κ : ℝ) - ∫ ω, (loadCount (ω k).1 u : ℝ) ∂μ) / ((n : ℝ) * D) - r / (Q : ℝ) =
        ((n : ℝ) / (Q : ℝ) - ∫ ω, (loadCount (ω k).1 u : ℝ) ∂μ) / ((n : ℝ) * D) := by
      rw [hrQ]; ring
    dsimp only [err]; rw [hEk1, pow_succ']
    calc (1 - r) * E k +
            ((κ : ℝ) - ∫ ω, (loadCount (ω k).1 u : ℝ) ∂μ) / ((n : ℝ) * D) - 1 / (Q : ℝ) -
            (1 - r) * (1 - r) ^ k * (1 - 1 / (Q : ℝ))
        = (1 - r) * (E k - 1 / (Q : ℝ) - (1 - r) ^ k * (1 - 1 / (Q : ℝ))) +
            (((κ : ℝ) - ∫ ω, (loadCount (ω k).1 u : ℝ) ∂μ) / ((n : ℝ) * D) - r / (Q : ℝ)) := by
              ring
      _ = _ := by rw [hident]
  have herr_le : ∀ k : ℕ, |err k| ≤ 1 / ((N - n : ℕ) : ℝ) := fun k ↦ by
    induction k with
    | zero =>
      have hE0 : E 0 = 1 := by
        dsimp only [E]
        rw [integral_glauber_eval_zero_dirac σ₀ (fun σ ↦ normLoadMatrix σ₀ σ u u),
          normLoadMatrix_def, loadMatrixCount_self, ite_eq_left rfl, div_self hu_pos.ne']
      dsimp only [err]; rw [hE0, pow_zero, one_mul, sub_self, abs_zero]; positivity
    | succ k ih =>
      rw [hrec k]
      have hterm2 : |((n : ℝ) / (Q : ℝ) - ∫ ω, (loadCount (ω k).1 u : ℝ) ∂μ) / ((n : ℝ) * D)| ≤
          1 / ((n : ℝ) * D) := by
        rw [abs_div, abs_of_pos (mul_pos hn_pos_r hD_pos), abs_sub_comm]
        exact div_le_div_of_nonneg_right (hL_bound k) (mul_pos hn_pos_r hD_pos).le
      have hfix : (1 - r) * (1 / ((N - n : ℕ) : ℝ)) + 1 / ((n : ℝ) * D) =
          1 / ((N - n : ℕ) : ℝ) := by
        dsimp only [r]; field_simp [hNm_pos.ne', hn_pos_r.ne', hD_pos.ne']; ring
      have htri := abs_add_le ((1 - r) * err k)
        (((n : ℝ) / (Q : ℝ) - ∫ ω, (loadCount (ω k).1 u : ℝ) ∂μ) / ((n : ℝ) * D))
      rw [abs_mul, abs_of_nonneg h1mr_nn] at htri
      calc _ ≤ (1 - r) * |err k| +
              |((n : ℝ) / (Q : ℝ) - ∫ ω, (loadCount (ω k).1 u : ℝ) ∂μ) / ((n : ℝ) * D)| := htri
        _ ≤ (1 - r) * (1 / ((N - n : ℕ) : ℝ)) + 1 / ((n : ℝ) * D) :=
            add_le_add (mul_le_mul_of_nonneg_left ih h1mr_nn) hterm2
        _ = 1 / ((N - n : ℕ) : ℝ) := hfix
  rw [show ∫ ω, normLoadMatrix σ₀ (ω t) u u ∂(glauberChainLaw Q n κ (Measure.dirac σ₀)) -
        (1 / (Q : ℝ) + (1 - ((κ * Q - n : ℕ) : ℝ) /
          ((n : ℝ) * (1 + ((κ * Q - n : ℕ) : ℝ)))) ^ t * (1 - 1 / (Q : ℝ))) = err t by
      dsimp only [err, E, r, D, N]; ring]
  exact (herr_le t).trans hinv_Nm

/-! ### 6. Decay Estimate at Cutoff Window and Theorem `Thm:lower` -/

private lemma one_sub_r_pow_cutoff_ge {N n : ℕ} {α : ℝ} (hn16 : 16 ≤ n)
    (hα : 0 < α) (hαn : Real.exp (2 * α) ≤ (n : ℝ)) :
    let r : ℝ := ((N - n : ℕ) : ℝ) / ((n : ℝ) * (1 + ((N - n : ℕ) : ℝ)))
    (1 / 2 : ℝ) * Real.exp α / Real.sqrt (n : ℝ) ≤
      (1 - r) ^ (glauberCutoffTime n - ⌊α * (n : ℝ)⌋₊) := by
  intro r
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn16_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hD_pos : (0 : ℝ) < 1 + ((N - n : ℕ) : ℝ) := by positivity
  have hr_lt : r < 1 / (n : ℝ) := by
    dsimp only [r]; rw [div_lt_div_iff₀ (mul_pos hn_pos hD_pos) hn_pos]; nlinarith
  have h1mr_pos : 0 < 1 - r := by linarith [(div_lt_one hn_pos).mpr (by linarith : (1 : ℝ) < n)]
  have hden : 0 < (n : ℝ) - 1 := by linarith
  have hlog_ge : -1 / ((n : ℝ) - 1) ≤ Real.log (1 - r) := by
    have h2 : -1 / ((n : ℝ) - 1) ≤ 1 - (1 - r)⁻¹ := by
      rw [show 1 - (1 - r)⁻¹ = -r / (1 - r) by field_simp [h1mr_pos.ne']; ring,
        neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ h1mr_pos hden]
      linarith [(lt_div_iff₀ hn_pos).mp hr_lt]
    exact h2.trans (Real.one_sub_inv_le_log_of_pos h1mr_pos)
  have hlog_ge_2α : 2 * α ≤ Real.log (n : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (2 * α)) hαn
  have hfloor_le : ⌊α * (n : ℝ)⌋₊ ≤ glauberCutoffTime n := by
    rw [glauberCutoffTime_def]; exact (Nat.floor_le_ceil _).trans (Nat.ceil_mono (by nlinarith))
  let T : ℕ := glauberCutoffTime n - ⌊α * (n : ℝ)⌋₊
  have hT_le : (T : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) - α * (n : ℝ) + 2 := by
    rw [Nat.cast_sub hfloor_le, glauberCutoffTime_def]
    linarith [Nat.ceil_lt_add_one (by nlinarith : 0 ≤ (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)),
      Nat.lt_floor_add_one (α * (n : ℝ))]
  have hlog_le_sqrt : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
    rw [Real.log_sqrt hn_pos.le] at h1; linarith
  have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have herr_half : ((1 / 2 : ℝ) * Real.log (n : ℝ) + 2) / ((n : ℝ) - 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hden two_pos]; have := Real.sq_sqrt hn_pos.le; nlinarith
  have hexp_arg : α - (1 / 2 : ℝ) * Real.log (n : ℝ) - 1 / 2 ≤ (T : ℝ) * Real.log (1 - r) := by
    have h1 : -((T : ℝ) / ((n : ℝ) - 1)) ≤ (T : ℝ) * Real.log (1 - r) :=
      (show -((T : ℝ) / ((n : ℝ) - 1)) = (T : ℝ) * (-1 / ((n : ℝ) - 1)) by ring).trans_le
        (mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg T))
    have h2 : -(((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) - α * (n : ℝ) + 2) / ((n : ℝ) - 1)) ≤
        -((T : ℝ) / ((n : ℝ) - 1)) := neg_le_neg (div_le_div_of_nonneg_right hT_le hden.le)
    have h3 : -(((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) - α * (n : ℝ) + 2) / ((n : ℝ) - 1)) =
        α - (1 / 2 : ℝ) * Real.log (n : ℝ) -
          ((1 / 2 : ℝ) * Real.log (n : ℝ) - α + 2) / ((n : ℝ) - 1) := by
      field_simp [hden.ne']; ring
    have h4 : ((1 / 2 : ℝ) * Real.log (n : ℝ) - α + 2) / ((n : ℝ) - 1) ≤
        ((1 / 2 : ℝ) * Real.log (n : ℝ) + 2) / ((n : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith) hden.le
    linarith
  have hrhs_eq : Real.exp (α - (1 / 2 : ℝ) * Real.log (n : ℝ) - 1 / 2) =
      Real.exp (-1 / 2) * Real.exp α / Real.sqrt (n : ℝ) := by
    have hsqrt_exp : Real.exp ((1 / 2 : ℝ) * Real.log (n : ℝ)) = Real.sqrt (n : ℝ) := by
      rw [show (1 / 2 : ℝ) * Real.log (n : ℝ) = Real.log (Real.sqrt (n : ℝ)) by
        rw [Real.log_sqrt hn_pos.le]; ring, Real.exp_log (Real.sqrt_pos.mpr hn_pos)]
    rw [show α - (1 / 2 : ℝ) * Real.log (n : ℝ) - 1 / 2 =
        (-1 / 2) + α - (1 / 2 : ℝ) * Real.log (n : ℝ) by ring,
      Real.exp_sub, Real.exp_add, hsqrt_exp]
  rw [show (1 - r) ^ T = Real.exp ((T : ℝ) * Real.log (1 - r)) by
    rw [Real.exp_nat_mul, Real.exp_log h1mr_pos]]
  calc (1 / 2 : ℝ) * Real.exp α / Real.sqrt (n : ℝ)
      ≤ Real.exp (-1 / 2) * Real.exp α / Real.sqrt (n : ℝ) := by
        gcongr; linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    _ = Real.exp (α - (1 / 2 : ℝ) * Real.log (n : ℝ) - 1 / 2) := hrhs_eq.symm
    _ ≤ Real.exp ((T : ℝ) * Real.log (1 - r)) := Real.exp_le_exp.mpr hexp_arg

private lemma chebyshev_sum_le {S : Type*} [Fintype S] {w g : S → ℝ} {c t V : ℝ}
    (hw : ∀ σ, 0 ≤ w σ) (ht : 0 < t) (hV : ∑ σ : S, w σ * (g σ - c) ^ 2 ≤ V)
    (A : Finset S) (hA : ∀ σ ∈ A, t ≤ |g σ - c|) :
    ∑ σ ∈ A, w σ ≤ V / t ^ 2 := by
  refine (le_div_iff₀' (sq_pos_of_pos ht)).mpr ?_
  rw [Finset.mul_sum]
  calc ∑ σ ∈ A, t ^ 2 * w σ
      ≤ ∑ σ ∈ A, w σ * (g σ - c) ^ 2 := Finset.sum_le_sum fun σ hσ ↦ by
          rw [mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (hw σ)
          rw [← sq_abs (g σ - c)]; exact sq_le_sq' (by linarith [abs_nonneg (g σ - c)]) (hA σ hσ)
    _ ≤ ∑ σ : S, w σ * (g σ - c) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun σ ↦ mul_nonneg (hw σ) (sq_nonneg _)
    _ ≤ V := hV

/-- Lower window bound for Theorem `\label{Thm:lower}`: for all $Q \ge 2$ and $0 < \rho < 1$,
there exists $C > 0$ such that for every $\alpha > 0$ and all sufficiently large $\kappa$,
$D_{\mathrm{TV}}(t_n - \lfloor \alpha n \rfloor) \ge 1 - C e^{-2\alpha}$. -/
theorem glauberMaxTvDist_lower_window_bound {Q : ℕ} {ρ : ℝ}
    (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∀ α > 0, ∃ κ₀ : ℕ, ∀ κ ≥ κ₀,
      let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
      1 - C * Real.exp (-2 * α) ≤
        glauberMaxTvDist Q n κ (glauberCutoffTime n - ⌊α * (n : ℝ)⌋₊) := by
  have hQ_pos : 0 < Q := by omega
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have h1mQ_pos : 0 < 1 - 1 / (Q : ℝ) := by
    linarith [div_le_div_of_nonneg_left one_pos.le two_pos (by exact_mod_cast hQ : (2 : ℝ) ≤ Q)]
  obtain ⟨C₁, hC₁, κ₁, hvar_t⟩ := sum_normLoadMatrix_var_le hQ hρ0 hρ1
  obtain ⟨C₂, _, κ₂, hvar_s⟩ := normLoadMatrix_stationary_var_le hQ hρ0 hρ1
  obtain ⟨C₃, hC₃, κ₃, hmean⟩ := normLoadMatrix_diag_mean_approx hQ hρ0 hρ1
  let C_v : ℝ := max C₁ C₂
  have hCv_pos : 0 < C_v := lt_of_lt_of_le hC₁ (le_max_left _ _)
  let C : ℝ := 128 * C_v / (1 - 1 / (Q : ℝ)) ^ 2
  refine ⟨C, by positivity, fun α hα ↦ ?_⟩
  let R : ℝ := (1 / 8 : ℝ) * (1 - 1 / (Q : ℝ)) * Real.exp α
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let M : ℝ := max 16 (max (Real.exp (2 * α)) ((C₃ / (2 * R)) ^ 2))
  let κ₀ : ℕ := max (max (max κ₁ κ₂) κ₃)
    (max (⌈(2 * (Q : ℝ) + 2) / (ρ * (1 - ρ))⌉₊ + 2) (⌈(M + 1) / (ρ * (Q : ℝ))⌉₊ + 1))
  refine ⟨κ₀, fun κ hκ ↦ ?_⟩
  intro n
  have ⟨hκ1, hκ2, hκ3, hκp, hκM⟩ : κ₁ ≤ κ ∧ κ₂ ≤ κ ∧ κ₃ ≤ κ ∧
      ⌈(2 * (Q : ℝ) + 2) / (ρ * (1 - ρ))⌉₊ + 2 ≤ κ ∧
      ⌈(M + 1) / (ρ * (Q : ℝ))⌉₊ + 1 ≤ κ := by omega
  obtain ⟨hn_pos, _, hn_lt, _, _, _, _, _, _, _, _, _⟩ := lower_param_bounds hQ hρ0 hρ1 hκp
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos_r
  have hn_ge_M : M ≤ (n : ℝ) := by
    have h1 : (M + 1) / (ρ * (Q : ℝ)) ≤ (κ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 1) hκM)
    have h2 : M + 1 ≤ ρ * ((κ * Q : ℕ) : ℝ) := by
      have := (div_le_iff₀ (mul_pos hρ0 hQr)).mp h1; push_cast; linarith
    linarith [Nat.lt_floor_add_one (ρ * ((κ * Q : ℕ) : ℝ))]
  have hn16 : 16 ≤ n := by exact_mod_cast (le_trans (le_max_left _ _) hn_ge_M : (16 : ℝ) ≤ (n : ℝ))
  have hαn : Real.exp (2 * α) ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge_M
  have hC3_le : C₃ / (n : ℝ) ≤ 2 * R / Real.sqrt (n : ℝ) := by
    have hsqrt_ge : C₃ / (2 * R) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (show 0 ≤ C₃ / (2 * R) by positivity)]
      exact Real.sqrt_le_sqrt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge_M)
    rw [div_le_div_iff₀ hn_pos_r hsqrt_pos]
    have hmul : C₃ ≤ (2 * R) * Real.sqrt (n : ℝ) := by
      linarith [(div_le_iff₀ (show 0 < 2 * R by positivity)).mp hsqrt_ge]
    calc C₃ * Real.sqrt (n : ℝ) ≤ ((2 * R) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right hmul hsqrt_pos.le
      _ = 2 * R * (n : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hn_pos_r.le]
  obtain ⟨σ₀, hbal⟩ := exists_balanced_config hQ_pos hn_pos hn_lt.le
  let u : Fin Q := ⟨0, hQ_pos⟩
  let T : ℕ := glauberCutoffTime n - ⌊α * (n : ℝ)⌋₊
  let μ := glauberChainLaw Q n κ (Measure.dirac σ₀)
  let mT : ℝ := ∫ ω, normLoadMatrix σ₀ (ω T) u u ∂μ
  let pT : ConfigSpace Q n κ → ℝ := (glauberMatrix Q n κ ^ T) σ₀
  have hpow_ge := one_sub_r_pow_cutoff_ge (N := κ * Q) hn16 hα hαn
  dsimp only at hpow_ge
  have hmT_ge : 1 / (Q : ℝ) + 2 * R / Real.sqrt (n : ℝ) ≤ mT := by
    have happrox : -(C₃ / (n : ℝ)) ≤ mT - (1 / (Q : ℝ) +
        (1 - ((κ * Q - n : ℕ) : ℝ) / ((n : ℝ) * (1 + ((κ * Q - n : ℕ) : ℝ)))) ^ T *
          (1 - 1 / (Q : ℝ))) := (abs_le.mp (hmean κ hκ3 σ₀ hbal T u)).1
    have h1 : (1 / 2 : ℝ) * Real.exp α / Real.sqrt (n : ℝ) * (1 - 1 / (Q : ℝ)) =
        2 * (2 * R / Real.sqrt (n : ℝ)) := by dsimp only [R]; ring
    have h2 : (1 / 2 : ℝ) * Real.exp α / Real.sqrt (n : ℝ) * (1 - 1 / (Q : ℝ)) ≤
        (1 - ((κ * Q - n : ℕ) : ℝ) / ((n : ℝ) * (1 + ((κ * Q - n : ℕ) : ℝ)))) ^ T *
          (1 - 1 / (Q : ℝ)) := mul_le_mul_of_nonneg_right hpow_ge h1mQ_pos.le
    linarith
  have hpT_nn : ∀ σ : ConfigSpace Q n κ, 0 ≤ pT σ :=
    fun σ ↦ ((isStochasticMatrix_glauberMatrix Q n κ).pow T).nonneg σ₀ σ
  have hpT_sum : ∑ σ : ConfigSpace Q n κ, pT σ = 1 :=
    ((isStochasticMatrix_glauberMatrix Q n κ).pow T).row_sum σ₀
  have hvar_T : ∑ σ : ConfigSpace Q n κ, pT σ * (normLoadMatrix σ₀ σ u u - mT) ^ 2 ≤
      C_v / (n : ℝ) := by
    have hsingle : ∫ ω, (normLoadMatrix σ₀ (ω T) u u - mT) ^ 2 ∂μ ≤
        ∑ w : Fin Q, ∫ ω, (normLoadMatrix σ₀ (ω T) w u -
          ∫ ω', normLoadMatrix σ₀ (ω' T) w u ∂μ) ^ 2 ∂μ :=
      Finset.single_le_sum (f := fun w : Fin Q ↦ ∫ ω, (normLoadMatrix σ₀ (ω T) w u -
          ∫ ω', normLoadMatrix σ₀ (ω' T) w u ∂μ) ^ 2 ∂μ)
        (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ u)
    rw [← integral_glauber_eval_dirac σ₀ T (fun σ ↦ (normLoadMatrix σ₀ σ u u - mT) ^ 2)]
    exact hsingle.trans ((hvar_t κ hκ1 σ₀ hbal T u).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hn_pos_r.le))
  have hvar_S : ∑ σ : ConfigSpace Q n κ, gibbsDist σ *
      (normLoadMatrix σ₀ σ u u - 1 / (Q : ℝ)) ^ 2 ≤ C_v / (n : ℝ) :=
    (hvar_s κ hκ2 σ₀ hbal u u).trans (div_le_div_of_nonneg_right (le_max_right _ _) hn_pos_r.le)
  classical
  let A : Finset (ConfigSpace Q n κ) :=
    Finset.univ.filter fun σ : ConfigSpace Q n κ ↦
      1 / (Q : ℝ) + R / Real.sqrt (n : ℝ) ≤ normLoadMatrix σ₀ σ u u
  have hratio : (C_v / (n : ℝ)) / (R / Real.sqrt (n : ℝ)) ^ 2 = C_v / R ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn_pos_r.le]; field_simp [hn_pos_r.ne', hR_pos.ne']
  have hcheb_S : ∑ σ ∈ A, gibbsDist σ ≤ C_v / R ^ 2 := by
    rw [← hratio]
    refine chebyshev_sum_le (fun σ ↦ (gibbsDist_pos σ).le) (div_pos hR_pos hsqrt_pos) hvar_S A
      fun σ hσ ↦ (by linarith [(Finset.mem_filter.mp hσ).2] :
        R / Real.sqrt (n : ℝ) ≤ normLoadMatrix σ₀ σ u u - 1 / (Q : ℝ)).trans (le_abs_self _)
  have hcheb_T : ∑ σ ∈ Aᶜ, pT σ ≤ C_v / R ^ 2 := by
    rw [← hratio]
    refine chebyshev_sum_le hpT_nn (div_pos hR_pos hsqrt_pos) hvar_T Aᶜ fun σ hσ ↦ ?_
    have hlt' : normLoadMatrix σ₀ σ u u < 1 / (Q : ℝ) + R / Real.sqrt (n : ℝ) := by
      simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using
        Finset.mem_compl.mp hσ
    have h2R : 2 * R / Real.sqrt (n : ℝ) = R / Real.sqrt (n : ℝ) + R / Real.sqrt (n : ℝ) := by ring
    rw [abs_sub_comm]; exact (by linarith : R / Real.sqrt (n : ℝ) ≤ mT - _).trans (le_abs_self _)
  have htv_ge : (∑ σ ∈ A, pT σ) - (∑ σ ∈ A, gibbsDist σ) ≤ glauberMaxTvDist Q n κ T := by
    have hsum_eq : ∑ σ : ConfigSpace Q n κ, pT σ = ∑ σ : ConfigSpace Q n κ, gibbsDist σ := by
      rw [hpT_sum, (isProbDist_gibbsDist hn_lt.le).2]
    have h1 : (∑ σ ∈ A, pT σ) - (∑ σ ∈ A, gibbsDist σ) ≤ tvDistVec pT gibbsDist := by
      rw [← Finset.sum_sub_distrib]
      exact (le_abs_self _).trans (abs_sum_sub_le_tvDistVec hsum_eq A)
    have hdirac : Pi.single σ₀ (1 : ℝ) ᵥ* glauberMatrix Q n κ ^ T = pT := by
      ext σ; simp [pT, Matrix.vecMul, dotProduct, Pi.single_apply]
    exact h1.trans (by
      rw [glauberMaxTvDist_def, ← hdirac]
      exact Matrix.tvDistVec_vecMul_pow_le_maxTvDist _ _ _ (isProbDist_pi_single σ₀))
  have hpT_A : ∑ σ ∈ A, pT σ = 1 - ∑ σ ∈ Aᶜ, pT σ := by
    linarith [Finset.sum_add_sum_compl A pT, hpT_sum]
  have hconst_eq : 2 * (C_v / R ^ 2) = C * Real.exp (-2 * α) := by
    dsimp only [C, R]
    rw [mul_pow, mul_pow, show Real.exp (-2 * α) = (Real.exp α ^ 2)⁻¹ by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring]
    field_simp [h1mQ_pos.ne', (Real.exp_pos α).ne']; ring
  linarith

private lemma glauberMaxTvDist_le_one {Q n κ : ℕ} (h : n ≤ κ * Q) (t : ℕ) :
    glauberMaxTvDist Q n κ t ≤ 1 := by
  rw [glauberMaxTvDist_def]
  refine Matrix.maxTvDist_le_of_forall zero_le_one fun ν hν ↦ ?_
  have hst := (isStochasticMatrix_glauberMatrix Q n κ).pow t
  refine tvDistVec_le_one ⟨fun σ' ↦ Finset.sum_nonneg fun σ _ ↦
      mul_nonneg (hν.nonneg σ) (hst.nonneg σ σ'), ?_⟩ (isProbDist_gibbsDist h)
  simp only [Matrix.vecMul, dotProduct]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hst.row_sum, mul_one]; exact hν.sum_eq_one

/-- Theorem `\label{Thm:lower}`: for fixed $Q \ge 2$ and $\rho \in (0, 1)$, letting $N = \kappa Q$,
$n = \lfloor \rho N \rfloor$, and $t_n = \lceil \frac{1}{2} n \log n \rceil$, the total variation
distance of the Glauber congestion dynamics satisfies
$\lim_{\alpha \to \infty} \liminf_{\kappa \to \infty} D_{\mathrm{TV}}(t_n - \lfloor \alpha n
\rfloor) = 1$. -/
theorem tendsto_liminf_glauberMaxTvDist_lower {Q : ℕ} {ρ : ℝ}
    (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto
      (fun α : ℝ ↦
        Filter.liminf
          (fun κ : ℕ ↦
            let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
            glauberMaxTvDist Q n κ (glauberCutoffTime n - ⌊α * (n : ℝ)⌋₊))
          atTop)
      atTop (𝓝 (1 : ℝ)) := by
  obtain ⟨C, _, hbound⟩ := glauberMaxTvDist_lower_window_bound hQ hρ0 hρ1
  have hlow_tend : Tendsto (fun α : ℝ ↦ 1 - C * Real.exp (-2 * α)) atTop (𝓝 (1 : ℝ)) := by
    have hexp : Tendsto (fun α : ℝ ↦ Real.exp (-2 * α)) atTop (𝓝 (0 : ℝ)) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hexp.const_mul C)
  have hle_one : ∀ (α : ℝ) (κ : ℕ),
      glauberMaxTvDist Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ
        (glauberCutoffTime ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ -
          ⌊α * (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ)⌋₊) ≤ 1 := fun α κ ↦
    glauberMaxTvDist_le_one (Nat.floor_le_of_le
      ((mul_le_mul_of_nonneg_right hρ1.le (Nat.cast_nonneg _)).trans_eq (one_mul _))) _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds ?_ ?_
  · refine (eventually_gt_atTop (0 : ℝ)).mono fun α hα ↦ ?_
    obtain ⟨κ₀, hκ₀⟩ := hbound α hα
    refine Filter.le_liminf_of_le ?_ (eventually_atTop.mpr ⟨κ₀, fun κ hκ ↦ hκ₀ κ hκ⟩)
    exact ⟨1, fun a ha ↦ let ⟨κ, hκ⟩ := (eventually_map.mp ha).exists; hκ.trans (hle_one α κ)⟩
  · exact Eventually.of_forall fun α ↦ Filter.liminf_le_of_le
      (Filter.isBoundedUnder_of ⟨0, fun κ ↦ Matrix.maxTvDist_nonneg _ _ _⟩)
      fun b hb ↦ let ⟨κ, hκ⟩ := hb.exists; hκ.trans (hle_one α κ)

end Papers.arxiv_2502_06071
