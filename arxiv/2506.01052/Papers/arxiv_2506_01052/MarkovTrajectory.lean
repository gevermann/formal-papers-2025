module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Cheng Lee, Francesco Orabona, "A Robust
   $\widetilde{\mathcal{O}}(1/\sqrt{T})$ Rate for Unprojected TD Learning with Linear Function
   Approximation", arXiv:2506.01052 (v3), https://arxiv.org/abs/2506.01052v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01052.BasicProperties
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Kernel.Matrix.Basic

/-!
# Markov Trajectory Measure, Prefix Filtration, Martingale Difference, and Mixing Bounds

Constructs the canonical trajectory probability measure $\mathbb{P}_{s_0}$ on `ℕ → S` induced by
a stationary policy $\mu$ via `TauCeti.Probability.markovChainLaw` and formalizes the trajectory
value representation, stochastic update decomposition, multi-step conditional expectation mixing
bound, and conditional bias Lipschitz bound of Lee and Orabona (`arXiv:2506.01052v3`, `arxiv.tex`):
* Trajectory representation of the policy value function
  $V^\mu(s_0) = \mathbb{E}_{s_0}[\sum_{t=0}^\infty \gamma^t r_t]$ (`arxiv.tex`, §3.1).
* The natural prefix filtration $\mathcal{F}_{m-1} = \sigma(s_0, \dots, s_m)$ and explicit
  one-step and multi-step conditional expectation formulas along finite-state Markov trajectories.
* The update decomposition $\theta_{k+1} = \theta_k + \eta_k(\xi_k + b_k + \bar{g}(\theta_k))$
  and zero-expectation martingale-difference property
  $\mathbb{E}[\sum_{k=0}^{t-1} \eta_k \langle \xi_k, \theta_k - \theta^* \rangle] = 0$
  (`arxiv.tex`, §5).
* Multi-step geometric total-variation conditional expectation bound with tight factor $2$
  (`arxiv.tex`, §5 / `\label{lem:go_back}`, App. D / `\label{sec:proof_lem_total_variation}`).
* Local Lipschitz bound on the conditional scalar bias $\Xi(\theta, Z_t)$
  (`arxiv.tex`, §5 / `\label{lem:lipschitz_TD}`, App. D / `\label{sec:proof_lem_total_variation}`).

## Main declarations

* `stochasticKernel`, `trajMeasure`, `trajPrefix`, `trajFiltration`,
  `condExp_comp_trajPrefix_succ`, `condExp_comp_trajPrefix_add_succ`: canonical Markov trajectory
  law, prefix filtration, and conditional expectations on `ℕ → S`.
* `policyValue_eq_tsum_integral`, `policyValue_eq_integral_tsum`: trajectory expectation formulas
  for $V^\mu(s_0)$ (`arxiv.tex:326`).
* `condSemiGrad`, `tdMartingaleDiff`, `tdBiasVec`, `martingaleSum`, `tdIterate_succ_decomp`,
  `condExp_martingaleSum_succ`, `integral_martingaleSum_eq_zero`: martingale-difference and bias
  decomposition (`arxiv.tex`, §5).
* `norm_condSemiGrad_pow_sub_stationarySemiGrad_le`,
  `norm_condExp_tdSemiGrad_sub_stationarySemiGrad_ae_le`, `integral_delayed_bias_inner_le`:
  multi-step TV conditional expectation bounds.
* `abs_biasXi_sub_le`, `condExp_tdSemiGrad_eq_condSemiGrad`, `abs_condExp_biasXi_sub_ae_le`:
  conditional bias Lipschitz bounds.

## Source correspondence

`arxiv.tex` (`arXiv:2506.01052v3`):
* §3.1: `policyValue_eq_tsum_integral`, `policyValue_eq_integral_tsum`.
* §5: `tdIterate_succ_decomp`, `condExp_martingaleSum_succ`,
  `integral_martingaleSum_eq_zero`.
* §5 & App. D:
  `norm_condSemiGrad_pow_sub_stationarySemiGrad_le`,
  `norm_condExp_tdSemiGrad_sub_stationarySemiGrad_ae_le`, `integral_delayed_bias_inner_le`.
* §5 & App. D:
  `abs_biasXi_sub_le`, `abs_condExp_biasXi_sub_ae_le`.

## Source notes

See `Papers/arxiv_2506_01052/README.md`.
-/

public section

namespace Papers.arxiv_2506_01052

open scoped BigOperators Matrix InnerProductSpace ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Markov Trajectory Law and Finite-Prefix Conditional Expectation -/

section PrefixFiltration
variable {S : Type*}

/-- Non-dependent path extension $(w_0, \dots, w_n, s')$ avoiding dependent `Fin.snoc` motives. -/
private def snocPath {n : ℕ} (w : Fin (n + 1) → S) (s' : S) : Fin (n + 2) → S :=
  @Fin.snoc (n + 1) (fun _ ↦ S) w s'

/-- Prefix-index projection of `snocPath`. -/
private lemma snocPath_castSucc {n : ℕ} (w : Fin (n + 1) → S) (s' : S) (i : Fin (n + 1)) :
    snocPath w s' i.castSucc = w i :=
  @Fin.snoc_castSucc (n + 1) (fun _ ↦ S) s' w i

/-- Final-index projection of `snocPath`. -/
private lemma snocPath_last {n : ℕ} (w : Fin (n + 1) → S) (s' : S) :
    snocPath w s' (Fin.last (n + 1)) = s' :=
  @Fin.snoc_last (n + 1) (fun _ ↦ S) s' w

/-- Finite path prefix $(s_0, \dots, s_m)$ of length $m + 1$. -/
def trajPrefix (m : ℕ) (ω : ℕ → S) : Fin (m + 1) → S :=
  fun i ↦ ω i.1

/-- Coordinate evaluation of `trajPrefix`. -/
@[simp] lemma trajPrefix_apply (m : ℕ) (ω : ℕ → S) (i : Fin (m + 1)) :
    trajPrefix m ω i = ω i.1 := by delta trajPrefix; rfl

/-- Measurability of the finite prefix projection `trajPrefix m`. -/
lemma measurable_trajPrefix [MeasurableSpace S] (m : ℕ) :
    Measurable (trajPrefix m : (ℕ → S) → Fin (m + 1) → S) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

/-- Prefix $\sigma$-algebra $\sigma(s_0, \dots, s_m)$. -/
@[reducible]
def trajFiltration [MeasurableSpace S] (m : ℕ) : MeasurableSpace (ℕ → S) :=
  MeasurableSpace.comap (trajPrefix m) inferInstance

/-- `trajFiltration m` is coarser than the product $\sigma$-algebra on `ℕ → S`. -/
lemma trajFiltration_le (S : Type*) [MeasurableSpace S] (m : ℕ) :
    trajFiltration (S := S) m ≤ MeasurableSpace.pi :=
  (measurable_trajPrefix m).comap_le

/-- Monotonicity of `trajFiltration` in the time index. -/
lemma trajFiltration_mono [MeasurableSpace S] {m n : ℕ} (hmn : m ≤ n) :
    trajFiltration (S := S) m ≤ trajFiltration n := by
  have hfac : trajPrefix (S := S) m =
      (fun w : Fin (n + 1) → S ↦ fun i : Fin (m + 1) ↦ w ⟨i.1, by omega⟩) ∘ trajPrefix n := rfl
  rw [trajFiltration, trajFiltration, hfac, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, by omega⟩ : Fin (n + 1))).comap_le

/-- Path cylinder probability weight starting at $s_0$. -/
def prefixWeight [DecidableEq S] (P : Matrix S S ℝ) (s₀ : S) (m : ℕ) (w : Fin (m + 1) → S) : ℝ :=
  (if w 0 = s₀ then (1 : ℝ) else 0) * ∏ i : Fin m, P (w i.castSucc) (w i.succ)

/-- Unfolded formula for `prefixWeight`. -/
lemma prefixWeight_def [DecidableEq S] (P : Matrix S S ℝ) (s₀ : S) (m : ℕ)
    (w : Fin (m + 1) → S) :
    prefixWeight P s₀ m w =
      (if w 0 = s₀ then (1 : ℝ) else 0) * ∏ i : Fin m, P (w i.castSucc) (w i.succ) := by
  delta prefixWeight; rfl

/-- Nonnegativity of `prefixWeight` for a row-stochastic matrix. -/
lemma prefixWeight_nonneg [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (s₀ : S) (m : ℕ) (w : Fin (m + 1) → S) :
    0 ≤ prefixWeight P s₀ m w := by
  unfold prefixWeight
  refine mul_nonneg ?_ (prod_nonneg fun i _ ↦ hP.1 _ _)
  split_ifs <;> norm_num

/-- One-step recursion for `prefixWeight` under `Fin.snoc`. -/
lemma prefixWeight_snoc [DecidableEq S] (P : Matrix S S ℝ) (s₀ : S) (n : ℕ)
    (w : Fin (n + 1) → S) (s' : S) :
    prefixWeight P s₀ (n + 1) (Fin.snoc w s') = prefixWeight P s₀ n w * P (w (Fin.last n)) s' := by
  change prefixWeight P s₀ (n + 1) (snocPath w s') = prefixWeight P s₀ n w * P (w (Fin.last n)) s'
  unfold prefixWeight
  have h0 : snocPath w s' 0 = w 0 := snocPath_castSucc w s' 0
  have hlast : snocPath w s' (Fin.last n).castSucc = w (Fin.last n) :=
    snocPath_castSucc w s' (Fin.last n)
  have hsucc : snocPath w s' (Fin.last n).succ = s' := snocPath_last w s'
  have hcast : ∀ i : Fin n,
      P (snocPath w s' i.castSucc.castSucc) (snocPath w s' i.castSucc.succ) =
        P (w i.castSucc) (w i.succ) := by
    intro i
    have h1 : snocPath w s' i.castSucc.castSucc = w i.castSucc :=
      snocPath_castSucc w s' i.castSucc
    have h2 : snocPath w s' i.castSucc.succ = w i.succ := by
      have hs : i.castSucc.succ = i.succ.castSucc := rfl
      rw [hs, snocPath_castSucc]
    rw [h1, h2]
  rw [h0, Fin.prod_univ_castSucc]
  simp_rw [hcast]
  rw [hlast, hsucc, mul_assoc]

/-- Any function of `trajPrefix m` is `trajFiltration m`-strongly measurable. -/
lemma stronglyMeasurable_comp_trajPrefix [Finite S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {E : Type*} [NormedAddCommGroup E]
    (m : ℕ) (F : (Fin (m + 1) → S) → E) :
    StronglyMeasurable[trajFiltration m] (fun ω ↦ F (trajPrefix m ω)) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  have hF : StronglyMeasurable F := by
    have hsum : F = fun w ↦ ∑ a : Fin (m + 1) → S, Set.indicator {a} (fun _ ↦ F a) w := by
      ext w; simp
    rw [hsum]
    exact Finset.stronglyMeasurable_fun_sum univ fun a _ ↦
      StronglyMeasurable.indicator stronglyMeasurable_const (measurableSet_singleton a)
  exact hF.comp_measurable (comap_measurable (trajPrefix m))

end PrefixFiltration

section TrajectoryLaw
variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma isStochasticMatrix_pow {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (n : ℕ) :
    IsStochasticMatrix (P ^ n) := by
  induction n with
  | zero => simpa using (isStochasticMatrix_one : IsStochasticMatrix (1 : Matrix S S ℝ))
  | succ n ih => rw [pow_succ]; exact ih.mul hP

private noncomputable def toNNRealRowStochastic (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) :
    Matrix.rowStochastic ℝ≥0 S :=
  ⟨Matrix.of fun s s' ↦ ⟨P s s', hP.1 s s'⟩,
    (isStochasticMatrix_iff_mem_rowStochastic _).mp
      ⟨fun _ _ ↦ bot_le, fun s ↦ by
        apply NNReal.eq
        rw [NNReal.coe_sum, NNReal.coe_one]
        exact hP.2 s⟩⟩

/-- Markov kernel on $S$ induced by a row-stochastic matrix $P$. -/
noncomputable def stochasticKernel [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) : Kernel S S :=
  Matrix.rowStochastic.toKernel (toNNRealRowStochastic P hP)

/-- Markov kernel instance for `stochasticKernel P hP`. -/
instance [MeasurableSpace S] [DiscreteMeasurableSpace S] (P : Matrix S S ℝ)
    (hP : IsStochasticMatrix P) :
    IsMarkovKernel (stochasticKernel P hP) := by
  unfold stochasticKernel
  infer_instance

/-- Singleton transition measure of `stochasticKernel P hP`. -/
lemma stochasticKernel_apply_singleton [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) (s s' : S) :
    stochasticKernel P hP s {s'} = ENNReal.ofReal (P s s') := by
  unfold stochasticKernel
  rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.ofReal_eq_coe_nnreal (hP.1 s s')]
  rfl

/-- Canonical Markov chain trajectory measure $\mathbb{P}_{s_0}$ on `ℕ → S` starting at $s_0$. -/
noncomputable def trajMeasure [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) (s₀ : S) :
    Measure (ℕ → S) :=
  markovChainLaw (Measure.dirac s₀) (stochasticKernel P hP)

/-- Unfolded definition of `trajMeasure`. -/
lemma trajMeasure_def [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) (s₀ : S) :
    trajMeasure P hP s₀ = markovChainLaw (Measure.dirac s₀) (stochasticKernel P hP) := by
  delta trajMeasure; rfl

/-- Probability measure instance for `trajMeasure P hP s₀`. -/
instance [MeasurableSpace S] [DiscreteMeasurableSpace S] (P : Matrix S S ℝ)
    (hP : IsStochasticMatrix P) (s₀ : S) :
    IsProbabilityMeasure (trajMeasure P hP s₀) := by
  unfold trajMeasure
  infer_instance

/-- Cylinder probability of `{ω | trajPrefix m ω = w}` under `trajMeasure P hP s₀`. -/
lemma trajMeasure_setOf_trajPrefix_eq [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) (s₀ : S)
    (m : ℕ) (w : Fin (m + 1) → S) :
    trajMeasure P hP s₀ {ω | trajPrefix m ω = w} = ENNReal.ofReal (prefixWeight P s₀ m w) := by
  have hmap := markovChainLaw_map_prefix_apply_singleton
    (ν := Measure.dirac s₀) (κ := stochasticKernel P hP) m w
  change (Measure.map (trajPrefix m) (trajMeasure P hP s₀)) {w} = _ at hmap
  rw [Measure.map_apply (measurable_trajPrefix m) (measurableSet_singleton w)] at hmap
  have hpre : (trajPrefix m) ⁻¹' {w} = {ω | trajPrefix m ω = w} := rfl
  rw [hpre] at hmap
  rw [hmap]
  simp_rw [Measure.dirac_apply' _ (measurableSet_singleton _),
    stochasticKernel_apply_singleton]
  dsimp [prefixWeight]
  by_cases h0 : w 0 = s₀
  · subst h0
    simp only [↓reduceIte, Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, one_mul]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hP.1 _ _)]
  · have hne : s₀ ≠ w 0 := Ne.symm h0
    simp [h0, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)]

/-- Integrability of any observable factoring through `trajPrefix m`. -/
lemma integrable_comp_trajPrefix [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {E : Type*} [NormedAddCommGroup E]
    (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) (s₀ : S)
    (m : ℕ) (F : (Fin (m + 1) → S) → E) :
    Integrable (fun ω ↦ F (trajPrefix m ω)) (trajMeasure P hP s₀) := by
  let B : ℝ := ∑ w : Fin (m + 1) → S, ‖F w‖
  refine Integrable.of_bound
    ((stronglyMeasurable_comp_trajPrefix m F).mono (trajFiltration_le S m)).aestronglyMeasurable
    B (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact single_le_sum (fun w _ ↦ norm_nonneg (F w)) (mem_univ (trajPrefix m ω))

/-- Set integral over a finite disjoint union of measurable sets. -/
private lemma setIntegral_biUnion_finset_of_mem {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {t : ι → Set α}
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (t i) (t j))
    (hmeas : ∀ i ∈ s, MeasurableSet (t i))
    {f : α → E} (hf : Integrable f μ) :
    ∫ ω in ⋃ i ∈ s, t i, f ω ∂μ = ∑ i ∈ s, ∫ ω in t i, f ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, setIntegral_union]
    · rw [ih (fun i hi j hj hij ↦ hdisj i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
        (fun i hi ↦ hmeas i (mem_insert_of_mem hi))]
    · rw [Set.disjoint_iUnion_right]
      intro i
      rw [Set.disjoint_iUnion_right]
      intro hi
      exact hdisj a (mem_insert_self a s) i (mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    · exact MeasurableSet.biUnion s.countable_toSet fun i hi ↦ hmeas i (mem_insert_of_mem hi)
    · exact hf.integrableOn
    · exact hf.integrableOn

/-- Expectation of a finite-prefix observable as a weighted sum over `Fin (m + 1) → S`. -/
lemma integral_comp_trajPrefix [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) (s₀ : S)
    (m : ℕ) (F : (Fin (m + 1) → S) → E) :
    ∫ ω, F (trajPrefix m ω) ∂(trajMeasure P hP s₀) =
      ∑ w : Fin (m + 1) → S, prefixWeight P s₀ m w • F w := by
  let μ₀ := trajMeasure P hP s₀
  have hpart : (⋃ w ∈ (univ : Finset (Fin (m + 1) → S)),
      ({ω | trajPrefix m ω = w} : Set (ℕ → S))) = Set.univ := by
    ext ω; simp
  have hdisj : ∀ w₁ ∈ (univ : Finset (Fin (m + 1) → S)),
      ∀ w₂ ∈ (univ : Finset (Fin (m + 1) → S)),
      w₁ ≠ w₂ → Disjoint ({ω | trajPrefix m ω = w₁} : Set (ℕ → S)) {ω | trajPrefix m ω = w₂} := by
    intro w₁ _ w₂ _ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  have hmeas : ∀ w ∈ (univ : Finset (Fin (m + 1) → S)),
      MeasurableSet ({ω | trajPrefix m ω = w} : Set (ℕ → S)) := fun w _ ↦
    (measurable_trajPrefix m) (measurableSet_singleton w)
  have hint := integrable_comp_trajPrefix P hP s₀ m F
  calc ∫ ω, F (trajPrefix m ω) ∂μ₀
      = ∫ ω in Set.univ, F (trajPrefix m ω) ∂μ₀ := Measure.restrict_univ.symm ▸ rfl
    _ = ∑ w ∈ (univ : Finset (Fin (m + 1) → S)),
          ∫ ω in {ω | trajPrefix m ω = w}, F (trajPrefix m ω) ∂μ₀ := by
        rw [← hpart, setIntegral_biUnion_finset_of_mem univ hdisj hmeas hint]
    _ = ∑ w : Fin (m + 1) → S, prefixWeight P s₀ m w • F w := by
        refine sum_congr rfl fun w _ ↦ ?_
        have hcongr : Set.EqOn (fun ω ↦ F (trajPrefix m ω)) (fun _ ↦ F w)
            {ω | trajPrefix m ω = w} := fun ω hω ↦ congrArg F hω
        rw [setIntegral_congr_fun (hmeas w (mem_univ w)) hcongr, setIntegral_const,
          Measure.real, trajMeasure_setOf_trajPrefix_eq,
          ENNReal.toReal_ofReal (prefixWeight_nonneg hP s₀ m w)]

/-- One-step conditional expectation of a length-$(n + 2)$ prefix observable given
`trajFiltration n`. -/
lemma condExp_comp_trajPrefix_succ [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) (s₀ : S)
    (n : ℕ) (F : (Fin (n + 2) → S) → E) :
    (trajMeasure P hP s₀)[(fun ω ↦ F (trajPrefix (n + 1) ω)) | trajFiltration n] =ᵐ[
        trajMeasure P hP s₀]
      fun ω ↦ ∑ s' : S, P (ω n) s' • F (Fin.snoc (trajPrefix n ω) s') := by
  classical
  let μ₀ := trajMeasure P hP s₀
  let G : (Fin (n + 1) → S) → E := fun w ↦ ∑ s' : S, P (w (Fin.last n)) s' • F (Fin.snoc w s')
  have hG_meas : StronglyMeasurable[trajFiltration n] (fun ω ↦ G (trajPrefix n ω)) :=
    stronglyMeasurable_comp_trajPrefix n G
  have hG_int : Integrable (fun ω ↦ G (trajPrefix n ω)) μ₀ :=
    integrable_comp_trajPrefix P hP s₀ n G
  have hF_int : Integrable (fun ω ↦ F (trajPrefix (n + 1) ω)) μ₀ :=
    integrable_comp_trajPrefix P hP s₀ (n + 1) F
  have hset : ∀ A : Set (ℕ → S), MeasurableSet[trajFiltration n] A → μ₀ A < ∞ →
      ∫ ω in A, G (trajPrefix n ω) ∂μ₀ = ∫ ω in A, F (trajPrefix (n + 1) ω) ∂μ₀ := by
    intro A hA _
    rcases hA with ⟨B, _, rfl⟩
    let Bfin : Finset (Fin (n + 1) → S) := univ.filter (fun w ↦ w ∈ B)
    have hpre_eq : (trajPrefix n) ⁻¹' B =
        ⋃ w ∈ Bfin, ({ω | trajPrefix n ω = w} : Set (ℕ → S)) := by
      ext ω
      simp [Bfin]
    have hdisj : ∀ w₁ ∈ Bfin, ∀ w₂ ∈ Bfin,
        w₁ ≠ w₂ → Disjoint ({ω | trajPrefix n ω = w₁} : Set (ℕ → S)) {ω | trajPrefix n ω = w₂} := by
      intro w₁ _ w₂ _ hne
      rw [Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
    have hmeas : ∀ w ∈ Bfin, MeasurableSet ({ω | trajPrefix n ω = w} : Set (ℕ → S)) :=
      fun w _ ↦ (measurable_trajPrefix n) (measurableSet_singleton w)
    rw [hpre_eq, setIntegral_biUnion_finset_of_mem Bfin hdisj hmeas hG_int,
      setIntegral_biUnion_finset_of_mem Bfin hdisj hmeas hF_int]
    refine sum_congr rfl fun w _ ↦ ?_
    have hL : ∫ ω in {ω | trajPrefix n ω = w}, G (trajPrefix n ω) ∂μ₀ =
        prefixWeight P s₀ n w • G w := by
      have hmw : MeasurableSet ({ω | trajPrefix n ω = w} : Set (ℕ → S)) :=
        (measurable_trajPrefix n) (measurableSet_singleton w)
      rw [setIntegral_congr_fun hmw (fun ω hω ↦ congrArg G hω),
        setIntegral_const, Measure.real, trajMeasure_setOf_trajPrefix_eq,
        ENNReal.toReal_ofReal (prefixWeight_nonneg hP s₀ n w)]
    have hfib : ({ω | trajPrefix n ω = w} : Set (ℕ → S)) =
        ⋃ s' ∈ (univ : Finset S), ({ω | trajPrefix (n + 1) ω = Fin.snoc w s'} : Set (ℕ → S)) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_univ]
      constructor
      · intro hw
        refine ⟨ω (n + 1), trivial, ?_⟩
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [trajPrefix, Fin.snoc_last]
        · intro j
          have hj := congrFun hw j
          simpa [trajPrefix, Fin.snoc_castSucc] using hj
      · rintro ⟨s', _, hs'⟩
        ext j
        have hj := congrFun hs' j.castSucc
        simpa [trajPrefix, Fin.snoc_castSucc] using hj
    have hdisj_s : ∀ s₁ ∈ (univ : Finset S), ∀ s₂ ∈ (univ : Finset S),
        s₁ ≠ s₂ → Disjoint ({ω | trajPrefix (n + 1) ω = Fin.snoc w s₁} : Set (ℕ → S))
          {ω | trajPrefix (n + 1) ω = Fin.snoc w s₂} := by
      intro s₁ _ s₂ _ hne
      rw [Set.disjoint_left]; intro ω h1 h2
      have hlast := congrFun (h1.symm.trans h2) (Fin.last (n + 1))
      simp only [Fin.snoc_last] at hlast
      exact hne hlast
    have hmeas_s : ∀ s' ∈ (univ : Finset S),
        MeasurableSet ({ω | trajPrefix (n + 1) ω = Fin.snoc w s'} : Set (ℕ → S)) :=
      fun s' _ ↦ (measurable_trajPrefix (n + 1)) (measurableSet_singleton _)
    have hR : ∫ ω in {ω | trajPrefix n ω = w}, F (trajPrefix (n + 1) ω) ∂μ₀ =
        prefixWeight P s₀ n w • G w := by
      rw [hfib, setIntegral_biUnion_finset_of_mem univ hdisj_s hmeas_s hF_int]
      dsimp [G]
      rw [smul_sum]
      refine sum_congr rfl fun s' _ ↦ ?_
      rw [setIntegral_congr_fun (hmeas_s s' (mem_univ s')) (fun ω hω ↦ congrArg F hω),
        setIntegral_const, Measure.real, trajMeasure_setOf_trajPrefix_eq,
        ENNReal.toReal_ofReal (prefixWeight_nonneg hP s₀ (n + 1) _),
        prefixWeight_snoc, mul_smul]
    rw [hL, hR]
  have hae := ae_eq_condExp_of_forall_setIntegral_eq
    (trajFiltration_le S n) hF_int (fun s _ _ ↦ hG_int.integrableOn) hset
    hG_meas.aestronglyMeasurable
  refine hae.symm.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp [G, trajPrefix]

/-- Finite-cylinder marginalization: summing `prefixWeight P s₀ (u + m + 1) w'` over all
extensions `w'` of `w : Fin (u + 1) → S` yields
`prefixWeight P s₀ u w • ∑ s, ∑ s', ((P ^ m) (w u) s * P s s') • Φ (s, s')`. -/
lemma sum_prefixWeight_extend_pair {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Matrix S S ℝ) (s₀ : S) (u m : ℕ)
    (w : Fin (u + 1) → S) {Φ : S × S → E} :
    ∑ w' : Fin (u + m + 2) → S,
      (if ∀ i : Fin (u + 1), w' ⟨i.1, by omega⟩ = w i then
        prefixWeight P s₀ (u + m + 1) w' • Φ (w' ⟨u + m, by omega⟩, w' ⟨u + m + 1, by omega⟩)
      else 0) =
    prefixWeight P s₀ u w •
      ∑ s : S, ∑ s' : S, ((P ^ m) (w (Fin.last u)) s * P s s') • Φ (s, s') := by
  induction m generalizing w Φ with
  | zero =>
    simp only [Nat.add_zero]
    let hequiv0 : (Fin (u + 2) → S) ≃ (Fin (u + 1) → S) × S :=
      { toFun := fun w' ↦ (fun i ↦ w' i.castSucc, w' (Fin.last (u + 1)))
        invFun := fun p ↦ snocPath p.1 p.2
        left_inv := fun w' ↦ by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ snocPath_castSucc _ _ j) i
          exact snocPath_last _ _
        right_inv := fun p ↦ by
          ext i
          · exact snocPath_castSucc p.1 p.2 i
          · exact snocPath_last p.1 p.2 }
    have hbij :
        ∑ w' : Fin (u + 2) → S,
          (if ∀ i : Fin (u + 1), w' ⟨i.1, by omega⟩ = w i then
            prefixWeight P s₀ (u + 1) w' • Φ (w' ⟨u, by omega⟩, w' ⟨u + 1, by omega⟩)
          else 0) =
        ∑ s' : S,
          prefixWeight P s₀ (u + 1) (snocPath w s') • Φ (w (Fin.last u), s') := by
      rw [← Equiv.sum_comp hequiv0.symm, Fintype.sum_prod_type, Finset.sum_comm]
      refine sum_congr rfl fun s' _ ↦ ?_
      change (∑ w₁ : Fin (u + 1) → S,
          if ∀ i : Fin (u + 1), snocPath w₁ s' ⟨i.1, by omega⟩ = w i then
            prefixWeight P s₀ (u + 1) (snocPath w₁ s') •
              Φ (snocPath w₁ s' ⟨u, by omega⟩,
                snocPath w₁ s' ⟨u + 1, by omega⟩)
          else 0) = _
      have hite :
          ∑ w₁ : Fin (u + 1) → S,
            (if ∀ i : Fin (u + 1), snocPath w₁ s' ⟨i.1, by omega⟩ = w i then
              prefixWeight P s₀ (u + 1) (snocPath w₁ s') •
                Φ (snocPath w₁ s' ⟨u, by omega⟩, snocPath w₁ s' ⟨u + 1, by omega⟩)
            else 0) =
          ∑ w₁ : Fin (u + 1) → S,
            if w₁ = w then
              prefixWeight P s₀ (u + 1) (snocPath w₁ s') •
                Φ (snocPath w₁ s' ⟨u, by omega⟩, snocPath w₁ s' ⟨u + 1, by omega⟩)
            else 0 := by
        refine sum_congr rfl fun w₁ _ ↦ ?_
        have hcond : (∀ i : Fin (u + 1), snocPath w₁ s' ⟨i.1, by omega⟩ = w i) ↔ w₁ = w := by
          constructor
          · intro h; ext i; exact (snocPath_castSucc w₁ s' i).symm.trans (h i)
          · rintro rfl i; exact snocPath_castSucc w₁ s' i
        split_ifs with h1 h2 h3
        · rfl
        · exact False.elim (h2 (hcond.mp h1))
        · exact False.elim (h1 (hcond.mpr h3))
        · rfl
      rw [hite, Finset.sum_ite_eq']
      simp only [mem_univ, ↓reduceIte]
      have h1 : snocPath w s' ⟨u, by omega⟩ = w (Fin.last u) :=
        snocPath_castSucc w s' (Fin.last u)
      have h2 : snocPath w s' ⟨u + 1, by omega⟩ = s' := snocPath_last w s'
      rw [h1, h2]
    rw [hbij]
    change ∑ s' : S, prefixWeight P s₀ (u + 1) (Fin.snoc w s') • Φ (w (Fin.last u), s') = _
    simp only [prefixWeight_snoc, pow_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      ite_smul, zero_smul, smul_sum, mul_smul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    simp
  | succ m ih =>
    have hsplit_last :
        ∑ w' : Fin (u + (m + 1) + 2) → S,
          (if ∀ i : Fin (u + 1), w' ⟨i.1, by omega⟩ = w i then
            prefixWeight P s₀ (u + (m + 1) + 1) w' •
              Φ (w' ⟨u + (m + 1), by omega⟩, w' ⟨u + (m + 1) + 1, by omega⟩)
          else 0) =
        ∑ w₁ : Fin (u + m + 2) → S, ∑ s' : S,
          (if ∀ i : Fin (u + 1), w₁ ⟨i.1, by omega⟩ = w i then
            (prefixWeight P s₀ (u + m + 1) w₁ * P (w₁ (Fin.last (u + m + 1))) s') •
              Φ (w₁ (Fin.last (u + m + 1)), s')
          else 0) := by
      let hequiv : (Fin (u + (m + 1) + 2) → S) ≃ (Fin (u + m + 2) → S) × S :=
        { toFun := fun w' ↦ (fun i ↦ w' i.castSucc, w' (Fin.last (u + m + 2)))
          invFun := fun p ↦ snocPath p.1 p.2
          left_inv := fun w' ↦ by
            ext i
            refine Fin.lastCases ?_ (fun j ↦ snocPath_castSucc _ _ j) i
            exact snocPath_last _ _
          right_inv := fun p ↦ by
            ext i
            · exact snocPath_castSucc p.1 p.2 i
            · exact snocPath_last p.1 p.2 }
      rw [← Equiv.sum_comp hequiv.symm, Fintype.sum_prod_type]
      refine sum_congr rfl fun w₁ _ ↦ sum_congr rfl fun s' _ ↦ ?_
      have hcond : (∀ i : Fin (u + 1), snocPath w₁ s' ⟨i.1, by omega⟩ = w i) ↔
          (∀ i : Fin (u + 1), w₁ ⟨i.1, by omega⟩ = w i) := by
        refine forall_congr' fun i ↦ ?_
        have hidx : (⟨i.1, by omega⟩ : Fin (u + (m + 1) + 2)) =
            (⟨i.1, by omega⟩ : Fin (u + m + 2)).castSucc := rfl
        rw [hidx, snocPath_castSucc]
      split_ifs with h1 h2 h3
      · change prefixWeight P s₀ (u + m + 1 + 1) (Fin.snoc w₁ s') •
            Φ (snocPath w₁ s' ⟨u + (m + 1), by omega⟩,
              snocPath w₁ s' ⟨u + (m + 1) + 1, by omega⟩) = _
        have ha : snocPath w₁ s' ⟨u + (m + 1), by omega⟩ = w₁ (Fin.last (u + m + 1)) :=
          snocPath_castSucc w₁ s' (Fin.last (u + m + 1))
        have hb : snocPath w₁ s' ⟨u + (m + 1) + 1, by omega⟩ = s' :=
          snocPath_last w₁ s'
        rw [prefixWeight_snoc, ha, hb]
      · exact False.elim (h2 (hcond.mp h1))
      · exact False.elim (h1 (hcond.mpr h3))
      · rfl
    rw [hsplit_last]
    have hinner : ∀ w₁ : Fin (u + m + 2) → S,
        ∑ s' : S,
          (if ∀ i : Fin (u + 1), w₁ ⟨i.1, by omega⟩ = w i then
            (prefixWeight P s₀ (u + m + 1) w₁ * P (w₁ (Fin.last (u + m + 1))) s') •
              Φ (w₁ (Fin.last (u + m + 1)), s')
          else 0) =
        if ∀ i : Fin (u + 1), w₁ ⟨i.1, by omega⟩ = w i then
          prefixWeight P s₀ (u + m + 1) w₁ •
            ∑ s' : S, P (w₁ (Fin.last (u + m + 1))) s' • Φ (w₁ (Fin.last (u + m + 1)), s')
        else 0 := by
      intro w₁
      split_ifs
      · rw [smul_sum]
        refine sum_congr rfl fun s' _ ↦ by rw [mul_smul]
      · simp
    simp_rw [hinner]
    have hlast_eq : ∀ x : Fin (u + m + 2) → S,
        x (Fin.last (u + m + 1)) = x ⟨u + m + 1, by omega⟩ := fun _ ↦ rfl
    simp_rw [hlast_eq]
    rw [ih (Φ := fun p : S × S ↦ ∑ s' : S, P p.2 s' • Φ (p.2, s'))]
    congr 1
    rw [pow_succ]
    simp only [Matrix.mul_apply, smul_sum, sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]

/-- Multi-step conditional expectation formula along a finite-state Markov trajectory:
conditioning on `(s_0, ..., s_u)` averages `(s_{u+m}, s_{u+m+1})` against
`(P ^ m)(s_u, s) * P(s, s')`. -/
lemma condExp_comp_trajPrefix_add_succ [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) (s₀ : S)
    (u m : ℕ) (Φ : (Fin (u + 1) → S) → S × S → E) :
    (trajMeasure P hP s₀)[
        fun ω ↦ Φ (trajPrefix u ω) (ω (u + m), ω (u + m + 1)) | trajFiltration u] =ᵐ[
          trajMeasure P hP s₀]
      fun ω ↦ ∑ s : S, ∑ s' : S,
        ((P ^ m) (ω u) s * P s s') • Φ (trajPrefix u ω) (s, s') := by
  classical
  let μ₀ := trajMeasure P hP s₀
  let F : (Fin (u + m + 2) → S) → E := fun w' ↦
    Φ (fun i ↦ w' ⟨i.1, by omega⟩) (w' ⟨u + m, by omega⟩, w' ⟨u + m + 1, by omega⟩)
  let G : (Fin (u + 1) → S) → E := fun w ↦
    ∑ s : S, ∑ s' : S, ((P ^ m) (w (Fin.last u)) s * P s s') • Φ w (s, s')
  have hF_eq : (fun ω ↦ Φ (trajPrefix u ω) (ω (u + m), ω (u + m + 1))) =
      fun ω ↦ F (trajPrefix (u + m + 1) ω) := rfl
  have hG_meas : StronglyMeasurable[trajFiltration u] (fun ω ↦ G (trajPrefix u ω)) :=
    stronglyMeasurable_comp_trajPrefix u G
  have hG_int : Integrable (fun ω ↦ G (trajPrefix u ω)) μ₀ :=
    integrable_comp_trajPrefix P hP s₀ u G
  have hF_int : Integrable (fun ω ↦ F (trajPrefix (u + m + 1) ω)) μ₀ :=
    integrable_comp_trajPrefix P hP s₀ (u + m + 1) F
  have hset : ∀ A : Set (ℕ → S), MeasurableSet[trajFiltration u] A → μ₀ A < ∞ →
      ∫ ω in A, G (trajPrefix u ω) ∂μ₀ = ∫ ω in A, F (trajPrefix (u + m + 1) ω) ∂μ₀ := by
    intro A hA _
    rcases hA with ⟨B, _, rfl⟩
    let Bfin : Finset (Fin (u + 1) → S) := univ.filter (fun w ↦ w ∈ B)
    have hpre_eq : (trajPrefix u) ⁻¹' B =
        ⋃ w ∈ Bfin, ({ω | trajPrefix u ω = w} : Set (ℕ → S)) := by
      ext ω; simp [Bfin]
    have hdisj : ∀ w₁ ∈ Bfin, ∀ w₂ ∈ Bfin,
        w₁ ≠ w₂ → Disjoint ({ω | trajPrefix u ω = w₁} : Set (ℕ → S))
          {ω | trajPrefix u ω = w₂} := by
      intro w₁ _ w₂ _ hne
      rw [Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
    have hmeas : ∀ w ∈ Bfin, MeasurableSet ({ω | trajPrefix u ω = w} : Set (ℕ → S)) :=
      fun w _ ↦ (measurable_trajPrefix u) (measurableSet_singleton w)
    rw [hpre_eq, setIntegral_biUnion_finset_of_mem Bfin hdisj hmeas hG_int,
      setIntegral_biUnion_finset_of_mem Bfin hdisj hmeas hF_int]
    refine sum_congr rfl fun w _ ↦ ?_
    have hmw : MeasurableSet ({ω | trajPrefix u ω = w} : Set (ℕ → S)) :=
      (measurable_trajPrefix u) (measurableSet_singleton w)
    have hL : ∫ ω in {ω | trajPrefix u ω = w}, G (trajPrefix u ω) ∂μ₀ =
        prefixWeight P s₀ u w • G w := by
      rw [setIntegral_congr_fun hmw (fun ω hω ↦ congrArg G hω),
        setIntegral_const, Measure.real, trajMeasure_setOf_trajPrefix_eq,
        ENNReal.toReal_ofReal (prefixWeight_nonneg hP s₀ u w)]
    let extFin : Finset (Fin (u + m + 2) → S) :=
      univ.filter (fun w' ↦ ∀ i : Fin (u + 1), w' ⟨i.1, by omega⟩ = w i)
    have hfib : ({ω | trajPrefix u ω = w} : Set (ℕ → S)) =
        ⋃ w' ∈ extFin, ({ω | trajPrefix (u + m + 1) ω = w'} : Set (ℕ → S)) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, extFin, mem_filter, mem_univ, true_and]
      constructor
      · intro hw
        refine ⟨trajPrefix (u + m + 1) ω, fun i ↦ ?_, rfl⟩
        simpa [trajPrefix] using congrFun hw i
      · rintro ⟨w', hw', hω⟩
        ext i
        have hi := congrFun hω ⟨i.1, by omega⟩
        simpa [trajPrefix] using hi.trans (hw' i)
    have hdisj_ext : ∀ w₁ ∈ extFin, ∀ w₂ ∈ extFin, w₁ ≠ w₂ →
        Disjoint ({ω | trajPrefix (u + m + 1) ω = w₁} : Set (ℕ → S))
          {ω | trajPrefix (u + m + 1) ω = w₂} := by
      intro w₁ _ w₂ _ hne
      rw [Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
    have hmeas_ext : ∀ w' ∈ extFin,
        MeasurableSet ({ω | trajPrefix (u + m + 1) ω = w'} : Set (ℕ → S)) :=
      fun w' _ ↦ (measurable_trajPrefix (u + m + 1)) (measurableSet_singleton w')
    have hR : ∫ ω in {ω | trajPrefix u ω = w}, F (trajPrefix (u + m + 1) ω) ∂μ₀ =
        prefixWeight P s₀ u w • G w := by
      rw [hfib, setIntegral_biUnion_finset_of_mem extFin hdisj_ext hmeas_ext hF_int]
      have hsum_eq :
          (∑ w' ∈ extFin, ∫ ω in {ω | trajPrefix (u + m + 1) ω = w'},
            F (trajPrefix (u + m + 1) ω) ∂μ₀) =
          ∑ w' : Fin (u + m + 2) → S,
            if ∀ i : Fin (u + 1), w' ⟨i.1, by omega⟩ = w i then
              prefixWeight P s₀ (u + m + 1) w' •
                Φ w (w' ⟨u + m, by omega⟩, w' ⟨u + m + 1, by omega⟩)
            else 0 := by
        rw [← Finset.sum_filter]
        refine sum_congr rfl fun w' hw' ↦ ?_
        have hw'_prop : ∀ i : Fin (u + 1), w' ⟨i.1, by omega⟩ = w i := (mem_filter.mp hw').2
        have hFw' : F w' = Φ w (w' ⟨u + m, by omega⟩, w' ⟨u + m + 1, by omega⟩) := by
          dsimp [F]
          have hfun : (fun i : Fin (u + 1) ↦ w' ⟨i.1, by omega⟩) = w := funext hw'_prop
          rw [hfun]
        rw [setIntegral_congr_fun (hmeas_ext w' hw') (fun ω hω ↦ congrArg F hω),
          setIntegral_const, Measure.real, trajMeasure_setOf_trajPrefix_eq,
          ENNReal.toReal_ofReal (prefixWeight_nonneg hP s₀ (u + m + 1) w'), hFw']
      rw [hsum_eq]
      exact sum_prefixWeight_extend_pair P s₀ u m w (Φ := Φ w)
    rw [hL, hR]
  rw [hF_eq]
  have hae := ae_eq_condExp_of_forall_setIntegral_eq
    (trajFiltration_le S u) hF_int (fun s _ _ ↦ hG_int.integrableOn) hset
    hG_meas.aestronglyMeasurable
  refine hae.symm.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp [G, trajPrefix]

end TrajectoryLaw

section TrajectoryValue
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]

private lemma integral_inducedReward_at [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S) (t : ℕ) :
    ∫ ω, inducedReward mdp μ (ω t) (ω (t + 1)) ∂trajMeasure (inducedMatrix mdp μ) hP s₀ =
      (((inducedMatrix mdp μ) ^ t) *ᵥ expectedStepReward mdp μ) s₀ := by
  let P := inducedMatrix mdp μ
  let F : (Fin (0 + t + 2) → S) → ℝ :=
    fun w ↦ inducedReward mdp μ (w ⟨0 + t, by omega⟩) (w ⟨0 + t + 1, by omega⟩)
  have hL : (fun ω : ℕ → S ↦ inducedReward mdp μ (ω t) (ω (t + 1))) =
      fun ω ↦ F (trajPrefix (0 + t + 1) ω) := by
    ext ω; simp [F, trajPrefix]
  rw [hL, integral_comp_trajPrefix P hP s₀ (0 + t + 1) F]
  let w₀ : Fin 1 → S := fun _ ↦ s₀
  have hfilter :
      ∑ w' : Fin (0 + t + 2) → S, prefixWeight P s₀ (0 + t + 1) w' • F w' =
      ∑ w' : Fin (0 + t + 2) → S,
        if ∀ i : Fin 1, w' ⟨i.1, by omega⟩ = w₀ i then
          prefixWeight P s₀ (0 + t + 1) w' •
            inducedReward mdp μ (w' ⟨0 + t, by omega⟩) (w' ⟨0 + t + 1, by omega⟩)
        else 0 := by
    refine sum_congr rfl fun w' _ ↦ ?_
    split_ifs with h
    · rfl
    · have h0 : w' 0 ≠ s₀ := by
        intro hEq
        exact h fun i ↦ by fin_cases i; exact hEq
      simp [prefixWeight_def, h0]
  rw [hfilter, sum_prefixWeight_extend_pair (E := ℝ) P s₀ 0 t w₀
    (Φ := fun o : S × S ↦ inducedReward mdp μ o.1 o.2)]
  have hpw0 : prefixWeight P s₀ 0 w₀ = 1 := by simp [prefixWeight_def, w₀]
  rw [hpw0, one_smul]
  simp only [w₀, smul_eq_mul, Matrix.mulVec, dotProduct, expectedStepReward_apply]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun s' _ ↦ by ring

/-- Term-by-term trajectory expectation representation of the policy value function
$V^\mu(s_0) = \sum_{t=0}^\infty \gamma^t \mathbb{E}_{s_0}[r^\mu(s_t, s_{t+1})]$
(`arxiv.tex:326`). -/
theorem policyValue_eq_tsum_integral [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {mdp : DiscountedMDP S A} {μ : StationaryPolicy S A}
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S) :
    policyValue mdp μ s₀ =
      ∑' t : ℕ, mdp.gamma ^ t *
        ∫ ω, inducedReward mdp μ (ω t) (ω (t + 1)) ∂trajMeasure (inducedMatrix mdp μ) hP s₀ := by
  rw [policyValue_def]
  refine tsum_congr fun t ↦ ?_
  rw [integral_inducedReward_at mdp μ hP s₀ t]

/-- Trajectory expectation representation of the policy value function
$V^\mu(s_0) = \mathbb{E}_{s_0}[\sum_{t=0}^\infty \gamma^t r^\mu(s_t, s_{t+1})]$
(`arxiv.tex:326`). -/
theorem policyValue_eq_integral_tsum [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S) :
    policyValue mdp μ s₀ =
      ∫ ω, (∑' t : ℕ, mdp.gamma ^ t * inducedReward mdp μ (ω t) (ω (t + 1)))
        ∂trajMeasure (inducedMatrix mdp μ) hP s₀ := by
  rw [isValidMDP_def] at hmdp
  let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
  let B : ℝ := ∑ p : S × S, |inducedReward mdp μ p.1 p.2|
  have hB_nn : 0 ≤ B := sum_nonneg fun _ _ ↦ abs_nonneg _
  have haesm : ∀ t : ℕ,
      AEStronglyMeasurable (fun ω : ℕ → S ↦ mdp.gamma ^ t * inducedReward mdp μ (ω t) (ω (t + 1)))
        μ₀ := fun t ↦ by
    let F : (Fin (t + 2) → S) → ℝ := fun w ↦
      mdp.gamma ^ t * inducedReward mdp μ (w ⟨t, by omega⟩) (w ⟨t + 1, by omega⟩)
    exact (integrable_comp_trajPrefix _ hP s₀ (t + 1) F).aestronglyMeasurable
  have hlint_bd : ∀ t : ℕ,
      ∫⁻ ω, ‖mdp.gamma ^ t * inducedReward mdp μ (ω t) (ω (t + 1))‖ₑ ∂μ₀ ≤
        ENNReal.ofReal (mdp.gamma ^ t * B) := fun t ↦ by
    calc ∫⁻ ω, ‖mdp.gamma ^ t * inducedReward mdp μ (ω t) (ω (t + 1))‖ₑ ∂μ₀
        ≤ ∫⁻ _ω, ENNReal.ofReal (mdp.gamma ^ t * B) ∂μ₀ := by
          refine lintegral_mono fun ω ↦ ?_
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hmdp.1]
          exact mul_le_mul_of_nonneg_left
            (single_le_sum (f := fun p : S × S ↦ |inducedReward mdp μ p.1 p.2|)
              (fun _ _ ↦ abs_nonneg _) (mem_univ (ω t, ω (t + 1))))
            (pow_nonneg hmdp.1.le t)
      _ = ENNReal.ofReal (mdp.gamma ^ t * B) := by
          rw [lintegral_const, measure_univ, mul_one]
  have hsumm : Summable fun t : ℕ ↦ mdp.gamma ^ t * B :=
    (summable_geometric_of_lt_one hmdp.1.le hmdp.2.1).mul_right B
  have hne_top :
      (∑' t : ℕ, ∫⁻ ω, ‖mdp.gamma ^ t * inducedReward mdp μ (ω t) (ω (t + 1))‖ₑ ∂μ₀) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hlint_bd) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun t ↦ mul_nonneg (pow_nonneg hmdp.1.le t) hB_nn) hsumm]
    exact ENNReal.ofReal_lt_top
  rw [integral_tsum haesm hne_top, policyValue_eq_tsum_integral hP s₀]
  refine tsum_congr fun t ↦ ?_
  rw [integral_const_mul]

end TrajectoryValue

/-! ### 2. Martingale Difference and Bias Decomposition (`arxiv.tex`, §5) -/

section MartingaleAndBias
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}

/-- One-step conditional expected TD(0) semi-gradient given current state $s$:
$\mathbb{E}[g(\theta, (s, s')) \mid s] = \sum_{s'} P^\mu(s, s') g(\theta, (s, s'))$. -/
noncomputable def condSemiGrad (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (s : S) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ s' : S, inducedMatrix mdp μ s s' • tdSemiGrad mdp μ ϕ θ (s, s')

omit [DecidableEq S] in
/-- Unfolded formula for `condSemiGrad`. -/
@[simp] lemma condSemiGrad_apply (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (s : S) :
    condSemiGrad mdp μ ϕ θ s =
      ∑ s' : S, inducedMatrix mdp μ s s' • tdSemiGrad mdp μ ϕ θ (s, s') := by
  delta condSemiGrad; rfl

/-- Martingale difference
$\xi_k = g(\theta_k, O_k) - \mathbb{E}[g(\theta_k, O_k) \mid \mathcal{F}_{k-1}]$. -/
noncomputable def tdMartingaleDiff (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (c ϕInf : ℝ) (T k : ℕ) (ω : ℕ → S) :
    EuclideanSpace ℝ (Fin d) :=
  let θk := tdIterate mdp μ ϕ c ϕInf T ω k
  tdSemiGrad mdp μ ϕ θk (ω k, ω (k + 1)) - condSemiGrad mdp μ ϕ θk (ω k)

omit [DecidableEq S] in
/-- Unfolded formula for `tdMartingaleDiff`. -/
@[simp] lemma tdMartingaleDiff_apply (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (c ϕInf : ℝ) (T k : ℕ) (ω : ℕ → S) :
    tdMartingaleDiff mdp μ ϕ c ϕInf T k ω =
      tdSemiGrad mdp μ ϕ (tdIterate mdp μ ϕ c ϕInf T ω k) (ω k, ω (k + 1)) -
        condSemiGrad mdp μ ϕ (tdIterate mdp μ ϕ c ϕInf T ω k) (ω k) := by
  delta tdMartingaleDiff; rfl

/-- Markovian bias vector
$b_k = \mathbb{E}[g(\theta_k, O_k) \mid \mathcal{F}_{k-1}] - \bar{g}(\theta_k)$. -/
noncomputable def tdBiasVec (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (c ϕInf : ℝ) (T k : ℕ) (ω : ℕ → S) :
    EuclideanSpace ℝ (Fin d) :=
  let θk := tdIterate mdp μ ϕ c ϕInf T ω k
  condSemiGrad mdp μ ϕ θk (ω k) - stationarySemiGrad mdp μ π ϕ θk

omit [DecidableEq S] in
/-- Unfolded formula for `tdBiasVec`. -/
@[simp] lemma tdBiasVec_apply (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (c ϕInf : ℝ) (T k : ℕ) (ω : ℕ → S) :
    tdBiasVec mdp μ π ϕ c ϕInf T k ω =
      condSemiGrad mdp μ ϕ (tdIterate mdp μ ϕ c ϕInf T ω k) (ω k) -
        stationarySemiGrad mdp μ π ϕ (tdIterate mdp μ ϕ c ϕInf T ω k) := by
  delta tdBiasVec; rfl

/-- Partial martingale sum
$M_{t-1} = \sum_{k=0}^{t-1} \eta_k \langle \xi_k, \theta_k - \theta^* \rangle$. -/
noncomputable def martingaleSum (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d))
    (c ϕInf : ℝ) (T t : ℕ) (ω : ℕ → S) : ℝ :=
  ∑ k ∈ range t, tdStepsize c ϕInf T k *
    inner ℝ (tdMartingaleDiff mdp μ ϕ c ϕInf T k ω) (tdIterate mdp μ ϕ c ϕInf T ω k - θStar)

omit [DecidableEq S] in
/-- Unfolded formula for `martingaleSum`. -/
@[simp] lemma martingaleSum_apply (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d))
    (c ϕInf : ℝ) (T t : ℕ) (ω : ℕ → S) :
    martingaleSum mdp μ ϕ θStar c ϕInf T t ω = ∑ k ∈ range t, tdStepsize c ϕInf T k *
      inner ℝ (tdMartingaleDiff mdp μ ϕ c ϕInf T k ω) (tdIterate mdp μ ϕ c ϕInf T ω k - θStar) := by
  delta martingaleSum; rfl

omit [DecidableEq S] in
/-- One-step TD(0) update decomposition
$\theta_{k+1} = \theta_k + \eta_k (\xi_k + b_k + \bar{g}(\theta_k))$ (`arxiv.tex`, §5). -/
lemma tdIterate_succ_decomp (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (c ϕInf : ℝ) (T k : ℕ) (ω : ℕ → S) :
    tdIterate mdp μ ϕ c ϕInf T ω (k + 1) =
      tdIterate mdp μ ϕ c ϕInf T ω k +
        tdStepsize c ϕInf T k •
          (tdMartingaleDiff mdp μ ϕ c ϕInf T k ω + tdBiasVec mdp μ π ϕ c ϕInf T k ω +
            stationarySemiGrad mdp μ π ϕ (tdIterate mdp μ ϕ c ϕInf T ω k)) := by
  rw [tdIterate_succ]; congr 2; dsimp [tdMartingaleDiff, tdBiasVec]; abel

/-- Finite-prefix realization of $\theta_k$ depending only on $(s_0, \dots, s_k)$. -/
noncomputable def tdIteratePrefix (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (c ϕInf : ℝ) (T : ℕ) :
    (k : ℕ) → (Fin (k + 1) → S) → EuclideanSpace ℝ (Fin d)
  | 0, _ => 0
  | k + 1, w =>
    let wk : Fin (k + 1) → S := fun i ↦ w i.castSucc
    let θk := tdIteratePrefix mdp μ ϕ c ϕInf T k wk
    θk + tdStepsize c ϕInf T k •
      tdSemiGrad mdp μ ϕ θk (w (Fin.last k).castSucc, w (Fin.last (k + 1)))

omit [Fintype S] [DecidableEq S] in
/-- Agreement between `tdIterate` and its finite-prefix realization `tdIteratePrefix`. -/
lemma tdIterate_eq_tdIteratePrefix (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (c ϕInf : ℝ) (T k : ℕ) (ω : ℕ → S) :
    tdIterate mdp μ ϕ c ϕInf T ω k = tdIteratePrefix mdp μ ϕ c ϕInf T k (trajPrefix k ω) := by
  induction k with
  | zero => simp [tdIteratePrefix]
  | succ k ih => rw [tdIterate_succ, ih]; rfl

/-- Martingale property $\mathbb{E}[M_t \mid \mathcal{F}_{t-1}] = M_{t-1}$ a.e.
(`arxiv.tex`). -/
theorem condExp_martingaleSum_succ
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d))
    (c ϕInf : ℝ) (T t : ℕ) :
    (trajMeasure (inducedMatrix mdp μ) hP s₀)[
        martingaleSum mdp μ ϕ θStar c ϕInf T (t + 1) | trajFiltration t] =ᵐ[
          trajMeasure (inducedMatrix mdp μ) hP s₀]
      martingaleSum mdp μ ϕ θStar c ϕInf T t := by
  classical
  let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
  let term : ℕ → (ℕ → S) → ℝ := fun k ω ↦
    tdStepsize c ϕInf T k *
      inner ℝ (tdMartingaleDiff mdp μ ϕ c ϕInf T k ω) (tdIterate mdp μ ϕ c ϕInf T ω k - θStar)
  let termPrefix : (k : ℕ) → (Fin (k + 2) → S) → ℝ := fun k w ↦
    let θk := tdIteratePrefix mdp μ ϕ c ϕInf T k (fun i ↦ w i.castSucc)
    tdStepsize c ϕInf T k *
      inner ℝ (tdSemiGrad mdp μ ϕ θk (w (Fin.last k).castSucc, w (Fin.last (k + 1))) -
        condSemiGrad mdp μ ϕ θk (w (Fin.last k).castSucc)) (θk - θStar)
  have hterm_pref : ∀ k : ℕ, term k = fun ω ↦ termPrefix k (trajPrefix (k + 1) ω) := by
    intro k; ext ω; dsimp [term, termPrefix, tdMartingaleDiff]
    have hpref : (fun i : Fin (k + 1) ↦ trajPrefix (k + 1) ω i.castSucc) = trajPrefix k ω := rfl
    have hlast0 : trajPrefix (k + 1) ω (Fin.last k).castSucc = ω k := rfl
    have hlast1 : trajPrefix (k + 1) ω (Fin.last (k + 1)) = ω (k + 1) := rfl
    rw [hpref, hlast0, hlast1, ← tdIterate_eq_tdIteratePrefix]
  have hterm_int : ∀ k : ℕ, Integrable (term k) μ₀ := fun k ↦ by
    rw [hterm_pref k]; exact integrable_comp_trajPrefix _ hP s₀ (k + 1) (termPrefix k)
  have hsum_int : Integrable (martingaleSum mdp μ ϕ θStar c ϕInf T t) μ₀ :=
    integrable_finsetSum _ fun k _ ↦ hterm_int k
  have hsum_meas :
      StronglyMeasurable[trajFiltration t] (martingaleSum mdp μ ϕ θStar c ϕInf T t) := by
    refine Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
    rw [mem_range] at hk; change StronglyMeasurable[trajFiltration t] (term k); rw [hterm_pref k]
    exact (stronglyMeasurable_comp_trajPrefix (k + 1) (termPrefix k)).mono
      (trajFiltration_mono (by omega))
  have hsplit : martingaleSum mdp μ ϕ θStar c ϕInf T (t + 1) =
      martingaleSum mdp μ ϕ θStar c ϕInf T t + term t := by
    ext ω; simp [martingaleSum, sum_range_succ, term]
  have hlast : μ₀[term t | trajFiltration t] =ᵐ[μ₀] 0 := by
    rw [hterm_pref t]
    refine (condExp_comp_trajPrefix_succ _ hP s₀ t (termPrefix t)).trans
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hsnoc : ∀ s' : S,
        Fin.snoc (trajPrefix t ω) s' = snocPath (trajPrefix t ω) s' := fun _ ↦ rfl
    have hcast : ∀ s' : S,
        (fun i : Fin (t + 1) ↦ snocPath (trajPrefix t ω) s' i.castSucc) = trajPrefix t ω :=
      fun s' ↦ funext fun i ↦ snocPath_castSucc (trajPrefix t ω) s' i
    have hterm_eq : ∀ s' : S,
        inducedMatrix mdp μ (ω t) s' • termPrefix t (Fin.snoc (trajPrefix t ω) s') =
        inducedMatrix mdp μ (ω t) s' *
          (tdStepsize c ϕInf T t *
            inner ℝ (tdSemiGrad mdp μ ϕ (tdIteratePrefix mdp μ ϕ c ϕInf T t (trajPrefix t ω))
              (ω t, s') -
              condSemiGrad mdp μ ϕ (tdIteratePrefix mdp μ ϕ c ϕInf T t (trajPrefix t ω)) (ω t))
              (tdIteratePrefix mdp μ ϕ c ϕInf T t (trajPrefix t ω) - θStar)) := by
      intro s'; rw [smul_eq_mul, hsnoc]; dsimp only [termPrefix]
      rw [hcast, snocPath_castSucc, snocPath_last]; rfl
    simp_rw [hterm_eq]
    set θt := tdIteratePrefix mdp μ ϕ c ϕInf T t (trajPrefix t ω)
    have hlin : ∑ s' : S, inducedMatrix mdp μ (ω t) s' *
        (tdStepsize c ϕInf T t *
          inner ℝ (tdSemiGrad mdp μ ϕ θt (ω t, s') - condSemiGrad mdp μ ϕ θt (ω t))
            (θt - θStar)) =
        tdStepsize c ϕInf T t *
          inner ℝ ((∑ s' : S, inducedMatrix mdp μ (ω t) s' • tdSemiGrad mdp μ ϕ θt (ω t, s')) -
            (∑ s' : S, inducedMatrix mdp μ (ω t) s') • condSemiGrad mdp μ ϕ θt (ω t))
            (θt - θStar) := by
      simp only [inner_sub_left, sum_inner, inner_smul_left, RCLike.conj_to_real, mul_sub,
        mul_sum, sum_sub_distrib, sum_mul]
      refine congrArg₂ (· - ·) (sum_congr rfl fun s' _ ↦ by ring)
        (sum_congr rfl fun s' _ ↦ by ring)
    rw [hlin]; dsimp [condSemiGrad]; rw [hP.2 (ω t), one_smul, sub_self, inner_zero_left, mul_zero]
  rw [hsplit]
  refine (condExp_add hsum_int (hterm_int t) (trajFiltration t)).trans ?_
  filter_upwards [hlast] with ω hω
  simp only [Pi.add_apply,
    condExp_of_stronglyMeasurable (trajFiltration_le S t) hsum_meas hsum_int]
  rw [hω]; exact add_zero _

/-- Zero-expectation martingale-difference sum (`arxiv.tex`):
$\mathbb{E}[\sum_{k=0}^{t-1} \eta_k \langle \xi_k, \theta_k - \theta^* \rangle] = 0$. -/
theorem integral_martingaleSum_eq_zero
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d))
    (c ϕInf : ℝ) (T t : ℕ) :
    ∫ ω, martingaleSum mdp μ ϕ θStar c ϕInf T t ω
      ∂(trajMeasure (inducedMatrix mdp μ) hP s₀) = 0 := by
  classical
  induction t with
  | zero => simp [martingaleSum]
  | succ t ih =>
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    calc ∫ ω, martingaleSum mdp μ ϕ θStar c ϕInf T (t + 1) ω ∂μ₀
        = ∫ ω, μ₀[martingaleSum mdp μ ϕ θStar c ϕInf T (t + 1) | trajFiltration t] ω ∂μ₀ :=
          (integral_condExp (trajFiltration_le S t)).symm
      _ = ∫ ω, martingaleSum mdp μ ϕ θStar c ϕInf T t ω ∂μ₀ :=
          integral_congr_ae (condExp_martingaleSum_succ mdp μ hP s₀ ϕ θStar c ϕInf T t)
      _ = 0 := ih

end MartingaleAndBias

/-! ### 3. Total-Variation Multi-Step Mixing Bound (`lem:go_back`) -/

section TotalVariationBound
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}

/-- Multi-step conditional expectation deviation from stationary mean field (`arxiv.tex`):
$\|\sum_{s, s'} (P^m)(s_0, s) P(s, s') g(\theta, (s, s')) - \bar{g}(\theta)\|_2 \le
2 \ell(\theta) C \alpha^m$. -/
theorem norm_condSemiGrad_pow_sub_stationarySemiGrad_le
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    {π : S → ℝ} {rInf ϕInf C α : ℝ} (hr : IsRewardBounded mdp μ rInf)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (hϕ_pos : 0 ≤ ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (hmix : ∀ (s₀ : S) (m : ℕ),
      (1 / 2 : ℝ) * ∑ s : S, |((inducedMatrix mdp μ ^ m) s₀ s) - π s| ≤ C * α ^ m)
    (θ : EuclideanSpace ℝ (Fin d)) (s₀ : S) (m : ℕ) :
    ‖(∑ s : S, ∑ s' : S,
        (((inducedMatrix mdp μ) ^ m) s₀ s * inducedMatrix mdp μ s s') •
          tdSemiGrad mdp μ ϕ θ (s, s')) -
      stationarySemiGrad mdp μ π ϕ θ‖ ≤
    2 * tdGradBoundSeq rInf ϕInf θ * C * α ^ m := by
  let P := inducedMatrix mdp μ
  let G : ℝ := tdGradBoundSeq rInf ϕInf θ
  have hG_nn : 0 ≤ G := by
    dsimp [G]
    rw [tdGradBoundSeq_apply]
    rw [isRewardBounded_def] at hr
    exact add_nonneg (mul_nonneg hr.1 hϕ_pos)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg ϕInf)) (norm_nonneg θ))
  rw [stationarySemiGrad_apply, ← sum_sub_distrib]
  calc ‖∑ s : S, ((∑ s' : S, ((P ^ m) s₀ s * P s s') • tdSemiGrad mdp μ ϕ θ (s, s')) -
          (∑ s' : S, (π s * P s s') • tdSemiGrad mdp μ ϕ θ (s, s')))‖
      ≤ ∑ s : S, ‖(∑ s' : S, ((P ^ m) s₀ s * P s s') • tdSemiGrad mdp μ ϕ θ (s, s')) -
          (∑ s' : S, (π s * P s s') • tdSemiGrad mdp μ ϕ θ (s, s'))‖ := norm_sum_le _ _
    _ = ∑ s : S, ‖((P ^ m) s₀ s - π s) • ∑ s' : S, P s s' • tdSemiGrad mdp μ ϕ θ (s, s')‖ := by
        refine sum_congr rfl fun s _ ↦ ?_
        rw [← sum_sub_distrib, smul_sum]
        refine congrArg norm (sum_congr rfl fun s' _ ↦ ?_)
        rw [← sub_smul, ← sub_mul, smul_smul]
    _ = ∑ s : S, |(P ^ m) s₀ s - π s| * ‖∑ s' : S, P s s' • tdSemiGrad mdp μ ϕ θ (s, s')‖ := by
        refine sum_congr rfl fun s _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ s : S, |(P ^ m) s₀ s - π s| * G := by
        refine sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc ‖∑ s' : S, P s s' • tdSemiGrad mdp μ ϕ θ (s, s')‖
            ≤ ∑ s' : S, P s s' * ‖tdSemiGrad mdp μ ϕ θ (s, s')‖ := by
              refine (norm_sum_le _ _).trans (sum_le_sum fun s' _ ↦ ?_)
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hP.1 s s')]
          _ ≤ ∑ s' : S, P s s' * G :=
              sum_le_sum fun s' _ ↦
                mul_le_mul_of_nonneg_left (norm_tdSemiGrad_le hmdp hr hϕ_pos hϕ_bd θ (s, s'))
                  (hP.1 s s')
          _ = G := by rw [← sum_mul, hP.2 s, one_mul]
    _ = (2 * ((1 / 2 : ℝ) * ∑ s : S, |((P ^ m) s₀ s) - π s|)) * G := by
        rw [← sum_mul]
        ring
    _ ≤ (2 * (C * α ^ m)) * G :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hmix s₀ m) (by norm_num)) hG_nn
    _ = 2 * G * C * α ^ m := by ring

/-- Almost-sure conditional expectation mixing bound (`arxiv.tex`):
for $0 \le k' \le k$ and $m = k - k'$,
$\|\mathbb{E}[g(\theta_m, Z_k) - \bar{g}(\theta_m) \mid \mathcal{F}_{m-1}]\|_2
  \le 2 \ell_m C \alpha^{k'}$ a.e. -/
theorem norm_condExp_tdSemiGrad_sub_stationarySemiGrad_ae_le
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    (s₀ : S) {π : S → ℝ} {rInf ϕInf C α : ℝ} (hr : IsRewardBounded mdp μ rInf)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (hϕ_pos : 0 ≤ ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (hmix : ∀ (s₀' : S) (m' : ℕ),
      (1 / 2 : ℝ) * ∑ s : S, |((inducedMatrix mdp μ ^ m') s₀' s) - π s| ≤ C * α ^ m')
    (c : ℝ) (T k k' : ℕ) (hk' : k' ≤ k) :
    let m := k - k'
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    ∀ᵐ ω ∂μ₀,
      ‖μ₀[fun ω' ↦
          tdSemiGrad mdp μ ϕ (tdIterate mdp μ ϕ c ϕInf T ω' m) (ω' k, ω' (k + 1)) -
            stationarySemiGrad mdp μ π ϕ (tdIterate mdp μ ϕ c ϕInf T ω' m) |
          trajFiltration m] ω‖ ≤
        2 * tdGradBoundSeq rInf ϕInf (tdIterate mdp μ ϕ c ϕInf T ω m) * C * α ^ k' := by
  intro m μ₀
  have hmk : m + k' = k := Nat.sub_add_cancel hk'
  let Φ : (Fin (m + 1) → S) → S × S → EuclideanSpace ℝ (Fin d) := fun w o ↦
    let θ := tdIteratePrefix mdp μ ϕ c ϕInf T m w
    tdSemiGrad mdp μ ϕ θ o - stationarySemiGrad mdp μ π ϕ θ
  have hfn_eq :
      (fun ω' ↦ tdSemiGrad mdp μ ϕ (tdIterate mdp μ ϕ c ϕInf T ω' m) (ω' k, ω' (k + 1)) -
          stationarySemiGrad mdp μ π ϕ (tdIterate mdp μ ϕ c ϕInf T ω' m)) =
      fun ω' ↦ Φ (trajPrefix m ω') (ω' (m + k'), ω' (m + k' + 1)) := by
    ext ω'
    dsimp [Φ]
    rw [tdIterate_eq_tdIteratePrefix, hmk]
  rw [hfn_eq]
  filter_upwards [condExp_comp_trajPrefix_add_succ (inducedMatrix mdp μ) hP s₀ m k' Φ] with ω hω
  rw [hω]
  dsimp [Φ]
  rw [← tdIterate_eq_tdIteratePrefix]
  set θm := tdIterate mdp μ ϕ c ϕInf T ω m
  have hrow_sum :
      (∑ s : S, ∑ s' : S,
        (((inducedMatrix mdp μ) ^ k') (ω m) s * inducedMatrix mdp μ s s') •
          (tdSemiGrad mdp μ ϕ θm (s, s') - stationarySemiGrad mdp μ π ϕ θm)) =
      (∑ s : S, ∑ s' : S,
        (((inducedMatrix mdp μ) ^ k') (ω m) s * inducedMatrix mdp μ s s') •
          tdSemiGrad mdp μ ϕ θm (s, s')) -
        stationarySemiGrad mdp μ π ϕ θm := by
    simp_rw [smul_sub, sum_sub_distrib, ← sum_smul]
    congr 1
    have htot : ∑ s : S, ∑ s' : S,
        ((inducedMatrix mdp μ) ^ k') (ω m) s * inducedMatrix mdp μ s s' = 1 := by
      calc ∑ s : S, ∑ s' : S,
            ((inducedMatrix mdp μ) ^ k') (ω m) s * inducedMatrix mdp μ s s'
          = ∑ s : S, ((inducedMatrix mdp μ) ^ k') (ω m) s *
              ∑ s' : S, inducedMatrix mdp μ s s' :=
            sum_congr rfl fun s _ ↦ (mul_sum ..).symm
        _ = ∑ s : S, ((inducedMatrix mdp μ) ^ k') (ω m) s :=
            sum_congr rfl fun s _ ↦ by rw [hP.2 s, mul_one]
        _ = 1 := (isStochasticMatrix_pow hP k').2 _
    rw [htot, one_smul]
  rw [hrow_sum]
  exact norm_condSemiGrad_pow_sub_stationarySemiGrad_le hmdp hP hr hϕ_pos hϕ_bd hmix θm (ω m) k'

/-- Expectation bound for delayed semi-gradient difference (`arxiv.tex`): for $0 \le m \le k$
and $u = k - m$,
$\mathbb{E}[\eta_k \langle g(\theta_u, Z_k) - \bar{g}(\theta_u), \theta_u - \theta^* \rangle] \le
2 C \alpha^m \eta_k \mathbb{E}[\|\theta_u - \theta^*\| \ell_u]$. -/
theorem integral_delayed_bias_inner_le
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    (s₀ : S) {π : S → ℝ} {rInf ϕInf C α : ℝ} (hr : IsRewardBounded mdp μ rInf)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (hϕ_pos : 0 ≤ ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (hmix : ∀ (s₀' : S) (m' : ℕ),
      (1 / 2 : ℝ) * ∑ s : S, |((inducedMatrix mdp μ ^ m') s₀' s) - π s| ≤ C * α ^ m')
    (θStar : EuclideanSpace ℝ (Fin d)) (c : ℝ) (T k m : ℕ) (hmk : m ≤ k)
    (hη_nn : 0 ≤ tdStepsize c ϕInf T k) :
    let u := k - m
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    let θu := fun ω ↦ tdIterate mdp μ ϕ c ϕInf T ω u
    ∫ ω, tdStepsize c ϕInf T k *
        inner ℝ (tdSemiGrad mdp μ ϕ (θu ω) (ω k, ω (k + 1)) - stationarySemiGrad mdp μ π ϕ (θu ω))
          (θu ω - θStar) ∂μ₀ ≤
      2 * C * α ^ m * tdStepsize c ϕInf T k *
        ∫ ω, ‖θu ω - θStar‖ * tdGradBoundSeq rInf ϕInf (θu ω) ∂μ₀ := by
  intro u μ₀ θu
  have hku : u + m = k := Nat.sub_add_cancel hmk
  let Θu : (Fin (u + 1) → S) → EuclideanSpace ℝ (Fin d) := tdIteratePrefix mdp μ ϕ c ϕInf T u
  let Φ : (Fin (u + 1) → S) → S × S → ℝ := fun w o ↦
    tdStepsize c ϕInf T k *
      inner ℝ (tdSemiGrad mdp μ ϕ (Θu w) o - stationarySemiGrad mdp μ π ϕ (Θu w)) (Θu w - θStar)
  have hL_eq :
      (fun ω ↦ tdStepsize c ϕInf T k *
        inner ℝ (tdSemiGrad mdp μ ϕ (θu ω) (ω k, ω (k + 1)) - stationarySemiGrad mdp μ π ϕ (θu ω))
          (θu ω - θStar)) =
      fun ω ↦ Φ (trajPrefix u ω) (ω (u + m), ω (u + m + 1)) := by
    ext ω; dsimp [Φ, θu, Θu]; rw [tdIterate_eq_tdIteratePrefix, hku]
  rw [hL_eq, ← integral_condExp (trajFiltration_le S u),
    integral_congr_ae (condExp_comp_trajPrefix_add_succ (inducedMatrix mdp μ) hP s₀ u m Φ)]
  have hint_lhs : Integrable (fun ω ↦ ∑ s : S, ∑ s' : S,
      (((inducedMatrix mdp μ) ^ m) (ω u) s * inducedMatrix mdp μ s s') •
        Φ (trajPrefix u ω) (s, s')) μ₀ :=
    integrable_comp_trajPrefix _ hP s₀ u fun w ↦ ∑ s : S, ∑ s' : S,
      (((inducedMatrix mdp μ) ^ m) (w (Fin.last u)) s * inducedMatrix mdp μ s s') • Φ w (s, s')
  have hint_rhs : Integrable (fun ω ↦ (2 * C * α ^ m * tdStepsize c ϕInf T k) *
      (‖θu ω - θStar‖ * tdGradBoundSeq rInf ϕInf (θu ω))) μ₀ := by
    have hEq : (fun ω ↦ (2 * C * α ^ m * tdStepsize c ϕInf T k) *
        (‖θu ω - θStar‖ * tdGradBoundSeq rInf ϕInf (θu ω))) =
      fun ω ↦ (2 * C * α ^ m * tdStepsize c ϕInf T k) *
        (‖Θu (trajPrefix u ω) - θStar‖ * tdGradBoundSeq rInf ϕInf (Θu (trajPrefix u ω))) := by
      ext ω; dsimp [θu, Θu]; rw [tdIterate_eq_tdIteratePrefix]
    rw [hEq]
    exact integrable_comp_trajPrefix _ hP s₀ u fun w ↦
      (2 * C * α ^ m * tdStepsize c ϕInf T k) *
        (‖Θu w - θStar‖ * tdGradBoundSeq rInf ϕInf (Θu w))
  rw [← integral_const_mul]
  refine integral_mono hint_lhs hint_rhs fun ω ↦ ?_
  have hθ_eq : Θu (trajPrefix u ω) = θu ω :=
    (tdIterate_eq_tdIteratePrefix mdp μ ϕ c ϕInf T u ω).symm
  have htot : ∑ s : S, ∑ s' : S,
      ((inducedMatrix mdp μ) ^ m) (ω u) s * inducedMatrix mdp μ s s' = 1 := by
    calc ∑ s : S, ∑ s' : S, ((inducedMatrix mdp μ) ^ m) (ω u) s * inducedMatrix mdp μ s s'
        = ∑ s : S, ((inducedMatrix mdp μ) ^ m) (ω u) s * ∑ s' : S, inducedMatrix mdp μ s s' :=
          sum_congr rfl fun s _ ↦ (mul_sum ..).symm
      _ = ∑ s : S, ((inducedMatrix mdp μ) ^ m) (ω u) s :=
          sum_congr rfl fun s _ ↦ by rw [hP.2 s, mul_one]
      _ = 1 := (isStochasticMatrix_pow hP m).2 _
  have hlin :
      (∑ s : S, ∑ s' : S,
        (((inducedMatrix mdp μ) ^ m) (ω u) s * inducedMatrix mdp μ s s') •
          Φ (trajPrefix u ω) (s, s')) =
      tdStepsize c ϕInf T k *
        inner ℝ ((∑ s : S, ∑ s' : S,
            (((inducedMatrix mdp μ) ^ m) (ω u) s * inducedMatrix mdp μ s s') •
              tdSemiGrad mdp μ ϕ (θu ω) (s, s')) -
          stationarySemiGrad mdp μ π ϕ (θu ω)) (θu ω - θStar) := by
    dsimp only [Φ]
    rw [hθ_eq]
    have hsub :
        (∑ s : S, ∑ s' : S,
          (((inducedMatrix mdp μ) ^ m) (ω u) s * inducedMatrix mdp μ s s') •
            tdSemiGrad mdp μ ϕ (θu ω) (s, s')) - stationarySemiGrad mdp μ π ϕ (θu ω) =
        ∑ s : S, ∑ s' : S,
          (((inducedMatrix mdp μ) ^ m) (ω u) s * inducedMatrix mdp μ s s') •
            (tdSemiGrad mdp μ ϕ (θu ω) (s, s') - stationarySemiGrad mdp μ π ϕ (θu ω)) := by
      simp_rw [smul_sub, sum_sub_distrib, ← sum_smul, htot, one_smul]
    rw [hsub]
    simp only [sum_inner, inner_smul_left, RCLike.conj_to_real, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun s _ ↦ sum_congr rfl fun s' _ ↦ by ring
  rw [hlin]
  have habs_le :
      inner ℝ ((∑ s : S, ∑ s' : S,
          (((inducedMatrix mdp μ) ^ m) (ω u) s * inducedMatrix mdp μ s s') •
            tdSemiGrad mdp μ ϕ (θu ω) (s, s')) -
        stationarySemiGrad mdp μ π ϕ (θu ω)) (θu ω - θStar) ≤
      (2 * tdGradBoundSeq rInf ϕInf (θu ω) * C * α ^ m) * ‖θu ω - θStar‖ := by
    calc inner ℝ _ (θu ω - θStar)
        ≤ ‖_‖ * ‖θu ω - θStar‖ := real_inner_le_norm _ _
      _ ≤ (2 * tdGradBoundSeq rInf ϕInf (θu ω) * C * α ^ m) * ‖θu ω - θStar‖ :=
          mul_le_mul_of_nonneg_right
            (norm_condSemiGrad_pow_sub_stationarySemiGrad_le hmdp hP hr hϕ_pos hϕ_bd
              hmix (θu ω) (ω u) m) (norm_nonneg _)
  calc tdStepsize c ϕInf T k * inner ℝ _ (θu ω - θStar)
      ≤ tdStepsize c ϕInf T k *
          ((2 * tdGradBoundSeq rInf ϕInf (θu ω) * C * α ^ m) * ‖θu ω - θStar‖) :=
        mul_le_mul_of_nonneg_left habs_le hη_nn
    _ = 2 * C * α ^ m * tdStepsize c ϕInf T k *
          (‖θu ω - θStar‖ * tdGradBoundSeq rInf ϕInf (θu ω)) := by ring

end TotalVariationBound

/-! ### 4. Conditional Scalar Bias Lipschitz Bound (`lem:lipschitz_TD`) -/

section LipschitzTD
variable {S A : Type*} [Fintype S] [Fintype A] {d : ℕ}

/-- Local Lipschitz bound on the conditional scalar bias
$\Xi(\theta, s) = \langle \mathbb{E}[g(\theta, (s, s')) \mid s] - \bar{g}(\theta),
\theta - \theta^* \rangle$ (`arxiv.tex`). -/
theorem abs_biasXi_sub_le
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    {π : S → ℝ} (hπ_prob : IsProbDist π)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} {ϕInf : ℝ}
    (hϕ_pos : 0 ≤ ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (θ θ' θStar : EuclideanSpace ℝ (Fin d)) (s : S) {ℓ : ℝ}
    (hbd : ∀ o : S × S, ‖tdSemiGrad mdp μ ϕ θ o‖ ≤ ℓ) :
    |inner ℝ (condSemiGrad mdp μ ϕ θ s - stationarySemiGrad mdp μ π ϕ θ) (θ - θStar) -
        inner ℝ (condSemiGrad mdp μ ϕ θ' s - stationarySemiGrad mdp μ π ϕ θ') (θ' - θStar)| ≤
      (2 * ℓ + 4 * ϕInf ^ 2 * ‖θ' - θStar‖) * ‖θ - θ'‖ := by
  generalize hdk_def : condSemiGrad mdp μ ϕ θ s - stationarySemiGrad mdp μ π ϕ θ = dk
  generalize hdk'_def : condSemiGrad mdp μ ϕ θ' s - stationarySemiGrad mdp μ π ϕ θ' = dk'
  have hcond_bd : ‖condSemiGrad mdp μ ϕ θ s‖ ≤ ℓ := by
    rw [condSemiGrad_apply]
    calc ‖∑ s' : S, inducedMatrix mdp μ s s' • tdSemiGrad mdp μ ϕ θ (s, s')‖
        ≤ ∑ s' : S, inducedMatrix mdp μ s s' * ‖tdSemiGrad mdp μ ϕ θ (s, s')‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun s' _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hP.1 s s')]
      _ ≤ ∑ s' : S, inducedMatrix mdp μ s s' * ℓ :=
          sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hbd (s, s')) (hP.1 s s')
      _ = ℓ := by rw [← sum_mul, hP.2 s, one_mul]
  have hbar_bd : ‖stationarySemiGrad mdp μ π ϕ θ‖ ≤ ℓ := by
    rw [stationarySemiGrad_apply]
    calc ‖∑ s₁ : S, ∑ s₂ : S,
            (π s₁ * inducedMatrix mdp μ s₁ s₂) • tdSemiGrad mdp μ ϕ θ (s₁, s₂)‖
        ≤ ∑ s₁ : S, ∑ s₂ : S,
            (π s₁ * inducedMatrix mdp μ s₁ s₂) * ‖tdSemiGrad mdp μ ϕ θ (s₁, s₂)‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun s₁ _ ↦ ?_)
          refine (norm_sum_le _ _).trans (sum_le_sum fun s₂ _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (hπ_prob.nonneg s₁) (hP.1 s₁ s₂))]
      _ ≤ ∑ s₁ : S, ∑ s₂ : S, (π s₁ * inducedMatrix mdp μ s₁ s₂) * ℓ :=
          sum_le_sum fun s₁ _ ↦ sum_le_sum fun s₂ _ ↦
            mul_le_mul_of_nonneg_left (hbd (s₁, s₂))
              (mul_nonneg (hπ_prob.nonneg s₁) (hP.1 s₁ s₂))
      _ = ℓ := by
          calc ∑ s₁ : S, ∑ s₂ : S, (π s₁ * inducedMatrix mdp μ s₁ s₂) * ℓ
              = ∑ s₁ : S, π s₁ * (∑ s₂ : S, inducedMatrix mdp μ s₁ s₂) * ℓ := by
                refine sum_congr rfl fun s₁ _ ↦ ?_; rw [← sum_mul, ← mul_sum]
            _ = (∑ s₁ : S, π s₁) * ℓ := by
                rw [← sum_mul]
                congr 1
                refine sum_congr rfl fun s₁ _ ↦ by rw [hP.2 s₁, mul_one]
            _ = ℓ := by rw [hπ_prob.sum_eq_one, one_mul]
  have hdk_bd : ‖dk‖ ≤ 2 * ℓ := by
    rw [← hdk_def]
    calc ‖condSemiGrad mdp μ ϕ θ s - stationarySemiGrad mdp μ π ϕ θ‖
        ≤ ‖condSemiGrad mdp μ ϕ θ s‖ + ‖stationarySemiGrad mdp μ π ϕ θ‖ := norm_sub_le _ _
      _ ≤ ℓ + ℓ := add_le_add hcond_bd hbar_bd
      _ = 2 * ℓ := by ring
  have hcond_lip : ‖condSemiGrad mdp μ ϕ θ s - condSemiGrad mdp μ ϕ θ' s‖ ≤
      2 * ϕInf ^ 2 * ‖θ - θ'‖ := by
    rw [condSemiGrad_apply, condSemiGrad_apply, ← sum_sub_distrib]
    calc ‖∑ s' : S, (inducedMatrix mdp μ s s' • tdSemiGrad mdp μ ϕ θ (s, s') -
            inducedMatrix mdp μ s s' • tdSemiGrad mdp μ ϕ θ' (s, s'))‖
        ≤ ∑ s' : S, inducedMatrix mdp μ s s' *
            ‖tdSemiGrad mdp μ ϕ θ (s, s') - tdSemiGrad mdp μ ϕ θ' (s, s')‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun s' _ ↦ ?_)
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hP.1 s s')]
      _ ≤ ∑ s' : S, inducedMatrix mdp μ s s' * (2 * ϕInf ^ 2 * ‖θ - θ'‖) :=
          sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
            (norm_tdSemiGrad_sub_le hmdp μ hϕ_pos hϕ_bd θ θ' (s, s')) (hP.1 s s')
      _ = 2 * ϕInf ^ 2 * ‖θ - θ'‖ := by rw [← sum_mul, hP.2 s, one_mul]
  have hdiff_d : ‖dk - dk'‖ ≤ 4 * ϕInf ^ 2 * ‖θ - θ'‖ := by
    rw [← hdk_def, ← hdk'_def]
    have heq :
        (condSemiGrad mdp μ ϕ θ s - stationarySemiGrad mdp μ π ϕ θ) -
          (condSemiGrad mdp μ ϕ θ' s - stationarySemiGrad mdp μ π ϕ θ') =
        (condSemiGrad mdp μ ϕ θ s - condSemiGrad mdp μ ϕ θ' s) -
          (stationarySemiGrad mdp μ π ϕ θ - stationarySemiGrad mdp μ π ϕ θ') := by abel
    rw [heq]
    calc ‖(condSemiGrad mdp μ ϕ θ s - condSemiGrad mdp μ ϕ θ' s) -
            (stationarySemiGrad mdp μ π ϕ θ - stationarySemiGrad mdp μ π ϕ θ')‖
        ≤ ‖condSemiGrad mdp μ ϕ θ s - condSemiGrad mdp μ ϕ θ' s‖ +
            ‖stationarySemiGrad mdp μ π ϕ θ - stationarySemiGrad mdp μ π ϕ θ'‖ :=
          norm_sub_le _ _
      _ ≤ 2 * ϕInf ^ 2 * ‖θ - θ'‖ + 2 * ϕInf ^ 2 * ‖θ - θ'‖ :=
          add_le_add hcond_lip (norm_stationarySemiGrad_sub_le hmdp hP hπ_prob hϕ_pos hϕ_bd θ θ')
      _ = 4 * ϕInf ^ 2 * ‖θ - θ'‖ := by ring
  have hsplit : inner ℝ dk (θ - θStar) - inner ℝ dk' (θ' - θStar) =
      inner ℝ dk (θ - θ') + inner ℝ (dk - dk') (θ' - θStar) := by
    have h1 : θ - θStar = (θ - θ') + (θ' - θStar) := by abel
    rw [h1, inner_add_right, inner_sub_left]
    ring
  rw [hsplit]
  calc |inner ℝ dk (θ - θ') + inner ℝ (dk - dk') (θ' - θStar)|
      ≤ |inner ℝ dk (θ - θ')| + |inner ℝ (dk - dk') (θ' - θStar)| := abs_add_le _ _
    _ ≤ ‖dk‖ * ‖θ - θ'‖ + ‖dk - dk'‖ * ‖θ' - θStar‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ (2 * ℓ) * ‖θ - θ'‖ + (4 * ϕInf ^ 2 * ‖θ' - θStar‖) * ‖θ - θ'‖ := by
        refine add_le_add (mul_le_mul_of_nonneg_right hdk_bd (norm_nonneg _)) ?_
        calc ‖dk - dk'‖ * ‖θ' - θStar‖
            ≤ (4 * ϕInf ^ 2 * ‖θ - θ'‖) * ‖θ' - θStar‖ :=
              mul_le_mul_of_nonneg_right hdiff_d (norm_nonneg _)
          _ = (4 * ϕInf ^ 2 * ‖θ' - θStar‖) * ‖θ - θ'‖ := by ring
    _ = (2 * ℓ + 4 * ϕInf ^ 2 * ‖θ' - θStar‖) * ‖θ - θ'‖ := by ring

/-- One-step conditional expectation of $g(\Theta(s_0, \dots, s_k), Z_k)$ given $\mathcal{F}_{k-1}$
equals `condSemiGrad` evaluated at $\Theta(s_0, \dots, s_k)$ and $s_k$ a.e. -/
theorem condExp_tdSemiGrad_eq_condSemiGrad
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [DecidableEq S]
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (Θ : (Fin (k + 1) → S) → EuclideanSpace ℝ (Fin d)) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    μ₀[fun ω ↦ tdSemiGrad mdp μ ϕ (Θ (trajPrefix k ω)) (ω k, ω (k + 1)) | trajFiltration k] =ᵐ[μ₀]
      fun ω ↦ condSemiGrad mdp μ ϕ (Θ (trajPrefix k ω)) (ω k) := by
  intro μ₀
  let Φ : (Fin (k + 1) → S) → S × S → EuclideanSpace ℝ (Fin d) := fun w o ↦
    tdSemiGrad mdp μ ϕ (Θ w) o
  have hce := condExp_comp_trajPrefix_add_succ (inducedMatrix mdp μ) hP s₀ k 0 Φ
  simp only [Nat.add_zero] at hce
  filter_upwards [hce] with ω hω
  rw [hω]
  dsimp [Φ]
  rw [condSemiGrad_apply]
  simp only [pow_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s' _ ↦ ?_
  simp

/-- Almost-sure conditional-expectation form of the local Lipschitz bound on $\Xi(\theta, Z_k)$
at `trajFiltration k` (`arxiv.tex`). -/
theorem abs_condExp_biasXi_sub_ae_le
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [DecidableEq S]
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    {π : S → ℝ} (hπ_prob : IsProbDist π)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} {ϕInf : ℝ}
    (hϕ_pos : 0 ≤ ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (θ θ' θStar : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ}
    (hbd : ∀ o : S × S, ‖tdSemiGrad mdp μ ϕ θ o‖ ≤ ℓ) (k : ℕ) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    ∀ᵐ ω ∂μ₀,
      |inner ℝ (μ₀[fun ω' ↦ tdSemiGrad mdp μ ϕ θ (ω' k, ω' (k + 1)) | trajFiltration k] ω -
            stationarySemiGrad mdp μ π ϕ θ) (θ - θStar) -
          inner ℝ (μ₀[fun ω' ↦ tdSemiGrad mdp μ ϕ θ' (ω' k, ω' (k + 1)) | trajFiltration k] ω -
            stationarySemiGrad mdp μ π ϕ θ') (θ' - θStar)| ≤
        (2 * ℓ + 4 * ϕInf ^ 2 * ‖θ' - θStar‖) * ‖θ - θ'‖ := by
  intro μ₀
  have h1 := condExp_tdSemiGrad_eq_condSemiGrad mdp μ hP s₀ ϕ k (fun _ ↦ θ)
  have h2 := condExp_tdSemiGrad_eq_condSemiGrad mdp μ hP s₀ ϕ k (fun _ ↦ θ')
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [hω1, hω2]
  exact abs_biasXi_sub_le hmdp hP hπ_prob hϕ_pos hϕ_bd θ θ' θStar (ω k) hbd

end LipschitzTD

end Papers.arxiv_2506_01052
