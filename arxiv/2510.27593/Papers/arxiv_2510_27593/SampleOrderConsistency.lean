module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derik T. Boonstra, Rakheon Kim, Dean M.
   Young, "Subspace Ordering for Maximum Response Preservation in Sufficient Dimension
   Reduction", arXiv:2510.27593 (v2), https://arxiv.org/abs/2510.27593. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27593.RankConsistency
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Moments.Covariance
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance

/-!
# Sample Rank-Order Consistency of $T_j$ and $F_j$ (`thm:T_rank`, `thm:F_rank`)

Formalizes the asymptotic rank-order consistency of the empirical subspace ordering criteria $T_j$
and $F_j$ under Model Conditions (C1)–(C3) (`arXiv:2510.27593v2`, Sections 3.2 and 4):

- Consistency of projected sample means $\bar{x}_{hj}^* \xrightarrow{P} \mathbf{v}_j^\top
  \boldsymbol{\mu}_h$ and projected sample variances $s_{hj}^{2*} \xrightarrow{P}
  \mathbf{v}_j^\top \boldsymbol{\Sigma}_h \mathbf{v}_j$.
- Consistency of $T_j \xrightarrow{P} \Delta_j$ and $F_j \xrightarrow{P} \Psi_j$.
- **Theorem 3 (`thm:T_rank`)**: Under Conditions (C1)–(C3) and $\varepsilon$-separated
  $\Delta_1, \ldots, \Delta_p$,
  $\mathbb{P}(\mathcal{R}(T_1, \ldots, T_p) = \mathcal{R}(\Delta_1, \ldots, \Delta_p)) \to 1$.
- **Theorem 5 (`thm:F_rank`)**: Under Conditions (C1)–(C3) and $\varepsilon$-separated
  $\Psi_1, \ldots, \Psi_p$,
  $\mathbb{P}(\mathcal{R}(F_1, \ldots, F_p) = \mathcal{R}(\Psi_1, \ldots, \Psi_p)) \to 1$.

## Main declarations

- `Papers.arxiv_2510_27593.PopulationModelC123.covMatrix_eq`
- `Papers.arxiv_2510_27593.tendstoInMeasure_sampleProjectedMean`
- `Papers.arxiv_2510_27593.tendstoInMeasure_sampleProjectedVar`
- `Papers.arxiv_2510_27593.tendstoInMeasure_sampleProjectedT`
- `Papers.arxiv_2510_27593.tendstoInMeasure_sampleProjectedF`
- `Papers.arxiv_2510_27593.tendsto_prob_rankOrder_sampleProjectedT` (Theorem 3)
- `Papers.arxiv_2510_27593.tendsto_prob_rankOrder_sampleProjectedF` (Theorem 5)
- `Papers.arxiv_2510_27593.exists_populationModelC123_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.27593v2`):
- Section 3.2: `tendsto_prob_rankOrder_sampleProjectedT`.
- Section 4: `tendsto_prob_rankOrder_sampleProjectedF`.

## Source notes

The population-score separation hypothesis `hsep` from Lemma 4 (`lemma:rank`) is indispensable in
Theorems 3 and 5: when distinct directions share equal population scores (for example,
$\boldsymbol{\mu}_1 = \boldsymbol{\mu}_2 = \mathbf{0}$), the unguarded conclusions fail
(`counterexample_hsep_tie_thm3_and_thm5` and `refutes_unguarded_thm3_thm5_without_hsep` in
`Papers/arxiv_2510_27593/RankTieCounterexample.lean`, documented in
`Papers/arxiv_2510_27593/README.md` `## Formalization Notes` #5).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27593

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

section Theorems3And5

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The covariance matrix of the pushforward noise distribution `P.map (M.eps h 0)` equals
`Sigma h`. -/
theorem PopulationModelC123.covMatrix_eq {ι : Type*} [Finite ι] {H : ℕ} {pi : Fin H → ℝ}
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (M : PopulationModelC123 H P pi μ Sigma) (h : Fin H) :
    TauCeti.covMatrix (P.map (M.eps h 0)) = Sigma h := by
  have := Fintype.ofFinite ι
  ext a b
  rw [TauCeti.covMatrix_apply]
  have ha_meas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ ι ↦ z a) (P.map (M.eps h 0)) :=
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) a).aestronglyMeasurable
  have hb_meas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ ι ↦ z b) (P.map (M.eps h 0)) :=
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) b).aestronglyMeasurable
  rw [ProbabilityTheory.covariance_map_fun ha_meas hb_meas (M.meas_eps h 0).aemeasurable]
  change cov[fun ω ↦ (M.eps h 0 ω).ofLp a, fun ω ↦ (M.eps h 0 ω).ofLp b; P] = Sigma h a b
  rw [ProbabilityTheory.covariance_eq_sub (M.memLp_two h a) (M.memLp_two h b)]
  have hcov : ∫ ω, (M.eps h 0 ω).ofLp a * (M.eps h 0 ω).ofLp b ∂P = Sigma h a b :=
    M.cov_eq h a b
  have hma : ∫ ω, (M.eps h 0 ω).ofLp a ∂P = 0 := M.mean_zero h a
  have hmb : ∫ ω, (M.eps h 0 ω).ofLp b ∂P = 0 := M.mean_zero h b
  change (∫ ω, (M.eps h 0 ω).ofLp a * (M.eps h 0 ω).ofLp b ∂P) -
      (∫ ω, (M.eps h 0 ω).ofLp a ∂P) * (∫ ω, (M.eps h 0 ω).ofLp b ∂P) = Sigma h a b
  rw [hcov, hma, hmb, mul_zero, sub_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] in
private lemma tendstoInMeasure_finset_sum_const {α : Type*} (s : Finset α)
    {f : α → ℕ → Ω → ℝ} {c : α → ℝ}
    (hf : ∀ i ∈ s, TendstoInMeasure P (f i) atTop (fun _ ↦ c i)) :
    TendstoInMeasure P (fun n ω ↦ ∑ i ∈ s, f i n ω) atTop (fun _ ↦ ∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    simp [not_le.mpr hε]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact tendstoInMeasure_add_const (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [Fintype ι] [DecidableEq ι] in
private lemma tendstoInMeasure_coord_mean {ι : Type*} [Finite ι] {H : ℕ} {pi : Fin H → ℝ}
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (M : PopulationModelC123 H P pi μ Sigma) (h : Fin H) (a : ι) :
    TendstoInMeasure P
      (fun n ω ↦ (∑ i ∈ Finset.range (M.sampleSize h n), (M.eps h i ω).ofLp a) /
        (M.sampleSize h n : ℝ))
      atTop (fun _ ↦ 0) := by
  have := Fintype.ofFinite ι
  have hmeas : ∀ i, Measurable (fun ω ↦ (M.eps h i ω).ofLp a) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) a).measurable.comp (M.meas_eps h i)
  have hindep : iIndepFun (fun i ω ↦ (M.eps h i ω).ofLp a) P :=
    (M.indep_eps h).comp (fun _ x ↦ x.ofLp a)
      (fun _ ↦ (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) a).measurable)
  have hident : ∀ i, IdentDistrib (fun ω ↦ (M.eps h i ω).ofLp a)
      (fun ω ↦ (M.eps h 0 ω).ofLp a) P P := fun i ↦
    (M.ident_eps h i).comp (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) a).measurable
  have hint : Integrable (fun ω ↦ (M.eps h 0 ω).ofLp a) P :=
    (M.memLp_two h a).integrable one_le_two
  simpa [M.mean_zero h a] using
    tendstoInMeasure_sampleMean_of_iIndepFun_integrable (M.tendsto_sampleSize h)
      hmeas hindep hident hint

omit [Fintype ι] [DecidableEq ι] in
private lemma tendstoInMeasure_coord_prod_mean {ι : Type*} [Finite ι] {H : ℕ} {pi : Fin H → ℝ}
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (M : PopulationModelC123 H P pi μ Sigma) (h : Fin H) (a b : ι) :
    TendstoInMeasure P
      (fun n ω ↦ (∑ i ∈ Finset.range (M.sampleSize h n),
        (M.eps h i ω).ofLp a * (M.eps h i ω).ofLp b) / (M.sampleSize h n : ℝ))
      atTop (fun _ ↦ Sigma h a b) := by
  have := Fintype.ofFinite ι
  let g : EuclideanSpace ℝ ι → ℝ := fun x ↦ x.ofLp a * x.ofLp b
  have hg_meas : Measurable g :=
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) a).measurable.mul
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) b).measurable)
  have hint : Integrable (fun ω ↦ g (M.eps h 0 ω)) P :=
    (M.memLp_two h a).integrable_mul (M.memLp_two h b)
  simpa [g, M.cov_eq h a b] using
    tendstoInMeasure_sampleMean_of_iIndepFun_integrable (M.tendsto_sampleSize h)
      (fun i ↦ hg_meas.comp (M.meas_eps h i))
      ((M.indep_eps h).comp (fun _ ↦ g) (fun _ ↦ hg_meas))
      (fun i ↦ (M.ident_eps h i).comp hg_meas) hint

omit [DecidableEq ι] in
/-- Consistency of the projected sample mean:
$\bar{x}_{hj}^{*(n)} \xrightarrow{P} \mathbf{v}_j^\top \boldsymbol{\mu}_h$. -/
theorem tendstoInMeasure_sampleProjectedMean {H : ℕ} {pi : Fin H → ℝ}
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (M : PopulationModelC123 H P pi μ Sigma) (h : Fin H)
    {vHat : ℕ → Ω → EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ ι}
    (hv : TendstoInMeasure P vHat atTop (fun _ ↦ v)) :
    TendstoInMeasure P (fun n ω ↦ sampleProjectedMean (fun i ↦ M.obs h n i ω) (vHat n ω))
      atTop (fun _ ↦ ⟪v, μ h⟫) := by
  have hv_coord : ∀ a : ι,
      TendstoInMeasure P (fun n ω ↦ (vHat n ω).ofLp a) atTop (fun _ ↦ v.ofLp a) := by
    intro a
    rw [tendstoInMeasure_iff_norm] at hv ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hv ε hε)
      (fun _ ↦ zero_le)
      (fun n ↦ measure_mono fun ω hω ↦ ?_)
    simp only [mem_ofPred_eq] at hω ⊢
    have hle : ‖(vHat n ω - v).ofLp a‖ ≤ ‖vHat n ω - v‖ :=
      PiLp.norm_apply_le (vHat n ω - v) a
    exact hω.trans hle
  have hexpand : ∀ᶠ n in atTop, ∀ ω,
      sampleProjectedMean (fun i ↦ M.obs h n i ω) (vHat n ω) =
        ∑ a : ι, (vHat n ω).ofLp a *
          ((μ h).ofLp a + (∑ i ∈ Finset.range (M.sampleSize h n), (M.eps h i ω).ofLp a) /
            (M.sampleSize h n : ℝ)) := by
    filter_upwards [(M.tendsto_sampleSize h).eventually_gt_atTop 0] with n hn ω
    have hne : (M.sampleSize h n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [sampleProjectedMean_def, ProbabilityTheory.sampleMean_apply,
      PopulationModelC123.obs_def, Fintype.card_fin, PiLp.inner_apply, PiLp.add_apply,
      RCLike.inner_apply, conj_trivial]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∑ a : ι, ((μ h).ofLp a + (M.eps h j ω).ofLp a) *
      (vHat n ω).ofLp a)]
    rw [Finset.sum_comm]
    simp_rw [add_mul, Finset.sum_add_distrib, add_div, Finset.sum_div]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [mul_div_right_comm]
    rw [← Finset.sum_mul]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    simp_rw [mul_div_assoc]
    rw [← Finset.mul_sum]
    ring
  have htarget : ⟪v, μ h⟫ = ∑ a : ι, v.ofLp a * (μ h).ofLp a := by
    simp [PiLp.inner_apply, mul_comm]
  rw [htarget]
  have hterm : ∀ a : ι,
      TendstoInMeasure P
        (fun n ω ↦ (vHat n ω).ofLp a *
          ((μ h).ofLp a + (∑ i ∈ Finset.range (M.sampleSize h n), (M.eps h i ω).ofLp a) /
            (M.sampleSize h n : ℝ)))
        atTop (fun _ ↦ v.ofLp a * (μ h).ofLp a) := by
    intro a
    have hsum := tendstoInMeasure_const_add (c := (μ h).ofLp a)
      (tendstoInMeasure_coord_mean M h a)
    simpa [add_zero] using tendstoInMeasure_mul_const (hv_coord a) hsum
  refine (tendstoInMeasure_finset_sum_const Finset.univ fun a _ ↦ hterm a).congr' ?_
    EventuallyEq.rfl
  filter_upwards [hexpand] with n hn
  exact EventuallyEq.of_eq (funext fun ω ↦ (hn ω).symm)

/-- Consistency of the projected sample variance:
$s_{hj}^{2*(n)} \xrightarrow{P} \mathbf{v}_j^\top \boldsymbol{\Sigma}_h \mathbf{v}_j$. -/
theorem tendstoInMeasure_sampleProjectedVar {H : ℕ} {pi : Fin H → ℝ}
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (M : PopulationModelC123 H P pi μ Sigma) (h : Fin H)
    {vHat : ℕ → Ω → EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ ι}
    (hv : TendstoInMeasure P vHat atTop (fun _ ↦ v)) :
    TendstoInMeasure P (fun n ω ↦ sampleProjectedVar (fun i ↦ M.obs h n i ω) (vHat n ω))
      atTop (fun _ ↦ ⟪v, (Sigma h).toEuclideanLin v⟫) := by
  have hv_coord : ∀ a : ι,
      TendstoInMeasure P (fun n ω ↦ (vHat n ω).ofLp a) atTop (fun _ ↦ v.ofLp a) := by
    intro a
    rw [tendstoInMeasure_iff_norm] at hv ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hv ε hε)
      (fun _ ↦ zero_le)
      (fun n ↦ measure_mono fun ω hω ↦ ?_)
    simp only [mem_ofPred_eq] at hω ⊢
    exact hω.trans (PiLp.norm_apply_le (vHat n ω - v) a)
  let mEps : ℕ → ι → Ω → ℝ := fun n a ω ↦
    (∑ i ∈ Finset.range (M.sampleSize h n), (M.eps h i ω).ofLp a) / (M.sampleSize h n : ℝ)
  let sEps : ℕ → ι → ι → Ω → ℝ := fun n a b ω ↦
    (∑ i ∈ Finset.range (M.sampleSize h n),
      (M.eps h i ω).ofLp a * (M.eps h i ω).ofLp b) / (M.sampleSize h n : ℝ)
  let factor : ℕ → ℝ := fun n ↦ (M.sampleSize h n : ℝ) / ((M.sampleSize h n : ℝ) - 1)
  have hfactor : Tendsto factor atTop (𝓝 1) := by
    have hnat : Tendsto (fun n ↦ (M.sampleSize h n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (M.tendsto_sampleSize h)
    have hsub : Tendsto (fun n ↦ (M.sampleSize h n : ℝ) - 1) atTop atTop :=
      hnat.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun n ↦ 1 / ((M.sampleSize h n : ℝ) - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsub
    have heq : ∀ᶠ n in atTop, factor n = 1 + 1 / ((M.sampleSize h n : ℝ) - 1) := by
      filter_upwards [hnat.eventually_gt_atTop 1] with n hn
      dsimp [factor]
      have hne : (M.sampleSize h n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [tendsto_congr' heq]
    simpa using tendsto_const_nhds.add hinv
  have hexpand : ∀ᶠ n in atTop, ∀ ω,
      sampleProjectedVar (fun i ↦ M.obs h n i ω) (vHat n ω) =
        factor n * ∑ a : ι, ∑ b : ι,
          (vHat n ω).ofLp a * (vHat n ω).ofLp b * (sEps n a b ω - mEps n a ω * mEps n b ω) := by
    filter_upwards [(M.tendsto_sampleSize h).eventually_gt_atTop 1] with n hn ω
    have hn_pos : (0 : ℝ) < M.sampleSize h n := by exact_mod_cast (zero_lt_one.trans hn)
    have hn1_ne : (M.sampleSize h n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < M.sampleSize h n := by exact_mod_cast hn
      linarith
    simp only [sampleProjectedVar_def, ProbabilityTheory.sampleSumSqDev_apply,
      ProbabilityTheory.sampleMean_apply, PopulationModelC123.obs_def, factor, sEps, mEps,
      Fintype.card_fin]
    have hdiff : ∀ i : Fin (M.sampleSize h n),
        ⟪vHat n ω, μ h + M.eps h i.1 ω⟫ -
          (∑ j : Fin (M.sampleSize h n), ⟪vHat n ω, μ h + M.eps h j.1 ω⟫) /
            (M.sampleSize h n : ℝ) =
        ∑ a : ι, (vHat n ω).ofLp a * ((M.eps h i.1 ω).ofLp a -
          (∑ j ∈ Finset.range (M.sampleSize h n), (M.eps h j ω).ofLp a) /
            (M.sampleSize h n : ℝ)) := by
      intro i
      simp only [PiLp.inner_apply, PiLp.add_apply, RCLike.inner_apply, conj_trivial]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∑ a : ι, ((μ h).ofLp a + (M.eps h j ω).ofLp a) *
        (vHat n ω).ofLp a)]
      rw [Finset.sum_comm]
      simp_rw [add_mul, Finset.sum_add_distrib, add_div, Finset.sum_div]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [mul_div_right_comm]
      rw [← Finset.sum_mul]
      have hne : (M.sampleSize h n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
      ring
    simp_rw [hdiff]
    have hsq_sum :
        (∑ i : Fin (M.sampleSize h n),
          (∑ a : ι, (vHat n ω).ofLp a * ((M.eps h i.1 ω).ofLp a - mEps n a ω)) ^ 2) /
          (M.sampleSize h n : ℝ) =
        ∑ a : ι, ∑ b : ι,
          (vHat n ω).ofLp a * (vHat n ω).ofLp b * (sEps n a b ω - mEps n a ω * mEps n b ω) := by
      have hexp_i : ∀ i : Fin (M.sampleSize h n),
          (∑ a : ι, (vHat n ω).ofLp a * ((M.eps h i.1 ω).ofLp a - mEps n a ω)) ^ 2 =
            ∑ a : ι, ∑ b : ι, (vHat n ω).ofLp a * (vHat n ω).ofLp b *
              (((M.eps h i.1 ω).ofLp a - mEps n a ω) * ((M.eps h i.1 ω).ofLp b - mEps n b ω)) := by
        intro i
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      simp_rw [hexp_i]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin (M.sampleSize h n)))]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp_rw [← Finset.mul_sum, mul_div_assoc]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun x ↦
        ((M.eps h x ω).ofLp a - mEps n a ω) * ((M.eps h x ω).ofLp b - mEps n b ω))]
      dsimp [sEps, mEps]
      have hne : (M.sampleSize h n : ℝ) ≠ 0 := hn_pos.ne'
      have hsum_id :
          ∑ x ∈ Finset.range (M.sampleSize h n),
            ((M.eps h x ω).ofLp a -
              (∑ j ∈ Finset.range (M.sampleSize h n), (M.eps h j ω).ofLp a) /
                (M.sampleSize h n : ℝ)) *
            ((M.eps h x ω).ofLp b -
              (∑ j ∈ Finset.range (M.sampleSize h n), (M.eps h j ω).ofLp b) /
                (M.sampleSize h n : ℝ)) =
          (∑ x ∈ Finset.range (M.sampleSize h n), (M.eps h x ω).ofLp a * (M.eps h x ω).ofLp b) -
            ((∑ j ∈ Finset.range (M.sampleSize h n), (M.eps h j ω).ofLp a) *
              (∑ j ∈ Finset.range (M.sampleSize h n), (M.eps h j ω).ofLp b)) /
              (M.sampleSize h n : ℝ) := by
        simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
        ring
      rw [hsum_id]
      field_simp
    dsimp [mEps, sEps] at hsq_sum
    have hne : (M.sampleSize h n : ℝ) ≠ 0 := hn_pos.ne'
    calc (∑ i : Fin (M.sampleSize h n),
            (∑ a : ι, (vHat n ω).ofLp a * ((M.eps h i.1 ω).ofLp a -
              (∑ j ∈ Finset.range (M.sampleSize h n), (M.eps h j ω).ofLp a) /
                (M.sampleSize h n : ℝ))) ^ 2) / ((M.sampleSize h n : ℝ) - 1)
      _ = ((M.sampleSize h n : ℝ) *
            ((∑ i : Fin (M.sampleSize h n),
              (∑ a : ι, (vHat n ω).ofLp a * ((M.eps h i.1 ω).ofLp a -
                (∑ j ∈ Finset.range (M.sampleSize h n), (M.eps h j ω).ofLp a) /
                  (M.sampleSize h n : ℝ))) ^ 2) / (M.sampleSize h n : ℝ))) /
            ((M.sampleSize h n : ℝ) - 1) := by
            rw [mul_div_cancel₀ _ hne]
      _ = ((M.sampleSize h n : ℝ) / ((M.sampleSize h n : ℝ) - 1)) *
            ((∑ i : Fin (M.sampleSize h n),
              (∑ a : ι, (vHat n ω).ofLp a * ((M.eps h i.1 ω).ofLp a -
                (∑ j ∈ Finset.range (M.sampleSize h n), (M.eps h j ω).ofLp a) /
                  (M.sampleSize h n : ℝ))) ^ 2) / (M.sampleSize h n : ℝ)) := by
            ring
      _ = (M.sampleSize h n : ℝ) / ((M.sampleSize h n : ℝ) - 1) *
            ∑ a : ι, ∑ b : ι, (vHat n ω).ofLp a * (vHat n ω).ofLp b *
              ((∑ i ∈ Finset.range (M.sampleSize h n),
                  (M.eps h i ω).ofLp a * (M.eps h i ω).ofLp b) / (M.sampleSize h n : ℝ) -
                (∑ i ∈ Finset.range (M.sampleSize h n), (M.eps h i ω).ofLp a) /
                  (M.sampleSize h n : ℝ) *
                ((∑ i ∈ Finset.range (M.sampleSize h n), (M.eps h i ω).ofLp b) /
                  (M.sampleSize h n : ℝ))) := by
            rw [hsq_sum]
  have htarget : ⟪v, (Sigma h).toEuclideanLin v⟫ =
      1 * ∑ a : ι, ∑ b : ι, v.ofLp a * v.ofLp b * Sigma h a b := by
    have hlin_apply : ∀ a : ι,
        ((Sigma h).toEuclideanLin v).ofLp a = ∑ b : ι, Sigma h a b * v.ofLp b := fun _ ↦ rfl
    simp only [one_mul, PiLp.inner_apply, hlin_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hterm : ∀ a b : ι,
      TendstoInMeasure P
        (fun n ω ↦ (vHat n ω).ofLp a * (vHat n ω).ofLp b *
          (sEps n a b ω - mEps n a ω * mEps n b ω))
        atTop (fun _ ↦ v.ofLp a * v.ofLp b * Sigma h a b) := by
    intro a b
    have hvv := tendstoInMeasure_mul_const (hv_coord a) (hv_coord b)
    have hprod_mean := tendstoInMeasure_mul_const
      (tendstoInMeasure_coord_mean M h a) (tendstoInMeasure_coord_mean M h b)
    have hcov := tendstoInMeasure_sub_const
      (tendstoInMeasure_coord_prod_mean M h a b) hprod_mean
    simpa using tendstoInMeasure_mul_const hvv hcov
  have hdouble :
      TendstoInMeasure P
        (fun n ω ↦ ∑ a : ι, ∑ b : ι,
          (vHat n ω).ofLp a * (vHat n ω).ofLp b * (sEps n a b ω - mEps n a ω * mEps n b ω))
        atTop (fun _ ↦ ∑ a : ι, ∑ b : ι, v.ofLp a * v.ofLp b * Sigma h a b) := by
    refine tendstoInMeasure_finset_sum_const Finset.univ fun a _ ↦ ?_
    exact tendstoInMeasure_finset_sum_const Finset.univ fun b _ ↦ hterm a b
  have hprod := tendstoInMeasure_mul_const
    (tendstoInMeasure_of_tendsto_const (P := P) hfactor) hdouble
  rw [htarget]
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [hexpand] with n hn
  exact EventuallyEq.of_eq (funext fun ω ↦ (hn ω).symm)

private lemma posDef_quadForm_pos_rank {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    0 < ⟪v, A.toEuclideanLin v⟫ := by
  have hv_lp : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective _ h)
  have hpos := hA.re_dotProduct_pos hv_lp
  have hlin : ∀ i : ι, (A.toEuclideanLin v).ofLp i = ∑ j : ι, A i j * v.ofLp j := fun _ ↦ rfl
  simpa [PiLp.inner_apply, hlin, Matrix.mulVec, dotProduct, mul_comm] using hpos

/-- Consistency of $T_j$: under Conditions (C1)–(C3) and $\widehat{\mathbf{v}}_j \xrightarrow{P}
\mathbf{v}_j \ne \mathbf{0}$, $T_j \xrightarrow{P} \Delta_j$. -/
theorem tendstoInMeasure_sampleProjectedT {pi : Fin 2 → ℝ}
    {μ : Fin 2 → EuclideanSpace ℝ ι} {Sigma : Fin 2 → Matrix ι ι ℝ}
    (M : PopulationModelC123 2 P pi μ Sigma)
    {vHat : ℕ → Ω → EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ ι} (hv_ne : v ≠ 0)
    (hv : TendstoInMeasure P vHat atTop (fun _ ↦ v)) :
    TendstoInMeasure P
      (fun n ω ↦ sampleProjectedT (fun i ↦ M.obs 0 n i ω) (fun i ↦ M.obs 1 n i ω) (vHat n ω))
      atTop (fun _ ↦ projectedSNR pi μ Sigma v) := by
  have hm0 := tendstoInMeasure_sampleProjectedMean M 0 hv
  have hm1 := tendstoInMeasure_sampleProjectedMean M 1 hv
  have hv0 := tendstoInMeasure_sampleProjectedVar M 0 hv
  have hv1 := tendstoInMeasure_sampleProjectedVar M 1 hv
  have hp0 : Tendsto (fun n ↦ (M.sampleSize 0 n : ℝ) /
      ((M.sampleSize 0 n : ℝ) + (M.sampleSize 1 n : ℝ))) atTop (𝓝 (pi 0)) := by
    simpa [Fin.sum_univ_two] using M.tendsto_prop 0
  have hp1 : Tendsto (fun n ↦ (M.sampleSize 1 n : ℝ) /
      ((M.sampleSize 0 n : ℝ) + (M.sampleSize 1 n : ℝ))) atTop (𝓝 (pi 1)) := by
    simpa [Fin.sum_univ_two] using M.tendsto_prop 1
  have hnum : TendstoInMeasure P
      (fun n ω ↦ |sampleProjectedMean (fun i ↦ M.obs 1 n i ω) (vHat n ω) -
        sampleProjectedMean (fun i ↦ M.obs 0 n i ω) (vHat n ω)|)
      atTop (fun _ ↦ |⟪v, μ 1 - μ 0⟫|) := by
    simpa [inner_sub_right] using tendstoInMeasure_abs_const (tendstoInMeasure_sub_const hm1 hm0)
  have hden_inner : TendstoInMeasure P
      (fun n ω ↦
        ((M.sampleSize 1 n : ℝ) / ((M.sampleSize 0 n : ℝ) + (M.sampleSize 1 n : ℝ))) *
          sampleProjectedVar (fun i ↦ M.obs 1 n i ω) (vHat n ω) +
        ((M.sampleSize 0 n : ℝ) / ((M.sampleSize 0 n : ℝ) + (M.sampleSize 1 n : ℝ))) *
          sampleProjectedVar (fun i ↦ M.obs 0 n i ω) (vHat n ω))
      atTop
      (fun _ ↦ pi 1 * ⟪v, (Sigma 1).toEuclideanLin v⟫ + pi 0 * ⟪v, (Sigma 0).toEuclideanLin v⟫) :=
    tendstoInMeasure_add_const
      (tendstoInMeasure_mul_const (tendstoInMeasure_of_tendsto_const hp1) hv1)
      (tendstoInMeasure_mul_const (tendstoInMeasure_of_tendsto_const hp0) hv0)
  have hden_pos :
      0 < pi 1 * ⟪v, (Sigma 1).toEuclideanLin v⟫ + pi 0 * ⟪v, (Sigma 0).toEuclideanLin v⟫ := by
    have hq0 := posDef_quadForm_pos_rank (M.posDef_cov 0) hv_ne
    have hq1 := posDef_quadForm_pos_rank (M.posDef_cov 1) hv_ne
    have hp0_pos := M.pos_pi 0
    have hp1_pos := M.pos_pi 1
    positivity
  have hden_sqrt := tendstoInMeasure_sqrt_const hden_pos hden_inner
  have hden_ne :
      Real.sqrt (pi 1 * ⟪v, (Sigma 1).toEuclideanLin v⟫ +
        pi 0 * ⟪v, (Sigma 0).toEuclideanLin v⟫) ≠ 0 :=
    (Real.sqrt_pos.mpr hden_pos).ne'
  simpa [sampleProjectedT_def, projectedSNR_def, Finset.card_univ, Fintype.card_fin] using
    tendstoInMeasure_div_const hden_ne hnum hden_sqrt

/-- Consistency of $F_j$: under Conditions (C1)–(C3) and $\widehat{\mathbf{v}}_j \xrightarrow{P}
\mathbf{v}_j \ne \mathbf{0}$, $F_j \xrightarrow{P} \Psi_j$. -/
theorem tendstoInMeasure_sampleProjectedF {H : ℕ} [NeZero H] {pi : Fin H → ℝ}
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (M : PopulationModelC123 H P pi μ Sigma)
    {vHat : ℕ → Ω → EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ ι} (hv_ne : v ≠ 0)
    (hv : TendstoInMeasure P vHat atTop (fun _ ↦ v)) :
    TendstoInMeasure P
      (fun n ω ↦ sampleProjectedF (fun h i ↦ M.obs h n i ω) (vHat n ω))
      atTop (fun _ ↦ projectedF pi μ Sigma v) := by
  let piHat : Fin H → ℕ → ℝ := fun h n ↦
    (M.sampleSize h n : ℝ) / ∑ k : Fin H, (M.sampleSize k n : ℝ)
  let xBar : Fin H → ℕ → Ω → ℝ := fun h n ω ↦
    sampleProjectedMean (fun i ↦ M.obs h n i ω) (vHat n ω)
  let xBarAll : ℕ → Ω → ℝ := fun n ω ↦ ∑ i : Fin H, piHat i n * xBar i n ω
  have hxBar_conv : ∀ h : Fin H, TendstoInMeasure P (xBar h) atTop (fun _ ↦ ⟪v, μ h⟫) :=
    fun h ↦ tendstoInMeasure_sampleProjectedMean M h hv
  have hxBarAll_conv :
      TendstoInMeasure P xBarAll atTop (fun _ ↦ ∑ i : Fin H, pi i * ⟪v, μ i⟫) :=
    tendstoInMeasure_finset_sum_const Finset.univ fun i _ ↦
      tendstoInMeasure_mul_const (tendstoInMeasure_of_tendsto_const (M.tendsto_prop i))
        (hxBar_conv i)
  have hnum_conv :
      TendstoInMeasure P
        (fun n ω ↦ ∑ h : Fin H, piHat h n * (xBar h n ω - xBarAll n ω) ^ 2)
        atTop
        (fun _ ↦ ∑ h : Fin H, pi h * (⟪v, μ h⟫ - ∑ i : Fin H, pi i * ⟪v, μ i⟫) ^ 2) := by
    refine tendstoInMeasure_finset_sum_const Finset.univ fun h _ ↦ ?_
    have hdiff := tendstoInMeasure_sub_const (hxBar_conv h) hxBarAll_conv
    have hsq : TendstoInMeasure P (fun n ω ↦ (xBar h n ω - xBarAll n ω) ^ 2)
        atTop (fun _ ↦ (⟪v, μ h⟫ - ∑ i : Fin H, pi i * ⟪v, μ i⟫) ^ 2) := by
      simpa [sq] using tendstoInMeasure_mul_const hdiff hdiff
    exact tendstoInMeasure_mul_const
      (tendstoInMeasure_of_tendsto_const (M.tendsto_prop h)) hsq
  have hden_conv :
      TendstoInMeasure P
        (fun n ω ↦ ∑ h : Fin H, piHat h n * sampleProjectedVar (fun i ↦ M.obs h n i ω) (vHat n ω))
        atTop
        (fun _ ↦ ∑ h : Fin H, pi h * ⟪v, (Sigma h).toEuclideanLin v⟫) :=
    tendstoInMeasure_finset_sum_const Finset.univ fun h _ ↦
      tendstoInMeasure_mul_const (tendstoInMeasure_of_tendsto_const (M.tendsto_prop h))
        (tendstoInMeasure_sampleProjectedVar M h hv)
  have hden_pos : 0 < ∑ h : Fin H, pi h * ⟪v, (Sigma h).toEuclideanLin v⟫ :=
    Finset.sum_pos (fun h _ ↦ mul_pos (M.pos_pi h)
      (posDef_quadForm_pos_rank (M.posDef_cov h) hv_ne)) Finset.univ_nonempty
  simpa [sampleProjectedF_def, projectedF_def, piHat, xBar, xBarAll, Finset.card_univ,
    Fintype.card_fin] using
    tendstoInMeasure_div_const hden_pos.ne' hnum_conv hden_conv

/-- **Theorem 3 (`thm:T_rank`)**: Under Conditions (C1)–(C3), consistent direction estimators
$\widehat{\mathbf{v}}_j \xrightarrow{P} \mathbf{v}_j \ne \mathbf{0}$, and $\varepsilon$-separated
population SNR scores $\Delta_1, \ldots, \Delta_p$, the empirical rank-order $\mathcal{R}(T_1,
\ldots, T_p)$ converges in probability to $\mathcal{R}(\Delta_1, \ldots, \Delta_p)$. -/
theorem tendsto_prob_rankOrder_sampleProjectedT {α : Type*} [Fintype α]
    {pi : Fin 2 → ℝ} {μ : Fin 2 → EuclideanSpace ℝ ι} {Sigma : Fin 2 → Matrix ι ι ℝ}
    (M : PopulationModelC123 2 P pi μ Sigma)
    {vHat : ℕ → α → Ω → EuclideanSpace ℝ ι} {v : α → EuclideanSpace ℝ ι}
    (hv_meas : ∀ n j, Measurable (vHat n j))
    (hv_ne : ∀ j, v j ≠ 0)
    (hv_conv : ∀ j, TendstoInMeasure P (fun n ↦ vHat n j) atTop (fun _ ↦ v j))
    (hsep : ∃ ε : ℝ, 0 < ε ∧ ∀ i j : α, i ≠ j →
      ε ≤ |projectedSNR pi μ Sigma (v i) - projectedSNR pi μ Sigma (v j)|) :
    Tendsto (fun n ↦ P.real {ω | rankOrder (fun j ↦
        sampleProjectedT (fun i ↦ M.obs 0 n i ω) (fun i ↦ M.obs 1 n i ω) (vHat n j ω)) =
      rankOrder (fun j ↦ projectedSNR pi μ Sigma (v j))})
      atTop (𝓝 1) := by
  refine tendsto_prob_rankOrder_eq (fun j ↦ projectedSNR pi μ Sigma (v j))
    (fun n j ω ↦ sampleProjectedT (fun i ↦ M.obs 0 n i ω) (fun i ↦ M.obs 1 n i ω) (vHat n j ω))
    ?_ (fun j ↦ tendstoInMeasure_sampleProjectedT M (hv_ne j) (hv_conv j)) hsep
  intro n j
  simp only [sampleProjectedT_def, sampleProjectedMean_def, sampleProjectedVar_def,
    ProbabilityTheory.sampleMean_apply, ProbabilityTheory.sampleSumSqDev_apply,
    PopulationModelC123.obs_def]
  have hinner_meas : ∀ (h : Fin 2) (i : Fin (M.sampleSize h n)),
      Measurable fun ω ↦ ⟪vHat n j ω, μ h + M.eps h i.1 ω⟫ := by
    intro h i
    have hcont : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ⟪p.1, p.2⟫ :=
      continuous_inner
    exact hcont.measurable.comp ((hv_meas n j).prodMk (measurable_const.add (M.meas_eps h i.1)))
  fun_prop

/-- **Theorem 5 (`thm:F_rank`)**: Under Conditions (C1)–(C3), consistent direction estimators
$\widehat{\mathbf{v}}_j \xrightarrow{P} \mathbf{v}_j \ne \mathbf{0}$, and $\varepsilon$-separated
population $F$-scores $\Psi_1, \ldots, \Psi_p$, the empirical rank-order $\mathcal{R}(F_1,
\ldots, F_p)$ converges in probability to $\mathcal{R}(\Psi_1, \ldots, \Psi_p)$. -/
theorem tendsto_prob_rankOrder_sampleProjectedF {H : ℕ} [NeZero H] {α : Type*} [Fintype α]
    {pi : Fin H → ℝ} {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (M : PopulationModelC123 H P pi μ Sigma)
    {vHat : ℕ → α → Ω → EuclideanSpace ℝ ι} {v : α → EuclideanSpace ℝ ι}
    (hv_meas : ∀ n j, Measurable (vHat n j))
    (hv_ne : ∀ j, v j ≠ 0)
    (hv_conv : ∀ j, TendstoInMeasure P (fun n ↦ vHat n j) atTop (fun _ ↦ v j))
    (hsep : ∃ ε : ℝ, 0 < ε ∧ ∀ i j : α, i ≠ j →
      ε ≤ |projectedF pi μ Sigma (v i) - projectedF pi μ Sigma (v j)|) :
    Tendsto (fun n ↦ P.real {ω | rankOrder (fun j ↦
        sampleProjectedF (fun h i ↦ M.obs h n i ω) (vHat n j ω)) =
      rankOrder (fun j ↦ projectedF pi μ Sigma (v j))})
      atTop (𝓝 1) := by
  refine tendsto_prob_rankOrder_eq (fun j ↦ projectedF pi μ Sigma (v j))
    (fun n j ω ↦ sampleProjectedF (fun h i ↦ M.obs h n i ω) (vHat n j ω))
    ?_ (fun j ↦ tendstoInMeasure_sampleProjectedF M (hv_ne j) (hv_conv j)) hsep
  intro n j
  simp only [sampleProjectedF_def, sampleProjectedMean_def, sampleProjectedVar_def,
    ProbabilityTheory.sampleMean_apply, ProbabilityTheory.sampleSumSqDev_apply,
    PopulationModelC123.obs_def]
  have hinner_meas : ∀ (h : Fin H) (i : Fin (M.sampleSize h n)),
      Measurable fun ω ↦ ⟪vHat n j ω, μ h + M.eps h i.1 ω⟫ := by
    intro h i
    have hcont : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ⟪p.1, p.2⟫ :=
      continuous_inner
    exact hcont.measurable.comp ((hv_meas n j).prodMk (measurable_const.add (M.meas_eps h i.1)))
  fun_prop

end Theorems3And5

section NonVacuityWitness

/-- Concrete non-vacuity witness on an infinite product probability space (`Measure.infinitePi` of
independent Rademacher measures over `Fin 2 → ℕ → Fin 3 → ℝ`) jointly satisfying
`PopulationModelC123`, `PopulationModelC123.covMatrix_eq`, Theorem 3
(`tendsto_prob_rankOrder_sampleProjectedT`), and Theorem 5
(`tendsto_prob_rankOrder_sampleProjectedF`). -/
theorem exists_populationModelC123_witness :
    let rad : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
    let P : Measure (Fin 2 → ℕ → Fin 3 → ℝ) :=
      Measure.infinitePi fun _ : Fin 2 ↦
        Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : Fin 3 ↦ rad
    let pi : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![WithLp.toLp 2 ![0, 1, 2], 0]
    let Sigma : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
    let vHat : ℕ → Fin 3 → (Fin 2 → ℕ → Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3) :=
      fun _ j _ ↦ EuclideanSpace.basisFun (Fin 3) ℝ j
    let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ
    IsProbabilityMeasure P ∧
      ∃ M : PopulationModelC123 2 P pi μ Sigma,
        M.sampleSize = (fun _ n ↦ n + 2) ∧
        (∑ h : Fin 2, pi h = 1) ∧
        (∀ h : Fin 2, TauCeti.covMatrix (P.map (M.eps h 0)) = Sigma h) ∧
        (∀ n j, Measurable (vHat n j)) ∧
        (∀ j, v j ≠ 0) ∧
        (∀ j, TendstoInMeasure P (fun n ↦ vHat n j) atTop (fun _ ↦ v j)) ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ i j : Fin 3, i ≠ j →
          ε ≤ |projectedSNR pi μ Sigma (v i) - projectedSNR pi μ Sigma (v j)|) ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ i j : Fin 3, i ≠ j →
          ε ≤ |projectedF pi μ Sigma (v i) - projectedF pi μ Sigma (v j)|) ∧
        Tendsto (fun n ↦ P.real {ω | rankOrder (fun j ↦
            sampleProjectedT (fun i ↦ M.obs 0 n i ω) (fun i ↦ M.obs 1 n i ω) (vHat n j ω)) =
          rankOrder (fun j ↦ projectedSNR pi μ Sigma (v j))})
          atTop (𝓝 1) ∧
        Tendsto (fun n ↦ P.real {ω | rankOrder (fun j ↦
            sampleProjectedF (fun h i ↦ M.obs h n i ω) (vHat n j ω)) =
          rankOrder (fun j ↦ projectedF pi μ Sigma (v j))})
          atTop (𝓝 1) := by
  intro rad P pi μ Sigma vHat v
  have hrad_prob : IsProbabilityMeasure rad := by
    refine ⟨?_⟩
    simpa [rad] using ENNReal.inv_two_add_inv_two
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let P_inner : Measure (Fin 3 → ℝ) := Measure.infinitePi fun _ : Fin 3 ↦ rad
  let P_pop : Measure (ℕ → Fin 3 → ℝ) := Measure.infinitePi fun _ : ℕ ↦ P_inner
  have hP_pop_prob : IsProbabilityMeasure P_pop := inferInstance
  have hmeas_pop : ∀ h : Fin 2, Measurable (fun ω : Fin 2 → ℕ → Fin 3 → ℝ ↦ ω h) :=
    measurable_pi_apply
  have hmeas_step : ∀ i : ℕ, Measurable (fun u : ℕ → Fin 3 → ℝ ↦ u i) :=
    measurable_pi_apply
  have hmeas_rad : ∀ a : Fin 3, Measurable (fun x : Fin 3 → ℝ ↦ x a) :=
    measurable_pi_apply
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) := by
    rw [← PiLp.coe_symm_continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.measurable
  have hmeas_eps_val : ∀ (h : Fin 2) (i : ℕ),
      Measurable (fun ω : Fin 2 → ℕ → Fin 3 → ℝ ↦ WithLp.toLp 2 (ω h i)) :=
    fun h i ↦ hmeas_toLp.comp ((hmeas_step i).comp (hmeas_pop h))
  have hmeas_proc : Measurable (fun (u : ℕ → Fin 3 → ℝ) (i : ℕ) ↦ WithLp.toLp 2 (u i)) :=
    measurable_pi_iff.mpr fun i ↦ hmeas_toLp.comp (hmeas_step i)
  have hmeas_coord : ∀ (h : Fin 2) (a : Fin 3),
      Measurable (fun ω : Fin 2 → ℕ → Fin 3 → ℝ ↦ ω h 0 a) :=
    fun h a ↦ (hmeas_rad a).comp ((hmeas_step 0).comp (hmeas_pop h))
  have hmeas_inner_coord : ∀ a : Fin 3, Measurable (fun x : Fin 3 → ℝ ↦ x a) :=
    hmeas_rad
  have hmap_pop : ∀ h : Fin 2, P.map (fun ω ↦ ω h) = P_pop :=
    fun h ↦ Measure.infinitePi_map_eval (fun _ : Fin 2 ↦ P_pop) h
  have hmap_step : ∀ i : ℕ, P_pop.map (fun u ↦ u i) = P_inner :=
    fun i ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ P_inner) i
  have hmap_rad : ∀ a : Fin 3, P_inner.map (fun x ↦ x a) = rad :=
    fun a ↦ Measure.infinitePi_map_eval (fun _ : Fin 3 ↦ rad) a
  have hmap_ω_step : ∀ (h : Fin 2) (i : ℕ), P.map (fun ω : Fin 2 → ℕ → Fin 3 →
    ℝ ↦ ω h i) = P_inner := by
    intro h i
    have h1 : (fun ω : Fin 2 → ℕ → Fin 3 → ℝ ↦ ω h i) =
        (fun u : ℕ → Fin 3 → ℝ ↦ u i) ∘ (fun ω : Fin 2 → ℕ → Fin 3 → ℝ ↦ ω h) := rfl
    rw [h1, ← Measure.map_map (hmeas_step i) (hmeas_pop h), hmap_pop h, hmap_step i]
  have hmap_coord : ∀ (h : Fin 2) (a : Fin 3), P.map (fun ω ↦ ω h 0 a) = rad := by
    intro h a
    have hmeas0 : Measurable (fun ω : Fin 2 → ℕ → Fin 3 → ℝ ↦ ω h 0) :=
      (hmeas_step 0).comp (hmeas_pop h)
    have h1 : (fun ω : Fin 2 → ℕ → Fin 3 → ℝ ↦ ω h 0 a) =
        (fun x : Fin 3 → ℝ ↦ x a) ∘ (fun ω : Fin 2 → ℕ → Fin 3 → ℝ ↦ ω h 0) := rfl
    rw [h1, ← Measure.map_map (hmeas_rad a) hmeas0, hmap_ω_step h 0, hmap_rad a]
  have hint_rad : ∀ g : ℝ → ℝ, ∫ x, g x ∂rad = (1 / 2 : ℝ) * g (-1) + (1 / 2 : ℝ) * g 1 := by
    intro g
    dsimp [rad]
    have hhalf_ne_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
    have hint1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
      (integrable_dirac eNorm_lt_top).smul_measure hhalf_ne_top
    have hint2 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac eNorm_lt_top).smul_measure hhalf_ne_top
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hind_joint : iIndepFun
      (fun (p : Fin 2 × ℕ) (ω : Fin 2 → ℕ → Fin 3 → ℝ) ↦ WithLp.toLp 2 (ω p.1 p.2)) P :=
    iIndepFun_uncurry_infinitePi' (fun _ _ ↦ P_inner) (fun _ _ ↦ hmeas_toLp)
  let M : PopulationModelC123 2 P pi μ Sigma :=
    { eps := fun h i ω ↦ WithLp.toLp 2 (ω h i)
      sampleSize := fun _ n ↦ n + 2
      meas_eps := hmeas_eps_val
      indep_eps := fun h ↦
        hind_joint.precomp (fun i j hij ↦ by simpa using hij) (g := fun i : ℕ ↦ (h, i))
      indep_pops :=
        iIndepFun_infinitePi
          (Ω := fun _ : Fin 2 ↦ ℕ → Fin 3 → ℝ)
          (P := fun _ : Fin 2 ↦ P_pop)
          (X := fun (_ : Fin 2) (u : ℕ → Fin 3 → ℝ) (i : ℕ) ↦ WithLp.toLp 2 (u i))
          (fun _ ↦ hmeas_proc)
      ident_eps := fun h i ↦ by
        refine ⟨(hmeas_eps_val h i).aemeasurable, (hmeas_eps_val h 0).aemeasurable, ?_⟩
        have hmeasi : Measurable (fun ω : Fin 2 → ℕ → Fin 3 → ℝ ↦ ω h i) :=
          (hmeas_step i).comp (hmeas_pop h)
        have hmeas0 : Measurable (fun ω : Fin 2 → ℕ → Fin 3 → ℝ ↦ ω h 0) :=
          (hmeas_step 0).comp (hmeas_pop h)
        have hi : (fun ω : Fin 2 → ℕ → Fin 3 → ℝ ↦ WithLp.toLp 2 (ω h i)) =
            WithLp.toLp 2 ∘ (fun ω : Fin 2 → ℕ → Fin 3 → ℝ ↦ ω h i) := rfl
        have h0 : (fun ω : Fin 2 → ℕ → Fin 3 → ℝ ↦ WithLp.toLp 2 (ω h 0)) =
            WithLp.toLp 2 ∘ (fun ω : Fin 2 → ℕ → Fin 3 → ℝ ↦ ω h 0) := rfl
        rw [hi, h0, ← Measure.map_map hmeas_toLp hmeasi, ← Measure.map_map hmeas_toLp hmeas0,
          hmap_ω_step h i, hmap_ω_step h 0]
      memLp_two := fun h a ↦ by
        change MemLp (fun ω ↦ ω h 0 a) 2 P
        have hae : ∀ᵐ ω ∂P, ‖ω h 0 a‖ ≤ (1 : ℝ) := by
          rw [ae_iff]
          let s : Set ℝ := {x : ℝ | ¬ ‖x‖ ≤ (1 : ℝ)}
          have hs : MeasurableSet s := (measurableSet_le measurable_norm measurable_const).compl
          have hset : {ω : Fin 2 → ℕ → Fin 3 → ℝ | ¬ ‖ω h 0 a‖ ≤ (1 : ℝ)} =
              (fun ω ↦ ω h 0 a) ⁻¹' s := rfl
          change P {ω : Fin 2 → ℕ → Fin 3 → ℝ | ¬ ‖ω h 0 a‖ ≤ (1 : ℝ)} = 0
          rw [hset, ← Measure.map_apply (hmeas_coord h a) hs, hmap_coord h a]
          simp [rad, s]
        exact MemLp.of_bound (hmeas_coord h a).aestronglyMeasurable 1 hae
      mean_zero := fun h a ↦ by
        change ∫ ω, ω h 0 a ∂P = 0
        have hmap_int : ∫ ω, ω h 0 a ∂P = ∫ x : ℝ, x ∂(P.map (fun ω ↦ ω h 0 a)) :=
          (integral_map (hmeas_coord h a).aemeasurable aestronglyMeasurable_id).symm
        rw [hmap_int, hmap_coord h a, hint_rad]
        norm_num
      cov_eq := fun h a b ↦ by
        change ∫ ω, ω h 0 a * ω h 0 b ∂P = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b
        rcases eq_or_ne a b with rfl | hab
        · have hmap_int :
              ∫ ω, ω h 0 a * ω h 0 a ∂P = ∫ x : ℝ, x * x ∂(P.map (fun ω ↦ ω h 0 a)) :=
            (integral_map (hmeas_coord h a).aemeasurable
              (measurable_id.mul measurable_id).aestronglyMeasurable).symm
          rw [hmap_int, hmap_coord h a, hint_rad]
          simp
          norm_num
        · have hmap_int :
              ∫ ω, ω h 0 a * ω h 0 b ∂P =
                ∫ x : Fin 3 → ℝ, x a * x b ∂(P.map (fun ω ↦ ω h 0)) :=
            (integral_map ((hmeas_step 0).comp (hmeas_pop h)).aemeasurable
              ((hmeas_inner_coord a).mul (hmeas_inner_coord b)).aestronglyMeasurable).symm
          rw [hmap_int, hmap_ω_step h 0]
          have hind : iIndepFun (fun (c : Fin 3) (x : Fin 3 → ℝ) ↦ x c) P_inner :=
            iIndepFun_infinitePi (fun _ ↦ measurable_id)
          have hind_mul :
              ∫ x : Fin 3 → ℝ, x a * x b ∂P_inner =
                (∫ x : Fin 3 → ℝ, x a ∂P_inner) * (∫ x : Fin 3 → ℝ, x b ∂P_inner) := by
            simpa [Pi.mul_apply] using
              ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral
                (hind.indepFun hab)
                (hmeas_inner_coord a).aestronglyMeasurable
                (hmeas_inner_coord b).aestronglyMeasurable
          rw [hind_mul]
          have hzero_x : ∀ c : Fin 3, ∫ x : Fin 3 → ℝ, x c ∂P_inner = 0 := by
            intro c
            have hc_int : ∫ x : Fin 3 → ℝ, x c ∂P_inner =
                ∫ y : ℝ, y ∂(P_inner.map (fun x : Fin 3 → ℝ ↦ x c)) :=
              (integral_map (hmeas_inner_coord c).aemeasurable aestronglyMeasurable_id).symm
            rw [hc_int, hmap_rad c, hint_rad]
            norm_num
          rw [hzero_x a, hzero_x b, mul_zero]
          simp [hab]
      posDef_cov := fun _ ↦ Matrix.PosDef.one
      pos_pi := fun _ ↦ by norm_num
      tendsto_sampleSize := fun _ ↦ tendsto_add_atTop_nat 2
      tendsto_prop := fun _ ↦ by
        have hconst :
            (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) / ∑ _ : Fin 2, ((n + 2 : ℕ) : ℝ)) =
              fun _ : ℕ ↦ (1 / 2 : ℝ) := by
          ext n
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
          have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
        rw [hconst]
        exact tendsto_const_nhds }
  have hv_meas : ∀ n j, Measurable (vHat n j) := fun _ _ ↦ measurable_const
  have hv_ne : ∀ j, v j ≠ 0 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.ne_zero
  have hv_conv : ∀ j, TendstoInMeasure P (fun n ↦ vHat n j) atTop (fun _ ↦ v j) := by
    intro j
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    simp [vHat, v, not_le.mpr hε]
  have hinner_v : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), ⟪v i, x⟫ = x.ofLp i := by
    intro i x
    simp [v, PiLp.inner_apply]
  have hself_v : ∀ i : Fin 3, ⟪v i, (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (v i)⟫ = 1 := by
    intro i
    have hone : (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (v i) = v i := by simp
    rw [hone, real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i,
      one_pow]
  have hsep_T : ∃ ε : ℝ, 0 < ε ∧ ∀ i j : Fin 3, i ≠ j →
      ε ≤ |projectedSNR pi μ Sigma (v i) - projectedSNR pi μ Sigma (v j)| := by
    refine ⟨1, zero_lt_one, fun i j hij ↦ ?_⟩
    simp only [projectedSNR_def, Sigma, hself_v, pi]
    rw [show (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 = 1 by norm_num, Real.sqrt_one, div_one, div_one,
      hinner_v i, hinner_v j]
    fin_cases i <;> fin_cases j <;> simp_all [μ] <;> norm_num
  have hsep_F : ∃ ε : ℝ, 0 < ε ∧ ∀ i j : Fin 3, i ≠ j →
      ε ≤ |projectedF pi μ Sigma (v i) - projectedF pi μ Sigma (v j)| := by
    refine ⟨1 / 4, by norm_num, fun i j hij ↦ ?_⟩
    simp only [projectedF_def, Sigma, hself_v, pi, Fin.sum_univ_two, Fin.isValue]
    rw [show (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 = 1 by norm_num, div_one, div_one,
      hinner_v i, hinner_v j]
    fin_cases i <;> fin_cases j <;> simp_all [μ] <;> norm_num
  refine ⟨hP_prob, M, rfl, by simp [pi], fun h ↦ M.covMatrix_eq h,
    hv_meas, hv_ne, hv_conv, hsep_T, hsep_F,
    tendsto_prob_rankOrder_sampleProjectedT M hv_meas hv_ne hv_conv hsep_T,
    tendsto_prob_rankOrder_sampleProjectedF M hv_meas hv_ne hv_conv hsep_F⟩

end NonVacuityWitness

end Papers.arxiv_2510_27593
