module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Chen, Kegan Li, Yiran Meng, Zhiyi
   Xiao, Pengqi Wu, "BIAN: A Deep Learning Method to Solve Inverse Problems Using Only Boundary
   Information", arXiv:2501.08006 (v1), https://arxiv.org/abs/2501.08006. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08006.PdeAndNetwork
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Deterministic Generalization Bound via Voronoi Partitions (Lemma 1)

This module formalizes Lemma 1 (`\label{eq6_1}`) in Appendix A of `arXiv:2501.08006v1`,
establishing an upper bound on the expected BIAN loss $\mathrm{Loss}(h)$ in terms of the
empirical loss $\mathrm{Loss}_{\boldsymbol{m}}(h)$ and the covering radii $\varepsilon_b,
\varepsilon_i$ of the boundary and interior sample sets.

## Main declarations

* `Papers.«arxiv-2501.08006».three_term_sq_le`:
  the three-term Cauchy–Schwarz inequality $(u + v + w)^2 \leq 3(u^2 + v^2 + w^2)$
  (`\label{eq6_2}`).
* `Papers.«arxiv-2501.08006».pointwiseLoss_le_of_holder`:
  pointwise perturbation bound for $L(x_b, x_i; h)$ under Hölder regularity of $F$ and $A[h]$
  (`\label{eq6_5}`).
* `Papers.«arxiv-2501.08006».exists_measurableVoronoiPartition`:
  existence of a measurable Voronoi partition of any measurable set $S \subseteq \mathbb{R}^d$
  around a nonempty finite sample tuple (`\label{eq6_6}`, `\label{eq6_7}`).
* `Papers.«arxiv-2501.08006».lemma1_deterministic_generalization_bound`:
  complete proof of Lemma 1 (`\label{eq6_1}`, `\label{eq6_11}`):
  $$\mathrm{Loss}(h) \leq 3 C_b C_i m_b m_i \varepsilon_b^{d-1} \varepsilon_i^d\,
  \mathrm{Loss}_{\boldsymbol{m}}(h) + 3 L_F^2 \varepsilon_b^{2a} + 3 L_A^2 \varepsilon_i^{2a}.$$
* `Papers.«arxiv-2501.08006».lemma1_integral_kernel_bound`:
  specialization of Lemma 1 to the integral operator decomposition
  $F(x_b) = m(x_b) + \int_\Gamma n(x_1, x_b)\,d\mu_b(x_1)$ and
  $A[h](x_i) = \int_U z(x_2, x_i)\,d\mu_i(x_2)$.

## Source correspondence

* `article.tex` (`arXiv:2501.08006v1`):
  Appendix A, Lemma 1 (equations (A.1)–(A.9)).
-/

public section

open scoped NNReal ENNReal BigOperators
open MeasureTheory Set Metric

namespace Papers.arxiv_2501_08006

/-- Three-term Cauchy–Schwarz inequality $(u + v + w)^2 \leq 3(u^2 + v^2 + w^2)$
(`\label{eq6_2}`). -/
theorem three_term_sq_le (u v w : ℝ) :
    (u + v + w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := by
  nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]

/-- Pointwise loss perturbation bound under Hölder continuity of $F$ on $\Gamma$ and $A[h]$
on $U$ (`\label{eq6_2}`–`\label{eq6_5}`). -/
theorem pointwiseLoss_le_of_holder {d : ℕ}
    {U Γ : Set (EuclideanSpace ℝ (Fin d))} {L_F L_A a : ℝ≥0}
    {F A_h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HolderOnWith L_F a F Γ) (hA : HolderOnWith L_A a A_h U)
    {xb xb' xi xi' : EuclideanSpace ℝ (Fin d)}
    (hxb : xb ∈ Γ) (hxb' : xb' ∈ Γ) (hxi : xi ∈ U) (hxi' : xi' ∈ U)
    {εb εi : ℝ} (hεb : 0 ≤ εb) (hεi : 0 ≤ εi)
    (hdb : dist xb xb' ≤ εb) (hdi : dist xi xi' ≤ εi) :
    pointwiseLoss F A_h xb xi ≤
      3 * pointwiseLoss F A_h xb' xi' +
        3 * (L_F : ℝ) ^ 2 * εb ^ (2 * (a : ℝ)) +
        3 * (L_A : ℝ) ^ 2 * εi ^ (2 * (a : ℝ)) := by
  have hF_diff : (F xb - F xb') ^ 2 ≤ (L_F : ℝ) ^ 2 * εb ^ (2 * (a : ℝ)) := by
    have h1 := holderOnWith_dist_le hF hxb hxb'
    have h2 : dist xb xb' ^ (a : ℝ) ≤ εb ^ (a : ℝ) :=
      Real.rpow_le_rpow dist_nonneg hdb (NNReal.coe_nonneg a)
    have h3 : |F xb - F xb'| ≤ (L_F : ℝ) * εb ^ (a : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg L_F))
    have h4 : |(|F xb - F xb'|)| ≤ |(L_F : ℝ) * εb ^ (a : ℝ)| := by
      rwa [abs_of_nonneg (abs_nonneg _),
        abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg L_F) (Real.rpow_nonneg hεb _))]
    have hsq := sq_le_sq.mpr h4
    rw [sq_abs, mul_pow, ← Real.rpow_natCast (εb ^ (a : ℝ)) 2, ← Real.rpow_mul hεb,
      Nat.cast_ofNat, mul_comm (a : ℝ) 2] at hsq
    exact hsq
  have hA_diff : (A_h xi' - A_h xi) ^ 2 ≤ (L_A : ℝ) ^ 2 * εi ^ (2 * (a : ℝ)) := by
    have h1 := holderOnWith_dist_le hA hxi' hxi
    have h2 : dist xi' xi ^ (a : ℝ) ≤ εi ^ (a : ℝ) := by
      rw [dist_comm]
      exact Real.rpow_le_rpow dist_nonneg hdi (NNReal.coe_nonneg a)
    have h3 : |A_h xi' - A_h xi| ≤ (L_A : ℝ) * εi ^ (a : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg L_A))
    have h4 : |(|A_h xi' - A_h xi|)| ≤ |(L_A : ℝ) * εi ^ (a : ℝ)| := by
      rwa [abs_of_nonneg (abs_nonneg _),
        abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg L_A) (Real.rpow_nonneg hεi _))]
    have hsq := sq_le_sq.mpr h4
    rw [sq_abs, mul_pow, ← Real.rpow_natCast (εi ^ (a : ℝ)) 2, ← Real.rpow_mul hεi,
      Nat.cast_ofNat, mul_comm (a : ℝ) 2] at hsq
    exact hsq
  have hdecomp : F xb - A_h xi = (F xb - F xb') + (F xb' - A_h xi') + (A_h xi' - A_h xi) := by
    ring
  rw [pointwiseLoss_def, pointwiseLoss_def, hdecomp]
  have hcs := three_term_sq_le (F xb - F xb') (F xb' - A_h xi') (A_h xi' - A_h xi)
  linarith

private def rawVoronoiSet {d m : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (T : Fin m → EuclideanSpace ℝ (Fin d)) (k : Fin m) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  S ∩ ⋂ k' : Fin m, {x | dist x (T k) ≤ dist x (T k')}

private lemma measurableSet_rawVoronoiSet {d m : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (T : Fin m → EuclideanSpace ℝ (Fin d)) (k : Fin m) :
    MeasurableSet (rawVoronoiSet S T k) := by
  refine hS.inter (MeasurableSet.iInter fun k' ↦ ?_)
  exact measurableSet_le (continuous_id.dist continuous_const).measurable
    (continuous_id.dist continuous_const).measurable

private lemma exists_mem_rawVoronoiSet {d m : ℕ} (hm : 1 ≤ m)
    {S : Set (EuclideanSpace ℝ (Fin d))} (T : Fin m → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) :
    ∃ k : Fin m, x ∈ rawVoronoiSet S T k := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_min_image Finset.univ (fun k ↦ dist x (T k)) Finset.univ_nonempty
  exact ⟨k, hx, Set.mem_iInter.mpr fun k' ↦ hk k' (Finset.mem_univ k')⟩

/-- Every measurable set $S \subseteq \mathbb{R}^d$ and nonempty finite sample tuple
$T : \mathrm{Fin}\,m \to \mathbb{R}^d$ ($m \geq 1$) admit a measurable Voronoi partition
(`IsMeasurableVoronoiPartition S T A`). -/
theorem exists_measurableVoronoiPartition {d m : ℕ} (hm : 1 ≤ m)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (T : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∃ A : Fin m → Set (EuclideanSpace ℝ (Fin d)), IsMeasurableVoronoiPartition S T A := by
  classical
  let A : Fin m → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
    rawVoronoiSet S T k \ ⋃ (j : Fin m) (_ : j < k), rawVoronoiSet S T j
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro k
    refine (measurableSet_rawVoronoiSet hS T k).diff ?_
    exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_rawVoronoiSet hS T j
  · intro j k hjk
    rw [Set.disjoint_left]
    intro x hxj hxk
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact hxk.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hlt, hxj.1⟩⟩)
    · exact hjk rfl
    · exact hxj.2 (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hgt, hxk.1⟩⟩)
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hxk⟩
      exact hxk.1.1
    · intro hx
      obtain ⟨k₀, hk₀⟩ := exists_mem_rawVoronoiSet hm T hx
      let Sx : Finset (Fin m) := Finset.univ.filter fun k ↦ x ∈ rawVoronoiSet S T k
      have hSx : Sx.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩⟩
      let kmin := Sx.min' hSx
      have hkmin_mem : x ∈ rawVoronoiSet S T kmin :=
        (Finset.mem_filter.mp (Finset.min'_mem Sx hSx)).2
      refine ⟨kmin, hkmin_mem, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro j hj hxj
      have hj_in : j ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
      exact not_lt_of_ge (Finset.min'_le Sx j hj_in) hj
  · intro k x hxk k'
    exact Set.mem_iInter.mp hxk.1.2 k'

/-- If $T$ is an $\varepsilon$-net of $S$ and $A$ is a Voronoi partition of $S$ around $T$,
then each cell $A_k$ is contained in $\overline{B}_\varepsilon(T_k) \cap S$. -/
theorem voronoi_cell_subset_closedBall {d m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {T : Fin m → EuclideanSpace ℝ (Fin d)}
    {A : Fin m → Set (EuclideanSpace ℝ (Fin d))} (hvor : IsMeasurableVoronoiPartition S T A)
    {ε : ℝ} (hnet : IsEpsNet S T ε) (k : Fin m) :
    A k ⊆ Metric.closedBall (T k) ε ∩ S := by
  intro x hxk
  have hxS : x ∈ S := by
    rw [← hvor.iUnion_eq]
    exact Set.mem_iUnion.mpr ⟨k, hxk⟩
  obtain ⟨k', hk'⟩ := ((isEpsNet_def S T ε).mp hnet).2 x hxS
  refine ⟨?_, hxS⟩
  rw [Metric.mem_closedBall]
  exact (hvor.nearest_center k hxk k').trans hk'

/-- **Lemma 1** (`\label{eq6_1}`, `\label{eq6_11}`, Appendix A of `arXiv:2501.08006v1`):
Given $m_b \geq 1$ boundary sample points forming an $\varepsilon_b$-net of $\Gamma$ and
$m_i \geq 1$ interior sample points forming an $\varepsilon_i$-net of $U$, under Assumption 3.1
and $a$-Hölder continuity of $F$ on $\Gamma$ and $A[h]$ on $U$, the expected loss satisfies
$$\mathrm{Loss}(h) \leq 3 C_b C_i m_b m_i \varepsilon_b^{d-1} \varepsilon_i^d\,
\mathrm{Loss}_{\boldsymbol{m}}(h) + 3 L_F^2 \varepsilon_b^{2a} + 3 L_A^2 \varepsilon_i^{2a}.$$ -/
theorem lemma1_deterministic_generalization_bound {d mb mi : ℕ}
    (hmb : 1 ≤ mb) (hmi : 1 ≤ mi)
    {U Γ : Set (EuclideanSpace ℝ (Fin d))} (hU_meas : MeasurableSet U) (hΓ_meas : MeasurableSet Γ)
    {μb μi : Measure (EuclideanSpace ℝ (Fin d))} {cb Cb ci Ci εb₀ εi₀ : ℝ}
    (hass : BianConvergenceAssumptions U Γ μb μi cb Cb ci Ci εb₀ εi₀)
    {L_F L_A a : ℝ≥0} {F A_h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HolderOnWith L_F a F Γ) (hA : HolderOnWith L_A a A_h U)
    (hint : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pointwiseLoss F A_h p.1 p.2) (μb.prod μi))
    {Tb : Fin mb → EuclideanSpace ℝ (Fin d)} {Ti : Fin mi → EuclideanSpace ℝ (Fin d)}
    {εb εi : ℝ} (hεb : 0 < εb) (hεi : 0 < εi)
    (hnet_b : IsEpsNet Γ Tb εb) (hnet_i : IsEpsNet U Ti εi) :
    expectedLoss μb μi F A_h ≤
      3 * Cb * Ci * (mb : ℝ) * (mi : ℝ) * εb ^ ((d : ℝ) - 1) * εi ^ (d : ℝ) *
        empiricalLoss F A_h Tb Ti +
      3 * (L_F : ℝ) ^ 2 * εb ^ (2 * (a : ℝ)) +
      3 * (L_A : ℝ) ^ 2 * εi ^ (2 * (a : ℝ)) := by
  have : IsProbabilityMeasure μb := hass.prob_μb
  have : IsProbabilityMeasure μi := hass.prob_μi
  obtain ⟨Ab, hvor_b⟩ := exists_measurableVoronoiPartition hmb hΓ_meas Tb
  obtain ⟨Ai, hvor_i⟩ := exists_measurableVoronoiPartition hmi hU_meas Ti
  let rect : Fin mb × Fin mi → Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    fun p ↦ Ab p.1 ×ˢ Ai p.2
  have hrect_meas : ∀ p : Fin mb × Fin mi, MeasurableSet (rect p) := fun p ↦
    (hvor_b.measurable_cell p.1).prod (hvor_i.measurable_cell p.2)
  have hrect_disj : Pairwise fun p q ↦ Disjoint (rect p) (rect q) := by
    intro p q hpq
    rw [Set.disjoint_prod]
    by_cases h1 : p.1 = q.1
    · right
      have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
      exact hvor_i.pairwiseDisjoint h2
    · left
      exact hvor_b.pairwiseDisjoint h1
  have hrect_union : (⋃ p : Fin mb × Fin mi, rect p) = Γ ×ˢ U := by
    ext ⟨xb, xi⟩
    simp only [rect, Set.mem_iUnion, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨k, l, hxb, hxi⟩
      refine ⟨?_, ?_⟩
      · rw [← hvor_b.iUnion_eq]; exact Set.mem_iUnion.mpr ⟨k, hxb⟩
      · rw [← hvor_i.iUnion_eq]; exact Set.mem_iUnion.mpr ⟨l, hxi⟩
    · rintro ⟨hxb, hxi⟩
      rw [← hvor_b.iUnion_eq, Set.mem_iUnion] at hxb
      rw [← hvor_i.iUnion_eq, Set.mem_iUnion] at hxi
      rcases hxb with ⟨k, hxbk⟩
      rcases hxi with ⟨l, hxil⟩
      exact ⟨k, l, hxbk, hxil⟩
  have hprod_compl : (μb.prod μi) (Γ ×ˢ U)ᶜ = 0 := by
    rw [prob_compl_eq_one_sub (hΓ_meas.prod hU_meas), Measure.prod_prod,
      hass.μb_set, hass.μi_set, mul_one, tsub_self]
  have hexp_eq : expectedLoss μb μi F A_h =
      ∑ p : Fin mb × Fin mi,
        ∫ x in rect p, pointwiseLoss F A_h x.1 x.2 ∂(μb.prod μi) := by
    rw [expectedLoss_def]
    have hae : (fun x ↦ pointwiseLoss F A_h x.1 x.2) =ᵐ[μb.prod μi]
        (Γ ×ˢ U).indicator (fun x ↦ pointwiseLoss F A_h x.1 x.2) := by
      rw [Filter.EventuallyEq, ae_iff]
      have hsub : {x | pointwiseLoss F A_h x.1 x.2 ≠
          (Γ ×ˢ U).indicator (fun y ↦ pointwiseLoss F A_h y.1 y.2) x} ⊆ (Γ ×ˢ U)ᶜ := by
        intro x hx hmem
        simp [hmem] at hx
      exact measure_mono_null hsub hprod_compl
    rw [integral_congr_ae hae, integral_indicator (hΓ_meas.prod hU_meas), ← hrect_union,
      integral_iUnion_fintype hrect_meas hrect_disj fun _ ↦ hint.integrableOn]
  let rem : ℝ :=
    3 * (L_F : ℝ) ^ 2 * εb ^ (2 * (a : ℝ)) + 3 * (L_A : ℝ) ^ 2 * εi ^ (2 * (a : ℝ))
  have hcell_int : ∀ p : Fin mb × Fin mi,
      ∫ x in rect p, pointwiseLoss F A_h x.1 x.2 ∂(μb.prod μi) ≤
        (μb.real (Ab p.1) * μi.real (Ai p.2)) *
          (3 * pointwiseLoss F A_h (Tb p.1) (Ti p.2) + rem) := by
    intro p
    have hconst_int : IntegrableOn
        (fun _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          3 * pointwiseLoss F A_h (Tb p.1) (Ti p.2) + rem) (rect p) (μb.prod μi) :=
      integrableOn_const (measure_ne_top (μb.prod μi) _)
    calc
      ∫ x in rect p, pointwiseLoss F A_h x.1 x.2 ∂(μb.prod μi)
        ≤ ∫ _x in rect p, (3 * pointwiseLoss F A_h (Tb p.1) (Ti p.2) + rem) ∂(μb.prod μi) := by
          refine setIntegral_mono_on hint.integrableOn hconst_int (hrect_meas p) ?_
          intro x hx
          have hxb_ball := voronoi_cell_subset_closedBall hvor_b hnet_b p.1 hx.1
          have hxi_ball := voronoi_cell_subset_closedBall hvor_i hnet_i p.2 hx.2
          have hdb : dist x.1 (Tb p.1) ≤ εb := by
            simpa [Metric.mem_closedBall] using hxb_ball.1
          have hdi : dist x.2 (Ti p.2) ≤ εi := by
            simpa [Metric.mem_closedBall] using hxi_ball.1
          have hpt := pointwiseLoss_le_of_holder hF hA hxb_ball.2
            (((isEpsNet_def Γ Tb εb).mp hnet_b).1 p.1)
            hxi_ball.2 (((isEpsNet_def U Ti εi).mp hnet_i).1 p.2) hεb.le hεi.le hdb hdi
          dsimp [rem]
          linarith
      _ = (μb.prod μi).real (rect p) * (3 * pointwiseLoss F A_h (Tb p.1) (Ti p.2) + rem) := by
          rw [setIntegral_const, smul_eq_mul]
      _ = (μb.real (Ab p.1) * μi.real (Ai p.2)) *
            (3 * pointwiseLoss F A_h (Tb p.1) (Ti p.2) + rem) := by
          simp [rect, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  have hγb_le : ∀ k : Fin mb, μb.real (Ab k) ≤ Cb * εb ^ ((d : ℝ) - 1) := by
    intro k
    have hsub := voronoi_cell_subset_closedBall hvor_b hnet_b k
    have hball := (ballUpperBoundHypothesis_def Γ μb ((d : ℝ) - 1) Cb).mp
      hass.ball_Γ εb (Tb k) hεb (((isEpsNet_def Γ Tb εb).mp hnet_b).1 k)
    have hle : μb (Ab k) ≤ ENNReal.ofReal (Cb * εb ^ ((d : ℝ) - 1)) :=
      (measure_mono hsub).trans hball
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (mul_nonneg hass.Cb_pos.le (Real.rpow_nonneg hεb.le _))] at hreal
  have hγi_le : ∀ l : Fin mi, μi.real (Ai l) ≤ Ci * εi ^ (d : ℝ) := by
    intro l
    have hsub := voronoi_cell_subset_closedBall hvor_i hnet_i l
    have hball := (ballUpperBoundHypothesis_def U μi (d : ℝ) Ci).mp
      hass.ball_U εi (Ti l) hεi (((isEpsNet_def U Ti εi).mp hnet_i).1 l)
    have hle : μi (Ai l) ≤ ENNReal.ofReal (Ci * εi ^ (d : ℝ)) :=
      (measure_mono hsub).trans hball
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (mul_nonneg hass.Ci_pos.le (Real.rpow_nonneg hεi.le _))] at hreal
  have hsum_γb : ∑ k : Fin mb, μb.real (Ab k) = 1 := by
    have hunion_b : (⋃ k ∈ (Finset.univ : Finset (Fin mb)), Ab k) = Γ := by
      simpa using hvor_b.iUnion_eq
    have h1 : ∑ k : Fin mb, μb (Ab k) = 1 := by
      rw [← measure_biUnion_finset (fun j _ k _ hjk ↦ hvor_b.pairwiseDisjoint hjk)
        (fun k _ ↦ hvor_b.measurable_cell k), hunion_b, hass.μb_set]
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_sum (fun k _ ↦ measure_ne_top μb (Ab k)), ENNReal.toReal_one] at h2
    exact h2
  have hsum_γi : ∑ l : Fin mi, μi.real (Ai l) = 1 := by
    have hunion_i : (⋃ l ∈ (Finset.univ : Finset (Fin mi)), Ai l) = U := by
      simpa using hvor_i.iUnion_eq
    have h1 : ∑ l : Fin mi, μi (Ai l) = 1 := by
      rw [← measure_biUnion_finset (fun j _ k _ hjk ↦ hvor_i.pairwiseDisjoint hjk)
        (fun l _ ↦ hvor_i.measurable_cell l), hunion_i, hass.μi_set]
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_sum (fun l _ ↦ measure_ne_top μi (Ai l)), ENNReal.toReal_one] at h2
    exact h2
  have hsum_prod : ∑ p : Fin mb × Fin mi, μb.real (Ab p.1) * μi.real (Ai p.2) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hsum_γi, mul_one, hsum_γb]
  have hmb_pos : (0 : ℝ) < mb := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hmb)
  have hmi_pos : (0 : ℝ) < mi := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hmi)
  let wconst : ℝ := Cb * εb ^ ((d : ℝ) - 1) * (Ci * εi ^ (d : ℝ))
  have hw_bound :
      ∑ p : Fin mb × Fin mi,
        (μb.real (Ab p.1) * μi.real (Ai p.2)) * pointwiseLoss F A_h (Tb p.1) (Ti p.2) ≤
      wconst * ∑ p : Fin mb × Fin mi, pointwiseLoss F A_h (Tb p.1) (Ti p.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (pointwiseLoss_nonneg _ _ _ _)
    exact mul_le_mul (hγb_le p.1) (hγi_le p.2) ENNReal.toReal_nonneg
      (mul_nonneg hass.Cb_pos.le (Real.rpow_nonneg hεb.le _))
  calc
    expectedLoss μb μi F A_h
      = ∑ p : Fin mb × Fin mi, ∫ x in rect p, pointwiseLoss F A_h x.1 x.2 ∂(μb.prod μi) := hexp_eq
    _ ≤ ∑ p : Fin mb × Fin mi,
          (μb.real (Ab p.1) * μi.real (Ai p.2)) *
            (3 * pointwiseLoss F A_h (Tb p.1) (Ti p.2) + rem) :=
        Finset.sum_le_sum fun p _ ↦ hcell_int p
    _ = 3 * (∑ p : Fin mb × Fin mi,
          (μb.real (Ab p.1) * μi.real (Ai p.2)) * pointwiseLoss F A_h (Tb p.1) (Ti p.2)) +
        (∑ p : Fin mb × Fin mi, μb.real (Ab p.1) * μi.real (Ai p.2)) * rem := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_left_comm _ (3 : ℝ),
          ← Finset.mul_sum]
    _ ≤ 3 * (wconst * ∑ p : Fin mb × Fin mi, pointwiseLoss F A_h (Tb p.1) (Ti p.2)) + rem := by
        rw [hsum_prod, one_mul]
        linarith
    _ = 3 * Cb * Ci * (mb : ℝ) * (mi : ℝ) * εb ^ ((d : ℝ) - 1) * εi ^ (d : ℝ) *
          empiricalLoss F A_h Tb Ti +
        3 * (L_F : ℝ) ^ 2 * εb ^ (2 * (a : ℝ)) +
        3 * (L_A : ℝ) ^ 2 * εi ^ (2 * (a : ℝ)) := by
        rw [empiricalLoss_def, Fintype.sum_prod_type]
        have hmb_ne : (mb : ℝ) ≠ 0 := hmb_pos.ne'
        have hmi_ne : (mi : ℝ) ≠ 0 := hmi_pos.ne'
        dsimp [wconst, rem]
        field_simp [hmb_ne, hmi_ne]
        ring

/-- Specialization of Lemma 1 (`\label{eq6_1}`) to the integral-operator representation
$F(x_b) = m(x_b) + \int_\Gamma n(x_1, x_b)\,d\mu_b(x_1)$ and
$A[h](x_i) = \int_U z(x_2, x_i)\,d\mu_i(x_2)$ (`\label{eq4_2}`). -/
theorem lemma1_integral_kernel_bound {d mb mi : ℕ}
    (hmb : 1 ≤ mb) (hmi : 1 ≤ mi)
    {U Γ : Set (EuclideanSpace ℝ (Fin d))} (hU_meas : MeasurableSet U) (hΓ_meas : MeasurableSet Γ)
    {μb μi : Measure (EuclideanSpace ℝ (Fin d))} {cb Cb ci Ci εb₀ εi₀ : ℝ}
    (hass : BianConvergenceAssumptions U Γ μb μi cb Cb ci Ci εb₀ εi₀)
    {L_m L_n L_z a : ℝ≥0}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {n z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : HolderOnWith L_m a m Γ)
    (hn_int : ∀ xb ∈ Γ, IntegrableOn (fun x1 ↦ n x1 xb) Γ μb)
    (hn : ∀ x1 ∈ Γ, HolderOnWith L_n a (fun xb ↦ n x1 xb) Γ)
    (hz_int : ∀ xi ∈ U, IntegrableOn (fun x2 ↦ z x2 xi) U μi)
    (hz : ∀ x2 ∈ U, HolderOnWith L_z a (fun xi ↦ z x2 xi) U)
    (hint : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pointwiseLoss (fun xb ↦ m xb + ∫ x1 in Γ, n x1 xb ∂μb)
        (fun xi ↦ ∫ x2 in U, z x2 xi ∂μi) p.1 p.2) (μb.prod μi))
    {Tb : Fin mb → EuclideanSpace ℝ (Fin d)} {Ti : Fin mi → EuclideanSpace ℝ (Fin d)}
    {εb εi : ℝ} (hεb : 0 < εb) (hεi : 0 < εi)
    (hnet_b : IsEpsNet Γ Tb εb) (hnet_i : IsEpsNet U Ti εi) :
    let F : EuclideanSpace ℝ (Fin d) → ℝ := fun xb ↦ m xb + ∫ x1 in Γ, n x1 xb ∂μb
    let A_h : EuclideanSpace ℝ (Fin d) → ℝ := fun xi ↦ ∫ x2 in U, z x2 xi ∂μi
    expectedLoss μb μi F A_h ≤
      3 * Cb * Ci * (mb : ℝ) * (mi : ℝ) * εb ^ ((d : ℝ) - 1) * εi ^ (d : ℝ) *
        empiricalLoss F A_h Tb Ti +
      3 * ((L_m : ℝ) + (L_n : ℝ)) ^ 2 * εb ^ (2 * (a : ℝ)) +
      3 * (L_z : ℝ) ^ 2 * εi ^ (2 * (a : ℝ)) := by
  have : IsProbabilityMeasure μb := hass.prob_μb
  have : IsProbabilityMeasure μi := hass.prob_μi
  have hF_hold : HolderOnWith (L_m + L_n) a
      (fun xb ↦ m xb + ∫ x1 in Γ, n x1 xb ∂μb) Γ := by
    have h1 := holderOnWith_setIntegral hΓ_meas (measure_ne_top μb Γ) hn_int hn
    have hμb_real : (⟨μb.real Γ, ENNReal.toReal_nonneg⟩ : ℝ≥0) = (1 : ℝ≥0) := by
      ext
      simp [Measure.real, hass.μb_set]
    rw [hμb_real, one_mul] at h1
    intro x hx y hy
    calc
      edist (m x + ∫ x1 in Γ, n x1 x ∂μb) (m y + ∫ x1 in Γ, n x1 y ∂μb)
        ≤ edist (m x) (m y) + edist (∫ x1 in Γ, n x1 x ∂μb) (∫ x1 in Γ, n x1 y ∂μb) :=
          edist_add_add_le _ _ _ _
      _ ≤ (L_m : ℝ≥0∞) * edist x y ^ (a : ℝ) + (L_n : ℝ≥0∞) * edist x y ^ (a : ℝ) :=
          add_le_add (hm x hx y hy) (h1 x hx y hy)
      _ = ((L_m + L_n : ℝ≥0) : ℝ≥0∞) * edist x y ^ (a : ℝ) := by
          rw [ENNReal.coe_add, add_mul]
  have hA_hold : HolderOnWith L_z a (fun xi ↦ ∫ x2 in U, z x2 xi ∂μi) U := by
    have h1 := holderOnWith_setIntegral hU_meas (measure_ne_top μi U) hz_int hz
    have hμi_real : (⟨μi.real U, ENNReal.toReal_nonneg⟩ : ℝ≥0) = (1 : ℝ≥0) := by
      ext
      simp [Measure.real, hass.μi_set]
    rwa [hμi_real, one_mul] at h1
  simpa using lemma1_deterministic_generalization_bound hmb hmi hU_meas hΓ_meas hass
    hF_hold hA_hold hint hεb hεi hnet_b hnet_i

end Papers.arxiv_2501_08006
