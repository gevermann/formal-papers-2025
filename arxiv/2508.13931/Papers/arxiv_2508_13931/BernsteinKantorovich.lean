module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Adell, J. T. Alcalá, C.
   Sangüesa, "Random positive linear operators and their applications to nonparametric
   statistics", arXiv:2508.13931 (v1), https://arxiv.org/abs/2508.13931, DOI:
   https://doi.org/10.1007/s11749-025-00984-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13931.Defs

/-!
# Bernstein–Kantorovich Type Operators (`arXiv:2508.13931v1`, Section 3)

Section 3 of José A. Adell, J. T. Alcalá, and C. Sangüesa,
*"Random positive linear operators and their applications to nonparametric statistics"*,
`arXiv:2508.13931v1` (*Test* 34, 981–1011, 2025), formalized under standard Lean axioms inside
`namespace Papers.arxiv_2508_13931`:

* Iterated forward differences and the Irwin–Hall B-spline identity, and Bernstein derivative
  representations.
* **Theorem 3.1** (`\label{tecobe}`, equations `\label{beupbo}` and `\label{beunbo}`):
  Păltănea's pointwise second-modulus bound (`3/2`) and uniform Ditzian–Totik bound (`5/2`, and
  sharp `2`) for Bernstein polynomials $B_m(f)$.
* **Theorem 3.2** (`\label{thkabo}`, equations `\label{thkab1}` and `\label{thkab2}`):
  pointwise and uniform approximation bounds for general shifted-binomial positive linear operators
  $L_{m, k}(f)$ (`unitInterval.shiftedBinomialMap`), proved in full via the paper's contraction
  scaling $f_a(y) = f(a y)$, with specializations to `bernsteinKantorovichMap`
  ($B_{m, k}$) and `derivVarianceOperator` ($L_{m, k}$ of Section 6) plus uniform convergence as
  $m \to \infty$.
* **Theorem 3.3**: exponential localization for locally constant functions on an
  open subinterval $(a, b) \subseteq [0, 1]$ in terms of the Bernoulli relative entropy
  $r(x, \theta)$.

## Main declarations

* `Papers.arxiv_2508_13931.fwdDiff_iter_eq_alternating_sum`,
  `Papers.arxiv_2508_13931.fwdDiff_iter_eq_expectation_irwinHall`,
  `Papers.arxiv_2508_13931.bernsteinDerivMap_eq_descFactorial_div_pow_smul`
* `Papers.arxiv_2508_13931.abs_bernsteinPosLinearMap_sub_le`,
  `Papers.arxiv_2508_13931.norm_bernsteinPosLinearMap_sub_le`
* `Papers.arxiv_2508_13931.abs_shiftedBinomialMap_sub_le`,
  `Papers.arxiv_2508_13931.norm_shiftedBinomialMap_sub_le`,
  `Papers.arxiv_2508_13931.abs_bernsteinKantorovichMap_sub_le`,
  `Papers.arxiv_2508_13931.norm_bernsteinKantorovichMap_sub_le`,
  `Papers.arxiv_2508_13931.abs_derivVarianceOperator_sub_le`,
  `Papers.arxiv_2508_13931.norm_derivVarianceOperator_sub_le`
* `Papers.arxiv_2508_13931.abs_shiftedBinomialMap_sub_le_exp`,
  `Papers.arxiv_2508_13931.abs_bernsteinPosLinearMap_sub_le_exp`,
  `Papers.arxiv_2508_13931.abs_derivVarianceOperator_sub_le_exp`

## Source correspondence

* `randlindArxiv.tex`:
  `\label{seappr}`, `\label{thnull}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2508_13931

/-! ### Forward Differences and Bernstein Derivatives -/

/-- Explicit binomial alternating-sum representation of the $k$-th forward difference
$\Delta_h^k f(x) = \sum_{j = 0}^k \binom{k}{j} (-1)^{k - j} f(x + j h)$. -/
theorem fwdDiff_iter_eq_alternating_sum (k : ℕ) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    (fwdDiff h)^[k] f x =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * f (x + (j : ℝ) * h) :=
  unitInterval.fwdDiff_iter_eq_sum_shift_real k f h x

/-- Probabilistic B-spline representation $\Delta_h^k f(x) = h^k \widetilde{\mathbb{E}}[f^{(k)}(x +
h (\widetilde{V}_1 + \dots + \widetilde{V}_k))]$ for $f \in C^k([0, 1])$. -/
theorem fwdDiff_iter_eq_expectation_irwinHall {k : ℕ} {x h : ℝ} (hh : 0 ≤ h)
    (hx0 : 0 ≤ x) (hxk : x + (k : ℝ) * h ≤ 1) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f unitInterval) :
    (fwdDiff h)^[k] f x =
      h ^ k * ∫ t, iteratedDerivWithin k f unitInterval (x + h * t)
        ∂(TauCeti.Probability.irwinHallMeasure k) :=
  unitInterval.fwdDiff_iter_eq_integral_irwinHall hf hh hx0 hxk

/-- Exact Bernstein–Kantorovich derivative representation
$B_m^{(k)}(f) = \frac{(m)_k}{m^k} B_{m, k}(f^{(k)})$ on $C([0, 1], \mathbb{R})$ for
$f \in C^k([0, 1])$ and $m > k$. -/
theorem bernsteinDerivMap_eq_descFactorial_div_pow_smul {m k : ℕ} (hm : k < m) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f unitInterval) :
    unitInterval.bernsteinDerivMap m k f =
      ((m.descFactorial k : ℝ) / (m : ℝ) ^ k) •
        unitInterval.bernsteinKantorovichMap m k hm (iteratedDerivUnitInterval k f hf) :=
  unitInterval.bernsteinDerivMap_eq_smul_bernsteinKantorovichMap_of_eq hm hf
    fun t ↦ iteratedDerivUnitInterval_apply k f hf t

/-! ### Theorem 3.1: Bernstein Polynomial Smoothness Bounds -/

/-- **Theorem 3.1, equation (10)**: pointwise second-modulus
estimate $|B_m(f; x) - f(x)| \le \frac{3}{2} \omega_2(f; \sigma(x) / \sqrt{m})$ for $m \ge 1$ and
$f \in C([0, 1], \mathbb{R})$. -/
theorem abs_bernsteinPosLinearMap_sub_le {m : ℕ} (hm : 1 ≤ m) (f : C(unitInterval, ℝ))
    (x : unitInterval) :
    |bernsteinPosLinearMap m f x - f x| ≤
      (3 / 2 : ℝ) * f.secondModulusOfContinuity (unitInterval.jacobiWeight x / Real.sqrt m) :=
  PositiveLinearMap.abs_bernsteinPosLinearMap_sub_le_secondModulusOfContinuity hm f x

/-- **Theorem 3.1, equation (11)**: uniform Ditzian–Totik
second-modulus estimate $\|B_m(f) - f\| \le \frac{5}{2} \omega_2^\sigma(f; 1 / \sqrt{m})$ for
$m \ge 1$ and $f \in C([0, 1], \mathbb{R})$. -/
theorem norm_bernsteinPosLinearMap_sub_le {m : ℕ} (hm : 1 ≤ m) (f : C(unitInterval, ℝ)) :
    ‖bernsteinPosLinearMap m f - f‖ ≤
      (5 / 2 : ℝ) *
        ContinuousMap.ditzianTotikModulus unitInterval.jacobiWeight f (1 / Real.sqrt m) :=
  PositiveLinearMap.norm_bernsteinPosLinearMap_sub_le_five_halves_mul_ditzianTotikModulus hm f

/-! ### Theorem 3.2: Shifted-Binomial & Bernstein–Kantorovich Bounds -/

/-- Subadditivity $\omega(f; k \delta) \le k \omega(f; \delta)$ of the first modulus of continuity
on `unitInterval` for $k \in \mathbb{N}$ and $\delta \ge 0$. -/
theorem modulusOfContinuity_unitInterval_nat_mul_le (f : C(unitInterval, ℝ)) (k : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.modulusOfContinuity f ((k : ℝ) * δ) ≤ (k : ℝ) * Metric.modulusOfContinuity f δ := by
  let g : ℝ → ℝ := fun t ↦ f (Set.projIcc 0 1 zero_le_one t)
  have hfg : (fun x : unitInterval ↦ g x) = ⇑f := by
    ext x
    simp [g, Set.projIcc_of_mem zero_le_one x.2]
  have hbdd : Bornology.IsBounded (g '' unitInterval) := by
    have himg : g '' unitInterval = Set.range f := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, by simp [g, Set.projIcc_of_mem zero_le_one ht]⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, x.2, by simp [g, Set.projIcc_of_mem zero_le_one x.2]⟩
    rw [himg]
    exact (isCompact_range f.continuous).isBounded
  rw [← hfg, Metric.modulusOfContinuity_comp_subtype unitInterval ((k : ℝ) * δ),
    Metric.modulusOfContinuity_comp_subtype unitInterval δ]
  exact Metric.modulusOfContinuityOn_nat_mul_le (convex_Icc 0 1) hbdd k hδ

/-- Pointwise bound $|f(x) - f(y)| \le \omega(f; \delta)$ on `unitInterval` whenever
$|(x : \mathbb{R}) - y| \le \delta$. -/
theorem abs_sub_le_modulusOfContinuity_unitInterval (f : C(unitInterval, ℝ))
    {x y : unitInterval} {δ : ℝ} (hxy : |(x : ℝ) - y| ≤ δ) :
    |f x - f y| ≤ Metric.modulusOfContinuity f δ := by
  rw [Metric.modulusOfContinuity_apply, ← Real.norm_eq_abs]
  have hbdd : Bornology.IsBounded (⇑f '' Set.univ) := by
    rw [Set.image_univ]
    exact (isCompact_range f.continuous).isBounded
  exact Metric.norm_sub_le_modulusOfContinuityOn hbdd (Set.mem_univ x) (Set.mem_univ y)
    (by simpa [Subtype.dist_eq, Real.dist_eq] using hxy)

/-- At order $k = 0$, every probability measure concentrated on $[0, 0]$ induces the classical
Bernstein operator $B_m$ (`shiftedBinomialMap m 0 = bernsteinPosLinearMap m`). -/
theorem shiftedBinomialMap_zero_order (m : ℕ) (hm : 0 < m) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 ((0 : ℕ) : ℝ)) = 1) :
    unitInterval.shiftedBinomialMap m 0 hm ν hν = bernsteinPosLinearMap m := by
  ext f x
  rw [unitInterval.shiftedBinomialMap_apply, bernsteinPosLinearMap_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hae : ∀ᵐ t ∂ν, t ∈ Set.Icc (0 : ℝ) 0 := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff measurableSet_Icc).mpr (by simpa using hν)
  have hae_eq :
      (fun t : ℝ ↦ f (Set.projIcc 0 1 zero_le_one (((j : ℝ) + t) / m))) =ᵐ[ν]
        fun _ : ℝ ↦ f (bernstein.z j) := by
    filter_upwards [hae] with t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    have hj_mem : ((j : ℝ) / m) ∈ unitInterval :=
      ⟨by positivity,
        div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt) (by positivity)⟩
    have hz : Set.projIcc 0 1 zero_le_one (((j : ℝ) + 0) / m) = bernstein.z j := by
      rw [add_zero, Set.projIcc_of_mem zero_le_one hj_mem]
      ext
      simp [bernstein.z]
    rw [hz]
  rw [integral_congr_ae hae_eq, integral_const, probReal_univ, one_smul]

/-- Core contraction decomposition of the proof of Theorem 3.2 (`randlindArxiv.tex`, line 295): for
$1 \le k < m$ and $a = 1 - k / m = (m - k) / m$,
$|L_{m, k}(f; x) - f(x)| \le 2 \omega(f; k / m) + |B_{m - k}(f_a; x) - f_a(x)|$. -/
theorem abs_shiftedBinomialMap_sub_le_two_mul_modulus_add_bernstein {m k : ℕ} (hk : 1 ≤ k)
    (hm : k < m) (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 (k : ℝ)) = 1)
    (f : C(unitInterval, ℝ)) (x : unitInterval) :
    let a : ℝ := ((m - k : ℕ) : ℝ) / m
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le m k) (by positivity)
    let fa : C(unitInterval, ℝ) := f.comp (unitInterval.scaleLeft a ha0 ha1)
    |unitInterval.shiftedBinomialMap m k hm ν hν f x - f x| ≤
      2 * Metric.modulusOfContinuity f ((k : ℝ) / m) +
        |bernsteinPosLinearMap (m - k) fa x - fa x| := by
  intro a ha0 ha1 fa
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)
  have hmk_pos : (0 : ℝ) < (m - k : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hm)
  have ha_sub : 1 - a = (k : ℝ) / m := by
    dsimp [a]
    rw [Nat.cast_sub hm.le]
    field_simp
    ring
  -- Step 1: Bound `|L_{m,k}(f; x) - B_{m-k}(f_a; x)| ≤ ω(f; k/m)`
  have hdiff1 : |unitInterval.shiftedBinomialMap m k hm ν hν f x -
      bernsteinPosLinearMap (m - k) fa x| ≤ Metric.modulusOfContinuity f ((k : ℝ) / m) := by
    rw [unitInterval.shiftedBinomialMap_apply, bernsteinPosLinearMap_apply,
      ← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin (m - k + 1),
        |bernstein (m - k) j x * ∫ t, f (Set.projIcc 0 1 zero_le_one (((j : ℝ) + t) / m)) ∂ν -
            bernstein (m - k) j x * fa (bernstein.z j)| ≤
          bernstein (m - k) j x * Metric.modulusOfContinuity f ((k : ℝ) / m) := by
      intro j
      have hbn : 0 ≤ bernstein (m - k) j x := bernstein_nonneg
      rw [← mul_sub, abs_mul, abs_of_nonneg hbn]
      refine mul_le_mul_of_nonneg_left ?_ hbn
      have hconst : fa (bernstein.z j) = ∫ _ : ℝ, fa (bernstein.z j) ∂ν := by
        rw [integral_const, probReal_univ, one_smul]
      have hint_lhs : Integrable
          (fun t : ℝ ↦ f (Set.projIcc 0 1 zero_le_one (((j : ℝ) + t) / m))) ν := by
        refine Integrable.of_bound (f.continuous.comp (by fun_prop)).aestronglyMeasurable ‖f‖ ?_
        exact Filter.Eventually.of_forall fun t ↦ f.norm_coe_le_norm _
      rw [hconst, ← integral_sub hint_lhs (integrable_const _)]
      refine abs_integral_le_integral_abs.trans ?_
      have hae_le : ∀ᵐ t ∂ν,
          |f (Set.projIcc 0 1 zero_le_one (((j : ℝ) + t) / m)) - fa (bernstein.z j)| ≤
            Metric.modulusOfContinuity f ((k : ℝ) / m) := by
        have hae_Icc : ∀ᵐ t ∂ν, t ∈ Set.Icc (0 : ℝ) k := by
          rw [ae_iff]
          exact (prob_compl_eq_zero_iff measurableSet_Icc).mpr hν
        filter_upwards [hae_Icc] with t ht
        have hj_le : j.val ≤ m - k := Nat.lt_succ_iff.mp j.isLt
        have hmem_jt : ((j : ℝ) + t) / m ∈ unitInterval := by
          have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
          refine ⟨div_nonneg (by linarith [ht.1]) hm_pos.le, ?_⟩
          rw [div_le_one hm_pos]
          have hj_real : (j : ℝ) ≤ (m - k : ℕ) := by exact_mod_cast hj_le
          rw [Nat.cast_sub hm.le] at hj_real
          linarith [ht.2]
        have hfa_eq : fa (bernstein.z j) =
            f ⟨(j : ℝ) / m, ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le,
              div_le_one_of_le₀ (by exact_mod_cast hj_le.trans (Nat.sub_le m k)) hm_pos.le⟩⟩ := by
          dsimp [fa]
          congr 1
          ext
          simp only [unitInterval.coe_scaleLeft_apply, bernstein.z, a]
          have hne : ((m - k : ℕ) : ℝ) ≠ 0 := hmk_pos.ne'
          field_simp
        have hproj : Set.projIcc 0 1 zero_le_one (((j : ℝ) + t) / m) =
            ⟨((j : ℝ) + t) / m, hmem_jt⟩ := Set.projIcc_of_mem zero_le_one hmem_jt
        rw [hproj, hfa_eq]
        refine abs_sub_le_modulusOfContinuity_unitInterval f ?_
        have hsub : ((j : ℝ) + t) / m - (j : ℝ) / m = t / m := by ring
        rw [hsub, abs_of_nonneg (div_nonneg ht.1 hm_pos.le)]
        exact div_le_div_of_nonneg_right ht.2 hm_pos.le
      calc
        ∫ t, |f (Set.projIcc 0 1 zero_le_one (((j : ℝ) + t) / m)) - fa (bernstein.z j)| ∂ν
          ≤ ∫ _, Metric.modulusOfContinuity f ((k : ℝ) / m) ∂ν :=
            integral_mono_ae (hint_lhs.sub (integrable_const _)).abs (integrable_const _) hae_le
        _ = Metric.modulusOfContinuity f ((k : ℝ) / m) := by
            rw [integral_const, probReal_univ, one_smul]
    calc
      |∑ j : Fin (m - k + 1),
          (bernstein (m - k) j x * ∫ t, f (Set.projIcc 0 1 zero_le_one (((j : ℝ) + t) / m)) ∂ν -
            bernstein (m - k) j x * fa (bernstein.z j))|
        ≤ ∑ j : Fin (m - k + 1),
            bernstein (m - k) j x * Metric.modulusOfContinuity f ((k : ℝ) / m) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j)
      _ = (∑ j : Fin (m - k + 1), bernstein (m - k) j x) *
            Metric.modulusOfContinuity f ((k : ℝ) / m) := (Finset.sum_mul _ _ _).symm
      _ = Metric.modulusOfContinuity f ((k : ℝ) / m) := by rw [bernstein.probability, one_mul]
  -- Step 2: Bound `|f_a(x) - f(x)| ≤ ω(f; k/m)`
  have hdiff3 : |fa x - f x| ≤ Metric.modulusOfContinuity f ((k : ℝ) / m) := by
    dsimp [fa]
    refine abs_sub_le_modulusOfContinuity_unitInterval f ?_
    rw [unitInterval.coe_scaleLeft_apply, show a * (x : ℝ) - x = -((1 - a) * x) by ring, abs_neg,
      ha_sub, abs_of_nonneg (mul_nonneg (by positivity) x.2.1)]
    exact mul_le_of_le_one_right (by positivity) x.2.2
  -- Combine via triangle inequality
  have hsplit : unitInterval.shiftedBinomialMap m k hm ν hν f x - f x =
      (unitInterval.shiftedBinomialMap m k hm ν hν f x - bernsteinPosLinearMap (m - k) fa x) +
        ((bernsteinPosLinearMap (m - k) fa x - fa x) + (fa x - f x)) := by ring
  have htri1 := abs_add_le
    (unitInterval.shiftedBinomialMap m k hm ν hν f x - bernsteinPosLinearMap (m - k) fa x)
    ((bernsteinPosLinearMap (m - k) fa x - fa x) + (fa x - f x))
  have htri2 := abs_add_le (bernsteinPosLinearMap (m - k) fa x - fa x) (fa x - f x)
  rw [hsplit]
  linarith

/-- **Theorem 3.2, equation (17)**: pointwise approximation
bound $|L_{m, k}(f; x) - f(x)| \le 2 k \omega(f; 1 / m) + \frac{3}{2} \omega_2(f; \sigma(x) /
\sqrt{m})$ for any $k \in \mathbb{N}$, $m > k$, probability measure $\nu$ on $[0, k]$, and
$f \in C([0, 1], \mathbb{R})$. -/
theorem abs_shiftedBinomialMap_sub_le {m k : ℕ} (hm : k < m) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 (k : ℝ)) = 1) (f : C(unitInterval, ℝ))
    (x : unitInterval) :
    |unitInterval.shiftedBinomialMap m k hm ν hν f x - f x| ≤
      2 * (k : ℝ) * Metric.modulusOfContinuity f (1 / (m : ℝ)) +
        (3 / 2 : ℝ) * f.secondModulusOfContinuity (unitInterval.jacobiWeight x / Real.sqrt m) := by
  rcases eq_or_ne k 0 with rfl | hk_ne
  · rw [shiftedBinomialMap_zero_order m hm ν hν, Nat.cast_zero, mul_zero, zero_mul, zero_add]
    exact abs_bernsteinPosLinearMap_sub_le hm f x
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk_ne
    have hmk1 : 1 ≤ m - k := Nat.sub_pos_of_lt hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)
    have hmk_pos : (0 : ℝ) < (m - k : ℕ) := Nat.cast_pos.mpr hmk1
    let a : ℝ := ((m - k : ℕ) : ℝ) / m
    have ha0_pos : 0 < a := div_pos hmk_pos hm_pos
    have ha1 : a ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le m k) hm_pos.le
    let fa : C(unitInterval, ℝ) := f.comp (unitInterval.scaleLeft a ha0_pos.le ha1)
    have hcore := abs_shiftedBinomialMap_sub_le_two_mul_modulus_add_bernstein hk hm ν hν f x
    have hmod1 : Metric.modulusOfContinuity f ((k : ℝ) / m) ≤
        (k : ℝ) * Metric.modulusOfContinuity f (1 / (m : ℝ)) := by
      rw [show (k : ℝ) / m = (k : ℝ) * (1 / (m : ℝ)) by ring]
      exact modulusOfContinuity_unitInterval_nat_mul_le f k (by positivity)
    have hbern := abs_bernsteinPosLinearMap_sub_le hmk1 fa x
    have hscale := ContinuousMap.secondModulusOfContinuity_comp_scaleLeft_le f ha0_pos ha1
      (unitInterval.jacobiWeight x / Real.sqrt (m - k : ℕ))
    have hstep_le : a * (unitInterval.jacobiWeight x / Real.sqrt (m - k : ℕ)) ≤
        unitInterval.jacobiWeight x / Real.sqrt m := by
      have ha_div : a / Real.sqrt (m - k : ℕ) ≤ 1 / Real.sqrt m := by
        dsimp [a]
        rw [div_div, div_le_div_iff₀ (mul_pos hm_pos (Real.sqrt_pos.mpr hmk_pos))
          (Real.sqrt_pos.mpr hm_pos), one_mul]
        calc
          ((m - k : ℕ) : ℝ) * Real.sqrt m
            = (Real.sqrt (m - k : ℕ) * Real.sqrt (m - k : ℕ)) * Real.sqrt m := by
                rw [Real.mul_self_sqrt hmk_pos.le]
          _ = Real.sqrt (m - k : ℕ) * (Real.sqrt (m - k : ℕ) * Real.sqrt m) := by ring
          _ ≤ Real.sqrt (m - k : ℕ) * (Real.sqrt m * Real.sqrt m) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
                    (by exact_mod_cast Nat.sub_le m k)) (Real.sqrt_nonneg _))
                  (Real.sqrt_nonneg _)
          _ = (m : ℝ) * Real.sqrt (m - k : ℕ) := by rw [Real.mul_self_sqrt hm_pos.le]; ring
      calc
        a * (unitInterval.jacobiWeight x / Real.sqrt (m - k : ℕ))
          = (a / Real.sqrt (m - k : ℕ)) * unitInterval.jacobiWeight x := by ring
        _ ≤ (1 / Real.sqrt m) * unitInterval.jacobiWeight x :=
            mul_le_mul_of_nonneg_right ha_div (unitInterval.jacobiWeight_nonneg x)
        _ = unitInterval.jacobiWeight x / Real.sqrt m := by ring
    have hmod2 :
        fa.secondModulusOfContinuity (unitInterval.jacobiWeight x / Real.sqrt (m - k : ℕ)) ≤
          f.secondModulusOfContinuity (unitInterval.jacobiWeight x / Real.sqrt m) :=
      hscale.trans (f.secondModulusOfContinuity_mono hstep_le)
    dsimp only at hcore
    linarith

/-- **Theorem 3.2, equation (18)**: uniform approximation
bound $\|L_{m, k}(f) - f\| \le 2 k \omega(f; 1 / m) + \frac{5}{2} \omega_2^\sigma(f; 1 / \sqrt{m})$
for any $k \in \mathbb{N}$, $m > k$, probability measure $\nu$ on $[0, k]$, and
$f \in C([0, 1], \mathbb{R})$. -/
theorem norm_shiftedBinomialMap_sub_le {m k : ℕ} (hm : k < m) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 (k : ℝ)) = 1) (f : C(unitInterval, ℝ)) :
    ‖unitInterval.shiftedBinomialMap m k hm ν hν f - f‖ ≤
      2 * (k : ℝ) * Metric.modulusOfContinuity f (1 / (m : ℝ)) +
        (5 / 2 : ℝ) *
          ContinuousMap.ditzianTotikModulus unitInterval.jacobiWeight f (1 / Real.sqrt m) := by
  rcases eq_or_ne k 0 with rfl | hk_ne
  · rw [shiftedBinomialMap_zero_order m hm ν hν, Nat.cast_zero, mul_zero, zero_mul, zero_add]
    exact norm_bernsteinPosLinearMap_sub_le hm f
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk_ne
    have hmk1 : 1 ≤ m - k := Nat.sub_pos_of_lt hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)
    have hmk_pos : (0 : ℝ) < (m - k : ℕ) := Nat.cast_pos.mpr hmk1
    let a : ℝ := ((m - k : ℕ) : ℝ) / m
    have ha0_pos : 0 < a := div_pos hmk_pos hm_pos
    have ha1 : a ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le m k) hm_pos.le
    let fa : C(unitInterval, ℝ) := f.comp (unitInterval.scaleLeft a ha0_pos.le ha1)
    have hrhs_nn : 0 ≤ 2 * (k : ℝ) * Metric.modulusOfContinuity f (1 / (m : ℝ)) +
        (5 / 2 : ℝ) *
          ContinuousMap.ditzianTotikModulus unitInterval.jacobiWeight f (1 / Real.sqrt m) := by
      have h1 := Metric.modulusOfContinuity_nonneg f (1 / (m : ℝ))
      have h2 := ContinuousMap.ditzianTotikModulus_nonneg unitInterval.jacobiWeight f
        (1 / Real.sqrt m)
      positivity
    rw [ContinuousMap.norm_le _ hrhs_nn]
    intro x
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
    have hcore := abs_shiftedBinomialMap_sub_le_two_mul_modulus_add_bernstein hk hm ν hν f x
    have hmod1 : Metric.modulusOfContinuity f ((k : ℝ) / m) ≤
        (k : ℝ) * Metric.modulusOfContinuity f (1 / (m : ℝ)) := by
      rw [show (k : ℝ) / m = (k : ℝ) * (1 / (m : ℝ)) by ring]
      exact modulusOfContinuity_unitInterval_nat_mul_le f k (by positivity)
    have hbern_pt : |bernsteinPosLinearMap (m - k) fa x - fa x| ≤
        ‖bernsteinPosLinearMap (m - k) fa - fa‖ := by
      simpa [Real.norm_eq_abs] using (bernsteinPosLinearMap (m - k) fa - fa).norm_coe_le_norm x
    have hbern := norm_bernsteinPosLinearMap_sub_le hmk1 fa
    have hscale := ContinuousMap.ditzianTotikModulus_jacobiWeight_comp_scaleLeft_le f ha0_pos ha1
      (1 / Real.sqrt (m - k : ℕ))
    have hstep_eq : (1 / Real.sqrt (m - k : ℕ)) * Real.sqrt a = 1 / Real.sqrt m := by
      dsimp [a]
      rw [Real.sqrt_div hmk_pos.le]
      have hne : Real.sqrt (m - k : ℕ) ≠ 0 := (Real.sqrt_pos.mpr hmk_pos).ne'
      field_simp
    rw [hstep_eq] at hscale
    dsimp only at hcore
    linarith

/-- Theorem 3.2 specialized to the Bernstein–Kantorovich operator $B_{m, k}$
(`unitInterval.bernsteinKantorovichMap`). -/
theorem abs_bernsteinKantorovichMap_sub_le {m k : ℕ} (hm : k < m) (f : C(unitInterval, ℝ))
    (x : unitInterval) :
    |unitInterval.bernsteinKantorovichMap m k hm f x - f x| ≤
      2 * (k : ℝ) * Metric.modulusOfContinuity f (1 / (m : ℝ)) +
        (3 / 2 : ℝ) * f.secondModulusOfContinuity (unitInterval.jacobiWeight x / Real.sqrt m) := by
  rw [unitInterval.bernsteinKantorovichMap_def]
  exact abs_shiftedBinomialMap_sub_le hm (TauCeti.Probability.irwinHallMeasure k)
    (unitInterval.irwinHallMeasure_Icc k) f x

/-- Uniform Theorem 3.2 specialized to the Bernstein–Kantorovich operator $B_{m, k}$. -/
theorem norm_bernsteinKantorovichMap_sub_le {m k : ℕ} (hm : k < m) (f : C(unitInterval, ℝ)) :
    ‖unitInterval.bernsteinKantorovichMap m k hm f - f‖ ≤
      2 * (k : ℝ) * Metric.modulusOfContinuity f (1 / (m : ℝ)) +
        (5 / 2 : ℝ) *
          ContinuousMap.ditzianTotikModulus unitInterval.jacobiWeight f (1 / Real.sqrt m) := by
  rw [unitInterval.bernsteinKantorovichMap_def]
  exact norm_shiftedBinomialMap_sub_le hm (TauCeti.Probability.irwinHallMeasure k)
    (unitInterval.irwinHallMeasure_Icc k) f

/-- Theorem 3.2 specialized to Section 6's operator $L_{m, k}$ (`derivVarianceOperator`). -/
theorem abs_derivVarianceOperator_sub_le {m k : ℕ} (hk : 1 ≤ k) (hm : k < m)
    (ρ : C(unitInterval, ℝ)) (x : unitInterval) :
    |derivVarianceOperator m k hk hm ρ x - ρ x| ≤
      2 * (k : ℝ) * Metric.modulusOfContinuity ρ (1 / (m : ℝ)) +
        (3 / 2 : ℝ) * ρ.secondModulusOfContinuity (unitInterval.jacobiWeight x / Real.sqrt m) := by
  let _ : IsProbabilityMeasure (squaredBinomUniformMeasure k) :=
    isProbabilityMeasure_squaredBinomUniformMeasure hk
  rw [derivVarianceOperator_def]
  exact abs_shiftedBinomialMap_sub_le hm (squaredBinomUniformMeasure k)
    (squaredBinomUniformMeasure_Icc hk) ρ x

/-- Uniform Theorem 3.2 specialized to Section 6's operator $L_{m, k}$ (`derivVarianceOperator`). -/
theorem norm_derivVarianceOperator_sub_le {m k : ℕ} (hk : 1 ≤ k) (hm : k < m)
    (ρ : C(unitInterval, ℝ)) :
    ‖derivVarianceOperator m k hk hm ρ - ρ‖ ≤
      2 * (k : ℝ) * Metric.modulusOfContinuity ρ (1 / (m : ℝ)) +
        (5 / 2 : ℝ) *
          ContinuousMap.ditzianTotikModulus unitInterval.jacobiWeight ρ (1 / Real.sqrt m) := by
  let _ : IsProbabilityMeasure (squaredBinomUniformMeasure k) :=
    isProbabilityMeasure_squaredBinomUniformMeasure hk
  rw [derivVarianceOperator_def]
  exact norm_shiftedBinomialMap_sub_le hm (squaredBinomUniformMeasure k)
    (squaredBinomUniformMeasure_Icc hk) ρ

private lemma tendsto_one_div_add_pos (k : ℕ) :
    Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m + k + 1 : ℕ) : ℝ)) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Filter.Eventually.of_forall fun m ↦ Set.mem_Ioi.mpr (by positivity)⟩
  have hc := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat (k + 1))
  exact hc.congr fun m ↦ by simp [Nat.add_assoc]

/-- Uniform convergence $\lim_{m \to \infty} \|B_{m + k + 1, k}(f) - f\| = 0$ on
$C([0, 1], \mathbb{R})$ deduced from Theorem 3.2. -/
theorem tendsto_norm_bernsteinKantorovichMap_sub_zero (k : ℕ) (f : C(unitInterval, ℝ)) :
    Tendsto (fun m : ℕ ↦
      ‖unitInterval.bernsteinKantorovichMap (m + k + 1) k (by omega) f - f‖) atTop (𝓝 0) := by
  have h1 := tendsto_one_div_add_pos k
  have h2 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / Real.sqrt ((m + k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m + k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      h1.mono_right nhdsWithin_le_nhds
    have hsq := (Real.continuous_sqrt.tendsto 0).comp h0
    rw [Real.sqrt_zero] at hsq
    refine hsq.congr fun m ↦ ?_
    rw [Function.comp_apply, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hmod1 : Tendsto (fun m : ℕ ↦
      Metric.modulusOfContinuity f (1 / ((m + k + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
    (Metric.tendsto_modulusOfContinuity_of_compactSpace f).comp h1
  have hmod2 : Tendsto (fun m : ℕ ↦
      ContinuousMap.ditzianTotikModulus unitInterval.jacobiWeight f
        (1 / Real.sqrt ((m + k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hφ : ∀ x : unitInterval, |unitInterval.jacobiWeight x| ≤ 1 / 2 := fun x ↦ by
      rw [abs_of_nonneg (unitInterval.jacobiWeight_nonneg x)]
      exact unitInterval.jacobiWeight_le_half x
    exact (ContinuousMap.tendsto_ditzianTotikModulus_zero hφ f).comp h2
  have hupper : Tendsto (fun m : ℕ ↦
      2 * (k : ℝ) * Metric.modulusOfContinuity f (1 / ((m + k + 1 : ℕ) : ℝ)) +
        (5 / 2 : ℝ) * ContinuousMap.ditzianTotikModulus unitInterval.jacobiWeight f
          (1 / Real.sqrt ((m + k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using (hmod1.const_mul (2 * (k : ℝ))).add (hmod2.const_mul (5 / 2 : ℝ))
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun m ↦ norm_bernsteinKantorovichMap_sub_le (by omega) f) hupper

/-- Uniform convergence $\lim_{m \to \infty} \|L_{m + k + 1, k}(\rho) - \rho\| = 0$ for Section 6's
operator `derivVarianceOperator`. -/
theorem tendsto_norm_derivVarianceOperator_sub_zero {k : ℕ} (hk : 1 ≤ k)
    (ρ : C(unitInterval, ℝ)) :
    Tendsto (fun m : ℕ ↦
      ‖derivVarianceOperator (m + k + 1) k hk (by omega) ρ - ρ‖) atTop (𝓝 0) := by
  have h1 := tendsto_one_div_add_pos k
  have h2 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / Real.sqrt ((m + k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m + k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      h1.mono_right nhdsWithin_le_nhds
    have hsq := (Real.continuous_sqrt.tendsto 0).comp h0
    rw [Real.sqrt_zero] at hsq
    refine hsq.congr fun m ↦ ?_
    rw [Function.comp_apply, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hmod1 := (Metric.tendsto_modulusOfContinuity_of_compactSpace ρ).comp h1
  have hφ : ∀ x : unitInterval, |unitInterval.jacobiWeight x| ≤ 1 / 2 := fun x ↦ by
    rw [abs_of_nonneg (unitInterval.jacobiWeight_nonneg x)]
    exact unitInterval.jacobiWeight_le_half x
  have hmod2 := (ContinuousMap.tendsto_ditzianTotikModulus_zero hφ ρ).comp h2
  have hupper : Tendsto (fun m : ℕ ↦
      2 * (k : ℝ) * Metric.modulusOfContinuity ρ (1 / ((m + k + 1 : ℕ) : ℝ)) +
        (5 / 2 : ℝ) * ContinuousMap.ditzianTotikModulus unitInterval.jacobiWeight ρ
          (1 / Real.sqrt ((m + k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using (hmod1.const_mul (2 * (k : ℝ))).add (hmod2.const_mul (5 / 2 : ℝ))
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun m ↦ norm_derivVarianceOperator_sub_le hk (by omega) ρ) hupper

/-- Falling-factorial ratio limit $\lim_{m \to \infty} (m)_k / m^k = 1$ for every
$k \in \mathbb{N}$. -/
theorem tendsto_descFactorial_div_pow (k : ℕ) :
    Tendsto (fun m : ℕ ↦ (m.descFactorial k : ℝ) / (m : ℝ) ^ k) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfac : Tendsto (fun m : ℕ ↦ (((m : ℝ) - k) / (m : ℝ))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℕ ↦ (k : ℝ) * (1 / (m : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (k : ℝ))).mul
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (k : ℝ) * (1 / (m : ℝ))) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hprod := ih.mul hfac
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (k + 1)] with m hm
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ m), pow_succ]
    ring

/-- Uniform bias convergence $\lim_{m \to \infty} \|\frac{(m)_k}{m^k} B_{m, k}(g) - g\| = 0$ for
every $g \in C([0, 1], \mathbb{R})$. -/
theorem tendsto_norm_descFactorial_div_pow_smul_bernsteinKantorovichMap_sub_zero (k : ℕ)
    (g : C(unitInterval, ℝ)) :
    Tendsto (fun m : ℕ ↦
      ‖(((m + k + 1).descFactorial k : ℝ) / ((m + k + 1 : ℕ) : ℝ) ^ k) •
          unitInterval.bernsteinKantorovichMap (m + k + 1) k (by omega) g - g‖) atTop (𝓝 0) := by
  let ratio : ℕ → ℝ :=
    fun m ↦ ((m + k + 1).descFactorial k : ℝ) / ((m + k + 1 : ℕ) : ℝ) ^ k
  have h1 : Tendsto (fun m : ℕ ↦ |(1 : ℝ) - ratio m| * ‖g‖) atTop (𝓝 0) := by
    have hd : Tendsto ratio atTop (𝓝 1) := by
      refine ((tendsto_descFactorial_div_pow k).comp (tendsto_add_atTop_nat (k + 1))).congr
        fun m ↦ ?_
      simp [ratio, Nat.add_assoc]
    have hsub0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - ratio m) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hd
    have hsub : Tendsto (fun m : ℕ ↦ |(1 : ℝ) - ratio m|) atTop (𝓝 0) := by
      simpa using hsub0.abs
    simpa using hsub.mul_const ‖g‖
  have h2 := tendsto_norm_bernsteinKantorovichMap_sub_zero k g
  have hsum : Tendsto (fun m : ℕ ↦
      ‖unitInterval.bernsteinKantorovichMap (m + k + 1) k (by omega) g - g‖ +
        |(1 : ℝ) - ratio m| * ‖g‖) atTop (𝓝 0) := by
    simpa using h2.add h1
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum
  set c : ℝ := ratio m
  set B : C(unitInterval, ℝ) := unitInterval.bernsteinKantorovichMap (m + k + 1) k (by omega) g
  have hc_le : |c| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.descFactorial_le_pow (m + k + 1) k)
      (by positivity)
  have hsplit : c • B - g = c • (B - g) + (c - 1) • g := by
    ext x
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul]
    ring
  calc
    ‖c • B - g‖ ≤ ‖c • (B - g)‖ + ‖(c - 1) • g‖ := by rw [hsplit]; exact norm_add_le _ _
    _ = |c| * ‖B - g‖ + |c - 1| * ‖g‖ := by simp [norm_smul]
    _ ≤ 1 * ‖B - g‖ + |1 - c| * ‖g‖ := by
        rw [abs_sub_comm]
        exact add_le_add_left (mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)) _
    _ = ‖B - g‖ + |1 - c| * ‖g‖ := by ring

/-! ### Theorem 3.3: Exponential Localization on Locally Constant Functions -/

/-- **Theorem 3.3**: exponential localization for $L_{m, k}$ on functions
constant on an open subinterval $(a, b) \subseteq [0, 1]$, expressed via the Bernoulli relative
entropy $r(x, \theta)$ (`unitInterval.bernoulliKL`; note $a < b$ follows automatically from
$a \le \frac{m a}{m - k} < x < \frac{m b - k}{m - k} \le b$). -/
theorem abs_shiftedBinomialMap_sub_le_exp {m k : ℕ} (hm : k < m)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 (k : ℝ)) = 1)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) (c : ℝ)
    (f : C(unitInterval, ℝ)) (hf : ∀ t : unitInterval, (t : ℝ) ∈ Set.Ioo a b → f t = c)
    {x : unitInterval} (hxa : (m : ℝ) * a / (m - k : ℕ) < (x : ℝ))
    (hxb : (x : ℝ) < ((m : ℝ) * b - k) / (m - k : ℕ)) :
    |unitInterval.shiftedBinomialMap m k hm ν hν f x - f x| ≤
      ‖f - ContinuousMap.const unitInterval c‖ *
        (Real.exp (-((m - k : ℕ) : ℝ) * unitInterval.bernoulliKL x ((m : ℝ) * a / (m - k : ℕ))) +
          Real.exp (-((m - k : ℕ) : ℝ) *
            unitInterval.bernoulliKL x (((m : ℝ) * b - k) / (m - k : ℕ)))) :=
  unitInterval.abs_shiftedBinomialMap_sub_le_exp_bernoulliKL hm ν hν ha hb c f hf hxa hxb

/-- Theorem 3.3 specialized to the classical Bernstein polynomial $B_m$ ($k = 0$, $m \ge 1$):
for $x \in (a, b)$ and $f = c$ on $(a, b)$,
$|B_m(f; x) - f(x)| \le \|f - c\| (\exp(-m r(x, a)) + \exp(-m r(x, b)))$. -/
theorem abs_bernsteinPosLinearMap_sub_le_exp {m : ℕ} (hm : 0 < m)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) (c : ℝ)
    (f : C(unitInterval, ℝ)) (hf : ∀ t : unitInterval, (t : ℝ) ∈ Set.Ioo a b → f t = c)
    {x : unitInterval} (hxa : a < (x : ℝ)) (hxb : (x : ℝ) < b) :
    |bernsteinPosLinearMap m f x - f x| ≤
      ‖f - ContinuousMap.const unitInterval c‖ *
        (Real.exp (-(m : ℝ) * unitInterval.bernoulliKL x a) +
          Real.exp (-(m : ℝ) * unitInterval.bernoulliKL x b)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h0 : Measure.dirac (0 : ℝ) (Set.Icc 0 ((0 : ℕ) : ℝ)) = 1 := by simp
  rw [← shiftedBinomialMap_zero_order m hm (Measure.dirac 0) h0]
  have hxa' : (m : ℝ) * a / (m - 0 : ℕ) < (x : ℝ) := by
    simpa [mul_div_cancel_left₀ a hm_ne] using hxa
  have hxb' : (x : ℝ) < ((m : ℝ) * b - (0 : ℕ)) / (m - 0 : ℕ) := by
    simpa [mul_div_cancel_left₀ b hm_ne] using hxb
  have hbound := abs_shiftedBinomialMap_sub_le_exp (k := 0) hm (Measure.dirac 0) h0 ha hb c f
    hf hxa' hxb'
  simpa [mul_div_cancel_left₀ a hm_ne, mul_div_cancel_left₀ b hm_ne] using hbound

/-- Theorem 3.3 specialized to Section 6's operator $L_{m, k}$ (`derivVarianceOperator`). -/
theorem abs_derivVarianceOperator_sub_le_exp {m k : ℕ} (hk : 1 ≤ k) (hm : k < m)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) (c : ℝ)
    (ρ : C(unitInterval, ℝ)) (hρ : ∀ t : unitInterval, (t : ℝ) ∈ Set.Ioo a b → ρ t = c)
    {x : unitInterval} (hxa : (m : ℝ) * a / (m - k : ℕ) < (x : ℝ))
    (hxb : (x : ℝ) < ((m : ℝ) * b - k) / (m - k : ℕ)) :
    |derivVarianceOperator m k hk hm ρ x - ρ x| ≤
      ‖ρ - ContinuousMap.const unitInterval c‖ *
        (Real.exp (-((m - k : ℕ) : ℝ) * unitInterval.bernoulliKL x ((m : ℝ) * a / (m - k : ℕ))) +
          Real.exp (-((m - k : ℕ) : ℝ) *
            unitInterval.bernoulliKL x (((m : ℝ) * b - k) / (m - k : ℕ)))) := by
  let _ : IsProbabilityMeasure (squaredBinomUniformMeasure k) :=
    isProbabilityMeasure_squaredBinomUniformMeasure hk
  rw [derivVarianceOperator_def]
  exact abs_shiftedBinomialMap_sub_le_exp hm (squaredBinomUniformMeasure k)
    (squaredBinomUniformMeasure_Icc hk) ha hb c ρ hρ hxa hxb

end Papers.arxiv_2508_13931
