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

public import Papers.arxiv_2509_23069.FITChain

/-!
# Hitting Times, Return Times, and Stationary Concentration for FIT Markov Chains

Mean fruit-hitting times, mean fruit-return times, Kac's stationary-return identity, geometric
block tail bounds, stationary concentration, sharp erratum counterexamples and repairs, and
exact-time fruit-hitting probability estimates for fruit-inosculated-tree (FIT) Markov chains.

## Main declarations

* `fitMeanHitFruit`, `fitMeanReturnFruit`, `meanReturnTime_fitKernel_fruit_eq`,
  `fitStationary_fruit_eq_inv_fitMeanReturnFruit`, `fitMeanReturnFruit_eq_inv_fitStationary_fruit`,
  `fitReturnFruit_eq_one_add_fitHitFruit`, `fitMeanReturnFruit_eq_one_add_sum`.
* `distBound`, `pow_one_sub_le_pow_fitMatrix_fruit`,
  `IsFITParams.pow_one_sub_le_pow_fitMatrix_fruit`, `lintegral_fitHitFruit_lt_top`,
  `exists_fitMeanHitFruit_le`, `exists_sup'_fitMeanHitFruit_le`, `fitMeanHitFruit_le_linear`.
* `one_sub_two_mul_one_sub_fitStationary_le_fitLaw_fruit`,
  `fitLaw_hit_sub_two_mul_one_sub_fitStationary_le_fitLaw_fruit`,
  `not_forall_isFITParams_fitMeanReturnFruit_le`, `not_forall_isFITParams_fitStationary_fruit_ge`,
  `not_forall_isFITParams_fitLaw_fruit_ge`, `not_forall_isFITParams_fitLaw_fruit_ge_hit_sub`,
  `exists_eps_fitReturn_and_stationary_of_two_le_ell_one`, `fitMeanReturnFruit_le_linear`,
  `one_sub_linear_le_fitStationary_fruit`, `one_sub_linear_le_fitLaw_fruit`,
  `fitLaw_hit_sub_linear_le_fitLaw_fruit`.
* `one_sub_mul_le_fitLaw_branch_hitFruit`, `one_sub_ell_zero_mul_le_fitLaw_branch_hitFruit`,
  `fitLaw_branch_le_fitHitFruit_le`, `mul_one_sub_mul_le_fitLaw_trunk_hitFruit`,
  `fitLaw_trunk_hitFruit_le_add_linear`, `exists_const_eps_fitHitFruit_bounds`.

## Source correspondence

`main.tex`:
* Hitting/return definitions and Kac formula (`main.tex:506-512, 544`):
  `fitMeanHitFruit`, `fitMeanReturnFruit`, `meanReturnTime_fitKernel_fruit_eq`,
  `fitStationary_fruit_eq_inv_fitMeanReturnFruit`,
  `fitMeanReturnFruit_eq_inv_fitStationary_fruit`, `fitReturnFruit_eq_one_add_fitHitFruit`,
  `fitMeanReturnFruit_eq_one_add_sum`.
* `\label{lem: hitting time the fruit bounded in expectation}`:
  `distBound`, `pow_one_sub_le_pow_fitMatrix_fruit`,
  `IsFITParams.pow_one_sub_le_pow_fitMatrix_fruit`, `lintegral_fitHitFruit_lt_top`,
  `exists_fitMeanHitFruit_le`, `exists_sup'_fitMeanHitFruit_le`, `fitMeanHitFruit_le_linear`.
* `\label{prop: hitting time of z and concentration of the stationary measure}`:
  `one_sub_two_mul_one_sub_fitStationary_le_fitLaw_fruit`,
  `fitLaw_hit_sub_two_mul_one_sub_fitStationary_le_fitLaw_fruit`,
  `not_forall_isFITParams_fitMeanReturnFruit_le`,
  `not_forall_isFITParams_fitStationary_fruit_ge`,
  `not_forall_isFITParams_fitLaw_fruit_ge`,
  `not_forall_isFITParams_fitLaw_fruit_ge_hit_sub`,
  `exists_eps_fitReturn_and_stationary_of_two_le_ell_one`,
  `fitMeanReturnFruit_le_linear`, `one_sub_linear_le_fitStationary_fruit`,
  `one_sub_linear_le_fitLaw_fruit`, `fitLaw_hit_sub_linear_le_fitLaw_fruit`.
* `\label{lem: probability to reach the fruit at a given time}`:
  `one_sub_mul_le_fitLaw_branch_hitFruit`, `one_sub_ell_zero_mul_le_fitLaw_branch_hitFruit`,
  `fitLaw_branch_le_fitHitFruit_le`, `mul_one_sub_mul_le_fitLaw_trunk_hitFruit`,
  `fitLaw_trunk_hitFruit_le_add_linear`, `exists_const_eps_fitHitFruit_bounds`.

## Formalization notes

* `\label{prop: hitting time of z and concentration of the stationary measure}` (`main.tex:534`)
  writes $\mathbb{P}_z(T_z^+ \ge 3) = \varepsilon^2$, which omits the direct transition
  $z \to x_{\ell_0}$ of probability $\varepsilon \rho_1$ when $\ell_1 = 1$ followed by climbing
  branch $i \ge 2$ with probability $(1 - \varepsilon)\rho_i = \Theta(1)$. On
  $(2, (100, 1, 100), (1/2, 1/2)) \in \mathcal{P}$, all four literal constants fail
  (`not_forall_isFITParams_*`). Requiring $2 \le \ell_1$ restores the literal constants
  (`exists_eps_fitReturn_and_stationary_of_two_le_ell_one`), while unconditionally over
  `IsWeakFITParams` the sharp $(4\ell_0 + 2)\varepsilon$ and $(8\ell_0 + 4)\varepsilon$ bounds hold.
-/

@[expose] public section

namespace Papers.arxiv_2509_23069

open MeasureTheory Filter Finset ProbabilityTheory TauCeti.Probability
open scoped BigOperators Matrix NNReal ENNReal Topology

private lemma entry_le_one_of_isStochasticMatrix {S : Type*} [Fintype S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (x y : S) : P x y ≤ 1 := by
  rw [← hP.row_sum x]; exact single_le_sum (fun z _ ↦ hP.nonneg x z) (mem_univ y)

private lemma one_sub_mul_le_pow_one_sub {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (d : ℕ) :
    1 - (d : ℝ) * ε ≤ (1 - ε) ^ d := by
  have hb := one_add_mul_le_pow (by linarith [hε.1, hε.2] : (-2 : ℝ) ≤ -ε) d
  rwa [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at hb

private lemma toENNReal_one_add (t : WithTop ℕ) :
    ENat.toENNReal ((1 : WithTop ℕ) + t) = 1 + ENat.toENNReal t := by
  induction t using WithTop.recTopCoe with
  | top => rw [WithTop.add_top]; rfl
  | coe m =>
    change ENat.toENNReal ((1 + m : ℕ) : ℕ∞) = 1 + ENat.toENNReal (m : ℕ∞)
    rw [ENat.toENNReal_coe, ENat.toENNReal_coe, Nat.cast_add, Nat.cast_one]

private lemma hittingAfter_fruit_eq_coe_iff {k : ℕ} {ℓ : Fin (k + 1) → ℕ}
    (ω : ℕ → FITState k ℓ) (n s : ℕ) :
    hittingAfter (fun m ω ↦ ω m) {.fruit} n ω = (s : WithTop ℕ) ↔
      n ≤ s ∧ (∀ r, n ≤ r → r < s → ω r ≠ .fruit) ∧ ω s = .fruit := by
  constructor
  · intro hs
    have hle := le_hittingAfter (u := fun m (ω : ℕ → FITState k ℓ) ↦ ω m) (s := {.fruit}) (n := n) ω
    rw [hs] at hle
    refine ⟨WithTop.coe_le_coe.mp hle, fun r hnr hrs ↦ ?_, ?_⟩
    · have hlt : (r : WithTop ℕ) < hittingAfter (fun m ω ↦ ω m) {.fruit} n ω := by
        rw [hs]; exact WithTop.coe_lt_coe.mpr hrs
      simpa using notMem_of_lt_hittingAfter hlt hnr
    · have hne : hittingAfter (fun m ω ↦ ω m) {.fruit} n ω ≠ ⊤ := by simp [hs]
      have huntop : (hittingAfter (fun m ω ↦ ω m) {.fruit} n ω).untopA = s := by rw [hs]; rfl
      simpa [huntop] using hittingAfter_mem_set_of_ne_top hne
  · rintro ⟨hns, havoid, hhit⟩
    refine le_antisymm (hittingAfter_le_of_mem hns (Set.mem_singleton_iff.mpr hhit)) ?_
    by_contra hlt; replace hlt := not_le.mp hlt
    have hne : hittingAfter (fun m ω ↦ ω m) {.fruit} n ω ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
    have hle := le_hittingAfter (u := fun m (ω : ℕ → FITState k ℓ) ↦ ω m) (s := {.fruit}) (n := n) ω
    rw [← hr] at hle
    have huntop : (hittingAfter (fun m ω ↦ ω m) {.fruit} n ω).untopA = r := by rw [← hr]; rfl
    exact havoid r (WithTop.coe_le_coe.mp hle) (WithTop.coe_lt_coe.mp (hr ▸ hlt))
      (Set.mem_singleton_iff.mp (huntop ▸ hittingAfter_mem_set_of_ne_top hne))

/-! ### 1. Mean hitting and return times and Kac's formula bridge -/

section MeanHittingAndReturn

/-- Expected fruit entrance time $\mathbb{E}_x[T_z]$ of the FIT Markov chain started at $x$. -/
noncomputable def fitMeanHitFruit (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ)
    (x : FITState k ℓ) : ℝ :=
  (∫⁻ ω, ENat.toENNReal (fitHitFruit ω) ∂fitLaw k ℓ ρ ε x).toReal

lemma fitMeanHitFruit_def (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ)
    (x : FITState k ℓ) :
    fitMeanHitFruit k ℓ ρ ε x =
      (∫⁻ ω, ENat.toENNReal (fitHitFruit ω) ∂fitLaw k ℓ ρ ε x).toReal := rfl

lemma fitMeanHitFruit_nonneg (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ)
    (x : FITState k ℓ) : 0 ≤ fitMeanHitFruit k ℓ ρ ε x := ENNReal.toReal_nonneg

/-- Expected fruit return time $\mathbb{E}_z[T_z^+]$ of the FIT Markov chain started at `.fruit`. -/
noncomputable def fitMeanReturnFruit (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ) :
    ℝ := ((fitKernel k ℓ ρ ε).meanReturnTime .fruit).toReal

lemma fitMeanReturnFruit_def (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ) :
    fitMeanReturnFruit k ℓ ρ ε = ((fitKernel k ℓ ρ ε).meanReturnTime .fruit).toReal := rfl

/-- Bridge identifying `(fitKernel k ℓ ρ ε).meanReturnTime .fruit` with the extended Lebesgue
integral of `fitReturnFruit` under `fitLaw k ℓ ρ ε .fruit`. -/
theorem meanReturnTime_fitKernel_fruit_eq (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ)
    (ε : ℝ) :
    (fitKernel k ℓ ρ ε).meanReturnTime .fruit =
      ∫⁻ ω, ENat.toENNReal (fitReturnFruit ω) ∂fitLaw k ℓ ρ ε .fruit := by
  rw [Kernel.meanReturnTime_def, fitReturnFruit_def, fitLaw_def]

/-- Started at `.fruit`, the fruit entrance time vanishes almost surely, so its mean is zero. -/
@[simp, grind =]
theorem fitMeanHitFruit_fruit (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (ε : ℝ) :
    fitMeanHitFruit k ℓ ρ ε .fruit = 0 := by
  rw [fitMeanHitFruit_def, fitLaw_def, fitHitFruit_def]
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac (FITState.fruit (k := k) (ℓ := ℓ)))
      (fitKernel k ℓ ρ ε),
      ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) {.fruit} 0 ω) = 0 := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (fitKernel k ℓ ρ ε) .fruit] with ω hω
    have h0 : hittingAfter (fun n ω ↦ ω n) {.fruit} 0 ω = 0 :=
      le_bot_iff.mp (hittingAfter_le_of_mem le_rfl (Set.mem_singleton_iff.mpr hω))
    rw [h0]; exact ENat.toENNReal_zero
  rw [lintegral_congr_ae hae, lintegral_zero, ENNReal.toReal_zero]

variable {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}

/-- Kac's return-time identity: the mean return time to `.fruit` equals the reciprocal of the
stationary fruit probability. -/
theorem fitMeanReturnFruit_eq_inv_fitStationary_fruit (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    fitMeanReturnFruit k ℓ ρ ε = (fitStationary k ℓ ρ ε .fruit)⁻¹ := by
  have := isIrreducible_fitKernel hP hε
  rw [fitMeanReturnFruit_def,
    (invariant_fitStationary hP hε).meanReturnTime_eq_inv_apply_singleton .fruit,
    PMF.toMeasure_apply_singleton _ FITState.fruit
      (measurableSet_singleton (FITState.fruit : FITState k ℓ)),
    IsProbDist.toPMF_apply, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (fitStationary_pos hP hε .fruit).le]

/-- Dual Kac's formula: the stationary probability of `.fruit` equals the reciprocal of the mean
return time to `.fruit`. -/
theorem fitStationary_fruit_eq_inv_fitMeanReturnFruit (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    fitStationary k ℓ ρ ε .fruit = (fitMeanReturnFruit k ℓ ρ ε)⁻¹ := by
  rw [fitMeanReturnFruit_eq_inv_fitStationary_fruit hP hε, inv_inv]

/-- Under `IsWeakFITParams` and $\varepsilon \in (0, 1/2)$, `fitMeanReturnFruit` is at least $1$. -/
theorem one_le_fitMeanReturnFruit (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 1 ≤ fitMeanReturnFruit k ℓ ρ ε := by
  rw [fitMeanReturnFruit_eq_inv_fitStationary_fruit hP hε]
  exact (one_le_inv₀ (fitStationary_pos hP hε .fruit)).mpr
    ((isProbDist_fitStationary k ℓ ρ ε).le_one .fruit)

/-- Characterization of exact finite values of `fitHitFruit`. -/
theorem fitHitFruit_eq_coe_iff (ω : ℕ → FITState k ℓ) (s : ℕ) :
    fitHitFruit ω = (s : WithTop ℕ) ↔ (∀ r < s, ω r ≠ .fruit) ∧ ω s = .fruit := by
  rw [fitHitFruit_def, hittingAfter_fruit_eq_coe_iff]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨fun r hr ↦ h1 r (Nat.zero_le r) hr, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨Nat.zero_le s, fun r _ hr ↦ h1 r hr, h2⟩⟩

/-- Pathwise shift identity: the first positive return time to `.fruit` is $1$ plus the fruit
entrance time of the shifted trajectory `n ↦ ω (n + 1)`. -/
theorem fitReturnFruit_eq_one_add_fitHitFruit (ω : ℕ → FITState k ℓ) :
    fitReturnFruit ω = 1 + fitHitFruit (fun n ↦ ω (n + 1)) := by
  induction h : fitHitFruit (fun n ↦ ω (n + 1)) using WithTop.recTopCoe with
  | top =>
    rw [WithTop.add_top, fitReturnFruit_def, hittingAfter_eq_top_iff]
    rw [fitHitFruit_def, hittingAfter_eq_top_iff] at h
    exact fun j hj ↦ by simpa [Nat.sub_add_cancel hj] using h (j - 1) (Nat.zero_le _)
  | coe m =>
    obtain ⟨havoid, hhit⟩ := (fitHitFruit_eq_coe_iff (fun n ↦ ω (n + 1)) m).mp h
    change fitReturnFruit ω = ((1 + m : ℕ) : WithTop ℕ)
    rw [Nat.add_comm, fitReturnFruit_def, hittingAfter_fruit_eq_coe_iff]
    refine ⟨Nat.le_add_left 1 m, fun r h1r hrm ↦ ?_, hhit⟩
    simpa [Nat.sub_add_cancel h1r] using havoid (r - 1) (by omega)

private lemma fitHitFruit_eq_fitReturnFruit_of_ne {ω : ℕ → FITState k ℓ} (h0 : ω 0 ≠ .fruit) :
    fitHitFruit ω = fitReturnFruit ω := by
  induction hr : fitReturnFruit ω using WithTop.recTopCoe with
  | top =>
    rw [fitHitFruit_def, hittingAfter_eq_top_iff]
    rw [fitReturnFruit_def, hittingAfter_eq_top_iff] at hr
    intro j _; rcases eq_or_ne j 0 with rfl | hj
    · simpa using h0
    · exact hr j (Nat.one_le_iff_ne_zero.mpr hj)
  | coe m =>
    rw [fitReturnFruit_def] at hr
    obtain ⟨_, h1, h2⟩ := (hittingAfter_fruit_eq_coe_iff ω 1 m).mp hr
    refine (fitHitFruit_eq_coe_iff ω m).mpr ⟨fun r hrm ↦ ?_, h2⟩
    rcases eq_or_ne r 0 with rfl | hr0
    · exact h0
    · exact h1 r (Nat.one_le_iff_ne_zero.mpr hr0) hrm

private lemma measurable_fitHitFruit : Measurable (fitHitFruit (k := k) (ℓ := ℓ)) := by
  rw [fitHitFruit_def]
  exact (Filtration.adapted_piLE.isStoppingTime_hittingAfter
    (f := Filtration.piLE (X := fun _ : ℕ ↦ FITState k ℓ))
    (measurableSet_singleton (FITState.fruit : FITState k ℓ))).measurable'

private lemma lintegral_shift_one_fitLaw (x : FITState k ℓ)
    {g : (ℕ → FITState k ℓ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (fun n ↦ ω (n + 1)) ∂fitLaw k ℓ ρ ε x =
      ∑ y : FITState k ℓ, fitKernel k ℓ ρ ε x {y} * ∫⁻ ω, g ω ∂fitLaw k ℓ ρ ε y := by
  change ∫⁻ ω, g ((shift (FITState k ℓ))^[1] ω) ∂fitLaw k ℓ ρ ε x = _
  rw [fitLaw_def, ← MeasureTheory.lintegral_map hg (measurable_shift_iterate 1),
    Measure.markovChainLaw_map_shift_iterate, pow_one,
    Measure.dirac_bind (fitKernel k ℓ ρ ε).measurable, Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable, lintegral_fintype]
  exact sum_congr rfl fun y _ ↦ by rw [Kernel.markovChainKernel_apply, ← fitLaw_def, mul_comm]

private lemma toReal_one_add_lintegral_shift_fitHitFruit (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (x : FITState k ℓ)
    (hfin : (1 + ∫⁻ ω, ENat.toENNReal (fitHitFruit (fun n ↦ ω (n + 1))) ∂fitLaw k ℓ ρ ε x) < ⊤) :
    (1 + ∫⁻ ω, ENat.toENNReal (fitHitFruit (fun n ↦ ω (n + 1))) ∂fitLaw k ℓ ρ ε x).toReal =
      1 + ∑ y : FITState k ℓ, fitMatrix k ℓ ρ ε x y * fitMeanHitFruit k ℓ ρ ε y := by
  have hg : Measurable fun ω : ℕ → FITState k ℓ ↦ ENat.toENNReal (fitHitFruit ω) :=
    (measurable_of_countable _).comp measurable_fitHitFruit
  rw [lintegral_shift_one_fitLaw x hg] at hfin ⊢
  have hsum_lt : (∑ y : FITState k ℓ, fitKernel k ℓ ρ ε x {y} *
      ∫⁻ ω, ENat.toENNReal (fitHitFruit ω) ∂fitLaw k ℓ ρ ε y) < ⊤ :=
    lt_of_le_of_lt le_add_self hfin
  rw [ENNReal.toReal_add ENNReal.one_ne_top hsum_lt.ne, ENNReal.toReal_one,
    ENNReal.toReal_sum fun y _ ↦ (ENNReal.sum_lt_top.mp hsum_lt y (mem_univ y)).ne]
  congr 1; refine sum_congr rfl fun y _ ↦ ?_
  rw [ENNReal.toReal_mul, fitKernel_apply_singleton hP hε x y,
    ENNReal.toReal_ofReal ((isStochasticMatrix_fitMatrix hP hε).nonneg x y), fitMeanHitFruit_def]

end MeanHittingAndReturn

/-! ### 2. Distance potential and geometric hitting-time bounds -/

section PotentialAndBlockDomination

variable {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}

/-- Upper-bound distance potential to `.fruit` on `FITState k ℓ`, sending `.fruit ↦ 0`,
`.branch i r ↦ ℓ i.succ - 1 - r`, and `.trunk j ↦ 2 * ℓ 0 + 1 - j`. -/
def distBound : FITState k ℓ → ℕ
  | .trunk j => 2 * ℓ 0 + 1 - (j : ℕ)
  | .branch i r => ℓ i.succ - 1 - (r : ℕ)
  | .fruit => 0

lemma distBound_def (x : FITState k ℓ) :
    distBound x = match x with
      | .trunk j => 2 * ℓ 0 + 1 - (j : ℕ)
      | .branch i r => ℓ i.succ - 1 - (r : ℕ)
      | .fruit => 0 := rfl

@[simp, grind =] lemma distBound_trunk (j : Fin (ℓ 0 + 1)) :
    distBound (ℓ := ℓ) (.trunk j) = 2 * ℓ 0 + 1 - (j : ℕ) := rfl

@[simp, grind =] lemma distBound_branch (i : Fin k) (r : Fin (ℓ i.succ - 1)) :
    distBound (ℓ := ℓ) (.branch i r) = ℓ i.succ - 1 - (r : ℕ) := rfl

@[simp, grind =] lemma distBound_fruit : distBound (k := k) (ℓ := ℓ) .fruit = 0 := rfl

lemma distBound_le (hP : IsWeakFITParams k ℓ ρ) (x : FITState k ℓ) :
    distBound x ≤ 2 * ℓ 0 + 1 := by
  cases x with
  | trunk _ => simp
  | branch i _ => have := hP.ell_succ_le i; simp; omega
  | fruit => simp

private def paramPotential (c : ℕ) : FITState k ℓ → ℕ
  | .trunk j => ℓ 0 + c - (j : ℕ)
  | .branch i r => ℓ i.succ - 1 - (r : ℕ)
  | .fruit => 0

private lemma paramPotential_eq_zero_iff {c : ℕ} (hc : 1 ≤ c) (x : FITState k ℓ) :
    paramPotential c x = 0 ↔ x = .fruit := by
  cases x with
  | trunk j => simp only [paramPotential, reduceCtorEq, iff_false]; have := j.2; omega
  | branch _ r => simp only [paramPotential, reduceCtorEq, iff_false]; have := r.2; omega
  | fruit => simp [paramPotential]

private lemma one_sub_le_sum_fitMatrix_paramPotential (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) {c : ℕ} (hc : 1 ≤ c) (hcell : ∀ i : Fin k, ℓ i.succ ≤ c)
    (d : ℕ) (x : FITState k ℓ) (hx : paramPotential c x ≤ d) :
    1 - ε ≤ ∑ y ∈ univ.filter (fun y ↦ paramPotential c y ≤ d - 1), fitMatrix k ℓ ρ ε x y := by
  have hnn := fitMatrix_nonneg (k := k) (ℓ := ℓ) hP.rho_nonneg hε.1 hε.2
  cases x with
  | fruit =>
      exact le_trans (by simp) (single_le_sum (fun y _ ↦ hnn .fruit y)
        (mem_filter.mpr ⟨mem_univ .fruit, by simp [paramPotential]⟩))
  | branch i r =>
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt r.2) with hrlt | hreq
      · let y : FITState k ℓ := .branch i ⟨(r : ℕ) + 1, hrlt⟩
        have hy : paramPotential c y ≤ d - 1 := by simp only [paramPotential, y] at hx ⊢; omega
        exact le_trans (by simp [y])
          (single_le_sum (fun z _ ↦ hnn _ z) (mem_filter.mpr ⟨mem_univ y, hy⟩))
      · refine le_trans ?_ (single_le_sum (fun z _ ↦ hnn _ z)
          (mem_filter.mpr ⟨mem_univ .fruit, by simp [paramPotential]⟩))
        rw [fitMatrix_branch_fruit, ite_eq_left hreq]
  | trunk j =>
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hjlt | hjeq
      · let y : FITState k ℓ := .trunk ⟨(j : ℕ) + 1, by omega⟩
        have hy : paramPotential c y ≤ d - 1 := by simp only [paramPotential, y] at hx ⊢; omega
        refine le_trans ?_ (single_le_sum (fun z _ ↦ hnn _ z) (mem_filter.mpr ⟨mem_univ y, hy⟩))
        rw [fitMatrix_trunk_trunk, ite_eq_right (by simp), ite_eq_left rfl]
      · have hcd : c ≤ d := by simp only [paramPotential, hjeq] at hx; omega
        rw [sum_filter, sum_fitState]
        have htr_nn : 0 ≤ ∑ j₂ : Fin (ℓ 0 + 1),
            if paramPotential c (.trunk j₂) ≤ d - 1 then
              fitMatrix k ℓ ρ ε (.trunk j) (.trunk j₂) else 0 :=
          sum_nonneg fun j₂ _ ↦ by split_ifs <;> [exact hnn _ _; linarith]
        have hbr_fr : (∑ i : Fin k, ∑ r : Fin (ℓ i.succ - 1),
            if paramPotential c (.branch i r) ≤ d - 1 then
              fitMatrix k ℓ ρ ε (.trunk j) (.branch i r) else 0) +
            (if paramPotential (k := k) (ℓ := ℓ) c .fruit ≤ d - 1 then
              fitMatrix k ℓ ρ ε (.trunk j) .fruit else 0) = 1 - ε := by
          rw [ite_eq_left (by simp [paramPotential]), fitMatrix_trunk_fruit, ite_eq_left hjeq,
            ← sum_add_distrib]
          have hterm (i : Fin k) : (∑ r : Fin (ℓ i.succ - 1),
              if paramPotential c (.branch i r) ≤ d - 1 then
                fitMatrix k ℓ ρ ε (.trunk j) (.branch i r) else 0) +
              (if ℓ i.succ = 1 then (1 - ε) * ρ i else 0) = (1 - ε) * ρ i := by
            rcases eq_or_lt_of_le (hP.one_le_ell i.succ) with hi1 | hi2
            · have hemp : IsEmpty (Fin (ℓ i.succ - 1)) := by rw [← hi1]; exact Fin.isEmpty
              rw [Fintype.sum_empty, zero_add, ite_eq_left hi1.symm]
            · have hpos : 0 < ℓ i.succ - 1 := by omega
              rw [ite_eq_right (by omega), add_zero, sum_eq_single ⟨0, hpos⟩]
              · have hci : ℓ i.succ ≤ c := hcell i
                have hle : paramPotential c (.branch i ⟨0, hpos⟩) ≤ d - 1 := by
                  simp only [paramPotential]; omega
                rw [ite_eq_left hle, fitMatrix_trunk_branch, ite_eq_left ⟨hjeq, rfl⟩]
              · intro r _ hr
                have hr0 : (r : ℕ) ≠ 0 := fun h ↦ hr (Fin.ext h)
                split_ifs <;> simp [hr0]
              · exact fun h ↦ absurd (mem_univ _) h
          simp_rw [hterm]; rw [← mul_sum, hP.sum_rho, mul_one]
        linarith

private lemma pow_one_sub_le_sum_pow_fitMatrix_paramPotential (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) {c : ℕ} (hc : 1 ≤ c) (hcell : ∀ i : Fin k, ℓ i.succ ≤ c) :
    ∀ (m d : ℕ) (x : FITState k ℓ), paramPotential c x ≤ d →
      (1 - ε) ^ m ≤
        ∑ y ∈ univ.filter (fun y ↦ paramPotential c y ≤ d - m), (fitMatrix k ℓ ρ ε ^ m) x y
  | 0, d, x, hx => by
      rw [pow_zero, pow_zero, Nat.sub_zero]
      refine le_trans (by rw [Matrix.one_apply_eq])
        (single_le_sum (fun y _ ↦ ?_) (mem_filter.mpr ⟨mem_univ x, hx⟩))
      by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]
  | m + 1, d, x, hx => by
      have hnn := fitMatrix_nonneg (k := k) (ℓ := ℓ) hP.rho_nonneg hε.1 hε.2
      have ih := pow_one_sub_le_sum_pow_fitMatrix_paramPotential hP hε hc hcell m d x hx
      rw [pow_succ, Nat.sub_add_eq d m 1]; simp_rw [pow_succ, Matrix.mul_apply]; rw [sum_comm]
      calc (1 - ε) ^ m * (1 - ε)
          ≤ (∑ z ∈ univ.filter (fun z ↦ paramPotential c z ≤ d - m),
              (fitMatrix k ℓ ρ ε ^ m) x z) * (1 - ε) :=
            mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hε.2)
        _ = ∑ z ∈ univ.filter (fun z ↦ paramPotential c z ≤ d - m),
              (fitMatrix k ℓ ρ ε ^ m) x z * (1 - ε) := sum_mul ..
        _ ≤ ∑ z ∈ univ.filter (fun z ↦ paramPotential c z ≤ d - m),
              (fitMatrix k ℓ ρ ε ^ m) x z *
                ∑ y ∈ univ.filter (fun y ↦ paramPotential c y ≤ (d - m) - 1),
                  fitMatrix k ℓ ρ ε z y :=
            sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left
              (one_sub_le_sum_fitMatrix_paramPotential hP hε hc hcell (d - m) z
                (mem_filter.mp hz).2) (Matrix.pow_apply_nonneg hnn m x z)
        _ ≤ ∑ z : FITState k ℓ, (fitMatrix k ℓ ρ ε ^ m) x z *
              ∑ y ∈ univ.filter (fun y ↦ paramPotential c y ≤ (d - m) - 1),
                fitMatrix k ℓ ρ ε z y :=
            sum_le_univ_sum_of_nonneg fun z ↦ mul_nonneg (Matrix.pow_apply_nonneg hnn m x z)
              (sum_nonneg fun y _ ↦ hnn z y)
        _ = ∑ z : FITState k ℓ, ∑ y ∈ univ.filter (fun y ↦ paramPotential c y ≤ (d - m) - 1),
              (fitMatrix k ℓ ρ ε ^ m) x z * fitMatrix k ℓ ρ ε z y :=
            sum_congr rfl fun _ _ ↦ mul_sum ..

/-- Under `IsWeakFITParams` and $\varepsilon \in (0, 1/2)$, from every state $x$ the
$(2\ell_0 + 1)$-step transition probability to `.fruit` is at least
$(1 - \varepsilon)^{2\ell_0 + 1}$. -/
theorem pow_one_sub_le_pow_fitMatrix_fruit (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (x : FITState k ℓ) :
    (1 - ε) ^ (2 * ℓ 0 + 1) ≤ (fitMatrix k ℓ ρ ε ^ (2 * ℓ 0 + 1)) x .fruit := by
  have hpot : paramPotential (ℓ 0 + 1) x ≤ 2 * ℓ 0 + 1 := by
    cases x with
    | trunk _ => simp [paramPotential]; omega
    | branch i _ => have := hP.ell_succ_le i; simp [paramPotential]; omega
    | fruit => simp [paramPotential]
  have h := pow_one_sub_le_sum_pow_fitMatrix_paramPotential hP ⟨hε.1.le, by linarith [hε.2]⟩
    (Nat.le_add_left 1 (ℓ 0)) hP.ell_succ_le (2 * ℓ 0 + 1) (2 * ℓ 0 + 1) x hpot
  have hflt : univ.filter (fun y : FITState k ℓ ↦ paramPotential (ℓ 0 + 1) y ≤ 0) = {.fruit} := by
    ext y; simp [paramPotential_eq_zero_iff (Nat.le_add_left 1 (ℓ 0))]
  rw [Nat.sub_self, hflt, sum_singleton] at h; exact h

/-- Under `IsFITParams` and $\varepsilon \in (0, 1/2)$, from every state $x$ the $(2\ell_0)$-step
transition probability to `.fruit` is at least $(1 - \varepsilon)^{2\ell_0}$. -/
theorem IsFITParams.pow_one_sub_le_pow_fitMatrix_fruit (hP : IsFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (x : FITState k ℓ) :
    (1 - ε) ^ (2 * ℓ 0) ≤ (fitMatrix k ℓ ρ ε ^ (2 * ℓ 0)) x .fruit := by
  have hW := hP.isWeakFITParams
  have hpot : paramPotential (ℓ 0) x ≤ 2 * ℓ 0 := by
    cases x with
    | trunk _ => simp [paramPotential]; omega
    | branch i _ => have := hP.2.2.1 i; simp [paramPotential]; omega
    | fruit => simp [paramPotential]
  have h := pow_one_sub_le_sum_pow_fitMatrix_paramPotential hW ⟨hε.1.le, by linarith [hε.2]⟩
    (hW.one_le_ell 0) hP.2.2.1 (2 * ℓ 0) (2 * ℓ 0) x hpot
  have hflt : univ.filter (fun y : FITState k ℓ ↦ paramPotential (ℓ 0) y ≤ 0) = {.fruit} := by
    ext y; simp [paramPotential_eq_zero_iff (hW.one_le_ell 0)]
  rw [Nat.sub_self, hflt, sum_singleton] at h; exact h

private lemma measurableSet_gt_fitHitFruit_piLE (n : ℕ) :
    MeasurableSet[Filtration.piLE n] {ω : ℕ → FITState k ℓ | (n : WithTop ℕ) < fitHitFruit ω} := by
  rw [fitHitFruit_def]
  exact (Filtration.adapted_piLE.isStoppingTime_hittingAfter
    (measurableSet_singleton FITState.fruit)).measurableSet_gt n

private lemma measurableSet_gt_fitHitFruit (n : ℕ) :
    MeasurableSet {ω : ℕ → FITState k ℓ | (n : WithTop ℕ) < fitHitFruit ω} :=
  Filtration.le _ n _ (measurableSet_gt_fitHitFruit_piLE n)

private lemma fitLaw_gt_mul_le_pow (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {m : ℕ} {δ : ℝ} (hδ : ∀ y : FITState k ℓ, δ ≤ (fitMatrix k ℓ ρ ε ^ m) y .fruit) :
    ∀ (r : ℕ) (x : FITState k ℓ),
      fitLaw k ℓ ρ ε x {ω | ((r * m : ℕ) : WithTop ℕ) < fitHitFruit ω} ≤
        ENNReal.ofReal ((1 - δ) ^ r)
  | 0, _ => by simpa using prob_le_one
  | r + 1, x => by
      have hδ1 : δ ≤ 1 := (hδ .fruit).trans (entry_le_one_of_isStochasticMatrix
        ((isStochasticMatrix_fitMatrix hP hε).pow m) .fruit .fruit)
      set B : Set (ℕ → FITState k ℓ) := {ω | ((r * m : ℕ) : WithTop ℕ) < fitHitFruit ω}
      have hB_pi : MeasurableSet[Filtration.piLE (r * m)] B :=
        measurableSet_gt_fitHitFruit_piLE (r * m)
      rw [Filtration.piLE_eq_comap_prefix] at hB_pi
      obtain ⟨A, hA, hBA⟩ := hB_pi
      set H : Set (ℕ → FITState k ℓ) := (fun ω (i : Fin (r * m + 1)) ↦ ω i.1) ⁻¹' A
      set C : Set (FITState k ℓ) := ({FITState.fruit} : Set (FITState k ℓ))ᶜ
      have hC : MeasurableSet C := (measurableSet_singleton FITState.fruit).compl
      have hsub : {ω : ℕ → FITState k ℓ | (((r + 1) * m : ℕ) : WithTop ℕ) < fitHitFruit ω} ⊆
          (shift (FITState k ℓ))^[r * m] ⁻¹' ((fun z : ℕ → FITState k ℓ ↦ z m) ⁻¹' C) ∩ H := by
        intro ω hω; rw [Set.mem_ofPred_eq] at hω; rw [Set.mem_inter_iff, hBA]
        have hrm_le : r * m ≤ (r + 1) * m := by rw [Nat.succ_mul]; exact Nat.le_add_right _ _
        have hmrm_eq : m + r * m = (r + 1) * m := by rw [Nat.succ_mul, Nat.add_comm]
        refine ⟨?_, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hrm_le) hω⟩
        simp only [Set.mem_preimage, shift_iterate_apply, C, Set.mem_compl_iff,
          Set.mem_singleton_iff]
        have hlt : ((m + r * m : ℕ) : WithTop ℕ) <
            hittingAfter (fun n ω ↦ ω n) {.fruit} 0 ω := by
          rw [← fitHitFruit_def, hmrm_eq]; exact hω
        exact notMem_of_lt_hittingAfter hlt (Nat.zero_le _)
      refine (measure_mono hsub).trans ?_
      rw [fitLaw_def, ← Measure.restrict_apply
        ((hC.preimage (measurable_pi_apply m)).preimage (measurable_shift_iterate (r * m))),
        ← Measure.map_apply (measurable_shift_iterate (r * m))
          (hC.preimage (measurable_pi_apply m)),
        Measure.markovChainLaw_restrict_map_shift_iterate _ _ (r * m) hA,
        ← Measure.map_apply (measurable_pi_apply m) hC, Measure.markovChainLaw_map_eval,
        Measure.bind_apply hC ((fitKernel k ℓ ρ ε) ^ m).aemeasurable]
      set ν := ((markovChainLaw (Measure.dirac x) (fitKernel k ℓ ρ ε)).restrict H).map
        (fun ω ↦ ω (r * m))
      have hkern_le (y : FITState k ℓ) :
          ((fitKernel k ℓ ρ ε) ^ m) y C ≤ ENNReal.ofReal (1 - δ) := by
        rw [prob_compl_eq_one_sub (measurableSet_singleton FITState.fruit),
          fitKernel_pow_apply_singleton hP hε m y .fruit, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ (((isStochasticMatrix_fitMatrix hP hε).pow m).nonneg y .fruit)]
        exact ENNReal.ofReal_le_ofReal (by linarith [hδ y])
      calc ∫⁻ y, ((fitKernel k ℓ ρ ε) ^ m) y C ∂ν
          ≤ ∫⁻ _, ENNReal.ofReal (1 - δ) ∂ν := lintegral_mono hkern_le
        _ = ENNReal.ofReal (1 - δ) * fitLaw k ℓ ρ ε x B := by
            rw [lintegral_const, Measure.map_apply (measurable_pi_apply (r * m)) MeasurableSet.univ,
              Set.preimage_univ, Measure.restrict_apply_univ, hBA, ← fitLaw_def]
        _ ≤ ENNReal.ofReal (1 - δ) * ENNReal.ofReal ((1 - δ) ^ r) :=
            mul_le_mul_right (fitLaw_gt_mul_le_pow hP hε hδ r x) _
        _ = ENNReal.ofReal ((1 - δ) ^ (r + 1)) := by
            rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hδ1), pow_succ']

private lemma sum_range_mul_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∀ R : ℕ, ∑ n ∈ range (R * m), f n = ∑ r ∈ range R, ∑ j ∈ range m, f (r * m + j)
  | 0 => by simp
  | R + 1 => by rw [Nat.add_mul, one_mul, sum_range_add, sum_range_mul_eq f m R, sum_range_succ]

private lemma lintegral_fitHitFruit_le_div_of_pow_ge (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ y : FITState k ℓ, δ ≤ (fitMatrix k ℓ ρ ε ^ m) y .fruit) (x : FITState k ℓ) :
    (∫⁻ ω, ENat.toENNReal (fitHitFruit ω) ∂fitLaw k ℓ ρ ε x) ≤ ENNReal.ofReal ((m : ℝ) / δ) := by
  have hδ1 : δ ≤ 1 := (hδ .fruit).trans (entry_le_one_of_isStochasticMatrix
    ((isStochasticMatrix_fitMatrix hP hε).pow m) .fruit .fruit)
  have h1δ_nn : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have henc (t : WithTop ℕ) :
      ENat.toENNReal t = ({n : ℕ | (n : WithTop ℕ) < t}.encard : ℝ≥0∞) := by
    induction t using WithTop.recTopCoe with
    | top =>
      rw [(Set.eq_univ_of_forall WithTop.coe_lt_top : {n : ℕ | (n : WithTop ℕ) < ⊤} = Set.univ),
        Set.encard_univ, ENat.card_eq_top_of_infinite]; rfl
    | coe s =>
      have hcard : ({n : ℕ | (n : WithTop ℕ) < (s : WithTop ℕ)}.encard : ℝ≥0∞) = (s : ℝ≥0∞) := by
        rw [(Set.ext fun _ ↦ WithTop.coe_lt_coe : {n : ℕ | (n : WithTop ℕ) < s} = {n | n < s}),
          Set.Nat.encard_range]
        exact ENat.toENNReal_coe s
      exact (ENat.toENNReal_coe s).trans hcard.symm
  simp_rw [henc]
  rw [lintegral_encard_setOf_eq_tsum _ measurableSet_gt_fitHitFruit]
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  calc ∑ n ∈ range N, fitLaw k ℓ ρ ε x {ω | (n : WithTop ℕ) < fitHitFruit ω}
      ≤ ∑ n ∈ range (N * m), fitLaw k ℓ ρ ε x {ω | (n : WithTop ℕ) < fitHitFruit ω} :=
        sum_le_sum_of_subset (range_mono (Nat.le_mul_of_pos_right N hm))
    _ = ∑ r ∈ range N, ∑ j ∈ range m,
          fitLaw k ℓ ρ ε x {ω | ((r * m + j : ℕ) : WithTop ℕ) < fitHitFruit ω} :=
        sum_range_mul_eq _ m N
    _ ≤ ∑ r ∈ range N, ∑ _j ∈ range m, ENNReal.ofReal ((1 - δ) ^ r) :=
        sum_le_sum fun r _ ↦ sum_le_sum fun j _ ↦
          (measure_mono fun ω hω ↦
            lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.le_add_right _ _)) hω).trans
            (fitLaw_gt_mul_le_pow hP hε hδ r x)
    _ = ENNReal.ofReal ((m : ℝ) * ∑ r ∈ range N, (1 - δ) ^ r) := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        rw [← mul_sum, ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast,
          ENNReal.ofReal_sum_of_nonneg fun r _ ↦ pow_nonneg h1δ_nn r]
    _ ≤ ENNReal.ofReal ((m : ℝ) / δ) := by
        refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hδ0).mpr ?_)
        have hid : ∀ K : ℕ, (∑ r ∈ range K, (1 - δ) ^ r) * δ = 1 - (1 - δ) ^ K := fun K ↦ by
          induction K with
          | zero => simp
          | succ K ih => rw [sum_range_succ, add_mul, ih, pow_succ]; ring
        have hgeom : (∑ r ∈ range N, (1 - δ) ^ r) * δ ≤ 1 := by
          rw [hid N]; linarith [pow_nonneg h1δ_nn N]
        nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- Under `IsWeakFITParams` and $\varepsilon \in (0, 1/2)$, the fruit hitting time has finite
extended expectation from every starting state. -/
theorem lintegral_fitHitFruit_lt_top (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (x : FITState k ℓ) :
    (∫⁻ ω, ENat.toENNReal (fitHitFruit ω) ∂fitLaw k ℓ ρ ε x) < ⊤ :=
  lt_of_le_of_lt
    (lintegral_fitHitFruit_le_div_of_pow_ge hP hε (Nat.le_add_left 1 (2 * ℓ 0))
      (pow_pos (by linarith [hε.2]) (2 * ℓ 0 + 1))
      (pow_one_sub_le_pow_fitMatrix_fruit hP hε) x) ENNReal.ofReal_lt_top

/-- Under `IsWeakFITParams` and $\varepsilon \in (0, 1/2)$, `.fruit` has finite mean return time. -/
theorem meanReturnTime_fitKernel_fruit_lt_top (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) : (fitKernel k ℓ ρ ε).meanReturnTime .fruit < ⊤ := by
  rw [meanReturnTime_fitKernel_fruit_eq]
  simp_rw [fitReturnFruit_eq_one_add_fitHitFruit, toENNReal_one_add]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  have hg : Measurable fun ω : ℕ → FITState k ℓ ↦ ENat.toENNReal (fitHitFruit ω) :=
    (measurable_of_countable _).comp measurable_fitHitFruit
  rw [lintegral_shift_one_fitLaw .fruit hg]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.one_ne_top.lt_top, ENNReal.sum_lt_top.mpr fun y _ ↦ ?_⟩
  exact (ENNReal.mul_ne_top (measure_ne_top _ _) (lintegral_fitHitFruit_lt_top hP hε y).ne).lt_top

/-- One-step Markov expectation decomposition for the fruit return time:
$\mathbb{E}_z[T_z^+] = 1 + \sum_{y \in S} P(z, y)\,\mathbb{E}_y[T_z]$. -/
theorem fitMeanReturnFruit_eq_one_add_sum (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    fitMeanReturnFruit k ℓ ρ ε =
      1 + ∑ y : FITState k ℓ, fitMatrix k ℓ ρ ε .fruit y * fitMeanHitFruit k ℓ ρ ε y := by
  have hENN : (fitKernel k ℓ ρ ε).meanReturnTime .fruit =
      1 + ∫⁻ ω, ENat.toENNReal (fitHitFruit (fun n ↦ ω (n + 1))) ∂fitLaw k ℓ ρ ε .fruit := by
    rw [meanReturnTime_fitKernel_fruit_eq]
    simp_rw [fitReturnFruit_eq_one_add_fitHitFruit, toENNReal_one_add]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  rw [fitMeanReturnFruit_def, hENN]
  exact toReal_one_add_lintegral_shift_fitHitFruit hP hε .fruit
    (hENN ▸ meanReturnTime_fitKernel_fruit_lt_top hP hε)

private lemma fitMeanHitFruit_eq_one_add_sum_of_ne (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) {x : FITState k ℓ} (hx : x ≠ .fruit) :
    fitMeanHitFruit k ℓ ρ ε x =
      1 + ∑ z : FITState k ℓ, fitMatrix k ℓ ρ ε x z * fitMeanHitFruit k ℓ ρ ε z := by
  have hae : ∀ᵐ ω ∂fitLaw k ℓ ρ ε x,
      ENat.toENNReal (fitHitFruit ω) =
        1 + ENat.toENNReal (fitHitFruit (fun n ↦ ω (n + 1))) := by
    rw [fitLaw_def]
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (fitKernel k ℓ ρ ε) x] with ω hω
    rw [fitHitFruit_eq_fitReturnFruit_of_ne (hω ▸ hx), fitReturnFruit_eq_one_add_fitHitFruit,
      toENNReal_one_add]
  have hENN : (∫⁻ ω, ENat.toENNReal (fitHitFruit ω) ∂fitLaw k ℓ ρ ε x) =
      1 + ∫⁻ ω, ENat.toENNReal (fitHitFruit (fun n ↦ ω (n + 1))) ∂fitLaw k ℓ ρ ε x := by
    rw [lintegral_congr_ae hae, lintegral_add_left measurable_const, lintegral_const,
      measure_univ, mul_one]
  rw [fitMeanHitFruit_def, hENN]
  exact toReal_one_add_lintegral_shift_fitHitFruit hP hε x
    (hENN ▸ lintegral_fitHitFruit_lt_top hP hε x)

/-- Uniform fruit hitting-time upper bound depending only on $\ell_0$: for every $\ell_0$, there
exists $C_0 > 0$ bounding `fitMeanHitFruit` across all strict FIT parameter tuples with
$\ell_0 = \text{const}$ and all $\varepsilon \in (0, 1/3)$. -/
theorem exists_fitMeanHitFruit_le (ℓ₀ : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ},
      IsFITParams k ℓ ρ → ℓ 0 = ℓ₀ → ε ∈ Set.Ioo (0 : ℝ) (1 / 3) →
        ∀ x : FITState k ℓ, fitMeanHitFruit k ℓ ρ ε x ≤ C₀ := by
  refine ⟨((2 * ℓ₀ + 1 : ℕ) : ℝ) / (2 / 3 : ℝ) ^ (2 * ℓ₀ + 1), by positivity, ?_⟩
  intro k ℓ ρ ε hP hℓ₀ hε x
  have hε' : ε ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hε.1, by linarith [hε.2]⟩
  have hδ : ∀ y : FITState k ℓ,
      (2 / 3 : ℝ) ^ (2 * ℓ 0 + 1) ≤ (fitMatrix k ℓ ρ ε ^ (2 * ℓ 0 + 1)) y .fruit := fun y ↦
    (pow_le_pow_left₀ (by norm_num) (by linarith [hε.2]) _).trans
      (pow_one_sub_le_pow_fitMatrix_fruit hP.isWeakFITParams hε' y)
  have hle := lintegral_fitHitFruit_le_div_of_pow_ge hP.isWeakFITParams hε'
    (Nat.le_add_left 1 (2 * ℓ 0)) (by positivity) hδ x
  rw [fitMeanHitFruit_def, ← hℓ₀]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Supremum form of the uniform fruit hitting-time bound over `FITState k ℓ`. -/
theorem exists_sup'_fitMeanHitFruit_le (ℓ₀ : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ},
      IsFITParams k ℓ ρ → ℓ 0 = ℓ₀ → ε ∈ Set.Ioo (0 : ℝ) (1 / 3) →
        univ.sup' univ_nonempty (fitMeanHitFruit k ℓ ρ ε) ≤ C₀ := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_fitMeanHitFruit_le ℓ₀
  exact ⟨C₀, hC₀, fun hP hℓ₀ hε ↦ sup'_le _ _ fun x _ ↦ hbd hP hℓ₀ hε x⟩

private lemma eps_bounds_of_mem_four {a : ℕ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / (4 * (a : ℝ) + 4))) :
    ε ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ (4 * (a : ℝ) + 4) * ε < 1 := by
  have hden : (0 : ℝ) < 4 * (a : ℝ) + 4 := by positivity
  have hlt : (4 * (a : ℝ) + 4) * ε < 1 := by
    have := mul_lt_mul_of_pos_left hε.2 hden; rwa [mul_one_div_cancel hden.ne'] at this
  exact ⟨⟨hε.1, by nlinarith [Nat.cast_nonneg (α := ℝ) a, hε.1]⟩, hlt⟩

/-- Quantitative linear-in-$\ell_0$ hitting-time bound: under `IsWeakFITParams` and
$\varepsilon \in (0, 1/(4\ell_0 + 4))$, every state $x$ satisfies
$\mathbb{E}_x[T_z] \le 4\ell_0 + 2$. -/
theorem fitMeanHitFruit_le_linear (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / (4 * (ℓ 0 : ℝ) + 4))) (x : FITState k ℓ) :
    fitMeanHitFruit k ℓ ρ ε x ≤ 4 * (ℓ 0 : ℝ) + 2 := by
  obtain ⟨hε', hε_lt⟩ := eps_bounds_of_mem_four hε
  have hbern : (1 / 2 : ℝ) ≤ (1 - ε) ^ (2 * ℓ 0 + 1) := by
    refine le_trans ?_ (one_sub_mul_le_pow_one_sub hε' (2 * ℓ 0 + 1))
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (ℓ 0), hε.1]
  have hδ : ∀ y : FITState k ℓ,
      (1 / 2 : ℝ) ≤ (fitMatrix k ℓ ρ ε ^ (2 * ℓ 0 + 1)) y .fruit := fun y ↦
    hbern.trans (pow_one_sub_le_pow_fitMatrix_fruit hP hε' y)
  have hle := lintegral_fitHitFruit_le_div_of_pow_ge hP hε'
    (Nat.le_add_left 1 (2 * ℓ 0)) (by norm_num) hδ x
  rw [fitMeanHitFruit_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    ((ENNReal.toReal_ofReal (by positivity)).trans (by push_cast; ring))

end PotentialAndBlockDomination

/-! ### 3. Stationary concentration, Erratum #2 disproofs, and sharp repairs -/

section ConcentrationAndErratum

variable {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}

private lemma fitLaw_real_prefix_eq_prod (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) {n : ℕ} (w : Fin (n + 1) → FITState k ℓ) :
    (fitLaw k ℓ ρ ε (w 0)).real {ω | ∀ i : Fin (n + 1), ω i.1 = w i} =
      ∏ i : Fin n, fitMatrix k ℓ ρ ε (w i.castSucc) (w i.succ) := by
  have hnn := (isStochasticMatrix_fitMatrix hP hε).nonneg
  have hset : {ω : ℕ → FITState k ℓ | ∀ i : Fin (n + 1), ω i.1 = w i} =
      (fun ω (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' {w} := by ext ω; simp [funext_iff]
  rw [Measure.real, fitLaw_def, hset,
    ← Measure.map_apply (by fun_prop) (measurableSet_singleton w),
    markovChainLaw_map_prefix_apply_singleton,
    Measure.dirac_apply_of_mem (Set.mem_singleton (w 0)), one_mul]
  have hprod : (∏ i : Fin n, fitKernel k ℓ ρ ε (w i.castSucc) {w i.succ}) =
      ENNReal.ofReal (∏ i : Fin n, fitMatrix k ℓ ρ ε (w i.castSucc) (w i.succ)) := by
    simp_rw [fitKernel_apply_singleton hP hε]
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hnn (w i.castSucc) (w i.succ)).symm
  rw [hprod, ENNReal.toReal_ofReal (prod_nonneg fun i _ ↦ hnn (w i.castSucc) (w i.succ))]

/-- General fruit return-probability lower bound from stationarity: for every $t \ge 0$,
$\mathbb{P}_z(X_t = z) \ge 1 - 2(1 - \pi_\varepsilon(z))$. -/
theorem one_sub_two_mul_one_sub_fitStationary_le_fitLaw_fruit (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (t : ℕ) :
    1 - 2 * (1 - fitStationary k ℓ ρ ε .fruit) ≤
      (fitLaw k ℓ ρ ε .fruit).real {ω | ω t = .fruit} := by
  rw [fitLaw_real_eval_eq_pow hP hε .fruit .fruit t]
  have hPt := (isStochasticMatrix_fitMatrix hP hε).pow t
  have hπ := isProbDist_fitStationary k ℓ ρ ε
  have hstat := congrFun
    ((isStationaryMeasure_iff _ _).mp ((isStationaryMeasure_fitStationary hP hε).pow t)) .fruit
  simp only [Matrix.vecMul, dotProduct] at hstat
  rw [← add_sum_erase _ _ (mem_univ FITState.fruit)] at hstat
  have h1 := mul_le_of_le_one_left (hPt.nonneg .fruit .fruit) (hπ.le_one .fruit)
  have hsum1 := hπ.sum_eq_one; rw [← add_sum_erase _ _ (mem_univ FITState.fruit)] at hsum1
  have h2 : ∑ x ∈ univ.erase .fruit,
      fitStationary k ℓ ρ ε x * (fitMatrix k ℓ ρ ε ^ t) x .fruit ≤
      1 - fitStationary k ℓ ρ ε .fruit :=
    (sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
      (entry_le_one_of_isStochasticMatrix hPt x .fruit) (hπ.nonneg x)).trans_eq
      (by simp only [mul_one]; linarith)
  linarith

/-- General post-hitting fruit occupancy lower bound: for any state $v$ and times $t_1 \le t_2$,
$\mathbb{P}_v(X_{t_2} = z) \ge \mathbb{P}_v(T_z \le t_1) - 2(1 - \pi_\varepsilon(z))$. -/
theorem fitLaw_hit_sub_two_mul_one_sub_fitStationary_le_fitLaw_fruit
    (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (v : FITState k ℓ)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    (fitLaw k ℓ ρ ε v).real {ω | fitHitFruit ω ≤ (t₁ : WithTop ℕ)} -
      2 * (1 - fitStationary k ℓ ρ ε .fruit) ≤
      (fitLaw k ℓ ρ ε v).real {ω | ω t₂ = .fruit} := by
  let E : ℕ → Set (ℕ → FITState k ℓ) := fun s ↦ {ω | fitHitFruit ω = (s : WithTop ℕ)}
  have hE_pre (s : ℕ) : ∃ A : Set (Fin (s + 1) → FITState k ℓ),
      MeasurableSet A ∧ E s = (fun ω (i : Fin (s + 1)) ↦ ω i.1) ⁻¹' A := by
    refine ⟨{w | (∀ r : Fin s, w r.castSucc ≠ .fruit) ∧ w (Fin.last s) = .fruit},
      (Set.to_countable _).measurableSet, ?_⟩
    ext ω
    simp only [E, Set.mem_ofPred_eq, fitHitFruit_eq_coe_iff, Set.mem_preimage, Fin.val_castSucc,
      Fin.val_last]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun r ↦ h1 r.1 r.2, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun r hr ↦ h1 ⟨r, hr⟩, h2⟩⟩
  have hE_meas (s : ℕ) : MeasurableSet (E s) :=
    let ⟨_, hA, hEA⟩ := hE_pre s; hEA ▸ hA.preimage (by fun_prop)
  have hdisj : Set.PairwiseDisjoint (↑(range (t₁ + 1)) : Set ℕ) E := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (WithTop.coe_inj.mp (h1.symm.trans h2))
  have hunion : {ω : ℕ → FITState k ℓ | fitHitFruit ω ≤ (t₁ : WithTop ℕ)} =
      ⋃ s ∈ range (t₁ + 1), E s := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_range, E]
    refine ⟨fun hle ↦ ?_, fun ⟨s, hs, hω⟩ ↦ hω ▸ WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp hs)⟩
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    exact ⟨s, Nat.lt_succ_of_le (WithTop.coe_le_coe.mp (hs ▸ hle)), hs.symm⟩
  have hstep (s : ℕ) (hs : s ≤ t₂) :
      fitLaw k ℓ ρ ε v (E s ∩ {ω | ω t₂ = .fruit}) =
        fitLaw k ℓ ρ ε v (E s) * fitLaw k ℓ ρ ε .fruit {z | z (t₂ - s) = .fruit} := by
    obtain ⟨A, hA, hEA⟩ := hE_pre s
    set C : Set (ℕ → FITState k ℓ) := {z | z (t₂ - s) = .fruit}
    have hC : MeasurableSet C :=
      (measurableSet_singleton FITState.fruit).preimage (measurable_pi_apply (t₂ - s))
    have hset : E s ∩ {ω | ω t₂ = .fruit} =
        (shift (FITState k ℓ))^[s] ⁻¹' C ∩ (fun ω (i : Fin (s + 1)) ↦ ω i.1) ⁻¹' A := by
      rw [← hEA, Set.inter_comm]; congr 1
      ext ω; simp [C, shift_iterate_apply, Nat.sub_add_cancel hs]
    have hmap_dirac : (((markovChainLaw (Measure.dirac v) (fitKernel k ℓ ρ ε)).restrict
        ((fun ω (i : Fin (s + 1)) ↦ ω i.1) ⁻¹' A)).map fun ω ↦ ω s) =
        fitLaw k ℓ ρ ε v (E s) • Measure.dirac FITState.fruit := by
      have hae : ∀ᵐ ω ∂(markovChainLaw (Measure.dirac v) (fitKernel k ℓ ρ ε)).restrict
          ((fun ω (i : Fin (s + 1)) ↦ ω i.1) ⁻¹' A), ω s = FITState.fruit := by
        rw [← hEA]
        exact ae_restrict_of_forall_mem (hE_meas s) fun ω hω ↦
          ((fitHitFruit_eq_coe_iff ω s).mp hω).2
      rw [Measure.map_congr hae, Measure.map_const, Measure.restrict_apply_univ, ← hEA,
        ← fitLaw_def]
    rw [fitLaw_def, hset, ← Measure.restrict_apply (hC.preimage (measurable_shift_iterate s)),
      ← Measure.map_apply (measurable_shift_iterate s) hC,
      Measure.markovChainLaw_restrict_map_shift_iterate _ _ s hA, hmap_dirac,
      Measure.markovChainLaw_eq_comp,
      Measure.bind_smul _ _ (fitKernel k ℓ ρ ε).markovChainKernel.measurable.aemeasurable,
      smul_apply, smul_eq_mul, ← Measure.markovChainLaw_eq_comp, ← fitLaw_def, ← fitLaw_def]
  have hsum_hit : (fitLaw k ℓ ρ ε v).real {ω | fitHitFruit ω ≤ (t₁ : WithTop ℕ)} =
      ∑ s ∈ range (t₁ + 1), (fitLaw k ℓ ρ ε v).real (E s) := by
    rw [Measure.real, hunion, measure_biUnion_finset hdisj (fun s _ ↦ hE_meas s),
      ENNReal.toReal_sum fun s _ ↦ measure_ne_top _ _]; rfl
  set F : Set (ℕ → FITState k ℓ) := {ω | ω t₂ = .fruit}
  have hF_meas : MeasurableSet F :=
    (measurableSet_singleton FITState.fruit).preimage (measurable_pi_apply t₂)
  have hdisjF : Set.PairwiseDisjoint (↑(range (t₁ + 1)) : Set ℕ) (fun s ↦ E s ∩ F) :=
    fun s₁ hs₁ s₂ hs₂ hne ↦ (hdisj hs₁ hs₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  have hsubF : (⋃ s ∈ range (t₁ + 1), E s ∩ F) ⊆ F :=
    Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right
  have hF_ge : ∑ s ∈ range (t₁ + 1), (fitLaw k ℓ ρ ε v).real (E s) *
        (fitLaw k ℓ ρ ε .fruit).real {z | z (t₂ - s) = .fruit} ≤ (fitLaw k ℓ ρ ε v).real F := by
    have h1 : (fitLaw k ℓ ρ ε v).real (⋃ s ∈ range (t₁ + 1), E s ∩ F) ≤
        (fitLaw k ℓ ρ ε v).real F :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsubF)
    refine le_trans ?_ h1
    rw [measureReal_def, measure_biUnion_finset hdisjF (fun s _ ↦ (hE_meas s).inter hF_meas),
      ENNReal.toReal_sum fun s _ ↦ measure_ne_top _ _]
    refine le_of_eq (sum_congr rfl fun s hs ↦ ?_)
    rw [hstep s ((Nat.lt_succ_iff.mp (mem_range.mp hs)).trans ht), ENNReal.toReal_mul]; rfl
  set δ := 2 * (1 - fitStationary k ℓ ρ ε .fruit)
  have hδ_nn : 0 ≤ δ := by
    have := (isProbDist_fitStationary k ℓ ρ ε).le_one .fruit; dsimp [δ]; linarith
  have hprob_le1 : (fitLaw k ℓ ρ ε v).real {ω | fitHitFruit ω ≤ (t₁ : WithTop ℕ)} ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  calc (fitLaw k ℓ ρ ε v).real {ω | fitHitFruit ω ≤ (t₁ : WithTop ℕ)} - δ
      ≤ (fitLaw k ℓ ρ ε v).real {ω | fitHitFruit ω ≤ (t₁ : WithTop ℕ)} * (1 - δ) := by nlinarith
    _ = ∑ s ∈ range (t₁ + 1), (fitLaw k ℓ ρ ε v).real (E s) * (1 - δ) := by rw [hsum_hit, sum_mul]
    _ ≤ ∑ s ∈ range (t₁ + 1), (fitLaw k ℓ ρ ε v).real (E s) *
          (fitLaw k ℓ ρ ε .fruit).real {z | z (t₂ - s) = .fruit} :=
        sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
          (one_sub_two_mul_one_sub_fitStationary_le_fitLaw_fruit hP hε (t₂ - s)) measureReal_nonneg
    _ ≤ (fitLaw k ℓ ρ ε v).real F := hF_ge

private def erratumSeq : ℕ → FITState 2 ![100, 1, 100]
  | 0 => .fruit
  | 1 => .trunk (Fin.last ((![100, 1, 100] : Fin 3 → ℕ) 0))
  | r + 2 => .branch 1 ⟨min r 98, by change min r 98 < 99; omega⟩

private lemma prod_erratumSeq (ε : ℝ) :
    ∀ (m : ℕ), m ≤ 18 →
      (∏ i : Fin (m + 2), fitMatrix 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε
        (erratumSeq i.castSucc.1) (erratumSeq i.succ.1)) = (ε / 4) * (1 - ε) ^ (m + 1)
  | 0, _ => by
      rw [Fin.prod_univ_two]
      change fitMatrix 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε (erratumSeq 0) (erratumSeq 1) *
        fitMatrix 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε (erratumSeq 1) (erratumSeq 2) = _
      have h0 : fitMatrix 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε (erratumSeq 0) (erratumSeq 1) =
          ε * (1 / 2) := by
        simpa [erratumSeq] using fitMatrix_fruit_trunk_last_of_ell_one_eq_one
          isFITParams_erratumCounterexample.isWeakFITParams rfl ε
      have h1 : fitMatrix 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε (erratumSeq 1) (erratumSeq 2) =
          (1 - ε) * (1 / 2) := by
        rw [show erratumSeq 1 = .trunk (Fin.last _) from rfl,
          show erratumSeq 2 = .branch 1 ⟨0, by change 0 < 99; omega⟩ from rfl,
          fitMatrix_trunk_branch, Fin.val_last, ite_eq_left ⟨rfl, rfl⟩]
        simp
      rw [h0, h1]; ring
  | m + 1, hm => by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, Fin.prod_univ_castSucc]
      have hcongr : (∏ i : Fin (m + 2), fitMatrix 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε
            (erratumSeq i.castSucc.castSucc.1) (erratumSeq i.castSucc.succ.1)) =
          ∏ i : Fin (m + 2), fitMatrix 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε
            (erratumSeq i.castSucc.1) (erratumSeq i.succ.1) :=
        prod_congr rfl fun i _ ↦ by simp [Fin.val_castSucc]
      rw [hcongr, prod_erratumSeq ε m (by omega)]
      have hlast : fitMatrix 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε
          (erratumSeq (Fin.last (m + 2)).castSucc.1) (erratumSeq (Fin.last (m + 2)).succ.1) =
          1 - ε := by
        simp only [Fin.val_castSucc, Fin.val_last, Fin.val_succ, erratumSeq,
          fitMatrix_branch_branch, Nat.min_eq_left (by omega : m ≤ 98),
          Nat.min_eq_left (by omega : m + 1 ≤ 98), ↓reduceIte]
      rw [hlast]; ring

private lemma erratumSeq_ne_fruit {t : ℕ} (ht : 1 ≤ t) : erratumSeq t ≠ .fruit := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · simp [erratumSeq]
  · obtain ⟨r, rfl⟩ : ∃ r, t = r + 2 := ⟨t - 2, by omega⟩
    simp [erratumSeq]

/-- Concrete Erratum #2 lower bound on `fitMeanReturnFruit` for `(2, (100, 1, 100), (1/2, 1/2))`:
for every $\varepsilon \in (0, 1/200)$, $\mathbb{E}_z[T_z^+] > 1 + \frac{9}{2}\varepsilon$. -/
theorem erratumCounterexample_fitMeanReturnFruit_gt
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 200)) :
    1 + (9 / 2 : ℝ) * ε < fitMeanReturnFruit 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε := by
  have hW := isFITParams_erratumCounterexample.isWeakFITParams
  have hε' : ε ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hε.1, by linarith [hε.2]⟩
  let E : Set (ℕ → FITState 2 ![100, 1, 100]) := {ω | ∀ i : Fin 21, ω i.1 = erratumSeq i.1}
  have hE_meas : MeasurableSet E := by
    have heq : E = (fun ω (i : Fin 21) ↦ ω i.1) ⁻¹' {fun i : Fin 21 ↦ erratumSeq i.1} := by
      ext ω; simp [E, funext_iff]
    exact heq ▸ (measurableSet_singleton _).preimage (by fun_prop)
  have hE_real : (fitLaw 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε .fruit).real E =
      (ε / 4) * (1 - ε) ^ 19 := by
    have h := fitLaw_real_prefix_eq_prod hW hε' (fun i : Fin 21 ↦ erratumSeq i.1)
    change (fitLaw 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε (erratumSeq 0)).real E = _ at h
    rwa [show erratumSeq 0 = .fruit from rfl, prod_erratumSeq ε 18 le_rfl] at h
  have hpw (ω : ℕ → FITState 2 ![100, 1, 100]) :
      (1 : ℝ≥0∞) + 20 * E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤
        ENat.toENNReal (fitReturnFruit ω) := by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, mul_one]
      have hge : ((21 : ℕ) : WithTop ℕ) ≤ fitReturnFruit ω := by
        rw [fitReturnFruit_def]; by_contra hlt; replace hlt := not_le.mp hlt
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
        obtain ⟨h1t, _, hωt⟩ := (hittingAfter_fruit_eq_coe_iff ω 1 t).mp ht.symm
        exact erratumSeq_ne_fruit h1t ((hω ⟨t, WithTop.coe_lt_coe.mp (ht ▸ hlt)⟩).symm.trans hωt)
      have h21 : (1 : ℝ≥0∞) + 20 = ENat.toENNReal ((21 : ℕ) : WithTop ℕ) := by
        change (1 : ℝ≥0∞) + 20 = ENat.toENNReal (21 : ℕ∞); rw [ENat.toENNReal_ofNat]; norm_num
      exact h21.trans_le (ENat.toENNReal_mono hge)
    · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
      have h1 : (1 : ℝ≥0∞) = ENat.toENNReal ((1 : ℕ) : WithTop ℕ) := by
        change (1 : ℝ≥0∞) = ENat.toENNReal (1 : ℕ∞); simp
      exact h1.trans_le (ENat.toENNReal_mono (by rw [fitReturnFruit_def]; exact le_hittingAfter ω))
  have hint := lintegral_mono (μ := fitLaw 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε .fruit) hpw
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ (measurable_const.indicator hE_meas),
    lintegral_indicator_const hE_meas, one_mul, ← meanReturnTime_fitKernel_fruit_eq] at hint
  have htoR := ENNReal.toReal_mono (meanReturnTime_fitKernel_fruit_lt_top hW hε').ne hint
  rw [← fitMeanReturnFruit_def,
    ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)),
    ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← Measure.real, hE_real] at htoR
  have hb := one_sub_mul_le_pow_one_sub hε' 19; push_cast at hb
  have hbern : (9 / 10 : ℝ) < (1 - ε) ^ 19 := by linarith [hε.2]
  nlinarith [hε.1]

/-- Concrete Erratum #2 upper bound on `fitStationary .fruit` for `(2, (100, 1, 100), (1/2, 1/2))`:
for every $\varepsilon \in (0, 1/200)$, $\pi_\varepsilon(z) < 1 - 4\varepsilon$. -/
theorem erratumCounterexample_fitStationary_fruit_lt
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 200)) :
    fitStationary 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε .fruit < 1 - 4 * ε := by
  have hW := isFITParams_erratumCounterexample.isWeakFITParams
  have hε' : ε ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hε.1, by linarith [hε.2]⟩
  have hM := erratumCounterexample_fitMeanReturnFruit_gt hε
  have hprod : 1 < (1 - 4 * ε) * fitMeanReturnFruit 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε :=
    (show 1 < (1 - 4 * ε) * (1 + (9 / 2 : ℝ) * ε) by nlinarith [hε.1, hε.2]).trans
      (mul_lt_mul_of_pos_left hM (by linarith [hε.2]))
  rw [fitStationary_fruit_eq_inv_fitMeanReturnFruit hW hε']
  exact (inv_lt_iff_one_lt_mul₀ (by linarith [hε.1])).mpr hprod

/-- Concrete Erratum #2 upper bound on time-$t$ fruit occupancy for
`(2, (100, 1, 100), (1/2, 1/2))`: for every $\varepsilon \in (0, 1/200)$, some $t$ satisfies
$\mathbb{P}_z(X_t = z) < 1 - 4\varepsilon$. -/
theorem erratumCounterexample_exists_fitLaw_fruit_lt
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 200)) :
    ∃ t : ℕ,
      (fitLaw 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε .fruit).real {ω | ω t = .fruit} < 1 - 4 * ε := by
  have hW := isFITParams_erratumCounterexample.isWeakFITParams
  have hε' : ε ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hε.1, by linarith [hε.2]⟩
  have hS := isStochasticMatrix_fitMatrix hW hε'
  have hπ_prob := isProbDist_fitStationary 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε
  have hgap : 0 < (1 - 4 * ε) - fitStationary 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε .fruit :=
    sub_pos.mpr (erratumCounterexample_fitStationary_fruit_lt hε)
  obtain ⟨t, ht⟩ := (isPrimitive_fitMatrix hW hε').exists_forall_tvDistVec_vecMul_pow_le hS
    (isStationaryMeasure_fitStationary hW hε') hπ_prob (half_pos hgap)
  refine ⟨t, ?_⟩
  let ν : FITState 2 ![100, 1, 100] → ℝ := Pi.single .fruit 1
  have hν : IsProbDist ν := isProbDist_pi_single (FITState.fruit : FITState 2 ![100, 1, 100])
  have hsum_eq := ((hS.pow t).vecMul_isProbDist hν).sum_eq_one.trans hπ_prob.sum_eq_one.symm
  have habs := (abs_sum_sub_le_tvDistVec hsum_eq
    ({FITState.fruit} : Finset (FITState 2 ![100, 1, 100]))).trans (ht ν hν)
  rw [sum_singleton] at habs
  have hvec : (ν ᵥ* fitMatrix 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε ^ t) .fruit =
      (fitMatrix 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε ^ t) .fruit .fruit := by
    simp only [ν, Matrix.vecMul, dotProduct]
    rw [Fintype.sum_eq_single FITState.fruit (fun x hx ↦ by simp [Pi.single_eq_of_ne hx]),
      Pi.single_eq_same, one_mul]
  rw [hvec, ← fitLaw_real_eval_eq_pow hW hε' .fruit .fruit t] at habs
  linarith [le_abs_self ((fitLaw 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε .fruit).real
    {ω | ω t = .fruit} - fitStationary 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε .fruit)]

private lemma exists_eps_lt_and_mem_two_hundred {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀, ε ∈ Set.Ioo (0 : ℝ) (1 / 200) :=
  ⟨min (ε₀ / 2) (1 / 400),
    ⟨lt_min (half_pos hε₀) (by norm_num), (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩,
    ⟨lt_min (half_pos hε₀) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩⟩

/-- Disproof of the unamended $\mathbb{E}_z[T_z^+] \le 1 + 2\varepsilon$ bound over all strict FIT
parameter tuples $\mathcal{P}$. -/
theorem not_forall_isFITParams_fitMeanReturnFruit_le :
    ¬ ∀ (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ), IsFITParams k ℓ ρ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        fitMeanReturnFruit k ℓ ρ ε ≤ 1 + 2 * ε := by
  intro h
  obtain ⟨ε₀, hε₀, hbd⟩ := h 2 ![100, 1, 100] ![1 / 2, 1 / 2] isFITParams_erratumCounterexample
  obtain ⟨ε, hε₀', hε₂⟩ := exists_eps_lt_and_mem_two_hundred hε₀
  linarith [hbd ε hε₀', erratumCounterexample_fitMeanReturnFruit_gt hε₂, hε₂.1]

/-- Disproof of the unamended $\pi_\varepsilon(z) \ge 1 - 2\varepsilon$ bound over all strict FIT
parameter tuples $\mathcal{P}$. -/
theorem not_forall_isFITParams_fitStationary_fruit_ge :
    ¬ ∀ (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ), IsFITParams k ℓ ρ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        1 - 2 * ε ≤ fitStationary k ℓ ρ ε .fruit := by
  intro h
  obtain ⟨ε₀, hε₀, hbd⟩ := h 2 ![100, 1, 100] ![1 / 2, 1 / 2] isFITParams_erratumCounterexample
  obtain ⟨ε, hε₀', hε₂⟩ := exists_eps_lt_and_mem_two_hundred hε₀
  linarith [hbd ε hε₀', erratumCounterexample_fitStationary_fruit_lt hε₂, hε₂.1]

/-- Disproof of the unamended $\mathbb{P}_z(X_t = z) \ge 1 - 4\varepsilon$ bound over all strict
FIT parameter tuples $\mathcal{P}$. -/
theorem not_forall_isFITParams_fitLaw_fruit_ge :
    ¬ ∀ (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ), IsFITParams k ℓ ρ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ t : ℕ,
        1 - 4 * ε ≤ (fitLaw k ℓ ρ ε .fruit).real {ω | ω t = .fruit} := by
  intro h
  obtain ⟨ε₀, hε₀, hbd⟩ := h 2 ![100, 1, 100] ![1 / 2, 1 / 2] isFITParams_erratumCounterexample
  obtain ⟨ε, hε₀', hε₂⟩ := exists_eps_lt_and_mem_two_hundred hε₀
  obtain ⟨t, ht⟩ := erratumCounterexample_exists_fitLaw_fruit_lt hε₂
  linarith [hbd ε hε₀' t]

/-- Disproof of the unamended
$\mathbb{P}_v(X_{t_2} = z) \ge \mathbb{P}_v(T_z \le t_1) - 4\varepsilon$ bound over all strict FIT
parameter tuples $\mathcal{P}$. -/
theorem not_forall_isFITParams_fitLaw_fruit_ge_hit_sub :
    ¬ ∀ (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ), IsFITParams k ℓ ρ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        ∀ (v : FITState k ℓ) {t₁ t₂ : ℕ}, t₁ ≤ t₂ →
          (fitLaw k ℓ ρ ε v).real {ω | fitHitFruit ω ≤ (t₁ : WithTop ℕ)} - 4 * ε ≤
            (fitLaw k ℓ ρ ε v).real {ω | ω t₂ = .fruit} := by
  intro h
  obtain ⟨ε₀, hε₀, hbd⟩ := h 2 ![100, 1, 100] ![1 / 2, 1 / 2] isFITParams_erratumCounterexample
  obtain ⟨ε, hε₀', hε₂⟩ := exists_eps_lt_and_mem_two_hundred hε₀
  obtain ⟨t, ht⟩ := erratumCounterexample_exists_fitLaw_fruit_lt hε₂
  have h1 := hbd ε hε₀' .fruit (Nat.zero_le t)
  set S₀ : Set (ℕ → FITState 2 ![100, 1, 100]) := {ω | fitHitFruit ω ≤ ((0 : ℕ) : WithTop ℕ)}
  have hS₀ : MeasurableSet S₀ := measurableSet_Iic.preimage measurable_fitHitFruit
  have hae : ∀ᵐ ω ∂fitLaw 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε .fruit, ω ∈ S₀ := by
    rw [fitLaw_def]
    filter_upwards [markovChainLaw_dirac_ae_apply_zero
      (fitKernel 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε) .fruit] with ω hω
    change fitHitFruit ω ≤ ((0 : ℕ) : WithTop ℕ)
    rw [fitHitFruit_def]; exact hittingAfter_le_of_mem le_rfl (Set.mem_singleton_iff.mpr hω)
  have hsum := measure_add_measure_compl
    (μ := fitLaw 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε .fruit) hS₀
  have hc0 : fitLaw 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε .fruit S₀ᶜ = 0 := ae_iff.mp hae
  rw [hc0, add_zero, measure_univ] at hsum
  have hone : (fitLaw 2 ![100, 1, 100] ![1 / 2, 1 / 2] ε .fruit).real S₀ = 1 := by
    rw [Measure.real, hsum, ENNReal.toReal_one]
  linarith

private lemma one_sub_le_fitStationary_fruit_of_fitMeanReturnFruit_le {c : ℝ}
    (hP : IsWeakFITParams k ℓ ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hcε : c * ε ≤ 1)
    (hret : fitMeanReturnFruit k ℓ ρ ε ≤ 1 + c * ε) :
    1 - c * ε ≤ fitStationary k ℓ ρ ε .fruit := by
  have hM_pos : 0 < fitMeanReturnFruit k ℓ ρ ε :=
    zero_lt_one.trans_le (one_le_fitMeanReturnFruit hP hε)
  rw [fitStationary_fruit_eq_inv_fitMeanReturnFruit hP hε, inv_eq_one_div, le_div_iff₀ hM_pos]
  calc (1 - c * ε) * fitMeanReturnFruit k ℓ ρ ε
      ≤ (1 - c * ε) * (1 + c * ε) := mul_le_mul_of_nonneg_left hret (sub_nonneg.mpr hcε)
    _ = 1 - (c * ε) ^ 2 := by ring
    _ ≤ 1 := by nlinarith [sq_nonneg (c * ε)]

/-- Sharp Repair 2A: under `IsFITParams` and $2 \le \ell_1$, there exists $\varepsilon_0 > 0$ such
that for all $\varepsilon \in (0, \varepsilon_0)$, all four inequalities with the literal
constants $1 + 2\varepsilon$, $1 - 2\varepsilon$, and $1 - 4\varepsilon$ hold. -/
theorem exists_eps_fitReturn_and_stationary_of_two_le_ell_one (hP : IsFITParams k ℓ ρ)
    (hℓ₁ : 2 ≤ ℓ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      fitMeanReturnFruit k ℓ ρ ε ≤ 1 + 2 * ε ∧
      1 - 2 * ε ≤ fitStationary k ℓ ρ ε .fruit ∧
      (∀ t : ℕ, 1 - 4 * ε ≤ (fitLaw k ℓ ρ ε .fruit).real {ω | ω t = .fruit}) ∧
      (∀ (v : FITState k ℓ) {t₁ t₂ : ℕ}, t₁ ≤ t₂ →
        (fitLaw k ℓ ρ ε v).real {ω | fitHitFruit ω ≤ (t₁ : WithTop ℕ)} - 4 * ε ≤
          (fitLaw k ℓ ρ ε v).real {ω | ω t₂ = .fruit}) := by
  have hW := hP.isWeakFITParams
  refine ⟨1 / (4 * (ℓ 0 : ℝ) + 4), by positivity, fun ε hε ↦ ?_⟩
  obtain ⟨hε', hε_lt⟩ := eps_bounds_of_mem_four hε
  have hS := isStochasticMatrix_fitMatrix hW hε'
  have hret : fitMeanReturnFruit k ℓ ρ ε ≤ 1 + 2 * ε := by
    rw [fitMeanReturnFruit_eq_one_add_sum hW hε', sum_fitState, fitMeanHitFruit_fruit, mul_zero,
      add_zero]
    have htr0 : ∑ j : Fin (ℓ 0 + 1),
        fitMatrix k ℓ ρ ε .fruit (.trunk j) * fitMeanHitFruit k ℓ ρ ε (.trunk j) = 0 :=
      sum_eq_zero fun j _ ↦ by rw [fitMatrix_fruit_trunk_of_two_le_ell_one hW hℓ₁ ε j, zero_mul]
    rw [htr0, zero_add]
    have hbr_bound (i : Fin k) :
        ∑ r : Fin (ℓ i.succ - 1),
          fitMatrix k ℓ ρ ε .fruit (.branch i r) * fitMeanHitFruit k ℓ ρ ε (.branch i r) ≤
          (ε * ρ i) * 2 := by
      have h2i : 2 ≤ ℓ i.succ := hW.two_le_ell_succ_of_two_le_ell_one hℓ₁ i
      let rmax : Fin (ℓ i.succ - 1) := ⟨ℓ i.succ - 2, by omega⟩
      rw [sum_eq_single rmax]
      · rw [fitMatrix_fruit_branch, ite_eq_left (by simp [rmax]; omega)]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hε.1.le (hW.rho_nonneg i))
        rw [fitMeanHitFruit_eq_one_add_sum_of_ne hW hε' (by simp),
          ← add_sum_erase _ _ (mem_univ FITState.fruit), fitMeanHitFruit_fruit, mul_zero, zero_add]
        have hsum_er : ∑ z ∈ univ.erase FITState.fruit,
            fitMatrix k ℓ ρ ε (.branch i rmax) z = ε := by
          have hrow := hS.row_sum (.branch i rmax)
          rw [← add_sum_erase _ _ (mem_univ FITState.fruit), fitMatrix_branch_fruit,
            ite_eq_left (by simp [rmax]; omega)] at hrow; linarith
        have hle_er : ∑ z ∈ univ.erase FITState.fruit,
            fitMatrix k ℓ ρ ε (.branch i rmax) z * fitMeanHitFruit k ℓ ρ ε z ≤
            ε * (4 * (ℓ 0 : ℝ) + 2) :=
          (sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
            (fitMeanHitFruit_le_linear hW hε z) (hS.nonneg _ z)).trans_eq
            (by rw [← sum_mul, hsum_er])
        nlinarith [Nat.cast_nonneg (α := ℝ) (ℓ 0), hε.1]
      · intro r _ hr
        rw [fitMatrix_fruit_branch,
          ite_eq_right (fun h ↦ hr (Fin.ext (by simp [rmax]; omega))), zero_mul]
      · exact fun h ↦ absurd (mem_univ rmax) h
    have hsum_br : ∑ i : Fin k, ∑ r : Fin (ℓ i.succ - 1),
        fitMatrix k ℓ ρ ε .fruit (.branch i r) * fitMeanHitFruit k ℓ ρ ε (.branch i r) ≤
        2 * ε :=
      (sum_le_sum fun i _ ↦ hbr_bound i).trans_eq
        (by rw [show (∑ i : Fin k, (ε * ρ i) * 2) = 2 * ε * ∑ i, ρ i by
              rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, hW.sum_rho, mul_one])
    linarith
  have hstat :=
    one_sub_le_fitStationary_fruit_of_fitMeanReturnFruit_le hW hε' (by linarith [hε'.2]) hret
  exact ⟨hret, hstat,
    fun t ↦ by linarith [one_sub_two_mul_one_sub_fitStationary_le_fitLaw_fruit hW hε' t],
    fun v _ _ ht ↦ by
      linarith [fitLaw_hit_sub_two_mul_one_sub_fitStationary_le_fitLaw_fruit hW hε' v ht]⟩

/-- Joint non-vacuity witness for Sharp Repair 2A on `(2, (3, 2, 3), (1/2, 1/2))`. -/
theorem exists_eps_canonicalWitness_fitReturn_and_stationary :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      fitMeanReturnFruit 2 ![3, 2, 3] ![1 / 2, 1 / 2] ε ≤ 1 + 2 * ε ∧
      1 - 2 * ε ≤ fitStationary 2 ![3, 2, 3] ![1 / 2, 1 / 2] ε .fruit ∧
      (∀ t : ℕ, 1 - 4 * ε ≤
        (fitLaw 2 ![3, 2, 3] ![1 / 2, 1 / 2] ε .fruit).real {ω | ω t = .fruit}) ∧
      (∀ (v : FITState 2 ![3, 2, 3]) {t₁ t₂ : ℕ}, t₁ ≤ t₂ →
        (fitLaw 2 ![3, 2, 3] ![1 / 2, 1 / 2] ε v).real
          {ω | fitHitFruit ω ≤ (t₁ : WithTop ℕ)} - 4 * ε ≤
          (fitLaw 2 ![3, 2, 3] ![1 / 2, 1 / 2] ε v).real {ω | ω t₂ = .fruit}) :=
  exists_eps_fitReturn_and_stationary_of_two_le_ell_one isFITParams_canonicalWitness (by decide)

private lemma eps_bounds_of_mem_eight {a : ℕ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / (8 * (a : ℝ) + 8))) :
    ε ∈ Set.Ioo (0 : ℝ) (1 / (4 * (a : ℝ) + 4)) ∧
      ε ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ (4 * (a : ℝ) + 2) * ε ≤ 1 := by
  have hden : (0 : ℝ) < 8 * (a : ℝ) + 8 := by positivity
  have hlt : (8 * (a : ℝ) + 8) * ε < 1 := by
    have := mul_lt_mul_of_pos_left hε.2 hden; rwa [mul_one_div_cancel hden.ne'] at this
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have h4 : ε ∈ Set.Ioo (0 : ℝ) (1 / (4 * (a : ℝ) + 4)) :=
    ⟨hε.1, (lt_div_iff₀ (by positivity)).mpr (by nlinarith [hε.1])⟩
  exact ⟨h4, (eps_bounds_of_mem_four h4).1, by nlinarith [hε.1]⟩

/-- Sharp Repair 2B(1): unconditional linear-in-$\ell_0$ bound on `fitMeanReturnFruit` over
`IsWeakFITParams` for $\varepsilon \in (0, 1/(8\ell_0 + 8))$. -/
theorem fitMeanReturnFruit_le_linear (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / (8 * (ℓ 0 : ℝ) + 8))) :
    fitMeanReturnFruit k ℓ ρ ε ≤ 1 + (4 * (ℓ 0 : ℝ) + 2) * ε := by
  obtain ⟨hε4, hε', _⟩ := eps_bounds_of_mem_eight hε
  have hS := isStochasticMatrix_fitMatrix hP hε'
  rw [fitMeanReturnFruit_eq_one_add_sum hP hε',
    ← add_sum_erase _ _ (mem_univ FITState.fruit), fitMeanHitFruit_fruit, mul_zero, zero_add]
  have hsum_er : ∑ y ∈ univ.erase FITState.fruit, fitMatrix k ℓ ρ ε .fruit y = ε := by
    have hrow := hS.row_sum .fruit
    rw [← add_sum_erase _ _ (mem_univ FITState.fruit), fitMatrix_fruit_fruit] at hrow; linarith
  have hbd : ∑ y ∈ univ.erase FITState.fruit,
      fitMatrix k ℓ ρ ε .fruit y * fitMeanHitFruit k ℓ ρ ε y ≤ ε * (4 * (ℓ 0 : ℝ) + 2) :=
    (sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
      (fitMeanHitFruit_le_linear hP hε4 y) (hS.nonneg .fruit y)).trans_eq
      (by rw [← sum_mul, hsum_er])
  linarith

/-- Sharp Repair 2B(2): unconditional linear-in-$\ell_0$ lower bound on `fitStationary .fruit`
over `IsWeakFITParams` for $\varepsilon \in (0, 1/(8\ell_0 + 8))$. -/
theorem one_sub_linear_le_fitStationary_fruit (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / (8 * (ℓ 0 : ℝ) + 8))) :
    1 - (4 * (ℓ 0 : ℝ) + 2) * ε ≤ fitStationary k ℓ ρ ε .fruit := by
  obtain ⟨_, hε', hcε⟩ := eps_bounds_of_mem_eight hε
  exact one_sub_le_fitStationary_fruit_of_fitMeanReturnFruit_le hP hε' hcε
    (fitMeanReturnFruit_le_linear hP hε)

/-- Sharp Repair 2B(3): unconditional linear-in-$\ell_0$ lower bound on $\mathbb{P}_z(X_t = z)$
over `IsWeakFITParams` for $\varepsilon \in (0, 1/(8\ell_0 + 8))$. -/
theorem one_sub_linear_le_fitLaw_fruit (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / (8 * (ℓ 0 : ℝ) + 8))) (t : ℕ) :
    1 - (8 * (ℓ 0 : ℝ) + 4) * ε ≤ (fitLaw k ℓ ρ ε .fruit).real {ω | ω t = .fruit} := by
  obtain ⟨_, hε', _⟩ := eps_bounds_of_mem_eight hε
  linarith [one_sub_linear_le_fitStationary_fruit hP hε,
    one_sub_two_mul_one_sub_fitStationary_le_fitLaw_fruit hP hε' t]

/-- Sharp Repair 2B(4): unconditional linear-in-$\ell_0$ post-hitting fruit occupancy lower bound
over `IsWeakFITParams` for $\varepsilon \in (0, 1/(8\ell_0 + 8))$. -/
theorem fitLaw_hit_sub_linear_le_fitLaw_fruit (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / (8 * (ℓ 0 : ℝ) + 8))) (v : FITState k ℓ) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) :
    (fitLaw k ℓ ρ ε v).real {ω | fitHitFruit ω ≤ (t₁ : WithTop ℕ)} -
      (8 * (ℓ 0 : ℝ) + 4) * ε ≤
      (fitLaw k ℓ ρ ε v).real {ω | ω t₂ = .fruit} := by
  obtain ⟨_, hε', _⟩ := eps_bounds_of_mem_eight hε
  linarith [one_sub_linear_le_fitStationary_fruit hP hε,
    fitLaw_hit_sub_two_mul_one_sub_fitStationary_le_fitLaw_fruit hP hε' v ht]

end ConcentrationAndErratum

/-! ### 4. Exact-time fruit-hitting probability estimates -/

section ExactHittingBounds

variable {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ} {ε : ℝ}

private lemma prod_le_fitLaw_real_hitFruit (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) {d : ℕ} (init : Fin d → FITState k ℓ)
    (havoid : ∀ s : Fin d, init s ≠ .fruit) :
    (∏ s : Fin d, fitMatrix k ℓ ρ ε (init s)
      (Fin.lastCases (motive := fun _ ↦ FITState k ℓ) .fruit init s.succ)) ≤
      (fitLaw k ℓ ρ ε (Fin.lastCases (motive := fun _ ↦ FITState k ℓ) .fruit init 0)).real
        {ω | fitHitFruit ω = (d : WithTop ℕ)} := by
  let w : Fin (d + 1) → FITState k ℓ := fun s ↦
    Fin.lastCases (motive := fun _ ↦ FITState k ℓ) .fruit init s
  have hsub : {ω : ℕ → FITState k ℓ | ∀ s : Fin (d + 1), ω s.1 = w s} ⊆
      {ω | fitHitFruit ω = (d : WithTop ℕ)} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq, fitHitFruit_eq_coe_iff]
    refine ⟨fun t ht ↦ ?_, by simpa [w] using hω (Fin.last d)⟩
    have hwt := hω ⟨t, Nat.lt_succ_of_lt ht⟩
    have hcs : (⟨t, Nat.lt_succ_of_lt ht⟩ : Fin (d + 1)) = (⟨t, ht⟩ : Fin d).castSucc := rfl
    simp only [hcs, w, Fin.lastCases_castSucc] at hwt
    exact hwt ▸ havoid ⟨t, ht⟩
  have hcyl := fitLaw_real_prefix_eq_prod hP hε w
  simp only [w, Fin.lastCases_castSucc] at hcyl
  exact hcyl ▸ ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

/-- Quantitative branch upward fruit-hitting lower bound: starting at `.branch i r`, the
probability of hitting `.fruit` in exactly $\ell_{i+1} - 1 - r$ steps is at least
$1 - (\ell_{i+1} - 1 - r)\varepsilon$. -/
theorem one_sub_mul_le_fitLaw_branch_hitFruit (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (i : Fin k) (r : Fin (ℓ i.succ - 1)) :
    1 - ((ℓ i.succ - 1 - (r : ℕ) : ℕ) : ℝ) * ε ≤
      (fitLaw k ℓ ρ ε (.branch i r)).real
        {ω | fitHitFruit ω = ((ℓ i.succ - 1 - (r : ℕ) : ℕ) : WithTop ℕ)} := by
  set d := ℓ i.succ - 1 - (r : ℕ)
  have hd_pos : 0 < d := by have := r.2; omega
  let init : Fin d → FITState k ℓ :=
    fun s ↦ .branch i ⟨(r : ℕ) + (s : ℕ), by have := r.2; have := s.2; omega⟩
  have hw0 : Fin.lastCases (motive := fun _ ↦ FITState k ℓ) .fruit init 0 = .branch i r := by
    have h0 : (0 : Fin (d + 1)) = (⟨0, hd_pos⟩ : Fin d).castSucc := rfl
    rw [h0, Fin.lastCases_castSucc]; simp [init]
  have hstep (s : Fin d) :
      fitMatrix k ℓ ρ ε (init s)
        (Fin.lastCases (motive := fun _ ↦ FITState k ℓ) .fruit init s.succ) = 1 - ε := by
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt s.2) with hslt | hseq
    · have hs : s.succ = (⟨(s : ℕ) + 1, hslt⟩ : Fin d).castSucc := by ext; rfl
      rw [hs, Fin.lastCases_castSucc]
      simp [init, Nat.add_assoc]
    · have hs : s.succ = Fin.last d := by ext; exact hseq
      rw [hs, Fin.lastCases_last]
      dsimp only [init]
      rw [fitMatrix_branch_fruit, ite_eq_left (by simp; have := r.2; omega)]
  have hprob := prod_le_fitLaw_real_hitFruit hP hε init (fun _ ↦ by simp [init])
  rw [hw0, prod_congr rfl fun s _ ↦ hstep s, prod_const, card_fin] at hprob
  exact (one_sub_mul_le_pow_one_sub hε d).trans hprob

/-- Under `IsWeakFITParams` and $\varepsilon \in (0, 1/2)$, from `.branch i r` the probability of
hitting `.fruit` at time $\ell_{i+1} - 1 - r$ is at least $1 - \ell_0 \varepsilon$. -/
theorem one_sub_ell_zero_mul_le_fitLaw_branch_hitFruit (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (i : Fin k) (r : Fin (ℓ i.succ - 1)) :
    1 - (ℓ 0 : ℝ) * ε ≤
      (fitLaw k ℓ ρ ε (.branch i r)).real
        {ω | fitHitFruit ω = ((ℓ i.succ - 1 - (r : ℕ) : ℕ) : WithTop ℕ)} := by
  have hcast : ((ℓ i.succ - 1 - (r : ℕ) : ℕ) : ℝ) ≤ (ℓ 0 : ℝ) :=
    Nat.cast_le.mpr (by have := hP.ell_succ_le i; omega)
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hcast hε.1.le) 1).trans
    (one_sub_mul_le_fitLaw_branch_hitFruit hP hε i r)

/-- Under `IsFITParams` and $\varepsilon \in (0, 1/2)$, from `.branch i r` the probability that
$T_z \ge \ell_0$ is at most $\ell_0 \varepsilon$. -/
theorem fitLaw_branch_le_fitHitFruit_le (hP : IsFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (i : Fin k) (r : Fin (ℓ i.succ - 1)) :
    (fitLaw k ℓ ρ ε (.branch i r)).real {ω | (ℓ 0 : WithTop ℕ) ≤ fitHitFruit ω} ≤
      (ℓ 0 : ℝ) * ε := by
  set d := ℓ i.succ - 1 - (r : ℕ)
  have hd_lt : d < ℓ 0 := by have := r.2; have := hP.2.2.1 i; omega
  set A : Set (ℕ → FITState k ℓ) := {ω | fitHitFruit ω = (d : WithTop ℕ)}
  set B : Set (ℕ → FITState k ℓ) := {ω | (ℓ 0 : WithTop ℕ) ≤ fitHitFruit ω}
  have hB : MeasurableSet B := measurableSet_Ici.preimage measurable_fitHitFruit
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun ω hωA hωB ↦ by
    rw [Set.mem_ofPred_eq] at hωA hωB; rw [hωA] at hωB
    exact hd_lt.not_ge (WithTop.coe_le_coe.mp hωB)
  have hu : fitLaw k ℓ ρ ε (.branch i r) (A ∪ B) ≤ 1 := prob_le_one
  rw [measure_union hdisj hB] at hu
  have hR := ENNReal.toReal_mono ENNReal.one_ne_top hu
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one,
    ← measureReal_def, ← measureReal_def] at hR
  linarith [one_sub_ell_zero_mul_le_fitLaw_branch_hitFruit hP.isWeakFITParams hε i r]

/-- Quantitative trunk upward fruit-hitting lower bound: starting at `.trunk j`, for every branch
$i$ the probability of hitting `.fruit` in exactly $\ell_0 - j + \ell_{i+1}$ steps is at least
$\rho_i (1 - (\ell_0 - j + \ell_{i+1})\varepsilon)$. -/
theorem mul_one_sub_mul_le_fitLaw_trunk_hitFruit (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (j : Fin (ℓ 0 + 1)) (i : Fin k) :
    ρ i * (1 - ((ℓ 0 - (j : ℕ) + ℓ i.succ : ℕ) : ℝ) * ε) ≤
      (fitLaw k ℓ ρ ε (.trunk j)).real
        {ω | fitHitFruit ω = ((ℓ 0 - (j : ℕ) + ℓ i.succ : ℕ) : WithTop ℕ)} := by
  set d₀ := ℓ 0 - (j : ℕ)
  set T := d₀ + ℓ i.succ
  have h1i : 1 ≤ ℓ i.succ := hP.one_le_ell i.succ
  let init : Fin T → FITState k ℓ := fun s ↦
    if hs0 : (s : ℕ) ≤ d₀ then .trunk ⟨(j : ℕ) + (s : ℕ), by have := j.2; omega⟩
    else .branch i ⟨(s : ℕ) - d₀ - 1, by have := s.2; omega⟩
  have hw0 : Fin.lastCases (motive := fun _ ↦ FITState k ℓ) .fruit init 0 = .trunk j := by
    have h0 : (0 : Fin (T + 1)) = (⟨0, by omega⟩ : Fin T).castSucc := rfl
    rw [h0, Fin.lastCases_castSucc]; simp [init]
  have havoid (s : Fin T) : init s ≠ .fruit := by by_cases hs0 : (s : ℕ) ≤ d₀ <;> simp [init, hs0]
  let s₀ : Fin T := ⟨d₀, by omega⟩
  have hstep_s₀ : fitMatrix k ℓ ρ ε (init s₀)
      (Fin.lastCases (motive := fun _ ↦ FITState k ℓ) .fruit init s₀.succ) = (1 - ε) * ρ i := by
    have hc : init s₀ = .trunk (Fin.last (ℓ 0)) := by
      simp only [init, s₀, le_rfl, ↓reduceDIte]; congr 1; ext; simp; have := j.2; omega
    rw [hc]
    rcases eq_or_lt_of_le h1i with hi1 | hi2
    · have hs : s₀.succ = Fin.last T := by ext; simp [s₀]; omega
      rw [hs, Fin.lastCases_last, fitMatrix_trunk_fruit, Fin.val_last, ite_eq_left rfl,
        sum_eq_single i]
      · rw [ite_eq_left hi1.symm]
      · exact fun i' _ hne ↦ ite_eq_right fun hi' ↦ hne (hP.injective_ell_succ (hi'.trans hi1))
      · exact fun h ↦ absurd (mem_univ i) h
    · have hs : s₀.succ = (⟨d₀ + 1, by omega⟩ : Fin T).castSucc := by ext; rfl
      rw [hs, Fin.lastCases_castSucc]
      have hd : init ⟨d₀ + 1, by omega⟩ = .branch i ⟨0, by omega⟩ := by
        dsimp only [init]; rw [dite_eq_right (by omega : ¬ d₀ + 1 ≤ d₀)]; congr 2; omega
      rw [hd, fitMatrix_trunk_branch, Fin.val_last, ite_eq_left ⟨rfl, rfl⟩]
  have hstep_other (s : Fin T) (hsne : s ≠ s₀) : fitMatrix k ℓ ρ ε (init s)
      (Fin.lastCases (motive := fun _ ↦ FITState k ℓ) .fruit init s.succ) = 1 - ε := by
    have hsval_ne : (s : ℕ) ≠ d₀ := fun h ↦ hsne (Fin.ext h)
    rcases lt_or_gt_of_ne hsval_ne with hslt | hsgt
    · have hs : s.succ = (⟨(s : ℕ) + 1, by omega⟩ : Fin T).castSucc := by ext; rfl
      rw [hs, Fin.lastCases_castSucc]
      have h1 : init s = .trunk ⟨(j : ℕ) + (s : ℕ), by have := j.2; omega⟩ :=
        dite_eq_left hslt.le
      have h2 : init ⟨(s : ℕ) + 1, by omega⟩ =
          .trunk ⟨(j : ℕ) + ((s : ℕ) + 1), by have := j.2; omega⟩ := dite_eq_left hslt
      rw [h1, h2, fitMatrix_trunk_trunk, ite_eq_right (by simp), ite_eq_left (by simp; omega)]
    · have h1 : init s = .branch i ⟨(s : ℕ) - d₀ - 1, by have := s.2; omega⟩ :=
        dite_eq_right (by omega)
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt s.2) with hsltT | hseqT
      · have hs : s.succ = (⟨(s : ℕ) + 1, hsltT⟩ : Fin T).castSucc := by ext; rfl
        rw [hs, Fin.lastCases_castSucc]
        have h2 : init ⟨(s : ℕ) + 1, hsltT⟩ = .branch i ⟨(s : ℕ) + 1 - d₀ - 1, by omega⟩ :=
          dite_eq_right (by omega : ¬ (s : ℕ) + 1 ≤ d₀)
        rw [h1, h2, fitMatrix_branch_branch, ite_eq_left rfl, ite_eq_left (by simp; omega)]
      · have hs : s.succ = Fin.last T := by ext; exact hseqT
        rw [hs, Fin.lastCases_last, h1, fitMatrix_branch_fruit, ite_eq_left (by simp; omega)]
  have hprod_val : (∏ s : Fin T, fitMatrix k ℓ ρ ε (init s)
      (Fin.lastCases (motive := fun _ ↦ FITState k ℓ) .fruit init s.succ)) = ρ i * (1 - ε) ^ T := by
    rw [← mul_prod_erase _ _ (mem_univ s₀), hstep_s₀,
      prod_congr rfl fun s hs ↦ hstep_other s (mem_erase.mp hs).1,
      prod_const, card_erase_of_mem (mem_univ s₀), card_fin]
    conv_rhs => rw [show T = (T - 1) + 1 by omega, pow_succ]
    ring
  have hprob := prod_le_fitLaw_real_hitFruit hP hε init havoid
  rw [hw0, hprod_val] at hprob
  exact (mul_le_mul_of_nonneg_left (one_sub_mul_le_pow_one_sub hε T) (hP.rho_nonneg i)).trans hprob

/-- Quantitative trunk upward fruit-hitting additive upper bound: under `IsWeakFITParams` and
$\varepsilon \in (0, 1/2)$, starting at `.trunk j`, the probability of hitting `.fruit` at time
$\ell_0 - j + \ell_{i+1}$ is at most $\rho_i + (2\ell_0 + 1)\varepsilon$. -/
theorem fitLaw_trunk_hitFruit_le_add_linear (hP : IsWeakFITParams k ℓ ρ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (j : Fin (ℓ 0 + 1)) (i : Fin k) :
    (fitLaw k ℓ ρ ε (.trunk j)).real
        {ω | fitHitFruit ω = ((ℓ 0 - (j : ℕ) + ℓ i.succ : ℕ) : WithTop ℕ)} ≤
      ρ i + (2 * (ℓ 0 : ℝ) + 1) * ε := by
  let A : Fin k → Set (ℕ → FITState k ℓ) :=
    fun i' ↦ {ω | fitHitFruit ω = ((ℓ 0 - (j : ℕ) + ℓ i'.succ : ℕ) : WithTop ℕ)}
  have hA_meas (i' : Fin k) : MeasurableSet (A i') :=
    (measurableSet_singleton _).preimage measurable_fitHitFruit
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin k)) : Set (Fin k)) A :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne
      (hP.injective_ell_succ (Nat.add_left_cancel (WithTop.coe_inj.mp (h1.symm.trans h2))))
  have hu : fitLaw k ℓ ρ ε (.trunk j) (⋃ i' ∈ (univ : Finset (Fin k)), A i') ≤ 1 := prob_le_one
  rw [measure_biUnion_finset hdisj (fun i' _ ↦ hA_meas i')] at hu
  have hsum_le1 := ENNReal.toReal_mono ENNReal.one_ne_top hu
  rw [ENNReal.toReal_sum fun i' _ ↦ measure_ne_top _ _, ENNReal.toReal_one] at hsum_le1
  change ∑ i' : Fin k, (fitLaw k ℓ ρ ε (.trunk j)).real (A i') ≤ 1 at hsum_le1
  rw [← add_sum_erase _ _ (mem_univ i)] at hsum_le1
  have hsr := hP.sum_rho; rw [← add_sum_erase _ _ (mem_univ i)] at hsr
  have hrest_ge : (1 - ρ i) * (1 - (2 * (ℓ 0 : ℝ) + 1) * ε) ≤
      ∑ i' ∈ univ.erase i, (fitLaw k ℓ ρ ε (.trunk j)).real (A i') := by
    rw [show 1 - ρ i = ∑ i' ∈ univ.erase i, ρ i' by linarith, sum_mul]
    refine sum_le_sum fun i' _ ↦ ?_
    have hcast : ((ℓ 0 - (j : ℕ) + ℓ i'.succ : ℕ) : ℝ) ≤ 2 * (ℓ 0 : ℝ) + 1 := by
      exact_mod_cast (show ℓ 0 - (j : ℕ) + ℓ i'.succ ≤ 2 * ℓ 0 + 1 by
        have := hP.ell_succ_le i'; omega)
    exact (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hcast hε.1.le) 1) (hP.rho_nonneg i')).trans
      (mul_one_sub_mul_le_fitLaw_trunk_hitFruit hP hε j i')
  have hlin_nn : 0 ≤ (2 * (ℓ 0 : ℝ) + 1) * ε := mul_nonneg (by positivity) hε.1.le
  nlinarith [hP.rho_pos i]

/-- Qualitative exact-time fruit-hitting bounds for strict FIT parameters: there exist $C_1 > 0$
and $\varepsilon_1 > 0$ such that for all $\varepsilon \in (0, \varepsilon_1)$, branch states hit
`.fruit` at their upward distance with probability $\ge 1 - C_1 \varepsilon$ (and satisfy
$\mathbb{P}_{y}(T_z \ge \ell_0) \le C_1 \varepsilon$), while trunk states hit `.fruit` via branch
$i$ at time $\ell_0 - j + \ell_{i+1}$ with probability in
$[\rho_i(1 - C_1 \varepsilon), \rho_i(1 + C_1 \varepsilon)]$. -/
theorem exists_const_eps_fitHitFruit_bounds (hP : IsFITParams k ℓ ρ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₁,
      (∀ (i : Fin k) (r : Fin (ℓ i.succ - 1)),
        1 - C₁ * ε ≤
          (fitLaw k ℓ ρ ε (.branch i r)).real
            {ω | fitHitFruit ω = ((ℓ i.succ - 1 - (r : ℕ) : ℕ) : WithTop ℕ)} ∧
        (fitLaw k ℓ ρ ε (.branch i r)).real {ω | (ℓ 0 : WithTop ℕ) ≤ fitHitFruit ω} ≤
          C₁ * ε) ∧
      (∀ (j : Fin (ℓ 0 + 1)) (i : Fin k),
        ρ i * (1 - C₁ * ε) ≤
          (fitLaw k ℓ ρ ε (.trunk j)).real
            {ω | fitHitFruit ω = ((ℓ 0 - (j : ℕ) + ℓ i.succ : ℕ) : WithTop ℕ)} ∧
        (fitLaw k ℓ ρ ε (.trunk j)).real
            {ω | fitHitFruit ω = ((ℓ 0 - (j : ℕ) + ℓ i.succ : ℕ) : WithTop ℕ)} ≤
          ρ i * (1 + C₁ * ε)) := by
  have hW := hP.isWeakFITParams
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hW.k_pos⟩, mem_univ _⟩
  let ρmin : ℝ := univ.inf' hne ρ
  have hρmin_pos : 0 < ρmin := (lt_inf'_iff hne).mpr fun i _ ↦ hW.rho_pos i
  have hρmin_le_one : ρmin ≤ 1 :=
    (inf'_le ρ (mem_univ ⟨0, hW.k_pos⟩)).trans (hW.isProbDist_rho.le_one _)
  let C₁ : ℝ := (2 * (ℓ 0 : ℝ) + 1) / ρmin
  have hC₁_pos : 0 < C₁ := by positivity
  have h2ℓ_le_C₁ : 2 * (ℓ 0 : ℝ) + 1 ≤ C₁ :=
    (le_div_iff₀ hρmin_pos).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (ℓ 0)])
  have hℓ_le_C₁ : (ℓ 0 : ℝ) ≤ C₁ := by linarith [Nat.cast_nonneg (α := ℝ) (ℓ 0)]
  refine ⟨C₁, hC₁_pos, 1 / 2, by norm_num, fun ε hε ↦ ⟨fun i r ↦ ⟨?_, ?_⟩, fun j i ↦ ⟨?_, ?_⟩⟩⟩
  · linarith [one_sub_ell_zero_mul_le_fitLaw_branch_hitFruit hW hε i r,
      mul_le_mul_of_nonneg_right hℓ_le_C₁ hε.1.le]
  · exact (fitLaw_branch_le_fitHitFruit_le hP hε i r).trans
      (mul_le_mul_of_nonneg_right hℓ_le_C₁ hε.1.le)
  · have hT_le : ((ℓ 0 - (j : ℕ) + ℓ i.succ : ℕ) : ℝ) ≤ C₁ :=
      (by exact_mod_cast (show ℓ 0 - (j : ℕ) + ℓ i.succ ≤ 2 * ℓ 0 + 1 by
        have := hW.ell_succ_le i; omega) :
        ((ℓ 0 - (j : ℕ) + ℓ i.succ : ℕ) : ℝ) ≤ 2 * (ℓ 0 : ℝ) + 1).trans h2ℓ_le_C₁
    exact (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hT_le hε.1.le) 1) (hW.rho_nonneg i)).trans
      (mul_one_sub_mul_le_fitLaw_trunk_hitFruit hW hε j i)
  · have hmul : (2 * (ℓ 0 : ℝ) + 1) * ε ≤ ρ i * C₁ * ε := by
      rw [show 2 * (ℓ 0 : ℝ) + 1 = ρmin * C₁ from (mul_div_cancel₀ _ hρmin_pos.ne').symm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (inf'_le ρ (mem_univ i)) hC₁_pos.le) hε.1.le
    linarith [fitLaw_trunk_hitFruit_le_add_linear hW hε j i]

end ExactHittingBounds

end Papers.arxiv_2509_23069
