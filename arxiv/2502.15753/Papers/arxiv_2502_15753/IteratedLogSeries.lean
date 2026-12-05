module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem M. Ponomarenko, "Generalization of
   Jamet's test for convergence of number series and its new modifications", arXiv:2502.15753
   (v1), https://arxiv.org/abs/2502.15753. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IteratedLog

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Iterated-Logarithm Comparison Infrastructure (`arXiv:2502.15753`)

Foundational predicates, iterated-logarithm products, admissible weight-function classes,
telescoping integral comparisons, ratio comparison criteria, and asymptotic logarithmic squeeze
lemmas used throughout the formalization of `arXiv:2502.15753v1`.

## Main declarations

* `Papers.arxiv_2502_15753.IsPosSeq`, `Papers.arxiv_2502_15753.IsStrictIncSeq`,
  `Papers.arxiv_2502_15753.IsUnboundedSeq`, `Papers.arxiv_2502_15753.IsNondecSeq`:
  sequence regularity predicates on `ℕ \ {0}` matching the paper's positive-index conventions.
* `Papers.arxiv_2502_15753.iterLogProd`: finite product $\prod_{i=0}^{k-1} \log^{(i)}(x)$
  representing $\prod_{i=0}^{k} \lambda_i(x)$ where $\lambda_0(x) = 1$ and
  $\lambda_{i+1}(x) = \mathrm{iteratedLog}\,i\,x$.
* `Papers.arxiv_2502_15753.IsClassPhi`, `Papers.arxiv_2502_15753.HasPhiUpperDeriv`,
  `Papers.arxiv_2502_15753.HasPhiLowerDeriv`: weight-function class $\Phi$ and
  discrete derivative-to-increment bounds repairing Section 2 convergence and divergence tests.
* `Papers.arxiv_2502_15753.summable_inv_iterLogProd_mul_rpow_of_hasPhiUpperDeriv`,
  `Papers.arxiv_2502_15753.not_summable_inv_iterLogProd_mul_rpow_of_hasPhiLowerDeriv`,
* `Papers.arxiv_2502_15753.summable_iteratedLog_bertrand_of_one_lt`,
  `Papers.arxiv_2502_15753.not_summable_iteratedLog_bertrand_of_le_one`: sharp convergence and
  divergence of the comparison series for general $\psi \in \Phi$ and $\psi = \mathrm{id}$.

## Source correspondence

* `aaaa.tex` (`arXiv:2502.15753v1`, lines 82–111,
  Section 2 `Definition 1`, lines 565–580).

## Formalization Notes

See `README.md#formalization-notes` for missing derivative-to-increment bounds on $\Phi$ in
Section 2.
-/

public section

noncomputable section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2502_15753

/-! ### Sequence predicates and iterated-logarithm products -/

/-- A sequence `χ : ℕ → ℝ` is positive definite on `ℕ \ {0}` (`∀ n ≥ 1, 0 < χ n`). -/
def IsPosSeq (χ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < χ n

/-- Definitional expansion of `IsPosSeq`. -/
theorem isPosSeq_def (χ : ℕ → ℝ) :
    IsPosSeq χ = ∀ n : ℕ, 1 ≤ n → 0 < χ n := by rfl

/-- Unfolding equivalence for `IsPosSeq`. -/
@[simp, grind =]
theorem isPosSeq_iff {χ : ℕ → ℝ} :
    IsPosSeq χ ↔ ∀ n : ℕ, 1 ≤ n → 0 < χ n := by rw [isPosSeq_def]

/-- A sequence `χ : ℕ → ℝ` is strictly increasing on `ℕ \ {0}` (`∀ n ≥ 1, χ n < χ (n + 1)`). -/
def IsStrictIncSeq (χ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → χ n < χ (n + 1)

/-- Definitional expansion of `IsStrictIncSeq`. -/
theorem isStrictIncSeq_def (χ : ℕ → ℝ) :
    IsStrictIncSeq χ = ∀ n : ℕ, 1 ≤ n → χ n < χ (n + 1) := by rfl

/-- Unfolding equivalence for `IsStrictIncSeq`. -/
@[simp, grind =]
theorem isStrictIncSeq_iff {χ : ℕ → ℝ} :
    IsStrictIncSeq χ ↔ ∀ n : ℕ, 1 ≤ n → χ n < χ (n + 1) := by rw [isStrictIncSeq_def]

/-- A sequence `χ : ℕ → ℝ` is unbounded on `ℕ \ {0}` (`∀ A, ∃ M ≥ 1, A ≤ |χ M|`). -/
def IsUnboundedSeq (χ : ℕ → ℝ) : Prop :=
  ∀ A : ℝ, ∃ M : ℕ, 1 ≤ M ∧ A ≤ |χ M|

/-- Definitional expansion of `IsUnboundedSeq`. -/
theorem isUnboundedSeq_def (χ : ℕ → ℝ) :
    IsUnboundedSeq χ = ∀ A : ℝ, ∃ M : ℕ, 1 ≤ M ∧ A ≤ |χ M| := by rfl

/-- Unfolding equivalence for `IsUnboundedSeq`. -/
@[simp, grind =]
theorem isUnboundedSeq_iff {χ : ℕ → ℝ} :
    IsUnboundedSeq χ ↔ ∀ A : ℝ, ∃ M : ℕ, 1 ≤ M ∧ A ≤ |χ M| := by rw [isUnboundedSeq_def]

/-- A sequence `χ : ℕ → ℝ` is non-decreasing on `ℕ \ {0}` (`∀ n ≥ 1, χ n ≤ χ (n + 1)`). -/
def IsNondecSeq (χ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → χ n ≤ χ (n + 1)

/-- Definitional expansion of `IsNondecSeq`. -/
theorem isNondecSeq_def (χ : ℕ → ℝ) :
    IsNondecSeq χ = ∀ n : ℕ, 1 ≤ n → χ n ≤ χ (n + 1) := by rfl

/-- Unfolding equivalence for `IsNondecSeq`. -/
@[simp, grind =]
theorem isNondecSeq_iff {χ : ℕ → ℝ} :
    IsNondecSeq χ ↔ ∀ n : ℕ, 1 ≤ n → χ n ≤ χ (n + 1) := by rw [isNondecSeq_def]

/-- A positive, strictly increasing, unbounded sequence diverges to `+∞`. -/
theorem tendsto_atTop_of_pos_inc_unbounded {χ : ℕ → ℝ}
    (hpos : IsPosSeq χ) (hinc : IsStrictIncSeq χ) (hub : IsUnboundedSeq χ) :
    Tendsto χ atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro A
  obtain ⟨M, hM1, hMA⟩ := hub A
  have hχM : A ≤ χ M := by
    rwa [abs_of_pos (hpos M hM1)] at hMA
  refine ⟨M, fun n hn ↦ hχM.trans ?_⟩
  induction hn with
  | refl => exact le_rfl
  | @step m hm ih => exact ih.trans (hinc m (hM1.trans hm)).le

/-- Product `∏ i ∈ Finset.range k, Real.iteratedLog i x`, representing `∏_{i=0}^k λ_i(x)`
where `λ_0(x) = 1` and `λ_{i+1}(x) = Real.iteratedLog i x`. -/
def iterLogProd (k : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.range k, Real.iteratedLog i x

/-- Definitional expansion of `iterLogProd`. -/
theorem iterLogProd_def (k : ℕ) (x : ℝ) :
    iterLogProd k x = ∏ i ∈ Finset.range k, Real.iteratedLog i x := by rfl

/-- Empty product `iterLogProd 0 x = 1`. -/
@[simp, grind =]
theorem iterLogProd_zero (x : ℝ) : iterLogProd 0 x = 1 := by
  simp [iterLogProd]

/-- Recursive factorization `iterLogProd (k + 1) x = iterLogProd k x * Real.iteratedLog k x`. -/
theorem iterLogProd_succ (k : ℕ) (x : ℝ) :
    iterLogProd (k + 1) x = iterLogProd k x * Real.iteratedLog k x := by
  rw [iterLogProd_def, Finset.prod_range_succ, iterLogProd_def]

/-- Order-one product `iterLogProd 1 x = x`. -/
@[simp, grind =]
theorem iterLogProd_one (x : ℝ) : iterLogProd 1 x = x := by
  simp [iterLogProd_succ]

/-- Positivity of `iterLogProd k x` when `Real.iteratedExp k 0 < x`. -/
theorem iterLogProd_pos (k : ℕ) {x : ℝ} (hx : Real.iteratedExp k 0 < x) :
    0 < iterLogProd k x := by
  rw [iterLogProd_def]
  refine Finset.prod_pos fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  exact Real.iteratedLog_pos_of_iteratedExp_lt hi.le hx

/-- Lower bound `1 ≤ iterLogProd k x` when `Real.iteratedExp k 1 ≤ x`. -/
theorem one_le_iterLogProd (k : ℕ) {x : ℝ} (hx : Real.iteratedExp k 1 ≤ x) :
    1 ≤ iterLogProd k x := by
  rw [iterLogProd_def]
  refine Finset.one_le_prod₀ fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  exact Real.one_le_iteratedLog hi.le hx

/-- Monotonicity of `iterLogProd k` on `(Real.iteratedExp k 0, ∞)`. -/
theorem monotoneOn_iterLogProd (k : ℕ) :
    MonotoneOn (iterLogProd k) (Set.Ioi (Real.iteratedExp k 0)) := by
  intro x hx y hy hxy
  rw [iterLogProd_def, iterLogProd_def]
  refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · rw [Finset.mem_range] at hi
    exact (Real.iteratedLog_pos_of_iteratedExp_lt hi.le hx).le
  · rw [Finset.mem_range] at hi
    exact Real.monotoneOn_iteratedLog i
      ((Real.iteratedExp_le_of_le hi.le 0).trans_lt hx)
      ((Real.iteratedExp_le_of_le hi.le 0).trans_lt hy) hxy

/-- Derivative of `Real.iteratedLog k` at any `x > Real.iteratedExp k 0`, valid for all `k : ℕ`. -/
theorem hasDerivAt_iteratedLog_all (k : ℕ) {x : ℝ} (hx : Real.iteratedExp k 0 < x) :
    HasDerivAt (Real.iteratedLog k) (iterLogProd k x)⁻¹ x := by
  cases k with
  | zero =>
    have heq : Real.iteratedLog 0 = id := funext Real.iteratedLog_zero
    rw [heq, iterLogProd_zero, inv_one]
    exact hasDerivAt_id x
  | succ m =>
    have hx' : Real.iteratedExp m 0 < x :=
      (Real.iteratedExp_lt_iteratedExp_succ m 0).trans hx
    have hd := Real.hasDerivAt_iteratedLog m hx'
    have hprod : (∏ i ∈ Finset.range (m + 1), (Real.iteratedLog i x)⁻¹) =
        (iterLogProd (m + 1) x)⁻¹ := by
      rw [iterLogProd_def, Finset.prod_inv_distrib]
    rwa [hprod] at hd

/-- Continuity of `Real.iteratedLog k` on `(Real.iteratedExp k 0, ∞)`. -/
theorem continuousOn_iteratedLog_Ioi (k : ℕ) :
    ContinuousOn (Real.iteratedLog k) (Set.Ioi (Real.iteratedExp k 0)) :=
  (Real.contDiffOn_iteratedLog (n := 0) k).continuousOn

/-- Continuity of `iterLogProd k` on `(Real.iteratedExp k 0, ∞)`. -/
theorem continuousOn_iterLogProd (k : ℕ) :
    ContinuousOn (iterLogProd k) (Set.Ioi (Real.iteratedExp k 0)) := by
  induction k with
  | zero => simpa only [funext iterLogProd_zero] using continuousOn_const
  | succ m ih =>
    have heq : iterLogProd (m + 1) = fun x ↦ iterLogProd m x * Real.iteratedLog m x :=
      funext (iterLogProd_succ m)
    rw [heq]
    have hsub : Set.Ioi (Real.iteratedExp (m + 1) 0) ⊆ Set.Ioi (Real.iteratedExp m 0) :=
      fun _ hx ↦ (Real.iteratedExp_lt_iteratedExp_succ m 0).trans hx
    exact (ih.mono hsub).mul ((continuousOn_iteratedLog_Ioi m).mono hsub)

/-! ### Weight-function class `Φ` and repaired derivative-to-increment conditions -/

/-- A function `ψ : ℝ → ℝ` belongs to class `Φ` if there exists `σ > 0` such that on `[σ, ∞)`,
`ψ` is positive, continuously differentiable with strictly positive derivative, and diverges to
`+∞`. -/
def IsClassPhi (ψ : ℝ → ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ (∀ x ≥ σ, 0 < ψ x) ∧ DifferentiableOn ℝ ψ (Set.Ici σ) ∧
    ContinuousOn (derivWithin ψ (Set.Ici σ)) (Set.Ici σ) ∧
    (∀ x ≥ σ, 0 < derivWithin ψ (Set.Ici σ) x) ∧ Tendsto ψ atTop atTop

/-- Definitional expansion of `IsClassPhi`. -/
theorem isClassPhi_def (ψ : ℝ → ℝ) :
    IsClassPhi ψ =
      (∃ σ : ℝ, 0 < σ ∧ (∀ x ≥ σ, 0 < ψ x) ∧ DifferentiableOn ℝ ψ (Set.Ici σ) ∧
        ContinuousOn (derivWithin ψ (Set.Ici σ)) (Set.Ici σ) ∧
        (∀ x ≥ σ, 0 < derivWithin ψ (Set.Ici σ) x) ∧ Tendsto ψ atTop atTop) := by rfl

/-- Convenient constructor for `IsClassPhi` from global/tail `HasDerivAt` data. -/
theorem IsClassPhi.of_deriv {ψ : ℝ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hpos : ∀ x ≥ σ, 0 < ψ x) (hdiff : ∀ x ≥ σ, DifferentiableAt ℝ ψ x)
    (hcont : ContinuousOn (deriv ψ) (Set.Ici σ))
    (hdpos : ∀ x ≥ σ, 0 < deriv ψ x) (htop : Tendsto ψ atTop atTop) :
    IsClassPhi ψ := by
  refine ⟨σ, hσ, hpos, fun x hx ↦ (hdiff x hx).differentiableWithinAt, ?_, ?_, htop⟩
  · refine hcont.congr fun x hx ↦ ?_
    exact (hdiff x hx).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici σ x hx)
  · intro x hx
    rw [(hdiff x hx).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici σ x hx)]
    exact hdpos x hx

/-- On `(σ, ∞)` for a witness `σ` of `IsClassPhi ψ`, `ψ` is differentiable with positive
derivative and strictly monotone on `[σ, ∞)`. -/
theorem IsClassPhi.exists_tail_deriv {ψ : ℝ → ℝ} (hψ : IsClassPhi ψ) :
    ∃ σ : ℝ, 0 < σ ∧ (∀ x ≥ σ, 0 < ψ x) ∧ StrictMonoOn ψ (Set.Ici σ) ∧
      (∀ x > σ, HasDerivAt ψ (deriv ψ x) x ∧ 0 < deriv ψ x) ∧ Tendsto ψ atTop atTop := by
  rcases hψ with ⟨σ, hσ, hpos, hdiff, _, hdpos, htop⟩
  have hderiv : ∀ x > σ, HasDerivAt ψ (deriv ψ x) x ∧ 0 < deriv ψ x := by
    intro x hx
    have hnhds : Set.Ici σ ∈ 𝓝 x := mem_of_superset (Ioi_mem_nhds hx) Set.Ioi_subset_Ici_self
    have hd_within := (hdiff x hx.le).hasDerivWithinAt
    have hd_at : HasDerivAt ψ (derivWithin ψ (Set.Ici σ) x) x := hd_within.hasDerivAt hnhds
    have hdeq : derivWithin ψ (Set.Ici σ) x = deriv ψ x := hd_at.deriv.symm
    exact ⟨hdeq ▸ hd_at, hdeq ▸ hdpos x hx.le⟩
  have hstrict : StrictMonoOn ψ (Set.Ici σ) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici σ) hdiff.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    exact (hderiv x hx).2
  exact ⟨σ, hσ, hpos, hstrict, hderiv, htop⟩

/-- Upper derivative-to-increment regularity for `ψ ∈ Φ`: eventually `ψ'(n+1) ≤ C (ψ(n+1) - ψ(n))`
for some `C > 0`. Needed for Section 2 convergence tests. -/
def HasPhiUpperDeriv (ψ : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, deriv ψ (n + 1) ≤ C * (ψ (n + 1) - ψ n)

/-- Definitional expansion of `HasPhiUpperDeriv`. -/
theorem hasPhiUpperDeriv_def (ψ : ℝ → ℝ) :
    HasPhiUpperDeriv ψ =
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, deriv ψ (n + 1) ≤ C * (ψ (n + 1) - ψ n)) := by rfl

/-- Lower derivative-to-increment regularity for `ψ ∈ Φ`: eventually `c (ψ(n+1) - ψ(n)) ≤ ψ'(n)`
for some `c > 0`. Needed for Section 2 divergence tests. -/
def HasPhiLowerDeriv (ψ : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (ψ (n + 1) - ψ n) ≤ deriv ψ n

/-- Definitional expansion of `HasPhiLowerDeriv`. -/
theorem hasPhiLowerDeriv_def (ψ : ℝ → ℝ) :
    HasPhiLowerDeriv ψ =
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (ψ (n + 1) - ψ n) ≤ deriv ψ n) := by rfl

/-- The identity map belongs to class `Φ`. -/
theorem isClassPhi_id : IsClassPhi id :=
  IsClassPhi.of_deriv one_pos (fun _ hx ↦ by simpa using lt_of_lt_of_le one_pos hx)
    (fun _ _ ↦ differentiableAt_id) (by simpa using continuousOn_const)
    (fun _ _ ↦ by simp) tendsto_id

/-- The identity map satisfies `HasPhiUpperDeriv`. -/
theorem hasPhiUpperDeriv_id : HasPhiUpperDeriv id := by
  refine ⟨1, one_pos, Eventually.of_forall fun n ↦ ?_⟩
  simp

/-- The identity map satisfies `HasPhiLowerDeriv`. -/
theorem hasPhiLowerDeriv_id : HasPhiLowerDeriv id := by
  refine ⟨1, one_pos, Eventually.of_forall fun n ↦ ?_⟩
  simp

private lemma IsClassPhi.mvt_unit_step {ψ : ℝ → ℝ} (hψ : IsClassPhi ψ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ n : ℕ, σ < n →
      ∃ ξ ∈ Set.Ioo (n : ℝ) (n + 1), ψ (n + 1) - ψ n = deriv ψ ξ := by
  obtain ⟨σ, hσ, _, _, hderiv, _⟩ := hψ.exists_tail_deriv
  refine ⟨σ, hσ, fun n hn ↦ ?_⟩
  have hcont : ContinuousOn ψ (Set.Icc (n : ℝ) (n + 1)) := fun x hx ↦
    (hderiv x (hn.trans_le hx.1)).1.continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (n : ℝ) (n + 1), HasDerivAt ψ (deriv ψ x) x :=
    fun x hx ↦ (hderiv x (hn.trans hx.1)).1
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_hasDerivAt_eq_slope ψ (deriv ψ) (by linarith : (n : ℝ) < n + 1) hcont hdiff
  refine ⟨ξ, hξ, ?_⟩
  have h1 : ((n + 1 : ℝ) - n) = 1 := by ring
  rw [hslope, h1, div_one]

/-- Any `ψ ∈ Φ` whose derivative is eventually antitone on `[σ₀, ∞)` satisfies both
`HasPhiUpperDeriv` and `HasPhiLowerDeriv` with constant `1`. -/
theorem IsClassPhi.hasPhiDerivs_of_antitoneOn {ψ : ℝ → ℝ} (hψ : IsClassPhi ψ)
    {σ₀ : ℝ} (hanti : AntitoneOn (deriv ψ) (Set.Ici σ₀)) :
    HasPhiUpperDeriv ψ ∧ HasPhiLowerDeriv ψ := by
  obtain ⟨σ, _, hmvt⟩ := hψ.mvt_unit_step
  obtain ⟨N, hN⟩ : ∃ N : ℕ, max σ σ₀ < N := exists_nat_gt (max σ σ₀)
  have hbounds : ∀ n ≥ N,
      deriv ψ (n + 1) ≤ ψ (n + 1) - ψ n ∧ ψ (n + 1) - ψ n ≤ deriv ψ n := by
    intro n hn
    have hn_gt : max σ σ₀ < n := hN.trans_le (by exact_mod_cast hn)
    have hσ₀n : σ₀ ≤ n := ((le_max_right σ σ₀).trans_lt hn_gt).le
    obtain ⟨ξ, hξ, hdiff_eq⟩ := hmvt n ((le_max_left σ σ₀).trans_lt hn_gt)
    have hlo : deriv ψ (n + 1) ≤ deriv ψ ξ :=
      hanti (hσ₀n.trans hξ.1.le) (hσ₀n.trans (by linarith : (n : ℝ) ≤ n + 1)) hξ.2.le
    have hhi : deriv ψ ξ ≤ deriv ψ n :=
      hanti hσ₀n (hσ₀n.trans hξ.1.le) hξ.1.le
    exact ⟨hdiff_eq ▸ hlo, hdiff_eq ▸ hhi⟩
  refine ⟨⟨1, one_pos, ?_⟩, ⟨1, one_pos, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    simpa [Nat.cast_add, Nat.cast_one] using (hbounds n hn).1
  · filter_upwards [eventually_ge_atTop N] with n hn
    simpa [Nat.cast_add, Nat.cast_one] using (hbounds n hn).2

/-- Any `ψ ∈ Φ` whose derivative is eventually monotone on `[σ₀, ∞)` and satisfies
`deriv ψ (n + 1) ≤ K * deriv ψ n` eventually satisfies `HasPhiUpperDeriv` and `HasPhiLowerDeriv`. -/
theorem IsClassPhi.hasPhiDerivs_of_monotoneOn {ψ : ℝ → ℝ} (hψ : IsClassPhi ψ)
    {σ₀ K : ℝ} (hK : 0 < K) (hmono : MonotoneOn (deriv ψ) (Set.Ici σ₀))
    (hstep : ∀ᶠ n : ℕ in atTop, deriv ψ (n + 1) ≤ K * deriv ψ n) :
    HasPhiUpperDeriv ψ ∧ HasPhiLowerDeriv ψ := by
  obtain ⟨σ, _, hmvt⟩ := hψ.mvt_unit_step
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hstep
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, max σ σ₀ < N₁ := exists_nat_gt (max σ σ₀)
  let N := max N₀ N₁
  have hbounds : ∀ n ≥ N,
      deriv ψ n ≤ ψ (n + 1) - ψ n ∧ ψ (n + 1) - ψ n ≤ deriv ψ (n + 1) := by
    intro n hn
    have hn_gt : max σ σ₀ < n := hN₁.trans_le (by exact_mod_cast (le_max_right N₀ N₁).trans hn)
    have hσ₀n : σ₀ ≤ n := ((le_max_right σ σ₀).trans_lt hn_gt).le
    obtain ⟨ξ, hξ, hdiff_eq⟩ := hmvt n ((le_max_left σ σ₀).trans_lt hn_gt)
    have hlo : deriv ψ n ≤ deriv ψ ξ := hmono hσ₀n (hσ₀n.trans hξ.1.le) hξ.1.le
    have hhi : deriv ψ ξ ≤ deriv ψ (n + 1) :=
      hmono (hσ₀n.trans hξ.1.le) (hσ₀n.trans (by linarith)) hξ.2.le
    exact ⟨hdiff_eq ▸ hlo, hdiff_eq ▸ hhi⟩
  refine ⟨⟨K, hK, ?_⟩, ⟨K⁻¹, inv_pos.mpr hK, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    have h1 := hN₀ n ((le_max_left N₀ N₁).trans hn)
    have h2 := (hbounds n hn).1
    have hle : K * deriv ψ n ≤ K * (ψ (n + 1) - ψ n) := mul_le_mul_of_nonneg_left h2 hK.le
    simpa only [Nat.cast_add, Nat.cast_one] using h1.trans hle
  · filter_upwards [eventually_ge_atTop N] with n hn
    have h1 := hN₀ n ((le_max_left N₀ N₁).trans hn)
    have h2 := (hbounds n hn).2
    have hle : K⁻¹ * (ψ (n + 1) - ψ n) ≤ K⁻¹ * deriv ψ (n + 1) :=
      mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hK.le)
    have hle2 : K⁻¹ * deriv ψ (n + 1) ≤ deriv ψ n := by
      rw [inv_mul_le_iff₀ hK]
      exact h1
    simpa only [Nat.cast_add, Nat.cast_one] using hle.trans hle2

/-! ### Telescoping integral comparison for iterated-logarithm series -/

/-- Convergence of the `ψ`-weighted iterated-logarithm Bertrand comparison series for `δ > 0`
under `IsClassPhi ψ` and `HasPhiUpperDeriv ψ`. -/
theorem summable_inv_iterLogProd_mul_rpow_of_hasPhiUpperDeriv {ψ : ℝ → ℝ}
    (hψ : IsClassPhi ψ) (hup : HasPhiUpperDeriv ψ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ ↦
      deriv ψ n / (iterLogProd k (ψ n) * (Real.iteratedLog k (ψ n)) ^ (1 + δ))) := by
  obtain ⟨σ, _, _, hstrict, hderiv, htop⟩ := hψ.exists_tail_deriv
  rcases hup with ⟨C, hC, hCev⟩
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp ((htop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (Real.iteratedExp k 1 + 1))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hCev
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℕ, σ < N₃ := exists_nat_gt σ
  let N : ℕ := max (max N₁ N₂) N₃
  rw [← _root_.summable_nat_add_iff (N + 1)]
  let f : ℝ → ℝ := fun u ↦ (iterLogProd k u * (Real.iteratedLog k u) ^ (1 + δ))⁻¹
  let g : ℝ → ℝ := fun u ↦ -(δ⁻¹) * (Real.iteratedLog k u) ^ (-δ)
  have hN1_le (m : ℕ) : N₁ ≤ m + N :=
    (le_max_left N₁ N₂).trans ((le_max_left _ N₃).trans (Nat.le_add_left N m))
  have hN2_le (m : ℕ) : N₂ ≤ m + N :=
    (le_max_right N₁ N₂).trans ((le_max_left _ N₃).trans (Nat.le_add_left N m))
  have hN3_le (m : ℕ) : N₃ ≤ m + N := (le_max_right _ N₃).trans (Nat.le_add_left N m)
  have hψ_ge (m : ℕ) : Real.iteratedExp k 1 ≤ ψ ((m + N : ℕ) : ℝ) := by
    have h := hN₁ (m + N) (hN1_le m)
    dsimp at h
    linarith
  have hσ_lt (m : ℕ) : σ < ((m + N : ℕ) : ℝ) := hN₃.trans_le (by exact_mod_cast hN3_le m)
  have hf_cont : ContinuousOn f (Set.Ioi (Real.iteratedExp k 0)) := by
    refine ((continuousOn_iterLogProd k).mul ?_).inv₀ fun u hu ↦ ?_
    · refine (continuousOn_iteratedLog_Ioi k).rpow continuousOn_const fun u hu ↦ ?_
      exact Or.inl (Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hu).ne'
    · have hp1 := iterLogProd_pos k hu
      have hp2 := Real.rpow_pos_of_pos (Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hu) (1 + δ)
      exact mul_ne_zero hp1.ne' hp2.ne'
  have hf_anti : AntitoneOn f (Set.Ioi (Real.iteratedExp k 0)) := by
    intro x hx y hy hxy
    have hpx := iterLogProd_pos k hx
    have hwx := Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hx
    have hle1 := monotoneOn_iterLogProd k hx hy hxy
    have hle2 : (Real.iteratedLog k x) ^ (1 + δ) ≤ (Real.iteratedLog k y) ^ (1 + δ) :=
      Real.rpow_le_rpow hwx.le (Real.monotoneOn_iteratedLog k hx hy hxy) (by linarith)
    exact inv_anti₀ (mul_pos hpx (Real.rpow_pos_of_pos hwx (1 + δ)))
      (mul_le_mul hle1 hle2 (Real.rpow_nonneg hwx.le _) (hpx.le.trans hle1))
  have hg_deriv : ∀ u ∈ Set.Ioi (Real.iteratedExp k 0), HasDerivAt g (f u) u := by
    intro u hu
    have hwu : 0 < Real.iteratedLog k u := Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hu
    have h1 := hasDerivAt_iteratedLog_all k hu
    have h2 : HasDerivAt (fun t ↦ (Real.iteratedLog k t) ^ (-δ))
        ((iterLogProd k u)⁻¹ * (-δ) * (Real.iteratedLog k u) ^ (-δ - 1)) u :=
      h1.rpow_const (Or.inl hwu.ne')
    have h3 := h2.const_mul (-(δ⁻¹))
    convert h3 using 1
    simp only [f]
    have hpow : (Real.iteratedLog k u) ^ (-δ - 1) = ((Real.iteratedLog k u) ^ (1 + δ))⁻¹ := by
      rw [← Real.rpow_neg hwu.le]
      congr 1
      ring
    rw [hpow, mul_inv]
    field_simp [hδ.ne']
  have hterm_nn (m : ℕ) :
      0 ≤ deriv ψ (m + (N + 1) : ℕ) * f (ψ (m + (N + 1) : ℕ)) := by
    have hσ1 : σ < ((m + (N + 1) : ℕ) : ℝ) := (hσ_lt m).trans (by exact_mod_cast Nat.lt_succ_self _)
    have hd_pos := (hderiv _ hσ1).2
    have hψ_lt : ψ ((m + N : ℕ) : ℝ) ≤ ψ ((m + (N + 1) : ℕ) : ℝ) :=
      hstrict.monotoneOn (hσ_lt m).le hσ1.le (by exact_mod_cast Nat.le_succ _)
    have hxp : Real.iteratedExp k 0 < ψ ((m + (N + 1) : ℕ) : ℝ) :=
      ((Real.iteratedExp_zero_lt_one k).trans_le (hψ_ge m)).trans_le hψ_lt
    have hf_pos : 0 < f (ψ ((m + (N + 1) : ℕ) : ℝ)) :=
      inv_pos.mpr (mul_pos (iterLogProd_pos k hxp)
        (Real.rpow_pos_of_pos (Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hxp) _))
    exact mul_nonneg hd_pos.le hf_pos.le
  have hstep (m : ℕ) :
      deriv ψ (m + (N + 1) : ℕ) * f (ψ (m + (N + 1) : ℕ)) ≤
        C * ((-g (ψ (m + N : ℕ))) - (-g (ψ (m + 1 + N : ℕ)))) := by
    have hcast : ((m + (N + 1) : ℕ) : ℝ) = ((m + N : ℕ) : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((m + 1 + N : ℕ) : ℝ) = ((m + N : ℕ) : ℝ) + 1 := by push_cast; ring
    have hle_psi : ψ ((m + N : ℕ) : ℝ) ≤ ψ ((m + N : ℕ) + 1) :=
      hstrict.monotoneOn (hσ_lt m).le ((hσ_lt m).le.trans (by linarith)) (by linarith)
    have hsub : Set.uIcc (ψ ((m + N : ℕ) : ℝ)) (ψ ((m + N : ℕ) + 1)) ⊆
        Set.Ioi (Real.iteratedExp k 0) := by
      rw [Set.uIcc_of_le hle_psi]
      intro u hu
      exact ((Real.iteratedExp_zero_lt_one k).trans_le (hψ_ge m)).trans_le hu.1
    have hint : IntervalIntegrable f MeasureTheory.volume
        (ψ ((m + N : ℕ) : ℝ)) (ψ ((m + N : ℕ) + 1)) :=
      (hf_cont.mono hsub).intervalIntegrable
    have hftc : ∫ u in ψ ((m + N : ℕ) : ℝ)..ψ ((m + N : ℕ) + 1), f u =
        g (ψ ((m + N : ℕ) + 1)) - g (ψ ((m + N : ℕ) : ℝ)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ hg_deriv u (hsub hu)) hint
    have hmono_int : (ψ ((m + N : ℕ) + 1) - ψ ((m + N : ℕ) : ℝ)) * f (ψ ((m + N : ℕ) + 1)) ≤
        ∫ u in ψ ((m + N : ℕ) : ℝ)..ψ ((m + N : ℕ) + 1), f u := by
      have hconst := intervalIntegral.integral_const (a := ψ ((m + N : ℕ) : ℝ))
        (b := ψ ((m + N : ℕ) + 1)) (f (ψ ((m + N : ℕ) + 1)))
      rw [smul_eq_mul] at hconst
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hle_psi intervalIntegrable_const hint fun u hu ↦ ?_
      exact hf_anti (hsub (Set.Icc_subset_uIcc hu)) (hsub Set.right_mem_uIcc) hu.2
    have hderiv_le :
        deriv ψ ((m + N : ℕ) + 1) ≤ C * (ψ ((m + N : ℕ) + 1) - ψ ((m + N : ℕ) : ℝ)) := by
      simpa [Nat.cast_add] using hN₂ (m + N) (hN2_le m)
    have hf_pos : 0 ≤ f (ψ ((m + N : ℕ) + 1)) := by
      rw [← hcast]
      have hxp : Real.iteratedExp k 0 < ψ ((m + (N + 1) : ℕ) : ℝ) :=
        ((Real.iteratedExp_zero_lt_one k).trans_le (hψ_ge m)).trans_le (hcast ▸ hle_psi)
      exact (inv_pos.mpr (mul_pos (iterLogProd_pos k hxp)
        (Real.rpow_pos_of_pos (Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hxp) _))).le
    rw [hcast, hcast2]
    calc
      deriv ψ ((m + N : ℕ) + 1) * f (ψ ((m + N : ℕ) + 1))
        ≤ (C * (ψ ((m + N : ℕ) + 1) - ψ ((m + N : ℕ) : ℝ))) * f (ψ ((m + N : ℕ) + 1)) :=
          mul_le_mul_of_nonneg_right hderiv_le hf_pos
      _ = C * ((ψ ((m + N : ℕ) + 1) - ψ ((m + N : ℕ) : ℝ)) * f (ψ ((m + N : ℕ) + 1))) := by ring
      _ ≤ C * (g (ψ ((m + N : ℕ) + 1)) - g (ψ ((m + N : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hmono_int.trans_eq hftc) hC.le
      _ = C * ((-g (ψ ((m + N : ℕ) : ℝ))) - (-g (ψ ((m + N : ℕ) + 1)))) := by ring
  have hsum_le (M : ℕ) :
      ∑ m ∈ Finset.range M, deriv ψ (m + (N + 1) : ℕ) * f (ψ (m + (N + 1) : ℕ)) ≤
        C * (-g (ψ (N : ℝ))) := by
    calc
      ∑ m ∈ Finset.range M, deriv ψ (m + (N + 1) : ℕ) * f (ψ (m + (N + 1) : ℕ))
        ≤ ∑ m ∈ Finset.range M, C * ((-g (ψ (m + N : ℕ))) - (-g (ψ (m + 1 + N : ℕ)))) :=
          Finset.sum_le_sum fun m _ ↦ hstep m
      _ = C * ∑ m ∈ Finset.range M, ((-g (ψ (m + N : ℕ))) - (-g (ψ (m + 1 + N : ℕ)))) := by
          rw [Finset.mul_sum]
      _ = C * ((-g (ψ ((0 + N : ℕ) : ℝ))) - (-g (ψ ((M + N : ℕ) : ℝ)))) := by
          rw [Finset.sum_range_sub' (fun m ↦ -g (ψ ((m + N : ℕ) : ℝ))) M]
      _ ≤ C * (-g (ψ (N : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ hC.le
          have hg_nonneg : 0 ≤ -g (ψ ((M + N : ℕ) : ℝ)) := by
            simp only [g, neg_mul, neg_neg]
            exact mul_nonneg (inv_nonneg.mpr hδ.le)
              (Real.rpow_nonneg (Real.iteratedLog_pos_of_iteratedExp_lt le_rfl
                ((Real.iteratedExp_zero_lt_one k).trans_le (hψ_ge M))).le _)
          simp only [zero_add]
          linarith
  simpa only [f, div_eq_mul_inv] using summable_of_sum_range_le hterm_nn hsum_le

/-- Divergence of the `ψ`-weighted iterated-logarithm comparison series for `p ≤ 1` under
`IsClassPhi ψ` and `HasPhiLowerDeriv ψ`. -/
theorem not_summable_inv_iterLogProd_mul_rpow_of_hasPhiLowerDeriv {ψ : ℝ → ℝ}
    (hψ : IsClassPhi ψ) (hlow : HasPhiLowerDeriv ψ) (k : ℕ) {p : ℝ} (hp : p ≤ 1) :
    ¬ Summable (fun n : ℕ ↦
      deriv ψ n / (iterLogProd k (ψ n) * (Real.iteratedLog k (ψ n)) ^ p)) := by
  obtain ⟨σ, _, _, hstrict, _, htop⟩ := hψ.exists_tail_deriv
  rcases hlow with ⟨c, hc, hcev⟩
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp ((htop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (Real.iteratedExp (k + 1) 0 + 1))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hcev
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℕ, σ < N₃ := exists_nat_gt σ
  let N : ℕ := max (max N₁ N₂) N₃
  intro hs
  have hsN : Summable (fun m : ℕ ↦
      deriv ψ ((m + N : ℕ) : ℝ) /
        (iterLogProd k (ψ ((m + N : ℕ) : ℝ)) * (Real.iteratedLog k (ψ ((m + N : ℕ) : ℝ))) ^ p)) :=
    (_root_.summable_nat_add_iff N).mpr hs
  let f₀ : ℝ → ℝ := fun u ↦ (iterLogProd (k + 1) u)⁻¹
  have hN1_le (m : ℕ) : N₁ ≤ m + N :=
    (le_max_left N₁ N₂).trans ((le_max_left _ N₃).trans (Nat.le_add_left N m))
  have hN2_le (m : ℕ) : N₂ ≤ m + N :=
    (le_max_right N₁ N₂).trans ((le_max_left _ N₃).trans (Nat.le_add_left N m))
  have hN3_le (m : ℕ) : N₃ ≤ m + N := (le_max_right _ N₃).trans (Nat.le_add_left N m)
  have hψ_gt (m : ℕ) : Real.iteratedExp (k + 1) 0 < ψ ((m + N : ℕ) : ℝ) := by
    have h : Real.iteratedExp (k + 1) 0 + 1 ≤ ψ ((m + N : ℕ) : ℝ) := hN₁ (m + N) (hN1_le m)
    linarith
  have hσ_lt (m : ℕ) : σ < ((m + N : ℕ) : ℝ) := hN₃.trans_le (by exact_mod_cast hN3_le m)
  have hf_cont : ContinuousOn f₀ (Set.Ioi (Real.iteratedExp (k + 1) 0)) :=
    (continuousOn_iterLogProd (k + 1)).inv₀ fun u hu ↦ (iterLogProd_pos (k + 1) hu).ne'
  have hf_anti : AntitoneOn f₀ (Set.Ioi (Real.iteratedExp (k + 1) 0)) := fun x hx y hy hxy ↦
    inv_anti₀ (iterLogProd_pos (k + 1) hx) (monotoneOn_iterLogProd (k + 1) hx hy hxy)
  have hstep (m : ℕ) :
      c * (Real.iteratedLog (k + 1) (ψ ((m + 1 + N : ℕ) : ℝ)) -
        Real.iteratedLog (k + 1) (ψ ((m + N : ℕ) : ℝ))) ≤
        deriv ψ ((m + N : ℕ) : ℝ) /
          (iterLogProd k (ψ ((m + N : ℕ) : ℝ)) *
            (Real.iteratedLog k (ψ ((m + N : ℕ) : ℝ))) ^ p) := by
    have hcast : ((m + 1 + N : ℕ) : ℝ) = ((m + N : ℕ) : ℝ) + 1 := by push_cast; ring
    have hle_psi : ψ ((m + N : ℕ) : ℝ) ≤ ψ ((m + N : ℕ) + 1) :=
      hstrict.monotoneOn (hσ_lt m).le ((hσ_lt m).le.trans (by linarith)) (by linarith)
    have hsub : Set.uIcc (ψ ((m + N : ℕ) : ℝ)) (ψ ((m + N : ℕ) + 1)) ⊆
        Set.Ioi (Real.iteratedExp (k + 1) 0) := by
      rw [Set.uIcc_of_le hle_psi]
      intro u hu
      exact (hψ_gt m).trans_le hu.1
    have hint : IntervalIntegrable f₀ MeasureTheory.volume
        (ψ ((m + N : ℕ) : ℝ)) (ψ ((m + N : ℕ) + 1)) :=
      (hf_cont.mono hsub).intervalIntegrable
    have hftc : ∫ u in ψ ((m + N : ℕ) : ℝ)..ψ ((m + N : ℕ) + 1), f₀ u =
        Real.iteratedLog (k + 1) (ψ ((m + N : ℕ) + 1)) -
          Real.iteratedLog (k + 1) (ψ ((m + N : ℕ) : ℝ)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ hasDerivAt_iteratedLog_all (k + 1) (hsub hu)) hint
    have hmono_int : ∫ u in ψ ((m + N : ℕ) : ℝ)..ψ ((m + N : ℕ) + 1), f₀ u ≤
        (ψ ((m + N : ℕ) + 1) - ψ ((m + N : ℕ) : ℝ)) * f₀ (ψ ((m + N : ℕ) : ℝ)) := by
      have hconst := intervalIntegral.integral_const (a := ψ ((m + N : ℕ) : ℝ))
        (b := ψ ((m + N : ℕ) + 1)) (f₀ (ψ ((m + N : ℕ) : ℝ)))
      rw [smul_eq_mul] at hconst
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hle_psi hint intervalIntegrable_const fun u hu ↦ ?_
      exact hf_anti (hsub Set.left_mem_uIcc) (hsub (Set.Icc_subset_uIcc hu)) hu.1
    have hderiv_ge : c * (ψ ((m + N : ℕ) + 1) - ψ ((m + N : ℕ) : ℝ)) ≤
        deriv ψ ((m + N : ℕ) : ℝ) := by
      simpa [Nat.cast_add] using hN₂ (m + N) (hN2_le m)
    have hf0_pos : 0 < f₀ (ψ ((m + N : ℕ) : ℝ)) := inv_pos.mpr (iterLogProd_pos (k + 1) (hψ_gt m))
    have hwk1 : 1 ≤ Real.iteratedLog k (ψ ((m + N : ℕ) : ℝ)) :=
      Real.one_le_iteratedLog le_rfl (by linarith [Real.iteratedExp_succ_zero k, hψ_gt m])
    have hrpow_le : (Real.iteratedLog k (ψ ((m + N : ℕ) : ℝ))) ^ p ≤
        Real.iteratedLog k (ψ ((m + N : ℕ) : ℝ)) := by
      calc
        (Real.iteratedLog k (ψ ((m + N : ℕ) : ℝ))) ^ p
          ≤ (Real.iteratedLog k (ψ ((m + N : ℕ) : ℝ))) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hwk1 hp
        _ = Real.iteratedLog k (ψ ((m + N : ℕ) : ℝ)) := Real.rpow_one _
    have hxp_k : Real.iteratedExp k 0 < ψ ((m + N : ℕ) : ℝ) :=
      (Real.iteratedExp_lt_iteratedExp_succ k 0).trans (hψ_gt m)
    have hpk : 0 < iterLogProd k (ψ ((m + N : ℕ) : ℝ)) := iterLogProd_pos k hxp_k
    have hwk_pos : 0 < Real.iteratedLog k (ψ ((m + N : ℕ) : ℝ)) := by linarith
    have hf0_le : f₀ (ψ ((m + N : ℕ) : ℝ)) ≤
        (iterLogProd k (ψ ((m + N : ℕ) : ℝ)) *
          (Real.iteratedLog k (ψ ((m + N : ℕ) : ℝ))) ^ p)⁻¹ := by
      simp only [f₀, iterLogProd_succ]
      refine inv_anti₀ (mul_pos hpk (Real.rpow_pos_of_pos hwk_pos p)) ?_
      exact mul_le_mul_of_nonneg_left hrpow_le hpk.le
    have hc_mul_nn : 0 ≤ c * (ψ ((m + N : ℕ) + 1) - ψ ((m + N : ℕ) : ℝ)) :=
      mul_nonneg hc.le (sub_nonneg.mpr hle_psi)
    rw [hcast]
    calc
      c * (Real.iteratedLog (k + 1) (ψ ((m + N : ℕ) + 1)) -
          Real.iteratedLog (k + 1) (ψ ((m + N : ℕ) : ℝ)))
        ≤ c * ((ψ ((m + N : ℕ) + 1) - ψ ((m + N : ℕ) : ℝ)) * f₀ (ψ ((m + N : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hftc.symm.trans_le hmono_int) hc.le
      _ = (c * (ψ ((m + N : ℕ) + 1) - ψ ((m + N : ℕ) : ℝ))) * f₀ (ψ ((m + N : ℕ) : ℝ)) := by ring
      _ ≤ (c * (ψ ((m + N : ℕ) + 1) - ψ ((m + N : ℕ) : ℝ))) *
          (iterLogProd k (ψ ((m + N : ℕ) : ℝ)) *
            (Real.iteratedLog k (ψ ((m + N : ℕ) : ℝ))) ^ p)⁻¹ :=
          mul_le_mul_of_nonneg_left hf0_le hc_mul_nn
      _ ≤ deriv ψ ((m + N : ℕ) : ℝ) *
          (iterLogProd k (ψ ((m + N : ℕ) : ℝ)) *
            (Real.iteratedLog k (ψ ((m + N : ℕ) : ℝ))) ^ p)⁻¹ :=
          mul_le_mul_of_nonneg_right hderiv_ge
            (inv_nonneg.mpr (mul_pos hpk (Real.rpow_pos_of_pos hwk_pos p)).le)
      _ = deriv ψ ((m + N : ℕ) : ℝ) /
          (iterLogProd k (ψ ((m + N : ℕ) : ℝ)) *
            (Real.iteratedLog k (ψ ((m + N : ℕ) : ℝ))) ^ p) := by rw [div_eq_mul_inv]
  have hterm_nn (m : ℕ) :
      0 ≤ deriv ψ ((m + N : ℕ) : ℝ) /
        (iterLogProd k (ψ ((m + N : ℕ) : ℝ)) * (Real.iteratedLog k (ψ ((m + N : ℕ) : ℝ))) ^ p) := by
    have hle_psi : ψ ((m + N : ℕ) : ℝ) ≤ ψ ((m + N : ℕ) + 1) :=
      hstrict.monotoneOn (hσ_lt m).le ((hσ_lt m).le.trans (by linarith)) (by linarith)
    have hxp_k : Real.iteratedExp k 0 < ψ ((m + N : ℕ) : ℝ) :=
      (Real.iteratedExp_lt_iteratedExp_succ k 0).trans (hψ_gt m)
    have hd_nn : 0 ≤ deriv ψ ((m + N : ℕ) : ℝ) :=
      (mul_nonneg hc.le (sub_nonneg.mpr hle_psi)).trans (by
        simpa [Nat.cast_add] using hN₂ (m + N) (hN2_le m))
    exact div_nonneg hd_nn (mul_pos (iterLogProd_pos k hxp_k)
      (Real.rpow_pos_of_pos (Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hxp_k) p)).le
  let S : ℝ := ∑' m : ℕ, deriv ψ ((m + N : ℕ) : ℝ) /
    (iterLogProd k (ψ ((m + N : ℕ) : ℝ)) * (Real.iteratedLog k (ψ ((m + N : ℕ) : ℝ))) ^ p)
  have hbound (M : ℕ) :
      c * (Real.iteratedLog (k + 1) (ψ ((M + N : ℕ) : ℝ)) -
        Real.iteratedLog (k + 1) (ψ (N : ℝ))) ≤ S := by
    calc
      c * (Real.iteratedLog (k + 1) (ψ ((M + N : ℕ) : ℝ)) -
          Real.iteratedLog (k + 1) (ψ (N : ℝ)))
        = c * ∑ m ∈ Finset.range M,
            (Real.iteratedLog (k + 1) (ψ ((m + 1 + N : ℕ) : ℝ)) -
              Real.iteratedLog (k + 1) (ψ ((m + N : ℕ) : ℝ))) := by
          have hsub := Finset.sum_range_sub
            (fun m ↦ Real.iteratedLog (k + 1) (ψ ((m + N : ℕ) : ℝ))) M
          simp only [zero_add] at hsub
          rw [hsub]
      _ = ∑ m ∈ Finset.range M,
            c * (Real.iteratedLog (k + 1) (ψ ((m + 1 + N : ℕ) : ℝ)) -
              Real.iteratedLog (k + 1) (ψ ((m + N : ℕ) : ℝ))) := Finset.mul_sum _ _ _
      _ ≤ ∑ m ∈ Finset.range M,
            deriv ψ ((m + N : ℕ) : ℝ) /
              (iterLogProd k (ψ ((m + N : ℕ) : ℝ)) *
                (Real.iteratedLog k (ψ ((m + N : ℕ) : ℝ))) ^ p) :=
          Finset.sum_le_sum fun m _ ↦ hstep m
      _ ≤ S := hsN.sum_le_tsum (Finset.range M) fun m _ ↦ hterm_nn m
  have hlim : Tendsto (fun M : ℕ ↦ c * (Real.iteratedLog (k + 1) (ψ ((M + N : ℕ) : ℝ)) -
      Real.iteratedLog (k + 1) (ψ (N : ℝ)))) atTop atTop := by
    have hnat : Tendsto (fun M : ℕ ↦ ((M + N : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N)
    have hlog := (Real.tendsto_iteratedLog_atTop (k + 1)).comp (htop.comp hnat)
    exact (tendsto_atTop_add_const_right atTop _ hlog).const_mul_atTop hc
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually_gt_atTop S)
  linarith [hbound M, hM M le_rfl]

/-- Convergence of the `k`-fold iterated-logarithm Bertrand comparison series for `δ > 0`. -/
theorem summable_iteratedLog_bertrand_of_one_lt (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ ↦ 1 / (iterLogProd k n * (Real.iteratedLog k n) ^ (1 + δ))) := by
  simpa using summable_inv_iterLogProd_mul_rpow_of_hasPhiUpperDeriv
    isClassPhi_id hasPhiUpperDeriv_id k hδ

/-- Divergence of the `k`-fold iterated-logarithm Bertrand comparison series for `p ≤ 1`. -/
theorem not_summable_iteratedLog_bertrand_of_le_one (k : ℕ) {p : ℝ} (hp : p ≤ 1) :
    ¬ Summable (fun n : ℕ ↦ 1 / (iterLogProd k n * (Real.iteratedLog k n) ^ p)) := by
  simpa using not_summable_inv_iterLogProd_mul_rpow_of_hasPhiLowerDeriv
    isClassPhi_id hasPhiLowerDeriv_id k hp

end Papers.arxiv_2502_15753
